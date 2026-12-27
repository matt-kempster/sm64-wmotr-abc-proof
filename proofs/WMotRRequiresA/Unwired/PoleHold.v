(* ======================================================================= *)
(* PoleHold.v -- the pole's update: the relation is made again after a push. *)
(*   frB, frB_back   the push changes gMarioStates' block only, both ways    *)
(*   pp       a load kept from m0 to m is kept from (m0 pushed) to (m        *)
(*            pushed), but for one that straddles his x or z (OtherKeep.xz_ok) *)
(*   push_on     the two stores can be made on m0 too (ScriptHold.PBK)       *)
(* LEFT: CST from m0 to m gives CST from (m0 pushed) to (m pushed); then     *)
(* Qpu / Qcu / Qbw of ScriptHold.script_run from these                 *)
(* (Qp m := exists g0, push2 bm m0 g0 /\ CST from g0 to m), PoleNat.loop_run *)
(* for the push's place, H5 of g0 (HoldSame.sv_view: only the state x, z     *)
(* change, and gate is false), and NonTerTurn's pole turn.                   *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_helpers camera area surface_load level_update.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjRing ObjAlloc ObjCreate ObjMake.
From SM64.Proofs.WMotRRequiresA Require RenderAnim ObjLoop BhvStep FpuFloor LinkWalk PoleNative.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfObj.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidStep LidReal LidView OtherKeep SlotUpd BoxLoop BoxHold.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidUpd SurfSame SpawnWalk CoinHold ListRel PoleNat ScriptHold.
Import ListNotations.
Local Open Scope Z_scope.
Module CH := CoinHold.
Module SCH := ScriptHold.
Module LU := LidUpd.
Set Default Timeout 25.

Section POLE.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variables pool la fl gol bco bcc bm PB : block.
Variables no so : ptrofs.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hco : Genv.find_symbol G OB._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G BhvStep.BS._gCurBhvCommand = Some bcc.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Variables (k0 k2 : Z) (rs : list (list Z)).
Hypothesis Hk0 : 0 <= k0 < NSLOT.
Notation S0 := ObjWorld.POLES.
Notation push2 := (PoleNative.push2 bm).
Notation oo := (k0 * OSZ).
Ltac ne X Y := apply (sym_ne lp _ _ _ _ X Y); RA.neq.
Definition B : reg := fun b _ => b = bm.

Lemma frB : forall a c, push2 a c -> fr B a c /\ Mem.nextblock c = Mem.nextblock a.
Proof.
  intros a c (x & z & m1 & S1 & S2). split.
  - apply (fr_trans _ a m1); [ apply (fr_store _ _ _ _ _ _ _ S1) | apply (fr_store _ _ _ _ _ _ _ S2) ]; intros q _; reflexivity.
  - rewrite (Mem.nextblock_store _ _ _ _ _ _ S2). exact (Mem.nextblock_store _ _ _ _ _ _ S1).
Qed.
Lemma frB_back : forall a c, push2 a c -> fr B c a.
Proof.
  intros a c P. destruct (frB a c P) as ((_ & U) & N). split; [ rewrite N; apply Ple_refl | ]. constructor.
  - rewrite N. apply Ple_refl.
  - intros b o k p (V & Nb) V1. assert (V0 : Mem.valid_block a b) by (unfold Mem.valid_block in *; rewrite <- N; exact V).
    symmetry. exact (Mem.unchanged_on_perm _ _ _ U b o k p (conj V0 Nb) V0).
  - intros b o (V & Nb) R. assert (V0 : Mem.valid_block a b) by (unfold Mem.valid_block in *; rewrite <- N; exact V).
    symmetry. apply (Mem.unchanged_on_contents _ _ _ U b o (conj V0 Nb)). exact (proj2 (Mem.unchanged_on_perm _ _ _ U b o Cur Readable (conj V0 Nb) V0) R).
Qed.
Lemma pp : forall x z a a1 a2 m m1 m2 ch b q v,
  Mem.store Mfloat32 a bm 60 (Vsingle x) = Some a1 -> Mem.store Mfloat32 a1 bm 68 (Vsingle z) = Some a2 ->
  Mem.store Mfloat32 m bm 60 (Vsingle x) = Some m1 -> Mem.store Mfloat32 m1 bm 68 (Vsingle z) = Some m2 ->
  xz_ok lp ch b q -> (Mem.load ch a b q = Some v -> Mem.load ch m b q = Some v) -> Mem.load ch a2 b q = Some v -> Mem.load ch m2 b q = Some v.
Proof.
  intros x z a a1 a2 m m1 m2 ch b q v A1 A2 M1 M2 X K L. pose proof (size_chunk_pos ch) as Sz.
  assert (D : b <> bm \/ b = bm) by (destruct (peq b bm); auto).
  assert (Off : (b <> bm \/ (q + size_chunk ch <= 60 \/ 72 <= q \/ (64 <= q /\ q + size_chunk ch <= 68))) -> Mem.load ch m2 b q = Some v).
  { intros O. assert (O1 : b <> bm \/ q + size_chunk ch <= 60 \/ 60 + size_chunk Mfloat32 <= q) by (cbn [size_chunk]; destruct O as [O | O]; [ left; exact O | right; lia ]).
    assert (O2 : b <> bm \/ q + size_chunk ch <= 68 \/ 68 + size_chunk Mfloat32 <= q) by (cbn [size_chunk]; destruct O as [O | O]; [ left; exact O | right; lia ]).
    rewrite (Mem.load_store_other _ _ _ _ _ _ M2 _ _ _ O2), (Mem.load_store_other _ _ _ _ _ _ M1 _ _ _ O1). apply K.
    rewrite (Mem.load_store_other _ _ _ _ _ _ A2 _ _ _ O2), (Mem.load_store_other _ _ _ _ _ _ A1 _ _ _ O1) in L. exact L. }
  destruct D as [D | ->]; [ exact (Off (or_introl D)) | ].
  destruct (X Hbm) as [O | [O | [O | (-> & [-> | ->])]]]; [ apply Off; right; lia | apply Off; right; lia | apply Off; right; lia | | ].
  - rewrite (Mem.load_store_other _ _ _ _ _ _ A2) in L by (right; left; cbn [size_chunk]; lia). rewrite (Mem.load_store_same _ _ _ _ _ _ A1) in L.
    rewrite (Mem.load_store_other _ _ _ _ _ _ M2) by (right; left; cbn [size_chunk]; lia). rewrite (Mem.load_store_same _ _ _ _ _ _ M1). exact L.
  - rewrite (Mem.load_store_same _ _ _ _ _ _ A2) in L. rewrite (Mem.load_store_same _ _ _ _ _ _ M2). exact L.
Qed.
(* the two stores, made on the older memory *)
Lemma push_on : forall a m x z m1 m2, SCH.PBK lp a m -> Mem.valid_block a bm ->
  Mem.store Mfloat32 m bm 60 (Vsingle x) = Some m1 -> Mem.store Mfloat32 m1 bm 68 (Vsingle z) = Some m2 ->
  exists a1 a2, Mem.store Mfloat32 a bm 60 (Vsingle x) = Some a1 /\ Mem.store Mfloat32 a1 bm 68 (Vsingle z) = Some a2.
Proof.
  intros a m x z m1 m2 K V M1 M2. destruct (K bm Hbm V) as (_ & P).
  destruct (Mem.store_valid_access_3 _ _ _ _ _ _ M1) as (R1 & Al1). destruct (Mem.store_valid_access_3 _ _ _ _ _ _ M2) as (R2 & Al2).
  destruct (Mem.valid_access_store a Mfloat32 bm 60 (Vsingle x)) as (a1 & A1); [ split; [ intros o Ho; exact (P o (R1 o Ho)) | exact Al1 ] | ].
  destruct (Mem.valid_access_store a1 Mfloat32 bm 68 (Vsingle z)) as (a2 & A2).
  { split; [ | exact Al2 ]. intros o Ho. apply (Mem.perm_store_1 _ _ _ _ _ _ A1). apply P. exact (Mem.perm_store_2 _ _ _ _ _ _ M1 _ _ _ _ (R2 o Ho)). }
  exists a1, a2. exact (conj A1 A2).
Qed.
End POLE.

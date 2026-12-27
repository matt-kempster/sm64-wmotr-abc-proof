(* ======================================================================= *)
(* HoldRend.v -- Mario's render call keeps clause H (HoldFrame.Hrender).     *)
(*   rnd_eff   RenderKeep.render_eff with the object named: only the six     *)
(*             gCurrAnim globals and bytes 64 .. 71 (animFrame, its timer,   *)
(*             animFrameAccelAssist) of Mario's own slot change              *)
(*   rnd_kc    so the cells H reads (HoldSteps.KC) and all of gMarioStates   *)
(*             are kept                                                     *)
(*   h_render  HoldFrame.Hrender                                            *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require platform_displacement object_list_processor level_update mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase ObjLoop RenderKeep ClearKeep RenderAnim RenderFlank.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold HoldFrame HoldSame HoldBody HoldSteps.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Set Default Timeout 60.

Section REND.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variable bm : block.
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Notation HB := (HF.HB lp bm bc oc0 SafeB pool la).
Notation Fw := (HF.Fw lp bm bc oc0 SafeB).
Notation rg := (RenderKeep.rgb lp RenderAnim.render_gvars).

Lemma rg_ne : forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) RenderAnim.render_gvars = false -> ~ rg b.
Proof.
  intros id b S N (j & I & Sj). rewrite (Genv.genv_vars_inj G _ _ Sj S) in I.
  assert (Q : existsb (Pos.eqb id) RenderAnim.render_gvars = true) by (apply existsb_exists; exists id; split; [ exact I | apply Pos.eqb_refl ]). congruence.
Qed.

Theorem rnd_eff : forall m m', RenderKeep.phiw lp bm m -> OW.obj_w G bm m -> RenderFlank.render_call lp bm m m' ->
  exists km, 0 <= km < OW.NSLOT /\ gl G m Mint32 OLP._gMarioObject 0 = Some (OW.slot_v pool km)
    /\ forall ch b z, ~ rg b -> (b <> pool \/ z + size_chunk ch <= km * OW.OSZ + 64 \/ km * OW.OSZ + 72 <= z) -> Mem.load ch m' b z = Mem.load ch m b z.
Proof.
  intros m m' Ph O C. destruct (RenderKeep.render_eff lp H12 bm m m' Ph C) as (mb & mo & Lm & K).
  destruct O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & E1 & E2 & _ & _ & E5 & _ & _ & W). rewrite Hp in E1. injection E1 as <-.
  destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ W) as (km & I1 & Lg & Ls & _).
  pose proof (ObjLoop.ring_k _ _ _ _ 0%nat _ (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) ltac:(unfold OW.NLIST; lia) I1) as Hk.
  change (Mem.load Mint32 m bm 136 = Some (OW.slot_v pool km)) in Ls. rewrite Lm in Ls. unfold OW.slot_v in Ls. injection Ls as -> ->.
  exists km. split; [ exact Hk | split; [ unfold gl; rewrite E5, CM.load_eq; exact Lg | ] ].
  intros ch b z N D. apply (K ch b z N). rewrite Ptrofs.unsigned_repr by (rewrite ObjLoop.maxu; unfold OW.OSZ, OW.NSLOT in *; lia). exact D.
Qed.

Lemma rnd_kc : forall m m', RenderKeep.phiw lp bm m -> OW.obj_w G bm m -> RenderFlank.render_call lp bm m m' ->
  KC lp bm pool m m' /\ (forall ch z, Mem.load ch m' bm z = Mem.load ch m bm z)
  /\ (forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) (OLP._gObjectPool :: RenderAnim.render_gvars) = false ->
       forall ch z, Mem.load ch m' b z = Mem.load ch m b z).
Proof.
  intros m m' Ph O C. destruct (rnd_eff m m' Ph O C) as (km & Hk & _ & K).
  assert (Kg : forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) (OLP._gObjectPool :: RenderAnim.render_gvars) = false ->
       forall ch z, Mem.load ch m' b z = Mem.load ch m b z).
  { intros id b S N ch z. cbn [existsb] in N. apply orb_false_iff in N as (N1 & N2). apply K; [ exact (rg_ne id b S N2) | left ].
    exact (sym_ne lp _ _ _ _ S Hp N1). }
  assert (Kb : forall ch z, Mem.load ch m' bm z = Mem.load ch m bm z) by exact (Kg _ bm Hbm_sym ltac:(vm_compute; reflexivity)).
  split; [ constructor | exact (conj Kb Kg) ].
  - intros id b I S. apply (Kg id b S).
    pose proof (proj1 (forallb_forall (fun j => negb (existsb (Pos.eqb j) (OLP._gObjectPool :: RenderAnim.render_gvars))) kids) ltac:(vm_compute; reflexivity) id I) as Q.
    apply negb_true_iff in Q. exact Q.
  - intros b N ch z. apply K; [ intros (id & _ & S); exact (sym_lt lp id b S N) | left; intros ->; exact (sym_lt lp _ _ Hp N) ].
  - intros ch k d D. apply K; [ exact (rg_ne _ pool Hp ltac:(vm_compute; reflexivity)) | right ].
    unfold pd, OW.OSZ in *. pose proof (size_chunk_pos ch). destruct (Z.lt_trichotomy k km) as [L | [-> | L]]; lia.
  - intros ch z _. apply Kb.
Qed.

Theorem h_render : forall m m', Fw m -> HB m -> RenderFlank.render_call lp bm m m' -> HB m'.
Proof.
  intros m m' (_ & Ph & O) H C. destruct (rnd_kc m m' Ph O C) as (K & Kb & Kg). destruct H as [H | (b & S & L)]; [ left | right ].
  - apply (kc_HH lp bm Hbm_sym bc oc0 SafeB pool la Hp Hl Sb m m'); [ discriminate | discriminate | exact O | exact Ph | exact K | intros; apply Kb | exact H ].
  - exists b. split; [ exact S | ]. rewrite (Kg _ b S ltac:(vm_compute; reflexivity)). exact L.
Qed.
End REND.

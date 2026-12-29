(* ======================================================================= *)
(* EmaKeep.v -- what MarioFoot.MFw keeps of the parts of MarioEnd.EMB that   *)
(* are frames (his slot k0, any other slot k, the named globals):           *)
(*   gk        a global of mf_ids, whole                                    *)
(*   kd_oth    another slot but its oInteractStatus, any chunk              *)
(*   own       his own cells own_cells                                      *)
(*   scr_k, tab_k, bh3_k, at_k  the scripts, command table, behaviors       *)
(*   gfx_k, gfp_k, dbg_k        the graph links, gGfxPoolEnd, sDebugPage    *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Clight Memory Globalenvs.
From SM64.Generated Require object_list_processor behavior_script memory area debug behavior_data.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld BhvVM MarioFoot CollSlots FfKeepCheck.
From SM64.Proofs.WMotRRequiresA Require LidUpd.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module MF := MarioFoot.
Module OLP := object_list_processor.

Section EK.
Variable ge : genv.
Variables (bm pool la : block) (k0 : Z) (m m' : mem).
Hypothesis F : MF.MFw ge bm m m'.
Hypothesis U : CollSlots.used_slot bm m.
Hypothesis Hp : Genv.find_symbol ge OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol ge OLP._gObjectListArray = Some la.
Hypothesis Rk0 : 0 <= k0 < OW.NSLOT.
Hypothesis Lo : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool (Ptrofs.repr (k0 * OW.OSZ))).

Let Fz : MF.MFzg ge bm m m' := MF.mf_z _ _ _ _ F.
Lemma in_ids : forall id, existsb (Pos.eqb id) MF.mf_ids = true -> In id MF.mf_ids.
Proof. intros id H. apply existsb_exists in H as (x & I & E). apply Pos.eqb_eq in E. subst x. exact I. Qed.
Lemma gk : forall id b ch z, existsb (Pos.eqb id) MF.mf_ids = true -> Genv.find_symbol ge id = Some b -> Mem.load ch m' b z = Mem.load ch m b z.
Proof. intros id b ch z H S. exact (MF.mf_gl _ _ _ _ Fz id b ch z (in_ids id H) S). Qed.
Lemma u0 : Ptrofs.unsigned (Ptrofs.repr (k0 * OW.OSZ)) = k0 * 608.
Proof. unfold OW.NSLOT, OW.OSZ in *. apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. lia. Qed.
Lemma apart : forall k, 0 <= k < OW.NSLOT -> k <> k0 -> MF.apart_mo (Ptrofs.repr (k0 * OW.OSZ)) k.
Proof. intros k R N. unfold MF.apart_mo. rewrite u0. lia. Qed.
Lemma oth : forall k d ch, 0 <= k < OW.NSLOT -> k <> k0 -> MF.offist d ch -> Mem.load ch m' pool (k * OW.OSZ + d) = Mem.load ch m pool (k * OW.OSZ + d).
Proof. intros k d ch R N O. exact (MF.mf_all _ _ _ _ Fz U pool _ k d ch Lo R (apart k R N) O). Qed.
Lemma own : forall d ch, In (d, ch) FfKeepCheck.own_cells -> Mem.load ch m' pool (k0 * OW.OSZ + d) = Mem.load ch m pool (k0 * OW.OSZ + d).
Proof. intros d ch I. pose proof (MF.mf_his _ _ _ _ Fz pool _ d ch Lo I) as E. unfold MF.same in E. rewrite u0 in E. exact E. Qed.
Theorem kd_oth : forall k, 0 <= k < OW.NSLOT -> k <> k0 -> LidUpd.KDg pool k (fun d => 0 <= d < 608 /\ ~ 308 <= d < 312) m m'.
Proof.
  intros k R N ch d v W L. rewrite (oth k d ch R N); [ exact L | ]. pose proof (size_chunk_pos ch) as Sz.
  pose proof (W d ltac:(lia)) as E0. pose proof (W (d + size_chunk ch - 1) ltac:(lia)) as E1. cbv beta in E0, E1. unfold MF.offist, MF.MF_IST.
  split; [ lia | split; [ lia | ] ]. destruct (Z_le_gt_dec (d + size_chunk ch) 308) as [A | A]; [ left; exact A | right ].
  destruct (Z_lt_le_dec d 308) as [B | B]; [ | lia ]. pose proof (W 308 ltac:(lia)) as X. cbv beta in X. lia.
Qed.
(* a cell his own list has too: every slot *)
Lemma allk : forall k d ch, 0 <= k < OW.NSLOT -> In (d, ch) FfKeepCheck.own_cells -> Mem.load ch m' pool (k * OW.OSZ + d) = Mem.load ch m pool (k * OW.OSZ + d).
Proof.
  intros k d ch R I. destruct (Z.eq_dec k k0) as [-> | N]; [ exact (own d ch I) | ]. apply (oth k d ch R N).
  unfold FfKeepCheck.own_cells in I. cbn [In] in I. unfold MF.offist, MF.MF_IST.
  repeat (destruct I as [I | I]; [ injection I as <- <-; cbn [size_chunk]; lia | ]). destruct I.
Qed.
Ltac inl := unfold FfKeepCheck.own_cells; repeat (first [ left; reflexivity | right ]).

(* ---- the scripts ---- *)
Lemma scr_k : OW.scr_ok ge m -> OW.scr_ok ge m'.
Proof.
  apply OW.scr_ok_ext. intros s b I S ch z. apply (gk s b ch z); [ | exact S ].
  assert (C : forallb (fun s => existsb (Pos.eqb s) MF.mf_ids) (map BhvVM.v_s BhvVM.vm_tab) = true) by (vm_compute; reflexivity).
  exact (proj1 (forallb_forall _ _) C s I).
Qed.
Lemma tab_k : OW.cmdtab_ok ge m -> OW.cmdtab_ok ge m'.
Proof.
  intros (b & S & T). exists b. split; [ exact S | ]. intros j id N. destruct (T j id N) as (hb & Sh & L). exists hb. split; [ exact Sh | ].
  rewrite (gk behavior_script._BehaviorCmdTable b Mint32 _ ltac:(vm_compute; reflexivity) S). exact L.
Qed.
Lemma bh3_k : OW.bh3_ok ge m -> OW.bh3_ok ge m'.
Proof.
  assert (C : forallb (fun s => existsb (Pos.eqb s) MF.mf_ids) OW.BH3 = true) by (vm_compute; reflexivity).
  intros H id I. destruct (H id I) as (b & v & S & L & V). exists b, v. split; [ exact S | split; [ | exact V ] ].
  rewrite (gk id b Mint32 0 (proj1 (forallb_forall _ _) C id I) S). exact L.
Qed.
Lemma at_k : forall k, 0 <= k < OW.NSLOT -> OW.bhv_at ge pool m k -> OW.bhv_at ge pool m' k.
Proof.
  intros k R (id & I & b & S & L). exists id. split; [ exact I | exists b; split; [ exact S | ] ].
  change OW.O_BHV with 524 in *. rewrite (allk k 524 Mint32 R ltac:(inl)). exact L.
Qed.
(* ---- the graph links, gGfxPoolEnd, sDebugPage ---- *)
Lemma gfx_k : OW.gfx_ok ge pool m -> OW.gfx_ok ge pool m'.
Proof.
  intros H bpg S. destruct (H bpg S) as (A & B). split.
  - intros k R. destruct (A k R) as (A1 & A2 & A3).
    change OW.G_PAR with 12 in *. change OW.G_PREV with 4 in *. change OW.G_NEXT with 8 in *.
    rewrite (allk k 12 Mint32 R ltac:(inl)), (allk k 4 Mint32 R ltac:(inl)), (allk k 8 Mint32 R ltac:(inl)). exact (conj A1 (conj A2 A3)).
  - rewrite (gk area._gObjParentGraphNode bpg Mint32 OW.G_CHILD ltac:(vm_compute; reflexivity) S). exact B.
Qed.
Lemma gfp_k : forall bpe v, Genv.find_symbol ge memory._gGfxPoolEnd = Some bpe -> Mem.load Mint32 m bpe 0 = Some v -> Mem.load Mint32 m' bpe 0 = Some v.
Proof. intros bpe v S L. rewrite (gk memory._gGfxPoolEnd bpe Mint32 0 ltac:(vm_compute; reflexivity) S). exact L. Qed.
Lemma dbg_k : forall b v, Genv.find_symbol ge debug._sDebugPage = Some b -> Mem.load Mint8signed m b 0 = Some v -> Mem.load Mint8signed m' b 0 = Some v.
Proof. intros b v S L. rewrite (gk debug._sDebugPage b Mint8signed 0 ltac:(vm_compute; reflexivity) S). exact L. Qed.
End EK.

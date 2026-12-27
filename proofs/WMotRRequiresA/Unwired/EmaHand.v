(* ======================================================================= *)
(* EmaHand.v -- the handlers of the two talking actions, in EmaCalls' terms.  *)
(*   STAYX       STAY without actionState                                    *)
(*   wait_stay   act_waiting_for_dialog: STAYX, actionState kept             *)
(*   read_stay   act_reading_npc_dialog: STAYX, s <= 22: to s + 1, 8 stays   *)
(* (sObjectCutscene is kept by both: neither handler writes the camera.)     *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Relations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory
  Globalenvs Ctypes Ctypesdefs Cop Clight ClightBigstep Linking.
From SM64.Generated Require interaction mario math_util camera mario_actions_moving object_list_processor level_update.
From SM64.Proofs Require Import Flying Taint ActionValue ActionValueFrame
  RealFrameValue RealFrameLinked AGates SymbolicLinking CensusV2 EngineV2Consumer NoAImpliesNoFlyLinked.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld NoAActions FrameCalls FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AirSplit AutoSplit ProRows BodyFrame.
From SM64.Proofs.WMotRRequiresA Require AnimWorld AnimKeep LsContract CapAudio HitboxFrame HoleX AudioInv MarioFoot.
From SM64.Proofs.WMotRRequiresA Require Import NaSplit.
From SM64.Proofs.WMotRRequiresA Require UmiFoot UmiSplit UmiRow GeoCalls SfRow RenderAnim.
From SM64.Proofs Require Import MarioModel.AudioBodies MarioModel.LinkedTwelve.
From SM64.Generated Require mario_actions_cutscene.
From SM64.Proofs Require Import MarioModel.OsDmaFloor.
From SM64.Proofs.WMotRRequiresA Require FpuFloor ExtInert.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import EmaCalls.
From SM64.Proofs.WMotRRequiresA.Unwired Require MarioTalk.
From SM64.Proofs.WMotRRequiresA Require Import(coercions) MarioFoot.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.

Section SX.
Variables (ge : genv) (bm : block).
Record STAYX (m m' : mem) : Prop := {
  sx_bm : forall z ch, In (z, ch) bm_cells -> z <> 24 -> Mem.load ch m' bm z = Mem.load ch m bm z;
  sx_gl : forall id b ch z, In id stay_ids -> Genv.find_symbol ge id = Some b -> Mem.load ch m' b z = Mem.load ch m b z;
  sx_obj : forall pool mo d, Mem.load Mint32 m bm 136 = Some (Vptr pool mo) -> d = 160 \/ d = 164 \/ d = 168 ->
    Mem.load Mfloat32 m' pool (u mo + d) = Mem.load Mfloat32 m pool (u mo + d);
  sx_ist : forall pool mo k, Mem.load Mint32 m bm 136 = Some (Vptr pool mo) -> 0 <= k < 240 -> MarioFoot.apart_mo mo k ->
    Mem.load Mint32 m' pool (k * 608 + 308) = Mem.load Mint32 m pool (k * 608 + 308) }.
Lemma stay_x : forall m m', STAY ge bm m m' -> STAYX m m'.
Proof. intros m m' [A B C D]. split; auto. Qed.
Lemma STAYX_trans : forall m1 m2 m3, STAYX m1 m2 -> STAYX m2 m3 -> STAYX m1 m3.
Proof.
  intros m1 m2 m3 A B.
  assert (MO : forall v, Mem.load Mint32 m1 bm 136 = Some v -> Mem.load Mint32 m2 bm 136 = Some v)
    by (intros v L; rewrite (sx_bm _ _ A 136 Mint32 ltac:(unfold bm_cells; cbn [In]; auto 12) ltac:(lia)); exact L).
  split.
  - intros z ch I N. exact (eq_trans (sx_bm _ _ B z ch I N) (sx_bm _ _ A z ch I N)).
  - intros id b ch z I S. exact (eq_trans (sx_gl _ _ B id b ch z I S) (sx_gl _ _ A id b ch z I S)).
  - intros pool mo d L D. exact (eq_trans (sx_obj _ _ B pool mo d (MO _ L) D) (sx_obj _ _ A pool mo d L D)).
  - intros pool mo k L R N. exact (eq_trans (sx_ist _ _ B pool mo k (MO _ L) R N) (sx_ist _ _ A pool mo k L R N)).
Qed.
End SX.

Section EH.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hdma : os_dma_floor.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsqf : ExtInert.sqrtf_float.
Variable bm : block.
Hypothesis Hbm : Genv.find_symbol (globalenv lp) level_update._gMarioStates = Some bm.
Notation ge := (globalenv lp).
Lemma tkf_stay : forall m m' a, fworld lp bm m -> MarioFoot.MF ge bm m m' -> MarioTalk.TKf lp bm m m' ->
  Mem.load Mint32 m bm 12 = Some a -> Mem.load Mint32 m' bm 12 = Some a ->
  Mem.load Mfloat32 m' bm 60 = Mem.load Mfloat32 m bm 60 -> Mem.load Mfloat32 m' bm 68 = Mem.load Mfloat32 m bm 68 -> STAYX ge bm m m'.
Proof.
  intros m m' a FW F K A A' X Z. destruct (K FW) as (K1 & K2 & K3). split.
  - intros z ch I N. unfold bm_cells in I. cbn [In] in I.
    destruct I as [I | [I | [I | [I | [I | [I | [I | []]]]]]]]; injection I as <- <-;
      [ congruence | destruct (N eq_refl) | exact X | apply K1; auto | exact Z | apply K1; auto | exact (MarioFoot.mf_mo _ _ _ _ F) ].
  - intros id b ch z I S. unfold stay_ids in I. cbn [In] in I.
    destruct I as [<- | [<- | []]]; (eapply K2; [ | | exact S ]; [ vm_compute; reflexivity | vm_compute; discriminate ]).
  - intros pool mo d L D. exact (proj1 (K3 pool mo L) d D).
  - intros pool mo k L R N. apply (proj2 (K3 pool mo L)). unfold MarioFoot.apart_mo in N. cbn [size_chunk]. lia.
Qed.

Theorem wait_stay : forall m t m' vr c, Plt bm (Mem.nextblock m) -> fworld lp bm m -> read_cells bm m c -> budget_ok c ->
  Mem.load Mint32 m bm 12 = Some (Vint (Int.repr 4874)) -> fresh bm m ->
  eval_funcall function_entry2 ge m (Internal mario_actions_cutscene.f_act_waiting_for_dialog) [Vptr bm Ptrofs.zero] t m' vr ->
  STAYX ge bm m m' /\ forall s, Mem.load Mint16unsigned m bm 24 = Some (Vint (Int.repr s)) -> 0 <= s <= 22 ->
    Mem.load Mint16unsigned m' bm 24 = Some (Vint (Int.repr s)).
Proof.
  intros m t m' vr c V FW RC Hb Ha Hf EV.
  destruct (MarioTalk.wait_run lp H12 Hdma Hsq Hsqf bm Hbm m t m' vr c V FW RC Hb Ha Hf EV) as (F & _ & (P1 & P2 & P3 & P4) & K).
  split; [ exact (tkf_stay m m' _ FW F K Ha P1 P2 P3) | exact P4 ].
Qed.
Theorem read_stay : forall m t m' vr c s, Plt bm (Mem.nextblock m) -> fworld lp bm m -> read_cells bm m c -> budget_ok c ->
  Mem.load Mint32 m bm 12 = Some (Vint (Int.repr 536875782)) -> fresh bm m ->
  Mem.load Mint16unsigned m bm 24 = Some (Vint (Int.repr s)) -> 0 <= s <= 22 ->
  eval_funcall function_entry2 ge m (Internal mario_actions_cutscene.f_act_reading_npc_dialog) [Vptr bm Ptrofs.zero] t m' vr ->
  STAYX ge bm m m' /\ Mem.load Mint16unsigned m' bm 24 = Some (Vint (Int.repr (if s =? 8 then 8 else s + 1))).
Proof.
  intros m t m' vr c s V FW RC Hb Ha Hf Ls Rs EV.
  destruct (MarioTalk.read_run lp H12 Hdma Hsq Hsqf bm Hbm m t m' vr c s V FW RC Hb Ha Hf Ls Rs EV) as (F & _ & P1 & P2 & P3 & P4 & K).
  split; [ exact (tkf_stay m m' _ FW F K Ha P1 P2 P3) | exact P4 ].
Qed.
End EH.

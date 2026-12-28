(* ======================================================================= *)
(* EmaAll.v -- hold and more over one real execute_mario_action, m to m',    *)
(* with nothing about the run left open: MarioEma.ema_hold with its four     *)
(* records from the files that prove them.                                   *)
(*   coll_dec   he has the buddy in his collided list, or no buddy           *)
(*   ema_HM     hold and more after.  Asked of m: HeightFrame's frame facts  *)
(*              (FS, coll_slots), H's clauses, the stage's gent, nod0, weq,   *)
(*              contact_near, bud_rad, bud_y, text_bud (TalkNear.contact_ex,  *)
(*              EmaQuiet.text_live), SavePin.low_y (given back too) and etop; *)
(*              of m': MFw and ffw (Hframe_keeps_MF, _world) and that the     *)
(*              cells H reads of him hold numbers (HoldKeep.his)              *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool Relations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory
  Globalenvs Ctypes Ctypesdefs Cop Clight ClightBigstep Linking.
From SM64.Generated Require interaction mario camera object_list_processor level_update mario_actions_cutscene.
From SM64.Proofs Require Import Flying Taint ActionValue ActionValueFrame
  RealFrameValue RealFrameLinked AGates SymbolicLinking CensusV2 EngineV2Consumer NoAImpliesNoFlyLinked.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld NoAActions FrameCalls FrameSplit.
From SM64.Proofs Require Import MarioModel.LinkedTwelve MarioModel.OsDmaFloor.
From SM64.Proofs Require MarioModel.MWFReal.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FfWorld CollSlots SurfFloat SurfXf.
From SM64.Proofs.WMotRRequiresA Require InteractFoot MpiRows MpiWall MpiSplit AudioInv NaSplit MarioFoot FpuFloor ExtInert FfKeepCheck.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlat WallOff HoldMore HoldKeep MarioHold StepCalls.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import EmaCalls GeoStay MpiStay EmaDisp EmaHand EmaChain TalkPush TalkText MarioEma TalkStart EmaQuiet.
From SM64.Proofs.WMotRRequiresA Require HoldFrame BuddyFit.
From SM64.Proofs.WMotRRequiresA.Unwired Require EmaTalk EmaEntry EmaDlg SpawnRun.
From SM64.Proofs.WMotRRequiresA Require Import(coercions) MarioFoot.
From SM64.Proofs.WMotRRequiresA Require SavePin BuddyGeo.
From SM64.Proofs.WMotRRequiresA.Unwired Require TalkTouch.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Local Transparent Archi.ptr64.
Local Opaque CM.load.
Module MF := MarioFoot.
Module HF := HoldFrame.

(* ---- 1. his collided list, searched ---- *)
Lemma fin_dec : forall (P : Z -> Prop), (forall k, P k \/ ~ P k) -> forall N : nat,
  (exists k, 0 <= k < Z.of_nat N /\ P k) \/ (forall k, 0 <= k < Z.of_nat N -> ~ P k).
Proof.
  intros P D N. induction N as [ | N IH ]; [ right; intros k Hk; lia | ].
  destruct IH as [(k & Hk & X) | IH]; [ left; exists k; split; [ lia | exact X ] | ].
  destruct (D (Z.of_nat N)) as [X | X]; [ left; exists (Z.of_nat N); split; [ lia | exact X ] | right ].
  intros k Hk. destruct (Z.eq_dec k (Z.of_nat N)) as [-> | Ne]; [ exact X | apply IH; lia ].
Qed.
Lemma in_coll_dec : forall m pool mo k, MF.in_coll m pool mo k \/ ~ MF.in_coll m pool mo k.
Proof.
  intros m pool mo k. unfold MF.in_coll.
  destruct (Mem.load Mint16signed m pool (u mo + NUMCOLL_OFF)) as [w|] eqn:L; [ | right; intros (n & i & E & _); discriminate E ].
  destruct w as [ | n | | | | ]; try (right; intros (n0 & i0 & E & _); discriminate E).
  assert (D : forall i, (i < Int.signed n /\ Mem.load Mint32 m pool (u mo + COLL_OFF + 4 * i) = Some (Vptr pool (Ptrofs.repr (k * 608))))
    \/ ~ (i < Int.signed n /\ Mem.load Mint32 m pool (u mo + COLL_OFF + 4 * i) = Some (Vptr pool (Ptrofs.repr (k * 608))))).
  { intros i. destruct (Z_lt_dec i (Int.signed n)) as [Y | Y]; [ | right; intros (A & _); exact (Y A) ].
    destruct (option_eq Val.eq (Mem.load Mint32 m pool (u mo + COLL_OFF + 4 * i)) (Some (Vptr pool (Ptrofs.repr (k * 608))))) as [E | E];
      [ left; exact (conj Y E) | right; intros (_ & B); exact (E B) ]. }
  destruct (fin_dec _ D 4%nat) as [(i & Hi & A & B) | X].
  - left. exists n, i. split; [ reflexivity | split; [ lia | split; [ lia | exact B ] ] ].
  - right. intros (n0 & i & E & I1 & I2 & B). injection E as <-. apply (X i ltac:(lia)). split; [ lia | exact B ].
Qed.
Lemma coll_dec : forall (ge : genv) m pool mo, (exists k, 0 <= k < OW.NSLOT /\ u mo <> k * OW.OSZ /\ OW.runs ge pool m k BUDS = true /\ MF.in_coll m pool mo k)
  \/ (forall k, 0 <= k < OW.NSLOT -> u mo <> k * OW.OSZ -> OW.runs ge pool m k BUDS = true -> ~ MF.in_coll m pool mo k).
Proof.
  intros ge m pool mo.
  assert (D : forall k, (u mo <> k * OW.OSZ /\ OW.runs ge pool m k BUDS = true /\ MF.in_coll m pool mo k) \/ ~ (u mo <> k * OW.OSZ /\ OW.runs ge pool m k BUDS = true /\ MF.in_coll m pool mo k)).
  { intros k. destruct (Z.eq_dec (u mo) (k * OW.OSZ)) as [E | E]; [ right; intros (A & _); exact (A E) | ].
    destruct (OW.runs ge pool m k BUDS) eqn:R; [ | right; intros (_ & A & _); discriminate A ].
    destruct (in_coll_dec m pool mo k) as [C | C]; [ left; exact (conj E (conj eq_refl C)) | right; intros (_ & _ & A); exact (C A) ]. }
  destruct (fin_dec _ D 240%nat) as [(k & Hk & X) | X].
  - left. exists k. split; [ exact Hk | exact X ].
  - right. intros k Hk A B C. exact (X k Hk (conj A (conj B C))).
Qed.

(* ---- 2. hold and more over the call ---- *)
Section START.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variable bm : block.
Variable SafeB : block -> Prop.
Variable MWF : mem -> Prop.
Notation ge := (lp_ge lp).
Notation evf := (eval_funcall function_entry2 ge).
Hypothesis Hcall : reach_value_preserves_reached_g not_tainted bm ge (NoA_real bm) MWF (call_gate bm SafeB) (reached_v2 lp).
Hypothesis Hgms : forall m, MWF m -> gms_cond_lp lp m bm.
Hypothesis Hnoa : forall m, MWF m -> NoA_real bm m.
Hypothesis Hchase : chase_safe_stmt bm SafeB MWF.
Hypothesis Hstore : store_safe_stmt lp bm SafeB MWF.
Hypothesis HnsBM : ~ SafeB bm.
Hypothesis HnsAB : forall ab, Genv.find_symbol ge mario._gMarioAnimsBuf = Some ab -> ~ SafeB ab.
Hypothesis HnsBC : forall m bc oc, MWF m -> Mem.load Mptr m bm 156 = Some (Vptr bc oc) -> ~ SafeB bc.
Hypothesis Hrc : seg_call_rows_fr lp bm MWF.
Hypothesis Hrr : slot_rows lp bm MWF.
Hypothesis Hra : seg_any_rows lp bm MWF.
Hypothesis Hlsf : AudioInv.ls_frame_ai lp.
Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
Hypothesis Hwin : forall mm mm' ch (delta : Z) vv,
  MWF mm -> store_window_ok delta (size_chunk ch) = true -> Mem.store ch mm bm delta vv = Some mm' -> MWF mm'.
Hypothesis Hintl : MpiSplit.int_leaves lp bm MWF.
Hypothesis Hdma : os_dma_floor.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsqf : ExtInert.sqrtf_float.
Theorem ema_HM : forall c m m' km v, budget_ok c -> FS lp bm MWF (MF.Frame_start c m) m -> coll_slots bm m ->
  hold ge m -> more ge m -> rd_view ge m = Some v -> apart ge m ->
  HF.gent v = true -> HF.nod0 v = true -> HF.weq v = true -> SavePin.low_y SavePin.Y_ENT ge m -> BuddyGeo.etop ge m ->
  contact_near ge m v -> bud_rad v -> bud_y ge m -> text_bud ge m ->
  0 <= km < OW.NSLOT -> gl ge m Mint32 OLP._gMarioObject 0 = Mem.load Mint32 m bm MARIOOBJ_OFF ->
  (forall pool mo, mslot ge m pool mo -> mo = Ptrofs.repr (km * OW.OSZ)) -> MF.MFw ge bm m m' -> ffw ge bm m' ->
  (exists a st sx sz ox oz tm, his ge m' a st sx sz ox oz tm) ->
  forall vargs t vr, evf m (Internal mario.f_execute_mario_action) vargs t m' vr ->
  (hold ge m' /\ more ge m') /\ SavePin.low_y SavePin.Y_FL ge m'.
Proof using All.
  intros c m m' km v Hb HF0 Hsl H M R A Gt N0 Wq LY ET CN RA BY TB Rk Gm Mo F W (a & st & sx & sz & ox & oz & tm & S) vargs t vr Hev.
  pose proof (proj2 Hsl) as U.
  split; [ | eapply EmaEntry.low_step with (km := km); try eassumption; intros T; eapply EmaTalk.talk_closed with (km := km); eassumption ].
  refine (MarioEma.ema_hold ge bm m m' km v H M R A U Rk Gm Mo F W a st sx sz ox oz tm S _ _ _ _).
  - intros T. pose proof A as (pool & la & km0 & Ms & _). pose proof (Mo pool _ Ms) as Emo. rewrite Emo in Ms.
    destruct (coll_dec ge m pool (Ptrofs.repr (km * OW.OSZ))) as [(k & Hk & Ne & Ru & C) | X].
    + right. assert (B : a_bud ge m pool (Ptrofs.repr (km * OW.OSZ)) k) by exact (conj Ms (conj Hk (conj Ne Ru))).
      refine (talk_start ge bm m m' km v H M R A U Rk Gm Mo F W a st sx sz ox oz tm S CN T pool _ k B C _).
      eapply TalkTouch.touch_start with (km := km); eassumption.
    + left. intros p2 mo2 k Ms2 Hk Ne Ru. pose proof (Mo p2 _ Ms2) as E2. subst mo2.
      assert (p2 = pool) as -> by (destruct Ms as (P1 & _); destruct Ms2 as (P2 & _); congruence).
      pose proof (X k Hk Ne Ru) as NC. split; [ exact NC | ]. intros I Tc. apply NC.
      exact (touch_coll ge m BY pool _ k (conj Ms2 (conj Hk (conj Ne Ru))) I Tc).
  - intros T NU BF. refine (EmaQuiet.quiet_run ge bm m m' km v Hbm H R U Rk Gm Mo F W a st sx sz ox oz tm S BF TB _).
    eapply EmaDlg.dlg_closed; eassumption.
  - intros T Un NL BF.
    eapply EmaEntry.entry_closed with (km := km); eassumption.
  - intros T. eapply EmaTalk.talk_closed with (km := km); eassumption.
Qed.
End START.

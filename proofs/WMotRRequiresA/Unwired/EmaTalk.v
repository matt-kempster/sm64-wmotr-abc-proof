(* ======================================================================= *)
(* EmaTalk.v -- MarioEma.run_talk, closed: while Mario talks (WAIT, or READ  *)
(* at actionState <= 8, beside the buddy) the real execute_mario_action      *)
(* keeps his action, x z (his state's and his object's), y, the time-stop    *)
(* word, sObjectCutscene and the buddy's status; READ's actionState goes one *)
(* up and stays at 8.                                                       *)
(*   talk_closed   from EmaChain.ema_chain and EmaDisp.disp_talk             *)
(* Premises: the spine's, and H's own (more, the view, his slot).  No new    *)
(* one.  Not used by a capstone yet.                                        *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Relations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory
  Globalenvs Ctypes Ctypesdefs Cop Clight ClightBigstep Linking.
From SM64.Generated Require interaction mario math_util camera mario_actions_moving object_list_processor level_update mario_actions_cutscene.
From SM64.Proofs Require Import Flying Taint ActionValue ActionValueFrame
  RealFrameValue RealFrameLinked AGates SymbolicLinking CensusV2 EngineV2Consumer NoAImpliesNoFlyLinked.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld NoAActions FrameCalls FrameSplit.
From SM64.Proofs Require Import MarioModel.LinkedTwelve.
From SM64.Proofs Require MarioModel.OutParamSurface.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FfWorld CollSlots.
From SM64.Proofs.WMotRRequiresA Require RenderAnim UmiFoot GeoFoot MpiSplit InteractFoot ObjPhase AudioInv ProRows MarioFoot.
From SM64.Proofs.WMotRRequiresA Require Import WallOff HoldMore WallStay.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import EmaCalls EmaBits GeoStay MpiStay EmaDisp.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlat HoldKeep MarioHold.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import MarioEma EmaHand EmaChain.
From SM64.Proofs Require Import MarioModel.OsDmaFloor.
From SM64.Proofs.WMotRRequiresA Require ObjWorld FpuFloor ExtInert.
From SM64.Proofs.WMotRRequiresA Require Import(coercions) MarioFoot.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Module MF := MarioFoot.
Module CUT := mario_actions_cutscene.

(* the view's cells *)
Record cells_of (ge : genv) (m : mem) (v : view) : Prop := {
  co_a : zu (gl ge m Mint32 level_update._gMarioStates M_ACT) = Some (v_act v);
  co_st : zu (gl ge m Mint16unsigned level_update._gMarioStates M_ST) = Some (v_st v);
  co_sx : fs (gl ge m Mfloat32 level_update._gMarioStates M_PX) = Some (v_sx v);
  co_sz : fs (gl ge m Mfloat32 level_update._gMarioStates M_PZ) = Some (v_sz v);
  co_o : exists b o, gl ge m Mint32 OLP._gMarioObject 0 = Some (Vptr b o) /\ fs (CM.load Mfloat32 m b (u o + O_POSX)) = Some (v_ox v)
    /\ fs (CM.load Mfloat32 m b (u o + O_POSZ)) = Some (v_oz v);
  co_tm : zu (gl ge m Mint32 OLP._gTimeStopState 0) = Some (v_time v);
  co_pool : exists pool, Genv.find_symbol ge OLP._gObjectPool = Some pool }.
Local Opaque CM.load.
Lemma view_cells : forall ge m v, rd_view ge m = Some v -> cells_of ge m v.
Proof.
  intros ge m v H. unfold rd_view in H.
  repeat match type of H with
    | match ?X with Some _ => _ | None => None end = _ => destruct X eqn:?; [ | discriminate H ]
    | match ?X with _ => _ end = _ => destruct X eqn:?; try discriminate H end.
  injection H as <-. split; cbn; try assumption; eauto 6.
Qed.
Lemma zu_v : forall o n, zu o = Some n -> o = Some (Vint (Int.repr n)).
Proof. intros [[]|] n H; try discriminate H. injection H as <-. rewrite Int.repr_unsigned. reflexivity. Qed.
Lemma fs_v : forall o f, fs o = Some f -> o = Some (Vsingle f).
Proof. intros [[]|] g H; try discriminate H. injection H as <-. reflexivity. Qed.

Section TALK.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variable bm : block.
Variable SafeB : block -> Prop.
Variable MWF : mem -> Prop.
Notation ge := (lp_ge lp).
Notation mem_ok := (mem_ok_lp bm MWF).
Notation evf := (eval_funcall function_entry2 ge).
Notation xs := (exec_stmt function_entry2 ge empty_env).
(* what HeightFrame.frame_FS gives frame_stage *)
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
(* what its rows use *)
Hypothesis Hlsf : AudioInv.ls_frame_ai lp.
Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
Hypothesis Hwin : forall mm mm' ch (delta : Z) vv,
  MWF mm -> store_window_ok delta (size_chunk ch) = true -> Mem.store ch mm bm delta vv = Some mm' -> MWF mm'.
Hypothesis Hintl : MpiSplit.int_leaves lp bm MWF.
Hypothesis Hdma : os_dma_floor.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsqf : ExtInert.sqrtf_float.

(* what the call and STAYX say of the cells `his` reads *)
Section READ.
Variables (m m' : mem) (v : view) (a st : Z) (sx sz ox oz : float32) (tm : Z).
Hypothesis R : rd_view ge m = Some v.
Hypothesis G : gl ge m Mint32 OLP._gMarioObject 0 = Mem.load Mint32 m bm MARIOOBJ_OFF.
Hypothesis X : STAYX ge bm m m'.
Hypothesis F : MF.MFw ge bm m m'.
Hypothesis S : his ge m' a st sx sz ox oz tm.
Lemma gl_bm : forall m0 ch d, gl ge m0 ch level_update._gMarioStates d = Mem.load ch m0 bm d.
Proof. intros m0 ch d. unfold gl. rewrite Hbm. apply CM.load_eq. Qed.
Lemma same_his : a = v_act v /\ sx = v_sx v /\ sz = v_sz v /\ ox = v_ox v /\ oz = v_oz v /\ tm = v_time v /\ cut_same ge m m'.
Proof using All.
  destruct (view_cells _ _ _ R) as [Ca _ Cx Cz (b & o & Co & Cox & Coz) Ct _]. destruct S as [Sa _ Sx Sz (b' & o' & So & Sox & Soz) St].
  rewrite gl_bm in Ca, Cx, Cz, Sa, Sx, Sz.
  rewrite (sx_bm _ _ _ _ X M_ACT Mint32 ltac:(unfold bm_cells, M_ACT; cbn [In]; auto 12) ltac:(discriminate)), Ca in Sa.
  rewrite (sx_bm _ _ _ _ X M_PX Mfloat32 ltac:(unfold bm_cells, M_PX; cbn [In]; auto 12) ltac:(discriminate)), Cx in Sx.
  rewrite (sx_bm _ _ _ _ X M_PZ Mfloat32 ltac:(unfold bm_cells, M_PZ; cbn [In]; auto 12) ltac:(discriminate)), Cz in Sz.
  assert (GS : forall id ch, In id stay_ids -> gl ge m' ch id 0 = gl ge m ch id 0).
  { intros id ch I. unfold gl. destruct (Genv.find_symbol ge id) as [g|] eqn:Sg; [ | reflexivity ]. rewrite !CM.load_eq. exact (sx_gl _ _ _ _ X id g ch 0 I Sg). }
  rewrite (GS OLP._gTimeStopState Mint32 ltac:(left; reflexivity)), Ct in St.
  assert (Eo : gl ge m' Mint32 OLP._gMarioObject 0 = gl ge m Mint32 OLP._gMarioObject 0).
  { unfold gl. destruct (Genv.find_symbol ge OLP._gMarioObject) as [g|] eqn:Sg; [ | reflexivity ]. rewrite !CM.load_eq.
    exact (MF.mf_gl _ _ _ _ F OLP._gMarioObject g Mint32 0 ltac:(unfold MF.mf_ids; cbn [In app]; auto 20) Sg). }
  rewrite Eo, Co in So. injection So as <- <-. rewrite Co in G. symmetry in G. change MARIOOBJ_OFF with 136 in G.
  rewrite CM.load_eq in Cox, Coz, Sox, Soz. change O_POSX with 160 in *. change O_POSZ with 168 in *.
  rewrite (sx_obj _ _ _ _ X b o 160 G (or_introl eq_refl)), Cox in Sox. rewrite (sx_obj _ _ _ _ X b o 168 G (or_intror (or_intror eq_refl))), Coz in Soz.
  injection Sa as <-. injection Sx as <-. injection Sz as <-. injection Sox as <-. injection Soz as <-. injection St as <-.
  do 6 (split; [ reflexivity | ]). exact (GS camera._sObjectCutscene Mint8unsigned ltac:(right; left; reflexivity)).
Qed.
End READ.

Theorem talk_closed : forall c m m' km v a st sx sz ox oz tm, budget_ok c -> FS lp bm MWF (MF.Frame_start c m) m -> coll_slots bm m ->
  more ge m -> rd_view ge m = Some v -> talk v = true -> 0 <= km < OW.NSLOT ->
  gl ge m Mint32 OLP._gMarioObject 0 = Mem.load Mint32 m bm MARIOOBJ_OFF ->
  (forall pool mo, mslot ge m pool mo -> mo = Ptrofs.repr (km * OW.OSZ)) -> MF.MFw ge bm m m' ->
  his ge m' a st sx sz ox oz tm ->
  forall vargs t vr, evf m (Internal mario.f_execute_mario_action) vargs t m' vr -> run_talk ge m m' v a st sx sz ox oz tm.
Proof using All.
  intros c m m' km v a st sx sz ox oz tm Hb HF Hsl M R T Rk G Mo F S vargs t vr Hev.
  destruct (view_cells _ _ _ R) as [Ca Cst Cx Cz _ _ _]. rewrite (gl_bm m) in Ca, Cst, Cx, Cz. apply zu_v in Ca. pose proof Cst as Cst0. apply zu_v in Cst. apply fs_v in Cx, Cz.
  destruct M as (v0 & p0 & l0 & b0 & R0 & _ & _ & _ & _ & WO & HY & _). rewrite R in R0. injection R0 as <-.
  destruct (HY (or_introl T)) as (b1 & y & Sb & Ly & By). rewrite Hbm in Sb. injection Sb as <-.
  pose proof T as T0. unfold talk in T0. apply andb_prop in T0 as (T0 & No). apply andb_prop in T0 as (Ta & Ns).
  assert (A : (v_act v = 4874 \/ v_act v = 536875782) /\ (v_act v = 536875782 -> v_st v <= 8)).
  { apply orb_true_iff in Ta as [E | E]; [ apply Z.eqb_eq in E; rewrite E; split; [ left; reflexivity | discriminate ] | ].
    apply andb_prop in E as (E & L). apply Z.eqb_eq in E. apply Z.leb_le in L. rewrite E. split; [ right; reflexivity | auto ]. }
  destruct A as (A & L8).
  assert (St0 : 0 <= v_st v) by (destruct (Mem.load Mint16unsigned m bm M_ST) as [[]|]; try discriminate Cst0; injection Cst0 as <-; apply Int.unsigned_range).
  assert (Vb : Plt bm (Mem.nextblock m)).
  { pose proof (Mem.load_valid_access _ _ _ _ _ Ca) as (P & _). apply (Mem.perm_valid_block _ _ _ _ _ (P M_ACT ltac:(cbn [size_chunk]; lia))). }
  set (Q := fun m2 => STAYX ge bm m m2 /\ (v_act v = 536875782 -> Mem.load Mint16unsigned m2 bm 24 = Some (Vint (Int.repr (if v_st v =? 8 then 8 else v_st v + 1))))).
  assert (QQ : Q m').
  { refine (proj2 (ema_chain lp H12 bm SafeB MWF Hcall Hgms Hnoa Hchase Hstore HnsBM HnsAB HnsBC Hrc Hrr Hra Hlsf Hbm Hwin Hintl
              c m (v_act v) (v_sx v) y (v_sz v) Q Hb HF Hsl Ca _ (conj Cx (conj Ly Cz)) By (strip_calm _ _ _ _ _ _ WO Ns) _ _ vargs t m' vr Hev)).
    - unfold stay_act. tauto.
    - intros m1 m2 (Q1 & Q2) K. split; [ exact (STAYX_trans _ _ _ _ _ Q1 (stay_x _ _ _ _ K)) | ].
      intros E. rewrite (sy_bm _ _ _ _ K 24 Mint16unsigned ltac:(unfold bm_cells; cbn [In]; auto 12)). exact (Q2 E).
    - intros m1 t1 m2 vr1 c1 Ok FW Rc Bc Fr Y Kf Ev.
      assert (La1 : Mem.load Mint32 m1 bm 12 = Some (Vint (Int.repr (v_act v))))
        by (rewrite (sy_bm _ _ _ _ Y 12 Mint32 ltac:(unfold bm_cells; cbn [In]; auto 12)); exact Ca).
      assert (Ls1 : v_act v = 536875782 -> Mem.load Mint16unsigned m1 bm 24 = Some (Vint (Int.repr (v_st v))) /\ 0 <= v_st v <= 22).
      { intros E. split; [ rewrite (sy_bm _ _ _ _ Y 24 Mint16unsigned ltac:(unfold bm_cells; cbn [In]; auto 12)); exact Cst | specialize (L8 E); lia ]. }
      destruct (disp_talk lp H12 bm Hbm Hdma Hsq Hsqf (v_act v) m1 t1 m2 vr1 c1 (v_st v) A
                  (Plt_Ple_trans _ _ _ Vb (MF.mf_nb _ _ _ _ Kf)) FW Rc Bc La1 Fr Ls1 Ev) as (Z & X & W).
      split; [ exact Z | ]. split; [ exact (STAYX_trans _ _ _ _ _ (stay_x _ _ _ _ Y) X) | exact W ]. }
  destruct QQ as (X & W). destruct (same_his m m' v a st sx sz ox oz tm R G X F S) as (-> & -> & -> & -> & -> & -> & CS).
  split; try reflexivity; try assumption.
  - intros E. specialize (W E). destruct S as [_ Ss _ _ _ _]. rewrite (gl_bm m') in Ss. change M_ST with 24 in Ss. rewrite W in Ss. injection Ss as <-.
    specialize (L8 E). apply Int.unsigned_repr. change Int.max_unsigned with 4294967295. destruct (v_st v =? 8); lia.
  - intros pool mo k Ms Rj Nk _. unfold same.
    assert (Lo : Mem.load Mint32 m bm 136 = Some (Vptr pool mo)).
    { destruct Ms as (_ & g & Sg & Lg). unfold gl in G. rewrite Sg, CM.load_eq, Lg in G. symmetry. exact G. }
    change (k * OW.OSZ + O_INTST) with (k * 608 + 308). apply (sx_ist _ _ _ _ X pool mo k Lo Rj).
    rewrite (Mo pool mo Ms) in *. unfold MF.apart_mo.
    rewrite Ptrofs.unsigned_repr in * by (change Ptrofs.max_unsigned with 4294967295; unfold OW.NSLOT, OW.OSZ in *; lia). unfold OW.OSZ in *. lia.
  - intros _. exists bm, y. split; [ exact Hbm | split; [ | exact By ] ].
    rewrite (sx_bm _ _ _ _ X M_PY Mfloat32 ltac:(unfold bm_cells, M_PY; cbn [In]; auto 12) ltac:(discriminate)). exact Ly.
Qed.
End TALK.

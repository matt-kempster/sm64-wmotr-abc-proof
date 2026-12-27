(* ======================================================================= *)
(* EmaDlg.v -- EmaQuiet.on_dlg, closed: a dialog under way in which Mario    *)
(* does not `talk` (READ past actionState 8, or his object away from the     *)
(* buddy) does not come back into it over the real execute_mario_action,     *)
(* and keeps HoldMore.dlg_ok.                                               *)
(*   WAIT, READ up to 22   EmaDisp.disp_talk: only actionState moves         *)
(*   READ at 23            MarioTalk9.bye_run: the action is no dialog       *)
(* Premises: the spine's, and H's own.  No new one.                         *)
(* Not used by a capstone yet.                                              *)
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
From SM64.Proofs.WMotRRequiresA.Unwired Require Import EmaTalk EmaQuiet.
From SM64.Proofs.WMotRRequiresA.Unwired Require MarioTalk9.
From SM64.Proofs Require Import MarioModel.OsDmaFloor.
From SM64.Proofs.WMotRRequiresA Require ObjWorld FpuFloor ExtInert.
From SM64.Proofs.WMotRRequiresA Require Import(coercions) MarioFoot.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Module MF := MarioFoot.
Module CUT := mario_actions_cutscene.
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

(* the dispatch at actionState 23 *)
Lemma disp_bye : forall m t m' vr c, Plt bm (Mem.nextblock m) -> fworld lp bm m -> read_cells bm m c -> budget_ok c ->
  Mem.load Mint32 m bm 12 = Some (Vint (Int.repr 536875782)) -> fresh bm m -> Mem.load Mint16unsigned m bm 24 = Some (Vint (Int.repr 23)) ->
  evf m (Internal CUT.f_mario_execute_cutscene_action) [Vptr bm Ptrofs.zero] t m' vr -> vr = Vint Int.zero /\ MarioTalk9.BYE bm m'.
Proof using H12 Hbm Hdma Hsq Hsqf.
  intros m t m' vr c V FW RC HB La Fr Ls EV.
  destruct (disp_run lp H12 bm 536875782 m t m' vr (or_intror (or_introl eq_refl)) La EV) as (-> & t1 & m1 & E1 & T). split; [ reflexivity | ].
  change (snd (hand 536875782)) with CUT.f_act_reading_npc_dialog in E1.
  pose proof (MarioTalk9.bye_run lp H12 Hdma Hsq Hsqf bm Hbm m t1 m1 _ c V FW RC HB La Fr Ls E1) as D.
  destruct T as [-> | (w & S)]; [ exact D | ]. destruct D as (i & Li & N). exists i. split; [ | exact N ].
  rewrite <- Li. apply (Mem.load_store_other _ _ _ _ _ _ S). right. cbn [size_chunk]. lia.
Qed.

Lemma dlg_acts_is : forall i, is_dlg (Int.unsigned i) -> In (Int.unsigned i) FfKeepCheck.dlg_acts.
Proof using Type. intros i [-> | ->]; unfold FfKeepCheck.dlg_acts; cbn [In]; auto. Qed.

Theorem dlg_closed : forall c m m' v a st sx sz ox oz tm, budget_ok c -> FS lp bm MWF (MF.Frame_start c m) m -> coll_slots bm m ->
  more ge m -> rd_view ge m = Some v -> talk v = false ->
  gl ge m Mint32 OLP._gMarioObject 0 = Mem.load Mint32 m bm MARIOOBJ_OFF -> MF.MFw ge bm m m' ->
  his ge m' a st sx sz ox oz tm ->
  forall vargs t vr, evf m (Internal mario.f_execute_mario_action) vargs t m' vr -> on_dlg ge m' v a st sx sz ox oz tm.
Proof using All.
  intros c m m' v a st sx sz ox oz tm Hb HF Hsl M R T G F S vargs t vr Hev Dv Ea.
  destruct (view_cells _ _ _ R) as [Ca Cst Cx Cz _ _ _]. unfold gl in Ca, Cst, Cx, Cz. rewrite Hbm, CM.load_eq in Ca, Cst, Cx, Cz.
  apply zu_v in Ca. pose proof Cst as Cst0. apply zu_v in Cst. apply fs_v in Cx, Cz.
  destruct M as (v0 & p0 & l0 & b0 & R0 & _ & _ & _ & _ & WO & _ & _ & DO). rewrite R in R0. injection R0 as <-.
  destruct (DO Dv) as (Ns & No & L23 & b1 & y & Sb & Ly & By). rewrite Hbm in Sb. injection Sb as <-.
  assert (St0 : 0 <= v_st v) by (destruct (Mem.load Mint16unsigned m bm M_ST) as [[]|]; try discriminate Cst0; injection Cst0 as <-; apply Int.unsigned_range).
  assert (Vb : Plt bm (Mem.nextblock m)).
  { pose proof (Mem.load_valid_access _ _ _ _ _ Ca) as (P & _). apply (Mem.perm_valid_block _ _ _ _ _ (P M_ACT ltac:(cbn [size_chunk]; lia))). }
  assert (A : stay_act (v_act v)) by (unfold stay_act; destruct Dv as [-> | ->]; auto).
  (* the first cells before the handler *)
  assert (C1 : forall m1, STAY ge bm m m1 -> Mem.load Mint32 m1 bm 12 = Some (Vint (Int.repr (v_act v))) /\ Mem.load Mint16unsigned m1 bm 24 = Some (Vint (Int.repr (v_st v)))).
  { intros m1 Y. split; [ rewrite (sy_bm _ _ _ _ Y 12 Mint32 ltac:(unfold bm_cells; cbn [In]; auto 12)); exact Ca
      | rewrite (sy_bm _ _ _ _ Y 24 Mint16unsigned ltac:(unfold bm_cells; cbn [In]; auto 12)); exact Cst ]. }
  destruct (Z.eq_dec (v_act v) A_READ) as [Er | Nr]; [ destruct (Z_le_gt_dec (v_st v) 22) as [L22 | G22] | ].
  2: { (* the last frame of the dialog *)
    assert (E23 : v_st v = 23) by (specialize (L23 Er); lia).
    assert (Q : MarioTalk9.BYE bm m').
    { refine (proj2 (ema_chain lp H12 bm SafeB MWF Hcall Hgms Hnoa Hchase Hstore HnsBM HnsAB HnsBC Hrc Hrr Hra Hlsf Hbm Hwin Hintl
                c m (v_act v) (v_sx v) y (v_sz v) (MarioTalk9.BYE bm) Hb HF Hsl Ca A (conj Cx (conj Ly Cz)) By (strip_calm _ _ _ _ _ _ WO Ns) _ _ vargs t m' vr Hev)).
      - intros m1 m2 (i & Li & N) K. exists i. split; [ | exact N ]. rewrite (sy_bm _ _ _ _ K 12 Mint32 ltac:(unfold bm_cells; cbn [In]; auto 12)). exact Li.
      - intros m1 t1 m2 vr1 c1 Ok FW Rc Bc Fr Y Kf Ev. destruct (C1 m1 Y) as (La1 & Ls1). rewrite Er in La1. rewrite E23 in Ls1.
        exact (disp_bye m1 t1 m2 vr1 c1 (Plt_Ple_trans _ _ _ Vb (MF.mf_nb _ _ _ _ Kf)) FW Rc Bc La1 Fr Ls1 Ev). }
    exfalso. destruct Q as (i & Li & N). destruct S as [Sa _ _ _ _ _]. unfold gl in Sa. rewrite Hbm, CM.load_eq in Sa. change M_ACT with 12 in Sa.
    rewrite Li in Sa. injection Sa as Sa. apply N, dlg_acts_is. rewrite Sa, Ea. exact Dv. }
  (* the others: only actionState moves *)
  all: set (Q := fun m2 => STAYX ge bm m m2 /\ (v_act v = 536875782 -> Mem.load Mint16unsigned m2 bm 24 = Some (Vint (Int.repr (if v_st v =? 8 then 8 else v_st v + 1))))).
  all: assert (R22 : v_act v = 536875782 -> 0 <= v_st v <= 22) by (intros E; first [ lia | destruct (Nr E) ]).
  all: assert (QQ : Q m') by
    (refine (proj2 (ema_chain lp H12 bm SafeB MWF Hcall Hgms Hnoa Hchase Hstore HnsBM HnsAB HnsBC Hrc Hrr Hra Hlsf Hbm Hwin Hintl
              c m (v_act v) (v_sx v) y (v_sz v) Q Hb HF Hsl Ca A (conj Cx (conj Ly Cz)) By (strip_calm _ _ _ _ _ _ WO Ns) _ _ vargs t m' vr Hev));
     [ intros m1 m2 (Q1 & Q2) K; split; [ exact (STAYX_trans _ _ _ _ _ Q1 (stay_x _ _ _ _ K)) | ];
       intros E; rewrite (sy_bm _ _ _ _ K 24 Mint16unsigned ltac:(unfold bm_cells; cbn [In]; auto 12)); exact (Q2 E)
     | intros m1 t1 m2 vr1 c1 Ok FW Rc Bc Fr Y Kf Ev; destruct (C1 m1 Y) as (La1 & Ls1);
       destruct (disp_talk lp H12 bm Hbm Hdma Hsq Hsqf (v_act v) m1 t1 m2 vr1 c1 (v_st v) ltac:(destruct Dv as [-> | ->]; auto)
                   (Plt_Ple_trans _ _ _ Vb (MF.mf_nb _ _ _ _ Kf)) FW Rc Bc La1 Fr (fun E => conj Ls1 (R22 E)) Ev) as (Z & X & W);
       split; [ exact Z | ]; split; [ exact (STAYX_trans _ _ _ _ _ (stay_x _ _ _ _ Y) X) | exact W ] ]).
  all: destruct QQ as (X & W); destruct (same_his lp H12 bm SafeB MWF Hcall Hgms Hnoa Hchase Hstore HnsBM HnsAB HnsBC Hrc Hrr Hra Hlsf Hbm Hwin Hintl Hdma Hsq Hsqf m m' v a st sx sz ox oz tm R G X F S) as (_ & -> & -> & -> & -> & _ & _).
  all: assert (Es : v_act v = A_READ -> st = if v_st v =? 8 then 8 else v_st v + 1) by
    (intros E; specialize (W E); specialize (R22 E); destruct S as [_ Ss _ _ _ _]; unfold gl in Ss; rewrite Hbm, CM.load_eq in Ss; change M_ST with 24 in Ss;
     rewrite W in Ss; injection Ss as <-; apply Int.unsigned_repr; change Int.max_unsigned with 4294967295; destruct (v_st v =? 8); lia).
  all: split;
    [ unfold talk in T |- *; cbn [next mput v_act v_st v_sx v_sz v_ox v_oz]; rewrite Ea, Ns, andb_true_r in *; destruct (near (v_ox v) (v_oz v)); [ rewrite andb_true_r in * | apply andb_false_r ]
    | intros _; cbn [next mput v_act v_st v_sx v_sz v_ox v_oz]; split; [ exact Ns | split; [ exact No | split ] ];
      [ rewrite Ea; intros E; rewrite (Es E); specialize (R22 E); destruct (v_st v =? 8); lia
      | exists bm, y; split; [ exact Hbm | split; [ | exact By ] ];
        rewrite (sx_bm _ _ _ _ X M_PY Mfloat32 ltac:(unfold bm_cells, M_PY; cbn [In]; auto 12) ltac:(discriminate)); exact Ly ] ].
  - rewrite (Es Er). rewrite Er in T |- *. change (A_READ =? A_WAIT) with false in *. rewrite Z.eqb_refl in *. cbn [orb andb] in *.
    apply Z.leb_gt in T. destruct (Z.eqb_spec (v_st v) 8); [ lia | ]. apply Z.leb_gt. lia.
  - exfalso. destruct Dv as [E | E]; [ rewrite E in T; discriminate T | exact (Nr E) ].
Qed.
End TALK.

(* Copy of DryActDisp.v with the bit of PARTICLE_FIRE added to the mask (4448 -> 6496); delete it when DryActDisp.v's own mask has the bit. *)
(* FireActDisp.v -- one run of a dispatcher mario_execute_*_action keeps FirePf.dry (disp_keeps): DryTop.kcall's facts, st2 at the call and a good floorHeight at the end. *)
(* The prologue keeps the frame world, so the switch meets an action of R_noA (the PR lemmas); then FireAct.disp_dry, for the body cut to that arm. *)
(* The submerged dispatcher is not entered: no action of R_noA is in its group. *)
From Coq Require Import ZArith Lia List Bool Relations.
From compcert Require Import Coqlib Maps Integers Floats Values AST Events Ctypes Ctypesdefs Cop Clight ClightBigstep Memory Globalenvs Linking.
From SM64.Generated Require level_update mario interaction mario_step mario_actions_airborne mario_actions_moving mario_actions_stationary mario_actions_cutscene mario_actions_automatic mario_actions_object.
From SM64.Proofs Require Import ActionValue ActionValueFrame RealFrameValue RealFrameLinked AGates SymbolicLinking LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked.
From SM64.Proofs Require CensusV2 OsDmaFloor NoAImpliesNoFlyTwelve.
From SM64.Proofs Require Import DispatchKit AirborneSurface MovingSurface StationarySurface CutsceneSurface AutomaticSurface ObjectSurface.
From SM64.Proofs.WMotRRequiresA Require Import HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld NoAActions FrameCalls FrameSplit AirSplit AutoSplit FfWorld.
From SM64.Proofs.WMotRRequiresA Require AudioInv FpuFloor ExtInert MarioFoot ProRows NaSplit MovSplit StatSplit MovLeaves StatLeaves MvCan StCan StaCan.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import FireActCk FireActSound FireActOne FireActRed.
From SM64.Proofs.WMotRRequiresA.Unwired Require FirePf FireInt FireAct FireActIn FireActLeaf FireActSpawn.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Notation G := (lp_ge lp).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Sbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Hypothesis Hls : AudioInv.ls_frame_ai lp.
Hypothesis Hdma : OsDmaFloor.os_dma_floor.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsqf : ExtInert.sqrtf_float.
Notation MWF := (MWF_real lp bm bc oc0 SafeB).
Notation evf := (eval_funcall function_entry2 G).
Notation xs := (exec_stmt function_entry2 G empty_env).
Notation FSc := (FS lp bm MWF).
Variable VM : val.   (* gMarioState's value *)
Hypothesis marg : marg_ok bm [VM].
Lemma Hnoa : forall m, MWF m -> NoA_real bm m.
Proof. intros m HM. exact (mwf_real_ctl lp bm bc oc0 SafeB m HM). Qed.

(* at each point of the prologue *)
Definition J (c0 : MarioFoot.start) (le : temp_env) (m : mem) : Prop := FSc c0 m /\ fresh bm m /\ le ! mario._m = Some VM.
Lemma call1 : forall (pre : mem -> Prop) f c0 le m rt cc o t le' m' out, budget_ok (MarioFoot.st_c c0) -> J c0 le m -> pre m ->
  call_pres lp bm (NoA_real bm) MWF f -> (forall fd, resolves lp f fd -> seg_okR lp bm MWF fd [VM] pre (fun m' _ => fresh bm m')) -> o <> Some mario._m ->
  xs le m (Scall o (Evar f (Tfunction [tyMSp] rt cc)) [Etempvar mario._m tyMSp]) t le' m' out -> J c0 le' m'.
Proof using All.
  intros pre f c0 le m rt cc o t le' m' out Hb ((Hok & Hw & c1 & Hrc & Hmc & K0) & Fr & Hle) P Cp Row No H. inv H.
  match goal with Hc : classify_fun _ = _ |- _ => cbn in Hc; injection Hc as <- <- <- end.
  match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => destruct (eval_Evar_fun _ _ _ _ _ _ _ _ He) as (b & Hs & ->) end.
  match goal with Hl : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hl end. match goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply eval_expr_Etempvar_val in He; rewrite Hle in He; injection He as <- end.
  match goal with Hc : sem_cast _ _ _ _ = Some ?w |- _ => assert (w = VM) as -> by (unfold tyMSp, tptr, sem_cast in Hc; cbn in Hc; destruct VM; try discriminate Hc; injection Hc as <-; reflexivity) end.
  match goal with Hf : eval_funcall _ _ _ ?fd _ _ _ _, Hff : Genv.find_funct _ _ = Some ?fd |- _ => rename Hf into Hev; pose proof (ex_intro _ b (conj Hs Hff) : resolves lp f fd) as R end.
  destruct Hok as (Hv & Hnt & HM). destruct (Cp _ _ _ _ _ _ Hev R marg (Hnoa m HM) HM Hv Hnt) as (Hv' & Hnt' & HM' & _).
  pose proof (chain_keeps_budget wmotr_floor wmotr_gap_proved wmotr_pole wmotr_poles_proved wmotr_cannon wmotr_cannons_proved _ c1 Hb Hmc) as Hb1.
  destruct (Row _ R m _ _ _ c1 (conj Hv (conj Hnt HM)) Hw P (conj Hv' (conj Hnt' HM')) Hrc Hb1 Hev) as (K & Hw' & (c2 & Hrc2 & Hmc2) & Fr').
  split; [ | split; [ exact Fr' | destruct o as [ x | ]; [ cbn [set_opttemp]; rewrite PTree.gso by congruence; exact Hle | exact Hle ] ] ].
  refine (conj (conj Hv' (conj Hnt' HM')) (conj Hw' (ex_intro _ c2 (conj Hrc2 (conj _ (MarioFoot.MF_trans _ _ _ _ _ K0 (MarioFoot.mf_mono _ _ _ _ _ _ (False_ind _) K))))))).
  exact (rt_trans _ _ _ _ _ Hmc Hmc2).
Qed.
(* `if (t) return 1;' falls through *)
Lemma ret1 : forall le m x ty e t le' m', xs le m (Sifthenelse (Etempvar x ty) (Sreturn e) Sskip) t le' m' Out_normal -> le' = le /\ m' = m.
Proof. intros le m x ty e t le' m' X. inv X. destruct b; match goal with W : xs _ _ _ _ _ _ _ |- _ => inv W end. auto. Qed.
Lemma seqn : forall le m a b t le' m', xs le m (Ssequence a b) t le' m' Out_normal -> exists t1 le1 m1 t2, xs le m a t1 le1 m1 Out_normal /\ xs le1 m1 b t2 le' m' Out_normal.
Proof. intros le m a b t le' m' X. inv X; [ | congruence ]. do 4 eexists. eauto. Qed.
(* what the switch reads *)
Lemma act_in : forall le m v, le ! mario._m = Some VM -> action_sat R_noA m bm ->
  eval_expr G empty_env le m (Efield (Ederef (Etempvar mario._m tyMSp) (Tstruct mario._MarioState noattr)) mario._action tuint) (Vint v) -> In (Int.unsigned v) R_noA_list.
Proof using H12 marg. intros le m v Hle A E. exact (A v (proj2 (air_action_load lp (linked12_LO_mario lp H12) bm le m VM _ Hle marg E))). Qed.
Lemma act_J : forall c0 le m v, J c0 le m -> eval_expr G empty_env le m (Efield (Ederef (Etempvar mario._m tyMSp) (Tstruct mario._MarioState noattr)) mario._action tuint) (Vint v) -> In (Int.unsigned v) R_noA_list.
Proof using H12 marg. intros c0 le m v ((_ & (A & _) & _) & _ & L) E. exact (act_in le m v L A E). Qed.

Notation PR := (FireActRed.PR G).
Lemma pr_sq : forall (P Q : temp_env -> mem -> Prop) a b, sws a = None -> (forall le m t le' m', P le m -> xs le m a t le' m' Out_normal -> Q le' m') -> PR Q b -> PR P (Ssequence a b).
Proof. intros P Q a b E A B. cbn [FireActRed.PR]. rewrite E. exists Q. exact (conj A B). Qed.
Lemma pr_sw : forall (P : temp_env -> mem -> Prop) a b x e y ls, sws a = Some (x, e, y, ls) -> (forall le m v, P le m -> eval_expr G empty_env le m e (Vint v) -> In (Int.unsigned v) R_noA_list) -> PR P (Ssequence a b).
Proof. intros P a b x e y ls E A. cbn [FireActRed.PR]. rewrite E. exact A. Qed.
Definition Hwin := NoAImpliesNoFlyTwelve.mwf_window_linked12 lp H12 bm bc oc0 SafeB Hsyms Sbm Hbc Hoc0.
Definition Lk (l : list (Z * ident)) (c0 : MarioFoot.start) (le : temp_env) (m : mem) : Prop := J c0 le m /\ StatSplit.has_label bm l m.
Section D.
Variable c0 : MarioFoot.start.
Hypothesis Hb : budget_ok (MarioFoot.st_c c0).
Lemma chk_grp : forall l f rt cc t1 ty e le m t le' m', call_pres lp bm (NoA_real bm) MWF f -> StatSplit.grp_cancel_row lp bm MWF l f -> t1 <> mario._m -> Lk l c0 le m ->
  xs le m (Ssequence (Scall (Some t1) (Evar f (Tfunction [tyMSp] rt cc)) [Etempvar mario._m tyMSp]) (Sifthenelse (Etempvar t1 ty) (Sreturn e) Sskip)) t le' m' Out_normal -> J c0 le' m'.
Proof using All.
  intros l f rt cc t1 ty e le m t le' m' Cp Row N (HJ & HL) X. apply seqn in X as (ta & le1 & m1 & tb & X1 & X2). apply ret1 in X2 as (-> & ->).
  refine (call1 (fun m => marg_ok bm [VM] /\ StatSplit.has_label bm l m /\ fresh bm m) f c0 le m rt cc (Some t1) _ _ _ _ Hb HJ (conj marg (conj HL (proj1 (proj2 HJ)))) Cp (fun fd R => Row fd VM R) ltac:(congruence) X1).
Qed.
Lemma chk_air : forall f rt cc t1 ty e le m t le' m', call_pres lp bm (NoA_real bm) MWF f ->
  (f = AIR._check_common_airborne_cancels \/ f = AIR._play_far_fall_sound \/ f = mario_actions_automatic._check_common_automatic_cancels) -> t1 <> mario._m -> J c0 le m ->
  xs le m (Ssequence (Scall (Some t1) (Evar f (Tfunction [tyMSp] rt cc)) [Etempvar mario._m tyMSp]) (Sifthenelse (Etempvar t1 ty) (Sreturn e) Sskip)) t le' m' Out_normal -> J c0 le' m'.
Proof using All.
  intros f rt cc t1 ty e le m t le' m' Cp W N HJ X. apply seqn in X as (ta & le1 & m1 & tb & X1 & X2). apply ret1 in X2 as (-> & ->).
  refine (call1 (fun m => marg_ok bm [VM] /\ fresh bm m) f c0 le m rt cc (Some t1) _ _ _ _ Hb HJ (conj marg (proj1 (proj2 HJ))) Cp (fun fd R => ProRows.air_pro_rows_proved lp H12 bm MWF f fd VM W R) ltac:(congruence) X1).
Qed.
Lemma qs_J : forall fb ty e le m t le' m', J c0 le m ->
  xs le m (Ssequence (Scall (Some MovSplit.MOV._t'2) (Evar MovSplit.MOV._mario_update_quicksand (Tfunction (tyMSp :: tfloat :: nil) tuint cc_default)) (Etempvar mario._m tyMSp :: Econst_single fb tfloat :: nil))
    (Sifthenelse (Etempvar MovSplit.MOV._t'2 ty) (Sreturn e) Sskip)) t le' m' Out_normal -> J c0 le' m'.
Proof using All.
  intros fb ty e le m t le' m' (HF & Fr & Hle) X. apply seqn in X as (ta & le1 & m1 & tb & X1 & X2). apply ret1 in X2 as (-> & ->).
  destruct (MovSplit.qs_call lp H12 bm MWF Sbm Hwin fb c0 VM le m _ _ _ _ HF Fr Hle marg X1) as (_ & -> & HF' & Fr').
  split; [ exact HF' | split; [ exact Fr' | rewrite PTree.gso by discriminate; exact Hle ] ].
Qed.
Ltac sw := eapply pr_sw; [ vm_compute; reflexivity | ].
Lemma pr_sta : PR (Lk StatSplit.sta_case_list c0) (fn_body mario_actions_stationary.f_mario_execute_stationary_action).
Proof using All.
  unfold mario_actions_stationary.f_mario_execute_stationary_action; cbn [fn_body].
  apply (pr_sq _ (J c0)); [ reflexivity | | ].
  { intros le m t le' m' H X. refine (chk_grp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H X); [ | exact (StaCan.sta_cancel_proved lp H12 Hdma Hsq Hsqf Hls bm Sbm MWF) | discriminate ].
    refine (sta_call_pres lp (linked12_LO_sta lp H12) bm (NoA_real bm) MWF Hnoa (StatLeaves.sta_leaves_linked12 lp H12 bm bc oc0 SafeB Hsyms Sbm Hbc Hoc0 Hsq Hls Hdma) _ _); vm_compute; reflexivity. }
  apply (pr_sq _ (J c0)); [ reflexivity | | ]; [ intros le m t le' m' H X; exact (qs_J _ _ _ _ _ _ _ _ H X) | sw; exact (act_J c0) ].
Qed.
Lemma pr_obj : PR (Lk StatSplit.obj_case_list c0) (fn_body mario_actions_object.f_mario_execute_object_action).
Proof using All.
  unfold mario_actions_object.f_mario_execute_object_action; cbn [fn_body].
  apply (pr_sq _ (J c0)); [ reflexivity | | ].
  { intros le m t le' m' H X. refine (chk_grp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H X); [ | exact (StCan.obj_cancel_proved lp H12 Hdma Hsq Hsqf bm Sbm MWF) | discriminate ].
    refine (obj_call_pres lp (linked12_LO_obj lp H12) bm (NoA_real bm) MWF Hnoa (StatLeaves.obj_leaves_linked12 lp H12 bm bc oc0 SafeB Hsyms Sbm Hbc Hoc0 Hsq Hls Hdma) _ _); vm_compute; reflexivity. }
  apply (pr_sq _ (J c0)); [ reflexivity | | ]; [ intros le m t le' m' H X; exact (qs_J _ _ _ _ _ _ _ _ H X) | sw; exact (act_J c0) ].
Qed.
Lemma pr_mov : PR (Lk MovSplit.mov_case_list c0) (fn_body mario_actions_moving.f_mario_execute_moving_action).
Proof using All.
  unfold mario_actions_moving.f_mario_execute_moving_action; cbn [fn_body].
  apply (pr_sq _ (J c0)); [ reflexivity | | ].
  { intros le m t le' m' H X. refine (chk_grp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H X); [ | exact (MvCan.mov_cancel_proved lp H12 Hdma Hsq Hsqf bm Sbm MWF) | discriminate ].
    refine (mov_call_pres lp (linked12_LO_mov lp H12) bm (NoA_real bm) MWF Hnoa (MovLeaves.mov_leaves_linked12 lp H12 bm bc oc0 SafeB Hsyms Sbm Hbc Hoc0 Hsq Hls Hdma) _ _); vm_compute; reflexivity. }
  apply (pr_sq _ (J c0)); [ reflexivity | | ]; [ intros le m t le' m' H X; exact (qs_J _ _ _ _ _ _ _ _ H X) | sw; exact (act_J c0) ].
Qed.
Lemma pr_cut : PR (Lk StatSplit.cut_case_list c0) (fn_body mario_actions_cutscene.f_mario_execute_cutscene_action).
Proof using All.
  unfold mario_actions_cutscene.f_mario_execute_cutscene_action; cbn [fn_body].
  apply (pr_sq _ (J c0)); [ reflexivity | | ].
  { intros le m t le' m' H X. refine (chk_grp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H X); [ | exact (StatSplit.cifq_row lp H12 bm MWF) | discriminate ].
    refine (cut_call_pres lp (linked12_LO_cut lp H12) bm (NoA_real bm) MWF Hnoa (StatLeaves.cut_leaves_linked12 lp H12 bm bc oc0 SafeB Hsyms Sbm Hbc Hoc0 Hsq Hls Hdma) _ _); vm_compute; reflexivity. }
  sw; exact (act_J c0).
Qed.
Lemma air_cp : forall f, CensusV2.mem_id f airborne_callee_ids = true -> call_pres lp bm (NoA_real bm) MWF f.
Proof using All.
  intros f M fd m0 v0 t0 m1 r0 Ev R Mg HN HM V A.
  exact (tabled_call_pres lp (linked12_LO_air lp H12) bm (NoA_real bm) MWF Hnoa (NoAImpliesNoFlyTwelve.air_leaves_linked12 lp H12 bm bc oc0 SafeB Hsyms Sbm Hbc Hoc0 Hsq Hls Hdma) f fd m0 v0 t0 m1 r0 Ev M R Mg HN HM V A).
Qed.
Lemma pr_air : PR (J c0) (fn_body mario_actions_airborne.f_mario_execute_airborne_action).
Proof using All.
  unfold mario_actions_airborne.f_mario_execute_airborne_action; cbn [fn_body].
  apply (pr_sq _ (J c0)); [ reflexivity | | ].
  { intros le m t le' m' H X. refine (chk_air AIR._check_common_airborne_cancels _ _ _ _ _ _ _ _ _ _ _ (or_introl eq_refl) _ H X); [ refine (air_cp _ _); vm_compute; reflexivity | discriminate ]. }
  apply (pr_sq _ (J c0)); [ reflexivity | | ]; [ | sw; exact (act_J c0) ].
  intros le m t le' m' H X. refine (call1 (fun m => marg_ok bm [VM] /\ fresh bm m) AIR._play_far_fall_sound c0 le m _ _ None _ _ _ _ Hb H (conj marg (proj1 (proj2 H))) (air_cp AIR._play_far_fall_sound ltac:(vm_compute; reflexivity))
    (fun fd R => ProRows.air_pro_rows_proved lp H12 bm MWF _ fd VM (or_intror (or_introl eq_refl)) R) ltac:(discriminate) X).
Qed.
Lemma pr_aut : PR (J c0) (fn_body mario_actions_automatic.f_mario_execute_automatic_action).
Proof using All.
  unfold mario_actions_automatic.f_mario_execute_automatic_action; cbn [fn_body].
  apply (pr_sq _ (J c0)); [ reflexivity | | ].
  { intros le m t le' m' H X. refine (chk_air _ _ _ _ _ _ _ _ _ _ _ _ (or_intror (or_intror eq_refl)) _ H X); [ | discriminate ].
    refine (aut_call_pres lp (linked12_LO_aut lp H12) bm (NoA_real bm) MWF Hnoa (NoAImpliesNoFlyTwelve.auto_leaves_linked12 lp H12 bm bc oc0 SafeB Hsyms Sbm Hbc Hoc0 Hsq Hls Hdma) _ _); vm_compute; reflexivity. }
  apply (pr_sq _ (fun le m => le ! mario._m = Some VM /\ action_sat R_noA m bm)); [ reflexivity | | ]; [ | sw; intros le m v (L & A) E; exact (act_in le m v L A E) ].
  intros le m t le' m' ((_ & (A & _) & _) & _ & L) X. destruct (AutoSplit.qsd_eff lp (linked12_LO_mario lp H12) bm le m _ _ _ _ VM L marg X) as (-> & _ & St). split; [ exact L | ].
  intros v Lv. apply A. rewrite <- Lv. symmetry. eapply Mem.load_store_other; [ exact St | right; left; cbn; unfold QSD_OFF; lia ].
Qed.
End D.
Theorem disp_keeps : forall d, In d DISP5 -> forall fd m t m' vr c, resolves lp d fd -> evf m fd [VM] t m' vr ->
  mem_ok_lp bm MWF m -> fworld lp bm m -> fresh bm m -> grp_ok bm d m -> read_cells bm m c -> budget_ok c -> FireActIn.st2 lp bm m -> FireActOne.Good bm m' -> FirePf.dry bm m -> FirePf.dry bm m'.
Proof using All.
  intros d Hd fd m t m' vr c R Ev Ok FW Fr Gr Rc Bc ST Gm D. pose proof Ok as (_ & _ & HM).
  set (c0 := MarioFoot.Build_start c m).
  assert (HF : FSc c0 m) by exact (FS_start lp bm MWF c m Ok FW Rc).
  assert (X : exists f, fbody d = Some f /\ fn_vars f = [] /\ fn_params f = [(mario._m, tyMSp)] /\ exists P, PR P (fn_body f) /\ forall le, le ! mario._m = Some VM -> P le m).
  { assert (W : forall l le, StatSplit.lab_total d l = true -> le ! mario._m = Some VM -> Lk l c0 le m)
      by (intros l le T L; exact (conj (conj HF (conj Fr L)) (StatSplit.grp_has_label lp bm d l m T FW Gr))).
    assert (W0 : forall le, le ! mario._m = Some VM -> J c0 le m) by (intros le L; exact (conj HF (conj Fr L))).
    unfold DISP5 in Hd. cbn [In] in Hd. destruct Hd as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]].
    - exists mario_actions_stationary.f_mario_execute_stationary_action. split; [ vm_compute; reflexivity | split; [ reflexivity | split; [ reflexivity | ] ] ]. eexists. split; [ exact (pr_sta c0 Bc) | intros le; apply W; vm_compute; reflexivity ].
    - exists mario_actions_moving.f_mario_execute_moving_action. split; [ vm_compute; reflexivity | split; [ reflexivity | split; [ reflexivity | ] ] ]. eexists. split; [ exact (pr_mov c0 Bc) | intros le; apply W; vm_compute; reflexivity ].
    - exists mario_actions_airborne.f_mario_execute_airborne_action. split; [ vm_compute; reflexivity | split; [ reflexivity | split; [ reflexivity | ] ] ]. eexists. split; [ exact (pr_air c0 Bc) | exact W0 ].
    - exists mario_actions_cutscene.f_mario_execute_cutscene_action. split; [ vm_compute; reflexivity | split; [ reflexivity | split; [ reflexivity | ] ] ]. eexists. split; [ exact (pr_cut c0 Bc) | intros le; apply W; vm_compute; reflexivity ].
    - exists mario_actions_automatic.f_mario_execute_automatic_action. split; [ vm_compute; reflexivity | split; [ reflexivity | split; [ reflexivity | ] ] ]. eexists. split; [ exact (pr_aut c0 Bc) | exact W0 ].
    - exists mario_actions_object.f_mario_execute_object_action. split; [ vm_compute; reflexivity | split; [ reflexivity | split; [ reflexivity | ] ] ]. eexists. split; [ exact (pr_obj c0 Bc) | intros le; apply W; vm_compute; reflexivity ]. }
  destruct X as (f & Fb & Vs & Ps & P & HP & HP0). pose proof (FireAct.fb_res lp H12 d f Fb fd R) as ->.
  destruct (MovSplit.fc_entry_r G m f [VM] t m' vr Vs Ev) as (le0 & le' & t' & out & B & X & _).
  assert (L0 : le0 ! mario._m = Some VM) by (rewrite Ps in B; cbn [bind_parameter_temps] in B; injection B as <-; apply PTree.gss).
  destruct (red_ok G _ _ _ _ _ _ _ _ HP (HP0 le0 L0) X) as (n & In0 & Y).
  destruct (FireInt.sym_ex lp H12 _ FireInt.sy1) as (gb & Sgb). destruct (FireInt.sym_ex lp H12 _ FireInt.sy2) as (ab & Sab).
  destruct (FireInt.sym_ex lp H12 _ FireInt.sy3) as (tb & Stb). destruct (FireInt.sym_ex lp H12 _ FireActIn.sy_rb) as (rb & Srb).
  assert (HQ : forall b, SafeB b -> ~ QB lp b) by (intros b; exact (mwf_real_aud_safe lp bm bc oc0 SafeB m b HM)).
  assert (X0 : exists yx, Xok G SafeB rb yx /\ Iv lp bm gb ab tb rb yx SafeB 6496 (KA bm rb) m) by (eapply FireActIn.iv_start; try eassumption; exact (proj1 (proj2 Fr))). destruct X0 as (yx & Xo & I0).
  assert (I1 : Iv lp bm gb ab tb rb yx SafeB 6496 (KA bm rb) m').
  { refine (FireAct.disp_dry lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Xo Hsyms HQ _ _ d n f Hd In0 Fb VM (fun b o E => ltac:(rewrite E in marg; exact marg)) le0 m t' le' m' out B Y I0 Gm).
    - exact (FireActLeaf.leaves_ok lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Xo Hsyms HQ Hls Hsq Hdma).
    - exact (FireActSpawn.spawn_fg lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Xo Hsyms HQ). }
  destruct I1 as (_ & _ & (v & L & p & -> & Z0) & ((i & Li & Ni) & _) & _). split; [ exists p; exact (conj L Z0) | exists i; exact (conj Li Ni) ].
Qed.
(* no action of R_noA is in the submerged group *)
Lemma sub_no : forall m, fworld lp bm m -> grp_ok bm mario._mario_execute_submerged_action m -> False.
Proof. intros m (A & _) (a & La & Ha). exact (NaSplit.R_noA_not_sub a (A a La) Ha). Qed.
End S.

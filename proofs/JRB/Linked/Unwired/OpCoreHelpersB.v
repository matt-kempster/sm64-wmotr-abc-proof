(* OpCoreHelpersB.v -- 70-TU Contract for `apply_slope_accel` (`|fv0| <= 340`,
   exact `is_flat` / `sa_max * (S_ub + 1/131072) + 1/16384` delta, circular `gSineTable`
   Pythagoras, and `Mem.unchanged_on` preserving `faceAngle[1]/pos/action`).
   NO `JRBTopAssembly`. 0 `Admitted`, 0 custom axioms, <= 250L. *)
From Coq Require Import Bool ZArith Reals List String Lia Lra Psatz PArith.BinPos. Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Generic_fmt Core.FLT Core.Round_pred Core.Round_NE IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario mario_actions_moving math_util.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpOutsideSaveCore OpGSineTable OpHSpeedCeiling120 OpClightHSpeedCore OpClightHSpeedHelpers OpClightHSpeedAirSwim OpClightHSpeedAirCommon OpClightHSpeedSlope OpClightHSpeedSlideHelpers OpTopTrueSpeedInvA OpCoreHelpersA OpCoreHelpersB0.
Local Open Scope Z_scope.
Local Opaque jrb_linked_core jrb_linked_full_70 mario.prog mario_actions_moving.prog math_util.prog prog_comp_env.
Local Notation f32_R x := (Binary.B2R 24 128 x). Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

Theorem op_70_apply_slope_accel_contract :
  forall lp m b_save bm om b_pool bf ofl bsin ftype fv0 nx nz yaw S_ub sa_max is_flat t m' vres,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin -> bsin <> bm -> bf <> bm ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned -> Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned ->
    gSineTable_intact m bsin ->
    Mem.load Mint16signed m bm (Ptrofs.unsigned om + 46) = Some (Vint yaw) ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) -> jrb_floor_no_sand_wind ftype ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 28) = Some (Vsingle nx) ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 36) = Some (Vsingle nz) ->
    f32_fin nx -> f32_fin nz -> (0 <= S_ub <= 10001 / 10000)%R ->
    (f32_R nx * f32_R nx + f32_R nz * f32_R nz + / 2097152 <= S_ub * S_ub)%R ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv0) ->
    f32_fin fv0 -> (Rabs (f32_R fv0) <= 340)%R ->
    (is_flat = true -> forall t0 m0 vr, eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_mario_floor_is_slope) [Vptr bm om] t0 m0 vr -> vr = Vint Int.zero) ->
    (1700001 / 1000000 <= sa_max <= 5300001 / 1000000)%R ->
    (forall t0 m0 i, eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_mario_get_floor_class) [Vptr bm om] t0 m0 (Vint i) ->
      (Int.unsigned (Int.sign_ext 16 i) = 19 -> (5300001 / 1000000 <= sa_max)%R) /\ (Int.unsigned (Int.sign_ext 16 i) = 20 -> (2700001 / 1000000 <= sa_max)%R)) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_moving.f_apply_slope_accel) [Vptr bm om] t m' vres ->
    Mem.unchanged_on (fun b o => b <> bm \/ (o < Ptrofs.unsigned om + 56 \/ Ptrofs.unsigned om + 58 <= o) /\ (o < Ptrofs.unsigned om + 72 \/ Ptrofs.unsigned om + 96 <= o)) m m' /\
    exists fv' vx' vz' : float32,
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 88) = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 92) = Some (Vsingle vz') /\
      f32_fin fv' /\ (is_flat = true -> fv' = fv0) /\
      (Rabs (f32_R fv' - f32_R fv0) <= sa_max * (S_ub + / 131072) + / 8192)%R /\
      f32_fin vx' /\ f32_fin vz' /\ (Rabs (f32_R vx') <= Rabs (f32_R fv'))%R /\ (Rabs (f32_R vz') <= Rabs (f32_R fv'))%R /\
      (f32_R vx' * f32_R vx' + f32_R vz' * f32_R vz' <= (10001 / 10000) * (f32_R fv' * f32_R fv') + (1 / 64) * Rabs (f32_R fv') + 1 / 1024)%R.
Proof.
  intros lp m b_save bm om b_pool bf ofl bsin ftype fv0 nx nz yaw S_ub sa_max is_flat t m' vres
    H70 Habi Hsym Hne_sin Hne_fl Hom Hofl Hsin Lyaw Hfl Hft Hnsw Hnx Hnz Hfnx Hfnz Hsub Hn_ub Hfv0 Hffv0 Hfv0_rg Hflat Hsa_rg Hfc_cls Hfc.
  destruct (jrb_70_has_ms_hspeed_cenv lp H70) as (cm & cs & cv & Hcm & _&_& Hfo_sy &_&_& Hfo_fa & Hfo_vel & Hfo_fv & Hfo_svx & Hfo_svz & Hfo_fl &_& Hcs &_& Hfo_n & Hcv & Hfo_nx &_& Hfo_nz).
  destruct (jrb_70_resolves_hspeed_fns lp H70) as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& Hr_gfc & Hr_fis &_&_& Hr_sand & Hr_wind &_& Hr_sqrtf).
  destruct (op_70_hspeed_helpers_readonly lp H70) as (_&_&_&_&_&_& Hro_gfc & Hro_fis).
  pose proof (fun mX HflX HftX => op_70_no_wind_sand lp mX bm om bf ofl ftype H70 Hom Hofl HflX HftX Hnsw) as Hnws.
  clear H70; destruct (eval_funcall_no_vars_ret _ _ mario_actions_moving.f_apply_slope_accel _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex & _); cbn in Hbp; inv Hbp;
    cbn [fn_body mario_actions_moving.f_apply_slope_accel] in Hex; match type of Hex with exec_stmt _ _ _ ?LE _ _ _ _ _ _ => set (le0 := LE) in Hex end.
  assert (Hlm0 : le0 ! mario_actions_moving._m = Some (Vptr bm om)) by reflexivity.
  destruct hsp_f32_consts as ([Hf0 Hv0] & _); destruct hsp_walk_f32_consts as ([Hf53 H53] & [Hf27 H27] & [Hf17 H17] & _).
  destruct (exec_seq_inv Hex) as [(?&le1&m1&?& _ & Hset_fl & Hex1) | [Hn Hset_fl]]; [| destruct (exec_set_inv Hset_fl) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hset_fl) as (vfl & Hvfl & _ & -> & -> & _); pose proof (hsp_eval_ptr_field_read _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fl ltac:(lia) Hom Hlm0 Hfl _ Hvfl) as ->.
  destruct (exec_seq_inv Hex1) as [(?&le2&m2&?& _ & Hsteep & Hex2) | [Hn Hsteep]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsteep]; reflexivity].
  assert (Hm2 : exists st : float32, m2 = m /\ f32_fin st /\ (0 <= f32_R st <= S_ub + / 131072)%R /\ le2 ! mario_actions_moving._m = Some (Vptr bm om) /\ le2 ! mario_actions_moving._steepness = Some (Vsingle st)).
  { clear -Habi Hcs Hfo_n Hcv Hfo_nx Hfo_nz Hr_sqrtf Hofl Hnx Hnz Hfnx Hfnz Hsub Hn_ub Hlm0 Hsteep.
    destruct (exec_seq_inv Hsteep) as [(?&?&?&?& _ & Hsq_c & Hsq_s) | [Hn Hsq_c]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsq_c]; reflexivity].
    destruct (exec_seq_inv Hsq_c) as [(?&?&?&?& _ & S0 & R1) | [Hn S0]]; [| destruct (exec_set_inv S0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S0) as (v21 & Hv21 & _ & -> & -> & _);
    assert (E21 : Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + (28 + 0)) = Some v21) by (eapply hsp_eval_normal_field_read; [exact Hcs | exact Hfo_n | exact Hcv | exact Hfo_nx | lia | exact Hofl | apply PTree.gss | exact Hv21]); cbn [Z.add] in E21; rewrite Hnx in E21; inv E21;
    destruct (exec_seq_inv R1) as [(?&?&?&?& _ & S1 & R2) | [Hn S1]]; [| destruct (exec_set_inv S1) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S1) as (v22 & Hv22 & _ & -> & -> & _);
    assert (E22 : Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + (28 + 0)) = Some v22) by (eapply hsp_eval_normal_field_read; [exact Hcs | exact Hfo_n | exact Hcv | exact Hfo_nx | lia | exact Hofl | | exact Hv22]; rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); apply PTree.gss); cbn [Z.add] in E22; rewrite Hnx in E22; inv E22;
    destruct (exec_seq_inv R2) as [(?&?&?&?& _ & S2 & R3) | [Hn S2]]; [| destruct (exec_set_inv S2) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S2) as (v23 & Hv23 & _ & -> & -> & _);
    assert (E23 : Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + (28 + 8)) = Some v23) by (eapply hsp_eval_normal_field_read; [exact Hcs | exact Hfo_n | exact Hcv | exact Hfo_nz | lia | exact Hofl | | exact Hv23]; repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); apply PTree.gss); replace (28 + 8) with 36 in E23 by lia; rewrite Hnz in E23; inv E23;
    destruct (exec_seq_inv R3) as [(?&?&?&?& _ & S3 & Hc) | [Hn S3]]; [| destruct (exec_set_inv S3) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S3) as (v24 & Hv24 & _ & -> & -> & _);
    assert (E24 : Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + (28 + 8)) = Some v24) by (eapply hsp_eval_normal_field_read; [exact Hcs | exact Hfo_n | exact Hcv | exact Hfo_nz | lia | exact Hofl | | exact Hv24]; repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); apply PTree.gss); replace (28 + 8) with 36 in E24 by lia; rewrite Hnz in E24; inv E24;
    destruct (exec_call_inv Hc) as (?&?&?& vf & va & fd & vr & Hcf & Ha & Hargs & Hff & _ & Hfc_sq & -> & _); cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_sqrtf Ha Hff) as ->;
    inv Hargs; lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end;
    lazymatch goal with Hx : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv Hx; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul (Etempvar mario_actions_moving._t'21 _) _ _) _ |- _ => inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'21 _) _ |- _ => inv H2; [lazymatch goal with E : _ ! mario_actions_moving._t'21 = Some _ |- _ => repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in E; inv E end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'22 _) _ |- _ => inv H2; [lazymatch goal with E : _ ! mario_actions_moving._t'22 = Some _ |- _ => repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in E; inv E end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; inv Hs end end;
      lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul (Etempvar mario_actions_moving._t'23 _) _ _) _ |- _ => inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'23 _) _ |- _ => inv H2; [lazymatch goal with E : _ ! mario_actions_moving._t'23 = Some _ |- _ => repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in E; inv E end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'24 _) _ |- _ => inv H2; [lazymatch goal with E : _ ! mario_actions_moving._t'24 = Some _ |- _ => rewrite PTree.gss in E; inv E end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; inv Hs end end;
      lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_add_f32 in Hs; inv Hs end end;
    lazymatch goal with Hc0 : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc0; rewrite hsp_sem_cast_f32 in Hc0; inv Hc0 end; inv Hfc_sq;
    destruct (hsp_f32_steepness_sq_Smax nx nz S_ub Hfnx Hfnz Hsub Hn_ub) as [Hfsq Hsq_rg];
    destruct (op_sqrtf_eval_bound (globalenv lp) b_save bm b_pool _ _ m _ _ _ S_ub Habi ltac:(eassumption) Hfsq Hsq_rg ltac:(lra)) as (-> & -> & st & -> & Hfst & Hst_rg);
    destruct (exec_set_inv Hsq_s) as (vst & Hvst & _ & -> & -> & _); cbn [set_opttemp] in *;
    inv Hvst; [lazymatch goal with E : _ ! mario_actions_moving._t'1 = Some _ |- _ => rewrite PTree.gss in E; inv E end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
    exists st; repeat split; try reflexivity; try exact Hfst; try exact (proj1 Hst_rg); try exact (proj2 Hst_rg); repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hlm0. }
  destruct Hm2 as (st & -> & Hfst & Hst_rg & Hm_le2 & Hst_le2).
  destruct (exec_seq_inv Hex2) as [(?&le3&m3&?& _ & Hs_ny & Hex3) | [Hn Hs_ny]]; [| destruct (exec_set_inv Hs_ny) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv Hs_ny) as (?&_&_&->&->&_).
  destruct (exec_seq_inv Hex3) as [(?&le4&m4&?& _ & Hs_dy & Hex4) | [Hn Hs_dy]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hs_dy]; reflexivity].
  assert (Hm4 : m4 = m /\ le4 ! mario_actions_moving._m = Some (Vptr bm om) /\ le4 ! mario_actions_moving._steepness = Some (Vsingle st))
    by (destruct (exec_seq_inv Hs_dy) as [(?&?&?&?& _ & S0 & S1) | [Hn S0]]; [destruct (exec_set_inv S0) as (?&_&_&->&->&_); destruct (exec_seq_inv S1) as [(?&?&?&?& _ & S1a & S2) | [Hn S1a]]; [destruct (exec_set_inv S1a) as (?&_&_&->&->&_); destruct (exec_set_inv S2) as (?&_&_&->&->&_); repeat split; repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); assumption | destruct (exec_set_inv S1a) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))] | destruct (exec_set_inv S0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]).
  destruct Hm4 as (-> & Hm_le4 & Hst_le4).
  destruct (exec_seq_inv Hex4) as [(?&le5&m5&?& _ & Hsl_s & Hex5) | [Hn Hsl_s]]; [| exfalso; apply Hn; eapply stmt_is_normal_sw_sound; [| exact Hsl_s]; reflexivity].
  assert (Hm5 : Mem.unchanged_on (fun b o => b <> bm \/ o < Ptrofs.unsigned om + 84 \/ Ptrofs.unsigned om + 88 <= o) m m5 /\
    le5 ! mario_actions_moving._m = Some (Vptr bm om) /\ exists fv1 : float32,
      Mem.load Mfloat32 m5 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv1) /\ f32_fin fv1 /\
      (is_flat = true -> fv1 = fv0) /\ (Rabs (f32_R fv1 - f32_R fv0) <= sa_max * (S_ub + / 131072) + / 8192)%R).
  { clear -Hcm Hfo_fv Hr_fis Hr_gfc Hro_fis Hro_gfc Hom Hfv0 Hffv0 Hfv0_rg Hflat Hsa_rg Hfc_cls Hf0 Hv0 Hf53 H53 Hf27 H27 Hf17 H17 Hfst Hst_rg Hsub Hm_le4 Hst_le4 Hsl_s.
    destruct (exec_seq_inv Hsl_s) as [(?&?&?&?& _ & Hc_fis & Hif_fis) | [Hn Hc_fis]]; [| destruct (exec_call_inv Hc_fis) as (?&?&?&?&?&?&?& _&_&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_call_inv Hc_fis) as (?&?&?& vf & va & fd & vr & Hcf & Ha & Hargs & Hff & _ & Hfc0 & -> & _); cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_fis Ha Hff) as ->; pose proof (Hro_fis _ _ _ _ _ Hfc0) as ->.
    inv Hargs; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._m _) _ |- _ => inv H1; [rewrite Hm_le4 in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end.
    cbn [set_opttemp] in *; destruct (exec_if_inv Hif_fis) as (vc & b_fis & Hec & Hbc & Hbr_fis); destruct b_fis.
    2: destruct (exec_skip_inv Hbr_fis) as (_&->&->&_); repeat match goal with |- _ /\ _ => split end; [apply Mem.unchanged_on_refl | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le4 | exists fv0; repeat match goal with |- _ /\ _ => split end; [exact Hfv0 | exact Hffv0 | intros _; reflexivity | rewrite Rminus_diag, Rabs_R0; clear -Hsa_rg Hsub; nra]].
    assert (Hnf : is_flat <> true) by (intros Hf; pose proof (Hflat Hf _ _ _ Hfc0) as ->; inv Hec; [lazymatch goal with E : _ ! mario_actions_moving._t'5 = Some _ |- _ => rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; unfold bool_val, classify_bool in Hbc; cbn in Hbc; rewrite Int.eq_true in Hbc; discriminate).
    destruct (exec_seq_inv Hbr_fis) as [(?&?&?&?& _ & Hs_sc & R1) | [Hn Hs_sc]]; [| destruct (exec_set_inv Hs_sc) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv Hs_sc) as (vsc & Hvsc & _ & -> & -> & _); inv Hvsc; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end.
    destruct (exec_seq_inv R1) as [(?&le_sc&m_sc&?& _ & Hgfc & R2) | [Hn Hgfc]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hgfc]; reflexivity].
    assert (Hsc : m_sc = m /\ le_sc ! mario_actions_moving._m = Some (Vptr bm om) /\ le_sc ! mario_actions_moving._steepness = Some (Vsingle st) /\
      exists sci : int, le_sc ! mario_actions_moving._slopeClass = Some (Vint sci) /\ (Int.unsigned sci = 19 -> (5300001 / 1000000 <= sa_max)%R) /\ (Int.unsigned sci = 20 -> (2700001 / 1000000 <= sa_max)%R)).
    { destruct (exec_seq_inv Hgfc) as [(?&le_g1&m_g1&?& _ & Hg1 & Hg2) | [Hn Hg1]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hg1]; reflexivity].
      assert (Hg1r : m_g1 = m /\ le_g1 ! mario_actions_moving._m = Some (Vptr bm om) /\ le_g1 ! mario_actions_moving._steepness = Some (Vsingle st) /\ le_g1 ! mario_actions_moving._slopeClass = Some (Vint Int.zero)).
      { destruct (exec_seq_inv Hg1) as [(?&?&?&?& _ & S0 & Hif0) | [Hn S0]]; [| destruct (exec_set_inv S0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S0) as (?&_&_&->&->&_);
        destruct (exec_if_inv Hif0) as (?&[]&_&_&Hb0); [destruct (exec_seq_inv Hb0) as [(?&?&?&?& _ & S1 & S2) | [Hn S1]]; [destruct (exec_set_inv S1) as (?&_&_&->&->&_); destruct (exec_set_inv S2) as (?&_&_&->&->&_) | destruct (exec_set_inv S1) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))] | destruct (exec_set_inv Hb0) as (?&_&_&->&->&_)];
        repeat split; repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); try assumption; rewrite PTree.gss; reflexivity. }
      destruct Hg1r as (-> & Hm_g1 & Hst_g1 & Hsc_g1); destruct (exec_if_inv Hg2) as (?&[]&_&_&Hb2);
      [destruct (exec_seq_inv Hb2) as [(?&?&?&?& _ & Hc2 & Hs2) | [Hn Hc2]]; [| destruct (exec_call_inv Hc2) as (?&?&?&?&?&?&?& _&_&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))];
       destruct (exec_call_inv Hc2) as (?&?&?& vf2 & va2 & fd2 & vr2 & Hcf2 & Ha2 & Hargs2 & Hff2 & _ & Hfc2 & -> & _); cbn [typeof classify_fun] in Hcf2; inv Hcf2; pose proof (ose_call_resolve_lp Hr_gfc Ha2 Hff2) as ->; pose proof (Hro_gfc _ _ _ _ _ Hfc2) as ->;
       inv Hargs2; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._m _) _ |- _ => inv H1; [rewrite Hm_g1 in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end;
       destruct (exec_set_inv Hs2) as (vs2 & Hvs2 & _ & -> & -> & _); cbn [set_opttemp] in *; inv Hvs2; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'2 _) _ |- _ => inv H1; [lazymatch goal with E : _ ! mario_actions_moving._t'2 = Some _ |- _ => rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; lazymatch goal with Hc : sem_cast ?V _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; destruct V as [|i| | | |]; try discriminate; inv Hc end;
       destruct (Hfc_cls _ _ _ Hfc2) as [H19 H20]; repeat split; [repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_g1 | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hst_g1 | exists (Int.sign_ext 16 i); repeat split; [apply PTree.gss | exact H19 | exact H20]]
      |destruct (exec_skip_inv Hb2) as (_&->&->&_); repeat split; try assumption; exists Int.zero; repeat split; [exact Hsc_g1 | intros E; vm_compute in E; discriminate | intros E; vm_compute in E; discriminate]]. }
    destruct Hsc as (-> & Hm_sc & Hst_sc & sci & Hsci & Hsc19 & Hsc20).
    destruct hsp_f32_27_17 as [H27_t H17_t].
    assert (Hsw_ok : forall tS leS mS outS, exec_stmt function_entry2 (globalenv lp) empty_env le_sc m (Sswitch (Etempvar mario_actions_moving._slopeClass tshort) (LScons (Some 19) (Ssequence (Sset mario_actions_moving._slopeAccel (Econst_single (Float32.of_bits (Int.repr 1084856730)) tfloat)) Sbreak) (LScons (Some 20) (Ssequence (Sset mario_actions_moving._slopeAccel (Econst_single (Float32.of_bits (Int.repr 1076677837)) tfloat)) Sbreak) (LScons None (Ssequence (Sset mario_actions_moving._slopeAccel (Econst_single (Float32.of_bits (Int.repr 1071225242)) tfloat)) Sbreak) (LScons (Some 21) (Ssequence (Sset mario_actions_moving._slopeAccel (Econst_single (Float32.of_bits (Int.repr 0)) tfloat)) Sbreak) LSnil))))) tS leS mS outS ->
      outS = Out_normal /\ mS = m /\ leS ! mario_actions_moving._m = Some (Vptr bm om) /\ leS ! mario_actions_moving._steepness = Some (Vsingle st) /\ exists sa : float32, leS ! mario_actions_moving._slopeAccel = Some (Vsingle sa) /\ f32_fin sa /\ (0 <= f32_R sa <= sa_max)%R).
    { intros tS leS mS outS Hsw; inv Hsw; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar mario_actions_moving._slopeClass _) _ |- _ => inv He; [rewrite Hsci in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      lazymatch goal with Hs : sem_switch_arg _ _ = Some _ |- _ => cbn [tshort typeof sem_switch_arg classify_switch] in Hs; inv Hs end;
      unfold select_switch in *; cbn [select_switch_case select_switch_default] in *;
      destruct (zeq 19 (Int.unsigned sci)) as [E19|]; [| destruct (zeq 20 (Int.unsigned sci)) as [E20|]; [| destruct (zeq 21 (Int.unsigned sci)) as [E21|]]];
      cbn [select_switch_case select_switch_default seq_of_labeled_statement] in *;
      lazymatch goal with Hexs : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ (Econst_single ?C tfloat)) Sbreak) _) _ _ _ _ |- _ =>
        destruct (exec_seq_inv Hexs) as [(?&?&?&?& _ & Hsb & _) | [Hn Hsb]]; [destruct (exec_seq_inv Hsb) as [(?&?&?&?& _ & _ & Hbr) | [Hn1 Hs0]]; [inv Hbr | destruct (exec_set_inv Hs0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn1 Ho))] | destruct (exec_seq_inv Hsb) as [(?&?&?&?& _ & Hs0 & Hbr) | [Hn1 Hs0]]; [destruct (exec_set_inv Hs0) as (vsa & Hvsa & _ & -> & -> & _); inv Hvsa; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; inv Hbr; cbn [outcome_switch]; repeat match goal with |- _ /\ _ => split end; [reflexivity | reflexivity | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_sc | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hst_sc | exists C; repeat match goal with |- _ /\ _ => split end; [apply PTree.gss | assumption | lra | try (assert (Hsa1 : (5300001 / 1000000 <= sa_max)%R) by (apply Hsc19; lia); lra); try (assert (Hsa2 : (2700001 / 1000000 <= sa_max)%R) by (apply Hsc20; lia); lra); lra]] | destruct (exec_set_inv Hs0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn1 Ho))]] end. }
    destruct (exec_seq_inv R2) as [(?&le_sw&m_sw&?& _ & Hsw & R3) | [Hn Hsw]]; [| destruct (Hsw_ok _ _ _ _ Hsw) as (Ho & _); exact (False_ind _ (Hn Ho))]; destruct (Hsw_ok _ _ _ _ Hsw) as (_ & -> & Hm_sw & Hst_sw & sa & Hsa_sw & Hfsa & Hsa_b).
    destruct (exec_seq_inv R3) as [(?&le_dy&m_dy&?& _ & Hdy & Hupd) | [Hn Hdy]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hdy]; reflexivity].
    assert (Hdy_r : m_dy = m /\ le_dy ! mario_actions_moving._m = Some (Vptr bm om) /\ le_dy ! mario_actions_moving._steepness = Some (Vsingle st) /\ le_dy ! mario_actions_moving._slopeAccel = Some (Vsingle sa))
      by (destruct (exec_if_inv Hdy) as (?&[]&_&_&Hb); destruct (exec_set_inv Hb) as (?&_&_&->&->&_); repeat split; rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); assumption).
    destruct Hdy_r as (-> & Hm_dy & Hst_dy & Hsa_dy).
    assert (Hdv : f32_fin (Float32.mul sa st) /\ (0 <= f32_R (Float32.mul sa st) <= sa_max * (S_ub + / 131072) + / 131072)%R)
      by (assert (Hp : (Rabs (f32_R sa * f32_R st) <= 128)%R) by (rewrite Rabs_pos_eq by nra; nra); destruct (f32_mul_err_128_NE sa st Hfsa Hfst Hp) as [Hfm Hem]; destruct (Rabs_le_inv _ _ Hem); pose proof (hsp_f32_mul_nonneg_128 sa st Hfsa Hfst (proj1 Hsa_b) (proj1 Hst_rg) ltac:(nra)); split; [exact Hfm | nra]).
    destruct Hdv as [Hfdv Hbdv]; destruct (exec_if_inv Hupd) as (?&[]&_&_&Hbr_u);
    (destruct (exec_seq_inv Hbr_u) as [(?&?&?&?& _ & Hs_f & Ha_f) | [Hn Hs_f]]; [| destruct (exec_set_inv Hs_f) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv Hs_f) as (vf0 & Hvf0 & _ & -> & -> & _); pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_dy Hvf0) as E0; rewrite Hfv0 in E0; inv E0;
     destruct (exec_assign_inv Ha_f) as (?&?&?&?&?& Hla & Hra & Hca & Hasa & _ & -> & _);
     lazymatch type of Hla with eval_lvalue _ _ (PTree.set ?TID _ _) _ _ _ _ _ => assert (Hmu : (PTree.set TID (Vsingle fv0) le_dy) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_dy) end;
     destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hmu Hla) as (-> & -> & ->);
     inv Hra; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
     lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv H1; [lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
     lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
       lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._slopeAccel _) _ |- _ => inv H2; [lazymatch goal with E : _ ! mario_actions_moving._slopeAccel = Some _ |- _ => rewrite PTree.gso, Hsa_dy in E by (apply Pos.eqb_neq; reflexivity); inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
       lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._steepness _) _ |- _ => inv H2; [lazymatch goal with E : _ ! mario_actions_moving._steepness = Some _ |- _ => rewrite PTree.gso, Hst_dy in E by (apply Pos.eqb_neq; reflexivity); inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
       lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; inv Hs end end;
     lazymatch goal with Hs : sem_binary_operation _ ?OP _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; first [rewrite hsp_sem_add_f32 in Hs | rewrite hsp_sem_sub_f32 in Hs]; inv Hs end;
     cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; inv Hca; pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst_fv; rewrite hsp_ptrofs_add_small in Hst_fv by lia;
     repeat match goal with |- _ /\ _ => split end; [eapply Mem.store_unchanged_on; [exact Hst_fv | intros i Hi [Hne | [Hlo | Hhi]]; [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]] | exact Hmu |]);
    [destruct (hsp_f32_add_err_512 fv0 (Float32.mul sa st) Hffv0 Hfdv ltac:(clear -Hfv0_rg Hbdv Hsa_rg Hsub; destruct (Rabs_le_inv _ _ Hfv0_rg); apply Rabs_le; nra)) as [Hf1 He1]; destruct (Rabs_le_inv _ _ He1); exists (Float32.add fv0 (Float32.mul sa st)); repeat match goal with |- _ /\ _ => split end; [rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_fv); reflexivity | exact Hf1 | intros Hc; exfalso; exact (Hnf Hc) | apply Rabs_le; clear -Hbdv H H0; lra]
    |destruct (hsp_f32_sub_err_512 fv0 (Float32.mul sa st) Hffv0 Hfdv ltac:(clear -Hfv0_rg Hbdv Hsa_rg Hsub; destruct (Rabs_le_inv _ _ Hfv0_rg); apply Rabs_le; nra)) as [Hf1 He1]; destruct (Rabs_le_inv _ _ He1); exists (Float32.sub fv0 (Float32.mul sa st)); repeat match goal with |- _ /\ _ => split end; [rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_fv); reflexivity | exact Hf1 | intros Hc; exfalso; exact (Hnf Hc) | apply Rabs_le; clear -Hbdv H H0; lra]]. }
  destruct Hm5 as (Hu5 & Hm_le5 & fv1 & Hfv1_ld & Hffv1 & Hfv1_fl & Hfv1_dl).
  assert (Hfv1_350 : (Rabs (f32_R fv1) <= 350)%R) by (destruct (Rabs_le_inv _ _ Hfv0_rg); destruct (Rabs_le_inv _ _ Hfv1_dl); apply Rabs_le; nra).
  assert (Ly5 : Mem.load Mint16signed m5 bm (Ptrofs.unsigned om + 46) = Some (Vint yaw)) by (eapply Mem.load_unchanged_on; [exact Hu5 | intros i Hi; right; left; cbn [size_chunk] in Hi; lia | exact Lyaw]).
  assert (Hfl5 : Mem.load Mint32 m5 bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl)) by (eapply Mem.load_unchanged_on; [exact Hu5 | intros i Hi; right; right; cbn [size_chunk] in Hi; lia | exact Hfl]).
  assert (Hft5 : Mem.load Mint16signed m5 bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype)) by (eapply Mem.load_unchanged_on; [exact Hu5 | intros; left; exact Hne_fl | exact Hft]).
  assert (Hsin5 : gSineTable_intact m5 bsin) by (eapply gSineTable_intact_unchanged; [eapply Mem.unchanged_on_implies; [exact Hu5 | intros ? ? -> _; left; exact Hne_sin] | exact Hsin]).
  destruct (exec_seq_inv Hex5) as [(?&le6&m6&?& _ & Hsy & Hex6) | [Hn Hsy]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsy]; reflexivity].
  assert (Hm6 : Mem.unchanged_on (fun b o => b <> bm \/ o < Ptrofs.unsigned om + 56 \/ Ptrofs.unsigned om + 58 <= o) m5 m6 /\
    Mem.load Mfloat32 m6 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv1) /\ Mem.load Mint16signed m6 bm (Ptrofs.unsigned om + 46) = Some (Vint yaw) /\
    Mem.load Mint32 m6 bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) /\ Mem.load Mint16signed m6 bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) /\
    gSineTable_intact m6 bsin /\ le6 ! mario_actions_moving._m = Some (Vptr bm om)).
  { clear -Hcm Hfo_sy Hom Hne_sin Hne_fl Hfv1_ld Ly5 Hfl5 Hft5 Hsin5 Hm_le5 Hsy.
    destruct (exec_seq_inv Hsy) as [(?&?&?&?& _ & Hs0 & Ha0) | [Hn Hs0]]; [| destruct (exec_set_inv Hs0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv Hs0) as (v14&_&_&->&->&_);
    destruct (exec_assign_inv Ha0) as (?&?&?&?&?& Hla & _ & _ & Hasa & _ & -> & _); assert (Hm6 : (PTree.set mario_actions_moving._t'14 v14 le5) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le5);
    destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_sy Hm6 Hla) as (-> & -> & ->);
    inv Hasa; lazymatch goal with H : access_mode _ = _ |- _ => cbn [access_mode] in H; try discriminate; inv H end; lazymatch goal with H : Mem.storev _ _ _ _ = _ |- _ => cbn [Mem.storev] in H end;
    lazymatch goal with Hst : Mem.store Mint16signed _ _ _ _ = Some _ |- _ => rewrite hsp_ptrofs_add_small in Hst by lia;
      repeat match goal with |- _ /\ _ => split end; [eapply Mem.store_unchanged_on; [exact Hst | intros i Hi [Hne | [Hlo | Hhi]]; [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]] | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact Hfv1_ld | right; cbn; lia] | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact Ly5 | right; cbn; lia] | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact Hfl5 | right; cbn; lia] | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact Hft5 | left; exact Hne_fl] | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin5] | exact Hm6] end. }
  destruct Hm6 as (Hu6 & Hfv6 & Ly6 & Hfl6 & Hft6 & Hsin6 & Hm_le6).
  destruct (exec_seq_inv Hex6) as [(?&le7&m7&?& _ & Hsvx & Hex7) | [Hn Hsvx]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsvx]; reflexivity].
  set (k := Int.unsigned (Int.zero_ext 16 yaw) / 16).
  assert (Hm7 : 0 <= k < 4096 /\ exists s : float32, nth_error (gvar_init math_util.v_gSineTable) (Z.to_nat k) = Some (Init_float32 s) /\ f32_fin s /\ (-1 <= f32_R s <= 1)%R /\
    let vx' := Float32.mul fv1 s in Mem.store Mfloat32 m6 bm (Ptrofs.unsigned om + 88) (Vsingle vx') = Some m7 /\ le7 ! mario_actions_moving._m = Some (Vptr bm om)).
  { clear -Hcm Hfo_fa Hfo_fv Hfo_svx Hsym Hom Hfv6 Ly6 Hsin6 Hm_le6 Hsvx.
    destruct (exec_seq_inv Hsvx) as [(?&?&?&?& _ & S0 & R1) | [Hn S0]]; [| destruct (exec_set_inv S0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S0) as (v0 & Hv0 & _ & -> & -> & _); pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_le6 Hv0) as E0; rewrite Hfv6 in E0; inv E0;
    destruct (exec_seq_inv R1) as [(?&?&?&?& _ & S1 & R2) | [Hn S1]]; [| destruct (exec_set_inv S1) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S1) as (v1 & Hv1 & _ & -> & -> & _); assert (Hm1 : (PTree.set mario_actions_moving._t'11 (Vsingle fv1) le6) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le6); pose proof (hsp_eval_faceAngle1_read _ _ _ _ _ _ _ _ Hcm Hfo_fa Hom Hm1 Ly6 Hv1) as ->;
    destruct (exec_seq_inv R2) as [(?&?&?&?& _ & S2 & Ha) | [Hn S2]]; [| destruct (exec_set_inv S2) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S2) as (v2 & Hv2 & _ & -> & -> & _);
    eapply hsp_eval_sins_exact with (yaw := yaw) in Hv2 as (Hk & s & -> & Hnth & Hfs & Hbs); [| exact Hsym | exact Hsin6 | left; reflexivity | intros vA HA; inv HA; [lazymatch goal with E : _ ! mario_actions_moving._t'12 = Some _ |- _ => rewrite PTree.gss in E; inv E; reflexivity end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]].
    destruct (exec_assign_inv Ha) as (?&?&?&?&?& Hla & Hra & Hca & Hasa & _ & -> & _); assert (Hm7 : (PTree.set mario_actions_moving._t'13 (Vsingle s) (PTree.set mario_actions_moving._t'12 (Vint yaw) (PTree.set mario_actions_moving._t'11 (Vsingle fv1) le6))) ! mario_actions_moving._m = Some (Vptr bm om)) by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le6);
    destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svx Hm7 Hla) as (-> & -> & ->);
    inv Hra; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'11 _) _ |- _ => inv H1; [lazymatch goal with E : _ ! mario_actions_moving._t'11 = Some _ |- _ => repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'13 _) _ |- _ => inv H1; [lazymatch goal with E : _ ! mario_actions_moving._t'13 = Some _ |- _ => rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; inv Hs end;
    cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; inv Hca; pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst; rewrite hsp_ptrofs_add_small in Hst by lia;
    split; [exact Hk | exists s; repeat split; [exact Hnth | exact Hfs | exact (proj1 Hbs) | exact (proj2 Hbs) | exact Hst | exact Hm7]]. }
  destruct Hm7 as (Hk & s & Hnth_s & Hfs & Hbs & Hst_svx & Hm_le7); set (vx' := Float32.mul fv1 s) in *.
  assert (Hfv7 : Mem.load Mfloat32 m7 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv1)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_svx); [exact Hfv6 | right; cbn; lia]).
  assert (Ly7 : Mem.load Mint16signed m7 bm (Ptrofs.unsigned om + 46) = Some (Vint yaw)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_svx); [exact Ly6 | right; cbn; lia]).
  assert (Hsin7 : gSineTable_intact m7 bsin) by (eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst_svx | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin6]).
  destruct (exec_seq_inv Hex7) as [(?&le8&m8&?& _ & Hsvz & Hex8) | [Hn Hsvz]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsvz]; reflexivity].
  assert (Hm8 : exists c : float32, nth_error (gvar_init math_util.v_gSineTable) (Z.to_nat (k + 1024)) = Some (Init_float32 c) /\ f32_fin c /\ (-1 <= f32_R c <= 1)%R /\
    let vz' := Float32.mul fv1 c in Mem.store Mfloat32 m7 bm (Ptrofs.unsigned om + 92) (Vsingle vz') = Some m8 /\ le8 ! mario_actions_moving._m = Some (Vptr bm om)).
  { clear -Hcm Hfo_fa Hfo_fv Hfo_svz Hsym Hom Hfv7 Ly7 Hsin7 Hm_le7 Hsvz.
    destruct (exec_seq_inv Hsvz) as [(?&?&?&?& _ & S0 & R1) | [Hn S0]]; [| destruct (exec_set_inv S0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S0) as (v0 & Hv0 & _ & -> & -> & _); pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_le7 Hv0) as E0; rewrite Hfv7 in E0; inv E0;
    destruct (exec_seq_inv R1) as [(?&?&?&?& _ & S1 & R2) | [Hn S1]]; [| destruct (exec_set_inv S1) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S1) as (v1 & Hv1 & _ & -> & -> & _); assert (Hm1 : (PTree.set mario_actions_moving._t'8 (Vsingle fv1) le7) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le7); pose proof (hsp_eval_faceAngle1_read _ _ _ _ _ _ _ _ Hcm Hfo_fa Hom Hm1 Ly7 Hv1) as ->;
    destruct (exec_seq_inv R2) as [(?&?&?&?& _ & S2 & Ha) | [Hn S2]]; [| destruct (exec_set_inv S2) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S2) as (v2 & Hv2 & _ & -> & -> & _);
    eapply hsp_eval_coss_exact with (yaw := yaw) in Hv2 as (_ & c & -> & Hnth & Hfc_c & Hbc); [| exact Hsym | exact Hsin7 | left; reflexivity | intros vA HA; inv HA; [lazymatch goal with E : _ ! mario_actions_moving._t'9 = Some _ |- _ => rewrite PTree.gss in E; inv E; reflexivity end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]].
    destruct (exec_assign_inv Ha) as (?&?&?&?&?& Hla & Hra & Hca & Hasa & _ & -> & _); assert (Hm8 : (PTree.set mario_actions_moving._t'10 (Vsingle c) (PTree.set mario_actions_moving._t'9 (Vint yaw) (PTree.set mario_actions_moving._t'8 (Vsingle fv1) le7))) ! mario_actions_moving._m = Some (Vptr bm om)) by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le7);
    destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svz Hm8 Hla) as (-> & -> & ->);
    inv Hra; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'8 _) _ |- _ => inv H1; [lazymatch goal with E : _ ! mario_actions_moving._t'8 = Some _ |- _ => repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'10 _) _ |- _ => inv H1; [lazymatch goal with E : _ ! mario_actions_moving._t'10 = Some _ |- _ => rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; inv Hs end;
    cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; inv Hca; pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst; rewrite hsp_ptrofs_add_small in Hst by lia;
    exists c; repeat split; [exact Hnth | exact Hfc_c | exact (proj1 Hbc) | exact (proj2 Hbc) | exact Hst | exact Hm8]. }
  destruct Hm8 as (c & Hnth_c & Hfc_c & Hbc & Hst_svz & Hm_le8); set (vz' := Float32.mul fv1 c) in *.
  assert (Htail_ok : Mem.unchanged_on (fun b o => b <> bm \/ o < Ptrofs.unsigned om + 72 \/ Ptrofs.unsigned om + 84 <= o) m8 m' /\
    Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\ Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz')).
  { clear -Hcm Hfo_vel Hfo_svx Hfo_svz Hr_sand Hr_wind Hnws Hom Hne_fl Hfl6 Hft6 Hst_svx Hst_svz Hm_le8 Hex8.
    assert (Hsvx8 : Mem.load Mfloat32 m8 bm (Ptrofs.unsigned om + 88) = Some (Vsingle vx')) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_svz), (Mem.load_store_same _ _ _ _ _ _ Hst_svx); [reflexivity | right; cbn; lia]).
    assert (Hsvz8 : Mem.load Mfloat32 m8 bm (Ptrofs.unsigned om + 92) = Some (Vsingle vz')) by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_svz); reflexivity).
    destruct (exec_seq_inv Hex8) as [(?&le9&m9&?& _ & Hvx & Hex9) | [Hn Hvx]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hvx]; reflexivity].
    destruct (exec_seq_inv Hvx) as [(?&?&?&?& _ & Hs_x & Ha_x) | [Hn Hs_x]]; [| destruct (exec_set_inv Hs_x) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv Hs_x) as (v7 & Hv7 & _ & -> & -> & _); pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svx ltac:(lia) Hom Hm_le8 Hv7) as E7; rewrite Hsvx8 in E7; inv E7.
    destruct (exec_assign_inv Ha_x) as (?&?&?&?&?& Hlx & Hrx & Hcx & Hasx & _ & -> & _); assert (Hm9 : (PTree.set mario_actions_moving._t'7 (Vsingle vx') le8) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le8); destruct (hsp_eval_vel_lvalue _ _ _ _ _ _ _ 0 _ _ _ Hcm Hfo_vel ltac:(lia) Hm9 Hlx) as (-> & -> & ->);
    inv Hrx; [lazymatch goal with E : _ ! mario_actions_moving._t'7 = Some _ |- _ => rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; cbn [typeof] in Hcx; rewrite hsp_sem_cast_f32 in Hcx; inv Hcx; pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasx) as Hstx; rewrite hsp_vel_ofs in Hstx by lia; replace (72 + 4 * 0) with 72 in Hstx by lia.
    destruct (exec_seq_inv Hex9) as [(?&le10&m10&?& _ & Hvy & Hex10) | [Hn Hvy]]; [| destruct (exec_assign_inv Hvy) as (?&?&?&?&?& _&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_assign_inv Hvy) as (?&?&?&?&?& Hly & _ & _ & Hasy & _ & -> & _); destruct (hsp_eval_vel_lvalue _ _ _ _ _ _ _ 1 _ _ _ Hcm Hfo_vel ltac:(lia) Hm9 Hly) as (-> & -> & ->); pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasy) as Hsty; rewrite hsp_vel_ofs in Hsty by lia; replace (72 + 4 * 1) with 76 in Hsty by lia.
    destruct (exec_seq_inv Hex10) as [(?&le11&m11&?& _ & Hvz & Htail) | [Hn Hvz]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hvz]; reflexivity].
    destruct (exec_seq_inv Hvz) as [(?&?&?&?& _ & Hs_z & Ha_z) | [Hn Hs_z]]; [| destruct (exec_set_inv Hs_z) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv Hs_z) as (v6 & Hv6 & _ & -> & -> & _); pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svz ltac:(lia) Hom Hm9 Hv6) as E6; rewrite (Mem.load_store_other _ _ _ _ _ _ Hsty), (Mem.load_store_other _ _ _ _ _ _ Hstx), Hsvz8 in E6 by (right; cbn; lia); inv E6.
    destruct (exec_assign_inv Ha_z) as (?&?&?&?&?& Hlz & Hrz & Hcz & Hasz & _ & -> & _); assert (Hm11 : (PTree.set mario_actions_moving._t'6 (Vsingle vz') (PTree.set mario_actions_moving._t'7 (Vsingle vx') le8)) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm9); destruct (hsp_eval_vel_lvalue _ _ _ _ _ _ _ 2 _ _ _ Hcm Hfo_vel ltac:(lia) Hm11 Hlz) as (-> & -> & ->);
    inv Hrz; [lazymatch goal with E : _ ! mario_actions_moving._t'6 = Some _ |- _ => rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; cbn [typeof] in Hcz; rewrite hsp_sem_cast_f32 in Hcz; inv Hcz; pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasz) as Hstz; rewrite hsp_vel_ofs in Hstz by lia; replace (72 + 4 * 2) with 80 in Hstz by lia.
    assert (Hfl11 : Mem.load Mint32 m11 bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hstz), (Mem.load_store_other _ _ _ _ _ _ Hsty), (Mem.load_store_other _ _ _ _ _ _ Hstx), (Mem.load_store_other _ _ _ _ _ _ Hst_svz), (Mem.load_store_other _ _ _ _ _ _ Hst_svx); [exact Hfl6 | right; cbn; lia | right; cbn; lia | right; cbn; lia | right; cbn; lia | right; cbn; lia]).
    assert (Hft11 : Mem.load Mint16signed m11 bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hstz), (Mem.load_store_other _ _ _ _ _ _ Hsty), (Mem.load_store_other _ _ _ _ _ _ Hstx), (Mem.load_store_other _ _ _ _ _ _ Hst_svz), (Mem.load_store_other _ _ _ _ _ _ Hst_svx); [exact Hft6 | left; exact Hne_fl | left; exact Hne_fl | left; exact Hne_fl | left; exact Hne_fl | left; exact Hne_fl]).
    destruct (Hnws m11 Hfl11 Hft11) as (_ & Hwind & Hsand);
    destruct (exec_seq_inv Htail) as [(?&?&?&?& _ & Hc_s & Hc_w) | [Hn Hc_s]]; [| destruct (exec_call_inv Hc_s) as (?&?&?&?&?&?&?& _&_&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))];
    destruct (exec_call_inv Hc_s) as (?&?&?& vf1 & va1 & fd1 & vr1 & Hcf1 & Ha1 & Hargs1 & Hff1 & _ & Hfc1 & -> & _); cbn [typeof classify_fun] in Hcf1; inv Hcf1; pose proof (ose_call_resolve_lp Hr_sand Ha1 Hff1) as ->; inv Hargs1; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._m _) _ |- _ => inv H1; [rewrite Hm11 in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end; destruct (Hsand _ _ _ Hfc1) as [-> _]; cbn [set_opttemp] in Hc_w;
    destruct (exec_call_inv Hc_w) as (?&?&?& vf2 & va2 & fd2 & vr2 & Hcf2 & Ha2 & Hargs2 & Hff2 & _ & Hfc2 & _ & _); cbn [typeof classify_fun] in Hcf2; inv Hcf2; pose proof (ose_call_resolve_lp Hr_wind Ha2 Hff2) as ->; inv Hargs2; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._m _) _ |- _ => inv H1; [rewrite Hm11 in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end; destruct (Hwind _ _ _ Hfc2) as [-> _];
    repeat match goal with |- _ /\ _ => split end;
    [eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hstx | intros i Hi [Hne | [Hlo | Hhi]]; [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]] | eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hsty | intros i Hi [Hne | [Hlo | Hhi]]; [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]] | eapply Mem.store_unchanged_on; [exact Hstz | intros i Hi [Hne | [Hlo | Hhi]]; [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]]]]
    |rewrite (Mem.load_store_other _ _ _ _ _ _ Hstz), (Mem.load_store_other _ _ _ _ _ _ Hsty), (Mem.load_store_same _ _ _ _ _ _ Hstx); [reflexivity | right; cbn; lia | right; cbn; lia]
    |rewrite (Mem.load_store_same _ _ _ _ _ _ Hstz); reflexivity]. }
  destruct Htail_ok as (Hu_t & Lvx' & Lvz');
  destruct (gSineTable_sq_sum_le_10001 _ s c Hk Hnth_s Hnth_c) as (_ & _ & Hsc);
  destruct (hsp_f32_mul_trig_pair_sq fv1 s c Hffv1 Hfs Hfc_c Hfv1_350 Hbs Hbc Hsc) as (Hfvx & Hfvz & Hbvx & Hbvz & Hsq).
  split.
  - eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu5 | intros b o [Hne | [H56 H72]] _; [left; exact Hne | right; lia]] |
    eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu6 | intros b o [Hne | [H56 H72]] _; [left; exact Hne | right; lia]] |
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst_svx | intros i Hi [Hne | [_ H72]]; [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia]] |
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst_svz | intros i Hi [Hne | [_ H72]]; [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia]] |
    eapply Mem.unchanged_on_implies; [exact Hu_t | intros b o [Hne | [_ H72]] _; [left; exact Hne | right; lia]]]]]].
  - exists fv1, vx', vz'; repeat match goal with |- _ /\ _ => split end; try assumption;
    [eapply Mem.load_unchanged_on; [exact Hu_t | intros i Hi; right; right; cbn [size_chunk] in Hi; lia | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_svz); [exact Hfv7 | right; cbn; lia]]
    |eapply Mem.load_unchanged_on; [exact Hu_t | intros i Hi; right; right; cbn [size_chunk] in Hi; lia | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_svz), (Mem.load_store_same _ _ _ _ _ _ Hst_svx); [reflexivity | right; cbn; lia]]
    |eapply Mem.load_unchanged_on; [exact Hu_t | intros i Hi; right; right; cbn [size_chunk] in Hi; lia | rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_svz); reflexivity]].
Qed.

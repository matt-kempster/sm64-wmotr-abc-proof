(* OpCoreHelpersA.v -- 70-TU Physics Foundation (`jrb_linked_full_70`):
   cenv, 25-fn resolution (incl. ext `sqrtf`), 8 readonly getters, no-wind/
   no-sand ret-0, exact `gSineTable` pair eval & circular Flocq bound.
   NO `JRBTopAssembly`. 0 `Admitted`, 0 custom axioms, <= 250L. *)
From Coq Require Import Bool ZArith Reals List String Lia Lra Psatz PArith.BinPos. Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Generic_fmt Core.FLT Core.Round_pred Core.Round_NE IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario mario_step mario_actions_stationary mario_actions_moving mario_actions_airborne mario_actions_submerged math_util level_main_scripts.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpOutsideSaveCore OpGSineTable OpHSpeedCeiling120 OpClightHSpeedCore OpClightHSpeedHelpers OpClightHSpeedAirSwim OpClightHSpeedAirCommon OpClightHSpeedSlope OpClightHSpeedSlideHelpers OpTopTrueSpeedInvA OpTopTrueSpeedInvB.
Local Open Scope Z_scope.
Local Opaque jrb_linked_core jrb_linked_full_70 mario.prog mario_step.prog mario_actions_stationary.prog mario_actions_moving.prog mario_actions_airborne.prog mario_actions_submerged.prog math_util.prog level_main_scripts.prog prog_comp_env.
Local Notation f32_R x := (Binary.B2R 24 128 x). Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).
(* 1. 70-TU Linkorder Projections, `cenv`, 25-Fn Resolution & Readonly *)
Lemma jrb_70_LO_core : forall lp q, jrb_linked_full_70 lp -> (forall lc, jrb_linked_core lc -> linkorder q lc) -> linkorder q lp.
Proof. intros lp q H70 Hq; destruct (jrb_linked_full_70_core_prefix lp H70) as (lc & Hc & Hlo); exact (linkorder_trans _ _ _ (Hq lc Hc) Hlo). Qed.
Theorem jrb_70_has_ms_hspeed_cenv : forall lp, jrb_linked_full_70 lp -> cenv_has_ms_hspeed (genv_cenv (globalenv lp)).
Proof. intros lp H70; eapply ms_hspeed_cenv_ok_elim; [| exact ms_hspeed_cenv_ok_true]; intros id co H; exact (linkorder_genv_cenv_extends lp mario_actions_moving.prog id co (jrb_70_LO_core lp _ H70 jrb_core_LO_moving) H). Qed.
Local Lemma jrb_70_no_internal_sqrtf : forallb (fun q => no_internal_ids q [mario_actions_moving._sqrtf]) jrb_full_70_tus = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem jrb_70_resolves_hspeed_fns :
  forall lp, jrb_linked_full_70 lp ->
    hspeed_resolves_fn lp mario_actions_moving._update_walking_speed (Internal mario_actions_moving.f_update_walking_speed) /\
    hspeed_resolves_fn lp mario_actions_moving._apply_slope_accel (Internal mario_actions_moving.f_apply_slope_accel) /\
    hspeed_resolves_fn lp mario_actions_moving._apply_slope_decel (Internal mario_actions_moving.f_apply_slope_decel) /\
    hspeed_resolves_fn lp mario_actions_moving._update_decelerating_speed (Internal mario_actions_moving.f_update_decelerating_speed) /\
    hspeed_resolves_fn lp mario_actions_moving._update_sliding (Internal mario_actions_moving.f_update_sliding) /\
    hspeed_resolves_fn lp mario_actions_moving._update_sliding_angle (Internal mario_actions_moving.f_update_sliding_angle) /\
    hspeed_resolves_fn lp mario_actions_airborne._update_air_with_turn (Internal mario_actions_airborne.f_update_air_with_turn) /\
    hspeed_resolves_fn lp mario_actions_airborne._update_air_without_turn (Internal mario_actions_airborne.f_update_air_without_turn) /\
    hspeed_resolves_fn lp mario_actions_submerged._update_swimming_speed (Internal mario_actions_submerged.f_update_swimming_speed) /\
    hspeed_resolves_fn lp math_util._approach_s32 (Internal math_util.f_approach_s32) /\
    hspeed_resolves_fn lp math_util._approach_f32 (Internal math_util.f_approach_f32) /\
    hspeed_resolves_fn lp math_util._atan2_lookup (Internal math_util.f_atan2_lookup) /\
    hspeed_resolves_fn lp math_util._atan2s (Internal math_util.f_atan2s) /\
    hspeed_resolves_fn lp math_util._vec3f_copy (Internal math_util.f_vec3f_copy) /\
    hspeed_resolves_fn lp math_util._vec3s_set (Internal math_util.f_vec3s_set) /\
    hspeed_resolves_fn lp mario_actions_submerged._swimming_near_surface (Internal mario_actions_submerged.f_swimming_near_surface) /\
    hspeed_resolves_fn lp mario_actions_submerged._get_buoyancy (Internal mario_actions_submerged.f_get_buoyancy) /\
    hspeed_resolves_fn lp mario._mario_get_floor_class (Internal mario.f_mario_get_floor_class) /\
    hspeed_resolves_fn lp mario._mario_floor_is_slope (Internal mario.f_mario_floor_is_slope) /\
    hspeed_resolves_fn lp mario._mario_set_forward_vel (Internal mario.f_mario_set_forward_vel) /\
    hspeed_resolves_fn lp mario_actions_airborne._check_horizontal_wind (Internal mario_actions_airborne.f_check_horizontal_wind) /\
    hspeed_resolves_fn lp mario_step._mario_update_moving_sand (Internal mario_step.f_mario_update_moving_sand) /\
    hspeed_resolves_fn lp mario_step._mario_update_windy_ground (Internal mario_step.f_mario_update_windy_ground) /\
    hspeed_resolves_fn lp mario_step._stationary_ground_step (Internal mario_step.f_stationary_ground_step) /\
    hspeed_resolves_fn lp mario_actions_moving._sqrtf
      (External (EF_external "sqrtf" (mksignature [AST.Xsingle] AST.Xsingle cc_default)) [tfloat] tfloat cc_default).
Proof.
  intros lp H70; repeat split; unfold hspeed_resolves_fn;
    try solve [eapply SymbolicLinking.linkorder_resolves_funct; [exact (jrb_70_LO_core lp _ H70 jrb_core_LO_moving) | vm_compute; reflexivity]];
    try solve [eapply SymbolicLinking.linkorder_resolves_funct; [exact (jrb_70_LO_core lp _ H70 jrb_core_LO_airborne) | vm_compute; reflexivity]];
    try solve [eapply SymbolicLinking.linkorder_resolves_funct; [exact (jrb_70_LO_core lp _ H70 jrb_core_LO_submerged) | vm_compute; reflexivity]];
    try solve [eapply SymbolicLinking.linkorder_resolves_funct; [exact (jrb_70_LO_core lp _ H70 jrb_core_LO_math_util) | vm_compute; reflexivity]];
    try solve [eapply SymbolicLinking.linkorder_resolves_funct; [exact (jrb_70_LO_core lp _ H70 jrb_core_LO_mario) | vm_compute; reflexivity]];
    try solve [eapply SymbolicLinking.linkorder_resolves_funct; [exact (jrb_70_LO_core lp _ H70 jrb_core_LO_mario_step) | vm_compute; reflexivity]].
  pose proof (jrb_70_LO_core lp _ H70 jrb_core_LO_moving) as [Hlo _].
  assert (Hdm : (prog_defmap mario_actions_moving.prog) ! mario_actions_moving._sqrtf =
                Some (@Gfun fundef type (External (EF_external "sqrtf" (mksignature [AST.Xsingle] AST.Xsingle cc_default)) [tfloat] tfloat cc_default)))
    by (vm_compute; reflexivity).
  Local Transparent Linker_program Linker_def Linker_fundef jrb_linked_full_70 jrb_linked_full.
  destruct (prog_defmap_linkorder _ _ _ _ Hlo Hdm) as (gd' & Hgd' & Hlo_gd); destruct gd' as [[f_int | ef' targs' tres' cc'] |]; [| | inv Hlo_gd].
  - exfalso; pose proof jrb_70_no_internal_sqrtf as Hni; rewrite forallb_forall in Hni.
    unfold jrb_linked_full_70, jrb_linked_full in H70;
    destruct (link_chain_internal_origin _ _ _ _ _ H70 Hgd') as [Hm0 | (q & Hq & Hqdm)].
    + exact (no_internal_ids_correct mario.prog _ _ f_int (Hni _ (or_introl eq_refl)) (or_introl eq_refl) Hm0).
    + exact (no_internal_ids_correct q _ _ f_int (Hni _ (or_intror Hq)) (or_introl eq_refl) Hqdm).
  - inv Hlo_gd; lazymatch goal with Hlf : linkorder (External _ _ _ _) (External _ _ _ _) |- _ => inv Hlf end;
    apply (proj1 (Genv.find_def_symbol _ _ _)) in Hgd' as (b & Hs & Hd); exists b; split; [exact Hs | apply Genv.find_funct_ptr_iff; exact Hd].
  Local Opaque Linker_program Linker_def Linker_fundef jrb_linked_full_70 jrb_linked_full.
Qed.
Theorem op_70_hspeed_helpers_readonly :
  forall lp, jrb_linked_full_70 lp ->
    (forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal math_util.f_approach_s32) va t m' vr -> m' = m) /\
    (forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal math_util.f_approach_f32) va t m' vr -> m' = m) /\
    (forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal math_util.f_atan2_lookup) va t m' vr -> m' = m) /\
    (forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal math_util.f_atan2s) va t m' vr -> m' = m) /\
    (forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_submerged.f_swimming_near_surface) va t m' vr -> m' = m) /\
    (forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_submerged.f_get_buoyancy) va t m' vr -> m' = m) /\
    (forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_mario_get_floor_class) va t m' vr -> m' = m) /\
    (forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_mario_floor_is_slope) va t m' vr -> m' = m).
Proof.
  intros lp H70; destruct (jrb_70_resolves_hspeed_fns lp H70) as (_&_&_&_&_&_&_&_&_&_&_& Hr_al &_&_&_& Hr_sns &_& Hr_fc &_).
  assert (Hro_s32 : forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal math_util.f_approach_s32) va t m' vr -> m' = m)
    by (intros m va t m' vr Hfc; destruct (eval_funcall_no_vars_body _ _ math_util.f_approach_s32 _ _ _ _ eq_refl Hfc) as (?&?&?& _ & Hex); eapply stmt_no_assign_no_call_readonly; [exact Hex | cbn [fn_body math_util.f_approach_s32 stmt_ok]; repeat split]).
  assert (Hro_f32 : forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal math_util.f_approach_f32) va t m' vr -> m' = m)
    by (intros m va t m' vr Hfc; destruct (eval_funcall_no_vars_body _ _ math_util.f_approach_f32 _ _ _ _ eq_refl Hfc) as (?&?&?& _ & Hex); eapply stmt_no_assign_no_call_readonly; [exact Hex | cbn [fn_body math_util.f_approach_f32 stmt_ok]; repeat split]).
  assert (Hro_al : forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal math_util.f_atan2_lookup) va t m' vr -> m' = m)
    by (intros m va t m' vr Hfc; destruct (eval_funcall_no_vars_body _ _ math_util.f_atan2_lookup _ _ _ _ eq_refl Hfc) as (?&?&?& _ & Hex); eapply stmt_no_assign_no_call_readonly; [exact Hex | cbn [fn_body math_util.f_atan2_lookup stmt_ok]; repeat split]).
  assert (Hro_sns : forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_submerged.f_swimming_near_surface) va t m' vr -> m' = m)
    by (intros m va t m' vr Hfc; destruct (eval_funcall_no_vars_body _ _ mario_actions_submerged.f_swimming_near_surface _ _ _ _ eq_refl Hfc) as (?&?&?& _ & Hex); eapply stmt_no_assign_no_call_readonly; [exact Hex | cbn [fn_body mario_actions_submerged.f_swimming_near_surface stmt_ok]; repeat split]).
  assert (Hro_fc : forall m va t m' vr, eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_mario_get_floor_class) va t m' vr -> m' = m)
    by (intros m va t m' vr Hfc; destruct (eval_funcall_no_vars_body _ _ mario.f_mario_get_floor_class _ _ _ _ eq_refl Hfc) as (?&?&?& _ & Hex); eapply stmt_no_assign_no_call_readonly; [exact Hex | cbn [fn_body mario.f_mario_get_floor_class stmt_ok ls_ok]; repeat split]).
  repeat split; try assumption; intros m va t m' vr Hfc;
    [destruct (eval_funcall_no_vars_body _ _ math_util.f_atan2s _ _ _ _ eq_refl Hfc) as (?&?&?& _ & Hex); eapply stmt_no_assign_only_call_readonly; [exact Hr_al | exact Hro_al | exact Hex | cbn [fn_body math_util.f_atan2s stmt_ok]; repeat (first [apply conj | exact I | eexists _, _, _; reflexivity])]
    |destruct (eval_funcall_no_vars_body _ _ mario_actions_submerged.f_get_buoyancy _ _ _ _ eq_refl Hfc) as (?&?&?& _ & Hex); eapply stmt_no_assign_only_call_readonly; [exact Hr_sns | exact Hro_sns | exact Hex | cbn [fn_body mario_actions_submerged.f_get_buoyancy stmt_ok]; repeat (first [apply conj | exact I | eexists _, _, _; reflexivity])]
    |destruct (eval_funcall_no_vars_body _ _ mario.f_mario_floor_is_slope _ _ _ _ eq_refl Hfc) as (?&?&?& _ & Hex); eapply stmt_no_assign_only_call_readonly; [exact Hr_fc | exact Hro_fc | exact Hex | cbn [fn_body mario.f_mario_floor_is_slope stmt_ok ls_ok]; repeat (first [apply conj | exact I | eexists _, _, _; reflexivity])]].
Qed.
Theorem op_70_no_wind_sand :
  forall lp m bm om bf ofl ftype, jrb_linked_full_70 lp ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned -> Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) -> jrb_floor_no_sand_wind ftype ->
    (forall t m' v, eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_airborne.f_check_horizontal_wind) [Vptr bm om] t m' v -> m' = m /\ v = Vint Int.zero) /\
    (forall t m' v, eval_funcall function_entry2 (globalenv lp) m (Internal mario_step.f_mario_update_windy_ground) [Vptr bm om] t m' v -> m' = m /\ v = Vint Int.zero) /\
    (forall t m' v, eval_funcall function_entry2 (globalenv lp) m (Internal mario_step.f_mario_update_moving_sand) [Vptr bm om] t m' v -> m' = m /\ v = Vint Int.zero).
Proof.
  intros lp m bm om bf ofl ftype H70 Hom Hofl Hfl Hft (H36 & H37 & H39 & H44 & H45).
  destruct (jrb_70_has_ms_hspeed_cenv lp H70) as (cm & cs & _ & Hcm & _&_&_&_&_&_&_&_&_&_& Hfo_fl & _ & Hcs & Hfo_ty & _).
  assert (Hwind : forall fn tid, (fn = mario_actions_airborne.f_check_horizontal_wind /\ tid = mario_actions_airborne._t'3) \/ (fn = mario_step.f_mario_update_windy_ground /\ tid = mario_step._t'3) ->
    forall t m' v, eval_funcall function_entry2 (globalenv lp) m (Internal fn) [Vptr bm om] t m' v -> m' = m /\ v = Vint Int.zero).
  { intros fn tid Hfn t m' v Hfc; destruct Hfn as [[-> ->] | [-> ->]].
    all: eapply eval_funcall_no_vars_ret in Hfc as (le0 & le' & out & Hbp & H6 & H7); [| reflexivity]; cbn in Hbp; inv Hbp;
    cbn [fn_body fn_return mario_actions_airborne.f_check_horizontal_wind mario_step.f_mario_update_windy_ground] in H6, H7;
    destruct (exec_seq_inv H6) as [(?&?&?&?& _ & Hs1 & Hs2) | [Hn Hs1]]; [| destruct (exec_set_inv Hs1) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))];
    destruct (exec_set_inv Hs1) as (vf & Hvf & _ & -> & -> & _); pose proof (hsp_eval_ptr_field_read _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fl ltac:(lia) Hom (PTree.gss _ _ _) Hfl _ Hvf) as ->;
    (destruct (exec_seq_inv Hs2) as [(?&?&?&?& _ & Hs3 & Hret) | [Hn Hs3]];
     [destruct (exec_seq_inv Hs3) as [(?&?&?&?& _ & Hs3a & Hif) | [Hn2 Hs3a]] | destruct (exec_seq_inv Hs3) as [(?&?&?&?& _ & Hs3a & Hif) | [Hn2 Hs3a]]];
     try (destruct (exec_set_inv Hs3a) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn2 Ho)));
     (destruct (exec_set_inv Hs3a) as (vt & Hvt & _ & -> & -> & _); pose proof (hsp_eval_short_field_read _ _ _ _ _ _ _ _ _ _ _ Hcs Hfo_ty ltac:(lia) Hofl (PTree.gss _ _ _) Hft _ Hvt) as ->;
      destruct (exec_if_inv Hif) as (?&bc&Hec&Hbc&Hbr); inv Hec; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      lazymatch goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr 44) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hs : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_eq_tshort_tint, H44 in Hs; injection Hs as <- end;
      unfold bool_val, classify_bool, Val.of_bool in Hbc; cbn in Hbc; rewrite Int.eq_true in Hbc; inv Hbc; destruct (exec_skip_inv Hbr) as (_&->&->&Ho));
     [| exact (False_ind _ (Hn Ho))]);
    inv Hret; inv H7; lazymatch goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv He; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end; split; reflexivity. }
  split; [exact (Hwind _ _ (or_introl (conj eq_refl eq_refl))) | split; [exact (Hwind _ _ (or_intror (conj eq_refl eq_refl))) |]].
  intros t m' v Hfc; destruct (eval_funcall_no_vars_ret _ _ mario_step.f_mario_update_moving_sand _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & H6 & H7); cbn in Hbp; inv Hbp; cbn [fn_body fn_return mario_step.f_mario_update_moving_sand] in H6, H7.
  destruct (exec_seq_inv H6) as [(?&?&?&?& _ & Hs1 & Hs2) | [Hn Hs1]]; [| destruct (exec_set_inv Hs1) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs1) as (vf & Hvf & _ & -> & -> & _); pose proof (hsp_eval_ptr_field_read _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fl ltac:(lia) Hom (PTree.gss _ _ _) Hfl _ Hvf) as ->.
  destruct (exec_seq_inv Hs2) as [(?&?&?&?& _ & Hs2a & Hs3) | [Hn Hs2a]]; [| destruct (exec_set_inv Hs2a) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs2a) as (vt & Hvt & _ & -> & -> & _); pose proof (hsp_eval_short_field_read _ _ _ _ _ _ _ _ _ _ _ Hcs Hfo_ty ltac:(lia) Hofl (PTree.gss _ _ _) Hft _ Hvt) as ->.
  assert (Hcmp : forall leX k, leX ! mario_step._floorType = Some (Vint ftype) -> Int.eq ftype (Int.repr k) = false -> forall v0, eval_expr (globalenv lp) empty_env leX m (Ebinop Oeq (Etempvar mario_step._floorType tint) (Econst_int (Int.repr k) tint) tint) v0 -> v0 = Vint Int.zero)
    by (intros leX k Hlk Hnq v0 He; inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end]; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_step._floorType _) _ |- _ => inv H1; [rewrite Hlk in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end; lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H2; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end; lazymatch goal with Hs : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_eq_tint_tint, Hnq in Hs; injection Hs as <-; reflexivity end).
  assert (Hsk : forall s_t leX tX leY mY outX, leX ! mario_step._floorType = Some (Vint ftype) ->
    exec_stmt function_entry2 (globalenv lp) empty_env leX m (Ssequence (Ssequence (Ssequence (Sifthenelse (Ebinop Oeq (Etempvar mario_step._floorType tint) (Econst_int (Int.repr 36) tint) tint) (Sset mario_step._t'1 (Econst_int (Int.repr 1) tint)) (Sset mario_step._t'1 (Ecast (Ebinop Oeq (Etempvar mario_step._floorType tint) (Econst_int (Int.repr 37) tint) tint) tbool))) (Sifthenelse (Etempvar mario_step._t'1 tint) (Sset mario_step._t'2 (Econst_int (Int.repr 1) tint)) (Sset mario_step._t'2 (Ecast (Ebinop Oeq (Etempvar mario_step._floorType tint) (Econst_int (Int.repr 39) tint) tint) tbool)))) (Sifthenelse (Etempvar mario_step._t'2 tint) (Sset mario_step._t'3 (Econst_int (Int.repr 1) tint)) (Sset mario_step._t'3 (Ecast (Ebinop Oeq (Etempvar mario_step._floorType tint) (Econst_int (Int.repr 45) tint) tint) tbool)))) (Sifthenelse (Etempvar mario_step._t'3 tint) s_t Sskip)) tX leY mY outX -> mY = m /\ outX = Out_normal).
  { intros s_t leX tX leY mY outX Hft0 Hst; destruct (exec_seq_inv Hst) as [(?&?&?&?& _ & Ha & Hi3) | [Hn Ha]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Ha]; reflexivity];
    destruct (exec_seq_inv Ha) as [(?&?&?&?& _ & Hb & Hi2) | [Hn Hb]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hb]; reflexivity];
    destruct (exec_seq_inv Hb) as [(?&?&?&?& _ & Hi0 & Hi1) | [Hn Hi0]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hi0]; reflexivity];
    destruct (exec_if_inv Hi0) as (?&?&He0&Hb0&Hbr0); pose proof (Hcmp _ _ Hft0 H36 _ He0) as ->; unfold bool_val, classify_bool in Hb0; cbn in Hb0; rewrite Int.eq_true in Hb0; inv Hb0;
    destruct (exec_set_inv Hbr0) as (?&Hvs0&_&->&->&_); inv Hvs0; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; lazymatch goal with Hec : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ => pose proof (Hcmp _ _ Hft0 H37 _ Hec) as ->; lazymatch goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hsc; rewrite Int.eq_true in Hsc; inv Hsc end end;
    assert (Hft1 : (PTree.set mario_step._t'1 (Vint Int.zero) leX) ! mario_step._floorType = Some (Vint ftype)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hft0);
    destruct (exec_if_inv Hi1) as (?&?&He1&Hb1&Hbr1); inv He1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; unfold bool_val, classify_bool in Hb1; cbn in Hb1; rewrite Int.eq_true in Hb1; inv Hb1;
    destruct (exec_set_inv Hbr1) as (?&Hvs1&_&->&->&_); inv Hvs1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; lazymatch goal with Hec : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ => pose proof (Hcmp _ _ Hft1 H39 _ Hec) as ->; lazymatch goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hsc; rewrite Int.eq_true in Hsc; inv Hsc end end;
    assert (Hft2 : (PTree.set mario_step._t'2 (Vint Int.zero) (PTree.set mario_step._t'1 (Vint Int.zero) leX)) ! mario_step._floorType = Some (Vint ftype)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hft1);
    destruct (exec_if_inv Hi2) as (?&?&He2&Hb2&Hbr2); inv He2; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; unfold bool_val, classify_bool in Hb2; cbn in Hb2; rewrite Int.eq_true in Hb2; inv Hb2;
    destruct (exec_set_inv Hbr2) as (?&Hvs2&_&->&->&_); inv Hvs2; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; lazymatch goal with Hec : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ => pose proof (Hcmp _ _ Hft2 H45 _ Hec) as ->; lazymatch goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hsc; rewrite Int.eq_true in Hsc; inv Hsc end end;
    destruct (exec_if_inv Hi3) as (?&?&He3&Hb3&Hbr3); inv He3; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; unfold bool_val, classify_bool in Hb3; cbn in Hb3; rewrite Int.eq_true in Hb3; inv Hb3; destruct (exec_skip_inv Hbr3) as (_&->&->&->); split; reflexivity. }
  destruct (exec_seq_inv Hs3) as [(?&?&?&?& _ & Hbody & Hret) | [Hn Hbody]];
    [destruct (Hsk _ _ _ _ _ _ (PTree.gss _ _ _) Hbody) as [-> _]; inv Hret; inv H7; lazymatch goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv He; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end; split; reflexivity
    |destruct (Hsk _ _ _ _ _ _ (PTree.gss _ _ _) Hbody) as [_ Ho]; exact (False_ind _ (Hn Ho))].
Qed.
(* 2. Exact `gSineTable` Circular Bound (`|fv| <= 350`) *)
Lemma hsp_f32_mul_unit_350 : forall x s : float32,
  f32_fin x -> f32_fin s -> (Rabs (f32_R x) <= 1000)%R -> (-1 <= f32_R s <= 1)%R ->
  f32_fin (Float32.mul x s) /\ (Rabs (f32_R (Float32.mul x s)) <= Rabs (f32_R x))%R.
Proof.
  Local Transparent Float32.mul.
  intros x s Hfx Hfs Hx Hs; pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE x s) as Hbm;
  set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R x * f32_R s)%R) in Hbm;
  assert (Hfmt : generic_format radix2 (FLT_exp (-149) 24) (Rabs (f32_R x))) by (change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128); apply generic_format_abs, Binary.generic_format_B2R);
  assert (Hxy : (Rabs (f32_R x * f32_R s) <= Rabs (f32_R x))%R) by (rewrite Rabs_mult; assert (Hs1 : (Rabs (f32_R s) <= 1)%R) by (apply Rabs_le; exact Hs); pose proof (Rabs_pos (f32_R x)); pose proof (Rabs_pos (f32_R s)); nra);
  assert (Hr : (- Rabs (f32_R x) <= r <= Rabs (f32_R x))%R) by (unfold r; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); assert (Hv : Generic_fmt.Valid_exp (FLT_exp (-149) 24)) by (apply FLT_exp_valid; red; lia); assert (Hrn : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)) by (simpl; apply valid_rnd_N); pose proof (Rabs_le_inv _ _ Hxy) as [Hl Hh]; split; [rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ (- Rabs (f32_R x))%R (generic_format_opp _ _ _ Hfmt)); apply Generic_fmt.round_le; assumption | rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ (Rabs (f32_R x)) Hfmt); apply Generic_fmt.round_le; assumption]);
  assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; unfold Rabs in *; destruct (Rcase_abs r); lra);
  rewrite Hlt, Hfx, Hfs in Hbm; cbn in Hbm; destruct Hbm as (Hb2r & Hfin & _); unfold Float32.mul; split; [exact Hfin | rewrite Hb2r; apply Rabs_le; exact Hr].
  Local Opaque Float32.mul.
Qed.
Lemma hsp_f32_mul_trig_pair_sq : forall fv s c : float32,
  f32_fin fv -> f32_fin s -> f32_fin c -> (Rabs (f32_R fv) <= 350)%R ->
  (-1 <= f32_R s <= 1)%R -> (-1 <= f32_R c <= 1)%R -> (f32_R s * f32_R s + f32_R c * f32_R c <= 10001 / 10000)%R ->
  let vx := Float32.mul fv s in let vz := Float32.mul fv c in
  f32_fin vx /\ f32_fin vz /\ (Rabs (f32_R vx) <= Rabs (f32_R fv))%R /\ (Rabs (f32_R vz) <= Rabs (f32_R fv))%R /\
  (f32_R vx * f32_R vx + f32_R vz * f32_R vz <= (10001 / 10000) * (f32_R fv * f32_R fv) + (1 / 64) * Rabs (f32_R fv) + 1 / 1024)%R.
Proof.
  intros fv s c Hfv Hs Hc Hbfv Hsb Hcb Hsc vx vz.
  assert (Hmul : forall u : float32, f32_fin u -> (-1 <= f32_R u <= 1)%R ->
    f32_fin (Float32.mul fv u) /\ (Rabs (f32_R (Float32.mul fv u) - f32_R fv * f32_R u) <= / 256)%R).
  { Local Transparent Float32.mul. intros u Hfu Hu; pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE fv u) as Hbm;
    set (q := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R fv * f32_R u)%R) in Hbm;
    pose proof (hsp_f32_round_NE_err_any (f32_R fv * f32_R u)%R) as Eq; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Eq; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Eq; fold q in Eq;
    assert (H24 : (bpow radix2 (-24) = / 16777216)%R) by (compute; lra); assert (H149 : (bpow radix2 (-149) <= / 1000000)%R) by (eapply Rle_trans with (r2 := bpow radix2 (-20)); [apply bpow_le; lia | compute; lra]);
    assert (Hprod : (Rabs (f32_R fv * f32_R u) <= 350)%R) by (rewrite Rabs_mult; assert (Hu1 : (Rabs (f32_R u) <= 1)%R) by (apply Rabs_le; exact Hu); pose proof (Rabs_pos (f32_R fv)); pose proof (Rabs_pos (f32_R u)); nra);
    rewrite H24 in Eq; pose proof (Rabs_le_inv _ _ Eq) as [E1 E2];
    assert (Hlt : Rlt_bool (Rabs q) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof OpUnified0xAInvariant.bpow_radix2_128_gt; pose proof (Rabs_le_inv _ _ Hprod); unfold Rabs; destruct (Rcase_abs q); lra);
    rewrite Hlt, Hfv, Hfu in Hbm; cbn [andb] in Hbm; destruct Hbm as (Hqe & Hfq & _); assert (Hqr : f32_R (Float32.mul fv u) = q) by exact Hqe; rewrite Hqr; split; [exact Hfq | apply Rabs_le; lra]. Local Opaque Float32.mul. }
  destruct (Hmul s Hs Hsb) as [Hfx Ex]; destruct (Hmul c Hc Hcb) as [Hfz Ez]; fold vx in Hfx, Ex; fold vz in Hfz, Ez.
  destruct (hsp_f32_mul_unit_350 fv s Hfv Hs ltac:(lra) Hsb) as [_ Hle1s]; destruct (hsp_f32_mul_unit_350 fv c Hfv Hc ltac:(lra) Hcb) as [_ Hle1c]; fold vx in Hle1s; fold vz in Hle1c.
  set (dx := (f32_R vx - f32_R fv * f32_R s)%R) in *; set (dz := (f32_R vz - f32_R fv * f32_R c)%R) in *;
  pose proof (Rabs_le_inv _ _ Ex) as [Ex1 Ex2]; pose proof (Rabs_le_inv _ _ Ez) as [Ez1 Ez2];
  assert (Hsq : (f32_R vx * f32_R vx + f32_R vz * f32_R vz <= (10001 / 10000) * (f32_R fv * f32_R fv) + (1 / 64) * Rabs (f32_R fv) + 1 / 1024)%R).
  { replace (f32_R vx) with (f32_R fv * f32_R s + dx)%R by (unfold dx; lra); replace (f32_R vz) with (f32_R fv * f32_R c + dz)%R by (unfold dz; lra);
    replace ((f32_R fv * f32_R s + dx) * (f32_R fv * f32_R s + dx) + (f32_R fv * f32_R c + dz) * (f32_R fv * f32_R c + dz))%R
      with (f32_R fv * f32_R fv * (f32_R s * f32_R s + f32_R c * f32_R c) + 2 * (f32_R fv * f32_R s) * dx + 2 * (f32_R fv * f32_R c) * dz + dx * dx + dz * dz)%R by ring;
    assert (H1 : (f32_R fv * f32_R fv * (f32_R s * f32_R s + f32_R c * f32_R c) <= f32_R fv * f32_R fv * (10001 / 10000))%R) by (apply Rmult_le_compat_l; nra);
    assert (Hfs : (- Rabs (f32_R fv) <= f32_R fv * f32_R s <= Rabs (f32_R fv))%R) by (unfold Rabs; destruct (Rcase_abs (f32_R fv)); nra); assert (Hfc : (- Rabs (f32_R fv) <= f32_R fv * f32_R c <= Rabs (f32_R fv))%R) by (unfold Rabs; destruct (Rcase_abs (f32_R fv)); nra);
    assert (H2 : (2 * (f32_R fv * f32_R s) * dx <= 2 * Rabs (f32_R fv) * / 256)%R) by (pose proof (Rabs_pos (f32_R fv)); set (u := (f32_R fv * f32_R s)%R) in *; clearbody u; nra); assert (H3 : (2 * (f32_R fv * f32_R c) * dz <= 2 * Rabs (f32_R fv) * / 256)%R) by (pose proof (Rabs_pos (f32_R fv)); set (u := (f32_R fv * f32_R c)%R) in *; clearbody u; nra); nra. }
  repeat split; assumption.
Qed.
Lemma hsp_eval_sins_exact : forall (ge : genv) le m bsin ang_e yaw v,
  Genv.find_symbol ge math_util._gSineTable = Some bsin -> gSineTable_intact m bsin ->
  (typeof ang_e = tshort \/ typeof ang_e = tint) -> (forall v0, eval_expr ge empty_env le m ang_e v0 -> v0 = Vint yaw) ->
  eval_expr ge empty_env le m (Ederef (Ebinop Oadd (Evar math_util._gSineTable (tarray tfloat 0)) (Ebinop Oshr (Ecast ang_e tushort) (Econst_int (Int.repr 4) tint) tint) (tptr tfloat)) tfloat) v ->
  let k := Int.unsigned (Int.zero_ext 16 yaw) / 16 in
  0 <= k < 4096 /\ exists s, v = Vsingle s /\ nth_error (gvar_init math_util.v_gSineTable) (Z.to_nat k) = Some (Init_float32 s) /\ f32_fin s /\ (-1 <= f32_R s <= 1)%R.
Proof.
  intros ge le m bsin ang_e yaw v Hsym Hsin Hty Hyaw He k.
  inv He; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef _ tfloat) _ _ _ |- _ => inv Hl end; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => hsp_inv_deref Hd end;
  lazymatch goal with He1 : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
  lazymatch goal with He2 : eval_expr _ _ _ _ (Evar math_util._gSineTable _) _ |- _ => inv He2; lazymatch goal with Hl2 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl2; [rewrite PTree.gempty in *; discriminate | rewrite Hsym in *; lazymatch goal with E : Some bsin = Some _ |- _ => injection E as <- end] end; lazymatch goal with Hd2 : deref_loc _ _ _ _ _ _ |- _ => hsp_inv_deref Hd2 end end;
  lazymatch goal with He3 : eval_expr _ _ _ _ (Ebinop Oshr _ _ _) _ |- _ => inv He3; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end]; lazymatch goal with Hc : eval_expr _ _ _ _ (Ecast _ tushort) _ |- _ => inv Hc; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end; lazymatch goal with H4 : eval_expr _ _ _ _ (Econst_int (Int.repr 4) _) _ |- _ => inv H4; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end end.
  lazymatch goal with Ha : eval_expr _ _ _ _ ang_e ?va, Hca : sem_cast ?va _ tushort _ = Some ?vc |- _ =>
    pose proof (Hyaw _ Ha) as ->; assert (Hvc : vc = Vint (Int.zero_ext 16 yaw)) by (destruct Hty as [Et|Et]; rewrite Et in Hca; unfold sem_cast, classify_cast in Hca; cbn in Hca; congruence); subst vc end.
  lazymatch goal with Hsh : sem_binary_operation _ Oshr _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hsh; rewrite hsp_sem_shr_tushort in Hsh; inv Hsh end;
  lazymatch goal with Had : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Had; rewrite hsp_sem_add_array_int in Had; cbn [sizeof tfloat] in Had; injection Had as <- <- end; rewrite ?Ptrofs.add_zero_l in *.
  assert (Hz : 0 <= Int.unsigned (Int.zero_ext 16 yaw) < 65536) by (rewrite Int.zero_ext_mod by (change Int.zwordsize with 32; lia); change (two_p 16) with 65536; apply Z_mod_lt; lia).
  assert (Hk : 0 <= k < 4096) by (unfold k; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  assert (Hidx : Int.signed (Int.shr (Int.zero_ext 16 yaw) (Int.repr 4)) = k) by (unfold Int.shr, k; rewrite (Int.signed_eq_unsigned (Int.zero_ext 16 yaw)), (Int.unsigned_repr 4), Z.shiftr_div_pow2 by (destruct ose_int_bounds as (?&?&?); lia); change (2 ^ 4) with 16; apply Int.signed_repr; destruct ose_int_bounds as (?&?&?); lia).
  assert (Hofs : Ptrofs.unsigned (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.shr (Int.zero_ext 16 yaw) (Int.repr 4)))) = 4 * k) by (unfold Ptrofs.of_ints, Ptrofs.mul; rewrite Hidx, (Ptrofs.unsigned_repr 4), (Ptrofs.unsigned_repr k) by (rewrite obj_ptrofs_max_unsigned; lia); apply Ptrofs.unsigned_repr; rewrite obj_ptrofs_max_unsigned; lia).
  destruct (gSineTable_all_in_unit_interval k ltac:(lia)) as (s & Hnth & Hfs & Hbs); pose proof (Hsin k s ltac:(lia) Hnth) as Hld; lazymatch goal with H0 : Mem.load Mfloat32 m bsin _ = Some v |- _ => rewrite Hofs, Hld in H0; inv H0 end; split; [exact Hk | exists s; repeat split; first [reflexivity | assumption | exact (proj1 Hbs) | exact (proj2 Hbs)]].
Qed.
Lemma hsp_eval_coss_exact : forall (ge : genv) le m bsin ang_e yaw v,
  Genv.find_symbol ge math_util._gSineTable = Some bsin -> gSineTable_intact m bsin ->
  (typeof ang_e = tshort \/ typeof ang_e = tint) -> (forall v0, eval_expr ge empty_env le m ang_e v0 -> v0 = Vint yaw) ->
  eval_expr ge empty_env le m (Ederef (Ebinop Oadd (Ebinop Oadd (Evar math_util._gSineTable (tarray tfloat 0)) (Econst_int (Int.repr 1024) tint) (tptr tfloat)) (Ebinop Oshr (Ecast ang_e tushort) (Econst_int (Int.repr 4) tint) tint) (tptr tfloat)) tfloat) v ->
  let k := Int.unsigned (Int.zero_ext 16 yaw) / 16 in
  0 <= k < 4096 /\ exists c, v = Vsingle c /\ nth_error (gvar_init math_util.v_gSineTable) (Z.to_nat (k + 1024)) = Some (Init_float32 c) /\ f32_fin c /\ (-1 <= f32_R c <= 1)%R.
Proof.
  intros ge le m bsin ang_e yaw v Hsym Hsin Hty Hyaw He k.
  inv He; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef _ tfloat) _ _ _ |- _ => inv Hl end; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => hsp_inv_deref Hd end;
  lazymatch goal with He1 : eval_expr _ _ _ _ (Ebinop Oadd (Ebinop Oadd _ _ _) _ _) _ |- _ => inv He1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
  lazymatch goal with He1a : eval_expr _ _ _ _ (Ebinop Oadd (Evar math_util._gSineTable _) _ _) _ |- _ => inv He1a; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
  lazymatch goal with He2 : eval_expr _ _ _ _ (Evar math_util._gSineTable _) _ |- _ => inv He2; lazymatch goal with Hl2 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl2; [rewrite PTree.gempty in *; discriminate | rewrite Hsym in *; lazymatch goal with E : Some bsin = Some _ |- _ => injection E as <- end] end; lazymatch goal with Hd2 : deref_loc _ _ _ _ _ _ |- _ => hsp_inv_deref Hd2 end end;
  lazymatch goal with H1024 : eval_expr _ _ _ _ (Econst_int (Int.repr 1024) _) _ |- _ => inv H1024; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
  lazymatch goal with Had1 : sem_binary_operation _ Oadd (Vptr bsin Ptrofs.zero) _ (Vint (Int.repr 1024)) _ _ = Some _ |- _ => cbn [typeof] in Had1; rewrite hsp_sem_add_array_int in Had1; cbn [sizeof tfloat] in Had1; injection Had1 as <- end;
  lazymatch goal with He3 : eval_expr _ _ _ _ (Ebinop Oshr _ _ _) _ |- _ => inv He3; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end]; lazymatch goal with Hc : eval_expr _ _ _ _ (Ecast _ tushort) _ |- _ => inv Hc; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end; lazymatch goal with H4 : eval_expr _ _ _ _ (Econst_int (Int.repr 4) _) _ |- _ => inv H4; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end end.
  lazymatch goal with Ha : eval_expr _ _ _ _ ang_e ?va, Hca : sem_cast ?va _ tushort _ = Some ?vc |- _ =>
    pose proof (Hyaw _ Ha) as ->; assert (Hvc : vc = Vint (Int.zero_ext 16 yaw)) by (destruct Hty as [Et|Et]; rewrite Et in Hca; unfold sem_cast, classify_cast in Hca; cbn in Hca; congruence); subst vc end.
  lazymatch goal with Hsh : sem_binary_operation _ Oshr _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hsh; rewrite hsp_sem_shr_tushort in Hsh; inv Hsh end;
  lazymatch goal with Had : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Had; rewrite hsp_sem_add_ptr_int in Had; cbn [sizeof tfloat] in Had; injection Had as <- <- end; rewrite ?Ptrofs.add_zero_l in *.
  assert (Hz : 0 <= Int.unsigned (Int.zero_ext 16 yaw) < 65536) by (rewrite Int.zero_ext_mod by (change Int.zwordsize with 32; lia); change (two_p 16) with 65536; apply Z_mod_lt; lia).
  assert (Hk : 0 <= k < 4096) by (unfold k; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  assert (Hidx : Int.signed (Int.shr (Int.zero_ext 16 yaw) (Int.repr 4)) = k) by (unfold Int.shr, k; rewrite (Int.signed_eq_unsigned (Int.zero_ext 16 yaw)), (Int.unsigned_repr 4), Z.shiftr_div_pow2 by (destruct ose_int_bounds as (?&?&?); lia); change (2 ^ 4) with 16; apply Int.signed_repr; destruct ose_int_bounds as (?&?&?); lia).
  assert (Hofs : Ptrofs.unsigned (Ptrofs.add (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 1024))) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.shr (Int.zero_ext 16 yaw) (Int.repr 4))))) = 4 * (k + 1024))
    by (unfold Ptrofs.of_ints, Ptrofs.mul, Ptrofs.add; rewrite Hidx, (Int.signed_repr 1024) by (destruct ose_int_bounds as (?&?&?); lia); rewrite (Ptrofs.unsigned_repr 4), (Ptrofs.unsigned_repr 1024), (Ptrofs.unsigned_repr (4 * 1024)), (Ptrofs.unsigned_repr k), (Ptrofs.unsigned_repr (4 * k)) by (rewrite obj_ptrofs_max_unsigned; lia); replace (4 * 1024 + 4 * k) with (4 * (k + 1024)) by lia; apply Ptrofs.unsigned_repr; rewrite obj_ptrofs_max_unsigned; lia).
  destruct (gSineTable_all_in_unit_interval (k + 1024) ltac:(lia)) as (c & Hnth & Hfc & Hbc); pose proof (Hsin (k + 1024) c ltac:(lia) Hnth) as Hld; lazymatch goal with H0 : Mem.load Mfloat32 m bsin _ = Some v |- _ => rewrite Hofs, Hld in H0; inv H0 end; split; [exact Hk | exists c; repeat split; first [reflexivity | assumption | exact (proj1 Hbc) | exact (proj2 Hbc)]].
Qed.

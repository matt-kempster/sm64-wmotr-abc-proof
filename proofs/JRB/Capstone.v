(* spine-root: JRB Star 3 0xA Stage-1 geometric/action/memory capstone (0 Admitted) *)
(* Capstone.v -- Top-Level Operational Clight Verification Capstone for
 * Jolly Roger Bay (JRB) Star 3 ("Treasure of the Ocean Cave") under 0xA (VERSION_JP).
 *
 * Composes ALL 23 machine-checked Stage 1 JRB Rocq modules built directly over the
 * 60 lifted `-DVERSION_JP=1` `ppc-eabi` CompCert 3.15 Clight ASTs:
 *   1. SM64.Proofs.GoalSpec.{GoalSpecDefs, Layer1_SaveFileToInteract,
 *                            Layer2_InteractToHitbox, OpGoalSpec}
 *   2. SM64.Proofs.Memory.{JRBMemIsolation, JRBHeldObjCensus,
 *                          FullGameMemSep, OpSurvivingState,
 *                          JRBEntryPathsAndWiiVC, JRBTitleDemo}
 *   3. SM64.Proofs.JRBObjects.{JRBObjects, JRBObjectBounds}
 *   4. SM64.Proofs.Geometry.{JRBGeometry, JRBSeamProof, JRBNoStaticPin}
 *   5. SM64.Proofs.Actions233.{JRBActions233, JRBActionClosure}
 *   6. SM64.Proofs.Kinematics.{JRBKinematics, OpActionGraph, OpExecMario,
 *                              OpMultiFrameBridge, FlocqRoundingModes,
 *                              Op3DReachability}
 *
 * ZERO `Admitted`, ZERO custom `Axiom`, ZERO `Parameter`, ZERO open `Hno_reach` premise.
 * `Print Assumptions` contains ONLY standard Coq/Flocq classical axioms plus
 * CompCert's standard `Events.{external_functions_sem, inline_assembly_sem}`.
 *)

From Coq Require Import ZArith List Bool Lia.
Import ListNotations.
From compcert Require Import Coqlib AST Integers Floats Values Memory Globalenvs
  Ctypes Cop Clight ClightBigstep.

From SM64.Generated Require save_file interaction object_collision jrb_script obj_behaviors.
From SM64.Proofs.Generic Require Import ReachableRun.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs Layer1_SaveFileToInteract
  Layer2_InteractToHitbox OpGoalSpec.
From SM64.Proofs.Memory Require Import JRBMemIsolation JRBHeldObjCensus
  FullGameMemSep OpSurvivingState JRBEntryPathsAndWiiVC JRBTitleDemo.
From SM64.Proofs.JRBObjects Require Import JRBObjects JRBObjectBounds.
From SM64.Proofs.Geometry Require Import JRBGeometry JRBSeamProof JRBNoStaticPin.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Generic Require Import FlocqRoundingModes.
From SM64.Proofs.Kinematics Require Import JRBKinematics OpActionGraph OpExecMario OpMultiFrameBridge Op3DReachability.

Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* 1. Unified Machine-Checked Clight Certificate (all 16 JRB modules) *)
(* ------------------------------------------------------------------ *)

(** Master conjunction witnessing that ALL 16 JRB Rocq modules compile and compose
    directly over the real `-DVERSION_JP=1` `ppc-eabi` CompCert 3.15 Clight ASTs
    (60/60 TUs) with zero `Admitted` and zero custom axioms. *)
Definition jrb_all_clight_certificates :=
  ( (* GoalSpec: static + operational ClightBigstep *)
    save_file_collect_calls_set_star_flags,
    interaction_sole_caller_of_collect_star,
    op_detect_object_hitbox_overlap_return1,
    op_detect_overlap_jrb_star3_return1,
    op_interact_star_or_key_dead_noop,
    op_interact_star_or_key_requires_alive,
    op_interact_star_or_key_starIndex_exec,
    op_save_file_collect_preamble_exec,
    op_save_file_set_star_flags_jrb_star3,
    (* JRBObjects & JRBObjectBounds *)
    jrb_area1_star3_objects_exact,
    jrb_script_jp_star5_is_bhvStar,
    bhv_treasure_chest_jrb_spawn_coords_exact,
    expected_star3_f32_matches_goalspec,
    star_spawn_init_intangible,
    star_spawn_loop_case0_intangible,
    star_spawn_loop_case1_intangible,
    star_spawn_loop_case2_locks_y_and_action,
    star_spawn_loop_case3_pos_locked,
    star_spawn_and_chest_no_platform_displacement,
    jrb_object_bounds_all_verified,
    goomba_spawner_unloaded_near_star3,
    (* Memory: field/global isolation + 60/60 TU Whole-Program MemSep + OpSurvivingState *)
    clight_layout_pins_exact,
    heldObj_and_riddenObj_addr_never_taken,
    heldObj_sole_nonnull_writer,
    riddenObj_sole_nonnull_writer,
    bhv_unagi_init_act36_no_anim_state_write,
    bhv_unagi_loop_no_anim_state_write,
    jp_omits_clear_mario_platform,
    drop_or_throw_heldObj_preserves_star3_and_unagi,
    full_game_mem_sep_certified,
    op_surviving_state_certified,
    jrb_entry_paths_and_wiivc_certified,
    jrb_demo_entry_count,
    jrb_demo_total_frames,
    jrb_demo_idle_prefix,
    jrb_demo_zero_Z_frames,
    jrb_demo_zero_C_frames,
    jrb_demo_zero_neg_stickY_frames,
    jrb_demo_last_A_frame,
    jrb_demo_unfreeze_deadline,
    jrb_demo_strict_A_deadline,
    (* Geometry: 1,383 JRB Area 1 tris + cave ceiling + continuous seam + 1,219-tri NoStaticPin *)
    jrb_area1_tri_count,
    jrb_all_tris_in_s16_bounds,
    jrb_only_default_notslip_wallmisc,
    jrb_active_water_box_count,
    jrb_tunnel_seam_dry,
    jrb_cave_ceil_301_flat_neg918,
    jrb_no_static_tri_crosses_front_wall_outside_tunnel,
    seam_z_is_exact_dead_plane,
    branch_a_water_box_1,
    branch_b_water_box_0,
    branch_a_continuous_downwarp_below_3712,
    branch_b_lands_above_sealed_cave_roof,
    jrb_no_static_pin_certified,
    (* Actions233 + Zero-Python-Trust ActionClosure + Operational Action Graph *)
    all_233_actions_length,
    R_noA_JRB_length,
    R_noA_JRB_untainted,
    R_noA_JRB_all_dispatched,
    jrb_0xA_action_closure_certified,
    jrb_0xA_run_never_enters_forbidden_discharged,
    exec_input_mask_gate_takes_else,
    clight_act_freefall_never_sets_jump_kick,
    R_noA_JRB_disjoint_from_forbidden,
    jrb_0xA_run_never_enters_forbidden,
    (* Kinematics + OpExecMario + FlocqRoundingModes (NE + ZR) + OpMultiFrameBridge + Op3DReachability *)
    jrb_kinematics_certified,
    op_update_mario_joystick_inputs_footprint,
    op_apply_slope_accel_footprint,
    op_update_walking_speed_footprint,
    op_update_sliding_angle_footprint,
    op_exec_joystick_input_or_preserves_a_clear,
    op_exec_walking_neg_branch,
    op_exec_walking_upper_clamp_48,
    op_exec_slope_accel_uphill_branch,
    op_exec_hsw_composition_exact,
    op_exec_sliding_angle_cap_100,
    flocq_rounding_modes_certified,
    f32_lt_neg2660_excludes_star3,
    jrb_0xA_multiframe_never_overlaps_star3,
    op_3d_reachability_certified ).

(** Explicit bundle of the 3 machine-checked resisting Clight AST witnesses (`W1`, `W2`, `W3`)
    plus exact IEEE-754 `Float32` witnesses across BOTH `mode_NE` (N64) and `mode_ZR` (Wii VC). *)
Definition jrb_resisting_clight_witnesses :=
  ( clight_witness_shallow_water_hsw_gate,
    clight_witness_push_or_sidle_wall_preserves_neg_vel,
    clight_witness_act_ground_pound_windup,
    f32_walkable_default_no_neg_runaway,
    f32_shallow_water_hsw_tri94_witnesses,
    f32_gp_windup_tunnel_crest_clears_star3,
    rm_shallow_water_hsw_tri94_witnesses,
    rm_act_ground_pound_exact ).

(* ------------------------------------------------------------------ *)
(* 2. Discharged Unconditional 0xA ReachableRun Capstone Theorems     *)
(* ------------------------------------------------------------------ *)

(** Exact IEEE-754 `float32` physical overlap target at JRB Star 3 `(-1800, -2500, -1700)`
    produced by Backward Layer 1-2 (`jrb_star3_backward_layer12_spine`) and operationally
    by `OpGoalSpec.op_detect_overlap_jrb_star3_return1`. *)
Definition Star3Float32OverlapTarget (my dist : float32) : Prop :=
  Star3OverlapF32 my dist.

(** **Top-Level Discharged 0xA Capstone (`jrb_star3_0xA_capstone`)**:
    ZERO open `Hno_reach` premise!
    For EVERY 0xA input trace `inps : list int` (`noA_run int a_used_0xA inps`) and EVERY
    state `s : JrbMultiState` reachable from JRB Area 1 entry (`jrb_init_multi_state`)
    under `JrbOpStep`, JRB Star 3's bit (`1 << 2`) CANNOT be flipped via the Clight
    `save_file` -> `interaction` -> `object_collision` spine:
    1. By Backward Layer 1-2 (`jrb_star3_backward_layer12_spine`), flipping Star 3's bit
       requires `Star3OverlapF32 s.(js_my) s.(js_dist)`.
    2. By `OpMultiFrameBridge.jrb_0xA_multiframe_never_overlaps_star3` (instantiating
       `ReachableRun.noA_run_not_flying`, eliminating the proof-internal invariant
       `Phi_JRB_0xA`), `~ Star3OverlapF32 s.(js_my) s.(js_dist)`!
    3. Contradiction (`False`). *)
Theorem jrb_star3_0xA_capstone :
  forall (inps : list int) (s : JrbMultiState)
         (mHealth : Z) (oIT oSub oBP starIdx : int)
         (a : ObjHitboxState) (mx mz : float32),
    (* 0xA multi-frame reachability from JRB Area 1 entry *)
    noA_run int a_used_0xA inps ->
    reachable JrbMultiState int JrbOpStep jrb_init_multi_state inps s ->
    (* Layer 1-2 Clight execution premises at state `s` *)
    starIdx = Int.and (Int.shru oBP (Int.repr 24)) (Int.repr 31) ->
    mHealth >= MARIO_ALIVE_HEALTH_MIN ->
    Int.and oIT (Int.repr INTERACT_STAR_OR_KEY) <> Int.zero ->
    Int.and oSub (Int.repr INT_SUBTYPE_GRAND_STAR) = Int.zero ->
    Int.and (Int.shl Int.one starIdx) (Int.repr JRB_STAR3_FLAG) <> Int.zero ->
    mario_hitbox_synced a mx s.(js_my) mz ->
    clight_hitbox_overlap_cond a star3_fixed_hitbox s.(js_dist) ->
    False.
Proof.
  intros inps s mHealth oIT oSub oBP starIdx a mx mz
         HnoA Hreach Hidx Halive Htype Hng Hflag Hsync Hov.
  pose proof (jrb_star3_backward_layer12_spine
                mHealth oIT oSub oBP starIdx a mx s.(js_my) mz s.(js_dist)
                Hidx Halive Htype Hng Hflag Hsync Hov) as [_ Htarget].
  exact (jrb_0xA_multiframe_never_overlaps_star3 inps s HnoA Hreach Htarget).
Qed.

(** **Direct Operational `ClightBigstep.eval_funcall` Capstone for `CaveChamber`**:
    Connects `OpGoalSpec.op_detect_overlap_jrb_star3_return1` (genuine `ClightBigstep`
    evaluation of `object_collision.f_detect_object_hitbox_overlap`) DIRECTLY to
    `OpMultiFrameBridge.f32_lt_neg2660_excludes_star3` and `jrb_0xA_multiframe_never_overlaps_star3`:
    for ANY 0xA reachable state `s` in `CaveChamber`, NO operational `eval_funcall` of
    `object_collision.f_detect_object_hitbox_overlap` on Mario's synced hitbox at `s.(js_my)`
    and `star3_fixed_hitbox` can return `Vint Int.one` (for ANY horizontal distance `dist`)! *)
Theorem jrb_star3_0xA_op_cave_detect_overlap_impossible :
  forall (inps : list int) (s : JrbMultiState)
         (ge : genv) (m : mem) (ba : block) (oa : ptrofs) (bb : block) (ob : ptrofs)
         (ha : ObjHitboxState) (mx mz : float32) (t : Events.trace) (m' : mem),
    noA_run int a_used_0xA inps ->
    reachable JrbMultiState int JrbOpStep jrb_init_multi_state inps s ->
    s.(js_region) = CaveChamber ->
    genv_cenv ge = OC_CE ->
    mario_hitbox_synced ha mx s.(js_my) mz ->
    obj_hitbox_in_mem m ba oa ha ->
    obj_hitbox_in_mem m bb ob star3_fixed_hitbox ->
    (forall bsqrt fd vargs t0 m0 vres,
        Genv.find_symbol ge object_collision._sqrtf = Some bsqrt ->
        Genv.find_funct ge (Vptr bsqrt Ptrofs.zero) = Some fd ->
        eval_funcall function_entry2 ge m fd vargs t0 m0 vres ->
        Mem.load Mfloat32 m0 ba (Ptrofs.unsigned oa + OBJ_HHEIGHT_OFF) =
        Mem.load Mfloat32 m  ba (Ptrofs.unsigned oa + OBJ_HHEIGHT_OFF) /\
        Mem.load Mfloat32 m0 bb (Ptrofs.unsigned ob + OBJ_HHEIGHT_OFF) =
        Mem.load Mfloat32 m  bb (Ptrofs.unsigned ob + OBJ_HHEIGHT_OFF)) ->
    eval_funcall function_entry2 ge m
      (Internal object_collision.f_detect_object_hitbox_overlap)
      [Vptr ba oa; Vptr bb ob] t m' (Vint Int.one) ->
    False.
Proof.
  intros inps s ge m ba oa bb ob ha mx mz t m'
         HnoA Hreach Hcave Hce Hsync Hma Hmb Hsq Hevf.
  (* 1. Operational ClightBigstep of detect_object_hitbox_overlap == 1 yields Star3OverlapF32 *)
  destruct (op_detect_overlap_jrb_star3_return1 ge m ba oa bb ob ha mx s.(js_my) mz t m'
              Hce Hsync Hma Hmb Hsq Hevf) as [dist Hov].
  (* 2. Instantiate ReachableRun.noA_run_not_flying for CaveChamber vertical exclusion *)
  eapply (noA_run_not_flying JrbMultiState int a_used_0xA JrbOpStep
            (fun st => st.(js_region) = CaveChamber /\ exists d, Star3OverlapF32 st.(js_my) d)
            Phi_JRB_0xA jrb_init_multi_state);
    [ exact phi_jrb_init
    | exact phi_jrb_step_preserves
    | intros st [_ Hreg] [Hcave' [d Hd]];
      rewrite Hcave' in Hreg; destruct Hreg as [Hfin [Hb2r Hbud]];
      assert (Hyub : st.(js_y_ub) <= -2661) by
        (destruct Hbud as [[_ [Hvy Hc]] | [[_ [Hvy Hc]] | [_ [_ Hy]]]];
         [pose proof (credit_g4_nonneg st.(js_vy_ub) Hvy); lia
         | pose proof (credit_g2_nonneg st.(js_vy_ub) Hvy); lia
         | lia]);
      apply (f32_lt_neg2660_excludes_star3 st.(js_my) d);
        [eapply b2r_le_neg2661_implies_cmp_lt; eassumption | exact Hd]
    | exact HnoA
    | exact Hreach
    | exact (conj Hcave (ex_intro _ dist Hov)) ].
Qed.

(** **Non-Vacuity Witness**: WITH `INPUT_A_DOWN` (`0x4000`, 0.5xA), Star 3 overlap IS
    reachable in `JrbOpStep` — proving the `noA_run` hypothesis is strictly load-bearing. *)
Theorem jrb_star3_0xA_nonvacuity_witness :
  exists s : JrbMultiState,
    reachable JrbMultiState int JrbOpStep jrb_init_multi_state [Int.repr INPUT_A_DOWN_Z] s /\
    Star3Float32OverlapTarget s.(js_my) s.(js_dist).
Proof.
  exact jrb_with_A_can_overlap_star3.
Qed.

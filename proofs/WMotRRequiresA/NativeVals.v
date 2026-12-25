(* ====================================================================== *)
(* NativeVals.v -- the row BhvStep.native_vals is PROVED: a native of the  *)
(* bulk stores no pointer but to a SafeB block (GOAL 2 objects,            *)
(* 2026-12-24; dropped from ObjRows.rest_keeps).                           *)
(* nat_tab: 291 entries, the objects step's native bodies and all they      *)
(* call, callees first, found by a fixpoint search and re-checked here     *)
(* against the generated Clight in one vm sweep (nat_tab_ok).  It also     *)
(* holds the spawning natives' values (tab_vals), which their open         *)
(* native_res sites need.                                                  *)
(* ====================================================================== *)
From Coq Require Import ZArith List Bool.
From compcert Require Import Coqlib Integers Values AST Memory Maps Globalenvs Ctypes Clight
  ClightBigstep Clightdefs.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve MWFReal SpawnBodies.
From SM64.Proofs Require CensusV2 FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld BhvStep ClearKeep ObjFamily ObjInv ObjSelf ObjFrame SpawnNv NvTab NativeSweep.
From SM64.Generated Require mario behavior_script object_list_processor.
Import ListNotations.
Import ClightNotations.
Local Open Scope Z_scope.
Local Open Scope clight_scope.

Module OW := ObjWorld.

Local Open Scope string_scope.

Definition nat_tab : list NvTab.nent := [
  ($"mario_set_forward_vel", 0%nat, true, true);
  ($"mario_get_floor_class", 0%nat, true, true);
  ($"mario_facing_downhill", 0%nat, true, true);
  ($"set_mario_action_submerged", 0%nat, true, false);
  ($"set_mario_action_submerged", 0%nat, false, true);
  ($"mario_ready_to_speak", 5%nat, true, true);
  ($"bhv_pole_init", 9%nat, true, true);
  ($"scale_bubble_sin", 9%nat, true, true);
  ($"opened_cannon_act_2", 9%nat, true, true);
  ($"opened_cannon_act_3", 9%nat, true, true);
  ($"set_home_to_mario", 9%nat, true, true);
  ($"set_y_home_to_pos", 9%nat, true, true);
  ($"slow_star_rotation", 9%nat, true, true);
  ($"bhv_coin_formation_init", 9%nat, true, true);
  ($"clear_particle_flags", 9%nat, true, true);
  ($"exclamation_box_act_5", 9%nat, true, true);
  ($"get_additive_y_vel_for_jumps", 11%nat, true, true);
  ($"find_wall_collisions_from_list", 12%nat, true, false);
  ($"find_floor_from_list", 12%nat, true, false);
  ($"find_floor_from_list", 12%nat, false, true);
  ($"find_floor_height", 12%nat, true, true);
  ($"find_water_level", 12%nat, true, true);
  ($"vec3f_copy", 13%nat, false, false);
  ($"vec3f_set", 13%nat, false, false);
  ($"vec3s_copy", 13%nat, false, false);
  ($"vec3s_set", 13%nat, false, false);
  ($"vec3f_cross", 13%nat, false, false);
  ($"vec3f_normalize", 13%nat, false, false);
  ($"mtxf_identity", 13%nat, true, true);
  ($"mtxf_rotate_zxy_and_translate", 13%nat, true, true);
  ($"atan2_lookup", 13%nat, true, true);
  ($"segmented_to_virtual", 14%nat, true, false);
  ($"segmented_to_virtual", 14%nat, false, true);
  ($"alloc_display_list", 14%nat, true, true);
  ($"set_object_respawn_info_bits", 16%nat, true, true);
  ($"geo_add_child", 18%nat, true, false);
  ($"geo_remove_child", 18%nat, true, false);
  ($"geo_obj_init", 18%nat, true, false);
  ($"save_file_set_flags", 19%nat, true, true);
  ($"save_file_clear_flags", 19%nat, true, true);
  ($"save_file_get_flags", 19%nat, false, true);
  ($"save_file_get_star_flags", 19%nat, true, true);
  ($"save_file_is_cannon_unlocked", 19%nat, true, true);
  ($"save_file_set_cannon_unlocked", 19%nat, true, true);
  ($"obj_apply_scale_to_matrix", 21%nat, true, true);
  ($"dist_between_objects", 21%nat, false, false);
  ($"dist_between_objects", 21%nat, false, true);
  ($"approach_s16_symmetric", 21%nat, true, false);
  ($"approach_s16_symmetric", 21%nat, false, true);
  ($"obj_set_parent_relative_pos", 21%nat, true, true);
  ($"obj_set_pos", 21%nat, true, true);
  ($"obj_set_angle", 21%nat, true, false);
  ($"obj_copy_pos", 21%nat, true, true);
  ($"obj_copy_angle", 21%nat, true, false);
  ($"obj_scale_xyz", 21%nat, true, true);
  ($"obj_scale", 21%nat, true, true);
  ($"cur_obj_scale", 21%nat, true, true);
  ($"cur_obj_enable_rendering", 21%nat, true, true);
  ($"cur_obj_disable_rendering", 21%nat, true, true);
  ($"cur_obj_unhide", 21%nat, true, true);
  ($"cur_obj_hide", 21%nat, true, true);
  ($"cur_obj_set_pos_relative", 21%nat, true, false);
  ($"get_object_list_from_behavior", 21%nat, true, true);
  ($"find_unimportant_object", 21%nat, true, true);
  ($"cur_obj_check_if_near_animation_end", 21%nat, true, true);
  ($"cur_obj_set_model", 21%nat, true, false);
  ($"obj_mark_for_deletion", 21%nat, true, true);
  ($"cur_obj_become_intangible", 21%nat, true, true);
  ($"cur_obj_become_tangible", 21%nat, true, true);
  ($"cur_obj_update_floor_height", 21%nat, true, true);
  ($"cur_obj_update_floor_height_and_get_floor", 21%nat, false, true);
  ($"apply_drag_to_value", 21%nat, true, true);
  ($"cur_obj_move_xz", 21%nat, true, true);
  ($"cur_obj_move_update_underwater_flags", 21%nat, true, true);
  ($"clear_move_flag", 21%nat, true, true);
  ($"abs_angle_diff", 21%nat, true, true);
  ($"cur_obj_compute_vel_xz", 21%nat, true, true);
  ($"obj_check_if_collided_with_object", 21%nat, true, true);
  ($"obj_set_billboard", 21%nat, true, true);
  ($"cur_obj_within_12k_bounds", 21%nat, true, true);
  ($"obj_translate_local", 21%nat, true, true);
  ($"cur_obj_rotate_face_angle_using_vel", 21%nat, true, true);
  ($"absf", 21%nat, true, false);
  ($"absf", 21%nat, false, true);
  ($"cur_obj_wait_then_blink", 21%nat, true, true);
  ($"cur_obj_is_mario_ground_pounding_platform", 21%nat, true, true);
  ($"cur_obj_push_mario_away", 21%nat, true, true);
  ($"bit_shift_left", 21%nat, true, true);
  ($"is_item_in_array", 21%nat, true, true);
  ($"cur_obj_if_hit_wall_bounce_away", 21%nat, true, true);
  ($"set_time_stop_flags", 21%nat, true, true);
  ($"clear_time_stop_flags", 21%nat, true, true);
  ($"cur_obj_has_model", 21%nat, true, true);
  ($"deallocate_object", 30%nat, true, false);
  ($"snap_object_to_floor", 30%nat, true, true);
  ($"mark_obj_for_deletion", 30%nat, true, true);
  ($"alloc_surface_node", 31%nat, false, true);
  ($"alloc_surface", 31%nat, false, true);
  ($"min_3", 31%nat, true, false);
  ($"min_3", 31%nat, false, true);
  ($"max_3", 31%nat, true, false);
  ($"max_3", 31%nat, false, true);
  ($"lower_cell_index", 31%nat, true, true);
  ($"upper_cell_index", 31%nat, true, true);
  ($"surface_has_force", 31%nat, true, true);
  ($"surf_has_no_cam_collision", 31%nat, true, true);
  ($"start_object_cutscene", 34%nat, true, false);
  ($"func_8031D690", 39%nat, true, true);
  ($"seq_player_fade_to_normal_volume", 39%nat, true, true);
  ($"seq_player_fade_to_target_volume", 39%nat, true, true);
  ($"play_sound", 39%nat, true, false);
  ($"random_u16", 42%nat, true, true);
  ($"bhv_cmd_deactivate", 42%nat, true, true);
  ($"bhv_cmd_break", 42%nat, true, true);
  ($"bhv_cmd_break_unused", 42%nat, true, true);
  ($"turn_obj_away_from_surface", 43%nat, true, true);
  ($"calc_obj_friction", 43%nat, true, true);
  ($"obj_update_pos_vel_xz", 43%nat, true, true);
  ($"obj_move_xyz_using_fvel_and_yaw", 43%nat, true, true);
  ($"is_point_within_radius_of_mario", 43%nat, true, true);
  ($"obj_flicker_and_disappear", 43%nat, true, true);
  ($"obj_check_floor_death", 43%nat, true, true);
  ($"bhv_bobomb_buddy_init", 43%nat, true, true);
  ($"bhv_object_water_wave_loop", 43%nat, true, true);
  ($"bhv_celebration_star_sparkle_loop", 43%nat, true, true);
  ($"cap_check_quicksand", 43%nat, true, true);
  ($"bhv_wing_cap_init", 43%nat, true, true);
  ($"cap_scale_vertically", 43%nat, true, true);
  ($"bhv_metal_cap_init", 43%nat, true, true);
  ($"bhv_vanish_cap_init", 43%nat, true, true);
  ($"bhv_1up_common_init", 43%nat, true, true);
  ($"one_up_loop_in_air", 43%nat, true, true);
  ($"bhv_orange_number_init", 43%nat, true, true);
  ($"bhv_red_coin_star_marker_init", 49%nat, true, true);
  ($"set_mario_y_vel_based_on_fspeed", 0%nat, true, true);
  ($"set_mario_action_moving", 0%nat, true, false);
  ($"set_mario_action_moving", 0%nat, false, true);
  ($"set_mario_action_cutscene", 0%nat, true, false);
  ($"set_mario_action_cutscene", 0%nat, false, true);
  ($"opened_cannon_act_0", 9%nat, true, true);
  ($"opened_cannon_act_1", 9%nat, true, true);
  ($"bhv_cannon_barrel_loop", 9%nat, true, true);
  ($"bhv_coin_sparkles_loop", 9%nat, true, true);
  ($"bhv_rotating_exclamation_box_loop", 9%nat, true, true);
  ($"exclamation_box_act_0", 9%nat, true, true);
  ($"bhv_sound_spawner_init", 9%nat, true, true);
  ($"bhv_pole_base_loop", 9%nat, true, true);
  ($"bhv_idle_water_wave_loop", 9%nat, true, true);
  ($"bhv_bubble_splash_init", 9%nat, true, true);
  ($"bhv_wave_trail_shrink", 9%nat, true, true);
  ($"find_wall_collisions", 12%nat, true, false);
  ($"atan2s", 13%nat, true, true);
  ($"geo_obj_init_animation", 18%nat, true, false);
  ($"cur_obj_rotate_yaw_toward", 21%nat, true, false);
  ($"obj_copy_pos_and_angle", 21%nat, true, false);
  ($"cur_obj_set_pos_relative_to_parent", 21%nat, true, false);
  ($"cur_obj_find_nearest_object_with_behavior", 21%nat, true, true);
  ($"count_objects_with_behavior", 21%nat, true, true);
  ($"cur_obj_apply_drag_xz", 21%nat, true, true);
  ($"cur_obj_move_update_ground_air_flags", 21%nat, true, true);
  ($"cur_obj_move_y_and_get_water_level", 21%nat, true, true);
  ($"cur_obj_set_behavior", 21%nat, true, false);
  ($"cur_obj_move_using_vel_and_gravity", 21%nat, true, true);
  ($"obj_build_transform_from_pos_and_angle", 21%nat, true, true);
  ($"obj_set_hitbox", 21%nat, true, false);
  ($"bhv_init_room", 21%nat, true, true);
  ($"cur_obj_was_attacked_or_ground_pounded", 21%nat, true, true);
  ($"try_allocate_object", 30%nat, true, false);
  ($"read_surface_data", 31%nat, false, false);
  ($"read_surface_data", 31%nat, false, true);
  ($"cutscene_object_with_dialog", 34%nat, true, false);
  ($"cutscene_object", 34%nat, true, false);
  ($"begin_background_music_fade", 39%nat, true, true);
  ($"random_float", 42%nat, true, true);
  ($"set_object_visibility", 43%nat, true, true);
  ($"bhv_object_water_wave_init", 43%nat, true, true);
  ($"bhv_celebration_star_init", 43%nat, true, true);
  ($"celeb_star_act_face_camera", 43%nat, true, true);
  ($"cap_despawn", 43%nat, true, true);
  ($"cap_sink_quicksand", 43%nat, true, true);
  ($"normal_cap_set_save_flags", 43%nat, true, true);
  ($"bhv_collect_star_loop", 43%nat, true, true);
  ($"bhv_1up_init", 43%nat, true, true);
  ($"cur_obj_play_sound_1", 46%nat, true, false);
  ($"cur_obj_play_sound_2", 46%nat, true, false);
  ($"set_mario_action_airborne", 0%nat, true, false);
  ($"set_mario_action_airborne", 0%nat, false, true);
  ($"bhv_bubble_wave_init", 9%nat, true, true);
  ($"opened_cannon_act_4", 9%nat, true, true);
  ($"opened_cannon_act_6", 9%nat, true, true);
  ($"opened_cannon_act_5", 9%nat, true, true);
  ($"bhv_white_puff_exploding_loop", 9%nat, true, true);
  ($"bhv_spawned_star_init", 9%nat, true, true);
  ($"bhv_black_smoke_mario_loop", 9%nat, true, true);
  ($"bhv_tree_snow_or_leaf_loop", 9%nat, true, true);
  ($"jumping_box_act_0", 9%nat, true, true);
  ($"bhv_water_droplet_splash_init", 9%nat, true, true);
  ($"obj_turn_toward_object", 21%nat, true, false);
  ($"obj_build_relative_transform", 21%nat, true, true);
  ($"cur_obj_init_animation_with_sound", 21%nat, true, false);
  ($"cur_obj_nearest_object_with_behavior", 21%nat, true, true);
  ($"cur_obj_move_y", 21%nat, true, true);
  ($"cur_obj_detect_steep_floor", 21%nat, true, true);
  ($"cur_obj_move_using_fvel_and_gravity", 21%nat, true, true);
  ($"cur_obj_angle_to_home", 21%nat, true, true);
  ($"random_f32_around_zero", 21%nat, true, true);
  ($"obj_scale_random", 21%nat, true, true);
  ($"obj_translate_xyz_random", 21%nat, true, true);
  ($"obj_translate_xz_random", 21%nat, true, true);
  ($"transform_object_vertices", 31%nat, true, false);
  ($"update_background_music_after_sound", 39%nat, true, true);
  ($"turn_obj_away_from_steep_floor", 43%nat, true, true);
  ($"curr_obj_random_blink", 43%nat, true, true);
  ($"bobomb_buddy_act_turn_to_talk", 43%nat, true, true);
  ($"bhv_object_bubble_init", 43%nat, true, true);
  ($"bhv_star_spawn_init", 43%nat, true, true);
  ($"set_mario_action", 0%nat, true, false);
  ($"bhv_particle_init", 9%nat, true, true);
  ($"bhv_punch_tiny_triangle_loop", 9%nat, true, true);
  ($"bhv_wall_tiny_star_particle_loop", 9%nat, true, true);
  ($"bhv_pound_tiny_star_particle_loop", 9%nat, true, true);
  ($"bhv_water_mist_loop", 9%nat, true, true);
  ($"bhv_wind_loop", 9%nat, true, true);
  ($"bhv_koopa_shell_flame_loop", 9%nat, true, true);
  ($"exclamation_box_act_3", 9%nat, true, true);
  ($"bhv_white_puff_1_loop", 9%nat, true, true);
  ($"bhv_white_puff_2_loop", 9%nat, true, true);
  ($"cur_obj_unrender_set_action_and_anim", 21%nat, true, false);
  ($"cur_obj_move_after_thrown_or_dropped", 21%nat, true, true);
  ($"cur_obj_move_standard", 21%nat, true, true);
  ($"stop_sounds_from_source", 39%nat, true, true);
  ($"bhv_1up_hidden_in_pole_trigger_loop", 43%nat, true, true);
  ($"cur_obj_get_thrown_or_placed", 21%nat, true, false);
  ($"cur_obj_get_dropped", 21%nat, true, true);
  ($"unload_object", 30%nat, true, false);
  ($"allocate_object", 30%nat, true, false);
  ($"create_object", 30%nat, true, false);
  ($"spawn_object_at_origin", 21%nat, true, false);
  ($"spawn_object_abs_with_rot", 21%nat, true, false);
  ($"spawn_object", 21%nat, true, false);
  ($"spawn_object_with_scale", 21%nat, true, false);
  ($"spawn_object_relative", 21%nat, true, false);
  ($"bhv_object_bubble_loop", 43%nat, true, true);
  ($"bhv_small_water_wave_loop", 9%nat, true, true);
  ($"bhv_water_waves_init", 9%nat, true, true);
  ($"bhv_coin_sparkles_init", 9%nat, true, true);
  ($"bhv_golden_coin_sparkles_loop", 9%nat, true, true);
  ($"bhv_punch_tiny_triangle_init", 9%nat, true, true);
  ($"bhv_tiny_star_particles_init", 9%nat, true, true);
  ($"bhv_pound_tiny_star_particle_init", 9%nat, true, true);
  ($"bhv_water_mist_spawn_loop", 9%nat, true, true);
  ($"spawn_triangle_break_particles", 9%nat, true, false);
  ($"bhv_flame_mario_loop", 9%nat, true, true);
  ($"bhv_snow_leaf_particle_spawn_init", 9%nat, true, true);
  ($"koopa_shell_spawn_water_drop", 9%nat, true, true);
  ($"bhv_koopa_shell_flame_spawn", 9%nat, true, true);
  ($"koopa_shell_spawn_sparkles", 9%nat, true, true);
  ($"exclamation_box_act_1", 9%nat, true, true);
  ($"exclamation_box_spawn_contents", 9%nat, true, false);
  ($"spawn_water_droplet", 21%nat, true, false);
  ($"try_to_spawn_object", 21%nat, true, false);
  ($"obj_spawn_loot_coins", 21%nat, true, false);
  ($"cur_obj_spawn_particles", 21%nat, true, true);
  ($"obj_splash", 43%nat, true, true);
  ($"spawn_orange_number", 43%nat, true, false);
  ($"coin_collected", 43%nat, true, true);
  ($"bhv_cannon_closed_init", 43%nat, true, true);
  ($"spawn_star", 43%nat, true, false);
  ($"spawn_star", 43%nat, false, true);
  ($"bhv_hidden_red_coin_star_init", 43%nat, true, true);
  ($"bhv_1up_hidden_in_pole_spawner_loop", 43%nat, true, true);
  ($"bhv_orange_number_loop", 43%nat, true, true);
  ($"create_sound_spawner", 46%nat, true, false);
  ($"try_do_mario_debug_object_spawn", 47%nat, true, true);
  ($"bhv_particle_loop", 9%nat, true, true);
  ($"spawn_mist_particles_variable", 9%nat, true, true);
  ($"bhv_yellow_coin_loop", 9%nat, true, true);
  ($"spawn_mist_from_global", 9%nat, true, true);
  ($"bhv_ground_sand_init", 9%nat, true, true);
  ($"bhv_ground_snow_init", 9%nat, true, true);
  ($"bhv_sparkle_spawn_loop", 9%nat, true, true);
  ($"bhv_water_droplet_loop", 9%nat, true, true);
  ($"obj_spawn_loot_blue_coins", 21%nat, true, false);
  ($"obj_spawn_loot_yellow_coins", 21%nat, true, false);
  ($"cannon_door_act_opening", 43%nat, true, true);
  ($"spawn_red_coin_cutscene_star", 43%nat, true, true);
  ($"bhv_pound_white_puffs_init", 9%nat, true, true);
  ($"spawn_mist_particles", 21%nat, true, true);
  ($"obj_explode_and_spawn_coins", 21%nat, true, true);
  ($"bhv_cannon_closed_loop", 43%nat, true, true);
  ($"bhv_star_key_collection_puff_spawner_loop", 43%nat, true, true)
].
Local Close Scope string_scope.
Local Close Scope clight_scope.

(* the nullary entries of the footprint table (what native_vals quantifies
   over), each in the value table; over variable tables (docs/coq-traps) *)
Definition nul_chk (tab : list ObjFrame.s_cand) (vt : list NvTab.vent) : bool :=
  forallb (fun c => let '(f, _, ks) := c in match ks with
     | [] => existsb (fun en => let '(f', _, p) := en in Pos.eqb f' f && p) vt
     | _ => true end) tab.
Lemma nul_chk_ok : nul_chk ObjFrame.self_tab_n (NvTab.vt_of NvTab.vt0 nat_tab) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma nul_in : forall tab vt x, nul_chk tab vt = true -> BhvStep.has_null x tab = true ->
  exists r, In (x, r, true) vt.
Proof.
  intros tab vt x A H. unfold BhvStep.has_null in H. apply existsb_exists in H as ([[f i] ks] & Hin & E).
  apply andb_prop in E as [E1 E2]. apply Pos.eqb_eq in E1. subst f. destruct ks as [| k ks]; [ | discriminate E2 ].
  pose proof (proj1 (forallb_forall _ _) A _ Hin) as B. cbv beta iota in B.
  apply existsb_exists in B as ([[f' r] p] & Hv & E). apply andb_prop in E as [E1 E3].
  apply Pos.eqb_eq in E1. subst f' p. exists r. exact Hv.
Qed.
Lemma nat_tab_ok : NvTab.tab_ok NvTab.gsv NvTab.vt0 nat_tab = true.
Proof. vm_compute. reflexivity. Qed.

Section NV.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Notation G := (lp_ge lp).
  Variables (bm bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Variables (go pool : block) (oc : Z) (bcc : block) (st0 : vst) (nb0 : block) (X : mem -> Prop).
  Hypothesis Hgo : Genv.find_symbol G BhvStep.BS._gCurrentObject = Some go.
  Hypothesis Hpool : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BhvStep.BS._gCurBhvCommand = Some bcc.
  Notation INV := (ObjInv.INVk lp bm bc0 oc0 SafeB go pool oc bcc st0 nb0 X).
  Notation Qk := (ObjFamily.Qfam (v_s st0)).

  (* a generic state's memory is SafeB-closed (its ghost is; the step
     before it wrote script pointers only) *)
  Lemma inv_lc : forall m st, INV st m -> existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts = false ->
    NvTab.LC lp m SafeB /\ forall S, NvTab.LC lp m S -> NvTab.RC3 lp S m.
  Proof.
    intros m st (Hn & Hcu & _ & _ & g & HGs & Hgn & U & NV) Hgen.
    assert (HP : ClearKeep.Pobjc lp bm bc0 oc0 SafeB g).
    { destruct HGs as [(_ & HP & _) | [(Hwp & _) | [(_ & Es & _) | [(_ & (Es & _) & _) | (_ & Es & _)]]]];
        [ exact HP | exfalso .. ].
      - rewrite (ObjInv.W_sp st Hwp) in Hgen. discriminate Hgen.
      - subst st. cbn [v_s ObjInv.sL] in Hgen. rewrite ObjInv.P_sp in Hgen. discriminate Hgen.
      - rewrite Es, ObjInv.P_sp in Hgen. discriminate Hgen.
      - rewrite Es, ObjInv.P_sp in Hgen. discriminate Hgen. }
    pose proof HP as ((_ & _ & HM) & _).
    assert (Hv : forall b, SafeB b -> Plt b (Mem.nextblock g)) by exact (mwf_real_safe_valid lp bm bc0 oc0 SafeB g HM).
    split.
    { apply (NvTab.lc_step lp g m SafeB (Ple_trans _ _ _ Hgn Hn) NV).
      split; [ exact HSafeB_gsv | split; [ exact HSafeB_scr | split; [ exact Hv | ] ] ].
      intros b ofs b' o' Hb L. exact (mwf_real_chase_step lp bm bc0 oc0 SafeB g b ofs b' o' HM Hb L). }
    intros S (Sg & _ & Sv & Sc).
    assert (HR : SpawnNv.R7 S m) by (split; [ exact Sv | exact Sc ]).
    split; [ exact HR | ].
    (* gMarioObject holds a slot (obj_w, off the step's frame); the pool is
       in S: gCurrentObject points into it *)
    intros x b Hx Hs. unfold CensusV2.mem_id, NvTab.cs in Hx. cbn [existsb] in Hx. rewrite orb_false_r in Hx.
    apply Pos.eqb_eq in Hx. subst x.
    assert (HPl : S pool).
    { apply (proj2 HR go Ptrofs.zero pool (Ptrofs.repr oc)); [ | exact Hcu ].
      apply (Sg BhvStep.BS._gCurrentObject go); [ vm_compute; reflexivity | exact Hgo ]. }
    split; [ exact (Plt_Ple_trans _ _ _ (ObjInv.sym_valid lp bm bc0 oc0 SafeB g _ b HP Hs) (Ple_trans _ _ _ Hgn Hn)) | ].
    destruct HP as (_ & _ & _ & _ & _ & How).
    destruct How as (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    change object_list_processor._gMarioObject with mario._gMarioObject in S5.
    rewrite Hs in S5. injection S5 as <-. rewrite Hpool in S1. injection S1 as <-.
    destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (k & _ & L & _).
    assert (Nb : b <> bcc) by exact (ClearKeep.symne_b _ _ _ _ _ Hbcc Hs ltac:(vm_compute; reflexivity)).
    assert (Np : b <> pool) by exact (ClearKeep.symne_b _ _ _ _ _ Hpool Hs ltac:(vm_compute; reflexivity)).
    assert (Lm : Mem.load Mint32 m b 0 = Some (OW.slot_v pool k)).
    { rewrite (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (BhvStep.valid_of_load _ _ _ _ _ L)); [ exact L | ].
      intros i _. split; [ exact Nb | intros (E & _); exact (Np E) ]. }
    intros v Lv. rewrite Lm in Lv. injection Lv as <-. intros bb oo E. injection E as <- _. exact HPl.
  Qed.

  (* any native of the table, run at a generic state, stores pointers into S only *)
  Theorem tab_vals : forall m st fid r bfn fd t m1 vres,
    INV st m -> existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts = false ->
    forall S, NvTab.LC lp m S -> In (fid, r, true) (NvTab.vt_of NvTab.vt0 nat_tab) ->
    Genv.find_symbol G fid = Some bfn -> Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 G m fd [] t m1 vres -> BhvStep.nvB S m m1.
  Proof.
    intros m st fid r bfn fd t m1 vres HI Hgen S HS Hin Hs Hff Hev.
    pose proof (NvTab.tab_sound lp H12 S NvTab.gsv (proj1 HS) nat_tab NvTab.vt0
                  (NvTab.vt0_good lp H12 Hsq S) nat_tab_ok) as T.
    apply SpawnNv.NI_nvB.
    exact (proj1 (T fid r true Hin bfn fd Hs Hff m m [] t m1 vres Hev
                    (fun E => ltac:(discriminate E)) (proj2 (inv_lc m st HI Hgen) S HS) (SpawnNv.NI_refl S m))).
  Qed.

  (* THE ROW BhvStep.native_vals, PROVED *)
  Theorem vals_k : BhvStep.native_vals lp pool oc bcc INV Qk (NvTab.PVr lp).
  Proof.
    intros m st fid bfn fd t m1 vres HI _ _ _ Hgen Hn Hs Hff Hev.
    destruct (nul_in _ _ fid nul_chk_ok Hn) as (r & Hin).
    apply (NvTab.nvB_all lp m m1 SafeB (proj1 (inv_lc m st HI Hgen))).
    intros S HS. exact (tab_vals m st fid r bfn fd t m1 vres HI Hgen S HS Hin Hs Hff Hev).
  Qed.
End NV.

(* ---------------------------------------------------------------------- *)
(* THE 48 OPEN native_res SITES, CLASSED (computed: reference closures of  *)
(* the generated ASTs, and nat_tab).                                       *)
(*  A 37 reach allocate_object.  36 of them spawn by their own code        *)
(*    (bhv_yellow_coin_init only names its script, whose loop spawns).     *)
(*    Each needs, at the CALL, what sc_free asks at SPAWN_CHILD: a free    *)
(*    list head named by nothing obj_w still reads (SpawnOw.fresh).  A     *)
(*    full pool asks nothing (SpawnRow.took_ghost), but the running object *)
(*    must not be in ring 12.  Freshness is not carried and sc_free covers *)
(*    opcode 28 only: BLOCKED on that (docs/spawn-pool-plan.md, S1 / U1).  *)
(*    Their stored values are done for 23                                  *)
(*    (tab_vals), not for the other 14 (obj_set_hitbox copies words from a *)
(*    table not known SafeB; the exclamation box calls through a table).   *)
(*  B 6 spawn nothing, values done; what is left is the footprint:         *)
(*    bhv_init_room and bhv_pole_init (special scripts; both SFR'-clean    *)
(*    since 2026-12-25), bhv_1up_hidden_in_pole_trigger_loop (stores into  *)
(*    another slot), bhv_idle_water_wave_loop (3; stores into Mario's).    *)
(*  C 5 spawn nothing, values open: bhv_red_coin_init, bhv_normal_cap_init,*)
(*    bhv_1up_loop, bhv_cannon_base_loop, load_object_collision_model.     *)
(* ---------------------------------------------------------------------- *)
Definition val_in (vt : list NvTab.vent) (f : ident) : bool :=
  existsb (fun en => let '(f', _, p) := en in Pos.eqb f' f && p) vt.
Lemma open_classes :
  (let vt := NvTab.vt_of NvTab.vt0 nat_tab in
   let c := map (fun x => (NativeSweep.reach "allocate_object"%string (snd x), val_in vt (snd x))) NativeSweep.open_sites in
   let n := fun a b => List.length (filter (fun p => Bool.eqb (fst p) a && Bool.eqb (snd p) b) c) in
   (n true true, n true false, n false true, n false false)) = (23, 14, 6, 5)%nat.
Proof. vm_compute. reflexivity. Qed.

(* ======================================================================= *)
(* OtherTab.v -- the natives of the other objects, walked by ONE table.      *)
(*   otab        LinkWalk.ltab and 62 more bodies: 46 natives of the calm    *)
(*               scripts (ObjLists.calm) with all they call.  The argument   *)
(*               kinds were found by search, the weakest that pass           *)
(*   other_hold  each of them, run by a slot that is no lid, buddy or box,   *)
(*               keeps clause H (OtherKeep.Hk, SDk, holdp), what the next    *)
(*               spawn asks (SpW), and the slot's own script cells           *)
(*   nstab       the bodies that do not spawn, by the own-slot walk          *)
(* NEEDED IN LinkWalk: bset grew by the 11 scripts these bodies spawn, and   *)
(* `behavior' (524..528) joined XL (stored to by SetBhv's leaf only).        *)
(* NOT WALKABLE as the check is (failed probe; reasons BY READING the C):    *)
(*   (a store of Mario's oActiveParticleFlags or prevObj: walked by the      *)
(*     second layer, xtab)                                                   *)
(*   a call through a table: the cannon (FlgNat.cannon_nr)                   *)
(*   spawn_water_droplet: the water splash (SplashNat);  try_to_spawn_object and the     *)
(*     random translate / scale: the sparkle spawn (reason not localized)    *)
(* WHAT native_res_on ASKS THAT THIS WALK DOES NOT GIVE.  other_hold is the  *)
(* footprint half.  The spine row (BhvStep.native_res_on at ObjInv.INVk)     *)
(* asks a new GHOST: a memory g1 with Pobjc g1, m1 = g1 off the script       *)
(* cells, nvB.  For that a walk must also carry, store by store:             *)
(*   (a) values: every pointer stored is SafeB (SpawnNv.NI);                 *)
(*   (b) at each spawn, SpawnRow.took_ghost, whose premises are met: the     *)
(*       child's class (child_ok), its cells (SpawnOw.spawned), one slot     *)
(*       taken;                                                              *)
(*   (c) at each store to the running slot or a child, Pobjc is kept: true   *)
(*       off ObjFrame.XBn for a generic script (gsfr_keep does it for the    *)
(*       running slot only; a child needs the same with ITS slot as oc).     *)
(* So no site of the spine is closed by this file.                           *)
(* ======================================================================= *)
From Coq Require Import ZArith List Bool String.
From compcert Require Import AST Ctypesdefs.
From SM64.Proofs.WMotRRequiresA Require Import ObjSelf ObjFrame LinkWalk.
From SM64.Proofs.WMotRRequiresA Require Import SpawnWalk SpawnHold.
Import ListNotations.
Local Open Scope Z_scope.

Definition onames : list (string * nat * list ak) := [
  ("bhv_tree_snow_or_leaf_loop", 9, []); ("bhv_punch_tiny_triangle_init", 9, []); ("bhv_1up_hidden_in_pole_spawner_loop", 43, []); 
  ("bhv_pound_tiny_star_particle_init", 9, []); ("bhv_punch_tiny_triangle_loop", 9, []); ("bhv_pole_init", 9, []); 
  ("bhv_pound_tiny_star_particle_loop", 9, []); ("bhv_red_coin_star_marker_init", 49, []); ("bhv_rotating_exclamation_box_loop", 9, []); 
  ("cur_obj_rotate_face_angle_using_vel", 21, []); ("bhv_black_smoke_mario_loop", 9, []); ("bhv_bubble_splash_init", 9, []); 
  ("bhv_bobomb_buddy_init", 43, []); ("bhv_tiny_star_particles_init", 9, []); ("bhv_1up_init", 43, []); ("bhv_1up_common_init", 43, []); ("obj_check_if_collided_with_object", 21, [any; any]); ("set_object_visibility", 43, [fr1; any]); 
  ("is_point_within_radius_of_mario", 43, [any; any; any; any]); ("bhv_star_key_collection_puff_spawner_loop", 43, []); ("bhv_particle_init", 9, []); 
  ("bhv_water_waves_init", 9, []); ("bhv_particle_loop", 9, []); ("scale_bubble_sin", 9, []); ("bhv_sound_spawner_init", 9, []); ("bhv_celebration_star_sparkle_loop", 43, []); 
  ("bhv_cannon_barrel_loop", 9, []); ("cur_obj_disable_rendering", 21, []); ("cur_obj_enable_rendering", 21, []); ("bhv_coin_sparkles_loop", 9, []); 
  ("bhv_white_puff_1_loop", 9, []); ("bhv_white_puff_2_loop", 9, []); ("bhv_wave_trail_shrink", 9, []); ("bhv_water_droplet_loop", 9, []); 
  ("try_to_spawn_object", 21, [any; any; any; any; AB]); ("cur_obj_has_model", 21, [any]); ("bhv_water_droplet_splash_init", 9, []); 
  ("obj_translate_xyz_random", 21, [fr1; any]); ("bhv_water_mist_loop", 9, []); ("bhv_wall_tiny_star_particle_loop", 9, []); 
  ("cur_obj_set_pos_relative", 21, [any; any; any; any]); ("bhv_wind_loop", 9, []); ("cur_obj_move_using_fvel_and_gravity", 21, []); 
  ("cur_obj_move_using_vel_and_gravity", 21, []); ("cur_obj_compute_vel_xz", 21, []); ("obj_set_billboard", 21, [fr1]); 
  ("obj_translate_xz_random", 21, [fr1; any]); ("bhv_wing_cap_init", 43, []); ("spawn_orange_number", 43, [any; any; any; any]); ("bhv_golden_coin_sparkles_loop", 9, []); 
  ("bhv_orange_number_init", 43, []); ("bhv_orange_number_loop", 43, []); ("bhv_object_bubble_init", 43, []); ("bhv_object_bubble_loop", 43, []); 
  ("bhv_object_water_wave_init", 43, []); ("bhv_object_water_wave_loop", 43, []); ("cur_obj_update_floor_height", 21, []); ("bhv_init_room", 21, []); 
  ("is_item_in_array", 21, [any; any]); ("bhv_yellow_coin_loop", 9, []); ("bhv_coin_sparkles_init", 9, []); ("segmented_to_virtual", 14, [any]); 
  ("spawn_mist_from_global", 9, []); ("obj_scale_random", 21, [fr1; any; any]); ("find_water_level", 12, [any; any]); ("find_floor", 12, [any; any; any; AK KNp]); ("find_floor_from_list", 12, [any; any; any; any; AK KNp]);
  ("apply_drag_to_value", 21, [AK KCel; any]); ("cur_obj_apply_drag_xz", 21, [any]); ("bhv_white_puff_exploding_loop", 9, []); ("obj_set_hitbox", 21, [fr1; any]); ("absf", 21, [any]); ("bit_shift_left", 21, [any]);
  (* what object_step, the wing cap and the 1-ups that move call, but for the bodies that orient an object *)
  ("obj_find_wall", 43, [any; any; any; any; any]); ("find_wall_collisions", 12, [AK KNp]); ("find_wall_collisions_from_list", 12, [any; AK KNp]);
  ("turn_obj_away_from_surface", 43, [any; any; any; any; any; AK KNp; AK KNp]); ("turn_obj_away_from_steep_floor", 43, [any; any; any; any]);
  ("calc_obj_friction", 43, [AK KNp; any]); ("obj_update_pos_vel_xz", 43, []); ("obj_splash", 43, [any; any]); ("atan2s", 13, [any; any]); ("atan2_lookup", 13, [any; any]);
  ("obj_flicker_and_disappear", 43, [fr1; any]); ("one_up_loop_in_air", 43, []); ("cap_check_quicksand", 43, []); ("cap_scale_vertically", 43, []);
  ("cap_sink_quicksand", 43, []); ("cap_despawn", 43, []); ("cap_set_hitbox", 43, []);
  ("obj_turn_toward_object", 21, [any; any; AI (Integers.Int.repr 16); any]); ("approach_s16_symmetric", 21, [any; any; any]);
  (* the cannon base: the entries of sOpenedCannonActions (CanNat) *)
  ("opened_cannon_act_0", 9, []); ("opened_cannon_act_1", 9, []); ("opened_cannon_act_2", 9, []); ("opened_cannon_act_3", 9, []); ("opened_cannon_act_4", 9, []); ("opened_cannon_act_5", 9, []); ("opened_cannon_act_6", 9, [])]%string%nat.
Definition otab : list (ident * nat * list ak) := Eval vm_compute in
  map (fun c : string * nat * list ak => let '(s, i, ks) := c in (ident_of_string s, i, ks)) onames ++ ltab.
Lemma otab_ok : forallb (w_ent_ok [] (tof otab)) otab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma otab_lok : forallb (l_ent_ok (tof otab)) otab = true.
Proof. vm_compute. reflexivity. Qed.
(* THE SECOND LAYER (SpawnWalk.c_fun): natives that clear raw word 22 through his parentObj or gMarioObject
   (and the flame, which also writes Mario's prevObj); they call the first layer, clear_particle_flags and bodies further on in this list *)
Definition xnames : list (string * nat * list ak) := map (fun s => (s, [])) [
  (* object_step (OrientLeaf: obj_orient_graph) and its callers *)
  ("bhv_1up_hidden_in_pole_loop", 43); ("pole_1up_move_towards_mario", 43); ("bhv_1up_walking_loop", 43); ("bhv_wing_vanish_cap_loop", 43);
  ("wing_vanish_cap_act_0", 43); ("object_step", 43)]%string%nat
  ++ [("calc_new_obj_vel_and_pos_y", 43, [any; any; any; any]); ("calc_new_obj_vel_and_pos_y_underwater", 43, [any; any; any; any; any])]%string%nat
  ++ map (fun s => (s, [])) [("bhv_pound_white_puffs_init", 9); ("bhv_ground_snow_init", 9); ("bhv_ground_sand_init", 9); ("bhv_water_mist_spawn_loop", 9);
  ("bhv_flame_mario_loop", 9); ("bhv_snow_leaf_particle_spawn_init", 9); ("bhv_idle_water_wave_loop", 9);
  (* the 1-up: gMarioState->numLives (LinkWalk.xcs) *)
  ("bhv_1up_loop", 43); ("bhv_1up_interact", 43);
  (* these name themselves a yellow coin (SetBhv); the second also marks itself collected in his parent's raw word 27 *)
  ("bhv_yellow_coin_init", 9); ("bhv_coin_formation_spawn_loop", 9);
  (* the trigger counts itself in the hidden 1-up the search finds (its raw word 27) *)
  ("bhv_1up_hidden_in_pole_trigger_loop", 43);
  (* the red coin: his parentObj is the coin star the search finds, or NULL; the loop counts in its raw word 27 *)
  ("bhv_red_coin_init", 43); ("bhv_red_coin_loop", 43); ("coin_collected", 43)]%string%nat.
Definition xtab : list (ident * nat * list ak) := Eval vm_compute in map (fun c : string * nat * list ak => let '(s, i, ks) := c in (ident_of_string s, i, ks)) xnames.
Lemma xtab_ok : lay_ok (PK := false) otab xtab = true.
Proof. vm_compute. reflexivity. Qed.
(* without the flame, the one that writes a prevObj: byte 108 of a tracked slot stays too (SpawnWalk.PKeep) *)
Definition xtab_p : list (ident * nat * list ak) := Eval vm_compute in filter (fun c : ident * nat * list ak => negb (Pos.eqb (fst (fst c)) (ident_of_string "bhv_flame_mario_loop"))) xtab.
Lemma xtab_p_ok : lay_ok (PK := true) otab xtab_p = true.
Proof. vm_compute. reflexivity. Qed.
Lemma xtab_p_all : forall c, In c xtab -> In c xtab_p \/ fst (fst c) = ident_of_string "bhv_flame_mario_loop"%string.
Proof.
  intros c I. destruct (Pos.eqb (fst (fst c)) (ident_of_string "bhv_flame_mario_loop")) eqn:E; [ right; apply Pos.eqb_eq; exact E | left ].
  change xtab_p with (filter (fun c : ident * nat * list ak => negb (Pos.eqb (fst (fst c)) (ident_of_string "bhv_flame_mario_loop"))) xtab). apply filter_In. split; [ exact I | ]. rewrite E. reflexivity.
Qed.
Definition x_in (f : ident) : bool := existsb (fun c : ident * nat * list ak => Pos.eqb (fst (fst c)) f && match snd c with [] => true | _ => false end) xtab.
Lemma x_in_ok : forall f, x_in f = true -> exists i, In (f, i, []) xtab.
Proof.
  intros f H. apply existsb_exists in H as (((g & i) & ks) & I & E). cbn [fst snd] in E. apply andb_prop in E as (E1 & E2). apply Pos.eqb_eq in E1. subst g.
  exists i. destruct ks; [ exact I | discriminate E2 ].
Qed.
(* THE SAME BODIES THAT DO NOT SPAWN, by the own-slot walk (ObjSelf): it needs no list, so it serves list 12 too.
   nstab: what is left of otab's bodies when a body that calls an unlisted one is dropped, until nothing changes *)
Definition nstab : list s_cand := Eval vm_compute in
  s_rounds XA4 XL 40 (flat_map (fun c : ident * nat * list ak => let '(fid, i, _) := c in match s_body fid i with Some (_, f) => [(fid, i, any_kinds f)] | None => [] end) otab).
Lemma nstab_ok : forallb (s_ent_ok XA4 XL (s_tab_of nstab)) nstab = true.
Proof. vm_compute. reflexivity. Qed.
Definition nst_in (f : ident) : bool := existsb (fun c : s_cand => Pos.eqb (fst (fst c)) f && match snd c with [] => true | _ => false end) nstab.
Lemma nst_in_ok : forall f, nst_in f = true -> exists i, In (f, i, []) nstab.
Proof.
  intros f H. apply existsb_exists in H as (((g & i) & ks) & I & E). cbn [fst snd] in E. apply andb_prop in E as (E1 & E2). apply Pos.eqb_eq in E1. subst g.
  exists i. destruct ks; [ exact I | discriminate E2 ].
Qed.
Definition other_hold := fun lp H12 Hsq pool gB la fl bpg gol PB no so Hp HgB Hl Hf Hb Hgl Gl k0 Hk0 rs m Vr bnp bsp bna bsa bdp lo Snp Ssp Sna Ssa Sdp LY gmo Hmo =>
  tab_hold lp H12 Hsq pool gB la fl bpg gol PB no so Hp HgB Hl Hf Hb Hgl Gl k0 Hk0 rs m Vr bnp bsp bna bsa bdp lo Snp Ssp Sna Ssa Sdp LY gmo Hmo eq_refl otab otab_ok.

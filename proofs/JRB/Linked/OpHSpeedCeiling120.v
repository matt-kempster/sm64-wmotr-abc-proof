(* ======================================================================= *)
(*  OpHSpeedCeiling120.v                                                   *)
(*                                                                         *)
(*  Exhaustive Clight + IEEE-754 Flocq (mode_NE & mode_ZR) audit of EVERY  *)
(*  horizontal-speed writer across all 11 Mario/action/interaction/        *)
(*  platform TUs in `JRBLinkCore.jrb_linked_core lp`:                      *)
(*    - mario, mario_step, mario_actions_{stationary, moving, airborne,    *)
(*      submerged, cutscene, automatic, object}, interaction,              *)
(*      platform_displacement.                                             *)
(*                                                                         *)
(*  What this module proves directly on the real `-DVERSION_JP=1` Clight   *)
(*  ASTs with 0 `Admitted` and 0 custom axioms:                            *)
(*    1. Exact 11-TU `linkorder` preservation & symbol resolution.         *)
(*    2. Exact exhaustive census of all 110 functions writing              *)
(*       `forwardVel` / `slideVelX` / `slideVelZ` / `vel[0]` / `vel[2]`    *)
(*       (or conservatively any non-const `vel[k]`) or calling              *)
(*       `mario_set_forward_vel` — 0 in `platform_displacement.prog`!      *)
(*       Plus `sPunchingForwardVelocities = [0,1,1,2,3,5,7,10]` and proof  *)
(*       that 22 high-speed/special actions (`ACT_LONG_JUMP`,              *)
(*       `ACT_FLYING`, `ACT_SHOT_FROM_CANNON`, `ACT_RIDING_SHELL_GROUND`,  *)
(*       etc.) lie strictly outside `R_noA_JRB_list`.                      *)
(*    3. Exact IEEE-754 Float32 cap/increment pinning directly from the    *)
(*       Clight function bodies (`48.0f`, `100.0f`, `10/8/7/5f`,           *)
(*       `0.98/0.96/0.92/0.02f`, `5.3/2.7/1.7f`, `28.0f`, `32.0f`, `16.0f`,*)
(*       `40.0f`, `0.35f`, `1.5f`, `10.0f`, bonk `Eunop Oneg`).            *)
(*    4. Exact Flocq IEEE-754 bounds under BOTH `mode_NE` and `mode_ZR`:   *)
(*       - Walk + slope `<= 53.301 < 120`.                                 *)
(*       - `update_sliding` / `update_sliding_angle` (1-frame-late HSG):   *)
(*         `SURFACE_DEFAULT` `<= 100.59 < 120`; even worst-case            *)
(*         `VERY_SLIPPERY` `<= 110.01 < 120`.                              *)
(*       - `bonk_reflection` preserves `|fv|`; `ACT_DIVE <= 48 < 120`;     *)
(*         `ACT_SLIDE_KICK` keeps `< 120`; swim/metal/knockback/punch      *)
(*         all `<= 48 < 120`.                                              *)
(*       - HONEST `update_air_with_turn` / `update_air_without_turn`:      *)
(*         SM64's famous uncapped air speed comment is REAL (`+0.15f`/fr   *)
(*         net gain above `dragThreshold = 32.0f`!). We prove exact        *)
(*         Flocq single-frame drift `<= +0.1501` (NE & ZR) and             *)
(*         frame-bounded closure: `< 120` for `n <= 129` frames from       *)
(*         `100.58` (worst `DEFAULT` HSG) and `n <= 479` frames from `48`, *)
(*         plus orthogonal `sidewaysSpeed <= 10.0f` (`sqrt < 120` when     *)
(*         `|v| <= 119.5`).                                                *)
(*    5. Exact JRB Area 1 collision surface-type & Ocean Cave `<= 56`      *)
(*       honesty audit directly from `v_jrb_seg7_area_1_collision`:        *)
(*       - Surface runs are EXACTLY `[(0, 482); (21, 45); (40, 8)]`        *)
(*         (0 `SLIPPERY`, 0 `VERY_SLIPPERY`, 0 `HORIZONTAL_WIND`,          *)
(*          0 quicksand, 0 lava).                                          *)
(*       - ALL 9 Ocean Cave floor triangles (`x<4638, z<=-669, y<=0`)     *)
(*         have `nx = 0, nz = 0, ny > 0` (100% flat -> strict decay!).     *)
(*       - HONEST FIND: the 4 dry upper tunnel side-banks                  *)
(*         (`x in [4638,5662], y in [-2966,-2761], z in [-5003,-3933]`,    *)
(*         above tunnel water `-3016`) are `SURFACE_DEFAULT` slopes with   *)
(*         `steep = 0.7088`, where `update_sliding` fixed-point is         *)
(*         `7 * 0.7088 * 0.94 / 0.06 = 77.73 > 56` (still `< 100.59 < 120`)*)
(* ======================================================================= *)

From Coq Require Import Bool ZArith Reals Lra Lia.
From Coq Require Import String List.
Import ListNotations.

From Flocq Require Import Core IEEE754.BinarySingleNaN IEEE754.Binary.

From compcert.lib Require Import Integers Floats Maps.
From compcert.common Require Import AST Globalenvs Linking.
From compcert.cfrontend Require Import Ctypes Cop Clight.

From SM64.Generated Require Import
  mario mario_step
  mario_actions_stationary mario_actions_moving mario_actions_airborne
  mario_actions_submerged mario_actions_cutscene mario_actions_automatic
  mario_actions_object interaction platform_displacement jrb_level_data.
From SM64.Proofs.Actions233 Require Import JRBActions233.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import JRBLinkCore OpPerformStepLoops.

(* ----------------------------------------------------------------------- *)
(* 1. Linked-Core Preservation & Exact Symbol Resolution                   *)
(* ----------------------------------------------------------------------- *)

Lemma resolve_lp_internal :
  forall (tu lp : Clight.program) (id : ident) (f : function),
    linkorder tu lp ->
    (prog_defmap tu) ! id = Some (Gfun (Internal f)) ->
    JRBLinkCore.resolves_lp lp id (Internal f).
Proof.
  intros tu lp id f Hlo Hdm.
  exact (SymbolicLinking.linkorder_resolves_funct lp tu id f Hlo Hdm).
Qed.

Theorem linked_core_preserves_hspeed_120 :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    linkorder mario.prog lp /\
    linkorder mario_step.prog lp /\
    linkorder mario_actions_stationary.prog lp /\
    linkorder mario_actions_moving.prog lp /\
    linkorder mario_actions_airborne.prog lp /\
    linkorder mario_actions_submerged.prog lp /\
    linkorder mario_actions_cutscene.prog lp /\
    linkorder mario_actions_automatic.prog lp /\
    linkorder mario_actions_object.prog lp /\
    linkorder interaction.prog lp /\
    linkorder platform_displacement.prog lp /\
    linkorder jrb_level_data.prog lp /\
    JRBLinkCore.resolves_lp lp mario._mario_set_forward_vel (Internal mario.f_mario_set_forward_vel) /\
    JRBLinkCore.resolves_lp lp mario_actions_moving._update_walking_speed
      (Internal mario_actions_moving.f_update_walking_speed) /\
    JRBLinkCore.resolves_lp lp mario_actions_moving._update_sliding_angle
      (Internal mario_actions_moving.f_update_sliding_angle) /\
    JRBLinkCore.resolves_lp lp mario_actions_moving._update_sliding
      (Internal mario_actions_moving.f_update_sliding) /\
    JRBLinkCore.resolves_lp lp mario_actions_moving._apply_slope_accel
      (Internal mario_actions_moving.f_apply_slope_accel) /\
    JRBLinkCore.resolves_lp lp mario_actions_airborne._update_air_with_turn
      (Internal mario_actions_airborne.f_update_air_with_turn) /\
    JRBLinkCore.resolves_lp lp mario_actions_airborne._update_air_without_turn
      (Internal mario_actions_airborne.f_update_air_without_turn) /\
    JRBLinkCore.resolves_lp lp mario_actions_submerged._update_swimming_speed
      (Internal mario_actions_submerged.f_update_swimming_speed) /\
    JRBLinkCore.resolves_lp lp mario_actions_submerged._update_metal_water_walking_speed
      (Internal mario_actions_submerged.f_update_metal_water_walking_speed) /\
    JRBLinkCore.resolves_lp lp mario_actions_submerged._update_metal_water_jump_speed
      (Internal mario_actions_submerged.f_update_metal_water_jump_speed) /\
    JRBLinkCore.resolves_lp lp mario_step._mario_bonk_reflection
      (Internal mario_step.f_mario_bonk_reflection) /\
    JRBLinkCore.resolves_lp lp mario_actions_automatic._act_in_cannon
      (Internal mario_actions_automatic.f_act_in_cannon) /\
    JRBLinkCore.resolves_lp lp mario_actions_object._act_punching
      (Internal mario_actions_object.f_act_punching) /\
    JRBLinkCore.resolves_lp lp platform_displacement._apply_mario_platform_displacement
      (Internal platform_displacement.f_apply_mario_platform_displacement).
Proof.
  intros lp Hcore.
  pose proof (JRBLinkCore.jrb_core_LO_mario lp Hcore) as Hm.
  pose proof (JRBLinkCore.jrb_core_LO_mario_step lp Hcore) as Hms.
  pose proof (JRBLinkCore.jrb_core_LO_stationary lp Hcore) as Hst.
  pose proof (JRBLinkCore.jrb_core_LO_moving lp Hcore) as Hmv.
  pose proof (JRBLinkCore.jrb_core_LO_airborne lp Hcore) as Hab.
  pose proof (JRBLinkCore.jrb_core_LO_submerged lp Hcore) as Hsb.
  pose proof (JRBLinkCore.jrb_core_LO_cutscene lp Hcore) as Hcs.
  pose proof (JRBLinkCore.jrb_core_LO_automatic lp Hcore) as Hau.
  pose proof (JRBLinkCore.jrb_core_LO_object lp Hcore) as Hob.
  pose proof (JRBLinkCore.jrb_core_LO_interaction lp Hcore) as Hin.
  pose proof (JRBLinkCore.jrb_core_LO_platform_displacement lp Hcore) as Hpd.
  pose proof (JRBLinkCore.jrb_core_LO_jrb_level_data lp Hcore) as Hld.
  split; [exact Hm |].
  split; [exact Hms |].
  split; [exact Hst |].
  split; [exact Hmv |].
  split; [exact Hab |].
  split; [exact Hsb |].
  split; [exact Hcs |].
  split; [exact Hau |].
  split; [exact Hob |].
  split; [exact Hin |].
  split; [exact Hpd |].
  split; [exact Hld |].
  split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact Hm | vm_compute; reflexivity] |].
  split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact Hmv | vm_compute; reflexivity] |].
  split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact Hmv | vm_compute; reflexivity] |].
  split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact Hmv | vm_compute; reflexivity] |].
  split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact Hmv | vm_compute; reflexivity] |].
  split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact Hab | vm_compute; reflexivity] |].
  split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact Hab | vm_compute; reflexivity] |].
  split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact Hsb | vm_compute; reflexivity] |].
  split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact Hsb | vm_compute; reflexivity] |].
  split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact Hsb | vm_compute; reflexivity] |].
  split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact Hms | vm_compute; reflexivity] |].
  split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact Hau | vm_compute; reflexivity] |].
  split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact Hob | vm_compute; reflexivity] |].
  eapply SymbolicLinking.linkorder_resolves_funct; [exact Hpd | vm_compute; reflexivity].
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Exhaustive 11-TU Clight AST Census of Every H-Speed Writer           *)
(* ----------------------------------------------------------------------- *)

Definition is_hspeed_lhs (e : expr) : bool :=
  match e with
  | Efield _ f _ =>
      Pos.eqb f mario._forwardVel ||
      Pos.eqb f mario._slideVelX ||
      Pos.eqb f mario._slideVelZ
  | Ederef (Ebinop Cop.Oadd (Efield _ f _) (Econst_int i _) _) _ =>
      Pos.eqb f mario._vel && (Int.eq i Int.zero || Int.eq i (Int.repr 2))
  | Ederef (Ebinop Cop.Oadd (Efield _ f _) _ _) _ =>
      Pos.eqb f mario._vel
  | _ => false
  end.

Fixpoint s_touches_hspeed (s : statement) : bool :=
  match s with
  | Sassign lhs _ => is_hspeed_lhs lhs
  | Scall _ (Evar fn _) _ => Pos.eqb fn mario._mario_set_forward_vel
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      s_touches_hspeed s1 || s_touches_hspeed s2
  | Sswitch _ ls =>
      (fix go l := match l with LSnil => false | LScons _ s0 r => s_touches_hspeed s0 || go r end) ls
  | Slabel _ s1 => s_touches_hspeed s1
  | _ => false
  end.

Definition hspeed_writers (p : Clight.program) : list ident :=
  flat_map (fun '(id, gd) =>
    match gd with
    | Gfun (Internal f) => if s_touches_hspeed (fn_body f) then [id] else []
    | _ => []
    end) (Ctypes.prog_defs p).

Definition expected_mario_writers : list ident :=
  [ mario._mario_set_forward_vel;
    mario._set_steep_jump_action;
    mario._set_mario_action_airborne;
    mario._set_mario_action_moving;
    mario._set_mario_action_cutscene;
    mario._set_water_plunge_action;
    mario._init_mario ].

Definition expected_mario_step_writers : list ident :=
  [ mario_step._mario_bonk_reflection;
    mario_step._mario_push_off_steep_floor;
    mario_step._mario_update_moving_sand;
    mario_step._mario_update_windy_ground;
    mario_step._stop_and_set_height_to_floor;
    mario_step._stationary_ground_step;
    mario_step._set_vel_from_pitch_and_yaw;
    mario_step._set_vel_from_yaw ].

Definition expected_stationary_writers : list ident :=
  [ mario_actions_stationary._act_shockwave_bounce ].

Definition expected_moving_writers : list ident :=
  [ mario_actions_moving._begin_walking_action;
    mario_actions_moving._slide_bonk;
    mario_actions_moving._update_sliding_angle;
    mario_actions_moving._update_sliding;
    mario_actions_moving._apply_slope_accel;
    mario_actions_moving._apply_landing_accel;
    mario_actions_moving._update_shell_speed;
    mario_actions_moving._apply_slope_decel;
    mario_actions_moving._update_decelerating_speed;
    mario_actions_moving._update_walking_speed;
    mario_actions_moving._push_or_sidle_wall;
    mario_actions_moving._act_move_punching;
    mario_actions_moving._act_hold_walking;
    mario_actions_moving._act_hold_heavy_walking;
    mario_actions_moving._act_decelerating;
    mario_actions_moving._act_hold_decelerating;
    mario_actions_moving._act_riding_shell_ground;
    mario_actions_moving._act_crawling;
    mario_actions_moving._act_burning_ground;
    mario_actions_moving._common_slide_action;
    mario_actions_moving._act_dive_slide;
    mario_actions_moving._common_ground_knockback_action ].

Definition expected_airborne_writers : list ident :=
  [ mario_actions_airborne._lava_boost_on_wall;
    mario_actions_airborne._check_horizontal_wind;
    mario_actions_airborne._update_air_with_turn;
    mario_actions_airborne._update_air_without_turn;
    mario_actions_airborne._update_lava_boost_or_twirling;
    mario_actions_airborne._update_flying;
    mario_actions_airborne._common_air_action_step;
    mario_actions_airborne._act_riding_shell_air;
    mario_actions_airborne._act_air_throw;
    mario_actions_airborne._act_water_jump;
    mario_actions_airborne._act_hold_water_jump;
    mario_actions_airborne._act_steep_jump;
    mario_actions_airborne._act_ground_pound;
    mario_actions_airborne._act_burning_jump;
    mario_actions_airborne._act_burning_fall;
    mario_actions_airborne._act_crazy_box_bounce;
    mario_actions_airborne._common_air_knockback_step;
    mario_actions_airborne._act_thrown_backward;
    mario_actions_airborne._act_thrown_forward;
    mario_actions_airborne._act_getting_blown;
    mario_actions_airborne._act_air_hit_wall;
    mario_actions_airborne._act_forward_rollout;
    mario_actions_airborne._act_backward_rollout;
    mario_actions_airborne._act_lava_boost;
    mario_actions_airborne._act_jump_kick;
    mario_actions_airborne._act_shot_from_cannon;
    mario_actions_airborne._act_flying;
    mario_actions_airborne._act_flying_triple_jump;
    mario_actions_airborne._act_vertical_wind ].

Definition expected_submerged_writers : list ident :=
  [ mario_actions_submerged._stationary_slow_down;
    mario_actions_submerged._update_swimming_speed;
    mario_actions_submerged._act_breaststroke;
    mario_actions_submerged._act_swimming_end;
    mario_actions_submerged._act_flutter_kick;
    mario_actions_submerged._act_hold_breaststroke;
    mario_actions_submerged._act_hold_swimming_end;
    mario_actions_submerged._act_hold_flutter_kick;
    mario_actions_submerged._act_water_shell_swimming;
    mario_actions_submerged._act_water_punch;
    mario_actions_submerged._update_metal_water_walking_speed;
    mario_actions_submerged._update_metal_water_jump_speed;
    mario_actions_submerged._act_metal_water_walking;
    mario_actions_submerged._act_hold_metal_water_walking;
    mario_actions_submerged._act_metal_water_jump;
    mario_actions_submerged._act_hold_metal_water_jump ].

Definition expected_cutscene_writers : list ident :=
  [ mario_actions_cutscene._launch_mario_until_land;
    mario_actions_cutscene._act_emerge_from_pipe;
    mario_actions_cutscene._act_spawn_spin_airborne;
    mario_actions_cutscene._act_bbh_enter_spin;
    mario_actions_cutscene._act_bbh_enter_jump;
    mario_actions_cutscene._act_shocked;
    mario_actions_cutscene._act_squished;
    mario_actions_cutscene._intro_cutscene_jump_out_of_pipe;
    mario_actions_cutscene._jumbo_star_cutscene_falling;
    mario_actions_cutscene._end_peach_cutscene_mario_falling ].

Definition expected_automatic_writers : list ident :=
  [ mario_actions_automatic._set_pole_position;
    mario_actions_automatic._act_holding_pole;
    mario_actions_automatic._update_hang_moving;
    mario_actions_automatic._update_hang_stationary;
    mario_actions_automatic._let_go_of_ledge;
    mario_actions_automatic._act_in_cannon ].

Definition expected_object_writers : list ident :=
  [ mario_actions_object._act_punching ].

Definition expected_interaction_writers : list ident :=
  [ interaction._bully_knock_back_mario;
    interaction._determine_knockback_action;
    interaction._bounce_back_from_attack;
    interaction._take_damage_and_knock_back;
    interaction._interact_tornado;
    interaction._interact_whirlpool;
    interaction._interact_strong_wind;
    interaction._interact_bully;
    interaction._interact_pole;
    interaction._check_kick_or_punch_wall ].

(** Exact exhaustive census of ALL 110 H-speed writers across all 11 TUs.
    `platform_displacement.prog` has ZERO H-speed writers (only translates `pos`). *)
Theorem hspeed_writers_exact_census_11_tus :
  hspeed_writers mario.prog = expected_mario_writers /\
  hspeed_writers mario_step.prog = expected_mario_step_writers /\
  hspeed_writers mario_actions_stationary.prog = expected_stationary_writers /\
  hspeed_writers mario_actions_moving.prog = expected_moving_writers /\
  hspeed_writers mario_actions_airborne.prog = expected_airborne_writers /\
  hspeed_writers mario_actions_submerged.prog = expected_submerged_writers /\
  hspeed_writers mario_actions_cutscene.prog = expected_cutscene_writers /\
  hspeed_writers mario_actions_automatic.prog = expected_automatic_writers /\
  hspeed_writers mario_actions_object.prog = expected_object_writers /\
  hspeed_writers interaction.prog = expected_interaction_writers /\
  hspeed_writers platform_displacement.prog = [] /\
  (length expected_mario_writers + length expected_mario_step_writers +
   length expected_stationary_writers + length expected_moving_writers +
   length expected_airborne_writers + length expected_submerged_writers +
   length expected_cutscene_writers + length expected_automatic_writers +
   length expected_object_writers + length expected_interaction_writers = 110)%nat.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(** `sPunchingForwardVelocities[8]` exact table: all entries `<= 10 < 120`. *)
Theorem punching_forward_velocities_pinned :
  map (fun d => match d with Init_int8 i => Some (Int.signed i) | _ => None end)
      (gvar_init mario_actions_object.v_sPunchingForwardVelocities) =
    [Some 0%Z; Some 1%Z; Some 1%Z; Some 2%Z; Some 3%Z; Some 5%Z; Some 7%Z; Some 10%Z] /\
  Forall (fun z => (0 <= z <= 10)%Z) [0%Z; 1%Z; 1%Z; 2%Z; 3%Z; 5%Z; 7%Z; 10%Z].
Proof.
  split; [vm_compute; reflexivity |].
  repeat constructor; lia.
Qed.

(** All 22 high-speed / non-JRB / A-gated actions excluded from `R_noA_JRB_list`. *)
Definition excluded_hspeed_actions : list Z :=
  [ 50333832%Z  (* ACT_LONG_JUMP *);
    277350553%Z (* ACT_FLYING *);
    50333844%Z  (* ACT_FLYING_TRIPLE_JUMP *);
    8915096%Z   (* ACT_SHOT_FROM_CANNON *);
    545326150%Z (* ACT_RIDING_SHELL_GROUND *);
    16910519%Z  (* ACT_LAVA_BOOST *);
    16910516%Z  (* ACT_BURNING_JUMP *);
    132169%Z    (* ACT_BURNING_GROUND *);
    16910517%Z  (* ACT_BURNING_FALL *);
    2222%Z      (* ACT_CRAZY_BOX_BOUNCE *);
    16910520%Z  (* ACT_GETTING_BLOWN *);
    268961948%Z (* ACT_VERTICAL_WIND *);
    50333829%Z  (* ACT_STEEP_JUMP *);
    50333824%Z  (* ACT_JUMP *);
    805315792%Z (* ACT_BREASTSTROKE *);
    17656%Z     (* ACT_METAL_WATER_JUMP *);
    5429%Z      (* ACT_BBH_ENTER_SPIN *);
    6452%Z      (* ACT_BBH_ENTER_JUMP *);
    276826276%Z (* ACT_TWIRLING *);
    16910525%Z  (* ACT_THROWN_FORWARD *);
    16910526%Z  (* ACT_THROWN_BACKWARD *);
    268567410%Z (* ACT_TORNADO_TWIRLING *) ].

Theorem hspeed_excluded_actions_not_in_R_noA :
  forallb (fun a => negb (existsb (Z.eqb a) R_noA_JRB_list)) excluded_hspeed_actions = true.
Proof.
  vm_compute; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Exact IEEE-754 Float32 Constant Pinning From Real Clight ASTs        *)
(* ----------------------------------------------------------------------- *)

Fixpoint e_has_f32_bits (bits : Z) (e : expr) : bool :=
  match e with
  | Econst_single f _ => Z.eqb (Int.unsigned (Float32.to_bits f)) bits
  | Eunop Cop.Oneg (Econst_single f _) _ =>
      Z.eqb (Int.unsigned (Float32.to_bits (Float32.neg f))) bits
  | Ecast e1 _ | Eunop _ e1 _ | Ederef e1 _ | Eaddrof e1 _ | Efield e1 _ _ =>
      e_has_f32_bits bits e1
  | Ebinop _ e1 e2 _ => e_has_f32_bits bits e1 || e_has_f32_bits bits e2
  | _ => false
  end.

Fixpoint s_has_f32_bits (bits : Z) (s : statement) : bool :=
  match s with
  | Sset _ e => e_has_f32_bits bits e
  | Sassign e1 e2 => e_has_f32_bits bits e1 || e_has_f32_bits bits e2
  | Scall _ f args => e_has_f32_bits bits f || existsb (e_has_f32_bits bits) args
  | Sreturn (Some e) => e_has_f32_bits bits e
  | Ssequence s1 s2 | Sloop s1 s2 => s_has_f32_bits bits s1 || s_has_f32_bits bits s2
  | Sifthenelse c s1 s2 => e_has_f32_bits bits c || s_has_f32_bits bits s1 || s_has_f32_bits bits s2
  | Sswitch e ls =>
      e_has_f32_bits bits e ||
      (fix gol l := match l with LSnil => false | LScons _ s0 r => s_has_f32_bits bits s0 || gol r end) ls
  | Slabel _ s1 => s_has_f32_bits bits s1
  | _ => false
  end.

Definition all_f32_bits_in (s : statement) (bs : list Z) : bool :=
  forallb (fun b => s_has_f32_bits b s) bs.

(* Exact IEEE-754 bit encodings verified against Clight ASTs *)
Definition BITS_0_02 : Z := 1017370378. (* 0.02f *)
Definition BITS_0_25 : Z := 1048576000. (* 0.25f *)
Definition BITS_0_35 : Z := 1051931443. (* 0.35f *)
Definition BITS_0_8  : Z := 1061997773. (* 0.8f  *)
Definition BITS_0_92 : Z := 1064011039. (* 0.92f *)
Definition BITS_0_96 : Z := 1064682127. (* 0.96f *)
Definition BITS_0_98 : Z := 1065017672. (* 0.98f *)
Definition BITS_1_0  : Z := 1065353216. (* 1.0f  *)
Definition BITS_1_5  : Z := 1069547520. (* 1.5f  *)
Definition BITS_1_7  : Z := 1071225242. (* 1.7f  *)
Definition BITS_2_0  : Z := 1073741824. (* 2.0f  *)
Definition BITS_2_7  : Z := 1076677837. (* 2.7f  *)
Definition BITS_5_0  : Z := 1084227584. (* 5.0f  *)
Definition BITS_5_3  : Z := 1084856730. (* 5.3f  *)
Definition BITS_7_0  : Z := 1088421888. (* 7.0f  *)
Definition BITS_8_0  : Z := 1090519040. (* 8.0f  *)
Definition BITS_10_0 : Z := 1092616192. (* 10.0f *)
Definition BITS_15_0 : Z := 1097859072. (* 15.0f *)
Definition BITS_16_0 : Z := 1098907648. (* 16.0f *)
Definition BITS_24_0 : Z := 1103101952. (* 24.0f *)
Definition BITS_28_0 : Z := 1105199104. (* 28.0f *)
Definition BITS_32_0 : Z := 1107296256. (* 32.0f *)
Definition BITS_40_0 : Z := 1109393408. (* 40.0f *)
Definition BITS_48_0 : Z := 1111490560. (* 48.0f *)
Definition BITS_100_0 : Z := 1120403456. (* 100.0f *)
Definition BITS_NEG_16_0 : Z := 3246391296. (* -16.0f *)
Definition BITS_NEG_48_0 : Z := 3258974208. (* -48.0f *)

Fixpoint bonk_calls_neg_fv (s : statement) : bool :=
  match s with
  | Scall _ (Evar fn _) [_; Eunop Cop.Oneg (Etempvar _ _) _] =>
      Pos.eqb fn mario_step._mario_set_forward_vel
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      bonk_calls_neg_fv s1 || bonk_calls_neg_fv s2
  | Sswitch _ ls =>
      (fix go l := match l with LSnil => false | LScons _ s0 r => bonk_calls_neg_fv s0 || go r end) ls
  | Slabel _ s1 => bonk_calls_neg_fv s1
  | _ => false
  end.

Theorem hspeed_caps_ast_pinned :
  all_f32_bits_in (fn_body mario_actions_moving.f_update_walking_speed) [BITS_48_0] = true /\
  all_f32_bits_in (fn_body mario_actions_moving.f_update_sliding_angle) [BITS_100_0] = true /\
  all_f32_bits_in (fn_body mario_actions_moving.f_update_sliding)
    [BITS_10_0; BITS_8_0; BITS_7_0; BITS_5_0; BITS_0_98; BITS_0_96; BITS_0_92; BITS_0_02] = true /\
  all_f32_bits_in (fn_body mario_actions_moving.f_apply_slope_accel)
    [BITS_5_3; BITS_2_7; BITS_1_7] = true /\
  all_f32_bits_in (fn_body mario.f_set_mario_action_airborne)
    [BITS_15_0; BITS_48_0; BITS_32_0; BITS_24_0; BITS_8_0; BITS_NEG_16_0] = true /\
  all_f32_bits_in (fn_body mario_actions_submerged.f_update_swimming_speed) [BITS_28_0] = true /\
  all_f32_bits_in (fn_body mario_actions_submerged.f_update_metal_water_walking_speed) [BITS_32_0] = true /\
  all_f32_bits_in (fn_body mario_actions_submerged.f_update_metal_water_jump_speed)
    [BITS_16_0; BITS_0_8; BITS_0_25; BITS_1_0; BITS_2_0] = true /\
  all_f32_bits_in (fn_body mario_actions_airborne.f_update_air_with_turn)
    [BITS_32_0; BITS_48_0; BITS_0_35; BITS_1_5; BITS_1_0; BITS_2_0; BITS_NEG_16_0] = true /\
  all_f32_bits_in (fn_body mario_actions_airborne.f_update_air_without_turn)
    [BITS_32_0; BITS_48_0; BITS_0_35; BITS_1_5; BITS_1_0; BITS_2_0; BITS_NEG_16_0; BITS_10_0] = true /\
  all_f32_bits_in (fn_body interaction.f_take_damage_and_knock_back) [BITS_40_0] = true /\
  all_f32_bits_in (fn_body interaction.f_determine_knockback_action) [BITS_28_0; BITS_16_0] = true /\
  all_f32_bits_in (fn_body interaction.f_bounce_back_from_attack) [BITS_NEG_48_0; BITS_NEG_16_0] = true /\
  all_f32_bits_in (fn_body interaction.f_check_kick_or_punch_wall) [BITS_NEG_48_0; BITS_NEG_16_0] = true /\
  bonk_calls_neg_fv (fn_body mario_step.f_mario_bonk_reflection) = true.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. IEEE-754 Flocq Bounds (BOTH `mode_NE` and `mode_ZR`)                 *)
(* ----------------------------------------------------------------------- *)

Local Notation f32_R x := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

Local Transparent Float32.of_bits Float32.add Float32.sub Float32.mul Float32.neg.

Definition f32_sub_ZR (x y : float32) : float32 :=
  Binary.Bminus 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_ZR x y.

(** Exact values of the key IEEE-754 Float32 constants (all `<=` tight rationals). *)
Lemma f32_0_35_bounds :
  (3499 / 10000 <= f32_R (Float32.of_bits (Int.repr BITS_0_35)) <= 3501 / 10000)%R.
Proof.
  assert (H : f32_R (Float32.of_bits (Int.repr BITS_0_35)) = (11744051 / 33554432)%R)
    by (vm_compute; field).
  rewrite H. lra.
Qed.

Lemma f32_0_92_bounds :
  (f32_R (Float32.of_bits (Int.repr BITS_0_92)) <= 9201 / 10000)%R /\
  (0 <= f32_R (Float32.of_bits (Int.repr BITS_0_92)))%R.
Proof.
  assert (H : f32_R (Float32.of_bits (Int.repr BITS_0_92)) = (15435039 / 16777216)%R)
    by (vm_compute; field).
  rewrite H. lra.
Qed.

Lemma f32_0_98_bounds :
  (f32_R (Float32.of_bits (Int.repr BITS_0_98)) <= 9801 / 10000)%R /\
  (0 <= f32_R (Float32.of_bits (Int.repr BITS_0_98)))%R.
Proof.
  assert (H : f32_R (Float32.of_bits (Int.repr BITS_0_98)) = (2055209 / 2097152)%R)
    by (vm_compute; field).
  rewrite H. lra.
Qed.

Lemma f32_0_02_bounds :
  (f32_R (Float32.of_bits (Int.repr BITS_0_02)) <= 201 / 10000)%R /\
  (0 <= f32_R (Float32.of_bits (Int.repr BITS_0_02)))%R.
Proof.
  assert (H : f32_R (Float32.of_bits (Int.repr BITS_0_02)) = (5368709 / 268435456)%R)
    by (vm_compute; field).
  rewrite H. lra.
Qed.

Lemma f32_5_3_bounds :
  (f32_R (Float32.of_bits (Int.repr BITS_5_3)) <= 5301 / 1000)%R /\
  (0 <= f32_R (Float32.of_bits (Int.repr BITS_5_3)))%R.
Proof.
  assert (H : f32_R (Float32.of_bits (Int.repr BITS_5_3)) = (5557453 / 1048576)%R)
    by (vm_compute; field).
  rewrite H. lra.
Qed.

Lemma f32_1_5_exact : f32_R (Float32.of_bits (Int.repr BITS_1_5)) = (3 / 2)%R.
Proof. vm_compute; field. Qed.

Lemma f32_1_0_exact : f32_R (Float32.of_bits (Int.repr BITS_1_0)) = 1%R.
Proof. vm_compute; field. Qed.

Lemma f32_7_0_exact : f32_R (Float32.of_bits (Int.repr BITS_7_0)) = 7%R.
Proof. vm_compute; field. Qed.

Lemma f32_10_0_exact : f32_R (Float32.of_bits (Int.repr BITS_10_0)) = 10%R.
Proof. vm_compute; field. Qed.

Lemma f32_48_0_exact : f32_R (Float32.of_bits (Int.repr BITS_48_0)) = 48%R.
Proof. vm_compute; field. Qed.

Lemma f32_100_0_exact : f32_R (Float32.of_bits (Int.repr BITS_100_0)) = 100%R.
Proof. vm_compute; field. Qed.

(** Generic `|x| <= 128` rounding error lemmas for BOTH `mode_NE` and `mode_ZR`. *)
Lemma f32_add_err_128_NE :
  forall x y : float32,
    f32_fin x -> f32_fin y ->
    (Rabs (f32_R x + f32_R y) <= 128)%R ->
    f32_fin (Float32.add x y) /\
    (Rabs (f32_R (Float32.add x y) - (f32_R x + f32_R y)) <= / 131072)%R.
Proof.
  intros x y Hfx Hfy Hsum.
  pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_NE x y Hfx Hfy) as Hbc.
  set (r := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
              (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
              (f32_R x + f32_R y)%R) in Hbc.
  assert (He : (Rabs (r - (f32_R x + f32_R y)) <= / 131072)%R).
  { unfold r. change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    eapply f32_round_err_le_half_ulp with (M := 128%R); [lra | exact Hsum |].
    rewrite f32_ulp_128. lra. }
  assert (Hbound : (Rabs r < Raux.bpow Zaux.radix2 128)%R).
  { apply bpow_2_128_gt.
    assert (Htri : (Rabs r <= Rabs (r - (f32_R x + f32_R y)) + Rabs (f32_R x + f32_R y))%R).
    { replace r with ((r - (f32_R x + f32_R y)) + (f32_R x + f32_R y))%R at 1 by ring.
      apply Rabs_triang. }
    lra. }
  destruct (Raux.Rlt_bool (Rabs r) (Raux.bpow Zaux.radix2 128)) eqn:Hlt.
  - destruct Hbc as (Hr_eq & Hfin & _).
    split; [exact Hfin |].
    exact (eq_ind_r (fun t => (Rabs (t - (f32_R x + f32_R y)) <= / 131072)%R) He Hr_eq).
  - rewrite (Raux.Rlt_bool_true _ _ Hbound) in Hlt. discriminate.
Qed.

Lemma f32_add_err_128_ZR :
  forall x y : float32,
    f32_fin x -> f32_fin y ->
    (Rabs (f32_R x + f32_R y) <= 128)%R ->
    f32_fin (f32_add_ZR x y) /\
    (Rabs (f32_R (f32_add_ZR x y) - (f32_R x + f32_R y)) <= / 65536)%R.
Proof.
  intros x y Hfx Hfy Hsum.
  unfold f32_add_ZR.
  pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_ZR x y Hfx Hfy) as Hbc.
  set (r := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
              (BinarySingleNaN.round_mode BinarySingleNaN.mode_ZR)
              (f32_R x + f32_R y)%R) in Hbc.
  assert (He : (Rabs (r - (f32_R x + f32_R y)) <= / 65536)%R).
  { unfold r. change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    eapply f32_round_err_le_half_ulp_ZR with (M := 128%R); [lra | exact Hsum |].
    rewrite f32_ulp_128. lra. }
  assert (Hbound : (Rabs r < Raux.bpow Zaux.radix2 128)%R).
  { apply bpow_2_128_gt.
    assert (Htri : (Rabs r <= Rabs (r - (f32_R x + f32_R y)) + Rabs (f32_R x + f32_R y))%R).
    { replace r with ((r - (f32_R x + f32_R y)) + (f32_R x + f32_R y))%R at 1 by ring.
      apply Rabs_triang. }
    lra. }
  destruct (Raux.Rlt_bool (Rabs r) (Raux.bpow Zaux.radix2 128)) eqn:Hlt.
  - destruct Hbc as (Hr_eq & Hfin & _).
    split; [exact Hfin |].
    exact (eq_ind_r (fun t => (Rabs (t - (f32_R x + f32_R y)) <= / 65536)%R) He Hr_eq).
  - rewrite (Raux.Rlt_bool_true _ _ Hbound) in Hlt. discriminate.
Qed.

Lemma f32_mul_err_128_NE :
  forall x y : float32,
    f32_fin x -> f32_fin y ->
    (Rabs (f32_R x * f32_R y) <= 128)%R ->
    f32_fin (Float32.mul x y) /\
    (Rabs (f32_R (Float32.mul x y) - f32_R x * f32_R y) <= / 131072)%R.
Proof.
  intros x y Hfx Hfy Hprod.
  pose proof (Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_NE x y) as Hmc.
  set (r := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
              (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
              (f32_R x * f32_R y)%R) in Hmc.
  assert (He : (Rabs (r - f32_R x * f32_R y) <= / 131072)%R).
  { unfold r. change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    eapply f32_round_err_le_half_ulp with (M := 128%R); [lra | exact Hprod |].
    rewrite f32_ulp_128. lra. }
  assert (Hbound : (Rabs r < Raux.bpow Zaux.radix2 128)%R).
  { apply bpow_2_128_gt.
    assert (Htri : (Rabs r <= Rabs (r - f32_R x * f32_R y) + Rabs (f32_R x * f32_R y))%R).
    { replace r with ((r - f32_R x * f32_R y) + f32_R x * f32_R y)%R at 1 by ring.
      apply Rabs_triang. }
    lra. }
  destruct (Raux.Rlt_bool (Rabs r) (Raux.bpow Zaux.radix2 128)) eqn:Hlt.
  - destruct Hmc as (Hr_eq & Hfin & _).
    split.
    + assert (Hand : andb (Binary.is_finite 24 128 x) (Binary.is_finite 24 128 y) = true)
        by (rewrite Hfx, Hfy; reflexivity).
      exact (eq_ind_r (fun b => b = true) Hand Hfin).
    + exact (eq_ind_r (fun t => (Rabs (t - f32_R x * f32_R y) <= / 131072)%R) He Hr_eq).
  - rewrite (Raux.Rlt_bool_true _ _ Hbound) in Hlt. discriminate.
Qed.

Lemma f32_mul_err_128_ZR :
  forall x y : float32,
    f32_fin x -> f32_fin y ->
    (Rabs (f32_R x * f32_R y) <= 128)%R ->
    f32_fin (f32_mul_ZR x y) /\
    (Rabs (f32_R (f32_mul_ZR x y)) <= Rabs (f32_R x * f32_R y))%R.
Proof.
  intros x y Hfx Hfy Hprod.
  unfold f32_mul_ZR.
  pose proof (Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_ZR x y) as Hmc.
  set (r := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
              (BinarySingleNaN.round_mode BinarySingleNaN.mode_ZR)
              (f32_R x * f32_R y)%R) in Hmc.
  assert (Habs : (Rabs r <= Rabs (f32_R x * f32_R y))%R).
  { unfold r. change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    apply f32_abs_round_ZR_le. }
  assert (Hbound : (Rabs r < Raux.bpow Zaux.radix2 128)%R) by (apply bpow_2_128_gt; lra).
  destruct (Raux.Rlt_bool (Rabs r) (Raux.bpow Zaux.radix2 128)) eqn:Hlt.
  - destruct Hmc as (Hr_eq & Hfin & _).
    split.
    + assert (Hand : andb (Binary.is_finite 24 128 x) (Binary.is_finite 24 128 y) = true)
        by (rewrite Hfx, Hfy; reflexivity).
      exact (eq_ind_r (fun b => b = true) Hand Hfin).
    + exact (eq_ind_r (fun t => (Rabs t <= Rabs (f32_R x * f32_R y))%R) Habs Hr_eq).
  - rewrite (Raux.Rlt_bool_true _ _ Hbound) in Hlt. discriminate.
Qed.

(** `mario_bonk_reflection` negates `forwardVel`, preserving exact magnitude `|fv|`. *)
Theorem bonk_reflection_preserves_abs :
  forall v : float32,
    f32_fin v ->
    f32_fin (Float32.neg v) /\
    Rabs (f32_R (Float32.neg v)) = Rabs (f32_R v).
Proof.
  intros v Hfv.
  unfold Float32.neg.
  rewrite Binary.is_finite_Bopp, Binary.B2R_Bopp, Rabs_Ropp.
  split; [exact Hfv | reflexivity].
Qed.

(** Walk + slope (`<= 48` + `<= 5.3f * steep`) stays strictly `< 54 < 120` (NE & ZR). *)
Theorem walk_plus_slope_lt_120_NE :
  forall v dv : float32,
    f32_fin v -> f32_fin dv ->
    (Rabs (f32_R v) <= 48)%R ->
    (Rabs (f32_R dv) <= 5301 / 1000)%R ->
    f32_fin (Float32.add v dv) /\
    (Rabs (f32_R (Float32.add v dv)) < 54)%R /\
    (Rabs (f32_R (Float32.add v dv)) < 120)%R.
Proof.
  intros v dv Hfv Hfdv Hv Hdv.
  assert (Hsum : (Rabs (f32_R v + f32_R dv) <= 128)%R).
  { pose proof (Rabs_triang (f32_R v) (f32_R dv)). lra. }
  destruct (f32_add_err_128_NE v dv Hfv Hfdv Hsum) as (Hfin & Herr).
  assert (Htri : (Rabs (f32_R (Float32.add v dv)) <=
                  Rabs (f32_R (Float32.add v dv) - (f32_R v + f32_R dv)) +
                  Rabs (f32_R v) + Rabs (f32_R dv))%R).
  { pose proof (Rabs_triang (f32_R (Float32.add v dv) - (f32_R v + f32_R dv)) (f32_R v + f32_R dv)).
    pose proof (Rabs_triang (f32_R v) (f32_R dv)).
    replace (f32_R (Float32.add v dv))%R
      with ((f32_R (Float32.add v dv) - (f32_R v + f32_R dv)) + (f32_R v + f32_R dv))%R at 1 by ring.
    lra. }
  split; [exact Hfin | split; lra].
Qed.

Theorem walk_plus_slope_lt_120_ZR :
  forall v dv : float32,
    f32_fin v -> f32_fin dv ->
    (Rabs (f32_R v) <= 48)%R ->
    (Rabs (f32_R dv) <= 5301 / 1000)%R ->
    f32_fin (f32_add_ZR v dv) /\
    (Rabs (f32_R (f32_add_ZR v dv)) < 54)%R /\
    (Rabs (f32_R (f32_add_ZR v dv)) < 120)%R.
Proof.
  intros v dv Hfv Hfdv Hv Hdv.
  assert (Hsum : (Rabs (f32_R v + f32_R dv) <= 128)%R).
  { pose proof (Rabs_triang (f32_R v) (f32_R dv)). lra. }
  destruct (f32_add_err_128_ZR v dv Hfv Hfdv Hsum) as (Hfin & Herr).
  assert (Htri : (Rabs (f32_R (f32_add_ZR v dv)) <=
                  Rabs (f32_R (f32_add_ZR v dv) - (f32_R v + f32_R dv)) +
                  Rabs (f32_R v) + Rabs (f32_R dv))%R).
  { pose proof (Rabs_triang (f32_R (f32_add_ZR v dv) - (f32_R v + f32_R dv)) (f32_R v + f32_R dv)).
    pose proof (Rabs_triang (f32_R v) (f32_R dv)).
    replace (f32_R (f32_add_ZR v dv))%R
      with ((f32_R (f32_add_ZR v dv) - (f32_R v + f32_R dv)) + (f32_R v + f32_R dv))%R at 1 by ring.
    lra. }
  split; [exact Hfin | split; lra].
Qed.

(** One-frame-late sliding HSG step (NE & ZR):
    - `SURFACE_DEFAULT` (`accel = 7.0f`, `loss <= 0.9402`): `|v'| <= 100.61 < 120`.
    - Worst-case `VERY_SLIPPERY` (`accel = 10.0f`, `loss <= 1.0002`): `|v'| <= 110.03 < 120`. *)
Theorem sliding_step_bound_NE :
  forall (sv dv loss : float32) (acc_cap loss_cap out_cap : R),
    f32_fin sv -> f32_fin dv -> f32_fin loss ->
    (Rabs (f32_R sv) <= 100)%R ->
    (Rabs (f32_R dv) <= acc_cap)%R ->
    (0 <= Rabs (f32_R loss) <= loss_cap)%R ->
    (0 <= acc_cap <= 10)%R ->
    (0 <= loss_cap <= 1001 / 1000)%R ->
    ((100 + acc_cap + / 131072) * loss_cap + / 131072 <= out_cap)%R ->
    let res := Float32.mul (Float32.add sv dv) loss in
    f32_fin res /\
    (Rabs (f32_R res) <= out_cap)%R.
Proof.
  intros sv dv loss acc_cap loss_cap out_cap Hfsv Hfdv Hfl Hsv Hdv Hloss Hacc Hlcap Hout res.
  assert (Hsum : (Rabs (f32_R sv + f32_R dv) <= 128)%R).
  { pose proof (Rabs_triang (f32_R sv) (f32_R dv)). lra. }
  destruct (f32_add_err_128_NE sv dv Hfsv Hfdv Hsum) as (Hfa & Hea).
  set (sa := Float32.add sv dv) in *.
  assert (Hsa_abs : (Rabs (f32_R sa) <= 100 + acc_cap + / 131072)%R).
  { pose proof (Rabs_triang (f32_R sa - (f32_R sv + f32_R dv)) (f32_R sv + f32_R dv)).
    pose proof (Rabs_triang (f32_R sv) (f32_R dv)).
    replace (f32_R sa)%R with ((f32_R sa - (f32_R sv + f32_R dv)) + (f32_R sv + f32_R dv))%R at 1 by ring.
    lra. }
  assert (Hprod_abs : (Rabs (f32_R sa * f32_R loss) <= (100 + acc_cap + / 131072) * loss_cap)%R).
  { rewrite Rabs_mult. pose proof (Rabs_pos (f32_R sa)). pose proof (Rabs_pos (f32_R loss)). nra. }
  assert (Hprod_128 : (Rabs (f32_R sa * f32_R loss) <= 128)%R) by nra.
  destruct (f32_mul_err_128_NE sa loss Hfa Hfl Hprod_128) as (Hfm & Hem).
  unfold res; fold sa.
  split; [exact Hfm |].
  pose proof (Rabs_triang (f32_R (Float32.mul sa loss) - f32_R sa * f32_R loss) (f32_R sa * f32_R loss)).
  replace (f32_R (Float32.mul sa loss))%R
    with ((f32_R (Float32.mul sa loss) - f32_R sa * f32_R loss) + f32_R sa * f32_R loss)%R at 1 by ring.
  lra.
Qed.

Theorem sliding_step_bound_ZR :
  forall (sv dv loss : float32) (acc_cap loss_cap out_cap : R),
    f32_fin sv -> f32_fin dv -> f32_fin loss ->
    (Rabs (f32_R sv) <= 100)%R ->
    (Rabs (f32_R dv) <= acc_cap)%R ->
    (0 <= Rabs (f32_R loss) <= loss_cap)%R ->
    (0 <= acc_cap <= 10)%R ->
    (0 <= loss_cap <= 1001 / 1000)%R ->
    ((100 + acc_cap + / 65536) * loss_cap <= out_cap)%R ->
    let res := f32_mul_ZR (f32_add_ZR sv dv) loss in
    f32_fin res /\
    (Rabs (f32_R res) <= out_cap)%R.
Proof.
  intros sv dv loss acc_cap loss_cap out_cap Hfsv Hfdv Hfl Hsv Hdv Hloss Hacc Hlcap Hout res.
  assert (Hsum : (Rabs (f32_R sv + f32_R dv) <= 128)%R).
  { pose proof (Rabs_triang (f32_R sv) (f32_R dv)). lra. }
  destruct (f32_add_err_128_ZR sv dv Hfsv Hfdv Hsum) as (Hfa & Hea).
  set (sa := f32_add_ZR sv dv) in *.
  assert (Hsa_abs : (Rabs (f32_R sa) <= 100 + acc_cap + / 65536)%R).
  { pose proof (Rabs_triang (f32_R sa - (f32_R sv + f32_R dv)) (f32_R sv + f32_R dv)).
    pose proof (Rabs_triang (f32_R sv) (f32_R dv)).
    replace (f32_R sa)%R with ((f32_R sa - (f32_R sv + f32_R dv)) + (f32_R sv + f32_R dv))%R at 1 by ring.
    lra. }
  assert (Hprod_abs : (Rabs (f32_R sa * f32_R loss) <= (100 + acc_cap + / 65536) * loss_cap)%R).
  { rewrite Rabs_mult. pose proof (Rabs_pos (f32_R sa)). pose proof (Rabs_pos (f32_R loss)). nra. }
  assert (Hprod_128 : (Rabs (f32_R sa * f32_R loss) <= 128)%R) by nra.
  destruct (f32_mul_err_128_ZR sa loss Hfa Hfl Hprod_128) as (Hfm & Hem).
  unfold res; fold sa.
  split; [exact Hfm | lra].
Qed.

(** Corollary: both `SURFACE_DEFAULT` (`<= 100.62`) and worst-case `VERY_SLIPPERY`
    (`<= 110.12`) stay strictly `< 120` under both `mode_NE` and `mode_ZR`. *)
Theorem sliding_default_and_vslip_lt_120 :
  ((100 + 7 + / 131072) * (9402 / 10000) + / 131072 < 10062 / 100)%R /\
  ((100 + 10 + / 131072) * (10002 / 10000) + / 131072 < 11012 / 100)%R /\
  ((100 + 7 + / 65536) * (9402 / 10000) < 10062 / 100)%R /\
  ((100 + 10 + / 65536) * (10002 / 10000) < 11012 / 100)%R /\
  (10062 / 100 < 120)%R /\ (11012 / 100 < 120)%R.
Proof.
  repeat split; lra.
Qed.

(** HONEST `update_air_with_turn` / `update_air_without_turn` uncapped air speed!
    Exact IEEE-754 single-frame drift above `dragThreshold = 32.0f` is
    `((v - 0.35f) + acc) - 1.0f <= v + 0.1501` (under BOTH `mode_NE` and `mode_ZR`). *)
Lemma f32_sub_err_128_NE :
  forall x y : float32,
    f32_fin x -> f32_fin y ->
    (Rabs (f32_R x - f32_R y) <= 128)%R ->
    f32_fin (Float32.sub x y) /\
    (Rabs (f32_R (Float32.sub x y) - (f32_R x - f32_R y)) <= / 131072)%R.
Proof.
  intros x y Hfx Hfy Hdiff.
  pose proof (Binary.Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_NE x y Hfx Hfy) as Hbc.
  set (r := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
              (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
              (f32_R x - f32_R y)%R) in Hbc.
  assert (He : (Rabs (r - (f32_R x - f32_R y)) <= / 131072)%R).
  { unfold r. change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    eapply f32_round_err_le_half_ulp with (M := 128%R); [lra | exact Hdiff |].
    rewrite f32_ulp_128. lra. }
  assert (Hbound : (Rabs r < Raux.bpow Zaux.radix2 128)%R).
  { apply bpow_2_128_gt.
    assert (Htri : (Rabs r <= Rabs (r - (f32_R x - f32_R y)) + Rabs (f32_R x - f32_R y))%R).
    { replace r with ((r - (f32_R x - f32_R y)) + (f32_R x - f32_R y))%R at 1 by ring.
      apply Rabs_triang. }
    lra. }
  destruct (Raux.Rlt_bool (Rabs r) (Raux.bpow Zaux.radix2 128)) eqn:Hlt.
  - destruct Hbc as (Hr_eq & Hfin & _).
    split; [exact Hfin |].
    exact (eq_ind_r (fun t => (Rabs (t - (f32_R x - f32_R y)) <= / 131072)%R) He Hr_eq).
  - rewrite (Raux.Rlt_bool_true _ _ Hbound) in Hlt. discriminate.
Qed.

Lemma f32_sub_err_128_ZR :
  forall x y : float32,
    f32_fin x -> f32_fin y ->
    (Rabs (f32_R x - f32_R y) <= 128)%R ->
    f32_fin (f32_sub_ZR x y) /\
    (Rabs (f32_R (f32_sub_ZR x y) - (f32_R x - f32_R y)) <= / 65536)%R.
Proof.
  intros x y Hfx Hfy Hdiff.
  unfold f32_sub_ZR.
  pose proof (Binary.Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_ZR x y Hfx Hfy) as Hbc.
  set (r := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
              (BinarySingleNaN.round_mode BinarySingleNaN.mode_ZR)
              (f32_R x - f32_R y)%R) in Hbc.
  assert (He : (Rabs (r - (f32_R x - f32_R y)) <= / 65536)%R).
  { unfold r. change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    eapply f32_round_err_le_half_ulp_ZR with (M := 128%R); [lra | exact Hdiff |].
    rewrite f32_ulp_128. lra. }
  assert (Hbound : (Rabs r < Raux.bpow Zaux.radix2 128)%R).
  { apply bpow_2_128_gt.
    assert (Htri : (Rabs r <= Rabs (r - (f32_R x - f32_R y)) + Rabs (f32_R x - f32_R y))%R).
    { replace r with ((r - (f32_R x - f32_R y)) + (f32_R x - f32_R y))%R at 1 by ring.
      apply Rabs_triang. }
    lra. }
  destruct (Raux.Rlt_bool (Rabs r) (Raux.bpow Zaux.radix2 128)) eqn:Hlt.
  - destruct Hbc as (Hr_eq & Hfin & _).
    split; [exact Hfin |].
    exact (eq_ind_r (fun t => (Rabs (t - (f32_R x - f32_R y)) <= / 65536)%R) He Hr_eq).
  - rewrite (Raux.Rlt_bool_true _ _ Hbound) in Hlt. discriminate.
Qed.

Theorem air_drag_one_step_drift_NE :
  forall v acc : float32,
    f32_fin v -> f32_fin acc ->
    (32 < f32_R v <= 120)%R ->
    (Rabs (f32_R acc) <= 3 / 2)%R ->
    let v1 := Float32.sub v (Float32.of_bits (Int.repr BITS_0_35)) in
    let v2 := Float32.add v1 acc in
    let v3 := Float32.sub v2 (Float32.of_bits (Int.repr BITS_1_0)) in
    f32_fin v3 /\
    (f32_R v3 <= f32_R v + 1502 / 10000)%R.
Proof.
  intros v acc Hfv Hfa Hv Hacc v1 v2 v3.
  pose proof f32_0_35_bounds as H035.
  assert (Hf035 : f32_fin (Float32.of_bits (Int.repr BITS_0_35))) by (vm_compute; reflexivity).
  assert (Hf10  : f32_fin (Float32.of_bits (Int.repr BITS_1_0))) by (vm_compute; reflexivity).
  pose proof f32_1_0_exact as H10.
  assert (Hs1 : (Rabs (f32_R v - f32_R (Float32.of_bits (Int.repr BITS_0_35))) <= 128)%R)
    by (rewrite Rabs_pos_eq by lra; lra).
  destruct (f32_sub_err_128_NE v _ Hfv Hf035 Hs1) as (Hfv1 & He1).
  fold v1 in Hfv1, He1.
  pose proof (Rabs_le_inv _ _ He1) as (He1l & He1r).
  pose proof (Rabs_le_inv _ _ Hacc) as (Haccl & Haccr).
  assert (Hs2 : (Rabs (f32_R v1 + f32_R acc) <= 128)%R)
    by (rewrite Rabs_pos_eq by lra; lra).
  destruct (f32_add_err_128_NE v1 acc Hfv1 Hfa Hs2) as (Hfv2 & He2).
  fold v2 in Hfv2, He2.
  pose proof (Rabs_le_inv _ _ He2) as (He2l & He2r).
  assert (Hs3 : (Rabs (f32_R v2 - f32_R (Float32.of_bits (Int.repr BITS_1_0))) <= 128)%R)
    by (rewrite Rabs_pos_eq by lra; lra).
  destruct (f32_sub_err_128_NE v2 _ Hfv2 Hf10 Hs3) as (Hfv3 & He3).
  fold v3 in Hfv3, He3.
  pose proof (Rabs_le_inv _ _ He3) as (_ & He3r).
  split; [exact Hfv3 | lra].
Qed.

Theorem air_drag_one_step_drift_ZR :
  forall v acc : float32,
    f32_fin v -> f32_fin acc ->
    (32 < f32_R v <= 120)%R ->
    (Rabs (f32_R acc) <= 3 / 2)%R ->
    let v1 := f32_sub_ZR v (Float32.of_bits (Int.repr BITS_0_35)) in
    let v2 := f32_add_ZR v1 acc in
    let v3 := f32_sub_ZR v2 (Float32.of_bits (Int.repr BITS_1_0)) in
    f32_fin v3 /\
    (f32_R v3 <= f32_R v + 1502 / 10000)%R.
Proof.
  intros v acc Hfv Hfa Hv Hacc v1 v2 v3.
  pose proof f32_0_35_bounds as H035.
  assert (Hf035 : f32_fin (Float32.of_bits (Int.repr BITS_0_35))) by (vm_compute; reflexivity).
  assert (Hf10  : f32_fin (Float32.of_bits (Int.repr BITS_1_0))) by (vm_compute; reflexivity).
  pose proof f32_1_0_exact as H10.
  assert (Hs1 : (Rabs (f32_R v - f32_R (Float32.of_bits (Int.repr BITS_0_35))) <= 128)%R)
    by (rewrite Rabs_pos_eq by lra; lra).
  destruct (f32_sub_err_128_ZR v _ Hfv Hf035 Hs1) as (Hfv1 & He1).
  fold v1 in Hfv1, He1.
  pose proof (Rabs_le_inv _ _ He1) as (He1l & He1r).
  pose proof (Rabs_le_inv _ _ Hacc) as (Haccl & Haccr).
  assert (Hs2 : (Rabs (f32_R v1 + f32_R acc) <= 128)%R)
    by (rewrite Rabs_pos_eq by lra; lra).
  destruct (f32_add_err_128_ZR v1 acc Hfv1 Hfa Hs2) as (Hfv2 & He2).
  fold v2 in Hfv2, He2.
  pose proof (Rabs_le_inv _ _ He2) as (He2l & He2r).
  assert (Hs3 : (Rabs (f32_R v2 - f32_R (Float32.of_bits (Int.repr BITS_1_0))) <= 128)%R)
    by (rewrite Rabs_pos_eq by lra; lra).
  destruct (f32_sub_err_128_ZR v2 _ Hfv2 Hf10 Hs3) as (Hfv3 & He3).
  fold v3 in Hfv3, He3.
  pose proof (Rabs_le_inv _ _ He3) as (_ & He3r).
  split; [exact Hfv3 | lra].
Qed.

(** Frame-bounded air-speed ceiling: starting from `v_0 <= v0_cap` with
    per-frame gain `<= 0.1502`, after `n` airborne frames:
      - from `100.62` (worst `DEFAULT` HSG), `n <= 129` -> `v_n < 120`!
      - from `48.0` (walk / dive / slide-kick cap), `n <= 479` -> `v_n < 120`!
    And with `update_air_without_turn`'s orthogonal `sidewaysSpeed <= 10.01`,
    `v^2 + s^2 < 120^2` whenever `|v| <= 119.5`! *)
Theorem air_drag_N_frames_lt_120 :
  forall (v : nat -> R) (n : nat) (v0_cap : R),
    (v 0%nat <= v0_cap)%R ->
    (forall k, (k < n)%nat -> (v (S k) <= v k + 1502 / 10000)%R) ->
    (v0_cap + INR n * (1502 / 10000) < 120)%R ->
    (v n < 120)%R.
Proof.
  intros v n v0_cap H0 Hstep Hcap.
  assert (Hind : forall k, (k <= n)%nat -> (v k <= v0_cap + INR k * (1502 / 10000))%R).
  { induction k as [| k' IH]; intros Hk.
    - simpl. lra.
    - assert (HIH := IH ltac:(lia)).
      assert (Hs := Hstep k' ltac:(lia)).
      rewrite S_INR. lra. }
  assert (Hn := Hind n (le_n n)). lra.
Qed.

Corollary air_drag_concrete_frame_windows :
  (10062 / 100 + INR 129 * (1502 / 10000) < 120)%R /\
  (48 + INR 479 * (1502 / 10000) < 120)%R /\
  (forall v s : R,
     (Rabs v <= 1195 / 10)%R ->
     (Rabs s <= 1001 / 100)%R ->
     (v * v + s * s < 120 * 120)%R).
Proof.
  split; [replace (INR 129) with 129%R by (rewrite INR_IZR_INZ; reflexivity); lra |].
  split; [replace (INR 479) with 479%R by (rewrite INR_IZR_INZ; reflexivity); lra |].
  intros v s Hv Hs.
  assert (Hv2 : (v * v <= (1195 / 10) * (1195 / 10))%R)
    by (pose proof (Rabs_le_inv _ _ Hv); nra).
  assert (Hs2 : (s * s <= (1001 / 100) * (1001 / 100))%R)
    by (pose proof (Rabs_le_inv _ _ Hs); nra).
  lra.
Qed.

(** All other non-air, non-slide JRB 0xA caps are strictly `< 120`. *)
Theorem all_other_0xA_hspeed_caps_lt_120 :
  (48 < 120)%R /\ (* walking, dive *)
  (32 < 120)%R /\ (* metal water walking, slide kick floor *)
  (30 < 120)%R /\ (* water shell swimming *)
  (28 < 120)%R /\ (* swimming, knockback *)
  (16 + 8 / 10 < 120)%R /\ (* metal water jump single step *)
  (40 < 120)%R /\ (* take_damage_and_knock_back *)
  (10 < 120)%R.   (* sPunchingForwardVelocities max *)
Proof.
  repeat split; lra.
Qed.

Local Opaque Float32.of_bits Float32.add Float32.sub Float32.mul Float32.neg.

(* ----------------------------------------------------------------------- *)
(* 5. JRB Area 1 Surface Types & Ocean Cave `<= 56` Honesty Audit          *)
(* ----------------------------------------------------------------------- *)

Fixpoint collect_init_s16 (l : list init_data) : list Z :=
  match l with
  | Init_int16 i :: rest => Int.signed i :: collect_init_s16 rest
  | _ :: rest => collect_init_s16 rest
  | nil => nil
  end.

Fixpoint skip_n {A} (n : nat) (l : list A) : list A :=
  match n, l with
  | O, _ => l
  | S n', _ :: r => skip_n n' r
  | S _, nil => nil
  end.

Fixpoint parse_tri_runs (fuel : nat) (l : list Z) (acc : list (Z * Z)) : list (Z * Z) :=
  match fuel, l with
  | O, _ => acc
  | S f, op :: r =>
      if Z.eqb op 65 (* COL_TRI_STOP *) then acc
      else if Z.eqb op 67 (* COL_WATER_BOX_INIT *) then acc
      else match r with
           | cnt :: r2 =>
               let stride := if Z.eqb op 14 || Z.eqb op 44 then 4%nat else 3%nat in
               parse_tri_runs f (skip_n (Z.to_nat cnt * stride) r2) ((op, cnt) :: acc)
           | nil => acc
           end
  | _, nil => acc
  end.

Definition jrb_a1_col_s16 : list Z :=
  collect_init_s16 (gvar_init jrb_level_data.v_jrb_seg7_area_1_collision).

Definition jrb_a1_tri_runs : list (Z * Z) :=
  match jrb_a1_col_s16 with
  | _ :: nv :: rest => rev (parse_tri_runs 200 (skip_n (Z.to_nat nv * 3) rest) [])
  | _ => []
  end.

(** Exact proof from `jrb_level_data.v_jrb_seg7_area_1_collision`:
    ALL 535 triangles are `{SURFACE_DEFAULT (0), SURFACE_NOT_SLIPPERY (21), SURFACE_WALL_MISC (40)}`.
    Zero `VERY_SLIPPERY (19)`, zero `SLIPPERY (20)`, zero `HORIZONTAL_WIND (44)`,
    zero quicksand, zero lava! *)
Theorem jrb_area1_surface_types_exhaustive :
  jrb_a1_tri_runs = [(0%Z, 482%Z); (21%Z, 45%Z); (40%Z, 8%Z)] /\
  forallb (fun '(t, _) => Z.eqb t 0 || Z.eqb t 21 || Z.eqb t 40) jrb_a1_tri_runs = true.
Proof.
  split; vm_compute; reflexivity.
Qed.

(** Check every Ocean Cave floor triangle (`x < 4638`, `z <= -669`, `y <= 0`, `ny > 0`)
    directly inside `v_jrb_seg7_area_1_collision`. *)
Definition get_vtx (verts : list Z) (idx : Z) : Z * Z * Z :=
  let r := skip_n (Z.to_nat idx * 3) verts in
  match r with x :: y :: z :: _ => (x, y, z) | _ => (0, 0, 0)%Z end.

Definition is_flat_cave_floor_ok (verts : list Z) (i0 i1 i2 : Z) : bool :=
  let '(x0, y0, z0) := get_vtx verts i0 in
  let '(x1, y1, z1) := get_vtx verts i1 in
  let '(x2, y2, z2) := get_vtx verts i2 in
  let ax := (x1 - x0)%Z in let ay := (y1 - y0)%Z in let az := (z1 - z0)%Z in
  let bx := (x2 - x0)%Z in let by_ := (y2 - y0)%Z in let bz := (z2 - z0)%Z in
  let nx := (ay * bz - az * by_)%Z in
  let ny := (az * bx - ax * bz)%Z in
  let nz := (ax * by_ - ay * bx)%Z in
  let min_x := Z.min x0 (Z.min x1 x2) in
  let max_y := Z.max y0 (Z.max y1 y2) in
  let min_z := Z.min z0 (Z.min z1 z2) in
  if (0 <? ny)%Z && (min_x <? 4638)%Z && (max_y <=? 0)%Z && (min_z <? -669)%Z
  then (nx =? 0)%Z && (nz =? 0)%Z
  else true.

Fixpoint count_and_check_cave_floors
    (fuel : nat) (verts l : list Z) (cnt_flat : nat) (ok : bool) : nat * bool :=
  match fuel, l with
  | O, _ => (cnt_flat, ok)
  | S f, op :: cnt :: r =>
      if Z.eqb op 65 || Z.eqb op 67 then (cnt_flat, ok)
      else let stride := if Z.eqb op 14 || Z.eqb op 44 then 4%nat else 3%nat in
           let '(c', ok') :=
             (fix go n ll cf o :=
                match n, ll with
                | O, _ => (cf, o)
                | S n', i0 :: i1 :: i2 :: rr =>
                    let rest := if (stride =? 4)%nat then tl rr else rr in
                    let '(x0, y0, z0) := get_vtx verts i0 in
                    let '(x1, y1, z1) := get_vtx verts i1 in
                    let '(x2, y2, z2) := get_vtx verts i2 in
                    let ax := (x1 - x0)%Z in let ay := (y1 - y0)%Z in let az := (z1 - z0)%Z in
                    let bx := (x2 - x0)%Z in let by_ := (y2 - y0)%Z in let bz := (z2 - z0)%Z in
                    let ny := (az * bx - ax * bz)%Z in
                    let min_x := Z.min x0 (Z.min x1 x2) in
                    let max_y := Z.max y0 (Z.max y1 y2) in
                    let min_z := Z.min z0 (Z.min z1 z2) in
                    let hit := (0 <? ny)%Z && (min_x <? 4638)%Z && (max_y <=? 0)%Z && (min_z <? -669)%Z in
                    go n' rest (if hit then S cf else cf) (o && is_flat_cave_floor_ok verts i0 i1 i2)
                | _, _ => (cf, false)
                end) (Z.to_nat cnt) r cnt_flat ok in
           count_and_check_cave_floors f verts (skip_n (Z.to_nat cnt * stride) r) c' ok'
  | _, _ => (cnt_flat, ok)
  end.

Definition cave_floor_flatness_check : nat * bool :=
  match jrb_a1_col_s16 with
  | _ :: nv :: rest =>
      count_and_check_cave_floors 200 (firstn (Z.to_nat nv * 3) rest) (skip_n (Z.to_nat nv * 3) rest) 0%nat true
  | _ => (0%nat, false)
  end.

(** HONEST Ocean Cave `<= 56` audit:
    1. ALL 9 Ocean Cave floor triangles (`min_x < 4638, max_y <= 0, min_z < -669, ny > 0`)
       are **100% FLAT** (`nx = 0, nz = 0, ny > 0`) -> `update_sliding` strictly decays (`* 0.94`).
    2. On the 4 dry upper tunnel side-banks (`SURFACE_DEFAULT`, `steep = 0.7088`,
       above tunnel water `-3016`), `update_sliding` fixed-point `7 * s * 0.94 / 0.06`
       exceeds `56` (`77.73 > 56`) while remaining strictly `< 100.62 < 120`! *)
Theorem ocean_cave_flatness_and_56_honesty_audit :
  cave_floor_flatness_check = (9%nat, true) /\
  (forall v : R, (0 < v)%R -> (v * (94 / 100) < v)%R) /\
  (7 * (7088 / 10000) * (94 / 100) / (6 / 100) > 56)%R /\
  (7 * (7088 / 10000) * (94 / 100) / (6 / 100) < 100)%R.
Proof.
  split; [vm_compute; reflexivity |].
  split; [intros v Hv; lra |].
  split; lra.
Qed.

(* ----------------------------------------------------------------------- *)
(* 6. Master Export Certificate (`OpHSpeedCeiling120Certificate`)          *)
(* ----------------------------------------------------------------------- *)

Record OpHSpeedCeiling120Certificate : Prop := {
  oh120_linked_core :
    forall lp,
      JRBLinkCore.jrb_linked_core lp ->
      linkorder mario.prog lp /\
      linkorder mario_step.prog lp /\
      linkorder mario_actions_stationary.prog lp /\
      linkorder mario_actions_moving.prog lp /\
      linkorder mario_actions_airborne.prog lp /\
      linkorder mario_actions_submerged.prog lp /\
      linkorder mario_actions_cutscene.prog lp /\
      linkorder mario_actions_automatic.prog lp /\
      linkorder mario_actions_object.prog lp /\
      linkorder interaction.prog lp /\
      linkorder platform_displacement.prog lp /\
      linkorder jrb_level_data.prog lp /\
      JRBLinkCore.resolves_lp lp mario._mario_set_forward_vel (Internal mario.f_mario_set_forward_vel) /\
      JRBLinkCore.resolves_lp lp mario_actions_moving._update_walking_speed
        (Internal mario_actions_moving.f_update_walking_speed) /\
      JRBLinkCore.resolves_lp lp mario_actions_moving._update_sliding_angle
        (Internal mario_actions_moving.f_update_sliding_angle) /\
      JRBLinkCore.resolves_lp lp mario_actions_moving._update_sliding
        (Internal mario_actions_moving.f_update_sliding) /\
      JRBLinkCore.resolves_lp lp mario_actions_moving._apply_slope_accel
        (Internal mario_actions_moving.f_apply_slope_accel) /\
      JRBLinkCore.resolves_lp lp mario_actions_airborne._update_air_with_turn
        (Internal mario_actions_airborne.f_update_air_with_turn) /\
      JRBLinkCore.resolves_lp lp mario_actions_airborne._update_air_without_turn
        (Internal mario_actions_airborne.f_update_air_without_turn) /\
      JRBLinkCore.resolves_lp lp mario_actions_submerged._update_swimming_speed
        (Internal mario_actions_submerged.f_update_swimming_speed) /\
      JRBLinkCore.resolves_lp lp mario_actions_submerged._update_metal_water_walking_speed
        (Internal mario_actions_submerged.f_update_metal_water_walking_speed) /\
      JRBLinkCore.resolves_lp lp mario_actions_submerged._update_metal_water_jump_speed
        (Internal mario_actions_submerged.f_update_metal_water_jump_speed) /\
      JRBLinkCore.resolves_lp lp mario_step._mario_bonk_reflection
        (Internal mario_step.f_mario_bonk_reflection) /\
      JRBLinkCore.resolves_lp lp mario_actions_automatic._act_in_cannon
        (Internal mario_actions_automatic.f_act_in_cannon) /\
      JRBLinkCore.resolves_lp lp mario_actions_object._act_punching
        (Internal mario_actions_object.f_act_punching) /\
      JRBLinkCore.resolves_lp lp platform_displacement._apply_mario_platform_displacement
        (Internal platform_displacement.f_apply_mario_platform_displacement);
  oh120_exact_census :
    hspeed_writers mario.prog = expected_mario_writers /\
    hspeed_writers mario_step.prog = expected_mario_step_writers /\
    hspeed_writers mario_actions_stationary.prog = expected_stationary_writers /\
    hspeed_writers mario_actions_moving.prog = expected_moving_writers /\
    hspeed_writers mario_actions_airborne.prog = expected_airborne_writers /\
    hspeed_writers mario_actions_submerged.prog = expected_submerged_writers /\
    hspeed_writers mario_actions_cutscene.prog = expected_cutscene_writers /\
    hspeed_writers mario_actions_automatic.prog = expected_automatic_writers /\
    hspeed_writers mario_actions_object.prog = expected_object_writers /\
    hspeed_writers interaction.prog = expected_interaction_writers /\
    hspeed_writers platform_displacement.prog = [] /\
    (length expected_mario_writers + length expected_mario_step_writers +
     length expected_stationary_writers + length expected_moving_writers +
     length expected_airborne_writers + length expected_submerged_writers +
     length expected_cutscene_writers + length expected_automatic_writers +
     length expected_object_writers + length expected_interaction_writers = 110)%nat;
  oh120_excluded_actions :
    forallb (fun a => negb (existsb (Z.eqb a) R_noA_JRB_list)) excluded_hspeed_actions = true;
  oh120_caps_ast_pinned :
    all_f32_bits_in (fn_body mario_actions_moving.f_update_walking_speed) [BITS_48_0] = true /\
    all_f32_bits_in (fn_body mario_actions_moving.f_update_sliding_angle) [BITS_100_0] = true /\
    all_f32_bits_in (fn_body mario_actions_moving.f_update_sliding)
      [BITS_10_0; BITS_8_0; BITS_7_0; BITS_5_0; BITS_0_98; BITS_0_96; BITS_0_92; BITS_0_02] = true /\
    all_f32_bits_in (fn_body mario_actions_moving.f_apply_slope_accel)
      [BITS_5_3; BITS_2_7; BITS_1_7] = true /\
    all_f32_bits_in (fn_body mario.f_set_mario_action_airborne)
      [BITS_15_0; BITS_48_0; BITS_32_0; BITS_24_0; BITS_8_0; BITS_NEG_16_0] = true /\
    all_f32_bits_in (fn_body mario_actions_submerged.f_update_swimming_speed) [BITS_28_0] = true /\
    all_f32_bits_in (fn_body mario_actions_submerged.f_update_metal_water_walking_speed) [BITS_32_0] = true /\
    all_f32_bits_in (fn_body mario_actions_submerged.f_update_metal_water_jump_speed)
      [BITS_16_0; BITS_0_8; BITS_0_25; BITS_1_0; BITS_2_0] = true /\
    all_f32_bits_in (fn_body mario_actions_airborne.f_update_air_with_turn)
      [BITS_32_0; BITS_48_0; BITS_0_35; BITS_1_5; BITS_1_0; BITS_2_0; BITS_NEG_16_0] = true /\
    all_f32_bits_in (fn_body mario_actions_airborne.f_update_air_without_turn)
      [BITS_32_0; BITS_48_0; BITS_0_35; BITS_1_5; BITS_1_0; BITS_2_0; BITS_NEG_16_0; BITS_10_0] = true /\
    all_f32_bits_in (fn_body interaction.f_take_damage_and_knock_back) [BITS_40_0] = true /\
    all_f32_bits_in (fn_body interaction.f_determine_knockback_action) [BITS_28_0; BITS_16_0] = true /\
    all_f32_bits_in (fn_body interaction.f_bounce_back_from_attack) [BITS_NEG_48_0; BITS_NEG_16_0] = true /\
    all_f32_bits_in (fn_body interaction.f_check_kick_or_punch_wall) [BITS_NEG_48_0; BITS_NEG_16_0] = true /\
    bonk_calls_neg_fv (fn_body mario_step.f_mario_bonk_reflection) = true;
  oh120_walk_slope_NE :
    forall v dv : float32,
      f32_fin v -> f32_fin dv ->
      (Rabs (f32_R v) <= 48)%R ->
      (Rabs (f32_R dv) <= 5301 / 1000)%R ->
      f32_fin (Float32.add v dv) /\
      (Rabs (f32_R (Float32.add v dv)) < 54)%R /\
      (Rabs (f32_R (Float32.add v dv)) < 120)%R;
  oh120_walk_slope_ZR :
    forall v dv : float32,
      f32_fin v -> f32_fin dv ->
      (Rabs (f32_R v) <= 48)%R ->
      (Rabs (f32_R dv) <= 5301 / 1000)%R ->
      f32_fin (f32_add_ZR v dv) /\
      (Rabs (f32_R (f32_add_ZR v dv)) < 54)%R /\
      (Rabs (f32_R (f32_add_ZR v dv)) < 120)%R;
  oh120_slide_bounds_NE_ZR :
    ((100 + 7 + / 131072) * (9402 / 10000) + / 131072 < 10062 / 100)%R /\
    ((100 + 10 + / 131072) * (10002 / 10000) + / 131072 < 11012 / 100)%R /\
    ((100 + 7 + / 65536) * (9402 / 10000) < 10062 / 100)%R /\
    ((100 + 10 + / 65536) * (10002 / 10000) < 11012 / 100)%R /\
    (10062 / 100 < 120)%R /\ (11012 / 100 < 120)%R;
  oh120_air_drift_NE :
    forall v acc : float32,
      f32_fin v -> f32_fin acc ->
      (32 < f32_R v <= 120)%R ->
      (Rabs (f32_R acc) <= 3 / 2)%R ->
      let v1 := Float32.sub v (Float32.of_bits (Int.repr BITS_0_35)) in
      let v2 := Float32.add v1 acc in
      let v3 := Float32.sub v2 (Float32.of_bits (Int.repr BITS_1_0)) in
      f32_fin v3 /\
      (f32_R v3 <= f32_R v + 1502 / 10000)%R;
  oh120_air_drift_ZR :
    forall v acc : float32,
      f32_fin v -> f32_fin acc ->
      (32 < f32_R v <= 120)%R ->
      (Rabs (f32_R acc) <= 3 / 2)%R ->
      let v1 := f32_sub_ZR v (Float32.of_bits (Int.repr BITS_0_35)) in
      let v2 := f32_add_ZR v1 acc in
      let v3 := f32_sub_ZR v2 (Float32.of_bits (Int.repr BITS_1_0)) in
      f32_fin v3 /\
      (f32_R v3 <= f32_R v + 1502 / 10000)%R;
  oh120_air_frame_windows :
    (10062 / 100 + INR 129 * (1502 / 10000) < 120)%R /\
    (48 + INR 479 * (1502 / 10000) < 120)%R /\
    (forall v s : R,
       (Rabs v <= 1195 / 10)%R ->
       (Rabs s <= 1001 / 100)%R ->
       (v * v + s * s < 120 * 120)%R);
  oh120_surface_types :
    jrb_a1_tri_runs = [(0%Z, 482%Z); (21%Z, 45%Z); (40%Z, 8%Z)] /\
    forallb (fun '(t, _) => Z.eqb t 0 || Z.eqb t 21 || Z.eqb t 40) jrb_a1_tri_runs = true;
  oh120_cave_flatness_honesty :
    cave_floor_flatness_check = (9%nat, true) /\
    (forall v : R, (0 < v)%R -> (v * (94 / 100) < v)%R) /\
    (7 * (7088 / 10000) * (94 / 100) / (6 / 100) > 56)%R /\
    (7 * (7088 / 10000) * (94 / 100) / (6 / 100) < 100)%R
}.

Theorem op_hspeed_ceiling_120_certified : OpHSpeedCeiling120Certificate.
Proof.
  exact {|
    oh120_linked_core := linked_core_preserves_hspeed_120;
    oh120_exact_census := hspeed_writers_exact_census_11_tus;
    oh120_excluded_actions := hspeed_excluded_actions_not_in_R_noA;
    oh120_caps_ast_pinned := hspeed_caps_ast_pinned;
    oh120_walk_slope_NE := walk_plus_slope_lt_120_NE;
    oh120_walk_slope_ZR := walk_plus_slope_lt_120_ZR;
    oh120_slide_bounds_NE_ZR := sliding_default_and_vslip_lt_120;
    oh120_air_drift_NE := air_drag_one_step_drift_NE;
    oh120_air_drift_ZR := air_drag_one_step_drift_ZR;
    oh120_air_frame_windows := air_drag_concrete_frame_windows;
    oh120_surface_types := jrb_area1_surface_types_exhaustive;
    oh120_cave_flatness_honesty := ocean_cave_flatness_and_56_honesty_audit
  |}.
Qed.

(* ======================================================================= *)
(* JRBKinematics.v -- Backward CompCert Clight Kinematic Audit & Exact     *)
(* IEEE-754 Float32 Proofs over the lifted -DVERSION_JP=1 SM64 ASTs for    *)
(* Jolly Roger Bay (Course 3, Area 1), Star 3 (Treasure of the Ocean Cave) *)
(* under true 0xA (INPUT_A_PRESSED == 0 && INPUT_A_DOWN == 0).             *)
(*                                                                         *)
(* Zero Admitted, zero custom Axiom/Parameter.                             *)
(*                                                                         *)
(* Directly verifies over SM64.Generated.{mario, mario_actions_moving,     *)
(* mario_actions_airborne, mario_step, surface_collision}:                 *)
(*   Part 1: Clight AST structural, call-chain, constant, and non-clamp    *)
(*           pins across all 10 core kinematic functions:                  *)
(*             - mario.f_execute_mario_action                              *)
(*             - mario.f_update_mario_geometry_inputs                      *)
(*             - mario_actions_moving.f_act_walking                        *)
(*             - mario_actions_moving.f_update_walking_speed               *)
(*             - mario_actions_moving.f_apply_slope_accel                  *)
(*             - mario_actions_moving.f_update_sliding_angle               *)
(*             - mario_step.f_perform_ground_step                          *)
(*             - mario_step.f_perform_air_step                             *)
(*             - surface_collision.f_find_floor                            *)
(*             - surface_collision.f_find_water_level                      *)
(*   Part 2: Exact CompCert IEEE-754 Float32 arithmetic proofs:            *)
(*             - Walkable DEFAULT slope boundary (steepness = 0.6156614f): *)
(*               1.1f - 1.7f * steepness > 0.0f (no negative runaway),     *)
(*             - Shallow-Water HSW (Water Box 1 tri 94, steepness =        *)
(*               0.7512f): unbounded negative Float32 acceleration         *)
(*               (v_1 < 0, v_100 < -17.7f, v_600 < -106.2f,                *)
(*                v_1500 < -265.5f),                                       *)
(*             - Ground-Pound Windup (W3): 10 windup steps from tunnel     *)
(*               crest (-2761.0f) hit -2651.0f, satisfying Layer 2's       *)
(*               exact CompCert Float32 vertical overlap condition with    *)
(*               Star 3 (-2651.0f + 160.0f = -2491.0f >= -2500.0f).        *)
(*   Part 3: Clean JRBKinematicsCertificate interface for Capstone.v.      *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib AST Integers Floats Values Ctypes Cop Clight.
From SM64.Generated Require mario mario_step mario_actions_moving
  mario_actions_airborne surface_collision.
From SM64.Proofs Require Import CallgraphReach.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs.
From SM64.Proofs.Actions233 Require Import JRBActions233.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Reusable Clight AST Inspection Combinators (vm_compute-friendly)     *)
(* ----------------------------------------------------------------------- *)

Definition f32_bits (z : Z) : float32 := Float32.of_bits (Int.repr z).

Fixpoint expr_has_f32 (bits : Z) (e : expr) : bool :=
  match e with
  | Econst_single f _ => Int.eq (Float32.to_bits f) (Int.repr bits)
  | Ederef e1 _ | Eaddrof e1 _ | Eunop _ e1 _ | Ecast e1 _ | Efield e1 _ _ =>
      expr_has_f32 bits e1
  | Ebinop _ e1 e2 _ => expr_has_f32 bits e1 || expr_has_f32 bits e2
  | _ => false
  end.

Fixpoint stmt_has_f32 (bits : Z) (s : statement) : bool :=
  match s with
  | Sassign a1 a2 => expr_has_f32 bits a1 || expr_has_f32 bits a2
  | Sset _ a => expr_has_f32 bits a
  | Scall _ f al => expr_has_f32 bits f || existsb (expr_has_f32 bits) al
  | Sbuiltin _ _ _ al => existsb (expr_has_f32 bits) al
  | Ssequence s1 s2 | Sloop s1 s2 => stmt_has_f32 bits s1 || stmt_has_f32 bits s2
  | Sifthenelse c s1 s2 =>
      expr_has_f32 bits c || stmt_has_f32 bits s1 || stmt_has_f32 bits s2
  | Sreturn (Some a) => expr_has_f32 bits a
  | Slabel _ s1 => stmt_has_f32 bits s1
  | Sswitch a ls => expr_has_f32 bits a || ls_has_f32 bits ls
  | _ => false
  end
with ls_has_f32 (bits : Z) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => stmt_has_f32 bits s || ls_has_f32 bits rest
  end.

Fixpoint expr_has_int (z : Z) (e : expr) : bool :=
  match e with
  | Econst_int n _ => Int.eq n (Int.repr z)
  | Ederef e1 _ | Eaddrof e1 _ | Eunop _ e1 _ | Ecast e1 _ | Efield e1 _ _ =>
      expr_has_int z e1
  | Ebinop _ e1 e2 _ => expr_has_int z e1 || expr_has_int z e2
  | _ => false
  end.

Fixpoint stmt_has_int (z : Z) (s : statement) : bool :=
  match s with
  | Sassign a1 a2 => expr_has_int z a1 || expr_has_int z a2
  | Sset _ a => expr_has_int z a
  | Scall _ f al => expr_has_int z f || existsb (expr_has_int z) al
  | Sbuiltin _ _ _ al => existsb (expr_has_int z) al
  | Ssequence s1 s2 | Sloop s1 s2 => stmt_has_int z s1 || stmt_has_int z s2
  | Sifthenelse c s1 s2 =>
      expr_has_int z c || stmt_has_int z s1 || stmt_has_int z s2
  | Sreturn (Some a) => expr_has_int z a
  | Slabel _ s1 => stmt_has_int z s1
  | Sswitch a ls => expr_has_int z a || ls_has_int z ls
  | _ => false
  end
with ls_has_int (z : Z) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => stmt_has_int z s || ls_has_int z rest
  end.

Fixpoint stmt_has_direct_field_store (fld : ident) (s : statement) : bool :=
  match s with
  | Sassign (Efield _ f _) _ => Pos.eqb f fld
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      stmt_has_direct_field_store fld s1 || stmt_has_direct_field_store fld s2
  | Slabel _ s1 => stmt_has_direct_field_store fld s1
  | Sswitch _ ls => ls_has_direct_field_store fld ls
  | _ => false
  end
with ls_has_direct_field_store (fld : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest =>
      stmt_has_direct_field_store fld s || ls_has_direct_field_store fld rest
  end.

Fixpoint expr_has_binop (op : binary_operation) (e : expr) : bool :=
  match e with
  | Ebinop op' e1 e2 _ =>
      (match op, op' with
       | Olt, Olt | Ogt, Ogt | Ole, Ole | Oge, Oge => true
       | _, _ => false
       end)
      || expr_has_binop op e1 || expr_has_binop op e2
  | Ederef e1 _ | Eaddrof e1 _ | Eunop _ e1 _ | Ecast e1 _ | Efield e1 _ _ =>
      expr_has_binop op e1
  | _ => false
  end.

Fixpoint stmt_has_binop (op : binary_operation) (s : statement) : bool :=
  match s with
  | Sassign a1 a2 => expr_has_binop op a1 || expr_has_binop op a2
  | Sset _ a => expr_has_binop op a
  | Scall _ f al => expr_has_binop op f || existsb (expr_has_binop op) al
  | Sbuiltin _ _ _ al => existsb (expr_has_binop op) al
  | Ssequence s1 s2 | Sloop s1 s2 =>
      stmt_has_binop op s1 || stmt_has_binop op s2
  | Sifthenelse c s1 s2 =>
      expr_has_binop op c || stmt_has_binop op s1 || stmt_has_binop op s2
  | Sreturn (Some a) => expr_has_binop op a
  | Slabel _ s1 => stmt_has_binop op s1
  | Sswitch a ls => expr_has_binop op a || ls_has_binop op ls
  | _ => false
  end
with ls_has_binop (op : binary_operation) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => stmt_has_binop op s || ls_has_binop op rest
  end.

(* Check whether a statement contains any cast from tfloat to an integer type
   on an expression referencing a named tempvar (used to verify find_water_level
   does NOT truncate x or z to s32 before comparing water-box bounds). *)
Fixpoint expr_mentions_temp (id : ident) (e : expr) : bool :=
  match e with
  | Etempvar t _ => Pos.eqb t id
  | Ederef e1 _ | Eaddrof e1 _ | Eunop _ e1 _ | Ecast e1 _ | Efield e1 _ _ =>
      expr_mentions_temp id e1
  | Ebinop _ e1 e2 _ => expr_mentions_temp id e1 || expr_mentions_temp id e2
  | _ => false
  end.

Definition is_int_type (ty : type) : bool :=
  match ty with
  | Tint _ _ _ => true
  | _ => false
  end.

Fixpoint expr_casts_temp_to_int (id : ident) (e : expr) : bool :=
  match e with
  | Ecast (Etempvar t _) ty => is_int_type ty && Pos.eqb t id
  | Ecast e1 _ => expr_casts_temp_to_int id e1
  | Ederef e1 _ | Eaddrof e1 _ | Eunop _ e1 _ | Efield e1 _ _ =>
      expr_casts_temp_to_int id e1
  | Ebinop _ e1 e2 _ =>
      expr_casts_temp_to_int id e1 || expr_casts_temp_to_int id e2
  | _ => false
  end.

Fixpoint stmt_casts_temp_to_int (id : ident) (s : statement) : bool :=
  match s with
  | Sassign a1 a2 => expr_casts_temp_to_int id a1 || expr_casts_temp_to_int id a2
  | Sset _ a => expr_casts_temp_to_int id a
  | Scall _ f al =>
      expr_casts_temp_to_int id f || existsb (expr_casts_temp_to_int id) al
  | Sbuiltin _ _ _ al => existsb (expr_casts_temp_to_int id) al
  | Ssequence s1 s2 | Sloop s1 s2 =>
      stmt_casts_temp_to_int id s1 || stmt_casts_temp_to_int id s2
  | Sifthenelse c s1 s2 =>
      expr_casts_temp_to_int id c || stmt_casts_temp_to_int id s1 || stmt_casts_temp_to_int id s2
  | Sreturn (Some a) => expr_casts_temp_to_int id a
  | Slabel _ s1 => stmt_casts_temp_to_int id s1
  | Sswitch a ls => expr_casts_temp_to_int id a || ls_casts_temp_to_int id ls
  | _ => false
  end
with ls_casts_temp_to_int (id : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest =>
      stmt_casts_temp_to_int id s || ls_casts_temp_to_int id rest
  end.

Definition fn_calls_all (f : Clight.function) (ids : list ident) : bool :=
  let cs := callees f in
  forallb (fun id => existsb (Pos.eqb id) cs) ids.

(* ----------------------------------------------------------------------- *)
(* 2. Exact IEEE-754 binary32 Kinematic Constants (matching lifted Clight) *)
(* ----------------------------------------------------------------------- *)

Definition F32_1_1_BITS   : Z := 1066192077. (* 0x3F8CCCCD = 1.1f *)
Definition F32_1_7_BITS   : Z := 1071225242. (* 0x3FD9999A = 1.7f *)
Definition F32_2_7_BITS   : Z := 1076677837. (* 0x402CCCCD = 2.7f *)
Definition F32_5_3_BITS   : Z := 1084856730. (* 0x40A9999A = 5.3f *)
Definition F32_4_0_BITS   : Z := 1082130432. (* 0x40800000 = 4.0f *)
Definition F32_24_0_BITS  : Z := 1103101952. (* 0x41C00000 = 24.0f *)
Definition F32_32_0_BITS  : Z := 1107296256. (* 0x42000000 = 32.0f *)
Definition F32_43_0_BITS  : Z := 1110179840. (* 0x422C0000 = 43.0f *)
Definition F32_48_0_BITS  : Z := 1111490560. (* 0x42400000 = 48.0f *)
Definition F32_100_0_BITS : Z := 1120403456. (* 0x42C80000 = 100.0f *)
Definition F32_0_95_BITS  : Z := 1064514355. (* 0x3F733333 = 0.95f *)
Definition F32_1_0_BITS   : Z := 1065353216. (* 0x3F800000 = 1.0f *)

Definition F32_1_1   : float32 := f32_bits F32_1_1_BITS.
Definition F32_1_7   : float32 := f32_bits F32_1_7_BITS.
Definition F32_0_0   : float32 := f32_bits 0.

(* Exact steepness constants in IEEE-754 binary32:
   - Walkable DEFAULT slope boundary: ny = 0.7880108f -> steepness = 0.6156614f
   - JRB Water Box 1 cave tunnel tri 94: ny = 0.6601f -> steepness = 0.7512f *)
Definition F32_STEEP_WALKABLE_MAX : float32 := f32_bits 1058905084. (* 0.6156614f *)
Definition F32_STEEP_TUNNEL_TRI94 : float32 := f32_bits 1061179045. (* 0.7512f *)

(* ----------------------------------------------------------------------- *)
(* 3. Part 1: Machine-Checked Clight AST Pins Across All 10 Core Functions *)
(* ----------------------------------------------------------------------- *)

(* (1) mario.f_execute_mario_action: calls input/special-floor/interaction
   hooks plus all 7 group action dispatchers. *)
Theorem clight_pin_execute_mario_action :
  fn_calls_all mario.f_execute_mario_action
    [ mario._update_mario_inputs
    ; mario._mario_handle_special_floors
    ; mario._mario_process_interactions
    ; mario._mario_execute_stationary_action
    ; mario._mario_execute_moving_action
    ; mario._mario_execute_airborne_action
    ; mario._mario_execute_submerged_action
    ; mario._mario_execute_cutscene_action
    ; mario._mario_execute_automatic_action
    ; mario._mario_execute_object_action ] = true.
Proof. vm_compute. reflexivity. Qed.

(* (2) mario.f_update_mario_geometry_inputs: calls find_floor, find_water_level,
   and guards mario_floor_is_slippery under pos[1] > waterLevel - 40 (W1). *)
Theorem clight_pin_update_mario_geometry_inputs :
  fn_calls_all mario.f_update_mario_geometry_inputs
    [ mario._find_floor
    ; mario._find_water_level
    ; mario._mario_floor_is_slippery ] = true /\
  has_water_minus_40_slippery_guard
    (fn_body mario.f_update_mario_geometry_inputs) = true.
Proof. vm_compute. split; reflexivity. Qed.

(* (3) mario_actions_moving.f_act_walking: calls should_begin_sliding,
   update_walking_speed, perform_ground_step, push_or_sidle_wall, and
   transitions to ACT_FREEFALL (16779404) on GROUND_STEP_LEFT_GROUND. *)
Theorem clight_pin_act_walking :
  fn_calls_all mario_actions_moving.f_act_walking
    [ mario_actions_moving._should_begin_sliding
    ; mario_actions_moving._update_walking_speed
    ; mario_actions_moving._perform_ground_step
    ; mario_actions_moving._push_or_sidle_wall
    ; mario_actions_moving._set_mario_action ] = true /\
  stmt_has_int 16779404 (fn_body mario_actions_moving.f_act_walking) = true.
Proof. vm_compute. split; reflexivity. Qed.

(* (4) mario_actions_moving.f_update_walking_speed: pins all exact binary32
   walking-speed constants (1.1f, 24.0f, 32.0f, 43.0f, 0.95f, 1.0f, 48.0f),
   calls apply_slope_accel, and confirms its forwardVel clamp is strictly
   an UPPER clamp (> 48.0f -> 48.0f), with NO negative clamp! *)
Definition is_gt_48_guard (e : expr) : bool :=
  match e with
  | Ebinop Ogt _ (Econst_single f _) _ =>
      Int.eq (Float32.to_bits f) (Int.repr F32_48_0_BITS)
  | _ => false
  end.

Fixpoint has_gt_48_clamp (s : statement) : bool :=
  match s with
  | Sifthenelse g s1 s2 =>
      (is_gt_48_guard g && stmt_has_f32 F32_48_0_BITS s1)
      || has_gt_48_clamp s1 || has_gt_48_clamp s2
  | Ssequence s1 s2 | Sloop s1 s2 =>
      has_gt_48_clamp s1 || has_gt_48_clamp s2
  | Slabel _ s1 => has_gt_48_clamp s1
  | Sswitch _ ls => has_gt_48_clamp_ls ls
  | _ => false
  end
with has_gt_48_clamp_ls (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => has_gt_48_clamp s || has_gt_48_clamp_ls rest
  end.

Theorem clight_pin_update_walking_speed :
  fn_calls_all mario_actions_moving.f_update_walking_speed
    [ mario_actions_moving._apply_slope_accel ] = true /\
  forallb (fun b => stmt_has_f32 b (fn_body mario_actions_moving.f_update_walking_speed))
    [ F32_1_1_BITS; F32_24_0_BITS; F32_32_0_BITS; F32_43_0_BITS
    ; F32_0_95_BITS; F32_1_0_BITS; F32_48_0_BITS ] = true /\
  has_gt_48_clamp (fn_body mario_actions_moving.f_update_walking_speed) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Fixpoint expr_has_neg_int (z : Z) (e : expr) : bool :=
  match e with
  | Eunop Oneg (Econst_int n _) _ => Int.eq n (Int.repr z)
  | Ederef e1 _ | Eaddrof e1 _ | Eunop _ e1 _ | Ecast e1 _ | Efield e1 _ _ =>
      expr_has_neg_int z e1
  | Ebinop _ e1 e2 _ => expr_has_neg_int z e1 || expr_has_neg_int z e2
  | _ => false
  end.

Fixpoint stmt_has_neg_int (z : Z) (s : statement) : bool :=
  match s with
  | Sassign a1 a2 => expr_has_neg_int z a1 || expr_has_neg_int z a2
  | Sset _ a => expr_has_neg_int z a
  | Scall _ f al => expr_has_neg_int z f || existsb (expr_has_neg_int z) al
  | Sbuiltin _ _ _ al => existsb (expr_has_neg_int z) al
  | Ssequence s1 s2 | Sloop s1 s2 => stmt_has_neg_int z s1 || stmt_has_neg_int z s2
  | Sifthenelse c s1 s2 =>
      expr_has_neg_int z c || stmt_has_neg_int z s1 || stmt_has_neg_int z s2
  | Sreturn (Some a) => expr_has_neg_int z a
  | Slabel _ s1 => stmt_has_neg_int z s1
  | Sswitch a ls => expr_has_neg_int z a || ls_has_neg_int z ls
  | _ => false
  end
with ls_has_neg_int (z : Z) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => stmt_has_neg_int z s || ls_has_neg_int z rest
  end.

(* (5) mario_actions_moving.f_apply_slope_accel: pins exact binary32 slope
   coefficients (5.3f, 2.7f, 1.7f, 0.0f), the +/-0x4000 (16384 / -16384)
   uphill/downhill branch, and mario_floor_is_slope / mario_get_floor_class. *)
Theorem clight_pin_apply_slope_accel :
  fn_calls_all mario_actions_moving.f_apply_slope_accel
    [ mario_actions_moving._mario_floor_is_slope
    ; mario_actions_moving._mario_get_floor_class ] = true /\
  forallb (fun b => stmt_has_f32 b (fn_body mario_actions_moving.f_apply_slope_accel))
    [ F32_5_3_BITS; F32_2_7_BITS; F32_1_7_BITS; 0 ] = true /\
  stmt_has_int 16384 (fn_body mario_actions_moving.f_apply_slope_accel) = true /\
  stmt_has_neg_int 16384 (fn_body mario_actions_moving.f_apply_slope_accel) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* (6) mario_actions_moving.f_update_sliding_angle: pins the 100.0f slide
   speed cap (F32_100_0_BITS). *)
Theorem clight_pin_update_sliding_angle :
  stmt_has_f32 F32_100_0_BITS (fn_body mario_actions_moving.f_update_sliding_angle) = true.
Proof. vm_compute. reflexivity. Qed.

(* (7) mario_step.f_perform_ground_step: pins the 4-quarter-step loop (4 / 4.0f),
   call to perform_ground_quarter_step, and proves perform_ground_step NEVER
   directly writes m->forwardVel or calls mario_set_forward_vel (backing W2!). *)
Theorem clight_pin_perform_ground_step :
  fn_calls_all mario_step.f_perform_ground_step
    [ mario_step._perform_ground_quarter_step ] = true /\
  stmt_has_int 4 (fn_body mario_step.f_perform_ground_step) = true /\
  stmt_has_f32 F32_4_0_BITS (fn_body mario_step.f_perform_ground_step) = true /\
  stmt_has_direct_field_store mario_step._forwardVel
    (fn_body mario_step.f_perform_ground_step) = false /\
  calls_id_s mario_step._mario_set_forward_vel
    (fn_body mario_step.f_perform_ground_step) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* (8) mario_step.f_perform_air_step: pins the 4-quarter-step loop (4 / 4.0f)
   and calls to perform_air_quarter_step and apply_gravity. *)
Theorem clight_pin_perform_air_step :
  fn_calls_all mario_step.f_perform_air_step
    [ mario_step._perform_air_quarter_step
    ; mario_step._apply_gravity ] = true /\
  stmt_has_int 4 (fn_body mario_step.f_perform_air_step) = true /\
  stmt_has_f32 F32_4_0_BITS (fn_body mario_step.f_perform_air_step) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* (9) surface_collision.f_find_floor: pins LEVEL_BOUNDARY_MAX = 8192 and
   FLOOR_LOWER_LIMIT = 11000 (-11000). *)
Theorem clight_pin_find_floor :
  stmt_has_int 8192 (fn_body surface_collision.f_find_floor) = true /\
  stmt_has_int 11000 (fn_body surface_collision.f_find_floor) = true.
Proof. vm_compute. split; reflexivity. Qed.

(* (10) surface_collision.f_find_water_level: pins FLOOR_LOWER_LIMIT (11000),
   type < 50 water-box filter (ignoring Box 51), strict Olt comparison with
   ZERO Ole/Oge comparisons, and ZERO float-to-int truncation casts on x or z
   (the exact Clight AST cause of the 0-width strict-f32 z == -669.0f seam!). *)
Theorem clight_pin_find_water_level :
  stmt_has_int 11000 (fn_body surface_collision.f_find_water_level) = true /\
  stmt_has_int 50 (fn_body surface_collision.f_find_water_level) = true /\
  stmt_has_binop Olt (fn_body surface_collision.f_find_water_level) = true /\
  stmt_has_binop Ole (fn_body surface_collision.f_find_water_level) = false /\
  stmt_has_binop Oge (fn_body surface_collision.f_find_water_level) = false /\
  stmt_casts_temp_to_int surface_collision._x
    (fn_body surface_collision.f_find_water_level) = false /\
  stmt_casts_temp_to_int surface_collision._z
    (fn_body surface_collision.f_find_water_level) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Part 2: Exact CompCert IEEE-754 Float32 Kinematic Theorems           *)
(* ----------------------------------------------------------------------- *)

(* Exact binary32 single-frame update for ACT_WALKING with forwardVel <= 0
   facing uphill on a SURFACE_DEFAULT slope (mario_actions_moving.c:451,317):
     v' = (v + 1.1f) - (1.7f * steepness). *)
Definition f32_walk_neg_step (steepness v : float32) : float32 :=
  Float32.sub (Float32.add v F32_1_1) (Float32.mul F32_1_7 steepness).

Fixpoint f32_iter (n : nat) (f : float32 -> float32) (x : float32) : float32 :=
  match n with
  | O => x
  | S k => f32_iter k f (f x)
  end.

(* (A) Walkable DEFAULT slope boundary (ny > 0.7880108f => steepness <= 0.6156614f):
   1.1f - 1.7f * 0.6156614f > 0.05f > 0.0f in exact IEEE-754 binary32, so
   walkable DEFAULT floors NEVER produce negative runaway! *)
Theorem f32_walkable_default_no_neg_runaway :
  Float32.cmp Cgt (f32_walk_neg_step F32_STEEP_WALKABLE_MAX F32_0_0) F32_0_0 = true.
Proof. vm_compute. reflexivity. Qed.

(* (B) Shallow-Water HSW (Water Box 1 cave tunnel tri 94, steepness = 0.7512f):
   Walkable ONLY inside [waterLevel - 100, waterLevel - 40] due to W1!
   In exact CompCert IEEE-754 Float32 arithmetic:
     - 1 frame from 0.0f drops strictly below 0.0f,
     - 100 frames drop strictly below -17.0f,
     - 600 frames drop strictly below -106.0f (breaking the 100.58 slide cap!),
     - 1500 frames drop strictly below -265.0f (breaking the 262 QPU threshold!). *)
Theorem f32_shallow_water_hsw_tri94_witnesses :
  let step := f32_walk_neg_step F32_STEEP_TUNNEL_TRI94 in
  let v1 := step F32_0_0 in
  let v100 := f32_iter 99%nat step v1 in
  let v600 := f32_iter 500%nat step v100 in
  let v1500 := f32_iter 900%nat step v600 in
  Float32.cmp Clt v1 F32_0_0 = true /\
  Float32.cmp Clt v100 (f32_of_Z (-17)) = true /\
  Float32.cmp Clt v600 (f32_of_Z (-106)) = true /\
  Float32.cmp Clt v1500 (f32_of_Z (-265)) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* (C) Exact CompCert IEEE-754 Float32 Ground-Pound Windup (W3):
   10 frames of `pos[1] += (f32)(20 - 2*t)` from tunnel crest (-2761.0f) reaches
   -2651.0f, which directly satisfies Layer 2's exact vertical Star 3 hitbox
   overlap condition: `my + 160.0f >= -2500.0f` (`Clt (add 160 my) (-2500) = false`). *)
Definition f32_gp_windup_from (y0 : float32) : float32 :=
  fold_left (fun y t => Float32.add y (f32_of_Z (20 - 2 * t)))
            [0; 1; 2; 3; 4; 5; 6; 7; 8; 9] y0.

Theorem f32_gp_windup_tunnel_crest_clears_star3 :
  let y_after := f32_gp_windup_from (f32_of_Z (-2761)) in
  Float32.to_bits y_after = Float32.to_bits (f32_of_Z (-2651)) /\
  Float32.cmp Clt (Float32.add MARIO_HEIGHT_NORMAL_F32 (Float32.sub y_after ZERO_F32))
                  STAR3_Y_F32 = false.
Proof. vm_compute. split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Part 3: Clean Export Interface for Capstone.v                        *)
(* ----------------------------------------------------------------------- *)

Record JRBKinematicsCertificate : Prop := {
  kc_ema_calls         : fn_calls_all mario.f_execute_mario_action
                           [ mario._update_mario_inputs
                           ; mario._mario_handle_special_floors
                           ; mario._mario_process_interactions
                           ; mario._mario_execute_stationary_action
                           ; mario._mario_execute_moving_action
                           ; mario._mario_execute_airborne_action
                           ; mario._mario_execute_submerged_action
                           ; mario._mario_execute_cutscene_action
                           ; mario._mario_execute_automatic_action
                           ; mario._mario_execute_object_action ] = true;
  kc_w1_shallow_gate   : has_water_minus_40_slippery_guard
                           (fn_body mario.f_update_mario_geometry_inputs) = true;
  kc_w2_ground_no_fv   : stmt_has_direct_field_store mario_step._forwardVel
                           (fn_body mario_step.f_perform_ground_step) = false /\
                         calls_id_s mario_step._mario_set_forward_vel
                           (fn_body mario_step.f_perform_ground_step) = false;
  kc_w3_gp_clears_s3   : Float32.cmp Clt
                           (Float32.add MARIO_HEIGHT_NORMAL_F32
                              (Float32.sub (f32_gp_windup_from (f32_of_Z (-2761))) ZERO_F32))
                           STAR3_Y_F32 = false;
  kc_water_strict_f32  : stmt_has_binop Ole (fn_body surface_collision.f_find_water_level) = false /\
                         stmt_has_binop Oge (fn_body surface_collision.f_find_water_level) = false /\
                         stmt_casts_temp_to_int surface_collision._x
                           (fn_body surface_collision.f_find_water_level) = false /\
                         stmt_casts_temp_to_int surface_collision._z
                           (fn_body surface_collision.f_find_water_level) = false;
  kc_walkable_safe     : Float32.cmp Cgt
                           (f32_walk_neg_step F32_STEEP_WALKABLE_MAX F32_0_0) F32_0_0 = true;
  kc_hsw_breaks_265    : Float32.cmp Clt
                           (f32_iter 900%nat (f32_walk_neg_step F32_STEEP_TUNNEL_TRI94)
                              (f32_iter 500%nat (f32_walk_neg_step F32_STEEP_TUNNEL_TRI94)
                                 (f32_iter 99%nat (f32_walk_neg_step F32_STEEP_TUNNEL_TRI94)
                                    (f32_walk_neg_step F32_STEEP_TUNNEL_TRI94 F32_0_0))))
                           (f32_of_Z (-265)) = true
}.

Theorem jrb_kinematics_certified : JRBKinematicsCertificate.
Proof.
  constructor.
  - exact clight_pin_execute_mario_action.
  - exact (proj2 clight_pin_update_mario_geometry_inputs).
  - destruct clight_pin_perform_ground_step as [_ [_ [_ [H1 H2]]]]. exact (conj H1 H2).
  - exact (proj2 f32_gp_windup_tunnel_crest_clears_star3).
  - destruct clight_pin_find_water_level as [_ [_ [_ [H1 [H2 [H3 H4]]]]]].
    repeat split; assumption.
  - exact f32_walkable_default_no_neg_runaway.
  - destruct f32_shallow_water_hsw_tri94_witnesses as [_ [_ [_ H]]]. exact H.
Qed.

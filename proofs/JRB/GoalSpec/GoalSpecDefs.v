(* GoalSpecDefs.v -- Backward Layer 1-2 Goal Specification definitions over
 * CompCert Clight ASTs for Jolly Roger Bay (JRB) Star 3 ("Treasure of the Ocean Cave").
 *
 * All constants, struct field identifiers, and function definitions are pinned
 * directly against the clightgen'd ASTs:
 *   - SM64.Generated.save_file
 *   - SM64.Generated.interaction
 *   - SM64.Generated.object_collision
 *)

From Coq Require Import ZArith List Bool Lia.
Import ListNotations.
From compcert Require Import Coqlib AST Integers Floats Values Memory Globalenvs Ctypes Cop Clight.
From SM64.Generated Require save_file interaction object_collision.

Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* 1. Exact SM64 JRB Star 3 constants                                 *)
(* ------------------------------------------------------------------ *)

(** `COURSE_JRB = 3` (`include/course_table.h`); `courseIndex = gCurrCourseNum - 1 = 2`. *)
Definition COURSE_JRB : Z := 3.
Definition COURSE_JRB_IDX : Z := 2.

(** Star 3 ("Treasure of the Ocean Cave") has `BPARAM1(0x02)` -> `starIndex = 2`,
    `starFlag = 1 << 2 = 4`. *)
Definition JRB_STAR3_INDEX : Z := 2.
Definition JRB_STAR3_FLAG : Z := 4.

(** Interaction flags (`include/sm64.h`, `src/game/interaction.h`). *)
Definition INTERACT_STAR_OR_KEY : Z := 4096.      (* 0x00001000 *)
Definition INT_SUBTYPE_GRAND_STAR : Z := 2048.    (* 0x00000800 *)
Definition MARIO_ALIVE_HEALTH_MIN : Z := 256.     (* 0x0100 *)

(** `Object.rawData` word indices (`include/object_fields.h`). *)
Definition O_POS_X_IDX : Z := 6.
Definition O_POS_Y_IDX : Z := 7.
Definition O_POS_Z_IDX : Z := 8.
Definition O_BHV_PARAMS_IDX : Z := 49.
Definition O_INTERACT_TYPE_IDX : Z := 64.
Definition O_INTERACTION_SUBTYPE_IDX : Z := 66.
Definition O_INTANGIBLE_TIMER_IDX : Z := 68.

(* ------------------------------------------------------------------ *)
(* 2. Exact IEEE-754 binary32 constants for Star 3 & Mario hitboxes   *)
(* ------------------------------------------------------------------ *)

Definition f32_of_Z (z : Z) : float32 := Float32.of_int (Int.repr z).

Definition STAR3_X_F32 : float32 := f32_of_Z (-1800).
Definition STAR3_Y_F32 : float32 := f32_of_Z (-2500).
Definition STAR3_Z_F32 : float32 := f32_of_Z (-1700).
Definition STAR3_RADIUS_F32 : float32 := f32_of_Z 80.
Definition STAR3_HEIGHT_F32 : float32 := f32_of_Z 50.
Definition ZERO_F32 : float32 := f32_of_Z 0.

Definition MARIO_RADIUS_F32 : float32 := f32_of_Z 37.
Definition MARIO_HEIGHT_NORMAL_F32 : float32 := f32_of_Z 160.
Definition MARIO_HEIGHT_SHORT_F32 : float32 := f32_of_Z 100.

Definition COMBINED_RADIUS_F32 : float32 := Float32.add MARIO_RADIUS_F32 STAR3_RADIUS_F32.
Definition STAR3_TOP_Y_F32 : float32 := Float32.add STAR3_HEIGHT_F32 STAR3_Y_F32.
Definition STAR3_MIN_MARIO_Y_NORMAL_F32 : float32 := f32_of_Z (-2660).
Definition STAR3_MAX_MARIO_Y_F32 : float32 := f32_of_Z (-2450).

(* ------------------------------------------------------------------ *)
(* 3. CompCert Mem.mem predicates for Goal Spec & Object Hitboxes     *)
(* ------------------------------------------------------------------ *)

(** Exact float32 hitbox state of an `Object` in CompCert memory. *)
Record ObjHitboxState : Type := mkObjHitboxState {
  oh_posX : float32;
  oh_posY : float32;
  oh_posZ : float32;
  oh_radius : float32;
  oh_height : float32;
  oh_downOffset : float32
}.

(** Exact IEEE-754 float32 overlap predicate matching `detect_object_hitbox_overlap`
    (`object_collision.c:25-57`, `object_collision.v:362-535`).
    Here `dist` is the float32 result returned by `sqrtf(dx*dx + dz*dz)`. *)
Definition clight_hitbox_overlap_cond (a b : ObjHitboxState) (dist : float32) : Prop :=
  let aBot := Float32.sub a.(oh_posY) a.(oh_downOffset) in
  let bBot := Float32.sub b.(oh_posY) b.(oh_downOffset) in
  let aTop := Float32.add a.(oh_height) aBot in
  let bTop := Float32.add b.(oh_height) bBot in
  let rSum := Float32.add a.(oh_radius) b.(oh_radius) in
  Float32.cmp Cgt rSum dist = true /\
  Float32.cmp Cgt aBot bTop = false /\
  Float32.cmp Clt aTop bBot = false.

(** JRB Star 3 fixed hitbox state once tangible (`oAction == 3`). *)
Definition star3_fixed_hitbox : ObjHitboxState := {|
  oh_posX := STAR3_X_F32;
  oh_posY := STAR3_Y_F32;
  oh_posZ := STAR3_Z_F32;
  oh_radius := STAR3_RADIUS_F32;
  oh_height := STAR3_HEIGHT_F32;
  oh_downOffset := ZERO_F32
|}.

(** Synced `gMarioObject` hitbox invariant (`mario.c:1649-1653`, `behavior_data.c:3511`). *)
Definition mario_hitbox_synced (a : ObjHitboxState) (mx my mz : float32) : Prop :=
  a.(oh_posX) = mx /\
  a.(oh_posY) = my /\
  a.(oh_posZ) = mz /\
  a.(oh_radius) = MARIO_RADIUS_F32 /\
  (a.(oh_height) = MARIO_HEIGHT_NORMAL_F32 \/ a.(oh_height) = MARIO_HEIGHT_SHORT_F32) /\
  a.(oh_downOffset) = ZERO_F32.

(** JRB Star 3 bit (`1 << 2 = 4`) set in a `courseStars[COURSE_JRB_IDX]` byte. *)
Definition jrb_star3_bit_set (courseStarsByte : int) : Prop :=
  Int.and courseStarsByte (Int.repr JRB_STAR3_FLAG) <> Int.zero.

(* ------------------------------------------------------------------ *)
(* 4. AST structural sanity pins (discharged by reflexivity)          *)
(* ------------------------------------------------------------------ *)

Lemma save_file_set_star_flags_params_ok :
  length (fn_params save_file.f_save_file_set_star_flags) = 3%nat.
Proof. reflexivity. Qed.

Lemma save_file_collect_star_or_key_params_ok :
  length (fn_params save_file.f_save_file_collect_star_or_key) = 2%nat.
Proof. reflexivity. Qed.

Lemma interact_star_or_key_params_ok :
  length (fn_params interaction.f_interact_star_or_key) = 3%nat.
Proof. reflexivity. Qed.

Lemma detect_object_hitbox_overlap_params_ok :
  length (fn_params object_collision.f_detect_object_hitbox_overlap) = 2%nat.
Proof. reflexivity. Qed.

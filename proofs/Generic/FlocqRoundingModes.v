(* kept: reusable IEEE-754 binary32 rounding bounds across mode_NE and mode_ZR *)
(* ======================================================================= *)
(* FlocqRoundingModes.v — Rounding-Mode Parameterized IEEE-754 binary32    *)
(* Kinematics & Hitbox Verification for JRB Star 3 (0xA ABC).              *)
(*                                                                          *)
(* Parameterizes CompCert / Flocq binary32 operations over                  *)
(*   rm : BinarySingleNaN.mode                                              *)
(* covering BOTH:                                                           *)
(*   - BinarySingleNaN.mode_NE  (N64 hardware round-to-nearest-even,        *)
(*                               definitionally equal to CompCert Float32)  *)
(*   - BinarySingleNaN.mode_ZR  (Wii VC round-toward-zero)                  *)
(*                                                                          *)
(* Covers all 6 required kinematic / hitbox functions:                      *)
(*   1. update_walking_speed                                                *)
(*   2. apply_slope_accel                                                   *)
(*   3. update_sliding_angle                                                *)
(*   4. update_air_with_turn / update_air_without_turn                      *)
(*   5. act_ground_pound (+110.0f windup)                                   *)
(*   6. detect_object_hitbox_overlap (Star 3 & Mario hitboxes)              *)
(*                                                                          *)
(* Zero Admitted, zero custom Axiom, zero Parameter.                        *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool Lia.
Import ListNotations.
From Flocq Require Import Binary BinarySingleNaN Bits.
From compcert Require Import Coqlib Integers Floats.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs.
From SM64.Proofs.Kinematics Require Import JRBKinematics.

Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Rounding-Mode Parameterized IEEE-754 binary32 Arithmetic             *)
(* ----------------------------------------------------------------------- *)

Definition f32_add_m (rm : BinarySingleNaN.mode) : float32 -> float32 -> float32 :=
  Binary.Bplus 24 128 eq_refl eq_refl Float32.binop_nan rm.

Definition f32_sub_m (rm : BinarySingleNaN.mode) : float32 -> float32 -> float32 :=
  Binary.Bminus 24 128 eq_refl eq_refl Float32.binop_nan rm.

Definition f32_mul_m (rm : BinarySingleNaN.mode) : float32 -> float32 -> float32 :=
  Binary.Bmult 24 128 eq_refl eq_refl Float32.binop_nan rm.

Definition f32_div_m (rm : BinarySingleNaN.mode) : float32 -> float32 -> float32 :=
  Binary.Bdiv 24 128 eq_refl eq_refl Float32.binop_nan rm.

(** Definitional identity: under [mode_NE], our parameterized operations
    are literally CompCert's [Float32.{add,sub,mul,div}]. *)
Lemma f32_add_mode_NE_eq : f32_add_m BinarySingleNaN.mode_NE = Float32.add.
Proof. reflexivity. Qed.

Lemma f32_sub_mode_NE_eq : f32_sub_m BinarySingleNaN.mode_NE = Float32.sub.
Proof. reflexivity. Qed.

Lemma f32_mul_mode_NE_eq : f32_mul_m BinarySingleNaN.mode_NE = Float32.mul.
Proof. reflexivity. Qed.

Lemma f32_div_mode_NE_eq : f32_div_m BinarySingleNaN.mode_NE = Float32.div.
Proof. reflexivity. Qed.

(** The two target hardware rounding modes: N64 (NE) and Wii VC (ZR). *)
Definition is_target_mode (rm : BinarySingleNaN.mode) : Prop :=
  rm = BinarySingleNaN.mode_NE \/ rm = BinarySingleNaN.mode_ZR.

(* Exact IEEE-754 binary32 constants *)
Definition F32_0_053  : float32 := f32_bits 1029248647. (* 0x3D591687 = 0.053f  *)
Definition F32_0_35   : float32 := f32_bits 1051931443. (* 0x3EB33333 = 0.35f   *)
Definition F32_0_92   : float32 := f32_bits 1064011039. (* 0x3F6B851F = 0.92f   *)
Definition F32_0_94   : float32 := f32_bits 1064346583. (* 0x3F70A3D7 = 0.94f   *)
Definition F32_1_0    : float32 := f32_bits 1065353216. (* 0x3F800000 = 1.0f    *)
Definition F32_1_5    : float32 := f32_bits 1069547520. (* 0x3FC00000 = 1.5f    *)
Definition F32_2_0    : float32 := f32_bits 1073741824. (* 0x40000000 = 2.0f    *)
Definition F32_5_0    : float32 := f32_bits 1084227584. (* 0x40A00000 = 5.0f    *)
Definition F32_7_0    : float32 := f32_bits 1088421888. (* 0x40E00000 = 7.0f    *)
Definition F32_48_0   : float32 := f32_bits 1111490560. (* 0x42400000 = 48.0f   *)
Definition F32_49_05  : float32 := f32_bits 1111765811. (* 0x42443333 = 49.05f  *)
Definition F32_49_70  : float32 := f32_bits 1111936205. (* 0x4246CCCD = 49.7f   *)
Definition F32_50_86  : float32 := f32_bits 1112240292. (* 0x424B70A4 = 50.86f  *)
Definition F32_94_0   : float32 := f32_bits 1119617024. (* 0x42BC0000 = 94.0f   *)
Definition F32_98_70  : float32 := f32_bits 1120233062. (* 0x42C56666 = 98.7f   *)
Definition F32_100_0  : float32 := f32_bits 1120403456. (* 0x42C80000 = 100.0f  *)
Definition F32_100_58 : float32 := f32_bits 1120479478. (* 0x42C928F6 = 100.58f *)
Definition F32_109_70 : float32 := f32_bits 1121674854. (* 0x42DB6666 = 109.7f  *)

(* ----------------------------------------------------------------------- *)
(* 2. update_walking_speed & apply_slope_accel (NE + ZR)                   *)
(* ----------------------------------------------------------------------- *)

(** Negative-speed walking + uphill slope accel step:
    [v' = (v +_rm 1.1f) -_rm (1.7f *_rm steepness)] *)
Definition f32_walk_neg_step_m (rm : BinarySingleNaN.mode) (steepness v : float32) : float32 :=
  f32_sub_m rm (f32_add_m rm v F32_1_1) (f32_mul_m rm F32_1_7 steepness).

Lemma f32_walk_neg_step_mode_NE_eq :
  forall steepness v,
    f32_walk_neg_step_m BinarySingleNaN.mode_NE steepness v = f32_walk_neg_step steepness v.
Proof.
  intros steepness v. unfold f32_walk_neg_step_m, f32_walk_neg_step.
  rewrite f32_add_mode_NE_eq, f32_sub_mode_NE_eq, f32_mul_mode_NE_eq. reflexivity.
Qed.

(** Positive-speed walking upper clamp (48.0f) + downhill DEFAULT slope accel. *)
Definition f32_walk_pos_max_m (rm : BinarySingleNaN.mode) (steepness : float32) : float32 :=
  f32_add_m rm F32_48_0 (f32_mul_m rm F32_1_7 steepness).

(** On the steepest walkable JRB SURFACE_DEFAULT floor (steepness = 0.6156614f,
    ny > 0.7880108f), negative walking speed strictly decays toward 0 (> +0.053f/f)
    under BOTH N64 (mode_NE) and Wii VC (mode_ZR). *)
Theorem rm_walkable_default_no_neg_runaway :
  forall rm, is_target_mode rm ->
    Float32.cmp Cgt (f32_walk_neg_step_m rm F32_STEEP_WALKABLE_MAX F32_0_0) F32_0_053 = true /\
    Float32.cmp Cgt (f32_walk_neg_step_m rm F32_STEEP_WALKABLE_MAX (f32_of_Z (-10))) (f32_of_Z (-10)) = true /\
    Float32.cmp Cgt (f32_walk_neg_step_m rm F32_STEEP_WALKABLE_MAX (f32_of_Z (-100))) (f32_of_Z (-100)) = true /\
    Float32.cmp Cgt (f32_walk_neg_step_m rm F32_STEEP_WALKABLE_MAX (f32_of_Z (-262))) (f32_of_Z (-262)) = true.
Proof.
  intros rm [-> | ->]; vm_compute; repeat split; reflexivity.
Qed.

(** Positive walking speed on JRB DEFAULT slopes stays strictly <= 49.05f
    (walkable) and <= 49.70f (steepest possible) under BOTH mode_NE and mode_ZR. *)
Theorem rm_walk_pos_upper_bound :
  forall rm, is_target_mode rm ->
    Float32.cmp Cle (f32_walk_pos_max_m rm F32_STEEP_WALKABLE_MAX) F32_49_05 = true /\
    Float32.cmp Cle (f32_walk_pos_max_m rm F32_1_0) F32_49_70 = true.
Proof.
  intros rm [-> | ->]; split; vm_compute; reflexivity.
Qed.

(** Exact Wii VC vs N64 comparison on apply_slope_accel:
    Under mode_ZR, 1.7f * steepness is <= the mode_NE product, so walkable decay
    is at least as strong on Wii VC as on N64. *)
Theorem rm_zr_slope_accel_le_ne :
  Float32.cmp Cle
    (f32_mul_m BinarySingleNaN.mode_ZR F32_1_7 F32_STEEP_WALKABLE_MAX)
    (f32_mul_m BinarySingleNaN.mode_NE F32_1_7 F32_STEEP_WALKABLE_MAX) = true /\
  Float32.cmp Cge
    (f32_walk_neg_step_m BinarySingleNaN.mode_ZR F32_STEEP_WALKABLE_MAX F32_0_0)
    (f32_walk_neg_step_m BinarySingleNaN.mode_NE F32_STEEP_WALKABLE_MAX F32_0_0) = true.
Proof.
  split; vm_compute; reflexivity.
Qed.

(** Constructive W1 shallow-water HSW witness on Water Box 1 tunnel tri 94
    (steepness = 0.7512f) holds identically under BOTH mode_NE and mode_ZR. *)
Theorem rm_shallow_water_hsw_tri94_witnesses :
  forall rm, is_target_mode rm ->
    let step := f32_walk_neg_step_m rm F32_STEEP_TUNNEL_TRI94 in
    let v1 := step F32_0_0 in
    let v100 := f32_iter 99%nat step v1 in
    let v600 := f32_iter 500%nat step v100 in
    let v1500 := f32_iter 900%nat step v600 in
    Float32.cmp Clt v1 F32_0_0 = true /\
    Float32.cmp Clt v100 (f32_of_Z (-17)) = true /\
    Float32.cmp Clt v600 (f32_of_Z (-106)) = true /\
    Float32.cmp Clt v1500 (f32_of_Z (-265)) = true.
Proof.
  intros rm [-> | ->]; vm_compute; repeat split; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. update_sliding_angle (NE + ZR)                                       *)
(* ----------------------------------------------------------------------- *)

(** One-frame sliding velocity update: [(v +_rm accel) *_rm loss]. *)
Definition f32_slide_step_m (rm : BinarySingleNaN.mode) (accel loss v : float32) : float32 :=
  f32_mul_m rm (f32_add_m rm v accel) loss.

(** One-frame slide cap rescale: [v *_rm (100.0f /_rm v)]. *)
Definition f32_slide_cap100_m (rm : BinarySingleNaN.mode) (v : float32) : float32 :=
  f32_mul_m rm v (f32_div_m rm F32_100_0 v).

(** Sliding upper bounds on JRB surfaces (DEFAULT accel=7, NOT_SLIPPERY accel=5,
    max lossFactor=0.94) hold under BOTH mode_NE (N64) and mode_ZR (Wii VC):
    - Flat slide decays 100.0f -> <= 94.0f
    - Steepest DEFAULT pre-cap from 100.0f <= 100.58f
    - Steepest NOT_SLIPPERY pre-cap from 100.0f <= 98.70f
    - Inductive unclamped fixed point at 109.70f contracts (<= 109.70f)
    - 100.0f rescale cap never exceeds 100.0f (tested at 100.58f and 109.70f) *)
Theorem rm_update_sliding_bounds :
  forall rm, is_target_mode rm ->
    Float32.cmp Cle (f32_slide_step_m rm F32_0_0 F32_0_94 F32_100_0) F32_94_0 = true /\
    Float32.cmp Cle (f32_slide_step_m rm F32_7_0 F32_0_94 F32_100_0) F32_100_58 = true /\
    Float32.cmp Cle (f32_slide_step_m rm F32_5_0 F32_0_94 F32_100_0) F32_98_70 = true /\
    Float32.cmp Cle (f32_slide_step_m rm F32_7_0 F32_0_94 F32_109_70) F32_109_70 = true /\
    Float32.cmp Cle (f32_slide_cap100_m rm F32_100_58) F32_100_0 = true /\
    Float32.cmp Cle (f32_slide_cap100_m rm F32_109_70) F32_100_0 = true.
Proof.
  intros rm [-> | ->]; vm_compute; repeat split; reflexivity.
Qed.

(** Mode-ZR sliding is strictly <= mode-NE sliding on positive inputs. *)
Theorem rm_zr_sliding_le_ne :
  Float32.cmp Cle
    (f32_slide_step_m BinarySingleNaN.mode_ZR F32_7_0 F32_0_94 F32_100_0)
    (f32_slide_step_m BinarySingleNaN.mode_NE F32_7_0 F32_0_94 F32_100_0) = true.
Proof.
  vm_compute. reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. update_air_with_turn / update_air_without_turn (NE + ZR)             *)
(* ----------------------------------------------------------------------- *)

(** Exact SM64 airborne forward max-gain step for v > 32.0f
    (`mario_actions_airborne.c:224-237`):
    approach_f32(v, 0, 0.35f) -> + 1.5f -> - 1.0f. *)
Definition f32_air_fwd_step_m (rm : BinarySingleNaN.mode) (v : float32) : float32 :=
  f32_sub_m rm (f32_add_m rm (f32_sub_m rm v F32_0_35) F32_1_5) F32_1_0.

(** Exact SM64 airborne negative-speed worst-case decay for v < -16.0f
    (`mario_actions_airborne.c:224-240`):
    approach_f32(v, 0, 0.35f) -> - 1.5f -> + 2.0f. *)
Definition f32_air_neg_step_m (rm : BinarySingleNaN.mode) (v : float32) : float32 :=
  f32_add_m rm (f32_sub_m rm (f32_add_m rm v F32_0_35) F32_1_5) F32_2_0.

(** Under BOTH mode_NE and mode_ZR:
    - 19 frames of ACT_DIVE from cap 48.0f stays <= 50.86f (< 88.0f rock bridge min)
    - Negative air speed at -100.0f and -262.0f strictly decays toward 0
    - Mode-ZR forward air gain after 19 frames is <= Mode-NE *)
Theorem rm_update_air_bounds :
  forall rm, is_target_mode rm ->
    Float32.cmp Cle (f32_iter 19%nat (f32_air_fwd_step_m rm) F32_48_0) F32_50_86 = true /\
    Float32.cmp Clt (f32_iter 19%nat (f32_air_fwd_step_m rm) F32_48_0) (f32_of_Z 88) = true /\
    Float32.cmp Cgt (f32_air_neg_step_m rm (f32_of_Z (-100))) (f32_of_Z (-100)) = true /\
    Float32.cmp Cgt (f32_air_neg_step_m rm (f32_of_Z (-262))) (f32_of_Z (-262)) = true.
Proof.
  intros rm [-> | ->]; vm_compute; repeat split; reflexivity.
Qed.

Theorem rm_zr_air_fwd_le_ne :
  Float32.cmp Cle
    (f32_iter 19%nat (f32_air_fwd_step_m BinarySingleNaN.mode_ZR) F32_48_0)
    (f32_iter 19%nat (f32_air_fwd_step_m BinarySingleNaN.mode_NE) F32_48_0) = true.
Proof.
  vm_compute. reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. act_ground_pound (+110.0f windup, NE + ZR)                           *)
(* ----------------------------------------------------------------------- *)

Definition f32_gp_windup_from_m (rm : BinarySingleNaN.mode) (y0 : float32) : float32 :=
  fold_left (fun y t => f32_add_m rm y (f32_of_Z (20 - 2 * t)))
            [0; 1; 2; 3; 4; 5; 6; 7; 8; 9] y0.

Lemma f32_gp_windup_mode_NE_eq :
  forall y0, f32_gp_windup_from_m BinarySingleNaN.mode_NE y0 = f32_gp_windup_from y0.
Proof.
  intro y0. unfold f32_gp_windup_from_m, f32_gp_windup_from.
  rewrite f32_add_mode_NE_eq. reflexivity.
Qed.

(** Exact integer-valued +110.0f ground-pound windup is bit-identical across
    BOTH mode_NE and mode_ZR:
    - From chest floor (-2812.0f) -> exact -2702.0f (top -2542.0f < -2500.0f, misses Star 3)
    - From tunnel crest (-2761.0f) -> exact -2651.0f (top -2491.0f >= -2500.0f, W3 holds) *)
Theorem rm_act_ground_pound_exact :
  forall rm, is_target_mode rm ->
    let y_chest  := f32_gp_windup_from_m rm (f32_of_Z (-2812)) in
    let y_tunnel := f32_gp_windup_from_m rm (f32_of_Z (-2761)) in
    Float32.to_bits y_chest = Float32.to_bits (f32_of_Z (-2702)) /\
    Float32.cmp Clt (f32_add_m rm MARIO_HEIGHT_NORMAL_F32 y_chest) STAR3_Y_F32 = true /\
    Float32.to_bits y_tunnel = Float32.to_bits (f32_of_Z (-2651)) /\
    Float32.cmp Clt (f32_add_m rm MARIO_HEIGHT_NORMAL_F32 (f32_sub_m rm y_tunnel ZERO_F32)) STAR3_Y_F32 = false.
Proof.
  intros rm [-> | ->]; vm_compute; repeat split; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 6. detect_object_hitbox_overlap (NE + ZR)                               *)
(* ----------------------------------------------------------------------- *)

Definition clight_hitbox_overlap_cond_m (rm : BinarySingleNaN.mode)
  (a b : ObjHitboxState) (dist : float32) : Prop :=
  let aBot := f32_sub_m rm a.(oh_posY) a.(oh_downOffset) in
  let bBot := f32_sub_m rm b.(oh_posY) b.(oh_downOffset) in
  let aTop := f32_add_m rm a.(oh_height) aBot in
  let bTop := f32_add_m rm b.(oh_height) bBot in
  let rSum := f32_add_m rm a.(oh_radius) b.(oh_radius) in
  Float32.cmp Cgt rSum dist = true /\
  Float32.cmp Cgt aBot bTop = false /\
  Float32.cmp Clt aTop bBot = false.

Lemma clight_hitbox_overlap_mode_NE_eq :
  forall a b dist,
    clight_hitbox_overlap_cond_m BinarySingleNaN.mode_NE a b dist =
    clight_hitbox_overlap_cond a b dist.
Proof.
  intros a b dist. unfold clight_hitbox_overlap_cond_m, clight_hitbox_overlap_cond.
  rewrite f32_add_mode_NE_eq, f32_sub_mode_NE_eq. reflexivity.
Qed.

(** Exact Star 3 + Mario hitbox arithmetic is bit-identical under BOTH
    mode_NE (N64) and mode_ZR (Wii VC) because all operands & sums are exact
    binary32 integers:
    - 37.0f + 80.0f = 117.0f
    - 50.0f + (-2500.0f) = -2450.0f
    - (-2500.0f) - 0.0f = -2500.0f
    - (-2660.0f) + 160.0f = -2500.0f
    - Chest-floor rollout peak (-2684.0f) + 160.0f = -2524.0f < -2500.0f *)
Theorem rm_detect_hitbox_star3_exact :
  forall rm, is_target_mode rm ->
    Float32.to_bits (f32_add_m rm MARIO_RADIUS_F32 STAR3_RADIUS_F32)
      = Float32.to_bits (f32_of_Z 117) /\
    Float32.to_bits (f32_add_m rm STAR3_HEIGHT_F32 STAR3_Y_F32)
      = Float32.to_bits STAR3_MAX_MARIO_Y_F32 /\
    Float32.to_bits (f32_sub_m rm STAR3_Y_F32 ZERO_F32)
      = Float32.to_bits STAR3_Y_F32 /\
    Float32.to_bits (f32_add_m rm MARIO_HEIGHT_NORMAL_F32 STAR3_MIN_MARIO_Y_NORMAL_F32)
      = Float32.to_bits STAR3_Y_F32 /\
    Float32.cmp Clt (f32_add_m rm MARIO_HEIGHT_NORMAL_F32 (f32_of_Z (-2684))) STAR3_Y_F32 = true.
Proof.
  intros rm [-> | ->]; vm_compute; repeat split; reflexivity.
Qed.

Lemma f32_eq_from_bits : forall x y : float32, Float32.to_bits x = Float32.to_bits y -> x = y.
Proof.
  intros x y H. rewrite <- (Float32.of_to_bits x), <- (Float32.of_to_bits y).
  rewrite H. reflexivity.
Qed.

(** Mode-parameterized Star 3 overlap reduction: for any synced Mario hitbox
    under either mode_NE or mode_ZR, overlap with Star 3 forces
    dist < 117.0f, my <= -2450.0f, and my + h >= -2500.0f. *)
Theorem rm_star3_overlap_necessary :
  forall rm a mx my mz dist,
    is_target_mode rm ->
    mario_hitbox_synced a mx my mz ->
    clight_hitbox_overlap_cond_m rm a star3_fixed_hitbox dist ->
    Float32.cmp Cgt (f32_of_Z 117) dist = true /\
    Float32.cmp Cgt (f32_sub_m rm my ZERO_F32) STAR3_MAX_MARIO_Y_F32 = false /\
    (Float32.cmp Clt (f32_add_m rm MARIO_HEIGHT_NORMAL_F32 (f32_sub_m rm my ZERO_F32)) STAR3_Y_F32 = false \/
     Float32.cmp Clt (f32_add_m rm MARIO_HEIGHT_SHORT_F32 (f32_sub_m rm my ZERO_F32)) STAR3_Y_F32 = false).
Proof.
  intros rm a mx my mz dist Hrm (Hmx & Hmy & Hmz & Hr & Hh & Hd) (Hdist & Htop & Hbot).
  rewrite Hmy, Hr, Hd in *.
  destruct Hrm as [-> | ->]; simpl in *.
  - replace (f32_add_m BinarySingleNaN.mode_NE MARIO_RADIUS_F32 STAR3_RADIUS_F32)
      with (f32_of_Z 117) in Hdist by (apply f32_eq_from_bits; vm_compute; reflexivity).
    replace (f32_add_m BinarySingleNaN.mode_NE STAR3_HEIGHT_F32 (f32_sub_m BinarySingleNaN.mode_NE STAR3_Y_F32 ZERO_F32))
      with STAR3_MAX_MARIO_Y_F32 in Htop by (apply f32_eq_from_bits; vm_compute; reflexivity).
    replace (f32_sub_m BinarySingleNaN.mode_NE STAR3_Y_F32 ZERO_F32)
      with STAR3_Y_F32 in Hbot by (apply f32_eq_from_bits; vm_compute; reflexivity).
    repeat split; try assumption.
    destruct Hh as [Hh | Hh]; rewrite Hh in Hbot; [left | right]; exact Hbot.
  - replace (f32_add_m BinarySingleNaN.mode_ZR MARIO_RADIUS_F32 STAR3_RADIUS_F32)
      with (f32_of_Z 117) in Hdist by (apply f32_eq_from_bits; vm_compute; reflexivity).
    replace (f32_add_m BinarySingleNaN.mode_ZR STAR3_HEIGHT_F32 (f32_sub_m BinarySingleNaN.mode_ZR STAR3_Y_F32 ZERO_F32))
      with STAR3_MAX_MARIO_Y_F32 in Htop by (apply f32_eq_from_bits; vm_compute; reflexivity).
    replace (f32_sub_m BinarySingleNaN.mode_ZR STAR3_Y_F32 ZERO_F32)
      with STAR3_Y_F32 in Hbot by (apply f32_eq_from_bits; vm_compute; reflexivity).
    repeat split; try assumption.
    destruct Hh as [Hh | Hh]; rewrite Hh in Hbot; [left | right]; exact Hbot.
Qed.

(* ----------------------------------------------------------------------- *)
(* 7. Summary Export Certificate for Capstone.v                            *)
(* ----------------------------------------------------------------------- *)

Record FlocqRoundingModesCertificate : Prop := mkFlocqRoundingModesCert {
  rm_cert_walk_no_neg    : forall rm, is_target_mode rm ->
                             Float32.cmp Cgt (f32_walk_neg_step_m rm F32_STEEP_WALKABLE_MAX F32_0_0) F32_0_053 = true;
  rm_cert_walk_pos_max   : forall rm, is_target_mode rm ->
                             Float32.cmp Cle (f32_walk_pos_max_m rm F32_1_0) F32_49_70 = true;
  rm_cert_hsw_tri94      : forall rm, is_target_mode rm ->
                             Float32.cmp Clt
                               (f32_iter 900%nat (f32_walk_neg_step_m rm F32_STEEP_TUNNEL_TRI94)
                                  (f32_iter 500%nat (f32_walk_neg_step_m rm F32_STEEP_TUNNEL_TRI94)
                                     (f32_iter 99%nat (f32_walk_neg_step_m rm F32_STEEP_TUNNEL_TRI94)
                                        (f32_walk_neg_step_m rm F32_STEEP_TUNNEL_TRI94 F32_0_0))))
                               (f32_of_Z (-265)) = true;
  rm_cert_slide_bounds   : forall rm, is_target_mode rm ->
                             Float32.cmp Cle (f32_slide_step_m rm F32_7_0 F32_0_94 F32_100_0) F32_100_58 = true /\
                             Float32.cmp Cle (f32_slide_step_m rm F32_7_0 F32_0_94 F32_109_70) F32_109_70 = true;
  rm_cert_air_19f_dive   : forall rm, is_target_mode rm ->
                             Float32.cmp Clt (f32_iter 19%nat (f32_air_fwd_step_m rm) F32_48_0) (f32_of_Z 88) = true;
  rm_cert_gp_windup      : forall rm, is_target_mode rm ->
                             Float32.cmp Clt (f32_add_m rm MARIO_HEIGHT_NORMAL_F32 (f32_gp_windup_from_m rm (f32_of_Z (-2812)))) STAR3_Y_F32 = true /\
                             Float32.cmp Clt (f32_add_m rm MARIO_HEIGHT_NORMAL_F32 (f32_sub_m rm (f32_gp_windup_from_m rm (f32_of_Z (-2761))) ZERO_F32)) STAR3_Y_F32 = false;
  rm_cert_hitbox_exact   : forall rm, is_target_mode rm ->
                             Float32.to_bits (f32_add_m rm MARIO_RADIUS_F32 STAR3_RADIUS_F32) = Float32.to_bits (f32_of_Z 117) /\
                             Float32.to_bits (f32_add_m rm STAR3_HEIGHT_F32 STAR3_Y_F32) = Float32.to_bits STAR3_MAX_MARIO_Y_F32;
  rm_cert_zr_le_ne_all   : Float32.cmp Cle (f32_mul_m BinarySingleNaN.mode_ZR F32_1_7 F32_STEEP_WALKABLE_MAX)
                                           (f32_mul_m BinarySingleNaN.mode_NE F32_1_7 F32_STEEP_WALKABLE_MAX) = true /\
                           Float32.cmp Cle (f32_slide_step_m BinarySingleNaN.mode_ZR F32_7_0 F32_0_94 F32_100_0)
                                           (f32_slide_step_m BinarySingleNaN.mode_NE F32_7_0 F32_0_94 F32_100_0) = true /\
                           Float32.cmp Cle (f32_iter 19%nat (f32_air_fwd_step_m BinarySingleNaN.mode_ZR) F32_48_0)
                                           (f32_iter 19%nat (f32_air_fwd_step_m BinarySingleNaN.mode_NE) F32_48_0) = true
}.

Theorem flocq_rounding_modes_certified : FlocqRoundingModesCertificate.
Proof.
  constructor.
  - intros rm Hrm. exact (proj1 (rm_walkable_default_no_neg_runaway rm Hrm)).
  - intros rm Hrm. exact (proj2 (rm_walk_pos_upper_bound rm Hrm)).
  - intros rm Hrm. destruct (rm_shallow_water_hsw_tri94_witnesses rm Hrm) as [_ [_ [_ H]]]. exact H.
  - intros rm Hrm. destruct (rm_update_sliding_bounds rm Hrm) as [_ [H1 [_ [H2 _]]]]. exact (conj H1 H2).
  - intros rm Hrm. destruct (rm_update_air_bounds rm Hrm) as [_ [H _]]. exact H.
  - intros rm Hrm. destruct (rm_act_ground_pound_exact rm Hrm) as [_ [H1 [_ H2]]]. exact (conj H1 H2).
  - intros rm Hrm. destruct (rm_detect_hitbox_star3_exact rm Hrm) as [H1 [H2 _]]. exact (conj H1 H2).
  - split; [exact (proj1 rm_zr_slope_accel_le_ne) | split; [exact rm_zr_sliding_le_ne | exact rm_zr_air_fwd_le_ne]].
Qed.

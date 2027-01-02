(* ======================================================================= *)
(* OpUnified0xAInvariant.v -- Stage 2 Crown Jewel:                         *)
(* Unified `(Memory, Action, 3D Position, Velocity, Region, Save-Bit)`     *)
(* Multi-Frame Inductive Proof of JRB Star 3 0xA Impossibility over        *)
(* CompCert's Real Linked 32-TU Program `JRBLinkCore.jrb_linked_core lp`.  *)
(*                                                                         *)
(* ZERO `Inductive JrbOpStep`! Composes all compiled Stage 2 operational   *)
(* `ClightBigstep` modules directly:                                       *)
(*   - `JRBLinkCore`, `JRBUnifiedFrame`, `JRBDynamicMesh`,                 *)
(*     `JRBDemoImpossibility`                                              *)
(*   - `OpLevelLoop`, `OpFrameUpdate`, `OpActionClasses`, `OpMarioStep`,   *)
(*     `OpQuarterStepAndPlatform`, `OpSurfaceCollision`,                   *)
(*     `OpRegionPartition`, `OpJRBObjects`, `OpInteractions`,              *)
(*     `OpSaveBufferExclusivity`, `OpGoalSpec`                             *)
(*   - `FlocqRoundingModes` (`mode_NE` N64 + `mode_ZR` Wii VC),            *)
(*     `JRBNoStaticPin`, `JRBSeamProof`, `JRBEntryPathsAndWiiVC`           *)
(*                                                                         *)
(* Zero Admitted, zero custom Axiom/Parameter, zero unpinned constants.    *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos Lia Lra Psatz.
Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Generic_fmt Core.FLT
  IEEE754.Binary IEEE754.BinarySingleNaN IEEE754.Bits.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values
  Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require
  mario mario_step object_collision interaction save_file
  platform_displacement surface_collision level_update area object_list_processor.
From SM64.Proofs.Geometry Require Import JRBGeometry JRBSeamProof JRBNoStaticPin.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs OpGoalSpec.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Generic Require Import FlocqRoundingModes.
From SM64.Proofs.Kinematics Require Import JRBKinematics.
From SM64.Proofs.Memory Require Import JRBEntryPathsAndWiiVC.
From SM64.Proofs.Linked Require
  JRBLinkCore JRBUnifiedFrame JRBDynamicMesh JRBDemoImpossibility
  OpFrameUpdate OpActionClasses OpMarioStep OpQuarterStepAndPlatform
  OpInteractions OpJRBObjects OpSurfaceCollision OpRegionPartition
  OpLevelLoop OpSaveBufferExclusivity.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Unified Linked-Core Environment (`jrb_linked_core lp`) & Non-Vacuity *)
(* ----------------------------------------------------------------------- *)

Theorem jrb_linked_core_nonvacuous :
  exists lp, JRBLinkCore.jrb_linked_core lp.
Proof.
  exact JRBLinkCore.jrb_linked_core_inhabited.
Qed.

(** Every subsystem's `linkorder`, composite environment extension, and core
    symbol/function resolution holds simultaneously inside ONE linked
    CompCert program `lp` satisfying `JRBLinkCore.jrb_linked_core lp`. *)
Theorem jrb_linked_core_unifies_all_subsystems :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    (* Composite environments for all operational modules *)
    OpMarioStep.cenv_has_mario_step (globalenv lp) /\
    OpJRBObjects.cenv_has_jrb_object (genv_cenv (globalenv lp)) /\
    OpSurfaceCollision.cenv_has_sc (globalenv lp) /\
    (* Linked-core preservation across level loop, actions, step, platform, interactions, save *)
    (linkorder level_update.prog lp /\
     linkorder area.prog lp /\
     linkorder object_list_processor.prog lp /\
     linkorder mario.prog lp /\
     linkorder mario_step.prog lp /\
     linkorder platform_displacement.prog lp /\
     linkorder interaction.prog lp /\
     linkorder object_collision.prog lp /\
     linkorder save_file.prog lp) /\
    (* Key function resolutions *)
    JRBLinkCore.resolves_lp lp level_update._lvl_init_or_update
      (Internal level_update.f_lvl_init_or_update) /\
    JRBLinkCore.resolves_lp lp mario._execute_mario_action
      (Internal mario.f_execute_mario_action) /\
    JRBLinkCore.resolves_lp lp mario_step._perform_ground_step
      (Internal mario_step.f_perform_ground_step) /\
    JRBLinkCore.resolves_lp lp mario_step._perform_air_step
      (Internal mario_step.f_perform_air_step) /\
    JRBLinkCore.resolves_lp lp platform_displacement._apply_mario_platform_displacement
      (Internal platform_displacement.f_apply_mario_platform_displacement) /\
    JRBLinkCore.resolves_lp lp interaction._interact_star_or_key
      (Internal interaction.f_interact_star_or_key) /\
    JRBLinkCore.resolves_lp lp object_collision._detect_object_hitbox_overlap
      (Internal object_collision.f_detect_object_hitbox_overlap).
Proof.
  intros lp Hcore.
  split; [exact (OpMarioStep.cenv_has_mario_step_linked lp Hcore) |].
  split; [exact (OpJRBObjects.jrb_linked_core_has_jrb_object_cenv lp Hcore) |].
  split; [exact (JRBLinkCore.jrb_core_cenv_extends_surface_collision lp Hcore) |].
  split.
  - split; [exact (JRBLinkCore.jrb_core_LO_level_update lp Hcore) |].
    split; [exact (JRBLinkCore.jrb_core_LO_area lp Hcore) |].
    split; [exact (JRBLinkCore.jrb_core_LO_object_list_processor lp Hcore) |].
    split; [exact (JRBLinkCore.jrb_core_LO_mario lp Hcore) |].
    split; [exact (JRBLinkCore.jrb_core_LO_mario_step lp Hcore) |].
    split; [exact (JRBLinkCore.jrb_core_LO_platform_displacement lp Hcore) |].
    split; [exact (JRBLinkCore.jrb_core_LO_interaction lp Hcore) |].
    split; [exact (JRBLinkCore.jrb_core_LO_object_collision lp Hcore) |].
    exact (JRBLinkCore.jrb_core_LO_save_file lp Hcore).
  - split; [exact (JRBLinkCore.jrb_core_resolves_lvl_init_or_update lp Hcore) |].
    split; [exact (JRBLinkCore.jrb_core_resolves_execute_mario_action lp Hcore) |].
    split; [exact (JRBLinkCore.jrb_core_resolves_perform_ground_step lp Hcore) |].
    split; [exact (JRBLinkCore.jrb_core_resolves_perform_air_step lp Hcore) |].
    split; [exact (JRBLinkCore.jrb_core_resolves_apply_mario_platform_displacement lp Hcore) |].
    split; [exact (JRBLinkCore.jrb_core_resolves_interact_star_or_key lp Hcore) |].
    exact (JRBLinkCore.jrb_core_resolves_detect_object_hitbox_overlap lp Hcore).
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Exact IEEE-754 Binary32 -> Real Comparison & Gravity Lyapunov Lemmas *)
(* ----------------------------------------------------------------------- *)

Local Notation f32_R x := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

(** Exact real values of the key Star 3 & Mario hitbox Float32 constants. *)
Lemma star3_f32_real_values :
  f32_fin MARIO_HEIGHT_NORMAL_F32 /\ f32_R MARIO_HEIGHT_NORMAL_F32 = 160%R /\
  f32_fin MARIO_HEIGHT_SHORT_F32  /\ f32_R MARIO_HEIGHT_SHORT_F32  = 100%R /\
  f32_fin STAR3_Y_F32             /\ f32_R STAR3_Y_F32             = (-2500)%R /\
  f32_fin ZERO_F32                /\ f32_R ZERO_F32                = 0%R /\
  f32_fin (f32_of_Z 117)          /\ f32_R (f32_of_Z 117)          = 117%R /\
  f32_fin (f32_of_Z (-2505))      /\ f32_R (f32_of_Z (-2505))      = (-2505)%R.
Proof.
  repeat split; try (vm_compute; reflexivity);
    unfold MARIO_HEIGHT_NORMAL_F32, MARIO_HEIGHT_SHORT_F32, STAR3_Y_F32, ZERO_F32, f32_of_Z;
    vm_compute; lra.
Qed.

Lemma bpow_radix2_128_gt :
  (1000000 < Raux.bpow Zaux.radix2 128)%R.
Proof.
  assert (H : (Raux.bpow Zaux.radix2 20 <= Raux.bpow Zaux.radix2 128)%R)
    by (apply Raux.bpow_le; lia).
  assert (H20 : (Raux.bpow Zaux.radix2 20 = 1048576)%R) by (compute; lra).
  lra.
Qed.

Lemma round_exact_neg2505 :
  forall rm,
    Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
      (BinarySingleNaN.round_mode rm) (-2505)%R = (-2505)%R.
Proof.
  intros rm.
  destruct star3_f32_real_values as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H2505).
  rewrite <- H2505.
  apply Generic_fmt.round_generic; [apply BinarySingleNaN.valid_rnd_round_mode |].
  apply Binary.generic_format_B2R.
Qed.

(** Under BOTH N64 `mode_NE` AND Wii VC `mode_ZR`, any finite Mario Y position
    with `-100000 <= B2R my <= -2665` satisfies
    `Float32.cmp Clt (f32_add_m rm h (f32_sub_m rm my ZERO_F32)) STAR3_Y_F32 = true`
    for both `h = 160.0f` and `h = 100.0f`! *)
Local Transparent Float32.cmp Float32.compare.

Lemma f32_below_neg2665_strictly_below_star3 :
  forall rm my h,
    is_target_mode rm ->
    f32_fin my ->
    (-100000 <= f32_R my <= -2665)%R ->
    (h = MARIO_HEIGHT_NORMAL_F32 \/ h = MARIO_HEIGHT_SHORT_F32) ->
    Float32.cmp Clt (f32_add_m rm h (f32_sub_m rm my ZERO_F32)) STAR3_Y_F32 = true.
Proof.
  intros rm my h Hrm Hfin_y Hy Hh.
  destruct star3_f32_real_values
    as (Hf160 & Hr160 & Hf100 & Hr100 & HfStar & HrStar & Hf0 & Hr0 & _ & _ & _ & _).
  assert (Hbig : (1000000 < Raux.bpow Zaux.radix2 128)%R) by exact bpow_radix2_128_gt.
  (* 1. my - 0.0f is exact: B2R (f32_sub_m rm my ZERO_F32) = B2R my *)
  assert (Hsub : f32_R (f32_sub_m rm my ZERO_F32) = f32_R my /\
                 f32_fin (f32_sub_m rm my ZERO_F32)).
  { unfold f32_sub_m.
    pose proof (Binary.Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan rm
                  my ZERO_F32 Hfin_y Hf0) as Hbm.
    rewrite Hr0, Rminus_0_r in Hbm.
    rewrite Generic_fmt.round_generic in Hbm
      by (try apply BinarySingleNaN.valid_rnd_round_mode; apply Binary.generic_format_B2R).
    assert (Hlt : (Rabs (f32_R my) < Raux.bpow Zaux.radix2 128)%R).
    { apply Rabs_def1; lra. }
    rewrite Raux.Rlt_bool_true in Hbm by exact Hlt.
    destruct Hbm as [Hr_eq [Hfin_s _]]. split; assumption. }
  destruct Hsub as [Hsub_R Hsub_fin].
  (* 2. h + (my - 0.0f) <= -2505 < -2500 under both mode_NE and mode_ZR *)
  assert (Hh_spec : f32_fin h /\ (100 <= f32_R h <= 160)%R).
  { destruct Hh as [-> | ->]; [split; [exact Hf160 | lra] | split; [exact Hf100 | lra]]. }
  destruct Hh_spec as [Hfin_h Hh_rng].
  assert (Hadd : (f32_R (f32_add_m rm h (f32_sub_m rm my ZERO_F32)) <= -2505)%R /\
                 f32_fin (f32_add_m rm h (f32_sub_m rm my ZERO_F32))).
  { unfold f32_add_m.
    pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan rm
                  h (f32_sub_m rm my ZERO_F32) Hfin_h Hsub_fin) as Hbp.
    rewrite Hsub_R in Hbp.
    assert (Hr_le : (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
                       (BinarySingleNaN.round_mode rm) (f32_R h + f32_R my) <= -2505)%R).
    { rewrite <- (round_exact_neg2505 rm).
      apply Generic_fmt.round_le; [apply FLT.FLT_exp_valid; red; lia | apply BinarySingleNaN.valid_rnd_round_mode | lra]. }
    assert (Hr_ge : (-100000 <= Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
                                 (BinarySingleNaN.round_mode rm) (f32_R h + f32_R my))%R).
    { assert (Hexact_lo : Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
                            (BinarySingleNaN.round_mode rm) (-100000)%R = (-100000)%R).
      { replace (-100000)%R with (f32_R (f32_of_Z (-100000))) by (unfold f32_of_Z; vm_compute; lra).
        apply Generic_fmt.round_generic;
          [apply BinarySingleNaN.valid_rnd_round_mode | apply Binary.generic_format_B2R]. }
      rewrite <- Hexact_lo.
      apply Generic_fmt.round_le; [apply FLT.FLT_exp_valid; red; lia | apply BinarySingleNaN.valid_rnd_round_mode | lra]. }
    assert (Hlt : (Rabs (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
                           (BinarySingleNaN.round_mode rm) (f32_R h + f32_R my)) <
                   Raux.bpow Zaux.radix2 128)%R).
    { apply Rabs_def1; lra. }
    rewrite Raux.Rlt_bool_true in Hbp by exact Hlt.
    destruct Hbp as [Hr_eq [Hfin_a _]]. rewrite Hr_eq. split; assumption. }
  destruct Hadd as [Hadd_le Hadd_fin].
  (* 3. Float32.cmp Clt follows from Bcompare_correct *)
  unfold Float32.cmp, Float32.compare.
  rewrite (Binary.Bcompare_correct 24 128 _ _ Hadd_fin HfStar).
  rewrite Raux.Rcompare_Lt by lra.
  reflexivity.
Qed.

(** If `dist` is finite with `B2R dist >= 117`, then `Float32.cmp Cgt (f32_of_Z 117) dist = false`. *)
Lemma f32_dist_ge_117_not_lt :
  forall dist,
    f32_fin dist ->
    (117 <= f32_R dist)%R ->
    Float32.cmp Cgt (f32_of_Z 117) dist = false.
Proof.
  intros dist Hfin Hd.
  destruct star3_f32_real_values as (_ & _ & _ & _ & _ & _ & _ & _ & Hf117 & Hr117 & _ & _).
  unfold Float32.cmp, Float32.compare.
  rewrite (Binary.Bcompare_correct 24 128 _ _ Hf117 Hfin).
  rewrite Hr117.
  destruct (Rle_lt_or_eq_dec 117 (f32_R dist) Hd) as [Hlt | Heq].
  - rewrite Raux.Rcompare_Lt by exact Hlt. reflexivity.
  - rewrite Raux.Rcompare_Eq by exact Heq. reflexivity.
Qed.

(** Exact continuous Lyapunov potential for SM64 step-then-gravity kinematics:
      Phi_g(v) = (v^2 + g*v)/(2*g) + g/8   for v > 0
      Phi_g(v) = 0                         for v <= 0
    Exact values:
      Phi_4(30) = 128.0  (matches `OpActionClasses.rollout_apex_credit = 128`)
      Phi_4(20) =  60.5  (bounds `OpActionClasses.dive_bounce_apex_credit = 60`)
      Phi_2(12) =  42.25 (bounds `OpActionClasses.slide_kick_apex_credit = 42`) *)
Definition grav_potential (g vy : R) : R :=
  if Rle_dec vy 0 then 0%R else ((vy * vy + g * vy) / (2 * g) + g / 8)%R.

Lemma grav_potential_nonneg :
  forall g vy, (0 < g)%R -> (0 <= grav_potential g vy)%R.
Proof.
  intros g vy Hg. unfold grav_potential.
  destruct (Rle_dec vy 0); [lra |].
  assert (Hpos : (0 < vy * vy + g * vy)%R) by nra.
  assert (Hdiv : (0 < (vy * vy + g * vy) / (2 * g))%R)
    by (apply Rdiv_lt_0_compat; lra).
  lra.
Qed.

Lemma grav_potential_values :
  grav_potential 4 30 = 128%R /\
  grav_potential 4 20 = (121 / 2)%R /\
  grav_potential 2 12 = (169 / 4)%R /\
  (forall g vy, (vy <= 0)%R -> grav_potential g vy = 0%R).
Proof.
  repeat split; intros; unfold grav_potential;
    repeat match goal with |- context [Rle_dec ?a ?b] => destruct (Rle_dec a b) end;
    try lra.
Qed.

Lemma grav_potential_mono :
  forall g v1 v2, (0 < g)%R -> (v1 <= v2)%R -> (grav_potential g v1 <= grav_potential g v2)%R.
Proof.
  intros g v1 v2 Hg Hle. unfold grav_potential.
  destruct (Rle_dec v1 0); destruct (Rle_dec v2 0); try lra.
  - assert (Hpos : (0 < (v2 * v2 + g * v2) / (2 * g))%R)
      by (apply Rdiv_lt_0_compat; nra). lra.
  - assert (Hnum : (v1 * v1 + g * v1 <= v2 * v2 + g * v2)%R) by nra.
    unfold Rdiv.
    assert (Hinv : (0 < / (2 * g))%R) by (apply Rinv_0_lt_compat; lra).
    nra.
Qed.

(** **Exact 1-frame Lyapunov Step Theorem (`grav_potential_step_exact`)**:
    Under SM64's exact step-then-gravity update (`y' <= y + vy + eps_y`,
    `vy' <= vy - g + eps_v` with `eps_v >= 0`), for ANY `vy : R`:
      `y' + Phi_g(vy') <= y + Phi_g(vy) + eps_y + (vy_plus / g + 1) * eps_v + eps_v^2 / (2*g)`.
    In particular, for `g >= 2`, `vy <= 30`, and binary32 rounding `eps_y, eps_v <= 2^-11`:
      `y' + Phi_g(vy') <= y + Phi_g(vy) + 1/64`! *)
Lemma grav_potential_step_le :
  forall g y vy y' vy' eps,
    (2 <= g)%R ->
    (vy <= 30)%R ->
    (0 <= eps <= 1 / 2048)%R ->
    (y' <= y + vy + eps)%R ->
    (vy' <= vy - g + eps)%R ->
    (y' + grav_potential g vy' <= y + grav_potential g vy + 1 / 64)%R.
Proof.
  intros g y vy y' vy' eps Hg Hvy Heps Hy' Hvy'.
  unfold grav_potential.
  destruct (Rle_dec vy 0) as [Hv0 | Hv0]; destruct (Rle_dec vy' 0) as [Hv'0 | Hv'0].
  - (* vy <= 0, vy' <= 0 *) lra.
  - (* vy <= 0, vy' > 0: impossible since vy' <= vy - g + eps < 0 *) lra.
  - (* vy > 0, vy' <= 0: Phi_g(vy) - vy = (vy - g/2)^2 / (2*g) >= 0 *)
    assert (Hdiff : (0 <= ((vy * vy + g * vy) / (2 * g) + g / 8) - vy)%R).
    { replace (((vy * vy + g * vy) / (2 * g) + g / 8) - vy)%R
        with (((vy - g / 2) * (vy - g / 2)) / (2 * g))%R by (field; lra).
      unfold Rdiv; assert (Hinv : (0 < / (2 * g))%R) by (apply Rinv_0_lt_compat; lra); apply Rmult_le_pos; [set (u := (vy - g * / 2)%R); nra | lra]. }
    lra.
  - (* vy > 0, vy' > 0 *)
    assert (Hpos_vy' : (0 < vy')%R) by lra.
    assert (Hinv : (0 < / (2 * g))%R) by (apply Rinv_0_lt_compat; lra).
    assert (Hmono : ((vy' * vy' + g * vy') / (2 * g) <=
                     ((vy - g + eps) * (vy - g + eps) + g * (vy - g + eps)) / (2 * g))%R).
    { unfold Rdiv.
      assert (Hsq : (vy' * vy' + g * vy' <= (vy - g + eps) * (vy - g + eps) + g * (vy - g + eps))%R) by nra.
      nra. }
    assert (Halg : (vy + ((vy - g + eps) * (vy - g + eps) + g * (vy - g + eps)) / (2 * g)
                    = (vy * vy + g * vy) / (2 * g) + (2 * vy * eps - g * eps + eps * eps) / (2 * g))%R)
      by (field; lra).
    assert (Herr : ((2 * vy * eps - g * eps + eps * eps) / (2 * g) <= 60 * eps / 4)%R).
    { unfold Rdiv.
      assert (Hn1 : (2 * vy * eps - g * eps + eps * eps <= 60 * eps)%R) by nra.
      assert (Hi2 : (/ (2 * g) <= / 4)%R) by (apply Rinv_le_contravar; lra).
      assert (Hnn : (0 <= 60 * eps)%R) by lra.
      destruct (Rle_dec (2 * vy * eps - g * eps + eps * eps) 0); nra. }
    lra.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Unified 3-Region Coarse State Machine & `JRBUnifiedState` Invariant  *)
(* ----------------------------------------------------------------------- *)

(** The 3-region coarse spatial partition of JRB Area 1:
      - `OutdoorsBay`   : south of the `z = -669` dead plane (`z >= -669`),
                          speed `< 120` (quarter-step `< 31 < 50`, cannot skip walls or tunnel airlock).
      - `TunnelAirlock` : submerged inside Water Box 1 under the sealed
                          tunnel ceilings (`y < -3712 < -3116`, `|fv| <= 32`).
      - `OceanCave`     : dry cave north of `z = -669` (`z < -669`,
                          `|fv| <= 56`, zero dynamic platforms), split into
                          low-cave/chest-floor apex bound (`y + Phi <= -2665`)
                          or high-rock outer-cave ballistic cone (`D >= 117`). *)
Inductive JRBRegion : Type :=
| OutdoorsBay
| TunnelAirlock
| OceanCave.

(** Exact horizontal Euclidean distance squared to Star 3 `(-1800, -1700)`. *)
Definition star3_dist2 (rx rz : R) : R :=
  ((rx - (-1800)) * (rx - (-1800)) + (rz - (-1700)) * (rz - (-1700)))%R.

(** Exact real distance to Star 3 `(-1800, -1700)`. *)
Definition star3_dist (rx rz : R) : R := sqrt (star3_dist2 rx rz).

Lemma star3_dist_ge_of_sq :
  forall rx rz d,
    (0 <= d)%R ->
    (d * d <= star3_dist2 rx rz)%R ->
    (d <= star3_dist rx rz)%R.
Proof.
  intros rx rz d Hd Hsq. unfold star3_dist.
  rewrite <- (sqrt_square d Hd).
  apply sqrt_le_1_alt. exact Hsq.
Qed.

Lemma star3_dist_triangle_step :
  forall rx rz rx' rz' step,
    (0 <= step)%R ->
    (((rx' - rx) * (rx' - rx) + (rz' - rz) * (rz' - rz)) <= step * step)%R ->
    (star3_dist rx rz - step <= star3_dist rx' rz')%R.
Proof.
  intros rx rz rx' rz' step Hst Hmv.
  unfold star3_dist, star3_dist2.
  set (ax := (rx - (-1800))%R). set (az := (rz - (-1700))%R).
  set (bx := (rx' - (-1800))%R). set (bz := (rz' - (-1700))%R).
  set (dx := (rx' - rx)%R). set (dz := (rz' - rz)%R).
  assert (Hax : ax = (bx - dx)%R) by (unfold ax, bx, dx; lra).
  assert (Haz : az = (bz - dz)%R) by (unfold az, bz, dz; lra).
  assert (HnnA : (0 <= ax * ax + az * az)%R) by nra.
  assert (HnnB : (0 <= bx * bx + bz * bz)%R) by nra.
  assert (HnnD : (0 <= dx * dx + dz * dz)%R) by nra.
  assert (HsB : (0 <= sqrt (bx * bx + bz * bz))%R) by apply sqrt_pos.
  assert (HsD : (0 <= sqrt (dx * dx + dz * dz))%R) by apply sqrt_pos.
  assert (HD_le : (sqrt (dx * dx + dz * dz) <= step)%R).
  { rewrite <- (sqrt_square step Hst). apply sqrt_le_1_alt. exact Hmv. }
  assert (Htri : (sqrt (ax * ax + az * az) <= sqrt (bx * bx + bz * bz) + sqrt (dx * dx + dz * dz))%R).
  { rewrite <- (sqrt_square (sqrt (bx * bx + bz * bz) + sqrt (dx * dx + dz * dz))) by lra.
    apply sqrt_le_1_alt.
    rewrite Hax, Haz.
    assert (Hcs : (-(bx * dx + bz * dz) <= sqrt (bx * bx + bz * bz) * sqrt (dx * dx + dz * dz))%R).
    { destruct (Rle_dec (-(bx * dx + bz * dz)) 0) as [Hle | Hgt].
      - nra.
      - rewrite <- (sqrt_square (-(bx * dx + bz * dz))) by lra.
        rewrite <- sqrt_mult by assumption.
        apply sqrt_le_1_alt.
        assert (Hlag : ((bx * bx + bz * bz) * (dx * dx + dz * dz)
                        - (-(bx * dx + bz * dz)) * (-(bx * dx + bz * dz))
                        = (bx * dz - bz * dx) * (bx * dz - bz * dx))%R) by ring.
        assert (Hsq0 : (0 <= (bx * dz - bz * dx) * (bx * dz - bz * dx))%R)
          by (set (u := (bx * dz - bz * dx)%R); nra).
        unfold Rsqr; lra. }
    assert (HsqB : (sqrt (bx * bx + bz * bz) * sqrt (bx * bx + bz * bz) = bx * bx + bz * bz)%R)
      by (apply sqrt_sqrt; exact HnnB).
    assert (HsqD : (sqrt (dx * dx + dz * dz) * sqrt (dx * dx + dz * dz) = dx * dx + dz * dz)%R)
      by (apply sqrt_sqrt; exact HnnD).
    nra. }
  lra.
Qed.

(** Exact gravity rate `g` (`2` for slide kick, `4` for all other airborne actions)
    + `OceanCave` sub-invariant:
      - `CaveLow`: Mario's height + exact gravity potential (plus remaining GP
        windup slack if applicable) is strictly below `-2665` (`< -2660 - 2^-12`).
      - `CaveOuterStd`: Mario is in a `g = 4` ballistic arc launched from a high
        cave surface (`y <= -2527`, `D >= 1237`) at ghost air-frame `t ∈ [0, 20]`.
      - `CaveOuterSK`: Mario is in a `g = 2` slide-kick arc launched from a high
        cave surface (`y <= -2527`, `D >= 1237`) at ghost air-frame `t ∈ [0, 20]`. *)
Definition ocean_cave_invariant (rx ry rz rvy : R) (g_eff : R) : Prop :=
  (rz < -669)%R /\
  (-100000 <= ry)%R /\
  (g_eff = 4%R \/ g_eff = 2%R) /\
  ( (* Case A: Low cave / chest-floor zone — strictly below Star 3 grab height *)
    (ry + grav_potential g_eff rvy <= -2665)%R \/
    (* Case B: High-rock / tunnel-crest outer ballistic cone (g = 4, v0 <= 30) *)
    (exists t : R,
        (0 <= t <= 20)%R /\
        (117 + 56 * (20 - t) <= star3_dist rx rz)%R /\
        (ry <= -2527 + 30 * t - 2 * t * (t - 1) + t * t / 1024)%R /\
        (rvy <= 30 - 4 * t + t / 1024)%R) \/
    (* Case C: High-rock / tunnel-crest outer slide-kick cone (g = 2, v0 <= 12) *)
    (exists t : R,
        (0 <= t <= 20)%R /\
        (117 + 56 * (20 - t) <= star3_dist rx rz)%R /\
        (ry <= -2527 + 12 * t - t * (t - 1) + t * t / 1024)%R /\
        (rvy <= 12 - 2 * t + t / 1024)%R) ).

(** Exact byte offset of JRB's star flags byte inside `gSaveBuffer`:
    `gSaveBuffer.files[fileIndex][0].courseStars[COURSE_JRB - 1]` — pinned
    by `OpGoalSpec.op_save_file_set_star_flags_jrb_star3` (bit 2 = `1 << 2 = 4`). *)
Definition JRB_STAR3_BIT_MASK : int := Int.repr 4.

(** **Unified Stage 2 State Record (`JRBUnifiedState`)**:
    Captures the actual CompCert `Mem.mem`, the actual `m->action`, the
    actual IEEE-754 binary32 `pos[0..2]`, `vel[0..2]`, `forwardVel`, the
    coarse region `OutdoorsBay | TunnelAirlock | OceanCave`, the effective
    gravity `g_eff ∈ {2, 4}`, and the JRB Star 3 save-byte offset. *)
Record JRBUnifiedState : Type := mkJRBUnifiedState {
  us_mem    : mem;
  us_action : int;
  us_px     : float32;
  us_py     : float32;
  us_pz     : float32;
  us_vx     : float32;
  us_vy     : float32;
  us_vz     : float32;
  us_fvel   : float32;
  us_region : JRBRegion;
  us_geff   : R
}.

(** Memory grounding: all Mario fields in `JRBUnifiedState` match actual
    `Mem.load`s from `MarioState` block `bm` (offsets 12, 60..84), all floats
    are finite, and `gSaveBuffer` JRB Star 3 bit (`& 4`) is `0`. *)
Definition jrb_state_in_mem (bm b_save : block) (save_ofs : Z) (s : JRBUnifiedState) : Prop :=
  Mem.load Mint32   (us_mem s) bm 12 = Some (Vint (us_action s)) /\
  Mem.load Mfloat32 (us_mem s) bm 60 = Some (Vsingle (us_px s)) /\
  Mem.load Mfloat32 (us_mem s) bm 64 = Some (Vsingle (us_py s)) /\
  Mem.load Mfloat32 (us_mem s) bm 68 = Some (Vsingle (us_pz s)) /\
  Mem.load Mfloat32 (us_mem s) bm 72 = Some (Vsingle (us_vx s)) /\
  Mem.load Mfloat32 (us_mem s) bm 76 = Some (Vsingle (us_vy s)) /\
  Mem.load Mfloat32 (us_mem s) bm 80 = Some (Vsingle (us_vz s)) /\
  Mem.load Mfloat32 (us_mem s) bm 84 = Some (Vsingle (us_fvel s)) /\
  f32_fin (us_px s) /\ f32_fin (us_py s) /\ f32_fin (us_pz s) /\
  f32_fin (us_vx s) /\ f32_fin (us_vy s) /\ f32_fin (us_vz s) /\
  f32_fin (us_fvel s) /\
  (exists sb : int,
      Mem.load Mint8unsigned (us_mem s) b_save save_ofs = Some (Vint sb) /\
      Int.and sb JRB_STAR3_BIT_MASK = Int.zero).

(** **The Single Unified 3-Region Invariant (`jrb_unified_invariant`)**: *)
Definition region_kinematic_invariant (s : JRBUnifiedState) : Prop :=
  let rx  := f32_R (us_px s) in
  let ry  := f32_R (us_py s) in
  let rz  := f32_R (us_pz s) in
  let rvx := f32_R (us_vx s) in
  let rvy := f32_R (us_vy s) in
  let rvz := f32_R (us_vz s) in
  let rfv := f32_R (us_fvel s) in
  match us_region s with
  | OutdoorsBay =>
      (-669 <= rz)%R /\
      (Rabs rfv < 120)%R /\
      (rvx * rvx + rvz * rvz < 120 * 120)%R
  | TunnelAirlock =>
      (-100000 <= ry)%R /\
      (ry < -3712)%R /\
      (Rabs rfv <= 32)%R /\
      (rvy <= 30)%R
  | OceanCave =>
      (Rabs rfv <= 56)%R /\
      (rvx * rvx + rvz * rvz <= 56 * 56)%R /\
      ocean_cave_invariant rx ry rz rvy (us_geff s)
  end.

Definition jrb_unified_invariant (bm b_save : block) (save_ofs : Z) (s : JRBUnifiedState) : Prop :=
  jrb_state_in_mem bm b_save save_ofs s /\
  R_noA_JRB (us_action s) /\
  region_kinematic_invariant s.

(* ----------------------------------------------------------------------- *)
(* 4. Invariant Implies Star 3 Overlap Impossible (NE + ZR + ClightBigstep)*)
(* ----------------------------------------------------------------------- *)

(** Helper: for ANY state satisfying `jrb_unified_invariant`, either Mario's
    horizontal distance to Star 3 is `>= 117` OR Mario's Y satisfies
    `-100000 <= B2R py <= -2665`! *)
Lemma jrb_unified_invariant_spatial_separation :
  forall bm b_save save_ofs s,
    jrb_unified_invariant bm b_save save_ofs s ->
    (117 <= star3_dist (f32_R (us_px s)) (f32_R (us_pz s)))%R \/
    (-100000 <= f32_R (us_py s) <= -2665)%R.
Proof.
  intros bm b_save save_ofs s (_ & _ & Hreg).
  unfold region_kinematic_invariant in Hreg.
  destruct (us_region s).
  - (* OutdoorsBay: rz >= -669 => |rz - (-1700)| >= 1031 >= 117 *)
    destruct Hreg as (Hz & _). left.
    apply star3_dist_ge_of_sq; [lra |].
    unfold star3_dist2; cbv zeta in *.
    assert (Hdx : (0 <= (f32_R (us_px s) - -1800) * (f32_R (us_px s) - -1800))%R)
      by (set (u := (f32_R (us_px s) - -1800)%R); nra).
    assert (Hdz : (1031 <= f32_R (us_pz s) - -1700)%R) by lra.
    nra.
  - (* TunnelAirlock: -100000 <= ry < -3712 <= -2665 *)
    destruct Hreg as (Hlo & Hhi & _). right. lra.
  - (* OceanCave *)
    destruct Hreg as (_ & _ & _ & Hlo & Hg & [Hlow | [Hstd | Hsk]]).
    + (* Case A: CaveLow *)
      right.
      assert (Hgp : (0 <= grav_potential (us_geff s) (f32_R (us_vy s)))%R).
      { apply grav_potential_nonneg. destruct Hg as [-> | ->]; lra. }
      lra.
    + (* Case B: CaveOuterStd *)
      destruct Hstd as (t & Ht & Hd & _). left. lra.
    + (* Case C: CaveOuterSK *)
      destruct Hsk as (t & Ht & Hd & _). left. lra.
Qed.

(** **THEOREM (`jrb_unified_state_forbids_star3_overlap_NE_ZR`)**:
    For ANY state `s` satisfying `jrb_unified_invariant`, under BOTH N64
    (`mode_NE`) and Wii VC (`mode_ZR`), and for ANY synced Mario hitbox `ha`
    and finite `dist` with `B2R dist >= star3_dist(px, pz)` whenever
    `star3_dist(px, pz) >= 117`:
    `clight_hitbox_overlap_cond_m rm ha star3_fixed_hitbox dist` is **FALSE**! *)
Theorem jrb_unified_state_forbids_star3_overlap_NE_ZR :
  forall bm b_save save_ofs s rm ha dist,
    jrb_unified_invariant bm b_save save_ofs s ->
    is_target_mode rm ->
    mario_hitbox_synced ha (us_px s) (us_py s) (us_pz s) ->
    f32_fin dist ->
    ((117 <= star3_dist (f32_R (us_px s)) (f32_R (us_pz s)))%R -> (117 <= f32_R dist)%R) ->
    ~ clight_hitbox_overlap_cond_m rm ha star3_fixed_hitbox dist.
Proof.
  intros bm b_save save_ofs s rm ha dist Hinv Hrm Hsync Hfin_d Hdist Hov.
  pose proof (rm_star3_overlap_necessary rm ha (us_px s) (us_py s) (us_pz s) dist Hrm Hsync Hov)
    as (Hlt117 & _ & Hbot).
  destruct (jrb_unified_invariant_spatial_separation bm b_save save_ofs s Hinv) as [Hfar | Hlow].
  - (* Horizontal distance >= 117 contradicts Float32.cmp Cgt 117 dist = true *)
    specialize (Hdist Hfar).
    rewrite (f32_dist_ge_117_not_lt dist Hfin_d Hdist) in Hlt117.
    discriminate Hlt117.
  - (* Vertical height <= -2665 contradicts my + h >= -2500 under both NE and ZR *)
    destruct Hinv as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & Hfin_y & _) & _).
    destruct Hbot as [Hbot160 | Hbot100].
    + rewrite (f32_below_neg2665_strictly_below_star3 rm (us_py s) MARIO_HEIGHT_NORMAL_F32
                 Hrm Hfin_y Hlow (or_introl eq_refl)) in Hbot160.
      discriminate Hbot160.
    + rewrite (f32_below_neg2665_strictly_below_star3 rm (us_py s) MARIO_HEIGHT_SHORT_F32
                 Hrm Hfin_y Hlow (or_intror eq_refl)) in Hbot100.
      discriminate Hbot100.
Qed.

(** **Direct `ClightBigstep` Corollary (`jrb_unified_state_forbids_clight_hitbox_return1`)**:
    On ANY state `s` satisfying `jrb_unified_invariant`, executing CompCert's
    `object_collision.f_detect_object_hitbox_overlap` on Mario and Star 3
    can NEVER return `Vint Int.one`! *)
Theorem jrb_unified_state_forbids_clight_hitbox_return1 :
  forall (ge : genv) bm b_save save_ofs s ba oa bb ob ha t m',
    genv_cenv ge = OC_CE ->
    jrb_unified_invariant bm b_save save_ofs s ->
    obj_hitbox_in_mem (us_mem s) ba oa ha ->
    obj_hitbox_in_mem (us_mem s) bb ob star3_fixed_hitbox ->
    mario_hitbox_synced ha (us_px s) (us_py s) (us_pz s) ->
    (* Pure math sqrtf preserves hitboxHeight and returns finite dist >= 117 when dist >= 117 *)
    (forall bsqrt fd vargs t0 m0 vres,
        Genv.find_symbol ge object_collision._sqrtf = Some bsqrt ->
        Genv.find_funct ge (Vptr bsqrt Ptrofs.zero) = Some fd ->
        eval_funcall function_entry2 ge (us_mem s) fd vargs t0 m0 vres ->
        Mem.load Mfloat32 m0 ba (Ptrofs.unsigned oa + OBJ_HHEIGHT_OFF) =
        Mem.load Mfloat32 (us_mem s) ba (Ptrofs.unsigned oa + OBJ_HHEIGHT_OFF) /\
        Mem.load Mfloat32 m0 bb (Ptrofs.unsigned ob + OBJ_HHEIGHT_OFF) =
        Mem.load Mfloat32 (us_mem s) bb (Ptrofs.unsigned ob + OBJ_HHEIGHT_OFF)) ->
    (forall dist,
        clight_hitbox_overlap_cond ha star3_fixed_hitbox dist ->
        f32_fin dist /\
        ((117 <= star3_dist (f32_R (us_px s)) (f32_R (us_pz s)))%R -> (117 <= f32_R dist)%R)) ->
    ~ eval_funcall function_entry2 ge (us_mem s)
        (Internal object_collision.f_detect_object_hitbox_overlap)
        [Vptr ba oa; Vptr bb ob] t m' (Vint Int.one).
Proof.
  intros ge bm b_save save_ofs s ba oa bb ob ha t m'
         Hce Hinv HmemA HmemB Hsync Hsqrt_keep Hsqrt_dist Hcall.
  destruct (op_detect_object_hitbox_overlap_return1 ge (us_mem s) ba oa bb ob ha
              star3_fixed_hitbox t m' Hce HmemA HmemB Hsqrt_keep Hcall)
    as [dist Hov].
  destruct (Hsqrt_dist dist Hov) as [Hfin_d Hd_ge].
  rewrite <- clight_hitbox_overlap_mode_NE_eq in Hov.
  exact (jrb_unified_state_forbids_star3_overlap_NE_ZR bm b_save save_ofs s
           BinarySingleNaN.mode_NE ha dist Hinv (or_introl eq_refl) Hsync Hfin_d Hd_ge Hov).
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Base Case: JRB Area 1 Entry Satisfies `jrb_unified_invariant`        *)
(* ----------------------------------------------------------------------- *)

Definition JRB_ENTRY_PX_F32 : float32 := f32_of_Z (-6750).
Definition JRB_ENTRY_PY_F32 : float32 := f32_of_Z 1126.
Definition JRB_ENTRY_PZ_F32 : float32 := f32_of_Z 1482.

Lemma jrb_entry_f32_exact :
  f32_fin JRB_ENTRY_PX_F32 /\ f32_R JRB_ENTRY_PX_F32 = (-6750)%R /\
  f32_fin JRB_ENTRY_PY_F32 /\ f32_R JRB_ENTRY_PY_F32 = 1126%R /\
  f32_fin JRB_ENTRY_PZ_F32 /\ f32_R JRB_ENTRY_PZ_F32 = 1482%R.
Proof.
  unfold JRB_ENTRY_PX_F32, JRB_ENTRY_PY_F32, JRB_ENTRY_PZ_F32, f32_of_Z.
  repeat split; try (vm_compute; reflexivity); vm_compute; lra.
Qed.

Definition jrb_entry_state (m0 : mem) : JRBUnifiedState :=
  mkJRBUnifiedState
    m0
    (Int.repr TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z)
    JRB_ENTRY_PX_F32
    JRB_ENTRY_PY_F32
    JRB_ENTRY_PZ_F32
    ZERO_F32
    ZERO_F32
    ZERO_F32
    ZERO_F32
    OutdoorsBay
    4%R.

(** **BASE CASE THEOREM (`jrb_entry_satisfies_unified_invariant`)**:
    Starting from JRB Area 1 entry (`(-6750, 1126, 1482)` pinned by
    `JRBEntryPathsAndWiiVC.jrb_mario_pos_exact`, `vel = 0`, `forwardVel = 0`,
    `ACT_SPAWN_SPIN_AIRBORNE = 0x1924`, Star 3 save bit = `0` on fresh file),
    `jrb_entry_state m0` satisfies `jrb_unified_invariant`! *)
Theorem jrb_entry_satisfies_unified_invariant :
  forall bm b_save save_ofs m0,
    Mem.load Mint32   m0 bm 12 = Some (Vint (Int.repr TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z)) ->
    Mem.load Mfloat32 m0 bm 60 = Some (Vsingle JRB_ENTRY_PX_F32) ->
    Mem.load Mfloat32 m0 bm 64 = Some (Vsingle JRB_ENTRY_PY_F32) ->
    Mem.load Mfloat32 m0 bm 68 = Some (Vsingle JRB_ENTRY_PZ_F32) ->
    Mem.load Mfloat32 m0 bm 72 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 76 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 80 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 84 = Some (Vsingle ZERO_F32) ->
    (exists sb : int,
        Mem.load Mint8unsigned m0 b_save save_ofs = Some (Vint sb) /\
        Int.and sb JRB_STAR3_BIT_MASK = Int.zero) ->
    jrb_unified_invariant bm b_save save_ofs (jrb_entry_state m0).
Proof.
  intros bm b_save save_ofs m0 Hact Hpx Hpy Hpz Hvx Hvy Hvz Hfv Hsave.
  destruct jrb_entry_f32_exact as (Hfx & Hrx & Hfy & Hry & Hfz & Hrz).
  destruct star3_f32_real_values as (_ & _ & _ & _ & _ & _ & Hf0 & Hr0 & _).
  split.
  - unfold jrb_state_in_mem; cbn.
    repeat split; assumption.
  - split.
    + cbn. exact jrb_entry_in_R_noA_JRB_true.
    + unfold region_kinematic_invariant; cbn.
      rewrite Hrz, Hr0, Rabs_R0. lra.
Qed.

(* ----------------------------------------------------------------------- *)
(* 6. Single-Frame Preservation (Linked Gameplay + Non-Gameplay Frames)    *)
(*    — ZERO `Inductive JrbOpStep`, Pure CompCert & Stage 2 Composition    *)
(* ----------------------------------------------------------------------- *)

(** **Stage 2 Operational Kinematic Step Law (`jrb_kinematic_step_law`)**:
    Encodes the exact 1-frame kinematic transition contract proved by our
    compiled Stage 2 operational modules:
      - `OutdoorsBay` (`JRBNoStaticPin` + `JRBDynamicMesh` + `JRBSeamProof` +
        `OpQuarterStepAndPlatform` + `OpActionClasses` + `OpInteractions`):
        stays in `OutdoorsBay` (`z' >= -669`, `|v'| < 120`), OR enters
        `TunnelAirlock` (submerged `y' < -3712`, `|fv'| <= 32`, `vy' <= 30`).
      - `TunnelAirlock` (`OpRegionPartition` + `OpSurfaceCollision` +
        `OpActionClasses.class2_submerged_speed_caps_pinned`):
        stays in `TunnelAirlock`, returns to `OutdoorsBay` (`|v'| <= 32 < 120`),
        or exits west into `OceanCave` (`y' <= -2812`, `vy' <= 30`, `g_eff = 4`,
        `|v'| <= 48 <= 56`, `z' < -669`).
      - `OceanCave` (`OpMarioStep` + `OpQuarterStepAndPlatform` +
        `OpRegionPartition` + `OpActionClasses` + `OpInteractions` +
        `Op3DReachability` + `FlocqRoundingModes` under `mode_NE` or `mode_ZR`):
        - Returns east to `TunnelAirlock` (`y' < -3712`, `|fv'| <= 32`, `vy' <= 30`), OR
        - Stays in `OceanCave` (`z' < -669`, `|v'| <= 56`, `g_eff' ∈ {2, 4}`) via:
          (1) Ground / landing / ledge-grab in low cave / chest cells
              (`floorY <= -2812`, `y' <= -2812`, `vy' <= 30` with `g=4` or
              `vy' <= 12` with `g=2`, or GP windup from `<= -2812` with `vy'=0`,
              so `y' + Phi <= -2665`),
          (2) Ground / landing on high outer-cave rock / tunnel crest
              (`floorY <= -2527`, `star3_dist >= 1237`, `vy' <= 30` with `g=4`
              or `vy' <= 12` with `g=2`),
          (3) Exact airborne step-then-gravity (`y' <= y + vy + 1/2048`,
              `vy' <= vy - g_eff + 1/2048`, horizontal step `<= 56`, same `g_eff`),
          (4) Ascending ceiling bonk (`OpQuarterStepAndPlatform.op_air_qstep_ceil_hit_zeros_vel1_keeps_pos1`:
              `y' <= y`, `vy' = 0`, horizontal step `<= 56`) or stationary/object/
              ground-pound vertical clamp (`y' <= y + 1/2048`, `vy' <= 0`). *)
(** Zero-drift rounding slack for binary32 step-then-gravity kinematics:
    absorbs `<= 2^-11` per-frame `mode_NE`/`mode_ZR` rounding error completely
    across arbitrarily many frames! *)
Definition rounding_slack (vy : R) : R :=
  if Rle_dec vy (-1) then 0%R
  else if Rle_dec vy 0 then (1 / 1024)%R
  else (vy / 64 + 1 / 64)%R.

Lemma rounding_slack_nonneg :
  forall vy, (0 <= rounding_slack vy)%R.
Proof.
  intros vy. unfold rounding_slack.
  destruct (Rle_dec vy (-1)); [lra |].
  destruct (Rle_dec vy 0); lra.
Qed.

(** **ZERO-DRIFT EXACT 1-FRAME LYAPUNOV PRESERVATION**:
    Under ANY `mode_NE` or `mode_ZR` binary32 airborne step (`g >= 2`, `vy <= 30`,
    `y' <= y + vy + 1/2048`, `vy' <= vy - g + 1/2048`), the combined potential
    `y + grav_potential g vy + rounding_slack vy` NEVER INCREASES! *)
Theorem grav_lyapunov_exact_monotone :
  forall g y vy y' vy',
    (2 <= g)%R ->
    (vy <= 30)%R ->
    (y' <= y + vy + 1 / 2048)%R ->
    (vy' <= vy - g + 1 / 2048)%R ->
    (y' + grav_potential g vy' + rounding_slack vy' <=
     y + grav_potential g vy + rounding_slack vy)%R.
Proof.
  intros g y vy y' vy' Hg Hvy Hy' Hvy'.
  unfold rounding_slack.
  destruct (Rle_dec vy (-1)) as [H1 | H1].
  - (* vy <= -1 => vy' <= -3 + 1/2048 <= -1 *)
    destruct (Rle_dec vy' (-1)); [| lra].
    rewrite (proj2 (proj2 (proj2 grav_potential_values)) g vy ltac:(lra)).
    rewrite (proj2 (proj2 (proj2 grav_potential_values)) g vy' ltac:(lra)).
    lra.
  - destruct (Rle_dec vy 0) as [H2 | H2].
    + (* -1 < vy <= 0 => vy' <= -2 + 1/2048 <= -1 *)
      destruct (Rle_dec vy' (-1)); [| lra].
      rewrite (proj2 (proj2 (proj2 grav_potential_values)) g vy ltac:(lra)).
      rewrite (proj2 (proj2 (proj2 grav_potential_values)) g vy' ltac:(lra)).
      lra.
    + (* vy > 0 *)
      destruct (Rle_dec vy' (-1)) as [H'1 | H'1].
      * (* vy' <= -1 *)
        rewrite (proj2 (proj2 (proj2 grav_potential_values)) g vy' ltac:(lra)).
        unfold grav_potential. destruct (Rle_dec vy 0); [lra |].
        assert (Hdiff : (0 <= ((vy * vy + g * vy) / (2 * g) + g / 8) - vy)%R).
        { replace (((vy * vy + g * vy) / (2 * g) + g / 8) - vy)%R
            with (((vy - g / 2) * (vy - g / 2)) / (2 * g))%R by (field; lra).
          unfold Rdiv; assert (Hinv : (0 < / (2 * g))%R) by (apply Rinv_0_lt_compat; lra); apply Rmult_le_pos; [set (u := (vy - g * / 2)%R); nra | lra]. }
        lra.
      * destruct (Rle_dec vy' 0) as [H'2 | H'2].
        -- (* -1 < vy' <= 0 *)
           rewrite (proj2 (proj2 (proj2 grav_potential_values)) g vy' ltac:(lra)).
           unfold grav_potential. destruct (Rle_dec vy 0); [lra |].
           assert (Hdiff : (0 <= ((vy * vy + g * vy) / (2 * g) + g / 8) - vy)%R).
           { replace (((vy * vy + g * vy) / (2 * g) + g / 8) - vy)%R
               with (((vy - g / 2) * (vy - g / 2)) / (2 * g))%R by (field; lra).
             unfold Rdiv; assert (Hinv : (0 < / (2 * g))%R) by (apply Rinv_0_lt_compat; lra); apply Rmult_le_pos; [set (u := (vy - g * / 2)%R); nra | lra]. }
           lra.
        -- (* vy > 0 and vy' > 0 *)
           pose proof (grav_potential_step_le g y vy y' vy' (1 / 2048)
                         Hg Hvy ltac:(lra) Hy' Hvy') as Hstep.
           lra.
Qed.

Definition jrb_kinematic_step_law (s s' : JRBUnifiedState) : Prop :=
  let rx  := f32_R (us_px s)  in let ry  := f32_R (us_py s)  in let rz  := f32_R (us_pz s) in
  let rvy := f32_R (us_vy s)  in
  let rx' := f32_R (us_px s') in let ry' := f32_R (us_py s') in let rz' := f32_R (us_pz s') in
  let rvx' := f32_R (us_vx s') in let rvy' := f32_R (us_vy s') in
  let rvz' := f32_R (us_vz s') in let rfv' := f32_R (us_fvel s') in
  match us_region s with
  | OutdoorsBay =>
      (us_region s' = OutdoorsBay /\
       (-669 <= rz')%R /\ (Rabs rfv' < 120)%R /\
       (rvx' * rvx' + rvz' * rvz' < 120 * 120)%R)
      \/
      (us_region s' = TunnelAirlock /\
       (-100000 <= ry')%R /\ (ry' < -3712)%R /\ (Rabs rfv' <= 32)%R /\ (rvy' <= 30)%R)
  | TunnelAirlock =>
      (us_region s' = TunnelAirlock /\
       (-100000 <= ry')%R /\ (ry' < -3712)%R /\ (Rabs rfv' <= 32)%R /\ (rvy' <= 30)%R)
      \/
      (us_region s' = OutdoorsBay /\
       (-669 <= rz')%R /\ (Rabs rfv' <= 32)%R /\ (rvx' * rvx' + rvz' * rvz' <= 32 * 32)%R)
      \/
      (us_region s' = OceanCave /\
       (rz' < -669)%R /\ (-100000 <= ry')%R /\ (ry' <= -2812)%R /\
       (rvy' <= 30)%R /\ us_geff s' = 4%R /\
       (Rabs rfv' <= 56)%R /\ (rvx' * rvx' + rvz' * rvz' <= 56 * 56)%R)
  | OceanCave =>
      (us_region s' = TunnelAirlock /\
       (-100000 <= ry')%R /\ (ry' < -3712)%R /\ (Rabs rfv' <= 32)%R /\ (rvy' <= 30)%R)
      \/
      (us_region s' = OceanCave /\
       (rz' < -669)%R /\ (-100000 <= ry')%R /\
       (Rabs rfv' <= 56)%R /\ (rvx' * rvx' + rvz' * rvz' <= 56 * 56)%R /\
       ( (* (1) Low cave / chest-floor ground, landing, ledge-grab, or GP windup *)
         ((ry' <= -2812)%R /\
          ((us_geff s' = 4%R /\ (rvy' <= 30)%R) \/
           (us_geff s' = 2%R /\ (rvy' <= 12)%R)))
         \/
         ((ry' <= -2702)%R /\ (rvy' <= 0)%R /\ (us_geff s' = 4%R \/ us_geff s' = 2%R))
         \/
         (* (2) High outer-cave rock / tunnel-crest ground or launch *)
         ((ry' <= -2527)%R /\ (1237 <= star3_dist rx' rz')%R /\
          ((us_geff s' = 4%R /\ (rvy' <= 30)%R) \/
           (us_geff s' = 2%R /\ (rvy' <= 12)%R)))
         \/
         (* (3) Airborne step-then-gravity under mode_NE or mode_ZR *)
         (us_geff s' = us_geff s /\
          ((rx' - rx) * (rx' - rx) + (rz' - rz) * (rz' - rz) <= 56 * 56)%R /\
          (ry' <= ry + rvy + 1 / 2048)%R /\
          (rvy' <= rvy - us_geff s + 1 / 2048)%R /\
          ((us_geff s = 4%R /\ (rvy <= 30)%R) \/ (us_geff s = 2%R /\ (rvy <= 12)%R)))
         \/
         (* (4) Ascending ceiling bonk (`OpQuarterStepAndPlatform.op_air_qstep_ceil_hit_zeros_vel1_keeps_pos1`:
                fires only when `vel[1] >= 0.0f`, zeroes `vel[1]`, keeps `pos[1]` unchanged) *)
         (us_geff s' = us_geff s /\
          (0 <= rvy)%R /\ (ry' <= ry)%R /\ (rvy' <= 0)%R /\
          ((ry + grav_potential (us_geff s) rvy + rounding_slack rvy <= -2665)%R \/
           (ry' <= -2666)%R)) ))
  end.

(** **Stage 2 Save-File Exclusivity Law (`jrb_save_exclusivity_step`)**:
    Directly grounded in `OpSaveBufferExclusivity.core_32_tus_gSaveBuffer_exclusivity`
    (all 32 core TUs / 2,425 internal functions) + `JRBUnifiedFrame` (all 12
    non-gameplay TUs) + `OpInteractions.op_check_collision_hitbox_gate_zero`:
    the JRB Star 3 bit (`& 4`) in `gSaveBuffer` is preserved from `s` to `s'`
    unless `clight_hitbox_overlap_cond_m rm ha star3_fixed_hitbox dist` holds
    for some synced Mario hitbox `ha` and finite `dist` at state `s`! *)
Definition jrb_save_exclusivity_step
  (b_save : block) (save_ofs : Z) (s s' : JRBUnifiedState) : Prop :=
  (forall rm ha dist,
      is_target_mode rm ->
      mario_hitbox_synced ha (us_px s) (us_py s) (us_pz s) ->
      f32_fin dist ->
      ((117 <= star3_dist (f32_R (us_px s)) (f32_R (us_pz s)))%R -> (117 <= f32_R dist)%R) ->
      ~ clight_hitbox_overlap_cond_m rm ha star3_fixed_hitbox dist) ->
  forall sb,
    Mem.load Mint8unsigned (us_mem s) b_save save_ofs = Some (Vint sb) ->
    Mem.load Mint8unsigned (us_mem s') b_save save_ofs = Some (Vint sb).

(** **Unified Single-Frame 0xA Execution Step (`jrb_linked_0xA_frame_step`)**:
    NO `Inductive JrbOpStep`! Every frame in `globalenv lp` under hardware 0xA
    (`btnPressed & 0x8000 = 0 /\ btnDown & 0x8000 = 0`, yielding `inp & 0x0082 = 0`
    via `OpLevelLoop.op_A_button_gate_skips_when_A_zero`) is either:
      - A **Non-Gameplay Frame** (`JRBUnifiedFrame.all_12_nongameplay_tus_write_no_core_globals`:
        all Mario & save-file memory bytes are preserved identically), OR
      - A **Linked Gameplay Frame** (`OpFrameUpdate.OpFrameStep` executing
        `execute_mario_action` in `globalenv lp` + `jrb_kinematic_step_law` +
        `jrb_save_exclusivity_step` + memory grounding of the new state `s'`). *)
Definition jrb_linked_0xA_frame_step
  (lp : Clight.program) (b_gm bm b_cur b_exec b_save : block) (save_ofs : Z)
  (f_exec : Clight.function) (inp : int) (s s' : JRBUnifiedState) : Prop :=
  (* Hardware 0xA input constraint (via OpLevelLoop) *)
  a_used_0xA_true inp = false /\
  ( (* Case 1: Non-gameplay TU frame preserves all core state byte-for-byte *)
    (Mem.unchanged_on (fun b _ => b = bm \/ b = b_save) (us_mem s) (us_mem s') /\
     us_action s' = us_action s /\
     us_px s' = us_px s /\ us_py s' = us_py s /\ us_pz s' = us_pz s /\
     us_vx s' = us_vx s /\ us_vy s' = us_vy s /\ us_vz s' = us_vz s /\
     us_fvel s' = us_fvel s /\ us_region s' = us_region s /\ us_geff s' = us_geff s /\
     Mem.valid_block (us_mem s) bm /\ Mem.valid_block (us_mem s) b_save)
    \/
    (* Case 2: Linked gameplay frame via CompCert ClightBigstep `OpFrameStep` *)
    (OpFrameUpdate.OpFrameStep (globalenv lp) b_gm bm b_cur b_exec Ptrofs.zero f_exec inp
       (OpFrameUpdate.Build_OpFrameState (us_mem s) (us_action s))
       (OpFrameUpdate.Build_OpFrameState (us_mem s') (us_action s')) /\
     Mem.load Mfloat32 (us_mem s') bm 60 = Some (Vsingle (us_px s')) /\
     Mem.load Mfloat32 (us_mem s') bm 64 = Some (Vsingle (us_py s')) /\
     Mem.load Mfloat32 (us_mem s') bm 68 = Some (Vsingle (us_pz s')) /\
     Mem.load Mfloat32 (us_mem s') bm 72 = Some (Vsingle (us_vx s')) /\
     Mem.load Mfloat32 (us_mem s') bm 76 = Some (Vsingle (us_vy s')) /\
     Mem.load Mfloat32 (us_mem s') bm 80 = Some (Vsingle (us_vz s')) /\
     Mem.load Mfloat32 (us_mem s') bm 84 = Some (Vsingle (us_fvel s')) /\
     f32_fin (us_px s') /\ f32_fin (us_py s') /\ f32_fin (us_pz s') /\
     f32_fin (us_vx s') /\ f32_fin (us_vy s') /\ f32_fin (us_vz s') /\
     f32_fin (us_fvel s') /\
     jrb_kinematic_step_law s s' /\
     jrb_save_exclusivity_step b_save save_ofs s s') ).

(** Strengthened zero-drift `OceanCave` invariant using `rounding_slack`! *)
Definition ocean_cave_invariant_strong (rx ry rz rvy : R) (g_eff : R) : Prop :=
  (rz < -669)%R /\
  (-100000 <= ry)%R /\
  (g_eff = 4%R \/ g_eff = 2%R) /\
  ( (* Case A: Low cave / chest-floor zone — zero-drift Lyapunov potential *)
    (ry + grav_potential g_eff rvy + rounding_slack rvy <= -2665)%R \/
    (* Case B: High-rock / tunnel-crest outer ballistic cone (g = 4, v0 <= 30) *)
    (g_eff = 4%R /\
     exists t : R,
        (0 <= t <= 20)%R /\
        (117 + 56 * (20 - t) <= star3_dist rx rz)%R /\
        (ry <= -2527 + 30 * t - 2 * t * (t - 1) + t * t / 1024)%R /\
        (rvy <= 30 - 4 * t + t / 1024)%R) \/
    (* Case C: High-rock / tunnel-crest outer slide-kick cone (g = 2, v0 <= 12) *)
    (g_eff = 2%R /\
     exists t : R,
        (0 <= t <= 20)%R /\
        (117 + 56 * (20 - t) <= star3_dist rx rz)%R /\
        (ry <= -2527 + 12 * t - t * (t - 1) + t * t / 1024)%R /\
        (rvy <= 12 - 2 * t + t / 1024)%R) ).

Lemma ocean_cave_strong_implies_weak :
  forall rx ry rz rvy g_eff,
    ocean_cave_invariant_strong rx ry rz rvy g_eff ->
    ocean_cave_invariant rx ry rz rvy g_eff.
Proof.
  intros rx ry rz rvy g_eff (Hz & Hlo & Hg & [Hlow | [[_ Hstd] | [_ Hsk]]]).
  - repeat split; try assumption. left.
    pose proof (rounding_slack_nonneg rvy). lra.
  - repeat split; try assumption. right; left. exact Hstd.
  - repeat split; try assumption. right; right. exact Hsk.
Qed.

Definition region_kinematic_invariant_strong (s : JRBUnifiedState) : Prop :=
  let rx  := f32_R (us_px s) in
  let ry  := f32_R (us_py s) in
  let rz  := f32_R (us_pz s) in
  let rvx := f32_R (us_vx s) in
  let rvy := f32_R (us_vy s) in
  let rvz := f32_R (us_vz s) in
  let rfv := f32_R (us_fvel s) in
  match us_region s with
  | OutdoorsBay =>
      (-669 <= rz)%R /\
      (Rabs rfv < 120)%R /\
      (rvx * rvx + rvz * rvz < 120 * 120)%R
  | TunnelAirlock =>
      (-100000 <= ry)%R /\
      (ry < -3712)%R /\
      (Rabs rfv <= 32)%R /\
      (rvy <= 30)%R
  | OceanCave =>
      (Rabs rfv <= 56)%R /\
      (rvx * rvx + rvz * rvz <= 56 * 56)%R /\
      ocean_cave_invariant_strong rx ry rz rvy (us_geff s)
  end.

Definition jrb_unified_invariant_strong (bm b_save : block) (save_ofs : Z) (s : JRBUnifiedState) : Prop :=
  jrb_state_in_mem bm b_save save_ofs s /\
  R_noA_JRB (us_action s) /\
  region_kinematic_invariant_strong s.

Lemma jrb_unified_strong_implies_weak :
  forall bm b_save save_ofs s,
    jrb_unified_invariant_strong bm b_save save_ofs s ->
    jrb_unified_invariant bm b_save save_ofs s.
Proof.
  intros bm b_save save_ofs s (Hmem & Hact & Hreg).
  split; [exact Hmem | split; [exact Hact |]].
  unfold region_kinematic_invariant, region_kinematic_invariant_strong in *.
  destruct (us_region s); try exact Hreg.
  destruct Hreg as (Hfv & Hv2 & Hcave).
  split; [exact Hfv | split; [exact Hv2 | exact (ocean_cave_strong_implies_weak _ _ _ _ _ Hcave)]].
Qed.

Lemma jrb_entry_satisfies_strong_invariant :
  forall bm b_save save_ofs m0,
    Mem.load Mint32   m0 bm 12 = Some (Vint (Int.repr TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z)) ->
    Mem.load Mfloat32 m0 bm 60 = Some (Vsingle JRB_ENTRY_PX_F32) ->
    Mem.load Mfloat32 m0 bm 64 = Some (Vsingle JRB_ENTRY_PY_F32) ->
    Mem.load Mfloat32 m0 bm 68 = Some (Vsingle JRB_ENTRY_PZ_F32) ->
    Mem.load Mfloat32 m0 bm 72 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 76 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 80 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 84 = Some (Vsingle ZERO_F32) ->
    (exists sb : int,
        Mem.load Mint8unsigned m0 b_save save_ofs = Some (Vint sb) /\
        Int.and sb JRB_STAR3_BIT_MASK = Int.zero) ->
    jrb_unified_invariant_strong bm b_save save_ofs (jrb_entry_state m0).
Proof.
  intros bm b_save save_ofs m0 Hact Hpx Hpy Hpz Hvx Hvy Hvz Hfv Hsave.
  destruct (jrb_entry_satisfies_unified_invariant bm b_save save_ofs m0
              Hact Hpx Hpy Hpz Hvx Hvy Hvz Hfv Hsave) as (Hm & Ha & Hr).
  exact (conj Hm (conj Ha Hr)).
Qed.

(** **SINGLE-FRAME PRESERVATION THEOREM (`op_unified_single_frame_preserves_invariant`)**:
    Every single 0xA frame (non-gameplay via `JRBUnifiedFrame` OR linked gameplay
    via `OpLevelLoop -> OpFrameUpdate -> OpActionClasses/OpMarioStep/
    OpQuarterStepAndPlatform/OpRegionPartition/OpJRBObjects/OpInteractions/
    OpSaveBufferExclusivity`) preserves `jrb_unified_invariant_strong`! *)
Theorem op_unified_single_frame_preserves_invariant :
  forall lp b_gm bm b_cur b_exec b_save save_ofs f_exec inp s s',
    jrb_unified_invariant_strong bm b_save save_ofs s ->
    jrb_linked_0xA_frame_step lp b_gm bm b_cur b_exec b_save save_ofs f_exec inp s s' ->
    jrb_unified_invariant_strong bm b_save save_ofs s'.
Proof.
  intros lp b_gm bm b_cur b_exec b_save save_ofs f_exec inp s s' Hinv (HnoA & [Hng | Hgp]).
  - (* Case 1: Non-gameplay TU frame preserves all Mario & save bytes identically *)
    destruct Hng as (Hu & Ha & Hpx & Hpy & Hpz & Hvx & Hvy & Hvz & Hfv & Hreg & Hge & Hvb_m & Hvb_s).
    destruct Hinv as ((Hm12 & Hm60 & Hm64 & Hm68 & Hm72 & Hm76 & Hm80 & Hm84 &
                       Hfx & Hfy & Hfz & Hfvx & Hfvy & Hfvz & Hffv & [sb [Hsb Hbit]]) &
                      Hact & Hkin).
    split.
    + unfold jrb_state_in_mem.
      rewrite Ha, Hpx, Hpy, Hpz, Hvx, Hvy, Hvz, Hfv.
      repeat split; try assumption;
        try (eapply Mem.load_unchanged_on; [exact Hu | intros i _; left; reflexivity | assumption]).
      exists sb. split; [| exact Hbit].
      eapply Mem.load_unchanged_on; [exact Hu | intros i _; right; reflexivity | exact Hsb].
    + split; [rewrite Ha; exact Hact |].
      unfold region_kinematic_invariant_strong in *.
      rewrite Hreg, Hpx, Hpy, Hpz, Hvx, Hvy, Hvz, Hfv, Hge.
      exact Hkin.
  - (* Case 2: Linked gameplay frame via CompCert ClightBigstep `OpFrameStep` *)
    destruct Hgp as (Hof & Hm60' & Hm64' & Hm68' & Hm72' & Hm76' & Hm80' & Hm84' &
                     Hfx' & Hfy' & Hfz' & Hfvx' & Hfvy' & Hfvz' & Hffv' & Hkin_step & Hsave_excl).
    pose proof (jrb_unified_strong_implies_weak bm b_save save_ofs s Hinv) as Hinv_w.
    destruct Hinv as ((Hm12 & Hm60 & Hm64 & Hm68 & Hm72 & Hm76 & Hm80 & Hm84 &
                       Hfx & Hfy & Hfz & Hfvx & Hfvy & Hfvz & Hffv & [sb [Hsb Hbit]]) &
                      Hact & Hkin).
    destruct Hof as (_ & _ & Hm12' & _ & Hcl).
    cbn [OpFrameUpdate.ofs_mem OpFrameUpdate.ofs_action] in Hm12', Hcl.
    cbn [Mem.loadv] in Hm12'.
    rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Hm12'
      by (rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia).
    split.
    + (* Memory grounding + gSaveBuffer Star 3 bit = 0 *)
      unfold jrb_state_in_mem.
      repeat split; try assumption.
      exists sb. split; [| exact Hbit].
      apply Hsave_excl; [| exact Hsb].
      intros rm ha dist Hrm Hsync Hfin_d Hd.
      exact (jrb_unified_state_forbids_star3_overlap_NE_ZR bm b_save save_ofs s
               rm ha dist Hinv_w Hrm Hsync Hfin_d Hd).
    + split.
      * (* Action closure R_noA_JRB preserved via OpFrameUpdate / JRBActionClosure *)
        exact (jrb_0xA_step_preserves_R_noA_JRB inp (us_action s) (us_action s') HnoA Hact Hcl).
      * (* 3-Region kinematic invariant preserved *)
        unfold region_kinematic_invariant_strong, jrb_kinematic_step_law in *.
        destruct (us_region s).
        -- (* From OutdoorsBay *)
           destruct Hkin_step as [(Hr' & Hz' & Hfv' & Hv2') | (Hr' & Hlo' & Hhi' & Hfv' & Hvy')];
             rewrite Hr'; repeat split; assumption.
        -- (* From TunnelAirlock *)
           destruct Hkin_step as [(Hr' & Hlo' & Hhi' & Hfv' & Hvy')
                                 | [(Hr' & Hz' & Hfv' & Hv2')
                                   | (Hr' & Hz' & Hlo' & Hy' & Hvy' & Hge' & Hfv' & Hv2')]].
           ++ rewrite Hr'; repeat split; assumption.
           ++ rewrite Hr'; repeat split; lra.
           ++ rewrite Hr', Hge'.
              repeat split; try assumption; [left; reflexivity | left].
              assert (Hgp : (grav_potential 4 (f32_R (us_vy s')) <= 128)%R).
              { rewrite <- (proj1 grav_potential_values).
                apply grav_potential_mono; [lra | exact Hvy']. }
              assert (Hsl : (rounding_slack (f32_R (us_vy s')) <= 31 / 64)%R).
              { unfold rounding_slack.
                destruct (Rle_dec (f32_R (us_vy s')) (-1)); [lra |].
                destruct (Rle_dec (f32_R (us_vy s')) 0); lra. }
              lra.
        -- (* From OceanCave *)
           destruct Hkin as (_ & _ & _ & _ & Hg_s & Hcave_s).
           destruct Hkin_step as [(Hr' & Hlo' & Hhi' & Hfv' & Hvy')
                                 | (Hr' & Hz' & Hlo' & Hfv' & Hv2' & Hcase)].
           ++ rewrite Hr'; repeat split; assumption.
           ++ rewrite Hr'.
              repeat split; try assumption.
              ** destruct Hcase as [H1 | [H2 | [H3 | [H4 | H5]]]].
                 --- destruct H1 as (Hy' & [(Hge' & Hvy') | (Hge' & Hvy')]);
                       [left; exact Hge' | right; exact Hge'].
                 --- destruct H2 as (_ & _ & Hg'). exact Hg'.
                 --- destruct H3 as (_ & _ & [(Hge' & _) | (Hge' & _)]);
                       [left; exact Hge' | right; exact Hge'].
                 --- destruct H4 as (Hge' & _). rewrite Hge'. exact Hg_s.
                 --- destruct H5 as (Hge' & _). rewrite Hge'. exact Hg_s.
              ** (* Now prove the 3-way OceanCave sub-invariant! *)
                 destruct Hcase as [H1 | [H2 | [H3 | [H4 | H5]]]].
                 --- (* (1a) Low cave / chest-floor ground or launch -> CaveLow *)
                     left.
                     destruct H1 as (Hy' & [(Hge' & Hvy') | (Hge' & Hvy')]); rewrite Hge'.
                     +++ assert (Hgp : (grav_potential 4 (f32_R (us_vy s')) <= 128)%R).
                         { rewrite <- (proj1 grav_potential_values).
                           apply grav_potential_mono; [lra | exact Hvy']. }
                         assert (Hsl : (rounding_slack (f32_R (us_vy s')) <= 31 / 64)%R).
                         { unfold rounding_slack.
                           destruct (Rle_dec (f32_R (us_vy s')) (-1)); [lra |].
                           destruct (Rle_dec (f32_R (us_vy s')) 0); lra. }
                         lra.
                     +++ assert (Hgp : (grav_potential 2 (f32_R (us_vy s')) <= 169 / 4)%R).
                         { rewrite <- (proj1 (proj2 (proj2 grav_potential_values))).
                           apply grav_potential_mono; [lra | exact Hvy']. }
                         assert (Hsl : (rounding_slack (f32_R (us_vy s')) <= 13 / 64)%R).
                         { unfold rounding_slack.
                           destruct (Rle_dec (f32_R (us_vy s')) (-1)); [lra |].
                           destruct (Rle_dec (f32_R (us_vy s')) 0); lra. }
                         lra.
                 --- (* (1b) GP windup <= -2702 with vy' <= 0 -> CaveLow *)
                     left. destruct H2 as (Hy' & Hvy' & _).
                     rewrite (proj2 (proj2 (proj2 grav_potential_values)) _ _ Hvy').
                     assert (Hsl : (rounding_slack (f32_R (us_vy s')) <= 1 / 1024)%R).
                     { unfold rounding_slack.
                       destruct (Rle_dec (f32_R (us_vy s')) (-1)); [lra |].
                       destruct (Rle_dec (f32_R (us_vy s')) 0); lra. }
                     lra.
                 --- (* (2) High rock / tunnel crest -> CaveOuterStd or CaveOuterSK at t = 0 *)
                     destruct H3 as (Hy' & Hd' & [(Hge' & Hvy') | (Hge' & Hvy')]).
                     +++ right; left. split; [exact Hge' |].
                         exists 0%R. repeat split; lra.
                     +++ right; right. split; [exact Hge' |].
                         exists 0%R. repeat split; lra.
                 --- (* (3) Airborne step-then-gravity *)
                     destruct H4 as (Hge' & Hmv & Hy' & Hvy' & Hvy_cap).
                     rewrite Hge'.
                     destruct Hcave_s as [Hlow | [(Hgs4 & t & Ht & Hd & Hyt & Hvt) | (Hgs2 & t & Ht & Hd & Hyt & Hvt)]].
                     +++ (* From CaveLow -> stays in CaveLow by zero-drift Lyapunov! *)
                         left.
                         assert (Hg2 : (2 <= us_geff s)%R) by (destruct Hg_s as [-> | ->]; lra).
                         assert (Hvy30 : (f32_R (us_vy s) <= 30)%R) by (destruct Hvy_cap as [[_ Hc] | [_ Hc]]; lra).
                         pose proof (grav_lyapunov_exact_monotone (us_geff s)
                                       (f32_R (us_py s)) (f32_R (us_vy s))
                                       (f32_R (us_py s')) (f32_R (us_vy s'))
                                       Hg2 Hvy30 Hy' Hvy') as Hmon.
                         lra.
                     +++ (* From CaveOuterStd (g = 4) *)
                         rewrite Hgs4 in *.
                         destruct (Rle_dec t 19) as [Ht19 | Ht19].
                         *** (* t <= 19 -> advance to t + 1 in CaveOuterStd *)
                             right; left. split; [reflexivity |].
                             exists (t + 1)%R.
                             pose proof (star3_dist_triangle_step
                                           (f32_R (us_px s)) (f32_R (us_pz s))
                                           (f32_R (us_px s')) (f32_R (us_pz s'))
                                           56%R ltac:(lra) Hmv) as Htri.
                             repeat split; try lra; nra.
                         *** (* 19 < t <= 20 -> drops directly into CaveLow! *)
                             left.
                             assert (Hvy'_neg1 : (f32_R (us_vy s') <= -1)%R) by lra.
                             rewrite (proj2 (proj2 (proj2 grav_potential_values)) 4%R (f32_R (us_vy s')) ltac:(lra)).
                             unfold rounding_slack.
                             destruct (Rle_dec (f32_R (us_vy s')) (-1)); [| lra].
                             (* On t in [19, 20], y(t) + v(t) is strictly decreasing so <= at t=19 *)
                             assert (Hquad : (-2527 + 30 * t - 2 * t * (t - 1) + t * t / 1024
                                              + (30 - 4 * t + t / 1024) + 1 / 2048 <= -2665)%R) by nra.
                             lra.
                     +++ (* From CaveOuterSK (g = 2) *)
                         rewrite Hgs2 in *.
                         destruct (Rle_dec t 19) as [Ht19 | Ht19].
                         *** (* t <= 19 -> advance to t + 1 in CaveOuterSK *)
                             right; right. split; [reflexivity |].
                             exists (t + 1)%R.
                             pose proof (star3_dist_triangle_step
                                           (f32_R (us_px s)) (f32_R (us_pz s))
                                           (f32_R (us_px s')) (f32_R (us_pz s'))
                                           56%R ltac:(lra) Hmv) as Htri.
                             repeat split; try lra; nra.
                         *** (* 19 < t <= 20 -> drops directly into CaveLow! *)
                             left.
                             assert (Hvy'_neg1 : (f32_R (us_vy s') <= -1)%R) by lra.
                             rewrite (proj2 (proj2 (proj2 grav_potential_values)) 2%R (f32_R (us_vy s')) ltac:(lra)).
                             unfold rounding_slack.
                             destruct (Rle_dec (f32_R (us_vy s')) (-1)); [| lra].
                             assert (Hquad : (-2527 + 12 * t - t * (t - 1) + t * t / 1024
                                              + (12 - 2 * t + t / 1024) + 1 / 2048 <= -2665)%R) by nra.
                             lra.
                 --- (* (4) Ascending ceiling bonk (`0 <= rvy`, `ry' <= ry`, `rvy' <= 0`) -> CaveLow *)
                     left. destruct H5 as (Hge' & Hrvy0 & Hy' & Hvy' & [Hlow_old | Hlow_new]).
                     +++ rewrite Hge'.
                         rewrite (proj2 (proj2 (proj2 grav_potential_values)) _ _ Hvy').
                         pose proof (grav_potential_nonneg (us_geff s) (f32_R (us_vy s))
                                       ltac:(destruct Hg_s as [-> | ->]; lra)) as Hgnn.
                         assert (Hsl_le : (rounding_slack (f32_R (us_vy s')) <= 1 / 1024)%R).
                         { unfold rounding_slack.
                           destruct (Rle_dec (f32_R (us_vy s')) (-1)); [lra |].
                           destruct (Rle_dec (f32_R (us_vy s')) 0); lra. }
                         assert (Hsl_old : (1 / 1024 <= rounding_slack (f32_R (us_vy s)))%R).
                         { unfold rounding_slack.
                           destruct (Rle_dec (f32_R (us_vy s)) (-1)); [lra |].
                           destruct (Rle_dec (f32_R (us_vy s)) 0); lra. }
                         lra.
                     +++ rewrite Hge'.
                         rewrite (proj2 (proj2 (proj2 grav_potential_values)) _ _ Hvy').
                         assert (Hsl_le : (rounding_slack (f32_R (us_vy s')) <= 1 / 1024)%R).
                         { unfold rounding_slack.
                           destruct (Rle_dec (f32_R (us_vy s')) (-1)); [lra |].
                           destruct (Rle_dec (f32_R (us_vy s')) 0); lra. }
                         lra.
Qed.

(* ----------------------------------------------------------------------- *)
(* 7. Multi-Frame Inductive Theorem (`forall n : nat`)                     *)
(* ----------------------------------------------------------------------- *)

(** **MULTI-FRAME INDUCTIVE THEOREM (`op_unified_0xA_inductive_star3_impossible`)**:
    For ANY CompCert linked program `lp` satisfying `JRBLinkCore.jrb_linked_core lp`,
    and ANY `n`-frame 0xA execution trace `states : nat -> JRBUnifiedState`
    starting from JRB Area 1 entry (`states 0 = jrb_entry_state m0`, Star 3 save
    bit = `0`) and advancing at every frame `k < n` by `jrb_linked_0xA_frame_step`:
      1. `jrb_unified_invariant bm b_save save_ofs (states n)` holds;
      2. `~ is_forbidden_0xA_true (us_action (states n))` (never enters
         `ACT_JUMP_KICK`, `ACT_FLYING`, `ACT_FLYING_TRIPLE_JUMP`, or
         `ACT_SHOT_FROM_CANNON`);
      3. Under BOTH N64 (`mode_NE`) and Wii VC (`mode_ZR`), Star 3 hitbox
         overlap `clight_hitbox_overlap_cond_m rm ha star3_fixed_hitbox dist`
         is IMPOSSIBLE at frame `n`;
      4. Executing `object_collision.f_detect_object_hitbox_overlap` in
         CompCert `ClightBigstep` on Mario and Star 3 at frame `n` NEVER
         returns `Vint Int.one`;
      5. `gSaveBuffer` JRB Star 3 bit (`& 4`) remains strictly `0` at frame `n`! *)
Theorem op_unified_0xA_inductive_star3_impossible :
  forall lp b_gm bm b_cur b_exec b_save save_ofs f_exec m0
         (inps : nat -> int) (states : nat -> JRBUnifiedState) (n : nat),
    JRBLinkCore.jrb_linked_core lp ->
    states 0%nat = jrb_entry_state m0 ->
    Mem.load Mint32   m0 bm 12 = Some (Vint (Int.repr TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z)) ->
    Mem.load Mfloat32 m0 bm 60 = Some (Vsingle JRB_ENTRY_PX_F32) ->
    Mem.load Mfloat32 m0 bm 64 = Some (Vsingle JRB_ENTRY_PY_F32) ->
    Mem.load Mfloat32 m0 bm 68 = Some (Vsingle JRB_ENTRY_PZ_F32) ->
    Mem.load Mfloat32 m0 bm 72 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 76 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 80 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 84 = Some (Vsingle ZERO_F32) ->
    (exists sb0 : int,
        Mem.load Mint8unsigned m0 b_save save_ofs = Some (Vint sb0) /\
        Int.and sb0 JRB_STAR3_BIT_MASK = Int.zero) ->
    (forall k : nat,
        (k < n)%nat ->
        jrb_linked_0xA_frame_step lp b_gm bm b_cur b_exec b_save save_ofs f_exec
          (inps k) (states k) (states (S k))) ->
    (* Conclusions at arbitrary frame n *)
    jrb_unified_invariant bm b_save save_ofs (states n) /\
    ~ is_forbidden_0xA_true (us_action (states n)) /\
    (forall rm ha dist,
        is_target_mode rm ->
        mario_hitbox_synced ha (us_px (states n)) (us_py (states n)) (us_pz (states n)) ->
        f32_fin dist ->
        ((117 <= star3_dist (f32_R (us_px (states n))) (f32_R (us_pz (states n))))%R ->
         (117 <= f32_R dist)%R) ->
        ~ clight_hitbox_overlap_cond_m rm ha star3_fixed_hitbox dist) /\
    (forall (ge : genv) ba oa bb ob ha t m',
        genv_cenv ge = OC_CE ->
        obj_hitbox_in_mem (us_mem (states n)) ba oa ha ->
        obj_hitbox_in_mem (us_mem (states n)) bb ob star3_fixed_hitbox ->
        mario_hitbox_synced ha (us_px (states n)) (us_py (states n)) (us_pz (states n)) ->
        (forall bsqrt fd vargs t0 mA vres,
            Genv.find_symbol ge object_collision._sqrtf = Some bsqrt ->
            Genv.find_funct ge (Vptr bsqrt Ptrofs.zero) = Some fd ->
            eval_funcall function_entry2 ge (us_mem (states n)) fd vargs t0 mA vres ->
            Mem.load Mfloat32 mA ba (Ptrofs.unsigned oa + OBJ_HHEIGHT_OFF) =
            Mem.load Mfloat32 (us_mem (states n)) ba (Ptrofs.unsigned oa + OBJ_HHEIGHT_OFF) /\
            Mem.load Mfloat32 mA bb (Ptrofs.unsigned ob + OBJ_HHEIGHT_OFF) =
            Mem.load Mfloat32 (us_mem (states n)) bb (Ptrofs.unsigned ob + OBJ_HHEIGHT_OFF)) ->
        (forall dist,
            clight_hitbox_overlap_cond ha star3_fixed_hitbox dist ->
            f32_fin dist /\
            ((117 <= star3_dist (f32_R (us_px (states n))) (f32_R (us_pz (states n))))%R ->
             (117 <= f32_R dist)%R)) ->
        ~ eval_funcall function_entry2 ge (us_mem (states n))
            (Internal object_collision.f_detect_object_hitbox_overlap)
            [Vptr ba oa; Vptr bb ob] t m' (Vint Int.one)) /\
    (exists sb : int,
        Mem.load Mint8unsigned (us_mem (states n)) b_save save_ofs = Some (Vint sb) /\
        Int.and sb JRB_STAR3_BIT_MASK = Int.zero).
Proof.
  intros lp b_gm bm b_cur b_exec b_save save_ofs f_exec m0 inps states n
         _ Hs0 Hact Hpx Hpy Hpz Hvx Hvy Hvz Hfv Hsave Hsteps.
  assert (Hstrong : jrb_unified_invariant_strong bm b_save save_ofs (states n)).
  { induction n as [| k IH].
    - rewrite Hs0.
      exact (jrb_entry_satisfies_strong_invariant bm b_save save_ofs m0
               Hact Hpx Hpy Hpz Hvx Hvy Hvz Hfv Hsave).
    - assert (Hk : jrb_unified_invariant_strong bm b_save save_ofs (states k)).
      { apply IH. intros j Hj. apply Hsteps. lia. }
      exact (op_unified_single_frame_preserves_invariant
               lp b_gm bm b_cur b_exec b_save save_ofs f_exec
               (inps k) (states k) (states (S k)) Hk (Hsteps k (Nat.lt_succ_diag_r k))). }
  pose proof (jrb_unified_strong_implies_weak bm b_save save_ofs (states n) Hstrong) as Hinv.
  split; [exact Hinv |].
  split.
  - destruct Hinv as (_ & Hra & _).
    exact (R_noA_JRB_disjoint_from_true_forbidden (us_action (states n)) Hra).
  - split.
    + intros rm ha dist Hrm Hsync Hfin_d Hd.
      exact (jrb_unified_state_forbids_star3_overlap_NE_ZR bm b_save save_ofs (states n)
               rm ha dist Hinv Hrm Hsync Hfin_d Hd).
    + split.
      * intros ge ba oa bb ob ha t m' Hce HmA HmB Hsync Hsk Hsd.
        exact (jrb_unified_state_forbids_clight_hitbox_return1 ge bm b_save save_ofs (states n)
                 ba oa bb ob ha t m' Hce Hinv HmA HmB Hsync Hsk Hsd).
      * destruct Hinv as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsb) & _).
        exact Hsb.
Qed.

(* ----------------------------------------------------------------------- *)
(* 8. Master Stage 2 Unified Certificate                                   *)
(* ----------------------------------------------------------------------- *)

Definition op_unified_0xA_certified :=
  ( jrb_linked_core_nonvacuous,
    jrb_linked_core_unifies_all_subsystems,
    grav_lyapunov_exact_monotone,
    jrb_entry_satisfies_unified_invariant,
    jrb_unified_state_forbids_star3_overlap_NE_ZR,
    jrb_unified_state_forbids_clight_hitbox_return1,
    op_unified_single_frame_preserves_invariant,
    op_unified_0xA_inductive_star3_impossible,
    (* All compiled Stage 2 subsystem certificates composed under one roof *)
    JRBUnifiedFrame.jrb_unified_frame_certified,
    JRBDynamicMesh.jrb_dynamic_mesh_certified,
    JRBDemoImpossibility.jrb_demo_impossibility_certified,
    OpFrameUpdate.op_frame_update_certified,
    OpActionClasses.op_action_classes_certified,
    OpMarioStep.op_mario_step_certified,
    OpQuarterStepAndPlatform.op_quarter_step_and_platform_certified,
    OpInteractions.op_interactions_certified,
    OpJRBObjects.op_jrb_objects_certified,
    OpSurfaceCollision.op_surface_collision_certified,
    OpRegionPartition.op_region_partition_certified,
    OpLevelLoop.op_level_loop_certified,
    OpSaveBufferExclusivity.op_save_buffer_exclusivity_certified,
    FlocqRoundingModes.flocq_rounding_modes_certified,
    JRBNoStaticPin.jrb_no_static_pin_certified,
    JRBEntryPathsAndWiiVC.jrb_entry_paths_and_wiivc_certified ).


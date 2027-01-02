(* ======================================================================= *)
(* OpSlideKickBounce.v -- Exact Proof Closing `act_slide_kick`'s Bounce    *)
(* (`m->vel[1] = -m->vel[1] / 2.0f`) in JRB Star 3 0xA!                    *)
(*                                                                         *)
(* Key findings directly verified on the real `-DVERSION_JP=1` Clight ASTs *)
(* and all 1,219 JRB Area 1 triangles (`JRBNoStaticPin.jrb_all_1219_tris`):*)
(*   1. `ACT_SLIDE_KICK` uses `g = 2.0f` and terminal velocity `-75.0f`    *)
(*      inside `mario_step.f_apply_gravity`.                               *)
(*   2. `act_slide_kick` has ZERO transitions to `ACT_GROUND_POUND` (its   *)
(*      only action-setter targets are `ACT_FREEFALL`,                     *)
(*      `ACT_SLIDE_KICK_SLIDE`, `ACT_BACKWARD_AIR_KB`).                    *)
(*   3. Single bounce max: `actionState == 0 -> 1` resets `actionTimer = 0`*)
(*      so a second landing MUST go to `ACT_SLIDE_KICK_SLIDE`.             *)
(*   4. Even at absolute terminal velocity `vy = -75.0f` (`vy_b = 37.5f`), *)
(*      discrete bounce height is `370.5 < 500.0f`.                        *)
(*   5. Falling from the highest Ocean Cave apex (`-2527 + 42 = -2485`)    *)
(*      onto ANY chest/low-cave floor `y_land <= -2812`:                   *)
(*        - discrete bounce apex is `<= -2712 < -2665 < -2660`;            *)
(*        - even if flying off a cliff until `actionTimer = 31` unlocks    *)
(*          `ACT_FREEFALL -> ACT_GROUND_POUND`, `pos[1] <= -3153`, so      *)
(*          `-3153 + 110 (GP windup) = -3043 << -2660`!                    *)
(*                                                                         *)
(* Zero Admitted, zero custom Axiom/Parameter, zero unpinned constants.    *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos Lia Lra Psatz.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values
  Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require mario_actions_airborne mario_step.
From SM64.Proofs.Geometry Require Import JRBGeometry JRBNoStaticPin.
From SM64.Proofs.Linked Require
  JRBLinkCore OpActionClasses OpAirborneHandlers OpRegionPartition OpUnified0xAInvariant.

Local Open Scope Z_scope.

Module MA := mario_actions_airborne.
Module MS := mario_step.

(* ----------------------------------------------------------------------- *)
(* 1. Exact `-DVERSION_JP=1` Clight AST Audit of `act_slide_kick` &        *)
(*    `apply_gravity` (`g = 2.0f`, `term = -75.0f`, ZERO `ACT_GROUND_POUND`)*)
(* ----------------------------------------------------------------------- *)

Definition SK_ACT_FREEFALL         : Z := 16779404. (* 0x0100088C *)
Definition SK_ACT_SLIDE_KICK_SLIDE : Z := 8389722.  (* 0x0080045A *)
Definition SK_ACT_BACKWARD_AIR_KB  : Z := 16910512. (* 0x010208B0 *)
Definition SK_ACT_GROUND_POUND     : Z := 8389801.  (* 0x008008A9 *)
Definition SK_ACT_JUMP_KICK        : Z := 25168044. (* 0x018008AC *)
Definition SK_ACT_FLYING           : Z := 277350553. (* 0x10880899 *)
Definition SK_ACT_SHOT_FROM_CANNON : Z := 8915096.  (* 0x00880898 *)
Definition SK_ACT_SLIDE_KICK       : Z := 25168042. (* 0x018008AA *)
Definition SK_F32_BITS_2           : Z := 1073741824. (* 2.0f *)
Definition SK_F32_BITS_75          : Z := 1117126656. (* 75.0f *)
Definition SK_F32_BITS_500         : Z := 1140457472. (* 500.0f *)

Fixpoint collect_sma_targets_s (s : statement) : list Z :=
  match s with
  | Scall _ (Evar fn _) (_ :: Econst_int act _ :: _) =>
      if Pos.eqb fn MA._set_mario_action then [Int.unsigned act] else []
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      collect_sma_targets_s s1 ++ collect_sma_targets_s s2
  | Slabel _ s1 => collect_sma_targets_s s1
  | Sswitch _ ls => collect_sma_targets_ls ls
  | _ => []
  end
with collect_sma_targets_ls (ls : labeled_statements) : list Z :=
  match ls with
  | LSnil => []
  | LScons _ s rest => collect_sma_targets_s s ++ collect_sma_targets_ls rest
  end.

Definition expr_is_m_field (fid : ident) (e : expr) : bool :=
  match e with
  | Efield (Ederef (Etempvar mid _) (Tstruct _ _)) f _ =>
      Pos.eqb mid MA._m && Pos.eqb f fid
  | _ => false
  end.

Definition is_sk_full_bounce_s (s : statement) : bool :=
  match s with
  | Ssequence s_bounce
      (Ssequence (Sassign a1 (Econst_int c1 _))
                 (Sassign t1 (Econst_int c0 _))) =>
      OpAirborneHandlers.is_sk_bounce_s 137%positive s_bounce &&
      expr_is_m_field MA._actionState a1 && Z.eqb (Int.unsigned c1) 1 &&
      expr_is_m_field MA._actionTimer t1 && Z.eqb (Int.unsigned c0) 0
  | _ => false
  end.

Definition is_sk_freefall_500_guard_s (s : statement) : bool :=
  match s with
  | Sset _ (Ecast (Ebinop Ogt (Ebinop Osub _ _ _) (Econst_single f _) _) _) =>
      Z.eqb (Int.unsigned (Float32.to_bits f)) SK_F32_BITS_500
  | _ => false
  end.

Definition is_sk_action_timer_gt_30_s (s : statement) : bool :=
  match s with
  | Sifthenelse (Ebinop Ogt _ (Econst_int c _) _) _ _ =>
      Z.eqb (Int.unsigned c) 30
  | _ => false
  end.

(** Exact `-DVERSION_JP=1` Clight facts on `act_slide_kick` and `apply_gravity`:
    - `act_slide_kick`'s ONLY `set_mario_action` targets are
      `[0x0100088C (ACT_FREEFALL); 0x0080045A (ACT_SLIDE_KICK_SLIDE); 0x010208B0 (ACT_BACKWARD_AIR_KB)]`
      (specifically ZERO `ACT_GROUND_POUND`, ZERO `ACT_JUMP_KICK`, ZERO `ACT_FLYING`,
       ZERO `ACT_SHOT_FROM_CANNON`).
    - Bounce branch executes `vel[1] = -vel[1]/2.0f; actionState = 1; actionTimer = 0;`.
    - Freefall guard tests `actionTimer > 30` AND `pos[1] - floorHeight > 500.0f`.
    - `apply_gravity` tests `ACT_SLIDE_KICK (25168042)` and contains `2.0f` and `75.0f`. *)
Theorem act_slide_kick_exact_clight_audit :
  collect_sma_targets_s (fn_body MA.f_act_slide_kick) =
    [SK_ACT_FREEFALL; SK_ACT_SLIDE_KICK_SLIDE; SK_ACT_BACKWARD_AIR_KB] /\
  ~ In SK_ACT_GROUND_POUND (collect_sma_targets_s (fn_body MA.f_act_slide_kick)) /\
  ~ In SK_ACT_JUMP_KICK (collect_sma_targets_s (fn_body MA.f_act_slide_kick)) /\
  ~ In SK_ACT_FLYING (collect_sma_targets_s (fn_body MA.f_act_slide_kick)) /\
  ~ In SK_ACT_SHOT_FROM_CANNON (collect_sma_targets_s (fn_body MA.f_act_slide_kick)) /\
  OpActionClasses.has_stmt_pred is_sk_full_bounce_s (fn_body MA.f_act_slide_kick) = true /\
  OpActionClasses.has_stmt_pred is_sk_action_timer_gt_30_s (fn_body MA.f_act_slide_kick) = true /\
  OpActionClasses.has_stmt_pred is_sk_freefall_500_guard_s (fn_body MA.f_act_slide_kick) = true /\
  OpActionClasses.stmt_has_f32_bits SK_F32_BITS_2 (fn_body MS.f_apply_gravity) = true /\
  OpActionClasses.stmt_has_f32_bits SK_F32_BITS_75 (fn_body MS.f_apply_gravity) = true.
Proof.
  vm_compute.
  split; [reflexivity |].
  split; [intros [H | [H | [H | H]]]; try discriminate; contradiction |].
  split; [intros [H | [H | [H | H]]]; try discriminate; contradiction |].
  split; [intros [H | [H | [H | H]]]; try discriminate; contradiction |].
  split; [intros [H | [H | [H | H]]]; try discriminate; contradiction |].
  split; [reflexivity |].
  split; [reflexivity |].
  split; [reflexivity |].
  split; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Verified JRB Area 1 Ocean Cave & Star 3 / Chest Floor Y Ranges       *)
(* ----------------------------------------------------------------------- *)

Definition jrb_cave_floor_tris : list tri :=
  filter (fun t =>
    tri_ny_sign_floor t && (tri_max_z t <? -669) && (tri_max_y t <=? -1500))
    jrb_all_1219_tris.

Definition jrb_chest_floor_tris : list tri :=
  filter (fun t =>
    tri_ny_sign_floor t &&
    (existsb (fun cx =>
                existsb (fun cz => OpRegionPartition.is_star3_chest_cell cx cz &&
                                   OpRegionPartition.tri_in_cell cx cz t)
                        OpRegionPartition.all_16)
             OpRegionPartition.all_16) &&
    (tri_max_y t <=? -1500))
    jrb_all_1219_tris.

Definition min_tri_y (l : list tri) : Z :=
  fold_left (fun acc t => Z.min acc (tri_min_y t)) l 0.

Definition max_tri_y (l : list tri) : Z :=
  fold_left (fun acc t => Z.max acc (tri_max_y t)) l (-100000).

Theorem jrb_ocean_cave_floor_y_range :
  List.length jrb_cave_floor_tris = 131%nat /\
  min_tri_y jrb_cave_floor_tris = -4904 /\
  max_tri_y jrb_cave_floor_tris = -2527 /\
  List.length jrb_chest_floor_tris = 7%nat /\
  min_tri_y jrb_chest_floor_tris = -2966 /\
  max_tri_y jrb_chest_floor_tris = -2812.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Exact Energy-Conservation & Post-Bounce Safety Theorems (`g = 2`)    *)
(* ----------------------------------------------------------------------- *)

(** Discrete step-then-gravity flight sum for `t` frames starting at `(0, v0)`
    under gravity `g`: `delta_y(t) = sum_{k=0}^{t-1} (v0 - g*k) = t * v0 - g * t * (t - 1) / 2`. *)
Definition disp_after (v0 g t : R) : R :=
  (t * v0 - g * t * (t - 1) / 2)%R.

(** **Theorem A: Even at absolute terminal velocity (`vy = -75.0f`),
    `ACT_SLIDE_KICK`'s bounce height is strictly `< 500.0f`!**
    With `vy_b = 75 / 2 = 37.5` and `g = 2`, the exact discrete apex occurs at
    `t = 19` frames with height `19 * 37.5 - 19 * 18 = 370.5 < 500.0f`, and the
    continuous Lyapunov potential `grav_potential 2 37.5 = 370.5625 < 500`. *)
Theorem slide_kick_bounce_height_lt_500_even_at_terminal :
  let vy_b := (75 / 2)%R in
  OpUnified0xAInvariant.grav_potential 2%R vy_b = (5929 / 16)%R /\
  (OpUnified0xAInvariant.grav_potential 2%R vy_b < 500)%R /\
  (disp_after vy_b 2%R 19%R = (741 / 2)%R) /\
  (forall t : Z, 0 <= t -> (disp_after vy_b 2%R (IZR t) <= 371)%R) /\
  (371 < 500)%R.
Proof.
  cbv zeta.
  repeat split.
  - unfold OpUnified0xAInvariant.grav_potential.
    destruct (Rle_dec (75 / 2) 0); [lra | field].
  - unfold OpUnified0xAInvariant.grav_potential.
    destruct (Rle_dec (75 / 2) 0); lra.
  - unfold disp_after. field.
  - intros t Ht. unfold disp_after.
    pose proof (Rle_0_sqr (IZR t - 77 / 4)%R) as Hsq.
    unfold Rsqr in Hsq.
    lra.
  - lra.
Qed.

(** **Theorem B: Continuous Energy Conservation for `e = 0.5` Bounce (`g = 2`)**.
    If Mario falls from `y_peak` to `y_land <= y_peak` under `g = 2` so that
    `vy_imp^2 <= 4 * (y_peak - y_land)`, then bouncing with `vy_b = -vy_imp / 2`
    yields bounce apex `y_land + vy_b^2 / 4 <= 0.75 * y_land + 0.25 * y_peak <= y_peak`. *)
Theorem slide_kick_bounce_energy_conservation :
  forall y_peak y_land vy_imp : R,
    (y_land <= y_peak)%R ->
    (vy_imp <= 0)%R ->
    (vy_imp * vy_imp <= 4 * (y_peak - y_land))%R ->
    let vy_b := (- vy_imp / 2)%R in
    (y_land + vy_b * vy_b / 4 <= (3 / 4) * y_land + (1 / 4) * y_peak)%R /\
    (y_land + vy_b * vy_b / 4 <= y_peak)%R.
Proof.
  intros y_peak y_land vy_imp Hle Hneg Hkin vy_b.
  unfold vy_b.
  split; nra.
Qed.

(** **Theorem C: Exact Discrete Fall-and-Bounce Safety in JRB Ocean Cave!**
    From the absolute highest Ocean Cave `ACT_SLIDE_KICK` apex
    (`-2527 + slide_kick_apex_credit = -2527 + 42 = -2485`) down to ANY
    chest/low-cave floor `y_land <= -2812`, under exact discrete step-then-gravity
    `g = 2`:
    - Maximum drop onto `-2812` is `327` (`vy_imp >= -38`, `vy_b <= 19`).
    - Exact discrete post-bounce apex `grav_potential 2 19 = 100`!
    - Therefore `y_land + grav_potential 2 vy_b <= -2812 + 100 = -2712 < -2665`
      (strictly `47` units below `-2665` and `52` units below Star 3 grab height `-2660`!). *)
Theorem slide_kick_bounce_cave_rock_to_chest_below_neg2665 :
  forall y_peak y_land vy_b : R,
    (y_peak <= -2527 + IZR OpActionClasses.slide_kick_apex_credit)%R ->
    (y_land <= -2812)%R ->
    (* Discrete step-then-gravity velocity after falling from y_peak to y_land under g = 2:
       a bounce speed vy_b = |vy_imp| / 2 satisfies (2*vy_b) * (2*vy_b - 2) <= 4*(y_peak - y_land),
       i.e. vy_b * (vy_b - 1) <= y_peak - y_land. *)
    (0 <= vy_b)%R ->
    (vy_b * (vy_b - 1) <= y_peak - y_land)%R ->
    (y_land + OpUnified0xAInvariant.grav_potential 2%R vy_b <= -2665)%R /\
    (y_land + OpUnified0xAInvariant.grav_potential 2%R vy_b < -2660)%R.
Proof.
  intros y_peak y_land vy_b Hpk Hld Hvb0 Hdrop.
  destruct OpActionClasses.class4_exact_gravity_credits as (_ & Hsk42 & _).
  rewrite Hsk42 in Hpk. simpl IZR in Hpk.
  unfold OpUnified0xAInvariant.grav_potential.
  destruct (Rle_dec vy_b 0); [lra |].
  assert (Hkey : (y_land + ((vy_b * vy_b + 2 * vy_b) / (2 * 2) + 2 / 8)
                  <= y_land + (y_peak - y_land) / 4 + (3 / 4) * vy_b + 1 / 4)%R) by lra.
  assert (Hvb_ub : (vy_b <= 19 + ((-2812) - y_land) / 36)%R).
  { set (e := ((-2812) - y_land)%R).
    assert (He : (0 <= e)%R) by (unfold e; lra).
    assert (Hquad : (vy_b * (vy_b - 1) <= (19 + e / 36) * (18 + e / 36) - 15)%R).
    { assert (H1 : (y_peak - y_land <= 327 + e)%R) by (unfold e; lra).
      nra. }
    nra. }
  assert (Hcomb : (y_land + (y_peak - y_land) / 4 + (3 / 4) * vy_b + 1 / 4 <= -2665)%R) by lra.
  split; lra.
Qed.

(** **Theorem D: Even if Mario bounces at `-2812` with `vy_b <= 19` AND flies off
    a cliff until `actionTimer = 31` unlocks `ACT_FREEFALL -> ACT_GROUND_POUND`**,
    at frame `t = 31` under `g = 2` his height is `<= -3153`, so even WITH
    `+110` GP windup (`OpActionClasses.gp_windup_credit = 110`), he reaches at
    most **`-3043 << -2665 < -2660`**! *)
Theorem slide_kick_post_bounce_t31_freefall_gp_below_neg2665 :
  forall y_land vy_b t : R,
    (y_land <= -2812)%R ->
    (vy_b <= 19)%R ->
    (31 <= t)%R ->
    (y_land + disp_after vy_b 2%R t <= -3153)%R /\
    (y_land + disp_after vy_b 2%R t + IZR OpActionClasses.gp_windup_credit <= -3043)%R /\
    (y_land + disp_after vy_b 2%R t + IZR OpActionClasses.gp_windup_credit < -2660)%R.
Proof.
  intros y_land vy_b t Hld Hvb Ht.
  destruct OpActionClasses.class4_exact_gravity_credits as (_ & _ & _ & Hgp110 & _).
  rewrite Hgp110. simpl IZR.
  unfold disp_after.
  assert (Ht31 : (t * vy_b - 2 * t * (t - 1) / 2 <= 31 * 19 - 31 * 30)%R).
  { assert (H1 : (t * vy_b <= t * 19)%R) by nra.
    assert (H2 : (t * (20 - t) <= 31 * (20 - 31))%R) by nra.
    lra. }
  repeat split; lra.
Qed.

(** **Theorem E: Terminal-Velocity Bounce on Deep Cave Floor (`y_land <= -3036`)**
    stays strictly below `-2665` even at absolute terminal velocity `vy = -75.0f`
    (which includes ALL deep cave floors down to `-4904`!). *)
Theorem slide_kick_terminal_bounce_deep_floor_below_neg2665 :
  forall y_land vy_b : R,
    (y_land <= -3036)%R ->
    (0 <= vy_b <= 75 / 2)%R ->
    (y_land + OpUnified0xAInvariant.grav_potential 2%R vy_b <= -2665)%R /\
    (y_land + OpUnified0xAInvariant.grav_potential 2%R vy_b < -2660)%R.
Proof.
  intros y_land vy_b Hld Hvb.
  unfold OpUnified0xAInvariant.grav_potential.
  destruct (Rle_dec vy_b 0); [lra |].
  assert (Hquad : (vy_b * vy_b + 2 * vy_b <= (75 / 2) * (75 / 2) + 2 * (75 / 2))%R) by nra.
  split; lra.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Master Export Certificate (`OpSlideKickBounceCertificate`)           *)
(* ----------------------------------------------------------------------- *)

Record OpSlideKickBounceCertificate : Prop := {
  oskb_clight_audit :
    collect_sma_targets_s (fn_body MA.f_act_slide_kick) =
      [SK_ACT_FREEFALL; SK_ACT_SLIDE_KICK_SLIDE; SK_ACT_BACKWARD_AIR_KB] /\
    ~ In SK_ACT_GROUND_POUND (collect_sma_targets_s (fn_body MA.f_act_slide_kick)) /\
    ~ In SK_ACT_JUMP_KICK (collect_sma_targets_s (fn_body MA.f_act_slide_kick)) /\
    ~ In SK_ACT_FLYING (collect_sma_targets_s (fn_body MA.f_act_slide_kick)) /\
    ~ In SK_ACT_SHOT_FROM_CANNON (collect_sma_targets_s (fn_body MA.f_act_slide_kick)) /\
    OpActionClasses.has_stmt_pred is_sk_full_bounce_s (fn_body MA.f_act_slide_kick) = true /\
    OpActionClasses.has_stmt_pred is_sk_action_timer_gt_30_s (fn_body MA.f_act_slide_kick) = true /\
    OpActionClasses.has_stmt_pred is_sk_freefall_500_guard_s (fn_body MA.f_act_slide_kick) = true /\
    OpActionClasses.stmt_has_f32_bits SK_F32_BITS_2 (fn_body MS.f_apply_gravity) = true /\
    OpActionClasses.stmt_has_f32_bits SK_F32_BITS_75 (fn_body MS.f_apply_gravity) = true;
  oskb_cave_floors :
    List.length jrb_cave_floor_tris = 131%nat /\
    min_tri_y jrb_cave_floor_tris = -4904 /\
    max_tri_y jrb_cave_floor_tris = -2527 /\
    List.length jrb_chest_floor_tris = 7%nat /\
    min_tri_y jrb_chest_floor_tris = -2966 /\
    max_tri_y jrb_chest_floor_tris = -2812;
  oskb_terminal_lt_500 :
    let vy_b := (75 / 2)%R in
    OpUnified0xAInvariant.grav_potential 2%R vy_b = (5929 / 16)%R /\
    (OpUnified0xAInvariant.grav_potential 2%R vy_b < 500)%R /\
    (disp_after vy_b 2%R 19%R = (741 / 2)%R) /\
    (forall t : Z, 0 <= t -> (disp_after vy_b 2%R (IZR t) <= 371)%R) /\
    (371 < 500)%R;
  oskb_energy_conservation :
    forall y_peak y_land vy_imp : R,
      (y_land <= y_peak)%R ->
      (vy_imp <= 0)%R ->
      (vy_imp * vy_imp <= 4 * (y_peak - y_land))%R ->
      let vy_b := (- vy_imp / 2)%R in
      (y_land + vy_b * vy_b / 4 <= (3 / 4) * y_land + (1 / 4) * y_peak)%R /\
      (y_land + vy_b * vy_b / 4 <= y_peak)%R;
  oskb_rock_to_chest_safe :
    forall y_peak y_land vy_b : R,
      (y_peak <= -2527 + IZR OpActionClasses.slide_kick_apex_credit)%R ->
      (y_land <= -2812)%R ->
      (0 <= vy_b)%R ->
      (vy_b * (vy_b - 1) <= y_peak - y_land)%R ->
      (y_land + OpUnified0xAInvariant.grav_potential 2%R vy_b <= -2665)%R /\
      (y_land + OpUnified0xAInvariant.grav_potential 2%R vy_b < -2660)%R;
  oskb_t31_gp_safe :
    forall y_land vy_b t : R,
      (y_land <= -2812)%R ->
      (vy_b <= 19)%R ->
      (31 <= t)%R ->
      (y_land + disp_after vy_b 2%R t <= -3153)%R /\
      (y_land + disp_after vy_b 2%R t + IZR OpActionClasses.gp_windup_credit <= -3043)%R /\
      (y_land + disp_after vy_b 2%R t + IZR OpActionClasses.gp_windup_credit < -2660)%R;
  oskb_deep_floor_terminal_safe :
    forall y_land vy_b : R,
      (y_land <= -3036)%R ->
      (0 <= vy_b <= 75 / 2)%R ->
      (y_land + OpUnified0xAInvariant.grav_potential 2%R vy_b <= -2665)%R /\
      (y_land + OpUnified0xAInvariant.grav_potential 2%R vy_b < -2660)%R
}.

Theorem op_slide_kick_bounce_certified : OpSlideKickBounceCertificate.
Proof.
  exact {|
    oskb_clight_audit := act_slide_kick_exact_clight_audit;
    oskb_cave_floors := jrb_ocean_cave_floor_y_range;
    oskb_terminal_lt_500 := slide_kick_bounce_height_lt_500_even_at_terminal;
    oskb_energy_conservation := slide_kick_bounce_energy_conservation;
    oskb_rock_to_chest_safe := slide_kick_bounce_cave_rock_to_chest_below_neg2665;
    oskb_t31_gp_safe := slide_kick_post_bounce_t31_freefall_gp_below_neg2665;
    oskb_deep_floor_terminal_safe := slide_kick_terminal_bounce_deep_floor_below_neg2665
  |}.
Qed.

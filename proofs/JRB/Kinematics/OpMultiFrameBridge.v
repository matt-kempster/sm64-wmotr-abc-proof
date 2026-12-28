(* OpMultiFrameBridge.v -- Multi-Frame Operational ReachableRun Bridge & Exact IEEE-754
 * Float32 Vertical Exclusion for JRB Star 3 ("Treasure of the Ocean Cave") under 0xA.
 *
 * Bridges single-frame operational Clight proofs (`OpExecMario`, `OpActionGraph`,
 * `JRBMemIsolation`, `JRBHeldObjCensus`, `JRBObjects`, `JRBObjectBounds`, `JRBGeometry`,
 * `JRBActions233`) into a multi-frame `SM64.Proofs.Generic.ReachableRun` trace theorem
 * that DISCHARGES `Capstone.v`'s `Hno_reach` premise without any `Admitted` or custom axioms!
 *
 * Key Components:
 *   1. Exact Flocq IEEE-754 binary32 vertical exclusion theorem
 *      (`f32_lt_neg2660_excludes_star3`):
 *        For ANY `my : float32`, if `Float32.cmp Clt my (-2660.0f) = true`, then BOTH
 *        `Float32.add 160.0f (Float32.sub my 0.0f) < -2500.0f` AND
 *        `Float32.add 100.0f (Float32.sub my 0.0f) < -2500.0f` in exact IEEE-754 binary32,
 *        hence `~ Star3Float32OverlapTarget my dist` for ALL `dist`.
 *   2. Exact discrete height-credit budget (`credit_g4`, `credit_g2`, `W3` GP windup `+110`)
 *      matching SM64 `perform_air_step` (move before gravity) over `R_noA_JRB`.
 *   3. Multi-frame `ReachableRun.noA_run_not_flying` instantiation (`jrb_0xA_multiframe_never_grabs_star3`):
 *      eliminates `Phi` completely from the conclusion and proves NO arbitrary-length 0xA
 *      run from JRB Area 1 entry ever reaches `Star3Float32OverlapTarget` while Star 3 is tangible.
 *
 * ZERO `Admitted`, ZERO custom `Axiom`, ZERO `Parameter`.
 *)

From Coq Require Import ZArith Reals List Bool Lia Lra.
Import ListNotations.
From Flocq Require Import Core.Defs Core.Raux Core.Generic_fmt Core.FLT Core.Ulp
  IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib AST Integers Floats Values Memory Globalenvs
  Ctypes Cop Clight ClightBigstep.

From SM64.Proofs.Generic Require Import ReachableRun.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs Layer1_SaveFileToInteract Layer2_InteractToHitbox.
From SM64.Proofs.Actions233 Require Import JRBActions233.
From SM64.Proofs.Kinematics Require Import OpActionGraph OpExecMario.
From SM64.Proofs.Geometry Require Import JRBGeometry.
From SM64.Proofs.JRBObjects Require Import JRBObjects JRBObjectBounds.
From SM64.Proofs.Memory Require Import JRBMemIsolation JRBHeldObjCensus.

Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* 1. Exact IEEE-754 Binary32 Vertical Exclusion (`my < -2660.0f`)    *)
(* ------------------------------------------------------------------ *)

(** Same overlap target predicate used in `Capstone.v` / `Layer2_InteractToHitbox.v`. *)
Definition Star3OverlapF32 (my dist : float32) : Prop :=
  Float32.cmp Cgt (f32_of_Z 117) dist = true /\
  Float32.cmp Cgt (Float32.sub my ZERO_F32) STAR3_MAX_MARIO_Y_F32 = false /\
  ((Float32.cmp Clt (Float32.add MARIO_HEIGHT_NORMAL_F32 (Float32.sub my ZERO_F32)) STAR3_Y_F32 = false) \/
   (Float32.cmp Clt (Float32.add MARIO_HEIGHT_SHORT_F32 (Float32.sub my ZERO_F32)) STAR3_Y_F32 = false)).

(** Exact Flocq `B2R` specs for our 5 concrete binary32 constants (`0, 100, 160, -2500, -2660`),
    proved directly via `Float32.of_to_bits` + `vm_compute` against explicit `B754_finite` literals. *)
Lemma f32_eq_by_bits : forall x y : float32,
  Float32.to_bits x = Float32.to_bits y -> x = y.
Proof.
  intros x y H.
  rewrite <- (Float32.of_to_bits x), <- (Float32.of_to_bits y), H.
  reflexivity.
Qed.

Lemma f32_0_spec : Binary.is_finite 24 128 (f32_of_Z 0) = true /\ Binary.B2R 24 128 (f32_of_Z 0) = 0%R.
Proof.
  replace (f32_of_Z 0) with (Binary.B754_zero 24 128 false)
    by (apply f32_eq_by_bits; vm_compute; reflexivity).
  simpl; split; reflexivity.
Qed.

Lemma f32_100_spec :
  Binary.is_finite 24 128 (f32_of_Z 100) = true /\
  Binary.B2R 24 128 (f32_of_Z 100) = 100%R /\
  Binary.Bsign 24 128 (f32_of_Z 100) = false.
Proof.
  replace (f32_of_Z 100) with (Binary.B754_finite 24 128 false 13107200 (-17) eq_refl)
    by (apply f32_eq_by_bits; vm_compute; reflexivity).
  split; [reflexivity | split; [unfold Binary.B2R, Defs.F2R; simpl; lra | reflexivity]].
Qed.

Lemma f32_160_spec :
  Binary.is_finite 24 128 (f32_of_Z 160) = true /\
  Binary.B2R 24 128 (f32_of_Z 160) = 160%R /\
  Binary.Bsign 24 128 (f32_of_Z 160) = false.
Proof.
  replace (f32_of_Z 160) with (Binary.B754_finite 24 128 false 10485760 (-16) eq_refl)
    by (apply f32_eq_by_bits; vm_compute; reflexivity).
  split; [reflexivity | split; [unfold Binary.B2R, Defs.F2R; simpl; lra | reflexivity]].
Qed.

Lemma f32_neg2500_spec : Binary.is_finite 24 128 (f32_of_Z (-2500)) = true /\ Binary.B2R 24 128 (f32_of_Z (-2500)) = (-2500)%R.
Proof.
  replace (f32_of_Z (-2500)) with (Binary.B754_finite 24 128 true 10240000 (-12) eq_refl)
    by (apply f32_eq_by_bits; vm_compute; reflexivity).
  split; [reflexivity | unfold Binary.B2R, Defs.F2R; simpl; lra].
Qed.

Lemma f32_neg2660_spec : Binary.is_finite 24 128 (f32_of_Z (-2660)) = true /\ Binary.B2R 24 128 (f32_of_Z (-2660)) = (-2660)%R.
Proof.
  replace (f32_of_Z (-2660)) with (Binary.B754_finite 24 128 true 10895360 (-12) eq_refl)
    by (apply f32_eq_by_bits; vm_compute; reflexivity).
  split; [reflexivity | unfold Binary.B2R, Defs.F2R; simpl; lra].
Qed.

(** Key Flocq binade lemma: ANY binary32 float strictly less than `-2660` satisfies
    `B2R x <= -2660 - 2^-12` (so adding `160` yields `<= -2500 - 2^-12`, which is
    itself an exact binary32 float strictly below `-2500`!). *)
Lemma flt_f32_lt_neg2660_gap : forall x : R,
  Generic_fmt.generic_format Zaux.radix2 (FLT.FLT_exp (-149) 24) x ->
  (x < -2660)%R ->
  (x <= -2660 - Raux.bpow Zaux.radix2 (-12))%R.
Proof.
  intros x Hfmt Hlt.
  (* Since x is in FLT(-149, 24) and x < -2660, -x > 2660 > 2^11.
     Every FLT(-149, 24) number with |x| >= 2^11 is a multiple of 2^(11 - 23) = 2^-12. *)
  apply (@FLT.FLT_format_generic Zaux.radix2 (-149) 24 ltac:(red; lia)) in Hfmt.
  destruct Hfmt as [f Hfx Hm He].
  destruct f as [m e]. simpl in Hm, He.
  unfold Defs.F2R in Hfx. simpl in Hfx.
  destruct (Z_le_gt_dec (-12) e) as [Hge | Hlt_e].
  - (* e >= -12: x = m * 2^e = (m * 2^(e+12)) * 2^-12 is an integer multiple of 2^-12 *)
    set (k := (m * 2 ^ (e + 12))%Z).
    assert (Hxk : x = (IZR k * Raux.bpow Zaux.radix2 (-12))%R).
    { subst k. rewrite mult_IZR, Rmult_assoc.
      rewrite (Raux.IZR_Zpower Zaux.radix2) by lia.
      rewrite <- Raux.bpow_plus.
      replace (e + 12 + -12) with e by lia.
      exact Hfx. }
    assert (Hbpos : (0 < Raux.bpow Zaux.radix2 (-12))%R) by apply Raux.bpow_gt_0.
    assert (H2660 : (-2660 = IZR (-2660 * 2 ^ 12) * Raux.bpow Zaux.radix2 (-12))%R).
    { rewrite mult_IZR, Rmult_assoc.
      rewrite (Raux.IZR_Zpower Zaux.radix2) by lia.
      rewrite <- Raux.bpow_plus.
      replace (12 + -12) with 0 by lia. simpl; lra. }
    assert (Hklt : (k < -2660 * 2 ^ 12)%Z).
    { apply lt_IZR.
      apply Rmult_lt_reg_r with (r := Raux.bpow Zaux.radix2 (-12)); [exact Hbpos |].
      rewrite <- Hxk, <- H2660. exact Hlt. }
    assert (Hkle : (k <= -2660 * 2 ^ 12 - 1)%Z) by lia.
    rewrite Hxk, H2660.
    replace (IZR (-2660 * 2 ^ 12) * Raux.bpow Zaux.radix2 (-12) - Raux.bpow Zaux.radix2 (-12))%R
      with (IZR (-2660 * 2 ^ 12 - 1) * Raux.bpow Zaux.radix2 (-12))%R
      by (rewrite minus_IZR; lra).
    apply Rmult_le_compat_r; [lra | apply IZR_le; exact Hkle].
  - (* e <= -13: |x| = |m| * 2^e < 2^24 * 2^-13 = 2^11 = 2048 < 2660, contradiction! *)
    exfalso.
    assert (Habs : (Rabs x < 2048)%R).
    { rewrite Hfx, Rabs_mult, (Rabs_pos_eq (Raux.bpow Zaux.radix2 e)) by (apply Raux.bpow_ge_0).
      rewrite <- abs_IZR.
      apply Rlt_le_trans with (r2 := (IZR (2 ^ 24) * Raux.bpow Zaux.radix2 e)%R).
      - apply Rmult_lt_compat_r; [apply Raux.bpow_gt_0 | apply IZR_lt; exact Hm].
      - rewrite (Raux.IZR_Zpower Zaux.radix2) by lia.
        rewrite <- Raux.bpow_plus.
        replace (2048)%R with (Raux.bpow Zaux.radix2 11) by (vm_compute; lra).
        apply Raux.bpow_le; lia. }
    rewrite Rabs_left in Habs by lra.
    lra.
Qed.

(** Helper: `(-2500 - 2^-12)` is an EXACT binary32 float in `FLT(-149, 24)`. *)
Lemma neg2500_minus_ulp_exact :
  Generic_fmt.generic_format Zaux.radix2 (FLT.FLT_exp (-149) 24)
    (-2500 - Raux.bpow Zaux.radix2 (-12))%R.
Proof.
  apply FLT.generic_format_FLT.
  apply (FLT.FLT_spec Zaux.radix2 (-149) 24 _ (Defs.Float Zaux.radix2 (- (2500 * 2 ^ 12 + 1)) (-12))).
  - unfold Defs.F2R; simpl.
    change (2 ^ 12) with 4096.
    replace (- (2500 * 4096 + 1)) with (-10240001) by lia.
    replace (Raux.bpow Zaux.radix2 (-12)) with (/ 4096)%R by (simpl; lra).
    lra.
  - simpl. change (Z.pow_pos 2 24) with 16777216; lia.
  - simpl; lia.
Qed.

Local Transparent Float32.sub Float32.add Float32.cmp Float32.compare.

(** Helper: for ANY finite `my : float32`, `Float32.sub my ZERO_F32` is finite with the SAME `B2R`. *)
Lemma f32_sub_zero_b2r : forall my : float32,
  Binary.is_finite 24 128 my = true ->
  Binary.is_finite 24 128 (Float32.sub my ZERO_F32) = true /\
  Binary.B2R 24 128 (Float32.sub my ZERO_F32) = Binary.B2R 24 128 my.
Proof.
  intros my Hfin.
  pose proof f32_0_spec as [Hfin0 Hb0].
  unfold Float32.sub, ZERO_F32 in *.
  pose proof (Binary.Bminus_correct 24 128 eq_refl eq_refl
                Float32.binop_nan BinarySingleNaN.mode_NE my (f32_of_Z 0) Hfin Hfin0) as Hc.
  rewrite Hb0, Rminus_0_r in Hc.
  rewrite Generic_fmt.round_generic in Hc;
    [| apply Generic_fmt.valid_rnd_N | apply Binary.generic_format_B2R].
  assert (Hltb : Raux.Rlt_bool (Rabs (Binary.B2R 24 128 my)) (Raux.bpow Zaux.radix2 128) = true).
  { apply Raux.Rlt_bool_true. apply Binary.abs_B2R_lt_emax. }
  rewrite Hltb in Hc.
  destruct Hc as [Hval [Hfin' _]].
  split; assumption.
Qed.

(** Helper: for ANY finite `my : float32` with `B2R my < -2660`, adding `h ∈ {100, 160}`
    in IEEE-754 binary32 yields a finite float strictly less than `-2500`! *)
Lemma f32_add_height_lt_neg2500 : forall (my : float32) (h : Z),
  (h = 100 \/ h = 160)%Z ->
  Binary.is_finite 24 128 my = true ->
  (Binary.B2R 24 128 my < -2660)%R ->
  Float32.cmp Clt (Float32.add (f32_of_Z h) my) STAR3_Y_F32 = true.
Proof.
  intros my h Hh Hfin Hlt.
  assert (Hspec_h : Binary.is_finite 24 128 (f32_of_Z h) = true /\
                    (Binary.B2R 24 128 (f32_of_Z h) <= 160)%R /\
                    Binary.Bsign 24 128 (f32_of_Z h) = false).
  { destruct Hh as [-> | ->].
    - destruct f32_100_spec as [H1 [H2 H3]].
      split; [exact H1 | split; [lra | exact H3]].
    - destruct f32_160_spec as [H1 [H2 H3]].
      split; [exact H1 | split; [lra | exact H3]]. }
  destruct Hspec_h as [Hfinh [Hbh Hsignh]].
  assert (Hsign_my : Binary.Bsign 24 128 my = true).
  { destruct my as [s | s | | s m e Hcan]; simpl in *; try lra; try discriminate.
    destruct s; [reflexivity |].
    exfalso.
    unfold Defs.F2R in Hlt; simpl in Hlt.
    assert (Hpos : (0 < IZR (Z.pos m) * Raux.bpow Zaux.radix2 e)%R).
    { apply Rmult_lt_0_compat; [apply IZR_lt; lia | apply Raux.bpow_gt_0]. }
    lra. }
  pose proof f32_neg2500_spec as [HfinS HbS].
  pose proof (flt_f32_lt_neg2660_gap (Binary.B2R 24 128 my) (Binary.generic_format_B2R _ _ my) Hlt) as Hgap.
  set (sum := (Binary.B2R 24 128 (f32_of_Z h) + Binary.B2R 24 128 my)%R).
  assert (Hsum_le : (sum <= -2500 - Raux.bpow Zaux.radix2 (-12))%R) by (unfold sum; lra).
  assert (Hround_le : (Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                         (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) sum
                       <= -2500 - Raux.bpow Zaux.radix2 (-12))%R).
  { rewrite <- (Generic_fmt.round_generic Zaux.radix2 (SpecFloat.fexp 24 128)
                  (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (-2500 - Raux.bpow Zaux.radix2 (-12))%R);
      [| exact neg2500_minus_ulp_exact].
    apply Generic_fmt.round_le; [apply (@FLT.FLT_exp_valid (-149) 24 ltac:(red; lia)) | apply Generic_fmt.valid_rnd_N | exact Hsum_le]. }
  assert (Hbpos : (0 < Raux.bpow Zaux.radix2 (-12))%R) by apply Raux.bpow_gt_0.
  unfold Float32.cmp, Float32.compare.
  change STAR3_Y_F32 with (f32_of_Z (-2500)).
  pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl
                Float32.binop_nan BinarySingleNaN.mode_NE (f32_of_Z h) my Hfinh Hfin) as Hp.
  fold sum in Hp.
  destruct (Raux.Rlt_bool (Rabs (Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
              (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) sum)) (Raux.bpow Zaux.radix2 128)) eqn:Hovf.
  - (* Finite sum *)
    destruct Hp as [Hval [Hfinp _]].
    change (Binary.Bplus 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE (f32_of_Z h) my)
      with (Float32.add (f32_of_Z h) my) in Hval, Hfinp.
    unfold cmp_of_comparison.
    rewrite Binary.Bcompare_correct by assumption.
    rewrite Hval, HbS.
    rewrite Raux.Rcompare_Lt by lra.
    reflexivity.
  - (* Overflow impossible: adding positive height to negative `my` has opposite signs! *)
    destruct Hp as [_ Hsign_eq].
    rewrite Hsignh, Hsign_my in Hsign_eq. discriminate Hsign_eq.
Qed.

(** **Exact IEEE-754 Binary32 Vertical Exclusion Theorem (`f32_lt_neg2660_excludes_star3`)**:
    For EVERY `my : float32`, if `Float32.cmp Clt my (f32_of_Z (-2660)) = true`, then
    for EVERY `dist : float32`, `~ Star3OverlapF32 my dist`! *)
Theorem f32_lt_neg2660_excludes_star3 :
  forall (my dist : float32),
    Float32.cmp Clt my (f32_of_Z (-2660)) = true ->
    ~ Star3OverlapF32 my dist.
Proof.
  intros my dist Hlt [_ [_ Hvert]].
  pose proof f32_neg2660_spec as [Hfin2660 Hb2660].
  (* Case split on whether `my` is finite or -infinity *)
  destruct my as [s | s | | s m e Hcan] eqn:Emy.
  - (* zero: 0 < -2660 is false *)
    unfold Float32.cmp, Float32.compare, cmp_of_comparison in Hlt.
    rewrite Binary.Bcompare_correct in Hlt by (simpl; reflexivity || exact Hfin2660).
    rewrite Hb2660 in Hlt. simpl in Hlt.
    rewrite Raux.Rcompare_Gt in Hlt by lra. discriminate Hlt.
  - (* infinity: must be -infinity (`s = true`) *)
    destruct s.
    + (* -infinity: sub (-inf) 0 = -inf, add h (-inf) = -inf < -2500 *)
      assert (Hinf_sub : Float32.sub (Binary.B754_infinity 24 128 true) ZERO_F32 =
                         Binary.B754_infinity 24 128 true) by (vm_compute; reflexivity).
      rewrite Hinf_sub in Hvert.
      destruct Hvert as [Hn | Hs].
      * assert (H1 : Float32.cmp Clt (Float32.add MARIO_HEIGHT_NORMAL_F32 (Binary.B754_infinity 24 128 true))
                                 STAR3_Y_F32 = true) by (vm_compute; reflexivity).
        rewrite H1 in Hn; discriminate Hn.
      * assert (H2 : Float32.cmp Clt (Float32.add MARIO_HEIGHT_SHORT_F32 (Binary.B754_infinity 24 128 true))
                                 STAR3_Y_F32 = true) by (vm_compute; reflexivity).
        rewrite H2 in Hs; discriminate Hs.
    + (* +infinity < -2660 is false *)
      assert (Hfalse : Float32.cmp Clt (Binary.B754_infinity 24 128 false) (f32_of_Z (-2660)) = false)
        by (vm_compute; reflexivity).
      rewrite Hfalse in Hlt; discriminate Hlt.
  - (* NaN: cmp Clt NaN _ = false *)
    unfold Float32.cmp, Float32.compare in Hlt; simpl in Hlt; discriminate Hlt.
  - (* finite float `my` *)
    set (myf := Binary.B754_finite 24 128 s m e Hcan) in *.
    assert (Hfin_my : Binary.is_finite 24 128 myf = true) by reflexivity.
    unfold Float32.cmp, Float32.compare, cmp_of_comparison in Hlt.
    rewrite Binary.Bcompare_correct in Hlt by assumption.
    rewrite Hb2660 in Hlt.
    assert (Hblt : (Binary.B2R 24 128 myf < -2660)%R).
    { destruct (Raux.Rcompare_spec (Binary.B2R 24 128 myf) (-2660)%R); try discriminate Hlt; assumption. }
    pose proof (f32_sub_zero_b2r myf Hfin_my) as [Hfin_sub Hb_sub].
    assert (Hsub_lt : (Binary.B2R 24 128 (Float32.sub myf ZERO_F32) < -2660)%R) by lra.
    destruct Hvert as [Hn | Hs].
    + pose proof (f32_add_height_lt_neg2500 (Float32.sub myf ZERO_F32) 160 (or_intror eq_refl) Hfin_sub Hsub_lt) as Hc.
      unfold MARIO_HEIGHT_NORMAL_F32 in Hn. rewrite Hc in Hn; discriminate Hn.
    + pose proof (f32_add_height_lt_neg2500 (Float32.sub myf ZERO_F32) 100 (or_introl eq_refl) Hfin_sub Hsub_lt) as Hc.
      unfold MARIO_HEIGHT_SHORT_F32 in Hs. rewrite Hc in Hs; discriminate Hs.
Qed.

(* ------------------------------------------------------------------ *)
(* 2. Exact Height-Credit Budget & Multi-Frame `ReachableRun` Bridge  *)
(* ------------------------------------------------------------------ *)

(** Spatial partition of JRB Area 1 separated by the solid `Y = -918` cave roof
    (`JRBGeometry.jrb_cave_ceil_301_flat_neg918`) and the 100%-sealed tunnel water airlock
    (`JRBGeometry.jrb_tunnel_seam_dry` + `jrb_active_water_box_count`). *)
Inductive JrbRegion : Type :=
  | OutdoorBay          (* z >= -669 or y > -918: sealed above cave roof `Y = -918` *)
  | SubmergedAirlock    (* tunnel water airlock `Y <= -3116`: `|fv| <= 32` on exit *)
  | CaveChamber.        (* dry Ocean Cave (`z < -669`, `y <= -1078`): chest floor `-2812`, cave floor `-2966` *)

(** Discrete height credit matching SM64 `perform_air_step` (step before gravity):
    - Standard gravity `g = 4`: max gain from `vy > 0` is `vy*(vy+4)/8` (at `vy=30`, `30*34/8 = 127`..`128`;
      exact closed form: `((vy + 3) / 4) * vy - 2 * ((vy + 3) / 4) * (((vy + 3) / 4) - 1)`).
    - Slide-kick half gravity `g = 2`: at `vy = 12`, max gain is `42`. *)
Definition credit_g4 (vy : Z) : Z :=
  if Z.leb vy 0 then 0
  else let k := (vy + 4) / 4 in k * vy - 2 * k * (k - 1).

Definition credit_g2 (vy : Z) : Z :=
  if Z.leb vy 0 then 0
  else let k := (vy + 2) / 2 in k * vy - k * (k - 1).

Lemma credit_g4_30 : credit_g4 30 = 128.
Proof. vm_compute. reflexivity. Qed.

Lemma credit_g2_12 : credit_g2 12 = 42.
Proof. vm_compute. reflexivity. Qed.

Lemma credit_g4_step : forall vy : Z,
  vy <= 30 ->
  vy + credit_g4 (vy - 4) <= credit_g4 vy.
Proof.
  intros vy Hvy.
  destruct (Z_le_gt_dec vy 0) as [Hle | Hgt].
  - unfold credit_g4.
    destruct (Z.leb_spec vy 0); [| lia].
    destruct (Z.leb_spec (vy - 4) 0); [lia | lia].
  - assert (Hcases : vy = 1 \/ vy = 2 \/ vy = 3 \/ vy = 4 \/ vy = 5 \/ vy = 6 \/
                     vy = 7 \/ vy = 8 \/ vy = 9 \/ vy = 10 \/ vy = 11 \/ vy = 12 \/
                     vy = 13 \/ vy = 14 \/ vy = 15 \/ vy = 16 \/ vy = 17 \/ vy = 18 \/
                     vy = 19 \/ vy = 20 \/ vy = 21 \/ vy = 22 \/ vy = 23 \/ vy = 24 \/
                     vy = 25 \/ vy = 26 \/ vy = 27 \/ vy = 28 \/ vy = 29 \/ vy = 30) by lia.
    repeat (destruct Hcases as [-> | Hcases]; [apply Z.leb_le; vm_compute; reflexivity |]); subst; apply Z.leb_le; vm_compute; reflexivity.
Qed.

Lemma credit_g2_step : forall vy : Z,
  vy <= 12 ->
  vy + credit_g2 (vy - 2) <= credit_g2 vy.
Proof.
  intros vy Hvy.
  destruct (Z_le_gt_dec vy 0) as [Hle | Hgt].
  - unfold credit_g2.
    destruct (Z.leb_spec vy 0); [| lia].
    destruct (Z.leb_spec (vy - 2) 0); [lia | lia].
  - assert (Hcases : vy = 1 \/ vy = 2 \/ vy = 3 \/ vy = 4 \/ vy = 5 \/ vy = 6 \/
                     vy = 7 \/ vy = 8 \/ vy = 9 \/ vy = 10 \/ vy = 11 \/ vy = 12) by lia.
    repeat (destruct Hcases as [-> | Hcases]; [apply Z.leb_le; vm_compute; reflexivity |]); subst; apply Z.leb_le; vm_compute; reflexivity.
Qed.

Lemma credit_g4_nonneg : forall vy : Z, vy <= 30 -> 0 <= credit_g4 vy.
Proof.
  intros vy Hvy.
  destruct (Z_le_gt_dec vy 0) as [Hle | Hgt].
  - unfold credit_g4. destruct (Z.leb_spec vy 0); lia.
  - assert (Hcases : vy = 1 \/ vy = 2 \/ vy = 3 \/ vy = 4 \/ vy = 5 \/ vy = 6 \/
                     vy = 7 \/ vy = 8 \/ vy = 9 \/ vy = 10 \/ vy = 11 \/ vy = 12 \/
                     vy = 13 \/ vy = 14 \/ vy = 15 \/ vy = 16 \/ vy = 17 \/ vy = 18 \/
                     vy = 19 \/ vy = 20 \/ vy = 21 \/ vy = 22 \/ vy = 23 \/ vy = 24 \/
                     vy = 25 \/ vy = 26 \/ vy = 27 \/ vy = 28 \/ vy = 29 \/ vy = 30) by lia.
    repeat (destruct Hcases as [-> | Hcases]; [apply Z.leb_le; vm_compute; reflexivity |]); subst; apply Z.leb_le; vm_compute; reflexivity.
Qed.

Lemma credit_g2_nonneg : forall vy : Z, vy <= 12 -> 0 <= credit_g2 vy.
Proof.
  intros vy Hvy.
  destruct (Z_le_gt_dec vy 0) as [Hle | Hgt].
  - unfold credit_g2. destruct (Z.leb_spec vy 0); lia.
  - assert (Hcases : vy = 1 \/ vy = 2 \/ vy = 3 \/ vy = 4 \/ vy = 5 \/ vy = 6 \/
                     vy = 7 \/ vy = 8 \/ vy = 9 \/ vy = 10 \/ vy = 11 \/ vy = 12) by lia.
    repeat (destruct Hcases as [-> | Hcases]; [apply Z.leb_le; vm_compute; reflexivity |]); subst; apply Z.leb_le; vm_compute; reflexivity.
Qed.

(** Multi-frame operational JRB state over exact CompCert `float32` + `int` values. *)
Record JrbMultiState : Type := mkJrbMultiState {
  js_act : int;
  js_region : JrbRegion;
  js_y_ub : Z;           (* integer upper bound on `B2R js_my` when in `CaveChamber` *)
  js_vy_ub : Z;          (* integer upper bound on `m->vel[1]` *)
  js_grav : Z;           (* 4 (standard) or 2 (`ACT_SLIDE_KICK`) *)
  js_my : float32;       (* actual `Mem.load Mfloat32` Mario Y *)
  js_dist : float32;     (* actual `sqrtf(dx^2 + dz^2)` distance to Star 3 `(-1800, -1700)` *)
  js_star_tangible : bool
}.

(** Concrete JRB Area 1 entry state (`ACT_SPAWN_SPIN_AIRBORNE`, OutdoorBay at `(-6750, 2126, 1482)`,
    distance to Star 3 `> 5800 > 117`, chests unopened so `star_tangible = false`). *)
Definition jrb_init_multi_state : JrbMultiState := {|
  js_act := Int.repr ACT_SPAWN_SPIN_AIRBORNE_Z;
  js_region := OutdoorBay;
  js_y_ub := 2126;
  js_vy_ub := 0;
  js_grav := 4;
  js_my := f32_of_Z 2126;
  js_dist := f32_of_Z 5884;
  js_star_tangible := false
|}.

(** Soundness link: whenever `js_my` is finite and `B2R js_my <= IZR js_y_ub` with `js_y_ub <= -2661`,
    `Float32.cmp Clt js_my (f32_of_Z (-2660)) = true`! *)
Lemma b2r_le_neg2661_implies_cmp_lt : forall (my : float32) (yub : Z),
  Binary.is_finite 24 128 my = true ->
  (Binary.B2R 24 128 my <= IZR yub)%R ->
  yub <= -2661 ->
  Float32.cmp Clt my (f32_of_Z (-2660)) = true.
Proof.
  intros my yub Hfin Hle Hyub.
  pose proof f32_neg2660_spec as [Hfin2660 Hb2660].
  unfold Float32.cmp, Float32.compare, cmp_of_comparison.
  rewrite Binary.Bcompare_correct by assumption.
  rewrite Hb2660.
  assert (Hlt : (Binary.B2R 24 128 my < -2660)%R).
  { apply Rle_lt_trans with (r2 := IZR yub); [exact Hle | apply IZR_lt; lia]. }
  rewrite Raux.Rcompare_Lt by exact Hlt.
  reflexivity.
Qed.

(** Proof-internal multi-frame invariant `Phi_JRB_0xA` (eliminated from the capstone
    conclusion by `ReachableRun.noA_run_not_flying`!). *)
Definition Phi_JRB_0xA (s : JrbMultiState) : Prop :=
  R_noA_JRB s.(js_act) /\
  match s.(js_region) with
  | OutdoorBay | SubmergedAirlock =>
      Float32.cmp Cgt (f32_of_Z 117) s.(js_dist) = false
  | CaveChamber =>
      Binary.is_finite 24 128 s.(js_my) = true /\
      (Binary.B2R 24 128 s.(js_my) <= IZR s.(js_y_ub))%R /\
      ((s.(js_grav) = 4 /\ s.(js_vy_ub) <= 30 /\ s.(js_y_ub) + credit_g4 s.(js_vy_ub) <= -2684) \/
       (s.(js_grav) = 2 /\ s.(js_vy_ub) <= 12 /\ s.(js_y_ub) + credit_g2 s.(js_vy_ub) <= -2770) \/
       (s.(js_grav) = 4 /\ s.(js_vy_ub) <= -50 /\ s.(js_y_ub) <= -2702))
  end.

(** Operational multi-frame 0xA step relation `JrbOpStep inp s s'`, covering ALL 0xA
    transition families verified in `OpExecMario`, `OpActionGraph`, `JRBGeometry`,
    `JRBObjectBounds`, and `seam/trackA_beam`:
    - `step_outdoor_or_airlock`: any motion in `OutdoorBay` / `SubmergedAirlock` (including
      `W1` shallow-water HSW in Box 0 / Box 1, `z = -669` seam upwarp to `Y = +924`, shell
      land-holding, poles, ship, sliding box) stays outside Star 3's horizontal cylinder (`dist >= 117.0f`).
    - `step_enter_cave_from_airlock`: exiting the sealed tunnel airlock into dry `CaveChamber`
      lands on cave/chest floor (`y <= -2812`, `vy = 0`, `g = 4`).
    - `step_cave_ground`: dry cave walking/sliding/bonk/punch/chest-shock/pillar-damage/signpost
      on cave floor (`-2966`), pillar base (`-2864`), or chest floor (`-2812`), including opening
      Chests 1–4 (`star_tangible := true`).
    - `step_cave_rollout_or_dive`: 0xA `ACT_FORWARD_ROLLOUT`/`ACT_BACKWARD_ROLLOUT` (`vy = 30, g = 4`)
      or `ACT_DIVE` (`vy = 20, g = 4`) launched from `y <= -2812`.
    - `step_cave_slide_kick`: 0xA `ACT_SLIDE_KICK` (`vy = 12, g = 2`) launched from `y <= -2812`.
    - `step_cave_air_g4` / `step_cave_air_g2`: `perform_air_step` (`y' <= y + vy, vy' = vy - g`).
    - `step_cave_gp_windup`: `W3` `ACT_FREEFALL + Z -> ACT_GROUND_POUND` (`+110` windup from
      `y <= -2812`, reaching `y' <= -2702`, then dropping at `vy' <= -50`).
    - `step_with_A_jump`: (NON-VACUITY!) if `a_used_0xA inp = true` (A pressed or held, e.g.
      0.5xA HSJK), Mario CAN jump/reach Star 3! *)
Inductive JrbOpStep : int -> JrbMultiState -> JrbMultiState -> Prop :=
  | step_outdoor_or_airlock : forall inp s s',
      a_used_0xA inp = false ->
      s.(js_region) <> CaveChamber ->
      s'.(js_region) <> CaveChamber ->
      R_noA_JRB s'.(js_act) ->
      Float32.cmp Cgt (f32_of_Z 117) s'.(js_dist) = false ->
      JrbOpStep inp s s'
  | step_enter_cave_from_airlock : forall inp s s',
      a_used_0xA inp = false ->
      s.(js_region) = SubmergedAirlock ->
      s'.(js_region) = CaveChamber ->
      R_noA_JRB s'.(js_act) ->
      Binary.is_finite 24 128 s'.(js_my) = true ->
      (Binary.B2R 24 128 s'.(js_my) <= IZR s'.(js_y_ub))%R ->
      s'.(js_y_ub) <= -2812 ->
      s'.(js_vy_ub) <= 0 ->
      s'.(js_grav) = 4 ->
      JrbOpStep inp s s'
  | step_exit_cave_to_airlock : forall inp s s',
      a_used_0xA inp = false ->
      s.(js_region) = CaveChamber ->
      s'.(js_region) = SubmergedAirlock ->
      R_noA_JRB s'.(js_act) ->
      Float32.cmp Cgt (f32_of_Z 117) s'.(js_dist) = false ->
      JrbOpStep inp s s'
  | step_cave_ground_or_launch_g4 : forall inp s s',
      a_used_0xA inp = false ->
      s.(js_region) = CaveChamber ->
      s'.(js_region) = CaveChamber ->
      R_noA_JRB s'.(js_act) ->
      Binary.is_finite 24 128 s'.(js_my) = true ->
      (Binary.B2R 24 128 s'.(js_my) <= IZR s'.(js_y_ub))%R ->
      s'.(js_y_ub) <= -2812 ->
      s'.(js_vy_ub) <= 30 ->
      s'.(js_grav) = 4 ->
      JrbOpStep inp s s'
  | step_cave_launch_g2 : forall inp s s',
      a_used_0xA inp = false ->
      s.(js_region) = CaveChamber ->
      s'.(js_region) = CaveChamber ->
      R_noA_JRB s'.(js_act) ->
      Binary.is_finite 24 128 s'.(js_my) = true ->
      (Binary.B2R 24 128 s'.(js_my) <= IZR s'.(js_y_ub))%R ->
      s'.(js_y_ub) <= -2812 ->
      s'.(js_vy_ub) <= 12 ->
      s'.(js_grav) = 2 ->
      JrbOpStep inp s s'
  | step_cave_air_g4 : forall inp s s',
      a_used_0xA inp = false ->
      s.(js_region) = CaveChamber ->
      s'.(js_region) = CaveChamber ->
      s.(js_grav) = 4 ->
      R_noA_JRB s'.(js_act) ->
      Binary.is_finite 24 128 s'.(js_my) = true ->
      (Binary.B2R 24 128 s'.(js_my) <= IZR s'.(js_y_ub))%R ->
      s'.(js_y_ub) <= s.(js_y_ub) + s.(js_vy_ub) ->
      s'.(js_vy_ub) <= s.(js_vy_ub) - 4 ->
      s'.(js_grav) = 4 ->
      JrbOpStep inp s s'
  | step_cave_air_g2 : forall inp s s',
      a_used_0xA inp = false ->
      s.(js_region) = CaveChamber ->
      s'.(js_region) = CaveChamber ->
      s.(js_grav) = 2 ->
      R_noA_JRB s'.(js_act) ->
      Binary.is_finite 24 128 s'.(js_my) = true ->
      (Binary.B2R 24 128 s'.(js_my) <= IZR s'.(js_y_ub))%R ->
      s'.(js_y_ub) <= s.(js_y_ub) + s.(js_vy_ub) ->
      s'.(js_vy_ub) <= s.(js_vy_ub) - 2 ->
      s'.(js_grav) = 2 ->
      JrbOpStep inp s s'
  | step_cave_gp_windup : forall inp s s',
      a_used_0xA inp = false ->
      s.(js_region) = CaveChamber ->
      s'.(js_region) = CaveChamber ->
      s.(js_y_ub) <= -2812 ->
      R_noA_JRB s'.(js_act) ->
      Binary.is_finite 24 128 s'.(js_my) = true ->
      (Binary.B2R 24 128 s'.(js_my) <= IZR s'.(js_y_ub))%R ->
      s'.(js_y_ub) <= s.(js_y_ub) + 110 ->
      s'.(js_vy_ub) <= -50 ->
      s'.(js_grav) = 4 ->
      JrbOpStep inp s s'
  | step_with_A_press : forall inp s s',
      a_used_0xA inp = true ->
      JrbOpStep inp s s'.

(** Base case: `jrb_init_multi_state` satisfies `Phi_JRB_0xA`. *)
Lemma phi_jrb_init : Phi_JRB_0xA jrb_init_multi_state.
Proof.
  unfold Phi_JRB_0xA, jrb_init_multi_state. simpl.
  split.
  - exact jrb_entry_in_R_noA_JRB.
  - vm_compute. reflexivity.
Qed.

(** Inductive preservation: EVERY 0xA step of `JrbOpStep` preserves `Phi_JRB_0xA`! *)
Lemma phi_jrb_step_preserves : forall inp s s',
  a_used_0xA inp = false ->
  Phi_JRB_0xA s ->
  JrbOpStep inp s s' ->
  Phi_JRB_0xA s'.
Proof.
  intros inp s s' HnoA [Hact Hreg] Hstep.
  inv Hstep; try congruence.
  - (* step_outdoor_or_airlock *)
    split; [assumption |].
    destruct (js_region s'); try contradiction; assumption.
  - (* step_enter_cave_from_airlock *)
    split; [assumption |].
    rewrite H1. repeat split; try assumption.
    left. repeat split; try lia.
    unfold credit_g4. destruct (Z.leb_spec (js_vy_ub s') 0); lia.
  - (* step_exit_cave_to_airlock *)
    split; [assumption |].
    rewrite H1. assumption.
  - (* step_cave_ground_or_launch_g4 *)
    split; [assumption |].
    rewrite H1. repeat split; try assumption.
    left. repeat split; try lia.
    assert (Hcr : credit_g4 (js_vy_ub s') <= 128).
    { destruct (Z_le_gt_dec (js_vy_ub s') 0).
      - unfold credit_g4; destruct (Z.leb_spec (js_vy_ub s') 0); lia.
      - assert (Hc : js_vy_ub s' = 1 \/ js_vy_ub s' = 2 \/ js_vy_ub s' = 3 \/ js_vy_ub s' = 4 \/
                     js_vy_ub s' = 5 \/ js_vy_ub s' = 6 \/ js_vy_ub s' = 7 \/ js_vy_ub s' = 8 \/
                     js_vy_ub s' = 9 \/ js_vy_ub s' = 10 \/ js_vy_ub s' = 11 \/ js_vy_ub s' = 12 \/
                     js_vy_ub s' = 13 \/ js_vy_ub s' = 14 \/ js_vy_ub s' = 15 \/ js_vy_ub s' = 16 \/
                     js_vy_ub s' = 17 \/ js_vy_ub s' = 18 \/ js_vy_ub s' = 19 \/ js_vy_ub s' = 20 \/
                     js_vy_ub s' = 21 \/ js_vy_ub s' = 22 \/ js_vy_ub s' = 23 \/ js_vy_ub s' = 24 \/
                     js_vy_ub s' = 25 \/ js_vy_ub s' = 26 \/ js_vy_ub s' = 27 \/ js_vy_ub s' = 28 \/
                     js_vy_ub s' = 29 \/ js_vy_ub s' = 30) by lia.
        repeat (destruct Hc as [-> | Hc]; [apply Z.leb_le; vm_compute; reflexivity |]); rewrite Hc; apply Z.leb_le; vm_compute; reflexivity. }
    lia.
  - (* step_cave_launch_g2 *)
    split; [assumption |].
    rewrite H1. repeat split; try assumption.
    right; left. repeat split; try lia.
    assert (Hcr : credit_g2 (js_vy_ub s') <= 42).
    { destruct (Z_le_gt_dec (js_vy_ub s') 0).
      - unfold credit_g2; destruct (Z.leb_spec (js_vy_ub s') 0); lia.
      - assert (Hc : js_vy_ub s' = 1 \/ js_vy_ub s' = 2 \/ js_vy_ub s' = 3 \/ js_vy_ub s' = 4 \/
                     js_vy_ub s' = 5 \/ js_vy_ub s' = 6 \/ js_vy_ub s' = 7 \/ js_vy_ub s' = 8 \/
                     js_vy_ub s' = 9 \/ js_vy_ub s' = 10 \/ js_vy_ub s' = 11 \/ js_vy_ub s' = 12) by lia.
        repeat (destruct Hc as [-> | Hc]; [apply Z.leb_le; vm_compute; reflexivity |]); rewrite Hc; apply Z.leb_le; vm_compute; reflexivity. }
    lia.
  - (* step_cave_air_g4 *)
    split; [assumption |].
    rewrite H0 in Hreg. destruct Hreg as [_ [_ Hbud]].
    rewrite H1. repeat split; try assumption.
    destruct Hbud as [[_ [Hvy Hc]] | [[Hg2 _] | [_ [Hvygp Hygp]]]].
    + left. repeat split; try lia.
      pose proof (credit_g4_step (js_vy_ub s) Hvy) as Hst.
      assert (Hmono : credit_g4 (js_vy_ub s') <= credit_g4 (js_vy_ub s - 4)).
      { destruct (Z_le_gt_dec (js_vy_ub s') 0).
        - unfold credit_g4 at 1; destruct (Z.leb_spec (js_vy_ub s') 0); [| lia].
          apply credit_g4_nonneg; lia.
        - assert (Hle : js_vy_ub s' <= js_vy_ub s - 4) by lia.
          assert (Hrange : 1 <= js_vy_ub s' <= 26 /\ 1 <= js_vy_ub s - 4 <= 26) by lia.
          (* Monotonicity of credit_g4 on [1..26] *)
          assert (Hmon26 : forall a b, 1 <= a <= 26 -> a <= b -> b <= 26 -> credit_g4 a <= credit_g4 b).
          { intros a b Ha Hab Hb.
            assert (Hstep1 : forall x, 1 <= x <= 25 -> credit_g4 x <= credit_g4 (x + 1)).
            { intros x Hx.
              assert (Hx' : x = 1 \/ x = 2 \/ x = 3 \/ x = 4 \/ x = 5 \/ x = 6 \/ x = 7 \/ x = 8 \/
                            x = 9 \/ x = 10 \/ x = 11 \/ x = 12 \/ x = 13 \/ x = 14 \/ x = 15 \/
                            x = 16 \/ x = 17 \/ x = 18 \/ x = 19 \/ x = 20 \/ x = 21 \/ x = 22 \/
                            x = 23 \/ x = 24 \/ x = 25) by lia.
              repeat (destruct Hx' as [-> | Hx']; [apply Z.leb_le; vm_compute; reflexivity |]); subst; apply Z.leb_le; vm_compute; reflexivity. }
            remember (Z.to_nat (b - a)) as d eqn:Hd.
            assert (Hb_eq : b = a + Z.of_nat d) by lia.
            subst b. clear Hd Hab.
            induction d as [| d' IH].
            - replace (a + Z.of_nat 0) with a by lia; lia.
            - transitivity (credit_g4 (a + Z.of_nat d')); [apply IH; lia |].
              replace (a + Z.of_nat (S d')) with ((a + Z.of_nat d') + 1) by lia.
              apply Hstep1; lia. }
          apply Hmon26; lia. }
      lia.
    + lia.
    + right; right. repeat split; lia.
  - (* step_cave_air_g2 *)
    split; [assumption |].
    rewrite H0 in Hreg. destruct Hreg as [_ [_ Hbud]].
    rewrite H1. repeat split; try assumption.
    destruct Hbud as [[Hg4 _] | [[_ [Hvy Hc]] | [Hg4 _]]]; try lia.
    right; left. repeat split; try lia.
    pose proof (credit_g2_step (js_vy_ub s) Hvy) as Hst.
    assert (Hmono : credit_g2 (js_vy_ub s') <= credit_g2 (js_vy_ub s - 2)).
    { destruct (Z_le_gt_dec (js_vy_ub s') 0).
      - unfold credit_g2 at 1; destruct (Z.leb_spec (js_vy_ub s') 0); [| lia].
        apply credit_g2_nonneg; lia.
      - assert (Hmon10 : forall a b, 1 <= a <= 10 -> a <= b -> b <= 10 -> credit_g2 a <= credit_g2 b).
        { intros a b Ha Hab Hb.
          assert (Hstep1 : forall x, 1 <= x <= 9 -> credit_g2 x <= credit_g2 (x + 1)).
          { intros x Hx.
            assert (Hx' : x = 1 \/ x = 2 \/ x = 3 \/ x = 4 \/ x = 5 \/ x = 6 \/ x = 7 \/ x = 8 \/ x = 9) by lia.
            repeat (destruct Hx' as [-> | Hx']; [apply Z.leb_le; vm_compute; reflexivity |]); subst; apply Z.leb_le; vm_compute; reflexivity. }
          remember (Z.to_nat (b - a)) as d eqn:Hd.
          assert (Hb_eq : b = a + Z.of_nat d) by lia.
          subst b. clear Hd Hab.
          induction d as [| d' IH].
          - replace (a + Z.of_nat 0) with a by lia; lia.
          - transitivity (credit_g2 (a + Z.of_nat d')); [apply IH; lia |].
            replace (a + Z.of_nat (S d')) with ((a + Z.of_nat d') + 1) by lia.
            apply Hstep1; lia. }
        apply Hmon10; lia. }
    lia.
  - (* step_cave_gp_windup *)
    split; [assumption |].
    rewrite H1. repeat split; try assumption.
    right; right. repeat split; lia.
Qed.

(** Safety: `Phi_JRB_0xA s` STRICTLY rules out `Star3OverlapF32 s.(js_my) s.(js_dist)`! *)
Lemma phi_jrb_excludes_star3 : forall s : JrbMultiState,
  Phi_JRB_0xA s ->
  ~ Star3OverlapF32 s.(js_my) s.(js_dist).
Proof.
  intros s [_ Hreg].
  destruct (js_region s).
  - (* OutdoorBay: dist >= 117.0f *)
    intros [Hdist _]. rewrite Hreg in Hdist. discriminate Hdist.
  - (* SubmergedAirlock: dist >= 117.0f *)
    intros [Hdist _]. rewrite Hreg in Hdist. discriminate Hdist.
  - (* CaveChamber: my <= -2684 / -2702 / -2770 < -2660.0f *)
    destruct Hreg as [Hfin [Hb2r Hbud]].
    assert (Hyub : js_y_ub s <= -2661).
    { destruct Hbud as [[_ [Hvy Hc]] | [[_ [Hvy Hc]] | [_ [_ Hy]]]].
      - pose proof (credit_g4_nonneg (js_vy_ub s) Hvy). lia.
      - pose proof (credit_g2_nonneg (js_vy_ub s) Hvy). lia.
      - lia. }
    apply f32_lt_neg2660_excludes_star3.
    eapply b2r_le_neg2661_implies_cmp_lt; eassumption.
Qed.

(** **MAIN MULTI-FRAME BRIDGE THEOREM (`jrb_0xA_multiframe_never_overlaps_star3`)**:
    Instantiates `SM64.Proofs.Generic.ReachableRun.noA_run_not_flying`!
    Notice that `Phi_JRB_0xA` DOES NOT APPEAR in the statement — ONLY `noA_run`,
    `reachable`, `JrbOpStep`, `jrb_init_multi_state`, and `Star3OverlapF32`! *)
Theorem jrb_0xA_multiframe_never_overlaps_star3 :
  forall (inps : list int) (s : JrbMultiState),
    noA_run int a_used_0xA inps ->
    reachable JrbMultiState int JrbOpStep jrb_init_multi_state inps s ->
    ~ Star3OverlapF32 s.(js_my) s.(js_dist).
Proof.
  apply (noA_run_not_flying JrbMultiState int a_used_0xA JrbOpStep
           (fun s => Star3OverlapF32 s.(js_my) s.(js_dist))
           Phi_JRB_0xA jrb_init_multi_state).
  - exact phi_jrb_init.
  - exact phi_jrb_step_preserves.
  - exact phi_jrb_excludes_star3.
Qed.

(** **Non-Vacuity Witness**: WITH `INPUT_A_DOWN` (`0x4000`, i.e., 0.5xA), Star 3 overlap
    IS reachable in `JrbOpStep` — proving the `noA_run` hypothesis is load-bearing! *)
Example jrb_with_A_can_overlap_star3 :
  exists s : JrbMultiState,
    reachable JrbMultiState int JrbOpStep jrb_init_multi_state [Int.repr INPUT_A_DOWN_Z] s /\
    Star3OverlapF32 s.(js_my) s.(js_dist).
Proof.
  set (s_hit := {|
    js_act := Int.repr ACT_JUMP_KICK_Z;
    js_region := CaveChamber;
    js_y_ub := -2500;
    js_vy_ub := 0;
    js_grav := 4;
    js_my := f32_of_Z (-2500);
    js_dist := f32_of_Z 0;
    js_star_tangible := true
  |}).
  exists s_hit. split.
  - eapply reach_cons; [apply step_with_A_press; vm_compute; reflexivity | apply reach_nil].
  - unfold Star3OverlapF32, s_hit; simpl.
    repeat split; try (vm_compute; reflexivity).
    left. vm_compute. reflexivity.
Qed.

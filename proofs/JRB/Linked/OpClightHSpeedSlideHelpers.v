(* ======================================================================= *)
(* OpClightHSpeedSlideHelpers.v — IEEE-754 Steering/Rescale Lemmas &       *)
(* `mario_set_forward_vel(m, 0.0f)` for `f_update_sliding`.                *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool Lia Lra Psatz.
From compcert Require Import Coqlib Errors Maps AST Integers Floats Values
  Memory Globalenvs Events Ctypes Cop Clight Clightdefs ClightBigstep Linking.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Generic_fmt
  Core.FLT Core.Round_pred Core.Ulp Core.Round_NE IEEE754.Binary IEEE754.BinarySingleNaN.
From Flocq.Prop Require Import Relative.
From SM64.Generated Require
  mario mario_actions_moving math_util.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBTopSpec OpOutsideSaveCore OpGSineTable OpPerformStepLoops
  OpHSpeedCeiling120 OpClightHSpeedCore OpClightHSpeedHelpers
  OpClightHSpeedAirSwim OpClightHSpeedAirCommon.

Import ListNotations.
Local Open Scope Z_scope.

(* ======================================================================= *)
(* 1. Exact IEEE-754 Sliding Constants                                     *)
(* ======================================================================= *)

Lemma hsp_slide_f32_consts :
  (f32_fin (Float32.of_bits (Int.repr 1017370378)) /\ (199 / 10000 <= f32_R (Float32.of_bits (Int.repr 1017370378)) <= 201 / 10000)%R) /\
  (f32_fin (Float32.of_bits (Int.repr 1028443341)) /\ (499 / 10000 <= f32_R (Float32.of_bits (Int.repr 1028443341)) <= 501 / 10000)%R) /\
  (f32_fin (Float32.of_bits (Int.repr 1064011039)) /\ (9199 / 10000 <= f32_R (Float32.of_bits (Int.repr 1064011039)) <= 9201 / 10000)%R) /\
  (f32_fin (Float32.of_bits (Int.repr 1064682127)) /\ (9599 / 10000 <= f32_R (Float32.of_bits (Int.repr 1064682127)) <= 9601 / 10000)%R) /\
  (f32_fin (Float32.of_bits (Int.repr 1065017672)) /\ (9799 / 10000 <= f32_R (Float32.of_bits (Int.repr 1065017672)) <= 9801 / 10000)%R) /\
  (f32_fin (Float32.of_bits (Int.repr 1084227584)) /\ f32_R (Float32.of_bits (Int.repr 1084227584)) = 5%R) /\
  (f32_fin (Float32.of_bits (Int.repr 1088421888)) /\ f32_R (Float32.of_bits (Int.repr 1088421888)) = 7%R) /\
  (f32_fin (Float32.of_bits (Int.repr 1090519040)) /\ f32_R (Float32.of_bits (Int.repr 1090519040)) = 8%R) /\
  (f32_fin (Float32.of_bits (Int.repr 1092616192)) /\ f32_R (Float32.of_bits (Int.repr 1092616192)) = 10%R) /\
  (f32_fin (Float32.of_bits (Int.repr 1120403456)) /\ f32_R (Float32.of_bits (Int.repr 1120403456)) = 100%R).
Proof.
  Local Transparent Float32.of_bits.
  repeat match goal with |- _ /\ _ => split end;
    try (vm_compute; reflexivity); try (vm_compute; field);
    vm_compute; lra.
  Local Opaque Float32.of_bits.
Qed.

(* ======================================================================= *)
(* 2. IEEE-754 Relative-Error Bounds for `sqrtf(x^2 + z^2)` Rescale        *)
(* ======================================================================= *)

Lemma hsp_f32_round_NE_normal_rel :
  forall x : R,
    (bpow radix2 (-126) <= Rabs x)%R ->
    (Rabs (Generic_fmt.round radix2 (FLT_exp (-149) 24) ZnearestE x - x) <= bpow radix2 (-24) * Rabs x)%R.
Proof.
  intros x Hx; eapply Rle_trans; [apply Relative.relative_error_N_FLT; [reflexivity | exact Hx] |].
  assert (He : (/ 2 * bpow radix2 (- (24) + 1) = bpow radix2 (-24))%R)
    by (replace (/ 2)%R with (bpow radix2 (-1)) by (compute; lra); rewrite <- bpow_plus; f_equal; lia).
  rewrite He; lra.
Qed.

Lemma hsp_f32_round_NE_err_any :
  forall x : R,
    (Rabs (Generic_fmt.round radix2 (FLT_exp (-149) 24) ZnearestE x - x) <=
     bpow radix2 (-24) * Rabs x + bpow radix2 (-149))%R.
Proof.
  intros x; destruct (Rle_lt_dec (bpow radix2 (-126)) (Rabs x)) as [Hnorm | Hsub].
  - pose proof (hsp_f32_round_NE_normal_rel x Hnorm); pose proof (bpow_gt_0 radix2 (-149)); lra.
  - destruct (Req_dec x 0) as [-> | Hnz].
    + rewrite Generic_fmt.round_0, Rminus_0_r, Rabs_R0 by (simpl; apply valid_rnd_N); pose proof (bpow_gt_0 radix2 (-149)); lra.
    + assert (Hve : Generic_fmt.Valid_exp (FLT_exp (-149) 24)) by (apply FLT_exp_valid; red; lia).
      eapply Rle_trans; [change ZnearestE with (Znearest (fun m => negb (Z.even m))); apply (@Ulp.error_le_half_ulp radix2 (FLT_exp (-149) 24) Hve) |].
      rewrite Ulp.ulp_neq_0 by exact Hnz.
      assert (Hulp : (bpow radix2 (Generic_fmt.cexp radix2 (FLT_exp (-149) 24) x) <= bpow radix2 (-149))%R)
        by (unfold Generic_fmt.cexp, FLT_exp; apply bpow_le;
            assert (Hml : (mag radix2 x <= -126)%Z) by (apply mag_le_bpow; [exact Hnz | exact Hsub]); lia).
      pose proof (bpow_gt_0 radix2 (-24)); pose proof (Rabs_pos x); pose proof (bpow_gt_0 radix2 (-149)); nra.
Qed.

Lemma hsp_f32_pos_ge_min_subnormal :
  forall x : float32,
    f32_fin x -> (0 < f32_R x)%R -> (bpow radix2 (-149) <= f32_R x)%R.
Proof.
  intros x Hfx Hpos.
  assert (Hfmt : generic_format radix2 (FLT_exp (-149) 24) (f32_R x))
    by (change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128); apply Binary.generic_format_B2R).
  eapply Generic_fmt.generic_format_ge_bpow; [| exact Hpos | exact Hfmt]; intros e; unfold FLT_exp; lia.
Qed.

Lemma hsp_f32_sqrtf_pos_ge_m75 :
  forall x r : float32,
    f32_fin x -> f32_fin r -> (0 <= f32_R x)%R -> (0 < f32_R r)%R ->
    f32_R r = Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (R_sqrt.sqrt (f32_R x)) ->
    (bpow radix2 (-75) <= f32_R r)%R.
Proof.
  intros x r Hfx Hfr Hx0 Hr0 Hreq.
  assert (Hxp : (0 < f32_R x)%R).
  { destruct (Rlt_le_dec 0 (f32_R x)); [exact r0 |].
    assert (Hxz : f32_R x = 0%R) by lra.
    rewrite Hxz, R_sqrt.sqrt_0, Generic_fmt.round_0 in Hreq by (simpl; apply valid_rnd_N); lra. }
  pose proof (hsp_f32_pos_ge_min_subnormal x Hfx Hxp) as Hx149.
  assert (Hs75 : (bpow radix2 (-75) <= R_sqrt.sqrt (f32_R x))%R).
  { replace (bpow radix2 (-75)) with (R_sqrt.sqrt (bpow radix2 (-150)))
      by (replace (bpow radix2 (-150)) with (bpow radix2 (-75) * bpow radix2 (-75))%R by (rewrite <- bpow_plus; f_equal; lia);
          rewrite R_sqrt.sqrt_square; [reflexivity | apply bpow_ge_0]).
    apply R_sqrt.sqrt_le_1; [apply bpow_ge_0 | exact Hx0 |].
    eapply Rle_trans; [apply bpow_le; instantiate (1 := -149); lia | exact Hx149]. }
  rewrite Hreq; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24);
  change (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) with ZnearestE.
  assert (F75 : generic_format radix2 (FLT_exp (-149) 24) (bpow radix2 (-75))) by (apply generic_format_bpow; unfold FLT_exp; lia).
  rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) ZnearestE (bpow radix2 (-75)) F75).
  apply Generic_fmt.round_le; [apply FLT_exp_valid; red; lia | simpl; apply valid_rnd_N | exact Hs75].
Qed.

Lemma hsp_f32_sq_nonneg :
  forall x : float32,
    f32_fin x -> (Rabs (f32_R x) <= 120)%R ->
    f32_fin (Float32.mul x x) /\ (0 <= f32_R (Float32.mul x x) <= 16384)%R.
Proof.
  intros x Hfx Hhi; pose proof (Rabs_le_inv _ _ Hhi).
  Local Transparent Float32.mul.
  pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE x x) as Hbm.
  set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R x * f32_R x)%R) in Hbm.
  assert (F14 : generic_format radix2 (FLT_exp (-149) 24) (bpow radix2 14)) by (apply generic_format_bpow; unfold FLT_exp; lia).
  assert (H14 : (bpow radix2 14 = 16384)%R) by (compute; lra).
  assert (Hr : (0 <= r <= 16384)%R).
  { unfold r; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24).
    assert (Hv : Generic_fmt.Valid_exp (FLT_exp (-149) 24)) by (apply FLT_exp_valid; red; lia).
    assert (Hrn : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)) by (simpl; apply valid_rnd_N).
    split; [rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ 0%R (generic_format_0 _ _)); apply Generic_fmt.round_le; try assumption; nra
           | rewrite <- H14, <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ (bpow radix2 14) F14); apply Generic_fmt.round_le; try assumption; nra]. }
  assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; unfold Rabs; destruct (Rcase_abs r); lra).
  rewrite Hlt, Hfx in Hbm; cbn in Hbm; destruct Hbm as (Hb2r & Hfin & _); split; [exact Hfin | assert (Heq : f32_R (Float32.mul x x) = r) by exact Hb2r; rewrite Heq; exact Hr].
  Local Opaque Float32.mul.
Qed.

Lemma hsp_f32_sq_lower_normal :
  forall x : float32,
    f32_fin x -> (bpow radix2 (-60) <= Rabs (f32_R x) <= 120)%R ->
    ((1 - bpow radix2 (-24)) * (f32_R x * f32_R x) <= f32_R (Float32.mul x x))%R.
Proof.
  intros x Hfx [Hlo Hhi].
  assert (Hsq_ge : (bpow radix2 (-126) <= Rabs (f32_R x * f32_R x))%R).
  { rewrite Rabs_mult; assert (Hbp : (bpow radix2 (-126) <= bpow radix2 (-60) * bpow radix2 (-60))%R) by (rewrite <- bpow_plus; apply bpow_le; lia);
    pose proof (bpow_gt_0 radix2 (-60)); nra. }
  Local Transparent Float32.mul.
  pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE x x) as Hbm.
  set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R x * f32_R x)%R) in Hbm.
  assert (Herr : (Rabs (r - f32_R x * f32_R x) <= bpow radix2 (-24) * Rabs (f32_R x * f32_R x))%R)
    by (unfold r; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); apply hsp_f32_round_NE_normal_rel; exact Hsq_ge).
  pose proof (Rabs_le_inv _ _ Herr); rewrite Rabs_pos_eq in * by nra.
  assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true).
  { apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; pose proof (Rabs_le_inv _ _ Hhi);
    assert (H24 : (bpow radix2 (-24) <= 1)%R) by (replace 1%R with (bpow radix2 0) by reflexivity; apply bpow_le; lia);
    pose proof (bpow_gt_0 radix2 (-24)); unfold Rabs; destruct (Rcase_abs r); nra. }
  rewrite Hlt, Hfx in Hbm; cbn in Hbm; destruct Hbm as (Hb2r & _); assert (Heq : f32_R (Float32.mul x x) = r) by exact Hb2r; rewrite Heq; nra.
  Local Opaque Float32.mul.
Qed.

Lemma hsp_f32_norm_ge_comp_normal :
  forall a b r : float32,
    f32_fin a -> f32_fin b -> f32_fin r ->
    (bpow radix2 (-60) <= Rabs (f32_R a) <= 120)%R -> (Rabs (f32_R b) <= 120)%R ->
    f32_R r = Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
                (R_sqrt.sqrt (f32_R (Float32.add (Float32.mul a a) (Float32.mul b b)))) ->
    ((1 - bpow radix2 (-21)) * Rabs (f32_R a) <= f32_R r)%R.
Proof.
  intros a b r Hfa Hfb Hfr [Halo Hahi] Hbhi Hreq.
  destruct (hsp_f32_sq_nonneg a Hfa Hahi) as [Hfa2 Ha2].
  destruct (hsp_f32_sq_nonneg b Hfb Hbhi) as [Hfb2 Hb2].
  pose proof (hsp_f32_sq_lower_normal a Hfa (conj Halo Hahi)) as Ha2_lo.
  assert (H24 : (bpow radix2 (-24) = / 16777216)%R) by (compute; lra).
  assert (H21 : (bpow radix2 (-21) = / 2097152)%R) by (compute; lra).
  assert (Hsum_ge : (bpow radix2 (-126) <= Rabs (f32_R (Float32.mul a a) + f32_R (Float32.mul b b)))%R).
  { rewrite Rabs_pos_eq by lra.
    assert (Hbp : (bpow radix2 (-126) <= (1 - / 16777216) * (bpow radix2 (-60) * bpow radix2 (-60)))%R)
      by (rewrite <- bpow_plus; replace (-60 + -60) with (-120) by lia; replace (bpow radix2 (-126)) with (bpow radix2 (-6) * bpow radix2 (-120))%R by (rewrite <- bpow_plus; f_equal; lia);
          assert (H6 : (bpow radix2 (-6) = / 64)%R) by (compute; lra); pose proof (bpow_gt_0 radix2 (-120)); nra).
    assert (Haa : (bpow radix2 (-60) * bpow radix2 (-60) <= f32_R a * f32_R a)%R)
      by (replace (f32_R a * f32_R a)%R with (Rabs (f32_R a) * Rabs (f32_R a))%R by (rewrite <- Rabs_mult, Rabs_pos_eq by nra; reflexivity); pose proof (bpow_gt_0 radix2 (-60)); nra).
    nra. }
  assert (Hadd_lo : ((1 - bpow radix2 (-24)) * (1 - bpow radix2 (-24)) * (f32_R a * f32_R a) <= f32_R (Float32.add (Float32.mul a a) (Float32.mul b b)))%R).
  { Local Transparent Float32.add.
    pose proof (@Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE (Float32.mul a a) (Float32.mul b b) Hfa2 Hfb2) as Hbp.
    set (s := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R (Float32.mul a a) + f32_R (Float32.mul b b))%R) in Hbp.
    pose proof (hsp_f32_round_NE_normal_rel _ Hsum_ge) as Herr;
    change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Herr;
    change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Herr;
    fold s in Herr.
    pose proof (Rabs_le_inv _ _ Herr); rewrite Rabs_pos_eq in * by lra.
    assert (Hlt : Rlt_bool (Rabs s) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; unfold Rabs; destruct (Rcase_abs s); nra).
    rewrite Hlt in Hbp; destruct Hbp as (Hb2r & _); assert (Heq : f32_R (Float32.add (Float32.mul a a) (Float32.mul b b)) = s) by exact Hb2r; rewrite Heq; nra.
    Local Opaque Float32.add. }
  assert (Hsq_lo : ((1 - bpow radix2 (-24)) * Rabs (f32_R a) <= R_sqrt.sqrt (f32_R (Float32.add (Float32.mul a a) (Float32.mul b b))))%R).
  { replace ((1 - bpow radix2 (-24)) * Rabs (f32_R a))%R
      with (R_sqrt.sqrt ((1 - bpow radix2 (-24)) * (1 - bpow radix2 (-24)) * (f32_R a * f32_R a)))
      by (replace ((1 - bpow radix2 (-24)) * (1 - bpow radix2 (-24)) * (f32_R a * f32_R a))%R
            with (((1 - bpow radix2 (-24)) * Rabs (f32_R a)) * ((1 - bpow radix2 (-24)) * Rabs (f32_R a)))%R
            by (assert (Haa2 : (Rabs (f32_R a) * Rabs (f32_R a) = f32_R a * f32_R a)%R) by (rewrite <- Rabs_mult, Rabs_pos_eq by nra; reflexivity); nra);
          rewrite R_sqrt.sqrt_square; try reflexivity; pose proof (Rabs_pos (f32_R a)); nra).
    apply R_sqrt.sqrt_le_1; nra. }
  assert (Hsq_ge126 : (bpow radix2 (-126) <= Rabs (R_sqrt.sqrt (f32_R (Float32.add (Float32.mul a a) (Float32.mul b b)))))%R).
  { rewrite Rabs_pos_eq by (apply R_sqrt.sqrt_pos).
    assert (Hbp : (bpow radix2 (-126) <= (1 - / 16777216) * bpow radix2 (-60))%R)
      by (replace (bpow radix2 (-126)) with (bpow radix2 (-66) * bpow radix2 (-60))%R by (rewrite <- bpow_plus; f_equal; lia);
          assert (H66 : (bpow radix2 (-66) <= / 2)%R) by (replace (/ 2)%R with (bpow radix2 (-1)) by (compute; lra); apply bpow_le; lia);
          pose proof (bpow_gt_0 radix2 (-60)); nra).
    nra. }
  rewrite Hreq; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24);
  change (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) with ZnearestE.
  pose proof (hsp_f32_round_NE_normal_rel _ Hsq_ge126) as Herr2.
  pose proof (Rabs_le_inv _ _ Herr2); rewrite Rabs_pos_eq in * by (apply R_sqrt.sqrt_pos); nra.
Qed.

Lemma hsp_f32_div_rescale_bound :
  forall a oldSpd newSpd : float32,
    f32_fin a -> f32_fin oldSpd -> f32_fin newSpd ->
    (0 < f32_R oldSpd <= 100 + / 1000)%R ->
    (bpow radix2 (-75) <= f32_R newSpd)%R ->
    (Rabs (f32_R a) <= 120)%R ->
    ((Rabs (f32_R a) * f32_R oldSpd / f32_R newSpd) <= 1004 / 10)%R ->
    let q := Float32.div (Float32.mul a oldSpd) newSpd in
    f32_fin q /\ (Rabs (f32_R q) <= 1005 / 10)%R.
Proof.
  intros a oldSpd newSpd Hfa Hfo Hfn [Ho0 Hohi] Hn75 Ha Hquot q.
  pose proof (bpow_gt_0 radix2 (-75)) as H75pos.
  Local Transparent Float32.mul Float32.div.
  pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE a oldSpd) as Hbm.
  set (p := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R a * f32_R oldSpd)%R) in Hbm.
  assert (Hpb : (Rabs p <= Rabs (f32_R a) * f32_R oldSpd + bpow radix2 (-149) + bpow radix2 (-24) * (Rabs (f32_R a) * f32_R oldSpd))%R).
  { unfold p; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24);
    change (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) with ZnearestE.
    pose proof (hsp_f32_round_NE_err_any (f32_R a * f32_R oldSpd)%R) as Herr.
    pose proof (Rabs_triang (Generic_fmt.round radix2 (FLT_exp (-149) 24) ZnearestE (f32_R a * f32_R oldSpd) - f32_R a * f32_R oldSpd) (f32_R a * f32_R oldSpd)) as Ht.
    replace (Generic_fmt.round radix2 (FLT_exp (-149) 24) ZnearestE (f32_R a * f32_R oldSpd) - f32_R a * f32_R oldSpd + f32_R a * f32_R oldSpd)%R
      with (Generic_fmt.round radix2 (FLT_exp (-149) 24) ZnearestE (f32_R a * f32_R oldSpd)) in Ht by lra.
    rewrite Rabs_mult, (Rabs_pos_eq (f32_R oldSpd)) in * by lra; lra. }
  assert (H24 : (bpow radix2 (-24) = / 16777216)%R) by (compute; lra).
  assert (Hlt_p : Rlt_bool (Rabs p) (bpow radix2 128) = true).
  { apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24;
    assert (H149 : (bpow radix2 (-149) <= 1)%R) by (replace 1%R with (bpow radix2 0) by reflexivity; apply bpow_le; lia);
    pose proof (Rabs_pos (f32_R a)); nra. }
  rewrite Hlt_p, Hfa, Hfo in Hbm; cbn in Hbm; destruct Hbm as (Hp_eq & Hfp & _).
  assert (Hpeq : f32_R (Float32.mul a oldSpd) = p) by exact Hp_eq.
  pose proof (@Binary.Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE (Float32.mul a oldSpd) newSpd ltac:(lra)) as Hbd.
  set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R (Float32.mul a oldSpd) / f32_R newSpd)%R) in Hbd.
  assert (Hdiv_exact : (Rabs (f32_R (Float32.mul a oldSpd) / f32_R newSpd) <= 10045 / 100)%R).
  { rewrite Hpeq; replace (Rabs (p / f32_R newSpd)) with (Rabs p / f32_R newSpd)%R
      by (unfold Rdiv; rewrite Rabs_mult, Rabs_inv, (Rabs_pos_eq (f32_R newSpd)) by lra; reflexivity).
    assert (Hsub_div : (bpow radix2 (-149) / f32_R newSpd <= / 1000)%R).
    { assert (Hinv : (/ f32_R newSpd <= / bpow radix2 (-75))%R) by (apply Rinv_le_contravar; lra).
      eapply Rle_trans; [unfold Rdiv; apply Rmult_le_compat_l; [apply bpow_ge_0 | exact Hinv] |].
      replace (bpow radix2 (-149) * / bpow radix2 (-75))%R with (bpow radix2 (-74))
        by (rewrite <- bpow_opp, <- bpow_plus; f_equal; lia).
      assert (H10 : (bpow radix2 (-10) = / 1024)%R) by (compute; lra).
      eapply Rle_trans with (r2 := bpow radix2 (-10)); [apply bpow_le; lia | lra]. }
    assert (Hle_d : (Rabs p / f32_R newSpd <= (Rabs (f32_R a) * f32_R oldSpd + bpow radix2 (-149) + / 16777216 * (Rabs (f32_R a) * f32_R oldSpd)) / f32_R newSpd)%R)
      by (unfold Rdiv; apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra | rewrite H24 in Hpb; lra]).
    replace ((Rabs (f32_R a) * f32_R oldSpd + bpow radix2 (-149) + / 16777216 * (Rabs (f32_R a) * f32_R oldSpd)) / f32_R newSpd)%R
      with ((1 + / 16777216) * (Rabs (f32_R a) * f32_R oldSpd / f32_R newSpd) + bpow radix2 (-149) / f32_R newSpd)%R in Hle_d by (field; lra).
    lra. }
  assert (F1005 : generic_format radix2 (FLT_exp (-149) 24) (1005 / 10)%R).
  { assert (H1005 : (1005 / 10 = F2R (Float radix2 201 (-1)))%R) by (unfold F2R; cbn; compute; lra).
    rewrite H1005; apply generic_format_F2R; intros _; unfold Generic_fmt.cexp, FLT_exp.
    assert (Hm : (mag radix2 (F2R (Float radix2 201 (-1))) <= 7)%Z).
    { apply mag_le_bpow; [rewrite <- H1005; lra | rewrite <- H1005; unfold Rabs; destruct (Rcase_abs _); compute; lra]. }
    lia. }
  assert (Hr_b : (- (1005 / 10) <= r <= 1005 / 10)%R).
  { unfold r; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24).
    assert (Hv : Generic_fmt.Valid_exp (FLT_exp (-149) 24)) by (apply FLT_exp_valid; red; lia).
    assert (Hrn : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)) by (simpl; apply valid_rnd_N).
    pose proof (Rabs_le_inv _ _ Hdiv_exact).
    split; [rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ (- (1005 / 10))%R (generic_format_opp _ _ _ F1005)); apply Generic_fmt.round_le; try assumption; lra
           | rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ (1005 / 10)%R F1005); apply Generic_fmt.round_le; try assumption; lra]. }
  assert (Hlt_r : Rlt_bool (Rabs r) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; unfold Rabs; destruct (Rcase_abs r); lra).
  rewrite Hlt_r in Hbd; destruct Hbd as (Hr_eq & Hfr & _); unfold Float32.mul in Hfr; rewrite Hfp in Hfr.
  split; [exact Hfr | assert (Hqeq : f32_R q = r) by exact Hr_eq; rewrite Hqeq; apply Rabs_le; exact Hr_b].
  Local Opaque Float32.mul Float32.div.
Qed.

(** Complete IEEE-754 bound for `f_update_sliding`'s sideward steering +
    norm-preserving rescale: guarantees `|svx2|, |svz2| <= 100.5`! *)
Lemma hsp_f32_sliding_steer_and_rescale :
  forall svx0 svz0 svx1 svz1 oldSpd newSpd : float32,
    f32_fin svx0 -> f32_fin svz0 -> f32_fin svx1 -> f32_fin svz1 ->
    f32_fin oldSpd -> f32_fin newSpd ->
    (f32_R svx0 * f32_R svx0 + f32_R svz0 * f32_R svz0 <= 10000)%R ->
    (0 <= f32_R oldSpd <= 100 + / 1000)%R ->
    (0 <= f32_R newSpd)%R ->
    f32_R oldSpd = Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
                     (R_sqrt.sqrt (f32_R (Float32.add (Float32.mul svx0 svx0) (Float32.mul svz0 svz0)))) ->
    f32_R newSpd = Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
                     (R_sqrt.sqrt (f32_R (Float32.add (Float32.mul svx1 svx1) (Float32.mul svz1 svz1)))) ->
    (Rabs (f32_R svx1) <= 106)%R -> (Rabs (f32_R svz1) <= 112)%R ->
    (Rabs (f32_R svx1 - f32_R svx0) <= 51 / 1000 * Rabs (f32_R svz0) + bpow radix2 (-120) + / 65536 * Rabs (f32_R svx0))%R ->
    (Rabs (f32_R svz1 - f32_R svz0) <= 51 / 1000 * Rabs (f32_R svx1) + bpow radix2 (-120) + / 65536 * Rabs (f32_R svz0))%R ->
    ((0 < f32_R oldSpd /\ 0 < f32_R newSpd)%R ->
      f32_fin (Float32.div (Float32.mul svx1 oldSpd) newSpd) /\
      (Rabs (f32_R (Float32.div (Float32.mul svx1 oldSpd) newSpd)) <= 1005 / 10)%R /\
      f32_fin (Float32.div (Float32.mul svz1 oldSpd) newSpd) /\
      (Rabs (f32_R (Float32.div (Float32.mul svz1 oldSpd) newSpd)) <= 1005 / 10)%R) /\
    ((f32_R oldSpd <= 0 \/ f32_R newSpd <= 0)%R ->
      (Rabs (f32_R svx1) <= 1005 / 10)%R /\ (Rabs (f32_R svz1) <= 1005 / 10)%R).
Proof.
  intros svx0 svz0 svx1 svz1 oldSpd newSpd Hfx0 Hfz0 Hfx1 Hfz1 Hfo Hfn Hn0 [Ho0 Hohi] Hn0_ge Ho_eq Hn_eq Hx1_b Hz1_b Hdx Hdz.
  assert (Hx0_100 : (Rabs (f32_R svx0) <= 100)%R) by (apply Rabs_le; nra).
  assert (Hz0_100 : (Rabs (f32_R svz0) <= 100)%R) by (apply Rabs_le; nra).
  assert (H21 : (bpow radix2 (-21) = / 2097152)%R) by (compute; lra).
  assert (Hadd_sym : forall u v, Float32.add u v = Float32.add v u -> True) by auto.
  assert (Hnorm_z : forall u v r, f32_fin u -> f32_fin v -> f32_fin r ->
    (Rabs (f32_R u) <= 120)%R -> (bpow radix2 (-60) <= Rabs (f32_R v) <= 120)%R ->
    f32_R r = Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
                (R_sqrt.sqrt (f32_R (Float32.add (Float32.mul u u) (Float32.mul v v)))) ->
    ((1 - bpow radix2 (-21)) * Rabs (f32_R v) <= f32_R r)%R).
  { intros u v r Hfu Hfv Hfr Hu Hv Hreq.
    eapply hsp_f32_norm_ge_comp_normal; [exact Hfv | exact Hfu | exact Hfr | exact Hv | exact Hu |].
    rewrite Hreq; do 2 f_equal.
    destruct (hsp_f32_sq_nonneg u Hfu Hu) as [Hfu2 Hu2]; destruct (hsp_f32_sq_nonneg v Hfv (proj2 Hv)) as [Hfv2 Hv2].
    Local Transparent Float32.add.
    pose proof (@Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE (Float32.mul u u) (Float32.mul v v) Hfu2 Hfv2) as Hp1.
    pose proof (@Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE (Float32.mul v v) (Float32.mul u u) Hfv2 Hfu2) as Hp2.
    assert (Hlt1 : Rlt_bool (Rabs (Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R (Float32.mul u u) + f32_R (Float32.mul v v)))) (bpow radix2 128) = true).
    { apply Rlt_bool_true; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24);
      change (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) with ZnearestE;
      assert (F15 : generic_format radix2 (FLT_exp (-149) 24) (bpow radix2 15)) by (apply generic_format_bpow; unfold FLT_exp; lia);
      assert (H15 : (bpow radix2 15 = 32768)%R) by (compute; lra);
      assert (Hv0 : Generic_fmt.Valid_exp (FLT_exp (-149) 24)) by (apply FLT_exp_valid; red; lia);
      assert (Hr0 : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)) by (simpl; apply valid_rnd_N);
      assert (Hlo : (0 <= Generic_fmt.round radix2 (FLT_exp (-149) 24) ZnearestE (f32_R (Float32.mul u u) + f32_R (Float32.mul v v)))%R)
        by (rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ 0%R (generic_format_0 _ _)); apply Generic_fmt.round_le; try assumption; lra);
      assert (Hhi : (Generic_fmt.round radix2 (FLT_exp (-149) 24) ZnearestE (f32_R (Float32.mul u u) + f32_R (Float32.mul v v)) <= 32768)%R)
        by (rewrite <- H15, <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ (bpow radix2 15) F15); apply Generic_fmt.round_le; try assumption; lra);
      pose proof hsp_bpow_128_gt_2p24; unfold Rabs; destruct (Rcase_abs _); lra. }
    rewrite Rplus_comm in Hp2; rewrite Hlt1 in Hp1, Hp2.
    destruct Hp1 as (E1 & _); destruct Hp2 as (E2 & _);
    transitivity (Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R (Float32.mul u u) + f32_R (Float32.mul v v))%R);
    [exact E1 | symmetry; exact E2].
    Local Opaque Float32.add. }
  split.
  - (* Case 1: `oldSpd > 0 /\ newSpd > 0` *)
    intros [Ho_pos Hn_pos].
    assert (Hadd_fin : f32_fin (Float32.add (Float32.mul svx1 svx1) (Float32.mul svz1 svz1)) /\
                       (0 <= f32_R (Float32.add (Float32.mul svx1 svx1) (Float32.mul svz1 svz1)))%R).
    { destruct (hsp_f32_sq_nonneg svx1 Hfx1 ltac:(lra)) as [Hfx2 Hx2]; destruct (hsp_f32_sq_nonneg svz1 Hfz1 ltac:(lra)) as [Hfz2 Hz2].
      Local Transparent Float32.add.
      pose proof (@Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE (Float32.mul svx1 svx1) (Float32.mul svz1 svz1) Hfx2 Hfz2) as Hbp.
      set (s := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R (Float32.mul svx1 svx1) + f32_R (Float32.mul svz1 svz1))%R) in Hbp.
      assert (Hs : (0 <= s <= 32768)%R).
      { unfold s; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24);
        assert (F15 : generic_format radix2 (FLT_exp (-149) 24) (bpow radix2 15)) by (apply generic_format_bpow; unfold FLT_exp; lia);
        assert (H15 : (bpow radix2 15 = 32768)%R) by (compute; lra);
        assert (Hv0 : Generic_fmt.Valid_exp (FLT_exp (-149) 24)) by (apply FLT_exp_valid; red; lia);
        assert (Hr0 : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)) by (simpl; apply valid_rnd_N);
        split; [rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ 0%R (generic_format_0 _ _)); apply Generic_fmt.round_le; try assumption; lra
               | rewrite <- H15, <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ (bpow radix2 15) F15); apply Generic_fmt.round_le; try assumption; lra]. }
      assert (Hlt : Rlt_bool (Rabs s) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; unfold Rabs; destruct (Rcase_abs s); lra).
      rewrite Hlt in Hbp; destruct Hbp as (Hb2r & Hfin & _); split; [exact Hfin | assert (Heq : f32_R (Float32.add (Float32.mul svx1 svx1) (Float32.mul svz1 svz1)) = s) by exact Hb2r; rewrite Heq; lra].
      Local Opaque Float32.add. }
    pose proof (hsp_f32_sqrtf_pos_ge_m75 _ newSpd (proj1 Hadd_fin) Hfn (proj2 Hadd_fin) Hn_pos Hn_eq) as Hn75.
    assert (Hquot_both : (Rabs (f32_R svx1) * f32_R oldSpd / f32_R newSpd <= 1004 / 10)%R /\
                         (Rabs (f32_R svz1) * f32_R oldSpd / f32_R newSpd <= 1004 / 10)%R).
    { assert (Hsmall_old : (Rabs (f32_R svx1) < bpow radix2 (-58) /\ Rabs (f32_R svz1) < bpow radix2 (-58))%R ->
                           (f32_R oldSpd <= bpow radix2 (-54))%R).
      { intros [Hx58 Hz58].
        pose proof (Rabs_triang (f32_R svz0 - f32_R svz1) (f32_R svz1)) as Htz;
          replace (f32_R svz0 - f32_R svz1 + f32_R svz1)%R with (f32_R svz0) in Htz by lra;
          rewrite Rabs_minus_sym in Htz.
        pose proof (Rabs_triang (f32_R svx0 - f32_R svx1) (f32_R svx1)) as Htx;
          replace (f32_R svx0 - f32_R svx1 + f32_R svx1)%R with (f32_R svx0) in Htx by lra;
          rewrite Rabs_minus_sym in Htx.
        assert (H120 : (bpow radix2 (-120) <= bpow radix2 (-58))%R) by (apply bpow_le; lia).
        pose proof (bpow_gt_0 radix2 (-58)).
        assert (Hz0_57 : (Rabs (f32_R svz0) <= 3 * bpow radix2 (-58))%R) by lra.
        assert (Hx0_57 : (Rabs (f32_R svx0) <= 3 * bpow radix2 (-58))%R) by lra.
        assert (Hsq0_b : (f32_R (Float32.add (Float32.mul svx0 svx0) (Float32.mul svz0 svz0)) <= bpow radix2 (-110))%R).
        { assert (Hs_u : forall u, f32_fin u -> (Rabs (f32_R u) <= 3 * bpow radix2 (-58))%R -> (f32_R (Float32.mul u u) <= bpow radix2 (-112))%R).
          { intros u Hfu Hu. Local Transparent Float32.mul.
            pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE u u) as Hbm.
            set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R u * f32_R u)%R) in Hbm.
            assert (Huu : (0 <= f32_R u * f32_R u <= bpow radix2 (-112))%R).
            { split; [nra | replace (f32_R u * f32_R u)%R with (Rabs (f32_R u) * Rabs (f32_R u))%R by (rewrite <- Rabs_mult, Rabs_pos_eq by nra; reflexivity);
              assert (H9 : (9 * (bpow radix2 (-58) * bpow radix2 (-58)) <= bpow radix2 (-112))%R)
                by (rewrite <- bpow_plus; replace (-58 + -58) with (-116) by lia; replace (bpow radix2 (-112)) with (16 * bpow radix2 (-116))%R by (replace 16%R with (bpow radix2 4) by (compute; lra); rewrite <- bpow_plus; f_equal; lia); pose proof (bpow_gt_0 radix2 (-116)); lra);
              pose proof (Rabs_pos (f32_R u)); nra]. }
            assert (F112 : generic_format radix2 (FLT_exp (-149) 24) (bpow radix2 (-112))) by (apply generic_format_bpow; unfold FLT_exp; lia).
            assert (Hr : (0 <= r <= bpow radix2 (-112))%R).
            { unfold r; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24);
              assert (Hv0 : Generic_fmt.Valid_exp (FLT_exp (-149) 24)) by (apply FLT_exp_valid; red; lia);
              assert (Hr0 : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)) by (simpl; apply valid_rnd_N);
              split; [rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ 0%R (generic_format_0 _ _)); apply Generic_fmt.round_le; try assumption; lra
                     | rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ (bpow radix2 (-112)) F112); apply Generic_fmt.round_le; try assumption; lra]. }
            assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; assert (Hb1 : (bpow radix2 (-112) <= 1)%R) by (replace 1%R with (bpow radix2 0) by reflexivity; apply bpow_le; lia); unfold Rabs; destruct (Rcase_abs r); lra).
            rewrite Hlt, Hfu in Hbm; cbn in Hbm; destruct Hbm as (Hb2r & _); assert (Heq : f32_R (Float32.mul u u) = r) by exact Hb2r; rewrite Heq; lra.
            Local Opaque Float32.mul. }
          pose proof (Hs_u svx0 Hfx0 Hx0_57) as Hux; pose proof (Hs_u svz0 Hfz0 Hz0_57) as Huz.
          destruct (hsp_f32_sq_nonneg svx0 Hfx0 ltac:(lra)) as [Hfx2 _]; destruct (hsp_f32_sq_nonneg svz0 Hfz0 ltac:(lra)) as [Hfz2 _].
          Local Transparent Float32.add.
          pose proof (@Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE (Float32.mul svx0 svx0) (Float32.mul svz0 svz0) Hfx2 Hfz2) as Hbp.
          set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R (Float32.mul svx0 svx0) + f32_R (Float32.mul svz0 svz0))%R) in Hbp.
          assert (F110 : generic_format radix2 (FLT_exp (-149) 24) (bpow radix2 (-110))) by (apply generic_format_bpow; unfold FLT_exp; lia).
          assert (Hr : (0 <= r <= bpow radix2 (-110))%R).
          { unfold r; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24);
            assert (Hv0 : Generic_fmt.Valid_exp (FLT_exp (-149) 24)) by (apply FLT_exp_valid; red; lia);
            assert (Hr0 : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)) by (simpl; apply valid_rnd_N);
            assert (Hsum : (f32_R (Float32.mul svx0 svx0) + f32_R (Float32.mul svz0 svz0) <= bpow radix2 (-110))%R)
              by (replace (bpow radix2 (-110)) with (4 * bpow radix2 (-112))%R by (replace 4%R with (bpow radix2 2) by (compute; lra); rewrite <- bpow_plus; f_equal; lia); pose proof (bpow_gt_0 radix2 (-112)); lra);
            destruct (hsp_f32_sq_nonneg svx0 Hfx0 ltac:(lra)) as [_ ?]; destruct (hsp_f32_sq_nonneg svz0 Hfz0 ltac:(lra)) as [_ ?];
            split; [rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ 0%R (generic_format_0 _ _)); apply Generic_fmt.round_le; try assumption; lra
                   | rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ (bpow radix2 (-110)) F110); apply Generic_fmt.round_le; try assumption; lra]. }
          assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; assert (Hb1 : (bpow radix2 (-110) <= 1)%R) by (replace 1%R with (bpow radix2 0) by reflexivity; apply bpow_le; lia); unfold Rabs; destruct (Rcase_abs r); lra).
          rewrite Hlt in Hbp; destruct Hbp as (Hb2r & _); assert (Heq : f32_R (Float32.add (Float32.mul svx0 svx0) (Float32.mul svz0 svz0)) = r) by exact Hb2r; rewrite Heq; lra.
          Local Opaque Float32.add. }
        rewrite Ho_eq; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24);
        change (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) with ZnearestE.
        assert (F54 : generic_format radix2 (FLT_exp (-149) 24) (bpow radix2 (-54))) by (apply generic_format_bpow; unfold FLT_exp; lia).
        rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) ZnearestE (bpow radix2 (-54)) F54).
        apply Generic_fmt.round_le; [apply FLT_exp_valid; red; lia | simpl; apply valid_rnd_N |].
        replace (bpow radix2 (-54)) with (R_sqrt.sqrt (bpow radix2 (-108)))
          by (replace (bpow radix2 (-108)) with (bpow radix2 (-54) * bpow radix2 (-54))%R by (rewrite <- bpow_plus; f_equal; lia); rewrite R_sqrt.sqrt_square; [reflexivity | apply bpow_ge_0]).
        apply R_sqrt.sqrt_le_1; [| apply bpow_ge_0 | eapply Rle_trans; [exact Hsq0_b | apply bpow_le; lia]].
        destruct (hsp_f32_sq_nonneg svx0 Hfx0 ltac:(lra)) as [Hfx2 Hx2]; destruct (hsp_f32_sq_nonneg svz0 Hfz0 ltac:(lra)) as [Hfz2 Hz2].
        Local Transparent Float32.add.
        pose proof (@Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE (Float32.mul svx0 svx0) (Float32.mul svz0 svz0) Hfx2 Hfz2) as Hbp.
        set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R (Float32.mul svx0 svx0) + f32_R (Float32.mul svz0 svz0))%R) in Hbp.
        assert (Hr0 : (0 <= r)%R) by (unfold r; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); change (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) with ZnearestE; rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) ZnearestE 0%R (generic_format_0 _ _)); apply Generic_fmt.round_le; [apply FLT_exp_valid; red; lia | simpl; apply valid_rnd_N | lra]).
        assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true).
        { apply Rlt_bool_true; assert (Hrh : (r <= 32768)%R).
          { unfold r; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24);
            change (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) with ZnearestE;
            assert (F15 : generic_format radix2 (FLT_exp (-149) 24) (bpow radix2 15)) by (apply generic_format_bpow; unfold FLT_exp; lia);
            assert (H15 : (bpow radix2 15 = 32768)%R) by (compute; lra);
            rewrite <- H15, <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) ZnearestE (bpow radix2 15) F15); apply Generic_fmt.round_le; [apply FLT_exp_valid; red; lia | simpl; apply valid_rnd_N | lra]. }
          pose proof hsp_bpow_128_gt_2p24; unfold Rabs; destruct (Rcase_abs r); lra. }
        rewrite Hlt in Hbp; destruct Hbp as (Hb2r & _); assert (Heq : f32_R (Float32.add (Float32.mul svx0 svx0) (Float32.mul svz0 svz0)) = r) by exact Hb2r; rewrite Heq; exact Hr0.
        Local Opaque Float32.add. }
      assert (Hone_comp : forall a, (Rabs (f32_R a) <= Rabs (f32_R svx1) \/ Rabs (f32_R a) <= Rabs (f32_R svz1))%R ->
        (Rabs (f32_R a) * f32_R oldSpd / f32_R newSpd <= 1004 / 10)%R).
      { intros a Ha_le.
        destruct (Rle_lt_dec (bpow radix2 (-58)) (Rabs (f32_R svx1))) as [Hx_big | Hx_sm];
        [| destruct (Rle_lt_dec (bpow radix2 (-58)) (Rabs (f32_R svz1))) as [Hz_big | Hz_sm]].
        - (* `|svx1| >= bpow(-58)` *)
          destruct Ha_le as [Hax | Haz].
          + pose proof (hsp_f32_norm_ge_comp_normal svx1 svz1 newSpd Hfx1 Hfz1 Hfn ltac:(split; [eapply Rle_trans with (r2 := bpow radix2 (-58)); [apply bpow_le; lia | exact Hx_big] | lra]) ltac:(lra) Hn_eq) as Hng.
            apply Rmult_le_reg_r with (r := f32_R newSpd); [lra |]; unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; pose proof (Rabs_pos (f32_R a)); nra.
          + destruct (Rle_lt_dec (bpow radix2 (-60)) (Rabs (f32_R svz1))) as [Hz60 | Hz60].
            * pose proof (Hnorm_z svx1 svz1 newSpd Hfx1 Hfz1 Hfn ltac:(lra) ltac:(split; [exact Hz60 | lra]) Hn_eq) as Hng.
              apply Rmult_le_reg_r with (r := f32_R newSpd); [lra |]; unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; pose proof (Rabs_pos (f32_R a)); nra.
            * pose proof (hsp_f32_norm_ge_comp_normal svx1 svz1 newSpd Hfx1 Hfz1 Hfn ltac:(split; [eapply Rle_trans with (r2 := bpow radix2 (-58)); [apply bpow_le; lia | exact Hx_big] | lra]) ltac:(lra) Hn_eq) as Hng.
              assert (Hbp4 : (bpow radix2 (-60) <= bpow radix2 (-58))%R) by (apply bpow_le; lia).
              apply Rmult_le_reg_r with (r := f32_R newSpd); [lra |]; unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; pose proof (Rabs_pos (f32_R a)); nra.
        - (* `|svx1| < bpow(-58)`, `|svz1| >= bpow(-58)` *)
          pose proof (Hnorm_z svx1 svz1 newSpd Hfx1 Hfz1 Hfn ltac:(lra) ltac:(split; [eapply Rle_trans with (r2 := bpow radix2 (-58)); [apply bpow_le; lia | exact Hz_big] | lra]) Hn_eq) as Hng.
          apply Rmult_le_reg_r with (r := f32_R newSpd); [lra |]; unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; pose proof (Rabs_pos (f32_R a)); destruct Ha_le; nra.
        - (* Both `< bpow(-58)` -> `oldSpd <= bpow(-54)` and `newSpd >= bpow(-75)` -> product/quotient `<= bpow(-37) << 1`! *)
          pose proof (Hsmall_old (conj Hx_sm Hz_sm)) as Ho54.
          assert (Ha58 : (Rabs (f32_R a) <= bpow radix2 (-58))%R) by (destruct Ha_le; lra).
          apply Rmult_le_reg_r with (r := f32_R newSpd); [lra |]; unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
          assert (Hprod : (Rabs (f32_R a) * f32_R oldSpd <= bpow radix2 (-112))%R)
            by (replace (bpow radix2 (-112)) with (bpow radix2 (-58) * bpow radix2 (-54))%R by (rewrite <- bpow_plus; f_equal; lia); pose proof (Rabs_pos (f32_R a)); pose proof (bpow_gt_0 radix2 (-58)); nra).
          assert (H112 : (bpow radix2 (-112) <= bpow radix2 (-75))%R) by (apply bpow_le; lia).
          pose proof (bpow_gt_0 radix2 (-75)); nra. }
      split; [apply Hone_comp; left; lra | apply Hone_comp; right; lra]. }
    destruct Hquot_both as [Hqx Hqz].
    destruct (hsp_f32_div_rescale_bound svx1 oldSpd newSpd Hfx1 Hfo Hfn (conj Ho_pos Hohi) Hn75 ltac:(lra) Hqx) as [Hfqx Hbqx].
    destruct (hsp_f32_div_rescale_bound svz1 oldSpd newSpd Hfz1 Hfo Hfn (conj Ho_pos Hohi) Hn75 ltac:(lra) Hqz) as [Hfqz Hbqz].
    repeat match goal with |- _ /\ _ => split end; assumption.
  - (* Case 2: `oldSpd <= 0 \/ newSpd <= 0` -> either `sv0` or `sv1` is tiny (`< 1`)! *)
    intros [Ho_le | Hn_le].
    + (* `oldSpd <= 0` -> `|svx0| < bpow(-60)` and `|svz0| < bpow(-60)` -> `|svx1|, |svz1| < 1` *)
      assert (Hx0_sm : (Rabs (f32_R svx0) < bpow radix2 (-60))%R).
      { destruct (Rlt_le_dec (Rabs (f32_R svx0)) (bpow radix2 (-60))); [exact r |].
        pose proof (hsp_f32_norm_ge_comp_normal svx0 svz0 oldSpd Hfx0 Hfz0 Hfo ltac:(split; [exact r | lra]) ltac:(lra) Ho_eq);
        pose proof (bpow_gt_0 radix2 (-60)); nra. }
      assert (Hz0_sm : (Rabs (f32_R svz0) < bpow radix2 (-60))%R).
      { destruct (Rlt_le_dec (Rabs (f32_R svz0)) (bpow radix2 (-60))); [exact r |].
        pose proof (Hnorm_z svx0 svz0 oldSpd Hfx0 Hfz0 Hfo ltac:(lra) ltac:(split; [exact r | lra]) Ho_eq);
        pose proof (bpow_gt_0 radix2 (-60)); nra. }
      assert (H60 : (bpow radix2 (-60) <= 1)%R) by (replace 1%R with (bpow radix2 0) by reflexivity; apply bpow_le; lia).
      assert (H120 : (bpow radix2 (-120) <= 1)%R) by (replace 1%R with (bpow radix2 0) by reflexivity; apply bpow_le; lia).
      pose proof (Rabs_triang (f32_R svx1 - f32_R svx0) (f32_R svx0)) as Htx; replace (f32_R svx1 - f32_R svx0 + f32_R svx0)%R with (f32_R svx1) in Htx by lra.
      pose proof (Rabs_triang (f32_R svz1 - f32_R svz0) (f32_R svz0)) as Htz; replace (f32_R svz1 - f32_R svz0 + f32_R svz0)%R with (f32_R svz1) in Htz by lra.
      lra.
    + (* `newSpd <= 0` -> `|svx1| < bpow(-60)` and `|svz1| < bpow(-60)` *)
      assert (H60 : (bpow radix2 (-60) <= 1)%R) by (replace 1%R with (bpow radix2 0) by reflexivity; apply bpow_le; lia).
      split.
      * destruct (Rlt_le_dec (Rabs (f32_R svx1)) (bpow radix2 (-60))); [lra |].
        pose proof (hsp_f32_norm_ge_comp_normal svx1 svz1 newSpd Hfx1 Hfz1 Hfn ltac:(split; [exact r | lra]) ltac:(lra) Hn_eq);
        pose proof (bpow_gt_0 radix2 (-60)); nra.
      * destruct (Rlt_le_dec (Rabs (f32_R svz1)) (bpow radix2 (-60))); [lra |].
        pose proof (Hnorm_z svx1 svz1 newSpd Hfx1 Hfz1 Hfn ltac:(lra) ltac:(split; [exact r | lra]) Hn_eq);
        pose proof (bpow_gt_0 radix2 (-60)); nra.
Qed.

(* ======================================================================= *)
(* 3. Full `ClightBigstep.eval_funcall` on `mario_set_forward_vel(m, 0.0f)`*)
(* ======================================================================= *)

Theorem op_mario_set_forward_vel_zero :
  forall lp m bm om bsin t m' vres,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    bsin <> bm ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned ->
    gSineTable_intact m bsin ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_mario_set_forward_vel)
      [Vptr bm om; Vsingle (Float32.of_bits (Int.repr 0))] t m' vres ->
    exists vx' vz' : float32,
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz') /\
      f32_fin vx' /\ f32_R vx' = 0%R /\
      f32_fin vz' /\ f32_R vz' = 0%R.
Proof.
  intros lp m bm om bsin t m' vres Hcore Hsym Hne_sin Hom Hsin Hfc.
  destruct (jrb_linked_core_has_ms_hspeed_cenv lp Hcore)
    as (cm & cs & cv & Hcm & _ & _ & _ & _ & _ & _ & Hfo_vel & Hfo_fv & Hfo_svx & Hfo_svz & _).
  clear Hcore; destruct (eval_funcall_no_vars_ret _ _ mario.f_mario_set_forward_vel _ _ _ _ eq_refl Hfc)
    as (le0 & le' & out & Hbp & Hex & _); cbn in Hbp; inv Hbp;
    cbn [fn_body mario.f_mario_set_forward_vel] in Hex;
    match type of Hex with exec_stmt _ _ _ ?LE _ _ _ _ _ _ => set (le0 := LE) in Hex end.
  assert (Hle0_m : le0 ! mario._m = Some (Vptr bm om)) by reflexivity.
  assert (Hle0_fv : le0 ! mario._forwardVel = Some (Vsingle (Float32.of_bits (Int.repr 0)))) by reflexivity.
  destruct hsp_f32_consts as ([Hf0 Hv0] & _).
  assert (Hmul0 : forall s, f32_fin s -> (-1 <= f32_R s <= 1)%R ->
    f32_fin (Float32.mul s (Float32.of_bits (Int.repr 0))) /\ f32_R (Float32.mul s (Float32.of_bits (Int.repr 0))) = 0%R).
  { intros s Hfs Hbs; destruct (hsp_f32_mul_exact_bound s (Float32.of_bits (Int.repr 0)) 0%R Hfs Hf0 (generic_format_0 _ _) ltac:(lra) ltac:(rewrite Hv0, Rmult_0_r, Rabs_R0; lra)) as [Hfm Hbm].
    pose proof (Rabs_le_inv _ _ Hbm); split; [exact Hfm | lra]. }
  (* 1. `m->forwardVel = 0.0f` *)
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & _ & Ha1 & Hex1) | [Hn Ha1]];
    [| destruct (exec_assign_inv Ha1) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_assign_inv Ha1) as (b1 & o1 & bf1 & v1a & v1b & Hl1 & Hr1 & Hc1 & Has1 & _ & -> & _).
  destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hle0_m Hl1) as (-> & -> & ->).
  inv Hr1; [rewrite Hle0_fv in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
  cbn [typeof] in Hc1; rewrite hsp_sem_cast_f32 in Hc1; injection Hc1 as <-.
  pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Has1) as Hst1; rewrite hsp_ptrofs_add_small in Hst1 by lia.
  assert (Hfv1 : Mem.load Mfloat32 m1 bm (Ptrofs.unsigned om + 84) = Some (Vsingle (Float32.of_bits (Int.repr 0)))) by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst1); reflexivity).
  assert (Hsin1 : gSineTable_intact m1 bsin) by (eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst1 | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin]).
  (* 2-3. `slideVelX = sin * fv`, `slideVelZ = cos * fv` *)
  assert (Hsv_z : forall sv_fid sv_ofs e_tr tid0 tid1 tid2 leA mA tA leB mB outA,
    (sv_fid = mario._slideVelX /\ sv_ofs = 88) \/ (sv_fid = mario._slideVelZ /\ sv_ofs = 92) ->
    Mem.load Mfloat32 mA bm (Ptrofs.unsigned om + 84) = Some (Vsingle (Float32.of_bits (Int.repr 0))) ->
    gSineTable_intact mA bsin -> leA ! mario._m = Some (Vptr bm om) ->
    tid1 <> tid2 -> mario._m <> tid0 -> mario._m <> tid1 -> mario._m <> tid2 ->
    exec_stmt function_entry2 (globalenv lp) empty_env leA mA
      (Ssequence (Sset tid0 (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr))) (Tstruct mario._MarioState noattr)) mario._faceAngle (tarray tshort 3)) (Econst_int (Int.repr 1) tint) (tptr tshort)) tshort))
        (Ssequence (Sset tid1 e_tr)
          (Ssequence (Sset tid2 (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr))) (Tstruct mario._MarioState noattr)) mario._forwardVel tfloat))
            (Sassign (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr))) (Tstruct mario._MarioState noattr)) sv_fid tfloat)
              (Ebinop Omul (Etempvar tid1 tfloat) (Etempvar tid2 tfloat) tfloat))))) tA leB mB outA ->
    (forall leX v, eval_expr (globalenv lp) empty_env leX mA e_tr v -> exists s, v = Vsingle s /\ f32_fin s /\ (-1 <= f32_R s <= 1)%R) ->
    leB ! mario._m = Some (Vptr bm om) /\ gSineTable_intact mB bsin /\
    exists sv : float32, Mem.store Mfloat32 mA bm (Ptrofs.unsigned om + sv_ofs) (Vsingle sv) = Some mB /\ f32_fin sv /\ f32_R sv = 0%R).
  { clear Hex Hex1 Hfc; intros sv_fid sv_ofs e_tr tid0 tid1 tid2 leA mA tA leB mB outA Hcase HfvA HsinA HmA N12 Nm0 Nm1 Nm2 Hst Htr.
    assert (Hfo_sv : field_offset (globalenv lp) sv_fid (co_members cm) = OK (sv_ofs, Full)) by (destruct Hcase as [[-> ->] | [-> ->]]; assumption).
    destruct (exec_seq_inv Hst) as [(? & ? & ? & ? & _ & S0 & R1) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S0) as (v0 & _ & _ & -> & -> & _).
    destruct (exec_seq_inv R1) as [(? & ? & ? & ? & _ & S1 & R2) | [Hn S1]]; [| destruct (exec_set_inv S1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S1) as (v1 & Hv1 & _ & -> & -> & _); destruct (Htr _ _ Hv1) as (s & -> & Hfs & Hbs).
    destruct (exec_seq_inv R2) as [(? & ? & ? & ? & _ & S2 & Ha) | [Hn S2]]; [| destruct (exec_set_inv S2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S2) as (v2 & Hv2 & _ & -> & -> & _).
    assert (Hm_1 : (PTree.set tid1 (Vsingle s) (PTree.set tid0 v0 leA)) ! mario._m = Some (Vptr bm om)) by (rewrite !PTree.gso by assumption; exact HmA).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_1 Hv2) as Hld2; rewrite HfvA in Hld2; injection Hld2 as <-.
    destruct (exec_assign_inv Ha) as (ba & oa & bfa & va1 & va2 & Hla & Hra & Hca & Hasa & _ & -> & _).
    assert (Hm_2 : (PTree.set tid2 (Vsingle (Float32.of_bits (Int.repr 0))) (PTree.set tid1 (Vsingle s) (PTree.set tid0 v0 leA))) ! mario._m = Some (Vptr bm om)) by (rewrite PTree.gso by assumption; exact Hm_1).
    destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_sv Hm_2 Hla) as (-> & -> & ->).
    inv Hra; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar tid1 _) _ |- _ => inv H1; [rewrite PTree.gso, PTree.gss in * by assumption; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar tid2 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end.
    cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; injection Hca as <-.
    pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst_sv; rewrite hsp_ptrofs_add_small in Hst_sv by (destruct Hcase as [[? ?] | [? ?]]; lia).
    destruct (Hmul0 s Hfs Hbs) as [Hfm Hvm].
    repeat match goal with |- _ /\ _ => split end;
      [ exact Hm_2
      | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst_sv | intros ? ? ->; exact (Hne_sin eq_refl)] | exact HsinA]
      | exists (Float32.mul s (Float32.of_bits (Int.repr 0))); auto ]. }
  destruct (exec_seq_inv Hex1) as [(? & le2 & m2 & ? & _ & Hsvx & Hex2) | [Hn Hsvx]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsvx]; reflexivity].
  destruct (Hsv_z mario._slideVelX 88 _ mario._t'6 mario._t'7 mario._t'8 _ _ _ _ _ _ (or_introl (conj eq_refl eq_refl)) Hfv1 Hsin1 Hle0_m
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Hsvx
      (fun leX v He => ltac:(eapply hsp_eval_sins_unit; [exact Hsym | exact Hsin1 | | exact He]; left; reflexivity)))
    as (Hm_le2 & Hsin2 & vx' & Hst_svx & Hfvx & Hvvx).
  assert (Hfv2 : Mem.load Mfloat32 m2 bm (Ptrofs.unsigned om + 84) = Some (Vsingle (Float32.of_bits (Int.repr 0)))) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_svx); [exact Hfv1 | right; cbn [size_chunk]; lia]).
  assert (Hsvx2 : Mem.load Mfloat32 m2 bm (Ptrofs.unsigned om + 88) = Some (Vsingle vx')) by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_svx); reflexivity).
  destruct (exec_seq_inv Hex2) as [(? & le3 & m3 & ? & _ & Hsvz & Hex3) | [Hn Hsvz]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsvz]; reflexivity].
  destruct (Hsv_z mario._slideVelZ 92 _ mario._t'3 mario._t'4 mario._t'5 _ _ _ _ _ _ (or_intror (conj eq_refl eq_refl)) Hfv2 Hsin2 Hm_le2
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Hsvz
      (fun leX v He => ltac:(eapply hsp_eval_coss_unit; [exact Hsym | exact Hsin2 | | exact He]; left; reflexivity)))
    as (Hm_le3 & _ & vz' & Hst_svz & Hfvz & Hvvz).
  assert (Hsvx3 : Mem.load Mfloat32 m3 bm (Ptrofs.unsigned om + 88) = Some (Vsingle vx')) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_svz); [exact Hsvx2 | right; cbn [size_chunk]; lia]).
  assert (Hsvz3 : Mem.load Mfloat32 m3 bm (Ptrofs.unsigned om + 92) = Some (Vsingle vz')) by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_svz); reflexivity).
  (* 4-5. `vel[0] = slideVelX`, `vel[2] = slideVelZ` *)
  destruct (exec_seq_inv Hex3) as [(? & le4 & m4 & ? & _ & Hvx & Hvz) | [Hn Hvx]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hvx]; reflexivity].
  destruct (exec_seq_inv Hvx) as [(? & ? & ? & ? & _ & Sx & Hax) | [Hn Sx]]; [| destruct (exec_set_inv Sx) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Sx) as (v2 & Hv2 & _ & -> & -> & _).
  pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svx ltac:(lia) Hom Hm_le3 Hv2) as Hld_x; rewrite Hsvx3 in Hld_x; injection Hld_x as <-.
  destruct (exec_assign_inv Hax) as (bx & ox & bfx & vx1 & vx2 & Hlx & Hrx & Hcx & Hasx & _ & -> & _).
  assert (Hm_le4 : (PTree.set mario._t'2 (Vsingle vx') le3) ! mario._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le3).
  destruct (hsp_eval_vel_lvalue _ _ _ _ _ _ _ 0 _ _ _ Hcm Hfo_vel ltac:(lia) Hm_le4 Hlx) as (-> & -> & ->).
  inv Hrx; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
    lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario._t'2 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
    lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc; rewrite hsp_sem_cast_f32 in Hc; injection Hc as <- end.
  cbn [typeof] in Hcx; rewrite hsp_sem_cast_f32 in Hcx; injection Hcx as <-.
  pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasx) as Hst_vx; rewrite hsp_vel_ofs in Hst_vx by lia; replace (72 + 4 * 0) with 72 in Hst_vx by lia.
  destruct (exec_seq_inv Hvz) as [(? & ? & ? & ? & _ & Sz & Haz) | [Hn Sz]]; [| destruct (exec_set_inv Sz) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Sz) as (v1 & Hv1 & _ & -> & -> & _).
  pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svz ltac:(lia) Hom Hm_le4 Hv1) as Hld_z;
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_vx), Hsvz3 in Hld_z by (right; cbn [size_chunk]; lia); injection Hld_z as <-.
  destruct (exec_assign_inv Haz) as (bz & oz & bfz & vz1 & vz2 & Hlz & Hrz & Hcz & Hasz & _ & -> & _).
  assert (Hm_le5 : (PTree.set mario._t'1 (Vsingle vz') (PTree.set mario._t'2 (Vsingle vx') le3)) ! mario._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le4).
  destruct (hsp_eval_vel_lvalue _ _ _ _ _ _ _ 2 _ _ _ Hcm Hfo_vel ltac:(lia) Hm_le5 Hlz) as (-> & -> & ->).
  inv Hrz; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
    lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario._t'1 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
    lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc; rewrite hsp_sem_cast_f32 in Hc; injection Hc as <- end.
  cbn [typeof] in Hcz; rewrite hsp_sem_cast_f32 in Hcz; injection Hcz as <-.
  pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasz) as Hst_vz; rewrite hsp_vel_ofs in Hst_vz by lia; replace (72 + 4 * 2) with 80 in Hst_vz by lia.
  exists vx', vz'; repeat match goal with |- _ /\ _ => split end;
    try assumption;
    [ rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_vz), (Mem.load_store_same _ _ _ _ _ _ Hst_vx); [reflexivity | right; cbn [size_chunk]; lia]
    | rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_vz); reflexivity ].
Qed.

(* ======================================================================= *)
(* 4. Auxiliary Bounds for `f_update_sliding`                              *)
(* ======================================================================= *)

Lemma op_sqrtf_eval_exact :
  forall ge b_save bm b_pool sg x m t vres m',
    spec_extcall_abi_ok ge b_save bm b_pool ->
    external_call (EF_external "sqrtf" sg) ge [Vsingle x] m t vres m' ->
    f32_fin x -> (0 <= f32_R x)%R ->
    m' = m /\ t = E0 /\
    exists r : float32,
      vres = Vsingle r /\ f32_fin r /\ (0 <= f32_R r)%R /\
      f32_R r = Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (R_sqrt.sqrt (f32_R x)).
Proof.
  intros ge b_save bm b_pool sg x m t vres m' (_ & _ & Hsq & _) Hec Hfx Hx0.
  destruct (Hsq sg [Vsingle x] m t vres m' Hec) as (-> & -> & _ & Hres).
  destruct (Hres x eq_refl Hfx Hx0) as (r & -> & Hfr & Hr0 & Hreq).
  split; [reflexivity | split; [reflexivity | exists r; auto]].
Qed.

Lemma hsp_f32_slide_fwd_scale :
  forall fwd fv : float32,
    f32_fin fwd -> f32_fin fv ->
    (-1 <= f32_R fwd < 0)%R -> (0 <= f32_R fv <= 120)%R ->
    let f05 := Float32.of_bits (Int.repr 1056964608) in
    let f100 := Float32.of_bits (Int.repr 1120403456) in
    let r := Float32.mul fwd (Float32.add f05 (Float32.div (Float32.mul f05 fv) f100)) in
    f32_fin r /\ (-12 / 10 <= f32_R r <= 0)%R.
Proof.
  intros fwd fv Hffwd Hffv Hfwd Hfv f05 f100 r.
  destruct hsp_f32_consts as (_ & [Hf05 Hv05] & _).
  destruct hsp_slide_f32_consts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & [Hf100 Hv100]).
  fold f05 in Hf05, Hv05; fold f100 in Hf100, Hv100.
  destruct (f32_mul_err_128_NE f05 fv Hf05 Hffv ltac:(rewrite Hv05, Rabs_pos_eq by nra; nra)) as [Hfm1 Hm1].
  pose proof (Rabs_le_inv _ _ Hm1); rewrite Hv05 in *.
  assert (Hp1 : (0 <= f32_R (Float32.mul f05 fv) <= 61)%R).
  { split; [| lra].
    Local Transparent Float32.mul.
    pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE f05 fv) as Hbm.
    set (q := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R f05 * f32_R fv)%R) in Hbm.
    assert (Hq : (0 <= q <= 64)%R).
    { unfold q; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24);
      assert (Hv : Generic_fmt.Valid_exp (FLT_exp (-149) 24)) by (apply FLT_exp_valid; red; lia);
      assert (Hrn : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)) by (simpl; apply valid_rnd_N);
      assert (F64 : generic_format radix2 (FLT_exp (-149) 24) (bpow radix2 6)) by (apply generic_format_bpow; unfold FLT_exp; lia);
      assert (H64 : (bpow radix2 6 = 64)%R) by (compute; lra);
      split; [rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ 0%R (generic_format_0 _ _)); apply Generic_fmt.round_le; try assumption; nra
             | rewrite <- H64, <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ (bpow radix2 6) F64); apply Generic_fmt.round_le; try assumption; nra]. }
    assert (Hlt : Rlt_bool (Rabs q) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; unfold Rabs; destruct (Rcase_abs q); lra).
    rewrite Hlt, Hf05, Hffv in Hbm; cbn in Hbm; destruct Hbm as (Heq & _); assert (He : f32_R (Float32.mul f05 fv) = q) by exact Heq; rewrite He; lra.
    Local Opaque Float32.mul. }
  assert (Hd : f32_fin (Float32.div (Float32.mul f05 fv) f100) /\ (0 <= f32_R (Float32.div (Float32.mul f05 fv) f100) <= 62 / 100)%R).
  { Local Transparent Float32.div.
    pose proof (@Binary.Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE (Float32.mul f05 fv) f100 ltac:(lra)) as Hbd.
    set (q := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R (Float32.mul f05 fv) / f32_R f100)%R) in Hbd.
    assert (Hq_ex : (0 <= f32_R (Float32.mul f05 fv) / f32_R f100 <= 61 / 100)%R) by (rewrite Hv100; lra).
    assert (Hq_err : (Rabs (q - f32_R (Float32.mul f05 fv) / f32_R f100) <= bpow radix2 (-24) * Rabs (f32_R (Float32.mul f05 fv) / f32_R f100) + bpow radix2 (-149))%R)
      by (unfold q; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); change (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) with ZnearestE; apply hsp_f32_round_NE_err_any).
    assert (Hq0 : (0 <= q)%R)
      by (unfold q; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) 0%R (generic_format_0 _ _)); apply Generic_fmt.round_le; [apply FLT_exp_valid; red; lia | simpl; apply valid_rnd_N | lra]).
    assert (H24 : (bpow radix2 (-24) = / 16777216)%R) by (compute; lra).
    assert (H149 : (bpow radix2 (-149) <= / 1000)%R) by (eapply Rle_trans with (r2 := bpow radix2 (-10)); [apply bpow_le; lia | assert (H10 : (bpow radix2 (-10) = / 1024)%R) by (compute; lra); lra]).
    pose proof (Rabs_le_inv _ _ Hq_err); rewrite (Rabs_pos_eq (f32_R (Float32.mul f05 fv) / f32_R f100)) in * by lra.
    assert (Hlt : Rlt_bool (Rabs q) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; unfold Rabs; destruct (Rcase_abs q); nra).
    rewrite Hlt in Hbd; destruct Hbd as (Heq & Hfd & _); rewrite Hfm1 in Hfd; split; [exact Hfd | assert (He : f32_R (Float32.div (Float32.mul f05 fv) f100) = q) by exact Heq; rewrite He; nra].
    Local Opaque Float32.div. }
  destruct Hd as [Hfd Hbd].
  destruct (f32_add_err_128_NE f05 (Float32.div (Float32.mul f05 fv) f100) Hf05 Hfd ltac:(rewrite Rabs_pos_eq by lra; lra)) as [Hfa Ha].
  pose proof (Rabs_le_inv _ _ Ha).
  set (fac := Float32.add f05 (Float32.div (Float32.mul f05 fv) f100)) in *.
  assert (Hfac_b : (4 / 10 <= f32_R fac <= 113 / 100)%R) by lra.
  destruct (f32_mul_err_128_NE fwd fac Hffwd Hfa ltac:(rewrite Rabs_mult, Rabs_left, (Rabs_pos_eq (f32_R fac)) by lra; nra)) as [Hfr Hr].
  pose proof (Rabs_le_inv _ _ Hr).
  assert (Hr_le0 : (f32_R r <= 0)%R).
  { Local Transparent Float32.mul.
    pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE fwd fac) as Hbm.
    set (q := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R fwd * f32_R fac)%R) in Hbm.
    assert (Hq0 : (q <= 0)%R)
      by (unfold q; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) 0%R (generic_format_0 _ _)); apply Generic_fmt.round_le; [apply FLT_exp_valid; red; lia | simpl; apply valid_rnd_N | nra]).
    assert (Hlt : Rlt_bool (Rabs q) (bpow radix2 128) = true).
    { apply Rlt_bool_true; unfold q; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24);
      assert (F2 : generic_format radix2 (FLT_exp (-149) 24) (- bpow radix2 1)%R) by (apply generic_format_opp, generic_format_bpow; unfold FLT_exp; lia);
      assert (H2b : (bpow radix2 1 = 2)%R) by (compute; lra);
      assert (Hq_lo : (- bpow radix2 1 <= Generic_fmt.round radix2 (FLT_exp (-149) 24) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R fwd * f32_R fac))%R)
        by (rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (- bpow radix2 1)%R F2); apply Generic_fmt.round_le; [apply FLT_exp_valid; red; lia | simpl; apply valid_rnd_N | nra]);
      pose proof hsp_bpow_128_gt_2p24; unfold Rabs; destruct (Rcase_abs _); unfold q in Hq0; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24) in Hq0; lra. }
    rewrite Hlt, Hffwd, Hfa in Hbm; cbn in Hbm; destruct Hbm as (Heq & _); assert (He : f32_R r = q) by exact Heq; rewrite He; exact Hq0.
    Local Opaque Float32.mul. }
  unfold r in Hr_le0; split; [exact Hfr | unfold r; nra].
Qed.

Lemma hsp_f32_slide_loss_bound :
  forall im fwd c_loss : float32,
    f32_fin im -> (0 <= f32_R im <= 32)%R ->
    f32_fin fwd -> (-12 / 10 <= f32_R fwd <= 1)%R ->
    f32_fin c_loss -> (9199 / 10000 <= f32_R c_loss <= 9801 / 10000)%R ->
    let f32 := Float32.of_bits (Int.repr 1107296256) in
    let f002 := Float32.of_bits (Int.repr 1017370378) in
    let r := Float32.add (Float32.mul (Float32.mul (Float32.div im f32) fwd) f002) c_loss in
    f32_fin r /\ (0 <= Rabs (f32_R r) <= 10005 / 10000)%R.
Proof.
  intros im fwd c_loss Hfim Him Hffwd Hfwd Hfc Hc f32 f002 r.
  destruct (hsp_f32_div_32_unit im Hfim Him) as [Hfd Hd]; fold f32 in Hfd, Hd.
  destruct hsp_slide_f32_consts as ([Hf002 H002] & _); fold f002 in Hf002, H002.
  destruct (f32_mul_err_128_NE (Float32.div im f32) fwd Hfd Hffwd ltac:(rewrite Rabs_mult, (Rabs_pos_eq (f32_R (Float32.div im f32))) by lra; pose proof (Rabs_le (f32_R fwd) (12/10) ltac:(lra)); nra)) as [Hfm1 Hm1].
  pose proof (Rabs_le_inv _ _ Hm1).
  assert (Hp1 : (-121 / 100 <= f32_R (Float32.mul (Float32.div im f32) fwd) <= 10001 / 10000)%R) by nra.
  destruct (f32_mul_err_128_NE (Float32.mul (Float32.div im f32) fwd) f002 Hfm1 Hf002 ltac:(rewrite Rabs_mult, (Rabs_pos_eq (f32_R f002)) by lra; pose proof (Rabs_le (f32_R (Float32.mul (Float32.div im f32) fwd)) 2 ltac:(lra)); nra)) as [Hfm2 Hm2].
  pose proof (Rabs_le_inv _ _ Hm2).
  assert (Hp2 : (-3 / 100 <= f32_R (Float32.mul (Float32.mul (Float32.div im f32) fwd) f002) <= 202 / 10000)%R) by nra.
  destruct (f32_add_err_128_NE (Float32.mul (Float32.mul (Float32.div im f32) fwd) f002) c_loss Hfm2 Hfc ltac:(apply Rabs_le; lra)) as [Hfr Hr].
  pose proof (Rabs_le_inv _ _ Hr).
  split; [exact Hfr | split; [apply Rabs_pos | apply Rabs_le; unfold r; lra]].
Qed.

Lemma hsp_f32_steer_step_bound :
  forall a b d sw : float32,
    f32_fin a -> f32_fin b -> f32_fin d -> f32_fin sw ->
    (Rabs (f32_R a) <= 106)%R -> (Rabs (f32_R b) <= 106)%R ->
    (0 <= f32_R d <= 1)%R -> (-1 <= f32_R sw <= 1)%R ->
    let f005 := Float32.of_bits (Int.repr 1028443341) in
    let delta := Float32.mul (Float32.mul (Float32.mul b d) sw) f005 in
    (f32_fin (Float32.add a delta) /\
     (Rabs (f32_R (Float32.add a delta) - f32_R a) <=
      51 / 1000 * Rabs (f32_R b) + bpow radix2 (-120) + / 65536 * Rabs (f32_R a))%R) /\
    (f32_fin (Float32.sub a delta) /\
     (Rabs (f32_R (Float32.sub a delta) - f32_R a) <=
      51 / 1000 * Rabs (f32_R b) + bpow radix2 (-120) + / 65536 * Rabs (f32_R a))%R).
Proof.
  intros a b d sw Hfa Hfb Hfd Hfsw Ha Hb Hd Hsw f005 delta.
  destruct hsp_slide_f32_consts as (_ & [Hf005 H005] & _); fold f005 in Hf005, H005.
  destruct (hsp_f32_mul_unit_exact b d Hfb Hfd ltac:(lra) ltac:(lra)) as [Hfp1 Hp1].
  destruct (hsp_f32_mul_unit_exact (Float32.mul b d) sw Hfp1 Hfsw ltac:(lra) ltac:(lra)) as [Hfp2 Hp2].
  assert (H24 : (bpow radix2 (-24) = / 16777216)%R) by (compute; lra).
  assert (H149_120 : (bpow radix2 (-149) <= / 16 * bpow radix2 (-120))%R).
  { replace (bpow radix2 (-149)) with (bpow radix2 (-29) * bpow radix2 (-120))%R by (rewrite <- bpow_plus; f_equal; lia).
    assert (H29 : (bpow radix2 (-29) <= / 16)%R) by (replace (/ 16)%R with (bpow radix2 (-4)) by (compute; lra); apply bpow_le; lia).
    pose proof (bpow_gt_0 radix2 (-120)); nra. }
  assert (Hdel : f32_fin delta /\ (Rabs (f32_R delta) <= 502 / 10000 * Rabs (f32_R b) + bpow radix2 (-149))%R).
  { Local Transparent Float32.mul.
    pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE (Float32.mul (Float32.mul b d) sw) f005) as Hbm.
    set (q := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R (Float32.mul (Float32.mul b d) sw) * f32_R f005)%R) in Hbm.
    pose proof (hsp_f32_round_NE_err_any (f32_R (Float32.mul (Float32.mul b d) sw) * f32_R f005)%R) as Herr.
    change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Herr; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Herr; fold q in Herr.
    pose proof (Rabs_triang (q - f32_R (Float32.mul (Float32.mul b d) sw) * f32_R f005) (f32_R (Float32.mul (Float32.mul b d) sw) * f32_R f005)) as Ht.
    replace (q - f32_R (Float32.mul (Float32.mul b d) sw) * f32_R f005 + f32_R (Float32.mul (Float32.mul b d) sw) * f32_R f005)%R with q in Ht by lra.
    rewrite Rabs_mult, (Rabs_pos_eq (f32_R f005)) in * by lra.
    assert (Hqb : (Rabs q <= 502 / 10000 * Rabs (f32_R b) + bpow radix2 (-149))%R) by (pose proof (Rabs_pos (f32_R (Float32.mul (Float32.mul b d) sw))); pose proof (Rabs_pos (f32_R b)); nra).
    assert (Hlt : Rlt_bool (Rabs q) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; assert (H149 : (bpow radix2 (-149) <= 1)%R) by (replace 1%R with (bpow radix2 0) by reflexivity; apply bpow_le; lia); lra).
    rewrite Hlt, Hfp2, Hf005 in Hbm; cbn in Hbm; destruct Hbm as (Heq & Hfd0 & _); split; [exact Hfd0 | assert (He : f32_R delta = q) by exact Heq; rewrite He; exact Hqb].
    Local Opaque Float32.mul. }
  destruct Hdel as [Hfdel Hdel_b].
  assert (H149_pos : (0 < bpow radix2 (-149))%R) by (apply bpow_gt_0).
  assert (H120_pos : (0 < bpow radix2 (-120))%R) by (apply bpow_gt_0).
  assert (H149_1 : (bpow radix2 (-149) <= 1)%R) by (replace 1%R with (bpow radix2 0) by reflexivity; apply bpow_le; lia).
  split.
  - Local Transparent Float32.add.
    pose proof (@Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE a delta Hfa Hfdel) as Hbp.
    set (q := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R a + f32_R delta)%R) in Hbp.
    pose proof (hsp_f32_round_NE_err_any (f32_R a + f32_R delta)%R) as Herr;
      change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Herr; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Herr; fold q in Herr.
    pose proof (Rabs_triang (f32_R a) (f32_R delta)) as Hta.
    pose proof (Rabs_triang (q - (f32_R a + f32_R delta)) (f32_R delta)) as Htd;
      replace (q - (f32_R a + f32_R delta) + f32_R delta)%R with (q - f32_R a)%R in Htd by lra.
    pose proof (Rabs_triang (q - f32_R a) (f32_R a)) as Htq; replace (q - f32_R a + f32_R a)%R with q in Htq by lra.
    rewrite H24 in Herr;
    assert (Hlt : Rlt_bool (Rabs q) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; pose proof (Rabs_pos (f32_R a)); pose proof (Rabs_pos (f32_R b)); lra).
    rewrite Hlt in Hbp; destruct Hbp as (Heq & Hfq & _); split; [exact Hfq | assert (He : f32_R (Float32.add a delta) = q) by exact Heq; rewrite He; pose proof (Rabs_pos (f32_R a)); pose proof (Rabs_pos (f32_R b)); lra].
    Local Opaque Float32.add.
  - Local Transparent Float32.sub.
    pose proof (@Binary.Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE a delta Hfa Hfdel) as Hbm.
    set (q := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R a - f32_R delta)%R) in Hbm.
    pose proof (hsp_f32_round_NE_err_any (f32_R a - f32_R delta)%R) as Herr;
      change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Herr; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Herr; fold q in Herr.
    pose proof (Rabs_triang (f32_R a) (- f32_R delta)) as Hta; rewrite Rabs_Ropp in Hta;
      replace (f32_R a + - f32_R delta)%R with (f32_R a - f32_R delta)%R in Hta by lra.
    pose proof (Rabs_triang (q - (f32_R a - f32_R delta)) (- f32_R delta)) as Htd;
      replace (q - (f32_R a - f32_R delta) + - f32_R delta)%R with (q - f32_R a)%R in Htd by lra; rewrite Rabs_Ropp in Htd.
    pose proof (Rabs_triang (q - f32_R a) (f32_R a)) as Htq; replace (q - f32_R a + f32_R a)%R with q in Htq by lra.
    rewrite H24 in Herr;
    assert (Hlt : Rlt_bool (Rabs q) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; pose proof (Rabs_pos (f32_R a)); pose proof (Rabs_pos (f32_R b)); lra).
    rewrite Hlt in Hbm; destruct Hbm as (Heq & Hfq & _); split; [exact Hfq | assert (He : f32_R (Float32.sub a delta) = q) by exact Heq; rewrite He; pose proof (Rabs_pos (f32_R a)); pose proof (Rabs_pos (f32_R b)); lra].
    Local Opaque Float32.sub.
Qed.

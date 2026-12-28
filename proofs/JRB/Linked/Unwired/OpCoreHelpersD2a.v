(* OpCoreHelpersD2a.v -- Pure Flocq steering, forward-scaling, & JRB lossFactor
   bounds for `update_sliding` up to `R0 <= 325` (`|fv0| <= 350`).
   NO `JRBTopAssembly`. 0 `Admitted`, 0 custom axioms, <= 180L. *)
From Coq Require Import Bool ZArith Reals List String Lia Lra Psatz PArith.BinPos. Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Generic_fmt Core.FLT Core.Round_pred Core.Round_NE IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight.
From SM64.Proofs.Linked Require Import OpHSpeedCeiling120 OpClightHSpeedCore OpClightHSpeedHelpers OpClightHSpeedAirSwim OpClightHSpeedAirCommon OpClightHSpeedSlideHelpers OpTopTrueSpeedInvA OpCoreHelpersA.
Local Open Scope Z_scope.
Local Notation f32_R x := (Binary.B2R 24 128 x). Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

Local Lemma f32_bpow_consts :
  (bpow radix2 (-24) = / 16777216)%R /\ (bpow radix2 (-40) = / 1099511627776)%R /\
  (bpow radix2 (-149) <= / 1000000000000)%R /\ (bpow radix2 (-120) <= / 1000000000000)%R /\
  (bpow radix2 (-55) <= / 1000000000000)%R /\ (bpow radix2 (-35) <= / 1000000)%R.
Proof.
  assert (H24 : (bpow radix2 (-24) = / 16777216)%R) by (unfold bpow, radix2, radix_val; change (Z.pow_pos 2 24) with 16777216; reflexivity).
  assert (H40 : (bpow radix2 (-40) = / 1099511627776)%R) by (unfold bpow, radix2, radix_val; change (Z.pow_pos 2 40) with 1099511627776; reflexivity).
  assert (H20 : (bpow radix2 (-20) = / 1048576)%R) by (unfold bpow, radix2, radix_val; change (Z.pow_pos 2 20) with 1048576; reflexivity).
  repeat match goal with |- _ /\ _ => split end; try assumption;
    first [eapply Rle_trans with (r2 := bpow radix2 (-40)); [apply bpow_le; lia | lra]
          |eapply Rle_trans with (r2 := bpow radix2 (-20)); [apply bpow_le; lia | lra]].
Qed.

Local Transparent Float32.add Float32.sub Float32.mul Float32.div.

(* 1. `forward *= 0.5 + 0.5 * fv / 100` for ANY `0 <= fv <= 350` *)
Lemma hsp_f32_slide_fwd_scale_350 : forall fwd fv : float32,
  f32_fin fwd -> f32_fin fv -> (-1 <= f32_R fwd < 0)%R -> (0 <= f32_R fv <= 350)%R ->
  let f05 := Float32.of_bits (Int.repr 1056964608) in
  let f100 := Float32.of_bits (Int.repr 1120403456) in
  let r := Float32.mul fwd (Float32.add f05 (Float32.div (Float32.mul f05 fv) f100)) in
  f32_fin r /\ (-23 / 10 <= f32_R r <= 0)%R.
Proof.
  intros fwd fv Hffwd Hffv Hfwd Hfv f05 f100 r.
  destruct hsp_f32_consts as (_ & [Hf05 Hv05] & _); destruct hsp_slide_f32_consts as (_&_&_&_&_&_&_&_&_&[Hf100 Hv100]); fold f05 in Hf05, Hv05; fold f100 in Hf100, Hv100.
  destruct f32_bpow_consts as (H24 & _ & H149 & _).
  assert (Hp1 : f32_fin (Float32.mul f05 fv) /\ (0 <= f32_R (Float32.mul f05 fv) <= 176)%R).
  { pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE f05 fv) as Hbm;
    set (q := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R f05 * f32_R fv)%R) in Hbm;
    pose proof (hsp_f32_round_NE_err_any (f32_R f05 * f32_R fv)%R) as Eq; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Eq; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Eq; fold q in Eq; rewrite H24, Hv05 in Eq; rewrite (Rabs_pos_eq (1 / 2 * f32_R fv)) in Eq by lra; pose proof (Rabs_le_inv _ _ Eq);
    assert (Hq0 : (0 <= q)%R) by (unfold q; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) 0%R (generic_format_0 _ _)); apply Generic_fmt.round_le; [apply FLT_exp_valid; red; lia | simpl; apply valid_rnd_N | rewrite Hv05; lra]);
    assert (Hlt : Rlt_bool (Rabs q) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof OpUnified0xAInvariant.bpow_radix2_128_gt; rewrite Rabs_pos_eq by exact Hq0; lra);
    rewrite Hlt, Hf05, Hffv in Hbm; cbn [andb] in Hbm; destruct Hbm as (Heq & Hfm & _); assert (Hr : f32_R (Float32.mul f05 fv) = q) by exact Heq; rewrite Hr; split; [exact Hfm | lra]. }
  destruct Hp1 as [Hfm1 Hbm1].
  assert (Hd : f32_fin (Float32.div (Float32.mul f05 fv) f100) /\ (0 <= f32_R (Float32.div (Float32.mul f05 fv) f100) <= 177 / 100)%R).
  { pose proof (@Binary.Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE (Float32.mul f05 fv) f100 ltac:(lra)) as Hbd;
    set (q := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R (Float32.mul f05 fv) / f32_R f100)%R) in Hbd;
    pose proof (hsp_f32_round_NE_err_any (f32_R (Float32.mul f05 fv) / f32_R f100)%R) as Eq; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Eq; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Eq; fold q in Eq; rewrite H24, Hv100 in Eq; rewrite (Rabs_pos_eq (f32_R (Float32.mul f05 fv) / 100)) in Eq by lra; pose proof (Rabs_le_inv _ _ Eq);
    assert (Hq0 : (0 <= q)%R) by (unfold q; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) 0%R (generic_format_0 _ _)); apply Generic_fmt.round_le; [apply FLT_exp_valid; red; lia | simpl; apply valid_rnd_N | rewrite Hv100; lra]);
    assert (Hlt : Rlt_bool (Rabs q) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof OpUnified0xAInvariant.bpow_radix2_128_gt; rewrite Rabs_pos_eq by exact Hq0; lra);
    rewrite Hlt in Hbd; destruct Hbd as (Heq & Hfd & _); rewrite Hfm1 in Hfd; assert (Hr : f32_R (Float32.div (Float32.mul f05 fv) f100) = q) by exact Heq; rewrite Hr; split; [exact Hfd | lra]. }
  destruct Hd as [Hfd Hbd]; destruct (f32_add_err_128_NE f05 _ Hf05 Hfd ltac:(rewrite Rabs_pos_eq by lra; lra)) as [Hfa Ha]; pose proof (Rabs_le_inv _ _ Ha).
  set (fac := Float32.add f05 (Float32.div (Float32.mul f05 fv) f100)) in *; assert (Hfac_b : (4 / 10 <= f32_R fac <= 228 / 100)%R) by lra.
  destruct (f32_mul_err_128_NE fwd fac Hffwd Hfa ltac:(rewrite Rabs_mult, Rabs_left, Rabs_pos_eq by lra; nra)) as [Hfr Hr]; pose proof (Rabs_le_inv _ _ Hr).
  assert (Hr0 : (f32_R r <= 0)%R).
  { pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE fwd fac) as Hbm;
    set (q := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R fwd * f32_R fac)%R) in Hbm;
    assert (Hq0 : (q <= 0)%R) by (unfold q; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) 0%R (generic_format_0 _ _)); apply Generic_fmt.round_le; [apply FLT_exp_valid; red; lia | simpl; apply valid_rnd_N | nra]);
    pose proof (hsp_f32_round_NE_err_any (f32_R fwd * f32_R fac)%R) as Eq; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Eq; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Eq; fold q in Eq; rewrite H24 in Eq; pose proof (Rabs_le_inv _ _ Eq);
    assert (Hlt : Rlt_bool (Rabs q) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof OpUnified0xAInvariant.bpow_radix2_128_gt; unfold Rabs in *; destruct (Rcase_abs q); destruct (Rcase_abs (f32_R fwd * f32_R fac)); nra);
    rewrite Hlt, Hffwd, Hfa in Hbm; cbn [andb] in Hbm; destruct Hbm as (Heq & _); assert (Hr1 : f32_R r = q) by exact Heq; rewrite Hr1; exact Hq0. }
  split; [exact Hfr | unfold r in *; nra].
Qed.

(* 2. JRB `lossFactor` (`c_loss = 0.92f` for default / NOT_SLIPPERY floors): `0 <= loss <= 9403/10000` *)
Lemma hsp_f32_slide_loss_jrb : forall im fwd c_loss : float32,
  f32_fin im -> (0 <= f32_R im <= 32)%R -> f32_fin fwd -> (-23 / 10 <= f32_R fwd <= 1)%R ->
  f32_fin c_loss -> (9199 / 10000 <= f32_R c_loss <= 9201 / 10000)%R ->
  let r := Float32.add (Float32.mul (Float32.mul (Float32.div im (Float32.of_bits (Int.repr 1107296256))) fwd) (Float32.of_bits (Int.repr 1017370378))) c_loss in
  f32_fin r /\ (0 <= f32_R r <= 9403 / 10000)%R.
Proof.
  intros im fwd c_loss Hfim Him Hffwd Hfwd Hfc Hc r.
  destruct (hsp_f32_div_32_unit im Hfim Him) as [Hfd Hd]; destruct hsp_slide_f32_consts as ([Hf002 H002] & _).
  destruct (f32_mul_err_128_NE _ fwd Hfd Hffwd ltac:(rewrite Rabs_mult, (Rabs_pos_eq (f32_R (Float32.div im (Float32.of_bits (Int.repr 1107296256))))) by lra; pose proof (Rabs_le (f32_R fwd) (23/10) ltac:(lra)); nra)) as [Hfm1 Hm1]; pose proof (Rabs_le_inv _ _ Hm1).
  assert (Hp1 : (-231 / 100 <= f32_R (Float32.mul (Float32.div im (Float32.of_bits (Int.repr 1107296256))) fwd) <= 10001 / 10000)%R) by nra.
  destruct (f32_mul_err_128_NE _ (Float32.of_bits (Int.repr 1017370378)) Hfm1 Hf002 ltac:(rewrite Rabs_mult, (Rabs_pos_eq (f32_R (Float32.of_bits (Int.repr 1017370378)))) by lra; pose proof (Rabs_le (f32_R (Float32.mul (Float32.div im (Float32.of_bits (Int.repr 1107296256))) fwd)) 3 ltac:(lra)); nra)) as [Hfm2 Hm2]; pose proof (Rabs_le_inv _ _ Hm2).
  assert (Hp2 : (-5 / 100 <= f32_R (Float32.mul (Float32.mul (Float32.div im (Float32.of_bits (Int.repr 1107296256))) fwd) (Float32.of_bits (Int.repr 1017370378))) <= 2011 / 100000)%R) by nra.
  destruct (f32_add_err_128_NE _ c_loss Hfm2 Hfc ltac:(apply Rabs_le; lra)) as [Hfr Hr]; pose proof (Rabs_le_inv _ _ Hr); split; [exact Hfr | unfold r; lra].
Qed.

(* 3. Steering step (`a +- b*d*sw*0.05f`) for ANY `|a|, |b| <= 350` *)
Lemma hsp_f32_steer_step_350 : forall a b d sw : float32,
  f32_fin a -> f32_fin b -> f32_fin d -> f32_fin sw ->
  (Rabs (f32_R a) <= 350)%R -> (Rabs (f32_R b) <= 350)%R -> (0 <= f32_R d <= 1)%R -> (-1 <= f32_R sw <= 1)%R ->
  let delta := Float32.mul (Float32.mul (Float32.mul b d) sw) (Float32.of_bits (Int.repr 1028443341)) in
  (f32_fin (Float32.add a delta) /\ (Rabs (f32_R (Float32.add a delta) - f32_R a) <= 51 / 1000 * Rabs (f32_R b) + bpow radix2 (-120) + / 65536 * Rabs (f32_R a))%R) /\
  (f32_fin (Float32.sub a delta) /\ (Rabs (f32_R (Float32.sub a delta) - f32_R a) <= 51 / 1000 * Rabs (f32_R b) + bpow radix2 (-120) + / 65536 * Rabs (f32_R a))%R).
Proof.
  intros a b d sw Hfa Hfb Hfd Hfsw Ha Hb Hd Hsw delta.
  destruct hsp_slide_f32_consts as (_ & [Hf005 H005] & _); destruct f32_bpow_consts as (H24 & _ & H149 & H120 & _).
  destruct (hsp_f32_mul_unit_350 b d Hfb Hfd ltac:(lra) ltac:(lra)) as [Hfp1 Hp1]; destruct (hsp_f32_mul_unit_350 _ sw Hfp1 Hfsw ltac:(lra) Hsw) as [Hfp2 Hp2].
  assert (H149_120 : (bpow radix2 (-149) <= / 16 * bpow radix2 (-120))%R)
    by (replace (bpow radix2 (-149)) with (bpow radix2 (-29) * bpow radix2 (-120))%R by (rewrite <- bpow_plus; f_equal; lia); assert (H29 : (bpow radix2 (-29) <= / 16)%R) by (replace (/ 16)%R with (bpow radix2 (-4)) by (compute; lra); apply bpow_le; lia); pose proof (bpow_gt_0 radix2 (-120)); nra).
  assert (Hdel : f32_fin delta /\ (Rabs (f32_R delta) <= 502 / 10000 * Rabs (f32_R b) + bpow radix2 (-149))%R).
  { pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE (Float32.mul (Float32.mul b d) sw) (Float32.of_bits (Int.repr 1028443341))) as Hbm;
    set (q := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R (Float32.mul (Float32.mul b d) sw) * f32_R (Float32.of_bits (Int.repr 1028443341)))%R) in Hbm;
    pose proof (hsp_f32_round_NE_err_any (f32_R (Float32.mul (Float32.mul b d) sw) * f32_R (Float32.of_bits (Int.repr 1028443341)))%R) as Eq; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Eq; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Eq; fold q in Eq;
    pose proof (Rabs_triang (q - f32_R (Float32.mul (Float32.mul b d) sw) * f32_R (Float32.of_bits (Int.repr 1028443341))) (f32_R (Float32.mul (Float32.mul b d) sw) * f32_R (Float32.of_bits (Int.repr 1028443341)))) as Ht;
    replace (q - f32_R (Float32.mul (Float32.mul b d) sw) * f32_R (Float32.of_bits (Int.repr 1028443341)) + f32_R (Float32.mul (Float32.mul b d) sw) * f32_R (Float32.of_bits (Int.repr 1028443341)))%R with q in Ht by lra;
    rewrite Rabs_mult, (Rabs_pos_eq (f32_R (Float32.of_bits (Int.repr 1028443341)))) in * by lra;
    assert (Hqb : (Rabs q <= 502 / 10000 * Rabs (f32_R b) + bpow radix2 (-149))%R) by (pose proof (Rabs_pos (f32_R (Float32.mul (Float32.mul b d) sw))); pose proof (Rabs_pos (f32_R b)); nra);
    assert (Hlt : Rlt_bool (Rabs q) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof OpUnified0xAInvariant.bpow_radix2_128_gt; lra);
    rewrite Hlt, Hfp2, Hf005 in Hbm; cbn [andb] in Hbm; destruct Hbm as (Heq & Hfd0 & _); assert (Hr : f32_R delta = q) by exact Heq; rewrite Hr; split; [exact Hfd0 | exact Hqb]. }
  destruct Hdel as [Hfdel Hdel_b]; pose proof (bpow_gt_0 radix2 (-149)); pose proof (bpow_gt_0 radix2 (-120)); pose proof (Rabs_pos (f32_R a)); pose proof (Rabs_pos (f32_R b)).
  assert (Haddsub : forall sg : R, (sg = 1 \/ sg = -1)%R -> forall r_val,
    (Rabs (r_val - (f32_R a + sg * f32_R delta)) <= bpow radix2 (-24) * Rabs (f32_R a + sg * f32_R delta) + bpow radix2 (-149))%R ->
    (Rabs (r_val - f32_R a) <= 51 / 1000 * Rabs (f32_R b) + bpow radix2 (-120) + / 65536 * Rabs (f32_R a))%R).
  { intros sg Hsg r_val Herr; assert (Hsd : Rabs (sg * f32_R delta) = Rabs (f32_R delta)) by (rewrite Rabs_mult; destruct Hsg as [->| ->]; [rewrite Rabs_R1 | unfold Rabs at 1; destruct (Rcase_abs (-1))]; lra);
    pose proof (Rabs_triang (f32_R a) (sg * f32_R delta)); pose proof (Rabs_triang (r_val - (f32_R a + sg * f32_R delta)) (sg * f32_R delta)) as Ht2;
    replace (r_val - (f32_R a + sg * f32_R delta) + sg * f32_R delta)%R with (r_val - f32_R a)%R in Ht2 by lra; rewrite H24, Hsd in *; lra. }
  split.
  - pose proof (@Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE a delta Hfa Hfdel) as Hbp;
    set (q := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R a + f32_R delta)%R) in Hbp;
    pose proof (hsp_f32_round_NE_err_any (f32_R a + f32_R delta)%R) as Eq; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Eq; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Eq; fold q in Eq;
    assert (Hq_b : (Rabs (q - f32_R a) <= 51 / 1000 * Rabs (f32_R b) + bpow radix2 (-120) + / 65536 * Rabs (f32_R a))%R) by (apply (Haddsub 1%R (or_introl eq_refl) q); replace (f32_R a + 1 * f32_R delta)%R with (f32_R a + f32_R delta)%R by lra; exact Eq);
    assert (Hlt : Rlt_bool (Rabs q) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof OpUnified0xAInvariant.bpow_radix2_128_gt; pose proof (Rabs_triang (q - f32_R a) (f32_R a)) as Ht; replace (q - f32_R a + f32_R a)%R with q in Ht by lra; lra);
    rewrite Hlt in Hbp; destruct Hbp as (Heq & Hfq & _); assert (Hr : f32_R (Float32.add a delta) = q) by exact Heq; rewrite Hr; split; [exact Hfq | exact Hq_b].
  - pose proof (@Binary.Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE a delta Hfa Hfdel) as Hbm;
    set (q := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R a - f32_R delta)%R) in Hbm;
    pose proof (hsp_f32_round_NE_err_any (f32_R a - f32_R delta)%R) as Eq; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Eq; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Eq; fold q in Eq;
    assert (Hq_b : (Rabs (q - f32_R a) <= 51 / 1000 * Rabs (f32_R b) + bpow radix2 (-120) + / 65536 * Rabs (f32_R a))%R) by (apply (Haddsub (-1)%R (or_intror eq_refl) q); replace (f32_R a + -1 * f32_R delta)%R with (f32_R a - f32_R delta)%R by lra; exact Eq);
    assert (Hlt : Rlt_bool (Rabs q) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof OpUnified0xAInvariant.bpow_radix2_128_gt; pose proof (Rabs_triang (q - f32_R a) (f32_R a)) as Ht; replace (q - f32_R a + f32_R a)%R with q in Ht by lra; lra);
    rewrite Hlt in Hbm; destruct Hbm as (Heq & Hfq & _); assert (Hr : f32_R (Float32.sub a delta) = q) by exact Heq; rewrite Hr; split; [exact Hfq | exact Hq_b].
Qed.

(* 4. Generalized Euclidean norm `sqrtf(x^2 + z^2)` + Rescale `sv1 * oldSpd / newSpd` for ANY `R0 <= 325`! *)
Lemma hsp_f32_sq_sum_380 : forall a b : float32,
  f32_fin a -> f32_fin b -> (Rabs (f32_R a) <= 380)%R -> (Rabs (f32_R b) <= 380)%R ->
  let s := Float32.add (Float32.mul a a) (Float32.mul b b) in
  f32_fin s /\ (0 <= f32_R s <= 291000)%R /\
  ((1 - / 5000000) * (f32_R a * f32_R a + f32_R b * f32_R b) - / 300000000000 <= f32_R s)%R /\
  (f32_R s <= (1 + / 1000000) * (f32_R a * f32_R a + f32_R b * f32_R b) + / 100000)%R.
Proof.
  intros a b Hfa Hfb Ha Hb s; destruct f32_bpow_consts as (H24 & _ & H149 & _).
  assert (Hsq1 : forall u, f32_fin u -> (Rabs (f32_R u) <= 380)%R ->
    f32_fin (Float32.mul u u) /\ (0 <= f32_R (Float32.mul u u) <= 145000)%R /\ ((1 - / 10000000) * (f32_R u * f32_R u) - / 1000000000000 <= f32_R (Float32.mul u u))%R /\ (f32_R (Float32.mul u u) <= (1 + / 10000000) * (f32_R u * f32_R u) + / 1000000)%R).
  { clear -H24 H149; intros u Hfu Hu; pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE u u) as Hbm;
    set (q := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R u * f32_R u)%R) in Hbm;
    pose proof (hsp_f32_round_NE_err_any (f32_R u * f32_R u)%R) as Eq; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Eq; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Eq; fold q in Eq; rewrite H24, (Rabs_pos_eq (f32_R u * f32_R u)) in Eq by nra; pose proof (Rabs_le_inv _ _ Eq); pose proof (Rabs_le_inv _ _ Hu);
    assert (Hqnn : (0 <= q)%R) by (unfold q; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); apply Generic_fmt.round_ge_generic; [apply FLT_exp_valid; red; lia | simpl; apply valid_rnd_N | apply generic_format_0 | nra]);
    assert (Hlt : Rlt_bool (Rabs q) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof OpUnified0xAInvariant.bpow_radix2_128_gt; rewrite Rabs_pos_eq by exact Hqnn; nra);
    rewrite Hlt, Hfu in Hbm; cbn [andb] in Hbm; destruct Hbm as (Heq & Hfq & _); assert (Hr : f32_R (Float32.mul u u) = q) by exact Heq; rewrite Hr; repeat match goal with |- _ /\ _ => split end; try assumption; nra. }
  destruct (Hsq1 a Hfa Ha) as (Hfa2 & Ha2r & Ha2lo & Ha2hi); destruct (Hsq1 b Hfb Hb) as (Hfb2 & Hb2r & Hb2lo & Hb2hi).
  pose proof (@Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE (Float32.mul a a) (Float32.mul b b) Hfa2 Hfb2) as Hbp;
  set (q := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R (Float32.mul a a) + f32_R (Float32.mul b b))%R) in Hbp;
  pose proof (hsp_f32_round_NE_err_any (f32_R (Float32.mul a a) + f32_R (Float32.mul b b))%R) as Eq; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Eq; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Eq; fold q in Eq; rewrite H24, (Rabs_pos_eq (f32_R (Float32.mul a a) + f32_R (Float32.mul b b))) in Eq by lra; pose proof (Rabs_le_inv _ _ Eq);
  assert (Hqnn : (0 <= q)%R) by (unfold q; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); apply Generic_fmt.round_ge_generic; [apply FLT_exp_valid; red; lia | simpl; apply valid_rnd_N | apply generic_format_0 | lra]);
  assert (Hlt : Rlt_bool (Rabs q) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof OpUnified0xAInvariant.bpow_radix2_128_gt; rewrite Rabs_pos_eq by exact Hqnn; lra);
  rewrite Hlt in Hbp; destruct Hbp as (Heq & Hfq & _); assert (Hr : f32_R s = q) by exact Heq; rewrite Hr; repeat match goal with |- _ /\ _ => split end; try assumption; lra.
Qed.

Lemma hsp_f32_sliding_rescale_325 : forall svx0 svz0 svx1 svz1 oldSpd newSpd (R0 : R),
  f32_fin svx0 -> f32_fin svz0 -> f32_fin svx1 -> f32_fin svz1 -> f32_fin oldSpd -> f32_fin newSpd ->
  (0 <= R0 <= 325)%R -> (f32_R svx0 * f32_R svx0 + f32_R svz0 * f32_R svz0 <= R0 * R0)%R ->
  (0 <= f32_R oldSpd)%R -> (0 <= f32_R newSpd)%R ->
  f32_R oldSpd = Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (R_sqrt.sqrt (f32_R (Float32.add (Float32.mul svx0 svx0) (Float32.mul svz0 svz0)))) ->
  f32_R newSpd = Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (R_sqrt.sqrt (f32_R (Float32.add (Float32.mul svx1 svx1) (Float32.mul svz1 svz1)))) ->
  (Rabs (f32_R svx1) <= 350)%R -> (Rabs (f32_R svz1) <= 350)%R ->
  (Rabs (f32_R svx1 - f32_R svx0) <= 51 / 1000 * Rabs (f32_R svz0) + bpow radix2 (-120) + / 65536 * Rabs (f32_R svx0))%R ->
  (Rabs (f32_R svz1 - f32_R svz0) <= 51 / 1000 * Rabs (f32_R svx1) + bpow radix2 (-120) + / 65536 * Rabs (f32_R svz0))%R ->
  ((0 < f32_R oldSpd /\ 0 < f32_R newSpd)%R ->
    let sx := Float32.div (Float32.mul svx1 oldSpd) newSpd in
    let sz := Float32.div (Float32.mul svz1 oldSpd) newSpd in
    f32_fin sx /\ f32_fin sz /\ (f32_R sx * f32_R sx + f32_R sz * f32_R sz <= (R0 + 1 / 25) * (R0 + 1 / 25))%R) /\
  ((f32_R oldSpd <= 0 \/ f32_R newSpd <= 0)%R ->
    (f32_R svx1 * f32_R svx1 + f32_R svz1 * f32_R svz1 <= (R0 + 1 / 25) * (R0 + 1 / 25))%R).
Proof.
  intros svx0 svz0 svx1 svz1 oldSpd newSpd R0 Hfx0 Hfz0 Hfx1 Hfz1 Hfo Hfn HR0 Hn0 Ho0 Hn0_ge Ho_eq Hn_eq Hx1_b Hz1_b Hdx Hdz.
  destruct f32_bpow_consts as (H24 & _ & H149 & H120 & H55 & H35).
  assert (Hx0_b : (Rabs (f32_R svx0) <= 380)%R) by (apply Rabs_le; nra); assert (Hz0_b : (Rabs (f32_R svz0) <= 380)%R) by (apply Rabs_le; nra).
  destruct (hsp_f32_sq_sum_380 svx0 svz0 Hfx0 Hfz0 Hx0_b Hz0_b) as (Hfs0 & Hs0r & Hs0lo & Hs0hi).
  destruct (hsp_f32_sq_sum_380 svx1 svz1 Hfx1 Hfz1 ltac:(lra) ltac:(lra)) as (Hfs1 & Hs1r & Hs1lo & Hs1hi).
  assert (Hsqrt_err : forall s r, (0 <= s <= 291000)%R -> r = Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (R_sqrt.sqrt s) ->
    (0 <= r)%R /\ (Rabs (r - R_sqrt.sqrt s) <= / 16777216 * R_sqrt.sqrt s + / 1000000000000)%R).
  { clear -H24 H149; intros s r Hs Hr; pose proof (R_sqrt.sqrt_pos s); rewrite Hr; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); change (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) with ZnearestE;
    split; [apply Generic_fmt.round_ge_generic; [apply FLT_exp_valid; red; lia | simpl; apply valid_rnd_N | apply generic_format_0 | exact H]
           |pose proof (hsp_f32_round_NE_err_any (R_sqrt.sqrt s)); rewrite H24, (Rabs_pos_eq (R_sqrt.sqrt s)) in H0 by exact H; lra]. }
  destruct (Hsqrt_err _ _ Hs0r Ho_eq) as [_ Ho_err]; destruct (Hsqrt_err _ _ Hs1r Hn_eq) as [_ Hn_err].
  assert (Hold_hi : (f32_R oldSpd <= R0 + 1 / 100)%R).
  { set (r0 := R_sqrt.sqrt (f32_R (Float32.add (Float32.mul svx0 svx0) (Float32.mul svz0 svz0)))) in *; pose proof (R_sqrt.sqrt_pos (f32_R (Float32.add (Float32.mul svx0 svx0) (Float32.mul svz0 svz0)))); fold r0 in H;
    assert (Hr0_sq : (r0 * r0 = f32_R (Float32.add (Float32.mul svx0 svx0) (Float32.mul svz0 svz0)))%R) by (apply R_sqrt.sqrt_sqrt; lra);
    assert (Hr0_hi : (r0 <= R0 + 1 / 200)%R) by (clearbody r0; nra); pose proof (Rabs_le_inv _ _ Ho_err); lra. }
  assert (Hsmall_sv : forall a b r, f32_fin a -> f32_fin b -> f32_fin r -> (Rabs (f32_R a) <= 380)%R -> (Rabs (f32_R b) <= 380)%R ->
    (f32_R r <= 0)%R -> r = r ->
    f32_R r = Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (R_sqrt.sqrt (f32_R (Float32.add (Float32.mul a a) (Float32.mul b b)))) ->
    (f32_R a * f32_R a + f32_R b * f32_R b <= / 10000)%R).
  { clear -Hsqrt_err; intros a b r Hfa Hfb Hfr Ha Hb Hr0 _ Hreq;
    destruct (hsp_f32_sq_sum_380 a b Hfa Hfb Ha Hb) as (_ & Hsr & Hslo & _); destruct (Hsqrt_err _ _ Hsr Hreq) as [_ Herr];
    set (rt := R_sqrt.sqrt (f32_R (Float32.add (Float32.mul a a) (Float32.mul b b)))) in *; pose proof (R_sqrt.sqrt_pos (f32_R (Float32.add (Float32.mul a a) (Float32.mul b b)))); fold rt in H;
    assert (Hrt_sq : (rt * rt = f32_R (Float32.add (Float32.mul a a) (Float32.mul b b)))%R) by (apply R_sqrt.sqrt_sqrt; lra);
    pose proof (Rabs_le_inv _ _ Herr); assert (Hrt_sm : (rt <= / 500000)%R) by lra; clearbody rt; nra. }
  split.
  - intros [Ho_pos Hn_pos] sx sz.
    pose proof (hsp_f32_sqrtf_pos_ge_m75 _ newSpd Hfs1 Hfn (proj1 Hs1r) Hn_pos Hn_eq) as Hn75.
    assert (Hdiv1 : forall u M, f32_fin u -> (Rabs (f32_R u) <= 350)%R -> (0 <= M <= 330)%R ->
      (Rabs (f32_R u) * f32_R oldSpd / f32_R newSpd <= M)%R ->
      let q := Float32.div (Float32.mul u oldSpd) newSpd in
      f32_fin q /\ (Rabs (f32_R q) <= (1 + / 1000000) * M + / 500)%R).
    { clear -Hfo Hfn Ho_pos Hold_hi HR0 Hn75 H24 H149; intros u M Hfu Hu HM Hq q.
      pose proof (bpow_gt_0 radix2 (-75)) as H75p; pose proof (Rabs_pos (f32_R u)).
      pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE u oldSpd) as Hbm;
      set (p := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R u * f32_R oldSpd)%R) in Hbm;
      pose proof (hsp_f32_round_NE_err_any (f32_R u * f32_R oldSpd)%R) as Ep; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Ep; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Ep; fold p in Ep; rewrite H24, Rabs_mult, (Rabs_pos_eq (f32_R oldSpd)) in Ep by lra;
      pose proof (Rabs_triang (p - f32_R u * f32_R oldSpd) (f32_R u * f32_R oldSpd)) as Htp; replace (p - f32_R u * f32_R oldSpd + f32_R u * f32_R oldSpd)%R with p in Htp by lra; rewrite Rabs_mult, (Rabs_pos_eq (f32_R oldSpd)) in Htp by lra;
      assert (Hpb : (Rabs p <= (1 + / 16777216) * (Rabs (f32_R u) * f32_R oldSpd) + bpow radix2 (-149))%R) by lra;
      assert (Hlt_p : Rlt_bool (Rabs p) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof OpUnified0xAInvariant.bpow_radix2_128_gt; nra);
      rewrite Hlt_p, Hfu, Hfo in Hbm; cbn [andb] in Hbm; destruct Hbm as (Hpeq & Hfp & _); assert (Hp_r : f32_R (Float32.mul u oldSpd) = p) by exact Hpeq.
      pose proof (@Binary.Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE (Float32.mul u oldSpd) newSpd ltac:(lra)) as Hbd;
      set (rv := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R (Float32.mul u oldSpd) / f32_R newSpd)%R) in Hbd;
      assert (Hsub : (bpow radix2 (-149) / f32_R newSpd <= / 1000)%R)
        by (assert (Hi : (/ f32_R newSpd <= / bpow radix2 (-75))%R) by (apply Rinv_le_contravar; lra); eapply Rle_trans; [unfold Rdiv; apply Rmult_le_compat_l; [apply bpow_ge_0 | exact Hi] |]; replace (bpow radix2 (-149) * / bpow radix2 (-75))%R with (bpow radix2 (-74)) by (rewrite <- bpow_opp, <- bpow_plus; f_equal; lia); eapply Rle_trans with (r2 := bpow radix2 (-10)); [apply bpow_le; lia | unfold bpow, radix2, radix_val; change (Z.pow_pos 2 10) with 1024; lra]);
      assert (Hdex : (Rabs (f32_R (Float32.mul u oldSpd) / f32_R newSpd) <= (1 + / 16777216) * M + / 1000)%R).
      { rewrite Hp_r; replace (Rabs (p / f32_R newSpd)) with (Rabs p / f32_R newSpd)%R by (unfold Rdiv; rewrite Rabs_mult, Rabs_inv, (Rabs_pos_eq (f32_R newSpd)) by lra; reflexivity);
        assert (H1 : (Rabs p / f32_R newSpd <= ((1 + / 16777216) * (Rabs (f32_R u) * f32_R oldSpd) + bpow radix2 (-149)) / f32_R newSpd)%R) by (unfold Rdiv; apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra | exact Hpb]);
        replace (((1 + / 16777216) * (Rabs (f32_R u) * f32_R oldSpd) + bpow radix2 (-149)) / f32_R newSpd)%R with ((1 + / 16777216) * (Rabs (f32_R u) * f32_R oldSpd / f32_R newSpd) + bpow radix2 (-149) / f32_R newSpd)%R in H1 by (field; lra); lra. }
      pose proof (hsp_f32_round_NE_err_any (f32_R (Float32.mul u oldSpd) / f32_R newSpd)%R) as Er; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Er; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Er; fold rv in Er; rewrite H24 in Er;
      pose proof (Rabs_triang (rv - f32_R (Float32.mul u oldSpd) / f32_R newSpd) (f32_R (Float32.mul u oldSpd) / f32_R newSpd)) as Htr; replace (rv - f32_R (Float32.mul u oldSpd) / f32_R newSpd + f32_R (Float32.mul u oldSpd) / f32_R newSpd)%R with rv in Htr by lra;
      assert (Hrv_b : (Rabs rv <= (1 + / 1000000) * M + / 500)%R) by lra;
      assert (Hlt_r : Rlt_bool (Rabs rv) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof OpUnified0xAInvariant.bpow_radix2_128_gt; lra);
      rewrite Hlt_r in Hbd; destruct Hbd as (Hreq & Hfr & _); assert (Hq_r : f32_R q = rv) by exact Hreq; rewrite Hq_r; split; [change (Binary.is_finite 24 128 q = Binary.is_finite 24 128 (Float32.mul u oldSpd)) in Hfr; rewrite Hfr; exact Hfp | exact Hrv_b]. }
    destruct (Rle_lt_dec (1 / 100000) (f32_R svx1 * f32_R svx1 + f32_R svz1 * f32_R svz1)) as [Hbig | Htiny].
    + set (rt1 := R_sqrt.sqrt (f32_R (Float32.add (Float32.mul svx1 svx1) (Float32.mul svz1 svz1)))) in *;
      pose proof (R_sqrt.sqrt_pos (f32_R (Float32.add (Float32.mul svx1 svx1) (Float32.mul svz1 svz1)))) as Hrt1_nn; fold rt1 in Hrt1_nn;
      assert (Hrt1_sq : (rt1 * rt1 = f32_R (Float32.add (Float32.mul svx1 svx1) (Float32.mul svz1 svz1)))%R) by (apply R_sqrt.sqrt_sqrt; lra);
      assert (Hrt1_lo : (1 / 400 <= rt1)%R) by (clear -Hrt1_nn Hrt1_sq Hs1lo Hbig; clearbody rt1; nra); pose proof (Rabs_le_inv _ _ Hn_err) as Hne;
      assert (Hn_lo : ((1 - / 1000000) * rt1 <= f32_R newSpd)%R) by (clear -Hrt1_lo Hne; lra);
      assert (Hsq_n : ((1 - / 300000) * (f32_R svx1 * f32_R svx1 + f32_R svz1 * f32_R svz1) <= f32_R newSpd * f32_R newSpd)%R) by (clear -Hrt1_nn Hrt1_sq Hrt1_lo Hn_lo Hs1lo Hbig; clearbody rt1; nra).
      set (Mx := (Rabs (f32_R svx1) * f32_R oldSpd / f32_R newSpd)%R); set (Mz := (Rabs (f32_R svz1) * f32_R oldSpd / f32_R newSpd)%R).
      assert (HM_nn : (0 <= Mx /\ 0 <= Mz)%R) by (unfold Mx, Mz, Rdiv; split; apply Rmult_le_pos; [pose proof (Rabs_pos (f32_R svx1)); clear -Ho_pos H; nra | left; apply Rinv_0_lt_compat; exact Hn_pos | pose proof (Rabs_pos (f32_R svz1)); clear -Ho_pos H; nra | left; apply Rinv_0_lt_compat; exact Hn_pos]).
      assert (HM_sq : (Mx * Mx + Mz * Mz <= (R0 + 2 / 100) * (R0 + 2 / 100))%R).
      { clear -HR0 Ho_pos Hold_hi Hn_pos Hsq_n;
        assert (Hlhs : (Mx * Mx + Mz * Mz = (f32_R svx1 * f32_R svx1 + f32_R svz1 * f32_R svz1) * (f32_R oldSpd * f32_R oldSpd) / (f32_R newSpd * f32_R newSpd))%R)
          by (assert (Hrx : (Rabs (f32_R svx1) * Rabs (f32_R svx1) = f32_R svx1 * f32_R svx1)%R) by (rewrite <- Rabs_mult, Rabs_pos_eq; clear; nra);
              assert (Hrz : (Rabs (f32_R svz1) * Rabs (f32_R svz1) = f32_R svz1 * f32_R svz1)%R) by (rewrite <- Rabs_mult, Rabs_pos_eq; clear; nra);
              replace (Mx * Mx + Mz * Mz)%R with ((Rabs (f32_R svx1) * Rabs (f32_R svx1) + Rabs (f32_R svz1) * Rabs (f32_R svz1)) * (f32_R oldSpd * f32_R oldSpd) / (f32_R newSpd * f32_R newSpd))%R by (unfold Mx, Mz; field; lra);
              rewrite Hrx, Hrz; reflexivity).
        rewrite Hlhs; apply Rmult_le_reg_r with (r := (f32_R newSpd * f32_R newSpd)%R); [clear -Hn_pos; nra | unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by (clear -Hn_pos; nra);
        assert (H1 : ((f32_R svx1 * f32_R svx1 + f32_R svz1 * f32_R svz1) * (f32_R oldSpd * f32_R oldSpd) <= (f32_R newSpd * f32_R newSpd / (1 - / 300000)) * ((R0 + 1 / 100) * (R0 + 1 / 100)))%R)
          by (apply Rmult_le_compat; [clear; nra | clear; nra | apply Rmult_le_reg_r with (r := (1 - / 300000)%R); [lra | unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; lra] | clear -HR0 Ho_pos Hold_hi; nra]);
        replace ((f32_R newSpd * f32_R newSpd / (1 - / 300000)) * ((R0 + 1 / 100) * (R0 + 1 / 100)))%R with ((R0 + 1 / 100) * (R0 + 1 / 100) / (1 - / 300000) * (f32_R newSpd * f32_R newSpd))%R in H1 by (field; lra);
        assert (H2 : ((R0 + 1 / 100) * (R0 + 1 / 100) / (1 - / 300000) <= (R0 + 2 / 100) * (R0 + 2 / 100))%R)
          by (apply Rmult_le_reg_r with (r := (1 - / 300000)%R); [lra | unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; clear -HR0; nra]);
        eapply Rle_trans; [exact H1 | apply Rmult_le_compat_r; [clear; nra | exact H2]]]. }
      assert (HM_cap : (Mx <= 330 /\ Mz <= 330)%R) by (clear -HR0 HM_nn HM_sq; nra).
      destruct (Hdiv1 svx1 Mx Hfx1 Hx1_b ltac:(lra) ltac:(unfold Mx; lra)) as [Hfsx Hbsx]; fold sx in Hfsx, Hbsx.
      destruct (Hdiv1 svz1 Mz Hfz1 Hz1_b ltac:(lra) ltac:(unfold Mz; lra)) as [Hfsz Hbsz]; fold sz in Hfsz, Hbsz.
      repeat match goal with |- _ /\ _ => split end; [exact Hfsx | exact Hfsz |];
      pose proof (Rabs_pos (f32_R sx)) as Hax0; pose proof (Rabs_pos (f32_R sz)) as Haz0;
      assert (Hsx2 : (f32_R sx * f32_R sx = Rabs (f32_R sx) * Rabs (f32_R sx))%R) by (rewrite <- Rabs_mult, Rabs_pos_eq; clear; nra);
      assert (Hsz2 : (f32_R sz * f32_R sz = Rabs (f32_R sz) * Rabs (f32_R sz))%R) by (rewrite <- Rabs_mult, Rabs_pos_eq; clear; nra);
      rewrite Hsx2, Hsz2; clear -HR0 HM_nn HM_sq HM_cap Hbsx Hbsz Hax0 Haz0;
      set (ax := Rabs (f32_R sx)) in *; set (az := Rabs (f32_R sz)) in *; clearbody ax az Mx Mz;
      assert (HMx : (Mx <= R0 + 2 / 100)%R) by nra; assert (HMz : (Mz <= R0 + 2 / 100)%R) by nra; nra.
    + (* Tiny `svx1^2 + svz1^2 < 1/100000`: `|svx1|, |svz1| <= 1/300`, `|svx0|, |svz0| <= 1/200`, `oldSpd <= 1/100`! *)
      assert (Hsv1_sm : (Rabs (f32_R svx1) <= 1 / 300 /\ Rabs (f32_R svz1) <= 1 / 300)%R) by (clear -Htiny; split; apply Rabs_le; nra).
      pose proof (Rabs_triang (f32_R svx0 - f32_R svx1) (f32_R svx1)) as Htx; replace (f32_R svx0 - f32_R svx1 + f32_R svx1)%R with (f32_R svx0) in Htx by lra; rewrite Rabs_minus_sym in Htx.
      pose proof (Rabs_triang (f32_R svz0 - f32_R svz1) (f32_R svz1)) as Htz; replace (f32_R svz0 - f32_R svz1 + f32_R svz1)%R with (f32_R svz0) in Htz by lra; rewrite Rabs_minus_sym in Htz.
      assert (Hsv0_sm : (Rabs (f32_R svx0) <= 1 / 200 /\ Rabs (f32_R svz0) <= 1 / 200)%R) by lra.
      assert (Hold_sm : (f32_R oldSpd <= 1 / 100)%R).
      { clear -Hsv0_sm Hs0r Hs0hi Ho_err; set (r0 := R_sqrt.sqrt (f32_R (Float32.add (Float32.mul svx0 svx0) (Float32.mul svz0 svz0)))) in *; pose proof (R_sqrt.sqrt_pos (f32_R (Float32.add (Float32.mul svx0 svx0) (Float32.mul svz0 svz0)))) as Hr0_nn; fold r0 in Hr0_nn;
        assert (Hr0_sq : (r0 * r0 = f32_R (Float32.add (Float32.mul svx0 svx0) (Float32.mul svz0 svz0)))%R) by (apply R_sqrt.sqrt_sqrt; lra);
        pose proof (Rabs_le_inv _ _ (proj1 Hsv0_sm)); pose proof (Rabs_le_inv _ _ (proj2 Hsv0_sm));
        assert (Hr0_hi : (r0 <= 9 / 1000)%R) by (clearbody r0; nra); pose proof (Rabs_le_inv _ _ Ho_err); lra. }
      assert (Hq_sm : (Rabs (f32_R svx1) * f32_R oldSpd / f32_R newSpd <= 1 / 50 /\ Rabs (f32_R svz1) * f32_R oldSpd / f32_R newSpd <= 1 / 50)%R).
      { assert (H21 : (bpow radix2 (-21) = / 2097152)%R) by (unfold bpow, radix2, radix_val; change (Z.pow_pos 2 21) with 2097152; reflexivity).
        destruct (Rle_lt_dec (bpow radix2 (-60)) (Rmax (Rabs (f32_R svx1)) (Rabs (f32_R svz1)))) as [Hnor | Hsub].
        - assert (Hng : ((1 - bpow radix2 (-21)) * Rmax (Rabs (f32_R svx1)) (Rabs (f32_R svz1)) <= f32_R newSpd)%R).
          { unfold Rmax in *; destruct (Rle_dec (Rabs (f32_R svx1)) (Rabs (f32_R svz1))).
            - assert (Hcomm : f32_R (Float32.add (Float32.mul svx1 svx1) (Float32.mul svz1 svz1)) = f32_R (Float32.add (Float32.mul svz1 svz1) (Float32.mul svx1 svx1))).
              { destruct (hsp_f32_sq_nonneg svx1 Hfx1 ltac:(lra)) as [Hfx2 Hx2r]; destruct (hsp_f32_sq_nonneg svz1 Hfz1 ltac:(lra)) as [Hfz2 Hz2r].
                pose proof (@Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE (Float32.mul svx1 svx1) (Float32.mul svz1 svz1) Hfx2 Hfz2) as H1;
                pose proof (@Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE (Float32.mul svz1 svz1) (Float32.mul svx1 svx1) Hfz2 Hfx2) as H2;
                rewrite Rplus_comm in H2;
                assert (Hlt : Rlt_bool (Rabs (Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R (Float32.mul svx1 svx1) + f32_R (Float32.mul svz1 svz1)))) (bpow radix2 128) = true)
                  by (apply Rlt_bool_true; pose proof OpUnified0xAInvariant.bpow_radix2_128_gt; pose proof (hsp_f32_round_NE_err_any (f32_R (Float32.mul svx1 svx1) + f32_R (Float32.mul svz1 svz1))%R) as Hne; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Hne; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Hne; rewrite H24, (Rabs_pos_eq (f32_R (Float32.mul svx1 svx1) + f32_R (Float32.mul svz1 svz1))) in Hne by lra; pose proof (Rabs_le_inv _ _ Hne); unfold Rabs; destruct (Rcase_abs _); lra);
                rewrite Hlt in H1, H2; destruct H1 as (E1 & _); destruct H2 as (E2 & _); change (f32_R (Float32.add (Float32.mul svx1 svx1) (Float32.mul svz1 svz1)) = Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R (Float32.mul svx1 svx1) + f32_R (Float32.mul svz1 svz1))) in E1; change (f32_R (Float32.add (Float32.mul svz1 svz1) (Float32.mul svx1 svx1)) = Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R (Float32.mul svx1 svx1) + f32_R (Float32.mul svz1 svz1))) in E2; congruence. }
              eapply hsp_f32_norm_ge_comp_normal; [exact Hfz1 | exact Hfx1 | exact Hfn | lra | lra | rewrite Hn_eq, Hcomm; reflexivity].
            - eapply hsp_f32_norm_ge_comp_normal; [exact Hfx1 | exact Hfz1 | exact Hfn | lra | lra | exact Hn_eq]. }
          pose proof (Rmax_l (Rabs (f32_R svx1)) (Rabs (f32_R svz1))) as Hml; pose proof (Rmax_r (Rabs (f32_R svx1)) (Rabs (f32_R svz1))) as Hmr;
          pose proof (Rabs_pos (f32_R svx1)) as Hpx; pose proof (Rabs_pos (f32_R svz1)) as Hpz;
          split; apply Rmult_le_reg_r with (r := f32_R newSpd); try exact Hn_pos; unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra;
            [clear -Hng H21 Hml Ho0 Hold_sm Hpx; nra | clear -Hng H21 Hmr Ho0 Hold_sm Hpz; nra].
        - assert (Hx1_60 : (Rabs (f32_R svx1) < bpow radix2 (-60))%R) by (pose proof (Rmax_l (Rabs (f32_R svx1)) (Rabs (f32_R svz1))); lra).
          assert (Hz1_60 : (Rabs (f32_R svz1) < bpow radix2 (-60))%R) by (pose proof (Rmax_r (Rabs (f32_R svx1)) (Rabs (f32_R svz1))); lra).
          assert (H120_60 : (bpow radix2 (-120) <= bpow radix2 (-60))%R) by (apply bpow_le; lia).
          pose proof (bpow_gt_0 radix2 (-60)) as Hb60_0; pose proof (Rabs_pos (f32_R svx0)); pose proof (Rabs_pos (f32_R svz0)); pose proof (Rabs_pos (f32_R svx1)); pose proof (Rabs_pos (f32_R svz1));
          assert (Hx0_58 : (Rabs (f32_R svx0) <= 4 * bpow radix2 (-60))%R) by lra; assert (Hz0_58 : (Rabs (f32_R svz0) <= 4 * bpow radix2 (-60))%R) by lra.
          assert (Hold_55 : (f32_R oldSpd <= bpow radix2 (-55))%R).
          { clear -Hfx0 Hfz0 Hx0_58 Hz0_58 Hs0r Ho_eq Hsv0_sm;
            pose proof (bpow_gt_0 radix2 (-60)) as Hb60; assert (H60_56 : (bpow radix2 (-55) = 32 * bpow radix2 (-60))%R) by (replace (-55) with (5 + -60) by lia; rewrite bpow_plus; assert (H5 : (bpow radix2 5 = 32)%R) by (unfold bpow, radix2, radix_val; compute; lra); rewrite H5; lra).
            assert (Hsq0_b : (f32_R (Float32.add (Float32.mul svx0 svx0) (Float32.mul svz0 svz0)) <= 64 * (bpow radix2 (-60) * bpow radix2 (-60)))%R).
            { assert (Hm1 : forall u, f32_fin u -> (Rabs (f32_R u) <= 4 * bpow radix2 (-60))%R -> (f32_R (Float32.mul u u) <= 32 * (bpow radix2 (-60) * bpow radix2 (-60)))%R).
              { clear -Hb60; intros u Hfu Hu; pose proof (Rabs_le_inv _ _ Hu); pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE u u) as Hbm;
                set (q := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R u * f32_R u)%R) in Hbm;
                assert (Fq : generic_format radix2 (FLT_exp (-149) 24) (bpow radix2 (-115))) by (apply generic_format_bpow; unfold FLT_exp; lia);
                assert (Hb115 : (bpow radix2 (-115) = 32 * (bpow radix2 (-60) * bpow radix2 (-60)))%R) by (rewrite <- bpow_plus; replace (-115) with (5 + (-60 + -60)) by lia; rewrite bpow_plus; assert (H5 : (bpow radix2 5 = 32)%R) by (unfold bpow, radix2, radix_val; compute; lra); rewrite H5; lra);
                assert (Hqle : (0 <= q <= bpow radix2 (-115))%R) by (unfold q; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); split; [apply Generic_fmt.round_ge_generic; [apply FLT_exp_valid; red; lia | simpl; apply valid_rnd_N | apply generic_format_0 | clear; nra] | rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (bpow radix2 (-115)) Fq); apply Generic_fmt.round_le; [apply FLT_exp_valid; red; lia | simpl; apply valid_rnd_N | rewrite Hb115; clear -H; nra]]);
                assert (Hlt : Rlt_bool (Rabs q) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof OpUnified0xAInvariant.bpow_radix2_128_gt; assert (Hb0 : (bpow radix2 (-115) <= 1)%R) by (replace 1%R with (bpow radix2 0) by reflexivity; apply bpow_le; lia); rewrite Rabs_pos_eq by lra; lra);
                rewrite Hlt, Hfu in Hbm; cbn [andb] in Hbm; destruct Hbm as (Heq & _); assert (Hr : f32_R (Float32.mul u u) = q) by exact Heq; rewrite Hr; lra. }
              pose proof (Hm1 svx0 Hfx0 Hx0_58) as Hmx0; pose proof (Hm1 svz0 Hfz0 Hz0_58) as Hmz0;
              destruct (hsp_f32_sq_nonneg svx0 Hfx0 ltac:(lra)) as [Hfx2 Hx2r]; destruct (hsp_f32_sq_nonneg svz0 Hfz0 ltac:(lra)) as [Hfz2 Hz2r];
              pose proof (@Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE (Float32.mul svx0 svx0) (Float32.mul svz0 svz0) Hfx2 Hfz2) as Hbp;
              set (q := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R (Float32.mul svx0 svx0) + f32_R (Float32.mul svz0 svz0))%R) in Hbp;
              assert (Fq : generic_format radix2 (FLT_exp (-149) 24) (bpow radix2 (-114))) by (apply generic_format_bpow; unfold FLT_exp; lia);
              assert (Hb114 : (bpow radix2 (-114) = 64 * (bpow radix2 (-60) * bpow radix2 (-60)))%R) by (rewrite <- bpow_plus; replace (-114) with (6 + (-60 + -60)) by lia; rewrite bpow_plus; assert (H6 : (bpow radix2 6 = 64)%R) by (unfold bpow, radix2, radix_val; compute; lra); rewrite H6; lra);
              assert (Hqle : (0 <= q <= bpow radix2 (-114))%R) by (unfold q; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); split; [apply Generic_fmt.round_ge_generic; [apply FLT_exp_valid; red; lia | simpl; apply valid_rnd_N | apply generic_format_0 | lra] | rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (bpow radix2 (-114)) Fq); apply Generic_fmt.round_le; [apply FLT_exp_valid; red; lia | simpl; apply valid_rnd_N | rewrite Hb114; lra]]);
              assert (Hlt : Rlt_bool (Rabs q) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof OpUnified0xAInvariant.bpow_radix2_128_gt; assert (Hb0 : (bpow radix2 (-114) <= 1)%R) by (replace 1%R with (bpow radix2 0) by reflexivity; apply bpow_le; lia); rewrite Rabs_pos_eq by lra; lra);
              rewrite Hlt in Hbp; destruct Hbp as (Heq & _); assert (Hr : f32_R (Float32.add (Float32.mul svx0 svx0) (Float32.mul svz0 svz0)) = q) by exact Heq; rewrite Hr; lra. }
            rewrite Ho_eq; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24);
            assert (F55 : generic_format radix2 (FLT_exp (-149) 24) (bpow radix2 (-55))) by (apply generic_format_bpow; unfold FLT_exp; lia);
            rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (bpow radix2 (-55)) F55);
            apply Generic_fmt.round_le; [apply FLT_exp_valid; red; lia | simpl; apply valid_rnd_N |];
            replace (bpow radix2 (-55)) with (R_sqrt.sqrt (bpow radix2 (-55) * bpow radix2 (-55))) by (rewrite R_sqrt.sqrt_square; [reflexivity | apply bpow_ge_0]);
            apply R_sqrt.sqrt_le_1; [exact (proj1 Hs0r) | clear; nra | rewrite H60_56; clear -Hsq0_b Hb60; nra]. }
          pose proof (bpow_gt_0 radix2 (-60)) as Hb60; pose proof (bpow_gt_0 radix2 (-55)) as Hb55; pose proof (bpow_gt_0 radix2 (-75)) as Hb75;
          assert (Hp40 : (bpow radix2 (-60) * bpow radix2 (-55) <= / 50 * bpow radix2 (-75))%R)
            by (rewrite <- bpow_plus; replace (bpow radix2 (-60 + -55)) with (bpow radix2 (-40) * bpow radix2 (-75))%R by (rewrite <- bpow_plus; f_equal; lia); assert (H40 : (bpow radix2 (-40) <= / 50)%R) by (eapply Rle_trans with (r2 := bpow radix2 (-10)); [apply bpow_le; lia | unfold bpow, radix2, radix_val; change (Z.pow_pos 2 10) with 1024; lra]); clear -H40 Hb75; nra);
          split; (apply Rmult_le_reg_r with (r := f32_R newSpd); [exact Hn_pos | unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra;
          apply Rle_trans with (r2 := (bpow radix2 (-60) * bpow radix2 (-55))%R); [apply Rmult_le_compat; [apply Rabs_pos | exact Ho0 | lra | exact Hold_55] | eapply Rle_trans; [exact Hp40 | clear -Hn75; nra]]]). }
      destruct (Hdiv1 svx1 (1 / 50)%R Hfx1 Hx1_b ltac:(lra) (proj1 Hq_sm)) as [Hfsx Hbsx]; fold sx in Hfsx, Hbsx;
      destruct (Hdiv1 svz1 (1 / 50)%R Hfz1 Hz1_b ltac:(lra) (proj2 Hq_sm)) as [Hfsz Hbsz]; fold sz in Hfsz, Hbsz;
      repeat match goal with |- _ /\ _ => split end; [exact Hfsx | exact Hfsz |];
      pose proof (Rabs_le_inv _ _ Hbsx) as Hix; pose proof (Rabs_le_inv _ _ Hbsz) as Hiz; clear -HR0 Hix Hiz; nra.
  - intros [Ho_le0 | Hn_le0].
    + pose proof (Hsmall_sv svx0 svz0 oldSpd Hfx0 Hfz0 Hfo Hx0_b Hz0_b Ho_le0 eq_refl Ho_eq) as Hs0.
      assert (Hsv0_sm : (Rabs (f32_R svx0) <= 1 / 100 /\ Rabs (f32_R svz0) <= 1 / 100)%R) by (clear -Hs0; split; apply Rabs_le; nra).
      pose proof (Rabs_triang (f32_R svx1 - f32_R svx0) (f32_R svx0)) as Htx; replace (f32_R svx1 - f32_R svx0 + f32_R svx0)%R with (f32_R svx1) in Htx by lra.
      pose proof (Rabs_triang (f32_R svz1 - f32_R svz0) (f32_R svz0)) as Htz; replace (f32_R svz1 - f32_R svz0 + f32_R svz0)%R with (f32_R svz1) in Htz by lra.
      assert (Hsv1_sm : (Rabs (f32_R svx1) <= 2 / 100 /\ Rabs (f32_R svz1) <= 2 / 100)%R) by lra.
      pose proof (Rabs_le_inv _ _ (proj1 Hsv1_sm)) as Hix; pose proof (Rabs_le_inv _ _ (proj2 Hsv1_sm)) as Hiz; clear -HR0 Hix Hiz; nra.
    + pose proof (Hsmall_sv svx1 svz1 newSpd Hfx1 Hfz1 Hfn ltac:(lra) ltac:(lra) Hn_le0 eq_refl Hn_eq) as Hs1; clear -HR0 Hs1; nra.
Qed.
Local Opaque Float32.add Float32.sub Float32.mul Float32.div.

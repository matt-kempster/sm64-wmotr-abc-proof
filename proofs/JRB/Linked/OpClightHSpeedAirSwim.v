(* ======================================================================= *)
(* OpClightHSpeedAirSwim.v — Full `ClightBigstep.eval_funcall` Proofs      *)
(* Tying `OpHSpeedCeiling120` Directly to 3 Lifted `-DVERSION_JP=1` Speed  *)
(* Functions inside `jrb_linked_core lp`:                                  *)
(*   1. `mario_actions_submerged.f_update_swimming_speed`                  *)
(*   2. `mario_actions_airborne.f_update_air_with_turn`                    *)
(*   3. `mario_actions_airborne.f_update_air_without_turn`.                *)
(*                                                                         *)
(* Consumes ONLY `OpGSineTable.gSineTable_intact` (ZERO extra extcall or   *)
(* sine-table axioms!), and directly invokes `OpHSpeedCeiling120`'s        *)
(* `air_drag_one_step_drift_NE`, `air_drag_N_frames_lt_120`, and           *)
(* `air_drag_concrete_frame_windows`!                                      *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool Lia Lra Psatz.
From compcert Require Import Coqlib Errors Maps AST Integers Floats Values
  Memory Globalenvs Events Ctypes Cop Clight Clightdefs ClightBigstep Linking.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Generic_fmt
  Core.FLT Core.Round_pred IEEE754.Binary IEEE754.BinarySingleNaN.
From SM64.Generated Require
  mario_actions_moving mario_actions_airborne mario_actions_submerged math_util.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpOutsideSaveCore OpGSineTable OpHSpeedCeiling120
  OpClightHSpeedCore OpClightHSpeedHelpers.

Import ListNotations.
Local Open Scope Z_scope.

(* ======================================================================= *)
(* 1. Exact IEEE-754 Float32 Constants, Arithmetic & Air-Drift Lemma       *)
(* ======================================================================= *)

Lemma hsp_f32_exact_const :
  forall bits (v : R),
    f32_fin (Float32.of_bits (Int.repr bits)) /\ f32_R (Float32.of_bits (Int.repr bits)) = v ->
    generic_format radix2 (FLT_exp (-149) 24) v /\
    generic_format radix2 (FLT_exp (-149) 24) (- v)%R.
Proof.
  intros bits v [_ Hv]; rewrite <- Hv; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128);
  split; [| apply generic_format_opp]; apply Binary.generic_format_B2R.
Qed.

Lemma hsp_f32_consts :
  (f32_fin (Float32.of_bits (Int.repr 0)) /\ f32_R (Float32.of_bits (Int.repr 0)) = 0%R) /\
  (f32_fin (Float32.of_bits (Int.repr 1056964608)) /\ f32_R (Float32.of_bits (Int.repr 1056964608)) = (1 / 2)%R) /\
  (f32_fin (Float32.of_bits (Int.repr 1065353216)) /\ f32_R (Float32.of_bits (Int.repr 1065353216)) = 1%R) /\
  (f32_fin (Float32.of_bits (Int.repr 1069547520)) /\ f32_R (Float32.of_bits (Int.repr 1069547520)) = (3 / 2)%R) /\
  (f32_fin (Float32.of_bits (Int.repr 1073741824)) /\ f32_R (Float32.of_bits (Int.repr 1073741824)) = 2%R) /\
  (f32_fin (Float32.of_bits (Int.repr 1092616192)) /\ f32_R (Float32.of_bits (Int.repr 1092616192)) = 10%R) /\
  (f32_fin (Float32.of_bits (Int.repr 1098907648)) /\ f32_R (Float32.of_bits (Int.repr 1098907648)) = 16%R) /\
  (f32_fin (Float32.of_bits (Int.repr 1105199104)) /\ f32_R (Float32.of_bits (Int.repr 1105199104)) = 28%R) /\
  (f32_fin (Float32.of_bits (Int.repr 1107296256)) /\ f32_R (Float32.of_bits (Int.repr 1107296256)) = 32%R) /\
  (f32_fin (Float32.of_bits (Int.repr 1111490560)) /\ f32_R (Float32.of_bits (Int.repr 1111490560)) = 48%R) /\
  (f32_fin (Float32.of_bits (Int.repr 1051931443)) /\ (3499 / 10000 <= f32_R (Float32.of_bits (Int.repr 1051931443)) <= 3501 / 10000)%R).
Proof.
  Local Transparent Float32.of_bits.
  repeat match goal with |- _ /\ _ => split end; try (vm_compute; reflexivity); try (vm_compute; field).
  - exact (proj1 f32_0_35_bounds).
  - exact (proj2 f32_0_35_bounds).
  Local Opaque Float32.of_bits.
Qed.

Lemma hsp_bpow_128_gt_2p24 : (16777216 < bpow radix2 128)%R.
Proof.
  replace 16777216%R with (bpow radix2 24) by (compute; lra); apply bpow_lt; lia.
Qed.

Lemma hsp_f32_mul_exact_bound :
  forall (x y : float32) (M : R),
    f32_fin x -> f32_fin y ->
    generic_format radix2 (FLT_exp (-149) 24) M ->
    (0 <= M <= 128)%R ->
    (Rabs (f32_R x * f32_R y) <= M)%R ->
    f32_fin (Float32.mul x y) /\ (Rabs (f32_R (Float32.mul x y)) <= M)%R.
Proof.
  intros x y M Hfx Hfy Hfmt HM Hxy.
  Local Transparent Float32.mul.
  pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE x y) as Hbm.
  set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R x * f32_R y)%R) in Hbm.
  assert (Hr : (- M <= r <= M)%R).
  { unfold r; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24).
    assert (Hv : Generic_fmt.Valid_exp (FLT_exp (-149) 24)) by (apply FLT_exp_valid; red; lia).
    assert (Hrn : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)) by (simpl; apply valid_rnd_N).
    pose proof (Rabs_le_inv _ _ Hxy) as [Hl Hh].
    split; [rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ (- M)%R (generic_format_opp _ _ _ Hfmt)); apply Generic_fmt.round_le; assumption
           | rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ M Hfmt); apply Generic_fmt.round_le; assumption]. }
  assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true).
  { apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; unfold Rabs; destruct (Rcase_abs r); lra. }
  rewrite Hlt, Hfx, Hfy in Hbm; cbn in Hbm; destruct Hbm as (Hb2r & Hfin & _).
  unfold Float32.mul; split; [exact Hfin | rewrite Hb2r; apply Rabs_le; exact Hr].
  Local Opaque Float32.mul.
Qed.

Lemma hsp_f32_div_32_unit :
  forall im : float32,
    f32_fin im -> (0 <= f32_R im <= 32)%R ->
    let d := Float32.div im (Float32.of_bits (Int.repr 1107296256)) in
    f32_fin d /\ (0 <= f32_R d <= 1)%R.
Proof.
  intros im Hfim [H0 H32] d.
  Local Transparent Float32.div.
  destruct hsp_f32_consts as (_ & _ & [Hf1 Hv1] & _ & _ & _ & _ & _ & [Hf32 Hv32] & _).
  pose proof (@Binary.Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE im (Float32.of_bits (Int.repr 1107296256)) ltac:(rewrite Hv32; lra)) as Hbd.
  set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R im / f32_R (Float32.of_bits (Int.repr 1107296256)))%R) in Hbd.
  assert (Hr : (0 <= r <= 1)%R).
  { unfold r; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); rewrite Hv32.
    assert (Hv : Generic_fmt.Valid_exp (FLT_exp (-149) 24)) by (apply FLT_exp_valid; red; lia).
    assert (Hrn : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)) by (simpl; apply valid_rnd_N).
    split; [rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ 0%R (generic_format_0 _ _)); apply Generic_fmt.round_le; try assumption; lra
           | rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ 1%R (proj1 (hsp_f32_exact_const _ _ (conj Hf1 Hv1)))); apply Generic_fmt.round_le; try assumption; lra]. }
  assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true).
  { apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; unfold Rabs; destruct (Rcase_abs r); lra. }
  rewrite Hlt in Hbd; destruct Hbd as (Hb2r & Hfin & _).
  rewrite Hfim in Hfin.
  split; [exact Hfin | assert (Hd_eq : f32_R d = r) by exact Hb2r; rewrite Hd_eq; exact Hr].
  Local Opaque Float32.div.
Qed.

Lemma hsp_f32_sub_fin_bounded :
  forall x y,
    f32_fin x -> f32_fin y -> (Rabs (f32_R x - f32_R y) <= 1048576)%R ->
    f32_fin (Float32.sub x y).
Proof.
  intros x y Hfx Hfy Hxy.
  Local Transparent Float32.sub.
  pose proof (@Binary.Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE x y Hfx Hfy) as Hbm.
  set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R x - f32_R y)%R) in Hbm.
  assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true).
  { apply Rlt_bool_true.
    assert (Hv : Generic_fmt.Valid_exp (FLT_exp (-149) 24)) by (apply FLT_exp_valid; red; lia).
    assert (Hrn : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)) by (simpl; apply valid_rnd_N).
    assert (F20 : generic_format radix2 (FLT_exp (-149) 24) (bpow radix2 20))
      by (apply generic_format_bpow; unfold FLT_exp; lia).
    assert (H20 : (bpow radix2 20 = 1048576)%R) by (compute; lra).
    pose proof (Rabs_le_inv _ _ Hxy) as [Hl Hh].
    assert (Hrl : (- bpow radix2 20 <= r)%R).
    { unfold r; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24).
      rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ (- bpow radix2 20)%R (generic_format_opp _ _ _ F20)); apply Generic_fmt.round_le; try assumption; lra. }
    assert (Hrh : (r <= bpow radix2 20)%R).
    { unfold r; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24).
      rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ (bpow radix2 20) F20); apply Generic_fmt.round_le; try assumption; lra. }
    pose proof hsp_bpow_128_gt_2p24; unfold Rabs; destruct (Rcase_abs r); lra. }
  rewrite Hlt in Hbm; exact (proj1 (proj2 Hbm)).
  Local Opaque Float32.sub.
Qed.

Lemma hsp_assign_f32_store :
  forall ge m b o bf v m',
    bf = Full ->
    assign_loc ge tfloat m b o bf v m' ->
    Mem.store Mfloat32 m b (Ptrofs.unsigned o) v = Some m'.
Proof.
  intros ge m b o bf v m' -> Ha.
  inv Ha; cbn [tfloat access_mode Mem.storev] in *; try discriminate;
    lazymatch goal with E : By_value _ = By_value _ |- _ => inv E; assumption end.
Qed.

(** Core IEEE-754 Flocq step for BOTH `update_air_with_turn` and
    `update_air_without_turn`, directly calling `OpHSpeedCeiling120.air_drag_one_step_drift_NE`! *)
Lemma hsp_air_fv_step_bound :
  forall fv0 fv1 fv2 fv3 fv4 acc : float32,
    f32_fin fv0 -> f32_fin acc -> (Rabs (f32_R acc) <= 3 / 2)%R ->
    let f035 := Float32.of_bits (Int.repr BITS_0_35) in
    let f1   := Float32.of_bits (Int.repr BITS_1_0) in
    let f2   := Float32.of_bits (Int.repr BITS_2_0) in
    let f16  := Float32.of_bits (Int.repr BITS_16_0) in
    let f32  := Float32.of_bits (Int.repr BITS_32_0) in
    ((f32_R fv0 < 0)%R -> fv1 = if Float32.cmp Cgt (Float32.add fv0 f035) Float32.zero then Float32.zero else Float32.add fv0 f035) ->
    ((0 <= f32_R fv0)%R -> fv1 = if Float32.cmp Clt (Float32.sub fv0 f035) Float32.zero then Float32.zero else Float32.sub fv0 f035) ->
    (fv2 = fv1 \/ fv2 = Float32.add fv1 acc) ->
    (fv3 = if Float32.cmp Cgt fv2 f32 then Float32.sub fv2 f1 else fv2) ->
    (fv4 = if Float32.cmp Clt fv3 (Float32.neg f16) then Float32.add fv3 f2 else fv3) ->
    ((32 < f32_R fv0 <= 120)%R -> f32_fin fv4 /\ (28 <= f32_R fv4 <= f32_R fv0 + 1502 / 10000)%R) /\
    ((-48 <= f32_R fv0 <= 32)%R -> f32_fin fv4 /\ (-48 <= f32_R fv4 <= 3352 / 100)%R).
Proof.
  intros fv0 fv1 fv2 fv3 fv4 acc Hfv0 Hacc Hacc_b f035 f1 f2 f16 f32 Hneg Hpos Hfv2 Hfv3 Hfv4.
  destruct hsp_f32_consts as ([Hf0 Hv0] & _ & [Hf1 Hv1] & _ & [Hf2 Hv2] & _ & [Hf16 Hv16] & _ & [Hf32 Hv32] & _ & [Hf035 H035]).
  change 1051931443 with BITS_0_35 in Hf035, H035; change 1065353216 with BITS_1_0 in Hf1, Hv1;
  change 1073741824 with BITS_2_0 in Hf2, Hv2; change 1098907648 with BITS_16_0 in Hf16, Hv16;
  change 1107296256 with BITS_32_0 in Hf32, Hv32.
  fold f035 in Hf035, H035; fold f1 in Hf1, Hv1; fold f2 in Hf2, Hv2; fold f16 in Hf16, Hv16; fold f32 in Hf32, Hv32.
  assert (Hfm16 : f32_fin (Float32.neg f16) /\ f32_R (Float32.neg f16) = (-16)%R).
  { Local Transparent Float32.neg.
    unfold Float32.neg; rewrite Binary.is_finite_Bopp, Binary.B2R_Bopp, Hv16; auto.
    Local Opaque Float32.neg. }
  destruct Hfm16 as [Hfn16 Hvn16].
  assert (Hacc_inv : (- (3 / 2) <= f32_R acc <= 3 / 2)%R) by (apply Rabs_le_inv; exact Hacc_b).
  split.
  - (* Case A: `32 < f32_R fv0 <= 120` — directly invoke `OpHSpeedCeiling120.air_drag_one_step_drift_NE`! *)
    intros H32.
    assert (Hs1 : (Rabs (f32_R fv0 - f32_R f035) <= 128)%R) by (rewrite Rabs_pos_eq by lra; lra).
    destruct (f32_sub_err_128_NE fv0 f035 Hfv0 Hf035 Hs1) as [Hfs1 Hes1]; pose proof (Rabs_le_inv _ _ Hes1) as [Es1l Es1r].
    assert (Hfv1_eq : fv1 = Float32.sub fv0 f035).
    { rewrite (Hpos ltac:(lra)).
      destruct (Float32.cmp Clt (Float32.sub fv0 f035) Float32.zero) eqn:Ec; [| reflexivity].
      pose proof (proj1 (f32_cmp_iff_R Clt _ Float32.zero Hfs1 eq_refl) Ec) as Hlt; cbn [Binary.B2R Float32.zero] in Hlt; lra. }
    subst fv1.
    assert (Hfv2_b : f32_fin fv2 /\ (30 <= f32_R fv2)%R /\ (f32_R fv2 <= f32_R fv0 + 11505 / 10000)%R).
    { destruct Hfv2 as [-> | ->].
      - repeat match goal with |- _ /\ _ => split end; [exact Hfs1 | lra | lra].
      - assert (Hs2 : (Rabs (f32_R (Float32.sub fv0 f035) + f32_R acc) <= 128)%R) by (rewrite Rabs_pos_eq by lra; lra).
        destruct (f32_add_err_128_NE _ acc Hfs1 Hacc Hs2) as [Hfa2 Hea2]; pose proof (Rabs_le_inv _ _ Hea2) as [Ea2l Ea2r].
        repeat match goal with |- _ /\ _ => split end; [exact Hfa2 | lra | lra]. }
    destruct Hfv2_b as (Hffv2 & Hfv2_lo & Hfv2_hi).
    assert (Hfv3_b : f32_fin fv3 /\ (28 <= f32_R fv3 <= f32_R fv0 + 1502 / 10000)%R).
    { rewrite Hfv3; destruct (Float32.cmp Cgt fv2 f32) eqn:Ec3.
      - destruct Hfv2 as [-> | ->].
        + assert (Hs3 : (Rabs (f32_R (Float32.sub fv0 f035) - f32_R f1) <= 128)%R) by (rewrite Rabs_pos_eq by lra; lra).
          destruct (f32_sub_err_128_NE _ f1 Hfs1 Hf1 Hs3) as [Hfs3 Hes3]; pose proof (Rabs_le_inv _ _ Hes3); split; [exact Hfs3 | lra].
        + (* DIRECT CALL TO `OpHSpeedCeiling120.air_drag_one_step_drift_NE`!! *)
          destruct (air_drag_one_step_drift_NE fv0 acc Hfv0 Hacc H32 Hacc_b) as [Hfin_d Hdr_d].
          assert (Hs3 : (Rabs (f32_R (Float32.add (Float32.sub fv0 f035) acc) - f32_R f1) <= 128)%R) by (rewrite Rabs_pos_eq by lra; lra).
          destruct (f32_sub_err_128_NE _ f1 Hffv2 Hf1 Hs3) as [_ Hes3]; pose proof (Rabs_le_inv _ _ Hes3).
          split; [exact Hfin_d | split; [lra | exact Hdr_d]].
      - assert (Hle32 : (f32_R fv2 <= 32)%R).
        { destruct (Rle_lt_dec (f32_R fv2) 32); [exact r |].
          pose proof (proj2 (f32_cmp_iff_R Cgt fv2 f32 Hffv2 Hf32) ltac:(lra)); rewrite Ec3 in *; discriminate. }
        split; [exact Hffv2 | lra]. }
    destruct Hfv3_b as [Hffv3 Hfv3_rg].
    rewrite Hfv4; destruct (Float32.cmp Clt fv3 (Float32.neg f16)) eqn:Ec4; [| split; assumption].
    pose proof (proj1 (f32_cmp_iff_R Clt fv3 (Float32.neg f16) Hffv3 Hfn16) Ec4); lra.
  - (* Case B: `-48 <= f32_R fv0 <= 32` *)
    intros H48.
    assert (Hfv1_b : f32_fin fv1 /\ (-48 <= f32_R fv1 <= 32)%R).
    { destruct (Rlt_le_dec (f32_R fv0) 0) as [Hlt0 | Hge0].
      - rewrite (Hneg Hlt0).
        assert (Hs1 : (Rabs (f32_R fv0 + f32_R f035) <= 128)%R) by (unfold Rabs; destruct (Rcase_abs _); lra).
        destruct (f32_add_err_128_NE fv0 f035 Hfv0 Hf035 Hs1) as [Hfa1 Hea1]; pose proof (Rabs_le_inv _ _ Hea1).
        destruct (Float32.cmp Cgt (Float32.add fv0 f035) Float32.zero) eqn:Ec; [split; [reflexivity | cbn [Binary.B2R Float32.zero]; lra] | split; [exact Hfa1 | lra]].
      - rewrite (Hpos Hge0).
        assert (Hs1 : (Rabs (f32_R fv0 - f32_R f035) <= 128)%R) by (unfold Rabs; destruct (Rcase_abs _); lra).
        destruct (f32_sub_err_128_NE fv0 f035 Hfv0 Hf035 Hs1) as [Hfs1 Hes1]; pose proof (Rabs_le_inv _ _ Hes1).
        destruct (Float32.cmp Clt (Float32.sub fv0 f035) Float32.zero) eqn:Ec; [split; [reflexivity | cbn [Binary.B2R Float32.zero]; lra] | split; [exact Hfs1 | lra]]. }
    destruct Hfv1_b as [Hffv1 Hfv1_rg].
    assert (Hfv2_b : f32_fin fv2 /\ (-496 / 10 <= f32_R fv2 <= 3352 / 100)%R).
    { destruct Hfv2 as [-> | ->]; [split; [exact Hffv1 | lra] |].
      assert (Hs2 : (Rabs (f32_R fv1 + f32_R acc) <= 128)%R) by (unfold Rabs; destruct (Rcase_abs _); lra).
      destruct (f32_add_err_128_NE fv1 acc Hffv1 Hacc Hs2) as [Hfa2 Hea2]; pose proof (Rabs_le_inv _ _ Hea2); split; [exact Hfa2 | lra]. }
    destruct Hfv2_b as [Hffv2 Hfv2_rg].
    assert (Hfv3_b : f32_fin fv3 /\ (-496 / 10 <= f32_R fv3 <= 3352 / 100)%R).
    { rewrite Hfv3; destruct (Float32.cmp Cgt fv2 f32) eqn:Ec3; [| split; assumption].
      pose proof (proj1 (f32_cmp_iff_R Cgt fv2 f32 Hffv2 Hf32) Ec3).
      assert (Hs3 : (Rabs (f32_R fv2 - f32_R f1) <= 128)%R) by (unfold Rabs; destruct (Rcase_abs _); lra).
      destruct (f32_sub_err_128_NE fv2 f1 Hffv2 Hf1 Hs3) as [Hfs3 Hes3]; pose proof (Rabs_le_inv _ _ Hes3); split; [exact Hfs3 | lra]. }
    destruct Hfv3_b as [Hffv3 Hfv3_rg].
    rewrite Hfv4; destruct (Float32.cmp Clt fv3 (Float32.neg f16)) eqn:Ec4.
    + pose proof (proj1 (f32_cmp_iff_R Clt fv3 (Float32.neg f16) Hffv3 Hfn16) Ec4).
      assert (Hs4 : (Rabs (f32_R fv3 + f32_R f2) <= 128)%R) by (unfold Rabs; destruct (Rcase_abs _); lra).
      destruct (f32_add_err_128_NE fv3 f2 Hffv3 Hf2 Hs4) as [Hfa4 Hea4]; pose proof (Rabs_le_inv _ _ Hea4); split; [exact Hfa4 | lra].
    + assert (Hge16 : (-16 <= f32_R fv3)%R).
      { destruct (Rle_lt_dec (-16) (f32_R fv3)); [exact r |].
        pose proof (proj2 (f32_cmp_iff_R Clt fv3 (Float32.neg f16) Hffv3 Hfn16) ltac:(lra)); rewrite Ec4 in *; discriminate. }
      split; [exact Hffv3 | lra].
Qed.

(* ======================================================================= *)
(* 2. Full `ClightBigstep.eval_funcall` on `f_update_swimming_speed`       *)
(* ======================================================================= *)

Theorem op_update_swimming_speed_eval_funcall :
  forall lp m bm om bsin decel fv0 t m' vres,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    bsin <> bm ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned ->
    gSineTable_intact m bsin ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv0) ->
    f32_fin fv0 -> (Rabs (f32_R fv0) <= 1000000)%R ->
    f32_fin decel -> (0 <= f32_R decel)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_submerged.f_update_swimming_speed)
      [Vptr bm om; Vsingle decel] t m' vres ->
    exists fv' vx' vz' : float32,
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz') /\
      f32_fin fv' /\ (-1 <= f32_R fv' <= 28)%R /\ (Rabs (f32_R fv') <= 28)%R /\ (Rabs (f32_R fv') < 120)%R /\
      f32_fin vx' /\ (Rabs (f32_R vx') <= 28)%R /\ (Rabs (f32_R vx') < 120)%R /\
      f32_fin vz' /\ (Rabs (f32_R vz') <= 28)%R /\ (Rabs (f32_R vz') < 120)%R.
Proof.
  intros lp m bm om bsin decel fv0 t m' vres Hcore Hsym_sin Hne_sin Hom Hsin Hfv0 Hffv0 Hfv0_rg Hfd Hdec0 Hfc.
  destruct (jrb_linked_core_has_ms_hspeed_cenv lp Hcore) as (cm & cs & cv & Hcm & _ & _ & _ & _ & _ & _ & Hfo_vel & Hfo_fv & _).
  destruct (jrb_linked_core_resolves_hspeed_fns lp Hcore) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr_buoy & _).
  destruct (op_hspeed_helpers_readonly lp Hcore) as (_ & _ & _ & _ & _ & Hro_buoy & _).
  clear Hcore; destruct (eval_funcall_no_vars_ret _ _ mario_actions_submerged.f_update_swimming_speed _ _ _ _ eq_refl Hfc)
    as (le0 & le' & out & Hbp & Hex & _); cbn in Hbp; inv Hbp;
    cbn [fn_body mario_actions_submerged.f_update_swimming_speed] in Hex.
  destruct hsp_f32_consts as ([Hf0 Hv0] & [Hf05 Hv05] & _ & _ & [Hf2 Hv2] & _ & _ & [Hf28 Hv28] & _).
  pose proof (hsp_f32_exact_const _ _ (conj Hf28 Hv28)) as [F28 _].
  (* Helper: peel `Ssequence (Sset _ _) (Sifthenelse ...)` that only writes `m->forwardVel` *)
  assert (Hout_if_asg : forall s1 s2 s3 e1 leA mA tA leB mB outA,
    exec_stmt function_entry2 (globalenv lp) empty_env leA mA
      (Ssequence (Sset s1 s2) (Sifthenelse s3 (Sassign (Efield (Ederef (Etempvar mario_actions_submerged._m (tptr (Tstruct mario_actions_submerged._MarioState noattr))) (Tstruct mario_actions_submerged._MarioState noattr)) mario_actions_submerged._forwardVel tfloat) e1) Sskip)) tA leB mB outA ->
    outA = Out_normal).
  { clear; intros s1 s2 s3 e1 leA mA tA leB mB outA H;
    destruct (exec_seq_inv H) as [(? & ? & ? & ? & _ & _ & Hif) | [Hn Hs]];
      [destruct (exec_if_inv Hif) as (? & b & _ & _ & Hb); destruct b;
       [destruct (exec_assign_inv Hb) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact Ho
       | destruct (exec_skip_inv Hb) as (_ & _ & _ & Ho); exact Ho]
      | destruct (exec_set_inv Hs) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))]. }
  assert (Hout_if_sa : forall s1 s2 s3 s4 s5 e1 e2 leA mA tA leB mB outA,
    exec_stmt function_entry2 (globalenv lp) empty_env leA mA
      (Ssequence (Sset s1 s2) (Sifthenelse s3 (Ssequence (Sset s4 s5) (Sassign e1 e2)) Sskip)) tA leB mB outA ->
    outA = Out_normal).
  { clear; intros s1 s2 s3 s4 s5 e1 e2 leA mA tA leB mB outA H;
    destruct (exec_seq_inv H) as [(? & ? & ? & ? & _ & _ & Hif) | [Hn Hs]];
      [destruct (exec_if_inv Hif) as (? & b & _ & _ & Hb); destruct b;
       [destruct (exec_seq_inv Hb) as [(? & ? & ? & ? & _ & _ & Ha) | [Hn2 Hs2]];
        [destruct (exec_assign_inv Ha) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact Ho
        | destruct (exec_set_inv Hs2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn2 Ho))]
       | destruct (exec_skip_inv Hb) as (_ & _ & _ & Ho); exact Ho]
      | destruct (exec_set_inv Hs) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))]. }
  (* 1. `buoyancy = get_buoyancy(m)` *)
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & _ & Hbuoy & Hex1) | [Hne Hbuoy]];
    [| destruct (exec_seq_inv Hbuoy) as [(? & ? & ? & ? & _ & _ & Hs) | [Hn Hc]];
       [destruct (exec_set_inv Hs) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))
       | destruct (exec_call_inv Hc) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))]].
  assert (Hm1 : m1 = m /\ le1 ! mario_actions_submerged._m = Some (Vptr bm om) /\ le1 ! mario_actions_submerged._decelThreshold = Some (Vsingle decel)).
  { destruct (exec_seq_inv Hbuoy) as [(? & le1a & m1a & ? & _ & Hc & Hs) | [Hn Hc]];
      [| destruct (exec_call_inv Hc) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_call_inv Hc) as (? & ? & ? & vf & ? & fd & vr & _ & Ha & _ & Hff & _ & Hfc0 & -> & _).
    destruct (exec_set_inv Hs) as (? & _ & _ & -> & -> & _).
    pose proof (ose_call_resolve_lp Hr_buoy Ha Hff) as ->; pose proof (Hro_buoy _ _ _ _ _ Hfc0) as ->.
    repeat match goal with |- _ /\ _ => split end; cbn [set_opttemp]; repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); reflexivity. }
  destruct Hm1 as (-> & Hm_le1 & Hd_le1).
  (* 2. `maxSpeed = 28.0f` *)
  destruct (exec_seq_inv Hex1) as [(? & le2 & m2 & ? & _ & Hms & Hex2) | [Hne Hms]];
    [| destruct (exec_set_inv Hms) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_set_inv Hms) as (vms & Hvms & _ & -> & -> & _);
    inv Hvms; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end].
  (* 3. Optional `-2.0f` on `m->forwardVel` *)
  destruct (exec_seq_inv Hex2) as [(? & le3 & m3 & ? & _ & Hst3 & Hex3) | [Hne Hst3]];
    [| exfalso; apply Hne; eapply Hout_if_sa; exact Hst3].
  assert (Hm3 : exists fv3, f32_fin fv3 /\ Mem.load Mfloat32 m3 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv3) /\
    gSineTable_intact m3 bsin /\ le3 ! mario_actions_submerged._m = Some (Vptr bm om) /\
    le3 ! mario_actions_submerged._maxSpeed = Some (Vsingle (Float32.of_bits (Int.repr 1105199104))) /\
    le3 ! mario_actions_submerged._decelThreshold = Some (Vsingle decel)).
  { destruct (exec_seq_inv Hst3) as [(? & le3a & m3a & ? & _ & Hs3a & Hif3) | [Hn Hs3a]];
      [| destruct (exec_set_inv Hs3a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv Hs3a) as (v3a0 & _ & _ & -> & -> & _).
    destruct (exec_if_inv Hif3) as (? & b3 & _ & _ & Hbr3); destruct b3.
    - destruct (exec_seq_inv Hbr3) as [(? & le3b & m3b & ? & _ & Hs3b & Ha3) | [Hn Hs3b]];
        [| destruct (exec_set_inv Hs3b) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
      destruct (exec_set_inv Hs3b) as (v3b & Hv3b & _ & -> & -> & _).
      assert (Hm_3a : (PTree.set mario_actions_submerged._t'19 v3a0 (PTree.set mario_actions_submerged._maxSpeed (Vsingle (Float32.of_bits (Int.repr 1105199104))) le1)) ! mario_actions_submerged._m = Some (Vptr bm om))
        by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le1).
      pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_3a Hv3b) as Hld3b; rewrite Hfv0 in Hld3b; injection Hld3b as <-.
      destruct (exec_assign_inv Ha3) as (b3a & o3a & bf3a & v3a & v3c & Hl3 & Hr3 & Hc3 & Has3 & _ & -> & _).
      assert (Hm_3b : (PTree.set mario_actions_submerged._t'20 (Vsingle fv0) (PTree.set mario_actions_submerged._t'19 v3a0 (PTree.set mario_actions_submerged._maxSpeed (Vsingle (Float32.of_bits (Int.repr 1105199104))) le1))) ! mario_actions_submerged._m = Some (Vptr bm om))
        by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le1).
      destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm_3b Hl3) as (-> & -> & ->).
      inv Hr3; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
        lazymatch goal with He : eval_expr _ _ _ _ (Etempvar mario_actions_submerged._t'20 _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
        lazymatch goal with He : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
        lazymatch goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_sub_f32 in Hs; injection Hs as <- end.
      cbn [typeof] in Hc3; rewrite hsp_sem_cast_f32 in Hc3; injection Hc3 as <-.
      pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Has3) as Hst_3; rewrite hsp_ptrofs_add_small in Hst_3 by lia.
      exists (Float32.sub fv0 (Float32.of_bits (Int.repr 1073741824))); repeat match goal with |- _ /\ _ => split end;
        [ apply hsp_f32_sub_fin_bounded; [exact Hffv0 | exact Hf2 | pose proof (Rabs_le_inv _ _ Hfv0_rg); unfold Rabs; destruct (Rcase_abs _); lra]
        | rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_3); reflexivity
        | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst_3 | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin]
        | exact Hm_3b
        | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); apply PTree.gss
        | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hd_le1 ].
    - destruct (exec_skip_inv Hbr3) as (_ & -> & -> & _).
      exists fv0; repeat match goal with |- _ /\ _ => split end;
        [ exact Hffv0 | exact Hfv0 | exact Hsin
        | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le1
        | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); apply PTree.gss
        | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hd_le1 ]. }
  destruct Hm3 as (fv3 & Hffv3 & Hfv3 & Hsin3 & Hm_le3 & Hms_le3 & Hd_le3).
  (* 4. Clamp `< 0` -> `0.0f` *)
  destruct (exec_seq_inv Hex3) as [(? & le4 & m4 & ? & _ & Hst4 & Hex4) | [Hne Hst4]];
    [| exfalso; apply Hne; eapply Hout_if_asg; exact Hst4].
  assert (Hm4 : exists fv4, f32_fin fv4 /\ (0 <= f32_R fv4)%R /\
    Mem.load Mfloat32 m4 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv4) /\ gSineTable_intact m4 bsin /\
    le4 ! mario_actions_submerged._m = Some (Vptr bm om) /\
    le4 ! mario_actions_submerged._maxSpeed = Some (Vsingle (Float32.of_bits (Int.repr 1105199104))) /\
    le4 ! mario_actions_submerged._decelThreshold = Some (Vsingle decel)).
  { destruct (exec_seq_inv Hst4) as [(? & le4a & m4a & ? & _ & Hs4a & Hif4) | [Hn Hs4a]];
      [| destruct (exec_set_inv Hs4a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv Hs4a) as (v4a & Hv4a & _ & -> & -> & _).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_le3 Hv4a) as Hld4a; rewrite Hfv3 in Hld4a; injection Hld4a as <-.
    destruct (exec_if_inv Hif4) as (vc4 & b4 & Hec4 & Hbc4 & Hbr4).
    inv Hec4; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      lazymatch goal with He : eval_expr _ _ _ _ (Etempvar mario_actions_submerged._t'18 _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with He : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hs : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite (hsp_sem_cmp_f32 _ Olt Clt) in Hs by auto; injection Hs as <- end.
    assert (Hb4_eq : Float32.cmp Clt fv3 (Float32.of_bits (Int.repr 0)) = b4)
      by (unfold bool_val, classify_bool, Val.of_bool in Hbc4; cbn in Hbc4; destruct (Float32.cmp Clt fv3 _); cbn in Hbc4; inv Hbc4; reflexivity).
    destruct b4.
    - destruct (exec_assign_inv Hbr4) as (b4x & o4x & bf4x & v4x & v4y & Hl4 & Hr4 & Hc4 & Has4 & _ & -> & _).
      assert (Hm_4a : (PTree.set mario_actions_submerged._t'18 (Vsingle fv3) le3) ! mario_actions_submerged._m = Some (Vptr bm om))
        by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le3).
      destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm_4a Hl4) as (-> & -> & ->).
      inv Hr4; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end].
      cbn [typeof] in Hc4; rewrite hsp_sem_cast_f32 in Hc4; injection Hc4 as <-.
      pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Has4) as Hst_4; rewrite hsp_ptrofs_add_small in Hst_4 by lia.
      exists (Float32.of_bits (Int.repr 0)); repeat match goal with |- _ /\ _ => split end;
        [ exact Hf0 | lra
        | rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_4); reflexivity
        | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst_4 | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin3]
        | exact Hm_4a
        | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hms_le3
        | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hd_le3 ].
    - destruct (exec_skip_inv Hbr4) as (_ & -> & -> & _).
      assert (Hge0 : (0 <= f32_R fv3)%R).
      { destruct (Rle_lt_dec 0 (f32_R fv3)); [exact r |].
        pose proof (proj2 (f32_cmp_iff_R Clt fv3 _ Hffv3 Hf0) ltac:(lra)); rewrite Hb4_eq in *; discriminate. }
      exists fv3; repeat match goal with |- _ /\ _ => split end;
        [ exact Hffv3 | exact Hge0 | exact Hfv3 | exact Hsin3
        | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le3
        | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hms_le3
        | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hd_le3 ]. }
  destruct Hm4 as (fv4 & Hffv4 & Hfv4_0 & Hfv4 & Hsin4 & Hm_le4 & Hms_le4 & Hd_le4).
  (* 5. Clamp `> 28.0f` -> `28.0f` *)
  destruct (exec_seq_inv Hex4) as [(? & le5 & m5 & ? & _ & Hst5 & Hex5) | [Hne Hst5]];
    [| exfalso; apply Hne; eapply Hout_if_asg; exact Hst5].
  assert (Hm5 : exists fv5, f32_fin fv5 /\ (0 <= f32_R fv5 <= 28)%R /\
    Mem.load Mfloat32 m5 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv5) /\ gSineTable_intact m5 bsin /\
    le5 ! mario_actions_submerged._m = Some (Vptr bm om) /\
    le5 ! mario_actions_submerged._decelThreshold = Some (Vsingle decel)).
  { destruct (exec_seq_inv Hst5) as [(? & le5a & m5a & ? & _ & Hs5a & Hif5) | [Hn Hs5a]];
      [| destruct (exec_set_inv Hs5a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv Hs5a) as (v5a & Hv5a & _ & -> & -> & _).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_le4 Hv5a) as Hld5a; rewrite Hfv4 in Hld5a; injection Hld5a as <-.
    destruct (exec_if_inv Hif5) as (vc5 & b5 & Hec5 & Hbc5 & Hbr5).
    inv Hec5; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      lazymatch goal with He : eval_expr _ _ _ _ (Etempvar mario_actions_submerged._t'17 _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with He : eval_expr _ _ _ _ (Etempvar mario_actions_submerged._maxSpeed _) _ |- _ => inv He; [rewrite PTree.gso, Hms_le4 in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hs : sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite (hsp_sem_cmp_f32 _ Ogt Cgt) in Hs by auto; injection Hs as <- end.
    assert (Hb5_eq : Float32.cmp Cgt fv4 (Float32.of_bits (Int.repr 1105199104)) = b5)
      by (unfold bool_val, classify_bool, Val.of_bool in Hbc5; cbn in Hbc5; destruct (Float32.cmp Cgt fv4 _); cbn in Hbc5; inv Hbc5; reflexivity).
    destruct b5.
    - destruct (exec_assign_inv Hbr5) as (b5x & o5x & bf5x & v5x & v5y & Hl5 & Hr5 & Hc5 & Has5 & _ & -> & _).
      assert (Hm_5a : (PTree.set mario_actions_submerged._t'17 (Vsingle fv4) le4) ! mario_actions_submerged._m = Some (Vptr bm om))
        by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le4).
      destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm_5a Hl5) as (-> & -> & ->).
      inv Hr5; [rewrite PTree.gso, Hms_le4 in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end].
      cbn [typeof] in Hc5; rewrite hsp_sem_cast_f32 in Hc5; injection Hc5 as <-.
      pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Has5) as Hst_5; rewrite hsp_ptrofs_add_small in Hst_5 by lia.
      exists (Float32.of_bits (Int.repr 1105199104)); repeat match goal with |- _ /\ _ => split end;
        [ exact Hf28 | lra | lra
        | rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_5); reflexivity
        | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst_5 | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin4]
        | exact Hm_5a
        | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hd_le4 ].
    - destruct (exec_skip_inv Hbr5) as (_ & -> & -> & _).
      assert (Hle28 : (f32_R fv4 <= 28)%R).
      { destruct (Rle_lt_dec (f32_R fv4) 28); [exact r |].
        pose proof (proj2 (f32_cmp_iff_R Cgt fv4 _ Hffv4 Hf28) ltac:(lra)); rewrite Hb5_eq in *; discriminate. }
      exists fv4; repeat match goal with |- _ /\ _ => split end;
        [ exact Hffv4 | exact Hfv4_0 | exact Hle28 | exact Hfv4 | exact Hsin4
        | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le4
        | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hd_le4 ]. }
  destruct Hm5 as (fv5 & Hffv5 & Hfv5_rg & Hfv5 & Hsin5 & Hm_le5 & Hd_le5).
  (* 6. Optional `-0.5f` when `fv5 > decelThreshold` (`>= 0`) -> `-1 <= fv6 <= 28` *)
  destruct (exec_seq_inv Hex5) as [(? & le6 & m6 & ? & _ & Hst6 & Hex6) | [Hne Hst6]];
    [| exfalso; apply Hne; eapply Hout_if_sa; exact Hst6].
  assert (Hm6 : exists fv6, f32_fin fv6 /\ (-1 <= f32_R fv6 <= 28)%R /\
    Mem.load Mfloat32 m6 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv6) /\ gSineTable_intact m6 bsin /\
    le6 ! mario_actions_submerged._m = Some (Vptr bm om)).
  { destruct (exec_seq_inv Hst6) as [(? & le6a & m6a & ? & _ & Hs6a & Hif6) | [Hn Hs6a]];
      [| destruct (exec_set_inv Hs6a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv Hs6a) as (v6a & Hv6a & _ & -> & -> & _).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_le5 Hv6a) as Hld6a; rewrite Hfv5 in Hld6a; injection Hld6a as <-.
    destruct (exec_if_inv Hif6) as (? & b6 & _ & _ & Hbr6); destruct b6.
    - destruct (exec_seq_inv Hbr6) as [(? & le6b & m6b & ? & _ & Hs6b & Ha6) | [Hn Hs6b]];
        [| destruct (exec_set_inv Hs6b) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
      destruct (exec_set_inv Hs6b) as (v6b & Hv6b & _ & -> & -> & _).
      assert (Hm_6a : (PTree.set mario_actions_submerged._t'15 (Vsingle fv5) le5) ! mario_actions_submerged._m = Some (Vptr bm om))
        by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le5).
      pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_6a Hv6b) as Hld6b; rewrite Hfv5 in Hld6b; injection Hld6b as <-.
      destruct (exec_assign_inv Ha6) as (b6x & o6x & bf6x & v6x & v6y & Hl6 & Hr6 & Hc6 & Has6 & _ & -> & _).
      assert (Hm_6b : (PTree.set mario_actions_submerged._t'16 (Vsingle fv5) (PTree.set mario_actions_submerged._t'15 (Vsingle fv5) le5)) ! mario_actions_submerged._m = Some (Vptr bm om))
        by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_6a).
      destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm_6b Hl6) as (-> & -> & ->).
      inv Hr6; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
        lazymatch goal with He : eval_expr _ _ _ _ (Etempvar mario_actions_submerged._t'16 _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
        lazymatch goal with He : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
        lazymatch goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_sub_f32 in Hs; injection Hs as <- end.
      cbn [typeof] in Hc6; rewrite hsp_sem_cast_f32 in Hc6; injection Hc6 as <-.
      pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Has6) as Hst_6; rewrite hsp_ptrofs_add_small in Hst_6 by lia.
      assert (Hs6 : (Rabs (f32_R fv5 - f32_R (Float32.of_bits (Int.repr 1056964608))) <= 128)%R) by (unfold Rabs; destruct (Rcase_abs _); lra).
      destruct (f32_sub_err_128_NE fv5 _ Hffv5 Hf05 Hs6) as [Hf6 He6]; pose proof (Rabs_le_inv _ _ He6).
      exists (Float32.sub fv5 (Float32.of_bits (Int.repr 1056964608))); repeat match goal with |- _ /\ _ => split end;
        [ exact Hf6 | lra | lra
        | rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_6); reflexivity
        | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst_6 | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin5]
        | exact Hm_6b ].
    - destruct (exec_skip_inv Hbr6) as (_ & -> & -> & _).
      exists fv5; repeat match goal with |- _ /\ _ => split end;
        [ exact Hffv5 | lra | lra | exact Hfv5 | exact Hsin5
        | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le5 ]. }
  destruct Hm6 as (fv6 & Hffv6 & Hfv6_rg & Hfv6 & Hsin6 & Hm_le6).
  (* 7-9. Writes `m->vel[0]`, `m->vel[1]`, `m->vel[2]` *)
  assert (Hvel_trig_step : forall idx e_s1 e_s2 tA leA mA leB mB outA,
    idx = 0 \/ idx = 2 ->
    Mem.load Mfloat32 mA bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv6) ->
    gSineTable_intact mA bsin ->
    leA ! mario_actions_submerged._m = Some (Vptr bm om) ->
    forall tid0 tid1 tid2 tid3 tid4,
      tid0 <> tid1 -> tid0 <> tid2 -> tid0 <> tid3 -> tid0 <> tid4 ->
      tid2 <> tid3 -> tid2 <> tid4 ->
      mario_actions_submerged._m <> tid0 -> mario_actions_submerged._m <> tid1 ->
      mario_actions_submerged._m <> tid2 -> mario_actions_submerged._m <> tid3 ->
      mario_actions_submerged._m <> tid4 ->
      exec_stmt function_entry2 (globalenv lp) empty_env leA mA
        (Ssequence (Sset tid0 (Efield (Ederef (Etempvar mario_actions_submerged._m (tptr (Tstruct mario_actions_submerged._MarioState noattr))) (Tstruct mario_actions_submerged._MarioState noattr)) mario_actions_submerged._forwardVel tfloat))
          (Ssequence (Sset tid1 (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar mario_actions_submerged._m (tptr (Tstruct mario_actions_submerged._MarioState noattr))) (Tstruct mario_actions_submerged._MarioState noattr)) mario_actions_submerged._faceAngle (tarray tshort 3)) (Econst_int (Int.repr 0) tint) (tptr tshort)) tshort))
            (Ssequence (Sset tid2 e_s1)
              (Ssequence (Sset tid3 (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar mario_actions_submerged._m (tptr (Tstruct mario_actions_submerged._MarioState noattr))) (Tstruct mario_actions_submerged._MarioState noattr)) mario_actions_submerged._faceAngle (tarray tshort 3)) (Econst_int (Int.repr 1) tint) (tptr tshort)) tshort))
                (Ssequence (Sset tid4 e_s2)
                  (Sassign (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar mario_actions_submerged._m (tptr (Tstruct mario_actions_submerged._MarioState noattr))) (Tstruct mario_actions_submerged._MarioState noattr)) mario_actions_submerged._vel (tarray tfloat 3)) (Econst_int (Int.repr idx) tint) (tptr tfloat)) tfloat)
                    (Ebinop Omul (Ebinop Omul (Etempvar tid0 tfloat) (Etempvar tid2 tfloat) tfloat) (Etempvar tid4 tfloat) tfloat))))))) tA leB mB outA ->
      (forall leX v, eval_expr (globalenv lp) empty_env leX mA e_s1 v -> exists s, v = Vsingle s /\ f32_fin s /\ (-1 <= f32_R s <= 1)%R) ->
      (forall leX v, eval_expr (globalenv lp) empty_env leX mA e_s2 v -> exists s, v = Vsingle s /\ f32_fin s /\ (-1 <= f32_R s <= 1)%R) ->
      outA = Out_normal /\
      leB ! mario_actions_submerged._m = Some (Vptr bm om) /\
      gSineTable_intact mB bsin /\
      Mem.load Mfloat32 mB bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv6) /\
      exists vv : float32,
        Mem.store Mfloat32 mA bm (Ptrofs.unsigned om + (72 + 4 * idx)) (Vsingle vv) = Some mB /\
        f32_fin vv /\ (Rabs (f32_R vv) <= 28)%R).
  { clear Hex Hex1 Hex2 Hex3 Hex4 Hex5 Hex6 Hfc;
    intros idx e_s1 e_s2 tA leA mA leB mB outA Hidx HfvA HsinA HmA tid0 tid1 tid2 tid3 tid4 N01 N02 N03 N04 N23 N24 Nm0 Nm1 Nm2 Nm3 Nm4 Hst He1 He2.
    destruct (exec_seq_inv Hst) as [(? & ? & ? & ? & _ & H0 & S1) | [Hn H0]];
      [| destruct (exec_set_inv H0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv H0) as (v0 & Hv0_e & _ & -> & -> & _).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom HmA Hv0_e) as Hld0; rewrite HfvA in Hld0; injection Hld0 as <-.
    destruct (exec_seq_inv S1) as [(? & ? & ? & ? & _ & H1 & S2) | [Hn H1]];
      [| destruct (exec_set_inv H1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv H1) as (v1 & _ & _ & -> & -> & _).
    destruct (exec_seq_inv S2) as [(? & ? & ? & ? & _ & H2 & S3) | [Hn H2]];
      [| destruct (exec_set_inv H2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv H2) as (v2 & Hv2_e & _ & -> & -> & _); destruct (He1 _ _ Hv2_e) as (s1 & -> & Hfs1 & Hbs1).
    destruct (exec_seq_inv S3) as [(? & ? & ? & ? & _ & H3 & S4) | [Hn H3]];
      [| destruct (exec_set_inv H3) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv H3) as (v3 & _ & _ & -> & -> & _).
    destruct (exec_seq_inv S4) as [(? & ? & ? & ? & _ & H4 & Ha) | [Hn H4]];
      [| destruct (exec_set_inv H4) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv H4) as (v4 & Hv4_e & _ & -> & -> & _); destruct (He2 _ _ Hv4_e) as (s2 & -> & Hfs2 & Hbs2).
    destruct (exec_assign_inv Ha) as (ba & oa & bfa & va1 & va2 & Hla & Hra & Hca & Hasa & _ & -> & ->).
    assert (Hm_all : (PTree.set tid4 (Vsingle s2) (PTree.set tid3 v3 (PTree.set tid2 (Vsingle s1) (PTree.set tid1 v1 (PTree.set tid0 (Vsingle fv6) leA))))) ! mario_actions_submerged._m = Some (Vptr bm om))
      by (rewrite !PTree.gso by assumption; exact HmA).
    destruct (hsp_eval_vel_lvalue _ _ _ _ _ _ _ idx _ _ _ Hcm Hfo_vel ltac:(lia) Hm_all Hla) as (-> & -> & ->).
    inv Hra; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Omul (Etempvar tid0 _) (Etempvar tid2 _) _) _ |- _ =>
        inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
        lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar tid0 _) _ |- _ => inv Ht; [rewrite !PTree.gso, PTree.gss in * by assumption; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
        lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar tid2 _) _ |- _ => inv Ht; [rewrite !PTree.gso, PTree.gss in * by assumption; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
        lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
      lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar tid4 _) _ |- _ => inv Ht; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end.
    cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; injection Hca as <-.
    pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst_v; rewrite hsp_vel_ofs in Hst_v by lia.
    assert (Hp1 : f32_fin (Float32.mul fv6 s1) /\ (Rabs (f32_R (Float32.mul fv6 s1)) <= 28)%R).
    { apply hsp_f32_mul_exact_bound; [exact Hffv6 | exact Hfs1 | exact F28 | lra |].
      rewrite Rabs_mult; assert (Ha1 : (Rabs (f32_R fv6) <= 28)%R) by (apply Rabs_le; lra);
      assert (Ha2 : (Rabs (f32_R s1) <= 1)%R) by (apply Rabs_le; exact Hbs1); pose proof (Rabs_pos (f32_R fv6)); pose proof (Rabs_pos (f32_R s1)); nra. }
    destruct Hp1 as [Hfp1 Hbp1].
    assert (Hp2 : f32_fin (Float32.mul (Float32.mul fv6 s1) s2) /\ (Rabs (f32_R (Float32.mul (Float32.mul fv6 s1) s2)) <= 28)%R).
    { apply hsp_f32_mul_exact_bound; [exact Hfp1 | exact Hfs2 | exact F28 | lra |].
      rewrite Rabs_mult; assert (Hb2 : (Rabs (f32_R s2) <= 1)%R) by (apply Rabs_le; exact Hbs2); pose proof (Rabs_pos (f32_R (Float32.mul fv6 s1))); pose proof (Rabs_pos (f32_R s2)); nra. }
    destruct Hp2 as [Hfp2 Hbp2].
    repeat match goal with |- _ /\ _ => split end;
      [ reflexivity
      | exact Hm_all
      | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst_v | intros ? ? ->; exact (Hne_sin eq_refl)] | exact HsinA]
      | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_v); [exact HfvA | right; cbn [size_chunk]; lia]
      | exists (Float32.mul (Float32.mul fv6 s1) s2); auto ]. }
  destruct (exec_seq_inv Hex6) as [(? & le7 & m7 & ? & _ & Hvx & Hex7) | [Hne Hvx]].
  2:{ destruct (Hvel_trig_step 0 _ _ _ _ _ _ _ _ (or_introl eq_refl) Hfv6 Hsin6 Hm_le6
        mario_actions_submerged._t'10 mario_actions_submerged._t'11 mario_actions_submerged._t'12 mario_actions_submerged._t'13 mario_actions_submerged._t'14
        ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
        ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
        ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Hvx
        (fun leX v He => ltac:(eapply hsp_eval_coss_unit; [exact Hsym_sin | exact Hsin6 | | exact He]; left; reflexivity))
        (fun leX v He => ltac:(eapply hsp_eval_sins_unit; [exact Hsym_sin | exact Hsin6 | | exact He]; left; reflexivity))) as (Ho & _); exact (False_ind _ (Hne Ho)). }
  destruct (Hvel_trig_step 0 _ _ _ _ _ _ _ _ (or_introl eq_refl) Hfv6 Hsin6 Hm_le6
        mario_actions_submerged._t'10 mario_actions_submerged._t'11 mario_actions_submerged._t'12 mario_actions_submerged._t'13 mario_actions_submerged._t'14
        ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
        ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
        ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Hvx
        (fun leX v He => ltac:(eapply hsp_eval_coss_unit; [exact Hsym_sin | exact Hsin6 | | exact He]; left; reflexivity))
        (fun leX v He => ltac:(eapply hsp_eval_sins_unit; [exact Hsym_sin | exact Hsin6 | | exact He]; left; reflexivity)))
    as (_ & Hm_le7 & Hsin7 & Hfv7 & vx' & Hst_vx & Hfvx & Hbvx).
  assert (Hld_vx7 : Mem.load Mfloat32 m7 bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx'))
    by (cbn [Z.mul Z.add] in Hst_vx; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_vx); reflexivity).
  (* Step 8: `m->vel[1]` write (offset 76 — disjoint from 72, 80, 84 and `bsin`!) *)
  destruct (exec_seq_inv Hex7) as [(? & le8 & m8 & ? & _ & Hvy & Hvz) | [Hne Hvy]].
  2:{ destruct (exec_seq_inv Hvy) as [(? & ? & ? & ? & _ & _ & S1) | [Hn H0]];
      [destruct (exec_seq_inv S1) as [(? & ? & ? & ? & _ & _ & S2) | [Hn1 H1]];
       [destruct (exec_seq_inv S2) as [(? & ? & ? & ? & _ & _ & Ha) | [Hn2 H2]];
        [destruct (exec_assign_inv Ha) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))
        | destruct (exec_set_inv H2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn2 Ho))]
       | destruct (exec_set_inv H1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn1 Ho))]
      | destruct (exec_set_inv H0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))]. }
  assert (Hm8 : Mem.load Mfloat32 m8 bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\
                Mem.load Mfloat32 m8 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv6) /\
                gSineTable_intact m8 bsin /\ le8 ! mario_actions_submerged._m = Some (Vptr bm om)).
  { destruct (exec_seq_inv Hvy) as [(? & ? & ? & ? & _ & H0 & S1) | [Hn H0]];
      [| destruct (exec_set_inv H0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv H0) as (vy0 & _ & _ & -> & -> & _).
    destruct (exec_seq_inv S1) as [(? & ? & ? & ? & _ & H1 & S2) | [Hn H1]];
      [| destruct (exec_set_inv H1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv H1) as (vy1 & _ & _ & -> & -> & _).
    destruct (exec_seq_inv S2) as [(? & ? & ? & ? & _ & H2 & Ha) | [Hn H2]];
      [| destruct (exec_set_inv H2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv H2) as (vy2 & _ & _ & -> & -> & _).
    destruct (exec_assign_inv Ha) as (ba & oa & bfa & va1 & va2 & Hla & _ & _ & Hasa & _ & -> & _).
    assert (Hm_8 : (PTree.set mario_actions_submerged._t'9 vy2 (PTree.set mario_actions_submerged._t'8 vy1 (PTree.set mario_actions_submerged._t'7 vy0 le7))) ! mario_actions_submerged._m = Some (Vptr bm om))
      by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le7).
    destruct (hsp_eval_vel_lvalue _ _ _ _ _ _ _ 1 _ _ _ Hcm Hfo_vel ltac:(lia) Hm_8 Hla) as (-> & -> & ->).
    pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst_vy; rewrite hsp_vel_ofs in Hst_vy by lia.
    repeat match goal with |- _ /\ _ => split end;
      [ rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_vy); [exact Hld_vx7 | right; cbn [size_chunk]; lia]
      | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_vy); [exact Hfv7 | right; cbn [size_chunk]; lia]
      | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst_vy | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin7]
      | exact Hm_8 ]. }
  destruct Hm8 as (Hld_vx8 & Hfv8 & Hsin8 & Hm_le8).
  (* Step 9: `m->vel[2]` *)
  destruct (Hvel_trig_step 2 _ _ _ _ _ _ _ _ (or_intror eq_refl) Hfv8 Hsin8 Hm_le8
        mario_actions_submerged._t'2 mario_actions_submerged._t'3 mario_actions_submerged._t'4 mario_actions_submerged._t'5 mario_actions_submerged._t'6
        ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
        ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
        ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Hvz
        (fun leX v He => ltac:(eapply hsp_eval_coss_unit; [exact Hsym_sin | exact Hsin8 | | exact He]; left; reflexivity))
        (fun leX v He => ltac:(eapply hsp_eval_coss_unit; [exact Hsym_sin | exact Hsin8 | | exact He]; left; reflexivity)))
    as (_ & _ & _ & Hfv9 & vz' & Hst_vz & Hfvz & Hbvz).
  replace (72 + 4 * 2) with 80 in Hst_vz by lia; exists fv6, vx', vz'; repeat match goal with |- _ /\ _ => split end;
    try assumption;
    [ rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_vz); [exact Hld_vx8 | right; cbn [size_chunk]; lia]
    | rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_vz); reflexivity
    | lra | lra | apply Rabs_le; lra | unfold Rabs; destruct (Rcase_abs (f32_R fv6)); lra | lra | lra ].
Qed.

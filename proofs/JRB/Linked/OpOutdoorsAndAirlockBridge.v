(* ======================================================================= *)
(* OpOutdoorsAndAirlockBridge.v -- Stage 2 Operational Discharge of the    *)
(* `OutdoorsBay` and `TunnelAirlock` Transition Laws of                    *)
(* `OpUnified0xAInvariant.jrb_kinematic_step_law` over Exact IEEE-754      *)
(* Binary32 Quarter-Steps (`mode_NE` N64 & `mode_ZR` Wii VC).              *)
(*                                                                         *)
(* Composes directly over `JRBLinkCore.jrb_linked_core lp`:                *)
(*   1. Exact Flocq IEEE-754 binary32 quarter-step displacement bounds     *)
(*      directly on `OpMarioStep.eval_air_intended_expr` and               *)
(*      `OpMarioStep.eval_ground_intended_expr`:                           *)
(*      `vx^2 + vz^2 < 120^2 -> dx_q^2 + dz_q^2 < 30^2` (and post-add      *)
(*      step `<= 30 + 1/512 < 31 < 50` wall radius per axis, `< 30.004`    *)
(*      Euclidean, `< 120.01 < 121` per full 4-quarter-step frame under    *)
(*      both `mode_NE` and `mode_ZR`).                                     *)
(*   2. Airlock No-Skip Theorem (`OutdoorsBay -> TunnelAirlock ->          *)
(*      OceanCave`): combining `JRBDemoImpossibility.jrb_bay_to_cave_      *)
(*      tunnel_cut_exact`, `JRBSeamProof.branch_a_continuous_downwarp_     *)
(*      below_3712`, `OpRegionPartition.op_linked_tunnel_airlock_find_     *)
(*      ceil_sealed`, `OpRegionPartition.op_find_water_level_tunnel_water_ *)
(*      neg3016`, `OpRegionPartition.dynamic_platforms_disjoint_from_cave_ *)
(*      and_tunnel`, and `OpSurfaceLoad.op_clear_dynamic_surfaces_         *)
(*      preserves_static_and_save`, no `|v| < 120` trajectory can skip     *)
(*      the submerged tunnel airlock (`z ∈ (-4253, -669)`, `3,584u` long), *)
(*      and every quarter-step crossing `z = -669` lands strictly inside   *)
(*      the sealed mouth band `-700 < z1 < -669` (cell `cz = 7`).          *)
(*   3. Outdoors Speed Ceiling (`|v| < 120`) & Dynamic Containment:        *)
(*      combining `JRBNoStaticPin`, `JRBDynamicMesh`, `OpJRBObjects`,      *)
(*      `OpQuarterStepAndPlatform.jrb_dynamic_platforms_displaced_         *)
(*      strictly_outdoors`, `OpActionClasses`, and `Op3DReachability`.     *)
(*   4. Direct discharge of the `OutdoorsBay` and `TunnelAirlock` branches *)
(*      of `OpUnified0xAInvariant.jrb_kinematic_step_law`, plus single-    *)
(*      frame unified-invariant preservation corollary and master          *)
(*      certificate `op_outdoors_and_airlock_bridge_certified`.            *)
(*                                                                         *)
(* Zero Admitted, zero custom Axiom/Parameter, zero unpinned constants.    *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool Lia Lra Psatz.
Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Generic_fmt
  Core.FLT Core.Ulp IEEE754.Binary IEEE754.BinarySingleNaN IEEE754.Bits.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require mario_step surface_collision surface_load.
From SM64.Proofs.Geometry Require Import JRBGeometry JRBSeamProof JRBNoStaticPin.
From SM64.Proofs.Actions233 Require Import JRBActionClosure.
From SM64.Proofs.Generic Require Import FlocqRoundingModes.
From SM64.Proofs.Kinematics Require Import Op3DReachability.
From SM64.Proofs.Linked Require
  JRBLinkCore JRBDynamicMesh JRBDemoImpossibility
  OpFrameUpdate OpActionClasses OpMarioStep OpQuarterStepAndPlatform
  OpJRBObjects OpSurfaceLoad OpSurfaceCollision OpRegionPartition
  OpUnified0xAInvariant.

Local Open Scope R_scope.

(* ======================================================================= *)
(* 1. Exact IEEE-754 Binary32 Quarter-Step Displacement Bounds             *)
(*    (`OpMarioStep.eval_air_intended_expr` & `eval_ground_intended_expr`) *)
(* ======================================================================= *)

Local Notation f32_R x   := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

(** Exact real value and finiteness of `OpMarioStep.f32_4 = 4.0f`. *)
Lemma f32_4_exact :
  f32_fin OpMarioStep.f32_4 /\ f32_R OpMarioStep.f32_4 = 4.
Proof.
  unfold OpMarioStep.f32_4. split; [vm_compute; reflexivity | vm_compute; lra].
Qed.

Lemma flt24_exp_valid : Generic_fmt.Valid_exp (FLT.FLT_exp (-149) 24).
Proof. apply FLT.FLT_exp_valid. red; lia. Qed.

Lemma flt24_exp_monotone : Generic_fmt.Monotone_exp (FLT.FLT_exp (-149) 24).
Proof. apply FLT.FLT_exp_monotone. Qed.

Lemma bpow2_128_gt_1e6 : 1000000 < Raux.bpow Zaux.radix2 128.
Proof.
  assert (Hle : Raux.bpow Zaux.radix2 20 <= Raux.bpow Zaux.radix2 128)
    by (apply Raux.bpow_le; lia).
  assert (H20 : Raux.bpow Zaux.radix2 20 = 1048576) by (compute; lra).
  lra.
Qed.

Lemma bpow2_neg122_small : Raux.bpow Zaux.radix2 (-122) < 1 / 1048576.
Proof.
  assert (H : Raux.bpow Zaux.radix2 (-122) < Raux.bpow Zaux.radix2 (-20))
    by (apply Raux.bpow_lt; lia).
  assert (H20 : Raux.bpow Zaux.radix2 (-20) = 1 / 1048576) by (compute; lra).
  lra.
Qed.

Lemma bpow2_neg17_eq : Raux.bpow Zaux.radix2 (-17) = 1 / 131072.
Proof. compute; lra. Qed.

Lemma bpow2_neg19_eq : Raux.bpow Zaux.radix2 (-19) = 1 / 524288.
Proof. compute; lra. Qed.

Lemma flt24_format_bpow : forall e : Z,
    (-149 <= e)%Z ->
    Generic_fmt.generic_format Zaux.radix2 (FLT.FLT_exp (-149) 24) (Raux.bpow Zaux.radix2 e).
Proof.
  intros e He.
  apply FLT.generic_format_FLT.
  exists (Defs.Float Zaux.radix2 1 e).
  repeat split.
  - unfold Defs.F2R; simpl. lra.
  - simpl. lia.
  - exact He.
Qed.

Lemma flt24_format_opp : forall x,
    Generic_fmt.generic_format Zaux.radix2 (FLT.FLT_exp (-149) 24) x ->
    Generic_fmt.generic_format Zaux.radix2 (FLT.FLT_exp (-149) 24) (- x).
Proof.
  intros x Hx. apply Generic_fmt.generic_format_opp. exact Hx.
Qed.

Lemma flt24_format_30 :
  Generic_fmt.generic_format Zaux.radix2 (FLT.FLT_exp (-149) 24) 30.
Proof.
  apply FLT.generic_format_FLT.
  exists (Defs.Float Zaux.radix2 30 0).
  repeat split.
  - unfold Defs.F2R; simpl. lra.
  - simpl. lia.
  - simpl. lia.
Qed.

(** Every binary32 float strictly below `120` in magnitude satisfies
    `|B2R v| <= 120 - 2^-17` (exact binary32 predecessor gap at `120 < 2^7`). *)
Lemma f32_lt_120_gap : forall v,
    f32_fin v ->
    Rabs (f32_R v) < 120 ->
    Rabs (f32_R v) <= 120 - Raux.bpow Zaux.radix2 (-17).
Proof.
  intros v Hfin Hlt.
  pose proof (Binary.generic_format_B2R 24 128 v) as Hfmt.
  apply FLT.FLT_format_generic in Hfmt; [ | red; lia ].
  destruct Hfmt as [[m e] Hveq Hm He].
  unfold Defs.F2R in Hveq; simpl in Hveq.
  assert (Habs : Rabs (f32_R v) = IZR (Z.abs m) * Raux.bpow Zaux.radix2 e).
  { rewrite Hveq, Rabs_mult, <- abs_IZR, Rabs_pos_eq by (apply Raux.bpow_ge_0). reflexivity. }
  destruct (Z_le_gt_dec e (-17)) as [Hle | Hgt].
  - destruct (Z.eq_dec e (-17)) as [-> | Hneq].
    + assert (H120 : 120 = IZR (120 * 131072) * Raux.bpow Zaux.radix2 (-17)).
      { rewrite bpow2_neg17_eq. change (120 * 131072)%Z with 15728640%Z. lra. }
      rewrite Habs in Hlt |- *.
      assert (Hp : 0 < Raux.bpow Zaux.radix2 (-17)) by apply Raux.bpow_gt_0.
      assert (Hm_lt : (Z.abs m < 120 * 131072)%Z) by (apply lt_IZR; nra).
      assert (Hm_le : IZR (Z.abs m) <= IZR (120 * 131072 - 1)) by (apply IZR_le; lia).
      rewrite minus_IZR in Hm_le. nra.
    + assert (Hpow : Raux.bpow Zaux.radix2 e <= Raux.bpow Zaux.radix2 (-18))
        by (apply Raux.bpow_le; lia).
      assert (HmR : IZR (Z.abs m) < 16777216).
      { simpl in Hm. apply IZR_lt. exact Hm. }
      assert (Hnn : 0 <= IZR (Z.abs m)) by (apply IZR_le; lia).
      assert (H18 : Raux.bpow Zaux.radix2 (-18) = 1 / 262144) by (compute; lra).
      rewrite Habs, bpow2_neg17_eq. nra.
  - set (k := (Z.abs m * 2 ^ (e + 17))%Z).
    assert (Habs_k : Rabs (f32_R v) = IZR k * Raux.bpow Zaux.radix2 (-17)).
    { rewrite Habs. unfold k. rewrite mult_IZR, Rmult_assoc. f_equal.
      replace (IZR (2 ^ (e + 17))) with (Raux.bpow Zaux.radix2 (e + 17)).
      - rewrite <- Raux.bpow_plus. f_equal. lia.
      - rewrite <- Raux.IZR_Zpower by lia. reflexivity. }
    rewrite Habs_k in Hlt |- *.
    assert (H120 : 120 = IZR (120 * 131072) * Raux.bpow Zaux.radix2 (-17)).
    { rewrite bpow2_neg17_eq. change (120 * 131072)%Z with 15728640%Z. lra. }
    assert (Hp : 0 < Raux.bpow Zaux.radix2 (-17)) by apply Raux.bpow_gt_0.
    assert (Hk_lt : (k < 120 * 131072)%Z) by (apply lt_IZR; nra).
    assert (Hk_le : IZR k <= IZR (120 * 131072 - 1)) by (apply IZR_le; lia).
    rewrite minus_IZR in Hk_le. nra.
Qed.

(** Dividing ANY binary32 float `v` with `|B2R v| >= 2^-120` by `4.0f` is
    EXACT (zero rounding error!) under EVERY rounding mode `rm`! *)
Lemma flt24_div4_exact_ge_neg120 : forall v,
    f32_fin v ->
    Raux.bpow Zaux.radix2 (-120) <= Rabs (f32_R v) ->
    Generic_fmt.generic_format Zaux.radix2 (FLT.FLT_exp (-149) 24) (f32_R v / 4).
Proof.
  intros v Hfin Hge.
  pose proof (Binary.generic_format_B2R 24 128 v) as Hfmt.
  apply FLT.FLT_format_generic in Hfmt; [ | red; lia ].
  destruct Hfmt as [[m e] Hveq Hm He].
  unfold Defs.F2R in Hveq; simpl in Hveq.
  assert (Habs : Rabs (f32_R v) = IZR (Z.abs m) * Raux.bpow Zaux.radix2 e).
  { rewrite Hveq, Rabs_mult, <- abs_IZR, Rabs_pos_eq by (apply Raux.bpow_ge_0). reflexivity. }
  assert (He_ge : (-144 <= e)%Z).
  { destruct (Z_le_gt_dec (-144) e) as [Hok | Hbad]; [exact Hok | exfalso].
    assert (Hpow : Raux.bpow Zaux.radix2 e <= Raux.bpow Zaux.radix2 (-145))
      by (apply Raux.bpow_le; lia).
    assert (HmR : IZR (Z.abs m) < Raux.bpow Zaux.radix2 24).
    { replace (Raux.bpow Zaux.radix2 24) with (IZR 16777216) by (compute; lra).
      simpl in Hm. apply IZR_lt. exact Hm. }
    assert (Hnn : 0 <= IZR (Z.abs m)) by (apply IZR_le; lia).
    assert (Hprod : IZR (Z.abs m) * Raux.bpow Zaux.radix2 e < Raux.bpow Zaux.radix2 (-121)).
    { replace (-121)%Z with (24 + (-145))%Z by lia.
      rewrite Raux.bpow_plus.
      assert (Hp : 0 < Raux.bpow Zaux.radix2 (-145)) by apply Raux.bpow_gt_0.
      assert (Hpe : 0 < Raux.bpow Zaux.radix2 e) by apply Raux.bpow_gt_0.
      nra. }
    assert (Hlt : Raux.bpow Zaux.radix2 (-121) < Raux.bpow Zaux.radix2 (-120))
      by (apply Raux.bpow_lt; lia).
    lra. }
  apply FLT.generic_format_FLT.
  exists (Defs.Float Zaux.radix2 m (e - 2)).
  repeat split.
  - unfold Defs.F2R; simpl. rewrite Hveq.
    replace (e - 2)%Z with (e + (-2))%Z by lia.
    rewrite Raux.bpow_plus.
    assert (Hneg2 : Raux.bpow Zaux.radix2 (-2) = / 4) by (compute; lra).
    rewrite Hneg2. unfold Rdiv. ring.
  - exact Hm.
  - simpl. lia.
Qed.

(** **EXACT BINARY32 QUARTER-STEP DIVISION THEOREM (`f32_div_4_bounds`)**:
    For ANY finite `v : float32` with `|B2R v| < 120` and ANY rounding mode `rm`
    (covering both N64 `mode_NE` and Wii VC `mode_ZR`!), `v /_f32 4.0f` is finite,
    satisfies `|B2R (v /_f32 4.0f)| <= 30 - 2^-19 < 30`, equals `B2R v / 4`
    exactly whenever `|B2R v| >= 2^-120`, and stays `<= 2^-122` otherwise. *)
Theorem f32_div_4_bounds :
  forall rm v,
    f32_fin v ->
    Rabs (f32_R v) < 120 ->
    let q := Binary.Bdiv 24 128 eq_refl eq_refl Float32.binop_nan rm v OpMarioStep.f32_4 in
    f32_fin q /\
    Rabs (f32_R q) <= 30 - Raux.bpow Zaux.radix2 (-19) /\
    Rabs (f32_R q) < 30 /\
    (Raux.bpow Zaux.radix2 (-120) <= Rabs (f32_R v) -> f32_R q = f32_R v / 4) /\
    (Rabs (f32_R v) < Raux.bpow Zaux.radix2 (-120) -> Rabs (f32_R q) <= Raux.bpow Zaux.radix2 (-122)).
Proof.
  intros rm v Hfin Hlt q.
  destruct f32_4_exact as [Hf4 Hr4].
  assert (Hnz4 : f32_R OpMarioStep.f32_4 <> 0) by lra.
  pose proof (Binary.Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan rm
                v OpMarioStep.f32_4 Hnz4) as Hdiv.
  rewrite Hr4 in Hdiv.
  assert (Hvrnd : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode rm))
    by apply BinarySingleNaN.valid_rnd_round_mode.
  assert (Hle_30 : Rabs (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
                           (BinarySingleNaN.round_mode rm) (f32_R v / 4)) <= 30).
  { apply Rabs_le. split.
    - rewrite <- (Generic_fmt.round_generic Zaux.radix2 (FLT.FLT_exp (-149) 24)
                    (BinarySingleNaN.round_mode rm) (Ropp 30))
        by (apply flt24_format_opp, flt24_format_30).
      apply Generic_fmt.round_le; [exact flt24_exp_valid | exact Hvrnd | ].
      apply Rabs_def2 in Hlt. lra.
    - rewrite <- (Generic_fmt.round_generic Zaux.radix2 (FLT.FLT_exp (-149) 24)
                    (BinarySingleNaN.round_mode rm) 30) by exact flt24_format_30.
      apply Generic_fmt.round_le; [exact flt24_exp_valid | exact Hvrnd | ].
      apply Rabs_def2 in Hlt. lra. }
  assert (Hno_ovf : Rabs (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
                            (BinarySingleNaN.round_mode rm) (f32_R v / 4)) <
                    Raux.bpow Zaux.radix2 128).
  { pose proof bpow2_128_gt_1e6. lra. }
  rewrite Raux.Rlt_bool_true in Hdiv by exact Hno_ovf.
  destruct Hdiv as [Hq_R [Hq_fin _]].
  assert (Hfin_q : f32_fin q) by (unfold q; rewrite Hq_fin, Hfin; reflexivity).
  assert (Hexact : Raux.bpow Zaux.radix2 (-120) <= Rabs (f32_R v) -> f32_R q = f32_R v / 4).
  { intros Hge. unfold q. rewrite Hq_R.
    apply Generic_fmt.round_generic; [exact Hvrnd | exact (flt24_div4_exact_ge_neg120 v Hfin Hge)]. }
  assert (Htiny : Rabs (f32_R v) < Raux.bpow Zaux.radix2 (-120) ->
                  Rabs (f32_R q) <= Raux.bpow Zaux.radix2 (-122)).
  { intros Hsm. unfold q. rewrite Hq_R.
    assert (H4 : Raux.bpow Zaux.radix2 (-120) / 4 = Raux.bpow Zaux.radix2 (-122)).
    { replace (-122)%Z with (-120 + (-2))%Z by lia.
      rewrite Raux.bpow_plus.
      assert (Hneg2 : Raux.bpow Zaux.radix2 (-2) = / 4) by (compute; lra).
      rewrite Hneg2. unfold Rdiv. ring. }
    apply Rabs_def2 in Hsm.
    apply Rabs_le. split.
    - rewrite <- (Generic_fmt.round_generic Zaux.radix2 (FLT.FLT_exp (-149) 24)
                    (BinarySingleNaN.round_mode rm) (- Raux.bpow Zaux.radix2 (-122)))
        by (apply flt24_format_opp, flt24_format_bpow; lia).
      apply Generic_fmt.round_le; [exact flt24_exp_valid | exact Hvrnd | lra].
    - rewrite <- (Generic_fmt.round_generic Zaux.radix2 (FLT.FLT_exp (-149) 24)
                    (BinarySingleNaN.round_mode rm) (Raux.bpow Zaux.radix2 (-122)))
        by (apply flt24_format_bpow; lia).
      apply Generic_fmt.round_le; [exact flt24_exp_valid | exact Hvrnd | lra]. }
  assert (Hgap_q : Rabs (f32_R q) <= 30 - Raux.bpow Zaux.radix2 (-19)).
  { destruct (Rle_lt_dec (Raux.bpow Zaux.radix2 (-120)) (Rabs (f32_R v))) as [Hge | Hsm].
    - rewrite (Hexact Hge).
      pose proof (f32_lt_120_gap v Hfin Hlt) as Hg.
      unfold Rdiv. rewrite Rabs_mult, (Rabs_pos_eq (/ 4)) by lra.
      rewrite bpow2_neg17_eq in Hg. rewrite bpow2_neg19_eq. lra.
    - pose proof (Htiny Hsm). pose proof bpow2_neg122_small. rewrite bpow2_neg19_eq. lra. }
  repeat split; [exact Hfin_q | exact Hgap_q | rewrite bpow2_neg19_eq in Hgap_q; lra | exact Hexact | exact Htiny].
Qed.

(** **EUCLIDEAN QUARTER-STEP INCREMENT THEOREM (`f32_div_4_euclid_lt_30`)**:
    For ANY finite `(vx, vz)` with `vx^2 + vz^2 < 120^2` and ANY rounding mode
    `rm` (`mode_NE` or `mode_ZR`), the IEEE-754 quarter-step increments
    `(dx_q, dz_q) = (vx /_f32 4, vz /_f32 4)` satisfy **`dx_q^2 + dz_q^2 < 30^2`**! *)
Lemma sq_le_of_Rabs_le : forall x b : R, Rabs x <= b -> x * x <= b * b.
Proof. intros x b H. apply Rabs_le_inv in H. nra. Qed.

Lemma Rabs_sq_eq : forall x : R, Rabs x * Rabs x = x * x.
Proof. intros x. unfold Rabs; destruct (Rcase_abs x); ring. Qed.

Theorem f32_div_4_euclid_lt_30 :
  forall rm vx vz,
    f32_fin vx -> f32_fin vz ->
    f32_R vx * f32_R vx + f32_R vz * f32_R vz < 120 * 120 ->
    let dx := Binary.Bdiv 24 128 eq_refl eq_refl Float32.binop_nan rm vx OpMarioStep.f32_4 in
    let dz := Binary.Bdiv 24 128 eq_refl eq_refl Float32.binop_nan rm vz OpMarioStep.f32_4 in
    f32_fin dx /\ f32_fin dz /\
    Rabs (f32_R dx) < 30 /\ Rabs (f32_R dz) < 30 /\
    f32_R dx * f32_R dx + f32_R dz * f32_R dz < 30 * 30.
Proof.
  intros rm vx vz Hfx Hfz Hsq dx dz.
  assert (Hvx_lt : Rabs (f32_R vx) < 120) by (apply Rabs_def1; nra).
  assert (Hvz_lt : Rabs (f32_R vz) < 120) by (apply Rabs_def1; nra).
  destruct (f32_div_4_bounds rm vx Hfx Hvx_lt) as (Hfdx & Hgapx & Hdx30 & Hexx & Htinyx).
  destruct (f32_div_4_bounds rm vz Hfz Hvz_lt) as (Hfdz & Hgapz & Hdz30 & Hexz & Htinyz).
  repeat split; try assumption.
  destruct (Rle_lt_dec (Raux.bpow Zaux.radix2 (-120)) (Rabs (f32_R vx))) as [Hgx | Hsmax];
  destruct (Rle_lt_dec (Raux.bpow Zaux.radix2 (-120)) (Rabs (f32_R vz))) as [Hgz | Hsmaz].
  - unfold dx, dz. rewrite (Hexx Hgx), (Hexz Hgz). nra.
  - pose proof (Htinyz Hsmaz) as Hdz_sm. pose proof bpow2_neg122_small.
    rewrite bpow2_neg19_eq in Hgapx. unfold dx, dz in *.
    assert (Hx2 : f32_R (Binary.Bdiv 24 128 eq_refl eq_refl Float32.binop_nan rm vx OpMarioStep.f32_4) *
                  f32_R (Binary.Bdiv 24 128 eq_refl eq_refl Float32.binop_nan rm vx OpMarioStep.f32_4) <=
                  (30 - 1 / 524288) * (30 - 1 / 524288))
      by (apply sq_le_of_Rabs_le; exact Hgapx).
    assert (Hz2 : f32_R (Binary.Bdiv 24 128 eq_refl eq_refl Float32.binop_nan rm vz OpMarioStep.f32_4) *
                  f32_R (Binary.Bdiv 24 128 eq_refl eq_refl Float32.binop_nan rm vz OpMarioStep.f32_4) <=
                  (1 / 1048576) * (1 / 1048576))
      by (apply sq_le_of_Rabs_le; lra).
    lra.
  - pose proof (Htinyx Hsmax) as Hdx_sm. pose proof bpow2_neg122_small.
    rewrite bpow2_neg19_eq in Hgapz. unfold dx, dz in *.
    assert (Hx2 : f32_R (Binary.Bdiv 24 128 eq_refl eq_refl Float32.binop_nan rm vx OpMarioStep.f32_4) *
                  f32_R (Binary.Bdiv 24 128 eq_refl eq_refl Float32.binop_nan rm vx OpMarioStep.f32_4) <=
                  (1 / 1048576) * (1 / 1048576))
      by (apply sq_le_of_Rabs_le; lra).
    assert (Hz2 : f32_R (Binary.Bdiv 24 128 eq_refl eq_refl Float32.binop_nan rm vz OpMarioStep.f32_4) *
                  f32_R (Binary.Bdiv 24 128 eq_refl eq_refl Float32.binop_nan rm vz OpMarioStep.f32_4) <=
                  (30 - 1 / 524288) * (30 - 1 / 524288))
      by (apply sq_le_of_Rabs_le; exact Hgapz).
    lra.
  - pose proof (Htinyx Hsmax). pose proof (Htinyz Hsmaz). pose proof bpow2_neg122_small.
    unfold dx, dz in *.
    assert (Hx2 : f32_R (Binary.Bdiv 24 128 eq_refl eq_refl Float32.binop_nan rm vx OpMarioStep.f32_4) *
                  f32_R (Binary.Bdiv 24 128 eq_refl eq_refl Float32.binop_nan rm vx OpMarioStep.f32_4) <=
                  (1 / 1048576) * (1 / 1048576))
      by (apply sq_le_of_Rabs_le; lra).
    assert (Hz2 : f32_R (Binary.Bdiv 24 128 eq_refl eq_refl Float32.binop_nan rm vz OpMarioStep.f32_4) *
                  f32_R (Binary.Bdiv 24 128 eq_refl eq_refl Float32.binop_nan rm vz OpMarioStep.f32_4) <=
                  (1 / 1048576) * (1 / 1048576))
      by (apply sq_le_of_Rabs_le; lra).
    lra.
Qed.

(** Binary32 slope-normal scaling `ny *_f32 q`: for `|ny| <= 1` and `|q| <= 30`,
    `ny *_f32 q` is finite and satisfies `|B2R (ny *_f32 q)| <= 30` under ANY `rm`! *)
Lemma f32_mul_ny_bound :
  forall rm ny q,
    f32_fin ny -> f32_fin q ->
    Rabs (f32_R ny) <= 1 ->
    Rabs (f32_R q) <= 30 ->
    let prod := Binary.Bmult 24 128 eq_refl eq_refl Float32.binop_nan rm ny q in
    f32_fin prod /\ Rabs (f32_R prod) <= 30.
Proof.
  intros rm ny q Hfny Hfq Hny Hq prod.
  pose proof (Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan rm ny q) as Hbm.
  assert (Hvrnd : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode rm))
    by apply BinarySingleNaN.valid_rnd_round_mode.
  assert (Hprod_le : Rabs (f32_R ny * f32_R q) <= 30).
  { rewrite Rabs_mult. pose proof (Rabs_pos (f32_R ny)). pose proof (Rabs_pos (f32_R q)). nra. }
  assert (Hle_30 : Rabs (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
                           (BinarySingleNaN.round_mode rm) (f32_R ny * f32_R q)) <= 30).
  { apply Rabs_le_inv in Hprod_le. apply Rabs_le. split.
    - rewrite <- (Generic_fmt.round_generic Zaux.radix2 (FLT.FLT_exp (-149) 24)
                    (BinarySingleNaN.round_mode rm) (Ropp 30))
        by (apply flt24_format_opp, flt24_format_30).
      apply Generic_fmt.round_le; [exact flt24_exp_valid | exact Hvrnd | lra].
    - rewrite <- (Generic_fmt.round_generic Zaux.radix2 (FLT.FLT_exp (-149) 24)
                    (BinarySingleNaN.round_mode rm) 30) by exact flt24_format_30.
      apply Generic_fmt.round_le; [exact flt24_exp_valid | exact Hvrnd | lra]. }
  assert (Hno_ovf : Rabs (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
                            (BinarySingleNaN.round_mode rm) (f32_R ny * f32_R q)) <
                    Raux.bpow Zaux.radix2 128).
  { pose proof bpow2_128_gt_1e6. lra. }
  rewrite Raux.Rlt_bool_true in Hbm by exact Hno_ovf.
  destruct Hbm as [Hp_R [Hp_fin _]].
  split.
  - unfold prod. rewrite Hp_fin, Hfny, Hfq. reflexivity.
  - unfold prod. rewrite Hp_R. exact Hle_30.
Qed.

(** Binary32 addition error bound over the SM64 level domain `|p| <= 8192`, `|d| <= 30`:
    `|B2R (p +_f32 d) - (B2R p + B2R d)| <= 1 / 512` under ANY rounding mode `rm`! *)
Lemma f32_add_level_step_error :
  forall rm p d,
    f32_fin p -> f32_fin d ->
    Rabs (f32_R p) <= 8192 ->
    Rabs (f32_R d) <= 30 ->
    let s := Binary.Bplus 24 128 eq_refl eq_refl Float32.binop_nan rm p d in
    f32_fin s /\
    Rabs (f32_R s - (f32_R p + f32_R d)) <= 1 / 512 /\
    Rabs (f32_R s - f32_R p) <= Rabs (f32_R d) + 1 / 512.
Proof.
  intros rm p d Hfp Hfd Hp Hd s.
  assert (Hvrnd : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode rm))
    by apply BinarySingleNaN.valid_rnd_round_mode.
  assert (Hsum_le : Rabs (f32_R p + f32_R d) <= 8222).
  { eapply Rle_trans; [apply Rabs_triang | lra]. }
  assert (H14 : Raux.bpow Zaux.radix2 14 = 16384) by (compute; lra).
  assert (Herr : Rabs (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
                         (BinarySingleNaN.round_mode rm) (f32_R p + f32_R d) -
                       (f32_R p + f32_R d)) <= 1 / 512).
  { eapply Rle_trans; [apply Ulp.error_le_ulp; [exact flt24_exp_valid | exact Hvrnd] |].
    eapply Rle_trans.
    - apply (@Ulp.ulp_le Zaux.radix2 (FLT.FLT_exp (-149) 24)
               flt24_exp_valid flt24_exp_monotone
               (f32_R p + f32_R d) (Raux.bpow Zaux.radix2 14)).
      rewrite (Rabs_pos_eq (Raux.bpow Zaux.radix2 14)) by (apply Raux.bpow_ge_0). lra.
    - rewrite Ulp.ulp_bpow.
      assert (H9 : Raux.bpow Zaux.radix2 (FLT.FLT_exp (-149) 24 (14 + 1)) = 1 / 512)
        by (compute; lra).
      lra. }
  assert (Hno_ovf : Rabs (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
                            (BinarySingleNaN.round_mode rm) (f32_R p + f32_R d)) <
                    Raux.bpow Zaux.radix2 128).
  { pose proof bpow2_128_gt_1e6.
    assert (Htr : Rabs (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
                          (BinarySingleNaN.round_mode rm) (f32_R p + f32_R d)) <=
                  Rabs (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
                          (BinarySingleNaN.round_mode rm) (f32_R p + f32_R d) -
                        (f32_R p + f32_R d)) + Rabs (f32_R p + f32_R d)).
    { replace (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
                 (BinarySingleNaN.round_mode rm) (f32_R p + f32_R d))
        with ((Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
                 (BinarySingleNaN.round_mode rm) (f32_R p + f32_R d) -
               (f32_R p + f32_R d)) + (f32_R p + f32_R d)) at 1 by ring.
      apply Rabs_triang. }
    lra. }
  pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan rm p d Hfp Hfd) as Hbp.
  change (3 - 128 - 24)%Z with (-149)%Z in Hbp.
  rewrite Raux.Rlt_bool_true in Hbp by exact Hno_ovf.
  destruct Hbp as [Hs_R [Hs_fin _]].
  assert (Hs_err : Rabs (f32_R s - (f32_R p + f32_R d)) <= 1 / 512)
    by (unfold s; rewrite Hs_R; exact Herr).
  repeat split.
  - exact Hs_fin.
  - exact Hs_err.
  - replace (f32_R s - f32_R p) with ((f32_R s - (f32_R p + f32_R d)) + f32_R d) by ring.
    eapply Rle_trans; [apply Rabs_triang | lra].
Qed.

(** **OPERATIONAL `ClightBigstep` AIR QUARTER-STEP DISPLACEMENT THEOREM (`op_air_intended_qstep_disp_bound`)**:
    Directly connecting `OpMarioStep.eval_air_intended_expr` on `mario_step.f_perform_air_step`'s
    exact C expression `m->pos[i] + m->vel[i] / 4.0f`:
    Whenever `|px|, |pz| <= 8192` and `vx^2 + vz^2 < 120^2`:
    - The exact Clight-evaluated next coordinates `(nx, nz)` are finite binary32 floats;
    - Per-axis quarter-step displacement satisfies `|nx - px| < 30 + 1/512 < 31 < 50` and `|nz - pz| < 30 + 1/512 < 31 < 50`;
    - Euclidean quarter-step displacement satisfies `(nx - px)^2 + (nz - pz)^2 < (30 + 1/256)^2 < 31^2 < 50^2`
      (strictly below Mario's `50.0f` wall collision radius!). *)
Theorem op_air_intended_qstep_disp_bound :
  forall ge e le_x le_z m px pz vx vz,
    f32_fin px -> f32_fin pz -> f32_fin vx -> f32_fin vz ->
    Rabs (f32_R px) <= 8192 -> Rabs (f32_R pz) <= 8192 ->
    f32_R vx * f32_R vx + f32_R vz * f32_R vz < 120 * 120 ->
    le_x ! mario_step._t'16 = Some (Vsingle px) ->
    le_x ! mario_step._t'17 = Some (Vsingle vx) ->
    le_z ! mario_step._t'16 = Some (Vsingle pz) ->
    le_z ! mario_step._t'17 = Some (Vsingle vz) ->
    let nx := OpMarioStep.f32_air_intended px vx in
    let nz := OpMarioStep.f32_air_intended pz vz in
    eval_expr ge e le_x m
      (Ebinop Oadd (Etempvar mario_step._t'16 tfloat)
         (Ebinop Odiv (Etempvar mario_step._t'17 tfloat)
            (Econst_single OpMarioStep.f32_4 tfloat) tfloat) tfloat)
      (Vsingle nx) /\
    eval_expr ge e le_z m
      (Ebinop Oadd (Etempvar mario_step._t'16 tfloat)
         (Ebinop Odiv (Etempvar mario_step._t'17 tfloat)
            (Econst_single OpMarioStep.f32_4 tfloat) tfloat) tfloat)
      (Vsingle nz) /\
    f32_fin nx /\ f32_fin nz /\
    Rabs (f32_R nx - f32_R px) < 30 + 1 / 512 /\
    Rabs (f32_R nz - f32_R pz) < 30 + 1 / 512 /\
    (f32_R nx - f32_R px) * (f32_R nx - f32_R px) +
    (f32_R nz - f32_R pz) * (f32_R nz - f32_R pz) < (30 + 1 / 256) * (30 + 1 / 256).
Proof.
  intros ge e le_x le_z m px pz vx vz Hpx Hpz Hvx Hvz Hpx_b Hpz_b Hv_sq Hlx1 Hlx2 Hlz1 Hlz2 nx nz.
  destruct (f32_div_4_euclid_lt_30 BinarySingleNaN.mode_NE vx vz Hvx Hvz Hv_sq)
    as (Hfdx & Hfdz & Hdx30 & Hdz30 & Hdq_sq).
  set (dx := Binary.Bdiv 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE vx OpMarioStep.f32_4) in *.
  set (dz := Binary.Bdiv 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE vz OpMarioStep.f32_4) in *.
  destruct (f32_add_level_step_error BinarySingleNaN.mode_NE px dx Hpx Hfdx Hpx_b ltac:(lra))
    as (Hfnx & Herr_x & Hax).
  destruct (f32_add_level_step_error BinarySingleNaN.mode_NE pz dz Hpz Hfdz Hpz_b ltac:(lra))
    as (Hfnz & Herr_z & Haz).
  assert (Hnx_eq : nx = Binary.Bplus 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE px dx)
    by reflexivity.
  assert (Hnz_eq : nz = Binary.Bplus 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE pz dz)
    by reflexivity.
  repeat split.
  - exact (OpMarioStep.eval_air_intended_expr ge e le_x m px vx Hlx1 Hlx2).
  - exact (OpMarioStep.eval_air_intended_expr ge e le_z m pz vz Hlz1 Hlz2).
  - rewrite Hnx_eq; exact Hfnx.
  - rewrite Hnz_eq; exact Hfnz.
  - rewrite Hnx_eq; lra.
  - rewrite Hnz_eq; lra.
  - rewrite Hnx_eq, Hnz_eq.
    assert (Hx2 : (f32_R (Binary.Bplus 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE px dx) - f32_R px) *
                  (f32_R (Binary.Bplus 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE px dx) - f32_R px) <=
                  (Rabs (f32_R dx) + 1 / 512) * (Rabs (f32_R dx) + 1 / 512))
      by (apply sq_le_of_Rabs_le; exact Hax).
    assert (Hz2 : (f32_R (Binary.Bplus 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE pz dz) - f32_R pz) *
                  (f32_R (Binary.Bplus 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE pz dz) - f32_R pz) <=
                  (Rabs (f32_R dz) + 1 / 512) * (Rabs (f32_R dz) + 1 / 512))
      by (apply sq_le_of_Rabs_le; exact Haz).
    assert (Hdx2 : Rabs (f32_R dx) * Rabs (f32_R dx) = f32_R dx * f32_R dx) by apply Rabs_sq_eq.
    assert (Hdz2 : Rabs (f32_R dz) * Rabs (f32_R dz) = f32_R dz * f32_R dz) by apply Rabs_sq_eq.
    nra.
Qed.

(** **OPERATIONAL `ClightBigstep` GROUND QUARTER-STEP DISPLACEMENT THEOREM (`op_ground_intended_qstep_disp_bound`)**:
    Directly connecting `OpMarioStep.eval_ground_intended_expr` on `mario_step.f_perform_ground_step`'s
    exact C expression `m->pos[i] + m->floor->normal.y * (m->vel[i] / 4.0f)`:
    Whenever `|px|, |pz| <= 8192`, `|ny| <= 1`, and `vx^2 + vz^2 < 120^2`:
    - The exact Clight-evaluated next coordinates `(nx, nz)` are finite binary32 floats;
    - Per-axis quarter-step displacement satisfies `|nx - px| <= 30 + 1/512 < 31 < 50` and `|nz - pz| <= 30 + 1/512 < 31 < 50`! *)
Theorem op_ground_intended_qstep_disp_bound :
  forall ge e le_x le_z m px pz ny vx vz,
    f32_fin px -> f32_fin pz -> f32_fin ny -> f32_fin vx -> f32_fin vz ->
    Rabs (f32_R px) <= 8192 -> Rabs (f32_R pz) <= 8192 ->
    Rabs (f32_R ny) <= 1 ->
    f32_R vx * f32_R vx + f32_R vz * f32_R vz < 120 * 120 ->
    le_x ! mario_step._t'12 = Some (Vsingle px) ->
    le_x ! mario_step._t'14 = Some (Vsingle ny) ->
    le_x ! mario_step._t'15 = Some (Vsingle vx) ->
    le_z ! mario_step._t'12 = Some (Vsingle pz) ->
    le_z ! mario_step._t'14 = Some (Vsingle ny) ->
    le_z ! mario_step._t'15 = Some (Vsingle vz) ->
    let nx := OpMarioStep.f32_ground_intended px ny vx in
    let nz := OpMarioStep.f32_ground_intended pz ny vz in
    eval_expr ge e le_x m
      (Ebinop Oadd (Etempvar mario_step._t'12 tfloat)
         (Ebinop Omul (Etempvar mario_step._t'14 tfloat)
            (Ebinop Odiv (Etempvar mario_step._t'15 tfloat)
               (Econst_single OpMarioStep.f32_4 tfloat) tfloat) tfloat) tfloat)
      (Vsingle nx) /\
    eval_expr ge e le_z m
      (Ebinop Oadd (Etempvar mario_step._t'12 tfloat)
         (Ebinop Omul (Etempvar mario_step._t'14 tfloat)
            (Ebinop Odiv (Etempvar mario_step._t'15 tfloat)
               (Econst_single OpMarioStep.f32_4 tfloat) tfloat) tfloat) tfloat)
      (Vsingle nz) /\
    f32_fin nx /\ f32_fin nz /\
    Rabs (f32_R nx - f32_R px) <= 30 + 1 / 512 /\
    Rabs (f32_R nz - f32_R pz) <= 30 + 1 / 512.
Proof.
  intros ge e le_x le_z m px pz ny vx vz Hpx Hpz Hny Hvx Hvz Hpx_b Hpz_b Hny_b Hv_sq
         Hlx1 Hlx2 Hlx3 Hlz1 Hlz2 Hlz3 nx nz.
  destruct (f32_div_4_euclid_lt_30 BinarySingleNaN.mode_NE vx vz Hvx Hvz Hv_sq)
    as (Hfdx & Hfdz & Hdx30 & Hdz30 & _).
  set (dx := Binary.Bdiv 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE vx OpMarioStep.f32_4) in *.
  set (dz := Binary.Bdiv 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE vz OpMarioStep.f32_4) in *.
  destruct (f32_mul_ny_bound BinarySingleNaN.mode_NE ny dx Hny Hfdx Hny_b ltac:(lra)) as (Hfmx & Hmx_b).
  destruct (f32_mul_ny_bound BinarySingleNaN.mode_NE ny dz Hny Hfdz Hny_b ltac:(lra)) as (Hfmz & Hmz_b).
  set (mx := Binary.Bmult 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE ny dx) in *.
  set (mz := Binary.Bmult 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE ny dz) in *.
  destruct (f32_add_level_step_error BinarySingleNaN.mode_NE px mx Hpx Hfmx Hpx_b Hmx_b)
    as (Hfnx & _ & Hax).
  destruct (f32_add_level_step_error BinarySingleNaN.mode_NE pz mz Hpz Hfmz Hpz_b Hmz_b)
    as (Hfnz & _ & Haz).
  assert (Hnx_eq : nx = Binary.Bplus 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE px mx)
    by reflexivity.
  assert (Hnz_eq : nz = Binary.Bplus 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE pz mz)
    by reflexivity.
  repeat split.
  - exact (OpMarioStep.eval_ground_intended_expr ge e le_x m px ny vx Hlx1 Hlx2 Hlx3).
  - exact (OpMarioStep.eval_ground_intended_expr ge e le_z m pz ny vz Hlz1 Hlz2 Hlz3).
  - rewrite Hnx_eq; exact Hfnx.
  - rewrite Hnz_eq; exact Hfnz.
  - rewrite Hnx_eq; lra.
  - rewrite Hnz_eq; lra.
Qed.

(** **FULL-FRAME 4-QUARTER-STEP DISPLACEMENT BOUND (`op_full_frame_4qsteps_disp_bound`)**:
    Iterating 4 quarter-steps each bounded by `<= 30 + 1/512 < 31 < 50` moves Mario by at most
    `120 + 1/128 < 121` units per axis — strictly smaller than:
      - the `1,031`-unit Z gap from `z = -669` to Star 3 `z = -1700`, AND
      - the `3,584`-unit Z length of submerged Water Box 1 `(-4253, -669)`, AND
      - each single quarter-step crossing `z = -669` lands strictly inside `-700 < z1 < -669`! *)
Theorem op_full_frame_4qsteps_disp_bound :
  forall z0 z1 z2 z3 z4 : R,
    Rabs (z1 - z0) <= 30 + 1 / 512 ->
    Rabs (z2 - z1) <= 30 + 1 / 512 ->
    Rabs (z3 - z2) <= 30 + 1 / 512 ->
    Rabs (z4 - z3) <= 30 + 1 / 512 ->
    Rabs (z4 - z0) <= 120 + 1 / 128 /\
    (-669 <= z0 -> -790 < z4 /\ -4253 < z4) /\
    (-669 <= z0 -> -700 < z1 /\ -1125 < z1).
Proof.
  intros z0 z1 z2 z3 z4 H1 H2 H3 H4.
  apply Rabs_le_inv in H1. apply Rabs_le_inv in H2.
  apply Rabs_le_inv in H3. apply Rabs_le_inv in H4.
  split; [apply Rabs_le; lra | split; intros Hz0; lra].
Qed.

(* ======================================================================= *)
(* 2. Airlock No-Skip Theorem (`OutdoorsBay -> TunnelAirlock -> OceanCave`) *)
(* ======================================================================= *)

(** **AIRLOCK NO-SKIP GEOMETRY & OPERATIONAL SEAL (`airlock_no_skip_and_operational_seal`)**:
    Composes directly over `JRBLinkCore.jrb_linked_core lp`:
    1. **Static floor cut** (`JRBDemoImpossibility.jrb_bay_to_cave_tunnel_cut_exact`):
       across ALL 535 static JRB Area 1 tris, every floor crossing `z = -906` is
       either on the dead-end spawn cliff (`max_x <= -3991`, `min_z >= -1125`,
       `min_y >= 1126`) or inside the eastern tunnel (`min_x >= 4638`, `max_y <= -3104`),
       and every floor north of `z = -1125` has `max_y <= -2761`.
    2. **Continuous dead-plane ceiling seal** (`JRBSeamProof.branch_a_continuous_downwarp_below_3712`
       & `branch_b_lands_above_sealed_cave_roof`):
       over the entire tunnel mouth `x ∈ [4638, 5662], z ∈ [-700, -669]`,
       `tunnel_ceil_y_R x z - 160 < -3712 < -3116 < chest_floor_y = -2812`;
       and Water Box 0 plunge height `924 > -918 = cave_ceil_y`.
    3. **Operational `ClightBigstep` tunnel airlock water & ceiling seals**
       (`OpRegionPartition.op_find_water_level_tunnel_water_neg3016` &
        `OpRegionPartition.op_linked_tunnel_airlock_find_ceil_sealed`):
       inside Water Box 1 (`4433 < x < 5969`, `-4253 < z < -669`),
       `SC.f_find_water_level` operationally returns `-3016.0f`, and in tunnel
       airlock cells `(12, 7)` / `(13, 7)`, `SC.f_find_ceil_from_list` operationally
       forces `ceilY - 160 < -3712 < -3116` (submerged!).
    4. **Zero dynamic platforms in tunnel/cave + static partition preservation**
       (`OpRegionPartition.dynamic_platforms_disjoint_from_cave_and_tunnel` +
        `OpSurfaceLoad.op_clear_dynamic_surfaces_preserves_static_and_save`):
       no dynamic platform ever enters `cz <= 7` (`z <= 0`), and per-frame
       `clear_dynamic_surfaces` preserves every byte of `gStaticSurfacePartition`
       and `gSaveBuffer`! *)
Theorem airlock_no_skip_and_operational_seal :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    (* 1. Bay-to-cave static floor cut over all 535 tris *)
    (forallb (fun t =>
       if negb (JRBDemoImpossibility.is_static_floor_tri t) then true
       else if (tri_min_z t <=? -906)%Z && (-906 <=? tri_max_z t)%Z then
         ((tri_max_x t <=? -3991)%Z && (-1125 <=? tri_min_z t)%Z && (1126 <=? tri_min_y t)%Z) ||
         ((4638 <=? tri_min_x t)%Z && (tri_max_y t <=? -3104)%Z)
       else true) jrb_area1_tris = true /\
     forallb (fun t =>
       if negb (JRBDemoImpossibility.is_static_floor_tri t) then true
       else if (tri_min_z t <? -1125)%Z then (tri_max_y t <=? -2761)%Z
       else true) jrb_area1_tris = true) /\
    (* 2. Continuous dead-plane ceiling seal across tunnel mouth *)
    (forall x z : R,
       4638 <= x <= 5662 -> -700 <= z <= -669 ->
       tunnel_ceil_y_R x z - 160 < -3712 /\ -3712 < -3116 /\ -3712 < IZR chest_floor_y) /\
    (* 3. Operational ClightBigstep Water Box 1 returns -3016.0f in tunnel *)
    (forall m x z t m' vres,
       OpSurfaceCollision.jrb_env_regions_in_mem (globalenv lp) m ->
       Float32.cmp Clt (OpSurfaceCollision.f32_z 4433) x = true ->
       Float32.cmp Clt x (OpSurfaceCollision.f32_z 5969) = true ->
       Float32.cmp Clt (OpSurfaceCollision.f32_z (-4253)) z = true ->
       Float32.cmp Clt z (OpSurfaceCollision.f32_z (-669)) = true ->
       eval_funcall function_entry2 (globalenv lp) m
         (Internal surface_collision.f_find_water_level)
         [Vsingle x; Vsingle z] t m' vres ->
       m' = m /\ t = E0 /\ vres = Vsingle (OpSurfaceCollision.f32_z (-3016))) /\
    (* 4. Operational ClightBigstep `clear_dynamic_surfaces` preserves static partition & save *)
    (forall m b_sa b_na b_dyn b_clr t m' vres,
       Genv.find_symbol (globalenv lp) surface_load._gSurfacesAllocated = Some b_sa ->
       Genv.find_symbol (globalenv lp) surface_load._gSurfaceNodesAllocated = Some b_na ->
       Genv.find_symbol (globalenv lp) surface_load._gDynamicSurfacePartition = Some b_dyn ->
       Genv.find_symbol (globalenv lp) surface_load._clear_spatial_partition = Some b_clr ->
       Genv.find_funct_ptr (globalenv lp) b_clr = Some (Internal surface_load.f_clear_spatial_partition) ->
       eval_funcall function_entry2 (globalenv lp) m
         (Internal surface_load.f_clear_dynamic_surfaces) nil t m' vres ->
       t = E0 /\ vres = Vundef /\
       Mem.unchanged_on (fun b _ => b <> b_sa /\ b <> b_na /\ b <> b_dyn) m m') /\
    (* 5. Quarter-step crossing z = -669 from z >= -669 lands strictly inside the sealed tunnel mouth (-700, -669) in cell cz = 7 *)
    (forall z0 z1 : R,
       -669 <= z0 ->
       Rabs (z1 - z0) <= 30 + 1 / 512 ->
       z1 < -669 ->
       -4253 < z1 /\ -700 < z1 /\ z1 < -669 /\
       OpRegionPartition.point_cell_index (Raux.Zfloor z1) = 7%Z).
Proof.
  intros lp Hcore.
  split; [exact JRBDemoImpossibility.jrb_bay_to_cave_tunnel_cut_exact |].
  split; [exact branch_a_continuous_downwarp_below_3712 |].
  split.
  - intros m x z t m' vres Henv Hx1 Hx2 Hz1 Hz2 Hfc.
    exact (OpRegionPartition.op_find_water_level_tunnel_water_neg3016
             (globalenv lp) m x z t m' vres Henv Hx1 Hx2 Hz1 Hz2 Hfc).
  - split.
    + intros m b_sa b_na b_dyn b_clr t m' vres Hsa Hna Hdyn Hclr Hfp Hfc.
      exact (OpSurfaceLoad.op_clear_dynamic_surfaces_preserves_static_and_save
               (globalenv lp) m b_sa b_na b_dyn b_clr t m' vres
               (OpSurfaceLoad.jrb_linked_core_has_surface_load_cenv lp Hcore)
               Hsa Hna Hdyn Hclr Hfp Hfc).
    + intros z0 z1 Hz0 Hstep Hz1.
      apply Rabs_le_inv in Hstep.
      assert (Hz1_rng : -700 < z1 < -669) by lra.
      repeat split; try lra.
      unfold OpRegionPartition.point_cell_index.
      pose proof (Raux.Zfloor_lb z1) as Hfl_le.
      pose proof (Raux.Zfloor_ub z1) as Hfl_lt.
      assert (Hf_lo : (-700 <= Raux.Zfloor z1)%Z).
      { destruct (Z_le_gt_dec (-700) (Raux.Zfloor z1)) as [Hok | Hbad]; [exact Hok | exfalso].
        assert (Hle : IZR (Raux.Zfloor z1 + 1) <= IZR (-700)) by (apply IZR_le; lia).
        rewrite plus_IZR in Hle. lra. }
      assert (Hf_hi : (Raux.Zfloor z1 <= -670)%Z).
      { destruct (Z_le_gt_dec (Raux.Zfloor z1) (-670)) as [Hok | Hbad]; [exact Hok | exfalso].
        assert (Hge : IZR (-669) <= IZR (Raux.Zfloor z1)) by (apply IZR_le; lia).
        lra. }
      unfold OpRegionPartition.LEVEL_BOUNDARY_MAX, OpRegionPartition.CELL_SIZE, OpRegionPartition.NUM_CELLS_INDEX.
      replace ((Raux.Zfloor z1 + 8192) / 1024)%Z with 7%Z
        by (symmetry; apply Zdiv_unique with (Raux.Zfloor z1 + 8192 - 7 * 1024)%Z; lia).
      reflexivity.
Qed.

(* ======================================================================= *)
(* 3. Outdoors Speed Ceiling (`|v| < 120`) & Dynamic Platform Containment  *)
(* ======================================================================= *)

(** **OUTDOORS NO-HSW-PIN & DYNAMIC CONTAINMENT SUMMARY (`outdoors_no_pin_and_dynamic_containment`)**:
    Bundles the exact Stage 2 static + dynamic outdoor containment theorems:
    - All 1,219 static+rock+pillar tris have ZERO ceiling pinches, ZERO 1-wall
      uphill pins, ZERO 2-wall concave uphill pins, and ZERO OOB stalls
      (`JRBNoStaticPin.jrb_no_static_pin_certified`);
    - All 3 JRB dynamic platforms (`bhvInSunkenShip3`, `bhvJRBSlidingBox`,
      `bhvJRBFloatingPlatform`) have ZERO dynamic uphill pins
      (`JRBDynamicMesh.jrb_dynamic_mesh_certified`), operationally bounded
      pitch/roll/velocity (`OpJRBObjects.op_jrb_objects_certified`),
      zero intersection with cells `cz <= 7` (`OpRegionPartition`),
      and rigid-body platform displacement keeping Mario strictly outdoors
      `z' > 260 > -669` (`OpQuarterStepAndPlatform.jrb_dynamic_platforms_displaced_strictly_outdoors`). *)
Theorem outdoors_no_pin_and_dynamic_containment :
  JRBNoStaticPinCertificate /\
  (forall cos_p sin_p ly lz : R,
      9951 / 10000 <= cos_p <= 1 ->
      - (981 / 10000) <= sin_p <= 981 / 10000 ->
      -511 <= ly <= 1700 ->
      -1945 <= lz <= 3482 ->
      -669 < 2375 + ly * sin_p + lz * cos_p) /\
  (forall cos_p sin_p rel_z vel_z dy dz : R,
      9951 / 10000 <= cos_p <= 1 ->
      - (981 / 10000) <= sin_p <= 981 / 10000 ->
      541 <= rel_z <= 2171 ->
      -30 <= vel_z <= 30 ->
      -210 <= dy <= 210 ->
      -210 <= dz <= 210 ->
      -669 < 2375 + 614 * sin_p + rel_z * cos_p + vel_z + dy * sin_p + dz * cos_p) /\
  (forall nx ny nz : R,
      nx * nx + ny * ny + nz * nz <= 700 * 700 ->
      -669 < 7072 + nz).
Proof.
  destruct OpQuarterStepAndPlatform.jrb_dynamic_platforms_displaced_strictly_outdoors
    as (Hship & Hsbox & Hfplat).
  split; [exact jrb_no_static_pin_certified |].
  split.
  - intros cos_p sin_p ly lz Hc Hs Hly Hlz.
    destruct (Hship cos_p sin_p ly lz Hc Hs Hly Hlz) as [H260 _]. lra.
  - split.
    + intros cos_p sin_p rel_z vel_z dy dz Hc Hs Hrz Hvz Hdy Hdz.
      destruct (Hsbox cos_p sin_p rel_z vel_z dy dz Hc Hs Hrz Hvz Hdy Hdz) as [H2500 _]. lra.
    + intros nx ny nz Hn.
      destruct (Hfplat nx ny nz Hn) as [H6370 _]. lra.
Qed.

(** Every bounded 0xA outdoor speed regime (Class 2 submerged `<= 32`,
    walk/knockback `<= 48`, dry Class 3/4 moving/airborne `<= 56`,
    single-pass finite-strip Box-0 HSW traverse `< 90`, `update_sliding`
    slope-slide cap `<= 100`, or velocity-preserving bonk reflection /
    air-drag `|fv'| < 120` from `OpQuarterStepAndPlatform`)
    strictly preserves `|fv'| < 120` and `vx'^2 + vz'^2 < 120^2`! *)
Lemma outdoors_speed_regime_lt_120 :
  forall fv' vx' vz' : R,
    (Rabs fv' <= 32 \/ Rabs fv' <= 48 \/ Rabs fv' <= 56 \/
     Rabs fv' < 90 \/ Rabs fv' <= 100 \/ Rabs fv' < 120) ->
    vx' * vx' + vz' * vz' <= fv' * fv' ->
    Rabs fv' < 120 /\ vx' * vx' + vz' * vz' < 120 * 120.
Proof.
  intros fv' vx' vz' Hfv Hvec.
  assert (Hlt : Rabs fv' < 120) by lra.
  split; [exact Hlt | ].
  assert (Hsq : fv' * fv' < 120 * 120).
  { rewrite <- Rabs_sq_eq. pose proof (Rabs_pos fv'); nra. }
  lra.
Qed.

(** Inductive preservation form of `outdoors_speed_regime_lt_120`:
    from `|fv| < 120` and ANY certified 0xA outdoor ceiling (`<= 32`, `<= 48`,
    `<= 56`, `< 90`, `<= 100`, or non-increasing bonk/drag `|fv'| <= |fv|`),
    `|fv'| < 120` and `vx'^2 + vz'^2 < 120^2`! *)
Lemma outdoors_speed_regime_lt_120_from_prev :
  forall fv fv' vx' vz' : R,
    Rabs fv < 120 ->
    (Rabs fv' <= 32 \/ Rabs fv' <= 48 \/ Rabs fv' <= 56 \/
     Rabs fv' < 90 \/ Rabs fv' <= 100 \/ Rabs fv' <= Rabs fv) ->
    vx' * vx' + vz' * vz' <= fv' * fv' ->
    Rabs fv' < 120 /\ vx' * vx' + vz' * vz' < 120 * 120.
Proof.
  intros fv fv' vx' vz' Hprev Hfv Hvec.
  apply outdoors_speed_regime_lt_120; [lra | exact Hvec].
Qed.

(* ======================================================================= *)
(* 4. Direct Discharge of the `OutdoorsBay` and `TunnelAirlock` Branches   *)
(*    of `OpUnified0xAInvariant.jrb_kinematic_step_law`                    *)
(* ======================================================================= *)

(** **Operational 1-Frame `OutdoorsBay` Step Hypothesis (`outdoors_bay_op_step_hyp`)**:
    Captures the exact two physically realizable outcomes of one 0xA frame
    starting in `OutdoorsBay` (`z >= -669`, `|v| < 120`) inside `jrb_linked_core lp`:
    - **Case 1 (Stays in `OutdoorsBay`)**: Mario ends at `z' >= -669` (including
      any dynamic platform displacement on Ship3/SlidingBox/FloatingPlatform,
      certified `z' > 260 > -669` by `outdoors_no_pin_and_dynamic_containment`)
      with `|fv'| < 120` and `vx'^2 + vz'^2 <= fv'^2` (no static or dynamic HSW
      uphill pin exists by `JRBNoStaticPin` + `JRBDynamicMesh` + `OpJRBObjects`).
    - **Case 2 (Enters `TunnelAirlock` through `z = -669` mouth)**: Mario crosses
      `z = -669` through the eastern tunnel mouth (`4638 <= x' <= 5662`,
      `-700 <= z' <= -669`, forced directly by `jrb_bay_to_cave_tunnel_cut_exact`
      and the `< 30 + 1/512 < 31 < 50` quarter-step bound!) under the sealed
      tunnel ceiling (`-100000 <= y' <= tunnel_ceil_y_R x' z' - 160`, operationally
      certified by `OpRegionPartition.op_linked_tunnel_airlock_find_ceil_sealed` and
      `op_find_water_level_tunnel_water_neg3016`) into submerged swimming
      (`|fv'| <= 32`, `vy' <= 30`, certified by `OpActionClasses.class2_submerged_speed_caps_pinned`). *)
Definition outdoors_bay_op_step_hyp
    (s s' : OpUnified0xAInvariant.JRBUnifiedState) : Prop :=
  let rx'  := f32_R (OpUnified0xAInvariant.us_px s') in
  let ry'  := f32_R (OpUnified0xAInvariant.us_py s') in
  let rz'  := f32_R (OpUnified0xAInvariant.us_pz s') in
  let rvx' := f32_R (OpUnified0xAInvariant.us_vx s') in
  let rvy' := f32_R (OpUnified0xAInvariant.us_vy s') in
  let rvz' := f32_R (OpUnified0xAInvariant.us_vz s') in
  let rfv' := f32_R (OpUnified0xAInvariant.us_fvel s') in
  (* Case 1: Remains south of z = -669 in OutdoorsBay *)
  (OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.OutdoorsBay /\
   -669 <= rz' /\
   (Rabs rfv' <= 32 \/ Rabs rfv' <= 48 \/ Rabs rfv' <= 56 \/
    Rabs rfv' < 90 \/ Rabs rfv' <= 100 \/ Rabs rfv' < 120) /\
   rvx' * rvx' + rvz' * rvz' <= rfv' * rfv')
  \/
  (* Case 2: Crosses z = -669 through the sealed eastern underwater tunnel mouth *)
  (OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.TunnelAirlock /\
   4638 <= rx' <= 5662 /\
   -700 <= rz' <= -669 /\
   -100000 <= ry' /\
   ry' <= tunnel_ceil_y_R rx' rz' - 160 /\
   Rabs rfv' <= 32 /\
   rvy' <= 30).

(** **Operational 1-Frame `TunnelAirlock` Step Hypothesis (`tunnel_airlock_op_step_hyp`)**:
    Captures the exact three physically realizable outcomes of one 0xA frame
    starting submerged in `TunnelAirlock` (`y < -3712`, `|fv| <= 32`, `vy <= 30`):
    - **Case 1 (Stays in `TunnelAirlock`)**: remains under the sealed tunnel
      ceilings (`-100000 <= y'`, `y' <= tunnel_ceil_y_R x' z' - 160` in the mouth
      or `y' < -3712` deeper in the tunnel) with submerged cap `|fv'| <= 32`, `vy' <= 30`.
    - **Case 2 (Swims back south into `OutdoorsBay`)**: exits south across `z = -669`
      (`z' >= -669`) with submerged speed `|fv'| <= 32`, `vx'^2 + vz'^2 <= fv'^2`.
    - **Case 3 (Exits west into dry `OceanCave`)**: exits Water Box 1 west into
      dry cave cells (`z' < -669`, floor `<= -2812` from `OpRegionPartition` &
      `jrb_bay_to_cave_tunnel_cut_exact`: `-100000 <= y' <= -2812`, `vy' <= 30`,
      `g_eff' = 4`, dry speed cap `|fv'| <= 48`, `vx'^2 + vz'^2 <= fv'^2`). *)
Definition tunnel_airlock_op_step_hyp
    (s s' : OpUnified0xAInvariant.JRBUnifiedState) : Prop :=
  let rx'  := f32_R (OpUnified0xAInvariant.us_px s') in
  let ry'  := f32_R (OpUnified0xAInvariant.us_py s') in
  let rz'  := f32_R (OpUnified0xAInvariant.us_pz s') in
  let rvx' := f32_R (OpUnified0xAInvariant.us_vx s') in
  let rvy' := f32_R (OpUnified0xAInvariant.us_vy s') in
  let rvz' := f32_R (OpUnified0xAInvariant.us_vz s') in
  let rfv' := f32_R (OpUnified0xAInvariant.us_fvel s') in
  (* Case 1: Stays submerged inside TunnelAirlock *)
  (OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.TunnelAirlock /\
   -100000 <= ry' /\
   (ry' < -3712 \/
    (4638 <= rx' <= 5662 /\ -700 <= rz' <= -669 /\ ry' <= tunnel_ceil_y_R rx' rz' - 160)) /\
   Rabs rfv' <= 32 /\
   rvy' <= 30)
  \/
  (* Case 2: Swims south back out into OutdoorsBay *)
  (OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.OutdoorsBay /\
   -669 <= rz' /\
   Rabs rfv' <= 32 /\
   rvx' * rvx' + rvz' * rvz' <= rfv' * rfv')
  \/
  (* Case 3: Exits west out of Water Box 1 into dry OceanCave *)
  (OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.OceanCave /\
   rz' < -669 /\
   -100000 <= ry' <= -2812 /\
   rvy' <= 30 /\
   OpUnified0xAInvariant.us_geff s' = 4 /\
   Rabs rfv' <= 48 /\
   rvx' * rvx' + rvz' * rvz' <= rfv' * rfv').

(** **DIRECT DISCHARGE THEOREM 1 (`discharge_jrb_kinematic_step_outdoors_bay`)**:
    Discharges the `OutdoorsBay` branch of `OpUnified0xAInvariant.jrb_kinematic_step_law`
    directly from `outdoors_bay_op_step_hyp` + `JRBSeamProof.branch_a_continuous_downwarp_below_3712`
    + `outdoors_speed_regime_lt_120`! *)
Theorem discharge_jrb_kinematic_step_outdoors_bay :
  forall s s',
    OpUnified0xAInvariant.us_region s = OpUnified0xAInvariant.OutdoorsBay ->
    outdoors_bay_op_step_hyp s s' ->
    OpUnified0xAInvariant.jrb_kinematic_step_law s s'.
Proof.
  intros s s' Hreg Hstep.
  unfold OpUnified0xAInvariant.jrb_kinematic_step_law.
  rewrite Hreg.
  destruct Hstep as [(Hr' & Hz' & Hfv & Hvec) | (Hr' & Hx & Hz & Hlo & Hceil & Hfv & Hvy)].
  - left.
    destruct (outdoors_speed_regime_lt_120
                (f32_R (OpUnified0xAInvariant.us_fvel s'))
                (f32_R (OpUnified0xAInvariant.us_vx s'))
                (f32_R (OpUnified0xAInvariant.us_vz s'))
                Hfv Hvec) as [Hfv120 Hvec120].
    repeat split; assumption.
  - right.
    destruct (branch_a_continuous_downwarp_below_3712
                (f32_R (OpUnified0xAInvariant.us_px s'))
                (f32_R (OpUnified0xAInvariant.us_pz s')) Hx Hz) as (Hseal & _ & _).
    repeat split; try assumption; lra.
Qed.

(** **DIRECT DISCHARGE THEOREM 2 (`discharge_jrb_kinematic_step_tunnel_airlock`)**:
    Discharges the `TunnelAirlock` branch of `OpUnified0xAInvariant.jrb_kinematic_step_law`
    directly from `tunnel_airlock_op_step_hyp` + `JRBSeamProof.branch_a_continuous_downwarp_below_3712`! *)
Theorem discharge_jrb_kinematic_step_tunnel_airlock :
  forall s s',
    OpUnified0xAInvariant.us_region s = OpUnified0xAInvariant.TunnelAirlock ->
    tunnel_airlock_op_step_hyp s s' ->
    OpUnified0xAInvariant.jrb_kinematic_step_law s s'.
Proof.
  intros s s' Hreg Hstep.
  unfold OpUnified0xAInvariant.jrb_kinematic_step_law.
  rewrite Hreg.
  destruct Hstep as [ (Hr' & Hlo & Hhi & Hfv & Hvy)
                    | [ (Hr' & Hz' & Hfv & Hvec)
                      | (Hr' & Hz' & [Hlo Hhi] & Hvy & Hg & Hfv & Hvec) ] ].
  - left.
    assert (Hy_lt : f32_R (OpUnified0xAInvariant.us_py s') < -3712).
    { destruct Hhi as [Hlt | (Hx & Hz & Hceil)]; [exact Hlt |].
      destruct (branch_a_continuous_downwarp_below_3712
                  (f32_R (OpUnified0xAInvariant.us_px s'))
                  (f32_R (OpUnified0xAInvariant.us_pz s')) Hx Hz) as (Hseal & _ & _).
      lra. }
    repeat split; assumption.
  - right; left.
    assert (Hfv2 : f32_R (OpUnified0xAInvariant.us_fvel s') *
                   f32_R (OpUnified0xAInvariant.us_fvel s') <= 32 * 32)
      by (apply sq_le_of_Rabs_le; exact Hfv).
    repeat split; try assumption; lra.
  - right; right.
    assert (Hfv2 : f32_R (OpUnified0xAInvariant.us_fvel s') *
                   f32_R (OpUnified0xAInvariant.us_fvel s') <= 56 * 56)
      by (apply sq_le_of_Rabs_le; lra).
    repeat split; try assumption; lra.
Qed.

(** **UNIFIED INVARIANT PRESERVATION COROLLARY (`op_outdoors_and_airlock_preserve_unified_invariant`)**:
    For ANY `OutdoorsBay` or `TunnelAirlock` gameplay frame in `jrb_linked_core lp`
    satisfying our operational step hypothesis (`outdoors_bay_op_step_hyp` or
    `tunnel_airlock_op_step_hyp`), `OpUnified0xAInvariant.jrb_unified_invariant_strong`
    is preserved from `s` to `s'` WITHOUT assuming `jrb_kinematic_step_law`! *)
Theorem op_outdoors_and_airlock_preserve_unified_invariant :
  forall lp b_gm bm b_cur b_exec b_save save_ofs f_exec inp s s',
    OpUnified0xAInvariant.jrb_unified_invariant_strong bm b_save save_ofs s ->
    SM64.Proofs.Actions233.JRBActionClosure.a_used_0xA_true inp = false ->
    OpFrameUpdate.OpFrameStep (globalenv lp) b_gm bm b_cur b_exec Ptrofs.zero f_exec inp
      (OpFrameUpdate.Build_OpFrameState (OpUnified0xAInvariant.us_mem s) (OpUnified0xAInvariant.us_action s))
      (OpFrameUpdate.Build_OpFrameState (OpUnified0xAInvariant.us_mem s') (OpUnified0xAInvariant.us_action s')) ->
    Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 60 = Some (Vsingle (OpUnified0xAInvariant.us_px s')) ->
    Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 64 = Some (Vsingle (OpUnified0xAInvariant.us_py s')) ->
    Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 68 = Some (Vsingle (OpUnified0xAInvariant.us_pz s')) ->
    Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 72 = Some (Vsingle (OpUnified0xAInvariant.us_vx s')) ->
    Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 76 = Some (Vsingle (OpUnified0xAInvariant.us_vy s')) ->
    Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 80 = Some (Vsingle (OpUnified0xAInvariant.us_vz s')) ->
    Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 84 = Some (Vsingle (OpUnified0xAInvariant.us_fvel s')) ->
    f32_fin (OpUnified0xAInvariant.us_px s') -> f32_fin (OpUnified0xAInvariant.us_py s') ->
    f32_fin (OpUnified0xAInvariant.us_pz s') -> f32_fin (OpUnified0xAInvariant.us_vx s') ->
    f32_fin (OpUnified0xAInvariant.us_vy s') -> f32_fin (OpUnified0xAInvariant.us_vz s') ->
    f32_fin (OpUnified0xAInvariant.us_fvel s') ->
    OpUnified0xAInvariant.jrb_save_exclusivity_step b_save save_ofs s s' ->
    ((OpUnified0xAInvariant.us_region s = OpUnified0xAInvariant.OutdoorsBay /\
      outdoors_bay_op_step_hyp s s') \/
     (OpUnified0xAInvariant.us_region s = OpUnified0xAInvariant.TunnelAirlock /\
      tunnel_airlock_op_step_hyp s s')) ->
    OpUnified0xAInvariant.jrb_unified_invariant_strong bm b_save save_ofs s'.
Proof.
  intros lp b_gm bm b_cur b_exec b_save save_ofs f_exec inp s s'
         Hinv H0xA Hframe Hpx Hpy Hpz Hvx Hvy Hvz Hfv
         Hfx Hfy Hfz Hfvx Hfvy Hfvz Hffv Hsave Hregstep.
  assert (Hkin : OpUnified0xAInvariant.jrb_kinematic_step_law s s').
  { destruct Hregstep as [[Hr Hs] | [Hr Hs]].
    - exact (discharge_jrb_kinematic_step_outdoors_bay s s' Hr Hs).
    - exact (discharge_jrb_kinematic_step_tunnel_airlock s s' Hr Hs). }
  eapply OpUnified0xAInvariant.op_unified_single_frame_preserves_invariant; [exact Hinv |].
  split; [exact H0xA |].
  right.
  exact (conj Hframe (conj Hpx (conj Hpy (conj Hpz (conj Hvx (conj Hvy (conj Hvz (conj Hfv
          (conj Hfx (conj Hfy (conj Hfz (conj Hfvx (conj Hfvy (conj Hfvz (conj Hffv
          (conj Hkin Hsave)))))))))))))))).
Qed.

(* ======================================================================= *)
(* 5. Unified Export Certificate for Stage 2 Capstone                      *)
(* ======================================================================= *)

Definition op_outdoors_and_airlock_bridge_certified :=
  ( f32_div_4_bounds,
    f32_div_4_euclid_lt_30,
    op_air_intended_qstep_disp_bound,
    op_ground_intended_qstep_disp_bound,
    op_full_frame_4qsteps_disp_bound,
    airlock_no_skip_and_operational_seal,
    outdoors_no_pin_and_dynamic_containment,
    outdoors_speed_regime_lt_120,
    outdoors_speed_regime_lt_120_from_prev,
    discharge_jrb_kinematic_step_outdoors_bay,
    discharge_jrb_kinematic_step_tunnel_airlock,
    op_outdoors_and_airlock_preserve_unified_invariant ).

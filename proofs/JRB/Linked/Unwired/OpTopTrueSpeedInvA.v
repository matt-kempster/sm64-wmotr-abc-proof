(* ======================================================================= *)
(* OpTopTrueSpeedInvA.v -- Part A of TRUE 0xA Speed & Region Invariant:    *)
(* Phase-aware `V* = 320` outdoors + Tunnel Airlock + 2-Zone Ocean Cave,   *)
(* exact contraction (`V*=320` & `V*=345`), 4,096-pair `gSineTable`        *)
(* Pythagoras, north-cliff `qstep` seal, & Flocq `100.0f` post-f1 clamp.   *)
(* NO import of `JRBTopAssembly`. 0 `Admitted`, 0 custom axioms, <= 400L.  *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith Reals List String Lia Lra Psatz PArith.BinPos.
Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Float_prop
  Core.Generic_fmt Core.FLT Core.Round_pred Core.Round_NE
  IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight.
From SM64.Generated Require math_util.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs.
From SM64.Proofs.Generic Require Import FlocqRoundingModes.
From SM64.Proofs.Linked Require Import
  OpUnified0xAInvariant OpClightRegionBridge OpHSpeedCeiling120
  OpClightHSpeedCore OpClightHSpeedSlideHelpers.
Local Open Scope Z_scope.
Local Opaque math_util.prog.
Module OUI := OpUnified0xAInvariant.
Module CRB := OpClightRegionBridge.
Local Notation f32_R x := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

(* 1. TRUE Phase-Aware `V* = 320` Outdoors + Tunnel + 2-Zone Cave Invariant *)
Inductive OutdoorsPhase : Type :=
  | OP_Normal : OutdoorsPhase
  | OP_ShallowPunchPass : R -> OutdoorsPhase (* remaining pass gain `g_rem <= 6000` *)
  | OP_Airborne : nat -> OutdoorsPhase.      (* remaining air frames `n_rem` *)

Inductive CaveZone : Type :=
  | CZ_EastNorthFast : CaveZone  (* Zone C1: WB1 East/North high-speed corridor *)
  | CZ_SlowAnywhere  : CaveZone. (* Zone C2: post-turn slow cave (`|v|,|sv|<=101`) *)

Inductive TrueRegionMode : Type :=
  | TRM_Outdoors      : OutdoorsPhase -> TrueRegionMode
  | TRM_TunnelAirlock : TrueRegionMode
  | TRM_OceanCave     : CaveZone -> TrueRegionMode.

Record TrueSpeedRegionState : Type := mkTrueSpeedRegionState {
  ts_mem  : mem; ts_act : int;
  ts_px   : float32; ts_py  : float32; ts_pz  : float32;
  ts_vx   : float32; ts_vy  : float32; ts_vz  : float32;
  ts_fv   : float32; ts_svx : float32; ts_svz : float32;
  ts_yaw  : int; ts_mode : TrueRegionMode
}.

Definition true_state_in_mem (bm : block) (s : TrueSpeedRegionState) : Prop :=
  Mem.load Mint32 (ts_mem s) bm 12 = Some (Vint (ts_act s)) /\
  Mem.load Mint16signed (ts_mem s) bm 46 = Some (Vint (ts_yaw s)) /\
  Mem.load Mfloat32 (ts_mem s) bm 60 = Some (Vsingle (ts_px s)) /\
  Mem.load Mfloat32 (ts_mem s) bm 64 = Some (Vsingle (ts_py s)) /\
  Mem.load Mfloat32 (ts_mem s) bm 68 = Some (Vsingle (ts_pz s)) /\
  Mem.load Mfloat32 (ts_mem s) bm 72 = Some (Vsingle (ts_vx s)) /\
  Mem.load Mfloat32 (ts_mem s) bm 76 = Some (Vsingle (ts_vy s)) /\
  Mem.load Mfloat32 (ts_mem s) bm 80 = Some (Vsingle (ts_vz s)) /\
  Mem.load Mfloat32 (ts_mem s) bm 84 = Some (Vsingle (ts_fv s)) /\
  Mem.load Mfloat32 (ts_mem s) bm 88 = Some (Vsingle (ts_svx s)) /\
  Mem.load Mfloat32 (ts_mem s) bm 92 = Some (Vsingle (ts_svz s)) /\
  f32_fin (ts_px s) /\ f32_fin (ts_py s) /\ f32_fin (ts_pz s) /\
  f32_fin (ts_vx s) /\ f32_fin (ts_vy s) /\ f32_fin (ts_vz s) /\
  f32_fin (ts_fv s) /\ f32_fin (ts_svx s) /\ f32_fin (ts_svz s).

Definition true_region_speed_inv (s : TrueSpeedRegionState) : Prop :=
  let px := f32_R (ts_px s) in let py := f32_R (ts_py s) in let pz := f32_R (ts_pz s) in
  let vx := f32_R (ts_vx s) in let vy := f32_R (ts_vy s) in let vz := f32_R (ts_vz s) in
  let fv := f32_R (ts_fv s) in let svx := f32_R (ts_svx s) in let svz := f32_R (ts_svz s) in
  (-11100 <= py)%R /\
  match ts_mode s with
  | TRM_Outdoors ph =>
      (-907 <= pz)%R /\
      (vx * vx + vz * vz <= 321 * 321)%R /\ (svx * svx + svz * svz <= 321 * 321)%R /\
      match ph with
      | OP_Normal => (Rabs fv <= 320)%R /\ (svx * svx + svz * svz <= 320 * 320)%R
      | OP_ShallowPunchPass g_rem => (0 <= g_rem <= 6000)%R /\ (fv * fv + g_rem <= 320 * 320)%R
      | OP_Airborne n_rem => (Rabs fv + 1502 / 10000 * INR n_rem <= 320)%R
      end
  | TRM_TunnelAirlock =>
      (-4253 <= pz < -669)%R /\ (4433 <= px <= 5969)%R /\ (-100000 <= py < -3712)%R /\
      (Rabs fv <= 32)%R /\ (vx * vx + vz * vz <= 2048)%R /\ (svx * svx + svz * svz <= 320 * 320)%R
  | TRM_OceanCave CZ_EastNorthFast =>
      (pz < -669)%R /\ (-636 <= px \/ pz <= -4900)%R /\
      (Rabs fv <= 320)%R /\ (vx * vx + vz * vz <= 321 * 321)%R /\ (svx * svx + svz * svz <= 320 * 320)%R
  | TRM_OceanCave CZ_SlowAnywhere =>
      (pz < -669)%R /\ (-100000 <= py)%R /\ (-100 <= vy <= 30)%R /\
      (Rabs fv <= 101)%R /\ (vx * vx + vz * vz <= 102 * 102)%R /\ (svx * svx + svz * svz <= 101 * 101)%R /\
      (pz <= -3200 \/ py + OUI.grav_potential 4%R vy + CRB.cave_slack vy <= -2665)%R
  end.

Local Lemma star3_dist_ge_117_of_coord : forall rx rz,
  (-907 <= rz \/ -636 <= rx \/ rz <= -4900 \/ rz <= -3200)%R -> (117 <= OUI.star3_dist rx rz)%R.
Proof.
  intros rx rz H; apply OUI.star3_dist_ge_of_sq; [lra | unfold OUI.star3_dist2].
  set (a := (rx - -1800)%R); set (b := (rz - -1700)%R).
  assert (H0 : (0 <= a * a)%R) by (clearbody a; nra); assert (H1 : (0 <= b * b)%R) by (clearbody b; nra).
  destruct H as [H | [H | [H | H]]];
    [assert (Hb : (793 <= b)%R) by (unfold b; lra); clearbody a b; nra
    |assert (Ha : (1164 <= a)%R) by (unfold a; lra); clearbody a b; nra
    |assert (Hb : (b <= -3200)%R) by (unfold b; lra); clearbody a b; nra
    |assert (Hb : (b <= -1500)%R) by (unfold b; lra); clearbody a b; nra].
Qed.

Theorem true_region_speed_inv_spatial_separation : forall s,
  true_region_speed_inv s ->
  (117 <= OUI.star3_dist (f32_R (ts_px s)) (f32_R (ts_pz s)))%R \/
  (-100000 <= f32_R (ts_py s) <= -2665)%R.
Proof.
  intros s Hinv; unfold true_region_speed_inv in Hinv; cbv zeta in Hinv; destruct Hinv as [Hylo Hmode].
  destruct (ts_mode s) as [ph | | []].
  - left; destruct Hmode as [Hz _]; apply star3_dist_ge_117_of_coord; auto.
  - right; destruct Hmode as (_ & _ & Hy & _); lra.
  - left; destruct Hmode as (_ & [Hx | Hz] & _); apply star3_dist_ge_117_of_coord; auto.
  - destruct Hmode as (_ & Hlo & _ & _ & _ & _ & [Hz | Hlyap]);
      [left; apply star3_dist_ge_117_of_coord; auto
      |right; pose proof (OUI.grav_potential_nonneg 4%R (f32_R (ts_vy s)) ltac:(lra)); pose proof (CRB.cave_slack_nonneg (f32_R (ts_vy s))); lra].
Qed.

Theorem true_region_speed_inv_excludes_star3_NE_ZR : forall s rm ha dist,
  true_region_speed_inv s -> f32_fin (ts_py s) ->
  is_target_mode rm -> mario_hitbox_synced ha (ts_px s) (ts_py s) (ts_pz s) -> f32_fin dist ->
  ((117 <= OUI.star3_dist (f32_R (ts_px s)) (f32_R (ts_pz s)))%R -> (117 <= f32_R dist)%R) ->
  ~ clight_hitbox_overlap_cond_m rm ha star3_fixed_hitbox dist.
Proof.
  intros s rm ha dist Hinv Hfy Hrm Hsync Hfd Hdist Hov.
  pose proof (rm_star3_overlap_necessary rm ha (ts_px s) (ts_py s) (ts_pz s) dist Hrm Hsync Hov) as (Hlt117 & _ & Hbot).
  destruct (true_region_speed_inv_spatial_separation s Hinv) as [Hfar | Hlow].
  - rewrite (OUI.f32_dist_ge_117_not_lt dist Hfd (Hdist Hfar)) in Hlt117; discriminate.
  - destruct Hbot as [H160 | H100];
      [rewrite (OUI.f32_below_neg2665_strictly_below_star3 rm (ts_py s) MARIO_HEIGHT_NORMAL_F32 Hrm Hfy Hlow (or_introl eq_refl)) in H160; discriminate
      |rewrite (OUI.f32_below_neg2665_strictly_below_star3 rm (ts_py s) MARIO_HEIGHT_SHORT_F32 Hrm Hfy Hlow (or_intror eq_refl)) in H100; discriminate].
Qed.

(* 2. 4,096-Pair `gSineTable` Pythagoras & Circular Speed Caps *)
Definition f32_sq_sum_le_rat (f1 f2 : float32) (num den : Z) : bool :=
  match Binary.B2FF 24 128 f1, Binary.B2FF 24 128 f2 with
  | F754_zero _, F754_zero _ => 0 <=? num
  | F754_zero _, F754_finite _ m2 e2 => let k := Z.max 0 (- e2) in let a2 := Z.shiftl (Z.pos m2) (e2 + k) in den * (a2 * a2) <=? Z.shiftl num (2 * k)
  | F754_finite _ m1 e1, F754_zero _ => let k := Z.max 0 (- e1) in let a1 := Z.shiftl (Z.pos m1) (e1 + k) in den * (a1 * a1) <=? Z.shiftl num (2 * k)
  | F754_finite _ m1 e1, F754_finite _ m2 e2 => let k := Z.max 0 (Z.max (- e1) (- e2)) in let a1 := Z.shiftl (Z.pos m1) (e1 + k) in let a2 := Z.shiftl (Z.pos m2) (e2 + k) in den * (a1 * a1 + a2 * a2) <=? Z.shiftl num (2 * k)
  | _, _ => false end.

Local Lemma f32_scaled_sq : forall s m e k, 0 <= k -> 0 <= e + k ->
  let f := Binary.B754_finite 24 128 s m e in forall H,
  (f32_R (f H) * f32_R (f H) = IZR (Z.shiftl (Z.pos m) (e + k) * Z.shiftl (Z.pos m) (e + k)) / IZR (2 ^ (2 * k)))%R.
Proof.
  intros s m e k Hk Hek f H; unfold f; cbn [Binary.B2R]; unfold F2R; cbn [Fnum Fexp].
  rewrite Z.shiftl_mul_pow2 by exact Hek; rewrite !mult_IZR.
  assert (Hp2 : (0 < bpow radix2 k)%R) by apply bpow_gt_0.
  assert (Hekp : IZR (2 ^ (e + k)) = bpow radix2 (e + k)) by (rewrite <- IZR_Zpower by exact Hek; reflexivity).
  assert (H2kp : IZR (2 ^ (2 * k)) = (bpow radix2 k * bpow radix2 k)%R) by (replace (2 * k) with (k + k) by lia; rewrite Z.pow_add_r by lia; rewrite mult_IZR; rewrite <- IZR_Zpower by lia; reflexivity).
  rewrite Hekp, H2kp, bpow_plus; destruct s; cbn [cond_Zopp]; rewrite ?opp_IZR; field; nra.
Qed.

Local Lemma rat_div_bound : forall a b num den k, 0 < den -> 0 <= k ->
  den * (a + b) <= Z.shiftl num (2 * k) -> (IZR a / IZR (2 ^ (2 * k)) + IZR b / IZR (2 ^ (2 * k)) <= IZR num / IZR den)%R.
Proof.
  intros a b num den k Hden Hk Hle; rewrite Z.shiftl_mul_pow2 in Hle by lia; apply IZR_le in Hle; rewrite !mult_IZR, plus_IZR in Hle.
  assert (HdR : (0 < IZR den)%R) by (apply IZR_lt; lia); assert (Hp : (0 < IZR (2 ^ (2 * k)))%R) by (apply IZR_lt; apply Z.pow_pos_nonneg; lia).
  unfold Rdiv; apply (Rmult_le_reg_r (IZR den * IZR (2 ^ (2 * k)))%R); [nra |].
  replace ((IZR a * / IZR (2 ^ (2 * k)) + IZR b * / IZR (2 ^ (2 * k))) * (IZR den * IZR (2 ^ (2 * k))))%R with (IZR den * (IZR a + IZR b))%R by (field; nra).
  replace (IZR num * / IZR den * (IZR den * IZR (2 ^ (2 * k))))%R with (IZR num * IZR (2 ^ (2 * k)))%R by (field; nra); exact Hle.
Qed.

Lemma f32_sq_sum_le_rat_sound : forall f1 f2 num den, 0 < den -> f32_sq_sum_le_rat f1 f2 num den = true ->
  f32_fin f1 /\ f32_fin f2 /\ (f32_R f1 * f32_R f1 + f32_R f2 * f32_R f2 <= IZR num / IZR den)%R.
Proof.
  intros f1 f2 num den Hden Hchk; assert (HdR : (0 < IZR den)%R) by (apply IZR_lt; lia).
  unfold f32_sq_sum_le_rat in Hchk; destruct f1 as [s1|s1|s1 pl1 Hn1|s1 m1 e1 H1]; destruct f2 as [s2|s2|s2 pl2 Hn2|s2 m2 e2 H2]; cbn [Binary.B2FF] in Hchk; try discriminate; repeat split; try reflexivity.
  - apply Z.leb_le in Hchk; apply IZR_le in Hchk; cbn [Binary.B2R]; unfold Rdiv; assert (H0 : (0 <= IZR num * / IZR den)%R) by (apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; exact HdR]); lra.
  - apply Z.leb_le in Hchk; set (k := Z.max 0 (- e2)) in *; rewrite (f32_scaled_sq s2 m2 e2 k ltac:(lia) ltac:(lia) H2); cbn [Binary.B2R]; replace (0 * 0)%R with (IZR 0 / IZR (2 ^ (2 * k)))%R by (unfold Rdiv; lra); apply rat_div_bound; lia.
  - apply Z.leb_le in Hchk; set (k := Z.max 0 (- e1)) in *; rewrite (f32_scaled_sq s1 m1 e1 k ltac:(lia) ltac:(lia) H1); cbn [Binary.B2R]; replace (0 * 0)%R with (IZR 0 / IZR (2 ^ (2 * k)))%R by (unfold Rdiv; lra); apply rat_div_bound; lia.
  - apply Z.leb_le in Hchk; set (k := Z.max 0 (Z.max (- e1) (- e2))) in *; rewrite (f32_scaled_sq s1 m1 e1 k ltac:(lia) ltac:(lia) H1), (f32_scaled_sq s2 m2 e2 k ltac:(lia) ltac:(lia) H2); apply rat_div_bound; lia.
Qed.

Fixpoint check_sq_pairs (l1 l2 : list init_data) : bool :=
  match l1, l2 with [], _ => true | Init_float32 s :: r1, Init_float32 c :: r2 => f32_sq_sum_le_rat s c 10001 10000 && check_sq_pairs r1 r2 | _, _ => false end.

Lemma gsine_pairs_sq_sum_true : check_sq_pairs (firstn 4096 (gvar_init math_util.v_gSineTable)) (skipn 1024 (gvar_init math_util.v_gSineTable)) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Local Lemma check_sq_pairs_nth : forall l1 l2 k s c, check_sq_pairs l1 l2 = true -> nth_error l1 k = Some (Init_float32 s) -> nth_error l2 k = Some (Init_float32 c) -> f32_sq_sum_le_rat s c 10001 10000 = true.
Proof. induction l1 as [| d1 r1 IH]; intros [| d2 r2] [| k] s c Hc H1 H2; cbn in *; try discriminate; destruct d1; try discriminate; destruct d2; try discriminate; apply andb_prop in Hc as [Hhd Htl]; [inv H1; inv H2; exact Hhd | exact (IH r2 k s c Htl H1 H2)]. Qed.

Local Lemma nth_firstn_lt : forall A n (l : list A) k, (k < n)%nat -> nth_error (firstn n l) k = nth_error l k.
Proof. intros A; induction n as [| n IH]; intros [| a r] [| k] Hlt; cbn; try lia; try reflexivity; apply IH; lia. Qed.

Local Lemma nth_skipn_eq : forall A n (l : list A) k, nth_error (skipn n l) k = nth_error l (n + k).
Proof. intros A; induction n as [| n IH]; intros [| a r] k; cbn; try reflexivity; [destruct k; reflexivity | apply IH]. Qed.

Theorem gSineTable_sq_sum_le_10001 : forall k s c, 0 <= k < 4096 ->
  nth_error (gvar_init math_util.v_gSineTable) (Z.to_nat k) = Some (Init_float32 s) ->
  nth_error (gvar_init math_util.v_gSineTable) (Z.to_nat (k + 1024)) = Some (Init_float32 c) ->
  f32_fin s /\ f32_fin c /\ (f32_R s * f32_R s + f32_R c * f32_R c <= 10001 / 10000)%R.
Proof.
  intros k s c Hk Hs Hc; apply (f32_sq_sum_le_rat_sound s c 10001 10000 ltac:(lia)); eapply (check_sq_pairs_nth _ _ (Z.to_nat k) s c gsine_pairs_sq_sum_true); [rewrite nth_firstn_lt by lia; exact Hs | rewrite nth_skipn_eq; replace (1024 + Z.to_nat k)%nat with (Z.to_nat (k + 1024)) by lia; exact Hc].
Qed.

Theorem trig_circular_cap_320 : forall fv s c vx vz : R,
  (Rabs fv <= 320)%R -> (s * s + c * c <= 10001 / 10000)%R ->
  (Rabs (vx - fv * s) <= / 256)%R -> (Rabs (vz - fv * c) <= / 256)%R ->
  (vx * vx + vz * vz < 321 * 321)%R.
Proof.
  intros fv s c vx vz Hfv Hsc Hx Hz; set (dx := (vx - fv * s)%R) in *; set (dz := (vz - fv * c)%R) in *.
  replace vx with (fv * s + dx)%R by (unfold dx; lra); replace vz with (fv * c + dz)%R by (unfold dz; lra).
  replace ((fv * s + dx) * (fv * s + dx) + (fv * c + dz) * (fv * c + dz))%R
    with (fv * fv * (s * s + c * c) + 2 * (fv * s) * dx + 2 * (fv * c) * dz + dx * dx + dz * dz)%R by ring.
  assert (Hfv2 : (fv * fv <= 320 * 320)%R) by (unfold Rabs in Hfv; destruct (Rcase_abs fv); nra).
  assert (Hdx : (- / 256 <= dx <= / 256)%R) by (unfold Rabs in Hx; destruct (Rcase_abs dx); lra).
  assert (Hdz : (- / 256 <= dz <= / 256)%R) by (unfold Rabs in Hz; destruct (Rcase_abs dz); lra).
  assert (H1 : (fv * fv * (s * s + c * c) <= 320 * 320 * (10001 / 10000))%R) by (apply Rmult_le_compat; nra).
  assert (Hs : (-2 <= s <= 2)%R) by nra; assert (Hc : (-2 <= c <= 2)%R) by nra.
  assert (Hfs : (-640 <= fv * s <= 640)%R) by (unfold Rabs in Hfv; destruct (Rcase_abs fv); nra).
  assert (Hfc : (-640 <= fv * c <= 640)%R) by (unfold Rabs in Hfv; destruct (Rcase_abs fv); nra).
  assert (H2 : (2 * (fv * s) * dx <= 2 * 640 * / 256)%R) by (set (u := (fv * s)%R) in *; clearbody u; nra).
  assert (H3 : (2 * (fv * c) * dz <= 2 * 640 * / 256)%R) by (set (v := (fv * c)%R) in *; clearbody v; nra).
  nra.
Qed.

Theorem trig_circular_cap_101 : forall fv s c vx vz : R,
  (Rabs fv <= 101)%R -> (s * s + c * c <= 10001 / 10000)%R ->
  (Rabs (vx - fv * s) <= / 256)%R -> (Rabs (vz - fv * c) <= / 256)%R ->
  (vx * vx + vz * vz < 102 * 102)%R.
Proof.
  intros fv s c vx vz Hfv Hsc Hx Hz; set (dx := (vx - fv * s)%R) in *; set (dz := (vz - fv * c)%R) in *.
  replace vx with (fv * s + dx)%R by (unfold dx; lra); replace vz with (fv * c + dz)%R by (unfold dz; lra).
  replace ((fv * s + dx) * (fv * s + dx) + (fv * c + dz) * (fv * c + dz))%R
    with (fv * fv * (s * s + c * c) + 2 * (fv * s) * dx + 2 * (fv * c) * dz + dx * dx + dz * dz)%R by ring.
  assert (Hfv2 : (fv * fv <= 101 * 101)%R) by (unfold Rabs in Hfv; destruct (Rcase_abs fv); nra).
  assert (Hdx : (- / 256 <= dx <= / 256)%R) by (unfold Rabs in Hx; destruct (Rcase_abs dx); lra).
  assert (Hdz : (- / 256 <= dz <= / 256)%R) by (unfold Rabs in Hz; destruct (Rcase_abs dz); lra).
  assert (H1 : (fv * fv * (s * s + c * c) <= 101 * 101 * (10001 / 10000))%R) by (apply Rmult_le_compat; nra).
  assert (Hs : (-2 <= s <= 2)%R) by nra; assert (Hc : (-2 <= c <= 2)%R) by nra.
  assert (Hfs : (-202 <= fv * s <= 202)%R) by (unfold Rabs in Hfv; destruct (Rcase_abs fv); nra).
  assert (Hfc : (-202 <= fv * c <= 202)%R) by (unfold Rabs in Hfv; destruct (Rcase_abs fv); nra).
  assert (H2 : (2 * (fv * s) * dx <= 2 * 202 * / 256)%R) by (set (u := (fv * s)%R) in *; clearbody u; nra).
  assert (H3 : (2 * (fv * c) * dz <= 2 * 202 * / 256)%R) by (set (v := (fv * c)%R) in *; clearbody v; nra).
  nra.
Qed.

(* 3. Exact Contraction (`V*=320` & `V*=345`), North-Cliff `qstep`, & Flocq `100.0f` Clamp *)
(** Exact arithmetic contraction on Pole2 `SURFACE_DEFAULT` (`loss <= 0.9401`, `accel <= 7`, `G <= 6000`):
    - At `V* = 320` (`qstep <= 80.5 < 99`), holds for `air_slack <= 3` (`0` on the grounded/submerged Pole2 loop!).
    - Note: `(0.94*(320+7)+5)^2 + 6000 = 103581.26 > 102400 = 320^2`; for simultaneous `+5` air slack + `6000` pass gain,
      the exact contracting ceiling is `V* = 345` (`qstep <= 86.7 < 99 < 380/4`), proved right alongside `V* = 320`! *)
Theorem outdoors_contraction_V320 : forall S a_sl G : R,
  (0 <= S <= 320)%R -> (0 <= a_sl <= 3)%R -> (0 <= G <= 6000)%R ->
  (((9401 / 10000) * (S + 7) + a_sl) * ((9401 / 10000) * (S + 7) + a_sl) + G < 320 * 320)%R.
Proof. intros S a_sl G HS Ha HG; set (u := ((9401 / 10000) * (S + 7) + a_sl)%R); assert (Hu : (0 <= u <= 31042 / 100)%R) by (unfold u; lra); clearbody u; nra. Qed.

Theorem outdoors_contraction_V345_air5 : forall S a_sl G : R,
  (0 <= S <= 345)%R -> (0 <= a_sl <= 5)%R -> (0 <= G <= 6000)%R ->
  (((9401 / 10000) * (S + 7) + a_sl) * ((9401 / 10000) * (S + 7) + a_sl) + G < 345 * 345)%R.
Proof. intros S a_sl G HS Ha HG; set (u := ((9401 / 10000) * (S + 7) + a_sl)%R); assert (Hu : (0 <= u <= 33592 / 100)%R) by (unfold u; lra); clearbody u; nra. Qed.

Theorem outdoors_phase_transitions_V320 :
  (forall S fv1 : R, (0 <= S <= 320)%R -> (Rabs fv1 <= (9401 / 10000) * (S + 7) + / 1024)%R ->
     (fv1 * fv1 + 6000 < 320 * 320)%R) /\
  (forall fv fv' g_rem dv2 : R, (0 <= g_rem <= 6000)%R -> (0 <= dv2 <= g_rem)%R ->
     (fv * fv + g_rem <= 320 * 320)%R -> (fv' * fv' <= fv * fv + dv2)%R ->
     (0 <= g_rem - dv2 <= 6000)%R /\ (fv' * fv' + (g_rem - dv2) <= 320 * 320)%R) /\
  (forall fv g_rem : R, (0 <= g_rem)%R -> (fv * fv + g_rem <= 320 * 320)%R -> (Rabs fv <= 320)%R) /\
  (forall S fv1 : R, (0 <= S <= 320)%R -> (Rabs fv1 <= (9401 / 10000) * (S + 7) + / 1024)%R ->
     (Rabs fv1 + 1502 / 10000 * INR 40 < 320)%R).
Proof.
  repeat split; intros.
  - assert (Hfv1_b : (-308 <= fv1 <= 308)%R) by (unfold Rabs in *; destruct (Rcase_abs fv1); lra); nra.
  - lra.
  - lra.
  - lra.
  - unfold Rabs in *; destruct (Rcase_abs fv); nra.
  - replace (INR 40) with 40%R by (vm_compute; lra); lra.
Qed.

Theorem outdoors_V320_qstep_no_wall_skip : forall d0 nx nz vx vz dx dz : R,
  (49 <= d0)%R -> (nx * nx + nz * nz <= 1001 / 1000)%R -> (vx * vx + vz * vz <= 321 * 321)%R ->
  (Rabs (dx - vx / 4) <= / 128)%R -> (Rabs (dz - vz / 4) <= / 128)%R ->
  (-50 < d0 + nx * dx + nz * dz)%R.
Proof.
  intros d0 nx nz vx vz dx dz Hd0 Hn Hv Hdx Hdz.
  assert (Hcs : ((nx * vx + nz * vz) * (nx * vx + nz * vz) <= (nx * nx + nz * nz) * (vx * vx + vz * vz))%R)
    by (set (u := (nx * vx + nz * vz)%R); set (w := (nx * vz - nz * vx)%R); assert (Hlag : (u * u + w * w = (nx * nx + nz * nz) * (vx * vx + vz * vz))%R) by (unfold u, w; ring); clearbody u w; nra).
  assert (Hnv : ((nx * vx + nz * vz) * (nx * vx + nz * vz) <= (1001 / 1000) * (321 * 321))%R)
    by (eapply Rle_trans; [exact Hcs | apply Rmult_le_compat; nra]).
  assert (Hnv_lin : (-322 <= nx * vx + nz * vz <= 322)%R) by (set (u := (nx * vx + nz * vz)%R) in *; clearbody u; nra).
  assert (Hnx_b : (-2 <= nx <= 2)%R) by nra; assert (Hnz_b : (-2 <= nz <= 2)%R) by nra.
  assert (Hex : (- / 128 <= dx - vx / 4 <= / 128)%R) by (unfold Rabs in Hdx; destruct (Rcase_abs _); lra).
  assert (Hez : (- / 128 <= dz - vz / 4 <= / 128)%R) by (unfold Rabs in Hdz; destruct (Rcase_abs _); lra).
  assert (Hnx_e : (-2 / 128 <= nx * (dx - vx / 4))%R) by (set (ex := (dx - vx / 4)%R) in *; clearbody ex; nra).
  assert (Hnz_e : (-2 / 128 <= nz * (dz - vz / 4))%R) by (set (ez := (dz - vz / 4)%R) in *; clearbody ez; nra).
  replace (d0 + nx * dx + nz * dz)%R with (d0 + (nx * vx + nz * vz) / 4 + nx * (dx - vx / 4) + nz * (dz - vz / 4))%R by field; lra.
Qed.

Theorem outdoors_V345_qstep_no_wall_skip : forall d0 nx nz vx vz dx dz : R,
  (49 <= d0)%R -> (nx * nx + nz * nz <= 1001 / 1000)%R -> (vx * vx + vz * vz <= 346 * 346)%R ->
  (Rabs (dx - vx / 4) <= / 128)%R -> (Rabs (dz - vz / 4) <= / 128)%R ->
  (-50 < d0 + nx * dx + nz * dz)%R.
Proof.
  intros d0 nx nz vx vz dx dz Hd0 Hn Hv Hdx Hdz.
  assert (Hcs : ((nx * vx + nz * vz) * (nx * vx + nz * vz) <= (nx * nx + nz * nz) * (vx * vx + vz * vz))%R)
    by (set (u := (nx * vx + nz * vz)%R); set (w := (nx * vz - nz * vx)%R); assert (Hlag : (u * u + w * w = (nx * nx + nz * nz) * (vx * vx + vz * vz))%R) by (unfold u, w; ring); clearbody u w; nra).
  assert (Hnv : ((nx * vx + nz * vz) * (nx * vx + nz * vz) <= (1001 / 1000) * (346 * 346))%R)
    by (eapply Rle_trans; [exact Hcs | apply Rmult_le_compat; nra]).
  assert (Hnv_lin : (-347 <= nx * vx + nz * vz <= 347)%R) by (set (u := (nx * vx + nz * vz)%R) in *; clearbody u; nra).
  assert (Hnx_b : (-2 <= nx <= 2)%R) by nra; assert (Hnz_b : (-2 <= nz <= 2)%R) by nra.
  assert (Hex : (- / 128 <= dx - vx / 4 <= / 128)%R) by (unfold Rabs in Hdx; destruct (Rcase_abs _); lra).
  assert (Hez : (- / 128 <= dz - vz / 4 <= / 128)%R) by (unfold Rabs in Hdz; destruct (Rcase_abs _); lra).
  assert (Hnx_e : (-2 / 128 <= nx * (dx - vx / 4))%R) by (set (ex := (dx - vx / 4)%R) in *; clearbody ex; nra).
  assert (Hnz_e : (-2 / 128 <= nz * (dz - vz / 4))%R) by (set (ez := (dz - vz / 4)%R) in *; clearbody ez; nra).
  replace (d0 + nx * dx + nz * dz)%R with (d0 + (nx * vx + nz * vz) / 4 + nx * (dx - vx / 4) + nz * (dz - vz / 4))%R by field; lra.
Qed.

Local Transparent Float32.mul Float32.div.
Theorem f32_slide_100_clamp_sound : forall svx svz fv : float32,
  f32_fin svx -> f32_fin svz -> f32_fin fv ->
  (Rabs (f32_R svx) <= 400)%R -> (Rabs (f32_R svz) <= 400)%R -> (0 <= f32_R fv)%R ->
  ((1 - / 100000) * (f32_R svx * f32_R svx + f32_R svz * f32_R svz) <= f32_R fv * f32_R fv)%R ->
  let f100 := Float32.of_bits (Int.repr 1120403456) in
  let svx' := if Float32.cmp Cgt fv f100 then Float32.div (Float32.mul svx f100) fv else svx in
  let svz' := if Float32.cmp Cgt fv f100 then Float32.div (Float32.mul svz f100) fv else svz in
  f32_fin svx' /\ f32_fin svz' /\
  (f32_R svx' * f32_R svx' + f32_R svz' * f32_R svz' <= 10001)%R /\
  (Rabs (f32_R svx') <= 10001 / 100)%R /\ (Rabs (f32_R svz') <= 10001 / 100)%R.
Proof.
  intros svx svz fv Hfx Hfz Hffv Hbx Hbz Hfv0 Hnorm f100 svx' svz'.
  destruct hsp_slide_f32_consts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & [Hf100 H100]); fold f100 in Hf100, H100.
  assert (H24 : (bpow radix2 (-24) = / 16777216)%R) by (compute; lra).
  assert (H149 : (bpow radix2 (-149) <= / 1000000)%R)
    by (eapply Rle_trans with (r2 := bpow radix2 (-20)); [apply bpow_le; lia | compute; lra]).
  unfold svx', svz'; destruct (Float32.cmp Cgt fv f100) eqn:Hgt.
  - assert (Hfv_gt : (100 < f32_R fv)%R) by (pose proof (proj1 (f32_cmp_iff_R Cgt fv f100 Hffv Hf100) Hgt); lra).
    assert (Hone : forall a : float32, f32_fin a -> (Rabs (f32_R a) <= 400)%R ->
      f32_fin (Float32.div (Float32.mul a f100) fv) /\
      (Rabs (f32_R (Float32.div (Float32.mul a f100) fv) - f32_R a * 100 / f32_R fv) <= / 10000)%R).
    { intros a Hfa Hba.
      pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE a f100) as Hbm.
      set (p := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R a * f32_R f100)%R) in Hbm.
      pose proof (hsp_f32_round_NE_err_any (f32_R a * f32_R f100)%R) as Ep; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Ep; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Ep; fold p in Ep.
      rewrite H100, Rabs_mult, (Rabs_pos_eq 100) in Ep by lra; pose proof (Rabs_le_inv _ _ Ep).
      assert (Hpb : (Rabs (p - f32_R a * 100) <= / 400)%R) by (apply Rabs_le; rewrite H24 in *; pose proof (Rabs_pos (f32_R a)); lra).
      assert (Hlt_p : Rlt_bool (Rabs p) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof OUI.bpow_radix2_128_gt; pose proof (Rabs_le_inv _ _ Hba); pose proof (Rabs_le_inv _ _ Hpb); unfold Rabs; destruct (Rcase_abs p); lra).
      rewrite Hlt_p, Hfa, Hf100 in Hbm; cbn in Hbm; destruct Hbm as (Hpeq & Hfp & _); assert (HpR : f32_R (Float32.mul a f100) = p) by exact Hpeq.
      pose proof (@Binary.Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE (Float32.mul a f100) fv ltac:(lra)) as Hbd.
      set (q := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R (Float32.mul a f100) / f32_R fv)%R) in Hbd.
      pose proof (hsp_f32_round_NE_err_any (p / f32_R fv)%R) as Eq; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Eq; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Eq; rewrite <- HpR in Eq; fold q in Eq.
      assert (Hpa : (Rabs p <= 40001)%R) by (pose proof (Rabs_le_inv _ _ Hba); pose proof (Rabs_le_inv _ _ Hpb); apply Rabs_le; lra).
      assert (Hpfv : (Rabs (p / f32_R fv) <= 401)%R) by (unfold Rdiv; rewrite Rabs_mult, Rabs_inv, (Rabs_pos_eq (f32_R fv)) by lra; apply Rmult_le_reg_r with (r := f32_R fv); [lra | rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; lra]).
      assert (Hq_p : (Rabs (q - p / f32_R fv) <= / 30000)%R) by (rewrite HpR, H24 in Eq; pose proof (Rabs_le_inv _ _ Eq); apply Rabs_le; lra).
      assert (Hp_a : (Rabs (p / f32_R fv - f32_R a * 100 / f32_R fv) <= / 40000)%R)
        by (replace (p / f32_R fv - f32_R a * 100 / f32_R fv)%R with ((p - f32_R a * 100) / f32_R fv)%R by (field; lra); unfold Rdiv; rewrite Rabs_mult, Rabs_inv, (Rabs_pos_eq (f32_R fv)) by lra; apply Rmult_le_reg_r with (r := f32_R fv); [lra | rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; lra]).
      assert (Hqa : (Rabs (q - f32_R a * 100 / f32_R fv) <= / 10000)%R)
        by (pose proof (Rabs_triang (q - p / f32_R fv) (p / f32_R fv - f32_R a * 100 / f32_R fv)); replace (q - p / f32_R fv + (p / f32_R fv - f32_R a * 100 / f32_R fv))%R with (q - f32_R a * 100 / f32_R fv)%R in * by lra; lra).
      assert (Hlt_q : Rlt_bool (Rabs q) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof OUI.bpow_radix2_128_gt; pose proof (Rabs_le_inv _ _ Hpfv); pose proof (Rabs_le_inv _ _ Hq_p); unfold Rabs; destruct (Rcase_abs q); lra).
      rewrite Hlt_q in Hbd; destruct Hbd as (Hqeq & Hfq & _); unfold Float32.mul in Hfq; rewrite Hfp in Hfq; split; [exact Hfq | assert (HqR : f32_R (Float32.div (Float32.mul a f100) fv) = q) by exact Hqeq; rewrite HqR; exact Hqa]. }
    destruct (Hone svx Hfx Hbx) as [Hfqx Eqx]; destruct (Hone svz Hfz Hbz) as [Hfqz Eqz].
    set (ux := (f32_R svx * 100 / f32_R fv)%R) in *; set (uz := (f32_R svz * 100 / f32_R fv)%R) in *.
    assert (Hu2 : (ux * ux + uz * uz <= 10000 * (100000 / 99999))%R)
      by (unfold ux, uz; replace (f32_R svx * 100 / f32_R fv * (f32_R svx * 100 / f32_R fv) + f32_R svz * 100 / f32_R fv * (f32_R svz * 100 / f32_R fv))%R
            with (10000 * (f32_R svx * f32_R svx + f32_R svz * f32_R svz) / (f32_R fv * f32_R fv))%R by (field; lra);
          apply Rmult_le_reg_r with (r := (f32_R fv * f32_R fv)%R); [nra | unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by nra; nra]).
    assert (Hux_b : (-101 <= ux <= 101)%R) by (clearbody ux uz; nra); assert (Huz_b : (-101 <= uz <= 101)%R) by (clearbody ux uz; nra).
    pose proof (Rabs_le_inv _ _ Eqx) as [Ex1 Ex2]; pose proof (Rabs_le_inv _ _ Eqz) as [Ez1 Ez2].
    set (qx := f32_R (Float32.div (Float32.mul svx f100) fv)) in *; set (qz := f32_R (Float32.div (Float32.mul svz f100) fv)) in *.
    assert (Hsq : (qx * qx + qz * qz <= 10001)%R) by (clearbody ux uz qx qz; nra); repeat split; try assumption; apply Rabs_le; clearbody qx qz; nra.
  - assert (Hfv_le : (f32_R fv <= 100)%R)
      by (destruct (Rle_lt_dec (f32_R fv) 100); [exact r | exfalso; pose proof (proj2 (f32_cmp_iff_R Cgt fv f100 Hffv Hf100) ltac:(lra)); congruence]).
    set (sx := f32_R svx) in *; set (sz := f32_R svz) in *; set (rf := f32_R fv) in *.
    assert (Hsq : (sx * sx + sz * sz <= 10001)%R) by (clearbody sx sz rf; nra); repeat split; try assumption; apply Rabs_le; clearbody sx sz; nra.
Qed.
Local Opaque Float32.mul Float32.div.

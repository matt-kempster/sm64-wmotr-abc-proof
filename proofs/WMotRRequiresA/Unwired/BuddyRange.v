(* ======================================================================= *)
(* BuddyRange.v -- the buddy's height and vertical speed as a range.         *)
(*   yr       -8200 <= y <= -2000, -75 <= vy <= 38, y + 15 * vy <= -2000     *)
(*   ystep    calc_new_obj_vel_and_pos_y's arithmetic on (y, vy): gravity,   *)
(*            the cap at -75, the snap to the floor h, the bounce            *)
(*   yr_step  a level floor h in -8200 .. -2700 keeps yr, whichever floor it *)
(*            is, and the cap at 75 is not used                              *)
(*   yr_real  his real place (-2738, or -2712 at the spawn; speed 0)          *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Reals Lra Lia Bool.
From compcert Require Import Coqlib Floats Integers Values AST IEEE754_extra.
From Flocq Require Import Binary Bits Defs Raux Zaux Generic_fmt FLT Float_prop Digits.
From SM64.Proofs Require Import HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import HeightFloatSteps FloorBound PoleFloat TerrainBound FpuValue.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import SurfFloat.
Local Open Scope R_scope.
Local Transparent Float32.neg Float32.cmp Float.cmp Float.of_single.

Definition bf (n : Z) : float32 := Float32.of_bits (Int.repr n).
Definition f_g : float32 := bf 1075838976.      (* 2.5 *)
Definition f_m75 : float32 := bf 3264610304.    (* -75 *)
Definition f_75 : float32 := bf 1117126656.
Definition f_m17 : float32 := bf 3247177728.    (* -17.5 *)
Definition f_2 : float32 := Float32.of_int (Int.repr 2).
Definition vcap (v : float32) : float32 := let v1 := Float32.sub v f_g in if Float32.cmp Clt v1 f_m75 then f_m75 else v1.
Definition ystep (y v h : float32) : float32 * float32 :=
  let v2 := vcap v in let y1 := Float32.add y v2 in
  if Float32.cmp Clt y1 h then (h, if Float32.cmp Clt v2 f_m17 then Float32.neg (Float32.div v2 f_2) else Float32.zero) else (y1, v2).
Definition yr (y v : float32) : Prop := F32 y = true /\ F32 v = true /\ -8200 <= R2 y <= -2000 /\ -75 <= R2 v <= 38 /\ R2 y + 15 * R2 v <= -2000.

Lemma ffv : forall f s m e, B2FF 24 128 f = F754_finite s m e -> R2 f = FF2R radix2 (F754_finite s m e).
Proof. intros f s m e H. rewrite <- H. symmetry. apply FF2R_B2FF. Qed.
Lemma g_val : F32 f_g = true /\ R2 f_g = 5 / 2.
Proof. split; [ vm_compute; reflexivity | ]. rewrite (ffv f_g false 10485760 (-22)) by (vm_compute; reflexivity). unfold FF2R, F2R. cbn. lra. Qed.
Lemma m75_val : F32 f_m75 = true /\ R2 f_m75 = -75.
Proof. split; [ vm_compute; reflexivity | ]. rewrite (ffv f_m75 true 9830400 (-17)) by (vm_compute; reflexivity). unfold FF2R, F2R. cbn. lra. Qed.
Lemma p75_val : F32 f_75 = true /\ R2 f_75 = 75.
Proof. split; [ vm_compute; reflexivity | ]. rewrite (ffv f_75 false 9830400 (-17)) by (vm_compute; reflexivity). unfold FF2R, F2R. cbn. lra. Qed.
Lemma two_val : F32 f_2 = true /\ R2 f_2 = 2.
Proof. split; [ vm_compute; reflexivity | ]. rewrite (ffv f_2 false 8388608 (-22)) by (vm_compute; reflexivity). unfold FF2R, F2R. cbn. lra. Qed.
Lemma m17_fin : F32 f_m17 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ov2 : forall z, Rabs z <= 20000 -> Rabs z <= bpow radix2 100.
Proof. intros z H. apply b30_le_b100. lra. Qed.
Lemma uR_tiny : uR <= / 1000000.
Proof. unfold uR. cbn. lra. Qed.
Lemma eR_tiny : 0 <= eR <= / 1000.
Proof. exact eR_small. Qed.
Lemma err : forall x, Rabs x <= 10000 -> x - / 50 <= rnd x <= x + / 50.
Proof.
  intros x H. pose proof (rnd_rel x) as R. pose proof uR_tiny. pose proof uR_small. pose proof eR_tiny. pose proof (Rabs_pos x).
  assert (uR * Rabs x <= / 1000000 * 10000) by (apply Rmult_le_compat; lra). apply Rabs_le_inv in R. lra.
Qed.

Theorem yr_step : forall y v h, yr y v -> F32 h = true -> -8200 <= R2 h <= -2700 ->
  Float32.cmp Cgt (Float32.sub v f_g) f_75 = false /\ yr (fst (ystep y v h)) (snd (ystep y v h)).
Proof.
  intros y v h (Fy & Fv & Hy & Hv & Hs) Fh Hh. destruct g_val as (Fg & Vg). destruct m75_val as (Fm & Vm). destruct p75_val as (Fp & Vp). destruct two_val as (F2' & V2).
  destruct (f32_sub_val v f_g Fv Fg) as (V1 & F1); [ rewrite Vg; apply ov2, Rabs_le; lra | ]. rewrite Vg in V1.
  pose proof (err (R2 v - 5 / 2) ltac:(apply Rabs_le; lra)) as E1.
  assert (U1 : R2 (Float32.sub v f_g) <= 36) by (rewrite V1; apply (rnd_le_int _ 36); [ lia | lra ]). rewrite <- V1 in E1.
  split.
  { destruct (Float32.cmp Cgt (Float32.sub v f_g) f_75) eqn:C; [ | reflexivity ]. apply cmp_gt_true in C; [ | assumption.. ]. lra. }
  assert (C2 : F32 (vcap v) = true /\ -75 <= R2 (vcap v) <= 36 /\ (R2 (vcap v) <= 0 \/ R2 (vcap v) <= R2 v - 5 / 2 + / 50)).
  { unfold vcap. cbv zeta. destruct (Float32.cmp Clt (Float32.sub v f_g) f_m75) eqn:C.
    - rewrite Vm. split; [ exact Fm | lra ].
    - apply cmp_lt_false in C; [ | assumption.. ]. rewrite Vm in C. split; [ exact F1 | lra ]. }
  destruct C2 as (Fc & Bc & Lc). unfold ystep. cbv zeta. set (v2 := vcap v) in *.
  destruct (f32_add_val y v2 Fy Fc) as (Va & Fa); [ apply ov2, Rabs_le; lra | ].
  pose proof (err (R2 y + R2 v2) ltac:(apply Rabs_le; lra)) as E2.
  destruct (Float32.cmp Clt (Float32.add y v2) h) eqn:C; cbn [fst snd].
  - unfold yr. split; [ exact Fh | ]. destruct (Float32.cmp Clt v2 f_m17).
    + destruct (f32_div_val v2 f_2 Fc) as (Vd & Fd); [ rewrite V2; lra | rewrite V2; apply ov2, Rabs_le; lra | ]. rewrite V2 in Vd.
      assert (Bd : -38 <= R2 (Float32.div v2 f_2) <= 38).
      { rewrite Vd. split; [ apply (rnd_ge_int _ (-38)); [ lia | lra ] | apply (rnd_le_int _ 38); [ lia | lra ] ]. }
      assert (Fn : F32 (Float32.neg (Float32.div v2 f_2)) = true) by (unfold Float32.neg; rewrite is_finite_Bopp; exact Fd).
      assert (Vn : R2 (Float32.neg (Float32.div v2 f_2)) = - R2 (Float32.div v2 f_2)) by (unfold Float32.neg; apply B2R_Bopp).
      split; [ exact Fn | ]. rewrite Vn. lra.
    + split; [ reflexivity | ]. change (R2 Float32.zero) with 0. lra.
  - apply cmp_lt_false in C; [ | assumption.. ]. unfold yr. split; [ exact Fa | split; [ exact Fc | ] ].
    destruct (Rle_or_lt (R2 v2) 0) as [N | P].
    + assert (Up : R2 (Float32.add y v2) <= R2 y).
      { rewrite Va. assert (I : rnd (R2 y) = R2 y) by (apply round_generic; [ exact _ | apply generic_format_B2R ]). rewrite <- I. apply rnd_mono. lra. }
      lra.
    + rewrite <- Va in E2. lra.
Qed.

(* a test of a widened float against a widened constant *)
Lemma dcmp : forall c a b, F32 a = true -> F32 b = true -> Float.cmp c (Float.of_single a) (Float.of_single b) = Float32.cmp c a b.
Proof.
  intros c a b Fa Fb.
  assert (W : forall f, F32 f = true -> B2R 53 1024 (Float.of_single f) = R2 f /\ is_finite 53 1024 (Float.of_single f) = true).
  { intros f F. unfold Float.of_single. match goal with |- context [Bconv ?p ?e ?p2 ?e2 ?g1 ?g2 ?nan ?md f] =>
      pose proof (Bconv_widen_exact p e p2 e2 g1 eq_refl g2 ltac:(lia) ltac:(lia) nan md f F) as (X1 & X2 & _) end. split; assumption. }
  destruct (W a Fa) as (Va & Ga). destruct (W b Fb) as (Vb & Gb). unfold Float.cmp, Float32.cmp, Float.compare, Float32.compare.
  rewrite (Bcompare_correct 53 1024 _ _ Ga Gb), (Bcompare_correct 24 128 _ _ Fa Fb), Va, Vb. reflexivity.
Qed.
Definition f_flr0 : float32 := bf 3307937792.   (* -2738 *)
Definition f_hi0 : float32 := bf 3307831296.    (* -2712 *)
Lemma yr_real : yr f_flr0 Float32.zero /\ yr f_hi0 Float32.zero.
Proof.
  assert (A : F32 f_flr0 = true /\ R2 f_flr0 = -2738).
  { split; [ vm_compute; reflexivity | ]. rewrite (ffv f_flr0 true 11214848 (-12)) by (vm_compute; reflexivity). unfold FF2R, F2R. cbn. lra. }
  assert (B : F32 f_hi0 = true /\ R2 f_hi0 = -2712).
  { split; [ vm_compute; reflexivity | ]. rewrite (ffv f_hi0 true 11108352 (-12)) by (vm_compute; reflexivity). unfold FF2R, F2R. cbn. lra. }
  destruct A as (A1 & A2). destruct B as (B1 & B2). unfold yr. change (R2 Float32.zero) with 0. rewrite A2, B2.
  split; (split; [ assumption | split; [ reflexivity | lra ] ]).
Qed.

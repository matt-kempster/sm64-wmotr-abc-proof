(* ======================================================================= *)
(* BuddyFloat.v -- the float32 arithmetic of the buddy's callees.            *)
(*   dist_ok   between the buddy and a cannon lid, dist_between_objects      *)
(*             calls sqrtf inside sqrtf_value's domain, and the root is      *)
(*             below the search's first bound (0x20000)                      *)
(*   feq_eq    LidHold.feq fixes the float, for a nonzero whole number       *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Reals Lra Lia Bool.
From compcert Require Import Coqlib Floats Integers Values AST.
From Flocq Require Import Binary Bits Defs Raux Zaux Generic_fmt FLT Float_prop Digits.
From SM64.Proofs Require Import HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import HeightFloatSteps FloorBound PoleFloat TerrainBound FpuValue.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import SurfFloat BuddyPlace.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidHold LidPlat.
Local Open Scope R_scope.
Local Transparent Float32.sqrt Float32.cmp.

Lemma fi_val : forall z, (Z.abs z <= 30000)%Z -> R2 (LidHold.fi z) = IZR z /\ F32 (LidHold.fi z) = true.
Proof.
  intros z H. assert (E : Int.signed (Int.repr z) = z) by (apply Int.signed_repr; change Int.min_signed with (-2147483648)%Z; change Int.max_signed with 2147483647%Z; lia).
  destruct (of_int_val (Int.repr z)) as (V & F); [ rewrite E, <- abs_IZR; apply IZR_le; lia | ]. rewrite E in V. split; assumption.
Qed.
Lemma feq_val : forall f z, (Z.abs z <= 30000)%Z -> LidHold.feq f z = true -> F32 f = true /\ R2 f = IZR z.
Proof.
  intros f z Hz H. destruct (fi_val z Hz) as (V & F). unfold LidHold.feq, Float32.cmp, Float32.compare in H.
  destruct f as [s | s | s pl e | s mm e B]; try (split; [ reflexivity | ]).
  4: { rewrite (Bcompare_correct 24 128 (B754_finite 24 128 s mm e B) _ eq_refl F), V in H. destruct (Rcompare_spec (R2 (B754_finite 24 128 s mm e B)) (IZR z)); try discriminate H. assumption. }
  - rewrite (Bcompare_correct 24 128 (B754_zero 24 128 s) _ eq_refl F), V in H. destruct (Rcompare_spec (R2 (B754_zero 24 128 s)) (IZR z)); try discriminate H. assumption.
  - exfalso. destruct (LidHold.fi z) as [? | ? | ? | ? ? ?]; try discriminate F; destruct s; discriminate H.
  - exfalso. destruct (LidHold.fi z) as [? | ? | ? | ? ? ?]; try discriminate F; discriminate H.
Qed.
Lemma feq_eq : forall f z, (Z.abs z <= 30000)%Z -> z <> 0%Z -> LidHold.feq f z = true -> f = LidHold.fi z.
Proof.
  intros f z Hz N H. destruct (feq_val f z Hz H) as (F & V). destruct (fi_val z Hz) as (V' & F').
  assert (S : forall g : float32, F32 g = true -> R2 g = IZR z -> is_finite_strict 24 128 g = true).
  { intros [s | s | s pl e | s mm e B] Fg Vg; try discriminate Fg; [ | reflexivity ]. exfalso. apply N. apply eq_IZR. symmetry. exact Vg. }
  apply (B2R_inj 24 128); [ exact (S _ F V) | exact (S _ F' V') | congruence ].
Qed.

(* ---- the distance ---- *)
Lemma rel : forall x a b, 0 <= a -> a <= x <= b -> a * (1 - / 1000) - / 1000 <= rnd x <= b * (1 + / 1000) + / 1000.
Proof.
  intros x a b A (H1 & H2). pose proof (rnd_rel x) as R. rewrite (Rabs_pos_eq x) in R by lra. pose proof uR_small. pose proof eR_small.
  apply Rabs_le_inv in R. assert (uR * x <= / 1000 * x) by (apply Rmult_le_compat_r; lra). lra.
Qed.
Lemma ov : forall z, 0 <= z <= 1073741824 -> Rabs z <= bpow radix2 100.
Proof. intros z H. apply b30_le_b100. rewrite Rabs_pos_eq; lra. Qed.
Lemma sq_ok : forall f a b, F32 f = true -> 0 <= a -> b <= 20000 -> a <= Rabs (R2 f) <= b ->
  F32 (Float32.mul f f) = true /\ a * a * (1 - / 1000) - / 1000 <= R2 (Float32.mul f f) <= b * b * (1 + / 1000) + / 1000.
Proof.
  intros f a b F A B H. assert (S : a * a <= R2 f * R2 f <= b * b).
  { rewrite <- (Rabs_pos_eq (R2 f * R2 f)) by (pose proof (Rle_0_sqr (R2 f)) as K; exact K). rewrite Rabs_mult. split; apply Rmult_le_compat; try lra; apply Rabs_pos. }
  assert (b * b <= 20000 * 20000) by (apply Rmult_le_compat; lra). assert (0 <= a * a) by (apply Rmult_le_pos; lra).
  destruct (f32_mul_val f f F F) as (V & Fm); [ apply ov; lra | ]. split; [ exact Fm | ]. rewrite V. apply rel; assumption.
Qed.
Lemma add_ok : forall f g a b c d, F32 f = true -> F32 g = true -> 0 <= a -> 0 <= c -> b + d <= 1073741824 -> a <= R2 f <= b -> c <= R2 g <= d ->
  F32 (Float32.add f g) = true /\ (a + c) * (1 - / 1000) - / 1000 <= R2 (Float32.add f g) <= (b + d) * (1 + / 1000) + / 1000.
Proof.
  intros f g a b c d Ff Fg A C O Hf Hg. destruct (f32_add_val f g Ff Fg) as (V & F); [ apply ov; lra | ]. split; [ exact F | ]. rewrite V. apply rel; lra.
Qed.
Lemma sub_ok : forall f g lo hi, (-16777216 <= lo)%Z -> (hi <= 16777216)%Z -> F32 f = true -> F32 g = true -> IZR lo <= R2 f - R2 g <= IZR hi ->
  fin lo hi (Float32.sub f g).
Proof.
  intros f g lo hi L U Ff Fg H. destruct (f32_sub_val f g Ff Fg) as (V & F).
  - eapply Rle_trans; [ exact (in_abs _ _ _ L U H) | ]. change (IZR 16777216) with (bpow radix2 24). apply bpow_le. lia.
  - split; [ exact F | ]. rewrite V. apply rnd_in; try assumption. apply le_IZR. lra.
Qed.
Lemma normal_in : forall x, F32 x = true -> 1 <= R2 x -> sqrt_in x = true.
Proof.
  intros [s | s | s pl e | s mm e B] F H; try discriminate F; [ reflexivity | ]. unfold sqrt_in. cbn [B2R] in H.
  assert (Sg : s = false). { destruct s; [ exfalso | reflexivity ]. pose proof (F2R_lt_0 radix2 (Float radix2 (Zneg mm) e) eq_refl). cbn [cond_Zopp Z.opp] in H. lra. }
  subst s. cbn [negb andb]. apply Z.leb_le. cbn [cond_Zopp] in H.
  pose proof B as B0. clear F. unfold SpecFloat.bounded in B0. apply andb_prop in B0 as (B0 & _). clear B. rename B0 into B. unfold SpecFloat.canonical_mantissa in B. apply Zeq_bool_eq in B.
  rewrite Digits.Zpos_digits2_pos in B. pose proof (Digits.Zdigits_correct radix2 (Zpos mm)) as (D1 & D2). cbn [Z.abs] in D1, D2.
  unfold SpecFloat.fexp, SpecFloat.emin in B.
  assert (N : (e <> -149)%Z).
  { intros ->. assert (Dg : (Digits.Zdigits radix2 (Zpos mm) <= 24)%Z) by lia.
    assert (M : (Zpos mm < 2 ^ 24)%Z) by (eapply Z.lt_le_trans; [ exact D2 | apply Z.pow_le_mono_r; [ reflexivity | exact Dg ] ]).
    assert (K : F2R (Float radix2 (Zpos mm) (-149)) < 1).
    { unfold F2R. cbn [Fnum Fexp]. eapply Rlt_le_trans; [ apply Rmult_lt_compat_r; [ apply bpow_gt_0 | apply IZR_lt; exact M ] | ].
      change (IZR (2 ^ 24)) with (bpow radix2 24). rewrite <- bpow_plus. change 1 with (bpow radix2 0). apply bpow_le. lia. }
    lra. }
  assert (Dg : Digits.Zdigits radix2 (Zpos mm) = 24%Z) by lia. rewrite Dg in D1. exact D1.
Qed.
Lemma root_ok : forall x, F32 x = true -> 0 <= R2 x <= 1073741824 -> Float32.cmp Clt (Float32.sqrt x) (Float32.of_int (Int.repr 131072)) = true.
Proof.
  intros x F H. destruct (of_int_val (Int.repr 131072)) as (Vb & Fb); [ change (Int.signed (Int.repr 131072)) with 131072%Z; rewrite Rabs_pos_eq; lra | ].
  change (Int.signed (Int.repr 131072)) with 131072%Z in Vb. unfold Float32.sqrt.
  match goal with |- context [Bsqrt ?p ?e ?g1 ?g2 ?nan ?md x] => pose proof (Bsqrt_correct p e g1 g2 nan md x) as (V & Fs & _) end.
  assert (R : 0 <= sqrt (R2 x) <= 32768).
  { split; [ apply sqrt_pos | ]. rewrite <- (sqrt_square 32768) by lra. apply sqrt_le_1; lra. }
  match goal with |- context [Float32.cmp Clt ?s _] => set (r := s) in * end.
  assert (Fr : F32 r = true).
  { rewrite Fs. destruct x as [s | s | s pl e | s mm e B]; try discriminate F; [ reflexivity | ]. destruct s; [ exfalso | reflexivity ].
    pose proof (F2R_lt_0 radix2 (Float radix2 (Zneg mm) e) eq_refl). cbn [B2R cond_Zopp Z.opp] in H. lra. }
  assert (Vr : R2 r <= 32768) by (rewrite V; apply (rnd_le_int _ 32768); [ lia | lra ]).
  unfold Float32.cmp, Float32.compare. rewrite (Bcompare_correct 24 128 r _ Fr Fb), Vb, Rcompare_Lt by lra. reflexivity.
Qed.
Definition d2of (x1 y1 z1 x y z : float32) : float32 :=
  Float32.add (Float32.add (Float32.mul (Float32.sub x1 x) (Float32.sub x1 x)) (Float32.mul (Float32.sub y1 y) (Float32.sub y1 y)))
    (Float32.mul (Float32.sub z1 z) (Float32.sub z1 z)).
Lemma flr_val : F32 f_flr = true /\ R2 f_flr = -2738.
Proof. apply (feq_val f_flr (-2738)); [ lia | vm_compute; reflexivity ]. Qed.
Theorem dist_ok : forall x1 z1 x y z, LidHold.feq x1 3684 = true -> LidHold.feq z1 4660 = true ->
  fin 3700 8000 x \/ fin (-8000) 3000 x -> fb 8000 y -> fb 8000 z ->
  sqrt_in (d2of x1 f_flr z1 x y z) = true /\ Float32.cmp Clt (Float32.sqrt (d2of x1 f_flr z1 x y z)) (Float32.of_int (Int.repr 131072)) = true.
Proof.
  intros x1 z1 x y z Hx1 Hz1 Hx (Fy & Hy) (Fz & Hz). destruct (feq_val x1 3684 ltac:(lia) Hx1) as (Fx1 & Vx1). destruct (feq_val z1 4660 ltac:(lia) Hz1) as (Fz1 & Vz1).
  destruct flr_val as (Fy1 & Vy1). apply Rabs_le_inv in Hy, Hz.
  assert (Dx : F32 (Float32.sub x1 x) = true /\ 10 <= Rabs (R2 (Float32.sub x1 x)) <= 13000).
  { destruct Hx as [(Fx & H) | (Fx & H)].
    - destruct (sub_ok x1 x (-13000) (-10)) as (F & S); try assumption; [ lia | lia | rewrite Vx1; lra | ]. split; [ exact F | rewrite Rabs_left1; lra ].
    - destruct (sub_ok x1 x 10 13000) as (F & S); try assumption; [ lia | lia | rewrite Vx1; lra | ]. split; [ exact F | rewrite Rabs_pos_eq; lra ]. }
  destruct (sub_ok f_flr y (-13000) 13000) as (Fdy & Sy); try assumption; [ lia | lia | rewrite Vy1; lra | ].
  destruct (sub_ok z1 z (-13000) 13000) as (Fdz & Sz); try assumption; [ lia | lia | rewrite Vz1; lra | ].
  destruct Dx as (Fdx & Sx). unfold d2of.
  destruct (sq_ok _ 10 13000 Fdx ltac:(lra) ltac:(lra) Sx) as (A1 & A2).
  destruct (sq_ok _ 0 13000 Fdy ltac:(lra) ltac:(lra)) as (B1 & B2); [ split; [ apply Rabs_pos | apply Rabs_le; lra ] | ].
  destruct (sq_ok _ 0 13000 Fdz ltac:(lra) ltac:(lra)) as (C1 & C2); [ split; [ apply Rabs_pos | apply Rabs_le; lra ] | ].
  assert (P : forall f, F32 f = true -> 0 <= R2 (Float32.mul f f) \/ bpow radix2 100 < Rabs (R2 f * R2 f)).
  { intros f F. destruct (Rle_or_lt (Rabs (R2 f * R2 f)) (bpow radix2 100)) as [L | L]; [ left | right; exact L ].
    destruct (f32_mul_val f f F F L) as (V & _). rewrite V, <- rnd_0. apply rnd_mono. exact (Rle_0_sqr (R2 f)). }
  assert (Q : forall f, F32 f = true -> Rabs (R2 f) <= 13000 -> 0 <= R2 (Float32.mul f f)).
  { intros f F B. destruct (P f F) as [K | K]; [ exact K | exfalso ]. apply (Rlt_irrefl (bpow radix2 100)). eapply Rlt_le_trans; [ exact K | ].
    apply b30_le_b100. rewrite Rabs_mult. eapply Rle_trans; [ apply Rmult_le_compat; [ apply Rabs_pos | apply Rabs_pos | exact B | exact B ] | lra ]. }
  pose proof (Q _ Fdy ltac:(apply Rabs_le; lra)) as By. pose proof (Q _ Fdz ltac:(apply Rabs_le; lra)) as Bz.
  destruct (add_ok _ _ 99 200000000 0 200000000 A1 B1) as (D1 & D2); try lra.
  destruct (add_ok _ _ 98 500000000 0 200000000 D1 C1) as (E1 & E2); try lra.
  split; [ apply normal_in; [ exact E1 | lra ] | apply root_ok; [ exact E1 | lra ] ].
Qed.

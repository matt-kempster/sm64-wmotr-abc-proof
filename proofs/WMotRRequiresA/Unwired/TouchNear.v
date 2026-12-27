(* ======================================================================= *)
(* TouchNear.v -- the radius test of detect_object_hitbox_overlap, in        *)
(* binary32: whoever passes it with the buddy stands beside him.             *)
(*   root_ge    the root of a number >= 150 * 150 is at least 150            *)
(*   touch_box  the sum of the radii is at most 150 (his 50, the buddy's     *)
(*              100) and above the root of the squares, the buddy is at      *)
(*              (3684, 4660): his x is in [3534, 3834], z in [4510, 4810]    *)
(*   touch_y    the height test with the buddy, who stands at -2712 or -2738  *)
(*              with down offset 0: his y is in [-8000, 8000]                *)
(* What sqrtf returns is FpuValue.sqrtf_value (a premise, TRUST 3.5).  It    *)
(* says nothing of an infinite or NaN argument, so Mario's x and z must be   *)
(* finite and not huge (big: at most 2^40): a premise of touch_box.          *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Reals Lra Lia Bool.
From compcert Require Import Coqlib Floats Integers Values AST.
From Flocq Require Import Binary Bits Defs Raux Zaux Generic_fmt FLT Float_prop Digits.
From SM64.Proofs Require Import HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import HeightFloatSteps FloorBound PoleFloat TerrainBound FpuValue.
From SM64.Proofs.WMotRRequiresA Require Import SurfFloat.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import BuddyFloat LidHold WallOff.
From SM64.Proofs.WMotRRequiresA.Unwired Require BuddyPlace.
Local Open Scope R_scope.
Local Transparent Float32.sqrt Float32.cmp.

Definition big (f : float32) : Prop := F32 f = true /\ Rabs (R2 f) <= bpow radix2 40.

Lemma cle_i : forall a b, F32 a = true -> F32 b = true -> R2 a <= R2 b -> Float32.cmp Cle a b = true.
Proof.
  intros a b Fa Fb H. unfold Float32.cmp, Float32.compare. rewrite (Bcompare_correct 24 128 a b Fa Fb).
  destruct (Rcompare_spec (R2 a) (R2 b)); try reflexivity. lra.
Qed.
Lemma cgt_e : forall a b, F32 a = true -> F32 b = true -> Float32.cmp Cgt a b = true -> R2 b < R2 a.
Proof.
  intros a b Fa Fb H. unfold Float32.cmp, Float32.compare in H. rewrite (Bcompare_correct 24 128 a b Fa Fb) in H.
  destruct (Rcompare_spec (R2 a) (R2 b)); try discriminate H. lra.
Qed.
Lemma root_ge : forall x, F32 x = true -> 22500 <= R2 x -> F32 (Float32.sqrt x) = true /\ 150 <= R2 (Float32.sqrt x).
Proof.
  intros x F H. unfold Float32.sqrt.
  match goal with |- context [Bsqrt ?p ?e ?g1 ?g2 ?nan ?md x] => pose proof (Bsqrt_correct p e g1 g2 nan md x) as (V & Fs & _) end.
  split.
  - rewrite Fs. destruct x as [s | s | s pl e | s mm e B]; try discriminate F; [ reflexivity | ]. destruct s; [ exfalso | reflexivity ].
    pose proof (F2R_lt_0 radix2 (Float radix2 (Zneg mm) e) eq_refl). cbn [B2R cond_Zopp Z.opp] in H. lra.
  - rewrite V. apply (rnd_ge_int _ 150); [ lia | ]. rewrite <- (sqrt_square 150) by lra. apply sqrt_le_1; lra.
Qed.

(* the difference of two such numbers, rounded *)
Lemma big_sub : forall f g, big f -> big g -> F32 (Float32.sub f g) = true /\ R2 (Float32.sub f g) = rnd (R2 f - R2 g) /\ Rabs (R2 (Float32.sub f g)) <= bpow radix2 41.
Proof.
  intros f g (Ff & Bf) (Fg & Bg). assert (B : Rabs (R2 f - R2 g) <= bpow radix2 41).
  { change 41%Z with (40 + 1)%Z. rewrite bpow_plus. change (bpow radix2 1) with 2. unfold Rminus. eapply Rle_trans; [ apply Rabs_triang | ]. rewrite Rabs_Ropp. lra. }
  destruct (f32_sub_val f g Ff Fg) as (V & F); [ eapply Rle_trans; [ exact B | apply bpow_le; lia ] | ].
  split; [ exact F | split; [ exact V | ] ]. rewrite V. apply rnd_abs_le; [ | apply bpow_ge_0 | exact B ].
  apply generic_format_bpow. unfold SpecFloat.fexp, SpecFloat.emin. lia.
Qed.
(* its square *)
Lemma big_sq : forall f, F32 f = true -> Rabs (R2 f) <= bpow radix2 41 ->
  F32 (Float32.mul f f) = true /\ 0 <= R2 (Float32.mul f f) <= bpow radix2 82 /\ (150 <= Rabs (R2 f) -> 22500 <= R2 (Float32.mul f f)).
Proof.
  intros f F B. assert (P : 0 <= R2 f * R2 f) by exact (Rle_0_sqr (R2 f)).
  assert (S : Rabs (R2 f * R2 f) <= bpow radix2 82).
  { change 82%Z with (41 + 41)%Z. rewrite bpow_plus, Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos; exact B. }
  destruct (f32_mul_val f f F F) as (V & Fm); [ eapply Rle_trans; [ exact S | apply bpow_le; lia ] | ].
  split; [ exact Fm | ]. rewrite V. split; [ split | ].
  - rewrite <- rnd_0. apply rnd_mono. exact P.
  - eapply Rle_trans; [ apply Rle_abs | ]. apply rnd_abs_le; [ | apply bpow_ge_0 | exact S ]. apply generic_format_bpow. unfold SpecFloat.fexp, SpecFloat.emin. lia.
  - intros H. apply (rnd_ge_int _ 22500); [ lia | ]. rewrite <- (Rabs_pos_eq _ P), Rabs_mult.
    replace 22500 with (150 * 150) by lra. apply Rmult_le_compat; lra.
Qed.
Definition d2 (x1 z1 x2 z2 : float32) : float32 :=
  Float32.add (Float32.mul (Float32.sub x1 x2) (Float32.sub x1 x2)) (Float32.mul (Float32.sub z1 z2) (Float32.sub z1 z2)).
Lemma d2_far : forall x1 z1 x2 z2, big x1 -> big z1 -> big x2 -> big z2 -> 150 <= Rabs (R2 x1 - R2 x2) \/ 150 <= Rabs (R2 z1 - R2 z2) ->
  F32 (d2 x1 z1 x2 z2) = true /\ 22500 <= R2 (d2 x1 z1 x2 z2).
Proof.
  intros x1 z1 x2 z2 A B C D H. destruct (big_sub x1 x2 A C) as (Fx & Vx & Bx). destruct (big_sub z1 z2 B D) as (Fz & Vz & Bz).
  destruct (big_sq _ Fx Bx) as (Mx & (Px & Qx) & Sx). destruct (big_sq _ Fz Bz) as (Mz & (Pz & Qz) & Sz).
  assert (R : forall t, 150 <= Rabs t -> 150 <= Rabs (rnd t)).
  { intros t T. destruct (Rle_or_lt 0 t) as [L | L].
    - rewrite Rabs_pos_eq in T by exact L. eapply Rle_trans; [ | apply Rle_abs ]. apply (rnd_ge_int _ 150); [ lia | exact T ].
    - rewrite Rabs_left in T by exact L. rewrite <- Rabs_Ropp. eapply Rle_trans; [ | apply Rle_abs ].
      assert (rnd t <= -150) by (apply (rnd_le_int _ (-150)); [ lia | lra ]). lra. }
  assert (S : 22500 <= R2 (Float32.mul (Float32.sub x1 x2) (Float32.sub x1 x2)) + R2 (Float32.mul (Float32.sub z1 z2) (Float32.sub z1 z2))).
  { destruct H as [H | H]; apply R in H; [ rewrite <- Vx in H; apply Sx in H | rewrite <- Vz in H; apply Sz in H ]; lra. }
  unfold d2. destruct (f32_add_val _ _ Mx Mz) as (V & F).
  - rewrite Rabs_pos_eq by lra. eapply Rle_trans; [ apply Rplus_le_compat; [ exact Qx | exact Qz ] | ].
    replace (bpow radix2 82 + bpow radix2 82) with (bpow radix2 83) by (change 83%Z with (82 + 1)%Z; rewrite bpow_plus; change (bpow radix2 1) with 2; lra).
    apply bpow_le. lia.
  - split; [ exact F | ]. rewrite V. apply (rnd_ge_int _ 22500); [ lia | exact S ].
Qed.

(* what the call of sqrtf returned, on the arguments sqrtf_value speaks of *)
Definition root_of (x d : float32) : Prop := sqrt_in x = true -> d = Float32.sqrt x.
Lemma touch_near : forall x1 z1 x2 z2 r d, big x1 -> big z1 -> big x2 -> big z2 -> F32 r = true -> R2 r <= 150 ->
  root_of (d2 x1 z1 x2 z2) d -> Float32.cmp Cgt r d = true -> Rabs (R2 x1 - R2 x2) <= 150 /\ Rabs (R2 z1 - R2 z2) <= 150.
Proof.
  intros x1 z1 x2 z2 r d A B C D Fr Br Rd H.
  assert (K : ~ (150 <= Rabs (R2 x1 - R2 x2) \/ 150 <= Rabs (R2 z1 - R2 z2))).
  { intros X. destruct (d2_far _ _ _ _ A B C D X) as (F & L). rewrite (Rd (normal_in _ F ltac:(lra))) in H.
    destruct (root_ge _ F L) as (Fs & Ls). apply cgt_e in H; [ lra | exact Fr | exact Fs ]. }
  split; apply Rnot_lt_le; intros X; apply K; [ left | right ]; lra.
Qed.
Lemma fi_big : forall f z, (Z.abs z <= 20000)%Z -> feq f z = true -> big f /\ R2 f = IZR z.
Proof.
  intros f z Hz H. destruct (feq_val f z ltac:(lia) H) as (F & V). split; [ split; [ exact F | ] | exact V ].
  rewrite V, <- abs_IZR. apply Rle_trans with (IZR 20000); [ apply IZR_le; exact Hz | ]. change (bpow radix2 40) with (IZR 1099511627776). apply IZR_le. lia.
Qed.
Lemma sum150 : forall r1 r2, btw 0 50 r1 = true -> btw 0 100 r2 = true -> F32 (Float32.add r1 r2) = true /\ R2 (Float32.add r1 r2) <= 150.
Proof.
  intros r1 r2 H1 H2. destruct (btw_v 0 50 r1 ltac:(lia) ltac:(lia) H1) as (F1 & L1 & U1). destruct (btw_v 0 100 r2 ltac:(lia) ltac:(lia) H2) as (F2 & L2 & U2).
  destruct (f32_add_val r1 r2 F1 F2) as (V & F); [ apply ov; lra | ]. split; [ exact F | ]. rewrite V. apply (rnd_le_int _ 150); [ lia | lra ].
Qed.
Lemma box150 : forall x c, (Z.abs c <= 10000)%Z -> F32 x = true -> Rabs (R2 x - IZR c) <= 150 -> btw (c - 150) (c + 150) x = true.
Proof.
  intros x c Hc F H. apply Rabs_le_inv in H. unfold btw. destruct (fi_val (c - 150) ltac:(lia)) as (V1 & F1). destruct (fi_val (c + 150) ltac:(lia)) as (V2 & F2).
  rewrite minus_IZR in V1. rewrite plus_IZR in V2. rewrite !cle_i; try assumption; [ reflexivity | lra | lra ].
Qed.

(* he was `a` in the test, or the buddy was *)
Theorem touch_box : forall x z r bx bz br d, big x -> big z -> btw 0 50 r = true -> feq bx 3684 = true -> feq bz 4660 = true -> btw 0 100 br = true ->
  root_of (d2 x z bx bz) d /\ Float32.cmp Cgt (Float32.add r br) d = true \/ root_of (d2 bx bz x z) d /\ Float32.cmp Cgt (Float32.add br r) d = true ->
  btw 3534 3834 x = true /\ btw 4510 4810 z = true.
Proof.
  intros x z r bx bz br d A B Hr Hx Hz Hbr T. destruct (fi_big bx 3684 ltac:(lia) Hx) as (C & Vx). destruct (fi_big bz 4660 ltac:(lia) Hz) as (D & Vz).
  destruct (sum150 r br Hr Hbr) as (F & L).
  assert (N : Rabs (R2 x - R2 bx) <= 150 /\ Rabs (R2 z - R2 bz) <= 150).
  { destruct T as [(Rd & H) | (Rd & H)]; [ exact (touch_near _ _ _ _ _ _ A B C D F L Rd H) | ].
    assert (E : F32 (Float32.add br r) = true /\ R2 (Float32.add br r) <= 150).
    { destruct (btw_v 0 50 r ltac:(lia) ltac:(lia) Hr) as (F1 & L1 & U1). destruct (btw_v 0 100 br ltac:(lia) ltac:(lia) Hbr) as (F2 & L2 & U2).
      destruct (f32_add_val br r F2 F1) as (V & F'); [ apply ov; lra | ]. split; [ exact F' | ]. rewrite V. apply (rnd_le_int _ 150); [ lia | lra ]. }
    destruct (touch_near _ _ _ _ _ _ C D A B (proj1 E) (proj2 E) Rd H) as (P & Q).
    split; rewrite Rabs_minus_sym; assumption. }
  rewrite Vx, Vz in N. destruct N as (P & Q).
  split; [ exact (box150 x 3684 ltac:(lia) (proj1 A) P) | exact (box150 z 4660 ltac:(lia) (proj1 B) Q) ].
Qed.

Lemma sub_0 : forall f, F32 f = true -> Rabs (R2 f) <= 20000 -> F32 (Float32.sub f Float32.zero) = true /\ R2 (Float32.sub f Float32.zero) = R2 f.
Proof.
  intros f F B. destruct (f32_sub_val f Float32.zero F eq_refl) as (V & S).
  - change (R2 Float32.zero) with 0. rewrite Rminus_0_r. apply b30_le_b100. lra.
  - split; [ exact S | ]. rewrite V. change (R2 Float32.zero) with 0. rewrite Rminus_0_r. apply rnd_B2R.
Qed.
Theorem touch_y : forall y h yb, F32 y = true -> -11000 <= R2 y <= 2796 -> F32 h = true -> 0 <= R2 h <= 160 -> yb = BuddyPlace.f_hi \/ yb = BuddyPlace.f_flr ->
  Float32.cmp Cgt (Float32.sub yb Float32.zero) (Float32.add h (Float32.sub y Float32.zero)) = false -> btw (-8000) 8000 y = true.
Proof.
  intros y h yb Fy By Fh Bh Hb H.
  assert (T : btw (-2738) (-2712) yb = true) by (destruct Hb as [-> | ->]; vm_compute; reflexivity).
  destruct (btw_v (-2738) (-2712) yb ltac:(lia) ltac:(lia) T) as (Fb & Lb & Ub).
  destruct (sub_0 yb Fb ltac:(apply Rabs_le; lra)) as (F1 & V1). destruct (sub_0 y Fy ltac:(apply Rabs_le; lra)) as (F2 & V2).
  destruct (f32_add_val _ _ Fh F2) as (V & F); [ rewrite V2; apply b30_le_b100; apply Rabs_le; lra | ]. rewrite V2 in V.
  assert (K : -2738 <= rnd (R2 h + R2 y)).
  { unfold Float32.cmp, Float32.compare in H. rewrite (Bcompare_correct 24 128 _ _ F1 F), V, V1 in H.
    destruct (Rcompare_spec (R2 yb) (rnd (R2 h + R2 y))); try discriminate H; lra. }
  assert (L : -3000 <= R2 y).
  { apply Rnot_lt_le. intros X. assert (rnd (R2 h + R2 y) <= -2840) by (apply (rnd_le_int _ (-2840)); [ lia | lra ]). lra. }
  unfold btw. destruct (fi_val (-8000) ltac:(lia)) as (W1 & G1). destruct (fi_val 8000 ltac:(lia)) as (W2 & G2).
  rewrite (cle_i (fi (-8000)) y), (cle_i y (fi 8000)) by (assumption || lra). reflexivity.
Qed.

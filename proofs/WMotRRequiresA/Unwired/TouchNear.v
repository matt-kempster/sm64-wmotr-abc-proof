(* ======================================================================= *)
(* TouchNear.v -- the radius test of detect_object_hitbox_overlap, in        *)
(* binary32: whoever passes it with the buddy stands beside him.             *)
(*   root_ge    the root of a number >= 150 * 150 is at least 150            *)
(*   touch_box  the sum of the radii is at most 150 (his 50, the buddy's     *)
(*              100) and above the root of the squares, the buddy is at      *)
(*              (3684, 4660): his x is in [3534, 3834], z in [4510, 4810]    *)
(*   touch_y    the height test with the buddy, who stands at -2712 or -2738  *)
(*              with down offset 0: his y is in [-8000, 8000]                *)
(* What sqrtf returns is SqrtIeee.sqrtf_ieee (a premise, TRUST 3.5), which   *)
(* speaks of +infinity and NaN too.  So nothing is asked of Mario's x and z: *)
(* a huge, infinite or NaN one gives a distance that is infinite or a NaN,   *)
(* and the test is false (afar, far).                                        *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Reals Lra Lia Bool.
From compcert Require Import Coqlib Floats Integers Values AST.
From Flocq Require Import Binary Bits Defs Raux Zaux Generic_fmt FLT Float_prop Digits.
From SM64.Proofs Require Import HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import HeightFloatSteps FloorBound PoleFloat TerrainBound FpuValue.
From SM64.Proofs.WMotRRequiresA Require Import SurfFloat.
From SM64.Proofs.WMotRRequiresA Require Import BuddyFloat LidHold WallOff.
From SM64.Proofs.WMotRRequiresA Require BuddyPlace.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import SqrtIeee.
Local Open Scope R_scope.
Local Transparent Float32.sqrt Float32.cmp Float32.add Float32.sub Float32.mul.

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

(* ---- far from 0: finite and so, infinite, or a NaN ---- *)
Definition far (c : R) (f : float32) : Prop := nan32 f = true \/ f = B754_infinity 24 128 false \/ F32 f = true /\ c <= R2 f.
Definition afar (f : float32) : Prop := nan32 f = true \/ (exists s, f = B754_infinity 24 128 s) \/ F32 f = true /\ 150 <= Rabs (R2 f).
Lemma ovf : forall (f : float32) s, B2FF 24 128 f = binary_overflow 24 128 BinarySingleNaN.mode_NE s -> f = B754_infinity 24 128 s.
Proof. intros f s H. destruct f; cbn in H; try discriminate H. injection H as ->. reflexivity. Qed.
Lemma sgn_neg : forall f, F32 f = true -> Bsign 24 128 f = true -> R2 f <= 0.
Proof.
  intros f F S. destruct f as [s | s | s pl e | s mm e B]; try discriminate F; [ cbn; lra | ]. cbn in S. subst s.
  left. exact (F2R_lt_0 radix2 (Float radix2 (Zneg mm) e) eq_refl).
Qed.
Lemma rnd150 : forall t, 150 <= Rabs t -> 150 <= Rabs (rnd t).
Proof.
  intros t T. destruct (Rle_or_lt 0 t) as [L | L].
  - rewrite Rabs_pos_eq in T by exact L. eapply Rle_trans; [ | apply Rle_abs ]. apply (rnd_ge_int _ 150); [ lia | exact T ].
  - rewrite Rabs_left in T by exact L. rewrite <- Rabs_Ropp. eapply Rle_trans; [ | apply Rle_abs ].
    assert (rnd t <= -150) by (apply (rnd_le_int _ (-150)); [ lia | lra ]). lra.
Qed.
(* two finite numbers less than 150 apart, or the difference is far *)
Lemma sub_far : forall f g, (F32 f = true /\ F32 g = true /\ Rabs (R2 f - R2 g) < 150) \/ afar (Float32.sub f g).
Proof.
  intros f g. destruct (F32 f) eqn:Ff; [ destruct (F32 g) eqn:Fg | ].
  - destruct (Rlt_or_le (Rabs (R2 f - R2 g)) 150) as [L | L]; [ left; auto | right ]. unfold Float32.sub.
    match goal with |- context [Bminus ?p ?e ?g1 ?g2 ?nan ?md f g] => pose proof (Bminus_correct p e g1 g2 nan md f g Ff Fg) as H end.
    destruct (Rlt_bool _ _) in H.
    + destruct H as (V & F & _). right. right. split; [ exact F | ]. rewrite V. exact (rnd150 _ L).
    + right. left. eexists. exact (ovf _ _ (proj1 H)).
  - right. destruct f as [s | s | s pl e | s mm e B]; try discriminate Ff; destruct g as [s' | s' | s' pl' e' | s' mm' e' B']; try discriminate Fg; first [ left; reflexivity | right; left; eexists; reflexivity ].
  - right. destruct f as [s | s | s pl e | s mm e B]; try discriminate Ff; destruct g as [s' | s' | s' pl' e' | s' mm' e' B']; try (left; reflexivity); try (right; left; eexists; reflexivity).
    destruct s, s'; first [ left; reflexivity | right; left; eexists; reflexivity ].
Qed.
(* a square *)
Lemma sq_far : forall f, far 0 (Float32.mul f f) /\ (afar f -> far 22500 (Float32.mul f f)).
Proof.
  intros f. destruct (F32 f) eqn:Ff.
  - assert (P : 0 <= R2 f * R2 f) by exact (Rle_0_sqr (R2 f)).
    unfold Float32.mul. match goal with |- context [Bmult ?p ?e ?g1 ?g2 ?nan ?md f f] => pose proof (Bmult_correct p e g1 g2 nan md f f) as H end.
    destruct (Rlt_bool _ _) in H.
    + destruct H as (V & F & _). rewrite Ff in F. split; [ | intros [X | [(s & ->) | (_ & X)]]; [ destruct f; discriminate | discriminate Ff | ] ]; right; right; (split; [ exact F | rewrite V ]).
      * rewrite <- rnd_0. apply rnd_mono. exact P.
      * apply (rnd_ge_int _ 22500); [ lia | ]. rewrite <- (Rabs_pos_eq _ P), Rabs_mult. replace 22500 with (150 * 150) by lra. apply Rmult_le_compat; lra.
    + rewrite xorb_nilpotent in H. apply ovf in H. split; [ | intros _ ]; right; left; exact H.
  - destruct f as [s | s | s pl e | s mm e B]; try discriminate Ff; [ split; [ | intros _ ]; right; left; destruct s; reflexivity | split; [ | intros _ ]; left; reflexivity ].
Qed.
Lemma add_far : forall a b, far 0 a -> far 0 b -> far 22500 a \/ far 22500 b -> far 22500 (Float32.add a b).
Proof.
  intros a b A B H. destruct A as [A | [-> | (Fa & Pa)]].
  - left. destruct a; try discriminate A. destruct b; reflexivity.
  - destruct B as [B | [-> | (Fb & Pb)]]; [ left; destruct b; try discriminate B; reflexivity | right; left; reflexivity | right; left; destruct b; try discriminate Fb; reflexivity ].
  - destruct B as [B | [-> | (Fb & Pb)]]; [ left; destruct b; try discriminate B; destruct a; reflexivity | right; left; destruct a; try discriminate Fa; reflexivity | ].
    assert (S : 22500 <= R2 a + R2 b).
    { destruct H as [[X | [-> | (_ & X)]] | [X | [-> | (_ & X)]]]; try discriminate; try lra; [ destruct a; discriminate | destruct b; discriminate ]. }
    unfold Float32.add. match goal with |- context [Bplus ?p ?e ?g1 ?g2 ?nan ?md a b] => pose proof (Bplus_correct p e g1 g2 nan md a b Fa Fb) as K end.
    destruct (Rlt_bool _ _) in K.
    + destruct K as (V & F & _). right. right. split; [ exact F | ]. rewrite V. apply (rnd_ge_int _ 22500); [ lia | exact S ].
    + destruct K as (K & Sg). destruct (Bsign 24 128 a) eqn:Sa; [ exfalso | right; left; exact (ovf _ _ K) ].
      pose proof (sgn_neg a Fa Sa). pose proof (sgn_neg b Fb (eq_sym Sg)). lra.
Qed.
Definition d2 (x1 z1 x2 z2 : float32) : float32 :=
  Float32.add (Float32.mul (Float32.sub x1 x2) (Float32.sub x1 x2)) (Float32.mul (Float32.sub z1 z2) (Float32.sub z1 z2)).
Lemma far_root : forall x d r, far 22500 x -> root_of x d -> F32 r = true -> R2 r <= 150 -> Float32.cmp Cgt r d = false.
Proof.
  intros x d r H Rd Fr Br. unfold root_of, sqrt_res in Rd. destruct H as [N | [-> | (F & L)]].
  - destruct x; try discriminate N. specialize (Rd eq_refl). cbn [nan32 is_nan] in Rd. destruct d; try discriminate Rd. destruct r; reflexivity.
  - specialize (Rd eq_refl). cbn [nan32 is_nan] in Rd. subst d. destruct r; try discriminate Fr; reflexivity.
  - assert (I : sqrt_dom x = true) by (pose proof (normal_in _ F ltac:(lra)) as I; destruct x; try discriminate F; exact I).
    specialize (Rd I). replace (nan32 x) with false in Rd by (destruct x; try discriminate F; reflexivity). subst d.
    destruct (root_ge _ F L) as (Fs & Ls). destruct (Float32.cmp Cgt r (Float32.sqrt x)) eqn:H; [ | reflexivity ].
    apply cgt_e in H; [ lra | exact Fr | exact Fs ].
Qed.
Lemma touch_near : forall x1 z1 x2 z2 r d, F32 r = true -> R2 r <= 150 -> root_of (d2 x1 z1 x2 z2) d -> Float32.cmp Cgt r d = true ->
  (F32 x1 = true /\ F32 x2 = true /\ Rabs (R2 x1 - R2 x2) < 150) /\ (F32 z1 = true /\ F32 z2 = true /\ Rabs (R2 z1 - R2 z2) < 150).
Proof.
  intros x1 z1 x2 z2 r d Fr Br Rd H. destruct (sq_far (Float32.sub x1 x2)) as (Px & Qx). destruct (sq_far (Float32.sub z1 z2)) as (Pz & Qz).
  destruct (sub_far x1 x2) as [X | X]; [ destruct (sub_far z1 z2) as [Z | Z]; [ exact (conj X Z) | ] | ]; exfalso;
    [ pose proof (add_far _ _ Px Pz (or_intror (Qz Z))) as K | pose proof (add_far _ _ Px Pz (or_introl (Qx X))) as K ];
    rewrite (far_root _ d r K Rd Fr Br) in H; discriminate H.
Qed.
Lemma fi_big : forall f z, (Z.abs z <= 20000)%Z -> feq f z = true -> F32 f = true /\ R2 f = IZR z.
Proof.
  intros f z Hz H. exact (match feq_val f z ltac:(lia) H with conj F V => conj F V end).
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
Theorem touch_box : forall x z r bx bz br d, btw 0 50 r = true -> feq bx 3684 = true -> feq bz 4660 = true -> btw 0 100 br = true ->
  root_of (d2 x z bx bz) d /\ Float32.cmp Cgt (Float32.add r br) d = true \/ root_of (d2 bx bz x z) d /\ Float32.cmp Cgt (Float32.add br r) d = true ->
  btw 3534 3834 x = true /\ btw 4510 4810 z = true.
Proof.
  intros x z r bx bz br d Hr Hx Hz Hbr T. destruct (fi_big bx 3684 ltac:(lia) Hx) as (C & Vx). destruct (fi_big bz 4660 ltac:(lia) Hz) as (D & Vz).
  destruct (sum150 r br Hr Hbr) as (F & L).
  assert (N : (F32 x = true /\ F32 z = true) /\ Rabs (R2 x - R2 bx) <= 150 /\ Rabs (R2 z - R2 bz) <= 150).
  { destruct T as [(Rd & H) | (Rd & H)]; [ destruct (touch_near _ _ _ _ _ _ F L Rd H) as ((A & _ & P) & (B & _ & Q)); split; [ exact (conj A B) | split; left; assumption ] | ].
    assert (E : F32 (Float32.add br r) = true /\ R2 (Float32.add br r) <= 150).
    { destruct (btw_v 0 50 r ltac:(lia) ltac:(lia) Hr) as (F1 & L1 & U1). destruct (btw_v 0 100 br ltac:(lia) ltac:(lia) Hbr) as (F2 & L2 & U2).
      destruct (f32_add_val br r F2 F1) as (V & F'); [ apply ov; lra | ]. split; [ exact F' | ]. rewrite V. apply (rnd_le_int _ 150); [ lia | lra ]. }
    destruct (touch_near _ _ _ _ _ _ (proj1 E) (proj2 E) Rd H) as ((_ & A & P) & (_ & B & Q)).
    split; [ exact (conj A B) | split; left; rewrite Rabs_minus_sym; assumption ]. }
  rewrite Vx, Vz in N. destruct N as ((A & B) & P & Q).
  split; [ exact (box150 x 3684 ltac:(lia) A P) | exact (box150 z 4660 ltac:(lia) B Q) ].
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

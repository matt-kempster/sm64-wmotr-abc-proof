(** Binary32 extrema of a single front-wall test.
    Speed here is the inward Z component already computed by air control.
    No bound on signed forwardVel, or even on the previous frame's Z speed,
    follows without separate transition and heading arguments. *)
From Coq Require Import Bool ZArith Reals Lra Lia.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats IEEE754_extra Integers.
From PSS.Proofs Require Import Source.
Local Open Scope R_scope.
Local Transparent Float32.of_int Float32.add Float32.div Float32.neg
  Float32.cmp Float32.compare Float32.of_bits.

Definition real32 := B2R 24 128.
Definition finite32 f := is_finite 24 128 f = true.
Definition rn := round radix2 (FLT_exp (3-128-24) 24) (round_mode mode_NE).
Definition word (n : Z) := Float32.of_bits (Int.repr n).

Lemma exact_int z : (-8192 <= z <= 8192)%Z ->
  real32 (single_int z) = IZR z /\ finite32 (single_int z).
Proof.
  intros Hz. unfold single_int, real32, finite32, Float32.of_int.
  rewrite Int.signed_repr by (change (-2147483648 <= z <= 2147483647)%Z; lia).
  destruct (BofZ_exact 24 128 eq_refl eq_refl z) as [H [F _]]; [lia|auto].
Qed.

Lemma rn_le x y : x <= y -> rn x <= rn y.
Proof.
  unfold rn. apply round_le.
  - apply FLT_exp_valid. reflexivity.
  - apply valid_rnd_round_mode.
Qed.

Lemma rn_repr x : rn (real32 x) = real32 x.
Proof.
  apply round_generic; [apply valid_rnd_round_mode|apply generic_format_B2R].
Qed.

Lemma neg_value x : real32 (Float32.neg x) = -real32 x.
Proof. apply B2R_Bopp. Qed.
Lemma neg_finite x : finite32 x -> finite32 (Float32.neg x).
Proof. unfold finite32, Float32.neg. rewrite is_finite_Bopp. auto. Qed.

(** Round against exact binary32 endpoints. The three intervals leave
    room for division, position addition and the plane's origin term
    even when the original velocity has the largest finite exponent. *)
Definition huge := bpow radix2 128.

Lemma room x k : (1 <= k <= 3)%Z ->
    -(IZR k * huge / 4) <= x <= IZR k * huge / 4 ->
    (-(IZR k * huge / 4) <= rn x <= IZR k * huge / 4) /\
    Rabs (rn x) < huge.
Proof.
  intros Hk H.
  assert (E : exists b, real32 b = IZR k * huge / 4).
  { assert (k = 1%Z \/ k = 2%Z \/ k = 3%Z) by lia.
    destruct H0 as [->|[->| ->]].
    - exists (word 2122317824). change (8388608 * bpow radix2 103 = 1 * huge / 4).
      change (8388608 * 10141204801825835211973625643008 = 1 * 340282366920938463463374607431768211456 / 4). lra.
    - exists (word 2130706432). change (8388608 * bpow radix2 104 = 2 * huge / 4).
      change (8388608 * 20282409603651670423947251286016 = 2 * 340282366920938463463374607431768211456 / 4). lra.
    - exists (word 2134900736). change (12582912 * bpow radix2 104 = 3 * huge / 4).
      change (12582912 * 20282409603651670423947251286016 = 3 * 340282366920938463463374607431768211456 / 4). lra. }
  destruct E as [b Eb].
  assert (L := rn_le _ _ (proj1 H)). assert (U := rn_le _ _ (proj2 H)).
  rewrite <- Eb, <- neg_value, rn_repr, neg_value, Eb in L.
  rewrite <- Eb, rn_repr, Eb in U. split; [auto|].
  assert (K : IZR k <= 3) by (apply IZR_le; lia).
  assert (G : 0 < huge) by apply bpow_gt_0.
  apply Rabs_lt. nra.
Qed.

Lemma huge_size : 65536 < huge.
Proof. change (65536 < 340282366920938463463374607431768211456). lra. Qed.

Lemma quarter x : finite32 x ->
  let q := Float32.div x (single_int 4) in
  finite32 q /\ real32 q = rn (real32 x / 4) /\
  - (huge / 4) <= real32 q <= huge / 4.
Proof.
  intros Fx q.
  destruct (exact_int 4 ltac:(lia)) as [R4 _].
  assert (Nz : real32 (single_int 4) <> 0) by (rewrite R4; lra).
  pose proof (Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan
    mode_NE x (single_int 4) Nz) as H.
  fold rn in H. fold real32 in H. rewrite R4 in H.
  pose proof (abs_B2R_lt_emax 24 128 x) as L.
  fold real32 huge in L. apply Rabs_lt_inv in L.
  destruct (room (real32 x / 4) 1 ltac:(lia) ltac:(lra)) as [B T].
  rewrite Rlt_bool_true in H by exact T.
  destruct H as [E [F _]]. change (real32 q = rn (real32 x / 4)) in E.
  split; [exact (eq_trans F Fx)|]. rewrite E. split; [reflexivity|lra].
Qed.

Lemma add_small x y k : finite32 x -> finite32 y -> (1 <= k <= 3)%Z ->
  -(IZR k * huge / 4) <= real32 x + real32 y <= IZR k * huge / 4 ->
  let z := Float32.add x y in
  finite32 z /\ real32 z = rn (real32 x + real32 y) /\
  -(IZR k * huge / 4) <= real32 z <= IZR k * huge / 4.
Proof.
  intros Fx Fy K B z. destruct (room _ _ K B) as [L T].
  pose proof (Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan
    mode_NE x y Fx Fy) as H.
  fold rn in H. rewrite Rlt_bool_true in H by exact T.
  destruct H as [E [F _]]. change (real32 z = rn (real32 x + real32 y)) in E.
  split; [exact F|]. now rewrite E.
Qed.

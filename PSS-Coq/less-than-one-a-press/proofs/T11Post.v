(** Bound the horizontal coordinate after the two T11 corrections.
    The two offsets are computed at the same query, as in T11Pair. *)
From Coq Require Import ZArith Reals Lra Lia.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import Floats IEEE754_extra.
From PSS.Proofs Require Import Source RailGate T11Ground T11Pair.

Module T11Post.
Import T11Ground T11Pair.
Local Open Scope R_scope.
Local Transparent Float32.sub.

Lemma radius_value d : finite32 d -> -2049 <= real32 d <= 2049 ->
  finite32 (Float32.sub (single_int 50) d) /\
  real32 (Float32.sub (single_int 50) d) = rn (50 - real32 d) /\
  50 - real32 d - /2048 <= real32 (Float32.sub (single_int 50) d)
                      <= 50 - real32 d + /2048.
Proof.
  intros Fd D. destruct (exact_int 50 ltac:(lia)) as [P Fp].
  pose proof (round13 (real32 (single_int 50) - real32 d) ltac:(lra)) as E.
  assert (T : Rabs (rn (real32 (single_int 50) - real32 d)) < huge)
    by (apply Rabs_lt; pose proof huge_size; lra).
  pose proof (Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan
    mode_NE (single_int 50) d Fp Fd) as H.
  fold rn in H. rewrite Rlt_bool_true in H by exact T.
  destruct H as [A [F _]].
  change (real32 (Float32.sub (single_int 50) d) =
          rn (real32 (single_int 50) - real32 d)) in A.
  split; [exact F|]. rewrite A. split; [now rewrite P|lra].
Qed.

Lemma radius13 d : finite32 d -> -2049 <= real32 d <= 2049 ->
  finite32 (Float32.sub (single_int 50) d) /\
  50 - real32 d - /2048 <= real32 (Float32.sub (single_int 50) d)
                      <= 50 - real32 d + /2048.
Proof.
  intros F D. destruct (radius_value d F D) as [A [_ H]]. auto.
Qed.

Lemma offset13 a b o x z :
  finite32 a -> finite32 b -> finite32 o -> finite32 x -> finite32 z ->
  -460 <= real32 a * real32 x <= 460 ->
  -7200 <= real32 b * real32 z <= 7200 ->
  let m := real32 a * real32 x + real32 b * real32 z + real32 o in
  let d := Float32.add (Float32.add (Float32.mul a x) (Float32.mul b z)) o in
  -2048 <= m <= 2048 ->
  finite32 d /\ m - /512 <= real32 d <= m + /512.
Proof.
  intros Fa Fb Fo Fx Fz X Zs m d W. unfold m in *.
  destruct (mul13 a x Fa Fx ltac:(lra)) as [Fp [_ P]].
  destruct (mul13 b z Fb Fz ltac:(lra)) as [Fq [_ Q]].
  destruct (plus13 _ _ Fp Fq ltac:(lra)) as [Fr [_ R]].
  destruct (plus13 _ _ Fr Fo ltac:(lra)) as [Fd [_ D]].
  split; [exact Fd|]. unfold d. lra.
Qed.

Lemma west_both x z : finite32 x -> finite32 z ->
  800 <= real32 x <= 919 -> -7200 <= real32 z <= -11469661/2048 ->
  (real32 z <= -560044/100 \/ real32 x <= 15056711/16384) ->
  real32 (push x nx ix (distance x z) (inner_distance x z)) < 919.
Proof.
  intros Fx Fz X Zs.
  assert (N : real32 nx = -15676908 / 33554432) by reflexivity.
  assert (P : real32 nz = 14833530 / 16777216) by reflexivity.
  assert (O : real32 origin = 10918045 / 2048) by reflexivity.
  assert (I : real32 ix = 16079855 / 33554432) by reflexivity.
  assert (J : real32 iz = -14725302 / 16777216) by reflexivity.
  assert (K : real32 inner_origin = -11065856 / 2048) by reflexivity.
  assert (Fn : finite32 nx) by (vm_compute; reflexivity).
  assert (Fi : finite32 ix) by (vm_compute; reflexivity).
  destruct (offset13 nx nz origin x z Fn ltac:(vm_compute; reflexivity)
    ltac:(vm_compute; reflexivity) Fx Fz ltac:(rewrite N; lra)
    ltac:(rewrite P; lra) ltac:(rewrite N, P, O; lra)) as [Fd D].
  destruct (offset13 ix iz inner_origin x z Fi ltac:(vm_compute; reflexivity)
    ltac:(vm_compute; reflexivity) Fx Fz ltac:(rewrite I; lra)
    ltac:(rewrite J; lra) ltac:(rewrite I, J, K; lra)) as [Fe E].
  fold (distance x z) in Fd, D. fold (inner_distance x z) in Fe, E.
  rewrite N, P, O in D. rewrite I, J, K in E.
  destruct (radius13 _ Fd ltac:(lra)) as [Fu U].
  destruct (radius13 _ Fe ltac:(lra)) as [Fv V].
  destruct (mul13 _ _ Fn Fu ltac:(rewrite N; lra)) as [Fa [_ A]].
  destruct (mul13 _ _ Fi Fv ltac:(rewrite I; lra)) as [Fb [_ B]].
  rewrite N in A. rewrite I in B.
  destruct (plus13 _ _ Fx Fa ltac:(lra)) as [Fc [_ C]].
  destruct (plus13 _ _ Fc Fb ltac:(lra)) as [_ [_ L]].
  unfold push. intros [H|H]; lra.
Qed.

Lemma west_of_edge x z : finite32 x -> finite32 z ->
  800 <= real32 x <= 919 -> -7200 <= real32 z <= -560044/100 ->
  real32 (push x nx ix (distance x z) (inner_distance x z)) < 919.
Proof.
  intros Fx Fz X Zs. apply west_both; auto; lra.
Qed.
End T11Post.

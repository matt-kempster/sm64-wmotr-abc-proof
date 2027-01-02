(** Can the landing slide after two backward air updates clear the
    lower front on the very next freefall update?  The signed release
    speed and the Z component at the new probe are distinct. *)
From Coq Require Import Bool ZArith Reals Lra Lia.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats IEEE754_extra Integers.
From PSS.Proofs Require Import Source RailGate AxisSpeed GroundSource
  GroundSpeed FrontData SlideSpeed ChargeLimit Oblique982 Delayed982.
Import ChargeLimit Delayed982.
Local Open Scope R_scope.
Local Transparent Float32.cmp Float32.compare.
Module DelayedExit.

Lemma gt_float x y : finite32 x -> finite32 y ->
  (Float32.cmp Cgt x y = true <-> real32 y < real32 x).
Proof.
  intros Fx Fy. unfold Float32.cmp, Float32.compare, real32.
  rewrite Bcompare_correct by assumption. split.
  - intros H. apply Rcompare_Gt_inv. now destruct Rcompare.
  - intros H. rewrite Rcompare_Gt by exact H. reflexivity.
Qed.

(** AxisSpeed supplies the necessary direction. We need the converse:
    staying below the velocity endpoint suffices for the slab test. *)
Lemma retained v : finite32 v -> 0 <= real32 v <= ceiling Lower ->
  passes Lower v = true.
Proof.
  intros F [L U].
  destruct (axis_speed_maximum Lower) as [A [B [C _]]].
  destruct (exact_int 0 ltac:(lia)) as [Z0 Zf].
  destruct (exact_int 50 ltac:(lia)) as [_ R].
  assert (J : passes Lower (single_int 0) = true) by (vm_compute; reflexivity).
  unfold passes in B, J |- *. rewrite negb_true_iff, orb_false_iff in B, J |- *.
  destruct B as [B _]. destruct J as [_ J].
  pose proof (proj1 (probe_eq Lower _ F)) as D.
  split; apply not_true_is_false; intro H.
  - apply (proj1 (lt_float _ _ D (neg_finite _ R))) in H.
    pose proof (decreasing Lower _ _ F A ltac:(lra)) as K.
    assert (real32 (offset Lower (last Lower)) < real32 (Float32.neg (single_int 50))) by lra.
    apply (proj2 (lt_float _ _ (proj1 (probe_eq Lower _ A)) (neg_finite _ R)))
      in H0. congruence.
  - apply (proj1 (gt_float _ _ D R)) in H.
    pose proof (decreasing Lower _ _ Zf F ltac:(lra)) as K.
    assert (real32 (single_int 50) < real32 (offset Lower (single_int 0))) by lra.
    apply (proj2 (gt_float _ _ (proj1 (probe_eq Lower _ Zf)) R)) in H0. congruence.
Qed.

Definition probe v q t u w :=
  component (air v q) (side_step t) w (Float32.neg u).
Definition trapped z limit :=
  finite32 z /\ real32 z < limit /\ (0 <= real32 z -> passes Lower z = true).

(** The post-air sideways term is independent of the old slide vector.
    A single projection inequality covers every allowed facing. *)
Lemma project v s u w limit :
  finite32 v -> -400 <= real32 v <= 400 ->
  finite32 s -> -11 <= real32 s <= 11 -> aligned u w ->
  1 <= limit <= 400 ->
  squares (real32 v) (real32 s) * (1000001/1000000) <
    (limit - 2/10000)*(limit - 2/10000) ->
  trapped (component v s w (Float32.neg u)) limit.
Proof.
  intros F V G S [U [W A]] L B.
  assert (N : unit (Float32.neg u)).
  { destruct U as [Fu Y]. split; [now apply neg_finite|rewrite neg_value; lra]. }
  destruct (direction _ _ _ _ F V G S W N) as [[X _] D].
  rewrite neg_value in D.
  assert (E : real32 v * real32 w + real32 s * -real32 u < limit - 2/10000).
  { unfold squares in A, B.
    pose proof (Rmult_le_compat_l (real32 v*real32 v+real32 s*real32 s)
       _ _ ltac:(nra) A) as K.
    pose proof (Rle_0_sqr (real32 v*real32 u + real32 s*real32 w)) as T.
    unfold Rsqr in T. clear - K T B L. nra. }
  split; [exact X|]. split; [lra|].
  intro I. apply retained; [exact X|unfold ceiling; lra].
Qed.

(** This first bound even allows independently maximal longitudinal and
    lateral control in the air after release. *)
Definition immediate r := forall q t u w, unit q -> unit t -> aligned u w ->
  trapped (probe (Float32.neg r) q t u w) (399955/1000).

Lemma no_exit r : 300 <= real32 r <= 400678/1000 -> immediate r.
Proof.
  intros R q t u w Q [G T] A.
  assert (N : finite32 (Float32.neg r)) by (apply neg_finite, notzero; lra).
  destruct (one _ _ N ltac:(rewrite neg_value; lra) Q) as [F V].
  rewrite neg_value in V.
  destruct (exact_int 10 ltac:(lia)) as [K H].
  destruct (times _ _ G H ltac:(rewrite K; lra)) as [Fs S]. rewrite K in S.
  unfold probe, side_step. apply project; try assumption; try lra.
  unfold squares. clear - V S R T. nra.
Qed.

Definition after_delay v :=
  forall q1 q2 t u w a b si co loss, unit q1 -> unit q2 -> unit t -> aligned u w ->
    let fwd := air (air v q1) q2 in
    let s := side_step t in
    let x := component fwd s u w in let z := component fwd s w (Float32.neg u) in
    regular x z a b si co loss ->
    let r := release East x z a b si co loss in
    300 <= real32 r -> immediate r.

Lemma after_delay_checked v : finite32 v ->
  -401126/1000 <= real32 v <= -300 -> after_delay v.
Proof.
  intros F V q1 q2 t u w a b si co loss Q R T A fwd s x z G r H.
  pose proof (two _ F V q1 q2 t u w a b si co loss Q R T A G) as B.
  change (real32 r < 400678/1000) in B. apply no_exit. lra.
Qed.

(** A single stick cannot give both maximum negative longitudinal input
    and a large sideways component. Keep the two products together. *)
Definition same_stick q t :=
  unit q /\ unit t /\ squares (real32 q) (real32 t) <= 1000001/1000000.

Lemma paired_cost v q t :
  finite32 v -> -402 <= real32 v <= -20 -> same_stick q t ->
  real32 v + 8497/10000 + 3/4 * (real32 t*real32 t) <= real32 (air v q).
Proof.
  intros F V [[G Q] [_ C]].
  assert (D : real32 drag = 11744051 / 33554432) by reflexivity.
  assert (A : real32 force = 12582912 / 8388608) by reflexivity.
  destruct (exact_int 2 ltac:(lia)) as [T Ft].
  destruct (plus v drag F ltac:(vm_compute; reflexivity) ltac:(lra)) as [Fa B].
  destruct (times q force G ltac:(vm_compute; reflexivity) ltac:(rewrite A; lra)) as [Fb H].
  rewrite A in H.
  destruct (plus _ _ Fa Fb ltac:(lra)) as [Fc E].
  destruct (plus _ _ Fc Ft ltac:(lra)) as [Fd U].
  assert (P : real32 t * real32 t <= 2 + 2*real32 q + 1/1000000).
  { pose proof (Rle_0_sqr (real32 q+1)). unfold Rsqr, squares in *. nra. }
  unfold air. lra.
Qed.

Lemma paired_radius (v s t:R) :
  -1 <= t <= 1 ->
  -3999993/10000 + 3/4 * (t*t) <= v <= 0 ->
  -/16384 <= s - t*10 <= /16384 ->
  squares v s * (1000001/1000000) < (400 - 2/10000)*(400 - 2/10000).
Proof.
  intros T V S.
  assert (M : -21 <= s + t*10 <= 21) by lra.
  assert (A : v*v + 299*(t*t) <= (3999993/10000)*(3999993/10000)).
  { pose proof (Rmult_le_compat_r 399 _ _ ltac:(lra) (proj1 V)).
    pose proof (Rmult_le_compat_r (-v) _ _ ltac:(lra) (proj1 V)).
    nra. }
  assert (B : s*s - 100*(t*t) <= 2/1000).
  { destruct (Rle_dec 0 (s - t*10)) as [P|P].
    - pose proof (Rmult_le_compat_l _ _ _ P (proj2 M)). nra.
    - pose proof (Rmult_le_compat_l (t*10-s) _ _ ltac:(lra) (proj1 M)).
      nra. }
  unfold squares. nra.
Qed.

(** The stronger threshold also applies to a later ordinary re-charge,
    independent of how its starting speed was built. *)
Definition recovery := forall r q t u w,
  300 <= real32 r <= 400849/1000 -> same_stick q t -> aligned u w ->
  trapped (probe (Float32.neg r) q t u w) 400.

Lemma recovery_checked : recovery.
Proof.
  intros r q t u w R P A.
  assert (N : finite32 (Float32.neg r)) by (apply neg_finite, notzero; lra).
  pose proof (paired_cost _ _ _ N ltac:(rewrite neg_value; lra) P) as H.
  destruct P as [Q [[G T] _]].
  destruct (one _ _ N ltac:(rewrite neg_value; lra) Q) as [F V].
  rewrite neg_value in V, H.
  destruct (exact_int 10 ltac:(lia)) as [K Ht].
  destruct (times _ _ G Ht ltac:(rewrite K; lra)) as [Fs S]. rewrite K in S.
  unfold probe, side_step. apply project; try assumption; try lra.
  apply (paired_radius _ _ _ T); lra.
Qed.

Definition boundary :=
  Delayed982.source = true /\ probe_source (single_int 4) (single_int 50) = true /\
  FrontData.boundary_checks /\ recovery /\
  forall v, finite32 v -> -401126/1000 <= real32 v <= -300 -> after_delay v.
Theorem checked : boundary.
Proof.
  exact (conj source_checked (conj pss_source_checked
    (conj FrontData.checked (conj recovery_checked after_delay_checked)))).
Qed.
End DelayedExit.

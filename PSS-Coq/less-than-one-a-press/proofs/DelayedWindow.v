(** Horizontal motion available after recharging, including the actual
    lateral budget for the first update that clears the wall plane. *)
From Coq Require Import Bool ZArith Reals Lra Lia.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats IEEE754_extra Integers.
From PSS.Proofs Require Import Source RailGate AxisSpeed GroundSource
  GroundSpeed FrontData SlideSpeed ChargeLimit Oblique982 Delayed982 DelayedExit.
Import ChargeLimit Delayed982 DelayedExit.
Local Open Scope R_scope.
Module DelayedWindow.

(** Keep lateral and forward components of the new *air* update together.
    These are independent of the stored slide components after the cap. *)
Definition eastward v q t u w := component (air v q) (side_step t) u w.

Lemma component_cost v s u w :
  finite32 v -> -401 <= real32 v <= 401 -> finite32 s -> -11 <= real32 s <= 11 ->
  unit u -> unit w ->
  finite32 (component v s u w) /\
  let x := real32 (component v s u w) in
  let y := real32 v * real32 u + real32 s * real32 w in
  x*x <= y*y + 17/100.
Proof.
  intros F V G L [A U] [B W].
  assert (P : -401 <= real32 v * real32 u <= 401) by nra.
  assert (Q : -11 <= real32 s * real32 w <= 11) by nra.
  destruct (times _ _ F A ltac:(lra)) as [Fi I].
  destruct (times _ _ G B ltac:(lra)) as [Fj J].
  destruct (plus _ _ Fi Fj ltac:(lra)) as [Fk K].
  split; [exact Fk|]. intros x y.
  assert (D : -2/10000 <= x-y <= 2/10000) by (unfold x, y, component; lra).
  assert (E : -413 <= y <= 413) by (unfold y; lra).
  clear - D E.
  assert (M : -827 <= x+y <= 827) by lra.
  destruct (Rle_dec 0 (x-y)) as [H|H].
  - pose proof (Rmult_le_compat_l _ _ _ H (proj2 M)). nra.
  - pose proof (Rmult_le_compat_l (y-x) _ _ ltac:(lra) (proj1 M)). nra.
Qed.

Lemma disk (r v s t u w x z:R) :
  400 <= r <= 401126/1000 -> -1 <= t <= 1 ->
  -r+8497/10000 + 3/4 * (t*t) <= v <= 0 ->
  -/16384 <= s - t*10 <= /16384 ->
  squares u w <= 1000001/1000000 ->
  x*x <= (v*u+s*w)*(v*u+s*w) + 17/100 ->
  z*z <= (v*w+s* -u)*(v*w+s* -u) + 17/100 ->
  squares x z < (r-849/1000)*(r-849/1000).
Proof.
  intros R T V S U X Zs.
  assert (M : -21 <= s + t*10 <= 21) by lra.
  assert (A : v*v + 299*(t*t) <= (r-8497/10000)*(r-8497/10000)).
  { assert (Y : 0 <= v+(r-8497/10000)) by nra.
    assert (J : 399 <= (r-8497/10000)-v) by lra.
    pose proof (Rmult_le_compat_l _ _ _ Y J) as H.
    nra. }
  assert (B : s*s - 100*(t*t) <= 2/1000).
  { destruct (Rle_dec 0 (s - t*10)) as [P|P].
    - pose proof (Rmult_le_compat_l _ _ _ P (proj2 M)). nra.
    - pose proof (Rmult_le_compat_l (t*10-s) _ _ ltac:(lra) (proj1 M)). nra. }
  assert (D : squares v s <= (r-8497/10000)*(r-8497/10000) + 2/1000).
  { unfold squares. clear - A B. nra. }
  pose proof (Rmult_le_compat_l (squares v s) _ _ ltac:(unfold squares; nra) U) as K.
  assert (W : squares x z <= squares v s * (1000001/1000000) + 34/100).
  { clear - K X Zs. unfold squares in *. nra. }
  clear - D W R. nra.
Qed.

Definition budget := forall r q t u w,
  400 <= real32 r <= 401126/1000 -> same_stick q t -> aligned u w ->
  let x := eastward (Float32.neg r) q t u w in
  let z := probe (Float32.neg r) q t u w in
  finite32 x /\ finite32 z /\
  squares (real32 x) (real32 z) < (real32 r-849/1000)*(real32 r-849/1000).

Lemma budget_checked : budget.
Proof.
  intros r q t u w R P [U [W D]] x z.
  assert (N : finite32 (Float32.neg r)) by (apply neg_finite, notzero; lra).
  pose proof (paired_cost _ _ _ N ltac:(rewrite neg_value; lra) P) as H.
  destruct P as [Q [[G T] _]].
  destruct (one _ _ N ltac:(rewrite neg_value; lra) Q) as [F V].
  rewrite neg_value in V, H.
  destruct (exact_int 10 ltac:(lia)) as [K Ht].
  destruct (times _ _ G Ht ltac:(rewrite K; lra)) as [Fs S]. rewrite K in S.
  assert (I : unit (Float32.neg u)).
  { destruct U as [Fu Y]. split; [now apply neg_finite|rewrite neg_value; lra]. }
  destruct (component_cost _ _ _ _ F ltac:(lra) Fs ltac:(lra) U W) as [Fx X].
  destruct (component_cost _ _ _ _ F ltac:(lra) Fs ltac:(lra) W I) as [Fz Zs].
  rewrite neg_value in Zs.
  split; [exact Fx|]. split; [exact Fz|].
  assert (B : real32 (air (Float32.neg r) q) <= 0) by lra.
  exact (disk _ _ _ _ _ _ _ _ R T (conj H B) S D X Zs).
Qed.

Definition exit_window := forall r q t u w,
  400 <= real32 r <= 401126/1000 -> same_stick q t -> aligned u w ->
  let x := eastward (Float32.neg r) q t u w in
  let z := probe (Float32.neg r) q t u w in
  0 <= real32 z -> passes Lower z = false ->
  (real32 r <= 400875428/1000000 -> -4577/1000 < real32 x < 4577/1000) /\
  (real32 r <= 400938/1000 -> -845/100 < real32 x < 845/100).

Lemma exit_window_checked : exit_window.
Proof.
  intros r q t u w R P A x z Z0 H.
  destruct (budget_checked _ _ _ _ _ R P A) as [_ [F G]].
  fold x z in G. fold z in F.
  assert (J : 400+1/4096 < real32 z).
  { destruct (Rlt_dec (400+1/4096) (real32 z)) as [J|J]; [exact J|].
    assert (V : real32 z <= ceiling Lower) by (unfold ceiling; lra).
    pose proof (retained _ F (conj Z0 V)). congruence. }
  clear - J G R. unfold squares in G. split; intro; nra.
Qed.

Definition boundary := budget /\ exit_window.
Theorem checked : boundary.
Proof. exact (conj budget_checked exit_window_checked). Qed.
End DelayedWindow.

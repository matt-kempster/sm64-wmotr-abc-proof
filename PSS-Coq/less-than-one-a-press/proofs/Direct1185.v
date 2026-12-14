(** Route from the fast rear turn to an incoming line at 1185.
    Distances stop BEFORE the final one or two updates. The path can
    include arbitrary intervening turns subject to the cut and speed
    bounds. Neither 1008 nor 1048 is required. The speed at the last
    1044 departure is a parameter in Transport1044.window. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From PSS.Proofs Require Import InsideRail Transport1042 Transport1044.
Import Transport1042.

Module Direct1185.
Local Open Scope R_scope.

(** Incoming motion at negative speed with yaw -12235 has positive X
    and negative Z. Right-wall pushes also have nonpositive projection
    on (2/5,1). Allow one unit in this projection over the last two
    updates. This is a geometric condition, not an execution theorem. *)
Definition inbound x z tx tz :=
  (2/5)*(tx-x)+(tz-z) <= 1.

(** Three road cuts after the completed turn on 1135. *)
Definition short_road d wx wz x z l :=
  exists z6 z7 z9,
    at_cut d (slice 5) z6 /\ at_cut d (slice 6) z7 /\ at_cut d (slice 8) z9 /\
    chord (-2003-wx) (z6-wz) + chord 1972 (z7-z6) +
    chord 651 (z9-z7) + chord (x-620) (z-z9) <= l.

Definition from_turn d :=
  forall t wx wz x z v s l e,
    Transport1044.window t -> wx <= -5807 ->
    short_road d wx wz x z l -> steps v s l e -> v <= 352784/1000 ->
    (forall tx tz, 2180 <= tx -> -4104 <= tz ->
      inbound x z tx tz -> t+5 <= s -> 97 < e) /\
    (2180 <= x -> -4000 <= z -> t+4 <= s -> 17 < e).

Lemma turn d : data d = true -> from_turn d.
Proof.
  intros H t wx wz x z v s l e R X (z6&z7&z9&G6&G7&G9&L) S V.
  unfold Transport1044.window in R.
  unfold data in H. apply andb_true_iff in H as [_ T].
  pose proof (gate_bound d (slice 5) _ T ltac:(cbn [slice cuts nth In]; tauto) G6) as K6.
  change ((-1) * (z6 - (-4217)) <= 0) in K6.
  pose proof (gate_bound d (slice 6) _ T ltac:(cbn [slice cuts nth In]; tauto) G7) as K7.
  change (1 * (z7 - (-5634)) <= 0) in K7.
  pose proof (gate_bound d (slice 8) _ T ltac:(cbn [slice cuts nth In]; tauto) G9) as K9.
  change (1 * (z9 - (-5702)) <= 0) in K9.
  pose proof (project (-2003-wx) (z6-wz) 100000 0 ltac:(lra)).
  pose proof (project 1972 (z7-z6) 81208 (-58353) ltac:(lra)).
  pose proof (project 651 (z9-z7) 100000 0 ltac:(lra)).
  split.
  - intros tx tz A B D U. unfold inbound in D.
    pose proof (project (x-620) (z-z9) 37136 92840 ltac:(lra)).
    pose proof (at_most _ _ _ _ 25 _ S V ltac:(lra) ltac:(lra)). lra.
  - intros A B U.
    pose proof (project (x-620) (z-z9) 67500 73780 ltac:(lra)).
    pose proof (at_most _ _ _ _ 26 _ S V ltac:(lra) ltac:(lra)). lra.
Qed.

(** From immediately after the reversal in the finish room. Allow
    the 1135-like bend to occur at any time. Now include the upper
    road cross-sections through X = 919 and X = 1184. *)
Definition rear_road d rx rz wx wz x z l :=
  exists z6 z7 z8 z9 z10 z11,
    at_cut d (slice 5) z6 /\ at_cut d (slice 6) z7 /\
    at_cut d (slice 7) z8 /\ at_cut d (slice 8) z9 /\
    at_cut d (slice 9) z10 /\ at_cut d (slice 10) z11 /\
    chord (wx-rx) (wz-rz) + chord (-2003-wx) (z6-wz) +
    chord 1972 (z7-z6) + chord 339 (z8-z7) +
    chord 312 (z9-z8) + chord 299 (z10-z9) +
    chord 265 (z11-z10) + chord (x-1184) (z-z11) <= l.

Lemma rear_length d rx rz wx wz x z l tx tz :
  data d = true -> 6092 <= rz -> wx+wz <= -10187 ->
  rear_road d rx rz wx wz x z l -> inbound x z tx tz ->
  1952978/100 + (37136*(tx-2180)+92840*(tz+4104))/100000 <= l.
Proof.
  intros H Zs W (z6&z7&z8&z9&z10&z11&G6&G7&G8&G9&G10&G11&L) D.
  unfold inbound in D. unfold data in H. apply andb_true_iff in H as [_ T].
  pose proof (gate_bound d (slice 5) _ T ltac:(cbn [slice cuts nth In]; tauto) G6) as K6.
  change ((-1) * (z6 - (-4217)) <= 0) in K6.
  pose proof (gate_bound d (slice 6) _ T ltac:(cbn [slice cuts nth In]; tauto) G7) as K7.
  change (1 * (z7 - (-5634)) <= 0) in K7.
  pose proof (gate_bound d (slice 7) _ T ltac:(cbn [slice cuts nth In]; tauto) G8) as K8.
  change (1 * (z8 - (-5717)) <= 0) in K8.
  pose proof (gate_bound d (slice 8) _ T ltac:(cbn [slice cuts nth In]; tauto) G9) as K9.
  change (1 * (z9 - (-5702)) <= 0) in K9.
  pose proof (gate_bound d (slice 9) _ T ltac:(cbn [slice cuts nth In]; tauto) G10) as K10.
  change (1 * (z10 - (-5544)) <= 0) in K10.
  pose proof (gate_bound d (slice 10) _ T ltac:(cbn [slice cuts nth In]; tauto) G11) as K11.
  change (1 * (z11 - (-5235)) <= 0) in K11.
  pose proof (project (wx-rx) (wz-rz) 0 (-100000) ltac:(lra)).
  pose proof (project (-2003-wx) (z6-wz) 100000 0 ltac:(lra)).
  pose proof (project 1972 (z7-z6) 81208 (-58353) ltac:(lra)).
  pose proof (project 339 (z8-z7) 97131 (-23781) ltac:(lra)).
  pose proof (project 312 (z9-z8) 99884 4802 ltac:(lra)).
  pose proof (project 299 (z10-z9) 88400 46700 ltac:(lra)).
  pose proof (project 265 (z11-z10) 65095 75910 ltac:(lra)).
  pose proof (project (x-1184) (z-z11) 37136 92840 ltac:(lra)).
  lra.
Qed.

Definition from_rear d :=
  forall t rx rz wx wz x z tx tz v s l e,
    Transport1044.window t -> 6092 <= rz -> wx+wz <= -10187 ->
    rear_road d rx rz wx wz x z l -> inbound x z tx tz ->
    steps v s l e -> t+5 <= s -> v <= 381808/1000 ->
    (2180 <= tx -> -4104 <= tz -> 15 < e) /\
    (2224 <= tx -> -4073 <= tz -> 60 < e).

Lemma rear d : data d = true -> from_rear d.
Proof.
  intros H t rx rz wx wz x z tx tz v s l e R Zs W L D S U V.
  unfold Transport1044.window in R.
  pose proof (rear_length _ _ _ _ _ _ _ _ _ _ H Zs W L D).
  pose proof (at_most _ _ _ _ 54 _ S V ltac:(lra) ltac:(lra)).
  split; intros; lra.
Qed.

Definition boundary := from_turn InsideRail.us /\ from_turn InsideRail.jp /\
                       from_rear InsideRail.us /\ from_rear InsideRail.jp.

Theorem checked : boundary.
Proof.
  pose proof maps_checked as M. unfold maps in M. apply andb_true_iff in M as [U J].
  exact (conj (turn _ U) (conj (turn _ J) (conj (rear _ U) (rear _ J)))).
Qed.

End Direct1185.

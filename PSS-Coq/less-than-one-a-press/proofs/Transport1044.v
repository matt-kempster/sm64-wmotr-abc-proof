(** Necessary travel for the new 1044 departure and its predecessors.
    The cap, corridor and per-update movement assumptions are explicit.
    The replay and reverse heading search are separate experiments. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From PSS.Proofs Require Import InsideRail Transport1042.
Import Transport1042.

Module Transport1044.
Local Open Scope R_scope.

(** Exact dyadic magnitudes. The endpoints are the lower assisted
    finish and the original 1044 target. No claim of a working finish
    for every intermediate speed is needed. *)
Definition window (target : R) := 10546107/32768 <= target <= 5275253/16384.

(** Retain the nine upstream cuts but choose a final projection pointing
    to the new destination. Reuse the prefix bound at the last cut. *)
Lemma stretch d mx x z l a b :
  data d = true -> on_road d mx x z l ->
  a*a+b*b <= 100000*100000 -> 21735 <= b ->
  14132*100000 + a*(x-620) + b*(z+5702) <= 100000*l.
Proof.
  intros H (x1&x2&x3&z4&z5&z6&z7&z8&z9&G1&G2&G3&G4&G5&G6&G7&G8&G9&L) N B.
  pose proof H as M. unfold data in M. apply andb_true_iff in M as [_ T].
  pose proof (gate_bound d (slice 8) _ T ltac:(cbn [slice cuts nth In]; tauto) G9) as K.
  change (1 * (z9 - (-5702)) <= 0) in K.
  assert (P : on_road d mx 620 z9 (l - chord (x-620) (z-z9))).
  { exists x1,x2,x3,z4,z5,z6,z7,z8,z9. do 9 (split; [assumption|]).
    assert (Z : chord (620-620) (z9-z9) = 0).
    { unfold chord. replace ((620-620)*(620-620)+(z9-z9)*(z9-z9)) with 0 by ring.
      apply sqrt_0. }
    rewrite Z. lra. }
  pose proof (length_bound _ _ _ _ _ H P).
  pose proof (project (x-620) (z-z9) a b N).
  assert (0 <= (b-21735)*(-5702-z9)) by (apply Rmult_le_pos; lra).
  lra.
Qed.

(** A strict starting-speed bound keeps the integer step count below
    the next threshold, even if a full first step is allowed. *)
Lemma below v s l e (m : Z) cap :
  steps v s l e -> v < cap -> IZR m + 1 <= cap ->
  cap - IZR m - 1 <= s ->
  l <= (IZR m+1) * (cap - IZR m/2) + e.
Proof.
  intros S V M U. destruct (allowance _ _ _ _ S) as [n [N [A D]]].
  assert ((n < m+1)%Z) by (apply lt_IZR; rewrite plus_IZR; lra).
  assert (0 <= IZR n <= IZR m) by (split; apply IZR_le; lia).
  assert (0 <= (IZR m - IZR n)*(cap - (IZR m+IZR n+1)/2)) by (apply Rmult_le_pos; lra).
  assert (0 <= (IZR n + 1)*(cap-v)) by (apply Rmult_le_pos; lra).
  nra.
Qed.

Definition limits d :=
  forall target, window target ->
  forall mx x z v s l e, on_road d mx x z l -> steps v s l e ->
    (147792/100 <= x -> -439847/100 <= z -> target <= s ->
      (v < target+45 -> 168 < e) /\ (v <= 362 -> 1670 < e)) /\
    (2224 <= x -> -4073 <= z -> target+3 <= s ->
      v < target+50 -> 16 < e) /\
    (2180 <= x -> -3406 <= z -> target+9 <= s ->
      v <= 376808/1000 -> 606 < e) /\
    (1440 <= x -> -3059 <= z -> target+12 <= s ->
      v <= 376808/1000 -> 1599 < e).

Lemma travel d : data d = true -> limits d.
Proof.
  intros H target Range mx x z v s l e R S. unfold window in Range.
  split.
  - intros X Zs U.
    pose proof (stretch _ _ _ _ _ 54976 83531 H R ltac:(lra) ltac:(lra)).
    split; intro V.
    + pose proof (below _ _ _ _ 44 _ S V ltac:(lra) ltac:(lra)). lra.
    + pose proof (at_most _ _ _ _ 40 _ S V ltac:(lra) ltac:(lra)). lra.
  - split.
    + intros X Zs U V.
      pose proof (stretch _ _ _ _ _ 70156 71260 H R ltac:(lra) ltac:(lra)).
      pose proof (below _ _ _ _ 46 _ S V ltac:(lra) ltac:(lra)). lra.
    + split; intros X Zs U V.
      * pose proof (stretch _ _ _ _ _ 60000 80000 H R ltac:(lra) ltac:(lra)).
        pose proof (at_most _ _ _ _ 45 _ S V ltac:(lra) ltac:(lra)). lra.
      * pose proof (stretch _ _ _ _ _ 29700 95487 H R ltac:(lra) ltac:(lra)).
        pose proof (at_most _ _ _ _ 42 _ S V ltac:(lra) ltac:(lra)). lra.
Qed.

(** A completed turn near 1135 and three later cuts, without fixing any
    other wall or its timing. The condition on wx+wz is an explicit
    enclosure of the bend. The replay's 1048 exit lies in the end region. *)
Definition via_bend d :=
  forall target, window target ->
  forall mx wx wz z6 z7 z9 x z v s l e,
    wx+wz <= -10187 ->
    at_cut d (slice 5) z6 -> at_cut d (slice 6) z7 -> at_cut d (slice 8) z9 ->
    chord (wx-mx) (wz-4067) + chord (-2003-wx) (z6-wz) +
    chord (1972) (z7-z6) + chord (651) (z9-z7) + chord (x-620) (z-z9) <= l ->
    1440 <= x -> -3800 <= z -> steps v s l e ->
    v <= 376808/1000 -> target+6 <= s -> 113 < e.

Lemma bend d : data d = true -> via_bend d.
Proof.
  intros H target Range mx wx wz z6 z7 z9 x z v s l e W G6 G7 G9 L X Zs S V U.
  unfold data in H. apply andb_true_iff in H as [_ T].
  pose proof (gate_bound d (slice 5) _ T ltac:(cbn [slice cuts nth In]; tauto) G6) as K6.
  change ((-1) * (z6 - (-4217)) <= 0) in K6.
  pose proof (gate_bound d (slice 6) _ T ltac:(cbn [slice cuts nth In]; tauto) G7) as K7.
  change (1 * (z7 - (-5634)) <= 0) in K7.
  pose proof (gate_bound d (slice 8) _ T ltac:(cbn [slice cuts nth In]; tauto) G9) as K9.
  change (1 * (z9 - (-5702)) <= 0) in K9.
  pose proof (project (wx-mx) (wz-4067) 0 (-100000) ltac:(lra)).
  pose proof (project (-2003-wx) (z6-wz) 100000 0 ltac:(lra)).
  pose proof (project 1972 (z7-z6) 81208 (-58353) ltac:(lra)).
  pose proof (project 651 (z9-z7) 100000 0 ltac:(lra)).
  pose proof (project (x-620) (z-z9) 39600 91800 ltac:(lra)).
  unfold window in Range.
  pose proof (at_most _ _ _ _ 48 _ S V ltac:(lra) ltac:(lra)). lra.
Qed.

(** The fast rear route at completed sample 3649. The first speed
    here is the NEXT update's magnitude. Dropping the intermediate
    X=308 cut weakens the requirement. The destination encloses the
    candidate 1185/1186 exits in the three-update reverse calculation. *)
Definition after_quick d :=
  forall target, window target ->
  forall px pz z7 z9 x z v s l e,
    px <= -1788 -> -3910 <= pz ->
    at_cut d (slice 6) z7 -> at_cut d (slice 8) z9 ->
    chord (-31-px) (z7-pz) + chord 651 (z9-z7) + chord (x-620) (z-z9) <= l ->
    2180 <= x -> -4104 <= z -> steps v s l e ->
    v <= 340784/1000 -> target+3 <= s -> 12 < e.

Lemma quick d : data d = true -> after_quick d.
Proof.
  intros H target Range px pz z7 z9 x z v s l e P Q G7 G9 L X Zs S V U.
  unfold data in H. apply andb_true_iff in H as [_ T].
  pose proof (gate_bound d (slice 6) _ T ltac:(cbn [slice cuts nth In]; tauto) G7) as K7.
  change (1 * (z7 - (-5634)) <= 0) in K7.
  pose proof (gate_bound d (slice 8) _ T ltac:(cbn [slice cuts nth In]; tauto) G9) as K9.
  change (1 * (z9 - (-5702)) <= 0) in K9.
  pose proof (project (-31-px) (z7-pz) 71380 (-70030) ltac:(lra)).
  pose proof (project 651 (z9-z7) 100000 0 ltac:(lra)).
  pose proof (project (x-620) (z-z9) 69840 71560 ltac:(lra)).
  unfold window in Range.
  pose proof (at_most _ _ _ _ 15 _ S V ltac:(lra) ltac:(lra)). lra.
Qed.

Definition boundary := limits InsideRail.us /\ limits InsideRail.jp /\
                       via_bend InsideRail.us /\ via_bend InsideRail.jp /\
                       after_quick InsideRail.us /\ after_quick InsideRail.jp.

Theorem checked : boundary.
Proof.
  pose proof maps_checked as M. unfold maps in M. apply andb_true_iff in M as [U J].
  exact (conj (travel _ U) (conj (travel _ J) (conj (bend _ U) (conj (bend _ J)
         (conj (quick _ U) (quick _ J)))))).
Qed.

End Transport1044.

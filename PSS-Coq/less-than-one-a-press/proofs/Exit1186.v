(** Necessary travel for the 1186 departure. The endpoints come from
    the JP continuations. The projected road cuts are checked on the two
    generated maps. As in Transport1042, crossing the cuts, the initial
    speed ceilings and the per-step travel conditions are hypotheses. *)
From Coq Require Import List Bool Reals Lra.
From PSS.Proofs Require Import InsideRail Transport1042 Transport1044 Direct1185.
Import Transport1042.

Module Exit1186.
Local Open Scope R_scope.

Definition fast := 10475804/32768.
Definition slow := 10445138/32768.

(** Include the lower assisted example on 1499 as well as the 1621
    band. No assumption that intermediate magnitudes give pickups. *)
Definition limits d :=
  forall mx x z v s l e, on_road d mx x z l -> steps v s l e ->
    (2200 <= x -> -4813 <= z ->
      (forall t, slow <= t <= fast -> t <= s -> v < t+46 -> 157 < e) /\
      (v <= 362 -> (slow <= s -> 962 < e) /\ (fast <= s -> 1281 < e))) /\
    (1479 <= x -> -4365 <= z -> fast+3 <= s -> v < fast+48 -> 164 < e) /\
    (2224 <= x -> -4030 <= z -> fast+6 <= s -> v < fast+53 -> 13 < e) /\
    (2224 <= x -> -3381 <= z -> fast+12 <= s -> v <= 376808/1000 -> 655 < e) /\
    (1504 <= x -> -3059 <= z -> fast+15 <= s -> v <= 376808/1000 -> 1619 < e).

Lemma travel d : data d = true -> limits d.
Proof.
  intros H mx x z v s l e R S. unfold fast, slow.
  split.
  - intros X Zs.
    pose proof (Transport1044.stretch _ _ _ _ _ 87151 49036 H R ltac:(lra) ltac:(lra)).
    split.
    + intros t T U V.
      pose proof (Transport1044.below _ _ _ _ 45 _ S V ltac:(lra) ltac:(lra)). lra.
    + intros V. split; intro U.
      * pose proof (at_most _ _ _ _ 43 _ S V ltac:(lra) ltac:(lra)). lra.
      * pose proof (at_most _ _ _ _ 42 _ S V ltac:(lra) ltac:(lra)). lra.
  - split.
    + intros X Zs U V.
      pose proof (Transport1044.stretch _ _ _ _ _ 54053 84132 H R ltac:(lra) ltac:(lra)).
      pose proof (Transport1044.below _ _ _ _ 44 _ S V ltac:(lra) ltac:(lra)). lra.
    + split.
      * intros X Zs U V.
        pose proof (Transport1044.stretch _ _ _ _ _ 69228 72162 H R ltac:(lra) ltac:(lra)).
        pose proof (Transport1044.below _ _ _ _ 46 _ S V ltac:(lra) ltac:(lra)). lra.
      * split; intros X Zs U V.
        -- pose proof (Transport1044.stretch _ _ _ _ _ 56852 82266 H R ltac:(lra) ltac:(lra)).
           pose proof (at_most _ _ _ _ 45 _ S V ltac:(lra) ltac:(lra)). lra.
        -- pose proof (Transport1044.stretch _ _ _ _ _ 31719 94835 H R ltac:(lra) ltac:(lra)).
           pose proof (at_most _ _ _ _ 42 _ S V ltac:(lra) ltac:(lra)). lra.
Qed.

(** Stop two updates before 1183. Allow a net projection of up to 34
    along (2/5,1) for those two updates. The caller supplies this
    inequality. It follows, for example, from projection <= 1 along
    (7/20,1) and an X advance <= 660. No particular earlier wall
    after the rear bend is required. *)
Definition via_1183 d :=
  forall rx rz wx wz x z tx tz v s l e,
    6092 <= rz -> wx+wz <= -10187 ->
    Direct1185.rear_road d rx rz wx wz x z l ->
    2224 <= tx -> -4030 <= tz -> 2/5*(tx-x)+(tz-z) <= 34 ->
    steps v s l e -> fast+8 <= s -> v <= 381808/1000 -> 69 < e.

Lemma rear d : data d = true -> via_1183 d.
Proof.
  intros H rx rz wx wz x z tx tz v s l e Zs W R X Zt D S U V.
  assert (P : Direct1185.inbound x z tx (tz-33)).
  { unfold Direct1185.inbound. lra. }
  pose proof (Direct1185.rear_length _ _ _ _ _ _ _ _ _ _ H Zs W R P).
  unfold fast in U.
  pose proof (at_most _ _ _ _ 54 _ S V ltac:(lra) ltac:(lra)). lra.
Qed.

(** Start with the movement after the measured turn at 1135. The
    1048 test ends at its departure. The 1183 test ends two updates
    before its departure and uses the same projection as via_1183. *)
Definition after_bend d :=
  forall wx wz x z v s l e,
    wx <= -5807 -> Direct1185.short_road d wx wz x z l ->
    steps v s l e -> v <= 352784/1000 ->
    (1500 <= x -> -3703 <= z -> fast+9 <= s -> 547 < e) /\
    (forall tx tz, 2224 <= tx -> -4030 <= tz ->
      2/5*(tx-x)+(tz-z) <= 34 -> fast+8 <= s -> 152 < e).

Lemma bend d : data d = true -> after_bend d.
Proof.
  intros H wx wz x z v s l e X (z6&z7&z9&G6&G7&G9&L) S V.
  unfold fast.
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
  - intros A B U.
    pose proof (project (x-620) (z-z9) 40290 91524 ltac:(lra)).
    pose proof (at_most _ _ _ _ 24 _ S V ltac:(lra) ltac:(lra)). lra.
  - intros tx tz A B D U.
    pose proof (project (x-620) (z-z9) 37136 92840 ltac:(lra)).
    pose proof (at_most _ _ _ _ 25 _ S V ltac:(lra) ltac:(lra)). lra.
Qed.

Definition boundary := limits InsideRail.us /\ limits InsideRail.jp /\
                       via_1183 InsideRail.us /\ via_1183 InsideRail.jp /\
                       after_bend InsideRail.us /\ after_bend InsideRail.jp.

Theorem checked : boundary.
Proof.
  pose proof maps_checked as M. unfold maps in M. apply andb_true_iff in M as [U J].
  exact (conj (travel _ U) (conj (travel _ J) (conj (rear _ U) (conj (rear _ J)
         (conj (bend _ U) (bend _ J)))))).
Qed.

End Exit1186.

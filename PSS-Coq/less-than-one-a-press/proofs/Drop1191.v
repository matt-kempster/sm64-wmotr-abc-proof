(** The second quarter-step beside 1191. Certified binary32 bounds on
    the two-push branch. Speed is measured AFTER the unit decrement.
    No blanket monotonicity of the collision result is assumed. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats IEEE754_extra Integers.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource
  GroundSpeed FrontData ChargeLimit T11Ground T11Pair T11Facing
  InsideRail Transport1042 Flight1191 Void1191 AirSteering.
Import ListNotations PSSMesh.
Module Drop1191.
Module F := T11Facing.
Module G := T11Ground.
Local Open Scope R_scope.
Local Transparent Float32.sub.

(** Endpoints undergo the same rounding as the interior. Each operation
    checks its own range before the next one consumes it. *)
Definition small f :=
  is_finite 24 128 f &&
  negb (Float32.cmp Clt f (single_int (-8192)) ||
        Float32.cmp Clt (single_int 8192) f).
Definition lim f := finite32 f /\ -8192 <= real32 f <= 8192.
Lemma small_ok f : small f = true -> lim f.
Proof.
  unfold small. rewrite andb_true_iff,negb_true_iff,orb_false_iff.
  intros [A [B C]]. destruct (exact_int (-8192) ltac:(lia)) as [L M].
  destruct (exact_int 8192 ltac:(lia)) as [H N].
  pose proof (F.no_lt _ _ A M B). pose proof (F.no_lt _ _ N A C).
  split; [exact A|lra].
Qed.

Record box := Box { low:float32; high:float32; ok:bool }.
Definition pack g a b := Box a b (g && small a && small b).
Definition inside i x := lim (low i) /\ lim (high i) /\ lim x /\
  real32 (low i) <= real32 x <= real32 (high i).
Definition sound i x := ok i = true -> inside i x.
Lemma packed g a b x :
  (g = true -> finite32 x /\ real32 a <= real32 x <= real32 b) ->
  sound (pack g a b) x.
Proof.
  unfold sound,inside,pack. cbn [low high ok].
  rewrite !andb_true_iff. intros H [[A B] C].
  apply small_ok in B,C. destruct (H A) as [D E].
  split; [exact B|]. split; [exact C|]. split; [split; [exact D|]|exact E].
  destruct B,C. lra.
Qed.

Definition fixed f := pack true f f.
Lemma fixed_ok f : sound (fixed f) f.
Proof.
  unfold fixed, sound, inside, pack. cbn [ok low high].
  rewrite !andb_true_iff. intros [[_ H] _]. apply small_ok in H.
  split; [exact H|]. split; [exact H|]. split; [exact H|lra].
Qed.
Definition plus i j := pack (ok i && ok j)
  (Float32.add (low i) (low j)) (Float32.add (high i) (high j)).
Definition minus i j := pack (ok i && ok j)
  (Float32.sub (low i) (high j)) (Float32.sub (high i) (low j)).
Definition scale c i :=
  let k := F.bounded c && ok i in
  if Float32.cmp Clt c (single_int 0)
  then pack k (Float32.mul c (high i)) (Float32.mul c (low i))
  else pack k (Float32.mul c (low i)) (Float32.mul c (high i)).
Definition divide x := Float32.div x (single_int 4).
Definition fourth i := pack (ok i) (divide (low i)) (divide (high i)).

Lemma adding a b : lim a -> lim b ->
  finite32 (Float32.add a b) /\ real32 (Float32.add a b) = rn (real32 a + real32 b).
Proof.
  intros [A B] [C D]. pose proof huge_size as Size.
  destruct (add_small a b 1 A C ltac:(lia) ltac:(lra)) as [L [M _]]. tauto.
Qed.
Lemma subtracting a b : lim a -> lim b ->
  finite32 (Float32.sub a b) /\ real32 (Float32.sub a b) = rn (real32 a - real32 b).
Proof.
  intros [A B] [C D]. pose proof huge_size as Size.
  pose proof (proj2 (room (real32 a-real32 b) 1 ltac:(lia) ltac:(lra))) as T.
  pose proof (Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan
    mode_NE a b A C) as H.
  fold rn in H. rewrite Rlt_bool_true in H by exact T.
  destruct H as [R [K _]]. split; [exact K|exact R].
Qed.
Lemma plus_ok i j x y : sound i x -> sound j y -> sound (plus i j) (Float32.add x y).
Proof.
  intros I J. apply packed. rewrite andb_true_iff. intros [A B].
  destruct (I A) as [L [H [X D]]]. destruct (J B) as [M [N [Y E]]].
  destruct (adding _ _ X Y) as [K R]. split; [exact K|].
  rewrite R,(proj2 (adding _ _ L M)),(proj2 (adding _ _ H N)).
  split; apply rn_le; lra.
Qed.
Lemma minus_ok i j x y : sound i x -> sound j y -> sound (minus i j) (Float32.sub x y).
Proof.
  intros I J. apply packed. rewrite andb_true_iff. intros [A B].
  destruct (I A) as [L [H [X D]]]. destruct (J B) as [M [N [Y E]]].
  destruct (subtracting _ _ X Y) as [K R]. split; [exact K|].
  rewrite R,(proj2 (subtracting _ _ L N)),(proj2 (subtracting _ _ H M)).
  split; apply rn_le; lra.
Qed.
Lemma fourth_ok i x : sound i x -> sound (fourth i) (divide x).
Proof.
  intro I. apply packed. intro A. destruct (I A) as [[L _] [[H _] [[X _] D]]].
  destruct (quarter _ X) as [K [R _]]. split; [exact K|].
  unfold divide. rewrite R,(proj1 (proj2 (quarter _ L))),(proj1 (proj2 (quarter _ H))).
  split; apply rn_le; lra.
Qed.
Lemma scale_ok c i x : sound i x -> sound (scale c i) (Float32.mul c x).
Proof.
  intro I. unfold scale. destruct (exact_int 0 ltac:(lia)) as [Z0 F0].
  destruct (Float32.cmp Clt c (single_int 0)) eqn:S;
    apply packed; rewrite andb_true_iff; intros [A B];
    apply F.unit in A as [C U];
    destruct (I B) as [[L M] [[H N] [[X Y] D]]];
    destruct (G.mul13 _ _ C L ltac:(nra)) as [_ [P _]];
    destruct (G.mul13 _ _ C H ltac:(nra)) as [_ [Q _]];
    destruct (G.mul13 _ _ C X ltac:(nra)) as [K [R _]];
    (split; [exact K|rewrite P,Q,R]).
  - apply (proj1 (lt_float _ _ C F0)) in S. split; apply rn_le; nra.
  - apply (F.no_lt _ _ C F0) in S. split; apply rn_le; nra.
Qed.

Local Open Scope Z_scope.
Definition x0 := word 1153754255.
Definition z0 := word 3317945137.
Definition y0 := word 3306093050.
Definition sine := word 1064660375.
Definition cosine := word 3197214173.
Definition grade := word 1065169842.
Definition nx := word 3205365973.
Definition nz := word 1062535488.
Definition off := word 1170219049.
Definition limit := word 1133149725.
Definition prior := word 1133149724.

Definition data d tab :=
  face d 1191 = Some ((1683,-2272,-6267),(1683,-2170,-6267),(999,-2211,-6723)) /\
  FrontData.coefficients d 1191 nx nz off = true /\
  (match face d 1502 with
   | Some t => FrontData.same (normal_y (normal t)) grade
   | None => false end) = true /\
  nth_error (F.dirs tab) (Z.to_nat (19402 / 16)) =
    Some (Init_float32 sine,Init_float32 cosine).

Definition delta c v := Float32.mul grade (divide (Float32.mul c v)).
Definition dist x z := Float32.add
  (Float32.add (Float32.mul nx x) (Float32.mul nz z)) off.
Definition shift r x z := Float32.sub (single_int r) (dist x z).
Definition step u c k := Float32.add u (Float32.mul c k).
Definition passes r h x z :=
  let y := Float32.add y0 (single_int h) in
  T11Pair.band (dist x z) (-r) r && T11Pair.band y (-2272) (-2170) &&
  T11Pair.edge true x y 1683 (-2272) 1683 (-2170) &&
  T11Pair.edge true x y 1683 (-2170) 999 (-2211) &&
  T11Pair.edge true x y 999 (-2211) 1683 (-2272).

(** Both 1191 contacts must be present on quarter one. The horizontal
    coordinates at the start of quarter two use their sequential pushes.
    As in the replay, assume 1502 supplies the grade both times. *)
Definition rawX v := Float32.add x0 (delta sine v).
Definition rawZ v := Float32.add z0 (delta cosine v).
Definition first v := shift 24 (rawX v) (rawZ v).
Definition lowerX v := step (rawX v) nx (first v).
Definition lowerZ v := step (rawZ v) nz (first v).
Definition second v := shift 50 (lowerX v) (lowerZ v).
Definition intended c x n v :=
  Float32.add (step (x v) n (second v)) (delta c v).
Definition qx := intended sine lowerX nx.
Definition qz := intended cosine lowerZ nz.
Definition crosses v :=
  passes 24 30 (rawX v) (rawZ v) && passes 50 60 (lowerX v) (lowerZ v) &&
  Float32.cmp Clt (single_int 1683) (qx v) &&
  Float32.cmp Clt (qz v) (single_int (-6267)).

Definition width c i := scale grade (fourth (scale c i)).
Definition correction r a b := minus (fixed (single_int r))
  (plus (plus (scale nx a) (scale nz b)) (fixed off)).
Definition bound i :=
  let dx := width sine i in let dz := width cosine i in
  let a := plus (fixed x0) dx in let b := plus (fixed z0) dz in
  let k := correction 24 a b in
  let p := plus a (scale nx k) in let q := plus b (scale nz k) in
  plus (plus p (scale nx (correction 50 p q))) dx.

Lemma correction_ok r a b x z : sound a x -> sound b z ->
  sound (correction r a b) (shift r x z).
Proof.
  intros A B. apply minus_ok; [apply fixed_ok|].
  apply plus_ok; [apply plus_ok; apply scale_ok; assumption|apply fixed_ok].
Qed.
Lemma bound_ok i v : sound i v -> sound (bound i) (qx v).
Proof.
  intro V.
  assert (D : forall c, sound (width c i) (delta c v)).
  { intro c. apply scale_ok, fourth_ok, scale_ok. exact V. }
  pose proof (plus_ok _ _ _ _ (fixed_ok x0) (D sine)) as X.
  pose proof (plus_ok _ _ _ _ (fixed_ok z0) (D cosine)) as Z0.
  pose proof (correction_ok 24 _ _ _ _ X Z0) as K.
  pose proof (plus_ok _ _ _ _ X (scale_ok nx _ _ K)) as U.
  pose proof (plus_ok _ _ _ _ Z0 (scale_ok nz _ _ K)) as W.
  pose proof (correction_ok 50 _ _ _ _ U W) as H.
  exact (plus_ok _ _ _ _ (plus_ok _ _ _ _ U (scale_ok nx _ _ H)) (D sine)).
Qed.

Definition reject a b :=
  let o := bound (pack true a b) in
  ok o && negb (Float32.cmp Clt (single_int 1683) (high o)).
Local Open Scope R_scope.
Lemma reject_ok a b v : reject a b = true -> finite32 v ->
  real32 a <= real32 v <= real32 b -> crosses v = false.
Proof.
  unfold reject. rewrite andb_true_iff, negb_true_iff.
  intros [A B] V R.
  assert (I : sound (pack true a b) v) by (apply packed; tauto).
  destruct (bound_ok _ _ I A) as [_ [[H _] [[X _] [_ L]]]].
  destruct (exact_int 1683 ltac:(lia)) as [_ F0].
  pose proof (F.no_lt _ _ F0 H B).
  assert (E : Float32.cmp Clt (single_int 1683) (qx v) = false).
  { destruct (Float32.cmp Clt (single_int 1683) (qx v)) eqn:C; [|reflexivity].
    apply (proj1 (lt_float _ _ F0 X)) in C. lra. }
  unfold crosses. rewrite E,andb_false_r. reflexivity.
Qed.

(** Partition by exact adjacent floats. Testing each upper endpoint in
    isolation would be unsound: the second intended X need not increase
    at every representable speed. *)
Fixpoint excludes top (cuts : list float32) :=
  match cuts with
  | [] => reject (single_int 0) top
  | a::rest =>
    let f := PSSGround.following a in
    is_finite 24 128 a && is_finite 24 128 f && reject f top && excludes a rest
  end.
Lemma excludes_ok cuts : forall top v, excludes top cuts = true ->
  finite32 v -> 0 <= real32 v <= real32 top -> crosses v = false.
Proof.
  induction cuts as [|a rest IH]; intros top v C V [L H].
  - destruct (exact_int 0 ltac:(lia)) as [E _].
    exact (reject_ok _ _ _ C V ltac:(lra)).
  - cbn [excludes] in C. repeat rewrite andb_true_iff in C.
    destruct C as [[[A B] D] E].
    destruct (Rle_dec (real32 v) (real32 a)) as [M|M].
    + exact (IH _ _ E V (conj L M)).
    + pose proof (PSSGround.successor _ _ A B (Rnot_le_lt _ _ M)).
      exact (reject_ok _ _ _ D V ltac:(lra)).
Qed.
Definition cuts := map word [1133149706;
  1133149651;
  1133149572;
  1133149368;
  1133148741;
  1133146939;
  1133142144;
  1133128935;
  1133092639;
  1132992883;
  1132718517;
  1131466505;
  1127319656;
  1080360761]%Z.
Lemma excluded : excludes prior cuts = true.
Proof. vm_compute. reflexivity. Qed.

Definition minimum :=
  crosses limit = true /\
  real32 limit = 9076253/32768 /\
  (forall v, finite32 v -> 0 <= real32 v -> crosses v = true ->
      real32 limit <= real32 v).
Lemma minimum_ok : minimum.
Proof.
  split; [vm_compute; reflexivity|]. split; [reflexivity|].
  intros v V L H. destruct (Rle_dec (real32 v) (real32 prior)) as [D|D].
  - pose proof (excludes_ok _ _ _ excluded V (conj L D)). congruence.
  - assert (A : finite32 prior) by (vm_compute; reflexivity).
    assert (B : finite32 (PSSGround.following prior)) by (vm_compute; reflexivity).
    assert (E : PSSGround.following prior = limit).
    { rewrite <- (Float32.of_to_bits (PSSGround.following prior)).
      vm_compute. reflexivity. }
    rewrite <- E. apply PSSGround.successor; [exact A|exact B|lra].
Qed.

(** Relate the speed before deceleration to the exact minimum above.
    Only the fixed branch with a positive incoming speed is in scope. *)
Definition input := word 1133182493.
Definition before := word 1133182492.
Definition loss v := Float32.sub v (single_int 1).
Definition entry :=
  crosses (loss input) = true /\ real32 input = 9109021/32768 /\
  (forall v, finite32 v -> 1 <= real32 v -> crosses (loss v) = true ->
    real32 input <= real32 v).
Lemma entry_ok : entry.
Proof.
  split; [vm_compute; reflexivity|]. split; [reflexivity|].
  intros v V L C. destruct (Rle_dec (real32 v) (real32 before)) as [D|D].
  - assert (B : real32 before = 9109020/32768) by reflexivity.
    assert (J : lim before) by (apply small_ok; vm_compute; reflexivity).
    assert (K : lim (single_int 1)) by (apply small_ok; vm_compute; reflexivity).
    assert (M : lim v) by (split; [exact V|lra]).
    destruct (subtracting _ _ M K) as [X H].
    pose proof (proj2 (subtracting _ _ J K)) as R.
    destruct (exact_int 1 ltac:(lia)) as [One _].
    change (real32 (single_int 1)=1) in One.
    assert (Old : real32 (loss before) = 9076252/32768) by reflexivity.
    assert (Z0 : rn 0 = 0).
    { destruct (exact_int 0 ltac:(lia)) as [O _].
      change (real32 (single_int 0) = 0) in O.
      rewrite <- O. apply rn_repr. }
    assert (P : 0 <= real32 (loss v)).
    { unfold loss. rewrite H, <- Z0. apply rn_le. lra. }
    pose proof (proj2 (proj2 minimum_ok) _ X P C).
    pose proof (proj1 (proj2 minimum_ok)).
    pose proof (rn_le (real32 v-real32 (single_int 1))
      (real32 before-real32 (single_int 1)) ltac:(lra)).
    unfold loss in *. lra.
  - assert (A : finite32 before) by (vm_compute; reflexivity).
    assert (B : finite32 (PSSGround.following before)) by (vm_compute; reflexivity).
    assert (E : PSSGround.following before = input).
    { rewrite <- (Float32.of_to_bits (PSSGround.following before)).
      vm_compute. reflexivity. }
    rewrite <- E. apply PSSGround.successor; [exact A|exact B|lra].
Qed.

(** Can speed buy a turn after crossing? The answer below concerns
    the unturned air action, not the Z rise, a dive or later actions. *)
Module A := Flight1191.
Module W := Void1191.
Lemma gate v : crosses v = true -> finite32 (qx v) -> finite32 (qz v) ->
  1683 < real32 (qx v) /\ real32 (qz v) < -6267.
Proof.
  unfold crosses. rewrite !andb_true_iff. intros [[[_ _] L] H] X Z0.
  destruct (exact_int 1683 ltac:(lia)) as [J K].
  destruct (exact_int (-6267) ltac:(lia)) as [M N].
  apply (proj1 (lt_float _ _ K X)) in L.
  apply (proj1 (lt_float _ _ Z0 N)) in H. split; lra.
Qed.

Lemma north d s x z : A.coeff d = true -> A.velocity d s x z ->
  finite32 s -> 273 <= real32 s <= 512 -> real32 z <= -67.
Proof.
  intros H (a&b&u&v&w&D&E&S&L&_&Z0) F0 R. subst z.
  apply andb_true_iff in H as [H I].
  destruct (A.values _ _ _ _ _ _ H D) as (_&B&_&P).
  destruct (A.values _ _ _ _ _ _ I E) as (_&V&_&Q).
  change (real32 b = -19086266/67108864) in P.
  change (real32 v = -64337500/67108864) in Q.
  destruct (G.mul13 _ _ F0 B ltac:(rewrite P; lra)) as [M [_ U]].
  destruct (G.mul13 _ _ S V ltac:(rewrite Q; lra)) as [N [_ T]].
  rewrite P in U. rewrite Q in T.
  destruct (G.plus13 _ _ M N ltac:(lra)) as [_ [_ Y]].
  unfold AirSteering.component. lra.
Qed.

Definition escape d := forall v,
  finite32 v -> crosses v = true -> finite32 (qx v) -> finite32 (qz v) -> 0 <= real32 v ->
  A.full d 0 (qx v) v /\
  (forall P Q, A.chain d (qx v) (qz v) P Q -> finite32 P -> finite32 Q ->
    real32 P <= 9000 -> -9000 <= real32 Q ->
    Float32.cmp Clt (G.distance P Q) (single_int (-50)) = true) /\
  (forall c x z, real32 v <= 512 -> real32 (qx v) <= 8192 -> -8192 <= real32 (qz v) ->
    finite32 c -> -1 <= real32 c <= 1 -> real32 (A.decay v c) <= 512 ->
    A.velocity d (A.decay v c) x z ->
    1747 < real32 (A.air (qx v) x) /\ real32 (A.air (qz v) z) < -6283).
Lemma escape_ok d : A.result d -> escape d.
Proof.
  intros (H&_&C&_&K&_) v V G0 X Z0 N.
  destruct (gate _ G0 X Z0) as [L R].
  pose proof (proj2 (proj2 minimum_ok) _ V N G0).
  pose proof (proj1 (proj2 minimum_ok)).
  split; [apply A.initial; lra|]. split.
  - intros P Q T. exact (K _ _ _ _ T L R).
  - intros c x z B M J F0 Y U T.
    destruct (A.change_ok v c V ltac:(lra) F0 Y) as [_ [F1 D]].
    pose proof (north _ _ _ _ H T F1 ltac:(lra)) as S.
    destruct (C _ _ _ T F1 ltac:(lra)) as (Fx&Fz&P&Q).
    pose proof (A.air_ok _ _ X ltac:(lra) Fx ltac:(lra)).
    pose proof (A.air_ok _ _ Z0 ltac:(lra) Fz ltac:(lra)). split; lra.
Qed.

Definition witness :=
  FrontData.same (Float32.sub (word 1133182493) (single_int 1)) limit &&
  FrontData.same (qx prior) (single_int 1683) &&
  FrontData.same (qx limit) (word 1154637828) &&
  FrontData.same (qz limit) (word 3317952841) &&
  Float32.cmp Cgt (word 3306070672)
    (Float32.add (single_int (-8191)) (single_int 100)).
Definition boundary :=
  data InsideRail.jp F.jp /\ data InsideRail.us F.us /\
  G.source = true /\ T11Pair.inputs = true /\ Transport1042.code = true /\
  F.code = true /\ witness = true /\ minimum /\ entry /\
  A.boundary /\ W.boundary /\ escape F.jp /\ escape F.us.
Theorem checked : boundary.
Proof.
  split; [unfold data; repeat split; vm_compute; reflexivity|].
  split; [unfold data; repeat split; vm_compute; reflexivity|].
  split; [exact G.source_checked|]. split; [exact T11Pair.inputs_checked|].
  split; [exact Transport1042.code_checked|].
  split; [exact F.code_ok|]. split; [vm_compute; reflexivity|].
  split; [exact minimum_ok|]. split; [exact entry_ok|].
  split; [exact flight1191_checked|]. split; [exact void1191_checked|].
  destruct flight1191_checked as [_ [_ [_ [_ [J U]]]]].
  exact (conj (escape_ok _ J) (escape_ok _ U)).
Qed.
End Drop1191.
Theorem drop1191_checked : Drop1191.boundary.
Proof. exact Drop1191.checked. Qed.

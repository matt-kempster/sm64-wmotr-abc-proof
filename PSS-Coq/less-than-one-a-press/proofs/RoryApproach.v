(** An obstruction to entering the prepared freefall east of Rory's pin.
    Use the generated floor vertices and direction tables of both editions.
    The flight hypothesis budgets *all* deviations from the horizontal
    air contributions, including the drop itself and position rounding.
    It is not assumed that every controller route uses such a flight. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource
  GroundSpeed T11Ground T11Facing EarlyGround Rail1177 AirSteering Brake868.
Import PSSMesh ListNotations.

Module RoryApproach.
Module B := Brake868.
Module E := EarlyGround.
Module F := T11Facing.
Module A := AirSteering.
Local Open Scope Z_scope.

(** Above the death floor, reaching farther east needs a higher support.
    The disjunction is for the whole triangle, with no Z restriction. *)
Definition range t :=
  (B.high B.y t <=? -8191) ||
  (B.high B.px t <=? 2378) ||
  ((B.high B.px t <=? 5000) && (-828 <=? B.low B.y t)) ||
  ((B.high B.px t <=? 6292) && (-450 <=? B.low B.y t)).

Definition floor_row data j :=
  match B.decode data (Z.of_nat j) with
  | None => false
  | Some t => (B.y (normal t) <=? 0) || range t
  end.
Definition survey data :=
  headers data && pair_at data (B.first 1126) 65 67 &&
  forallb (floor_row data) (seq 0 1126).
Lemma jp_map : survey E.jp = true. Proof. vm_compute. reflexivity. Qed.
Lemma us_map : survey E.us = true. Proof. vm_compute. reflexivity. Qed.

(** Inspect one slice of the generated sine table. In all 1089 bins
    the westward term is at least two thirds of the forward speed. *)
Definition west_entry (p : init_data * init_data) :=
  match fst p with
  | Init_float32 a =>
    match Rail1177.scaled a with
    | Some i => 3*i <=? -134217728
    | None => false end
  | _ => false end.
Fixpoint scan k (d : list (init_data * init_data)) :=
  match d with
  | [] => true
  | p::r => ((k <? 2528) || (3616 <? k) || west_entry p) && scan (k+1) r
  end.
Lemma jp_scan : scan 0 (F.dirs F.jp) = true. Proof. vm_compute. reflexivity. Qed.
Lemma us_scan : scan 0 (F.dirs F.us) = true. Proof. vm_compute. reflexivity. Qed.

Lemma scanned d k i p :
  scan k d = true -> nth_error d i = Some p ->
  2528 <= k + Z.of_nat i <= 3616 -> west_entry p = true.
Proof.
  revert k i. induction d as [|q r IH]; intros k [|i] S H L; try discriminate.
  - simpl in H. inversion H; subst q. simpl in S.
    rewrite andb_true_iff, !orb_true_iff, !Z.ltb_lt in S. intuition lia.
  - simpl in H. apply andb_true_iff in S as [_ S].
    exact (IH _ _ S H ltac:(lia)).
Qed.

Local Open Scope R_scope.
Definition bounds (x y : R) :=
  y <= -8191 \/ x <= 2378 \/ (x <= 5000 /\ -828 <= y) \/
  (x <= 6292 /\ -450 <= y).

Definition supports data :=
  forall i t x y z, (0 <= i < 1126)%Z ->
    B.decode data i = Some t -> (0 < B.y (normal t))%Z ->
    E.projected t x y z -> bounds x y.
Lemma projected data : survey data = true -> supports data.
Proof.
  intros S i t x y z I T U (a&b&c&L&M&N&Sum&X&Y&_).
  apply andb_true_iff in S as [_ S]. rewrite forallb_forall in S.
  specialize (S (Z.to_nat i) ltac:(apply in_seq;lia)).
  unfold floor_row in S. rewrite Z2Nat.id in S by lia. rewrite T in S.
  rewrite orb_true_iff, Z.leb_le in S. destruct S as [S|S]; [lia|].
  pose proof (B.linear_bounds B.px t _ _ _ L M N Sum) as HX.
  pose proof (B.linear_bounds B.y t _ _ _ L M N Sum) as HY.
  change (B.value B.px t a b c = x) in X.
  change (B.value B.y t a b c = y) in Y.
  rewrite X in HX. rewrite Y in HY.
  unfold range in S. rewrite !orb_true_iff, !andb_true_iff, !Z.leb_le in S.
  unfold bounds. destruct S as [[[S|S]|[V W]]|[V W]];
    repeat match goal with H : (_ <= _)%Z |- _ => apply IZR_le in H end; intuition lra.
Qed.

Lemma sine table yaw a c :
  scan 0 (F.dirs table) = true ->
  (-25088 <= yaw <= -7680)%Z ->
  nth_error (F.dirs table) (Z.to_nat ((65536 + yaw)/16)) =
    Some (Init_float32 a, Init_float32 c) ->
  real32 a <= -2/3.
Proof.
  intros S Y H.
  assert (R : (2528 <= (65536+yaw)/16 <= 3616)%Z).
  { split; [apply Z.div_le_lower_bound|apply Z.lt_succ_r; apply Z.div_lt_upper_bound]; lia. }
  pose proof (scanned _ _ _ _ S H ltac:(rewrite Z2Nat.id; lia)) as W.
  change ((match Rail1177.scaled a with
           | Some i => (3*i <=? -134217728)%Z
           | None => false end) = true) in W.
  destruct (Rail1177.scaled a) as [n|] eqn:K; [|discriminate].
  apply Z.leb_le in W. apply IZR_le in W. rewrite mult_IZR in W.
  rewrite (Rail1177.scaled_exact _ _ K). lra.
Qed.

Definition west table :=
  forall yaw a c b e v s,
  (-25088 <= yaw <= -7680)%Z ->
  nth_error (F.dirs table) (Z.to_nat ((65536 + yaw)/16)) =
    Some (Init_float32 a, Init_float32 c) ->
  In (Init_float32 b, Init_float32 e) (F.dirs table) ->
  finite32 v -> 290 <= real32 v <= 512 ->
  finite32 s -> -10 <= real32 s <= 10 ->
  real32 (A.component a b v s) <= -180.
Lemma west_ok table :
  F.complete table = true -> scan 0 (F.dirs table) = true -> west table.
Proof.
  intros C S yaw a c b e v s Y H J V M U N.
  pose proof (sine _ _ _ _ S Y H) as L. apply nth_error_In in H.
  destruct (F.entry_data F.road_boxes _ _ _ C H (or_introl eq_refl)) as [P _].
  destruct (F.entry_data F.road_boxes _ _ _ C J (or_introl eq_refl)) as [Q _].
  apply F.unit in P as [Fa Xa]. apply F.unit in Q as [Fb Xb].
  assert (D : -512 <= real32 v * real32 a <= -193) by nra.
  assert (E0 : -10 <= real32 s * real32 b <= 10) by nra.
  destruct (T11Ground.mul13 _ _ V Fa ltac:(lra)) as [F1 [_ R1]].
  destruct (T11Ground.mul13 _ _ U Fb ltac:(lra)) as [F2 [_ R2]].
  destruct (T11Ground.plus13 _ _ F1 F2 ltac:(lra)) as [_ [_ R3]].
  unfold A.component. lra.
Qed.
(** A sum of computed X velocities. This deliberately allows a different
    facing on every update. The second direction may be ANY entry, not
    necessarily the perpendicular, so an actual sideways correction fits
    once its magnitude has been bounded by AirSteering.lateral. *)
Inductive flight table : Z -> R -> Prop :=
| zero : flight table 0%Z 0
| advance : forall n dx yaw a c b e v s,
    flight table n dx ->
    (-25088 <= yaw <= -7680)%Z ->
    nth_error (F.dirs table) (Z.to_nat ((65536 + yaw)/16)) =
      Some (Init_float32 a, Init_float32 c) ->
    In (Init_float32 b, Init_float32 e) (F.dirs table) ->
    finite32 v -> 290 <= real32 v <= 512 ->
    finite32 s -> -10 <= real32 s <= 10 ->
    flight table (n+1)%Z (dx + real32 (A.component a b v s)).

Lemma distance table : west table -> forall n dx,
  flight table n dx -> dx <= -180 * IZR n.
Proof.
  intros W n dx H. induction H as [|n dx yaw a c b e v s D IH Y H J V M U N].
  - simpl. lra.
  - rewrite plus_IZR. pose proof (W yaw a c b e v s Y H J V M U N). lra.
Qed.

(** We allow up to 600 extra units east in total, relative to the exact
    projection of the old support plus the air sum. The vertical test is
    a +/-100 allowance around the usual fall from zero, gravity 4, cap 75.
    It is an explicit assumption, not a proof of gravity execution. *)
Definition approach x y n dx X Y :=
  X <= x + dx + 600 /\
  -100 <= Y - (y - B.descent (IZR n)) <= 100.

Lemma gap x y n dx X Y :
  bounds x y -> (5 <= n)%Z -> dx <= -180 * IZR n ->
  approach x y n dx X Y ->
  -1900 <= Y <= -1820 -> X < 2150.
Proof.
  intros P N D [H V] Target.
  apply IZR_le in N.
  unfold B.descent in V. destruct Rle_dec.
  - assert (A : 0 <= IZR n * (IZR n - 1)) by nra.
    assert (C : 2 * IZR n * (IZR n - 1) <= 684) by nra.
    unfold bounds in P. intuition lra.
  - unfold bounds in P. intuition lra.
Qed.

Definition obstruction data table :=
  forall i t x y z n dx X Y, (0 <= i < 1126)%Z ->
    B.decode data i = Some t -> (0 < B.y (normal t))%Z ->
    E.projected t x y z -> (5 <= n)%Z ->
    flight table n dx -> approach x y n dx X Y ->
    -1900 <= Y <= -1820 -> X < 2150.
Lemma exclusion data table :
  supports data -> west table -> obstruction data table.
Proof.
  intros S W i t x y z n dx X Y I T U P N D.
  exact (gap _ _ _ _ _ _ (S _ _ _ _ _ I T U P) N (distance _ W _ _ D)).
Qed.

Definition boundary :=
  supports E.jp /\ supports E.us /\ west F.jp /\ west F.us /\
  obstruction E.jp F.jp /\ obstruction E.us F.us.
Theorem checked : boundary.
Proof.
  pose proof (projected _ jp_map) as J. pose proof (projected _ us_map) as U.
  pose proof (west_ok _ F.jp_ok jp_scan) as A0.
  pose proof (west_ok _ F.us_ok us_scan) as B0.
  exact (conj J (conj U (conj A0 (conj B0
    (conj (exclusion _ _ J A0) (exclusion _ _ U B0)))))).
Qed.
End RoryApproach.

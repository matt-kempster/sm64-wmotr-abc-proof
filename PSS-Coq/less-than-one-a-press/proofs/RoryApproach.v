(** An obstruction to entering the prepared freefall east of Rory's pin.
    Use the generated floor vertices and direction tables of both editions.
    The flight hypothesis budgets *all* deviations from the horizontal
    air contributions, including the drop itself and position rounding.
    It is not assumed that every controller route uses such a flight. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource
  GroundSpeed T11Ground T11Facing EarlyGround Rail1177 AirSteering Brake868
  RoryCosine.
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

(** A second question is whether the short bounce can open a 500-unit
    gap over floor 1585. This bound only concerns full air updates. It
    allows any steering, given the cumulative Z bound. The two extra
    units include initial offset, height errors and other corrections. *)
Definition rise n := (75/2)*n - 2*n*(n-1).
Definition travel_at v n := v*n + (16/100)*n*(n+1)/2.
Definition clearance_at v limit := forall n dz dy drop g : R,
  0 <= n -> dz <= travel_at v n -> dy <= rise n ->
  drop <= (95/1000)*dz -> g <= dy + drop + 2 -> g < limit.
Definition clearance := clearance_at 245 497.
Lemma clearance_ok : clearance.
Proof.
  intros n dz dy drop g N Z0 Y0 D G. unfold travel_at in Z0. unfold rise in Y0.
  pose proof (Rle_0_sqr (n - 313913/19924)) as H. unfold Rsqr in H. nra.
Qed.

(** The wider allowance covers faster bounces. Even the upper envelope
    with slope 95/1000 peaks below 500 at n = 314863/19924. *)
Lemma clearance247_ok : clearance_at 247 500.
Proof.
  intros n dz dy drop g N Z0 Y0 D G. unfold travel_at in Z0. unfold rise in Y0.
  pose proof (Rle_0_sqr (n - 314863/19924)) as H. unfold Rsqr in H. nra.
Qed.

Definition floor1585 : triangle :=
  ((-6869,-4034,-1778),(-6869,-4490,3047),(-5845,-4490,3047))%Z.
Lemma plane1585 x y z : E.projected floor1585 x y z ->
  -4490 <= y <= -4034 /\ 4825*(y + 4490) = 456*(3047 - z).
Proof.
  intros (a&b&c&L&M&N&S&_&Y&Z0).
  change (a*(-4034) + b*(-4490) + c*(-4490) = y) in Y.
  change (a*(-1778) + b*3047 + c*3047 = z) in Z0. split; lra.
Qed.

(** Both projected floor points must be on triangle 1585. Use the whole
    triangle's vertical span at n = 29, before terminal speed affects
    the displacement. Negative clearance means that continuation above
    this floor through that update would contradict the hypotheses. *)
Definition bounce1585_at data v limit :=
  face data 1585 = Some floor1585 /\
  forall t x y z X Y Z0 n dy g,
  face data 1585 = Some t ->
  E.projected t x y z -> E.projected t X Y Z0 ->
  0 <= n <= 29 -> Z0-z <= travel_at v n -> dy <= rise n ->
  g <= dy + (y-Y) + 2 ->
  (4825*(y-Y) = 456*(Z0-z) /\ g < limit /\ (n = 29 -> g < 0)).
Lemma bounce1585_at_ok data v limit :
  0 <= v -> clearance_at v limit ->
  face data 1585 = Some floor1585 -> bounce1585_at data v limit.
Proof.
  intros V C T. split; [exact T|].
  intros t x y z X Y Z0 n dy g F P Q N Z1 D G.
  rewrite T in F. inversion F; subst t.
  destruct (plane1585 _ _ _ P) as [H A0].
  destruct (plane1585 _ _ _ Q) as [K A1].
  split; [lra|]. split.
  - apply (C n (Rmax 0 (Z0-z)) dy (y-Y) g); try assumption.
    + lra.
    + apply Rmax_lub; [unfold travel_at; nra|exact Z1].
    + pose proof (Rmax_r 0 (Z0-z)). pose proof (Rmax_l 0 (Z0-z)). lra.
  - intros E0. subst n. unfold rise in D. lra.
Qed.

Definition bounce1585 data := bounce1585_at data 245 497.
Lemma bounce1585_ok data :
  face data 1585 = Some floor1585 -> bounce1585 data.
Proof. apply bounce1585_at_ok; [lra|exact clearance_ok]. Qed.

Lemma bounce1585_247_ok data :
  face data 1585 = Some floor1585 -> bounce1585_at data 247 500.
Proof. apply bounce1585_at_ok; [lra|exact clearance247_ok]. Qed.

(** A change of floor is allowed. The three candidate landing faces
    have a common plane. Every other upward static face either stays
    above a parallel plane 2905/4825 lower or is at the death floor. *)
Local Open Scope Z_scope.
Definition offset (p : point) :=
  4825*(B.y p+4034) + 456*(B.z p+1778).
Definition road_row data j :=
  match B.decode data (Z.of_nat j) with
  | None => false
  | Some t => (B.y (normal t) <=? 0) || (B.high B.y t <=? -8191) ||
              (-2905 <=? B.low offset t)
  end.
Definition flat data k :=
  match face data k with
  | Some t => (B.low offset t =? 0) && (B.high offset t =? 0)
  | None => false
  end.
Definition roads data :=
  forallb (flat data) [1410;1417;1585] &&
  forallb (road_row data) (seq 0 1126).
Lemma roads_jp : roads E.jp = true. Proof. vm_compute. reflexivity. Qed.
Lemma roads_us : roads E.us = true. Proof. vm_compute. reflexivity. Qed.

Local Open Scope R_scope.
Definition height_term y z := 4825*(y+4034) + 456*(z+1778).
Lemma plane_span t x y z : E.projected t x y z ->
  IZR (B.low offset t) <= height_term y z <= IZR (B.high offset t).
Proof.
  intros (a&b&c&L&M&N&Sum&_&Y&Z0).
  pose proof (B.linear_bounds offset t _ _ _ L M N Sum) as H.
  replace (height_term y z) with (B.value offset t a b c); [exact H|].
  subst y z. destruct t as [[p q] r].
  unfold height_term, B.value, E.mix, offset, B.y, B.z.
  repeat (rewrite plus_IZR || rewrite mult_IZR). nra.
Qed.

Definition road_drop data :=
  forall k t x y z i u X Y Z0,
  In k [1410;1417;1585]%Z -> face data k = Some t ->
  E.projected t x y z ->
  (0 <= i < 1126)%Z -> B.decode data i = Some u ->
  (0 < B.y (normal u))%Z -> E.projected u X Y Z0 ->
  -8191 < Y -> 4825*(y-Y) <= 456*(Z0-z)+2905.
Lemma road_drop_ok data : roads data = true -> road_drop data.
Proof.
  intros H k t x y z i u X Y Z0 K T P I U V Q Live.
  unfold roads in H. rewrite andb_true_iff, !forallb_forall in H.
  destruct H as [A D]. specialize (A k K).
  unfold flat in A. rewrite T in A. rewrite andb_true_iff, !Z.eqb_eq in A.
  pose proof (plane_span _ _ _ _ P) as F.
  destruct A as [A C]. rewrite A,C in F.
  specialize (D (Z.to_nat i) ltac:(apply in_seq;lia)).
  unfold road_row in D. rewrite Z2Nat.id in D by lia. rewrite U in D.
  rewrite !orb_true_iff, !Z.leb_le in D.
  destruct D as [[D|D]|D]; [lia| |].
  - destruct Q as (a&b&c&L&M&N&Sum&_&E0&_).
    pose proof (B.linear_bounds B.y u _ _ _ L M N Sum) as HY.
    change (B.value B.y u a b c = Y) in E0.
    rewrite E0 in HY. apply IZR_le in D. lra.
  - pose proof (plane_span _ _ _ _ Q) as G.
    apply IZR_le in D. unfold height_term in *. lra.
Qed.

(** The maximum for integer updates is at 16. Between 15 and 16
    the continuous parabola is slightly higher. Include one extra
    unit of forward displacement and two units of height error. *)
Lemma any_248 n dz dy drop g :
  (0 <= n)%Z -> dz <= travel_at 248 (IZR n)+1 ->
  dy <= rise (IZR n) -> 4825*drop <= 456*dz+2905 ->
  g <= dy+drop+2 -> g < 499760/1000.
Proof.
  intros N Z0 Y D G. unfold travel_at in Z0. unfold rise in Y.
  assert (S : 0 <= (IZR n-15)*(IZR n-16)).
  { destruct (Z_le_gt_dec n 15) as [H|H].
    - apply IZR_le in H. nra.
    - assert (K : (16 <= n)%Z) by lia. apply IZR_le in K. nra. }
  destruct (Z_le_gt_dec n 15) as [H|H].
  - apply IZR_le in H. nra.
  - assert (K : (16 <= n)%Z) by lia. apply IZR_le in K. nra.
Qed.

(** Both floor projections refer to the static mesh, but the second
    one can be on any upward face above the void. Only the net Z
    allowance matters. It includes any sideways gains and wall pushes. *)
Definition cross_road data table :=
  forall k t x y z i u X Y Z0 n dy g,
  In k [1410;1417;1585]%Z -> face data k = Some t ->
  E.projected t x y z ->
  (0 <= i < 1126)%Z -> B.decode data i = Some u ->
  (0 < B.y (normal u))%Z -> E.projected u X Y Z0 -> -8191 < Y ->
  (0 <= n <= 29)%Z -> dy <= rise (IZR n) -> g <= dy+(y-Y)+2 ->
  (Z0-z <= travel_at 248 (IZR n)+1 -> g < 499760/1000) /\
  (forall dz, RoryCosine.projection table n dz -> Z0-z <= dz+1 -> g < 500).

Lemma cross_road_ok data table :
  roads data = true -> RoryCosine.clearance table -> cross_road data table.
Proof.
  intros R0 C k t x y z i u X Y Z0 n dy g K T P I U V Q Live [N EndN] H G.
  pose proof (road_drop_ok _ R0 k t x y z i u X Y Z0 K T P I U V Q Live) as D.
  split.
  - intro W. exact (any_248 n (Z0-z) dy (y-Y) g N W H D G).
  - intros dz F0 W. exact (C n dz (Z0-z) dy (y-Y) g F0 W H D G).
Qed.

Definition boundary :=
  supports E.jp /\ supports E.us /\ west F.jp /\ west F.us /\
  obstruction E.jp F.jp /\ obstruction E.us F.us /\
  clearance /\ bounce1585 E.jp /\ bounce1585 E.us /\
  clearance_at 247 500 /\ bounce1585_at E.jp 247 500 /\ bounce1585_at E.us 247 500 /\
  (road_drop E.jp /\ road_drop E.us) /\
  (cross_road E.jp F.jp /\ cross_road E.us F.us).
Theorem checked : boundary.
Proof.
  pose proof (projected _ jp_map) as J. pose proof (projected _ us_map) as U.
  pose proof (west_ok _ F.jp_ok jp_scan) as A0.
  pose proof (west_ok _ F.us_ok us_scan) as B0.
  split; [exact J|]. split; [exact U|]. split; [exact A0|]. split; [exact B0|].
  split; [exact (exclusion _ _ J A0)|]. split; [exact (exclusion _ _ U B0)|].
  assert (JP : face E.jp 1585 = Some floor1585) by (vm_compute; reflexivity).
  assert (US : face E.us 1585 = Some floor1585) by (vm_compute; reflexivity).
  split; [exact clearance_ok|].
  split; [exact (bounce1585_ok _ JP)|]. split; [exact (bounce1585_ok _ US)|].
  split; [exact clearance247_ok|].
  split; [exact (bounce1585_247_ok _ JP)|]. split; [exact (bounce1585_247_ok _ US)|].
  destruct RoryCosine.checked as [CJ CU].
  exact (conj (conj (road_drop_ok _ roads_jp) (road_drop_ok _ roads_us))
    (conj (cross_road_ok _ _ roads_jp CJ) (cross_road_ok _ _ roads_us CU))).
Qed.
End RoryApproach.

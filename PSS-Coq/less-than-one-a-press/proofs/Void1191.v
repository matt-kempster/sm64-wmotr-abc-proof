(** Escape to the outside of 1191. Use the same 1126 static triangles
    as the height bound for Rory's approach. This concerns support below
    a low airborne Mario, not arbitrary travel at entrance-room height. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats IEEE754_extra Integers.
From PSS.Proofs Require Import Mesh Source RailGate EarlyGround Brake868 InsideRail
  EastTurn SecondTurn WallOrders T11Ground Return1191.
Import ListNotations PSSMesh.
Module Void1191.
Module B := Brake868.
Module E := EarlyGround.
Module I := InsideRail.
Module W := WallOrders.

Local Open Scope Z_scope.
Definition tilt p := B.px p - 17 * B.y p.
Definition above t :=
  (B.y (normal t) <=? 0) || (B.high B.y t <=? -8191) ||
  (B.high B.px t <? 1684) || (-6268 <? B.low B.z t) ||
  (-2175 <=? B.low B.y t) || (B.high tilt t <=? 38647).

(** For a vertical wall, the game clips on Z if the X normal is
    dominant, otherwise on X. Use the existing projection classifier.
    Pad the transverse coordinate by 100 and require the projected
    coordinate to remain inside its vertex range. *)
Definition clips t :=
  (B.low B.y t <=? -1995) && (1584 <=? B.high B.px t) &&
  (B.low B.z t <=? -6168) &&
  (if I.use_z (I.project t) then B.low B.z t <=? -6268
   else 1684 <=? B.high B.px t).
Definition gentle table t :=
  match EastTurn.surface_yaw table t with
  | Some h => Z.abs (SecondTurn.short (h - 19402)) <=? 24576
  | None => false end.
Definition outward table i t :=
  negb (I.wall t && clips t) ||
  ((290 <=? i) && (i <=? 293) && (0 <? B.px (normal t)) &&
   (B.y (normal t) =? 0) && (B.z (normal t) <? 0) && gentle table t).
Definition scan d table :=
  forallb (fun n => let i := Z.of_nat n in
    match B.decode d i with
    | Some t => above t && outward table i t
    | None => false end) (seq 0 1126).
Lemma jp : scan E.jp W.jp_atan = true. Proof. vm_compute. reflexivity. Qed.
Lemma us : scan E.us W.us_atan = true. Proof. vm_compute. reflexivity. Qed.
Lemma row d table i t : scan d table = true ->
  0 <= i < 1126 -> B.decode d i = Some t ->
  above t = true /\ outward table i t = true.
Proof.
  intros H A T. unfold scan in H. rewrite forallb_forall in H.
  specialize (H (Z.to_nat i) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id, T, andb_true_iff in H by lia. exact H.
Qed.

Local Open Scope R_scope.
Definition minimum d := forall i t x y z,
  (0 <= i < 1126)%Z -> B.decode d i = Some t ->
  (0 < B.y (normal t))%Z -> E.projected t x y z -> -8191 < y ->
  1684 <= x -> z <= -6268 -> -2175 <= y.
Lemma tilt_value t a b c :
  B.value tilt t a b c = B.value B.px t a b c - 17 * B.value B.y t a b c.
Proof.
  destruct t as [[p q] r]. unfold B.value, E.mix, tilt.
  rewrite !minus_IZR, !mult_IZR. ring.
Qed.
Lemma minimum_ok d table : scan d table = true -> minimum d.
Proof.
  intros H i t x y z A T N (a&b&c&L&M&U&S&X&Y&Z0) D V R.
  destruct (row _ _ _ _ H A T) as [F _].
  change (B.value B.px t a b c = x) in X.
  change (B.value B.y t a b c = y) in Y.
  change (B.value B.z t a b c = z) in Z0.
  pose proof (B.linear_bounds B.px t _ _ _ L M U S) as P. rewrite X in P.
  pose proof (B.linear_bounds B.y t _ _ _ L M U S) as Q. rewrite Y in Q.
  pose proof (B.linear_bounds B.z t _ _ _ L M U S) as G. rewrite Z0 in G.
  pose proof (B.linear_bounds tilt t _ _ _ L M U S) as K.
  rewrite tilt_value, X, Y in K.
  unfold above in F. rewrite !orb_true_iff, !Z.leb_le, !Z.ltb_lt in F.
  destruct F as [[[[[F|F]|F]|F]|F]|F]; try lia;
    first [apply IZR_le in F | apply IZR_lt in F]; lra.
Qed.
Lemma jp_minimum : minimum E.jp. Proof. exact (minimum_ok _ _ jp). Qed.
Lemma us_minimum : minimum E.us. Proof. exact (minimum_ok _ _ us). Qed.

(** The floor check in find_floor_from_list uses the queried Y minus
    (height + -78). Permit a unit of deviation in the returned height.
    X and Z above are the floor query's coordinates, after truncation. *)
Local Transparent Float32.cmp Float32.compare.
Definition rejected d := forall i t x y z a h,
  (0 <= i < 1126)%Z -> B.decode d i = Some t ->
  (0 < B.y (normal t))%Z -> E.projected t x y z -> -8191 < y ->
  1684 <= x -> z <= -6268 -> finite32 a -> finite32 h ->
  -8192 <= real32 a <= -2280 -> y - 1 <= real32 h <= 8192 ->
  Float32.cmp Clt
    (Float32.sub a (Float32.add h (Float32.neg (single_int 78))))
    (single_int 0) = true.
Lemma rejected_ok d : minimum d -> rejected d.
Proof.
  intros H i t x y z a h A T N P Y X Z0 Fa Fh Q R.
  pose proof (H _ _ _ _ _ A T N P Y X Z0).
  destruct (exact_int 78 ltac:(lia)) as [K F].
  destruct (exact_int 0 ltac:(lia)) as [L G].
  pose proof (neg_value (single_int 78)) as J. rewrite K in J.
  destruct (T11Ground.plus13 _ _ Fh (neg_finite _ F) ltac:(lra)) as [U [_ B0]].
  destruct (Return1191.minus18 _ _ Fa U ltac:(lra)) as [V C].
  unfold Float32.cmp, Float32.compare. rewrite Bcompare_correct by assumption.
  rewrite Rcompare_Lt by (fold real32; lra). reflexivity.
Qed.

Definition contact t x z :=
  IZR (B.low B.y t) <= -1995 /\
  x <= IZR (B.high B.px t) + 100 /\ IZR (B.low B.z t) - 100 <= z /\
  (if I.use_z (I.project t) then IZR (B.low B.z t) <= z
   else x <= IZR (B.high B.px t)).
Lemma clip_ok t x z : 1684 <= x -> z <= -6268 -> contact t x z -> clips t = true.
Proof.
  intros X Z0 (A&B0&C&D). unfold clips.
  rewrite !andb_true_iff, !Z.leb_le. repeat split; try (apply le_IZR; lra).
  destruct (I.use_z (I.project t)); apply Z.leb_le; apply le_IZR; lra.
Qed.

(** A nonnegative displacement along the computed plane normal
    cannot take Mario west or toward greater Z. Include the normal's
    signed yaw difference for the ordinary air-wall test. *)
Definition walls d table := forall i t x z,
  (0 <= i < 1126)%Z -> B.decode d i = Some t ->
  I.wall t = true -> 1684 <= x -> z <= -6268 -> contact t x z ->
  (973 <= i+683 <= 976)%Z /\
  (0 < B.px (normal t) /\ B.y (normal t) = 0 /\ B.z (normal t) < 0)%Z /\
  (exists h, EastTurn.surface_yaw table t = Some h /\
    (Z.abs (SecondTurn.short (h - 19402)) <= 24576)%Z) /\
  forall k : R, 0 <= k ->
    x <= x + k*IZR (B.px (normal t)) /\ z + k*IZR (B.z (normal t)) <= z.
Lemma walls_ok d table : scan d table = true -> walls d table.
Proof.
  intros H i t x z A T W0 X Z0 C.
  destruct (row _ _ _ _ H A T) as [_ F].
  unfold outward in F. rewrite W0, (clip_ok _ _ _ X Z0 C) in F.
  cbn [andb negb orb] in F.
  rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt, Z.eqb_eq in F.
  destruct F as [[[[[D E0] J] K] L] M].
  split; [lia|]. split; [tauto|]. split.
  - unfold gentle in M. destruct (EastTurn.surface_yaw table t) as [h|] eqn:V;
      [exists h; split; [reflexivity|now apply Z.leb_le]|discriminate].
  - intros k R. apply IZR_lt in J,L. split; nra.
Qed.

Definition boundary :=
  minimum E.jp /\ minimum E.us /\ B.sources = true /\
  rejected E.jp /\ rejected E.us /\
  walls E.jp W.jp_atan /\ walls E.us W.us_atan.
Theorem checked : boundary.
Proof.
  exact (conj jp_minimum (conj us_minimum (conj (proj1 B.threshold_ok)
    (conj (rejected_ok _ jp_minimum) (conj (rejected_ok _ us_minimum)
      (conj (walls_ok _ _ jp) (walls_ok _ _ us))))))).
Qed.
End Void1191.
Theorem void1191_checked : Void1191.boundary.
Proof. exact Void1191.checked. Qed.

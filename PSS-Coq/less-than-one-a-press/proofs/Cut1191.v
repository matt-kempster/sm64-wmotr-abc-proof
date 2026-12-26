(** A diagonal bound on static floor queries past wall 1191. Unlike
    Void1191's rectangle, this lets one horizontal component retreat.
    X and Z in the floor result are the game's query coordinates after
    conversion to integers. The geometric bound also holds over reals. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats IEEE754_extra Integers.
From PSS.Proofs Require Import Mesh Source RailGate EarlyGround Brake868
  T11Ground Return1191.
Import PSSMesh.
Module Cut1191.
Module B := Brake868.
Module E := EarlyGround.

Local Open Scope Z_scope.
Definition diagonal p := B.px p - B.z p.
Definition tilted p := diagonal p - 6 * B.y p.

(** Either not a floor, at the death plane, entirely outside the cut,
    entirely high, or bounded by the slanted plane. The last test
    handles triangles crossing the cut that have lower vertices. *)
Definition separated t :=
  (B.y (normal t) <=? 0) || (B.high B.y t <=? -8191) ||
  (B.high diagonal t <=? 7950) || (-2195 <=? B.low B.y t) ||
  (B.high tilted t <=? 21120).
Definition scan d :=
  forallb (fun n =>
    match B.decode d (Z.of_nat n) with
    | Some t => separated t
    | None => false end) (seq 0 1126).
Lemma jp : scan E.jp = true. Proof. vm_compute. reflexivity. Qed.
Lemma us : scan E.us = true. Proof. vm_compute. reflexivity. Qed.
Lemma row d i t : scan d = true -> 0 <= i < 1126 ->
  B.decode d i = Some t -> separated t = true.
Proof.
  intros H A T. unfold scan in H. rewrite forallb_forall in H.
  specialize (H (Z.to_nat i) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id, T in H by lia. exact H.
Qed.

Local Open Scope R_scope.
Definition minimum d := forall i t x y z,
  (0 <= i < 1126)%Z -> B.decode d i = Some t ->
  (0 < B.y (normal t))%Z -> E.projected t x y z -> -8191 < y ->
  7951 <= x - z -> -2195 <= y.

Lemma diagonal_value t a b c :
  B.value diagonal t a b c = B.value B.px t a b c - B.value B.z t a b c.
Proof.
  destruct t as [[p q] r]. unfold B.value, E.mix, diagonal.
  rewrite !minus_IZR. ring.
Qed.
Lemma tilted_value t a b c :
  B.value tilted t a b c = B.value diagonal t a b c - 6 * B.value B.y t a b c.
Proof.
  destruct t as [[p q] r]. unfold B.value, E.mix, tilted.
  rewrite !minus_IZR, !mult_IZR. ring.
Qed.
Lemma minimum_ok d : scan d = true -> minimum d.
Proof.
  intros H i t x y z A T N (a&b&c&L&M&U&S&X&Y&Z0) D V.
  pose proof (row _ _ _ H A T) as F.
  change (B.value B.px t a b c = x) in X.
  change (B.value B.y t a b c = y) in Y.
  change (B.value B.z t a b c = z) in Z0.
  pose proof (B.linear_bounds B.y t _ _ _ L M U S) as Q. rewrite Y in Q.
  pose proof (B.linear_bounds diagonal t _ _ _ L M U S) as P.
  rewrite diagonal_value, X, Z0 in P.
  pose proof (B.linear_bounds tilted t _ _ _ L M U S) as K.
  rewrite tilted_value, diagonal_value, X, Z0, Y in K.
  unfold separated in F. rewrite !orb_true_iff, !Z.leb_le in F.
  destruct F as [[[[F|F]|F]|F]|F]; try lia; apply IZR_le in F; lra.
Qed.
Lemma jp_minimum : minimum E.jp. Proof. exact (minimum_ok _ jp). Qed.
Lemma us_minimum : minimum E.us. Proof. exact (minimum_ok _ us). Qed.

(** Reuse the actual JP and US floor tolerance expression. Assume at
    most one unit of downward error in the computed triangle height.
    The query Y is also the post-conversion value. *)
Local Transparent Float32.cmp Float32.compare.
Definition rejected d := forall i t x y z a h,
  (0 <= i < 1126)%Z -> B.decode d i = Some t ->
  (0 < B.y (normal t))%Z -> E.projected t x y z -> -8191 < y ->
  7951 <= x - z -> finite32 a -> finite32 h ->
  -8192 <= real32 a <= -2280 -> y - 1 <= real32 h <= 8192 ->
  Float32.cmp Clt
    (Float32.sub a (Float32.add h (Float32.neg (single_int 78))))
    (single_int 0) = true.
Lemma rejected_ok d : minimum d -> rejected d.
Proof.
  intros H i t x y z a h A T N P Y X Fa Fh Q R.
  pose proof (H _ _ _ _ _ A T N P Y X).
  destruct (exact_int 78 ltac:(lia)) as [K F].
  destruct (exact_int 0 ltac:(lia)) as [L G].
  pose proof (neg_value (single_int 78)) as J. rewrite K in J.
  destruct (T11Ground.plus13 _ _ Fh (neg_finite _ F) ltac:(lra)) as [U [_ B0]].
  destruct (Return1191.minus18 _ _ Fa U ltac:(lra)) as [V C].
  unfold Float32.cmp, Float32.compare. rewrite Bcompare_correct by assumption.
  rewrite Rcompare_Lt by (fold real32; lra). reflexivity.
Qed.

(** The coordinate conversion can spend one unit on each axis. *)
Definition integer_query := forall (x z : R) (ix iz : Z),
  7953 < x-z -> x-1 <= IZR ix -> IZR iz <= z+1 ->
  7951 <= IZR ix - IZR iz.
Lemma integer_query_ok : integer_query.
Proof. unfold integer_query. intros. lra. Qed.

Definition boundary :=
  minimum E.jp /\ minimum E.us /\ B.sources = true /\
  rejected E.jp /\ rejected E.us /\ integer_query.
Theorem checked : boundary.
Proof.
  exact (conj jp_minimum (conj us_minimum (conj (proj1 B.threshold_ok)
    (conj (rejected_ok _ jp_minimum) (conj (rejected_ok _ us_minimum)
      integer_query_ok))))).
Qed.
End Cut1191.
Theorem cut1191_checked : Cut1191.boundary.
Proof. exact Cut1191.checked. Qed.

(** Consequences for any steering within the indicated yaw budget. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed ChargeLimit
  T11Ground T11Facing T11Pair AirSteering Return1191 Flight1191 Void1191 Drop1191
  YawControl Yaw1201 Timing1015 InsideRail WallOrders YawDrop1191 Cut1191.
Import ListNotations YawDrop1191.
Module Turn1191.

Local Open Scope R_scope.
Definition retains v w :=
  finite32 w /\ ((0 < real32 v /\ 210 <= real32 w <= 500) \/
                  (real32 v < 0 /\ -500 <= real32 w <= -210)).
Lemma projected d h v r k a b w :
  table d = true -> inside h v -> YawControl.budget h r k -> (k<=6144)%Z ->
  A.lookup d r = Some (Init_float32 a, Init_float32 b) ->
  retains v w ->
  proj a b * real32 w < -52 /\
  ((k<=2560)%Z -> 49 < (real32 a - real32 b) * real32 w).
Proof.
  intros T I B L R [W S]. destruct (read _ _ _ _ T R) as [X [Z0 [K U]]].
  destruct (rounded _ _ X Z0) as [F0 P].
  destruct (F.unit _ X) as [C Q]. destruct (F.unit _ Z0) as [D0 M].
  destruct (Return1191.minus18 _ _ C D0 ltac:(lra)) as [A0 J].
  unfold test in K. rewrite !andb_true_iff in K. destruct K as [[[_ N] V] Y].
  unfold angular in U. apply andb_true_iff in U as [U U'].
  destruct I as [[I E]|[I E]].
  - destruct S as [[_ S]|[S _]]; [|lra].
    pose proof (enlarge _ _ _ 0 B L) as H. rewrite !base_index in H.
    destruct (H E) as [G0 G1]. rewrite G0 in V. cbn [negb orb] in V.
    apply (proj1 (lt_float _ (word 3196583936) F0 ltac:(vm_compute; reflexivity))) in V.
    assert (D1 : real32 (word 3196583936) = -8912896/33554432) by reflexivity.
    assert (proj a b < -31/125) by lra. split; [nra|].
    intro J0. rewrite (G1 J0) in U. cbn [negb orb] in U.
    apply (proj1 (lt_float (word 1048576000) _ ltac:(vm_compute; reflexivity) A0)) in U.
    assert (E1 : real32 (word 1048576000) = 8388608/33554432) by reflexivity.
    assert (15/64 < real32 a-real32 b) by lra. nra.
  - destruct S as [[S _]|[_ S]]; [lra|].
    destruct (enlarge _ _ _ 2048 B L E) as [G0 G1].
    rewrite G0 in Y. cbn [negb orb] in Y.
    apply (proj1 (lt_float (word 1049100288) _ ltac:(vm_compute; reflexivity) F0)) in Y.
    assert (D1 : real32 (word 1049100288) = 8912896/33554432) by reflexivity.
    assert (31/125 < proj a b) by lra. split; [nra|].
    intro J0. rewrite (G1 J0) in U'. cbn [negb orb] in U'.
    apply (proj1 (lt_float _ (word 3196059648) A0 ltac:(vm_compute; reflexivity))) in U'.
    assert (E1 : real32 (word 3196059648) = -8388608/33554432) by reflexivity.
    assert (real32 a-real32 b < -15/64) by lra. nra.
Qed.

Lemma lateral a c w s : F.bounded a = true -> F.bounded c = true ->
  finite32 w -> -500 <= real32 w <= 500 -> finite32 s -> -10 <= real32 s <= 10 ->
  speed (AirSteering.component a c w s) /\
  -1001/100 <= real32 (AirSteering.component a c w s) - real32 a * real32 w <= 1001/100.
Proof.
  intros X Y W R S M. destruct (F.unit _ X) as [P I]. destruct (F.unit _ Y) as [Q J].
  assert (B : -500 <= real32 w * real32 a <= 500) by nra.
  assert (C : -10 <= real32 s * real32 c <= 10) by nra.
  destruct (G.mul13 _ _ W P ltac:(lra)) as [K [_ H]].
  destruct (G.mul13 _ _ S Q ltac:(lra)) as [U [_ L]].
  destruct (G.plus13 _ _ K U ltac:(lra)) as [V [_ O]].
  unfold AirSteering.component,speed. rewrite (Rmult_comm (real32 a)).
  split; [split; [exact V|lra]|lra].
Qed.

(** A replacement action may even change the yaw after the exit.
    Use the total offset from the launch on each quarter, not the
    difference from the immediately preceding quarter. *)
Definition travel d h v k x z :=
  exists r a b c e w s, YawControl.budget h r k /\
    A.lookup d r = Some (Init_float32 a, Init_float32 b) /\
    A.lookup d (r+16384) = Some (Init_float32 c, Init_float32 e) /\
    retains v w /\ finite32 s /\ -10 <= real32 s <= 10 /\
    x = AirSteering.component a c w s /\ z = AirSteering.component b e w s.
Lemma moves d h v k x z :
  table d = true -> inside h v -> (k<=6144)%Z -> travel d h v k x z ->
  speed x /\ speed z /\ line x z < -1 /\
  ((k<=2560)%Z -> 28 < real32 x - real32 z).
Proof.
  intros T I L (r&a&b&c&e&w&s&B&R&D0&U&S&M&X&Z0). subst x z.
  destruct (projected _ _ _ _ _ _ _ _ T I B L R U) as [P Q].
  destruct (read _ _ _ _ T R) as [Fa [Fb _]].
  destruct (read _ _ _ _ T D0) as [Fc [Fe _]].
  destruct U as [W J]. assert (H : -500 <= real32 w <= 500) by lra.
  destruct (lateral _ _ _ _ Fa Fc W H S M) as [V O].
  destruct (lateral _ _ _ _ Fb Fe W H S M) as [V' O'].
  split; [exact V|]. split; [exact V'|]. split.
  - unfold proj in P. unfold line. nra.
  - intro N. specialize (Q N). nra.
Qed.

Definition map_coord p := finite32 p /\ -8192 <= real32 p <= 8192.
Definition gap p q := real32 p - real32 q.
Definition go d h v k p q P Q :=
  map_coord p /\ map_coord q /\
  exists x z, travel d h v k x z /\
    line P Q <= line (A.air p x) (A.air q z) /\
    gap (A.air p x) (A.air q z) <= gap P Q.
Lemma progress d h v k p q P Q :
  table d = true -> inside h v -> (k<=6144)%Z -> go d h v k p q P Q ->
  line P Q < line p q /\ ((k<=2560)%Z -> gap p q + 6 < gap P Q).
Proof.
  intros T I L ([U H]&[V J]&x&z&D0&E&K).
  destruct (moves _ _ _ _ _ _ T I L D0) as ([X B]&[Z0 C]&M&N).
  destruct (A.air_ok _ _ U H X B) as [_ O].
  destruct (A.air_ok _ _ V J Z0 C) as [_ O'].
  unfold line,gap in *. split; [lra|]. intro R. specialize (N R). lra.
Qed.

(** In this entire half-plane within the map, 903 is farther than 50
    on the wrong side, including the rounded binary32 plane query. *)
Lemma reject903 p q : map_coord p -> map_coord q ->
  line p q <= -22167 ->
  Float32.cmp Clt (G.distance p q) (single_int (-50)) = true.
Proof.
  intros [X H] [Z0 I] L. unfold line in L.
  assert (N : real32 G.nx = -15676908/33554432) by reflexivity.
  assert (P : real32 G.nz = 14833530/16777216) by reflexivity.
  assert (O : real32 G.origin = 10918045/2048) by reflexivity.
  destruct (G.mul13 G.nx p ltac:(vm_compute; reflexivity) X ltac:(rewrite N; lra)) as [A0 [_ U]].
  destruct (G.mul13 G.nz q ltac:(vm_compute; reflexivity) Z0 ltac:(rewrite P; lra)) as [C [_ M]].
  rewrite N in U. rewrite P in M. pose proof huge_size.
  destruct (add_small _ _ 1 A0 C ltac:(lia) ltac:(lra)) as [B [J _]].
  pose proof (ChargeLimit.r18 (real32 (Float32.mul G.nx p)+real32 (Float32.mul G.nz q)) ltac:(lra)).
  destruct (G.plus13 _ G.origin B ltac:(vm_compute; reflexivity) ltac:(lra)) as [D0 [_ Q]].
  destruct (exact_int (-50) ltac:(lia)) as [V F0].
  apply (proj2 (lt_float _ _ D0 F0)). rewrite V. lra.
Qed.

(** Each path counts completed quarters. Stopped quarters can be
    omitted, since they leave the position unchanged. *)
Inductive path d h v k : float32 -> float32 -> float32 -> float32 -> Prop :=
| one : forall p q r s, go d h v k p q r s -> path d h v k p q r s
| more : forall p q r s P Q, path d h v k p q r s -> go d h v k r s P Q ->
    path d h v k p q P Q.

Definition launch d h v p q :=
  finite32 v /\ -320 <= real32 v <= 320 /\
  exists a b x z,
    A.lookup d h = Some (Init_float32 a, Init_float32 b) /\
    exit1191 x z (Float32.mul a v) (Float32.mul b v) p q.
Lemma start d h v p q : table d = true -> launch d h v p q ->
  inside h v /\ line p q < -22167 /\ 7950 < gap p q.
Proof.
  intros T (V&R&a&b&x&z&H&E).
  destruct (separate _ _ _ _ _ _ E) as [L M].
  split; [exact (cone _ _ _ _ _ T H V R M)|].
  destruct E as (_&_&_&_&_&P&Q). split; [exact L|unfold gap; lra].
Qed.
Lemma stays d h v k p q P Q : table d = true -> inside h v -> (k<=6144)%Z ->
  path d h v k p q P Q -> line P Q < line p q /\
  ((k<=2560)%Z -> gap p q + 6 < gap P Q).
Proof.
  intros T I B H. induction H as [p q r s G0|p q r s P Q H [L M] J].
  - exact (progress _ _ _ _ _ _ _ _ T I B G0).
  - destruct (progress _ _ _ _ _ _ _ _ T I B J) as [X Y].
    split; [lra|]. intro K. specialize (M K). specialize (Y K). lra.
Qed.

Module C := Cut1191.
Definition no_floor mesh P Q := forall ix iz i t y a f,
  real32 P - 1 <= IZR ix -> IZR iz <= real32 Q + 1 ->
  (0 <= i < 1126)%Z -> C.B.decode mesh i = Some t ->
  (0 < C.B.y (PSSMesh.normal t))%Z -> C.E.projected t (IZR ix) y (IZR iz) ->
  -8191 < y -> finite32 a -> finite32 f ->
  -8192 <= real32 a <= -2280 -> y-1 <= real32 f <= 8192 ->
  Float32.cmp Clt
    (Float32.sub a (Float32.add f (Float32.neg (single_int 78))))
    (single_int 0) = true.

Definition blocked d mesh := forall h v k p q P Q,
  launch d h v p q -> (k<=6144)%Z -> path d h v k p q P Q ->
  (map_coord P -> map_coord Q ->
    Float32.cmp Clt (G.distance P Q) (single_int (-50)) = true) /\
  ((k<=2560)%Z -> no_floor mesh P Q).
Lemma blocked_ok d mesh : table d = true -> C.rejected mesh -> blocked d mesh.
Proof.
  intros T F0 h v k p q P Q H K J.
  destruct (start _ _ _ _ _ T H) as [I [L M]].
  destruct (stays _ _ _ _ _ _ _ _ T I K J) as [U V]. split.
  - intros X Z0. exact (reject903 _ _ X Z0 ltac:(lra)).
  - intros D0 ix iz i t y a f X Z0 N O Y P0 E.
    specialize (V D0). unfold gap in *.
    exact (F0 _ _ _ _ _ a f N O Y P0 E
      (C.integer_query_ok (real32 P) (real32 Q) ix iz ltac:(lra) X Z0)).
Qed.

(** Verify that the local branch predicates include both the
    just-sufficient drop and the actual replay speed at +19402. *)
Definition sample := word 1133516266.
Definition between a f b := finite32 f /\ IZR a <= real32 f <= IZR b.
Definition band a f b :=
  D.small f && negb (Float32.cmp Clt f (single_int a) ||
    Float32.cmp Clt (single_int b) f).
Lemma valid a f b : (-8192 <= a <= 8192)%Z -> (-8192 <= b <= 8192)%Z ->
  band a f b = true -> between a f b.
Proof.
  unfold band. rewrite andb_true_iff,negb_true_iff,orb_false_iff.
  intros A0 B [X [U V]]. destruct (D.small_ok _ X) as [Y _].
  destruct (exact_int a ltac:(lia)) as [P M].
  destruct (exact_int b ltac:(lia)) as [Q N].
  pose proof (F.no_lt _ _ Y M U). pose proof (F.no_lt _ _ N Y V).
  split; [exact Y|lra].
Qed.
Definition trace v := D.crosses v && D.small (D.qx v) && D.small (D.qz v) &&
  band (-320) v 320 && band 800 (D.lowerX v) 1900 && band (-7000) (D.lowerZ v) (-5900) &&
  band (-50) (D.dist (D.lowerX v) (D.lowerZ v)) 50 &&
  band (-512) (Float32.mul D.sine v) 512 && band (-512) (Float32.mul D.cosine v) 512.
Lemma sample_ok d v :
  A.lookup d 19402 = Some (Init_float32 D.sine, Init_float32 D.cosine) ->
  trace v = true -> launch d 19402 v (D.qx v) (D.qz v).
Proof.
  intros H. unfold trace. rewrite !andb_true_iff.
  intros [[[[[[[[U P] Q] B] X] Z0] R] L] M].
  apply valid in X,Z0,B,R,L,M; try lia.
  destruct (D.gate _ U (proj1 (D.small_ok _ P)) (proj1 (D.small_ok _ Q))) as [J K].
  split; [exact (proj1 B)|]. split; [exact (proj2 B)|].
  exists D.sine,D.cosine,(D.lowerX v),(D.lowerZ v). split; [exact H|].
  split; [exact (conj (proj1 X) (conj (proj1 Z0) (conj (proj2 X)
    (conj (proj2 Z0) R))))|].
  exact (conj L (conj M (conj eq_refl (conj eq_refl (conj J K))))).
Qed.
Definition witnesses d := launch d 19402 D.limit (D.qx D.limit) (D.qz D.limit) /\
                          launch d 19402 sample (D.qx sample) (D.qz sample).
Lemma witness_ok d :
  A.lookup d 19402 = Some (Init_float32 D.sine, Init_float32 D.cosine) -> witnesses d.
Proof. intro H. split; apply sample_ok; first [exact H|vm_compute; reflexivity]. Qed.

(** Row 1456. The model reconstructs the last upper push on quarter
    three from the preceding JP position. Only the suffix from that
    query and its agreement with both recorded horizontal words is
    certified here. The final fourth quarter uses floor 1502. *)
Definition fast := word 1133644474.
Definition fx := word 1154203255.
Definition fz := word 3317959723.
Definition fp := word 1154659465.
Definition fq := word 3317950917.
Definition fast_trace d := launch d 18918 fast fp fq.
Lemma fast_ok d :
  A.lookup d 18918 = Some (Init_float32 (word 1064862854),Init_float32 (word 3195388762)) ->
  fast_trace d.
Proof.
  intro L.
  pose proof (valid (-320) fast 320 ltac:(lia) ltac:(lia) ltac:(vm_compute; reflexivity)) as H.
  split; [exact (proj1 H)|]. split; [exact (proj2 H)|].
  exists (word 1064862854),(word 3195388762),fx,fz. split; [exact L|].
  pose proof (valid 800 fx 1900 ltac:(lia) ltac:(lia) ltac:(vm_compute; reflexivity)) as X.
  pose proof (valid (-7000) fz (-5900) ltac:(lia) ltac:(lia) ltac:(vm_compute; reflexivity)) as Z0.
  split.
  - exact (conj (proj1 X) (conj (proj1 Z0) (conj (proj2 X)
      (conj (proj2 Z0) (valid (-50) (D.dist fx fz) 50 ltac:(lia) ltac:(lia)
        ltac:(vm_compute; reflexivity)))))).
  - split; [apply (valid (-512) _ 512); first [lia|vm_compute; reflexivity]|].
    split; [apply (valid (-512) _ 512); first [lia|vm_compute; reflexivity]|].
    split; [apply ChargeLimit.bits_eq; vm_compute; reflexivity|].
    split; [apply ChargeLimit.bits_eq; vm_compute; reflexivity|].
    pose proof (proj2 (valid 1685 fp 1686 ltac:(lia) ltac:(lia) ltac:(vm_compute; reflexivity)))
      as P.
    pose proof (proj2 (valid (-6270) fq (-6269) ltac:(lia) ltac:(lia) ltac:(vm_compute; reflexivity)))
      as Q. lra.
Qed.

Definition boundary :=
  YawDrop1191.boundary /\ C.boundary /\
  (forall h r k, Yaw1201.edits h r k -> YawControl.budget h r k) /\
  fast_trace F.jp /\ fast_trace F.us /\
  witnesses F.jp /\ witnesses F.us /\ blocked F.jp C.E.jp /\ blocked F.us C.E.us.
Theorem checked : boundary.
Proof.
  split; [exact yaw_drop1191_checked|]. split; [exact cut1191_checked|].
  split; [exact Yaw1201.sum_edits|].
  split; [apply fast_ok; vm_compute; reflexivity|].
  split; [apply fast_ok; vm_compute; reflexivity|].
  split; [apply witness_ok; vm_compute; reflexivity|].
  split; [apply witness_ok; vm_compute; reflexivity|].
  destruct cut1191_checked as (_&_&_&J&U&_).
  exact (conj (blocked_ok _ _ YawDrop1191.jp J) (blocked_ok _ _ YawDrop1191.us U)).
Qed.
End Turn1191.
Theorem turn1191_checked : Turn1191.boundary.
Proof. exact Turn1191.checked. Qed.

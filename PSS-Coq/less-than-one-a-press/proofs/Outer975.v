(** The two outer faces selected by Last900.  A radius-50 push leaves
    every ordinary static floor's integer footprint.  Other contacts
    may occur at the same query, so keep their net displacement explicit. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate FloorWindow GroundSource
  FrontData T11Ground T11Pair T11Post T11Floor T11Facing InsideRail
  EarlyGround Brake868 EastTurn SecondTurn WallOrders Yaw1201 YawControl
  Return1509 Bidirectional Last900.
Import PSSMesh ListNotations.
Module Outer975.
Module B := Brake868.
Module G := T11Ground.
Module F := T11Floor.
Module W := WallOrders.
Module D := Bidirectional.
Module Y := Yaw1201.
Module P := PSSWindow.

Local Open Scope Z_scope.
Definition nx := word 1063010281.
Definition nz := word 3204611050.
Definition origin := word 3314823444.
Definition ix := word 3210507397.
Definition iz := word 1057104627.
Definition inner := word 1167120637.
Definition section := Return1509.axis 714 (-423).
Definition data d tab :=
  FrontData.coefficients d 975 nx nz origin = true /\
  FrontData.coefficients d 976 nx nz origin = true /\
  FrontData.coefficients d 1189 ix iz inner = true /\
  FrontData.coefficients d 1190 ix iz inner = true /\
  map (EastTurn.yaw d tab) [975;976] = [Some 21965;Some 21965].
Definition angles := forall h r, Y.signed_yaw h -> D.goal r ->
  W.sequence [21965] h r -> -7589 <= h <= -7574.
Lemma angles_ok : angles.
Proof.
  intros h r H R T. destruct (Last900.exact_budget _ _ _ T) as [i I].
  unfold D.goal in R. unfold Y.signed_yaw in H. cbn [Y.unwind] in I. lia.
Qed.

(** Check all 1126 static collision triangles.  The death plane and
    far higher surfaces are distinguished, never counted as road. *)
Definition separated t :=
  (B.y (normal t) <=? 0) || (B.high B.y t <=? -8191) ||
  (4608 <=? B.low B.y t) || (B.high section t <=? 3935472).
Definition scan d :=
  forallb (fun n => match B.decode d (Z.of_nat n) with
    | Some t => separated t | None => false end) (seq 0 1126).
Lemma jp : scan EarlyGround.jp = true. Proof. vm_compute. reflexivity. Qed.
Lemma us : scan EarlyGround.us = true. Proof. vm_compute. reflexivity. Qed.

(** Weight each vertex by the opposite edge determinant.  This works
    directly with the three non-strict floor comparisons, including
    queries on an edge or a vertex. *)
Lemma cut x z t : 0 < B.y (normal t) -> B.high section t <= 3935472 ->
  P.passes x z t -> 714*x-423*z <= 3935472.
Proof.
  destruct t as [[a b] c]. cbn [B.high P.passes].
  intros N U [A [B0 C]]. rewrite !Z.max_lub_iff in U.
  assert (I : B.y (normal (a,b,c)) * (714*x-423*z-3935472) =
    P.det x z a b * (section c-3935472) +
    P.det x z b c * (section a-3935472) +
    P.det x z c a * (section b-3935472)).
  { destruct a as [[u v] w], b as [[p q] r], c as [[e f] g].
    cbv beta iota zeta delta [normal B.y EarlyGround.py P.det section
      Return1509.axis B.px B.z EarlyGround.pz fst snd]. ring. }
  nia.
Qed.
Definition lattice d := forall i t x z,
  0 <= i < 1126 -> B.decode d i = Some t ->
  0 < B.y (normal t) -> P.passes x z t ->
  B.high B.y t <= -8191 \/ 4608 <= B.low B.y t \/ 714*x-423*z <= 3935472.
Lemma lattice_ok d : scan d = true -> lattice d.
Proof.
  intros H i t x z A T N M. unfold scan in H. rewrite forallb_forall in H.
  specialize (H (Z.to_nat i) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id, T in H by lia.
  unfold separated in H. rewrite !orb_true_iff,!Z.leb_le in H.
  pose proof (cut x z t N). intuition lia.
Qed.

Local Open Scope R_scope.
Definition plane a b c x z := Float32.add
  (Float32.add (Float32.mul a x) (Float32.mul b z)) c.
Definition dot := plane nx nz origin.
Definition other := plane ix iz inner.

Lemma radius_band a b c x z :
  finite32 a -> finite32 b -> finite32 c -> finite32 x -> finite32 z ->
  -2600 <= real32 a*real32 x <= 2600 ->
  -3700 <= real32 b*real32 z <= 3700 ->
  -8190 <= real32 a*real32 x+real32 b*real32 z+real32 c <= 8190 ->
  F.in_radius (plane a b c x z) = true ->
  -50 - /512 <= real32 a*real32 x+real32 b*real32 z+real32 c <= 50 + /512.
Proof.
  intros Fa Fb Fc Fx Fz U V W0 H.
  destruct (G.mul13 a x Fa Fx ltac:(lra)) as [Fu [_ A]].
  destruct (G.mul13 b z Fb Fz ltac:(lra)) as [Fv [_ B0]].
  destruct (G.plus13 _ _ Fu Fv ltac:(lra)) as [Fw [_ C]].
  destruct (G.plus13 _ _ Fw Fc ltac:(lra)) as [Fd [_ J]].
  unfold F.in_radius in H. rewrite negb_true_iff,orb_false_iff in H.
  destruct (exact_int (-50) ltac:(lia)) as [L Fl].
  destruct (exact_int 50 ltac:(lia)) as [R0 Fr].
  pose proof (T11Facing.no_lt _ _ Fd Fl (proj1 H)) as Lo. rewrite L in Lo.
  pose proof (T11Facing.no_lt _ _ Fr Fd (proj2 H)) as Hi. rewrite R0 in Hi. lra.
Qed.
Definition push p n d := Float32.add p (Float32.mul n (Float32.sub (single_int 50) d)).
Definition entry x z := finite32 x /\ finite32 z /\ 500 <= real32 x <= 3000 /\
  -7200 <= real32 z <= -4200 /\ F.in_radius (dot x z) = true.
Definition side x z := 714*real32 x-423*real32 z.
Definition outward := forall x z, entry x z ->
  3976900 <= side (push x nx (dot x z)) (push z nz (dot x z)) /\
  real32 (push x nx (dot x z)) + 3*real32 (push z nz (dot x z)) <=
    real32 x + 3*real32 z + 1.
Lemma outward_ok : outward.
Proof.
  intros x z (Fx&Fz&X&Z0&H).
  assert (N : real32 nx = 14434281/16777216) by reflexivity.
  assert (M : real32 nz = -8551402/16777216) by reflexivity.
  assert (O : real32 origin = -9711892/2048) by reflexivity.
  assert (Fn : finite32 nx) by (vm_compute; reflexivity).
  assert (Fm : finite32 nz) by (vm_compute; reflexivity).
  destruct (G.mul13 nx x Fn Fx ltac:(rewrite N; lra)) as [Fa [_ A]].
  destruct (G.mul13 nz z Fm Fz ltac:(rewrite M; lra)) as [Fb [_ B0]].
  rewrite N in A. rewrite M in B0.
  destruct (G.plus13 _ _ Fa Fb ltac:(lra)) as [Fc [_ C]].
  destruct (G.plus13 _ origin Fc ltac:(vm_compute; reflexivity)
    ltac:(rewrite O; lra)) as [Fd [_ J]]. rewrite O in J.
  fold (plane nx nz origin x z) in Fd,J. fold (dot x z) in Fd,J.
  unfold F.in_radius in H. rewrite negb_true_iff,orb_false_iff in H.
  destruct H as [Lo Hi].
  destruct (exact_int (-50) ltac:(lia)) as [L Fl].
  destruct (exact_int 50 ltac:(lia)) as [U Fu].
  apply (T11Facing.no_lt _ _ Fd Fl) in Lo. apply (T11Facing.no_lt _ _ Fu Fd) in Hi.
  rewrite L in Lo. rewrite U in Hi.
  destruct (T11Post.radius13 _ Fd ltac:(lra)) as [Fr R].
  destruct (G.mul13 _ _ Fn Fr ltac:(rewrite N; lra)) as [Fv [_ V]].
  destruct (G.mul13 _ _ Fm Fr ltac:(rewrite M; lra)) as [Fw [_ W0]].
  rewrite N in V. rewrite M in W0.
  destruct (G.plus13 _ _ Fx Fv ltac:(lra)) as [_ [_ E]].
  destruct (G.plus13 _ _ Fz Fw ltac:(lra)) as [_ [_ K]].
  unfold side,push. split; lra.
Qed.

Lemma trunc p : real32 p - 1 <= IZR (F.index p) <= real32 p + 1.
Proof.
  unfold F.index. destruct (Rle_dec 0 (real32 p)).
  - rewrite Ztrunc_floor by assumption. pose proof (Zfloor_ub (real32 p)).
    pose proof (Zfloor_lb (real32 p)). lra.
  - rewrite Ztrunc_ceil by lra. pose proof (Zceil_lb (real32 p)).
    pose proof (Zceil_ub (real32 p)). lra.
Qed.
Definition supported d p q := exists i t,
  (0 <= i < 1126)%Z /\ B.decode d i = Some t /\
  (0 < B.y (normal t))%Z /\ P.passes (F.index p) (F.index q) t /\
  (-8191 < B.high B.y t)%Z /\ (B.low B.y t < 4608)%Z.
Definition needs d := forall x z p q,
  entry x z -> supported d p q ->
  side p q + 40291 <= side (push x nx (dot x z)) (push z nz (dot x z)) /\
  ~ B.length_at_most (real32 p-real32 (push x nx (dot x z)))
                    (real32 q-real32 (push z nz (dot x z))) 48.
Lemma needs_ok d : lattice d -> needs d.
Proof.
  intros H x z p q A (i&t&I&T&N&M&L&U).
  destruct (H i t _ _ I T N M) as [D0|[D0|D0]]; try lia.
  apply IZR_le in D0. rewrite minus_IZR,!mult_IZR in D0.
  pose proof (trunc p). pose proof (trunc q).
  pose proof (proj1 (outward_ok _ _ A)).
  unfold side in *. split; [lra|]. intro B0.
  pose proof (B.axis (-714) 423 830 _ _ _ ltac:(lra) ltac:(lra) B0). lra.
Qed.

(** The engine tests both walls against the same original query point.
    At that point the two radius constraints nearly contradict each other.
    Whatever walls win, this overlap is too far from the requested coast
    unless the collision update alone displaces Mario by over 297. *)
Definition overlap := forall x z, entry x z -> F.in_radius (other x z) = true ->
  real32 x+3*real32 z < -16859.
Lemma outer_band x z : entry x z ->
  -50 - /512 <= 14434281/16777216*real32 x - 8551402/16777216*real32 z - 9711892/2048 <= 50 + /512.
Proof.
  intros (Fx&Fz&X&Z0&H).
  assert (N : real32 nx = 14434281/16777216) by reflexivity.
  assert (M : real32 nz = -8551402/16777216) by reflexivity.
  assert (O : real32 origin = -9711892/2048) by reflexivity.
  pose proof (radius_band nx nz origin x z ltac:(vm_compute; reflexivity)
    ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Fx Fz
    ltac:(rewrite N; lra) ltac:(rewrite M; lra) ltac:(rewrite N,M,O; lra) H) as U.
  rewrite N,M,O in U. lra.
Qed.
Lemma overlap_ok : overlap.
Proof.
  intros x z E I. pose proof (outer_band x z E) as U. destruct E as (Fx&Fz&X&Z0&H).
  assert (A : real32 ix = -14447749/16777216) by reflexivity.
  assert (C : real32 iz = 8528627/16777216) by reflexivity.
  assert (D0 : real32 inner = 9492733/2048) by reflexivity.
  pose proof (radius_band ix iz inner x z ltac:(vm_compute; reflexivity)
    ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Fx Fz
    ltac:(rewrite A; lra) ltac:(rewrite C; lra) ltac:(rewrite A,C,D0; lra) I) as V.
  rewrite A,C,D0 in V. lra.
Qed.
Definition dual := forall x z p q X Z0, entry x z -> F.in_radius (other x z) = true ->
  Return1509.window X Z0 -> Last900.limits (X-p) (Z0-q) ->
  ~B.length_at_most (p-real32 x) (q-real32 z) 297.
Lemma dual_ok : dual.
Proof.
  intros x z p q X Z0 A I [U V] [_ [J _]] L.
  pose proof (overlap_ok x z A I).
  pose proof (B.axis 1 3 (940/297) _ _ _ ltac:(lra) ltac:(lra) L). lra.
Qed.
Definition example :=
  entry (single_int 1741) (single_int (-6267)) /\
  F.in_radius (other (single_int 1741) (single_int (-6267))) = true.
Lemma example_ok : example.
Proof.
  destruct (exact_int 1741 ltac:(lia)) as [U A].
  destruct (exact_int (-6267) ltac:(lia)) as [V C].
  unfold example, entry. repeat split; try assumption;
    try (rewrite U; lra); try (rewrite V; lra); vm_compute; reflexivity.
Qed.

Local Open Scope Z_scope.
(** Conservative projection boxes. Keep 128 on an unprojected axis
    and 1 on a projected one. Only narrow a box when |normal.x| is
    well clear of the engine's 0.707 threshold (0.625 and 0.75). *)
Definition xnormal t := FrontData.mul_i (FrontData.fac t) (B.px (normal t)).
Definition padx t :=
  let a := xnormal t in
  if Float32.cmp Clt a (word 1059061760) && Float32.cmp Clt (Float32.neg a) (word 1059061760)
  then 1 else 128.
Definition padz t :=
  let a := xnormal t in
  if Float32.cmp Clt (word 1061158912) a || Float32.cmp Clt (word 1061158912) (Float32.neg a)
  then 1 else 128.
Definition local_box t sx sz :=
  1695-sx <= B.high B.px t /\ B.low B.px t <= 2241+sx /\
  -6339-sz <= B.high B.z t /\ B.low B.z t <= -5623+sz /\
  -3204 <= B.high B.y t /\ B.low B.y t <= -2119.
Definition band t sx sz :=
  (1695-sx <=? B.high B.px t) && (B.low B.px t <=? 2241+sx) &&
  (-6339-sz <=? B.high B.z t) && (B.low B.z t <=? -5623+sz) &&
  (-3204 <=? B.high B.y t) && (B.low B.y t <=? -2119).
Definition screen (p : Z*triangle) :=
  let '(i,t) := p in
  if band t 128 128 then
    if band t (padx t) (padz t) then
      (i =? 1189) || (i =? 1190) ||
      (existsb (Z.eqb i) [966;973;974;975;976;978] &&
       (0 <? B.px (normal t)) && (B.z (normal t) <? 0) && (B.y (normal t) =? 0))
    else true
  else true.
Definition survey d := forallb screen (W.walls d) = true.
Lemma JPwalls : survey EarlyGround.jp. Proof. vm_compute. reflexivity. Qed.
Lemma USwalls : survey EarlyGround.us.
Proof.
  destruct W.both_checked as [_ [_ [H _]]].
  change (survey InsideRail.us). unfold survey. rewrite <- H. exact JPwalls.
Qed.
Lemma band_ok t sx sz : local_box t sx sz -> band t sx sz = true.
Proof. unfold local_box,band. rewrite !andb_true_iff,!Z.leb_le. tauto. Qed.

Local Open Scope R_scope.
Definition companion x y z t :=
  IZR (B.low B.px t) - IZR (padx t) <= real32 x <= IZR (B.high B.px t) + IZR (padx t) /\
  IZR (B.low B.z t) - IZR (padz t) <= real32 z <= IZR (B.high B.z t) + IZR (padz t) /\
  IZR (B.low B.y t) - 5 <= y <= IZR (B.high B.y t) + 5.
Definition nearby d := forall x y z i t, entry x z ->
  -6339 <= real32 z <= -5623 -> -3199 <= y <= -2124 ->
  In (i,t) (W.walls d) -> companion x y z t ->
  (i = 1189 \/ i = 1190 \/
  (In i [966;973;974;975;976;978] /\ 0 < B.px (normal t) /\
   B.z (normal t) < 0 /\ B.y (normal t) = 0))%Z.
Lemma nearby_ok d : survey d -> nearby d.
Proof.
  unfold survey. intros H x y z i t E Z0 Y0 I [A [C J]].
  pose proof (outer_band x z E).
  assert (T : local_box t (padx t) (padz t)).
  { unfold local_box. repeat split; apply le_IZR;
      repeat (rewrite minus_IZR || rewrite plus_IZR); lra. }
  assert (S : local_box t 128 128).
  { assert ((padx t <= 128)%Z) by (unfold padx; destruct (_ && _); lia).
    assert ((padz t <= 128)%Z) by (unfold padz; destruct (_ || _); lia).
    unfold local_box in *. lia. }
  apply (proj1 (forallb_forall _ _) H) in I. unfold screen in I.
  rewrite (band_ok _ _ _ S), (band_ok _ _ _ T) in I.
  rewrite !orb_true_iff,!andb_true_iff,!Z.eqb_eq,!Z.ltb_lt,existsb_exists in I.
  destruct I as [[R|R]|[[[[j [K L]] M] N] O]]; try tauto.
  apply Z.eqb_eq in L. subst j. tauto.
Qed.
(** A bounded multiple-contact model. Sum ideal additional pushes in any
    order. Use the exact outer push once. Outer companions use the raw
    mesh normal with nonnegative scale and at most 101 units of X shift.
    Inner companions use their normalized direction and a scale at most
    101. The final 40-unit residual covers all other effects together,
    including numerical errors. No assumption about a retained pointer. *)
Definition inner_id i := (i = 1189 \/ i = 1190)%Z.
Definition extra d x y z i dx dz :=
  exists t k, In (i,t) (W.walls d) /\ companion x y z t /\ 0 <= k /\
    ((inner_id i /\ F.in_radius (other x z) = true /\ k <= 101 /\
      dx = k*real32 ix /\ dz = k*real32 iz) \/
     (~inner_id i /\ dx <= 101 /\
      dx = k*IZR (B.px (normal t)) /\ dz = k*IZR (B.z (normal t)))).
Inductive stack d x y z : list Z -> R -> R -> Prop :=
  | start : stack d x y z [] 0 0
  | more i is dx dz u v :
      extra d x y z i dx dz -> stack d x y z is u v ->
      stack d x y z (i::is) (dx+u) (dz+v).
Definition labels := [966;973;974;975;976;978;1189;1190]%Z.
Lemma effects d x y z is u v : nearby d -> entry x z ->
  -6339 <= real32 z <= -5623 -> -3199 <= y <= -2124 ->
  stack d x y z is u v ->
  incl is labels /\ u+3*v <= 101*IZR (Z.of_nat (length is)) /\
  (F.in_radius (other x z) = false -> 0 <= u /\ v <= 0).
Proof.
  intros N E Z0 Y0 S.
  induction S as [|i is dx dz u v [t [k [I [C [K A]]]]] S [J [L M]]].
  - split; [intros j I; inversion I|]. simpl. split; [lra|intros; split; lra].
  - pose proof (N x y z i t E Z0 Y0 I C) as R.
    split.
    + intros j [Hj|Hj]; [subst j|exact (J j Hj)].
      destruct R as [R|[R|[R _]]]; try subst i; unfold labels; try (simpl in R); simpl; tauto.
    + simpl length. rewrite Nat2Z.inj_succ, succ_IZR.
      destruct A as [[_ [F0 [B0 [U V]]]]|[P [B0 [U V]]]].
      * change (dx = k*(-14447749/16777216)) in U.
        change (dz = k*(8528627/16777216)) in V.
        split; [lra|congruence].
      * unfold inner_id in P. destruct R as [R|[R|[_ [R [T _]]]]]; try tauto.
        apply IZR_lt in R. apply IZR_lt in T.
        assert (0 <= dx /\ dz <= 0) by (split; nra).
        split; [lra|]. intro NoInner. specialize (M NoInner). split; lra.
Qed.
Definition blocked d := forall x y z p q X Z0 is u v,
  entry x z -> -6339 <= real32 z <= -5623 -> -3199 <= y <= -2124 ->
  stack d x y z is u v -> NoDup is ->
  B.length_at_most (real32 p-real32 (push x nx (dot x z))-u)
                   (real32 q-real32 (push z nz (dot x z))-v) 40 ->
  supported d p q -> Return1509.window X Z0 ->
  ~Last900.limits (X-real32 p) (Z0-real32 q).
Lemma blocked_ok d : nearby d -> needs d -> blocked d.
Proof.
  intros N P x y z p q X Z0 is u v E A B0 S D0 L F0 [U V] [_ [J _]].
  destruct (effects _ _ _ _ _ _ _ N E A B0 S) as [I [K M]].
  destruct (F.in_radius (other x z)) eqn:H.
  - pose proof (NoDup_incl_length D0 I) as T.
    change (length is <= 8)%nat in T.
    assert (T0 : IZR (Z.of_nat (length is)) <= 8) by (apply IZR_le; lia).
    pose proof (overlap_ok x z E H). pose proof (proj2 (outward_ok x z E)).
    pose proof (B.axis 1 3 (16/5) _ _ _ ltac:(lra) ltac:(lra) L). lra.
  - specialize (M eq_refl). pose proof (proj1 (P x z p q E F0)) as T.
    pose proof (B.axis (-714) 423 830 _ _ _ ltac:(lra) ltac:(lra) L).
    unfold side in T. lra.
Qed.
Local Open Scope Z_scope.
Definition boundary :=
  G.source = true /\ T11Pair.inputs = true /\ F.US.code = true /\ F.JP.code = true /\
  P.US.ok = true /\ P.JP.ok = true /\
  data EarlyGround.jp W.jp_atan /\ data EarlyGround.us W.us_atan /\ angles /\
  W.forward [21965] (-7589) = Some (-14017)%Z /\
  lattice EarlyGround.jp /\ lattice EarlyGround.us /\ outward /\
  needs EarlyGround.jp /\ needs EarlyGround.us /\ example /\ overlap /\ dual /\
  nearby EarlyGround.jp /\ nearby EarlyGround.us /\
  blocked EarlyGround.jp /\ blocked EarlyGround.us.
Theorem checked : boundary.
Proof.
  destruct F.corners as [U [J _]].
  split; [exact G.source_checked|]. split; [exact T11Pair.inputs_checked|].
  split; [exact U|]. split; [exact J|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; repeat split; reflexivity|].
  split; [vm_compute; repeat split; reflexivity|].
  split; [exact angles_ok|]. split; [vm_compute; reflexivity|].
  split; [exact (lattice_ok _ jp)|]. split; [exact (lattice_ok _ us)|].
  split; [exact outward_ok|]. split; [exact (needs_ok _ (lattice_ok _ jp))|].
  split; [exact (needs_ok _ (lattice_ok _ us))|].
  split; [exact example_ok|]. split; [exact overlap_ok|]. split; [exact dual_ok|].
  split; [exact (nearby_ok _ JPwalls)|]. split; [exact (nearby_ok _ USwalls)|].
  split; apply blocked_ok; [exact (nearby_ok _ JPwalls)|exact (needs_ok _ (lattice_ok _ jp))
                          |exact (nearby_ok _ USwalls)|exact (needs_ok _ (lattice_ok _ us))].
Qed.
End Outer975.
Theorem outer975_checked : Outer975.boundary.
Proof. exact Outer975.checked. Qed.

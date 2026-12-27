(** The turn *before* the exact assisted departure from 1189. Separate
    a possibly large correction along the final rail from other pushes.
    These are sufficient tests to reject an order, not a claim about
    which turns or scales a controller can realize. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate FloorWindow GroundSource
  FrontData T11Ground T11Pair T11Post T11Floor T11Facing InsideRail
  EarlyGround Brake868 EastTurn SecondTurn WallOrders Yaw1201 YawControl
  Return1509 Bidirectional Last900 Outer975.
Import PSSMesh ListNotations.
Module Exit1507.
Module B := Brake868.
Module G := T11Ground.
Module S := T11Floor.
Module W := WallOrders.
Module Y := Yaw1201.
Module P := PSSWindow.
Module F := Return1509.
Module O := Outer975.

Local Open Scope Z_scope.
Definition up := word 3206900683.
Definition fore := word 1061380177.
Definition nx := word 3212400011.
Definition nz := word 1047013274.
Definition orig := word 1158824002.
Definition data d atan tab :=
  map (EastTurn.yaw d atan) [898;899;1041;1045;1189;1190] =
    map (@Some Z) [-14002;-14002;18756;18756;-10825;-10825] /\
  FrontData.coefficients d 898 nx nz orig = true /\
  FrontData.coefficients d 899 nx nz orig = true /\
  O.data d atan /\
  F.at_slot tab (F.slot (-7328)) = Some (Init_float32 up,Init_float32 fore).
Lemma jp_data : data EarlyGround.jp W.jp_atan T11Facing.jp.
Proof. vm_compute; repeat split; reflexivity. Qed.
Lemma us_data : data EarlyGround.us W.us_atan T11Facing.us.
Proof. vm_compute; repeat split; reflexivity. Qed.

Definition headings :=
  W.forward [18756;-10825] (-20696) = Some (-14322) /\
  W.forward [-14002;-10825] (-20676) = Some (-14322) /\
  forall h, Y.signed_yaw h ->
  (W.sequence [-10825] h (-14322) -> h = -7328) /\
  (W.sequence [18756;-10825] h (-14322) -> h = -20696) /\
  (W.sequence [-14002;-10825] h (-14322) -> h = -20676).
Lemma angles : headings.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  intros h H. repeat split; intro M;
    match goal with M0 : W.sequence ?ns _ ?r |- _ =>
      apply (Y.unique ns h r); [exact H | unfold Y.signed_yaw; lia | vm_compute; reflexivity | exact M0]
    end.
Qed.

Definition left i := i=898 \/ i=899.
Definition right i := i=1041 \/ i=1045.
Definition short i := i=975 \/ i=976 \/ i=1189 \/ i=1190.
Definition pitch := F.axis 13 11.
Definition chord := F.axis 9 (-6).
Definition line := F.axis 562 (-130).
Definition check (p : Z*triangle) :=
  let '(i,t) := p in
  (0 <? B.low B.y t) ||
  (B.high pitch t <? -41120) || (-34680 <? B.low pitch t) ||
  (B.high chord t <? -17000) || (57550 <? B.low chord t) ||
  (i =? 898) || (i =? 899) ||
  (((i =? 1041) || (i =? 1045)) &&
    (B.low line t =? 1404720) && (B.high line t =? 1404720)) ||
  (((i =? 975) || (i =? 976) || (i =? 1189) || (i =? 1190)) &&
    (52280 <? B.low chord t)).
Definition scan d := forallb check (W.walls d) = true.
Lemma jp : scan EarlyGround.jp. Proof. vm_compute; reflexivity. Qed.
Lemma us : scan InsideRail.us.
Proof.
  destruct W.both_checked as [_ [_ [H _]]].
  unfold scan. rewrite <- H. exact jp.
Qed.

Local Open Scope R_scope.
Definition target X Z0 := 1902 <= X <= 1904 /\ -5796 <= Z0 <= -5794.
(** Scalar q is the total distance along the negative facing before
    pushes and small rounding corrections. k counts displacement along
    the final inward normal, summed over all its contacts. *)
Definition leg x z X Z0 q k :=
  target X Z0 /\ 0 <= q <= 6500 /\ 0 <= k <= 400 /\
  B.length_at_most (x-X-q*real32 up+k*real32 O.ix)
                   (z-Z0-q*real32 fore+k*real32 O.iz) 40.
Definition contact t x z := exists a y b,
  EarlyGround.projected t a y b /\ y <= 0 /\ B.length_at_most (a-x) (b-z) 80.
Definition reach a b X Z0 q k :=
  target X Z0 /\ 0 <= q <= 6500 /\ 0 <= k <= 400 /\
  B.length_at_most (a-X-q*real32 up+k*real32 O.ix)
                   (b-Z0-q*real32 fore+k*real32 O.iz) 120.
Lemma combine a b x z X Z0 q k :
  B.length_at_most (a-x) (b-z) 80 -> leg x z X Z0 q k -> reach a b X Z0 q k.
Proof.
  intros L (T&Q&K&M). unfold reach. split; [exact T|].
  split; [exact Q|]. split; [exact K|].
  pose proof (B.add_bounds _ _ _ _ _ _ L M) as N.
  replace (a-X-q*real32 up+k*real32 O.ix) with
    (a-x+(x-X-q*real32 up+k*real32 O.ix)) by ring.
  replace (b-Z0-q*real32 fore+k*real32 O.iz) with
    (b-z+(z-Z0-q*real32 fore+k*real32 O.iz)) by ring.
  replace 120 with (80+40) by lra. exact N.
Qed.
Lemma components a b X Z0 q k : reach a b X Z0 q k ->
  -41120 <= 13*a+11*b <= -34680 /\
  -17000 <= 9*a-6*b <= 57550 /\
  (510 <= q -> 9*a-6*b <= 52280) /\
  (562*a-130*b=1404720 -> k<=120 -> 660 < q < 1200).
Proof.
  intros [[U V] [Q [K M]]].
  assert (I : real32 up = -10841035/16777216) by reflexivity.
  assert (J : real32 fore = 12804177/16777216) by reflexivity.
  assert (L : real32 O.ix = -14447749/16777216) by reflexivity.
  assert (N : real32 O.iz = 8528627/16777216) by reflexivity.
  rewrite I,J,L,N in M. clear I J L N.
  split.
  - pose proof (B.axis 13 11 (2044/120) _ _ _ ltac:(lra) ltac:(lra) M).
    pose proof (B.axis (-13) (-11) (2044/120) _ _ _ ltac:(lra) ltac:(lra) M). lra.
  - pose proof (B.axis 9 (-6) (1298/120) _ _ _ ltac:(lra) ltac:(lra) M).
    pose proof (B.axis (-9) 6 (1298/120) _ _ _ ltac:(lra) ltac:(lra) M).
    split; [lra|]. split; [intros; lra|].
    pose proof (B.axis 562 (-130) 577 _ _ _ ltac:(lra) ltac:(lra) M).
    pose proof (B.axis (-562) 130 577 _ _ _ ltac:(lra) ltac:(lra) M).
    intros; lra.
Qed.

Definition previous d := forall i t x z X Z0 q k,
  In (i,t) (W.walls d) -> contact t x z -> leg x z X Z0 q k ->
  (left i \/ right i \/ (short i /\ q < 510)) /\
  (right i -> k <= 120 -> 660 < q < 1200).
Lemma previous_ok d : scan d -> previous d.
Proof.
  intros H i t x z X Z0 q k A (a&y&b&P0&Y0&M) L.
  destruct (components _ _ _ _ _ _ (combine _ _ _ _ _ _ _ _ M L)) as [R [C [I U]]].
  destruct (F.extent _ _ _ _ P0) as [Y1 G0].
  pose proof (G0 13%Z 11%Z) as D. pose proof (G0 9%Z (-6)%Z) as E.
  pose proof (G0 562%Z (-130)%Z) as F0.
  fold pitch in D. fold chord in E. fold line in F0.
  unfold scan in H. apply (proj1 (forallb_forall _ _) H) in A.
  unfold check in A. rewrite !orb_true_iff,!Z.ltb_lt,!Z.eqb_eq in A.
  destruct A as [[[[[[[[A|A]|A]|A]|A]|A]|A]|A]|A].
  - apply IZR_lt in A. lra.
  - apply IZR_lt in A. lra.
  - apply IZR_lt in A. lra.
  - apply IZR_lt in A. lra.
  - apply IZR_lt in A. lra.
  - unfold left,right. split; [tauto|]. intros; exfalso; lia.
  - unfold left,right. split; [tauto|]. intros; exfalso; lia.
  - rewrite !andb_true_iff,orb_true_iff,!Z.eqb_eq in A.
    destruct A as [[A B1] B2]. rewrite B1,B2 in F0.
    split; [right; left; exact A|]. intro. apply U. lra.
  - rewrite andb_true_iff,!orb_true_iff,!Z.eqb_eq,Z.ltb_lt in A.
    destruct A as [A B1]. apply IZR_lt in B1. split.
    + right; right. split; [unfold short; tauto|]. apply Rnot_le_lt. intro. specialize (I H0). lra.
    + unfold right. intros; exfalso; lia.
Qed.
(** With no extra action, a leg of three updates accounts for exactly
    three units of speed decay. The distance bounds concern the scaled
    component before wall pushes, not the horizontal chord. *)
Definition timing d := forall i t x z X Z0 q k n,
  In (i,t) (W.walls d) -> contact t x z -> leg x z X Z0 q k ->
  right i -> k <= 120 -> 300*IZR n <= q <= 330*IZR n -> n = 3%Z.
Lemma timing_ok d : previous d -> timing d.
Proof.
  intros H i t x z X Z0 q k n T C L I K V.
  pose proof (proj2 (H _ _ _ _ _ _ _ _ T C L) I K) as M.
  assert (2 < IZR n < 4) as [A D] by lra.
  apply lt_IZR in A,D. lia.
Qed.

(** The exterior 898/899 pair. Certify a piecewise lower bound on X
    at integer floor probes near the far side of the road. *)
Local Open Scope Z_scope.
Definition separated t :=
  (B.y (normal t) <=? 0) || (B.high B.y t <=? -8191) ||
  (4608 <=? B.low B.y t) ||
  (B.low (F.axis (-1) 0) t >? -800) ||
  (B.low (F.axis 0 (-1)) t >? 5262) ||
  (B.low (F.axis 0 1) t >? -4646) ||
  (B.low (F.axis 537 (-125)) t >=? 1290183) ||
  (B.low (F.axis 309 (-265)) t >=? 1753131) ||
  (B.low (F.axis 670 (-38)) t >=? 1055554).
Definition all_floors d :=
  forallb (fun n => match B.decode d (Z.of_nat n) with
    | Some t => separated t | None => false end) (seq 0 1126) = true.
Lemma jp_ok : all_floors EarlyGround.jp. Proof. vm_compute; reflexivity. Qed.
Lemma us_ok : all_floors EarlyGround.us. Proof. vm_compute; reflexivity. Qed.
Lemma half t x z u v : 0 < B.y (normal t) -> P.passes x z t ->
  B.low (F.axis u v) t <= u*x+v*z.
Proof.
  destruct t as [[a b] c]. intros N [A [B0 C]].
  set (m:=B.low (F.axis u v) (a,b,c)).
  assert (L : m <= F.axis u v a /\ m <= F.axis u v b /\ m <= F.axis u v c).
  { unfold m,B.low. lia. }
  assert (I : B.y (normal (a,b,c)) * (u*x+v*z-m) =
    P.det x z a b * (F.axis u v c-m) +
    P.det x z b c * (F.axis u v a-m) +
    P.det x z c a * (F.axis u v b-m)).
  { clear L. clearbody m. destruct a as [[a b0] w], b as [[p q] r], c as [[e f] g].
    cbv beta iota zeta delta [normal B.y EarlyGround.py P.det F.axis B.px B.z
       EarlyGround.pz fst snd]. ring. }
  nia.
Qed.
Definition lattice d := forall i t x z,
  0 <= i < 1126 -> B.decode d i = Some t ->
  0 < B.y (normal t) -> P.passes x z t ->
  -8191 < B.high B.y t -> B.low B.y t < 4608 ->
  800 <= x -> -5262 <= z <= -4646 ->
  1280000 <= 537*x-125*z.
Lemma lattice_ok d : all_floors d -> lattice d.
Proof.
  intros H i t x z A T N M I J X V.
  unfold all_floors in H. rewrite forallb_forall in H.
  specialize (H (Z.to_nat i) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id, T in H by lia.
  unfold separated in H. rewrite !orb_true_iff,!Z.leb_le,!Z.gtb_lt,!Z.geb_le in H.
  pose proof (half _ _ _ (-1) 0 N M).
  pose proof (half _ _ _ 0 (-1) N M).
  pose proof (half _ _ _ 0 1 N M).
  pose proof (half _ _ _ 537 (-125) N M).
  pose proof (half _ _ _ 309 (-265) N M).
  pose proof (half _ _ _ 670 (-38) N M). lia.
Qed.
Local Open Scope R_scope.
Definition dot := O.plane nx nz orig.
Definition entry x z := finite32 x /\ finite32 z /\
  1000 <= real32 x <= 1500 /\ -5236 <= real32 z <= -4697 /\
  S.in_radius (dot x z) = true.
Definition away := forall x z, entry x z ->
  let X := real32 (O.push x nx (dot x z)) in
  let Z0 := real32 (O.push z nz (dot x z)) in
  900 <= X /\ -5237 <= Z0 <= -4673 /\ 537*X-125*Z0 <= 1262620.
Lemma away_ok : away.
Proof.
  intros x z (Fx&Fz&X&Z0&H).
  assert (N : real32 nx = -16340363/16777216) by reflexivity.
  assert (M : real32 nz = 15214490/67108864) by reflexivity.
  assert (O : real32 orig = 9584706/4096) by reflexivity.
  assert (Fn : finite32 nx) by (vm_compute; reflexivity).
  assert (Fm : finite32 nz) by (vm_compute; reflexivity).
  destruct (G.mul13 nx x Fn Fx ltac:(rewrite N; lra)) as [Fa [_ A]].
  destruct (G.mul13 nz z Fm Fz ltac:(rewrite M; lra)) as [Fb [_ B0]].
  rewrite N in A. rewrite M in B0.
  destruct (G.plus13 _ _ Fa Fb ltac:(lra)) as [Fc [_ C]].
  destruct (G.plus13 _ orig Fc ltac:(vm_compute; reflexivity)
    ltac:(rewrite O; lra)) as [Fd [_ J]]. rewrite O in J.
  fold (O.plane nx nz orig x z) in Fd,J. fold (dot x z) in Fd,J.
  unfold S.in_radius in H. rewrite negb_true_iff,orb_false_iff in H.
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
  unfold O.push. repeat split; lra.
Qed.


Definition rejected d := forall x z p q,
  entry x z ->
  B.length_at_most (real32 p-real32 (O.push x nx (dot x z)))
                   (real32 q-real32 (O.push z nz (dot x z))) 24 ->
  ~ O.supported d p q.
Lemma rejected_ok d : lattice d -> rejected d.
Proof.
  intros H x z p q E L (i&t&I&T&N&M&V&U).
  pose proof (away_ok _ _ E) as [X [Z0 A]].
  pose proof (O.trunc p). pose proof (O.trunc q).
  pose proof (B.axis (-1) 0 1 _ _ _ ltac:(lra) ltac:(lra) L).
  pose proof (B.axis 0 1 1 _ _ _ ltac:(lra) ltac:(lra) L).
  pose proof (B.axis 0 (-1) 1 _ _ _ ltac:(lra) ltac:(lra) L).
  pose proof (B.axis 537 (-125) 552 _ _ _ ltac:(lra) ltac:(lra) L).
  assert (D : (800 <= S.index p)%Z) by (apply le_IZR; lra).
  assert (F0 : (-5262 <= S.index q <= -4646)%Z) by (split; apply le_IZR; lra).
  pose proof (H _ _ _ _ I T N M V U D F0) as R.
  apply IZR_le in R. rewrite minus_IZR,!mult_IZR in R. lra.
Qed.

(** The two alternative angles pass all ordinary glancing tests.
    An exterior turn needs a further correction or a different query.
    Do not assume that all game contacts meet these restrictions. *)
Definition isolated i p q := left i -> exists x z, entry x z /\
  B.length_at_most (real32 p-real32 (O.push x nx (dot x z)))
                   (real32 q-real32 (O.push z nz (dot x z))) 24.
Definition routes d := forall i t p r X Z0 q k,
  In (i,t) (W.walls d) -> contact t (real32 p) (real32 r) ->
  leg (real32 p) (real32 r) X Z0 q k ->
  O.supported d p r -> isolated i p r -> 510 <= q ->
  right i /\ (forall n, k <= 120 -> 300*IZR n <= q <= 330*IZR n -> n=3%Z).
Lemma routes_ok d : previous d -> rejected d -> routes d.
Proof.
  intros H A i t p r X Z0 q k I T L S0 J Q.
  destruct (proj1 (H _ _ _ _ _ _ _ _ I T L)) as [U|[U|[U V]]].
  - destruct (J U) as [x [z [E N]]]. exact (False_rect _ (A _ _ _ _ E N S0)).
  - split; [exact U|]. intros n. exact (timing_ok d H _ _ _ _ _ _ _ _ n I T L U).
  - lra.
Qed.

(** The controller comparison one move short of 1189 on floor 1507.
    The transverse deficit survives even an arbitrary choice of heading
    for 317 units of travel. The normal displacement is unbounded. *)
Definition cross x z X Z0 q k :=
  B.length_at_most (X-x+q*real32 up-k*real32 O.ix)
                   (Z0-z+q*real32 fore-k*real32 O.iz) 427.
Definition late := forall x z X Z0 k,
  3*x+5*z <= -25764 -> target X Z0 -> 0 <= k ->
  (forall q, 0 <= q -> ~cross x z X Z0 q k) /\
  forall a b, B.length_at_most a b 317 ->
   ~B.length_at_most (X-x-a-k*real32 O.ix) (Z0-z-b-k*real32 O.iz) 110.
Lemma late_ok : late.
Proof.
  intros x z X Z0 k H [U V] K.
  assert (C : forall q, 0 <= q -> ~cross x z X Z0 q k).
  { intros q Q M. unfold cross in M.
    assert (I : real32 up = -10841035/16777216) by reflexivity.
    assert (J : real32 fore = 12804177/16777216) by reflexivity.
    assert (L : real32 O.ix = -14447749/16777216) by reflexivity.
    assert (N : real32 O.iz = 8528627/16777216) by reflexivity.
    rewrite I,J,L,N in M.
    pose proof (B.axis 3 5 (24899/4270) _ _ _ ltac:(lra) ltac:(lra) M). lra. }
  split; [exact C|]. intros a b A D. apply (C 0 ltac:(lra)).
  unfold cross. replace (X-x+0*real32 up-k*real32 O.ix) with
    (a+(X-x-a-k*real32 O.ix)) by ring.
  replace (Z0-z+0*real32 fore-k*real32 O.iz) with
    (b+(Z0-z-b-k*real32 O.iz)) by ring.
  replace 427 with (317+110) by lra. exact (B.add_bounds _ _ _ _ _ _ A D).
Qed.

Definition boundary := late /\
  W.both /\ EastTurn.JP.code = true /\ EastTurn.US.code = true /\
  SecondTurn.guards = true /\ G.source = true /\
  S.JP.code = true /\ S.US.code = true /\
  P.JP.ok = true /\ P.US.ok = true /\
  data EarlyGround.jp W.jp_atan T11Facing.jp /\
  data EarlyGround.us W.us_atan T11Facing.us /\
  headings /\ previous EarlyGround.jp /\ previous EarlyGround.us /\
  timing EarlyGround.jp /\ timing EarlyGround.us /\ away /\
  rejected EarlyGround.jp /\ rejected EarlyGround.us /\
  routes EarlyGround.jp /\ routes EarlyGround.us.
Theorem checked : boundary.
Proof.
  destruct EastTurn.checked as [A [C _]]. destruct S.corners as [U [J _]].
  pose proof (previous_ok _ jp) as M.
  pose proof (previous_ok _ us) as N.
  pose proof (rejected_ok _ (lattice_ok _ jp_ok)) as R.
  pose proof (rejected_ok _ (lattice_ok _ us_ok)) as H.
  split; [exact late_ok|].
  split; [exact W.both_checked|]. split; [exact A|]. split; [exact C|].
  split; [vm_compute; reflexivity|]. split; [exact G.source_checked|].
  split; [exact J|]. split; [exact U|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [exact jp_data|]. split; [exact us_data|].
  split; [exact angles|]. split; [exact M|]. split; [exact N|].
  split; [exact (timing_ok _ M)|]. split; [exact (timing_ok _ N)|].
  split; [exact away_ok|]. split; [exact R|]. split; [exact H|].
  split; [exact (routes_ok _ M R)|exact (routes_ok _ N H)].
Qed.
End Exit1507.
Theorem exit1507_checked : Exit1507.boundary.
Proof. exact Exit1507.checked. Qed.

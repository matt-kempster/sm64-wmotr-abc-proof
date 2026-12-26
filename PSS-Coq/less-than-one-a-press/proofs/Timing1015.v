(** Timing on the 1059 -> 1015 -> 1201 bypass. All times are completed
    controller updates. These are necessary conditions on paths, not a
    reconstruction of which successive floors the game will choose. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From PSS.Proofs Require Import Mesh InsideRail Brake868 Transport1042
  SecondTurn WallOrders Yaw1201 Return1509.
Import ListNotations PSSMesh.
Module Timing1015.
Module B := Brake868.
Module T := Transport1042.
Module F := Return1509.
Module W := WallOrders.
Module Y := Yaw1201.

Local Open Scope Z_scope.
Definition bend : triangle :=
  ((-5790,-3590,-4473),(-5790,-3487,-4473),(-6564,-3638,-3761)).
Definition goal : triangle :=
  ((-695,-2928,-4526),(-695,-2825,-4526),(-562,-2733,-5096)).
Definition headings :=
  W.forward [-18776] 19536 = Some 8448 /\
  W.forward [-18776;13925] 19536 = Some 19402 /\
  (forall a, Y.signed_yaw a ->
    W.sequence [-18776;13925] a 19402 -> a = 19536).
Lemma headings_ok : headings.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  intros a A H. eapply Y.unique; [exact A| | |exact H].
  - unfold Y.signed_yaw. lia.
  - vm_compute. reflexivity.
Qed.

Local Open Scope R_scope.
(** Post-update magnitudes. One unit or more lost before each movement.
    The cumulative excess e includes pushes and any rounding surplus.
    A step can be arbitrarily short, including a stop at a wall. *)
Inductive path : Z -> R -> R -> R -> R -> Prop :=
| here : forall v, 0 <= v -> path 0 v v 0 0
| next : forall n v s l e w p q,
    path n v s l e -> 0 <= w <= s-1 -> 0 <= q -> 0 <= p <= w+q ->
    path (n+1) v w (l+p) (e+q).

Definition budget (n : Z) v := IZR n * (v - (IZR n + 1)/2).
Lemma sum n v s l e : path n v s l e ->
  (0 <= n)%Z /\ s <= v - IZR n /\ l <= budget n v + e.
Proof.
  intro H. induction H as [v V|n v s l e w p q P [N [S L]] A C D].
  - unfold budget. split; [lia|]. split; lra.
  - unfold budget in *. rewrite plus_IZR. split; [lia|]. split; [lra|nra].
Qed.

Lemma early n v s l e k V :
  path n v s l e -> v <= V -> IZR k + 1 <= V ->
  budget k V + e < l -> (k < n)%Z.
Proof.
  intros H V0 K L. destruct (sum _ _ _ _ _ H) as [A [_ D]].
  apply Z.nle_gt. intro N.
  assert (R : 0 <= IZR n <= IZR k) by (split; apply IZR_le; lia).
  pose proof (Rmult_le_compat_l _ _ _ (proj1 R) V0).
  assert (0 <= (IZR k-IZR n)*(V-(IZR k+IZR n+1)/2))
    by (apply Rmult_le_pos; lra).
  unfold budget in *. nra.
Qed.

(** The first number is the observed magnitude on 3626. The second
    is a reference speed from a *different*, prepared T11 launch. *)
Definition release : R := 11834858/32768.
Definition target : R := 10028512/32768.
Definition deadline :=
  (forall n v s l e m r p q, path n v s l e -> path m s r p q ->
    target <= r -> IZR n + IZR m + target <= v /\
    (v <= release -> (n+m <= 55)%Z) /\
    (v <= release -> (16 <= m)%Z -> (3626+n <= 3665)%Z)) /\
  (forall t : Z, (target <= release - IZR (t-3626) - 16 <-> (t <= 3665)%Z)).
Lemma deadline_ok : deadline.
Proof.
  split.
  - intros n v s l e m r p q H G R.
    pose proof (proj1 (proj2 (sum _ _ _ _ _ H))).
    pose proof (proj1 (proj2 (sum _ _ _ _ _ G))).
    unfold release, target in *. split; [lra|].
    assert (J : v <= 11834858/32768 -> (n+m <= 55)%Z).
    { intro V. assert (n+m < 56)%Z by (apply lt_IZR; rewrite plus_IZR; lra). lia. }
    split; [exact J|]. intros V M. specialize (J V). lia.
  - intro t. unfold target, release. rewrite minus_IZR. split.
    + intro H. assert (t < 3666)%Z by (apply lt_IZR; lra). lia.
    + intro H. apply IZR_le in H. lra.
Qed.

(** Support a padded wall by an arbitrary linear functional. *)
Lemma wall t x z a b k :
  F.near t x z -> 0 <= k -> IZR a * IZR a + IZR b * IZR b <= k*k ->
  IZR (B.low (F.axis a b) t) - 120*k <= IZR a*x + IZR b*z.
Proof.
  intros (u&y&v&P&_&L) K N.
  destruct (F.extent _ _ _ _ P) as [_ H]. specialize (H a b).
  pose proof (B.axis (- IZR a) (- IZR b) k _ _ _ K ltac:(lra) L). lra.
Qed.

(** First allow a straight flight in *any* direction, ignoring road and
    intervening walls. The latter two starts are the 1135 and 1059 turns. *)
Definition direct := forall n v s l e a b x z,
  path n v s l e -> F.near goal x z ->
  B.length_at_most (x-a) (z-b) l ->
  (a <= -6855 -> 4124 <= b -> v <= release -> e <= 120 -> (3657 <= 3626+n)%Z) /\
  (a <= -6026 -> -4188 <= b -> v <= release-33 -> e <= 100 -> (3676 <= 3659+n)%Z) /\
  (a <= -3948 -> -3706 <= b -> v <= release-45 -> e <= 120 -> (3682 <= 3671+n)%Z).

Lemma direct_ok : direct.
Proof.
  intros n v s l e a b x z P G L. unfold release.
  split; [|split]; intros A D V E.
  - pose proof (wall _ _ _ 580%Z (-814)%Z 1000 G ltac:(lra) ltac:(lra)) as H.
    change (3281064 - 120*1000 <= 580*x + -814*z) in H.
    pose proof (B.axis 580 (-814) 1000 _ _ _ ltac:(lra) ltac:(lra) L).
    pose proof (early _ _ _ _ _ 30%Z _ P V ltac:(lra) ltac:(unfold budget; lra)). lia.
  - pose proof (wall _ _ _ 997%Z (-63)%Z 1000 G ltac:(lra) ltac:(lra)) as H.
    change (-407777 - 120*1000 <= 997*x + -63*z) in H.
    pose proof (B.axis 997 (-63) 1000 _ _ _ ltac:(lra) ltac:(lra) L).
    pose proof (early _ _ _ _ _ 16%Z _ P V ltac:(lra) ltac:(unfold budget; lra)). lia.
  - pose proof (wall _ _ _ 969%Z (-244)%Z 1000 G ltac:(lra) ltac:(lra)) as H.
    change (430889 - 120*1000 <= 969*x + -244*z) in H.
    pose proof (B.axis 969 (-244) 1000 _ _ _ ltac:(lra) ltac:(lra) L).
    pose proof (early _ _ _ _ _ 10%Z _ P V ltac:(lra) ltac:(unfold budget; lra)). lia.
Qed.

(** Keep 1135 anywhere, with 120 horizontal slack at each wall. No heading
    or intermediate wall order is imposed. *)
Definition via_bend := forall n v s l e a b u w x z,
  path n v s l e -> a <= -6855 -> 4124 <= b ->
  F.near bend u w -> F.near goal x z -> F.legs a b u w x z l ->
  13479 < l /\ (v <= release -> e <= 170 -> (3666 <= 3626+n)%Z).
Lemma via_bend_ok : via_bend.
Proof.
  intros n v s l e a b u w x z P A D U G (p&q&H&I&L).
  pose proof (wall _ _ _ (-88765)%Z (-96439)%Z 131072 U ltac:(lra) ltac:(lra)) as R.
  change (945320997 - 120*131072 <= -88765*u + -96439*w) in R.
  pose proof (wall _ _ _ 99956%Z (-2932)%Z 100000 G ltac:(lra) ltac:(lra)) as S.
  change (-56199188 - 120*100000 <= 99956*x + -2932*z) in S.
  pose proof (B.axis 11191 (-99371) 100000 _ _ _ ltac:(lra) ltac:(lra) H).
  pose proof (B.axis 99956 (-2932) 100000 _ _ _ ltac:(lra) ltac:(lra) I).
  assert (M : 13479 < l) by lra. split; [exact M|].
  unfold release. intros V E.
  pose proof (early _ _ _ _ _ 39%Z _ P V ltac:(lra) ltac:(unfold budget; lra)). lia.
Qed.

(** Skip 1135 if desired. Require only two ordinary road crossings, at
    Z = -3173 then X = -4716. They need not be controller sample points. *)
Definition road d a b x z l := exists u w,
  T.at_cut d (T.slice 2) u /\ T.at_cut d (T.slice 4) w /\
  T.chord (u-a) (-3173-b) + T.chord (-4716-u) (w+3173) +
  T.chord (x+4716) (z-w) <= l.
Definition corridor d := forall n v s l e a b x z,
  path n v s l e -> F.near goal x z -> road d a b x z l ->
  (a <= -6855 -> 4124 <= b -> 12386 < l /\
    (v <= release -> e <= 49 -> (3663 <= 3626+n)%Z)) /\
  (a <= -6339 -> 1542 <= b -> 9754 < l /\
    (v <= release-10 -> e <= 5 -> (3666 <= 3636+n)%Z)).
Lemma corridor_ok d : T.data d = true -> corridor d.
Proof.
  intros M n v s l e a b x z P G (u&w&U&R&L).
  unfold T.data in M. apply andb_true_iff in M as [_ M].
  pose proof (T.gate_bound d (T.slice 2) _ M ltac:(cbn [T.slice T.cuts nth In]; tauto) U) as K.
  change (1 * (u - (-5548)) <= 0) in K.
  pose proof (T.gate_bound d (T.slice 4) _ M ltac:(cbn [T.slice T.cuts nth In]; tauto) R) as J.
  change (1 * (w - (-3712)) <= 0) in J.
  pose proof (wall _ _ _ 98011%Z (-19841)%Z 100000 G ltac:(lra) ltac:(lra)) as S.
  change (21682721 - 120*100000 <= 98011*x + -19841*z) in S.
  pose proof (T.project (-4716-u) (w+3173) 83927 (-54371) ltac:(lra)).
  pose proof (T.project (x+4716) (z-w) 98011 (-19841) ltac:(lra)).
  unfold release. split; intros A D.
  - pose proof (T.project (u-a) (-3173-b) 17630 (-98433) ltac:(lra)).
    assert (Q : 12386 < l) by lra. split; [exact Q|]. intros V E.
    pose proof (early _ _ _ _ _ 36%Z _ P V ltac:(lra) ltac:(unfold budget; lra)). lia.
  - pose proof (T.project (u-a) (-3173-b) 16545 (-98621) ltac:(lra)).
    assert (Q : 9754 < l) by lra. split; [exact Q|]. intros V E.
    pose proof (early _ _ _ _ _ 29%Z _ P V ltac:(lra) ltac:(unfold budget; lra)). lia.
Qed.

Definition world d atan := Y.geometry d atan /\ face d 1135 = Some bend /\
  face d 1015 = Some goal /\ corridor d.
Lemma world_ok d atan : Y.geometry d atan -> T.data d = true -> world d atan.
Proof.
  intros G M. split; [exact G|]. destruct G as [_ [A [D _]]].
  exact (conj A (conj D (corridor_ok d M))).
Qed.
(** The ordinary chute zigzag can itself make the turn too late, even
    before choosing the next wall. Require only four alternating visits
    within 120 of the two long rails, followed by the two road cuts. *)
Local Open Scope Z_scope.
Definition right : triangle :=
  ((-5845,-4587,4067),(-5845,-3010,-1778),(-5845,-4034,-1778)).
Definition left : triangle :=
  ((-6869,-4034,-1778),(-6869,-3563,4067),(-6869,-4587,4067)).
Local Open Scope R_scope.
Definition zigzag d a b x z l := exists x1 z1 x2 z2 x3 z3 x4 z4 u w,
  F.near right x1 z1 /\ F.near left x2 z2 /\
  F.near right x3 z3 /\ F.near left x4 z4 /\
  T.at_cut d (T.slice 2) u /\ T.at_cut d (T.slice 4) w /\
  T.chord (x1-a) (z1-b) + T.chord (x2-x1) (z2-z1) +
  T.chord (x3-x2) (z3-z2) + T.chord (x4-x3) (z4-z3) +
  T.chord (u-x4) (-3173-z4) + T.chord (-4716-u) (w+3173) +
  T.chord (x+4716) (z-w) <= l.
Definition rails d := face d 770 = Some right /\ face d 779 = Some left /\
  forall n v s l e a b x z,
  path n v s l e -> a <= -6855 -> 4124 <= b -> F.near goal x z ->
  zigzag d a b x z l ->
  13515 < l /\ (v <= release -> e <= 200 -> (3666 <= 3626+n)%Z).
Lemma rails_ok d : T.data d = true -> face d 770 = Some right ->
  face d 779 = Some left -> rails d.
Proof.
  intros M X Z0. split; [exact X|]. split; [exact Z0|].
  intros n v s l e a b x z P A D G
    (x1&z1&x2&z2&x3&z3&x4&z4&u&w&F1&F2&F3&F4&U&R&L).
  unfold T.data in M. apply andb_true_iff in M as [_ M].
  pose proof (T.gate_bound d (T.slice 2) _ M ltac:(cbn [T.slice T.cuts nth In]; tauto) U) as K.
  change (1 * (u - (-5548)) <= 0) in K.
  pose proof (T.gate_bound d (T.slice 4) _ M ltac:(cbn [T.slice T.cuts nth In]; tauto) R) as J.
  change (1 * (w - (-3712)) <= 0) in J.
  pose proof (wall _ _ _ 98011%Z (-19841)%Z 100000 G ltac:(lra) ltac:(lra)) as S.
  change (21682721 - 120*100000 <= 98011*x + -19841*z) in S.
  pose proof (T.project (-4716-u) (w+3173) 83927 (-54371) ltac:(lra)).
  pose proof (T.project (x+4716) (z-w) 98011 (-19841) ltac:(lra)).
  pose proof (wall _ _ _ 1%Z 0%Z 1 F1 ltac:(lra) ltac:(lra)) as R1.
  pose proof (wall _ _ _ (-1)%Z 0%Z 1 F2 ltac:(lra) ltac:(lra)) as R2.
  pose proof (wall _ _ _ 1%Z 0%Z 1 F3 ltac:(lra) ltac:(lra)) as R3.
  pose proof (wall _ _ _ (-1)%Z 0%Z 1 F4 ltac:(lra) ltac:(lra)) as R4.
  change (-5845 - 120*1 <= 1*x1 + 0*z1) in R1.
  change (6869 - 120*1 <= -1*x2 + 0*z2) in R2.
  change (-5845 - 120*1 <= 1*x3 + 0*z3) in R3.
  change (6869 - 120*1 <= -1*x4 + 0*z4) in R4.
  pose proof (T.project (x1-a) (z1-b) 52000 (-85400) ltac:(lra)).
  pose proof (T.project (x2-x1) (z2-z1) (-52000) (-85400) ltac:(lra)).
  pose proof (T.project (x3-x2) (z3-z2) 52000 (-85400) ltac:(lra)).
  pose proof (T.project (x4-x3) (z4-z3) (-52000) (-85400) ltac:(lra)).
  pose proof (T.project (u-x4) (-3173-z4) 52000 (-85400) ltac:(lra)).
  assert (Q : 13515 < l) by lra. split; [exact Q|].
  unfold release. intros V E.
  pose proof (early _ _ _ _ _ 39%Z _ P V ltac:(lra) ltac:(unfold budget; lra)). lia.
Qed.

Definition boundary :=
  world InsideRail.jp W.jp_atan /\ world InsideRail.us W.us_atan /\
  rails InsideRail.jp /\ rails InsideRail.us /\
  T.code = true /\ headings /\ deadline /\ direct /\ via_bend.
Theorem checked : boundary.
Proof.
  destruct Y.checked as [_ [J [U _]]].
  pose proof T.maps_checked as H. unfold T.maps in H.
  apply andb_true_iff in H as [A B0].
  split; [exact (world_ok _ _ J B0)|]. split; [exact (world_ok _ _ U A)|].
  split; [apply rails_ok; [exact B0|vm_compute; reflexivity|vm_compute; reflexivity]|].
  split; [apply rails_ok; [exact A|vm_compute; reflexivity|vm_compute; reflexivity]|].
  exact (conj T.code_checked (conj headings_ok
      (conj deadline_ok (conj direct_ok via_bend_ok)))).
Qed.
End Timing1015.
Theorem timing1015_checked : Timing1015.boundary.
Proof. exact Timing1015.checked. Qed.

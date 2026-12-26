(** Meet an observed facing with an assisted finish. Ordinary turning
    walls are the guarded turns in WallOrders. This is a filter on
    potential routes. Matching yaw alone cannot certify a trajectory. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From PSS.Proofs Require Import Mesh EarlyGround Brake868 InsideRail
  EastTurn SecondTurn WallOrders YawControl Yaw1201 Timing1015.
Import ListNotations PSSMesh.
Module Bidirectional.
Module W := WallOrders.
Module Y := Yaw1201.
Module C := YawControl.
Module B := Brake868.
Module E := EarlyGround.
Local Open Scope Z_scope.

(** A split can occur at either end. Both halves retain the ordinary
    glancing test, including when the target is propagated backwards. *)
Lemma split_path p s h r : W.sequence (p++s) h r ->
  exists m, W.sequence p h m /\ W.sequence s m r.
Proof.
  revert h. induction p as [|n p IH]; intros h H.
  - exists h. split; [constructor|exact H].
  - cbn in H. inversion H as [|? ? ? b ? T L]; subst.
    destruct (IH b L) as [m [M N]]. exists m. split.
    + exact (W.more _ _ _ _ _ T M).
    + exact N.
Qed.
Lemma signed_path ns h r : W.sequence ns h r -> Y.signed_yaw h -> Y.signed_yaw r.
Proof.
  intro P. induction P as [a|n xs a b c T H IH]; intro A.
  - exact A.
  - apply IH. exact (Y.signed_after _ _ _ T).
Qed.
Definition exact_join := forall p s h r,
  Y.signed_yaw h -> Y.signed_yaw r ->
  (W.sequence (p++s) h r <->
   exists m, W.forward p h = Some m /\ Y.query s r = Some m).
Lemma join_ok : exact_join.
Proof.
  intros p s h r H R. split.
  - intro S. destruct (split_path _ _ _ _ S) as [m [P Q]].
    exists m. split.
    + now apply W.forward_checked.
    + now apply (proj1 (Y.any_target _ _ _ (signed_path _ _ _ P H) R)).
  - intros [m [P Q]]. apply W.forward_checked in P.
    apply (proj2 (Y.any_target _ _ _ (signed_path _ _ _ P H) R)) in Q.
    exact (Y.compose _ _ _ _ _ P Q).
Qed.

(** The relaxed join ignores glancing when computing the reference
    angles. Hence it still applies if an edit makes a nominally
    glancing turn succeed. The actual mixed path checks every guard. *)
Lemma unwind_app p s h : Y.unwind (p++s) h = Y.unwind p (Y.unwind s h).
Proof. induction p as [|n p I]; cbn; [reflexivity|now rewrite I]. Qed.
Lemma cancel p h : Y.unwind (rev p) (Y.unwind p h) = h.
Proof.
  induction p as [|n p I]; [reflexivity|].
  cbn [rev Y.unwind]. rewrite unwind_app. cbn [Y.unwind].
  replace (2*n-(2*n-Y.unwind p h)) with (Y.unwind p h) by lia. exact I.
Qed.
Lemma reflect_budget ns h r k : C.budget h r k ->
  C.budget (Y.unwind ns h) (Y.unwind ns r) k.
Proof.
  intro B0. induction ns as [|n ns I]; [exact B0|].
  destruct I as [i P]. exists (-i). cbn [Y.unwind]. lia.
Qed.
Definition relaxed_join := forall p s h r k,
  Y.mixed (p++s) h r k ->
  C.budget (Y.unwind (rev p) h) (Y.unwind s r) k.
Lemma relaxation : relaxed_join.
Proof.
  intros p s h r k M.
  pose proof (reflect_budget (rev p) _ _ _ (Y.unwind_budget _ _ _ _ M)) as H.
  rewrite unwind_app,cancel in H. exact H.
Qed.

(** Recorded +297.171 departure at 1190 and the assisted floor-1509
    comparison. Both are explicit inputs, with no claim of success for
    all states in this facing bin. *)
Definition start := -6647.
Definition goal r := -14032 <= r <= -14017.
Definition wanted r := (-14032 <=? r) && (r <=? -14017).
Definition first n := (n =? -1914) || (n =? 30854).
Definition one n :=
  match W.forward [n] start with
  | None => true
  | Some y => negb (wanted y)
  end.
Definition pair n m :=
  match W.forward [n;m] start with
  | None => true
  | Some y => negb (wanted y) ||
       (first n && (m =? -5604) && (y =? -14027))
  end.
Definition normals ns :=
  forallb (fun n => one n && forallb (pair n) ns) ns.

Definition tags tab (p : Z * triangle) :=
  let '(i,t) := p in
  match EastTurn.surface_yaw tab t with
  | None => false
  | Some n =>
    (negb (first n) || existsb (Z.eqb i) [913;923;1053;1054]) &&
    (negb (n =? -5604) ||
       (((i =? 824) || (i =? 828)) && (3154 <=? B.low B.y t)))
  end.
Definition scan d tab :=
  normals (W.headings d tab) && forallb (tags tab) (W.walls d).
Lemma jp : scan InsideRail.jp W.jp_atan = true.
Proof. vm_compute. reflexivity. Qed.
Lemma us : scan InsideRail.us W.us_atan = true.
Proof.
  destruct W.both_checked as [_ [_ [H I]]].
  unfold scan,W.headings. rewrite <- H, <- I. exact jp.
Qed.


Definition wall d tab i t n :=
  In (i,t) (W.walls d) /\ EastTurn.surface_yaw tab t = Some n.
Lemma angle d tab i t n : wall d tab i t n -> In n (W.headings d tab).
Proof.
  intros [H L]. unfold W.headings. apply nodup_In.
  apply in_map_iff. exists (i,t). cbn [snd]. rewrite L. auto.
Qed.
Lemma one_row d tab i t n : scan d tab = true -> wall d tab i t n ->
  one n = true /\ forallb (pair n) (W.headings d tab) = true.
Proof.
  intros H A. apply andb_true_iff in H as [H _].
  unfold normals in H. rewrite forallb_forall in H.
  exact (proj1 (andb_true_iff _ _) (H _ (angle _ _ _ _ _ A))).
Qed.
Lemma two_tags d tab i t n j u m :
  scan d tab = true -> wall d tab i t n -> wall d tab j u m ->
  first n = true -> m = -5604 ->
  In i [913;923;1053;1054] /\ (j=824 \/ j=828) /\ 3154 <= B.low B.y u.
Proof.
  intros H [T N] [U M] G A. subst m.
  apply andb_true_iff in H as [_ H]. rewrite forallb_forall in H.
  pose proof (H _ T) as I. pose proof (H _ U) as J.
  unfold tags in I,J. rewrite N,G in I. rewrite M in J.
  cbn [negb orb] in I. apply andb_true_iff in I as [I _].
  apply andb_true_iff in J as [_ J].
  change (((j =? 824) || (j =? 828)) && (3154 <=? B.low B.y u) = true) in J.
  rewrite andb_true_iff,orb_true_iff,!Z.eqb_eq,Z.leb_le in J.
  split; [|exact J]. apply existsb_exists in I as [x [V L]].
  apply Z.eqb_eq in L. now subst.
Qed.

Definition controls d tab := forall i t n,
  wall d tab i t n ->
  (forall r, W.sequence [n] start r -> ~goal r) /\
  forall j u m r, wall d tab j u m -> W.sequence [n;m] start r -> goal r ->
    In i [913;923;1053;1054] /\ (j=824 \/ j=828) /\
    3154 <= B.low B.y u /\ W.forward [n] start = Some 2819 /\ r = -14027.
Lemma controls_ok d tab : scan d tab = true -> controls d tab.
Proof.
  intros H i t n T. destruct (one_row _ _ _ _ _ H T) as [A P].
  split.
  - intros r S R. apply W.forward_checked in S.
    unfold one in A. rewrite S in A. unfold goal in R.
    unfold wanted in A. rewrite negb_true_iff,andb_false_iff,!Z.leb_gt in A. lia.
  - intros j u m r U S R. apply W.forward_checked in S.
    rewrite forallb_forall in P. specialize (P m (angle _ _ _ _ _ U)).
    unfold pair in P. rewrite S in P.
    assert (G : wanted r = true).
    { unfold wanted,goal in *. rewrite andb_true_iff,!Z.leb_le. exact R. }
    rewrite G in P. cbn [negb orb] in P.
    rewrite !andb_true_iff,!Z.eqb_eq in P. destruct P as [[F M] K].
    destruct (two_tags _ _ _ _ _ _ _ _ H T U F M) as [I [J L]].
    split; [exact I|]. split; [exact J|]. split; [exact L|].
    split; [|exact K]. unfold first in F. rewrite orb_true_iff,!Z.eqb_eq in F.
    destruct F as [-> | ->]; vm_compute; reflexivity.
Qed.

(** Check the eight angular matches are real entries in the table.
    The turn sequence is a statement about angles only. *)
Definition geometry d tab :=
  map (EastTurn.yaw d tab) [913;923;1053;1054;824;828;1190;1042;1189] =
  map (@Some Z) [-1914;-1914;30854;30854;-5604;-5604;-10825;23664;-10825] /\
  face d 1509 = Some ((1704,-2257,-5438),(1142,-2369,-5755),(1375,-2280,-5309)).
Definition sample :=
  W.forward [-1914;-5604] start = Some (-14027) /\
  W.forward [30854;-5604] start = Some (-14027) /\
  W.forward [-10825] (-15003) = Some start /\
  W.forward [23664;-10825] start = Some (-10089).

Local Open Scope R_scope.
Lemma height t x y z : E.projected t x y z ->
  IZR (B.low B.y t) <= y <= IZR (B.high B.y t).
Proof.
  intros (r&s&v&A&Q&V&L&_&T&_).
  rewrite <- T. exact (B.linear_bounds B.y _ _ _ _ A Q V L).
Qed.

(** The second wall in any matched pair is high on the course. Every
    point on its triangle is at least 5411 units above every point of
    the target floor. This rules out a local correction, not travel
    from the upper course. *)
Definition separation d tab := forall i j t u n m r v x y z X Y0 Z0,
  wall d tab i t n -> wall d tab j u m ->
  W.sequence [n;m] start r -> goal r -> face d 1509 = Some v ->
  E.projected u x y z -> E.projected v X Y0 Z0 -> 5411 <= y-Y0.
Lemma separated d tab : geometry d tab -> controls d tab -> separation d tab.
Proof.
  intros [_ F] H i j t u n m r v x y z X Y0 Z0 T U S R K P Q.
  destruct (proj2 (H _ _ _ T) _ _ _ _ U S R) as [_ [_ [A _]]].
  rewrite F in K. injection K as L. subst v.
  pose proof (proj1 (height _ _ _ _ P)) as M.
  pose proof (proj2 (height _ _ _ _ Q)) as N.
  change (Y0 <= -2257) in N.
  apply IZR_le in A. lra.
Qed.

(** If a forward prefix and backwards suffix share a movement state,
    the speed and travel bounds must hold there simultaneously. Speeds
    in this test are magnitudes. The path relation charges at least
    one per movement and accounts for any surplus displacement. *)
Module T := Timing1015.
Definition speed_join := forall a b v s w p q e f,
  T.path a v s p e -> T.path b s w q f ->
  w + IZR b <= s <= v - IZR a /\
  p <= T.budget a v + e /\ q <= T.budget b (v-IZR a) + f.
Lemma speed_ok : speed_join.
Proof.
  intros a b v s w p q e f A Q.
  destruct (T.sum _ _ _ _ _ A) as [_ [M N]].
  destruct (T.sum _ _ _ _ _ Q) as [J [K L]].
  split; [lra|]. split; [exact N|].
  apply IZR_le in J. unfold T.budget in *. nra.
Qed.
Definition speed_example := forall v w l e,
  T.path 2 v w l e ->
  (5186969/16384 <= w -> 5219737/16384 <= v) /\
  (v <= 4868853/16384 -> w + 350884/16384 <= 5186969/16384).
Lemma speed_example_ok : speed_example.
Proof.
  intros v w l e H. pose proof (proj1 (proj2 (T.sum _ _ _ _ _ H))) as P.
  change (w <= v-2) in P. split; lra.
Qed.

Local Open Scope Z_scope.
(** Express the relaxed test in the same signed short distance as the
    calculator. This is a lower bound, not a guarantee of access to a
    given walk, slide, collision, speed or camera state. *)
Definition gap p s h r :=
  Z.abs (SecondTurn.short (Y.unwind s r - Y.unwind (rev p) h)).
Lemma shortest a b k : C.budget a b k ->
  Z.abs (SecondTurn.short (b-a)) <= k.
Proof.
  intros [i A]. destruct (SecondTurn.short_spec (b-a)) as [M [j J]].
  lia.
Qed.
Definition steering := forall p s h r k, Y.mixed (p++s) h r k -> gap p s h r <= k.
Lemma steering_ok : steering.
Proof. intros p s h r k H. apply shortest. exact (relaxation _ _ _ _ _ H). Qed.

(** Keeping the 1042 to 1189 suffix changes the nominal yaw to -10089.
    Skipping both walls retains -6647. *)
Definition costs := forall r k, goal r ->
  (Y.mixed [] start r k -> 7370 <= k) /\
  (Y.mixed [23664;-10825] start r k -> 3928 <= k).
Lemma costs_ok : costs.
Proof.
  intros r k R. unfold goal in R. split; intro M.
  - pose proof (steering_ok [] [] start r k M) as H.
    unfold gap,start in H. cbn [rev Y.unwind] in H.
    rewrite SecondTurn.small in H by lia. lia.
  - pose proof (steering_ok [23664] [-10825] start r k M) as H.
    unfold gap,start in H. cbn [rev app Y.unwind] in H.
    destruct (SecondTurn.short_spec (2*(-10825)-r-(2*23664- -6647))) as [L [i J]].
    lia.
Qed.
Definition before1190 := forall h r, Y.signed_yaw h ->
  W.sequence [-10825] h r -> goal r -> -7633 <= h <= -7618.
Lemma before1190_ok : before1190.
Proof.
  intros h r H S R. unfold goal in R.
  apply W.forward_checked in S. cbn [W.forward] in S.
  destruct (W.accepted (-10825) h); [|discriminate].
  injection S as Q. unfold SecondTurn.bounce,EastTurn.turn in Q.
  destruct (SecondTurn.short_spec (-10825-(h- -10825))) as [_ [i I]].
  unfold Y.signed_yaw in H. lia.
Qed.

Definition boundary :=
  W.both /\ EastTurn.JP.code = true /\ EastTurn.US.code = true /\
  SecondTurn.guards = true /\ C.JP.code = true /\ C.US.code = true /\
  exact_join /\ relaxed_join /\ steering /\ speed_join /\
  geometry InsideRail.jp W.jp_atan /\ geometry InsideRail.us W.us_atan /\
  controls InsideRail.jp W.jp_atan /\ controls InsideRail.us W.us_atan /\
  separation InsideRail.jp W.jp_atan /\ separation InsideRail.us W.us_atan /\
  sample /\ before1190 /\ speed_example /\ costs.
Theorem checked : boundary.
Proof.
  assert (J : geometry InsideRail.jp W.jp_atan) by (vm_compute; split; reflexivity).
  assert (U : geometry InsideRail.us W.us_atan) by (vm_compute; split; reflexivity).
  pose proof (controls_ok _ _ jp) as P. pose proof (controls_ok _ _ us) as Q.
  destruct EastTurn.checked as [A [D _]]. destruct C.checked as [F [G _]].
  split; [exact W.both_checked|]. split; [exact A|]. split; [exact D|].
  split; [vm_compute; reflexivity|]. split; [exact F|]. split; [exact G|].
  split; [exact join_ok|]. split; [exact relaxation|]. split; [exact steering_ok|].
  split; [exact speed_ok|]. split; [exact J|]. split; [exact U|].
  split; [exact P|]. split; [exact Q|].
  split; [exact (separated _ _ J P)|]. split; [exact (separated _ _ U Q)|].
  split; [vm_compute; repeat split; reflexivity|].
  exact (conj before1190_ok (conj speed_example_ok costs_ok)).
Qed.
End Bidirectional.
Theorem bidirectional_checked : Bidirectional.boundary.
Proof. exact Bidirectional.checked. Qed.

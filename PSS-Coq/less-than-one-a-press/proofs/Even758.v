(** Inverse yaw and approach constraints for the even entry before 1189.
    The assisted yaw and recorded samples specify the question. The normals,
    vertex screens and movement bins are from the two generated builds.
    Neither a hull point nor a successful yaw query implies live contact. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate T11Facing InsideRail
  EarlyGround Brake868 EastTurn SecondTurn WallOrders Yaw1201 YawControl
  Return1509 Bidirectional.
Import ListNotations PSSMesh.
Module Even758.
Module W := WallOrders.
Module Y := Yaw1201.
Module B := Brake868.
Module F := Return1509.
Module J := Bidirectional.
Local Open Scope Z_scope.

Definition line := [7757;-24245;11548;-1297].
Definition sx := word 3207192407.
Definition cz := word 1061127360.
Definition back_z := word 3164822044.
Definition mesh d atan tab :=
  map (EastTurn.yaw d atan) [758;1135;1008;1199;1194;1041;1045;1189] =
    map (@Some Z) ((-16384)::line ++ [18756;18756;-10825]) /\
  face d 1135 = Some ((-5790,-3590,-4473),(-5790,-3487,-4473),(-6564,-3638,-3761)) /\
  face d 1194 = Some ((999,-2313,-6723),(220,-2303,-6820),(220,-2405,-6820)) /\
  F.at_slot tab (F.slot (-7554)) = Some (Init_float32 sx,Init_float32 cz) /\
  F.at_slot tab (F.slot 16604) =
     Some (Init_float32 (word 1065349880),Init_float32 back_z).
Lemma jp : mesh EarlyGround.jp W.jp_atan T11Facing.jp.
Proof. vm_compute; repeat split; reflexivity. Qed.
Lemma us : mesh EarlyGround.us W.us_atan T11Facing.us.
Proof. vm_compute; repeat split; reflexivity. Qed.

Definition inverse :=
  W.forward line 0 = Some (-24158) /\
  W.forward [-16384] 0 = None /\
  W.forward [-16384;7757;-24245;11548;-1297;-10825] 16164 = Some (-14096) /\
  W.forward [18756;-10825] (-20470) = Some (-14096) /\
  (forall h, Y.signed_yaw h ->
    (W.sequence line h (-7554) <-> h = 16604) /\
    (W.sequence [7757] 16604 h <-> h = -1090) /\
    (W.sequence [-24245] (-1090) h <-> h = 18136) /\
    (W.sequence [11548] 18136 h <-> h = 4960) /\
    (W.sequence [-1297] h (-7554) <-> h = 4960) /\
    (W.sequence [18756] h (-7554) <-> h = -20470) /\
    (W.sequence [-16384] h 16604 <-> h = 16164)) /\
  (forall k, Y.mixed line 0 (-7554) k -> 16604 <= k).
Lemma inverse_ok : inverse.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split.
  - intros h H.
    assert (R : Y.signed_yaw (-7554)) by (unfold Y.signed_yaw;lia).
    assert (D : Y.signed_yaw 16604) by (unfold Y.signed_yaw;lia).
    rewrite (Y.any_target line h _ H R),
      (Y.any_target [(-1297)] h _ H R), (Y.any_target [18756] h _ H R),
      (Y.any_target [(-16384)] h _ H D).
    rewrite <- !W.forward_checked.
    vm_compute. repeat split; congruence.
  - intros k H. pose proof (J.steering_ok [] line _ _ _ H) as L.
    assert (E : J.gap [] line 0 (-7554) = 16604) by (vm_compute;reflexivity).
    now rewrite E in L.
Qed.

(** The sets deliberately overapproximate contact. A first turning point
    near the straight chute, a second on any wall reaching Y <= 0,
    an unrestricted third and a last obtained by reversing the final leg. *)
Definition px := F.axis 1 0.
Definition pz := F.axis 0 1.
Definition diag := F.axis 9 8.
Definition low t := (B.low B.y t <=? 0).
Definition first t := low t && (B.low px t <=? -5395) &&
  (-6395 <=? B.high px t) && (B.low pz t <=? 3950).
Definition last t := low t && (-3000 <=? B.high px t) &&
  (B.low diag t <=? -27150) && (-30620 <=? B.high diag t).
Definition pool d tab test :=
  nodup Z.eq_dec (map (fun p =>
    match EastTurn.surface_yaw tab (snd p) with Some n => n | None => 0 end)
    (filter (fun p => test (snd p)) (W.walls d))).
Lemma contains d tab test i t n :
  J.wall d tab i t n -> test t = true -> In n (pool d tab test).
Proof.
  intros [H N] L. unfold pool. apply nodup_In. apply in_map_iff.
  exists (i,t). cbn [snd]. rewrite N. split; [reflexivity|].
  apply filter_In; auto.
Qed.

Definition ends left right :=
  flat_map (fun a => map (fun b => W.forward [a;b] 0) right) left.
Definition backward middle final :=
  flat_map (fun d => map (fun c => Y.query [c;d] (-7554)) middle) final.
Definition avoids (x y : option Z) :=
  match x,y with Some u,Some v => negb (u =? v) | _,_ => true end.
Definition disjoint p q := forallb (fun x => forallb (avoids x) q) p.
Definition scan d tab :=
  let a := pool d tab first in let b := pool d tab low in
  let c := W.headings d tab in let e := pool d tab last in
  (length e = 4%nat /\ length c = 150%nat) /\
  disjoint (ends a b) (backward c e) = true /\
  disjoint (map (fun n => W.forward [n] 0) a)
           (map (fun n => Y.query [n] (-7554)) e) = true.
Lemma scan_jp : scan EarlyGround.jp W.jp_atan.
Proof. vm_compute; repeat split; reflexivity. Qed.
Lemma scan_us : scan EarlyGround.us W.us_atan.
Proof. vm_compute; repeat split; reflexivity. Qed.
Lemma no_match p q m : disjoint p q = true ->
  In (Some m) p -> In (Some m) q -> False.
Proof.
  unfold disjoint. intros A P Q.
  apply (proj1 (forallb_forall _ _) A) in P.
  apply (proj1 (forallb_forall _ _) P) in Q.
  cbn [avoids] in Q. rewrite Z.eqb_refl in Q. discriminate.
Qed.

Definition blocked d tab := forall i t a l u h,
  J.wall d tab i t a -> first t = true ->
  J.wall d tab l u h -> last u = true ->
  ~W.sequence [a;h] 0 (-7554) /\
  forall j s b k w c, J.wall d tab j s b -> low s = true ->
    J.wall d tab k w c -> ~W.sequence [a;b;c;h] 0 (-7554).
Lemma blocked_ok d tab : scan d tab -> blocked d tab.
Proof.
  intros [_ [H4 H2]] i t a l u h A U D V.
  pose proof (contains _ _ _ _ _ _ A U) as I.
  pose proof (contains _ _ _ _ _ _ D V) as L.
  assert (S : Y.signed_yaw 0) by (unfold Y.signed_yaw;lia).
  assert (R : Y.signed_yaw (-7554)) by (unfold Y.signed_yaw;lia).
  split.
  - intro M. destruct (proj1 (J.join_ok [a] [h] _ _ S R) M) as [m [F G]].
    apply (no_match _ _ m H2).
    + rewrite <- F. apply in_map_iff. now exists a.
    + rewrite <- G. apply in_map_iff. now exists h.
  - intros j s b k w c B0 P C M.
    destruct (proj1 (J.join_ok [a;b] [c;h] _ _ S R) M) as [m [F G]].
    apply (no_match _ _ m H4).
    + unfold ends. apply in_flat_map. exists a. split; [exact I|].
      apply in_map_iff. exists b. exact (conj F (contains _ _ _ _ _ _ B0 P)).
    + unfold backward. apply in_flat_map. exists h. split; [exact L|].
      apply in_map_iff. exists c. exact (conj G (J.angle _ _ _ _ _ C)).
Qed.

Local Open Scope R_scope.
Definition mouth t := exists x y z,
  EarlyGround.projected t x y z /\ y <= 0 /\
  -6395 <= x <= -5395 /\ z <= 3950.
Definition goal X Z0 :=
  1685 <= X <= 1941 /\ -5733 <= Z0 <= -5582 /\
  -29500 <= 9*X+8*Z0 <= -28400.
(** Relative to the last projected contact, q is the total positive
    travel scale along the backwards-facing motion. The 90-unit envelope
    includes the initial separation, all extra pushes and rounding. *)
Definition exit_leg t := exists x y z X Z0 q,
  EarlyGround.projected t x y z /\ y <= 0 /\ goal X Z0 /\ 0 <= q <= 6500 /\
  B.length_at_most (x-X-q*real32 sx) (z-Z0-q*real32 cz) 90.
Lemma mouth_ok t : mouth t -> first t = true.
Proof.
  intros (x&y&z&P&Y0&X&Z0).
  destruct (F.extent _ _ _ _ P) as [H A].
  pose proof (A 1%Z 0%Z) as U. pose proof (A 0%Z 1%Z) as V.
  fold px in U. fold pz in V.
  unfold first,low. rewrite !andb_true_iff,!Z.leb_le.
  repeat split; apply le_IZR; lra.
Qed.
Lemma last_ok t : exit_leg t -> last t = true.
Proof.
  intros (x&y&z&X&T&q&P&Y0&[U [V D]]&Q&E).
  destruct (F.extent _ _ _ _ P) as [H A].
  pose proof (A 1%Z 0%Z) as G. pose proof (A 9%Z 8%Z) as K.
  fold px in G. fold diag in K.
  assert (I : real32 sx = -11132759/16777216) by reflexivity.
  assert (J0 : real32 cz = 12551360/16777216) by reflexivity.
  rewrite I,J0 in E.
  pose proof (B.axis (-1) 0 1 _ _ _ ltac:(lra) ltac:(lra) E).
  pose proof (B.axis 9 8 (121/10) _ _ _ ltac:(lra) ltac:(lra) E).
  pose proof (B.axis (-9) (-8) (121/10) _ _ _ ltac:(lra) ltac:(lra) E).
  unfold last,low. rewrite !andb_true_iff,!Z.leb_le.
  repeat split; apply le_IZR; lra.
Qed.

Definition routes d tab := forall i t a l u h,
  J.wall d tab i t a -> mouth t -> J.wall d tab l u h -> exit_leg u ->
  ~W.sequence [a;h] 0 (-7554) /\
  forall j s b k w c, J.wall d tab j s b ->
    (exists x y z, EarlyGround.projected s x y z /\ y <= 0) ->
    J.wall d tab k w c -> ~W.sequence [a;b;c;h] 0 (-7554).
Lemma routes_ok d tab : scan d tab -> routes d tab.
Proof.
  intros L i t a l u h A U D V.
  destruct (blocked_ok d tab L i t a l u h A (mouth_ok t U) D (last_ok u V)) as [B2 B4].
  split; [exact B2|]. intros j s b k w c M (x&y&z&P&Y0) K.
  refine (B4 _ _ _ _ _ _ M _ K).
  unfold low. apply Z.leb_le. apply le_IZR.
  pose proof (proj1 (F.extent _ _ _ _ P)). lra.
Qed.

(** The unique algebraic answer points the wrong way at both ends.
    Error is measured from Mario to the projected triangle, so it also
    pays for the contact radius and any intermediate corrections. *)
Definition misses d := forall t u,
  face d 1135 = Some t -> face d 1194 = Some u ->
  (forall x y z Z0 q, EarlyGround.projected t x y z ->
    3800 <= Z0 -> 0 <= q -> 7561 <= Z0-q*real32 back_z-z) /\
  (forall x y z X Z0 q, EarlyGround.projected u x y z ->
    goal X Z0 -> 0 <= q -> 990 <= Z0-(z-q*real32 cz)).
Lemma misses_ok d atan tab : mesh d atan tab -> misses d.
Proof.
  intros [_ [L [R _]]] t u H K.
  rewrite L in H. rewrite R in K. inversion H; inversion K; subst.
  assert (I : real32 back_z = -10705436/536870912) by reflexivity.
  assert (J0 : real32 cz = 12551360/16777216) by reflexivity.
  split.
  - intros x y z Z0 q P Z1 Q.
    pose proof (proj2 (F.extent _ _ _ _ P) 0%Z 1%Z) as A.
    change (-4473 <= 0*x+1*z <= -3761) in A. rewrite I. lra.
  - intros x y z X Z0 q P [_ [Z1 _]] Q.
    pose proof (proj2 (F.extent _ _ _ _ P) 0%Z 1%Z) as A.
    change (-6820 <= 0*x+1*z <= -6723) in A. rewrite J0. lra.
Qed.

Local Open Scope Z_scope.
(** A longer join with the known 1044,1186,1041 suffix. Even an
    unrestricted third wall cannot bridge the two yaw sets from zero. *)
Definition tail := [16984;-16058;18756].
Definition six d tab :=
  disjoint (ends (pool d tab first) (pool d tab low))
           (map (fun c => Y.query (c::tail) (-7554)) (W.headings d tab)) = true /\
  map (EastTurn.yaw d tab) [1044;1049;1185;1186;1041;1045;1037;1042] =
     map (@Some Z) [16984;16984;-16058;-16058;18756;18756;23664;23664] /\
  forallb (fun c => 182 <=? J.gap [] (7757::(-24245)::c::tail) 0 (-7554))
    (W.headings d tab) = true.
Lemma six_jp : six EarlyGround.jp W.jp_atan.
Proof. vm_compute; repeat split; reflexivity. Qed.
Lemma six_us : six EarlyGround.us W.us_atan.
Proof. vm_compute; repeat split; reflexivity. Qed.

Definition longer d tab :=
  (forall i t a j s b k w c,
    J.wall d tab i t a -> mouth t -> J.wall d tab j s b -> low s = true ->
    J.wall d tab k w c -> ~W.sequence (a::b::c::tail) 0 (-7554)) /\
  (forall k w c r, J.wall d tab k w c ->
    Y.mixed (7757::(-24245)::c::tail) 0 (-7554) r -> 182 <= r).
Lemma longer_ok d tab : six d tab -> longer d tab.
Proof.
  intros [L [_ Q]]. split.
  - intros i t a j s b k w c A P B0 U C M.
    assert (S : Y.signed_yaw 0) by (unfold Y.signed_yaw;lia).
    assert (R : Y.signed_yaw (-7554)) by (unfold Y.signed_yaw;lia).
    destruct (proj1 (J.join_ok [a;b] (c::tail) _ _ S R) M) as [m [H K]].
    apply (no_match _ _ m L).
    + unfold ends. apply in_flat_map. exists a. split.
      * exact (contains _ _ _ _ _ _ A (mouth_ok t P)).
      * apply in_map_iff. exists b. exact (conj H (contains _ _ _ _ _ _ B0 U)).
    + apply in_map_iff. exists c. exact (conj K (J.angle _ _ _ _ _ C)).
  - intros k w c r A M. rewrite forallb_forall in Q.
    specialize (Q c (J.angle _ _ _ _ _ A)). apply Z.leb_le in Q.
    exact (Z.le_trans _ _ _ Q (J.steering_ok [] (7757::(-24245)::c::tail) _ _ _ M)).
Qed.
Definition alternative :=
  W.forward (7757::(-24245)::23664::tail) 182 = Some (-7554) /\
  W.forward [7757;-24245;23664] 182 = Some (-19922) /\
  Y.query tail (-7554) = Some (-19922) /\
  Y.query [-16058;18756] (-7554) = Some (-11646) /\
  forall h, Y.signed_yaw h ->
    (W.sequence tail h (-7554) <-> h = -19922) /\
    (W.sequence (7757::(-24245)::23664::tail) h (-7554) <-> h = 182).
Lemma alternative_ok : alternative.
Proof.
  split; [vm_compute;reflexivity|]. split; [vm_compute;reflexivity|].
  split; [vm_compute;reflexivity|]. split; [vm_compute;reflexivity|].
  intros h H. assert (R : Y.signed_yaw (-7554)) by (unfold Y.signed_yaw;lia).
  rewrite (Y.any_target tail h _ H R),
    (Y.any_target (7757::(-24245)::23664::tail) h _ H R).
  vm_compute. repeat split; congruence.
Qed.

Definition boundary :=
  six EarlyGround.jp W.jp_atan /\ six EarlyGround.us W.us_atan /\
  longer EarlyGround.jp W.jp_atan /\ longer EarlyGround.us W.us_atan /\ alternative /\
  W.both /\ EastTurn.JP.code = true /\ EastTurn.US.code = true /\
  SecondTurn.guards = true /\ YawControl.JP.code = true /\ YawControl.US.code = true /\
  mesh EarlyGround.jp W.jp_atan T11Facing.jp /\
  mesh EarlyGround.us W.us_atan T11Facing.us /\
  inverse /\ misses EarlyGround.jp /\ misses EarlyGround.us /\
  routes EarlyGround.jp W.jp_atan /\ routes EarlyGround.us W.us_atan.
Theorem checked : boundary.
Proof.
  split; [exact six_jp|]. split; [exact six_us|].
  split; [exact (longer_ok _ _ six_jp)|]. split; [exact (longer_ok _ _ six_us)|].
  split; [exact alternative_ok|].
  destruct EastTurn.checked as [A [D _]].
  destruct YawControl.checked as [F0 [G _]].
  split; [exact W.both_checked|]. split; [exact A|]. split; [exact D|].
  split; [vm_compute; reflexivity|]. split; [exact F0|]. split; [exact G|].
  split; [exact jp|]. split; [exact us|]. split; [exact inverse_ok|].
  split; [exact (misses_ok _ _ _ jp)|]. split; [exact (misses_ok _ _ _ us)|].
  exact (conj (routes_ok _ _ scan_jp) (routes_ok _ _ scan_us)).
Qed.
End Even758.
Theorem even758_checked : Even758.boundary.
Proof. exact Even758.checked. Qed.

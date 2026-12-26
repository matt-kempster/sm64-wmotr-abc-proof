(** The last turn of a westbound approach to the recorded 1509 window.
    No prescribed wall order, outgoing yaw on 1184, or reflection formula.
    A turn away from a wall, or a coast outside the two displacement
    bounds, needs a different argument. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From PSS.Proofs Require Import Mesh EarlyGround Brake868 InsideRail Transport1042 WallOrders.
Import ListNotations PSSMesh.
Module Return1509.
Module B := Brake868.
Module E := EarlyGround.
Module W := WallOrders.
Module T := Transport1042.
Local Open Scope Z_scope.

Definition axis u v p := u * B.px p + v * B.z p.
Definition separate (t : triangle) :=
  (0 <? B.low B.y t) ||
  (B.high (axis 1 (-1)) t <? 6649) ||
  (B.high (axis 1 3) t <? -16299) ||
  (27183 <=? B.low (axis 5 (-3)) t) ||
  (39213 <=? B.low (axis 24 1) t).
Definition scan d := forallb (fun p => separate (snd p)) (W.walls d).
Definition here : triangle :=
 ((220,-2405,-6820),(220,-2303,-6820),(-533,-2446,-6600)).
Definition east : triangle :=
 ((2085,-2231,-5586),(2085,-2129,-5586),(1683,-2170,-6267)).
Definition mesh d := scan d = true /\ face d 1184 = Some here /\
  face d 1189 = Some east /\ In (1189,east) (W.walls d).

Lemma tagged d : face d 1189 = Some east -> In (1189,east) (W.walls d).
Proof.
  intro H. apply in_flat_map. exists 1189. split.
  - apply in_or_app. left. apply in_map_iff. exists 506%nat.
    split; [reflexivity|apply in_seq; lia].
  - unfold W.entry. rewrite H. left. reflexivity.
Qed.
Lemma jp_mesh : mesh InsideRail.jp.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  assert (H : face InsideRail.jp 1189 = Some east) by (vm_compute; reflexivity).
  split; [exact H|now apply tagged].
Qed.
Lemma us_mesh : mesh InsideRail.us.
Proof.
  split.
  - destruct W.both_checked as [_ [_ [H _]]]. unfold scan. rewrite <- H. exact (proj1 jp_mesh).
  - split; [vm_compute; reflexivity|].
    assert (H : face InsideRail.us 1189 = Some east) by (vm_compute; reflexivity).
    split; [exact H|now apply tagged].
Qed.

Local Open Scope R_scope.
Definition near t x z := exists u y v,
  E.projected t u y v /\ y <= 0 /\ B.length_at_most (x-u) (z-v) 120.
Definition window x z := 1212 <= x <= 1232 /\ -5677 <= z <= -5657.
Definition coast x z X Z0 := (X-x)-(Z0-z) <= 50 /\ (X-x)+3*(Z0-z) <= 100.
Definition turn d x z X Z0 :=
  window X Z0 /\ coast x z X Z0 /\
  exists tag t, In (tag,t) (W.walls d) /\ near t x z.

Lemma extent t x y z : E.projected t x y z ->
  IZR (B.low B.y t) <= y /\
  forall a b, IZR (B.low (axis a b) t) <= IZR a*x + IZR b*z <= IZR (B.high (axis a b) t).
Proof.
  intros (r&s&h&Rr&S&H&L&X&Y&Zs).
  split.
  - rewrite <- Y. exact (proj1 (B.linear_bounds B.y t r s h Rr S H L)).
  - intros a b. rewrite <- X, <- Zs.
    replace (IZR a * E.mix (fun p => fst (fst p)) t r s h + IZR b * E.mix E.pz t r s h)
      with (B.value (axis a b) t r s h).
    + apply B.linear_bounds; assumption.
    + destruct t as [[p q] u]. unfold B.value,E.mix,axis,B.px,B.z.
      rewrite !plus_IZR,!mult_IZR. ring.
Qed.

Lemma far d x z X Z0 : mesh d -> turn d x z X Z0 -> 36330 <= 24*x+z.
Proof.
  intros [M _] [[U V] [[C D] (tag&t&I&u&y&v&P&Y&L)]].
  unfold scan in M. apply (proj1 (forallb_forall _ _) M) in I.
  cbn [snd] in I. unfold separate in I.
  rewrite !orb_true_iff, !Z.ltb_lt, !Z.leb_le in I.
  destruct (extent _ _ _ _ P) as [J G].
  assert (K : -15919 <= x+3*z) by lra.
  destruct I as [[[[A|A]|A]|A]|A].
  - apply IZR_lt in A. lra.
  - apply IZR_lt in A. specialize (G 1%Z (-1)%Z).
    pose proof (B.axis 1 (-1) (170/120) _ _ _ ltac:(lra) ltac:(lra) L). lra.
  - apply IZR_lt in A. specialize (G 1%Z 3%Z).
    pose proof (B.axis 1 3 (380/120) _ _ _ ltac:(lra) ltac:(lra) L). lra.
  - apply IZR_le in A. specialize (G 5%Z (-3)%Z).
    pose proof (B.axis (-5) 3 (700/120) _ _ _ ltac:(lra) ltac:(lra) L). lra.
  - apply IZR_le in A. specialize (G 24%Z 1%Z).
    pose proof (B.axis (-24) (-1) (2883/120) _ _ _ ltac:(lra) ltac:(lra) L). lra.
Qed.

(** The leg budgets can include all intervening bends and pushes. *)
Definition legs a b x z X Z0 l := exists p q,
  B.length_at_most (x-a) (z-b) p /\ B.length_at_most (X-x) (Z0-z) q /\ p+q <= l.
Lemma distance d a b x z X Z0 l :
  mesh d -> turn d x z X Z0 -> legs a b x z X Z0 l ->
  36330 - (12*a+5*b) - (12*X-4*Z0) <= 13*l.
Proof.
  intros M H (p&q&P&Q&S). pose proof (far _ _ _ _ _ M H).
  pose proof (B.axis 12 5 13 _ _ _ ltac:(lra) ltac:(lra) P).
  pose proof (B.axis (-12) 4 13 _ _ _ ltac:(lra) ltac:(lra) Q). lra.
Qed.

Definition result d := forall a b x z X Z0 l,
  turn d x z X Z0 -> legs a b x z X Z0 l ->
  (near here a b -> 2210 < l /\
    forall v s e, T.steps v s l e -> v <= 321 -> e <= 170 -> s <= 315) /\
  (83 <= a <= 103 -> -6741 <= b <= -6721 -> 2400 < l /\
    forall v s e, T.steps v s l e -> v <= 321 -> e <= 170 -> s <= 314).
Lemma cost d : mesh d -> result d.
Proof.
  intros M a b x z X Z0 l H L. pose proof (distance _ _ _ _ _ _ _ _ M H L).
  destruct H as [[U V] _]. split.
  - intros (u&y&w&P&Y&Q).
    destruct (extent _ _ _ _ P) as [_ G]. specialize (G 12%Z 5%Z).
    change (IZR (B.high (axis 12 5) here)) with (-31460) in G.
    pose proof (B.axis 12 5 13 _ _ _ ltac:(lra) ltac:(lra) Q).
    assert (F : 2210 < l) by lra. split; [exact F|].
    intros v s e R S E0. apply Rnot_lt_le. intro J.
    pose proof (T.at_most _ _ _ _ 5%Z 321 R S ltac:(lra) ltac:(lra)). lra.
  - intros A D. assert (F : 2400 < l) by lra. split; [exact F|].
    intros v s e R S E0. apply Rnot_lt_le. intro J.
    pose proof (T.at_most _ _ _ _ 6%Z 321 R S ltac:(lra) ltac:(lra)). lra.
Qed.

(** Nonempty geometry. The two projected points use edges of 1184 and
    1189. No claim of a gameplay trajectory between these checkpoints. *)
Definition example d := near here 93 (-6730) /\
  turn d 1903 (-5795) 1222 (-5667) /\ legs 93 (-6730) 1903 (-5795) 1222 (-5667) 2800.
Lemma example_ok d : mesh d -> example d.
Proof.
  intros [_ [_ [_ I]]]. split.
  - exists (189/2), (-14471/6), (-20350/3). split.
    + exists (5/6), 0, (1/6). cbn [E.mix here E.py E.pz fst snd]. repeat split; lra.
    + unfold B.length_at_most. repeat split; lra.
  - split.
    + split; [unfold window; lra|]. split; [unfold coast; lra|].
      exists 1189%Z, east. split; [exact I|].
      exists 1951, (-6632/3), (-5813). split.
      * exists (2/3), 0, (1/3). cbn [E.mix east E.py E.pz fst snd]. repeat split; lra.
      * unfold B.length_at_most. repeat split; lra.
    + exists 2100,700. unfold B.length_at_most. repeat split; lra.
Qed.
Definition boundary := mesh InsideRail.jp /\ mesh InsideRail.us /\
  example InsideRail.jp /\ example InsideRail.us /\ result InsideRail.jp /\ result InsideRail.us.
Theorem checked : boundary.
Proof.
  split; [exact jp_mesh|]. split; [exact us_mesh|].
  split; [exact (example_ok _ jp_mesh)|]. split; [exact (example_ok _ us_mesh)|].
  exact (conj (cost _ jp_mesh) (cost _ us_mesh)).
Qed.
End Return1509.

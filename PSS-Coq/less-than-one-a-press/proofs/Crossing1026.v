(** Five ordinary grounded movements after the turn on 1184. Coordinates
    are integer samples of X and Z. Movement, contact padding and both
    endpoint boxes are explicit hypotheses, not facts about arbitrary runs.
    The turn test and yaw extraction are those of WallOrders. *)
From Coq Require Import List Bool ZArith Lia.
From PSS.Proofs Require Import Mesh InsideRail EastTurn SecondTurn LipTurns WallOrders.
Import ListNotations PSSMesh EastTurn SecondTurn WallOrders.
Module Crossing1026.
Local Open Scope Z_scope.

Definition rails d table :=
  map (yaw d table) [1201;1022;1026;1184;1196;1193;1194] =
  map (@Some Z) [13925;-24858;-24858;2963;2963;-1297;-1297].

(** The first range includes both JP finish bins. The second is the
    half-turn alternative to the -14032 through -14017 bin alone. *)
Definition misses r := ~ (-14032 <= r <= -13985) /\ ~ (18736 <= r <= 18751).
Definition directions :=
  forward [13925;-24858;2963] 9448 = Some 8508 /\
  (forall a, 18402 <= a <= 19311 ->
    (passes (-24858) a <-> a <= 18832)) /\
  (forall n a b, (n = 2963 \/ n = -1297) -> turns n a b -> misses b).

Lemma directions_checked : directions.
Proof.
  split; [vm_compute; reflexivity|]. split.
  - intros a A. unfold passes.
    destruct (short_spec (-24858-a)) as [B [k K]].
    assert (k=1) by lia. lia.
  - intros n a b N H. pose proof (LipTurns.outgoing n a b H).
    unfold misses. destruct N; subst n; lia.
Qed.

(** The post-update point lies within the wall's padded XZ rectangle.
    Multiple pushes can violate this assumption. The theorem imposes
    no floor, speed, Y, sign or wall-order restriction beyond these tests. *)
Definition contact x z (t:triangle) :=
  let '((a,_,b),(c,_,e),(f,_,g)) := t in
  Z.min a (Z.min c f)-120 <= x <= Z.max a (Z.max c f)+120 /\
  Z.min b (Z.min e g)-120 <= z <= Z.max b (Z.max e g)+120.

Definition change d table x z i o :=
  o=i \/ exists tag t n, In (tag,t) (walls d) /\ contact x z t /\
    surface_yaw table t = Some n /\ turns n i o.

Fixpoint path d table (k:nat) x z i r : Prop :=
  match k with
  | O => Z.abs (x-1222) <= 10 /\ Z.abs (z+5667) <= 10 /\ r=i
  | S j => exists u v h,
      Z.abs (u-x) <= 425 /\ Z.abs (v-z) <= 425 /\
      change d table u v i h /\ path d table j u v h r
  end.

Lemma target d table k x z i r : path d table k x z i r ->
  Z.abs (x-1222) <= 425 * Z.of_nat k+10 /\
  Z.abs (z+5667) <= 425 * Z.of_nat k+10.
Proof.
  revert x z i. induction k as [|k IH]; intros x z i H.
  - cbn [path] in H. change (425 * Z.of_nat 0+10) with 10. tauto.
  - destruct H as (u&v&h&X&Zs&_&P).
    specialize (IH u v h P). rewrite Nat2Z.inj_succ. lia.
Qed.

(** Candidate sets use both travel budgets. j is the number of movements
    still available after the contact. No representative headings are sampled. *)
Definition candidate (j:nat) (t:triangle) :=
  let '((a,_,b),(c,_,e),(f,_,g)) := t in
  let from := 425 * (5-Z.of_nat j)+130 in
  let rem := 425 * Z.of_nat j+130 in
  (Z.min a (Z.min c f) <=? Z.min (93+from) (1222+rem)) &&
  (Z.max (93-from) (1222-rem) <=? Z.max a (Z.max c f)) &&
  (Z.min b (Z.min e g) <=? Z.min (-6731+from) (-5667+rem)) &&
  (Z.max (-6731-from) (-5667-rem) <=? Z.max b (Z.max e g)).

Definition choices d table j := nodup Z.eq_dec
  (map (fun p => match surface_yaw table (snd p) with Some n => n | None => 0 end)
    (filter (fun p => candidate j (snd p)) (walls d))).

Lemma included d table j tag t n x z :
  In (tag,t) (walls d) -> contact x z t -> surface_yaw table t = Some n ->
  Z.abs (x-93) <= 425*(5-Z.of_nat j)+10 ->
  Z.abs (z+6731) <= 425*(5-Z.of_nat j)+10 ->
  Z.abs (x-1222) <= 425*Z.of_nat j+10 ->
  Z.abs (z+5667) <= 425*Z.of_nat j+10 ->
  In n (choices d table j).
Proof.
  intros T C Y X Zs U V. unfold choices. apply nodup_In, in_map_iff.
  exists (tag,t). split; [cbn [snd]; now rewrite Y|].
  apply filter_In. split; [exact T|]. cbn [snd].
  destruct t as [[[[a y] b] [[c w] e]] [[f l] g]].
  unfold contact in C. unfold candidate.
  rewrite !andb_true_iff, !Z.leb_le.
  repeat rewrite Z.min_glb_iff. repeat rewrite Z.max_lub_iff. lia.
Qed.

Fixpoint check (ns:nat -> list Z) (k:nat) h : bool :=
  match k with
  | O => ((h <? -14032) || (-13985 <? h)) && ((h <? 18736) || (18751 <? h))
  | S j => check ns j h &&
      forallb (fun n => if accepted n h then check ns j (bounce n h) else true) (ns j)
  end.

Definition cached d table :=
  let ns := map (choices d table) (seq 0 5) in
  fun j => nth j ns [].

Lemma cached_ok d table j : (j<5)%nat -> cached d table j = choices d table j.
Proof.
  destruct j as [|[|[|[|[|j]]]]]; intro H; try reflexivity; lia.
Qed.

Lemma sound d table k x z i r :
  (k<=5)%nat -> check (cached d table) k i = true ->
  Z.abs (x-93) <= 425*(5-Z.of_nat k)+10 ->
  Z.abs (z+6731) <= 425*(5-Z.of_nat k)+10 ->
  path d table k x z i r -> misses r.
Proof.
  revert x z i. induction k as [|j IH]; intros x z i K H X Zs P.
  - destruct P as [_ [_ E]]. cbn [check] in H.
    rewrite andb_true_iff, !orb_true_iff, !Z.ltb_lt in H. unfold misses. lia.
  - destruct P as (u&v&h&U&V&A&Q). rewrite Nat2Z.inj_succ in X,Zs.
    assert (B : Z.abs (u-93) <= 425*(5-Z.of_nat j)+10) by lia.
    assert (D : Z.abs (v+6731) <= 425*(5-Z.of_nat j)+10) by lia.
    apply (IH u v h); [lia| |exact B|exact D|exact Q].
    cbn [check] in H. apply andb_true_iff in H as [S F].
    destruct A as [->|(tag&t&n&T&C&Y&G&E)]; [exact S|].
    destruct (target _ _ _ _ _ _ _ Q) as [L R].
    pose proof (included _ _ _ _ _ _ _ _ T C Y B D L R) as N.
    rewrite cached_ok in F by lia.
    apply (proj1 (forallb_forall _ _) F) in N.
    rewrite (proj2 (guard n i) G), E in N. exact N.
Qed.

Definition crossing d table :=
  rails d table /\
  forall x z r, Z.abs (x-93) <= 10 -> Z.abs (z+6731) <= 10 ->
    path d table 5 x z 8508 r -> misses r.

Lemma crossing_ok d table :
  rails d table -> check (cached d table) 5 8508 = true -> crossing d table.
Proof.
  intros A H. split; [exact A|].
  intros x z r X Zs P. exact (sound d table 5 x z 8508 r ltac:(lia) H X Zs P).
Qed.

(** Integer samples of the unmodified run witness satisfiability.
    This arithmetic witness does not certify the controller replay. *)
Lemma coast d table : path d table 5 93 (-6730) 8508 8508.
Proof.
  exists 320, (-6517), 8508. split; [lia|]. split; [lia|]. split; [left; reflexivity|].
  exists 546, (-6304), 8508. split; [lia|]. split; [lia|]. split; [left; reflexivity|].
  exists 769, (-6092), 8508. split; [lia|]. split; [lia|]. split; [left; reflexivity|].
  exists 995, (-5880), 8508. split; [lia|]. split; [lia|]. split; [left; reflexivity|].
  exists 1221, (-5667), 8508. split; [lia|]. split; [lia|]. split; [left; reflexivity|].
  cbn [path]. lia.
Qed.

Definition boundary := directions /\ path InsideRail.jp jp_atan 5 93 (-6730) 8508 8508 /\
  crossing InsideRail.jp jp_atan /\ crossing InsideRail.us us_atan.

Theorem checked : boundary.
Proof.
  split; [exact directions_checked|].
  split; [apply coast|].
  assert (J : check (cached InsideRail.jp jp_atan) 5 8508 = true)
    by (vm_compute; reflexivity).
  split; apply crossing_ok.
  - vm_compute; reflexivity.
  - exact J.
  - vm_compute; reflexivity.
  - destruct both_checked as [_ [_ [W T]]].
    unfold cached, choices. rewrite <- W, <- T. exact J.
Qed.
End Crossing1026.

Theorem crossing1026_checked : Crossing1026.boundary.
Proof. exact Crossing1026.checked. Qed.

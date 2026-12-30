(** Vertical obstruction before the four-reset finishes. Only the rebound
    (not the landing or the later ground step) needs a sufficiently flat
    surface. Keep the actual height gained on the ground separate. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate EarlyGround Brake868
 SkipPinData SkipGround StaticGap Plane32 Headroom Relaunch
 Direct1597 Spent1541 ResetChain FourReturns.
Module FourRise.
Local Open Scope Z_scope.

Definition check t :=
 let l:=Brake868.low Brake868.y t in let h:=Brake868.high Brake868.y t in
 (h <=? -1812) || ((-1484 <=? l) && (h <=? -1479)) ||
 ((-1387 <=? l) && (h <=? -1387)) || (-1370 <=? l) ||
 negb (SkipPinData.high_enough t).
Definition mesh d := forallb (fun a=>match a with
 | Some t=>check t | _=>false end) (Relaunch.floors d)=true.
Lemma meshes : mesh EarlyGround.jp /\ mesh EarlyGround.us.
Proof. split;vm_compute;reflexivity. Qed.

(** dist is in quarters, sum in eighths. Either the lift is
    small or the preceding drop already offsets it. *)
Definition test j m :=
 let l:=Spent1541.sum j m in let d:=Direct1597.dist (4*j-3) in
 ((l<=?192) || (l-2*d<=? -272)) &&
 ((l<=?672) || (l-2*d<=? -1176)) &&
 ((l<=?64) || (60<=?d)).
Lemma table : ResetChain.gain_test test=true.
Proof. vm_compute. reflexivity. Qed.
Definition limits j k m :=
 let l:=Spent1541.sum j m in let d:=Direct1597.dist k in
 (l<=192 \/ l-2*d<= -272) /\
 (l<=672 \/ l-2*d<= -1176) /\
 (l<=64 \/ 60<=d).
Lemma short j k m : 1<=j -> 4*j-3<=k -> (m<=64)%nat -> limits j k m.
Proof.
 intros J K T.
 pose proof (ResetChain.from_gain test (Z.min j 19) m table ltac:(lia) T) as F.
 unfold test in F. rewrite !andb_true_iff,!orb_true_iff,!Z.leb_le in F.
 assert (U:forall r, Spent1541.sum j r=Spent1541.sum (Z.min j 19) r).
 { intro r. induction r as [|r H];[reflexivity|].
   cbn [Spent1541.sum]. rewrite H. unfold Spent1541.vel,Spent1541.lift.
   replace (Z.min 75 (4*j)) with (Z.min 75 (4*Z.min j 19)) by lia. reflexivity. }
 pose proof (Spent1541.mono (4*Z.min j 19-3) k ltac:(lia)).
 unfold limits. rewrite U. lia.
Qed.
Lemma all_times j k m : 1<=j -> 4*j-3<=k -> limits j k m.
Proof.
 intros J K. induction m as [|m IH].
 - apply short;lia.
 - destruct (Nat.leb_spec0 64 m) as [L|L];[|apply short;lia].
   assert (P:16<=Z.of_nat m/4) by (apply Z.div_le_lower_bound;lia).
   unfold limits in *. cbn [Spent1541.sum]. unfold Spent1541.vel,Spent1541.lift. lia.
Qed.

Local Open Scope R_scope.
Definition flat d b := exists i t x z, Relaunch.site d i t x z /\
 SkipPinData.high_enough t=true /\ b=Headroom.height t x z.
Definition bands b := real32 b<= -1811.875 \/
 -1484.125<=real32 b<= -1478.875 \/ -1387.125<=real32 b<= -1386.875 \/
 -1370.125<=real32 b.
Lemma locate d b : Plane32.all_faces d -> mesh d -> flat d b -> bands b.
Proof.
 intros A C (i&t&x&z&F&H&->).
 destruct (Relaunch.project _ _ _ _ _ A F) as (y&Y&_&_&B).
 destruct (SkipGround.project _ _ _ _ Y) as [_ [T _]]. unfold SkipGround.spans in T.
 unfold mesh in C. rewrite forallb_forall in C.
 specialize (C _ (StaticGap.member _ _ _ _ (proj1 F))).
 change (check t=true) in C. unfold check in C. rewrite H in C.
 rewrite !orb_true_iff,!andb_true_iff,!Z.leb_le in C.
 unfold bands. destruct C as [[[[E|[E G]]|[E G]]|E]|E];try discriminate;
  apply IZR_le in E;try apply IZR_le in G; lra.
Qed.

(** The pre-snap descent and optional rebound use the same quarter
    models as ResetChain. Grant both snaps the full 80 units each.
    a is the height at landing, before the grounded update. *)
Definition landing d s a := exists j k h,
 (1<=j /\ 4*j-3<=k<=4*j /\ k<=2048)%Z /\ Direct1597.ordinary s k h /\
 (real32 a<=real32 h+80 \/ exists b m w, flat d b /\ real32 b<=real32 h+80 /\
 (Z.of_nat m<=2048)%Z /\ Spent1541.arc j b m w /\ real32 a<=real32 w+80).
Definition envelope s a := a<=s+81 \/ exists b,
 bands b /\ real32 b<=s+81 /\
 (a<=real32 b+105 \/ a<=s+128) /\
 (a<=real32 b+165 \/ a<=s+15) /\
 (a<=real32 b+89 \/ real32 b<=s+66).
Lemma flight d s a : Plane32.all_faces d -> mesh d -> landing d s a ->
 envelope (real32 s) (real32 a).
Proof.
 intros P M (j&k&h&[J [[K _] Q]]&D&A).
 destruct (Direct1597.height _ _ _ D) as [R V].
 pose proof (Spent1541.mono 0 k ltac:(lia)) as B.
 change (0<=Direct1597.dist k)%Z in B. apply IZR_le in B,Q.
 destruct A as [A|(b&m&w&F&H&N&C&W)];[left;lra|right].
 exists b. split;[exact (locate _ _ P M F)|]. split;[lra|].
 pose proof (Spent1541.height _ _ _ _ C). apply IZR_le in N.
 destruct (all_times j k m J K) as [L [O U]].
 split;[destruct L as [L|L];apply IZR_le in L;try rewrite minus_IZR,mult_IZR in L;lra|].
 split;[destruct O as [O|O];apply IZR_le in O;try rewrite minus_IZR,mult_IZR in O;lra|].
 destruct U as [U|U];apply IZR_le in U;lra.
Qed.

Lemma first s a : s<= -1828.66 -> envelope s a -> a<= -1700.66.
Proof.
 intros S [A|(b&B&Q&U&_)];[lra|]. unfold bands in B. lra.
Qed.
Lemma middle s a r : -1673.66<=r<= -1565.66 -> s<=r -> envelope s a -> a<=r+81.
Proof.
 intros R S [A|(b&B&Q&_&U&_)];[lra|]. unfold bands in B. lra.
Qed.
Lemma last s a : s<= -1457.66 -> envelope s a -> a<= -1297.875.
Proof.
 intros S [A|(b&B&Q&_&U&W)];[lra|]. unfold bands in B. lra.
Qed.
Definition necessary d := forall s a b c e f g h u j n y,
 real32 s<= -1828.66 ->
 landing d s a -> landing d b c -> landing d e f -> landing d g h ->
 FourReturns.target u j n y ->
 27<real32 b-real32 a \/ 27<real32 e-real32 c \/
 27<real32 g-real32 f \/ 27<real32 u-real32 h.
Lemma enforce d : Plane32.all_faces d -> mesh d -> necessary d.
Proof.
 intros P M s a b c e f g h u j n y S A B C D T.
 assert (L: -1268.375<=real32 u) by
   (unfold FourReturns.target, FourReturns.band in T;
    destruct T as [[E _]|[[E _]|[[E _]|[[E _]|[E _]]]]]; lra).
 pose proof (first _ _ S (flight _ _ _ P M A)) as X.
 destruct (Rlt_dec 27 (real32 b-real32 a));[tauto|right].
 pose proof (middle (real32 b) _ (-1673.66) ltac:(lra) ltac:(lra)
   (flight _ _ _ P M B)) as Y.
 destruct (Rlt_dec 27 (real32 e-real32 c));[tauto|right].
 pose proof (middle (real32 e) _ (-1565.66) ltac:(lra) ltac:(lra)
   (flight _ _ _ P M C)) as Z0.
 destruct (Rlt_dec 27 (real32 g-real32 f));[tauto|right].
 pose proof (last (real32 g) _ ltac:(lra) (flight _ _ _ P M D)). lra.
Qed.
Definition boundary := necessary EarlyGround.jp /\ necessary EarlyGround.us.
Theorem checked : boundary.
Proof.
 destruct Plane32.checked as [J U]. destruct meshes as [A B].
 split;[exact (enforce _ J A)|exact (enforce _ U B)].
Qed.
End FourRise.
Theorem four_rise_checked : FourRise.boundary.
Proof. exact FourRise.checked. Qed.

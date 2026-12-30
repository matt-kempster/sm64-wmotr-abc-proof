(** A large fall on the way down from 1412. The two points are on
    projected live static faces. The comparison includes a unit of height
    error at each end. Floor selection, the corrected quarter displacement,
    and reaching these states by controller are separate obligations. *)
From Coq Require Import Bool List ZArith Reals Lia Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Clight Cop Floats Integers.
From PSS.Proofs Require Import Mesh FloorWindow Source RailGate EarlyGround
  Brake868 SkipGround RoryThird NearFinish BoxStar.
Import PSSMesh PSSWindow.
Module ReturnDrop.
Module B := Brake868.
Module E := EarlyGround.
Module N := NearFinish.
Local Open Scope Z_scope.

(** Upper and lower bounds on the SAME affine combination of Y and Z.
    On the highest bends use the source height cap with the Z bound.
    The deck is the one exception to the upper bound above the stairs. *)
Definition row d n :=
 match B.decode d (Z.of_nat n) with
 | Some t =>
   (B.y (normal t)<=?0) || (B.high B.y t<=? -8191) ||
   (-3938 <? B.low B.y t) ||
   ((-840582 <=? B.low (SkipGround.plane 0 19 200) t) &&
    ((B.high B.y t<=? -4510) ||
     (B.high (SkipGround.plane 0 19 200) t<=? -831143) ||
     (B.high B.z t<=? -2292) ||
     ((-6741<=?B.low B.px t) && (B.high B.px t<=? -5973) &&
      (-4484<=?B.low B.y t) && (B.high B.y t<=? -4484) &&
      (5321<=?B.low B.z t) && (B.high B.z t<=?6089))) &&
    ((-4578<=?B.low B.y t) || (B.high B.y t<=? -4587) || (B.high B.z t<=?4067)))
 | None => false end.
Definition rows d := forallb (row d) (seq 0 1126).
Lemma maps : rows E.jp=true /\ rows E.us=true.
Proof. split;vm_compute;reflexivity. Qed.

Local Open Scope R_scope.
Definition deck x y z := -6741<=x<= -5973 /\ y= -4484 /\ 5321<=z<=6089.
Lemma band d : rows d=true -> forall x y z,
 RoryThird.live d x y z -> y<= -3938 ->
 -840582 <= 200*y+19*z /\
 (y<= -4510 \/ 200*y+19*z<= -831143 \/ deck x y z) /\
 (-4578<=y \/ y<= -4587 \/ z<=4067).
Proof.
 intros H x y z (i&t&I&T&U&P&L) D.
 destruct (SkipGround.project _ _ _ _ P) as [A [V [W M]]].
 specialize (M 0%Z 19%Z 200%Z). unfold SkipGround.spans in A,V,W,M.
 unfold rows in H. rewrite forallb_forall in H.
 specialize (H (Z.to_nat i) ltac:(apply in_seq;lia)).
 unfold row in H. rewrite Z2Nat.id in H by lia. rewrite T in H.
 rewrite !orb_true_iff,!andb_true_iff,!orb_true_iff,!andb_true_iff,!Z.leb_le,Z.ltb_lt in H.
 destruct H as [[[H|H]|H]|[[H F] K]]; [lia|apply IZR_le in H;lra|apply IZR_lt in H;lra|].
 split;[apply IZR_le in H;lra|]. split.
 - destruct F as [[[F|F]|F]|[[[[[F G] J] Q] R] S]].
   + left. apply IZR_le in F. lra.
   + right;left. apply IZR_le in F. lra.
   + right;left. apply IZR_le in F. lra.
   + right;right. apply IZR_le in F,G,J,Q,R,S. unfold deck. lra.
 - destruct K as [[K|K]|K];apply IZR_le in K;lra.
Qed.

(** Any possible long drop must start on the flat deck. If it ends on
    the low ramp instead of the room floor, it goes backwards by at least
    1254. In either case the new floor is far from the entire pickup disk.
    Allow a unit on each axis for truncation of the lookup coordinates. *)
Definition side x y z X Y Z0 :=
 deck x y z /\ (Y= -4587 \/ Z0<=4067) /\
 forall a b u v, -1<=X-a<=1 -> -1<=Z0-b<=1 ->
 BoxStar.radius_test u v -> N.gap a b u v.
Definition descent d := forall x y z X Y Z0,
 RoryThird.live d x y z -> RoryThird.live d X Y Z0 ->
 y<= -3938 -> Z0-z<=500 ->
 200*(y-Y)<=18939 \/ side x y z X Y Z0.
Lemma classify d : rows d=true -> N.room d=true -> descent d.
Proof.
 intros H R0 x y z X Y Z0 A D S T.
 destruct (Rle_dec (200*(y-Y)) 18939); [left;assumption|right].
 destruct (band d H x y z A S) as [_ [K _]].
 destruct (band d H X Y Z0 D ltac:(lra)) as [M [_ L]].
 destruct (N.room_geometry d R0 _ _ _ D) as [W [_ G]].
 destruct K as [K|[K|K]]; [lra|lra|].
 split;[exact K|]. unfold deck in K.
 destruct L as [L|[L|L]];[lra| |].
 - split;[left;lra|]. intros a b u v Q F P.
   apply (G ltac:(lra) a b u (-4424) v Q F).
   apply BoxStar.exact_target. unfold BoxStar.target,BoxStar.low. split;[exact P|lra].
 - split;[right;assumption|]. intros a b u v Q F P.
   pose proof (proj1 (proj2 (BoxStar.outer_ok _ _ P))). unfold N.gap. lra.
Qed.

(** Use the binary32 comparison in the two ground-quarter functions.
    This implication does not assert that the ceiling check succeeds. *)
Definition gate d := forall x y z X Y Z0 old floor,
 RoryThird.live d x y z -> RoryThird.live d X Y Z0 ->
 y<= -3938 -> Z0-z<=500 ->
 finite32 old -> finite32 floor -> -8192<=real32 floor<=8192 ->
 real32 old<=y+1 -> Y-1<=real32 floor ->
 Float32.cmp Cgt old (Float32.add floor (single_int 100))=true ->
 side x y z X Y Z0.
Local Transparent Float32.cmp Float32.compare.
Lemma limit d : descent d -> gate d.
Proof.
 intros H x y z X Y Z0 old floor A D S T O F B0 V W Q.
 destruct (H _ _ _ _ _ _ A D S T) as [U|U];[|exact U].
 destruct (exact_int 100 ltac:(lia)) as [J C]. pose proof huge_size.
 destruct (add_small floor (single_int 100) 1 F C ltac:(lia) ltac:(lra)) as [Fa [Ra _]].
 assert (L : real32 old <= real32 (Float32.add floor (single_int 100))).
 { rewrite Ra. rewrite <- (rn_repr old) at 1. apply rn_le. lra. }
 exfalso. unfold Float32.cmp, Float32.compare, real32 in *.
 rewrite Bcompare_correct in Q by assumption.
 destruct Rcompare eqn:Cmp;try discriminate. apply Rcompare_Gt_inv in Cmp. lra.
Qed.

(** Could a grounded step transfer to the charging rails? Separate the
    source and destination triangles by a plane that pays for a net
    120 units in either direction on each axis. The last two options
    in the screen reject disjoint Z intervals. *)
Local Open Scope Z_scope.
Import ListNotations.
Definition targets : list (Z*Z) :=
 [(981,80880);(982,80880);(1131,82200);(1133,82200)].
Definition directions : list (Z*Z) :=
 [(27,111);(50,151);(50,156);(0,111);(0,147);(0,176);(-25,140);(-11,70);(0,70)].
Definition rail_pair t u k :=
 if (B.high B.px t+120 <? B.low B.px u) || (B.high B.px u+120 <? B.low B.px t) ||
    (B.high B.z t+120 <? B.low B.z u) || (B.high B.z u+120 <? B.low B.z t)
 then true
 else existsb (fun ij =>
  let '(i,j) := ij in
  let p := SkipGround.plane i j 1000 in
  B.high p t + 120*(Z.abs i + Z.abs j) + k <=? B.low p u) directions.
Definition rail_table d :=
 forallb (fun ik => let '(id,k) := ik in
   match face d id with
   | Some u => forallb (fun n => match B.decode d (Z.of_nat n) with
      | Some t => (B.y (normal t)<=?0) || (B.high B.y t<=? -8191) ||
         (-3938 <? B.low B.y t) || rail_pair t u k
      | None => false end) (seq 0 1126)
   | None => false end) targets.
Lemma rail_maps : rail_table E.jp=true /\ rail_table E.us=true.
Proof. split;vm_compute;reflexivity. Qed.

Local Open Scope R_scope.
Lemma axis i x u : -120<=u-x<=120 -> IZR i*(u-x)<=120*IZR (Z.abs i).
Proof.
 intro H. destruct (Z.abs_spec i) as [[A B0]|[A B0]];
 rewrite B0; [apply IZR_le in A|rewrite opp_IZR;apply IZR_lt in A];nra.
Qed.
Definition rails d := forall id k u x y z X Y Z0,
 In (id,k) targets -> face d id=Some u ->
 RoryThird.live d x y z -> y<= -3938 -> E.projected u X Y Z0 ->
 -120<=X-x<=120 -> -120<=Z0-z<=120 ->
 IZR k<=1000*(Y-y) /\ y+80<Y.
Lemma charge d : rail_table d=true -> rails d.
Proof.
 intros H id k u x y z X Y Z0 R U (a&t&I&T&O&P&L) S Q D F.
 assert (K:80000<IZR k).
 { unfold targets in R. cbn [In] in R.
   destruct R as [R|[R|[R|[R|[]]]]];inversion R;subst;lra. }
 assert (M:IZR k<=1000*(Y-y));[|split;lra].
 destruct (SkipGround.project _ _ _ _ P) as [A [C [G J]]].
 destruct (SkipGround.project _ _ _ _ Q) as [V [_ [W N0]]].
 unfold SkipGround.spans in A,C,G,J,V,W,N0.
 unfold rail_table in H. rewrite forallb_forall in H.
 specialize (H (id,k) R). cbv beta iota zeta in H. rewrite U in H.
 rewrite forallb_forall in H. specialize (H (Z.to_nat a) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id,T,!orb_true_iff,!Z.leb_le,Z.ltb_lt in H by lia.
 destruct H as [[[H|H]|H]|H];[lia|apply IZR_le in H;lra|apply IZR_lt in H;lra|].
 unfold rail_pair in H. destruct (_ || _)%bool eqn:B0.
 - rewrite !orb_true_iff,!Z.ltb_lt in B0.
   destruct B0 as [[[B0|B0]|B0]|B0];apply IZR_lt in B0;rewrite plus_IZR in B0;lra.
 - apply existsb_exists in H as [[i j] [_ H]]. apply Z.leb_le in H.
   apply IZR_le in H. rewrite !plus_IZR,!mult_IZR,!plus_IZR in H.
   specialize (J i j 1000%Z). specialize (N0 i j 1000%Z).
   pose proof (axis i _ _ D) as T1. pose proof (axis j _ _ F) as T2.
   clear - J N0 T1 T2 H. nra.
Qed.

Definition boundary :=
 E.drop_guards=true /\ descent E.jp /\ descent E.us /\ gate E.jp /\ gate E.us /\
 B.sources=true /\ rails E.jp /\ rails E.us.
Theorem checked : boundary.
Proof.
 destruct N.terrain as [_ [_ [P Q]]].
 pose proof (classify _ (proj1 maps) P) as J.
 pose proof (classify _ (proj2 maps) Q) as U.
 split;[exact E.drop_guards_ok|]. split;[exact J|]. split;[exact U|].
 split;[exact (limit _ J)|]. split;[exact (limit _ U)|].
 exact (conj (proj1 B.threshold_ok) (conj (charge _ (proj1 rail_maps))
   (charge _ (proj2 rail_maps)))).
Qed.
End ReturnDrop.
Theorem return_drop_checked : ReturnDrop.boundary.
Proof. exact ReturnDrop.checked. Qed.

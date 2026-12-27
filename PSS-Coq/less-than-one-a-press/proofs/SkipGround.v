(** Can a grounded return to the region of 1476 fall off again?
    A support-to-support result. Does not assume the game always selects
    two ordinary static supports, or that its grounded action is preserved. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From PSS.Proofs Require Import Mesh EarlyGround Brake868 SkipPinData SkipPin.
Import ListNotations PSSMesh.

Module SkipGround.
Import SkipPinData.
Local Open Scope Z_scope.

(** File lines 1404..1518 in the first group start at triangle 721.
    A separating direction uses integer coefficients for X, Z and Y. *)
Definition plane i j k p := i*B.px p+j*B.z p+k*B.y p.
Definition normals : list (Z*Z*Z) :=
 [(-3,0,10);(-1,4,24);(-4,-3,24);(-1,1,6);(-2,-1,8);(-1,-2,20);
  (-1,2,8);(0,1,10);(-1,0,5);(-4,1,2);(0,1,5)].
Definition separates a b (ijk : Z*Z*Z) :=
 let '(i,j,k) := ijk in
 (0 <=? k) && (B.high (plane i j k) a + 200*(Z.abs i+Z.abs j)
               <? B.low (plane i j k) b + 98*k).
Definition apart a b :=
 if (B.high B.y a - B.low B.y b <? 98) ||
 (B.high B.px a + 200 <? B.low B.px b) ||
 (B.high B.px b + 200 <? B.low B.px a) ||
 (B.high B.z a + 200 <? B.low B.z b) ||
 (B.high B.z b + 200 <? B.low B.z a)
 then true else existsb (separates a b) normals.
Definition origins d :=
 map (fun n => B.decode d (Z.of_nat n)) (seq 721 115).
Definition check d :=
 let src := origins d in
 forallb (fun n => match B.decode d (Z.of_nat n) with
 | Some b => (B.y (normal b) <=? 0) || (B.high B.y b <=? -8191) ||
    forallb (fun o => match o with Some a => apart a b | _ => false end) src
 | None => false end) (seq 0 1126).

Lemma check_jp : check E.jp = true. Proof. vm_compute. reflexivity. Qed.
Lemma check_us : check E.us = true. Proof. vm_compute. reflexivity. Qed.

Local Open Scope R_scope.
Definition spans f t x := IZR (B.low f t) <= x <= IZR (B.high f t).
Lemma project t x y z : E.projected t x y z ->
 spans B.px t x /\ spans B.y t y /\ spans B.z t z /\
 (forall i j k, spans (plane i j k) t (IZR i*x+IZR j*z+IZR k*y)).
Proof.
 intros (a&b&c&A&D&G&S&H&J&L).
 change (B.value B.px t a b c=x) in H.
 change (B.value B.y t a b c=y) in J.
 change (B.value B.z t a b c=z) in L.
 assert (R:forall i j k, B.value (plane i j k) t a b c=IZR i*x+IZR j*z+IZR k*y).
 { intros. rewrite <- L,<- H,<- J. destruct t as [[p q] r].
   unfold B.value,E.mix,plane. rewrite !plus_IZR,!mult_IZR. ring. }
 unfold spans. split; [rewrite <- H;apply B.linear_bounds;assumption|].
 split; [rewrite <- J;apply B.linear_bounds;assumption|].
 split; [rewrite <- L;apply B.linear_bounds;assumption|].
 intros. rewrite <- R. apply B.linear_bounds;assumption.
Qed.

Lemma horizontal i x u : -200<=u-x<=200 -> IZR i*(u-x)<=200*IZR (Z.abs i).
Proof.
 intros H. destruct (Z.abs_spec i) as [[A B0]|[A B0]];
 rewrite B0; [apply IZR_le in A|rewrite opp_IZR;apply IZR_lt in A]; nra.
Qed.

Definition result d := forall i j a b x y z u v w,
 (721<=i<836)%Z -> B.decode d i=Some a -> E.projected a x y z ->
 SkipPin.support d j b u v w ->
 -200<=u-x<=200 -> -200<=w-z<=200 -> y-v < 98.

Lemma sound d : check d=true -> result d.
Proof.
 intros H i j a b x y z u v w I A P (J&T&N&Q&V) X Z0.
 pose proof (project _ _ _ _ P) as F1. pose proof (project _ _ _ _ Q) as F2.
 unfold spans in F1,F2.
 unfold check in H. rewrite forallb_forall in H.
 specialize (H (Z.to_nat j) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id,T,!orb_true_iff,!Z.leb_le in H by lia.
 destruct H as [[H|H]|H]; [lia|apply IZR_le in H;lra|].
 rewrite forallb_forall in H. specialize (H (Some a)).
 assert (L:In (Some a) (origins d)).
 { unfold origins. apply in_map_iff. exists (Z.to_nat i).
   rewrite Z2Nat.id by lia. split; [exact A|apply in_seq;lia]. }
 specialize (H L). change (apart a b = true) in H.
 unfold apart in H. destruct (_ || _)%bool eqn:C.
 - rewrite !orb_true_iff,!Z.ltb_lt in C.
   destruct C as [[[[C|C]|C]|C]|C]; apply IZR_lt in C;
    rewrite ?plus_IZR,?minus_IZR in C; lra.
 - apply existsb_exists in H as [[[r s] k] [_ H]].
   unfold separates in H. rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in H.
   destruct H as [K H]. apply IZR_le in K. apply IZR_lt in H.
   rewrite !plus_IZR,!mult_IZR,!plus_IZR in H.
   destruct F1 as [_ [_ [_ L1]]]. destruct F2 as [_ [_ [_ L2]]].
   specialize (L1 r s k). specialize (L2 r s k).
   pose proof (horizontal r _ _ X) as R. pose proof (horizontal s _ _ Z0) as S.
   clear - R S H K L1 L2. nra.
Qed.

(** Application with an error budget for the two engine heights.
    At most two units combined cannot turn a strict <98 drop into >100. *)
Definition engine d := forall i j a b x y z u v w old new,
 (721<=i<836)%Z -> B.decode d i=Some a -> E.projected a x y z ->
 SkipPin.support d j b u v w ->
 -200<=u-x<=200 -> -200<=w-z<=200 ->
 old-y+(v-new)<=2 -> old<=new+100.
Lemma transfer d : result d -> engine d.
Proof.
 intros H i j a b x y z u v w old new I A P S X Z0 T.
 pose proof (H _ _ _ _ _ _ _ _ _ _ I A P S X Z0). lra.
Qed.
Definition boundary := result E.jp /\ result E.us /\ engine E.jp /\ engine E.us.
Theorem checked : boundary.
Proof.
 pose proof (sound _ check_jp) as J. pose proof (sound _ check_us) as U.
 exact (conj J (conj U (conj (transfer _ J) (transfer _ U)))).
Qed.
End SkipGround.

Theorem skip_ground_checked : SkipGround.boundary.
Proof. exact SkipGround.checked. Qed.

(** East bend, from the controller's second reflection on 1067.
    Either of the two floor accelerations can occur on every poll.
    Recompute the height from the truncated query on either plane. *)
From Coq Require Import List Bool ZArith Reals Lia Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate EarlyGround FrontData
  Plane32 FloorWindow Headroom ClimbBarrier ClimbLimit ClimbRoute
  CrestMotion CrestReturn.
Import PSSMesh ListNotations CrestMotion ClimbRoute.
Module EastRange.
Module C := CrestReturn.
Local Open Scope Z_scope.
Definition release : box :=
 ((-5872300,-5872150),(-2615300,-2615000),(-1190,-1125),(-3839,-3800)).
Fixpoint tubes (n:nat) : list box :=
 match n with O=>[release] | S i=>
 flat_map (fun c=>[CrestMotion.next false c;CrestMotion.next true c]) (tubes i) end.
Definition good n (c:box) :=
 let '(i,j,p,q):=c in
 (-5882000 <? fst i) && (snd i <=? -5872000) &&
 (-2621000 <? fst j) && (snd j <=? -2613000) &&
 ((snd i <=? -5875000) || (-2620000 <? fst j)) &&
 (negb (Nat.eqb n 4) || (100 <=? fst q)).
Lemma ranges n c : (n<=4)%nat -> In c (tubes n) -> good n c=true.
Proof.
 assert (H:forallb (fun k=>forallb (good k) (tubes k)) (seq 0 5)=true)
   by (vm_compute;reflexivity).
 intros A B. rewrite forallb_forall in H.
 specialize (H n ltac:(apply in_seq;lia)). rewrite forallb_forall in H. auto.
Qed.

Local Transparent Float32.of_bits.
Definition check k i j :=
 let h:=Headroom.height (C.floor k) i j in
 ((-5875 <? i) && (j =? -2620)) ||
 (ClimbBarrier.finite h && negb (Float32.cmp Cgt h crest)).
Definition grid k := forallb (fun a=>forallb (fun b=>
 check k (Z.of_nat a-5881) (Z.of_nat b-2620)) (seq 0 8)) (seq 0 10).
Lemma checked_cells k : grid k=true.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma cell_ok k i j : -5881<=i<= -5872 -> -2620<=j<= -2613 ->
 check k i j=true.
Proof.
 intros X Z0. pose proof (checked_cells k) as H. unfold grid in H.
 rewrite forallb_forall in H. specialize (H (Z.to_nat (i+5881)) ltac:(apply in_seq;lia)).
 rewrite forallb_forall in H. specialize (H (Z.to_nat (j+2620)) ltac:(apply in_seq;lia)).
 replace (Z.of_nat (Z.to_nat (i+5881))-5881) with i in H by lia.
 replace (Z.of_nat (Z.to_nat (j+2620))-2620) with j in H by lia. exact H.
Qed.

Local Open Scope R_scope.
Lemma height k i j : (-5881<=i<= -5872)%Z -> (-2620<=j<= -2613)%Z ->
 (i<= -5875 \/ -2620<j)%Z ->
 real32 (Headroom.height (C.floor k) i j)<=real32 crest.
Proof.
 intros I J H. pose proof (cell_ok k _ _ I J) as L.
 unfold check in L. cbv zeta in L.
 rewrite orb_true_iff,!andb_true_iff,Z.ltb_lt,Z.eqb_eq,negb_true_iff in L.
 destruct L as [L|[F C0]];[lia|].
 assert (V:finite32 crest) by (vm_compute;reflexivity).
 destruct (Rle_dec (real32 (Headroom.height (C.floor k) i j)) (real32 crest));[assumption|].
 pose proof (Headroom.gt _ _ F V ltac:(lra)). congruence.
Qed.
Definition fits c a := inside c (x a) (z a) (vx a) (vz a).
Inductive run : nat -> sample -> Prop :=
 | ready a : fits release a -> run O a
 | advance k n a b : run n a -> C.poll k a b -> run (S n) b.
Lemma enclosed n a : run n a -> exists c, In c (tubes n) /\ fits c a.
Proof.
 intro H0. induction H0 as [a R|k n a b H0 [c [I IH]] P].
 - exists release. split;[left;reflexivity|exact R].
 - exists (CrestMotion.next k c). split.
   + cbn [tubes]. apply in_flat_map. exists c. split;[exact I|].
     destruct k;cbn;auto.
   + pose proof (C.forces k) as L0.
     destruct k; unfold C.poll in P;
     destruct P as [V [X Z0]]; destruct (controls _ _ _ _ _ V) as (t&r&f&Q);
     exact (CrestMotion.bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ IH L0 Q X Z0).
Qed.
Definition bound := forall n a i j, run n a -> (n<=4)%nat -> C.cell a i j ->
 (forall k, real32 (Headroom.height (C.floor k) i j)<=real32 crest) /\
 ((n=4)%nat -> 1/10<=vz a).
Lemma ceiling : bound.
Proof.
 intros n a i j H K [X Z0]. destruct (enclosed _ _ H) as [c [I A]].
 pose proof (ranges _ _ K I) as R. destruct c as [[[l m] p] q].
 unfold good in R. rewrite !andb_true_iff,!orb_true_iff,!Z.ltb_lt,!Z.leb_le in R.
 destruct R as [[[[[L M] U] V] W] Q].
 apply IZR_lt in L,U. apply IZR_le in M,V. unfold fits,inside,has in A.
 assert (D:forall l r:Z, IZR l-1<IZR r -> (l<=r)%Z).
 { intros l0 r0 B. destruct (Z_le_dec l0 r0);[assumption|].
   assert (F:(r0+1<=l0)%Z) by lia. apply IZR_le in F. rewrite plus_IZR in F. lra. }
 split.
 - intro k. apply height;[split;apply D;lra|split;apply D;lra|].
   destruct W as [W|W].
   + left. apply IZR_le in W. apply D. lra.
   + right. apply IZR_lt in W. apply lt_IZR. lra.
 - intro E;subst n. destruct Q as [Q|Q];[discriminate|apply IZR_le in Q;lra].
Qed.
Definition boundary :=
 C.data EarlyGround.jp ClimbBarrier.aj ClimbBarrier.dj /\
 C.data EarlyGround.us ClimbBarrier.au ClimbBarrier.du /\
 real32 crest= -16142319/4096 /\ bound.
Theorem checked : boundary.
Proof. exact (conj (proj1 C.maps) (conj (proj2 C.maps) (conj eq_refl ceiling))). Qed.
End EastRange.
Theorem east_range_checked : EastRange.boundary.
Proof. exact EastRange.checked. Qed.

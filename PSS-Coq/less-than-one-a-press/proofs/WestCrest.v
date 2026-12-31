(** First four updates after the final 1130 reflection. A family of
    ordinary slides on 1406, including both controller arrivals. This
    does not assert that every legal movement stays in this family. *)
From Coq Require Import List Bool ZArith Reals Lia Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate EarlyGround FrontData
  ChargeLimit Plane32 FloorWindow Headroom ClimbBarrier ClimbLimit ClimbRoute
  CrestMotion CrestReturn.
Import PSSMesh ListNotations CrestMotion ClimbRoute.
Module WestCrest.
Local Open Scope Z_scope.

Definition road : triangle :=
 ((-6439,-3913,-2723),(-6841,-3890,-2797),(-6460,-4034,-1778)).
Definition gx := word 1051271210.
Definition gz := word 1067677588.
Definition peak := word 3312725746.
Definition data d arc dirs :=
 face d 1406=Some road /\ ClimbBarrier.push arc dirs road=Some (gx,gz) /\
 Headroom.height road (-6793) (-2678)=peak.
Lemma maps : data EarlyGround.jp ClimbBarrier.aj ClimbBarrier.dj /\
 data EarlyGround.us ClimbBarrier.au ClimbBarrier.du.
Proof.
 split;unfold data;split;[vm_compute;reflexivity| |vm_compute;reflexivity|];
 split;[apply CrestReturn.same_ok|apply ChargeLimit.bits_eq|
        apply CrestReturn.same_ok|apply ChargeLimit.bits_eq];vm_compute;reflexivity.
Qed.

(** Positions and speeds in millionths. Multipliers still use thousandths.
    Split the first two steering ranges to retain the link between the
    lateral push now and the available uphill speed on the next update. *)
Definition release : box :=
 ((-6794420000,-6794340000),(-2674536000,-2672000000),
  (141000,153361),(-3997600,-3997000)).
Definition choices n : list iv :=
 match n with
 | O => [(-51,-40);(-40,-30);(-30,-20);(-20,-10);(-10,0);
          (0,10);(10,20);(20,30);(30,40);(40,51)]
 | S O => [(-51,0);(0,51)]
 | _ => [(-51,51)] end.
Definition move i k := inc i (inc (mul (991,992) k) (-1000,1000)).
Definition step (c:box) (t:iv) : box :=
 let '(i,j,a,b):=c in
 let u:=inc a (mul b t) in let v:=inc b (neg (mul u t)) in
 let adjust y g:=mul (inc (mul y (998,1002)) g) (950,1001) in
 let A:=adjust u (329323,331324) in
 let B:=adjust v (1276086,1278087) in
 (move i A,move j B,A,B).
Fixpoint tubes (n:nat) : list box :=
 match n with O=>[release]
 | S i=>flat_map (fun c=>map (step c) (choices i)) (tubes i) end.
Definition range (n:nat) (c:box) :=
 let '(i,j,a,b):=c in
 (-6795000000 <? fst i) && (snd i <=? -6789000000) &&
 (-2679000000 <? fst j) && (snd j <=? -2673000000) &&
 ((-6794000000 <? fst i) || (-2678000000 <? fst j)) &&
 (250000 <=? fst a) && (negb (Nat.eqb n 4) || (885000 <=? fst b)).
Lemma ranges n c : (1<=n<=4)%nat -> In c (tubes n) -> range n c=true.
Proof.
 assert (K:forallb (fun m=>forallb (range m) (tubes m)) (seq 1 4)=true)
   by (vm_compute;reflexivity).
 intros N C. rewrite forallb_forall in K. specialize (K n ltac:(apply in_seq;lia)).
 rewrite forallb_forall in K. exact (K c C).
Qed.

Local Transparent Float32.of_bits.
Local Open Scope R_scope.
Definition encloses c a := inside c (1000*x a) (1000*z a) (1000*vx a) (1000*vz a).
Definition travel a v b := exists r e, 991/1000<=r<=992/1000 /\
 -1/1000<=e<=1/1000 /\ b=a+(r*v+e).
Lemma progress a v b i k :
 has i (1000*a) -> has k (1000*v) -> travel a v b -> has (move i k) (1000*b).
Proof.
 intros I V (r&e&R&E&B). rewrite B.
 replace (1000*(a+(r*v+e))) with (1000*a+(r*(1000*v)+1000*e)) by ring.
 apply add;[exact I|]. apply add;[apply product;[|exact V]|];unfold has;cbn [fst snd];lra.
Qed.
Lemma cover n t : -5001/100000<=t<=5001/100000 ->
 exists k, In k (choices n) /\ has k t.
Proof.
 intro T. destruct n as [|[|n]];cbn [choices].
 - destruct (Rle_dec (1000*t) (-40));
   [exists (-51,-40)%Z;split;[left;reflexivity|unfold has;cbn [fst snd];lra]|].
   destruct (Rle_dec (1000*t) (-30));
   [exists (-40,-30)%Z;split;[right;left;reflexivity|unfold has;cbn [fst snd];lra]|].
   destruct (Rle_dec (1000*t) (-20));
   [exists (-30,-20)%Z;split;[right;right;left;reflexivity|unfold has;cbn [fst snd];lra]|].
   destruct (Rle_dec (1000*t) (-10));
   [exists (-20,-10)%Z;split;[right;right;right;left;reflexivity|unfold has;cbn [fst snd];lra]|].
   destruct (Rle_dec (1000*t) (0));
   [exists (-10,0)%Z;split;[right;right;right;right;left;reflexivity|unfold has;cbn [fst snd];lra]|].
   destruct (Rle_dec (1000*t) (10));
   [exists (0,10)%Z;split;[right;right;right;right;right;left;reflexivity|unfold has;cbn [fst snd];lra]|].
   destruct (Rle_dec (1000*t) (20));
   [exists (10,20)%Z;split;[right;right;right;right;right;right;left;reflexivity|unfold has;cbn [fst snd];lra]|].
   destruct (Rle_dec (1000*t) (30));
   [exists (20,30)%Z;split;[right;right;right;right;right;right;right;left;reflexivity|unfold has;cbn [fst snd];lra]|].
   destruct (Rle_dec (1000*t) (40));
   [exists (30,40)%Z;split;[right;right;right;right;right;right;right;right;left;reflexivity|unfold has;cbn [fst snd];lra]|].
   exists (40,51)%Z;split;[right;right;right;right;right;right;right;right;right;left;reflexivity|unfold has;cbn [fst snd];lra].
 - destruct (Rle_dec t 0).
   + exists (-51,0)%Z. split;[left;reflexivity|unfold has;cbn [fst snd];lra].
   + exists (0,51)%Z. split;[right;left;reflexivity|unfold has;cbn [fst snd];lra].
 - exists (-51,51)%Z. split;[left;reflexivity|unfold has;cbn [fst snd];lra].
Qed.
Definition poll a b :=
 (exists t r f, ClimbLimit.update (vx a) (vz a) (real32 gx) (real32 gz)
                   t r f (vx b) (vz b)) /\
 travel (x a) (vx b) (x b) /\ travel (z a) (vz b) (z b).
Lemma transfer n a b c : encloses c a -> poll a b ->
 exists k, In k (choices n) /\ encloses (step c k) b.
Proof.
 destruct c as [[[i j] u] v].
 intros [A [B [U V]]] [(t&r&f&K&R&F&e&d&E&D&P&Q) [M N]].
 destruct (cover n t K) as [k [I T]]. exists k. split;[exact I|].
 assert (Y:has (998,1002)%Z r) by (unfold has;cbn [fst snd];lra).
 assert (L:has (950,1001)%Z f) by (unfold has;cbn [fst snd];lra).
 assert (XX:real32 gx=11083818/33554432) by reflexivity.
 assert (ZZ:real32 gz=10712980/8388608) by reflexivity.
 assert (G:has (329323,331324)%Z (1000*(real32 gx+e)))
    by (unfold has;cbn [fst snd];rewrite XX;lra).
 assert (H:has (1276086,1278087)%Z (1000*(real32 gz+d)))
    by (unfold has;cbn [fst snd];rewrite ZZ;lra).
 pose proof (add _ _ _ _ U (product _ _ _ _ V T)) as A1.
 pose proof (add _ _ _ _ V (negative _ _ (product _ _ _ _ A1 T))) as B1.
 pose proof (product _ _ _ _ (add _ _ _ _ (product _ _ _ _ A1 Y) G) L) as P1.
 pose proof (product _ _ _ _ (add _ _ _ _ (product _ _ _ _ B1 Y) H) L) as Q1.
 replace (((1000*vx a+1000*vz a*t)*r+1000*(real32 gx+e))*f)
    with (1000*vx b) in P1 by (rewrite P;ring).
 replace (((1000*vz a+-((1000*vx a+1000*vz a*t)*t))*r+1000*(real32 gz+d))*f)
    with (1000*vz b) in Q1 by (rewrite Q;ring).
 exact (conj (progress _ _ _ _ _ A P1 M) (conj (progress _ _ _ _ _ B Q1 N) (conj P1 Q1))).
Qed.
Inductive run : nat -> sample -> Prop :=
 | ready a : encloses release a -> run O a
 | advance n a b : run n a -> poll a b -> run (S n) b.
Lemma enclosed n a : run n a -> exists c, In c (tubes n) /\ encloses c a.
Proof.
 intro J. induction J as [a R|n a b J IH P].
 - exists release. split;[left;reflexivity|exact R].
 - destruct IH as [c [I T]]. destruct (transfer n a b c T P) as [k [K L]].
   exists (step c k). split;[|exact L]. cbn [tubes].
   apply in_flat_map. exists c. split;[exact I|apply in_map;exact K].
Qed.

Local Open Scope Z_scope.
Definition cells i j :=
 let h:=Headroom.height road i j in
 ((i =? -6794) && (j =? -2678)) ||
 (ClimbBarrier.finite h && negb (Float32.cmp Cgt h peak)).
Lemma grid i j : -6794<=i<= -6789 -> -2678<=j<= -2673 -> cells i j=true.
Proof.
 assert (G:forallb (fun a=>forallb (fun b=>
     cells (Z.of_nat a-6794) (Z.of_nat b-2678)) (seq 0 6)) (seq 0 6)=true)
   by (vm_compute;reflexivity).
 intros A B. rewrite forallb_forall in G.
 specialize (G (Z.to_nat (i+6794)) ltac:(apply in_seq;lia)).
 rewrite forallb_forall in G.
 specialize (G (Z.to_nat (j+2678)) ltac:(apply in_seq;lia)).
 replace (Z.of_nat (Z.to_nat (i+6794))-6794) with i in G by lia.
 replace (Z.of_nat (Z.to_nat (j+2678))-2678) with j in G by lia. exact G.
Qed.
Local Open Scope R_scope.
Lemma height i j : (-6794<=i<= -6789)%Z -> (-2678<=j<= -2673)%Z ->
 (i<> -6794 \/ j<> -2678)%Z ->
 real32 (Headroom.height road i j)<=real32 peak.
Proof.
 intros I J H. pose proof (grid i j I J) as L.
 unfold cells in L. cbv zeta in L.
 rewrite orb_true_iff,!andb_true_iff,!Z.eqb_eq,negb_true_iff in L.
 destruct L as [L|[F C]];[lia|].
 assert (V:finite32 peak) by (vm_compute;reflexivity).
 destruct (Rle_dec (real32 (Headroom.height road i j)) (real32 peak));[assumption|].
 pose proof (Headroom.gt _ _ F V ltac:(lra)). congruence.
Qed.
Definition bound := forall n a i j, run n a -> (1<=n<=4)%nat -> CrestReturn.cell a i j ->
 real32 (Headroom.height road i j)<=real32 peak /\
 1/4<=vx a /\ ((n=4)%nat -> 885/1000<=vz a).
Lemma ceiling : bound.
Proof.
 intros n a i j H K [X Z0]. destruct (enclosed _ _ H) as [c [I A]].
 pose proof (ranges _ _ K I) as R. destruct c as [[[l m] p] q].
 unfold range in R. rewrite !andb_true_iff,!orb_true_iff,!Z.ltb_lt,!Z.leb_le in R.
 destruct R as [[[[[[L M] U] V] W] P] Q].
 apply IZR_lt in L,U. apply IZR_le in M,V,P.
 unfold encloses,inside,has in A.
 assert (D:forall l r:Z, IZR l-1<IZR r -> (l<=r)%Z).
 { intros l0 r0 B. destruct (Z_le_dec l0 r0);[assumption|].
   assert (F:(r0+1<=l0)%Z) by lia. apply IZR_le in F. rewrite plus_IZR in F. lra. }
 split.
 - apply height;[split;apply D;lra|split;apply D;lra|].
   destruct W as [W|W];apply IZR_lt in W.
   + left. intro E;subst i;lra.
   + right. intro E;subst j;lra.
 - split;[lra|]. intro E;subst n. destruct Q as [Q|Q];[discriminate|apply IZR_le in Q;lra].
Qed.
Definition hit := at_road (real32 (word 3319026373)) (real32 (Headroom.height road (-6794) (-2674))) (real32 (word 3307677841))
 (real32 (word 1042090632)) (real32 (word 3229601745)).
Lemma release_ok : run O hit.
Proof.
 apply ready.
 change (inside release (1000*(-13914821/2048)) (1000*(-10954897/4096))
             (1000*(10291848/67108864)) (1000*(-16764881/4194304))).
 unfold release,inside,has. cbn [fst snd]. repeat split;lra.
Qed.
Definition boundary := data EarlyGround.jp ClimbBarrier.aj ClimbBarrier.dj /\
 data EarlyGround.us ClimbBarrier.au ClimbBarrier.du /\
 real32 peak= -16002802/4096 /\ run O hit /\ bound.
Theorem checked : boundary.
Proof. exact (conj (proj1 maps) (conj (proj2 maps) (conj eq_refl (conj release_ok ceiling)))). Qed.

End WestCrest.
Theorem west_crest_checked : WestCrest.boundary.
Proof. exact WestCrest.checked. Qed.

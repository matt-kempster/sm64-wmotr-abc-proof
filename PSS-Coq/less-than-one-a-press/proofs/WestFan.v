(** All 1043 outgoing trigonometry bins of a speed-four reflection at
    1130 whose unsigned incident slide yaw lies in 32483..49152.
    The contact geometry and ordinary motion remain explicit conditions. *)
From Coq Require Import List Bool ZArith Reals Lia Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate EarlyGround FrontData
  ChargeLimit Plane32 FloorWindow Headroom ClimbBarrier ClimbLimit ClimbRoute
  Oblique982 Uphill RoryCosine BendWest CrestMotion CrestReturn WestRhythm WestCrest WestRange.
Import PSSMesh ListNotations CrestMotion ClimbRoute.
Module WestFan.
Module W := WestCrest.
Module R0 := WestRange.
Local Open Scope Z_scope.
Definition intervals : list (iv*iv) := [
 ((109000,150000),(-3998525,-3997176));
 ((150000,190000),(-3997197,-3995474));
 ((190000,222000),(-3995495,-3993824));
 ((222000,255000),(-3993845,-3991853));
 ((255000,290000),(-3991874,-3989463));
 ((290000,330000),(-3989484,-3986354));
 ((330000,380000),(-3986375,-3981899));
 ((380000,440000),(-3981920,-3975716));
 ((440000,520000),(-3975737,-3966045));
 ((520000,640000),(-3966066,-3948458));
 ((640000,850000),(-3948479,-3908634));
 ((850000,1200000),(-3908655,-3815746));
 ((1200000,1700000),(-3815767,-3620763));
 ((1700000,2400000),(-3620784,-3199990));
 ((2400000,3500000),(-3200010,-1936481));
 ((3500000,4000000),(-1936502,230000))].
Definition releases := map (fun p=>R0.start (fst p) (snd p)) intervals.
Definition good dirs n :=
 match R0.vector dirs n with
 | Some (p,q) =>
   match Plane32.fixed35 p,Plane32.fixed35 q with
   | Some u,Some v => existsb (fun c=>R0.fits (snd (fst c)) u && R0.fits (snd c) v) releases
   | _,_=>false end
 | None=>false end.
Definition yaw_table dirs := forallb (good dirs) (seq 988 1043).
Lemma tables : yaw_table ClimbBarrier.dj=true /\ yaw_table ClimbBarrier.du=true.
Proof. split;vm_compute;reflexivity. Qed.
Fixpoint tubes (n:nat) : list box :=
 match n with O=>releases
 | S i=>flat_map (fun c=>map (R0.step c) (W.choices (R0.part i))) (tubes i) end.
Definition test (n:nat) (c:box) :=
 let '(i,j,a,b):=c in
 (-6795000000 <? fst i) && (snd i <=? -6774000000) &&
 (-2678999000 <=? fst j) && (snd j <=? -2656000000) &&
 ((-6794000000 <? fst i) || (-2678000000 <? fst j)) &&
 (210000 <=? fst a) && (negb (Nat.eqb n 4) || (842000 <=? fst b)).
Lemma ranges n c : (1<=n<=4)%nat -> In c (tubes n) -> test n c=true.
Proof.
 assert (K:forallb (fun m=>forallb (test m) (tubes m)) (seq 1 4)=true)
   by (vm_compute;reflexivity).
 intros N C. rewrite forallb_forall in K. specialize (K n ltac:(apply in_seq;lia)).
 rewrite forallb_forall in K. exact (K c C).
Qed.


Definition grid := forallb (fun a=>forallb (fun b=>
 W.cells (Z.of_nat a-6794) (Z.of_nat b-2678)) (seq 0 23)) (seq 0 21).
Lemma checked_grid : grid=true.
Proof. vm_compute;reflexivity. Qed.
Local Open Scope R_scope.
Definition seam arc dirs a b :=
 R0.support a R0.approach /\ 50950<=R0.distance a /\ R0.shift arc dirs a b /\
 R0.support b W.road /\ 50950<=R0.distance b<=51000 /\
 exists h p q, (32483<=h<=49152)%Z /\
 R0.vector dirs (RoryCosine.bin (64966-h))=Some (p,q) /\
 vx b=real32 p /\ vz b=real32 q.
Lemma release arc dirs a b : R0.slope arc dirs=true ->
 yaw_table dirs=true -> seam arc dirs a b ->
 exists c, In c releases /\ W.encloses c b.
Proof.
 intros S G (A&N&V&J&K&h&p&q&H&T&U&L).
 pose proof (R0.last a A N) as H0. pose proof (R0.first b J (proj2 K)) as H1.
 pose proof (R0.delta _ _ _ _ S V) as H2.
 set (n:=RoryCosine.bin (64966-h)) in *.
 assert (I:In n (seq 988 1043)).
 { apply in_seq. clear - H. unfold n,RoryCosine.bin.
   rewrite Z.mod_small by lia.
   assert (A:(988<=(64966-h)/16)%Z) by (apply Z.div_le_lower_bound;lia).
   assert (B:((64966-h)/16<2031)%Z) by (apply Z.div_lt_upper_bound;lia).
   lia. }
 unfold yaw_table in G. rewrite forallb_forall in G. specialize (G n I).
 unfold good in G. rewrite T in G.
 destruct (Plane32.fixed35 p) as [u|] eqn:X;[|discriminate G].
 destruct (Plane32.fixed35 q) as [v|] eqn:Z0;[|discriminate G].
 apply existsb_exists in G as [c [C E]]. apply andb_true_iff in E as [D F].
 pose proof (R0.fits_ok _ _ _ D X) as M. pose proof (R0.fits_ok _ _ _ F Z0) as Y.
 exists c. split;[exact C|]. unfold releases in C. apply in_map_iff in C.
 destruct C as [t [P _]]. subst c. unfold R0.start,W.encloses,inside. rewrite U,L.
 split;[|split;[|exact (conj M Y)]];clear - K H0 H1 H2;unfold R0.distance in K;
   unfold has;cbn [fst snd];lra.
Qed.
Inductive run arc dirs : nat -> sample -> Prop :=
 | ready a b : seam arc dirs a b -> run arc dirs O b
 | advance n a b : run arc dirs n a -> R0.poll a b -> run arc dirs (S n) b.
Lemma enclosed arc dirs n a : R0.slope arc dirs=true -> yaw_table dirs=true ->
 run arc dirs n a -> exists c, In c (tubes n) /\ W.encloses c a.
Proof.
 intros S G J. induction J as [a b R|n a b J IH P0].
 - exact (release _ _ _ _ S G R).
 - destruct IH as [c [I T]]. destruct (R0.transfer n a b c T P0) as [k [K L]].
   exists (R0.step c k). split;[|exact L]. cbn [tubes].
   apply in_flat_map. exists c. split;[exact I|apply in_map;exact K].
Qed.
Lemma height i j : (-6794<=i<= -6774)%Z -> (-2678<=j<= -2656)%Z ->
 (i<> -6794 \/ j<> -2678)%Z ->
 real32 (Headroom.height W.road i j)<=real32 W.peak.
Proof.
 intros I J H. pose proof checked_grid as G. unfold grid in G.
 rewrite forallb_forall in G. specialize (G (Z.to_nat (i+6794)) ltac:(apply in_seq;lia)).
 rewrite forallb_forall in G. specialize (G (Z.to_nat (j+2678)) ltac:(apply in_seq;lia)).
 replace (Z.of_nat (Z.to_nat (i+6794))-6794)%Z with i in G by lia.
 replace (Z.of_nat (Z.to_nat (j+2678))-2678)%Z with j in G by lia.
 unfold W.cells in G. cbv zeta in G.
 rewrite orb_true_iff,!andb_true_iff,!Z.eqb_eq,negb_true_iff in G.
 destruct G as [G|[F C]];[lia|].
 assert (V:finite32 W.peak) by (vm_compute;reflexivity).
 destruct (Rle_dec (real32 (Headroom.height W.road i j)) (real32 W.peak));[assumption|].
 pose proof (Headroom.gt _ _ F V ltac:(lra)). congruence.
Qed.

Definition bound arc dirs := forall n a i j, run arc dirs n a -> (1<=n<=4)%nat ->
 CrestReturn.cell a i j ->
 real32 (Headroom.height W.road i j)<=real32 W.peak /\ -2678999/1000<=z a /\
 21/100<=vx a /\ ((n=4)%nat -> 842/1000<=vz a).
Lemma ceiling arc dirs : R0.slope arc dirs=true -> yaw_table dirs=true -> bound arc dirs.
Proof.
 intros S G n a i j H K [X Z0]. destruct (enclosed _ _ _ _ S G H) as [c [I A]].
 pose proof (ranges _ _ K I) as R. destruct c as [[[l m] p] q].
 unfold test in R. rewrite !andb_true_iff,!orb_true_iff,!Z.ltb_lt,!Z.leb_le in R.
 destruct R as [[[[[[L M] U] V] Y] P0] Q].
 apply IZR_lt in L. apply IZR_le in U,M,V,P0.
 unfold W.encloses,inside,has in A.
 assert (E:forall l r:Z, IZR l-1<IZR r -> (l<=r)%Z).
 { intros l0 r0 C. destruct (Z_le_dec l0 r0);[assumption|].
   assert (F:(r0+1<=l0)%Z) by lia. apply IZR_le in F. rewrite plus_IZR in F. lra. }
 split.
 - apply height;[split;apply E;lra|split;apply E;lra|].
   destruct Y as [Y|Y];apply IZR_lt in Y.
   + left. intro F;subst i;lra.
   + right. intro F;subst j;lra.
 - split;[lra|]. split;[lra|]. intro F;subst n.
   destruct Q as [Q|Q];[discriminate|apply IZR_le in Q;lra].
Qed.
Definition boundary := WestRange.boundary /\ bound ClimbBarrier.aj ClimbBarrier.dj /\
 bound ClimbBarrier.au ClimbBarrier.du.
Theorem checked : boundary.
Proof.
 destruct R0.maps as [[_ [_ [A _]]] [_ [_ [B0 _]]]].
 exact (conj R0.checked (conj (ceiling _ _ A (proj1 tables)) (ceiling _ _ B0 (proj2 tables)))).
Qed.
End WestFan.
Theorem west_fan_checked : WestFan.boundary.
Proof. exact WestFan.checked. Qed.

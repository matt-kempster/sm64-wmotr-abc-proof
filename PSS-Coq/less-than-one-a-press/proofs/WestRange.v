(** From the last 1408 cell into 1406. Keep the loss coupled to
    steering. The window follows from the triangle lookup and wall
    distance hypotheses, independently of the duration of the climb. *)
From Coq Require Import List Bool ZArith Reals Lia Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate EarlyGround FrontData
  ChargeLimit Plane32 FloorWindow Headroom ClimbBarrier ClimbLimit ClimbRoute
  Oblique982 Uphill RoryCosine BendWest CrestMotion CrestReturn WestRhythm WestCrest.
Import PSSMesh ListNotations CrestMotion ClimbRoute.
Module WestRange.
Module W := WestCrest.
Local Open Scope Z_scope.

(** Millionths, as in WestCrest. Preserve the correlation between
    the two components of the speed-four reflection in three groups. *)
Definition start i j : box :=
 ((-6794500000,-6794300000),(-2674584000,-2672000000),i,j).
Definition releases := [
 start (109000,150000) (-3998600,-3993000);
 start (150000,190000) (-3997300,-3993000);
 start (190000,222000) (-3995600,-3993000)].
Definition fits i v := (fst i*Plane32.scale <=? 1000000*v) && (1000000*v <=? snd i*Plane32.scale).
Definition vector dirs n :=
 match nth_error dirs n with
 | Some (Init_float32 sx, Init_float32 cz) =>
    Some (Float32.mul Uphill.four sx, Float32.mul Uphill.four cz)
 | _ => None end.
Definition good dirs n :=
 match vector dirs n with
 | Some (p,q) =>
   match Plane32.fixed35 p,Plane32.fixed35 q with
   | Some u,Some v => existsb (fun c=>fits (snd (fst c)) u && fits (snd c) v) releases
   | _,_=>false end
 | None=>false end.
Definition approach := BendWest.t1408.
Definition wall : triangle :=
 ((-6841,-3890,-2797),(-6841,-3788,-2797),(-6869,-3931,-1778)).
Definition slope arc dirs :=
 match ClimbBarrier.push arc dirs approach with
 | Some (_,g)=>match Plane32.fixed35 g with
   | Some v=>1399*Plane32.scale <=? 1000*v
   | None=>false end
 | _=>false end.
Definition data d arc dirs :=
 face d 1130=Some wall /\ face d 1408=Some approach /\
 slope arc dirs=true /\ forallb (good dirs) (seq 2012 19)=true.
Lemma maps : data EarlyGround.jp ClimbBarrier.aj ClimbBarrier.dj /\ data EarlyGround.us ClimbBarrier.au ClimbBarrier.du.
Proof.
 unfold data. split; (split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;vm_compute;reflexivity]]).
Qed.

(** The rotation intervals are in thousandths. Divide the product twice
    for a loss factor in millionths. Round outwards both times. *)
Definition near_zero (k:iv) := Z.max 0 (Z.max (fst k) (-snd k)).
Definition loss k : iv := (950000,1000002 - 4*near_zero k*near_zero k).
Definition shrink (i:iv) : iv := (fst i/1000,-((-snd i)/1000)).
Definition step (c:box) (k:iv) : box :=
 let '(i,j,a,b):=c in
 let u:=inc a (mul b k) in let v:=inc b (neg (mul u k)) in
 let adjust y g:=shrink (mul (inc (mul y (998,1002)) g) (loss k)) in
 let A:=adjust u (329323,331324) in
 let C:=adjust v (1276086,1278087) in
 (W.move i A,W.move j C,A,C).
Definition part (n:nat) := if Nat.ltb n 2 then O else 2%nat.
Fixpoint tubes (n:nat) : list box :=
 match n with O=>releases
 | S i=>flat_map (fun c=>map (step c) (W.choices (part i))) (tubes i) end.
Definition test (n:nat) (c:box) :=
 let '(i,j,a,b):=c in
 (-6795000000 <? fst i) && (snd i <=? -6788000000) &&
 (-2678999000 <=? fst j) && (snd j <=? -2673000000) &&
 ((-6794000000 <? fst i) || (-2678000000 <? fst j)) &&
 (210000 <=? fst a) && (negb (Nat.eqb n 4) || (900000 <=? fst b)).
Lemma ranges n c : (1<=n<=4)%nat -> In c (tubes n) -> test n c=true.
Proof.
 assert (K:forallb (fun m=>forallb (test m) (tubes m)) (seq 1 4)=true)
   by (vm_compute;reflexivity).
 intros N C. rewrite forallb_forall in K. specialize (K n ltac:(apply in_seq;lia)).
 rewrite forallb_forall in K. exact (K c C).
Qed.

Local Open Scope R_scope.
Lemma fits_ok i a p : fits i a=true -> Plane32.fixed35 p=Some a -> has i (1000*real32 p).
Proof.
 unfold fits,Plane32.scale. rewrite andb_true_iff,!Z.leb_le. intros [L H] G.
 apply IZR_le in L,H. rewrite !mult_IZR in L,H.
 rewrite (proj2 (Plane32.fixed_value _ _ G)). unfold has,Plane32.den. lra.
Qed.
Lemma scaled i x : has i (1000*x) -> has (shrink i) x.
Proof.
 pose proof (scale (fst i)) as L. pose proof (scale (-snd i)) as H.
 apply IZR_le in L,H. rewrite mult_IZR in L,H. rewrite opp_IZR in H.
 unfold has,shrink. cbn [fst snd]. rewrite opp_IZR. lra.
Qed.
Lemma damp a x k f : has a x -> has (loss k) (1000*f) ->
 has (shrink (mul a (loss k))) (x*f).
Proof.
 intros A L. apply scaled. replace (1000*(x*f)) with (x*(1000*f)) by ring.
 exact (product _ _ _ _ A L).
Qed.
Lemma friction m s f t k : Oblique982.stick m s f ->
 t=real32 m*real32 s/20 -> has k t -> has (loss k) (1000*real32 (Oblique982.factor m f)).
Proof.
 intros S T K. pose proof (Oblique982.friction _ _ _ S) as F.
 destruct S as [_ [M _]].
 assert (B:0<=IZR (near_zero k) /\
           (IZR (near_zero k)<=1000*t \/ IZR (near_zero k)<= -1000*t)).
 { unfold near_zero. unfold has in K.
   destruct (Z.max_spec 0 (Z.max (fst k) (-snd k))) as [[U H]|[U H]];rewrite H.
   - apply IZR_lt in U.
     destruct (Z.max_spec (fst k) (-snd k)) as [[L J]|[L J]];rewrite J in U |- *;
     try rewrite opp_IZR in *;lra.
   - lra. }
 assert (Q: IZR (near_zero k)*IZR (near_zero k) <= 2500*(real32 s*real32 s)).
 { clear - B M T. set (a:=real32 m) in *. set (b:=real32 s) in *.
   set (h:=IZR (near_zero k)) in *.
   assert (V:h*h<=1000000*(t*t)) by (clear - B;destruct B as [L [U|U]];nra).
   assert (A:a*a*(b*b)<=1*(b*b)) by (clear - M;apply Rmult_le_compat_r;nra).
   rewrite T in V. lra. }
 unfold has,loss. cbn [fst snd]. rewrite minus_IZR,!mult_IZR. lra.
Qed.

(** 1019 and 28 come from the integer edge of 1130. The distance
    tolerance below is part of the hypotheses on the wall correction. *)
Definition distance a := 1019*(x a+6869)+28*(z a+1778).
Definition support a t := exists i j, CrestReturn.cell a i j /\ PSSWindow.passes i j t.
Definition shift arc dirs a b := exists gx gz v r f,
 ClimbBarrier.push arc dirs approach=Some (gx,gz) /\
 -4001/1000<=v /\ 0<=r<=992/1000 /\ 0<=f<=1000002/1000000 /\
 (v+real32 gz-1/1000)*f*r-1/1000<=z b-z a.
Definition contact dirs b := exists a p q,
 WestRhythm.range_a a /\ vector dirs (RoryCosine.bin (32198+a))=Some (p,q) /\
 vx b=real32 p /\ vz b=real32 q.
Definition seam arc dirs a b :=
 support a approach /\ 50950<=distance a /\ shift arc dirs a b /\
 support b W.road /\ 50950<=distance b<=51000 /\ contact dirs b.
Lemma last a : support a approach -> 50950<=distance a -> -2672<z a.
Proof.
 intros (i&j&[X Z0]&H) N.
 unfold PSSWindow.passes,PSSWindow.det,approach,BendWest.t1408 in H.
 assert (J:(1019*(i+6841)<=381*(j+2797))%Z) by lia.
 unfold distance in N. destruct (Z_le_dec (-2671) j) as [A|A].
 - apply IZR_le in A. lra.
 - assert (B:(j<= -2672)%Z) by lia. apply IZR_le in B.
   assert (C:(i<= -6795)%Z) by lia. apply IZR_le in C. lra.
Qed.
Lemma first b : support b W.road -> distance b<=51000 -> z b<= -2672.
Proof.
 intros (i&j&[X Z0]&H) N.
 unfold PSSWindow.passes,PSSWindow.det,W.road in H.
 assert (J:(381*(j+2797)<=1019*(i+6841))%Z) by lia.
 unfold distance in N. destruct (Z_le_dec j (-2672)) as [A|A].
 - apply IZR_le in A. lra.
 - assert (B:(-2671<=j)%Z) by lia. apply IZR_le in B.
   assert (C:(-6793<=i)%Z) by lia. apply IZR_le in C. lra.
Qed.
Lemma delta arc dirs a b : slope arc dirs=true -> shift arc dirs a b ->
 -2584/1000<=z b-z a.
Proof.
 intros S (gx&gz&v&r&f&P0&V&R&F&D).
 unfold slope in S. rewrite P0 in S. clear P0.
 destruct (Plane32.fixed35 gz) as [q|] eqn:Q;[|discriminate S].
 apply Z.leb_le,IZR_le in S. rewrite !mult_IZR in S. unfold Plane32.scale in S.
 rewrite (proj2 (Plane32.fixed_value _ _ Q)) in D. unfold Plane32.den in D.
 assert (K:-2603/1000 <= v+IZR q/34359738368-1/1000) by lra.
 assert (U:-260301/100000 <= (v+IZR q/34359738368-1/1000)*f) by nra.
 nra.
Qed.
Lemma release arc dirs a b : slope arc dirs=true ->
 forallb (good dirs) (seq 2012 19)=true ->
 seam arc dirs a b -> exists c, In c releases /\ W.encloses c b.
Proof.
 intros S G (A&N&V&J&K&h&p&q&H&T&U&L).
 pose proof (last a A N) as H0. pose proof (first b J (proj2 K)) as H1.
 pose proof (delta _ _ _ _ S V) as H2.
 set (n:=RoryCosine.bin (32198+h)) in *.
 assert (I:In n (seq 2012 19)).
 { apply in_seq. clear - H. unfold n,RoryCosine.bin. unfold WestRhythm.range_a in H.
   rewrite Z.mod_small by lia.
   assert (A:(2012<=(32198+h)/16)%Z) by (apply Z.div_le_lower_bound;lia).
   assert (B:((32198+h)/16<2031)%Z) by (apply Z.div_lt_upper_bound;lia).
   lia. }
 rewrite forallb_forall in G. specialize (G n I).
 unfold good in G. rewrite T in G.
 destruct (Plane32.fixed35 p) as [u|] eqn:X;[|discriminate G].
 destruct (Plane32.fixed35 q) as [v|] eqn:Z0;[|discriminate G].
 apply existsb_exists in G as [c [C E]]. apply andb_true_iff in E as [D F].
 pose proof (fits_ok _ _ _ D X) as M. pose proof (fits_ok _ _ _ F Z0) as Y.
 exists c. split;[exact C|]. destruct c as [[[i j] r] s].
 unfold W.encloses,inside. rewrite U,L.
 split;[|split;[|exact (conj M Y)]];clear - C K H0 H1 H2;unfold distance in K;
   cbn [releases In] in C;destruct C as [C|[C|[C|C]]];try contradiction;
   unfold start in C;inversion C;subst;unfold has;cbn [fst snd];lra.
Qed.

(** One uninterrupted ordinary update on 1406, with a common stick
    for lateral steering and the speed multiplier. *)
Definition poll a b :=
 (exists m s f r e d, Oblique982.stick m s f /\
  998/1000<=r<=1002/1000 /\ -1/1000<=e<=1/1000 /\ -1/1000<=d<=1/1000 /\
  let t:=real32 m*real32 s/20 in let u:=vx a+vz a*t in
  vx b=(u*r+real32 W.gx+e)*real32 (Oblique982.factor m f) /\
  vz b=((vz a-u*t)*r+real32 W.gz+d)*real32 (Oblique982.factor m f)) /\
 W.travel (x a) (vx b) (x b) /\ W.travel (z a) (vz b) (z b).
Local Transparent Float32.of_bits.
Lemma transfer n a b c : W.encloses c a -> poll a b ->
 exists k, In k (W.choices (part n)) /\ W.encloses (step c k) b.
Proof.
 destruct c as [[[i j] u] v].
 intros [A [B0 [U V]]] [(m&s&f&r&e&d&S&R&E&D&P0&Q0) [M N]].
 set (t:=real32 m*real32 s/20) in *.
 assert (K:-5001/100000<=t<=5001/100000).
 { destruct S as [_ [L [_ [_ H]]]]. unfold ChargeLimit.squares in H.
   assert (-10001/10000<=real32 s<=10001/10000) by nra. unfold t. nra. }
 destruct (W.cover (part n) t K) as [k [I T]]. exists k. split;[exact I|].
 pose proof (friction _ _ _ _ _ S eq_refl T) as L.
 assert (Y:has (998,1002)%Z r) by (unfold has;cbn [fst snd];lra).
 assert (XX:real32 W.gx=11083818/33554432) by reflexivity.
 assert (ZZ:real32 W.gz=10712980/8388608) by reflexivity.
 assert (G:has (329323,331324)%Z (1000*(real32 W.gx+e)))
    by (unfold has;cbn [fst snd];rewrite XX;lra).
 assert (H:has (1276086,1278087)%Z (1000*(real32 W.gz+d)))
    by (unfold has;cbn [fst snd];rewrite ZZ;lra).
 pose proof (add _ _ _ _ U (product _ _ _ _ V T)) as A1.
 pose proof (add _ _ _ _ V (negative _ _ (product _ _ _ _ A1 T))) as B1.
 pose proof (damp _ _ _ _ (add _ _ _ _ (product _ _ _ _ A1 Y) G) L) as P1.
 pose proof (damp _ _ _ _ (add _ _ _ _ (product _ _ _ _ B1 Y) H) L) as Q1.
 replace (((1000*vx a+1000*vz a*t)*r+1000*(real32 W.gx+e))*real32 (Oblique982.factor m f))
    with (1000*vx b) in P1 by (rewrite P0;ring).
 replace (((1000*vz a+-((1000*vx a+1000*vz a*t)*t))*r+1000*(real32 W.gz+d))*real32 (Oblique982.factor m f))
    with (1000*vz b) in Q1 by (rewrite Q0;ring).
 exact (conj (W.progress _ _ _ _ _ A P1 M) (conj (W.progress _ _ _ _ _ B0 Q1 N) (conj P1 Q1))).
Qed.
Inductive run arc dirs : nat -> sample -> Prop :=
 | ready a b : seam arc dirs a b -> run arc dirs O b
 | advance n a b : run arc dirs n a -> poll a b -> run arc dirs (S n) b.
Lemma enclosed d arc dirs n a : data d arc dirs -> run arc dirs n a ->
 exists c, In c (tubes n) /\ W.encloses c a.
Proof.
 intros [_ [_ [S G]]] J. induction J as [a b R|n a b J IH P0].
 - exact (release _ _ _ _ S G R).
 - destruct IH as [c [I T]]. destruct (transfer n a b c T P0) as [k [K L]].
   exists (step c k). split;[|exact L]. cbn [tubes].
   apply in_flat_map. exists c. split;[exact I|apply in_map;exact K].
Qed.
Lemma height i j : (-6794<=i<= -6788)%Z -> (-2678<=j<= -2673)%Z ->
 (i<> -6794 \/ j<> -2678)%Z ->
 real32 (Headroom.height W.road i j)<=real32 W.peak.
Proof.
 intros I J H. destruct (Z_le_dec i (-6789)) as [L|L];[apply W.height;lia|].
 assert (A:(i= -6788)%Z) by lia. subst i.
 assert (G:forallb (fun b=>W.cells (-6788) (Z.of_nat b-2678)) (seq 0 6)=true)
   by (vm_compute;reflexivity).
 rewrite forallb_forall in G.
 specialize (G (Z.to_nat (j+2678)) ltac:(apply in_seq;lia)).
 replace (Z.of_nat (Z.to_nat (j+2678))-2678)%Z with j in G by lia.
 unfold W.cells in G. cbv zeta in G.
 rewrite orb_true_iff,!andb_true_iff,!Z.eqb_eq,negb_true_iff in G.
 destruct G as [G|[F C]];[lia|].
 assert (V:finite32 W.peak) by (vm_compute;reflexivity).
 destruct (Rle_dec (real32 (Headroom.height W.road (-6788) j)) (real32 W.peak));[assumption|].
 pose proof (Headroom.gt _ _ F V ltac:(lra)). congruence.
Qed.
Definition bound arc dirs := forall n a i j, run arc dirs n a -> (1<=n<=4)%nat ->
 CrestReturn.cell a i j ->
 real32 (Headroom.height W.road i j)<=real32 W.peak /\
 PSSWindow.passes i j W.road /\ -2678999/1000<=z a /\
 21/100<=vx a /\ ((n=4)%nat -> 9/10<=vz a).
Lemma ceiling d arc dirs : data d arc dirs -> bound arc dirs.
Proof.
 intros D n a i j H K [X Z0]. destruct (enclosed _ _ _ _ _ D H) as [c [I A]].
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
 - split.
   + assert (I0:(-6794<=i<= -6788)%Z) by (split;apply E;lra).
     assert (J0:(-2678<=j<= -2673)%Z) by (split;apply E;lra).
     unfold W.road,PSSWindow.passes,PSSWindow.det. lia.
   + split;[lra|]. split;[lra|]. intro F;subst n.
     destruct Q as [Q|Q];[discriminate|apply IZR_le in Q;lra].
Qed.

Definition boundary :=
 WestRhythm.boundary /\ W.boundary /\ Oblique982.code=true /\
 data EarlyGround.jp ClimbBarrier.aj ClimbBarrier.dj /\ data EarlyGround.us ClimbBarrier.au ClimbBarrier.du /\
 (forall a, support a approach -> 50950<=distance a -> -2672<z a) /\
 (forall b, support b W.road -> distance b<=51000 -> z b<= -2672) /\
 bound ClimbBarrier.aj ClimbBarrier.dj /\ bound ClimbBarrier.au ClimbBarrier.du.
Theorem checked : boundary.
Proof.
 destruct maps as [A D].
 exact (conj WestRhythm.checked (conj W.checked (conj Oblique982.code_checked
   (conj A (conj D (conj last (conj first
    (conj (ceiling _ _ _ A) (ceiling _ _ _ D))))))))).
Qed.
End WestRange.
Theorem west_range_checked : WestRange.boundary.
Proof. exact WestRange.checked. Qed.

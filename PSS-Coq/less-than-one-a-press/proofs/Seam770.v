(** The straight, the seam and the bend on the post-box climb. The
    queried integers are after body correction. As in RailApproach, we
    reason over the actual static faces, conditional on their installation,
    priority and the movement remaining within the indicated region. *)
From Coq Require Import Bool List ZArith Reals Lia Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source FloorWindow RailGate GroundSource
  EarlyGround Brake868 SkipGround StaticGap Plane32 T11Ground T11Floor
  Headroom RoadPoll Return1191 Outer975 RoryArch NearFinish RailApproach.
Import PSSMesh ListNotations.
Module Seam770.
Module A := RailApproach.
Module E := EarlyGround.
Module B := Brake868.
Module R0 := RoadPoll.
Module D := StaticGap.
Module W := PSSWindow.
Module G := SkipGround.
Module H := Headroom.
Module P := Plane32.
Local Open Scope Z_scope.

Definition t778 : triangle :=
 ((-5845,-4587,4067),(-6869,-4509,3251),(-6869,-4587,4067)).
Definition t782 : triangle :=
 ((-5845,-4587,4067),(-5845,-4509,3251),(-6869,-4509,3251)).
Definition t1410 : triangle :=
 ((-5845,-4034,-1778),(-6460,-4034,-1778),(-5845,-4490,3047)).
Definition t1417 : triangle :=
 ((-6460,-4034,-1778),(-6869,-4034,-1778),(-5845,-4490,3047)).
Definition t1585 : triangle :=
 ((-6869,-4034,-1778),(-6869,-4490,3047),(-5845,-4490,3047)).
Definition t1658 : triangle :=
 ((-5845,-4509,3251),(-5845,-4490,3047),(-6869,-4490,3047)).
Definition t1659 : triangle :=
 ((-6869,-4509,3251),(-5845,-4509,3251),(-6869,-4490,3047)).
Definition rail : triangle :=
 ((-5845,-3931,-1778),(-5743,-3931,-1777),(-5721,-3839,-2592)).
Definition faces d :=
 D.is_face D.upward d 95 t778 /\
 D.is_face D.upward d 99 t782 /\
 D.is_face D.upward d 727 t1410 /\
 D.is_face D.upward d 734 t1417 /\
 D.is_face D.upward d 902 t1585 /\
 D.is_face D.upward d 972 t1658 /\
 D.is_face D.upward d 973 t1659.
Lemma maps : faces E.jp /\ faces E.us /\
 D.is_face D.upward E.jp 299 rail /\ D.is_face D.upward E.us 299 rail.
Proof.
 unfold faces,D.is_face. repeat split;try lia;vm_compute;reflexivity.
Qed.
Definition region x z := -6868<=x<= -5846 /\ -1777<=z<=4066.
Lemma cover d x z : faces d -> region x z ->
 exists i t, D.is_face D.upward d i t /\ W.passes x z t /\ -4587<=R0.priority t /\ B.high B.y t<= -3900.
Proof.
 intros [F778 [F782 [F1410 [F1417 [F1585 [F1658 F1659]]]]]] V.
 unfold region in V.
 destruct (Z_le_dec 3251 z);[|destruct (Z_le_dec 3047 z)].
 - assert (L: W.passes x z t778 \/ W.passes x z t782).
   { unfold t778,t782,W.passes,W.det. lia. }
   destruct L as [L|L].
   + exists 95,t778. split;[exact F778|]. split;[exact L|]. split;vm_compute;easy.
   + exists 99,t782. split;[exact F782|]. split;[exact L|]. split;vm_compute;easy.
 - assert (L: W.passes x z t1658 \/ W.passes x z t1659).
   { unfold t1658,t1659,W.passes,W.det. lia. }
   destruct L as [L|L].
   + exists 972,t1658. split;[exact F1658|]. split;[exact L|]. split;vm_compute;easy.
   + exists 973,t1659. split;[exact F1659|]. split;[exact L|]. split;vm_compute;easy.
 - assert (L: W.passes x z t1410 \/ W.passes x z t1417 \/ W.passes x z t1585).
   { unfold t1410,t1417,t1585,W.passes,W.det. lia. }
   destruct L as [L|[L|L]].
   + exists 727,t1410. split;[exact F1410|]. split;[exact L|]. split;vm_compute;easy.
   + exists 734,t1417. split;[exact F1417|]. split;[exact L|]. split;vm_compute;easy.
   + exists 902,t1585. split;[exact F1585|]. split;[exact L|]. split;vm_compute;easy.
Qed.
Definition tight t :=
 (-4202910 <=? B.low (G.plane 0 95 1000) t) &&
 (B.high (G.plane 0 95 1000) t <=? -4200155) &&
 (B.high (G.plane 0 94 1000) t <=? -4201132) &&
 match P.fixed35 (P.cy (P.make t)) with
 | Some v => 31000000000<=?v | None => false end.
Definition safe t :=
 (R0.priority t <? -4587) ||
 (B.high B.px t <? -6868) || (-5846 <? B.low B.px t) ||
 (B.high B.z t <? -1777) || (4066 <? B.low B.z t) ||
 (-2027 <=? B.low B.y t) || (tight t && RoryArch.slippery t).
Definition scan d := forallb (fun o=>match o with Some t=>safe t | _=>false end)
 (D.group D.upward (D.whole d))=true.
Lemma scans : scan E.jp /\ scan E.us.
Proof. split;vm_compute;reflexivity. Qed.

Local Open Scope R_scope.
Definition band y z := -4203035<=1000*y+95*IZR z<= -4200030 /\
 1000*y+94*IZR z<= -4201124.
Lemma classify d i t x z : scan d -> P.all_faces d -> region x z ->
 D.is_face D.upward d i t -> W.passes x z t -> (-4587<=R0.priority t)%Z ->
 finite32 (H.height t x z) /\ -8193<=real32 (H.height t x z)<=8193 /\
 (-2028<=real32 (H.height t x z) \/
  (band (real32 (H.height t x z)) z /\ RoryArch.slippery t=true)).
Proof.
 intros M F V T Pass J. unfold scan in M. rewrite forallb_forall in M.
 specialize (M _ (D.member _ _ _ _ T)). change (safe t=true) in M.
 unfold safe in M. rewrite !orb_true_iff,andb_true_iff,!Z.ltb_lt,Z.leb_le in M.
 pose proof V as V0. unfold region in V0.
 destruct (R0.heights _ _ _ _ _ F T Pass ltac:(lia) ltac:(lia)) as (m&Q&R1&Fin&U).
 destruct (G.project _ _ _ _ Q) as [X [S [Z0 _]]]. unfold G.spans in X,S,Z0.
 assert (XZ:(B.low B.px t<=x<=B.high B.px t /\ B.low B.z t<=z<=B.high B.z t)%Z)
   by (repeat split;apply le_IZR;lra).
 split;[exact Fin|]. split;[lra|].
 destruct M as [[L|L]|[L K]].
 - lia.
 - left. apply IZR_le in L. lra.
 - right. split;[|exact K]. unfold tight in L.
   destruct (P.fixed35 (P.cy (P.make t))) as [v|] eqn:L0;[|rewrite andb_false_r in L;discriminate].
   rewrite !andb_true_iff,!Z.leb_le in L. destruct L as [[[L1 L2] L3] L4].
   apply IZR_le in L1,L2,L3,L4.
   assert (N:9/10<=real32 (P.cy (P.make t))).
   { rewrite (proj2 (P.fixed_value _ _ L0)). unfold P.den. lra. }
   destruct T as [I [J0 T]]. unfold D.upward in T.
   rewrite andb_true_iff,negb_true_iff in T.
   pose proof (A.fine t x m z (proj1 (F _ _ I J0 (proj2 T))) N ltac:(lia) ltac:(lia) Q).
   destruct (G.project _ _ _ _ Q) as [_ [_ [_ U0]]]. unfold G.spans in U0.
   pose proof (U0 0%Z 95%Z 1000%Z). specialize (U0 0%Z 94%Z 1000%Z).
   unfold band. lra.
Qed.

(** Use one continuous height bound across the seam, in thousandths.
    Retain the sharper straight bound for departures without lift. *)
Definition zone x z := region x z \/ A.region x z.
Definition slope z := (95*z+14*Z.min 0 (z+1778))%Z.
Definition strip y z := -4203035<=1000*y+IZR (slope z)<= -4199783.
Definition road x y z := (region x z /\ band y z) \/ (A.region x z /\ A.band y z).
Lemma joins x y z : road x y z -> strip y z /\ -4600<=y<= -3800.
Proof.
 unfold road,region,A.region,band,A.band,strip,slope.
 intros [[[X [L T]] K]|[[X [L T]] K]].
 - rewrite Z.min_l by lia. rewrite plus_IZR,!mult_IZR. apply IZR_le in L,T. lra.
 - rewrite Z.min_r by lia. rewrite plus_IZR,!mult_IZR,plus_IZR. apply IZR_le in L,T. lra.
Qed.
Definition limits d x z :=
 exists i t, D.is_face D.upward d i t /\ W.passes x z t /\ (B.high B.y t<= -3900)%Z /\
 forall j u, D.is_face D.upward d j u -> W.passes x z u ->
 (R0.priority t<=R0.priority u)%Z ->
 finite32 (H.height u x z) /\ -8193<=real32 (H.height u x z)<=8193 /\
 (-2028<=real32 (H.height u x z) \/
 (road x (real32 (H.height u x z)) z /\ RoryArch.slippery u=true)).
Lemma together d x z : faces d -> scan d -> A.faces d -> A.scan d ->
 P.all_faces d -> zone x z -> limits d x z.
Proof.
 intros C M C0 M0 F [V|V].
 - destruct (cover _ _ _ C V) as (i&t&T&Pass&J&Low).
   exists i,t. split;[exact T|]. split;[exact Pass|]. split;[exact Low|].
   intros j u Q U K. destruct (classify _ _ _ _ _ M F V Q U ltac:(lia)) as [L [N R]].
   split;[exact L|]. split;[exact N|]. unfold road. tauto.
 - destruct (A.cover _ _ _ C0 V) as (i&t&T&Pass&J&Low).
   exists i,t. split;[exact T|]. split;[exact Pass|]. split;[exact Low|].
   intros j u Q U K. destruct (A.classify _ _ _ _ _ M0 F V Q U ltac:(lia)) as [L [N R]].
   split;[exact L|]. split;[exact N|]. unfold road. tauto.
Qed.
Definition corridor d := forall x z old y, zone x z ->
 (-878<=old-z<=600)%Z -> finite32 y -> strip (real32 y) old ->
 exists i base, R0.available d x y z i base /\
 forall j t, R0.available d x y z j t -> (R0.priority base<=R0.priority t)%Z ->
 finite32 (H.height t x z) /\ road x (real32 (H.height t x z)) z /\
 strip (real32 (H.height t x z)) z /\ RoryArch.slippery t=true /\
 Float32.cmp Cgt y (Float32.add (H.height t x z) (single_int 100))=false.
Lemma supported d : faces d -> scan d -> A.faces d -> A.scan d ->
 P.all_faces d -> corridor d.
Proof.
 intros C M C0 M0 F x z old y V S Y K.
 destruct (together _ _ _ C M C0 M0 F V) as (i&t&T&Pass&Low&J).
 destruct (J _ _ T Pass ltac:(lia)) as (F1&R&L).
 assert (Z0:(-6868<=x<= -5846 /\ -2610<=z<=4066)%Z)
   by (unfold zone,region,A.region in V;lia).
 assert (D0:real32 (H.height t x z)<= -3899).
 { destruct (R0.heights _ _ _ _ _ F T Pass ltac:(lia) ltac:(lia)) as (m&Q&_&_&U).
   destruct (G.project _ _ _ _ Q) as [_ [N _]]. unfold G.spans in N.
   apply IZR_le in Low. lra. }
 destruct L as [L|[L _]];[lra|]. destruct (joins _ _ _ L) as [L0 T0].
 assert (I:(-95702<=slope old-slope z<=65400)%Z) by (unfold slope;lia).
 destruct I as [I1 I2]. apply IZR_le in I1,I2. rewrite minus_IZR in I1,I2.
 unfold strip in L0,K. assert (B0:-8192<=real32 y<=8192) by lra.
 exists i,t. split.
 - split;[exact T|]. split;[exact Pass|]. apply A.accepts;try assumption;lra.
 - intros j u [T2 [Pass2 Acc]] P0.
   destruct (J _ _ T2 Pass2 P0) as (F2&R2&L2).
   pose proof (H.rise_ok y _ B0 F2 R2 Acc).
   destruct L2 as [L2|[L2 Q]];[lra|]. destruct (joins _ _ _ L2) as [L3 _].
   split;[exact F2|]. split;[exact L2|]. split;[exact L3|]. split;[exact Q|].
   apply A.stays;try assumption. unfold strip in L3. lra.
Qed.

(** The ledge probe on 784 looks back toward increasing Z. In the
    nearby part of 982, even one cell of that offset puts the road
    cell strictly uphill of the seam. *)
Definition no_lift := forall x z y u v h a b feet,
 region x z -> band y z -> A.region u v -> A.band h v ->
 W.passes a b rail -> (a<= -5744 /\ v+1<=b)%Z -> feet<=y ->
 feet+7/100<=h.
Lemma blocked : no_lift.
Proof.
 intros x z y u v h a b feet [_ [L _]] J _ R Q T Y.
 unfold rail,W.passes,W.det in Q. assert (U:(v<= -1779)%Z) by lia.
 apply IZR_le in L,U. unfold band in J. unfold A.band in R. lra.
Qed.

(** n whole ordinary updates followed by q quarters. The bounds allow
    two additional units both upward and along Z. They need only an
    upper bound on the final height and on net displacement. *)
Local Open Scope Z_scope.
Definition four w n q := 4*NearFinish.rise w n+q*Z.max (-75) (w-4*n).
Lemma late w n q :
 0<=w<=30 -> 0<=n -> 1<=q<=4 ->
 (467<=32*n+8*q+2 -> four w n q<=146) /\
 (w<=25 -> 387<=32*n+8*q+2 -> four w n q<=121) /\
 (w<=20 -> 307<=32*n+8*q+2 -> four w n q<=96).
Proof.
 intros W0 N Q. unfold four,NearFinish.rise.
 assert (K:19<=(w+78)/4) by (apply Z.div_le_lower_bound;lia).
 set (m:=Z.min n ((w+78)/4)).
 assert (T:m<=n /\ (m=n \/ 19<=m)) by (unfold m;lia).
 set (v:=Z.max (-75) (w-4*n)).
 assert (V:v=w-4*n \/ v= -75) by (unfold v;lia).
 split;[|split];intros.
 - destruct (Z_le_dec 15 n).
   + assert (15<=m) by lia. assert (v<=0) by lia.
     assert (0<=(m-15)*(2*m-2)) by nia. nia.
   + assert (m=14 /\ v<= -26 /\ q>=3) by lia. nia.
 - destruct (Z_le_dec 13 n).
   + assert (13<=m) by lia. assert (v<=0) by lia.
     assert (0<=(m-13)*(2*m-1)) by nia. nia.
   + assert (m=12 /\ v<= -23) by lia. nia.
 - destruct (Z_le_dec 10 n).
   + assert (10<=m) by lia. assert (v<=0) by lia.
     assert (0<=(m-10)*(2*m-2)) by nia. nia.
   + assert (m=9 /\ v<= -16 /\ q>=3) by lia. nia.
Qed.
Local Open Scope R_scope.
Definition launch := forall x z y u v h feet w n q,
 region x z -> band y z -> A.region u v -> A.band h v ->
 (0<=w<=30 /\ 0<=n /\ 1<=q<=4 /\ z-v<=32*n+8*q+2)%Z ->
 h<feet -> feet<=y+2+IZR (four w n q)/4 ->
 (z-v<=466 /\ (w<=25 -> z-v<=386) /\ (w<=20 -> z-v<=306))%Z.
Lemma short : launch.
Proof.
 intros x z y u v h feet w n q X B0 [_ [_ V]] R [W0 [N [Q D0]]] H0 K.
 destruct (late _ _ _ W0 N Q) as [J [L T]].
 assert (S:(380*(z-v)<1000*four w n q+20020)%Z).
 { apply lt_IZR. rewrite plus_IZR,!mult_IZR,minus_IZR.
   unfold band in B0. unfold A.band in R. apply IZR_le in V. lra. }
 lia.
Qed.
Definition boundary := faces E.jp /\ faces E.us /\
 D.is_face D.upward E.jp 299 rail /\ D.is_face D.upward E.us 299 rail /\
 corridor E.jp /\ corridor E.us /\ no_lift /\ launch.
Lemma checked : boundary.
Proof.
 destruct maps as [C [M [J U]]]. destruct scans as [S T].
 destruct A.maps as [C0 M0]. destruct A.scans as [S0 T0]. destruct P.checked as [F Q].
 exact (conj C (conj M (conj J (conj U
   (conj (supported _ C S C0 S0 F) (conj (supported _ M T M0 T0 Q)
     (conj blocked short))))))).
Qed.
End Seam770.
Theorem seam770_checked : Seam770.boundary.
Proof. exact Seam770.checked. Qed.

(** Sustained climbing after breaking the box. Classify entire static
    faces, including the cut through the bend above the tunnel. All
    coordinates in the geometric statements are triangle projections.
    No premise that good controls can reach a selected point. *)
From Coq Require Import Bool List ZArith Reals Lia Lra.
From PSS.Proofs Require Import Mesh Brake868 EarlyGround RoryThird SkipGround
  TwoVisits BoxStar ReturnDrop ReturnFlight NearFinish.
Import ListNotations PSSMesh.
Module ClimbRoad.
Module B := Brake868.
Module E := EarlyGround.
Module G := SkipGround.
Module N := NearFinish.
Local Open Scope Z_scope.
Definition lips : list Z := [981;982;983;984;1131;1133;1132;1125].
Definition on_lip i := existsb (Z.eqb (683+i)) lips.
Definition cap p t :=
 B.high (G.plane 0 100 p) t <=? -3815*p-327500.
Definition row d n :=
 let i:=Z.of_nat n in
 match B.decode d i with
 | Some t =>
   (B.y (normal t)<=?0) || (B.high B.y t<=? -8191) ||
   (-3815 <? B.low B.y t) ||
   ((-4309060 <=? B.low (G.plane 0 140 1000) t) &&
    ((B.high B.y t<=? -3938) || on_lip i ||
     cap 700 t || cap 643 t || cap 600 t || cap 400 t))
 | None => false end.
Definition rows d := forallb (row d) (seq 0 1126).
Lemma maps : rows E.jp=true /\ rows E.us=true.
Proof. split;vm_compute;reflexivity. Qed.

Local Open Scope R_scope.
Definition origin d x y z :=
 y<= -3815 /\ -8191<y /\ exists i t, (0<=i<1126)%Z /\
 B.decode d i=Some t /\ (0<B.y (normal t))%Z /\
 E.projected t x y z /\ on_lip i=false.
Lemma live d x y z : origin d x y z -> RoryThird.live d x y z.
Proof. intros (_&L&i&t&I&T&U&P&_). exists i,t. auto. Qed.
Definition upper y z := 10*y+z<= -41425 /\ 1000*y+140*z<= -4273500.
Lemma cut p t x y z : (0<=p<=700)%Z -> y<= -3815 ->
 E.projected t x y z -> cap p t=true -> upper y z.
Proof.
 intros [S K] Y P H. apply IZR_le in S,K.
 destruct (SkipGround.project _ _ _ _ P) as [_ [_ [_ A]]].
 specialize (A 0%Z 100%Z p). unfold G.spans in A.
 unfold cap in H. apply Z.leb_le,IZR_le in H.
 rewrite minus_IZR,mult_IZR in H. unfold upper. split;nra.
Qed.
Lemma heights d : rows d=true -> forall x y z, RoryThird.live d x y z ->
 y<= -3815 -> -4309060<=1000*y+140*z /\
 (origin d x y z -> -3938<y -> upper y z).
Proof.
 intros R x y z (i&t&I&T&U&P&L) A.
 assert (K : forall j u, (0<=j<1126)%Z -> B.decode d j=Some u ->
   (0<B.y (normal u))%Z -> E.projected u x y z ->
   -4309060<=1000*y+140*z /\ (on_lip j=false -> -3938<y -> upper y z)).
 { intros j u J D V Q.
   destruct (G.project _ _ _ _ Q) as [_ [F [_ M]]].
   specialize (M 0%Z 140%Z 1000%Z). unfold G.spans in F,M.
   unfold rows in R. rewrite forallb_forall in R.
   specialize (R (Z.to_nat j) ltac:(apply in_seq;lia)).
   unfold row in R. rewrite Z2Nat.id,D in R by lia.
   rewrite !orb_true_iff,andb_true_iff,!orb_true_iff,!Z.leb_le,Z.ltb_lt in R.
   destruct R as [[[R|R]|R]|[R H]];[lia|apply IZR_le in R;lra|apply IZR_lt in R;lra|].
   split;[apply IZR_le in R;lra|].
   intros B0 Y. destruct H as [[[[[H|H]|H]|H]|H]|H];
     [apply IZR_le in H;lra|congruence|..]; (eapply cut; [|exact A|exact Q|exact H];lia). }
 split;[exact (proj1 (K _ _ I T U P))|].
 intros (_&_&j&u&J&D&V&Q&H). exact (proj2 (K _ _ J D V Q) H).
Qed.

Definition ridge d := forall x y z, origin d x y z ->
 (forall X Y Z0, BoxStar.radius_test X Z0 -> ReturnFlight.finish y z Y Z0) /\
 (forall X Y Z0, RoryThird.live d X Y Z0 -> Z0-z<=440 ->
   1000*(y-Y)<=97160 \/ ReturnDrop.side x y z X Y Z0).
Lemma road d : rows d=true -> TwoVisits.slopes d -> ReturnDrop.descent d -> ridge d.
Proof.
 intros R S D x y z O. pose proof (live _ _ _ _ O) as L.
 pose proof (proj1 O) as A.
 destruct (Rle_dec y (-3938)) as [H|H].
 - split.
   + intros X Y Z0. apply ReturnFlight.by_position. exact (TwoVisits.road_or_deck d S x y z L H).
   + intros X Y Z0 F P. destruct (D _ _ _ _ _ _ L F H ltac:(lra)) as [Q|Q];[left;lra|right;exact Q].
 - destruct (proj2 (heights _ R _ _ _ L A) O ltac:(lra)) as [B0 C].
   split.
   + intros X Y Z0. apply ReturnFlight.by_position. right. exact B0.
   + intros X Y Z0 F P. left. destruct (Rle_dec Y (-3815)) as [r|r];[|lra].
     pose proof (proj1 (heights _ R _ _ _ F r)). lra.
Qed.

(** Air query at movement n, including any one of its quarters. A
    zero-lift flight with normal gravity cannot be above the height at
    the beginning of that movement. Give the lookup the full 78 plus 2
    units. Net X,Z include wall corrections and truncation allowances. *)
Local Open Scope Z_scope.
Definition spans : list (Z*Z*Z) :=
 [(0,175,93150);(30,110,89720);(-25,140,92170);
  (0,255,101150);(-85,125,96580)].
Definition cost i j n :=
 1000*(80+N.rise 0 (n-1))+(32*n+2)*(Z.abs i+Z.abs j).
Definition ok v :=
 let '(i,j,k):=v in forallb (fun n=>cost i j (Z.of_nat n)<=? k) (seq 1 11).
Lemma fees : forallb ok spans=true.
Proof. vm_compute;reflexivity. Qed.
Lemma permit i j k n : In (i,j,k) spans -> 1<=n<=11 -> cost i j n<=k.
Proof.
 intros I J. pose proof fees as F. rewrite forallb_forall in F.
 specialize (F _ I). unfold ok in F. rewrite forallb_forall in F.
 specialize (F (Z.to_nat n) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id,Z.leb_le in F by lia. exact F.
Qed.
Lemma late n : 12<=n -> N.rise 0 (n-1)<= -220.
Proof.
 intro H. unfold N.rise. change ((0+78)/4) with 19.
 destruct (Z.min_spec (n-1) 19) as [[A C]|[A C]]; rewrite C;nia.
Qed.
Definition clear t u :=
 (B.high B.px t+354 <? B.low B.px u) ||
 (B.high B.px u+354 <? B.low B.px t) ||
 (B.high B.z t+354 <? B.low B.z u) ||
 (B.high B.z u+354 <? B.low B.z t) ||
 (B.high B.y t+80 <? B.low B.y u) ||
 existsb (fun v => let '(i,j,k):=v in
   let p:=G.plane i j 1000 in B.high p t+k <? B.low p u) spans.
Definition study d u :=
 (-3931 <=? B.low B.y u) &&
 forallb (fun n=>let i:=Z.of_nat n in match B.decode d i with
 | Some t => (B.y (normal t)<=?0) || (B.high B.y t<=? -8191) ||
   (-3815 <? B.low B.y t) || on_lip i || clear t u
 | None => false end) (seq 0 1126).
Definition scan d := forallb (fun id => match face d id with
 | Some u => study d u | None => false end) lips.
Lemma scans : scan E.jp=true /\ scan E.us=true.
Proof. split;vm_compute;reflexivity. Qed.

Local Open Scope R_scope.
Lemma axis i x a : -a<=x<=a -> IZR i*x<=a*IZR (Z.abs i).
Proof.
 intro H. destruct (Z.abs_spec i) as [[A B0]|[A B0]];
 rewrite B0;[apply IZR_le in A|rewrite opp_IZR;apply IZR_lt in A];nra.
Qed.
Definition flight d := forall x y z id u X Y Z0 n,
 origin d x y z -> In id lips -> face d id=Some u -> E.projected u X Y Z0 ->
 (1<=n)%Z -> let a:=IZR (32*n+2) in
 -a<=X-x<=a -> -a<=Z0-z<=a ->
 y+80+IZR (N.rise 0 (n-1)) < Y.
Lemma air d : scan d=true -> flight d.
Proof.
 intros S x y z id u X Y Z0 n (A&L&b&t&I&T&U&P&H) K V Q N0 a D F.
 destruct (G.project _ _ _ _ P) as [B0 [C [J M]]].
 destruct (G.project _ _ _ _ Q) as [R [W [O G0]]].
 unfold G.spans in B0,C,J,M,R,W,O,G0.
 unfold scan in S. rewrite forallb_forall in S.
 specialize (S _ K). rewrite V in S. unfold study in S.
 rewrite andb_true_iff,Z.leb_le in S. destruct S as [Y0 S]. apply IZR_le in Y0.
 destruct (Z_le_gt_dec 12 n) as [E0|E0].
 { pose proof (IZR_le _ _ (late _ E0)). lra. }
 assert (D0:a<=354) by (unfold a;apply IZR_le;lia).
 assert (H0:IZR (N.rise 0 (n-1))<=0).
 { apply IZR_le. clear - N0 E0. unfold N.rise.
   change ((0+78)/4)%Z with 19%Z.
   rewrite Z.min_l by lia. destruct (Z.eq_dec n 1);nia. }
 rewrite forallb_forall in S. specialize (S (Z.to_nat b) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id,T,H,!orb_true_iff,!Z.leb_le,Z.ltb_lt in S by lia.
 destruct S as [[[[S|S]|S]|S]|S];[lia|apply IZR_le in S;lra|apply IZR_lt in S;lra|discriminate|].
 unfold clear in S. rewrite !orb_true_iff,!Z.ltb_lt in S.
 destruct S as [[[[[S|S]|S]|S]|S]|S];try (apply IZR_lt in S;rewrite plus_IZR in S;lra).
 apply existsb_exists in S as [[[i j] k] [H1 S]]. apply Z.ltb_lt,IZR_lt in S.
 rewrite plus_IZR in S.
 specialize (M i j 1000%Z). specialize (G0 i j 1000%Z).
 pose proof (axis i _ _ D) as X1. pose proof (axis j _ _ F) as Z1.
 pose proof (IZR_le _ _ (permit _ _ _ n H1 ltac:(lia))) as E1.
 unfold cost in E1. rewrite plus_IZR,(mult_IZR 1000),(mult_IZR (32*n+2)),
   (plus_IZR 80),(plus_IZR (Z.abs i)) in E1.
 unfold a in *. clear - M G0 S X1 Z1 E1. nra.
Qed.
Definition boundary := B.sources=true /\ E.drop_guards=true /\
 ridge E.jp /\ ridge E.us /\ flight E.jp /\ flight E.us.
Lemma checked : boundary.
Proof.
 destruct ReturnDrop.checked as [F [J [U [_ [_ [C _]]]]]].
 exact (conj C (conj F
 (conj (road _ (proj1 maps) (TwoVisits.slope_band _ TwoVisits.terrain_jp) J)
 (conj (road _ (proj2 maps) (TwoVisits.slope_band _ TwoVisits.terrain_us) U)
 (conj (air _ (proj1 scans)) (air _ (proj2 scans))))))).
Qed.
End ClimbRoad.
Theorem climb_road_checked : ClimbRoad.boundary.
Proof. exact ClimbRoad.checked. Qed.

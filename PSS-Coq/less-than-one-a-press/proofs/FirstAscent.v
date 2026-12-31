(** The first static support strictly above the observed crest.
    Integer coordinates are those tested after corrections. No limit on
    how many downhill/uphill attempts precede this pair of queries. *)
From Coq Require Import List Bool ZArith Reals Lia Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate EarlyGround Brake868
 FloorWindow SkipGround StaticGap Headroom Plane32 RoadPoll ClimbRoute
 StaticAltitude RiseToRail BelowSeam.
Import ListNotations PSSMesh.
Module FirstAscent.
Module B := Brake868.
Module D := StaticGap.
Module G := SkipGround.
Module H := Headroom.
Module A := StaticAltitude.
Module R0 := RiseToRail.
Local Open Scope Z_scope.

Definition to_check := [1389;1404;1405;1406;1408;1411;1412;1420].
Definition alternate := [1407;1416].
Definition earlier t := D.upward t && (-4021 <=? B.high B.y t) &&
 (B.low B.y t <=? -3941).
Definition slope_list : list (Z*Z) :=
 [(-30,147);(112,99);(38,155);(-99,151);(35,106);(25,159);(0,128);(0,141);(33,129)].
Definition slope a b (p:Z*Z) :=
 let f:=G.plane (fst p) (snd p) 1000 in
 B.high f b - B.low f a <=? 500.
Record region := mk { id:Z; xmin:Z; xmax:Z; zmin:Z; zmax:Z;
                       xl:Z; xh:Z; zl:Z; zh:Z }.
Definition boxes := [
 mk 1389 (-6443) (-6301) (-2561) (-2504) (-174) (-4909) 7810 (-7810);
 mk 1404 (-6337) (-5923) (-2653) (-2504) 4909 (-839) 3357 (-7810);
 mk 1405 (-6059) (-5923) (-2672) (-2629) 18429 0 5961 0;
 mk 1406 (-6725) (-6443) (-2561) (-2436) 2646 173 7810 (-7077);
 mk 1408 (-6850) (-6706) (-2488) (-2436) (-195) (-2646) 7076 (-7077);
 mk 1411 (-5937) (-5918) (-2678) (-2629) 1994 687 6647 0;
 mk 1412 (-5923) (-5822) (-2678) (-2610) 0 0 6647 0;
 mk 1420 (-5824) (-5812) (-2660) (-2610) 334 1384 6839 0].
Definition inside b x z := xmin b <= x <= xmax b /\ zmin b <= z <= zmax b.
(** A supporting plane for each side. q is bracketed by
    -3941.125 and -3933.62, in thousandths. *)
Definition side t i j k v :=
 1000 * (1000*(v-1) - B.low (G.plane i j k) t) +
 k * (if k <? 0 then -3941125 else -3933620) <? 0.
Definition enclose t b :=
 side t 1000 0 (xl b) (xmin b) && side t (-1000) 0 (xh b) (-xmax b) &&
 side t 0 1000 (zl b) (zmin b) && side t 0 (-1000) (zh b) (-zmax b).
Definition pair a d j := match B.decode d (j-683) with
 | Some b => existsb (slope a b) slope_list &&
   existsb (fun c=> (id c =? j) && enclose b c) boxes
 | None => false end.
Definition prior d o := match o with
 | Some a=> (B.high (G.plane (-1) (-4) (-28)) a <=? 126949) &&
            forallb (pair a d) to_check
 | None=>false end.
Definition far d j := match B.decode d (j-683) with
 | Some b => 17331 <=? B.low (G.plane (-1) (-4) 0) b
 | None => false end.
Definition inventory d :=
 forallb (prior d) (D.group earlier (D.whole d))=true /\
 forallb (far d) alternate=true.
Lemma maps : inventory EarlyGround.jp /\ inventory EarlyGround.us.
Proof. split;split;vm_compute;reflexivity. Qed.

Lemma parts j : In j A.ordinary -> 1409<>j -> ~In j R0.rails ->
 In j to_check \/ In j alternate.
Proof.
 unfold A.ordinary,R0.rails,to_check,alternate. cbn [In]. intros K L M.
 repeat (destruct K as [K|K];[first [solve [left;auto 12]|solve [right;auto 4]|
     solve [exfalso;apply L;assumption]|solve [exfalso;apply M;auto 6]]|]).
 contradiction.
Qed.
Local Opaque D.whole D.group.
Local Open Scope R_scope.
Lemma slope_ok a b x y z X Y Z0 r :
 EarlyGround.projected a x y z -> EarlyGround.projected b X Y Z0 ->
 existsb (slope a b) slope_list=true ->
 0<=r -> -r<=X-x<=r -> -r<=Z0-z<=r -> Y-y<=1/2+r/4.
Proof.
 intros S T L R J K.
 apply existsb_exists in L as ([p q]&V&C).
 destruct (G.project _ _ _ _ S) as [_ [_ [_ U]]].
 destruct (G.project _ _ _ _ T) as [_ [_ [_ W]]].
 specialize (U p q 1000%Z). specialize (W p q 1000%Z).
 unfold slope in C. cbn [fst snd] in C. apply Z.leb_le,IZR_le in C.
 rewrite minus_IZR in C. unfold G.spans in U,W.
 unfold slope_list in V. cbn [In] in V.
 repeat (destruct V as [E|V];[inversion E;subst p q;lra|]). contradiction.
Qed.
Lemma side_ok t x y z i j k v w :
 EarlyGround.projected t x y z -> -3941125/1000<=y<= -3933620/1000 ->
 side t i j k v=true -> IZR i*x+IZR j*z=1000*IZR w -> (v<=w)%Z.
Proof.
 intros T Y J K.
 destruct (G.project _ _ _ _ T) as [_ [_ [_ L]]].
 specialize (L i j k). unfold G.spans in L.
 unfold side in J. apply Z.ltb_lt in J.
 destruct (Z_le_dec v w);[assumption|].
 assert (P:(w<=v-1)%Z) by lia. apply IZR_le in P. rewrite minus_IZR in P.
 destruct (k <? 0)%Z eqn:V;[apply Z.ltb_lt in V;apply Z.lt_le_incl in V|apply Z.ltb_ge in V];
 apply IZR_lt in J; rewrite !plus_IZR,!mult_IZR,!minus_IZR,?mult_IZR in J;
 apply IZR_le in V; rewrite K in L.
 - assert (Q:0<= - IZR k) by lra.
   pose proof (Rmult_le_compat_l _ _ _ Q (proj1 Y)) as Mult.
   repeat rewrite minus_IZR in J. lra.
 - pose proof (Rmult_le_compat_l _ _ _ V (proj2 Y)) as Mult.
   repeat rewrite minus_IZR in J. lra.
Qed.
Lemma box_ok t x y z c :
 EarlyGround.projected t (IZR x) y (IZR z) ->
 -3941125/1000<=y<= -3933620/1000 -> enclose t c=true -> inside c x z.
Proof.
 intros T Y L. unfold enclose in L. rewrite !andb_true_iff in L.
 destruct L as [[[I J] K] M].
 pose proof (side_ok _ _ _ _ _ _ _ _ x T Y I ltac:(lra)).
 pose proof (side_ok _ _ _ _ _ _ _ _ (-x)%Z T Y J ltac:(rewrite opp_IZR;lra)).
 pose proof (side_ok _ _ _ _ _ _ _ _ z T Y K ltac:(lra)).
 pose proof (side_ok _ _ _ _ _ _ _ _ (-z)%Z T Y M ltac:(rewrite opp_IZR;lra)).
 unfold inside;lia.
Qed.
Local Transparent Float32.of_bits.
Definition bound d := forall i j a b x z X Z0 r,
 R0.cell d i a x z -> R0.cell d j b X Z0 ->
 let h:=H.height a x z in let k:=H.height b X Z0 in
 -8192<=real32 h<=real32 ClimbRoute.crest -> real32 ClimbRoute.crest<real32 k ->
 H.accepts_floor h k -> 0<=r<=129 ->
 -r<=IZR X-IZR x<=r -> -r<=IZR Z0-IZR z<=r ->
 In (683+j)%Z to_check /\
 real32 k-real32 h<=3/4+r/4 /\
 (r<=26 -> real32 k<=real32 ClimbRoute.crest+29/4 /\
   exists c, In c boxes /\ id c=(683+j)%Z /\ inside c X Z0).
Lemma upper d : inventory d -> Plane32.all_faces d -> A.bound d ->
 R0.bound d -> BelowSeam.bound d -> bound d.
Proof.
 intros [L F] P S R B0 i j a b x z X Z0 r I J. cbv zeta.
 intros K Y U N V W.
 assert (NotRail: ~In (683+j)%Z R0.rails).
 { intros M. exact (proj2 (proj2 (R i j a b x z X Z0 r I J K M (proj1 N) V W)) (proj2 N) U). }
 destruct I as (I&A0&A1&A2). destruct J as (J&C0&C1&C2).
 assert (NotOld:(1409<>683+j)%Z).
 { intros M. pose proof (B0 j b X Z0 J (eq_sym M) C0). lra. }
 pose proof (proj1 (proj2 (proj2 (proj2 (S _ _ _ _ J C0 C1 C2)) Y)
   (H.height a x z) K) U) as T.
 destruct (RoadPoll.heights d i a x z P I A0 A1 A2) as (y&Q&G0&FI&E).
 destruct (RoadPoll.heights d j b X Z0 P J C0 C1 C2) as (q&Q0&G1&FJ&E0).
 assert (M:real32 ClimbRoute.crest= -16142319/4096) by reflexivity.
 pose proof (H.rise_ok (H.height a x z) _ ltac:(split;[exact (proj1 K)|lra]) FJ ltac:(lra) U) as Rise.
 destruct (G.project _ _ _ _ Q) as [_ [Span [_ Old]]]. unfold G.spans in Span.
 assert (Early:D.is_face earlier d i a).
 { destruct I as [I [I0 I1]]. split;[exact I|]. split;[exact I0|].
   unfold earlier. rewrite !andb_true_iff,!Z.leb_le. split;[split;[exact I1|]|].
   - destruct (Z_le_dec (-4021) (B.high B.y a));[assumption|].
     assert (O:(B.high B.y a<= -4022)%Z) by lia. apply IZR_le in O. lra.
   - destruct (Z_le_dec (B.low B.y a) (-3941));[assumption|].
     assert (O:(-3940<=B.low B.y a)%Z) by lia. apply IZR_le in O. lra. }
 rewrite forallb_forall in L. specialize (L _ (D.member _ _ _ _ Early)).
 cbn [prior] in L. apply andb_true_iff in L as [O L].
 destruct J as [_ [D0 _]]. change (B.decode d j=Some b) in D0.
 assert (GoalFace: In (683+j)%Z to_check).
 { destruct (parts _ T NotOld NotRail) as [T0|T0];[exact T0|].
   rewrite forallb_forall in F. specialize (F _ T0).
   unfold far in F. replace (683+j-683)%Z with j in F by lia. rewrite D0 in F.
   apply Z.leb_le,IZR_le in O. apply Z.leb_le,IZR_le in F.
   specialize (Old (-1)%Z (-4)%Z (-28)%Z).
   destruct (G.project _ _ _ _ Q0) as [_ [_ [_ New]]].
   specialize (New (-1)%Z (-4)%Z 0%Z). unfold G.spans in Old,New. exfalso;lra. }
 split;[exact GoalFace|].
 rewrite forallb_forall in L. specialize (L _ GoalFace).
 unfold pair in L. replace (683+j-683)%Z with j in L by lia. rewrite D0 in L.
 apply andb_true_iff in L as [Slope Box].
 pose proof (slope_ok _ _ _ _ _ _ _ _ r Q Q0 Slope (proj1 N) V W) as G2.
 split;[lra|]. intros Small. split;[lra|].
 apply existsb_exists in Box as (c&H0&H1). apply andb_true_iff in H1 as [H1 H2].
 exists c. split;[exact H0|]. split;[now apply Z.eqb_eq|].
 exact (box_ok _ _ _ _ c Q0 ltac:(lra) H2).
Qed.
Definition boundary := H.code /\ bound EarlyGround.jp /\ bound EarlyGround.us.
Theorem checked : boundary.
Proof.
 destruct Plane32.checked as [P Q]. destruct maps as [L F].
 destruct A.checked as [C [S T]]. destruct R0.checked as [_ [R W]].
 destruct BelowSeam.checked as [I J].
 exact (conj C (conj (upper _ L P S R I) (upper _ F Q T W J))).
Qed.
End FirstAscent.
Theorem first_ascent_checked : FirstAscent.boundary.
Proof. exact FirstAscent.checked. Qed.

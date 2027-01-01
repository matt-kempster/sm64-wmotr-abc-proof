(** Working backwards from a successful lower-wall ledge check on one
    of the eight rails. Coordinates here are the integer queries AFTER
    the wall corrections. The time and travel envelopes are explicit. *)
From Coq Require Import List Bool ZArith Reals Lia Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import Floats.
From PSS.Proofs Require Import Mesh Source RailGate EarlyGround Brake868
 FloorWindow SkipGround StaticGap Headroom Plane32 RoadPoll ClimbRoute
 RiseToRail RailBands ClimbLedge AirLip Return1191 NearFinish.
Import ListNotations PSSMesh.
Module LedgeFlight.
Module D := StaticGap.
Module P := Plane32.
Module B := Brake868.
Module G := SkipGround.
Module H := Headroom.
Module R0 := RiseToRail.
Module E := EarlyGround.
Module L := RailBands.
Local Open Scope Z_scope.

Definition grade := G.plane 0 95 1000.
Definition live t := (-8191 <? B.high B.y t).
Definition low t := (B.low B.y t <=? -3878) && (B.low B.z t <=? -900).
Definition terrain d :=
 forallb (fun o=>match o with Some t=>negb (live t) ||
      (-4202910 <=? B.low grade t) | _=>false end) (D.group D.upward (D.whole d)).
Definition target t := (-3931 <=? B.low B.y t) &&
  (B.high B.y t <=? -3638) && (B.high B.z t <=? -1777) &&
  (B.high grade t <=? -3995295).
Definition rails d := forallb (fun s=>match B.decode d (s-683) with
   | Some t=>target t | None=>false end) L.rails.

(** A dual plane for the entire pair. A nonnegative Z coefficient
    permits the one-sided version, accounting only for downhill travel. *)
Definition dirs : list (Z*Z) :=
 [(0,945);(-400,1600);(335,1288);(365,1623);(349,1061);(-1014,1512);
  (396,1545);(-209,1112);(252,1593);(271,1634);(0,1280);(-278,1476);
  (0,1413);(0,1750);(0,0);(-839,1251);(-217,1397);(-196,1100);(-11,1129)].
Definition sep a b c u v (w:Z*Z) :=
 let '(p,q):=w in let f:=G.plane p q 10000 in
 (0<=?q) && (Z.abs p<=?u) && (Z.abs p+q<=?v) &&
 (B.high f a - B.low f b <=? c).
Definition pair a b :=
 existsb (sep a b 400 1014 2530) dirs &&
 ((-6450 <? B.low B.px b) || existsb (sep a b 400 400 1990) dirs).
Definition row d bases n :=
 let i:=Z.of_nat n in
 existsb (Z.eqb (683+i)) L.rails ||
 match B.decode d i with
 | None=>false
 | Some a=>if D.upward a && low a then
   (forallb (fun b=> match b with Some t=>pair a t | _=>false end) bases &&
    forallb (fun s=> match B.decode d (s-683) with
        | Some t=>existsb (sep a t (-1015000) 839 2100) dirs | _=>false end) L.rails) else true
 end.
Definition bases d := D.group (fun t=>D.upward t && live t && low t) (D.whole d).
Definition scan d := forallb (row d (bases d)) (seq 0 1126).
Definition inventory d := terrain d=true /\ rails d=true /\ scan d=true.

Local Opaque D.whole D.group.
Lemma member d j b : D.is_face D.upward d j b -> live b=true -> low b=true ->
 In (Some b) (bases d).
Proof.
 intros [J [W R]] L0 M. unfold bases. apply (D.member _ _ j b). unfold D.is_face. rewrite R,L0,M. auto.
Qed.
Local Opaque bases.
Lemma lookup d i a : inventory d -> D.is_face D.upward d i a ->
 low a=true -> ~ In (683+i) L.rails ->
 (forall j b,D.is_face D.upward d j b -> live b=true -> low b=true -> pair a b=true) /\
 (forall j b,D.is_face D.upward d j b -> In (683+j) L.rails ->
    existsb (sep a b (-1015000) 839 2100) dirs=true).
Proof.
 intros [_ [_ S]] [I [T U]] V N.
 unfold scan in S. rewrite forallb_forall in S.
 specialize (S (Z.to_nat i) ltac:(apply in_seq;lia)).
 unfold row in S. rewrite Z2Nat.id,T,U,V in S by lia.
 apply orb_true_iff in S as [F|S].
 { apply existsb_exists in F as (s&K&H0). apply Z.eqb_eq in H0. subst. contradiction. }
 cbn [andb] in S.
 rewrite andb_true_iff,!forallb_forall in S. destruct S as [A C].
 split.
 - intros j b J L0 M. exact (A _ (member _ _ _ J L0 M)).
 - intros j b [_ [J _]] K. specialize (C _ K).
   replace (683+j-683) with j in C by lia. now rewrite J in C.
Qed.

Local Open Scope R_scope.
Definition ht t x z := real32 (H.height t x z).
Definition real_cell a x z :=
 exists q, E.projected a (IZR x) q (IZR z) /\ -8192<=q<=8192 /\
  finite32 (H.height a x z) /\ -1/8<=ht a x z-q<=1/8.
Lemma projected d i a x z : P.all_faces d -> R0.cell d i a x z ->
 real_cell a x z.
Proof. intros A (I&T&U&V). exact (RoadPoll.heights _ _ _ _ _ A I T U V). Qed.
Definition cap := -7755829/2000.
Lemma small a x z : real_cell a x z -> ht a x z<=cap+1/5 -> (z<= -900)%Z ->
 low a=true.
Proof.
 intros (y&Q&_&_&P0) T U. destruct (G.project _ _ _ _ Q) as [_ [Y [Z0 _]]].
 unfold G.spans in Y,Z0. apply IZR_le in U. unfold low,cap in *. rewrite andb_true_iff,!Z.leb_le.
 split;[|apply le_IZR;lra].
 destruct (Z_le_dec (B.low B.y a) (-3878));[assumption|].
 assert (A:(-3877<=B.low B.y a)%Z) by lia. apply IZR_le in A. lra.
Qed.

Lemma lip d j t X Z0 : inventory d -> D.is_face D.upward d j t ->
 In (683+j)%Z L.rails -> real_cell t X Z0 ->
 (-1777>=Z0)%Z /\ -3931-1/8<=ht t X Z0<= -3638+1/8 /\
 1000*ht t X Z0+95*IZR Z0<= -3995295+125.
Proof.
 intros [_ [K _]] [_ [V _]] N (y&Q&_&_&A).
 unfold rails in K. rewrite forallb_forall in K. specialize (K _ N).
 replace (683+j-683)%Z with j in K by lia. rewrite V in K.
 unfold target,grade in K. rewrite !andb_true_iff,!Z.leb_le in K.
 destruct K as [[[L M] U] J]. apply IZR_le in L,M,U,J.
 destruct (G.project _ _ _ _ Q) as [_ [Y [Z1 B0]]].
 specialize (B0 0%Z 95%Z 1000%Z). unfold G.spans in Y,Z1,B0.
 split;[apply Z.le_ge;apply le_IZR;lra|split;lra].
Qed.
Lemma lower d i a x z : inventory d -> D.is_face D.upward d i a ->
 live a=true -> real_cell a x z -> -4202910-125<=1000*ht a x z+95*IZR z.
Proof.
 intros [K _] I N (y&Q&_&_&A).
 unfold terrain in K. rewrite forallb_forall in K.
 specialize (K _ (D.member _ _ _ _ I)).
 cbn beta iota in K. rewrite N in K.
 apply orb_true_iff in K as [K|K];[discriminate|].
 unfold grade in K. apply Z.leb_le,IZR_le in K.
 destruct (G.project _ _ _ _ Q) as [_ [_ [_ V]]].
 specialize (V 0%Z 95%Z 1000%Z). unfold G.spans in V. lra.
Qed.
(** Actual binary32 gap subtraction, including both strict guards.
    The Y values are those used in the two compared queries. *)
Lemma gap f g delta :
 finite32 f -> finite32 g -> -16384<=real32 f<=16384 -> -16384<=real32 g<=16384 ->
 delta<real32 (Float32.sub f g) -> delta-1/64<real32 f-real32 g.
Proof.
 intros A B0 X Y J. pose proof (proj2 (Return1191.minus18 f g A B0 ltac:(lra))). lra.
Qed.
Definition legal y := finite32 y /\ -8192<=real32 y<=8192.
Definition grab t X Z0 y :=
 legal y /\ 100<real32 (Float32.sub (H.height t X Z0) y).
Definition timer d := forall i j a t x z X Z0 y poll,
 R0.cell d i a x z -> live a=true -> R0.cell d j t X Z0 ->
 In (683+j)%Z L.rails -> grab t X Z0 y -> legal poll ->
 500<real32 (Float32.sub poll (H.height a x z)) ->
 392<real32 poll-real32 y+95/1000*(IZR z-IZR Z0) /\
 (real32 poll-real32 y<=76 -> (3320<z-Z0)%Z) /\
 (real32 poll-real32 y<=304 -> (920<z-Z0)%Z) /\
 (real32 poll-real32 y<=380 -> (120<z-Z0)%Z).
Lemma clock d : inventory d -> P.all_faces d -> timer d.
Proof.
 intros M F i j a t x z X Z0 y poll A U T N [[Y Y0] C] [P0 V] G0.
 pose proof (projected _ _ _ _ _ F A) as R.
 pose proof (projected _ _ _ _ _ F T) as Q.
 pose proof (lower _ _ _ _ _ M (proj1 A) U R) as D0.
 destruct (lip _ _ _ _ _ M (proj1 T) N Q) as [_ [_ D1]].
 destruct R as (r&_&RR&RF&RE). destruct Q as (q&_&QR&QF&QE).
 unfold ht in *. pose proof (gap _ _ _ QF Y ltac:(lra) ltac:(lra) C) as G1.
 pose proof (gap _ _ _ P0 RF ltac:(lra) ltac:(lra) G0) as G2.
 assert (B0:392<real32 poll-real32 y+95/1000*(IZR z-IZR Z0)) by lra.
 split;[lra|]. split;[|split];intro;apply lt_IZR;rewrite minus_IZR;lra.
Qed.

(** Each whole-face affine inequality can be reused for every travel
    radius. For uphill motion the positive Z term costs nothing. *)
Lemma pair_gap a b x z X Z0 c u v r :
 real_cell a x z -> real_cell b X Z0 ->
 existsb (sep a b c u v) dirs=true ->
 0<=r -> -r<=IZR X-IZR x<=r -> IZR Z0-IZR z<=r ->
 10000*(ht a x z-ht b X Z0)<=IZR c+2500+IZR v*r /\
 ((Z0<=z)%Z -> 10000*(ht a x z-ht b X Z0)<=IZR c+2500+IZR u*r).
Proof.
 intros (y&S&_&_&Q) (Y&T&_&_&P0) K R A B0.
 apply existsb_exists in K as ([p q]&_&K).
 destruct (G.project _ _ _ _ S) as [_ [_ [_ S0]]].
 destruct (G.project _ _ _ _ T) as [_ [_ [_ T0]]].
 specialize (S0 p q 10000%Z). specialize (T0 p q 10000%Z).
 unfold sep in K. rewrite !andb_true_iff,!Z.leb_le in K.
 destruct K as [[[K J] M] O]. apply IZR_le in K,J,M,O.
 rewrite plus_IZR in M. rewrite minus_IZR in O. unfold G.spans in S0,T0.
 assert (E0:IZR p*(IZR X-IZR x)<=IZR (Z.abs p)*r).
 { destruct (Z.abs_spec p) as [[L0 L1]|[L0 L1]];rewrite L1;
   [apply IZR_le in L0|apply IZR_lt in L0; rewrite opp_IZR];nra. }
 split;[nra|]. intro L0. apply IZR_le in L0. nra.
Qed.
(** n complete updates followed by quarter q of the next one.
    Ignore sub-update descent after terminal speed is reached. *)
Local Open Scope Z_scope.
Definition elapsed n q := 4*n+q.
Definition loss n q := -NearFinish.rise 0 n + (if n <? 19 then n*q else 0).
Definition limits n q :=
 let k:=elapsed n q in let h:=10000*loss n q in
 (h<1380000+2100*(8*k+101) -> k<=45) /\
 (h<4900+2530*(8*k+40) -> k<=23) /\
 (h<4900+1990*(8*k+40) -> k<=20) /\
 (h<4900+1014*(8*k+40) -> k<=13) /\
 (h<4900+400*(8*k+40) -> k<=8) /\
 (h<4900+2530*(4*k+10) -> k<=13) /\
 (h<4900+1990*(4*k+10) -> k<=12).
Lemma timing n q : 0<=n -> 1<=q<=4 -> loss n q<294 ->
 0<=loss n q /\ elapsed n q<=50 /\ limits n q.
Proof.
 intros A B0 D0.
 assert (S: n<=12).
 { unfold loss,NearFinish.rise in D0. change ((0+78)/4) with 19 in D0.
   destruct (n <? 19) eqn:M.
   - apply Z.ltb_lt in M. rewrite Z.min_l in D0 by lia. nia.
   - apply Z.ltb_ge in M. rewrite Z.min_r in D0 by lia. lia. }
 unfold limits,loss,elapsed,NearFinish.rise in *.
 change ((0+78)/4) with 19 in *.
 rewrite Z.min_l in * by lia. rewrite (proj2 (Z.ltb_lt n 19) ltac:(lia)) in *.
 assert (K:n=0 \/ n=1 \/ n=2 \/ n=3 \/ n=4 \/ n=5 \/ n=6 \/ n=7 \/ n=8 \/ n=9 \/ n=10 \/ n=11 \/ n=12) by lia.
 destruct K as [K|[K|[K|[K|[K|[K|[K|[K|[K|[K|[K|[K|K]]]]]]]]]]]]; subst n; lia.
Qed.
Local Open Scope R_scope.
Definition first d i a x z := R0.cell d i a x z /\
 ~ In (683+i)%Z L.rails /\ ht a x z<=cap.
Definition window t X Z0 y :=
 grab t X Z0 y /\ H.accepts_floor (Float32.add y (single_int 160)) (H.height t X Z0).
Definition contact d j b u v y := R0.cell d j b u v /\ live b=true /\ ht b u v<real32 y.
Definition span x z u v r :=
 -r<=IZR u-IZR x<=r /\ -r<=IZR v-IZR z<=r.
Definition mask j n q :=
 let k:=elapsed n q in
 (k<=23 /\ (j<= -6450 -> k<=20))%Z.
Definition road_times d x z u v y n q :=
 let k:=elapsed n q in
 forall j b, contact d j b u v y ->
 mask u n q /\
 ((v<=z)%Z -> (k<=13 /\ (u<= -6450 -> k<=8))%Z) /\
 (span x z u v (IZR (4*k+10)) -> (k<=13 /\ (u<= -6450 -> k<=12))%Z).
(** 38 cells for the departure, 2 for coordinate conversions and
    8 per airborne quarter. All limits are on corrected net travel.
    The 61 cells cover the 60-unit wall normal offset and rounding. *)
Definition flight d := forall i a x z l t X Z0 u v n q y,
 first d i a x z -> R0.cell d l t X Z0 -> In (683+l)%Z L.rails ->
 window t X Z0 y -> span u v X Z0 61 ->
 (0<=n /\ 1<=q<=4)%Z ->
 real32 y<=ht a x z+1/5-IZR (loss n q) ->
 span x z u v (IZR (8*elapsed n q+40)) ->
 (elapsed n q<=45)%Z /\ road_times d x z u v y n q.
Lemma query t X Z0 y : real_cell t X Z0 -> ht t X Z0<=0 -> window t X Z0 y ->
 ht t X Z0 <= real32 y+23903/100.
Proof.
 intros (r&_&A&F&V) Neg [[[Y J] J0] K].
 destruct (exact_int 160 ltac:(lia)) as [Q G0].
 destruct (P.plus15 _ _ Y G0 ltac:(lra)) as [_ P0].
 unfold ht in *. pose proof (gap _ _ _ F Y ltac:(lra) ltac:(lra) J0).
 pose proof (H.rise_ok (Float32.add y (single_int 160)) (H.height t X Z0) ltac:(lra) F ltac:(lra) K). lra.
Qed.
Lemma near_times d a x z u v y n q :
 real_cell a x z -> P.all_faces d -> ht a x z<=cap ->
 (forall j b,D.is_face D.upward d j b -> live b=true -> low b=true -> pair a b=true) ->
 (v<= -900)%Z -> real32 y<=ht a x z+1/5-IZR (loss n q) ->
 span x z u v (IZR (8*elapsed n q+40)) ->
 (0<=elapsed n q)%Z -> (0<=loss n q)%Z -> limits n q ->
 road_times d x z u v y n q.
Proof.
 intros A F C W V Y [R S] K D0 T.
 unfold road_times. cbv zeta. intros j b (J&L0&H0).
 pose proof (projected _ _ _ _ _ F J) as B0.
 apply IZR_le in D0.
 pose proof (small _ _ _ B0 ltac:(lra) V) as U.
 specialize (W _ _ (proj1 J) L0 U).
 unfold pair in W. rewrite andb_true_iff,orb_true_iff,Z.ltb_lt in W.
 destruct W as [Wide Narrow].
 assert (West:(u<= -6450)%Z -> existsb (sep a b 400 400 1990) dirs=true).
 { intro J0. destruct Narrow as [N|N];[|exact N].
   destruct B0 as (b0&Q&_). destruct (G.project _ _ _ _ Q) as [X0 _].
   unfold G.spans in X0. apply IZR_lt in N. apply IZR_le in J0. lra. }
 unfold mask,limits in *. cbv zeta in *.
 set (k:=elapsed n q) in *. set (h:=loss n q) in *.
 destruct T as [_ [P1 [P2 [P3 [P4 [P5 P6]]]]]].
 pose proof (pair_gap _ _ _ _ _ _ _ _ _ (IZR (8*k+40)) A B0 Wide ltac:(apply IZR_le;lia) R (proj2 S)) as [G1 G2].
 split.
 - split.
   + apply P1. apply lt_IZR. repeat first [rewrite plus_IZR | rewrite mult_IZR]. repeat first [rewrite plus_IZR in G1 | rewrite mult_IZR in G1]. lra.
   + intro W0. apply P2.
     pose proof (proj1 (pair_gap _ _ _ _ _ _ _ _ _ (IZR (8*k+40)) A B0 (West W0) ltac:(apply IZR_le;lia) R (proj2 S))) as M.
     apply lt_IZR. repeat first [rewrite plus_IZR | rewrite mult_IZR]. repeat first [rewrite plus_IZR in M | rewrite mult_IZR in M]. lra.
 - split.
   + intro O. split.
     * apply P3. specialize (G2 O). apply lt_IZR. repeat first [rewrite plus_IZR | rewrite mult_IZR]. repeat first [rewrite plus_IZR in G2 | rewrite mult_IZR in G2]. lra.
     * intro W0. apply P4.
       pose proof (proj2 (pair_gap _ _ _ _ _ _ _ _ _ (IZR (8*k+40)) A B0 (West W0) ltac:(apply IZR_le;lia) R (proj2 S)) O) as M.
       apply lt_IZR. repeat first [rewrite plus_IZR | rewrite mult_IZR]. repeat first [rewrite plus_IZR in M | rewrite mult_IZR in M]. lra.
   + intros [R1 S1]. split.
     * apply P5. pose proof (proj1 (pair_gap _ _ _ _ _ _ _ _ _ (IZR (4*k+10)) A B0 Wide ltac:(apply IZR_le;lia) R1 (proj2 S1))) as M.
       apply lt_IZR. repeat first [rewrite plus_IZR | rewrite mult_IZR]. repeat first [rewrite plus_IZR in M | rewrite mult_IZR in M]. lra.
     * intro W0. apply P6.
       pose proof (proj1 (pair_gap _ _ _ _ _ _ _ _ _ (IZR (4*k+10)) A B0 (West W0) ltac:(apply IZR_le;lia) R1 (proj2 S1))) as M.
       apply lt_IZR. repeat first [rewrite plus_IZR | rewrite mult_IZR]. repeat first [rewrite plus_IZR in M | rewrite mult_IZR in M]. lra.
Qed.
Lemma safe d : inventory d -> P.all_faces d -> flight d.
Proof.
 intros M F i a x z l t X Z0 u v n q y [I [Out S]] T N W [AX AZ] [A B0] Y R.
 pose proof (projected _ _ _ _ _ F I) as CI.
 pose proof (projected _ _ _ _ _ F T) as CT.
 destruct (lip _ _ _ _ _ M (proj1 T) N CT) as [TZ [[TY TY1] _]].
 pose proof (query _ _ _ _ CT ltac:(lra) W) as H0.
 assert (D0:(loss n q < 294)%Z) by (apply lt_IZR;unfold cap in S;lra).
 destruct (timing _ _ A B0 D0) as [Loss [Late Times]].
 assert (K:(0<=elapsed n q)%Z) by (unfold elapsed;lia).
 assert (V:(v<= -900)%Z /\ (z<= -900)%Z).
 { destruct R as [_ R]. apply IZR_le in Late. apply Z.ge_le,IZR_le in TZ.
   rewrite plus_IZR,mult_IZR in R. split;apply le_IZR;lra. }
 pose proof (small _ _ _ CI ltac:(lra) (proj2 V)) as U.
 destruct (lookup _ _ _ M (proj1 I) U Out) as [J L0].
 split;[|exact (near_times _ _ _ _ _ _ _ _ _ CI F S J (proj1 V) Y R K Loss Times)].
 destruct R as [R1 R2].
 assert (RX:-IZR (8*elapsed n q+101)<=IZR X-IZR x<=IZR (8*elapsed n q+101)).
 { rewrite plus_IZR in R1. rewrite plus_IZR. lra. }
 assert (RZ:IZR Z0-IZR z<=IZR (8*elapsed n q+101)).
 { rewrite plus_IZR in R2. rewrite plus_IZR. lra. }
 pose proof (proj1 (pair_gap _ _ _ _ _ _ _ _ _ (IZR (8*elapsed n q+101))
   CI CT (L0 _ _ (proj1 T) N) ltac:(apply IZR_le;lia) RX RZ)) as G0.
 apply (proj1 Times). apply lt_IZR. repeat first [rewrite plus_IZR | rewrite mult_IZR].
 repeat first [rewrite plus_IZR in G0 | rewrite mult_IZR in G0]. lra.
Qed.

Local Transparent D.whole D.group bases.
Lemma maps : inventory E.jp /\ inventory E.us.
Proof.
 unfold inventory. split.
 - split. + vm_compute. reflexivity.
   + split. * vm_compute. reflexivity.
     * vm_compute. reflexivity.
 - split. + vm_compute. reflexivity.
   + split. * vm_compute. reflexivity.
     * vm_compute. reflexivity.
Qed.

Definition boundary := ClimbLedge.source=true /\ AirLip.source=true /\
 timer E.jp /\ timer E.us /\ flight E.jp /\ flight E.us.
Theorem checked : boundary.
Proof.
 destruct P.checked as [J U]. destruct maps as [A B0].
 exact (conj ClimbLedge.source_ok (conj AirLip.source_ok
  (conj (clock _ A J) (conj (clock _ B0 U) (conj (safe _ A J) (safe _ B0 U)))))).
Qed.
End LedgeFlight.
Theorem ledge_flight_checked : LedgeFlight.boundary.
Proof. exact LedgeFlight.checked. Qed.

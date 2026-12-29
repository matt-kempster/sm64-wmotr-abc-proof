(** Shift the landing toward 894 / 1050. Distinguish a first pair,
    a subsequent departure west of the road and a flight to 1585.
    These local results do not assert reachability of the incoming fall. *)
From Coq Require Import List ZArith Bool Lia Reals Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats IEEE754_extra Integers.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource GroundSpeed
 EarlyGround T11Ground T11Facing SlideSpeed ChargeLimit Oblique982 FrontData
 RorySteering RoryCosine RoryThird Brake868 FreshSlide AirSteering Before1190
 PinSpeed PinGap PinLastWall PinLanding Departure1040 SkipPin SkipDistance.
Import ListNotations PSSMesh.
Module PinShift.
Module P := PinSpeed.
Module L := PinLastWall.
Module G := PinGap.
Module K := RorySteering.
Module O := Oblique982.
Module F := T11Facing.
Module D := Departure1040.
Module B := Brake868.
Module T := T11Ground.
Module C := ChargeLimit.

Local Open Scope R_scope.
(** First pair at the proposed point. West and downhill velocities
    are positive magnitudes. The grade is the same on 1220 and 1541. *)
Definition valid p := finite32 p /\ -4000<=real32 p<=4000.
Definition step p w := P.move p w (single_int (-1)).
Lemma advance p w : valid p -> finite32 w -> 0<=real32 w<=512 ->
 -7/10000<=real32 (step p w)-real32 p+P.grade*real32 w/4<=7/10000.
Proof.
 intros [H U] V S. destruct (exact_int (-1) ltac:(lia)) as [E J].
 change (real32 (single_int (-1))= -1) in E.
 destruct (P.step p w _ H U V S J ltac:(rewrite E;lra)) as [_ Q].
 rewrite E in Q. unfold step. lra.
Qed.
Definition window := forall h x z w d,
 valid x -> valid z -> finite32 w -> 0<=real32 w<=512 ->
 finite32 d -> 0<=real32 d<=512 ->
 G.test h (step x w) (step z d) ->
 real32 x<=1456+P.grade*real32 w/4+7/10000 /\
 real32 z<= -2810+P.grade*real32 d/4+7/10000 /\
 (real32 d<=5101/100 -> real32 z< -27973/10) /\
 (real32 w<=25 -> real32 x<14623/10).
Lemma window_ok : window.
Proof.
 intros h x z w d A B0 V W U R (_&_&X&Z0&_).
 pose proof (advance _ _ A V W). pose proof (advance _ _ B0 U R).
 unfold P.grade in *. repeat split;lra.
Qed.

(** Count only the quarters after the first pair, before the first
    crossing of X=1456. Permit arbitrarily large corrections to the east. *)
Inductive road (w origin:float32) : Z -> float32 -> Prop :=
 | begin_road : road w origin 0%Z origin
 | onward n x y : road w origin n x -> valid x ->
   real32 (step x w)<=real32 y -> road w origin (n+1)%Z y.

Lemma after w origin n y : finite32 w -> 0<=real32 w<=512 ->
 road w origin n y ->
 real32 origin-IZR n*(P.grade*real32 w/4+7/10000)<=real32 y.
Proof.
 intros V W H. induction H as [|n x y H I J U].
 - change (IZR 0) with 0. lra.
 - pose proof (advance _ _ J V W). rewrite plus_IZR. lra.
Qed.
Definition threshold (h:bool) := if h then 19978/100 else 9589/100.
Definition escape := forall h x z w n y,
 G.test h x z -> finite32 w -> 0<=real32 w<=512 ->
 (1<=n<=3)%Z -> road w (G.X h x z) n y -> real32 y<1456 ->
 (n=1%Z -> threshold h<real32 w) /\
 ((n<=2)%Z -> (if h then 9989/100 else 4794/100)<real32 w) /\
 (if h then 6659/100 else 3196/100)<real32 w.
Lemma escape_ok : escape.
Proof.
 intros h x z w n y H V W N U Y.
 destruct (G.pushes _ _ _ H) as [_ [_ [Q _]]].
 pose proof (after _ _ _ _ V W U) as R.
 assert (A:n=1%Z \/ n=2%Z \/ n=3%Z) by lia.
 unfold P.grade in R. unfold threshold.
 destruct A as [-> | [-> | ->]]; destruct h; unfold G.r,G.radius in Q;
   repeat split;try (intros;exfalso;lia);intros;lra.
Qed.
Local Open Scope Z_scope.
(** Use the actual PSS inactive floor triangle at the exit. Check
    separation from live support independently below. *)
Definition bottom : triangle :=
 ((8192,-8191,-8191),(-8191,-8191,-8191),(-8191,-8191,8192)).
Definition bounce : triangle :=
 ((-6869,-4034,-1778),(-6869,-4490,3047),(-5845,-4490,3047)).
Definition mesh d :=
 L.local_mesh d /\ B.decode d 969=Some bottom /\ face d 1585=Some bounce.
Definition finish x y z :=
 match Float32.to_int x,Float32.to_int z with
 | Some a,Some b =>
   let i:=Int.signed a in let j:=Int.signed b in
   (0 <? i) && (i <? 1456) && (-2810 <? j) && (j <? -1719) &&
   EarlyGround.inside i j bottom &&
   Float32.cmp Clt (Float32.add (Before1190.height_at bottom i j) (single_int 100)) y
 | _,_ => false end.
Definition gap d := forall x y z, (0<x<1456)%R -> (-2810<z< -1719)%R ->
 ~RoryThird.live d x y z.
Lemma gap_ok d : RoryThird.floors d=true -> gap d.
Proof.
 intros H x y z [A B0] W S.
 pose proof (RoryThird.support d H x y z S A W). lra.
Qed.

(** Trace actual ground queries at the two wall heights, under the
    local pair-only contact assumption of PinLanding. *)
Definition snap f x y z :=
 match L.ground f x z with
 | Some h => if Float32.cmp Cle y (Float32.add h (single_int 100))
             then Some (x,h,z) else None
 | _ => None end.
Definition pos := (float32*float32*float32)%type.
Definition hop dx dz (p:option pos) :=
 match p with
 | Some (x,y,z) =>
   let a:=P.move x dx D.one in let b:=P.move z dz D.one in
   match L.hits false a y b with
   | (true,true) =>
     let u:=G.X false a b in let v:=G.Zout false a b in
     match L.hits true u y v with
     | (false,false) => snap true u y v
     | _ => None end
   | _ => None end
 | _ => None end.
Definition drift f dx dz (p:option pos) :=
 match p with
 | Some (x,y,z) =>
   let a:=P.move x dx D.one in let b:=P.move z dz D.one in
   if L.clear a y b then snap f a y b else None
 | _ => None end.
Definition leave dx dz (p:option pos) :=
 match p with
 | Some (x,y,z) =>
   let a:=P.move x dx D.one in let b:=P.move z dz D.one in
   let u:=G.front false b in let v:=G.front true u in
   match L.hits false a y b,L.hits true a y u with
   | (true,false),(true,false) =>
     if finish a y v then Some (L.bits a,L.bits y,L.bits v,L.bits (speed32 dx dz))
     else None
   | _,_ => None end
 | _ => None end.
Definition dir table a := nth_error (F.dirs table) (RoryCosine.bin a).
(** Parameterize the incoming sideways component. Airborne butt slide
    uses zero. Ordinary freefall may add up to ten. *)
Definition with_side table x z v side yaw mag turn (extra:bool) :=
 match dir table yaw,dir table (yaw+16384),dir table turn,L.ground true x z with
 | Some (Init_float32 a,Init_float32 c), Some (Init_float32 b,Init_float32 e),
   Some (Init_float32 i,Init_float32 j), Some h =>
   let start:=if L.clear x h z then Some (x,h,z) else None in
   let u:=AirSteering.component a b v side in
   let w:=AirSteering.component c e v side in
   let r:=O.rot u w mag i in
   let s:=Float32.sub w (Float32.mul (Float32.mul (Float32.mul r mag) i) O.turn) in
   let loss:=O.factor mag j in
   let out:=fun t g=>Float32.mul
       (Float32.add (C.normed (speed32 u w) (speed32 r s) t) g) loss in
   let '(_,_,nz):=normal L.end_floor in
   let gravity:=Float32.mul (single_int 10) (FrontData.mul_i (FrontData.fac L.end_floor) nz) in
   let dx:=out r (word 0) in let dz:=out s gravity in
   let q:=hop dx dz start in
   leave dx dz (if extra then drift false dx dz (drift true dx dz q) else q)
 | _,_,_,_ => None end.
Definition line table x z v := with_side table x z v (single_int 10).
Definition examples t :=
 line t (word 1152829440) (word 3308232192) (word 1106546524) (-19712) D.one 0 true =
   Some (1152778200,3304248159,3308027904,1107344031) /\
 line t (word 1152829440) (single_int (-2806)) (single_int 36) (-24368) (word 0) 0 true =
   Some (1152777778,3304255516,3308027904,1108629908) /\
 line t (single_int 1460) (single_int (-2808)) (single_int 130) (-24368) D.one 8192 false =
   Some (1152764148,3304248159,3308027904,1124219099).
Lemma roads : FreshSlide.good (Int.repr (-32768)) (Int.repr (-19712)) = true.
Proof. vm_compute;reflexivity. Qed.
Lemma jp : mesh EarlyGround.jp /\ examples F.jp.
Proof.
 split; [split;[exact (proj1 L.local_jp)|split;vm_compute;reflexivity]|].
 unfold examples. split; [vm_compute;reflexivity|split;vm_compute;reflexivity].
Qed.
Lemma us : mesh EarlyGround.us /\ examples F.us.
Proof.
 split; [split;[exact (proj1 L.local_us)|split;vm_compute;reflexivity]|].
 unfold examples. split; [vm_compute;reflexivity|split;vm_compute;reflexivity].
Qed.
Local Open Scope R_scope.
(** Even allowing every air direction, the +130 example cannot get
    to the scheduled bounce. Include slow air ticks and partial steps. *)
Lemma distance table o v V n j s x z :
 K.result table -> 0<=real32 v<=V -> 40<=V -> SkipPin.air table o v n j s x z ->
 0<=IZR n /\ 0<=real32 s<=V+4/25*IZR n /\ -x<=SkipDistance.travel V (IZR n).
Proof.
 intros [H [A _]] U W L0. induction L0 as
   [|n j s x z w u a c f B0 IH G0 J F0];unfold SkipDistance.travel in *.
 - repeat split;lra.
 - destruct IH as [N [Q R]].
   assert (P0:0<=real32 u<=V+4/25*(IZR n+1)).
   { destruct G0 as [G0|[G0 [G1 G2]]]; [destruct (A _ _ _ _ G0) as [_ [G1 [G2 [G3 _]]]]|];lra. }
   destruct (H _ _ _ J) as [_ [A0 _]].
   assert (P1:0<=f*real32 u<=real32 u) by nra.
   assert (P2: -real32 u<=f*real32 u*real32 a) by nra.
   rewrite plus_IZR. repeat split;nra.
Qed.
Definition reach table := forall o v n j s x z u r h t,
 0<=real32 v<=131 -> SkipPin.air table o v n j s x z ->
 (n<=40)%Z -> 1450<=u -> EarlyGround.projected bounce r h t ->
 1923<=u+x-r.
Lemma reach_ok table : K.result table -> reach table.
Proof.
 intros T0 o v n j s x z u r h t V A N U (a&b&c&A0&B0&C0&S&X&Y&Z0).
 pose proof (B.linear_bounds B.px bounce _ _ _ A0 B0 C0 S) as R.
 change (B.value B.px bounce a b c=r) in X. rewrite X in R.
 destruct R as [_ R]. change (r<= -5845) in R.
 destruct (distance _ _ _ 131 _ _ _ _ _ T0 V ltac:(lra) A) as [D0 [_ E]].
 unfold SkipDistance.travel in E. apply IZR_le in N. nra.
Qed.
(** A higher-speed lower pair, with the later flight screened in the
    separate calculator. Negative stick angle, positive cosine. *)
Definition long_launch t :=
 line t (single_int 1494) (single_int (-2786)) (word 1133609472) (-23572)%Z
    D.one (-3376)%Z false = Some (1152509832,3304248159,3308027904,1133625450)%Z.
Lemma fast : long_launch F.jp /\ long_launch F.us /\
 FreshSlide.good (Int.repr (-32768)) (Int.repr (-23572))=true.
Proof. split;[vm_compute;reflexivity|split;vm_compute;reflexivity]. Qed.
(** Position changes alone, covering the measured sample 537 slide
    vector and both shifted landing candidates. Bound both rotations, renormalization and the loss on X.
    Use the effective stick cosine (after the backwards-input scaling). *)
Definition turn_term z m t := Float32.mul (Float32.mul (Float32.mul z m) t) O.turn.
Definition second x z m t := Float32.sub z (turn_term (O.rot x z m t) m t).
Definition horizontal x z m t f :=
 let a:=O.rot x z m t in
 let b:=second x z m t in
 let n:=C.normed (speed32 x z) (speed32 a b) a in
 Float32.mul (Float32.add n (word 0)) (O.factor m f).
Lemma term z m t f k : O.stick m t f -> finite32 z ->
 -k<=real32 z<=k -> 0<=k<=57 ->
 finite32 (turn_term z m t) /\
 -(k*51/1000+1/100)<=real32 (turn_term z m t)<=k*51/1000+1/100.
Proof.
 intros [Fm [M [Ft [Ff U]]]] H Z0 K0.
 unfold C.squares in U. assert (S: -1001/1000<=real32 t<=1001/1000) by nra.
 assert (D0: -k<=real32 z*real32 m<=k) by nra.
 destruct (T.mul13 _ _ H Fm ltac:(lra)) as [A [_ R]].
 assert (E: -(k+1/2048)*(1001/1000)<=real32 (Float32.mul z m)*real32 t
             <=(k+1/2048)*(1001/1000)) by nra.
 destruct (T.mul13 _ _ A Ft ltac:(lra)) as [J [_ L0]].
 assert (P0:real32 O.turn=13421773/268435456) by reflexivity.
 destruct (T.mul13 _ O.turn J ltac:(vm_compute;reflexivity)
   ltac:(rewrite P0;lra)) as [F0 [_ Y]].
 rewrite P0 in Y. unfold turn_term. split;[exact F0|lra].
Qed.
Local Transparent Float32.sub.
Lemma rotated x z m t f : O.stick m t f -> finite32 x -> finite32 z ->
 -24<=real32 x<= -15 -> -57<=real32 z<= -49 ->
 let a:=O.rot x z m t in let b:=second x z m t in
 finite32 a /\ -27<=real32 a<= -12 /\ finite32 b /\ -59<=real32 b<= -47 /\
 -3<=real32 a-real32 x<=3 /\ -3/2<=real32 b-real32 z<=3/2.
Proof.
 intros H X Z0 U V a b.
 destruct (term _ _ _ _ 57 H Z0 ltac:(lra) ltac:(lra)) as [I Q].
 destruct (T.plus13 _ _ X I ltac:(lra)) as [A [_ W]].
 change (finite32 a) in A. assert (M: -3<=real32 a-real32 x<=3) by
   (unfold a,O.rot;unfold turn_term in *;lra).
 destruct (term _ _ _ _ 27 H A ltac:(lra) ltac:(lra)) as [J R].
 set (d:=turn_term a m t) in *.
 pose proof (T.round8 (real32 z-real32 d) ltac:(lra)) as B0.
 pose proof (Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan mode_NE z d Z0 J) as E.
 assert (Bound:Rabs (rn (real32 z-real32 d))<huge) by (apply Rabs_lt;pose proof huge_size;lra).
 fold rn in E. rewrite Rlt_bool_true in E by exact Bound.
 destruct E as [G0 [F0 _]]. change (real32 b=rn (real32 z-real32 d)) in G0.
 split;[exact A|]. split;[lra|]. split;[exact F0|lra].
Qed.
Lemma positive x z : small_speed x -> small_speed z -> 0<=real32 (speed32 x z).
Proof.
 intros X Z0. rewrite (speed_formula _ _ X Z0).
 destruct (exact_int 0 ltac:(lia)) as [E _].
 rewrite <- E at 1. rewrite <- rn_repr. apply rn_le. rewrite E. apply sqrt_pos.
Qed.
Lemma normalize old new a : 50<=real32 old<=63 -> 48<=real32 new<=65 ->
 real32 old<=11/10*real32 new ->
 finite32 a -> -27<=real32 a<= -12 ->
 finite32 (C.normed old new a) /\ -30<=real32 (C.normed old new a)<= -1.
Proof.
 intros U V Rate J W.
 assert (Y: -1701<=real32 a*real32 old<= -600) by nra.
 destruct (T.mul13 a old J (C.notzero old ltac:(lra)) ltac:(lra)) as [A [_ R]].
 set (p:=Float32.mul a old) in *.
 assert (Z0:real32 new<>0) by lra.
 set (q:=real32 p / real32 new).
 assert (Q:q*real32 new=real32 p) by (unfold q;field;assumption).
 assert (L0: -299/10<=q<= -2) by nra.
 pose proof (C.r10 q ltac:(lra)) as D0.
 pose proof (Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan mode_NE p new Z0) as E.
 fold rn in E. fold real32 in E. fold q in E.
 assert (Bound:Rabs (rn q)<huge) by (apply Rabs_lt;pose proof huge_size;lra).
 rewrite Rlt_bool_true in E by exact Bound.
 destruct E as [I [G0 _]]. change (real32 (C.normed old new a)=rn q) in I.
 split;[exact (eq_trans G0 A)|lra].
Qed.
Lemma steering x z m t f : O.stick m t f -> finite32 x -> finite32 z ->
 -24<=real32 x<= -15 -> -57<=real32 z<= -49 ->
 finite32 (horizontal x z m t f) /\ -31<=real32 (horizontal x z m t f)<=0.
Proof.
 intros H X Z0 U V.
 destruct (rotated _ _ _ _ _ H X Z0 U V) as [A [J [B0 [Q [DA DB]]]]].
 set (a:=O.rot x z m t) in *. set (b:=second x z m t) in *.
 assert (SX:small_speed x) by (split;[exact X|lra]).
 assert (SZ:small_speed z) by (split;[exact Z0|lra]).
 assert (SA:small_speed a) by (split;[exact A|lra]).
 assert (SB:small_speed b) by (split;[exact B0|lra]).
 assert (I:50<=real32 (speed32 x z)<=63).
 { pose proof (positive _ _ SX SZ). destruct (C.speed_err _ _ SX SZ) as [_ E].
   unfold C.squares in E. nra. }
 assert (R:48<=real32 (speed32 a b)<=65).
 { pose proof (positive _ _ SA SB). destruct (C.speed_err _ _ SA SB) as [_ E].
   unfold C.squares in E. nra. }
 assert (Rate: real32 (speed32 x z)<=11/10*real32 (speed32 a b)).
 { destruct (C.speed_err _ _ SX SZ) as [_ E1]. destruct (C.speed_err _ _ SA SB) as [_ E2].
   unfold C.squares in E1,E2.
   assert (P1: (real32 x-real32 a)*(real32 x+real32 a)<=153) by nra.
   assert (P2: (real32 z-real32 b)*(real32 z+real32 b)<=174) by nra.
   assert (P3: real32 (speed32 x z)*real32 (speed32 x z)
      <=real32 (speed32 a b)*real32 (speed32 a b)+328) by nra.
   nra. }
 destruct (normalize _ _ _ I R Rate A J) as [N L0].
 set (u:=C.normed (speed32 x z) (speed32 a b) a) in *.
 assert (E0:real32 (word 0)=0) by reflexivity.
 destruct (T.plus13 u (word 0) N ltac:(vm_compute;reflexivity) ltac:(rewrite E0;lra))
   as [E [_ G0]]. rewrite E0 in G0.
 assert (I0:95/100<=real32 (O.factor m f)<=101/100) by
   (pose proof (O.friction _ _ _ H);nra).
 assert (D0: -305/10<=real32 (Float32.add u (word 0))*real32 (O.factor m f)<= -1/2) by nra.
 destruct (T.mul13 _ _ E (C.notzero (O.factor m f) ltac:(lra))
     ltac:(lra)) as [F0 [_ P0]].
 unfold horizontal. fold a b u. split;[exact F0|lra].
Qed.

Definition blocked := forall x z m t f,
 O.stick m t f -> finite32 x -> finite32 z ->
 -24<=real32 x<= -15 -> -57<=real32 z<= -49 ->
 let w:=Float32.neg (horizontal x z m t f) in
 0<=real32 w<=31 /\
 forall h a b n y, G.test h a b -> (1<=n<=3)%Z ->
 road w (G.X h a b) n y -> 1456<=real32 y.
Lemma blocked_ok : blocked.
Proof.
 intros x z m t f H X Z0 U V w.
 destruct (steering _ _ _ _ _ H X Z0 U V) as [A B0].
 assert (I:0<=real32 w<=31) by (unfold w;rewrite neg_value;lra).
 split;[exact I|]. intros h a b n y J N L0.
 destruct (Rle_dec 1456 (real32 y)); [assumption|].
 destruct (escape_ok _ _ _ w _ _ J (neg_finite _ A) ltac:(lra) N L0 ltac:(lra))
   as [_ [_ K0]]. destruct h;lra.
Qed.

Local Open Scope Z_scope.
(** Two raw inputs under the stated camera yaws. All later air inputs
    in the calculator remain separate from this local result. *)
Definition raw :=
 PinLanding.valid (-55) (-124)=true /\ PinLanding.valid (-128) 93=true /\
 RoryCosine.bin (PinLanding.offset (-23572) (-3072) (-55) (-124))=RoryCosine.bin 16384 /\
 RoryCosine.bin (PinLanding.offset (-23572) (-4096) (-128) 93)=RoryCosine.bin (-3376).
Lemma raw_ok : raw.
Proof. unfold raw. split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;vm_compute;reflexivity]]. Qed.

(** A second restriction, independent of the X velocity. The small pair
    returns Z to at most -2785.99. To avoid passing -2810 on the final
    approach, the landing itself must already be very far downhill. *)
Local Open Scope R_scope.
Lemma lower_z x z : G.test false x z -> real32 (G.Zout false x z)<= -278599/100.
Proof.
 intros (A&B0&C0&D0&J&L0).
 destruct (P.offsets _ _ A B0 (P.box_ok _ _ C0 D0)) as [M [N [_ Q]]].
 destruct (G.delta _ _ M L0) as [U [V W]].
 destruct (G.delta _ _ N J) as [I [R S]].
 assert (H:real32 P.b=16777215/16777216) by reflexivity.
 assert (T0:real32 P.t= -3082883/536870912) by
   (change (-12331532 * /2147483648= -3082883/536870912);lra).
 assert (E:G.r false=24) by reflexivity.
 destruct (T.mul13 P.b _ ltac:(vm_compute;reflexivity) I ltac:(rewrite H;lra)) as [J0 [_ Y]].
 rewrite H in Y. destruct (T.plus13 _ _ B0 J0 ltac:(lra)) as [F0 [_ F1]].
 destruct (T.mul13 P.t _ ltac:(vm_compute;reflexivity) U ltac:(rewrite T0;lra)) as [S0 [_ S1]].
 rewrite T0 in S1. unfold G.Zout,G.front.
 destruct (T.plus13 _ _ F0 S0 ltac:(lra)) as [_ [_ Z1]]. lra.
Qed.
Definition fourth := forall x z d a b c,
 valid z -> finite32 d -> 0<=real32 d<=512 ->
 G.test false x (step z d) -> valid (G.Zout false x (step z d)) ->
 valid a -> valid b ->
 real32 a<=real32 (step (G.Zout false x (step z d)) d) ->
 real32 b<=real32 (step a d) -> real32 c<=real32 (step b d) ->
 -2810<=real32 c -> real32 z< -280199/100.
Lemma fourth_ok : fourth.
Proof.
 intros x z d a b c V F0 S H W A B0 U R P0 Z0.
 pose proof (lower_z _ _ H). destruct H as (_&_&_&N&_).
 pose proof (advance _ _ V F0 S). pose proof (advance _ _ W F0 S).
 pose proof (advance _ _ A F0 S). pose proof (advance _ _ B0 F0 S). lra.
Qed.

(** At yaw -28708 the forward and sideways Z coefficients are about
    -0.92563 and +0.37843. Work with explicit total error allowances
    per input, not an assumption of zero rounding. *)
Definition ca := 92563/100000.
Definition sa := 37843/100000.
Definition fall (h v z u w:R) :=
 exists f t, f*f+t*t<=10001/10000 /\
 u<=v-1349/1000+3/2*f /\ z-h*(ca*u-sa*10*t)-4/1000<=w.
Lemma gain h k r v z u w :
 fall h v z u w -> 0<=k -> 0<=r ->
 ((k*ca*3/2)*(k*ca*3/2)+(h*sa*10)*(h*sa*10))*10001/10000<=r*r ->
 z-w+(k-h)*ca*u-k*ca*v<=r-k*ca*1349/1000+4/1000.
Proof.
 intros (f&t&U&V&W) K0 R N.
 set (a:=k*ca*3/2) in *. set (b:=h*sa*10) in *.
 assert (Q:(a*f-b*t)*(a*f-b*t)<=(a*a+b*b)*10001/10000).
 { pose proof (Rmult_le_compat_l (a*a+b*b) _ _ ltac:(nra) U).
   pose proof (Rle_0_sqr (a*t+b*f)) as J. unfold Rsqr in J. nra. }
 assert (I:a*f-b*t<=r) by nra.
 pose proof (Rmult_le_compat_l (k*ca) _ _ ltac:(unfold ca;lra) V).
 unfold a,b in I. nra.
Qed.
Definition arch := forall v0 v1 v2 v3 v4 v5 z0 z1 z2 z3 z4 z5,
 v0<=58745/1000 -> -2547882/1000<=z0 ->
 fall 1 v0 z0 v1 z1 -> fall 1 v1 z1 v2 z2 -> fall 1 v2 z2 v3 z3 ->
 fall 1 v3 z3 v4 z4 -> fall (1/2) v4 z4 v5 z5 -> -280193/100<=z5.
Lemma arch_ok : arch.
Proof.
 intros v0 v1 v2 v3 v4 v5 z0 z1 z2 z3 z4 z5 V Z0 A B0 C0 D0 E.
 pose proof (gain _ (9/2) (7306/1000) _ _ _ _ A ltac:(lra) ltac:(lra) ltac:(unfold ca,sa;lra)).
 pose proof (gain _ (7/2) (6160/1000) _ _ _ _ B0 ltac:(lra) ltac:(lra) ltac:(unfold ca,sa;lra)).
 pose proof (gain _ (5/2) (5136/1000) _ _ _ _ C0 ltac:(lra) ltac:(lra) ltac:(unfold ca,sa;lra)).
 pose proof (gain _ (3/2) (4320/1000) _ _ _ _ D0 ltac:(lra) ltac:(lra) ltac:(unfold ca,sa;lra)).
 pose proof (gain _ (1/2) (2016/1000) _ _ _ _ E ltac:(lra) ltac:(lra) ltac:(unfold ca,sa;lra)).
 unfold ca in *. lra.
Qed.
Definition boundary :=
 P.source=true /\ O.code=true /\ C.source=true /\
 EarlyGround.drop_guards=true /\ PinLanding.roads /\
 FreshSlide.good (Int.repr (-32768)) (Int.repr (-19712))=true /\
 (mesh EarlyGround.jp /\ examples F.jp) /\ (mesh EarlyGround.us /\ examples F.us) /\
 gap EarlyGround.jp /\ gap EarlyGround.us /\
 (long_launch F.jp /\ long_launch F.us /\ FreshSlide.good (Int.repr (-32768)) (Int.repr (-23572))=true) /\
 raw /\ window /\ escape /\ blocked /\ arch /\ fourth /\ reach F.jp /\ reach F.us.
Theorem checked : boundary.
Proof.
 split;[exact P.source_ok|]. split;[exact O.code_checked|].
 split;[exact C.source_checked|]. split;[exact EarlyGround.drop_guards_ok|].
 split;[exact PinLanding.surface|]. split;[exact roads|].
 split;[exact jp|]. split;[exact us|].
 split;[exact (gap_ok _ RoryThird.jp_floors)|]. split;[exact (gap_ok _ RoryThird.us_floors)|].
 split;[exact fast|]. split;[exact raw_ok|]. split;[exact window_ok|]. split;[exact escape_ok|].
 split;[exact blocked_ok|]. split;[exact arch_ok|]. split;[exact fourth_ok|].
 split;[exact (reach_ok _ (proj1 K.checked))|exact (reach_ok _ (proj2 K.checked))].
Qed.
End PinShift.
Theorem pin_shift_checked : PinShift.boundary.
Proof. exact PinShift.checked. Qed.

(** Ordinary flight after the first rebound on floor 1591. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Source Mesh RailGate GroundSpeed T11Facing
 EarlyGround Plane32 Landing1494 BounceClock PinLastWall Flight1191
 T11Ground AirSteering RoryCosine RorySteering PinLate PinFeed SkipPinData Rebound14.
Import ListNotations PSSMesh.
Module Flight1591.
Module E := EarlyGround.
Module T := T11Facing.
Module S := RorySteering.
Module P := Plane32.
Module F := PinFeed.
Local Open Scope Z_scope.

Definition crest : triangle := ((5944,-112,4533),(5380,-139,4525),(5191,-245,5215)).
Definition mesh d := face d 1591=Some crest /\ face d 1541=Some PinLastWall.end_floor /\
 Rebound14.eligible d 1591=true.
Lemma surfaces : mesh E.jp /\ mesh E.us.
Proof. unfold mesh. repeat split;vm_compute;reflexivity. Qed.

(** A quarter of ordinary motion. The rebound consumed air update one.
    Gravity runs after every fourth subsequent quarter, even across
    the change to freefall. No ceiling, snap or other reset in between. *)
Definition height := P.at_height (P.make crest) 5231 5069.
Definition lift := Landing1494.rebound (Landing1494.next true (single_int 0)).
Definition gravity v :=
 let w:=Landing1494.next true v in
 if Float32.cmp Clt w (single_int (-75)) then single_int (-75) else w.
Fixpoint quarters (n:nat) (k:Z) (y v:float32) :=
 match n with
 | O => []
 | S n' =>
    let z:=Flight1191.air y v in
    (k,y,z)::quarters n' (k+1) z (if k mod 4 =? 0 then gravity v else v)
 end.
Definition rows := quarters 268 1 height lift.
Definition row (r:Z*float32*float32) :=
 let '(k,y,z):=r in
 match P.fixed35 y, P.fixed35 z with
 | Some a, Some b =>
   if k =? 134 then
      (-1937*P.scale <=? a) && (a <=? -1936*P.scale) &&
      (-1956*P.scale <=? b) && (b <=? -1955*P.scale)
   else (a <? -1945*P.scale) || (-1940*P.scale <? b)
 | _,_ => false
 end.
Lemma vertical : forallb row rows=true.
Proof. vm_compute. reflexivity. Qed.

Local Open Scope R_scope.
Definition crossing d t := forall k y u x z p q a b,
 In (k,y,u) rows -> F.segment t x z p q -> F.patch p q ->
 F.road_query d z a -> F.road_query d q b ->
 a<=real32 y -> real32 u<=b ->
 k=134%Z /\ -1937<=real32 y<= -1936 /\ -1956<=real32 u<= -1955.
Lemma crossing_ok d t : F.data t -> crossing d t.
Proof.
 intros D k y u x z p q a b K H [_ Q] A B Y U.
 pose proof (F.level _ _ _ A). pose proof (F.level _ _ _ B).
 destruct (F.movement _ _ _ _ _ D H) as [_ [M _]]. unfold F.grade_at in *.
 pose proof vertical as V. rewrite forallb_forall in V. specialize (V _ K).
 change (match P.fixed35 y,P.fixed35 u with
       | Some i,Some j => if (k =? 134)%Z then
         (-1937*P.scale <=? i)%Z && (i <=? -1936*P.scale)%Z &&
         (-1956*P.scale <=? j)%Z && (j <=? -1955*P.scale)%Z
         else (i <? -1945*P.scale)%Z || (-1940*P.scale <? j)%Z
       | _,_ => false end =true) in V.
 destruct (P.fixed35 y) as [i|] eqn:I;[|discriminate].
 destruct (P.fixed35 u) as [j|] eqn:J;[|discriminate].
 destruct (P.fixed_value _ _ I) as [_ X]. destruct (P.fixed_value _ _ J) as [_ W].
 unfold P.den in X,W. unfold P.scale in V.
 destruct (k =? 134)%Z eqn:R.
 - apply Z.eqb_eq in R. split;[assumption|].
   rewrite !andb_true_iff,!Z.leb_le in V. destruct V as [[[L G] N] O].
   apply IZR_le in L,G,N,O. rewrite !mult_IZR in L,G,N,O. lra.
 - rewrite orb_true_iff,!Z.ltb_lt in V. destruct V as [L|L];
     apply IZR_lt in L; rewrite mult_IZR in L;lra.
Qed.

(** Up to ten quarters before touchdown the most generous ordinary
    reverse freefall positions still see the local road. The gap cannot
    exceed 500 there. The floor query itself is an explicit premise. *)
Definition near d := forall z h y,
 -2702<=real32 z<= -2281 -> F.road_query d z h ->
 -1918<=y<= -1767 -> y-h<500.
Lemma near_ok d : near d.
Proof.
 intros z h y Q H Y. pose proof (F.level _ _ _ H). unfold F.grade_at in *. lra.
Qed.

(** At movement 26 only 30 quarters remain. During the first 12
    there are at most three turns left after setting the current yaw.
    During the last 18 the facing is already fixed, even if the first
    of these movements is still in airborne butt slide. *)
Local Open Scope Z_scope.
Definition limit (late:bool) := if late then 1116 else 1047.
Definition bearing (late:bool) y :=
 if late then 41936<=y<=42031 else 40397<=y<=43570.
Definition coeff late p :=
 match p with
 | (Init_float32 a,Init_float32 c) =>
   match SkipPinData.fixed a,SkipPinData.fixed c with
   | Some i,Some j => (1000*(5*i+8*j) <=? -8*limit late*17179869184)
   | _,_ => false end
 | _=>false end.
Definition pass t late :=
 forallb (fun k=>match nth_error (T.dirs t) k with
         | Some p=>coeff late p | _=>false end)
   (if late then seq 2621 6 else seq 2524 200)=true.
Definition tabs t := pass t false /\ pass t true /\ S.tables t.
Lemma dirs : tabs T.jp /\ tabs T.us.
Proof.
 destruct S.checked as [[J _] [U _]].
 split;split;[|split| |split];try assumption;vm_compute;reflexivity.
Qed.
Local Open Scope R_scope.
Lemma direction t late y a c : tabs t -> bearing late y -> S.lookup t y a c ->
 5/8*real32 a+real32 c<= -IZR (limit late)/1000.
Proof.
 intros [D [G _]] B H.
 assert (R: In (RoryCosine.bin y) (if late then seq 2621 6 else seq 2524 200)).
 { unfold RoryCosine.bin.
   assert (I:(40397<=y<=43570)%Z) by (destruct late;unfold bearing in B;lia).
   rewrite Z.mod_small by lia.
   pose proof (Z.div_mod y 16 ltac:(lia)). pose proof (Z.mod_pos_bound y 16 ltac:(lia)).
   destruct late;unfold bearing in B;apply in_seq;lia. }
 assert (K:pass t late) by (destruct late;assumption).
 unfold pass in K. rewrite forallb_forall in K. specialize (K _ R).
 unfold S.lookup in H. rewrite H in K. unfold coeff in K.
 destruct (SkipPinData.fixed a) as [i|] eqn:I;[|discriminate].
 destruct (SkipPinData.fixed c) as [j|] eqn:J;[|discriminate].
 apply Z.leb_le in K. apply IZR_le in K.
 rewrite !mult_IZR,!plus_IZR,!mult_IZR in K.
 rewrite (SkipPinData.exact_fixed _ _ I),(SkipPinData.exact_fixed _ _ J). lra.
Qed.

Definition score x z := 5/8*real32 x+real32 z.
Definition rate (late:bool) := if late then 758/10 else 708/10.
Definition move t late x z p q :=
 exists y a c b e v s, bearing late y /\ S.lookup t y a c /\
 S.lookup t (y+16384)%Z b e /\
 finite32 v /\ 287<=real32 v<=410 /\ finite32 s /\ -10<=real32 s<=10 /\
 PinLate.valid x /\ PinLate.valid z /\
 p=Flight1191.air x (AirSteering.component a b v s) /\
 q=Flight1191.air z (AirSteering.component c e v s).
Lemma part v a b s : finite32 v -> 287<=real32 v<=410 ->
 finite32 a -> -1<=real32 a<=1 ->
 finite32 s -> -10<=real32 s<=10 ->
 finite32 b -> -1<=real32 b<=1 ->
 let r:=AirSteering.component a b v s in
 finite32 r /\ -421<=real32 r<=421 /\ real32 r<=real32 v*real32 a+1001/100.
Proof.
 intros V M A L U W B H r.
 assert (R:-410<=real32 v*real32 a<=410) by nra.
 assert (D:-10<=real32 s*real32 b<=10) by nra.
 destruct (T11Ground.mul13 _ _ V A ltac:(lra)) as [J [_ K]].
 destruct (T11Ground.mul13 _ _ U B ltac:(lra)) as [G [_ Q]].
 destruct (T11Ground.plus13 _ _ J G ltac:(lra)) as [I [_ P0]].
 unfold r,AirSteering.component. split;[exact I|lra].
Qed.
Lemma decreases t late x z p q : tabs t -> move t late x z p q ->
 score p q+rate late<=score x z.
Proof.
 intros D (y&a&c&b&e&v&s&Y&L&N&V&M&S0&W&[X H]&[Z0 R]&->&->).
 pose proof (direction _ _ _ _ _ D Y L) as K. destruct D as [_ [_ A]].
 destruct (A _ _ _ L) as [Fa [I [Fc [J _]]]].
 destruct (A _ _ _ N) as [Fb [O [Fe [G _]]]].
 destruct (part _ _ _ _ V M Fa I S0 W Fb O) as [U [U1 U2]].
 destruct (part _ _ _ _ V M Fc J S0 W Fe G) as [B [B1 B2]].
 destruct (Flight1191.air_ok _ _ X H U ltac:(lra)) as [_ Hx].
 destruct (Flight1191.air_ok _ _ Z0 R B ltac:(lra)) as [_ Hz].
 assert (A0:0<=real32 v) by lra.
 pose proof (Rmult_le_compat_l _ _ _ A0 K) as T0.
 unfold score. destruct late;unfold limit,rate in *;nra.
Qed.

(** Track the actual signed contribution of any extra displacements
    instead of assuming a route has no wall contacts. *)
Inductive path t late (x z:float32) : Z -> float32 -> float32 -> R -> Prop :=
 | start : path t late x z 0 x z 0
 | tick n r w d a b p q :
   path t late x z n r w d -> move t late r w a b ->
   path t late x z (n+1) p q (d+score p q-score a b).
Lemma costs t late x z n p q d :
 tabs t -> path t late x z n p q d ->
 score p q+IZR n*rate late<=score x z+d.
Proof.
 intros T0 H. induction H as [|n r w d a b p q L I M].
 - change (IZR 0) with 0. lra.
 - pose proof (decreases _ _ _ _ _ _ T0 M). rewrite plus_IZR. lra.
Qed.
Definition required t := forall x z r w p q d e,
 path t false x z 12 r w d -> path t true r w 18 p q e ->
 F.patch p q -> 356 < score x z+d+e.
Lemma required_ok t : tabs t -> required t.
Proof.
 intros D x z r w p q d e I J [P0 Q].
 pose proof (costs _ _ _ _ _ _ _ _ D I) as U.
 pose proof (costs _ _ _ _ _ _ _ _ D J) as V.
 unfold rate in U,V. unfold score in *. lra.
Qed.

Definition boundary := required T.jp /\ required T.us /\
 BounceClock.boundary /\ mesh E.jp /\ mesh E.us /\
 crossing E.jp T.jp /\ crossing E.us T.us /\ near E.jp /\ near E.us.
Theorem checked : boundary.
Proof.
 destruct dirs as [M N].
 split;[exact (required_ok _ M)|]. split;[exact (required_ok _ N)|].
 destruct surfaces as [J U]. destruct F.band as [G H].
 destruct S.checked as [[A _] [B _]].
 exact (conj BounceClock.checked (conj J (conj U
   (conj (crossing_ok _ _ (conj G A)) (conj (crossing_ok _ _ (conj H B))
     (conj (near_ok _) (near_ok _))))))).
Qed.
End Flight1591.
Theorem flight1591_checked : Flight1591.boundary.
Proof. exact Flight1591.checked. Qed.

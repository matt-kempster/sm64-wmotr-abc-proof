(** Last opportunity to enter the unturned freefall above 1541.
    See contact for limits on the net exit even with multiple pushes. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Source Mesh RailGate Brake868 EarlyGround InsideRail
 T11Ground T11Facing AirSteering Flight1191 WallOrders PinSpeed PinLastWall PinLanding.
Import ListNotations PSSMesh.
Module PinLate.
Module B := Brake868.
Local Open Scope Z_scope.
Definition bias p := 104*B.px p-100*B.z p.
Definition grade p := 1333*(B.y p+1812)-133*(B.z p+1477).
Definition edge i := (i =? 1182) || (i =? 1302).
Definition classify (p:Z*triangle) :=
 let '(i,t) := p in
 (-1450 <? B.low B.y t) || (B.high B.z t <=? -2810) ||
 (B.high B.px t <=? 1456) || (B.high bias t <=? 414000) ||
 (edge i && (B.high grade t <=? 0) && (B.high B.px t <=? 2275)).
Definition mesh d := forallb classify (WallOrders.walls d)=true.
Lemma both : mesh InsideRail.jp /\ mesh InsideRail.us.
Proof. split;vm_compute;reflexivity. Qed.

Local Open Scope R_scope.
Definition score x z := 104*x-100*z.
Lemma plane t a b c : a+b+c=1 ->
 B.value bias t a b c = score (B.value B.px t a b c) (B.value B.z t a b c) /\
 B.value grade t a b c =
   1333*(B.value B.y t a b c+1812)-133*(B.value B.z t a b c+1477).
Proof.
 intros S. destruct t as [[p q] r]. unfold B.value,EarlyGround.mix,bias,grade,score.
 rewrite !minus_IZR,!mult_IZR,!plus_IZR. split;[ring|nra].
Qed.
Lemma wall d i t x y z : mesh d -> In (i,t) (WallOrders.walls d) ->
 EarlyGround.projected t x y z -> y<= -1450 ->
 z<= -2810 \/ x<=1456 \/ score x z<=414000 \/
 (edge i=true /\ 1333*(y+1812)<=133*(z+1477) /\ x<=2275).
Proof.
 intros H I (a&b&c&A&B0&C&S&X&Y&Z0) G.
 unfold mesh in H. apply (proj1 (forallb_forall _ _) H) in I.
 cbn [snd] in I. unfold classify in I.
 rewrite !orb_true_iff,!andb_true_iff,Z.ltb_lt,!Z.leb_le in I.
 pose proof (B.linear_bounds B.px t _ _ _ A B0 C S) as HX.
 pose proof (B.linear_bounds B.y t _ _ _ A B0 C S) as HY.
 pose proof (B.linear_bounds B.z t _ _ _ A B0 C S) as HZ.
 pose proof (B.linear_bounds bias t _ _ _ A B0 C S) as HT.
 pose proof (B.linear_bounds grade t _ _ _ A B0 C S) as HR.
 change (B.value B.px t a b c = x) in X.
 change (B.value B.y t a b c = y) in Y.
 change (B.value B.z t a b c = z) in Z0.
 destruct (plane t a b c S) as [R T].
 rewrite R,X,Z0 in HT. rewrite T,Y,Z0 in HR. rewrite X in HX. rewrite Y in HY. rewrite Z0 in HZ.
 destruct I as [[[[I|I]|I]|I]|[[E J] K]].
 - apply IZR_lt in I. lra.
 - left. apply IZR_le in I. lra.
 - right;left. apply IZR_le in I. lra.
 - right;right;left. apply IZR_le in I. lra.
 - right;right;right. apply IZR_le in J,K. split;[exact E|split;lra].
Qed.

(** The coefficients are read at -24368 in PinLanding.exact_direction. *)
Definition dx := AirSteering.component (word 3208157131) (word 3207684013).
Definition dz := AirSteering.component (word 3207684013) (word 1060673483).
Definition valid p := finite32 p /\ -8192<=real32 p<=8192.
Lemma step x z v s :
 valid x -> valid z -> finite32 v -> 290<=real32 v<=350 ->
 finite32 s -> -10<=real32 s<=10 ->
 let X:=real32 (Flight1191.air x (dx v s)) in
 let Z0:=real32 (Flight1191.air z (dz v s)) in
 real32 x-65<=X<=real32 x-50 /\ Z0<=real32 z-48 /\
 score X Z0<=score (real32 x) (real32 z).
Proof.
 intros [H U] [G W] V A S C.
 assert (I:real32 (word 3208157131)= -12097483 * /16777216) by reflexivity.
 assert (J:real32 (word 3207684013)= -11624365 * /16777216) by reflexivity.
 assert (K:real32 (word 1060673483)= 12097483 * /16777216) by reflexivity.
 destruct (T11Ground.mul13 v (word 3208157131) V ltac:(vm_compute;reflexivity)
    ltac:(rewrite I;lra)) as [F1 [_ E1]].
 destruct (T11Ground.mul13 s (word 3207684013) S ltac:(vm_compute;reflexivity)
    ltac:(rewrite J;lra)) as [F2 [_ E2]].
 destruct (T11Ground.mul13 v (word 3207684013) V ltac:(vm_compute;reflexivity)
    ltac:(rewrite J;lra)) as [F3 [_ E3]].
 destruct (T11Ground.mul13 s (word 1060673483) S ltac:(vm_compute;reflexivity)
    ltac:(rewrite K;lra)) as [F4 [_ E4]].
 rewrite I in E1. rewrite J in E2,E3. rewrite K in E4.
 destruct (T11Ground.plus13 _ _ F1 F2 ltac:(lra)) as [Fx [_ L]].
 destruct (T11Ground.plus13 _ _ F3 F4 ltac:(lra)) as [Fz [_ R]].
 destruct (Flight1191.air_ok _ _ H U Fx ltac:(lra)) as [_ P].
 destruct (Flight1191.air_ok _ _ G W Fz ltac:(lra)) as [_ Q].
 cbv zeta. unfold score,dx,dz,AirSteering.component. repeat split;lra.
Qed.

Inductive leg : float32 -> float32 -> Z -> float32 -> float32 -> Prop :=
 | begin_leg x z : leg x z 0%Z x z
 | move x z n p q v s :
   leg x z n p q -> valid p -> valid q ->
   finite32 v -> 290<=real32 v<=350 -> finite32 s -> -10<=real32 s<=10 ->
   leg x z (n+1)%Z (Flight1191.air p (dx v s)) (Flight1191.air q (dz v s)).
Lemma path x z n p q : leg x z n p q ->
 0<=IZR n /\ real32 x-65*IZR n<=real32 p<=real32 x-50*IZR n /\
 real32 q<=real32 z-48*IZR n /\ score (real32 p) (real32 q)<=score (real32 x) (real32 z).
Proof.
 intro L. induction L as [x z|x z n p q v s L IH X Z0 V A S C].
 - change (IZR 0) with 0. repeat split;lra.
 - pose proof (step _ _ _ _ X Z0 V A S C) as H. cbv zeta in H.
   rewrite plus_IZR. repeat split;lra.
Qed.

(** First band includes all three freefall starts. Second band
    includes the positions one update before each successful landing. *)
Definition early x z := 2172<=x<=2200 /\ -2126<=z<= -2097.
Definition late x z := 1514<=x<=1521 /\ -2736<=z<= -2729.
Definition target x z := early x z \/ late x z.
Definition contact d X Z0 n p q :=
 exists i t x y z, In (i,t) (WallOrders.walls d) /\
 EarlyGround.projected t x y z /\ y<= -1450 /\
 (z<= -2810 -> Z0<=z+70) /\ (x<=1456 -> X<=x+56) /\
 score (X-x) (Z0-z)<=16000 /\
 (edge i=true -> 2274<=X<=2426 /\ z<=Z0+1 /\
   (early p q -> -1846<=y) /\ (12<=IZR n -> -1846<=y) /\
   (14<=IZR n -> -1840<=y)).
Definition obstruction d := forall x z n p q,
 leg x z n p q -> target (real32 p) (real32 q) ->
 ~contact d (real32 x) (real32 z) n (real32 p) (real32 q).
Lemma no_wall d : mesh d -> obstruction d.
Proof.
 intros D x z n p q L T (i&t&u&y&w&I&H&Y&Z0&X&S&E).
 destruct (path _ _ _ _ _ L) as [N [A [B0 C]]].
 assert (U:1514<=real32 p /\ -2736<=real32 q /\ 430356<=score (real32 p) (real32 q))
   by (unfold target,early,late in T; unfold score; lra).
 destruct (wall _ _ _ _ _ _ D I H Y) as [J|[J|[J|[J [K M]]]]].
 - specialize (Z0 J). lra.
 - specialize (X J). lra.
 - unfold score in *. lra.
 - destruct (E J) as [R [F [G [T1 T2]]]].
   unfold score in *. destruct T as [T|T].
   + specialize (G T). unfold early in T. lra.
   + unfold late in T.
     assert (P:12<=IZR n).
     { destruct (Z_lt_ge_dec n 12);[|apply IZR_le;lia].
       assert (IZR n<=11) by (apply IZR_le;lia). lra. }
     specialize (T1 P). destruct (Z_lt_ge_dec n 14).
     * assert (IZR n<=13) by (apply IZR_le;lia). lra.
     * assert (R14:14<=IZR n) by (apply IZR_le;lia). specialize (T2 R14). lra.
Qed.

Definition support d := forall a b x z n p q,
 PinLastWall.supported d a b -> real32 x<=a+1 -> real32 z<=b+1 ->
 leg x z n p q ->
 (early (real32 p) (real32 q) -> (n<=2)%Z) /\
 (late (real32 p) (real32 q) -> (n<=15)%Z).
Lemma ground d : PinLastWall.floors d -> support d.
Proof.
 intros F a b x z n p q H X Z0 L.
 destruct (path _ _ _ _ _ L) as [N [A [B0 C]]].
 split;intro T;unfold early,late in T;
   pose proof (PinLastWall.east d a b F H ltac:(lra)).
 - destruct (Z_le_gt_dec n 2);[assumption|]. assert (3<=IZR n) by (apply IZR_le;lia). lra.
 - destruct (Z_le_gt_dec n 15);[assumption|]. assert (16<=IZR n) by (apply IZR_le;lia). lra.
Qed.
(** At the matching controller touchdown on 1220, how far must the
    first uncorrected slide quarter travel to reach 1050? The lateral
    wall projects onto Z and height. Allow 0.01 extra in Z. *)
Definition corner d := PinLastWall.local_mesh d /\
 forall z v c, finite32 z -> real32 z= -2851777/1024 ->
 finite32 v -> 0<=real32 v<=512 -> finite32 c -> -1<=real32 c<=1 ->
 let q:=real32 (PinSpeed.move z v c) in
 ((exists x y w, EarlyGround.projected PinLastWall.lateral x y w /\
                 q<=w+1/100) -> 1007/10 < -(real32 v*real32 c)) /\
 (q<= -2834+1/100 -> 19717/100 < -(real32 v*real32 c)).
Lemma first_quarter d : PinLastWall.local_mesh d -> corner d.
Proof.
 intro H. split; [exact H|]. intros z v c Z0 A V S C T.
 destruct (PinSpeed.step z v c Z0 ltac:(lra) V S C T) as [_ U].
 unfold PinSpeed.grade in U. cbv zeta. split.
 - intros (x&y&w&(a&b&c0&A1&B1&C1&D&E&F&G)&W).
   pose proof (B.linear_bounds B.z PinLastWall.lateral _ _ _ A1 B1 C1 D) as R.
   change (B.value B.z PinLastWall.lateral a b c0=w) in G.
   rewrite G in R. destruct R as [_ R]. change (w<= -2810) in R. lra.
 - lra.
Qed.
Definition boundary :=
 corner InsideRail.jp /\ corner InsideRail.us /\
 AirSteering.air_code=true /\ WallOrders.both /\
 PinLanding.exact_direction T11Facing.jp /\ PinLanding.exact_direction T11Facing.us /\
 obstruction InsideRail.jp /\ obstruction InsideRail.us /\
 support EarlyGround.jp /\ support EarlyGround.us.
Theorem checked : boundary.
Proof.
 destruct both as [J U].
 split;[exact (first_quarter _ (proj1 PinLastWall.local_jp))|].
 split;[exact (first_quarter _ (proj1 PinLastWall.local_us))|].
 split;[exact AirSteering.air_code_ok|]. split;[exact WallOrders.both_checked|].
 split;[split;vm_compute;reflexivity|]. split;[split;vm_compute;reflexivity|].
 split;[exact (no_wall _ J)|]. split;[exact (no_wall _ U)|].
 split;[exact (ground _ PinLastWall.jp_floors)|exact (ground _ PinLastWall.us_floors)].
Qed.
End PinLate.
Theorem pin_late_checked : PinLate.boundary.
Proof. exact PinLate.checked. Qed.

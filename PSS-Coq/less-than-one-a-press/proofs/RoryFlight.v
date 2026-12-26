(** A coupled first-flight and post-bounce bound for the road leading
    to the PSS box. No fixed sequence of stick angles is assumed. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource GroundSpeed
  T11Ground T11Facing EarlyGround Brake868 RoryCosine RoryApproach RorySteering.
Import ListNotations PSSMesh.

Module RoryFlight.
Module B := Brake868.
Module E := EarlyGround.
Module F := T11Facing.
Module A := RoryApproach.
Module K := RorySteering.

Local Open Scope Z_scope.
Definition heights d := forallb (fun n =>
 match B.decode d (Z.of_nat n) with
 | Some t => (B.y (normal t) <=? 0) || (B.high B.y t <=? -8191) ||
             (-4587 <=? B.low B.y t)
 | None => false end) (seq 0 1126).
Lemma jp : heights E.jp = true. Proof. vm_compute. reflexivity. Qed.
Lemma us : heights E.us = true. Proof. vm_compute. reflexivity. Qed.

Local Open Scope R_scope.
Definition minimum d := forall i t x y z,
 (0 <= i < 1126)%Z -> B.decode d i = Some t ->
 (0 < B.y (normal t))%Z -> E.projected t x y z -> -8191 < y -> -4587 <= y.
Lemma minimum_ok d : heights d = true -> minimum d.
Proof.
 intros H i t x y z I D N (a&b&c&L&M&U&S&_&Y&_) V.
 unfold heights in H. rewrite forallb_forall in H.
 specialize (H (Z.to_nat i) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id, D, !orb_true_iff, !Z.leb_le in H by lia.
 pose proof (B.linear_bounds B.y t _ _ _ L M U S) as P.
 change (B.value B.y t a b c = y) in Y. rewrite Y in P.
 destruct H as [[H|H]|H]; [lia|apply IZR_le in H;lra|apply IZR_le in H;lra].
Qed.

(** A lower bound on the projection lost in the first ten steering
    updates after the bounce. For each i we use a tangent to the square
    function at 5946.5 - 513 i. Their slopes sum to 1/16 after scaling.
    This matches the arrival cost of one yaw unit over 16 updates. *)
Definition angle := 11893/2.
Definition tangent d j :=
 let a := angle-513*j in a*(2*(d-15-513*j)-a)/1000000.
Definition poly d n :=
 (n*angle*(2*(d-15)-angle) - 513*(d-15)*n*(n+1)
  + 513*513*n*(n+1)*(2*n+1)/6)/1000000.
Definition loss d n := poly d (IZR (Z.min 10 n)).
Lemma increment d n : (n < 10)%Z ->
 loss d (n+1) = loss d n + tangent d (IZR (n+1)).
Proof.
 intro H. unfold loss. rewrite !Z.min_r by lia. rewrite plus_IZR.
 unfold poly,tangent,angle. field.
Qed.
Lemma total d n : (10 <= n)%Z -> loss d n = d/16 - 2532260575/10000000.
Proof.
 intro H. unfold loss. rewrite Z.min_l by lia. unfold poly,angle. field.
Qed.

Lemma payment d j b c u v :
 0 <= j <= 10 -> d <= b+15+513*j ->
 0 <= b <= 12800 -> c <= 1-b*b/248000000 ->
 248 <= u -> 0 <= v <= u -> v*c <= u - tangent d j.
Proof.
 intros J D B0 C U V.
 set (a:=angle-513*j).
 assert (H:0<=a) by (unfold a,angle;lra).
 assert (L:tangent d j <= b*b/1000000).
 { unfold tangent. fold a. pose proof (Rle_0_sqr (a-b)) as S. unfold Rsqr in S.
   assert (T:a*(d-15-513*j) <= a*b) by nra. nra. }
 assert (O:0 <= 1-b*b/248000000) by nra.
 assert (M:0 <= b*b) by nra.
 apply Rle_trans with (v * (1-b*b/248000000)).
 - apply Rmult_le_compat_l; lra.
 - apply Rle_trans with (u * (1-b*b/248000000)).
   + apply Rmult_le_compat_r; lra.
   + pose proof (Rmult_le_compat_r _ _ _ M U). nra.
Qed.

(** A straight-line upper bound for Z plus the discount above. The
    [tick] relation uses the game's single-precision speed calculation. *)
Inductive flight (table:list init_data) (origin:Z) (initial:float32) :
 Z -> Z -> float32 -> R -> Prop :=
| bounce : flight table origin initial 0%Z origin initial 0
| steer : forall n y v z w u a c,
    flight table origin initial n y v z -> K.tick table y v w u ->
    K.lookup table w a c ->
    flight table origin initial (n+1)%Z w u (z+real32 u*real32 c).

Lemma zbound table o initial n y v z :
 K.tables table -> K.costs table -> 0 <= real32 initial <= K.cap o ->
 flight table o initial n y v z ->
 (0 <= n)%Z /\ (K.clip o <= K.clip y + 513*n)%Z /\
 0 <= real32 v <= K.cap o + 4/25*IZR n /\
 z <= A.travel_at (K.cap o) (IZR n) /\
 (248 <= K.cap o -> z <= A.travel_at (K.cap o) (IZR n) - loss (IZR (K.clip o)) n).
Proof.
 intros T C Base H. induction H as [|n y v z w u a c H [N [D [V [Z0 P]]]] M G].
 - unfold loss. replace (Z.min 10 0) with 0%Z by reflexivity.
   unfold A.travel_at,poly. repeat split; first [lia|lra|intro;lra].
 - destruct (C _ _ _ _ M) as [_ [U [L [W _]]]].
   destruct (T _ _ _ G) as [_ [_ [_ [A0 [_ R0]]]]].
   assert (Y:(K.clip o <= K.clip w + 513*(n+1))%Z).
   { pose proof (K.lipschitz y w). unfold K.clip in D |- *. lia. }
   set (r:=K.cap o + 4/25*IZR (n+1)).
   assert (B0:0 <= real32 u <= r) by (unfold r;rewrite plus_IZR;lra).
   assert (J:real32 u*real32 c <= r) by nra.
   assert (E0:A.travel_at (K.cap o) (IZR (n+1)) = A.travel_at (K.cap o) (IZR n)+r).
   { unfold r,A.travel_at. rewrite plus_IZR. field. }
   rewrite E0. split; [lia|]. split; [exact Y|]. split; [exact B0|].
   split; [lra|]. intro Q. specialize (P Q).
   destruct (Z_lt_ge_dec n 10) as [I|I].
   + rewrite increment by lia.
     set (k:= (16 * Z.of_nat (RoryCosine.bin w))%Z).
     assert (D0:(K.clip o <= K.clip k +15+513*(n+1))%Z).
     { unfold k. pose proof (K.trunc w). lia. }
     apply IZR_le in D0. rewrite !plus_IZR, mult_IZR in D0.
     destruct (K.clipped k) as [DL DU]. apply IZR_le in DL,DU.
     assert (I0:(0<=n+1<=10)%Z) by lia. destruct I0 as [IL IU]. apply IZR_le in IL,IU.
     assert (D1:IZR (K.clip o) <= IZR (K.clip k)+15+513*IZR (n+1))
       by (rewrite ?plus_IZR in D0 |- *;lra).
     pose proof (payment _ _ _ _ r _ (conj IL IU) D1 (conj DL DU) R0
         ltac:(unfold r;lra) B0). lra.
   + rewrite total by lia. rewrite total in P by lia. lra.
Qed.

(** Use the two extrema of the clipped yaw distance on opposite
    sides of update 16. Both real parabolas peak below 499.45. *)
Lemma envelope n d z dy drop g :
 0 <= d <= 12800 -> 0 <= n ->
 z <= A.travel_at (463/2+d/256) n - (d/16-2532260575/10000000) + 1 ->
 dy <= A.rise n -> 4825*drop <= 456*z+2905 -> g <= dy+drop+2 ->
 g < 4995/10.
Proof.
 intros D N Z0 Y L G. unfold A.travel_at in Z0. unfold A.rise in Y.
 destruct (Rle_dec n 16) as [P|P].
 - pose proof (Rle_0_sqr (n-14809399/961352)) as H. unfold Rsqr in H.
   assert (B:d*(n-16)<=0) by nra. nra.
 - pose proof (Rle_0_sqr (n-15949399/961352)) as H. unfold Rsqr in H.
   assert (B:d*(n-16)<=12800*(n-16)) by nra. nra.
Qed.

Lemma first9 n v z dy drop g :
 0 <= v <= 563/2 -> 0 <= n <= 9 ->
 z <= A.travel_at v n + 1 ->
 dy <= A.rise n -> 4825*drop <= 456*z+2905 -> g <= dy+drop+2 ->
 g < 437.
Proof.
 intros V N Z0 Y L G. unfold A.travel_at in Z0. unfold A.rise in Y.
 assert (H:v*n<=563/2*n) by nra. assert (T:0<=(9-n)*(9-n)) by nra. nra.
Qed.

Lemma early table o initial n y v dz z dy drop g :
 K.tables table -> K.costs table -> 0 <= real32 initial <= K.cap o ->
 flight table o initial n y v dz ->
 z <= dz+1 -> dy <= A.rise (IZR n) ->
 4825*drop <= 456*z+2905 -> g <= dy+drop+2 -> g < 499760/1000.
Proof.
 intros T C I H D V R G.
 destruct (zbound _ _ _ _ _ _ _ T C I H) as [N [_ [_ [L P]]]].
 pose proof (IZR_le _ _ N) as N0.
 destruct (K.clipped o) as [LB UB]. apply IZR_le in LB,UB.
 destruct (Rle_dec 248 (K.cap o)) as [Q|Q].
 - specialize (P Q). destruct (Z_le_gt_dec 10 n) as [J|J].
   + rewrite total in P by lia. unfold K.cap in P.
     pose proof (envelope (IZR n) (IZR (K.clip o)) z dy drop g (conj LB UB) N0 ltac:(lra) V R G). lra.
   + assert (N1:(n<=9)%Z) by lia. apply IZR_le in N1.
     assert (W:0 <= K.cap o <= 563/2) by (unfold K.cap;lra).
     pose proof (first9 (IZR n) (K.cap o) z dy drop g W (conj N0 N1) ltac:(lra) V R G). lra.
 - apply (A.any_248 n z dy drop g); try assumption.
   unfold A.travel_at in *. nra.
Qed.

(** For late bounces we only need a height bound. After n-1 updates
    of a fall starting at zero vertical speed, the lost height is at
    least 75(n-1)-741 with the terminal velocity of -75. Allow +80
    for the landing query. No ceiling lift or interposed action. *)
Definition falling n y :=
 y <= -1820 - (75*(IZR n-1)-741) + 80.
Definition height_budget n dy :=
  (n <= 29)%Z /\ dy <= A.rise (IZR n) \/ (29 < n)%Z /\ dy <= -100.
Definition ground_ceiling d := forall k t x y z,
 In k [1410;1417;1585]%Z -> face d k = Some t ->
 E.projected t x y z -> y <= -4034.
Definition ceiling_scan d := forallb (fun k =>
 match face d k with Some t => B.high B.y t <=? -4034 | _ => false end)%Z
 [1410;1417;1585]%Z.
Lemma ceiling_jp : ceiling_scan E.jp = true. Proof. vm_compute. reflexivity. Qed.
Lemma ceiling_us : ceiling_scan E.us = true. Proof. vm_compute. reflexivity. Qed.
Lemma ceiling_ok d : ceiling_scan d = true -> ground_ceiling d.
Proof.
 intros H k t x y z I K0 (a&b&c&L&M&U&S&_&Y&_).
 unfold ceiling_scan in H. rewrite forallb_forall in H. specialize (H k I).
 rewrite K0, Z.leb_le in H. apply IZR_le in H.
 pose proof (B.linear_bounds B.y t _ _ _ L M U S) as P.
 change (B.value B.y t a b c = y) in Y. rewrite Y in P. lra.
Qed.

(** Every first-flight update and every post-bounce update uses a
    single shared stick for acceleration and steering.  The final
    position may project onto *any* nonvoid upward static face. *)
Definition excluded d table :=
 forall n o initial k t x y z m w v dz i u X Y Z0 dy g,
 K.approach table n o initial -> falling n y ->
 In k [1410;1417;1585]%Z -> face d k = Some t -> E.projected t x y z ->
 flight table o initial m w v dz -> height_budget m dy ->
 (0 <= i < 1126)%Z -> B.decode d i = Some u -> (0 < B.y (normal u))%Z ->
 E.projected u X Y Z0 -> -8191 < Y ->
 Z0-z <= dz+1 -> g <= dy + (y-Y) + 2 -> g < 499760/1000.
Lemma excluded_ok d table :
 minimum d -> ground_ceiling d -> A.road_drop d -> K.result table -> excluded d table.
Proof.
 intros M H R [T [C A0]] n o initial k t x y z m w v dz i u X Y Z0 dy g
   L D I F0 P B0 V J U N Q Y0 Z1 G.
 pose proof (M _ _ _ _ _ J U N Q Y0) as Y1.
 destruct V as [[V0 V]|[V0 V]].
 - destruct (Z_le_gt_dec n 44) as [O|O].
   + pose proof (R _ _ _ _ _ _ _ _ _ _ I F0 P J U N Q Y0).
     exact (early _ _ _ _ _ _ _ _ _ _ _ T C (A0 _ _ _ L O) B0 Z1 V H0 G).
   + assert (W:(45 <= n)%Z) by lia. apply IZR_le in W. unfold falling in D.
     unfold A.rise in V. pose proof (Rle_0_sqr (IZR m-79/8)) as SQ.
     unfold Rsqr in SQ. nra.
 - pose proof (H _ _ _ _ _ I F0 P). lra.
Qed.

Definition boundary := K.boundary /\ excluded E.jp F.jp /\ excluded E.us F.us.
Theorem checked : boundary.
Proof.
 destruct K.checked as [J U]. split; [exact (conj J U)|]. split.
 - exact (excluded_ok _ _ (minimum_ok _ jp) (ceiling_ok _ ceiling_jp)
      (A.road_drop_ok _ A.roads_jp) J).
 - exact (excluded_ok _ _ (minimum_ok _ us) (ceiling_ok _ ceiling_us)
      (A.road_drop_ok _ A.roads_us) U).
Qed.
End RoryFlight.

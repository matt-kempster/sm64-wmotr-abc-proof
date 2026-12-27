(** Widen the residual in the first-contact calculation. This budget
    applies to the net error relative to the entire ideal flight, including
    walls, floor-query conversion, rounding and any other displacement. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From PSS.Proofs Require Import Mesh RailGate EarlyGround Brake868 RorySteering
  RoryFlight SkipPinData SkipPin.
Import PSSMesh.
Module SkipCorrection.
Import SkipPinData SkipPin.
Local Open Scope R_scope.

Definition budget u w :=
 -220<=u<=220 /\ -220<=w<=220 /\ 11*w-4*u<=1230 /\ -150<=u+w.
Lemma disk u w : u*u+w*w<=105*105 -> budget u w.
Proof.
 intros H. pose proof (Rle_0_sqr (11*u+4*w)).
 pose proof (Rle_0_sqr (u-w)). unfold Rsqr in *.
 assert ((11*w-4*u)*(11*w-4*u) <= 137*(105*105)) by nra.
 assert ((u+w)*(u+w)<=2*(105*105)) by nra.
 unfold budget. repeat split; nra.
Qed.
(** An ideal radius-50 correction with up to five further units of
    vector error. Repeated contacts need a separate net check. *)
Lemma isolated a b r e f :
 a*a+b*b<=1 -> 0<=r<=100 -> e*e+f*f<=25 -> budget (a*r+e) (b*r+f).
Proof.
 intros H R E. apply disk.
 assert (P:(a*r)*(a*r)+(b*r)*(b*r)<=10000).
 { replace ((a*r)*(a*r)+(b*r)*(b*r)) with ((a*a+b*b)*(r*r)) by ring.
   apply Rle_trans with (1*(r*r)); [apply Rmult_le_compat_r|];nra. }
 pose proof (Rle_0_sqr (a*r-20*e)). pose proof (Rle_0_sqr (b*r-20*f)).
 unfold Rsqr in *. nra.
Qed.

Definition eligible x y z o V h :=
 launch o V h /\ 110<=x<=406 /\ y<= -2422 /\ -5831<=z<= -5777 /\
 11*z-4*x+gain V h 15 + 1230 < -53825 /\
 11*z-4*x+gain V h 16 + 1230 + 25*(y+2480) < -53825 /\
 -7133 < x+z-150-(1415/1000)*(V+2)*10 /\
 -4687 < x+z-150-(1415/1000)*(V+2)*11-(y-110) /\
 (-2439<=y -> -4687 < x+z-150-(1415/1000)*(V+2)*12-(y-151)).
Definition probe x y z n dx dz X Y Z0 :=
 (1<=n)%Z /\ budget (X-x-dx) (Z0-z-dz) /\
 Y <= y + 80 - IZR (drop (n-1)) - IZR (rate (n-1))/4.

Lemma height y n Y : (1<=n)%Z ->
 Y <= y + 80 - IZR (drop (n-1)) - IZR (rate (n-1))/4 ->
 Y<=y+896-75*IZR n /\ Y<=y+341-41*IZR n /\ Y<=y+80 /\
 ((16<=n<=20)%Z -> Y<=y-355-60*(IZR n-16)).
Proof.
 intros N H.
 assert (A:first_probe 0 y 0 n 0 0 0 Y 0) by (unfold first_probe;repeat split;try lra;lia).
 destruct (probe_ok _ _ _ _ _ _ _ _ _ A) as [_ [_ [U [V W]]]].
 split; [exact U|]. split; [exact V|]. split; [exact W|].
 intros L.
 assert (P:(4*(435+60*(n-16))<=4*drop (n-1)+rate (n-1))%Z).
 { unfold drop,rate. destruct (Z.leb_spec (n-1) 19); [|lia].
   destruct (Z_le_gt_dec n 19); [rewrite Z.min_r by lia|rewrite Z.min_l by lia];nia. }
 apply IZR_le in P. rewrite !plus_IZR,!mult_IZR,!plus_IZR,!mult_IZR,!minus_IZR in P. lra.
Qed.

Lemma growth V h t : 40<=V<=95 -> 0<=h<=3 -> 0<=t<=20 ->
 (t<=15 -> gain V h t <= gain V h 15) /\
 (16<=t -> gain V h t <= gain V h 16+1500*(t-16)).
Proof.
 intros V0 H T.
 assert (D1:gain V h t-gain V h 15=(t-15)*((V+16/5)*(h+(t+16)/4))).
 { unfold gain. field. }
 assert (R1:0<=(V+16/5)*(h+(t+16)/4)) by nra.
 assert (D:gain V h t-gain V h 16=(t-16)*((V+16/5)*(h+(t+17)/4))).
 { unfold gain. field. }
 assert (R:0<=(V+16/5)*(h+(t+17)/4)<=1500) by nra.
 split;intro; nra.
Qed.

Lemma outside x y z o V h n j s dx dz X Y Z0 :
 eligible x y z o V h -> probe x y z n dx dz X Y Z0 ->
 envelope o V h n j s dx dz -> ~ candidates X Y Z0.
Proof.
 intros [[O [V0 [H Q]]] [L [J [U [C [D [F0 [F1 F2]]]]]]]]
  [N0 [[A [G [A1 G1]]] M0]] [[N _] [_ [_ [_ [W R]]]]] [B0 T].
 destruct (height _ _ _ N0 M0) as [I [K0 [M M1]]].
 apply IZR_le in N.
 assert (N1:(n<=20)%Z).
 { destruct (Z_le_gt_dec n 20); [assumption|].
   assert (L1:(21<=n)%Z) by lia. apply IZR_le in L1. lra. }
 specialize (W N1). destruct W as [W P].
 destruct T as [T|[[T [T0 T1]]|[T T0]]]; [lra| |].
 - assert (N2:(n<=12)%Z).
   { destruct (Z_le_gt_dec n 12) as [E0|E0];[exact E0|].
     assert (L1:(13<=n)%Z) by lia. apply IZR_le in L1. lra. }
   specialize (R N2). destruct (Z_le_gt_dec n 10) as [N3|N3].
   + apply IZR_le in N3.
     assert (B1:(V+2)*IZR n<=(V+2)*10) by (apply Rmult_le_compat_l; lra).
     clear - F0 B1 R G1 T0. lra.
   + assert (n=11%Z \/ n=12%Z) by lia.
     destruct H0; subst n; [|specialize (F2 ltac:(lra))]; lra.
 - pose proof (IZR_le _ _ N1) as NN.
   destruct (growth _ _ _ V0 H (conj N NN)) as [S1 S2].
   destruct (Z_le_gt_dec n 15) as [N2|N2].
   + apply IZR_le in N2. specialize (S1 N2). lra.
   + specialize (M1 ltac:(lia)).
     assert (N3:(16<=n)%Z) by lia. apply IZR_le in N3. specialize (S2 N3). lra.
Qed.

Definition excluded data table :=
 forall x y z o v h n j s dx dz i t X Y Z0,
 eligible x y z o (real32 v) h ->
 air table o v n j s dx dz ->
 probe x y z n dx dz X Y Z0 ->
 support data i t X Y Z0 -> high_enough t = false.

Lemma excluded_ok data table :
 mesh data = true -> RoryFlight.minimum data -> K.result table ->
 directions table -> excluded data table.
Proof.
 intros M R T D x y z o v h n j s dx dz i t X Y Z0 P A J S.
 pose proof S as [I [U [L [Q W]]]].
 pose proof (R _ _ _ _ _ I U L Q W) as H.
 pose proof J as [N0 [[G1 [G2 _]] H0]].
 destruct (height _ _ _ N0 H0) as [G3 [G4 [G5 _]]].
 pose proof P as [P0 [P1 [P2 [P3 _]]]].
 assert (N:(n<=40)%Z).
 { destruct (Z_le_gt_dec n 40); [assumption|].
   assert (E0:(41<=n)%Z) by lia. apply IZR_le in E0. lra. }
 pose proof (limits _ _ _ _ _ _ _ _ _ T D P0 A N) as B0.
 pose proof (outside x y z o (real32 v) h n j s dx dz X Y Z0 P J B0) as O.
 destruct B0 as [_ [_ [X0 [Z1 _]]]].
 destruct (high_enough t) eqn:E0; [|reflexivity].
 exfalso. apply O. apply (reduce _ _ _ _ _ _ M S E0); lra.
Qed.

Definition boundary :=
 (forall u w, u*u+w*w<=105*105 -> budget u w) /\
 (forall a b r e f, a*a+b*b<=1 -> 0<=r<=100 -> e*e+f*f<=25 ->
                    budget (a*r+e) (b*r+f)) /\
 excluded E.jp F.jp /\ excluded E.us F.us.
Theorem checked : boundary.
Proof.
 destruct K.checked as [J U].
 split; [exact disk|]. split; [exact isolated|]. split.
 - exact (excluded_ok _ _ jp_mesh (RoryFlight.minimum_ok _ RoryFlight.jp)
          J (direction_ok _ jp_scan)).
 - exact (excluded_ok _ _ us_mesh (RoryFlight.minimum_ok _ RoryFlight.us)
          U (direction_ok _ us_scan)).
Qed.
End SkipCorrection.

Theorem skip_correction_checked : SkipCorrection.boundary.
Proof. exact SkipCorrection.checked. Qed.

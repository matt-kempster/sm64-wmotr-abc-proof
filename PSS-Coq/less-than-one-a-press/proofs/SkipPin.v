(** A first-landing test for the airborne butt slide after skipping Rory's pin.
    This is a conditional certificate. A controller trace supplies the launch
    and the bounds on the difference between the accumulated motion and the
    actual floor query. No initial pose or collision outcome is assumed reachable. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From Flocq Require Import Binary Core.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource GroundSpeed
  T11Ground T11Facing EarlyGround Brake868 RoryCosine RorySteering
  RoryFlight Landing1494.
Import ListNotations PSSMesh.
From PSS.Proofs Require Import SkipPinData.
Module SkipPin.
Import SkipPinData.

Local Open Scope R_scope.

Definition candidates X Y Z0 :=
 -3060 <= Y /\
 (859 <= X \/ (-2590 <= Y /\ X+Z0 <= -7133 /\ X+Z0-Y <= -4687) \/
  (-53825 <= 11*Z0-4*X /\ -53825 <= 11*Z0-4*X+25*(Y+2835))).

Lemma regional t X Y Z0 : E.projected t X Y Z0 -> region t = true ->
 candidates X Y Z0.
Proof.
 intros (a&b&c&A&D&G&S&H&J&L) R.
 change (B.value B.px t a b c = X) in H.
 change (B.value B.y t a b c = Y) in J.
 change (B.value B.z t a b c = Z0) in L.
 pose proof (B.linear_bounds B.px t _ _ _ A D G S) as P.
 pose proof (B.linear_bounds B.y t _ _ _ A D G S) as Q.
 pose proof (B.linear_bounds phi t _ _ _ A D G S) as U.
 pose proof (B.linear_bounds tilt t _ _ _ A D G S) as V.
 pose proof (B.linear_bounds sumxz t _ _ _ A D G S) as W.
 pose proof (B.linear_bounds flank t _ _ _ A D G S) as L0.
 assert (M:B.value phi t a b c=11*Z0-4*X).
 { rewrite <- L,<- H. destruct t as [[p q] r]. unfold B.value,E.mix,phi.
   rewrite !minus_IZR,!mult_IZR. ring. }
 assert (N:B.value tilt t a b c=B.value phi t a b c+25*(Y+2835)).
 { rewrite <- J. destruct t as [[p q] r]. unfold B.value,E.mix,tilt.
   rewrite !plus_IZR,!mult_IZR,!plus_IZR. replace c with (1-a-b) by lra. ring. }
 assert (O:B.value sumxz t a b c=X+Z0).
 { rewrite <- L,<- H. destruct t as [[p q] r]. unfold B.value,E.mix,sumxz.
   rewrite !plus_IZR. ring. }
 assert (U0:B.value flank t a b c=X+Z0-Y).
 { rewrite <- O,<- J. destruct t as [[p q] r]. unfold B.value,E.mix,flank.
   rewrite !minus_IZR. ring. }
 rewrite U0 in L0.
 rewrite H in P. rewrite J in Q. rewrite N,M in V. rewrite M in U. rewrite O in W.
 unfold region in R. rewrite !andb_true_iff,!orb_true_iff,!andb_true_iff,!Z.leb_le in R.
 destruct R as [R [[R1|[[R1 R2] R3]]|[R1 R2]]]; unfold candidates;
   apply IZR_le in R,R1; try apply IZR_le in R2; try apply IZR_le in R3; intuition lra.
Qed.

Definition support data i t X Y Z0 :=
 (0 <= i < 1126)%Z /\ B.decode data i = Some t /\
 (0 < B.y (normal t))%Z /\ E.projected t X Y Z0 /\ -8191 < Y.
Lemma reduce data i t X Y Z0 : mesh data = true -> support data i t X Y Z0 ->
 high_enough t = true -> Y <= -2342 ->
 147402 <= 75*X-102*Y -> 75*Z0+102*Y <= -572427 ->
 -298173 <= 75*Z0-102*Y -> candidates X Y Z0.
Proof.
 intros H (I&T&U&P&Y0) G H0 H1 H2 H3.
 apply andb_true_iff in H as [_ H]. rewrite forallb_forall in H.
 specialize (H (Z.to_nat i) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id,T in H by lia. unfold row in H.
 rewrite G,!orb_true_iff,Z.leb_le,Z.leb_le,!Z.ltb_lt in H.
 destruct H as [[H|R]|Q]; [|exact (regional _ _ _ _ P R)|discriminate].
 destruct P as (a&b&c&A&D&M&S&J&K0&L).
 change (B.value B.px t a b c = X) in J.
 change (B.value B.y t a b c = Y) in K0.
 change (B.value B.z t a b c = Z0) in L.
 pose proof (B.linear_bounds B.px t _ _ _ A D M S) as PX.
 pose proof (B.linear_bounds B.y t _ _ _ A D M S) as PY.
 pose proof (B.linear_bounds B.z t _ _ _ A D M S) as PZ.
 rewrite J in PX. rewrite K0 in PY. rewrite L in PZ.
 destruct H as [[[[[H|H]|H]|H]|H]|H]; [lia|apply IZR_le in H;lra| | | |];
 apply IZR_lt in H; rewrite ?plus_IZR,?minus_IZR,?mult_IZR in H; lra.
Qed.

(** One turn costs at most 513 yaw units. The larger of zero and
    (yaw + 20596)/1026 bounds the oblique projection per unit of speed. *)
Definition directions table := forall w a c h,
 K.lookup table w a c -> (-32767<=w<= -7710)%Z ->
 0<=h -> IZR w + 20596 <= 1026*h ->
 real32 a <= 0 /\ -1415/1000 <= real32 a+real32 c /\
 11*real32 c-4*real32 a <= h.
Lemma direction_ok table : scan 0 (F.dirs table) = true -> directions table.
Proof.
 intros S w a c h L W P Q.
 set (k:=(0+Z.of_nat (RoryCosine.bin w))%Z).
 assert (A:(-32768<=angle k<=w)%Z).
 { unfold angle,k,RoryCosine.bin.
   replace (w mod 65536)%Z with (w+65536)%Z by
    (pose proof (Z.div_mod w 65536 ltac:(lia));pose proof (Z.mod_pos_bound w 65536 ltac:(lia));lia).
   rewrite Z2Nat.id by (apply Z.div_pos;lia).
   pose proof (Z.div_mod (w+65536) 16 ltac:(lia)).
   pose proof (Z.mod_pos_bound (w+65536) 16 ltac:(lia)). lia. }
 pose proof (pick _ _ _ _ _ S L ltac:(fold k;lia)) as D. fold k in D.
 unfold test in D. destruct (fixed a) as [x|] eqn:X; [|discriminate].
 destruct (fixed c) as [z|] eqn:Z1; [|discriminate].
 rewrite !andb_true_iff,!Z.leb_le in D. destruct D as [[M N] U].
 apply IZR_le in M,N,U. rewrite !mult_IZR,!plus_IZR in N.
 rewrite !mult_IZR,!minus_IZR,!mult_IZR in U.
 rewrite (exact_fixed _ _ X),(exact_fixed _ _ Z1).
 assert (H:IZR (Z.max 0 (angle k+20596))<=1026*h).
 { destruct (Z.max_spec 0 (angle k+20596)) as [[_ R]|[_ R]]; rewrite R; [|lra].
   rewrite plus_IZR. destruct A as [_ H]. apply IZR_le in H. lra. }
 repeat split; lra.
Qed.

(** The slow case allows any nonnegative result up to 40 and any turn
    within the same yaw budget. Fractions allow an early landing quarter.
    Motion, lookup and speed use the same new facing and speed. *)
Definition update table o v w u :=
 K.tick table o v w u \/
 (0<=real32 v<36 /\ 0<=real32 u<=40 /\ (Z.abs (w-o)<=513)%Z).

Inductive air (table:list init_data) (o:Z) (v:float32) :
 Z -> Z -> float32 -> R -> R -> Prop :=
| start : air table o v 0%Z o v 0 0
| move : forall n j s x z w u a c f,
    air table o v n j s x z -> update table j s w u ->
    K.lookup table w a c -> 0<=f<=1 ->
    air table o v (n+1)%Z w u (x+f*real32 u*real32 a) (z+f*real32 u*real32 c).

Definition launch o V h :=
 (-22507<=o<= -17970)%Z /\ 40<=V<=95 /\
 0<=h<=3 /\ IZR o + 20596 <= 1026*h.
Definition gain V h t := (V+16/5)*(t*h+t*(t+1)/4).
Definition envelope o V h n j s x z :=
 (0<=n /\ Z.abs (j-o)<=513*n)%Z /\ 0<=real32 s<=V+4/25*IZR n /\
 -102*IZR n<=x /\ -102*IZR n<=z<=102*IZR n /\
 ((n<=20)%Z -> x<=0 /\ 11*z-4*x <= gain V h (IZR n)) /\
 ((n<=12)%Z -> -(1415/1000)*(V+2)*IZR n <= x+z).

Lemma limits table o v h n j s x z :
 K.result table -> directions table -> launch o (real32 v) h ->
 air table o v n j s x z -> (n<=40)%Z ->
 envelope o (real32 v) h n j s x z.
Proof.
 intros [T [C _]] D [O [V [H Q]]] A. induction A as
   [|n j s x z w u a c f A IH U L F0]; intro I.
 - unfold envelope,gain. repeat split; first [lia|lra].
 - destruct (IH ltac:(lia)) as [[N W] [P [X [Z0 [R B0]]]]].
   assert (NN:0<=IZR n) by (apply IZR_le;lia).
   assert (NI:IZR n+1<=40) by (apply IZR_le in I;rewrite plus_IZR in I;lra).
   assert (G:(Z.abs (w-j)<=513)%Z /\ 0<=real32 u<=real32 v+4/25*(IZR n+1)).
   { destruct U as [U|[U [J K0]]].
     - destruct (C _ _ _ _ U) as [_ [J [K0 [M _]]]]. split; [exact K0|lra].
     - split; [exact K0|lra]. }
   destruct G as [J M]. destruct (T _ _ _ L) as [_ [A0 [_ [C0 _]]]].
   assert (E0:0<=f*real32 u<=real32 u) by nra.
   assert (E1:0<=f*real32 u<=102) by lra.
   assert (XX:-102<=f*real32 u*real32 a) by nra.
   assert (ZZ:-102<=f*real32 u*real32 c<=102) by nra.
   assert (Y:(Z.abs(w-o)<=513*(n+1))%Z) by lia.
   assert (D0:(n+1<=20)%Z -> real32 a<=0 /\
     -1415/1000<=real32 a+real32 c /\
     11*real32 c-4*real32 a<=h+(IZR n+1)/2).
   { intro G. apply D with (w:=w); [exact L|lia|lra|].
     assert (G1:(w<=o+513*(n+1))%Z) by lia.
     apply IZR_le in G1. rewrite !plus_IZR,mult_IZR,plus_IZR in G1. lra. }
   unfold envelope. rewrite plus_IZR.
   split; [split;lia|]. split; [exact M|]. split; [lra|]. split; [lra|]. split.
   + intro G. destruct (R ltac:(lia)) as [R1 R2].
     destruct (D0 G) as [A1 [_ C1]].
     apply IZR_le in G. rewrite plus_IZR in G.
     assert (E2: f*real32 u<=real32 v+16/5) by lra.
     assert (E3: f*real32 u*(11*real32 c-4*real32 a)
             <= (real32 v+16/5)*(h+(IZR n+1)/2)).
     { apply Rle_trans with (f*real32 u*(h+(IZR n+1)/2)).
       - apply Rmult_le_compat_l; lra.
       - apply Rmult_le_compat_r; lra. }
     unfold gain in *. split; [nra|nra].
   + intro G. specialize (B0 ltac:(lia)). destruct (D0 ltac:(lia)) as [_ [P0 _]].
     apply IZR_le in G. rewrite plus_IZR in G.
     assert (E2:f*real32 u<=real32 v+2) by lra.
     pose proof (Rmult_le_compat_l _ _ _ (proj1 E0) P0). nra.
Qed.

(** Conditions checked on a launch by skip_pin.py. Joint inequalities
    preserve correlations between position, speed and initial heading. *)
Definition eligible x y z o V h :=
 launch o V h /\ 110<=x<=406 /\ y<= -2422 /\ -5831<=z<= -5777 /\
 11*z-4*x+gain V h 16 + 450 < -53825 /\
 11*z-4*x+gain V h 17 + 450 + 20*(y+2456) < -53825 /\
 -7133 < x+z-60-(1415/1000)*(V+2)*11 /\
 (-2439<=y -> -7133 < x+z-60-(1415/1000)*(V+2)*12).

(** The first inequality uses ordinary -4 gravity from rest, capped at
    -75, up to the previous full update. The second also debits the
    first quarter of the contact update. Both grant 80 vertical units
    for the floor query, rounding and reference-plane differences. *)
Definition query x y z n dx dz X Y Z0 :=
 -30<=X-x-dx<=30 /\ -30<=Z0-z-dz<=30 /\
 Y<=y+896-75*IZR n /\ Y<=y+341-41*IZR n /\ Y<=y+80.

Lemma spread V h t : 40<=V<=95 -> 0<=h<=3 -> 0<=t<=20 ->
 (t<=16 -> gain V h t <= gain V h 16) /\
 (17<=t -> gain V h t <= gain V h 17+1500*(t-17)).
Proof.
 intros V0 H T.
 assert (D1:gain V h t-gain V h 16=(t-16)*((V+16/5)*(h+(t+17)/4))).
 { unfold gain. field. }
 assert (R1:0<=(V+16/5)*(h+(t+17)/4)) by nra.
 assert (D:gain V h t-gain V h 17=(t-17)*((V+16/5)*(h+(t+18)/4))).
 { unfold gain. field. }
 assert (R:0<=(V+16/5)*(h+(t+18)/4)<=1500) by nra.
 split;intro; nra.
Qed.

Lemma outside x y z o V h n j s dx dz X Y Z0 :
 eligible x y z o V h -> query x y z n dx dz X Y Z0 ->
 envelope o V h n j s dx dz -> ~ candidates X Y Z0.
Proof.
 intros [[O [V0 [H Q]]] [L [J [U [C [D [F0 F1]]]]]]]
  [A [G [I [K0 M]]]] [[N _] [_ [_ [_ [W R]]]]] [B0 T].
 apply IZR_le in N.
 assert (N1:(n<=20)%Z).
 { destruct (Z_le_gt_dec n 20); [assumption|].
   assert (L1:(21<=n)%Z) by lia. apply IZR_le in L1. lra. }
 specialize (W N1). destruct W as [W P].
 destruct T as [T|[[T [T0 _]]|[T T0]]]; [lra| |].
 - assert (N2:(n<=12)%Z).
   { destruct (Z_le_gt_dec n 12) as [E0|E0];[exact E0|].
     assert (A1:(13<=n)%Z) by lia. apply IZR_le in A1. lra. }
   specialize (R N2). destruct (Z_le_gt_dec n 11) as [N3|N3].
   + apply IZR_le in N3.
     assert (B1: (V+2)*IZR n<=(V+2)*11) by (apply Rmult_le_compat_l; lra).
     clear - F0 B1 R A G T0. lra.
   + assert (N3':n=12%Z) by lia. rewrite N3' in *. specialize (F1 ltac:(lra)). lra.
 - apply IZR_le in N1.
   destruct (spread _ _ _ V0 H (conj N N1)) as [S1 S2].
   destruct (Z_le_gt_dec n 16) as [N2|N2].
   + apply IZR_le in N2. specialize (S1 N2). lra.
   + assert (N3:(17<=n)%Z) by lia. apply IZR_le in N3. specialize (S2 N3). lra.
Qed.

(** Full downward travel in j ordinary airborne updates from rest.
    At a first landing there is at least one more quarter of motion. *)
Local Open Scope Z_scope.
Definition drop j := if j<=?19 then 2*j*(j-1) else 75*j-741.
Definition rate j := Z.min 75 (4*j).
Lemma gravity j : 0<=j ->
 drop (j+1) = drop j+rate j /\
 0<=rate j /\ 0<=drop j /\ 75*j-741<=drop j /\
 4*(41*j-220)<=4*drop j+rate j.
Proof.
 intros H. unfold drop,rate.
 destruct (Z_le_gt_dec j 10); destruct (Z_le_gt_dec j 18);
 destruct (Z_le_gt_dec j 0);
 repeat match goal with
 | |- context [if ?i <=? ?k then _ else _] =>
   destruct (Z.leb_spec i k)
 end; try lia; first [rewrite Z.min_l by lia | rewrite Z.min_r by lia]; repeat split; nia.
Qed.

Local Open Scope R_scope.
Definition first_probe x y z n dx dz X Y Z0 :=
 (1<=n)%Z /\ -30<=X-x-dx<=30 /\ -30<=Z0-z-dz<=30 /\
 Y <= y + 80 - IZR (drop (n-1)) - IZR (rate (n-1))/4.

Lemma probe_ok x y z n dx dz X Y Z0 :
 first_probe x y z n dx dz X Y Z0 -> query x y z n dx dz X Y Z0.
Proof.
 intros [N [A [B0 C]]]. destruct (gravity (n-1) ltac:(lia)) as [_ [D [G [H I]]]].
 apply IZR_le in D,G,H,I.
 rewrite !minus_IZR,!mult_IZR,!minus_IZR in H.
 rewrite !plus_IZR,!mult_IZR,!minus_IZR,!mult_IZR,!minus_IZR in I.
 unfold query. repeat split; lra.
Qed.

Definition excluded data table :=
 forall x y z o v h n j s dx dz i t X Y Z0,
 eligible x y z o (real32 v) h ->
 air table o v n j s dx dz ->
 first_probe x y z n dx dz X Y Z0 ->
 support data i t X Y Z0 -> high_enough t = false.

Lemma excluded_ok data table :
 mesh data = true -> RoryFlight.minimum data -> K.result table ->
 directions table -> excluded data table.
Proof.
 intros M R T D x y z o v h n j s dx dz i t X Y Z0 P A J S.
 pose proof S as [I [U [L [Q W]]]].
 pose proof (R _ _ _ _ _ I U L Q W) as H.
 pose proof (probe_ok _ _ _ _ _ _ _ _ _ J) as G.
 pose proof G as [G1 [G2 [G3 [G4 G5]]]].
 pose proof P as [P0 [P1 [P2 P3]]].
 assert (N:(n<=40)%Z).
 { destruct (Z_le_gt_dec n 40); [assumption|].
   assert (E0:(41<=n)%Z) by lia. apply IZR_le in E0. lra. }
 pose proof (limits _ _ _ _ _ _ _ _ _ T D P0 A N) as B0.
 pose proof (outside x y z o (real32 v) h n j s dx dz X Y Z0 P G B0) as O.
 destruct B0 as [_ [_ [X0 [Z1 _]]]].
 destruct (high_enough t) eqn:E0; [|reflexivity].
 exfalso. apply O. apply (reduce _ _ _ _ _ _ M S E0); lra.
Qed.

Definition boundary := Landing1494.boundary /\
 (forall j, (0<=j)%Z -> drop (j+1) = (drop j+rate j)%Z) /\
 excluded E.jp F.jp /\ excluded E.us F.us.
Theorem checked : boundary.
Proof.
 destruct K.checked as [J U].
 split; [exact landing_1494_checked|].
 split; [intros j H;exact (proj1 (gravity j H))|]. split.
 - exact (excluded_ok _ _ jp_mesh (RoryFlight.minimum_ok _ RoryFlight.jp)
          J (direction_ok _ jp_scan)).
 - exact (excluded_ok _ _ us_mesh (RoryFlight.minimum_ok _ RoryFlight.us)
          U (direction_ok _ us_scan)).
Qed.
End SkipPin.

Theorem skip_pin_checked : SkipPin.boundary.
Proof. exact SkipPin.checked. Qed.

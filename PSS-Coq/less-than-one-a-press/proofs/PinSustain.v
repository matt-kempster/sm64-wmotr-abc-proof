(** Speed history through Rory's pin. Positive very-slippery braking
    on 1220/1541 must encounter a narrow range, independently of the
    number and timing of wall contacts. Check two ways that carrying
    the usual position into this range can split the two wall tests. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats IEEE754_extra Integers.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource GroundSpeed FrontData
 T11Ground T11Pair T11Post T11Facing EarlyGround RoryCosine RorySteering
 SkipPinData ChargeLimit BrakePeaks PinSpeed PinEntry PinGap RoryThird.
Module PinSustain.
Module E := PinEntry.
Module H := PinGap.
Module P := PinSpeed.
Module G := T11Ground.
Module B := BrakePeaks.
Module K := RorySteering.
Module F := T11Facing.
Module D := SkipPinData.
Local Open Scope Z_scope.
Definition lo := word 1133306171.
Definition hi := word 1133310305.
Definition pivot := word 1133308806.
Definition start280 := word 1133248512.
Definition end280 := word 1133252646.
Definition sector pair :=
 match pair with
 | (Init_float32 a,Init_float32 c) =>
   match D.fixed a,D.fixed c with
   | Some i,Some j =>
     (0<=?i) || (0<=?j) ||
     ((100000*i<=? -71035*P.scale) && (-70385*P.scale<=?100000*j)) ||
     ((100000*j<=? -70602*P.scale) && (-70820*P.scale<=?100000*i)) ||
     E.exceptional a c
   | _,_ => false end
 | _ => false end.
Definition survey table := forallb sector (F.dirs table)=true.
Lemma scan_jp : survey F.jp. Proof. vm_compute. reflexivity. Qed.
Lemma scan_us : survey F.us. Proof. vm_compute. reflexivity. Qed.

Local Open Scope R_scope.
Lemma directions table y a c : survey table -> K.lookup table y a c ->
 real32 a<0 -> real32 c<0 ->
 (real32 a<= -71035/100000 /\ -70385/100000<=real32 c) \/
 (real32 c<= -70602/100000 /\ -70820/100000<=real32 a) \/
 (a=E.a0 /\ c=E.c0).
Proof.
 unfold survey. intros W L A C. rewrite forallb_forall in W.
 specialize (W _ (nth_error_In _ _ L)). cbn [sector] in W.
 destruct (D.fixed a) as [i|] eqn:I; [|discriminate].
 destruct (D.fixed c) as [j|] eqn:J; [|discriminate].
 rewrite !orb_true_iff,!andb_true_iff,!Z.leb_le in W.
 destruct W as [W|W].
 - rewrite (D.exact_fixed _ _ I),(D.exact_fixed _ _ J) in *.
   unfold P.scale in *. destruct W as [[[W|W]|[W Q]]|[W Q]].
   + apply IZR_le in W. exfalso;lra.
   + apply IZR_le in W. exfalso;lra.
   + apply IZR_le in W,Q. rewrite !mult_IZR in W,Q. left;split;lra.
   + apply IZR_le in W,Q. rewrite !mult_IZR in W,Q. right;left;split;lra.
 - right;right. unfold E.exceptional in W. apply andb_true_iff in W.
   destruct W as [I1 I2]. split;apply ChargeLimit.bits_eq;assumption.
Qed.

Definition tick := B.tick B.post.
Definition run := E.run.
Lemma succ_run s n : run s (S n)=tick (run s n).
Proof. apply B.after. Qed.
Lemma before u v : finite32 v -> finite32 (PSSGround.following (Float32.neg v)) ->
 real32 u<real32 v -> real32 u<=real32 (E.prior v).
Proof.
 intros V J W. pose proof (PSSGround.successor _ (Float32.neg u) (neg_finite _ V)
 J ltac:(rewrite !neg_value;lra)) as D0.
 unfold E.prior;rewrite neg_value;rewrite neg_value in D0;lra.
Qed.

(** Find the first crossing. There is no bound on how many preceding
    braking updates were taken or where Mario was during those updates. *)
Lemma crossing s n threshold cap :
 finite32 s -> 0<=real32 s<real32 threshold ->
 finite32 threshold -> finite32 (PSSGround.following (Float32.neg threshold)) ->
 finite32 (E.prior threshold) -> real32 (E.prior threshold)<=282 ->
 tick (E.prior threshold)=cap -> real32 threshold<=real32 (run s n) ->
 exists k, (k<=n)%nat /\ finite32 (run s k) /\
   real32 threshold<=real32 (run s k)<=real32 cap.
Proof.
 intros V S0 A J U X M. revert s V S0. induction n as [|n IH];intros s V S0 W.
 - change (real32 threshold<=real32 s) in W. lra.
 - pose proof (before s _ A J (proj2 S0)) as L.
   destruct (E.ordered s (E.prior threshold) 1 ltac:(lia) V U ltac:(lra) X)
      as [T [_ [R _]]].
   change (finite32 (tick s)) in T.
   change (0<=real32 (tick s)<=real32 (tick (E.prior threshold))) in R.
   rewrite M in R.
   destruct (Rle_dec (real32 threshold) (real32 (tick s))) as [B0|B0].
   + exists 1%nat. split;[lia|]. split;[exact T|].
     change (real32 threshold<=real32 (tick s)<=real32 cap). lra.
   + destruct (IH _ T ltac:(lra) W) as (k&I&Z0&Z1).
     exists (S k). split;[lia|]. exact (conj Z0 Z1).
Qed.

Definition crosses s n a b :=
 exists k, (k<=n)%nat /\ finite32 (run s k) /\ a<=real32 (run s k)<=b.
Lemma cover280 s n : finite32 s -> 0<=real32 s<280 ->
 3151/10<=real32 (run s n) -> crosses s n 280 (9179174/32768).
Proof.
 intros V S0 W.
 assert (A:real32 start280=280) by (change (9175040/32768=280);lra).
 assert (B0:real32 end280=9179174/32768) by reflexivity.
 unfold crosses. rewrite <- A,<- B0.
 apply crossing;[exact V|lra| | | | | |lra].
 4: change (9175039/32768<=282); lra.
 4: apply ChargeLimit.bits_eq;vm_compute;reflexivity.
 all: vm_compute;reflexivity.

Qed.

Definition threshold (four:bool) := if four then E.first else word 1133334980.
Definition depth (four:bool) := if four then word 1117223649 else word 1117240558.
Definition farZ f := Float32.add (single_int (-2760)) (Float32.mul P.t (depth f)).
Definition resetX (four:bool) := if four then 1479985/1000 else 1479856/1000.

Lemma geographic f :
 real32 (threshold f)<=282643/1000 /\
 0<=real32 (E.prior (threshold f))<=512 /\
 -3000<=real32 (farZ f)<= -2700 /\
 -2810<real32 (P.move (farZ f) (E.prior (threshold f)) E.c0).
Proof.
 assert (Z0:real32 (P.move (farZ f) (E.prior (threshold f)) E.c0)= -11509759/4096)
  by (destruct f;reflexivity).
 rewrite Z0. destruct f.
 - change (9261644/32768<=282643/1000 /\ 0<=9261643/32768<=512 /\
     -3000<= -11306741/4096<= -2700 /\ -2810< -11509759/4096). repeat split;lra.
 - change (9261508/32768<=282643/1000 /\ 0<=9261507/32768<=512 /\
     -3000<= -11306744/4096<= -2700 /\ -2810< -11509759/4096). repeat split;lra.
Qed.

Lemma corrected f x z :
 H.test true x z -> real32 (H.d true (P.side x z))<=real32 (depth f) ->
 real32 (farZ f)<=real32 (P.afterZ x z).
Proof.
 intros (A&B0&C&D0&J&L) W.
 destruct (P.offsets _ _ A B0 (P.box_ok _ _ C D0)) as [M [N _]].
 destruct (H.delta _ _ M L) as [U [V _]].
 destruct (H.front_bound _ _ B0 D0 N J) as [G0 G1].
 change (H.r true) with 50 in *.
 assert (T:real32 P.t= -3082883/536870912) by
   (change (-12331532 * /2147483648= -3082883/536870912);lra).
 assert (F0:finite32 P.t) by (vm_compute;reflexivity).
 destruct (G.mul13 P.t _ F0 U ltac:(rewrite T;lra)) as [S [S0 S1]].
 rewrite T in S1. destruct (G.plus13 _ _ G0 S ltac:(lra)) as [_ [Z1 _]].
 destruct (exact_int (-2760) ltac:(lia)) as [D1 D2].
 assert (I:finite32 (depth f)) by (destruct f;vm_compute;reflexivity).
 assert (Y:0<=real32 (depth f)<=100) by (destruct f;P.test_range 0%Z 100%Z).
 destruct (G.mul13 P.t _ F0 I ltac:(rewrite T;lra)) as [Q0 [Q1 Q2]].
 rewrite T in Q2. destruct (G.plus13 _ _ D2 Q0 ltac:(lra)) as [_ [Q3 _]].
 change (real32 (farZ f)<=real32 (H.Zout true x z)).
 unfold farZ,H.Zout. rewrite Q3,Z1. apply rn_le. apply Rplus_le_compat;[lra|].
 rewrite Q1,S0. apply rn_le. rewrite T. lra.
Qed.

Lemma zmiss f z v : finite32 z -> real32 (farZ f)<=real32 z<=0 ->
 finite32 v -> 0<=real32 v<real32 (threshold f) ->
 -2810<real32 (P.move z v E.c0).
Proof.
 intros Z0 Z1 V W.
 destruct (geographic f) as (B0&U&Z2&R0).
 assert (Y0:real32 v<=real32 (E.prior (threshold f))).
 { apply before;[destruct f;vm_compute;reflexivity|destruct f;vm_compute;reflexivity|lra]. }
 assert (C:finite32 E.c0) by (vm_compute;reflexivity).
 assert (C0:real32 E.c0= -11826831/16777216) by reflexivity.
 assert (F0:finite32 (farZ f)) by (destruct f;vm_compute;reflexivity).
 assert (F1:finite32 (E.prior (threshold f))) by (destruct f;vm_compute;reflexivity).
 eapply Rlt_le_trans;[exact R0|].
 rewrite (H.move_value _ _ _ F0 ltac:(lra) F1 U C ltac:(lra)).
 rewrite (H.move_value _ _ _ Z0 ltac:(lra) V ltac:(lra) C ltac:(lra)).
 apply rn_le. apply Rplus_le_compat;[lra|].
 apply rn_le. apply Rmult_le_compat_l;[unfold P.grade;lra|].
 apply rn_le. unfold Rdiv. apply Rmult_le_compat_r;[lra|].
 apply rn_le. rewrite C0. lra.
Qed.

Lemma near f p q v : E.box p q -> resetX f<=real32 p ->
 finite32 v -> 2826/10<real32 v<=282643/1000 ->
 let x:=P.move p v E.a0 in let z:=P.move q v E.c0 in
 H.test true x z -> real32 (H.d true (P.side x z))<=real32 (depth f).
Proof.
 intros (A&B0&C&D0) I V W x z (X&Z0&Xb&Zb&J&L).
 assert (T:real32 E.a0= -11899623/16777216) by reflexivity.
 assert (U:real32 E.c0= -11826831/16777216) by reflexivity.
 destruct (P.step _ _ E.a0 A ltac:(lra) V ltac:(lra) ltac:(vm_compute;reflexivity) ltac:(lra))
   as [_ R1].
 destruct (P.step _ _ E.c0 B0 ltac:(lra) V ltac:(lra) ltac:(vm_compute;reflexivity) ltac:(lra))
   as [_ R2].
 rewrite T in R1. rewrite U in R2. fold x in R1. fold z in R2.
 destruct (P.offsets _ _ X Z0 (P.box_ok _ _ Xb Zb)) as [M [_ [O _]]].
 destruct (H.delta _ _ M L) as [_ [S _]].
 change (H.r true) with 50 in S. unfold P.ax,P.az in O. unfold P.grade in R1,R2.
 destruct f;unfold resetX in I.
 - assert (real32 (depth true)=9927393/131072) by reflexivity. lra.
 - assert (real32 (depth false)=9944302/131072) by reflexivity. lra.
Qed.

(** A lower pair places Mario inside the reset window even when the
    incoming position and timing are left free. A preceding upper
    pair at this speed tightens the west edge still further. *)
Lemma reset x z : H.test false x z ->
 E.box (H.X false x z) (H.Zout false x z) /\
 resetX false<=real32 (H.X false x z) /\
 (-2811<=real32 z -> resetX true<=real32 (H.X false x z)).
Proof.
 intro R. destruct (H.pushes _ _ _ R) as (U&V&W&Y).
 destruct R as (A&B0&C&D0&J&L).
 destruct (P.offsets _ _ A B0 (P.box_ok _ _ C D0)) as [M [N [O Q]]].
 destruct (H.delta _ _ M L) as [I [I0 I1]].
 destruct (H.delta _ _ N J) as [K0 [K1 K2]].
 change (H.r false) with 24 in *.
 assert (N0:real32 P.n=16776939/16777216) by reflexivity.
 assert (T:real32 P.t= -3082883/536870912) by
   (change (-12331532 * /2147483648= -3082883/536870912);lra).
 assert (B1:real32 P.b=16777215/16777216) by reflexivity.
 destruct (G.mul13 P.n _ ltac:(vm_compute;reflexivity) I ltac:(rewrite N0;lra)) as [I2 [_ I3]].
 rewrite N0 in I3. destruct (G.plus13 _ _ A I2 ltac:(lra)) as [_ [_ I4]].
 destruct (G.mul13 P.b _ ltac:(vm_compute;reflexivity) K0 ltac:(rewrite B1;lra)) as [K3 [_ K4]].
 rewrite B1 in K4. destruct (G.plus13 _ _ B0 K3 ltac:(lra)) as [K5 [_ K6]].
 destruct (G.mul13 P.t _ ltac:(vm_compute;reflexivity) I ltac:(rewrite T;lra)) as [M0 [_ M1]].
 rewrite T in M1. destruct (G.plus13 _ _ K5 M0 ltac:(lra)) as [_ [_ M2]].
 unfold P.ax,P.az in O. fold (H.X false x z) in I4. fold (H.front false z) in M2.
 fold (H.Zout false x z) in M2. fold (H.front false z) in K6.
 split.
 - split;[exact U|]. split;[exact V|]. split;lra.
 - unfold resetX. split;intros;lra.
Qed.

Definition last_pair x z v a c :=
 E.pair (H.X false x z) (H.Zout false x z) v a c.
Definition three x z v a c := H.test false x z /\ last_pair x z v a c.
Definition four x z v a c :=
 H.test true x z /\
 three (P.move (P.afterX x z) v a) (P.move (P.afterZ x z) v c) v a c.

Lemma sharp f p q v : E.box p q -> resetX f<=real32 p ->
 finite32 v -> 2826/10<real32 v<=282643/1000 ->
 E.pair p q v E.a0 E.c0 -> real32 (threshold f)<=real32 v.
Proof.
 intros B0 R V W L. destruct (Rle_lt_dec (real32 (threshold f)) (real32 v)) as [A|A];[exact A|].
 pose proof (near _ _ _ _ B0 R V W) as N.
 destruct B0 as (U&Y&S&T).
 assert (I:real32 E.a0= -11899623/16777216) by reflexivity.
 assert (J:real32 E.c0= -11826831/16777216) by reflexivity.
 destruct (P.step _ _ E.a0 U ltac:(lra) V ltac:(lra) ltac:(vm_compute;reflexivity) ltac:(lra))
   as [F0 R1].
 destruct (P.step _ _ E.c0 Y ltac:(lra) V ltac:(lra) ltac:(vm_compute;reflexivity) ltac:(lra))
   as [F1 R2].
 unfold E.pair in L. cbv zeta in L. destruct L as (_&_&M&D0&_&_&_&Z1).
 set (x:=P.move p v E.a0) in *. set (z:=P.move q v E.c0) in *.
 rewrite I in R1. rewrite J in R2. unfold P.grade in R1,R2.
 assert (Q:H.test true x z).
 { split;[exact F0|]. split;[exact F1|]. split;[lra|]. split;[lra|]. exact (conj M D0). }
 destruct (H.pushes _ _ _ Q) as (_&F2&_&H0).
 destruct H0 as [_ H0]. change (real32 (P.afterZ x z)<= -2600) in H0.
 pose proof (corrected _ _ _ Q (N Q)) as G0.
 pose proof (zmiss f (P.afterZ x z) v F2 ltac:(lra) V ltac:(lra)) as G1. lra.
Qed.

Lemma selected table p q y v a c : K.tables table -> E.survey table ->
 E.box p q -> K.lookup table y a c -> finite32 v -> 0<=real32 v<=282643/1000 ->
 E.pair p q v a c -> 2826/10<real32 v /\ a=E.a0 /\ c=E.c0.
Proof.
 intros T S0 R L V W Q.
 destruct (T _ _ _ L) as (A&I&C&J&_).
 pose proof (E.dimensions _ _ _ _ _ R V ltac:(lra) A I C J Q) as X.
 destruct (E.classify _ _ _ _ S0 L) as [O|H0].
 - exfalso. exact (E.room _ _ _ W X O).
 - split;[|exact H0].
   assert (A0:E.capture table p q v).
   { split;[exact V|]. split;[lra|]. split;[exact R|]. exists y,a,c. exact (conj L Q). }
   exact (proj1 (E.only _ T S0 _ _ _ A0 (proj2 W))).
Qed.

Definition limits table := forall x z y v a c,
 K.lookup table y a c -> finite32 v -> 0<=real32 v ->
 (three x z v a c -> real32 (threshold false)<=real32 v) /\
 (four x z v a c -> real32 (threshold true)<=real32 v).

Lemma chains table : K.tables table -> E.survey table -> limits table.
Proof.
 intros T S0 x z y v a c L V W.
 destruct (Rle_dec (real32 v) (282643/1000)) as [R|R].
 2: { pose proof (geographic false). pose proof (geographic true). split;intros;lra. }
 split.
 - intros [A Q]. destruct (reset _ _ A) as [J [D0 _]].
   destruct (selected _ _ _ _ _ _ _ T S0 J L V ltac:(lra) Q) as [B0 [I C]].
   subst a c. exact (sharp _ _ _ _ J D0 V ltac:(lra) Q).
 - intros [A [M Q]]. destruct (reset _ _ M) as [J [_ D0]].
   destruct (selected _ _ _ _ _ _ _ T S0 J L V ltac:(lra) Q) as [B0 [I C]].
   subst a c.
   destruct (H.pushes _ _ _ A) as (_&F0&_&[Z0 Z1]).
   change (real32 (H.lowZ true)<=real32 (P.afterZ x z)) in Z0.
   change (real32 (P.afterZ x z)<= -2600) in Z1.
   assert (low:real32 (H.lowZ true)= -11307312/4096) by reflexivity.
   assert (K0:real32 E.c0= -11826831/16777216) by reflexivity.
   destruct (P.step (P.afterZ x z) v E.c0 F0 ltac:(lra) V ltac:(lra)
      ltac:(vm_compute;reflexivity) ltac:(lra)) as [_ Z2].
   rewrite K0 in Z2. unfold P.grade in Z2.
   exact (sharp true _ _ _ J (D0 ltac:(lra)) V ltac:(lra) Q).
Qed.

Definition startX := word 1152369729.
Definition startZ := word 3308435632.
Ltac finish_pair :=
 unfold last_pair,E.pair; cbv zeta;
 split;[apply P.box_ok;[P.test_range 1350%Z 1456%Z|P.test_range (-2950)%Z (-2810)%Z]|];
 split;[apply P.box_ok;[P.test_range 1350%Z 1456%Z|P.test_range (-2950)%Z (-2810)%Z]|];
 split;[P.test_range (-50)%Z 50%Z|];split;[P.test_range (-50)%Z 50%Z|];
 split;[P.test_range (-24)%Z 24%Z|];split;[P.test_range (-24)%Z 24%Z|];
 split;[change (11927392 * /8192 <= 1456);lra|change (-11509760 * /4096<= -2810);lra].
Lemma works3 : three (H.ex false) (H.ez false) (threshold false) E.a0 E.c0.
Proof.
 split;[H.point_test (-24)%Z 24%Z|]. finish_pair.
Qed.
Lemma works4 : four startX startZ (threshold true) E.a0 E.c0.
Proof.
 split;[H.point_test (-50)%Z 50%Z|].
 split;[H.point_test (-24)%Z 24%Z|]. finish_pair.
Qed.

(** Tight absolute errors for the X correction. The final lattice step
    matters because the early miss can be just 1/8192 left of 1456. *)
Lemma err x m k : 0<m -> (mag radix2 m:Z)=k ->
 -m<=x<=m -> Rabs (rn x-x)<= /2*bpow radix2 (FLT_exp (3-128-24) 24 k).
Proof.
 intros M U X. replace (bpow radix2 (FLT_exp (3-128-24) 24 k)) with
   (ulp radix2 (FLT_exp (3-128-24) 24) m).
 2:{ rewrite ulp_neq_0 by lra. unfold cexp. now rewrite U. }
 unfold rn. eapply Rle_trans.
 - apply error_le_half_ulp. apply FLT_exp_valid. reflexivity.
 - apply Rmult_le_compat_l;[lra|]. apply ulp_le.
   + apply FLT_exp_valid. reflexivity.
   + apply FLT_exp_monotone.
   + rewrite (Rabs_right m) by lra. apply Rabs_le. exact X.
Qed.
Lemma medium x : -1600<=x<=1600 -> x-/16384<=rn x<=x+/16384.
Proof.
 intro I. pose proof (err _ 1600 11 ltac:(lra) ltac:(apply mag_unique_pos; change (1024<=1600<2048);lra) I) as M.
 change (Rabs (rn x-x)<= /2 * /8192) in M. apply Rabs_le_inv in M. lra.
Qed.
Lemma small x : -120<=x<=120 -> x-/262144<=rn x<=x+/262144.
Proof.
 intro I. pose proof (err _ 120 7 ltac:(lra) ltac:(apply mag_unique_pos; change (64<=120<128);lra) I) as M.
 change (Rabs (rn x-x)<= /2 * /131072) in M. apply Rabs_le_inv in M. lra.
Qed.
Lemma earlyX x z : H.test true x z ->
 1405<=real32 x<=14065/10 -> -2861<=real32 z<= -2859365/1000 ->
 real32 (P.afterX x z)<=real32 (word 1153185498).
Proof.
 intros (A&B0&C&D0&J&L) R W. change (H.r true) with 50 in *.
 assert (N:real32 P.n=16776939/16777216) by reflexivity.
 assert (T:real32 P.t= -3082883/536870912) by
 (change (-12331532 * /2147483648= -3082883/536870912);lra).
 assert (O:real32 P.o= -3014885/2048) by (change (-12059540 * /8192= -3014885/2048);lra).
 assert (I:finite32 P.n) by (vm_compute;reflexivity).
 destruct (G.mul13 P.n x I A ltac:(rewrite N;lra)) as [I0 [I1 _]].
 rewrite N in I1. pose proof (medium (16776939/16777216*real32 x) ltac:(lra)).
 destruct (G.mul13 P.t z ltac:(vm_compute;reflexivity) B0 ltac:(rewrite T;lra)) as [K0 [K1 _]].
 rewrite T in K1. pose proof (err (-3082883/536870912*real32 z) 20 5 ltac:(lra)
   ltac:(apply mag_unique_pos;change (16<=20<32);lra) ltac:(lra)) as K2.
 change (Rabs (rn (-3082883/536870912*real32 z)- -3082883/536870912*real32 z)<= /2 * /524288) in K2.
 apply Rabs_le_inv in K2.
 destruct (G.plus13 _ _ I0 K0 ltac:(lra)) as [M0 [M1 _]].
 pose proof (medium (real32 (Float32.mul P.n x)+real32 (Float32.mul P.t z)) ltac:(lra)).
 destruct (G.plus13 _ P.o M0 ltac:(vm_compute;reflexivity) ltac:(lra)) as [U [V _]].
 pose proof (small (real32 (Float32.add (Float32.mul P.n x) (Float32.mul P.t z))+real32 P.o) ltac:(lra)).
 fold (P.side x z) in V,U.
 destruct (T11Post.radius_value _ U ltac:(lra)) as [Q [Q0 _]].
 pose proof (small (50-real32 (P.side x z)) ltac:(lra)).
 destruct (G.mul13 _ _ I Q ltac:(rewrite N;lra)) as [S [S0 _]].
 rewrite N in S0.
 pose proof (small (16776939/16777216*real32 (Float32.sub (single_int 50) (P.side x z))) ltac:(lra)).
 destruct (G.plus13 _ _ A S ltac:(lra)) as [F0 [F1 _]].
 pose proof (medium (real32 x+real32 (Float32.mul P.n (Float32.sub (single_int 50) (P.side x z)))) ltac:(lra)).
 fold (P.afterX x z) in F1.
 destruct (Rle_lt_dec (real32 (P.afterX x z)) (real32 (word 1153185498))) as [Y|Y];[exact Y|].
 pose proof (PSSGround.successor (word 1153185498) (P.afterX x z) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) Y) as Z0.
 change (12334811/8192<=real32 (P.afterX x z)) in Z0. lra.
Qed.

(** Two bands. An uninterrupted charge that starts below lo must
    encounter at least one of these bands. The positions are additional
    conditions on the upper query, not consequences of the speed history. *)
Definition band (late:bool) v :=
 if late then 28259/100<=real32 v<9261644/32768
 else 9232699/32768<=real32 v<9235334/32768.
Definition region (late:bool) x z :=
 if late then 1430115/1000<=real32 x<=1431 /\ -28365/10<=real32 z<= -283535/100
 else 1405<=real32 x<=14065/10 /\ -2861<=real32 z<= -2859365/1000.
Definition straddles u w :=
 (real32 u<1456 /\ -2810<real32 w) \/ (1456<real32 u /\ real32 w< -2810).
Definition split_edges table := forall late x z y v a c,
 K.lookup table y a c -> real32 a<0 -> real32 c<0 ->
 finite32 v -> band late v -> region late x z -> H.test true x z ->
 straddles (P.move (P.afterX x z) v a) (P.move (P.afterZ x z) v c).

Lemma cross_x x z v : H.test true x z -> region false x z ->
 finite32 v -> band false v -> real32 (P.move (P.afterX x z) v E.a0)<1456.
Proof.
 intros Q [M N] V W. unfold band in W.
 destruct (H.pushes _ _ _ Q) as (F0&_&[L U]&_).
 change (H.r true) with 50 in L.
 pose proof (earlyX _ _ Q M N) as A.
 assert (L0:real32 lo=9232699/32768) by reflexivity.
 assert (U0:real32 (word 1153185498)=12334810/8192) by reflexivity.
 assert (C:real32 E.a0= -11899623/16777216) by reflexivity.
 assert (D0:finite32 E.a0) by (vm_compute;reflexivity).
 assert (F1:finite32 (word 1153185498)) by (vm_compute;reflexivity).
 assert (F2:finite32 lo) by (vm_compute;reflexivity).
 assert (Y:real32 (P.move (word 1153185498) lo E.a0)<1456).
 { change (11927551/8192<1456). lra. }
 eapply Rle_lt_trans;[|exact Y].
 change (finite32 (P.afterX x z)) in F0.
 change (1456+994/1000*50<=real32 (P.afterX x z)) in L.
 change (real32 (P.afterX x z)<=1600) in U.
 rewrite (H.move_value _ _ _ F0 ltac:(lra) V ltac:(lra) D0 ltac:(lra)).
 rewrite (H.move_value _ _ _ F1 ltac:(lra) F2 ltac:(lra) D0 ltac:(lra)).
 apply rn_le. apply Rplus_le_compat;[exact A|].
 apply rn_le. apply Rmult_le_compat_l;[unfold P.grade;lra|].
 apply rn_le. unfold Rdiv. apply Rmult_le_compat_r;[lra|].
 apply rn_le. rewrite C. lra.
Qed.

Lemma cross_z x z v : H.test true x z -> region true x z ->
 finite32 v -> band true v -> -2810<real32 (P.move (P.afterZ x z) v E.c0).
Proof.
 intros Q [M N] V W. unfold band in W.
 destruct (H.pushes _ _ _ Q) as (_&F0&_&[_ U]).
 assert (Y:real32 (H.d true (P.side x z))<=real32 (depth true)).
 { destruct Q as (A&B0&C&D0&J&L).
   destruct (P.offsets _ _ A B0 (P.box_ok _ _ C D0)) as [I [_ [O _]]].
   destruct (H.delta _ _ I L) as [_ [S _]].
   change (H.r true) with 50 in S. unfold P.ax,P.az in O.
   assert (real32 (depth true)=9927393/131072) by reflexivity. lra. }
 pose proof (corrected _ _ _ Q Y) as G0.
 change (real32 (P.afterZ x z)<= -2600) in U.
 apply (zmiss true);[exact F0|lra|exact V|].
 change (0<=real32 v<9261644/32768). lra.
Qed.

Lemma separation table : K.tables table -> survey table -> split_edges table.
Proof.
 intros T S0 late x z y v a c L A C V W R Q.
 pose proof (directions _ _ _ _ S0 L A C) as D0.
 destruct (T _ _ _ L) as (F0&U&F1&Y&_).
 assert (B0:0<=real32 v<=512) by (destruct late;unfold band in W;lra).
 destruct Q as (M&N&I&J&O&Z0).
 pose proof (P.box_ok _ _ I J) as B1.
 destruct (P.offsets _ _ M N B1) as [_ [_ [T0 _]]].
 change (H.r true) with 50 in *.
 destruct (P.correction x z M N B1 O Z0) as (X1&Z1&X2&Z2&X3&Z3).
 destruct (P.step _ _ _ X1 X2 V B0 F0 U) as [_ X4].
 destruct (P.step _ _ _ Z1 Z2 V B0 F1 Y) as [_ Z4].
 unfold P.ax,P.az in T0,X3,Z3. unfold P.grade in X4,Z4.
 assert (Q:H.test true x z) by (exact (conj M (conj N (conj I (conj J (conj O Z0)))))).
 unfold straddles.
 destruct D0 as [[I0 I1]|[[I0 I1]|[I0 I1]]].
 - assert (D1:real32 v*real32 a<=real32 v*(-71035/100000)) by (apply Rmult_le_compat_l;[exact (proj1 B0)|exact I0]).
   assert (D2:real32 v*(-70385/100000)<=real32 v*real32 c) by (apply Rmult_le_compat_l;[exact (proj1 B0)|exact I1]).
   left. destruct late;unfold band in W;unfold region in R;split;lra.
 - assert (D1:real32 v*real32 c<=real32 v*(-70602/100000)) by (apply Rmult_le_compat_l;[exact (proj1 B0)|exact I0]).
   assert (D2:real32 v*(-70820/100000)<=real32 v*real32 a) by (apply Rmult_le_compat_l;[exact (proj1 B0)|exact I1]).
   right. destruct late;unfold band in W;unfold region in R;split;lra.
 - subst a c. left. destruct late.
   + split;[|exact (cross_z _ _ _ Q R V W)].
     assert (H0:real32 E.a0= -11899623/16777216) by reflexivity.
     rewrite H0 in X4. unfold band in W. unfold region in R. lra.
   + split;[exact (cross_x _ _ _ Q R V W)|].
     assert (H0:real32 E.c0= -11826831/16777216) by reflexivity.
     destruct (H.pushes _ _ _ Q) as (_&_& _ &[LB _]).
     change (-11307312/4096<=real32 (P.afterZ x z)) in LB.
     rewrite H0 in Z4. unfold band in W. lra.
Qed.

Lemma sum_run s k n : run s (k+n)=run (run s k) n.
Proof.
 induction n as [|n IH].
 - now rewrite Nat.add_0_r.
 - rewrite Nat.add_succ_r,!succ_run,IH. reflexivity.
Qed.

Definition forced s n :=
 exists k late, (k<=n)%nat /\ finite32 (run s k) /\ band late (run s k).
Lemma schedule s n : finite32 s -> 0<=real32 s<9232699/32768 ->
 3151/10<=real32 (run s n) -> forced s n.
Proof.
 intros V S0 W.
 assert (A:real32 lo=9232699/32768) by reflexivity.
 assert (B0:real32 hi=9236833/32768) by reflexivity.
 assert (C:real32 pivot=9235334/32768) by reflexivity.
 assert (Q:real32 (E.prior lo)<=282) by (change (9232698/32768<=282);lra).
 destruct (crossing s n lo hi V ltac:(lra) ltac:(vm_compute;reflexivity)
  ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Q
  ltac:(apply ChargeLimit.bits_eq;vm_compute;reflexivity) ltac:(lra)) as (k&N&I&J).
 destruct (Rlt_dec (real32 (run s k)) (real32 pivot)) as [D0|D0].
 - exists k,false. split;[exact N|]. split;[exact I|]. unfold band;lra.
 - assert (T:finite32 hi) by (vm_compute;reflexivity).
   assert (M:(k+6<=n)%nat).
   { destruct (le_dec (k+6) n) as [M|M];[exact M|].
     destruct (E.ordered (run s k) hi (n-k) ltac:(lia) I T ltac:(lra) ltac:(lra))
      as [_ [_ [[_ U] Z0]]].
     change (real32 (run (run s k) (n-k))<=real32 (run hi (n-k))) in U.
     rewrite <-sum_run in U. replace (k+(n-k))%nat with n in U by lia.
     assert (IZR (Z.of_nat (n-k))<=6) by (apply IZR_le;lia).
     unfold run in U. unfold run in W. exfalso;lra. }
   exists (k+6)%nat,true. split;[exact M|]. rewrite sum_run.
   destruct (E.ordered (run s k) hi 6 ltac:(lia) I T ltac:(lra) ltac:(lra))
     as [F0 [_ [[_ L] _]]].
   destruct (E.ordered pivot (run s k) 6 ltac:(lia) ltac:(vm_compute;reflexivity) I
      ltac:(lra) ltac:(lra)) as [_ [_ [[_ U] _]]].
   assert (R:real32 (E.run pivot 6)=9260144/32768) by reflexivity.
   assert (P0:real32 (E.run hi 6)=9261643/32768) by reflexivity.
   split;[exact F0|]. change (28259/100<=real32 (E.run (run s k) 6)<9261644/32768). lra.
Qed.

Definition proof_for table :=
 K.lookup table (-24544) E.a0 E.c0 /\ limits table /\ split_edges table.
Definition boundary :=
 P.source=true /\ B.code=true /\ H.other_grade EarlyGround.jp=true /\
 H.other_grade EarlyGround.us=true /\ RoryThird.faces EarlyGround.jp /\ RoryThird.faces EarlyGround.us /\
 proof_for F.jp /\ proof_for F.us /\
 real32 (threshold false)=9261508/32768 /\ real32 (threshold true)=9261644/32768 /\
 three (H.ex false) (H.ez false) (threshold false) E.a0 E.c0 /\
 four startX startZ (threshold true) E.a0 E.c0 /\
 (forall s n, finite32 s -> 0<=real32 s<280 ->
   3151/10<=real32 (run s n) -> crosses s n 280 (9179174/32768)) /\
 (forall s n, finite32 s -> 0<=real32 s<9232699/32768 ->
   3151/10<=real32 (run s n) -> forced s n).
Theorem checked : boundary.
Proof.
 split;[exact P.source_ok|]. split;[exact B.syntax|].
 split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|].
 split;[exact RoryThird.jp_faces|]. split;[exact RoryThird.us_faces|].
 split.
 - split;[vm_compute;reflexivity|]. split.
   + exact (chains _ (proj1 (proj1 K.checked)) E.scan_jp).
   + exact (separation _ (proj1 (proj1 K.checked)) scan_jp).
 - split.
   + split;[vm_compute;reflexivity|]. split.
     * exact (chains _ (proj1 (proj2 K.checked)) E.scan_us).
     * exact (separation _ (proj1 (proj2 K.checked)) scan_us).
   + split;[reflexivity|]. split;[reflexivity|].
     split;[exact works3|]. split;[exact works4|]. split;[exact cover280|exact schedule].
Qed.

End PinSustain.
Theorem pin_sustain_checked : PinSustain.boundary.
Proof. exact PinSustain.checked. Qed.

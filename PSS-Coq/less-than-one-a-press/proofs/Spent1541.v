(** Backward boxes for a landing after the first air-slide rebound.
    Keep time and lift attached to every box. Horizontal displacement
    can include turns and measured wall pushes. A supporting floor in
    a box is necessary only. No controller history is inferred. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats Integers IEEE754_extra.
From PSS.Proofs Require Import Mesh Source RailGate T11Ground T11Facing
 EarlyGround Plane32 AirSteering Flight1191 RorySteering PinLate PinFeed
 Landing1494 BounceClock Flight1591 Direct1597.
Import ListNotations.
Module Spent1541.
Module F := PinFeed.
Module D := Direct1597.
Module P := Plane32.
Module T := T11Facing.
Local Open Scope Z_scope.

(** Age j counts the air update carrying the first contact. The game's
    bounce uses gravity AFTER that move. In half units, the rise is
    4*j up to the cap of 75. Each quarter displacement is in eighths. *)
Definition lift j := Z.min 75 (4*j).
Definition half v := Float32.div (single_int v) (single_int 2).
Definition vel j k := Z.max (-150) (lift j-8*(k/4)).
Fixpoint sum (j:Z) (k:nat) : Z :=
 match k with
 | O => 0
 | S m => sum j m + vel j (Z.of_nat m)
 end.
Definition same a b := Int.eq (Float32.to_bits a) (Float32.to_bits b).
Lemma first j : 1<=j ->
 Landing1494.rebound (D.dy (4*j))=half (lift j).
Proof.
 intro L. apply D.bits.
 assert (C:forallb (fun n=>same (Landing1494.rebound (D.dy (4*Z.of_nat n)))
                          (half (lift (Z.of_nat n)))) (seq 1 19)=true)
   by (vm_compute;reflexivity).
 destruct (Z_lt_ge_dec j 20) as [H|H].
 - rewrite forallb_forall in C. specialize (C (Z.to_nat j) ltac:(apply in_seq;lia)).
   rewrite Z2Nat.id in C by lia. exact C.
 - unfold D.dy,D.speed,lift. assert (B:(4*j <? 76)=false) by (apply Z.ltb_ge;lia). rewrite B.
   rewrite Z.min_l by lia. vm_compute. reflexivity.
Qed.

Definition unit_test n :=
 same (Flight1591.gravity (half n)) (half (Z.max (-150) (n-8))) &&
 match P.fixed35 (Float32.div (half n) (single_int 4)) with
 | Some i => i =? n*4294967296 | None => false end.
Lemma units : forallb (fun i=>unit_test (Z.of_nat i-150)) (seq 0 226)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma step n : -150<=n<=75 ->
 Flight1591.gravity (half n)=half (Z.max (-150) (n-8)) /\
 P.fixed35 (Float32.div (half n) (single_int 4))=Some (n*4294967296).
Proof.
 intros N. pose proof units as C. rewrite forallb_forall in C.
 specialize (C (Z.to_nat (n+150)) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id in C by lia. replace (n+150-150) with n in C by lia.
 unfold unit_test in C. apply andb_true_iff in C as [Q U].
 split;[apply D.bits;exact Q|].
 destruct (P.fixed35 (Float32.div (half n) (single_int 4))) as [a|] eqn:E;
   [apply Z.eqb_eq in U;rewrite U;reflexivity|discriminate].
Qed.
Lemma range j k : 0<=k -> -150<=vel j k<=75.
Proof.
 intro K. assert (B:0<=k/4) by (apply Z.div_pos;lia).
 unfold vel. split; [apply Z.le_max_l|apply Z.max_lub;[lia|]].
 pose proof (Z.le_min_l 75 (4*j)). unfold lift. lia.
Qed.
Lemma law j k : 0<=k ->
 Flight1591.gravity (half (vel j k))=half (vel j (k+4)).
Proof.
 intro L. rewrite (proj1 (step _ (range j k L))).
 assert (U:(k+4)/4=k/4+1).
 { replace (k+4) with (k+1*4) by ring. rewrite Z.div_add by lia. reflexivity. }
 unfold vel. rewrite U. f_equal. lia.
Qed.

(** The two timing tests compare the maximum possible net loss with
    a launch from the six cells, including a snap up on first contact.
    The finite computation is on small integers only. *)
Definition bound j k :=
 let t := 4*j+Z.of_nat k in
 let drop := 2*D.dist (4*j)-sum j k in
 (Z.of_nat k <? 21) ||
 ((if t <=? 135 then drop <=? 13410 else true) &&
  (if t <=? 137 then drop <=? 13710 else true)).
Lemma limits : forallb (fun a=>forallb (bound (Z.of_nat a)) (seq 0 138)) (seq 1 34)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma loss j k : 1<=j -> 21<=Z.of_nat k -> 4*j+Z.of_nat k<=137 ->
 2*D.dist (4*j)-sum j k<=13710 /\
 (4*j+Z.of_nat k<=135 -> 2*D.dist (4*j)-sum j k<=13410).
Proof.
 intros J N M. pose proof limits as V. rewrite forallb_forall in V.
 specialize (V (Z.to_nat j) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id in V by lia. rewrite forallb_forall in V.
 specialize (V k ltac:(apply in_seq;lia)).
 unfold bound in V. cbn zeta in V.
 assert (A:(Z.of_nat k <? 21)=false) by (apply Z.ltb_ge;lia).
 assert (B:(4*j+Z.of_nat k <=? 137)=true) by (apply Z.leb_le;lia).
 rewrite A,B,orb_false_l,andb_true_iff,Z.leb_le in V.
 split;[tauto|]. intro E.
 assert (C:(4*j+Z.of_nat k <=? 135)=true) by (apply Z.leb_le;lia).
 rewrite C,Z.leb_le in V. tauto.
Qed.
Local Open Scope R_scope.
Inductive arc (j:Z) (b:float32) : nat -> float32 -> Prop :=
 | start : arc j b O b
 | next k y : arc j b k y -> finite32 y -> -8100<=real32 y<=8100 ->
   arc j b (S k) (Flight1191.air y (half (vel j (Z.of_nat k)))).

Lemma height j b k y : arc j b k y ->
 -IZR (Z.of_nat k)/2048<=real32 y-real32 b-IZR (sum j k)/8<=IZR (Z.of_nat k)/2048.
Proof.
 intro C. induction C as [|k y O0 H Y B].
 - change (IZR (sum j O)) with 0. change (IZR (Z.of_nat O)) with 0. lra.
 - pose proof (range j (Z.of_nat k) ltac:(lia)) as U.
   destruct (P.fixed_value _ _ (proj2 (step _ U))) as [I J].
   rewrite mult_IZR in J. unfold P.den in J. destruct U as [L M].
   apply IZR_le in L,M.
   destruct (T11Ground.plus13 _ _ Y I ltac:(lra)) as [_ [_ A]].
   change (sum j (S k)) with (sum j k+vel j (Z.of_nat k))%Z.
   rewrite Nat2Z.inj_succ,succ_IZR,plus_IZR. unfold Flight1191.air. lra.
Qed.

(** Horizontal displacement is the sum of velocity quarters and actual
    corrections, with the rounding error handled separately. A controller
    path need not keep the same direction. *)
Inductive axis (x:float32) : nat -> float32 -> R -> Prop :=
 | zero : axis x O x 0
 | travel k u v p a :
   axis x k u a -> PinLate.valid u -> finite32 v -> -512<=real32 v<=512 ->
   axis x (S k) p (a+real32 v/4+(real32 p-real32 (Flight1191.air u v))).
Lemma offset x k p a : axis x k p a ->
 -IZR (Z.of_nat k)/50<=real32 p-real32 x-a<=IZR (Z.of_nat k)/50.
Proof.
 intro A. induction A as [|k u v p a B H [U V] W Y].
 - change (IZR (Z.of_nat O)) with 0. lra.
 - pose proof (proj2 (Flight1191.air_ok _ _ U V W Y)).
   rewrite Nat2Z.inj_succ,succ_IZR. lra.
Qed.

Definition interval (k:nat) lo hi a b x :=
 lo-b-IZR (Z.of_nat k)/50<=real32 x<=hi-a+IZR (Z.of_nat k)/50.
Definition box j n x h z ax bx az bz :=
 interval (S n) 1489 1512 ax bx x /\
 -1939-IZR (sum j n)/8-IZR (Z.of_nat n)/2048 <= real32 h <=
 -1940-IZR (sum j (S n))/8+IZR (Z.of_nat (S n))/2048 /\
 interval (S n) (-2788) (-2765) az bz z.

(** The last quarter crosses the road from above. The grade proof
    uses both observed float heights and the JP or US triangles. *)
Definition contact d t j n h p q :=
 exists a b y f g,
  arc j h n y /\ finite32 y /\ -8100<=real32 y<=8100 /\
  F.segment t a b p q /\ F.patch p q /\
  F.road_query d b f /\ F.road_query d q g /\ f<=real32 y /\
  real32 (Flight1191.air y (half (vel j (Z.of_nat n))))<=g.

Lemma touch d t j n h p q :
 F.data t -> (1<=j)%Z -> contact d t j n h p q ->
 F.patch p q /\ (21<=Z.of_nat (S n))%Z /\
 -1939-IZR (sum j n)/8-IZR (Z.of_nat n)/2048 <= real32 h <=
 -1940-IZR (sum j (S n))/8+IZR (Z.of_nat (S n))/2048.
Proof.
 intros T0 J (a&b&y&f&g&H&V&L&A&B&U&W&G&R).
 split;[exact B|].
 pose proof (height _ _ _ _ H) as K.
 pose proof (height _ _ _ _ (next _ _ _ _ H V L)) as Q.
 pose proof (F.level _ _ _ U). pose proof (F.level _ _ _ W).
 destruct (F.movement _ _ _ _ _ T0 A) as [_ [Z0 _]].
 unfold F.patch in B. unfold F.grade_at in *.
 split;[|lra].
 assert (M:IZR (vel j (Z.of_nat n))/2 < -16).
 { apply (F.descent d t a b p q _ T0).
   split;[exact A|]. exists f,g,(real32 y),(real32 (Flight1191.air y (half (vel j (Z.of_nat n))))).
   split;[exact U|]. split;[exact W|]. split;[exact G|]. split;[exact R|].
   pose proof (range j (Z.of_nat n) ltac:(lia)) as P0.
     destruct (P.fixed_value _ _ (proj2 (step _ P0))) as [I E].
     rewrite mult_IZR in E. unfold P.den in E.
     destruct P0 as [D0 D1]. apply IZR_le in D0,D1.
     destruct (T11Ground.plus13 _ _ V I ltac:(lra)) as [_ [_ P1]].
     unfold Flight1191.air. lra. }
 assert (R0:(vel j (Z.of_nat n)< -32)%Z) by (apply lt_IZR;lra).
 assert (DV: (Z.of_nat n/4*4<=Z.of_nat n)%Z) by
   (rewrite Z.mul_comm; apply Z.mul_div_le;lia).
 unfold vel,lift in R0. lia.
Qed.

(** The rebound cannot begin below the unsnapped contact height.
    Pre-contact flight begins with zero lift. Charge a full four
    quarters for the rebound movement even on earlier contact. *)
Lemma mono k m : (0<=k<=m)%Z -> (D.dist k<=D.dist m)%Z.
Proof.
 intros [K M]. assert (B:forall n,(D.dist k<=D.dist (k+Z.of_nat n))%Z).
 { intro n. induction n as [|n I].
   - rewrite Nat2Z.inj_0,Z.add_0_r. lia.
   - rewrite Nat2Z.inj_succ.
     replace (k+Z.succ (Z.of_nat n))%Z with ((k+Z.of_nat n)+1)%Z by lia.
     destruct (D.law (k+Z.of_nat n) ltac:(lia)) as [A [[L R] _]]. lia. }
 specialize (B (Z.to_nat (m-k))). replace (k+Z.of_nat (Z.to_nat (m-k)))%Z with m in B by lia.
 exact B.
Qed.
Definition prior j s h := exists k y, D.ordinary s k y /\
 (k<=4*j)%Z /\ real32 y<=real32 h.
Lemma early j n s h : (1<=j)%Z -> prior j s h ->
 (21<=Z.of_nat (S n))%Z ->
 real32 h<= -1940-IZR (sum j (S n))/8+IZR (Z.of_nat (S n))/2048 ->
 ((4*j+Z.of_nat (S n)<=135)%Z -> real32 s< -263) /\
 (-220<=real32 s -> (138<=4*j+Z.of_nat (S n))%Z).
Proof.
 intros J (k&y&C&U&B) N H. destruct (D.height _ _ _ C) as [A K].
 pose proof (mono k (4*j) ltac:(lia)) as L. apply IZR_le in L.
 destruct (Z_le_gt_dec (4*j+Z.of_nat (S n)) 137) as [M|M];[|split;[intro;exfalso;lia|intro;lia]].
 assert (W:IZR k+IZR (Z.of_nat (S n))<=137).
 { rewrite <- plus_IZR. apply IZR_le. lia. }
 destruct (loss j (S n) J N M) as [X Q].
 apply IZR_le in X. rewrite minus_IZR,mult_IZR in X.
 split.
 - intro V. specialize (Q V). apply IZR_le in Q. rewrite minus_IZR,mult_IZR in Q. lra.
 - intro V. exfalso. lra.
Qed.

Definition result d t := forall j n h p q,
 (1<=j)%Z -> contact d t j n h p q ->
 (21<=Z.of_nat (S n))%Z /\
 (forall x z a b ax bx az bz, axis x (S n) p a -> axis z (S n) q b ->
   ax<=a<=bx -> az<=b<=bz -> box j n x h z ax bx az bz) /\
 (forall x z, F.launch d x z -> ~F.flight t x z (Z.of_nat (S n)) p q) /\
 (forall s, prior j s h ->
   ((4*j+Z.of_nat (S n)<=135)%Z -> real32 s< -263) /\
   (D.band s -> (138<=4*j+Z.of_nat (S n))%Z)).
Lemma result_ok d t : F.data t -> F.terrain d -> result d t.
Proof.
 intros A B j n h p q J C.
 destruct (touch _ _ _ _ _ _ _ A J C) as [P0 [N Y]].
 split;[exact N|]. split.
 - intros x z a b ax bx az bz X Z0 E G.
   pose proof (offset _ _ _ _ X). pose proof (offset _ _ _ _ Z0).
   unfold F.patch in P0. unfold box,interval. split;[lra|]. split;[exact Y|lra].
 - split.
   + intros x z L O. pose proof (F.horizon_ok _ _ B A _ _ _ _ _ L O P0). lia.
   + intros s W. destruct (early j n s h J W N (proj2 Y)) as [L O].
     split;[exact L|intros [U _];exact (O U)].
Qed.
Definition boundary := D.boundary /\
 (forall j, (1<=j)%Z -> Landing1494.rebound (D.dy (4*j))=half (lift j)) /\
 (forall j k, (0<=k)%Z ->
    Flight1591.gravity (half (vel j k))=half (vel j (k+4))) /\
 (forall x z, In (x,z) D.cells -> D.band (D.release x z)) /\
 result EarlyGround.jp T.jp /\ result EarlyGround.us T.us.
Theorem checked : boundary.
Proof.
 destruct F.terrain_ok as [U V]. destruct F.band as [I J].
 destruct RorySteering.checked as [[A _] [B _]].
 split;[exact D.checked|]. split;[exact first|]. split;[exact law|].
 split;[exact D.starts|]. split;[exact (result_ok _ _ (conj I A) U)|
 exact (result_ok _ _ (conj J B) V)].
Qed.
End Spent1541.
Theorem spent1541_checked : Spent1541.boundary.
Proof. exact Spent1541.checked. Qed.

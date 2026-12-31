(** Can an earlier airborne slide change to freefall before the first
    T11 landing?  Conditional extension of the calculator's P cut.
    Counts are movements backwards from touchdown.  The JP and US
    data checks are local.  No reachability or camera assumption is
    discharged by this file. *)
From Coq Require Import List ZArith Lia Bool Reals Lra.
From compcert Require Import AST Floats.
From PSS.Proofs Require Import Mesh RailGate T11Ground T11Facing
   SkipGround StaticGap Plane32 EarlyGround Brake868 Headroom Relaunch
   Flight1191 RoryCosine RorySteering Drift ArchExit AirSteering TwinLanding TwinApproach TwinCuboids.
Import PSSMesh ListNotations.
Module TwinDrift.
Module B := Brake868.
Module E := EarlyGround.
Module F := T11Facing.
Module K := RorySteering.
Module A := Flight1191.
Module P := Plane32.
Local Open Scope Z_scope.

Definition region t := (B.high B.y t <? -6001) || (3201 <? B.low B.y t) ||
                       (B.high (SkipGround.plane 2 (-1) 0) t <=? 9984).
Definition mesh d := forallb (fun f=>match f with
  | Some t => region t | None => false end) (Relaunch.floors d).
Lemma jp_mesh : mesh E.jp=true. Proof. vm_compute;reflexivity. Qed.
Lemma us_mesh : mesh E.us=true. Proof. vm_compute;reflexivity. Qed.

(** This scan covers up to 38 earlier turns, including signed
    wrap.  Represent bins near zero by adding a full revolution. *)
Definition base k := if 16*k <? 30000 then 16*k+65536 else 16*k.
Definition earliest k :=
 Z.max 9 ((Z.max (51297-base k) (base k-51327)+512)/513).
Definition lower j := Z.min (748-28*j) (1376-52*j).
Definition limit k := lower (earliest k)*P.scale.
Definition valid k a c :=
 if 38 <? earliest k then true else
 match P.fixed35 a,P.fixed35 c with
 | Some u,Some w =>
    (limit k <=? 294*(w-2*u)) && (limit k <=? 490*(w-2*u))
 | _,_=>false end.
Fixpoint scan k (l:list (init_data*init_data)) :=
 match l with
 | []=>true
 | (Init_float32 a,Init_float32 c)::r=>valid k a c && scan (k+1) r
 | _=>false end.
Definition tested table := scan 0 (F.dirs table)=true.
Lemma jp_scan : tested F.jp. Proof. vm_compute;reflexivity. Qed.
Lemma us_scan : tested F.us. Proof. vm_compute;reflexivity. Qed.

Lemma scanned l k n a c :
 scan k l=true -> nth_error l n=Some (Init_float32 a,Init_float32 c) ->
 valid (k+Z.of_nat n) a c=true.
Proof.
 revert k n. induction l as [|[h g] l IH]; intros k [|n] T H; try discriminate.
 - cbn in H. inversion H;subst. apply andb_true_iff in T.
   rewrite Z.add_0_r. exact (proj1 T).
 - destruct h,g;try discriminate. apply andb_true_iff in T.
   replace (k+Z.of_nat (S n)) with (k+1+Z.of_nat n) by lia.
   exact (IH _ _ (proj2 T) H).
Qed.

Definition cone j a := -14224-513*j<=a<= -14209+513*j.
Lemma early j a : 9<=j<=38 -> cone j a ->
 earliest (Z.of_nat (RoryCosine.bin a))<=j.
Proof.
 intros J Y. unfold cone in Y. unfold earliest,base,RoryCosine.bin.
 rewrite Z2Nat.id by (apply Z.div_pos;[apply Z.mod_pos_bound|];lia).
 assert (M: 65521+a<=
     (if 16*(a mod 65536/16) <? 30000 then 16*(a mod 65536/16)+65536
      else 16*(a mod 65536/16))<=65536+a).
 { destruct (Z_lt_ge_dec a 0).
   - assert (U:a mod 65536=65536+a) by (symmetry;apply Z.mod_unique with (-1);lia).
     rewrite U. pose proof (Z.div_mod (65536+a) 16 ltac:(lia)).
     pose proof (Z.mod_pos_bound (65536+a) 16 ltac:(lia)).
     destruct (16*((65536+a)/16) <? 30000) eqn:J0;lia.
   - rewrite Z.mod_small by lia. pose proof (Z.div_mod a 16 ltac:(lia)).
     pose proof (Z.mod_pos_bound a 16 ltac:(lia)).
     destruct (16*(a/16) <? 30000) eqn:J0;lia. }
 apply Z.max_lub;[lia|]. apply Z.lt_succ_r.
 apply Z.div_lt_upper_bound;[lia|]. lia.
Qed.

Definition forward table :=
 A.read_coeff table (-14216) (-65675012) 13798281=true.
Lemma jp_forward : forward F.jp. Proof. vm_compute;reflexivity. Qed.
Lemma us_forward : forward F.us. Proof. vm_compute;reflexivity. Qed.

Local Open Scope R_scope.
Local Opaque StaticGap.whole StaticGap.group Headroom.height.

Lemma prior d i t x z :
 P.all_faces d -> mesh d=true -> Relaunch.site d i t x z ->
 -6000<=real32 (Headroom.height t x z)<=3200 ->
 2*IZR x-IZR z<=9984.
Proof.
 intros G M S Y.
 destruct (Relaunch.project _ _ _ _ _ G S) as (h&H&_&_&R).
 destruct (SkipGround.project _ _ _ _ H) as [_ [W [_ D]]].
 specialize (D 2%Z (-1)%Z 0%Z). unfold SkipGround.spans in D,W.
 unfold mesh in M. rewrite forallb_forall in M.
 specialize (M _ (StaticGap.member _ _ _ _ (proj1 S))).
 change (region t=true) in M. unfold region in M.
 rewrite !orb_true_iff,!Z.ltb_lt,Z.leb_le in M.
 destruct M as [[M|M]|M];[apply IZR_lt in M|apply IZR_lt in M|apply IZR_le in M];lra.
Qed.

(** m final freefall movements, with no change of facing on a
    freefall tick. The earlier air slide may turn at each movement. *)
Inductive history (table:list init_data) (m:Z) : Z -> Z -> float32 -> Prop :=
| finish : forall a v, (-14224<=a<= -14209)%Z -> finite32 v -> 307<=real32 v<=308 ->
    history table m 0 a v
| older : forall j a v b w r, history table m j b w ->
    ArchExit.regular table a v b w r -> ((j<m)%Z -> a=b) ->
    history table m (j+1) a v.

Lemma bounds table m j a v : ArchExit.ranges table -> history table m j a v ->
 (0<=j)%Z /\ cone (Z.max 0 (j-m)) a /\ finite32 v /\
 307-4/25*IZR j<=real32 v<=308+286/100*IZR j.
Proof.
 intros T H. induction H as [a v H V L|j a v b w r _ [J [C [W D]]] U M].
 - unfold cone. repeat split;try exact V;try lia;lra.
 - pose proof (T _ _ _ _ _ U) as [A0 [_ [B0 _]]].
   assert (V:finite32 v).
   { destruct U as [[(g&s&c&n&_&V&_) _]|(g&(ang&s&c&n&_&V&_)&_)];exact V. }
   unfold cone in *. rewrite plus_IZR.
   repeat split;try exact V;try lia;lra.
Qed.
Lemma speed table m j a v : ArchExit.ranges table -> history table m j a v ->
 (j<=62)%Z -> finite32 v /\ 294<=real32 v<=490.
Proof.
 intros T H B0. destruct (bounds _ _ _ _ _ T H) as [_ [_ [V L]]].
 apply IZR_le in B0. split;[exact V|lra].
Qed.

Lemma direction table j a u w v :
 tested table -> K.lookup table a u w -> cone j a -> (9<=j<=38)%Z ->
 294<=v<=490 -> IZR (lower j)<=v*(real32 w-2*real32 u).
Proof.
 intros T H C J B0. pose proof (scanned (F.dirs table) 0 (RoryCosine.bin a) _ _ T H) as D.
 rewrite Z.add_0_l in D. pose proof (early _ _ J C) as I.
 unfold valid in D. destruct (38 <? earliest (Z.of_nat (RoryCosine.bin a)))%Z eqn:B1;[lia|].
 destruct (P.fixed35 u) as [i|] eqn:U;try discriminate.
 destruct (P.fixed35 w) as [k|] eqn:W;try discriminate.
 destruct (P.fixed_value _ _ U) as [_ X]. destruct (P.fixed_value _ _ W) as [_ Z0].
 apply andb_true_iff in D as [L R]. unfold limit,P.scale in L,R.
 apply Z.leb_le in L,R. assert (M0:(lower j<=lower (earliest (Z.of_nat (RoryCosine.bin a))))%Z)
   by (unfold lower;lia).
 apply IZR_le in L,R,M0.
 rewrite !mult_IZR,!minus_IZR,!mult_IZR in L,R.
 rewrite X,Z0. unfold P.den.
 destruct (Rle_dec 0 (IZR k-2*IZR i)) as [M|M].
 - pose proof (Rmult_le_compat_r _ _ _ M (proj1 B0)). lra.
 - assert (v*(IZR k-2*IZR i)>=490*(IZR k-2*IZR i)) by nra. lra.
Qed.

Definition pos := TwinApproach.pos.
Definition inside := TwinApproach.inside.

(** The last fixed-facing movements. The lateral component can be
    anything between -10 and 10, including a different value each time. *)
Lemma lateral x a b u v :
 inside x -> finite32 a -> -1<=real32 a<=1 -> finite32 b -> -1<=real32 b<=1 ->
 finite32 u -> 294<=real32 u<=490 -> finite32 v -> -10<=real32 v<=10 ->
 -101/10 <= 4*(real32 (A.air x (AirSteering.component a b u v))-real32 x)-
              real32 u*real32 a <= 101/10.
Proof.
 intros [X L] U H V J F1 S F2 T.
 assert (P0:-490<=real32 u*real32 a<=490) by nra.
 assert (P1:-10<=real32 v*real32 b<=10) by nra.
 destruct (T11Ground.mul13 _ _ F1 U ltac:(lra)) as [M [_ M1]].
 destruct (T11Ground.mul13 _ _ F2 V ltac:(lra)) as [N [_ N1]].
 destruct (T11Ground.plus13 _ _ M N ltac:(lra)) as [W [_ W1]].
 pose proof (A.air_ok _ _ X L W ltac:(lra)) as [_ D].
 unfold AirSteering.component. lra.
Qed.
Lemma fixed_step table m k a c d e f v r x z :
 K.tables table -> forward table -> ArchExit.ranges table ->
 (0<=k<100)%Z -> (9+k/4 < m)%Z ->
 history table m (9+k/4) a v -> K.lookup table a c d ->
 K.lookup table (a+16384) e f ->
 finite32 r -> -10<=real32 r<=10 -> inside x -> inside z ->
 140 <= pos x z -
 pos (A.air x (AirSteering.component c e v r)) (A.air z (AirSteering.component d f v r)).
Proof.
 intros L W T I M H D R F0 S X Z0.
 pose proof (bounds _ _ _ _ _ T H) as [_ [B0 _]].
 pose proof (Z.div_mod k 4 ltac:(lia)) as E3. pose proof (Z.mod_pos_bound k 4 ltac:(lia)) as E4.
 assert (IC:(9+k/4<=62)%Z) by lia.
 pose proof (speed _ _ _ _ _ T H IC) as [V E0].
 assert (J:(-14224<=a<= -14209)%Z) by (unfold cone in B0;lia).
 destruct (L _ _ _ D) as [C [C1 [D0 [D1 _]]]].
 destruct (L _ _ _ R) as [E [E1 [F0' [F1 _]]]].
 pose proof (lateral _ _ _ _ _ X C C1 E E1 V E0 F0 S) as P0.
 pose proof (lateral _ _ _ _ _ Z0 D0 D1 F0' F1 V E0 F0 S) as P1.
 unfold K.lookup in D. rewrite (TwinCuboids.yaw _ J) in D.
 destruct (A.values table (-14216)%Z (-65675012)%Z 13798281%Z c d W D) as [_ [_ [G0 G1]]].
 change (real32 c= -65675012/67108864) in G0.
 change (real32 d=13798281/67108864) in G1.
 rewrite G0 in P0. rewrite G1 in P1. unfold pos,TwinApproach.pos. lra.
Qed.

Inductive fixed (table:list init_data) (m:Z) : Z -> float32 -> float32 -> Prop :=
| begin_fixed : forall x z, 10950<pos x z -> fixed table m 0 x z
| previous_fixed : forall k x z a c d e f v r,
    (0<=k<100)%Z -> (9+k/4<m)%Z -> history table m (9+k/4) a v ->
    K.lookup table a c d -> K.lookup table (a+16384) e f ->
    finite32 r -> -10<=real32 r<=10 -> inside x -> inside z ->
    fixed table m k (A.air x (AirSteering.component c e v r))
                    (A.air z (AirSteering.component d f v r)) ->
    fixed table m (k+1) x z.
Lemma fixed_ok table m k x z :
 K.tables table -> forward table -> ArchExit.ranges table ->
 fixed table m k x z -> (0<=k<100)%Z /\ 10950+140*IZR k<pos x z.
Proof.
 intros L W T H. induction H as [x z D|k x z a c d e f v r I M H D R F0 S X Z0 _ [_ P0]].
 - split;[lia|]. change (10950+140*0<pos x z). lra.
 - pose proof (fixed_step _ _ _ _ _ _ _ _ _ _ _ _ L W T I M H D R F0 S X Z0).
   rewrite plus_IZR. split;[|lra].
   destruct X as [_ B0],Z0 as [_ B1]. unfold pos,TwinApproach.pos in *.
   assert (Y:IZR k<99) by lra. change (IZR k<IZR 99) in Y. apply lt_IZR in Y. lia.
Qed.

(** A turn uses a genuine binary32 product and position addition.
    k/4 is the effective number of turns. Earlier freefall steps do
    not count toward that budget. *)
Local Open Scope Z_scope.
Definition delta k := Z.min (747-7*k) (1375-13*k).
Definition gain k := if k<=?105 then (k-36)*(1494-7*(k+35))
                     else 35466+(k-105)*(2750-13*(k+104)).
Lemma next k : 36<=k<156 -> gain (k+1)=gain k+2*delta k /\
 delta k+1<=lower (k/4).
Proof.
 intros L. unfold gain,delta,lower.
 pose proof (Z.div_mod k 4 ltac:(lia)). pose proof (Z.mod_pos_bound k 4 ltac:(lia)).
 split;[|lia].
 destruct (Z_le_gt_dec k 104) as [Cut|Cut].
 - rewrite (proj2 (Z.leb_le (k+1) 105) ltac:(lia)).
   rewrite (proj2 (Z.leb_le (k) 105) ltac:(lia)).
   rewrite Z.min_l by lia. ring.
 - destruct (Z.eq_dec k 105) as [->|Q];[reflexivity|].
   rewrite (proj2 (Z.leb_gt (k+1) 105) ltac:(lia)).
   rewrite (proj2 (Z.leb_gt (k) 105) ltac:(lia)).
   rewrite Z.min_r by lia. ring.
Qed.
Lemma positive k : 36<=k<=156 -> 0<=gain k.
Proof.
 intro H. unfold gain. destruct (k<=?105) eqn:I.
 - apply Z.mul_nonneg_nonneg;lia.
 - assert (0<=(156-k)*(k-105)) by (apply Z.mul_nonneg_nonneg;lia). nia.
Qed.
Definition moves m k := k/4+Z.max 0 (m-9).
Local Open Scope R_scope.
Lemma quarter table m k a u w v x z :
 K.tables table -> tested table -> ArchExit.ranges table ->
 (36<=k<156)%Z -> (0<=m<=33)%Z -> history table m (moves m k) a v -> K.lookup table a u w ->
 inside x -> inside z ->
 IZR (delta k) <=
 4*(pos x z-pos (A.air x (Float32.mul v u)) (A.air z (Float32.mul v w))).
Proof.
 intros L T G I M J H [X BX] [Z0 BZ].
 pose proof (bounds _ _ _ _ _ G J) as [_ [C _]].
 pose proof (Z.div_mod k 4 ltac:(lia)). pose proof (Z.mod_pos_bound k 4 ltac:(lia)).
 assert (J0:(9<=k/4<=38)%Z) by lia.
 assert (IC:(moves m k<=62)%Z) by (unfold moves;lia).
 pose proof (speed _ _ _ _ _ G J IC) as [V S].
 assert (CI:cone (k/4) a) by (unfold cone,moves in *;lia).
 destruct (L _ _ _ H) as [U [UB [Q [N _]]]].
 pose proof (direction _ _ _ _ _ _ T H CI J0 S) as D.
 pose proof (IZR_le _ _ (proj2 (next k I))) as D0. rewrite plus_IZR in D0.
 assert (X1:-490<=real32 v*real32 u<=490) by nra.
 assert (Z1:-490<=real32 v*real32 w<=490) by nra.
 destruct (T11Ground.mul13 _ _ V U ltac:(lra)) as [F1 [_ P1]].
 destruct (T11Ground.mul13 _ _ V Q ltac:(lra)) as [F2 [_ P2]].
 destruct (A.air_ok _ _ X BX F1 ltac:(lra)) as [_ D1].
 destruct (A.air_ok _ _ Z0 BZ F2 ltac:(lra)) as [_ D2].
 unfold pos,TwinApproach.pos. rewrite Rmult_minus_distr_l in D. rewrite Rmult_comm with (r1:=2) (r2:=real32 u) in D.
 rewrite <-Rmult_assoc in D. lra.
Qed.


Inductive earlier (table:list init_data) (m:Z) : Z -> float32 -> float32 -> Prop :=
| begin_slide : forall x z, (0<=m)%Z -> fixed table m (4*Z.max 0 (m-9)) x z ->
    earlier table m 36 x z
| previous_slide : forall k x z a u w v, (36<=k<156)%Z ->
    history table m (moves m k) a v -> K.lookup table a u w -> inside x -> inside z ->
    earlier table m k (A.air x (Float32.mul v u)) (A.air z (Float32.mul v w)) ->
    earlier table m (k+1) x z.
Lemma cost table m k x z :
 K.tables table -> tested table -> forward table -> ArchExit.ranges table ->
 earlier table m k x z ->
 (36<=k<=156)%Z /\ (0<=m<=33)%Z /\ IZR (gain k)<8*(pos x z-10950).
Proof.
 intros L T W G H. induction H as [x z M0 D|k x z a u w v I J H X Z0 _ [_ [M R]]].
 - pose proof (fixed_ok _ _ _ _ _ L W G D) as [I A0].
   pose proof (IZR_le _ _ (proj1 I)). split;[lia|]. split;[lia|].
   change (0<8*(pos x z-10950)). lra.
 - pose proof (quarter _ _ _ _ _ _ _ _ _ L T G I M J H X Z0) as D.
   split;[lia|]. split;[lia|]. rewrite (proj1 (next k I)),plus_IZR,mult_IZR. lra.
Qed.

Definition out d x z :=
 10950<pos x z /\
 (forall X Z0, 2*X-Z0<=10550 -> real32 x<=X+130 -> Z0-130<=real32 z -> False) /\
 (forall i t j n, Relaunch.site d i t j n ->
  -6000<=real32 (Headroom.height t j n)<=3200 ->
  real32 x<=IZR j+130 -> IZR n-130<=real32 z -> False).
Lemma out_ok d x z : P.all_faces d -> mesh d=true -> 10950<pos x z -> out d x z.
Proof.
 intros P0 M H. split;[exact H|]. unfold pos,TwinApproach.pos in H. split.
 - intros X Z0 V Q B0. lra.
 - intros i t j n S Y X Z0. pose proof (prior _ _ _ _ _ P0 M S Y). lra.
Qed.
Definition barrier d table :=
 (forall m k x z, fixed table m k x z -> (0<=k<100)%Z /\ out d x z) /\
 (forall m k x z, earlier table m k x z -> (m<=33)%Z /\ out d x z).
Lemma barrier_ok d table :
 P.all_faces d -> mesh d=true -> K.result table -> Drift.high table ->
 tested table -> forward table -> barrier d table.
Proof.
 intros P0 M R H T W. pose proof (ArchExit.ranges_ok _ R H) as G.
 split;intros m k x z U.
 - destruct (fixed_ok _ _ _ _ _ (proj1 R) W G U) as [I J].
   split;[exact I|]. apply (out_ok _ _ _ P0 M). pose proof (IZR_le _ _ (proj1 I)). lra.
 - destruct (cost _ _ _ _ _ (proj1 R) T W G U) as [I [Y D]].
   split;[exact (proj2 Y)|]. apply (out_ok _ _ _ P0 M). pose proof (IZR_le _ _ (positive _ I)). lra.
Qed.

Definition boundary := barrier E.jp F.jp /\ barrier E.us F.us.
Theorem checked : boundary.
Proof.
 destruct P.checked as [J U]. destruct K.checked as [J1 U1].
 destruct Drift.checked as [_ [_ [_ [J2 [U2 _]]]]].
 exact (conj (barrier_ok _ _ J jp_mesh J1 J2 jp_scan jp_forward)
             (barrier_ok _ _ U us_mesh U1 U2 us_scan us_forward)).
Qed.
End TwinDrift.
Theorem twin_drift_checked : TwinDrift.boundary.
Proof. exact TwinDrift.checked. Qed.

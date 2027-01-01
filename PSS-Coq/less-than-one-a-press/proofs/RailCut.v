(** Ordinary approach to the 1033 landing, before spending the last
    uncapped ground slide. Test a sector of 401 possible final facings. The static cut is at the start of the last
    nine updates. Earlier origins need at least four more air quarters.
    The surface check is reused from TwinApproach. *)
From Coq Require Import List ZArith Lia Bool Reals Lra.
From compcert Require Import AST Floats.
From PSS.Proofs Require Import Mesh RailGate T11Ground T11Facing
   SkipGround StaticGap Plane32 EarlyGround Brake868 Headroom Relaunch
   Flight1191 RoryCosine RorySteering Drift ArchExit TwinApproach.
Import PSSMesh ListNotations.
Module RailCut.
Module B := Brake868.
Module E := EarlyGround.
Module F := T11Facing.
Module K := RorySteering.
Module A := Flight1191.
Module P := Plane32.
Local Open Scope Z_scope.

(** j counts backwards from the last movement. A table entry can
    represent any of 16 yaw values. Test the earliest j that could
    use this entry in the part of the flight under consideration. *)
Definition base k := if k <? 2048 then 16*k else 16*k-65536.
Definition earliest k :=
 Z.max 9 ((Z.max (-14015-base k) (base k+13600)+512)/513).
Definition limit k := (740-32*earliest k)*P.scale.
Definition valid k a c :=
 if 35 <? earliest k then true else
 match P.fixed35 a,P.fixed35 c with
 | Some u,Some w =>
    (limit k <=? 262*(w-2*u)) && (limit k <=? 370*(w-2*u))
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
Definition cone j a := -14000-513*j<=a<= -13600+513*j.
Lemma early j a : 9<=j<=35 -> cone j a ->
 earliest (Z.of_nat (RoryCosine.bin a))<=j.
Proof.
 intros J Y. unfold cone in Y. unfold earliest,base,RoryCosine.bin.
 rewrite Z2Nat.id by (apply Z.div_pos;[apply Z.mod_pos_bound|];lia).
 destruct (Z_lt_ge_dec a 0).
 - assert (U:a mod 65536=65536+a) by (symmetry;apply Z.mod_unique with (-1);lia).
   rewrite U.
   pose proof (Z.div_mod (65536+a) 16 ltac:(lia)).
   pose proof (Z.mod_pos_bound (65536+a) 16 ltac:(lia)).
   assert (T:((65536+a)/16 <? 2048)=false) by (apply Z.ltb_ge;lia).
   rewrite T. apply Z.max_lub;[lia|]. apply Z.lt_succ_r.
   apply Z.div_lt_upper_bound;[lia|]. lia.
 - rewrite Z.mod_small by lia.
   pose proof (Z.div_mod a 16 ltac:(lia)).
   pose proof (Z.mod_pos_bound a 16 ltac:(lia)).
   assert (T:(a/16 <? 2048)=true) by (apply Z.ltb_lt;lia).
   rewrite T. apply Z.max_lub;[lia|]. apply Z.lt_succ_r.
   apply Z.div_lt_upper_bound;[lia|]. lia.
Qed.

Local Open Scope R_scope.
Local Opaque StaticGap.whole StaticGap.group Headroom.height.

(** Every tick reads the two actual direction entries and permits all
    ordinary intended strengths. The history below counts from the
    velocity used at touchdown, backwards toward its source. *)
Inductive history (table:list init_data) : Z -> Z -> float32 -> Prop :=
| finish : forall a v, (-14000<=a<= -13600)%Z -> finite32 v -> 268<=real32 v<=269 ->
    history table 0 a v
| older : forall j a v b w, history table j b w -> K.tick table a v b w ->
    history table (j+1) a v.

Lemma bounds table j a v : ArchExit.ranges table -> history table j a v ->
 (0<=j)%Z /\ cone j a /\ finite32 v /\
 268-4/25*IZR j<=real32 v<=269+286/100*IZR j.
Proof.
 intros T H. induction H as [a v H V L|j a v b w _ [J [C [W D]]] U].
 - unfold cone. repeat split;try exact V;try lia;lra.
 - pose proof (T a v b w 0 (or_introl (conj U eq_refl))) as [A [_ [B0 _]]].
   destruct U as (ang&s&c&m&_&V&_). unfold cone in *. rewrite plus_IZR.
   repeat split;try exact V;try lia;lra.
Qed.

Lemma direction table j a u w v :
 tested table -> K.lookup table a u w -> cone j a -> (9<=j<=35)%Z ->
 262<=v<=370 -> 740-32*IZR j<=v*(real32 w-2*real32 u).
Proof.
 intros T H C J B0. pose proof (scanned (F.dirs table) 0 (RoryCosine.bin a) _ _ T H) as D.
 rewrite Z.add_0_l in D. pose proof (early _ _ J C) as I.
 unfold valid in D. destruct (35 <? earliest (Z.of_nat (RoryCosine.bin a)))%Z eqn:B1;[lia|].
 destruct (P.fixed35 u) as [i|] eqn:U;try discriminate.
 destruct (P.fixed35 w) as [k|] eqn:W;try discriminate.
 destruct (P.fixed_value _ _ U) as [_ X]. destruct (P.fixed_value _ _ W) as [_ Z0].
 apply andb_true_iff in D as [L R]. unfold limit,P.scale in L,R.
 apply Z.leb_le in L,R. apply IZR_le in L,R,I.
 rewrite !mult_IZR,!minus_IZR,!mult_IZR in L,R.
 rewrite X,Z0. unfold P.den.
 destruct (Rle_dec 0 (IZR k-2*IZR i)) as [M|M].
 - pose proof (Rmult_le_compat_r _ _ _ M (proj1 B0)). lra.
 - assert (v*(IZR k-2*IZR i)>=370*(IZR k-2*IZR i)) by nra. lra.
Qed.

Definition pos x z := 2*real32 x-real32 z.
Definition inside x := finite32 x /\ -8192<=real32 x<=8192.

Lemma quarter table k a u w v x z :
 K.tables table -> tested table -> ArchExit.ranges table ->
 (36<=k<144)%Z -> history table (k/4) a v -> K.lookup table a u w ->
 inside x -> inside z ->
 739-8*IZR k <=
 4*(pos x z-pos (A.air x (Float32.mul v u)) (A.air z (Float32.mul v w))).
Proof.
 intros L T G I J H [X BX] [Z0 BZ].
 pose proof (bounds _ _ _ _ G J) as [_ [C [V W]]].
 pose proof (Z.div_mod k 4 ltac:(lia)). pose proof (Z.mod_pos_bound k 4 ltac:(lia)).
 assert (J0:(9<=k/4<=35)%Z) by lia.
 assert (Y:(4*(k/4)<=k)%Z) by lia. apply IZR_le in Y. rewrite mult_IZR in Y.
 destruct (L _ _ _ H) as [U [M [Q [N _]]]].
 pose proof (IZR_le _ _ (proj2 J0)).
 assert (S:262<=real32 v<=370) by lra.
 pose proof (direction _ _ _ _ _ _ T H C J0 S) as D.
 assert (X1:-370<=real32 v*real32 u<=370) by nra.
 assert (Z1:-370<=real32 v*real32 w<=370) by nra.
 destruct (T11Ground.mul13 _ _ V U ltac:(lra)) as [F1 [_ P1]].
 destruct (T11Ground.mul13 _ _ V Q ltac:(lra)) as [F2 [_ P2]].
 destruct (A.air_ok _ _ X BX F1 ltac:(lra)) as [_ D1].
 destruct (A.air_ok _ _ Z0 BZ F2 ltac:(lra)) as [_ D2].
 unfold pos. rewrite Rmult_minus_distr_l in D. rewrite Rmult_comm with (r1:=2) (r2:=real32 u) in D.
 rewrite <-Rmult_assoc in D. lra.
Qed.

(** Reverse every quarter after the last correction. Index 36 starts
    at nine full movements from the end (the landing may be partial).
    Cutting the path at any quarter allows the last hit mid-update. *)
Inductive reverse (table:list init_data) : Z -> float32 -> float32 -> Prop :=
| start : forall x z, 10550<pos x z -> reverse table 36 x z
| previous : forall k x z a u w v, (36<=k<144)%Z ->
    history table (k/4) a v -> K.lookup table a u w -> inside x -> inside z ->
    reverse table k (A.air x (Float32.mul v u)) (A.air z (Float32.mul v w)) ->
    reverse table (k+1) x z.

Lemma cost table k x z : K.tables table -> tested table -> ArchExit.ranges table ->
 reverse table k x z ->
 (36<=k<=144)%Z /\ (IZR k-36)*(1198-8*IZR k)<8*(pos x z-10550).
Proof.
 intros L T G H. induction H as [x z D|k x z a u w v I J H X Z0 _ [N R]].
 - split;[lia|]. change ((36-36)*(1198-8*36)<8*(pos x z-10550)). lra.
 - split;[lia|]. pose proof (quarter _ _ _ _ _ _ _ _ L T G I J H X Z0) as D.
   rewrite plus_IZR. nra.
Qed.

Definition barrier d table := forall k x z, reverse table k x z ->
 10550<pos x z /\
 ((40<=k)%Z -> 10940<pos x z) /\
 (forall X Z0, 2*X-Z0<=10550 -> ((40<=k)%Z \/ (X=real32 x /\ Z0=real32 z)) ->
       real32 x<=X+130 -> Z0-130<=real32 z -> False) /\
 (forall i t m n, Relaunch.site d i t m n ->
  -3900<=real32 (Headroom.height t m n)<=700 ->
  real32 x<=IZR m+130 -> IZR n-130<=real32 z -> False).
Lemma barrier_ok d table :
 P.all_faces d -> TwinApproach.mesh d=true -> K.result table -> Drift.high table -> tested table ->
 barrier d table.
Proof.
 intros P0 M R H T k x z U.
 destruct (cost _ _ _ _ (proj1 R) T (ArchExit.ranges_ok _ R H) U) as [[I J] L].
 apply IZR_le in I,J.
 assert (A:10550<pos x z) by nra. split;[exact A|]. split; [|split].
 - assert (B0:(40<=k)%Z -> 10940<pos x z).
   { intro K0. apply IZR_le in K0. nra. }
   exact B0.
 - intros X Z0 V [C|[C D]] Q B0.
   + apply IZR_le in C. unfold pos in *. nra.
   + unfold pos in A. lra.
 - intros i t m n S Y X Z0. pose proof (TwinApproach.prior _ _ _ _ _ P0 M S Y).
 unfold pos in A. lra.
Qed.

Definition boundary := barrier E.jp F.jp /\ barrier E.us F.us.
Theorem checked : boundary.
Proof.
 destruct P.checked as [J U]. destruct K.checked as [J1 U1].
 destruct Drift.checked as [_ [_ [_ [J2 [U2 _]]]]].
 exact (conj (barrier_ok _ _ J TwinApproach.jp_mesh J1 J2 jp_scan)
             (barrier_ok _ _ U TwinApproach.us_mesh U1 U2 us_scan)).
Qed.
End RailCut.
Theorem rail_cut_checked : RailCut.boundary.
Proof. exact RailCut.checked. Qed.

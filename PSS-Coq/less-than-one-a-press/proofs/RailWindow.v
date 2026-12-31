(** How recent must a wall contact be for the fast 1033 landing?
    Count quarters backward from the landing itself, including a
    partial final air movement. No chosen launch or input history. *)
From Coq Require Import List ZArith Lia Bool Reals Lra.
From compcert Require Import AST Floats.
From PSS.Proofs Require Import Mesh RailGate T11Ground T11Facing
   SkipGround StaticGap Plane32 EarlyGround Brake868 Headroom Relaunch
   Flight1191 RoryCosine RorySteering Drift ArchExit TwinApproach TwinLanding Join1033.
Import PSSMesh ListNotations.
Module RailWindow.
Module E := EarlyGround.
Module F := T11Facing.
Module K := RorySteering.
Module A := Flight1191.
Module P := Plane32.
Local Open Scope Z_scope.

(** j counts backwards from the last movement. A table entry can
    represent any of 16 yaw values. Test the earliest j that could
    use this entry in the part of the flight under consideration. *)
Definition base := TwinApproach.base.
Definition earliest k :=
 Z.max 0 ((Z.max (-13887-base k) (base k+13857)+512)/513).
Definition limit k := (640-28*earliest k)*P.scale.
Definition valid k a c :=
 if 34 <? earliest k then true else
 match P.fixed35 a,P.fixed35 c with
 | Some u,Some w =>
    (limit k <=? 295*(w-2*u)) && (limit k <=? 400*(w-2*u))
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
Definition cone j a := -13872-513*j<=a<= -13857+513*j.
Lemma early j a : 0<=j<=34 -> cone j a ->
 earliest (Z.of_nat (RoryCosine.bin a))<=j.
Proof.
 intros J Y. unfold cone in Y. unfold earliest,base,TwinApproach.base,RoryCosine.bin.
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

(** Every tick reads the two actual direction entries and permits all
    ordinary intended strengths. The history below counts from the
    velocity used at touchdown, backwards toward its source. *)
Inductive history (table:list init_data) : Z -> Z -> float32 -> Prop :=
| finish : forall a v, (-13872<=a<= -13857)%Z -> finite32 v -> 30107/100<=real32 v<=30112/100 ->
    history table 0 a v
| older : forall j a v b w, history table j b w -> K.tick table a v b w ->
    history table (j+1) a v.

Lemma bounds table j a v : ArchExit.ranges table -> history table j a v ->
 (0<=j)%Z /\ cone j a /\ finite32 v /\
 30107/100-4/25*IZR j<=real32 v<=30112/100+286/100*IZR j.
Proof.
 intros T H. induction H as [a v H V L|j a v b w _ [J [C [W D]]] U].
 - unfold cone. repeat split;try exact V;try lia;lra.
 - pose proof (T a v b w 0 (or_introl (conj U eq_refl))) as [A [_ [B0 _]]].
   destruct U as (ang&s&c&m&_&V&_). unfold cone in *. rewrite plus_IZR.
   repeat split;try exact V;try lia;lra.
Qed.

Lemma direction table j a u w v :
 tested table -> K.lookup table a u w -> cone j a -> (0<=j<=34)%Z ->
 295<=v<=400 -> 640-28*IZR j<=v*(real32 w-2*real32 u).
Proof.
 intros T H C J B0. pose proof (scanned (F.dirs table) 0 (RoryCosine.bin a) _ _ T H) as D.
 rewrite Z.add_0_l in D. pose proof (early _ _ J C) as I.
 unfold valid in D. destruct (34 <? earliest (Z.of_nat (RoryCosine.bin a)))%Z eqn:B1;[lia|].
 destruct (P.fixed35 u) as [i|] eqn:U;try discriminate.
 destruct (P.fixed35 w) as [k|] eqn:W;try discriminate.
 destruct (P.fixed_value _ _ U) as [_ X]. destruct (P.fixed_value _ _ W) as [_ Z0].
 apply andb_true_iff in D as [L R]. unfold limit,P.scale in L,R.
 apply Z.leb_le in L,R. apply IZR_le in L,R,I.
 rewrite !mult_IZR,!minus_IZR,!mult_IZR in L,R.
 rewrite X,Z0. unfold P.den.
 destruct (Rle_dec 0 (IZR k-2*IZR i)) as [M|M].
 - pose proof (Rmult_le_compat_r _ _ _ M (proj1 B0)). lra.
 - assert (v*(IZR k-2*IZR i)>=400*(IZR k-2*IZR i)) by nra. lra.
Qed.

Definition pos x z := 2*real32 x-real32 z.
Definition inside x := finite32 x /\ -8192<=real32 x<=8192.

Lemma quarter table k j a u w v x z :
 K.tables table -> tested table -> ArchExit.ranges table ->
 (0<=k<140)%Z -> (j<=34)%Z -> (4*j<=k+3)%Z -> history table j a v -> K.lookup table a u w ->
 inside x -> inside z ->
 618-7*IZR k <=
 4*(pos x z-pos (A.air x (Float32.mul v u)) (A.air z (Float32.mul v w))).
Proof.
 intros L T G I U0 Y J H [X BX] [Z0 BZ].
 pose proof (bounds _ _ _ _ G J) as [N0 [C [V W]]].
 assert (J0:(0<=j<=34)%Z) by lia.
 apply IZR_le in Y. rewrite mult_IZR,plus_IZR in Y.
 destruct (L _ _ _ H) as [U [M [Q [N _]]]].
 pose proof (IZR_le _ _ (proj2 J0)).
 assert (S:295<=real32 v<=400) by lra.
 pose proof (direction _ _ _ _ _ _ T H C J0 S) as D.
 assert (X1:-400<=real32 v*real32 u<=400) by nra.
 assert (Z1:-400<=real32 v*real32 w<=400) by nra.
 destruct (T11Ground.mul13 _ _ V U ltac:(lra)) as [F1 [_ P1]].
 destruct (T11Ground.mul13 _ _ V Q ltac:(lra)) as [F2 [_ P2]].
 destruct (A.air_ok _ _ X BX F1 ltac:(lra)) as [_ D1].
 destruct (A.air_ok _ _ Z0 BZ F2 ltac:(lra)) as [_ D2].
 unfold pos. rewrite Rmult_minus_distr_l in D. rewrite Rmult_comm with (r1:=2) (r2:=real32 u) in D.
 rewrite <-Rmult_assoc in D. lra.
Qed.


(** A suffix with no further changes to horizontal position other
    than the binary32 air steps. Allow the age j of a velocity to
    be any age consistent with at most 35 air movements and at most
    k+3 elapsed quarters. Independent choices only enlarge the cover. *)
Inductive suffix (table:list init_data) : Z -> float32 -> float32 -> Prop :=
| land : forall x z, Join1033.landing x z -> suffix table 0 x z
| prev : forall k j x z a u w v,
    (0<=k<140)%Z -> (j<=34)%Z -> (4*j<=k+3)%Z ->
    history table j a v -> K.lookup table a u w -> inside x -> inside z ->
    suffix table k (A.air x (Float32.mul v u)) (A.air z (Float32.mul v w)) ->
    suffix table (k+1) x z.

Lemma cost table k x z : K.tables table -> tested table -> ArchExit.ranges table ->
 suffix table k x z ->
 (0<=k<=140)%Z /\ IZR k*(1243-7*IZR k)<8*(pos x z-7160).
Proof.
 intros L T G H. induction H as [x z D|k j x z a u w v I U Y J H X Z0 _ [N R]].
 - split;[lia|]. unfold pos,Join1033.landing in *. lra.
 - split;[lia|]. pose proof (quarter _ _ _ _ _ _ _ _ _ L T G I U Y J H X Z0) as D.
   rewrite plus_IZR. nra.
Qed.

Definition barrier d table := forall k x z, suffix table k x z ->
 ((26<=k)%Z -> 10550<pos x z) /\
 ((30<=k)%Z -> 10950<pos x z /\
   (forall X Z0, 2*X-Z0<=10550 -> real32 x<=X+130 -> Z0-130<=real32 z -> False) /\
   (forall i t m n, Relaunch.site d i t m n ->
     -3900<=real32 (Headroom.height t m n)<=700 ->
     real32 x<=IZR m+130 -> IZR n-130<=real32 z -> False)).
Lemma barrier_ok d table :
 P.all_faces d -> TwinApproach.mesh d=true -> K.result table -> Drift.high table ->
 tested table -> barrier d table.
Proof.
 intros P0 M R H T k x z U.
 destruct (cost _ _ _ _ (proj1 R) T (ArchExit.ranges_ok _ R H) U) as [[I J] L].
 apply IZR_le in J.
 split.
 - intro B. apply IZR_le in B. nra.
 - intro B. apply IZR_le in B. assert (A:10950<pos x z) by nra.
   split;[exact A|]. split.
   + intros X Z0 V Q B0. unfold pos in A. lra.
   + intros i t m n S Y X Z0. pose proof (TwinApproach.prior _ _ _ _ _ P0 M S Y).
     unfold pos in A. lra.
Qed.

Definition boundary := TwinLanding.code=true /\
 barrier E.jp F.jp /\ barrier E.us F.us.
Theorem checked : boundary.
Proof.
 destruct P.checked as [J U]. destruct K.checked as [J1 U1].
 destruct Drift.checked as [_ [_ [_ [J2 [U2 _]]]]].
 exact (conj TwinLanding.code_ok
  (conj (barrier_ok _ _ J TwinApproach.jp_mesh J1 J2 jp_scan)
        (barrier_ok _ _ U TwinApproach.us_mesh U1 U2 us_scan))).
Qed.
End RailWindow.
Theorem rail_window_checked : RailWindow.boundary.
Proof. exact RailWindow.checked. Qed.

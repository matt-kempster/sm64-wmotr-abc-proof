(** Joining the second relaunch without specifying a path to T11.
    Two separate necessary tests, on the slide before takeoff and
    on an air quarter ending at the measured 1033 landing. *)
From Coq Require Import List ZArith Lia Bool Reals Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource GroundSpeed
 FrontData SlideSpeed ChargeLimit Oblique982 T11Ground T11Floor T11Facing T11Pair
 EarlyGround Headroom Flight1191 Plane32 RoryCosine RorySteering Drop1191
 LipBound SlideCarry TwinCuboids TwinLanding TwinPillar Drift ArchExit.
Import PSSMesh ListNotations.
Module Join1033.
Module E:=EarlyGround.
Module F:=T11Facing.
Module G:=T11Ground.
Module K:=RorySteering.
Module P:=Plane32.
Module T:=TwinPillar.
Module A:=Flight1191.
Import ChargeLimit SlideCarry.
Local Open Scope Z_scope.
Definition rail : triangle := ((656,-2357,-5798),(919,-2267,-5544),(993,-2267,-5614)).
Definition mesh d :=
 face d 1033=Some rail /\
 face d 1034=Some ((656,-2459,-5798),(656,-2357,-5798),(993,-2267,-5614)) /\
 face d 1038=Some ((656,-2459,-5798),(993,-2267,-5614),(993,-2369,-5614)) /\
 FrontData.coefficients d 1034 T11Pair.ix T11Pair.iz T11Pair.inner_origin=true /\
 FrontData.coefficients d 1038 T11Pair.ix T11Pair.iz T11Pair.inner_origin=true.
Lemma geometry : mesh E.jp /\ mesh E.us.
Proof. unfold mesh. repeat split;vm_compute;reflexivity. Qed.

(** Project onto the shared horizontal normal (184, -337), without
    dividing by its length. Only test negative signed yaw here. For
    each rejected bin prove separation in exact fixed-point arithmetic. *)
Definition admissible k s c :=
 if (k <? 2048) || (k =? 3229) then true else
 match P.fixed35 s,P.fixed35 c with
 | Some u,Some v =>
   let delta:=3011*(337*v-184*u) in
   (delta <? 40*19471*P.scale) || (40*19531*P.scale <? delta)
 | _,_=>false end.
Fixpoint scan k (l:list (init_data*init_data)) :=
 match l with
 | []=>true
 | (Init_float32 a,Init_float32 b)::r=>admissible k a b && scan (k+1) r
 | _=>false end.
Definition tested table := scan 0 (F.dirs table)=true.
Lemma jp_scan : tested F.jp. Proof. vm_compute;reflexivity. Qed.
Lemma us_scan : tested F.us. Proof. vm_compute;reflexivity. Qed.
Lemma scanned l k n a c :
 scan k l=true -> nth_error l n=Some (Init_float32 a,Init_float32 c) ->
 admissible (k+Z.of_nat n) a c=true.
Proof.
 revert k n. induction l as [|[h g] l IH];intros k [|n] T0 H;try discriminate.
 - cbn in H. inversion H;subst. apply andb_true_iff in T0.
   rewrite Z.add_0_r. exact (proj1 T0).
 - destruct h,g;try discriminate. apply andb_true_iff in T0.
   replace (k+Z.of_nat (S n)) with (k+1+Z.of_nat n) by lia.
   exact (IH _ _ (proj2 T0) H).
Qed.

Local Open Scope R_scope.
Lemma direction table yaw s c :
 tested table -> K.lookup table yaw s c -> (-32768<=yaw<0)%Z ->
 19471<=3011/40*(337*real32 c-184*real32 s)<=19531 ->
 (-13872<=yaw<= -13857)%Z.
Proof.
 intros T0 L Y D.
 pose proof (scanned (F.dirs table) 0 (RoryCosine.bin yaw) _ _ T0 L) as B.
 rewrite Z.add_0_l in B.
 assert (Q:Z.of_nat (RoryCosine.bin yaw)=((65536+yaw)/16)%Z).
 { unfold RoryCosine.bin. replace (yaw mod 65536)%Z with (65536+yaw)%Z by
    (apply Z.mod_unique with (-1)%Z;lia).
   rewrite Z2Nat.id by (apply Z.div_pos;lia). reflexivity. }
 unfold admissible in B. rewrite Q in B.
 destruct (((65536+yaw)/16 <? 2048) || ((65536+yaw)/16 =? 3229))%Z eqn:B0.
 - rewrite orb_true_iff,Z.ltb_lt,Z.eqb_eq in B0.
   pose proof (Z.div_mod (65536+yaw) 16 ltac:(lia)).
   pose proof (Z.mod_pos_bound (65536+yaw) 16 ltac:(lia)). lia.
 - destruct (P.fixed35 s) as [u|] eqn:U;try discriminate.
   destruct (P.fixed35 c) as [v|] eqn:V;try discriminate.
   rewrite (proj2 (P.fixed_value _ _ U)),(proj2 (P.fixed_value _ _ V)) in D.
   unfold P.den in D. unfold P.scale in B.
   rewrite orb_true_iff,!Z.ltb_lt in B. destruct B as [H|H];apply IZR_lt in H;
    rewrite !mult_IZR,!minus_IZR,!mult_IZR in H;lra.
Qed.

Definition plane x z:=184*(real32 x-656)-337*(real32 z+5798).
Definition landing x z :=
 691145/1000<=real32 x<=691251/1000 /\
 -5777912/1000<=real32 z<= -5777854/1000.
Lemma one p v s :
 G.finite_position p -> finite32 v -> 30108/100<=real32 v<=30111/100 ->
 finite32 s -> -1<=real32 s<=1 ->
 -6/1000<=real32 (A.air p (Float32.mul v s))-
 (real32 p+3011/40*real32 s)<=6/1000.
Proof.
 intros [P0 R0] V B S L.
 assert (W:-302<=real32 v*real32 s<=302) by nra.
 destruct (G.mul13 _ _ V S ltac:(lra)) as [U [_ H]].
 destruct (quarter _ U) as [Q [D _]].
 pose proof (G.round8 (real32 (Float32.mul v s)/4) ltac:(lra)).
 destruct (G.plus13 _ _ P0 Q ltac:(lra)) as [_ [_ J]].
 unfold A.air. nra.
Qed.

(** The wall band is an explicit precondition. A previous push is
    one way to get there. Intervening pushes on this quarter are
    outside the implication. *)
Definition approach table := forall yaw s c x z v,
 K.lookup table yaw s c -> (-32768<=yaw<0)%Z ->
 G.finite_position x -> G.finite_position z ->
 19192<=plane x z<=19204 ->
 finite32 v -> 30108/100<=real32 v<=30111/100 ->
 landing (A.air x (Float32.mul v s)) (A.air z (Float32.mul v c)) ->
 (-13872<=yaw<= -13857)%Z.
Lemma narrow table : K.tables table -> tested table -> approach table.
Proof.
 intros L T0 yaw s c x z v H Y X Z0 D V B [U W].
 destruct (L _ _ _ H) as [S [I [C [J _]]]].
 pose proof (one _ _ _ X V B S I).
 pose proof (one _ _ _ Z0 V B C J).
 apply (direction _ _ _ _ T0 H Y). unfold plane in D. lra.
Qed.

Definition grade :=
 let '(x,_,z):=PSSMesh.normal rail in
 let k:=FrontData.fac rail in
 Float32.mul (single_int 10) (speed32 (FrontData.mul_i k x) (FrontData.mul_i k z)).
Lemma along s : small s 1 -> small (Float32.mul grade s) (5/2).
Proof.
 intros [A B].
 assert (F: finite32 grade) by (vm_compute; reflexivity).
 assert (V: 0<=real32 grade<=249/100).
 { split;[apply (T11Facing.above _ 0 ltac:(lia) F);vm_compute;reflexivity|].
   pose proof (TwinCuboids.le_ok grade (word 1075419546) ltac:(vm_compute;reflexivity)) as E.
   assert (real32 (word 1075419546)=10066330/4194304) by reflexivity. lra. }
 destruct (T11Ground.mul13 _ _ F A ltac:(nra)) as [Q [_ W]].
 split;[exact Q|nra].
Qed.


Lemma advance_bound old x z gx gz f :
 20<=real32 old<=101 -> small x 108 -> small z 108 ->
 11<=real32 (speed32 x z) ->
 small gx (5/2) -> small gz (5/2) -> dragOK f ->
 let n:=speed32 x z in
 let u:=LipBound.apply_loss (normed old n x) gx f in
 let v:=LipBound.apply_loss (normed old n z) gz f in
 small_speed u /\ small_speed v /\ real32 (speed32 u v)<real32 old+5 /\
 -106<=real32 u.
Proof.
 intros O X Z N G H F.
 assert (L:0<real32 old<=101) by lra.
 destruct (T.renorm old x z L X Z N) as [A [B D]].
 set (a:=normed old (speed32 x z) x) in *.
 set (b:=normed old (speed32 x z) z) in *.
 pose proof (disc_inv _ _ _ D) as T.
 assert (R:small a 102 /\ small b 102).
 { unfold small,squares in *. split;split;[exact A|nra|exact B|nra]. }
 assert (G1:small gx 11) by (destruct G as [A1 B1];split;[exact A1|lra]).
 assert (H1:small gz 11) by (destruct H as [A1 B1];split;[exact A1|lra]).
 destruct (applied a gx f (proj1 R) G1 F) as [E P].
 destruct (applied b gz f (proj2 R) H1 F) as [I Q].
 assert (G0:disc (real32 gx) (real32 gz) 4).
 { apply disc_of;[lra|]. unfold squares,small in G,H|-*. nra. }
 assert (Z0:disc (real32 (LipBound.apply_loss a gx f))
                   (real32 (LipBound.apply_loss b gz f)) (real32 old+45/10)).
 { intros u v W. specialize (G0 u v W). specialize (D u v W).
   pose proof (perturbed _ _ _ _ W P Q) as J.
   assert (K:u*(real32 a+real32 gx)+v*(real32 b+real32 gz)<=real32 old+414/100) by lra.
   destruct F as [_ V].
   assert (Y:(u*(real32 a+real32 gx)+v*(real32 b+real32 gz))*real32 f<=real32 old+43/10)
     by nra. lra. }
 pose proof (disc_inv _ _ _ Z0) as M.
 destruct (speed_err _ _ E I) as [_ K].
 cbv zeta. fold a b. split;[exact E|]. split;[exact I|]. split.
 - nra.
 - unfold squares in M. nra.
Qed.

(** The input x,z is the stored slide vector, not the scalar on the
    speed display. The pre-cap scalar can be larger than its norm. *)
Definition rail_speed x z m t f si co :=
 let a:=Oblique982.rot x z m t in let b:=rotz x z m t in
 launch (speed32 x z) a b (Float32.mul grade si) (Float32.mul grade co)
   (Oblique982.factor m f).
Lemma ordinary x z m t f si co :
 small_speed x -> small_speed z -> 20<=real32 (speed32 x z)<=101 ->
 T.controls m t f si co -> real32 (rail_speed x z m t f si co)<106.
Proof.
 intros X Z0 L [M [M0 [D [F0 [V [S C]]]]]].
 destruct (T.rotated x z m t X Z0 L M D) as [A0 [J K0]].
 pose proof (advance_bound _ _ _ _ _ _ L A0 J K0 (along _ S) (along _ C)
    (T.drag _ _ M M0 F0 V)) as [_ [_ [B _]]].
 unfold rail_speed,launch. cbv zeta. lra.
Qed.
Definition retained := forall x z m t f si co,
 small_speed x -> small_speed z -> 100<real32 (speed32 x z) ->
 T.controls m t f si co ->
 real32 (rail_speed (cap x z) (normed hundred (speed32 x z) z) m t f si co)<106.
Lemma kept : retained.
Proof.
 intros x z m t f si co X Z0 V U.
 destruct (capped _ _ X Z0 V) as [[I L] [[J M] [_ B]]].
 apply ordinary; [split;[exact I|lra]|split;[exact J|lra]|lra|exact U].
Qed.

(** Non-vacuity of the tight projection test. Verify the uncorrected
    reference quarter from the preceding flight position. *)
Definition reference table :=
 let x:=word 1144984534 in let z:=word 3316981414 in let v:=word 1133939694 in
 let s:=word 3212352659 in let c:=word 1047805160 in
 K.lookup table (-13863)%Z s c /\ G.finite_position x /\ G.finite_position z /\
 19192<=plane x z<=19204 /\ finite32 v /\ 30108/100<=real32 v<=30111/100 /\
 landing (A.air x (Float32.mul v s)) (A.air z (Float32.mul v c)).
Lemma witness table :
 K.lookup table (-13863)%Z (word 3212352659) (word 1047805160) -> reference table.
Proof.
 intros H. unfold reference,G.finite_position,plane,landing. cbv zeta.
 split;[exact H|]. repeat split;try (vm_compute;reflexivity);
   unfold real32;vm_compute;lra.
Qed.
(** The height and speed screening of the archive is external. Given
    the surviving heading interval, the last 17 regular moves cannot
    reach even the near edge of the permitted bin. Work in unwrapped
    yaw units. This whole cone stays in the signed 16-bit range. *)
Inductive leg (table:list init_data) : Z -> Z -> float32 -> Prop :=
| leave : forall yaw v, (-4196<=yaw<=7978)%Z -> leg table 0 yaw v
| move : forall n a v b w r, leg table n a v ->
    ArchExit.regular table a v b w r -> leg table (n+1) b w.
Lemma cone table n yaw v : ArchExit.ranges table -> leg table n yaw v ->
 (-4196-513*n<=yaw<=7978+513*n)%Z.
Proof.
 intros R H. induction H as [a s Y|j a s b w r _ I U];[lia|].
 destruct (R _ _ _ _ _ U) as [W _]. lia.
Qed.
Definition window table := forall n yaw v, (n<=17)%Z -> leg table n yaw v ->
 (-12917<=yaw<=16699)%Z /\
 (forall b, (-13872<=b<= -13857)%Z -> (940<=yaw-b<=65536-940)%Z).
Lemma short_leg table : ArchExit.ranges table -> window table.
Proof.
 intros R n yaw v N H. pose proof (cone _ _ _ _ R H).
 split;[lia|intros;lia].
Qed.

Definition boundary :=
 mesh E.jp /\ mesh E.us /\ TwinLanding.code=true /\ SlideCarry.code=true /\
 (forall x z m t f si co, small_speed x -> small_speed z ->
  20<=real32 (speed32 x z)<=101 -> T.controls m t f si co ->
  real32 (rail_speed x z m t f si co)<106) /\ retained /\
 approach F.jp /\ approach F.us /\ window F.jp /\ window F.us /\
 reference F.jp /\ reference F.us.
Theorem checked : boundary.
Proof.
 destruct K.checked as [J U].
 destruct Drift.checked as [_ [_ [_ [J2 [U2 _]]]]].
 destruct geometry as [A0 B].
 refine (conj A0 (conj B (conj TwinLanding.code_ok (conj SlideCarry.syntax
  (conj ordinary (conj kept (conj (narrow _ (proj1 J) jp_scan)
   (conj (narrow _ (proj1 U) us_scan) _)))))))).
 split;[exact (short_leg _ (ArchExit.ranges_ok _ J J2))|].
 split;[exact (short_leg _ (ArchExit.ranges_ok _ U U2))|].
 split;apply witness;vm_compute;reflexivity.
Qed.
End Join1033.
Theorem join1033_checked : Join1033.boundary.
Proof. exact Join1033.checked. Qed.

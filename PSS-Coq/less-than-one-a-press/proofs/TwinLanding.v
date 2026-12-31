(** Last uninterrupted air quarter of the two-reset T11 reference.
    Previous and final floor tests are separate. Mario may slip below
    a road the floor routine skips, then be snapped upward onto 1510. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats Integers Clight Cop.
From LessThanOneAPress.Generated Require jp_mario_step us_mario_step.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSpeed
 T11Ground T11Facing T11Floor FloorWindow ChargeLimit Brake868 EarlyGround
 Flight1191 Outer975 StaticGap Plane32 Return1191 Headroom PinShift
 Supported1597 FreshAir BounceClock BounceLift.
Import PSSMesh ListNotations.

Module TwinLanding.
Module G := PSSGround.
Module U := T11Ground.
Module F := T11Floor.
Module E := EarlyGround.
Module B := Brake868.
Module H := Headroom.
Module S := Supported1597.
Module A := Flight1191.
Local Open Scope Z_scope.

(** The three air stores. As in Source.air_store, tie the position
    and velocity reads to the temporaries feeding the addition. *)
Definition axis pos vel intended (j:Z) (s:statement) :=
 let test := fun i=>Int.eq i (Int.repr j) in
 match s with
 | Ssequence (Sset a p) (Ssequence (Sset b v)
   (Sassign (Ederef (Ebinop Oadd (Evar out _) (Econst_int i _) _) _)
     (Ebinop Oadd (Etempvar a' _)
        (Ebinop Odiv (Etempvar b' _) (Econst_single k _) _) _))) =>
      reads_axis test pos p && reads_axis test vel v && Pos.eqb intended out && test i &&
      Pos.eqb a a' && Pos.eqb b b' && Int.eq (Float32.to_bits k) (Int.repr 1082130432)
 | _=>false end.
Definition stores pos vel intended f :=
 forallb (fun j=>occurs (axis pos vel intended j) (fn_body f)) [0;1;2].
Definition code :=
 stores jp_mario_step._pos jp_mario_step._vel jp_mario_step._intendedPos
        jp_mario_step.f_perform_air_step &&
 stores us_mario_step._pos us_mario_step._vel us_mario_step._intendedPos
        us_mario_step.f_perform_air_step.
Lemma code_ok : code=true. Proof. vm_compute;reflexivity. Qed.

Definition px:=word 1148731394.
Definition pz:=word 3316609025.
Definition vx:=word 3281422497.
Definition vz:=word 1115489326.
Definition h0:=word 3306426369.
Definition h1:=word 3306395753.
Definition hnext:=word 3306395752.
Definition cut:=word 3253678337.
Definition looser:=word 3253678336.
Definition components table :=
 match PinShift.dir table (-14216) with
 | Some (Init_float32 u,Init_float32 v) =>
   Int.eq (Float32.to_bits (Float32.mul FreshAir.landing u)) (Float32.to_bits vx) &&
   Int.eq (Float32.to_bits (Float32.mul FreshAir.landing v)) (Float32.to_bits vz)
 | _=>false end=true.
Definition rows d :=
 let floor:=fun i=>B.decode d (i-683) in
 let fs:=StaticGap.group StaticGap.upward (StaticGap.whole d) in
 floor 1510=Some F.road /\
 S.under 1068 (-5629) fs=[floor 853;floor 1510;B.decode d 969] /\
 S.under 993 (-5614) fs=[floor 853;floor 1023;floor 1033;floor 1036;
      floor 1510;floor 1511;floor 1515;B.decode d 969].
Lemma both : rows E.jp /\ rows E.us.
Proof. split;unfold rows;vm_compute;repeat split;reflexivity. Qed.
Lemma direction : components T11Facing.jp /\ components T11Facing.us.
Proof. split;vm_compute;reflexivity. Qed.

Definition samples :=
 H.height F.road 993 (-5614)=h0 /\ H.height F.road 1068 (-5629)=h1 /\
 A.air (word 1149601931) vx=px /\ A.air (word 3316641411) vz=pz /\
 G.following h1=hnext /\ G.following cut=looser /\
 A.air hnext cut=h0 /\ A.air hnext looser=single_int (-2369) /\
 A.air (single_int (-2440)) (single_int (-32))=single_int (-2448) /\
 A.air (single_int (-2440)) (single_int 0)=single_int (-2440).
Lemma samples_ok : samples.
Proof. unfold samples;repeat match goal with |- _ /\ _ => split end;
 apply ChargeLimit.bits_eq;vm_compute;reflexivity. Qed.

Local Open Scope R_scope.
Local Transparent Float32.cmp Float32.compare.
Definition coord a := finite32 a /\ -7000<=real32 a<=7000.
Definition speed v := finite32 v /\ -75<=real32 v<=38.

(** Inversion only needs integer floor coordinates. A horizontal
    correction on this last quarter is outside this implication. *)
Definition previous := forall x z, coord x -> coord z ->
 A.air x vx=px -> A.air z vz=pz ->
 F.index x=1068%Z /\ F.index z=(-5629)%Z.
Lemma previous_ok : previous.
Proof.
 intros x z [X P] [Z0 Q] J K.
 assert (V:finite32 vx) by (vm_compute;reflexivity).
 assert (W:finite32 vz) by (vm_compute;reflexivity).
 assert (C:real32 vx= -9865377 /32768) by (change (-9865377 * /32768= -9865377/32768);lra).
 assert (D:real32 vz=16581678 /262144) by (change (16581678 * /262144= 16581678/262144);lra).
 assert (L:real32 px= 16269314/16384) by (change (16269314 * /16384= 16269314/16384);lra).
 assert (M:real32 pz= -11497473/2048) by (change (-11497473 * /2048= -11497473/2048);lra).
 destruct (A.air_ok x vx X ltac:(lra) V ltac:(lra)) as [_ R1].
 destruct (A.air_ok z vz Z0 ltac:(lra) W ltac:(lra)) as [_ R2].
 rewrite J in R1. rewrite K in R2. unfold F.index.
 rewrite Ztrunc_floor by lra. rewrite Ztrunc_ceil by lra.
 pose proof (Zfloor_ub (real32 x)). pose proof (Zfloor_lb (real32 x)).
 pose proof (Zceil_ub (real32 z)). pose proof (Zceil_lb (real32 z)).
 assert (1067<Zfloor (real32 x)<1069)%Z by (split;apply lt_IZR;lra).
 assert (-5630<Zceil (real32 z)< -5628)%Z by (split;apply lt_IZR;lra). lia.
Qed.

Lemma mono y z v w :
 coord y -> coord z -> speed v -> speed w ->
 real32 y<=real32 z -> real32 v<=real32 w ->
 real32 (A.air y v)<=real32 (A.air z w).
Proof.
 intros [Y J] [Z0 K] [V L] [W M] P Q.
 destruct (quarter _ V) as [U0 [D0 _]].
 destruct (quarter _ W) as [U1 [D1 _]].
 pose proof (U.round8 (real32 v/4) ltac:(lra)).
 pose proof (U.round8 (real32 w/4) ltac:(lra)).
 destruct (U.plus13 _ _ Y U0 ltac:(lra)) as [_ [T _]].
 destruct (U.plus13 _ _ Z0 U1 ltac:(lra)) as [_ [T' _]].
 unfold A.air. rewrite T,T',D0,D1. apply rn_le.
 pose proof (rn_le (real32 v/4) (real32 w/4) ltac:(lra)). lra.
Qed.

Lemma h1_value : real32 h1= -9672809/4096.
Proof. change (-9672809 * /4096= -9672809/4096). lra. Qed.
Lemma h0_value : real32 h0= -9703425/4096.
Proof. change (-9703425 * /4096= -9703425/4096). lra. Qed.

(** The floor distance check is a *separate* integer test. *)
Lemma accepted y : coord y -> -2440<real32 y -> H.accepts_floor y h1.
Proof.
 intros [Y P] B0. pose proof (Outer975.trunc y).
 assert (L:(-16384<=F.index y<=16384)%Z) by (split;apply le_IZR;lra).
 assert (A:(-2440<F.index y)%Z).
 { unfold F.index. destruct (Rle_dec (real32 y) 0).
   - rewrite Ztrunc_ceil by lra. apply lt_IZR. pose proof (Zceil_ub (real32 y)). lra.
   - apply lt_IZR. unfold F.index in *. lra. }
 destruct (H.large_exact _ L) as [C K].
 destruct (exact_int 0 ltac:(lia)) as [N T].
 set (r:=Float32.add h1 (Float32.neg (single_int 78))).
 assert (M:finite32 r) by (vm_compute;reflexivity).
 assert (R:real32 r= -9992297/4096) by (change (-9992297 * /4096= -9992297/4096);lra).
 assert (B0':(-2439<=F.index y)%Z) by lia.
 apply IZR_le in B0'.
 destruct (Return1191.minus18 _ _ K M ltac:(lra)) as [J J1].
 unfold H.accepts_floor; fold r. unfold Float32.cmp,Float32.compare.
 rewrite Bcompare_correct by assumption. rewrite Rcompare_Gt by (fold real32;lra). reflexivity.
Qed.

Lemma low y : coord y -> H.accepts_floor y h0 -> -2448<real32 y.
Proof.
 intros [Y P] D. pose proof (Outer975.trunc y).
 assert (L:(-16384<=F.index y<=16384)%Z) by (split;apply le_IZR;lra).
 apply Rnot_le_lt. intro A.
 assert (Q:(F.index y<= -2448)%Z).
 { unfold F.index. replace (-2448)%Z with (Ztrunc (IZR (-2448))) by apply Ztrunc_IZR.
   apply Ztrunc_le. exact A. }
 apply IZR_le in Q.
 destruct (H.large_exact _ L) as [C K].
 destruct (exact_int 0 ltac:(lia)) as [N T].
 set (r:=Float32.add h0 (Float32.neg (single_int 78))).
 assert (M:finite32 r) by (vm_compute;reflexivity).
 assert (R:real32 r= -10022913/4096) by (change (-10022913* /4096= -10022913/4096);lra).
 destruct (Return1191.minus18 _ _ K M ltac:(lra)) as [J J1].
 unfold H.accepts_floor in D; fold r in D. unfold Float32.cmp,Float32.compare in D.
 rewrite Bcompare_correct in D by assumption. rewrite Rcompare_Lt in D by (fold real32;lra). discriminate.
Qed.

Lemma clear y v : coord y -> speed v ->
 real32 h1<real32 y -> real32 (A.air y v)<=real32 h0 ->
 real32 v<=real32 cut.
Proof.
 intros Y V C L. apply Rnot_lt_le. intro Q.
 pose proof (G.successor h1 y ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) C) as M.
 pose proof (G.successor cut v ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Q) as N.
 destruct samples_ok as (_&_&_&_&H1&H2&_&W&_).
 rewrite H1 in M. rewrite H2 in N.
 assert (T:coord hnext).
 { split;[vm_compute;reflexivity|]. change (-7000<= -9672808 * /4096<=7000). lra. }
 assert (U1:speed looser).
 { split;[vm_compute;reflexivity|]. change (-75<= -15675648 * /524288<=38). lra. }
 pose proof (mono _ _ _ _ T Y U1 V M N) as R.
 rewrite W in R. rewrite (proj1 (exact_int (-2369) ltac:(lia))) in R.
 rewrite h0_value in L. lra.
Qed.
Lemma underneath y v : coord y -> speed v -> real32 y<= -2440 ->
 -2448<real32 (A.air y v) -> -32<real32 v.
Proof.
 intros Y V C H0. apply Rnot_le_lt. intro Q.
 destruct samples_ok as (_&_&_&_&_&_&_&_&W&_).
 destruct (exact_int (-2440) ltac:(lia)) as [E H1].
 destruct (exact_int (-32) ltac:(lia)) as [G0 H2].
 assert (X:coord (single_int (-2440))) by (split;[exact H1|lra]).
 assert (Z0:speed (single_int (-32))) by (split;[exact H2|lra]).
 pose proof (mono y (single_int (-2440)) v (single_int (-32)) Y
     X V Z0 ltac:(lra) ltac:(lra)) as R.
 rewrite W in R. rewrite (proj1 (exact_int (-2448) ltac:(lia))) in R. lra.
Qed.

(** If 1510 was available, the preceding air quarter continued *above*
    it. Assume the same floor really is used when the landing occurs. *)
Definition crossing y v :=
 coord y /\ speed v /\ coord (A.air y v) /\
 (H.accepts_floor y h1 -> real32 h1<real32 y) /\
 H.accepts_floor (A.air y v) h0 /\ real32 (A.air y v)<=real32 h0.
Definition alternatives := forall y v, crossing y v ->
 (real32 h1<real32 y /\ real32 v<=real32 cut) \/
 (real32 y<= -2440 /\ -2448<real32 (A.air y v) /\ -32<real32 v).
Lemma split_height : alternatives.
Proof.
 intros y v [A [B0 [C [D [J K]]]]].
 destruct (Rle_dec (real32 y) (-2440)) as [L|L].
 - pose proof (low _ C J) as M. right. exact (conj L (conj M (underneath _ _ A B0 L M))).
 - specialize (D (accepted _ A (Rnot_le_lt _ _ L))). left. exact (conj D (clear _ _ A B0 D K)).
Qed.
Lemma cut_value : real32 cut= -15675649/524288.
Proof. change (-15675649 * /524288= -15675649/524288). lra. Qed.

(** Both branches have actual binary32 examples for the two height
    queries. Neither example asserts that another flight reaches it. *)
Definition endpoints :=
 crossing hnext cut /\ crossing (single_int (-2440)) (single_int 0).
Lemma examples : endpoints.
Proof.
 destruct samples_ok as (_&_&_&_&_&_&E&_&_&U0).
 pose proof h1_value. pose proof h0_value. pose proof cut_value.
 assert (N:real32 hnext= -9672808/4096) by (change (-9672808 * /4096= -9672808/4096);lra).
 assert (T:F.index h0=(-2369)%Z) by (apply F.index_check;vm_compute;reflexivity).
 assert (V:F.index (single_int (-2440))=(-2440)%Z) by (apply F.index_check;vm_compute;reflexivity).
 destruct (exact_int (-2440) ltac:(lia)) as [I J].
 destruct (exact_int 0 ltac:(lia)) as [K L].
 unfold endpoints,crossing,coord,speed,H.accepts_floor. rewrite E,U0,T,V.
 split.
 - repeat split; try lra; try (intros; lra); vm_compute;reflexivity.
 - repeat split; try lra; try (intros; lra); vm_compute;congruence.
Qed.

Definition short := forall (n:nat) w y, (n<=7)%nat ->
 BounceLift.range w -> 0<=real32 w -> crossing y (BounceLift.drop n w) ->
 real32 y<= -2440.
Lemma short_ok : short.
Proof.
 intros n w y J W L H0.
 destruct (split_height _ _ H0) as [[_ E]|[E _]];[|exact E].
 destruct (exact_int 0 ltac:(lia)) as [F0 G0].
 assert (R:BounceLift.range (single_int 0)) by (split;[exact G0|lra]).
 destruct (BounceLift.order n (single_int 0) w R W ltac:(lra)) as [_ [_ O]].
 assert (D:BounceLift.drop n (single_int 0)=single_int (-4*Z.of_nat n)).
 { apply ChargeLimit.bits_eq.
   do 8 (destruct n as [|n];[vm_compute;reflexivity|]). lia. }
 rewrite D,(proj1 (exact_int (-4*Z.of_nat n) ltac:(lia))) in O.
 assert (B:(-28<= -4*Z.of_nat n)%Z) by lia. apply IZR_le in B.
 rewrite cut_value in E. lra.
Qed.

Definition boundary :=
 code=true /\ H.code /\ BounceClock.source /\ BounceLift.source=true /\
 rows E.jp /\ rows E.us /\ components T11Facing.jp /\ components T11Facing.us /\
 samples /\ previous /\ alternatives /\ endpoints /\ short.
Theorem checked : boundary.
Proof.
 exact (conj code_ok (conj H.code_ok (conj BounceClock.source_ok (conj BounceLift.source_ok
    (conj (proj1 both) (conj (proj2 both) (conj (proj1 direction) (conj (proj2 direction)
      (conj samples_ok (conj previous_ok (conj split_height (conj examples short_ok)))))))))))).
Qed.
End TwinLanding.
Theorem twin_landing_checked : TwinLanding.boundary.
Proof. exact TwinLanding.checked. Qed.

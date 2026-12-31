(** Floor 1510. An old ground slide can reach the right coordinates
    while storing too little motion to go directly through wall 903.
    Compare only an ordinary next slide with no intervening correction. *)
From Coq Require Import List ZArith Reals Lra Lia Bool.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Floats IEEE754_extra Integers.
From PSS.Proofs Require Import Source RailGate AxisSpeed GroundSource GroundSpeed
 FrontData SlideSpeed ChargeLimit Oblique982 T11Ground T11Floor T11Facing TwinLanding Drop1191 LipBound
 SlideCarry Mesh TwinCuboids.
Module TwinPillar.
Import ChargeLimit SlideCarry.
Module T := TwinCuboids.
Module G := T11Ground.
Module O := Oblique982.
Local Open Scope R_scope.

(** Extend the normalization estimate to the shorter stored vectors.
    In particular the old velocity need not have been recently capped. *)
Lemma divide_err old new v : 0 < real32 old <= 101 -> 11 <= real32 new <= 730 ->
  small v 108 ->
  let w := normed old new v in
  finite32 w /\ -1/10 <= real32 w * real32 new - real32 v * real32 old <= 1/10.
Proof.
  intros O N [Fv V] w.
  assert (B : -11000 <= real32 v * real32 old <= 11000) by nra.
  destruct (mult v old Fv (notzero old ltac:(lra)) ltac:(lra)) as [Fm M].
  pose proof (r18 (real32 v * real32 old) ltac:(lra)) as D. rewrite <- M in D.
  set (p := Float32.mul v old) in *.
  assert (Z : real32 new <> 0) by lra.
  set (q := real32 p / real32 new).
  assert (Q : q * real32 new = real32 p) by (unfold q; field; assumption).
  assert (L : -1024 <= q <= 1024) by nra.
  pose proof (r10 _ L) as E.
  pose proof (Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan mode_NE p new Z) as J.
  fold rn in J. fold real32 in J. fold q in J.
  assert (T : Rabs (rn q) < huge) by (apply Rabs_lt; pose proof huge_size; lra).
  rewrite Rlt_bool_true in J by exact T.
  destruct J as [I [G _]].
  change (real32 w = rn q) in I.
  split; [exact (eq_trans G Fm)|]. rewrite I. nra.
Qed.

Lemma renorm old x z :
  0 < real32 old <= 101 -> small x 108 -> small z 108 ->
  11 <= real32 (speed32 x z) ->
  let a := normed old (speed32 x z) x in let b := normed old (speed32 x z) z in
  finite32 a /\ finite32 b /\ disc (real32 a) (real32 b) (real32 old + 14/100).
Proof.
  intros O X Zs L a b.
  assert (Xp:small_speed x) by (destruct X as [A B]; split;[exact A|lra]).
  assert (Zp:small_speed z) by (destruct Zs as [A B]; split;[exact A|lra]).
  destruct (speed_err _ _ Xp Zp) as [U E].
  destruct (divide_err old (speed32 x z) x O (conj L U) X) as [Fa Ea].
  destruct (divide_err old (speed32 x z) z O (conj L U) Zs) as [Fb Eb].
  split; [exact Fa|]. split; [exact Fb|].
  fold a in Ea. fold b in Eb. set (n := real32 (speed32 x z)) in *.
  assert (D : disc (real32 x) (real32 z) (n+12/1000)).
  { apply disc_of; nra. }
  intros u v W. specialize (D u v W).
  pose proof (perturbed _ _ _ _ W Ea Eb) as K.
  pose proof (Rmult_le_compat_r (real32 old) _ _ (Rlt_le _ _ (proj1 O)) D) as R.
  apply Rmult_le_reg_r with n; [lra|]. lra.
Qed.

Lemma rotated x z m t :
 small_speed x -> small_speed z ->
 20<=real32 (speed32 x z)<=101 ->
 small m 1 -> small t 1 ->
 let a:=Oblique982.rot x z m t in let b:=rotz x z m t in
 small a 108 /\ small b 108 /\ 11<=real32 (speed32 a b).
Proof.
 intros X0 Z0 L M T a b.
 destruct (speed_err _ _ X0 Z0) as [_ N].
 pose proof (proj1 X0) as X. pose proof (proj1 Z0) as Z.
 unfold squares in N.
 assert (U:-102<=real32 x<=102) by nra.
 assert (V:-102<=real32 z<=102) by nra.
 destruct (delta_small z m t ltac:(split; [exact Z|lra]) M T) as [D D'].
 destruct (T11Ground.plus13 _ _ X D ltac:(lra)) as [A [_ A']].
 change (finite32 a) in A.
 change (real32 x+real32 (delta z m t)-/2048<=real32 a<=
          real32 x+real32 (delta z m t)+/2048) in A'.
 assert (R:-6<=real32 a-real32 x<=6) by lra.
 destruct (delta_small a m t ltac:(split; [exact A|lra]) M T) as [E E'].
 destruct (Drop1191.subtracting z (delta a m t) ltac:(split; [exact Z|lra])
    ltac:(split;[exact E|lra])) as [B B'].
 change (finite32 b) in B.
 change (real32 b=rn (real32 z-real32 (delta a m t))) in B'.
 pose proof (r10 (real32 z-real32 (delta a m t)) ltac:(lra)) as H.
 assert (S:-6<=real32 b-real32 z<=6) by lra.
 assert (P:small_speed a) by (split;[exact A|lra]).
 assert (Q:small_speed b) by (split;[exact B|lra]).
 split; [split;[exact A|lra]|]. split; [split;[exact B|lra]|].
 assert (G: 127<=squares (real32 a) (real32 b)).
 { assert (Dx: (real32 a-real32 x)^2<=36) by nra.
   assert (Dz: (real32 b-real32 z)^2<=36) by nra.
   pose proof (Rle_0_sqr (2*real32 a-real32 x)).
   pose proof (Rle_0_sqr (2*real32 b-real32 z)).
   unfold squares,Rsqr in *. nra. }
 destruct (speed_err _ _ P Q) as [_ W].
 pose proof (SlideCarry.positive _ _ P Q). nra.
Qed.

Lemma advance_bound old x z gx gz f :
 20<=real32 old<=101 -> small x 108 -> small z 108 ->
 11<=real32 (speed32 x z) ->
 small gx 2 -> small gz 2 -> dragOK f ->
 let n:=speed32 x z in
 let u:=LipBound.apply_loss (normed old n x) gx f in
 let v:=LipBound.apply_loss (normed old n z) gz f in
 small_speed u /\ small_speed v /\ real32 (speed32 u v)<real32 old+4 /\
 -105<=real32 u.
Proof.
 intros O X Z N G H F.
 assert (L:0<real32 old<=101) by lra.
 destruct (renorm old x z L X Z N) as [A [B D]].
 set (a:=normed old (speed32 x z) x) in *.
 set (b:=normed old (speed32 x z) z) in *.
 pose proof (disc_inv _ _ _ D) as T.
 assert (R:small a 102 /\ small b 102).
 { unfold small,squares in *. split;split;[exact A|nra|exact B|nra]. }
 assert (G1:small gx 11) by (destruct G as [A1 B1];split;[exact A1|lra]).
 assert (H1:small gz 11) by (destruct H as [A1 B1];split;[exact A1|lra]).
 destruct (applied a gx f (proj1 R) G1 F) as [E P].
 destruct (applied b gz f (proj2 R) H1 F) as [I Q].
 assert (G0:disc (real32 gx) (real32 gz) 3).
 { apply disc_of;[lra|]. unfold squares,small in G,H|-*. nra. }
 assert (Z0:disc (real32 (LipBound.apply_loss a gx f))
                   (real32 (LipBound.apply_loss b gz f)) (real32 old+35/10)).
 { intros u v W. specialize (G0 u v W). specialize (D u v W).
   pose proof (perturbed _ _ _ _ W P Q) as J.
   assert (K:u*(real32 a+real32 gx)+v*(real32 b+real32 gz)<=real32 old+314/100) by lra.
   destruct F as [_ V].
   assert (Y:(u*(real32 a+real32 gx)+v*(real32 b+real32 gz))*real32 f<=real32 old+33/10)
     by nra. lra. }
 pose proof (disc_inv _ _ _ Z0) as M.
 destruct (speed_err _ _ E I) as [_ K].
 cbv zeta. fold a b. split;[exact E|]. split;[exact I|]. split.
 - nra.
 - unfold squares in M. nra.
Qed.


(** Slope using the shared road triangle in T11Floor. Even allowing
    unrelated X and Z unit trig values leaves both gains below 2. *)
Definition grade :=
 let '(x,_,z):=PSSMesh.normal T11Floor.road in
 let k:=FrontData.fac T11Floor.road in
 Float32.mul (single_int 10) (speed32 (FrontData.mul_i k x) (FrontData.mul_i k z)).
Lemma along s : small s 1 -> small (Float32.mul grade s) 2.
Proof.
 intros [A B].
 assert (F: finite32 grade) by (vm_compute; reflexivity).
 assert (V: 0<=real32 grade<=19/10).
 { split;[apply (T11Facing.above _ 0 ltac:(lia) F);vm_compute;reflexivity|].
   pose proof (T.le_ok grade (word 1072902963) ltac:(vm_compute;reflexivity)) as E.
   assert (real32 (word 1072902963)=15938355/8388608) by reflexivity. lra. }
 destruct (T11Ground.mul13 _ _ F A ltac:(nra)) as [Q [_ W]].
 split;[exact Q|nra].
Qed.

(** f already includes the negative-forward adjustment. Only the
    positive endpoint can increase lossFactor above the nominal base. *)
Lemma drag m f : small m 1 -> 0<=real32 m ->
 finite32 f -> -3<=real32 f<=1 -> dragOK (O.factor m f).
Proof.
 intros [M B] L F V.
 destruct (T11Ground.mul13 _ _ M F ltac:(nra)) as [P [_ E]].
 assert (S: real32 O.scale=10737418/536870912) by reflexivity.
 assert (K: real32 O.base=16441672/16777216) by reflexivity.
 destruct (T11Ground.mul13 (Float32.mul m f) O.scale P ltac:(vm_compute;reflexivity)
   ltac:(rewrite S;nra)) as [Q [_ D]]. rewrite S in D.
 destruct (T11Ground.plus13 _ O.base Q ltac:(vm_compute;reflexivity)
   ltac:(nra)) as [Y [_ H]].
 unfold dragOK,O.factor. split; [exact Y|nra].
Qed.

Definition result x z m t f si co :=
 let a:=O.rot x z m t in let b:=rotz x z m t in
 let old:=speed32 x z in let n:=speed32 a b in
 let move :=fun v j=>LipBound.apply_loss (normed old n v) (Float32.mul grade j) (O.factor m f) in
 (move a si,move b co).

Definition controls m t f si co :=
 small m 1 /\ 0<=real32 m /\ small t 1 /\ finite32 f /\
 -3<=real32 f<=1 /\ small si 1 /\ small co 1.
Definition exclusion := forall px pz x z m t f si co,
 G.finite_position px -> G.finite_position pz -> 993<=real32 px -> real32 pz<= -5614 ->
 small_speed x -> small_speed z -> 20<=real32 (speed32 x z)<=101 ->
 controls m t f si co ->
 let '(vx,vz):=result x z m t f si co in
 real32 (speed32 vx vz)<real32 (speed32 x z)+4 /\ G.gate px pz vx vz=false.
Lemma excludes : exclusion.
Proof.
 intros px pz x z m t f si co P Q B C X Z O0 [M [M0 [D [F [V [S T0]]]]]].
 destruct (rotated x z m t X Z O0 M D) as [A [J K]].
 destruct (advance_bound _ _ _ _ _ _ O0 A J K (along _ S) (along _ T0)
    (drag _ _ M M0 F V)) as [U [W [E L]]].
 unfold result. cbv zeta. split; [exact E|].
 destruct (G.gate _ _ _ _) eqn:H; [|reflexivity].
 destruct (G.road _ _ _ _ P Q U W B C H) as [R _]. lra.
Qed.

Definition px := word 1148731394.
Definition py := word 3306426369.
Definition pz := word 3316609027.
Definition sx := word 3263239169.
Definition sz := word 1096336401.
Definition pillar :=
 T.inside (T.atq 8) px py pz /\ py=TwinLanding.h0 /\
 (forall m t f si co, controls m t f si co ->
  let '(vx,vz):=result sx sz m t f si co in
  real32 (speed32 vx vz)<70 /\ G.gate px pz vx vz=false).
Lemma point : pillar.
Proof.
 split.
 - unfold T.inside,T.within. repeat split; try (apply T.le_ok); vm_compute; reflexivity.
 - split; [reflexivity|]. intros m t f si co H.
   assert (S:20<=real32 (speed32 sx sz)<=66).
   { apply (T11Facing.finite_between _ 20 66 ltac:(lia) ltac:(lia));vm_compute; reflexivity. }
   assert (P:G.finite_position px) by (apply T11Facing.fpos;vm_compute;reflexivity).
   assert (Q:G.finite_position pz) by (apply T11Facing.fpos;vm_compute;reflexivity).
   assert (X:993<=real32 px) by (apply (T11Facing.above _ 993 ltac:(lia));vm_compute;reflexivity).
   assert (Z:real32 pz<= -5614) by (apply (T11Facing.below _ (-5614) ltac:(lia));vm_compute;reflexivity).
   assert (A:small_speed sx) by (apply T11Facing.small;vm_compute;reflexivity).
   assert (B:small_speed sz) by (apply T11Facing.small;vm_compute;reflexivity).
   pose proof (excludes _ _ _ _ _ _ _ _ _ P Q X Z A B ltac:(lra) H) as R.
   destruct (result sx sz m t f si co) as [u v]. destruct R as [R K].
   split;[lra|exact K].
Qed.
Definition boundary := O.code=true /\ SlideCarry.code=true /\ exclusion /\ pillar.
Theorem checked : boundary.
Proof. exact (conj O.code_checked (conj SlideCarry.syntax (conj excludes point))). Qed.
End TwinPillar.
Theorem twin_pillar_checked : TwinPillar.boundary.
Proof. exact TwinPillar.checked. Qed.

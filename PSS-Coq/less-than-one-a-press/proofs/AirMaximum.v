(** Exact speed envelope of ordinary high positive airborne slide ticks,
    with no requirement on the eventual position. *)
From Coq Require Import List ZArith Reals Lra Lia Bool.
From compcert Require Import AST Integers Floats.
From PSS.Proofs Require Import Source RailGate AxisSpeed GroundSource GroundSpeed
 FrontData SlideSpeed ChargeLimit T11Ground T11Facing RoryCosine RorySteering YawDynamics AirLip.
Module AirMaximum.
Module K := RorySteering.
Module F := T11Facing.
Local Open Scope R_scope.
Definition one := single_int 1.
(** A sharp ceiling for the next three ordinary updates. Keep the
    rounding after drag, boost, and deceleration in that order. *)
Definition full_air w := K.airspeed w one one.
Lemma boost_le c m : finite32 c -> -1 <= real32 c <= 1 ->
 finite32 m -> 0 <= real32 m <= 1 ->
 let a := Float32.mul (Float32.mul K.boost c) m in
 finite32 a /\ -2<=real32 a<=real32 K.boost.
Proof.
 intros C X M Y a. destruct K.constants as [_ [_ [B Q]]].
 destruct (T11Ground.mul13 _ _ B C ltac:(nra)) as [T [V U]].
 assert (H: real32 (Float32.mul K.boost c)<=real32 K.boost).
 { rewrite V. apply Rle_trans with (r2:=rn (real32 K.boost)); [apply rn_le;nra|rewrite rn_repr;lra]. }
 destruct (T11Ground.mul13 _ _ T M ltac:(nra)) as [S [E R]].
 assert (LL:-151/100<=real32 (Float32.mul K.boost c)) by nra.
 assert (LL1:-151/100<=real32 (Float32.mul K.boost c)*real32 m) by nra.
 assert (HH:real32 (Float32.mul K.boost c)*real32 m<=real32 K.boost) by nra.
 split; [exact S|]. split; [unfold a;lra|].
 unfold a. rewrite E. apply Rle_trans with (r2:=rn (real32 K.boost)); [apply rn_le;nra|rewrite rn_repr;lra].
Qed.

Lemma air_le y v w u t : K.tick F.jp y v w u ->
 finite32 t -> 36<=real32 t<=512 -> real32 v<=real32 t ->
 real32 u<=real32 (full_air t).
Proof.
 intros (ang&a&c&m&L&V&X&M&Y&_&->) T B D.
 destruct K.checked as [[H _] _].
 destruct (H _ _ _ L) as [_ [_ [C [R _]]]].
 pose proof (boost_le _ _ C R M Y) as S.
 cbv zeta in S. destruct S as [U W].
 destruct K.constants as [G [Q [P J]]].
 destruct (exact_int 1 ltac:(lia)) as [I O1].
 change (real32 (single_int 1)=1) in I.
 pose proof (neg_value K.drag). pose proof (neg_value (single_int 1)).
 destruct (T11Ground.plus13 _ _ V (neg_finite _ G) ltac:(lra)) as [V1 [A1 B1]].
 destruct (T11Ground.plus13 _ _ T (neg_finite _ G) ltac:(lra)) as [V2 [A2 B2]].
 assert (D1: real32 (Float32.add v (Float32.neg K.drag)) <=
             real32 (Float32.add t (Float32.neg K.drag))).
 { rewrite A1,A2. apply rn_le. lra. }
 destruct (T11Ground.plus13 _ _ V1 U ltac:(lra)) as [V3 [A3 B3]].
 destruct (T11Ground.plus13 _ _ V2 P ltac:(lra)) as [V4 [A4 B4]].
 destruct (T11Ground.plus13 _ _ V3 (neg_finite _ O1) ltac:(lra)) as [_ [A5 _]].
 destruct (T11Ground.plus13 _ _ V4 (neg_finite _ O1) ltac:(lra)) as [_ [A6 _]].
 assert (Boost:Float32.mul (Float32.mul K.boost one) one=K.boost).
 { apply ChargeLimit.bits_eq. vm_compute. reflexivity. }
 unfold full_air,K.airspeed. rewrite Boost,A5,A6. apply rn_le.
 apply Rplus_le_compat_r. rewrite A3,A4. apply rn_le. lra.
Qed.


Definition safe t := finite32 t /\ 36<=real32 t<=512.
(** Zero relative yaw is a feasible maximizer in the ordinary slide
    relation. The actual replay can also tie using a neighboring bin. *)
Lemma straight v : safe v -> K.tick F.jp 0 v 0 (full_air v).
Proof.
 intros [V X]. exists 0%Z,(single_int 0),one,one.
 assert (L:K.lookup F.jp 0 (single_int 0) one).
 { assert (U:one=word 1065353216) by (apply ChargeLimit.bits_eq; vm_compute; reflexivity).
   rewrite U. vm_compute. reflexivity. }
 destruct (exact_int 1 ltac:(lia)) as [O T].
 destruct (exact_int 0 ltac:(lia)) as [Z _].
 change (real32 one=1) in O. change (real32 (single_int 0)=0) in Z.
 split; [exact L|]. split; [exact V|]. split; [exact X|]. split; [exact T|].
 split; [lra|]. split; [rewrite Z;change (IZR (0-0)) with 0;lra|reflexivity].
Qed.

Inductive path (s:float32) : nat -> float32 -> Prop :=
| at_start : path s O s
| update : forall n v y w u, path s n v -> K.tick F.jp y v w u -> path s (S n) u.

Fixpoint advance n v :=
 match n with
 | O => v
 | S i => full_air (advance i v)
 end.

Lemma grow t : safe t -> finite32 (full_air t) /\
 real32 t <= real32 (full_air t) <= real32 t+1.
Proof.
 intros [T X]. destruct K.constants as [G [Q [B J]]].
 destruct (exact_int 1 ltac:(lia)) as [I W].
 change (real32 (single_int 1)=1) in I.
 pose proof (neg_value K.drag). pose proof (neg_value (single_int 1)).
 destruct (T11Ground.plus13 _ _ T (neg_finite _ G) ltac:(lra)) as [V1 [_ D]].
 destruct (T11Ground.plus13 _ _ V1 B ltac:(lra)) as [V2 [_ E]].
 destruct (T11Ground.plus13 _ _ V2 (neg_finite _ W) ltac:(lra)) as [V3 [_ H3]].
 assert (Boost:Float32.mul (Float32.mul K.boost one) one=K.boost).
 { apply ChargeLimit.bits_eq. vm_compute. reflexivity. }
 unfold full_air,K.airspeed. rewrite Boost. split; [exact V3|lra].
Qed.

Lemma envelope t n : finite32 t -> 36<=real32 t<=128 -> (n<=21)%nat ->
 safe (advance n t) /\ real32 (advance n t)<=128+IZR (Z.of_nat n) /\
 path t n (advance n t) /\ forall s u, real32 s<=real32 t ->
 path s n u -> real32 u<=real32 (advance n t).
Proof.
 intros T X. induction n as [|n IH]; intro N.
 - cbn [advance]. split; [split; [exact T|lra]|].
   split; [change (IZR (Z.of_nat 0)) with 0; lra|].
   split; [constructor|]. intros s u B H. inversion H;subst;assumption.
 - destruct (IH ltac:(lia)) as [S0 [J [P M]]].
   destruct (grow _ S0) as [F0 Q].
   assert (I:IZR (Z.of_nat n)<=21) by (apply IZR_le;lia).
   cbn [advance]. split.
   + destruct S0 as [_ R]. split; [exact F0|lra].
   + split; [rewrite Nat2Z.inj_succ,succ_IZR;lra|]. split.
     * exact (update _ _ _ _ _ _ P (straight _ S0)).
     * intros s u R H. inversion H as [|? v y w ? L U];subst.
       exact (air_le _ _ _ _ _ U (proj1 S0) (proj2 S0) (M _ _ R L)).
Qed.
Definition crossing := word 1122825456.
Definition ceiling := word 1123238337.
Definition boundary :=
 YawDynamics.code=true /\ AirLip.source=true /\
 path crossing 21 ceiling /\
 forall u, path crossing 21 u -> real32 u<=real32 ceiling.
Theorem checked : boundary.
Proof.
 assert (H:advance 21 crossing=ceiling).
 { apply ChargeLimit.bits_eq. vm_compute. reflexivity. }
 split; [exact YawDynamics.source_checked|]. split; [exact AirLip.source_ok|].
 assert (D:finite32 crossing) by (vm_compute;reflexivity).
 assert (B:36<=real32 crossing<=128).
 { change (36<=15529200 * /131072<=128). lra. }
 destruct (envelope crossing 21 D B ltac:(lia)) as [_ [_ [P U]]].
 rewrite <- H. split; [exact P|intros u L;exact (U crossing u (Rle_refl _) L)].
Qed.
End AirMaximum.

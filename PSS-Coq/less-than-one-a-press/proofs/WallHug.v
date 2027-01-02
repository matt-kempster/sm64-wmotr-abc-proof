(** A high ground slide at a slippery wall.  Bound the actual rounded
    speed used to form the reflected vector and the next ordinary slide.
    A same-step departure or a different action is a separate case. *)
From Coq Require Import Bool List ZArith Reals Lra Lia.
From Flocq Require Import BinarySingleNaN Binary Core.
From compcert Require Import AST Clight Cop Ctypes Floats IEEE754_extra Integers.
From LessThanOneAPress.Generated Require jp_mario_actions_moving us_mario_actions_moving.
From PSS.Proofs Require Import Source RailGate AxisSpeed GroundSource GroundSpeed
  FrontData SlideSpeed ChargeLimit Oblique982 T11Ground T11Facing LipBound
  SlideCarry Uphill.
Import ListNotations.
Module WallHug.
Import ChargeLimit SlideCarry.
Local Open Scope R_scope.

Module JP := jp_mario_actions_moving.
Module US := us_mario_actions_moving.

(** Follow the result of sqrtf into the 0.9 store, the speed-four
    comparison, then the two table products and paired velocity writes.
    This checks the syntax in both builds, not whole-frame execution. *)
Definition reflect_axis m yaw table speed field vel cosine i s :=
 match s with
 | Ssequence
    (Ssequence
     (Ssequence
      (Sset a (Efield (Ederef (Etempvar p _) _) y _))
      (Ssequence
       (Sset b (Ederef (Ebinop Oadd base
         (Ebinop Oshr (Ecast (Etempvar t _) (Tint I16 Unsigned _))
             (Econst_int j _) _) _) _))
       (Sset c (Ecast (Ebinop Omul (Etempvar v _) (Etempvar u _) _) _))))
     (Sassign (Efield (Ederef (Etempvar q _) _) f _) (Etempvar d _)))
    (Sassign (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar r _) _) g _)
       (Econst_int index _) _) _) (Etempvar e _)) =>
    Pos.eqb p m && Pos.eqb q m && Pos.eqb r m &&
    Pos.eqb y yaw && Pos.eqb a t && Pos.eqb b u && Pos.eqb c d && Pos.eqb c e &&
    Pos.eqb v speed && Pos.eqb f field && Pos.eqb g vel &&
    T11Facing.table_base table cosine base &&
    Int.eq j (Int.repr 4) && Int.eq index (Int.repr i)
 | _ => false end.

Definition chain m sx sz vel yaw table root speed s :=
 match s with
 | Ssequence read (Ssequence damp (Ssequence _ (Ssequence x z))) =>
   norm_store sx sz root speed read && Uphill.restore speed damp &&
   reflect_axis m yaw table speed sx vel false 0 x &&
   reflect_axis m yaw table speed sz vel true 2 z
 | _ => false end.
Definition inside hit s :=
 match s with
 | Sswitch _ (LScons (Some 0%Z) _ (LScons (Some 1%Z) _ (LScons (Some 2%Z) body _))) =>
    occurs hit body
 | _ => false end.
Definition source :=
 occurs (inside (chain JP._m JP._slideVelX JP._slideVelZ JP._vel
    JP._slideYaw JP._gSineTable JP._sqrtf JP._slideSpeed))
    (fn_body JP.f_common_slide_action) &&
 occurs (inside (chain US._m US._slideVelX US._slideVelZ US._vel
    US._slideYaw US._gSineTable US._sqrtf US._slideSpeed))
    (fn_body US.f_common_slide_action).
Lemma source_ok : source=true.
Proof. vm_compute; reflexivity. Qed.

Definition limited x z := speed32 (cap x z) (normed hundred (speed32 x z) z).

Lemma limited_bound x z : small_speed x -> small_speed z ->
 100<real32 (speed32 x z) -> 99<=real32 (limited x z)<=10001/100.
Proof.
 intros X Z T.
 destruct (capped _ _ X Z T) as [A [B [_ R]]].
 assert (O:real32 hundred=100) by exact (proj1 (exact_int 100 ltac:(lia))).
 destruct (LipBound.renorm hundred x z ltac:(lra) X Z ltac:(lra)) as [_ [_ D]].
 pose proof (disc_inv _ _ _ D) as W. rewrite O in W.
 assert (U:small_speed (cap x z)) by (destruct A as [F G];split;[exact F|lra]).
 assert (V:small_speed (normed hundred (speed32 x z) z))
   by (destruct B as [F G];split;[exact F|lra]).
 destruct (speed_err _ _ U V) as [_ E]. unfold limited,cap in *. nra.
Qed.

Definition real64 := B2R 53 1024.
Definition rn64 := round radix2 (FLT_exp (3-1024-53) 53) (round_mode mode_NE).
Definition scaled v := Float.to_single (Float.mul (Float.of_single v) Uphill.damp).
Definition restored v := if Float32.cmp Clt (scaled v) Uphill.four
                          then Uphill.four else scaled v.

Lemma rounding64 x : -1024<=x<=1024 -> -/1000000<=rn64 x-x<=/1000000.
Proof.
 intro B.
 assert (T:Rabs (rn64 x-x)<=/2*bpow radix2 (FLT_exp (3-1024-53) 53 (10+1))).
 { unfold rn64. eapply Rle_trans.
   - apply error_le_half_ulp. apply FLT_exp_valid. reflexivity.
   - apply Rmult_le_compat_l; [lra|]. rewrite <- ulp_bpow.
     apply ulp_le.
     + apply FLT_exp_valid. reflexivity.
     + apply FLT_exp_monotone.
     + rewrite (Rabs_right (bpow radix2 10)) by (left;apply bpow_gt_0).
       apply Rabs_le. exact B. }
 change (Rabs (rn64 x-x)<=/2*/4398046511104) in T.
 apply Rabs_le_inv in T. lra.
Qed.

Lemma damped v : finite32 v -> 0<=real32 v<=101 ->
 finite32 (scaled v) /\ -1/10000<=real32 (scaled v)-9/10*real32 v<=1/10000.
Proof.
 intros A B.
 destruct (Bconv_widen_exact 24 128 53 1024 eq_refl eq_refl eq_refl
    ltac:(lia) ltac:(lia) Float.of_single_nan mode_NE v A) as [O [N _]].
 change (real64 (Float.of_single v)=real32 v) in O.
 change (is_finite 53 1024 (Float.of_single v)=true) in N.
 assert (D:real64 Uphill.damp=8106479329266893*/9007199254740992) by reflexivity.
 assert (F:is_finite 53 1024 Uphill.damp=true) by (vm_compute;reflexivity).
 set (p:=real64 (Float.of_single v)*real64 Uphill.damp).
 assert (P:0<=p<=101 /\ -1/1000000<=p-9/10*real32 v<=1/1000000)
   by (unfold p;rewrite O,D;lra).
 pose proof (rounding64 p ltac:(lra)) as R.
 pose proof (Bmult_correct 53 1024 eq_refl eq_refl Float.binop_nan mode_NE
    (Float.of_single v) Uphill.damp) as M.
 assert (L:Rabs (rn64 p)<bpow radix2 1024).
 { eapply Rlt_trans with (bpow radix2 10);[apply Rabs_lt;change (-1024<rn64 p<1024);lra|].
   apply bpow_lt. lia. }
 rewrite Rlt_bool_true in M by exact L.
 destruct M as [V [K _]]. rewrite N,F in K.
 set (w:=Float.mul (Float.of_single v) Uphill.damp).
 change (real64 w=rn64 p) in V. change (is_finite 53 1024 w=true) in K.
 pose proof (r10 (real64 w) ltac:(lra)) as H.
 pose proof (Bconv_correct 53 1024 24 128 eq_refl eq_refl Float.to_single_nan mode_NE w K) as C.
 assert (Y:Rabs (rn (real64 w))<huge) by (apply Rabs_lt;pose proof huge_size;lra).
 rewrite Rlt_bool_true in C by exact Y. destruct C as [J [G _]].
 change (real32 (scaled v)=rn (real64 w)) in J. split;[exact G|lra].
Qed.

Definition slow := forall v, finite32 v -> 0<=real32 v<=444/100 ->
 restored v=Uphill.four.
Lemma low : slow.
Proof.
 intros v V B. destruct (damped _ V ltac:(lra)) as [F D].
 destruct (exact_int 4 ltac:(lia)) as [H G].
 assert (T:Float32.cmp Clt (scaled v) Uphill.four=true).
 { apply (proj2 (lt_float _ _ F G)). unfold Uphill.four. lra. }
 unfold restored. rewrite T. reflexivity.
Qed.

Definition high := forall x z, small_speed x -> small_speed z ->
 100<real32 (speed32 x z) ->
 89<real32 (restored (limited x z))<9001/100.
Lemma fast : high.
Proof.
 intros x z X Z T.
 pose proof (limited_bound _ _ X Z T) as L.
 assert (N:finite32 (limited x z)) by (apply notzero;lra).
 destruct (damped (limited x z) N ltac:(lra)) as [F D].
 destruct (exact_int 4 ltac:(lia)) as [H G].
 assert (E:Float32.cmp Clt (scaled (limited x z)) Uphill.four=false).
 { destruct (Float32.cmp Clt (scaled (limited x z)) Uphill.four) eqn:C;[|reflexivity].
   unfold Uphill.four in C. apply (proj1 (lt_float _ _ F G)) in C. lra. }
 unfold restored. rewrite E. lra.
Qed.

Definition boundary := source=true /\ SlideCarry.boundary /\ slow /\ high.
Theorem checked : boundary.
Proof. exact (conj source_ok (conj slide_carry_checked (conj low fast))). Qed.
End WallHug.

Theorem wall_hug_checked : WallHug.boundary.
Proof. exact WallHug.checked. Qed.

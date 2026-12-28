(* OpCoreHelpersB0.v -- Reusable Flocq 512-range arithmetic, steepness^2 bound,
   `faceAngle[1]` Clight reader, and `Sswitch`-aware `stmt_is_normal_sw` checker.
   NO `JRBTopAssembly`. 0 `Admitted`, 0 custom axioms, <= 120L. *)
From Coq Require Import Bool ZArith Reals List String Lia Lra Psatz PArith.BinPos. Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Generic_fmt Core.FLT Core.Round_pred Core.Round_NE IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario mario_actions_moving.
From SM64.Proofs.Linked Require Import OpOutsideSaveCore OpHSpeedCeiling120 OpClightHSpeedCore OpClightHSpeedHelpers OpClightHSpeedAirSwim OpClightHSpeedSlideHelpers.
Local Open Scope Z_scope.
Local Notation f32_R x := (Binary.B2R 24 128 x). Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

Lemma hsp_f32_add_err_512 : forall a b : float32,
  f32_fin a -> f32_fin b -> (Rabs (f32_R a + f32_R b) <= 512)%R ->
  f32_fin (Float32.add a b) /\ (Rabs (f32_R (Float32.add a b) - (f32_R a + f32_R b)) <= / 16384)%R.
Proof.
  Local Transparent Float32.add.
  intros a b Ha Hb Hrg; pose proof (@Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE a b Ha Hb) as Hbp;
  set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R a + f32_R b)%R) in Hbp;
  pose proof (hsp_f32_round_NE_err_any (f32_R a + f32_R b)%R) as Er; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Er; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Er; fold r in Er;
  assert (H24 : (bpow radix2 (-24) = / 16777216)%R) by (compute; lra);
  assert (H149 : (bpow radix2 (-149) <= / 1000000)%R) by (eapply Rle_trans with (r2 := bpow radix2 (-20)); [apply bpow_le; lia | compute; lra]);
  rewrite H24 in Er; destruct (Rabs_le_inv _ _ Er); destruct (Rabs_le_inv _ _ Hrg);
  assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; unfold Rabs; destruct (Rcase_abs r); lra);
  rewrite Hlt in Hbp; destruct Hbp as (Hb2r & Hfin & _); assert (Heq : f32_R (Float32.add a b) = r) by exact Hb2r; split; [exact Hfin | rewrite Heq; apply Rabs_le; lra].
  Local Opaque Float32.add.
Qed.

Lemma hsp_f32_sub_err_512 : forall a b : float32,
  f32_fin a -> f32_fin b -> (Rabs (f32_R a - f32_R b) <= 512)%R ->
  f32_fin (Float32.sub a b) /\ (Rabs (f32_R (Float32.sub a b) - (f32_R a - f32_R b)) <= / 16384)%R.
Proof.
  Local Transparent Float32.sub.
  intros a b Ha Hb Hrg; pose proof (@Binary.Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE a b Ha Hb) as Hbm;
  set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R a - f32_R b)%R) in Hbm;
  pose proof (hsp_f32_round_NE_err_any (f32_R a - f32_R b)%R) as Er; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Er; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Er; fold r in Er;
  assert (H24 : (bpow radix2 (-24) = / 16777216)%R) by (compute; lra);
  assert (H149 : (bpow radix2 (-149) <= / 1000000)%R) by (eapply Rle_trans with (r2 := bpow radix2 (-20)); [apply bpow_le; lia | compute; lra]);
  rewrite H24 in Er; destruct (Rabs_le_inv _ _ Er); destruct (Rabs_le_inv _ _ Hrg);
  assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; unfold Rabs; destruct (Rcase_abs r); lra);
  rewrite Hlt in Hbm; destruct Hbm as (Hb2r & Hfin & _); assert (Heq : f32_R (Float32.sub a b) = r) by exact Hb2r; split; [exact Hfin | rewrite Heq; apply Rabs_le; lra].
  Local Opaque Float32.sub.
Qed.

Lemma hsp_f32_steepness_sq_Smax : forall nx nz : float32, forall S_ub : R,
  f32_fin nx -> f32_fin nz -> (0 <= S_ub <= 10001 / 10000)%R ->
  (f32_R nx * f32_R nx + f32_R nz * f32_R nz + / 2097152 <= S_ub * S_ub)%R ->
  let s := Float32.add (Float32.mul nx nx) (Float32.mul nz nz) in
  f32_fin s /\ (0 <= f32_R s <= S_ub * S_ub)%R.
Proof.
  intros nx nz S_ub Hfx Hfz Hsub Hn s; assert (Hn1 : (f32_R nx * f32_R nx + f32_R nz * f32_R nz <= 10003 / 10000)%R) by nra;
  assert (Hxx : (0 <= f32_R nx * f32_R nx <= 2)%R) by nra; assert (Hzz : (0 <= f32_R nz * f32_R nz <= 2)%R) by nra;
  assert (H24 : (bpow radix2 (-24) = / 16777216)%R) by (compute; lra);
  assert (H149 : (bpow radix2 (-149) <= / 1000000000)%R) by (eapply Rle_trans with (r2 := bpow radix2 (-30)); [apply bpow_le; lia | compute; lra]);
  assert (Hsq1 : forall x : float32, f32_fin x -> (0 <= f32_R x * f32_R x <= 2)%R -> f32_fin (Float32.mul x x) /\ (0 <= f32_R (Float32.mul x x))%R /\ (Rabs (f32_R (Float32.mul x x) - f32_R x * f32_R x) <= / 8000000)%R).
  { Local Transparent Float32.mul.
    intros x Hx Hxr; pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE x x) as Hbm;
    set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R x * f32_R x)%R) in Hbm;
    pose proof (hsp_f32_round_NE_err_any (f32_R x * f32_R x)%R) as Er; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Er; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Er; fold r in Er;
    rewrite H24, (Rabs_pos_eq (f32_R x * f32_R x)) in Er by lra; destruct (Rabs_le_inv _ _ Er);
    assert (Hr0 : (0 <= r)%R) by (unfold r; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) 0%R (generic_format_0 _ _)); apply Generic_fmt.round_le; [apply FLT_exp_valid; red; lia | simpl; apply valid_rnd_N | lra]);
    assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; rewrite Rabs_pos_eq by lra; lra);
    rewrite Hlt, Hx in Hbm; cbn in Hbm; destruct Hbm as (Hb2r & Hfin & _); assert (Heq : f32_R (Float32.mul x x) = r) by exact Hb2r; repeat split; [exact Hfin | rewrite Heq; exact Hr0 | rewrite Heq; apply Rabs_le; lra].
    Local Opaque Float32.mul. }
  destruct (Hsq1 nx Hfx Hxx) as (Hfx2 & Hx20 & Hex2); destruct (Hsq1 nz Hfz Hzz) as (Hfz2 & Hz20 & Hez2); destruct (Rabs_le_inv _ _ Hex2); destruct (Rabs_le_inv _ _ Hez2).
  Local Transparent Float32.add.
  pose proof (@Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE (Float32.mul nx nx) (Float32.mul nz nz) Hfx2 Hfz2) as Hbp;
  set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R (Float32.mul nx nx) + f32_R (Float32.mul nz nz))%R) in Hbp;
  pose proof (hsp_f32_round_NE_err_any (f32_R (Float32.mul nx nx) + f32_R (Float32.mul nz nz))%R) as Er; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Er; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Er; fold r in Er;
  rewrite H24, (Rabs_pos_eq (f32_R (Float32.mul nx nx) + f32_R (Float32.mul nz nz))) in Er by lra; destruct (Rabs_le_inv _ _ Er);
  assert (Hr0 : (0 <= r)%R) by (unfold r; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) 0%R (generic_format_0 _ _)); apply Generic_fmt.round_le; [apply FLT_exp_valid; red; lia | simpl; apply valid_rnd_N | lra]);
  assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; rewrite Rabs_pos_eq by lra; lra);
  rewrite Hlt in Hbp; destruct Hbp as (Hb2r & Hfin & _); assert (Heq : f32_R s = r) by exact Hb2r; split; [exact Hfin | rewrite Heq; lra].
  Local Opaque Float32.add.
Qed.

Lemma hsp_eval_faceAngle1_read : forall ge le m bm om cm yaw v,
  (genv_cenv ge) ! mario_actions_moving._MarioState = Some cm ->
  field_offset (genv_cenv ge) mario_actions_moving._faceAngle (co_members cm) = OK (44, Full) ->
  Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned ->
  le ! mario_actions_moving._m = Some (Vptr bm om) ->
  Mem.load Mint16signed m bm (Ptrofs.unsigned om + 46) = Some (Vint yaw) ->
  eval_expr ge empty_env le m (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) mario_actions_moving._faceAngle (tarray tshort 3)) (Econst_int (Int.repr 1) tint) (tptr tshort)) tshort) v -> v = Vint yaw.
Proof.
  intros ge le m bm om cm yaw v Hcm Hfo_fa Hom Hlm Ly He; inv He;
  lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => hsp_inv_deref Hd end;
  lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
  lazymatch goal with H2 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv H2; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fa Hlm Hl) as (-> & -> & ->) end; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => hsp_inv_deref Hd end end;
  lazymatch goal with H3 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H3; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
  lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int Val.offset_ptr sizeof Archi.ptr64] in Hs; inv Hs end;
  assert (Ho46 : Ptrofs.unsigned (Ptrofs.add (Ptrofs.add om (Ptrofs.repr 44)) (Ptrofs.mul (Ptrofs.repr 2) (Ptrofs.of_ints (Int.repr 1)))) = Ptrofs.unsigned om + 46)
    by (unfold Ptrofs.of_ints; rewrite Int.signed_repr by (destruct ose_int_bounds as (?&?&?); lia); rewrite Ptrofs.add_assoc; unfold Ptrofs.mul, Ptrofs.add; rewrite (Ptrofs.unsigned_repr 2), (Ptrofs.unsigned_repr 1), (Ptrofs.unsigned_repr (2*1)), (Ptrofs.unsigned_repr 44), (Ptrofs.unsigned_repr (44+2*1)) by (rewrite obj_ptrofs_max_unsigned; lia); apply Ptrofs.unsigned_repr; pose proof (Ptrofs.unsigned_range om); lia);
  rewrite Ho46, Ly in *; congruence.
Qed.

Fixpoint stmt_normal_or_break (s : statement) : bool :=
  match s with
  | Sskip | Sassign _ _ | Sset _ _ | Scall _ _ _ | Sbreak => true
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 => stmt_normal_or_break s1 && stmt_normal_or_break s2
  | Sswitch _ ls => ls_normal_or_break ls
  | _ => false
  end
with ls_normal_or_break (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ s tl => stmt_normal_or_break s && ls_normal_or_break tl end.

Lemma ls_select_normal_or_break : forall ls n, ls_normal_or_break ls = true -> stmt_normal_or_break (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  assert (Hseq : forall ls, ls_normal_or_break ls = true -> stmt_normal_or_break (seq_of_labeled_statement ls) = true)
    by (induction ls; cbn; intros H; [reflexivity | rewrite Bool.andb_true_iff in *; destruct H; auto]).
  assert (Hdef : forall ls, ls_normal_or_break ls = true -> ls_normal_or_break (select_switch_default ls) = true)
    by (induction ls; cbn; intros H; [reflexivity | rewrite Bool.andb_true_iff in *; destruct H; destruct o; auto; cbn; rewrite Bool.andb_true_iff; auto]).
  assert (Hcas : forall n ls ls', ls_normal_or_break ls = true -> select_switch_case n ls = Some ls' -> ls_normal_or_break ls' = true)
    by (intros n; induction ls; cbn; intros ls' H E; [discriminate | rewrite Bool.andb_true_iff in H; destruct H as [Hs Ht]; destruct o; [destruct (zeq z n); [inv E; cbn; rewrite Bool.andb_true_iff; auto | eauto] | eauto]]).
  intros ls n H; unfold select_switch; destruct (select_switch_case n ls) eqn:Ec; [apply Hseq; eapply Hcas; eauto | apply Hseq, Hdef; exact H].
Qed.

Lemma stmt_normal_or_break_sound : forall ge e le m s t le' m' out,
  stmt_normal_or_break s = true -> exec_stmt function_entry2 ge e le m s t le' m' out -> out = Out_normal \/ out = Out_break.
Proof.
  intros ge e le m s t le' m' out Hn Hex; revert Hn; induction Hex; cbn [stmt_normal_or_break]; intros Hn;
    try (left; reflexivity); try (right; reflexivity); try discriminate; try (rewrite Bool.andb_true_iff in Hn; destruct Hn as [H1 H2]).
  - exact (IHHex2 H2).
  - destruct (IHHex H1); [exact (False_ind _ (H H0)) | right; exact H0].
  - destruct b; [exact (IHHex H1) | exact (IHHex H2)].
  - destruct (IHHex (ls_select_normal_or_break _ _ Hn)) as [-> | ->]; left; reflexivity.
Qed.

Fixpoint stmt_is_normal_sw (s : statement) : bool :=
  match s with
  | Sskip | Sassign _ _ | Sset _ _ | Scall _ _ _ => true
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 => stmt_is_normal_sw s1 && stmt_is_normal_sw s2
  | Sswitch _ ls => ls_normal_or_break ls
  | _ => false
  end.

Lemma stmt_is_normal_sw_sound : forall ge e le m s t le' m' out,
  stmt_is_normal_sw s = true -> exec_stmt function_entry2 ge e le m s t le' m' out -> out = Out_normal.
Proof.
  intros ge e le m s t le' m' out Hn Hex; revert Hn; induction Hex; cbn [stmt_is_normal_sw]; intros Hn;
    try reflexivity; try discriminate; try (rewrite Bool.andb_true_iff in Hn; destruct Hn as [H1 H2]).
  - exact (IHHex2 H2).
  - exact (False_ind _ (H (IHHex H1))).
  - destruct b; [exact (IHHex H1) | exact (IHHex H2)].
  - destruct (stmt_normal_or_break_sound _ _ _ _ _ _ _ _ _ (ls_select_normal_or_break _ _ Hn) Hex) as [-> | ->]; reflexivity.
Qed.

Lemma hsp_f32_27_17 :
  (0 <= f32_R (Float32.of_bits (Int.repr 1076677837)) <= 2700001 / 1000000)%R /\
  (0 <= f32_R (Float32.of_bits (Int.repr 1071225242)) <= 1700001 / 1000000)%R.
Proof. Local Transparent Float32.of_bits. split; vm_compute; lra. Local Opaque Float32.of_bits. Qed.

Lemma hsp_f32_mul_nonneg_128 : forall a b : float32,
  f32_fin a -> f32_fin b -> (0 <= f32_R a)%R -> (0 <= f32_R b)%R -> (f32_R a * f32_R b <= 128)%R -> (0 <= f32_R (Float32.mul a b))%R.
Proof. Local Transparent Float32.mul.
  intros a b Ha Hb Ha0 Hb0 Hab; pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE a b) as Hbm; set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R a * f32_R b)%R) in Hbm;
  assert (Hr0 : (0 <= r)%R) by (unfold r; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) 0%R (generic_format_0 _ _)); apply Generic_fmt.round_le; [apply FLT_exp_valid; red; lia | simpl; apply valid_rnd_N | nra]);
  assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; pose proof (hsp_f32_round_NE_err_any (f32_R a * f32_R b)%R) as Er; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Er; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Er; fold r in Er; assert (H24 : (bpow radix2 (-24) = / 16777216)%R) by (compute; lra); assert (H149 : (bpow radix2 (-149) <= 1)%R) by (eapply Rle_trans with (r2 := bpow radix2 0); [apply bpow_le; lia | compute; lra]); rewrite H24, (Rabs_pos_eq (f32_R a * f32_R b)) in Er by nra; destruct (Rabs_le_inv _ _ Er); rewrite Rabs_pos_eq by lra; lra);
  rewrite Hlt, Ha, Hb in Hbm; cbn in Hbm; destruct Hbm as (Hb2r & _); assert (Heq : f32_R (Float32.mul a b) = r) by exact Hb2r; rewrite Heq; exact Hr0.
  Local Opaque Float32.mul. Qed.

(* ======================================================================= *)
(* OpClightHSpeedWalk.v — Full `ClightBigstep.eval_funcall` Proofs Tying   *)
(* `OpHSpeedCeiling120.walk_plus_slope_lt_120_NE` Directly to:             *)
(*   1. `mario_actions_moving.f_apply_slope_accel`                         *)
(*   2. `mario_actions_moving.f_update_walking_speed`                      *)
(* inside `jrb_linked_core lp`.                                            *)
(*                                                                         *)
(* Consumes ONLY `JRBTopSpec.spec_extcall_abi_ok` (for `sqrtf`) +          *)
(* `OpGSineTable.gSineTable_intact` (ZERO extra extcall or sine axioms!).  *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool Lia Lra Psatz.
From compcert Require Import Coqlib Errors Maps AST Integers Floats Values
  Memory Globalenvs Events Ctypes Cop Clight Clightdefs ClightBigstep Linking.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Generic_fmt
  Core.FLT Core.Round_pred IEEE754.Binary IEEE754.BinarySingleNaN.
From SM64.Generated Require
  mario mario_actions_moving math_util.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBTopSpec OpOutsideSaveCore OpGSineTable OpHSpeedCeiling120
  OpClightHSpeedCore OpClightHSpeedHelpers OpClightHSpeedAirSwim
  OpClightHSpeedAirCommon.

Import ListNotations.
Local Open Scope Z_scope.

(* ======================================================================= *)
(* 1. Exact IEEE-754 Walking & Slope Constants + Nested Normal-Field Read  *)
(* ======================================================================= *)

Lemma hsp_walk_f32_consts :
  (f32_fin (Float32.of_bits (Int.repr 1084856730)) /\ (0 <= f32_R (Float32.of_bits (Int.repr 1084856730)) <= 5300001 / 1000000)%R) /\
  (f32_fin (Float32.of_bits (Int.repr 1076677837)) /\ (0 <= f32_R (Float32.of_bits (Int.repr 1076677837)) <= 5300001 / 1000000)%R) /\
  (f32_fin (Float32.of_bits (Int.repr 1071225242)) /\ (0 <= f32_R (Float32.of_bits (Int.repr 1071225242)) <= 5300001 / 1000000)%R) /\
  (f32_fin (Float32.of_bits (Int.repr 1066192077)) /\ (1099 / 1000 <= f32_R (Float32.of_bits (Int.repr 1066192077)) <= 1101 / 1000)%R) /\
  (f32_fin (Float32.of_bits (Int.repr 1110179840)) /\ f32_R (Float32.of_bits (Int.repr 1110179840)) = 43%R) /\
  (f32_fin (Float32.of_bits (Int.repr 1103101952)) /\ f32_R (Float32.of_bits (Int.repr 1103101952)) = 24%R).
Proof.
  Local Transparent Float32.of_bits.
  repeat match goal with |- _ /\ _ => split end;
    try (vm_compute; reflexivity); try (vm_compute; field);
    vm_compute; lra.
  Local Opaque Float32.of_bits.
Qed.

Lemma hsp_eval_normal_field_read :
  forall ge le m tid bf of_ cs cv fid delta v,
    (genv_cenv ge) ! mario_actions_moving._Surface = Some cs ->
    field_offset (genv_cenv ge) mario_actions_moving._normal (co_members cs) = OK (28, Full) ->
    (genv_cenv ge) ! mario_actions_moving.__732 = Some cv ->
    field_offset (genv_cenv ge) fid (co_members cv) = OK (delta, Full) ->
    0 <= delta <= 8 ->
    Ptrofs.unsigned of_ + 256 <= Ptrofs.max_unsigned ->
    le ! tid = Some (Vptr bf of_) ->
    eval_expr ge empty_env le m
      (Efield (Efield (Ederef (Etempvar tid (tptr (Tstruct mario_actions_moving._Surface noattr)))
                              (Tstruct mario_actions_moving._Surface noattr))
                      mario_actions_moving._normal (Tstruct mario_actions_moving.__732 noattr))
              fid tfloat) v ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned of_ + (28 + delta)) = Some v.
Proof.
  intros ge le m tid bf of_ cs cv fid delta v Hcs Hfo_n Hcv Hfo_c Hd Hof Hle He.
  inv He.
  lazymatch goal with Hl : eval_lvalue _ _ _ _ (Efield _ fid _) _ _ _ |- _ => inv Hl; cbn [typeof] in *; try discriminate end.
  lazymatch goal with He2 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv He2 end.
  destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcs Hfo_n Hle ltac:(eassumption)) as (-> & -> & ->).
  cbn [typeof] in *; lazymatch goal with Hd1 : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv Hd1; cbn [access_mode] in *; try discriminate end.
  cbn [typeof] in *; lazymatch goal with E : Tstruct _ _ = Tstruct _ _ |- _ => inv E end;
    rewrite Hcv in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end;
    rewrite Hfo_c in *; lazymatch goal with E : OK _ = OK _ |- _ => injection E as <- <- end.
  lazymatch goal with Hd2 : deref_loc _ _ _ _ _ _ |- _ => hsp_inv_deref Hd2 end.
  rewrite Ptrofs.add_assoc in *;
    replace (Ptrofs.add (Ptrofs.repr 28) (Ptrofs.repr delta)) with (Ptrofs.repr (28 + delta)) in *
      by (unfold Ptrofs.add; rewrite !Ptrofs.unsigned_repr by (rewrite obj_ptrofs_max_unsigned; lia); reflexivity).
  rewrite hsp_ptrofs_add_small in * by lia; assumption.
Qed.

Lemma hsp_f32_steepness_sq_bound :
  forall nx nz : float32,
    f32_fin nx -> f32_fin nz ->
    (f32_R nx * f32_R nx + f32_R nz * f32_R nz <= 1)%R ->
    let s := Float32.add (Float32.mul nx nx) (Float32.mul nz nz) in
    f32_fin s /\ (0 <= f32_R s <= (10001 / 10000) * (10001 / 10000))%R.
Proof.
  intros nx nz Hfx Hfz Hn s.
  assert (Hnx1 : (Rabs (f32_R nx * f32_R nx) <= 1)%R) by (rewrite Rabs_pos_eq by nra; nra).
  assert (Hnz1 : (Rabs (f32_R nz * f32_R nz) <= 1)%R) by (rewrite Rabs_pos_eq by nra; nra).
  destruct (f32_mul_err_128_NE nx nx Hfx Hfx ltac:(lra)) as [Hfx2 Hex2].
  destruct (f32_mul_err_128_NE nz nz Hfz Hfz ltac:(lra)) as [Hfz2 Hez2].
  pose proof (Rabs_le_inv _ _ Hex2); pose proof (Rabs_le_inv _ _ Hez2).
  assert (Hnnx : (0 <= f32_R (Float32.mul nx nx))%R).
  { Local Transparent Float32.mul.
    pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE nx nx) as Hbm.
    set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R nx * f32_R nx)%R) in Hbm.
    assert (Hr : (0 <= r <= 1)%R).
    { unfold r; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24).
      assert (Hv : Generic_fmt.Valid_exp (FLT_exp (-149) 24)) by (apply FLT_exp_valid; red; lia).
      assert (Hrn : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)) by (simpl; apply valid_rnd_N).
      destruct hsp_f32_consts as (_ & _ & [Hf1 Hv1] & _).
      split; [rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ 0%R (generic_format_0 _ _)); apply Generic_fmt.round_le; try assumption; nra
             | rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ 1%R (proj1 (hsp_f32_exact_const _ _ (conj Hf1 Hv1)))); apply Generic_fmt.round_le; try assumption; nra]. }
    assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; unfold Rabs; destruct (Rcase_abs r); lra).
    rewrite Hlt, Hfx in Hbm; cbn in Hbm; destruct Hbm as (Hb2r & _); unfold Float32.mul; rewrite Hb2r; lra.
    Local Opaque Float32.mul. }
  assert (Hnnz : (0 <= f32_R (Float32.mul nz nz))%R).
  { Local Transparent Float32.mul.
    pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE nz nz) as Hbm.
    set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R nz * f32_R nz)%R) in Hbm.
    assert (Hr : (0 <= r <= 1)%R).
    { unfold r; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24).
      assert (Hv : Generic_fmt.Valid_exp (FLT_exp (-149) 24)) by (apply FLT_exp_valid; red; lia).
      assert (Hrn : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)) by (simpl; apply valid_rnd_N).
      destruct hsp_f32_consts as (_ & _ & [Hf1 Hv1] & _).
      split; [rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ 0%R (generic_format_0 _ _)); apply Generic_fmt.round_le; try assumption; nra
             | rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ 1%R (proj1 (hsp_f32_exact_const _ _ (conj Hf1 Hv1)))); apply Generic_fmt.round_le; try assumption; nra]. }
    assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; unfold Rabs; destruct (Rcase_abs r); lra).
    rewrite Hlt, Hfz in Hbm; cbn in Hbm; destruct Hbm as (Hb2r & _); unfold Float32.mul; rewrite Hb2r; lra.
    Local Opaque Float32.mul. }
  assert (Hsum_b : (Rabs (f32_R (Float32.mul nx nx) + f32_R (Float32.mul nz nz)) <= 128)%R) by (rewrite Rabs_pos_eq by lra; lra).
  destruct (f32_add_err_128_NE _ _ Hfx2 Hfz2 Hsum_b) as [Hfs Hes]; pose proof (Rabs_le_inv _ _ Hes).
  assert (Hnn_s : (0 <= f32_R s)%R).
  { Local Transparent Float32.add.
    pose proof (@Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE (Float32.mul nx nx) (Float32.mul nz nz) Hfx2 Hfz2) as Hbp.
    set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R (Float32.mul nx nx) + f32_R (Float32.mul nz nz))%R) in Hbp.
    assert (Hr : (0 <= r <= 2)%R).
    { unfold r; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24).
      assert (Hv : Generic_fmt.Valid_exp (FLT_exp (-149) 24)) by (apply FLT_exp_valid; red; lia).
      assert (Hrn : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)) by (simpl; apply valid_rnd_N).
      destruct hsp_f32_consts as (_ & _ & _ & _ & [Hf2 Hv2] & _).
      split; [rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ 0%R (generic_format_0 _ _)); apply Generic_fmt.round_le; try assumption; lra
             | rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ 2%R (proj1 (hsp_f32_exact_const _ _ (conj Hf2 Hv2)))); apply Generic_fmt.round_le; try assumption; lra]. }
    assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; unfold Rabs; destruct (Rcase_abs r); lra).
    rewrite Hlt in Hbp; destruct Hbp as (Hb2r & _); assert (Heq : f32_R s = r) by exact Hb2r; rewrite Heq; lra.
    Local Opaque Float32.add. }
  unfold s; split; [exact Hfs | split; [exact Hnn_s | lra]].
Qed.

(* ======================================================================= *)
(* 2. Full `ClightBigstep.eval_funcall` on `f_apply_slope_accel`           *)
(*    (Directly invokes `OpHSpeedCeiling120.walk_plus_slope_lt_120_NE`!)   *)
(* ======================================================================= *)

Definition jrb_floor_no_sand_wind (ftype : int) : Prop :=
  Int.eq ftype (Int.repr 36) = false /\
  Int.eq ftype (Int.repr 37) = false /\
  Int.eq ftype (Int.repr 39) = false /\
  Int.eq ftype (Int.repr 44) = false /\
  Int.eq ftype (Int.repr 45) = false.

Theorem op_apply_slope_accel_eval_funcall :
  forall lp m b_save bm om b_pool bf ofl bsin ftype fv0 nx nz t m' vres,
    jrb_linked_core lp ->
    spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    bsin <> bm -> bf <> bm ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned ->
    Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned ->
    gSineTable_intact m bsin ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) ->
    jrb_floor_no_sand_wind ftype ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 28) = Some (Vsingle nx) ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 36) = Some (Vsingle nz) ->
    f32_fin nx -> f32_fin nz -> (f32_R nx * f32_R nx + f32_R nz * f32_R nz <= 1)%R ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv0) ->
    f32_fin fv0 -> (Rabs (f32_R fv0) <= 48)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_moving.f_apply_slope_accel)
      [Vptr bm om] t m' vres ->
    exists fv' vx' vz' : float32,
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz') /\
      f32_fin fv' /\ (Rabs (f32_R fv') < 54)%R /\ (Rabs (f32_R fv') < 120)%R /\
      f32_fin vx' /\ (Rabs (f32_R vx') < 54)%R /\ (Rabs (f32_R vx') < 120)%R /\
      f32_fin vz' /\ (Rabs (f32_R vz') < 54)%R /\ (Rabs (f32_R vz') < 120)%R.
Proof.
  intros lp m b_save bm om b_pool bf ofl bsin ftype fv0 nx nz t m' vres
    Hcore Habi Hsym_sin Hne_sin Hne_fl Hom Hofl Hsin Hfl Hft (H36 & H37 & H39 & H44 & H45) Hnx Hnz Hfnx Hfnz Hn_le1 Hfv0 Hffv0 Hfv0_48 Hfc.
  destruct (jrb_linked_core_has_ms_hspeed_cenv lp Hcore)
    as (cm & cs & cv & Hcm & _ & _ & Hfo_sy & _ & _ & _ & Hfo_vel & Hfo_fv & Hfo_svx & Hfo_svz & Hfo_fl & _ & Hcs & _ & Hfo_n & Hcv & Hfo_nx & _ & Hfo_nz).
  destruct (jrb_linked_core_resolves_hspeed_fns lp Hcore)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr_gfc & Hr_fis & _ & _ & Hr_msand & Hr_wind & Hr_sqrtf).
  destruct (op_hspeed_helpers_readonly lp Hcore)
    as (_ & _ & _ & _ & _ & _ & Hro_gfc & Hro_fis).
  pose proof (fun mX HflX HftX tX mX' vX => op_mario_update_moving_sand_no_sand lp mX bm om bf ofl ftype tX mX' vX Hcore Hom Hofl HflX HftX H36 H37 H39 H45) as Hsand_ro.
  pose proof (fun mX HflX HftX tX mX' vX => op_mario_update_windy_ground_no_wind lp mX bm om bf ofl ftype tX mX' vX Hcore Hom Hofl HflX HftX H44) as Hwind_ro.
  clear Hcore; destruct (eval_funcall_no_vars_ret _ _ mario_actions_moving.f_apply_slope_accel _ _ _ _ eq_refl Hfc)
    as (le0 & le' & out & Hbp & Hex & _); cbn in Hbp; inv Hbp;
    cbn [fn_body mario_actions_moving.f_apply_slope_accel] in Hex;
    match type of Hex with exec_stmt _ _ _ ?LE _ _ _ _ _ _ => set (le0 := LE) in Hex end.
  assert (Hle0_m : le0 ! mario_actions_moving._m = Some (Vptr bm om)) by reflexivity.
  destruct hsp_f32_consts as ([Hf0 Hv0] & _).
  destruct hsp_walk_f32_consts as ([Hf53 H53] & [Hf27 H27] & [Hf17 H17] & _).
  (* 1. `floor = m->floor` *)
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & _ & Hset_fl & Hex1) | [Hn Hset_fl]];
    [| destruct (exec_set_inv Hset_fl) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hset_fl) as (vfl & Hvfl & _ & -> & -> & _).
  pose proof (hsp_eval_ptr_field_read _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fl ltac:(lia) Hom Hle0_m Hfl _ Hvfl) as ->.
  (* 2. `steepness = sqrtf(nx*nx + nz*nz)` via `spec_extcall_abi_ok`! *)
  destruct (exec_seq_inv Hex1) as [(? & le2 & m2 & ? & _ & Hsteep & Hex2) | [Hn Hsteep]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsteep]; reflexivity].
  assert (Hm2 : exists st : float32,
    m2 = m /\ f32_fin st /\ (0 <= f32_R st <= 10001 / 10000 + / 131072)%R /\
    le2 ! mario_actions_moving._m = Some (Vptr bm om) /\
    le2 ! mario_actions_moving._steepness = Some (Vsingle st)).
  { destruct (exec_seq_inv Hsteep) as [(? & ? & ? & ? & _ & Hsq_c & Hsq_s) | [Hn Hsq_c]];
      [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsq_c]; reflexivity].
    destruct (exec_seq_inv Hsq_c) as [(? & ? & ? & ? & _ & S0 & R1) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S0) as (v21 & Hv21 & _ & -> & -> & _).
    assert (Hld21 : Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + (28 + 0)) = Some v21)
      by (eapply hsp_eval_normal_field_read; [exact Hcs | exact Hfo_n | exact Hcv | exact Hfo_nx | lia | exact Hofl | apply PTree.gss | exact Hv21]);
      cbn [Z.add] in Hld21; rewrite Hnx in Hld21; injection Hld21 as <-.
    destruct (exec_seq_inv R1) as [(? & ? & ? & ? & _ & S1 & R2) | [Hn S1]]; [| destruct (exec_set_inv S1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S1) as (v22 & Hv22 & _ & -> & -> & _).
    assert (Hld22 : Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + (28 + 0)) = Some v22)
      by (eapply hsp_eval_normal_field_read; [exact Hcs | exact Hfo_n | exact Hcv | exact Hfo_nx | lia | exact Hofl | | exact Hv22]; rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); apply PTree.gss);
      cbn [Z.add] in Hld22; rewrite Hnx in Hld22; injection Hld22 as <-.
    destruct (exec_seq_inv R2) as [(? & ? & ? & ? & _ & S2 & R3) | [Hn S2]]; [| destruct (exec_set_inv S2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S2) as (v23 & Hv23 & _ & -> & -> & _).
    assert (Hld23 : Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + (28 + 8)) = Some v23)
      by (eapply hsp_eval_normal_field_read; [exact Hcs | exact Hfo_n | exact Hcv | exact Hfo_nz | lia | exact Hofl | | exact Hv23]; repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); apply PTree.gss);
      replace (28 + 8) with 36 in Hld23 by lia; rewrite Hnz in Hld23; injection Hld23 as <-.
    destruct (exec_seq_inv R3) as [(? & ? & ? & ? & _ & S3 & Hc) | [Hn S3]]; [| destruct (exec_set_inv S3) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S3) as (v24 & Hv24 & _ & -> & -> & _).
    assert (Hld24 : Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + (28 + 8)) = Some v24)
      by (eapply hsp_eval_normal_field_read; [exact Hcs | exact Hfo_n | exact Hcv | exact Hfo_nz | lia | exact Hofl | | exact Hv24]; repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); apply PTree.gss);
      replace (28 + 8) with 36 in Hld24 by lia; rewrite Hnz in Hld24; injection Hld24 as <-.
    destruct (exec_call_inv Hc) as (? & ? & ? & vf & vargs & fd & vr & Hcf & Ha & Hargs & Hff & _ & Hfc_sq & -> & _).
    cbn [typeof classify_fun] in Hcf; inv Hcf.
    pose proof (ose_call_resolve_lp Hr_sqrtf Ha Hff) as ->.
    inv Hargs; lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end.
    lazymatch goal with Hx : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
      inv Hx; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul (Etempvar mario_actions_moving._t'21 _) _ _) _ |- _ =>
        inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'21 _) _ |- _ => inv H2; [repeat (rewrite PTree.gso in * by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'22 _) _ |- _ => inv H2; [repeat (rewrite PTree.gso in * by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
      lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul (Etempvar mario_actions_moving._t'23 _) _ _) _ |- _ =>
        inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'23 _) _ |- _ => inv H2; [repeat (rewrite PTree.gso in * by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'24 _) _ |- _ => inv H2; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
      lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_add_f32 in Hs; injection Hs as <- end end.
    lazymatch goal with Hc0 : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc0; rewrite hsp_sem_cast_f32 in Hc0; injection Hc0 as <- end.
    inv Hfc_sq.
    destruct (hsp_f32_steepness_sq_bound nx nz Hfnx Hfnz Hn_le1) as [Hfsq Hsq_rg].
    destruct (op_sqrtf_eval_bound (globalenv lp) b_save bm b_pool _ _ m _ _ _ (10001 / 10000)%R Habi ltac:(eassumption) Hfsq Hsq_rg ltac:(lra)) as (-> & -> & st & -> & Hfst & Hst_rg).
    destruct (exec_set_inv Hsq_s) as (vst & Hvst & _ & -> & -> & _); cbn [set_opttemp] in *.
    inv Hvst; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
    exists st; repeat match goal with |- _ /\ _ => split end;
      [ reflexivity | exact Hfst | exact (proj1 Hst_rg) | exact (proj2 Hst_rg)
      | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hle0_m
      | reflexivity ]. }
  destruct Hm2 as (st & -> & Hfst & Hst_rg & Hm_le2 & Hst_le2).
  (* 3-4. `normalY = floor->normal.y` and `floorDYaw = floorAngle - faceAngle[1]` (pure temp sets!) *)
  destruct (exec_seq_inv Hex2) as [(? & le3 & m3 & ? & _ & Hs_ny & Hex3) | [Hn Hs_ny]]; [| destruct (exec_set_inv Hs_ny) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs_ny) as (? & _ & _ & -> & -> & _).
  destruct (exec_seq_inv Hex3) as [(? & le4 & m4 & ? & _ & Hs_dy & Hex4) | [Hn Hs_dy]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hs_dy]; reflexivity].
  assert (Hm4 : m4 = m /\ le4 ! mario_actions_moving._m = Some (Vptr bm om) /\ le4 ! mario_actions_moving._steepness = Some (Vsingle st)).
  { destruct (exec_seq_inv Hs_dy) as [(? & ? & ? & ? & _ & S0 & S1) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S0) as (? & _ & _ & -> & -> & _).
    destruct (exec_seq_inv S1) as [(? & ? & ? & ? & _ & S1a & S2) | [Hn S1a]]; [| destruct (exec_set_inv S1a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S1a) as (? & _ & _ & -> & -> & _).
    destruct (exec_set_inv S2) as (? & _ & _ & -> & -> & _).
    repeat match goal with |- _ /\ _ => split end;
      [ reflexivity
      | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le2
      | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hst_le2 ]. }
  destruct Hm4 as (-> & Hm_le4 & Hst_le4).
  (* 5. `if (mario_floor_is_slope(m)) { ... switch (slopeClass) ... m->forwardVel +/-= slopeAccel * steepness; }` *)
  assert (Hslope_blk : forall leA mA tA leB mB outA,
    mA = m -> leA ! mario_actions_moving._m = Some (Vptr bm om) ->
    leA ! mario_actions_moving._steepness = Some (Vsingle st) ->
    exec_stmt function_entry2 (globalenv lp) empty_env leA mA
      (Ssequence
        (Scall (Some mario_actions_moving._t'5) (Evar mario_actions_moving._mario_floor_is_slope (Tfunction [tptr (Tstruct mario_actions_moving._MarioState noattr)] tint cc_default)) [Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))])
        (Sifthenelse (Etempvar mario_actions_moving._t'5 tint)
          (Ssequence (Sset mario_actions_moving._slopeClass (Ecast (Econst_int (Int.repr 0) tint) tshort))
            (Ssequence
              (Ssequence
                (Ssequence (Sset mario_actions_moving._t'17 (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) mario_actions_moving._action tuint))
                  (Sifthenelse (Ebinop One (Etempvar mario_actions_moving._t'17 tuint) (Econst_int (Int.repr 132196) tint) tint)
                    (Ssequence (Sset mario_actions_moving._t'18 (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) mario_actions_moving._action tuint))
                      (Sset mario_actions_moving._t'3 (Ecast (Ebinop One (Etempvar mario_actions_moving._t'18 tuint) (Econst_int (Int.repr 132197) tint) tint) tbool)))
                    (Sset mario_actions_moving._t'3 (Econst_int (Int.repr 0) tint))))
                (Sifthenelse (Etempvar mario_actions_moving._t'3 tint)
                  (Ssequence (Scall (Some mario_actions_moving._t'2) (Evar mario_actions_moving._mario_get_floor_class (Tfunction [tptr (Tstruct mario_actions_moving._MarioState noattr)] tint cc_default)) [Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))])
                    (Sset mario_actions_moving._slopeClass (Ecast (Etempvar mario_actions_moving._t'2 tint) tshort)))
                  Sskip))
              (Ssequence
                (Sswitch (Etempvar mario_actions_moving._slopeClass tshort)
                  (LScons (Some 19) (Ssequence (Sset mario_actions_moving._slopeAccel (Econst_single (Float32.of_bits (Int.repr 1084856730)) tfloat)) Sbreak)
                    (LScons (Some 20) (Ssequence (Sset mario_actions_moving._slopeAccel (Econst_single (Float32.of_bits (Int.repr 1076677837)) tfloat)) Sbreak)
                      (LScons None (Ssequence (Sset mario_actions_moving._slopeAccel (Econst_single (Float32.of_bits (Int.repr 1071225242)) tfloat)) Sbreak)
                        (LScons (Some 21) (Ssequence (Sset mario_actions_moving._slopeAccel (Econst_single (Float32.of_bits (Int.repr 0)) tfloat)) Sbreak) LSnil)))))
                (Ssequence
                  (Sifthenelse (Ebinop Ogt (Etempvar mario_actions_moving._floorDYaw tshort) (Eunop Oneg (Econst_int (Int.repr 16384) tint) tint) tint)
                    (Sset mario_actions_moving._t'4 (Ecast (Ebinop Olt (Etempvar mario_actions_moving._floorDYaw tshort) (Econst_int (Int.repr 16384) tint) tint) tbool))
                    (Sset mario_actions_moving._t'4 (Econst_int (Int.repr 0) tint)))
                  (Sifthenelse (Etempvar mario_actions_moving._t'4 tint)
                    (Ssequence (Sset mario_actions_moving._t'16 (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) mario_actions_moving._forwardVel tfloat))
                      (Sassign (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) mario_actions_moving._forwardVel tfloat)
                        (Ebinop Oadd (Etempvar mario_actions_moving._t'16 tfloat) (Ebinop Omul (Etempvar mario_actions_moving._slopeAccel tfloat) (Etempvar mario_actions_moving._steepness tfloat) tfloat) tfloat)))
                    (Ssequence (Sset mario_actions_moving._t'15 (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) mario_actions_moving._forwardVel tfloat))
                      (Sassign (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) mario_actions_moving._forwardVel tfloat)
                        (Ebinop Osub (Etempvar mario_actions_moving._t'15 tfloat) (Ebinop Omul (Etempvar mario_actions_moving._slopeAccel tfloat) (Etempvar mario_actions_moving._steepness tfloat) tfloat) tfloat))))))))
          Sskip)) tA leB mB outA ->
    outA = Out_normal /\
    leB ! mario_actions_moving._m = Some (Vptr bm om) /\
    gSineTable_intact mB bsin /\
    Mem.load Mint32 mB bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) /\
    Mem.load Mint16signed mB bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) /\
    exists fv1 : float32,
      Mem.load Mfloat32 mB bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv1) /\
      f32_fin fv1 /\ (Rabs (f32_R fv1) < 54)%R).
  { clear Hex Hex1 Hex2 Hex3 Hex4 Hfc; intros leA mA tA leB mB outA -> HmA HstA Hsl.
    destruct (exec_seq_inv Hsl) as [(? & ? & ? & ? & _ & Hc_fis & Hif_fis) | [Hn Hc_fis]];
      [| destruct (exec_call_inv Hc_fis) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_call_inv Hc_fis) as (? & ? & ? & vf & ? & fd & vr & _ & Ha & _ & Hff & _ & Hfc0 & -> & _).
    pose proof (ose_call_resolve_lp Hr_fis Ha Hff) as ->; pose proof (Hro_fis _ _ _ _ _ Hfc0) as ->.
    cbn [set_opttemp] in *.
    destruct (exec_if_inv Hif_fis) as (? & b_fis & _ & _ & Hbr_fis); destruct b_fis.
    2:{ destruct (exec_skip_inv Hbr_fis) as (_ & -> & -> & ->);
        repeat match goal with |- _ /\ _ => split end;
          [ reflexivity | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact HmA | exact Hsin | exact Hfl | exact Hft
          | exists fv0; repeat match goal with |- _ /\ _ => split end; [exact Hfv0 | exact Hffv0 | lra] ]. }
    destruct (exec_seq_inv Hbr_fis) as [(? & ? & ? & ? & _ & Hs_sc & R1) | [Hn Hs_sc]]; [| destruct (exec_set_inv Hs_sc) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv Hs_sc) as (? & _ & _ & -> & -> & _).
    destruct (exec_seq_inv R1) as [(? & le_sc & m_sc & ? & _ & Hgfc & R2) | [Hn Hgfc]];
      [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hgfc]; reflexivity].
    assert (Hsc_ro : m_sc = m /\ le_sc ! mario_actions_moving._m = Some (Vptr bm om) /\ le_sc ! mario_actions_moving._steepness = Some (Vsingle st)).
    { destruct (exec_seq_inv Hgfc) as [(? & le_g1 & m_g1 & ? & _ & Hg1 & Hg2) | [Hn Hg1]];
        [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hg1]; reflexivity].
      assert (Hg1_ro : m_g1 = m /\ le_g1 ! mario_actions_moving._m = Some (Vptr bm om) /\ le_g1 ! mario_actions_moving._steepness = Some (Vsingle st)).
      { destruct (exec_seq_inv Hg1) as [(? & ? & ? & ? & _ & S0 & Hif0) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
        destruct (exec_set_inv S0) as (? & _ & _ & -> & -> & _).
        destruct (exec_if_inv Hif0) as (? & b0 & _ & _ & Hb0); destruct b0.
        - destruct (exec_seq_inv Hb0) as [(? & ? & ? & ? & _ & S1 & S2) | [Hn S1]]; [| destruct (exec_set_inv S1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
          destruct (exec_set_inv S1) as (? & _ & _ & -> & -> & _); destruct (exec_set_inv S2) as (? & _ & _ & -> & -> & _);
          repeat match goal with |- _ /\ _ => split end; [reflexivity | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact HmA | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact HstA].
        - destruct (exec_set_inv Hb0) as (? & _ & _ & -> & -> & _);
          repeat match goal with |- _ /\ _ => split end; [reflexivity | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact HmA | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact HstA]. }
      destruct Hg1_ro as (-> & Hm_g1 & Hst_g1).
      destruct (exec_if_inv Hg2) as (? & b2 & _ & _ & Hb2); destruct b2.
      - destruct (exec_seq_inv Hb2) as [(? & ? & ? & ? & _ & Hc2 & Hs2) | [Hn Hc2]];
          [| destruct (exec_call_inv Hc2) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
        destruct (exec_call_inv Hc2) as (? & ? & ? & vf2 & ? & fd2 & vr2 & _ & Ha2 & _ & Hff2 & _ & Hfc2 & -> & _).
        pose proof (ose_call_resolve_lp Hr_gfc Ha2 Hff2) as ->; pose proof (Hro_gfc _ _ _ _ _ Hfc2) as ->.
        destruct (exec_set_inv Hs2) as (? & _ & _ & -> & -> & _); cbn [set_opttemp].
        repeat match goal with |- _ /\ _ => split end; [reflexivity | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_g1 | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hst_g1].
      - destruct (exec_skip_inv Hb2) as (_ & -> & -> & _); auto. }
    destruct Hsc_ro as (-> & Hm_sc & Hst_sc).
    (* Switch on `slopeClass`: ALL 4 arms set `slopeAccel ∈ {5.3f, 2.7f, 1.7f, 0.0f}` and break -> `Out_normal`! *)
    assert (Hsw_res : forall tS leS mS outS,
      exec_stmt function_entry2 (globalenv lp) empty_env le_sc m
        (Sswitch (Etempvar mario_actions_moving._slopeClass tshort)
          (LScons (Some 19) (Ssequence (Sset mario_actions_moving._slopeAccel (Econst_single (Float32.of_bits (Int.repr 1084856730)) tfloat)) Sbreak)
            (LScons (Some 20) (Ssequence (Sset mario_actions_moving._slopeAccel (Econst_single (Float32.of_bits (Int.repr 1076677837)) tfloat)) Sbreak)
              (LScons None (Ssequence (Sset mario_actions_moving._slopeAccel (Econst_single (Float32.of_bits (Int.repr 1071225242)) tfloat)) Sbreak)
                (LScons (Some 21) (Ssequence (Sset mario_actions_moving._slopeAccel (Econst_single (Float32.of_bits (Int.repr 0)) tfloat)) Sbreak) LSnil))))) tS leS mS outS ->
      outS = Out_normal /\ mS = m /\ leS ! mario_actions_moving._m = Some (Vptr bm om) /\
      leS ! mario_actions_moving._steepness = Some (Vsingle st) /\
      exists sa : float32, leS ! mario_actions_moving._slopeAccel = Some (Vsingle sa) /\
        f32_fin sa /\ (0 <= f32_R sa <= 5300001 / 1000000)%R).
    { intros tS leS mS outS Hsw; inv Hsw.
      lazymatch goal with Hs : sem_switch_arg _ _ = Some _ |- _ =>
        cbn [tshort typeof sem_switch_arg classify_switch] in Hs;
        lazymatch goal with Hx : eval_expr _ _ _ _ _ _ |- _ => clear Hx end;
        destruct v; try discriminate Hs; inv Hs end.
      unfold select_switch in *; cbn [select_switch_case select_switch_default] in *.
      destruct (zeq 19 (Int.unsigned i)); [| destruct (zeq 20 (Int.unsigned i)); [| destruct (zeq 21 (Int.unsigned i))]];
        cbn [select_switch_case select_switch_default seq_of_labeled_statement] in *;
        lazymatch goal with Hexs : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ (Econst_single ?C tfloat)) Sbreak) _) _ _ _ _ |- _ =>
          destruct (exec_seq_inv Hexs) as [(? & ? & ? & ? & _ & Hsb & _) | [Hn Hsb]];
            [destruct (exec_seq_inv Hsb) as [(? & ? & ? & ? & _ & _ & Hbr) | [Hn1 Hs0]];
             [inv Hbr | destruct (exec_set_inv Hs0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn1 Ho))]
            | destruct (exec_seq_inv Hsb) as [(? & ? & ? & ? & _ & Hs0 & Hbr) | [Hn1 Hs0]];
              [destruct (exec_set_inv Hs0) as (vsa & Hvsa & _ & -> & -> & _);
               inv Hvsa; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
               inv Hbr; cbn [outcome_switch];
               repeat match goal with |- _ /\ _ => split end;
                 [ reflexivity | reflexivity
                 | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_sc
                 | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hst_sc
                 | exists C; repeat match goal with |- _ /\ _ => split end; [apply PTree.gss | assumption | lra | lra] ]
              | destruct (exec_set_inv Hs0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn1 Ho))]] end. }
    destruct (exec_seq_inv R2) as [(? & le_sw & m_sw & ? & _ & Hsw & R3) | [Hn Hsw]];
      [| destruct (Hsw_res _ _ _ _ Hsw) as (Ho & _); exact (False_ind _ (Hn Ho))].
    destruct (Hsw_res _ _ _ _ Hsw) as (_ & -> & Hm_sw & Hst_sw & sa & Hsa_sw & Hfsa & Hsa_rg).
    (* `floorDYaw` test + `m->forwardVel +/-= slopeAccel * steepness` *)
    destruct (exec_seq_inv R3) as [(? & le_dy & m_dy & ? & _ & Hdy & Hupd) | [Hn Hdy]];
      [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hdy]; reflexivity].
    assert (Hdy_ro : m_dy = m /\ le_dy ! mario_actions_moving._m = Some (Vptr bm om) /\
                     le_dy ! mario_actions_moving._steepness = Some (Vsingle st) /\
                     le_dy ! mario_actions_moving._slopeAccel = Some (Vsingle sa)).
    { destruct (exec_if_inv Hdy) as (? & b & _ & _ & Hb); destruct b;
        (destruct (exec_set_inv Hb) as (? & _ & _ & -> & -> & _);
         repeat match goal with |- _ /\ _ => split end;
           [ reflexivity
           | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_sw
           | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hst_sw
           | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hsa_sw ]). }
    destruct Hdy_ro as (-> & Hm_dy & Hst_dy & Hsa_dy).
    assert (Hdv_b : f32_fin (Float32.mul sa st) /\ (Rabs (f32_R (Float32.mul sa st)) <= 5301 / 1000)%R).
    { assert (Hp : (Rabs (f32_R sa * f32_R st) <= 128)%R) by (rewrite Rabs_pos_eq by nra; nra).
      destruct (f32_mul_err_128_NE sa st Hfsa Hfst Hp) as [Hfm Hem]; pose proof (Rabs_le_inv _ _ Hem).
      split; [exact Hfm | apply Rabs_le; nra]. }
    destruct Hdv_b as [Hfdv Hbdv].
    destruct (exec_if_inv Hupd) as (? & b_add & _ & _ & Hbr_u); destruct b_add.
    - (* `m->forwardVel += slopeAccel * steepness` -> DIRECT CALL TO `OpHSpeedCeiling120.walk_plus_slope_lt_120_NE`! *)
      destruct (exec_seq_inv Hbr_u) as [(? & ? & ? & ? & _ & Hs_f & Ha_f) | [Hn Hs_f]]; [| destruct (exec_set_inv Hs_f) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
      destruct (exec_set_inv Hs_f) as (vf0 & Hvf0 & _ & -> & -> & _).
      pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_dy Hvf0) as Hld0; rewrite Hfv0 in Hld0; injection Hld0 as <-.
      destruct (exec_assign_inv Ha_f) as (ba & oa & bfa & va1 & va2 & Hla & Hra & Hca & Hasa & _ & -> & ->).
      assert (Hm_u : (PTree.set mario_actions_moving._t'16 (Vsingle fv0) le_dy) ! mario_actions_moving._m = Some (Vptr bm om))
        by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_dy).
      destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm_u Hla) as (-> & -> & ->).
      inv Hra; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'16 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
          inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
          lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._slopeAccel _) _ |- _ => inv H2; [rewrite PTree.gso, Hsa_dy in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._steepness _) _ |- _ => inv H2; [rewrite PTree.gso, Hst_dy in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
        lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_add_f32 in Hs; injection Hs as <- end.
      cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; injection Hca as <-.
      pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst_fv; rewrite hsp_ptrofs_add_small in Hst_fv by lia.
      destruct (walk_plus_slope_lt_120_NE fv0 (Float32.mul sa st) Hffv0 Hfdv Hfv0_48 Hbdv) as (Hfin_w & Hlt54 & _).
      repeat match goal with |- _ /\ _ => split end;
        [ reflexivity | exact Hm_u
        | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst_fv | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fv); [exact Hfl | right; cbn [size_chunk]; lia]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fv); [exact Hft | left; exact Hne_fl]
        | exists (Float32.add fv0 (Float32.mul sa st)); repeat match goal with |- _ /\ _ => split end; [rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_fv); reflexivity | exact Hfin_w | exact Hlt54] ].
    - (* `m->forwardVel -= slopeAccel * steepness` *)
      destruct (exec_seq_inv Hbr_u) as [(? & ? & ? & ? & _ & Hs_f & Ha_f) | [Hn Hs_f]]; [| destruct (exec_set_inv Hs_f) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
      destruct (exec_set_inv Hs_f) as (vf0 & Hvf0 & _ & -> & -> & _).
      pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_dy Hvf0) as Hld0; rewrite Hfv0 in Hld0; injection Hld0 as <-.
      destruct (exec_assign_inv Ha_f) as (ba & oa & bfa & va1 & va2 & Hla & Hra & Hca & Hasa & _ & -> & ->).
      assert (Hm_u : (PTree.set mario_actions_moving._t'15 (Vsingle fv0) le_dy) ! mario_actions_moving._m = Some (Vptr bm om))
        by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_dy).
      destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm_u Hla) as (-> & -> & ->).
      inv Hra; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'15 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
          inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
          lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._slopeAccel _) _ |- _ => inv H2; [rewrite PTree.gso, Hsa_dy in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._steepness _) _ |- _ => inv H2; [rewrite PTree.gso, Hst_dy in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
        lazymatch goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_sub_f32 in Hs; injection Hs as <- end.
      cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; injection Hca as <-.
      pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst_fv; rewrite hsp_ptrofs_add_small in Hst_fv by lia.
      assert (Hdiff : (Rabs (f32_R fv0 - f32_R (Float32.mul sa st)) <= 128)%R) by (pose proof (Rabs_le_inv _ _ Hfv0_48); pose proof (Rabs_le_inv _ _ Hbdv); unfold Rabs; destruct (Rcase_abs _); lra).
      destruct (f32_sub_err_128_NE fv0 (Float32.mul sa st) Hffv0 Hfdv Hdiff) as [Hfin_s Hes]; pose proof (Rabs_le_inv _ _ Hes); pose proof (Rabs_le_inv _ _ Hfv0_48); pose proof (Rabs_le_inv _ _ Hbdv).
      repeat match goal with |- _ /\ _ => split end;
        [ reflexivity | exact Hm_u
        | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst_fv | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fv); [exact Hfl | right; cbn [size_chunk]; lia]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fv); [exact Hft | left; exact Hne_fl]
        | exists (Float32.sub fv0 (Float32.mul sa st)); repeat match goal with |- _ /\ _ => split end; [rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_fv); reflexivity | exact Hfin_s | unfold Rabs; destruct (Rcase_abs _); lra] ]. }
  destruct (exec_seq_inv Hex4) as [(? & le5 & m5 & ? & _ & Hsl_s & Hex5) | [Hn Hsl_s]];
    [| destruct (Hslope_blk _ _ _ _ _ _ eq_refl Hm_le4 Hst_le4 Hsl_s) as (Ho & _); exact (False_ind _ (Hn Ho))].
  destruct (Hslope_blk _ _ _ _ _ _ eq_refl Hm_le4 Hst_le4 Hsl_s) as (_ & Hm_le5 & Hsin5 & Hfl5 & Hft5 & fv1 & Hfv1_ld & Hffv1 & Hfv1_54).
  (* 6. `slideYaw = faceAngle[1]` (writes `Mint16signed` at `om + 56`, disjoint from `om + 84` & `bsin`) *)
  destruct (exec_seq_inv Hex5) as [(? & le6 & m6 & ? & _ & Hsy & Hex6) | [Hn Hsy]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsy]; reflexivity].
  assert (Hm6 : Mem.load Mfloat32 m6 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv1) /\
                Mem.load Mint32 m6 bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) /\
                Mem.load Mint16signed m6 bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) /\
                gSineTable_intact m6 bsin /\ le6 ! mario_actions_moving._m = Some (Vptr bm om)).
  { destruct (exec_seq_inv Hsy) as [(? & ? & ? & ? & _ & Hs0 & Ha0) | [Hn Hs0]]; [| destruct (exec_set_inv Hs0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv Hs0) as (v14 & _ & _ & -> & -> & _).
    destruct (exec_assign_inv Ha0) as (ba & oa & bfa & va1 & va2 & Hla & _ & _ & Hasa & _ & -> & _).
    assert (Hm_6 : (PTree.set mario_actions_moving._t'14 v14 le5) ! mario_actions_moving._m = Some (Vptr bm om))
      by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le5).
    destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_sy Hm_6 Hla) as (-> & -> & ->).
    inv Hasa; cbn [typeof tshort access_mode Mem.storev] in *; try discriminate;
      lazymatch goal with E : By_value _ = By_value _ |- _ => inv E end.
    lazymatch goal with Hst_sy : Mem.store Mint16signed _ _ _ _ = Some _ |- _ =>
      rewrite hsp_ptrofs_add_small in Hst_sy by lia;
      repeat match goal with |- _ /\ _ => split end;
        [ rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_sy); [exact Hfv1_ld | right; cbn [size_chunk]; lia]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_sy); [exact Hfl5 | right; cbn [size_chunk]; lia]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_sy); [exact Hft5 | left; exact Hne_fl]
        | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst_sy | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin5]
        | exact Hm_6 ] end. }
  destruct Hm6 as (Hfv6 & Hfl6 & Hft6 & Hsin6 & Hm_le6).
  (* 7-11. `slideVelX = fv1 * sin`, `slideVelZ = fv1 * cos`, `vel[0] = svX`, `vel[1] = 0`, `vel[2] = svZ` *)
  assert (Hsv_step : forall sv_fid sv_ofs e_tr tid0 tid1 tid2 leA mA tA leB mB outA,
    (sv_fid = mario_actions_moving._slideVelX /\ sv_ofs = 88) \/
    (sv_fid = mario_actions_moving._slideVelZ /\ sv_ofs = 92) ->
    Mem.load Mfloat32 mA bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv1) ->
    gSineTable_intact mA bsin -> leA ! mario_actions_moving._m = Some (Vptr bm om) ->
    tid0 <> tid1 -> tid0 <> tid2 ->
    mario_actions_moving._m <> tid0 -> mario_actions_moving._m <> tid1 -> mario_actions_moving._m <> tid2 ->
    exec_stmt function_entry2 (globalenv lp) empty_env leA mA
      (Ssequence (Sset tid0 (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) mario_actions_moving._forwardVel tfloat))
        (Ssequence (Sset tid1 (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) mario_actions_moving._faceAngle (tarray tshort 3)) (Econst_int (Int.repr 1) tint) (tptr tshort)) tshort))
          (Ssequence (Sset tid2 e_tr)
            (Sassign (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) sv_fid tfloat)
              (Ebinop Omul (Etempvar tid0 tfloat) (Etempvar tid2 tfloat) tfloat))))) tA leB mB outA ->
    (forall leX v, eval_expr (globalenv lp) empty_env leX mA e_tr v -> exists s, v = Vsingle s /\ f32_fin s /\ (-1 <= f32_R s <= 1)%R) ->
    outA = Out_normal /\ leB ! mario_actions_moving._m = Some (Vptr bm om) /\ gSineTable_intact mB bsin /\
    exists sv : float32, Mem.store Mfloat32 mA bm (Ptrofs.unsigned om + sv_ofs) (Vsingle sv) = Some mB /\
      f32_fin sv /\ (Rabs (f32_R sv) < 54)%R).
  { clear Hex Hex1 Hex2 Hex3 Hex4 Hex5 Hex6 Hfc;
    intros sv_fid sv_ofs e_tr tid0 tid1 tid2 leA mA tA leB mB outA Hcase HfvA HsinA HmA N01 N02 Nm0 Nm1 Nm2 Hst Htr.
    assert (Hfo_sv : field_offset (globalenv lp) sv_fid (co_members cm) = OK (sv_ofs, Full)) by (destruct Hcase as [[-> ->] | [-> ->]]; assumption).
    destruct (exec_seq_inv Hst) as [(? & ? & ? & ? & _ & S0 & S1) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S0) as (v0 & Hv0_e & _ & -> & -> & _).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom HmA Hv0_e) as Hld0; rewrite HfvA in Hld0; injection Hld0 as <-.
    destruct (exec_seq_inv S1) as [(? & ? & ? & ? & _ & S1a & S2) | [Hn S1a]]; [| destruct (exec_set_inv S1a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S1a) as (v1 & _ & _ & -> & -> & _).
    destruct (exec_seq_inv S2) as [(? & ? & ? & ? & _ & S2a & Ha) | [Hn S2a]]; [| destruct (exec_set_inv S2a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S2a) as (v2 & Hv2 & _ & -> & -> & _); destruct (Htr _ _ Hv2) as (s & -> & Hfs & Hbs).
    destruct (exec_assign_inv Ha) as (ba & oa & bfa & va1 & va2 & Hla & Hra & Hca & Hasa & _ & -> & ->).
    assert (Hm_B : (PTree.set tid2 (Vsingle s) (PTree.set tid1 v1 (PTree.set tid0 (Vsingle fv1) leA))) ! mario_actions_moving._m = Some (Vptr bm om))
      by (rewrite !PTree.gso by assumption; exact HmA).
    destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_sv Hm_B Hla) as (-> & -> & ->).
    inv Hra; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
      lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar tid0 _) _ |- _ => inv H2; [rewrite !PTree.gso, PTree.gss in * by assumption; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar tid2 _) _ |- _ => inv H2; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end.
    cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; injection Hca as <-.
    pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst1; rewrite hsp_ptrofs_add_small in Hst1 by (destruct Hcase as [[? ?] | [? ?]]; lia).
    destruct (hsp_f32_mul_unit_exact fv1 s Hffv1 Hfs ltac:(lra) Hbs) as [Hfp Hbp].
    repeat match goal with |- _ /\ _ => split end;
      [ reflexivity | exact Hm_B
      | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst1 | intros ? ? ->; exact (Hne_sin eq_refl)] | exact HsinA]
      | exists (Float32.mul fv1 s); repeat match goal with |- _ /\ _ => split end; [exact Hst1 | exact Hfp | lra] ]. }
  destruct (exec_seq_inv Hex6) as [(? & le7 & m7 & ? & _ & Hsvx & Hex7) | [Hn Hsvx]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsvx]; reflexivity].
  destruct (Hsv_step mario_actions_moving._slideVelX 88 _ mario_actions_moving._t'11 mario_actions_moving._t'12 mario_actions_moving._t'13
      _ _ _ _ _ _ (or_introl (conj eq_refl eq_refl)) Hfv6 Hsin6 Hm_le6
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Hsvx
      (fun leX v He => ltac:(eapply hsp_eval_sins_unit; [exact Hsym_sin | exact Hsin6 | | exact He]; left; reflexivity)))
    as (_ & Hm_le7 & Hsin7 & vx' & Hst_svx & Hfvx & Hbvx).
  assert (Hfv7 : Mem.load Mfloat32 m7 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv1)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_svx); [exact Hfv6 | right; cbn [size_chunk]; lia]).
  assert (Hsvx7 : Mem.load Mfloat32 m7 bm (Ptrofs.unsigned om + 88) = Some (Vsingle vx')) by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_svx); reflexivity).
  destruct (exec_seq_inv Hex7) as [(? & le8 & m8 & ? & _ & Hsvz & Hex8) | [Hn Hsvz]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsvz]; reflexivity].
  destruct (Hsv_step mario_actions_moving._slideVelZ 92 _ mario_actions_moving._t'8 mario_actions_moving._t'9 mario_actions_moving._t'10
      _ _ _ _ _ _ (or_intror (conj eq_refl eq_refl)) Hfv7 Hsin7 Hm_le7
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Hsvz
      (fun leX v He => ltac:(eapply hsp_eval_coss_unit; [exact Hsym_sin | exact Hsin7 | | exact He]; left; reflexivity)))
    as (_ & Hm_le8 & _ & vz' & Hst_svz & Hfvz & Hbvz).
  assert (Hfv8 : Mem.load Mfloat32 m8 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv1)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_svz); [exact Hfv7 | right; cbn [size_chunk]; lia]).
  assert (Hsvx8 : Mem.load Mfloat32 m8 bm (Ptrofs.unsigned om + 88) = Some (Vsingle vx')) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_svz); [exact Hsvx7 | right; cbn [size_chunk]; lia]).
  assert (Hsvz8 : Mem.load Mfloat32 m8 bm (Ptrofs.unsigned om + 92) = Some (Vsingle vz')) by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_svz); reflexivity).
  (* `vel[0] = slideVelX`, `vel[1] = 0.0f`, `vel[2] = slideVelZ` *)
  destruct (exec_seq_inv Hex8) as [(? & le9 & m9 & ? & _ & Hvx & Hex9) | [Hn Hvx]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hvx]; reflexivity].
  destruct (exec_seq_inv Hvx) as [(? & ? & ? & ? & _ & Hs_x & Ha_x) | [Hn Hs_x]]; [| destruct (exec_set_inv Hs_x) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs_x) as (v7 & Hv7 & _ & -> & -> & _).
  pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svx ltac:(lia) Hom Hm_le8 Hv7) as Hld_x; rewrite Hsvx8 in Hld_x; injection Hld_x as <-.
  destruct (exec_assign_inv Ha_x) as (bx & ox & bfx & vx1 & vx2 & Hlx & Hrx & Hcx & Hasx & _ & -> & _).
  assert (Hm_le9 : (PTree.set mario_actions_moving._t'7 (Vsingle vx') le8) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le8).
  destruct (hsp_eval_vel_lvalue _ _ _ _ _ _ _ 0 _ _ _ Hcm Hfo_vel ltac:(lia) Hm_le9 Hlx) as (-> & -> & ->).
  inv Hrx; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
  cbn [typeof] in Hcx; rewrite hsp_sem_cast_f32 in Hcx; injection Hcx as <-.
  pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasx) as Hst_vx; rewrite hsp_vel_ofs in Hst_vx by lia; replace (72 + 4 * 0) with 72 in Hst_vx by lia.
  destruct (exec_seq_inv Hex9) as [(? & le10 & m10 & ? & _ & Hvy & Hex10) | [Hn Hvy]];
    [| destruct (exec_assign_inv Hvy) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_assign_inv Hvy) as (by_ & oy & bfy & vy1 & vy2 & Hly & _ & _ & Hasy & _ & -> & _).
  destruct (hsp_eval_vel_lvalue _ _ _ _ _ _ _ 1 _ _ _ Hcm Hfo_vel ltac:(lia) Hm_le9 Hly) as (-> & -> & ->).
  pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasy) as Hst_vy; rewrite hsp_vel_ofs in Hst_vy by lia; replace (72 + 4 * 1) with 76 in Hst_vy by lia.
  destruct (exec_seq_inv Hex10) as [(? & le11 & m11 & ? & _ & Hvz & Htail) | [Hn Hvz]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hvz]; reflexivity].
  destruct (exec_seq_inv Hvz) as [(? & ? & ? & ? & _ & Hs_z & Ha_z) | [Hn Hs_z]]; [| destruct (exec_set_inv Hs_z) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs_z) as (v6 & Hv6 & _ & -> & -> & _).
  pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svz ltac:(lia) Hom Hm_le9 Hv6) as Hld_z;
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_vy), (Mem.load_store_other _ _ _ _ _ _ Hst_vx), Hsvz8 in Hld_z by (right; cbn [size_chunk]; lia); injection Hld_z as <-.
  destruct (exec_assign_inv Ha_z) as (bz & oz & bfz & vz1 & vz2 & Hlz & Hrz & Hcz & Hasz & _ & -> & _).
  assert (Hm_le11 : (PTree.set mario_actions_moving._t'6 (Vsingle vz') (PTree.set mario_actions_moving._t'7 (Vsingle vx') le8)) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le9).
  destruct (hsp_eval_vel_lvalue _ _ _ _ _ _ _ 2 _ _ _ Hcm Hfo_vel ltac:(lia) Hm_le11 Hlz) as (-> & -> & ->).
  inv Hrz; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
  cbn [typeof] in Hcz; rewrite hsp_sem_cast_f32 in Hcz; injection Hcz as <-.
  pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasz) as Hst_vz; rewrite hsp_vel_ofs in Hst_vz by lia; replace (72 + 4 * 2) with 80 in Hst_vz by lia.
  (* 12-13. Trailing `mario_update_moving_sand(m)` + `mario_update_windy_ground(m)` — BOTH readonly for JRB floors! *)
  assert (Hfl11 : Mem.load Mint32 m11 bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_vz), (Mem.load_store_other _ _ _ _ _ _ Hst_vy), (Mem.load_store_other _ _ _ _ _ _ Hst_vx), (Mem.load_store_other _ _ _ _ _ _ Hst_svz), (Mem.load_store_other _ _ _ _ _ _ Hst_svx); [exact Hfl6 | right; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia]).
  assert (Hft11 : Mem.load Mint16signed m11 bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_vz), (Mem.load_store_other _ _ _ _ _ _ Hst_vy), (Mem.load_store_other _ _ _ _ _ _ Hst_vx), (Mem.load_store_other _ _ _ _ _ _ Hst_svz), (Mem.load_store_other _ _ _ _ _ _ Hst_svx); [exact Hft6 | left; exact Hne_fl | left; exact Hne_fl | left; exact Hne_fl | left; exact Hne_fl | left; exact Hne_fl]).
  destruct (exec_seq_inv Htail) as [(? & le12 & m12 & ? & _ & Hc_sand & Hc_wind) | [Hn Hc_sand]];
    [| destruct (exec_call_inv Hc_sand) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_call_inv Hc_sand) as (? & ? & ? & vf1 & ? & fd1 & vr1 & Hcf1 & Ha1 & Hargs1 & Hff1 & _ & Hfc1 & -> & _).
  cbn [typeof classify_fun] in Hcf1; inv Hcf1; pose proof (ose_call_resolve_lp Hr_msand Ha1 Hff1) as ->.
  inv Hargs1; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._m _) _ |- _ => inv H1; [rewrite Hm_le11 in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end;
    lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; injection Hc as <- end.
  pose proof (Hsand_ro m11 Hfl11 Hft11 _ _ _ Hfc1) as ->; cbn [set_opttemp] in *.
  destruct (exec_call_inv Hc_wind) as (? & ? & ? & vf2 & ? & fd2 & vr2 & Hcf2 & Ha2 & Hargs2 & Hff2 & _ & Hfc2 & _ & _).
  cbn [typeof classify_fun] in Hcf2; inv Hcf2; pose proof (ose_call_resolve_lp Hr_wind Ha2 Hff2) as ->.
  inv Hargs2; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._m _) _ |- _ => inv H1; [rewrite Hm_le11 in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end;
    lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; injection Hc as <- end.
  pose proof (Hwind_ro m11 Hfl11 Hft11 _ _ _ Hfc2) as ->.
  exists fv1, vx', vz'; repeat match goal with |- _ /\ _ => split end;
    try assumption; try lra;
    [ rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_vz), (Mem.load_store_other _ _ _ _ _ _ Hst_vy), (Mem.load_store_other _ _ _ _ _ _ Hst_vx); [exact Hfv8 | right; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia]
    | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_vz), (Mem.load_store_other _ _ _ _ _ _ Hst_vy), (Mem.load_store_same _ _ _ _ _ _ Hst_vx); [reflexivity | right; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia]
    | rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_vz); reflexivity ].
Qed.


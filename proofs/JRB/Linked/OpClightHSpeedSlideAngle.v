(* ======================================================================= *)
(* OpClightHSpeedSlideAngle.v — Full `ClightBigstep.eval_funcall` Proof    *)
(* Tying `OpHSpeedCeiling120.{sliding_step_bound_NE,                       *)
(* sliding_default_and_vslip_lt_120}` Directly to                          *)
(* `mario_actions_moving.f_update_sliding_angle` inside `jrb_linked_core`. *)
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
  mario mario_step mario_actions_moving math_util.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBTopSpec OpOutsideSaveCore OpGSineTable OpPerformStepLoops
  OpHSpeedCeiling120 OpClightHSpeedCore OpClightHSpeedHelpers
  OpClightHSpeedAirSwim OpClightHSpeedAirCommon OpClightHSpeedSlope.

Import ListNotations.
Local Open Scope Z_scope.

(* ======================================================================= *)
(* 1. Reusable Pure-Temp Block & Extended `sqrtf` (M <= 256) Helpers       *)
(* ======================================================================= *)

Fixpoint stmt_pure_temps_except (k : ident) (s : statement) : bool :=
  match s with
  | Sskip => true
  | Sset id _ => negb (Pos.eqb id k)
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 =>
      stmt_pure_temps_except k s1 && stmt_pure_temps_except k s2
  | _ => false
  end.

Lemma stmt_pure_temps_except_sound :
  forall ge e le m k s t le' m' out,
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    stmt_pure_temps_except k s = true ->
    m' = m /\ out = Out_normal /\ le' ! k = le ! k.
Proof.
  intros ge e le m k s t le' m' out Hex Hp; revert Hp; induction Hex; cbn [stmt_pure_temps_except]; intros Hp;
    try discriminate Hp; try (repeat match goal with |- _ /\ _ => split end; reflexivity).
  - rewrite Bool.negb_true_iff, Pos.eqb_neq in Hp.
    repeat match goal with |- _ /\ _ => split end; [reflexivity | reflexivity | apply PTree.gso; auto].
  - rewrite Bool.andb_true_iff in Hp; destruct Hp as [H1 H2].
    destruct (IHHex1 H1) as (-> & _ & Hk1); destruct (IHHex2 H2) as (-> & Ho2 & Hk2).
    repeat match goal with |- _ /\ _ => split end; [reflexivity | exact Ho2 | congruence].
  - rewrite Bool.andb_true_iff in Hp; destruct Hp as [H1 _].
    destruct (IHHex H1) as (_ & Ho1 & _); exact (False_ind _ (H Ho1)).
  - rewrite Bool.andb_true_iff in Hp; destruct Hp as [H1 H2].
    destruct b; [exact (IHHex H1) | exact (IHHex H2)].
Qed.

Lemma hsp_f32_steepness_floor_sq_bound :
  forall nx nz : float32,
    f32_fin nx -> f32_fin nz ->
    (f32_R nx * f32_R nx + f32_R nz * f32_R nz <= 9999 / 10000)%R ->
    let s := Float32.add (Float32.mul nx nx) (Float32.mul nz nz) in
    f32_fin s /\ (0 <= f32_R s <= (99997 / 100000) * (99997 / 100000))%R.
Proof.
  intros nx nz Hfx Hfz Hn s.
  destruct (hsp_f32_steepness_sq_bound nx nz Hfx Hfz ltac:(lra)) as [Hfs [Hnn _]].
  destruct (f32_mul_err_128_NE nx nx Hfx Hfx ltac:(rewrite Rabs_pos_eq by nra; nra)) as [Hfx2 Hex2].
  destruct (f32_mul_err_128_NE nz nz Hfz Hfz ltac:(rewrite Rabs_pos_eq by nra; nra)) as [Hfz2 Hez2].
  pose proof (Rabs_le_inv _ _ Hex2); pose proof (Rabs_le_inv _ _ Hez2).
  destruct (f32_add_err_128_NE _ _ Hfx2 Hfz2 ltac:(unfold Rabs; destruct (Rcase_abs _); nra)) as [_ Hes].
  pose proof (Rabs_le_inv _ _ Hes).
  unfold s; split; [exact Hfs | split; [exact Hnn | nra]].
Qed.

Lemma hsp_f32_sq_sum_fin_nonneg :
  forall a b : float32,
    f32_fin a -> f32_fin b ->
    (Rabs (f32_R a) <= 120)%R -> (Rabs (f32_R b) <= 120)%R ->
    let s := Float32.add (Float32.mul a a) (Float32.mul b b) in
    f32_fin s /\ (0 <= f32_R s <= 32768)%R.
Proof.
  intros a b Hfa Hfb Ha Hb s.
  assert (F16k : generic_format radix2 (FLT_exp (-149) 24) (bpow radix2 14))
    by (apply generic_format_bpow; unfold FLT_exp; lia).
  assert (F32k : generic_format radix2 (FLT_exp (-149) 24) (bpow radix2 15))
    by (apply generic_format_bpow; unfold FLT_exp; lia).
  assert (H14 : (bpow radix2 14 = 16384)%R) by (compute; lra).
  assert (H15 : (bpow radix2 15 = 32768)%R) by (compute; lra).
  assert (Hsq : forall x, f32_fin x -> (Rabs (f32_R x) <= 120)%R ->
    f32_fin (Float32.mul x x) /\ (0 <= f32_R (Float32.mul x x) <= 16384)%R).
  { intros x Hfx Hx; pose proof (Rabs_le_inv _ _ Hx).
    Local Transparent Float32.mul.
    pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE x x) as Hbm.
    set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R x * f32_R x)%R) in Hbm.
    assert (Hr : (0 <= r <= 16384)%R).
    { unfold r; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24).
      assert (Hv : Generic_fmt.Valid_exp (FLT_exp (-149) 24)) by (apply FLT_exp_valid; red; lia).
      assert (Hrn : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)) by (simpl; apply valid_rnd_N).
      split; [rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ 0%R (generic_format_0 _ _)); apply Generic_fmt.round_le; try assumption; nra
             | rewrite <- H14, <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ (bpow radix2 14) F16k); apply Generic_fmt.round_le; try assumption; nra]. }
    assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; unfold Rabs; destruct (Rcase_abs r); lra).
    rewrite Hlt, Hfx in Hbm; cbn in Hbm; destruct Hbm as (Hb2r & Hfin & _); split; [exact Hfin | assert (Heq : f32_R (Float32.mul x x) = r) by exact Hb2r; rewrite Heq; exact Hr].
    Local Opaque Float32.mul. }
  destruct (Hsq a Hfa Ha) as [Hfa2 Ha2]; destruct (Hsq b Hfb Hb) as [Hfb2 Hb2].
  Local Transparent Float32.add.
  pose proof (@Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE (Float32.mul a a) (Float32.mul b b) Hfa2 Hfb2) as Hbp.
  set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R (Float32.mul a a) + f32_R (Float32.mul b b))%R) in Hbp.
  assert (Hr : (0 <= r <= 32768)%R).
  { unfold r; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24).
    assert (Hv : Generic_fmt.Valid_exp (FLT_exp (-149) 24)) by (apply FLT_exp_valid; red; lia).
    assert (Hrn : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)) by (simpl; apply valid_rnd_N).
    split; [rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ 0%R (generic_format_0 _ _)); apply Generic_fmt.round_le; try assumption; lra
           | rewrite <- H15, <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ (bpow radix2 15) F32k); apply Generic_fmt.round_le; try assumption; lra]. }
  assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; unfold Rabs; destruct (Rcase_abs r); lra).
  rewrite Hlt in Hbp; destruct Hbp as (Hb2r & Hfin & _); split; [exact Hfin | assert (Heq : f32_R s = r) by exact Hb2r; rewrite Heq; exact Hr].
  Local Opaque Float32.add.
Qed.

Lemma op_sqrtf_eval_fin_nonneg :
  forall ge b_save bm b_pool sg x m t vres m',
    spec_extcall_abi_ok ge b_save bm b_pool ->
    external_call (EF_external "sqrtf" sg) ge [Vsingle x] m t vres m' ->
    f32_fin x -> (0 <= f32_R x)%R ->
    m' = m /\ t = E0 /\ exists r : float32, vres = Vsingle r /\ f32_fin r /\ (0 <= f32_R r)%R.
Proof.
  intros ge b_save bm b_pool sg x m t vres m' Habi Hec Hfx Hx0.
  destruct Habi as (_ & _ & Hsq & _).
  destruct (Hsq sg [Vsingle x] m t vres m' Hec) as (-> & -> & _ & Hres).
  destruct (Hres x eq_refl Hfx Hx0) as (r & -> & Hfr & Hr0 & _); repeat match goal with |- _ /\ _ => split end; [reflexivity | reflexivity | exists r; auto].
Qed.

(* ======================================================================= *)
(* 2. Full `ClightBigstep.eval_funcall` on `f_update_sliding_angle`        *)
(*    (Directly ties to `OpHSpeedCeiling120.sliding_step_bound_NE`!)       *)
(* ======================================================================= *)

Theorem op_update_sliding_angle_eval_funcall_gen :
  forall lp m b_save bm om b_pool bf ofl bsin ftype svx0 svz0 accel loss nx nz
         (sv_cap acc_cap loss_cap out_cap : R) t m' vres,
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
    f32_fin nx -> f32_fin nz -> (f32_R nx * f32_R nx + f32_R nz * f32_R nz <= 9999 / 10000)%R ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 88) = Some (Vsingle svx0) ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 92) = Some (Vsingle svz0) ->
    f32_fin svx0 -> f32_fin svz0 ->
    (Rabs (f32_R svx0) <= sv_cap)%R -> (Rabs (f32_R svz0) <= sv_cap)%R ->
    (0 <= sv_cap <= 101)%R ->
    f32_fin accel -> (0 <= f32_R accel <= acc_cap)%R -> (0 <= acc_cap <= 10)%R ->
    f32_fin loss -> (0 <= Rabs (f32_R loss) <= loss_cap)%R -> (0 <= loss_cap <= 1001 / 1000)%R ->
    ((sv_cap + acc_cap + / 131072) * loss_cap + / 131072 <= out_cap)%R -> (out_cap <= 119)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_moving.f_update_sliding_angle)
      [Vptr bm om; Vsingle accel; Vsingle loss] t m' vres ->
    gSineTable_intact m' bsin /\
    exists vx' vz' : float32,
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz') /\
      f32_fin vx' /\ (Rabs (f32_R vx') <= out_cap)%R /\ (Rabs (f32_R vx') < 120)%R /\
      f32_fin vz' /\ (Rabs (f32_R vz') <= out_cap)%R /\ (Rabs (f32_R vz') < 120)%R.
Proof.
  intros lp m b_save bm om b_pool bf ofl bsin ftype svx0 svz0 accel loss nx nz
    sv_cap acc_cap loss_cap out_cap t m' vres
    Hcore Habi Hsym_sin Hne_sin Hne_fl Hom Hofl Hsin Hfl Hft (H36 & H37 & H39 & H44 & H45)
    Hnx Hnz Hfnx Hfnz Hn_le Hsvx0 Hsvz0 Hfsvx0 Hfsvz0 Hsvx_b Hsvz_b Hsvc_rg
    Hfacc Hacc_rg Hac_rg Hfloss Hloss_rg Hlc_rg Hout_eq Hout_119 Hfc.
  destruct (jrb_linked_core_has_ms_hspeed_cenv lp Hcore)
    as (cm & cs & cv & Hcm & _ & _ & Hfo_sy & _ & _ & Hfo_fa & Hfo_vel & Hfo_fv & Hfo_svx & Hfo_svz & Hfo_fl & _ & Hcs & _ & Hfo_n & Hcv & Hfo_nx & _ & Hfo_nz).
  destruct (jrb_linked_core_resolves_hspeed_fns lp Hcore)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr_atan2s & _ & _ & _ & _ & _ & _ & Hr_msand & Hr_wind & Hr_sqrtf).
  destruct (op_hspeed_helpers_readonly lp Hcore)
    as (_ & _ & _ & Hro_atan2s & _).
  pose proof (fun mX HflX HftX tX mX' vX => op_mario_update_moving_sand_no_sand lp mX bm om bf ofl ftype tX mX' vX Hcore Hom Hofl HflX HftX H36 H37 H39 H45) as Hsand_ro.
  pose proof (fun mX HflX HftX tX mX' vX => op_mario_update_windy_ground_no_wind lp mX bm om bf ofl ftype tX mX' vX Hcore Hom Hofl HflX HftX H44) as Hwind_ro.
  clear Hcore; destruct (eval_funcall_no_vars_ret _ _ mario_actions_moving.f_update_sliding_angle _ _ _ _ eq_refl Hfc)
    as (le0 & le' & out & Hbp & Hex & _); cbn in Hbp; inv Hbp;
    cbn [fn_body mario_actions_moving.f_update_sliding_angle] in Hex;
    match type of Hex with exec_stmt _ _ _ ?LE _ _ _ _ _ _ => set (le0 := LE) in Hex end.
  assert (Hle0_m : le0 ! mario_actions_moving._m = Some (Vptr bm om)) by reflexivity.
  assert (Hle0_a : le0 ! mario_actions_moving._accel = Some (Vsingle accel)) by reflexivity.
  assert (Hle0_l : le0 ! mario_actions_moving._lossFactor = Some (Vsingle loss)) by reflexivity.
  (* 1. `floor = m->floor` *)
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & _ & Hset_fl & Hex1) | [Hn Hset_fl]];
    [| destruct (exec_set_inv Hset_fl) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hset_fl) as (vfl & Hvfl & _ & -> & -> & _).
  pose proof (hsp_eval_ptr_field_read _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fl ltac:(lia) Hom Hle0_m Hfl _ Hvfl) as ->.
  (* 2. `slopeAngle = atan2s(nz, nx)` (readonly!) *)
  destruct (exec_seq_inv Hex1) as [(? & le2 & m2 & ? & _ & Hsa & Hex2) | [Hn Hsa]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsa]; reflexivity].
  assert (Hm2 : m2 = m /\ le2 ! mario_actions_moving._m = Some (Vptr bm om) /\
                le2 ! mario_actions_moving._floor = Some (Vptr bf ofl) /\
                le2 ! mario_actions_moving._accel = Some (Vsingle accel) /\
                le2 ! mario_actions_moving._lossFactor = Some (Vsingle loss)).
  { destruct (exec_seq_inv Hsa) as [(? & ? & ? & ? & _ & Hc_a & Hs_a) | [Hn Hc_a]];
      [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hc_a]; reflexivity].
    destruct (exec_seq_inv Hc_a) as [(? & ? & ? & ? & _ & S0 & R1) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S0) as (? & _ & _ & -> & -> & _).
    destruct (exec_seq_inv R1) as [(? & ? & ? & ? & _ & S1 & Hc) | [Hn S1]]; [| destruct (exec_set_inv S1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S1) as (? & _ & _ & -> & -> & _).
    destruct (exec_call_inv Hc) as (? & ? & ? & vf & ? & fd & vr & _ & Ha & _ & Hff & _ & Hfc0 & -> & _).
    pose proof (ose_call_resolve_lp Hr_atan2s Ha Hff) as ->; pose proof (Hro_atan2s _ _ _ _ _ Hfc0) as ->.
    destruct (exec_set_inv Hs_a) as (? & _ & _ & -> & -> & _); cbn [set_opttemp].
    repeat match goal with |- _ /\ _ => split end;
      [ reflexivity
      | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hle0_m
      | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); apply PTree.gss
      | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hle0_a
      | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hle0_l ]. }
  destruct Hm2 as (-> & Hm_le2 & Hfl_le2 & Ha_le2 & Hl_le2).
  (* 3. `steepness = sqrtf(nx^2 + nz^2)` -> `0 <= st <= 99997/100000 + /131072` *)
  destruct (exec_seq_inv Hex2) as [(? & le3 & m3 & ? & _ & Hsteep & Hex3) | [Hn Hsteep]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsteep]; reflexivity].
  assert (Hm3 : exists st : float32, m3 = m /\ f32_fin st /\ (0 <= f32_R st <= 99997 / 100000 + / 131072)%R /\
    le3 ! mario_actions_moving._m = Some (Vptr bm om) /\ le3 ! mario_actions_moving._accel = Some (Vsingle accel) /\
    le3 ! mario_actions_moving._lossFactor = Some (Vsingle loss) /\ le3 ! mario_actions_moving._steepness = Some (Vsingle st)).
  { destruct (exec_seq_inv Hsteep) as [(? & ? & ? & ? & _ & Hsq_c & Hsq_s) | [Hn Hsq_c]];
      [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsq_c]; reflexivity].
    destruct (exec_seq_inv Hsq_c) as [(? & ? & ? & ? & _ & S0 & R1) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S0) as (v37 & Hv37 & _ & -> & -> & _).
    assert (Hld37 : Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + (28 + 0)) = Some v37)
      by (eapply hsp_eval_normal_field_read; [exact Hcs | exact Hfo_n | exact Hcv | exact Hfo_nx | lia | exact Hofl | exact Hfl_le2 | exact Hv37]);
      cbn [Z.add] in Hld37; rewrite Hnx in Hld37; injection Hld37 as <-.
    destruct (exec_seq_inv R1) as [(? & ? & ? & ? & _ & S1 & R2) | [Hn S1]]; [| destruct (exec_set_inv S1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S1) as (v38 & Hv38 & _ & -> & -> & _).
    assert (Hld38 : Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + (28 + 0)) = Some v38)
      by (eapply hsp_eval_normal_field_read; [exact Hcs | exact Hfo_n | exact Hcv | exact Hfo_nx | lia | exact Hofl | | exact Hv38]; rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hfl_le2);
      cbn [Z.add] in Hld38; rewrite Hnx in Hld38; injection Hld38 as <-.
    destruct (exec_seq_inv R2) as [(? & ? & ? & ? & _ & S2 & R3) | [Hn S2]]; [| destruct (exec_set_inv S2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S2) as (v39 & Hv39 & _ & -> & -> & _).
    assert (Hld39 : Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + (28 + 8)) = Some v39)
      by (eapply hsp_eval_normal_field_read; [exact Hcs | exact Hfo_n | exact Hcv | exact Hfo_nz | lia | exact Hofl | | exact Hv39]; repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hfl_le2);
      replace (28 + 8) with 36 in Hld39 by lia; rewrite Hnz in Hld39; injection Hld39 as <-.
    destruct (exec_seq_inv R3) as [(? & ? & ? & ? & _ & S3 & Hc) | [Hn S3]]; [| destruct (exec_set_inv S3) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S3) as (v40 & Hv40 & _ & -> & -> & _).
    assert (Hld40 : Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + (28 + 8)) = Some v40)
      by (eapply hsp_eval_normal_field_read; [exact Hcs | exact Hfo_n | exact Hcv | exact Hfo_nz | lia | exact Hofl | | exact Hv40]; repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hfl_le2);
      replace (28 + 8) with 36 in Hld40 by lia; rewrite Hnz in Hld40; injection Hld40 as <-.
    destruct (exec_call_inv Hc) as (? & ? & ? & vf & vargs & fd & vr & Hcf & Ha & Hargs & Hff & _ & Hfc_sq & -> & _).
    cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_sqrtf Ha Hff) as ->.
    inv Hargs; lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end.
    lazymatch goal with Hx : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
      inv Hx; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul (Etempvar mario_actions_moving._t'37 _) _ _) _ |- _ =>
        inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'37 _) _ |- _ => inv H2; [repeat (rewrite PTree.gso in * by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'38 _) _ |- _ => inv H2; [repeat (rewrite PTree.gso in * by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
      lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul (Etempvar mario_actions_moving._t'39 _) _ _) _ |- _ =>
        inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'39 _) _ |- _ => inv H2; [repeat (rewrite PTree.gso in * by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'40 _) _ |- _ => inv H2; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
      lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_add_f32 in Hs; injection Hs as <- end end.
    lazymatch goal with Hc0 : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc0; rewrite hsp_sem_cast_f32 in Hc0; injection Hc0 as <- end.
    inv Hfc_sq.
    destruct (hsp_f32_steepness_floor_sq_bound nx nz Hfnx Hfnz Hn_le) as [Hfsq Hsq_rg].
    destruct (op_sqrtf_eval_bound (globalenv lp) b_save bm b_pool _ _ m _ _ _ (99997 / 100000)%R Habi ltac:(eassumption) Hfsq Hsq_rg ltac:(lra)) as (-> & -> & st & -> & Hfst & Hst_rg).
    destruct (exec_set_inv Hsq_s) as (vst & Hvst & _ & -> & -> & _); cbn [set_opttemp] in *.
    inv Hvst; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
    exists st; repeat match goal with |- _ /\ _ => split end;
      [ reflexivity | exact Hfst | exact (proj1 Hst_rg) | exact (proj2 Hst_rg)
      | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le2
      | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Ha_le2
      | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hl_le2
      | reflexivity ]. }
  destruct Hm3 as (st & -> & Hfst & Hst_rg & Hm_le3 & Ha_le3 & Hl_le3 & Hst_le3).
  (* 4. `normalY = floor->normal.y` *)
  destruct (exec_seq_inv Hex3) as [(? & le4 & m4 & ? & _ & Hs_ny & Hex4) | [Hn Hs_ny]]; [| destruct (exec_set_inv Hs_ny) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs_ny) as (vny & _ & _ & -> & -> & _).
  assert (Hm_le4 : (PTree.set mario_actions_moving._normalY vny le3) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le3).
  assert (Ha_le4 : (PTree.set mario_actions_moving._normalY vny le3) ! mario_actions_moving._accel = Some (Vsingle accel)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Ha_le3).
  assert (Hl_le4 : (PTree.set mario_actions_moving._normalY vny le3) ! mario_actions_moving._lossFactor = Some (Vsingle loss)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hl_le3).
  assert (Hst_le4 : (PTree.set mario_actions_moving._normalY vny le3) ! mario_actions_moving._steepness = Some (Vsingle st)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hst_le3).
  (* Bound `accel * steepness`: `|accel * st| <= acc_cap`! *)
  assert (Hdv_base : f32_fin (Float32.mul accel st) /\ (Rabs (f32_R (Float32.mul accel st)) <= acc_cap)%R).
  { destruct (hsp_f32_mul_unit_exact accel st Hfacc Hfst ltac:(apply Rabs_le; lra) ltac:(lra)) as [Hfm Hbm].
    split; [exact Hfm | rewrite (Rabs_pos_eq (f32_R accel)) in Hbm by lra; lra]. }
  destruct Hdv_base as [Hfdv_b Hbdv_b].
  (* 5-6. `slideVelX += (accel * st) * sin(slopeAngle)` and `slideVelZ += (accel * st) * cos(slopeAngle)` *)
  assert (Hadd_step : forall sv_fid sv_ofs sv0 e_tr tid0 tid1 leA mA tA leB mB outA,
    (sv_fid = mario_actions_moving._slideVelX /\ sv_ofs = 88) \/
    (sv_fid = mario_actions_moving._slideVelZ /\ sv_ofs = 92) ->
    Mem.load Mfloat32 mA bm (Ptrofs.unsigned om + sv_ofs) = Some (Vsingle sv0) ->
    gSineTable_intact mA bsin -> leA ! mario_actions_moving._m = Some (Vptr bm om) ->
    leA ! mario_actions_moving._accel = Some (Vsingle accel) ->
    leA ! mario_actions_moving._steepness = Some (Vsingle st) ->
    leA ! mario_actions_moving._lossFactor = Some (Vsingle loss) ->
    tid0 <> tid1 ->
    mario_actions_moving._m <> tid0 -> mario_actions_moving._m <> tid1 ->
    mario_actions_moving._accel <> tid0 -> mario_actions_moving._accel <> tid1 ->
    mario_actions_moving._steepness <> tid0 -> mario_actions_moving._steepness <> tid1 ->
    mario_actions_moving._lossFactor <> tid0 -> mario_actions_moving._lossFactor <> tid1 ->
    exec_stmt function_entry2 (globalenv lp) empty_env leA mA
      (Ssequence (Sset tid0 (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) sv_fid tfloat))
        (Ssequence (Sset tid1 e_tr)
          (Sassign (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) sv_fid tfloat)
            (Ebinop Oadd (Etempvar tid0 tfloat) (Ebinop Omul (Ebinop Omul (Etempvar mario_actions_moving._accel tfloat) (Etempvar mario_actions_moving._steepness tfloat) tfloat) (Etempvar tid1 tfloat) tfloat) tfloat)))) tA leB mB outA ->
    (forall leX v, eval_expr (globalenv lp) empty_env leX mA e_tr v -> exists s, v = Vsingle s /\ f32_fin s /\ (-1 <= f32_R s <= 1)%R) ->
    leB ! mario_actions_moving._m = Some (Vptr bm om) /\ leB ! mario_actions_moving._accel = Some (Vsingle accel) /\
    leB ! mario_actions_moving._steepness = Some (Vsingle st) /\ leB ! mario_actions_moving._lossFactor = Some (Vsingle loss) /\
    gSineTable_intact mB bsin /\
    exists dv : float32, f32_fin dv /\ (Rabs (f32_R dv) <= acc_cap)%R /\
      Mem.store Mfloat32 mA bm (Ptrofs.unsigned om + sv_ofs) (Vsingle (Float32.add sv0 dv)) = Some mB).
  { clear Hex Hex1 Hex2 Hex3 Hex4 Hfc;
    intros sv_fid sv_ofs sv0 e_tr tid0 tid1 leA mA tA leB mB outA Hcase Hsv0 HsinA HmA HaA HstA HlA N01 Nm0 Nm1 Na0 Na1 Nst0 Nst1 Nl0 Nl1 Hst Htr.
    assert (Hfo_sv : field_offset (globalenv lp) sv_fid (co_members cm) = OK (sv_ofs, Full)) by (destruct Hcase as [[-> ->] | [-> ->]]; assumption).
    destruct (exec_seq_inv Hst) as [(? & ? & ? & ? & _ & S0 & S1) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S0) as (v0 & Hv0 & _ & -> & -> & _).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_sv ltac:(destruct Hcase as [[? ?] | [? ?]]; lia) Hom HmA Hv0) as Hld0; rewrite Hsv0 in Hld0; injection Hld0 as <-.
    destruct (exec_seq_inv S1) as [(? & ? & ? & ? & _ & S1a & Ha) | [Hn S1a]]; [| destruct (exec_set_inv S1a) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S1a) as (v1 & Hv1 & _ & -> & -> & _); destruct (Htr _ _ Hv1) as (s & -> & Hfs & Hbs).
    destruct (exec_assign_inv Ha) as (ba & oa & bfa & va1 & va2 & Hla & Hra & Hca & Hasa & _ & -> & _).
    assert (Hm_B : (PTree.set tid1 (Vsingle s) (PTree.set tid0 (Vsingle sv0) leA)) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite !PTree.gso by assumption; exact HmA).
    destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_sv Hm_B Hla) as (-> & -> & ->).
    inv Hra; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar tid0 _) _ |- _ => inv H1; [rewrite PTree.gso, PTree.gss in * by assumption; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul (Ebinop Omul _ _ _) _ _) _ |- _ =>
        inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H2 : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
          inv H2; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
          lazymatch goal with H3 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._accel _) _ |- _ => inv H3; [rewrite !PTree.gso, HaA in * by assumption; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with H3 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._steepness _) _ |- _ => inv H3; [rewrite !PTree.gso, HstA in * by assumption; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
        lazymatch goal with H3 : eval_expr _ _ _ _ (Etempvar tid1 _) _ |- _ => inv H3; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
      lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_add_f32 in Hs; injection Hs as <- end.
    cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; injection Hca as <-.
    pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst1; rewrite hsp_ptrofs_add_small in Hst1 by (destruct Hcase as [[? ?] | [? ?]]; lia).
    destruct (hsp_f32_mul_unit_exact (Float32.mul accel st) s Hfdv_b Hfs ltac:(lra) Hbs) as [Hfp Hbp].
    repeat match goal with |- _ /\ _ => split end;
      [ exact Hm_B | reflexivity | reflexivity | exact HlA
      | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst1 | intros ? ? ->; exact (Hne_sin eq_refl)] | exact HsinA]
      | exists (Float32.mul (Float32.mul accel st) s); repeat match goal with |- _ /\ _ => split end; [exact Hfp | lra | exact Hst1] ]. }
  destruct (exec_seq_inv Hex4) as [(? & le5 & m5 & ? & _ & Hax & Hex5) | [Hn Hax]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hax]; reflexivity].
  destruct (Hadd_step mario_actions_moving._slideVelX 88 svx0 _ mario_actions_moving._t'35 mario_actions_moving._t'36
      _ _ _ _ _ _ (or_introl (conj eq_refl eq_refl)) Hsvx0 Hsin Hm_le4 Ha_le4 Hst_le4 Hl_le4
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Hax
      (fun leX v He => ltac:(eapply hsp_eval_sins_unit; [exact Hsym_sin | exact Hsin | | exact He]; left; reflexivity)))
    as (Hm_le5 & Ha_le5 & Hst_le5 & Hl_le5 & Hsin5 & dvx & Hfdvx & Hbdvx & Hst_ax).
  assert (Hsvx5 : Mem.load Mfloat32 m5 bm (Ptrofs.unsigned om + 88) = Some (Vsingle (Float32.add svx0 dvx))) by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_ax); reflexivity).
  assert (Hsvz5 : Mem.load Mfloat32 m5 bm (Ptrofs.unsigned om + 92) = Some (Vsingle svz0)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_ax); [exact Hsvz0 | right; cbn [size_chunk]; lia]).
  destruct (exec_seq_inv Hex5) as [(? & le6 & m6 & ? & _ & Haz & Hex6) | [Hn Haz]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Haz]; reflexivity].
  destruct (Hadd_step mario_actions_moving._slideVelZ 92 svz0 _ mario_actions_moving._t'33 mario_actions_moving._t'34
      _ _ _ _ _ _ (or_intror (conj eq_refl eq_refl)) Hsvz5 Hsin5 Hm_le5 Ha_le5 Hst_le5 Hl_le5
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity)
      ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Haz
      (fun leX v He => ltac:(eapply hsp_eval_coss_unit; [exact Hsym_sin | exact Hsin5 | | exact He]; left; reflexivity)))
    as (Hm_le6 & _ & _ & Hl_le6 & Hsin6 & dvz & Hfdvz & Hbdvz & Hst_az).
  assert (Hsvx6 : Mem.load Mfloat32 m6 bm (Ptrofs.unsigned om + 88) = Some (Vsingle (Float32.add svx0 dvx))) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_az); [exact Hsvx5 | right; cbn [size_chunk]; lia]).
  assert (Hsvz6 : Mem.load Mfloat32 m6 bm (Ptrofs.unsigned om + 92) = Some (Vsingle (Float32.add svz0 dvz))) by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_az); reflexivity).
  (* 7-8. `slideVelX *= lossFactor` and `slideVelZ *= lossFactor` *)
  assert (Hmul_step : forall sv_fid sv_ofs sv1 tid0 leA mA tA leB mB outA,
    (sv_fid = mario_actions_moving._slideVelX /\ sv_ofs = 88) \/
    (sv_fid = mario_actions_moving._slideVelZ /\ sv_ofs = 92) ->
    Mem.load Mfloat32 mA bm (Ptrofs.unsigned om + sv_ofs) = Some (Vsingle sv1) ->
    leA ! mario_actions_moving._m = Some (Vptr bm om) ->
    leA ! mario_actions_moving._lossFactor = Some (Vsingle loss) ->
    mario_actions_moving._m <> tid0 -> mario_actions_moving._lossFactor <> tid0 ->
    exec_stmt function_entry2 (globalenv lp) empty_env leA mA
      (Ssequence (Sset tid0 (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) sv_fid tfloat))
        (Sassign (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr))) (Tstruct mario_actions_moving._MarioState noattr)) sv_fid tfloat)
          (Ebinop Omul (Etempvar tid0 tfloat) (Etempvar mario_actions_moving._lossFactor tfloat) tfloat))) tA leB mB outA ->
    leB ! mario_actions_moving._m = Some (Vptr bm om) /\ leB ! mario_actions_moving._lossFactor = Some (Vsingle loss) /\
    Mem.store Mfloat32 mA bm (Ptrofs.unsigned om + sv_ofs) (Vsingle (Float32.mul sv1 loss)) = Some mB).
  { clear Hex Hex1 Hex2 Hex3 Hex4 Hex5 Hex6 Hfc;
    intros sv_fid sv_ofs sv1 tid0 leA mA tA leB mB outA Hcase Hsv1 HmA HlA Nm0 Nl0 Hst.
    assert (Hfo_sv : field_offset (globalenv lp) sv_fid (co_members cm) = OK (sv_ofs, Full)) by (destruct Hcase as [[-> ->] | [-> ->]]; assumption).
    destruct (exec_seq_inv Hst) as [(? & ? & ? & ? & _ & S0 & Ha) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S0) as (v0 & Hv0 & _ & -> & -> & _).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_sv ltac:(destruct Hcase as [[? ?] | [? ?]]; lia) Hom HmA Hv0) as Hld0; rewrite Hsv1 in Hld0; injection Hld0 as <-.
    destruct (exec_assign_inv Ha) as (ba & oa & bfa & va1 & va2 & Hla & Hra & Hca & Hasa & _ & -> & _).
    assert (Hm_B : (PTree.set tid0 (Vsingle sv1) leA) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by assumption; exact HmA).
    destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_sv Hm_B Hla) as (-> & -> & ->).
    inv Hra; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar tid0 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._lossFactor _) _ |- _ => inv H1; [rewrite PTree.gso, HlA in * by assumption; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end.
    cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; injection Hca as <-.
    pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst1; rewrite hsp_ptrofs_add_small in Hst1 by (destruct Hcase as [[? ?] | [? ?]]; lia).
    repeat match goal with |- _ /\ _ => split end; [exact Hm_B | rewrite PTree.gso by assumption; exact HlA | exact Hst1]. }
  destruct (exec_seq_inv Hex6) as [(? & le7 & m7 & ? & _ & Hmx & Hex7) | [Hn Hmx]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hmx]; reflexivity].
  destruct (Hmul_step mario_actions_moving._slideVelX 88 _ mario_actions_moving._t'32 _ _ _ _ _ _
      (or_introl (conj eq_refl eq_refl)) Hsvx6 Hm_le6 Hl_le6 ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Hmx)
    as (Hm_le7 & Hl_le7 & Hst_mx).
  assert (Hsvz7 : Mem.load Mfloat32 m7 bm (Ptrofs.unsigned om + 92) = Some (Vsingle (Float32.add svz0 dvz))) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_mx); [exact Hsvz6 | right; cbn [size_chunk]; lia]).
  destruct (exec_seq_inv Hex7) as [(? & le8 & m8 & ? & _ & Hmz & Hex8) | [Hn Hmz]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hmz]; reflexivity].
  destruct (Hmul_step mario_actions_moving._slideVelZ 92 _ mario_actions_moving._t'31 _ _ _ _ _ _
      (or_intror (conj eq_refl eq_refl)) Hsvz7 Hm_le7 Hl_le7 ltac:(apply Pos.eqb_neq; reflexivity) ltac:(apply Pos.eqb_neq; reflexivity) Hmz)
    as (Hm_le8 & _ & Hst_mz).
  set (vx' := Float32.mul (Float32.add svx0 dvx) loss).
  set (vz' := Float32.mul (Float32.add svz0 dvz) loss).
  assert (Hsvx8 : Mem.load Mfloat32 m8 bm (Ptrofs.unsigned om + 88) = Some (Vsingle vx'))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_mz), (Mem.load_store_same _ _ _ _ _ _ Hst_mx); [reflexivity | right; cbn [size_chunk]; lia]).
  assert (Hsvz8 : Mem.load Mfloat32 m8 bm (Ptrofs.unsigned om + 92) = Some (Vsingle vz'))
    by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_mz); reflexivity).
  assert (Hfl8 : Mem.load Mint32 m8 bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_mz), (Mem.load_store_other _ _ _ _ _ _ Hst_mx), (Mem.load_store_other _ _ _ _ _ _ Hst_az), (Mem.load_store_other _ _ _ _ _ _ Hst_ax); [exact Hfl | right; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia]).
  assert (Hft8 : Mem.load Mint16signed m8 bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_mz), (Mem.load_store_other _ _ _ _ _ _ Hst_mx), (Mem.load_store_other _ _ _ _ _ _ Hst_az), (Mem.load_store_other _ _ _ _ _ _ Hst_ax); [exact Hft | left; exact Hne_fl | left; exact Hne_fl | left; exact Hne_fl | left; exact Hne_fl]).
  assert (Hsin_st : forall ch mA ofs v mB,
    Mem.store ch mA bm ofs v = Some mB -> gSineTable_intact mA bsin -> gSineTable_intact mB bsin)
    by (intros ch mA ofs v mB Hst Hs; eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hs]).
  assert (Hsin8 : gSineTable_intact m8 bsin) by exact (Hsin_st _ _ _ _ _ Hst_mz (Hsin_st _ _ _ _ _ Hst_mx Hsin6)).
  (* Bound `vx'` and `vz'` via `f32_add_err_128_NE` + `f32_mul_err_128_NE` (same algebra as `sliding_step_bound_NE`!) *)
  assert (Hstep_b : forall sv dv, f32_fin sv -> f32_fin dv -> (Rabs (f32_R sv) <= sv_cap)%R -> (Rabs (f32_R dv) <= acc_cap)%R ->
    f32_fin (Float32.mul (Float32.add sv dv) loss) /\ (Rabs (f32_R (Float32.mul (Float32.add sv dv) loss)) <= out_cap)%R).
  { intros sv dv Hfsv Hfdv Hsvb Hdvb.
    destruct (f32_add_err_128_NE sv dv Hfsv Hfdv ltac:(pose proof (Rabs_triang (f32_R sv) (f32_R dv)); lra)) as [Hfa Hea].
    assert (Hfa_b : (Rabs (f32_R (Float32.add sv dv)) <= sv_cap + acc_cap + / 131072)%R)
      by (pose proof (Rabs_triang (f32_R (Float32.add sv dv) - (f32_R sv + f32_R dv)) (f32_R sv + f32_R dv)) as Ht1;
          replace (f32_R (Float32.add sv dv) - (f32_R sv + f32_R dv) + (f32_R sv + f32_R dv))%R with (f32_R (Float32.add sv dv)) in Ht1 by lra;
          pose proof (Rabs_triang (f32_R sv) (f32_R dv)); lra).
    assert (Hprod_b : (Rabs (f32_R (Float32.add sv dv) * f32_R loss) <= (sv_cap + acc_cap + / 131072) * loss_cap)%R)
      by (rewrite Rabs_mult; pose proof (Rabs_pos (f32_R (Float32.add sv dv))); pose proof (Rabs_pos (f32_R loss)); nra).
    destruct (f32_mul_err_128_NE (Float32.add sv dv) loss Hfa Hfloss ltac:(nra)) as [Hfm Hem].
    pose proof (Rabs_triang (f32_R (Float32.mul (Float32.add sv dv) loss) - f32_R (Float32.add sv dv) * f32_R loss) (f32_R (Float32.add sv dv) * f32_R loss)) as Ht2;
    replace (f32_R (Float32.mul (Float32.add sv dv) loss) - f32_R (Float32.add sv dv) * f32_R loss + f32_R (Float32.add sv dv) * f32_R loss)%R with (f32_R (Float32.mul (Float32.add sv dv) loss)) in Ht2 by lra;
    split; [exact Hfm | lra]. }
  destruct (Hstep_b svx0 dvx Hfsvx0 Hfdvx Hsvx_b Hbdvx) as [Hfvx Hbvx]; fold vx' in Hfvx, Hbvx.
  destruct (Hstep_b svz0 dvz Hfsvz0 Hfdvz Hsvz_b Hbdvz) as [Hfvz Hbvz]; fold vz' in Hfvz, Hbvz.
  (* 9. `slideYaw = atan2s(svZ, svX)`: `atan2s` readonly + store at `om + 56` disjoint! *)
  destruct (exec_seq_inv Hex8) as [(? & le9 & m9 & ? & _ & Hsy & Hex9) | [Hn Hsy]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsy]; reflexivity].
  assert (Hm9 : Mem.load Mfloat32 m9 bm (Ptrofs.unsigned om + 88) = Some (Vsingle vx') /\
                Mem.load Mfloat32 m9 bm (Ptrofs.unsigned om + 92) = Some (Vsingle vz') /\
                Mem.load Mint32 m9 bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) /\
                Mem.load Mint16signed m9 bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) /\
                gSineTable_intact m9 bsin /\
                le9 ! mario_actions_moving._m = Some (Vptr bm om)).
  { destruct (exec_seq_inv Hsy) as [(? & ? & ? & ? & _ & Hca & Ha0) | [Hn Hca]];
      [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hca]; reflexivity].
    destruct (exec_seq_inv Hca) as [(? & ? & ? & ? & _ & S0 & R1) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S0) as (v29 & _ & _ & -> & -> & _).
    destruct (exec_seq_inv R1) as [(? & ? & ? & ? & _ & S1 & Hc) | [Hn S1]]; [| destruct (exec_set_inv S1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S1) as (v30 & _ & _ & -> & -> & _).
    destruct (exec_call_inv Hc) as (? & ? & ? & vf & ? & fd & vr & _ & Ha & _ & Hff & _ & Hfc0 & -> & _).
    pose proof (ose_call_resolve_lp Hr_atan2s Ha Hff) as ->; pose proof (Hro_atan2s _ _ _ _ _ Hfc0) as ->.
    cbn [set_opttemp] in *; destruct (exec_assign_inv Ha0) as (ba & oa & bfa & va1 & va2 & Hla & _ & _ & Hasa & _ & -> & _).
    assert (Hm_9 : (PTree.set mario_actions_moving._t'3 vr (PTree.set mario_actions_moving._t'30 v30 (PTree.set mario_actions_moving._t'29 v29 le8))) ! mario_actions_moving._m = Some (Vptr bm om))
      by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le8).
    destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_sy Hm_9 Hla) as (-> & -> & ->).
    inv Hasa; cbn [typeof tshort access_mode Mem.storev] in *; try discriminate;
      lazymatch goal with E : By_value _ = By_value _ |- _ => inv E end.
    lazymatch goal with Hst_sy : Mem.store Mint16signed _ _ _ _ = Some _ |- _ => rewrite hsp_ptrofs_add_small in Hst_sy by lia;
      repeat match goal with |- _ /\ _ => split end;
        [ rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_sy); [exact Hsvx8 | right; cbn [size_chunk]; lia]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_sy); [exact Hsvz8 | right; cbn [size_chunk]; lia]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_sy); [exact Hfl8 | right; cbn [size_chunk]; lia]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_sy); [exact Hft8 | left; exact Hne_fl]
        | exact (Hsin_st _ _ _ _ _ Hst_sy Hsin8)
        | exact Hm_9 ] end. }
  destruct Hm9 as (Hsvx9 & Hsvz9 & Hfl9 & Hft9 & Hsin9 & Hm_le9).
  (* 10-12. Pure temp-only `facingDYaw` / `newFacingDYaw` blocks (ONE LINE via `stmt_pure_temps_except_sound`!) *)
  destruct (exec_seq_inv Hex9) as [(? & le10 & m10 & ? & _ & Hp1 & Hex10) | [Hn Hp1]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hp1]; reflexivity].
  destruct (stmt_pure_temps_except_sound _ _ _ _ mario_actions_moving._m _ _ _ _ _ Hp1 ltac:(reflexivity)) as (-> & _ & Hk10); rewrite Hm_le9 in Hk10.
  destruct (exec_seq_inv Hex10) as [(? & le11 & m11 & ? & _ & Hp2 & Hex11) | [Hn Hp2]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hp2]; reflexivity].
  destruct (stmt_pure_temps_except_sound _ _ _ _ mario_actions_moving._m _ _ _ _ _ Hp2 ltac:(reflexivity)) as (-> & _ & Hk11); rewrite Hk10 in Hk11.
  destruct (exec_seq_inv Hex11) as [(? & le12 & m12 & ? & _ & Hp3 & Hex12) | [Hn Hp3]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hp3]; reflexivity].
  destruct (stmt_pure_temps_except_sound _ _ _ _ mario_actions_moving._m _ _ _ _ _ Hp3 ltac:(reflexivity)) as (-> & _ & Hk12); rewrite Hk11 in Hk12.
  (* 13. `faceAngle[1] = slideYaw + newFacingDYaw` (store `Mint16signed` at `om + 46` — disjoint!) *)
  destruct (exec_seq_inv Hex12) as [(? & le13 & m13 & ? & _ & Hfa & Hex13) | [Hn Hfa]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hfa]; reflexivity].
  assert (Hm13 : Mem.load Mfloat32 m13 bm (Ptrofs.unsigned om + 88) = Some (Vsingle vx') /\
                 Mem.load Mfloat32 m13 bm (Ptrofs.unsigned om + 92) = Some (Vsingle vz') /\
                 Mem.load Mint32 m13 bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) /\
                 Mem.load Mint16signed m13 bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) /\
                 gSineTable_intact m13 bsin /\
                 le13 ! mario_actions_moving._m = Some (Vptr bm om)).
  { destruct (exec_seq_inv Hfa) as [(? & ? & ? & ? & _ & S0 & Ha0) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S0) as (v26 & _ & _ & -> & -> & _).
    destruct (exec_assign_inv Ha0) as (ba & oa & bfa & va1 & va2 & Hla & _ & _ & Hasa & _ & -> & _).
    assert (Hm_13 : (PTree.set mario_actions_moving._t'26 v26 le12) ! mario_actions_moving._m = Some (Vptr bm om))
      by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hk12).
    inv Hla; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
      inv He; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv H1;
        destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fa Hm_13 ltac:(eassumption)) as (-> & -> & ->);
        lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => hsp_inv_deref Hd end end;
      lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H2; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int Val.offset_ptr sizeof] in Hs;
        rewrite ?obj_ptr64_false in Hs; cbn in Hs; injection Hs as <- <- end end.
    inv Hasa; cbn [typeof tshort access_mode Mem.storev] in *; try discriminate;
      lazymatch goal with E : By_value _ = By_value _ |- _ => inv E end.
    assert (Hof46 : Ptrofs.unsigned (Ptrofs.add (Ptrofs.add om (Ptrofs.repr 44)) (Ptrofs.mul (Ptrofs.repr 2) (Ptrofs.of_ints (Int.repr 1)))) = Ptrofs.unsigned om + 46).
    { unfold Ptrofs.of_ints; rewrite Int.signed_repr by (destruct ose_int_bounds as (? & ? & ?); lia);
      rewrite Ptrofs.add_assoc; unfold Ptrofs.mul, Ptrofs.add;
      rewrite (Ptrofs.unsigned_repr 2), (Ptrofs.unsigned_repr 1), (Ptrofs.unsigned_repr (2 * 1)), (Ptrofs.unsigned_repr 44), (Ptrofs.unsigned_repr (44 + 2 * 1)) by (rewrite obj_ptrofs_max_unsigned; lia);
      apply Ptrofs.unsigned_repr; pose proof (Ptrofs.unsigned_range om); lia. }
    lazymatch goal with Hst_fa : Mem.store Mint16signed _ _ _ _ = Some _ |- _ => rewrite Hof46 in Hst_fa;
      repeat match goal with |- _ /\ _ => split end;
        [ rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fa); [exact Hsvx9 | right; cbn [size_chunk]; lia]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fa); [exact Hsvz9 | right; cbn [size_chunk]; lia]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fa); [exact Hfl9 | right; cbn [size_chunk]; lia]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fa); [exact Hft9 | left; exact Hne_fl]
        | exact (Hsin_st _ _ _ _ _ Hst_fa Hsin9)
        | exact Hm_13 ] end. }
  destruct Hm13 as (Hsvx13 & Hsvz13 & Hfl13 & Hft13 & Hsin13 & Hm_le13).
  (* 14-16. `vel[0] = slideVelX`, `vel[1] = 0.0f`, `vel[2] = slideVelZ` *)
  destruct (exec_seq_inv Hex13) as [(? & le14 & m14 & ? & _ & Hvx & Hex14) | [Hn Hvx]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hvx]; reflexivity].
  destruct (exec_seq_inv Hvx) as [(? & ? & ? & ? & _ & Sx0 & Hax0) | [Hn Sx0]]; [| destruct (exec_set_inv Sx0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Sx0) as (v25 & Hv25 & _ & -> & -> & _).
  pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svx ltac:(lia) Hom Hm_le13 Hv25) as Hld25; rewrite Hsvx13 in Hld25; injection Hld25 as <-.
  destruct (exec_assign_inv Hax0) as (bx & ox & bfx & vx1 & vx2 & Hlx & Hrx & Hcx & Hasx & _ & -> & _).
  assert (Hm_le14 : (PTree.set mario_actions_moving._t'25 (Vsingle vx') le13) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le13).
  destruct (hsp_eval_vel_lvalue _ _ _ _ _ _ _ 0 _ _ _ Hcm Hfo_vel ltac:(lia) Hm_le14 Hlx) as (-> & -> & ->).
  inv Hrx; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
  cbn [typeof] in Hcx; rewrite hsp_sem_cast_f32 in Hcx; injection Hcx as <-.
  pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasx) as Hst_vx; rewrite hsp_vel_ofs in Hst_vx by lia; replace (72 + 4 * 0) with 72 in Hst_vx by lia.
  destruct (exec_seq_inv Hex14) as [(? & le15 & m15 & ? & _ & Hvy & Hex15) | [Hn Hvy]];
    [| destruct (exec_assign_inv Hvy) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_assign_inv Hvy) as (by_ & oy & bfy & vy1 & vy2 & Hly & _ & _ & Hasy & _ & -> & _).
  destruct (hsp_eval_vel_lvalue _ _ _ _ _ _ _ 1 _ _ _ Hcm Hfo_vel ltac:(lia) Hm_le14 Hly) as (-> & -> & ->).
  pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasy) as Hst_vy; rewrite hsp_vel_ofs in Hst_vy by lia; replace (72 + 4 * 1) with 76 in Hst_vy by lia.
  destruct (exec_seq_inv Hex15) as [(? & le16 & m16 & ? & _ & Hvz & Hex16) | [Hn Hvz]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hvz]; reflexivity].
  destruct (exec_seq_inv Hvz) as [(? & ? & ? & ? & _ & Sz0 & Haz0) | [Hn Sz0]]; [| destruct (exec_set_inv Sz0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Sz0) as (v24 & Hv24 & _ & -> & -> & _).
  pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svz ltac:(lia) Hom Hm_le14 Hv24) as Hld24;
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_vy), (Mem.load_store_other _ _ _ _ _ _ Hst_vx), Hsvz13 in Hld24 by (right; cbn [size_chunk]; lia); injection Hld24 as <-.
  destruct (exec_assign_inv Haz0) as (bz & oz & bfz & vz1 & vz2 & Hlz & Hrz & Hcz & Hasz & _ & -> & _).
  assert (Hm_le16 : (PTree.set mario_actions_moving._t'24 (Vsingle vz') (PTree.set mario_actions_moving._t'25 (Vsingle vx') le13)) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le14).
  destruct (hsp_eval_vel_lvalue _ _ _ _ _ _ _ 2 _ _ _ Hcm Hfo_vel ltac:(lia) Hm_le16 Hlz) as (-> & -> & ->).
  inv Hrz; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
  cbn [typeof] in Hcz; rewrite hsp_sem_cast_f32 in Hcz; injection Hcz as <-.
  pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasz) as Hst_vz; rewrite hsp_vel_ofs in Hst_vz by lia; replace (72 + 4 * 2) with 80 in Hst_vz by lia.
  assert (Hvx16 : Mem.load Mfloat32 m16 bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx'))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_vz), (Mem.load_store_other _ _ _ _ _ _ Hst_vy), (Mem.load_store_same _ _ _ _ _ _ Hst_vx); [reflexivity | right; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia]).
  assert (Hvz16 : Mem.load Mfloat32 m16 bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz'))
    by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_vz); reflexivity).
  assert (Hsvx16 : Mem.load Mfloat32 m16 bm (Ptrofs.unsigned om + 88) = Some (Vsingle vx'))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_vz), (Mem.load_store_other _ _ _ _ _ _ Hst_vy), (Mem.load_store_other _ _ _ _ _ _ Hst_vx); [exact Hsvx13 | right; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia]).
  assert (Hsvz16 : Mem.load Mfloat32 m16 bm (Ptrofs.unsigned om + 92) = Some (Vsingle vz'))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_vz), (Mem.load_store_other _ _ _ _ _ _ Hst_vy), (Mem.load_store_other _ _ _ _ _ _ Hst_vx); [exact Hsvz13 | right; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia]).
  assert (Hfl16 : Mem.load Mint32 m16 bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_vz), (Mem.load_store_other _ _ _ _ _ _ Hst_vy), (Mem.load_store_other _ _ _ _ _ _ Hst_vx); [exact Hfl13 | right; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia | right; cbn [size_chunk]; lia]).
  assert (Hft16 : Mem.load Mint16signed m16 bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_vz), (Mem.load_store_other _ _ _ _ _ _ Hst_vy), (Mem.load_store_other _ _ _ _ _ _ Hst_vx); [exact Hft13 | left; exact Hne_fl | left; exact Hne_fl | left; exact Hne_fl]).
  assert (Hsin16 : gSineTable_intact m16 bsin) by exact (Hsin_st _ _ _ _ _ Hst_vz (Hsin_st _ _ _ _ _ Hst_vy (Hsin_st _ _ _ _ _ Hst_vx Hsin13))).
  (* 17-18. `mario_update_moving_sand(m)` & `mario_update_windy_ground(m)` — BOTH readonly! *)
  destruct (exec_seq_inv Hex16) as [(? & le17 & m17 & ? & _ & Hc_sand & Hex17) | [Hn Hc_sand]];
    [| destruct (exec_call_inv Hc_sand) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_call_inv Hc_sand) as (? & ? & ? & vf1 & ? & fd1 & vr1 & Hcf1 & Ha1 & Hargs1 & Hff1 & _ & Hfc1 & -> & _).
  cbn [typeof classify_fun] in Hcf1; inv Hcf1; pose proof (ose_call_resolve_lp Hr_msand Ha1 Hff1) as ->.
  inv Hargs1; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._m _) _ |- _ => inv H1; [rewrite Hm_le16 in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end;
    lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; injection Hc as <- end.
  pose proof (Hsand_ro m16 Hfl16 Hft16 _ _ _ Hfc1) as ->; cbn [set_opttemp] in *.
  destruct (exec_seq_inv Hex17) as [(? & le18 & m18 & ? & _ & Hc_wind & Hex18) | [Hn Hc_wind]];
    [| destruct (exec_call_inv Hc_wind) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_call_inv Hc_wind) as (? & ? & ? & vf2 & ? & fd2 & vr2 & Hcf2 & Ha2 & Hargs2 & Hff2 & _ & Hfc2 & -> & _).
  cbn [typeof classify_fun] in Hcf2; inv Hcf2; pose proof (ose_call_resolve_lp Hr_wind Ha2 Hff2) as ->.
  inv Hargs2; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._m _) _ |- _ => inv H1; [rewrite Hm_le16 in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end;
    lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; injection Hc as <- end.
  pose proof (Hwind_ro m16 Hfl16 Hft16 _ _ _ Hfc2) as ->; cbn [set_opttemp] in *.
  (* 19-21. `forwardVel = sqrtf(svX^2 + svZ^2)`, optional `> 100` rescale (`svX@88, svZ@92`), optional negate (`fv@84`):
            ALL strictly disjoint from `m->vel[0]@72` and `m->vel[2]@80`! *)
  destruct (exec_seq_inv Hex18) as [(? & le19 & m19 & ? & _ & Hfv_sq & Hex19) | [Hn Hfv_sq]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hfv_sq]; reflexivity].
  assert (Hm19 : Mem.load Mfloat32 m19 bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\
                 Mem.load Mfloat32 m19 bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz') /\
                 gSineTable_intact m19 bsin /\
                 le19 ! mario_actions_moving._m = Some (Vptr bm om)).
  { destruct (exec_seq_inv Hfv_sq) as [(? & ? & ? & ? & _ & Hsq & Ha_fv) | [Hn Hsq]];
      [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsq]; reflexivity].
    destruct (exec_seq_inv Hsq) as [(? & ? & ? & ? & _ & S0 & R1) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S0) as (v20 & Hv20 & _ & -> & -> & _).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svx ltac:(lia) Hom Hm_le16 Hv20) as Hld20; rewrite Hsvx16 in Hld20; injection Hld20 as <-.
    destruct (exec_seq_inv R1) as [(? & ? & ? & ? & _ & S1 & R2) | [Hn S1]]; [| destruct (exec_set_inv S1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S1) as (v21 & Hv21 & _ & -> & -> & _).
    assert (Hld21 : Mem.load Mfloat32 m16 bm (Ptrofs.unsigned om + 88) = Some v21)
      by (eapply hsp_eval_f32_field_read; [exact Hcm | exact Hfo_svx | lia | exact Hom | | exact Hv21]; rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le16);
      rewrite Hsvx16 in Hld21; injection Hld21 as <-.
    destruct (exec_seq_inv R2) as [(? & ? & ? & ? & _ & S2 & R3) | [Hn S2]]; [| destruct (exec_set_inv S2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S2) as (v22 & Hv22 & _ & -> & -> & _).
    assert (Hld22 : Mem.load Mfloat32 m16 bm (Ptrofs.unsigned om + 92) = Some v22)
      by (eapply hsp_eval_f32_field_read; [exact Hcm | exact Hfo_svz | lia | exact Hom | | exact Hv22]; repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le13);
      rewrite Hsvz16 in Hld22; injection Hld22 as <-.
    destruct (exec_seq_inv R3) as [(? & ? & ? & ? & _ & S3 & Hc) | [Hn S3]]; [| destruct (exec_set_inv S3) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S3) as (v23 & Hv23 & _ & -> & -> & _).
    assert (Hld23 : Mem.load Mfloat32 m16 bm (Ptrofs.unsigned om + 92) = Some v23)
      by (eapply hsp_eval_f32_field_read; [exact Hcm | exact Hfo_svz | lia | exact Hom | | exact Hv23]; repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le13);
      rewrite Hsvz16 in Hld23; injection Hld23 as <-.
    destruct (exec_call_inv Hc) as (? & ? & ? & vf & vargs & fd & vr & Hcf & Ha & Hargs & Hff & _ & Hfc_sq & -> & _).
    cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_sqrtf Ha Hff) as ->.
    inv Hargs; lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end.
    lazymatch goal with Hx : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
      inv Hx; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul (Etempvar mario_actions_moving._t'20 _) _ _) _ |- _ =>
        inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'20 _) _ |- _ => inv H2; [repeat (rewrite PTree.gso in * by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'21 _) _ |- _ => inv H2; [repeat (rewrite PTree.gso in * by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
      lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul (Etempvar mario_actions_moving._t'22 _) _ _) _ |- _ =>
        inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'22 _) _ |- _ => inv H2; [repeat (rewrite PTree.gso in * by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'23 _) _ |- _ => inv H2; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; injection Hs as <- end end;
      lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_add_f32 in Hs; injection Hs as <- end end.
    lazymatch goal with Hc0 : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc0; rewrite hsp_sem_cast_f32 in Hc0; injection Hc0 as <- end.
    inv Hfc_sq.
    destruct (hsp_f32_sq_sum_fin_nonneg vx' vz' Hfvx Hfvz ltac:(lra) ltac:(lra)) as [Hfsq [Hnn _]].
    destruct (op_sqrtf_eval_fin_nonneg (globalenv lp) b_save bm b_pool _ _ m16 _ _ _ Habi ltac:(eassumption) Hfsq Hnn) as (-> & -> & _).
    destruct (exec_assign_inv Ha_fv) as (ba & oa & bfa & va1 & va2 & Hla & _ & _ & Hasa & _ & -> & _); cbn [set_opttemp] in *.
    assert (Hm_19 : (PTree.set mario_actions_moving._t'12 vr (PTree.set mario_actions_moving._t'23 (Vsingle vz') (PTree.set mario_actions_moving._t'22 (Vsingle vz') (PTree.set mario_actions_moving._t'21 (Vsingle vx') (PTree.set mario_actions_moving._t'20 (Vsingle vx') (PTree.set mario_actions_moving._t'24 (Vsingle vz') (PTree.set mario_actions_moving._t'25 (Vsingle vx') le13))))))) ! mario_actions_moving._m = Some (Vptr bm om))
      by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le13).
    destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm_19 Hla) as (-> & -> & ->).
    pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst_fv; rewrite hsp_ptrofs_add_small in Hst_fv by lia.
    repeat match goal with |- _ /\ _ => split end;
      [ rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fv); [exact Hvx16 | right; cbn [size_chunk]; lia]
      | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fv); [exact Hvz16 | right; cbn [size_chunk]; lia]
      | exact (Hsin_st _ _ _ _ _ Hst_fv Hsin16)
      | exact Hm_19 ]. }
  destruct Hm19 as (Hvx19 & Hvz19 & Hsin19 & Hm_le19).
  destruct (exec_seq_inv Hex19) as [(? & le20 & m20 & ? & _ & Hcap100 & Hneg_fv) | [Hn Hcap100]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hcap100]; reflexivity].
  assert (Hm20 : Mem.load Mfloat32 m20 bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\
                 Mem.load Mfloat32 m20 bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz') /\
                 gSineTable_intact m20 bsin /\
                 le20 ! mario_actions_moving._m = Some (Vptr bm om)).
  { destruct (exec_seq_inv Hcap100) as [(? & ? & ? & ? & _ & S0 & Hif) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S0) as (v15 & _ & _ & -> & -> & _).
    destruct (exec_if_inv Hif) as (? & bc & _ & _ & Hbr); destruct bc.
    - destruct (exec_seq_inv Hbr) as [(? & le20a & m20a & ? & _ & Hrx & Hrz) | [Hn Hrx]];
        [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hrx]; reflexivity].
      assert (H20a : Mem.load Mfloat32 m20a bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\
                     Mem.load Mfloat32 m20a bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz') /\
                     gSineTable_intact m20a bsin /\
                     le20a ! mario_actions_moving._m = Some (Vptr bm om)).
      { destruct (exec_seq_inv Hrx) as [(? & ? & ? & ? & _ & Sa & R1) | [Hn Sa]]; [| destruct (exec_set_inv Sa) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
        destruct (exec_set_inv Sa) as (v18 & _ & _ & -> & -> & _).
        destruct (exec_seq_inv R1) as [(? & ? & ? & ? & _ & Sb & Ha0) | [Hn Sb]]; [| destruct (exec_set_inv Sb) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
        destruct (exec_set_inv Sb) as (v19 & _ & _ & -> & -> & _).
        destruct (exec_assign_inv Ha0) as (ba & oa & bfa & va1 & va2 & Hla & _ & _ & Hasa & _ & -> & _).
        assert (Hm_a : (PTree.set mario_actions_moving._t'19 v19 (PTree.set mario_actions_moving._t'18 v18 (PTree.set mario_actions_moving._t'15 v15 le19))) ! mario_actions_moving._m = Some (Vptr bm om))
          by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le19).
        destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svx Hm_a Hla) as (-> & -> & ->).
        pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst1; rewrite hsp_ptrofs_add_small in Hst1 by lia.
        repeat match goal with |- _ /\ _ => split end;
          [ rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Hvx19 | right; cbn [size_chunk]; lia]
          | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Hvz19 | right; cbn [size_chunk]; lia]
          | exact (Hsin_st _ _ _ _ _ Hst1 Hsin19)
          | exact Hm_a ]. }
      destruct H20a as (Hvx_a & Hvz_a & Hsin_a & Hm_a).
      destruct (exec_seq_inv Hrz) as [(? & ? & ? & ? & _ & Sa & R1) | [Hn Sa]]; [| destruct (exec_set_inv Sa) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
      destruct (exec_set_inv Sa) as (v16 & _ & _ & -> & -> & _).
      destruct (exec_seq_inv R1) as [(? & ? & ? & ? & _ & Sb & Ha0) | [Hn Sb]]; [| destruct (exec_set_inv Sb) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
      destruct (exec_set_inv Sb) as (v17 & _ & _ & -> & -> & _).
      destruct (exec_assign_inv Ha0) as (ba & oa & bfa & va1 & va2 & Hla & _ & _ & Hasa & _ & -> & _).
      assert (Hm_b : (PTree.set mario_actions_moving._t'17 v17 (PTree.set mario_actions_moving._t'16 v16 le20a)) ! mario_actions_moving._m = Some (Vptr bm om))
        by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_a).
      destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svz Hm_b Hla) as (-> & -> & ->).
      pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst2; rewrite hsp_ptrofs_add_small in Hst2 by lia.
      repeat match goal with |- _ /\ _ => split end;
        [ rewrite (Mem.load_store_other _ _ _ _ _ _ Hst2); [exact Hvx_a | right; cbn [size_chunk]; lia]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst2); [exact Hvz_a | right; cbn [size_chunk]; lia]
        | exact (Hsin_st _ _ _ _ _ Hst2 Hsin_a)
        | exact Hm_b ].
    - destruct (exec_skip_inv Hbr) as (_ & -> & -> & _).
      repeat match goal with |- _ /\ _ => split end; [exact Hvx19 | exact Hvz19 | exact Hsin19 | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le19]. }
  destruct Hm20 as (Hvx20 & Hvz20 & Hsin20 & Hm_le20).
  (* 21. Optional `m->forwardVel *= -1.0f` (`om + 84` — disjoint from `72, 80`!) *)
  destruct (exec_seq_inv Hneg_fv) as [(? & le21 & m21 & ? & _ & Hp4 & Hif_neg) | [Hn Hp4]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hp4]; reflexivity].
  destruct (stmt_pure_temps_except_sound _ _ _ _ mario_actions_moving._m _ _ _ _ _ Hp4 ltac:(reflexivity)) as (-> & _ & Hk21); rewrite Hm_le20 in Hk21.
  destruct (exec_if_inv Hif_neg) as (? & bn & _ & _ & Hbr_n); destruct bn.
  - destruct (exec_seq_inv Hbr_n) as [(? & ? & ? & ? & _ & S0 & Ha0) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S0) as (v14 & _ & _ & -> & -> & _).
    destruct (exec_assign_inv Ha0) as (ba & oa & bfa & va1 & va2 & Hla & _ & _ & Hasa & _ & -> & _).
    assert (Hm_21 : (PTree.set mario_actions_moving._t'14 v14 le21) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hk21).
    destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm_21 Hla) as (-> & -> & ->).
    pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst_fn; rewrite hsp_ptrofs_add_small in Hst_fn by lia.
    split; [exact (Hsin_st _ _ _ _ _ Hst_fn Hsin20) |].
    exists vx', vz'; repeat match goal with |- _ /\ _ => split end;
      try assumption; try lra;
      [ rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fn); [exact Hvx20 | right; cbn [size_chunk]; lia]
      | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fn); [exact Hvz20 | right; cbn [size_chunk]; lia] ].
  - destruct (exec_skip_inv Hbr_n) as (_ & -> & -> & _).
    split; [exact Hsin20 |].
    exists vx', vz'; repeat match goal with |- _ /\ _ => split end; try assumption; lra.
Qed.

(** Concrete specialization directly citing `OpHSpeedCeiling120.sliding_default_and_vslip_lt_120`! *)
Corollary op_update_sliding_angle_eval_funcall :
  forall lp m b_save bm om b_pool bf ofl bsin ftype svx0 svz0 accel loss nx nz t m' vres,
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
    f32_fin nx -> f32_fin nz -> (f32_R nx * f32_R nx + f32_R nz * f32_R nz <= 9999 / 10000)%R ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 88) = Some (Vsingle svx0) ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 92) = Some (Vsingle svz0) ->
    f32_fin svx0 -> f32_fin svz0 ->
    (Rabs (f32_R svx0) <= 100)%R -> (Rabs (f32_R svz0) <= 100)%R ->
    f32_fin accel -> (0 <= f32_R accel <= 10)%R ->
    f32_fin loss -> (0 <= Rabs (f32_R loss) <= 10002 / 10000)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_moving.f_update_sliding_angle)
      [Vptr bm om; Vsingle accel; Vsingle loss] t m' vres ->
    exists vx' vz' : float32,
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz') /\
      f32_fin vx' /\ (Rabs (f32_R vx') <= 11012 / 100)%R /\ (Rabs (f32_R vx') < 120)%R /\
      f32_fin vz' /\ (Rabs (f32_R vz') <= 11012 / 100)%R /\ (Rabs (f32_R vz') < 120)%R.
Proof.
  intros lp m b_save bm om b_pool bf ofl bsin ftype svx0 svz0 accel loss nx nz t m' vres
    Hcore Habi Hsym Hnes Hnef Hom Hofl Hsin Hfl Hft Hnsw Hnx Hnz Hfnx Hfnz Hnle Hsvx Hsvz Hfsvx Hfsvz Hxb Hzb Hfa Har Hfls Hlr Hfc.
  destruct sliding_default_and_vslip_lt_120 as (_ & Hvslip & _).
  exact (proj2 (op_update_sliding_angle_eval_funcall_gen lp m b_save bm om b_pool bf ofl bsin ftype svx0 svz0 accel loss nx nz
    100%R 10%R (10002 / 10000)%R (11012 / 100)%R t m' vres
    Hcore Habi Hsym Hnes Hnef Hom Hofl Hsin Hfl Hft Hnsw Hnx Hnz Hfnx Hfnz Hnle
    Hsvx Hsvz Hfsvx Hfsvz Hxb Hzb ltac:(lra) Hfa Har ltac:(lra) Hfls Hlr ltac:(lra) ltac:(lra) ltac:(lra) Hfc)).
Qed.

(* OpCoreHelpersB3.v -- 70-TU Contract `[4/8]` for `update_walking_speed` (`|fv0| <= 340`:
   positive `fv0 > 0 -> -2 <= fv2 <= 48`, negative HSW `fv0 <= 0 -> fv0 + 1.1 - /16384 <= fv2 <= 1.101`,
   exact `apply_slope_accel` delta, circular `gSineTable` Pythagoras, `Mem.unchanged_on` preserving
   `pos`/`action`/`floor`/`area`; ALL pure pre-state hyps, 0 `eval_funcall` hyps).
   NO `JRBTopAssembly`. 0 `Admitted`, 0 custom axioms, <= 250L. *)
From Coq Require Import Bool ZArith Reals List String Lia Lra Psatz PArith.BinPos. Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Generic_fmt Core.FLT Core.Round_pred Core.Round_NE IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario mario_actions_moving math_util.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpOutsideSaveCore OpGSineTable OpHSpeedCeiling120 OpClightHSpeedCore OpClightHSpeedHelpers OpClightHSpeedAirSwim OpClightHSpeedAirCommon OpClightHSpeedSlope OpClightHSpeedSlideHelpers OpTopTrueSpeedInvA OpCoreHelpersA OpCoreHelpersB0 OpCoreHelpersB OpCoreHelpersB1.
Local Open Scope Z_scope.
Local Opaque jrb_linked_core jrb_linked_full_70 mario.prog mario_actions_moving.prog math_util.prog prog_comp_env.
Local Notation f32_R x := (Binary.B2R 24 128 x). Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

Local Lemma hsp_f32_11_sharp :
  f32_fin (Float32.of_bits (Int.repr 1066192077)) /\
  (11 / 10 <= f32_R (Float32.of_bits (Int.repr 1066192077)) <= 1100001 / 1000000)%R.
Proof. Local Transparent Float32.of_bits. repeat match goal with |- _ /\ _ => split end; vm_compute; try reflexivity; lra. Local Opaque Float32.of_bits. Qed.
Local Lemma hsp_f32_div_43_unit : forall fv0 : float32,
  f32_fin fv0 -> (0 < f32_R fv0 <= 32)%R ->
  f32_fin (Float32.div fv0 (Float32.of_bits (Int.repr 1110179840))) /\
  (0 <= f32_R (Float32.div fv0 (Float32.of_bits (Int.repr 1110179840))) <= 1)%R.
Proof.
  Local Transparent Float32.div.
  intros fv0 Hffv0 Hrg; destruct hsp_f32_consts as (_&_& [Hf1 Hv1] & _); destruct hsp_walk_f32_consts as (_&_&_&_& [_ Hv43] & _);
  pose proof (@Binary.Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE fv0 (Float32.of_bits (Int.repr 1110179840)) ltac:(rewrite Hv43; lra)) as Hbd;
  set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R fv0 / f32_R (Float32.of_bits (Int.repr 1110179840)))%R) in Hbd;
  assert (Hr : (0 <= r <= 1)%R) by (unfold r; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); rewrite Hv43; assert (Hv : Generic_fmt.Valid_exp (FLT_exp (-149) 24)) by (apply FLT_exp_valid; red; lia); assert (Hrn : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)) by (simpl; apply valid_rnd_N); split; [rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ 0%R (generic_format_0 _ _)); apply Generic_fmt.round_le; try assumption; lra | rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ 1%R (proj1 (hsp_f32_exact_const _ _ (conj Hf1 Hv1)))); apply Generic_fmt.round_le; try assumption; lra]);
  assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; unfold Rabs; destruct (Rcase_abs r); lra);
  rewrite Hlt in Hbd; destruct Hbd as (Hb2r & Hfin & _); rewrite Hffv0 in Hfin; split; [exact Hfin | assert (Heq : f32_R (Float32.div fv0 (Float32.of_bits (Int.repr 1110179840))) = r) by exact Hb2r; rewrite Heq; exact Hr].
  Local Opaque Float32.div.
Qed.
Theorem op_70_update_walking_speed_contract :
  forall lp m b_save bm om b_pool ba oa tt bf ofl bsin ftype fv0 im qd nx ny nz S_ub t m' vres,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin -> bsin <> bm -> bf <> bm -> ba <> bm ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned -> Ptrofs.unsigned oa + 256 <= Ptrofs.max_unsigned -> Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned ->
    gSineTable_intact m bsin ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 144) = Some (Vptr ba oa) ->
    Mem.load Mint16unsigned m ba (Ptrofs.unsigned oa + 2) = Some (Vint tt) ->
    Int.eq (Int.and tt (Int.repr 7)) (Int.repr 6) = false ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) ->
    jrb_floor_no_sand_wind ftype -> jrb_floor_not_slippery ftype ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 28) = Some (Vsingle nx) ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 32) = Some (Vsingle ny) ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 36) = Some (Vsingle nz) ->
    f32_fin nx -> f32_fin ny -> f32_fin nz -> (0 <= S_ub <= 10001 / 10000)%R ->
    (f32_R nx * f32_R nx + f32_R nz * f32_R nz + / 2097152 <= S_ub * S_ub)%R ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 32) = Some (Vsingle im) -> f32_fin im -> (0 <= f32_R im <= 32)%R ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 192) = Some (Vsingle qd) -> f32_fin qd -> (f32_R qd <= 10)%R ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv0) -> f32_fin fv0 -> (Rabs (f32_R fv0) <= 340)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_moving.f_update_walking_speed) [Vptr bm om] t m' vres ->
    Mem.unchanged_on (fun b o => b <> bm \/ (o < Ptrofs.unsigned om + 46 \/ Ptrofs.unsigned om + 48 <= o) /\ (o < Ptrofs.unsigned om + 56 \/ Ptrofs.unsigned om + 58 <= o) /\ (o < Ptrofs.unsigned om + 72 \/ Ptrofs.unsigned om + 96 <= o)) m m' /\
    exists fv2 fv' vx' vz' : float32,
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv') /\ Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz') /\ Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 88) = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 92) = Some (Vsingle vz') /\
      f32_fin fv2 /\ f32_fin fv' /\
      ((0 < f32_R fv0)%R -> (-2 <= f32_R fv2 <= 48)%R) /\
      ((f32_R fv0 <= 0)%R -> (f32_R fv0 + 11 / 10 - / 16384 <= f32_R fv2 <= 1101 / 1000)%R) /\
      ((966 / 1000 <= f32_R ny)%R -> fv' = fv2) /\
      (Rabs (f32_R fv' - f32_R fv2) <= (1700001 / 1000000) * (S_ub + / 131072) + / 8192)%R /\
      f32_fin vx' /\ f32_fin vz' /\ (Rabs (f32_R vx') <= Rabs (f32_R fv'))%R /\ (Rabs (f32_R vz') <= Rabs (f32_R fv'))%R /\
      (f32_R vx' * f32_R vx' + f32_R vz' * f32_R vz' <= (10001 / 10000) * (f32_R fv' * f32_R fv') + (1 / 64) * Rabs (f32_R fv') + 1 / 1024)%R.
Proof.
  intros lp m b_save bm om b_pool ba oa tt bf ofl bsin ftype fv0 im qd nx ny nz S_ub t m' vres
    H70 Habi Hsym Hne_sin Hne_fl Hne_a Hom Hoa Hofl Hsin Harea Htt Htt_ne Hfl Hft Hnsw Hns Hnx Hny Hnz Hfnx Hfny Hfnz Hsub Hn_ub Him Hfim Him_rg Hqd Hfqd Hqd10 Hfv0 Hffv0 Hfv0_rg Hfc.
  destruct (jrb_70_has_ms_hspeed_cenv lp H70) as (cm & _ & _ & Hcm & _&_&_& Hfo_im &_& Hfo_fa &_& Hfo_fv &_&_&_& Hfo_qd & _).
  destruct (jrb_70_resolves_hspeed_fns lp H70) as (_& Hr_asa &_&_&_&_&_&_&_& Hr_as32 & _).
  destruct (op_70_hspeed_helpers_readonly lp H70) as (Hro_as32 & _).
  destruct hsp_f32_consts as ([Hf0 Hv0] &_& [Hf1 Hv1] &_&_& [Hf10 Hv10] &_&_& [Hf32 Hv32] & [Hf48 Hv48] & _).
  destruct hsp_walk_f32_consts as (_&_&_&_& [_ Hv43] & [Hf24 Hv24]); destruct hsp_f32_11_sharp as [Hf11 H11].
  destruct (eval_funcall_no_vars_ret _ _ mario_actions_moving.f_update_walking_speed _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex & _); cbn in Hbp; inv Hbp;
    cbn [fn_body mario_actions_moving.f_update_walking_speed] in Hex; match type of Hex with exec_stmt _ _ _ ?LE _ _ _ _ _ _ => set (le0 := LE) in Hex end.
  assert (Hle0_m : le0 ! mario_actions_moving._m = Some (Vptr bm om)) by reflexivity.
  (* 1. `maxTargetSpeed in {24, 32}` *)
  destruct (exec_seq_inv Hex) as [(?&le1&m1&?& _ & Hmts & Hex1) | [Hn Hmts]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hmts]; reflexivity].
  assert (Hm1 : exists mts : float32, m1 = m /\ f32_fin mts /\ (0 <= f32_R mts <= 32)%R /\ le1 ! mario_actions_moving._m = Some (Vptr bm om) /\ le1 ! mario_actions_moving._maxTargetSpeed = Some (Vsingle mts)).
  { destruct (exec_seq_inv Hmts) as [(?&le1a&m1a&?& _ & Hchk & Hif1) | [Hn Hchk]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hchk]; reflexivity];
    assert (H1a : m1a = m /\ le1a ! mario_actions_moving._m = Some (Vptr bm om)) by (destruct (exec_seq_inv Hchk) as [(?&?&?&?& _ & S0 & Hif0) | [Hn S0]]; [destruct (exec_set_inv S0) as (?&_&_&->&->&_); destruct (exec_if_inv Hif0) as (?&[]&_&_&Hb0); [destruct (exec_seq_inv Hb0) as [(?&?&?&?& _ & S1 & R1) | [Hn S1]]; [destruct (exec_set_inv S1) as (?&_&_&->&->&_); destruct (exec_seq_inv R1) as [(?&?&?&?& _ & S2 & S3) | [Hn S2]]; [destruct (exec_set_inv S2) as (?&_&_&->&->&_); destruct (exec_set_inv S3) as (?&_&_&->&->&_); split; [reflexivity | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hle0_m] | destruct (exec_set_inv S2) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))] | destruct (exec_set_inv S1) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))] | destruct (exec_set_inv Hb0) as (?&_&_&->&->&_); split; [reflexivity | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hle0_m]] | destruct (exec_set_inv S0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]);
    destruct H1a as (-> & Hm_1a); destruct (exec_if_inv Hif1) as (?&[]&_&_&Hb1);
    (destruct (exec_set_inv Hb1) as (vm & Hvm & _ & -> & -> & _); inv Hvm; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end]);
    [exists (Float32.of_bits (Int.repr 1103101952)) | exists (Float32.of_bits (Int.repr 1107296256))];
    (repeat match goal with |- _ /\ _ => split end; [reflexivity | assumption | lra | lra | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_1a | apply PTree.gss]). }
  destruct Hm1 as (mts & -> & Hfmts & Hmts_rg & Hm_le1 & Hmts_le1).
  (* 2. `targetSpeed = min(im, mts)` *)
  destruct (exec_seq_inv Hex1) as [(?&le2&m2&?& _ & Hts & Hex2) | [Hn Hts]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hts]; reflexivity].
  assert (Hm2 : exists ts : float32, m2 = m /\ f32_fin ts /\ (0 <= f32_R ts <= 32)%R /\ le2 ! mario_actions_moving._m = Some (Vptr bm om) /\ le2 ! mario_actions_moving._targetSpeed = Some (Vsingle ts)).
  { destruct (exec_seq_inv Hts) as [(?&?&?&?& _ & Hts1 & Hts2) | [Hn Hts1]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hts1]; reflexivity];
    destruct (exec_seq_inv Hts1) as [(?&?&?&?& _ & S0 & Hif0) | [Hn S0]]; [| destruct (exec_set_inv S0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S0) as (v18&_&_&->&->&_);
    destruct (exec_if_inv Hif0) as (?&[]&_&_&Hb0);
    [destruct (exec_seq_inv Hb0) as [(?&?&?&?& _ & S1 & S2) | [Hn S1]]; [| destruct (exec_set_inv S1) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S1) as (vim & Hvim & _ & -> & -> & _);
     assert (Hm_s0 : (PTree.set mario_actions_moving._t'18 v18 le1) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le1);
     pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_im ltac:(lia) Hom Hm_s0 Hvim) as Eim; rewrite Him in Eim; inv Eim;
     destruct (exec_set_inv S2) as (v2 & Hv2 & _ & -> & -> & _); inv Hv2; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'19 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc; rewrite hsp_sem_cast_f32 in Hc; inv Hc end;
     destruct (exec_set_inv Hts2) as (vts & Hvts & _ & -> & -> & _); inv Hvts; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
     exists im; repeat match goal with |- _ /\ _ => split end; [reflexivity | exact Hfim | lra | lra | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le1 | reflexivity]
    |destruct (exec_set_inv Hb0) as (v2 & Hv2 & _ & -> & -> & _); inv Hv2; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._maxTargetSpeed _) _ |- _ => inv H1; [rewrite PTree.gso, Hmts_le1 in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc; rewrite hsp_sem_cast_f32 in Hc; inv Hc end;
     destruct (exec_set_inv Hts2) as (vts & Hvts & _ & -> & -> & _); inv Hvts; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
     exists mts; repeat match goal with |- _ /\ _ => split end; [reflexivity | exact Hfmts | lra | lra | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le1 | reflexivity]]. }
  destruct Hm2 as (ts & -> & Hfts & Hts_rg & Hm_le2 & Hts_le2).
  (* 3. Quicksand check (`qd <= 10` -> skipped) *)
  destruct (exec_seq_inv Hex2) as [(?&le3&m3&?& _ & Hqchk & Hex3) | [Hn Hqchk]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hqchk]; reflexivity].
  assert (Hm3 : m3 = m /\ le3 ! mario_actions_moving._m = Some (Vptr bm om) /\ le3 ! mario_actions_moving._targetSpeed = Some (Vsingle ts)).
  { destruct (exec_seq_inv Hqchk) as [(?&?&?&?& _ & S0 & Hif0) | [Hn S0]]; [| destruct (exec_set_inv S0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S0) as (vq & Hvq & _ & -> & -> & _);
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_qd ltac:(lia) Hom Hm_le2 Hvq) as Eqd; rewrite Hqd in Eqd; inv Eqd;
    destruct (exec_if_inv Hif0) as (?&bc&Hec&Hbc&Hbr); inv Hec; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'16 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hs : sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite (hsp_sem_cmp_f32 _ Ogt Cgt) in Hs by auto; inv Hs end;
    assert (Hq_f : Float32.cmp Cgt qd (Float32.of_bits (Int.repr 1092616192)) = false) by (destruct (Float32.cmp Cgt qd _) eqn:Ec; [pose proof (proj1 (f32_cmp_iff_R Cgt qd _ Hfqd Hf10) Ec); lra | reflexivity]);
    rewrite Hq_f in Hbc; unfold bool_val, classify_bool, Val.of_bool in Hbc; cbn in Hbc; inv Hbc; destruct (exec_skip_inv Hbr) as (_&->&->&_);
    repeat match goal with |- _ /\ _ => split end; [reflexivity | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le2 | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hts_le2]. }
  destruct Hm3 as (-> & Hm_le3 & Hts_le3).
  (* 4. 3-way `forwardVel` update (`|fv0| <= 340`) *)
  destruct (exec_seq_inv Hex3) as [(?&le4&m4&?& _ & Hfv_u & Hex4) | [Hn Hfv_u]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hfv_u]; reflexivity].
  assert (Hm4 : Mem.unchanged_on (fun b o => b <> bm \/ o < Ptrofs.unsigned om + 84 \/ Ptrofs.unsigned om + 88 <= o) m m4 /\
    le4 ! mario_actions_moving._m = Some (Vptr bm om) /\ exists fv1 : float32, Mem.load Mfloat32 m4 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv1) /\ f32_fin fv1 /\
    ((0 < f32_R fv0)%R -> (-2 <= f32_R fv1)%R) /\ ((f32_R fv0 <= 0)%R -> (f32_R fv0 + 11 / 10 - / 16384 <= f32_R fv1 <= 1101 / 1000)%R)).
  { destruct (exec_seq_inv Hfv_u) as [(?&?&?&?& _ & S0 & Hif0) | [Hn S0]]; [| destruct (exec_set_inv S0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S0) as (v8 & Hv8 & _ & -> & -> & _);
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_le3 Hv8) as E8; rewrite Hfv0 in E8; inv E8;
    destruct (exec_if_inv Hif0) as (?&b0&Hec0&Hbc0&Hbr0); inv Hec0; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'8 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hs : sem_binary_operation _ Ole _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite (hsp_sem_cmp_f32 _ Ole Cle) in Hs by auto; inv Hs end;
    assert (Hb0 : Float32.cmp Cle fv0 (Float32.of_bits (Int.repr 0)) = b0) by (unfold bool_val, classify_bool, Val.of_bool in Hbc0; cbn in Hbc0; destruct (Float32.cmp Cle fv0 _); cbn in Hbc0; inv Hbc0; reflexivity); destruct b0.
    - pose proof (proj1 (f32_cmp_iff_R Cle fv0 _ Hffv0 Hf0) Hb0) as Hle0; rewrite Hv0 in Hle0; destruct (Rabs_le_inv _ _ Hfv0_rg).
      destruct (exec_seq_inv Hbr0) as [(?&?&?&?& _ & S1 & Ha1) | [Hn S1]]; [| destruct (exec_set_inv S1) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S1) as (v15 & Hv15 & _ & -> & -> & _);
      assert (Hm_4a : (PTree.set mario_actions_moving._t'8 (Vsingle fv0) le3) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le3);
      pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_4a Hv15) as E15; rewrite Hfv0 in E15; inv E15;
      destruct (exec_assign_inv Ha1) as (?&?&?&?&?& Hla & Hra & Hca & Hasa & _ & -> & _); assert (Hm_4b : (PTree.set mario_actions_moving._t'15 (Vsingle fv0) (PTree.set mario_actions_moving._t'8 (Vsingle fv0) le3)) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_4a);
      destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm_4b Hla) as (-> & -> & ->);
      inv Hra; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'15 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_add_f32 in Hs; inv Hs end;
      cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; inv Hca; pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst1; rewrite hsp_ptrofs_add_small in Hst1 by lia;
      destruct (hsp_f32_add_err_512 fv0 _ Hffv0 Hf11 ltac:(apply Rabs_le; lra)) as [Hfa Hea]; destruct (Rabs_le_inv _ _ Hea);
      repeat match goal with |- _ /\ _ => split end; [eapply Mem.store_unchanged_on; [exact Hst1 | intros i Hi [Hne | [Hlo | Hhi]]; [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]] | exact Hm_4b | exists (Float32.add fv0 (Float32.of_bits (Int.repr 1066192077))); repeat match goal with |- _ /\ _ => split end; [rewrite (Mem.load_store_same _ _ _ _ _ _ Hst1); reflexivity | exact Hfa | intros; lra | intros; lra]].
    - assert (Hgt0 : (0 < f32_R fv0)%R) by (destruct (Rlt_le_dec 0 (f32_R fv0)); [exact r | pose proof (proj2 (f32_cmp_iff_R Cle fv0 _ Hffv0 Hf0) ltac:(lra)); rewrite Hb0 in *; discriminate]); destruct (Rabs_le_inv _ _ Hfv0_rg).
      destruct (exec_seq_inv Hbr0) as [(?&?&?&?& _ & S1 & Hif1) | [Hn S1]]; [| destruct (exec_set_inv S1) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S1) as (v9 & Hv9 & _ & -> & -> & _);
      assert (Hm_4a : (PTree.set mario_actions_moving._t'8 (Vsingle fv0) le3) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le3);
      pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_4a Hv9) as E9; rewrite Hfv0 in E9; inv E9;
      destruct (exec_if_inv Hif1) as (?&b1&Hec1&Hbc1&Hbr1); inv Hec1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'9 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._targetSpeed _) _ |- _ => inv H1; [lazymatch goal with E : _ ! mario_actions_moving._targetSpeed = Some _ |- _ => repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); rewrite Hts_le3 in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      lazymatch goal with Hs : sem_binary_operation _ Ole _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite (hsp_sem_cmp_f32 _ Ole Cle) in Hs by auto; inv Hs end;
      assert (Hb1 : Float32.cmp Cle fv0 ts = b1) by (unfold bool_val, classify_bool, Val.of_bool in Hbc1; cbn in Hbc1; destruct (Float32.cmp Cle fv0 ts); cbn in Hbc1; inv Hbc1; reflexivity); destruct b1.
      + pose proof (proj1 (f32_cmp_iff_R Cle fv0 ts Hffv0 Hfts) Hb1) as Hle_ts;
        destruct (exec_seq_inv Hbr1) as [(?&?&?&?& _ & S2 & R2) | [Hn S2]]; [| destruct (exec_set_inv S2) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S2) as (v13 & Hv13 & _ & -> & -> & _);
        assert (Hm_4b : (PTree.set mario_actions_moving._t'9 (Vsingle fv0) (PTree.set mario_actions_moving._t'8 (Vsingle fv0) le3)) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_4a);
        pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_4b Hv13) as E13; rewrite Hfv0 in E13; inv E13;
        destruct (exec_seq_inv R2) as [(?&?&?&?& _ & S3 & Ha2) | [Hn S3]]; [| destruct (exec_set_inv S3) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S3) as (v14 & Hv14 & _ & -> & -> & _);
        assert (Hm_4c : (PTree.set mario_actions_moving._t'13 (Vsingle fv0) (PTree.set mario_actions_moving._t'9 (Vsingle fv0) (PTree.set mario_actions_moving._t'8 (Vsingle fv0) le3))) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_4b);
        pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_4c Hv14) as E14; rewrite Hfv0 in E14; inv E14;
        destruct (exec_assign_inv Ha2) as (?&?&?&?&?& Hla & Hra & Hca & Hasa & _ & -> & _); assert (Hm_4d : (PTree.set mario_actions_moving._t'14 (Vsingle fv0) (PTree.set mario_actions_moving._t'13 (Vsingle fv0) (PTree.set mario_actions_moving._t'9 (Vsingle fv0) (PTree.set mario_actions_moving._t'8 (Vsingle fv0) le3)))) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_4c);
        destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm_4d Hla) as (-> & -> & ->);
        inv Hra; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'13 _) _ |- _ => inv H1; [rewrite PTree.gso, PTree.gss in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
        lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
          lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H2; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
          lazymatch goal with H2 : eval_expr _ _ _ _ (Ebinop Odiv _ _ _) _ |- _ => inv H2; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
            lazymatch goal with H3 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'14 _) _ |- _ => inv H3; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
            lazymatch goal with H3 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H3; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
            lazymatch goal with Hs : sem_binary_operation _ Odiv _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_div_f32 in Hs; inv Hs end end;
          lazymatch goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_sub_f32 in Hs; inv Hs end end;
        lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_add_f32 in Hs; inv Hs end;
        cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; inv Hca; pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst1; rewrite hsp_ptrofs_add_small in Hst1 by lia;
        destruct (hsp_f32_div_43_unit fv0 Hffv0 ltac:(lra)) as [Hfd43 Hd43]; destruct (hsp_f32_sub_err_512 _ _ Hf11 Hfd43 ltac:(apply Rabs_le; lra)) as [Hfsb Hesb]; destruct (Rabs_le_inv _ _ Hesb); destruct (hsp_f32_add_err_512 fv0 _ Hffv0 Hfsb ltac:(apply Rabs_le; lra)) as [Hfa Hea]; destruct (Rabs_le_inv _ _ Hea);
        repeat match goal with |- _ /\ _ => split end; [eapply Mem.store_unchanged_on; [exact Hst1 | intros i Hi [Hne | [Hlo | Hhi]]; [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]] | exact Hm_4d | eexists; repeat match goal with |- _ /\ _ => split end; [rewrite (Mem.load_store_same _ _ _ _ _ _ Hst1); reflexivity | exact Hfa | intros; lra | intros; lra]].
      + destruct (exec_seq_inv Hbr1) as [(?&?&?&?& _ & S2 & R2) | [Hn S2]]; [| destruct (exec_set_inv S2) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S2) as (v10&_&_&->&->&_);
        destruct (exec_seq_inv R2) as [(?&?&?&?& _ & S3 & Hif2) | [Hn S3]]; [| destruct (exec_set_inv S3) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S3) as (v11&_&_&->&->&_);
        destruct (exec_if_inv Hif2) as (?&[]&_&_&Hbr2);
        [destruct (exec_seq_inv Hbr2) as [(?&?&?&?& _ & S4 & Ha2) | [Hn S4]]; [| destruct (exec_set_inv S4) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S4) as (v12 & Hv12 & _ & -> & -> & _);
         assert (Hm_4c : (PTree.set mario_actions_moving._t'11 v11 (PTree.set mario_actions_moving._t'10 v10 (PTree.set mario_actions_moving._t'9 (Vsingle fv0) (PTree.set mario_actions_moving._t'8 (Vsingle fv0) le3)))) ! mario_actions_moving._m = Some (Vptr bm om)) by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le3);
         pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_4c Hv12) as E12; rewrite Hfv0 in E12; inv E12;
         destruct (exec_assign_inv Ha2) as (?&?&?&?&?& Hla & Hra & Hca & Hasa & _ & -> & _); assert (Hm_4d : (PTree.set mario_actions_moving._t'12 (Vsingle fv0) (PTree.set mario_actions_moving._t'11 v11 (PTree.set mario_actions_moving._t'10 v10 (PTree.set mario_actions_moving._t'9 (Vsingle fv0) (PTree.set mario_actions_moving._t'8 (Vsingle fv0) le3))))) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_4c);
         destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm_4d Hla) as (-> & -> & ->);
         inv Hra; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
         lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'12 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
         lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
         lazymatch goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_sub_f32 in Hs; inv Hs end;
         cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; inv Hca; pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst1; rewrite hsp_ptrofs_add_small in Hst1 by lia;
         destruct (hsp_f32_sub_err_512 fv0 _ Hffv0 Hf1 ltac:(apply Rabs_le; lra)) as [Hfs1 Hes1]; destruct (Rabs_le_inv _ _ Hes1);
         repeat match goal with |- _ /\ _ => split end; [eapply Mem.store_unchanged_on; [exact Hst1 | intros i Hi [Hne | [Hlo | Hhi]]; [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]] | exact Hm_4d | exists (Float32.sub fv0 (Float32.of_bits (Int.repr 1065353216))); repeat match goal with |- _ /\ _ => split end; [rewrite (Mem.load_store_same _ _ _ _ _ _ Hst1); reflexivity | exact Hfs1 | intros; lra | intros; lra]]
        |destruct (exec_skip_inv Hbr2) as (_&->&->&_); repeat match goal with |- _ /\ _ => split end; [apply Mem.unchanged_on_refl | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le3 | exists fv0; repeat match goal with |- _ /\ _ => split end; [exact Hfv0 | exact Hffv0 | intros; lra | intros; lra]]]. }
  destruct Hm4 as (Hu4 & Hm_le4 & fv1 & Hfv1 & Hffv1 & Hfv1_pos & Hfv1_neg).
  (* 5. Clamp `fv1 > 48 -> 48` *)
  destruct (exec_seq_inv Hex4) as [(?&le5&m5&?& _ & Hcl48 & Hex5) | [Hn Hcl48]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hcl48]; reflexivity].
  assert (Hm5 : Mem.unchanged_on (fun b o => b <> bm \/ o < Ptrofs.unsigned om + 84 \/ Ptrofs.unsigned om + 88 <= o) m4 m5 /\
    le5 ! mario_actions_moving._m = Some (Vptr bm om) /\ exists fv2 : float32, Mem.load Mfloat32 m5 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv2) /\ f32_fin fv2 /\
    (Rabs (f32_R fv2) <= 340)%R /\ ((0 < f32_R fv0)%R -> (-2 <= f32_R fv2 <= 48)%R) /\ ((f32_R fv0 <= 0)%R -> (f32_R fv0 + 11 / 10 - / 16384 <= f32_R fv2 <= 1101 / 1000)%R)).
  { destruct (exec_seq_inv Hcl48) as [(?&?&?&?& _ & S0 & Hif0) | [Hn S0]]; [| destruct (exec_set_inv S0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S0) as (v7 & Hv7 & _ & -> & -> & _);
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_le4 Hv7) as E7; rewrite Hfv1 in E7; inv E7;
    destruct (exec_if_inv Hif0) as (?&bc&Hec&Hbc&Hbr); inv Hec; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'7 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hs : sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite (hsp_sem_cmp_f32 _ Ogt Cgt) in Hs by auto; inv Hs end;
    assert (Hbc_eq : Float32.cmp Cgt fv1 (Float32.of_bits (Int.repr 1111490560)) = bc) by (unfold bool_val, classify_bool, Val.of_bool in Hbc; cbn in Hbc; destruct (Float32.cmp Cgt fv1 _); cbn in Hbc; inv Hbc; reflexivity); destruct bc.
    - pose proof (proj1 (f32_cmp_iff_R Cgt fv1 _ Hffv1 Hf48) Hbc_eq) as Hgt48;
      destruct (exec_assign_inv Hbr) as (?&?&?&?&?& Hla & Hra & Hca & Hasa & _ & -> & _); assert (Hm_5 : (PTree.set mario_actions_moving._t'7 (Vsingle fv1) le4) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le4);
      destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm_5 Hla) as (-> & -> & ->); inv Hra; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; inv Hca; pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst5; rewrite hsp_ptrofs_add_small in Hst5 by lia;
      repeat match goal with |- _ /\ _ => split end; [eapply Mem.store_unchanged_on; [exact Hst5 | intros i Hi [Hne | [Hlo | Hhi]]; [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]] | exact Hm_5 | exists (Float32.of_bits (Int.repr 1111490560)); repeat match goal with |- _ /\ _ => split end; [rewrite (Mem.load_store_same _ _ _ _ _ _ Hst5); reflexivity | exact Hf48 | rewrite Hv48; apply Rabs_le; lra | intros; lra | intros Hle0; specialize (Hfv1_neg Hle0); lra]].
    - destruct (exec_skip_inv Hbr) as (_&->&->&_); assert (Hle48 : (f32_R fv1 <= 48)%R) by (destruct (Rle_lt_dec (f32_R fv1) 48); [exact r | pose proof (proj2 (f32_cmp_iff_R Cgt fv1 _ Hffv1 Hf48) ltac:(lra)); rewrite Hbc_eq in *; discriminate]);
      repeat match goal with |- _ /\ _ => split end; [apply Mem.unchanged_on_refl | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le4 | exists fv1; repeat match goal with |- _ /\ _ => split end; [exact Hfv1 | exact Hffv1 | destruct (Rlt_le_dec 0 (f32_R fv0)); [specialize (Hfv1_pos r); apply Rabs_le; lra | specialize (Hfv1_neg r); destruct (Rabs_le_inv _ _ Hfv0_rg); apply Rabs_le; lra] | intros Hgt0; specialize (Hfv1_pos Hgt0); lra | exact Hfv1_neg]]. }
  destruct Hm5 as (Hu5 & Hm_le5 & fv2 & Hfv2 & Hffv2 & Hfv2_340 & Hfv2_pos & Hfv2_neg).
  assert (Hu45 : Mem.unchanged_on (fun b o => b <> bm \/ o < Ptrofs.unsigned om + 84 \/ Ptrofs.unsigned om + 88 <= o) m m5) by (eapply Mem.unchanged_on_trans; [exact Hu4 | exact Hu5]).
  (* 6. `faceAngle[1]` update at `om + 46` -> produces `yaw'` & preserves rest *)
  destruct (exec_seq_inv Hex5) as [(?&le6&m6&?& _ & Hfa_u & Hcall_asa) | [Hn Hfa_u]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hfa_u]; reflexivity].
  assert (Hm6 : Mem.unchanged_on (fun b o => b <> bm \/ o < Ptrofs.unsigned om + 46 \/ Ptrofs.unsigned om + 48 <= o) m5 m6 /\
    le6 ! mario_actions_moving._m = Some (Vptr bm om) /\ exists yaw' : int, Mem.load Mint16signed m6 bm (Ptrofs.unsigned om + 46) = Some (Vint yaw')).
  { clear -Hcm Hfo_fa Hr_as32 Hro_as32 Hom Hm_le5 Hfa_u;
    destruct (exec_seq_inv Hfa_u) as [(?&le6a&m6a&?& _ & Hc_a & Ha_f) | [Hn Hc_a]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hc_a]; reflexivity];
    assert (H6a : m6a = m5 /\ le6a ! mario_actions_moving._m = Some (Vptr bm om)) by (destruct (exec_seq_inv Hc_a) as [(?&?&?&?& _ & S0 & R1) | [Hn S0]]; [destruct (exec_set_inv S0) as (?&_&_&->&->&_); destruct (exec_seq_inv R1) as [(?&?&?&?& _ & S1 & Hc) | [Hn S1]]; [destruct (exec_set_inv S1) as (?&_&_&->&->&_); destruct (exec_call_inv Hc) as (?&?&?&?&?&?&?& _ & Ha & _ & Hff & _ & Hfc0 & -> & _); pose proof (ose_call_resolve_lp Hr_as32 Ha Hff) as ->; pose proof (Hro_as32 _ _ _ _ _ Hfc0) as ->; cbn [set_opttemp]; split; [reflexivity | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le5] | destruct (exec_set_inv S1) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))] | destruct (exec_set_inv S0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]);
    destruct H6a as (-> & Hm_6a); destruct (exec_seq_inv Ha_f) as [(?&?&?&?& _ & S0 & Ha0) | [Hn S0]]; [| destruct (exec_set_inv S0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S0) as (v4&_&_&->&->&_);
    destruct (exec_assign_inv Ha0) as (?&?&?& va1 & va2 & Hla & _ & Hca & Hasa & _ & -> & _); assert (Hm_6b : (PTree.set mario_actions_moving._t'4 v4 le6a) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_6a);
    inv Hla; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; lazymatch goal with H1 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv H1; destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fa Hm_6b ltac:(eassumption)) as (-> & -> & ->); lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => hsp_inv_deref Hd end end; lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H2; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int Val.offset_ptr sizeof Archi.ptr64] in Hs; inv Hs end end;
    cbn [typeof sem_cast classify_cast] in Hca; destruct va1 as [|y| | | |]; try discriminate; inv Hca;
    inv Hasa; lazymatch goal with H : access_mode _ = _ |- _ => cbn [typeof tshort access_mode] in H; try discriminate; inv H end; lazymatch goal with H : Mem.storev _ _ _ _ = _ |- _ => cbn [Mem.storev] in H end;
    assert (Hof46 : Ptrofs.unsigned (Ptrofs.add (Ptrofs.add om (Ptrofs.repr 44)) (Ptrofs.mul (Ptrofs.repr 2) (Ptrofs.of_ints (Int.repr 1)))) = Ptrofs.unsigned om + 46) by (unfold Ptrofs.of_ints; rewrite Int.signed_repr by (destruct ose_int_bounds as (?&?&?); lia); rewrite Ptrofs.add_assoc; unfold Ptrofs.mul, Ptrofs.add; rewrite (Ptrofs.unsigned_repr 2), (Ptrofs.unsigned_repr 1), (Ptrofs.unsigned_repr (2*1)), (Ptrofs.unsigned_repr 44), (Ptrofs.unsigned_repr (44+2*1)) by (rewrite obj_ptrofs_max_unsigned; lia); apply Ptrofs.unsigned_repr; pose proof (Ptrofs.unsigned_range om); lia);
    lazymatch goal with Hst_fa : Mem.store Mint16signed _ _ _ _ = Some _ |- _ => rewrite Hof46 in Hst_fa;
      repeat match goal with |- _ /\ _ => split end; [eapply Mem.store_unchanged_on; [exact Hst_fa | intros i Hi [Hne | [Hlo | Hhi]]; [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]] | exact Hm_6b | eexists; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_fa); cbn [Val.load_result]; reflexivity] end. }
  destruct Hm6 as (Hu6 & Hm_le6 & yaw' & Lyaw6).
  assert (Hu456 : Mem.unchanged_on (fun b o => b <> bm \/ (o < Ptrofs.unsigned om + 46 \/ Ptrofs.unsigned om + 48 <= o) /\ (o < Ptrofs.unsigned om + 84 \/ Ptrofs.unsigned om + 88 <= o)) m m6)
    by (eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu45 | intros ? ? [?|[_ ?]] _; auto] | eapply Mem.unchanged_on_implies; [exact Hu6 | intros ? ? [?|[? _]] _; auto]]).
  (* 7. Tail call `apply_slope_accel(m)` via `OpCoreHelpersB` + `OpCoreHelpersB1` *)
  destruct (exec_call_inv Hcall_asa) as (?&?&?& vf & va & fd & vr0 & Hcf & Ha & Hargs & Hff & _ & Hfc_asa & _ & _); cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_asa Ha Hff) as ->;
  inv Hargs; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._m _) _ |- _ => inv H1; [rewrite Hm_le6 in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end.
  assert (Hfv6 : Mem.load Mfloat32 m6 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv2)) by (eapply Mem.load_unchanged_on; [exact Hu6 | intros i Hi; right; right; cbn [size_chunk] in Hi; lia | exact Hfv2]).
  assert (Hsin6 : gSineTable_intact m6 bsin) by (eapply gSineTable_intact_unchanged; [eapply Mem.unchanged_on_implies; [exact Hu456 | intros ? ? -> _; left; exact Hne_sin] | exact Hsin]).
  assert (Harea6 : Mem.load Mint32 m6 bm (Ptrofs.unsigned om + 144) = Some (Vptr ba oa)) by (eapply Mem.load_unchanged_on; [exact Hu456 | intros i Hi; right; cbn [size_chunk] in Hi; split; right; lia | exact Harea]).
  assert (Htt6 : Mem.load Mint16unsigned m6 ba (Ptrofs.unsigned oa + 2) = Some (Vint tt)) by (eapply Mem.load_unchanged_on; [exact Hu456 | intros; left; exact Hne_a | exact Htt]).
  assert (Hfl6 : Mem.load Mint32 m6 bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl)) by (eapply Mem.load_unchanged_on; [exact Hu456 | intros i Hi; right; cbn [size_chunk] in Hi; split; right; lia | exact Hfl]).
  assert (Hft6 : Mem.load Mint16signed m6 bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype)) by (eapply Mem.load_unchanged_on; [exact Hu456 | intros; left; exact Hne_fl | exact Hft]).
  assert (Hnx6 : Mem.load Mfloat32 m6 bf (Ptrofs.unsigned ofl + 28) = Some (Vsingle nx)) by (eapply Mem.load_unchanged_on; [exact Hu456 | intros; left; exact Hne_fl | exact Hnx]).
  assert (Hny6 : Mem.load Mfloat32 m6 bf (Ptrofs.unsigned ofl + 32) = Some (Vsingle ny)) by (eapply Mem.load_unchanged_on; [exact Hu456 | intros; left; exact Hne_fl | exact Hny]).
  assert (Hnz6 : Mem.load Mfloat32 m6 bf (Ptrofs.unsigned ofl + 36) = Some (Vsingle nz)) by (eapply Mem.load_unchanged_on; [exact Hu456 | intros; left; exact Hne_fl | exact Hnz]).
  set (is_flat := if Rle_lt_dec (966 / 1000)%R (f32_R ny) then true else false).
  destruct (op_70_apply_slope_accel_contract lp m6 b_save bm om b_pool bf ofl bsin ftype fv2 nx nz yaw' S_ub (1700001 / 1000000)%R is_flat _ _ _
    H70 Habi Hsym Hne_sin Hne_fl Hom Hofl Hsin6 Lyaw6 Hfl6 Hft6 Hnsw Hnx6 Hnz6 Hfnx Hfnz Hsub Hn_ub Hfv6 Hffv2 Hfv2_340
    ltac:(intros Hfl_b t0 m0 vr1 Hfis0; subst is_flat; destruct (Rle_lt_dec (966 / 1000)%R (f32_R ny)); [| discriminate]; exact (proj2 (op_70_mario_floor_is_slope_flat lp m6 bm om ba oa tt bf ofl ftype ny t0 m0 vr1 H70 Hom Hoa Hofl Harea6 Htt6 Htt_ne Hfl6 Hft6 Hns Hny6 Hfny r Hfis0)))
    ltac:(lra)
    ltac:(intros t0 m0 i Hgfc0; destruct (op_70_mario_get_floor_class_default lp m6 bm om ba oa tt bf ofl ftype t0 m0 (Vint i) H70 Hom Hoa Hofl Harea6 Htt6 Htt_ne Hfl6 Hft6 Hns Hgfc0) as [_ [E | E]]; inv E; split; intros Eq; vm_compute in Eq; discriminate)
    Hfc_asa) as (Hu7 & fv' & vx' & vz' & Lfv' & Lvx' & Lvz' & Lsvx' & Lsvz' & Hffv' & Hflat' & Hdl' & Hfvx' & Hfvz' & Hbx' & Hbz' & Hsq').
  split; [eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu456 | intros b o [Hne | [H46 [_ [Hlo | Hhi]]]] _; [left; exact Hne | right; split; [exact H46 | left; lia] | right; split; [exact H46 | right; lia]]] | eapply Mem.unchanged_on_implies; [exact Hu7 | intros b o [Hne | [_ H56]] _; [left; exact Hne | right; exact H56]]] |].
  exists fv2, fv', vx', vz'; repeat match goal with |- _ /\ _ => split end; try assumption;
  intros Hge_ny; apply Hflat'; unfold is_flat; destruct (Rle_lt_dec (966 / 1000)%R (f32_R ny)); [reflexivity | lra].
Qed.

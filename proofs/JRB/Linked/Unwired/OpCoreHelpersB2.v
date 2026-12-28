(* OpCoreHelpersB2.v -- 70-TU Contracts for `apply_slope_decel` (`[3/8]`) and
   `update_decelerating_speed` (ALL pure pre-state hyps, 0 `eval_funcall` hyps).
   NO `JRBTopAssembly`. 0 `Admitted`, 0 custom axioms, <= 250L. *)
From Coq Require Import Bool ZArith Reals List String Lia Lra Psatz PArith.BinPos. Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Generic_fmt Core.FLT Core.Round_pred Core.Round_NE IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario mario_actions_moving math_util.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpOutsideSaveCore OpGSineTable OpHSpeedCeiling120 OpClightHSpeedCore OpClightHSpeedHelpers OpClightHSpeedAirSwim OpClightHSpeedAirCommon OpClightHSpeedSlope OpClightHSpeedSlideHelpers OpTopTrueSpeedInvA OpCoreHelpersA OpCoreHelpersA3 OpCoreHelpersB0 OpCoreHelpersB OpCoreHelpersB1.
Local Open Scope Z_scope.
Local Opaque jrb_linked_core jrb_linked_full_70 mario.prog mario_actions_moving.prog math_util.prog prog_comp_env.
Local Notation f32_R x := (Binary.B2R 24 128 x). Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

Local Lemma hsp_f32_2_3_consts :
  f32_fin (Float32.of_bits (Int.repr 1073741824)) /\ f32_R (Float32.of_bits (Int.repr 1073741824)) = 2%R /\
  f32_fin (Float32.of_bits (Int.repr 1077936128)) /\ f32_R (Float32.of_bits (Int.repr 1077936128)) = 3%R.
Proof. Local Transparent Float32.of_bits. repeat split; vm_compute; try reflexivity; lra. Local Opaque Float32.of_bits. Qed.
(* 1. `[3/8]` `apply_slope_decel` (70-TU, 0 `eval_funcall` hyps) *)
Theorem op_70_apply_slope_decel_contract :
  forall lp m b_save bm om b_pool ba oa tt bf ofl bsin ftype fv0 decelCoef nx ny nz yaw S_ub t m' vres,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin -> bsin <> bm -> bf <> bm -> ba <> bm ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned -> Ptrofs.unsigned oa + 256 <= Ptrofs.max_unsigned -> Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned ->
    gSineTable_intact m bsin ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 144) = Some (Vptr ba oa) ->
    Mem.load Mint16unsigned m ba (Ptrofs.unsigned oa + 2) = Some (Vint tt) ->
    Int.eq (Int.and tt (Int.repr 7)) (Int.repr 6) = false ->
    Mem.load Mint16signed m bm (Ptrofs.unsigned om + 46) = Some (Vint yaw) ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) ->
    jrb_floor_no_sand_wind ftype -> jrb_floor_not_slippery ftype ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 28) = Some (Vsingle nx) ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 32) = Some (Vsingle ny) ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 36) = Some (Vsingle nz) ->
    f32_fin nx -> f32_fin ny -> f32_fin nz -> (0 <= S_ub <= 10001 / 10000)%R ->
    (f32_R nx * f32_R nx + f32_R nz * f32_R nz + / 2097152 <= S_ub * S_ub)%R ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv0) ->
    f32_fin fv0 -> (Rabs (f32_R fv0) <= 340)%R -> f32_fin decelCoef -> (0 <= f32_R decelCoef <= 10)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_moving.f_apply_slope_decel) [Vptr bm om; Vsingle decelCoef] t m' vres ->
    Mem.unchanged_on (fun b o => b <> bm \/ (o < Ptrofs.unsigned om + 56 \/ Ptrofs.unsigned om + 58 <= o) /\ (o < Ptrofs.unsigned om + 72 \/ Ptrofs.unsigned om + 96 <= o)) m m' /\
    exists fv1 fv' vx' vz' : float32,
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv') /\ Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz') /\ Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 88) = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 92) = Some (Vsingle vz') /\
      f32_fin fv1 /\ (Rabs (f32_R fv1) <= Rabs (f32_R fv0))%R /\ (f32_R fv1 = 0%R \/ (Rabs (f32_R fv1) <= Rabs (f32_R fv0) - 2 * f32_R decelCoef + / 8192)%R) /\
      f32_fin fv' /\ ((966 / 1000 <= f32_R ny)%R -> fv' = fv1) /\ (Rabs (f32_R fv' - f32_R fv1) <= (1700001 / 1000000) * (S_ub + / 131072) + / 8192)%R /\
      f32_fin vx' /\ f32_fin vz' /\ (Rabs (f32_R vx') <= Rabs (f32_R fv'))%R /\ (Rabs (f32_R vz') <= Rabs (f32_R fv'))%R /\
      (f32_R vx' * f32_R vx' + f32_R vz' * f32_R vz' <= (10001 / 10000) * (f32_R fv' * f32_R fv') + (1 / 64) * Rabs (f32_R fv') + 1 / 1024)%R.
Proof.
  intros lp m b_save bm om b_pool ba oa tt bf ofl bsin ftype fv0 decelCoef nx ny nz yaw S_ub t m' vres
    H70 Habi Hsym Hne_sin Hne_fl Hne_a Hom Hoa Hofl Hsin Harea Htt Htt_ne Lyaw Hfl Hft Hnsw Hns Hnx Hny Hnz Hfnx Hfny Hfnz Hsub Hn_ub Hfv0 Hffv0 Hfv0_rg Hfdc Hdc_rg Hfc.
  destruct (jrb_70_has_ms_hspeed_cenv lp H70) as (cm & _ & _ & Hcm & _&_&_&_&_&_&_& Hfo_fv & _).
  destruct (jrb_70_resolves_hspeed_fns lp H70) as (_& Hr_asa &_&_&_&_&_&_&_&_& Hr_af32 &_&_&_&_&_&_& Hr_gfc & _).
  destruct (eval_funcall_no_vars_ret _ _ mario_actions_moving.f_apply_slope_decel _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex & _); cbn in Hbp; inv Hbp;
    cbn [fn_body mario_actions_moving.f_apply_slope_decel] in Hex; match type of Hex with exec_stmt _ _ _ ?LE _ _ _ _ _ _ => set (le0 := LE) in Hex end.
  destruct (exec_seq_inv Hex) as [(?&le1&m1&?& _ & Hs0 & Hex1) | [Hn Hs0]]; [| destruct (exec_set_inv Hs0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv Hs0) as (vs0&_&_&->&->&_).
  destruct (exec_seq_inv Hex1) as [(?&le2&m2&?& _ & Hsw_blk & Hex2) | [Hn Hsw_blk]]; [| exfalso; apply Hn; eapply stmt_is_normal_sw_sound; [| exact Hsw_blk]; reflexivity].
  pose proof hsp_f32_2_3_consts as H23.
  assert (Hm2 : m2 = m /\ le2 ! mario_actions_moving._m = Some (Vptr bm om) /\ exists decel : float32, le2 ! mario_actions_moving._decel = Some (Vsingle decel) /\ f32_fin decel /\ (2 * f32_R decelCoef - / 16384 <= f32_R decel <= 32)%R /\ (0 <= f32_R decel)%R).
  { destruct (exec_seq_inv Hsw_blk) as [(?&?&?&?& _ & Hc & Hsw) | [Hn Hc]]; [| destruct (exec_call_inv Hc) as (?&?&?&?&?&?&?& _&_&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))];
    destruct (exec_call_inv Hc) as (?&?&?& vf & va & fd & vr0 & Hcf & Ha & Hargs & Hff & _ & Hfc0 & -> & _); cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_gfc Ha Hff) as ->;
    inv Hargs; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._m _) _ |- _ => inv H1; [lazymatch goal with E : _ ! mario_actions_moving._m = Some _ |- _ => rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity); inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hca0 : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hca0; inv Hca0 end;
    destruct (op_70_mario_get_floor_class_default lp m bm om ba oa tt bf ofl ftype _ _ _ H70 Hom Hoa Hofl Harea Htt Htt_ne Hfl Hft Hns Hfc0) as [-> [-> | ->]]; cbn [set_opttemp] in Hsw;
    inv Hsw; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'1 _) _ |- _ => inv He; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hs : sem_switch_arg _ _ = Some _ |- _ => cbn [tint typeof sem_switch_arg classify_switch] in Hs; inv Hs end;
    unfold select_switch in *; rewrite ?Int.unsigned_zero, ?Int.unsigned_repr in * by (destruct ose_int_bounds as (?&?&?); lia); cbn [select_switch_case select_switch_default] in *; repeat match goal with H : context [zeq ?A ?B] |- _ => destruct (zeq A B); try lia end; cbn [select_switch_case select_switch_default seq_of_labeled_statement] in *;
    lazymatch goal with Hexs : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ (Ebinop Omul _ (Econst_single ?C tfloat) tfloat)) Sbreak) _) _ _ _ _ |- _ =>
      destruct (exec_seq_inv Hexs) as [(?&?&?&?& _ & Hsb & _) | [Hn Hsb]]; [destruct (exec_seq_inv Hsb) as [(?&?&?&?& _ & _ & Hbr) | [Hn1 Hs1]]; [inv Hbr | destruct (exec_set_inv Hs1) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn1 Ho))] | destruct (exec_seq_inv Hsb) as [(?&?&?&?& _ & Hs1 & Hbr) | [Hn1 Hs1]]; [destruct (exec_set_inv Hs1) as (vd & Hvd & _ & -> & -> & _); inv Hvd; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._decelCoef _) _ |- _ => inv H1; [lazymatch goal with E : _ ! mario_actions_moving._decelCoef = Some _ |- _ => repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; inv Hs end; inv Hbr;
      destruct H23 as (Hf2 & Hr2 & Hf3 & Hr3); assert (HfcC : f32_fin C /\ (2 <= f32_R C <= 3)%R) by (split; [assumption | lra]); destruct HfcC as [HfC HrC];
      destruct (f32_mul_err_128_NE decelCoef C Hfdc HfC ltac:(rewrite Rabs_pos_eq by nra; nra)) as [Hfdm Hedm]; destruct (Rabs_le_inv _ _ Hedm);
      pose proof (hsp_f32_mul_nonneg_128 decelCoef C Hfdc HfC (proj1 Hdc_rg) ltac:(lra) ltac:(nra));
      repeat match goal with |- _ /\ _ => split end; [reflexivity | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); reflexivity | exists (Float32.mul decelCoef C); repeat match goal with |- _ /\ _ => split end; [apply PTree.gss | exact Hfdm | nra | nra | assumption]] | destruct (exec_set_inv Hs1) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn1 Ho))]] end. }
  destruct Hm2 as (-> & Hm_le2 & decel & Hdec_le2 & Hfd & Hdec_rg & Hdec0).
  destruct (exec_seq_inv Hex2) as [(?&le3&m3&?& _ & Hupd & Hex3) | [Hn Hupd]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hupd]; reflexivity].
  assert (Hm3 : exists fv1 : float32, Mem.store Mfloat32 m bm (Ptrofs.unsigned om + 84) (Vsingle fv1) = Some m3 /\ le3 ! mario_actions_moving._m = Some (Vptr bm om) /\
    f32_fin fv1 /\ (Rabs (f32_R fv1) <= Rabs (f32_R fv0))%R /\ (f32_R fv1 = 0%R \/ (Rabs (f32_R fv1) <= Rabs (f32_R fv0) - 2 * f32_R decelCoef + / 8192)%R)).
  { destruct (exec_seq_inv Hupd) as [(?&?&?&?& _ & Hset_fv & Hif_z) | [Hn Hset_fv]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hset_fv]; reflexivity];
    destruct (exec_seq_inv Hset_fv) as [(?&?&?&?& _ & Hc_ap & Ha_fv) | [Hn Hc_ap]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hc_ap]; reflexivity];
    destruct (exec_seq_inv Hc_ap) as [(?&?&?&?& _ & Hc_a0 & Hs_t3) | [Hn Hc_a0]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hc_a0]; reflexivity];
    destruct (exec_seq_inv Hc_a0) as [(?&?&?&?& _ & Hs_t4 & Hc_af) | [Hn Hs_t4]]; [| destruct (exec_set_inv Hs_t4) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))];
    destruct (exec_set_inv Hs_t4) as (v4 & Hv4 & _ & -> & -> & _); pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_le2 Hv4) as E4; rewrite Hfv0 in E4; inv E4;
    destruct (exec_call_inv Hc_af) as (?&?&?& vf & va & fd & vr0 & Hcf & Ha & Hargs & Hff & _ & Hfc_af & -> & _); cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_af32 Ha Hff) as ->;
    inv Hargs; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'4 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._decel _) _ |- _ => inv H1; [rewrite PTree.gso, Hdec_le2 in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._decel _) _ |- _ => inv H1; [rewrite PTree.gso, Hdec_le2 in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; repeat match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc; rewrite hsp_sem_cast_f32 in Hc; inv Hc end;
    rewrite hsp_f32_zero_bits in Hfc_af; destruct (op_approach_f32_zero_exact _ _ _ _ _ _ _ Hffv0 Hfd Hdec0 Hfc_af) as [-> (fv1 & -> & Hlt1 & Hge1)];
    destruct (hsp_approach_f32_zero_bounds fv0 decel fv1 Hffv0 ltac:(lra) Hfd ltac:(lra) Hlt1 Hge1) as (Hffv1 & Hle_fv0 & Hprg);
    destruct (exec_set_inv Hs_t3) as (v3 & Hv3 & _ & -> & -> & _); cbn [set_opttemp] in *; inv Hv3; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'2 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc; rewrite hsp_sem_cast_f32 in Hc; inv Hc end;
    destruct (exec_assign_inv Ha_fv) as (?&?&?&?&?& Hla & Hra & Hca & Hasa & _ & -> & _);
    assert (Hma : (PTree.set mario_actions_moving._t'3 (Vsingle fv1) (PTree.set mario_actions_moving._t'2 (Vsingle fv1) (PTree.set mario_actions_moving._t'4 (Vsingle fv0) le2))) ! mario_actions_moving._m = Some (Vptr bm om)) by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le2);
    destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hma Hla) as (-> & -> & ->);
    inv Hra; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; inv Hca;
    pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst1; rewrite hsp_ptrofs_add_small in Hst1 by lia;
    destruct (exec_if_inv Hif_z) as (?&[]&_&_&Hbz); [destruct (exec_set_inv Hbz) as (?&_&_&->&->&_) | destruct (exec_skip_inv Hbz) as (_&->&->&_)];
    exists fv1; repeat match goal with |- _ /\ _ => split end; try assumption; [rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hma | destruct Hprg; [left; assumption | right; lra] | destruct Hprg; [left; assumption | right; lra]]. }
  destruct Hm3 as (fv1 & Hst1 & Hm_le3 & Hffv1 & Hfv1_le & Hfv1_prg).
  destruct (exec_seq_inv Hex3) as [(?&?&?&?& _ & Hc_asa & Hret) | [Hn Hc_asa]]; [| destruct (exec_call_inv Hc_asa) as (?&?&?&?&?&?&?& _&_&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_call_inv Hc_asa) as (?&?&?& vf & va & fd & vr0 & Hcf & Ha & Hargs & Hff & _ & Hfc_asa & -> & _); cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_asa Ha Hff) as ->;
  inv Hargs; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._m _) _ |- _ => inv H1; [rewrite Hm_le3 in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hca0 : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hca0; inv Hca0 end; inv Hret.
  assert (Hu1 : Mem.unchanged_on (fun b o => b <> bm \/ o < Ptrofs.unsigned om + 84 \/ Ptrofs.unsigned om + 88 <= o) m m3) by (eapply Mem.store_unchanged_on; [exact Hst1 | intros i Hi [Hne | [Hlo | Hhi]]; [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]]).
  assert (Hsin3 : gSineTable_intact m3 bsin) by (eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst1 | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin]).
  assert (Harea3 : Mem.load Mint32 m3 bm (Ptrofs.unsigned om + 144) = Some (Vptr ba oa)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Harea | right; cbn; lia]).
  assert (Htt3 : Mem.load Mint16unsigned m3 ba (Ptrofs.unsigned oa + 2) = Some (Vint tt)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Htt | left; exact Hne_a]).
  assert (Ly3 : Mem.load Mint16signed m3 bm (Ptrofs.unsigned om + 46) = Some (Vint yaw)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Lyaw | right; cbn; lia]).
  assert (Hfl3 : Mem.load Mint32 m3 bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Hfl | right; cbn; lia]).
  assert (Hft3 : Mem.load Mint16signed m3 bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Hft | left; exact Hne_fl]).
  assert (Hnx3 : Mem.load Mfloat32 m3 bf (Ptrofs.unsigned ofl + 28) = Some (Vsingle nx)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Hnx | left; exact Hne_fl]).
  assert (Hny3 : Mem.load Mfloat32 m3 bf (Ptrofs.unsigned ofl + 32) = Some (Vsingle ny)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Hny | left; exact Hne_fl]).
  assert (Hnz3 : Mem.load Mfloat32 m3 bf (Ptrofs.unsigned ofl + 36) = Some (Vsingle nz)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Hnz | left; exact Hne_fl]).
  assert (Hfv3 : Mem.load Mfloat32 m3 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv1)) by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst1); reflexivity).
  set (is_flat := if Rle_lt_dec (966 / 1000)%R (f32_R ny) then true else false).
  destruct (op_70_apply_slope_accel_contract lp m3 b_save bm om b_pool bf ofl bsin ftype fv1 nx nz yaw S_ub (1700001 / 1000000)%R is_flat _ _ _
    H70 Habi Hsym Hne_sin Hne_fl Hom Hofl Hsin3 Ly3 Hfl3 Hft3 Hnsw Hnx3 Hnz3 Hfnx Hfnz Hsub Hn_ub Hfv3 Hffv1 ltac:(lra)
    ltac:(intros Hfl_b t0 m0 vr1 Hfis0; subst is_flat; destruct (Rle_lt_dec (966 / 1000)%R (f32_R ny)); [| discriminate]; exact (proj2 (op_70_mario_floor_is_slope_flat lp m3 bm om ba oa tt bf ofl ftype ny t0 m0 vr1 H70 Hom Hoa Hofl Harea3 Htt3 Htt_ne Hfl3 Hft3 Hns Hny3 Hfny r Hfis0)))
    ltac:(lra)
    ltac:(intros t0 m0 i Hgfc0; destruct (op_70_mario_get_floor_class_default lp m3 bm om ba oa tt bf ofl ftype t0 m0 (Vint i) H70 Hom Hoa Hofl Harea3 Htt3 Htt_ne Hfl3 Hft3 Hns Hgfc0) as [_ [E | E]]; inv E; split; intros Eq; vm_compute in Eq; discriminate)
    Hfc_asa) as (Hu2 & fv' & vx' & vz' & Lfv' & Lvx' & Lvz' & Lsvx' & Lsvz' & Hffv' & Hflat' & Hdl' & Hfvx' & Hfvz' & Hbx' & Hbz' & Hsq').
  split; [eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu1 | intros b o [Hne | [_ [Hlo | Hhi]]] _; [left; exact Hne | right; left; lia | right; right; lia]] | exact Hu2] |].
  exists fv1, fv', vx', vz'; repeat match goal with |- _ /\ _ => split end; try assumption;
  intros Hge_ny; apply Hflat'; unfold is_flat; destruct (Rle_lt_dec (966 / 1000)%R (f32_R ny)); [reflexivity | lra].
Qed.

(* 2. `update_decelerating_speed` (70-TU, `|fv0| <= 350`, 0 `eval_funcall` hyps) *)
Theorem op_70_update_decelerating_speed_contract :
  forall lp m bm om bf ofl bsin ftype fv0 yaw t m' vres,
    jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin -> bsin <> bm -> bf <> bm ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned -> Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned -> gSineTable_intact m bsin ->
    Mem.load Mint16signed m bm (Ptrofs.unsigned om + 46) = Some (Vint yaw) ->
    Mem.load Mint32 m bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) -> jrb_floor_no_sand_wind ftype ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv0) -> f32_fin fv0 -> (Rabs (f32_R fv0) <= 350)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_moving.f_update_decelerating_speed) [Vptr bm om] t m' vres ->
    Mem.unchanged_on (fun b o => b <> bm \/ o < Ptrofs.unsigned om + 72 \/ Ptrofs.unsigned om + 96 <= o) m m' /\
    exists fv' vx' vz' : float32,
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv') /\ Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz') /\ Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 88) = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 92) = Some (Vsingle vz') /\
      f32_fin fv' /\ (Rabs (f32_R fv') <= Rabs (f32_R fv0))%R /\ (f32_R fv' = 0%R \/ (Rabs (f32_R fv') <= Rabs (f32_R fv0) - 1 + / 16384)%R) /\
      f32_fin vx' /\ f32_fin vz' /\ (Rabs (f32_R vx') <= Rabs (f32_R fv'))%R /\ (Rabs (f32_R vz') <= Rabs (f32_R fv'))%R /\
      (f32_R vx' * f32_R vx' + f32_R vz' * f32_R vz' <= (10001 / 10000) * (f32_R fv' * f32_R fv') + (1 / 64) * Rabs (f32_R fv') + 1 / 1024)%R.
Proof.
  intros lp m bm om bf ofl bsin ftype fv0 yaw t m' vres H70 Hsym Hne_sin Hne_fl Hom Hofl Hsin Lyaw Hfl Hft Hnsw Hfv0 Hffv0 Hfv0_rg Hfc.
  destruct (jrb_70_has_ms_hspeed_cenv lp H70) as (cm & _ & _ & Hcm & _&_&_&_&_&_&_& Hfo_fv & _).
  destruct (jrb_70_resolves_hspeed_fns lp H70) as (_&_&_&_&_&_&_&_&_&_& Hr_af32 &_&_&_&_&_&_&_&_& Hr_sfv &_& Hr_sand & Hr_wind &_).
  destruct hsp_f32_consts as (_&_& [Hf1 Hr1] & _).
  destruct (eval_funcall_no_vars_ret _ _ mario_actions_moving.f_update_decelerating_speed _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex & _); cbn in Hbp; inv Hbp;
    cbn [fn_body mario_actions_moving.f_update_decelerating_speed] in Hex; match type of Hex with exec_stmt _ _ _ ?LE _ _ _ _ _ _ => set (le0 := LE) in Hex end.
  destruct (exec_seq_inv Hex) as [(?&le1&m1&?& _ & Hs0 & Hex1) | [Hn Hs0]]; [| destruct (exec_set_inv Hs0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv Hs0) as (vs0&_&_&->&->&_).
  destruct (exec_seq_inv Hex1) as [(?&le2&m2&?& _ & Hupd & Hex2) | [Hn Hupd]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hupd]; reflexivity].
  assert (Hm2 : exists fv1 : float32, Mem.store Mfloat32 m bm (Ptrofs.unsigned om + 84) (Vsingle fv1) = Some m2 /\ le2 ! mario_actions_moving._m = Some (Vptr bm om) /\
    f32_fin fv1 /\ (Rabs (f32_R fv1) <= Rabs (f32_R fv0))%R /\ (f32_R fv1 = 0%R \/ (Rabs (f32_R fv1) <= Rabs (f32_R fv0) - 1 + / 16384)%R)).
  { destruct (exec_seq_inv Hupd) as [(?&?&?&?& _ & Hset_fv & Hif_z) | [Hn Hset_fv]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hset_fv]; reflexivity];
    destruct (exec_seq_inv Hset_fv) as [(?&?&?&?& _ & Hc_ap & Ha_fv) | [Hn Hc_ap]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hc_ap]; reflexivity];
    destruct (exec_seq_inv Hc_ap) as [(?&?&?&?& _ & Hc_a0 & Hs_t2) | [Hn Hc_a0]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hc_a0]; reflexivity];
    destruct (exec_seq_inv Hc_a0) as [(?&?&?&?& _ & Hs_t4 & Hc_af) | [Hn Hs_t4]]; [| destruct (exec_set_inv Hs_t4) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))];
    destruct (exec_set_inv Hs_t4) as (v4 & Hv4 & _ & -> & -> & _); assert (Hm_le1 : (PTree.set mario_actions_moving._stopped vs0 le0) ! mario_actions_moving._m = Some (Vptr bm om)) by reflexivity; pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_le1 Hv4) as E4; rewrite Hfv0 in E4; inv E4;
    destruct (exec_call_inv Hc_af) as (?&?&?& vf & va & fd & vr0 & Hcf & Ha & Hargs & Hff & _ & Hfc_af & -> & _); cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_af32 Ha Hff) as ->;
    inv Hargs; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'4 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; repeat match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc; rewrite hsp_sem_cast_f32 in Hc; inv Hc end;
    rewrite hsp_f32_zero_bits in Hfc_af; destruct (op_approach_f32_zero_exact _ _ _ _ _ _ _ Hffv0 Hf1 ltac:(lra) Hfc_af) as [-> (fv1 & -> & Hlt1 & Hge1)];
    destruct (hsp_approach_f32_zero_bounds fv0 _ fv1 Hffv0 Hfv0_rg Hf1 ltac:(lra) Hlt1 Hge1) as (Hffv1 & Hle_fv0 & Hprg); rewrite Hr1 in Hprg;
    destruct (exec_set_inv Hs_t2) as (v2 & Hv2 & _ & -> & -> & _); cbn [set_opttemp] in *; inv Hv2; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'1 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc; rewrite hsp_sem_cast_f32 in Hc; inv Hc end;
    destruct (exec_assign_inv Ha_fv) as (?&?&?&?&?& Hla & Hra & Hca & Hasa & _ & -> & _);
    assert (Hma : (PTree.set mario_actions_moving._t'2 (Vsingle fv1) (PTree.set mario_actions_moving._t'1 (Vsingle fv1) (PTree.set mario_actions_moving._t'4 (Vsingle fv0) (PTree.set mario_actions_moving._stopped vs0 le0)))) ! mario_actions_moving._m = Some (Vptr bm om)) by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); reflexivity);
    destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hma Hla) as (-> & -> & ->);
    inv Hra; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; inv Hca;
    pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst1; rewrite hsp_ptrofs_add_small in Hst1 by lia;
    destruct (exec_if_inv Hif_z) as (?&[]&_&_&Hbz); [destruct (exec_set_inv Hbz) as (?&_&_&->&->&_) | destruct (exec_skip_inv Hbz) as (_&->&->&_)];
    exists fv1; repeat match goal with |- _ /\ _ => split end; try assumption; rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hma. }
  destruct Hm2 as (fv1 & Hst1 & Hm_le2 & Hffv1 & Hfv1_le & Hfv1_prg).
  destruct (exec_seq_inv Hex2) as [(?&le3&m3&?& _ & Hsfv & Hex3) | [Hn Hsfv]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsfv]; reflexivity].
  destruct (exec_seq_inv Hsfv) as [(?&?&?&?& _ & Hs3 & Hc_sfv) | [Hn Hs3]]; [| destruct (exec_set_inv Hs3) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))];
  destruct (exec_set_inv Hs3) as (v3 & Hv3 & _ & -> & -> & _); pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_le2 Hv3) as E3; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst1) in E3; inv E3;
  destruct (exec_call_inv Hc_sfv) as (?&?&?& vf & va & fd & vr0 & Hcf & Ha & Hargs & Hff & _ & Hfc_sfv & -> & _); cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_sfv Ha Hff) as ->;
  assert (Hm_le3 : (set_opttemp None vr0 (PTree.set mario_actions_moving._t'3 (Vsingle fv1) le2)) ! mario_actions_moving._m = Some (Vptr bm om)) by (cbn [set_opttemp]; rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le2);
  inv Hargs; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._m _) _ |- _ => inv H1; [rewrite PTree.gso, Hm_le2 in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
  lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'3 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
  lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; repeat match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end;
  assert (Hu1 : Mem.unchanged_on (fun b o => b <> bm \/ o < Ptrofs.unsigned om + 72 \/ Ptrofs.unsigned om + 96 <= o) m m2) by (eapply Mem.store_unchanged_on; [exact Hst1 | intros i Hi [Hne | [Hlo | Hhi]]; [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]]).
  assert (Hsin2 : gSineTable_intact m2 bsin) by (eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst1 | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin]).
  assert (Ly2 : Mem.load Mint16signed m2 bm (Ptrofs.unsigned om + 46) = Some (Vint yaw)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Lyaw | right; cbn; lia]).
  destruct (op_70_mario_set_forward_vel_contract lp m2 bm om bsin fv1 yaw _ _ _ H70 Hsym Hne_sin Hom Hsin2 Ly2 Hffv1 ltac:(lra) Hfc_sfv) as (Hu2 & Lfv3 & vx' & vz' & Lvx3 & Lvz3 & Lsvx3 & Lsvz3 & Hfvx & Hfvz & Hbx & Hbz & Hsq).
  assert (Hu12 : Mem.unchanged_on (fun b o => b <> bm \/ o < Ptrofs.unsigned om + 72 \/ Ptrofs.unsigned om + 96 <= o) m m3) by (eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2]).
  assert (Hfl3 : Mem.load Mint32 m3 bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl)) by (eapply Mem.load_unchanged_on; [exact Hu12 | intros i Hi; right; right; cbn [size_chunk] in Hi; lia | exact Hfl]).
  assert (Hft3 : Mem.load Mint16signed m3 bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype)) by (eapply Mem.load_unchanged_on; [exact Hu12 | intros; left; exact Hne_fl | exact Hft]).
  destruct (op_70_no_wind_sand lp m3 bm om bf ofl ftype H70 Hom Hofl Hfl3 Hft3 Hnsw) as (_ & Hwind3 & Hsand3).
  destruct (exec_seq_inv Hex3) as [(?&?&?&?& _ & Hc_s & Hex4) | [Hn Hc_s]]; [| destruct (exec_call_inv Hc_s) as (?&?&?&?&?&?&?& _&_&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_call_inv Hc_s) as (?&?&?& vf1 & va1 & fd1 & vr1 & Hcf1 & Ha1 & Hargs1 & Hff1 & _ & Hfc_s & -> & _); cbn [typeof classify_fun] in Hcf1; inv Hcf1; pose proof (ose_call_resolve_lp Hr_sand Ha1 Hff1) as ->;
  inv Hargs1; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._m _) _ |- _ => inv H1; [rewrite Hm_le3 in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end; destruct (Hsand3 _ _ _ Hfc_s) as [-> _].
  destruct (exec_seq_inv Hex4) as [(?&?&?&?& _ & Hc_w & Hret) | [Hn Hc_w]]; [| destruct (exec_call_inv Hc_w) as (?&?&?&?&?&?&?& _&_&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_call_inv Hc_w) as (?&?&?& vf2 & va2 & fd2 & vr2 & Hcf2 & Ha2 & Hargs2 & Hff2 & _ & Hfc_w & -> & _); cbn [typeof classify_fun] in Hcf2; inv Hcf2; pose proof (ose_call_resolve_lp Hr_wind Ha2 Hff2) as ->;
  inv Hargs2; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._m _) _ |- _ => inv H1; [cbn [set_opttemp] in *; rewrite Hm_le3 in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end; destruct (Hwind3 _ _ _ Hfc_w) as [-> _]; inv Hret.
  split; [exact Hu12 | exists fv1, vx', vz'; repeat match goal with |- _ /\ _ => split end; assumption].
Qed.

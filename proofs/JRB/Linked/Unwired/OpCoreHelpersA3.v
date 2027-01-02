(* OpCoreHelpersA3.v -- 70-TU Contracts for `mario_set_forward_vel` (`|fv| <= 350`,
   exact circular `gSineTable` Pythagoras) & `stationary_ground_step` (zeros `fwd/vx/vz`).
   NO `JRBTopAssembly`. 0 `Admitted`, 0 custom axioms, <= 250L. *)
From Coq Require Import Bool ZArith Reals List String Lia Lra Psatz PArith.BinPos. Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Generic_fmt Core.FLT Core.Round_pred Core.Round_NE IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario mario_step mario_actions_moving math_util.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpOutsideSaveCore OpGSineTable OpHSpeedCeiling120 OpClightHSpeedCore OpClightHSpeedHelpers OpClightHSpeedAirSwim OpClightHSpeedAirCommon OpClightHSpeedSlope OpClightHSpeedSlideHelpers OpTopTrueSpeedInvA OpTopTrueSpeedInvB OpCoreHelpersA.
Local Open Scope Z_scope.
Local Opaque jrb_linked_core jrb_linked_full_70 mario.prog mario_step.prog mario_actions_moving.prog math_util.prog prog_comp_env.
Local Notation f32_R x := (Binary.B2R 24 128 x). Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

(* 1. `mario_set_forward_vel` (70-TU, ANY `|fv_in| <= 350`, circular Pythagoras!) *)
Lemma hsp_f32_mul_comm_R : forall a b : float32,
  f32_fin a -> f32_fin b -> (Rabs (f32_R a) <= 1000)%R -> (Rabs (f32_R b) <= 1000)%R ->
  f32_fin (Float32.mul a b) /\ f32_R (Float32.mul a b) = f32_R (Float32.mul b a).
Proof.
  Local Transparent Float32.mul.
  intros a b Ha Hb Hba Hbb; pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE a b) as H1; pose proof (@Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE b a) as H2;
  set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R a * f32_R b)%R) in H1;
  rewrite Rmult_comm in H2; fold r in H2;
  pose proof (hsp_f32_round_NE_err_any (f32_R a * f32_R b)%R) as Er; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Er; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Er; fold r in Er;
  assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; assert (H24 : (bpow radix2 (-24) = / 16777216)%R) by (compute; lra); assert (H149 : (bpow radix2 (-149) <= 1)%R) by (eapply Rle_trans with (r2 := bpow radix2 0); [apply bpow_le; lia | compute; lra]); rewrite H24 in Er; assert (Hab : (Rabs (f32_R a * f32_R b) <= 1000000)%R) by (rewrite Rabs_mult; pose proof (Rabs_pos (f32_R a)); pose proof (Rabs_pos (f32_R b)); nra); destruct (Rabs_le_inv _ _ Er); destruct (Rabs_le_inv _ _ Hab); unfold Rabs; destruct (Rcase_abs r); lra);
  rewrite Hlt, Ha, Hb in H1, H2; cbn in H1, H2; destruct H1 as (E1 & F1 & _); destruct H2 as (E2 & _); unfold Float32.mul; split; [exact F1 | rewrite E1, E2; reflexivity].
  Local Opaque Float32.mul.
Qed.
Theorem op_70_mario_set_forward_vel_contract :
  forall lp m bm om bsin fv_in yaw t m' vres,
    jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin -> bsin <> bm ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned -> gSineTable_intact m bsin ->
    Mem.load Mint16signed m bm (Ptrofs.unsigned om + 46) = Some (Vint yaw) ->
    f32_fin fv_in -> (Rabs (f32_R fv_in) <= 350)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_mario_set_forward_vel) [Vptr bm om; Vsingle fv_in] t m' vres ->
    Mem.unchanged_on (fun b o => b <> bm \/ o < Ptrofs.unsigned om + 72 \/ Ptrofs.unsigned om + 96 <= o) m m' /\
    Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv_in) /\
    exists vx' vz' : float32,
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\ Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 88) = Some (Vsingle vx') /\ Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 92) = Some (Vsingle vz') /\
      f32_fin vx' /\ f32_fin vz' /\ (Rabs (f32_R vx') <= Rabs (f32_R fv_in))%R /\ (Rabs (f32_R vz') <= Rabs (f32_R fv_in))%R /\
      (f32_R vx' * f32_R vx' + f32_R vz' * f32_R vz' <= (10001 / 10000) * (f32_R fv_in * f32_R fv_in) + (1 / 64) * Rabs (f32_R fv_in) + 1 / 1024)%R.
Proof.
  intros lp m bm om bsin fv_in yaw t m' vres H70 Hsym Hne Hom Hsin Lyaw Hffv Hbfv Hfc.
  destruct (jrb_70_has_ms_hspeed_cenv lp H70) as (cm & _ & _ & Hcm & _&_&_&_&_& Hfo_fa & Hfo_vel & Hfo_fv & Hfo_svx & Hfo_svz & _).
  destruct (eval_funcall_no_vars_ret _ _ mario.f_mario_set_forward_vel _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex & _); cbn in Hbp; inv Hbp;
    cbn [fn_body mario.f_mario_set_forward_vel] in Hex; match type of Hex with exec_stmt _ _ _ ?LE _ _ _ _ _ _ => set (le0 := LE) in Hex end.
  assert (Hlm0 : le0 ! mario._m = Some (Vptr bm om)) by reflexivity.
  assert (Hu : Mem.unchanged_on (fun b o => b <> bm \/ o < Ptrofs.unsigned om + 72 \/ Ptrofs.unsigned om + 96 <= o) m m').
  { eapply proj1; eapply (ms_stmt_writes_only_preserves_W (globalenv lp) _ _ m _ _ _ _ _ bm om mario._m [mario_actions_moving._forwardVel; mario_actions_moving._slideVelX; mario_actions_moving._slideVelZ] [mario_actions_moving._vel] [] Hex).
    - vm_cast_no_check (eq_refl true).
    - exact Hlm0.
    - exact Hom.
    - intros f co ofs bf0 Hin Hco Hfo; change mario._MarioState with mario_actions_moving._MarioState in Hco; rewrite Hcm in Hco; inv Hco; destruct Hin as [<-|[<-|[<-|[]]]]; first [rewrite Hfo_fv in Hfo | rewrite Hfo_svx in Hfo | rewrite Hfo_svz in Hfo]; inv Hfo; repeat split; lia.
    - intros f co ofs bf0 [<-|[]] Hco Hfo; change mario._MarioState with mario_actions_moving._MarioState in Hco; rewrite Hcm in Hco; inv Hco; rewrite Hfo_vel in Hfo; inv Hfo; repeat split; lia.
    - intros ? ? ? ? ? ? ? ? []. }
  split; [exact Hu |].
  assert (Hfa_rd : forall leX mX v, leX ! mario._m = Some (Vptr bm om) -> Mem.load Mint16signed mX bm (Ptrofs.unsigned om + 46) = Some (Vint yaw) ->
    eval_expr (globalenv lp) empty_env leX mX (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr))) (Tstruct mario._MarioState noattr)) mario._faceAngle (tarray tshort 3)) (Econst_int (Int.repr 1) tint) (tptr tshort)) tshort) v -> v = Vint yaw).
  { intros leX mX v Hlm Ly He; clear -Hcm Hfo_fa Hom Hlm Ly He; inv He; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => hsp_inv_deref Hd end;
    lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with H2 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv H2; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fa Hlm Hl) as (-> & -> & ->) end; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => hsp_inv_deref Hd end end;
    lazymatch goal with H3 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H3; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int Val.offset_ptr sizeof Archi.ptr64] in Hs; inv Hs end;
    assert (Ho46 : Ptrofs.unsigned (Ptrofs.add (Ptrofs.add om (Ptrofs.repr 44)) (Ptrofs.mul (Ptrofs.repr 2) (Ptrofs.of_ints (Int.repr 1)))) = Ptrofs.unsigned om + 46) by (unfold Ptrofs.of_ints; rewrite Int.signed_repr by (destruct ose_int_bounds as (?&?&?); lia); rewrite Ptrofs.add_assoc; unfold Ptrofs.mul, Ptrofs.add; rewrite (Ptrofs.unsigned_repr 2), (Ptrofs.unsigned_repr 1), (Ptrofs.unsigned_repr (2*1)), (Ptrofs.unsigned_repr 44), (Ptrofs.unsigned_repr (44+2*1)) by (rewrite obj_ptrofs_max_unsigned; lia); apply Ptrofs.unsigned_repr; pose proof (Ptrofs.unsigned_range om); lia);
    rewrite Ho46, Ly in *; congruence. }
  destruct (exec_seq_inv Hex) as [(?&le1&m1&?& _ & Ha0 & Hex1) | [Hn Ha0]]; [| destruct (exec_assign_inv Ha0) as (?&?&?&?&?& _&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_assign_inv Ha0) as (?&?&?&?&?& Hla0 & Hra0 & Hca0 & Hasa0 & _ & -> & _); destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hlm0 Hla0) as (-> & -> & ->);
  inv Hra0; [lazymatch goal with E : le0 ! mario._forwardVel = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
  cbn [typeof] in Hca0; rewrite hsp_sem_cast_f32 in Hca0; inv Hca0; pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa0) as Hst0; rewrite hsp_ptrofs_add_small in Hst0 by lia.
  assert (Lfv1 : Mem.load Mfloat32 m1 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv_in)) by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst0); reflexivity).
  assert (Ly1 : Mem.load Mint16signed m1 bm (Ptrofs.unsigned om + 46) = Some (Vint yaw)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst0); [exact Lyaw | right; cbn; lia]).
  assert (Hsin1 : gSineTable_intact m1 bsin) by (eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst0 | intros ? ? ->; exact (Hne eq_refl)] | exact Hsin]).
  destruct (exec_seq_inv Hex1) as [(?&le2&m2&?& _ & Hsvx & Hex2) | [Hn Hsvx]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsvx]; reflexivity].
  destruct (exec_seq_inv Hsvx) as [(?&?&?&?& _ & S6 & R6) | [Hn S6]]; [| destruct (exec_set_inv S6) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S6) as (v6 & Hv6 & _ & -> & -> & _); pose proof (Hfa_rd _ _ _ Hlm0 Ly1 Hv6) as ->.
  destruct (exec_seq_inv R6) as [(?&?&?&?& _ & S7 & R7) | [Hn S7]]; [| destruct (exec_set_inv S7) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S7) as (v7 & Hv7 & _ & -> & -> & _).
  eapply hsp_eval_sins_exact with (yaw := yaw) in Hv7 as (Hk & s & -> & Hnth_s & Hfs & Hbs);
    [| exact Hsym | exact Hsin1 | left; reflexivity | intros v0 H0; inv H0; [rewrite PTree.gss in *; congruence | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]].
  destruct (exec_seq_inv R7) as [(?&?&?&?& _ & S8 & Hax) | [Hn S8]]; [| destruct (exec_set_inv S8) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S8) as (v8 & Hv8 & _ & -> & -> & _);
  assert (Hlm1 : (PTree.set mario._t'7 (Vsingle s) (PTree.set mario._t'6 (Vint yaw) le0)) ! mario._m = Some (Vptr bm om)) by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hlm0);
  pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hlm1 Hv8) as E8; rewrite Lfv1 in E8; inv E8.
  destruct (exec_assign_inv Hax) as (?&?&?&?&?& Hlax & Hrax & Hcax & Hasax & _ & -> & _); assert (Hlm2x : (PTree.set mario._t'8 (Vsingle fv_in) (PTree.set mario._t'7 (Vsingle s) (PTree.set mario._t'6 (Vint yaw) le0))) ! mario._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hlm1);
  destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svx Hlm2x Hlax) as (-> & -> & ->);
  inv Hrax; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
  lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario._t'7 _) _ |- _ => inv H1; [lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gso, PTree.gss in E by (apply Pos.eqb_neq; reflexivity); inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
  lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario._t'8 _) _ |- _ => inv H1; [lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
  lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; inv Hs end;
  cbn [typeof] in Hcax; rewrite hsp_sem_cast_f32 in Hcax; inv Hcax; pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasax) as Hstx; rewrite hsp_ptrofs_add_small in Hstx by lia;
  set (vx' := Float32.mul s fv_in) in *.
  assert (Lfv2 : Mem.load Mfloat32 m2 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv_in)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hstx); [exact Lfv1 | right; cbn; lia]).
  assert (Lvx2 : Mem.load Mfloat32 m2 bm (Ptrofs.unsigned om + 88) = Some (Vsingle vx')) by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hstx); reflexivity).
  assert (Ly2 : Mem.load Mint16signed m2 bm (Ptrofs.unsigned om + 46) = Some (Vint yaw)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hstx); [exact Ly1 | right; cbn; lia]).
  assert (Hsin2 : gSineTable_intact m2 bsin) by (eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hstx | intros ? ? ->; exact (Hne eq_refl)] | exact Hsin1]).
  destruct (exec_seq_inv Hex2) as [(?&le3&m3&?& _ & Hsvz & Hvels) | [Hn Hsvz]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsvz]; reflexivity].
  destruct (exec_seq_inv Hsvz) as [(?&?&?&?& _ & S3 & R3) | [Hn S3]]; [| destruct (exec_set_inv S3) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S3) as (v3 & Hv3 & _ & -> & -> & _); pose proof (Hfa_rd _ _ _ Hlm2x Ly2 Hv3) as ->.
  destruct (exec_seq_inv R3) as [(?&?&?&?& _ & S4 & R4) | [Hn S4]]; [| destruct (exec_set_inv S4) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S4) as (v4 & Hv4 & _ & -> & -> & _).
  eapply hsp_eval_coss_exact with (yaw := yaw) in Hv4 as (_ & c & -> & Hnth_c & Hfc_c & Hbc);
    [| exact Hsym | exact Hsin2 | left; reflexivity | intros v0 H0; inv H0; [rewrite PTree.gss in *; congruence | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]].
  destruct (exec_seq_inv R4) as [(?&?&?&?& _ & S5 & Haz) | [Hn S5]]; [| destruct (exec_set_inv S5) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S5) as (v5 & Hv5 & _ & -> & -> & _);
  assert (Hlm2b : (PTree.set mario._t'4 (Vsingle c) (PTree.set mario._t'3 (Vint yaw) (PTree.set mario._t'8 (Vsingle fv_in) (PTree.set mario._t'7 (Vsingle s) (PTree.set mario._t'6 (Vint yaw) le0))))) ! mario._m = Some (Vptr bm om)) by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hlm2x);
  pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hlm2b Hv5) as E5; rewrite Lfv2 in E5; inv E5.
  destruct (exec_assign_inv Haz) as (?&?&?&?&?& Hlaz & Hraz & Hcaz & Hasaz & _ & -> & _); assert (Hlm3 : (PTree.set mario._t'5 (Vsingle fv_in) (PTree.set mario._t'4 (Vsingle c) (PTree.set mario._t'3 (Vint yaw) (PTree.set mario._t'8 (Vsingle fv_in) (PTree.set mario._t'7 (Vsingle s) (PTree.set mario._t'6 (Vint yaw) le0)))))) ! mario._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hlm2b);
  destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svz Hlm3 Hlaz) as (-> & -> & ->);
  inv Hraz; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
  lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario._t'4 _) _ |- _ => inv H1; [lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gso, PTree.gss in E by (apply Pos.eqb_neq; reflexivity); inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
  lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario._t'5 _) _ |- _ => inv H1; [lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
  lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; inv Hs end;
  cbn [typeof] in Hcaz; rewrite hsp_sem_cast_f32 in Hcaz; inv Hcaz; pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasaz) as Hstz; rewrite hsp_ptrofs_add_small in Hstz by lia;
  set (vz' := Float32.mul c fv_in) in *.
  assert (Lfv3 : Mem.load Mfloat32 m3 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv_in)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hstz); [exact Lfv2 | right; cbn; lia]).
  assert (Lvx3 : Mem.load Mfloat32 m3 bm (Ptrofs.unsigned om + 88) = Some (Vsingle vx')) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hstz); [exact Lvx2 | right; cbn; lia]).
  assert (Lvz3 : Mem.load Mfloat32 m3 bm (Ptrofs.unsigned om + 92) = Some (Vsingle vz')) by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hstz); reflexivity).
  destruct (exec_seq_inv Hvels) as [(?&le4&m4&?& _ & Hcp0 & Hcp2) | [Hn Hcp0]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hcp0]; reflexivity].
  destruct (exec_seq_inv Hcp0) as [(?&?&?&?& _ & S2 & Ha0v) | [Hn S2]]; [| destruct (exec_set_inv S2) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S2) as (v2 & Hv2 & _ & -> & -> & _); pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svx ltac:(lia) Hom Hlm3 Hv2) as E2; rewrite Lvx3 in E2; inv E2.
  destruct (exec_assign_inv Ha0v) as (?&?&?&?&?& Hla0v & Hra0v & Hca0v & Hasa0v & _ & -> & _); match type of Hlm3 with ?L ! _ = _ => assert (Hlm4 : (PTree.set mario._t'2 (Vsingle vx') L) ! mario._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hlm3) end;
  destruct (hsp_eval_vel_lvalue _ _ _ _ _ _ _ 0 _ _ _ Hcm Hfo_vel ltac:(lia) Hlm4 Hla0v) as (-> & -> & ->);
  inv Hra0v; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
  lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario._t'2 _) _ |- _ => inv H1; [lazymatch goal with E : _ ! mario._t'2 = Some _ |- _ => rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
  lazymatch goal with Hc : sem_cast (Vsingle _) _ _ _ = Some _ |- _ => cbn [typeof] in Hc; rewrite hsp_sem_cast_f32 in Hc; inv Hc end;
  cbn [typeof] in Hca0v; rewrite hsp_sem_cast_f32 in Hca0v; inv Hca0v;
  pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa0v) as Hstv0; rewrite hsp_vel_ofs in Hstv0 by lia; replace (72 + 4 * 0) with 72 in Hstv0 by lia.
  assert (Lfv4 : Mem.load Mfloat32 m4 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv_in)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hstv0); [exact Lfv3 | right; cbn; lia]).
  assert (Lvx4 : Mem.load Mfloat32 m4 bm (Ptrofs.unsigned om + 88) = Some (Vsingle vx')) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hstv0); [exact Lvx3 | right; cbn; lia]).
  assert (Lvz4 : Mem.load Mfloat32 m4 bm (Ptrofs.unsigned om + 92) = Some (Vsingle vz')) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hstv0); [exact Lvz3 | right; cbn; lia]).
  assert (Lv0_4 : Mem.load Mfloat32 m4 bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx')) by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hstv0); reflexivity).
  destruct (exec_seq_inv Hcp2) as [(?&?&?&?& _ & S1 & Ha2v) | [Hn S1]]; [| destruct (exec_set_inv S1) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S1) as (v1 & Hv1 & _ & -> & -> & _); pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_svz ltac:(lia) Hom Hlm4 Hv1) as E1; rewrite Lvz4 in E1; inv E1.
  destruct (exec_assign_inv Ha2v) as (?&?&?&?&?& Hla2v & Hra2v & Hca2v & Hasa2v & _ & -> & _); match type of Hlm4 with ?L ! _ = _ => assert (Hlm5 : (PTree.set mario._t'1 (Vsingle vz') L) ! mario._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hlm4) end;
  destruct (hsp_eval_vel_lvalue _ _ _ _ _ _ _ 2 _ _ _ Hcm Hfo_vel ltac:(lia) Hlm5 Hla2v) as (-> & -> & ->);
  inv Hra2v; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
  lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario._t'1 _) _ |- _ => inv H1; [lazymatch goal with E : _ ! mario._t'1 = Some _ |- _ => rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
  lazymatch goal with Hc : sem_cast (Vsingle _) _ _ _ = Some _ |- _ => cbn [typeof] in Hc; rewrite hsp_sem_cast_f32 in Hc; inv Hc end;
  cbn [typeof] in Hca2v; rewrite hsp_sem_cast_f32 in Hca2v; inv Hca2v;
  pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa2v) as Hstv2; rewrite hsp_vel_ofs in Hstv2 by lia; replace (72 + 4 * 2) with 80 in Hstv2 by lia.
  destruct (gSineTable_sq_sum_le_10001 _ s c Hk Hnth_s Hnth_c) as (_ & _ & Hsc).
  destruct (hsp_f32_mul_trig_pair_sq fv_in s c Hffv Hfs Hfc_c Hbfv Hbs Hbc Hsc) as (Hfx & Hfz & Hbx & Hbz & Hsq).
  destruct (hsp_f32_mul_comm_R s fv_in Hfs Hffv ltac:(apply Rabs_le; clear -Hbs; lra) ltac:(clear -Hbfv; lra)) as [Hvx_f Hvx_r]; fold vx' in Hvx_f, Hvx_r.
  destruct (hsp_f32_mul_comm_R c fv_in Hfc_c Hffv ltac:(apply Rabs_le; clear -Hbc; lra) ltac:(clear -Hbfv; lra)) as [Hvz_f Hvz_r]; fold vz' in Hvz_f, Hvz_r.
  split; [rewrite (Mem.load_store_other _ _ _ _ _ _ Hstv2); [exact Lfv4 | right; cbn; lia] |].
  exists vx', vz'; repeat match goal with |- _ /\ _ => split end;
    [rewrite (Mem.load_store_other _ _ _ _ _ _ Hstv2); [exact Lv0_4 | right; cbn; lia] | rewrite (Mem.load_store_same _ _ _ _ _ _ Hstv2); reflexivity
    |rewrite (Mem.load_store_other _ _ _ _ _ _ Hstv2); [exact Lvx4 | right; cbn; lia] | rewrite (Mem.load_store_other _ _ _ _ _ _ Hstv2); [exact Lvz4 | right; cbn; lia]
    |exact Hvx_f | exact Hvz_f | rewrite Hvx_r; exact Hbx | rewrite Hvz_r; exact Hbz | rewrite Hvx_r, Hvz_r; exact Hsq].
Qed.

(* 2. `stationary_ground_step` (70-TU): zeros `fwd`/`vx`/`vz`/`svx`/`svz` & preserves `faceAngle`/`action` *)
Theorem op_70_stationary_ground_step_zeros_vel :
  forall lp m bm b_o om_o bf ofl bsin ftype yaw t m' vres,
    jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin -> bsin <> bm -> b_o <> bm -> bf <> bm ->
    Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned -> gSineTable_intact m bsin -> Mem.valid_block m b_o ->
    Mem.load Mptr m bm 136 = Some (Vptr b_o om_o) -> Mem.load Mptr m bm 104 = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) -> jrb_floor_no_sand_wind ftype ->
    Mem.load Mint16signed m bm 46 = Some (Vint yaw) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_step.f_stationary_ground_step) [Vptr bm Ptrofs.zero] t m' vres ->
    exists fv' vx' vz' : float32,
      Mem.load Mfloat32 m' bm 84 = Some (Vsingle fv') /\ Mem.load Mfloat32 m' bm 72 = Some (Vsingle vx') /\ Mem.load Mfloat32 m' bm 80 = Some (Vsingle vz') /\
      Mem.load Mfloat32 m' bm 88 = Some (Vsingle vx') /\ Mem.load Mfloat32 m' bm 92 = Some (Vsingle vz') /\
      f32_fin fv' /\ f32_R fv' = 0%R /\ f32_fin vx' /\ f32_R vx' = 0%R /\ f32_fin vz' /\ f32_R vz' = 0%R.
Proof.
  intros lp m bm b_o om_o bf ofl bsin ftype yaw t m' vres H70 Hsym Hne_sin Hne_o Hne_fl Hofl Hsin Hvbo Lmo Lfl Lft Hnsw Lyaw Hfc.
  destruct (jrb_70_has_ms_hspeed_cenv lp H70) as (cm & _ & _ & Hcm & _).
  destruct (jrb_70_resolves_hspeed_fns lp H70) as (_&_&_&_&_&_&_&_&_&_&_&_&_& Hr_vc & Hr_vs &_&_&_&_& Hr_sfv &_& Hr_sand & Hr_wind &_).
  destruct (check_ms_mo_pos_elim _ _ _ (fun id co H => linkorder_genv_cenv_extends lp mario_actions_moving.prog id co (jrb_70_LO_core lp _ H70 jrb_core_LO_moving) H) check_ms_mo_pos_true Hcm) as [Hfo_mo Hfo_pos].
  destruct (eval_funcall_no_vars_ret _ _ mario_step.f_stationary_ground_step _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex & _); cbn in Hbp; inv Hbp; cbn [fn_body mario_step.f_stationary_ground_step] in Hex.
  destruct (exec_seq_inv Hex) as [(?&le1&m1&?& _ & Hs_mo & Hex1) | [Hn Hs_mo]]; [| destruct (exec_set_inv Hs_mo) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs_mo) as (vmo & Hvmo & _ & -> & -> & _); unfold Mptr in Lmo, Lfl; change Archi.ptr64 with false in Lmo, Lfl.
  assert (H0 : Ptrofs.unsigned Ptrofs.zero + 256 <= Ptrofs.max_unsigned) by (change (Ptrofs.unsigned Ptrofs.zero) with 0; change Ptrofs.max_unsigned with 4294967295; lia).
  pose proof (hsp_eval_ptr_field_read _ _ _ mario_step._m _ _ _ bm Ptrofs.zero _ _ _ _ Hcm Hfo_mo ltac:(lia) H0 (PTree.gss _ _ _) ltac:(change (Ptrofs.unsigned Ptrofs.zero + 136) with 136; exact Lmo) _ Hvmo) as ->.
  destruct (exec_seq_inv Hex1) as [(?&le2&m2&?& _ & Hs_sr & Hex2) | [Hn Hs_sr]]; [| destruct (exec_set_inv Hs_sr) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs_sr) as (?&_&_&->&->&_).
  destruct (exec_seq_inv Hex2) as [(?&le3&m3&?& _ & Hc_sfv & Hex3) | [Hn Hc_sfv]]; [| destruct (exec_call_inv Hc_sfv) as (?&?&?&?&?&?&?& _&_&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_call_inv Hc_sfv) as (?&?&?& vf & va & fd & vr & Hcf & Ha & Hargs & Hff & _ & Hfc_sfv & -> & _); cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_sfv Ha Hff) as ->.
  inv Hargs; lazymatch goal with Hx : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Hx; [lazymatch goal with E : _ ! _ = Some _ |- _ => repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hx : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv Hx; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; repeat match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end.
  assert (Hf0 : f32_fin (Float32.of_bits (Int.repr 0)) /\ f32_R (Float32.of_bits (Int.repr 0)) = 0%R) by (split; [vm_compute; reflexivity | change (Float32.of_bits (Int.repr 0)) with (Binary.B754_zero 24 128 false); reflexivity]).
  destruct (op_70_mario_set_forward_vel_contract lp m bm Ptrofs.zero bsin (Float32.of_bits (Int.repr 0)) yaw _ _ _ H70 Hsym Hne_sin H0 Hsin ltac:(change (Ptrofs.unsigned Ptrofs.zero + 46) with 46; exact Lyaw) (proj1 Hf0) ltac:(rewrite (proj2 Hf0), Rabs_R0; lra) Hfc_sfv)
    as (Hu3 & Lfv3 & vx' & vz' & Lvx3 & Lvz3 & Lsvx3 & Lsvz3 & Hfvx & Hfvz & Hbx & Hbz & _);
    change (Ptrofs.unsigned Ptrofs.zero + 84) with 84 in Lfv3; change (Ptrofs.unsigned Ptrofs.zero + 72) with 72 in Lvx3; change (Ptrofs.unsigned Ptrofs.zero + 80) with 80 in Lvz3; change (Ptrofs.unsigned Ptrofs.zero + 88) with 88 in Lsvx3; change (Ptrofs.unsigned Ptrofs.zero + 92) with 92 in Lsvz3.
  assert (Hrvx : f32_R vx' = 0%R) by (rewrite (proj2 Hf0), Rabs_R0 in Hbx; unfold Rabs in Hbx; destruct (Rcase_abs (f32_R vx')); lra).
  assert (Hrvz : f32_R vz' = 0%R) by (rewrite (proj2 Hf0), Rabs_R0 in Hbz; unfold Rabs in Hbz; destruct (Rcase_abs (f32_R vz')); lra).
  assert (Lfl3 : Mem.load Mint32 m3 bm (Ptrofs.unsigned Ptrofs.zero + 104) = Some (Vptr bf ofl)) by (change (Ptrofs.unsigned Ptrofs.zero + 104) with 104; eapply Mem.load_unchanged_on; [exact Hu3 | intros i Hi; right; right; change (Ptrofs.unsigned Ptrofs.zero) with 0; cbn [size_chunk] in Hi; lia | exact Lfl]).
  assert (Lft3 : Mem.load Mint16signed m3 bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype)) by (eapply Mem.load_unchanged_on; [exact Hu3 | intros; left; exact Hne_fl | exact Lft]).
  assert (Hvbm3 : Mem.valid_block m3 bm) by (eapply Mem.load_valid_access in Lfv3 as [Hp _]; eapply Mem.perm_valid_block; exact (Hp 84 ltac:(cbn; lia))).
  destruct (op_70_no_wind_sand lp m3 bm Ptrofs.zero bf ofl ftype H70 H0 Hofl Lfl3 Lft3 Hnsw) as (_ & Hwind3 & Hsand3).
  destruct (exec_seq_inv Hex3) as [(?&le4&m4&?& _ & Hsand & Hex4) | [Hn Hsand]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hsand]; reflexivity].
  destruct (exec_seq_inv Hsand) as [(?&?&?&?& _ & Hc_s & Hs_s) | [Hn Hc_s]]; [| destruct (exec_call_inv Hc_s) as (?&?&?&?&?&?&?& _&_&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_call_inv Hc_s) as (?&?&?& vf1 & va1 & fd1 & vr1 & Hcf1 & Ha1 & Hargs1 & Hff1 & _ & Hfc_s & -> & _); cbn [typeof classify_fun] in Hcf1; inv Hcf1; pose proof (ose_call_resolve_lp Hr_sand Ha1 Hff1) as ->.
  inv Hargs1; lazymatch goal with Hx : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Hx; [lazymatch goal with E : _ ! _ = Some _ |- _ => cbn [set_opttemp] in E; repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end; destruct (Hsand3 _ _ _ Hfc_s) as [-> ->].
  destruct (exec_set_inv Hs_s) as (vs & Hvs & _ & -> & -> & _); inv Hvs; [lazymatch goal with E : _ ! _ = Some _ |- _ => cbn [set_opttemp] in E; rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  destruct (exec_seq_inv Hex4) as [(?&le5&m5&?& _ & Hwind & Hex5) | [Hn Hwind]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hwind]; reflexivity].
  destruct (exec_seq_inv Hwind) as [(?&?&?&?& _ & Hc_w & Hs_w) | [Hn Hc_w]]; [| destruct (exec_call_inv Hc_w) as (?&?&?&?&?&?&?& _&_&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_call_inv Hc_w) as (?&?&?& vf2 & va2 & fd2 & vr2 & Hcf2 & Ha2 & Hargs2 & Hff2 & _ & Hfc_w & -> & _); cbn [typeof classify_fun] in Hcf2; inv Hcf2; pose proof (ose_call_resolve_lp Hr_wind Ha2 Hff2) as ->.
  inv Hargs2; lazymatch goal with Hx : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Hx; [lazymatch goal with E : _ ! _ = Some _ |- _ => cbn [set_opttemp] in E; repeat (rewrite PTree.gso in E by (apply Pos.eqb_neq; reflexivity)); rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end; lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end; destruct (Hwind3 _ _ _ Hfc_w) as [-> ->].
  destruct (exec_set_inv Hs_w) as (vw & Hvw & _ & -> & -> & _); inv Hvw; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_step._takeStep _) _ |- _ => inv H1; [lazymatch goal with E : _ ! _ = Some _ |- _ => cbn [set_opttemp] in E; rewrite PTree.gso, PTree.gss in E by (apply Pos.eqb_neq; reflexivity); inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar mario_step._t'2 _) _ |- _ => inv H2; [lazymatch goal with E : _ ! _ = Some _ |- _ => cbn [set_opttemp] in E; rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hs : sem_binary_operation _ Oor _ _ _ _ _ = Some _ |- _ => cbn in Hs; rewrite ?Int.or_zero in Hs; inv Hs end.
  destruct (exec_seq_inv Hex5) as [(?&le6&m6&?& _ & Hif & Hret) | [Hn Hif]]; [| exfalso; apply Hn; destruct (exec_if_inv Hif) as (?&?&He0&Hb0&Hbr); inv He0; [lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; unfold bool_val, classify_bool in Hb0; cbn in Hb0; rewrite ?Int.eq_true in Hb0; inv Hb0; eapply stmt_is_normal_sound; [| exact Hbr]; reflexivity].
  destruct (exec_if_inv Hif) as (?&?&He0&Hb0&Helse); inv He0; [lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gss in E; inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; unfold bool_val, classify_bool in Hb0; cbn in Hb0; rewrite ?Int.eq_true in Hb0; inv Hb0; inv Hret.
  assert (Hmo_else : forall leX mX f tf vv, leX ! mario_step._marioObj = Some (Vptr b_o om_o) ->
    eval_expr (globalenv lp) empty_env leX mX (Efield (Efield (Efield (Ederef (Etempvar mario_step._marioObj (tptr (Tstruct mario_step._Object noattr))) (Tstruct mario_step._Object noattr)) mario_step._header (Tstruct mario_step._ObjectNode noattr)) mario_step._gfx (Tstruct mario_step._GraphNodeObject noattr)) f tf) vv ->
    (match tf with Tarray _ _ _ => True | _ => False end) -> exists o_d, vv = Vptr b_o o_d)
    by (intros leX mX f tf vv Hlo He Htf; clear -Hlo He Htf; destruct tf; try contradiction; repeat match goal with H1 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv H1; match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; cbn [access_mode] in *; try discriminate; try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end; match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; [| cbn [typeof] in *; discriminate] end | H1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv H1; match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; cbn [access_mode] in *; try discriminate; try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end; match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end | H1 : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv H1; [rewrite Hlo in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; eexists; reflexivity).
  assert (Hu_fin : Mem.unchanged_on (fun b o => b = bm /\ 72 <= o < 96) m3 m').
  { destruct (exec_seq_inv Helse) as [(?&le5a&m5a&?& _ & Hpy_set & Helse2) | [Hn Hpy_set]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hpy_set]; reflexivity].
    assert (Hu5a : Mem.unchanged_on (fun b o => b = bm /\ 72 <= o < 96) m3 m5a).
    { eapply proj1; eapply (ms_stmt_writes_only_preserves_W (globalenv lp) _ _ m3 _ _ _ _ _ bm Ptrofs.zero mario_step._m [] [mario_step._pos] [] Hpy_set);
        [vm_cast_no_check (eq_refl true) | cbn [set_opttemp]; repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); apply PTree.gss | exact H0 | intros ? ? ? ? [] | intros f co ofs bf0 [<-|[]] Hco Hfo; change mario._MarioState with mario_actions_moving._MarioState in Hco; rewrite Hcm in Hco; inv Hco; rewrite Hfo_pos in Hfo; inv Hfo; repeat split; try lia; intros i Hi [_ Hw]; change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hi; lia | intros ? ? ? ? ? ? ? ? []]. }
    assert (Hlo5a : le5a ! mario_step._marioObj = Some (Vptr b_o om_o)) by (destruct (exec_seq_inv Hpy_set) as [(?&?&?&?& _ & S0 & Ha_py) | [Hn S0]]; [destruct (exec_set_inv S0) as (?&_&_&->&->&_); destruct (exec_assign_inv Ha_py) as (?&?&?&?&?& _&_&_&_&_&->&_); cbn [set_opttemp]; repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); apply PTree.gss | destruct (exec_set_inv S0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]).
    destruct (exec_seq_inv Helse2) as [(?&le5b&m5b&?& _ & Hc_vc & Helse3) | [Hn Hc_vc]]; [| destruct (exec_call_inv Hc_vc) as (?&?&?&?&?&?&?& _&_&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_call_inv Hc_vc) as (?&?&?& vf3 & va3 & fd3 & vr3 & Hcf3 & Ha3 & Hargs3 & Hff3 & _ & Hfc_vc & -> & _); cbn [typeof classify_fun] in Hcf3; inv Hcf3; pose proof (ose_call_resolve_lp Hr_vc Ha3 Hff3) as ->;
    inv Hargs3; lazymatch goal with He1 : eval_expr _ _ _ _ (Efield _ mario_step._pos _) _ |- _ => destruct (Hmo_else _ _ _ _ _ Hlo5a He1 I) as (od1 & ->) end; lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end;
    assert (Hvbm5a : Mem.valid_block m5a bm) by (eapply Mem.valid_block_unchanged_on; [exact Hu5a | exact Hvbm3]); assert (Hvbo5a : Mem.valid_block m5a b_o) by (eapply Mem.valid_block_unchanged_on; [exact Hu5a | eapply Mem.valid_block_unchanged_on; [exact Hu3 | exact Hvbo]]);
    pose proof (vec3_ptr_arg_unchanged_other (globalenv lp) _ m5a b_o od1 _ _ _ _ bm (or_introl eq_refl) Hne_o Hvbm5a Hvbo5a Hfc_vc) as Hu5b.
    destruct (exec_seq_inv Helse3) as [(?&le5c&m5c&?& _ & Hs_fa & Hc_vs) | [Hn Hs_fa]]; [| destruct (exec_set_inv Hs_fa) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv Hs_fa) as (v_fa&_&_&->&->&_).
    destruct (exec_call_inv Hc_vs) as (?&?&?& vf4 & va4 & fd4 & vr4 & Hcf4 & Ha4 & Hargs4 & Hff4 & _ & Hfc_vs & -> & _); cbn [typeof classify_fun] in Hcf4; inv Hcf4; pose proof (ose_call_resolve_lp Hr_vs Ha4 Hff4) as ->;
    assert (Hlo5c : (PTree.set mario_step._t'4 v_fa (set_opttemp None vr3 le5a)) ! mario_step._marioObj = Some (Vptr b_o om_o)) by (cbn [set_opttemp]; rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hlo5a);
    inv Hargs4; lazymatch goal with He1 : eval_expr _ _ _ _ (Efield _ mario_step._angle _) _ |- _ => destruct (Hmo_else _ _ _ _ _ Hlo5c He1 I) as (od2 & ->) end; lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; inv Hc end;
    assert (Hvbm5b : Mem.valid_block m5b bm) by (eapply Mem.valid_block_unchanged_on; [exact Hu5b | exact Hvbm5a]); assert (Hvbo5b : Mem.valid_block m5b b_o) by (eapply Mem.valid_block_unchanged_on; [exact Hu5b | exact Hvbo5a]);
    pose proof (vec3_ptr_arg_unchanged_other (globalenv lp) _ m5b b_o od2 _ _ _ _ bm (or_intror eq_refl) Hne_o Hvbm5b Hvbo5b Hfc_vs) as Hu5c;
    eapply Mem.unchanged_on_trans; [exact Hu5a | eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu5b | intros b _ [-> _] _; reflexivity] | eapply Mem.unchanged_on_implies; [exact Hu5c | intros b _ [-> _] _; reflexivity]]]. }
  exists (Float32.of_bits (Int.repr 0)), vx', vz'; repeat match goal with |- _ /\ _ => split end; try assumption;
    try exact (proj1 Hf0); try exact (proj2 Hf0);
    (eapply Mem.load_unchanged_on; [exact Hu_fin | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | assumption]).
Qed.

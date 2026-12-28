(* OpCoreHelpersA2.v -- 70-TU Contracts for `update_swimming_speed` (`|fv'| <= 28`,
   NEVER writes `slideVelX`/`slideVelZ`), `mario_set_forward_vel` (`|fv| <= 350`,
   circular `gSineTable` Pythagoras), & `stationary_ground_step` (zeros `fwd/vx/vz`).
   NO `JRBTopAssembly`. 0 `Admitted`, 0 custom axioms, <= 250L. *)
From Coq Require Import Bool ZArith Reals List String Lia Lra Psatz PArith.BinPos. Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Generic_fmt Core.FLT Core.Round_pred Core.Round_NE IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario mario_step mario_actions_moving mario_actions_submerged math_util.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpOutsideSaveCore OpGSineTable OpHSpeedCeiling120 OpClightHSpeedCore OpClightHSpeedHelpers OpClightHSpeedAirSwim OpClightHSpeedAirCommon OpClightHSpeedSlope OpClightHSpeedSlideHelpers OpTopTrueSpeedInvA OpTopTrueSpeedInvB OpCoreHelpersA.
Local Open Scope Z_scope.
Local Opaque jrb_linked_core jrb_linked_full_70 mario.prog mario_step.prog mario_actions_moving.prog mario_actions_submerged.prog math_util.prog prog_comp_env.
Local Notation f32_R x := (Binary.B2R 24 128 x). Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

(* 1. `update_swimming_speed` (70-TU): `|fv'| <= 28 <= 32`, `vx'^2+vz'^2 <= 2048`,
      AND NEVER writes `slideVelX`/`slideVelZ`/`faceAngle`/`pos`/`action`! *)
Local Transparent Float32.sub.
Theorem op_70_update_swimming_speed_contract :
  forall lp m bm om bsin decel fv0 t m' vres,
    jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin -> bsin <> bm ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned -> gSineTable_intact m bsin ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv0) ->
    f32_fin fv0 -> (Rabs (f32_R fv0) <= 1000000)%R -> f32_fin decel -> (0 <= f32_R decel)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_submerged.f_update_swimming_speed) [Vptr bm om; Vsingle decel] t m' vres ->
    Mem.unchanged_on (fun b o => b <> bm \/ o < Ptrofs.unsigned om + 72 \/ Ptrofs.unsigned om + 88 <= o) m m' /\
    exists fv' vx' vz' : float32,
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz') /\
      f32_fin fv' /\ (-1 <= f32_R fv' <= 28)%R /\ (Rabs (f32_R fv') <= 32)%R /\
      f32_fin vx' /\ f32_fin vz' /\ (Rabs (f32_R vx') <= 28)%R /\ (Rabs (f32_R vz') <= 28)%R /\
      (f32_R vx' * f32_R vx' + f32_R vz' * f32_R vz' <= 2048)%R.
Proof.
  intros lp m bm om bsin decel fv0 t m' vres H70 Hsym Hne Hom Hsin Hfv0 Hffv0 Hfv0_rg Hfd Hdec0 Hfc.
  destruct (jrb_70_has_ms_hspeed_cenv lp H70) as (cm & _ & _ & Hcm & _&_&_&_&_&_& Hfo_vel & Hfo_fv & _).
  destruct (jrb_70_resolves_hspeed_fns lp H70) as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& Hr_buoy &_).
  destruct (op_70_hspeed_helpers_readonly lp H70) as (_&_&_&_&_& Hro_buoy &_).
  destruct (eval_funcall_no_vars_ret _ _ mario_actions_submerged.f_update_swimming_speed _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex & _); cbn in Hbp; inv Hbp;
    cbn [fn_body mario_actions_submerged.f_update_swimming_speed] in Hex; match type of Hex with exec_stmt _ _ _ ?LE _ _ _ _ _ _ => set (le0 := LE) in Hex end.
  assert (Hlm0 : le0 ! mario_actions_submerged._m = Some (Vptr bm om)) by reflexivity.
  assert (Hdec0_l : le0 ! mario_actions_submerged._decelThreshold = Some (Vsingle decel)) by reflexivity.
  assert (Hu : Mem.unchanged_on (fun b o => b <> bm \/ o < Ptrofs.unsigned om + 72 \/ Ptrofs.unsigned om + 88 <= o) m m').
  { eapply proj1; eapply (ms_stmt_writes_only_preserves_W (globalenv lp) _ _ m _ _ _ _ _ bm om mario_actions_submerged._m [mario_actions_moving._forwardVel] [mario_actions_moving._vel] [mario_actions_submerged._get_buoyancy] Hex).
    - vm_cast_no_check (eq_refl true).
    - exact Hlm0.
    - exact Hom.
    - intros f co ofs bf0 [<- | []] Hco Hfo; change mario._MarioState with mario_actions_moving._MarioState in Hco; rewrite Hcm in Hco; inv Hco; rewrite Hfo_fv in Hfo; inv Hfo; repeat split; lia.
    - intros f co ofs bf0 [<- | []] Hco Hfo; change mario._MarioState with mario_actions_moving._MarioState in Hco; rewrite Hcm in Hco; inv Hco; rewrite Hfo_vel in Hfo; inv Hfo; repeat split; lia.
    - intros fid b fd0 vargs0 t0 m0 m1 vr0 [<- | []] Hs Hf Hfc0; destruct Hr_buoy as (b0 & Hs0 & Hf0); rewrite Hs0 in Hs; inv Hs; rewrite Genv.find_funct_find_funct_ptr in Hf; rewrite Hf0 in Hf; inv Hf; rewrite (Hro_buoy _ _ _ _ _ Hfc0); apply Mem.unchanged_on_refl. }
  split; [exact Hu |].
  destruct hsp_f32_consts as ([Hf0 Hv0] & [Hf05 Hv05] & _ & _ & [Hf2 Hv2] & _ & _ & [Hf28 Hv28] & _); pose proof (hsp_f32_exact_const _ _ (conj Hf28 Hv28)) as [F28 _].
  destruct (exec_seq_inv Hex) as [(?&le1&m1&?& _ & Hbuoy & Hex1) | [Hn Hbuoy]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hbuoy]; reflexivity].
  assert (Hm1 : m1 = m /\ le1 ! mario_actions_submerged._m = Some (Vptr bm om) /\ le1 ! mario_actions_submerged._decelThreshold = Some (Vsingle decel)).
  { destruct (exec_seq_inv Hbuoy) as [(?&?&?&?& _ & Hc & Hs) | [Hn Hc]].
    - destruct (exec_call_inv Hc) as (?&?&?&?&?&?&?& Hcf & Ha & _ & Hff & _ & Hfc0 & -> & _); cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_buoy Ha Hff) as ->; pose proof (Hro_buoy _ _ _ _ _ Hfc0) as Em; destruct (exec_set_inv Hs) as (?&_&_&->&->&_); cbn [set_opttemp]; split; [exact Em | split; repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); first [exact Hlm0 | exact Hdec0_l]].
    - destruct (exec_call_inv Hc) as (?&?&?&?&?&?&?& _&_&_&_&_&_&_&Ho); exact (False_ind _ (Hn Ho)). }
  destruct Hm1 as (Em1 & Hm1 & Hdec1); subst m1; destruct (exec_seq_inv Hex1) as [(?&le2&m2&?& _ & Hs_ms & Hex2) | [Hn Hs_ms]]; [| destruct (exec_set_inv Hs_ms) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))].
  destruct (exec_set_inv Hs_ms) as (vms & Hvms & _ & -> & -> & _); inv Hvms; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  assert (Hm2 : (PTree.set mario_actions_submerged._maxSpeed (Vsingle (Float32.of_bits (Int.repr 1105199104))) le1) ! mario_actions_submerged._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm1).
  assert (Hdec2 : (PTree.set mario_actions_submerged._maxSpeed (Vsingle (Float32.of_bits (Int.repr 1105199104))) le1) ! mario_actions_submerged._decelThreshold = Some (Vsingle decel)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hdec1).
  destruct (exec_seq_inv Hex2) as [(?&le3&m3&?& _ & Hst & Hex3) | [Hn Hst]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hst]; reflexivity].
  assert (Hm3 : exists fv1, Mem.load Mfloat32 m3 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv1) /\ f32_fin fv1 /\ gSineTable_intact m3 bsin /\ le3 ! mario_actions_submerged._m = Some (Vptr bm om) /\ le3 ! mario_actions_submerged._maxSpeed = Some (Vsingle (Float32.of_bits (Int.repr 1105199104))) /\ le3 ! mario_actions_submerged._decelThreshold = Some (Vsingle decel)).
  { destruct (exec_seq_inv Hst) as [(?&?&?&?& _ & S0 & Hif) | [Hn S0]]; [| destruct (exec_set_inv S0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S0) as (v19&_&_&->&->&_); destruct (exec_if_inv Hif) as (?&b0&_&_&Hbr); destruct b0;
      [destruct (exec_seq_inv Hbr) as [(?&?&?&?& _ & S1 & Ha) | [Hn S1]]; [| destruct (exec_set_inv S1) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S1) as (v20 & Hv20 & _ & -> & -> & _);
       assert (Hm3a : (PTree.set mario_actions_submerged._t'19 v19 (PTree.set mario_actions_submerged._maxSpeed (Vsingle (Float32.of_bits (Int.repr 1105199104))) le1)) ! mario_actions_submerged._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm2);
       pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm3a Hv20) as E20; rewrite Hfv0 in E20; inv E20;
       destruct (exec_assign_inv Ha) as (?&?&?&?&?& Hla & Hra & Hca & Hasa & _ & -> & _);
       assert (Hm3b : (PTree.set mario_actions_submerged._t'20 (Vsingle fv0) (PTree.set mario_actions_submerged._t'19 v19 (PTree.set mario_actions_submerged._maxSpeed (Vsingle (Float32.of_bits (Int.repr 1105199104))) le1))) ! mario_actions_submerged._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm3a);
       destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm3b Hla) as (-> & -> & ->);
       inv Hra; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
       lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_submerged._t'20 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
       lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
       lazymatch goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_sub_f32 in Hs; inv Hs end;
       cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; inv Hca; pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst1; rewrite hsp_ptrofs_add_small in Hst1 by lia;
       pose proof (hsp_f32_sub_fin_bounded fv0 (Float32.of_bits (Int.repr 1073741824)) Hffv0 Hf2 ltac:(rewrite Hv2; pose proof (Rabs_le_inv _ _ Hfv0_rg); unfold Rabs; destruct (Rcase_abs (f32_R fv0 - 2)); lra)) as Hffv1;
       eexists; repeat split; [rewrite (Mem.load_store_same _ _ _ _ _ _ Hst1); reflexivity | exact Hffv1 | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst1 | intros ? ? ->; exact (Hne eq_refl)] | exact Hsin] | exact Hm3b | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); apply PTree.gss | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hdec1]
      |destruct (exec_skip_inv Hbr) as (_&->&->&_); exists fv0; repeat split; try assumption; [rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm2 | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); apply PTree.gss | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hdec2]]. }
  destruct Hm3 as (fv1 & Lfv1 & Hffv1 & Hsin3 & Hm3 & Hms3 & Hdec3).
  destruct (exec_seq_inv Hex3) as [(?&le4&m4&?& _ & Hcl0 & Hex4) | [Hn Hcl0]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hcl0]; reflexivity].
  assert (Hm4 : exists fv2, Mem.load Mfloat32 m4 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv2) /\ f32_fin fv2 /\ (0 <= f32_R fv2)%R /\ gSineTable_intact m4 bsin /\ le4 ! mario_actions_submerged._m = Some (Vptr bm om) /\ le4 ! mario_actions_submerged._maxSpeed = Some (Vsingle (Float32.of_bits (Int.repr 1105199104))) /\ le4 ! mario_actions_submerged._decelThreshold = Some (Vsingle decel)).
  { destruct (exec_seq_inv Hcl0) as [(?&?&?&?& _ & S0 & Hif) | [Hn S0]]; [| destruct (exec_set_inv S0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S0) as (v18 & Hv18 & _ & -> & -> & _);
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm3 Hv18) as E18; rewrite Lfv1 in E18; inv E18;
    destruct (exec_if_inv Hif) as (?&b0&Hec&Hbc&Hbr); inv Hec; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_submerged._t'18 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hs : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite (hsp_sem_cmp_f32 _ Olt Clt _ _ _ ltac:(auto)) in Hs; inv Hs end;
    unfold bool_val, classify_bool, Val.of_bool in Hbc; cbn in Hbc; destruct (Float32.cmp Clt fv1 (Float32.of_bits (Int.repr 0))) eqn:Ec; cbn in Hbc; inv Hbc;
    [destruct (exec_assign_inv Hbr) as (?&?&?&?&?& Hla & Hra & Hca & Hasa & _ & -> & _); assert (Hm4a : (PTree.set mario_actions_submerged._t'18 (Vsingle fv1) le3) ! mario_actions_submerged._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm3);
     destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm4a Hla) as (-> & -> & ->); inv Hra; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
     cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; inv Hca; pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst2; rewrite hsp_ptrofs_add_small in Hst2 by lia;
     eexists; repeat split; [rewrite (Mem.load_store_same _ _ _ _ _ _ Hst2); reflexivity | exact Hf0 | lra | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst2 | intros ? ? ->; exact (Hne eq_refl)] | exact Hsin3] | exact Hm4a | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hms3 | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hdec3]
    |destruct (exec_skip_inv Hbr) as (_&->&->&_); assert (Hge0 : (0 <= f32_R fv1)%R) by (destruct (Rle_lt_dec 0 (f32_R fv1)); [exact r | exfalso; pose proof (proj2 (f32_cmp_iff_R Clt fv1 (Float32.of_bits (Int.repr 0)) Hffv1 Hf0) ltac:(lra)); congruence]);
     exists fv1; repeat split; try assumption; [rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm3 | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hms3 | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hdec3]]. }
  destruct Hm4 as (fv2 & Lfv2 & Hffv2 & Hfv2_ge0 & Hsin4 & Hm4 & Hms4 & Hdec4).
  destruct (exec_seq_inv Hex4) as [(?&le5&m5&?& _ & Hcl28 & Hex5) | [Hn Hcl28]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hcl28]; reflexivity].
  assert (Hm5 : exists fv3, Mem.load Mfloat32 m5 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv3) /\ f32_fin fv3 /\ (0 <= f32_R fv3 <= 28)%R /\ gSineTable_intact m5 bsin /\ le5 ! mario_actions_submerged._m = Some (Vptr bm om) /\ le5 ! mario_actions_submerged._decelThreshold = Some (Vsingle decel)).
  { destruct (exec_seq_inv Hcl28) as [(?&?&?&?& _ & S0 & Hif) | [Hn S0]]; [| destruct (exec_set_inv S0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S0) as (v17 & Hv17 & _ & -> & -> & _);
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm4 Hv17) as E17; rewrite Lfv2 in E17; inv E17;
    destruct (exec_if_inv Hif) as (?&b0&Hec&Hbc&Hbr); inv Hec; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_submerged._t'17 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_submerged._maxSpeed _) _ |- _ => inv H1; [rewrite PTree.gso, Hms4 in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hs : sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite (hsp_sem_cmp_f32 _ Ogt Cgt _ _ _ ltac:(auto)) in Hs; inv Hs end;
    unfold bool_val, classify_bool, Val.of_bool in Hbc; cbn in Hbc; destruct (Float32.cmp Cgt fv2 (Float32.of_bits (Int.repr 1105199104))) eqn:Ec; cbn in Hbc; inv Hbc;
    [destruct (exec_assign_inv Hbr) as (?&?&?&?&?& Hla & Hra & Hca & Hasa & _ & -> & _); assert (Hm5a : (PTree.set mario_actions_submerged._t'17 (Vsingle fv2) le4) ! mario_actions_submerged._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm4);
     destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm5a Hla) as (-> & -> & ->); inv Hra; [rewrite PTree.gso, Hms4 in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
     cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; inv Hca; pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst3; rewrite hsp_ptrofs_add_small in Hst3 by lia;
     eexists; repeat split; [rewrite (Mem.load_store_same _ _ _ _ _ _ Hst3); reflexivity | exact Hf28 | lra | lra | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst3 | intros ? ? ->; exact (Hne eq_refl)] | exact Hsin4] | exact Hm5a | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hdec4]
    |destruct (exec_skip_inv Hbr) as (_&->&->&_); assert (Hle28 : (f32_R fv2 <= 28)%R) by (destruct (Rle_lt_dec (f32_R fv2) 28); [exact r | exfalso; pose proof (proj2 (f32_cmp_iff_R Cgt fv2 (Float32.of_bits (Int.repr 1105199104)) Hffv2 Hf28) ltac:(lra)); congruence]);
     exists fv2; repeat split; try assumption; [rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm4 | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hdec4]]. }
  destruct Hm5 as (fv3 & Lfv3 & Hffv3 & Hfv3_rg & Hsin5 & Hm5 & Hdec5).
  destruct (exec_seq_inv Hex5) as [(?&le6&m6&?& _ & Hdc & Hvels) | [Hn Hdc]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hdc]; reflexivity].
  assert (Hm6 : exists fv4, Mem.load Mfloat32 m6 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv4) /\ f32_fin fv4 /\ (-1 <= f32_R fv4 <= 28)%R /\ gSineTable_intact m6 bsin /\ le6 ! mario_actions_submerged._m = Some (Vptr bm om)).
  { destruct (exec_seq_inv Hdc) as [(?&?&?&?& _ & S0 & Hif) | [Hn S0]]; [| destruct (exec_set_inv S0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S0) as (v15 & Hv15 & _ & -> & -> & _);
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm5 Hv15) as E15; rewrite Lfv3 in E15; inv E15;
    destruct (exec_if_inv Hif) as (?&b0&_&_&Hbr); destruct b0;
    [destruct (exec_seq_inv Hbr) as [(?&?&?&?& _ & S1 & Ha) | [Hn S1]]; [| destruct (exec_set_inv S1) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S1) as (v16 & Hv16 & _ & -> & -> & _);
     assert (Hm6a : (PTree.set mario_actions_submerged._t'15 (Vsingle fv3) le5) ! mario_actions_submerged._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm5);
     pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm6a Hv16) as E16; rewrite Lfv3 in E16; inv E16;
     destruct (exec_assign_inv Ha) as (?&?&?&?&?& Hla & Hra & Hca & Hasa & _ & -> & _);
     assert (Hm6b : (PTree.set mario_actions_submerged._t'16 (Vsingle fv3) (PTree.set mario_actions_submerged._t'15 (Vsingle fv3) le5)) ! mario_actions_submerged._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm6a);
     destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm6b Hla) as (-> & -> & ->); inv Hra; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
     lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_submerged._t'16 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
     lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
     lazymatch goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_sub_f32 in Hs; inv Hs end;
     cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; inv Hca; pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst4; rewrite hsp_ptrofs_add_small in Hst4 by lia;
     assert (Hsub05 : f32_fin (Float32.sub fv3 (Float32.of_bits (Int.repr 1056964608))) /\ (-1 <= f32_R (Float32.sub fv3 (Float32.of_bits (Int.repr 1056964608))) <= 28)%R)
       by (pose proof (@Binary.Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE fv3 (Float32.of_bits (Int.repr 1056964608)) Hffv3 Hf05) as Hbm; set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R fv3 - f32_R (Float32.of_bits (Int.repr 1056964608)))%R) in Hbm; pose proof (hsp_f32_round_NE_err_any (f32_R fv3 - f32_R (Float32.of_bits (Int.repr 1056964608)))%R) as Er; change (FLT_exp (-149) 24) with (SpecFloat.fexp 24 128) in Er; change ZnearestE with (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in Er; fold r in Er; rewrite Hv05 in Er; assert (H24 : (bpow radix2 (-24) = / 16777216)%R) by (compute; lra); assert (H149 : (bpow radix2 (-149) <= / 1000000)%R) by (eapply Rle_trans with (r2 := bpow radix2 (-20)); [apply bpow_le; lia | compute; lra]); rewrite H24 in Er; pose proof (Rabs_le_inv _ _ Er); assert (Hr_b : (-1 <= r <= 28)%R) by (unfold Rabs in *; destruct (Rcase_abs (f32_R fv3 - 1 / 2)); lra); assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; unfold Rabs; destruct (Rcase_abs r); lra); rewrite Hlt in Hbm; destruct Hbm as (Hr_eq & Hfr & _); assert (Hfeq : f32_R (Float32.sub fv3 (Float32.of_bits (Int.repr 1056964608))) = r) by exact Hr_eq; split; [exact Hfr | rewrite Hfeq; exact Hr_b]);
     destruct Hsub05 as [Hffv4 Hfv4_e];
     eexists; repeat split; [rewrite (Mem.load_store_same _ _ _ _ _ _ Hst4); reflexivity | exact Hffv4 | exact (proj1 Hfv4_e) | exact (proj2 Hfv4_e) | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst4 | intros ? ? ->; exact (Hne eq_refl)] | exact Hsin5] | exact Hm6b]
    |destruct (exec_skip_inv Hbr) as (_&->&->&_); exists fv3; repeat split; try assumption; try lra; rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm5]. }
  destruct Hm6 as (fv4 & Lfv4 & Hffv4 & Hfv4_rg & Hsin6 & Hm6).
  assert (Hvel_step : forall idx e1 e2 tid0 tid1 tid2 tid3 tid4 leA mA tA leB mB oA, (idx = 0 \/ idx = 2) ->
    Mem.load Mfloat32 mA bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv4) -> gSineTable_intact mA bsin -> leA ! mario_actions_submerged._m = Some (Vptr bm om) ->
    tid0 <> tid1 -> tid0 <> tid2 -> tid0 <> tid3 -> tid0 <> tid4 -> tid2 <> tid3 -> tid2 <> tid4 ->
    mario_actions_submerged._m <> tid0 -> mario_actions_submerged._m <> tid1 -> mario_actions_submerged._m <> tid2 -> mario_actions_submerged._m <> tid3 -> mario_actions_submerged._m <> tid4 ->
    exec_stmt function_entry2 (globalenv lp) empty_env leA mA (Ssequence (Sset tid0 (Efield (Ederef (Etempvar mario_actions_submerged._m (tptr (Tstruct mario_actions_submerged._MarioState noattr))) (Tstruct mario_actions_submerged._MarioState noattr)) mario_actions_submerged._forwardVel tfloat))
      (Ssequence (Sset tid1 (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar mario_actions_submerged._m (tptr (Tstruct mario_actions_submerged._MarioState noattr))) (Tstruct mario_actions_submerged._MarioState noattr)) mario_actions_submerged._faceAngle (tarray tshort 3)) (Econst_int (Int.repr 0) tint) (tptr tshort)) tshort))
        (Ssequence (Sset tid2 e1) (Ssequence (Sset tid3 (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar mario_actions_submerged._m (tptr (Tstruct mario_actions_submerged._MarioState noattr))) (Tstruct mario_actions_submerged._MarioState noattr)) mario_actions_submerged._faceAngle (tarray tshort 3)) (Econst_int (Int.repr 1) tint) (tptr tshort)) tshort))
          (Ssequence (Sset tid4 e2) (Sassign (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar mario_actions_submerged._m (tptr (Tstruct mario_actions_submerged._MarioState noattr))) (Tstruct mario_actions_submerged._MarioState noattr)) mario_actions_submerged._vel (tarray tfloat 3)) (Econst_int (Int.repr idx) tint) (tptr tfloat)) tfloat) (Ebinop Omul (Ebinop Omul (Etempvar tid0 tfloat) (Etempvar tid2 tfloat) tfloat) (Etempvar tid4 tfloat) tfloat))))))) tA leB mB oA ->
    (forall leX v, eval_expr (globalenv lp) empty_env leX mA e1 v -> exists c, v = Vsingle c /\ f32_fin c /\ (-1 <= f32_R c <= 1)%R) ->
    (forall leX v, eval_expr (globalenv lp) empty_env leX mA e2 v -> exists s, v = Vsingle s /\ f32_fin s /\ (-1 <= f32_R s <= 1)%R) ->
    oA = Out_normal /\ leB ! mario_actions_submerged._m = Some (Vptr bm om) /\ gSineTable_intact mB bsin /\
    Mem.load Mfloat32 mB bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv4) /\
    exists vv, Mem.store Mfloat32 mA bm (Ptrofs.unsigned om + (72 + 4 * idx)) (Vsingle vv) = Some mB /\ f32_fin vv /\ (Rabs (f32_R vv) <= 28)%R).
  { clear -Hcm Hfo_fv Hfo_vel Hom Hne Hffv4 Hfv4_rg F28; intros idx e1 e2 tid0 tid1 tid2 tid3 tid4 leA mA tA leB mB oA Hi HfvA HsinA HmA N01 N02 N03 N04 N23 N24 Nm0 Nm1 Nm2 Nm3 Nm4 Hst He1 He2.
    destruct (exec_seq_inv Hst) as [(?&?&?&?& _ & S0 & R0) | [Hn S0]]; [| destruct (exec_set_inv S0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S0) as (v0 & Hv0 & _ & -> & -> & _); pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom HmA Hv0) as E0; rewrite HfvA in E0; inv E0;
    destruct (exec_seq_inv R0) as [(?&?&?&?& _ & S1 & R1) | [Hn S1]]; [| destruct (exec_set_inv S1) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S1) as (v1&_&_&->&->&_);
    destruct (exec_seq_inv R1) as [(?&?&?&?& _ & S2 & R2) | [Hn S2]]; [| destruct (exec_set_inv S2) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S2) as (v2 & Hv2 & _ & -> & -> & _); destruct (He1 _ _ Hv2) as (c & -> & Hfc & Hbc);
    destruct (exec_seq_inv R2) as [(?&?&?&?& _ & S3 & R3) | [Hn S3]]; [| destruct (exec_set_inv S3) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S3) as (v3&_&_&->&->&_);
    destruct (exec_seq_inv R3) as [(?&?&?&?& _ & S4 & Ha) | [Hn S4]]; [| destruct (exec_set_inv S4) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S4) as (v4 & Hv4 & _ & -> & -> & _); destruct (He2 _ _ Hv4) as (s & -> & Hfs & Hbs);
    destruct (exec_assign_inv Ha) as (?&?&?&?&?& Hla & Hra & Hca & Hasa & _ & -> & ->);
    assert (HmB : (PTree.set tid4 (Vsingle s) (PTree.set tid3 v3 (PTree.set tid2 (Vsingle c) (PTree.set tid1 v1 (PTree.set tid0 (Vsingle fv4) leA))))) ! mario_actions_submerged._m = Some (Vptr bm om)) by (rewrite !PTree.gso by assumption; exact HmA);
    destruct (hsp_eval_vel_lvalue _ _ _ _ _ _ _ idx _ _ _ Hcm Hfo_vel ltac:(destruct Hi; lia) HmB Hla) as (-> & -> & ->);
    inv Hra; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ => inv H1; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar tid0 _) _ |- _ => inv H2; [rewrite !PTree.gso, PTree.gss in * by assumption; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar tid2 _) _ |- _ => inv H2; [rewrite !PTree.gso, PTree.gss in * by assumption; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; inv Hs end end;
    lazymatch goal with H2 : eval_expr _ _ _ _ (Etempvar tid4 _) _ |- _ => inv H2; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hs : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_mul_f32 in Hs; inv Hs end;
    cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; inv Hca; pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst1; rewrite hsp_vel_ofs in Hst1 by (destruct Hi; lia);
    destruct (hsp_f32_mul_exact_bound fv4 c 28%R Hffv4 Hfc F28 ltac:(lra) ltac:(rewrite Rabs_mult; assert (H1 : (Rabs (f32_R fv4) <= 28)%R) by (apply Rabs_le; lra); assert (H2 : (Rabs (f32_R c) <= 1)%R) by (apply Rabs_le; exact Hbc); pose proof (Rabs_pos (f32_R fv4)); pose proof (Rabs_pos (f32_R c)); nra)) as [Hfp1 Hbp1];
    destruct (hsp_f32_mul_exact_bound _ s 28%R Hfp1 Hfs F28 ltac:(lra) ltac:(rewrite Rabs_mult; assert (H2 : (Rabs (f32_R s) <= 1)%R) by (apply Rabs_le; exact Hbs); pose proof (Rabs_pos (f32_R (Float32.mul fv4 c))); pose proof (Rabs_pos (f32_R s)); nra)) as [Hfp2 Hbp2];
    repeat split; try assumption; [eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst1 | intros ? ? ->; exact (Hne eq_refl)] | exact HsinA] | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact HfvA | right; cbn [size_chunk]; right; destruct Hi as [-> | ->]; lia] | exists (Float32.mul (Float32.mul fv4 c) s); auto]. }
  destruct (exec_seq_inv Hvels) as [(?&le7&m7&?& _ & Hv0_st & Hv12) | [Hn Hv0_st]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hv0_st]; reflexivity].
  eapply Hvel_step in Hv0_st as (_ & Hm7 & Hsin7 & Lfv7 & vx' & Hst_vx & Hfvx & Hbvx);
    [| left; reflexivity | exact Lfv4 | exact Hsin6 | exact Hm6
     | apply Pos.eqb_neq; reflexivity | apply Pos.eqb_neq; reflexivity | apply Pos.eqb_neq; reflexivity | apply Pos.eqb_neq; reflexivity | apply Pos.eqb_neq; reflexivity | apply Pos.eqb_neq; reflexivity
     | apply Pos.eqb_neq; reflexivity | apply Pos.eqb_neq; reflexivity | apply Pos.eqb_neq; reflexivity | apply Pos.eqb_neq; reflexivity | apply Pos.eqb_neq; reflexivity
     | intros leX v He; eapply hsp_eval_coss_unit; [exact Hsym | exact Hsin6 | | exact He]; left; reflexivity
     | intros leX v He; eapply hsp_eval_sins_unit; [exact Hsym | exact Hsin6 | | exact He]; left; reflexivity];
    replace (72 + 4 * 0) with 72 in Hst_vx by lia.
  destruct (exec_seq_inv Hv12) as [(?&le8&m8&?& _ & Hv1 & Hv2_st) | [Hn Hv1]]; [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hv1]; reflexivity].
  assert (Hm8 : Mem.load Mfloat32 m8 bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\ Mem.load Mfloat32 m8 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv4) /\ gSineTable_intact m8 bsin /\ le8 ! mario_actions_submerged._m = Some (Vptr bm om)).
  { clear -Hcm Hfo_vel Hom Hne Hst_vx Lfv7 Hsin7 Hm7 Hv1;
    destruct (exec_seq_inv Hv1) as [(?&?&?&?& _ & S0 & R0) | [Hn S0]]; [| destruct (exec_set_inv S0) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S0) as (v0&_&_&->&->&_);
    destruct (exec_seq_inv R0) as [(?&?&?&?& _ & S1 & R1) | [Hn S1]]; [| destruct (exec_set_inv S1) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S1) as (v1&_&_&->&->&_);
    destruct (exec_seq_inv R1) as [(?&?&?&?& _ & S2 & Ha) | [Hn S2]]; [| destruct (exec_set_inv S2) as (?&_&_&_&_&Ho); exact (False_ind _ (Hn Ho))]; destruct (exec_set_inv S2) as (v2&_&_&->&->&_);
    destruct (exec_assign_inv Ha) as (?&?&?&?&?& Hla & _ & _ & Hasa & _ & -> & _);
    assert (Hm8a : (PTree.set mario_actions_submerged._t'9 v2 (PTree.set mario_actions_submerged._t'8 v1 (PTree.set mario_actions_submerged._t'7 v0 le7))) ! mario_actions_submerged._m = Some (Vptr bm om)) by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm7);
    destruct (hsp_eval_vel_lvalue _ _ _ _ _ _ _ 1 _ _ _ Hcm Hfo_vel ltac:(lia) Hm8a Hla) as (-> & -> & ->);
    inv Hasa; lazymatch goal with H : access_mode _ = _ |- _ => cbn [access_mode] in H; try discriminate; inv H end; lazymatch goal with H : Mem.storev _ _ _ _ = _ |- _ => cbn [Mem.storev] in H end;
    lazymatch goal with Hst1 : Mem.store Mfloat32 _ _ _ _ = Some _ |- _ => rewrite hsp_vel_ofs in Hst1 by lia; replace (72 + 4 * 1) with 76 in Hst1 by lia;
      repeat split; [rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1), (Mem.load_store_same _ _ _ _ _ _ Hst_vx); [reflexivity | right; cbn; lia] | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Lfv7 | right; cbn; lia] | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst1 | intros ? ? ->; exact (Hne eq_refl)] | exact Hsin7] | exact Hm8a] end. }
  destruct Hm8 as (Lvx8 & Lfv8 & Hsin8 & Hm8).
  eapply Hvel_step in Hv2_st as (_ & _ & _ & Lfv' & vz' & Hst_vz & Hfvz & Hbvz);
    [| right; reflexivity | exact Lfv8 | exact Hsin8 | exact Hm8
     | apply Pos.eqb_neq; reflexivity | apply Pos.eqb_neq; reflexivity | apply Pos.eqb_neq; reflexivity | apply Pos.eqb_neq; reflexivity | apply Pos.eqb_neq; reflexivity | apply Pos.eqb_neq; reflexivity
     | apply Pos.eqb_neq; reflexivity | apply Pos.eqb_neq; reflexivity | apply Pos.eqb_neq; reflexivity | apply Pos.eqb_neq; reflexivity | apply Pos.eqb_neq; reflexivity
     | intros leX v He; eapply hsp_eval_coss_unit; [exact Hsym | exact Hsin8 | | exact He]; left; reflexivity
     | intros leX v He; eapply hsp_eval_coss_unit; [exact Hsym | exact Hsin8 | | exact He]; left; reflexivity];
    replace (72 + 4 * 2) with 80 in Hst_vz by lia.
  exists fv4, vx', vz'; repeat match goal with |- _ /\ _ => split end; try assumption; try exact (proj1 Hfv4_rg); try exact (proj2 Hfv4_rg); try (apply Rabs_le; clear -Hfv4_rg; lra).
  - rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_vz); [exact Lvx8 | right; cbn; lia].
  - rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_vz); reflexivity.
  - clear -Hbvx Hbvz; destruct (Rabs_le_inv _ _ Hbvx); destruct (Rabs_le_inv _ _ Hbvz); nra.
Qed.

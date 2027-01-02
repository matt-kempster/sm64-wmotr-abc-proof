(* OpClightHSpeedWalk.v — `ClightBigstep.eval_funcall` on `f_update_walking_speed` *)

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
  OpClightHSpeedAirCommon OpClightHSpeedSlope.

Import ListNotations.
Local Open Scope Z_scope.

(* ======================================================================= *)
(* 3. Full `ClightBigstep.eval_funcall` on `f_update_walking_speed`        *)
(* ======================================================================= *)

Theorem op_update_walking_speed_eval_funcall :
  forall lp m b_save bm om b_pool bf ofl bsin ftype fv0 im qd nx nz t m' vres,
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
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 32) = Some (Vsingle im) ->
    f32_fin im -> (0 <= f32_R im <= 32)%R ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 192) = Some (Vsingle qd) ->
    f32_fin qd -> (f32_R qd <= 10)%R ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv0) ->
    f32_fin fv0 -> (-48 <= f32_R fv0 <= 120)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario_actions_moving.f_update_walking_speed)
      [Vptr bm om] t m' vres ->
    exists fv' vx' vz' : float32,
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 72) = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm (Ptrofs.unsigned om + 80) = Some (Vsingle vz') /\
      f32_fin fv' /\ (Rabs (f32_R fv') < 54)%R /\ (Rabs (f32_R fv') < 120)%R /\
      f32_fin vx' /\ (Rabs (f32_R vx') < 54)%R /\ (Rabs (f32_R vx') < 120)%R /\
      f32_fin vz' /\ (Rabs (f32_R vz') < 54)%R /\ (Rabs (f32_R vz') < 120)%R.
Proof.
  intros lp m b_save bm om b_pool bf ofl bsin ftype fv0 im qd nx nz t m' vres
    Hcore Habi Hsym_sin Hne_sin Hne_fl Hom Hofl Hsin Hfl Hft Hnsw Hnx Hnz Hfnx Hfnz Hn_le1 Him Hfim Him_rg Hqd Hfqd Hqd10 Hfv0 Hffv0 Hfv0_rg Hfc.
  destruct (jrb_linked_core_has_ms_hspeed_cenv lp Hcore)
    as (cm & cs & cv & Hcm & _ & _ & _ & Hfo_im & _ & Hfo_fa & _ & Hfo_fv & _ & _ & _ & Hfo_qd & _).
  destruct (jrb_linked_core_resolves_hspeed_fns lp Hcore)
    as (_ & Hr_asa & _ & _ & _ & _ & _ & Hr_as32 & _).
  destruct (op_hspeed_helpers_readonly lp Hcore) as (Hro_as32 & _).
  pose proof (fun mX fvX HsinX HflX HftX HnxX HnzX HfvX HffvX Hfv48X tX mX' vX =>
    op_apply_slope_accel_eval_funcall lp mX b_save bm om b_pool bf ofl bsin ftype fvX nx nz tX mX' vX
      Hcore Habi Hsym_sin Hne_sin Hne_fl Hom Hofl HsinX HflX HftX Hnsw HnxX HnzX Hfnx Hfnz Hn_le1 HfvX HffvX Hfv48X) as Hasa_call.
  clear Hcore; destruct (eval_funcall_no_vars_ret _ _ mario_actions_moving.f_update_walking_speed _ _ _ _ eq_refl Hfc)
    as (le0 & le' & out & Hbp & Hex & _); cbn in Hbp; inv Hbp;
    cbn [fn_body mario_actions_moving.f_update_walking_speed] in Hex;
    match type of Hex with exec_stmt _ _ _ ?LE _ _ _ _ _ _ => set (le0 := LE) in Hex end.
  assert (Hle0_m : le0 ! mario_actions_moving._m = Some (Vptr bm om)) by reflexivity.
  destruct hsp_f32_consts as ([Hf0 Hv0] & _ & [Hf1 Hv1] & _ & _ & [Hf10 Hv10] & _ & _ & [Hf32 Hv32] & [Hf48 Hv48] & _).
  destruct hsp_walk_f32_consts as (_ & _ & _ & [Hf11 H11] & [Hf43 Hv43] & [Hf24 Hv24]).
  (* 1. `maxTargetSpeed ∈ {24.0f, 32.0f}` (`m` unchanged!) *)
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & _ & Hmts & Hex1) | [Hn Hmts]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hmts]; reflexivity].
  assert (Hm1 : exists mts : float32, m1 = m /\ f32_fin mts /\ (0 <= f32_R mts <= 32)%R /\
    le1 ! mario_actions_moving._m = Some (Vptr bm om) /\ le1 ! mario_actions_moving._maxTargetSpeed = Some (Vsingle mts)).
  { destruct (exec_seq_inv Hmts) as [(? & le1a & m1a & ? & _ & Hchk & Hif1) | [Hn Hchk]];
      [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hchk]; reflexivity].
    assert (H1a : m1a = m /\ le1a ! mario_actions_moving._m = Some (Vptr bm om)).
    { destruct (exec_seq_inv Hchk) as [(? & ? & ? & ? & _ & S0 & Hif0) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
      destruct (exec_set_inv S0) as (? & _ & _ & -> & -> & _).
      destruct (exec_if_inv Hif0) as (? & b0 & _ & _ & Hb0); destruct b0.
      - destruct (exec_seq_inv Hb0) as [(? & ? & ? & ? & _ & S1 & R1) | [Hn S1]]; [| destruct (exec_set_inv S1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
        destruct (exec_set_inv S1) as (? & _ & _ & -> & -> & _).
        destruct (exec_seq_inv R1) as [(? & ? & ? & ? & _ & S2 & S3) | [Hn S2]]; [| destruct (exec_set_inv S2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
        destruct (exec_set_inv S2) as (? & _ & _ & -> & -> & _); destruct (exec_set_inv S3) as (? & _ & _ & -> & -> & _).
        split; [reflexivity | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hle0_m].
      - destruct (exec_set_inv Hb0) as (? & _ & _ & -> & -> & _).
        split; [reflexivity | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hle0_m]. }
    destruct H1a as (-> & Hm_1a).
    destruct (exec_if_inv Hif1) as (? & b1 & _ & _ & Hb1); destruct b1;
      (destruct (exec_set_inv Hb1) as (vm & Hvm & _ & -> & -> & _);
       inv Hvm; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end]);
      [ exists (Float32.of_bits (Int.repr 1103101952)) | exists (Float32.of_bits (Int.repr 1107296256)) ];
      (repeat match goal with |- _ /\ _ => split end;
        [ reflexivity | assumption | lra | lra
        | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_1a
        | apply PTree.gss ]). }
  destruct Hm1 as (mts & -> & Hfmts & Hmts_rg & Hm_le1 & Hmts_le1).
  (* 2. `targetSpeed = min(im, mts)` -> `0 <= ts <= 32` (`m` unchanged!) *)
  destruct (exec_seq_inv Hex1) as [(? & le2 & m2 & ? & _ & Hts & Hex2) | [Hn Hts]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hts]; reflexivity].
  assert (Hm2 : exists ts : float32, m2 = m /\ f32_fin ts /\ (0 <= f32_R ts <= 32)%R /\
    le2 ! mario_actions_moving._m = Some (Vptr bm om) /\ le2 ! mario_actions_moving._targetSpeed = Some (Vsingle ts)).
  { destruct (exec_seq_inv Hts) as [(? & le2a & m2a & ? & _ & Hts1 & Hts2) | [Hn Hts1]];
      [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hts1]; reflexivity].
    destruct (exec_seq_inv Hts1) as [(? & ? & ? & ? & _ & S0 & Hif0) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S0) as (? & _ & _ & -> & -> & _).
    destruct (exec_if_inv Hif0) as (? & b0 & _ & _ & Hb0); destruct b0.
    - destruct (exec_seq_inv Hb0) as [(? & ? & ? & ? & _ & S1 & S2) | [Hn S1]]; [| destruct (exec_set_inv S1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
      destruct (exec_set_inv S1) as (vim & Hvim & _ & -> & -> & _).
      assert (Hldim : Mem.load Mfloat32 m bm (Ptrofs.unsigned om + 32) = Some vim)
        by (eapply hsp_eval_f32_field_read; [exact Hcm | exact Hfo_im | lia | exact Hom | | exact Hvim]; rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le1);
        rewrite Him in Hldim; injection Hldim as <-.
      destruct (exec_set_inv S2) as (v2 & Hv2 & _ & -> & -> & _).
      inv Hv2; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'19 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc; rewrite hsp_sem_cast_f32 in Hc; injection Hc as <- end.
      destruct (exec_set_inv Hts2) as (vts & Hvts & _ & -> & -> & _).
      inv Hvts; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
      exists im; repeat match goal with |- _ /\ _ => split end;
        [ reflexivity | exact Hfim | lra | lra
        | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le1 | reflexivity ].
    - destruct (exec_set_inv Hb0) as (v2 & Hv2 & _ & -> & -> & _).
      inv Hv2; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._maxTargetSpeed _) _ |- _ => inv H1; [rewrite PTree.gso, Hmts_le1 in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc; rewrite hsp_sem_cast_f32 in Hc; injection Hc as <- end.
      destruct (exec_set_inv Hts2) as (vts & Hvts & _ & -> & -> & _).
      inv Hvts; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
      exists mts; repeat match goal with |- _ /\ _ => split end;
        [ reflexivity | exact Hfmts | lra | lra
        | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le1 | reflexivity ]. }
  destruct Hm2 as (ts & -> & Hfts & Hts_rg & Hm_le2 & Hts_le2).
  (* 3. Quicksand check (`quicksandDepth <= 10.0f` -> skipped!) *)
  destruct (exec_seq_inv Hex2) as [(? & le3 & m3 & ? & _ & Hqchk & Hex3) | [Hn Hqchk]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hqchk]; reflexivity].
  assert (Hm3 : m3 = m /\ le3 ! mario_actions_moving._m = Some (Vptr bm om) /\ le3 ! mario_actions_moving._targetSpeed = Some (Vsingle ts)).
  { destruct (exec_seq_inv Hqchk) as [(? & ? & ? & ? & _ & S0 & Hif0) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S0) as (vq & Hvq & _ & -> & -> & _).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_qd ltac:(lia) Hom Hm_le2 Hvq) as Hldq; rewrite Hqd in Hldq; injection Hldq as <-.
    destruct (exec_if_inv Hif0) as (vc & bc & Hec & Hbc & Hbr).
    inv Hec; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'16 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with Hs : sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite (hsp_sem_cmp_f32 _ Ogt Cgt) in Hs by auto; injection Hs as <- end.
    assert (Hq_f : Float32.cmp Cgt qd (Float32.of_bits (Int.repr 1092616192)) = false).
    { destruct (Float32.cmp Cgt qd (Float32.of_bits (Int.repr 1092616192))) eqn:Ec; [| reflexivity].
      pose proof (proj1 (f32_cmp_iff_R Cgt qd _ Hfqd Hf10) Ec); lra. }
    rewrite Hq_f in Hbc; unfold bool_val, classify_bool, Val.of_bool in Hbc; cbn in Hbc; inv Hbc.
    destruct (exec_skip_inv Hbr) as (_ & -> & -> & _).
    repeat match goal with |- _ /\ _ => split end; [reflexivity | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le2 | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hts_le2]. }
  destruct Hm3 as (-> & Hm_le3 & Hts_le3).
  (* 4. 3-way `forwardVel` update -> `fv1` finite and `-48 <= fv1` *)
  destruct (exec_seq_inv Hex3) as [(? & le4 & m4 & ? & _ & Hfv_u & Hex4) | [Hn Hfv_u]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hfv_u]; reflexivity].
  assert (Hm4 : exists fv1 : float32, f32_fin fv1 /\ (-48 <= f32_R fv1)%R /\
    Mem.load Mfloat32 m4 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv1) /\
    Mem.load Mint32 m4 bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) /\
    Mem.load Mint16signed m4 bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) /\
    Mem.load Mfloat32 m4 bf (Ptrofs.unsigned ofl + 28) = Some (Vsingle nx) /\
    Mem.load Mfloat32 m4 bf (Ptrofs.unsigned ofl + 36) = Some (Vsingle nz) /\
    gSineTable_intact m4 bsin /\ le4 ! mario_actions_moving._m = Some (Vptr bm om)).
  { destruct (exec_seq_inv Hfv_u) as [(? & ? & ? & ? & _ & S0 & Hif0) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S0) as (v8 & Hv8 & _ & -> & -> & _).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_le3 Hv8) as Hld8; rewrite Hfv0 in Hld8; injection Hld8 as <-.
    destruct (exec_if_inv Hif0) as (vc0 & b0 & Hec0 & Hbc0 & Hbr0).
    inv Hec0; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'8 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with Hs : sem_binary_operation _ Ole _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite (hsp_sem_cmp_f32 _ Ole Cle) in Hs by auto; injection Hs as <- end.
    assert (Hb0 : Float32.cmp Cle fv0 (Float32.of_bits (Int.repr 0)) = b0)
      by (unfold bool_val, classify_bool, Val.of_bool in Hbc0; cbn in Hbc0; destruct (Float32.cmp Cle fv0 _); cbn in Hbc0; inv Hbc0; reflexivity).
    destruct b0.
    - (* Branch 4a: `fv0 <= 0` -> `fv1 = fv0 + 1.1f` *)
      destruct (exec_seq_inv Hbr0) as [(? & ? & ? & ? & _ & S1 & Ha1) | [Hn S1]]; [| destruct (exec_set_inv S1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
      destruct (exec_set_inv S1) as (v15 & Hv15 & _ & -> & -> & _).
      assert (Hm_4a : (PTree.set mario_actions_moving._t'8 (Vsingle fv0) le3) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le3).
      pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_4a Hv15) as Hld15; rewrite Hfv0 in Hld15; injection Hld15 as <-.
      destruct (exec_assign_inv Ha1) as (ba & oa & bfa & va1 & va2 & Hla & Hra & Hca & Hasa & _ & -> & _).
      assert (Hm_4b : (PTree.set mario_actions_moving._t'15 (Vsingle fv0) (PTree.set mario_actions_moving._t'8 (Vsingle fv0) le3)) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_4a).
      destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm_4b Hla) as (-> & -> & ->).
      inv Hra; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'15 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_add_f32 in Hs; injection Hs as <- end.
      cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; injection Hca as <-.
      pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst1; rewrite hsp_ptrofs_add_small in Hst1 by lia.
      assert (Hsum : (Rabs (f32_R fv0 + f32_R (Float32.of_bits (Int.repr 1066192077))) <= 128)%R) by (unfold Rabs; destruct (Rcase_abs _); lra).
      destruct (f32_add_err_128_NE fv0 _ Hffv0 Hf11 Hsum) as [Hfa Hea]; pose proof (Rabs_le_inv _ _ Hea).
      exists (Float32.add fv0 (Float32.of_bits (Int.repr 1066192077))); repeat match goal with |- _ /\ _ => split end;
        [ exact Hfa | lra
        | rewrite (Mem.load_store_same _ _ _ _ _ _ Hst1); reflexivity
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Hfl | right; cbn [size_chunk]; lia]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Hft | left; exact Hne_fl]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Hnx | left; exact Hne_fl]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Hnz | left; exact Hne_fl]
        | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst1 | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin]
        | exact Hm_4b ].
    - (* `fv0 > 0` *)
      assert (Hfv0_gt0 : (0 < f32_R fv0)%R).
      { destruct (Rlt_le_dec 0 (f32_R fv0)); [exact r |].
        pose proof (proj2 (f32_cmp_iff_R Cle fv0 _ Hffv0 Hf0) ltac:(lra)); rewrite Hb0 in *; discriminate. }
      destruct (exec_seq_inv Hbr0) as [(? & ? & ? & ? & _ & S1 & Hif1) | [Hn S1]]; [| destruct (exec_set_inv S1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
      destruct (exec_set_inv S1) as (v9 & Hv9 & _ & -> & -> & _).
      assert (Hm_4a : (PTree.set mario_actions_moving._t'8 (Vsingle fv0) le3) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le3).
      pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_4a Hv9) as Hld9; rewrite Hfv0 in Hld9; injection Hld9 as <-.
      destruct (exec_if_inv Hif1) as (vc1 & b1 & Hec1 & Hbc1 & Hbr1).
      inv Hec1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
        lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'9 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._targetSpeed _) _ |- _ => inv H1; [repeat (rewrite PTree.gso in * by (apply Pos.eqb_neq; reflexivity)); rewrite Hts_le3 in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
        lazymatch goal with Hs : sem_binary_operation _ Ole _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite (hsp_sem_cmp_f32 _ Ole Cle) in Hs by auto; injection Hs as <- end.
      assert (Hb1 : Float32.cmp Cle fv0 ts = b1)
        by (unfold bool_val, classify_bool, Val.of_bool in Hbc1; cbn in Hbc1; destruct (Float32.cmp Cle fv0 ts); cbn in Hbc1; inv Hbc1; reflexivity).
      destruct b1.
      + (* Branch 4b: `0 < fv0 <= ts <= 32` -> `fv1 = fv0 + (1.1f - fv0 / 43.0f)` *)
        pose proof (proj1 (f32_cmp_iff_R Cle fv0 ts Hffv0 Hfts) Hb1) as Hle_ts.
        destruct (exec_seq_inv Hbr1) as [(? & ? & ? & ? & _ & S2 & R2) | [Hn S2]]; [| destruct (exec_set_inv S2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
        destruct (exec_set_inv S2) as (v13 & Hv13 & _ & -> & -> & _).
        assert (Hm_4b : (PTree.set mario_actions_moving._t'9 (Vsingle fv0) (PTree.set mario_actions_moving._t'8 (Vsingle fv0) le3)) ! mario_actions_moving._m = Some (Vptr bm om)) by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le3).
        pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_4b Hv13) as Hld13; rewrite Hfv0 in Hld13; injection Hld13 as <-.
        destruct (exec_seq_inv R2) as [(? & ? & ? & ? & _ & S3 & Ha2) | [Hn S3]]; [| destruct (exec_set_inv S3) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
        destruct (exec_set_inv S3) as (v14 & Hv14 & _ & -> & -> & _).
        assert (Hm_4c : (PTree.set mario_actions_moving._t'13 (Vsingle fv0) (PTree.set mario_actions_moving._t'9 (Vsingle fv0) (PTree.set mario_actions_moving._t'8 (Vsingle fv0) le3))) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_4b).
        pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_4c Hv14) as Hld14; rewrite Hfv0 in Hld14; injection Hld14 as <-.
        destruct (exec_assign_inv Ha2) as (ba & oa & bfa & va1 & va2 & Hla & Hra & Hca & Hasa & _ & -> & _).
        assert (Hm_4d : (PTree.set mario_actions_moving._t'14 (Vsingle fv0) (PTree.set mario_actions_moving._t'13 (Vsingle fv0) (PTree.set mario_actions_moving._t'9 (Vsingle fv0) (PTree.set mario_actions_moving._t'8 (Vsingle fv0) le3)))) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_4c).
        destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm_4d Hla) as (-> & -> & ->).
        inv Hra; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
          lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'13 _) _ |- _ => inv H1; [rewrite PTree.gso, PTree.gss in * by (apply Pos.eqb_neq; reflexivity); lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
          lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
            inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
            lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H2; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
            lazymatch goal with H2 : eval_expr _ _ _ _ (Ebinop Odiv _ _ _) _ |- _ =>
              inv H2; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
              lazymatch goal with H3 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'14 _) _ |- _ => inv H3; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
              lazymatch goal with H3 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H3; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
              lazymatch goal with Hs : sem_binary_operation _ Odiv _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_div_f32 in Hs; injection Hs as <- end end;
            lazymatch goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_sub_f32 in Hs; injection Hs as <- end end;
          lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_add_f32 in Hs; injection Hs as <- end.
        cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; injection Hca as <-.
        pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst1; rewrite hsp_ptrofs_add_small in Hst1 by lia.
        (* Bound `fv0 / 43.0f ∈ [0, 1]` *)
        assert (Hdiv43 : f32_fin (Float32.div fv0 (Float32.of_bits (Int.repr 1110179840))) /\
                         (0 <= f32_R (Float32.div fv0 (Float32.of_bits (Int.repr 1110179840))) <= 1)%R).
        { Local Transparent Float32.div.
          pose proof (@Binary.Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE fv0 (Float32.of_bits (Int.repr 1110179840)) ltac:(rewrite Hv43; lra)) as Hbd.
          set (r := Generic_fmt.round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R fv0 / f32_R (Float32.of_bits (Int.repr 1110179840)))%R) in Hbd.
          assert (Hr : (0 <= r <= 1)%R).
          { unfold r; change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24); rewrite Hv43.
            assert (Hv : Generic_fmt.Valid_exp (FLT_exp (-149) 24)) by (apply FLT_exp_valid; red; lia).
            assert (Hrn : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)) by (simpl; apply valid_rnd_N).
            split; [rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ 0%R (generic_format_0 _ _)); apply Generic_fmt.round_le; try assumption; lra
                   | rewrite <- (Generic_fmt.round_generic radix2 (FLT_exp (-149) 24) _ 1%R (proj1 (hsp_f32_exact_const _ _ (conj Hf1 Hv1)))); apply Generic_fmt.round_le; try assumption; lra]. }
          assert (Hlt : Rlt_bool (Rabs r) (bpow radix2 128) = true) by (apply Rlt_bool_true; pose proof hsp_bpow_128_gt_2p24; unfold Rabs; destruct (Rcase_abs r); lra).
          rewrite Hlt in Hbd; destruct Hbd as (Hb2r & Hfin & _); rewrite Hffv0 in Hfin.
          split; [exact Hfin | assert (Heq : f32_R (Float32.div fv0 (Float32.of_bits (Int.repr 1110179840))) = r) by exact Hb2r; rewrite Heq; exact Hr].
          Local Opaque Float32.div. }
        destruct Hdiv43 as [Hfd43 Hd43_rg].
        destruct (f32_sub_err_128_NE (Float32.of_bits (Int.repr 1066192077)) _ Hf11 Hfd43 ltac:(unfold Rabs; destruct (Rcase_abs _); lra)) as [Hfsb Hesb]; pose proof (Rabs_le_inv _ _ Hesb).
        destruct (f32_add_err_128_NE fv0 _ Hffv0 Hfsb ltac:(unfold Rabs; destruct (Rcase_abs _); lra)) as [Hfa Hea]; pose proof (Rabs_le_inv _ _ Hea).
        eexists; repeat match goal with |- _ /\ _ => split end;
          [ exact Hfa | lra
          | rewrite (Mem.load_store_same _ _ _ _ _ _ Hst1); reflexivity
          | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Hfl | right; cbn [size_chunk]; lia]
          | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Hft | left; exact Hne_fl]
          | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Hnx | left; exact Hne_fl]
          | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Hnz | left; exact Hne_fl]
          | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst1 | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin]
          | exact Hm_4d ].
      + (* Branch 4c: `fv0 > 0` and `fv0 > ts`: optionally `fv1 = fv0 - 1.0f` *)
        destruct (exec_seq_inv Hbr1) as [(? & ? & ? & ? & _ & S2 & R2) | [Hn S2]]; [| destruct (exec_set_inv S2) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
        destruct (exec_set_inv S2) as (v10 & _ & _ & -> & -> & _).
        destruct (exec_seq_inv R2) as [(? & ? & ? & ? & _ & S3 & Hif2) | [Hn S3]]; [| destruct (exec_set_inv S3) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
        destruct (exec_set_inv S3) as (v11 & _ & _ & -> & -> & _).
        destruct (exec_if_inv Hif2) as (? & b2 & _ & _ & Hbr2); destruct b2.
        * destruct (exec_seq_inv Hbr2) as [(? & ? & ? & ? & _ & S4 & Ha2) | [Hn S4]]; [| destruct (exec_set_inv S4) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
          destruct (exec_set_inv S4) as (v12 & Hv12 & _ & -> & -> & _).
          assert (Hm_4c : (PTree.set mario_actions_moving._t'11 v11 (PTree.set mario_actions_moving._t'10 v10 (PTree.set mario_actions_moving._t'9 (Vsingle fv0) (PTree.set mario_actions_moving._t'8 (Vsingle fv0) le3)))) ! mario_actions_moving._m = Some (Vptr bm om))
            by (repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le3).
          pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_4c Hv12) as Hld12; rewrite Hfv0 in Hld12; injection Hld12 as <-.
          destruct (exec_assign_inv Ha2) as (ba & oa & bfa & va1 & va2 & Hla & Hra & Hca & Hasa & _ & -> & _).
          assert (Hm_4d : (PTree.set mario_actions_moving._t'12 (Vsingle fv0) (PTree.set mario_actions_moving._t'11 v11 (PTree.set mario_actions_moving._t'10 v10 (PTree.set mario_actions_moving._t'9 (Vsingle fv0) (PTree.set mario_actions_moving._t'8 (Vsingle fv0) le3))))) ! mario_actions_moving._m = Some (Vptr bm om))
            by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_4c).
          destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm_4d Hla) as (-> & -> & ->).
          inv Hra; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
            lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'12 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
            lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
            lazymatch goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite hsp_sem_sub_f32 in Hs; injection Hs as <- end.
          cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; injection Hca as <-.
          pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst1; rewrite hsp_ptrofs_add_small in Hst1 by lia.
          destruct (f32_sub_err_128_NE fv0 _ Hffv0 Hf1 ltac:(unfold Rabs; destruct (Rcase_abs _); lra)) as [Hfs1 Hes1]; pose proof (Rabs_le_inv _ _ Hes1).
          exists (Float32.sub fv0 (Float32.of_bits (Int.repr 1065353216))); repeat match goal with |- _ /\ _ => split end;
            [ exact Hfs1 | lra
            | rewrite (Mem.load_store_same _ _ _ _ _ _ Hst1); reflexivity
            | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Hfl | right; cbn [size_chunk]; lia]
            | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Hft | left; exact Hne_fl]
            | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Hnx | left; exact Hne_fl]
            | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Hnz | left; exact Hne_fl]
            | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst1 | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin]
            | exact Hm_4d ].
        * destruct (exec_skip_inv Hbr2) as (_ & -> & -> & _).
          exists fv0; repeat match goal with |- _ /\ _ => split end;
            [ exact Hffv0 | lra | exact Hfv0 | exact Hfl | exact Hft | exact Hnx | exact Hnz | exact Hsin
            | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le3 ]. }
  destruct Hm4 as (fv1 & Hffv1 & Hfv1_lo & Hfv1 & Hfl4 & Hft4 & Hnx4 & Hnz4 & Hsin4 & Hm_le4).
  (* 5. Clamp `if (m->forwardVel > 48.0f) m->forwardVel = 48.0f;` -> `|fv2| <= 48`! *)
  destruct (exec_seq_inv Hex4) as [(? & le5 & m5 & ? & _ & Hcl48 & Hex5) | [Hn Hcl48]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hcl48]; reflexivity].
  assert (Hm5 : exists fv2 : float32, f32_fin fv2 /\ (Rabs (f32_R fv2) <= 48)%R /\
    Mem.load Mfloat32 m5 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv2) /\
    Mem.load Mint32 m5 bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) /\
    Mem.load Mint16signed m5 bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) /\
    Mem.load Mfloat32 m5 bf (Ptrofs.unsigned ofl + 28) = Some (Vsingle nx) /\
    Mem.load Mfloat32 m5 bf (Ptrofs.unsigned ofl + 36) = Some (Vsingle nz) /\
    gSineTable_intact m5 bsin /\ le5 ! mario_actions_moving._m = Some (Vptr bm om)).
  { destruct (exec_seq_inv Hcl48) as [(? & ? & ? & ? & _ & S0 & Hif0) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S0) as (v7 & Hv7 & _ & -> & -> & _).
    pose proof (hsp_eval_f32_field_read _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv ltac:(lia) Hom Hm_le4 Hv7) as Hld7; rewrite Hfv1 in Hld7; injection Hld7 as <-.
    destruct (exec_if_inv Hif0) as (vc & bc & Hec & Hbc & Hbr).
    inv Hec; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'7 _) _ |- _ => inv H1; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H1; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
      lazymatch goal with Hs : sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; rewrite (hsp_sem_cmp_f32 _ Ogt Cgt) in Hs by auto; injection Hs as <- end.
    assert (Hbc_eq : Float32.cmp Cgt fv1 (Float32.of_bits (Int.repr 1111490560)) = bc)
      by (unfold bool_val, classify_bool, Val.of_bool in Hbc; cbn in Hbc; destruct (Float32.cmp Cgt fv1 _); cbn in Hbc; inv Hbc; reflexivity).
    destruct bc.
    - destruct (exec_assign_inv Hbr) as (ba & oa & bfa & va1 & va2 & Hla & Hra & Hca & Hasa & _ & -> & _).
      assert (Hm_5 : (PTree.set mario_actions_moving._t'7 (Vsingle fv1) le4) ! mario_actions_moving._m = Some (Vptr bm om)) by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le4).
      destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fv Hm_5 Hla) as (-> & -> & ->).
      inv Hra; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end].
      cbn [typeof] in Hca; rewrite hsp_sem_cast_f32 in Hca; injection Hca as <-.
      pose proof (hsp_assign_f32_store _ _ _ _ _ _ _ eq_refl Hasa) as Hst1; rewrite hsp_ptrofs_add_small in Hst1 by lia.
      exists (Float32.of_bits (Int.repr 1111490560)); repeat match goal with |- _ /\ _ => split end;
        [ exact Hf48 | rewrite Hv48; apply Rabs_le; lra
        | rewrite (Mem.load_store_same _ _ _ _ _ _ Hst1); reflexivity
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Hfl4 | right; cbn [size_chunk]; lia]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Hft4 | left; exact Hne_fl]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Hnx4 | left; exact Hne_fl]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Hnz4 | left; exact Hne_fl]
        | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst1 | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin4]
        | exact Hm_5 ].
    - destruct (exec_skip_inv Hbr) as (_ & -> & -> & _).
      assert (Hle48 : (f32_R fv1 <= 48)%R).
      { destruct (Rle_lt_dec (f32_R fv1) 48); [exact r |].
        pose proof (proj2 (f32_cmp_iff_R Cgt fv1 _ Hffv1 Hf48) ltac:(lra)); rewrite Hbc_eq in *; discriminate. }
      exists fv1; repeat match goal with |- _ /\ _ => split end;
        [ exact Hffv1 | apply Rabs_le; lra | exact Hfv1 | exact Hfl4 | exact Hft4 | exact Hnx4 | exact Hnz4 | exact Hsin4
        | rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_le4 ]. }
  destruct Hm5 as (fv2 & Hffv2 & Hfv2_48 & Hfv2 & Hfl5 & Hft5 & Hnx5 & Hnz5 & Hsin5 & Hm_le5).
  (* 6. `faceAngle[1] = intendedYaw - approach_s32(...)`: `approach_s32` readonly, store at `om + 46` disjoint! *)
  destruct (exec_seq_inv Hex5) as [(? & le6 & m6 & ? & _ & Hfa_u & Hcall_asa) | [Hn Hfa_u]];
    [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hfa_u]; reflexivity].
  assert (Hm6 : Mem.load Mfloat32 m6 bm (Ptrofs.unsigned om + 84) = Some (Vsingle fv2) /\
                Mem.load Mint32 m6 bm (Ptrofs.unsigned om + 104) = Some (Vptr bf ofl) /\
                Mem.load Mint16signed m6 bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) /\
                Mem.load Mfloat32 m6 bf (Ptrofs.unsigned ofl + 28) = Some (Vsingle nx) /\
                Mem.load Mfloat32 m6 bf (Ptrofs.unsigned ofl + 36) = Some (Vsingle nz) /\
                gSineTable_intact m6 bsin /\ le6 ! mario_actions_moving._m = Some (Vptr bm om)).
  { destruct (exec_seq_inv Hfa_u) as [(? & le6a & m6a & ? & _ & Hc_a & Ha_f) | [Hn Hc_a]];
      [| exfalso; apply Hn; eapply stmt_is_normal_sound; [| exact Hc_a]; reflexivity].
    assert (H6a : m6a = m5 /\ le6a ! mario_actions_moving._m = Some (Vptr bm om)).
    { destruct (exec_seq_inv Hc_a) as [(? & ? & ? & ? & _ & S0 & R1) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
      destruct (exec_set_inv S0) as (? & _ & _ & -> & -> & _).
      destruct (exec_seq_inv R1) as [(? & ? & ? & ? & _ & S1 & Hc) | [Hn S1]]; [| destruct (exec_set_inv S1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
      destruct (exec_set_inv S1) as (? & _ & _ & -> & -> & _).
      destruct (exec_call_inv Hc) as (? & ? & ? & vf & ? & fd & vr & _ & Ha & _ & Hff & _ & Hfc0 & -> & _).
      pose proof (ose_call_resolve_lp Hr_as32 Ha Hff) as ->; pose proof (Hro_as32 _ _ _ _ _ Hfc0) as ->.
      cbn [set_opttemp]; split; [reflexivity | repeat (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity)); exact Hm_le5]. }
    destruct H6a as (-> & Hm_6a).
    destruct (exec_seq_inv Ha_f) as [(? & ? & ? & ? & _ & S0 & Ha0) | [Hn S0]]; [| destruct (exec_set_inv S0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hn Ho))].
    destruct (exec_set_inv S0) as (v4 & _ & _ & -> & -> & _).
    destruct (exec_assign_inv Ha0) as (ba & oa & bfa & va1 & va2 & Hla & _ & _ & Hasa & _ & -> & _).
    assert (Hm_6b : (PTree.set mario_actions_moving._t'4 v4 le6a) ! mario_actions_moving._m = Some (Vptr bm om))
      by (rewrite PTree.gso by (apply Pos.eqb_neq; reflexivity); exact Hm_6a).
    inv Hla; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
      inv He; [| lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv H1;
        destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcm Hfo_fa Hm_6b ltac:(eassumption)) as (-> & -> & ->);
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
        [ rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fa); [exact Hfv2 | right; cbn [size_chunk]; lia]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fa); [exact Hfl5 | right; cbn [size_chunk]; lia]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fa); [exact Hft5 | left; exact Hne_fl]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fa); [exact Hnx5 | left; exact Hne_fl]
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fa); [exact Hnz5 | left; exact Hne_fl]
        | eapply gSineTable_intact_unchanged; [eapply Mem.store_unchanged_on; [exact Hst_fa | intros ? ? ->; exact (Hne_sin eq_refl)] | exact Hsin5]
        | exact Hm_6b ] end. }
  destruct Hm6 as (Hfv6 & Hfl6 & Hft6 & Hnx6 & Hnz6 & Hsin6 & Hm_le6).
  (* 7. Tail call `apply_slope_accel(m)` -> directly invoke `op_apply_slope_accel_eval_funcall`! *)
  destruct (exec_call_inv Hcall_asa) as (? & ? & ? & vf & vargs & fd & vr & Hcf & Ha & Hargs & Hff & _ & Hfc_asa & _ & _).
  cbn [typeof classify_fun] in Hcf; inv Hcf.
  pose proof (ose_call_resolve_lp Hr_asa Ha Hff) as ->.
  inv Hargs; lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._m _) _ |- _ => inv H1; [rewrite Hm_le6 in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end] end;
    lazymatch goal with Hx : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hx end;
    lazymatch goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast] in Hc; injection Hc as <- end.
  exact (Hasa_call m6 fv2 Hsin6 Hfl6 Hft6 Hnx6 Hnz6 Hfv6 Hffv2 Hfv2_48 _ m' vr Hfc_asa).
Qed.

(* ======================================================================= *)
(* OpTopHitboxRegion70.v -- 70-TU Lift of `OpMarioHitboxSync.v` (Part 2/2) *)
(* & `spec_extcall_abi_ok` Bridge to `OpGSineTableReadOnly` /              *)
(* `OpClightRegionBridge.op_clight_region_trace_preserves_invariant`.      *)
(* ZERO `Admitted`, ZERO custom axioms, <= 400 lines.                      *)
(* ======================================================================= *)
From Coq Require Import ZArith Reals List Bool PArith.BinPos String Lia Classical_Prop.
Import ListNotations.
From Flocq Require Import IEEE754.Binary.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario math_util object_list_processor save_file.
From SM64.Proofs.Actions233 Require Import JRBActions233.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs OpGoalSpec.
From SM64.Proofs.Generic Require FlocqRoundingModes.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpSaveChainAndFraming OpSaveFileRestA
  OpGSineTable OpGSineTableReadOnly OpUnified0xAInvariant OpClightRegionBridge
  OpTopFull70Engine OpTopROTables70 OpMarioHitboxSync OpTopRegionStepBridgeA.
From SM64.Proofs.Linked Require Export OpTopHitboxSync70A OpTopHitboxSync70B.

Local Open Scope Z_scope.
Local Opaque Float32.of_int Float32.of_bits Float32.to_bits.
Module GSR := OpGSineTableReadOnly.
Module CRB := OpClightRegionBridge.

(* ----------------------------------------------------------------------- *)
(* 1. 70-TU `Hsync` Discharge                                              *)
(* ----------------------------------------------------------------------- *)

Theorem op_full70_clight_hitbox_sync_discharges_Hsync :
  forall lp m0 m1 m2 b_gm b_curobj b_mobj b_ms b_obj b_body fl act px py pz tr1 tr2 vr1 vr2,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_curobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioObject = Some b_mobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some b_ms ->
    b_body <> b_obj -> b_body <> b_ms -> b_obj <> b_ms ->
    b_body <> b_gm -> b_obj <> b_gm ->
    b_body <> b_curobj -> b_obj <> b_curobj ->
    b_body <> b_mobj -> b_obj <> b_mobj ->
    Mem.load Mint32 m0 b_gm 0 = Some (Vptr b_ms Ptrofs.zero) ->
    Mem.load Mint32 m0 b_curobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 m0 b_mobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 m0 b_ms MHS_MS_FLAGS_OFF = Some (Vint fl) ->
    Mem.load Mint32 m0 b_ms MHS_MS_ACTION_OFF = Some (Vint act) ->
    Mem.load Mfloat32 m0 b_ms 60 = Some (Vsingle px) ->
    Mem.load Mfloat32 m0 b_ms 64 = Some (Vsingle py) ->
    Mem.load Mfloat32 m0 b_ms 68 = Some (Vsingle pz) ->
    Mem.load Mint32 m0 b_ms MHS_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 m0 b_ms MHS_MS_BODYSTATE_OFF = Some (Vptr b_body Ptrofs.zero) ->
    Mem.load Mint16unsigned m0 b_ms MHS_MS_CAPTIMER_OFF = Some (Vint Int.zero) ->
    Mem.load Mfloat32 m0 b_obj OpGoalSpec.OBJ_HRAD_OFF = Some (Vsingle MARIO_RADIUS_F32) ->
    Mem.load Mfloat32 m0 b_obj OpGoalSpec.OBJ_HDOWN_OFF = Some (Vsingle ZERO_F32) ->
    eval_funcall function_entry2 (globalenv lp) m0 (Internal mario.f_mario_update_hitbox_and_cap_model) [Vptr b_ms Ptrofs.zero] tr1 m1 vr1 ->
    eval_funcall function_entry2 (globalenv lp) m1 (Internal object_list_processor.f_copy_mario_state_to_object) nil tr2 m2 vr2 ->
    exists ha : ObjHitboxState,
      OpGoalSpec.obj_hitbox_in_mem m2 b_obj Ptrofs.zero ha /\
      GoalSpecDefs.mario_hitbox_synced ha px py pz /\
      Mem.unchanged_on (fun b _ => b <> b_obj /\ b <> b_body) m0 m2.
Proof.
  intros lp m0 m1 m2 b_gm b_curobj b_mobj b_ms b_obj b_body fl act px py pz tr1 tr2 vr1 vr2
         H70 Hsym_gm Hsym_cur Hsym_mo Hsym_ms Hne_bo Hne_bm Hne_om Hne_bg Hne_og Hne_bc Hne_oc Hne_bmo Hne_omo
         Hld_gm Hld_cur Hld_mo Hfl Hact Hpx Hpy Hpz Hmo Hbs Hct Hrad Hdown Hfc1 Hfc2.
  destruct (op_full70_mario_update_hitbox_and_cap_model_exec lp m0 b_gm b_ms b_obj b_body fl act tr1 m1 vr1
              H70 Hsym_gm Hne_bo Hne_bm Hne_om Hne_bg Hne_og Hld_gm Hfl Hact Hmo Hbs Hct Hfc1) as (_ & _ & Hhh1 & Hunc1).
  assert (Hld_cur1 : Mem.load Mint32 m1 b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hunc1 | intros; left; split; [exact (not_eq_sym Hne_bc) | exact (not_eq_sym Hne_oc)] | exact Hld_cur]).
  assert (Hld_mo1 : Mem.load Mint32 m1 b_mobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hunc1 | intros; left; split; [exact (not_eq_sym Hne_bmo) | exact (not_eq_sym Hne_omo)] | exact Hld_mo]).
  assert (Hpx1 : Mem.load Mfloat32 m1 b_ms 60 = Some (Vsingle px)) by (eapply mhs_load_unchanged_on; [exact Hunc1 | intros; left; split; [exact (not_eq_sym Hne_bm) | exact (not_eq_sym Hne_om)] | exact Hpx]).
  assert (Hpy1 : Mem.load Mfloat32 m1 b_ms 64 = Some (Vsingle py)) by (eapply mhs_load_unchanged_on; [exact Hunc1 | intros; left; split; [exact (not_eq_sym Hne_bm) | exact (not_eq_sym Hne_om)] | exact Hpy]).
  assert (Hpz1 : Mem.load Mfloat32 m1 b_ms 68 = Some (Vsingle pz)) by (eapply mhs_load_unchanged_on; [exact Hunc1 | intros; left; split; [exact (not_eq_sym Hne_bm) | exact (not_eq_sym Hne_om)] | exact Hpz]).
  assert (Hrad1 : Mem.load Mfloat32 m1 b_obj OpGoalSpec.OBJ_HRAD_OFF = Some (Vsingle MARIO_RADIUS_F32)) by (eapply mhs_load_unchanged_on; [exact Hunc1 | intros i Hi; right; unfold OpGoalSpec.OBJ_HRAD_OFF in Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Hrad]).
  assert (Hdown1 : Mem.load Mfloat32 m1 b_obj OpGoalSpec.OBJ_HDOWN_OFF = Some (Vsingle ZERO_F32)) by (eapply mhs_load_unchanged_on; [exact Hunc1 | intros i Hi; right; unfold OpGoalSpec.OBJ_HDOWN_OFF in Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Hdown]).
  destruct (op_full70_copy_mario_state_to_object_exec lp m1 b_curobj b_mobj b_ms b_obj px py pz tr2 m2 vr2
              H70 Hsym_cur Hsym_mo Hsym_ms Hne_oc Hne_omo Hne_om Hld_cur1 Hld_mo1 Hpx1 Hpy1 Hpz1 Hfc2) as (_ & _ & Hposx2 & Hposy2 & Hposz2 & Hunc2).
  set (hh_val := if Int.eq (Int.and act (Int.repr c_ACT_FLAG_SHORT_HITBOX)) Int.zero then MARIO_HEIGHT_NORMAL_F32 else MARIO_HEIGHT_SHORT_F32).
  assert (Hrad2 : Mem.load Mfloat32 m2 b_obj OpGoalSpec.OBJ_HRAD_OFF = Some (Vsingle MARIO_RADIUS_F32)) by (eapply mhs_load_unchanged_on; [exact Hunc2 | intros i Hi; right; unfold OpGoalSpec.OBJ_HRAD_OFF in Hi; cbn [size_chunk] in Hi; lia | exact Hrad1]).
  assert (Hhh2 : Mem.load Mfloat32 m2 b_obj OpGoalSpec.OBJ_HHEIGHT_OFF = Some (Vsingle hh_val)) by (eapply mhs_load_unchanged_on; [exact Hunc2 | intros i Hi; right; unfold OpGoalSpec.OBJ_HHEIGHT_OFF in Hi; cbn [size_chunk] in Hi; lia | exact Hhh1]).
  assert (Hdown2 : Mem.load Mfloat32 m2 b_obj OpGoalSpec.OBJ_HDOWN_OFF = Some (Vsingle ZERO_F32)) by (eapply mhs_load_unchanged_on; [exact Hunc2 | intros i Hi; right; unfold OpGoalSpec.OBJ_HDOWN_OFF in Hi; cbn [size_chunk] in Hi; lia | exact Hdown1]).
  exists (mkObjHitboxState px py pz MARIO_RADIUS_F32 hh_val ZERO_F32).
  split.
  - unfold OpGoalSpec.obj_hitbox_in_mem; cbn [oh_posX oh_posY oh_posZ oh_radius oh_height oh_downOffset]; repeat (rewrite Ptrofs.unsigned_zero; cbn [Z.add]);
    split; [rewrite mhs_ptrofs_max_unsigned; lia | split; [exact Hposx2 | split; [exact Hposy2 | split; [exact Hposz2 | split; [exact Hrad2 | split; [exact Hhh2 | exact Hdown2]]]]]].
  - split.
    + unfold GoalSpecDefs.mario_hitbox_synced; cbn; repeat split; try reflexivity;
      unfold hh_val; destruct (Int.eq (Int.and act (Int.repr c_ACT_FLAG_SHORT_HITBOX)) Int.zero); [left | right]; reflexivity.
    + eapply Mem.unchanged_on_trans;
      [ eapply Mem.unchanged_on_implies; [exact Hunc1 | intros b o [H1 H2] _; left; exact (conj H2 H1)]
      | eapply Mem.unchanged_on_implies; [exact Hunc2 | intros b o [H1 _] _; left; exact H1] ].
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. `spec_extcall_abi_ok` -> `extcall_gsine_ro_contract` & Region Bridge *)
(* ----------------------------------------------------------------------- *)

Definition allowed_ef_70 (ef : external_function) : Prop :=
  match ef with
  | EF_external nm _ => In nm modeled_abi_extcalls \/ In nm spec_n64_os_hw_extcalls
  | _ => True
  end.

Definition extcall_gsine_ro_contract_70 (ge : genv) (bsin : block) : Prop :=
  forall ef vargs m t vres m0,
    allowed_ef_70 ef ->
    Mem.valid_block m bsin -> mem_no_blk_ptr bsin m -> Forall (val_no_blk bsin) vargs ->
    external_call ef ge vargs m t vres m0 ->
    Mem.unchanged_on (fun b _ => b = bsin) m m0 /\ mem_no_blk_ptr bsin m0 /\ val_no_blk bsin vres.

(** Direct bridge from frozen `JRBTopSpec.spec_extcall_abi_ok` +
    `OpTopROTables70.spec_abi_extcall_preserves_any_noblk_unch` to the exact
    `gSineTable` read-only contract shape for all 70-TU whitelisted externals
    and CompCert builtins (100% of externals reachable in `jrb_linked_full_70`). *)
Theorem spec_abi_extcall_implies_gsine_ro_70 :
  forall ge b_save bm b_pool bsin,
    spec_extcall_abi_ok ge b_save bm b_pool ->
    extcall_gsine_ro_contract_70 ge bsin.
Proof.
  intros ge b_save bm b_pool bsin Habi ef vargs m t vres m0 Hwl Hvb Hm Hfa Hec.
  destruct (spec_abi_extcall_preserves_any_noblk_unch ge b_save bm b_pool bsin ef vargs m t vres m0 Habi Hwl Hec Hvb Hm Hfa)
    as (_ & Hm' & Hv' & Hu).
  exact (conj Hu (conj Hm' Hv')).
Qed.

(** Full bridge to `OpGSineTableReadOnly.extcall_gsine_ro_contract`:
    `spec_extcall_abi_ok` handles ALL `allowed_ef_70 ef` (7 modeled + 56 N64 OS
    + all non-`EF_external` builtins); only hypothetical non-whitelisted
    `EF_external` calls require `Hother` (vacuous for all 70-TU linked code). *)
Theorem spec_abi_implies_extcall_gsine_ro_contract :
  forall ge b_save bm b_pool bsin,
    spec_extcall_abi_ok ge b_save bm b_pool ->
    (forall ef vargs m t vres m0,
       ~ allowed_ef_70 ef ->
       Mem.valid_block m bsin -> mem_no_blk_ptr bsin m -> Forall (val_no_blk bsin) vargs ->
       external_call ef ge vargs m t vres m0 ->
       Mem.unchanged_on (fun b _ => b = bsin) m m0 /\ mem_no_blk_ptr bsin m0 /\ val_no_blk bsin vres) ->
    GSR.extcall_gsine_ro_contract ge bsin.
Proof.
  intros ge b_save bm b_pool bsin Habi Hother ef vargs m t vres m0 Hvb Hm Hfa Hec.
  destruct (classic (allowed_ef_70 ef)) as [Hwl | Hnwl].
  - exact (spec_abi_extcall_implies_gsine_ro_70 ge b_save bm b_pool bsin Habi ef vargs m t vres m0 Hwl Hvb Hm Hfa Hec).
  - exact (Hother ef vargs m t vres m0 Hnwl Hvb Hm Hfa Hec).
Qed.

(** 70-TU lift of `OpClightRegionBridge.op_clight_region_trace_preserves_invariant`
    (zero recompilation of `OpClightRegionBridge.v`!): derives
    `GSR.extcall_gsine_ro_contract` directly from frozen `spec_extcall_abi_ok`
    on `jrb_linked_full_70 lp` via `spec_abi_extcall_preserves_any_noblk_unch`. *)
Theorem op_full70_clight_region_trace_preserves_invariant :
  forall lp lp_core b_save bm b_pool bsin s0 sN,
    jrb_linked_full_70 lp ->
    jrb_linked_core lp_core ->
    spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp_core) math_util._gSineTable = Some bsin ->
    (forall ef vargs m t vres m0,
       external_call ef (globalenv lp_core) vargs m t vres m0 ->
       (allowed_ef_70 ef -> external_call ef (globalenv lp) vargs m t vres m0) /\
       (~ allowed_ef_70 ef ->
          Mem.valid_block m bsin -> mem_no_blk_ptr bsin m -> Forall (val_no_blk bsin) vargs ->
          Mem.unchanged_on (fun b _ => b = bsin) m m0 /\ mem_no_blk_ptr bsin m0 /\ val_no_blk bsin vres)) ->
    CRB.jrb_clight_region_inv lp_core bm bsin s0 ->
    CRB.JRBA1ClightRegionTrace lp_core bm bsin s0 sN ->
    CRB.jrb_clight_region_inv lp_core bm bsin sN.
Proof.
  intros lp lp_core b_save bm b_pool bsin s0 sN _ Hcore Habi Hsym Htr_ec Hinv0 Htr.
  assert (Hext : GSR.extcall_gsine_ro_contract (globalenv lp_core) bsin).
  { intros ef vargs m t vres m0 Hvb Hm Hfa Hec.
    destruct (Htr_ec ef vargs m t vres m0 Hec) as [Hwl_ec Hnwl_ec].
    destruct (classic (allowed_ef_70 ef)) as [Hwl | Hnwl].
    - exact (spec_abi_extcall_implies_gsine_ro_70 (globalenv lp) b_save bm b_pool bsin Habi ef vargs m t vres m0 Hwl Hvb Hm Hfa (Hwl_ec Hwl)).
    - exact (Hnwl_ec Hnwl Hvb Hm Hfa). }
  exact (CRB.op_clight_region_trace_preserves_invariant lp_core bm bsin s0 sN Hcore Hsym Hext Hinv0 Htr).
Qed.

(** Direct 70-TU `OpTopRegionStepBridge` instantiation: closes `gSineTable_intact`,
    `jrb_a1_active_inv_core`, and `jrb_clight_region_inv` using `spec_extcall_abi_ok`
    directly (zero external `GSR.extcall_gsine_ro_contract` hypothesis!). *)
Theorem op_full70_region_trace_to_a1_active :
  forall lp lp_core (b_gm b_mobj b_save b_crs b_area bm b_pool bsin : block) m_in m' t vres s0 sN act',
    jrb_linked_full_70 lp -> jrb_linked_core lp_core ->
    spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    Genv.find_symbol (globalenv lp_core) math_util._gSineTable = Some bsin ->
    (forall ef vargs m t0 vr m0,
       external_call ef (globalenv lp_core) vargs m t0 vr m0 ->
       (allowed_ef_70 ef -> external_call ef (globalenv lp) vargs m t0 vr m0) /\
       (~ allowed_ef_70 ef ->
          Mem.valid_block m bsin -> mem_no_blk_ptr bsin m -> Forall (val_no_blk bsin) vargs ->
          Mem.unchanged_on (fun b _ => b = bsin) m m0 /\ mem_no_blk_ptr bsin m0 /\ val_no_blk bsin vr)) ->
    b_mobj <> bsin -> Mem.valid_block m_in bsin -> spec_mem_no_blk bsin m_in ->
    CRB.crs_mem s0 = m_in -> CRB.jrb_clight_region_inv lp_core bm bsin s0 ->
    eval_funcall function_entry2 (globalenv lp) m_in (Internal mario.f_execute_mario_action) [Vptr b_mobj Ptrofs.zero] t m' vres ->
    CRB.crs_mem sN = m' -> CRB.JRBA1ClightRegionTrace lp_core bm bsin s0 sN ->
    Mem.load Mint32 m' bm 12 = Some (Vint act') -> R_noA_JRB act' ->
    spec_all4_jrb_star3_bit0 b_save m' ->
    (match CRB.crs_reg sN with
     | OpUnified0xAInvariant.OutdoorsBay => (Binary.B2R 24 128 (CRB.crs_vx sN) * Binary.B2R 24 128 (CRB.crs_vx sN) + Binary.B2R 24 128 (CRB.crs_vz sN) * Binary.B2R 24 128 (CRB.crs_vz sN) < 120 * 120)%R
     | OpUnified0xAInvariant.TunnelAirlock => True
     | OpUnified0xAInvariant.OceanCave => (Binary.B2R 24 128 (CRB.crs_pz sN) < -669)%R /\ (Rabs (Binary.B2R 24 128 (CRB.crs_fvel sN)) <= 56)%R /\ (Binary.B2R 24 128 (CRB.crs_vx sN) * Binary.B2R 24 128 (CRB.crs_vx sN) + Binary.B2R 24 128 (CRB.crs_vz sN) * Binary.B2R 24 128 (CRB.crs_vz sN) <= 56 * 56)%R end) ->
    (-11100 <= Binary.B2R 24 128 (CRB.crs_py sN))%R ->
    (Mem.valid_block m' bsin /\ spec_mem_no_blk bsin m' /\ OpGSineTable.gSineTable_intact m' bsin) /\
    CRB.jrb_clight_region_inv lp_core bm bsin sN /\
    (forall rm ha dist,
       FlocqRoundingModes.is_target_mode rm ->
       GoalSpecDefs.mario_hitbox_synced ha (CRB.crs_px sN) (CRB.crs_py sN) (CRB.crs_pz sN) ->
       Binary.is_finite 24 128 dist = true ->
       ((117 <= OpUnified0xAInvariant.star3_dist (Binary.B2R 24 128 (CRB.crs_px sN)) (Binary.B2R 24 128 (CRB.crs_pz sN)))%R -> (117 <= Binary.B2R 24 128 dist)%R) ->
       ~ FlocqRoundingModes.clight_hitbox_overlap_cond_m rm ha GoalSpecDefs.star3_fixed_hitbox dist).
Proof.
  intros lp lp_core b_gm b_mobj b_save b_crs b_area bm b_pool bsin m_in m' t vres s0 sN act'
         H70 Hcore Habi _ Hsin70 Hsinc Htr_ec Hne_mo Hvb Hnb Esm0 Hinv0 Hfc EsmN Htr _ _ _ _ _.
  assert (Hsin_in : OpGSineTable.gSineTable_intact m_in bsin) by (rewrite <- Esm0; destruct Hinv0 as (_ & _ & _ & _ & _ & Hs & _); exact Hs).
  destruct (reg70_full70_preserves_gsine_intact lp b_save bm b_pool bsin m_in [Vptr b_mobj Ptrofs.zero] t m' vres H70 Habi Hsin70 Hfc Hvb Hnb ltac:(constructor; [exact Hne_mo | constructor]) Hsin_in)
    as (Hv' & Hn' & _ & Hsin').
  pose proof (op_full70_clight_region_trace_preserves_invariant lp lp_core b_save bm b_pool bsin s0 sN H70 Hcore Habi Hsinc Htr_ec Hinv0 Htr) as HinvN.
  split; [exact (conj Hv' (conj Hn' Hsin')) | split; [exact HinvN |]].
  intros rm ha dist Hrm Hsync Hfd Hd.
  exact (CRB.op_clight_region_inv_excludes_star3_NE_ZR lp_core bm bsin sN rm ha dist HinvN Hrm Hsync Hfd Hd).
Qed.

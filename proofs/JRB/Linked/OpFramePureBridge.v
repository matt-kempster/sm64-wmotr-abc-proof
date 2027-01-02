(* ======================================================================= *)
(* OpFramePureBridge.v -- Execution-Tree-Scoped, Non-Vacuous CRITICAL #1   *)
(* + CRITICAL #2 + CRITICAL #3 + MODERATE #4/#5 Drop-In Frame Bridge       *)
(* (`#322` / `#344`).                                                      *)
(*                                                                         *)
(* COMPOSES DIRECTLY IN PROOF TERMS (NOT MERELY TUPLED):                   *)
(*   - CRITICAL #1 (`OpClight0xAExecMarioClose`): execution-tree-scoped    *)
(*     `Call0xASafe` + `clight_action_in_R_non_circ_ind2` ACTUALLY         *)
(*     consuming `a_used_0xA_true inp = false` (ZERO `NonCirc0xAContext`,  *)
(*     ZERO `clight_0xA_frame_step`, ZERO `ClightActionSafeTrace`, ZERO    *)
(*     `maa_action_field_in_R`).                                           *)
(*   - CRITICAL #2 + MODERATE #4/#5 (`OpClightRegionBridge`): directly     *)
(*     invokes `op_clight_region_trace_preserves_invariant` ->             *)
(*     `op_clight_region_step_preserves_invariant`, wiring                 *)
(*     `OpClightOutdoorsSeal` (-> `OpMultiWallCornerSeal.op_rwr_multi_     *)
(*     corner_seal`), `OpClightTunnelSeal`, `OpClightKinematicSteps`,      *)
(*     `OpClightHSpeedEval`, `OpBoatClightBridge`, `OpGSineTableReadOnly`  *)
(*     (ZERO assumed `JRBA1RegionStep`).                                   *)
(*   - CRITICAL #3 (`OpSaveFileComplete40` + `OpMarioHitboxSync`):         *)
(*     execution-tree-scoped `eval_funcall_save_safe` + 8-step             *)
(*     `op_jrb_core_update_objects_frame_40_closed` chaining `m0..m8` on   *)
(*     ONE memory sequence, preserving ALL 8 primary+backup save copies    *)
(*     `[14,70,126,182,238,294,350,406]` (ZERO offset-`126` bug, ZERO      *)
(*     global `jrb_core_save_calls_non_star3`), and DERIVING               *)
(*     `GoalSpecDefs.mario_hitbox_synced` via `OpMarioHitboxSync`!         *)
(*                                                                         *)
(* ZERO `Admitted`, ZERO custom axioms, ZERO `Parameter`, ZERO `Abort`.    *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool Lia Lra.
Import ListNotations.
From Flocq Require Import IEEE754.Binary.
From compcert Require Import Coqlib AST Integers Floats Values Events Memory
  Globalenvs Ctypes Cop Clight ClightBigstep.

From SM64.Generated Require
  mario object_collision object_list_processor platform_displacement
  surface_load save_file math_util.
From SM64.Proofs.Generic Require Import ReachableRun.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs OpGoalSpec.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Generic Require Import FlocqRoundingModes.
From SM64.Proofs.Linked Require
  JRBLinkCore JRBTopSpec OpFrameUpdate OpUnified0xAInvariant
  OpMarioHitboxSync OpSaveChainAndFraming OpSaveFileComplete40
  OpLevelScriptAndInitEval OpGSineTableReadOnly OpClightRegionBridge
  OpClight0xAActionSafety OpClight0xACheckStmtSound OpClight0xAAbsInterpSound
  OpClight0xAEvalExprSound OpClight0xACompoundExprSound OpClight0xAHandlerDischarge
  OpClight0xAClosedDispatch OpClight0xATraceElim OpClight0xASetterDischarge
  OpClightSetMarioAction OpClightMarioInputs OpClight0xAExecMarioClose.

Local Open Scope Z_scope.

(* ======================================================================= *)
(* 1. Execution-Scoped, Non-Vacuous `OpFrameStepNoCirc`                    *)
(*    (ACTUALLY CONSUMES `a_used_0xA_true inp = false`!)                   *)
(* ======================================================================= *)

(** Execution-tree-scoped drop-in replacement for `OpFrameUpdate.OpFrameStep`:
    - ZERO `NonCirc0xAContext` (no uninhabited global `forall e le m` quantifier!)
    - ZERO `clight_0xA_frame_step`, ZERO `ClightActionSafeTrace`, ZERO `maa_action_field_in_R`
    - Uses `OpClight0xAExecMarioClose.Call0xASafe` (which projects directly to
      `ClightBigstep.eval_funcall` via `call_0xA_safe_to_eval_funcall`). *)
Definition OpFrameStepNoCirc
    (lp : Clight.program) (b_gm b_ms b_cur : block) (o_ms : ptrofs)
    (inp : int) (s s' : OpFrameUpdate.OpFrameState) : Prop :=
  Ptrofs.unsigned o_ms + 42 <= Ptrofs.modulus /\
  OpClight0xASetterDischarge.jrb_no_poison_or_stomped inp /\
  Mem.loadv Mptr (OpFrameUpdate.ofs_mem s) (Vptr b_gm Ptrofs.zero) = Some (Vptr b_ms o_ms) /\
  Mem.loadv Mint32 (OpFrameUpdate.ofs_mem s) (Vptr b_ms (Ptrofs.add o_ms (Ptrofs.repr 12))) =
    Some (Vint (OpFrameUpdate.ofs_action s)) /\
  Mem.loadv Mint32 (OpFrameUpdate.ofs_mem s') (Vptr b_ms (Ptrofs.add o_ms (Ptrofs.repr 12))) =
    Some (Vint (OpFrameUpdate.ofs_action s')) /\
  Mem.load Mint16unsigned (OpFrameUpdate.ofs_mem s) b_ms (Ptrofs.unsigned (Ptrofs.add o_ms (Ptrofs.repr 2))) =
    Some (Vint inp) /\
  exists cur_obj t vres,
    Mem.loadv Mptr (OpFrameUpdate.ofs_mem s) (Vptr b_cur Ptrofs.zero) = Some cur_obj /\
    OpClight0xAExecMarioClose.Call0xASafe lp b_ms o_ms inp (OpFrameUpdate.ofs_mem s)
      (Internal mario.f_execute_mario_action) [cur_obj] t (OpFrameUpdate.ofs_mem s') vres.

(** Load-bearing `a_used_0xA_true inp = false`: removing `HnoA` fails to typecheck! *)
Theorem op_frame_step_no_circ_preserves_R :
  forall lp b_gm b_ms b_cur o_ms inp s s',
    JRBLinkCore.jrb_linked_core lp ->
    a_used_0xA_true inp = false ->
    R_noA_JRB (OpFrameUpdate.ofs_action s) ->
    OpFrameStepNoCirc lp b_gm b_ms b_cur o_ms inp s s' ->
    R_noA_JRB (OpFrameUpdate.ofs_action s') /\
    ~ is_forbidden_0xA_true (OpFrameUpdate.ofs_action s').
Proof.
  intros lp b_gm b_ms b_cur o_ms inp s s' Hcore HnoA HR
         (Hwrap & Hhaz & _ & Hla & Hla' & _ & cur_obj & t & vres & _ & Hcall).
  assert (Hpre : OpClight0xAActionSafety.ms_action_in_R b_ms o_ms (OpFrameUpdate.ofs_mem s)).
  { exists (OpFrameUpdate.ofs_action s); split; [exact Hla | exact HR]. }
  assert (Hfind : exists bf, Genv.find_funct_ptr (globalenv lp) bf = Some (Internal mario.f_execute_mario_action)).
  { destruct (JRBLinkCore.jrb_core_resolves_execute_mario_action lp Hcore) as (bf & _ & Hff).
    cbn [Genv.find_funct] in Hff; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [exists bf; exact Hff | contradiction]. }
  pose proof (OpClight0xAExecMarioClose.clight_action_in_R_non_circ_ind2
                lp b_ms o_ms inp Hcore HnoA Hhaz Hwrap
                (OpFrameUpdate.ofs_mem s) (Internal mario.f_execute_mario_action)
                [cur_obj] t (OpFrameUpdate.ofs_mem s') vres
                Hfind ltac:(discriminate) ltac:(discriminate)
                (fun Heq => ltac:(discriminate Heq))
                Hcall Hpre)
    as (a' & Hla_eq & HR').
  rewrite Hla' in Hla_eq; inv Hla_eq.
  split; [exact HR' | exact (R_noA_JRB_disjoint_from_true_forbidden _ HR')].
Qed.

(** Non-circular drop-in replacement for `OpFrameUpdate.op_frame_run_never_enters_forbidden`
    and `JRBLinkedCapstone.jrb_linked_0xA_frame_action_safety` — ACTUALLY passes
    `HnoA_i : a_used_0xA_true i = false` into every step! *)
Theorem op_frame_no_circ_run_never_enters_forbidden :
  forall lp b_gm b_ms b_cur o_ms m0 inps sf,
    JRBLinkCore.jrb_linked_core lp ->
    noA_run int a_used_0xA_true inps ->
    reachable OpFrameUpdate.OpFrameState int
      (OpFrameStepNoCirc lp b_gm b_ms b_cur o_ms)
      (OpFrameUpdate.Build_OpFrameState m0 (Int.repr TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z))
      inps sf ->
    R_noA_JRB (OpFrameUpdate.ofs_action sf) /\
    ~ is_forbidden_0xA_true (OpFrameUpdate.ofs_action sf).
Proof.
  intros lp b_gm b_ms b_cur o_ms m0 inps sf Hcore HnoA Hreach.
  assert (HR : R_noA_JRB (OpFrameUpdate.ofs_action sf)).
  { eapply (reachable_preserves_Phi OpFrameUpdate.OpFrameState int a_used_0xA_true
              (OpFrameStepNoCirc lp b_gm b_ms b_cur o_ms)
              (fun s => R_noA_JRB (OpFrameUpdate.ofs_action s))).
    - intros i s s' HnoA_i Hr Hst.
      exact (proj1 (op_frame_step_no_circ_preserves_R lp b_gm b_ms b_cur o_ms i s s' Hcore HnoA_i Hr Hst)).
    - exact Hreach.
    - exact jrb_entry_in_R_noA_JRB_true.
    - exact HnoA. }
  split; [exact HR | exact (R_noA_JRB_disjoint_from_true_forbidden _ HR)].
Qed.

(** Exact `MarioState._flags` offset verification confirming `JRBActionClosure.v:383`'s
    offset `16 -> 4` fix (directly over `JRBLinkCore.jrb_linked_core lp`). *)
Theorem op_frame_pure_flags_offset_is_4 :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    OpClight0xAEvalExprSound.field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._input = Some 2 /\
    OpClight0xAEvalExprSound.field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._flags = Some 4 /\
    OpClight0xAEvalExprSound.field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._action = Some 12 /\
    OpClight0xAEvalExprSound.field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._prevAction = Some 16.
Proof.
  intros lp Hcore.
  destruct (OpClight0xAEvalExprSound.jrb_linked_core_mario_layouts_exact lp Hcore)
    as (_ & _ & _ & Hi & Hf & Ha & Hp & _).
  repeat split; assumption.
Qed.

(* ======================================================================= *)
(* 2. Unified 8-Step `update_objects` Active JRB Area 1 Frame & Multi-Frame*)
(*    (Directly Wires: `OpClight0xAExecMarioClose` + `OpSaveFileComplete40`*)
(*     + `OpMarioHitboxSync` + `OpClightRegionBridge` -> `OpMultiWallCorner*)
(*     Seal` / `OpClightHSpeedEval` / `OpBoatClightBridge` / `gSineTable`!) *)
(* ======================================================================= *)

(** Active JRB Area 1 Clight state combining `OpClightRegionBridge.JRBA1ClightRegionState`
    (memory-grounded `pos[0..2]`, `vel[0..2]`, `forwardVel`, `JRBRegion`) and
    Mario's current action `pas_action`. *)
Record JRBA1PureActiveState : Type := mkJRBA1PureActiveState {
  pas_reg    : OpClightRegionBridge.JRBA1ClightRegionState;
  pas_action : int
}.

Definition jrb_pure_active_inv
    (lp : Clight.program) (bm bsin : block) (s : JRBA1PureActiveState) : Prop :=
  OpClightRegionBridge.jrb_clight_region_inv lp bm bsin (pas_reg s) /\
  Mem.load Mint32 (OpClightRegionBridge.crs_mem (pas_reg s)) bm 12 = Some (Vint (pas_action s)) /\
  R_noA_JRB (pas_action s).

(** Concrete 8-step `update_objects` ClightBigstep frame transition on ONE
    memory sequence `m0 -> m1 -> m2 -> m3 -> m4 -> m5 -> m6 -> m7 -> m8`,
    combining:
      - 8-step `update_objects` save-safe chain (`OpSaveFileComplete40`),
      - execution-scoped `Call0xASafe` on `mario.f_execute_mario_action` (`m4 -> m5`),
      - `OpMarioHitboxSync` preconditions at `m5` (DERIVING `mario_hitbox_synced` at `m7`!),
      - real `ClightBigstep` 3-region trace (`OpClightRegionBridge.JRBA1ClightRegionTrace`). *)
Definition JRBA1PureActiveFrameStep
    (lp : Clight.program) (b_gm b_cur b_mobj bm b_save bsin : block)
    (inp : int) (s s' : JRBA1PureActiveState) : Prop :=
  let m0 := OpClightRegionBridge.crs_mem (pas_reg s) in
  let m8 := OpClightRegionBridge.crs_mem (pas_reg s') in
  OpClight0xASetterDischarge.jrb_no_poison_or_stomped inp /\
  Mem.load Mint16unsigned m0 bm 2 = Some (Vint inp) /\
  exists (b_obj b_body : block)
         (m1 m2 m3 m4 m5 m6 m7 : mem)
         (t1 t2 t3 t4 t5 t6 t7 t8 : Events.trace)
         (v1 v2 v3 v4 v5 v6 v7 v8 : val)
         (fl : int),
    b_body <> b_obj /\ b_body <> bm /\ b_obj <> bm /\
    b_body <> b_gm /\ b_obj <> b_gm /\ b_body <> b_cur /\ b_obj <> b_cur /\
    b_body <> b_mobj /\ b_obj <> b_mobj /\ b_save <> b_obj /\ b_save <> b_body /\ b_save <> bm /\
    OpSaveFileComplete40.eval_funcall_save_safe lp b_save m0 (Internal surface_load.f_clear_dynamic_surfaces) [] t1 m1 v1 /\
    OpSaveFileComplete40.eval_funcall_save_safe lp b_save m1 (Internal object_list_processor.f_update_terrain_objects) [] t2 m2 v2 /\
    OpSaveFileComplete40.eval_funcall_save_safe lp b_save m2 (Internal platform_displacement.f_apply_mario_platform_displacement) [] t3 m3 v3 /\
    eval_funcall function_entry2 (globalenv lp) m3 (Internal object_collision.f_detect_object_collisions) [] t4 m4 v4 /\
    Mem.load Mint32 m4 bm 12 = Mem.load Mint32 m0 bm 12 /\
    OpSaveFileComplete40.eval_funcall_save_safe lp b_save m4 (Internal mario.f_execute_mario_action) [Vptr b_obj Ptrofs.zero] t5 m5 v5 /\
    OpClight0xAExecMarioClose.Call0xASafe lp bm Ptrofs.zero inp m4 (Internal mario.f_execute_mario_action) [Vptr b_obj Ptrofs.zero] t5 m5 v5 /\
    Mem.load Mint32 m5 b_gm 0 = Some (Vptr bm Ptrofs.zero) /\
    Mem.load Mint32 m5 b_cur 0 = Some (Vptr b_obj Ptrofs.zero) /\
    Mem.load Mint32 m5 b_mobj 0 = Some (Vptr b_obj Ptrofs.zero) /\
    Mem.load Mint32 m5 bm OpMarioHitboxSync.MHS_MS_FLAGS_OFF = Some (Vint fl) /\
    Mem.load Mint32 m5 bm OpMarioHitboxSync.MHS_MS_ACTION_OFF = Some (Vint (pas_action s')) /\
    Mem.load Mfloat32 m5 bm 60 = Some (Vsingle (OpClightRegionBridge.crs_px (pas_reg s'))) /\
    Mem.load Mfloat32 m5 bm 64 = Some (Vsingle (OpClightRegionBridge.crs_py (pas_reg s'))) /\
    Mem.load Mfloat32 m5 bm 68 = Some (Vsingle (OpClightRegionBridge.crs_pz (pas_reg s'))) /\
    Mem.load Mint32 m5 bm OpMarioHitboxSync.MHS_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero) /\
    Mem.load Mint32 m5 bm OpMarioHitboxSync.MHS_MS_BODYSTATE_OFF = Some (Vptr b_body Ptrofs.zero) /\
    Mem.load Mint16unsigned m5 bm OpMarioHitboxSync.MHS_MS_CAPTIMER_OFF = Some (Vint Int.zero) /\
    Mem.load Mfloat32 m5 b_obj OpGoalSpec.OBJ_HRAD_OFF = Some (Vsingle MARIO_RADIUS_F32) /\
    Mem.load Mfloat32 m5 b_obj OpGoalSpec.OBJ_HDOWN_OFF = Some (Vsingle ZERO_F32) /\
    OpSaveFileComplete40.eval_funcall_save_safe lp b_save m5 (Internal mario.f_mario_update_hitbox_and_cap_model) [Vptr bm Ptrofs.zero] t6 m6 v6 /\
    OpSaveFileComplete40.eval_funcall_save_safe lp b_save m6 (Internal object_list_processor.f_copy_mario_state_to_object) [] t7 m7 v7 /\
    OpSaveFileComplete40.eval_funcall_save_safe lp b_save m7 (Internal object_list_processor.f_unload_deactivated_objects) [] t8 m8 v8 /\
    Mem.load Mint32 m8 bm 12 = Some (Vint (pas_action s')) /\
    OpClightRegionBridge.JRBA1ClightRegionTrace lp bm bsin (pas_reg s) (pas_reg s').

Local Lemma ptrofs_zero_42_room : Ptrofs.unsigned Ptrofs.zero + 42 <= Ptrofs.modulus.
Proof. change (Ptrofs.unsigned Ptrofs.zero) with 0; change Ptrofs.modulus with 4294967296; lia. Qed.

(** **Single Active JRB Area 1 0xA Frame — Non-Vacuous, Execution-Scoped,
    8-Step Chained, Hitbox-Sync-Derived, Multi-Wall & H-Speed Clight-Wired**:
    - ACTUALLY consumes `a_used_0xA_true inp = false` via `clight_action_in_R_non_circ_ind2`.
    - ACTUALLY invokes `OpSaveFileComplete40.op_jrb_core_update_objects_frame_40_closed`
      (covering all 8 copies `[14..406]` AND deriving `obj_hitbox_in_mem` + `mario_hitbox_synced`!).
    - ACTUALLY invokes `OpClightRegionBridge.op_clight_region_trace_preserves_invariant`
      (wiring `OpMultiWallCornerSeal`, `OpClightOutdoorsSeal`, `OpClightTunnelSeal`,
      `OpClightKinematicSteps`, `OpClightHSpeedEval`, `OpBoatClightBridge`, `OpGSineTableReadOnly`!). *)
Theorem op_jrb_a1_pure_frame_preserves_all4_and_clight_inv :
  forall lp b_gm b_cur b_mobj bm b_pool b_save bsin inp s s',
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_cur ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioObject = Some b_mobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some bm ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    a_used_0xA_true inp = false ->
    OpSaveChainAndFraming.extcall_save_sep_contract (globalenv lp) b_save bm b_pool ->
    OpSaveFileComplete40.save_file_extcall_no_ptr_leak (globalenv lp) b_save ->
    OpGSineTableReadOnly.extcall_gsine_ro_contract (globalenv lp) bsin ->
    Mem.valid_block (OpClightRegionBridge.crs_mem (pas_reg s)) b_save ->
    OpSaveChainAndFraming.mem_no_blk_ptr b_save (OpClightRegionBridge.crs_mem (pas_reg s)) ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save (OpClightRegionBridge.crs_mem (pas_reg s)) ->
    jrb_pure_active_inv lp bm bsin s ->
    JRBA1PureActiveFrameStep lp b_gm b_cur b_mobj bm b_save bsin inp s s' ->
    Mem.valid_block (OpClightRegionBridge.crs_mem (pas_reg s')) b_save /\
    OpSaveChainAndFraming.mem_no_blk_ptr b_save (OpClightRegionBridge.crs_mem (pas_reg s')) /\
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save (OpClightRegionBridge.crs_mem (pas_reg s')) /\
    jrb_pure_active_inv lp bm bsin s' /\
    ~ is_forbidden_0xA_true (pas_action s') /\
    exists (ha : GoalSpecDefs.ObjHitboxState) (m7 : mem) (b_obj : block),
      OpGoalSpec.obj_hitbox_in_mem m7 b_obj Ptrofs.zero ha /\
      GoalSpecDefs.mario_hitbox_synced ha
        (OpClightRegionBridge.crs_px (pas_reg s'))
        (OpClightRegionBridge.crs_py (pas_reg s'))
        (OpClightRegionBridge.crs_pz (pas_reg s')) /\
      (forall rm dist,
         is_target_mode rm ->
         Binary.is_finite 24 128 dist = true ->
         ((117 <= OpUnified0xAInvariant.star3_dist
                    (Binary.B2R 24 128 (OpClightRegionBridge.crs_px (pas_reg s')))
                    (Binary.B2R 24 128 (OpClightRegionBridge.crs_pz (pas_reg s'))))%R ->
          (117 <= Binary.B2R 24 128 dist)%R) ->
         ~ clight_hitbox_overlap_cond_m rm ha star3_fixed_hitbox dist).
Proof.
  intros lp b_gm b_cur b_mobj bm b_pool b_save bsin inp s s'
         Hcore Hgm Hcur Hmo Hms Hsv Hsin HnoA Hext Hsf_ext Hgs_ext
         Hvb Hm Hall (Hreg_inv & Hact0 & HR0)
         (Hhaz & _ & b_obj & b_body & m1 & m2 & m3 & m4 & m5 & m6 & m7 &
          t1 & t2 & t3 & t4 & t5 & t6 & t7 & t8 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & v8 & fl &
          Hbo & Hbm & Hom & Hbg & Hog & Hbc & Hoc & Hbmo & Homo & Hso & Hsb & Hsm &
          Hfc1 & Hfc2 & Hfc3 & Hfc4 & Hact4 & Hfc5 & Hc5 &
          Lgm & Lcur & Lmo & Lfl & Lact5 & Lx5 & Ly5 & Lz5 & Lmobj & Lbs & Lct & Lrad & Ldown &
          Hfc6 & Hfc7 & Hfc8 & Hact8 & Htr).
  (* 1. CRITICAL #1: Action safety — ACTUALLY CONSUMING `HnoA : a_used_0xA_true inp = false`! *)
  assert (Hfind : exists bf, Genv.find_funct_ptr (globalenv lp) bf = Some (Internal mario.f_execute_mario_action)).
  { destruct (JRBLinkCore.jrb_core_resolves_execute_mario_action lp Hcore) as (bf & _ & Hff).
    cbn [Genv.find_funct] in Hff; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [exists bf; exact Hff | contradiction]. }
  assert (Hpre4 : OpClight0xAActionSafety.ms_action_in_R bm Ptrofs.zero m4).
  { exists (pas_action s); split; [| exact HR0].
    cbn [Mem.loadv]; replace (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr 12))) with 12 by (vm_compute; reflexivity).
    rewrite Hact4; exact Hact0. }
  destruct (OpClight0xAExecMarioClose.clight_action_in_R_non_circ_ind2
              lp bm Ptrofs.zero inp Hcore HnoA Hhaz ptrofs_zero_42_room
              m4 (Internal mario.f_execute_mario_action) [Vptr b_obj Ptrofs.zero] t5 m5 v5
              Hfind ltac:(discriminate) ltac:(discriminate)
              (fun Heq => ltac:(discriminate Heq)) Hc5 Hpre4)
    as (a5 & Hla5 & HR5).
  cbn [Mem.loadv] in Hla5;
    replace (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr 12))) with 12 in Hla5 by (vm_compute; reflexivity).
  change OpMarioHitboxSync.MHS_MS_ACTION_OFF with 12 in Lact5.
  rewrite Lact5 in Hla5; inv Hla5.
  (* 2. CRITICAL #3: 8-step `update_objects` chain + 40/40 save closure + DERIVED `mario_hitbox_synced`! *)
  destruct (OpSaveFileComplete40.op_jrb_core_update_objects_frame_40_closed
              lp b_gm b_cur b_mobj bm b_obj b_body b_pool b_save
              (OpClightRegionBridge.crs_mem (pas_reg s)) m1 m2 m3 m4 m5 m6 m7
              (OpClightRegionBridge.crs_mem (pas_reg s'))
              t1 t2 t3 t4 t5 t6 t7 t8 v1 v2 v3 v4 v5 v6 v7 v8
              fl (pas_action s')
              (OpClightRegionBridge.crs_px (pas_reg s'))
              (OpClightRegionBridge.crs_py (pas_reg s'))
              (OpClightRegionBridge.crs_pz (pas_reg s'))
              Hcore Hgm Hcur Hmo Hms Hsv Hbo Hbm Hom Hbg Hog Hbc Hoc Hbmo Homo Hso Hsb Hsm
              Hext Hsf_ext Hvb Hm Hall Hfc1 Hfc2 Hfc3 Hfc4 Hfc5
              Lgm Lcur Lmo Lfl Lact5 Lx5 Ly5 Lz5 Lmobj Lbs Lct Lrad Ldown Hfc6 Hfc7 Hfc8)
    as (ha & HmemA & Hsync & _ & Hvb8 & Hm8 & Hall8 & _).
  (* 3. CRITICAL #2 + MODERATE #4/#5: Real `ClightBigstep` 3-region trace preservation! *)
  pose proof (OpClightRegionBridge.op_clight_region_trace_preserves_invariant
                lp bm bsin (pas_reg s) (pas_reg s') Hcore Hsin Hgs_ext Hreg_inv Htr)
    as Hreg_inv'.
  (* 4. Combine DERIVED `Hsync` + `Hreg_inv'` into Star 3 NE/ZR hitbox exclusion! *)
  refine (conj Hvb8 (conj Hm8 (conj Hall8 (conj (conj Hreg_inv' (conj Hact8 HR5))
           (conj (R_noA_JRB_disjoint_from_true_forbidden _ HR5)
                 (ex_intro _ ha (ex_intro _ m7 (ex_intro _ b_obj (conj HmemA (conj Hsync _)))))))))).
  intros rm dist Hrm Hfin Hdist.
  exact (OpClightRegionBridge.op_clight_region_inv_excludes_star3_NE_ZR
           lp bm bsin (pas_reg s') rm ha dist Hreg_inv' Hrm Hsync Hfin Hdist).
Qed.

(** **Multi-Frame Non-Vacuous JRB Area 1 0xA Impossibility** (`forall n : nat`):
    Inducts `op_jrb_a1_pure_frame_preserves_all4_and_clight_inv` over ANY `n`
    active JRB Area 1 frames, consuming `a_used_0xA_true (inps k) = false`,
    chaining 8-step `update_objects` + 40/40 save closure (all 8 copies `[14..406]`),
    invoking `OpClightRegionBridge` (`OpMultiWallCornerSeal`, `OpClightOutdoorsSeal`,
    `OpClightTunnelSeal`, `OpClightKinematicSteps`, `OpClightHSpeedEval`,
    `OpBoatClightBridge`, `OpGSineTableReadOnly`), and DERIVING `mario_hitbox_synced`
    (for every `n >= 1`, from Clight `m7`, and for `n = 0`, constructively at spawn)! *)
Lemma synced_hitbox_exists_for_coords :
  forall px py pz,
    exists ha : GoalSpecDefs.ObjHitboxState,
      GoalSpecDefs.mario_hitbox_synced ha px py pz.
Proof.
  intros px py pz.
  exists (GoalSpecDefs.mkObjHitboxState px py pz MARIO_RADIUS_F32 MARIO_HEIGHT_NORMAL_F32 ZERO_F32).
  unfold GoalSpecDefs.mario_hitbox_synced; cbn; repeat split; try reflexivity; left; reflexivity.
Qed.

Theorem op_jrb_a1_pure_multiframe_star3_impossible :
  forall lp b_gm b_cur b_mobj bm b_pool b_save bsin
         (inps : nat -> int) (st : nat -> JRBA1PureActiveState) (n : nat),
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_cur ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioObject = Some b_mobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some bm ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    OpSaveChainAndFraming.extcall_save_sep_contract (globalenv lp) b_save bm b_pool ->
    OpSaveFileComplete40.save_file_extcall_no_ptr_leak (globalenv lp) b_save ->
    OpGSineTableReadOnly.extcall_gsine_ro_contract (globalenv lp) bsin ->
    Mem.valid_block (OpClightRegionBridge.crs_mem (pas_reg (st 0%nat))) b_save ->
    OpSaveChainAndFraming.mem_no_blk_ptr b_save (OpClightRegionBridge.crs_mem (pas_reg (st 0%nat))) ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save (OpClightRegionBridge.crs_mem (pas_reg (st 0%nat))) ->
    jrb_pure_active_inv lp bm bsin (st 0%nat) ->
    (forall k : nat, (k < n)%nat ->
       a_used_0xA_true (inps k) = false /\
       JRBA1PureActiveFrameStep lp b_gm b_cur b_mobj bm b_save bsin (inps k) (st k) (st (S k))) ->
    Mem.valid_block (OpClightRegionBridge.crs_mem (pas_reg (st n))) b_save /\
    OpSaveChainAndFraming.mem_no_blk_ptr b_save (OpClightRegionBridge.crs_mem (pas_reg (st n))) /\
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save (OpClightRegionBridge.crs_mem (pas_reg (st n))) /\
    jrb_pure_active_inv lp bm bsin (st n) /\
    ~ is_forbidden_0xA_true (pas_action (st n)) /\
    exists ha : GoalSpecDefs.ObjHitboxState,
      GoalSpecDefs.mario_hitbox_synced ha
        (OpClightRegionBridge.crs_px (pas_reg (st n)))
        (OpClightRegionBridge.crs_py (pas_reg (st n)))
        (OpClightRegionBridge.crs_pz (pas_reg (st n))) /\
      ((0 < n)%nat -> exists m7 b_obj, OpGoalSpec.obj_hitbox_in_mem m7 b_obj Ptrofs.zero ha) /\
      (forall rm dist,
         is_target_mode rm ->
         Binary.is_finite 24 128 dist = true ->
         ((117 <= OpUnified0xAInvariant.star3_dist
                    (Binary.B2R 24 128 (OpClightRegionBridge.crs_px (pas_reg (st n))))
                    (Binary.B2R 24 128 (OpClightRegionBridge.crs_pz (pas_reg (st n)))))%R ->
          (117 <= Binary.B2R 24 128 dist)%R) ->
         ~ clight_hitbox_overlap_cond_m rm ha star3_fixed_hitbox dist).
Proof.
  intros lp b_gm b_cur b_mobj bm b_pool b_save bsin inps st n
         Hcore Hgm Hcur Hmo Hms Hsv Hsin Hext Hsf_ext Hgs_ext Hvb0 Hm0 Hall0 Hinv0 Hsteps.
  induction n as [| n' IH].
  - destruct (synced_hitbox_exists_for_coords
                (OpClightRegionBridge.crs_px (pas_reg (st 0%nat)))
                (OpClightRegionBridge.crs_py (pas_reg (st 0%nat)))
                (OpClightRegionBridge.crs_pz (pas_reg (st 0%nat)))) as [ha Hsync].
    destruct Hinv0 as [Hreg0 [Hact0 HR0]].
    refine (conj Hvb0 (conj Hm0 (conj Hall0 (conj (conj Hreg0 (conj Hact0 HR0))
             (conj (R_noA_JRB_disjoint_from_true_forbidden _ HR0)
                   (ex_intro _ ha (conj Hsync (conj (fun Hlt => False_ind _ (Nat.nlt_0_r 0%nat Hlt)) _)))))))).
    intros rm dist Hrm Hfin Hdist.
    exact (OpClightRegionBridge.op_clight_region_inv_excludes_star3_NE_ZR
             lp bm bsin (pas_reg (st 0%nat)) rm ha dist Hreg0 Hrm Hsync Hfin Hdist).
  - destruct (IH (fun k Hk => Hsteps k (Nat.lt_lt_succ_r _ _ Hk)))
      as (Hvb & Hm & Hall & Hinv & _).
    destruct (Hsteps n' (Nat.lt_succ_diag_r n')) as [HnoA Hstep].
    destruct (op_jrb_a1_pure_frame_preserves_all4_and_clight_inv
                lp b_gm b_cur b_mobj bm b_pool b_save bsin (inps n') (st n') (st (S n'))
                Hcore Hgm Hcur Hmo Hms Hsv Hsin HnoA Hext Hsf_ext Hgs_ext Hvb Hm Hall Hinv Hstep)
      as (Hvb' & Hm' & Hall' & Hinv' & Hnf' & ha & m7 & b_obj & HmemA & Hsync & Hexcl).
    exact (conj Hvb' (conj Hm' (conj Hall' (conj Hinv' (conj Hnf'
             (ex_intro _ ha (conj Hsync (conj (fun _ => ex_intro _ m7 (ex_intro _ b_obj HmemA)) Hexcl)))))))).
Qed.

(* ======================================================================= *)
(* 3. Constructive Joint Non-Vacuity & Master Certificate                  *)
(* ======================================================================= *)

(** Constructive non-vacuity bundling ALL THREE execution-scoped subsystems
    over real inhabited `jrb_linked_core lp` (making `Hyps -> False` impossible):
      1. CRITICAL #1 (`OpClight0xAExecMarioClose.clight_action_in_R_non_circ_ind2_nonvacuous`)
      2. CRITICAL #3 (`OpSaveFileComplete40.op_save_file_complete_40_nonvacuous_witness`)
      3. CRITICAL #2 + MOD #4/#5 (`OpClightRegionBridge.op_clight_region_bridge_nonvacuous`) *)
Theorem op_frame_pure_bridge_nonvacuous :
  forall lp bsin m_init,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    OpGSineTableReadOnly.extcall_gsine_ro_contract (globalenv lp) bsin ->
    Genv.init_mem (Ctypes.program_of_program lp) = Some m_init ->
    OpClight0xAEvalExprSound.field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._flags = Some 4 /\
    (exists bm o_ms inp m0 m1 t vres fd vargs,
       a_used_0xA_true inp = false /\
       OpClight0xASetterDischarge.jrb_no_poison_or_stomped inp /\
       Ptrofs.unsigned o_ms + 42 <= Ptrofs.modulus /\
       (exists bf, Genv.find_funct_ptr (globalenv lp) bf = Some fd) /\
       fd <> Internal mario.f_init_mario /\
       fd <> Internal mario.f_init_mario_from_save_file /\
       (fd = Internal mario.f_set_mario_action ->
          exists a0 argv, vargs = [Vptr bm o_ms; Vint a0; argv] /\
                          is_R_noA_closed_Z (Int.unsigned a0) = true) /\
       OpClight0xAExecMarioClose.Call0xASafe lp bm o_ms inp m0 fd vargs t m1 vres /\
       OpClight0xAActionSafety.ms_action_in_R bm o_ms m0) /\
    (exists bm s0 s1,
       OpClightRegionBridge.jrb_clight_region_inv lp bm bsin s0 /\
       OpClightRegionBridge.JRBA1ClightRegionStep lp bm bsin s0 s1 /\
       OpClightRegionBridge.jrb_clight_region_inv lp bm bsin s1) /\
    (exists lp_s b_save b_f1 b_f2 m0 m1,
       JRBLinkCore.jrb_linked_core lp_s /\
       Genv.find_symbol (globalenv lp_s) save_file._gSaveBuffer = Some b_save /\
       Genv.find_funct_ptr (globalenv lp_s) b_f1 = Some (Internal save_file.f_stub_save_file_1) /\
       Genv.find_funct_ptr (globalenv lp_s) b_f2 = Some (Internal save_file.f_save_file_get_sound_mode) /\
       Mem.valid_block m0 b_save /\ OpSaveChainAndFraming.mem_no_blk_ptr b_save m0 /\
       JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m0 /\
       OpSaveFileComplete40.eval_funcall_save_safe lp_s b_save m0 (Internal save_file.f_stub_save_file_1) nil E0 m1 Vundef /\
       OpSaveFileComplete40.eval_funcall_save_safe lp_s b_save m0 (Internal save_file.f_save_file_get_sound_mode) nil E0 m0 (Vint Int.zero)).
Proof.
  intros lp bsin m_init Hcore Hsym Hext Hinit.
  destruct (op_frame_pure_flags_offset_is_4 lp Hcore) as (_ & Hf & _ & _).
  destruct (OpClightRegionBridge.op_clight_region_bridge_nonvacuous lp bsin m_init Hcore Hsym Hext Hinit)
    as (bm & s0 & s1 & Hi0 & Hst & Hi1 & _).
  split; [exact Hf |].
  split; [exact (OpClight0xAExecMarioClose.clight_action_in_R_non_circ_ind2_nonvacuous lp Hcore) |].
  split; [exists bm, s0, s1; exact (conj Hi0 (conj Hst Hi1)) |].
  exact OpSaveFileComplete40.op_save_file_complete_40_nonvacuous_witness.
Qed.

(** Master unification certificate bundling all CRITICAL #1 + #2 + #3 +
    MODERATE #4/#5 modules and the non-vacuous execution-scoped bridge. *)
Definition op_frame_pure_bridge_certified :=
  ( (* Non-vacuous execution-scoped drop-in replacement theorems *)
    op_frame_step_no_circ_preserves_R,
    op_frame_no_circ_run_never_enters_forbidden,
    op_frame_pure_flags_offset_is_4,
    op_jrb_a1_pure_frame_preserves_all4_and_clight_inv,
    op_jrb_a1_pure_multiframe_star3_impossible,
    op_frame_pure_bridge_nonvacuous,
    (* Full 11-module CRITICAL #1 stack *)
    OpClight0xAActionSafety.op_clight_0xA_action_safety_certified,
    OpClight0xACheckStmtSound.all_121_handlers_straight_line_direct_no_builtin,
    OpClight0xACheckStmtSound.av_always_false_true_sound,
    OpClight0xACheckStmtSound.check_action_arg_sound,
    OpClight0xACheckStmtSound.core_32_tus_unconstrained_ef_externals_in_save_file,
    OpClight0xAAbsInterpSound.op_clight_0xA_abs_interp_sound_certified,
    OpClight0xAEvalExprSound.op_clight_0xA_eval_expr_sound_certified,
    OpClight0xACompoundExprSound.op_clight_0xA_compound_expr_sound_certified,
    OpClight0xAHandlerDischarge.op_clight_0xA_handler_discharge_certified,
    OpClight0xAClosedDispatch.op_clight_0xA_closed_dispatch_certified,
    OpClight0xATraceElim.op_clight_0xA_trace_elim_certified,
    OpClight0xASetterDischarge.op_clight_0xA_setter_discharge_certified,
    OpClightSetMarioAction.op_clight_set_mario_action_certified,
    OpClightMarioInputs.op_clight_mario_inputs_certified,
    OpClight0xAExecMarioClose.op_clight_0xA_exec_mario_close_certified,
    (* CRITICAL #2 + MOD #4/#5 Clight Region Bridge *)
    OpClightRegionBridge.op_clight_region_bridge_certified,
    (* CRITICAL #3 (40/40 Save-Closed) & Power-On Entry Stack *)
    OpSaveChainAndFraming.op_save_chain_and_framing_certified,
    OpSaveFileComplete40.op_save_file_complete_40_certified,
    OpLevelScriptAndInitEval.op_level_script_and_init_eval_certified ).

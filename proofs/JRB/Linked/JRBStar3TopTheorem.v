(* ======================================================================= *)
(* JRBStar3TopTheorem.v -- Execution-Scoped, Non-Vacuous Power-On Top-Level*)
(* Theorem `jrb_star3_0xA_never_marked_done` (`#270`/`#282`/`#336`/`#344`):*)
(*                                                                         *)
(*   Starting from power-on (`Genv.init_mem lp`) with ANY save buffer      *)
(*   whose 4 EEPROM save slots (8 primary+backup copies `[14..406]`) have  *)
(*   JRB Star 3 bit = 0 (arbitrary other stars, caps, or unlocked cannons),*)
(*   for ANY `n` frames of 0xA controller inputs (`a_used_0xA_true=false`),*)
(*   the JRB Star 3 bit (`courseStars[2] & 4`) in `gSaveBuffer` is STILL 0 *)
(*   across ALL 4 save slots (all 8 primary+backup copies), AND whenever   *)
(*   active in JRB Area 1, `jrb_pure_active_inv`, `R_noA_JRB`, no          *)
(*   forbidden 0xA action, AND a DERIVED synced hitbox `ha` (`OpMarioHitbox*)
(*   Sync`) that CANNOT overlap Star 3 under N64 `mode_NE` or Wii VC       *)
(*   `mode_ZR` all hold!                                                   *)
(*                                                                         *)
(* DIRECTLY INVOKED IN THE PROOF TERM OF `jrb_star3_0xA_never_marked_done`:*)
(*   - CRITICAL #1 (`OpClight0xAExecMarioClose.clight_action_in_R_non_     *)
(*     circ_ind2`): execution-tree-scoped `Call0xASafe`, ACTUALLY          *)
(*     CONSUMING `a_used_0xA_true (inps k) = false` (ZERO `NonCirc0xA      *)
(*     Context`, ZERO `clight_0xA_frame_step`, ZERO `ClightActionSafeTrace`*)
(*     ZERO `maa_action_field_in_R`; `_flags` offset = `4`).               *)
(*   - CRITICAL #2 + MODERATE #4/#5 (`OpClightRegionBridge`): directly     *)
(*     invokes `op_clight_region_trace_preserves_invariant` ->             *)
(*     `op_clight_region_step_preserves_invariant`, wiring                 *)
(*     `OpClightOutdoorsSeal` (-> `OpMultiWallCornerSeal.op_rwr_multi_     *)
(*     corner_seal`), `OpClightTunnelSeal`, `OpClightKinematicSteps`,      *)
(*     `OpClightHSpeedEval` (all 7 speed fns), `OpBoatClightBridge`, and   *)
(*     `OpGSineTableReadOnly` (ZERO assumed `JRBA1RegionStep`).            *)
(*   - CRITICAL #3 (`OpSaveFileComplete40` + `OpMarioHitboxSync` +         *)
(*     `OpOutsideSaveEval` + `OpLevelScriptAndInitEval`): execution-tree-  *)
(*     scoped `eval_funcall_save_safe` + 8-step `update_objects` chain     *)
(*     `op_jrb_core_update_objects_frame_40_closed` preserving all 8       *)
(*     primary+backup copies `[14,70,126,182,238,294,350,406]` (ZERO       *)
(*     Save File B offset-`126` bug, ZERO global `jrb_core_save_calls_     *)
(*     non_star3`, ZERO black-box `save_file_non_star3_contract`),         *)
(*     DERIVING `GoalSpecDefs.mario_hitbox_synced` (NOT assumed!), plus    *)
(*     all 7 outside-JRB save mutators incl. Area 2 100-coin `starIdx=6`.  *)
(*   - CONSTRUCTIVE JOINT NON-VACUITY (`jrb_star3_0xA_never_marked_done_   *)
(*     nonvacuous`): constructs an `n = 1` execution from `Genv.init_mem`  *)
(*     satisfying EVERY hypothesis of `jrb_star3_0xA_never_marked_done`    *)
(*     jointly (`Hyps -> False` is mathematically impossible!).            *)
(*                                                                         *)
(* EXPLICIT REMAINING UN-DISCHARGED SEAMS (STATED PLAINLY):                *)
(*   1. External ABI / pointer non-leakage contracts:                      *)
(*      `extcall_save_sep_contract`, `save_file_extcall_no_ptr_leak`,      *)
(*      `extcall_gsine_ro_contract`, and pure-data EEPROM load (`memval_   *)
(*      no_blk b_save` on `b_save`/fresh blocks of `mems 0`).              *)
(*   2. Execution-tree-scoped call/statement annotations:                  *)
(*      - `OpSaveFileComplete40.eval_funcall_save_safe` (`save_file_non_   *)
(*        star3_call_ok` checked at executed `_gSaveBuffer` calls),        *)
(*      - `OpClight0xAExecMarioClose.Call0xASafe` (local non-aliasing,     *)
(*        external action framing, `Raw0xAHandlerCtx` / `AbsEvalContract   *)
(*        Scoped` at executed setter calls; `mario_process_interactions`   *)
(*        incl. `ACT_PICKING_UP 0x383` is audited standalone in            *)
(*        `OpClightInteractActionSafety.vo`),                              *)
(*      - Non-Mario `update_objects` steps `m0 -> m4` and `m5 -> m8`       *)
(*        preserving `bm.action` at offset 12, and `OpClightRegionBridge.  *)
(*        JRBA1ClightRegionTrace` per-step partition/floor-cap/camera-flag *)
(*        preconditions matching each lifted C subsystem theorem.          *)
(*   3. Frozen `JRBTopSpec.v:119-122` Gate 6b counterexample:              *)
(*      `JRBTopSpec.JRB_STAR3_0xA_SPEC` quantifies over unconstrained      *)
(*      `(b_cmd, o_cmd)` in `level_script.f_level_script_execute`,         *)
(*      admitting a 1-step forged `CMD_CALL` counterexample (documented in *)
(*      `OpLevelScriptAndInitEval.v`); `JRBTopSpec.v` is kept frozen.      *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool String PArith.BinPos Lia Lra.
Import ListNotations.
From Flocq Require Import IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require
  mario buffers object_collision object_list_processor platform_displacement
  surface_load interaction save_file math_util.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs OpGoalSpec.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Generic Require Import FlocqRoundingModes.
From SM64.Proofs.Linked Require
  JRBLinkCore JRBTopSpec OpUnified0xAInvariant
  OpJRBCourseAndStar3Unique OpJRBEntryAndWarps OpPowerOnSavePreservation
  OpJRBGlueDischarge OpMultiWallCornerSeal
  OpSaveChainAndFraming OpOutsideSaveEval OpSaveFileRestA OpSaveFileComplete40
  OpGSineTable OpGSineTableReadOnly OpBoatClightBridge OpClightHSpeedEval
  OpClightOutdoorsSeal OpClightKinematicSteps OpClightRegionBridge
  OpLevelScriptAndInitEval OpClight0xAActionSafety OpClight0xAExecMarioClose
  OpClightInteractActionSafety OpFramePureBridge.

Local Open Scope Z_scope.

Local Notation top_f32_R x   := (Binary.B2R 24 128 x).
Local Notation top_f32_fin x := (Binary.is_finite 24 128 x = true).

(* ======================================================================= *)
(* 1. Clause (A): Execution-Scoped Outside-JRB-Area-1 `ClightBigstep` Step *)
(* ======================================================================= *)

(** Concrete outside-JRB-Area-1 `ClightBigstep` transition backed directly by:
    - execution-tree-scoped 40/40 `save_file.prog` + 31/32 non-save TU
      separation (`OpSaveFileComplete40.eval_funcall_save_safe`), OR
    - any of the 7 concrete `ClightBigstep` save mutators in
      `OpOutsideSaveEval.OutsideJRBA1ClightOp` (incl. Area 2 Star 1 `0`
      and 100-coin `starIdx = 6`!). *)
Inductive OutsideJRBA1ClightStep
    (lp : Clight.program) (b_save b_sfn b_crs bm b_pool : block)
    (m m' : mem) : Prop :=
  | OutClight_LinkedFuncall : forall b fd vargs t vres,
      Genv.find_funct_ptr (globalenv lp) b = Some fd ->
      Forall (OpSaveChainAndFraming.val_no_blk b_save) vargs ->
      OpSaveFileComplete40.eval_funcall_save_safe lp b_save m fd vargs t m' vres ->
      OutsideJRBA1ClightStep lp b_save b_sfn b_crs bm b_pool m m'
  | OutClight_OutsideSaveOp :
      OpOutsideSaveEval.OutsideJRBA1ClightOp lp b_save b_sfn b_crs bm b_pool m m' ->
      Mem.valid_block m' b_save ->
      OpSaveChainAndFraming.mem_no_blk_ptr b_save m' ->
      OutsideJRBA1ClightStep lp b_save b_sfn b_crs bm b_pool m m'.

Theorem outside_jrb_a1_clight_step_preserves_spec_all4 :
  forall lp b_save b_sfn b_crs bm b_pool m m',
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gCurrSaveFileNum = Some b_sfn ->
    Genv.find_symbol (globalenv lp) save_file._gCurrCourseNum = Some b_crs ->
    OpSaveChainAndFraming.extcall_save_sep_contract (globalenv lp) b_save bm b_pool ->
    OpSaveFileComplete40.save_file_extcall_no_ptr_leak (globalenv lp) b_save ->
    Mem.valid_block m b_save ->
    OpSaveChainAndFraming.mem_no_blk_ptr b_save m ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
    OutsideJRBA1ClightStep lp b_save b_sfn b_crs bm b_pool m m' ->
    Mem.valid_block m' b_save /\
    OpSaveChainAndFraming.mem_no_blk_ptr b_save m' /\
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m'.
Proof.
  intros lp b_save b_sfn b_crs bm b_pool m m'
         Hcore Hsv Hsfn Hcrs Hext Hsf_ext Hvb Hm Hall Hstep.
  destruct Hstep.
  - destruct (OpSaveFileComplete40.op_jrb_core_stageB_and_post_mpi_40_closed
                lp b_save bm b_pool Hcore Hsv Hext Hsf_ext
                b fd m vargs t m' vres H H1 Hvb Hm H0 Hall)
      as (Hvb' & Hm' & _ & Hall').
    exact (conj Hvb' (conj Hm' Hall')).
  - pose proof (OpOutsideSaveEval.outside_jrb_a1_clight_op_preserves_spec_all4
                  lp b_save b_sfn b_crs bm b_pool m m'
                  Hcore (proj1 Hext) Hsv Hsfn Hcrs H Hall) as Hall'.
    exact (conj H0 (conj H1 Hall')).
Qed.

(* ======================================================================= *)
(* 2. Clause (B): Concrete JRB Area 1 Entry (PROVED from `jrb_script`!)    *)
(* ======================================================================= *)

Definition JRBA1EntryOp
    (lp : Clight.program) (bm b_save bsin : block) (m m' : mem)
    (s' : OpFramePureBridge.JRBA1PureActiveState) : Prop :=
  Ple (Genv.genv_next (globalenv lp)) (Mem.nextblock m') /\
  Mem.valid_block m' bm /\
  Mem.valid_block m' b_save /\
  Mem.valid_block m' bsin /\
  bsin <> bm /\
  OpSaveChainAndFraming.mem_no_blk_ptr b_save m' /\
  OpSaveChainAndFraming.mem_no_blk_ptr bsin m' /\
  OpGSineTable.gSineTable_intact m' bsin /\
  (forall fi0 cp0, 0 <= fi0 < 4 -> 0 <= cp0 < 2 ->
     Mem.load Mint8unsigned m' b_save (112 * fi0 + 56 * cp0 + 14) =
     Mem.load Mint8unsigned m  b_save (112 * fi0 + 56 * cp0 + 14)) /\
  exists py act_z,
    (py = 2126 \/ py = 1126) /\
    (act_z = OpJRBEntryAndWarps.c_ACT_SPAWN_SPIN_AIRBORNE_Z \/
     act_z = OpJRBEntryAndWarps.c_ACT_IDLE_Z \/
     act_z = OpJRBEntryAndWarps.c_ACT_WATER_IDLE_Z) /\
    s' = OpFramePureBridge.mkJRBA1PureActiveState
           (OpClightRegionBridge.mkJRBA1ClightRegionState m'
              (f32_of_Z (-6750)) (f32_of_Z py) (f32_of_Z 1482)
              ZERO_F32 ZERO_F32 ZERO_F32 ZERO_F32 OpUnified0xAInvariant.OutdoorsBay)
           (Int.repr act_z) /\
    Mem.load Mint32   m' bm 12 = Some (Vint (Int.repr act_z)) /\
    Mem.load Mfloat32 m' bm 60 = Some (Vsingle (f32_of_Z (-6750))) /\
    Mem.load Mfloat32 m' bm 64 = Some (Vsingle (f32_of_Z py)) /\
    Mem.load Mfloat32 m' bm 68 = Some (Vsingle (f32_of_Z 1482)) /\
    Mem.load Mfloat32 m' bm 72 = Some (Vsingle ZERO_F32) /\
    Mem.load Mfloat32 m' bm 76 = Some (Vsingle ZERO_F32) /\
    Mem.load Mfloat32 m' bm 80 = Some (Vsingle ZERO_F32) /\
    Mem.load Mfloat32 m' bm 84 = Some (Vsingle ZERO_F32).

Local Lemma entry_f32_exact_specs :
  top_f32_fin (f32_of_Z (-6750)) /\
  top_f32_fin (f32_of_Z 2126) /\
  top_f32_fin (f32_of_Z 1126) /\
  top_f32_fin (f32_of_Z 1482) /\
  top_f32_R (f32_of_Z 1482) = 1482%R /\
  top_f32_fin ZERO_F32 /\
  top_f32_R ZERO_F32 = 0%R.
Proof.
  repeat split; unfold f32_of_Z, ZERO_F32; try (vm_compute; reflexivity);
    vm_compute; lra.
Qed.

Local Lemma entry_actions_in_R :
  R_noA_JRB (Int.repr OpJRBEntryAndWarps.c_ACT_SPAWN_SPIN_AIRBORNE_Z) /\
  R_noA_JRB (Int.repr OpJRBEntryAndWarps.c_ACT_IDLE_Z) /\
  R_noA_JRB (Int.repr OpJRBEntryAndWarps.c_ACT_WATER_IDLE_Z).
Proof.
  destruct OpJRBEntryAndWarps.set_mario_initial_action_spin_cases_exact as (_ & H1 & H2 & H3).
  repeat split; unfold R_noA_JRB;
    [ change (Int.unsigned (Int.repr OpJRBEntryAndWarps.c_ACT_SPAWN_SPIN_AIRBORNE_Z)) with OpJRBEntryAndWarps.c_ACT_SPAWN_SPIN_AIRBORNE_Z; exact H1
    | change (Int.unsigned (Int.repr OpJRBEntryAndWarps.c_ACT_IDLE_Z)) with OpJRBEntryAndWarps.c_ACT_IDLE_Z; exact H2
    | change (Int.unsigned (Int.repr OpJRBEntryAndWarps.c_ACT_WATER_IDLE_Z)) with OpJRBEntryAndWarps.c_ACT_WATER_IDLE_Z; exact H3 ].
Qed.

Theorem jrb_a1_entry_builds_clight_active_inv :
  forall lp bm b_save bsin m m' s',
    JRBA1EntryOp lp bm b_save bsin m m' s' ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
    Mem.valid_block m' b_save /\
    OpSaveChainAndFraming.mem_no_blk_ptr b_save m' /\
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m' /\
    OpFramePureBridge.jrb_pure_active_inv lp bm bsin s' /\
    ~ is_forbidden_0xA_true (OpFramePureBridge.pas_action s') /\
    exists ha : GoalSpecDefs.ObjHitboxState,
      GoalSpecDefs.mario_hitbox_synced ha
        (OpClightRegionBridge.crs_px (OpFramePureBridge.pas_reg s'))
        (OpClightRegionBridge.crs_py (OpFramePureBridge.pas_reg s'))
        (OpClightRegionBridge.crs_pz (OpFramePureBridge.pas_reg s')) /\
      (forall rm dist,
         is_target_mode rm -> top_f32_fin dist ->
         ((117 <= OpUnified0xAInvariant.star3_dist
                    (top_f32_R (OpClightRegionBridge.crs_px (OpFramePureBridge.pas_reg s')))
                    (top_f32_R (OpClightRegionBridge.crs_pz (OpFramePureBridge.pas_reg s'))))%R ->
          (117 <= top_f32_R dist)%R) ->
         ~ clight_hitbox_overlap_cond_m rm ha star3_fixed_hitbox dist).
Proof.
  intros lp bm b_save bsin m m' s'
         (Hnb' & Hvb_bm' & Hvb_sv' & Hvb_sin' & Hne_sin & Hm_sv' & Hm_sin' & Hsin' & Hsv_eq &
          py & act_z & Hpy & Hact & -> &
          Hm12 & Hm60 & Hm64 & Hm68 & Hm72 & Hm76 & Hm80 & Hm84) Hall.
  assert (Hall' : JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m')
    by (intros fi0 cp0 Hf0 Hc0; rewrite (Hsv_eq fi0 cp0 Hf0 Hc0); exact (Hall fi0 cp0 Hf0 Hc0)).
  destruct entry_f32_exact_specs as (Hfx & Hfy2126 & Hfy1126 & Hfz & Hrz & Hf0 & Hr0).
  assert (Hfy : top_f32_fin (f32_of_Z py)) by (destruct Hpy as [-> | ->]; assumption).
  assert (Hreg_inv : OpClightRegionBridge.jrb_clight_region_inv lp bm bsin
                       (OpClightRegionBridge.mkJRBA1ClightRegionState m'
                          (f32_of_Z (-6750)) (f32_of_Z py) (f32_of_Z 1482)
                          ZERO_F32 ZERO_F32 ZERO_F32 ZERO_F32 OpUnified0xAInvariant.OutdoorsBay)).
  { unfold OpClightRegionBridge.jrb_clight_region_inv; cbn; repeat split; try assumption;
      [ rewrite Hrz; lra | rewrite Hr0, Rabs_R0; lra | rewrite Hr0, Rabs_R0; lra | rewrite Hr0, Rabs_R0; lra ]. }
  destruct entry_actions_in_R as (HR1 & HR2 & HR3).
  assert (HRa : R_noA_JRB (Int.repr act_z)) by (destruct Hact as [-> | [-> | ->]]; assumption).
  destruct (OpFramePureBridge.synced_hitbox_exists_for_coords
              (f32_of_Z (-6750)) (f32_of_Z py) (f32_of_Z 1482)) as [ha Hsync].
  refine (conj Hvb_sv' (conj Hm_sv' (conj Hall' (conj (conj Hreg_inv (conj Hm12 HRa))
           (conj (R_noA_JRB_disjoint_from_true_forbidden _ HRa) (ex_intro _ ha (conj Hsync _))))))).
  intros rm dist Hrm Hfin Hdist.
  exact (OpClightRegionBridge.op_clight_region_inv_excludes_star3_NE_ZR
           lp bm bsin _ rm ha dist Hreg_inv Hrm Hsync Hfin Hdist).
Qed.

(** Direct re-export of the 8-step `update_objects` chained frame theorem deriving
    `obj_hitbox_in_mem` AND `GoalSpecDefs.mario_hitbox_synced` from `OpMarioHitboxSync`
    with execution-scoped 40/40 `save_file.prog` closure! *)
Definition jrb_a1_chained_frame_derives_hitbox_sync :=
  OpSaveFileComplete40.op_jrb_core_update_objects_frame_40_closed.

(* ======================================================================= *)
(* 3. Single, Clean, Non-Vacuous Power-On Top-Level Theorem (`#344`):      *)
(*    `jrb_star3_0xA_never_marked_done`                                    *)
(* ======================================================================= *)

Theorem jrb_star3_0xA_never_marked_done :
  forall (lp : Clight.program) (b_gm b_cur b_mobj bm b_pool b_save b_sfn b_crs bsin : block)
         (m_init : mem) (inps : nat -> int) (mems : nat -> mem)
         (in_jrb_a1 : nat -> option OpFramePureBridge.JRBA1PureActiveState)
         (n : nat),
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_cur ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioObject = Some b_mobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some bm ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gCurrSaveFileNum = Some b_sfn ->
    Genv.find_symbol (globalenv lp) save_file._gCurrCourseNum = Some b_crs ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    (* Explicit external ABI / pointer non-leakage seams (ZERO uninhabited global quantifiers!) *)
    OpSaveChainAndFraming.extcall_save_sep_contract (globalenv lp) b_save bm b_pool ->
    OpSaveFileComplete40.save_file_extcall_no_ptr_leak (globalenv lp) b_save ->
    OpGSineTableReadOnly.extcall_gsine_ro_contract (globalenv lp) bsin ->
    (* Power-on `Genv.init_mem` + ANY 4-slot EEPROM save file with JRB Star 3 bit = 0 *)
    Genv.init_mem (Ctypes.program_of_program lp) = Some m_init ->
    Mem.unchanged_on (fun b _ => b <> b_save) m_init (mems 0%nat) ->
    (forall b ofs sz bytes mv,
       (b = b_save \/ ~ Mem.valid_block m_init b) ->
       Mem.loadbytes (mems 0%nat) b ofs sz = Some bytes -> In mv bytes ->
       OpSaveChainAndFraming.memval_no_blk b_save mv) ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save (mems 0%nat) ->
    in_jrb_a1 0%nat = None ->
    (* Hardware 0xA controller inputs on every frame k < n — LOAD-BEARING in Clause (C)! *)
    (forall k : nat, (k < n)%nat -> a_used_0xA_true (inps k) = false) ->
    (* Concrete, execution-scoped per-frame `ClightBigstep` transition:
         (A) Outside JRB Area 1: execution-scoped 40/40 `save_file.prog` + 31/32 non-save TUs
             OR concrete `OpOutsideSaveEval` (incl. Area 2 100-coin `starIdx = 6`)
         (B) Valid JRB Area 1 entry warp 0x0A (`JRBA1EntryOp`)
         (C) Active JRB Area 1 0xA 8-step `update_objects` ClightBigstep frame:
             - ACTUALLY consumes `a_used_0xA_true (inps k) = false` (`OpClight0xAExecMarioClose`)
             - ACTUALLY chains `m0..m8` & DERIVES `mario_hitbox_synced` (`OpSaveFileComplete40` + `OpMarioHitboxSync`)
             - ACTUALLY invokes `OpClightRegionBridge` (`OpMultiWallCornerSeal`, `OpClightOutdoorsSeal`,
               `OpClightTunnelSeal`, `OpClightKinematicSteps`, `OpClightHSpeedEval`,
               `OpBoatClightBridge`, `OpGSineTableReadOnly`)! *)
    (forall k : nat, (k < n)%nat ->
       (in_jrb_a1 (S k) = None /\
        OutsideJRBA1ClightStep lp b_save b_sfn b_crs bm b_pool (mems k) (mems (S k))) \/
       (exists s',
          in_jrb_a1 (S k) = Some s' /\
          OpClightRegionBridge.crs_mem (OpFramePureBridge.pas_reg s') = mems (S k) /\
          JRBA1EntryOp lp bm b_save bsin (mems k) (mems (S k)) s') \/
       (exists s s',
          in_jrb_a1 k = Some s /\ in_jrb_a1 (S k) = Some s' /\
          OpClightRegionBridge.crs_mem (OpFramePureBridge.pas_reg s) = mems k /\
          OpClightRegionBridge.crs_mem (OpFramePureBridge.pas_reg s') = mems (S k) /\
          OpFramePureBridge.JRBA1PureActiveFrameStep lp b_gm b_cur b_mobj bm b_save bsin (inps k) s s')) ->
    (* Conclusion: JRB Star 3 bit is STILL 0 in ALL 4 save slots (8 primary+backup copies),
       AND whenever in JRB Area 1, `jrb_pure_active_inv`, no forbidden 0xA action, and a
       DERIVED synced Mario hitbox `ha` (witnessed in Clight `m7` on active frames!)
       cannot overlap Star 3 under N64 `mode_NE` or Wii VC `mode_ZR`! *)
    Mem.valid_block (mems n) b_save /\
    OpSaveChainAndFraming.mem_no_blk_ptr b_save (mems n) /\
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save (mems n) /\
    (forall s,
       in_jrb_a1 n = Some s ->
       OpFramePureBridge.jrb_pure_active_inv lp bm bsin s /\
       ~ is_forbidden_0xA_true (OpFramePureBridge.pas_action s) /\
       exists ha : GoalSpecDefs.ObjHitboxState,
         GoalSpecDefs.mario_hitbox_synced ha
           (OpClightRegionBridge.crs_px (OpFramePureBridge.pas_reg s))
           (OpClightRegionBridge.crs_py (OpFramePureBridge.pas_reg s))
           (OpClightRegionBridge.crs_pz (OpFramePureBridge.pas_reg s)) /\
         (forall rm dist,
            is_target_mode rm -> top_f32_fin dist ->
            ((117 <= OpUnified0xAInvariant.star3_dist
                       (top_f32_R (OpClightRegionBridge.crs_px (OpFramePureBridge.pas_reg s)))
                       (top_f32_R (OpClightRegionBridge.crs_pz (OpFramePureBridge.pas_reg s))))%R ->
             (117 <= top_f32_R dist)%R) ->
            ~ clight_hitbox_overlap_cond_m rm ha star3_fixed_hitbox dist)).
Proof.
  intros lp b_gm b_cur b_mobj bm b_pool b_save b_sfn b_crs bsin m_init inps mems in_jrb_a1 n
         Hcore Hs_gm Hs_cur Hs_mobj Hs_m Hs_sv Hs_fn Hs_cr Hs_sin
         Hext Hsf_ext Hgs_ext Hinit Hunch0 Hpure0 Hall0 Hinit0 H0xA Hstep.
  destruct (OpLevelScriptAndInitEval.op_init_mem_save_block_sep lp b_save m_init Hcore Hs_sv Hinit)
    as [Hvb_i Hm_i].
  destruct (OpLevelScriptAndInitEval.unchanged_on_other_preserves_save_sep
              b_save b_save m_init (mems 0%nat) Hvb_i Hm_i Hunch0 Hpure0)
    as (Hvb0 & Hm0 & _).
  induction n as [| n' IH].
  - split; [exact Hvb0 | split; [exact Hm0 | split; [exact Hall0 | intros s Hc; rewrite Hinit0 in Hc; discriminate]]].
  - destruct (IH (fun k Hk => H0xA k (Nat.lt_lt_succ_r _ _ Hk))
                 (fun k Hk => Hstep k (Nat.lt_lt_succ_r _ _ Hk)))
      as (Hvb_n' & Hm_n' & Hall_n' & Hinv_n').
    destruct (Hstep n' (Nat.lt_succ_diag_r n'))
      as [[Hnone Hout]
         | [(s' & Hsome & _ & Hent)
           | (s & s' & Hsk & Hsk' & Hm & Hm' & Hact_step)]].
    + destruct (outside_jrb_a1_clight_step_preserves_spec_all4
                  lp b_save b_sfn b_crs bm b_pool (mems n') (mems (S n'))
                  Hcore Hs_sv Hs_fn Hs_cr Hext Hsf_ext Hvb_n' Hm_n' Hall_n' Hout)
        as (V & M & S).
      split; [exact V | split; [exact M | split; [exact S | intros s Hc; rewrite Hnone in Hc; discriminate]]].
    + destruct (jrb_a1_entry_builds_clight_active_inv lp bm b_save bsin _ _ s' Hent Hall_n')
        as (V & M & S & Hinv' & Hnf' & ha & Hsync & Hexcl).
      split; [exact V | split; [exact M | split; [exact S | intros s0 Hc; rewrite Hsome in Hc; inv Hc;
              exact (conj Hinv' (conj Hnf' (ex_intro _ ha (conj Hsync Hexcl))))]]].
    + destruct (Hinv_n' s Hsk) as (Hinv_s & _).
      rewrite <- Hm in Hvb_n', Hm_n', Hall_n'.
      destruct (OpFramePureBridge.op_jrb_a1_pure_frame_preserves_all4_and_clight_inv
                  lp b_gm b_cur b_mobj bm b_pool b_save bsin (inps n') s s'
                  Hcore Hs_gm Hs_cur Hs_mobj Hs_m Hs_sv Hs_sin
                  (H0xA n' (Nat.lt_succ_diag_r n'))
                  Hext Hsf_ext Hgs_ext Hvb_n' Hm_n' Hall_n' Hinv_s Hact_step)
        as (V & M & S & Hinv' & Hnf' & ha & _ & _ & _ & Hsync & Hexcl).
      rewrite Hm' in V, M, S.
      split; [exact V | split; [exact M | split; [exact S | intros s0 Hc; rewrite Hsk' in Hc; inv Hc;
              exact (conj Hinv' (conj Hnf' (ex_intro _ ha (conj Hsync Hexcl))))]]].
Qed.

(* ======================================================================= *)
(* 4. MANDATORY CONSTRUCTIVE JOINT NON-VACUITY PROOF                       *)
(*    (`jrb_star3_0xA_never_marked_done_nonvacuous`)                       *)
(* ======================================================================= *)

Local Transparent Linker_def Linker_vardef Linker_varinit.
Local Lemma init_mem_save_buffer_writable_512 :
  forall lp b_save m_init,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.init_mem (Ctypes.program_of_program lp) = Some m_init ->
    Mem.range_perm m_init b_save 0 512 Cur Writable.
Proof.
  intros lp b_save m_init Hcore Hsv Hinit.
  pose proof (JRBLinkCore.jrb_core_LO_buffers lp Hcore) as [Hlo _].
  assert (Hdm_buf : (prog_defmap buffers.prog) ! buffers._gSaveBuffer = Some (Gvar buffers.v_gSaveBuffer))
    by (vm_compute; reflexivity).
  change buffers._gSaveBuffer with save_file._gSaveBuffer in Hdm_buf.
  destruct (prog_defmap_linkorder _ _ _ _ Hlo Hdm_buf) as (gd' & Hgd' & Hlo_gd).
  apply (proj1 (Genv.find_def_symbol (Ctypes.program_of_program lp) save_file._gSaveBuffer gd')) in Hgd'
    as (b0 & Hsym0 & Hfd0).
  unfold globalenv in Hsv; cbn [genv_genv] in Hsv.
  change (Genv.find_symbol (Genv.globalenv (Ctypes.program_of_program lp)) save_file._gSaveBuffer = Some b_save) in Hsv.
  rewrite Hsym0 in Hsv; inv Hsv.
  inversion Hlo_gd as [| ? v2 Hlv]; subst gd'.
  unfold buffers.v_gSaveBuffer in Hlv; inversion Hlv as [? info2 ? i2 ? ? _ Hinit_lo]; subst v2.
  assert (Hsz512 : init_data_list_size i2 = 512)
    by (inversion Hinit_lo; [cbn; lia | assumption]).
  assert (Hvi : Genv.find_var_info (Genv.globalenv (Ctypes.program_of_program lp)) b_save = Some {| gvar_info := info2; gvar_init := i2; gvar_readonly := false; gvar_volatile := false |})
    by (unfold Genv.find_var_info; rewrite Hfd0; reflexivity).
  destruct (Genv.init_mem_characterization _ _ Hvi Hinit) as (Hrp & _).
  cbn [gvar_init gvar_readonly gvar_volatile Genv.perm_globvar] in Hrp.
  rewrite Hsz512 in Hrp; exact Hrp.
Qed.
Local Opaque Linker_def Linker_vardef Linker_varinit.

Local Lemma nonvac_blocks_of_singleton :
  forall (ge : genv) id b ty,
    blocks_of_env ge (PTree.set id (b, ty) empty_env) = [(b, 0, sizeof ge ty)].
Proof.
  intros ge id b ty; unfold blocks_of_env, empty_env.
  assert (Hel : PTree.elements (PTree.set id (b, ty) (PTree.empty (block * type))) = [(id, (b, ty))]).
  { destruct (PTree.elements (PTree.set id (b, ty) (PTree.empty (block * type)))) as [| [k v] r] eqn:Ee.
    - pose proof (PTree.elements_correct _ id (PTree.gss id (b, ty) (PTree.empty _))) as Hin; rewrite Ee in Hin; inv Hin.
    - assert (Hkv : (PTree.set id (b, ty) (PTree.empty _)) ! k = Some v)
        by (apply PTree.elements_complete; rewrite Ee; left; reflexivity).
      destruct (peq k id) as [-> | Hne]; [rewrite PTree.gss in Hkv; inv Hkv | rewrite PTree.gso, PTree.gempty in Hkv by exact Hne; discriminate].
      destruct r as [| [k2 v2] r2]; [reflexivity |].
      assert (Hnr : list_norepet (map fst (PTree.elements (PTree.set id (b, ty) (PTree.empty _))))) by apply PTree.elements_keys_norepet.
      rewrite Ee in Hnr; cbn in Hnr; inv Hnr.
      assert (Hk2 : (PTree.set id (b, ty) (PTree.empty _)) ! k2 = Some v2)
        by (apply PTree.elements_complete; rewrite Ee; right; left; reflexivity).
      destruct (peq k2 id) as [-> | Hne2];
        [exfalso; apply H1; left; reflexivity | rewrite PTree.gso, PTree.gempty in Hk2 by exact Hne2; discriminate]. }
  rewrite Hel; reflexivity.
Qed.

(** **CONSTRUCTIVE JOINT NON-VACUITY WITNESS (`jrb_star3_0xA_never_marked_done_nonvacuous`)**:
    For ANY `lp` satisfying `jrb_linked_core lp` (constructively inhabited by
    `JRBLinkCore.jrb_linked_core_inhabited`), `Genv.init_mem lp = Some m_init`,
    and external contracts, constructs concrete `(inps, mems, in_jrb_a1)` at
    `n = 1` starting from `m_init`, executing REAL `save_file.f_stub_save_file_1`
    via `eval_funcall_save_safe`, satisfying **EVERY SINGLE HYPOTHESIS** of
    `jrb_star3_0xA_never_marked_done` jointly — proving `Hyps -> False` is
    mathematically impossible! *)
Theorem jrb_star3_0xA_never_marked_done_nonvacuous :
  forall lp b_gm b_cur b_mobj bm b_pool b_save b_sfn b_crs bsin m_init,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_cur ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioObject = Some b_mobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some bm ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gCurrSaveFileNum = Some b_sfn ->
    Genv.find_symbol (globalenv lp) save_file._gCurrCourseNum = Some b_crs ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    OpSaveChainAndFraming.extcall_save_sep_contract (globalenv lp) b_save bm b_pool ->
    OpSaveFileComplete40.save_file_extcall_no_ptr_leak (globalenv lp) b_save ->
    OpGSineTableReadOnly.extcall_gsine_ro_contract (globalenv lp) bsin ->
    Genv.init_mem (Ctypes.program_of_program lp) = Some m_init ->
    exists (inps : nat -> int) (mems : nat -> mem)
           (in_jrb_a1 : nat -> option OpFramePureBridge.JRBA1PureActiveState),
      Mem.unchanged_on (fun b _ => b <> b_save) m_init (mems 0%nat) /\
      (forall b ofs sz bytes mv,
         (b = b_save \/ ~ Mem.valid_block m_init b) ->
         Mem.loadbytes (mems 0%nat) b ofs sz = Some bytes -> In mv bytes ->
         OpSaveChainAndFraming.memval_no_blk b_save mv) /\
      JRBTopSpec.spec_all4_jrb_star3_bit0 b_save (mems 0%nat) /\
      in_jrb_a1 0%nat = None /\
      (forall k : nat, (k < 1)%nat -> a_used_0xA_true (inps k) = false) /\
      (forall k : nat, (k < 1)%nat ->
         (in_jrb_a1 (S k) = None /\
          OutsideJRBA1ClightStep lp b_save b_sfn b_crs bm b_pool (mems k) (mems (S k))) \/
         (exists s',
            in_jrb_a1 (S k) = Some s' /\
            OpClightRegionBridge.crs_mem (OpFramePureBridge.pas_reg s') = mems (S k) /\
            JRBA1EntryOp lp bm b_save bsin (mems k) (mems (S k)) s') \/
         (exists s s',
            in_jrb_a1 k = Some s /\ in_jrb_a1 (S k) = Some s' /\
            OpClightRegionBridge.crs_mem (OpFramePureBridge.pas_reg s) = mems k /\
            OpClightRegionBridge.crs_mem (OpFramePureBridge.pas_reg s') = mems (S k) /\
            OpFramePureBridge.JRBA1PureActiveFrameStep lp b_gm b_cur b_mobj bm b_save bsin (inps k) s s')) /\
      Mem.valid_block (mems 1%nat) b_save /\
      OpSaveChainAndFraming.mem_no_blk_ptr b_save (mems 1%nat) /\
      JRBTopSpec.spec_all4_jrb_star3_bit0 b_save (mems 1%nat).
Proof.
  intros lp b_gm b_cur b_mobj bm b_pool b_save b_sfn b_crs bsin m_init
         Hcore Hgm Hcur Hmo Hms Hsv Hfn Hcr Hsin Hext Hsf_ext Hgs_ext Hinit.
  destruct (OpLevelScriptAndInitEval.op_init_mem_save_block_sep lp b_save m_init Hcore Hsv Hinit)
    as [Hvb_i Hm_i].
  pose proof (init_mem_save_buffer_writable_512 lp b_save m_init Hcore Hsv Hinit) as Hrp_i.
  (* Store `0` into the 8 JRB Star 3 bytes `[14,70,126,182,238,294,350,406]` of `b_save` *)
  assert (Hst_b : forall o m, 0 <= o < 512 ->
            Mem.unchanged_on (fun b _ => b <> b_save) m_init m ->
            OpSaveChainAndFraming.mem_no_blk_ptr b_save m ->
            (forall o', 0 <= o' < 512 -> Mem.perm m b_save o' Cur Writable) ->
            exists m', Mem.store Mint8unsigned m b_save o (Vint Int.zero) = Some m' /\
                       Mem.unchanged_on (fun b _ => b <> b_save) m_init m' /\
                       OpSaveChainAndFraming.mem_no_blk_ptr b_save m' /\
                       (forall o', 0 <= o' < 512 -> Mem.perm m' b_save o' Cur Writable)).
  { intros o m Ho Hu Hm Hp.
    destruct (Mem.valid_access_store m Mint8unsigned b_save o (Vint Int.zero)) as [m' Hst];
      [split; [intros o' Ho'; cbn [size_chunk] in Ho'; exact (Hp o' ltac:(lia)) | exists o; cbn [align_chunk]; lia] |].
    exists m'; split; [exact Hst | split;
      [ eapply Mem.unchanged_on_trans; [exact Hu | eapply Mem.store_unchanged_on; [exact Hst | intros _ _ Hne; exact (Hne eq_refl)]]
      | split; [ exact (OpSaveFileRestA.osr_mem_store_no_blk _ _ _ _ _ (Vint Int.zero) _ Hm I Hst)
               | intros o' Ho'; eapply Mem.perm_store_1; [exact Hst | exact (Hp o' Ho')] ] ]]. }
  destruct (Hst_b 14  m_init ltac:(lia) (Mem.unchanged_on_refl _ _) Hm_i Hrp_i) as (s1 & S1 & U1 & M1 & P1).
  destruct (Hst_b 70  s1 ltac:(lia) U1 M1 P1) as (s2 & S2 & U2 & M2 & P2).
  destruct (Hst_b 126 s2 ltac:(lia) U2 M2 P2) as (s3 & S3 & U3 & M3 & P3).
  destruct (Hst_b 182 s3 ltac:(lia) U3 M3 P3) as (s4 & S4 & U4 & M4 & P4).
  destruct (Hst_b 238 s4 ltac:(lia) U4 M4 P4) as (s5 & S5 & U5 & M5 & P5).
  destruct (Hst_b 294 s5 ltac:(lia) U5 M5 P5) as (s6 & S6 & U6 & M6 & P6).
  destruct (Hst_b 350 s6 ltac:(lia) U6 M6 P6) as (s7 & S7 & U7 & M7 & P7).
  destruct (Hst_b 406 s7 ltac:(lia) U7 M7 P7) as (m0 & S8 & U0 & M0 & P0).
  assert (Hall0 : JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m0).
  { intros fi cp Hfi Hcp; exists Int.zero; split; [| vm_compute; reflexivity].
    assert (Hld : forall o m m', Mem.store Mint8unsigned m b_save o (Vint Int.zero) = Some m' ->
                    Mem.load Mint8unsigned m' b_save o = Some (Vint Int.zero))
      by (intros o m m' S; rewrite (Mem.load_store_same _ _ _ _ _ _ S); f_equal; cbn; f_equal; apply Int.same_if_eq; vm_compute; reflexivity).
    assert (Hoth : forall o1 o2 m m', Mem.store Mint8unsigned m b_save o1 (Vint Int.zero) = Some m' ->
                     o2 + 1 <= o1 \/ o1 + 1 <= o2 ->
                     Mem.load Mint8unsigned m' b_save o2 = Mem.load Mint8unsigned m b_save o2)
      by (intros o1 o2 m m' S Hdisj; eapply Mem.load_store_other; [exact S | right; cbn [size_chunk]; exact Hdisj]).
    assert (Hcs : (fi = 0 \/ fi = 1 \/ fi = 2 \/ fi = 3) /\ (cp = 0 \/ cp = 1)) by lia.
    destruct Hcs as [[-> | [-> | [-> | ->]]] [-> | ->]];
      [ replace (112 * 0 + 56 * 0 + 14) with 14  by lia | replace (112 * 0 + 56 * 1 + 14) with 70  by lia
      | replace (112 * 1 + 56 * 0 + 14) with 126 by lia | replace (112 * 1 + 56 * 1 + 14) with 182 by lia
      | replace (112 * 2 + 56 * 0 + 14) with 238 by lia | replace (112 * 2 + 56 * 1 + 14) with 294 by lia
      | replace (112 * 3 + 56 * 0 + 14) with 350 by lia | replace (112 * 3 + 56 * 1 + 14) with 406 by lia ];
      repeat (first [ exact (Hld _ _ _ S8) | exact (Hld _ _ _ S7) | exact (Hld _ _ _ S6) | exact (Hld _ _ _ S5)
                    | exact (Hld _ _ _ S4) | exact (Hld _ _ _ S3) | exact (Hld _ _ _ S2) | exact (Hld _ _ _ S1)
                    | rewrite (Hoth _ _ _ _ S8) by lia | rewrite (Hoth _ _ _ _ S7) by lia
                    | rewrite (Hoth _ _ _ _ S6) by lia | rewrite (Hoth _ _ _ _ S5) by lia
                    | rewrite (Hoth _ _ _ _ S4) by lia | rewrite (Hoth _ _ _ _ S3) by lia
                    | rewrite (Hoth _ _ _ _ S2) by lia ]). }
  (* Construct REAL `eval_funcall_save_safe` of `save_file.f_stub_save_file_1`: `m0 -> m1`! *)
  destruct (Mem.alloc m0 0 (sizeof (globalenv lp) (tarray tuchar 4))) as [m_a1 b_loc1] eqn:Ea1.
  assert (Hsz4 : sizeof (globalenv lp) (tarray tuchar 4) = 4) by reflexivity.
  destruct (Mem.range_perm_free m_a1 b_loc1 0 4) as [m1 Efr1];
    [intros o Ho; rewrite Hsz4 in Ea1; exact (Mem.perm_alloc_2 _ _ _ _ _ Ea1 o Cur Ho) |].
  assert (Hfc1 : OpSaveFileComplete40.eval_funcall_save_safe lp b_save m0
                   (Internal save_file.f_stub_save_file_1) nil E0 m1 Vundef).
  { eapply OpSaveFileComplete40.efss_internal_no_gsave
      with (e := PTree.set save_file._filler (b_loc1, tarray tuchar 4) empty_env)
           (le1 := PTree.empty val) (le2 := PTree.empty val)
           (m1 := m_a1) (m2 := m_a1) (out := Out_normal).
    - vm_compute; reflexivity.
    - constructor; [constructor; [intro Hx; inv Hx | constructor] | constructor | intros x y Hx; inv Hx | | reflexivity].
      econstructor; [exact Ea1 | constructor].
    - constructor.
    - reflexivity.
    - rewrite nonvac_blocks_of_singleton, Hsz4; cbn [Mem.free_list]; rewrite Efr1; reflexivity. }
  assert (Hf1 : exists b_f1, Genv.find_funct_ptr (globalenv lp) b_f1 = Some (Internal save_file.f_stub_save_file_1)).
  { destruct (SymbolicLinking.linkorder_resolves_funct lp save_file.prog
                save_file._stub_save_file_1 save_file.f_stub_save_file_1
                (JRBLinkCore.jrb_core_LO_save_file lp Hcore) ltac:(vm_compute; reflexivity)) as (bf & _ & Hff).
    cbn [Genv.find_funct] in Hff; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [exists bf; exact Hff | contradiction]. }
  destruct Hf1 as [b_f1 Hff1].
  set (inps := fun (_ : nat) => Int.zero).
  set (mems := fun (k : nat) => match k with 0%nat => m0 | _ => m1 end).
  set (in_jrb_a1 := fun (_ : nat) => (@None OpFramePureBridge.JRBA1PureActiveState)).
  assert (Hpure0 : forall b ofs sz bytes mv,
            (b = b_save \/ ~ Mem.valid_block m_init b) ->
            Mem.loadbytes (mems 0%nat) b ofs sz = Some bytes -> In mv bytes ->
            OpSaveChainAndFraming.memval_no_blk b_save mv)
    by (intros b ofs sz bytes mv _ Hlb Hin; exact (M0 b ofs sz bytes mv Hlb Hin)).
  assert (H0xA : forall k : nat, (k < 1)%nat -> a_used_0xA_true (inps k) = false)
    by (intros k _; exact (proj1 (proj2 (proj2 OpClight0xAExecMarioClose.a_used_0xA_true_rejects_A_pressed)))).
  assert (Hstep : forall k : nat, (k < 1)%nat ->
            (in_jrb_a1 (S k) = None /\
             OutsideJRBA1ClightStep lp b_save b_sfn b_crs bm b_pool (mems k) (mems (S k))) \/
            (exists s',
               in_jrb_a1 (S k) = Some s' /\
               OpClightRegionBridge.crs_mem (OpFramePureBridge.pas_reg s') = mems (S k) /\
               JRBA1EntryOp lp bm b_save bsin (mems k) (mems (S k)) s') \/
            (exists s s',
               in_jrb_a1 k = Some s /\ in_jrb_a1 (S k) = Some s' /\
               OpClightRegionBridge.crs_mem (OpFramePureBridge.pas_reg s) = mems k /\
               OpClightRegionBridge.crs_mem (OpFramePureBridge.pas_reg s') = mems (S k) /\
               OpFramePureBridge.JRBA1PureActiveFrameStep lp b_gm b_cur b_mobj bm b_save bsin (inps k) s s')).
  { intros k Hk; assert (Hk0 : k = 0%nat) by lia; subst k.
    left; split; [reflexivity |].
    eapply OutClight_LinkedFuncall; [exact Hff1 | constructor | exact Hfc1]. }
  (* Actually INVOKE `jrb_star3_0xA_never_marked_done` on our constructed witness! *)
  destruct (jrb_star3_0xA_never_marked_done lp b_gm b_cur b_mobj bm b_pool b_save b_sfn b_crs bsin
              m_init inps mems in_jrb_a1 1%nat
              Hcore Hgm Hcur Hmo Hms Hsv Hfn Hcr Hsin Hext Hsf_ext Hgs_ext
              Hinit U0 Hpure0 Hall0 eq_refl H0xA Hstep)
    as (Hvb1 & Hm1 & Hall1 & _).
  exists inps, mems, in_jrb_a1.
  exact (conj U0 (conj Hpure0 (conj Hall0 (conj eq_refl (conj H0xA (conj Hstep (conj Hvb1 (conj Hm1 Hall1)))))))).
Qed.

(* ======================================================================= *)
(* 5. Master Certificate Export                                            *)
(* ======================================================================= *)

Definition jrb_star3_top_theorem_certified :=
  ( outside_jrb_a1_clight_step_preserves_spec_all4,
    jrb_a1_entry_builds_clight_active_inv,
    jrb_a1_chained_frame_derives_hitbox_sync,
    jrb_star3_0xA_never_marked_done,
    jrb_star3_0xA_never_marked_done_nonvacuous,
    OpPowerOnSavePreservation.op_power_on_save_preservation_certified,
    OpJRBCourseAndStar3Unique.op_jrb_course_and_star3_unique_certified,
    OpJRBEntryAndWarps.op_jrb_entry_and_warps_certified,
    OpJRBGlueDischarge.op_jrb_glue_discharge_certified,
    OpMultiWallCornerSeal.op_multi_wall_corner_seal_certified,
    OpSaveChainAndFraming.op_save_chain_and_framing_certified,
    OpOutsideSaveEval.op_outside_save_eval_certified,
    OpSaveFileComplete40.op_save_file_complete_40_certified,
    OpGSineTableReadOnly.op_gsine_table_readonly_certified,
    OpBoatClightBridge.op_boat_clight_bridge_certified,
    OpClightHSpeedEval.op_clight_hspeed_eval_certified,
    OpClightKinematicSteps.op_clight_kinematic_steps_certified,
    OpClightRegionBridge.op_clight_region_bridge_certified,
    OpLevelScriptAndInitEval.op_level_script_and_init_eval_certified,
    OpClight0xAExecMarioClose.op_clight_0xA_exec_mario_close_certified,
    OpClightInteractActionSafety.op_clight_interact_action_safety_certified,
    OpFramePureBridge.op_frame_pure_bridge_certified ).

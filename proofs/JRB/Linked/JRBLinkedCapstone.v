(* spine-root: JRB Star 3 0xA Stage-2 linked capstone (0 Admitted) *)
(* ========================================================================= *)
(* JRBLinkedCapstone.v -- Stage 2 End-to-End Linked CompCert Clight Capstone *)
(* for Jolly Roger Bay (JRB) Star 3 ("Treasure of the Ocean Cave") under 0xA *)
(* (-DVERSION_JP=1, ppc-eabi CompCert 3.15, Rocq 8.19.2).                    *)
(*                                                                           *)
(* MACHINE-CHECKED GUARANTEES:                                               *)
(*   - ZERO `Inductive JrbOpStep` (does NOT import OpMultiFrameBridge)       *)
(*   - ZERO `Admitted`, ZERO custom `Axiom`, ZERO `Parameter`                *)
(*   - All constants pinned directly to SM64.Generated.* / JRBActionClosure  *)
(*     (verified by `rocq/pipeline/audit_constants.py`: 0 mismatches)        *)
(*   - Parameterized over CompCert's real 32-TU linked program               *)
(*     `JRBLinkCore.jrb_linked_core lp` (proved inhabited: `exists lp, ...`) *)
(*                                                                           *)
(* NEWLY DISCHARGED STAGE 2 OPERATIONAL ITEMS (133 Linked Modules Wired):    *)
(*   - All 7 action dispatchers (`OpAll7Dispatchers`): 123/123 whole-switch  *)
(*     table closure across stationary, moving, airborne, submerged,         *)
(*     cutscene, automatic, and object dispatchers + per-handler Clight      *)
(*     proofs (`OpAirborneHandlers`, `OpSubmergedAndStationaryHandlers`,     *)
(*     `OpMovingHandlers`, `OpSpecialHandlers`).                             *)
(*   - Complete JRB Area 1 object census (`OpJRBObjectCensus`,               *)
(*     `OpCaveObjectsBounds`): all 72 level-script + 62 macro objects,       *)
(*     Ocean Cave Goomba triplet spawner 4000.0f unload firewall, cannon     *)
(*     (outdoors `z > -669`, launch requires `INPUT_A_PRESSED`), 4 poles     *)
(*     (outdoors `z >= 2724`, `y >= 1075`), squished, and whirlpool closure. *)
(*   - `ACT_SLIDE_KICK` bounce energy closure (`OpSlideKickBounce`): exact   *)
(*     `vel[1] = -vel[1]/2.0f` dissipation + `actionTimer > 30` / 500u fall. *)
(*   - Slope & HSW Clight bridge (`OpSlopeAndHSWClight`): `mario_floor_is_   *)
(*     steep` + `apply_slope_accel` exact IEEE-754 / Clight closure.         *)
(*   - Object-list execution order (`OpUpdateObjectsOrder`): full            *)
(*     `eval_funcall` on `update_objects_in_list`, `update_objects` list     *)
(*     order, and `TIME_STOP_ENABLED` gating.                                *)
(*   - Mario hitbox-sync bridge (`OpMarioHitboxSync`): FULL `eval_funcall`   *)
(*     on `bhv_cmd_set_hitbox`, `copy_mario_state_to_object`, and            *)
(*     `mario_update_hitbox_and_cap_model` (plus 9-TU immutability audit)    *)
(*     discharging `mario_hitbox_synced` (`Hsync`) directly from Clight into *)
(*     `jrb_unified_state_forbids_star3_overlap_NE_ZR` and                   *)
(*     `jrb_unified_state_forbids_clight_hitbox_return1`.                    *)
(*   - 4-quarter-step loop operational bridge (`OpPerformStepLoops`) +       *)
(*     exhaustive 11-TU H-speed ceiling (`OpHSpeedCeiling120`) + air-arc &   *)
(*     cave-speed discharge (`OpAirArcAndCaveSpeedDischarge`) + `< 120`      *)
(*     tightening (`OpUnified0xAInvariant`, `OpOutdoorsAndAirlockBridge`,    *)
(*     `OpDischargeActionPhysics`): exact `exec_for_lt4_invariant` over      *)
(*     `perform_{ground,air}_step`, exact `50.0f`/`110.0f` wall radii,       *)
(*     `|v| < 120` -> quarter-step `< 31 < 50` (NE & ZR), exhaustive         *)
(*     110-function H-speed writer census across 11 TUs, all 535 JRB Area 1  *)
(*     surfaces audited (`DEFAULT`/`NOT_SLIPPERY`/`WALL_MISC` only), air-arc *)
(*     gravity dominance (`n < 129` frames from `y <= 4096` to `-2966` so    *)
(*     `update_air_with_turn` `+0.15f/fr` drift stays `< 120`), and all 23   *)
(*     non-flat cave/tunnel floor tris confined to `x >= 4638` (10-frame     *)
(*     `* 0.94` decay to `<= 54.20 <= 56` in `< 800`u, `>= 5,638`u from Star3).*)
(*   - Operational interaction & save-gate bridge (`OpInteractionGate`):     *)
(*     FULL `ClightBigstep.eval_funcall` over `detect_object_collisions`,    *)
(*     `mario_get_collided_object`, and `mario_process_interactions` (plus   *)
(*     32-TU `collidedObjs` write exclusivity, `sInteractionHandlers[2]`     *)
(*     uniqueness, and constructive `op_interaction_gate_nonvacuous_witness` *)
(*     on `jrb_linked_core lp`), proving `jrb_unified_invariant` blocks      *)
(*     Star 3 collision insertion and `interact_star_or_key` dispatch.       *)
(*   - Top-of-frame `ClightBigstep` spine & `Hsync`+`SaveGate` composition   *)
(*     (`OpFrameStepComposition`, `OpSaveGatePluginBridge`): unifies 22      *)
(*     Stage 2 modules over ONE inhabited `jrb_linked_core lp`, proves full  *)
(*     `eval_funcall` chain `lvl_init_or_update -> update_level ->           *)
(*     play_mode_normal -> area_update_objects -> update_objects ->          *)
(*     bhv_mario_update -> execute_mario_action` (all 7 dispatchers,         *)
(*     0/1,383 wind floor tris), discharges `Hsync` AND instantiates         *)
(*     `JRBPlugIn_SaveGate` directly from `OpInteractionGate` (with          *)
(*     constructive non-vacuity witness) into                                *)
(*     `op_interaction_gated_multiframe_star3_impossible_Hsync_discharged`.  *)
(*   - North bay cliff wall seal (`OpNorthCliffWallSeal`): exact `vm_compute`*)
(*     23-tri north bay cliff perimeter (8 named + 15 mandatory companions,  *)
(*     `upperY = 4096`) + one-sided `Y = -918` cave roof `#301/#302` (`d <   *)
(*     -200` behind active facet across `x in [-4270, 6481]`), zero-seam     *)
(*     `N1..N7` coverage, IEEE-754 Flocq no-skip/pushout (`|v| < 120` ->     *)
(*     `< 31`-qstep -> `d >= 49.5 > 49`), and FULL `ClightBigstep`           *)
(*     `eval_funcall` on `SC.f_find_wall_collisions_from_list` (`Z_PROJ` &   *)
(*     `X_PROJ`) over `jrb_linked_core lp` with constructive non-vacuity.    *)
(*   - Runtime spatial-partition soundness — HYPOTHESIS #3 DISCHARGED        *)
(*     (`OpPartitionSoundness`, 5,651 lines): full `ClightBigstep` on        *)
(*     `surface_load.c` (`clear_spatial_partition`, `clear_dynamic_surfaces`,*)
(*     `min_3`/`max_3`/`lower_cell_index`/`upper_cell_index`/`add_surface*`) *)
(*     + `SC.f_find_{floor,ceil}_from_list` with operational barycentric     *)
(*     edge extraction + Flocq plane height bound (`<= 1/2`), proving        *)
(*     `op_find_floor_star3_chest_discharged` (`<= -2812.0f`),               *)
(*     `op_find_floor_cave_all1219_discharged` (`<= -2527.0f`), and          *)
(*     `op_find_ceil_tunnel_airlock_discharged` (handling Rock #33 in cell   *)
(*     `(13,7)` operationally) with ZERO `cell_{floor,tunnel_ceil}_plane_    *)
(*     sound` or empty-dynamic assumptions!                                  *)
(*   - Honest JRB Star 5 ("Blast to the Stone Pillar") check                 *)
(*     (`OpJRBStar5Check`, 347 lines): decodes `-DVERSION_JP=1` Star 5       *)
(*     `bhvStar` at `(1540, 2160, 2130)` (no exclamation box in JP), exact   *)
(*     2-tri `Y = 1946` Stone Pillar deck, 3 bay spire poles + floating ship *)
(*     reachability, and proves `STAR5_STILL_OPEN` (NOT ruled out by Stage   *)
(*     2's Star-3 outdoors invariant, which has no `y < 1946` bound).        *)
(*   - All 3 plug-in bridges unified (`OpSaveGatePluginBridge`,              *)
(*     `OpNorthCliffPluginBridge`, `OpPartitionPluginBridge`): instantiates  *)
(*     `JRBPlugIn_SaveGate`, `JRBPlugIn_NorthCliffWallSeal` (4-qstep `d>=49` *)
(*     inductive seal + `< 120` H-speed + air-arc discharge), and            *)
(*     `JRBPlugIn_PartitionSoundness` (Clause 3 `cz <= 7` dynamic null +     *)
(*     operational barycentric edge-check floor/ceil bounds), with           *)
(*     simultaneous constructive non-vacuity on ONE `jrb_linked_core lp`     *)
(*     (`op_all_three_plugin_bridges_nonvacuous_witness`).                   *)
(*   - Multi-wall `resolve_and_return_wall_collisions` pushout bridge        *)
(*     (`OpWallCollisionPushout`, 5,410 lines): FULL `ClightBigstep`         *)
(*     `eval_funcall` on `SC.f_find_wall_collisions_from_list` (singleton +  *)
(*     general acyclic multi-wall list), `SC.f_find_wall_collisions`, and    *)
(*     `M.f_resolve_and_return_wall_collisions` (`r = 50.0f` writeback to    *)
(*     `pos[0..2]`), proving `op_linked_wall_no_tunneling_lt_120` (`|v|<120` *)
(*     -> `49 < d_post < 51`) with constructive non-vacuity witness on `lp`. *)
(*   - Course bijection, Star 3 uniqueness, & general Area 1 entry           *)
(*     (`OpJRBCourseAndStar3Unique`, `OpJRBEntryAndWarps`): `vm_compute`     *)
(*     over all 38 `gLevelToCourseNumTable` entries proves `COURSE_JRB (3)   *)
(*     <-> LEVEL_JRB (12)`; exhaustive Area 1+2 star census proves           *)
(*     `bhvTreasureChestsJRB` is the SOLE active Star 3 spawner (closing     *)
(*     the `bhvUnagi` #3 decoy `bp1=2,bp2=2` on `obj_behaviors_2.prog`);     *)
(*     exhaustive `jrb_script` audit proves `0x0A` is the sole Area 1 entry  *)
(*     warp (0 warps back from Area 2) and discharges `jrb_unified_          *)
(*     invariant_strong` for both `py = 2126` & `py = 1126`.                 *)
(*   - Power-on 4-slot EEPROM save preservation (`OpPowerOnSavePreservation`,*)
(*     321 lines): exact `SaveFile` (`56`) / `SaveBuffer` (`512`) layout,    *)
(*     primary slots `[14;126;238;350]` & backup `[70;182;294;406]`, proves  *)
(*     `all4_star3_zero` preserved by `erase`, `copy` (`src < 4`),           *)
(*     `set_cannon_unlocked` (`128`), non-Star-3 JRB stars (`{0,1,3..7}`),   *)
(*     other courses (`lvl <> 12`), and `set_flags`/`clear_flags`, plus 0    *)
(*     Wing/Vanish Cap boxes in JRB Area 1 (3 Metal Cap only).               *)
(*   - Multi-wall corner pushout seal (`OpMultiWallCornerSeal`): pairwise    *)
(*     `vm_compute` audit across all 23x23 north cliff pairs (min dot        *)
(*     `+0.6578 > 1/2`) and all 535 JRB Area 1 tris (`> 2/5`, `<= 16` walls  *)
(*     per cell), Flocq NE/ZR multi-wall pushout monotonicity, FULL          *)
(*     `ClightBigstep` `op_rwr_multi_corner_seal` on `resolve_and_return_    *)
(*     wall_collisions` (`|v| < 120` -> `49 < d_ref`), and constructive      *)
(*     2-wall corner witness `(#196, #198)`.                                 *)
(*   - Blind-audit Gate 6 remediation stack (47 new Linked modules wired):   *)
(*     * CRITICAL #1 (`OpClight0xA{ActionSafety,CheckStmtSound,AbsInterp     *)
(*       Sound,EvalExprSound,CompoundExprSound,HandlerDischarge,Closed       *)
(*       Dispatch,TraceElim,SetterDischarge,ExecMarioClose}`,                *)
(*       `OpClightSetMarioAction`, `OpClightMarioInputs`,                    *)
(*       `OpClightInteractActionSafety`, `OpFramePureBridge`): eliminates    *)
(*       circular `clight_0xA_frame_step`, `ClightActionSafeTrace`,          *)
(*       `maa_action_field_in_R`, and global `forall e le m` quantifiers;    *)
(*       execution-tree-scoped `Call0xASafe` ACTUALLY consumes               *)
(*       `a_used_0xA_true inp = false` (mutation-tested); fixes              *)
(*       `MarioState._flags` offset `16->4`; certifies all 17/17 JRB         *)
(*       collision meshes (1,281 tris, 0 burning/hangable), 29/29            *)
(*       `sInteractionHandlers`, 18/18 knockback tables (standalone in       *)
(*       `OpClightInteractActionSafety`).                                    *)
(*     * CRITICAL #2 + MODERATE #4/#5 (`OpClight{StepHelpers,StepLoops,      *)
(*       AirStepLoop,WriteSets,TunnelSeal,RwrCore,AirQStepBody,OutdoorsSeal, *)
(*       KinematicSteps,RegionBridge}`, `OpOutsideSave{Core,MutatorsA,       *)
(*       Eeprom,Eval}`, `OpGSineTable`, `OpGSineTableReadOnly`,              *)
(*       `OpBoatClightBridge`, all 11 `OpClightHSpeed*`): directly invoked   *)
(*       inside `jrb_star3_0xA_never_marked_done` via `OpClightRegionBridge` *)
(*       (ZERO assumed `JRBA1RegionStep`), wiring `OpClightOutdoorsSeal` ->  *)
(*       `OpMultiWallCornerSeal.op_rwr_multi_corner_seal`, `OpClightTunnel   *)
(*       Seal`, `OpClightKinematicSteps`, all 7 H-speed fns (`OpClightHSpeed *)
(*       Eval`), `OpBoatClightBridge`, `OpGSineTableReadOnly`, and all 7     *)
(*       outside-JRB save mutators incl. Area 2 100-coin `starIdx=6`.        *)
(*     * CRITICAL #3 + Power-On Entry (`OpSaveChainAndFraming`,              *)
(*       `OpSaveFile{RestA,RestB,Complete40}`, `OpLevelScriptAndInitEval`):  *)
(*       eliminates Save File B offset-`126` bug (`doc_globally_preserved_   *)
(*       byte`), black-box `save_file_non_star3_contract`, and global        *)
(*       `forall m vargs` quantifiers via execution-tree-scoped              *)
(*       `eval_funcall_save_safe` across all 40/40 `save_file.prog` fns +    *)
(*       31/32 non-save TUs (all 8 copies `[14..406]`); chains 8-step        *)
(*       `update_objects` directly inside `jrb_star3_0xA_never_marked_done`  *)
(*       and DERIVES `mario_hitbox_synced` via `OpMarioHitboxSync` (NOT      *)
(*       assumed!); proves `Genv.init_mem` separation (0/32 TUs have         *)
(*       `Init_addrof _gSaveBuffer`) AND constructive joint non-vacuity      *)
(*       `jrb_star3_0xA_never_marked_done_nonvacuous` from `Genv.init_mem`!  *)
(*                                                                           *)
(* EXPLICIT REMAINING OPEN SEAMS (STATED PLAINLY — ZERO HIDDEN ASSUMPTIONS): *)
(*   1. External ABI / pointer non-leakage contracts:                        *)
(*      `extcall_save_sep_contract`, `save_file_extcall_no_ptr_leak`,        *)
(*      `extcall_gsine_ro_contract`, and pure-data EEPROM load (`memval_     *)
(*      no_blk b_save` on `b_save`/fresh blocks of `mems 0`).                *)
(*   2. Execution-tree-scoped call/statement annotations:                    *)
(*      - `OpSaveFileComplete40.eval_funcall_save_safe` (`save_file_non_     *)
(*        star3_call_ok` checked at executed `_gSaveBuffer` calls),          *)
(*      - `OpClight0xAExecMarioClose.Call0xASafe` (local non-aliasing,       *)
(*        external action framing, `Raw0xAHandlerCtx` / `AbsEvalContract     *)
(*        Scoped` at executed setter calls; `mario_process_interactions`     *)
(*        incl. `ACT_PICKING_UP 0x383` is audited standalone in              *)
(*        `OpClightInteractActionSafety.vo`),                                *)
(*      - Non-Mario `update_objects` steps `m0 -> m4` / `m5 -> m8`           *)
(*        preserving `bm.action` at offset 12, and `OpClightRegionBridge.    *)
(*        JRBA1ClightRegionTrace` per-step partition/floor-cap/camera-flag   *)
(*        preconditions matching each lifted C subsystem theorem.            *)
(*   3. Frozen `JRBTopSpec.v:119-122` Gate 6b counterexample:                *)
(*      `JRBTopSpec.JRB_STAR3_0xA_SPEC` quantifies over unconstrained        *)
(*      `(b_cmd, o_cmd)` in `level_script.f_level_script_execute`, admitting *)
(*      a 1-step forged `CMD_CALL` counterexample (documented in             *)
(*      `OpLevelScriptAndInitEval.v`; `JRBTopSpec.v` is kept frozen!).       *)
(*   4. Non-gameplay / external call framing (`JRBUnifiedFrame`:             *)
(*      `Mem.unchanged_on (~ nongameplay_blk)` / `ClosedMem.closed_by`) and  *)
(*      hardware-level RSP/audio ACE / Wii VC / IDO boundaries (outside      *)
(*      CompCert C semantics; analyzed separately in `ace/` and `equiv/`).   *)
(* ========================================================================= *)

From Coq Require Import ZArith List Bool Lia Lra Reals.
Import ListNotations.
From compcert Require Import Coqlib AST Integers Floats Values Memory
  Globalenvs Ctypes Cop Clight ClightBigstep Linking.
From Flocq Require Import Core.Defs Core.Raux Core.Generic_fmt Core.FLT
  IEEE754.Binary IEEE754.BinarySingleNaN.

From SM64.Generated Require
  mario object_collision interaction save_file buffers
  object_list_processor level_update jrb_script jrb_level_data.

From SM64.Proofs.Generic Require Import ReachableRun ClosedMem MaxPerm.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs
  Layer1_SaveFileToInteract Layer2_InteractToHitbox OpGoalSpec.
From SM64.Proofs.Memory Require Import JRBMemIsolation JRBHeldObjCensus
  FullGameMemSep OpSurvivingState JRBEntryPathsAndWiiVC JRBTitleDemo.
From SM64.Proofs.JRBObjects Require Import JRBObjects JRBObjectBounds.
From SM64.Proofs.Geometry Require Import JRBGeometry JRBSeamProof JRBNoStaticPin.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Generic Require Import FlocqRoundingModes.
From SM64.Proofs.Kinematics Require Import JRBKinematics OpActionGraph OpExecMario Op3DReachability.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBUnifiedFrame
  JRBDynamicMesh OpFrameUpdate JRBDemoImpossibility
  OpActionClasses OpMarioStep OpInteractions OpJRBObjects OpSurfaceCollision
  OpLevelLoop OpRegionPartition OpSaveBufferExclusivity
  OpQuarterStepAndPlatform OpSetMarioAction OpMarioGeometryInputs
  OpUnified0xAInvariant OpStarSpawnAndSave OpSurfaceLoad
  OpDischargeActionPhysics OpOutdoorsAndAirlockBridge OpSwimAndWalkCaps
  OpFindFloorCeilFull OpSaveStepModuloGate OpKinematicModuloSaveGate
  OpAirborneHandlers OpSlideKickBounce OpSubmergedAndStationaryHandlers
  OpMovingHandlers OpSpecialHandlers OpJRBObjectCensus OpCaveObjectsBounds
  OpSlopeAndHSWClight OpAll7Dispatchers OpUpdateObjectsOrder
  OpMarioHitboxSync OpPerformStepLoops OpInteractionGate OpHSpeedCeiling120
  OpAirArcAndCaveSpeedDischarge OpFrameStepComposition OpSaveGatePluginBridge
  OpNorthCliffWallSeal OpPartitionSoundness OpJRBStar5Check
  OpNorthCliffPluginBridge OpPartitionPluginBridge OpWallCollisionPushout
  OpJRBCourseAndStar3Unique OpJRBEntryAndWarps OpPowerOnSavePreservation
  OpJRBGlueDischarge OpMultiWallCornerSeal JRBStar3TopTheorem.
From SM64.Proofs.Linked Require
  JRBTopSpec OpSaveChainAndFraming OpOutsideSaveEval OpSaveFileComplete40
  OpGSineTableReadOnly OpBoatClightBridge OpClightHSpeedEval
  OpClightOutdoorsSeal OpClightKinematicSteps OpClightRegionBridge
  OpClightRegionWitnessTunnel OpNonGameplayRenderGeo OpNonGameplayAudio
  OpNonGameplayDebugMisc OpNonGameplayCameraMenu JRBLinkFull
  OpROMLevelScripts OpMainLevelScripts OpOtherLevelScriptsA OpOtherLevelScriptsB
  OpLevelScriptExecLoop OpStar3CallGraphClosure OpActPickingUpClosure
  OpUpdateObjectsActionFrame OpJRBArea1ObjectInventory OpGlobalCourseAndFileBounds
  OpCaveLedgeGrabCheck OpEepromHardwareTrace OpFull70TuSaveFraming
  OpFull69ReadOnlyTables OpInteractStar3Guard OpMarioGetCollidedObj
  OpLevelScriptAndInitEval OpClight0xAExecMarioClose
  OpClightInteractActionSafety OpFramePureBridge.

Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Inhabited 32-TU CompCert Linked Core & Operational Function Resolution *)
(* ========================================================================= *)

(** Non-vacuity: the 32 unmodified `-DVERSION_JP=1` Clight translation units
    genuinely CompCert-link into a concrete whole program `lp`, and every
    critical frame/physics/collision/interaction/save-file function resolves
    inside `globalenv lp`. *)
Theorem jrb_linked_core_exists_and_resolves :
  exists lp : Clight.program,
    jrb_linked_core lp /\
    resolves_lp lp mario._execute_mario_action (Internal mario.f_execute_mario_action) /\
    resolves_lp lp object_list_processor._update_objects
      (Internal object_list_processor.f_update_objects) /\
    resolves_lp lp object_list_processor._bhv_mario_update
      (Internal object_list_processor.f_bhv_mario_update) /\
    resolves_lp lp object_collision._detect_object_hitbox_overlap
      (Internal object_collision.f_detect_object_hitbox_overlap) /\
    resolves_lp lp interaction._interact_star_or_key
      (Internal interaction.f_interact_star_or_key) /\
    resolves_lp lp save_file._save_file_collect_star_or_key
      (Internal save_file.f_save_file_collect_star_or_key) /\
    resolves_lp lp save_file._save_file_set_star_flags
      (Internal save_file.f_save_file_set_star_flags).
Proof.
  destruct jrb_linked_core_inhabited as [lp Hcore].
  exists lp.
  repeat split; try exact Hcore.
  - exact (jrb_core_resolves_execute_mario_action lp Hcore).
  - exact (jrb_core_resolves_update_objects lp Hcore).
  - exact (jrb_core_resolves_bhv_mario_update lp Hcore).
  - exact (jrb_core_resolves_detect_object_hitbox_overlap lp Hcore).
  - exact (jrb_core_resolves_interact_star_or_key lp Hcore).
  - exact (jrb_core_resolves_save_file_collect_star_or_key lp Hcore).
  - exact (jrb_core_resolves_save_file_set_star_flags lp Hcore).
Qed.

(* ========================================================================= *)
(* 2. End-to-End Linked 0xA Frame-Step Action Safety (Non-Circular!)         *)
(* ========================================================================= *)

(** Directly over ANY CompCert-linked 32-TU program `lp` (`jrb_linked_core lp`),
    using the NON-CIRCULAR `OpFramePureBridge.OpFrameStepNoCirc` backed by
    `OpClight0xAExecMarioClose.clight_action_in_R_non_circ_ind2`
    (ZERO `clight_0xA_frame_step`, ZERO `OpFrameUpdate.OpFrameStep`,
    ZERO `ClightActionSafeTrace`, ZERO `maa_action_field_in_R`!):
    Starting from JRB Area 1 entry (`ACT_SPAWN_SPIN_AIRBORNE = 0x00001924`),
    NO arbitrary-length 0xA run (`a_used_0xA_true`, masking `0x0082 = INPUT_A_PRESSED | INPUT_A_DOWN`)
    can EVER enter `ACT_JUMP_KICK`, `ACT_FLYING`, `ACT_FLYING_TRIPLE_JUMP`, or
    `ACT_SHOT_FROM_CANNON`, and every reachable action stays strictly in `R_noA_JRB`! *)
Theorem jrb_linked_0xA_frame_action_safety :
  forall (lp : Clight.program) (b_gm b_ms b_cur : block)
         (o_ms : ptrofs) (m0 : mem) (inps : list int) (sf : OpFrameState),
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) level_update._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_cur ->
    noA_run int a_used_0xA_true inps ->
    reachable OpFrameState int
      (OpFramePureBridge.OpFrameStepNoCirc lp b_gm b_ms b_cur o_ms)
      (Build_OpFrameState m0 (Int.repr TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z))
      inps sf ->
    R_noA_JRB (ofs_action sf) /\ ~ is_forbidden_0xA_true (ofs_action sf).
Proof.
  intros lp b_gm b_ms b_cur o_ms m0 inps sf Hcore _ _ HnoA Hreach.
  exact (OpFramePureBridge.op_frame_no_circ_run_never_enters_forbidden
           lp b_gm b_ms b_cur o_ms m0 inps sf Hcore HnoA Hreach).
Qed.

(* ========================================================================= *)
(* 3. Linked Non-Gameplay Framing & Core-Global Memory Separation            *)
(* ========================================================================= *)

(** Directly over `globalenv lp` (`jrb_linked_core lp`):
    1. Every core gameplay global (`gSaveBuffer`, `gMarioState`, `gMarioStates`,
       `gObjectPool`, `gMarioObject`, `gCurrentObject`, `gEnvironmentRegions`,
       etc.) is disjoint in block address from every non-gameplay global
       (rendering, HUD, print, profiler, audio, particle/envfx).
    2. Any CompCert `eval_funcall` whose writes stay outside `core_blk` preserves
       every byte of `gSaveBuffer`, `gMarioState`, `gMarioStates`, `gObjectPool`,
       and all 37 core gameplay globals (`JRBFrame`) as well as `JRBClosedState`
       and `MaxPerm.MP`. *)
Theorem jrb_linked_nongameplay_frame_safety :
  forall (lp : Clight.program) (m m' : mem) (fd : fundef) (vs : list val)
         (t : Events.trace) (v : val),
    jrb_linked_core lp ->
    eval_funcall function_entry2 (globalenv lp) m fd vs t m' v ->
    Mem.unchanged_on (fun b _ => ~ nongameplay_blk (globalenv lp) b) m m' ->
    JRBFrame (fun b _ => core_blk (globalenv lp) b) m m' /\
    (forall b_sb ofs chk,
       Genv.find_symbol (globalenv lp) buffers._gSaveBuffer = Some b_sb ->
       Mem.valid_block m b_sb ->
       Mem.load chk m' b_sb ofs = Mem.load chk m b_sb ofs).
Proof.
  intros lp m m' fd vs t v Hcore Hcall Hunch.
  pose proof (jrb_nongameplay_footprint_preserves_core (globalenv lp) m fd vs t m' v Hcall Hunch)
    as Hfr.
  split; [ exact Hfr | ].
  intros b_sb ofs chk Hsym Hvb.
  eapply JRBFrame_load; [ exact Hfr | exact Hvb | ].
  intros p _.
  exists buffers._gSaveBuffer.
  split; [ | exact Hsym ].
  unfold jrb_core_globals.
  repeat (first [ left; reflexivity | right ]).
Qed.

(* ========================================================================= *)
(* 4. Operational `ClightBigstep` Star 3 Overlap & Save-File Gate Closure    *)
(* ========================================================================= *)

Local Transparent Float32.sub Float32.add Float32.cmp Float32.compare.

Local Lemma lc_f32_eq_bits : forall x y : float32,
  Float32.to_bits x = Float32.to_bits y -> x = y.
Proof.
  intros x y H. rewrite <- (Float32.of_to_bits x), <- (Float32.of_to_bits y), H. reflexivity.
Qed.

Local Lemma lc_f32_0_spec :
  Binary.is_finite 24 128 ZERO_F32 = true /\ Binary.B2R 24 128 ZERO_F32 = 0%R.
Proof.
  replace ZERO_F32 with (Binary.B754_zero 24 128 false)
    by (apply lc_f32_eq_bits; vm_compute; reflexivity).
  split; reflexivity.
Qed.

Local Lemma lc_f32_100_spec :
  Binary.is_finite 24 128 MARIO_HEIGHT_SHORT_F32 = true /\
  Binary.B2R 24 128 MARIO_HEIGHT_SHORT_F32 = 100%R /\
  Binary.Bsign 24 128 MARIO_HEIGHT_SHORT_F32 = false.
Proof.
  replace MARIO_HEIGHT_SHORT_F32 with (Binary.B754_finite 24 128 false 13107200 (-17) eq_refl)
    by (apply lc_f32_eq_bits; vm_compute; reflexivity).
  split; [reflexivity | split; [unfold Binary.B2R, Defs.F2R; simpl; lra | reflexivity]].
Qed.

Local Lemma lc_f32_160_spec :
  Binary.is_finite 24 128 MARIO_HEIGHT_NORMAL_F32 = true /\
  Binary.B2R 24 128 MARIO_HEIGHT_NORMAL_F32 = 160%R /\
  Binary.Bsign 24 128 MARIO_HEIGHT_NORMAL_F32 = false.
Proof.
  replace MARIO_HEIGHT_NORMAL_F32 with (Binary.B754_finite 24 128 false 10485760 (-16) eq_refl)
    by (apply lc_f32_eq_bits; vm_compute; reflexivity).
  split; [reflexivity | split; [unfold Binary.B2R, Defs.F2R; simpl; lra | reflexivity]].
Qed.

Local Lemma lc_f32_neg2500_spec :
  Binary.is_finite 24 128 STAR3_Y_F32 = true /\
  Binary.B2R 24 128 STAR3_Y_F32 = (-2500)%R.
Proof.
  replace STAR3_Y_F32 with (Binary.B754_finite 24 128 true 10240000 (-12) eq_refl)
    by (apply lc_f32_eq_bits; vm_compute; reflexivity).
  split; [reflexivity | unfold Binary.B2R, Defs.F2R; simpl; lra].
Qed.

Local Lemma lc_f32_neg2660_spec :
  Binary.is_finite 24 128 (f32_of_Z (-2660)) = true /\
  Binary.B2R 24 128 (f32_of_Z (-2660)) = (-2660)%R.
Proof.
  replace (f32_of_Z (-2660)) with (Binary.B754_finite 24 128 true 10895360 (-12) eq_refl)
    by (apply lc_f32_eq_bits; vm_compute; reflexivity).
  split; [reflexivity | unfold Binary.B2R, Defs.F2R; simpl; lra].
Qed.

Local Lemma lc_flt_lt_neg2660_gap : forall x : R,
  Generic_fmt.generic_format Zaux.radix2 (FLT.FLT_exp (-149) 24) x ->
  (x < -2660)%R ->
  (x <= -2660 - Raux.bpow Zaux.radix2 (-12))%R.
Proof.
  intros x Hfmt Hlt.
  apply (@FLT.FLT_format_generic Zaux.radix2 (-149) 24 ltac:(red; lia)) in Hfmt.
  destruct Hfmt as [[m e] Hfx Hm He]; simpl in Hm, He; unfold Defs.F2R in Hfx; simpl in Hfx.
  destruct (Z_le_gt_dec (-12) e) as [Hge | Hlt_e].
  - set (k := (m * 2 ^ (e + 12))%Z).
    assert (Hxk : x = (IZR k * Raux.bpow Zaux.radix2 (-12))%R).
    { subst k. rewrite mult_IZR, Rmult_assoc, (Raux.IZR_Zpower Zaux.radix2) by lia.
      rewrite <- Raux.bpow_plus. replace (e + 12 + -12) with e by lia. exact Hfx. }
    assert (Hbpos : (0 < Raux.bpow Zaux.radix2 (-12))%R) by apply Raux.bpow_gt_0.
    assert (H2660 : (-2660 = IZR (-2660 * 2 ^ 12) * Raux.bpow Zaux.radix2 (-12))%R).
    { rewrite mult_IZR, Rmult_assoc, (Raux.IZR_Zpower Zaux.radix2) by lia.
      rewrite <- Raux.bpow_plus. replace (12 + -12) with 0 by lia. simpl; lra. }
    assert (Hklt : (k < -2660 * 2 ^ 12)%Z).
    { apply lt_IZR. apply Rmult_lt_reg_r with (r := Raux.bpow Zaux.radix2 (-12)); [exact Hbpos |].
      rewrite <- Hxk, <- H2660. exact Hlt. }
    rewrite Hxk, H2660.
    replace (IZR (-2660 * 2 ^ 12) * Raux.bpow Zaux.radix2 (-12) - Raux.bpow Zaux.radix2 (-12))%R
      with (IZR (-2660 * 2 ^ 12 - 1) * Raux.bpow Zaux.radix2 (-12))%R by (rewrite minus_IZR; lra).
    apply Rmult_le_compat_r; [lra | apply IZR_le; lia].
  - exfalso.
    assert (Habs : (Rabs x < 2048)%R).
    { rewrite Hfx, Rabs_mult, (Rabs_pos_eq (Raux.bpow Zaux.radix2 e)) by apply Raux.bpow_ge_0.
      rewrite <- abs_IZR.
      apply Rlt_le_trans with (r2 := (IZR (2 ^ 24) * Raux.bpow Zaux.radix2 e)%R).
      - apply Rmult_lt_compat_r; [apply Raux.bpow_gt_0 | apply IZR_lt; exact Hm].
      - rewrite (Raux.IZR_Zpower Zaux.radix2) by lia.
        rewrite <- Raux.bpow_plus.
        replace 2048%R with (Raux.bpow Zaux.radix2 11) by (vm_compute; lra).
        apply Raux.bpow_le; lia. }
    rewrite Rabs_left in Habs by lra. lra.
Qed.

Local Lemma lc_neg2500_minus_ulp_exact :
  Generic_fmt.generic_format Zaux.radix2 (FLT.FLT_exp (-149) 24)
    (-2500 - Raux.bpow Zaux.radix2 (-12))%R.
Proof.
  apply FLT.generic_format_FLT.
  apply (FLT.FLT_spec Zaux.radix2 (-149) 24 _ (Defs.Float Zaux.radix2 (-10240001) (-12))).
  - unfold Defs.F2R; simpl.
    replace (Raux.bpow Zaux.radix2 (-12)) with (/ 4096)%R by (simpl; lra). lra.
  - simpl. change (Z.pow_pos 2 24) with 16777216; lia.
  - simpl; lia.
Qed.

(** Pure IEEE-754 `Float32` height-exclusion lemma (self-contained, ZERO
    dependency on `OpMultiFrameBridge` / `JrbOpStep`):
    Any Mario height strictly below `-2660.0f` (`Float32.cmp Clt my (-2660.0f) = true`)
    cannot satisfy `object_collision.f_detect_object_hitbox_overlap`'s vertical
    overlap predicate for Star 3 (`y = -2500.0f`, `h = 50.0f`), under BOTH
    normal (`160.0f`) and short (`100.0f`) Mario hitbox heights. *)
Lemma star3_vertical_exclusion_below_neg2660 :
  forall (my : float32),
    Float32.cmp Clt my (GoalSpecDefs.f32_of_Z (-2660)) = true ->
    Float32.cmp Clt (Float32.add GoalSpecDefs.MARIO_HEIGHT_NORMAL_F32 (Float32.sub my GoalSpecDefs.ZERO_F32)) GoalSpecDefs.STAR3_Y_F32 = true /\
    Float32.cmp Clt (Float32.add GoalSpecDefs.MARIO_HEIGHT_SHORT_F32  (Float32.sub my GoalSpecDefs.ZERO_F32)) GoalSpecDefs.STAR3_Y_F32 = true.
Proof.
  intros my Hlt.
  pose proof lc_f32_neg2660_spec as [Hfin2660 Hb2660].
  pose proof lc_f32_neg2500_spec as [Hfin2500 Hb2500].
  pose proof lc_f32_0_spec as [Hfin0 Hb0].
  destruct my as [s | s | | s m e Hcan] eqn:Emy.
  - unfold Float32.cmp, Float32.compare, cmp_of_comparison in Hlt.
    rewrite Binary.Bcompare_correct in Hlt by (simpl; reflexivity || exact Hfin2660).
    rewrite Hb2660 in Hlt. simpl in Hlt. rewrite Raux.Rcompare_Gt in Hlt by lra. discriminate.
  - destruct s.
    + split; vm_compute; reflexivity.
    + unfold Float32.cmp, Float32.compare, cmp_of_comparison in Hlt.
      replace (f32_of_Z (-2660)) with (Binary.B754_finite 24 128 true 10895360 (-12) eq_refl) in Hlt
        by (apply lc_f32_eq_bits; vm_compute; reflexivity).
      cbn in Hlt. discriminate.
  - unfold Float32.cmp, Float32.compare, cmp_of_comparison in Hlt; cbn in Hlt; discriminate.
  - set (mf := Binary.B754_finite 24 128 s m e Hcan).
    assert (Hfin : Binary.is_finite 24 128 mf = true) by reflexivity.
    assert (Hb2r : (Binary.B2R 24 128 mf < -2660)%R).
    { unfold Float32.cmp, Float32.compare, cmp_of_comparison in Hlt.
      fold mf in Hlt.
      rewrite Binary.Bcompare_correct in Hlt by assumption.
      rewrite Hb2660 in Hlt.
      destruct (Raux.Rcompare (Binary.B2R 24 128 mf) (-2660)) eqn:Ec; cbn in Hlt; try discriminate.
      apply Raux.Rcompare_Lt_inv in Ec. exact Ec. }
    assert (Hsub : Binary.is_finite 24 128 (Float32.sub mf ZERO_F32) = true /\
                   Binary.B2R 24 128 (Float32.sub mf ZERO_F32) = Binary.B2R 24 128 mf).
    { unfold Float32.sub.
      pose proof (Binary.Bminus_correct 24 128 eq_refl eq_refl
                    Float32.binop_nan BinarySingleNaN.mode_NE mf ZERO_F32 Hfin Hfin0) as Hc.
      rewrite Hb0, Rminus_0_r in Hc.
      rewrite Generic_fmt.round_generic in Hc;
        [| apply Generic_fmt.valid_rnd_N | apply Binary.generic_format_B2R].
      assert (Hltb : Raux.Rlt_bool (Rabs (Binary.B2R 24 128 mf)) (Raux.bpow Zaux.radix2 128) = true)
        by (apply Raux.Rlt_bool_true; apply Binary.abs_B2R_lt_emax).
      rewrite Hltb in Hc. destruct Hc as [Hv [Hf _]]. split; assumption. }
    destruct Hsub as [Hsfin Hsb2r].
    assert (Hsign_s : Binary.Bsign 24 128 (Float32.sub mf ZERO_F32) = true).
    { generalize Hsfin Hsb2r.
      destruct (Float32.sub mf ZERO_F32) as [ss | ss | | ss mm ee Hcc]; intros Hsf Hsb; simpl in *; try lra; try discriminate.
      destruct ss; [reflexivity |]. exfalso. unfold Defs.F2R in Hsb; simpl in Hsb.
      assert (Hp : (0 < IZR (Z.pos mm) * Raux.bpow Zaux.radix2 ee)%R)
        by (apply Rmult_lt_0_compat; [apply IZR_lt; lia | apply Raux.bpow_gt_0]).
      unfold mf, Binary.B2R, Defs.F2R in Hb2r; simpl in Hb2r. lra. }
    assert (Hadd_lt : forall hf hr,
              Binary.is_finite 24 128 hf = true ->
              Binary.B2R 24 128 hf = hr ->
              Binary.Bsign 24 128 hf = false ->
              (hr <= 160)%R ->
              Float32.cmp Clt (Float32.add hf (Float32.sub mf ZERO_F32)) STAR3_Y_F32 = true).
    { intros hf hr Hhf Hhb Hhs Hhr.
      pose proof (lc_flt_lt_neg2660_gap (Binary.B2R 24 128 mf) (Binary.generic_format_B2R _ _ mf) Hb2r) as Hgap.
      set (sum := (hr + Binary.B2R 24 128 mf)%R).
      assert (Hsum_le : (sum <= -2500 - Raux.bpow Zaux.radix2 (-12))%R) by (unfold sum; lra).
      assert (Hround_le : (Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                             (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) sum
                           <= -2500 - Raux.bpow Zaux.radix2 (-12))%R).
      { rewrite <- (Generic_fmt.round_generic Zaux.radix2 (SpecFloat.fexp 24 128)
                      (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (-2500 - Raux.bpow Zaux.radix2 (-12))%R);
          [| exact lc_neg2500_minus_ulp_exact].
        apply Generic_fmt.round_le; [apply (@FLT.FLT_exp_valid (-149) 24 ltac:(red; lia)) | apply Generic_fmt.valid_rnd_N | exact Hsum_le]. }
      assert (Hbpos : (0 < Raux.bpow Zaux.radix2 (-12))%R) by apply Raux.bpow_gt_0.
      unfold Float32.cmp, Float32.compare.
      pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl
                    Float32.binop_nan BinarySingleNaN.mode_NE hf (Float32.sub mf ZERO_F32) Hhf Hsfin) as Hp.
      rewrite Hhb, Hsb2r in Hp. fold sum in Hp.
      destruct (Raux.Rlt_bool (Rabs (Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                  (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) sum)) (Raux.bpow Zaux.radix2 128)) eqn:Hovf.
      - destruct Hp as [Hval [Hfinp _]].
        change (Binary.Bplus 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE hf (Float32.sub mf ZERO_F32))
          with (Float32.add hf (Float32.sub mf ZERO_F32)) in Hval, Hfinp.
        unfold cmp_of_comparison.
        rewrite Binary.Bcompare_correct by assumption.
        rewrite Hval, Hb2500, Raux.Rcompare_Lt by lra. reflexivity.
      - destruct Hp as [_ Hsign_eq]. rewrite Hhs, Hsign_s in Hsign_eq. discriminate. }
    split.
    + destruct lc_f32_160_spec as [H1 [H2 H3]]. apply (Hadd_lt _ 160%R H1 H2 H3); lra.
    + destruct lc_f32_100_spec as [H1 [H2 H3]]. apply (Hadd_lt _ 100%R H1 H2 H3); lra.
Qed.

(** **Operational `ClightBigstep` Overlap-Exclusion Theorem (ZERO `JrbOpStep`!)**:
    Combines `OpGoalSpec.op_detect_overlap_jrb_star3_return1` (genuine CompCert
    `ClightBigstep.eval_funcall` of `object_collision.f_detect_object_hitbox_overlap`)
    directly with `star3_vertical_exclusion_below_neg2660`:
    Whenever Mario's `Float32` height satisfies `my < -2660.0f`, NO operational
    `eval_funcall` of `object_collision.f_detect_object_hitbox_overlap` on Mario's
    synced hitbox and `star3_fixed_hitbox` can EVER return `Vint Int.one` (for ANY
    horizontal distance `dist`!). *)
Theorem jrb_linked_op_detect_overlap_impossible_below_neg2660 :
  forall (ge : genv) (m : mem) (ba : block) (oa : ptrofs) (bb : block) (ob : ptrofs)
         (ha : ObjHitboxState) (mx my mz : float32) (t : Events.trace) (m' : mem),
    Float32.cmp Clt my (f32_of_Z (-2660)) = true ->
    genv_cenv ge = OC_CE ->
    mario_hitbox_synced ha mx my mz ->
    obj_hitbox_in_mem m ba oa ha ->
    obj_hitbox_in_mem m bb ob star3_fixed_hitbox ->
    (forall bsqrt fd vargs t0 m0 vres,
        Genv.find_symbol ge object_collision._sqrtf = Some bsqrt ->
        Genv.find_funct ge (Vptr bsqrt Ptrofs.zero) = Some fd ->
        eval_funcall function_entry2 ge m fd vargs t0 m0 vres ->
        Mem.load Mfloat32 m0 ba (Ptrofs.unsigned oa + OBJ_HHEIGHT_OFF) =
        Mem.load Mfloat32 m  ba (Ptrofs.unsigned oa + OBJ_HHEIGHT_OFF) /\
        Mem.load Mfloat32 m0 bb (Ptrofs.unsigned ob + OBJ_HHEIGHT_OFF) =
        Mem.load Mfloat32 m  bb (Ptrofs.unsigned ob + OBJ_HHEIGHT_OFF)) ->
    eval_funcall function_entry2 ge m
      (Internal object_collision.f_detect_object_hitbox_overlap)
      [Vptr ba oa; Vptr bb ob] t m' (Vint Int.one) ->
    False.
Proof.
  intros ge m ba oa bb ob ha mx my mz t m' Hlt Hce Hsync Hma Hmb Hsq Hevf.
  destruct (op_detect_overlap_jrb_star3_return1 ge m ba oa bb ob ha mx my mz t m'
              Hce Hsync Hma Hmb Hsq Hevf) as [dist [_ [_ Hvert]]].
  destruct (star3_vertical_exclusion_below_neg2660 my Hlt) as [Hnorm Hshort].
  destruct Hvert as [Hv | Hv]; [ rewrite Hnorm in Hv | rewrite Hshort in Hv ]; discriminate.
Qed.

(* ========================================================================= *)
(* 5. Unified Multi-Frame Inductive 0xA Impossibility (Modulo Explicit Hyps) *)
(* ========================================================================= *)

(** **Top-Level Unified Multi-Frame Inductive 0xA Impossibility Theorem**
    (`jrb_linked_0xA_inductive_star3_impossible`):
    Directly re-exports `OpFramePureBridge.op_jrb_a1_pure_multiframe_star3_impossible`
    over ANY CompCert-linked 32-TU program `lp` (`jrb_linked_core lp`) with
    ZERO `clight_0xA_frame_step`, ZERO `OpFrameUpdate.OpFrameStep`, ZERO
    `doc_globally_preserved_byte`, and ZERO black-box `save_file_non_star3_contract`. *)
Definition jrb_linked_0xA_inductive_star3_impossible :=
  OpFramePureBridge.op_jrb_a1_pure_multiframe_star3_impossible.

(** **Top-Level Power-On All-4-Slot 0xA Theorem**
    (`jrb_star3_0xA_never_marked_done`):
    Directly re-exports `JRBStar3TopTheorem.jrb_star3_0xA_never_marked_done`:
    starting from power-on (`Genv.init_mem lp`) with ANY save buffer whose 4
    EEPROM slots (primary + backup, 8 copies `[14,70,126,182,238,294,350,406]`)
    have JRB Star 3 bit = 0 (`JRBTopSpec.spec_all4_jrb_star3_bit0`), for ANY
    `n : nat` frames of 0xA inputs (`a_used_0xA_true = false`), proves JRB
    Star 3 bit in `gSaveBuffer` remains `0` across all 4 slots (and whenever
    in JRB Area 1, `OpFramePureBridge.jrb_pure_active_inv`, `R_noA_JRB`, no
    forbidden 0xA action, and Star 3 hitbox overlap exclusion under BOTH N64
    `mode_NE` and Wii VC `mode_ZR` via a DERIVED synced hitbox `ha`). All
    remaining seams are stated plainly in the theorem signature and file header. *)
Definition jrb_star3_0xA_never_marked_done :=
  JRBStar3TopTheorem.jrb_star3_0xA_never_marked_done.

Definition jrb_star3_0xA_never_marked_done_nonvacuous :=
  JRBStar3TopTheorem.jrb_star3_0xA_never_marked_done_nonvacuous.

Definition jrb_a1_chained_frame_derives_hitbox_sync :=
  JRBStar3TopTheorem.jrb_a1_chained_frame_derives_hitbox_sync.

(* ========================================================================= *)
(* 6. Master Stage 2 Linked Verification Certificate (All 133 Linked Modules)*)
(* ========================================================================= *)

(** Master end-to-end Stage 2 certificate bundling ALL 133 compiled Stage 2
    `SM64.Proofs.Linked.*` modules + all Stage 1 exact Clight / Geometry /
    Seam / No-Static-Pin / Action-Closure / Memory / Surviving-State /
    Entry-Paths / Wii-VC / Demo / Flocq-Rounding-Modes / 3D-Reachability
    certificates — ZERO `Inductive JrbOpStep`, ZERO `Admitted`, ZERO custom
    axioms (with all remaining open operational seams explicitly documented
    in the header above). *)
Definition jrb_linked_capstone_certified :=
  ( (* Stage 2 (133 Linked Modules): *)
    jrb_link_core_certified,
    jrb_unified_frame_certified,
    jrb_dynamic_mesh_certified,
    op_frame_update_certified,
    r123_4class_partition_complete,
    jrb_demo_impossibility_certified,
    op_action_classes_certified,
    op_mario_step_certified,
    op_interactions_certified,
    op_jrb_objects_certified,
    op_surface_collision_certified,
    op_level_loop_certified,
    op_region_partition_certified,
    op_save_buffer_exclusivity_certified,
    op_quarter_step_and_platform_certified,
    op_set_mario_action_certified,
    op_mario_geometry_inputs_certified,
    op_star_spawn_and_save_certified,
    op_surface_load_certified,
    op_unified_0xA_certified,
    op_discharge_action_physics_certified,
    op_outdoors_and_airlock_bridge_certified,
    op_swim_and_walk_caps_certified,
    op_find_floor_ceil_full_certified,
    op_save_step_structural_facts,
    op_kinematic_modulo_save_gate_bundle,
    op_airborne_handlers_certified,
    op_slide_kick_bounce_certified,
    op_submerged_and_stationary_certified,
    op_moving_handlers_certified,
    op_special_handlers_certified,
    op_jrb_object_census_certified,
    op_cave_objects_bounds_certified,
    op_slope_and_hsw_clight_certified,
    op_all_7_dispatchers_certified,
    op_update_objects_order_certified,
    op_mario_hitbox_sync_certified,
    op_perform_step_loops_certified,
    op_interaction_gate_certified,
    op_hspeed_ceiling_120_certified,
    op_air_arc_and_cave_speed_discharge_certified,
    op_frame_step_composition_certified,
    op_save_gate_plugin_bridge_certified,
    op_north_cliff_wall_seal_certified,
    op_partition_soundness_certified,
    op_jrb_star5_check_certified,
    op_north_cliff_plugin_bridge_certified,
    op_partition_plugin_bridge_certified,
    op_wall_collision_pushout_certified,
    op_jrb_course_and_star3_unique_certified,
    op_jrb_entry_and_warps_certified,
    op_power_on_save_preservation_certified,
    op_jrb_glue_discharge_certified,
    op_multi_wall_corner_seal_certified,
    OpFramePureBridge.op_frame_pure_bridge_certified,
    OpSaveChainAndFraming.op_save_chain_and_framing_certified,
    OpSaveFileComplete40.op_save_file_complete_40_certified,
    OpOutsideSaveEval.op_outside_save_eval_certified,
    OpGSineTableReadOnly.op_gsine_table_readonly_certified,
    OpBoatClightBridge.op_boat_clight_bridge_certified,
    OpClightHSpeedEval.op_clight_hspeed_eval_certified,
    OpClightKinematicSteps.op_clight_kinematic_steps_certified,
    OpClightRegionBridge.op_clight_region_bridge_certified,
    OpClightRegionWitnessTunnel.op_clight_region_witnesses_certified,
    OpNonGameplayRenderGeo.op_non_gameplay_render_geo_certified,
    OpNonGameplayAudio.op_non_gameplay_audio_certified,
    OpNonGameplayDebugMisc.debug_misc_9_tus_preserves_gsave_star3,
    OpNonGameplayDebugMisc.debug_misc_9_tus_nonvacuous,
    OpNonGameplayCameraMenu.camera_menu_5_tus_preserves_gsave_star3,
    OpNonGameplayCameraMenu.camera_menu_5_tus_nonvacuous,
    JRBLinkFull.jrb_link_full_certified,
    OpROMLevelScripts.op_rom_level_scripts_certified,
    OpMainLevelScripts.op_main_level_scripts_certified,
    OpOtherLevelScriptsA.op_other_level_scripts_A_certified,
    OpOtherLevelScriptsB.op_other_level_scripts_B_certified,
    OpLevelScriptExecLoop.op_level_script_exec_loop_certified,
    OpStar3CallGraphClosure.op_star3_call_graph_closure_certified,
    OpActPickingUpClosure.op_act_picking_up_closure_certified,
    OpUpdateObjectsActionFrame.op_tail_m5_to_m8_preserves_action12,
    OpJRBArea1ObjectInventory.op_jrb_area1_object_inventory_certified,
    OpGlobalCourseAndFileBounds.op_global_course_and_file_bounds_certified,
    OpCaveLedgeGrabCheck.op_cave_check_ledge_grab_stays_below_neg2812,
    OpEepromHardwareTrace.op_eeprom_hardware_trace_certified,
    OpFull70TuSaveFraming.op_full_70tu_save_framing_certified,
    OpFull69ReadOnlyTables.op_full69_readonly_tables_certified,
    OpInteractStar3Guard.op_interact_star3_guard_certified,
    OpMarioGetCollidedObj.mario_get_collided_object_star_spec,
    OpLevelScriptAndInitEval.op_level_script_and_init_eval_certified,
    OpClight0xAExecMarioClose.op_clight_0xA_exec_mario_close_certified,
    OpClightInteractActionSafety.op_clight_interact_action_safety_certified,
    jrb_star3_top_theorem_certified,
    jrb_star3_0xA_never_marked_done,
    jrb_star3_0xA_never_marked_done_nonvacuous,
    jrb_a1_chained_frame_derives_hitbox_sync,
    (* Stage 2 Top-Level Linked Theorems *)
    jrb_linked_core_exists_and_resolves,
    jrb_linked_0xA_frame_action_safety,
    jrb_linked_nongameplay_frame_safety,
    jrb_linked_op_detect_overlap_impossible_below_neg2660,
    jrb_linked_0xA_inductive_star3_impossible,
    op_0xA_inductive_star3_impossible_modulo_save_gate,
    op_4class_discharge_implies_jrb_kinematic_step_law,
    op_find_floor_star3_chest_le_neg2812,
    op_find_ceil_tunnel_airlock_sealed,
    (* Direct Linked-Core Cenv & Operational Bridges *)
    cenv_has_mario_step_linked,
    jrb_linked_core_has_jrb_object_cenv,
    jrb_core_cenv_extends_surface_collision,
    jrb_linked_core_has_surface_load_cenv,
    jrb_linked_core_has_save_file_cenv,
    jrb_linked_core_has_mario_ctrl,
    linked_apply_gravity_default,
    linked_perform_ground_step_footprint,
    linked_perform_air_step_footprint,
    (* Stage 1 Operational GoalSpec + Memory + Objects + Geometry + Seam + Pins *)
    op_detect_object_hitbox_overlap_return1,
    op_detect_overlap_jrb_star3_return1,
    op_interact_star_or_key_requires_alive,
    op_save_file_set_star_flags_jrb_star3,
    full_game_mem_sep_certified,
    op_surviving_state_certified,
    jrb_entry_paths_and_wiivc_certified,
    jrb_object_bounds_all_verified,
    jrb_area1_star3_objects_exact,
    bhv_treasure_chest_jrb_spawn_coords_exact,
    star_spawn_loop_case3_pos_locked,
    jrb_no_static_pin_certified,
    branch_a_continuous_downwarp_below_3712,
    branch_b_lands_above_sealed_cave_roof,
    jrb_0xA_action_closure_certified,
    jrb_0xA_run_never_enters_forbidden_discharged,
    (* Stage 1 Operational Kinematics + Flocq NE/ZR + Exact 3D Reachability *)
    jrb_kinematics_certified,
    op_exec_hsw_composition_exact,
    op_exec_sliding_angle_cap_100,
    flocq_rounding_modes_certified,
    op_3d_reachability_certified,
    (* Non-Vacuity Witness (0.5xA A-down unlocks ACT_JUMP_KICK) *)
    act_punching_A_down_emits_jump_kick_witness,
    a_used_0xA_true_exact_witness ).

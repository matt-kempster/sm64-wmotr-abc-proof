(* spine-root: GOAL 1 OVER THE WHOLE FRAME -- no A => never flying, where
   one step is GOAL 2's real frame (poll, level slices, the objects phase
   with Mario's execute_mario_action inside it, the render), not
   execute_mario_action alone. *)
(* ====================================================================== *)
(* GOAL 1 OVER THE WHOLE FRAME (2026-10-26, skeleton; TRUST 0.5).         *)
(*                                                                        *)
(* WHAT IT SAYS: on a twelve-TU link, start from a memory with GOAL 1's   *)
(* mem_ok_lp and GOAL 2's frame-boundary facts (PhiW, the platform fact,  *)
(* the object world: met by a memory built from the real boot image,     *)
(* StartSat.goal2_start_sat), and run HeightFrame.frame_step -- the real  *)
(* controller poll, play_mode_normal's level slices around ONE real       *)
(* area_update_objects call (every object's update, and Mario's           *)
(* execute_mario_action inside it), Mario's render call -- with the       *)
(* controller hardware's reply showing A on no live port before every    *)
(* frame.  Then at every frame boundary Mario's action is not a flying    *)
(* one.  GOAL 1's older capstone (NoAImpliesNoFlyTwelve) steps            *)
(* execute_mario_action ALONE: object behaviours, the level code and the  *)
(* camera, which also write Mario's state, were outside its step.         *)
(*                                                                        *)
(* HOW: GOAL 2's frame proof carries GOAL 1's mem_ok through every phase  *)
(* (HeightFrame.wmotr_noA_run_ok_linked12), and mem_ok keeps the action   *)
(* outside the no-A taint set T = {ACT_FLYING, ACT_FLYING_TRIPLE_JUMP,    *)
(* ACT_SHOT_FROM_CANNON} (mem_ok_not_flying_lp).  The phases' GOAL-1      *)
(* carries are PROVED: the poll (PollFlank / PollKeep / MidKeep), the     *)
(* level slices (LevelKeep: update_camera keeps mem_ok by the real        *)
(* camera.c), Mario's frame (GOAL 1's proved frame), the platform call    *)
(* and the render call.  What is OPEN is the rows below, the same rows   *)
(* as GOAL 2's capstone.                                                  *)
(*                                                                        *)
(* WHAT GOAL 1 NEEDS FROM EACH OPEN ROW.  The frame-boundary invariant is *)
(* shared with GOAL 2 (HeightFrame.fb_ok = mem_ok /\ PhiW /\ plat_still   *)
(* /\ obj_w), and GOAL 1 cannot drop PhiW today: the level slices' mem_ok *)
(* carries READ it (LevelKeep.pre_eff / post_split: lvl_w -- no pending   *)
(* warp, no demo -- and floor_safe -- Mario's floor is a WMotR floor type,*)
(* so the instant and painting warp guards are no-ops; FfWorld.area_w for *)
(* update_camera's argument).  So each row is needed in its full form,   *)
(* and its GOAL-1 content is:                                             *)
(*  - Hobj_step_act_terrain / Hobj_step_act_nonterrain (one object's     *)
(*    update, cur_obj_update: its behavior script and natives; split    *)
(*    2026-10-26 from the step rows, ObjStepSplit; the rest rows         *)
(*    Hobj_step_rest_* assume it) -- THE KEY ROW, GOAL 1's exact claim: *)
(*    no object sets Mario's action into T.  Since 2026-12-25 it is no   *)
(*    premise: StepAct proves it from Hobj_cou_t / Hobj_cou_nt, whose    *)
(*    invariant has the action in R_noA.  Also MACHINE-CHECKED on the    *)
(*    generated code (ActWriterCensus.census_value, 2026-10-26): in the  *)
(*    closure of area_update_objects and update_camera (Mario's frame    *)
(*    cut; indirect calls by exact function type, a UB-coverage point,  *)
(*    TRUST 3.2) the only action events                                  *)
(*    are set_mario_action's own store and set_mario_npc_dialog's call   *)
(*    with ACT_READING_NPC_DIALOG.  From the C: no object behavior,      *)
(*    object helper or camera code                                       *)
(*    calls set_mario_action on Mario; they reach Mario's action only    *)
(*    through set_mario_npc_dialog (ACT_READING_NPC_DIALOG, not in T;    *)
(*    koopa, bowser, mips, bobomb, yoshi, hoot, ...); mario_set_flag     *)
(*    (gMarioStates[0].flags |= flag) has no caller.  THE CANNON: the    *)
(*    base object only advances its own oAction and position (opening,   *)
(*    rising while Mario is inside); ACT_SHOT_FROM_CANNON is set by       *)
(*    Mario's own act_in_cannon (mario_actions_automatic.c:743), behind  *)
(*    `m->input & INPUT_A_PRESSED`, i.e. inside the hole, where GOAL 1's *)
(*    frame proof covers it.  Plus: the update keeps MWF_real (its       *)
(*    pointer stores into Mario's chase are SafeB pool slots).           *)
(*  (Hobj_collisions, detect_object_collisions, is PROVED since        *)
(*    2026-11-07: HeightFrame.obj_collisions_linked12, from the real     *)
(*    body, CollWalk / CollKeep.)                                        *)
(*  (Hobj_surfaces, clear_dynamic_surfaces with the post-clear fact,   *)
(*    is PROVED since 2026-11-03: HeightFrame.obj_surfaces_linked12,     *)
(*    from the real body, ClearRun / ClearKeep.)                         *)
(*  (Hobj_unload, unload_deactivated_objects, is PROVED since          *)
(*    2026-11-06: HeightFrame.obj_unload_linked12, from the real loops, *)
(*    UnloadPc (unload_object) and UnloadSi (the respawn OR).)          *)
(*  (Hobj_mplat, update_mario_platform, is PROVED since 2026-11-03:     *)
(*    HeightFrame.obj_mplat_linked12, from the real body, MplatKeep.)    *)
(*  (Hobj_debug, the three debug calls, is PROVED since 2026-11-07:   *)
(*    HeightFrame.obj_debug_linked12, from the real bodies, DebugKeep;  *)
(*    the pins sDebugPage = 0, gDebugInfoFlags bit 0 clear are obj_w's  *)
(*    ow_debug, start-checked.)                                          *)
(*  (Hobj_blind / Hobj_fresh / Hobj_noref, the frame block, are PROVED *)
(*    since 2026-11-07: HeightFrame.obj_blind_linked12 (BlindKeep),     *)
(*    obj_fresh_linked12, ObjPhase.noref_uo; privacy is RESTATED        *)
(*    relative to a closing injection, docs/TRUST.md.)                  *)
(*  (Hobj_stores, the phase's own stores, is PROVED since 2026-11-03:   *)
(*    HeightFrame.obj_stores_linked12, ObjStores.)                       *)
(*  (Hobj_counter / Hobj_ctr, the counters, are PROVED since 2026-11-03: *)
(*    HeightFrame.obj_counter_linked12 / obj_ctr_linked12, ClearKeep.)   *)
(*  (Hseg_na_open, Mario's frame, GOAL 2's per-call PhiW rows, is       *)
(*    PROVED whole since 2026-12-25: NaSplit.naFA_proved.)               *)
(*  - Hcam_phi (update_camera keeps PhiW): GOAL 1 needs floor_safe and   *)
(*    lvl_w after the camera (the painting call's guard and the next     *)
(*    frame's); the camera's own mem_ok carry is PROVED.                 *)
(*  - Hcam_ow_res (update_camera leaves Mario's five object-pointer     *)
(*    cells unchanged): the residual of the camera's object-world        *)
(*    footprint.  The object-world globals' half is PROVED since         *)
(*    2026-11-02 (CamRows.cam_ow_globals, from CamFootInst.              *)
(*    update_camera_foot, which now carries AudioInv on the scoped       *)
(*    ls_frame_ai), and the surface clause since 2026-11-03              *)
(*    (CamRows.cam_surf_keep; its surf_keep conjunct was FOUND FALSE AS  *)
(*    STATED, repaired by bounding ObjWorld.surf_obj_ok to the pools).   *)
(*    Needed only because the object rows are                           *)
(*    stated over a Pobj that contains obj_w.                             *)
(*    Both camera rows are TRUE AS STATED since 2026-11-02 (pinned):     *)
(*    PhiW's lvl_w now carries FfWorld.cam_w's pins (gCamera,            *)
(*    sMarioCamState / sLuigiCamState, gSecondCameraFocus), R3 (the      *)
(*    Camera apart from the surface pools) and aud_w.  Still labeled     *)
(*    (TRUST 0.7).                                                        *)
(*  - Hls, Hdma_floor, Hdma_anim, Hsqrtf, Hsqrtf_float: GOAL 1's own     *)
(*    model-boundary rows (audio load_sequence, the OS DMA floor, sqrtf).*)
(*    Hls is AudioInv.ls_frame_ai, load_sequence's footprint from an     *)
(*    AudioInv memory (MWF_real's R15 and lvl_w's aud_w carry it); that  *)
(*    the call keeps GOAL 1's facts is proved from it (2026-12-28,       *)
(*    AudioInv.ls_first_half) (TRUST 4.1).                               *)
(* ====================================================================== *)

From compcert Require Import Coqlib Maps AST Integers Values Events Memory Globalenvs
  Ctypes Clight ClightBigstep.
From Coq Require Import List. Import ListNotations.
From SM64.Generated Require mario level_update object_list_processor.
From SM64.Proofs Require Import ReachableRun RealFrameLinked LinkedTwelve SpawnInit MWFReal.
From SM64.Proofs Require Import NoAImpliesNoFlyLinked.
From SM64.Proofs Require FpuFloor OsDmaFloor.
From SM64.Proofs.WMotRRequiresA Require NaSplit ExtInert LsContract AudioInv LevelKeep LevelFlank
  ObjPhase ObjLoop ObjWorld FrameCalls PlatformKeep PollFlank PollKeep HeightFrame UnloadRows UnloadPc ObjStep FpuValue TurnRow.
From SM64.Proofs.WMotRRequiresA Require HoldReal SqrtIeee DmaContent MarioDryRow.

Section NoAImpliesNoFlyFrame.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).

  Notation MWF := (MWF_real lp bm bc oc0 SafeB).
  Notation Phi := (HeightFrame.PhiW lp bm).
  Notation OWl := (ObjWorld.obj_w (lp_ge lp) bm).
  Notation Pobjl := (HeightFrame.Pobj lp bm MWF Phi OWl).
  (* without gMarioPlatform's fact: the non-terrain stage (ClearKeep.PFlag) *)
  Notation Pobnl := (@HeightFrame.Pobj lp bm MWF Phi OWl ClearKeep.pf_off).

  (* the instantiation (as in GOAL 1's twelve-TU capstone) *)
  Hypothesis HSafeB_syms : SafeB_syms_ok lp SafeB.
  Hypothesis Hbm_sym : Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm.
  Hypothesis Hbc_sym : Genv.find_symbol (lp_ge lp) mario._gControllers = Some bc.
  Hypothesis Hoc0 : oc0 = Ptrofs.zero.

  (* the model-boundary rows *)
  Hypothesis Hls : AudioInv.ls_frame_ai lp.
  Hypothesis Hdma_floor : OsDmaFloor.os_dma_floor.
  Hypothesis Hdma_anim : DmaContent.pi_dma_anim_read_spec.
  Hypothesis Hsqrtf : FpuFloor.sqrtf_spec.
  Hypothesis Hsqrtf_float : ExtInert.sqrtf_float.

  (* the camera rows *)
  Hypothesis Hcam_phi : LevelKeep.cam_phi_row lp bm MWF.

  (* the objects phase's rows (HeightFrame's HeightLinked12 section has the
     commentary; above: what GOAL 1 needs from each) *)
  (* 2026-11-08: the terrain rest row is PROVED (ObjStep, HeightFrame.
     Hobj_step_rest_terrain) from a narrower row: the keeps INV_k's
     dispatch loop reads with the terrain ghost fact (Hobj_cou_t).  The
     counter clause is proved (CtrRow).  GOAL 1's statement only swapped the
     one row for the narrower one. *)
  Hypothesis Hobj_cou_t : ObjStep.cou_keeps_t lp bm bc oc0 SafeB ObjLoop.ter_ls.
  (* 2026-11-07: the non-terrain rest row is PROVED (ObjStep, HeightFrame.
     Hobj_step_rest_nonterrain) from this narrower row: per slot, the keeps
     cur_obj_update's dispatch loop reads at INV_k.  GOAL 1's statement only
     swapped the one row for the narrower one. *)
  Hypothesis Hobj_cou_nt : HeightFrame.mario_hole lp bm MWF Phi ->
    @ObjStep.cou_keeps lp ClearKeep.pf_off bm bc oc0 SafeB ObjLoop.nt_ls.
  (* HeightFrame.Hobj_turns has the commentary: for the scripts of
     TurnTab.turn_scripts but Mario's one WHOLE update is assumed, from its
     start, where the lid rule holds, and for Mario's only MarioDryRow.mario_dry;
     the two rows above ask nothing at those scripts *)
  Hypothesis Hobj_turns : TurnRow.turns_ter lp bm bc oc0 SafeB
    /\ (HeightFrame.mario_hole lp bm MWF Phi -> MarioDryRow.mario_dry lp bm bc oc0 SafeB /\ MarioDryRow.turns_other lp bm bc oc0 SafeB).

  (* the camera statement's object-world footprint, its residual part
     (HeightFrame.Hcam_ow_res: Mario's object-pointer cells and, since
     2026-11-03, his wall / ceil / floor cells (obj_w's ow_msurf); the
     object-world globals and the surface clause are PROVED,
     CamRows.cam_ow_globals / cam_surf_keep, and the obj_w carry from
     them) *)
  Hypothesis Hcam_ow_res : forall m m', LevelFlank.cam_step lp m m' ->
    mem_ok_lp bm MWF m -> Phi m ->
    forall z, z = 136 \/ In z [120; 124; 128; 132; 96; 100; 104; 12] ->
      Mem.load Mint32 m' bm z = Mem.load Mint32 m bm z.

  (* the lid rule's rows (2026-12-27, HeightFrame): sqrtf's value on ordinary
     numbers, and one real update of Mario.
     GOAL 1 needs them only because the object rows above may now ASSUME the
     rule: without it the free slot of a spawn could still be named *)
  Hypothesis Hsqrtf_val : SqrtIeee.sqrtf_ieee.

  (* THE CAPSTONE: GOAL 1 over GOAL 2's real frame *)
  Theorem noA_never_flying_frame_linked12 :
    forall (init : mem) (is : list mem) (m : mem),
      mem_ok_lp bm MWF init -> Phi init -> PlatformKeep.plat_still lp init -> OWl init ->
      HoldReal.lid_rule lp bm bc oc0 SafeB init ->
      Forall (fun i => PollFlank.pif_a_real (lp_ge lp) i = false) is ->
      reachable mem mem (HeightFrame.frame_step lp bm MWF Phi OWl) init is m ->
      ~ mem_flying_lp bm m.
  Proof.
    intros init is m Hok Hphi Hst How Hh HA Hr.
    apply (mem_ok_not_flying_lp bm MWF m).
    exact (proj1 (HeightFrame.wmotr_noA_run_ok_linked12 lp H12 bm bc oc0 SafeB HSafeB_syms
                    Hbm_sym Hbc_sym Hoc0 Hls Hdma_floor Hdma_anim Hsqrtf Hsqrtf_float
                    Hcam_phi
                    Hobj_cou_t Hobj_cou_nt Hobj_turns
                    Hcam_ow_res Hsqrtf_val
                    init is m Hok Hphi Hst How Hh HA Hr)).
  Qed.
End NoAImpliesNoFlyFrame.

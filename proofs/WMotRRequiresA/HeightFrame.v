(* spine-root: the GOAL-2 capstone -- a no-A run keeps Mario's height
   (MarioState.pos[1]) at or below YMAX, over the composed real game frame
   whose Mario-action segment is GOAL 1's proved frame on any twelve-TU link. *)
(* ======================================================================= *)
(* GOAL 2 on the spine: the HEIGHT FRAME.                                   *)
(* (promoted from playground/CompositionFrame.v, T0; plan =                 *)
(*  docs/goal2-real-frame-plan.md, strategy = docs/goal2-strategy-v2-*.md)  *)
(*                                                                          *)
(* WHAT IT SAYS.  One game frame is a composition of five segments:         *)
(*   seg_input    the controller poll (the player's input lands here),      *)
(*   seg_platform apply_mario_platform_displacement,                        *)
(*   seg_action   ONE real eval_funcall of execute_mario_action over lp     *)
(*                -- GOAL 1's step relation, verbatim,                      *)
(*   seg_level_pre / seg_level_post  the real play_mode_normal's slices     *)
(*                before / after area_update_objects (LevelFlank),          *)
(*   seg_rest     the rest of update_objects + gfx (non-Mario).             *)
(* For a height invariant Phi that implies pos[1] <= YMAX: a run that       *)
(* starts GOAL-1-well-formed and in Phi, in which the controller hardware's *)
(* reply shows A on no live port every frame (PollFlank.pif_a_real; the     *)
(* real poll, walked, turns that into A neither pressed nor held), keeps    *)
(* Mario's height <= YMAX forever.                                          *)
(*                                                                          *)
(* WHAT IS PROVED.  seg_action preserving GOAL 1's invariant is NOT         *)
(* assumed: it is NoAImpliesNoFlyTwelve.frame_ok_linked12, on exactly       *)
(* GOAL 1's assumed surface (copied into the last section).  The            *)
(* composition glue is proved.                                              *)
(*                                                                          *)
(* WHAT IS OPEN -- every row is meant to be TRUE of the real game (no       *)
(* forall over states the game never produces; see the comment on each):    *)
(*   Phi             CONCRETE (HeightInvariant.height_invariant): the height budget *)
(*                   y + credit <= 2424 + 372 over real MarioState cells    *)
(*                   and gfx.pos[1].  Its whitelist R_noA is a parameter.   *)
(*                   Hphi_y is PROVED, YMAX = 2796.                         *)
(*   the crux        "one real execute_mario_action keeps Phi" is a LEMMA   *)
(*                   (seg_action_phi): every move's budget arithmetic is    *)
(*                   PROVED in binary32 (HeightMoveCatalog.chain_keeps_budget); open: *)
(*     Hframe_stays_noA  the frame keeps the action in R_noA,               *)
(*     Hframe_is_move_chain     the frame's effect on the cells is a chain of *)
(*                     HeightMoveCatalog moves (the T3 value walk),         *)
(*     Hframe_keeps_world  the frame keeps the WMotR world (WMotRWorld.v),  *)
(*                     which the run carries next to Phi (PhiW)             *)
(*     (the level data -- floor gap, poles -- is PROVED, WMotRLevel.v)      *)
(* and the flank SPECS are labeled trust: each states what that phase of    *)
(* the real game does -- y / action loads as the censuses found them, and   *)
(* that it carries GOAL 1's MWF and Phi.  (Stating the carries as separate  *)
(* forall-rows over every memory matching the load clauses would be FALSE:  *)
(* an adversarial post-memory breaks MWF elsewhere.)                        *)
(*                                                                          *)
(* YMAX is a parameter.  docs/goal2-phi.md instantiates it as H* + 372      *)
(* (slide-kick bounce apex; E3's 273 was wrong); red coin #2 (y = 3140) is  *)
(* out of reach iff                                                         *)
(* YMAX < 3140 - 160 (hitbox height).  K = H* = 2424 is the wing-cap box    *)
(* top (2320 + 2 * 52, the box's x2 scale), from WMotRLevel's data.         *)
(* ======================================================================= *)

From Coq Require Import ZArith List Reals Lia.
From Flocq Require Import Binary.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory
  Globalenvs Ctypes Clight ClightBigstep Linking.
From SM64.Generated Require mario mario_actions_stationary
  mario_actions_moving mario_actions_airborne mario_actions_submerged
  mario_actions_cutscene mario_actions_automatic mario_actions_object
  interaction behavior_actions level_update mario_step camera audio_external.
From SM64.Proofs Require Import Flying Taint ActionValue ActionValueFrame ReachableRun
  RealFrameValue RealFrameLinked AGates SymbolicLinking FieldNonInterference.
From SM64.Proofs Require Import CensusV2 EngineV2Consumer.
From SM64.Proofs Require Import MWFReal RestSurface FloorsSurface
  OutParamSurface RetSurface StationaryLeafSurface MovingLeafSurface
  ObjectLeafSurface CutsceneLeafSurface WindSurface WarpSurface
  FloorsLeafSurface.
From SM64.Proofs Require Import LinkedTwelve SpawnInit InitMemSat.
From SM64.Proofs Require SpawnBodies CameraBodies.
From SM64.Proofs Require Import NoAImpliesNoFlyLinked NoAImpliesNoFlyTwelve.
From SM64.Proofs Require Import FrameCalls FrameSplit AirSplit AutoSplit.
From SM64.Proofs.WMotRRequiresA Require Import ProRows NaSplit.
From SM64.Proofs.WMotRRequiresA Require MovLeaves StatLeaves IntLeaves.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld FfRow AhwRow KbRow FpuFloor ExtInert.
From SM64.Proofs.WMotRRequiresA Require PoleXc PoleCasesT LsContract AudioInv.
From SM64.Proofs.WMotRRequiresA Require RenderFlank RenderKeep AnimWorld PlatformKeep PollFlank.
From SM64.Proofs.WMotRRequiresA Require LevelGvars LevelFlank LevelKeep PollKeep MidKeep CamRows MplatKeep ClearKeep ObjStores.
From SM64.Proofs.WMotRRequiresA Require ObjPhase ObjWorld ObjLoop ObjStepSplit BhvVM UnloadKeep UnloadRows UnloadPc UnloadSi.
From SM64.Proofs.WMotRRequiresA Require CollSlots CollWalk DebugKeep BlindKeep BhvStep ObjStep StepAct SpawnRow NvTab StarLink.
From SM64.Generated Require object_list_processor area platform_displacement.
From SM64.Proofs Require OsDmaFloor LptBody ObjExtBodies UpdateCameraBody.
From SM64.Proofs Require Import HeightInvariant HeightBudgetArith HeightMoveCatalog WMotRLevel
  WMotRWorld NoAActions.
Import ListNotations.

(* -----------------------------------------------------------------------  *)
(* The tracked y cell, pinned against the generated AST: pos is at byte     *)
(* offset 60 of MarioState (vm-computed from mario.prog's own composite     *)
(* env, like GOAL 1's action @ 12), so pos[1] is at 64.                     *)
(* -----------------------------------------------------------------------  *)
Lemma mario_pos_offset_concrete :
  field_offset (prog_comp_env mario.prog) mario._pos mario_state_members
    = Errors.OK (60, Full).
Proof. vm_compute. reflexivity. Qed.

Definition POSY : Z := 64.   (* pos base 60 (pinned above) + 4 for index 1 *)

(* ACT_READING_NPC_DIALOG as clightgen emitted it: the literal 536875782 in
   f_set_mario_npc_dialog's guard (generated/mario_actions_cutscene.v), the
   same literal as its set_mario_action argument and the dispatch-table
   labels -- the only object-side write to Mario's action cell in WMotR
   (docs/goal2-wmotr-behavior-census.md). *)
Definition ACT_READING_NPC_DIALOG : int := Int.repr 536875782.

Lemma dialog_action_not_tainted : not_tainted ACT_READING_NPC_DIALOG.
Proof. vm_compute. reflexivity. Qed.

Section HeightFrame.
  Variable lp : Clight.program.
  Variable bm : block.           (* Mario's MarioState block *)
  Variable MWF : mem -> Prop.    (* GOAL 1's carried invariant *)
  Variable Phi : mem -> Prop.    (* the height invariant (T3 defines it) *)
  Variable OW : mem -> Prop.     (* the object world (ObjWorld.obj_w on the link) *)

  Notation mem_ok := (mem_ok_lp bm MWF).

  (* a phase CARRIES the two invariants *)
  Definition carries (m m' : mem) : Prop :=
    (MWF m -> MWF m') /\ (Phi m -> Phi m').

  (* ===================================================================== *)
  (* 1. THE SEGMENT SPECS.  Every flank leaves the action cell alone        *)
  (*    (or, for seg_rest, sets it to the one grounded non-tainted value),  *)
  (*    which is what makes GOAL 1 transfer through the composition.        *)
  (* ===================================================================== *)

  (* seg_input: the controller poll, the REAL code (2026-10-23, PollFlank):
     game_init.c's loop runs osContStartReadData(&gSIEventMesgQueue) when a
     controller is plugged in (left disjunct: it is not), then
     audio_game_loop_tick() and select_gfx_pool() (MidKeep.mid_call, the
     real calls, 2026-10-26), then read_controller_inputs().  i is the memory
     read_controller_inputs starts from: its PIF image holds the reply bytes
     the HARDWARE delivered (OsDmaFloor.si_raw_dma_spec), which is what the
     no-A premise reads (PollFlank.pif_a_real); m0 is the post-poll memory.
     Every call is walked (Hsrd_ok / Hsrd_keep / Hmid_keep / Hpoll_ok below,
     all discharged on the link: GOAL 1's facts, A-freedom, and the Phi,
     plat_still and OW carries, PollKeep / MidKeep, from the calls' walked
     footprints).  No labeled premise. *)
  Definition seg_input_spec (m i m0 : mem) : Prop :=
    (exists i0, (i0 = m \/ PollFlank.srd_call lp m i0) /\ MidKeep.mid_call lp i0 i)
    /\ PollFlank.rci_call lp i m0.

  (* apply_mario_platform_displacement (platform_displacement.c, linked as
     the 45th TU): the call, plus the labeled premise its proved carries
     take (Mario's surfaces are not in D_8032FEC0's block).  Since
     2026-10-26 it is NOT a frame segment: it runs INSIDE the objects call
     below, as the real update_objects runs it, and its carries of mem_ok,
     Phi and the A-held bit are PROVED from the walked body (PlatformKeep,
     in HeightLinked12's discharge of the objects-phase platform row). *)
  Definition seg_platform_spec (m m' : mem) : Prop :=
    PlatformKeep.plat_call lp m m'.

  (* seg_objects: the OBJECTS phase, ONE real eval_funcall of area.c's
     area_update_objects (ObjPhase.objects_call, 2026-10-26) -- the call
     play_mode_normal makes between its two level slices.  Inside it the
     real update_objects runs clear_dynamic_surfaces, update_terrain_objects,
     apply_mario_platform_displacement, detect_object_collisions,
     update_non_terrain_objects (Mario's object's script reaches
     execute_mario_action there: GOAL 1's frame plus the crux fill that
     HOLE, mario_hole below), unload_deactivated_objects and
     update_mario_platform.  It replaces the old platform / action /
     seg_rest_spec trio: the spine now has the real frame order, and what
     the phase does is ONE ROW PER REAL CALLEE (the Hobj_* rows below).
     What the step states besides the call (labeled, as the old platform
     step did): at its start Mario's surfaces are not in D_8032FEC0's
     block. *)
  Definition seg_objects_spec (m m' : mem) : Prop :=
    ObjPhase.objects_call lp m m'.

  (* seg_level_pre / seg_level_post: the level phase, as the real
     play_mode_normal (level_update.c) cut at its area_update_objects call
     (2026-10-24, LevelFlank.level_pre_call / level_post_call: exec_stmt of
     the generated body's two slices; the PRE runs in PLAY_MODE_NORMAL).
     Their carries of mem_ok, the A-held bit, plat_still and Phi are PROVED
     from the walked slices (LevelKeep, discharging Hlvl_pre / Hlvl_post
     below); update_camera keeps mem_ok by the real camera.c
     (update_camera_ok_linked12), its Phi carry is the labeled row
     LevelKeep.cam_phi_row in HeightLinked12.  Phi's warp_w makes the PRE's
     warp_area / check_instant_warp no-ops; Mario's floor type (wmotr_world)
     rules out the instant and painting warps.  What the steps state besides
     the slice (labeled, TRUST 0.7): Mario's surfaces are not in a level
     global's block (RenderKeep.surf_apart, as for the render / platform
     steps).  The POST's end state FfWorld.warp_w is PROVED (2026-10-26,
     LevelWarp.tail_warp_w: initiate_delayed_warp and the play-mode switch
     walked from the real code, from warp_w at the tail's start, whose
     fifth clause excludes the credits ops). *)
  Definition seg_level_pre_spec (m m' : mem) : Prop :=
    LevelFlank.level_pre_call lp m m'.
  Definition seg_level_post_spec (m m' : mem) : Prop :=
    LevelFlank.level_post_call lp m m'.

  (* seg_rest: the render walk outside Mario's node (geo_process_root over
     the area's graph, before and after Mario's render call).  Since
     2026-10-26 the objects phase is no longer a seg_rest: it is the real
     area_update_objects call (seg_objects_spec).  The walk writes no
     MarioState cell but (in the left disjunct's sense) leaves y and the
     action alone, carries MWF and Phi, keeps gMarioPlatform's fact
     (PlatformKeep.plat_still; the render tail writes no object field and
     not gMarioPlatform) and the object world OW (it writes graph-node
     render fields, none of which obj_w reads).  Labeled (TRUST 0.7). *)
  Definition seg_rest_spec (m m' : mem) : Prop :=
    Mem.load Mfloat32 m' bm POSY = Mem.load Mfloat32 m bm POSY
    /\ (Mem.load Mint32 m' bm 12 = Mem.load Mint32 m bm 12
        \/ Mem.load Mint32 m' bm 12 = Some (Vint ACT_READING_NPC_DIALOG))
    /\ (Mem.valid_block m bm -> Mem.valid_block m' bm)
    /\ carries m m'
    /\ PlatformKeep.plat_still lp m'
    /\ (OW m -> OW m').

  (* seg_render: the render step on Mario's node (2026-10-22,
     rendering_graph_node.c linked as TU 35).  geo_process_object calls the
     real geo_set_animation_globals on &marioObj->header.gfx.animInfo
     (RenderFlank.render_call), which advances Mario's animFrame through
     graph_node.c's geo_update_animation_frame.  The left disjunct is a frame
     where Mario's node is not drawn.  GOAL 1's mem_ok carry through it is
     PROVED from its walked footprint (RenderFlank.render_mem_ok,
     discharging Hrender_ok below), and so is the Phi carry (2026-10-23,
     RenderKeep.render_keeps_phiw, discharging Hrender_phi below).  It is no
     longer an assumed carry; what the step states instead is narrower
     (RenderKeep.render_surf_apart, labeled trust): Mario's wall / ceiling /
     floor surfaces are not in one of the six gCurrAnim* globals' blocks the
     call writes.  In the game they are surface-pool surfaces; the frame
     world keeps them off the walk's regions but not off every global. *)
  Definition seg_render_spec (m m' : mem) : Prop :=
    m' = m \/ RenderFlank.render_call lp bm m m'.

  (* The game is still in WMotR: gCurrLevelNum (level_update.c, set only by
     the warp code from sWarpDest, :477/:502) holds LEVEL_WMOTR (pinned from
     the level's own script, WMotRLevel.level_wmotr_self_warp). *)
  Definition in_wmotr (m : mem) : Prop :=
    exists b, Genv.find_symbol (lp_ge lp) level_update._gCurrLevelNum = Some b
              /\ Mem.load Mint16signed m b 0 = Some (Vint (Int.repr LEVEL_WMOTR)).

  (* ===================================================================== *)
  (* 2. THE FRAME.  The per-frame input i is the memory after the SI       *)
  (*    request, whose PIF image holds the hardware's reply (GOAL 1's      *)
  (*    convention: the input IS the memory the frame reads it from).       *)
  (*    A frame that ends in another level is not a step: the run is ONE    *)
  (*    WMotR visit.  Leaving re-inits Mario elsewhere (the real game,      *)
  (*    experiments/oracle/ywatch.py: falling off sends Mario to the castle *)
  (*    grounds at y = 4500), and a new visit starts again at the entry     *)
  (*    warp, with the red coins and the star counter reloaded (TRUST 0.3). *)
  (* ===================================================================== *)
  (* play_mode_normal's order: the level PRE slice; area_update_objects
     (ONE real call: the objects phase, Mario's platform step and action
     inside it); the level POST slice; then the render: rest (the walk up
     to Mario's node) ; Mario's render call ; rest (the remaining walk).
     Since 2026-10-26 this is every PLAY_MODE_NORMAL frame, including
     frames in time stop (update_objects skips Mario's object there, and
     the objects call covers that: the hole is used zero times). *)
  Definition play_frame_step (i m m' : mem) : Prop :=
    exists m0 ma m3 m4 m5 m6,
      seg_input_spec m i m0
      /\ seg_level_pre_spec m0 ma
      /\ seg_objects_spec ma m3
      /\ seg_level_post_spec m3 m4
      /\ seg_rest_spec m4 m5
      /\ seg_render_spec m5 m6
      /\ seg_rest_spec m6 m'
      /\ in_wmotr m'.

  (* A frame where only the poll changes memory: a paused frame
     (play_mode_paused: no object update).  A frame outside
     PLAY_MODE_NORMAL other than this, e.g. the change-level frame after a
     warp out, is not a step: the run ends there. *)
  Definition idle_frame_step (i m m' : mem) : Prop :=
    exists m0, seg_input_spec m i m0 /\ m' = m0.

  Definition frame_step (i m m' : mem) : Prop :=
    play_frame_step i m m' \/ idle_frame_step i m m'.

  Variable YMAX : R.

  Definition y_le (m : mem) : Prop :=
    forall v, Mem.load Mfloat32 m bm POSY = Some (Vsingle v) ->
              (B2R _ _ v <= YMAX)%R.

  (* ---- the rows ------------------------------------------------------- *)

  (* GOAL 1's frame (discharged in the twelve-TU section below by
     frame_ok_linked12 -- NOT open). *)
  Hypothesis Hframe_action :
    forall m m', mem_ok m -> execute_mario_action_step_lp lp m m' -> mem_ok m'.

  (* the render call carries GOAL 1's mem_ok (discharged in the twelve-TU
     section below by RenderFlank.render_mem_ok -- NOT open). *)
  Hypothesis Hrender_ok :
    forall m m', mem_ok m -> RenderFlank.render_call lp bm m m' -> mem_ok m'.

  (* the render call carries Phi, given the step's surface premise
     (discharged in the twelve-TU section below by
     RenderKeep.render_keeps_phiw -- NOT open). *)
  Hypothesis Hrender_phi :
    forall m m', Phi m -> RenderFlank.render_call lp bm m m' ->
                 RenderKeep.render_surf_apart lp bm m -> Phi m'.

  (* ---- THE OBJECTS PHASE (2026-10-26, ObjPhase).  The real
     area_update_objects call keeps Pobj, PROVED (ObjPhase.objects_keep)
     from ONE ROW PER REAL CALLEE of update_objects (the callee list is
     computed from the generated body, ObjPhase.uo_callees_eq) and the
     body's own stores.  Pobj is what the frame carries into the phase:
     GOAL 1's mem_ok, Phi, A not held, gMarioPlatform's fact, the platform
     call's surface premise, and the object world.  Without the object
     world a stage row would quantify over phantom object lists.
     2026-12-25: gMarioPlatform's fact is carried only where the code needs
     it (ClearKeep.PFlag, default on): Pobn, Pobj without it, is what the
     stages between apply_mario_platform_displacement and
     update_mario_platform keep (ObjPhase 3c). ---- *)
  Definition Pobj {pf : ClearKeep.PFlag} (m : mem) : Prop :=
    mem_ok m /\ Phi m /\ a_down_real bm m = false /\ ClearKeep.plat_st lp m
    /\ RenderKeep.surf_apart lp bm PlatformKeep.plat_gvars m /\ OW m.

  Notation Pobn := (@Pobj ClearKeep.pf_off).
  Lemma Pobj_n : forall m, Pobj m -> Pobn m.
  Proof. intros m (A & B & C & _ & D). exact (conj A (conj B (conj C (conj I D)))). Qed.

  (* THE HOLE: what the objects phase may assume of each real
     execute_mario_action it reaches (bhv_mario_update, from Mario's
     object's script).  Filled below by GOAL 1's frame (Hframe_action) and
     the crux (Hseg_action_phi): mario_hole_filled.
     2026-12-24: it also asks that Mario's collided list holds pool slots
     (CollSlots; without it the mario_process_interactions row was false).
     Its consumers run it from Pobj, whose object world has the fact
     (CollWalk.coll_slots_obj_w). *)
  Definition mario_hole : Prop :=
    forall m m', mem_ok m -> Phi m -> a_down_real bm m = false -> CollSlots.coll_slots bm m ->
      execute_mario_action_step_lp lp m m' -> mem_ok m' /\ Phi m'.

  (* the link facts ObjPhase.objects_keep reads (PROVED in HeightLinked12:
     ObjPhase.clock_keeps, ObjPhase.auo_fun) *)
  Hypothesis Hobj_clock : forall Q,
    ObjPhase.call_keeps (lp_ge lp) Q object_list_processor._get_current_clock
    /\ ObjPhase.call_keeps (lp_ge lp) Q object_list_processor._get_clock_difference.
  Hypothesis Hobj_auo : forall bf fd,
    Genv.find_symbol (lp_ge lp) area._update_objects = Some bf ->
    Genv.find_funct (lp_ge lp) (Vptr bf Ptrofs.zero) = Some fd ->
    fd = Internal object_list_processor.f_update_objects.

  (* the frame block (update_objects' stack array cycleCounts[30]): FBo is
     what Pobj knows of a frame block; Pobj does not read a private one
     (ObjPhase.noref); the frame block allocated from a Pobj memory is one;
     no callee makes an allocated private block reachable. *)
  Variable FBo : block -> Prop.
  Hypothesis HFBo : forall b, FBo b -> Ple (Genv.genv_next (lp_ge lp)) b.
  Hypothesis Hobj_blind : forall b m m', FBo b -> Pobj m ->
    ObjPhase.noref (lp_ge lp) b m -> Mem.unchanged_on (fun b' _ => b' <> b) m m' -> Pobj m'.
  Hypothesis Hobj_fresh : forall m m1 b, Pobj m -> Mem.alloc m 0 240 = (m1, b) ->
    FBo b /\ ObjPhase.noref (lp_ge lp) b m /\ ObjPhase.noref (lp_ge lp) b m1.
  Hypothesis Hobj_noref : forall b f, In f ObjPhase.uo_callees ->
    ObjPhase.call_keeps (lp_ge lp) (ObjPhase.nrv (lp_ge lp) b) f.
  (* OPEN, the phase's own stores: update_objects' (cycleCounts[i],
     gTimeStopState, gNumRoomedObjects*, gCheckingSurfaceCollisionsForCamera,
     gObjectLists, gPrevFrameObjectCount) and area_update_objects'
     gAreaUpdateCounter++ *)
  Hypothesis Hobj_stores : forall b s, In (OBlk s) ObjPhase.uo_list -> FBo b ->
    ObjPhase.safeE (lp_ge lp) (fun m => Pobj m /\ ObjPhase.noref (lp_ge lp) b m) (ObjPhase.uo_env b) s.
  Hypothesis Hobj_stores_n : forall b s, In (OBlk s) ObjPhase.uo_list -> FBo b ->
    ObjPhase.safeE (lp_ge lp) (fun m => Pobn m /\ ObjPhase.noref (lp_ge lp) b m) (ObjPhase.uo_env b) s.
  Hypothesis Hobj_counter : forall le m t le' m' out, Pobj m ->
    exec_stmt function_entry2 (lp_ge lp) empty_env le m ObjPhase.auo_counter t le' m' out -> Pobj m'.
  (* OPEN, THE STAGE ROWS: each real callee of update_objects keeps Pobj.
     debug: debug.c's reset_debug_objectinfo / stub_debug_5 and
       try_print_debug_mario_object_info (sDebugPage boots 0: the print is
       off);
     surfaces: clear_dynamic_surfaces (the pools drop back to the static
       counts);
     terrain: update_terrain_objects, the list loop over the spawner and
       surface lists (the interpreter step per object, the ! boxes' and
       cannon lids' dynamic surfaces);
     collisions: detect_object_collisions;
     nonterrain: update_non_terrain_objects, the list loop over the other
       lists in sObjectListUpdateOrder (the interpreter step per object,
       the natives its scripts call -- the 45 natives ObjSpawn's walk does
       not cover, ObjSpawn.spawn_uncovered_count -- and Mario's object,
       where the HOLE is used);
     unload: unload_deactivated_objects;
     mplat: update_mario_platform (gMarioPlatform := the object of Mario's
       floor, or NULL: plat_still is its claim). *)
  Hypothesis Hobj_debug :
    ObjPhase.call_keeps (lp_ge lp) Pobj object_list_processor._reset_debug_objectinfo
    /\ ObjPhase.call_keeps (lp_ge lp) Pobj object_list_processor._stub_debug_5
    /\ ObjPhase.call_keeps (lp_ge lp) Pobj object_list_processor._try_print_debug_mario_object_info.
  (* THE STAGED SURFACE FACT (2026-11-02, ObjPhase 3b): Robj is what
     clear_dynamic_surfaces leaves for update_terrain_objects (on the link
     ObjWorld.post_clear: the surface counter back at NS, or a time stop);
     the window between them (get_clock_difference and the cycleCounts[2]
     store into update_objects' frame block) keeps it, since it reads only
     symbol blocks (Hobj_R_store; PROVED on the link,
     ObjWorld.post_clear_store).  FOUND 2026-11-02: the terrain row with
     one invariant (call_keeps Pobj) is false -- at a counter of NS + 88
     with no time stop a box adds 12 more surfaces -- so the clear's row
     yields Pobj /\ Robj and the terrain row assumes it. *)
  Variable Robj : mem -> Prop.
  Hypothesis Hobj_R_store : forall ch m b ofs v m', Ple (Genv.genv_next (lp_ge lp)) b -> Robj m ->
    Mem.store ch m b ofs v = Some m' -> Robj m'.
  Hypothesis Hobj_surfaces :
    ObjPhase.call_rel (lp_ge lp) Pobj (fun m => Pobj m /\ Robj m) object_list_processor._clear_dynamic_surfaces.
  Hypothesis Hobj_terrain :
    ObjPhase.call_rel (lp_ge lp) (fun m => Pobj m /\ Robj m) Pobj object_list_processor._update_terrain_objects.
  Hypothesis Hobj_collisions : ObjPhase.call_keeps (lp_ge lp) Pobn object_list_processor._detect_object_collisions.
  Hypothesis Hobj_nonterrain :
    mario_hole -> ObjPhase.call_keeps (lp_ge lp) Pobn object_list_processor._update_non_terrain_objects.
  Hypothesis Hobj_unload : ObjPhase.call_keeps (lp_ge lp) Pobn object_list_processor._unload_deactivated_objects.
  Hypothesis Hobj_mplat : ObjPhase.call_rel (lp_ge lp) Pobn Pobj object_list_processor._update_mario_platform.
  (* the platform callee keeps Pobj (discharged in HeightLinked12 from the
     PROVED PlatformKeep carries and plat_keep_linked12 there) *)
  Hypothesis Hobj_platform :
    ObjPhase.call_keeps (lp_ge lp) Pobj object_list_processor._apply_mario_platform_displacement.

  (* OPEN, the object world through the other phases: the level slices and
     Mario's render call keep OW (they write no object list, no script /
     action / kind field, no red-coin or debug cell, and none of Mario's
     object pointers) *)
  Hypothesis Hlvl_ow : forall m m', mem_ok m -> Phi m -> OW m ->
    (seg_level_pre_spec m m' \/ seg_level_post_spec m m') -> OW m'.
  Hypothesis Hrender_ow : forall m m', Phi m -> OW m -> RenderFlank.render_call lp bm m m' -> OW m'.

  (* the level slices carry mem_ok, Phi (and the PRE slice the A-held bit
     and the platform fact) (discharged in the twelve-TU section below by
     LevelKeep, given the labeled camera row). *)
  Hypothesis Hlvl_pre :
    forall m m', mem_ok m -> Phi m -> seg_level_pre_spec m m' ->
      mem_ok m' /\ Phi m' /\ a_down_real bm m' = a_down_real bm m
      /\ (PlatformKeep.plat_still lp m -> PlatformKeep.plat_still lp m').
  Hypothesis Hlvl_post :
    forall m m', mem_ok m -> Phi m -> seg_level_post_spec m m' -> mem_ok m' /\ Phi m'.

  (* OPEN (T2 + T3, THE CRUX): one real execute_mario_action frame from a
     GOAL-1-well-formed state preserves the height invariant.  The
     ballistic value walk (paqs `pos[1] += vel[1]/4`, bounded by the Flocq
     brick T2; launches reset Pot to floor + budget; attach via the
     find_floor value contract). *)
  Hypothesis Hseg_action_phi :
    forall m m', mem_ok m -> Phi m -> a_down_real bm m = false -> CollSlots.coll_slots bm m ->
                 execute_mario_action_step_lp lp m m' -> Phi m'.

  (* OPEN (immediate once Phi is defined): the invariant bounds the height. *)
  Hypothesis Hphi_y : forall m, Phi m -> y_le m.

  (* the surface premise of the flank keeps, from the invariant (discharged
     in the twelve-TU section below by RenderKeep.phiw_surf_apart: design
     B's FfWorld.ff_Spl puts Mario's FLOOR past every global (floor-only
     since 2026-11-08; surf_apart is floor-only too) -- NOT open) *)
  Hypothesis Hphi_sa : forall Xs m, Phi m -> RenderKeep.surf_apart lp bm Xs m.

  (* the controller poll's two real calls carry GOAL 1's mem_ok, and the
     poll leaves Mario's controller A-free when the hardware's reply shows A
     on no live port (discharged in the twelve-TU section below by
     PollFlank.srd_ok / PollFlank.poll_ok -- NOT open). *)
  Hypothesis Hsrd_ok :
    forall m i, mem_ok m -> PollFlank.srd_call lp m i -> mem_ok i.
  (* ... and carry the frame boundary's Phi, platform fact and object world
     (discharged below by PollKeep.srd_keeps / rci_keeps -- NOT open) *)
  Hypothesis Hsrd_keep :
    forall m i, PollFlank.srd_call lp m i -> Phi m ->
      Phi i /\ (PlatformKeep.plat_still lp m -> PlatformKeep.plat_still lp i) /\ (OW m -> OW i).
  (* audio_game_loop_tick ; select_gfx_pool (discharged below by
     MidKeep.mid_keeps -- NOT open) *)
  Hypothesis Hmid_keep :
    forall m i, MidKeep.mid_call lp m i -> mem_ok m -> Phi m ->
      (mem_ok i /\ Phi i) /\ (PlatformKeep.plat_still lp m -> PlatformKeep.plat_still lp i)
      /\ (OW m -> OW i).
  Hypothesis Hpoll_ok :
    forall i m0, mem_ok i -> Phi i -> PollFlank.pif_a_real (lp_ge lp) i = false ->
      PollFlank.rci_call lp i m0 ->
      (mem_ok m0 /\ a_used_real bm m0 = false /\ Phi m0)
      /\ (PlatformKeep.plat_still lp i -> PlatformKeep.plat_still lp m0) /\ (OW i -> OW m0).

  (* ---- proved glue ------------------------------------------------------ *)

  Lemma action_sat_load_eq :
    forall Q m m',
      Mem.load Mint32 m' bm 12 = Mem.load Mint32 m bm 12 ->
      action_sat Q m bm -> action_sat Q m' bm.
  Proof. intros Q m m' Heq Hsat v Hl. apply Hsat. congruence. Qed.

  Lemma action_sat_load_eq_or_val :
    forall Q v0 m m',
      (Mem.load Mint32 m' bm 12 = Mem.load Mint32 m bm 12
       \/ Mem.load Mint32 m' bm 12 = Some (Vint v0)) ->
      Q v0 -> action_sat Q m bm -> action_sat Q m' bm.
  Proof.
    intros Q v0 m m' [Heq | Heq] Hv0 Hsat v Hl.
    - apply Hsat. congruence.
    - rewrite Heq in Hl. injection Hl as Hveq. subst v. exact Hv0.
  Qed.

  (* an action-load-inert flank (input / platform) carries mem_ok *)
  Lemma inert_flank :
    forall m m',
      Mem.load Mint32 m' bm 12 = Mem.load Mint32 m bm 12 ->
      (Mem.valid_block m bm -> Mem.valid_block m' bm) ->
      (MWF m -> MWF m') ->
      mem_ok m -> mem_ok m'.
  Proof.
    intros m m' Ha Hv Hmwf (Hv0 & Hs0 & Hm0).
    split; [ exact (Hv Hv0) | split ].
    - exact (action_sat_load_eq not_tainted m m' Ha Hs0).
    - exact (Hmwf Hm0).
  Qed.

  (* a seg_rest phase carries mem_ok *)
  Lemma rest_ok : forall m m', seg_rest_spec m m' -> mem_ok m -> mem_ok m'.
  Proof.
    intros m m' (_ & Har & Hvr & (Hmr & _) & _) (Hv & Hs & Hm).
    split; [ exact (Hvr Hv) | split ].
    - exact (action_sat_load_eq_or_val not_tainted ACT_READING_NPC_DIALOG
               m m' Har dialog_action_not_tainted Hs).
    - exact (Hmr Hm).
  Qed.

  (* ===================================================================== *)
  (* 3. ONE FRAME: an A-free frame preserves mem_ok AND Phi (and, at the    *)
  (*    frame boundary, the platform fact PlatformKeep.plat_still).          *)
  (* ===================================================================== *)
  Definition fb_ok (m : mem) : Prop :=
    mem_ok m /\ Phi m /\ PlatformKeep.plat_still lp m /\ OW m.

  (* the poll: when the hardware's reply shows A on no live port, the real
     poll keeps the boundary facts, and A is not held after it *)
  Lemma input_ok : forall i m m0,
      PollFlank.pif_a_real (lp_ge lp) i = false -> fb_ok m -> seg_input_spec m i m0 ->
      fb_ok m0 /\ a_down_real bm m0 = false.
  Proof.
    intros i m m0 HP (Hok & Hphi & Hst & How) ((i0 & Hsrd & Hmid) & Hrci).
    assert (Hi0 : mem_ok i0 /\ Phi i0 /\ PlatformKeep.plat_still lp i0 /\ OW i0).
    { destruct Hsrd as [-> | Hsrd]; [ exact (conj Hok (conj Hphi (conj Hst How))) | ].
      destruct (Hsrd_keep m i0 Hsrd Hphi) as (Hphii & Hsti & Howi).
      exact (conj (Hsrd_ok m i0 Hok Hsrd) (conj Hphii (conj (Hsti Hst) (Howi How)))). }
    destruct Hi0 as (Hok0' & Hphi0' & Hst0' & How0').
    destruct (Hmid_keep i0 i Hmid Hok0' Hphi0') as ((Hoki & Hphii) & Hsti' & Howi').
    pose proof (Hsti' Hst0') as Hsti. pose proof (Howi' How0') as Howi.
    destruct (Hpoll_ok i m0 Hoki Hphii HP Hrci) as ((Hok0 & HU & Hphi0) & Hst0 & How0).
    destruct (a_used_real_false bm m0 HU) as (_ & HD).
    exact (conj (conj Hok0 (conj Hphi0 (conj (Hst0 Hsti) (How0 Howi)))) HD).
  Qed.

  (* the level PRE slice *)
  Lemma pre_ok : forall m0 ma,
      fb_ok m0 -> a_down_real bm m0 = false -> seg_level_pre_spec m0 ma ->
      fb_ok ma /\ a_down_real bm ma = false.
  Proof.
    intros m0 ma (Hok & Hphi & Hst & How) HD Hpre.
    destruct (Hlvl_pre m0 ma Hok Hphi Hpre) as (Hok' & Hphi' & HD' & Hst').
    pose proof (Hlvl_ow m0 ma Hok Hphi How (or_introl Hpre)) as How'.
    rewrite HD in HD'. exact (conj (conj Hok' (conj Hphi' (conj (Hst' Hst) How'))) HD').
  Qed.

  (* THE HOLE, filled: GOAL 1's frame and the crux *)
  Lemma mario_hole_filled : mario_hole.
  Proof.
    intros m m' Hok Hphi HD Hsl Hst.
    exact (conj (Hframe_action m m' Hok Hst) (Hseg_action_phi m m' Hok Hphi HD Hsl Hst)).
  Qed.

  (* the objects phase: the real area_update_objects call *)
  Lemma objects_ok : forall ma m3,
      fb_ok ma -> a_down_real bm ma = false -> seg_objects_spec ma m3 ->
      mem_ok m3 /\ Phi m3 /\ PlatformKeep.plat_still lp m3 /\ OW m3.
  Proof.
    intros ma m3 (Hok & Hphi & Hst & How) HD Hc.
    pose proof (Hphi_sa PlatformKeep.plat_gvars ma Hphi) as Hsa.
    destruct (ObjPhase.objects_keep lp Hobj_clock Hobj_auo Pobj Pobn Pobj_n Robj Hobj_R_store
                FBo HFBo Hobj_blind Hobj_fresh Hobj_noref Hobj_stores Hobj_stores_n Hobj_counter
                Hobj_debug Hobj_surfaces Hobj_terrain Hobj_platform Hobj_collisions
                (Hobj_nonterrain mario_hole_filled) Hobj_unload Hobj_mplat
                ma m3 (conj Hok (conj Hphi (conj HD (conj Hst (conj Hsa How))))) Hc)
      as (Hok' & Hphi' & _ & Hst' & _ & How').
    exact (conj Hok' (conj Hphi' (conj Hst' How'))).
  Qed.

  (* the tail: the level POST slice, rest, Mario's render call, rest *)
  Lemma tail_ok : forall m3 m4 m5 m6 m',
      mem_ok m3 -> Phi m3 -> OW m3 ->
      seg_level_post_spec m3 m4 -> seg_rest_spec m4 m5 ->
      seg_render_spec m5 m6 -> seg_rest_spec m6 m' -> fb_ok m'.
  Proof.
    intros m3 m4 m5 m6 m' Hok3 Hphi3 How3 Hpost Hrest Hrnd Hrest2.
    destruct (Hlvl_post m3 m4 Hok3 Hphi3 Hpost) as (Hok4 & Hphi4).
    pose proof (Hlvl_ow m3 m4 Hok3 Hphi3 How3 (or_intror Hpost)) as How4.
    (* rest, Mario's render call, rest *)
    pose proof (rest_ok m4 m5 Hrest Hok4) as Hok5.
    pose proof (proj2 (proj1 (proj2 (proj2 (proj2 Hrest)))) Hphi4) as Hphi5.
    pose proof (proj2 (proj2 (proj2 (proj2 (proj2 Hrest)))) How4) as How5.
    assert (Hok6 : mem_ok m6 /\ Phi m6 /\ OW m6)
      by (destruct Hrnd as [-> | Hrc];
          [ exact (conj Hok5 (conj Hphi5 How5))
          | exact (conj (Hrender_ok m5 m6 Hok5 Hrc)
                     (conj (Hrender_phi m5 m6 Hphi5 Hrc (Hphi_sa _ m5 Hphi5)) (Hrender_ow m5 m6 Hphi5 How5 Hrc))) ]).
    destruct Hok6 as (Hok6 & Hphi6 & How6).
    split; [ | split; [ | split ] ].
    - exact (rest_ok m6 m' Hrest2 Hok6).
    - exact (proj2 (proj1 (proj2 (proj2 (proj2 Hrest2)))) Hphi6).
    - exact (proj1 (proj2 (proj2 (proj2 (proj2 Hrest2))))).
    - exact (proj2 (proj2 (proj2 (proj2 (proj2 Hrest2)))) How6).
  Qed.

  Theorem frame_step_ok :
    forall i m m',
      PollFlank.pif_a_real (lp_ge lp) i = false ->
      fb_ok m ->
      frame_step i m m' ->
      fb_ok m'.
  Proof.
    intros i m m' HU Hfb
      [ (m0 & ma & m3 & m4 & m5 & m6 & Hin & Hpre & Hobj & Hpost & Hrest & Hrnd & Hrest2 & _)
      | (m0 & Hin & ->) ].
    - (* a PLAY_MODE_NORMAL frame: poll, PRE, objects (Mario inside), POST, render *)
      destruct (input_ok i m m0 HU Hfb Hin) as (Hfi & HD).
      destruct (pre_ok m0 ma Hfi HD Hpre) as (Hfa & HDa).
      destruct (objects_ok ma m3 Hfa HDa Hobj) as (Hok3 & Hphi3 & _ & How3).
      exact (tail_ok m3 m4 m5 m6 m' Hok3 Hphi3 How3 Hpost Hrest Hrnd Hrest2).
    - (* an idle frame: only the poll *)
      exact (proj1 (input_ok i m m0 HU Hfb Hin)).
  Qed.

  (* ===================================================================== *)
  (* 4. THE RUN: a no-A run keeps y <= YMAX (and GOAL 1's invariant).       *)
  (* ===================================================================== *)
  Theorem noA_run_height_bound :
    forall (init : mem) (is : list mem) (m : mem),
      mem_ok init -> Phi init -> PlatformKeep.plat_still lp init -> OW init ->
      Forall (fun i => PollFlank.pif_a_real (lp_ge lp) i = false) is ->
      reachable mem mem frame_step init is m ->
      mem_ok m /\ y_le m.
  Proof.
    intros init is m Hok Hphi Hst How HA Hr.
    destruct (reachable_preserves_Phi mem mem (PollFlank.pif_a_real (lp_ge lp)) frame_step fb_ok
                (fun i s s' Ha Hs Hst => frame_step_ok i s s' Ha Hs Hst)
                init is m Hr (conj Hok (conj Hphi (conj Hst How))) HA) as (Hok' & Hphi' & _).
    exact (conj Hok' (Hphi_y m Hphi')).
  Qed.

  (* the same run keeps the object world *)
  Theorem noA_run_ow :
    forall (init : mem) (is : list mem) (m : mem),
      mem_ok init -> Phi init -> PlatformKeep.plat_still lp init -> OW init ->
      Forall (fun i => PollFlank.pif_a_real (lp_ge lp) i = false) is ->
      reachable mem mem frame_step init is m ->
      OW m.
  Proof.
    intros init is m Hok Hphi Hst How HA Hr.
    destruct (reachable_preserves_Phi mem mem (PollFlank.pif_a_real (lp_ge lp)) frame_step fb_ok
                (fun i s s' Ha Hs Hst => frame_step_ok i s s' Ha Hs Hst)
                init is m Hr (conj Hok (conj Hphi (conj Hst How))) HA) as (_ & _ & _ & How').
    exact How'.
  Qed.

End HeightFrame.

(* ======================================================================= *)
(* 5. THE TWELVE-TU CAPSTONE.  The seg_action row is DISCHARGED by GOAL 1:  *)
(* frame_ok_linked12, on GOAL 1's assumed surface -- copied verbatim from   *)
(* NoAImpliesNoFlyTwelve (same statements, same trust; see that file for    *)
(* the per-row commentary).  What GOAL 2 adds is only the flank rows and    *)
(* the y rows of the HeightFrame section.                                   *)
(* ======================================================================= *)
Section HeightLinked12.
  Variable lp : Clight.program.

  (* THE structural premise: lp is a link of the twelve generated TUs. *)
  Hypothesis H12 : linked12 lp.

  Variable bm : block.    (* Mario's MarioState block *)
  Variable bc : block.    (* the controller struct's block *)
  Variable oc0 : ptrofs.  (* the controller struct's offset within bc *)
  Variable SafeB : block -> Prop.  (* blocks the pointer chase can reach *)

  Notation MWF := (MWF_real lp bm bc oc0 SafeB).

  (* ---- the surviving assumed surface: identical statements to the
     real_mwf capstone's rows (see NoAImpliesNoFlyLinked.v for the
     per-row commentary); ONLY the 12 LO_* pins and Hrest_ext_only are
     absent -- those are now theorems of LinkedTwelve. ---- *)

  (* task #92 tail: Hbc_bm and Hbc_sym are no longer assumed here -- the
     real_mwf capstone DERIVES both internally from the faithful spawn
     condition (Hspawn), so they are absent from this consolidated surface. *)
  (* P5 SLICE 3: ONE consolidated SafeB honest-boundary row + the faithful
     spawn condition REPLACE the eight scattered SafeB rows (HSafeB_not_bm,
     HSafeB_not_bc, the five ~SafeB conjuncts of the *_blk rows, Hsfam_safe).
     The real_mwf capstone derives all eight internally (SpawnInit exports).
     HSafeB_syms (SpawnInit.SafeB_syms_ok): on the linked symbol table SafeB
     avoids SpawnInit.non_safeb_syms (gMarioStates, gControllers, gMarioState,
     gGlobalTimer, the handler / knockback tables, the stored globals) and
     contains sFloorAlignMatrix.  REPAIRED 2026-10-19: it was an iff pinning
     the symbol part to {sFloorAlignMatrix}, which made MWF false of every real
     post-init memory (init_mario_from_save_file stores &gMarioAnimsBuf,
     &gBodyStates[0], &gPlayerCameraState[0] into chase roots; objects point at
     behavior scripts).  Non-vacuous via SpawnInit.safeb_wit_sat. *)
  Hypothesis HSafeB_syms : SafeB_syms_ok lp SafeB.
  (* task #92 slice 6: Hspawn is NO LONGER assumed.  The `exists init,
     init_mem lp = Some init` conjunct of spawn_ok is now a THEOREM for every
     twelve-TU link (InitMemSat.linked12_init_mem, the certificate-shaped
     analogue of linked12_inhabited).  What remains are the three FAITHFUL
     instantiation choices pinning bm/bc/oc0 to the gMarioStates / gControllers
     symbol blocks and offset zero -- each itself provable from linked12
     (SpawnInit.spawn_symbols_resolve) but supplied here because bm/bc/oc0 are
     the capstone's free run-blocks.  From them + linked12_init_mem, Hspawn is
     DERIVED as a Lemma below.  Net: the last dischargeable bucket-B residual
     (init_mem existence) is removed from the assumed surface. *)
  Hypothesis Hbm_sym :
    Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm.
  Hypothesis Hbc_sym :
    Genv.find_symbol (lp_ge lp) mario._gControllers = Some bc.
  Hypothesis Hoc0 : oc0 = Ptrofs.zero.

  (* P5 SLICE 4: Hglob_valid is DISCHARGED at the real_mwf capstone (from the
     R0 nextblock-bound conjunct via glob_valid_of_nextbound), so it is no
     longer an assumed row here either. *)
  (* the dst-gated writer rows (dg): see NoAImpliesNoFlyLinked *)
  (* Hscp_mtxf_real: PROVED inside NoAImpliesNoFlyTwelve from the real
     mtxf_align_terrain_triangle body (MtxfBody), on Hsqrtf below. *)
  (* Hcsp_omfd_real / Hcsp_scale_real / Hcsp_osh_real: PROVED inside
     NoAImpliesNoFlyTwelve from the real object_helpers.c bodies
     (ObjHelpersBodies), no longer rows. *)
  (* Hcsp_scm_real (set_camera_mode's arg0-gated call row) is DERIVED in
     NoAImpliesNoFlyTwelve from Hscm_body_real (2026-10-22): the call
     resolves to the real camera.c body and cs_gate's arg0 gate is wgate's
     T_scm arm.  No longer a row here.
     set_camera_mode reached from mario.c is a pinned rest case; its gated
     body row Hscm_body_real is PROVED in NoAImpliesNoFlyTwelve from the
     real camera.c body (CameraModeBody, 2026-10-23).  No longer a row. *)
  (* THE ONE OPEN AUDIO PREMISE of GOAL 1's surface (labeled, TRUST 4.1; the
     audio link, 2026-10-23): load_sequence (audio/load.c, not linked) keeps
     the carried facts.  GOAL 1's audio rows (Hpres_sta_ext, Hsss, the audio
     entries of the obj / cut / warp / floors lists) are PROVED from the real
     audio/external.c and sound_init.c bodies (AudioBodies).
     SCOPED (2026-11-02): its footprint half is AudioInv.ls_frame_ai (from an
     AudioInv memory the call changes only the ls_ids blocks and keeps
     AudioInv), no longer the unscoped LsContract.ls_frame (FALSE as
     stated).  PhiW's lvl_w carries AudioInv (FfWorld.aud_w), so the one
     frame call that reaches load_sequence on the spine
     (mario_update_hitbox_and_cap_model's cap music, NaSplit.hitbox_row)
     starts from it. *)
  Hypothesis Hls : AudioInv.ls_contract_ai lp bm (NoA_real bm) MWF.
  (* load_patchable_table: PROVED from its real memory.c body and dma_read's
     (LptBody), down to the libultra DMA calls, whose effect is the
     hardware/OS floor spec (OsDmaFloor, TRUST 3.5). *)
  Hypothesis Hdma_floor : OsDmaFloor.os_dma_floor.
  Lemma Hsma_real :
    DispatchKit.call_pres lp bm (NoA_real bm) MWF mario._set_mario_animation.
  Proof.
    exact (LptBody.sma_row_linked12 lp bm bc oc0 SafeB H12 HSafeB_syms
             (NoAImpliesNoFlyTwelve.Hspawn lp H12 bm bc oc0 Hbm_sym Hbc_sym Hoc0) Hdma_floor).
  Qed.
  Lemma Hsmawa_real :
    ActWriterSurface.call_pres_np3 lp bm (NoA_real bm) MWF mario._set_mario_anim_with_accel.
  Proof.
    exact (LptBody.smawa_row_linked12 lp bm bc oc0 SafeB H12 HSafeB_syms
             (NoAImpliesNoFlyTwelve.Hspawn lp H12 bm bc oc0 Hbm_sym Hbc_sym Hoc0) Hdma_floor).
  Qed.
  (* WL_exempt: PROVED 2026-10-22 (was a row, FALSE as stated: GOAL 1's
     WLExempt.wl_exempt_old_refuted); GOAL 1's export no longer takes it. *)
  (* Hpres_sta_ext and Hsss: PROVED 2026-10-23 (AudioBodies), no longer rows. *)
  (* memory.c's segment converters and the seven linked save_file.c /
     bhv_spawn_star entries are PROVED (NoAImpliesNoFlyTwelve.obj_ext_open_of2) *)
  (* Hpres_obj_ext_open2: GONE 2026-10-23 (random_float is walked since
     behavior_script.c joined the link, MenuBodies) *)
  (* Hpres_cut_ext_open2: GONE 2026-10-23 -- every any-argument cutscene
     entry is a linked body, walked (NoAImpliesNoFlyTwelve.cut_ext_open_of2;
     the seven ingame_menu.c entries in MenuBodies) *)
  (* Hgeo_real / Hocp_rai_real: PROVED inside NoAImpliesNoFlyTwelve from the
     real graph_node.c bodies (GraphNodeBodies), no longer rows. *)
  (* Hpres_floors_ext_open: GONE 2026-10-23 (raise_background_noise by
     AudioBodies; spawn_default_star by SpawnStarBody, obj_behaviors.c linked) *)
  (* Hcp_savefile_real: PROVED inside NoAImpliesNoFlyTwelve from the real
     save_file.c body (SaveFileBody), no longer a row. *)
  (* Hpres_warp_ext_open: GONE 2026-10-23 -- its list was empty since the
     audio link (NoAImpliesNoFlyTwelve.warp_ext_open_nil) *)
  (* Hret_unsafe REMOVED (task #99): the v2 engine no longer consumes any
     return-value row (it was dead plumbing / a latent vacuity -- see
     NoAImpliesNoFlyLinked). *)
  (* 2026-10-23 (the print link): the two print_text_fmt_int engine rows
     (Hext_action_ptfi / Hmwf_ext_ptfi) are GONE: print.c is linked and the
     body is proved (NoAImpliesNoFlyTwelve.Hptfi_body_real, PrintBodies). *)

  (* ---- GOAL 2's own rows.  Phi is CONCRETE (HeightInvariant.v): the height
     budget over real MarioState cells (+ gfx.pos[1]), K = 2424, A = 372.
     Hphi_y is a THEOREM (height_invariant_y).  The old crux row
     Hseg_action_phi ("one real execute_mario_action keeps Phi") is now a
     LEMMA (seg_action_phi below), from: the budget arithmetic of every
     move, PROVED (HeightMoveCatalog.chain_keeps_budget), the WMotR level data,
     PROVED (WMotRLevel.v), and
     two rows about what the real frame does. ---- *)
  (* R_noA is CONCRETE: the census whitelist (NoAActions.v, 73 actions) *)
  (* The run carries the height invariant AND the WMotR world invariant
     (WMotRWorld.v): without the world the rows below are false over
     phantom worlds (a BURNING floor, a quicksand depth, a held object). *)
  (* The animation DMA buffer: anim_apart (buffer block <> wall / ceil /
     floor block) was a conjunct until 2026-12-24.  Deleted: nothing read it,
     and it is false in the game, where one pool block holds the buffer and
     the surfaces (docs/anim-layout-plan.md).  Mario's
     object stays off the world (FrameSplit.mobj_apart, 2026-10-20):
     no surface lives in its block and a collided object is Mario's own or a
     whole Object away -- needed for the frame's own two stores to Mario's
     object (gfx flags, oInteractStatus), which FrameSplit PROVES.
     FOUND 2026-10-21: m->usedObj was unconstrained, so a HOLDING_POLE
     memory whose usedObj is a HIGH pole met every premise and
     set_pole_position put Mario above YMAX (same for IN_CANNON's seat).
     used_ok (WMotRWorld) carries: in a pole action usedObj is a low WMotR
     pole apart from Mario's object and vel[1] <= 0; in IN_CANNON it is a
     cannon base.  Outside those actions it says nothing. *)
  Definition PhiW (m : mem) : Prop :=
    height_invariant bm R_noA m /\ wmotr_world bm m /\ mobj_apart bm m
    /\ ffw (lp_ge lp) bm m /\ used_ok bm m
    (* the animation world (AnimWorld, 2026-10-23): the DMA table, gMarioAnims,
       the buffer, and in a pole action after the grab the animation state --
       what the real set_mario_animation reads on the pole *)
    /\ AnimWorld.anim_w (lp_ge lp) bm m
    (* the level cells (FfWorld.lvl_w, 2026-10-23): gCurrLevelNum = WMotR
       and sPlayingInfiniteStairs = 0 -- what play_infinite_stairs_music
       reads *)
    /\ lvl_w (lp_ge lp) m.
  Notation Phi := PhiW.

  (* the object world the run carries (ObjWorld.obj_w, 2026-10-26): the
     object lists are rings over the pool, Mario's object is in the player
     list and never freed, every listed object runs a live behavior at a
     script command inside it, with its action in its table's range, the
     red-coin and debug facts, and Mario's object pointers point at slots.
     Proved at the boot witness (StartSat). *)
  Notation OWl := (ObjWorld.obj_w (lp_ge lp) bm).
  Notation Pobjl := (Pobj lp bm MWF Phi OWl).
  (* without gMarioPlatform's fact (ClearKeep.PFlag off) *)
  Notation Pobnl := (@Pobj lp bm MWF Phi OWl ClearKeep.pf_off).

  (* LEVEL DATA -- now DEFINED from generated/ and PROVED (WMotRLevel.v):
     wmotr_floor / wmotr_pole / wmotr_cannon are read off WMotR's
     clightgen'd terrain, macro objects, level script and behavior scripts;
     no floor height lies in the moat (K, K + 622), every pole is low or out
     of reach, and both cannons seat Mario below K.  What remains
     trusted about them (find_floor returns heights of exactly these
     surfaces; which behaviors load collision) is TRUST.md 0.8 and lives
     in Hframe_is_move_chain, whose MoveChain mentions them. *)

  (* ---- THE FRAME ROWS, split at execute_mario_action's calls (2026-10-20).
     They used to be three whole-frame rows (Hframe_stays_noA,
     Hframe_keeps_world, Hframe_is_move_chain).  FrameSplit reads the real
     body (FrameCalls.cl over generated/mario.v: 17 `f(gMarioState)` calls,
     5 other calls, 2 stores to Mario's object) and PROVES the frame from:
       - GOAL 1's per-call mem_ok (frame_call_ok_linked12),
       - the two stores (gfx flags, oInteractStatus = 0), proved,
       - one row per call: the call keeps the frame world (FrameSplit.fworld:
         action in R_noA, the WMotR world, mobj_apart, A not
         held) and moves Phi's cells by a MoveChain.
     The rows are what the value walk discharges call by call (the airborne
     dispatcher first: act_freefall is FfRun.ff_move).

     OPEN (the action arm) inside each row: GOAL 1's engine at Qv := R_noA;
     target list docs/goal2-rnoa-census.md.  The A-not-held premise is
     load-bearing: with A held act_punching / act_move_punching enter
     ACT_JUMP_KICK (mario_actions_object.c:156, _moving.c:845), not in the
     whitelist.
     OPEN (the value walk): each call's effect on Phi's cells is a chain of
     HeightMoveCatalog moves.  Moves NOT modelled, so a row is false if they
     fire: hanging (A-gated), water, wind, shells, objects that grab or
     throw (absent in WMotR; E1/E3).
     OPEN (the world): every surface a call stores into m->wall/ceil/floor
     comes from WMotR's surfaces; nothing picks up or rides an object; the
     anim DMA stays in its own buffer.  Tethered by the write watch (TRUST.md
     5.4). ---- *)
  (* the f(gMarioState) calls other than the airborne dispatcher, STAGED
     (2026-10-21, FrameSplit.frame_stage): the dispatch's floor refresh is
     threaded through the body in order.  update_mario_inputs leaves the
     floor fresh (FfWorld.fresh: floorHeight is -11000 or a WMotR floor
     height within 241 of Mario's y, and the floor cell a pointer) OR NULL
     (since 2026-10-26, B'': out of bounds its second find_floor misses and
     it sets the DEATH warp; the earlier claim of fresh alone was FALSE
     there); mario_handle_special_floors and mario_process_interactions
     keep that; the real OOB guard then returns 0 on a NULL floor
     (FrameSplit.fc_null_returns, proved), so no dispatch runs in such a
     frame: Mario is frozen until the warp, and the non-Mario phases'
     carries never read the floor fact (ff_Wf is used only by the action
     rows and StartSat); each dispatcher, called with the
     floor fresh (every group since 2026-12-24, before only airborne and
     automatic), returns 0 (the loop ends) or leaves it fresh (the loop
     goes on with no new refresh).  These are claims of the rows (pre_of / post_of).
     Since 2026-10-21 BOTH dispatchers are apart (AutoSplit.
     seg_call_rows_naFA): the automatic dispatcher's row is PROVED
     (AutoSplit.aut_seg) from its prologue (Hair_pro), the store
     m->quicksandDepth = 0 (proved to keep mem_ok, the frame world, Phi's
     cells and fresh) and the per-case rows Hauto_case below.
     Since 2026-10-23 the row is SPLIT PER CALL (NaSplit.naFA_of_open):
     NaSplit.ema_calls_eq lists the 15 calls it covered; the ones in
     NaSplit.na_open stay assumed here, the others are PROVED from the
     generated bodies (NaSplit: set_submerged_cam_preset_and_spawn_bubbles,
     memory unchanged under R_noA; mario_execute_submerged_action, vacuous
     since each dispatcher's row now assumes the action is in its own
     group, FrameSplit.grp_ok, proved at the real switch; update_mario_health;
     since 2026-10-24 mario_reset_bodystate and update_mario_info_for_cam,
     with m->marioBodyState pinned to &gBodyStates[0] in FfWorld.ffw, and
     squish_mario_model, inside an object-side hole: Mario's object's
     gfx.scale, and sink_mario_in_quicksand, with Mario's gfx.throwMatrix
     pinned to NULL or sFloorAlignMatrix (ffw, region RFA).
     Since 2026-12-24 the moving dispatcher is split too (MovSplit.mov_row):
     its quicksand prologue, switch and epilogue are proved; assumed stay
     its cancels call and one row per live case (18) not in MvRow.mov_done,
     the cases proved by a walk of the real handler.  And so are the
     stationary, object and cutscene ones (StatSplit): 18, 2 and 12 cases.
     mario_process_interactions is proved whole (MpiSplit.mpi_row,
     2026-12-25). *)
  Hypothesis Hseg_na_open : na_open_rows lp bm MWF.
  (* the body's other calls, PATH-SENSITIVE since 2026-10-23 (FrameSplit.clw):
     only play_infinite_stairs_music() (unlinked, no arguments) is left
     (FrameSplit.ema_live_anys, computed).  FOUND (phantom forall): the row
     used to cover the linked spawn_wind_particles with ANY arguments from
     ANY fworld memory; its spawn_object pops gFreeObjectList, which fworld
     does not constrain, so a free-list head at the pole in usedObj let one
     call overwrite the pole's oPosY -- FALSE as stated.  Both wind blocks
     sit under `m->floor->type == 44 / 56` and wmotr_world's floor type is
     one of WMotR's ([5;10;21;55;0]): FrameSplit.guard_mem PROVES them dead
     (memory unchanged), so their four calls (spawn_wind_particles,
     play_sound, twice) carry no row. *)
  (* PROVED since 2026-10-23 (ProRows.seg_any_rows_proved): the real
     play_infinite_stairs_music, linked, only READS memory under lvl_w
     (gCurrLevelNum = LEVEL_WMOTR is not LEVEL_CASTLE, so shouldPlay = 0,
     and sPlayingInfiniteStairs = 0 already).  FOUND (phantom forall): the
     row quantified over every fworld memory, including ones with
     sPlayingInfiniteStairs = 1 (or the castle level), where the call
     stores the flag and enters the sequence player -- FALSE as stated.
     lvl_w is now carried by fworld and PhiW (from boot: StartSat). *)
  (* the airborne dispatcher, split per case (AirSplit, 2026-10-20): its two
     prologue calls, and each no-A action's handler called with the action
     cell = its label (11 cases: freefall, dive, the two air knockbacks, soft
     bonk, air-hit-wall, the two rollouts, butt-slide air, ground pound,
     slide kick).  The other 30 cases are dead under action_sat R_noA. *)
  (* the prologue keeps fresh (AirSplit.air_pro_rows); since 2026-10-21
     it also covers the automatic dispatcher's prologue call,
     check_common_automatic_cancels (same shape of claim) *)
  (* PROVED since 2026-10-23 (ProRows.air_pro_rows_proved): the real
     check_common_airborne_cancels / check_common_automatic_cancels (the
     water-plunge, squish and vertical-wind tests are false; then
     quicksandDepth = 0) and play_far_fall_sound (it writes only m->flags
     and play_sound's two queue globals).  FOUND (phantom forall): fresh_at (now fresh)
     did not pin m->waterLevel or INPUT_SQUISHED, so a memory with the
     water above Mario sent the cancels to ACT_WATER_PLUNGE (not in R_noA)
     -- FALSE as stated.  fresh now carries FfWorld.inputs_ok
     (waterLevel = -11000, no squish bit), which update_mario_inputs leaves
     and every row keeps. *)
  (* the automatic dispatcher, split per case (AutoSplit, 2026-10-21): each
     no-A action's handler called with the action cell = its label and the
     floor fresh, returning FALSE or leaving the floor fresh.  12 live cases
     (computed, AutoSplit.aut_case_list_eq): the six pole actions
     (GRAB_POLE_SLOW / FAST, CLIMBING_POLE, TOP_OF_POLE_TRANSITION,
     TOP_OF_POLE, HOLDING_POLE), the five ledge cases (LEDGE_GRAB,
     LEDGE_CLIMB_SLOW_1 / 2, LEDGE_CLIMB_DOWN, LEDGE_CLIMB_FAST) and
     IN_CANNON.  The other 5 cases (3 hangs, GRABBED, TORNADO_TWIRLING) are
     dead under action_sat R_noA.  A NEW hypothesis (27 -> 28) that is
     strictly narrower than what it replaces: the automatic dispatcher's
     whole row used to sit inside Hseg_call_na; now its prologue and store
     are proved and only these 12 handler calls stay assumed.
     Since 2026-10-22 GRAB_POLE_SLOW and GRAB_POLE_FAST are PROVED (PoleRow.
     pole_row: the real act_grab_pole_slow / _fast walked on the link,
     every outcome a RangedMove keeping the frame world and usedObj's pole
     facts); LEDGE_GRAB and LEDGE_CLIMB_DOWN are PROVED (LedgeRow.
     ledge_row: the real act_ledge_grab / _climb_down walked on the link,
     every outcome a RangedMove keeping the frame world, returning FALSE
     with the cells kept or letting go of the ledge into SOFT_BONK with
     the floor still fresh, FfWorld.fresh's slack); HOLDING_POLE is
     PROVED (PoleHold.holdcheck12; set_sound_moving_speed is its real
     body since 2026-10-23, SndXc).  Since 2026-10-22 LEDGE_CLIMB_SLOW_1 /
     _2 and LEDGE_CLIMB_FAST are PROVED (LedgeRow.aut_case_rest_ledge_climb:
     the real act_ledge_climb_slow / _fast walked on the link; their
     update_ledge_climb_camera stores land in the now-real
     gPlayerCameraState, the frame world's statusForCamera conjunct).
     Since 2026-10-22 IN_CANNON and CLIMBING_POLE are PROVED (CannonRow.
     aut_case_rest_climb_top: the real act_in_cannon walked once per WMotR
     cannon, Mario staying seated at y or at the seat oPosY + 350, with
     used_ok's cannon clause placing usedObj (cannon_pos_ok); the real
     act_climbing_pole walked with the pole kit, its climb polePos +
     stickY / 8.0f made finite by the path's find_ceil cast).
     Since 2026-10-23 ALL TWELVE cases are PROVED (PoleCasesT.
     aut_case_rows_T): the six pole actions are re-walked with Mario's REAL
     animation data (PoleRunT: set_mario_animation inline, the DMA table and
     gMarioAnims read, return_mario_anim_y_translation walked per frame), so
     TOP_OF_POLE_TRANSITION and TOP_OF_POLE -- whose set_pole_position adds
     the handstand animation's y translation -- are proved too; the frame
     world carries the animation state (AnimWorld.anim_w, in Phi / fworld)
     that those walks start from.  The premise this needs is below. *)
  (* TRUST 0.8(f), APPROVED: the PI DMA copies the ROM bytes of
     gMarioAnims into the animation buffer (OsDmaFloor.pi_dma_anim_spec;
     it replaced the hypothesis Hauto_rest, the two top-of-pole cases) *)
  Hypothesis Hdma_anim : OsDmaFloor.pi_dma_anim_spec.
  (* (find_ceil's height: formerly the open premise Hceil, which was FALSE
     as stated -- it allowed a dangling *pceil; now PROVED,
     CeilHeight.fc_height, from the walker's live-local pceil) *)
  (* the freefall case (FfRow, 2026-10-20): PROVED from the real
     act_freefall (FfRow.ff_row: the call keeps the frame world and moves
     Phi's cells by a MoveChain, from FfWorld.ffw, which PhiW / fworld
     carry).  The air-hit-wall case (AhwRow, 2026-10-20): PROVED from the
     real act_air_hit_wall (AhwRow.ahw_row: no A, so no wall kick; it stays,
     or bonks / knocks back with Phi's cells kept).  The soft-bonk and
     both air-knockback cases (KbRow, 2026-10-20): PROVED from the real
     handlers (common_air_knockback_step: an air step, a landing, or a wall
     bonk keeping the action).  The ground-pound case (GpRun, 2026-10-20):
     PROVED from the real act_ground_pound (the windup rise, or the fall's
     air step and its landing / wall).  The dive case (KbDv, 2026-10-20):
     PROVED from the real act_dive (the same air-step summary).  Both
     rollouts (RlRun, 2026-10-20): PROVED from the real handlers (the launch,
     then the air step).  Butt-slide air (BsRun, 2026-10-21): PROVED from
     the real act_butt_slide_air at ANY state (the bounce's stale
     floorHeight is refreshed by update_mario_inputs before the next
     dispatch; the case gets the fresh floor from frame_stage).  Slide kick
     (SkRun, 2026-10-21): PROVED from the real act_slide_kick at ANY state
     (the timer tick, then the FREEFALL gate or the air step at gravity 2:
     a landing, the bounce, a wall; past the bounce the step is
     S_sk_bounced, its vel gravity's exactly, AirMatch.vel_exc).  Every
     proved case also returns FALSE or leaves y / floorHeight untouched
     (RetOk.ret_ok, checked on each walk), so the floor stays fresh.  No
     other no-A case is left (KbRow.air_case_fns_in, computed). *)
  (* the walk's floor: the FPU floor (TRUST 3.5).  The audio premise
     Haudio is gone since 2026-10-23: play_sound and set_sound_moving_speed
     are the real audio/external.c bodies (SndXc). *)
  Hypothesis Hsqrtf : sqrtf_spec.
  Hypothesis Hsqrtf_float : sqrtf_float.

  (* ---- update_camera(gCurrentArea->camera) (camera.c:3011), for the
     level phase's camera call: the REAL call keeps GOAL 1's carried facts
     (UpdateCameraBody: 507 walked bodies, the CameraEvent / transition
     tables by type certificate; hud.c linked as TU 51; the dialog leaf
     set_mario_npc_dialog proved from its body, NpcDialogBody).  No
     premise beyond the section's existing floors (Hsqrtf, Hdma_floor,
     Hls). ---- *)

  Lemma update_camera_ok_linked12 : forall b fd m c t m' vres,
      Genv.find_symbol (lp_ge lp) camera._update_camera = Some b ->
      Genv.find_funct (lp_ge lp) (Vptr b Ptrofs.zero) = Some fd ->
      eval_funcall function_entry2 (lp_ge lp) m fd [c] t m' vres ->
      (forall bb oo, c = Vptr bb oo -> SafeB bb) ->
      mem_ok_lp bm MWF m -> mem_ok_lp bm MWF m'.
  Proof.
    intros b fd m c t m' vres Hs Hff Hev Hc Hok.
    exact (UpdateCameraBody.update_camera_pres lp H12 bm bc oc0 SafeB HSafeB_syms
             (NoAImpliesNoFlyTwelve.Hspawn lp H12 bm bc oc0 Hbm_sym Hbc_sym Hoc0)
             Hsqrtf Hdma_floor (proj1 Hls) b fd m c t m' vres Hs Hff Hev Hc Hok).
  Qed.

  (* the automatic dispatcher's cases: all twelve proved *)
  Lemma Hauto_case : aut_case_rows lp bm MWF.
  Proof.
    exact (PoleCasesT.aut_case_rows_T lp H12 Hdma_floor Hdma_anim bm Hbm_sym MWF).
  Qed.

  Lemma Hair_case : air_case_rows lp bm MWF.
  Proof.
    exact (air_case_rows_ff8 lp H12 Hdma_floor Hsqrtf Hsqrtf_float bm Hbm_sym MWF).
  Qed.

  Lemma call_facts :
    (forall m m', mem_ok_lp bm MWF m -> execute_mario_action_step_lp lp m m' ->
                  mem_ok_lp bm MWF m')
    /\ reach_value_preserves_reached_g not_tainted bm (lp_ge lp) (NoA_real bm) MWF
         (call_gate bm SafeB) (reached_v2 lp)
    /\ (forall m, MWF m -> gms_cond_lp lp m bm)
    /\ chase_safe_stmt bm SafeB MWF /\ store_safe_stmt lp bm SafeB MWF.
  Proof.
    exact (frame_call_ok_linked12 lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0
             Hsqrtf (proj1 Hls) Hdma_floor).
  Qed.

  Lemma air_leaves :
    forall fid f, mem_id fid AirborneSurface.airborne_callee_ids = true ->
      (prog_defmap mario_actions_airborne.prog) ! fid = Some (Gfun (Internal f)) ->
      body_pres lp (NoA_real bm) MWF bm f.
  Proof.
    exact (air_leaves_linked12 lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0
             Hsqrtf (proj1 Hls) Hdma_floor).
  Qed.

  Lemma auto_leaves :
    forall fid f, mem_id fid AutomaticSurface.automatic_callee_ids = true ->
      (prog_defmap mario_actions_automatic.prog) ! fid = Some (Gfun (Internal f)) ->
      body_pres lp (NoA_real bm) MWF bm f.
  Proof.
    exact (auto_leaves_linked12 lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0
             Hsqrtf (proj1 Hls) Hdma_floor).
  Qed.

  (* the per-call row, from NaSplit *)
  Lemma Hseg_call_na : seg_call_rows_naFA lp bm MWF.
  Proof.
    destruct call_facts as (_ & _ & Hgms & _).
    exact (naFA_of_open lp H12 bm MWF Hgms (proj2 Hls) Hbm_sym
             (fun m0 HM => mwf_real_ctl lp bm bc oc0 SafeB m0 HM)
             (mwf_window_linked12 lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0)
             (MovLeaves.mov_leaves_linked12 lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0
                Hsqrtf (proj1 Hls) Hdma_floor)
             (StatLeaves.sta_leaves_linked12 lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0
                Hsqrtf (proj1 Hls) Hdma_floor)
             (StatLeaves.obj_leaves_linked12 lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0
                Hsqrtf (proj1 Hls) Hdma_floor)
             (StatLeaves.cut_leaves_linked12 lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0
                Hsqrtf (proj1 Hls) Hdma_floor)
             (IntLeaves.int_leaves_linked12 lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0
                Hsqrtf (proj1 Hls) Hdma_floor)
             Hdma_floor Hsqrtf Hsqrtf_float Hseg_na_open).
  Qed.

  (* the automatic dispatcher's row, from AutoSplit *)
  Lemma Hseg_call_naF : seg_call_rows_naF lp bm MWF.
  Proof.
    destruct call_facts as (_ & _ & Hgms & _).
    exact (seg_call_rows_naF_of_auto lp (linked12_LO_mario lp H12) (linked12_LO_aut lp H12) bm MWF
             (fun m0 HM => mwf_real_ctl lp bm bc oc0 SafeB m0 HM)
             (mwf_window_linked12 lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0)
             auto_leaves Hgms Hseg_call_na (air_pro_rows_proved lp H12 bm MWF) Hauto_case).
  Qed.

  Lemma Hseg_call : seg_call_rows_fr lp bm MWF.
  Proof.
    destruct call_facts as (_ & _ & Hgms & _).
    exact (seg_call_rows_of_air lp (linked12_LO_mario lp H12) (linked12_LO_air lp H12) bm MWF
             (fun m0 HM => mwf_real_ctl lp bm bc oc0 SafeB m0 HM) air_leaves Hgms
             Hseg_call_naF (air_pro_rows_proved lp H12 bm MWF) Hair_case).
  Qed.

  (* the calls before mario_process_interactions keep the slots fact *)
  Lemma Hslot_rows : slot_rows lp bm MWF.
  Proof.
    destruct call_facts as (_ & _ & Hgms & _).
    exact (slots_of_open lp H12 bm MWF Hgms Hseg_na_open).
  Qed.

  Lemma frame_FS : forall c0 m m',
    budget_ok c0 -> FS lp bm MWF c0 m -> CollSlots.coll_slots bm m -> execute_mario_action_step_lp lp m m' ->
    FS lp bm MWF c0 m'.
  Proof.
    intros c0 m m' Hb HF Hsl (b_o & t & res & Hev).
    destruct call_facts as (_ & Hcall & Hgms & Hchase & Hstore).
    refine (frame_stage lp (linked12_LO_mario lp H12) bm SafeB MWF Hcall Hgms
              (fun m0 HM => mwf_real_ctl lp bm bc oc0 SafeB m0 HM)
              Hchase Hstore
              (safeb_of_nonfam_sym lp SafeB HSafeB_syms _ _ Hbm_sym eq_refl)
              (fun ab Hab => safeb_of_nonfam_sym lp SafeB HSafeB_syms _ _ Hab eq_refl)
              _ c0 m _ t m' res Hseg_call Hslot_rows (seg_any_rows_proved lp H12 bm MWF) Hb HF Hsl Hev).
    intros m0 bc' oc HM Hl.
    destruct HM as (_ & _ & R2 & _). destruct (R2 _ _ Hl) as [-> _].
    exact (safeb_of_nonfam_sym lp SafeB HSafeB_syms _ _ Hbc_sym eq_refl).
  Qed.

  Lemma frame_FS_start : forall m c,
    mem_ok_lp bm MWF m -> Phi m -> a_down_real bm m = false ->
    read_cells bm m c -> FS lp bm MWF c m.
  Proof.
    intros m c Hok ((Ha & _) & Hw & Hmo & Hf & Hu & Haw & Hl) HD Hc.
    split; [exact Hok |].
    split; [exact (conj Ha (conj Hw (conj Hmo (conj HD (conj Hf (conj Hu (conj Haw Hl))))))) |].
    exists c. split; [exact Hc | apply Relation_Operators.rt_refl].
  Qed.

  (* the three old whole-frame rows, now LEMMAS *)
  Lemma Hframe_stays_noA :
    forall m m', mem_ok_lp bm MWF m -> Phi m -> a_down_real bm m = false -> CollSlots.coll_slots bm m ->
                 execute_mario_action_step_lp lp m m' -> action_sat R_noA m' bm.
  Proof.
    intros m m' Hok Hphi HD Hsl Hst. pose proof Hphi as ((_ & c & Hc & Hb) & _).
    destruct (frame_FS c m m' Hb (frame_FS_start m c Hok Hphi HD Hc) Hsl Hst) as (_ & (Ha & _) & _).
    exact Ha.
  Qed.

  Lemma Hframe_keeps_world :
    forall m m', mem_ok_lp bm MWF m -> Phi m -> a_down_real bm m = false -> CollSlots.coll_slots bm m ->
                 execute_mario_action_step_lp lp m m' ->
                 wmotr_world bm m' /\ mobj_apart bm m'
                 /\ ffw (lp_ge lp) bm m' /\ used_ok bm m' /\ AnimWorld.anim_w (lp_ge lp) bm m'
                 /\ lvl_w (lp_ge lp) m'.
  Proof.
    intros m m' Hok Hphi HD Hsl Hst. pose proof Hphi as ((_ & c & Hc & Hb) & _).
    destruct (frame_FS c m m' Hb (frame_FS_start m c Hok Hphi HD Hc) Hsl Hst)
      as (_ & (_ & Hw & Hmo & _ & Hf & Hu & Haw & Hl) & _).
    exact (conj Hw (conj Hmo (conj Hf (conj Hu (conj Haw Hl))))).
  Qed.

  Lemma Hframe_is_move_chain :
    forall m m' c, mem_ok_lp bm MWF m -> Phi m -> a_down_real bm m = false -> CollSlots.coll_slots bm m ->
                   execute_mario_action_step_lp lp m m' ->
                   read_cells bm m c -> budget_ok c ->
                   exists c', read_cells bm m' c' /\ MoveChain wmotr_floor wmotr_pole wmotr_cannon c c'.
  Proof.
    intros m m' c Hok Hphi HD Hsl Hst Hc Hb.
    destruct (frame_FS c m m' Hb (frame_FS_start m c Hok Hphi HD Hc) Hsl Hst) as (_ & _ & H).
    exact H.
  Qed.

  (* THE CRUX, now derived *)
  Lemma seg_action_phi :
    forall m m', mem_ok_lp bm MWF m -> Phi m -> a_down_real bm m = false -> CollSlots.coll_slots bm m ->
                 execute_mario_action_step_lp lp m m' -> Phi m'.
  Proof.
    intros m m' Hok Hphi HD Hsl Hst.
    pose proof Hphi as ((_ & c & Hcells & Hc) & _).
    split; [ | exact (Hframe_keeps_world m m' Hok Hphi HD Hsl Hst) ].
    split; [ exact (Hframe_stays_noA m m' Hok Hphi HD Hsl Hst) | ].
    destruct (Hframe_is_move_chain m m' c Hok Hphi HD Hsl Hst Hcells Hc) as (c' & Hc' & Hmv).
    exists c'. split; [ exact Hc' | ].
    exact (chain_keeps_budget wmotr_floor wmotr_gap_proved wmotr_pole wmotr_poles_proved
             wmotr_cannon wmotr_cannons_proved
             c c' Hc Hmv).
  Qed.

  Lemma Hphi_y : forall m, Phi m -> y_le bm PHI_YMAX m.
  Proof. intros m Hphi v Hl. exact (height_invariant_y bm R_noA m (proj1 Hphi) v Hl). Qed.

  (* the flanks' surface premise is a THEOREM (2026-10-26): ff_Spl puts
     Mario's floor past every global (floor-only since 2026-11-08, like
     surf_apart; RenderKeep.surf_apart_ffw) *)
  Lemma Hphi_sa_linked12 : forall Xs m, Phi m -> RenderKeep.surf_apart lp bm Xs m.
  Proof. intros Xs m Hphi. exact (RenderKeep.phiw_surf_apart lp bm Xs m Hphi). Qed.

  (* GOAL 1's proved frame, at this section's surface *)
  Lemma frame_action_linked12 :
    forall m m', mem_ok_lp bm MWF m ->
                 execute_mario_action_step_lp lp m m' -> mem_ok_lp bm MWF m'.
  Proof. exact (proj1 call_facts). Qed.

  (* the render call carries mem_ok, on the link (RenderFlank) *)
  Lemma render_ok_linked12 :
    forall m m', mem_ok_lp bm MWF m ->
                 RenderFlank.render_call lp bm m m' -> mem_ok_lp bm MWF m'.
  Proof.
    exact (RenderFlank.render_mem_ok lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0).
  Qed.

  (* the controller poll, on the link (PollFlank): the real
     osContStartReadData and read_controller_inputs (osRecvMesg,
     osContGetReadData, run_demo_inputs, adjust_analog_stick), walked down to
     the SI / message-queue floor (OsDmaFloor, TRUST 3.5) and sqrtf
     (FpuFloor) *)
  Lemma srd_ok_linked12 :
    forall m i, mem_ok_lp bm MWF m -> PollFlank.srd_call lp m i -> mem_ok_lp bm MWF i.
  Proof.
    intros m i Hm Hs.
    pose proof (NoAImpliesNoFlyTwelve.Hspawn lp H12 bm bc oc0 Hbm_sym Hbc_sym Hoc0) as Hsp.
    exact (PollFlank.srd_ok lp H12 bm bc oc0 SafeB HSafeB_syms Hsp Hdma_floor m i Hm Hs).
  Qed.

  (* the poll's carries of PhiW, the platform fact and the object world,
     on the link (PollKeep): each call changes memory only in a listed set
     of globals' blocks (FootWalk / PollFlank's walk) and keeps every
     permission (PermWalk); PhiW then by RenderKeep.k_all_lvl, its
     controller clause re-established by the real read_controller_inputs *)
  Lemma srd_keep_linked12 :
    forall m i, PollFlank.srd_call lp m i -> Phi m ->
      Phi i /\ (PlatformKeep.plat_still lp m -> PlatformKeep.plat_still lp i) /\ (OWl m -> OWl i).
  Proof.
    exact (PollKeep.srd_keeps lp H12 Hdma_floor bm Hbm_sym).
  Qed.

  Lemma mid_keep_linked12 :
    forall m i, MidKeep.mid_call lp m i -> mem_ok_lp bm MWF m -> Phi m ->
      (mem_ok_lp bm MWF i /\ Phi i) /\ (PlatformKeep.plat_still lp m -> PlatformKeep.plat_still lp i)
      /\ (OWl m -> OWl i).
  Proof.
    intros m i Hc Hm Hp.
    exact (MidKeep.mid_keeps lp H12 Hdma_floor bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0 m i Hc Hm Hp).
  Qed.

  Lemma poll_ok_linked12 :
    forall i m0, mem_ok_lp bm MWF i -> Phi i -> PollFlank.pif_a_real (lp_ge lp) i = false ->
      PollFlank.rci_call lp i m0 ->
      (mem_ok_lp bm MWF m0 /\ a_used_real bm m0 = false /\ Phi m0)
      /\ (PlatformKeep.plat_still lp i -> PlatformKeep.plat_still lp m0) /\ (OWl i -> OWl m0).
  Proof.
    exact (PollKeep.rci_keeps lp H12 Hdma_floor Hsqrtf bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0).
  Qed.

  (* the render call carries PhiW, on the link (RenderKeep): its footprint
     is Mario's animFrame / animTimer / accelAssist and the six render
     globals, apart from every cell PhiW reads but the animFrame, which the
     real geo_update_animation_frame keeps in [-1, loopEnd] *)
  Lemma render_phi_linked12 :
    forall m m', Phi m -> RenderFlank.render_call lp bm m m' ->
                 RenderKeep.render_surf_apart lp bm m -> Phi m'.
  Proof. exact (RenderKeep.render_keeps_phiw lp H12 bm). Qed.

  (* the platform step carries mem_ok, the A-held bit and PhiW, on the link
     (PlatformKeep): its walked footprint is D_8032FEC0, Mario's pos[0] /
     pos[2] and pos[1] written back unchanged *)
  Lemma plat_ok_linked12 :
    forall m m', mem_ok_lp bm MWF m -> PlatformKeep.plat_still lp m ->
                 seg_platform_spec lp m m' -> mem_ok_lp bm MWF m'.
  Proof.
    intros m m' Hok Hst Hc.
    exact (PlatformKeep.plat_mem_ok lp H12 bm Hbm_sym bc oc0 SafeB HSafeB_syms Hbc_sym Hoc0 m m' Hok Hc Hst).
  Qed.

  Lemma plat_ad_linked12 :
    forall m m', mem_ok_lp bm MWF m -> PlatformKeep.plat_still lp m ->
                 seg_platform_spec lp m m' -> a_down_real bm m' = a_down_real bm m.
  Proof.
    intros m m' Hok Hst Hc.
    exact (PlatformKeep.plat_a_down lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 m m' Hok Hc Hst).
  Qed.

  Lemma plat_phi_linked12 :
    forall m m', Phi m -> PlatformKeep.plat_still lp m -> seg_platform_spec lp m m' -> Phi m'.
  Proof.
    intros m m' Hphi Hst Hc.
    exact (PlatformKeep.plat_keeps_phiw lp H12 bm Hbm_sym m m' Hphi Hc Hst
             (RenderKeep.phiw_surf_apart lp bm _ m Hphi)).
  Qed.

  (* ==================================================================== *)
  (* THE GOAL-2 CAPSTONE (height form): over any link of the twelve TUs,  *)
  (* a run of real game frames in which the controller hardware's reply  *)
  (* shows A on no live port, every frame (PollFlank.pif_a_real: the PIF *)
  (* reply bytes; the real poll turns them into A neither pressed nor    *)
  (* held),                                                               *)
  (* started GOAL-1-well-formed, in the height invariant Phi and with      *)
  (* gMarioPlatform NULL or still (StartSat: all three hold at the boot    *)
  (* witness), keeps Mario's height <= PHI_YMAX = 2796 (coin #2 needs     *)
  (* >= 2980).                                                            *)
  (* ==================================================================== *)
  (* THE LEVEL ROWS (2026-10-24).  The level slices' carries are PROVED
     (LevelKeep) from the walked play_mode_normal; update_camera keeps
     mem_ok by update_camera_ok_linked12 (the real camera.c), given ONE
     labeled row:
     Hcam_phi -- update_camera's statement, between mem_ok states, keeps
       PhiW and Mario's wall / ceiling / floor cells (LevelKeep.cam_phi_row;
       TRUST 0.7).  A camera-private clobber spec would not give it (the
       main-pool Camera shares its block with the surface pool); the writes
       it must cover are UpdateCameraBody.uc_census's out-of-class ones.
     PHANTOM CHECK (2026-11-01): the row assumes PhiW before the camera
       and claims it after, and PhiW's lvl_w now has FfWorld.cam_w (the
       Camera's cutscene byte and sObjectCutscene are not 144 / 168, the
       Camera is gCurrentArea->camera, a pool block apart from the globals
       and the animation buffer).  Before cam_w the row ranged over states
       where update_camera runs the Bowser-arena / pyramid cutscenes, so it
       was FALSE there.  Over cam_w states update_camera's live closure is
       CamCutCensus.uc_wmotr's 428 functions (no set_mario_npc_dialog, no
       live object store), and no live code stores 144 / 168
       (cut_census_wmotr), so cam_w holds after: the row is TRUE in the
       game, and unproved (the footprint walk, TRUST 0.7).
     WAS FALSE AS STATED (unpinned; found 2026-11-02 by the R1 footprint
       walk, WMotRRequiresA/CamFootInst.v): the camera writes through
       sMarioCamState / sLuigiCamState (and would through a non-NULL
       gSecondCameraFocus), and PhiW did not pin those pointers.
     TRUE AS STATED NOW (pinned, the cam_w rebuild 2026-11-02), STILL
       LABELED.  PHANTOM CHECK against the new FfWorld.cam_w (PhiW's
       lvl_w, assumed before the step):
       - the pins (cam_pins): gCamera aims at the Camera
         (gCurrentArea->camera); sMarioCamState / sLuigiCamState aim into
         gPlayerCameraState; gSecondCameraFocus is no pointer.  So the
         camera's stores through them land in gPlayerCameraState or the
         Camera, never in Mario's wall / ceiling / floor cells or a PhiW
         global.  In the game: the initializers are the only writers,
         link-wide (CamPinCensus).
       - R3: the Camera's 108 bytes are apart from the surface pool and
         the surface-node pool (both main-pool blocks), so the camera's
         stores into the Camera keep the surfaces PhiW reads.  In the
         game: alloc_surface_pools and the Camera's allocation are
         disjoint main-pool allocations.
       - aud_w (lvl_w's eighth clause, AudioInv): every pointer in the
         audio state aims at an audio block.  The camera's sound calls
         (play_sound, the cutscene music) keep it in the game (they store
         non-pointers, or go through load_sequence's scoped contract).
       Over those states nothing the row ranges over is unreachable: each
       pin, R3 and aud_w holds at boot and is kept by every phase.
     STEP (a) DONE (2026-11-02): the CamFoot walker carries AudioInv on
       the scoped AudioInv.ls_frame_ai (CamFootSound's carried invariant;
       the audio globals are leaf-only, cf_XP, and the seven sequence-
       player bodies that store into gSequencePlayers are leaves walked
       by AudioWire), so CamRows.cam_foot_step, the camera statement's
       footprint on cam_w states, is on the spine: it changes only the
       cf_FP / cf_XP globals, the Camera's 108 bytes (past every global)
       and the pins' cells, and keeps AudioInv (aud_w).  It discharges the
       object-world globals' half of Hcam_ow_fp below.
     WHAT THIS ROW STILL COVERS (not a footprint fact): PhiW READS cells
       inside that footprint, whose values the camera changes in the
       game: the Camera's own bytes (cam_w's cutscene byte), cf_FP
       globals PhiW reads (sObjectCutscene, gMarioStates through the
       set_mario_npc_dialog leaf -- dead under cam_w), and non-global
       main-pool data PhiW reads beside the Camera (R3 bounds only the
       surface pools).  Deriving it needs value facts about those writes
       (cut_census_wmotr's) and a Camera-apartness clause for every
       main-pool region PhiW reads.
     WHAT WOULD DISCHARGE IT (2026-11-03; still labeled), the value-level
       facts per cell class:
       - the Camera's cutscene byte (co + 48) and sObjectCutscene: carry
         cam_w's cut_ok on both cells as the walker's invariant (CamFoot's
         Inv slot, beside AudioInv) and check every store the walk meets
         into those cells against CamCutCensus.cut_census_wmotr (no live
         store writes 144 / 168).  The census is over the live closure
         uc_wmotr, so the walk must also be cut to that closure (the
         cam_w-dead arms pruned, as CamCutCensus does) or the census
         widened to every walked body;
       - Mario's block through the set_mario_npc_dialog leaf: the leaf is
         not in uc_wmotr (dead under cam_w), so the same pruning removes
         it; otherwise a value spec of its stores (usedObj at 128, the
         action fields) against PhiW's Mario reads is needed;
       - main-pool data beside the Camera: R3 plus the pool-range bound
         (ObjWorld.surf_obj_ok, 2026-11-03) cover every surface / node
         read that goes through the partition lists; PhiW's other
         main-pool reads (wmotr_world's surfaces, the collision data) need
         the same pool-range bound in their clauses, then R3 keeps them;
       - the cf_FP globals PhiW reads besides these (lvl_w / ffw cells):
         a per-global check that no walked store writes them, or a value
         fact as above. *)
  Hypothesis Hcam_phi : LevelKeep.cam_phi_row lp bm MWF.

  Lemma lvl_pre_linked12 :
    forall m m', mem_ok_lp bm MWF m -> Phi m -> seg_level_pre_spec lp m m' ->
      mem_ok_lp bm MWF m' /\ Phi m' /\ a_down_real bm m' = a_down_real bm m
      /\ (PlatformKeep.plat_still lp m -> PlatformKeep.plat_still lp m').
  Proof.
    intros m m' Hok Hphi Hc.
    pose proof (RenderKeep.phiw_surf_apart lp bm LevelGvars.level_gvars m Hphi) as Hsa.
    exact (LevelKeep.pre_keeps lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0 Hdma_floor
             m m' Hc Hsa Hok Hphi).
  Qed.

  Lemma lvl_post_linked12 :
    forall m m', mem_ok_lp bm MWF m -> Phi m -> seg_level_post_spec lp m m' ->
                 mem_ok_lp bm MWF m' /\ Phi m'.
  Proof.
    intros m m' Hok Hphi Hc.
    pose proof (RenderKeep.phiw_surf_apart lp bm LevelGvars.level_gvars m Hphi) as Hsa.
    exact (LevelKeep.post_keeps lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0 Hdma_floor
             m m' update_camera_ok_linked12 Hcam_phi Hc Hsa Hok Hphi).
  Qed.

  (* ---- THE OBJECTS PHASE ON THE LINK (2026-10-26).  The real
     area_update_objects call is the frame's objects segment
     (seg_objects_spec); ObjPhase.objects_keep proves it keeps Pobj from
     the rows below.  The two link facts are PROVED (ObjPhase.clock_keeps:
     debug.c's clock stubs touch no memory; ObjPhase.auo_fun).  The
     platform callee's row is PROVED from PlatformKeep's walked carries and
     its narrower row plat_keep_linked12 (PROVED 2026-10-26). ---- *)
  Lemma obj_clock_linked12 : forall Q,
    ObjPhase.call_keeps (lp_ge lp) Q object_list_processor._get_current_clock
    /\ ObjPhase.call_keeps (lp_ge lp) Q object_list_processor._get_clock_difference.
  Proof. exact (ObjPhase.clock_keeps lp H12). Qed.
  Lemma obj_auo_linked12 : forall bf fd,
    Genv.find_symbol (lp_ge lp) area._update_objects = Some bf ->
    Genv.find_funct (lp_ge lp) (Vptr bf Ptrofs.zero) = Some fd ->
    fd = Internal object_list_processor.f_update_objects.
  Proof. exact (ObjPhase.auo_fun lp H12). Qed.

  (* WERE OPEN, all three PROVED 2026-11-07: the frame block
     (update_objects' cycleCounts[30]; filler[4] of the list walks and of
     unload_deactivated_objects).  The plan for each (2026-11-03):
     - Hobj_blind: Pobjl is reach-local: it reads only globals' blocks and
       blocks named by a pointer stored in a block it reads (the main pool
       via sSurfacePool, the Camera via gAreaData, Mario's surfaces, the
       object slots).  A block no stored pointer names (noref) is then
       never read, so changes to it keep Pobjl.
     - Hobj_fresh: the first half (b past genv_next) follows from mem_ok
       (MWFReal.mwf_real_nextbound); the second needs "every stored pointer
       names a valid block" (a closed memory, Generic.ClosedMem.closed_by
       with the flat map), kept by every step, so the fresh block is named
       by none.
     - Hobj_noref: each callee runs the same under the memory injection
       that drops b (Clight's evaluation is injection-compatible): a callee
       not given b's address can only store pointers it loads, computes
       from globals or allocates, never b.  FOUND 2026-11-07 (phantom
       forall) + REPAIRED: it was stated over noref b alone, so b could be
       the next fresh block, which a callee's own frame alloc returns (and
       UnloadKeep applied it so, to unload_deactivated_objects with its
       own filler block); now over ObjPhase.nrv b (b allocated), and
       UnloadKeep carries filler's nrv through the body.
     RESTATED 2026-11-07 (closure-relative privacy, ObjPhase.noref): the
     raw form (no byte, readable or not, names b) is not provable across
     an external call, whose CompCert properties speak of readable bytes
     of mapped blocks only.  Hobj_fresh and Hobj_noref are now PROVED
     (obj_fresh_linked12, ObjPhase.noref_uo), the list walks' per-object
     nr rows are gone (ObjLoop.call_il_nr), and Hobj_blind is PROVED
     (obj_blind_linked12 below, BlindKeep). *)
  (* a frame block: past every symbol and outside GOAL 1's chase set *)
  Definition FBl (b : block) : Prop := Ple (Genv.genv_next (lp_ge lp)) b /\ ~ SafeB b.
  Lemma HFBl : forall b, FBl b -> Ple (Genv.genv_next (lp_ge lp)) b.
  Proof. intros b H. exact (proj1 H). Qed.
  (* PROVED (2026-11-07, was the row Hobj_fresh): a block allocated from a
     Pobjl memory is past every symbol (ffw's nextblock bound), outside the
     chase set (MWF: every SafeB block is valid) and private before and
     after the alloc (ffw's closing injection gp maps every symbol:
     ObjPhase.noref_fresh) *)
  Lemma obj_fresh_linked12 : forall {pf : ClearKeep.PFlag} sz m m1 b, Pobjl m -> Mem.alloc m 0 sz = (m1, b) ->
    FBl b /\ ObjPhase.noref (lp_ge lp) b m /\ ObjPhase.noref (lp_ge lp) b m1.
  Proof.
    intros pf sz m m1 b ((_ & _ & HM) & Hphi & _) Ha.
    pose proof Hphi as (_ & _ & _ & (Hgn & (d & FWF) & _) & _).
    pose proof (Mem.alloc_result _ _ _ _ _ Ha) as Eb. subst b.
    split; [ split | ].
    - exact Hgn.
    - intros Hs. exact (Plt_strict _ (mwf_real_safe_valid lp bm bc oc0 SafeB m HM _ Hs)).
    - exact (ObjPhase.noref_fresh _ _ _ _ _ _ _ (ff_HC _ _ _ _ FWF) (ff_HS _ _ _ _ FWF) Ha).
  Qed.
  (* (Hobj_stores, the phase's own stores: PROVED 2026-11-03,
     obj_stores_linked12 below, ObjStores) *)
  (* Pobjl is ClearKeep's Pc plus the surface premise PhiW gives *)
  Lemma pc_of_pobj : forall {pf : ClearKeep.PFlag} m, Pobjl m -> ClearKeep.Pc lp bm bc oc0 SafeB m.
  Proof. intros pf m (Hok & Hphi & HD & Hst & _ & How). exact (conj Hok (conj Hphi (conj HD (conj Hst How)))). Qed.
  Lemma pobj_of_pc : forall {pf : ClearKeep.PFlag} m, ClearKeep.Pc lp bm bc oc0 SafeB m -> Pobjl m.
  Proof.
    intros pf m (Hok & Hphi & HD & Hst & How).
    exact (conj Hok (conj Hphi (conj HD (conj Hst (conj (Hphi_sa_linked12 _ m Hphi) How))))).
  Qed.
  (* PROVED (2026-11-07, was the row Hobj_blind): Pobjl is blind to a
     private frame block.  Every fact of ClearKeep.Pc reads globals'
     blocks, blocks reached from them by loads, and GOAL 1's chase set; a
     closing injection maps every symbol and is closed under loads, so all
     of those are mapped and differ from the unmapped b, and a frame block
     is not in the chase set (FBl).  BlindKeep.blind_pc, from
     Generic.ClosedFrame.  PHANTOM CHECK: no premise beyond FBl b, Pobjl,
     b's privacy and a change confined to b. *)
  Lemma obj_blind_linked12 : forall {pf : ClearKeep.PFlag} b m m', FBl b -> Pobjl m ->
    ObjPhase.noref (lp_ge lp) b m -> Mem.unchanged_on (fun b' _ => b' <> b) m m' -> Pobjl m'.
  Proof.
    intros pf b m m' (_ & Hsf) HP (g & Hc & Hs & Hgb) U. apply pobj_of_pc.
    exact (BlindKeep.blind_pcS lp bm Hbm_sym bc oc0 SafeB Hbc_sym g m m' b Hc Hs Hgb U Hsf _ _ (ClearKeep.ps_map lp m m')
             (pc_of_pobj m HP)).
  Qed.
  (* PROVED (2026-11-03, was the row Hobj_counter): gAreaUpdateCounter++ is
     one u16 store of an int into a global no invariant reads
     (ClearKeep.counter_keeps / gstore_keep: off RenderKeep's footprint,
     MWF's globals, the controllers, gMarioPlatform, obj_w's globals and
     the scripts, all decided by vm).  PHANTOM CHECK: no premise beyond
     Pobjl. *)
  Lemma obj_counter_linked12 : forall le m t le' m' out, Pobjl m ->
    exec_stmt function_entry2 (lp_ge lp) empty_env le m ObjPhase.auo_counter t le' m' out -> Pobjl m'.
  Proof.
    intros le m t le' m' out HP Hx. apply pobj_of_pc.
    exact (ClearKeep.counter_keeps lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 le m t le' m' out Hx (pc_of_pobj m HP)).
  Qed.
  (* PROVED (2026-11-03, was the row Hobj_stores): update_objects' own
     store blocks (ObjStores.stores_safe; every block's shape decided by vm
     on the generated body, uo_sok): cycleCounts[i] = .. writes only the
     frame block b (so obj_blind_linked12 carries Pobjl, and b's noref stays);
     g = <an int> into a global no invariant reads (gTimeStopState, the
     room counters, the camera-collision flag, gPrevFrameObjectCount:
     ClearKeep.gstore_keep); gObjectLists = gObjectListArray stores the
     pointer the cell already holds (obj_w's ow_gol), so no load changes
     (ObjStores.gol_keep).  PHANTOM CHECK: no premise beyond Pobjl and the
     frame block's noref, which the phase carries; the stack stores rest
     on obj_blind_linked12 (PROVED). *)
  Lemma obj_stores_linked12 : forall {pf : ClearKeep.PFlag} b s, In (FrameCalls.OBlk s) ObjPhase.uo_list -> FBl b ->
    ObjPhase.safeE (lp_ge lp) (fun m => Pobjl m /\ ObjPhase.noref (lp_ge lp) b m) (ObjPhase.uo_env b) s.
  Proof.
    intros pf b s Hin Hp. apply (ObjStores.stores_safe (lp_ge lp) b Pobjl); [ | | | exact Hin ].
    - intros id bg ch z i m m2 Hs Hok Hw Hsc St HP. apply pobj_of_pc.
      exact (ClearKeep.gstore_keep lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 id bg ch z i m m2
               Hs Hok Hw Hsc St (pc_of_pobj m HP)).
    - intros gol la m m2 Hg Hl St HP. apply pobj_of_pc.
      exact (ObjStores.gol_keep lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 gol la m m2 Hg Hl St
               (pc_of_pobj m HP)).
    - intros m m2 HP Hn U. exact (obj_blind_linked12 b m m2 Hp HP Hn U).
  Qed.
  (* (Hobj_debug, the three debug calls: PROVED 2026-11-07,
     obj_debug_linked12, from the real bodies, DebugKeep; the two pins,
     sDebugPage = 0 and gDebugInfoFlags bit 0 clear, are obj_w's ow_debug,
     start-checked by ow_chk on the boot witness) *)
  Lemma obj_debug_linked12 :
    ObjPhase.call_keeps (lp_ge lp) Pobjl object_list_processor._reset_debug_objectinfo
    /\ ObjPhase.call_keeps (lp_ge lp) Pobjl object_list_processor._stub_debug_5
    /\ ObjPhase.call_keeps (lp_ge lp) Pobjl object_list_processor._try_print_debug_mario_object_info.
  Proof.
    destruct (DebugKeep.debug_keeps lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0) as (D1 & D2 & D3).
    split; [ | split ]; intros bf fd m vargs t m' vr Hs Hf HP Hev; apply pobj_of_pc;
      [ exact (D1 bf fd m vargs t m' vr Hs Hf (pc_of_pobj m HP) Hev)
      | exact (D2 bf fd m vargs t m' vr Hs Hf (pc_of_pobj m HP) Hev)
      | exact (D3 bf fd m vargs t m' vr Hs Hf (pc_of_pobj m HP) Hev) ].
  Qed.
  (* (Hobj_surfaces, clear_dynamic_surfaces with the post-clear fact:
     PROVED 2026-11-03, obj_surfaces_linked12 below, from the real body,
     ClearRun / ClearKeep) *)
  (* (Hobj_collisions, detect_object_collisions: PROVED 2026-11-07,
     obj_collisions_linked12, from the real body, CollWalk / CollKeep) *)
  Lemma obj_collisions_linked12 :
    ObjPhase.call_keeps (lp_ge lp) Pobnl object_list_processor._detect_object_collisions.
  Proof.
    intros bf fd m vargs t m' vr Hs Hf HP Hev. apply pobj_of_pc.
    eapply CollWalk.detect_keeps with (lp := lp) (bm := bm) (bc := bc) (oc0 := oc0) (SafeB := SafeB);
      first [ exact (pc_of_pobj m HP) | eassumption ].
  Qed.
  (* OPEN, B2 (2026-10-26): the two list walks update_terrain_objects /
     update_non_terrain_objects are PROVED (ObjLoop.terrain_keeps_ix /
     nonterrain_keeps: the real update_objects_in_list, the two real
     per-list loops, the list heads gObjectLists + i, the order table
     sObjectListUpdateOrder, the frame block filler[4]) from these rows.
     THE PER-OBJECT ROWS: the loop body of update_objects_starting_at /
     update_objects_during_time_stop up to the cursor advance (the real
     statements, ObjLoop.loop_pre: gCurrentObject = obj; the gfx flag;
     cur_obj_update()), run on a node of a walked ring, keeps Pobj and
     leaves the node in its ring.  Terrain lists (11, 9): no Mario hole.
     The other lists (order[2..9], Mario's among them): under the hole,
     and keeping any non-symbol block's noref (the caller's filler). *)
  (* split 2026-10-26 (ObjStepSplit): GOAL 1's claim -- one object's update
     keeps Mario's action outside T -- was its own row (Hobj_step_act_terrain /
     _nonterrain).  PROVED 2026-12-25 (StepAct, the lemmas of those names
     below): the step proof gives Pobj at the step's end from Hobj_cou_t /
     Hobj_cou_nt without the claim, and Pobj has the action in R_noA. *)
  (* 2026-11-02: the terrain rest row carries the surface budget
     (ObjLoop.ter_row: the object starts under its budget, vbud, and the step
     claims ter_post (a)-(d); the truth / phantom checks are at ter_row).
     2026-11-08 (ObjStep): the terrain rest row is PROVED from the real loop
     body (ObjStep.ter_rest_sa / ter_rest_ts, Hobj_step_rest_terrain below),
     as the non-terrain one, with the ghost fact XT: the ring and ter_post's
     (a) / (b) / (d) from the step's start (ObjStep.ter_abd), carried across
     the loop's stores and cur_obj_update's exit (the running slot's budget
     from its script family, ObjFamily.Qfam_id).  What remains is two
     narrower rows: Hobj_cou_t, the keeps INV_k's dispatch loop reads with
     that ghost fact (no Mario hole: terrain), and Hobj_ter_ctr, ter_post's
     counter clause (c) alone -- a counter-only claim about the real update,
     backed by TerCtrCensus.ter_ctr_value (one load per update at most). *)
  Hypothesis Hobj_cou_t : ObjStep.cou_keeps_t lp bm bc oc0 SafeB ObjLoop.ter_ls.
  Hypothesis Hobj_ter_ctr :
    ObjStep.ter_ctr_row (lp_ge lp) bm Pobjl object_list_processor.f_update_objects_starting_at
    /\ ObjStep.ter_ctr_row (lp_ge lp) bm Pobjl object_list_processor.f_update_objects_during_time_stop.
  (* 2026-11-07 (ObjStep): the non-terrain rest row is PROVED from the real
     loop body (ObjStep.rest_sa / rest_ts): the gCurrentObject store, the
     gfx-flag stores, and cur_obj_update through BhvStep.cou_real at INV_k
     (ObjInv; entry, the row keeps ObjRows.rows_k, exit ObjExit.inv_exit),
     the object's ring carried by INV_k's ghost.  What remains is the
     narrower row Hobj_cou_nt: per slot k of a non-terrain ring, its start
     VM state st0 and the entry's nextblock, the keeps INV_k's dispatch loop
     reads (ObjRows.ghost_keeps at the ghost, ObjRows.rest_keeps, BhvStep.
     post_keep at INV_k; pre_keep is PROVED, PreKeep) -- under the Mario hole, as before.
     The scripts are SafeB by SafeB_syms_ok (d) (HSafeB_scr below). *)
  Hypothesis Hobj_cou_nt : mario_hole lp bm MWF Phi -> @ObjStep.cou_keeps lp ClearKeep.pf_off bm bc oc0 SafeB ObjLoop.nt_ls.
  Lemma HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Proof. exact (ObjStep.scr_safe lp SafeB (sbs_bhv lp SafeB HSafeB_syms)). Qed.
  Lemma HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true ->
    Genv.find_symbol (lp_ge lp) x = Some b -> SafeB b.
  Proof. exact (NvTab.gsv_safe lp SafeB HSafeB_syms). Qed.
  Lemma Hobj_step_act_terrain :
    ObjStepSplit.step_act_row (lp_ge lp) bm Pobjl (ObjLoop.in_ring_l (lp_ge lp) bm ObjLoop.ter_ls)
      object_list_processor.f_update_objects_starting_at
    /\ ObjStepSplit.step_act_row (lp_ge lp) bm Pobjl (ObjLoop.in_ring_l (lp_ge lp) bm ObjLoop.ter_ls)
      object_list_processor.f_update_objects_during_time_stop.
  Proof. exact (StepAct.act_ter lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 Hsqrtf HSafeB_scr HSafeB_gsv Hobj_cou_t). Qed.
  Lemma Hobj_step_act_nonterrain : mario_hole lp bm MWF Phi ->
    ObjStepSplit.step_act_row (lp_ge lp) bm Pobnl (ObjLoop.in_ring_l (lp_ge lp) bm ObjLoop.nt_ls)
      object_list_processor.f_update_objects_starting_at
    /\ ObjStepSplit.step_act_row (lp_ge lp) bm Pobnl (ObjLoop.in_ring_l (lp_ge lp) bm ObjLoop.nt_ls)
      object_list_processor.f_update_objects_during_time_stop.
  Proof.
    intros Hh. exact (StepAct.act_nt lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 Hsqrtf HSafeB_scr HSafeB_gsv _
      (fun E : @ClearKeep.pflag ClearKeep.pf_off = true => False_ind _ (Bool.diff_false_true E)) (Hobj_cou_nt Hh)).
  Qed.
  Lemma Hobj_step_rest_nonterrain : mario_hole lp bm MWF Phi ->
    ObjStepSplit.step_rest_row (lp_ge lp) bm Pobnl (ObjLoop.in_ring_l (lp_ge lp) bm ObjLoop.nt_ls)
      object_list_processor.f_update_objects_starting_at
    /\ ObjStepSplit.step_rest_row (lp_ge lp) bm Pobnl (ObjLoop.in_ring_l (lp_ge lp) bm ObjLoop.nt_ls)
      object_list_processor.f_update_objects_during_time_stop.
  Proof.
    intros Hh. pose proof (Hobj_cou_nt Hh) as K. split.
    - exact (ObjStep.rest_sa lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 Hsqrtf HSafeB_scr HSafeB_gsv ObjLoop.nt_ls
               (fun E : @ClearKeep.pflag ClearKeep.pf_off = true => False_ind _ (Bool.diff_false_true E)) K).
    - exact (ObjStep.rest_ts lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 Hsqrtf HSafeB_scr HSafeB_gsv ObjLoop.nt_ls
               (fun E : @ClearKeep.pflag ClearKeep.pf_off = true => False_ind _ (Bool.diff_false_true E)) K).
  Qed.
  Lemma Hobj_step_rest_terrain :
    ObjStepSplit.ter_rest_row (lp_ge lp) bm Pobjl object_list_processor.f_update_objects_starting_at
    /\ ObjStepSplit.ter_rest_row (lp_ge lp) bm Pobjl object_list_processor.f_update_objects_during_time_stop.
  Proof.
    destruct Hobj_ter_ctr as (C1 & C2). split.
    - exact (ObjStep.ter_rest_sa lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 Hsqrtf HSafeB_scr HSafeB_gsv Hobj_cou_t C1).
    - exact (ObjStep.ter_rest_ts lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 Hsqrtf HSafeB_scr HSafeB_gsv Hobj_cou_t C2).
  Qed.
  (* the step rows ObjLoop's walk reads, reassembled *)
  Lemma Hobj_step_terrain :
    ObjLoop.ter_row (lp_ge lp) bm Pobjl object_list_processor.f_update_objects_starting_at
    /\ ObjLoop.ter_row (lp_ge lp) bm Pobjl object_list_processor.f_update_objects_during_time_stop.
  Proof.
    destruct Hobj_step_act_terrain as (A1 & A2). destruct Hobj_step_rest_terrain as (R1 & R2).
    exact (conj (ObjStepSplit.ter_row_split _ _ _ _ A1 R1) (ObjStepSplit.ter_row_split _ _ _ _ A2 R2)).
  Qed.
  Lemma Hobj_step_nonterrain : mario_hole lp bm MWF Phi ->
    ObjLoop.step_row (lp_ge lp) Pobnl (ObjLoop.in_ring_l (lp_ge lp) bm ObjLoop.nt_ls)
      object_list_processor.f_update_objects_starting_at
    /\ ObjLoop.step_row (lp_ge lp) Pobnl (ObjLoop.in_ring_l (lp_ge lp) bm ObjLoop.nt_ls)
      object_list_processor.f_update_objects_during_time_stop.
  Proof.
    intros Hh. destruct (Hobj_step_act_nonterrain Hh) as (A1 & A2).
    destruct (Hobj_step_rest_nonterrain Hh) as (R1 & R2).
    exact (conj (ObjStepSplit.step_row_split _ _ _ _ _ A1 R1)
             (ObjStepSplit.step_row_split _ _ _ _ _ A2 R2)).
  Qed.
  (* the walks' own store: gObjectCounter = <an int>.  PROVED (2026-11-03,
     was the row Hobj_ctr): a global no invariant reads
     (ClearKeep.ctr_keeps / gstore_keep).  PHANTOM CHECK: no premise
     beyond Pobjl. *)
  Lemma obj_ctr_linked12 : forall {pf : ClearKeep.PFlag} m b c m', Pobjl m ->
    Genv.find_symbol (lp_ge lp) object_list_processor._gObjectCounter = Some b ->
    Mem.store Mint32 m b 0 (Vint c) = Some m' -> Pobjl m'.
  Proof.
    intros pf m b c m' HP Hs St. apply pobj_of_pc.
    exact (ClearKeep.ctr_keeps lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 m b c m' Hs St (pc_of_pobj m HP)).
  Qed.
  (* unload_deactivated_objects (2026-11-03): the real outer loop
     (UnloadKeep.unload_outer) and the real in-list loop (UnloadLoop.inlist_ok)
     are PROVED, with gTimeStopState &= ~1, gCurrentObject = obj and the
     respawn OR into gPlayerSpawnInfos / a macro entry (UnloadRows).  Both
     rows it rests on are PROVED (was the whole-call row Hobj_unload):
     the respawn OR into a SpawnInfo behaviorArg cell of the main pool
     block keeps the invariant (UnloadSi.si_row_proved, 2026-11-06: the
     cell is below the node pool, off every surface, node, region and the
     Camera), and the real unload_object on an inactive slot of a walked
     ring keeps mem_ok, PhiW, the A-held bit, plat_still and obj_w
     (UnloadPc.unl_row_proved). *)
  Lemma Hobj_unload_si : forall {pf : ClearKeep.PFlag}, UnloadRows.si_row lp bm bc oc0 SafeB.
  Proof.
    (* UnloadSi.si_row_proved's own pieces, the platform fact under the flag *)
    intros pf m bP no o i m2 HPc Gnp Ho Hst.
    pose proof HPc as (Ok & Hphi & HD & Hpl & How).
    pose proof Ok as (Vb & _ & HM).
    pose proof How as (pool & la & fl & gol & gmo & sdp & gdi & rs0 & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    destruct (ObjWorld.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P' & no' & so & HP & Gsp & G1 & HLY & W).
    assert (E : P' = bP /\ no' = no).
    { destruct G1 as (b1 & Hs1 & L1). destruct Gnp as (b2 & Hs2 & L2).
      rewrite Hs1 in Hs2. injection Hs2 as <-. rewrite L1 in L2. injection L2 as E2 E3. exact (conj E2 E3). }
    destruct E as (-> & ->).
    pose proof (ObjWorld.ow_msurf _ _ _ _ _ _ _ _ _ _ _ _ C) as MS.
    assert (LU' : forall ch b z, b <> bP -> Mem.load ch m2 b z = Mem.load ch m b z)
      by (intros ch b z N; eapply UnloadSi.LU; eassumption).
    assert (SN : forall id b, Genv.find_symbol (lp_ge lp) id = Some b -> b <> bP)
      by (intros id b Hs; eapply UnloadSi.sym_ne; eassumption).
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    - eapply ClearKeep.safe_store_dyn; eassumption.
    - eapply UnloadSi.phiw_si; eassumption.
    - pose proof HM as (_ & _ & R2 & _).
      rewrite <- HD. unfold a_down_real.
      rewrite (LU' Mptr bm 156 (SN _ _ Hbm_sym)).
      destruct (Mem.load Mptr m bm 156) as [v |] eqn:E; [| reflexivity ].
      destruct v; try reflexivity.
      destruct (R2 _ _ eq_refl) as (-> & _).
      rewrite (LU' _ bc _ (SN _ _ Hbc_sym)). reflexivity.
    - refine (ClearKeep.ps_map lp _ _ Hpl _). clear Hpl. intros Hpl. eapply UnloadSi.plat_si; eassumption.
    - eapply UnloadSi.obj_w_si; eassumption.
  Qed.
  Lemma Hobj_unload_obj : forall {pf : ClearKeep.PFlag}, UnloadRows.unl_row lp bm bc oc0 SafeB.
  Proof.
    intros pf. exact (UnloadPc.unl_row_proved lp H12 bm Hbm_sym bc oc0 SafeB HSafeB_syms Hbc_sym Hoc0).
  Qed.
  Lemma obj_unload_linked12 :
    ObjPhase.call_keeps (lp_ge lp) Pobnl object_list_processor._unload_deactivated_objects.
  Proof.
    apply (UnloadKeep.unload_outer lp H12 bm Pobnl FBl).
    - intros m (_ & _ & _ & _ & _ & How). exact How.
    - intros la idx m t m' vr Hidx Hl HP H. apply pobj_of_pc.
      exact (UnloadRows.inlist_keeps lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 Hobj_unload_si Hobj_unload_obj
               la idx m t m' vr Hidx Hl (pc_of_pobj m HP) H).
    - intros m b c m' HP Hs St. apply pobj_of_pc.
      exact (UnloadRows.ts_keeps lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 m b c m' (pc_of_pobj m HP) Hs St).
    - exact obj_blind_linked12.
    - exact (obj_fresh_linked12 4).
  Qed.
  (* (Hobj_mplat, update_mario_platform: PROVED 2026-11-03, obj_mplat_linked12
     below, from the real body, MplatKeep) *)
  (* PROVED (2026-10-26): the platform call (whose footprint is
     D_8032FEC0 and Mario's pos, PlatformKeep.plat_step_eff) keeps
     gMarioPlatform's fact (PlatformKeep.plat_keeps_still: neither
     gMarioPlatform nor the pool is written) and the object world (none of
     its blocks, and not Mario's object-pointer cells); the surface premise
     follows from Phi (Hphi_sa_linked12) *)
  Lemma plat_keep_linked12 : forall m m', Pobjl m -> PlatformKeep.plat_call lp m m' ->
    PlatformKeep.plat_still lp m' /\ OWl m'.
  Proof.
    intros m m' (Hok & _ & _ & Hst & _ & How) Hc.
    split; [ exact (PlatformKeep.plat_keeps_still lp H12 bm Hbm_sym bc oc0 SafeB m m' Hok Hc Hst) | ].
    destruct (PlatformKeep.plat_loads lp H12 bm Hbm_sym bc oc0 SafeB m m' Hok Hc Hst) as (LG & LM & LN).
    apply (PollKeep.obj_w_unch m m' (lp_ge lp) bm); [ | exact LN | | | exact How ].
    - intros id b Hin Hs ch z. apply (LG id b Hs).
      + intro E. subst id. unfold PollKeep.ow_ids in Hin. cbn [In] in Hin.
        repeat (destruct Hin as [E | Hin]; [ vm_compute in E; discriminate E | ]). exact Hin.
      + intro E. subst id. unfold PollKeep.ow_ids in Hin. cbn [In] in Hin.
        repeat (destruct Hin as [E | Hin]; [ vm_compute in E; discriminate E | ]). exact Hin.
    - intros z Hz. apply LM. unfold MARIOOBJ_OFF in Hz. cbn [In] in Hz.
      assert (Ez : z + 4 <= 60 \/ 72 <= z) by lia.
      destruct Ez as [Ez | Ez]; [ left; cbn [size_chunk]; exact Ez | right; left; exact Ez ].
    - (* the scripts (ow_scr): neither written global is a script *)
      intros s b Hin Hs ch z. apply (LG s b Hs);
        intro E; subst s; refine (PollKeep.not_in_of_existsb _ _ _ Hin); vm_compute; reflexivity.
  Qed.
  (* OPEN, narrower than the level row (2026-10-26): update_camera's
     statement (LevelFlank.cam_step, the camera row's step), between mem_ok
     states in Phi, keeps the object world.  The real update_camera is
     walked only for mem_ok (UcKit, over SafeB, which includes the object
     pool), so no footprint excludes the pool here.
     PHANTOM CHECK (2026-11-01): Phi m is PhiW, whose lvl_w has
     FfWorld.cam_w, so the camera never starts the Bowser-arena / pyramid
     cutscenes here (Hcam_phi claims cam_w after the step).  Over those
     states the live closure (CamCutCensus.uc_wmotr) stores to no object
     (its one gSecondCameraFocus store is init_camera's LEVEL_BOWSER_1 arm,
     dead under lvl_w) and calls no set_mario_npc_dialog: TRUE, unproved *)
  (* NARROWED (2026-11-02) to a pure footprint: the camera statement leaves
     the object world's globals' blocks (PollKeep.ow_ids) and Mario's five
     object-pointer cells unchanged.  The object-world carry itself is
     PROVED from it (PollKeep.obj_w_unch, Hcam_ow below), so the row no
     longer mentions obj_w's clauses; it is exactly what a footprint walk
     of update_camera's live closure must give.  TRUE over Phi states (the
     phantom check above): the live closure's one object store, through
     gSecondCameraFocus, is init_camera's LEVEL_BOWSER_1 arm, dead under
     lvl_w (the Bowser-arena shots are outside CamCutCensus.uc_wmotr under
     cam_w), and the closure writes no MarioState field (no
     set_mario_npc_dialog); open.
     WAS FALSE AS STATED (unpinned, 2026-11-02, same finding as Hcam_phi
     above): Phi did not pin sMarioCamState / sLuigiCamState /
     gSecondCameraFocus.
     TRUE AS STATED NOW (pinned, the cam_w rebuild 2026-11-02), STILL
     LABELED.  PHANTOM CHECK against the new cam_w (Phi m is PhiW): the
     pins aim sMarioCamState / sLuigiCamState into gPlayerCameraState
     (no ow_ids global, not Mario's block) and leave gSecondCameraFocus
     no pointer, so no object store goes through it; R3 keeps the
     Camera's bytes apart from the surface pools (the main-pool block the
     Camera shares with them), so the camera's stores into the Camera keep
     the partitions' lists and surfaces (the surf_keep conjunct, master
     2026-11-02; PROVED 2026-11-03 once surf_obj_ok bounds the lists to
     the pools, see below); aud_w keeps the audio
     state's pointers on audio blocks (no ow_ids block among them).
     These hold at boot and are kept by every phase, so the row ranges
     over no unreachable state.
     SPLIT (step (a), 2026-11-02): the object-world GLOBALS' half is
     PROVED (Hcam_ow_fp below, CamRows.cam_ow_globals): the CamFoot
     walker now carries AudioInv on the scoped ls_frame_ai, so
     CamFootInst.update_camera_foot is on the spine, and its footprint
     (the cf_FP / cf_XP globals, the Camera's 108 bytes past every global,
     the camera pins' cells) holds no ow_ids global.  What stays labeled is
     this residual:
     - Mario's five object-pointer cells: gMarioStates is a cf_FP global
       ONLY because of set_mario_npc_dialog (a leaf: no walked camera body
       stores into Mario's block, probe 2026-11-02), which stores usedObj
       (offset 128); dead under cam_w (the dialog cutscenes are outside
       CamCutCensus.uc_wmotr).  A value fact, not a footprint one.
     - (was) surf_keep: FOUND FALSE AS STATED (phantom forall,
       2026-11-02): ObjWorld's surface clause (surf_obj_ok) let a
       partition list's nodes lie anywhere in a dynamic block, and the
       Camera may share the main-pool block, so over Phi states whose list
       nodes sat inside the Camera's bytes the camera's own stores broke
       the walk.  REPAIRED (2026-11-03): surf_obj_ok bounds every node /
       surface to its pool's range at its stride (the boot witness checks
       it by vm, surf_b at m11), and the conjunct is now PROVED from R3 and
       the footprint (CamRows.cam_surf_keep), so it left this row.
     - (2026-11-03) Mario's wall / ceil / floor cells (96, 100, 104), which
       obj_w's new clause ow_msurf reads: set_mario_npc_dialog's
       set_mario_action (the cutscene arm) writes neither.
     - (2026-11-07) Mario's action (12), which obj_w's ow_tie reads (T3:
       in a pole / cannon action usedObj runs a special script): the
       camera's one writer of it is set_mario_npc_dialog's
       set_mario_action, outside the live closure over cam_w states
       (CamCutCensus.uc_wmotr), as for usedObj (128). *)
  Hypothesis Hcam_ow_res : forall m m', LevelFlank.cam_step lp m m' ->
    mem_ok_lp bm MWF m -> Phi m ->
    forall z, z = MARIOOBJ_OFF \/ In z [120; 124; 128; 132; 96; 100; 104; 12] ->
      Mem.load Mint32 m' bm z = Mem.load Mint32 m bm z.

  (* PROVED (step (a), 2026-11-02; the surface clause 2026-11-03): the
     camera statement's object-world footprint -- the ow_ids globals and
     the surface clause from the real update_camera's footprint (CamRows),
     Mario's object-pointer cells the residual row above *)
  Lemma Hcam_ow_fp : forall m m', LevelFlank.cam_step lp m m' ->
    mem_ok_lp bm MWF m -> Phi m ->
    (forall id b, In id PollKeep.ow_ids -> Genv.find_symbol (lp_ge lp) id = Some b ->
       forall ch z, Mem.load ch m' b z = Mem.load ch m b z)
    /\ (forall z, z = MARIOOBJ_OFF \/ In z [120; 124; 128; 132; 96; 100; 104; 12] ->
       Mem.load Mint32 m' bm z = Mem.load Mint32 m bm z)
    /\ PollKeep.surf_keep m m' (lp_ge lp)
    (* 2026-11-03: the script blocks (ow_scr) *)
    /\ (forall s b, In s (map BhvVM.v_s BhvVM.vm_tab ++ ObjWorld.BH3) -> Genv.find_symbol (lp_ge lp) s = Some b ->
       forall ch z, Mem.load ch m' b z = Mem.load ch m b z).
  Proof.
    intros m m' Hc Hok Hphi.
    pose proof (Hcam_ow_res m m' Hc Hok Hphi) as Kbm.
    pose proof Hphi as (_ & _ & _ & (Hgn & _) & _ & _ & Hlw).
    assert (Hfp : CamRows.cam_fp lp m m').
    { refine (CamRows.cam_foot_step lp H12 Hsqrtf (proj2 Hls) Hdma_floor m m' Hc
                (lvl_w_cam _ _ Hlw) (proj1 (AudioInv.aud_w_eq _ _) (lvl_w_aud _ _ Hlw)) Hgn _).
      intros gb b o Hgb Hl.
      pose proof Hok as (_ & _ & HM).
      destruct (mwf_real_pgms lp bm bc oc0 SafeB m gb b o HM Hgb Hl) as (-> & _).
      exists level_update._gMarioStates. split; [ vm_compute; reflexivity | exact Hbm_sym ]. }
    exact (conj (CamRows.cam_ow_globals lp m m' Hfp Hgn)
             (conj Kbm (conj (CamRows.cam_surf_keep lp m m' Hfp Hgn) (CamRows.cam_scr_globals lp m m' Hfp Hgn)))).
  Qed.

  Lemma Hcam_ow : forall m m', LevelFlank.cam_step lp m m' ->
    mem_ok_lp bm MWF m -> Phi m -> OWl m -> OWl m'.
  Proof.
    intros m m' Hc Hok Hphi How.
    destruct (Hcam_ow_fp m m' Hc Hok Hphi) as (K & Kbm & KS & KSc).
    exact (PollKeep.obj_w_unch_s m m' (lp_ge lp) bm K KS Kbm KSc How).
  Qed.

  (* PROVED (2026-10-26): the level slices keep the object world.  The PRE
     slice's footprint is lvl_safe_gvars (LevelKeep.pre_eff); the POST slice
     is the hud statement (lvl_safe_gvars), the camera statement (Hcam_ow),
     then the painting call and the tail (level_gvars) (LevelKeep.post_split);
     neither list names an obj_w global or gMarioStates (PollKeep.fx_obj_w) *)
  Lemma lvl_ow_linked12 : forall m m', mem_ok_lp bm MWF m -> Phi m -> OWl m ->
    (seg_level_pre_spec lp m m' \/ seg_level_post_spec lp m m') -> OWl m'.
  Proof.
    intros m m' Hok Hphi How [Hc | Hc].
    - destruct (LevelKeep.pre_eff lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0 Hdma_floor
                  m m' Hc Hphi Hok) as (_ & Hfx & _).
      exact (PollKeep.fx_obj_w lp bm Hbm_sym LevelGvars.lvl_safe_gvars m m'
               (RenderKeep.avoid_of PollKeep.ow_ids LevelGvars.lvl_safe_gvars ltac:(vm_compute; reflexivity))
               ltac:(vm_compute; reflexivity)
               (RenderKeep.avoid_of (map BhvVM.v_s BhvVM.vm_tab ++ ObjWorld.BH3) LevelGvars.lvl_safe_gvars ltac:(vm_compute; reflexivity)) Hfx How).
    - pose proof (RenderKeep.phiw_surf_apart lp bm LevelGvars.level_gvars m Hphi) as Hsa.
      destruct (LevelKeep.post_split lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0 Hdma_floor
                  m m' update_camera_ok_linked12 Hcam_phi Hc Hsa Hok Hphi)
        as (_ & _ & m1 & m2 & F1 & Cs & Ok1 & Ph1 & F2).
      apply (PollKeep.fx_obj_w lp bm Hbm_sym LevelGvars.level_gvars m2 m'
               (RenderKeep.avoid_of PollKeep.ow_ids LevelGvars.level_gvars ltac:(vm_compute; reflexivity))
               ltac:(vm_compute; reflexivity)
               (RenderKeep.avoid_of (map BhvVM.v_s BhvVM.vm_tab ++ ObjWorld.BH3) LevelGvars.level_gvars ltac:(vm_compute; reflexivity)) F2).
      apply (Hcam_ow m1 m2 Cs Ok1 Ph1).
      exact (PollKeep.fx_obj_w lp bm Hbm_sym LevelGvars.lvl_safe_gvars m m1
               (RenderKeep.avoid_of PollKeep.ow_ids LevelGvars.lvl_safe_gvars ltac:(vm_compute; reflexivity))
               ltac:(vm_compute; reflexivity)
               (RenderKeep.avoid_of (map BhvVM.v_s BhvVM.vm_tab ++ ObjWorld.BH3) LevelGvars.lvl_safe_gvars ltac:(vm_compute; reflexivity)) F1 How).
  Qed.
  Notation Hlvl_ow := lvl_ow_linked12.
  (* PROVED (2026-10-26): Mario's render call keeps the object world.  By
     RenderKeep.render_eff it changes loads only in the six render globals
     and in the bytes [64, 72) of Mario's object (its animFrame / animTimer /
     accelAssist header), and every obj_w clause reads the pool only at a
     slot's fields from offset 96 on and its graph words [4, 16) (PollKeep.obj_w_slots) *)
  Lemma render_sym_apart : forall id b, Genv.find_symbol (lp_ge lp) id = Some b ->
    existsb (Pos.eqb id) RenderAnim.render_gvars = false -> ~ RenderKeep.rgb lp RenderAnim.render_gvars b.
  Proof.
    intros id b Hs Hn (id' & Hin & Hs').
    assert (E : id = id') by (eapply Genv.genv_vars_inj; [ exact Hs | exact Hs' ]). subst id'.
    assert (Ht : existsb (Pos.eqb id) RenderAnim.render_gvars = true)
      by (apply existsb_exists; exists id; split; [ exact Hin | apply Pos.eqb_refl ]).
    congruence.
  Qed.

  Lemma render_ow_linked12 : forall m m', Phi m -> OWl m -> RenderFlank.render_call lp bm m m' -> OWl m'.
  Proof.
    intros m m' Hphi How Hc.
    destruct (RenderKeep.render_eff lp H12 bm m m' Hphi Hc) as (mb & mo & Lmo & LD).
    pose proof How as (pool & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    pose proof (ObjWorld.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Cr.
    pose proof (ObjWorld.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as Cm.
    destruct Cm as (k & Hk & _ & Lb & _).
    assert (Lb' : Mem.load Mint32 m bm 136 = Some (ObjWorld.slot_v pool k)) by exact Lb.
    rewrite Lmo in Lb'. unfold ObjWorld.slot_v in Lb'. injection Lb' as Eb Emo. subst mb mo.
    assert (H0 : (0 < ObjWorld.NLIST)%nat) by (unfold ObjWorld.NLIST; lia).
    destruct (ObjLoop.ring_i_spec _ _ _ _ _ (ObjLoop.rings_nth _ _ _ _ Cr 0 H0)) as (_ & Hall).
    destruct (Hall k Hk) as (Rk & _).
    assert (Uo : Ptrofs.unsigned (Ptrofs.repr (k * ObjWorld.OSZ)) = k * ObjWorld.OSZ).
    { apply Ptrofs.unsigned_repr. unfold ObjWorld.OSZ, ObjWorld.NSLOT in *.
      change Ptrofs.max_unsigned with 4294967295. lia. }
    rewrite Uo in LD.
    apply (PollKeep.obj_w_slots m m' (lp_ge lp) bm); [ | | | | | exact How ].
    3: { intros b Hb ch z. apply LD.
         - intros (id & _ & Hs). pose proof (Genv.genv_symb_range _ _ Hs) as R. unfold Plt, Ple in *. lia.
         - left. intro E. subst b. pose proof (Genv.genv_symb_range _ _ S1) as R. unfold Plt, Ple in *. lia. }
    - intros id b Hin Hne Hs ch z. apply LD.
      + apply (render_sym_apart id b Hs). unfold PollKeep.ow_ids in Hin. cbn [In] in Hin.
        repeat (destruct Hin as [<- | Hin]; [ vm_compute; reflexivity | ]). destruct Hin.
      + left. intro E. subst b. apply Hne. eapply Genv.genv_vars_inj; [ exact Hs | exact S1 ].
    - intros pool' Hs'. rewrite S1 in Hs'. injection Hs' as <-.
      intros ch k' off H1 H2 _. apply LD.
      + exact (render_sym_apart _ _ S1 ltac:(vm_compute; reflexivity)).
      + right. unfold ObjWorld.OSZ in *.
        destruct (Z.lt_trichotomy k' k) as [Hlt | [-> | Hgt]]; [ left; nia | lia | right; nia ].
    - intros z Hz. apply LD.
      + exact (render_sym_apart _ _ Hbm_sym ltac:(vm_compute; reflexivity)).
      + left. intro E.
        assert (Ei : level_update._gMarioStates = object_list_processor._gObjectPool)
          by (eapply Genv.genv_vars_inj; [ exact Hbm_sym | rewrite E; exact S1 ]).
        vm_compute in Ei. discriminate Ei.
    - (* the scripts (ow_scr): no render global, not the pool *)
      intros s b Hin Hs ch z. apply LD.
      + apply (render_sym_apart s b Hs).
        exact (RenderKeep.avoid_of (map BhvVM.v_s BhvVM.vm_tab ++ ObjWorld.BH3) RenderAnim.render_gvars
                 ltac:(vm_compute; reflexivity) s Hin).
      + left. intro E. subst b.
        assert (Es : s = object_list_processor._gObjectPool)
          by (eapply Genv.genv_vars_inj; [ exact Hs | exact S1 ]).
        subst s. refine (PollKeep.not_in_of_existsb _ _ _ Hin); vm_compute; reflexivity.
  Qed.
  Notation Hrender_ow := render_ow_linked12.

  Lemma dm_apmd : (prog_defmap platform_displacement.prog) ! object_list_processor._apply_mario_platform_displacement
    = Some (Gfun (Internal platform_displacement.f_apply_mario_platform_displacement)).
  Proof. vm_compute. reflexivity. Qed.
  Lemma apmd_params : fn_params platform_displacement.f_apply_mario_platform_displacement = [].
  Proof. reflexivity. Qed.

  (* the platform callee, PROVED from PlatformKeep + plat_keep_linked12 *)
  Lemma obj_platform_linked12 :
    ObjPhase.call_keeps (lp_ge lp) Pobjl object_list_processor._apply_mario_platform_displacement.
  Proof.
    intros bf fd m vargs t m' vr Hs Hf HP Hev.
    rewrite (ObjPhase.fun_of lp _ _ _ (linked12_LO_platform_displacement lp H12) dm_apmd bf fd Hs Hf) in Hev.
    assert (Hv : vargs = []).
    { inversion Hev; subst.
      match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inversion Hfe; subst end.
      match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
        rewrite apmd_params in Hb; destruct vargs; [ reflexivity | discriminate Hb ] end. }
    subst vargs.
    assert (Hc : PlatformKeep.plat_call lp m m') by (exists t, vr; exact Hev).
    destruct HP as (Hok & Hphi & HD & Hst & Hsa & How).
    destruct (plat_keep_linked12 m m' (conj Hok (conj Hphi (conj HD (conj Hst (conj Hsa How))))) Hc)
      as (Hst' & How').
    split; [ exact (plat_ok_linked12 m m' Hok Hst Hc) | ].
    pose proof (plat_phi_linked12 m m' Hphi Hst Hc) as Hphi'.
    split; [ exact Hphi' | ].
    split; [ rewrite (plat_ad_linked12 m m' Hok Hst Hc); exact HD | ].
    exact (conj Hst' (conj (Hphi_sa_linked12 _ m' Hphi') How')).
  Qed.

  (* the platform UPDATE, PROVED (2026-11-03) from the real
     update_mario_platform (MplatKeep.mplat_keeps): find_floor's contract,
     the floor's object read off ObjWorld.ow_surf_obj (NULL or a still
     pool object: plat_still re-made), the second store into Mario's
     slot's platform field [532, 536), which no obj_w / PhiW clause
     reads.  PHANTOM CHECK: no premise beyond Pobjl, which the frame
     carries from the boot (StartSat). *)
  Lemma obj_mplat_linked12 :
    ObjPhase.call_rel (lp_ge lp) Pobnl Pobjl object_list_processor._update_mario_platform.
  Proof.
    intros bf fd m vargs t m' vr Hs Hf HP Hev.
    rewrite (ObjPhase.fun_of lp _ _ _ (linked12_LO_platform_displacement lp H12) MplatKeep.dm_umop bf fd Hs Hf)
      in Hev.
    assert (Hv : vargs = []).
    { inversion Hev; subst.
      match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inversion Hfe; subst end.
      match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
        destruct vargs; [ reflexivity | cbn [bind_parameter_temps platform_displacement.f_update_mario_platform fn_params] in Hb;
                                        discriminate Hb ] end. }
    subst vargs.
    destruct HP as (Hok & Hphi & HD & _ & _ & How).
    destruct (MplatKeep.mplat_keeps lp H12 bm Hbm_sym bc oc0 SafeB HSafeB_syms Hbc_sym Hoc0
                m t m' vr Hev Hok Hphi HD How) as (Hok' & Hphi' & HD' & Hst' & How').
    exact (conj Hok' (conj Hphi' (conj HD' (conj Hst' (conj (Hphi_sa_linked12 _ m' Hphi') How'))))).
  Qed.

  (* PROVED (2026-11-03, was the row Hobj_surfaces): the real
     clear_dynamic_surfaces (ClearRun.cds_run inverts the generated body:
     nothing under a time stop; else gSurfacesAllocated =
     gNumStaticSurfaces, gSurfaceNodesAllocated = gNumStaticSurfaceNodes,
     and the 768 dynamic partition heads NULL) keeps Pobjl and leaves
     post_clear (ClearKeep.clear_keeps): the counter is NS by obj_w's spool
     pin, each counter store is off every invariant's footprint
     (ClearKeep.gstore_core), and a NULL head only empties a list whose
     nodes and surfaces are dynamic blocks (ClearKeep.hstore_keep).
     PHANTOM CHECK: no premise beyond Pobjl. *)
  Lemma obj_surfaces_linked12 : ObjPhase.call_rel (lp_ge lp) Pobjl
    (fun m => Pobjl m /\ ObjWorld.post_clear (lp_ge lp) m) object_list_processor._clear_dynamic_surfaces.
  Proof.
    intros bf fd m vargs t m' vr Hs Hf HP Hev.
    rewrite (ObjPhase.fun_of lp _ _ _ (linked12_LO_surface_load lp H12) ClearKeep.dm_cds bf fd Hs Hf) in Hev.
    assert (Hv : vargs = []).
    { inversion Hev; subst.
      match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inversion Hfe; subst end.
      match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
        destruct vargs; [ reflexivity | cbn [bind_parameter_temps surface_load.f_clear_dynamic_surfaces fn_params] in Hb;
                                        discriminate Hb ] end. }
    subst vargs.
    destruct HP as (Hok & Hphi & HD & Hst & _ & How).
    destruct (ClearKeep.clear_keeps lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 m t m' vr Hev
                (conj Hok (conj Hphi (conj HD (conj Hst How))))) as ((Hok' & Hphi' & HD' & Hst' & How') & Hpc).
    exact (conj (conj Hok' (conj Hphi' (conj HD' (conj Hst' (conj (Hphi_sa_linked12 _ m' Hphi') How'))))) Hpc).
  Qed.

  Lemma pobj_ow : forall {pf : ClearKeep.PFlag} m, Pobjl m -> OWl m.
  Proof. intros pf m (_ & _ & _ & _ & _ & H). exact H. Qed.

  (* the terrain walk, PROVED (ObjLoop.terrain_keeps_ix, with the surface
     budget: from the post-clear fact and ter_ok, through the rows above) *)
  Lemma obj_terrain_linked12 :
    ObjPhase.call_rel (lp_ge lp) (fun m => Pobjl m /\ ObjWorld.post_clear (lp_ge lp) m) Pobjl
      object_list_processor._update_terrain_objects.
  Proof.
    exact (ObjLoop.terrain_keeps_ix lp H12 bm Pobjl pobj_ow
             (proj1 Hobj_step_terrain) (proj2 Hobj_step_terrain) obj_ctr_linked12).
  Qed.

  (* the window between the clear and the terrain walk keeps the post-clear
     fact: PROVED (it reads symbol blocks only) *)
  Lemma obj_R_store_linked12 : forall ch m b ofs v m', Ple (Genv.genv_next (lp_ge lp)) b ->
    ObjWorld.post_clear (lp_ge lp) m -> Mem.store ch m b ofs v = Some m' -> ObjWorld.post_clear (lp_ge lp) m'.
  Proof. exact (ObjWorld.post_clear_store (lp_ge lp)). Qed.

  (* the non-terrain walk, PROVED (ObjLoop) from the rows above *)
  Lemma obj_nonterrain_linked12 : mario_hole lp bm MWF Phi ->
    ObjPhase.call_keeps (lp_ge lp) Pobnl object_list_processor._update_non_terrain_objects.
  Proof.
    intros Hm. destruct (Hobj_step_nonterrain Hm) as (Hsa & Hts).
    exact (ObjLoop.nonterrain_keeps lp H12 bm Pobnl pobj_ow Hsa Hts obj_ctr_linked12
             FBl obj_blind_linked12 (obj_fresh_linked12 4)).
  Qed.

  Theorem wmotr_noA_height_bound_linked12 :
    forall (init : mem) (is : list mem) (m : mem),
      mem_ok_lp bm MWF init -> Phi init -> PlatformKeep.plat_still lp init -> OWl init ->
      Forall (fun i => PollFlank.pif_a_real (lp_ge lp) i = false) is ->
      reachable mem mem (frame_step lp bm MWF Phi OWl) init is m ->
      y_le bm PHI_YMAX m.
  Proof.
    intros init is m Hok Hphi Hst How HA Hr.
    exact (proj2 (noA_run_height_bound lp bm MWF Phi OWl PHI_YMAX
                    frame_action_linked12 render_ok_linked12 render_phi_linked12
                    obj_clock_linked12 obj_auo_linked12
                    FBl HFBl obj_blind_linked12 (obj_fresh_linked12 240) (ObjPhase.noref_uo lp H12)
                    obj_stores_linked12 (obj_stores_linked12 (pf := ClearKeep.pf_off)) obj_counter_linked12
                    obj_debug_linked12 (ObjWorld.post_clear (lp_ge lp)) obj_R_store_linked12
                    obj_surfaces_linked12 obj_terrain_linked12 obj_collisions_linked12 obj_nonterrain_linked12
                    obj_unload_linked12 obj_mplat_linked12 obj_platform_linked12 Hlvl_ow Hrender_ow
                    lvl_pre_linked12 lvl_post_linked12 seg_action_phi Hphi_y Hphi_sa_linked12
                    srd_ok_linked12 srd_keep_linked12 mid_keep_linked12 poll_ok_linked12
                    init is m Hok Hphi Hst How HA Hr)).
  Qed.

  (* the run invariant the capstone above reads y from: GOAL 1's mem_ok
     holds at every frame boundary of a no-A run too (read by GOAL 1's
     whole-frame capstone, NoAImpliesNoFlyFrame) *)
  Theorem wmotr_noA_run_ok_linked12 :
    forall (init : mem) (is : list mem) (m : mem),
      mem_ok_lp bm MWF init -> Phi init -> PlatformKeep.plat_still lp init -> OWl init ->
      Forall (fun i => PollFlank.pif_a_real (lp_ge lp) i = false) is ->
      reachable mem mem (frame_step lp bm MWF Phi OWl) init is m ->
      mem_ok_lp bm MWF m /\ y_le bm PHI_YMAX m.
  Proof.
    intros init is m Hok Hphi Hst How HA Hr.
    exact ((noA_run_height_bound lp bm MWF Phi OWl PHI_YMAX
                    frame_action_linked12 render_ok_linked12 render_phi_linked12
                    obj_clock_linked12 obj_auo_linked12
                    FBl HFBl obj_blind_linked12 (obj_fresh_linked12 240) (ObjPhase.noref_uo lp H12)
                    obj_stores_linked12 (obj_stores_linked12 (pf := ClearKeep.pf_off)) obj_counter_linked12
                    obj_debug_linked12 (ObjWorld.post_clear (lp_ge lp)) obj_R_store_linked12
                    obj_surfaces_linked12 obj_terrain_linked12 obj_collisions_linked12 obj_nonterrain_linked12
                    obj_unload_linked12 obj_mplat_linked12 obj_platform_linked12 Hlvl_ow Hrender_ow
                    lvl_pre_linked12 lvl_post_linked12 seg_action_phi Hphi_y Hphi_sa_linked12
                    srd_ok_linked12 srd_keep_linked12 mid_keep_linked12 poll_ok_linked12
                    init is m Hok Hphi Hst How HA Hr)).
  Qed.

  (* THE STAR FORM (2026-12-24, TRUST 0.3), same premises as the capstone:
     at every frame boundary a no-A run reaches, red coin #2 is live and
     uncollected, the hidden red-coin star still waits (count < 8, action
     0), and no object in the lists is a star (StarLink.star_out).
     THIS IS CONDITIONAL, and on more than the height: star_out follows
     from the object world OWl, so its content rests on the open rows that
     ask OWl back: Hobj_cou_nt / Hobj_cou_t's native_res_on at bhvMario@9
     (Mario's interactions leave coin #2's INTERACTED bit clear),
     bhvRedCoin@10, bhvHiddenRedCoinStar@2 / @5, and post_keep.
     Those rows CARRY the coin; this theorem does not derive "uncollected"
     from the height bound.
     It also reads the frame's "rest" segments as spec'd (seg_rest_spec
     keeps OWl by definition of frame_step). *)
  Theorem wmotr_noA_star_linked12 :
    forall (init : mem) (is : list mem) (m : mem),
      mem_ok_lp bm MWF init -> Phi init -> PlatformKeep.plat_still lp init -> OWl init ->
      Forall (fun i => PollFlank.pif_a_real (lp_ge lp) i = false) is ->
      reachable mem mem (frame_step lp bm MWF Phi OWl) init is m ->
      StarLink.star_out (lp_ge lp) bm m.
  Proof.
    intros init is m Hok Hphi Hst How HA Hr.
    exact (StarLink.star_out_of_ow _ _ _ (noA_run_ow lp bm MWF Phi OWl
                    frame_action_linked12 render_ok_linked12 render_phi_linked12
                    obj_clock_linked12 obj_auo_linked12
                    FBl HFBl obj_blind_linked12 (obj_fresh_linked12 240) (ObjPhase.noref_uo lp H12)
                    obj_stores_linked12 (obj_stores_linked12 (pf := ClearKeep.pf_off)) obj_counter_linked12
                    obj_debug_linked12 (ObjWorld.post_clear (lp_ge lp)) obj_R_store_linked12
                    obj_surfaces_linked12 obj_terrain_linked12 obj_collisions_linked12 obj_nonterrain_linked12
                    obj_unload_linked12 obj_mplat_linked12 obj_platform_linked12 Hlvl_ow Hrender_ow
                    lvl_pre_linked12 lvl_post_linked12 seg_action_phi Hphi_sa_linked12
                    srd_ok_linked12 srd_keep_linked12 mid_keep_linked12 poll_ok_linked12
                    init is m Hok Hphi Hst How HA Hr)).
  Qed.

End HeightLinked12.

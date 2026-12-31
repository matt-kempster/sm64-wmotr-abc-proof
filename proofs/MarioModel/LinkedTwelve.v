(* P3 slice-1 producer (linked12 LO-pin + ext-pin derivations) AND the
   machine-checked vacuity witness capstone_negative_pin_refuted; consumed
   by the spine capstone NoAImpliesNoFlyTwelve since the #95 repair. *)
(* ====================================================================== *)
(* THE TWELVE-TU LINK (SPINE: P3 slice 1, director-roadmap-2026-07-01).    *)
(*                                                                        *)
(* The MWF-grounded capstone carries 12 per-TU `linkorder` pins plus the   *)
(* negative pin Hrest_ext_only as SEPARATE hypotheses about an abstract    *)
(* lp.  This file derives ALL of them from ONE structural premise:        *)
(*                                                                        *)
(*   linked12 lp  :=  link_chain mario.prog [the 11 other TUs] = Some lp  *)
(*                                                                        *)
(* i.e. lp IS a (left-associated) CompCert link of the twelve generated   *)
(* TUs.  lp itself stays ABSTRACT -- the chain equation is a hypothesis,  *)
(* never computed (computing a whole-program link OOMs; see               *)
(* Generic/SymbolicLinking.v).  Everything is recovered from the linking  *)
(* METATHEORY:                                                            *)
(*                                                                        *)
(*  - the POSITIVE direction (link_chain_linkorder_in): every member TU is*)
(*    linkorder <= lp, via link_linkorder + linkorder_trans.  Discharges  *)
(*    the capstone's LO_mario/LO_sta/.../LO_stp pins.                     *)
(*  - the NEGATIVE direction (link_chain_internal_origin): an Internal    *)
(*    resolution IN lp must originate as an Internal definition in ONE of *)
(*    the twelve TUs (link_fundef can only produce Internal from a side's *)
(*    Internal), via link_prog_inv + PTree.gcombine.  The twelve cheap    *)
(*    per-TU defmap checks (no_internal_ids, vm_compute) prove the pin    *)
(*    for SIXTEEN of the seventeen whitelist ids (linked12_ext_pin) --    *)
(*    and REFUTE it for the seventeenth: vec3f_find_ceil is Internal in   *)
(*    mario.prog, so the capstone's Hrest_ext_only AS STATED is false     *)
(*    for every twelve-TU link (capstone_negative_pin_refuted) -- the     *)
(*    machine-checked vacuity finding of 2026-07-02, REPAIRED 07-05/06:   *)
(*    the capstone pin now covers exempt_ext_ids only and vec3f_find_ceil *)
(*    is a PROVED thirteenth rest case (RestSurface.vfc_pres).            *)
(*                                                                        *)
(* NON-VACUITY (stated honestly): this file does NOT prove that the       *)
(* twelve TUs actually link (that `linked12` is inhabited).  That is the  *)
(* separate P3 satisfiability question -- dischargeable via               *)
(* link_prog_succeeds-style pairwise checks or an offline big-RAM         *)
(* computation.  What this file changes is the KIND of assumption: 13     *)
(* abstract properties of lp collapse into: lp is a link of THE twelve    *)
(* mechanically-generated TUs.                                             *)
(*                                                                        *)
(* WL_exempt is NOT derivable here: its `forall e` admits local envs that *)
(* shadow a function identifier, an env-hygiene fact about runs, not a    *)
(* link-time fact.  It stays on the capstone (same trust bucket as        *)
(* Hglob_valid).                                                          *)
(* ====================================================================== *)

From Coq Require Import ZArith List.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight Linking.
From SM64.Generated Require mario mario_actions_stationary
  mario_actions_moving mario_actions_airborne mario_actions_submerged
  mario_actions_cutscene mario_actions_automatic mario_actions_object
  interaction behavior_actions level_update mario_step surface_collision
  math_util memory game_init object_list_processor audio_data graph_node
  save_file buffers object_helpers area
  libultra_osEepromLongWrite libultra_osEepromWrite libultra_osSiCreateAccessQueue
  libultra_osCreateMesgQueue libultra_osContInit libultra_osInitialize
  behavior_data spawn_object surface_load macro_special_objects wmotr_level_data
  camera rendering_graph_node ingame_menu debug_course mario_anim_data
  audio_external sound_init print behavior_script obj_behaviors
  platform_displacement libultra_osContStartReadData
  spawn_sound debug object_collision obj_behaviors_2 hud wmotr_script level_script
  mario_misc geo_misc level_geo envfx_snow envfx_bubbles skybox screen_transition profiler exec_display_list segment2 libultra_guMtxF2L libultra_guOrthoF libultra_guPerspectiveF libultra_guRotateF libultra_guScaleF libultra_guTranslateF libultra_guLookAtRef libultra_cosf libultra_sinf libultra_NaN libultra_osGetTime libultra_osTimer libultra_osViSwapBuffer libultra_osViInit
  libultra_guNormalize
  shadow draw_tables.
From SM64.Proofs Require Import SymbolicLinking CensusV2 RealFrameLinked
  EngineV2Consumer RestSurface.

Import ListNotations.

(* ---------------------------------------------------------------------- *)
(* The chain.                                                              *)
(* ---------------------------------------------------------------------- *)

Fixpoint link_chain (p : Clight.program) (l : list Clight.program)
  : option Clight.program :=
  match l with
  | nil => Some p
  | q :: l' =>
      match link p q with
      | Some pq => link_chain pq l'
      | None => None
      end
  end.

(* the non-mario TUs, in the capstone's LO_* order.  surface_collision is
   the P1' widening (2026-10-17): its find_floor / find_ceil / wall /
   water / poison bodies are now IN the link, pinned by LO_surf.  The name
   linked12 is kept (docs/RENAMING.md) although the chain has 13 TUs.
   math_util is the second widening (2026-10-17): its vec3/atan2s bodies
   are pinned by LO_math.  It links because pipeline/clightgen.sh's
   extern-array completion table completes every TU's `extern f32
   gSineTable[]` (tarray tfloat 0) to math_util's 5120 entries (TRUST 2.4);
   Linked12Sat's certificate checks the 14-TU chain.  memory is the third
   (2026-10-18): load_patchable_table / dma_read run their real bodies,
   pinned by LO_memory, so set_mario_animation's only externals are the
   libultra DMA calls.  game_init is the fourth (2026-10-20): it holds the
   real definitions of gMarioAnimsBuf and gControllers, which every other
   TU only declares, so without it the boot image gives them no storage.
   object_list_processor is the fifth (2026-10-20): it holds the real
   definitions of the counters find_floor / find_wall / find_ceil write
   (gNumCalls, gNumFindFloorMisses, gFindFloorIncludeSurfaceIntangible);
   without it those stores have no execution from the boot image.
   audio_data (audio/data.c) is the sixth (2026-10-20): it holds the real
   definition of gAudioRandom, which play_mario_jump_sound reads.
   graph_node (engine/graph_node.c) is the seventh (2026-10-21): the real
   bodies of geo_update_animation_frame and retrieve_animation_index, which
   GOAL 1's capstone took as rows.
   save_file (game/save_file.c) and buffers (buffers/buffers.c) are the
   eighth and ninth (2026-10-21): the real body of save_file_set_cap_pos
   (interaction.c's cap-drop call) and the real storage of gSaveBuffer,
   which save_file.c only declares extern.
   object_helpers (game/object_helpers.c) is the tenth (2026-10-21): the
   real bodies of obj_mark_for_deletion, obj_scale and obj_set_held_state,
   which both capstones took as rows (ObjHelpersBodies).
   area (game/area.c) is the eleventh (2026-10-21): the real storage of
   gCurrLevelNum, gCurrCourseNum, gCurrentArea, gMarioSpawnInfo,
   gPlayerSpawnInfos and gCurrSaveFileNum, which every other TU only
   declares (size-0 blocks without it, so HeightFrame.in_wmotr was false on
   every memory reached from boot), and the real get_mario_spawn_type.
   The six libultra TUs are the 12th-17th (2026-10-21, TRUST 3.5 / 4.1):
   the real C below save_file_do_save (osEepromLongWrite, osEepromWrite +
   __osPackEepWriteData / __osEepStatus, the SI access queue,
   osCreateMesgQueue) and the storage it touches (osContInit.c's
   __osContLastCmd and EEPROM timer / queue / buffer, osInitialize.c's
   osClockRate).  Below them is the OS / hardware floor (OsDmaFloor).
   behavior_data (data/behavior_data.c) is the 18th (2026-10-21): the real
   storage of every bhv* behavior script.  Without it each bhv* is a size-0
   extern block, so every `o->behavior == segmented_to_virtual(bhvXxx)`
   compare (pole / tree grabs, held-object checks, get_mario_spawn_type) and
   every script read has no CompCert execution (pointer == needs valid
   pointers, WMotREntry.cmp_size0_stuck).  The other TUs' extern declarations
   are completed to the scripts' real lengths (TRUST 2.4).
   spawn_object (game/spawn_object.c) is the 19th (2026-10-21): the real
   create_object / allocate_object / try_allocate_object / unload_object
   that object_helpers.c's spawn_object_at_origin calls, so the spawn rows
   are proved from real code (SpawnBodies).  Its gObjectPool declaration is
   completed to the definer's 240 slots (TRUST 2.4).
   surface_load (engine/surface_load.c) is the 20th (2026-10-22): the real
   storage of gStaticSurfacePartition / gDynamicSurfacePartition (size-0
   extern blocks without it, so the boot image gave the collision partitions
   no bytes and no find_floor / find_ceil / find_wall_collisions from boot
   had an execution) and of sSurfacePool / sSurfaceNodePool, plus the real
   loaders (alloc_surface_pools, load_area_terrain, clear_dynamic_surfaces,
   load_object_collision_model).
   macro_special_objects (game/macro_special_objects.c) and wmotr_level_data
   (pipeline/tu/wmotr_level_data.c: WMotR's terrain, macro list and the two
   object meshes, the vendor .inc.c files verbatim) are the 33rd and 34th
   (2026-10-22): load_area_terrain calls spawn_special_objects /
   spawn_macro_objects, and reads the level's collision data, which must be
   in memory.  behavior_data's two mesh declarations are completed to the
   definer's (TRUST 2.4).
   camera (game/camera.c) is the 35th (2026-10-22, by decision: the camera
   is part of the ABC question -- HOLP -- and its globals gPlayerCameraState
   / gCamera / gCameraMovementFlags / gCutsceneFocus, which mario.c and
   interaction.c read and write, had a size-0 block in the boot image while
   no linked TU defined them).  Its functions are now Internal: the camera
   calls the Mario code makes (set_camera_mode, set_camera_shake_from_hit,
   ...) resolve to the real camera.c bodies.
   rendering_graph_node (game/rendering_graph_node.c) is the 36th
   (2026-10-22): the render step's scene-graph walk (geo_process_object ->
   geo_set_animation_globals advances every animated object's animFrame,
   including Mario's) and the real storage of gAreaUpdateCounter, which
   graph_node.c's geo_update_animation_frame reads: without it that global
   was a size-0 extern block, so geo_update_animation_frame -- hence
   find_mario_anim_flags_and_translation, update_mario_pos_for_anim and
   return_mario_anim_y_translation (top of pole) -- had no execution from the
   boot image (WMotRRequiresA/RenderFlank.v).
   ingame_menu (game/ingame_menu.c) is the 37th (2026-10-22): the real body of
   reset_red_coins_collected, which load_area_terrain calls, and the storage
   of gRedCoinsCollected it writes; the dialog / menu-mode calls of the
   cutscene actions (create_dialog_box, set_menu_mode, ...) resolve to their
   real bodies.
   debug_course (game/debug_course.c) is the 38th (2026-10-22): the empty
   nop_change_course, which the real lvl_set_current_level calls.
   mario_anim_data (BUILD_DIR/assets/mario_anim_data.c, the vendor's own
   converter output; data only) is the 39th (2026-10-22): the real storage of
   gMarioAnims, the ROM DMA source game_init.c hands setup_dma_table_list.
   As a size-0 block, every load_patchable_table compare
   `addr != list->currentAddr` (memory.c:575) on a valid anim id had no
   CompCert execution (oracle difftest: 523/600 real frames stuck).
   game_init's declaration is completed to the definer's (TRUST 2.4).
   audio_external (audio/external.c) and sound_init (game/sound_init.c) are
   the 40th and 41st (2026-10-23): the GAME-THREAD side of audio.  play_sound,
   stop_sound(s), the music queue, the volume fades and the background-noise /
   cap / shell music wrappers the Mario code calls resolve to their real
   bodies.  The audio thread (synthesis, the sequence player, RSP) stays out
   of scope; its one entry these bodies reach is load_sequence (audio/load.c,
   not linked), a labeled open audio premise (TRUST 4.1).
   print (game/print.c) is the 42nd (2026-10-23): mario.c's
   debug_print_speed_action_normal calls print_text_fmt_int, which now
   resolves to its real body (mem_pool_alloc from gEffectsMemoryPool, an
   sTextLabels entry), walked in PrintBodies.
   behavior_script (engine/behavior_script.c) is the 43rd and obj_behaviors
   (game/obj_behaviors.c) the 44th (2026-10-23): camera.c's shake dispatcher
   calls random_float, and interaction.c's pss_end_slide calls
   spawn_default_star; both now resolve to their real bodies (MenuBodies,
   SpawnStarBody).
   platform_displacement (game/platform_displacement.c) is the 45th
   (2026-10-23): HeightFrame's seg_platform is the real
   apply_mario_platform_displacement (PlatformKeep).
   libultra_osContStartReadData (libultra osContStartReadData.c) is the 46th
   (2026-10-23): the controller poll.  game_init.c's read_controller_inputs
   calls osContGetReadData, and the game loop osContStartReadData; both now
   resolve to their real bodies (PollFlank), and the TU defines the real
   storage of the PIF RAM image __osContPifRam that the SI DMA fills.

   spawn_sound (game/spawn_sound.c), debug (game/debug.c) and
   object_collision (game/object_collision.c) are TUs 47, 48, 49
   (2026-10-24, OBJECTS phase S1): the object sound helpers, the debug-info
   storage (sDebugPage, ...) and helpers, and detect_object_collisions --
   what update_objects and the live WMotR natives call.
   obj_behaviors_2 (game/obj_behaviors_2.c) is TU 50 (2026-10-24): the
   live WMotR native bhv_red_coin_star_marker_init (reds_star_marker.inc.c;
   bhv_hidden_red_coin_star_init spawns bhvRedCoinStarMarker) and the
   obj_behaviors_2 helpers the object natives share.
   hud (game/hud.c) is TU 51 (2026-10-24): update_camera's call tree calls
   set_hud_camera_status, whose real body stores the hud.c static
   sCameraHUDStatus (UpdateCameraBody).  TUs 47-50 come before it in every
   per-TU list (spliced 2026-10-25).
   From mario_misc on: the drawing code (docs/drawing-plan.md). *)
Definition tu_rest : list Clight.program :=
  [ mario_actions_stationary.prog;
    mario_actions_moving.prog;
    mario_actions_airborne.prog;
    mario_actions_submerged.prog;
    mario_actions_cutscene.prog;
    mario_actions_automatic.prog;
    mario_actions_object.prog;
    interaction.prog;
    behavior_actions.prog;
    level_update.prog;
    mario_step.prog;
    surface_collision.prog;
    math_util.prog;
    memory.prog;
    game_init.prog;
    object_list_processor.prog;
    audio_data.prog;
    graph_node.prog;
    save_file.prog;
    buffers.prog;
    object_helpers.prog;
    area.prog;
    libultra_osEepromLongWrite.prog;
    libultra_osEepromWrite.prog;
    libultra_osSiCreateAccessQueue.prog;
    libultra_osCreateMesgQueue.prog;
    libultra_osContInit.prog;
    libultra_osInitialize.prog;
    behavior_data.prog;
    spawn_object.prog;
    surface_load.prog;
    macro_special_objects.prog;
    wmotr_level_data.prog;
    camera.prog;
    rendering_graph_node.prog;
    ingame_menu.prog;
    debug_course.prog;
    mario_anim_data.prog;
    audio_external.prog;
    sound_init.prog;
    print.prog;
    behavior_script.prog;
    obj_behaviors.prog;
    platform_displacement.prog;
    libultra_osContStartReadData.prog;
    spawn_sound.prog;
    debug.prog;
    object_collision.prog;
    obj_behaviors_2.prog;
    hud.prog;
    (* TUs 52 / 53 (2026-11-01, the GOAL 2 real-order witness): WMotR's
       level script (levels/wmotr/script.c: the OBJECT commands' words)
       and engine/level_script.c (the real level_cmd_place_object,
       run per OBJECT command to build the area's SpawnInfo list) *)
    wmotr_script.prog;
    level_script.prog;
    mario_misc.prog;
    geo_misc.prog;
    level_geo.prog;
    envfx_snow.prog;
    envfx_bubbles.prog;
    skybox.prog;
    screen_transition.prog;
    profiler.prog;
    exec_display_list.prog;
    segment2.prog;
    libultra_guMtxF2L.prog;
    libultra_guOrthoF.prog;
    libultra_guPerspectiveF.prog;
    libultra_guRotateF.prog;
    libultra_guScaleF.prog;
    libultra_guTranslateF.prog;
    libultra_guLookAtRef.prog;
    libultra_cosf.prog;
    libultra_sinf.prog;
    libultra_NaN.prog;
    libultra_osGetTime.prog;
    libultra_osTimer.prog;
    libultra_osViSwapBuffer.prog;
    libultra_osViInit.prog;
    libultra_guNormalize.prog;
    shadow.prog;
    draw_tables.prog ].

Definition linked12 (lp : Clight.program) : Prop :=
  link_chain mario.prog tu_rest = Some lp.

(* ---------------------------------------------------------------------- *)
(* Positive direction: every member TU is linkorder <= lp.                 *)
(* ---------------------------------------------------------------------- *)

Lemma link_chain_linkorder_base :
  forall l p lp, link_chain p l = Some lp -> linkorder p lp.
Proof.
  induction l as [| q l IH]; intros p lp Hc; cbn in Hc.
  - injection Hc as <-. apply linkorder_refl.
  - destruct (link p q) as [pq |] eqn:Hpq; [| discriminate].
    apply linkorder_trans with pq.
    + exact (proj1 (link_linkorder _ _ _ Hpq)).
    + exact (IH _ _ Hc).
Qed.

Lemma link_chain_linkorder_in :
  forall l p lp q, In q l -> link_chain p l = Some lp -> linkorder q lp.
Proof.
  induction l as [| r l IH]; intros p lp q Hin Hc; cbn in Hc.
  - destruct Hin.
  - destruct (link p r) as [pr |] eqn:Hpr; [| discriminate].
    destruct Hin as [-> | Hin].
    + apply linkorder_trans with pr.
      * exact (proj2 (link_linkorder _ _ _ Hpr)).
      * exact (link_chain_linkorder_base _ _ _ Hc).
    + exact (IH _ _ _ Hin Hc).
Qed.

Section Linked12LO.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.

  Lemma linked12_LO_mario : linkorder mario.prog lp.
  Proof. exact (link_chain_linkorder_base _ _ _ H12). Qed.

  Lemma linked12_LO_sta : linkorder mario_actions_stationary.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_eq _ _) H12).
  Qed.
  Lemma linked12_LO_mov : linkorder mario_actions_moving.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_eq _ _)) H12).
  Qed.
  Lemma linked12_LO_air : linkorder mario_actions_airborne.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))) H12).
  Qed.
  Lemma linked12_LO_sub : linkorder mario_actions_submerged.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))) H12).
  Qed.
  Lemma linked12_LO_cut : linkorder mario_actions_cutscene.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))) H12).
  Qed.
  Lemma linked12_LO_aut : linkorder mario_actions_automatic.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))) H12).
  Qed.
  Lemma linked12_LO_obj : linkorder mario_actions_object.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))) H12).
  Qed.
  Lemma linked12_LO_int : linkorder interaction.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))) H12).
  Qed.
  Lemma linked12_LO_beh : linkorder behavior_actions.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))) H12).
  Qed.
  Lemma linked12_LO_lvl : linkorder level_update.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))) H12).
  Qed.
  Lemma linked12_LO_stp : linkorder mario_step.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))) H12).
  Qed.
  Lemma linked12_LO_surf : linkorder surface_collision.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))) H12).
  Qed.
  Lemma linked12_LO_math : linkorder math_util.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))) H12).
  Qed.
  Lemma linked12_LO_memory : linkorder memory.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))) H12).
  Qed.
  Lemma linked12_LO_graph_node : linkorder graph_node.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_save : linkorder save_file.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_buffers : linkorder buffers.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_object_helpers : linkorder object_helpers.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_area : linkorder area.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_ultra_elw : linkorder libultra_osEepromLongWrite.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_ultra_ew : linkorder libultra_osEepromWrite.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_ultra_si : linkorder libultra_osSiCreateAccessQueue.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_ultra_cmq : linkorder libultra_osCreateMesgQueue.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_ultra_ci : linkorder libultra_osContInit.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_ultra_init : linkorder libultra_osInitialize.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_spawn_object : linkorder spawn_object.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_surface_load : linkorder surface_load.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_macro_special_objects : linkorder macro_special_objects.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_rendering_graph_node : linkorder rendering_graph_node.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_wmotr_level_data : linkorder wmotr_level_data.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_camera : linkorder camera.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_ingame_menu : linkorder ingame_menu.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_debug_course : linkorder debug_course.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_mario_anim_data : linkorder mario_anim_data.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_audio_external : linkorder audio_external.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_sound_init : linkorder sound_init.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_print : linkorder print.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_behavior_script : linkorder behavior_script.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_obj_behaviors : linkorder obj_behaviors.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_platform_displacement : linkorder platform_displacement.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_libultra_osContStartReadData : linkorder libultra_osContStartReadData.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))))))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_spawn_sound : linkorder spawn_sound.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))))))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_debug : linkorder debug.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))))))))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_object_collision : linkorder object_collision.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))))))))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_obj_behaviors_2 : linkorder obj_behaviors_2.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))))))))))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_hud : linkorder hud.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))))))))))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_wmotr_script : linkorder wmotr_script.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))))))))))))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_level_script : linkorder level_script.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))))))))))))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_behavior_data : linkorder behavior_data.prog lp.
  Proof.
    exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))))))))))))))) H12).
  Qed.
  Lemma linked12_LO_mario_misc : linkorder mario_misc.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 52 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_geo_misc : linkorder geo_misc.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 53 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_level_geo : linkorder level_geo.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 54 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_envfx_snow : linkorder envfx_snow.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 55 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_envfx_bubbles : linkorder envfx_bubbles.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 56 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_skybox : linkorder skybox.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 57 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_screen_transition : linkorder screen_transition.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 58 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_profiler : linkorder profiler.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 59 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_exec_display_list : linkorder exec_display_list.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 60 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_segment2 : linkorder segment2.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 61 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_libultra_guMtxF2L : linkorder libultra_guMtxF2L.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 62 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_libultra_guOrthoF : linkorder libultra_guOrthoF.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 63 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_libultra_guPerspectiveF : linkorder libultra_guPerspectiveF.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 64 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_libultra_guRotateF : linkorder libultra_guRotateF.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 65 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_libultra_guScaleF : linkorder libultra_guScaleF.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 66 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_libultra_guTranslateF : linkorder libultra_guTranslateF.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 67 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_libultra_guLookAtRef : linkorder libultra_guLookAtRef.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 68 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_libultra_cosf : linkorder libultra_cosf.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 69 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_libultra_sinf : linkorder libultra_sinf.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 70 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_libultra_NaN : linkorder libultra_NaN.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 71 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_libultra_osGetTime : linkorder libultra_osGetTime.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 72 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_libultra_osTimer : linkorder libultra_osTimer.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 73 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_libultra_osViSwapBuffer : linkorder libultra_osViSwapBuffer.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 74 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_libultra_osViInit : linkorder libultra_osViInit.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 75 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_libultra_guNormalize : linkorder libultra_guNormalize.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 76 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_shadow : linkorder shadow.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 77 apply in_cons. apply in_eq.
  Qed.
  Lemma linked12_LO_draw_tables : linkorder draw_tables.prog lp.
  Proof.
    refine (link_chain_linkorder_in _ _ _ _ _ H12). unfold tu_rest. do 78 apply in_cons. apply in_eq.
  Qed.
End Linked12LO.

(* ---------------------------------------------------------------------- *)
(* Negative direction: an Internal in the link came from one side.         *)
(* ---------------------------------------------------------------------- *)

(* one link step: an Internal entry of the linked defmap originates in     *)
(* p1's or p2's defmap.  By link_prog_inv the linked defs are the          *)
(* PTree.combine of the two defmaps under link_prog_merge, and             *)
(* link_fundef produces an Internal only from a side that is already that  *)
(* Internal (External+External links to External; Internal+Internal        *)
(* doesn't link).                                                          *)
(* the linker instances are Global Opaque (Ctypes/Linking); the analysis
   below needs their bodies for cbn/unfold -- file-locally transparent.
   GOTCHA: TWO Linker_fundef instances exist (Linking.v's for AST.fundef,
   Ctypes.v's for Ctypes.fundef) and Linking shadows Ctypes in this file's
   import order -- the Clight globdefs use CTYPES's, so qualify it. *)
Local Transparent Ctypes.Linker_fundef Linker_program Linker_prog Linker_def
  Linker_vardef Linker_varinit.

Lemma link_program_internal_origin :
  forall (p1 p2 p : Clight.program) (fid : ident) (f : Clight.function),
    link p1 p2 = Some p ->
    (prog_defmap p) ! fid = Some (Gfun (Internal f)) ->
    (prog_defmap p1) ! fid = Some (Gfun (Internal f)) \/
    (prog_defmap p2) ! fid = Some (Gfun (Internal f)).
Proof.
  intros p1 p2 p fid f Hlink Hdm.
  Local Transparent Linker_program.
  unfold link, Linker_program, link_program in Hlink.
  destruct (link (program_of_program p1) (program_of_program p2))
    as [p0 |] eqn:HLP; [| discriminate].
  destruct (lift_option (link (prog_types p1) (prog_types p2)))
    as [[typs EQ] | ]; [| discriminate].
  destruct (link_build_composite_env (prog_types p1) (prog_types p2) typs
              (prog_comp_env p1) (prog_comp_env p2)
              (prog_comp_env_eq p1) (prog_comp_env_eq p2) EQ)
    as [env [P Q]].
  injection Hlink as <-.
  (* the Clight-level defmap of the built record IS p0's defmap -- by
     kernel conversion (prog_defs of the built record projects to
     AST.prog_defs p0), no tactic-level unfolding needed *)
  assert (Hdm0 : (prog_defmap p0) ! fid = Some (Gfun (Internal f)))
    by exact Hdm.
  clear Hdm.
  (* now decompose the AST-level link p0 *)
  Local Transparent Linker_prog.
  unfold link, Linker_prog in HLP.
  apply link_prog_inv in HLP.
  destruct HLP as (_ & _ & ->).
  rewrite prog_defmap_elements in Hdm0.
  rewrite PTree.gcombine in Hdm0 by reflexivity.
  unfold link_prog_merge in Hdm0.
  rename Hdm0 into Hdm.
  destruct ((prog_defmap (program_of_program p1)) ! fid) as [gd1 |] eqn:H1;
    destruct ((prog_defmap (program_of_program p2)) ! fid) as [gd2 |] eqn:H2.
  - (* both sides: link_def analysis.  All scrutinees become constructors
       after the destructs and every argument is a variable, so cbn fully
       iota-reduces the (Transparent'd) instance projections safely. *)
    destruct gd1 as [fd1 | v1]; destruct gd2 as [fd2 | v2];
      try (cbn in Hdm; discriminate).
    + (* Gfun/Gfun: link_fundef *)
      destruct fd1 as [f1 | ef1 targs1 tres1 cc1];
        destruct fd2 as [f2 | ef2 targs2 tres2 cc2].
      * cbn in Hdm; discriminate.
      * (* Internal/External: survives only for EF_external, as fd1.
           NOTE the destruct..eqn:H1 above generalized the defmap lookup
           in the CONCLUSION too (destruct-rewrites-hypotheses), so the
           left disjunct is literally Hdm's statement. *)
        destruct ef2; cbn in Hdm; try discriminate.
        left. exact Hdm.
      * (* External/Internal: survives only for EF_external, as fd2 *)
        destruct ef1; cbn in Hdm; try discriminate.
        right. exact Hdm.
      * (* External/External: links to an External, never Internal *)
        cbn in Hdm.
        destruct (external_function_eq ef1 ef2 && typelist_eq targs1 targs2 &&
                  type_eq tres1 tres2 && calling_convention_eq cc1 cc2);
          cbn in Hdm; discriminate.
    + (* Gvar/Gvar: links to a Gvar, never Gfun.  Extract the vardef-link
         scrutinee SYNTACTICALLY from Hdm (naming it via `destruct (link
         v1 v2)` re-elaborates the typeclass instance and can pick a
         different one, leaving Hdm untouched). *)
      cbn in Hdm.
      match type of Hdm with
      | context [match ?X with Some _ => _ | None => _ end] => destruct X
      end; cbn in Hdm; discriminate.
  - (* left only: the merge is Some gd1 itself *)
    left. exact Hdm.
  - (* right only *)
    right. exact Hdm.
  - discriminate.
Qed.

(* restore opacity: downstream lemmas' cbn/destruct must see the same
   stuck `link p q` projection form the pre-Transparent lemmas saw. *)
Local Opaque Ctypes.Linker_fundef Linker_program Linker_prog Linker_def
  Linker_vardef Linker_varinit.

(* the whole chain: an Internal in lp originates in the base or a member. *)
Lemma link_chain_internal_origin :
  forall l (p lp : Clight.program) (fid : ident) (f : Clight.function),
    link_chain p l = Some lp ->
    (prog_defmap lp) ! fid = Some (Gfun (Internal f)) ->
    (prog_defmap p) ! fid = Some (Gfun (Internal f)) \/
    (exists q, In q l /\ (prog_defmap q) ! fid = Some (Gfun (Internal f))).
Proof.
  induction l as [| r l IH]; intros p lp fid f Hc Hdm; cbn in Hc.
  - injection Hc as <-. left. exact Hdm.
  - destruct (link p r) as [pr |] eqn:Hpr; [| discriminate].
    destruct (IH _ _ _ _ Hc Hdm) as [Hpr' | (q & Hq & Hqdm)].
    + destruct (link_program_internal_origin _ _ _ _ _ Hpr Hpr')
        as [Hp | Hr].
      * left. exact Hp.
      * right. exists r. split; [left; reflexivity | exact Hr].
    + right. exists q. split; [right; exact Hq | exact Hqdm].
Qed.

(* ---------------------------------------------------------------------- *)
(* The decidable per-TU check + the exempt-whitelist discharge.            *)
(* ---------------------------------------------------------------------- *)

(* boolean: program p defines NO ident of l as an Internal function *)
Definition no_internal_ids (p : Clight.program) (l : list ident) : bool :=
  forallb (fun fid =>
             match (prog_defmap p) ! fid with
             | Some (Gfun (Internal _)) => false
             | _ => true
             end) l.

Lemma no_internal_ids_correct :
  forall p l fid f,
    no_internal_ids p l = true ->
    mem_id fid l = true ->
    (prog_defmap p) ! fid <> Some (Gfun (Internal f)).
Proof.
  intros p l fid f Hall Hmem Hdm.
  unfold no_internal_ids in Hall.
  rewrite forallb_forall in Hall.
  unfold mem_id in Hmem.
  apply existsb_exists in Hmem.
  destruct Hmem as (fid' & Hin & Heq).
  apply Pos.eqb_eq in Heq. subst fid'.
  specialize (Hall fid Hin).
  rewrite Hdm in Hall. discriminate.
Qed.

(* THE VACUITY FINDING (2026-07-02).  The capstone's negative pin
   Hrest_ext_only ranges over ALL of exempt_callees + the music helper.
   But vec3f_find_ceil is an INTERNAL function of mario.prog itself
   (vendor/sm64/src/game/mario.c:547, generated/mario.v f_vec3f_find_ceil)
   -- so LO_mario forces an Internal resolution into lp and the pin as
   stated is REFUTABLE (capstone_negative_pin_refuted below): the live
   real_mwf capstone's hypothesis set is JOINTLY UNSATISFIABLE for the
   intended link.  RestSurface's "checked: no Definition f_<sym> anywhere
   under generated/" claim was wrong for this one symbol.  The repair
   (route vec3f_find_ceil through a pinned 13th rest case with a gated,
   non-phantom obligation) is tracked as the top follow-up task; until
   then this file proves the pin for the SIXTEEN genuinely-external ids
   (truly_ext_pin_ids). *)
(* THE AUDIO LINK (2026-10-23): sound_init.c and audio/external.c are TUs
   40 and 41, so play_infinite_stairs_music, stop_cap_music,
   fadeout_cap_music and play_sound have Internal bodies: the music helper
   left this list and the three whitelist ids were lifted
   (RestSurface.lifted_ids).  print.c is linked too (the 42nd TU), so what is left is sqrtf alone. *)
Definition truly_ext_pin_ids : list ident := exempt_ext_ids.

(* the twelve cheap computations (each a per-TU defmap sweep) *)
Lemma no_internal_mario :
  no_internal_ids mario.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_sta :
  no_internal_ids mario_actions_stationary.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_mov :
  no_internal_ids mario_actions_moving.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_air :
  no_internal_ids mario_actions_airborne.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_sub :
  no_internal_ids mario_actions_submerged.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_cut :
  no_internal_ids mario_actions_cutscene.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_aut :
  no_internal_ids mario_actions_automatic.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_obj :
  no_internal_ids mario_actions_object.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_int :
  no_internal_ids interaction.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_beh :
  no_internal_ids behavior_actions.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_lvl :
  no_internal_ids level_update.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_stp :
  no_internal_ids mario_step.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_surf :
  no_internal_ids surface_collision.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_math :
  no_internal_ids math_util.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_memory :
  no_internal_ids memory.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_game_init :
  no_internal_ids game_init.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_olp :
  no_internal_ids object_list_processor.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_audio_data :
  no_internal_ids audio_data.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_graph_node :
  no_internal_ids graph_node.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_save_file :
  no_internal_ids save_file.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_buffers :
  no_internal_ids buffers.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_object_helpers :
  no_internal_ids object_helpers.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_area :
  no_internal_ids area.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_ultra_elw :
  no_internal_ids libultra_osEepromLongWrite.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_ultra_ew :
  no_internal_ids libultra_osEepromWrite.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_ultra_si :
  no_internal_ids libultra_osSiCreateAccessQueue.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_ultra_cmq :
  no_internal_ids libultra_osCreateMesgQueue.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_ultra_ci :
  no_internal_ids libultra_osContInit.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_ultra_init :
  no_internal_ids libultra_osInitialize.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_behavior_data :
  no_internal_ids behavior_data.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_spawn_object :
  no_internal_ids spawn_object.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_surface_load :
  no_internal_ids surface_load.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_macro_special_objects :
  no_internal_ids macro_special_objects.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_wmotr_level_data :
  no_internal_ids wmotr_level_data.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_camera :
  no_internal_ids camera.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_rendering_graph_node :
  no_internal_ids rendering_graph_node.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_ingame_menu :
  no_internal_ids ingame_menu.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_debug_course :
  no_internal_ids debug_course.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_mario_anim_data :
  no_internal_ids mario_anim_data.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_audio_external :
  no_internal_ids audio_external.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_sound_init :
  no_internal_ids sound_init.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_print :
  no_internal_ids print.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_behavior_script :
  no_internal_ids behavior_script.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_obj_behaviors :
  no_internal_ids obj_behaviors.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_platform_displacement :
  no_internal_ids platform_displacement.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_libultra_osContStartReadData :
  no_internal_ids libultra_osContStartReadData.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_spawn_sound :
  no_internal_ids spawn_sound.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_debug :
  no_internal_ids debug.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_object_collision :
  no_internal_ids object_collision.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_obj_behaviors_2 :
  no_internal_ids obj_behaviors_2.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_hud :
  no_internal_ids hud.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_wmotr_script :
  no_internal_ids wmotr_script.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_level_script :
  no_internal_ids level_script.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_mario_misc :
  no_internal_ids mario_misc.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_geo_misc :
  no_internal_ids geo_misc.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_level_geo :
  no_internal_ids level_geo.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_envfx_snow :
  no_internal_ids envfx_snow.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_envfx_bubbles :
  no_internal_ids envfx_bubbles.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_skybox :
  no_internal_ids skybox.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_screen_transition :
  no_internal_ids screen_transition.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_profiler :
  no_internal_ids profiler.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_exec_display_list :
  no_internal_ids exec_display_list.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_segment2 :
  no_internal_ids segment2.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_libultra_guMtxF2L :
  no_internal_ids libultra_guMtxF2L.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_libultra_guOrthoF :
  no_internal_ids libultra_guOrthoF.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_libultra_guPerspectiveF :
  no_internal_ids libultra_guPerspectiveF.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_libultra_guRotateF :
  no_internal_ids libultra_guRotateF.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_libultra_guScaleF :
  no_internal_ids libultra_guScaleF.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_libultra_guTranslateF :
  no_internal_ids libultra_guTranslateF.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_libultra_guLookAtRef :
  no_internal_ids libultra_guLookAtRef.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_libultra_cosf :
  no_internal_ids libultra_cosf.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_libultra_sinf :
  no_internal_ids libultra_sinf.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_libultra_NaN :
  no_internal_ids libultra_NaN.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_libultra_osGetTime :
  no_internal_ids libultra_osGetTime.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_libultra_osTimer :
  no_internal_ids libultra_osTimer.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_libultra_osViSwapBuffer :
  no_internal_ids libultra_osViSwapBuffer.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_libultra_osViInit :
  no_internal_ids libultra_osViInit.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_libultra_guNormalize :
  no_internal_ids libultra_guNormalize.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_shadow :
  no_internal_ids shadow.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma no_internal_draw_tables :
  no_internal_ids draw_tables.prog truly_ext_pin_ids = true.
Proof. vm_compute. reflexivity. Qed.

(* resolves_lp -> defmap entry (the genv->defmap bridge, spike-style) *)
Lemma resolves_defmap :
  forall (lp : Clight.program) (fid : ident) (fd : Clight.fundef),
    resolves_lp lp fid fd ->
    (prog_defmap lp) ! fid = Some (Gfun fd).
Proof.
  intros lp fid fd (b & Hsym & Hff).
  rewrite Genv.find_funct_find_funct_ptr in Hff.
  apply (proj2 (Genv.find_def_symbol _ _ _)).
  exists b. split.
  - exact Hsym.
  - apply (proj1 (Genv.find_funct_ptr_iff _ _ _)). exact Hff.
Qed.

(* the pin, PROVED for the sixteen genuinely-external ids: none of them
   has an Internal body in ANY of the twelve TUs, so none resolves
   Internal in any twelve-TU link. *)
Theorem linked12_ext_pin :
  forall lp, linked12 lp ->
  forall (fid : ident) (f : Clight.function),
    mem_id fid exempt_ext_ids = true ->
    ~ resolves_lp lp fid (Internal f).
Proof.
  intros lp H12 fid f Hmem Hres.
  apply resolves_defmap in Hres.
  destruct (link_chain_internal_origin _ _ _ _ _ H12 Hres)
    as [Hbase | (q & Hq & Hqdm)].
  - exact (no_internal_ids_correct _ _ _ _ no_internal_mario Hmem Hbase).
  - destruct Hq as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
    + exact (no_internal_ids_correct _ _ _ _ no_internal_sta Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_mov Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_air Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_sub Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_cut Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_aut Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_obj Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_int Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_beh Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_lvl Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_stp Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_surf Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_math Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_memory Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_game_init Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_olp Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_audio_data Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_graph_node Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_save_file Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_buffers Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_object_helpers Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_area Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_ultra_elw Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_ultra_ew Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_ultra_si Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_ultra_cmq Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_ultra_ci Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_ultra_init Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_behavior_data Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_spawn_object Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_surface_load Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_macro_special_objects Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_wmotr_level_data Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_camera Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_rendering_graph_node Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_ingame_menu Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_debug_course Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_mario_anim_data Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_audio_external Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_sound_init Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_print Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_behavior_script Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_obj_behaviors Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_platform_displacement Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_libultra_osContStartReadData Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_spawn_sound Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_debug Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_object_collision Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_obj_behaviors_2 Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_hud Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_wmotr_script Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_level_script Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_mario_misc Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_geo_misc Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_level_geo Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_envfx_snow Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_envfx_bubbles Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_skybox Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_screen_transition Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_profiler Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_exec_display_list Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_segment2 Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_libultra_guMtxF2L Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_libultra_guOrthoF Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_libultra_guPerspectiveF Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_libultra_guRotateF Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_libultra_guScaleF Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_libultra_guTranslateF Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_libultra_guLookAtRef Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_libultra_cosf Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_libultra_sinf Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_libultra_NaN Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_libultra_osGetTime Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_libultra_osTimer Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_libultra_osViSwapBuffer Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_libultra_osViInit Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_libultra_guNormalize Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_shadow Hmem Hqdm).
    + exact (no_internal_ids_correct _ _ _ _ no_internal_draw_tables Hmem Hqdm).
Qed.

(* ---------------------------------------------------------------------- *)
(* THE VACUITY WITNESS: the capstone's Hrest_ext_only, AS STATED, is       *)
(* FALSE for every twelve-TU link -- mario.prog itself defines             *)
(* vec3f_find_ceil internally, and linkorder forces that body into lp.     *)
(* Consequence: the live real_mwf capstone's hypothesis set (LO_mario +    *)
(* Hrest_ext_only) is jointly unsatisfiable for the intended link, i.e.   *)
(* the theorem is VACUOUS until the pin is repaired.                       *)
(* ---------------------------------------------------------------------- *)

(* mario_defmap_vfc now comes from RestSurface (the #95 repair home) *)

Lemma vfc_in_exempt :
  mem_id mario._vec3f_find_ceil exempt_callees = true.
Proof. vm_compute. reflexivity. Qed.

Theorem capstone_negative_pin_refuted :
  forall lp, linked12 lp ->
    ~ (forall (fid : ident) (f : Clight.function),
         mem_id fid exempt_callees = true \/
         fid = mario._play_infinite_stairs_music ->
         ~ resolves_lp lp fid (Internal f)).
Proof.
  intros lp H12 Hpin.
  destruct (linkorder_resolves_funct lp mario.prog mario._vec3f_find_ceil
              mario.f_vec3f_find_ceil (linked12_LO_mario lp H12)
              mario_defmap_vfc)
    as (b & Hsym & Hff).
  apply (Hpin mario._vec3f_find_ceil mario.f_vec3f_find_ceil
           (or_introl vfc_in_exempt)).
  exists b. split.
  - exact Hsym.
  - rewrite Genv.find_funct_find_funct_ptr. exact Hff.
Qed.

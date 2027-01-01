(* spine-root: the GOAL-2 capstone -- a no-A run keeps Mario's height
   (MarioState.pos[1]) at or below YMAX, over the composed real game frame
   whose Mario-action segment is GOAL 1's proved frame on any twelve-TU link. *)
(* One frame: the controller poll; play_mode_normal's level slices around ONE
   real area_update_objects call (Mario's action runs inside it); drawing.
   A run that starts well-formed and in Phi, with A on no live port in the
   hardware's reply every frame, keeps y <= YMAX = 2796.  Red coin #2 (y =
   3140) needs y >= 3140 - 160.  YMAX = K + 372: K = 2424 is the top of the
   wing-cap box, 372 the slide-kick bounce's apex.
   What is assumed: the Hypothesis lines of the last section; docs/TRUST.md
   lists them all.  The carries of the labeled segments are stated inside
   the step, not as rows over every memory matching the load clauses: that
   would be false, since such a memory may break MWF elsewhere. *)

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
From SM64.Proofs.WMotRRequiresA Require ObjVmSwap MovLeaves StatLeaves IntLeaves.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld FfRow AhwRow KbRow FpuFloor ExtInert.
From SM64.Proofs.WMotRRequiresA Require PoleXc PoleCasesT LsContract AudioInv DmaContent.
From SM64.Proofs.WMotRRequiresA Require RenderFlank RenderKeep AnimWorld PlatformKeep PollFlank.
From SM64.Proofs.WMotRRequiresA Require LevelGvars LevelFlank LevelKeep PollKeep MidKeep CamRows MplatKeep ClearKeep ObjStores.
From SM64.Proofs.WMotRRequiresA Require ObjPhase ObjWorld ObjLoop StepFree BhvVM UnloadKeep UnloadRows UnloadPc UnloadSi.
From SM64.Proofs.WMotRRequiresA Require FpuValue ObjStores.
From SM64.Proofs.WMotRRequiresA Require SafeSet HoldSpine HoldRest HoldReal PauseCall PauseKeep SqrtIeee EmaRow TurnRow LidDone MarioDryRow MarioTurnW DryRow CamPhi.
From SM64.Proofs.WMotRRequiresA Require CollSlots CollWalk DebugKeep BlindKeep BhvStep ObjStep CtrRow SpawnRow NvTab StarLink.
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

  (* The controller poll, the real calls. i is the memory read_controller_inputs starts from: its PIF
     image holds the bytes the HARDWARE delivered, which is what the no-A premise reads
     (PollFlank.pif_a_real). m0 is the memory after the poll. *)
  Definition seg_input_spec (m i m0 : mem) : Prop :=
    (exists i0, (i0 = m \/ PollFlank.srd_call lp m i0) /\ MidKeep.mid_call lp i0 i)
    /\ PollFlank.rci_call lp i m0.

  (* The real call plus one labeled premise: Mario's surfaces are not in D_8032FEC0's block. Not a
     frame segment: it runs inside the objects call. *)
  Definition seg_platform_spec (m m' : mem) : Prop :=
    PlatformKeep.plat_call lp m m'.

  (* ONE real call of area_update_objects, plus the labeled premise the platform step needs.
     bhv_mario_update reaches execute_mario_action inside it (mario_hole below). *)
  Definition seg_objects_spec (m m' : mem) : Prop :=
    ObjPhase.objects_call lp m m'.

  (* The level phase: play_mode_normal's body cut at its area_update_objects call. Labeled besides the
     slices (TRUST 0.7): Mario's surfaces are not in a level global's block. *)
  Definition seg_level_pre_spec (m m' : mem) : Prop :=
    LevelFlank.level_pre_call lp m m'.
  Definition seg_level_post_spec (m m' : mem) : Prop :=
    LevelFlank.level_post_call lp m m'.

  (* The render walk outside Mario's node. Not linked code: this STATES what drawing leaves alone
     (labeled, TRUST 0.5). *)
  Definition seg_rest_spec (m m' : mem) : Prop :=
    Mem.load Mfloat32 m' bm POSY = Mem.load Mfloat32 m bm POSY
    /\ Mem.load Mint32 m' bm 12 = Mem.load Mint32 m bm 12
    /\ (Mem.valid_block m bm -> Mem.valid_block m' bm)
    /\ carries m m'
    /\ PlatformKeep.plat_still lp m'
    /\ (OW m -> OW m')
    /\ HoldRest.rest_cells lp bm m m'.

  (* The render step on Mario's node: the real geo_set_animation_globals call. Real frames use the
     left disjunct (seg_rest_spec forbids his throwMatrix from pointing into gMatStack). Labeled
     besides the call: his surfaces are not in the six gCurrAnim* globals' blocks. *)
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
  (* play_mode_normal's order. Covers frames in time stop too: update_objects skips Mario's object
     there, so the hole is used zero times. *)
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

  (* A paused frame: the poll, the real play_mode_paused, the drawing. The mode after it is PAUSED or
     NORMAL (an unpause, and the run goes on); a frame that leaves the course (CHANGE_LEVEL) is not a
     step: the run ends there. *)
  Definition paused_frame_step (i m m' : mem) : Prop :=
    exists m0 m1 m5 m6,
      seg_input_spec m i m0
      /\ PauseCall.pause_call lp m0 m1
      /\ (PauseCall.mode_is lp 2 m1 \/ PauseCall.mode_is lp 0 m1)
      /\ seg_rest_spec m1 m5
      /\ seg_render_spec m5 m6
      /\ seg_rest_spec m6 m'
      /\ in_wmotr m'.

  Definition frame_step (i m m' : mem) : Prop :=
    play_frame_step i m m' \/ paused_frame_step i m m'.

  (* The tick that enters WMotR. thread5_game_loop polls, then level_script_execute loads the level and,
     with no pause between CALL and CALL_LOOP (levels/wmotr/script.c), runs the first play_mode_normal.
     m is the memory after the load, so no poll follows it. *)
  Definition entry_frame_step (m m' : mem) : Prop :=
    exists ma m3 m4 m5 m6,
      seg_level_pre_spec m ma
      /\ seg_objects_spec ma m3
      /\ seg_level_post_spec m3 m4
      /\ seg_rest_spec m4 m5
      /\ seg_render_spec m5 m6
      /\ seg_rest_spec m6 m'
      /\ in_wmotr m'.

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

  (* The objects phase. gMarioPlatform's fact is asked only where the code needs it (ClearKeep.PFlag,
     default on): the stages between apply_mario_platform_displacement and update_mario_platform
     keep only Pobn. *)
  Definition Pobj {pf : ClearKeep.PFlag} (m : mem) : Prop :=
    mem_ok m /\ Phi m /\ a_down_real bm m = false /\ ClearKeep.plat_st lp m
    /\ RenderKeep.surf_apart lp bm PlatformKeep.plat_gvars m /\ OW m.

  Notation Pobn := (@Pobj ClearKeep.pf_off).
  Lemma Pobj_n : forall m, Pobj m -> Pobn m.
  Proof. intros m (A & B & C & _ & D). exact (conj A (conj B (conj C (conj I D)))). Qed.

  (* THE HOLE: what the objects phase may assume of each real execute_mario_action it reaches. Filled
     by mario_hole_filled. *)
  Definition mario_hole : Prop :=
    forall m m', mem_ok m -> Phi m -> a_down_real bm m = false -> CollSlots.coll_slots bm m ->
      execute_mario_action_step_lp lp m m' -> mem_ok m' /\ Phi m'.

  (* THE LID RULE: Mario is not on a cannon lid that despawns, no surface names a freed slot,
     gMarioPlatform is NULL or a listed object. Lb at a frame boundary, Ls / Le where update_objects
     starts / ends. The rule and the object world need each other inside the objects phase, so that
     phase is ONE row, by one induction (HoldAll.objects_all). *)
  Variables Lb Ls Le : mem -> Prop.
  Hypothesis Hobjects : mario_hole -> forall m m', Pobj m -> Ls m -> seg_objects_spec m m' -> Pobj m' /\ Le m'.
  (* the rule through the other parts of the frame (HoldReal) *)
  Definition at_cut (m : mem) : Prop := mem_ok m /\ Phi m /\ OW m.
  Hypothesis Hh_poll : forall m i0 i m0, at_cut m -> at_cut i0 -> at_cut i -> Lb m ->
    (i0 = m \/ PollFlank.srd_call lp m i0) -> MidKeep.mid_call lp i0 i ->
    PollFlank.pif_a_real (lp_ge lp) i = false -> PollFlank.rci_call lp i m0 -> Lb m0.
  Hypothesis Hh_pre : forall m m', at_cut m -> Lb m -> seg_level_pre_spec m m' -> Ls m'.
  Hypothesis Hh_post : forall m m', at_cut m -> Le m -> seg_level_post_spec m m' -> Lb m'.
  Hypothesis Hh_draw : forall m m', at_cut m -> Lb m -> seg_render_spec m m' -> Lb m'.
  Hypothesis Hh_rest : forall m m', at_cut m -> Lb m -> seg_rest_spec m m' -> Lb m'.
  Hypothesis Hpause : forall m m', at_cut m -> PlatformKeep.plat_still lp m -> Lb m -> PauseCall.pause_call lp m m' ->
    (PauseCall.mode_is lp 2 m' \/ PauseCall.mode_is lp 0 m') -> at_cut m' /\ PlatformKeep.plat_still lp m' /\ Lb m'.

  (* the object world through the level slices and Mario's render call (discharged below:
     lvl_ow_linked12, render_ow_linked12) *)
  Hypothesis Hlvl_ow : forall m m', mem_ok m -> Phi m -> OW m ->
    (seg_level_pre_spec m m' \/ (Le m /\ seg_level_post_spec m m')) -> OW m'.
  Hypothesis Hrender_ow : forall m m', Phi m -> OW m -> RenderFlank.render_call lp bm m m' -> OW m'.

  (* the level slices carry mem_ok, Phi (and the PRE slice the A-held bit
     and the platform fact) (discharged in the twelve-TU section below by
     LevelKeep, CamPhi.post_cut). *)
  Hypothesis Hlvl_pre :
    forall m m', mem_ok m -> Phi m -> seg_level_pre_spec m m' ->
      mem_ok m' /\ Phi m' /\ a_down_real bm m' = a_down_real bm m
      /\ (PlatformKeep.plat_still lp m -> PlatformKeep.plat_still lp m').
  Hypothesis Hlvl_post :
    forall m m', mem_ok m -> Phi m -> OW m -> Le m -> seg_level_post_spec m m' -> mem_ok m' /\ Phi m'.

  (* one real execute_mario_action keeps the height invariant (discharged below: seg_action_phi) *)
  Hypothesis Hseg_action_phi :
    forall m m', mem_ok m -> Phi m -> a_down_real bm m = false -> CollSlots.coll_slots bm m ->
                 execute_mario_action_step_lp lp m m' -> Phi m'.

  (* the invariant bounds the height (discharged below) *)
  Hypothesis Hphi_y : forall m, Phi m -> y_le m.

  (* discharged below by RenderKeep.phiw_surf_apart *)
  Hypothesis Hphi_sa : forall Xs m, Phi m -> RenderKeep.surf_apart lp bm Xs m.

  (* discharged below by PollFlank.srd_ok / poll_ok *)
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
    - exact (action_sat_load_eq not_tainted m m' Har Hs).
    - exact (Hmr Hm).
  Qed.

  (* ===================================================================== *)
  (* 3. ONE FRAME: an A-free frame preserves mem_ok AND Phi (and, at the    *)
  (*    frame boundary, the platform fact PlatformKeep.plat_still).          *)
  (* ===================================================================== *)
  Definition fb_ok (m : mem) : Prop :=
    mem_ok m /\ Phi m /\ PlatformKeep.plat_still lp m /\ OW m /\ Lb m.

  (* the poll: when the hardware's reply shows A on no live port, the real
     poll keeps the boundary facts, and A is not held after it *)
  Lemma input_ok : forall i m m0,
      PollFlank.pif_a_real (lp_ge lp) i = false -> fb_ok m -> seg_input_spec m i m0 ->
      fb_ok m0 /\ a_down_real bm m0 = false.
  Proof.
    intros i m m0 HP (Hok & Hphi & Hst & How & Hh) ((i0 & Hsrd & Hmid) & Hrci).
    assert (Hi0 : mem_ok i0 /\ Phi i0 /\ PlatformKeep.plat_still lp i0 /\ OW i0).
    { destruct Hsrd as [-> | Hsrd]; [ exact (conj Hok (conj Hphi (conj Hst How))) | ].
      destruct (Hsrd_keep m i0 Hsrd Hphi) as (Hphii & Hsti & Howi).
      exact (conj (Hsrd_ok m i0 Hok Hsrd) (conj Hphii (conj (Hsti Hst) (Howi How)))). }
    destruct Hi0 as (Hok0' & Hphi0' & Hst0' & How0').
    destruct (Hmid_keep i0 i Hmid Hok0' Hphi0') as ((Hoki & Hphii) & Hsti' & Howi').
    pose proof (Hsti' Hst0') as Hsti. pose proof (Howi' How0') as Howi.
    destruct (Hpoll_ok i m0 Hoki Hphii HP Hrci) as ((Hok0 & HU & Hphi0) & Hst0 & How0).
    destruct (a_used_real_false bm m0 HU) as (_ & HD).
    pose proof (Hh_poll m i0 i m0 (conj Hok (conj Hphi How)) (conj Hok0' (conj Hphi0' How0')) (conj Hoki (conj Hphii Howi))
                  Hh Hsrd Hmid HP Hrci) as Hh0.
    exact (conj (conj Hok0 (conj Hphi0 (conj (Hst0 Hsti) (conj (How0 Howi) Hh0)))) HD).
  Qed.

  (* the level PRE slice *)
  Lemma pre_ok : forall m0 ma,
      fb_ok m0 -> a_down_real bm m0 = false -> seg_level_pre_spec m0 ma ->
      (mem_ok ma /\ Phi ma /\ PlatformKeep.plat_still lp ma /\ OW ma /\ Ls ma) /\ a_down_real bm ma = false.
  Proof.
    intros m0 ma (Hok & Hphi & Hst & How & Hh) HD Hpre.
    destruct (Hlvl_pre m0 ma Hok Hphi Hpre) as (Hok' & Hphi' & HD' & Hst').
    pose proof (Hlvl_ow m0 ma Hok Hphi How (or_introl Hpre)) as How'.
    rewrite HD in HD'. exact (conj (conj Hok' (conj Hphi' (conj (Hst' Hst) (conj How' (Hh_pre m0 ma (conj Hok (conj Hphi How)) Hh Hpre))))) HD').
  Qed.

  (* THE HOLE, filled: GOAL 1's frame and the crux *)
  Lemma mario_hole_filled : mario_hole.
  Proof.
    intros m m' Hok Hphi HD Hsl Hst.
    exact (conj (Hframe_action m m' Hok Hst) (Hseg_action_phi m m' Hok Hphi HD Hsl Hst)).
  Qed.

  (* the objects phase: the real area_update_objects call *)
  Lemma objects_ok : forall ma m3,
      mem_ok ma /\ Phi ma /\ PlatformKeep.plat_still lp ma /\ OW ma /\ Ls ma -> a_down_real bm ma = false -> seg_objects_spec ma m3 ->
      mem_ok m3 /\ Phi m3 /\ PlatformKeep.plat_still lp m3 /\ OW m3 /\ Le m3.
  Proof.
    intros ma m3 (Hok & Hphi & Hst & How & Hh) HD Hc.
    pose proof (Hphi_sa PlatformKeep.plat_gvars ma Hphi) as Hsa.
    destruct (Hobjects mario_hole_filled ma m3 (conj Hok (conj Hphi (conj HD (conj Hst (conj Hsa How))))) Hh Hc)
      as ((Hok' & Hphi' & _ & Hst' & _ & How') & Hh').
    exact (conj Hok' (conj Hphi' (conj Hst' (conj How' Hh')))).
  Qed.

  (* the drawing: rest, Mario's render call, rest *)
  Lemma draw_ok : forall m4 m5 m6 m',
      mem_ok m4 -> Phi m4 -> OW m4 -> Lb m4 -> seg_rest_spec m4 m5 ->
      seg_render_spec m5 m6 -> seg_rest_spec m6 m' -> fb_ok m'.
  Proof.
    intros m4 m5 m6 m' Hok4 Hphi4 How4 Hh4 Hrest Hrnd Hrest2.
    pose proof (rest_ok m4 m5 Hrest Hok4) as Hok5.
    pose proof (proj2 (proj1 (proj2 (proj2 (proj2 Hrest)))) Hphi4) as Hphi5.
    pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hrest))))) How4) as How5.
    pose proof (Hh_rest m4 m5 (conj Hok4 (conj Hphi4 How4)) Hh4 Hrest) as Hh5.
    pose proof (Hh_draw m5 m6 (conj Hok5 (conj Hphi5 How5)) Hh5 Hrnd) as Hh6.
    assert (Hok6 : mem_ok m6 /\ Phi m6 /\ OW m6)
      by (destruct Hrnd as [-> | Hrc];
          [ exact (conj Hok5 (conj Hphi5 How5))
          | exact (conj (Hrender_ok m5 m6 Hok5 Hrc)
                     (conj (Hrender_phi m5 m6 Hphi5 Hrc (Hphi_sa _ m5 Hphi5)) (Hrender_ow m5 m6 Hphi5 How5 Hrc))) ]).
    destruct Hok6 as (Hok6 & Hphi6 & How6).
    split; [ | split; [ | split; [ | split ] ] ].
    - exact (rest_ok m6 m' Hrest2 Hok6).
    - exact (proj2 (proj1 (proj2 (proj2 (proj2 Hrest2)))) Hphi6).
    - exact (proj1 (proj2 (proj2 (proj2 (proj2 Hrest2))))).
    - exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hrest2))))) How6).
    - exact (Hh_rest m6 m' (conj Hok6 (conj Hphi6 How6)) Hh6 Hrest2).
  Qed.
  (* the tail: the level POST slice, then the drawing *)
  Lemma tail_ok : forall m3 m4 m5 m6 m',
      mem_ok m3 -> Phi m3 -> OW m3 -> Le m3 ->
      seg_level_post_spec m3 m4 -> seg_rest_spec m4 m5 ->
      seg_render_spec m5 m6 -> seg_rest_spec m6 m' -> fb_ok m'.
  Proof.
    intros m3 m4 m5 m6 m' Hok3 Hphi3 How3 Hh3 Hpost Hrest Hrnd Hrest2.
    pose proof (Hh_post m3 m4 (conj Hok3 (conj Hphi3 How3)) Hh3 Hpost) as Hh4.
    destruct (Hlvl_post m3 m4 Hok3 Hphi3 How3 Hh3 Hpost) as (Hok4 & Hphi4).
    pose proof (Hlvl_ow m3 m4 Hok3 Hphi3 How3 (or_intror (conj Hh3 Hpost))) as How4.
    exact (draw_ok m4 m5 m6 m' Hok4 Hphi4 How4 Hh4 Hrest Hrnd Hrest2).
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
      | (m0 & m1 & m5 & m6 & Hin & Hc & Hm & Hrest & Hrnd & Hrest2 & _) ].
    - (* a PLAY_MODE_NORMAL frame: poll, PRE, objects (Mario inside), POST, render *)
      destruct (input_ok i m m0 HU Hfb Hin) as (Hfi & HD).
      destruct (pre_ok m0 ma Hfi HD Hpre) as (Hfa & HDa).
      destruct (objects_ok ma m3 Hfa HDa Hobj) as (Hok3 & Hphi3 & _ & How3 & Hh3).
      exact (tail_ok m3 m4 m5 m6 m' Hok3 Hphi3 How3 Hh3 Hpost Hrest Hrnd Hrest2).
    - (* a paused frame: poll, play_mode_paused, render *)
      destruct (input_ok i m m0 HU Hfb Hin) as ((Hok0 & Hphi0 & Hst0 & How0 & Hh0) & _).
      destruct (Hpause m0 m1 (conj Hok0 (conj Hphi0 How0)) Hst0 Hh0 Hc Hm) as ((Hok1 & Hphi1 & How1) & _ & Hh1).
      exact (draw_ok m1 m5 m6 m' Hok1 Hphi1 How1 Hh1 Hrest Hrnd Hrest2).
  Qed.

  Theorem entry_frame_step_ok : forall m m',
      a_down_real bm m = false -> fb_ok m -> entry_frame_step m m' -> fb_ok m'.
  Proof.
    intros m m' HD Hfb (ma & m3 & m4 & m5 & m6 & Hpre & Hobj & Hpost & Hrest & Hrnd & Hrest2 & _).
    destruct (pre_ok m ma Hfb HD Hpre) as (Hfa & HDa).
    destruct (objects_ok ma m3 Hfa HDa Hobj) as (Hok3 & Hphi3 & _ & How3 & Hh3).
    exact (tail_ok m3 m4 m5 m6 m' Hok3 Hphi3 How3 Hh3 Hpost Hrest Hrnd Hrest2).
  Qed.

  (* ===================================================================== *)
  (* 4. THE RUN: a no-A run keeps y <= YMAX (and GOAL 1's invariant).       *)
  (* ===================================================================== *)
  Theorem noA_run_height_bound :
    forall (init : mem) (is : list mem) (m : mem),
      mem_ok init -> Phi init -> PlatformKeep.plat_still lp init -> OW init -> Lb init ->
      Forall (fun i => PollFlank.pif_a_real (lp_ge lp) i = false) is ->
      reachable mem mem frame_step init is m ->
      mem_ok m /\ y_le m.
  Proof.
    intros init is m Hok Hphi Hst How Hh HA Hr.
    destruct (reachable_preserves_Phi mem mem (PollFlank.pif_a_real (lp_ge lp)) frame_step fb_ok
                (fun i s s' Ha Hs Hst => frame_step_ok i s s' Ha Hs Hst)
                init is m Hr (conj Hok (conj Hphi (conj Hst (conj How Hh)))) HA) as (Hok' & Hphi' & _).
    exact (conj Hok' (Hphi_y m Hphi')).
  Qed.

  (* the same run keeps the object world *)
  Theorem noA_run_ow :
    forall (init : mem) (is : list mem) (m : mem),
      mem_ok init -> Phi init -> PlatformKeep.plat_still lp init -> OW init -> Lb init ->
      Forall (fun i => PollFlank.pif_a_real (lp_ge lp) i = false) is ->
      reachable mem mem frame_step init is m ->
      OW m.
  Proof.
    intros init is m Hok Hphi Hst How Hh HA Hr.
    destruct (reachable_preserves_Phi mem mem (PollFlank.pif_a_real (lp_ge lp)) frame_step fb_ok
                (fun i s s' Ha Hs Hst => frame_step_ok i s s' Ha Hs Hst)
                init is m Hr (conj Hok (conj Hphi (conj Hst (conj How Hh)))) HA) as (_ & _ & _ & How' & _).
    exact How'.
  Qed.

  Theorem entry_run_ok :
    forall (init m1 : mem) (is : list mem) (m : mem),
      a_down_real bm init = false -> fb_ok init -> entry_frame_step init m1 ->
      Forall (fun i => PollFlank.pif_a_real (lp_ge lp) i = false) is ->
      reachable mem mem frame_step m1 is m ->
      fb_ok m /\ y_le m.
  Proof.
    intros init m1 is m HD Hfb He HA Hr.
    pose proof (reachable_preserves_Phi mem mem (PollFlank.pif_a_real (lp_ge lp)) frame_step fb_ok
                (fun i s s' Ha Hs Hst => frame_step_ok i s s' Ha Hs Hst)
                m1 is m Hr (entry_frame_step_ok init m1 HD Hfb He) HA) as H.
    exact (conj H (Hphi_y m (proj1 (proj2 H)))).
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
  Variable heap : block -> Prop.  (* the start memory's heap blocks that game pointers point into *)
  Notation SafeB := (SafeSet.safe_set lp heap).  (* those, and every global but the protected ones *)

  Notation MWF := (MWF_real lp bm bc oc0 SafeB).

  (* ---- the assumptions shared with GOAL 1 (NoAImpliesNoFlyLinked.v) ---- *)

  Hypothesis Hheap : SafeSet.heap_ok lp heap.  (* a heap block is not a global *)
  Lemma HSafeB_syms : SafeB_syms_ok lp SafeB.
  Proof. exact (SafeSet.safe_set_ok lp heap Hheap). Qed.
  Ltac sasm := first [ eassumption | exact HSafeB_syms ].
  (* bm / bc / oc0 are the gMarioStates / gControllers blocks and offset 0 *)
  Hypothesis Hbm_sym :
    Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm.
  Hypothesis Hbc_sym :
    Genv.find_symbol (lp_ge lp) mario._gControllers = Some bc.
  Hypothesis Hoc0 : oc0 = Ptrofs.zero.

  (* THE ONE OPEN AUDIO PREMISE (labeled, TRUST 4.1): load_sequence (audio/load.c, not linked), called
     from an AudioInv memory, changes only the ls_ids blocks and keeps AudioInv. *)
  Hypothesis Hls : AudioInv.ls_frame_ai lp.
  Lemma Hls_row : FloorsSurface.call_pres_ext lp bm (NoA_real bm) MWF audio_external._load_sequence.
  Proof. exact (AudioInv.ls_first_half lp bm bc oc0 SafeB Hls Hbm_sym Hbc_sym). Qed.
  (* the libultra DMA calls: the hardware/OS floor (OsDmaFloor, TRUST 3.5) *)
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

  (* ---- GOAL 2's own rows. Phi is the height budget over real MarioState cells, K = 2424, A = 372.
     ---- *)
  (* R_noA is CONCRETE: the census whitelist (NoAActions.v, 73 actions) *)
  (* The run carries the height invariant AND the WMotR world invariant
     (WMotRWorld.v): without the world the rows below are false over
     phantom worlds (a BURNING floor, a quicksand depth, a held object). *)
  (* mobj_apart: no surface lives in Mario's object's block. used_ok (WMotRWorld): in a pole action
     usedObj is a LOW WMotR pole and vel[1] <= 0, in IN_CANNON a cannon base; without it a high pole
     in usedObj would put Mario above YMAX. *)
  Definition PhiW (m : mem) : Prop :=
    height_invariant bm R_noA m /\ wmotr_world bm m /\ mobj_apart bm m
    /\ ffw (lp_ge lp) bm m /\ used_ok bm m
    (* what the real set_mario_animation reads on the pole: the DMA table, gMarioAnims, the buffer, the
       animation state *)
    /\ AnimWorld.anim_w (lp_ge lp) bm m
    (* gCurrLevelNum = WMotR and sPlayingInfiniteStairs = 0 *)
    /\ lvl_w (lp_ge lp) m.
  Notation Phi := PhiW.

  Notation OWl := (ObjWorld.obj_w (lp_ge lp) bm).
  Notation Pobjl := (Pobj lp bm MWF Phi OWl).
  (* without gMarioPlatform's fact (ClearKeep.PFlag off) *)
  Notation Pobnl := (@Pobj lp bm MWF Phi OWl ClearKeep.pf_off).

  (* LEVEL DATA, read off generated/ and proved (WMotRLevel.v): no floor height lies in the moat (K, K
     + 622), every pole is low or out of reach, both cannons seat Mario below K. What is trusted
     about find_floor: TRUST.md 0.8. *)

  (* TRUST 0.8(f), APPROVED: the PI DMA copies the ROM bytes of gMarioAnims into the animation buffer *)
  Hypothesis Hdma_anim : DmaContent.pi_dma_anim_read_spec.
  (* the FPU floor (TRUST 3.5) *)
  Hypothesis Hsqrtf : sqrtf_spec.
  Hypothesis Hsqrtf_float : sqrtf_float.

  (* update_camera, for the level phase: the real call keeps GOAL 1's facts *)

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
             Hsqrtf Hdma_floor Hls_row b fd m c t m' vres Hs Hff Hev Hc Hok).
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
             Hsqrtf Hls Hdma_floor).
  Qed.

  Lemma air_leaves :
    forall fid f, mem_id fid AirborneSurface.airborne_callee_ids = true ->
      (prog_defmap mario_actions_airborne.prog) ! fid = Some (Gfun (Internal f)) ->
      body_pres lp (NoA_real bm) MWF bm f.
  Proof.
    exact (air_leaves_linked12 lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0
             Hsqrtf Hls Hdma_floor).
  Qed.

  Lemma auto_leaves :
    forall fid f, mem_id fid AutomaticSurface.automatic_callee_ids = true ->
      (prog_defmap mario_actions_automatic.prog) ! fid = Some (Gfun (Internal f)) ->
      body_pres lp (NoA_real bm) MWF bm f.
  Proof.
    exact (auto_leaves_linked12 lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0
             Hsqrtf Hls Hdma_floor).
  Qed.

  (* the per-call row, from NaSplit *)
  Lemma Hseg_call_na : seg_call_rows_naFA lp bm MWF.
  Proof.
    destruct call_facts as (_ & _ & Hgms & _).
    exact (naFA_proved lp H12 bm MWF Hgms Hls
             (fun m0 HM => mwf_real_ctl lp bm bc oc0 SafeB m0 HM) Hbm_sym
             (mwf_window_linked12 lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0)
             (MovLeaves.mov_leaves_linked12 lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0
                Hsqrtf Hls Hdma_floor)
             (StatLeaves.sta_leaves_linked12 lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0
                Hsqrtf Hls Hdma_floor)
             (StatLeaves.obj_leaves_linked12 lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0
                Hsqrtf Hls Hdma_floor)
             (StatLeaves.cut_leaves_linked12 lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0
                Hsqrtf Hls Hdma_floor)
             (IntLeaves.int_leaves_linked12 lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0
                Hsqrtf Hls Hdma_floor)
             Hdma_floor Hsqrtf Hsqrtf_float).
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
    exact (slots_proved lp H12 bm MWF Hgms (fun m0 HM => mwf_real_ctl lp bm bc oc0 SafeB m0 HM)).
  Qed.

  Lemma frame_FS : forall (c0 : MarioFoot.start) m m', MarioFoot.st_tk c0 ->
    budget_ok (MarioFoot.st_c c0) -> FS lp bm MWF c0 m -> CollSlots.coll_slots bm m -> execute_mario_action_step_lp lp m m' ->
    FS lp bm MWF c0 m'.
  Proof.
    intros c0 m m' Htk Hb HF Hsl (b_o & t & res & Hev).
    destruct call_facts as (_ & Hcall & Hgms & Hchase & Hstore).
    refine (frame_stage lp (linked12_LO_mario lp H12) bm SafeB MWF Hcall Hgms
              (fun m0 HM => mwf_real_ctl lp bm bc oc0 SafeB m0 HM)
              Hchase Hstore
              (safeb_of_nonfam_sym lp SafeB HSafeB_syms _ _ Hbm_sym eq_refl)
              (fun ab Hab => safeb_of_nonfam_sym lp SafeB HSafeB_syms _ _ Hab eq_refl)
              _ c0 m _ t m' res Hseg_call Hslot_rows (seg_any_rows_proved lp H12 bm MWF) Htk Hb HF Hsl Hev).
    intros m0 bc' oc HM Hl.
    destruct HM as (_ & _ & R2 & _). destruct (R2 _ _ Hl) as [-> _].
    exact (safeb_of_nonfam_sym lp SafeB HSafeB_syms _ _ Hbc_sym eq_refl).
  Qed.

  Lemma frame_FS_start : forall m c,
    mem_ok_lp bm MWF m -> Phi m -> a_down_real bm m = false ->
    read_cells bm m c -> FS lp bm MWF (MarioFoot.Frame_start c m) m.
  Proof.
    intros m c Hok ((Ha & _) & Hw & Hmo & Hf & Hu & Haw & Hl) HD Hc.
    split; [exact Hok |].
    split; [exact (conj Ha (conj Hw (conj Hmo (conj HD (conj Hf (conj Hu (conj Haw Hl))))))) |].
    exists c. split; [exact Hc | exact (conj (Relation_Operators.rt_refl _ _ _) (MarioFoot.MF_refl _ _ _))].
  Qed.

  (* the three old whole-frame rows, now LEMMAS *)
  Lemma Hframe_stays_noA :
    forall m m', mem_ok_lp bm MWF m -> Phi m -> a_down_real bm m = false -> CollSlots.coll_slots bm m ->
                 execute_mario_action_step_lp lp m m' -> action_sat R_noA m' bm.
  Proof.
    intros m m' Hok Hphi HD Hsl Hst. pose proof Hphi as ((_ & c & Hc & Hb) & _).
    destruct (frame_FS (MarioFoot.Frame_start c m) m m' Logic.I Hb (frame_FS_start m c Hok Hphi HD Hc) Hsl Hst) as (_ & (Ha & _) & _).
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
    destruct (frame_FS (MarioFoot.Frame_start c m) m m' Logic.I Hb (frame_FS_start m c Hok Hphi HD Hc) Hsl Hst)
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
    destruct (frame_FS (MarioFoot.Frame_start c m) m m' Logic.I Hb (frame_FS_start m c Hok Hphi HD Hc) Hsl Hst)
      as (_ & _ & c' & Hc' & HM & _).
    exists c'. exact (conj Hc' HM).
  Qed.

  (* Mario's action code keeps the memory MarioFoot.MF names *)
  Lemma Hframe_keeps_MF :
    forall m m', mem_ok_lp bm MWF m -> Phi m -> a_down_real bm m = false -> CollSlots.coll_slots bm m ->
                 execute_mario_action_step_lp lp m m' -> MarioFoot.MFw (lp_ge lp) bm m m'.
  Proof.
    intros m m' Hok Hphi HD Hsl Hst. pose proof Hphi as ((_ & c & Hc & Hb) & _).
    destruct (frame_FS (MarioFoot.Frame_start c m) m m' Logic.I Hb (frame_FS_start m c Hok Hphi HD Hc) Hsl Hst)
      as (_ & _ & c' & _ & _ & K). exact K.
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

  (* the flanks' surface premise: ff_Spl puts Mario's floor past every global *)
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

  (* the controller poll on the link, down to the SI / message-queue floor (TRUST 3.5) *)
  Lemma srd_ok_linked12 :
    forall m i, mem_ok_lp bm MWF m -> PollFlank.srd_call lp m i -> mem_ok_lp bm MWF i.
  Proof.
    intros m i Hm Hs.
    pose proof (NoAImpliesNoFlyTwelve.Hspawn lp H12 bm bc oc0 Hbm_sym Hbc_sym Hoc0) as Hsp.
    exact (PollFlank.srd_ok lp H12 bm bc oc0 SafeB HSafeB_syms Hsp Hdma_floor m i Hm Hs).
  Qed.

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

  (* the level's second slice, the camera in it, from the lid rule after the objects *)
  Lemma lvl_cut_linked12 :
    forall m m', mem_ok_lp bm MWF m -> Phi m -> OWl m -> HoldReal.lid_out lp bm bc oc0 SafeB m -> seg_level_post_spec lp m m' ->
                 mem_ok_lp bm MWF m' /\ Phi m' /\ OWl m'.
  Proof.
    intros m m' Hok Hphi How Hle Hc.
    destruct (linkorder_resolves_symbol lp object_list_processor.prog object_list_processor._gObjectPool _ (ObjPhase.LO_olp lp H12) ltac:(vm_compute; reflexivity)) as (pool & Sp).
    destruct (linkorder_resolves_symbol lp object_list_processor.prog object_list_processor._gObjectListArray _ (ObjPhase.LO_olp lp H12) ltac:(vm_compute; reflexivity)) as (la & Sl).
    exact (CamPhi.post_cut lp H12 bm Hbm_sym bc oc0 SafeB pool la Sp Sl HSafeB_syms Hbc_sym Hoc0 Hdma_floor Hsqrtf Hls
             update_camera_ok_linked12 m m' Hc Hok Hphi How (proj1 (Hle pool la Sp Sl))).
  Qed.
  Lemma lvl_post_linked12 :
    forall m m', mem_ok_lp bm MWF m -> Phi m -> OWl m -> HoldReal.lid_out lp bm bc oc0 SafeB m -> seg_level_post_spec lp m m' ->
                 mem_ok_lp bm MWF m' /\ Phi m'.
  Proof.
    intros m m' Hok Hphi How Hle Hc. destruct (lvl_cut_linked12 m m' Hok Hphi How Hle Hc) as (A & B & _). exact (conj A B).
  Qed.

  (* ---- the objects phase on the link ---- *)
  Lemma obj_clock_linked12 : forall Q,
    ObjPhase.call_keeps (lp_ge lp) Q object_list_processor._get_current_clock
    /\ ObjPhase.call_keeps (lp_ge lp) Q object_list_processor._get_clock_difference.
  Proof. exact (ObjPhase.clock_keeps lp H12). Qed.
  Lemma obj_auo_linked12 : forall bf fd,
    Genv.find_symbol (lp_ge lp) area._update_objects = Some bf ->
    Genv.find_funct (lp_ge lp) (Vptr bf Ptrofs.zero) = Some fd ->
    fd = Internal object_list_processor.f_update_objects.
  Proof. exact (ObjPhase.auo_fun lp H12). Qed.

  (* Frame blocks (update_objects' cycleCounts[30], the list walks' filler[4]): noref must be
     closure-relative and b already allocated (ObjPhase.nrv); stated over any unnamed b it is false
     at the callee's own next alloc. *)
  (* a frame block: past every symbol and outside GOAL 1's chase set *)
  Definition FBl (b : block) : Prop := Ple (Genv.genv_next (lp_ge lp)) b /\ ~ SafeB b.
  Lemma HFBl : forall b, FBl b -> Ple (Genv.genv_next (lp_ge lp)) b.
  Proof. intros b H. exact (proj1 H). Qed.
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
  (* Pobjl is ClearKeep's Pc plus the surface premise PhiW gives *)
  Lemma pc_of_pobj : forall {pf : ClearKeep.PFlag} m, Pobjl m -> ClearKeep.Pc lp bm bc oc0 SafeB m.
  Proof. intros pf m (Hok & Hphi & HD & Hst & _ & How). exact (conj Hok (conj Hphi (conj HD (conj Hst How)))). Qed.
  Lemma pobj_of_pc : forall {pf : ClearKeep.PFlag} m, ClearKeep.Pc lp bm bc oc0 SafeB m -> Pobjl m.
  Proof.
    intros pf m (Hok & Hphi & HD & Hst & How).
    exact (conj Hok (conj Hphi (conj HD (conj Hst (conj (Hphi_sa_linked12 _ m Hphi) How))))).
  Qed.
  (* Pobjl is blind to a private frame block (BlindKeep.blind_pc, by a closing injection) *)
  Lemma obj_blind_linked12 : forall {pf : ClearKeep.PFlag} b m m', FBl b -> Pobjl m ->
    ObjPhase.noref (lp_ge lp) b m -> Mem.unchanged_on (fun b' _ => b' <> b) m m' -> Pobjl m'.
  Proof.
    intros pf b m m' (_ & Hsf) HP (g & Hc & Hs & Hgb) U. apply pobj_of_pc.
    exact (BlindKeep.blind_pcS lp bm Hbm_sym bc oc0 SafeB Hbc_sym g m m' b Hc Hs Hgb U Hsf _ _ (ClearKeep.ps_map lp m m')
             (pc_of_pobj m HP)).
  Qed.
  Lemma obj_counter_linked12 : forall le m t le' m' out, Pobjl m ->
    exec_stmt function_entry2 (lp_ge lp) empty_env le m ObjPhase.auo_counter t le' m' out -> Pobjl m'.
  Proof.
    intros le m t le' m' out HP Hx. apply pobj_of_pc.
    exact (ClearKeep.counter_keeps lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 le m t le' m' out Hx (pc_of_pobj m HP)).
  Qed.
  (* update_objects' own stores: cycleCounts[i] hits only the frame block; ints go into globals no
     invariant reads; gObjectLists = gObjectListArray stores what the cell already holds *)
  Lemma obj_stores_linked12 : forall {pf : ClearKeep.PFlag} b s, ObjStores.sok s = true -> FBl b ->
    ObjPhase.safeE (lp_ge lp) (fun m => Pobjl m /\ ObjPhase.noref (lp_ge lp) b m) (ObjPhase.uo_env b) s.
  Proof.
    intros pf b s Hin Hp. apply (ObjStores.sok_safe (lp_ge lp) b Pobjl); [ | | | exact Hin ].
    - intros id bg ch z i m m2 Hs Hok Hw Hsc St HP. apply pobj_of_pc.
      exact (ClearKeep.gstore_keep lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 id bg ch z i m m2
               Hs Hok Hw Hsc St (pc_of_pobj m HP)).
    - intros gol la m m2 Hg Hl St HP. apply pobj_of_pc.
      exact (ObjStores.gol_keep lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 gol la m m2 Hg Hl St
               (pc_of_pobj m HP)).
    - intros m m2 HP Hn U. exact (obj_blind_linked12 b m m2 Hp HP Hn U).
  Qed.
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
  Lemma obj_collisions_linked12 :
    ObjPhase.call_keeps (lp_ge lp) Pobnl object_list_processor._detect_object_collisions.
  Proof.
    intros bf fd m vargs t m' vr Hs Hf HP Hev. apply pobj_of_pc.
    eapply CollWalk.detect_keeps with (lp := lp) (bm := bm) (bc := bc) (oc0 := oc0) (SafeB := SafeB);
      first [ exact (pc_of_pobj m HP) | sasm ].
  Qed.
  (* THE PER-OBJECT ROWS: the loop body up to the cursor advance, run on a node of a walked ring,
     keeps Pobj and leaves the node in its ring. Terrain lists (11, 9) need no Mario hole. *)
  (* what INV_k's dispatch loop asks of each native call outside the turn scripts: no such call is left (TurnTab.row_sites = []) *)
  Lemma Hobj_cou_t : ObjStep.cou_keeps_t lp bm bc oc0 SafeB ObjLoop.ter_ls.
  Proof. exact (fun m0 => ObjStep.cou_none lp bm bc oc0 SafeB _). Qed.
  Lemma Hobj_ter_ctr :
    ObjStep.ter_ctr_row (lp_ge lp) bm Pobjl object_list_processor.f_update_objects_starting_at
    /\ ObjStep.ter_ctr_row (lp_ge lp) bm Pobjl object_list_processor.f_update_objects_during_time_stop.
  Proof. exact (CtrRow.hobj_ter_ctr lp H12 Hsqrtf bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0). Qed.
  Lemma Hobj_cou_nt : @ObjStep.cou_keeps lp ClearKeep.pf_off bm bc oc0 SafeB ObjLoop.nt_ls.
  Proof. exact (@ObjStep.cou_none lp ClearKeep.pf_off bm bc oc0 SafeB _). Qed.
  Lemma HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Proof. exact (ObjStep.scr_safe lp SafeB (sbs_bhv lp SafeB HSafeB_syms)). Qed.
  Lemma HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true ->
    Genv.find_symbol (lp_ge lp) x = Some b -> SafeB b.
  Proof. exact (NvTab.gsv_safe lp SafeB HSafeB_syms). Qed.
  (* The objects' whole updates: LidDone.turns_ter_ok (box, lid), MarioTurnW.turns_nt_of (the rest). The latter needs that
     without A Mario's action code asks for no water particle: DryRow.mario_dry_ok. *)
  Lemma mario_dry_linked12 : MarioDryRow.mario_dry lp bm bc oc0 SafeB.
  Proof. exact (DryRow.mario_dry_ok lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0 Hls Hdma_floor Hdma_anim Hsqrtf Hsqrtf_float). Qed.
  (* THE STEP ROWS, PROVED (ObjStep.step_f / ter_f) for every other script;
     TurnRow.ter_row / nt_row add the turns (objects_linked12 below) *)
  Lemma obj_step_terrain : forall f, ObjStep.two f ->
    @ObjStep.ter_row_nt lp ClearKeep.pf_on bm bc oc0 SafeB (@ObjStep.nxq lp ClearKeep.pf_on) f.
  Proof.
    intros f Tf.
    exact (ObjStep.ter_f lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 Hsqrtf HSafeB_scr HSafeB_gsv HSafeB_syms f Tf Hobj_cou_t).
  Qed.
  Lemma obj_step_nonterrain : mario_hole lp bm MWF Phi -> forall f, ObjStep.two f ->
    @ObjStep.step_row_nt lp ClearKeep.pf_off bm bc oc0 SafeB (@ObjStep.nxq lp ClearKeep.pf_off) ObjLoop.nt_ls f.
  Proof.
    intros Hh f Tf.
    exact (ObjStep.step_f lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 Hsqrtf HSafeB_scr HSafeB_gsv HSafeB_syms _ f Tf
             (fun E : @ClearKeep.pflag ClearKeep.pf_off = true => False_ind _ (Bool.diff_false_true E)) Hobj_cou_nt).
  Qed.
  Lemma obj_ctr_linked12 : forall {pf : ClearKeep.PFlag} m b c m', Pobjl m ->
    Genv.find_symbol (lp_ge lp) object_list_processor._gObjectCounter = Some b ->
    Mem.store Mint32 m b 0 (Vint c) = Some m' -> Pobjl m'.
  Proof.
    intros pf m b c m' HP Hs St. apply pobj_of_pc.
    exact (ClearKeep.ctr_keeps lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 m b c m' Hs St (pc_of_pobj m HP)).
  Qed.
  (* unload_deactivated_objects: the real loops, given the respawn OR (UnloadSi) and the real
     unload_object on an inactive slot (UnloadPc) *)
  Lemma Hobj_unload_si : forall {pf : ClearKeep.PFlag}, UnloadRows.si_row lp bm bc oc0 SafeB.
  Proof. intros pf. exact (UnloadSi.si_row_proved lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0). Qed.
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
  Lemma lvl_ow_linked12 : forall m m', mem_ok_lp bm MWF m -> Phi m -> OWl m ->
    (seg_level_pre_spec lp m m' \/ (HoldReal.lid_out lp bm bc oc0 SafeB m /\ seg_level_post_spec lp m m')) -> OWl m'.
  Proof.
    intros m m' Hok Hphi How [Hc | (Hle & Hc)].
    - destruct (LevelKeep.pre_eff lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0 Hdma_floor
                  m m' Hc Hphi Hok) as (_ & Hfx & _).
      exact (PollKeep.fx_obj_w lp bm Hbm_sym LevelGvars.lvl_safe_gvars m m'
               (RenderKeep.avoid_of PollKeep.ow_ids LevelGvars.lvl_safe_gvars ltac:(vm_compute; reflexivity))
               ltac:(vm_compute; reflexivity)
               (RenderKeep.avoid_of (map BhvVM.v_s BhvVM.vm_tab ++ ObjWorld.BH3) LevelGvars.lvl_safe_gvars ltac:(vm_compute; reflexivity)) Hfx How).
    - exact (proj2 (proj2 (lvl_cut_linked12 m m' Hok Hphi How Hle Hc))).
  Qed.
  Notation Hlvl_ow := lvl_ow_linked12.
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
    destruct Cm as (k & Hk & Lgm & Lb & _).
    assert (Lb' : Mem.load Mint32 m bm 136 = Some (ObjWorld.slot_v pool k)) by exact Lb.
    rewrite Lmo in Lb'. unfold ObjWorld.slot_v in Lb'. injection Lb' as Eb Emo. subst mb mo.
    assert (H0 : (0 < ObjWorld.NLIST)%nat) by (unfold ObjWorld.NLIST; lia).
    destruct (ObjLoop.ring_i_spec _ _ _ _ _ (ObjLoop.rings_nth _ _ _ _ Cr 0 H0)) as (_ & Hall).
    destruct (Hall k Hk) as (Rk & _).
    assert (Uo : Ptrofs.unsigned (Ptrofs.repr (k * ObjWorld.OSZ)) = k * ObjWorld.OSZ).
    { apply Ptrofs.unsigned_repr. unfold ObjWorld.OSZ, ObjWorld.NSLOT in *.
      change Ptrofs.max_unsigned with 4294967295. lia. }
    rewrite Uo in LD.
    apply (PollKeep.obj_w_slots m m' (lp_ge lp) bm); [ | | | | | | exact How ].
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
    - (* a red coin's scale; Mario's own slot, which the drawing writes, runs bhvMario *)
      intros pool' Hs' k' Rr. rewrite S1 in Hs'. injection Hs' as <-. apply LD.
      + exact (render_sym_apart _ _ S1 ltac:(vm_compute; reflexivity)).
      + right. unfold ObjWorld.OSZ, ObjWorld.O_SCALEY in *. cbn [size_chunk].
        destruct (Z.lt_trichotomy k' k) as [Hlt | [-> | Hgt]]; [ left; nia | exfalso | right; nia ].
        destruct (ObjWorld.ow_mvm _ _ _ _ _ _ _ _ _ _ _ _ C k Rk Lgm) as (st & _ & Es & Vk).
        rewrite (ObjVmSwap.runs_vm_at (lp_ge lp) pool m k st _ Vk), Es in Rr. vm_compute in Rr. discriminate Rr.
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

  (* ---- THE LID RULE'S ROWS ---- sqrtf's value on ordinary numbers (TRUST 3.5) *)
  Hypothesis Hsqrtf_val : SqrtIeee.sqrtf_ieee.
  (* one real update of Mario keeps the lid rule *)
  Lemma Hmario_turn : HoldReal.mario_turn_row lp bm bc oc0 SafeB.
  Proof.
    exact (EmaRow.mario_turn_real lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0 Hls Hdma_floor Hdma_anim Hsqrtf Hsqrtf_float Hsqrtf_val).
  Qed.
  Notation LR := (HoldReal.lid_rule lp bm bc oc0 SafeB).
  (* the drawing code: from the cells seg_rest_spec lists (HoldRest) *)
  Lemma h_rest_linked12 : forall m m', at_cut bm MWF Phi OWl m -> LR m -> seg_rest_spec lp bm MWF Phi OWl m m' -> LR m'.
  Proof.
    intros m m' F H (Ey & Ea & _ & _ & _ & _ & R) pool la Sp Sl.
    exact (HoldRest.rest_real lp bm bc oc0 SafeB Hbm_sym pool la Sp Sl m m' F (H pool la Sp Sl) R Ea Ey).
  Qed.

  (* the objects phase: the invariant and the lid rule by one induction *)
  Lemma objects_linked12 : mario_hole lp bm MWF Phi -> forall m m', Pobjl m -> HoldReal.lid_in lp bm bc oc0 SafeB m ->
    seg_objects_spec lp m m' -> Pobjl m' /\ HoldReal.lid_out lp bm bc oc0 SafeB m'.
  Proof.
    intros Hh m m' HP HL Hc.
    assert (R : forall pool la, Genv.find_symbol (lp_ge lp) object_list_processor._gObjectPool = Some pool ->
              Genv.find_symbol (lp_ge lp) object_list_processor._gObjectListArray = Some la ->
              Pobjl m' /\ HoldFrame.X5 lp bm bc oc0 SafeB pool la (NonTerWalk.EXm lp true) HoldFrame.Se m').
    { intros pool la Sp Sl.
      pose proof (SqrtIeee.sqrtf_ieee_value Hsqrtf_val) as SV.
      destruct Hobj_ter_ctr as (C1 & C2). pose proof mario_dry_linked12 as Dry.
      pose proof (LidDone.turns_ter_ok lp bm bc oc0 SafeB H12 Hsqrtf SV HSafeB_syms Hbm_sym Hbc_sym Hoc0) as Tt.
      pose proof (MarioTurnW.turns_nt_of lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0 Hls Hdma_floor Hdma_anim Hsqrtf Hsqrtf_float Hsqrtf_val Dry) as Tn.
      assert (T1 : HoldTer.ter_sp lp bm bc oc0 SafeB pool la false object_list_processor.f_update_objects_starting_at)
        by (refine (TurnRow.ter_row lp H12 SV Hsqrtf bm bc oc0 SafeB Hbm_sym Hbc_sym Hoc0 pool la Sp Sl false _ C1 (Tt pool la Sp Sl)); exact (obj_step_terrain _ (or_introl eq_refl))).
      assert (T2 : HoldTer.ter_sp lp bm bc oc0 SafeB pool la true object_list_processor.f_update_objects_during_time_stop)
        by (refine (TurnRow.ter_row lp H12 SV Hsqrtf bm bc oc0 SafeB Hbm_sym Hbc_sym Hoc0 pool la Sp Sl true _ C2 (Tt pool la Sp Sl)); exact (obj_step_terrain _ (or_intror eq_refl))).
      assert (N1 : NonTerWalk.step_sp lp bm bc oc0 SafeB pool la object_list_processor.f_update_objects_starting_at)
        by (refine (TurnRow.nt_row lp H12 SV Hsqrtf bm bc oc0 SafeB Hbm_sym Hbc_sym Hoc0 pool la Sp Sl _ (or_introl eq_refl) _ (Tn pool la Sp Sl)); exact (obj_step_nonterrain Hh _ (or_introl eq_refl))).
      assert (N2 : NonTerWalk.step_sp lp bm bc oc0 SafeB pool la object_list_processor.f_update_objects_during_time_stop)
        by (refine (TurnRow.nt_row lp H12 SV Hsqrtf bm bc oc0 SafeB Hbm_sym Hbc_sym Hoc0 pool la Sp Sl _ (or_intror (or_introl eq_refl)) _ (Tn pool la Sp Sl)); exact (obj_step_nonterrain Hh _ (or_intror eq_refl))).
      exact (HoldReal.objects_real lp H12 (SqrtIeee.sqrtf_ieee_value Hsqrtf_val) Hsqrtf bm bc oc0 SafeB Hbm_sym HSafeB_syms Hbc_sym Hoc0 pool la Sp Sl
               (conj T1 T2) N1 N2
               (HoldSpine.spine lp H12 bm bc oc0 SafeB obj_clock_linked12 (fun f => @obj_stores_linked12 f) obj_debug_linked12
                  obj_surfaces_linked12 obj_platform_linked12 obj_collisions_linked12 obj_unload_linked12 obj_mplat_linked12)
               (Hmario_turn pool la Sp Sl) m m' HP (HL pool la Sp Sl) Hc). }
    destruct (pobj_ow m HP) as (p0 & l0 & ? & ? & ? & ? & ? & ? & ? & Sp & Sl & _).
    exact (conj (proj1 (R p0 l0 Sp Sl)) (fun pool la S1 S2 => proj2 (R pool la S1 S2))).
  Qed.
  Lemma h_poll_linked12 : forall m i0 i m0, at_cut bm MWF Phi OWl m -> at_cut bm MWF Phi OWl i0 -> at_cut bm MWF Phi OWl i -> LR m ->
    (i0 = m \/ PollFlank.srd_call lp m i0) -> MidKeep.mid_call lp i0 i ->
    PollFlank.pif_a_real (lp_ge lp) i = false -> PollFlank.rci_call lp i m0 -> LR m0.
  Proof.
    intros m i0 i m0 F F0 Fi H S M Na R pool la Sp Sl. pose proof (H pool la Sp Sl) as H0. cbv beta in H0 |- *.
    eapply HoldReal.poll_real with (m := m) (i0 := i0) (i := i); sasm.
  Qed.
  Lemma h_pre_linked12 : forall m m', at_cut bm MWF Phi OWl m -> LR m -> seg_level_pre_spec lp m m' -> HoldReal.lid_in lp bm bc oc0 SafeB m'.
  Proof.
    intros m m' F H S pool la Sp Sl. pose proof (H pool la Sp Sl) as H0. cbv beta in H0 |- *.
    eapply HoldReal.pre_real with (m0 := m); sasm.
  Qed.
  Lemma h_post_linked12 : forall m m', at_cut bm MWF Phi OWl m -> HoldReal.lid_out lp bm bc oc0 SafeB m -> seg_level_post_spec lp m m' -> LR m'.
  Proof.
    intros m m' F H S pool la Sp Sl. pose proof (H pool la Sp Sl) as H0. cbv beta in H0 |- *.
    pose proof update_camera_ok_linked12 as Uc. pose proof Hls as La.
    eapply HoldReal.post_real with (m3 := m); try sasm.
    - intros a b Cs Ha Pa. eapply CamPhi.cam_phi; sasm.
    - intros a b Cs Ha Oa Pa Wa. eapply CamPhi.cam_ow with (m := a); sasm.
  Qed.
  Lemma h_draw_linked12 : forall m m', at_cut bm MWF Phi OWl m -> LR m -> seg_render_spec lp bm m m' -> LR m'.
  Proof.
    intros m m' F H S pool la Sp Sl. pose proof (H pool la Sp Sl) as H0. cbv beta in H0 |- *.
    eapply HoldReal.draw_real with (m5 := m); sasm.
  Qed.

  (* the pause (PauseKeep, PauseTail): at a frame boundary the lid rule, and in PLAY_MODE_PAUSED no warp is pending *)
  Notation PWl := (PauseCall.pause_w lp).
  Notation BR := (fun m => LR m /\ PWl m).
  Lemma b_poll : forall m i0 i m0, at_cut bm MWF Phi OWl m -> at_cut bm MWF Phi OWl i0 -> at_cut bm MWF Phi OWl i -> BR m ->
    (i0 = m \/ PollFlank.srd_call lp m i0) -> MidKeep.mid_call lp i0 i ->
    PollFlank.pif_a_real (lp_ge lp) i = false -> PollFlank.rci_call lp i m0 -> BR m0.
  Proof.
    intros m i0 i m0 F F0 Fi (H & P) S M Na R. split; [ exact (h_poll_linked12 m i0 i m0 F F0 Fi H S M Na R) | ].
    eapply PauseKeep.poll_pause with (m := m) (i0 := i0) (i := i); sasm.
  Qed.
  Lemma b_pre : forall m m', at_cut bm MWF Phi OWl m -> BR m -> seg_level_pre_spec lp m m' -> HoldReal.lid_in lp bm bc oc0 SafeB m'.
  Proof. intros m m' F (H & _). exact (h_pre_linked12 m m' F H). Qed.
  Lemma b_post : forall m m', at_cut bm MWF Phi OWl m -> HoldReal.lid_out lp bm bc oc0 SafeB m -> seg_level_post_spec lp m m' -> BR m'.
  Proof.
    intros m m' F H S. split; [ exact (h_post_linked12 m m' F H S) | ]. pose proof F as (Ok & Ph & O).
    assert (M : PauseCall.mode_is lp 0 m).
    { destruct O as (p0 & l0 & ? & ? & ? & ? & ? & ? & ? & Sp & Sl & _). exact (HoldReal.out_mode lp bm bc oc0 SafeB m (ex_intro _ p0 Sp) (ex_intro _ l0 Sl) H). }
    eapply PauseKeep.post_pause_real with (m := m); first [ sasm | exact update_camera_ok_linked12 ].
  Qed.
  Lemma b_draw : forall m m', at_cut bm MWF Phi OWl m -> BR m -> seg_render_spec lp bm m m' -> BR m'.
  Proof.
    intros m m' F (H & P) S. split; [ exact (h_draw_linked12 m m' F H S) | ]. destruct S as [-> | S]; [ exact P | ].
    eapply PauseKeep.draw_pause with (m := m); sasm.
  Qed.
  Lemma b_rest : forall m m', at_cut bm MWF Phi OWl m -> BR m -> seg_rest_spec lp bm MWF Phi OWl m m' -> BR m'.
  Proof.
    intros m m' F (H & P) S. split; [ exact (h_rest_linked12 m m' F H S) | ]. destruct S as (_ & _ & _ & _ & _ & _ & R).
    exact (PauseKeep.rest_pause lp bm m m' R P).
  Qed.
  Lemma b_pause : forall m m', at_cut bm MWF Phi OWl m -> PlatformKeep.plat_still lp m -> BR m -> PauseCall.pause_call lp m m' ->
    (PauseCall.mode_is lp 2 m' \/ PauseCall.mode_is lp 0 m') -> at_cut bm MWF Phi OWl m' /\ PlatformKeep.plat_still lp m' /\ BR m'.
  Proof.
    intros m m' F St (H & P) C M.
    assert (Q : PauseCall.mode_is lp 4 m' \/ (at_cut bm MWF Phi OWl m' /\ PlatformKeep.plat_still lp m' /\ LR m' /\ PWl m' /\ (PauseCall.mode_is lp 2 m' \/ PauseCall.mode_is lp 0 m')))
      by (eapply PauseKeep.pause_keeps with (m := m); sasm).
    destruct Q as [E | (F' & St' & H' & P' & _)]; [ exfalso | exact (conj F' (conj St' (conj H' P'))) ].
    destruct (linkorder_resolves_symbol lp level_update.prog level_update._sCurrPlayMode _ (linked12_LO_lvl lp H12) ltac:(vm_compute; reflexivity)) as (b & S).
    destruct M as [N | N]; specialize (E b S); specialize (N b S); rewrite E in N; vm_compute in N; discriminate N.
  Qed.
  (* play_mode_normal runs in the entry tick, so nothing is paused at its start *)
  Lemma entry_pause : forall m m', entry_frame_step lp bm MWF Phi OWl m m' -> PWl m.
  Proof.
    intros m m' (ma & m3 & m4 & m5 & m6 & (N & _) & _) bp bw Sp _ L. pose proof (N bp Sp) as L0. cbn [Mem.loadv] in L0.
    change (Ptrofs.unsigned Ptrofs.zero) with 0 in L0. rewrite L in L0. vm_compute in L0. discriminate L0.
  Qed.

  Theorem wmotr_noA_height_bound_linked12 :
    forall (init : mem) (is : list mem) (m : mem),
      mem_ok_lp bm MWF init -> Phi init -> PlatformKeep.plat_still lp init -> OWl init -> LR init -> PauseCall.pause_w lp init ->
      Forall (fun i => PollFlank.pif_a_real (lp_ge lp) i = false) is ->
      reachable mem mem (frame_step lp bm MWF Phi OWl) init is m ->
      y_le bm PHI_YMAX m.
  Proof.
    intros init is m Hok Hphi Hst How Hh Hpw HA Hr.
    exact (proj2 (noA_run_height_bound lp bm MWF Phi OWl PHI_YMAX
                    frame_action_linked12 render_ok_linked12 render_phi_linked12
                    BR (HoldReal.lid_in lp bm bc oc0 SafeB) (HoldReal.lid_out lp bm bc oc0 SafeB)
                    objects_linked12 b_poll b_pre b_post b_draw b_rest b_pause Hlvl_ow Hrender_ow
                    lvl_pre_linked12 lvl_post_linked12 seg_action_phi Hphi_y Hphi_sa_linked12
                    srd_ok_linked12 srd_keep_linked12 mid_keep_linked12 poll_ok_linked12
                    init is m Hok Hphi Hst How (conj Hh Hpw) HA Hr)).
  Qed.

  (* the run invariant the capstone above reads y from: GOAL 1's mem_ok
     holds at every frame boundary of a no-A run too (read by GOAL 1's
     whole-frame capstone, NoAImpliesNoFlyFrame) *)
  Theorem wmotr_noA_run_ok_linked12 :
    forall (init : mem) (is : list mem) (m : mem),
      mem_ok_lp bm MWF init -> Phi init -> PlatformKeep.plat_still lp init -> OWl init -> LR init -> PauseCall.pause_w lp init ->
      Forall (fun i => PollFlank.pif_a_real (lp_ge lp) i = false) is ->
      reachable mem mem (frame_step lp bm MWF Phi OWl) init is m ->
      mem_ok_lp bm MWF m /\ y_le bm PHI_YMAX m.
  Proof.
    intros init is m Hok Hphi Hst How Hh Hpw HA Hr.
    exact ((noA_run_height_bound lp bm MWF Phi OWl PHI_YMAX
                    frame_action_linked12 render_ok_linked12 render_phi_linked12
                    BR (HoldReal.lid_in lp bm bc oc0 SafeB) (HoldReal.lid_out lp bm bc oc0 SafeB)
                    objects_linked12 b_poll b_pre b_post b_draw b_rest b_pause Hlvl_ow Hrender_ow
                    lvl_pre_linked12 lvl_post_linked12 seg_action_phi Hphi_y Hphi_sa_linked12
                    srd_ok_linked12 srd_keep_linked12 mid_keep_linked12 poll_ok_linked12
                    init is m Hok Hphi Hst How (conj Hh Hpw) HA Hr)).
  Qed.

  (* THE STAR FORM (TRUST 0.3), same premises: at every frame boundary of a no-A run red coin #2 is
     live and uncollected, the hidden star still waits, no listed object is a star. CONDITIONAL on
     more than the height: it follows from the object world, so it rests on the open object rows; it
     does NOT derive "uncollected" from the height bound. *)
  Theorem wmotr_noA_star_linked12 :
    forall (init : mem) (is : list mem) (m : mem),
      mem_ok_lp bm MWF init -> Phi init -> PlatformKeep.plat_still lp init -> OWl init -> LR init -> PauseCall.pause_w lp init ->
      Forall (fun i => PollFlank.pif_a_real (lp_ge lp) i = false) is ->
      reachable mem mem (frame_step lp bm MWF Phi OWl) init is m ->
      StarLink.star_out (lp_ge lp) bm m.
  Proof.
    intros init is m Hok Hphi Hst How Hh Hpw HA Hr.
    exact (StarLink.star_out_of_ow _ _ _ (noA_run_ow lp bm MWF Phi OWl
                    frame_action_linked12 render_ok_linked12 render_phi_linked12
                    BR (HoldReal.lid_in lp bm bc oc0 SafeB) (HoldReal.lid_out lp bm bc oc0 SafeB)
                    objects_linked12 b_poll b_pre b_post b_draw b_rest b_pause Hlvl_ow Hrender_ow
                    lvl_pre_linked12 lvl_post_linked12 seg_action_phi Hphi_sa_linked12
                    srd_ok_linked12 srd_keep_linked12 mid_keep_linked12 poll_ok_linked12
                    init is m Hok Hphi Hst How (conj Hh Hpw) HA Hr)).
  Qed.

  (* THE REAL FIRST FRAME (entry_frame_step). A is not held at its start: Mario's controller is
     gControllers[0] and FfWorld.ctl_w keeps that cell's A bit clear. A real no-A entry meets this, since
     the tick's poll came before the load and the load writes no controller cell. *)
  Lemma start_a_up : forall m, mem_ok_lp bm MWF m -> Phi m -> a_down_real bm m = false.
  Proof.
    intros m (_ & _ & Mi) (_ & _ & _ & Fi & _ & _ & Lv).
    destruct (PollFlank.ffw_ctl lp bm m Fi) as (_ & bk & ok & Lk).
    destruct (PollFlank.sym_of lp _ _ _ (PollFlank.LO_gi lp H12) PollFlank.dm_pads) as (bpads & Hpads).
    destruct (proj1 (proj2 (proj2 (proj2 Lv))) bc bpads Hbc_sym Hpads) as (_ & Cb & _).
    destruct Mi as (_ & _ & R2 & _). destruct (R2 bk ok Lk) as (-> & ->).
    destruct (Cb 16 (or_introl eq_refl)) as (v & L16 & A16).
    unfold a_down_real. change FFW_CTL with 156 in Lk. change Mptr with Mint32. rewrite Lk, Hoc0.
    change (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr 16))) with 16. rewrite L16, A16. reflexivity.
  Qed.

  Lemma entry_run_linked12 :
    forall (init m1 : mem) (is : list mem) (m : mem),
      mem_ok_lp bm MWF init -> Phi init -> PlatformKeep.plat_still lp init -> OWl init -> LR init ->
      entry_frame_step lp bm MWF Phi OWl init m1 ->
      Forall (fun i => PollFlank.pif_a_real (lp_ge lp) i = false) is ->
      reachable mem mem (frame_step lp bm MWF Phi OWl) m1 is m ->
      fb_ok lp bm MWF Phi OWl BR m /\ y_le bm PHI_YMAX m.
  Proof.
    intros init m1 is m Hok Hphi Hst How Hh He HA Hr.
    exact (entry_run_ok lp bm MWF Phi OWl PHI_YMAX
                    frame_action_linked12 render_ok_linked12 render_phi_linked12
                    BR (HoldReal.lid_in lp bm bc oc0 SafeB) (HoldReal.lid_out lp bm bc oc0 SafeB)
                    objects_linked12 b_poll b_pre b_post b_draw b_rest b_pause Hlvl_ow Hrender_ow
                    lvl_pre_linked12 lvl_post_linked12 seg_action_phi Hphi_y Hphi_sa_linked12
                    srd_ok_linked12 srd_keep_linked12 mid_keep_linked12 poll_ok_linked12
                    init m1 is m (start_a_up init Hok Hphi) (conj Hok (conj Hphi (conj Hst (conj How (conj Hh (entry_pause init m1 He)))))) He HA Hr).
  Qed.

  (* the height form and the star form for the run as the game does it: init is the memory after the
     load, m1 the end of the entry tick; is = nil gives the bound at m1 *)
  Theorem wmotr_noA_entry_height_bound_linked12 :
    forall (init m1 : mem) (is : list mem) (m : mem),
      mem_ok_lp bm MWF init -> Phi init -> PlatformKeep.plat_still lp init -> OWl init -> LR init ->
      entry_frame_step lp bm MWF Phi OWl init m1 ->
      Forall (fun i => PollFlank.pif_a_real (lp_ge lp) i = false) is ->
      reachable mem mem (frame_step lp bm MWF Phi OWl) m1 is m ->
      y_le bm PHI_YMAX m.
  Proof.
    intros init m1 is m Hok Hphi Hst How Hh He HA Hr.
    exact (proj2 (entry_run_linked12 init m1 is m Hok Hphi Hst How Hh He HA Hr)).
  Qed.

  Theorem wmotr_noA_entry_star_linked12 :
    forall (init m1 : mem) (is : list mem) (m : mem),
      mem_ok_lp bm MWF init -> Phi init -> PlatformKeep.plat_still lp init -> OWl init -> LR init ->
      entry_frame_step lp bm MWF Phi OWl init m1 ->
      Forall (fun i => PollFlank.pif_a_real (lp_ge lp) i = false) is ->
      reachable mem mem (frame_step lp bm MWF Phi OWl) m1 is m ->
      StarLink.star_out (lp_ge lp) bm m.
  Proof.
    intros init m1 is m Hok Hphi Hst How Hh He HA Hr.
    exact (StarLink.star_out_of_ow _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 (entry_run_linked12 init m1 is m Hok Hphi Hst How Hh He HA Hr))))))).
  Qed.

End HeightLinked12.

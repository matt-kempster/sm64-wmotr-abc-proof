(* ======================================================================= *)
(* FrameRun.v -- the frame rows of execute_mario_action, each proved: the    *)
(* premises of EmaAll.ema_HM and EmaAfter.ema_after about the code.          *)
(* The lemmas from Hauto_case to frame_FS are HeightFrame's own, word for    *)
(* word (frame_FS for any arguments; HeightFrame uses Mario's update of the lid rule, so that file       *)
(* cannot be imported here).  When this is wired, HeightFrame should take    *)
(* them from here.                                                          *)
(*   ns_bm ns_ab ns_bc   Mario's block, the animation buffer and the        *)
(*                       controllers are no chase block                      *)
(* Not used by a capstone yet.                                              *)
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
From SM64.Proofs.WMotRRequiresA Require ObjPhase ObjWorld ObjLoop StepFree BhvVM UnloadKeep UnloadRows UnloadPc UnloadSi.
From SM64.Proofs.WMotRRequiresA Require CollSlots CollWalk DebugKeep BlindKeep BhvStep ObjStep CtrRow SpawnRow NvTab StarLink.
From SM64.Generated Require object_list_processor area platform_displacement.
From SM64.Proofs Require OsDmaFloor LptBody ObjExtBodies UpdateCameraBody.
From SM64.Proofs Require Import HeightInvariant HeightBudgetArith HeightMoveCatalog WMotRLevel
  WMotRWorld NoAActions.
Import ListNotations.
Section RUN.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Notation MWF := (MWF_real lp bm bc oc0 SafeB).
  Hypothesis HSafeB_syms : SafeB_syms_ok lp SafeB.
  Hypothesis Hbm_sym : Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm.
  Hypothesis Hbc_sym : Genv.find_symbol (lp_ge lp) mario._gControllers = Some bc.
  Hypothesis Hoc0 : oc0 = Ptrofs.zero.
  Hypothesis Hls : AudioInv.ls_contract_ai lp bm (NoA_real bm) MWF.
  Hypothesis Hdma_floor : OsDmaFloor.os_dma_floor.
  Hypothesis Hdma_anim : OsDmaFloor.pi_dma_anim_spec.
  Hypothesis Hsqrtf : sqrtf_spec.
  Hypothesis Hsqrtf_float : sqrtf_float.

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
    exact (naFA_proved lp H12 bm MWF Hgms (proj2 Hls)
             (fun m0 HM => mwf_real_ctl lp bm bc oc0 SafeB m0 HM) Hbm_sym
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
    budget_ok (MarioFoot.st_c c0) -> FS lp bm MWF c0 m -> CollSlots.coll_slots bm m ->
    forall vargs t res, eval_funcall function_entry2 (lp_ge lp) m (Internal mario.f_execute_mario_action) vargs t m' res -> FS lp bm MWF c0 m'.
  Proof.
    intros c0 m m' Htk Hb HF Hsl vargs t res Hev.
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

  Lemma ns_bm : ~ SafeB bm.
  Proof. exact (safeb_of_nonfam_sym lp SafeB HSafeB_syms _ _ Hbm_sym eq_refl). Qed.
  Lemma ns_ab : forall ab, Genv.find_symbol (lp_ge lp) mario._gMarioAnimsBuf = Some ab -> ~ SafeB ab.
  Proof. intros ab Hab. exact (safeb_of_nonfam_sym lp SafeB HSafeB_syms _ _ Hab eq_refl). Qed.
  Lemma ns_bc : forall m b oc, MWF m -> Mem.load Mptr m bm 156 = Some (Vptr b oc) -> ~ SafeB b.
  Proof.
    intros m0 bc' oc HM Hl. destruct HM as (_ & _ & R2 & _). destruct (R2 _ _ Hl) as [-> _].
    exact (safeb_of_nonfam_sym lp SafeB HSafeB_syms _ _ Hbc_sym eq_refl).
  Qed.
  Lemma window : forall mm mm' ch (delta : Z) vv,
    MWF mm -> store_window_ok delta (size_chunk ch) = true -> Mem.store ch mm bm delta vv = Some mm' -> MWF mm'.
  Proof. exact (mwf_window_linked12 lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0). Qed.
  Lemma ints : MpiSplit.int_leaves lp bm MWF.
  Proof. exact (IntLeaves.int_leaves_linked12 lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0 Hsqrtf (proj1 Hls) Hdma_floor). Qed.
  Lemma start : forall m c, mem_ok_lp bm MWF m -> RenderKeep.phiw lp bm m -> a_down_real bm m = false ->
    read_cells bm m c -> FS lp bm MWF (MarioFoot.Frame_start c m) m.
  Proof.
    intros m c Hok ((Ha & _) & Hw & Hmo & Hf & Hu & Haw & Hl) HD Hc.
    split; [exact Hok |].
    split; [exact (conj Ha (conj Hw (conj Hmo (conj HD (conj Hf (conj Hu (conj Haw Hl))))))) |].
    exists c. split; [exact Hc | exact (conj (Relation_Operators.rt_refl _ _ _) (MarioFoot.MF_refl _ _ _))].
  Qed.
End RUN.

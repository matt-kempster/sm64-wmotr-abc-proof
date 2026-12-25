(* ======================================================================= *)
(* StatLeaves: GOAL 1's per-handler results for the stationary, object and *)
(* cutscene groups, exported over the link (MovLeaves' analogue): every    *)
(* handler those three dispatchers call keeps mem_ok.  StatSplit uses them *)
(* across each handler call.  Nothing new is assumed: each argument is a   *)
(* proved row of NoAImpliesNoFlyLinked / NoAImpliesNoFlyTwelve at the      *)
(* capstone's own premises (the terms are frame_call_ok_real_mwf's).       *)
(* ======================================================================= *)

From Coq Require Import ZArith List.
From compcert Require Import Coqlib Maps AST Integers Values Memory Globalenvs
  Ctypes Clight Linking.
From SM64.Generated Require mario mario_actions_stationary mario_actions_moving
  mario_actions_airborne mario_actions_cutscene mario_actions_automatic mario_actions_object
  interaction behavior_actions level_update mario_step surface_collision math_util audio_external.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2 RestSurface MWFReal SpawnInit
  AGates FpuFloor OsDmaFloor.
From SM64.Proofs Require Import AirborneSurface DispatchKit CutsceneSurface StationarySurface
  ObjectSurface FloorsSurface WarpSurface ActWriterSurface ObjectLeafSurface FloorsLeafSurface
  AutomaticLeafSurface LocalVarsSurface OutParamSurface WindSurface RetSurface MboCSurface PerformAirStepSurface
  MarioStepSurface StationarySurface StationaryLeafSurface LinkedTwelve.
From SM64.Proofs Require Import NoAImpliesNoFlyLinked.
From SM64.Proofs Require CutsceneLeafSurface NoAImpliesNoFlyTwelve.
Module N2 := NoAImpliesNoFlyLinked.
Module N12 := NoAImpliesNoFlyTwelve.

(* eassumption would unify two programs (hangs): the linkorder premises are
   matched by syntax *)
Ltac nas := match goal with
  | |- linkorder ?p _ => match goal with H : linkorder ?q _ |- _ => constr_eq p q; exact H end
  | _ => eassumption end.
Ltac nx l := eapply l; nas.

Section StatLeaves.
  Variables (lp : Clight.program) (H12 : linked12 lp).
  Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hsy : SafeB_syms_ok lp SafeB.
  Hypothesis Hbm : Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm.
  Hypothesis Hbc : Genv.find_symbol (lp_ge lp) mario._gControllers = Some bc.
  Hypothesis Ho : oc0 = Ptrofs.zero.
  Hypothesis Hsq : sqrtf_spec.
  Hypothesis Hls : call_pres_ext lp bm (NoA_real bm) (MWF_real lp bm bc oc0 SafeB)
    audio_external._load_sequence.
  Hypothesis Hdma : os_dma_floor.

  Ltac leaves_ctx :=
    pose proof (N12.Hspawn lp H12 bm bc oc0 Hbm Hbc Ho) as Hsp;
    pose proof (linked12_LO_math lp H12) as LO_math;
    pose proof (linked12_LO_surf lp H12) as LO_surf;
    pose proof (linked12_LO_mario lp H12) as LO_mario;
    pose proof (linked12_LO_stp lp H12) as LO_stp;
    pose proof (linked12_LO_int lp H12) as LO_int;
    pose proof (linked12_LO_sta lp H12) as LO_sta;
    pose proof (linked12_LO_obj lp H12) as LO_obj;
    pose proof (linked12_LO_cut lp H12) as LO_cut;
    pose proof (linked12_LO_mov lp H12) as LO_mov;
    pose proof (linked12_LO_lvl lp H12) as LO_lvl;
    pose proof (N12.Hpres_obj_ext_open lp H12 bm bc oc0 SafeB Hsy Hbm Hbc Ho Hsq Hls) as Hoe;
    pose proof (N2.Hpres_obj_ext lp bm bc oc0 SafeB Hsy Hsp LO_math Hoe) as Hpres_obj_ext;
    pose proof (N2.Hbc_bm lp bm bc oc0 Hsp) as Hbc_bm;
    pose proof (N2.HSafeB_not_bm lp bm bc oc0 SafeB Hsy Hsp) as HSafeB_not_bm;
    pose proof (N2.HSafeB_not_bc lp bm bc oc0 SafeB Hsy Hsp) as HSafeB_not_bc;
    pose proof (N2.Hgms_blk lp bm bc oc0 SafeB Hsy Hsp) as Hgms_blk;
    pose proof (N2.Hgtimer_blk lp bm bc oc0 SafeB Hsy Hsp) as Hgtimer_blk;
    pose proof (N2.Htable_blk lp bm bc oc0 SafeB Hsy Hsp) as Htable_blk;
    pose proof (N2.Hktab_blk lp bm bc oc0 SafeB Hsy Hsp) as Hktab_blk;
    pose proof (N2.Hglob_blk lp bm bc oc0 SafeB Hsy Hsp) as Hglob_blk;
    assert (Hcp_spawn : call_pres_ext_sg lp bm (NoA_real bm) (MWF_real lp bm bc oc0 SafeB) SafeB
              behavior_actions._spawn_object) by nx N12.Hcp_spawn_real;
    assert (Hcp_soawr : call_pres_ext_sg lp bm (NoA_real bm) (MWF_real lp bm bc oc0 SafeB) SafeB
              mario_actions_cutscene._spawn_object_abs_with_rot) by nx N12.Hcp_soawr_real;
    assert (Hceo : forall fid, mem_id fid N2.cut_ext_open_ids = true ->
              call_pres_ext lp bm (NoA_real bm) (MWF_real lp bm bc oc0 SafeB) fid)
      by nx N12.Hpres_cut_ext_open;
    assert (Hpres_cut_ext : forall fid, mem_id fid CutsceneLeafSurface.cut_ext_ids = true ->
              call_pres_ext lp bm (NoA_real bm) (MWF_real lp bm bc oc0 SafeB) fid)
      by nx N2.Hpres_cut_ext;
    assert (Hpres_floors_ext : forall fid, mem_id fid floors_ext_ids = true ->
              call_pres_ext lp bm (NoA_real bm) (MWF_real lp bm bc oc0 SafeB) fid)
      by nx N12.Hpres_floors_ext;
    assert (Hpres_warp_ext : forall fid, mem_id fid warp_ext_ids = true ->
              call_pres_ext lp bm (NoA_real bm) (MWF_real lp bm bc oc0 SafeB) fid)
      by nx N12.Hpres_warp_ext.

  Lemma sta_leaves_linked12 :
    forall fid f, mem_id fid stationary_callee_ids = true ->
      (prog_defmap mario_actions_stationary.prog) ! fid = Some (Gfun (Internal f)) ->
      body_pres lp (NoA_real bm) (MWF_real lp bm bc oc0 SafeB) bm f.
  Proof.
    leaves_ctx.
    exact
    (stationary_leaf_callees_pres lp LO_mario LO_stp LO_sta LO_int bm (NoA_real bm) (MWF_real lp bm bc oc0
    SafeB) (mwf_real_ctl lp bm bc oc0 SafeB) (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
    Hgms_blk Hgtimer_blk Htable_blk Hktab_blk) (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk)
    (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
    SafeB HSafeB_not_bm (mwf_real_chase_root lp bm bc oc0 SafeB) (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm
    HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk) (mwf_real_root_store lp bm bc oc0
    SafeB Hbc_bm HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk) (mwf_real_sglob lp bm bc oc0 SafeB)
    (mwf_real_chase_step lp bm bc oc0 SafeB) (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
    HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk) (mwf_real_inp lp bm bc oc0 SafeB) (mwf_real_umbi
    lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk) ltac:(nx
    N2.Hdg_v3f_real) ltac:(nx N2.Hdg_v3s_real) ltac:(nx N12.Hsma_real) (Hpres_obj_ext mario._play_sound
    eq_refl) ltac:(nx N12.Hpres_sta_ext) (N2.Hcp_pgs lp LO_mario bm bc oc0 SafeB Hsy Hsp LO_surf LO_math
    LO_stp Hoe) (Hpres_obj_ext interaction._segmented_to_virtual eq_refl) (Hpres_obj_ext
    interaction._stop_shell_music eq_refl) ltac:(nx N12.Hcsp_osh_real) (Hpres_obj_ext interaction._sqrtf
    eq_refl) (Hpres_obj_ext interaction._atan2s eq_refl) (AutomaticLeafSurface.Hffhrp lp LO_mario bm
    (NoA_real bm) (MWF_real lp bm bc oc0 SafeB) (mwf_real_ctl lp bm bc oc0 SafeB) (mwf_real_window lp bm bc
    oc0 SafeB Hbc_bm HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk) (mwf_real_glob lp bm bc oc0
    SafeB Hbc_bm Hglob_blk) (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm Hgms_blk Hgtimer_blk
    Htable_blk Hktab_blk) SafeB HSafeB_not_bm (mwf_real_chase_root lp bm bc oc0 SafeB) (mwf_real_chase lp bm
    bc oc0 SafeB Hbc_bm HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
    (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
    (mwf_real_sglob lp bm bc oc0 SafeB) (mwf_real_chase_step lp bm bc oc0 SafeB) (mwf_real_chase_ptr lp bm bc
    oc0 SafeB Hbc_bm HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk) ltac:(nx
    N2.Hocp_find_floor) (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm) (fun m l m' Hf HM => mwf_real_free lp bm
    bc oc0 SafeB Hbc_bm m m' l Hf HM) (mwf_real_safe_valid lp bm bc oc0 SafeB) ltac:(nx N2.Hglob_valid)
    ltac:(nx N2.aut_local_store)) ltac:(nx N12.Hcsp_scm_real) (call_pres_of_body lp bm (NoA_real bm)
    (MWF_real lp bm bc oc0 SafeB) (mwf_real_ctl lp bm bc oc0 SafeB) level_update.prog
    level_update._level_trigger_warp level_update.f_level_trigger_warp LO_lvl floors_warp_internal (warp_pres
    lp LO_mario LO_lvl bm (NoA_real bm) (MWF_real lp bm bc oc0 SafeB) (mwf_real_ctl lp bm bc oc0 SafeB)
    (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
    (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk) Hpres_warp_ext)) (Hpres_obj_ext
    interaction._save_file_get_total_star_count eq_refl) ltac:(nx N2.Hw1cp_v3fset_real) LO_lvl (Hpres_obj_ext
    level_update._save_file_get_flags eq_refl) (Hpres_obj_ext level_update._save_file_get_star_flags eq_refl)
    (Hpres_cut_ext level_update._create_dialog_box eq_refl) ltac:(intros fid0 f0 Hf0 _; vm_compute in Hf0;
    discriminate Hf0)).
  Qed.

  Lemma obj_leaves_linked12 :
    forall fid f, mem_id fid object_callee_ids = true ->
      (prog_defmap mario_actions_object.prog) ! fid = Some (Gfun (Internal f)) ->
      body_pres lp (NoA_real bm) (MWF_real lp bm bc oc0 SafeB) bm f.
  Proof.
    leaves_ctx.
    exact
    (object_callees_pres lp LO_mario LO_stp LO_int LO_obj bm (NoA_real bm) (MWF_real lp bm bc oc0 SafeB)
    (mwf_real_ctl lp bm bc oc0 SafeB) (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm Hgms_blk
    Hgtimer_blk Htable_blk Hktab_blk) (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk) (mwf_real_act_store
    lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk) SafeB HSafeB_not_bm
    (mwf_real_chase_root lp bm bc oc0 SafeB) (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
    HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk) (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm
    HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk) (mwf_real_sglob lp bm bc oc0 SafeB)
    (mwf_real_chase_step lp bm bc oc0 SafeB) (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm
    HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk) (Hpres_obj_ext mario._play_sound eq_refl)
    ltac:(nx N2.Hdg_v3s_real) ltac:(nx N2.Hdg_v3f_real) ltac:(nx N12.Hcsp_scm_real) (Hpres_obj_ext
    interaction._segmented_to_virtual eq_refl) (Hpres_obj_ext interaction._stop_shell_music eq_refl) ltac:(nx
    N12.Hcsp_osh_real) ltac:(nx N12.Hsma_real) (Hpres_obj_ext mario_actions_object._approach_s32 eq_refl)
    (Hpres_obj_ext interaction._atan2s eq_refl) (Hpres_obj_ext interaction._virtual_to_segmented eq_refl)
    (N2.Hcp_pgs lp LO_mario bm bc oc0 SafeB Hsy Hsp LO_surf LO_math LO_stp Hoe)).
  Qed.

  Lemma cut_leaves_linked12 :
    forall fid f, mem_id fid cutscene_callee_ids = true ->
      (prog_defmap mario_actions_cutscene.prog) ! fid = Some (Gfun (Internal f)) ->
      body_pres lp (NoA_real bm) (MWF_real lp bm bc oc0 SafeB) bm f.
  Proof.
    leaves_ctx.
    exact
    (CutsceneLeafSurface.cutscene_leaf_callees_pres lp LO_mario LO_stp LO_int LO_lvl LO_cut bm (NoA_real bm)
    (MWF_real lp bm bc oc0 SafeB) (mwf_real_ctl lp bm bc oc0 SafeB) (mwf_real_window lp bm bc oc0 SafeB
    Hbc_bm HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk) (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm
    Hglob_blk) (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk
    Hktab_blk) SafeB HSafeB_not_bm (mwf_real_chase_root lp bm bc oc0 SafeB) (mwf_real_chase lp bm bc oc0
    SafeB Hbc_bm HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk) (mwf_real_root_store
    lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk) (mwf_real_sglob lp bm
    bc oc0 SafeB) (mwf_real_chase_step lp bm bc oc0 SafeB) (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm
    HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk) (Hpres_obj_ext mario._play_sound
    eq_refl) ltac:(nx N12.Hsma_real) ltac:(nx N12.Hsmawa_real) ltac:(nx N2.Hdg_v3f_real) ltac:(nx
    N2.Hdg_v3s_real) (call_pres_of_body lp bm (NoA_real bm) (MWF_real lp bm bc oc0 SafeB) (mwf_real_ctl lp bm
    bc oc0 SafeB) level_update.prog level_update._level_trigger_warp level_update.f_level_trigger_warp LO_lvl
    floors_warp_internal (warp_pres lp LO_mario LO_lvl bm (NoA_real bm) (MWF_real lp bm bc oc0 SafeB)
    (mwf_real_ctl lp bm bc oc0 SafeB) (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm Hgms_blk
    Hgtimer_blk Htable_blk Hktab_blk) (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk) Hpres_warp_ext))
    (N2.Hcp_pas lp LO_mario bm bc oc0 SafeB Hsy Hsp LO_surf LO_math LO_stp Hoe) ltac:(nx N12.Hcsp_scm_real)
    (Hpres_obj_ext interaction._set_camera_shake_from_hit eq_refl) (StationaryLeafSurface.llit_row lp
    LO_mario bm (NoA_real bm) (MWF_real lp bm bc oc0 SafeB) (mwf_real_ctl lp bm bc oc0 SafeB)
    (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
    (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk) (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm
    HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk) SafeB HSafeB_not_bm (mwf_real_chase_root lp bm
    bc oc0 SafeB) (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk
    Htable_blk Hktab_blk) (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm Hgms_blk Hgtimer_blk
    Htable_blk Hktab_blk) (mwf_real_sglob lp bm bc oc0 SafeB) (mwf_real_chase_step lp bm bc oc0 SafeB)
    (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk
    Hktab_blk) LO_lvl (Hpres_obj_ext level_update._save_file_get_flags eq_refl) (Hpres_obj_ext
    level_update._save_file_get_star_flags eq_refl) (Hpres_cut_ext level_update._create_dialog_box eq_refl))
    (ObjectLeafSurface.pmlso_row lp LO_mario bm (NoA_real bm) (MWF_real lp bm bc oc0 SafeB) (mwf_real_ctl lp
    bm bc oc0 SafeB) (mwf_real_window lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk
    Hktab_blk) (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm Hglob_blk) (mwf_real_act_store lp bm bc oc0 SafeB
    Hbc_bm HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk) SafeB HSafeB_not_bm (mwf_real_chase_root
    lp bm bc oc0 SafeB) (mwf_real_chase lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm HSafeB_not_bc Hgms_blk
    Hgtimer_blk Htable_blk Hktab_blk) (mwf_real_root_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm Hgms_blk
    Hgtimer_blk Htable_blk Hktab_blk) (mwf_real_sglob lp bm bc oc0 SafeB) (mwf_real_chase_step lp bm bc oc0
    SafeB) (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk
    Htable_blk Hktab_blk) (Hpres_obj_ext mario._play_sound eq_refl)) Hpres_cut_ext ltac:(nx
    N12.Hcsp_omfd_real) ltac:(nx N12.Hcsp_scale_real) ltac:(nx N2.Hcs_soawr_real) (Hpres_obj_ext
    interaction._atan2s eq_refl) ltac:(nx N2.Hcpx_approach_real) ltac:(nx N2.Hcpx_so_real) (Hpres_obj_ext
    interaction._save_file_get_flags eq_refl) (Hpres_obj_ext interaction._save_file_set_flags eq_refl)
    (Hpres_obj_ext mario._sqrtf eq_refl) ltac:(nx N2.Hdg_v3fset_real) (N2.Hcp_pgs lp LO_mario bm bc oc0 SafeB
    Hsy Hsp LO_surf LO_math LO_stp Hoe) (mwf_real_alloc lp bm bc oc0 SafeB Hbc_bm) (fun m l m' Hf HM =>
    mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM) (mwf_real_safe_valid lp bm bc oc0 SafeB) ltac:(nx
    N2.Hglob_valid) ltac:(nx N2.aut_local_store) (Hpres_obj_ext interaction._segmented_to_virtual eq_refl)
    ltac:(nx N12.Hgeo_real) ltac:(nx N12.Hocp_rai_real) (Hpres_obj_ext interaction._stop_shell_music eq_refl)
    ltac:(nx N12.Hcsp_osh_real) (call_pres_of_body lp bm (NoA_real bm) (MWF_real lp bm bc oc0 SafeB)
    (mwf_real_ctl lp bm bc oc0 SafeB) mario.prog mario._update_mario_sound_and_camera
    mario.f_update_mario_sound_and_camera LO_mario umsc_pin (umsc_pres lp LO_mario bm (NoA_real bm) (MWF_real
    lp bm bc oc0 SafeB) (mwf_real_ctl lp bm bc oc0 SafeB) (mwf_real_window lp bm bc oc0 SafeB Hbc_bm
    HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk) (mwf_real_glob lp bm bc oc0 SafeB Hbc_bm
    Hglob_blk) (mwf_real_act_store lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk
    Hktab_blk) SafeB HSafeB_not_bm (mwf_real_chase_root lp bm bc oc0 SafeB) (mwf_real_chase lp bm bc oc0
    SafeB Hbc_bm HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk) (mwf_real_root_store
    lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk) (mwf_real_sglob lp bm
    bc oc0 SafeB) (mwf_real_chase_step lp bm bc oc0 SafeB) (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbc_bm
    HSafeB_not_bm HSafeB_not_bc Hgms_blk Hgtimer_blk Htable_blk Hktab_blk) ltac:(nx N12.Hcsp_scm_real)
    (Hpres_floors_ext mario._raise_background_noise eq_refl))) (Hpres_obj_ext
    interaction._save_file_clear_flags eq_refl) ltac:(nx N12.Hcp_spawn_real) ltac:(nx N2.Hmobj_safe_real)
    ltac:(nx N2.Hgobj_safe) ltac:(nx N12.Hcp_soawr_real) ltac:(nx N2.Hdg_v3scopy_real) (Hpres_obj_ext
    mario_actions_cutscene._override_viewport_and_clip eq_refl) (Hpres_obj_ext
    mario_actions_cutscene._reset_cutscene_msg_fade eq_refl) (Hpres_obj_ext
    mario_actions_cutscene._anim_spline_init eq_refl) ltac:(nx N2.Hdg_spoll_real) (mwf_real_inp lp bm bc oc0
    SafeB) (mwf_real_input lp bm bc oc0 SafeB Hbc_bm HSafeB_not_bm Hgms_blk Hgtimer_blk Htable_blk Hktab_blk)
    ltac:(nx N2.Hdg_v3f_real) ltac:(nx N2.Hdg_v3s_real) ltac:(nx N2.Hw1cp_v3f_real) ltac:(nx
    N2.Hwlcp_v3f_real) ltac:(nx N2.Hocp_find_floor) (AutomaticLeafSurface.Hocp_resolve lp LO_mario bm
    (NoA_real bm) (MWF_real lp bm bc oc0 SafeB) (mwf_real_ctl lp bm bc oc0 SafeB) SafeB (mwf_real_alloc lp bm
    bc oc0 SafeB Hbc_bm) (fun m l m' Hf HM => mwf_real_free lp bm bc oc0 SafeB Hbc_bm m m' l Hf HM)
    (mwf_real_safe_valid lp bm bc oc0 SafeB) ltac:(nx N2.Hglob_valid) ltac:(nx N2.aut_local_store) ltac:(nx
    N2.Holcp_fwc_real)) LO_mov (fun fid f Hmem _ => CutsceneLeafSurface.cut_rest_vacuous _ fid Hmem)).
  Qed.
End StatLeaves.

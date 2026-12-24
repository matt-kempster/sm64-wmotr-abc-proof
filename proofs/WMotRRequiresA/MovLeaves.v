(* ======================================================================= *)
(* MovLeaves: GOAL 1's per-handler result for the moving group, exported   *)
(* over the link (the analogue of air_leaves_linked12 and                  *)
(* auto_leaves_linked12): every handler the moving dispatcher calls keeps  *)
(* mem_ok.  MovSplit uses it across each handler call.  Nothing new is     *)
(* assumed: each argument is a proved row of NoAImpliesNoFlyLinked /       *)
(* NoAImpliesNoFlyTwelve at the capstone's own premises.                   *)
(* ======================================================================= *)

From Coq Require Import ZArith List.
From compcert Require Import Coqlib Maps AST Integers Values Memory Globalenvs
  Ctypes Clight Linking.
From SM64.Generated Require mario mario_actions_moving mario_actions_automatic interaction
  audio_external level_update.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2 RestSurface MWFReal SpawnInit
  AGates FpuFloor OsDmaFloor.
From SM64.Proofs Require Import MovingSurface MovingLeafSurface LinkedTwelve.
From SM64.Proofs Require Import NoAImpliesNoFlyLinked.
From SM64.Proofs Require NoAImpliesNoFlyTwelve FloorsSurface.
Module N2 := NoAImpliesNoFlyLinked.
Module N12 := NoAImpliesNoFlyTwelve.

Lemma mov_leaves_linked12 : forall lp (H12 : linked12 lp) bm bc oc0 SafeB,
  SafeB_syms_ok lp SafeB ->
  Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm ->
  Genv.find_symbol (lp_ge lp) mario._gControllers = Some bc ->
  oc0 = Ptrofs.zero ->
  sqrtf_spec ->
  FloorsSurface.call_pres_ext lp bm (NoA_real bm) (MWF_real lp bm bc oc0 SafeB)
    audio_external._load_sequence ->
  os_dma_floor ->
  forall fid f, mem_id fid moving_callee_ids = true ->
    (prog_defmap mario_actions_moving.prog) ! fid = Some (Gfun (Internal f)) ->
    body_pres lp (NoA_real bm) (MWF_real lp bm bc oc0 SafeB) bm f.
Proof.
  intros lp H12 bm bc oc0 SafeB Hsy Hbm Hbc Ho Hsq Hls Hdma.
  pose proof (N12.Hspawn lp H12 bm bc oc0 Hbm Hbc Ho) as Hsp.
  pose proof (linked12_LO_math lp H12) as LM.
  pose proof (linked12_LO_surf lp H12) as LS.
  pose proof (N12.Hpres_obj_ext_open lp H12 bm bc oc0 SafeB Hsy Hbm Hbc Ho Hsq Hls) as Hoe.
  pose proof (N2.Hpres_obj_ext lp bm bc oc0 SafeB Hsy Hsp LM Hoe) as Hpoe.
  pose proof (N2.Hbc_bm lp bm bc oc0 Hsp) as Hbb.
  pose proof (N2.HSafeB_not_bm lp bm bc oc0 SafeB Hsy Hsp) as Hnb.
  pose proof (N2.HSafeB_not_bc lp bm bc oc0 SafeB Hsy Hsp) as Hnc.
  pose proof (N2.Hgms_blk lp bm bc oc0 SafeB Hsy Hsp) as B1.
  pose proof (N2.Hgtimer_blk lp bm bc oc0 SafeB Hsy Hsp) as B2.
  pose proof (N2.Htable_blk lp bm bc oc0 SafeB Hsy Hsp) as B3.
  pose proof (N2.Hktab_blk lp bm bc oc0 SafeB Hsy Hsp) as B4.
  exact (moving_leaf_callees_pres lp (linked12_LO_mario lp H12) (linked12_LO_stp lp H12)
    (linked12_LO_mov lp H12) (linked12_LO_int lp H12) (linked12_LO_obj lp H12) bm
    (NoA_real bm) (MWF_real lp bm bc oc0 SafeB)
    (mwf_real_ctl lp bm bc oc0 SafeB)
    (mwf_real_window lp bm bc oc0 SafeB Hbb Hnb B1 B2 B3 B4)
    (mwf_real_glob lp bm bc oc0 SafeB Hbb (N2.Hglob_blk lp bm bc oc0 SafeB Hsy Hsp))
    (mwf_real_act_store lp bm bc oc0 SafeB Hbb Hnb B1 B2 B3 B4)
    SafeB Hnb
    (mwf_real_chase_root lp bm bc oc0 SafeB)
    (mwf_real_chase lp bm bc oc0 SafeB Hbb Hnb Hnc B1 B2 B3 B4)
    (mwf_real_root_store lp bm bc oc0 SafeB Hbb Hnb B1 B2 B3 B4)
    (mwf_real_sglob lp bm bc oc0 SafeB)
    (mwf_real_chase_step lp bm bc oc0 SafeB)
    (mwf_real_chase_ptr lp bm bc oc0 SafeB Hbb Hnb Hnc B1 B2 B3 B4)
    (N2.Hsfam_safe lp bm bc oc0 SafeB Hsy Hsp)
    ltac:(eapply N12.Hscp_mtxf_real; eassumption)
    (Hpoe mario._sqrtf eq_refl)
    (Hpoe mario._play_sound eq_refl)
    ltac:(eapply N12.Hsma_real; eassumption)
    ltac:(eapply N12.Hsmawa_real; eassumption)
    (N2.Hpres_mov_ext lp bm bc oc0 SafeB LM)
    (N2.Hcp_pgs lp (linked12_LO_mario lp H12) bm bc oc0 SafeB Hsy Hsp LS LM (linked12_LO_stp lp H12) Hoe)
    Hpoe
    ltac:(eapply N12.Hcsp_osh_real; eassumption)
    ltac:(eapply N12.Hcsp_scm_real; eassumption)
    (N2.Hdg_v3s_real lp bm bc oc0 SafeB Hsy Hsp LM)
    (N2.Hdg_v3f_real lp bm bc oc0 SafeB Hsy Hsp LM)
    (mwf_real_ktab lp bm bc oc0 SafeB)
    (mwf_real_inp lp bm bc oc0 SafeB)
    (mwf_real_input lp bm bc oc0 SafeB Hbb Hnb B1 B2 B3 B4)
    (mwf_real_alloc lp bm bc oc0 SafeB Hbb)
    (fun m l m' Hf HM => mwf_real_free lp bm bc oc0 SafeB Hbb m m' l Hf HM)
    (mwf_real_safe_valid lp bm bc oc0 SafeB)
    (N2.Hglob_valid lp bm bc oc0 SafeB)
    (N2.aut_local_store lp bm bc oc0 SafeB Hsp)
    (N2.Hocp_find_floor lp bm bc oc0 SafeB Hsy Hsp LS)
    (N2.Holcp_fwc_real lp bm bc oc0 SafeB Hsy Hsp LS)
    ltac:(eapply N2.Hwlcp_v3f_real; eassumption)
    ltac:(intros fid0 f0 Hf0 _; vm_compute in Hf0; discriminate Hf0)).
Qed.

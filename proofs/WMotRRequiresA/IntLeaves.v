(* ======================================================================= *)
(* IntLeaves: GOAL 1's results about mario_process_interactions' pieces,   *)
(* exported over the link (the analogue of MovLeaves): the static flags'   *)
(* stores, the handler table's boot value, every interact_* handler and    *)
(* check_kick_or_punch_wall keep mem_ok.  MpiSplit uses them at the        *)
(* memories between two steps of the real body.  Nothing new is assumed:   *)
(* each argument is a proved row of NoAImpliesNoFlyLinked /                *)
(* NoAImpliesNoFlyTwelve at the capstone's own premises.                   *)
(* ======================================================================= *)

From Coq Require Import ZArith List.
From compcert Require Import Coqlib Maps AST Integers Values Memory Globalenvs
  Ctypes Clight Linking.
From SM64.Generated Require mario interaction audio_external level_update.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2 RestSurface MWFReal SpawnInit
  AGates FpuFloor OsDmaFloor.
From SM64.Proofs Require Import InterSurface LinkedTwelve BootMWF.
From SM64.Proofs Require Import NoAImpliesNoFlyLinked.
From SM64.Proofs Require NoAImpliesNoFlyTwelve FloorsSurface.
From SM64.Proofs.WMotRRequiresA Require MpiSplit.
Module N2 := NoAImpliesNoFlyLinked.
Module N12 := NoAImpliesNoFlyTwelve.

Lemma int_leaves_linked12 : forall lp (H12 : linked12 lp) bm bc oc0 SafeB,
  SafeB_syms_ok lp SafeB ->
  Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm ->
  Genv.find_symbol (lp_ge lp) mario._gControllers = Some bc ->
  oc0 = Ptrofs.zero ->
  sqrtf_spec ->
  FloorsSurface.call_pres_ext lp bm (NoA_real bm) (MWF_real lp bm bc oc0 SafeB)
    audio_external._load_sequence ->
  os_dma_floor ->
  MpiSplit.int_leaves lp bm (MWF_real lp bm bc oc0 SafeB).
Proof.
  intros lp H12 bm bc oc0 SafeB Hsy Hbm Hbc Ho Hsq Hls Hdma.
  pose proof (N12.Hspawn lp H12 bm bc oc0 Hbm Hbc Ho) as Hsp.
  pose proof (linked12_LO_math lp H12) as LM.
  pose proof (linked12_LO_surf lp H12) as LS.
  pose proof (N12.Hpres_obj_ext_open lp H12 bm bc oc0 SafeB Hsy Hbm Hbc Ho Hsq Hls) as Hoe.
  pose proof (N2.Hbc_bm lp bm bc oc0 Hsp) as Hbb.
  pose proof (fun m0 HM => mwf_real_ctl lp bm bc oc0 SafeB m0 HM) as Hnoa.
  split; [| split; [| split]].
  - intros gid bg ch d v m m' Hin Hs HM Hst.
    refine (proj2 (mwf_real_glob lp bm bc oc0 SafeB Hbb (N2.Hglob_blk lp bm bc oc0 SafeB Hsy Hsp)
                     gid _ bg Hs) m m' ch d v HM Hst).
    unfold MpiSplit.mpi_globs in Hin. cbn [In] in Hin.
    destruct Hin as [<- | [<- | [<- | [<- | []]]]]; vm_compute; reflexivity.
  - intros m tb ofs v (_ & _ & _ & _ & _ & _ & _ & _ & _ & R9 & _) Hs L. exact (R9 _ _ _ Hs L).
  - intros hid f Hin Hd m ty pb mo o t m' vr Lmo Hev (V & A & HM).
    assert (HSpb : SafeB pb).
    { refine (mwf_real_chase_safe lp bm bc oc0 SafeB 136 m pb mo _ HM Lmo). vm_compute. reflexivity. }
    assert (Hb : body_pres_io lp bm (NoA_real bm) (MWF_real lp bm bc oc0 SafeB) SafeB f).
    { refine (N2.Hpres_ihandler lp (linked12_LO_mario lp H12) bm bc oc0 SafeB Hsy Hsp LS LM _ _
                (linked12_LO_int lp H12) (linked12_LO_stp lp H12) Hoe _ _ _ _ hid f Hin Hd);
        [ eapply N12.Hcsp_osh_real; eassumption
        | eapply N12.Hcsp_scm_real; eassumption
        | eapply N12.Hpres_floors_ext; eassumption
        | eapply N12.Hcp_spawn_real; eassumption
        | eapply N12.Hcpx_ibcd_real; eassumption
        | eapply N12.Hcpx_tbs_real; eassumption ]. }
    refine (Hb m (Vptr bm Ptrofs.zero) (Vint ty) (Vptr pb o) t m' vr _ _ Hev (Hnoa m HM) HM V A).
    + intros b o' E. injection E as <- <-. split; reflexivity.
    + intros b o' E. injection E as <- <-. exact HSpb.
  - intros Hr m t m' vr Hev (V & A & HM).
    destruct (N2.Hcp_ckpw_real lp (linked12_LO_mario lp H12) bm bc oc0 SafeB Hsy Hsp LS LM
                (linked12_LO_int lp H12) Hoe _ m _ t m' vr Hev Hr (conj eq_refl eq_refl) (Hnoa m HM) HM V A)
      as (V' & A' & M' & _).
    exact (conj V' (conj A' M')).
Qed.

(* ======================================================================= *)
(* PauseKeep.v -- a paused frame, poll and pause code and Mario's draw, on   *)
(* the frame boundary's invariant (HeightFrame.fb_ok).                       *)
(*   pause_keeps  the real play_mode_paused call keeps the invariant with    *)
(*                pause_w, and the mode after it is PAUSED or NORMAL; or the *)
(*                player left the course (CHANGE_LEVEL).                     *)
(*   poll_pause draw_pause rest_pause    pause_w through the frame's rest    *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_list_processor area level_update mario camera save_file game_init memory behavior_data ingame_menu
  platform_displacement.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates OsDmaFloor.
From SM64.Proofs Require FpuFloor NoAImpliesNoFlyTwelve MtxfBody.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase RenderKeep RenderFlank RenderAnim LevelGvars LevelWalk LevelWarp LevelFlank LevelKeep
  PollFlank PollKeep MidKeep AudioInv FfWorld PlatformKeep BhvVM LvlSave.
From SM64.Proofs.WMotRRequiresA Require Import LidHold HoldFrame HoldSame HoldBody.
From SM64.Proofs.WMotRRequiresA Require HoldSteps HoldMore BuddyGeo NonTerWalk HoldRend CamStep HoldExF HoldReal HoldRest.
From SM64.Proofs.WMotRRequiresA Require PauseCall PauseTail CamPhi.
Import ListNotations.
Local Open Scope Z_scope.
Module NW := NonTerWalk.
Module HF := HoldFrame.
Module OW := ObjWorld.
Module HM := HoldMore.
Module LU := level_update.
Local Opaque CM.load.
Set Default Timeout 120.
Ltac vmr := vm_compute; reflexivity.
Ltac idn := let E := fresh in intro E; vm_compute in E; discriminate E.

Section PAUSE.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis HSafeB_syms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Hypothesis Hfloor : os_dma_floor.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation MWF := (MWF_real lp bm bc oc0 SafeB).
Notation OF := (mem_ok_lp bm MWF).
Notation phiw := (RenderKeep.phiw lp bm).
Notation Fw := (HF.Fw lp bm bc oc0 SafeB).
Notation fx := (LevelWalk.fx lp bm).
Notation LR := (HoldReal.lid_rule lp bm bc oc0 SafeB).
Notation pause_w := (PauseCall.pause_w lp).
Notation mode_is := (PauseCall.mode_is lp).

Lemma lvl_of : forall m, phiw m -> FfWorld.lvl_w G m.
Proof. intros m (_ & _ & _ & _ & _ & _ & L). exact L. Qed.

(* ---- 1. the invariant through a listed footprint that no clause reads ---- *)
Section QUIET.
Variable Xs : list ident.
Hypothesis Q1 : forallb (fun id => negb (existsb (Pos.eqb id) RenderKeep.core_ids)) Xs = true.
Hypothesis Q2 : existsb (Pos.eqb OLP._gObjectPool) Xs = false.
Hypothesis Q3 : forallb (fun id => negb (existsb (Pos.eqb id) FfWorld.lvl_rd_ids) || existsb (Pos.eqb id) FfWorld.aud_ls_ids) Xs = true.
Hypothesis Q4 : forallb (fun id => negb (existsb (Pos.eqb id) FfWorld.aud_ls_ids)) Xs = true.
Hypothesis Q5 : forallb (fun id => negb (existsb (Pos.eqb id) Xs)) PollKeep.ow_ids = true.
Hypothesis Q6 : existsb (Pos.eqb level_update._gMarioStates) Xs = false.
Hypothesis Q7 : forallb (fun id => negb (existsb (Pos.eqb id) Xs)) (map BhvVM.v_s BhvVM.vm_tab ++ OW.BH3) = true.
Lemma nin : forall (f : ident -> bool) l, forallb (fun id => negb (f id)) l = true -> forall id, In id l -> f id = false.
Proof. intros f l H id I. pose proof (proj1 (forallb_forall _ _) H id I) as R. cbv beta in R. apply negb_true_iff in R. exact R. Qed.
Lemma quiet_fw : forall m m', Fw m -> OF m' -> fx Xs m m' -> LevelWalk.cl_rel G m m' -> Fw m'.
Proof.
  intros m m' (Ok & Ph & O) Ok' F Cl. pose proof (lvl_of m Ph) as L.
  split; [ exact Ok' | split ].
  - refine (LevelKeep.lvl_keeps_core lp bm Hbm_sym Xs (nin _ _ Q1) Q2 m m' Ph F Cl (RenderKeep.phiw_surf_apart lp bm Xs m Ph) _).
    apply (LevelKeep.lvl_w_fx_na lp bm Hbm_sym Xs m m' (LevelKeep.avoid_na Xs Q3) F L).
    exact (LevelKeep.aud_w_fx lp bm Hbm_sym Xs m m' (nin _ _ Q4) F (FfWorld.lvl_w_aud _ _ L)).
  - exact (PollKeep.fx_obj_w lp bm Hbm_sym Xs m m' (nin _ _ Q5) Q6 (nin _ _ Q7) F O).
Qed.
End QUIET.

(* ---- 2. back to the game: the mode, and lvl_safe_gvars ---- *)
Lemma pmx_lvl : incl LevelWalk.PMX LevelGvars.level_gvars.
Proof.
  intros id [<- | I]; [ apply MtxfBody.mem_id_In; vmr | unfold LevelGvars.level_gvars; apply in_or_app; left; exact I ].
Qed.
Lemma go_warp : forall m m', FfWorld.warp_w G m -> pause_w m -> mode_is 2 m -> fx LevelWalk.PMX m m' -> FfWorld.warp_w G m'.
Proof.
  intros m m' (_ & W2 & W3 & W4 & W5) P M F.
  assert (K : forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) LevelWalk.PMX = false -> id <> LU._gMarioStates ->
    forall ch z, Mem.load ch m' b z = Mem.load ch m b z).
  { intros id b S N Ne ch z. exact (LevelWarp.fx_keep lp bm Hbm_sym LevelWalk.PMX id b ch z m m' S N Ne F). }
  split; [ | split; [ | split; [ | split ] ] ].
  - intros bp bw Sp Sw _. rewrite (K _ bw Sw ltac:(vmr) ltac:(idn)). exact (P bp bw Sp Sw (M bp Sp)).
  - intros b S. rewrite (K _ b S ltac:(vmr) ltac:(idn)). exact (W2 b S).
  - intros b S. rewrite (K _ b S ltac:(vmr) ltac:(idn)). exact (W3 b S).
  - intros bo bs So Ss. rewrite (K _ bo So ltac:(vmr) ltac:(idn)), (K _ bs Ss ltac:(vmr) ltac:(idn)). exact (W4 bo bs So Ss).
  - intros bo So. rewrite (K _ bo So ltac:(vmr) ltac:(idn)). exact (W5 bo So).
Qed.
Lemma go_fw : forall m m', Fw m -> pause_w m -> mode_is 2 m -> OF m' -> fx LevelWalk.PMX m m' -> LevelWalk.cl_rel G m m' ->
  (AudioInv.AudioInv G m -> AudioInv.AudioInv G m') -> Fw m'.
Proof.
  intros m m' (Ok & Ph & O) P M Ok' F Cl Ai. pose proof (lvl_of m Ph) as L.
  pose proof (PauseTail.fx_mono lp bm _ _ m m' pmx_lvl F) as Fl.
  split; [ exact Ok' | split ].
  - refine (LevelKeep.lvl_keeps_gen lp bm Hbm_sym LevelGvars.level_gvars LevelKeep.level_gvars_flank ltac:(vmr) m m' Ph Fl Cl
      (RenderKeep.phiw_surf_apart lp bm _ m Ph) _).
    apply (LevelKeep.lvl_w_tail lp bm Hbm_sym m m' L Fl).
    + exact (go_warp m m' (proj1 (proj2 (proj2 L))) P M F).
    + exact (proj2 (AudioInv.aud_w_eq G m') (Ai (proj1 (AudioInv.aud_w_eq G m) (FfWorld.lvl_w_aud _ _ L)))).
  - exact (PollKeep.fx_obj_w lp bm Hbm_sym LevelGvars.level_gvars m m'
      (RenderKeep.avoid_of PollKeep.ow_ids LevelGvars.level_gvars ltac:(vmr)) ltac:(vmr)
      (RenderKeep.avoid_of (map BhvVM.v_s BhvVM.vm_tab ++ OW.BH3) LevelGvars.level_gvars ltac:(vmr)) Fl O).
Qed.

(* ---- 3. the lid rule ---- *)
Lemma not_end : forall m, mode_is 2 m -> ~ HF.endg lp m.
Proof. intros m M (b & S & L). rewrite (M b S) in L. vm_compute in L. discriminate L. Qed.
Lemma lid_quiet : forall Xs m m', HoldSteps.fx_off Xs = true -> HoldExF.xoff Xs = true ->
  existsb (Pos.eqb memory._gGfxPoolEnd) (MS :: Xs) = false -> Fw m -> mode_is 2 m -> fx Xs m m' -> LR m -> LR m'.
Proof.
  intros Xs m m' A B C (_ & Ph & O) M F H pool la Sp Sl. destruct (H pool la Sp Sl) as [(Hh & He) | X]; [ left | exfalso; exact (not_end m M X) ].
  split.
  - exact (HoldSteps.fx_HH lp bm Hbm_sym bc oc0 SafeB pool la Sp Sl Sb Xs m m' ltac:(discriminate) ltac:(discriminate) A F O Ph Hh).
  - exact (HoldExF.ex_fx lp bm Hbm_sym SafeB pool la Sp Sl Xs m m' A B C F O Ph He).
Qed.
Lemma lid_go : forall m m', Fw m -> mode_is 2 m -> LvlSave.fxf lp bm m m' -> LR m -> LR m'.
Proof.
  intros m m' (_ & Ph & O) M F H pool la Sp Sl. destruct (H pool la Sp Sl) as [(Hh & He) | X]; [ left | exfalso; exact (not_end m M X) ].
  split; [ eapply CamStep.fxf_HH with (m0 := m); eassumption | ].
  edestruct CamStep.fxf_sv as (Kb & Kg & _ & _ & S & Sf & Vw); [ exact Hbm_sym | exact SafeB | exact Sp | exact Sl | exact F | exact O | exact Ph | ].
  eapply HoldExF.ex_same with (m := m); [ exact Hbm_sym | exact Sp | exact Sl | exact O | exact S | exact Sf | | | | | exact Vw | exact He ].
  - intros id b I Sb. apply (Kg id b); [ | exact Sb ]. destruct I as [<- | [<- | [<- | []]]]; vmr.
  - apply (HoldExF.gfx_kp lp). intros b Sb. exact (Kg memory._gGfxPoolEnd b ltac:(vmr) Sb).
  - intros k. exact (Kg OLP._gObjectPool pool ltac:(vmr) Sp _ _).
  - pose proof (Kb Mfloat32 HM.M_PY ltac:(vm_compute; discriminate)) as X. unfold gl, HoldSame.MS in X. rewrite Hbm_sym, !CM.load_eq in X. exact X.
Qed.

(* ---- 4. the call ---- *)
Theorem pause_keeps : forall m m', PauseCall.pause_call lp m m' ->
  Fw m -> PlatformKeep.plat_still lp m -> LR m -> pause_w m ->
  mode_is 4 m' \/ (Fw m' /\ PlatformKeep.plat_still lp m' /\ LR m' /\ pause_w m' /\ (mode_is 2 m' \/ mode_is 0 m')).
Proof.
  intros m m' C Fm Ps Hl P. pose proof (proj1 C) as M.
  destruct (LevelKeep.lu_sym lp H12 LU._sCurrPlayMode ltac:(idn)) as (bp & Hbp).
  destruct (PauseCall.pause_eff lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0 Hfloor m m' bp Hbp C (proj1 Fm))
    as [(Ok' & F & Cl) | [(Ok' & F & Ff & Cl & Ai & L) | L]].
  - right.
    split; [ exact (quiet_fw PauseCall.MMX ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr) m m' Fm Ok' F Cl) | ].
    split; [ exact (LevelKeep.fx_plat_still lp bm Hbm_sym PauseCall.MMX m m' ltac:(vmr) ltac:(vmr) F Ps) | ].
    split; [ exact (lid_quiet PauseCall.MMX m m' ltac:(vmr) ltac:(vmr) ltac:(vmr) Fm M F Hl) | ].
    split.
    + intros b bw Sb Sw. rewrite (LevelWarp.fx_keep lp bm Hbm_sym PauseCall.MMX _ b _ _ m m' Sb ltac:(vmr) ltac:(idn) F),
        (LevelWarp.fx_keep lp bm Hbm_sym PauseCall.MMX _ bw _ _ m m' Sw ltac:(vmr) ltac:(idn) F). exact (P b bw Sb Sw).
    + left. intros b Sb. rewrite (LevelWarp.fx_keep lp bm Hbm_sym PauseCall.MMX _ b _ _ m m' Sb ltac:(vmr) ltac:(idn) F). exact (M b Sb).
  - right. split; [ exact (go_fw m m' Fm P M Ok' F Cl Ai) | ].
    split; [ exact (LevelKeep.fx_plat_still lp bm Hbm_sym LevelWalk.PMX m m' ltac:(vmr) ltac:(vmr) F Ps) | ].
    split; [ exact (lid_go m m' Fm M Ff Hl) | split ].
    + intros b bw Sb _ X. rewrite Hbp in Sb. injection Sb as <-. rewrite L in X. vm_compute in X. discriminate X.
    + right. intros b Sb. rewrite Hbp in Sb. injection Sb as <-. exact L.
  - left. intros b Sb. rewrite Hbp in Sb. injection Sb as <-. exact L.
Qed.

(* ---- 5. pause_w through the poll and the draw ---- *)
Lemma pause_same : forall m m', (forall id b, In id [LU._sCurrPlayMode; LU._sWarpDest] -> Genv.find_symbol G id = Some b ->
  forall ch z, Mem.load ch m' b z = Mem.load ch m b z) -> pause_w m -> pause_w m'.
Proof.
  intros m m' K P bp bw Sp Sw. rewrite (K _ bp (or_introl eq_refl) Sp), (K _ bw (or_intror (or_introl eq_refl)) Sw). exact (P bp bw Sp Sw).
Qed.
Lemma pause_fx : forall Xs m m', forallb (fun id => negb (existsb (Pos.eqb id) Xs)) [LU._sCurrPlayMode; LU._sWarpDest] = true ->
  fx Xs m m' -> pause_w m -> pause_w m'.
Proof.
  intros Xs m m' N F. apply pause_same. intros id b I S ch z.
  refine (LevelWarp.fx_keep lp bm Hbm_sym Xs id b ch z m m' S (nin _ _ N id I) _ F). destruct I as [<- | [<- | []]]; idn.
Qed.
Theorem poll_pause : forall m i0 i m0, Fw i0 -> Fw i -> (i0 = m \/ PollFlank.srd_call lp m i0) -> MidKeep.mid_call lp i0 i ->
  PollFlank.pif_a_real G i = false -> PollFlank.rci_call lp i m0 -> pause_w m -> pause_w m0.
Proof.
  intros m i0 i m0 F0 Fi S M Na R P.
  assert (P0 : pause_w i0).
  { destruct S as [-> | S]; [ exact P | ]. exact (pause_fx PollKeep.srd_gvars m i0 ltac:(vmr) (PollKeep.srd_fx lp H12 Hfloor bm m i0 S) P). }
  destruct (HoldExF.mid_fx lp H12 bm Hbm_sym bc oc0 SafeB HSafeB_syms Hbc_sym Hoc0 Hfloor i0 i M F0) as (j & F1 & F2 & _).
  pose proof (pause_fx MidKeep.sgp_gvars j i ltac:(vmr) F2 (pause_fx MidKeep.agt_gvars i0 j ltac:(vmr) F1 P0)) as Pi.
  exact (pause_fx PollFlank.rci_gvars i m0 ltac:(vmr)
    (HoldExF.rci_fxs lp H12 bm Hbm_sym bc oc0 SafeB HSafeB_syms Hbc_sym Hoc0 Hfloor Hsq i m0 Fi Na R) Pi).
Qed.
Theorem draw_pause : forall m m', Fw m -> RenderFlank.render_call lp bm m m' -> pause_w m -> pause_w m'.
Proof.
  intros m m' (_ & Ph & O) C.
  destruct (LevelKeep.lu_sym lp H12 LU._sCurrPlayMode ltac:(idn)) as (bp & Hbp).
  pose proof O as (p0 & l0 & ? & ? & ? & ? & ? & ? & ? & Sp & _).
  destruct (HoldRend.rnd_kc lp H12 bm Hbm_sym p0 Sp m m' Ph O C) as (_ & _ & K).
  apply pause_same. intros id b I S. apply (K id b S). destruct I as [<- | [<- | []]]; vmr.
Qed.
(* the drawing outside Mario's node: HoldRest.rest_cells has both globals *)
Theorem rest_pause : forall m m', HoldRest.rest_cells lp bm m m' -> pause_w m -> pause_w m'.
Proof. intros m m' R. apply pause_same. intros id b I. apply (HoldRest.rc_glob _ _ _ _ R id b). destruct I as [<- | [<- | []]]; apply ObjPhase.existsb_in; vmr. Qed.
(* the slice after the objects *)
Theorem post_pause_real : LevelKeep.uc_keeps lp bm MWF SafeB -> AudioInv.ls_frame_ai lp ->
  forall m m', Fw m -> HoldReal.lid_out lp bm bc oc0 SafeB m -> LevelFlank.level_post_call lp m m' -> mode_is 0 m -> pause_w m'.
Proof.
  intros Huc Hls m m' F H C M. pose proof F as (Ok & Ph & O).
  destruct O as (pool & la & ? & ? & ? & ? & ? & ? & ? & Sp & Sl & _). pose proof (proj1 (H pool la Sp Sl)) as Hh.
  eapply PauseTail.post_pause with (Q := HF.HH lp bm bc oc0 SafeB pool la HF.Se) (m := m); try eassumption.
  - intros a b Cs Ha Pa. eapply CamPhi.cam_phi; eassumption.
  - intros m1 N1. eapply CamStep.hud_HH; eassumption.
Qed.
End PAUSE.

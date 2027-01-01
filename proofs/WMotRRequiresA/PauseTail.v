(* ======================================================================= *)
(* PauseTail.v -- the frame that starts a pause: play_mode_normal's slice    *)
(* after the objects gives PauseCall.pause_w (paused: no warp pending), when *)
(* it starts in PLAY_MODE_NORMAL.                                            *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking Errors.
From SM64.Generated Require mario level_update audio_external sound_init ingame_menu save_file camera area.
From SM64.Proofs Require Import SymbolicLinking ActionValueFrame Taint
  RealFrameLinked RealFrameValue AGates CensusV2 RestSurface MWFReal SpawnInit
  MathGeomBodies MathGeomGated MathBodies LinkedTwelve MtxfBody SaveFileBody
  ObjExtBodies AudioBodies OsDmaFloor.
From SM64.Proofs Require Import NoAImpliesNoFlyLinked.
From SM64.Proofs Require NoAImpliesNoFlyTwelve SaveDoSaveBody FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import RenderAnim LevelGvars LevelFlank LevelWalk RenderKeep.
From SM64.Proofs.WMotRRequiresA Require LevelWarp LevelKeep AudioInv FfWorld LvlSave CamRows CamFootKit CamFootTable.
From SM64.Proofs.WMotRRequiresA Require Import PauseCall.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Module LW := LevelWarp.

(* what the slice's end may write besides the mode *)
Definition NMX : list ident := level_update._sWarpDest :: level_update._gCurrCreditsEntry :: lvl_safe_gvars.
Definition nm_ids : list ident := LU._initiate_warp :: AX._sound_banks_disable :: safe_ids.
Definition ws_ok (o : option ident) (a : expr) : bool :=
  match o, a with None, Evar f (Tfunction _ _ _) => Pos.eqb f LU._warp_special | _, _ => false end.
Definition md_call_ok (o : option ident) (a : expr) (al : list expr) : bool :=
  LvlSave.nb_call_ok nil nil nm_ids o a al || ws_ok o a.

Section PT.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis HSafeB_syms : SafeB_syms_ok lp SafeB.
  Hypothesis Hbm_sym : Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm.
  Hypothesis Hbc_sym : Genv.find_symbol (lp_ge lp) mario._gControllers = Some bc.
  Hypothesis Hoc0 : oc0 = Ptrofs.zero.
  Hypothesis Hfloor : os_dma_floor.
  Notation G := (lp_ge lp).
  Notation MWF := (MWF_real lp bm bc oc0 SafeB).
  Notation OF := (ow_facts bm MWF).
  Notation phiw := (RenderKeep.phiw lp bm).
  Notation xs := (exec_stmt function_entry2 G empty_env).
  Let Hspawn := NoAImpliesNoFlyTwelve.Hspawn lp H12 bm bc oc0 Hbm_sym Hbc_sym Hoc0.
  Variables (bp bw bt bcr bd bo : block).
  Hypothesis Hbp : Genv.find_symbol G LU._sCurrPlayMode = Some bp.
  Hypothesis Hbw : Genv.find_symbol G LU._sWarpDest = Some bw.
  Hypothesis Hbt : Genv.find_symbol G LU._sTransitionTimer = Some bt.
  Hypothesis Hbcr : Genv.find_symbol G LU._gCurrCreditsEntry = Some bcr.
  Hypothesis Hbd : Genv.find_symbol G LU._gCurrDemoInput = Some bd.
  Hypothesis Hbo : Genv.find_symbol G LU._sDelayedWarpOp = Some bo.

  (* ---- 1. initiate_delayed_warp leaves the mode, or sets CHANGE_LEVEL ---- *)
  Lemma fx_mono : forall Xs Ys m m', incl Xs Ys -> fx lp bm Xs m m' -> fx lp bm Ys m m'.
  Proof.
    intros Xs Ys m m' I (U & P & N). split; [ | exact (conj P N) ]. eapply Mem.unchanged_on_implies; [ exact U | ].
    intros b z W _ X. apply W. destruct X as [(id & J & S) | X]; [ left; exists id; exact (conj (I _ J) S) | right; exact X ].
  Qed.
  Lemma of_mono : forall Xs Ys g, incl Xs Ys -> lfun_of lp bm bc oc0 SafeB Xs g -> lfun_of lp bm bc oc0 SafeB Ys g.
  Proof.
    intros Xs Ys g I H b fd S F m va t m' vr E O. destruct (H b fd S F m va t m' vr E O) as (O' & X). exact (conj O' (fx_mono _ _ _ _ I X)).
  Qed.
  Let LOx := linked12_LO_audio_external lp H12.
  Lemma nm_disable : lfun_of lp bm bc oc0 SafeB NMX AX._sound_banks_disable.
  Proof.
    refine (LvlSave.nfun_body lp bm bc oc0 SafeB NMX AX.prog _ AX.f_sound_banks_disable LOx _ _);
    [ vr | apply (LvlSave.nb_body lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0 NMX NOGT NOID NOID AX.f_sound_banks_disable);
           [ vr | intros g Hg; discriminate Hg ] ].
  Qed.
  Lemma nm_ids_ok : forall g, mem_id g nm_ids = true -> lfun_of lp bm bc oc0 SafeB NMX g.
  Proof.
    intros g Hg. unfold nm_ids in Hg. cbn [mem_id existsb] in Hg.
    apply orb_true_iff in Hg as [Hg | Hg].
    { apply Pos.eqb_eq in Hg. subst g. apply (of_mono WDX).
      - intros id [<- | I]; [ left; reflexivity | right; right; exact I ].
      - exact (proj1 (lfw_initiate_warp lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor)). }
    apply orb_true_iff in Hg as [Hg | Hg].
    { apply Pos.eqb_eq in Hg. subst g. exact nm_disable. }
    apply (of_mono lvl_safe_gvars); [ intros id I; right; right; exact I | ].
    exact (proj1 (safe_ids_lfun lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor g Hg)).
  Qed.
  Definition m04 (m : mem) : Prop :=
    Mem.load Mint16signed m bp 0 = Some (Vint Int.zero) \/ Mem.load Mint16signed m bp 0 = Some (Vint (Int.repr 4)).
  Lemma mode_fx : forall Xs m m', existsb (Pos.eqb LU._sCurrPlayMode) Xs = false -> fx lp bm Xs m m' ->
    Mem.load Mint16signed m' bp 0 = Mem.load Mint16signed m bp 0.
  Proof. intros Xs m m' N F. exact (LW.fx_keep lp bm Hbm_sym Xs _ bp Mint16signed 0 m m' Hbp N ltac:(let E := fresh in intro E; vm_compute in E; discriminate E) F). Qed.
  Lemma m04_fx : forall m m', fx lp bm NMX m m' -> m04 m -> m04 m'.
  Proof. intros m m' F H. unfold m04. rewrite (mode_fx NMX m m' ltac:(vr) F). exact H. Qed.
  Lemma idw_mode : forall m t m' vres, eval_funcall function_entry2 G m (Internal LU.f_initiate_delayed_warp) nil t m' vres ->
    OF m -> m04 m -> OF m' /\ m04 m'.
  Proof.
    intros m t m' vres Hf Hok Hm.
    destruct (entry0 G LU.f_initiate_delayed_warp m t m' vres eq_refl eq_refl Hf) as (le & out & Hx).
    refine (proj1 (lw_walk G empty_env (fun mm => OF mm /\ m04 mm) (lv_P lp bm nil nil)
              (lv_set_ok nil nil) (lv_store_ok NMX nil nil) md_call_ok _ _ _
              empty_env _ m _ t le m' out Hx eq_refl _ (lv_P_nil lp bm _) (conj Hok Hm))); [ | | | vr ].
    - intros id a le0 mm v Hk HP (Hq & _) Hev. exact (lv_set lp bm bc oc0 SafeB nil nil id a le0 mm v Hk HP Hq Hev).
    - intros lv rhs le0 mm t0 le1 mm' out0 Hk HP Hx0 (Hq & Hm0).
      destruct (lv_store lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn NMX nil nil lv rhs le0 mm t0 le1 mm' out0 mm Hk HP Hx0
        (conj Hq (fx_refl lp bm NMX mm))) as (Hq' & F).
      exact (conj Hq' (m04_fx _ _ F Hm0)).
    - intros o a al le0 mm t0 le1 mm' out0 Hk HP Hx0 (Hq & Hm0). unfold md_call_ok in Hk. apply orb_true_iff in Hk as [Hk | Hk].
      + destruct (LvlSave.nb_call lp H12 bm bc oc0 SafeB Hbm_sym Hbc_sym Hoc0 NMX nil nil nm_ids nm_ids_ok o a al le0 mm t0 le1 mm' out0 mm Hk HP Hx0
          (conj Hq (fx_refl lp bm NMX mm))) as ((Hq' & F) & HP').
        exact (conj (conj Hq' (m04_fx _ _ F Hm0)) HP').
      + unfold ws_ok in Hk. destruct o; [ discriminate Hk | ]. destruct a; try discriminate Hk.
        match type of Hk with (match ?ty with _ => _ end) = _ => destruct ty; try discriminate Hk end.
        apply Pos.eqb_eq in Hk. match type of Hk with ?i = _ => subst i end.
        destruct (LW.ws_step lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor bp Hbp _ _ _ _ _ _ _ _ _ _ Hx0 Hq) as (Hq' & _ & L).
        exact (conj (conj Hq' (or_intror L)) (lv_P_nil lp bm _)).
  Qed.

  (* ---- 2. the tail ---- *)
  Ltac kp1 Hfx H :=
    lazymatch type of Hfx with fx _ _ ?Xs ?M ?M' =>
    lazymatch type of H with Mem.load ?ch M ?b ?z = _ =>
    match goal with Hs : Genv.find_symbol _ ?id = Some b |- _ =>
      rewrite <- (LW.fx_keep lp bm Hbm_sym Xs id b ch z M M' Hs ltac:(vr)
                    ltac:(let E := fresh in intro E; vm_compute in E; discriminate E) Hfx) in H
    end end end.
  Ltac gread H Hsym :=
    eapply ev_gvar in H; [ | apply PTree.gempty | reflexivity ];
    let b := fresh "b" in let Hs := fresh "Hs" in
    destruct H as (b & Hs & H); rewrite Hsym in Hs; injection Hs as <-;
    cbn [Mem.loadv] in H; change (Ptrofs.unsigned Ptrofs.zero) with 0 in H.
  Ltac gtype H :=
    eapply ev_gfld in H;
    [ | exact (PTree.gempty _ _) | exact (fo_wd_type G (lu_cenv lp H12)) | reflexivity ];
    let b := fresh "b" in let Hs := fresh "Hs" in
    destruct H as (b & Hs & H); rewrite Hbw in Hs; injection Hs as <-;
    cbn [Mem.loadv] in H;
    change (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr OFS_WD_TYPE))) with 0 in H.
  Ltac not2 L := let E := fresh in intros E; rewrite L in E; exfalso; revert E; apply LW.vint_ne; let E := fresh in intro E; vm_compute in E; discriminate E.
  Ltac spm Hx Hok F L :=
    let x := fresh "x" in let Cx := fresh "Cx" in
    destruct (LW.spm_step lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor bp Hbp _ _ _ _ _ _ _ _ _ Hx Hok) as (_ & F & x & Cx & L);
    vm_compute in Cx; injection Cx as <-.

  Theorem tail_pause : forall le m t le' m' out,
    xs le m lv_tail t le' m' out -> OF m -> FfWorld.warp_w G m -> Mem.load Mint16signed m bp 0 = Some (Vint Int.zero) ->
    Mem.load Mint16signed m' bp 0 = Some (Vint (Int.repr 2)) -> Mem.load Mint8unsigned m' bw 0 = Some (Vint Int.zero).
  Proof.
    intros le m t le' m' out Hx Hok (W1 & W2 & W3 & W4 & W5) M0.
    cbv [lv_tail lv_post lv_r1 PMN sq1 sq2 fn_body LU.f_play_mode_normal] in Hx.
    apply LW.seq_plain in Hx as (t1 & le1 & m1 & t2 & HI & Hx); [ | reflexivity ].
    destruct (LW.lu_call lp H12 _ _ _ _ _ _ _ _ _ _ _ _ _ LW.dm_idw HI) as (vargs & t' & vres & Hel & Hf).
    assert (Ev : vargs = nil) by (clear - Hel; inv Hel; reflexivity). rewrite Ev in Hf. clear Ev.
    destruct (idw_mode _ _ _ _ Hf Hok (or_introl M0)) as (Hok1 & Hm1).
    assert (Q : LW.Qw bp bw bt bcr m1).
    { eapply (LW.idw_Q lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor Hbm_sym bp bw bt bcr bd bo); try eassumption; try reflexivity;
        [ exact (W3 bcr Hbcr) | exact (W2 bd Hbd) | exact (fun _ => W1 bp bw Hbp Hbw M0) | exact (fun n Hn => W5 bo Hbo n Hn) ]. }
    destruct Q as (_ & Qm).
    apply LW.seq_plain in Hx as (t3 & le2 & m2 & t4 & Hx & HR); [ | reflexivity ].
    apply ret_inv in HR as (-> & _).
    apply LW.seq_plain in Hx as (t5 & le3 & m3 & t6 & HS & Hx); [ | reflexivity ].
    apply set_inv in HS as (v6 & Hv6 & -> & -> & _). gread Hv6 Hbp.
    apply if_inv in Hx as (vc6 & bb6 & Hvc6 & Hbb6 & Hx).
    destruct bb6.
    2: { apply skip_inv in Hx as (-> & _ & _). destruct Hm1 as [L | L]; not2 L. }
    destruct Hm1 as [L1 | L1]; [ | rewrite L1 in Hv6; injection Hv6 as <-; exfalso; repeat LW.g1 ].
    specialize (Qm L1). clear Hvc6 Hbb6 Hv6.
    apply LW.seq_plain in Hx as (t7 & le4 & m4 & t8 & HS & Hx); [ | reflexivity ].
    apply set_inv in HS as (v7 & Hv7 & -> & -> & _). gtype Hv7.
    apply if_inv in Hx as (vc7 & bb7 & Hvc7 & Hbb7 & Hx).
    destruct bb7; [ spm Hx Hok1 F L; not2 L | ].
    apply LW.seq_plain in Hx as (t9 & le5 & m5 & t10 & HS & Hx); [ | reflexivity ].
    apply set_inv in HS as (v8 & Hv8 & -> & -> & _). gread Hv8 Hbt.
    apply if_inv in Hx as (vc8 & bb8 & Hvc8 & Hbb8 & Hx).
    destruct bb8; [ spm Hx Hok1 F L; not2 L | ].
    (* no warp and no transition: the type is NOT_WARPING *)
    assert (T0 : Mem.load Mint8unsigned m1 bw 0 = Some (Vint Int.zero)).
    { destruct Qm as [Q0 | [Q1 | (n & Qt & Qn)]]; [ exact Q0 | | ].
      - rewrite Q1 in Hv7. injection Hv7 as <-. exfalso. repeat LW.g1.
      - rewrite Qt in Hv8. injection Hv8 as <-.
        apply ev_binop in Hvc8 as (x1 & x2 & Hx1 & Hx2 & Hop').
        apply ev_temp in Hx1. rewrite PTree.gss in Hx1. injection Hx1 as <-.
        apply ev_const in Hx2. subst x2. cbn [typeof] in Hop'.
        exfalso. exact (Qn (LW.ne0_false _ _ _ _ _ Hop' Hbb8)). }
    clear Qm Hv7 Hv8 Hvc7 Hbb7 Hvc8 Hbb8.
    apply LW.seq_plain in Hx as (t11 & le6 & m6 & t12 & HC & Hx); [ | reflexivity ].
    pose proof (fun c => lv_stmt lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor lvl_safe_gvars sb_safe safe_ids _ c
      (safe_ids_lfun lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor) _ _ _ _ _ _ HC Hok1) as R. destruct (R ltac:(vr)) as (Hok6 & F6). clear R.
    kp1 F6 T0. kp1 F6 L1.
    apply if_inv in Hx as (vc5 & bb5 & _ & _ & Hx).
    destruct bb5; [ | apply skip_inv in Hx as (-> & _ & _); not2 L1 ].
    apply LW.seq_plain in Hx as (t13 & le7 & m7 & t14 & HC7 & Hx); [ | reflexivity ].
    pose proof (fun c => lv_stmt lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor lvl_safe_gvars sb_safe safe_ids _ c
      (safe_ids_lfun lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor) _ _ _ _ _ _ HC7 Hok6) as R. destruct (R ltac:(vr)) as (Hok7 & F7). clear R.
    kp1 F7 T0.
    apply LW.seq_plain in Hx as (t15 & le8 & m8 & t16 & HC8 & Hx); [ | reflexivity ].
    pose proof (fun c => lv_stmt lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor lvl_safe_gvars sb_safe safe_ids _ c
      (safe_ids_lfun lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor) _ _ _ _ _ _ HC8 Hok7) as R. destruct (R ltac:(vr)) as (Hok8 & F8). clear R.
    kp1 F8 T0.
    spm Hx Hok8 F L. kp1 F T0. intros _. exact T0.
  Qed.
End PT.

(* ---- 3. the whole slice: hud, camera, painting, tail ---- *)
Section POST.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis HSafeB_syms : SafeB_syms_ok lp SafeB.
  Hypothesis Hbm_sym : Genv.find_symbol (lp_ge lp) level_update._gMarioStates = Some bm.
  Hypothesis Hbc_sym : Genv.find_symbol (lp_ge lp) mario._gControllers = Some bc.
  Hypothesis Hoc0 : oc0 = Ptrofs.zero.
  Hypothesis Hfloor : os_dma_floor.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Hypothesis Hls : AudioInv.ls_frame_ai lp.
  Notation G := (lp_ge lp).
  Notation MWF := (MWF_real lp bm bc oc0 SafeB).
  Notation OF := (ow_facts bm MWF).
  Notation phiw := (RenderKeep.phiw lp bm).
  Let Hspawn := NoAImpliesNoFlyTwelve.Hspawn lp H12 bm bc oc0 Hbm_sym Hbc_sym Hoc0.
  Hypothesis Huc : LevelKeep.uc_keeps lp bm MWF SafeB.
  (* what the camera statement asks of its start (HoldFrame.HH, by CamPhi.cam_phi) *)
  Variable Q : mem -> Prop.
  Hypothesis Hphi_row : forall a b, cam_step lp a b -> Q a -> phiw a -> phiw b.
  Ltac symb id b H := destruct (LevelKeep.lu_sym lp H12 id ltac:(let E := fresh in intro E; vm_compute in E; discriminate E)) as (b & H).

  Lemma lvl_of : forall m, phiw m -> FfWorld.lvl_w G m.
  Proof. intros m (_ & _ & _ & _ & _ & _ & L). exact L. Qed.
  Lemma cam_mode : forall m m' bp, Genv.find_symbol G LU._sCurrPlayMode = Some bp -> cam_step lp m m' -> OF m -> phiw m ->
    Mem.load Mint16signed m' bp 0 = Mem.load Mint16signed m bp 0.
  Proof.
    intros m m' bp Hbp C Hok Hphi. pose proof (lvl_of m Hphi) as L. pose proof Hphi as (_ & _ & _ & (Nx & _) & _).
    assert (F : CamRows.cam_fp lp m m').
    { refine (CamRows.cam_foot_step lp H12 Hsq Hls Hfloor m m' C (FfWorld.lvl_w_cam _ _ L)
        (proj1 (AudioInv.aud_w_eq G m) (FfWorld.lvl_w_aud _ _ L)) Nx _).
      intros gb b o Hgb Hl. pose proof Hok as (_ & _ & HM). destruct (mwf_real_pgms lp bm bc oc0 SafeB m gb b o HM Hgb Hl) as (-> & _).
      exists level_update._gMarioStates. split; [ vr | exact Hbm_sym ]. }
    exact (CamRows.cam_globals_of lp [LU._sCurrPlayMode] ltac:(vr) m m' F Nx _ bp (or_introl eq_refl) Hbp Mint16signed 0).
  Qed.
  Theorem post_pause : forall m m', (forall m1, fx lp bm LvlSave.NY m m1 -> Q m1) -> level_post_call lp m m' -> OF m -> phiw m -> mode_is lp 0 m -> pause_w lp m'.
  Proof.
    intros m m' HQ (le & t & le' & out & Hx) Hok Hphi M0 bp bw Hbp Hbw.
    symb LU._sTransitionTimer bt Hbt. symb LU._gCurrCreditsEntry bcr Hbcr. symb LU._gCurrDemoInput bd Hbd. symb LU._sDelayedWarpOp bo Hbo.
    specialize (M0 bp Hbp). pose proof (lvl_of m Hphi) as LW0.
    pose proof LevelKeep.lv_plain as Hpl. repeat (apply andb_prop in Hpl as [Hpl ?]).
    rewrite post_eq in Hx.
    apply seq_inv in Hx as [(t1 & le1 & m1 & t2 & Hh & Hx) | (Hh & Hout)];
      [ | exfalso; apply Hout; exact (LevelKeep.plain_normal _ _ _ _ _ _ _ _ _ Hh ltac:(assumption)) ].
    destruct LevelKeep.chk_hud as (Ch1 & Ch2).
    destruct (lv_stmt lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor lvl_safe_gvars sb_safe hud_ids lv_hud Ch1
                (hud_ids_lfun lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor) _ _ _ _ _ _ Hh Hok) as (Hok1 & Hfx1).
    pose proof (lv_stmt_ai lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor lvl_safe_gvars sb_safe hud_ids lv_hud Ch1
                  (hud_ids_lfun lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor)
                  _ _ _ _ _ _ Hh Hok (proj1 (AudioInv.aud_w_eq G _) (FfWorld.lvl_w_aud G _ LW0))) as AI1.
    pose proof (LevelKeep.safe_keeps_phiw lp bm Hbm_sym m m1 Hphi Hfx1 (cl_stmt G lv_hud Ch2 _ _ _ _ _ _ Hh)
                  (phiw_surf_apart lp bm lvl_safe_gvars m Hphi) (proj2 (AudioInv.aud_w_eq G _) AI1)) as Hphi1.
    apply seq_inv in Hx as [(t3 & le2 & m2 & t4 & Hc & Hx) | (Hc & Hout)];
      [ | exfalso; apply Hout; exact (LevelKeep.plain_normal _ _ _ _ _ _ _ _ _ Hc ltac:(assumption)) ].
    assert (Hcs : cam_step lp m1 m2) by exact (ex_intro _ le1 (ex_intro _ t3 (ex_intro _ le2 (ex_intro _ Out_normal Hc)))).
    pose proof (LevelKeep.area_safe_of_w lp SafeB HSafeB_syms m1 (proj1 (proj2 (proj2 (proj2 (proj2 (lvl_of m1 Hphi1))))))) as Hca1.
    pose proof (LevelKeep.cam_mem_ok lp H12 bm bc oc0 SafeB Hbm_sym Hbc_sym Hoc0 Huc m1 m2 Hcs Hok1 Hca1) as Hok2.
    assert (N1 : fx lp bm LvlSave.NY m m1) by (assert (X : OF m1 /\ fx lp bm LvlSave.NY m m1) by (eapply LvlSave.nbs; try eassumption; vr); exact (proj2 X)).
    pose proof (Hphi_row m1 m2 Hcs (HQ m1 N1) Hphi1) as Hphi2.
    apply seq_inv in Hx as [(t5 & le3 & m3 & t6 & Hp & Hx) | (Hp & Hout)];
      [ | exfalso; apply Hout; exact (LevelKeep.plain_normal _ _ _ _ _ _ _ _ _ Hp ltac:(assumption)) ].
    rewrite lv_paint_eq in Hp.
    destruct (LevelKeep.lu_call0 lp H12 bm bc oc0 Hbm_sym Hbc_sym Hoc0 _ _ _ _ _ _ _ _ LevelKeep.dm_paint Hp) as (tp & vp & Hfp).
    destruct (paint_noop G (lu_cenv lp H12) bm (LevelKeep.Hgp lp H12) _ _ _ _
      (LevelKeep.fsafe lp H12 bm bc oc0 SafeB m2 Hok2 Hphi2) Hfp) as (ma & bl & sz & Hal & Hfr).
    assert (Hok3 : OF m3).
    { apply (SaveDoSaveBody.harm_change lp bm bc oc0 SafeB Hspawn m2 m3 Hok2).
      pose proof (Mem.fresh_block_alloc _ _ _ _ _ Hal) as Hfr0.
      assert (U : Mem.unchanged_on (fun b' _ => Mem.valid_block m2 b') m2 m3).
      { eapply Mem.unchanged_on_trans.
        - eapply Mem.alloc_unchanged_on; exact Hal.
        - eapply Mem.free_unchanged_on; [ exact Hfr | ]. intros i _ Hv. exact (Hfr0 Hv). }
      eapply Mem.unchanged_on_implies; [ exact U | ]. intros b' z _ Hv. exact Hv. }
    pose proof (lvl_of m2 Hphi2) as LW2.
    pose proof (fx_alloc_free lp bm nil _ _ _ _ _ _ Hal Hfr) as F3.
    pose proof (LevelKeep.aud_w_fx lp bm Hbm_sym nil m2 m3 (fun id H => match H with end) F3 (FfWorld.lvl_w_aud G m2 LW2)) as AU3.
    pose proof (proj1 (proj2 (proj2 (LevelKeep.lvl_w_safe lp bm Hbm_sym m2 m3 LW2
                  (fx_alloc_free lp bm lvl_safe_gvars _ _ _ _ _ _ Hal Hfr) AU3)))) as Hw3.
    apply (tail_pause lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0 Hfloor bp bw bt bcr bd bo Hbp Hbw Hbt Hbcr Hbd Hbo _ _ _ _ _ _ Hx Hok3 Hw3).
    rewrite (mode_fx lp bm Hbm_sym bp Hbp nil m2 m3 eq_refl F3), (cam_mode m1 m2 bp Hbp Hcs Hok1 Hphi1),
      (mode_fx lp bm Hbm_sym bp Hbp lvl_safe_gvars m m1 ltac:(vr) Hfx1). exact M0.
  Qed.
End POST.

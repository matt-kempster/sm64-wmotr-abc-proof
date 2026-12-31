(* ======================================================================= *)
(* LvlSave.v -- the level phase's second slice and the save buffer.          *)
(*   nb_*        LevelWalk's lv_ walk without its bcopy case: a body that    *)
(*               passes writes no byte of gSaveBuffer                       *)
(*   idw_save    initiate_delayed_warp: gSaveBuffer kept, or (the GAME_OVER  *)
(*               arm, save_file_reload) sCurrPlayMode = CHANGE_LEVEL (4)     *)
(*   tail_save   the same through the play-mode switch                      *)
(*   tail_flag   the pause arm's store into gCameraMovementFlags keeps bit 11 *)
(*   post_save   the slice cut at the camera: HUD off gSaveBuffer, camera,   *)
(*               then off gSaveBuffer or ending.  The camera's row Hcam may *)
(*               ask Q of the camera's start; mem_ok and phiw at the end    *)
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
From SM64.Proofs Require NoAImpliesNoFlyTwelve SaveDoSaveBody.
From SM64.Proofs.WMotRRequiresA Require Import RenderAnim LevelGvars LevelFlank LevelWalk RenderKeep.
From SM64.Proofs.WMotRRequiresA Require LevelWarp LevelKeep AudioInv FfWorld.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 100.

Definition nb_call_ok (gt : list (ident * ident)) (gms ids : list ident)
    (o : option ident) (a : expr) (al : list expr) : bool :=
  untracked gt gms o && (gcall_ok ids a al || tcd_skip_ok a al).
Definition nb_chk (Xs : list ident) (gt : list (ident * ident)) (gms ids : list ident) (f : Clight.function) : bool :=
  match fn_vars f with nil => true | _ => false end
  && lv_params_ok gt gms f
  && lw_chk (lv_set_ok gt gms) (lv_store_ok Xs gt gms) (nb_call_ok gt gms ids) (fn_body f).
Definition nb_stmt_chk (Xs ids : list ident) (s : statement) : bool :=
  lw_chk (lv_set_ok nil nil) (lv_store_ok Xs nil nil) (nb_call_ok nil nil ids) s.
(* the slice's written globals, but gSaveBuffer *)
Definition NX : list ident := filter (fun id => negb (Pos.eqb id SFL._gSaveBuffer)) level_gvars.
(* ... and but gCameraMovementFlags, which clause H reads: only its bit 11 *)
Definition FLG : ident := camera._gCameraMovementFlags.
Definition NY : list ident := filter (fun id => negb (Pos.eqb id FLG)) NX.
Lemma ny_nx : forall id, In id NY -> In id NX.
Proof. unfold NY. generalize NX. intros l id I. apply filter_In in I. exact (proj1 I). Qed.
Lemma flg_ms : FLG <> level_update._gMarioStates.
Proof. apply Pos.eqb_neq. vm_compute. reflexivity. Qed.
Lemma ny_not : forall id, In id NY -> id <> FLG.
Proof. unfold NY. generalize NX. intros l id I. apply filter_In in I as (_ & I). apply negb_true_iff, Pos.eqb_neq in I. exact I. Qed.

Section LVS.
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
  Let Hspawn := NoAImpliesNoFlyTwelve.Hspawn lp H12 bm bc oc0 Hbm_sym Hbc_sym Hoc0.
  Notation LVP := (lv_P lp bm).
  Let LVSET := lv_set lp bm bc oc0 SafeB.

  (* ---- 1. the walk ---- *)
  Section XS.
  Variable Xs : list ident.
  Notation fx := (fx lp bm Xs).
  Notation nfun := (lfun_of lp bm bc oc0 SafeB Xs).
  Lemma nb_call : forall gt gms ids, (forall g, mem_id g ids = true -> nfun g) ->
      forall optid a al le m t le' m' out m0,
      nb_call_ok gt gms ids optid a al = true -> LVP gt gms le ->
      exec_stmt function_entry2 G empty_env le m (Scall optid a al) t le' m' out ->
      OF m /\ fx m0 m -> (OF m' /\ fx m0 m') /\ LVP gt gms le'.
  Proof.
    intros gt gms ids Hids optid a al le m t le' m' out m0 Hok (HP & HG) Hx (Hf & Hfx).
    unfold nb_call_ok in Hok. apply andb_prop in Hok as [Hu Hc].
    apply call_inv in Hx.
    destruct Hx as (tyargs & tyres & cc & vf & vargs & fd & vres & Hcf & Hev & Hel & Hff & _ & Hfc & -> & ->).
    assert (HPo : LVP gt gms (set_opttemp optid vres le)).
    { destruct optid as [ti|]; cbn [set_opttemp]; [ | exact (conj HP HG) ].
      cbn [untracked] in Hu.
      destruct (gt_of gt ti) eqn:Eg; [ discriminate Hu | ]. apply negb_true_iff in Hu.
      split.
      - intros t0 g b o Ht Hle. destruct (peq t0 ti) as [-> | Hne]; [ congruence | ].
        rewrite PTree.gso in Hle by exact Hne. exact (HP _ _ _ _ Ht Hle).
      - intros t0 b o Ht Hle. destruct (peq t0 ti) as [-> | Hne]; [ congruence | ].
        rewrite PTree.gso in Hle by exact Hne. exact (HG _ _ _ Ht Hle). }
    split; [ | exact HPo ].
    apply orb_true_iff in Hc as [Hc | Hc].
    - (* a listed callee *)
      destruct a as [ | | | | fid fty | | | | | | | | | ]; try discriminate Hc.
      destruct fty as [ | | | | | | targs tres tcc | | ]; try discriminate Hc.
      cbn [gcall_ok] in Hc.
      destruct (evar_fun_val _ _ _ _ _ _ _ _ _ Hev (PTree.gempty _ _)) as (lf & Hsy & ->).
      rewrite Genv.find_funct_find_funct_ptr in Hff.
      destruct ((Hids fid Hc) lf fd Hsy Hff _ _ _ _ _ Hfc Hf) as (Hf' & Hfx').
      exact (conj Hf' (fx_trans lp bm Xs _ _ _ Hfx Hfx')).
    - (* trigger_cutscene_dialog(n), n <> 1: no memory change *)
      unfold tcd_skip_ok in Hc.
      destruct a as [ | | | | fid fty | | | | | | | | | ]; try discriminate Hc.
      destruct al as [ | a1 [ | a2 al2 ] ]; [ discriminate Hc | | destruct a1; discriminate Hc ].
      destruct a1 as [ n ty | | | | | | | | | | | | | ]; try discriminate Hc.
      apply andb_prop in Hc as [Hc Hn]. apply andb_prop in Hc as [Hc Hty].
      apply andb_prop in Hc as [Hfe Hfty]. apply Pos.eqb_eq in Hfe. subst fid.
      destruct (type_eq fty (Tfunction (tint :: nil) tint cc_default)) as [-> | _]; [ | discriminate Hfty ].
      destruct (type_eq ty tint) as [-> | _]; [ | discriminate Hty ].
      apply negb_true_iff in Hn.
      destruct (evar_fun_val _ _ _ _ _ _ _ _ _ Hev (PTree.gempty _ _)) as (lf & Hsy & ->).
      rewrite Genv.find_funct_find_funct_ptr in Hff.
      match goal with H : classify_fun _ = _ |- _ => cbn in H; injection H as <- <- <- end.
      inv Hel. match goal with H : eval_exprlist _ _ _ _ [] _ _ |- _ => inv H end.
      match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H end;
        [ | match goal with H : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv H end ].
      match goal with H : sem_cast _ _ _ _ = Some _ |- _ => cbn in H; injection H as <- end.
      rewrite (tcd_noop lp H12 _ _ _ _ _ _ _ Hsy Hff Hfc Hn). exact (conj Hf Hfx).
  Qed.

  Lemma nb_body : forall gt gms ids f,
      nb_chk Xs gt gms ids f = true -> (forall g, mem_id g ids = true -> nfun g) ->
      forall m vargs t m' vres,
        eval_funcall function_entry2 G m (Internal f) vargs t m' vres ->
        OF m -> OF m' /\ fx m m'.
  Proof.
    intros gt gms ids f Hchk Hids m vargs t m' vres Hevf Hf.
    unfold nb_chk in Hchk.
    apply andb_prop in Hchk as [Hchk Hw]. apply andb_prop in Hchk as [Hv Hpar].
    assert (Hvars : fn_vars f = nil) by (destruct (fn_vars f); [ reflexivity | discriminate Hv ]).
    refine (lw_body_frame G (fun mm => OF mm /\ fx m mm) f (LVP gt gms) (lv_set_ok gt gms)
              (lv_store_ok Xs gt gms) (nb_call_ok gt gms ids) Hvars Hw _ _ _ m vargs t m' vres Hevf _
              (conj Hf (fx_refl lp bm Xs m))).
    - intros id a le mm v Hok HP (Hq & _) Hev. exact (LVSET gt gms id a le mm v Hok HP Hq Hev).
    - intros lv rhs le mm t0 le' mm' out Hok HP Hx Hq.
      exact (lv_store lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Xs gt gms lv rhs le mm t0 le' mm' out m Hok HP Hx Hq).
    - intros optid a al le mm t0 le' mm' out Hok HP Hx Hq.
      exact (nb_call gt gms ids Hids optid a al le mm t0 le' mm' out m Hok HP Hx Hq).
    - intros le1 Hb. split.
      + intros t0 g b o Ht Hle.
        assert (Ht' : gt_of gt t0 <> None) by (rewrite Ht; discriminate).
        rewrite (bind_notin _ _ _ _ _ Hb (lv_params_notin gt gms f t0 Hpar (or_introl Ht'))) in Hle.
        apply MtxfBody.create_undef_temps_get in Hle. discriminate Hle.
      + intros t0 b o Ht Hle.
        rewrite (bind_notin _ _ _ _ _ Hb (lv_params_notin gt gms f t0 Hpar (or_intror Ht))) in Hle.
        apply MtxfBody.create_undef_temps_get in Hle. discriminate Hle.
  Qed.

  Lemma nb_stmt : forall ids s, nb_stmt_chk Xs ids s = true ->
      (forall g, mem_id g ids = true -> nfun g) ->
      forall le m t le' m' out,
        exec_stmt function_entry2 G empty_env le m s t le' m' out ->
        OF m -> OF m' /\ fx m m'.
  Proof.
    intros ids s Hchk Hids le m t le' m' out Hx Hf.
    refine (proj1 (lw_walk G empty_env (fun mm => OF mm /\ fx m mm) (LVP nil nil)
              (lv_set_ok nil nil) (lv_store_ok Xs nil nil) (nb_call_ok nil nil ids) _ _ _
              empty_env le m s t le' m' out Hx eq_refl Hchk (lv_P_nil lp bm le) (conj Hf (fx_refl lp bm Xs m)))).
    - intros id a le0 mm v Hok HP (Hq & _) Hev. exact (LVSET nil nil id a le0 mm v Hok HP Hq Hev).
    - intros lv rhs le0 mm t0 le1 mm' out0 Hok HP Hx0 Hq.
      exact (lv_store lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Xs nil nil lv rhs le0 mm t0 le1 mm' out0 m Hok HP Hx0 Hq).
    - intros optid a al le0 mm t0 le1 mm' out0 Hok HP Hx0 Hq.
      exact (nb_call nil nil ids Hids optid a al le0 mm t0 le1 mm' out0 m Hok HP Hx0 Hq).
  Qed.

  Lemma nfun_body : forall (q : Clight.program) g f, linkorder q lp ->
      (prog_defmap q) ! g = Some (Gfun (Internal f)) ->
      (forall m vargs t m' vres, eval_funcall function_entry2 G m (Internal f) vargs t m' vres ->
         OF m -> OF m' /\ fx m m') -> nfun g.
  Proof.
    intros q g f LO Hdm Hb b fd Hs Hfp.
    destruct (linkorder_resolves_funct lp _ g f LO Hdm) as (b' & Hs' & Hf').
    unfold lp_ge in Hs, Hfp; rewrite Hs in Hs'; injection Hs' as <-.
    rewrite Genv.find_funct_find_funct_ptr in Hf'; rewrite Hfp in Hf'. injection Hf' as ->. exact Hb.
  Qed.
  End XS.

  (* ---- 2. the callees, off gSaveBuffer ---- *)
  Notation nf := (lfun_of lp bm bc oc0 SafeB NY).
  Let LOx := linked12_LO_audio_external lp H12.
  Let LOs := linked12_LO_sound_init lp H12.
  Let LOi := linked12_LO_ingame_menu lp H12.
  Let LOf := linked12_LO_save lp H12.
  Let LOa := linked12_LO_area lp H12.
  Let LOl := linked12_LO_lvl lp H12.
  Ltac ids_n :=
    let g := fresh "g" in let Hg := fresh "Hg" in
    intros g Hg; cbn [mem_id existsb] in Hg;
    repeat (apply orb_true_iff in Hg as [Hg | Hg];
            [ apply Pos.eqb_eq in Hg; subst g; assumption | ]);
    discriminate Hg.
  Ltac nb q LO f gt gms ids :=
    refine (nfun_body NY q _ f LO _ _); [ vm_compute; reflexivity | apply (nb_body NY gt gms ids f); [ vm_compute; reflexivity | ids_n ] ].
  Lemma n_play_sound : nf AX._play_sound.
  Proof. nb AX.prog LOx AX.f_play_sound NOGT NOID NOID. Qed.
  Lemma n_set_audio_muted : nf AX._set_audio_muted.
  Proof. nb AX.prog LOx AX.f_set_audio_muted NOGT NOID NOID. Qed.
  Lemma n_fade_pct : nf AX._seq_player_fade_to_percentage_of_volume.
  Proof. nb AX.prog LOx AX.f_seq_player_fade_to_percentage_of_volume gt_sp NOID NOID. Qed.
  Lemma n_fade_normal : nf AX._seq_player_fade_to_normal_volume.
  Proof. nb AX.prog LOx AX.f_seq_player_fade_to_normal_volume gt_sp NOID NOID. Qed.
  Lemma n_fade_target : nf AX._seq_player_fade_to_target_volume.
  Proof. nb AX.prog LOx AX.f_seq_player_fade_to_target_volume gt_sp NOID NOID. Qed.
  Lemma n_banks_enable : nf AX._sound_banks_enable.
  Proof. nb AX.prog LOx AX.f_sound_banks_enable NOGT NOID NOID. Qed.
  Lemma n_banks_disable : nf AX._sound_banks_disable.
  Proof. nb AX.prog LOx AX.f_sound_banks_disable NOGT NOID NOID. Qed.
  Lemma n_bbmf : nf AX._begin_background_music_fade.
  Proof. pose proof n_fade_normal. pose proof n_fade_target. nb AX.prog LOx AX.f_begin_background_music_fade NOGT NOID [AX._seq_player_fade_to_normal_volume; AX._seq_player_fade_to_target_volume]. Qed.
  Lemma n_lower_volume : nf AX._seq_player_lower_volume.
  Proof. pose proof n_bbmf. pose proof n_fade_pct. nb AX.prog LOx AX.f_seq_player_lower_volume NOGT NOID [AX._begin_background_music_fade; AX._seq_player_fade_to_percentage_of_volume]. Qed.
  Lemma n_lower_bgn : nf SI._lower_background_noise.
  Proof. pose proof n_lower_volume. pose proof n_set_audio_muted. nb SI.prog LOs SI.f_lower_background_noise NOGT NOID [AX._seq_player_lower_volume; AX._set_audio_muted]. Qed.
  Lemma n_get_dialog_id : nf IML._get_dialog_id.
  Proof. nb IML.prog LOi IML.f_get_dialog_id NOGT NOID NOID. Qed.
  Lemma n_lst : nf LU._level_set_transition.
  Proof. nb LU.prog LOl LU.f_level_set_transition NOGT NOID NOID. Qed.
  Lemma n_pressed_pause : nf LU._pressed_pause.
  Proof. pose proof n_get_dialog_id. nb LU.prog LOl LU.f_pressed_pause NOGT NOID [IML._get_dialog_id]. Qed.
  Lemma n_rdrs : nf IML._reset_dialog_render_state.
  Proof. pose proof n_lst. nb IML.prog LOi IML.f_reset_dialog_render_state NOGT NOID [LU._level_set_transition]. Qed.
  Lemma n_cisswc : nf SFL._check_if_should_set_warp_checkpoint.
  Proof. nb SFL.prog LOf SFL.f_check_if_should_set_warp_checkpoint NOGT NOID NOID. Qed.
  Lemma n_agwn : nf ARL._area_get_warp_node.
  Proof. nb ARL.prog LOa ARL.f_area_get_warp_node NOGT NOID NOID. Qed.
  Lemma n_spm : nf LU._set_play_mode.
  Proof. nb LU.prog LOl LU.f_set_play_mode NOGT NOID NOID. Qed.
  Lemma n_ws : nf LU._warp_special.
  Proof. nb LU.prog LOl LU.f_warp_special NOGT NOID NOID. Qed.
  Lemma n_iw : nf LU._initiate_warp.
  Proof. nb LU.prog LOl LU.f_initiate_warp NOGT NOID NOID. Qed.
  Lemma n_hud : nf LU._update_hud_values.
  Proof. pose proof n_play_sound. nb LU.prog LOl LU.f_update_hud_values NOGT hud_gms [AX._play_sound]. Qed.
  (* what the slice calls, save_file_reload and initiate_delayed_warp apart *)
  Definition n_ids : list ident :=
    [LU._update_hud_values; IML._reset_dialog_render_state; LU._warp_special; AX._sound_banks_enable; AX._sound_banks_disable;
     LU._initiate_warp; ARL._area_get_warp_node; SFL._check_if_should_set_warp_checkpoint; LU._level_set_transition;
     LU._set_play_mode; LU._pressed_pause; SI._lower_background_noise].
  Lemma n_ids_ok : forall g, mem_id g n_ids = true -> nf g.
  Proof.
    pose proof n_hud. pose proof n_rdrs. pose proof n_ws. pose proof n_banks_enable. pose proof n_banks_disable. pose proof n_iw.
    pose proof n_agwn. pose proof n_cisswc. pose proof n_lst. pose proof n_spm. pose proof n_pressed_pause. pose proof n_lower_bgn. ids_n.
  Qed.
  Lemma nbs : forall s le m t le' m' out, exec_stmt function_entry2 G empty_env le m s t le' m' out ->
    nb_stmt_chk NY n_ids s = true -> OF m -> OF m' /\ fx lp bm NY m m'.
  Proof. intros s le m t le' m' out X C. exact (nb_stmt NY n_ids s C n_ids_ok le m t le' m' out X). Qed.
  (* the listed globals, and gCameraMovementFlags with its bit 11 kept *)
  Definition fbit (m m' : mem) : Prop := forall bf, Genv.find_symbol G FLG = Some bf ->
    forall f, Mem.load Mint16signed m bf 0 = Some (Vint f) ->
    exists f', Mem.load Mint16signed m' bf 0 = Some (Vint f') /\ Int.testbit f' 11 = Int.testbit f 11.
  Definition fxf (m m' : mem) : Prop := fx lp bm NX m m' /\ fbit m m'.
  Lemma fxf_trans : forall a b c, fxf a b -> fxf b c -> fxf a c.
  Proof.
    intros a b c (F1 & B1) (F2 & B2). split; [ exact (fx_trans lp bm NX _ _ _ F1 F2) | ]. intros bf S f L.
    destruct (B1 bf S f L) as (f1 & L1 & E1). destruct (B2 bf S f1 L1) as (f2 & L2 & E2). exists f2. rewrite E2. exact (conj L2 E1).
  Qed.
  Lemma ny_fxf : forall a b, fx lp bm NY a b -> fxf a b.
  Proof.
    intros a b F. split.
    - destruct F as (U & P & N). split; [ | exact (conj P N) ]. eapply Mem.unchanged_on_implies; [ exact U | ].
      intros b0 z W _ X. apply W. destruct X as [(id & I & S) | X]; [ left | right; exact X ].
      exists id. split; [ exact (ny_nx id I) | exact S ].
    - intros bf S f L. exists f. split; [ | reflexivity ]. rewrite <- L. apply (fx_load lp bm NY a b _ bf 0 F).
      intros i _ [(id & I & S') | (E & _)].
      + rewrite (Genv.genv_vars_inj G _ _ S' S) in I.
        exact (ny_not _ I eq_refl).
      + subst bf. exact (flg_ms (Genv.genv_vars_inj G _ _ S Hbm_sym)).
  Qed.

  Lemma sbs : forall s le m t le' m' out, exec_stmt function_entry2 G empty_env le m s t le' m' out ->
    lv_stmt_chk lvl_safe_gvars safe_ids s = true -> OF m -> OF m' /\ fx lp bm lvl_safe_gvars m m'.
  Proof.
    intros s le m t le' m' out X C. exact (lv_stmt lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor lvl_safe_gvars sb_safe safe_ids s C
      (safe_ids_lfun lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor) le m t le' m' out X).
  Qed.

  (* ---- 3. initiate_delayed_warp and the tail ---- *)
  Variable bp : block.
  Hypothesis Hbp : Genv.find_symbol G LU._sCurrPlayMode = Some bp.
  Definition ending (m : mem) : Prop := Mem.load Mint16signed m bp 0 = Some (Vint (Int.repr 4)).
  Ltac vr := vm_compute; reflexivity.
  Lemma idw_save : forall m t m' vres, eval_funcall function_entry2 G m (Internal LU.f_initiate_delayed_warp) nil t m' vres ->
    OF m -> OF m' /\ (fx lp bm NY m m' \/ ending m').
  Proof.
    intros m t m' vres Hf Hok.
    destruct (entry0 G LU.f_initiate_delayed_warp m t m' vres eq_refl eq_refl Hf) as (le & out & Hx).
    cbn [LU.f_initiate_delayed_warp fn_body] in Hx.
    apply LevelWarp.seq_plain in Hx as (t1 & le1 & m1 & t2 & HA & Hx); [ | reflexivity ].
    destruct (nbs _ _ _ _ _ _ _ HA ltac:(vr) Hok) as (Hok1 & F1).
    apply if_inv in Hx as (v3 & b3 & _ & _ & Hx). destruct b3.
    2: { apply skip_inv in Hx as (-> & _ & _). exact (conj Hok1 (or_introl F1)). }
    apply LevelWarp.seq_plain in Hx as (t3 & le2 & m2 & t4 & HR & Hx); [ | reflexivity ].
    destruct (nbs _ _ _ _ _ _ _ HR ltac:(vr) Hok1) as (Hok2 & F2). pose proof (fx_trans lp bm NY _ _ _ F1 F2) as F12.
    assert (E : forall s le0 t0 le0' o, exec_stmt function_entry2 G empty_env le0 m2 s t0 le0' m' o -> nb_stmt_chk NY n_ids s = true ->
      OF m' /\ (fx lp bm NY m m' \/ ending m')).
    { intros s le0 t0 le0' o X C. destruct (nbs s _ _ _ _ _ _ X C Hok2) as (Ok' & F'). exact (conj Ok' (or_introl (fx_trans lp bm NY _ _ _ F12 F'))). }
    apply LevelWarp.seq_plain in Hx as (t5 & le3 & m3 & t6 & HD & Hx); [ | reflexivity ].
    destruct (sets_only_mem _ _ _ _ _ _ _ _ _ HD eq_refl) as (-> & _).
    apply if_inv in Hx as (v2 & b2 & _ & _ & Hx). destruct b2; [ exact (E _ _ _ _ _ Hx ltac:(vr)) | ].
    apply LevelWarp.seq_plain in Hx as (t7 & le4 & m4 & t8 & HS & Hx); [ | reflexivity ].
    destruct (sets_only_mem _ _ _ _ _ _ _ _ _ HS eq_refl) as (-> & _).
    apply if_inv in Hx as (vc & bb & _ & _ & Hx). destruct bb; [ exact (E _ _ _ _ _ Hx ltac:(vr)) | ].
    apply LevelWarp.seq_plain in Hx as (t9 & le5 & m5 & t10 & HS1 & Hx); [ | reflexivity ].
    destruct (sets_only_mem _ _ _ _ _ _ _ _ _ HS1 eq_refl) as (-> & _).
    apply LevelWarp.switch_inv in Hx as (v & n & out1 & _ & _ & Hx).
    unfold select_switch in Hx. cbn [select_switch_case] in Hx.
    destruct (zeq 20 n) as [_ | _].
    { (* GAME_OVER: save_file_reload(); warp_special(-3) *)
      cbv beta iota in Hx. cbn [seq_of_labeled_statement] in Hx.
      apply LevelWarp.seq_brk in Hx as (o1 & Hx); [ | reflexivity ].
      apply LevelWarp.seq_plain in Hx as (t11 & le6 & m6 & t12 & HC & Hx); [ | reflexivity ].
      destruct (sbs _ _ _ _ _ _ _ HC ltac:(vr) Hok2) as (Hok6 & _).
      apply LevelWarp.seq_last_brk in Hx as (t13 & le7 & Hx); [ | reflexivity ].
      destruct (LevelWarp.ws_step lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor bp Hbp _ _ _ _ _ _ _ _ _ _ Hx Hok6) as (Hok7 & _ & Hm7).
      exact (conj Hok7 (or_intror Hm7)). }
    cbv beta iota in Hx. cbn [select_switch_default] in Hx.
    destruct (zeq 21 n) as [_ | _]; [ exact (E _ _ _ _ _ Hx ltac:(vr)) | ].
    destruct (zeq 22 n) as [_ | _]; [ exact (E _ _ _ _ _ Hx ltac:(vr)) | ].
    destruct (zeq 23 n) as [_ | _]; [ exact (E _ _ _ _ _ Hx ltac:(vr)) | ].
    destruct (zeq 24 n) as [_ | _]; [ exact (E _ _ _ _ _ Hx ltac:(vr)) | ].
    exact (E _ _ _ _ _ Hx ltac:(vr)).
  Qed.
  (* the play-mode switch: its pause arm turns CAM_MOVE_PAUSE_SCREEN on *)
  Lemma pause_store : forall le m t le' m' out, exec_stmt function_entry2 G empty_env le m
      (Ssequence (Sset LU._t'9 (Evar LU._gCameraMovementFlags tshort)) (Sassign (Evar LU._gCameraMovementFlags tshort)
         (Ebinop Oor (Etempvar LU._t'9 tshort) (Econst_int (Int.repr 32768) tint) tint))) t le' m' out ->
    OF m -> OF m' /\ fxf m m'.
  Proof.
    intros le m t le' m' out Hx Hok.
    pose proof (fun C => nb_stmt NX NOID _ C ltac:(intros g Hg; discriminate Hg) _ _ _ _ _ _ Hx Hok) as Q. destruct (Q ltac:(vr)) as (Hok' & F). clear Q.
    split; [ exact Hok' | ]. split; [ exact F | ]. intros bf Sf f L.
    apply LevelWarp.seq_plain in Hx as (t1 & le1 & m1 & t2 & HS & Hx); [ | reflexivity ].
    apply set_inv in HS as (v & Hv & -> & -> & _). eapply ev_gvar in Hv; [ | apply PTree.gempty | reflexivity ].
    destruct Hv as (b & Hs & Hv). change LU._gCameraMovementFlags with FLG in Hs. rewrite Sf in Hs. injection Hs as <-.
    cbn [Mem.loadv] in Hv. change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hv. rewrite L in Hv. injection Hv as <-.
    apply assign_inv in Hx as (b & o & bf0 & v2 & v & Hl & Hr & Hc & Ha & _ & _).
    inv Hl; [ match goal with H : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in H; discriminate H end | ].
    match goal with H : _ = Some ?x |- _ => tryif constr_eq x bf then fail else (assert (x = bf) as -> by (change LU._gCameraMovementFlags with FLG in H; change (globalenv lp) with G in H; congruence)) end.
    apply ev_binop in Hr as (x1 & x2 & E1 & E2 & Hr). apply ev_temp in E1. apply ev_const in E2. rewrite PTree.gss in E1. injection E1 as <-. subst x2. cbn [typeof] in Hr.
    cbn in Hr. injection Hr as <-.
    cbn in Hc. injection Hc as <-.
    inv Ha; try match goal with H : access_mode _ = By_copy |- _ => discriminate H end.
    match goal with H : access_mode _ = By_value _ |- _ => cbn in H; injection H as <- end.
    match goal with H : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in H; change (Ptrofs.unsigned Ptrofs.zero) with 0 in H; apply Mem.load_store_same in H; rewrite H end.
    cbn [Val.load_result]. eexists. split; [ reflexivity | ].
    rewrite !Int.bits_sign_ext by (vm_compute; repeat split; congruence). change (if zlt 11 16 then 11 else 16 - 1) with 11.
    rewrite Int.bits_or by (vm_compute; split; congruence). change (Int.testbit (Int.repr 32768) 11) with false. apply orb_false_r.
  Qed.
  Definition lv_mode : statement := sq1 (sq2 lv_tail).
  Lemma tail_flag : forall le m t le' m' out, exec_stmt function_entry2 G empty_env le m lv_mode t le' m' out ->
    OF m -> fxf m m'.
  Proof.
    intros le m t le' m' out Hx Hok.
    assert (E : forall s le0 t0 le0' o, exec_stmt function_entry2 G empty_env le0 m s t0 le0' m' o -> nb_stmt_chk NY n_ids s = true -> fxf m m').
    { intros s le0 t0 le0' o X C. destruct (nbs s _ _ _ _ _ _ X C Hok) as (_ & F'). exact (ny_fxf _ _ F'). }
    cbv [lv_mode lv_tail lv_post lv_r1 PMN sq1 sq2 fn_body LU.f_play_mode_normal] in Hx.
    do 3 (apply LevelWarp.seq_plain in Hx as (? & ? & ? & ? & HD & Hx); [ | reflexivity ];
      destruct (sets_only_mem _ _ _ _ _ _ _ _ _ HD eq_refl) as (-> & _); clear HD;
      apply if_inv in Hx as (? & ? & _ & _ & Hx);
      match type of Hx with exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ => destruct b end;
      [ first [ exact (E _ _ _ _ _ Hx ltac:(vr)) | idtac ] | first [ exact (E _ _ _ _ _ Hx ltac:(vr)) | idtac ] ]).
    apply LevelWarp.seq_plain in Hx as (? & ? & m1 & ? & HP & Hx); [ | reflexivity ].
    destruct (nbs _ _ _ _ _ _ _ HP ltac:(vr) Hok) as (Hok1 & F1). apply (fxf_trans _ _ _ (ny_fxf _ _ F1)).
    apply if_inv in Hx as (? & bb & _ & _ & Hx). destruct bb.
    2: { destruct (nbs _ _ _ _ _ _ _ Hx ltac:(vr) Hok1) as (_ & F2). exact (ny_fxf _ _ F2). }
    apply LevelWarp.seq_plain in Hx as (? & ? & m2 & ? & HL & Hx); [ | reflexivity ].
    destruct (nbs _ _ _ _ _ _ _ HL ltac:(vr) Hok1) as (Hok2 & F2). apply (fxf_trans _ _ _ (ny_fxf _ _ F2)).
    apply LevelWarp.seq_plain in Hx as (? & ? & m3 & ? & HS & Hx); [ | reflexivity ].
    destruct (pause_store _ _ _ _ _ _ HS Hok2) as (Hok3 & F3). apply (fxf_trans _ _ _ F3).
    destruct (nbs _ _ _ _ _ _ _ Hx ltac:(vr) Hok3) as (_ & F4). exact (ny_fxf _ _ F4).
  Qed.
  Lemma tail_save : forall le m t le' m' out, exec_stmt function_entry2 G empty_env le m lv_tail t le' m' out ->
    OF m -> fxf m m' \/ ending m'.
  Proof.
    intros le m t le' m' out Hx Hok.
    cbv [lv_tail lv_post lv_r1 PMN sq1 sq2 fn_body LU.f_play_mode_normal] in Hx.
    apply LevelWarp.seq_plain in Hx as (t1 & le1 & m1 & t2 & HI & Hx); [ | reflexivity ].
    destruct (LevelKeep.lu_call0 lp H12 bm bc oc0 Hbm_sym Hbc_sym Hoc0 _ _ _ _ _ _ _ _ (LevelWarp.dm_idw) HI) as (t' & vres & Hf).
    destruct (idw_save _ _ _ _ Hf Hok) as (Hok1 & [F1 | Em]).
    { left. apply (fxf_trans _ _ _ (ny_fxf _ _ F1)).
      apply LevelWarp.seq_plain in Hx as (t3 & le2 & m2 & t4 & Hx & HR); [ | reflexivity ]. apply ret_inv in HR as (-> & _).
      exact (tail_flag _ _ _ _ _ _ Hx Hok1). }
    right. unfold ending in Em.
    apply LevelWarp.seq_plain in Hx as (t3 & le2 & m2 & t4 & Hx & HR); [ | reflexivity ].
    apply ret_inv in HR as (-> & _).
    apply LevelWarp.seq_plain in Hx as (t5 & le3 & m3 & t6 & HS & Hx); [ | reflexivity ].
    apply set_inv in HS as (v6 & Hv6 & -> & -> & _).
    eapply ev_gvar in Hv6; [ | apply PTree.gempty | reflexivity ]. destruct Hv6 as (b & Hs & Hv6). rewrite Hbp in Hs. injection Hs as <-.
    cbn [Mem.loadv] in Hv6. change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hv6. rewrite Em in Hv6. injection Hv6 as <-.
    apply if_inv in Hx as (vc6 & bb6 & Hvc6 & Hbb6 & Hx).
    destruct bb6; [ exfalso; repeat LevelWarp.g1 | ]. apply skip_inv in Hx as (-> & _ & _). exact Em.
  Qed.

  (* ---- 4. the slice ---- *)
  Theorem post_save : forall (Q : mem -> Prop) m m',
    LevelKeep.uc_keeps lp bm MWF SafeB ->
    (forall a b, cam_step lp a b -> Q a -> phiw lp bm a -> phiw lp bm b) ->
    (forall m1, fx lp bm NY m m1 -> fx lp bm lvl_safe_gvars m m1 -> Q m1) -> level_post_call lp m m' ->
    mem_ok_lp bm MWF m -> phiw lp bm m ->
    exists m1 m2, fx lp bm lvl_safe_gvars m m1 /\ Q m1 /\ OF m1 /\ phiw lp bm m1 /\ cam_step lp m1 m2
      /\ OF m2 /\ phiw lp bm m2 /\ (fxf m2 m' \/ ending m') /\ fx lp bm level_gvars m2 m' /\ OF m' /\ phiw lp bm m'.
  Proof.
    intros Q m m' UC Hcam HQ (le & t & le' & out & Hx) Hok Hphi.
    pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hphi)))))) as LW0.
    pose proof LevelKeep.lv_plain as Hpl. repeat (apply andb_prop in Hpl as [Hpl ?]).
    rewrite post_eq in Hx.
    apply seq_inv in Hx as [(t1 & le1 & m1 & t2 & Hh & Hx) | (Hh & Hout)];
      [ | exfalso; apply Hout; exact (LevelKeep.plain_normal _ _ _ _ _ _ _ _ _ Hh ltac:(assumption)) ].
    destruct LevelKeep.chk_hud as (Ch1 & Ch2).
    destruct (lv_stmt lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor lvl_safe_gvars sb_safe hud_ids lv_hud Ch1
                (hud_ids_lfun lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor)
                _ _ _ _ _ _ Hh Hok) as (Hok1 & Hfx1).
    destruct (nbs _ _ _ _ _ _ _ Hh ltac:(vr) Hok) as (_ & N1).
    pose proof (lv_stmt_ai lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor lvl_safe_gvars sb_safe hud_ids lv_hud Ch1
                  (hud_ids_lfun lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor)
                  _ _ _ _ _ _ Hh Hok (proj1 (AudioInv.aud_w_eq G _) (FfWorld.lvl_w_aud G _ LW0))) as AI1.
    pose proof (LevelKeep.safe_keeps_phiw lp bm Hbm_sym m m1 Hphi Hfx1 (cl_stmt G lv_hud Ch2 _ _ _ _ _ _ Hh)
                  (phiw_surf_apart lp bm lvl_safe_gvars m Hphi) (proj2 (AudioInv.aud_w_eq G _) AI1)) as Hphi1.
    apply seq_inv in Hx as [(t3 & le2 & m2 & t4 & Hc & Hx) | (Hc & Hout)];
      [ | exfalso; apply Hout; exact (LevelKeep.plain_normal _ _ _ _ _ _ _ _ _ Hc ltac:(assumption)) ].
    assert (Hcs : cam_step lp m1 m2)
      by exact (ex_intro _ le1 (ex_intro _ t3 (ex_intro _ le2 (ex_intro _ Out_normal Hc)))).
    pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hphi1)))))) as LW1.
    pose proof (LevelKeep.area_safe_of_w lp SafeB HSafeB_syms m1 (proj1 (proj2 (proj2 (proj2 (proj2 LW1)))))) as Hca1.
    pose proof (LevelKeep.cam_mem_ok lp H12 bm bc oc0 SafeB Hbm_sym Hbc_sym Hoc0 UC m1 m2 Hcs Hok1 Hca1) as Hok2.
    pose proof (HQ m1 N1 Hfx1) as Hq1. pose proof (Hcam m1 m2 Hcs Hq1 Hphi1) as Hphi2.
    exists m1, m2. do 7 (split; [ assumption | ]).
    apply seq_inv in Hx as [(t5 & le3 & m3 & t6 & Hp & Hx) | (Hp & Hout)];
      [ | exfalso; apply Hout; exact (LevelKeep.plain_normal _ _ _ _ _ _ _ _ _ Hp ltac:(assumption)) ].
    pose proof (cl_stmt G lv_paint LevelKeep.chk_paint _ _ _ _ _ _ Hp) as Hcl3.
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
    split.
    { destruct (tail_save _ _ _ _ _ _ Hx Hok3) as [F | Em]; [ left | right; exact Em ].
      exact (fxf_trans _ _ _ (ny_fxf _ _ (fx_alloc_free lp bm NY _ _ _ _ _ _ Hal Hfr)) F). }
    (* mem_ok and phiw through the tail *)
    destruct LevelKeep.chk_tail as (T1 & T2).
    destruct (lv_stmt lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor level_gvars sb_all lvl_calls lv_tail T1
                (lvl_calls_lfun lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor)
                _ _ _ _ _ _ Hx Hok3) as (Hok' & Hfx').
    pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hphi2)))))) as LW2.
    assert (AU3 : FfWorld.aud_w G m3)
      by exact (LevelKeep.aud_w_fx lp bm Hbm_sym nil m2 m3 (fun id H => match H with end)
                  (fx_alloc_free lp bm nil _ _ _ _ _ _ Hal Hfr) (FfWorld.lvl_w_aud G m2 LW2)).
    pose proof (lv_stmt_ai lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor level_gvars sb_all lvl_calls lv_tail T1
                  (lvl_calls_lfun lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor)
                  _ _ _ _ _ _ Hx Hok3 (proj1 (AudioInv.aud_w_eq G _) AU3)) as AI'.
    pose proof (cl_stmt G lv_tail T2 _ _ _ _ _ _ Hx) as Hcl'.
    pose proof (fx_trans lp bm level_gvars _ _ _ (fx_alloc_free lp bm level_gvars _ _ _ _ _ _ Hal Hfr) Hfx') as Hfx4.
    pose proof (proj1 (proj2 (proj2 (LevelKeep.lvl_w_safe lp bm Hbm_sym m2 m3 LW2
                  (fx_alloc_free lp bm lvl_safe_gvars _ _ _ _ _ _ Hal Hfr) AU3)))) as Hw3.
    destruct (LevelKeep.lu_sym lp H12 LU._sWarpDest ltac:(let E := fresh in intro E; vm_compute in E; discriminate E)) as (bw & Hbw).
    destruct (LevelKeep.lu_sym lp H12 LU._sTransitionTimer ltac:(let E := fresh in intro E; vm_compute in E; discriminate E)) as (bt & Hbt).
    destruct (LevelKeep.lu_sym lp H12 LU._gCurrCreditsEntry ltac:(let E := fresh in intro E; vm_compute in E; discriminate E)) as (bcr & Hbcr).
    destruct (LevelKeep.lu_sym lp H12 LU._gCurrDemoInput ltac:(let E := fresh in intro E; vm_compute in E; discriminate E)) as (bd & Hbd).
    destruct (LevelKeep.lu_sym lp H12 LU._sDelayedWarpOp ltac:(let E := fresh in intro E; vm_compute in E; discriminate E)) as (bo & Hbo).
    pose proof (LevelWarp.tail_warp_w lp H12 bm bc oc0 SafeB HSafeB_syms Hspawn Hfloor Hbm_sym
                  bp bw bt bcr bd bo Hbp Hbw Hbt Hbcr Hbd Hbo _ _ _ _ _ _ Hx Hok3 Hw3 Hfx') as Hwend.
    split; [ exact Hfx4 | split; [ exact Hok' | ] ].
    refine (LevelKeep.lvl_keeps_gen lp bm Hbm_sym level_gvars LevelKeep.level_gvars_flank ltac:(vr) m2 m' Hphi2 Hfx4
              (cl_trans G _ _ _ Hcl3 Hcl') (phiw_surf_apart lp bm level_gvars m2 Hphi2) _).
    exact (LevelKeep.lvl_w_tail lp bm Hbm_sym m2 m' LW2 Hfx4 Hwend (proj2 (AudioInv.aud_w_eq G _) AI')).
  Qed.
End LVS.

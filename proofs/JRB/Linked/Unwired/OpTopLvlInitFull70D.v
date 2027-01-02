(* OpTopLvlInitFull70D.v -- Protected-block framing, 13 audio/menu/timer/  *)
(* checkpoint closures, warp/transition/set_play_mode closures, and FULL   *)
(* `play_mode_paused` closure for Stub #9 (`<= 400L`).                     *)
From Coq Require Import Bool ZArith List Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Integers Floats Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario object_list_processor save_file surface_collision area
  level_update game_init debug audio_external sound_init ingame_menu.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpTopInit70 OpTopROTables70
  OpTopMarioGeoInputsA OpTopMarioGeoInputsB OpTopSave40NoBlk70
  OpTopLvlInitFull70A OpTopLvlInitFull70B OpTopLvlInitFull70C
  OpUnified0xAInvariant OpTopActionClosureRawA OpSaveFileRestA.
Local Open Scope Z_scope.
Local Opaque level_update.prog area.prog audio_external.prog sound_init.prog
  ingame_menu.prog save_file.prog prog_comp_env.
Module LU := level_update. Module AR := area. Module AE := audio_external.
Module SI := sound_init. Module IM := ingame_menu. Module SF := save_file.

(* 1. Protected Blocks & `Mem.unchanged_on` Lifting to `LvlUpdFullInv` *)
Definition lu_protected_syms : list ident :=
  [LU._sCurrPlayMode; LU._gCurrDemoInput; LU._gCurrentArea; LU._sWarpDest;
   LU._sTransitionUpdate; LU._sTransitionTimer; LU._gPlayerSpawnInfos;
   debug._gDebugLevelSelect; LU._gCurrCreditsEntry; LU._gMenuOptSelectIndex;
   game_init._gShowDebugText; LU._sDelayedWarpOp; SF._gSaveBuffer; mario._gControllers;
   AR._gCurrSaveFileNum; AR._gCurrCourseNum; AR._gCurrLevelNum; AR._gCurrAreaIndex;
   surface_collision._gCheckingSurfaceCollisionsForCamera;
   object_list_processor._gMarioStates; object_list_processor._gObjectPool].
Definition lu_prot_W (lg : LvlUpdExtBlocks) (b_save b_ctrl b_sfn b_crs b_lvl b_area b_camcoll b_bm b_pool : block) (b : block) (_ : Z) : Prop :=
  In b [lb_mode lg; lb_demo lg; lb_curarea lg; lb_wdest lg; lb_tupd lg; lb_ttmr lg;
        lb_spawn0 lg; lb_dbgsel lg; lb_cred lg; lb_menu lg; lb_dbgtxt lg; lb_dwop lg;
        b_save; b_ctrl; b_sfn; b_crs; b_lvl; b_area; b_camcoll; b_bm; b_pool].
Record LvlUpdFullBlocks : Type := mkLUFB {
  fb_lg : LvlUpdExtBlocks; fb_save : block; fb_ctrl : block; fb_sfn : block;
  fb_crs : block; fb_lvl : block; fb_area : block; fb_camcoll : block;
  fb_bm : block; fb_pool : block
}.
Definition LvlUpdFullBlocksMatch (ge : genv) (f : LvlUpdFullBlocks) : Prop :=
  LvlUpdExtBlocksMatch ge (fb_lg f) /\
  Genv.find_symbol ge SF._gSaveBuffer = Some (fb_save f) /\
  Genv.find_symbol ge mario._gControllers = Some (fb_ctrl f) /\
  Genv.find_symbol ge AR._gCurrSaveFileNum = Some (fb_sfn f) /\
  Genv.find_symbol ge AR._gCurrCourseNum = Some (fb_crs f) /\
  Genv.find_symbol ge AR._gCurrLevelNum = Some (fb_lvl f) /\
  Genv.find_symbol ge AR._gCurrAreaIndex = Some (fb_area f) /\
  Genv.find_symbol ge surface_collision._gCheckingSurfaceCollisionsForCamera = Some (fb_camcoll f) /\
  Genv.find_symbol ge object_list_processor._gMarioStates = Some (fb_bm f) /\
  Genv.find_symbol ge object_list_processor._gObjectPool = Some (fb_pool f).
Definition lu_fb_W (f : LvlUpdFullBlocks) : block -> Z -> Prop :=
  lu_prot_W (fb_lg f) (fb_save f) (fb_ctrl f) (fb_sfn f) (fb_crs f) (fb_lvl f) (fb_area f) (fb_camcoll f) (fb_bm f) (fb_pool f).
Definition lu_prot_disj (ge : genv) (W : block -> Z -> Prop) (av : list ident) : Prop :=
  forall id b, In id av -> Genv.find_symbol ge id = Some b -> forall o, ~ W b o.
Lemma lu_fb_W_disj : forall (ge : genv) (f : LvlUpdFullBlocks) av,
  LvlUpdFullBlocksMatch ge f -> forallb (fun id => negb (tmi_in_id id lu_protected_syms)) av = true ->
  lu_prot_disj ge (lu_fb_W f) av.
Proof.
  intros ge f av Hm Hnin id b Hi Hs o Hw; rewrite forallb_forall in Hnin; specialize (Hnin id Hi); apply negb_true_iff in Hnin.
  assert (Hne : forall id' b', Genv.find_symbol ge id' = Some b' -> In id' lu_protected_syms -> b <> b')
    by (intros id' b' Hs' Hin'; eapply Genv.global_addresses_distinct; [intro E; rewrite E in Hnin; rewrite (proj2 (tmi_in_id_spec id' _) Hin') in Hnin; discriminate Hnin | exact Hs | exact Hs']).
  destruct Hm as ((S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12 & _) & S13 & S14 & S15 & S16 & S17 & S18 & S19 & S20 & S21).
  unfold lu_fb_W, lu_prot_W in Hw; cbn [In] in Hw;
  destruct Hw as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]]]]]]]]]];
  [ exact (Hne _ _ S1 ltac:(unfold lu_protected_syms; simpl; tauto) eq_refl)
  | exact (Hne _ _ S2 ltac:(unfold lu_protected_syms; simpl; tauto) eq_refl)
  | exact (Hne _ _ S3 ltac:(unfold lu_protected_syms; simpl; tauto) eq_refl)
  | exact (Hne _ _ S4 ltac:(unfold lu_protected_syms; simpl; tauto) eq_refl)
  | exact (Hne _ _ S5 ltac:(unfold lu_protected_syms; simpl; tauto) eq_refl)
  | exact (Hne _ _ S6 ltac:(unfold lu_protected_syms; simpl; tauto) eq_refl)
  | exact (Hne _ _ S7 ltac:(unfold lu_protected_syms; simpl; tauto) eq_refl)
  | exact (Hne _ _ S8 ltac:(unfold lu_protected_syms; simpl; tauto) eq_refl)
  | exact (Hne _ _ S9 ltac:(unfold lu_protected_syms; simpl; tauto) eq_refl)
  | exact (Hne _ _ S10 ltac:(unfold lu_protected_syms; simpl; tauto) eq_refl)
  | exact (Hne _ _ S11 ltac:(unfold lu_protected_syms; simpl; tauto) eq_refl)
  | exact (Hne _ _ S12 ltac:(unfold lu_protected_syms; simpl; tauto) eq_refl)
  | exact (Hne _ _ S13 ltac:(unfold lu_protected_syms; simpl; tauto) eq_refl)
  | exact (Hne _ _ S14 ltac:(unfold lu_protected_syms; simpl; tauto) eq_refl)
  | exact (Hne _ _ S15 ltac:(unfold lu_protected_syms; simpl; tauto) eq_refl)
  | exact (Hne _ _ S16 ltac:(unfold lu_protected_syms; simpl; tauto) eq_refl)
  | exact (Hne _ _ S17 ltac:(unfold lu_protected_syms; simpl; tauto) eq_refl)
  | exact (Hne _ _ S18 ltac:(unfold lu_protected_syms; simpl; tauto) eq_refl)
  | exact (Hne _ _ S19 ltac:(unfold lu_protected_syms; simpl; tauto) eq_refl)
  | exact (Hne _ _ S20 ltac:(unfold lu_protected_syms; simpl; tauto) eq_refl)
  | exact (Hne _ _ S21 ltac:(unfold lu_protected_syms; simpl; tauto) eq_refl) ].
Qed.
Record LvlUpdFullInv (f : LvlUpdFullBlocks) (m : mem) : Prop := {
  lfi_ext : LvlUpdExtInv (fb_save f) (fb_ctrl f) (fb_lg f) m;
  lfi_bnd : lu_bounds_inv (fb_sfn f) (fb_crs f) (fb_lvl f) (fb_area f) (fb_camcoll f) (fb_bm f) (fb_ctrl f) m;
  lfi_a1  : lu_a1_active_inv (fb_crs f) (fb_area f) (fb_bm f) (fb_pool f) (fb_ctrl f) (fb_save f) m;
  lfi_st3 : spec_all4_jrb_star3_bit0 (fb_save f) m
}.
Lemma lu_fb_W_valid : forall (ge : genv) (f : LvlUpdFullBlocks) m,
  LvlUpdFullBlocksMatch ge f -> (forall id b, Genv.find_symbol ge id = Some b -> Mem.valid_block m b) ->
  forall b o, lu_fb_W f b o -> Mem.valid_block m b.
Proof.
  intros ge f m Hm Hv b o Hw; destruct Hm as ((S1&S2&S3&S4&S5&S6&S7&S8&S9&S10&S11&S12&_)&S13&S14&S15&S16&S17&S18&S19&S20&S21).
  cbn [lu_fb_W lu_prot_W In] in Hw; repeat (destruct Hw as [<- | Hw]); try contradiction; eapply Hv; eassumption.
Qed.
Lemma lu_z4_nb_preserved : forall lp b_save bm b_pool lg b fd m va t m' vr,
  jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
  LvlUpdExtBlocksMatch (globalenv lp) lg ->
  Genv.find_funct_ptr (globalenv lp) b = Some fd ->
  eval_funcall function_entry2 (globalenv lp) m fd va t m' vr ->
  (Mem.valid_block m (lb_dbgtxt lg) /\ Mem.valid_block m (lb_dbgsel lg) /\ Mem.valid_block m (lb_cred lg) /\ Mem.valid_block m (lb_demo lg)) ->
  (spec_mem_no_blk (lb_dbgtxt lg) m /\ spec_mem_no_blk (lb_dbgsel lg) m /\ spec_mem_no_blk (lb_cred lg) m /\ spec_mem_no_blk (lb_demo lg) m) ->
  Forall (fun v => spec_val_no_blk (lb_dbgtxt lg) v /\ spec_val_no_blk (lb_dbgsel lg) v /\ spec_val_no_blk (lb_cred lg) v /\ spec_val_no_blk (lb_demo lg) v) va ->
  (Mem.valid_block m' (lb_dbgtxt lg) /\ Mem.valid_block m' (lb_dbgsel lg) /\ Mem.valid_block m' (lb_cred lg) /\ Mem.valid_block m' (lb_demo lg)) /\
  (spec_mem_no_blk (lb_dbgtxt lg) m' /\ spec_mem_no_blk (lb_dbgsel lg) m' /\ spec_mem_no_blk (lb_cred lg) m' /\ spec_mem_no_blk (lb_demo lg) m').
Proof.
  intros lp bs bm bp lg b fd m va t m' vr H70 Habi Hm Hff Hfc [V1 [V2 [V3 V4]]] [N1 [N2 [N3 N4]]] Hfa.
  destruct Hm as (_&Sdm&_&_&_&_&_&Sds&Scr&_&Sdt&_).
  pose proof (op_full70_z4_preserves_noblk lp bs bm bp game_init._gShowDebugText (lb_dbgtxt lg) H70 Habi ltac:(unfold z4_ids; simpl; tauto) Sdt b fd m va t m' vr Hff Hfc V1 N1 (proj2 (Forall_forall _ _) (fun x Hx => proj1 (proj1 (Forall_forall _ _) Hfa x Hx)))) as H1.
  pose proof (op_full70_z4_preserves_noblk lp bs bm bp debug._gDebugLevelSelect (lb_dbgsel lg) H70 Habi ltac:(unfold z4_ids; simpl; tauto) Sds b fd m va t m' vr Hff Hfc V2 N2 (proj2 (Forall_forall _ _) (fun x Hx => proj1 (proj2 (proj1 (Forall_forall _ _) Hfa x Hx))))) as H2.
  pose proof (op_full70_z4_preserves_noblk lp bs bm bp LU._gCurrCreditsEntry (lb_cred lg) H70 Habi ltac:(unfold z4_ids; simpl; tauto) Scr b fd m va t m' vr Hff Hfc V3 N3 (proj2 (Forall_forall _ _) (fun x Hx => proj1 (proj2 (proj2 (proj1 (Forall_forall _ _) Hfa x Hx)))))) as H3.
  pose proof (op_full70_z4_preserves_noblk lp bs bm bp LU._gCurrDemoInput (lb_demo lg) H70 Habi ltac:(unfold z4_ids; simpl; tauto) Sdm b fd m va t m' vr Hff Hfc V4 N4 (proj2 (Forall_forall _ _) (fun x Hx => proj2 (proj2 (proj2 (proj1 (Forall_forall _ _) Hfa x Hx)))))) as H4.
  exact (conj (conj (proj1 H1) (conj (proj1 H2) (conj (proj1 H3) (proj1 H4)))) (conj (proj1 (proj2 H1)) (conj (proj1 (proj2 H2)) (conj (proj1 (proj2 H3)) (proj1 (proj2 H4)))))).
Qed.
Lemma lu_unch_preserves_full : forall (f : LvlUpdFullBlocks) m m' (P_ext : LvlUpdExtInv (fb_save f) (fb_ctrl f) (fb_lg f) m'),
  Mem.unchanged_on (lu_fb_W f) m m' -> Mem.valid_block m (fb_crs f) -> Mem.valid_block m (fb_area f) ->
  LvlUpdFullInv f m -> LvlUpdFullInv f m'.
Proof.
  intros f m m' Pext Hu Vc Va [_ Hb Ha Hs].
  Local Ltac pf := intro; unfold lu_fb_W, lu_prot_W; simpl; tauto.
  assert (Hld : forall ch b o v, (forall x, lu_fb_W f b x) -> Mem.load ch m b o = Some v -> Mem.load ch m' b o = Some v)
    by (intros ch b o v Hw Hl; eapply Mem.load_unchanged_on; [exact Hu | intros x _; exact (Hw x) | exact Hl]).
  assert (Hrev : forall ch b o v, (forall x, lu_fb_W f b x) -> Mem.valid_block m b -> Mem.load ch m' b o = Some v -> Mem.load ch m b o = Some v)
    by (intros ch b o v Hw Hv Hl'; pose proof (Mem.load_valid_access _ _ _ _ _ Hl') as [Hp Hal];
        destruct (Mem.valid_access_load m ch b o) as [v0 Lv0];
          [split; [intros x Hx; exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu b x Cur Readable (Hw x) Hv) (Hp x Hx)) | exact Hal]
          | rewrite (Hld _ _ _ _ Hw Lv0) in Hl'; inv Hl'; exact Lv0]).
  assert (Hst3' : spec_all4_jrb_star3_bit0 (fb_save f) m')
    by (intros fi cp Hfi Hcp; destruct (Hs fi cp Hfi Hcp) as (sb & L & Hz); exists sb; split; [apply Hld; [pf | exact L] | exact Hz]).
  constructor; [exact Pext | | | exact Hst3'].
  - destruct Hb as ((sfn & L1 & H1) & (crs & lvl & L2 & L3 & H2 & H3) & L4 & H5); repeat split;
      [exists sfn; split; [apply Hld; [pf | exact L1] | exact H1]
      | exists crs, lvl; repeat split; [apply Hld; [pf | exact L2] | apply Hld; [pf | exact L3] | lia | lia | exact (proj1 H3) | exact (proj2 H3)]
      | apply Hld; [pf | exact L4]
      | intros aidx La Lc; apply Hld; [pf | apply H5 with aidx; [apply Hrev; [pf | exact Va | exact La] | apply Hrev; [pf | exact Vc | exact Lc]]]].
  - intros Lc La.
    assert (Lc0 : Mem.load Mint16signed m (fb_crs f) 0 = Some (Vint (Int.repr 3))) by (apply Hrev; [pf | exact Vc | exact Lc]).
    assert (La0 : Mem.load Mint16signed m (fb_area f) 0 = Some (Vint (Int.repr 1))) by (apply Hrev; [pf | exact Va | exact La]).
    destruct (Ha Lc0 La0) as ((act & Lact & HR) & (py & Lpy & Hpy) & (bp & om & ist & Lmo & Ebp & N1 & N2 & N3 & Lis & Hi) & (s & Hsm & His)).
    split; [exists act; split; [apply Hld; [pf | exact Lact] | exact HR] |].
    split; [exists py; split; [apply Hld; [pf | exact Lpy] | exact Hpy] |].
    split; [exists bp, om, ist; subst bp; repeat split; try assumption; try (apply Hld; [pf | assumption]) |].
    exists {| us_mem := m'; us_action := us_action s; us_px := us_px s; us_py := us_py s; us_pz := us_pz s; us_vx := us_vx s; us_vy := us_vy s; us_vz := us_vz s; us_fvel := us_fvel s; us_region := us_region s; us_geff := us_geff s |}; split; [reflexivity |].
    intros fi cp Hfi Hcp; destruct (His fi cp Hfi Hcp) as (Hm & HR' & Hreg); destruct Hm as (L12 & L60 & L64 & L68 & L72 & L76 & L80 & L84 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & _); rewrite Hsm in *.
    repeat split; try assumption; cbn [us_mem us_action us_px us_py us_pz us_vx us_vy us_vz us_fvel us_region us_geff]; try (apply Hld; [pf | assumption]); exact (Hst3' fi cp Hfi Hcp).
Qed.
Lemma lu_ext_of_unch : forall (f : LvlUpdFullBlocks) m m' (P : block -> Z -> Prop),
  (forall b o, lu_fb_W f b o -> P b o \/ False) -> Mem.unchanged_on P m m' ->
  (Mem.valid_block m' (lb_dbgtxt (fb_lg f)) /\ Mem.valid_block m' (lb_dbgsel (fb_lg f)) /\ Mem.valid_block m' (lb_cred (fb_lg f)) /\ Mem.valid_block m' (lb_demo (fb_lg f))) ->
  (spec_mem_no_blk (lb_dbgtxt (fb_lg f)) m' /\ spec_mem_no_blk (lb_dbgsel (fb_lg f)) m' /\ spec_mem_no_blk (lb_cred (fb_lg f)) m' /\ spec_mem_no_blk (lb_demo (fb_lg f)) m') ->
  LvlUpdExtInv (fb_save f) (fb_ctrl f) (fb_lg f) m -> LvlUpdExtInv (fb_save f) (fb_ctrl f) (fb_lg f) m'.
Proof.
  intros f m m' P Hin Hu Hvb Hnb [I1 I2 I3 I4 I5 I6 I7 I8 I9 I10 I11 I12 _ _].
  assert (Hld : forall ch b o v, (forall x, lu_fb_W f b x) -> Mem.load ch m b o = Some v -> Mem.load ch m' b o = Some v)
    by (intros ch b o v Hw Hl; eapply Mem.load_unchanged_on; [exact Hu | intros x _; destruct (Hin b x (Hw x)) as [HP | []]; exact HP | exact Hl]).
  constructor;
    [ destruct I1 as (x & L & H); exists x; split; [apply Hld; [pf | exact L] | exact H]
    | apply Hld; [pf | exact I2] | apply Hld; [pf | exact I3]
    | apply Hld; [pf | exact I4] | apply Hld; [pf | exact I5]
    | destruct I6 as (x & L & H); exists x; split; [apply Hld; [pf | exact L] | exact H]
    | destruct I7 as (x & L & H); exists x; split; [apply Hld; [pf | exact L] | exact H]
    | destruct I8 as (x & L); exists x; apply Hld; [pf | exact L]
    | destruct I9 as (x & L & H); exists x; split; [apply Hld; [pf | exact L] | exact H]
    | destruct I10 as (wt & wl & wa & wn & L0 & L1 & L2 & L3 & H); exists wt, wl, wa, wn; repeat split; try (apply Hld; [pf | assumption]); exact H
    | destruct I11 as (x & L); exists x; apply Hld; [pf | exact L]
    | destruct I12 as (x & L); exists x; apply Hld; [pf | exact L]
    | exact Hvb | exact Hnb ].
Qed.

(* 2. 13 Audio/Menu/Timer/Checkpoint Frame Theorems via `vm_compute` *)
Definition lu_audio_av : list ident :=
  [AE._sSoundBankDisabled; AE._sLowerBackgroundMusicVolume; AE._sHasStartedFadeOut;
   AE._gSequencePlayers; AE._D_80360928; SI._sMusicVolume; SI._sBgMusicDisabled;
   SI._sCurrentMusic; SI._sCurrentShellMusic; SI._sCurrentCapMusic;
   IM._gMenuMode; AR._gWarpTransition; AR._gWarpTransRed; AR._gWarpTransGreen;
   AR._gWarpTransBlue; AR._gWarpTransFBSetColor; AE._sSoundRequests; AE._sSoundRequestCount;
   LU._gHudDisplay; LU._sTimerRunning; SF._gWarpCheckpoint; LU._gCameraMovementFlags; LU._gSavedCourseNum].
Theorem lu_audio_av_notin_protected :
  forallb (fun id => negb (tmi_in_id id lu_protected_syms)) lu_audio_av = true.
Proof. vm_compute; reflexivity. Qed.
Theorem lu_callees_writes_ok :
  lu_stmt_ok lu_audio_av [] [] [] (fn_body IM.f_set_menu_mode) = true /\
  lu_stmt_ok lu_audio_av [] [] [] (fn_body IM.f_get_dialog_id) = true /\
  lu_stmt_ok lu_audio_av [] [] [IM._get_dialog_id] (fn_body LU.f_pressed_pause) = true /\
  lu_stmt_ok lu_audio_av [] [] [] (fn_body AE.f_sound_banks_disable) = true /\
  lu_stmt_ok lu_audio_av [] [] [] (fn_body AE.f_sound_banks_enable) = true /\
  lu_stmt_ok lu_audio_av [] [] [AE._sound_banks_enable] (fn_body SI.f_enable_background_sound) = true /\
  lu_stmt_ok lu_audio_av [] [] [] (fn_body SI.f_reset_volume) = true /\
  lu_stmt_ok lu_audio_av [] [] [] (fn_body AE.f_set_audio_muted) = true /\
  lu_stmt_ok lu_audio_av [AE._seqPlayer] [] [] (fn_body AE.f_seq_player_fade_to_zero_volume) = true /\
  lu_stmt_ok lu_audio_av [AE._seqPlayer] [] [] (fn_body AE.f_seq_player_fade_to_percentage_of_volume) = true /\
  lu_stmt_ok lu_audio_av [AE._seqPlayer] [] [] (fn_body AE.f_seq_player_fade_to_normal_volume) = true /\
  lu_stmt_ok lu_audio_av [AE._seqPlayer] [] [] (fn_body AE.f_seq_player_fade_to_target_volume) = true /\
  lu_stmt_ok lu_audio_av [AE._temp] [] [] (fn_body AE.f_fade_channel_volume_scale) = true /\
  lu_stmt_ok lu_audio_av [] [] [AE._seq_player_fade_to_target_volume; AE._seq_player_fade_to_normal_volume] (fn_body AE.f_begin_background_music_fade) = true /\
  lu_stmt_ok lu_audio_av [] [] [AE._begin_background_music_fade; AE._seq_player_fade_to_percentage_of_volume] (fn_body AE.f_seq_player_lower_volume) = true /\
  lu_stmt_ok lu_audio_av [] [] [AE._begin_background_music_fade; AE._seq_player_fade_to_normal_volume] (fn_body AE.f_seq_player_unlower_volume) = true /\
  lu_stmt_ok lu_audio_av [] [] [AE._set_audio_muted; AE._seq_player_unlower_volume] (fn_body SI.f_raise_background_noise) = true /\
  lu_stmt_ok lu_audio_av [] [] [AE._set_audio_muted; AE._seq_player_lower_volume] (fn_body SI.f_lower_background_noise) = true /\
  lu_stmt_ok lu_audio_av [] [] [AE._seq_player_fade_to_zero_volume; AE._fade_channel_volume_scale] (fn_body AE.f_func_803210D4) = true /\
  lu_stmt_ok lu_audio_av [] [] [AE._func_803210D4] (fn_body SI.f_fadeout_music) = true /\
  lu_stmt_ok lu_audio_av [] [] [] (fn_body LU.f_level_control_timer) = true /\
  lu_stmt_ok lu_audio_av [] [] [] (fn_body SF.f_check_if_should_set_warp_checkpoint) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem op_full70_audio_menu_frames :
  forall (lp : Clight.program) (W : block -> Z -> Prop),
    jrb_linked_full_70 lp -> lu_prot_disj (globalenv lp) W lu_audio_av ->
    forall m va t m' vr, (forall b o, W b o -> Mem.valid_block m b) ->
      (eval_funcall function_entry2 (globalenv lp) m (Internal IM.f_set_menu_mode) va t m' vr \/
       eval_funcall function_entry2 (globalenv lp) m (Internal IM.f_get_dialog_id) va t m' vr \/
       eval_funcall function_entry2 (globalenv lp) m (Internal LU.f_pressed_pause) va t m' vr \/
       eval_funcall function_entry2 (globalenv lp) m (Internal AE.f_sound_banks_disable) va t m' vr \/
       eval_funcall function_entry2 (globalenv lp) m (Internal AE.f_sound_banks_enable) va t m' vr \/
       eval_funcall function_entry2 (globalenv lp) m (Internal SI.f_enable_background_sound) va t m' vr \/
       eval_funcall function_entry2 (globalenv lp) m (Internal SI.f_reset_volume) va t m' vr \/
       eval_funcall function_entry2 (globalenv lp) m (Internal AE.f_set_audio_muted) va t m' vr \/
       eval_funcall function_entry2 (globalenv lp) m (Internal SI.f_raise_background_noise) va t m' vr \/
       eval_funcall function_entry2 (globalenv lp) m (Internal SI.f_lower_background_noise) va t m' vr \/
       eval_funcall function_entry2 (globalenv lp) m (Internal SI.f_fadeout_music) va t m' vr \/
       eval_funcall function_entry2 (globalenv lp) m (Internal LU.f_level_control_timer) va t m' vr \/
       eval_funcall function_entry2 (globalenv lp) m (Internal SF.f_check_if_should_set_warp_checkpoint) va t m' vr) ->
      Mem.unchanged_on W m m'.
Proof.
  intros lp W H70 Hgd m va t m' vr Hval Hfc.
  destruct lu_callees_writes_ok as (O_smm & O_gdi & O_pp & O_sbd & O_sbe & O_ebs & O_rv & O_sam & O_fz & O_fp & O_fn & O_ft & O_fcv & O_bbmf & O_slv & O_suv & O_rbn & O_lbn & O_f80 & O_fm & O_lct & O_cwc).
  assert (LO_ae : linkorder AE.prog lp) by exact (jrb_full70_LO_audio_external lp H70).
  assert (LO_si : linkorder SI.prog lp) by exact (jrb_full70_LO_sound_init lp H70).
  assert (LO_im : linkorder IM.prog lp) by (apply jrb_full_70_LO_tu; [exact H70 | unfold jrb_full_70_tus, jrb_full_tus, jrb_full_ng37, jrb_full_ng37_named; apply in_or_app; left; apply in_or_app; right; cbn [map snd]; repeat (first [apply in_eq | apply in_cons])]).
  Local Ltac lf_p Hgd ok := intros m0 va0 t0 m1 vr0 Hv0 Hf0; eapply lu_eval_funcall_ptr_writes_ok; [exact Hf0 | exact ok | vm_compute; reflexivity | exact Hv0 | exact Hgd | intros le0 id b o Hbp [<- | []] Hl; cbn in Hbp; repeat (match goal with H : context [match ?x with _ => _ end] |- _ => destruct x; try discriminate H end); inv Hbp; rewrite !PTree.gso in Hl by discriminate; rewrite ?PTree.gss, ?PTree.gempty in Hl; discriminate Hl | intros ? ? ? ? ? ? ? ? []].
  Local Ltac lf_l Hgd ok := intros m0 va0 t0 m1 vr0 Hv0 Hf0; eapply lu_eval_funcall_ptr_writes_ok; [exact Hf0 | exact ok | vm_compute; reflexivity | exact Hv0 | exact Hgd | intros ? ? ? ? _ [] | intros ? ? ? ? ? ? ? ? []].
  Local Ltac lf_r lp lo fid fn Hs Hfp Hv C Hc := pose proof (tmi_linkorder_fun _ lp fid fn lo ltac:(vm_compute; reflexivity) _ Hs) as Hd; rewrite Hd in Hfp; inv Hfp; exact (C _ _ _ _ _ Hv Hc).
  assert (H_fz : forall m0 va0 t0 m1 vr0, (forall b o, W b o -> Mem.valid_block m0 b) -> eval_funcall function_entry2 (globalenv lp) m0 (Internal AE.f_seq_player_fade_to_zero_volume) va0 t0 m1 vr0 -> Mem.unchanged_on W m0 m1) by (lf_p Hgd O_fz).
  assert (H_fp : forall m0 va0 t0 m1 vr0, (forall b o, W b o -> Mem.valid_block m0 b) -> eval_funcall function_entry2 (globalenv lp) m0 (Internal AE.f_seq_player_fade_to_percentage_of_volume) va0 t0 m1 vr0 -> Mem.unchanged_on W m0 m1) by (lf_p Hgd O_fp).
  assert (H_fn : forall m0 va0 t0 m1 vr0, (forall b o, W b o -> Mem.valid_block m0 b) -> eval_funcall function_entry2 (globalenv lp) m0 (Internal AE.f_seq_player_fade_to_normal_volume) va0 t0 m1 vr0 -> Mem.unchanged_on W m0 m1) by (lf_p Hgd O_fn).
  assert (H_ft : forall m0 va0 t0 m1 vr0, (forall b o, W b o -> Mem.valid_block m0 b) -> eval_funcall function_entry2 (globalenv lp) m0 (Internal AE.f_seq_player_fade_to_target_volume) va0 t0 m1 vr0 -> Mem.unchanged_on W m0 m1) by (lf_p Hgd O_ft).
  assert (H_fcv : forall m0 va0 t0 m1 vr0, (forall b o, W b o -> Mem.valid_block m0 b) -> eval_funcall function_entry2 (globalenv lp) m0 (Internal AE.f_fade_channel_volume_scale) va0 t0 m1 vr0 -> Mem.unchanged_on W m0 m1) by (lf_p Hgd O_fcv).
  assert (H_sam : forall m0 va0 t0 m1 vr0, (forall b o, W b o -> Mem.valid_block m0 b) -> eval_funcall function_entry2 (globalenv lp) m0 (Internal AE.f_set_audio_muted) va0 t0 m1 vr0 -> Mem.unchanged_on W m0 m1) by (lf_l Hgd O_sam).
  assert (H_sbe : forall m0 va0 t0 m1 vr0, (forall b o, W b o -> Mem.valid_block m0 b) -> eval_funcall function_entry2 (globalenv lp) m0 (Internal AE.f_sound_banks_enable) va0 t0 m1 vr0 -> Mem.unchanged_on W m0 m1) by (lf_l Hgd O_sbe).
  assert (H_gdi : forall m0 va0 t0 m1 vr0, (forall b o, W b o -> Mem.valid_block m0 b) -> eval_funcall function_entry2 (globalenv lp) m0 (Internal IM.f_get_dialog_id) va0 t0 m1 vr0 -> Mem.unchanged_on W m0 m1) by (lf_l Hgd O_gdi).
  assert (H_bbmf : forall m0 va0 t0 m1 vr0, (forall b o, W b o -> Mem.valid_block m0 b) -> eval_funcall function_entry2 (globalenv lp) m0 (Internal AE.f_begin_background_music_fade) va0 t0 m1 vr0 -> Mem.unchanged_on W m0 m1)
    by (intros m0 va0 t0 m1 vr0 Hv0 Hf0; eapply lu_eval_funcall_ptr_writes_ok; [exact Hf0 | exact O_bbmf | vm_compute; reflexivity | exact Hv0 | exact Hgd | intros ? ? ? ? _ [] | intros fid b fd va1 t1 m2 m3 vr1 [<- | [<- | []]] Hs Hfp Hv2 Hc; [lf_r lp LO_ae AE._seq_player_fade_to_target_volume AE.f_seq_player_fade_to_target_volume Hs Hfp Hv2 H_ft Hc | lf_r lp LO_ae AE._seq_player_fade_to_normal_volume AE.f_seq_player_fade_to_normal_volume Hs Hfp Hv2 H_fn Hc]]).
  assert (H_slv : forall m0 va0 t0 m1 vr0, (forall b o, W b o -> Mem.valid_block m0 b) -> eval_funcall function_entry2 (globalenv lp) m0 (Internal AE.f_seq_player_lower_volume) va0 t0 m1 vr0 -> Mem.unchanged_on W m0 m1)
    by (intros m0 va0 t0 m1 vr0 Hv0 Hf0; eapply lu_eval_funcall_ptr_writes_ok; [exact Hf0 | exact O_slv | vm_compute; reflexivity | exact Hv0 | exact Hgd | intros ? ? ? ? _ [] | intros fid b fd va1 t1 m2 m3 vr1 [<- | [<- | []]] Hs Hfp Hv2 Hc; [lf_r lp LO_ae AE._begin_background_music_fade AE.f_begin_background_music_fade Hs Hfp Hv2 H_bbmf Hc | lf_r lp LO_ae AE._seq_player_fade_to_percentage_of_volume AE.f_seq_player_fade_to_percentage_of_volume Hs Hfp Hv2 H_fp Hc]]).
  assert (H_suv : forall m0 va0 t0 m1 vr0, (forall b o, W b o -> Mem.valid_block m0 b) -> eval_funcall function_entry2 (globalenv lp) m0 (Internal AE.f_seq_player_unlower_volume) va0 t0 m1 vr0 -> Mem.unchanged_on W m0 m1)
    by (intros m0 va0 t0 m1 vr0 Hv0 Hf0; eapply lu_eval_funcall_ptr_writes_ok; [exact Hf0 | exact O_suv | vm_compute; reflexivity | exact Hv0 | exact Hgd | intros ? ? ? ? _ [] | intros fid b fd va1 t1 m2 m3 vr1 [<- | [<- | []]] Hs Hfp Hv2 Hc; [lf_r lp LO_ae AE._begin_background_music_fade AE.f_begin_background_music_fade Hs Hfp Hv2 H_bbmf Hc | lf_r lp LO_ae AE._seq_player_fade_to_normal_volume AE.f_seq_player_fade_to_normal_volume Hs Hfp Hv2 H_fn Hc]]).
  assert (H_f80 : forall m0 va0 t0 m1 vr0, (forall b o, W b o -> Mem.valid_block m0 b) -> eval_funcall function_entry2 (globalenv lp) m0 (Internal AE.f_func_803210D4) va0 t0 m1 vr0 -> Mem.unchanged_on W m0 m1)
    by (intros m0 va0 t0 m1 vr0 Hv0 Hf0; eapply lu_eval_funcall_ptr_writes_ok; [exact Hf0 | exact O_f80 | vm_compute; reflexivity | exact Hv0 | exact Hgd | intros ? ? ? ? _ [] | intros fid b fd va1 t1 m2 m3 vr1 [<- | [<- | []]] Hs Hfp Hv2 Hc; [lf_r lp LO_ae AE._seq_player_fade_to_zero_volume AE.f_seq_player_fade_to_zero_volume Hs Hfp Hv2 H_fz Hc | lf_r lp LO_ae AE._fade_channel_volume_scale AE.f_fade_channel_volume_scale Hs Hfp Hv2 H_fcv Hc]]).
  destruct Hfc as [H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]];
    try (eapply lu_eval_funcall_ptr_writes_ok; [exact H | first [exact O_smm | exact O_sbd | exact O_rv | exact O_lct | exact O_cwc] | vm_compute; reflexivity | exact Hval | exact Hgd | intros ? ? ? ? _ [] | intros ? ? ? ? ? ? ? ? []]);
    try exact (H_gdi _ _ _ _ _ Hval H); try exact (H_sbe _ _ _ _ _ Hval H); try exact (H_sam _ _ _ _ _ Hval H).
  - eapply lu_eval_funcall_ptr_writes_ok; [exact H | exact O_pp | vm_compute; reflexivity | exact Hval | exact Hgd | intros ? ? ? ? _ [] | intros fid b fd va1 t1 m2 m3 vr1 [<- | []] Hs Hfp Hv2 Hc; lf_r lp LO_im IM._get_dialog_id IM.f_get_dialog_id Hs Hfp Hv2 H_gdi Hc].
  - eapply lu_eval_funcall_ptr_writes_ok; [exact H | exact O_ebs | vm_compute; reflexivity | exact Hval | exact Hgd | intros ? ? ? ? _ [] | intros fid b fd va1 t1 m2 m3 vr1 [<- | []] Hs Hfp Hv2 Hc; lf_r lp LO_ae AE._sound_banks_enable AE.f_sound_banks_enable Hs Hfp Hv2 H_sbe Hc].
  - eapply lu_eval_funcall_ptr_writes_ok; [exact H | exact O_rbn | vm_compute; reflexivity | exact Hval | exact Hgd | intros ? ? ? ? _ [] | intros fid b fd va1 t1 m2 m3 vr1 [<- | [<- | []]] Hs Hfp Hv2 Hc; [lf_r lp LO_ae AE._set_audio_muted AE.f_set_audio_muted Hs Hfp Hv2 H_sam Hc | lf_r lp LO_ae AE._seq_player_unlower_volume AE.f_seq_player_unlower_volume Hs Hfp Hv2 H_suv Hc]].
  - eapply lu_eval_funcall_ptr_writes_ok; [exact H | exact O_lbn | vm_compute; reflexivity | exact Hval | exact Hgd | intros ? ? ? ? _ [] | intros fid b fd va1 t1 m2 m3 vr1 [<- | [<- | []]] Hs Hfp Hv2 Hc; [lf_r lp LO_ae AE._set_audio_muted AE.f_set_audio_muted Hs Hfp Hv2 H_sam Hc | lf_r lp LO_ae AE._seq_player_lower_volume AE.f_seq_player_lower_volume Hs Hfp Hv2 H_slv Hc]].
  - eapply lu_eval_funcall_ptr_writes_ok; [exact H | exact O_fm | vm_compute; reflexivity | exact Hval | exact Hgd | intros ? ? ? ? _ [] | intros fid b fd va1 t1 m2 m3 vr1 [<- | []] Hs Hfp Hv2 Hc; lf_r lp LO_ae AE._func_803210D4 AE.f_func_803210D4 Hs Hfp Hv2 H_f80 Hc].
Qed.

(* 3. `play_transition`, `set_play_mode`, `level_set_transition`,          *)
(*    `warp_special`, `initiate_warp`, `fade_into_special_warp`,           *)
(*    and FULL `play_mode_paused` Closure (Zero Remaining Callee Hyps!)    *)
Lemma lu_seq_n : forall fe (ge : genv) e le m s1 s2 t le' m' out,
  exec_stmt fe ge e le m (Ssequence s1 s2) t le' m' out ->
  (forall t1 le1 m1 o1, exec_stmt fe ge e le m s1 t1 le1 m1 o1 -> o1 = Out_normal) ->
  exists t1 t2 le1 m1, exec_stmt fe ge e le m s1 t1 le1 m1 Out_normal /\ exec_stmt fe ge e le1 m1 s2 t2 le' m' out /\ t = t1 ** t2.
Proof. intros ? ? ? ? ? ? ? ? ? ? ? H Hn; inv H; [do 4 eexists; repeat split; eassumption | specialize (Hn _ _ _ _ ltac:(eassumption)); subst; contradiction]. Qed.
Lemma lu_inv_sset : forall fe (ge : genv) e le m id a t le' m' out,
  exec_stmt fe ge e le m (Sset id a) t le' m' out -> exists v, eval_expr ge e le m a v /\ t = E0 /\ le' = PTree.set id v le /\ m' = m /\ out = Out_normal.
Proof. intros; inv H; eexists; repeat split; eauto. Qed.
Lemma lu_ev_fn : forall (ge : genv) le m id ty b vf,
  Genv.find_symbol ge id = Some b -> (exists ps r cc, ty = Tfunction ps r cc) ->
  eval_expr ge empty_env le m (Evar id ty) vf -> vf = Vptr b Ptrofs.zero.
Proof.
  intros ge le m id ty b vf Hs (ps&r&cc&->) He; inv He;
    match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | match goal with H2 : Genv.find_symbol _ _ = _ |- _ => rewrite Hs in H2; inv H2 end] end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn in *; try discriminate; reflexivity end.
Qed.
Lemma lu_ev_gld : forall (ge : genv) le m id ty ch b v,
  Genv.find_symbol ge id = Some b -> access_mode ty = By_value ch ->
  eval_expr ge empty_env le m (Evar id ty) v -> Mem.load ch m b 0 = Some v.
Proof.
  intros ge le m id ty ch b v Hs Ham He; inv He;
    match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | match goal with H2 : Genv.find_symbol _ _ = _ |- _ => rewrite Hs in H2; inv H2 end] end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn in *; try rewrite Ham in *; try discriminate; match goal with Hm : Mem.load _ _ _ _ = Some _ |- _ => rewrite Ptrofs.unsigned_zero in Hm; match goal with E : By_value _ = By_value _ |- _ => inv E end; exact Hm end end.
Qed.
Local Ltac d_inv_fn Hfc :=
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *;
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end;
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end;
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
Local Ltac d_lo_tu H70 tu := apply jrb_full_70_LO_tu; [exact H70 | unfold jrb_full_70_tus, jrb_full_tus, jrb_core_tus, jrb_core_rest, jrb_full_ng37, jrb_full_ng37_named; repeat (first [apply in_or_app; left | apply in_or_app; right | apply in_eq | apply in_cons])].

Theorem op_full70_play_transition_frame_lu :
  forall (lp : Clight.program) (f : LvlUpdFullBlocks) m va t m' vr,
    jrb_linked_full_70 lp -> LvlUpdFullBlocksMatch (globalenv lp) f ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal AR.f_play_transition) va t m' vr ->
    Mem.unchanged_on (lu_fb_W f) m m'.
Proof.
  intros lp f m va t m' vr H70 Hm Hv Hfc; assert (LO_ar : linkorder AR.prog lp) by (apply jrb_full_70_LO_tu; [exact H70 | unfold jrb_full_70_tus, jrb_full_tus, jrb_core_tus, jrb_core_rest; apply in_or_app; left; apply in_or_app; left; repeat (try (apply in_eq); apply in_cons)]).
  pose proof (lu_fb_W_disj (globalenv lp) f lu_audio_av Hm lu_audio_av_notin_protected) as Hgd.
  assert (Hpt : lu_stmt_ok lu_audio_av [] [] [AR._set_warp_transition_rgb] (fn_body AR.f_play_transition) = true) by (vm_compute; reflexivity).
  assert (Hrgb : lu_stmt_ok lu_audio_av [] [] [] (fn_body AR.f_set_warp_transition_rgb) = true) by (vm_compute; reflexivity).
  eapply lu_eval_funcall_ptr_writes_ok; [exact Hfc | exact Hpt | vm_compute; reflexivity | exact Hv | exact Hgd | intros ? ? ? ? _ [] |].
  intros fid b fd va0 t0 m0 m1 vr0 [<- | []] Hs Hfp Hv0 Hc.
  pose proof (tmi_linkorder_fun AR.prog lp AR._set_warp_transition_rgb AR.f_set_warp_transition_rgb LO_ar ltac:(vm_compute; reflexivity) b Hs) as Hd.
  rewrite Hd in Hfp; inv Hfp.
  eapply lu_eval_funcall_ptr_writes_ok; [exact Hc | exact Hrgb | vm_compute; reflexivity | exact Hv0 | exact Hgd | intros ? ? ? ? _ [] | intros ? ? ? ? ? ? ? ? []].
Qed.

Theorem op_full70_warp_special_preserves :
  forall lp (f : LvlUpdFullBlocks) arg m t m' vr,
    jrb_linked_full_70 lp -> LvlUpdFullBlocksMatch (globalenv lp) f ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) ->
    LvlUpdFullInv f m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal LU.f_warp_special) [Vint arg] t m' vr ->
    t = E0 /\ Mem.load Mint16signed m' (lb_mode (fb_lg f)) 0 = Some (Vint (Int.repr 4)) /\
    LvlUpdFullInv f m' /\ Mem.unchanged_on (fun b _ => b <> lb_mode (fb_lg f) /\ lu_fb_W f b 0) m m'.
Proof.
  intros lp f arg m t m' vr H70 Hm Hv Hfi Hfc.
  pose proof Hm as ((Sm&Sdm&Sca&Swd&Stu&Stt&Ssp&Sds&Scr&Smn&Sdt&Sdw&_)&Ssv&Sct&Ssf&Scrs&Slv&Sar&Scc&Sbm&Spo).
  assert (LO_lu : linkorder LU.prog lp) by (apply jrb_full_70_LO_tu; [exact H70 | unfold jrb_full_70_tus, jrb_full_tus, jrb_core_tus, jrb_core_rest; apply in_or_app; left; apply in_or_app; left; repeat (try (apply in_eq); apply in_cons)]).
  destruct (lo_resolves_symbol LU.prog lp LU._D_80339ECA (Gvar LU.v_D_80339ECA) LO_lu ltac:(vm_compute; reflexivity)) as [b_ec Sec].
  destruct (lo_resolves_symbol LU.prog lp LU._D_80339EE0 (Gvar LU.v_D_80339EE0) LO_lu ltac:(vm_compute; reflexivity)) as [b_ee See].
  unfold LU.f_warp_special in Hfc; d_inv_fn Hfc.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct H as (?&?&?&?&Hs1&Hrest&->) end.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct H as (?&?&?&?&Hs2&Hs3&->) end.
  assert (Hsa : forall le0 m0 id ty rhs ch b t0 le1 m2 out0, Genv.find_symbol (globalenv lp) id = Some b -> access_mode ty = By_value ch ->
    exec_stmt function_entry2 (globalenv lp) empty_env le0 m0 (Sassign (Evar id ty) rhs) t0 le1 m2 out0 ->
    exists v v2, eval_expr (globalenv lp) empty_env le0 m0 rhs v /\ Cop.sem_cast v (typeof rhs) ty m0 = Some v2 /\
      Mem.store ch m0 b 0 v2 = Some m2 /\ t0 = E0 /\ le1 = le0 /\ out0 = Out_normal).
  { intros le0 m0 id ty rhs ch b t0 le1 m2 out0 Hs Ham H0; clear Sm Sca Swd Stu Stt Ssp Sds Scr Smn Sdt Sdw Ssv Sct Ssf Scrs Slv Sar Scc Sbm Spo Sec See; inv H0;
      match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; congruence | match goal with Hg : Genv.find_symbol _ id = Some _ |- _ => first [constr_eq Hg Hs; fail 1 | rewrite Hs in Hg; inv Hg] end] end;
      match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha; cbn [Mem.storev access_mode typeof] in *; try rewrite Ham in *; try congruence; match goal with E : By_value _ = By_value _ |- _ => inv E end; match goal with Hm0 : Mem.store _ _ _ _ _ = Some _ |- _ => rewrite Ptrofs.unsigned_zero in Hm0; eexists _, _; repeat split; eauto end end. }
  eapply Hsa in Hs1; [| exact Sm | reflexivity]; destruct Hs1 as (v1 & v2 & He1 & Hc1 & Hst1 & -> & -> & _).
  eapply Hsa in Hs2; [| exact Sec | reflexivity]; destruct Hs2 as (v3 & v4 & He2 & Hc2 & Hst2 & -> & -> & _).
  eapply Hsa in Hs3; [| exact See | reflexivity]; destruct Hs3 as (v5 & v6 & He3 & Hc3 & Hst3 & -> & -> & _).
  inv He1; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
  inv He2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
  inv He3; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end.
  cbn [Cop.sem_cast Cop.classify_cast] in Hc1, Hc2, Hc3; inv Hc1; inv Hc2; inv Hc3.
  assert (Hne : forall i1 b1 i2 b2, Genv.find_symbol (globalenv lp) i1 = Some b1 -> Genv.find_symbol (globalenv lp) i2 = Some b2 -> i1 <> i2 -> b1 <> b2) by (intros; eapply Genv.global_addresses_distinct; eassumption).
  assert (Hm_val : Mem.load Mint16signed m' (lb_mode (fb_lg f)) 0 = Some (Vint (Int.repr 4))).
  { rewrite (Mem.load_store_other _ _ _ _ _ _ Hst3 _ _ _ (or_introl (Hne _ _ _ _ Sm See ltac:(apply Pos.eqb_neq; vm_compute; reflexivity)))).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst2 _ _ _ (or_introl (Hne _ _ _ _ Sm Sec ltac:(apply Pos.eqb_neq; vm_compute; reflexivity)))).
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst1) as Ls; cbn [Val.load_result] in Ls; exact Ls. }
  assert (Hu_o : Mem.unchanged_on (fun b _ => b <> lb_mode (fb_lg f) /\ lu_fb_W f b 0) m1 m').
  { eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst1 | intros i _ [N _]; exact (N eq_refl)] |].
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst2 | intros i _ [_ Hw]; exact (lu_fb_W_disj (globalenv lp) f [LU._D_80339ECA; LU._D_80339EE0] Hm ltac:(vm_compute; reflexivity) LU._D_80339ECA b_ec (or_introl eq_refl) Sec 0 Hw)] |].
    eapply Mem.store_unchanged_on; [exact Hst3 | intros i _ [_ Hw]; exact (lu_fb_W_disj (globalenv lp) f [LU._D_80339ECA; LU._D_80339EE0] Hm ltac:(vm_compute; reflexivity) LU._D_80339EE0 b_ee (or_intror (or_introl eq_refl)) See 0 Hw)]. }
  assert (Hvb_s : forall b, Mem.valid_block m1 b -> Mem.valid_block m' b)
    by (intros b Hb; eapply Mem.store_valid_block_1; [exact Hst3 | eapply Mem.store_valid_block_1; [exact Hst2 | eapply Mem.store_valid_block_1; [exact Hst1 | exact Hb]]]).
  assert (Hnb_s : forall b0, spec_mem_no_blk b0 m1 -> spec_mem_no_blk b0 m')
    by (intros b0 Hb0; eapply osr_mem_store_no_blk; [eapply osr_mem_store_no_blk; [eapply osr_mem_store_no_blk; [exact Hb0 | | exact Hst1] | | exact Hst2] | | exact Hst3]; exact I).
  destruct Hfi as [He Hb Ha Hs]; split; [reflexivity | split; [exact Hm_val | split; [| exact Hu_o]]].
  assert (Hld_o : forall ch b o v, b <> lb_mode (fb_lg f) -> lu_fb_W f b 0 -> Mem.load ch m1 b o = Some v -> Mem.load ch m' b o = Some v) by (intros; eapply Mem.load_unchanged_on; [exact Hu_o | intros; split; assumption | assumption]).
  assert (Hrev_o : forall ch b o v, b <> lb_mode (fb_lg f) -> lu_fb_W f b 0 -> Mem.load ch m' b o = Some v -> Mem.load ch m1 b o = Some v).
  { intros ch b o v Hnb Hw Hl'; pose proof (Mem.load_valid_access _ _ _ _ _ Hl') as [Hp Hal]; destruct (Mem.valid_access_load m1 ch b o) as [v0 Lv0]; [split; [intros x Hx; exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu_o b x Cur Readable (conj Hnb Hw) (Hv b 0 Hw)) (Hp x Hx)) | exact Hal] | rewrite (Hld_o _ _ _ _ Hnb Hw Lv0) in Hl'; inv Hl'; exact Lv0]. }
  Local Ltac ne_m Hne Ha Hb := eapply Hne; [exact Ha | exact Hb | apply Pos.eqb_neq; vm_compute; reflexivity].
  Local Ltac p0 := unfold lu_fb_W, lu_prot_W; simpl; tauto.
  assert (Hst3' : spec_all4_jrb_star3_bit0 (fb_save f) m') by (intros fi cp Hfi Hcp; destruct (Hs fi cp Hfi Hcp) as (sb & L & Hz); exists sb; split; [apply Hld_o; [ne_m Hne Ssv Sm | p0 | exact L] | exact Hz]).
  constructor; [| | | exact Hst3'].
  - destruct He as [I1 I2 I3 I4 I5 I6 I7 I8 I9 I10 I11 I12 [V1 [V2 [V3 V4]]] [N1 [N2 [N3 N4]]]]; constructor;
      [exists (Int.repr 4); split; [exact Hm_val | right; right; right; left; change (Int.signed (Int.repr 4)) with 4; reflexivity]
      | apply Hld_o; [ne_m Hne Sdm Sm | p0 | exact I2] | apply Hld_o; [ne_m Hne Sdt Sm | p0 | exact I3]
      | apply Hld_o; [ne_m Hne Sds Sm | p0 | exact I4] | apply Hld_o; [ne_m Hne Scr Sm | p0 | exact I5]
      | destruct I6 as (x & L & P); exists x; split; [apply Hld_o; [ne_m Hne Sdw Sm | p0 | exact L] | exact P]
      | destruct I7 as (x & L & P); exists x; split; [apply Hld_o; [ne_m Hne Stu Sm | p0 | exact L] | exact P]
      | destruct I8 as (x & L); exists x; apply Hld_o; [ne_m Hne Stt Sm | p0 | exact L]
      | destruct I9 as (x & L & P); exists x; split; [apply Hld_o; [ne_m Hne Sca Sm | p0 | exact L] | exact P]
      | destruct I10 as (wt & wl & wa & wn & L0 & L1 & L2 & L3 & P); exists wt, wl, wa, wn; repeat split; try (apply Hld_o; [ne_m Hne Swd Sm | p0 | assumption]); exact P
      | destruct I11 as (x & L); exists x; apply Hld_o; [ne_m Hne Ssp Sm | p0 | exact L]
      | destruct I12 as (x & L); exists x; apply Hld_o; [ne_m Hne Smn Sm | p0 | exact L]
      | exact (conj (Hvb_s _ V1) (conj (Hvb_s _ V2) (conj (Hvb_s _ V3) (Hvb_s _ V4))))
      | exact (conj (Hnb_s _ N1) (conj (Hnb_s _ N2) (conj (Hnb_s _ N3) (Hnb_s _ N4))))].
  - destruct Hb as ((sfn & L1 & H1) & (crs & lvl & L2 & L3 & Hb2 & Hb3) & L4 & Hb5); repeat split;
      [exists sfn; split; [apply Hld_o; [ne_m Hne Ssf Sm | p0 | exact L1] | exact H1]
      | exists crs, lvl; repeat split; [apply Hld_o; [ne_m Hne Scrs Sm | p0 | exact L2] | apply Hld_o; [ne_m Hne Slv Sm | p0 | exact L3] | lia | lia | exact (proj1 Hb3) | exact (proj2 Hb3)]
      | apply Hld_o; [ne_m Hne Scc Sm | p0 | exact L4]
      | intros aidx La Lc; apply Hld_o; [ne_m Hne Sbm Sm | p0 | apply Hb5 with aidx; [apply Hrev_o; [ne_m Hne Sar Sm | p0 | exact La] | apply Hrev_o; [ne_m Hne Scrs Sm | p0 | exact Lc]]]].
  - intros Lc La.
    assert (Lc0 : Mem.load Mint16signed m1 (fb_crs f) 0 = Some (Vint (Int.repr 3))) by (apply Hrev_o; [ne_m Hne Scrs Sm | p0 | exact Lc]).
    assert (La0 : Mem.load Mint16signed m1 (fb_area f) 0 = Some (Vint (Int.repr 1))) by (apply Hrev_o; [ne_m Hne Sar Sm | p0 | exact La]).
    destruct (Ha Lc0 La0) as ((act & Lact & HR) & (py & Lpy & Hpy) & (bp & om & ist & Lmo & Ebp & N1 & N2 & N3 & Lis & Hi) & (s & Hsm & His)).
    split; [exists act; split; [apply Hld_o; [ne_m Hne Sbm Sm | p0 | exact Lact] | exact HR] |].
    split; [exists py; split; [apply Hld_o; [ne_m Hne Sbm Sm | p0 | exact Lpy] | exact Hpy] |].
    split; [exists bp, om, ist; subst bp; repeat split; try assumption; [apply Hld_o; [ne_m Hne Sbm Sm | p0 | exact Lmo] | apply Hld_o; [ne_m Hne Spo Sm | p0 | exact Lis]] |].
    exists {| us_mem := m'; us_action := us_action s; us_px := us_px s; us_py := us_py s; us_pz := us_pz s; us_vx := us_vx s; us_vy := us_vy s; us_vz := us_vz s; us_fvel := us_fvel s; us_region := us_region s; us_geff := us_geff s |}; split; [reflexivity |].
    intros fi cp Hfi Hcp; destruct (His fi cp Hfi Hcp) as (Hm0 & HR' & Hreg); destruct Hm0 as (L12 & L60 & L64 & L68 & L72 & L76 & L80 & L84 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & _); rewrite Hsm in *.
    repeat split; try assumption; cbn [us_mem us_action us_px us_py us_pz us_vx us_vy us_vz us_fvel us_region us_geff]; try (apply Hld_o; [ne_m Hne Sbm Sm | p0 | assumption]); exact (Hst3' fi cp Hfi Hcp).
Qed.

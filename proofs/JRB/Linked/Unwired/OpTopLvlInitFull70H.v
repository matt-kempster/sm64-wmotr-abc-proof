(* OpTopLvlInitFull70H.v -- Shared ttmr/tupd helpers, lu_ext_av, & 6    *)
(* zero-hyp ext leaf frames (`play_sound`, `play_transition_after_delay`,*)
(* `play_painting_eject_sound`, `area_get_warp_node`, `save_file_exists`,*)
(* `save_file_get_total_star_count`) for Stub #9 (<= 400L).              *)
From Coq Require Import Bool ZArith List Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Floats Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario object_list_processor save_file surface_collision area math_util
  level_update game_init debug audio_external sound_init ingame_menu camera.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpTopInit70 OpTopROTables70
  OpTopMarioGeoInputsA OpTopMarioGeoInputsB OpTopSave40NoBlk70
  OpTopLvlInitFull70A OpTopLvlInitFull70B OpTopLvlInitFull70C OpTopLvlInitFull70D
  OpTopLvlInitFull70E OpTopLvlInitFull70F OpTopLvlInitFull70G
  OpUnified0xAInvariant OpTopActionClosureRawA OpSaveFileRestA.
Local Open Scope Z_scope. Local Opaque level_update.prog area.prog audio_external.prog sound_init.prog ingame_menu.prog save_file.prog camera.prog math_util.prog prog_comp_env.
Module LU := level_update. Module AR := area. Module AE := audio_external. Module SI := sound_init.
Module IM := ingame_menu. Module SF := save_file. Module CM := camera. Module MU := math_util.

(* 1. Shared Helpers & Extended Non-Protected Write-Set *)
Ltac h_in_prot := unfold lu_fb_W, lu_prot_W; simpl; tauto.
Ltac h_lo H70 :=
  apply jrb_full_70_LO_tu; [exact H70 |
    unfold jrb_full_70_tus, jrb_full_tus, jrb_core_tus, jrb_core_rest, jrb_full_ng37, jrb_full_ng37_named;
    cbn [map snd];
    first [solve [apply in_or_app; left; apply in_or_app; left; repeat (first [apply in_eq | apply in_cons])]
          | solve [apply in_or_app; left; apply in_or_app; right; repeat (first [apply in_eq | apply in_cons])]
          | solve [apply in_or_app; right; apply in_eq]]].

Lemma h_preserves_ttmr_or_tupd : forall lp (f : LvlUpdFullBlocks) (bx : block) m m',
  LvlUpdFullBlocksMatch (globalenv lp) f -> (bx = lb_ttmr (fb_lg f) \/ bx = lb_tupd (fb_lg f)) ->
  (forall b o, lu_fb_W f b o -> Mem.valid_block m b) ->
  Mem.unchanged_on (fun b _ => b <> bx /\ lu_fb_W f b 0) m m' ->
  (forall b0, spec_mem_no_blk b0 m -> spec_mem_no_blk b0 m') ->
  (exists tmr, Mem.load Mint16signed m' (lb_ttmr (fb_lg f)) 0 = Some (Vint tmr)) ->
  (exists vtu, Mem.load Mptr m' (lb_tupd (fb_lg f)) 0 = Some vtu /\ is_valid_tupd (fb_lg f) vtu) ->
  LvlUpdFullInv f m -> LvlUpdFullInv f m' /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof.
  intros lp f bx m m' Hm Hbx Hv Hu Hnb Htt' Htu' [He Hb Ha Hs].
  pose proof Hm as ((Sm&Sdm&Sca&Swd&Stu&Stt&Ssp&Sds&Scr&Smn&Sdt&Sdw&_)&Ssv&Sct&Ssf&Scrs&Slv&Sar&Scc&Sbm&Spo).
  assert (Hne : forall i1 b1 i2 b2, Genv.find_symbol (globalenv lp) i1 = Some b1 -> Genv.find_symbol (globalenv lp) i2 = Some b2 -> i1 <> i2 -> b1 <> b2) by (intros; eapply Genv.global_addresses_distinct; eassumption).
  assert (Hbx_ne : forall i b, Genv.find_symbol (globalenv lp) i = Some b -> i <> LU._sTransitionTimer -> i <> LU._sTransitionUpdate -> b <> bx)
    by (intros i b Hs0 N1 N2; destruct Hbx as [->| ->]; [eapply Hne; [exact Hs0|exact Stt|exact N1] | eapply Hne; [exact Hs0|exact Stu|exact N2]]).
  assert (Hld : forall ch b o v, b <> bx -> lu_fb_W f b 0 -> Mem.load ch m b o = Some v -> Mem.load ch m' b o = Some v) by (intros; eapply Mem.load_unchanged_on; [exact Hu | intros; split; assumption | assumption]).
  assert (Hrev : forall ch b o v, b <> bx -> lu_fb_W f b 0 -> Mem.valid_block m b -> Mem.load ch m' b o = Some v -> Mem.load ch m b o = Some v)
    by (intros ch b o v Hn Hw Hv0 Hl'; pose proof (Mem.load_valid_access _ _ _ _ _ Hl') as [Hp Hal]; destruct (Mem.valid_access_load m ch b o) as [v0 Lv0]; [split; [intros x Hx; exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu b x Cur Readable (conj Hn Hw) Hv0) (Hp x Hx)) | exact Hal] | rewrite (Hld _ _ _ _ Hn Hw Lv0) in Hl'; inv Hl'; exact Lv0]).
  assert (Hvb : forall b, Mem.valid_block m b -> Mem.valid_block m' b) by (intros b Hb0; exact (Plt_Ple_trans _ _ _ Hb0 (Mem.unchanged_on_nextblock _ _ _ Hu))).
  Local Ltac hn Hbx_ne Hs0 := eapply Hbx_ne; [exact Hs0 | apply Pos.eqb_neq; vm_compute; reflexivity | apply Pos.eqb_neq; vm_compute; reflexivity].
  assert (Hs' : spec_all4_jrb_star3_bit0 (fb_save f) m') by (intros fi cp Hfi Hcp; destruct (Hs fi cp Hfi Hcp) as (sb&L&Z); exists sb; exact (conj (Hld _ _ _ _ ltac:(hn Hbx_ne Ssv) ltac:(h_in_prot) L) Z)).
  split; [constructor; [| | | exact Hs'] | intros b o Hw; exact (Hvb b (Hv b o Hw))].
  - destruct He as [I1 I2 I3 I4 I5 I6 I7 I8 I9 I10 I11 I12 [V1 [V2 [V3 V4]]] [N1 [N2 [N3 N4]]]]; constructor;
      [destruct I1 as (x&L&P); exists x; exact (conj (Hld _ _ _ _ ltac:(hn Hbx_ne Sm) ltac:(h_in_prot) L) P)
      | exact (Hld _ _ _ _ ltac:(hn Hbx_ne Sdm) ltac:(h_in_prot) I2) | exact (Hld _ _ _ _ ltac:(hn Hbx_ne Sdt) ltac:(h_in_prot) I3)
      | exact (Hld _ _ _ _ ltac:(hn Hbx_ne Sds) ltac:(h_in_prot) I4) | exact (Hld _ _ _ _ ltac:(hn Hbx_ne Scr) ltac:(h_in_prot) I5)
      | destruct I6 as (x&L&P); exists x; exact (conj (Hld _ _ _ _ ltac:(hn Hbx_ne Sdw) ltac:(h_in_prot) L) P)
      | exact Htu' | exact Htt'
      | destruct I9 as (x&L&P); exists x; exact (conj (Hld _ _ _ _ ltac:(hn Hbx_ne Sca) ltac:(h_in_prot) L) P)
      | destruct I10 as (wt&wl&wa&wn&L0&L1&L2&L3&P); exists wt,wl,wa,wn; exact (conj (Hld _ _ _ _ ltac:(hn Hbx_ne Swd) ltac:(h_in_prot) L0) (conj (Hld _ _ _ _ ltac:(hn Hbx_ne Swd) ltac:(h_in_prot) L1) (conj (Hld _ _ _ _ ltac:(hn Hbx_ne Swd) ltac:(h_in_prot) L2) (conj (Hld _ _ _ _ ltac:(hn Hbx_ne Swd) ltac:(h_in_prot) L3) P))))
      | destruct I11 as (x&L); exists x; exact (Hld _ _ _ _ ltac:(hn Hbx_ne Ssp) ltac:(h_in_prot) L)
      | destruct I12 as (x&L); exists x; exact (Hld _ _ _ _ ltac:(hn Hbx_ne Smn) ltac:(h_in_prot) L)
      | exact (conj (Hvb _ V1) (conj (Hvb _ V2) (conj (Hvb _ V3) (Hvb _ V4)))) | exact (conj (Hnb _ N1) (conj (Hnb _ N2) (conj (Hnb _ N3) (Hnb _ N4))))].
  - destruct Hb as ((sfn&L1&H1)&(crs&lvl&L2&L3&H2&H3)&L4&H5); repeat split;
      [exists sfn; exact (conj (Hld _ _ _ _ ltac:(hn Hbx_ne Ssf) ltac:(h_in_prot) L1) H1)
      | exists crs, lvl; exact (conj (Hld _ _ _ _ ltac:(hn Hbx_ne Scrs) ltac:(h_in_prot) L2) (conj (Hld _ _ _ _ ltac:(hn Hbx_ne Slv) ltac:(h_in_prot) L3) (conj H2 H3)))
      | exact (Hld _ _ _ _ ltac:(hn Hbx_ne Scc) ltac:(h_in_prot) L4)
      | intros aidx La Lc; exact (Hld _ _ _ _ ltac:(hn Hbx_ne Sbm) ltac:(h_in_prot) (H5 aidx (Hrev _ (fb_area f) _ _ ltac:(hn Hbx_ne Sar) ltac:(h_in_prot) (Hv (fb_area f) 0 ltac:(h_in_prot)) La) (Hrev _ (fb_crs f) _ _ ltac:(hn Hbx_ne Scrs) ltac:(h_in_prot) (Hv (fb_crs f) 0 ltac:(h_in_prot)) Lc)))].
  - intros Lc La; destruct (Ha (Hrev _ (fb_crs f) _ _ ltac:(hn Hbx_ne Scrs) ltac:(h_in_prot) (Hv (fb_crs f) 0 ltac:(h_in_prot)) Lc) (Hrev _ (fb_area f) _ _ ltac:(hn Hbx_ne Sar) ltac:(h_in_prot) (Hv (fb_area f) 0 ltac:(h_in_prot)) La)) as ((act&Lact&HR)&(py&Lpy&Hpy)&(bp&om&ist&Lmo&Ebp&N1&N2&N3&Lis&Hi)&(s&Hsm&His)).
    split; [exists act; exact (conj (Hld _ _ _ _ ltac:(hn Hbx_ne Sbm) ltac:(h_in_prot) Lact) HR) |];
    split; [exists py; exact (conj (Hld _ _ _ _ ltac:(hn Hbx_ne Sbm) ltac:(h_in_prot) Lpy) Hpy) |];
    split; [exists bp,om,ist; subst bp; repeat split; try assumption; [exact (Hld _ _ _ _ ltac:(hn Hbx_ne Sbm) ltac:(h_in_prot) Lmo) | exact (Hld _ _ _ _ ltac:(hn Hbx_ne Spo) ltac:(h_in_prot) Lis)] |].
    exists {| us_mem := m'; us_action := us_action s; us_px := us_px s; us_py := us_py s; us_pz := us_pz s; us_vx := us_vx s; us_vy := us_vy s; us_vz := us_vz s; us_fvel := us_fvel s; us_region := us_region s; us_geff := us_geff s |}; split; [reflexivity |].
    intros fi cp Hfi Hcp; destruct (His fi cp Hfi Hcp) as (Hm0&HR'&Hreg); destruct Hm0 as (L12&L60&L64&L68&L72&L76&L80&L84&F1&F2&F3&F4&F5&F6&F7&_); rewrite Hsm in *.
    repeat split; try assumption; cbn [us_mem us_action us_px us_py us_pz us_vx us_vy us_vz us_fvel us_region us_geff]; try (apply Hld; [hn Hbx_ne Sbm | h_in_prot | assumption]); exact (Hs' fi cp Hfi Hcp).
Qed.

Lemma h_sassign_ttmr_preserves : forall lp (f : LvlUpdFullBlocks) rhs le m t le' m' out,
  LvlUpdFullBlocksMatch (globalenv lp) f -> (forall b o, lu_fb_W f b o -> Mem.valid_block m b) ->
  LvlUpdFullInv f m -> (typeof rhs = tint \/ typeof rhs = tshort) ->
  exec_stmt function_entry2 (globalenv lp) empty_env le m (Sassign (Evar LU._sTransitionTimer tshort) rhs) t le' m' out ->
  LvlUpdFullInv f m' /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof.
  intros lp f rhs le m t le' m' out Hm Hv Hfi Hty Hst; pose proof (proj1 Hm) as (_&_&_&_&Stu&Stt&_).
  inv Hst; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | match goal with Hg : Genv.find_symbol _ _ = _ |- _ => rewrite Stt in Hg; inv Hg end] end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha; cbn [Mem.storev access_mode typeof] in *; try discriminate end.
  match goal with Hm0 : Mem.store _ _ _ _ _ = Some _ |- _ => rewrite Ptrofs.unsigned_zero in Hm0; rename Hm0 into Hst_m end.
  assert (Hv_int : forall v0 v1, Cop.sem_cast v0 (typeof rhs) tshort m = Some v1 -> exists k, v1 = Vint k) by (intros v0 v1 Hc; destruct Hty as [Ht|Ht]; rewrite Ht in Hc; destruct v0; cbn [Cop.sem_cast Cop.classify_cast] in Hc; try discriminate; inv Hc; eauto).
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => destruct (Hv_int _ _ Hc) as [k ->] end.
  assert (Hu : Mem.unchanged_on (fun b _ => b <> lb_ttmr (fb_lg f) /\ lu_fb_W f b 0) m m') by (eapply Mem.store_unchanged_on; [exact Hst_m | intros i _ [N _]; exact (N eq_refl)]).
  assert (Hnb : forall b0, spec_mem_no_blk b0 m -> spec_mem_no_blk b0 m') by (intros b0 Hb0; eapply osr_mem_store_no_blk; [exact Hb0 | | exact Hst_m]; exact I).
  match goal with H : access_mode tshort = By_value _ |- _ => cbn [access_mode] in H; inv H end.
  assert (Htt' : exists tmr, Mem.load Mint16signed m' (lb_ttmr (fb_lg f)) 0 = Some (Vint tmr)) by (pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_m) as Ls; cbn [Val.load_result] in Ls; eexists; exact Ls).
  assert (Hne : lb_tupd (fb_lg f) <> lb_ttmr (fb_lg f)) by (eapply Genv.global_addresses_distinct; [| exact Stu | exact Stt]; apply Pos.eqb_neq; vm_compute; reflexivity).
  assert (Htu' : exists vtu, Mem.load Mptr m' (lb_tupd (fb_lg f)) 0 = Some vtu /\ is_valid_tupd (fb_lg f) vtu) by (destruct (lui_tupd_ok _ _ _ _ (lfi_ext _ _ Hfi)) as (vtu&L&P); exists vtu; split; [rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_m _ _ _ (or_introl Hne)); exact L | exact P]).
  exact (h_preserves_ttmr_or_tupd lp f (lb_ttmr (fb_lg f)) m m' Hm (or_introl eq_refl) Hv Hu Hnb Htt' Htu' Hfi).
Qed.

Lemma h_sassign_tupd_null_preserves : forall lp (f : LvlUpdFullBlocks) ty_fn le m t le' m' out,
  LvlUpdFullBlocksMatch (globalenv lp) f -> (forall b o, lu_fb_W f b o -> Mem.valid_block m b) ->
  LvlUpdFullInv f m -> (exists ps r cc, ty_fn = tptr (Tfunction ps r cc)) ->
  exec_stmt function_entry2 (globalenv lp) empty_env le m (Sassign (Evar LU._sTransitionUpdate ty_fn) (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))) t le' m' out ->
  LvlUpdFullInv f m' /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof.
  intros lp f ty_fn le m t le' m' out Hm Hv Hfi (ps&r&cc&->) Hst; pose proof (proj1 Hm) as (_&_&_&_&Stu&Stt&_).
  inv Hst; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | match goal with Hg : Genv.find_symbol _ _ = _ |- _ => rewrite Stu in Hg; inv Hg end] end.
  match goal with He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  repeat match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof Archi.ptr64] in Hc; inv Hc end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha; cbn [Mem.storev access_mode typeof] in *; try discriminate end.
  match goal with Hm0 : Mem.store _ _ _ _ _ = Some _ |- _ => rewrite Ptrofs.unsigned_zero in Hm0; rename Hm0 into Hst_m end.
  assert (Hu : Mem.unchanged_on (fun b _ => b <> lb_tupd (fb_lg f) /\ lu_fb_W f b 0) m m') by (eapply Mem.store_unchanged_on; [exact Hst_m | intros i _ [N _]; exact (N eq_refl)]).
  assert (Hnb : forall b0, spec_mem_no_blk b0 m -> spec_mem_no_blk b0 m') by (intros b0 Hb0; eapply osr_mem_store_no_blk; [exact Hb0 | | exact Hst_m]; exact I).
  assert (Htu' : exists vtu, Mem.load Mptr m' (lb_tupd (fb_lg f)) 0 = Some vtu /\ is_valid_tupd (fb_lg f) vtu)
    by (match goal with H : access_mode _ = By_value _ |- _ => cbn [access_mode] in H; inv H end;
        pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_m) as Ls;
        cbn [Cop.sem_cast Cop.classify_cast typeof Archi.ptr64 Val.load_result Mptr] in Ls; exists (Vint Int.zero); exact (conj Ls (or_introl eq_refl))).
  assert (Hne : lb_ttmr (fb_lg f) <> lb_tupd (fb_lg f)) by (eapply Genv.global_addresses_distinct; [| exact Stt | exact Stu]; apply Pos.eqb_neq; vm_compute; reflexivity).
  assert (Htt' : exists tmr, Mem.load Mint16signed m' (lb_ttmr (fb_lg f)) 0 = Some (Vint tmr)) by (destruct (lui_ttmr_ok _ _ _ _ (lfi_ext _ _ Hfi)) as (tmr&L); exists tmr; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_m _ _ _ (or_introl Hne)); exact L).
  exact (h_preserves_ttmr_or_tupd lp f (lb_tupd (fb_lg f)) m m' Hm (or_intror eq_refl) Hv Hu Hnb Htt' Htu' Hfi).
Qed.

Definition lu_ext_av : list ident :=
  lu_audio_av ++
  [AR._gWarpTransDelay; AE._sSoundBanks; AE._sSoundBanksThatLowerBackgroundMusic;
   SI._sPaintingEjectSoundPlayed;
   IM._gDialogBoxScale; IM._gDialogBoxAngle; IM._gMenuState; IM._gDialogID;
   IM._gDialogPageStartStrIndex; IM._gDialogWithChoice; IM._gNextDialogPageStartStrIndex; IM._gDialogResponse;
   CM._sCutsceneDialogResponse; CM._sObjectCutscene; CM._sFOVState;
   CM._gCamera; CM._gCutsceneFocus; CM._gCutsceneObjSpawn; CM._gCutsceneTimer;
   CM._gLakituState; CM._gObjCutsceneDone; CM._gRecentCutscene; CM._gSecondCameraFocus;
   CM._s2ndRotateFlags; CM._s8DirModeBaseYaw; CM._s8DirModeYawOffset;
   CM._sAreaYaw; CM._sAreaYawChange; CM._sBehindMarioSoundTimer;
   CM._sCButtonsPressed; CM._sCSideButtonYaw; CM._sCUpCameraPitch;
   CM._sCameraSoundFlags; CM._sCannonYOffset; CM._sCutsceneShot;
   CM._sLakituDist; CM._sLakituPitch; CM._sModeInfo; CM._sModeOffsetYaw;
   CM._sModeTransition; CM._sPanDistance; CM._sSpiralStairsYawOffset;
   CM._sStatusFlags; CM._sZeroZoomDist; CM._sZoomAmount;
   CM._unused8032CFC8; CM._unused8032CFCC; CM._unused8033B30C;
   CM._unused8033B310; CM._unused8033B316; CM._unused8033B31A].

Theorem lu_ext_av_notin_protected :
  forallb (fun id => negb (tmi_in_id id lu_protected_syms)) lu_ext_av = true.
Proof. vm_compute; reflexivity. Qed.

Ltac h_leaf W Hgd ok :=
  eapply lu_eval_funcall_ptr_writes_ok; [eassumption | exact ok | vm_compute; reflexivity | assumption | exact Hgd | intros ? ? ? ? _ [] | intros ? ? ? ? ? ? ? ? []].
Ltac h_res_call lp lo fid fn Hs Hfp Hv C Hc :=
  pose proof (tmi_linkorder_fun _ lp fid fn lo ltac:(vm_compute; reflexivity) _ Hs) as Hd; rewrite Hd in Hfp; inv Hfp; exact (C _ _ _ _ _ Hv Hc).

(* 2. Leaf/Audio/Save/Area Write-Set Frame Theorems (6 Functions, 0 Hyps!) *)

Theorem op_full70_leaf_ext_frames :
  forall (lp : Clight.program) (W : block -> Z -> Prop),
    jrb_linked_full_70 lp -> lu_prot_disj (globalenv lp) W lu_ext_av ->
    forall m va t m' vr, (forall b o, W b o -> Mem.valid_block m b) ->
      (eval_funcall function_entry2 (globalenv lp) m (Internal AE.f_play_sound) va t m' vr \/
       eval_funcall function_entry2 (globalenv lp) m (Internal AR.f_play_transition_after_delay) va t m' vr \/
       eval_funcall function_entry2 (globalenv lp) m (Internal SI.f_play_painting_eject_sound) va t m' vr \/
       eval_funcall function_entry2 (globalenv lp) m (Internal AR.f_area_get_warp_node) va t m' vr \/
       eval_funcall function_entry2 (globalenv lp) m (Internal SF.f_save_file_exists) va t m' vr \/
       eval_funcall function_entry2 (globalenv lp) m (Internal SF.f_save_file_get_total_star_count) va t m' vr) ->
      Mem.unchanged_on W m m'.
Proof.
  intros lp W H70 Hgd m va t m' vr Hv Hfc.
  assert (LO_ae : linkorder AE.prog lp) by h_lo H70; assert (LO_ar : linkorder AR.prog lp) by h_lo H70; assert (LO_sf : linkorder SF.prog lp) by h_lo H70.
  assert (O_ps : lu_stmt_ok lu_ext_av [] [] [] (fn_body AE.f_play_sound) = true) by (vm_compute; reflexivity);
  assert (O_ptad : lu_stmt_ok lu_ext_av [] [] [AR._play_transition] (fn_body AR.f_play_transition_after_delay) = true) by (vm_compute; reflexivity);
  assert (O_pt : lu_stmt_ok lu_ext_av [] [] [AR._set_warp_transition_rgb] (fn_body AR.f_play_transition) = true) by (vm_compute; reflexivity);
  assert (O_rgb : lu_stmt_ok lu_ext_av [] [] [] (fn_body AR.f_set_warp_transition_rgb) = true) by (vm_compute; reflexivity);
  assert (O_ppe : lu_stmt_ok lu_ext_av [] [] [AE._play_sound] (fn_body SI.f_play_painting_eject_sound) = true) by (vm_compute; reflexivity);
  assert (O_agw : lu_stmt_ok lu_ext_av [] [] [] (fn_body AR.f_area_get_warp_node) = true) by (vm_compute; reflexivity);
  assert (O_sfe : lu_stmt_ok lu_ext_av [] [] [] (fn_body SF.f_save_file_exists) = true) by (vm_compute; reflexivity);
  assert (O_tsc : lu_stmt_ok lu_ext_av [] [] [SF._save_file_get_course_star_count] (fn_body SF.f_save_file_get_total_star_count) = true) by (vm_compute; reflexivity);
  assert (O_csc : lu_stmt_ok lu_ext_av [] [] [SF._save_file_get_star_flags] (fn_body SF.f_save_file_get_course_star_count) = true) by (vm_compute; reflexivity);
  assert (O_stf : lu_stmt_ok lu_ext_av [] [] [] (fn_body SF.f_save_file_get_star_flags) = true) by (vm_compute; reflexivity).
  assert (H_ps : forall m0 va0 t0 m1 vr0, (forall b o, W b o -> Mem.valid_block m0 b) -> eval_funcall function_entry2 (globalenv lp) m0 (Internal AE.f_play_sound) va0 t0 m1 vr0 -> Mem.unchanged_on W m0 m1) by (intros; h_leaf W Hgd O_ps).
  assert (H_rgb : forall m0 va0 t0 m1 vr0, (forall b o, W b o -> Mem.valid_block m0 b) -> eval_funcall function_entry2 (globalenv lp) m0 (Internal AR.f_set_warp_transition_rgb) va0 t0 m1 vr0 -> Mem.unchanged_on W m0 m1) by (intros; h_leaf W Hgd O_rgb).
  assert (H_stf : forall m0 va0 t0 m1 vr0, (forall b o, W b o -> Mem.valid_block m0 b) -> eval_funcall function_entry2 (globalenv lp) m0 (Internal SF.f_save_file_get_star_flags) va0 t0 m1 vr0 -> Mem.unchanged_on W m0 m1) by (intros; h_leaf W Hgd O_stf).
  assert (H_pt : forall m0 va0 t0 m1 vr0, (forall b o, W b o -> Mem.valid_block m0 b) -> eval_funcall function_entry2 (globalenv lp) m0 (Internal AR.f_play_transition) va0 t0 m1 vr0 -> Mem.unchanged_on W m0 m1)
    by (intros m0 va0 t0 m1 vr0 Hv0 Hf0; eapply lu_eval_funcall_ptr_writes_ok; [exact Hf0 | exact O_pt | vm_compute; reflexivity | exact Hv0 | exact Hgd | intros ? ? ? ? _ [] | intros fid b fd va1 t1 m2 m3 vr1 [<-|[]] Hs Hfp Hv2 Hc; h_res_call lp LO_ar AR._set_warp_transition_rgb AR.f_set_warp_transition_rgb Hs Hfp Hv2 H_rgb Hc]).
  assert (H_csc : forall m0 va0 t0 m1 vr0, (forall b o, W b o -> Mem.valid_block m0 b) -> eval_funcall function_entry2 (globalenv lp) m0 (Internal SF.f_save_file_get_course_star_count) va0 t0 m1 vr0 -> Mem.unchanged_on W m0 m1)
    by (intros m0 va0 t0 m1 vr0 Hv0 Hf0; eapply lu_eval_funcall_ptr_writes_ok; [exact Hf0 | exact O_csc | vm_compute; reflexivity | exact Hv0 | exact Hgd | intros ? ? ? ? _ [] | intros fid b fd va1 t1 m2 m3 vr1 [<-|[]] Hs Hfp Hv2 Hc; h_res_call lp LO_sf SF._save_file_get_star_flags SF.f_save_file_get_star_flags Hs Hfp Hv2 H_stf Hc]).
  destruct Hfc as [H|[H|[H|[H|[H|H]]]]];
    try (h_leaf W Hgd O_ps); try (h_leaf W Hgd O_agw); try (h_leaf W Hgd O_sfe).
  - eapply lu_eval_funcall_ptr_writes_ok; [exact H | exact O_ptad | vm_compute; reflexivity | exact Hv | exact Hgd | intros ? ? ? ? _ [] | intros fid b fd va1 t1 m2 m3 vr1 [<-|[]] Hs Hfp Hv2 Hc; h_res_call lp LO_ar AR._play_transition AR.f_play_transition Hs Hfp Hv2 H_pt Hc].
  - eapply lu_eval_funcall_ptr_writes_ok; [exact H | exact O_ppe | vm_compute; reflexivity | exact Hv | exact Hgd | intros ? ? ? ? _ [] | intros fid b fd va1 t1 m2 m3 vr1 [<-|[]] Hs Hfp Hv2 Hc; h_res_call lp LO_ae AE._play_sound AE.f_play_sound Hs Hfp Hv2 H_ps Hc].
  - eapply lu_eval_funcall_ptr_writes_ok; [exact H | exact O_tsc | vm_compute; reflexivity | exact Hv | exact Hgd | intros ? ? ? ? _ [] | intros fid b fd va1 t1 m2 m3 vr1 [<-|[]] Hs Hfp Hv2 Hc; h_res_call lp LO_sf SF._save_file_get_course_star_count SF.f_save_file_get_course_star_count Hs Hfp Hv2 H_csc Hc].
Qed.


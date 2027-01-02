(* OpTopLvlInitFull70F.v -- Exact ClightBigstep closures for                *)
(* `fade_into_special_warp`, FULL `play_mode_paused`,                       *)
(* `play_mode_frame_advance`, `warp_area_idle`, & `basic_update` (<= 400L). *)
From Coq Require Import Bool ZArith List Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Floats Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario object_list_processor save_file surface_collision area
  level_update game_init debug audio_external sound_init ingame_menu.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpTopInit70 OpTopROTables70
  OpTopLvlInitFull70A OpTopLvlInitFull70B OpTopLvlInitFull70C
  OpTopLvlInitFull70D OpTopLvlInitFull70E OpTopSave40NoBlk70
  OpUnified0xAInvariant OpTopActionClosureRawA OpSaveFileRestA.
Local Open Scope Z_scope.
Local Opaque level_update.prog area.prog audio_external.prog sound_init.prog
  ingame_menu.prog save_file.prog prog_comp_env.
Module LU := level_update. Module AR := area. Module AE := audio_external.
Module SI := sound_init. Module IM := ingame_menu. Module SF := save_file.

(* 1. Small Composition & Non-Protected `tshort` Store Helpers *)
Lemma f_val_unch : forall (f : LvlUpdFullBlocks) (P : block -> Z -> Prop) m m',
  (forall b o, lu_fb_W f b o -> Mem.valid_block m b) ->
  Mem.unchanged_on P m m' ->
  forall b o, lu_fb_W f b o -> Mem.valid_block m' b.
Proof. intros f P m m' Hv Hu b o Hw; exact (Plt_Ple_trans _ _ _ (Hv b o Hw) (Mem.unchanged_on_nextblock _ _ _ Hu)). Qed.

Local Ltac f_inv_fn Hfc :=
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *;
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end;
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end;
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
Local Ltac f_lo_tu H70 :=
  apply jrb_full_70_LO_tu; [exact H70 |
    unfold jrb_full_70_tus, jrb_full_tus, jrb_core_tus, jrb_core_rest, jrb_full_ng37, jrb_full_ng37_named;
    repeat (first [apply in_or_app; left | apply in_or_app; right | apply in_eq | apply in_cons])].
Local Ltac f_in_prot := unfold lu_fb_W, lu_prot_W; simpl; tauto.

Lemma f_sassign_audio_short_preserves :
  forall lp (f : LvlUpdFullBlocks) id b_id rhs m le t le' m' out,
    LvlUpdFullBlocksMatch (globalenv lp) f ->
    In id lu_audio_av ->
    Genv.find_symbol (globalenv lp) id = Some b_id ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) ->
    LvlUpdFullInv f m ->
    exec_stmt function_entry2 (globalenv lp) empty_env le m (Sassign (Evar id tshort) rhs) t le' m' out ->
    typeof rhs = tint ->
    t = E0 /\ le' = le /\ out = Out_normal /\ LvlUpdFullInv f m' /\ Mem.unchanged_on (lu_fb_W f) m m'.
Proof.
  intros lp f id b_id rhs m le t le' m' out Hm Hin Hs Hv Hfi Hst Hty.
  inv Hst; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
    inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; congruence
            | match goal with Hg : Genv.find_symbol _ id = Some _ |- _ => rewrite Hs in Hg; inv Hg end] end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Ha; cbn [Mem.storev access_mode typeof] in *; try discriminate end.
  match goal with Hm0 : Mem.store _ _ _ _ _ = Some _ |- _ => rewrite Ptrofs.unsigned_zero in Hm0; rename Hm0 into Hst_m end.
  pose proof (lu_fb_W_disj (globalenv lp) f lu_audio_av Hm lu_audio_av_notin_protected id _ Hin Hs) as Hdisj.
  assert (Hu : Mem.unchanged_on (lu_fb_W f) m m') by (eapply Mem.store_unchanged_on; [exact Hst_m | intros i _ Hw; exact (Hdisj i Hw)]).
  assert (Hvb : forall b0, Mem.valid_block m b0 -> Mem.valid_block m' b0) by (intros b0 Hb0; eapply Mem.store_valid_block_1; [exact Hst_m | exact Hb0]).
  assert (Hnb : forall b0, spec_mem_no_blk b0 m -> spec_mem_no_blk b0 m').
  { intros b0 Hb0; eapply osr_mem_store_no_blk; [exact Hb0 | | exact Hst_m].
    match goal with Hc : Cop.sem_cast ?vv _ _ _ = Some _ |- _ =>
      rewrite Hty in Hc; cbn [typeof] in Hc; destruct vv; cbn [Cop.sem_cast Cop.classify_cast] in Hc; try discriminate Hc; inv Hc; exact I end. }
  destruct (lui_z4_vb _ _ _ _ (lfi_ext _ _ Hfi)) as (V1&V2&V3&V4).
  destruct (lui_z4_nb _ _ _ _ (lfi_ext _ _ Hfi)) as (N1&N2&N3&N4).
  pose proof (lu_ext_of_unch f m m' (lu_fb_W f) (fun _ _ H => or_introl H) Hu
    (conj (Hvb _ V1) (conj (Hvb _ V2) (conj (Hvb _ V3) (Hvb _ V4))))
    (conj (Hnb _ N1) (conj (Hnb _ N2) (conj (Hnb _ N3) (Hnb _ N4)))) (lfi_ext _ _ Hfi)) as He'.
  exact (conj eq_refl (conj eq_refl (conj eq_refl (conj (lu_unch_preserves_full f m m' He' Hu (Hv (fb_crs f) 0 ltac:(f_in_prot)) (Hv (fb_area f) 0 ltac:(f_in_prot)) Hfi) Hu)))).
Qed.

Local Lemma f_call_audio_ok : forall lp (f : LvlUpdFullBlocks) q fid fn e_id e_ty args le m t le' m' out,
  jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) (fb_save f) (fb_bm f) (fb_pool f) ->
  LvlUpdFullBlocksMatch (globalenv lp) f -> (forall b o, lu_fb_W f b o -> Mem.valid_block m b) ->
  linkorder q lp -> (prog_defmap q) ! fid = Some (Gfun (Internal fn)) -> e_id = fid ->
  (exists ps r cc, e_ty = Tfunction ps r cc) ->
  (fn = IM.f_set_menu_mode \/ fn = IM.f_get_dialog_id \/ fn = LU.f_pressed_pause \/
   fn = AE.f_sound_banks_disable \/ fn = AE.f_sound_banks_enable \/ fn = SI.f_enable_background_sound \/
   fn = SI.f_reset_volume \/ fn = AE.f_set_audio_muted \/ fn = SI.f_raise_background_noise \/
   fn = SI.f_lower_background_noise \/ fn = SI.f_fadeout_music \/ fn = LU.f_level_control_timer \/
   fn = SF.f_check_if_should_set_warp_checkpoint \/ fn = AR.f_play_transition) ->
  LvlUpdFullInv f m ->
  exec_stmt function_entry2 (globalenv lp) empty_env le m (Scall None (Evar e_id e_ty) args) t le' m' out ->
  (forall ts vargs, eval_exprlist (globalenv lp) empty_env le m args ts vargs ->
    Forall (fun v => spec_val_no_blk (lb_dbgtxt (fb_lg f)) v /\ spec_val_no_blk (lb_dbgsel (fb_lg f)) v /\
                     spec_val_no_blk (lb_cred (fb_lg f)) v /\ spec_val_no_blk (lb_demo (fb_lg f)) v) vargs) ->
  LvlUpdFullInv f m' /\ Mem.unchanged_on (lu_fb_W f) m m'.
Proof.
  intros lp f q fid fn e_id e_ty args le m t le' m' out H70 Habi Hm Hv LO Hdm Heid Hfty Hw Hfi Hc Hfa.
  subst e_id; destruct (linkorder_resolves_internal _ q fid fn LO Hdm) as (bf & Hsf & Hff).
  inv Hc; match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_fn in He; [| exact Hsf | exact Hfty]; subst end.
  match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ =>
    cbn [Genv.find_funct] in Hfp; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|Hn]; [| exfalso; exact (Hn eq_refl)]; rewrite Hff in Hfp; inv Hfp end.
  eapply op_full70_audio_menu_preserves_full; [exact H70 | exact Habi | exact Hm | exact Hv | exact Hff | | | exact Hfi | eassumption].
  - eapply Hfa; match goal with Hal : eval_exprlist _ _ _ _ _ _ _ |- _ => exact Hal end.
  - destruct Hw as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]]]]; repeat (first [left; reflexivity | reflexivity | right]).
Qed.
Local Lemma f_dm_fm : (prog_defmap SI.prog) ! SI._fadeout_music = Some (Gfun (Internal SI.f_fadeout_music)). Proof. vm_compute; reflexivity. Qed.
Local Lemma f_dm_pt : (prog_defmap AR.prog) ! AR._play_transition = Some (Gfun (Internal AR.f_play_transition)). Proof. vm_compute; reflexivity. Qed.
Local Lemma f_dm_smm : (prog_defmap IM.prog) ! IM._set_menu_mode = Some (Gfun (Internal IM.f_set_menu_mode)). Proof. vm_compute; reflexivity. Qed.
Local Lemma f_dm_rbn : (prog_defmap SI.prog) ! SI._raise_background_noise = Some (Gfun (Internal SI.f_raise_background_noise)). Proof. vm_compute; reflexivity. Qed.
Local Lemma f_dm_lst : (prog_defmap LU.prog) ! LU._level_set_transition = Some (Gfun (Internal LU.f_level_set_transition)). Proof. vm_compute; reflexivity. Qed.
Local Lemma f_dm_ws : (prog_defmap LU.prog) ! LU._warp_special = Some (Gfun (Internal LU.f_warp_special)). Proof. vm_compute; reflexivity. Qed.
Local Lemma f_dm_spm : (prog_defmap LU.prog) ! LU._set_play_mode = Some (Gfun (Internal LU.f_set_play_mode)). Proof. vm_compute; reflexivity. Qed.
Local Lemma f_dm_iw : (prog_defmap LU.prog) ! LU._initiate_warp = Some (Gfun (Internal LU.f_initiate_warp)). Proof. vm_compute; reflexivity. Qed.
Local Lemma f_dm_fsw : (prog_defmap LU.prog) ! LU._fade_into_special_warp = Some (Gfun (Internal LU.f_fade_into_special_warp)). Proof. vm_compute; reflexivity. Qed.
Local Lemma f_dm_pmn : (prog_defmap LU.prog) ! LU._play_mode_normal = Some (Gfun (Internal LU.f_play_mode_normal)). Proof. vm_compute; reflexivity. Qed.
Local Ltac f_ev_args :=
  repeat match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [Cop.classify_fun typeof] in Hcf; inv Hcf end;
  repeat match goal with
  | Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl
  | Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl
  | He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv He; [| match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end]
  | He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He; [| match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end]
  | He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv He; [| match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end]
  end;
  repeat match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof Archi.ptr64] in Hc; inv Hc end.
Local Ltac f_audio_call Hc LO q fid fn Hdm H70 Habi Hm Hv Hfi :=
  apply (f_call_audio_ok _ _ q fid fn _ _ _ _ _ _ _ _ _ H70 Habi Hm Hv LO Hdm eq_refl (ltac:(do 3 eexists; reflexivity)) (ltac:(repeat (first [left; reflexivity | reflexivity | right]))) Hfi Hc);
  intros ? ? Hal; inv Hal; repeat (match goal with Hl : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hl end).

Local Lemma f_cast_int_nb : forall (i : int) t2 m v2 b0,
  Cop.sem_cast (Vint i) tint t2 m = Some v2 -> spec_val_no_blk b0 v2.
Proof.
  intros i t2 m v2 b0 Hc; unfold Cop.sem_cast, Cop.classify_cast in Hc; destruct t2; cbn [Archi.ptr64] in Hc;
  repeat match type of Hc with match ?x with _ => _ end = Some _ => destruct x end; try discriminate Hc; inv Hc; exact I.
Qed.
Local Lemma f_cast_tuint_nb : forall (i : int) t2 m v2 b0,
  Cop.sem_cast (Vint i) tuint t2 m = Some v2 -> spec_val_no_blk b0 v2.
Proof.
  intros i t2 m v2 b0 Hc; unfold Cop.sem_cast, Cop.classify_cast in Hc; destruct t2; cbn [Archi.ptr64] in Hc;
  repeat match type of Hc with match ?x with _ => _ end = Some _ => destruct x end; try discriminate Hc; inv Hc; exact I.
Qed.
Local Ltac f_ev_int_nb :=
  repeat match goal with
  | He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv He; [| match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end]
  | He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He; [| match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end]
  end;
  repeat constructor;
  first [eapply f_cast_int_nb; eassumption | eapply f_cast_tuint_nb; eassumption | exact I].

(* 2. `fade_into_special_warp` Closure (Zero Remaining Callee Hyps!) *)
Theorem op_full70_fade_into_special_warp_preserves :
  forall lp (f : LvlUpdFullBlocks) arg color m t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) (fb_save f) (fb_bm f) (fb_pool f) ->
    LvlUpdFullBlocksMatch (globalenv lp) f ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) ->
    LvlUpdFullInv f m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal LU.f_fade_into_special_warp) [Vint arg; Vint color] t m' vr ->
    LvlUpdFullInv f m' /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof.
  intros lp f arg color m t m' vr H70 Habi Hm Hv Hfi Hfc.
  assert (LO_lu : linkorder LU.prog lp) by f_lo_tu H70.
  assert (LO_ar : linkorder AR.prog lp) by f_lo_tu H70.
  assert (LO_si : linkorder SI.prog lp) by exact (jrb_full70_LO_sound_init lp H70).
  unfold LU.f_fade_into_special_warp in Hfc; f_inv_fn Hfc.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    eapply lu_seq_n in H; [| intros ? ? ? ? Hs; inv Hs; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end; match goal with Hs0 : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => inv Hs0; reflexivity end];
    destruct H as (?&?&le1&ma&Hif&Hrest1&_) end.
  assert (Hma : ma = m1) by (inv Hif; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end; match goal with Hs : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => inv Hs; reflexivity end); subst ma.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    eapply lu_seq_n in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity];
    destruct H as (?&?&?&m2&Hc1&Hrest2&_) end.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    eapply lu_seq_n in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity];
    destruct H as (?&?&?&m3&Hc2&Hrest3&_) end.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    eapply lu_seq_n in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity];
    destruct H as (?&?&?&m4&Hc3&Hc4&_) end.
  assert (Hle1_col : exists cv, le1 ! LU._color = Some (Vint cv) /\ le1 ! LU._arg = Some (Vint arg)).
  { inv Hif; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end.
    - match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ =>
        inv Hs; match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
        exists (Int.repr 255); split; [rewrite PTree.gss; reflexivity | rewrite PTree.gso by discriminate; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity] end.
    - match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs; exists color; split; [rewrite PTree.gss; reflexivity | rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity] end. }
  destruct Hle1_col as [cv [Hcol Harg]].
  assert (Hx3 : x3 = le1) by (inv Hc1; reflexivity); assert (Hx6 : x6 = x3) by (inv Hc2; reflexivity); assert (Hx9 : x9 = x6) by (inv Hc3; reflexivity); subst x9 x6 x3.
  assert (Hf1 : LvlUpdFullInv f m2 /\ Mem.unchanged_on (lu_fb_W f) m1 m2) by (f_audio_call Hc1 LO_si SI.prog SI._fadeout_music SI.f_fadeout_music f_dm_fm H70 Habi Hm Hv Hfi; f_ev_int_nb).
  destruct Hf1 as [Hfi2 Hu1]; pose proof (f_val_unch f _ _ _ Hv Hu1) as Hv2.
  assert (Hf2 : LvlUpdFullInv f m3 /\ Mem.unchanged_on (lu_fb_W f) m2 m3).
  { f_audio_call Hc2 LO_ar AR.prog AR._play_transition AR.f_play_transition f_dm_pt H70 Habi Hm Hv2 Hfi2;
    repeat match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv He; [| match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end] end;
    repeat match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He; [rewrite Hcol in *; match goal with E : Some _ = Some _ |- _ => inv E end | match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end] end;
    repeat constructor; first [eapply f_cast_int_nb; eassumption | eapply f_cast_tuint_nb; eassumption | exact I]. }
  destruct Hf2 as [Hfi3 Hu2]; pose proof (f_val_unch f _ _ _ Hv2 Hu2) as Hv3.
  assert (Hf3 : LvlUpdFullInv f m4 /\ Mem.unchanged_on (fun b _ => b <> lb_ttmr (fb_lg f) /\ b <> lb_tupd (fb_lg f) /\ lu_fb_W f b 0) m3 m4).
  { destruct (linkorder_resolves_internal lp LU.prog LU._level_set_transition LU.f_level_set_transition LO_lu f_dm_lst) as [bl [Hsl Hfl]].
    inv Hc3; match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_fn in He; [| exact Hsl | do 3 eexists; reflexivity]; subst end.
    match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => cbn [Genv.find_funct] in Hfp; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|Hn]; [| exfalso; exact (Hn eq_refl)]; rewrite Hfl in Hfp; inv Hfp end.
    f_ev_args.
    destruct (op_full70_level_set_transition_preserves lp f (Int.repr 30) (Vint Int.zero) m3 _ m4 _ Hm (or_introl eq_refl) Hv3 Hfi3 ltac:(eassumption)) as (_ & Hfi4 & Hu3).
    exact (conj Hfi4 Hu3). }
  destruct Hf3 as [Hfi4 Hu3]; pose proof (f_val_unch f _ _ _ Hv3 Hu3) as Hv4.
  destruct (linkorder_resolves_internal lp LU.prog LU._warp_special LU.f_warp_special LO_lu f_dm_ws) as [bw [Hsw Hfw]].
  inv Hc4; match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_fn in He; [| exact Hsw | do 3 eexists; reflexivity]; subst end.
  match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => cbn [Genv.find_funct] in Hfp; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|Hn]; [| exfalso; exact (Hn eq_refl)]; rewrite Hfw in Hfp; inv Hfp end.
  match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [Cop.classify_fun typeof] in Hcf; inv Hcf end.
  match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end.
  match goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He; [| match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end] end.
  rewrite Harg in *; match goal with E : Some _ = Some _ |- _ => inv E end.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof] in Hc; inv Hc end.
  destruct (op_full70_warp_special_preserves lp f arg m4 _ m' _ H70 Hm Hv4 Hfi4 ltac:(eassumption)) as (_ & _ & Hfi' & Hu4).
  exact (conj Hfi' (f_val_unch f _ _ _ Hv4 Hu4)).
Qed.

(* 3. COMPLETE `play_mode_paused` Closure (ALL 3 Branches, 0 Callee Hyps!) *)
Theorem op_full70_play_mode_paused_full :
  forall lp (f : LvlUpdFullBlocks) m t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) (fb_save f) (fb_bm f) (fb_pool f) ->
    LvlUpdFullBlocksMatch (globalenv lp) f ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) ->
    LvlUpdFullInv f m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal LU.f_play_mode_paused) nil t m' vr ->
    LvlUpdFullInv f m'.
Proof.
  intros lp f m t m' vr H70 Habi Hm Hv Hfi Hfc.
  assert (LO_lu : linkorder LU.prog lp) by f_lo_tu H70.
  assert (LO_im : linkorder IM.prog lp) by (apply jrb_full_70_LO_tu; [exact H70 | unfold jrb_full_70_tus, jrb_full_tus, jrb_full_ng37, jrb_full_ng37_named; apply in_or_app; left; apply in_or_app; right; cbn [map snd]; repeat (first [apply in_eq | apply in_cons])]).
  assert (LO_si : linkorder SI.prog lp) by exact (jrb_full70_LO_sound_init lp H70).
  destruct (lo_resolves_symbol LU.prog lp LU._gCameraMovementFlags (Gvar LU.v_gCameraMovementFlags) LO_lu ltac:(vm_compute; reflexivity)) as [b_cm Scm].
  destruct (lo_resolves_symbol LU.prog lp LU._gSavedCourseNum (Gvar LU.v_gSavedCourseNum) LO_lu ltac:(vm_compute; reflexivity)) as [b_sc Ssc].
  pose proof (proj1 Hm) as (_&_&_&_&_&_&_&Sds&_).
  pose proof (lui_dbgsel_zero _ _ _ _ (lfi_ext _ _ Hfi)) as Hds0.
  unfold LU.f_play_mode_paused in Hfc; f_inv_fn Hfc.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ (Sreturn _)) _ _ _ _ |- _ =>
    eapply lu_seq_n in H; [| intros ? ? ? ? Hs;
      eapply lu_seq_n in Hs; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity];
      destruct Hs as (?&?&?&?&?&Hif0&_); inv Hif0; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end;
      [match goal with Hs' : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hs'; reflexivity end
      | match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
          eapply lu_seq_n in Hq; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity];
          destruct Hq as (?&?&?&?&?&Hif1&_); inv Hif1; match goal with Hb1 : Cop.bool_val _ _ _ = Some ?bb1 |- _ => destruct bb1 end;
          [match goal with Hq' : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
             eapply lu_seq_n in Hq'; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Hq' as (?&?&?&?&?&Hrest&_);
             eapply lu_seq_n in Hrest; [| intros ? ? ? ? Hs0; eapply lu_seq_n in Hs0; [| intros ? ? ? ? Hs1; inv Hs1; reflexivity]; destruct Hs0 as (?&?&?&?&?&Hs2&_); inv Hs2; reflexivity];
             destruct Hrest as (?&?&?&?&?&Hs3&_); inv Hs3; reflexivity end
          | match goal with Hq' : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
              eapply lu_seq_n in Hq'; [| intros ? ? ? ? Hs0; eapply lu_seq_n in Hs0; [| intros ? ? ? ? Hs1; inv Hs1; reflexivity]; destruct Hs0 as (?&?&?&?&?&Hif2&_); inv Hif2; match goal with Hb2 : Cop.bool_val _ _ _ = Some ?bb2 |- _ => destruct bb2 end; [match goal with Hc' : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc'; reflexivity end | match goal with Hr' : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in Hr'; [| intros ? ? ? ? Hs1; inv Hs1; reflexivity]; destruct Hr' as (?&?&?&?&?&Hrr&_); eapply lu_seq_n in Hrr; [| intros ? ? ? ? Hs1; inv Hs1; reflexivity]; destruct Hrr as (?&?&?&?&?&Hss&_); inv Hss; reflexivity end]];
              destruct Hq' as (?&?&?&?&?&Htail&_); eapply lu_seq_n in Htail; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Htail as (?&?&?&?&?&Hss&_); inv Hss; reflexivity end] end]];
    destruct H as (?&?&?&m_end&Hbody&Hret&_) end.
  assert (Hm_end : m_end = m') by (inv Hret; reflexivity); subst m_end.
  eapply lu_seq_n in Hbody; [| intros ? ? ? ? Hs; inv Hs; reflexivity].
  destruct Hbody as (?&?&?&m0&Hset1&Hif0&_); assert (Hm0 : m0 = m1) by (inv Hset1; reflexivity); subst m0.
  inv Hif0; match goal with Hb0 : Cop.bool_val _ _ _ = Some ?bb0 |- _ => destruct bb0 end.
  - (* Arm 0: set_menu_mode(1) *)
    match goal with Hc_smm : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ =>
      f_audio_call Hc_smm LO_im IM.prog IM._set_menu_mode IM.f_set_menu_mode f_dm_smm H70 Habi Hm Hv Hfi; f_ev_int_nb end.
  - (* Arm 1 or 2 *)
    match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
      eapply lu_seq_n in Hq; [| intros ? ? ? ? Hs; inv Hs; reflexivity];
      destruct Hq as (?&?&?&m0&Hset2&Hif1&_); assert (Hm0 : m0 = m1) by (inv Hset2; reflexivity); subst m0 end.
    inv Hif1; match goal with Hb1 : Cop.bool_val _ _ _ = Some ?bb1 |- _ => destruct bb1 end.
    + (* Arm 1: raise_background_noise(1); gCameraMovementFlags &= ~0x8000; set_play_mode(0) *)
      match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
        eapply lu_seq_n in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity];
        destruct H as (?&?&?&ma1&Hc_rbn&Hrest&_) end.
      match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
        eapply lu_seq_n in H; [| intros ? ? ? ? Hs; eapply lu_seq_n in Hs; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Hs as (?&?&?&?&?&Hs1&_); inv Hs1; reflexivity];
        destruct H as (?&?&?&ma2&Hcm&Hc_spm&_) end.
      assert (H1 : LvlUpdFullInv f ma1 /\ Mem.unchanged_on (lu_fb_W f) m1 ma1)
        by (f_audio_call Hc_rbn LO_si SI.prog SI._raise_background_noise SI.f_raise_background_noise f_dm_rbn H70 Habi Hm Hv Hfi; f_ev_int_nb).
      destruct H1 as [Hfi1 Hu1]; pose proof (f_val_unch f _ _ _ Hv Hu1) as Hv1.
      eapply lu_seq_n in Hcm; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hcm as (?&?&?&ma1'&Hst0&Hsa_cm&_).
      assert (Hm1' : ma1' = ma1) by (inv Hst0; reflexivity); subst ma1'.
      destruct (f_sassign_audio_short_preserves lp f LU._gCameraMovementFlags b_cm _ ma1 _ _ _ ma2 _ Hm ltac:(unfold lu_audio_av; simpl; tauto) Scm Hv1 Hfi1 Hsa_cm eq_refl) as (_&_&_&Hfi2&Hu2).
      pose proof (f_val_unch f _ _ _ Hv1 Hu2) as Hv2.
      inv Hc_spm; destruct (linkorder_resolves_internal _ _ _ _ LO_lu f_dm_spm) as [bs [Hss Hfs]];
      match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_fn in He; [| exact Hss | do 3 eexists; reflexivity]; subst end;
      match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => cbn [Genv.find_funct] in Hfp; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|Hn]; [| exfalso; exact (Hn eq_refl)]; rewrite Hfs in Hfp; inv Hfp end;
      f_ev_args;
      exact (proj2 (op_full70_set_play_mode_preserves lp f Int.zero ma2 _ m' _ H70 Hm (or_introl eq_refl) Hv2 Hfi2 ltac:(eassumption))).
    + (* Arm 2: gDebugLevelSelect = 0 -> initiate_warp(6,1,31,0); fade_into_special_warp(0,0); gSavedCourseNum=0; gCameraMovementFlags &= ~0x8000 *)
      match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
        eapply lu_seq_n in H; [| intros ? ? ? ? Hs; eapply lu_seq_n in Hs; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Hs as (?&?&?&?&?&Hif2&_); inv Hif2; match goal with Hb2 : Cop.bool_val _ _ _ = Some ?bb2 |- _ => destruct bb2 end; [match goal with Hc' : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc'; reflexivity end | match goal with Hr' : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in Hr'; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Hr' as (?&?&?&?&?&Hr&_); eapply lu_seq_n in Hr; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Hr as (?&?&?&?&?&Hss&_); inv Hss; reflexivity end]];
        destruct H as (?&?&?&ma3&Hblk&Hcm&_) end.
      eapply lu_seq_n in Hblk; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hblk as (?&?&?&m0&Hset4&Hif2&_).
      inv Hset4; match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_gld in He; [| exact Sds | reflexivity]; rewrite Hds0 in He; inv He end.
      inv Hif2; match goal with Hb2 : Cop.bool_val _ _ _ = Some ?bb2 |- _ => destruct bb2 end;
        [exfalso; match goal with Ht4 : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Ht4; [rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
         match goal with Hb : Cop.bool_val _ _ _ = Some true |- _ => cbn [Cop.bool_val typeof] in Hb; discriminate Hb end |].
      match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
        eapply lu_seq_n in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct H as (?&?&?&ma1&Hc_iw&Hrest&_) end.
      match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
        eapply lu_seq_n in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct H as (?&?&?&ma2&Hc_fsw&Hsa_sc&_) end.
      assert (H1 : LvlUpdFullInv f ma1 /\ Mem.unchanged_on (fun b _ => b <> lb_wdest (fb_lg f) /\ lu_fb_W f b 0) m0 ma1).
      { inv Hc_iw; destruct (linkorder_resolves_internal _ _ _ _ LO_lu f_dm_iw) as [bi [Hsi Hfiw]];
        match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_fn in He; [| exact Hsi | do 3 eexists; reflexivity]; subst end;
        match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => cbn [Genv.find_funct] in Hfp; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|Hn]; [| exfalso; exact (Hn eq_refl)]; rewrite Hfiw in Hfp; inv Hfp end;
        f_ev_args;
        exact (op_full70_initiate_warp_preserves lp f (Int.repr 6) (Int.repr 1) (Int.repr 31) Int.zero m0 _ ma1 _ H70 Habi Hm Hv ltac:(intro E; change (Int.unsigned (Int.zero_ext 8 (Int.repr 6))) with 6 in E; lia) Hfi ltac:(eassumption)). }
      destruct H1 as [Hfi1 Hu1]; pose proof (f_val_unch f _ _ _ Hv Hu1) as Hv1.
      assert (Hf2 : LvlUpdFullInv f ma2 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block ma2 b)).
      { inv Hc_fsw; destruct (linkorder_resolves_internal _ _ _ _ LO_lu f_dm_fsw) as [bw [Hsw Hfw]];
        match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_fn in He; [| exact Hsw | do 3 eexists; reflexivity]; subst end;
        match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => cbn [Genv.find_funct] in Hfp; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|Hn]; [| exfalso; exact (Hn eq_refl)]; rewrite Hfw in Hfp; inv Hfp end;
        f_ev_args;
        exact (op_full70_fade_into_special_warp_preserves lp f Int.zero Int.zero ma1 _ ma2 _ H70 Habi Hm Hv1 Hfi1 ltac:(eassumption)). }
      destruct Hf2 as [Hfi2 Hv2].
      destruct (f_sassign_audio_short_preserves lp f LU._gSavedCourseNum b_sc _ ma2 _ _ _ ma3 _ Hm ltac:(unfold lu_audio_av; simpl; tauto) Ssc Hv2 Hfi2 Hsa_sc eq_refl) as (_&_&_&Hfi3&Hu3).
      pose proof (f_val_unch f _ _ _ Hv2 Hu3) as Hv3.
      eapply lu_seq_n in Hcm; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hcm as (?&?&?&ma3'&Hst0&Hsa_cm&_).
      assert (Hm3' : ma3' = ma3) by (inv Hst0; reflexivity); subst ma3'.
      exact (proj1 (proj2 (proj2 (proj2 (f_sassign_audio_short_preserves lp f LU._gCameraMovementFlags b_cm _ ma3 _ _ _ m' _ Hm ltac:(unfold lu_audio_av; simpl; tauto) Scm Hv3 Hfi3 Hsa_cm eq_refl))))).
Qed.

(* 4. `play_mode_frame_advance`, `warp_area_idle`, & `basic_update` *)
Theorem op_full70_play_mode_frame_advance_full :
  forall lp (f : LvlUpdFullBlocks) m t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) (fb_save f) (fb_bm f) (fb_pool f) ->
    LvlUpdFullBlocksMatch (globalenv lp) f ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) ->
    LvlUpdFullInv f m ->
    (forall m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal LU.f_play_mode_normal) nil t0 m1 vr1 ->
       LvlUpdFullInv f m1) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal LU.f_play_mode_frame_advance) nil t m' vr ->
    LvlUpdFullInv f m'.
Proof.
  intros lp f m t m' vr H70 Habi Hm Hv Hfi Hpmn Hfc.
  assert (LO_lu : linkorder LU.prog lp) by f_lo_tu H70.
  assert (LO_si : linkorder SI.prog lp) by exact (jrb_full70_LO_sound_init lp H70).
  destruct (lo_resolves_symbol LU.prog lp LU._gCameraMovementFlags (Gvar LU.v_gCameraMovementFlags) LO_lu ltac:(vm_compute; reflexivity)) as [b_cm Scm].
  unfold LU.f_play_mode_frame_advance in Hfc; f_inv_fn Hfc.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ (Sreturn _)) _ _ _ _ |- _ =>
    eapply lu_seq_n in H; [| intros ? ? ? ? Hs;
      eapply lu_seq_n in Hs; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Hs as (?&?&?&?&?&Hs1&_);
      eapply lu_seq_n in Hs1; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Hs1 as (?&?&?&?&?&Hif1&_);
      inv Hif1; match goal with Hb1 : Cop.bool_val _ _ _ = Some ?bb1 |- _ => destruct bb1 end;
      [match goal with Hq' : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
         eapply lu_seq_n in Hq'; [| intros ? ? ? ? Hs0; eapply lu_seq_n in Hs0; [| intros ? ? ? ? Hs1; inv Hs1; reflexivity]; destruct Hs0 as (?&?&?&?&?&Hs2&_); inv Hs2; reflexivity];
         destruct Hq' as (?&?&?&?&?&Hsc&_); inv Hsc; reflexivity end
      | match goal with Hq' : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
          eapply lu_seq_n in Hq'; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Hq' as (?&?&?&?&?&Hs1&_);
          eapply lu_seq_n in Hs1; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Hs1 as (?&?&?&?&?&Hif2&_);
          inv Hif2; match goal with Hb2 : Cop.bool_val _ _ _ = Some ?bb2 |- _ => destruct bb2 end;
          [match goal with Hq'' : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
             eapply lu_seq_n in Hq''; [| intros ? ? ? ? Hs0; eapply lu_seq_n in Hs0; [| intros ? ? ? ? Hs1; inv Hs1; reflexivity]; destruct Hs0 as (?&?&?&?&?&Hs2&_); inv Hs2; reflexivity];
             destruct Hq'' as (?&?&?&?&?&Hr&_); eapply lu_seq_n in Hr; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Hr as (?&?&?&?&?&Hsc&_); inv Hsc; reflexivity end
          | match goal with Hq'' : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
              eapply lu_seq_n in Hq''; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Hq'' as (?&?&?&?&?&Hsa&_); inv Hsa; reflexivity end] end]];
    destruct H as (?&?&?&m_end&Hbody&Hret&_) end.
  assert (Hm_end : m_end = m') by (inv Hret; reflexivity); subst m_end.
  eapply lu_seq_n in Hbody; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hbody as (?&?&?&m0&Hs1&Hrest&_); assert (Hm0 : m0 = m1) by (inv Hs1; reflexivity); subst m0.
  eapply lu_seq_n in Hrest; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hrest as (?&?&?&m0&Hs2&Hif1&_); assert (Hm0 : m0 = m1) by (inv Hs2; reflexivity); subst m0.
  inv Hif1; match goal with Hb1 : Cop.bool_val _ _ _ = Some ?bb1 |- _ => destruct bb1 end.
  - (* buttonPressed & 0x0400: clear 0x8000, play_mode_normal() *)
    match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
      eapply lu_seq_n in H; [| intros ? ? ? ? Hs; eapply lu_seq_n in Hs; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Hs as (?&?&?&?&?&Hs0&_); inv Hs0; reflexivity];
      destruct H as (?&?&?&ma1&Hcm&Hc_n&_) end.
    eapply lu_seq_n in Hcm; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hcm as (?&?&?&m0&Hst0&Hsa&_).
    assert (Hm0 : m0 = m1) by (inv Hst0; reflexivity); subst m0.
    destruct (f_sassign_audio_short_preserves lp f LU._gCameraMovementFlags b_cm _ m1 _ _ _ ma1 _ Hm ltac:(unfold lu_audio_av; simpl; tauto) Scm Hv Hfi Hsa eq_refl) as (_&_&_&Hfi1&Hu1).
    pose proof (f_val_unch f _ _ _ Hv Hu1) as Hv1.
    inv Hc_n; destruct (linkorder_resolves_internal _ _ _ _ LO_lu f_dm_pmn) as [bn [Hsn Hfn]];
    match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_fn in He; [| exact Hsn | do 3 eexists; reflexivity]; subst end;
    match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => cbn [Genv.find_funct] in Hfp; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|Hn]; [| exfalso; exact (Hn eq_refl)]; rewrite Hfn in Hfp; inv Hfp end;
    f_ev_args; exact (Hpmn ma1 _ m' _ Hv1 Hfi1 ltac:(eassumption)).
  - match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
      eapply lu_seq_n in Hq; [| intros ? ? ? ? Hs; inv Hs; reflexivity];
      destruct Hq as (?&?&?&m0&Hs3&Hr2&_); assert (Hm0 : m0 = m1) by (inv Hs3; reflexivity); subst m0 end.
    eapply lu_seq_n in Hr2; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hr2 as (?&?&?&m0&Hs4&Hif2&_).
    assert (Hm0 : m0 = m1) by (inv Hs4; reflexivity); subst m0.
    inv Hif2; match goal with Hb2 : Cop.bool_val _ _ _ = Some ?bb2 |- _ => destruct bb2 end.
    + (* buttonPressed & 0x1000: clear 0x8000, raise_background_noise(1), set_play_mode(0) *)
      match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
        eapply lu_seq_n in H; [| intros ? ? ? ? Hs; eapply lu_seq_n in Hs; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Hs as (?&?&?&?&?&Hs0&_); inv Hs0; reflexivity];
        destruct H as (?&?&?&ma1&Hcm&Hrr&_) end.
      match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
        eapply lu_seq_n in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct H as (?&?&?&ma2&Hc_rbn&Hc_spm&_) end.
      eapply lu_seq_n in Hcm; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hcm as (?&?&?&m0&Hst0&Hsa&_).
      assert (Hm0 : m0 = m1) by (inv Hst0; reflexivity); subst m0.
      destruct (f_sassign_audio_short_preserves lp f LU._gCameraMovementFlags b_cm _ m1 _ _ _ ma1 _ Hm ltac:(unfold lu_audio_av; simpl; tauto) Scm Hv Hfi Hsa eq_refl) as (_&_&_&Hfi1&Hu1).
      pose proof (f_val_unch f _ _ _ Hv Hu1) as Hv1.
      assert (Hf2 : LvlUpdFullInv f ma2 /\ Mem.unchanged_on (lu_fb_W f) ma1 ma2)
        by (f_audio_call Hc_rbn LO_si SI.prog SI._raise_background_noise SI.f_raise_background_noise f_dm_rbn H70 Habi Hm Hv1 Hfi1; f_ev_int_nb).
      destruct Hf2 as [Hfi2 Hu2]; pose proof (f_val_unch f _ _ _ Hv1 Hu2) as Hv2.
      inv Hc_spm; destruct (linkorder_resolves_internal _ _ _ _ LO_lu f_dm_spm) as [bs [Hss Hfs]];
      match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_fn in He; [| exact Hss | do 3 eexists; reflexivity]; subst end;
      match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => cbn [Genv.find_funct] in Hfp; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|Hn]; [| exfalso; exact (Hn eq_refl)]; rewrite Hfs in Hfp; inv Hfp end;
      f_ev_args; exact (proj2 (op_full70_set_play_mode_preserves lp f Int.zero ma2 _ m' _ H70 Hm (or_introl eq_refl) Hv2 Hfi2 ltac:(eassumption))).
    + (* default: gCameraMovementFlags |= 0x8000 *)
      match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
        eapply lu_seq_n in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct H as (?&?&?&m0&Hst0&Hsa&_) end.
      assert (Hm0 : m0 = m1) by (inv Hst0; reflexivity); subst m0.
      exact (proj1 (proj2 (proj2 (proj2 (f_sassign_audio_short_preserves lp f LU._gCameraMovementFlags b_cm _ m1 _ _ _ m' _ Hm ltac:(unfold lu_audio_av; simpl; tauto) Scm Hv Hfi Hsa eq_refl))))).
Qed.

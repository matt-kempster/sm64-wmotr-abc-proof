(* OpTopLvlInitFull70M2.v -- `init_level` full composition (split from 70M). *)
From Coq Require Import Bool ZArith List Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Floats Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario object_list_processor save_file surface_collision area
  level_update game_init debug audio_external sound_init ingame_menu camera.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpTopInit70 OpTopROTables70 OpTopMarioGeoInputsA OpTopMarioGeoInputsB OpTopSave40NoBlk70 OpTopLvlInitFull70A OpTopLvlInitFull70B OpTopLvlInitFull70C OpTopLvlInitFull70D OpTopLvlInitFull70E OpTopLvlInitFull70F OpTopLvlInitFull70G OpTopLvlInitFull70H OpTopLvlInitFull70I OpTopLvlInitFull70J OpTopLvlInitFull70K OpTopLvlInitFull70L OpTopLvlInitFull70L2 OpTopLvlInitFull70L3 OpTopLvlInitFull70M OpUnified0xAInvariant OpTopActionClosureRawA OpSaveFileRestA.
Local Open Scope Z_scope.
Local Opaque level_update.prog area.prog audio_external.prog sound_init.prog
  ingame_menu.prog save_file.prog camera.prog prog_comp_env.
Module LU := level_update. Module AR := area. Module AE := audio_external.
Module SI := sound_init. Module IM := ingame_menu. Module SF := save_file.
Module CM := camera. Module M := mario.

Local Lemma m2_store_ne_wd :
  forall lp (f : LvlUpdFullBlocks) id b ch o v ma mb z,
    Genv.find_symbol (globalenv lp) LU._sWarpDest = Some (lb_wdest (fb_lg f)) ->
    Genv.find_symbol (globalenv lp) id = Some b -> id <> LU._sWarpDest ->
    Mem.valid_block ma (lb_wdest (fb_lg f)) -> Mem.store ch ma b o v = Some mb ->
    Mem.load Mint8unsigned mb (lb_wdest (fb_lg f)) z = Mem.load Mint8unsigned ma (lb_wdest (fb_lg f)) z.
Proof.
  intros lp f id b ch o v ma mb z Swd Hs Hid Hvb Hst.
  assert (Hnb : b <> lb_wdest (fb_lg f)) by (eapply Genv.global_addresses_distinct; [exact Hid | exact Hs | exact Swd]).
  assert (Hu : Mem.unchanged_on (fun b0 _ => b0 = lb_wdest (fb_lg f)) ma mb)
    by (eapply Mem.store_unchanged_on; [exact Hst | intros i _ E; exact (Hnb E)]).
  destruct (Mem.load Mint8unsigned ma (lb_wdest (fb_lg f)) z) eqn:L;
    [eapply Mem.load_unchanged_on; [exact Hu | intros; reflexivity | exact L] |].
  destruct (Mem.load Mint8unsigned mb (lb_wdest (fb_lg f)) z) eqn:L1; [| reflexivity].
  exfalso; pose proof (Mem.load_valid_access _ _ _ _ _ L1) as [Hp Hal].
  destruct (Mem.valid_access_load ma Mint8unsigned (lb_wdest (fb_lg f)) z) as [vl Lv0];
    [split; [intros x Hx; exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu _ x Cur Readable eq_refl Hvb) (Hp x Hx)) | exact Hal]
    | rewrite Lv0 in L; discriminate].
Qed.

Local Ltac m2_inv_asgn :=
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Ha;
    [match goal with H : access_mode _ = By_value _ |- _ => cbn [access_mode typeof tshort tschar] in H; inv H end
    | first [ match goal with H : access_mode _ = _ |- _ => cbn [access_mode typeof tshort tschar] in H; discriminate H end
            | match goal with H : _ = By_value _ |- _ => cbn [access_mode typeof tshort tschar] in H; discriminate H end
            | match goal with H : store_bitfield _ _ _ _ _ _ _ |- _ => inv H end
            | match goal with H : _ = OK (_, Full) |- _ => discriminate H end
            | match goal with H : type_is_volatile _ = true |- _ => cbn [type_is_volatile typeof tshort tschar] in H; discriminate H end ] ..] end.

Local Ltac m2_ev_wd Swd Hwd_co Hfo :=
  match goal with He : eval_expr _ _ _ _ (Efield (Evar LU._sWarpDest _) _ tuchar) _ |- _ =>
    inv He; match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
      inv Hl; [| solve [match goal with Ht : typeof _ = Tunion _ _ |- _ => cbn [typeof] in Ht; discriminate Ht end]] end;
    match goal with Ht : typeof (Evar LU._sWarpDest _) = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end;
    match goal with Hev : eval_expr _ _ _ _ (Evar LU._sWarpDest _) _ |- _ =>
      inv Hev; match goal with Hl2 : eval_lvalue _ _ _ _ (Evar LU._sWarpDest _) _ _ _ |- _ =>
        inv Hl2; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate
                 | rewrite Swd in *; match goal with E : Some _ = Some _ |- _ => inv E end] end;
      match goal with Hd0 : deref_loc _ _ _ _ _ _ |- _ =>
        inv Hd0; try (match goal with Ha : access_mode _ = _ |- _ => cbn [access_mode typeof] in Ha; discriminate Ha end) end end;
    match goal with Hg : _ ! LU._WarpDest = Some _ |- _ => assert_fails (constr_eq Hg Hwd_co); rewrite Hwd_co in Hg; inv Hg end;
    match goal with Hf : field_offset _ _ _ = OK _ |- _ => assert_fails (constr_eq Hf Hfo); rewrite Hfo in Hf; inv Hf end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; apply l3_deref_u8 in Hd end end.

(* 4. `init_level` Full Composition (Reusing `70B.op_full70_jrb_entry_establishes_a1_active`) *)
Theorem op_full70_init_level_full :
  forall lp (f : LvlUpdFullBlocks) b_gms m t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) (fb_save f) (fb_bm f) (fb_pool f) ->
    LvlUpdFullBlocksMatch (globalenv lp) f -> Genv.find_symbol (globalenv lp) LU._gMarioState = Some b_gms ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) -> LvlUpdFullInv f m ->
    (* WARP_NODE_CREDITS_MIN = 248: warp_credits unreachable *)
    (forall wt wl wa wn,
       Mem.load Mint8unsigned m (lb_wdest (fb_lg f)) 0 = Some (Vint wt) ->
       Mem.load Mint8unsigned m (lb_wdest (fb_lg f)) 1 = Some (Vint wl) ->
       Mem.load Mint8unsigned m (lb_wdest (fb_lg f)) 2 = Some (Vint wa) ->
       Mem.load Mint8unsigned m (lb_wdest (fb_lg f)) 3 = Some (Vint wn) ->
       wt = Int.zero \/ Int.unsigned wn < 248) ->
    (* warp_level (nodeId < 248; warp_credits ruled out by Hnocred) *)
    (forall m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal LU.f_warp_level) nil t0 m1 vr1 ->
       LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (* fresh entry callees *)
    (forall m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal AR.f_load_mario_area) nil t0 m1 vr1 ->
       LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (forall m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal M.f_init_mario) nil t0 m1 vr1 ->
       LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (forall cam_p m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal CM.f_reset_camera) [cam_p] t0 m1 vr1 ->
       LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (forall pm act a2 m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal M.f_set_mario_action) [pm; Vint act; Vint a2] t0 m1 vr1 ->
       LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (forall p1 p2 p3 m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal SI.f_set_background_music) [p1; p2; p3] t0 m1 vr1 ->
       LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal LU.f_init_level) nil t m' vr ->
    LvlUpdFullInv f m' /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof.
  intros lp f b_gms m t m' vr H70 Habi Hm Sgms Hv Hfi Hnocred Hwl Hlmd Him Hrc Hsma Hbgm Hfc.
  pose proof Hm as ((Sm&Sdm&Sca&Swd&_&Stt&_&Sds&Scr&_&_&Sdw&_)&_).
  assert (LO_lu : linkorder LU.prog lp) by h_lo H70; assert (LO_ar : linkorder AR.prog lp) by h_lo H70.
  assert (LO_m : linkorder M.prog lp) by h_lo H70; assert (LO_cm : linkorder CM.prog lp) by h_lo H70.
  assert (LO_si : linkorder SI.prog lp) by h_lo H70; assert (LO_sf : linkorder SF.prog lp) by h_lo H70.
  assert (LO_ae : linkorder AE.prog lp) by h_lo H70.
  pose proof (lu_fb_W_disj (globalenv lp) f lu_audio_av Hm lu_audio_av_notin_protected) as Hgd_aud.
  pose proof (lu_fb_W_disj (globalenv lp) f lu_ext_av Hm lu_ext_av_notin_protected) as Hgd_ext.
  destruct (lo_resolves_symbol LU.prog lp LU._D_80339EE0 (Gvar LU.v_D_80339EE0) LO_lu ltac:(vm_compute; reflexivity)) as [b_ee See].
  destruct (lo_resolves_symbol LU.prog lp LU._gHudDisplay (Gvar LU.v_gHudDisplay) LO_lu ltac:(vm_compute; reflexivity)) as [b_hd Shd].
  destruct (lo_resolves_symbol LU.prog lp LU._sTimerRunning (Gvar LU.v_sTimerRunning) LO_lu ltac:(vm_compute; reflexivity)) as [b_tr Str].
  destruct (linkorder_resolves_internal lp LU.prog LU._set_play_mode LU.f_set_play_mode LO_lu ltac:(vm_compute; reflexivity)) as [b_sp [Ssp Hfsp]].
  destruct (linkorder_resolves_internal lp LU.prog LU._warp_level LU.f_warp_level LO_lu ltac:(vm_compute; reflexivity)) as [b_wl [Swl Hfwl]].
  destruct (lo_resolves_symbol AR.prog lp AR._load_mario_area (Gfun (Internal AR.f_load_mario_area)) LO_ar ltac:(vm_compute; reflexivity)) as [b_lm Slm].
  assert (Hflm : Genv.find_funct_ptr (globalenv lp) b_lm = Some (Internal AR.f_load_mario_area))
    by exact (tmi_linkorder_fun AR.prog lp AR._load_mario_area AR.f_load_mario_area LO_ar ltac:(vm_compute; reflexivity) b_lm Slm).
  destruct (lo_resolves_symbol M.prog lp M._init_mario (Gfun (Internal M.f_init_mario)) LO_m ltac:(vm_compute; reflexivity)) as [b_im Sim].
  assert (Hfim : Genv.find_funct_ptr (globalenv lp) b_im = Some (Internal M.f_init_mario))
    by exact (tmi_linkorder_fun M.prog lp M._init_mario M.f_init_mario LO_m ltac:(vm_compute; reflexivity) b_im Sim).
  destruct (lo_resolves_symbol CM.prog lp CM._reset_camera (Gfun (Internal CM.f_reset_camera)) LO_cm ltac:(vm_compute; reflexivity)) as [b_rc Src].
  assert (Hfrc : Genv.find_funct_ptr (globalenv lp) b_rc = Some (Internal CM.f_reset_camera))
    by exact (tmi_linkorder_fun CM.prog lp CM._reset_camera CM.f_reset_camera LO_cm ltac:(vm_compute; reflexivity) b_rc Src).
  destruct (lo_resolves_symbol M.prog lp M._set_mario_action (Gfun (Internal M.f_set_mario_action)) LO_m ltac:(vm_compute; reflexivity)) as [b_sm Ssm].
  assert (Hfsm : Genv.find_funct_ptr (globalenv lp) b_sm = Some (Internal M.f_set_mario_action))
    by exact (tmi_linkorder_fun M.prog lp M._set_mario_action M.f_set_mario_action LO_m ltac:(vm_compute; reflexivity) b_sm Ssm).
  destruct (lo_resolves_symbol SF.prog lp SF._save_file_exists (Gfun (Internal SF.f_save_file_exists)) LO_sf ltac:(vm_compute; reflexivity)) as [b_se Sse].
  assert (Hfse : Genv.find_funct_ptr (globalenv lp) b_se = Some (Internal SF.f_save_file_exists))
    by exact (tmi_linkorder_fun SF.prog lp SF._save_file_exists SF.f_save_file_exists LO_sf ltac:(vm_compute; reflexivity) b_se Sse).
  destruct (lo_resolves_symbol AR.prog lp AR._play_transition (Gfun (Internal AR.f_play_transition)) LO_ar ltac:(vm_compute; reflexivity)) as [b_pt Spt].
  assert (Hfpt : Genv.find_funct_ptr (globalenv lp) b_pt = Some (Internal AR.f_play_transition))
    by exact (tmi_linkorder_fun AR.prog lp AR._play_transition AR.f_play_transition LO_ar ltac:(vm_compute; reflexivity) b_pt Spt).
  destruct (lo_resolves_symbol SI.prog lp SI._set_background_music (Gfun (Internal SI.f_set_background_music)) LO_si ltac:(vm_compute; reflexivity)) as [b_bm Sbm_f].
  assert (Hfbm : Genv.find_funct_ptr (globalenv lp) b_bm = Some (Internal SI.f_set_background_music))
    by exact (tmi_linkorder_fun SI.prog lp SI._set_background_music SI.f_set_background_music LO_si ltac:(vm_compute; reflexivity) b_bm Sbm_f).
  destruct (lo_resolves_symbol AE.prog lp AE._sound_banks_disable (Gfun (Internal AE.f_sound_banks_disable)) LO_ae ltac:(vm_compute; reflexivity)) as [b_sd Ssd].
  assert (Hfsd : Genv.find_funct_ptr (globalenv lp) b_sd = Some (Internal AE.f_sound_banks_disable))
    by exact (tmi_linkorder_fun AE.prog lp AE._sound_banks_disable AE.f_sound_banks_disable LO_ae ltac:(vm_compute; reflexivity) b_sd Ssd).
  destruct (k_wd_fields lp H70) as (wd_co&Hwd_co&Hwd_ft&_&Hwd_fn).
  destruct (l_fo_ok LU.prog lp LU._HudDisplay LU._flags 10 LO_lu ltac:(vm_cast_no_check (eq_refl true))) as (hd_co&Hhd_co&_&Hhd_flg).
  pose proof op_full70_jrb_entry_establishes_a1_active as _Hentry_ref.
  unfold LU.f_init_level in Hfc; m_inv_fn Hfc;
  match goal with H : LvlUpdFullInv f ?mm |- _ => try (rename mm into m) end.
  (* Step 1: val4 = 0; set_play_mode(0) *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._val4 _) _) _ _ _ _ |- _ =>
    eapply lu_seq_n in Hsq; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hsq as (?&?&?&m0&Hv4&Hr0&_) end.
  assert (Hm0_eq : m0 = m) by (inv Hv4; reflexivity); rewrite Hm0_eq in *; clear Hm0_eq m0.
  eapply lu_seq_n in Hr0; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hr0 as (?&?&?&m1&Hc1&Hr1&_).
  m_call Hc1 Ssp Hfsp; match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in H; subst end;
  match goal with H : Cop.sem_cast (Vint (Int.repr 0)) _ tshort _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tshort tint Archi.ptr64] in H; inv H end.
  destruct (op_full70_set_play_mode_preserves lp f (Int.sign_ext 16 (Int.repr 0)) m _ m1 _ H70 Hm ltac:(unfold is_valid_play_mode; left; vm_compute; reflexivity) Hv Hfi ltac:(eassumption)) as [_ Hfi1].
  assert (H1_extra : (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b) /\
                     (forall z, Mem.load Mint8unsigned m1 (lb_wdest (fb_lg f)) z = Mem.load Mint8unsigned m (lb_wdest (fb_lg f)) z)).
  { destruct (lo_resolves_symbol LU.prog lp LU._D_80339ECA (Gvar LU.v_D_80339ECA) LO_lu ltac:(vm_compute; reflexivity)) as [b_d Sd].
    destruct (op_full70_set_play_mode_step lp (lb_mode (fb_lg f)) b_d _ m _ m1 _ Sm Sd ltac:(eassumption)) as (_&_&Hu0).
    split; [intros b o Hw; exact (Plt_Ple_trans _ _ _ (Hv b o Hw) (Mem.unchanged_on_nextblock _ _ _ Hu0)) |].
    intro z.
    assert (Hne1 : lb_wdest (fb_lg f) <> lb_mode (fb_lg f)) by (eapply Genv.global_addresses_distinct; [| exact Swd | exact Sm]; vm_compute; discriminate).
    assert (Hne2 : lb_wdest (fb_lg f) <> b_d) by (eapply Genv.global_addresses_distinct; [| exact Swd | exact Sd]; vm_compute; discriminate).
    destruct (Mem.load Mint8unsigned m (lb_wdest (fb_lg f)) z) eqn:L;
      [eapply Mem.load_unchanged_on; [exact Hu0 | intros; exact (conj Hne1 Hne2) | exact L] |].
    destruct (Mem.load Mint8unsigned m1 (lb_wdest (fb_lg f)) z) eqn:L1; [| reflexivity].
    exfalso; pose proof (Mem.load_valid_access _ _ _ _ _ L1) as [Hp Hal].
    destruct (Mem.valid_access_load m Mint8unsigned (lb_wdest (fb_lg f)) z) as [vl Lv0];
      [split; [intros ox Hx; exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu0 _ ox Cur Readable (conj Hne1 Hne2) (Hv (lb_wdest (fb_lg f)) 0 ltac:(h_in_prot))) (Hp ox Hx)) | exact Hal]
      | rewrite Lv0 in L; discriminate]. }
  destruct H1_extra as [Hv1 Hwd_eq1].
  (* Step 2: sDelayedWarpOp = 0 *)
  eapply lu_seq_n in Hr1; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hr1 as (?&?&?&m2&Hdw&Hr2&_).
  assert (Hst2 : LvlUpdFullInv f m2 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m2 b) /\
               (forall z, Mem.load Mint8unsigned m2 (lb_wdest (fb_lg f)) z = Mem.load Mint8unsigned m1 (lb_wdest (fb_lg f)) z)).
  { inv Hdw; match goal with Hl : eval_lvalue _ _ _ _ (Evar LU._sDelayedWarpOp _) _ _ _ |- _ =>
      inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | rewrite Sdw in *; match goal with E : Some _ = Some _ |- _ => inv E end] end.
    m2_inv_asgn; match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in Hst; change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hst end.
    match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in He; subst end.
    match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tshort tint Archi.ptr64] in Hc; inv Hc end.
    match goal with Hst : Mem.store _ _ _ _ _ = Some _ |- _ =>
      replace (Int.sign_ext 16 (Int.repr 0)) with Int.zero in Hst by (vm_compute; reflexivity) end.
    destruct (m_store_dwop_zero_preserves lp f m1 m2 Hm Hv1 Hfi1 ltac:(eassumption)) as [Hf2 Hv2].
    exact (conj Hf2 (conj Hv2 (fun z => m2_store_ne_wd lp f LU._sDelayedWarpOp _ _ _ _ m1 m2 z Swd Sdw ltac:(vm_compute; discriminate) (Hv1 (lb_wdest (fb_lg f)) 0 ltac:(h_in_prot)) ltac:(eassumption)))). }
  destruct Hst2 as [Hfi2 [Hv2 Hwd_eq2]].
  (* Step 3: sTransitionTimer = 0 *)
  eapply lu_seq_n in Hr2; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hr2 as (?&?&?&m3&Htt&Hr3&_).
  assert (Htt_inv : LvlUpdFullInv f m3 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m3 b))
    by (eapply (h_sassign_ttmr_preserves lp f (Econst_int (Int.repr 0) tint)); [exact Hm | exact Hv2 | exact Hfi2 | left; reflexivity | exact Htt]).
  destruct Htt_inv as [Hfi3 Hv3].
  assert (Hwd_eq3 : forall z, Mem.load Mint8unsigned m3 (lb_wdest (fb_lg f)) z = Mem.load Mint8unsigned m2 (lb_wdest (fb_lg f)) z).
  { intro z; inv Htt; match goal with Hl : eval_lvalue _ _ _ _ (Evar LU._sTransitionTimer _) _ _ _ |- _ =>
      inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | rewrite Stt in *; match goal with E : Some _ = Some _ |- _ => inv E end] end.
    m2_inv_asgn; match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in Hst; exact (m2_store_ne_wd lp f LU._sTransitionTimer _ _ _ _ m2 m3 z Swd Stt ltac:(vm_compute; discriminate) (Hv2 (lb_wdest (fb_lg f)) 0 ltac:(h_in_prot)) Hst) end. }
  (* Step 4: D_80339EE0 = 0 *)
  eapply lu_seq_n in Hr3; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hr3 as (?&?&?&m4&Hee&Hr4&_).
  assert (Hst4 : LvlUpdFullInv f m4 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m4 b) /\
               (forall z, Mem.load Mint8unsigned m4 (lb_wdest (fb_lg f)) z = Mem.load Mint8unsigned m3 (lb_wdest (fb_lg f)) z)).
  { inv Hee; match goal with Hl : eval_lvalue _ _ _ _ (Evar LU._D_80339EE0 _) _ _ _ |- _ =>
      inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | rewrite See in *; match goal with E : Some _ = Some _ |- _ => inv E end] end.
    m2_inv_asgn; match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in Hst end.
    match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in He; subst end.
    match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tshort tint Archi.ptr64] in Hc; inv Hc end.
    match goal with Hst : Mem.store _ _ _ _ _ = Some _ |- _ =>
      assert (Hp4 : LvlUpdFullInv f m4 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m4 b))
        by (eapply (m_store_disj_preserves lp f LU._D_80339EE0); [exact Hm | vm_compute; reflexivity | exact See | | exact Hv3 | exact Hfi3 | exact Hst]; intro; exact I);
      destruct Hp4 as [Hf4' Hv4'];
      refine (conj Hf4' (conj Hv4' (fun z => _)));
      eapply m2_store_ne_wd; [exact Swd | exact See | vm_compute; discriminate | exact (Hv3 (lb_wdest (fb_lg f)) 0 ltac:(h_in_prot)) | exact Hst] end. }
  destruct Hst4 as [Hfi4 [Hvb4 Hwd_eq4]].
  (* Step 5: gHudDisplay.flags = (gCurrCreditsEntry == NULL ? 63 : 0) *)
  eapply lu_seq_n in Hr4; [| intros ? ? ? ? Hs;
    inv Hs; [| exfalso; match goal with Ha : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply l2_pure_exec in Ha; [contradiction | reflexivity] end];
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; reflexivity end].
  destruct Hr4 as (?&?&?&m5&Hhf&Hr5&_).
  assert (Hst5 : LvlUpdFullInv f m5 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m5 b) /\
               (forall z, Mem.load Mint8unsigned m5 (lb_wdest (fb_lg f)) z = Mem.load Mint8unsigned m4 (lb_wdest (fb_lg f)) z)).
  { inv Hhf; [| exfalso; match goal with Ha : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => eapply l2_pure_exec in Ha; [contradiction | reflexivity] end].
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield (Evar LU._gHudDisplay _) _ _) _) _ _ _ _ |- _ => inv Ha end.
    match goal with Hl : eval_lvalue _ _ _ _ (Efield (Evar LU._gHudDisplay _) _ _) _ _ _ |- _ => inv Hl; [| discriminate] end.
    match goal with Hg : eval_expr _ _ _ _ (Evar LU._gHudDisplay _) _ |- _ => inv Hg end.
    match goal with Hl2 : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
      inv Hl2; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | rewrite Shd in *; match goal with E : Some _ = Some _ |- _ => inv E end] end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; [match goal with Ha : access_mode _ = _ |- _ => cbn in Ha; discriminate Ha end | match goal with Ha : access_mode _ = _ |- _ => cbn in Ha; discriminate Ha end | ] end.
    match goal with Ht : typeof (Evar LU._gHudDisplay _) = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end.
    match goal with Hg : _ ! LU._HudDisplay = Some _ |- _ => assert_fails (constr_eq Hg Hhd_co); rewrite Hhd_co in Hg; inv Hg end.
    match goal with Hfo : field_offset _ LU._flags _ = OK _ |- _ => assert_fails (constr_eq Hfo Hhd_flg); rewrite Hhd_flg in Hfo; inv Hfo end.
    m2_inv_asgn; match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in Hst end.
    match goal with Hc : Cop.sem_cast ?vv _ _ _ = Some ?vc |- _ => destruct vv; cbn [Cop.sem_cast Cop.classify_cast typeof tshort tint Archi.ptr64] in Hc; try discriminate Hc; inv Hc end.
    match goal with Hp : exec_stmt _ _ _ _ m4 (Ssequence (Sset LU._t'24 _) _) _ _ ?mp _ |- _ =>
      assert (Hmp_eq : mp = m4) by
        (inv Hp; [match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end;
                  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
                    inv Hi; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb, Hx : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
                      destruct bb; inv Hx; reflexivity end end
                 | exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end]);
      rewrite Hmp_eq in *; clear Hmp_eq end.
    match goal with Hst : Mem.store _ _ _ _ _ = Some _ |- _ =>
      assert (Hp5 : LvlUpdFullInv f m5 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m5 b))
        by (eapply (m_store_disj_preserves lp f LU._gHudDisplay); [exact Hm | vm_compute; reflexivity | exact Shd | | exact Hvb4 | exact Hfi4 | exact Hst]; intro; exact I);
      destruct Hp5 as [Hf5' Hv5'];
      refine (conj Hf5' (conj Hv5' (fun z => _)));
      eapply m2_store_ne_wd; [exact Swd | exact Shd | vm_compute; discriminate | exact (Hvb4 (lb_wdest (fb_lg f)) 0 ltac:(h_in_prot)) | exact Hst] end. }
  destruct Hst5 as [Hfi5 [Hv5 Hwd_eq5]].
  (* Step 6: sTimerRunning = 0 *)
  eapply lu_seq_n in Hr5; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hr5 as (?&?&?&m6&Htr&Hr6&_).
  assert (Hst6 : LvlUpdFullInv f m6 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m6 b) /\
               (forall z, Mem.load Mint8unsigned m6 (lb_wdest (fb_lg f)) z = Mem.load Mint8unsigned m5 (lb_wdest (fb_lg f)) z)).
  { inv Htr; match goal with Hl : eval_lvalue _ _ _ _ (Evar LU._sTimerRunning _) _ _ _ |- _ =>
      inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | rewrite Str in *; match goal with E : Some _ = Some _ |- _ => inv E end] end.
    m2_inv_asgn; match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in Hst end.
    match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in He; subst end.
    match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end.
    match goal with Hst : Mem.store _ _ _ _ _ = Some _ |- _ =>
      assert (Hp6 : LvlUpdFullInv f m6 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m6 b))
        by (eapply (m_store_disj_preserves lp f LU._sTimerRunning); [exact Hm | vm_compute; reflexivity | exact Str | | exact Hv5 | exact Hfi5 | exact Hst]; intro; exact I);
      destruct Hp6 as [Hf6' Hv6'];
      refine (conj Hf6' (conj Hv6' (fun z => _)));
      eapply m2_store_ne_wd; [exact Swd | exact Str | vm_compute; discriminate | exact (Hv5 (lb_wdest (fb_lg f)) 0 ltac:(h_in_prot)) | exact Hst] end. }
  destruct Hst6 as [Hfi6 [Hv6 Hwd_eq6]].
  assert (Hwd_eq : forall z, Mem.load Mint8unsigned m6 (lb_wdest (fb_lg f)) z = Mem.load Mint8unsigned m (lb_wdest (fb_lg f)) z)
    by (intro z; rewrite Hwd_eq6, Hwd_eq5, Hwd_eq4, Hwd_eq3, Hwd_eq2; exact (Hwd_eq1 z)).
  (* Step 7: sWarpDest.type != 0 -> warp_level (nodeId < 248); else fresh entry *)
  eapply lu_seq_n in Hr6; [| intros ? ? ? ? Hs;
    inv Hs; [| exfalso; match goal with Ha : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Ha; contradiction end];
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
      inv Hi; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end;
      match goal with Hq : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => eapply l3_n_out_normal; [| exact Hq]; reflexivity end end].
  destruct Hr6 as (?&?&?&m7&H7_s&Hr7&_).
  assert (H7 : LvlUpdFullInv f m7 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m7 b)).
  { destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H7_s) as (vwt&?&Hewt&Hif_wt&_).
    destruct (lui_wdest_ok _ _ _ _ (lfi_ext _ _ Hfi6)) as (wt&wl&wa&wn&Lwt&Lwl&Lwa&Lwn&_).
    assert (Hvwt : vwt = Vint wt).
    { m2_ev_wd Swd Hwd_co Hwd_ft; match goal with Hd : Mem.load Mint8unsigned _ _ _ = Some vwt |- _ =>
        change (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr 0))) with 0 in Hd; rewrite Lwt in Hd; inv Hd; reflexivity end. }
    subst vwt; inv Hif_wt.
    match goal with He : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ => destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ He) as (?&?&?&?&?) end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._t'5 _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end.
    match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in Hc; subst end.
    match goal with Hs : Cop.sem_binary_operation _ One _ _ _ _ _ = Some _ |- _ =>
      cbn [Cop.sem_binary_operation Cop.sem_cmp Cop.classify_cmp typeof tuchar tint Archi.ptr64] in Hs; inv Hs end.
    destruct (Int.eq wt Int.zero) eqn:Ewt;
      match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ =>
        change (Cop.sem_cmp Cne (Vint wt) tuchar (Vint (Int.repr 0)) tint m6)
          with (Some (Val.of_bool (negb (Int.eq wt Int.zero)))) in Hb;
        rewrite Ewt in Hb; cbn [negb Val.of_bool Cop.bool_val] in Hb; inv Hb end;
      match goal with H : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ =>
        cbn [negb] in H; try (rewrite Int.eq_true in H); try (rewrite Ewt in H); cbn [negb] in H end.
    - (* Fresh entry: sWarpDest.type == 0 *)
      (* 7a. gPlayerSpawnInfos[0].areaIndex >= 0 -> load_mario_area(); init_mario() *)
      match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset LU._t'22 _) _) _) _ _ _ _ |- _ =>
        eapply lu_seq_n in Hsq; [| intros ? ? ? ? Hs; eapply l3_n_out_normal; [| exact Hs]; reflexivity];
        destruct Hsq as (?&?&?&m7a&Hpsi&H7b_r&_) end.
      assert (H7a : LvlUpdFullInv f m7a /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m7a b)).
      { destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hpsi) as (?&?&?&Hi&_);
        inv Hi; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end;
        [match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Scall None _ _) _) _ _ _ _ |- _ =>
           eapply lu_seq_n in Hq; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hq as (?&?&?&m7a0&Hc_lm&Hc_im&_);
           m_call Hc_lm Slm Hflm; destruct (Hlmd m6 _ m7a0 _ Hv6 Hfi6 ltac:(eassumption)) as [Hf0 Hv0];
           m_call Hc_im Sim Hfim; exact (Him m7a0 _ m7a _ Hv0 Hf0 ltac:(eassumption)) end
        | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; exact (conj Hfi6 Hv6) end]. }
      destruct H7a as [Hfi7a Hv7a].
      (* 7b. if (gCurrentArea != NULL) { reset_camera; ... save_file_exists; set_mario_action; } *)
      eapply lu_seq_n in H7b_r; [| intros ? ? ? ? Hs; eapply l3_n_out_normal; [| exact Hs]; reflexivity].
      destruct H7b_r as (?&?&?&m7b&Hca_s&H7c_r&_).
      assert (H7b : LvlUpdFullInv f m7b /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m7b b)).
      { destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hca_s) as (?&?&?&Hi&_);
        inv Hi; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end;
        [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; exact (conj Hfi7a Hv7a) end].
        match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset LU._t'20 _) _) _) _ _ _ _ |- _ =>
          eapply lu_seq_n in Hq; [| intros ? ? ? ? Hs; eapply l3_n_out_normal; [| exact Hs]; reflexivity];
          destruct Hq as (?&?&?&m7b0&Hrc_s&Hdm_s&_) end.
        destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hrc_s) as (?&?&?&Hrc1&_).
        destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hrc1) as (?&?&?&Hc_rc&_).
        m_call Hc_rc Src Hfrc; destruct (Hrc _ m7a _ m7b0 _ Hv7a Hfi7a ltac:(eassumption)) as [Hf_rc Hv_rc].
        destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hdm_s) as (?&?&Hedm&Hi_dm&_).
        eapply lu_ev_gld in Hedm; [| exact Sdm | reflexivity]; rewrite (lui_demo_null _ _ _ _ (lfi_ext _ _ Hf_rc)) in Hedm; inv Hedm.
        inv Hi_dm; match goal with He : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ => destruct (l_ev_t_ne_null _ _ _ _ _ _ He) as (?&Hp&Hz&_) end.
        rewrite PTree.gss in Hp; inv Hp; rewrite (Hz eq_refl) in *.
        match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => l2_bv Hb end.
        match goal with Hs : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l2_if Hs; rename Hs into Hds_s end.
        destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hds_s) as (?&?&Heds&Hi_ds&_).
        eapply lu_ev_gld in Heds; [| exact Sds | reflexivity]; rewrite (lui_dbgsel_zero _ _ _ _ (lfi_ext _ _ Hf_rc)) in Heds; inv Heds.
        inv Hi_ds; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb, Hx : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
          destruct bb; [rename Hx into Hma_q | inv Hx; exact (conj Hf_rc Hv_rc)] end.
        destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hma_q) as (?&?&?&Hma_s&_).
        destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hma_s) as (?&?&?&Hi_act&_).
        inv Hi_act; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb, Hx : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
          destruct bb; [rename Hx into Hsfe_q | inv Hx; exact (conj Hf_rc Hv_rc)] end.
        eapply lu_seq_n in Hsfe_q; [| intros ? ? ? ? Hs; eapply l3_n_out_normal; [| exact Hs]; reflexivity].
        destruct Hsfe_q as (?&?&?&m_sfe&Hse_s&Hif_se&_).
        destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hse_s) as (?&?&?&Hc_se&_).
        m_call Hc_se Sse Hfse.
        match goal with He : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
          inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
        match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in Hc; subst end.
        match goal with Hsub : Cop.sem_binary_operation _ Osub ?v18 _ (Vint (Int.repr 1)) _ _ = Some ?vs, Hcast : Cop.sem_cast ?vs _ tint _ = Some _ |- _ =>
          destruct v18; cbn [Cop.sem_binary_operation Cop.sem_sub Cop.classify_sub Cop.sem_binarith Cop.sem_cast Cop.classify_cast typeof tshort tint Archi.ptr64] in Hsub; try discriminate Hsub;
          inv Hsub; cbn [Cop.sem_cast Cop.classify_cast typeof tint Archi.ptr64] in Hcast; try discriminate Hcast; inv Hcast end.
        match goal with Hf0 : eval_funcall _ _ m7b0 (Internal SF.f_save_file_exists) _ _ m_sfe _ |- _ =>
          pose proof (op_full70_leaf_ext_frames lp (lu_fb_W f) H70 Hgd_ext _ _ _ _ _ Hv_rc ltac:(do 4 right; left; exact Hf0)) as Hu_se;
          assert (Hp_se : LvlUpdFullInv f m_sfe /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m_sfe b))
            by (eapply l_inv_unch_full; [exact H70 | exact Habi | exact Hm | exact Hfse | | exact Hv_rc | exact Hf_rc | exact Hu_se | exact Hf0]; repeat constructor);
          destruct Hp_se as [Hf_se Hv_se] end.
        inv Hif_se; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb, Hx : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
          destruct bb; [rename Hx into Hbr_t | rename Hx into Hbr_f] end.
        - destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hbr_t) as (?&?&?&Hc_sm&_).
          m_call Hc_sm Ssm Hfsm;
          repeat match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in H; subst end;
          repeat match goal with H : Cop.sem_cast (Vint _) _ tuint _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tuint tint Archi.ptr64] in H; inv H end;
          exact (Hsma _ _ _ m_sfe _ m7b _ Hv_se Hf_se ltac:(eassumption)).
        - eapply lu_seq_n in Hbr_f; [| intros ? ? ? ? Hs; eapply l3_n_out_normal; [| exact Hs]; reflexivity].
          destruct Hbr_f as (?&?&?&m_sm&Hsm_s&Hval4&_).
          assert (Hms : m7b = m_sm) by (inv Hval4; reflexivity); rewrite Hms in *; clear Hms m7b.
          destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hsm_s) as (?&?&?&Hc_sm&_).
          m_call Hc_sm Ssm Hfsm;
          repeat match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in H; subst end;
          repeat match goal with H : Cop.sem_cast (Vint _) _ tuint _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tuint tint Archi.ptr64] in H; inv H end;
          exact (Hsma _ _ _ m_sfe _ m_sm _ Hv_se Hf_se ltac:(eassumption)). }
      destruct H7b as [Hfi7b Hv7b].
      (* 7c. play_transition(...) *)
      eapply lu_seq_n in H7c_r; [| intros ? ? ? ? Hs; inv Hs;
        match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end;
        match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; reflexivity end].
      destruct H7c_r as (?&?&?&m7c&Hpt_s&H7d_r&_).
      assert (H7c : LvlUpdFullInv f m7c /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m7c b)).
      { inv Hpt_s; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb, Hx : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
          destruct bb; rename Hx into Hpt_c end;
        m_call Hpt_c Spt Hfpt;
        repeat match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in H; subst end;
        repeat match goal with H : Cop.sem_cast (Vint _) _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tshort tuchar tint Archi.ptr64] in H; inv H end;
        match goal with Hf0 : eval_funcall _ _ m7b (Internal AR.f_play_transition) _ _ m7c _ |- _ =>
          pose proof (op_full70_play_transition_frame_lu lp f m7b _ _ m7c _ H70 Hm Hv7b Hf0) as Hu_pt;
          eapply l_inv_unch_full; [exact H70 | exact Habi | exact Hm | exact Hfpt | | exact Hv7b | exact Hfi7b | exact Hu_pt | exact Hf0]; repeat constructor end. }
      destruct H7c as [Hfi7c Hv7c].
      (* 7d. if (gCurrDemoInput == NULL) set_background_music(...) *)
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H7d_r) as (?&?&?&Hi_bm&_).
      inv Hi_bm; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb, Hx : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
        destruct bb; [rename Hx into Hbm_q | inv Hx; exact (conj Hfi7c Hv7c)] end.
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hbm_q) as (?&?&?&Hq1&_).
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hq1) as (?&?&?&Hq2&_).
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hq2) as (?&?&?&Hq3&_).
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hq3) as (?&?&?&Hc_bm&_).
      m_call Hc_bm Sbm_f Hfbm; exact (Hbgm _ _ _ m7c _ m7 _ Hv7c Hfi7c ltac:(eassumption)).
    - (* Warp branch: sWarpDest.type != 0 -> Hnocred kills nodeId >= 248, leaving warp_level() *)
      cbn [negb Val.of_bool] in *.
      assert (Hwt_nz : wt <> Int.zero) by (intro E; rewrite E, Int.eq_true in Ewt; discriminate).
      rewrite Hwd_eq in Lwt, Lwl, Lwa, Lwn.
      destruct (Hnocred wt wl wa wn Lwt Lwl Lwa Lwn) as [E0 | Hlt248]; [exact (False_ind _ (Hwt_nz E0)) |].
      rewrite <- Hwd_eq in Lwn.
      match goal with Hq : exec_stmt _ _ _ _ _ (if negb (Int.eq Int.one Int.zero) then _ else _) _ _ _ _ |- _ =>
        replace (negb (Int.eq Int.one Int.zero)) with true in Hq by (vm_compute; reflexivity);
        destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hq) as (vwn&?&Hewn&Hif_wn&_) end.
      assert (Hvwn : vwn = Vint wn).
      { m2_ev_wd Swd Hwd_co Hwd_fn; match goal with Hd : Mem.load Mint8unsigned _ _ _ = Some vwn |- _ =>
          change (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr 3))) with 3 in Hd; rewrite Lwn in Hd; inv Hd; reflexivity end. }
      subst vwn; inv Hif_wn.
      match goal with He : eval_expr _ _ _ _ (Ebinop Oge _ _ _) _ |- _ =>
        inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._t'23 _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end.
      match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in Hc; subst end.
      match goal with Hs : Cop.sem_binary_operation _ Oge _ _ _ _ _ = Some _ |- _ =>
        change (Cop.sem_binary_operation (globalenv lp) Oge (Vint wn) (typeof (Etempvar LU._t'23 tuchar)) (Vint (Int.repr 248)) (typeof (Econst_int (Int.repr 248) tint)) m6)
          with (Some (Val.of_bool (Int.cmp Cge wn (Int.repr 248)))) in Hs; inv Hs end.
      assert (Hge_f : negb (Int.lt wn (Int.repr 248)) = false).
      { unfold Int.lt; destruct (zlt (Int.signed wn) (Int.signed (Int.repr 248))) as [|Hge]; [reflexivity |].
        exfalso; assert (Hs_wn : Int.signed wn = Int.unsigned wn)
          by (unfold Int.signed; destruct (zlt (Int.unsigned wn) Int.half_modulus); [reflexivity | change Int.half_modulus with 2147483648 in *; lia]).
        rewrite Hs_wn in Hge; change (Int.signed (Int.repr 248)) with 248 in Hge; lia. }
      match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ =>
        rewrite Hge_f in Hb; cbn [Val.of_bool Cop.bool_val typeof] in Hb; inv Hb end.
      match goal with Hx : exec_stmt _ _ _ _ _ (if negb (Int.eq Int.zero Int.zero) then _ else _) _ _ _ _ |- _ =>
        replace (negb (Int.eq Int.zero Int.zero)) with false in Hx by (vm_compute; reflexivity);
        m_call Hx Swl Hfwl; exact (Hwl m6 _ m7 _ Hv6 Hfi6 ltac:(eassumption)) end. }
  destruct H7 as [Hfi7 Hv7].
  (* Step 8: if (gMarioState->action == 67113729) sound_banks_disable(...); return 1 *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence _ (Sreturn _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Ha : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => eapply l3_n_out_normal in Ha; [contradiction | reflexivity] end] end.
  match goal with Hret : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hret end.
  match goal with H8 : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'3 _) _) _ _ _ Out_normal |- _ =>
    destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H8) as (?&?&?&H8_1&_) end.
  destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H8_1) as (?&?&?&Hi_sd&_).
  inv Hi_sd; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb, Hx : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
    destruct bb; [rename Hx into Hc_sd | inv Hx; exact (conj Hfi7 Hv7)] end.
  m_call Hc_sd Ssd Hfsd.
  match goal with Hf0 : eval_funcall _ _ m7 (Internal AE.f_sound_banks_disable) [_; _] _ m' _ |- _ =>
    rename Hf0 into Hf_sd end.
  assert (Hsd_or : forall sx sy sv, Cop.sem_binary_operation (globalenv lp) Oor (Vint sx) tint (Vint sy) tint m7 = Some sv -> exists w, sv = Vint w)
    by (intros sx sy sv Ho; cbn [Cop.sem_binary_operation Cop.sem_or Cop.sem_binarith Cop.sem_cast Cop.classify_cast typeof tint Archi.ptr64] in Ho; inv Ho; eexists; reflexivity).
  assert (Hsd_shl : forall sx sy sv, Cop.sem_binary_operation (globalenv lp) Oshl (Vint sx) tint (Vint sy) tint m7 = Some sv -> exists w, sv = Vint w)
    by (intros sx sy sv Hs; cbn [Cop.sem_binary_operation] in Hs;
        change (Cop.sem_shl (Vint sx) tint (Vint sy) tint) with (if Int.ltu sy Int.iwordsize then Some (Vint (Int.shl sx sy)) else None) in Hs;
        destruct (Int.ltu sy Int.iwordsize); inv Hs; eexists; reflexivity).
  repeat match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in H; subst end.
  repeat match goal with H : Cop.sem_cast (Vint _) _ tuchar _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tuchar tint Archi.ptr64] in H; inv H end.
  repeat match goal with H : eval_expr _ _ _ _ (Ebinop Oor _ _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  repeat match goal with H : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  repeat match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in H; subst end.
  repeat match goal with H : Cop.sem_binary_operation _ Oshl (Vint _) _ (Vint _) _ _ = Some _ |- _ =>
    apply Hsd_shl in H; destruct H as [? ->] end.
  repeat match goal with H : Cop.sem_binary_operation _ Oor (Vint _) _ (Vint _) _ _ = Some _ |- _ =>
    apply Hsd_or in H; destruct H as [? ->] end.
  repeat match goal with H : Cop.sem_cast (Vint _) _ tushort _ = Some _ |- _ =>
    cbn [Cop.sem_cast Cop.classify_cast typeof tushort tint Archi.ptr64] in H; inv H end.
  pose proof (op_full70_audio_menu_frames lp (lu_fb_W f) H70 Hgd_aud _ _ _ _ _ Hv7 (or_intror (or_intror (or_intror (or_introl Hf_sd))))) as Hu_sd.
  eapply l_inv_unch_full; [exact H70 | exact Habi | exact Hm | exact Hfsd | | exact Hv7 | exact Hfi7 | exact Hu_sd | exact Hf_sd].
  repeat (constructor || (intro; exact I)).
Qed.

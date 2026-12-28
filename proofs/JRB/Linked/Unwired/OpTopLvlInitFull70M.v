(* OpTopLvlInitFull70M.v -- `play_mode_normal`, `init_level_warp_credits_dead` *)
(* & `init_level` composition (reusing 70B/D/E/H/J/K/L/L2/L3).                 *)
From Coq Require Import Bool ZArith List Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Floats Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario object_list_processor save_file surface_collision area
  level_update game_init debug audio_external sound_init ingame_menu camera.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpTopInit70 OpTopROTables70 OpTopMarioGeoInputsA OpTopMarioGeoInputsB OpTopSave40NoBlk70 OpTopLvlInitFull70A OpTopLvlInitFull70B OpTopLvlInitFull70C OpTopLvlInitFull70D OpTopLvlInitFull70E OpTopLvlInitFull70F OpTopLvlInitFull70G OpTopLvlInitFull70H OpTopLvlInitFull70I OpTopLvlInitFull70J OpTopLvlInitFull70K OpTopLvlInitFull70L OpTopLvlInitFull70L2 OpTopLvlInitFull70L3 OpUnified0xAInvariant OpTopActionClosureRawA OpSaveFileRestA.
Local Open Scope Z_scope.
Local Opaque level_update.prog area.prog audio_external.prog sound_init.prog
  ingame_menu.prog save_file.prog camera.prog prog_comp_env.
Module LU := level_update. Module AR := area. Module AE := audio_external.
Module SI := sound_init. Module IM := ingame_menu. Module SF := save_file.
Module CM := camera. Module M := mario.

(* 1. Reusable Store-Preservation Helpers *)
Lemma m_store_disj_preserves : forall lp (f : LvlUpdFullBlocks) id ch b o (v : val) m m',
  LvlUpdFullBlocksMatch (globalenv lp) f ->
  forallb (fun i => negb (tmi_in_id i lu_protected_syms)) [id] = true ->
  Genv.find_symbol (globalenv lp) id = Some b ->
  (forall bx, spec_val_no_blk bx v) ->
  (forall b0 o0, lu_fb_W f b0 o0 -> Mem.valid_block m b0) -> LvlUpdFullInv f m ->
  Mem.store ch m b o v = Some m' ->
  LvlUpdFullInv f m' /\ (forall b0 o0, lu_fb_W f b0 o0 -> Mem.valid_block m' b0).
Proof.
  intros lp f id ch b o v m m' Hm Hnin Hs Hv_nb Hv Hfi Hst.
  assert (Hgd : lu_prot_disj (globalenv lp) (lu_fb_W f) [id]) by (eapply lu_fb_W_disj; eassumption).
  assert (Hu : Mem.unchanged_on (lu_fb_W f) m m')
    by (eapply Mem.store_unchanged_on; [exact Hst | intros i _ Hw; exact (Hgd id b (or_introl eq_refl) Hs i Hw)]).
  destruct (lui_z4_nb _ _ _ _ (lfi_ext _ _ Hfi)) as (N1&N2&N3&N4).
  destruct (lui_z4_vb _ _ _ _ (lfi_ext _ _ Hfi)) as (V1&V2&V3&V4).
  assert (Hnb' : spec_mem_no_blk (lb_dbgtxt (fb_lg f)) m' /\ spec_mem_no_blk (lb_dbgsel (fb_lg f)) m' /\
                 spec_mem_no_blk (lb_cred (fb_lg f)) m' /\ spec_mem_no_blk (lb_demo (fb_lg f)) m')
    by (exact (conj (osr_mem_store_no_blk _ _ _ _ _ _ _ N1 (Hv_nb _) Hst)
              (conj (osr_mem_store_no_blk _ _ _ _ _ _ _ N2 (Hv_nb _) Hst)
              (conj (osr_mem_store_no_blk _ _ _ _ _ _ _ N3 (Hv_nb _) Hst)
                    (osr_mem_store_no_blk _ _ _ _ _ _ _ N4 (Hv_nb _) Hst))))).
  assert (Hvb' : Mem.valid_block m' (lb_dbgtxt (fb_lg f)) /\ Mem.valid_block m' (lb_dbgsel (fb_lg f)) /\
                 Mem.valid_block m' (lb_cred (fb_lg f)) /\ Mem.valid_block m' (lb_demo (fb_lg f)))
    by (exact (conj (Plt_Ple_trans _ _ _ V1 (Mem.unchanged_on_nextblock _ _ _ Hu))
              (conj (Plt_Ple_trans _ _ _ V2 (Mem.unchanged_on_nextblock _ _ _ Hu))
              (conj (Plt_Ple_trans _ _ _ V3 (Mem.unchanged_on_nextblock _ _ _ Hu))
                    (Plt_Ple_trans _ _ _ V4 (Mem.unchanged_on_nextblock _ _ _ Hu)))))).
  exact (conj (lu_unch_preserves_full f m m' (lu_ext_of_unch f m m' (lu_fb_W f) (fun _ _ H => or_introl H) Hu Hvb' Hnb' (lfi_ext _ _ Hfi)) Hu (Hv (fb_crs f) 0 ltac:(h_in_prot)) (Hv (fb_area f) 0 ltac:(h_in_prot)) Hfi) (f_val_unch f _ _ _ Hv Hu)).
Qed.

Lemma m_store_dwop_zero_preserves : forall lp (f : LvlUpdFullBlocks) m m',
  LvlUpdFullBlocksMatch (globalenv lp) f ->
  (forall b o, lu_fb_W f b o -> Mem.valid_block m b) -> LvlUpdFullInv f m ->
  Mem.store Mint16signed m (lb_dwop (fb_lg f)) 0 (Vint Int.zero) = Some m' ->
  LvlUpdFullInv f m' /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof.
  intros lp f m m' Hm Hv [He Hb Ha Hs] Hst.
  pose proof Hm as ((Sm&Sdm&Sca&Swd&Stu&Stt&Ssp&Sds&Scr&Smn&Sdt&Sdw&_)&Ssv&Sct&Ssf&Scrs&Slv&Sar&Scc&Sbm&Spo).
  assert (Hne : forall i1 b1 i2 b2, Genv.find_symbol (globalenv lp) i1 = Some b1 -> Genv.find_symbol (globalenv lp) i2 = Some b2 -> i1 <> i2 -> b1 <> b2) by (intros; eapply Genv.global_addresses_distinct; eassumption).
  assert (Hu : Mem.unchanged_on (fun b _ => b <> lb_dwop (fb_lg f) /\ lu_fb_W f b 0) m m')
    by (eapply Mem.store_unchanged_on; [exact Hst | intros i _ [N _]; exact (N eq_refl)]).
  assert (Hld : forall ch b o v, b <> lb_dwop (fb_lg f) -> lu_fb_W f b 0 -> Mem.load ch m b o = Some v -> Mem.load ch m' b o = Some v)
    by (intros; eapply Mem.load_unchanged_on; [exact Hu | intros; split; assumption | assumption]).
  assert (Hrev : forall ch b o v, b <> lb_dwop (fb_lg f) -> lu_fb_W f b 0 -> Mem.valid_block m b -> Mem.load ch m' b o = Some v -> Mem.load ch m b o = Some v).
  { intros ch b o v Hn Hw Hv0 Hl'; pose proof (Mem.load_valid_access _ _ _ _ _ Hl') as [Hp Hal];
    destruct (Mem.valid_access_load m ch b o) as [v0 Lv0];
      [split; [intros x Hx; exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu b x Cur Readable (conj Hn Hw) Hv0) (Hp x Hx)) | exact Hal]
      | rewrite (Hld _ _ _ _ Hn Hw Lv0) in Hl'; inv Hl'; exact Lv0]. }
  assert (Hvb : forall b, Mem.valid_block m b -> Mem.valid_block m' b) by (intros b Hb0; exact (Plt_Ple_trans _ _ _ Hb0 (Mem.unchanged_on_nextblock _ _ _ Hu))).
  Local Ltac mn Hne Hs0 Sdw := eapply Hne; [exact Hs0 | exact Sdw | apply Pos.eqb_neq; vm_compute; reflexivity].
  assert (Hnb : forall b0, spec_mem_no_blk b0 m -> spec_mem_no_blk b0 m')
    by (intros b0 Hb0; exact (osr_mem_store_no_blk _ _ _ _ _ (Vint Int.zero) _ Hb0 I Hst)).
  assert (Hs' : spec_all4_jrb_star3_bit0 (fb_save f) m')
    by (intros fi cp Hfi Hcp; destruct (Hs fi cp Hfi Hcp) as (sb&L&Z); exists sb; exact (conj (Hld _ _ _ _ ltac:(mn Hne Ssv Sdw) ltac:(h_in_prot) L) Z)).
  split; [constructor; [| | | exact Hs'] | intros b o Hw; exact (Hvb b (Hv b o Hw))].
  - destruct He as [I1 I2 I3 I4 I5 _ I7 I8 I9 I10 I11 I12 [V1 [V2 [V3 V4]]] [N1 [N2 [N3 N4]]]]; constructor;
      [destruct I1 as (x&L&P); exists x; exact (conj (Hld _ _ _ _ ltac:(mn Hne Sm Sdw) ltac:(h_in_prot) L) P)
      | exact (Hld _ _ _ _ ltac:(mn Hne Sdm Sdw) ltac:(h_in_prot) I2) | exact (Hld _ _ _ _ ltac:(mn Hne Sdt Sdw) ltac:(h_in_prot) I3)
      | exact (Hld _ _ _ _ ltac:(mn Hne Sds Sdw) ltac:(h_in_prot) I4) | exact (Hld _ _ _ _ ltac:(mn Hne Scr Sdw) ltac:(h_in_prot) I5)
      | exists Int.zero; split; [exact (Mem.load_store_same _ _ _ _ _ _ Hst) | split; discriminate]
      | destruct I7 as (x&L&P); exists x; exact (conj (Hld _ _ _ _ ltac:(mn Hne Stu Sdw) ltac:(h_in_prot) L) P)
      | destruct I8 as (x&L); exists x; exact (Hld _ _ _ _ ltac:(mn Hne Stt Sdw) ltac:(h_in_prot) L)
      | destruct I9 as (x&L&P); exists x; exact (conj (Hld _ _ _ _ ltac:(mn Hne Sca Sdw) ltac:(h_in_prot) L) P)
      | destruct I10 as (wt&wl&wa&wn&L0&L1&L2&L3&P); exists wt,wl,wa,wn; exact (conj (Hld _ _ _ _ ltac:(mn Hne Swd Sdw) ltac:(h_in_prot) L0) (conj (Hld _ _ _ _ ltac:(mn Hne Swd Sdw) ltac:(h_in_prot) L1) (conj (Hld _ _ _ _ ltac:(mn Hne Swd Sdw) ltac:(h_in_prot) L2) (conj (Hld _ _ _ _ ltac:(mn Hne Swd Sdw) ltac:(h_in_prot) L3) P))))
      | destruct I11 as (x&L); exists x; exact (Hld _ _ _ _ ltac:(mn Hne Ssp Sdw) ltac:(h_in_prot) L)
      | destruct I12 as (x&L); exists x; exact (Hld _ _ _ _ ltac:(mn Hne Smn Sdw) ltac:(h_in_prot) L)
      | exact (conj (Hvb _ V1) (conj (Hvb _ V2) (conj (Hvb _ V3) (Hvb _ V4)))) | exact (conj (Hnb _ N1) (conj (Hnb _ N2) (conj (Hnb _ N3) (Hnb _ N4))))].
  - destruct Hb as ((sfn&L1&H1)&(crs&lvl&L2&L3&H2&H3)&L4&H5); repeat split;
      [exists sfn; exact (conj (Hld _ _ _ _ ltac:(mn Hne Ssf Sdw) ltac:(h_in_prot) L1) H1)
      | exists crs, lvl; exact (conj (Hld _ _ _ _ ltac:(mn Hne Scrs Sdw) ltac:(h_in_prot) L2) (conj (Hld _ _ _ _ ltac:(mn Hne Slv Sdw) ltac:(h_in_prot) L3) (conj H2 H3)))
      | exact (Hld _ _ _ _ ltac:(mn Hne Scc Sdw) ltac:(h_in_prot) L4)
      | intros aidx La Lc; exact (Hld _ _ _ _ ltac:(mn Hne Sbm Sdw) ltac:(h_in_prot) (H5 aidx (Hrev _ (fb_area f) _ _ ltac:(mn Hne Sar Sdw) ltac:(h_in_prot) (Hv (fb_area f) 0 ltac:(h_in_prot)) La) (Hrev _ (fb_crs f) _ _ ltac:(mn Hne Scrs Sdw) ltac:(h_in_prot) (Hv (fb_crs f) 0 ltac:(h_in_prot)) Lc)))].
  - intros Lc La; destruct (Ha (Hrev _ (fb_crs f) _ _ ltac:(mn Hne Scrs Sdw) ltac:(h_in_prot) (Hv (fb_crs f) 0 ltac:(h_in_prot)) Lc) (Hrev _ (fb_area f) _ _ ltac:(mn Hne Sar Sdw) ltac:(h_in_prot) (Hv (fb_area f) 0 ltac:(h_in_prot)) La)) as ((act&Lact&HR)&(py&Lpy&Hpy)&(bp&om&ist&Lmo&Ebp&N1&N2&N3&Lis&Hi)&(s&Hsm&His)).
    split; [exists act; exact (conj (Hld _ _ _ _ ltac:(mn Hne Sbm Sdw) ltac:(h_in_prot) Lact) HR) |];
    split; [exists py; exact (conj (Hld _ _ _ _ ltac:(mn Hne Sbm Sdw) ltac:(h_in_prot) Lpy) Hpy) |];
    split; [exists bp,om,ist; subst bp; repeat split; try assumption; [exact (Hld _ _ _ _ ltac:(mn Hne Sbm Sdw) ltac:(h_in_prot) Lmo) | exact (Hld _ _ _ _ ltac:(mn Hne Spo Sdw) ltac:(h_in_prot) Lis)] |].
    exists {| us_mem := m'; us_action := us_action s; us_px := us_px s; us_py := us_py s; us_pz := us_pz s; us_vx := us_vx s; us_vy := us_vy s; us_vz := us_vz s; us_fvel := us_fvel s; us_region := us_region s; us_geff := us_geff s |}; split; [reflexivity |].
    intros fi cp Hfi Hcp; destruct (His fi cp Hfi Hcp) as (Hm0&HR'&Hreg); destruct Hm0 as (L12&L60&L64&L68&L72&L76&L80&L84&F1&F2&F3&F4&F5&F6&F7&_); rewrite Hsm in *.
    repeat split; try assumption; cbn [us_mem us_action us_px us_py us_pz us_vx us_vy us_vz us_fvel us_region us_geff]; try (apply Hld; [mn Hne Sbm Sdw | h_in_prot | assumption]); exact (Hs' fi cp Hfi Hcp).
Qed.

Ltac m_inv_fn Hfc :=
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *;
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end;
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end;
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
Ltac m_call Hc Sfn Hfp :=
  inv Hc;
  match goal with He : eval_expr _ _ _ _ (Evar _ (Tfunction _ _ _)) _ |- _ =>
    eapply lu_ev_fn in He; [| exact Sfn | do 3 eexists; reflexivity]; subst end;
  match goal with Hf : Genv.find_funct _ _ = Some _ |- _ =>
    cbn [Genv.find_funct] in Hf;
    destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|?]; [| congruence];
    rewrite Hfp in Hf; inv Hf end;
  repeat match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [Cop.classify_fun typeof] in Hcf; inv Hcf end;
  repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl | Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.

(* 2. `play_mode_normal` Full Composition *)
Theorem op_full70_play_mode_normal_full :
  forall lp (f : LvlUpdFullBlocks) b_gms b_dwt b_dwa b_swn m t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) (fb_save f) (fb_bm f) (fb_pool f) ->
    LvlUpdFullBlocksMatch (globalenv lp) f ->
    Genv.find_symbol (globalenv lp) LU._gMarioState = Some b_gms ->
    Genv.find_symbol (globalenv lp) LU._sDelayedWarpTimer = Some b_dwt ->
    Genv.find_symbol (globalenv lp) LU._sDelayedWarpArg = Some b_dwa ->
    Genv.find_symbol (globalenv lp) LU._sSourceWarpNodeId = Some b_swn ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) -> LvlUpdFullInv f m ->
    (* warp_area callees *)
    (forall m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal AR.f_unload_mario_area) nil t0 m1 vr1 ->
       LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (forall ai m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal AR.f_load_area) [Vint ai] t0 m1 vr1 ->
       LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (forall m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal LU.f_init_mario_after_warp) nil t0 m1 vr1 ->
       LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (* check_instant_warp idle condition *)
    (forall m0, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 -> ciw_idle_cond lp f b_gms m0) ->
    (* area_update_objects (Remaining_8) *)
    (forall m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal AR.f_area_update_objects) nil t0 m1 vr1 ->
       LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (* gMarioState pointer for update_hud_values *)
    (forall m0, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       Mem.valid_block m0 b_gms /\ Mem.load Mptr m0 b_gms 0 = Some (Vptr (fb_bm f) Ptrofs.zero)) ->
    (* update_camera *)
    (forall cam_p m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal CM.f_update_camera) [cam_p] t0 m1 vr1 ->
       LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (* initiate_painting_warp idle/intangible condition *)
    (forall m0, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       ipw_idle_or_intangible_cond lp f b_gms m0) ->
    (* initiate_delayed_warp: save_file_reload + default JRB dest *)
    (forall m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal SF.f_save_file_reload) nil t0 m1 vr1 ->
       LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (forall m0 swn t0 m1 b_wn o_wn dl da dn,
       (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       Mem.load Mint16signed m0 b_swn 0 = Some (Vint swn) ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal AR.f_area_get_warp_node) [Vint (Int.zero_ext 8 swn)] t0 m1 (Vptr b_wn o_wn) ->
       Mem.load Mint8unsigned m1 b_wn (Ptrofs.unsigned (Ptrofs.add o_wn (Ptrofs.repr 1))) = Some (Vint dl) ->
       Mem.load Mint8unsigned m1 b_wn (Ptrofs.unsigned (Ptrofs.add o_wn (Ptrofs.repr 2))) = Some (Vint da) ->
       Mem.load Mint8unsigned m1 b_wn (Ptrofs.unsigned (Ptrofs.add o_wn (Ptrofs.repr 3))) = Some (Vint dn) ->
       Int.unsigned (Int.zero_ext 8 (Int.and dl (Int.repr 127))) = 12 ->
       Int.unsigned (Int.zero_ext 8 da) = 1 -> Int.unsigned (Int.zero_ext 8 dn) = 10) ->
    (forall m0 v, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       Mem.load Mint32 m0 b_dwa 0 = Some v -> exists a3, v = Vint a3) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal LU.f_play_mode_normal) nil t m' vr ->
    LvlUpdFullInv f m' /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof.
  intros lp f b_gms b_dwt b_dwa b_swn m t m' vr H70 Habi Hm Sgms Sdwt Sdwa Sswn Hv Hfi
         Huma Hla Himaw Hciw Hauo Hgms_ok Hcam Hipw Hsfr Hdest Hdwa_int Hfc.
  pose proof Hm as ((Sm&Sdm&Sca&Swd&_&Stt&_&_&_&_&_&_&_)&_).
  assert (LO_lu : linkorder LU.prog lp) by h_lo H70; assert (LO_ar : linkorder AR.prog lp) by h_lo H70.
  assert (LO_cm : linkorder CM.prog lp) by h_lo H70; assert (LO_si : linkorder SI.prog lp) by h_lo H70.
  pose proof (lu_fb_W_disj (globalenv lp) f lu_audio_av Hm lu_audio_av_notin_protected) as Hgd_aud.
  destruct (lo_resolves_symbol LU.prog lp LU._gHudDisplay (Gvar LU.v_gHudDisplay) LO_lu ltac:(vm_compute; reflexivity)) as [b_hd Shd].
  destruct (lo_resolves_symbol LU.prog lp LU._gCameraMovementFlags (Gvar LU.v_gCameraMovementFlags) LO_lu ltac:(vm_compute; reflexivity)) as [b_cmf Scmf].
  destruct (linkorder_resolves_internal lp LU.prog LU._warp_area LU.f_warp_area LO_lu ltac:(vm_compute; reflexivity)) as [b_wa [Swa Hfwa]].
  destruct (linkorder_resolves_internal lp LU.prog LU._check_instant_warp LU.f_check_instant_warp LO_lu ltac:(vm_compute; reflexivity)) as [b_ci [Sci Hfci]].
  destruct (lo_resolves_symbol AR.prog lp AR._area_update_objects (Gfun (Internal AR.f_area_update_objects)) LO_ar ltac:(vm_compute; reflexivity)) as [b_au Sau].
  assert (Hfau : Genv.find_funct_ptr (globalenv lp) b_au = Some (Internal AR.f_area_update_objects))
    by exact (tmi_linkorder_fun AR.prog lp AR._area_update_objects AR.f_area_update_objects LO_ar ltac:(vm_compute; reflexivity) b_au Sau).
  destruct (linkorder_resolves_internal lp LU.prog LU._update_hud_values LU.f_update_hud_values LO_lu ltac:(vm_compute; reflexivity)) as [b_uh [Suh Hfuh]].
  destruct (lo_resolves_symbol CM.prog lp CM._update_camera (Gfun (Internal CM.f_update_camera)) LO_cm ltac:(vm_compute; reflexivity)) as [b_uc Suc].
  assert (Hfuc : Genv.find_funct_ptr (globalenv lp) b_uc = Some (Internal CM.f_update_camera))
    by exact (tmi_linkorder_fun CM.prog lp CM._update_camera CM.f_update_camera LO_cm ltac:(vm_compute; reflexivity) b_uc Suc).
  destruct (linkorder_resolves_internal lp LU.prog LU._initiate_painting_warp LU.f_initiate_painting_warp LO_lu ltac:(vm_compute; reflexivity)) as [b_ip [Sip Hfip]].
  destruct (linkorder_resolves_internal lp LU.prog LU._initiate_delayed_warp LU.f_initiate_delayed_warp LO_lu ltac:(vm_compute; reflexivity)) as [b_id [Sid Hfid]].
  destruct (linkorder_resolves_internal lp LU.prog LU._set_play_mode LU.f_set_play_mode LO_lu ltac:(vm_compute; reflexivity)) as [b_sp [Ssp Hfsp]].
  destruct (linkorder_resolves_internal lp LU.prog LU._pressed_pause LU.f_pressed_pause LO_lu ltac:(vm_compute; reflexivity)) as [b_pp [Spp Hfpp]].
  destruct (lo_resolves_symbol SI.prog lp SI._lower_background_noise (Gfun (Internal SI.f_lower_background_noise)) LO_si ltac:(vm_compute; reflexivity)) as [b_lb Slb].
  assert (Hflb : Genv.find_funct_ptr (globalenv lp) b_lb = Some (Internal SI.f_lower_background_noise))
    by exact (tmi_linkorder_fun SI.prog lp SI._lower_background_noise SI.f_lower_background_noise LO_si ltac:(vm_compute; reflexivity) b_lb Slb).
  destruct (l_fo_ok LU.prog lp LU._HudDisplay LU._timer 12 LO_lu ltac:(vm_cast_no_check (eq_refl true))) as (hco&Hhco&Hhsu&Hhtim).
  destruct (k_wd_fields lp H70) as (wd_co&Hwd_co&Hwd_ft&_&_).
  unfold LU.f_play_mode_normal in Hfc; m_inv_fn Hfc.
  (* 0. gCurrDemoInput = NULL -> skip demo branch *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset LU._t'16 _) _) _) _ _ _ _ |- _ => rename Hsq into Hsq0 end.
  eapply lu_seq_n in Hsq0; [| intros ? ? ? ? Ha; inv Ha;
    [match goal with Hs : exec_stmt _ _ _ _ _ (Sset LU._t'16 _) _ _ _ _ |- _ => inv Hs end;
     match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end;
     match goal with He : eval_expr _ _ _ _ (Evar LU._gCurrDemoInput _) _ |- _ =>
       eapply lu_ev_gld in He; [| exact Sdm | reflexivity]; rewrite (lui_demo_null _ _ _ _ (lfi_ext _ _ Hfi)) in He; inv He end;
     match goal with He : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ =>
       destruct (l_ev_t_ne_null _ _ _ _ _ _ He) as (?&Hp&Hz&_); rewrite PTree.gss in Hp; inv Hp; rewrite (Hz eq_refl) in * end;
     match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => l2_bv Hb end;
     match goal with Hs2 : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l2_if Hs2; inv Hs2; reflexivity end
    | match goal with Hs : exec_stmt _ _ _ _ _ (Sset LU._t'16 _) _ _ _ _ |- _ => inv Hs; contradiction end]].
  destruct Hsq0 as (?&?&?&m0&Hdm&Hrest&_).
  inv Hdm; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset LU._t'16 _) _ _ _ _ |- _ => inv Hs; contradiction end].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset LU._t'16 _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
  match goal with He : eval_expr _ _ _ _ (Evar LU._gCurrDemoInput _) _ |- _ =>
    eapply lu_ev_gld in He; [| exact Sdm | reflexivity]; rewrite (lui_demo_null _ _ _ _ (lfi_ext _ _ Hfi)) in He; inv He end.
  match goal with He : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ =>
    destruct (l_ev_t_ne_null _ _ _ _ _ _ He) as (?&Hp&Hz&_); rewrite PTree.gss in Hp; inv Hp; rewrite (Hz eq_refl) in * end.
  match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => l2_bv Hb end.
  match goal with Hs2 : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l2_if Hs2; inv Hs2 end.
  (* 1. warp_area() *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall None (Evar LU._warp_area _) _) _) _ _ _ _ |- _ =>
    eapply lu_seq_n in Hsq; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hsq as (?&?&?&m1&Hc1&Hr1&_) end.
  m_call Hc1 Swa Hfwa.
  destruct (op_full70_warp_area_full lp f m0 _ m1 _ H70 Habi Hm Hv Hfi Huma Hla Himaw ltac:(eassumption)) as [Hfi1 Hv1].
  (* 2. check_instant_warp() *)
  eapply lu_seq_n in Hr1; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hr1 as (?&?&?&m2&Hc2&Hr2&_).
  m_call Hc2 Sci Hfci.
  destruct (op_full70_check_instant_warp_idle lp f b_gms m1 _ m2 _ H70 Habi Hm Sgms Hv1 Hfi1 (Hciw m1 Hv1 Hfi1) ltac:(eassumption)) as [Hfi2 Hv2].
  (* 3. Timer increment on gHudDisplay.timer (in lu_audio_av -> disjoint from lu_fb_W) *)
  eapply lu_seq_n in Hr2; [| intros ? ? ? ? Hs;
    inv Hs; [| exfalso; match goal with Ha : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply l2_pure_exec in Ha; [contradiction | reflexivity] end];
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar LU._t'4 _) _ _) _ _ _ _ |- _ =>
      inv Hi; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end;
      [match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply l2_pure_exec in Hq; [exact Hq | reflexivity] end
      | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; reflexivity end] end].
  destruct Hr2 as (?&?&?&m3&Htim&Hr3&_).
  assert (H3_inv : LvlUpdFullInv f m3 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m3 b)).
  { inv Htim; [| exfalso; match goal with Ha : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => eapply l2_pure_exec in Ha; [contradiction | reflexivity] end].
    match goal with Hp : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'14 _) _) _ _ _ Out_normal |- _ =>
      inv Hp; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset LU._t'14 _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset LU._t'14 _) _ _ _ Out_normal |- _ => inv Hs end.
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar LU._t'14 _) _ _) _ _ _ Out_normal |- _ =>
      inv Hi; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb, Hx : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
        destruct bb; [inv Hx; [| match goal with Hss : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hss; contradiction end];
                      repeat match goal with Hss : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hss end
                     | inv Hx] end end.
    all: match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar LU._t'4 _) _ _) _ _ _ Out_normal |- _ => inv Hi end.
    all: match goal with Hb : Cop.bool_val _ _ _ = Some ?bb, Hx : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
           destruct bb; [| inv Hx; exact (conj Hfi2 Hv2)] end.
    all: match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'13 _) (Sassign _ _)) _ _ _ _ |- _ =>
           destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hsq) as (?&?&?&Hsa&_) end.
    all: inv Hsa.
    all: match goal with Hl : eval_lvalue _ _ _ _ (Efield (Evar LU._gHudDisplay _) _ _) _ _ _ |- _ => inv Hl; [| discriminate] end.
    all: match goal with Hg : eval_expr _ _ _ _ (Evar LU._gHudDisplay _) _ |- _ => inv Hg end.
    all: match goal with Hl2 : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
           inv Hl2; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | rewrite Shd in *; match goal with E : Some _ = Some _ |- _ => inv E end] end.
    all: match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha end.
    all: try (cbn [access_mode typeof tushort] in *; congruence).
    all: match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in Hst end.
    all: match goal with Hc : Cop.sem_cast ?vv _ _ _ = Some ?vc |- _ => destruct vv; cbn [Cop.sem_cast Cop.classify_cast typeof tushort tint Archi.ptr64] in Hc; try discriminate Hc; inv Hc end.
    all: match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; [match goal with Ha : access_mode _ = _ |- _ => cbn in Ha; discriminate Ha end | match goal with Ha : access_mode _ = _ |- _ => cbn in Ha; discriminate Ha end | ] end.
    all: eapply (m_store_disj_preserves _ _ LU._gHudDisplay); [exact Hm | vm_compute; reflexivity | exact Shd | | exact Hv2 | exact Hfi2 | eassumption]; intro; exact I. }
  destruct H3_inv as [Hfi3 Hv3].
  (* 4. area_update_objects() *)
  eapply lu_seq_n in Hr3; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hr3 as (?&?&?&m4&Hc4&Hr4&_).
  m_call Hc4 Sau Hfau.
  destruct (Hauo m3 _ m4 _ Hv3 Hfi3 ltac:(eassumption)) as [Hfi4 Hv4].
  (* 5. update_hud_values() *)
  eapply lu_seq_n in Hr4; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hr4 as (?&?&?&m5&Hc5&Hr5&_).
  m_call Hc5 Suh Hfuh.
  destruct (Hgms_ok m4 Hv4 Hfi4) as [Vgms4 Hgms4].
  destruct (op_full70_update_hud_values_full lp f b_gms m4 _ m5 _ H70 Habi Hm Sgms Vgms4 Hgms4 Hv4 Hfi4 ltac:(eassumption)) as [Hfi5 Hv5].
  (* 6. if (gCurrentArea != NULL) update_camera(gCurrentArea->camera) *)
  eapply lu_seq_n in Hr5; [| intros ? ? ? ? Hs;
    inv Hs; [| exfalso; match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; contradiction end];
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop One _ _ _) _ _) _ _ _ _ |- _ =>
      inv Hi; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb, Hx : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
        destruct bb;
        [eapply lu_seq_n in Hx; [| intros ? ? ? ? Hy; inv Hy; reflexivity]; destruct Hx as (?&?&?&?&?&Hq2&_);
         eapply lu_seq_n in Hq2; [| intros ? ? ? ? Hy; inv Hy; reflexivity]; destruct Hq2 as (?&?&?&?&?&Hc&_); inv Hc; reflexivity
        | inv Hx; reflexivity] end end].
  destruct Hr5 as (?&?&?&m6&Hcam_s&Hr6&_).
  assert (H6_inv : LvlUpdFullInv f m6 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m6 b)).
  { destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hcam_s) as (?&?&?&Hi&_);
    inv Hi.
    match goal with Hb : Cop.bool_val _ _ _ = Some ?bb, Hx : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
      destruct bb; [rename Hx into Hx_t | inv Hx; exact (conj Hfi5 Hv5)] end.
    eapply lu_seq_n in Hx_t; [| intros ? ? ? ? Hy; inv Hy; reflexivity]; destruct Hx_t as (?&?&?&m5a&Hs1&Hq2&_).
    assert (m5a = m5) by (inv Hs1; reflexivity); subst m5a.
    eapply lu_seq_n in Hq2; [| intros ? ? ? ? Hy; inv Hy; reflexivity]; destruct Hq2 as (?&?&?&m5b&Hs2&Hc&_).
    assert (m5b = m5) by (inv Hs2; reflexivity); subst m5b.
    m_call Hc Suc Hfuc. exact (Hcam _ m5 _ m6 _ Hv5 Hfi5 ltac:(eassumption)). }
  destruct H6_inv as [Hfi6 Hv6].
  (* 7. initiate_painting_warp() *)
  eapply lu_seq_n in Hr6; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hr6 as (?&?&?&m7&Hc7&Hr7&_).
  m_call Hc7 Sip Hfip.
  destruct (op_full70_initiate_painting_warp_preserves lp f b_gms m6 _ m7 _ H70 Habi Hm Sgms Hv6 Hfi6 (Hipw m6 Hv6 Hfi6) ltac:(eassumption)) as [Hfi7 Hv7].
  (* 8. initiate_delayed_warp() *)
  eapply lu_seq_n in Hr7; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hr7 as (?&?&?&m8&Hc8&Hr8&_).
  m_call Hc8 Sid Hfid.
  destruct (op_full70_initiate_delayed_warp_full lp f b_dwt b_dwa b_swn m7 _ m8 _ H70 Habi Hm Sdwt Sdwa Sswn Hv7 Hfi7 Hsfr Hdest Hdwa_int ltac:(eassumption)) as [Hfi8 Hv8].
  (* 9. if (sCurrPlayMode == 0) { ... set_play_mode(4|3|2) ... } return 0 *)
  assert (Hs9_ok : forall le0 t0 le_e m_e o_e,
    exec_stmt function_entry2 (globalenv lp) empty_env le0 m8
      (Ssequence (Sset LU._t'6 (Evar LU._sCurrPlayMode tshort))
        (Sifthenelse (Ebinop Oeq (Etempvar LU._t'6 tshort) (Econst_int (Int.repr 0) tint) tint)
          (Ssequence (Sset LU._t'7 (Efield (Evar LU._sWarpDest (Tstruct LU._WarpDest noattr)) LU._type tuchar))
            (Sifthenelse (Ebinop Oeq (Etempvar LU._t'7 tuchar) (Econst_int (Int.repr 1) tint) tint)
              (Scall None (Evar LU._set_play_mode (Tfunction [tshort] tvoid cc_default)) [Econst_int (Int.repr 4) tint])
              (Ssequence (Sset LU._t'8 (Evar LU._sTransitionTimer tshort))
                (Sifthenelse (Ebinop One (Etempvar LU._t'8 tshort) (Econst_int (Int.repr 0) tint) tint)
                  (Scall None (Evar LU._set_play_mode (Tfunction [tshort] tvoid cc_default)) [Econst_int (Int.repr 3) tint])
                  (Ssequence (Scall (Some LU._t'5) (Evar LU._pressed_pause (Tfunction [] tuint cc_default)) [])
                    (Sifthenelse (Etempvar LU._t'5 tuint)
                      (Ssequence (Scall None (Evar LU._lower_background_noise (Tfunction [tint] tvoid cc_default)) [Econst_int (Int.repr 1) tint])
                        (Ssequence (Ssequence (Sset LU._t'9 (Evar LU._gCameraMovementFlags tshort))
                                     (Sassign (Evar LU._gCameraMovementFlags tshort)
                                       (Ebinop Oor (Etempvar LU._t'9 tshort) (Econst_int (Int.repr 32768) tint) tint)))
                          (Scall None (Evar LU._set_play_mode (Tfunction [tshort] tvoid cc_default)) [Econst_int (Int.repr 2) tint])))
                      Sskip)))))) Sskip)) t0 le_e m_e o_e ->
    o_e = Out_normal /\ LvlUpdFullInv f m_e /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m_e b)).
  { intros le0 t0 le_e m_e o_e Hs9.
    inv Hs9; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end].
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ Out_normal |- _ => inv Hs end.
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
      inv Hi; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb, Hx : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
        destruct bb; [rename Hx into Hx1 | inv Hx; exact (conj eq_refl (conj Hfi8 Hv8))] end end.
    inv Hx1; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end].
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ Out_normal |- _ => inv Hs end.
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
      inv Hi; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb, Hx : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
        destruct bb; [rename Hx into Hc4 | rename Hx into Hx2] end end.
    - m_call Hc4 Ssp Hfsp;
      match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in H; subst end;
      match goal with H : Cop.sem_cast (Vint (Int.repr 4)) _ tshort _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tshort tint Archi.ptr64] in H; inv H end;
      destruct (op_full70_set_play_mode_preserves lp f (Int.sign_ext 16 (Int.repr 4)) m8 _ m_e _ H70 Hm ltac:(unfold is_valid_play_mode; right; right; right; left; vm_compute; reflexivity) Hv8 Hfi8 ltac:(eassumption)) as [_ Hfi'].
      match goal with Hf0 : eval_funcall _ _ m8 (Internal LU.f_set_play_mode) _ _ m_e _ |- _ =>
        destruct (lo_resolves_symbol LU.prog lp LU._D_80339ECA (Gvar LU.v_D_80339ECA) LO_lu ltac:(vm_compute; reflexivity)) as [b_dc Sdc];
        destruct (proj1 Hm) as (Sm_&_&_);
        destruct (op_full70_set_play_mode_step lp (lb_mode (fb_lg f)) b_dc _ m8 _ m_e _ Sm_ Sdc Hf0) as (_&_&Hu_s);
        exact (conj eq_refl (conj Hfi' (l2_val_nb f _ m8 m_e Hv8 Hu_s))) end.
    - inv Hx2; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end].
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ Out_normal |- _ => inv Hs end.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
        inv Hi; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb, Hx : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
          destruct bb; [rename Hx into Hc3 | rename Hx into Hx3] end end.
      + m_call Hc3 Ssp Hfsp;
        match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in H; subst end;
        match goal with H : Cop.sem_cast (Vint (Int.repr 3)) _ tshort _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tshort tint Archi.ptr64] in H; inv H end;
        destruct (op_full70_set_play_mode_preserves lp f (Int.sign_ext 16 (Int.repr 3)) _ _ m_e _ H70 Hm ltac:(unfold is_valid_play_mode; right; right; left; vm_compute; reflexivity) Hv8 Hfi8 ltac:(eassumption)) as [_ Hfi'].
        match goal with Hf0 : eval_funcall _ _ _ (Internal LU.f_set_play_mode) _ _ m_e _ |- _ =>
          destruct (lo_resolves_symbol LU.prog lp LU._D_80339ECA (Gvar LU.v_D_80339ECA) LO_lu ltac:(vm_compute; reflexivity)) as [b_dc Sdc];
          destruct (proj1 Hm) as (Sm_&_&_);
          destruct (op_full70_set_play_mode_step lp (lb_mode (fb_lg f)) b_dc _ _ _ m_e _ Sm_ Sdc Hf0) as (_&_&Hu_s);
          exact (conj eq_refl (conj Hfi' (l2_val_nb f _ _ m_e Hv8 Hu_s))) end.
      + eapply lu_seq_n in Hx3; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hx3 as (?&?&?&m9p&Hc_pp&Hif_p&_).
        m_call Hc_pp Spp Hfpp.
        pose proof (op_full70_audio_menu_frames lp (lu_fb_W f) H70 Hgd_aud _ _ _ _ _ Hv8 ltac:(do 2 right; left; eassumption)) as Hu_pp.
        destruct (l_inv_unch_full lp f _ m9p b_pp _ nil _ _ H70 Habi Hm Hfpp (Forall_nil _) Hv8 Hfi8 Hu_pp ltac:(eassumption)) as [Hfi9 Hv9].
        inv Hif_p; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb, Hx : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
          destruct bb; [rename Hx into Hx4 | inv Hx; exact (conj eq_refl (conj Hfi9 Hv9))] end.
        eapply lu_seq_n in Hx4; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hx4 as (?&?&?&m10p&Hc_lb&Hcmf_s&_).
        m_call Hc_lb Slb Hflb; repeat match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in H; subst end;
        repeat match goal with H : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tint Archi.ptr64] in H; inv H end.
        match goal with Hf0 : eval_funcall _ _ _ (Internal SI.f_lower_background_noise) _ _ _ _ |- _ => rename Hf0 into Hf_lb end.
        pose proof (op_full70_audio_menu_frames lp (lu_fb_W f) H70 Hgd_aud _ _ _ _ _ Hv9 ltac:(do 9 right; left; exact Hf_lb)) as Hu_lb.
        destruct (l_inv_unch_full lp f _ _ b_lb _ [Vint (Int.repr 1)] _ _ H70 Habi Hm Hflb ltac:(repeat constructor) Hv9 Hfi9 Hu_lb Hf_lb) as [Hfi10 Hv10].
        eapply lu_seq_n in Hcmf_s; [| intros ? ? ? ? Hs;
          inv Hs; [| exfalso; match goal with Hss : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hss; contradiction end];
          match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; reflexivity end].
        destruct Hcmf_s as (?&?&?&m11p&Hcmf&Hc_spm&_).
        assert (H11_inv : LvlUpdFullInv f m11p /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m11p b)).
        { destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hcmf) as (?&?&?&Hsa&_).
          inv Hsa.
          match goal with Hl : eval_lvalue _ _ _ _ (Evar LU._gCameraMovementFlags _) _ _ _ |- _ =>
            inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | rewrite Scmf in *; match goal with E : Some _ = Some _ |- _ => inv E end] end.
          match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha end.
          2:{ cbn [access_mode typeof tshort] in *; congruence. }
          match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in Hst end.
          match goal with Hc : Cop.sem_cast ?vv _ _ _ = Some ?vc |- _ => destruct vv; cbn [Cop.sem_cast Cop.classify_cast typeof tshort tint Archi.ptr64] in Hc; try discriminate Hc; inv Hc end.
          eapply (m_store_disj_preserves _ _ LU._gCameraMovementFlags); [exact Hm | vm_compute; reflexivity | exact Scmf | | exact Hv10 | exact Hfi10 | eassumption]; intro; exact I. }
        destruct H11_inv as [Hfi11 Hv11].
        m_call Hc_spm Ssp Hfsp;
        match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in H; subst end;
        match goal with H : Cop.sem_cast (Vint (Int.repr 2)) _ tshort _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tshort tint Archi.ptr64] in H; inv H end;
        destruct (op_full70_set_play_mode_preserves lp f (Int.sign_ext 16 (Int.repr 2)) _ _ m_e _ H70 Hm ltac:(unfold is_valid_play_mode; right; left; vm_compute; reflexivity) Hv11 Hfi11 ltac:(eassumption)) as [_ Hfi'].
        match goal with Hf0 : eval_funcall _ _ _ (Internal LU.f_set_play_mode) _ _ m_e _ |- _ =>
          destruct (lo_resolves_symbol LU.prog lp LU._D_80339ECA (Gvar LU.v_D_80339ECA) LO_lu ltac:(vm_compute; reflexivity)) as [b_dc Sdc];
          destruct (proj1 Hm) as (Sm_&_&_);
          destruct (op_full70_set_play_mode_step lp (lb_mode (fb_lg f)) b_dc _ _ _ m_e _ Sm_ Sdc Hf0) as (_&_&Hu_s);
          exact (conj eq_refl (conj Hfi' (l2_val_nb f _ _ m_e Hv11 Hu_s))) end. }
  inv Hr8.
  - match goal with Hret : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hret end.
    match goal with Hs9 : exec_stmt _ _ _ _ _ _ _ _ _ Out_normal |- _ => exact (proj2 (Hs9_ok _ _ _ _ _ Hs9)) end.
  - exfalso; match goal with Hs9 : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'6 _) _) _ _ _ _, Hne : ?o <> Out_normal |- _ => exact (Hne (proj1 (Hs9_ok _ _ _ _ _ Hs9))) end.
Qed.

(* 3. `init_level`: `warp_credits` Dead When `sWarpDest.nodeId < 248` *)
Theorem op_full70_init_level_warp_credits_dead :
  forall (wt wn : int),
    (wt = Int.zero \/ Int.ltu wn (Int.repr 248) = true) ->
    (Int.eq wt Int.zero = true \/ Int.unsigned wn < 248).
Proof.
  intros wt wn [-> | Hlt]; [left; reflexivity | right].
  unfold Int.ltu in Hlt; destruct (zlt (Int.unsigned wn) (Int.unsigned (Int.repr 248))); [exact l | discriminate].
Qed.

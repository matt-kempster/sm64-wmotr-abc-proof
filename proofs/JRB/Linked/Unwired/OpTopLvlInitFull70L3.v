(* OpTopLvlInitFull70L3.v -- `initiate_delayed_warp` full trigger dispatch. *)
From Coq Require Import Bool ZArith List Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Floats Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario object_list_processor save_file surface_collision area
  level_update game_init debug audio_external sound_init ingame_menu camera.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpTopInit70 OpTopROTables70 OpTopMarioGeoInputsA OpTopMarioGeoInputsB OpTopSave40NoBlk70 OpTopLvlInitFull70A OpTopLvlInitFull70B OpTopLvlInitFull70C OpTopLvlInitFull70D OpTopLvlInitFull70E OpTopLvlInitFull70F OpTopLvlInitFull70G OpTopLvlInitFull70H OpTopLvlInitFull70I OpTopLvlInitFull70J OpTopLvlInitFull70K OpTopLvlInitFull70L OpTopLvlInitFull70L2 OpUnified0xAInvariant OpTopActionClosureRawA OpSaveFileRestA.
Local Open Scope Z_scope.
Local Opaque level_update.prog area.prog audio_external.prog sound_init.prog
  ingame_menu.prog save_file.prog camera.prog prog_comp_env.
Module LU := level_update. Module AR := area. Module AE := audio_external.
Module SI := sound_init. Module IM := ingame_menu. Module SF := save_file.

Fixpoint l3_n_ok (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ | Sassign _ _ | Scall _ _ _ => true
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 => l3_n_ok s1 && l3_n_ok s2
  | _ => false end.
Lemma l3_n_out_normal : forall (ge : genv) e le m s t le' m' o,
  l3_n_ok s = true -> exec_stmt function_entry2 ge e le m s t le' m' o -> o = Out_normal.
Proof.
  intros ge e le m s t le' m' o Hk Hx; induction Hx; cbn [l3_n_ok] in Hk; try discriminate Hk; try reflexivity;
    apply andb_true_iff in Hk as [H1 H2];
    [exact (IHHx2 H2) | exact (IHHx H1) | destruct b; [exact (IHHx H1) | exact (IHHx H2)]].
Qed.
Lemma l3_deref_u8 : forall m b o v, deref_loc tuchar m b o Full v -> Mem.load Mint8unsigned m b (Ptrofs.unsigned o) = Some v.
Proof. intros m b o v H; inv H; [cbn in H0; inv H0; exact H1 | inv H0 | inv H0]. Qed.
Lemma l3_deref_st : forall id attr m b o v, deref_loc (Tstruct id attr) m b o Full v -> v = Vptr b o.
Proof. intros id attr m b o v H; inv H; [inv H0 | inv H0 | reflexivity]. Qed.
Lemma l2_val_nb : forall (f : LvlUpdFullBlocks) (P : block -> Z -> Prop) m m',
  (forall b o, lu_fb_W f b o -> Mem.valid_block m b) -> Mem.unchanged_on P m m' ->
  (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof. intros f P m m' Hv Hu b o Hw; exact (Plt_Ple_trans _ _ _ (Hv b o Hw) (Mem.unchanged_on_nextblock _ _ _ Hu)). Qed.
Lemma l2_store_dwt_preserves : forall lp (f : LvlUpdFullBlocks) b_dwt (le0 : temp_env) m0 m1 v_new,
  LvlUpdFullBlocksMatch (globalenv lp) f -> Genv.find_symbol (globalenv lp) LU._sDelayedWarpTimer = Some b_dwt ->
  (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
  Mem.store Mint16signed m0 b_dwt 0 (Vint v_new) = Some m1 ->
  LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b).
Proof.
  intros lp f b_dwt le0 m0 m1 v_new Hm Sdwt Hv Hfi Hst.
  assert (Hgd : lu_prot_disj (globalenv lp) (lu_fb_W f) [LU._sDelayedWarpTimer])
    by (eapply lu_fb_W_disj; [exact Hm | vm_compute; reflexivity]).
  assert (Hu : Mem.unchanged_on (lu_fb_W f) m0 m1)
    by (eapply Mem.store_unchanged_on; [exact Hst | intros i _ Hw; exact (Hgd LU._sDelayedWarpTimer b_dwt (or_introl eq_refl) Sdwt i Hw)]).
  destruct (lui_z4_nb _ _ _ _ (lfi_ext _ _ Hfi)) as (N1&N2&N3&N4).
  assert (Hnb' : spec_mem_no_blk (lb_dbgtxt (fb_lg f)) m1 /\ spec_mem_no_blk (lb_dbgsel (fb_lg f)) m1 /\
                 spec_mem_no_blk (lb_cred (fb_lg f)) m1 /\ spec_mem_no_blk (lb_demo (fb_lg f)) m1)
    by (exact (conj (osr_mem_store_no_blk _ _ _ _ _ (Vint v_new) _ N1 I Hst)
              (conj (osr_mem_store_no_blk _ _ _ _ _ (Vint v_new) _ N2 I Hst)
              (conj (osr_mem_store_no_blk _ _ _ _ _ (Vint v_new) _ N3 I Hst)
                    (osr_mem_store_no_blk _ _ _ _ _ (Vint v_new) _ N4 I Hst))))).
  destruct (lui_z4_vb _ _ _ _ (lfi_ext _ _ Hfi)) as (V1&V2&V3&V4).
  pose proof (conj (Plt_Ple_trans _ _ _ V1 (Mem.unchanged_on_nextblock _ _ _ Hu))
                   (conj (Plt_Ple_trans _ _ _ V2 (Mem.unchanged_on_nextblock _ _ _ Hu))
                         (conj (Plt_Ple_trans _ _ _ V3 (Mem.unchanged_on_nextblock _ _ _ Hu))
                               (Plt_Ple_trans _ _ _ V4 (Mem.unchanged_on_nextblock _ _ _ Hu))))) as Hvb'.
  pose proof (lu_ext_of_unch f m0 m1 (lu_fb_W f) (fun _ _ H => or_introl H) Hu Hvb' Hnb' (lfi_ext _ _ Hfi)) as He'.
  exact (conj (lu_unch_preserves_full f m0 m1 He' Hu (Hv (fb_crs f) 0 ltac:(h_in_prot)) (Hv (fb_area f) 0 ltac:(h_in_prot)) Hfi) (f_val_unch f _ _ _ Hv Hu)).
Qed.

Lemma l3_asgn_u8_nb : forall (ge : genv) e le m lhs rhs t le' m' o b0,
  typeof lhs = tuchar ->
  (typeof rhs = tshort \/ typeof rhs = tint \/ typeof rhs = tuchar) ->
  spec_mem_no_blk b0 m -> Mem.valid_block m b0 ->
  exec_stmt function_entry2 ge e le m (Sassign lhs rhs) t le' m' o ->
  spec_mem_no_blk b0 m' /\ Mem.valid_block m' b0.
Proof.
  intros ge e le m lhs rhs t le' m' o b0 Hl Hr Hnb Hvb Hx.
  inv Hx.
  match goal with Hc : Cop.sem_cast ?vv _ _ _ = Some _ |- _ =>
    rewrite Hl in Hc; destruct Hr as [Hr|[Hr|Hr]]; rewrite Hr in Hc;
    destruct vv; cbn [Cop.sem_cast Cop.classify_cast Archi.ptr64] in Hc; try discriminate Hc; inv Hc end.
  all: match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => rewrite Hl in Ha; inv Ha end.
  all: cbn [access_mode tuchar Mem.storev] in *; try discriminate.
  all: try match goal with Hb : context [store_bitfield] |- _ => inv Hb; cbn [Mem.storev] in * end.
  all: split; [eapply osr_mem_store_no_blk; [exact Hnb | | eassumption]; exact I | eapply Mem.store_valid_block_1; eassumption].
Qed.

Lemma l3_set_asgn_u8_nb : forall (ge : genv) e le m id er lhs rhs t le' m' o b0,
  typeof lhs = tuchar ->
  (typeof rhs = tshort \/ typeof rhs = tint \/ typeof rhs = tuchar) ->
  spec_mem_no_blk b0 m -> Mem.valid_block m b0 ->
  exec_stmt function_entry2 ge e le m (Ssequence (Sset id er) (Sassign lhs rhs)) t le' m' o ->
  spec_mem_no_blk b0 m' /\ Mem.valid_block m' b0.
Proof.
  intros ge e le m id er lhs rhs t le' m' o b0 Hl Hr Hnb Hvb Hx.
  eapply lu_seq_n in Hx; [| intros ? ? ? ? Hs; inv Hs; reflexivity].
  destruct Hx as (?&?&?&m1&Hs&Ha&_).
  assert (m1 = m) by (inv Hs; reflexivity); subst m1.
  exact (l3_asgn_u8_nb _ _ _ _ _ _ _ _ _ _ _ Hl Hr Hnb Hvb Ha).
Qed.

Lemma l3_cw_nb : forall (ge : genv) m va t m' vr b0,
  spec_mem_no_blk b0 m -> Mem.valid_block m b0 ->
  eval_funcall function_entry2 ge m (Internal SF.f_check_if_should_set_warp_checkpoint) va t m' vr ->
  spec_mem_no_blk b0 m' /\ Mem.valid_block m' b0.
Proof.
  intros ge m va t m' vr b0 Hnb Hvb Hfc.
  inv Hfc.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [SF.f_check_if_should_set_warp_checkpoint fn_vars fn_body] in *.
  match goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => inv Hal end.
  match goal with Hfr : Mem.free_list _ _ = Some _ |- _ => cbn [blocks_of_env] in Hfr; inv Hfr end.
  eapply lu_seq_n in H1; [| intros ? ? ? ? Hs; inv Hs; reflexivity].
  destruct H1 as (?&?&?&ma&Hs1&Hif&_).
  inv Hs1.
  inv Hif; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end;
    [ | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; exact (conj Hnb Hvb) end ].
  match goal with Ht : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => rename Ht into Ht0 end.
  eapply lu_seq_n in Ht0; [| intros ? ? ? ? Hs; eapply l3_n_out_normal in Hs; [exact Hs | reflexivity]].
  destruct Ht0 as (?&?&?&m2&Ha1&Ht1&_).
  eapply lu_seq_n in Ht1; [| intros ? ? ? ? Hs; eapply l3_n_out_normal in Hs; [exact Hs | reflexivity]].
  destruct Ht1 as (?&?&?&m3&Ha2&Ht2&_).
  eapply lu_seq_n in Ht2; [| intros ? ? ? ? Hs; eapply l3_n_out_normal in Hs; [exact Hs | reflexivity]].
  destruct Ht2 as (?&?&?&m4&Ha3&Ht3&_).
  eapply lu_seq_n in Ht3; [| intros ? ? ? ? Hs; eapply l3_n_out_normal in Hs; [exact Hs | reflexivity]].
  destruct Ht3 as (?&?&?&m5&Ha4&Ha5&_).
  eapply l3_set_asgn_u8_nb in Ha1; [| reflexivity | left; reflexivity | exact Hnb | exact Hvb]; destruct Ha1 as [N2 V2].
  eapply l3_set_asgn_u8_nb in Ha2; [| reflexivity | left; reflexivity | exact N2 | exact V2]; destruct Ha2 as [N3 V3].
  eapply l3_set_asgn_u8_nb in Ha3; [| reflexivity | right; left; reflexivity | exact N3 | exact V3]; destruct Ha3 as [N4 V4].
  eapply l3_set_asgn_u8_nb in Ha4; [| reflexivity | right; right; reflexivity | exact N4 | exact V4]; destruct Ha4 as [N5 V5].
  eapply l3_set_asgn_u8_nb in Ha5; [exact Ha5 | reflexivity | right; right; reflexivity | exact N5 | exact V5].
Qed.

Lemma l3_cw_inv : forall lp (f : LvlUpdFullBlocks) m va t m' vr,
  LvlUpdFullBlocksMatch (globalenv lp) f ->
  (forall b o, lu_fb_W f b o -> Mem.valid_block m b) -> LvlUpdFullInv f m ->
  Mem.unchanged_on (lu_fb_W f) m m' ->
  eval_funcall function_entry2 (globalenv lp) m (Internal SF.f_check_if_should_set_warp_checkpoint) va t m' vr ->
  LvlUpdFullInv f m' /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof.
  intros lp f m va t m' vr Hm Hv Hfi Hu Hfc.
  destruct (lui_z4_nb _ _ _ _ (lfi_ext _ _ Hfi)) as (N1&N2&N3&N4).
  destruct (lui_z4_vb _ _ _ _ (lfi_ext _ _ Hfi)) as (V1&V2&V3&V4).
  destruct (l3_cw_nb _ _ _ _ _ _ _ N1 V1 Hfc) as [N1' V1'].
  destruct (l3_cw_nb _ _ _ _ _ _ _ N2 V2 Hfc) as [N2' V2'].
  destruct (l3_cw_nb _ _ _ _ _ _ _ N3 V3 Hfc) as [N3' V3'].
  destruct (l3_cw_nb _ _ _ _ _ _ _ N4 V4 Hfc) as [N4' V4'].
  pose proof (lu_ext_of_unch f m m' (lu_fb_W f) (fun _ _ H => or_introl H) Hu
                (conj V1' (conj V2' (conj V3' V4'))) (conj N1' (conj N2' (conj N3' N4'))) (lfi_ext _ _ Hfi)) as He'.
  exact (conj (lu_unch_preserves_full f m m' He' Hu (Hv (fb_crs f) 0 ltac:(h_in_prot)) (Hv (fb_area f) 0 ltac:(h_in_prot)) Hfi) (l2_val_nb f _ m m' Hv Hu)).
Qed.

Theorem op_full70_initiate_delayed_warp_full :
  forall lp (f : LvlUpdFullBlocks) b_dwt b_dwa b_swn m t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) (fb_save f) (fb_bm f) (fb_pool f) ->
    LvlUpdFullBlocksMatch (globalenv lp) f ->
    Genv.find_symbol (globalenv lp) LU._sDelayedWarpTimer = Some b_dwt ->
    Genv.find_symbol (globalenv lp) LU._sDelayedWarpArg = Some b_dwa ->
    Genv.find_symbol (globalenv lp) LU._sSourceWarpNodeId = Some b_swn ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) -> LvlUpdFullInv f m ->
    (* case 20 (WARP_OP_GAME_OVER): save_file_reload *)
    (forall m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal SF.f_save_file_reload) nil t0 m1 vr1 ->
       LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (* default case: JRB warp destination invariant on returned ObjectWarpNode *)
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
    eval_funcall function_entry2 (globalenv lp) m (Internal LU.f_initiate_delayed_warp) nil t m' vr ->
    LvlUpdFullInv f m' /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof.
  intros lp f b_dwt b_dwa b_swn m t m' vr H70 Habi Hm Sdwt Sdwa Sswn Hv Hfi Hsfr Hdest Hdwa_int Hfc.
  pose proof Hm as ((_&Sdm&_&Swd&_&_&_&Sds&Scr&_&_&Sdw&_)&_).
  destruct (lui_dwop_nocred _ _ _ _ (lfi_ext _ _ Hfi)) as (op&Hop&Hno23&Hno24).
  destruct (Int.eq_dec op Int.zero) as [-> | Hop_nz].
  { destruct (op_full70_initiate_delayed_warp_idle lp (fb_lg f) m t m' vr (proj1 Hm) Hop Hfc) as [_ ->]; exact (conj Hfi Hv). }
  assert (LO_lu : linkorder LU.prog lp) by h_lo H70; assert (LO_ar : linkorder AR.prog lp) by h_lo H70.
  assert (LO_im : linkorder IM.prog lp) by h_lo H70; assert (LO_sf : linkorder SF.prog lp) by h_lo H70.
  assert (LO_ae : linkorder AE.prog lp) by h_lo H70.
  pose proof (lu_fb_W_disj (globalenv lp) f lu_ext_av Hm lu_ext_av_notin_protected) as Hgd_ext.
  pose proof (lu_fb_W_disj (globalenv lp) f lu_audio_av Hm lu_audio_av_notin_protected) as Hgd_aud.
  destruct (l_fo_ok LU.prog lp LU._ObjectWarpNode LU._node 0 LO_lu ltac:(vm_cast_no_check (eq_refl true))) as (own_co&Hown_co&Hown_su&Hown_fn).
  destruct (l_fo_ok LU.prog lp LU._WarpNode LU._destLevel 1 LO_lu ltac:(vm_cast_no_check (eq_refl true))) as (wn_co&Hwn_co&Hwn_su&Hwn_dl).
  destruct (l_fo_ok LU.prog lp LU._WarpNode LU._destArea 2 LO_lu ltac:(vm_cast_no_check (eq_refl true))) as (wn_co2&Hwn_co2&Hwn_su2&Hwn_da).
  destruct (l_fo_ok LU.prog lp LU._WarpNode LU._destNode 3 LO_lu ltac:(vm_cast_no_check (eq_refl true))) as (wn_co3&Hwn_co3&Hwn_su3&Hwn_dn).
  rewrite Hwn_co in Hwn_co2; inv Hwn_co2; rewrite Hwn_co in Hwn_co3; inv Hwn_co3.
  destruct (k_wd_fields lp H70) as (wd_co&Hwd_co&Hwd_ft&_&_).
  destruct (lo_resolves_symbol IM.prog lp IM._reset_dialog_render_state (Gfun (Internal IM.f_reset_dialog_render_state)) LO_im ltac:(vm_compute; reflexivity)) as [b_rd Srd].
  assert (Hfrd : Genv.find_funct_ptr (globalenv lp) b_rd = Some (Internal IM.f_reset_dialog_render_state))
    by exact (tmi_linkorder_fun IM.prog lp IM._reset_dialog_render_state IM.f_reset_dialog_render_state LO_im ltac:(vm_compute; reflexivity) b_rd Srd).
  destruct (lo_resolves_symbol SF.prog lp SF._save_file_reload (Gfun (Internal SF.f_save_file_reload)) LO_sf ltac:(vm_compute; reflexivity)) as [b_sr Ssr].
  assert (Hfsr : Genv.find_funct_ptr (globalenv lp) b_sr = Some (Internal SF.f_save_file_reload))
    by exact (tmi_linkorder_fun SF.prog lp SF._save_file_reload SF.f_save_file_reload LO_sf ltac:(vm_compute; reflexivity) b_sr Ssr).
  destruct (lo_resolves_symbol AE.prog lp AE._sound_banks_enable (Gfun (Internal AE.f_sound_banks_enable)) LO_ae ltac:(vm_compute; reflexivity)) as [b_sb Ssb].
  assert (Hfsb : Genv.find_funct_ptr (globalenv lp) b_sb = Some (Internal AE.f_sound_banks_enable))
    by exact (tmi_linkorder_fun AE.prog lp AE._sound_banks_enable AE.f_sound_banks_enable LO_ae ltac:(vm_compute; reflexivity) b_sb Ssb).
  destruct (lo_resolves_symbol AR.prog lp AR._area_get_warp_node (Gfun (Internal AR.f_area_get_warp_node)) LO_ar ltac:(vm_compute; reflexivity)) as [b_ag Sag].
  assert (Hfag : Genv.find_funct_ptr (globalenv lp) b_ag = Some (Internal AR.f_area_get_warp_node))
    by exact (tmi_linkorder_fun AR.prog lp AR._area_get_warp_node AR.f_area_get_warp_node LO_ar ltac:(vm_compute; reflexivity) b_ag Sag).
  destruct (lo_resolves_symbol SF.prog lp SF._check_if_should_set_warp_checkpoint (Gfun (Internal SF.f_check_if_should_set_warp_checkpoint)) LO_sf ltac:(vm_compute; reflexivity)) as [b_cw Scw].
  assert (Hfcw : Genv.find_funct_ptr (globalenv lp) b_cw = Some (Internal SF.f_check_if_should_set_warp_checkpoint))
    by exact (tmi_linkorder_fun SF.prog lp SF._check_if_should_set_warp_checkpoint SF.f_check_if_should_set_warp_checkpoint LO_sf ltac:(vm_compute; reflexivity) b_cw Scw).
  destruct (linkorder_resolves_internal lp LU.prog LU._warp_special LU.f_warp_special LO_lu ltac:(vm_compute; reflexivity)) as [b_ws [Sws Hfws]].
  destruct (linkorder_resolves_internal lp LU.prog LU._initiate_warp LU.f_initiate_warp LO_lu ltac:(vm_compute; reflexivity)) as [b_iw [Siw Hfiw]].
  destruct (linkorder_resolves_internal lp LU.prog LU._level_set_transition LU.f_level_set_transition LO_lu ltac:(vm_compute; reflexivity)) as [b_lst [Slst Hflst]].
  (* Split tick vs trigger directly on `dwt` load *)
  unfold LU.f_initiate_delayed_warp in Hfc; l2_inv_fn Hfc.
  match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence _ (Sifthenelse (Etempvar LU._t'3 _) _ _)) _ _ _ _ |- _ =>
    inv H0; [| exfalso; match goal with Ha : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => eapply l2_pure_exec in Ha; [contradiction | reflexivity] end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'29 _) _) _ _ _ _ |- _ =>
    destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs) as (?&?&Heop&Hif1&_) end.
  eapply lu_ev_gld in Heop; [| exact Sdw | reflexivity]; rewrite Hop in Heop; inv Heop; inv Hif1.
  assert (have_nz : Int.eq op Int.zero = false) by (destruct (Int.eq op Int.zero) eqn:E; [apply Int.same_if_eq in E; congruence | reflexivity]).
  match goal with He : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ => destruct (l_ev_cmp_int _ _ _ _ _ _ _ _ _ He) as (?&Hx&Ho); rewrite PTree.gss in Hx; inv Hx end.
  unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.sem_binarith, Cop.sem_cast, Cop.classify_cmp, typeconv, Int.cmp in Ho;
  cbn [Cop.classify_binarith Cop.binarith_type Cop.classify_cast typeof tshort tint Val.cmp_bool Val.of_bool Archi.ptr64] in Ho;
  change (Int.repr 0) with Int.zero in Ho; rewrite have_nz in Ho; inv Ho.
  match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => l2_bv Hb end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l2_if Hsq end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) (Sset LU._t'3 _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Ha : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => eapply l2_pure_exec in Ha; [contradiction | reflexivity] end] end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) (Sassign _ _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Ha : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => eapply l2_pure_exec in Ha; [contradiction | reflexivity] end] end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'30 _) (Sset LU._t'4 _)) _ _ _ _ |- _ =>
    destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hsq) as (vd&?&Hed&Ht4&_) end.
  eapply lu_ev_gld in Hed; [| exact Sdwt | reflexivity].
  assert (Hvd_int : exists dwt, vd = Vint dwt \/ vd = Vundef).
  { destruct vd as [|dwt| | | |]; [exists Int.zero; right; reflexivity | exists dwt; left; reflexivity | ..]; exfalso;
    pose proof (Mem.load_result _ _ _ _ _ Hed) as Hlr;
    change (size_chunk_nat Mint16signed) with 2%nat in Hlr; unfold decode_val in Hlr;
    match type of Hlr with context [proj_bytes ?bs] => destruct (proj_bytes bs) end; discriminate Hlr. }
  destruct Hvd_int as [dwt Hvd_eq]. destruct Hvd_eq as [-> | ->]; [|
    inv Ht4; match goal with He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with He : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ He) as (?&?&Ht&Hc&Hso) end;
    apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht; cbn in Hso; discriminate Hso].
  inv Ht4.
  match goal with He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
    destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ He) as (?&?&Ht&Hc&Hso) end.
  apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht.
  apply cl_eval_const_int_inv in Hc; subst.
  unfold Cop.sem_binary_operation, Cop.sem_sub, Cop.sem_binarith, Cop.sem_cast in Hso;
  cbn [Cop.classify_sub Cop.classify_binarith Cop.binarith_type Cop.classify_cast typeof tshort tint Archi.ptr64] in Hso; inv Hso.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tshort tint Archi.ptr64] in Hc; inv Hc end.
  set (dwt' := Int.sign_ext 16 (Int.sub dwt Int.one)).
  match goal with Hwr : exec_stmt _ _ _ _ _ (Sassign (Evar LU._sDelayedWarpTimer _) _) _ _ ?ms _ |- _ => inv Hwr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
    inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | rewrite Sdwt in *; match goal with E : Some _ = Some _ |- _ => inv E end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._t'4 _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha end.
  2:{ cbn [access_mode typeof tshort] in *; congruence. }
  match goal with Ham : access_mode _ = _ |- _ => cbn [access_mode typeof tshort] in Ham; try discriminate Ham; inv Ham end.
  match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in Hst; change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hst end.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tshort Archi.ptr64] in Hc; inv Hc end.
  match goal with Hst : Mem.store Mint16signed _ _ _ _ = Some _ |- _ => rename Hst into Hst_dwt end.
  match type of Hst_dwt with Mem.store Mint16signed _ ?bl 0 (Vint ?vv) = Some ?ms =>
    destruct (l2_store_dwt_preserves lp f bl (PTree.empty val) _ ms vv Hm Sdwt Hv Hfi Hst_dwt) as [Hfi1 Hv1] end.
  match goal with Ht3 : exec_stmt _ _ _ _ _ (Sset LU._t'3 _) _ _ _ _ |- _ =>
    inv Ht3; match goal with He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Hb : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ => destruct (l_ev_cmp_int _ _ _ _ _ _ _ _ _ Hb) as (?&Hx&Ho); rewrite PTree.gss in Hx; inv Hx end end.
  unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.sem_binarith, Cop.sem_cast, Cop.classify_cmp, typeconv, Int.cmp in Ho;
  cbn [Cop.classify_binarith Cop.binarith_type Cop.classify_cast typeof tshort tint Val.cmp_bool Val.of_bool Archi.ptr64] in Ho;
  change (Int.repr 0) with Int.zero in Ho; inv Ho.
  destruct (Int.eq dwt' Int.zero) eqn:Edwt.
  - (* Trigger case: dwt' = 0 *)
    match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => rename Hc into Hc_d end.
    cbn [Cop.sem_cast Cop.classify_cast typeof tbool tint Val.of_bool Archi.ptr64] in Hc_d.
    change (Int.repr 1) with Int.one in Hc_d.
    unfold dwt' in Edwt; rewrite Edwt in Hc_d; cbn in Hc_d; inv Hc_d.
  match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar LU._t'3 _) _ _) _ _ _ _ |- _ => inv Hif2 end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._t'3 _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end.
  match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => l2_bv Hb end.
  match goal with Htrig : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l2_if Htrig end.
  (* 1. reset_dialog_render_state() *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall None _ _) _) _ _ _ _ |- _ =>
    eapply lu_seq_n in Hsq; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hsq as (?&?&?&m_rd&Hc_rd&Hafter_rd&_) end.
  l2_call_res Hc_rd Srd Hfrd.
  destruct (op_full70_reset_dialog_render_state_preserves lp f _ _ m_rd _ H70 Habi Hm Hv1 Hfi1 ltac:(eassumption)) as [Hfi2 Hv2].
  (* 2. gDebugLevelSelect = 0 -> _t'2 = 0 *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset LU._t'27 _) _) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Ha : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => eapply l2_pure_exec in Ha; [contradiction | reflexivity] end] end.
  match goal with H27 : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'27 _) _) _ _ _ _ |- _ =>
    destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H27) as (?&?&Hed2&Hif_d&_) end.
  eapply lu_ev_gld in Hed2; [| exact Sds | reflexivity]; rewrite (lui_dbgsel_zero _ _ _ _ (lfi_ext _ _ Hfi2)) in Hed2; inv Hed2; inv Hif_d.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._t'27 _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end.
  match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => l2_bv Hb end.
  match goal with Hs : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l2_if Hs; inv Hs end.
  match goal with Hi : eval_expr _ _ _ _ (match _ with _ => _ end) _ |- _ => l2_if Hi; apply cl_eval_const_int_inv in Hi; subst end.
  match goal with Hif_t2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar LU._t'2 _) _ _) _ _ _ _ |- _ => inv Hif_t2 end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._t'2 _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end.
  match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => l2_bv Hb end.
  match goal with Hs : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => rename Hs into H27_if end.
  assert (Hf0_b : negb (Int.eq (Int.repr 0) Int.zero) = false) by (vm_compute; reflexivity).
  rewrite Hf0_b in H27_if; cbn iota in H27_if.
  (* 3. gCurrDemoInput = NULL *)
  match goal with H5 : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'5 _) _) _ _ _ _ |- _ =>
    destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H5) as (?&?&Hedm&Hif_dm&_) end.
  eapply lu_ev_gld in Hedm; [| exact Sdm | reflexivity]; rewrite (lui_demo_null _ _ _ _ (lfi_ext _ _ Hfi2)) in Hedm; inv Hedm; inv Hif_dm.
  match goal with He : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ => destruct (l_ev_t_ne_null _ _ _ _ _ _ He) as (?&Hp&Hz&_) end.
  rewrite PTree.gss in Hp; inv Hp; rewrite (Hz eq_refl) in *.
  match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => l2_bv Hb end.
  match goal with H6 : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => rename H6 into H6_if end.
  change (Int.eq Int.zero Int.zero) with true in H6_if; cbn [negb] in H6_if; cbn iota in H6_if.
  (* 4. switch (sDelayedWarpOp) *)
  destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H6_if) as (op2&?&Heop2&Hsw&_).
  eapply lu_ev_gld in Heop2; [| exact Sdw | reflexivity].
  destruct (lui_dwop_nocred _ _ _ _ (lfi_ext _ _ Hfi2)) as (op_v&Hop2&Hnc23&Hnc24); rewrite Hop2 in Heop2; inv Heop2.
  inv Hsw;
  match goal with He : eval_expr _ _ _ _ (Etempvar LU._t'6 _) _ |- _ => apply cl_eval_temp_inv in He; rewrite PTree.gss in He; inv He end;
  match goal with Hsa : Cop.sem_switch_arg _ _ = Some _ |- _ => cbn [Cop.sem_switch_arg typeof tshort] in Hsa; inv Hsa end.
  Local Ltac l2_sw_step Hsb :=
    cbn [select_switch select_switch_default select_switch_case] in Hsb;
    match type of Hsb with exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ => cbn [seq_of_labeled_statement] in Hsb end.
  assert (Hop_s : Int.signed op_v = Int.unsigned op_v \/ 2147483648 <= Int.unsigned op_v)
    by (unfold Int.signed; destruct (zlt (Int.unsigned op_v) Int.half_modulus); [left; reflexivity | right; change Int.half_modulus with 2147483648 in *; lia]).
  assert (Hnc23u : Int.unsigned op_v <> 23).
  { intro E; destruct Hop_s as [Hs|Hge]; [rewrite E in Hs; exact (Hnc23 Hs) | rewrite E in Hge; lia]. }
  assert (Hnc24u : Int.unsigned op_v <> 24).
  { intro E; destruct Hop_s as [Hs|Hge]; [rewrite E in Hs; exact (Hnc24 Hs) | rewrite E in Hge; lia]. }
  match goal with Hsb : exec_stmt _ _ _ _ _ (seq_of_labeled_statement (select_switch (Int.unsigned op_v) _)) _ _ _ _ |- _ =>
    rename Hsb into Hsb_sw end.
  unfold select_switch in Hsb_sw; cbn [select_switch_default select_switch_case] in Hsb_sw.
  destruct (zeq 20 (Int.unsigned op_v)) as [E20|N20].
  { (* case 20: save_file_reload + warp_special(-3) *)
     cbn [seq_of_labeled_statement] in Hsb_sw.
     inv Hsb_sw.
     2:{ match goal with Ha : exec_stmt _ _ _ _ _ (Ssequence (Scall None _ _) _) _ _ _ _ |- _ =>
           eapply lu_seq_n in Ha; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Ha as (?&?&?&m_sr&Hc_sr&Hws_r&_) end.
         l2_call_res Hc_sr Ssr Hfsr.
         destruct (Hsfr _ _ m_sr _ Hv2 Hfi2 ltac:(eassumption)) as [Hfi3 Hv3].
         eapply lu_seq_n in Hws_r; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hws_r as (?&?&?&m_ws&Hc_ws&Hbr&_).
         l2_call_res Hc_ws Sws Hfws.
         match goal with He : eval_expr _ _ _ _ (Eunop Oneg _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
         match goal with Hi : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in Hi; subst end.
         match goal with Ho : Cop.sem_unary_operation _ _ _ _ = Some _ |- _ => cbn in Ho; inv Ho end.
         match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end.
         inv Hbr.
         match goal with Hf0 : eval_funcall _ _ _ (Internal LU.f_warp_special) _ _ _ _ |- _ => rename Hf0 into Hws_fc end.
         destruct (op_full70_warp_special_preserves lp f _ _ _ _ _ H70 Hm Hv3 Hfi3 Hws_fc) as (_&_&Hfi4&Hu4).
         exact (conj Hfi4 (l2_val_nb f _ _ _ Hv3 Hu4)). }
     exfalso; match goal with Ha : exec_stmt _ _ _ _ _ (Ssequence (Scall None _ _) _) _ _ _ _ |- _ =>
       eapply lu_seq_n in Ha; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Ha as (?&?&?&?&?&Hws_r&_);
       eapply lu_seq_n in Hws_r; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hws_r as (?&?&?&?&?&Hbr&_);
       inv Hbr; contradiction end. }
  destruct (zeq 21 (Int.unsigned op_v)) as [E21|N21].
  { (* case 21: warp_special(-1) + sound_banks_enable *)
     cbn [seq_of_labeled_statement] in Hsb_sw.
     inv Hsb_sw.
     2:{ match goal with Ha : exec_stmt _ _ _ _ _ (Ssequence (Scall None _ _) _) _ _ _ _ |- _ =>
           eapply lu_seq_n in Ha; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Ha as (?&?&?&m_ws&Hc_ws&Hsb_r&_) end.
         l2_call_res Hc_ws Sws Hfws.
         match goal with He : eval_expr _ _ _ _ (Eunop Oneg _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
         match goal with Hi : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in Hi; subst end.
         match goal with Ho : Cop.sem_unary_operation _ _ _ _ = Some _ |- _ => cbn in Ho; inv Ho end.
         match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end.
         match goal with Hf0 : eval_funcall _ _ ?ma (Internal LU.f_warp_special) _ _ m_ws _ |- _ =>
           destruct (op_full70_warp_special_preserves lp f _ ma _ m_ws _ H70 Hm Hv2 Hfi2 Hf0) as (_&_&Hfi3&Hu3);
           pose proof (l2_val_nb f _ ma m_ws Hv2 Hu3) as Hv3 end.
         eapply lu_seq_n in Hsb_r; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hsb_r as (?&?&?&m_sb&Hc_sb&Hbr&_).
         l2_call_res Hc_sb Ssb Hfsb.
         repeat match goal with H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
           destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ H) as (?&?&?&?&?); clear H end.
         repeat match goal with H : eval_expr _ _ _ _ (Eunop _ _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
         repeat match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in H; subst end.
         repeat match goal with H : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn in H; inv H end.
         repeat match goal with H : Cop.sem_unary_operation _ _ _ _ = Some _ |- _ => cbn in H; inv H end.
         repeat match goal with H : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn in H; inv H end.
         inv Hbr.
         match goal with Hf0 : eval_funcall _ _ _ (Internal AE.f_sound_banks_enable) _ _ _ _ |- _ => rename Hf0 into Hsb_fc end.
         pose proof (op_full70_audio_menu_frames lp (lu_fb_W f) H70 Hgd_aud _ _ _ _ _ Hv3 (or_intror (or_intror (or_intror (or_intror (or_introl Hsb_fc)))))) as Hu4.
         match goal with Hc : context [Int.zero_ext 16] |- _ =>
           match type of Hc with match ?vv with _ => _ end = Some _ =>
             destruct vv; try discriminate Hc; inv Hc end end.
         match type of Hsb_fc with eval_funcall _ _ _ _ ?va_sb _ _ _ =>
           destruct (l_inv_unch_full lp f _ _ b_sb _ va_sb _ _ H70 Habi Hm Hfsb ltac:(repeat constructor) Hv3 Hfi3 Hu4 Hsb_fc) as [Hfi4 Hv4] end.
         exact (conj Hfi4 Hv4). }
     exfalso; match goal with Ha : exec_stmt _ _ _ _ _ (Ssequence (Scall None _ _) _) _ _ _ _ |- _ =>
       eapply lu_seq_n in Ha; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Ha as (?&?&?&?&?&Hsb_r&_);
       eapply lu_seq_n in Hsb_r; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hsb_r as (?&?&?&?&?&Hbr&_);
       inv Hbr; contradiction end. }
  destruct (zeq 22 (Int.unsigned op_v)) as [E22|N22].
  { (* case 22: warp_special(-2) *)
     cbn [seq_of_labeled_statement] in Hsb_sw.
     inv Hsb_sw.
     2:{ match goal with Ha : exec_stmt _ _ _ _ _ (Ssequence (Scall None _ _) _) _ _ _ _ |- _ =>
           eapply lu_seq_n in Ha; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Ha as (?&?&?&m_ws&Hc_ws&Hbr&_) end.
         l2_call_res Hc_ws Sws Hfws.
         match goal with He : eval_expr _ _ _ _ (Eunop Oneg _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
         match goal with Hi : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in Hi; subst end.
         match goal with Ho : Cop.sem_unary_operation _ _ _ _ = Some _ |- _ => cbn in Ho; inv Ho end.
         match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end.
         inv Hbr.
         match goal with Hf0 : eval_funcall _ _ _ (Internal LU.f_warp_special) _ _ _ _ |- _ => rename Hf0 into Hws_fc end.
         destruct (op_full70_warp_special_preserves lp f _ _ _ _ _ H70 Hm Hv2 Hfi2 Hws_fc) as (_&_&Hfi3&Hu3).
         exact (conj Hfi3 (l2_val_nb f _ _ _ Hv2 Hu3)). }
     exfalso; match goal with Ha : exec_stmt _ _ _ _ _ (Ssequence (Scall None _ _) _) _ _ _ _ |- _ =>
       eapply lu_seq_n in Ha; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Ha as (?&?&?&?&?&Hbr&_);
       inv Hbr; contradiction end. }
  destruct (zeq 23 (Int.unsigned op_v)) as [E23|N23]; [exfalso; congruence |].
  destruct (zeq 24 (Int.unsigned op_v)) as [E24|N24]; [exfalso; congruence |].
  { (* default: area_get_warp_node + initiate_warp + check_if_should_set_warp_checkpoint + level_set_transition *)
      cbn [seq_of_labeled_statement] in Hsb_sw.
      inv Hsb_sw.
      1:{ exfalso; match goal with Hb0 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Ssequence (Sset LU._t'12 _) _) _) _) _ _ _ Out_normal |- _ =>
            inv Hb0; [| contradiction];
            match goal with Haf : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset LU._t'8 _) _) _) _ _ _ Out_normal |- _ =>
              inv Haf; [| contradiction];
              match goal with Hc : exec_stmt _ _ _ _ _ (Ssequence (Scall None _ _) _) _ _ _ Out_normal |- _ =>
                inv Hc; [| contradiction];
                match goal with Ht : exec_stmt _ _ _ _ _ (Ssequence _ Sbreak) _ _ _ Out_normal |- _ =>
                  inv Ht; [match goal with Hbr : exec_stmt _ _ _ _ _ Sbreak _ _ _ Out_normal |- _ => inv Hbr end | contradiction] end end end end. }
      match goal with Hdef0 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Ssequence (Sset LU._t'12 _) _) _) _) _ _ _ _ |- _ =>
        rename Hdef0 into Hdef end.
      eapply lu_seq_n in Hdef; [| intros ? ? ? ? Hs; eapply l3_n_out_normal; [| exact Hs]; reflexivity].
      destruct Hdef as (?&?&?&m_ag&Hag_s&Hafter_ag&_).
      eapply lu_seq_n in Hag_s; [| intros ? ? ? ? Hs; eapply l3_n_out_normal; [| exact Hs]; reflexivity].
      destruct Hag_s as (?&?&?&m_ag0&H12_s&Hset_wn&_).
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H12_s) as (vswn&?&Heswn&Hc_ag&_).
      eapply lu_ev_gld in Heswn; [| exact Sswn | reflexivity].
      destruct vswn as [|swn| | | |];
        try (solve [l2_call_res Hc_ag Sag Hfag;
          match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._t'12 _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end;
          match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; discriminate Hc end]).
      l2_call_res Hc_ag Sag Hfag.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._t'12 _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end.
      match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tshort tuchar Archi.ptr64] in Hc; inv Hc end.
      match goal with Hf0 : eval_funcall _ _ _ (Internal AR.f_area_get_warp_node) _ _ _ _ |- _ =>
        rename Hf0 into Hf_ag end.
      pose proof (op_full70_leaf_ext_frames lp (lu_fb_W f) H70 Hgd_ext _ _ _ _ _ Hv2 (or_intror (or_intror (or_intror (or_introl Hf_ag))))) as Hu_ag.
      match type of Hf_ag with eval_funcall _ _ ?ma _ ?va _ ?mb _ =>
        destruct (l_inv_unch_full lp f ma mb b_ag _ va _ _ H70 Habi Hm Hfag ltac:(repeat constructor) Hv2 Hfi2 Hu_ag Hf_ag) as [Hfi3 Hv3];
        rename ma into m_rd0; rename mb into m_ag0 end.
      inv Hset_wn.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._t'1 _) _ |- _ => apply cl_eval_temp_inv in Ht; cbn [set_opttemp] in Ht; rewrite PTree.gss in Ht; inv Ht end.
      (* initiate_warp *)
      match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset LU._t'8 _) _) _) _ _ _ _ |- _ =>
        eapply lu_seq_n in Hsq; [| intros ? ? ? ? Hs; eapply l3_n_out_normal; [| exact Hs]; reflexivity];
        destruct Hsq as (?&?&?&m_iw&Hiw_s&Hafter_iw&_) end.
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hiw_s) as (vdl&?&Hedl&H9_s&_).
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H9_s) as (vda&?&Heda&H10_s&_).
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H10_s) as (vdn&?&Hedn&H11_s&_).
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H11_s) as (varg&?&Hearg&Hc_iw&_).
      (* Extract b_wn, o_wn and destLevel/destArea/destNode loads cleanly *)
      match type of Hedl with eval_expr _ _ _ ?m_ev _ _ =>
        match type of Hf_ag with eval_funcall _ _ _ _ _ _ _ ?vr_ag =>
          assert (Hdl_ld_ex : exists b_wn o_wn,
            vr_ag = Vptr b_wn o_wn /\
            Mem.load Mint8unsigned m_ev b_wn (Ptrofs.unsigned (Ptrofs.add o_wn (Ptrofs.repr 1))) = Some vdl /\
            Mem.load Mint8unsigned m_ev b_wn (Ptrofs.unsigned (Ptrofs.add o_wn (Ptrofs.repr 2))) = Some vda /\
            Mem.load Mint8unsigned m_ev b_wn (Ptrofs.unsigned (Ptrofs.add o_wn (Ptrofs.repr 3))) = Some vdn) end end.
      { inv Hedl; match goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx; [| solve [match goal with Ht : typeof _ = Tunion _ _ |- _ => cbn [typeof] in Ht; discriminate Ht end]] end.
        match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end.
        match goal with Hg : (genv_cenv _) ! LU._WarpNode = Some _ |- _ => assert_fails (constr_eq Hg Hwn_co); rewrite Hwn_co in Hg; inv Hg end.
        match goal with Hf_o : field_offset _ LU._destLevel _ = OK _ |- _ => assert_fails (constr_eq Hf_o Hwn_dl); rewrite Hwn_dl in Hf_o; inv Hf_o end.
        match goal with Hd : deref_loc _ _ _ _ _ vdl |- _ => rename Hd into Hd1 end.
        cbn [typeof] in Hd1; apply l3_deref_u8 in Hd1.
        match goal with He_n : eval_expr _ _ _ _ (Efield _ LU._node _) _ |- _ => inv He_n end.
        match goal with Hl_n : eval_lvalue _ _ _ _ (Efield _ LU._node _) _ _ _ |- _ => inv Hl_n; [| solve [match goal with Ht : typeof _ = Tunion _ _ |- _ => cbn [typeof] in Ht; discriminate Ht end]] end.
        match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end.
        match goal with Hg : (genv_cenv _) ! LU._ObjectWarpNode = Some _ |- _ => assert_fails (constr_eq Hg Hown_co); rewrite Hown_co in Hg; inv Hg end.
        match goal with Hf_o : field_offset _ LU._node _ = OK _ |- _ => assert_fails (constr_eq Hf_o Hown_fn); rewrite Hown_fn in Hf_o; inv Hf_o end.
        match goal with Hd : deref_loc _ _ _ _ _ (Vptr _ _) |- _ => cbn [typeof] in Hd; apply l3_deref_st in Hd; inv Hd end.
        match goal with He_d : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He_d end.
        match goal with Hl_d : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl_d end.
        match goal with Hd : deref_loc _ _ _ _ _ (Vptr _ _) |- _ => cbn [typeof] in Hd; apply l3_deref_st in Hd; inv Hd end.
        match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._warpNode _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end.
        rewrite Ptrofs.add_zero in Hd1.
        inv Heda; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [| solve [match goal with Ht : typeof _ = Tunion _ _ |- _ => cbn [typeof] in Ht; discriminate Ht end]] end.
        match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end.
        match goal with Hg : (genv_cenv _) ! LU._WarpNode = Some _ |- _ => assert_fails (constr_eq Hg Hwn_co); rewrite Hwn_co in Hg; inv Hg end.
        match goal with Hf_o : field_offset _ LU._destArea _ = OK _ |- _ => assert_fails (constr_eq Hf_o Hwn_da); rewrite Hwn_da in Hf_o; inv Hf_o end.
        match goal with Hd : deref_loc _ _ _ _ _ vda |- _ => rename Hd into Hd2 end.
        cbn [typeof] in Hd2; apply l3_deref_u8 in Hd2.
        match goal with He_n : eval_expr _ _ _ _ (Efield _ LU._node _) _ |- _ => inv He_n end.
        match goal with Hl_n : eval_lvalue _ _ _ _ (Efield _ LU._node _) _ _ _ |- _ => inv Hl_n; [| solve [match goal with Ht : typeof _ = Tunion _ _ |- _ => cbn [typeof] in Ht; discriminate Ht end]] end.
        match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end.
        match goal with Hg : (genv_cenv _) ! LU._ObjectWarpNode = Some _ |- _ => assert_fails (constr_eq Hg Hown_co); rewrite Hown_co in Hg; inv Hg end.
        match goal with Hf_o : field_offset _ LU._node _ = OK _ |- _ => assert_fails (constr_eq Hf_o Hown_fn); rewrite Hown_fn in Hf_o; inv Hf_o end.
        match goal with Hd : deref_loc _ _ _ _ _ (Vptr _ _) |- _ => cbn [typeof] in Hd; apply l3_deref_st in Hd; inv Hd end.
        match goal with He_d : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He_d end.
        match goal with Hl_d : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl_d end.
        match goal with Hd : deref_loc _ _ _ _ _ (Vptr _ _) |- _ => cbn [typeof] in Hd; apply l3_deref_st in Hd; inv Hd end.
        match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._warpNode _) _ |- _ =>
          apply cl_eval_temp_inv in Ht; rewrite PTree.gso in Ht; [| vm_compute; discriminate]; rewrite PTree.gss in Ht; inv Ht end.
        rewrite Ptrofs.add_zero in Hd2.
        inv Hedn; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [| solve [match goal with Ht : typeof _ = Tunion _ _ |- _ => cbn [typeof] in Ht; discriminate Ht end]] end.
        match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end.
        match goal with Hg : (genv_cenv _) ! LU._WarpNode = Some _ |- _ => assert_fails (constr_eq Hg Hwn_co); rewrite Hwn_co in Hg; inv Hg end.
        match goal with Hf_o : field_offset _ LU._destNode _ = OK _ |- _ => assert_fails (constr_eq Hf_o Hwn_dn); rewrite Hwn_dn in Hf_o; inv Hf_o end.
        match goal with Hd : deref_loc _ _ _ _ _ vdn |- _ => rename Hd into Hd3 end.
        cbn [typeof] in Hd3; apply l3_deref_u8 in Hd3.
        match goal with He_n : eval_expr _ _ _ _ (Efield _ LU._node _) _ |- _ => inv He_n end.
        match goal with Hl_n : eval_lvalue _ _ _ _ (Efield _ LU._node _) _ _ _ |- _ => inv Hl_n; [| solve [match goal with Ht : typeof _ = Tunion _ _ |- _ => cbn [typeof] in Ht; discriminate Ht end]] end.
        match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end.
        match goal with Hg : (genv_cenv _) ! LU._ObjectWarpNode = Some _ |- _ => assert_fails (constr_eq Hg Hown_co); rewrite Hown_co in Hg; inv Hg end.
        match goal with Hf_o : field_offset _ LU._node _ = OK _ |- _ => assert_fails (constr_eq Hf_o Hown_fn); rewrite Hown_fn in Hf_o; inv Hf_o end.
        match goal with Hd : deref_loc _ _ _ _ _ (Vptr _ _) |- _ => cbn [typeof] in Hd; apply l3_deref_st in Hd; inv Hd end.
        match goal with He_d : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He_d end.
        match goal with Hl_d : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl_d end.
        match goal with Hd : deref_loc _ _ _ _ _ (Vptr _ _) |- _ => cbn [typeof] in Hd; apply l3_deref_st in Hd; inv Hd end.
        match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._warpNode _) _ |- _ =>
          apply cl_eval_temp_inv in Ht; do 2 (rewrite PTree.gso in Ht; [| vm_compute; discriminate]); rewrite PTree.gss in Ht; inv Ht end.
        rewrite Ptrofs.add_zero in Hd3.
        do 2 eexists; exact (conj eq_refl (conj Hd1 (conj Hd2 Hd3))). }
      destruct Hdl_ld_ex as (b_wn&o_wn&Hwn_eq&Hdl_ld&Hda_ld&Hdn_ld); rewrite Hwn_eq in Hf_ag.
      (* Linearly rule out non-Vint for vdl, vda, vdn, varg (4 * 6 instead of 6^4!) *)
      l2_call_res Hc_iw Siw Hfiw.
      assert (Hdl_i : exists dl, vdl = Vint dl) by
        (destruct vdl as [|dl| | | |]; [| exists dl; reflexivity | ..];
         exfalso; repeat match goal with H : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ =>
           destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ H) as (?&?&?&?&?); clear H end;
         match goal with H : eval_expr _ _ _ _ (Etempvar LU._t'8 _) _ |- _ =>
           apply cl_eval_temp_inv in H; do 3 (rewrite PTree.gso in H; [| vm_compute; discriminate]); rewrite PTree.gss in H; inv H end;
         match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in H; subst end;
         match goal with H : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn in H; discriminate H end).
      assert (Hda_i : exists da, vda = Vint da) by
        (destruct vda as [|da| | | |]; [| exists da; reflexivity | ..];
         exfalso; match goal with H : eval_expr _ _ _ _ (Etempvar LU._t'9 _) _ |- _ =>
           apply cl_eval_temp_inv in H; do 2 (rewrite PTree.gso in H; [| vm_compute; discriminate]); rewrite PTree.gss in H; inv H end;
         match goal with H : Cop.sem_cast _ _ tshort _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tuchar tshort tint Archi.ptr64] in H; discriminate H end).
      assert (Hdn_i : exists dn, vdn = Vint dn) by
        (destruct vdn as [|dn| | | |]; [| exists dn; reflexivity | ..];
         exfalso; match goal with H : eval_expr _ _ _ _ (Etempvar LU._t'10 _) _ |- _ =>
           apply cl_eval_temp_inv in H; rewrite PTree.gso in H; [| vm_compute; discriminate]; rewrite PTree.gss in H; inv H end;
         match goal with H : Cop.sem_cast _ _ tshort _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tuchar tshort tint Archi.ptr64] in H; discriminate H end).
      assert (Ha3_i : exists a3, varg = Vint a3) by
        (eapply lu_ev_gld in Hearg; [| exact Sdwa | reflexivity];
         exact (Hdwa_int _ _ Hv3 Hfi3 Hearg)).
      destruct Hdl_i as [dl ->]; destruct Hda_i as [da ->]; destruct Hdn_i as [dn ->]; destruct Ha3_i as [a3 ->].
      repeat match goal with H : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ =>
        destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ H) as (?&?&?&?&?); clear H end.
      match goal with H : eval_expr _ _ _ _ (Etempvar LU._t'8 _) _ |- _ =>
        apply cl_eval_temp_inv in H; do 3 (rewrite PTree.gso in H; [| vm_compute; discriminate]); rewrite PTree.gss in H; inv H end.
      match goal with H : eval_expr _ _ _ _ (Etempvar LU._t'9 _) _ |- _ =>
        apply cl_eval_temp_inv in H; do 2 (rewrite PTree.gso in H; [| vm_compute; discriminate]); rewrite PTree.gss in H; inv H end.
      match goal with H : eval_expr _ _ _ _ (Etempvar LU._t'10 _) _ |- _ =>
        apply cl_eval_temp_inv in H; rewrite PTree.gso in H; [| vm_compute; discriminate]; rewrite PTree.gss in H; inv H end.
      match goal with H : eval_expr _ _ _ _ (Etempvar LU._t'11 _) _ |- _ =>
        apply cl_eval_temp_inv in H; rewrite PTree.gss in H; inv H end.
      repeat match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in H; subst end.
      repeat match goal with H : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn in H; inv H end.
      repeat match goal with H : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tuchar tshort tint Archi.ptr64] in H; inv H end.
      match type of Hf_ag with eval_funcall _ _ ?m_a _ _ _ ?m_b _ =>
        pose proof (Hdest m_a swn _ m_b _ _ dl da dn Hv2 Hfi2 ltac:(eassumption) ltac:(eassumption) Hdl_ld Hda_ld Hdn_ld) as Hjrb_d end.
      match goal with Hf0 : eval_funcall _ _ _ (Internal LU.f_initiate_warp) _ _ _ _ |- _ => rename Hf0 into Hf_iw end.
      assert (Hze_se : forall x, Int.zero_ext 8 (Int.sign_ext 16 x) = Int.zero_ext 8 x).
      { intro xx; apply Int.same_bits_eq; intros i Hi;
        rewrite Int.bits_zero_ext by lia; destruct (zlt i 8) as [Hlt|];
        [rewrite Int.bits_sign_ext by lia; rewrite zlt_true by lia; rewrite Int.bits_zero_ext by lia; rewrite zlt_true by lia; reflexivity
        | rewrite Int.bits_zero_ext by lia; rewrite zlt_false by lia; reflexivity]. }
      cbn [Cop.sem_and Cop.sem_binarith Cop.classify_binarith Cop.sem_cast Cop.classify_cast Cop.binarith_type typeof tuchar tshort tint Archi.ptr64] in Hf_iw.
      assert (Hjrb_d' : Int.unsigned (Int.zero_ext 8 (Int.sign_ext 16 (Int.and dl (Int.repr 127)))) = 12 ->
        Int.unsigned (Int.zero_ext 8 (Int.sign_ext 16 da)) = 1 ->
        Int.unsigned (Int.zero_ext 8 (Int.sign_ext 16 dn)) = 10)
        by (rewrite !Hze_se; exact Hjrb_d).
      match type of Hf_iw with eval_funcall _ _ ?ma _ _ _ ?mb _ =>
        destruct (op_full70_initiate_warp_preserves lp f _ _ _ _ ma _ mb _ H70 Habi Hm Hv3 Hjrb_d' Hfi3 Hf_iw) as [Hfi4 Hu_iw];
        pose proof (l2_val_nb f _ ma mb Hv3 Hu_iw) as Hv4 end.
      (* check_if_should_set_warp_checkpoint *)
      eapply lu_seq_n in Hafter_iw; [| intros ? ? ? ? Hs; inv Hs; reflexivity].
      destruct Hafter_iw as (?&?&?&m_cw&Hc_cw&Htail&_).
      l2_call_res Hc_cw Scw Hfcw.
      match goal with Hf0 : eval_funcall _ _ _ (Internal SF.f_check_if_should_set_warp_checkpoint) _ _ _ _ |- _ => rename Hf0 into Hf_cw end.
      match type of Hf_cw with eval_funcall _ _ ?ma _ ?va _ ?mb _ =>
        pose proof (op_full70_audio_menu_frames lp (lu_fb_W f) H70 Hgd_aud _ _ _ _ _ Hv4 ltac:(do 12 right; exact Hf_cw)) as Hu_cw;
        destruct (l3_cw_inv lp f ma va _ mb _ Hm Hv4 Hfi4 Hu_cw Hf_cw) as [Hfi5 Hv5] end.
      (* if (sWarpDest.type != 1) level_set_transition(2, NULL); break (or Sskip) *)
      inv Htail.
      - (* Hbr : Sbreak (or Sskip) *)
        match goal with Hfin : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'7 _) _) _ _ _ Out_normal |- _ =>
          rename Hfin into Hfin_n end.
        eapply lu_seq_n in Hfin_n; [| intros ? ? ? ? Hs; inv Hs; reflexivity].
        destruct Hfin_n as (?&?&?&m_t&Ht_s&Hif_t&_).
        assert (m_t = m_cw) by (inv Ht_s; reflexivity); subst m_t.
        match goal with Hbr : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hbr end.
        inv Hif_t.
        match goal with Hs : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
          destruct bb; [| inv Hs; exact (conj Hfi5 Hv5)] end.
        match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => l2_call_res Hc Slst Hflst end.
        repeat match goal with H : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
        repeat match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in H; subst end.
        repeat match goal with H : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tshort tint tptr tvoid Archi.ptr64] in H; inv H end.
        match goal with Hf0 : eval_funcall _ _ _ (Internal LU.f_level_set_transition) _ _ _ _ |- _ => rename Hf0 into Hlst_fc end.
        change (Int.repr 0) with Int.zero in Hlst_fc.
        destruct (op_full70_level_set_transition_preserves lp f _ (Vint Int.zero) m_cw _ _ _ Hm (or_introl eq_refl) Hv5 Hfi5 Hlst_fc) as (_&Hfi6&Hu6).
        exact (conj Hfi6 (l2_val_nb f _ _ _ Hv5 Hu6)).
      - (* Hfin with out <> Out_normal: impossible *)
        exfalso; match goal with Hfin : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'7 _) _) _ _ _ _ |- _ =>
          eapply l3_n_out_normal in Hfin; [contradiction | reflexivity] end. }
  - (* Tick case: dwt' <> 0 -> Sskip *)
    match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => rename Hc into Hc_d end.
    cbn [Cop.sem_cast Cop.classify_cast typeof tbool tint Val.of_bool Archi.ptr64] in Hc_d.
    change (Int.repr 1) with Int.one in Hc_d.
    unfold dwt' in Edwt; rewrite Edwt in Hc_d; cbn in Hc_d; inv Hc_d.
    match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar LU._t'3 _) _ _) _ _ _ _ |- _ => inv Hif2 end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._t'3 _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end.
    match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => l2_bv Hb end.
    match goal with Hs : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l2_if Hs; inv Hs end.
    exact (conj Hfi1 Hv1).
Qed.

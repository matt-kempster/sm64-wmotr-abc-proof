(* OpTopLvlInitFull70I.v -- `play_mode_change_area`,                      *)
(* `reset_dialog_render_state`, & FULL `update_hud_values` (0 callee hyps!).*)
From Coq Require Import Bool ZArith List Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Floats Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario object_list_processor save_file surface_collision area
  level_update game_init debug audio_external sound_init ingame_menu camera.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpTopInit70 OpTopROTables70
  OpTopMarioGeoInputsA OpTopMarioGeoInputsB OpTopSave40NoBlk70
  OpTopLvlInitFull70A OpTopLvlInitFull70B OpTopLvlInitFull70C OpTopLvlInitFull70D
  OpTopLvlInitFull70E OpTopLvlInitFull70F OpTopLvlInitFull70G OpTopLvlInitFull70H
  OpUnified0xAInvariant OpTopActionClosureRawA OpSaveFileRestA.
Local Open Scope Z_scope.
Local Opaque level_update.prog area.prog audio_external.prog sound_init.prog
  ingame_menu.prog save_file.prog camera.prog prog_comp_env.
Module LU := level_update. Module AR := area. Module AE := audio_external.
Module SI := sound_init. Module IM := ingame_menu. Module SF := save_file.
Module CM := camera.

(* 1. Fast `play_mode_change_area` Closure *)
Theorem op_full70_play_mode_change_area_full :
  forall lp (f : LvlUpdFullBlocks) m t m' vr,
    jrb_linked_full_70 lp -> LvlUpdFullBlocksMatch (globalenv lp) f ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) -> LvlUpdFullInv f m ->
    (forall m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal LU.f_basic_update) [Vptr (lb_ttmr (fb_lg f)) Ptrofs.zero] t0 m1 vr1 ->
       LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    (forall cam_p m0 t0 m1 vr1, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
       eval_funcall function_entry2 (globalenv lp) m0 (Internal CM.f_update_camera) [cam_p] t0 m1 vr1 ->
       LvlUpdFullInv f m1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m1 b)) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal LU.f_play_mode_change_area) nil t m' vr ->
    LvlUpdFullInv f m'.
Proof.
  intros lp f m t m' vr H70 Hm Hv Hfi Hbu Hcam Hfc.
  pose proof (proj1 Hm) as (_&_&_&_&Stu&Stt&_&_&_&_&_&_&Sbas&_).
  assert (LO_lu : linkorder LU.prog lp) by h_lo H70; assert (LO_cm : linkorder CM.prog lp) by h_lo H70.
  destruct (linkorder_resolves_internal lp LU.prog LU._basic_update LU.f_basic_update LO_lu ltac:(vm_compute; reflexivity)) as [bb [Sbb Hfb]]; rewrite Sbas in Sbb; inv Sbb.
  destruct (lo_resolves_symbol CM.prog lp CM._update_camera (Gfun (Internal CM.f_update_camera)) LO_cm ltac:(vm_compute; reflexivity)) as [bc Sbc].
  assert (Hfc_c : Genv.find_funct_ptr (globalenv lp) bc = Some (Internal CM.f_update_camera))
    by exact (tmi_linkorder_fun CM.prog lp CM._update_camera CM.f_update_camera LO_cm ltac:(vm_compute; reflexivity) bc Sbc).
  destruct (linkorder_resolves_internal lp LU.prog LU._set_play_mode LU.f_set_play_mode LO_lu ltac:(vm_compute; reflexivity)) as [bs [Sbs Hfs]].
  destruct (lui_tupd_ok _ _ _ _ (lfi_ext _ _ Hfi)) as (vtu & Htu & Hvtu).
  unfold LU.f_play_mode_change_area in Hfc; inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [fn_vars fn_params fn_temps fn_body bind_parameter_temps create_undef_temps] in *;
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end; match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end;
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    eapply lu_seq_n in H; [| intros ? ? ? ? Hs;
      eapply lu_seq_n in Hs; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Hs as (?&?&?&?&?&Hif&_);
      inv Hif; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end;
      [match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in Hq; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Hq as (?&?&?&?&?&Hq2&_); eapply lu_seq_n in Hq2; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Hq2 as (?&?&?&?&?&Hsc&_); inv Hsc; reflexivity end
      | match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in Hq; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Hq as (?&?&?&?&?&Hif2&_); inv Hif2; match goal with Hb2 : Cop.bool_val _ _ _ = Some ?bb2 |- _ => destruct bb2 end; [match goal with Hq2 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in Hq2; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Hq2 as (?&?&?&?&?&Hsc&_); inv Hsc; reflexivity end | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; reflexivity end] end]];
    destruct H as (?&?&?&ma1&H1_blk&Htail&_) end.
  assert (H1 : LvlUpdFullInv f ma1 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block ma1 b)).
  { eapply lu_seq_n in H1_blk; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct H1_blk as (?&?&?&m0&Hs4&Hif&_).
    inv Hs4; match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_gld in He; [| exact Stu | reflexivity]; rewrite Htu in He; inv He end.
    inv Hif; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end.
    - match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in Hq; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hq as (?&?&?&m0'&Hs7&Hq2&_) end;
      eapply lu_seq_n in Hq2; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hq2 as (?&?&?&m0''&Hs8&Hsc&_);
      assert (m0'' = m0) by (inv Hs7; inv Hs8; reflexivity); subst m0'';
      inv Hsc; match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_fn in He; [| exact Sbc | do 3 eexists; reflexivity]; subst end;
      match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => cbn [Genv.find_funct] in Hfp; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|Hn]; [| exfalso; exact (Hn eq_refl)]; rewrite Hfc_c in Hfp; inv Hfp end;
      match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [Cop.classify_fun typeof] in Hcf; inv Hcf end;
      match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end; match goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end;
      exact (Hcam _ m0 _ ma1 _ Hv Hfi ltac:(eassumption)).
    - match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in Hq; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hq as (?&?&?&m0'&Hs5&Hif2&_) end;
      inv Hs5; match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_gld in He; [| exact Stu | reflexivity]; rewrite Htu in He; inv He end;
      inv Hif2; match goal with Hb2 : Cop.bool_val _ _ _ = Some ?bb2 |- _ => destruct bb2 end;
        [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; exact (conj Hfi Hv) end];
      match goal with Hq2 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in Hq2; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hq2 as (?&?&?&m0''&Hs6&Hsc&_) end;
      inv Hs6; match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_gld in He; [| exact Stu | reflexivity]; rewrite Htu in He; inv He end;
      destruct Hvtu as [->|[->| ->]];
      [exfalso; inv Hsc; match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He; [rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => cbn in Hfp; discriminate Hfp end
      | exfalso; inv Hsc; match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He; [rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => cbn in Hfp; discriminate Hfp end
      | inv Hsc; match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He; [rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
        match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => cbn [Genv.find_funct] in Hfp; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|Hn]; [| exfalso; exact (Hn eq_refl)]; rewrite Hfb in Hfp; inv Hfp end;
        match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [Cop.classify_fun typeof] in Hcf; inv Hcf end;
        match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end; match goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end;
        match goal with He : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
        match goal with Hv0 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hv0; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | match goal with Hg : Genv.find_symbol _ _ = _ |- _ => rewrite Stt in Hg; inv Hg end] end;
        match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof Archi.ptr64] in Hc; inv Hc end;
        exact (Hbu m0'' _ ma1 _ Hv Hfi ltac:(eassumption))]. }
  destruct H1 as [Hfi1 Hv1].
  eapply lu_seq_n in Htail; [| intros ? ? ? ? Hs; eapply lu_seq_n in Hs; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Hs as (?&?&?&?&?&Hif&_); inv Hif; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end; [match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in Hq; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Hq as (?&?&?&?&?&Hsa&_); inv Hsa; reflexivity end | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; reflexivity end]].
  destruct Htail as (?&?&?&ma2&Hdec&Htail2&_).
  assert (Hst2 : LvlUpdFullInv f ma2 /\ (forall b o, lu_fb_W f b o -> Mem.valid_block ma2 b)).
  { eapply lu_seq_n in Hdec; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hdec as (?&?&?&ma1'&Hs2&Hif&_); assert (ma1' = ma1) by (inv Hs2; reflexivity); subst ma1'.
    inv Hif; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end; [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; exact (conj Hfi1 Hv1) end].
    match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in Hq; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hq as (?&?&?&ma1''&Hs3&Hsa&_); assert (ma1'' = ma1) by (inv Hs3; reflexivity); subst ma1'' end.
    eapply h_sassign_ttmr_preserves; [exact Hm | exact Hv1 | exact Hfi1 | | exact Hsa]; left; reflexivity. }
  destruct Hst2 as [Hfi2 Hv2].
  eapply lu_seq_n in Htail2; [| intros ? ? ? ? Hs; eapply lu_seq_n in Hs; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Hs as (?&?&?&?&?&Hif&_); inv Hif; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end; [match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in Hq; [| intros ? ? ? ? Hs0; inv Hs0; reflexivity]; destruct Hq as (?&?&?&?&?&Hsc&_); inv Hsc; reflexivity end | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; reflexivity end]].
  destruct Htail2 as (?&?&?&ma3&Hfin&Hret&_); assert (ma3 = m') by (inv Hret; reflexivity); subst ma3.
  eapply lu_seq_n in Hfin; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hfin as (?&?&?&ma2'&Hs1&Hif&_).
  assert (ma2' = ma2) by (inv Hs1; reflexivity); subst ma2'.
  inv Hif; match goal with Hb : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end; [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; exact Hfi2 end].
  match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply lu_seq_n in Hq; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hq as (?&?&?&ma2b&Htu0&Hspm&_) end.
  destruct (h_sassign_tupd_null_preserves lp f _ _ ma2 _ _ ma2b _ Hm Hv2 Hfi2 (ltac:(do 3 eexists; reflexivity)) Htu0) as [Hfi2b Hv2b].
  inv Hspm; match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lu_ev_fn in He; [| exact Sbs | do 3 eexists; reflexivity]; subst end;
  match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => cbn [Genv.find_funct] in Hfp; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|Hn]; [| exfalso; exact (Hn eq_refl)]; rewrite Hfs in Hfp; inv Hfp end;
  repeat match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [Cop.classify_fun typeof] in Hcf; inv Hcf end;
  repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl | Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end;
  repeat match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
  repeat match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof] in Hc; inv Hc end;
  exact (proj2 (op_full70_set_play_mode_preserves lp f Int.zero ma2b _ m' _ H70 Hm (or_introl eq_refl) Hv2b Hfi2b ltac:(eassumption))).
Qed.

(* 2. `update_hud_values` Byte-Level Framing (`numLives` @ 0xAD = 173!) *)
Local Lemma i_ms_numlives_ok :
  match (prog_comp_env LU.prog) ! LU._MarioState with
  | Some co => complete_members (prog_comp_env LU.prog) (co_members co) &&
      match field_offset (prog_comp_env LU.prog) LU._numLives (co_members co) with OK (o', Full) => Z.eqb o' 173 | _ => false end
  | None => false end = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Definition lu_bm_lives_W (f : LvlUpdFullBlocks) (b : block) (o : Z) : Prop :=
  lu_fb_W f b o /\ (b <> fb_bm f \/ o <> 173).

Lemma i_unch_lives_preserves_full : forall lp (f : LvlUpdFullBlocks) m m'
  (Hvb : Mem.valid_block m' (lb_dbgtxt (fb_lg f)) /\ Mem.valid_block m' (lb_dbgsel (fb_lg f)) /\ Mem.valid_block m' (lb_cred (fb_lg f)) /\ Mem.valid_block m' (lb_demo (fb_lg f)))
  (Hnb : spec_mem_no_blk (lb_dbgtxt (fb_lg f)) m' /\ spec_mem_no_blk (lb_dbgsel (fb_lg f)) m' /\ spec_mem_no_blk (lb_cred (fb_lg f)) m' /\ spec_mem_no_blk (lb_demo (fb_lg f)) m'),
  LvlUpdFullBlocksMatch (globalenv lp) f ->
  Mem.unchanged_on (lu_bm_lives_W f) m m' ->
  Mem.valid_block m (fb_crs f) -> Mem.valid_block m (fb_area f) ->
  LvlUpdFullInv f m -> LvlUpdFullInv f m'.
Proof.
  intros lp f m m' Hvb Hnb Hm Hu Vc Va [He Hb Ha Hs].
  pose proof Hm as ((Sm&Sdm&Sca&Swd&Stu&Stt&Ssp&Sds&Scr&Smn&Sdt&Sdw&_)&Ssv&Sct&Ssf&Scrs&Slv&Sar&Scc&Sbm&Spo).
  assert (Hne : forall i b, Genv.find_symbol (globalenv lp) i = Some b -> i <> object_list_processor._gMarioStates -> b <> fb_bm f)
    by (intros i b Hs0 Ni; eapply Genv.global_addresses_distinct; [exact Ni | exact Hs0 | exact Sbm]).
  assert (Hld : forall ch b o v, (forall x, o <= x < o + size_chunk ch -> lu_bm_lives_W f b x) -> Mem.load ch m b o = Some v -> Mem.load ch m' b o = Some v)
    by (intros ch b o v Hw Hl; eapply Mem.load_unchanged_on; [exact Hu | exact Hw | exact Hl]).
  assert (Hld_o : forall ch b o v, lu_fb_W f b 0 -> b <> fb_bm f -> Mem.load ch m b o = Some v -> Mem.load ch m' b o = Some v)
    by (intros ch b o v Hw Hn Hl; eapply Hld; [intros x _; exact (conj Hw (or_introl Hn)) | exact Hl]).
  assert (Hld_bm : forall ch o v, (o + size_chunk ch <= 173 \/ 174 <= o) -> Mem.load ch m (fb_bm f) o = Some v -> Mem.load ch m' (fb_bm f) o = Some v)
    by (intros ch o v Ho Hl; eapply Hld; [intros x Hx; split; [h_in_prot | right; lia] | exact Hl]).
  assert (Hrev_o : forall ch b o v, lu_fb_W f b 0 -> b <> fb_bm f -> Mem.valid_block m b -> Mem.load ch m' b o = Some v -> Mem.load ch m b o = Some v)
    by (intros ch b o v Hw Hn Hv Hl'; pose proof (Mem.load_valid_access _ _ _ _ _ Hl') as [Hp Hal]; destruct (Mem.valid_access_load m ch b o) as [v0 Lv0]; [split; [intros x Hx; exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu b x Cur Readable (conj Hw (or_introl Hn)) Hv) (Hp x Hx)) | exact Hal] | rewrite (Hld_o _ _ _ _ Hw Hn Lv0) in Hl'; inv Hl'; exact Lv0]).
  Local Ltac in_bm Hne Hs0 := eapply Hne; [exact Hs0 | apply Pos.eqb_neq; vm_compute; reflexivity].
  Local Ltac il_o Hld_o Hne Hs0 L := eapply Hld_o; [h_in_prot | in_bm Hne Hs0 | exact L].
  assert (Hs' : spec_all4_jrb_star3_bit0 (fb_save f) m') by (intros fi cp Hfi Hcp; destruct (Hs fi cp Hfi Hcp) as (sb&L&Z); exists sb; split; [il_o Hld_o Hne Ssv L | exact Z]).
  constructor; [| | | exact Hs'].
  - destruct He as [I1 I2 I3 I4 I5 I6 I7 I8 I9 I10 I11 I12 _ _]; constructor;
      [destruct I1 as (x&L&P); exists x; split; [il_o Hld_o Hne Sm L | exact P]
      | il_o Hld_o Hne Sdm I2 | il_o Hld_o Hne Sdt I3
      | il_o Hld_o Hne Sds I4 | il_o Hld_o Hne Scr I5
      | destruct I6 as (x&L&P); exists x; split; [il_o Hld_o Hne Sdw L | exact P]
      | destruct I7 as (x&L&P); exists x; split; [il_o Hld_o Hne Stu L | exact P]
      | destruct I8 as (x&L); exists x; il_o Hld_o Hne Stt L
      | destruct I9 as (x&L&P); exists x; split; [il_o Hld_o Hne Sca L | exact P]
      | destruct I10 as (wt&wl&wa&wn&L0&L1&L2&L3&P); exists wt,wl,wa,wn; repeat split; try (il_o Hld_o Hne Swd L0); try (il_o Hld_o Hne Swd L1); try (il_o Hld_o Hne Swd L2); try (il_o Hld_o Hne Swd L3); exact P
      | destruct I11 as (x&L); exists x; il_o Hld_o Hne Ssp L
      | destruct I12 as (x&L); exists x; il_o Hld_o Hne Smn L
      | exact Hvb | exact Hnb].
  - destruct Hb as ((sfn&L1&H1)&(crs&lvl&L2&L3&H2&H3)&L4&H5); repeat split;
      [exists sfn; split; [il_o Hld_o Hne Ssf L1 | exact H1]
      | exists crs, lvl; repeat split; [il_o Hld_o Hne Scrs L2 | il_o Hld_o Hne Slv L3 | lia | lia | exact (proj1 H3) | exact (proj2 H3)]
      | il_o Hld_o Hne Scc L4
      | intros aidx La Lc;
        assert (La0 : Mem.load Mint16signed m (fb_area f) 0 = Some (Vint aidx)) by (eapply Hrev_o; [h_in_prot | in_bm Hne Sar | exact Va | exact La]);
        assert (Lc0 : Mem.load Mint16signed m (fb_crs f) 0 = Some (Vint (Int.repr 3))) by (eapply Hrev_o; [h_in_prot | in_bm Hne Scrs | exact Vc | exact Lc]);
        eapply Hld_bm; [left; cbn [Mptr size_chunk Archi.ptr64]; lia | exact (H5 aidx La0 Lc0)]].
  - intros Lc La;
    assert (Lc0 : Mem.load Mint16signed m (fb_crs f) 0 = Some (Vint (Int.repr 3))) by (eapply Hrev_o; [h_in_prot | in_bm Hne Scrs | exact Vc | exact Lc]);
    assert (La0 : Mem.load Mint16signed m (fb_area f) 0 = Some (Vint (Int.repr 1))) by (eapply Hrev_o; [h_in_prot | in_bm Hne Sar | exact Va | exact La]);
    destruct (Ha Lc0 La0) as ((act&Lact&HR)&(py&Lpy&Hpy)&(bp&om&ist&Lmo&Ebp&N1&N2&N3&Lis&Hi)&(s&Hsm&His)).
    split; [exists act; split; [eapply Hld_bm; [left; cbn [size_chunk]; lia | exact Lact] | exact HR] |];
    split; [exists py; split; [eapply Hld_bm; [left; cbn [size_chunk]; lia | exact Lpy] | exact Hpy] |];
    split; [exists bp,om,ist; subst bp; repeat split; try assumption; [eapply Hld_bm; [left; cbn [Mptr size_chunk Archi.ptr64]; lia | exact Lmo] | il_o Hld_o Hne Spo Lis] |].
    exists {| us_mem := m'; us_action := us_action s; us_px := us_px s; us_py := us_py s; us_pz := us_pz s; us_vx := us_vx s; us_vy := us_vy s; us_vz := us_vz s; us_fvel := us_fvel s; us_region := us_region s; us_geff := us_geff s |}; split; [reflexivity |].
    intros fi cp Hfi Hcp; destruct (His fi cp Hfi Hcp) as (Hm0&HR'&Hreg); destruct Hm0 as (L12&L60&L64&L68&L72&L76&L80&L84&F1&F2&F3&F4&F5&F6&F7&_); rewrite Hsm in *.
    repeat split; try assumption; cbn [us_mem us_action us_px us_py us_pz us_vx us_vy us_vz us_fvel us_region us_geff];
      try (apply Hld_bm; [left; cbn [size_chunk]; lia | assumption]); exact (Hs' fi cp Hfi Hcp).
Qed.

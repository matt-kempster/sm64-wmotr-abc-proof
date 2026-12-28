(* OpTopScriptFull70G3.v -- Final 3 stack/loop handlers: 0x08, 0x09, 0x0B. (<= 250L) *)
From Coq Require Import Bool ZArith List Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario level_script memory.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpROMLevelScripts OpLevelScriptExecLoop OpTopLevelScriptStepA OpTopLevelScriptStepB OpTopLevelScriptStepC OpTopScriptFull70A OpTopScriptFull70B OpTopScriptFull70C OpTopScriptFull70D OpTopScriptFull70E OpTopScriptFull70F OpTopScriptFull70G OpTopScriptFull70G2.
Local Open Scope Z_scope.
Local Opaque jrb_linked_full_70 pt_ls70_14 ids_to_ptree.

Local Lemma g3_4x : forall z, match z with 0 => 0 | Z.pos y' => Z.pos y'~0~0 | Z.neg y' => Z.neg y'~0~0 end = 4 * z. Proof. destruct z; reflexivity. Qed.
Local Lemma g3_cast_sub1_bin : forall (ce : composite_env) m a b,
  sem_binary_operation ce Osub (Vint a) tint (Vint (Int.repr 1)) tint m = Some b -> b = Vint (Int.sub a (Int.repr 1)).
Proof. intros ce m a b H; unfold sem_binary_operation, sem_sub, classify_sub, sem_binarith in H; cbn in H; inv H; reflexivity. Qed.
Local Lemma g3_cast_int_id : forall m a ty b,
  (ty = tint \/ ty = tuint) -> sem_cast (Vint a) tint ty m = Some b -> b = Vint a.
Proof. intros m a ty b [-> | ->] H; cbn in H; inv H; reflexivity. Qed.

Local Lemma g3_frames_keep_write_top : forall ge m_init m m' b_sk sp v,
  Mem.store Mint32 m b_sk (Ptrofs.unsigned (Ptrofs.repr (4 * (sp - 1)))) v = Some m' ->
  0 <= sp - 1 <= 31 -> (forall vp, ls70_valid_script_ptr ge m_init m vp -> ls70_valid_script_ptr ge m_init m' vp) ->
  (forall fs0 k ob0, k <= sp - 1 -> ls70_frames_match ge m_init m b_sk fs0 k ob0 -> ls70_frames_match ge m_init m' b_sk fs0 k ob0).
Proof.
  intros ge m_init m m' b_sk sp v Hst Hsp Hvp fs0; induction fs0 as [| fr r IH]; intros k ob0 Hk Hm; [exact Hm |].
  assert (Hlk : forall ch ox v0, Mem.load ch m b_sk ox = Some v0 -> ox + size_chunk ch <= 4 * (sp - 1) -> Mem.load ch m' b_sk ox = Some v0)
    by (intros ch ox v0 Hl Ho; erewrite Mem.load_store_other; [exact Hl | exact Hst | right; left; rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); exact Ho]).
  destruct fr as [rt pb | rt | rt cnt].
  - destruct Hm as (Hk2 & Esb & Hvr & Hl1 & Hl2 & Hr); exact (conj Hk2 (conj Esb (conj (Hvp _ Hvr) (conj (Hlk _ _ _ Hl1 ltac:(g70_mptr; cbn [size_chunk]; lia)) (conj (Hlk _ _ _ Hl2 ltac:(g70_mptr; cbn [size_chunk]; lia)) (IH (k - 2) pb ltac:(lia) Hr)))))).
  - destruct Hm as (Hk1 & Hvr & Hl1 & Hr); exact (conj Hk1 (conj (Hvp _ Hvr) (conj (Hlk _ _ _ Hl1 ltac:(g70_mptr; cbn [size_chunk]; lia)) (IH (k - 1) ob0 ltac:(lia) Hr)))).
  - destruct Hm as (Hk2 & Hvr & Hl1 & Hl2 & Hr); exact (conj Hk2 (conj (Hvp _ Hvr) (conj (Hlk _ _ _ Hl1 ltac:(g70_mptr; cbn [size_chunk]; lia)) (conj (Hlk _ _ _ Hl2 ltac:(g70_mptr; cbn [size_chunk]; lia)) (IH (k - 2) ob0 ltac:(lia) Hr))))).
Qed.

Local Ltac g3_jump_ret Hst_cc Hinv Hsb Hrv Hperm Hrld_ret Htop_p Hbase_p Hfm_p Hrsp Hu_prev Enb_prev Hpr_prev Hvsk_prev Hrom_prev Hvp_prev H6_prev Hvp_lr :=
  let m_p := lazymatch type of Hst_cc with Mem.store _ ?x _ _ _ = Some _ => x end in
  let r_v := lazymatch type of Hst_cc with Mem.store _ _ _ _ ?x = Some _ => x end in
  pose proof (ls70g_valid_ptr_noblk _ _ _ _ _ Hsb Hrv Hperm) as Hrnb_;
  assert (Hp_cc : forall b0, In b0 (ls70_priv9_blocks _) -> Mem.valid_block m_p b0 /\ spec_mem_no_blk b0 m_p /\ spec_val_no_blk b0 r_v) by (intros b0 Hb0; exact (conj (proj1 (Hpr_prev b0 Hb0)) (conj (proj2 (Hpr_prev b0 Hb0)) (Hrnb_ b0 (or_intror Hb0)))));
  destruct (ls70g_priv_step _ _ _ _ _ _ _ _ _ Hsb (or_introl eq_refl) Hst_cc Hp_cc Hvsk_prev Hrom_prev) as (Hu_cc & Enb_cc & Hpr_cc & Hvsk_cc & Hrom_cc & Hvp_cc);
  let m_q := lazymatch type of Hst_cc with Mem.store _ _ _ _ _ = Some ?x => x end in
  let bt_ := lazymatch type of Htop_p with Mem.load _ _ ?x _ = _ => x end in
  let bb_ := lazymatch type of Hbase_p with Mem.load _ _ ?x _ = _ => x end in
  pose proof (ls70g_load_store_ne _ _ _ _ _ _ bt_ _ _ _ Hst_cc ltac:(eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto]) Htop_p) as Htop';
  pose proof (ls70g_load_store_ne _ _ _ _ _ _ bb_ _ _ _ Hst_cc ltac:(symmetry; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto]) Hbase_p) as Hbase';
  assert (Hfm' := ls70e_frames_of_store); specialize (Hfm' _ _ _ _ _ _ _ _ _ _ _ _ Hst_cc ltac:(left; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto]) Hvp_cc Hfm_p);
  assert (Hinv_cc : LS70RomStateInv _ _ _ _ r_v) by (eapply ls70g_rebuild_rom; [exact Hinv | exact (Hvp_cc _ (Hvp_prev _ Hrv)) | exact Hrsp | exact Htop' | exact Hbase' | exact Hfm' | exact Hrnb_ | exact Hpr_cc | exact Hvsk_cc | exact Hrom_cc | exact H6_prev]);
  repeat (rewrite E0_left || rewrite E0_right); split; [reflexivity | split; [eapply Mem.unchanged_on_trans; [exact Hu_prev | exact Hu_cc] | split; [congruence | exists r_v; split; [rewrite <- Hvp_lr; exact (Mem.load_store_same _ _ _ _ _ _ Hst_cc) | exact Hinv_cc]]]].

(* 1. 0x08 (jump_and_link_push_arg): pushes LSF_Loop ret arg and steps CMD_NEXT *)
Theorem op_full70_cmd_jump_and_link_push_arg : forall lp sb m_init m b_cmd o_cmd op fs sp ob t m' vres,
  jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init -> LS70ScriptBlocksMatch (globalenv lp) sb ->
  LS70RomStateInv (globalenv lp) sb m_init m (Vptr b_cmd o_cmd) ->
  Mem.load Mptr m (lsb_curcmd sb) 0 = Some (Vptr b_cmd o_cmd) -> Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op) ->
  Mem.load Mptr m (lsb_stack_top sb) 0 = Some (Vptr (lsb_stack sb) (Ptrofs.repr (4 * sp))) -> Mem.load Mptr m (lsb_stack_base sb) 0 = Some (ls70_base_val (lsb_stack sb) ob) ->
  ls70_frames_match (globalenv lp) m_init m (lsb_stack sb) fs sp ob -> 0 <= sp <= 30 ->
  eval_funcall function_entry2 (globalenv lp) m (Internal level_script.f_level_cmd_jump_and_link_push_arg) nil t m' vres ->
  ls70f_pure_handler_post (globalenv lp) sb m_init m m' t.
Proof.
  intros lp sb m_init m b_cmd o_cmd op fs sp ob t m' vres H70 Hinit Hsb Hinv Hcc Hop Htop Hbase Hfm Hsp Hfc.
  destruct (ls70_cenv_LevelCommand lp H70) as (co & Eco & Hft & Hfs); pose proof (ls70g2_sb_unpack _ _ Hsb) as [Scc Sst].
  unfold level_script.f_level_cmd_jump_and_link_push_arg in Hfc; g70_inv_fn Hfc.
  eapply ls_exec_seq_norm in H1; [| intros ? ? ? ? Hs; eapply ls70f_exec_always_norm in Hs; [exact Hs | reflexivity]]; destruct H1 as (? & ? & ? & m2 & Hp1 & H2b & ->).
  eapply ls70g2_exec_push_ret in Hp1; [| exact Hsb | exact Hinv | exact Eco | exact Hft | exact Hfs | exact Hcc | exact Hop | exact Htop | ltac:(lia) | g70_neq | g70_neq | g70_neq | g70_neq | g70_neq]; destruct Hp1 as (-> & _ & m1 & sz & Hldsz & Hst1 & Hst2).
  destruct (ls70g_next_ptr_valid _ _ _ _ _ _ _ _ H70 Hinit Hsb (proj1 Hinv) Hop Hldsz) as [Hret_vp Hret_nb].
  destruct (ls70g2_step_stack_store _ _ _ _ _ m2 sp _ _ _ Hsb Hinv ltac:(lia) Hst1 Hst2 Hret_nb) as (Hu12 & Enb12 & Hpr12 & Hvsk12 & Hrom12 & Hvp12 & Htop12 & Hcc12 & Hbase12 & H6_12 & Hfm12).
  assert (Hret_ld : Mem.load Mptr m2 (lsb_stack sb) (4 * sp) = Some (Vptr b_cmd (Ptrofs.add o_cmd (Ptrofs.repr (Int.unsigned sz))))) by (rewrite <- (Ptrofs.unsigned_repr (4 * sp)) by (change Ptrofs.max_unsigned with 4294967295; lia); exact (Mem.load_store_same _ _ _ _ _ _ Hst2)).
  eapply ls_exec_seq_norm in H2b; [| intros ? ? ? ? Hs; eapply ls70f_exec_always_norm in Hs; [exact Hs | reflexivity]]; destruct H2b as (? & ? & ? & m4 & Hp2 & Hnx & ->).
  eapply ls_exec_seq_norm in Hp2; [| intros ? ? ? ? Hs; eapply ls70f_exec_always_norm in Hs; [exact Hs | reflexivity]]; destruct Hp2 as (? & ? & ? & m3 & Hinc2 & Hwr2 & ->).
  eapply ls_exec_seq_norm in Hinc2; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hinc2 as (? & ? & ? & ? & Hs2 & Ha2 & ->).
  apply ls_exec_Sset_inv in Hs2 as (? & He2 & -> & -> & -> & _); eapply ls_eval_global_load in He2; [| exact Sst | reflexivity]; rewrite Htop12 in He2; inv He2.
  eapply ls_exec_global_assign in Ha2; [| exact Sst | reflexivity]; destruct Ha2 as (? & ? & Hea2 & Hca2 & Hst3 & -> & -> & _).
  inv Hea2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gss in Ht; injection Ht as <- end; match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in Hc; subst end.
  lazymatch goal with Ho : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Ho; rewrite ?g3_4x in Ho; rewrite (ls70g_ptr_u32_ofs _ _ (sp + 1) 1 _ Oadd ltac:(left; repeat split; lia)) in Ho; inv Ho end.
  unfold sem_cast, classify_cast in Hca2; change Archi.ptr64 with false in Hca2; cbn in Hca2; inv Hca2.
  eapply ls_exec_seq_norm in Hwr2; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hwr2 as (? & ? & ? & ? & Hs6 & Hwr2 & ->).
  apply ls_exec_Sset_inv in Hs6 as (? & He6 & -> & -> & -> & _); eapply ls_eval_global_load in He6; [| exact Scc | reflexivity]; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst3) in He6; [| left; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto]]; rewrite Hcc12, Hcc in He6; inv He6.
  eapply ls_exec_seq_norm in Hwr2; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hwr2 as (? & ? & ? & ? & Hs7 & Hwr2 & ->).
  apply ls_exec_Sset_inv in Hs7 as (v7 & He7 & -> & -> & -> & _); eapply ls70c_eval_cmd_get_deref in He7; [| rewrite PTree.gss; reflexivity | left; reflexivity | reflexivity]; destruct He7 as (? & ? & Ep & Hld7); injection Ep as <- <-.
  inv Hwr2; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite !PTree.gso in Ht by g70_neq; rewrite PTree.gss in Ht; injection Ht as <- end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gss in Ht; injection Ht as <- end.
  match goal with Hca : sem_cast v7 _ _ _ = Some ?vc |- _ => cbn [typeof] in Hca; destruct (ls70g2_load_s16_cast_u32 _ _ _ _ _ Hld7 Hca) as [ir ->] end.
  lazymatch goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha end;
  lazymatch goal with E : _ = By_value _ |- _ => cbn in E; inv E end;
  lazymatch goal with Hs : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in Hs; rewrite ?g3_4x in Hs end.
  lazymatch goal with Hst4 : Mem.store Mint32 m3 (lsb_stack sb) _ (Vint ir) = Some m4 |- _ =>
    assert (Hnb0 : forall b0, In b0 (lsb_stack sb :: ls70_priv9_blocks sb) -> spec_val_no_blk b0 (Vptr b_cmd o_cmd)) by (exact (ls70g_valid_ptr_noblk _ _ _ _ _ Hsb (proj1 Hinv) (ls70g2_perm_of_hop _ _ _ _ Hop)));
    assert (Hsp0 : 0 <= sp + 1 <= 32) by lia; assert (Hsp1 : 0 <= sp + 1 <= 31) by lia; assert (Hsp2 : 0 <= sp + 2 <= 32) by lia; assert (Hsp2' : 2 <= sp + 2) by lia; assert (Hsp1' : 1 <= sp + 1) by lia;
    assert (Hfm2 : ls70_frames_match (globalenv lp) m_init m2 (lsb_stack sb) (LSF_Link (Vptr b_cmd (Ptrofs.add o_cmd (Ptrofs.repr (Int.unsigned sz)))) :: fs) (sp + 1) ob)
      by (refine (conj Hsp1' (conj (Hvp12 _ Hret_vp) (conj _ _))); [replace (4 * (sp + 1 - 1)) with (4 * sp) by lia; exact Hret_ld | replace (sp + 1 - 1) with sp by lia; exact (Hfm12 _ _ Hfm)]);
    assert (Hinv2 : LS70RomStateInv (globalenv lp) sb m_init m2 (Vptr b_cmd o_cmd)) by (eapply ls70g_rebuild_rom; [exact Hinv | exact (Hvp12 _ (proj1 Hinv)) | exact Hsp0 | exact Htop12 | rewrite Hbase12; exact Hbase | exact Hfm2 | exact Hnb0 | exact Hpr12 | exact Hvsk12 | exact Hrom12 | exact H6_12]);
    destruct (ls70g2_step_stack_store _ _ _ _ _ m4 (sp + 1) (Vint ir) _ _ Hsb Hinv2 Hsp1 Hst3 Hst4 ltac:(intros; exact I)) as (Hu34 & Enb34 & Hpr34 & Hvsk34 & Hrom34 & Hvp34 & Htop34 & Hcc34 & Hbase34 & H6_34 & Hfm34);
    assert (Hfm4 : ls70_frames_match (globalenv lp) m_init m4 (lsb_stack sb) (LSF_Loop (Vptr b_cmd (Ptrofs.add o_cmd (Ptrofs.repr (Int.unsigned sz)))) ir :: fs) (sp + 2) ob)
      by (refine (conj Hsp2' (conj (Hvp34 _ (Hvp12 _ Hret_vp)) (conj _ (conj _ _)))); [replace (4 * (sp + 2 - 2)) with (4 * sp) by lia; erewrite Mem.load_store_other; [| exact Hst4 | right; left; rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); g70_mptr; cbn [size_chunk]; lia]; eapply ls70g_load_store_ne; [exact Hst3 | eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact Hret_ld] | replace (4 * (sp + 2 - 1)) with (4 * (sp + 1)) by lia; rewrite <- (Ptrofs.unsigned_repr (4 * (sp + 1))) by (change Ptrofs.max_unsigned with 4294967295; lia); exact (Mem.load_store_same _ _ _ _ _ _ Hst4) | replace (sp + 2 - 2) with sp by lia; pose proof (proj2 (proj2 (proj2 (Hfm34 _ _ Hfm2)))) as Hft_; replace (sp + 1 - 1) with sp in Hft_ by lia; exact Hft_]);
    assert (Hinv4 : LS70RomStateInv (globalenv lp) sb m_init m4 (Vptr b_cmd o_cmd))
      by (eapply ls70g_rebuild_rom; [exact Hinv2 | exact (Hvp34 _ (Hvp12 _ (proj1 Hinv))) | exact Hsp2 | replace (sp + 1 + 1) with (sp + 2) in Htop34 by lia; exact Htop34 | rewrite Hbase34, Hbase12; exact Hbase | exact Hfm4 | exact Hnb0 | exact Hpr34 | exact Hvsk34 | exact Hrom34 | exact H6_34]);
    assert (Hu14 : Mem.unchanged_on (fun b _ => ~ In b (lsb_stack sb :: ls70_priv9_blocks sb)) m m4) by (eapply Mem.unchanged_on_trans; [exact Hu12 | exact Hu34]);
    assert (Hop4 : Mem.load Mint8unsigned m4 b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op)) by (eapply ls70f_op_unch; [exact Hsb | exact Hinv | exact Hop | exact Hu14]);
    assert (Hcc4 : Mem.load Mptr m4 (lsb_curcmd sb) 0 = Some (Vptr b_cmd o_cmd)) by (rewrite Hcc34, Hcc12; exact Hcc);
    clear Hst2 Hinv2; g70_nx Hnx H70 Hinit Hsb Hinv4 Hu14 Hcc4 Hop4 Eco Hft Hfs end.
Qed.

(* 2. 0x09 (jump_repeat): reads/decrements/pops LSF_Loop ret cnt *)
Theorem op_full70_cmd_jump_repeat : forall lp sb m_init m b_cmd o_cmd op ret cnt fs sp ob t m' vres,
  jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init -> LS70ScriptBlocksMatch (globalenv lp) sb ->
  LS70RomStateInv (globalenv lp) sb m_init m (Vptr b_cmd o_cmd) ->
  Mem.load Mptr m (lsb_curcmd sb) 0 = Some (Vptr b_cmd o_cmd) -> Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op) ->
  Mem.load Mptr m (lsb_stack_top sb) 0 = Some (Vptr (lsb_stack sb) (Ptrofs.repr (4 * sp))) -> Mem.load Mptr m (lsb_stack_base sb) 0 = Some (ls70_base_val (lsb_stack sb) ob) ->
  ls70_frames_match (globalenv lp) m_init m (lsb_stack sb) (LSF_Loop ret cnt :: fs) sp ob -> sp <= 32 ->
  (forall b ox, ret = Vptr b ox -> exists k p, Mem.perm m b (Ptrofs.unsigned ox) k p) ->
  eval_funcall function_entry2 (globalenv lp) m (Internal level_script.f_level_cmd_jump_repeat) nil t m' vres ->
  ls70f_pure_handler_post (globalenv lp) sb m_init m m' t.
Proof.
  intros lp sb m_init m b_cmd o_cmd op ret cnt fs sp ob t m' vres H70 Hinit Hsb Hinv Hcc Hop Htop Hbase (Hsp2 & Hrv & Hrld & Hcld & Hfm) Hsp32 Hperm Hfc.
  destruct (ls70_cenv_LevelCommand lp H70) as (co & Eco & Hft & Hfs); pose proof (ls70g2_sb_unpack _ _ Hsb) as [Scc Sst].
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hinv))))))) as (Hpr0 & Hvsk0 & _ & Hrom0).
  assert (Hfm_full : ls70_frames_match (globalenv lp) m_init m (lsb_stack sb) (LSF_Loop ret cnt :: fs) sp ob) by exact (conj Hsp2 (conj Hrv (conj Hrld (conj Hcld Hfm)))).
  unfold level_script.f_level_cmd_jump_repeat in Hfc; g70_inv_fn Hfc.
  eapply ls_exec_seq_norm in H1; [| intros ? ? ? ? Hs; eapply ls70f_exec_always_norm in Hs; [exact Hs | reflexivity]]; destruct H1 as (? & ? & ? & ? & Hrd & Hif1 & ->).
  eapply ls_exec_seq_norm in Hrd; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hrd as (? & ? & ? & ? & Hs11 & Hsval & ->).
  apply ls_exec_Sset_inv in Hs11 as (? & He11 & -> & -> & -> & _); eapply ls_eval_global_load in He11; [| exact Sst | reflexivity]; rewrite Htop in He11; inv He11.
  apply ls_exec_Sset_inv in Hsval as (? & Hev & -> & -> & -> & _); inv Hev; match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv Hb; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gss in Ht; injection Ht as <- end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in Hc; subst end.
  lazymatch goal with Ho : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Ho; rewrite ?g3_4x in Ho; rewrite (ls70g_ptr_u32_ofs _ _ sp 1 _ Osub ltac:(right; repeat split; lia)) in Ho; inv Ho end.
  lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; [| cbn; match goal with E : _ = By_reference |- _ => cbn in E; discriminate E end | match goal with E : _ = By_copy |- _ => cbn in E; discriminate E end] end;
  lazymatch goal with E : _ = By_value _ |- _ => cbn in E; inv E end;
  lazymatch goal with Hl : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in Hl; rewrite ?g3_4x in Hl; rewrite Ptrofs.unsigned_repr in Hl by (change Ptrofs.max_unsigned with 4294967295; lia); rewrite Hcld in Hl; inv Hl end.
  Local Ltac g3_read_ret Hrd0 Scc Sst Htop Hrld Hsb Hrv Hperm sp Hsp2 Hsp32 :=
    eapply ls_exec_seq_norm in Hrd0; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hrd0 as (? & ? & ? & ? & Hs9 & Hrd0 & ->);
    apply ls_exec_Sset_inv in Hs9 as (? & He9 & -> & -> & -> & _); eapply ls_eval_global_load in He9; [| exact Sst | reflexivity];
    rewrite ?Htop in He9; inv He9; eapply ls_exec_seq_norm in Hrd0; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hrd0 as (? & ? & ? & ? & Hs10 & Ha_cc & ->);
    apply ls_exec_Sset_inv in Hs10 as (? & He10 & -> & -> & -> & _); inv He10; match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end;
    match goal with Hb : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv Hb; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gss in Ht; injection Ht as <- end;
    match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in Hc; subst end;
    lazymatch goal with Ho : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Ho; rewrite ?g3_4x in Ho; rewrite (ls70g_ptr_u32_ofs _ _ sp 2 _ Osub ltac:(right; repeat split; lia)) in Ho; inv Ho end;
    lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; [| match goal with E : _ = By_reference |- _ => cbn in E; discriminate E end | match goal with E : _ = By_copy |- _ => cbn in E; discriminate E end] end;
    lazymatch goal with E : _ = By_value _ |- _ => cbn in E; inv E end;
    lazymatch goal with Hl : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in Hl; rewrite ?g3_4x in Hl; rewrite Ptrofs.unsigned_repr in Hl by (change Ptrofs.max_unsigned with 4294967295; lia); unfold Mptr in Hl; change Archi.ptr64 with false in Hl end;
    eapply ls_exec_global_assign in Ha_cc; [| exact Scc | reflexivity]; destruct Ha_cc as (? & ? & Hea & Hca & Hst_cc & -> & -> & _);
    inv Hea; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gss in Ht; injection Ht as <- end.
  inv Hif1; destruct b.
  - (* cnt == 0: jump to ret *)
    lazymatch goal with Hb : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => g3_read_ret Hb Scc Sst Htop Hrld Hsb Hrv Hperm sp Hsp2 Hsp32 end.
    match goal with Hd : Mem.load Mint32 m (lsb_stack sb) (4 * (sp - 2)) = Some _ |- _ => unfold Mptr in Hrld; change Archi.ptr64 with false in Hrld; rewrite Hrld in Hd; inv Hd end.
    match goal with Hc1 : sem_cast ?r_ _ _ _ = Some ?x0_, Hc2 : sem_cast ?x0_ _ _ _ = Some ?v1_ |- _ => assert (Ev1 : v1_ = r_) by (destruct Hrv as [(? & ? & ? & ? & ? & ? & _ & _ & _ & -> & _) | (? & ? & -> & _)]; unfold sem_cast, classify_cast in Hc1, Hc2; change Archi.ptr64 with false in Hc1, Hc2; cbn in Hc1, Hc2; inv Hc1; inv Hc2; reflexivity); rewrite Ev1 in Hst_cc end.
    assert (Hrsp0 : 0 <= sp <= 32) by lia;
    g3_jump_ret Hst_cc Hinv Hsb Hrv Hperm Hrld Htop Hbase Hfm_full
      Hrsp0 (Mem.unchanged_on_refl (fun b _ => ~ In b (lsb_stack sb :: ls70_priv9_blocks sb)) m) (eq_refl (Mem.nextblock m))
      (fun b0 Hb0 => conj (proj1 (Hpr0 b0 Hb0)) (proj1 (proj2 (Hpr0 b0 Hb0)))) Hvsk0 Hrom0
      (fun (vp : val) (Hp : ls70_valid_script_ptr (globalenv lp) m_init m vp) => Hp)
      (fun (bx : block) (ch : memory_chunk) (ox : Z) (v0 : val) Hbx Hl => ls70g_store_priv_keep_6 _ _ _ _ _ _ _ _ Hsb (or_introl eq_refl) Hst_cc bx ch ox v0 Hbx Hl) (ls70g_valid_ptr_lr _ _ _ _ Hrv).
  - (* cnt != 0: decrement val, then branch on val != 0 *)
    lazymatch goal with Hb : exec_stmt _ _ _ _ _ (Ssequence _ (Sifthenelse _ _ _)) _ _ _ _ |- _ =>
      eapply ls_exec_seq_norm in Hb; [| intros ? ? ? ? Hs; eapply ls70f_exec_always_norm in Hs; [exact Hs | reflexivity]]; destruct Hb as (? & ? & ? & ? & Hdec & Hif2 & ->);
      eapply ls_exec_seq_norm in Hdec; [| intros ? ? ? ? Hs; eapply ls70f_exec_always_norm in Hs; [exact Hs | reflexivity]]; destruct Hdec as (? & ? & ? & ? & Hdt & Hdv & ->);
      inv Hdt; inv Hdv; inv Hif2; lazymatch goal with Hbb : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ => destruct bb end end.
    + (* val - 1 != 0: write new cnt, jump to ret *)
      lazymatch goal with Hb : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset level_script._t'8 _) _) _) _ _ _ _ |- _ =>
        eapply ls_exec_seq_norm in Hb; [| intros ? ? ? ? Hs; eapply ls70f_exec_always_norm in Hs; [exact Hs | reflexivity]]; destruct Hb as (? & ? & ? & m1 & Hwr & Hjr & ->);
        eapply ls_exec_seq_norm in Hwr; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hwr as (? & ? & ? & ? & Hs8 & Ha8 & ->);
        apply ls_exec_Sset_inv in Hs8 as (? & He8 & -> & -> & -> & _); eapply ls_eval_global_load in He8; [| exact Sst | reflexivity]; rewrite Htop in He8; inv He8;
        inv Ha8; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end;
        match goal with Hb : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv Hb; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
        match goal with Ht : eval_expr _ _ _ _ (Etempvar level_script._t'8 _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gss in Ht; injection Ht as <- end;
        match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in Hc; subst end;
        lazymatch goal with Ho : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Ho; rewrite ?g3_4x in Ho; rewrite (ls70g_ptr_u32_ofs _ _ sp 1 _ Osub ltac:(right; repeat split; lia)) in Ho; inv Ho end;
        lazymatch goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha; [| lazymatch goal with E : _ = By_copy |- _ => cbn in E; discriminate E end] end;
        lazymatch goal with E : _ = By_value _ |- _ => cbn in E; inv E end;
        lazymatch goal with Hs : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in Hs; rewrite ?g3_4x in Hs end end.
      lazymatch goal with Hst1 : Mem.store Mint32 _ (lsb_stack sb) _ ?vn = Some ?m1_ |- _ =>
        match goal with Hv_ : eval_expr _ _ _ _ (Etempvar level_script._val _) _ |- _ => apply ls_eval_temp_eq in Hv_; rewrite PTree.gso in Hv_ by g70_neq; rewrite PTree.gss in Hv_; inv Hv_ end;
        try (match goal with Ht1_ : eval_expr _ _ _ _ (Etempvar level_script._t'1 _) _ |- _ => apply ls_eval_temp_eq in Ht1_; rewrite PTree.gss in Ht1_; inv Ht1_ end);
        match goal with Hc_ : eval_expr _ _ _ _ (Ecast (Ebinop Osub _ _ _) _) _ |- _ =>
          inv Hc_; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end];
          match goal with Hb : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv Hb; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
          match goal with Ht : eval_expr _ _ _ _ (Etempvar level_script._val _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gss in Ht; injection Ht as <- end;
          match goal with Hk : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in Hk; subst end;
          lazymatch goal with Ho : sem_binary_operation _ Osub (Vint cnt) _ (Vint (Int.repr 1)) _ _ = Some ?b_ |- _ =>
            cbn [typeof] in Ho; pose proof (g3_cast_sub1_bin _ _ _ _ Ho) as -> end end;
        repeat (match goal with Hc : sem_cast (Vint _) _ _ _ = Some ?d_ |- _ =>
          cbn [typeof] in Hc; lazymatch type of Hc with sem_cast (Vint _) tint _ _ = Some _ =>
            first [pose proof (g3_cast_int_id _ _ tint _ (or_introl eq_refl) Hc) as -> | pose proof (g3_cast_int_id _ _ tuint _ (or_intror eq_refl) Hc) as ->] end end);
        lazymatch type of Hrv with ls70_valid_script_ptr _ _ _ ?ret_ =>
        destruct (ls70g_priv_step _ _ _ _ _ _ _ _ _ Hsb (or_intror (or_intror (or_introl eq_refl))) Hst1 (fun b0 Hb0 => conj (proj1 (Hpr0 b0 Hb0)) (conj (proj1 (proj2 (Hpr0 b0 Hb0))) I)) Hvsk0 Hrom0) as (Hu1 & Enb1 & Hpr1 & Hvsk1 & Hrom1 & Hvp1);
        assert (Htop1 : Mem.load Mptr m1_ (lsb_stack_top sb) 0 = Some (Vptr (lsb_stack sb) (Ptrofs.repr (4 * sp)))) by (eapply ls70g_load_store_ne; [exact Hst1 | symmetry; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact Htop]);
        assert (Hbase1 : Mem.load Mptr m1_ (lsb_stack_base sb) 0 = Some (ls70_base_val (lsb_stack sb) ob)) by (eapply ls70g_load_store_ne; [exact Hst1 | symmetry; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact Hbase]);
        assert (Hrld1 : Mem.load Mptr m1_ (lsb_stack sb) (4 * (sp - 2)) = Some ret_) by (erewrite Mem.load_store_other; [exact Hrld | exact Hst1 | right; left; rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); g70_mptr; cbn [size_chunk]; lia]);
        assert (Hcld1 : Mem.load Mint32 m1_ (lsb_stack sb) (4 * (sp - 1)) = Some (Vint (Int.sub cnt (Int.repr 1)))) by (rewrite <- (Ptrofs.unsigned_repr (4 * (sp - 1))) by (change Ptrofs.max_unsigned with 4294967295; lia); exact (Mem.load_store_same _ _ _ _ _ _ Hst1));
        assert (Hfm1 : ls70_frames_match (globalenv lp) m_init m1_ (lsb_stack sb) (LSF_Loop ret_ (Int.sub cnt (Int.repr 1)) :: fs) sp ob) by (refine (conj Hsp2 (conj (Hvp1 _ Hrv) (conj Hrld1 (conj Hcld1 (g3_frames_keep_write_top _ _ _ _ _ _ _ Hst1 ltac:(lia) Hvp1 fs (sp - 2) ob ltac:(lia) Hfm))))));
        g3_read_ret Hjr Scc Sst Htop1 Hrld1 Hsb (Hvp1 _ Hrv) Hperm sp Hsp2 Hsp32;
        match goal with Hd : Mem.load Mint32 m1 (lsb_stack sb) (4 * (sp - 2)) = Some _ |- _ => unfold Mptr in Hrld1; change Archi.ptr64 with false in Hrld1; rewrite Hrld1 in Hd; inv Hd end;
        match goal with Hc1 : sem_cast ?r_ _ _ _ = Some ?x0_, Hc2 : sem_cast ?x0_ _ _ _ = Some ?v1_ |- _ => assert (Ev1 : v1_ = r_) by (destruct Hrv as [(? & ? & ? & ? & ? & ? & _ & _ & _ & -> & _) | (? & ? & -> & _)]; unfold sem_cast, classify_cast in Hc1, Hc2; change Archi.ptr64 with false in Hc1, Hc2; cbn in Hc1, Hc2; inv Hc1; inv Hc2; reflexivity); rewrite Ev1 in Hst_cc end;
        assert (Hrsp0 : 0 <= sp <= 32) by lia;
        g3_jump_ret Hst_cc Hinv Hsb Hrv Hperm Hrld1 Htop1 Hbase1 Hfm1
          Hrsp0 Hu1 Enb1 Hpr1 Hvsk1 Hrom1 Hvp1
          (fun (bx : block) (ch : memory_chunk) (ox : Z) (v0 : val) Hbx Hl => ls70g_store_priv_keep_6 _ _ _ _ _ _ _ _ Hsb (or_introl eq_refl) Hst_cc bx ch ox v0 Hbx (ls70g_store_priv_keep_6 _ _ _ _ _ _ _ _ Hsb (or_intror (or_intror (or_introl eq_refl))) Hst1 bx ch ox v0 Hbx Hl)) (ls70g_valid_ptr_lr _ _ _ _ Hrv) end end.
    + (* val - 1 == 0: CMD_NEXT, then pop 2 *)
      lazymatch goal with Hb : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
        eapply ls_exec_seq_norm in Hb; [| intros ? ? ? ? Hs; eapply ls70f_exec_always_norm in Hs; [exact Hs | reflexivity]]; destruct Hb as (? & ? & ? & m1 & Hnx & Hpop & ->);
        eapply ls70c_exec_cmd_next_stmt in Hnx; [| exact Eco | exact Hft | exact Hfs | exact Scc | g70_neq | g70_neq]; destruct Hnx as (-> & _ & ? & ? & sz & Lcc & Lsz & Hst1); rewrite Hcc in Lcc; injection Lcc as <- <-;
        pose proof (ls70e_cmd_next_preserves_rom_inv _ _ _ _ _ _ _ _ _ H70 Hinit Hsb Hinv Hcc Hop Lsz Hst1) as (Hinv1 & Hu1 & Enb1);
        eapply ls_exec_seq_norm in Hpop; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hpop as (? & ? & ? & ? & Hs2 & Ha2 & ->);
        apply ls_exec_Sset_inv in Hs2 as (? & He2 & -> & -> & -> & _); eapply ls_eval_global_load in He2; [| exact Sst | reflexivity];
        rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1) in He2; [| left; symmetry; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto]]; rewrite Htop in He2; inv He2;
        eapply ls_exec_global_assign in Ha2; [| exact Sst | reflexivity]; destruct Ha2 as (? & ? & Hea2 & Hca2 & Hst2 & -> & -> & _);
        inv Hea2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gss in Ht; injection Ht as <- end;
        match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in Hc; subst end;
        lazymatch goal with Ho : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Ho; rewrite ?g3_4x in Ho; rewrite (ls70g_ptr_u32_ofs _ _ sp 2 _ Osub ltac:(right; repeat split; lia)) in Ho; inv Ho end;
        unfold sem_cast, classify_cast in Hca2; change Archi.ptr64 with false in Hca2; cbn in Hca2; inv Hca2;
        pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hinv1))))))) as (Hpr1 & Hvsk1 & _ & Hrom1);
        destruct (ls70g_priv_step _ _ _ _ _ _ _ _ _ Hsb (or_intror (or_introl eq_refl)) Hst2 (fun b0 Hb0 => conj (proj1 (Hpr1 b0 Hb0)) (conj (proj1 (proj2 (Hpr1 b0 Hb0))) (ls70g_priv9_val_stack _ _ _ Hsb b0 Hb0))) Hvsk1 Hrom1) as (Hu2 & Enb2 & Hpr2 & Hvsk2 & Hrom2 & Hvp2);
        pose proof (Mem.load_store_same _ _ _ _ _ _ Hst1) as Hcc1;
        pose proof (ls70g_valid_ptr_noblk _ _ _ _ _ Hsb (proj1 Hinv) (ls70g2_perm_of_hop _ _ _ _ Hop)) as Hnb0_;
        destruct (ls70g_priv_step _ _ _ _ _ _ _ _ _ Hsb (or_introl eq_refl) Hst1 (fun b0 Hb0 => conj (proj1 (Hpr0 b0 Hb0)) (conj (proj1 (proj2 (Hpr0 b0 Hb0))) (Hnb0_ b0 (or_intror Hb0)))) Hvsk0 Hrom0) as (_ & _ & _ & _ & _ & Hvp1_);
        assert (Hfm1 : ls70_frames_match (globalenv lp) m_init m1 (lsb_stack sb) fs (sp - 2) ob) by (eapply ls70e_frames_of_store; [exact Hst1 | left; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact Hvp1_ | exact Hfm]);
        destruct (ls70g_next_ptr_valid _ _ _ _ _ _ _ _ H70 Hinit Hsb (proj1 Hinv) Hop Lsz) as [_ Hnb1_];
        assert (Hinv2 : LS70RomStateInv (globalenv lp) sb m_init m' (Vptr b_cmd (Ptrofs.add o_cmd (Ptrofs.repr (Int.unsigned sz)))))
          by (eapply ls70g_rebuild_rom with (sp := sp - 2); [exact Hinv1 | exact (Hvp2 _ (proj1 Hinv1)) | lia | exact (Mem.load_store_same _ _ _ _ _ _ Hst2) | eapply ls70g_load_store_ne; [exact Hst2 | symmetry; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | eapply ls70g_load_store_ne; [exact Hst1 | symmetry; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact Hbase]] | eapply ls70e_frames_of_store; [exact Hst2 | left; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact Hvp2 | exact Hfm1] | exact Hnb1_ | exact Hpr2 | exact Hvsk2 | exact Hrom2 | intros bx ch ox v0_ Hbx Hl; exact (ls70g_store_priv_keep_6 _ _ _ _ _ _ _ _ Hsb (or_intror (or_introl eq_refl)) Hst2 bx ch ox v0_ Hbx Hl)]);
        repeat (rewrite E0_left || rewrite E0_right); split; [reflexivity | split; [eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2] | split; [congruence | eexists; split; [eapply ls70g_load_store_ne; [exact Hst2 | symmetry; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact Hcc1] | exact Hinv2]]]] end.
Qed.

(* 3. 0x0B (loop_until): eval_script_op -> pop 2 + CMD_NEXT or jump to ret *)
Theorem op_full70_cmd_loop_until : forall lp sb m_init m b_cmd o_cmd op ret cnt fs sp ob t m' vres,
  jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init -> LS70ScriptBlocksMatch (globalenv lp) sb ->
  LS70RomStateInv (globalenv lp) sb m_init m (Vptr b_cmd o_cmd) ->
  Mem.load Mptr m (lsb_curcmd sb) 0 = Some (Vptr b_cmd o_cmd) -> Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op) ->
  Mem.load Mptr m (lsb_stack_top sb) 0 = Some (Vptr (lsb_stack sb) (Ptrofs.repr (4 * sp))) -> Mem.load Mptr m (lsb_stack_base sb) 0 = Some (ls70_base_val (lsb_stack sb) ob) ->
  ls70_frames_match (globalenv lp) m_init m (lsb_stack sb) (LSF_Loop ret cnt :: fs) sp ob -> sp <= 32 ->
  (forall b ox, ret = Vptr b ox -> exists k p, Mem.perm m b (Ptrofs.unsigned ox) k p) ->
  eval_funcall function_entry2 (globalenv lp) m (Internal level_script.f_level_cmd_loop_until) nil t m' vres ->
  ls70f_pure_handler_post (globalenv lp) sb m_init m m' t.
Proof.
  intros lp sb m_init m b_cmd o_cmd op ret cnt fs sp ob t m' vres H70 Hinit Hsb Hinv Hcc Hop Htop Hbase (Hsp2 & Hrv & Hrld & Hcld & Hfm) Hsp32 Hperm Hfc.
  destruct ls70e_static_checks as (_ & Devo & _); destruct (linkorder_resolves_funct _ _ _ _ (ls70e_LO_ls lp H70) Devo) as (b_ev & Hsev & Hfev).
  destruct (ls70_cenv_LevelCommand lp H70) as (co & Eco & Hft & Hfs); pose proof (ls70g2_sb_unpack _ _ Hsb) as [Scc Sst].
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hinv))))))) as (Hpr0 & Hvsk0 & _ & Hrom0).
  assert (Hfm_full : ls70_frames_match (globalenv lp) m_init m (lsb_stack sb) (LSF_Loop ret cnt :: fs) sp ob) by exact (conj Hsp2 (conj Hrv (conj Hrld (conj Hcld Hfm)))).
  unfold level_script.f_level_cmd_loop_until in Hfc; g70_inv_fn Hfc.
  eapply ls_exec_seq_norm in H1; [| intros ? ? ? ? Hs; eapply ls70f_exec_always_norm in Hs; [exact Hs | reflexivity]]; destruct H1 as (? & ? & ? & ? & Hev & Hif & ->).
  repeat lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => eapply ls_exec_seq_norm in Ha; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Ha as (? & ? & ? & ? & Hs0 & Ha & ->); apply ls_exec_Sset_inv in Hs0 as (? & _ & -> & -> & -> & _) end.
  inv Hev; lazymatch goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply ls_eval_global_funct_eq in Hef; [| exact Hsev | do 3 eexists; reflexivity]; subst end;
  lazymatch goal with Hff : Genv.find_funct _ _ = Some _ |- _ => rewrite Hfev in Hff; inv Hff end;
  repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end; match goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end;
  lazymatch goal with Hfc0 : eval_funcall _ _ _ (Internal level_script.f_eval_script_op) _ _ _ _ |- _ => destruct (ls70g_eval_script_op_pure _ _ _ _ _ _ _ Hfc0) as (-> & ->) end; rewrite ?E0_left, ?E0_right; inv Hif; destruct b.
  - (* true: CMD_NEXT then pop 2 *)
    lazymatch goal with Hb : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
      eapply ls_exec_seq_norm in Hb; [| intros ? ? ? ? Hs; eapply ls70f_exec_always_norm in Hs; [exact Hs | reflexivity]]; destruct Hb as (? & ? & ? & m1 & Hnx & Hpop & ->);
      eapply ls70c_exec_cmd_next_stmt in Hnx; [| exact Eco | exact Hft | exact Hfs | exact Scc | g70_neq | g70_neq]; destruct Hnx as (-> & _ & ? & ? & sz & Lcc & Lsz & Hst1); rewrite Hcc in Lcc; injection Lcc as <- <-;
      pose proof (ls70e_cmd_next_preserves_rom_inv _ _ _ _ _ _ _ _ _ H70 Hinit Hsb Hinv Hcc Hop Lsz Hst1) as (Hinv1 & Hu1 & Enb1);
      eapply ls_exec_seq_norm in Hpop; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hpop as (? & ? & ? & ? & Hs4 & Ha4 & ->);
      apply ls_exec_Sset_inv in Hs4 as (? & He4 & -> & -> & -> & _); eapply ls_eval_global_load in He4; [| exact Sst | reflexivity];
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1) in He4; [| left; symmetry; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto]]; rewrite Htop in He4; inv He4;
      eapply ls_exec_global_assign in Ha4; [| exact Sst | reflexivity]; destruct Ha4 as (? & ? & Hea4 & Hca4 & Hst2 & -> & -> & _);
      inv Hea4; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gss in Ht; injection Ht as <- end;
      match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in Hc; subst end;
      lazymatch goal with Ho : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Ho; rewrite ?g3_4x in Ho; rewrite (ls70g_ptr_u32_ofs _ _ sp 2 _ Osub ltac:(right; repeat split; lia)) in Ho; inv Ho end;
      unfold sem_cast, classify_cast in Hca4; change Archi.ptr64 with false in Hca4; cbn in Hca4; inv Hca4;
      pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hinv1))))))) as (Hpr1 & Hvsk1 & _ & Hrom1);
      destruct (ls70g_priv_step _ _ _ _ _ _ _ _ _ Hsb (or_intror (or_introl eq_refl)) Hst2 (fun b0 Hb0 => conj (proj1 (Hpr1 b0 Hb0)) (conj (proj1 (proj2 (Hpr1 b0 Hb0))) (ls70g_priv9_val_stack _ _ _ Hsb b0 Hb0))) Hvsk1 Hrom1) as (Hu2 & Enb2 & Hpr2 & Hvsk2 & Hrom2 & Hvp2);
      pose proof (Mem.load_store_same _ _ _ _ _ _ Hst1) as Hcc1;
      pose proof (ls70g_valid_ptr_noblk _ _ _ _ _ Hsb (proj1 Hinv) (ls70g2_perm_of_hop _ _ _ _ Hop)) as Hnb0_;
      destruct (ls70g_priv_step _ _ _ _ _ _ _ _ _ Hsb (or_introl eq_refl) Hst1 (fun b0 Hb0 => conj (proj1 (Hpr0 b0 Hb0)) (conj (proj1 (proj2 (Hpr0 b0 Hb0))) (Hnb0_ b0 (or_intror Hb0)))) Hvsk0 Hrom0) as (_ & _ & _ & _ & _ & Hvp1_);
      assert (Hfm1 : ls70_frames_match (globalenv lp) m_init m1 (lsb_stack sb) fs (sp - 2) ob) by (eapply ls70e_frames_of_store; [exact Hst1 | left; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact Hvp1_ | exact Hfm]);
      destruct (ls70g_next_ptr_valid _ _ _ _ _ _ _ _ H70 Hinit Hsb (proj1 Hinv) Hop Lsz) as [_ Hnb1_];
      assert (Hinv2 : LS70RomStateInv (globalenv lp) sb m_init m' (Vptr b_cmd (Ptrofs.add o_cmd (Ptrofs.repr (Int.unsigned sz)))))
        by (eapply ls70g_rebuild_rom with (sp := sp - 2); [exact Hinv1 | exact (Hvp2 _ (proj1 Hinv1)) | lia | exact (Mem.load_store_same _ _ _ _ _ _ Hst2) | eapply ls70g_load_store_ne; [exact Hst2 | symmetry; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | eapply ls70g_load_store_ne; [exact Hst1 | symmetry; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact Hbase]] | eapply ls70e_frames_of_store; [exact Hst2 | left; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact Hvp2 | exact Hfm1] | exact Hnb1_ | exact Hpr2 | exact Hvsk2 | exact Hrom2 | intros bx ch ox v0_ Hbx Hl; exact (ls70g_store_priv_keep_6 _ _ _ _ _ _ _ _ Hsb (or_intror (or_introl eq_refl)) Hst2 bx ch ox v0_ Hbx Hl)]);
      repeat (rewrite E0_left || rewrite E0_right); split; [reflexivity | split; [eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2] | split; [congruence | eexists; split; [eapply ls70g_load_store_ne; [exact Hst2 | symmetry; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact Hcc1] | exact Hinv2]]]] end.
  - (* false: jump to ret *)
    lazymatch goal with Hb : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => g3_read_ret Hb Scc Sst Htop Hrld Hsb Hrv Hperm sp Hsp2 Hsp32 end.
    match goal with Hd : Mem.load Mint32 m (lsb_stack sb) (4 * (sp - 2)) = Some _ |- _ => unfold Mptr in Hrld; change Archi.ptr64 with false in Hrld; rewrite Hrld in Hd; inv Hd end.
    match goal with Hc1 : sem_cast ?r_ _ _ _ = Some ?x0_, Hc2 : sem_cast ?x0_ _ _ _ = Some ?v1_ |- _ => assert (Ev1 : v1_ = r_) by (destruct Hrv as [(? & ? & ? & ? & ? & ? & _ & _ & _ & -> & _) | (? & ? & -> & _)]; unfold sem_cast, classify_cast in Hc1, Hc2; change Archi.ptr64 with false in Hc1, Hc2; cbn in Hc1, Hc2; inv Hc1; inv Hc2; reflexivity); rewrite Ev1 in Hst_cc end.
    assert (Hrsp0 : 0 <= sp <= 32) by lia;
    g3_jump_ret Hst_cc Hinv Hsb Hrv Hperm Hrld Htop Hbase Hfm_full
      Hrsp0 (Mem.unchanged_on_refl (fun b _ => ~ In b (lsb_stack sb :: ls70_priv9_blocks sb)) m) (eq_refl (Mem.nextblock m))
      (fun b0 Hb0 => conj (proj1 (Hpr0 b0 Hb0)) (proj1 (proj2 (Hpr0 b0 Hb0)))) Hvsk0 Hrom0
      (fun (vp : val) (Hp : ls70_valid_script_ptr (globalenv lp) m_init m vp) => Hp)
      (fun (bx : block) (ch : memory_chunk) (ox : Z) (v0 : val) Hbx Hl => ls70g_store_priv_keep_6 _ _ _ _ _ _ _ _ Hsb (or_introl eq_refl) Hst_cc bx ch ox v0 Hbx Hl) (ls70g_valid_ptr_lr _ _ _ _ Hrv).
Qed.

(* OpTopScriptFull70G2.v -- Stack push helpers + 0x06, 0x0D, 0x0A. (<= 250L) *)
From Coq Require Import Bool ZArith List Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario level_script memory level_main_scripts jrb_script.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpROMLevelScripts OpMainLevelScripts OpLevelScriptExecLoop OpTopFull70Engine OpTopInit70 OpTopLevelScriptStepA OpTopLevelScriptStepB OpTopLevelScriptStepC OpTopScriptFull70A OpTopScriptFull70B OpTopScriptFull70C OpTopScriptFull70D OpTopScriptFull70E OpTopScriptFull70F OpTopScriptFull70G.
Local Open Scope Z_scope.
Local Opaque jrb_linked_full_70 pt_ls70_14 ids_to_ptree.

Local Lemma g2_4x : forall z, match z with 0 => 0 | Z.pos y' => Z.pos y'~0~0 | Z.neg y' => Z.neg y'~0~0 end = 4 * z. Proof. destruct z; reflexivity. Qed.
Lemma ls70g2_load_s16_cast_u32 : forall m b o v vr,
  Mem.load Mint16signed m b o = Some v -> sem_cast v tshort tuint m = Some vr -> exists ir, vr = Vint ir.
Proof.
  intros m b o v vr Hl Hc; destruct (Mem.load_loadbytes _ _ _ _ _ Hl) as (bs & _ & ->); unfold decode_val in Hc.
  destruct (proj_bytes bs); unfold sem_cast, classify_cast in Hc; change Archi.ptr64 with false in Hc; cbn in Hc; try discriminate Hc; inv Hc; eexists; reflexivity.
Qed.
Lemma ls70g2_sb_unpack : forall ge sb, LS70ScriptBlocksMatch ge sb ->
  Genv.find_symbol ge level_script._sCurrentCmd = Some (lsb_curcmd sb) /\ Genv.find_symbol ge level_script._sStackTop = Some (lsb_stack_top sb).
Proof. intros ge sb (Scc & _ & _ & _ & Sst & _); exact (conj Scc Sst). Qed.
Lemma ls70g2_cmd_ne_st : forall ge sb m_init m b_cmd o_cmd op,
  LS70ScriptBlocksMatch ge sb -> LS70RomStateInv ge sb m_init m (Vptr b_cmd o_cmd) ->
  Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op) -> b_cmd <> lsb_stack_top sb.
Proof.
  intros ge sb m_init m b_cmd o_cmd op Hsb Hinv Hop; pose proof (proj1 (Mem.load_valid_access _ _ _ _ _ Hop)) as Ha.
  exact (ls70g_valid_ptr_noblk ge sb m_init m (Vptr b_cmd o_cmd) Hsb (proj1 Hinv)
    (fun b ox E => ltac:(inv E; exact (ex_intro _ Cur (ex_intro _ Readable (Ha (Ptrofs.unsigned ox) ltac:(cbn; lia))))))
    (lsb_stack_top sb) ltac:(cbn; tauto)).
Qed.
Lemma ls70g2_perm_of_hop : forall m b_cmd o_cmd op,
  Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op) ->
  forall b ox, Vptr b_cmd o_cmd = Vptr b ox -> exists k p, Mem.perm m b (Ptrofs.unsigned ox) k p.
Proof. intros m b_cmd o_cmd op Hop b ox E; inv E; pose proof (proj1 (Mem.load_valid_access _ _ _ _ _ Hop)) as Ha; exact (ex_intro _ Cur (ex_intro _ Readable (Ha (Ptrofs.unsigned ox) ltac:(cbn; lia)))). Qed.

Local Lemma g2_jump_target_valid : forall lp sb m_init m b_cmd o_cmd op w vt,
  jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init -> LS70ScriptBlocksMatch (globalenv lp) sb ->
  LS70RomStateInv (globalenv lp) sb m_init m (Vptr b_cmd o_cmd) -> Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op) ->
  ((Int.unsigned op = 6 /\ w = 1%nat) \/ (Int.unsigned op = 13 /\ w = 2%nat)) ->
  Mem.load Mptr m b_cmd (Ptrofs.unsigned (Ptrofs.add o_cmd (Ptrofs.repr (4 * Z.of_nat w)))) = Some vt ->
  ls70_valid_script_ptr (globalenv lp) m_init m vt /\ (forall b0, In b0 (lsb_stack sb :: ls70_priv9_blocks sb) -> spec_val_no_blk b0 vt).
Proof.
  intros lp sb m_init m b_cmd o_cmd op w vt H70 Hinit Hsb Hinv Hop Hcase Hldw.
  pose proof (proj1 Hinv) as Hvp; pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hinv)))))))))) as Hrom.
  destruct (ls70_rom_cmd_at_exact lp m_init m b_cmd o_cmd op H70 Hinit Hvp Hop) as (_ & _ & _ & c & _ & _ & _ & _ & _ & Hcok & Eop & _ & _ & _ & _ & _ & _ & _ & Had).
  unfold ls70_cmd_ok in Hcok; apply andb_prop in Hcok as [_ Htag].
  assert (Hwa : ls70_word_addrof_in ls70_linked_rom_script_ids c w = true) by (destruct Hcase as [[E ->] | [E ->]]; rewrite <- Eop, E in Htag; exact Htag).
  unfold ls70_word_addrof_in in Hwa; destruct (nth_error (dc_args c) w) as [dw|] eqn:Enw; [| discriminate Hwa]; destruct dw; try discriminate Hwa.
  apply andb_prop in Hwa as [Ho0 Hinl]; pose proof (Ptrofs.eq_spec i0 Ptrofs.zero) as Hps; rewrite Ho0 in Hps; subst i0.
  destruct (Had w i Ptrofs.zero Enw) as (bt & Hst & Hldw'); rewrite Hldw in Hldw'; inv Hldw'.
  apply existsb_exists in Hinl as (id1 & Hin_ids & Eeq); apply Pos.eqb_eq in Eeq; subst id1.
  unfold ls70_linked_rom_script_ids in Hin_ids; apply in_map_iff in Hin_ids as ([id1 gv1] & E1 & Hin_sc); cbn [fst] in E1; subst id1.
  pose proof (proj1 (forallb_forall _ _) (proj1 ls70_rom_and_70tu_static_audits) (i, gv1) Hin_sc) as Hsc.
  unfold ls70_script_ok in Hsc; cbn [snd] in Hsc; destruct (decode_gvar_script gv1) as [[| c0 r0]|] eqn:Ed1; try (apply andb_prop in Hsc as [_ Hx]; discriminate Hx); try discriminate Hsc.
  destruct (ls70e_priv_blocks_distinct (globalenv lp) sb Hsb) as [_ Hdis].
  assert (Hff : Genv.find_funct_ptr (globalenv lp) bt = None).
  { pose proof (ls70c_norepet_70 lp H70) as Hnr; destruct ls70c_rom_static_extra as (_ & Hnrm & (Dj0 & Dj1 & Dj2 & Dj3 & Dj4 & Dj5) & _).
    assert (Hne : gvar_init gv1 <> []) by (clear - Ed1; intro E; unfold decode_gvar_script in Ed1; rewrite E in Ed1; cbn in Ed1; discriminate).
    assert (Hns : forall sz, gvar_init gv1 <> [Init_space sz]) by (clear - Ed1; intros sz E; unfold decode_gvar_script in Ed1; rewrite E in Ed1; cbn in Ed1; discriminate).
    assert (Hvi : exists gv', Genv.find_var_info (globalenv lp) bt = Some gv').
    { unfold ls70_linked_rom_scripts in Hin_sc; apply in_app_or in Hin_sc as [Hm | Hj].
      - assert (Hdm : (prog_defmap level_main_scripts.prog) ! i = Some (Gvar gv1))
          by (unfold main_defined_scripts in Hm; apply in_flat_map in Hm as ([k gd] & Hpd & Hw); destruct gd as [| g0]; [contradiction |]; destruct (gvar_init g0); [contradiction |]; destruct Hw as [E | []]; inv E; exact (prog_defmap_norepet _ i (Gvar gv1) (norepet_pos_b_sound _ Hnrm) Hpd)).
        destruct (lo_resolves_gvar_init_def level_main_scripts.prog lp i gv1 Hnr (jrb_full_70_LO_lms lp H70) Hdm Hne Hns) as (b0 & gv' & Sb0 & Vb0 & _); rewrite Hst in Sb0; inv Sb0; eexists; exact Vb0.
      - assert (Hdm : (prog_defmap jrb_script.prog) ! i = Some (Gvar gv1)) by (unfold jrb_6_scripts in Hj; cbn [In] in Hj; destruct Hj as [E | [E | [E | [E | [E | [E | []]]]]]]; inv E; assumption).
        destruct (jrb_linked_full_70_core_prefix lp H70) as (lc & Hc & Hlo); destruct (lo_resolves_gvar_init_def jrb_script.prog lp i gv1 Hnr (linkorder_trans _ _ _ (jrb_core_LO_jrb_script lc Hc) Hlo) Hdm Hne Hns) as (b0 & gv' & Sb0 & Vb0 & _); rewrite Hst in Sb0; inv Sb0; eexists; exact Vb0. }
    destruct Hvi as [gv' Hvi]; apply Genv.find_var_info_iff in Hvi; unfold Genv.find_funct_ptr, Genv.find_def in *; rewrite Hvi; reflexivity. }
  split; [left; exists i, gv1, bt, Ptrofs.zero, (c0 :: r0), c0; refine (conj Hin_sc (conj Hst (conj Hff (conj eq_refl (conj (Hrom i gv1 bt Hin_sc Hst) (conj Ed1 _)))))); rewrite Ptrofs.unsigned_zero; left; reflexivity
        | intros b0 Hb0; cbn; exact (not_eq_sym (Hdis b0 i gv1 bt Hb0 Hin_sc Hst))].
Qed.

Lemma ls70g2_step_stack_store : forall ge sb m_init m m1 m2 sp vpush b_cmd o_cmd,
  LS70ScriptBlocksMatch ge sb -> LS70RomStateInv ge sb m_init m (Vptr b_cmd o_cmd) -> 0 <= sp <= 31 ->
  Mem.store Mptr m (lsb_stack_top sb) 0 (Vptr (lsb_stack sb) (Ptrofs.repr (4 * (sp + 1)))) = Some m1 ->
  Mem.store Mint32 m1 (lsb_stack sb) (Ptrofs.unsigned (Ptrofs.repr (4 * sp))) vpush = Some m2 ->
  (forall b0, In b0 (lsb_stack sb :: ls70_priv9_blocks sb) -> spec_val_no_blk b0 vpush) ->
  Mem.unchanged_on (fun b _ => ~ In b (lsb_stack sb :: ls70_priv9_blocks sb)) m m2 /\ Mem.nextblock m2 = Mem.nextblock m /\
  (forall b0, In b0 (ls70_priv9_blocks sb) -> Mem.valid_block m2 b0 /\ spec_mem_no_blk b0 m2) /\ Mem.valid_block m2 (lsb_stack sb) /\
  (forall id gv b_scr, In (id, gv) ls70_linked_rom_scripts -> Genv.find_symbol ge id = Some b_scr -> Mem.unchanged_on (fun b _ => b = b_scr) m_init m2) /\
  (forall vp, ls70_valid_script_ptr ge m_init m vp -> ls70_valid_script_ptr ge m_init m2 vp) /\
  Mem.load Mptr m2 (lsb_stack_top sb) 0 = Some (Vptr (lsb_stack sb) (Ptrofs.repr (4 * (sp + 1)))) /\
  Mem.load Mptr m2 (lsb_curcmd sb) 0 = Mem.load Mptr m (lsb_curcmd sb) 0 /\
  Mem.load Mptr m2 (lsb_stack_base sb) 0 = Mem.load Mptr m (lsb_stack_base sb) 0 /\
  (forall bx ch ox v0, In bx [lsb_status sb; lsb_reg sb; lsb_delay1 sb; lsb_delay2 sb; lsb_scur_area sb; lsb_lvl_pool sb] -> Mem.load ch m bx ox = Some v0 -> Mem.load ch m2 bx ox = Some v0) /\
  (forall fs ob, ls70_frames_match ge m_init m (lsb_stack sb) fs sp ob -> ls70_frames_match ge m_init m2 (lsb_stack sb) fs sp ob).
Proof.
  intros ge sb m_init m m1 m2 sp vpush b_cmd o_cmd Hsb Hinv Hsp Hst1 Hst2 Hvnb.
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hinv))))))) as (Hpr0 & Hvsk0 & _ & Hrom0).
  destruct (ls70g_priv_step _ _ _ _ _ _ _ _ _ Hsb (or_intror (or_introl eq_refl)) Hst1 (fun b0 Hb0 => conj (proj1 (Hpr0 b0 Hb0)) (conj (proj1 (proj2 (Hpr0 b0 Hb0))) (ls70g_priv9_val_stack _ _ _ Hsb b0 Hb0))) Hvsk0 Hrom0) as (Hu1 & Enb1 & Hpr1 & Hvsk1 & Hrom1 & Hvp1).
  destruct (ls70g_priv_step _ _ _ _ _ _ _ _ _ Hsb (or_intror (or_intror (or_introl eq_refl))) Hst2 (fun b0 Hb0 => conj (proj1 (Hpr1 b0 Hb0)) (conj (proj2 (Hpr1 b0 Hb0)) (Hvnb b0 (or_intror Hb0)))) Hvsk1 Hrom1) as (Hu2 & Enb2 & Hpr2 & Hvsk2 & Hrom2 & Hvp2).
  assert (Hlk : forall ch ox v0, Mem.load ch m (lsb_stack sb) ox = Some v0 -> ox + size_chunk ch <= 4 * sp -> Mem.load ch m2 (lsb_stack sb) ox = Some v0)
    by (intros ch ox v0 Hl Ho; erewrite Mem.load_store_other; [| exact Hst2 | right; left; rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); exact Ho]; eapply ls70g_load_store_ne; [exact Hst1 | eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact Hl]).
  assert (Hfm_le : forall fs k ob, k <= sp -> ls70_frames_match ge m_init m (lsb_stack sb) fs k ob -> ls70_frames_match ge m_init m2 (lsb_stack sb) fs k ob).
  { induction fs as [| fr r IH]; intros k ob Hk Hm; [exact Hm | destruct fr as [rt pb | rt | rt cnt]].
    - destruct Hm as (Hk2 & Esb & Hvr & Hl1 & Hl2 & Hr); exact (conj Hk2 (conj Esb (conj (Hvp2 _ (Hvp1 _ Hvr)) (conj (Hlk _ _ _ Hl1 ltac:(g70_mptr; cbn [size_chunk]; lia)) (conj (Hlk _ _ _ Hl2 ltac:(g70_mptr; cbn [size_chunk]; lia)) (IH (k - 2) pb ltac:(lia) Hr)))))).
    - destruct Hm as (Hk1 & Hvr & Hl1 & Hr); exact (conj Hk1 (conj (Hvp2 _ (Hvp1 _ Hvr)) (conj (Hlk _ _ _ Hl1 ltac:(g70_mptr; cbn [size_chunk]; lia)) (IH (k - 1) ob ltac:(lia) Hr)))).
    - destruct Hm as (Hk2 & Hvr & Hl1 & Hl2 & Hr); exact (conj Hk2 (conj (Hvp2 _ (Hvp1 _ Hvr)) (conj (Hlk _ _ _ Hl1 ltac:(g70_mptr; cbn [size_chunk]; lia)) (conj (Hlk _ _ _ Hl2 ltac:(g70_mptr; cbn [size_chunk]; lia)) (IH (k - 2) ob ltac:(lia) Hr))))). }
  repeat match goal with |- _ /\ _ => split end;
    [eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2] | congruence | exact Hpr2 | exact Hvsk2 | exact Hrom2 | intros vp Hp; exact (Hvp2 _ (Hvp1 _ Hp))
    | erewrite Mem.load_store_other; [exact (Mem.load_store_same _ _ _ _ _ _ Hst1) | exact Hst2 | left; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto]]
    | erewrite Mem.load_store_other; [| exact Hst2 | left; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto]]; erewrite Mem.load_store_other; [reflexivity | exact Hst1 | left; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto]]
    | erewrite Mem.load_store_other; [| exact Hst2 | left; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto]]; erewrite Mem.load_store_other; [reflexivity | exact Hst1 | left; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto]]
    | intros bx ch ox v0 Hbx Hl; eapply ls70g_store_priv_keep_6; [exact Hsb | right; right; left; reflexivity | exact Hst2 | exact Hbx | eapply ls70g_store_priv_keep_6; [exact Hsb | right; left; reflexivity | exact Hst1 | exact Hbx | exact Hl]]
    | intros fs ob Hm; exact (Hfm_le fs sp ob ltac:(lia) Hm)].
Qed.

Lemma ls70g2_exec_push_ret : forall (ge : genv) (co : composite) sb m_init m b_cmd o_cmd op sp t_p t_a t_b t_c le t le' m' ox,
  LS70ScriptBlocksMatch ge sb -> LS70RomStateInv ge sb m_init m (Vptr b_cmd o_cmd) ->
  (genv_cenv ge) ! level_script._LevelCommand = Some co -> field_offset (genv_cenv ge) level_script._type (co_members co) = OK (0, Full) -> field_offset (genv_cenv ge) level_script._size (co_members co) = OK (1, Full) ->
  Mem.load Mptr m (lsb_curcmd sb) 0 = Some (Vptr b_cmd o_cmd) -> Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op) ->
  Mem.load Mptr m (lsb_stack_top sb) 0 = Some (Vptr (lsb_stack sb) (Ptrofs.repr (4 * sp))) -> 0 <= sp <= 31 ->
  t_p <> t_a -> t_p <> t_b -> t_p <> t_c -> t_a <> t_b -> t_b <> t_c ->
  exec_stmt function_entry2 ge empty_env le m
    (Ssequence
      (Ssequence (Sset t_p (Evar level_script._sStackTop (tptr tuint)))
        (Sassign (Evar level_script._sStackTop (tptr tuint)) (Ebinop Oadd (Etempvar t_p (tptr tuint)) (Econst_int (Int.repr 1) tint) (tptr tuint))))
      (Ssequence (Sset t_a (Evar level_script._sCurrentCmd (tptr (Tstruct level_script._LevelCommand noattr))))
        (Ssequence (Sset t_b (Efield (Ederef (Etempvar t_a (tptr (Tstruct level_script._LevelCommand noattr))) (Tstruct level_script._LevelCommand noattr)) level_script._size tuchar))
          (Ssequence (Sset t_c (Evar level_script._sCurrentCmd (tptr (Tstruct level_script._LevelCommand noattr))))
            (Sassign (Ederef (Etempvar t_p (tptr tuint)) tuint)
              (Ecast (Ecast (Ebinop Oadd (Ebinop Oshl (Etempvar t_b tuchar) (Ebinop Oshr (Esizeof (tptr tvoid) tuint) (Econst_int (Int.repr 3) tint) tuint) tint)
                (Ecast (Etempvar t_c (tptr (Tstruct level_script._LevelCommand noattr))) (tptr tuchar)) (tptr tuchar)) (tptr (Tstruct level_script._LevelCommand noattr))) tuint)))))) t le' m' ox ->
  t = E0 /\ ox = Out_normal /\ exists m1 sz,
    Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned (Ptrofs.add o_cmd (Ptrofs.repr 1))) = Some (Vint sz) /\
    Mem.store Mptr m (lsb_stack_top sb) 0 (Vptr (lsb_stack sb) (Ptrofs.repr (4 * (sp + 1)))) = Some m1 /\
    Mem.store Mint32 m1 (lsb_stack sb) (Ptrofs.unsigned (Ptrofs.repr (4 * sp))) (Vptr b_cmd (Ptrofs.add o_cmd (Ptrofs.repr (Int.unsigned sz)))) = Some m'.
Proof.
  intros ge co sb m_init m b_cmd o_cmd op sp t_p t_a t_b t_c le t le' m' ox Hsb Hinv Eco Hft Hfs Hcc Hop Htop Hsp Hpa Hpb Hpc Hab Hbc Hp.
  pose proof (ls70g2_sb_unpack _ _ Hsb) as [Scc Sst].
  eapply ls_exec_seq_norm in Hp; [| intros ? ? ? ? Hs; eapply ls70f_exec_always_norm in Hs; [exact Hs | reflexivity]]; destruct Hp as (? & ? & ? & m1 & Hinc & Hwr & ->).
  eapply ls_exec_seq_norm in Hinc; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hinc as (? & ? & ? & ? & Hs1 & Ha1 & ->).
  apply ls_exec_Sset_inv in Hs1 as (? & He1 & -> & -> & -> & _); eapply ls_eval_global_load in He1; [| exact Sst | reflexivity]; rewrite Htop in He1; inv He1.
  eapply ls_exec_global_assign in Ha1; [| exact Sst | reflexivity]; destruct Ha1 as (? & ? & Hea1 & Hca1 & Hst1 & -> & -> & _).
  inv Hea1; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gss in Ht; injection Ht as <- end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in Hc; subst end.
  lazymatch goal with Ho : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Ho; rewrite ?g2_4x in Ho; rewrite (ls70g_ptr_u32_ofs _ _ sp 1 _ Oadd ltac:(left; repeat split; lia)) in Ho; inv Ho end.
  unfold sem_cast, classify_cast in Hca1; change Archi.ptr64 with false in Hca1; cbn in Hca1; inv Hca1; rewrite ?g2_4x in *.
  eapply ls_exec_seq_norm in Hwr; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hwr as (? & ? & ? & ? & Hsa & Hwr & ->).
  apply ls_exec_Sset_inv in Hsa as (? & Hea & -> & -> & -> & _); eapply ls_eval_global_load in Hea; [| exact Scc | reflexivity].
  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1) in Hea; [| left; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto]]; rewrite Hcc in Hea; inv Hea.
  eapply ls_exec_seq_norm in Hwr; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hwr as (? & ? & ? & ? & Hsb0 & Hwr & ->).
  apply ls_exec_Sset_inv in Hsb0 as (vb & Heb & -> & -> & -> & _); eapply ls_eval_cmd_field_u8 in Heb; [| exact Eco | exact Hft | exact Hfs | rewrite PTree.gss; reflexivity | right; split; reflexivity].
  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1) in Heb; [| left; exact (ls70g2_cmd_ne_st _ _ _ _ _ _ _ Hsb Hinv Hop)].
  eapply ls_exec_seq_norm in Hwr; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hwr as (? & ? & ? & ? & Hsc0 & Hwr & ->).
  apply ls_exec_Sset_inv in Hsc0 as (? & Hec & -> & -> & -> & _); eapply ls_eval_global_load in Hec; [| exact Scc | reflexivity].
  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1) in Hec; [| left; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto]]; rewrite Hcc in Hec; inv Hec.
  inv Hwr; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite !PTree.gso in Ht by congruence; rewrite PTree.gss in Ht; injection Ht as <- end.
  repeat match goal with
  | H : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Esizeof _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in H; subst end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar t_b _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gso in Ht by congruence; rewrite PTree.gss in Ht; injection Ht as <- end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar t_c _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gss in Ht; injection Ht as <- end.
  cbn [typeof tptr sizeof sem_binary_operation] in *; unfold Vptrofs in *; change Archi.ptr64 with false in *; cbn [sizeof] in *.
  match goal with Hsr : sem_shr _ _ _ _ = Some _ |- _ => cbn in Hsr; change (Int.ltu (Int.repr 3) Int.iwordsize) with true in Hsr; inv Hsr end.
  destruct vb as [| sz | | | |]; match goal with Hsh : sem_shl _ _ _ _ = Some _ |- _ => cbn in Hsh; try discriminate Hsh; change (Int.ltu (Int.shru (Ptrofs.to_int (Ptrofs.repr 4)) (Int.repr 3)) Int.iwordsize) with true in Hsh; inv Hsh end.
  change (Int.shru (Ptrofs.to_int (Ptrofs.repr 4)) (Int.repr 3)) with Int.zero in *; rewrite Int.shl_zero in *.
  repeat match goal with H : sem_add _ _ _ _ _ _ = Some _ |- _ => unfold sem_add, classify_add, sem_add_ptr_int, tuchar in H; cbn in H; inv H | H : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast in H; change Archi.ptr64 with false in H; cbn in H; inv H | H : Some _ = Some _ |- _ => inv H end.
  inv H11; cbn in *; try discriminate; unfold Mem.storev in *; rewrite ?g2_4x in *; match goal with E : By_value _ = By_value _ |- _ => inv E end.
  pose proof (ls_load_u8_bound _ _ _ _ Heb) as [_ Hsz_sgn].
  replace (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_ints sz)) with (Ptrofs.repr (Int.unsigned sz)) in *
    by (unfold Ptrofs.mul, Ptrofs.of_ints; rewrite Hsz_sgn, (Ptrofs.unsigned_repr 1) by (change Ptrofs.max_unsigned with 4294967295; lia); rewrite Z.mul_1_l, Ptrofs.repr_unsigned; reflexivity).
  repeat (rewrite E0_left || rewrite E0_right); split; [reflexivity | split; [reflexivity | exists m1, sz; exact (conj Heb (conj Hst1 H0))]].
Qed.

Local Ltac g2_jal_finish H70 Hinit Hsb Hinv Hcc Hop Htop Hbase Hfm fs sp ob Hsp Hldsz Hst1 Hst2 Hbr Ha w Eop Hssv Hfsv Esv Scc :=
  let lp_ := lazymatch type of H70 with jrb_linked_full_70 ?x => x end in let sb_ := lazymatch type of Hcc with Mem.load Mptr _ (lsb_curcmd ?x) 0 = _ => x end in
  let m_init_ := lazymatch type of Hinit with Genv.init_mem _ = Some ?x => x end in let m_ := lazymatch type of Hcc with Mem.load Mptr ?x _ 0 = _ => x end in
  let b_cmd_ := lazymatch type of Hcc with Mem.load Mptr _ _ 0 = Some (Vptr ?x _) => x end in let o_cmd_ := lazymatch type of Hcc with Mem.load Mptr _ _ 0 = Some (Vptr _ ?x) => x end in
  let op_ := lazymatch type of Hop with Mem.load Mint8unsigned _ _ _ = Some (Vint ?x) => x end in
  let sz_ := lazymatch type of Hldsz with Mem.load Mint8unsigned _ _ _ = Some (Vint ?x) => x end in
  let m2_ := lazymatch type of Hst2 with Mem.store _ _ _ _ _ = Some ?x => x end in
  destruct (ls70g_next_ptr_valid _ _ _ _ _ _ _ _ H70 Hinit Hsb (proj1 Hinv) Hop Hldsz) as [Hret_vp Hret_nb];
  destruct (ls70g2_step_stack_store _ _ _ _ _ m2_ sp _ _ _ Hsb Hinv ltac:(lia) Hst1 Hst2 Hret_nb) as (Hu12 & Enb12 & Hpr12 & Hvsk12 & Hrom12 & Hvp12 & Htop12 & Hcc12 & Hbase12 & H6_12 & Hfm12);
  assert (Hret_ld : Mem.load Mptr m2_ (lsb_stack sb_) (4 * sp) = Some (Vptr b_cmd_ (Ptrofs.add o_cmd_ (Ptrofs.repr (Int.unsigned sz_))))) by (rewrite <- (Ptrofs.unsigned_repr (4 * sp)) by (change Ptrofs.max_unsigned with 4294967295; lia); exact (Mem.load_store_same _ _ _ _ _ _ Hst2));
  eapply ls_exec_seq_norm in Hbr; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hbr as (? & ? & ? & ? & Hs_a & Hbr & ->); apply ls_exec_Sset_inv in Hs_a as (? & He_a & -> & -> & -> & _); eapply ls_eval_global_load in He_a; [| exact Scc | reflexivity]; rewrite Hcc12, Hcc in He_a; inv He_a;
  eapply ls_exec_seq_norm in Hbr; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hbr as (? & ? & ? & ? & Hs_b & Hc & ->); apply ls_exec_Sset_inv in Hs_b as (? & He_b & -> & -> & -> & _); eapply ls70c_eval_cmd_get_deref in He_b; [| rewrite PTree.gss; reflexivity | tauto | reflexivity]; destruct He_b as (? & ? & Ep & Hldw); injection Ep as <- <-;
  assert (Hldw0 : Mem.load Mptr m_ b_cmd_ (Ptrofs.unsigned (Ptrofs.add o_cmd_ (Ptrofs.repr (4 * Z.of_nat w)))) = Some _) by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst2) in Hldw; [| left; exact (Hret_nb (lsb_stack sb_) ltac:(cbn; tauto))]; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1) in Hldw; [exact Hldw | left; exact (Hret_nb (lsb_stack_top sb_) ltac:(cbn; tauto))]);
  destruct (g2_jump_target_valid lp_ sb_ m_init_ m_ b_cmd_ o_cmd_ op_ w _ H70 Hinit Hsb Hinv Hop ltac:(first [left; exact (conj Eop eq_refl) | right; exact (conj Eop eq_refl)]) Hldw0) as [Hvt_vp0 Hvt_nb];
  inv Hc; lazymatch goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ => rewrite Esv in Hef; eapply ls_eval_global_funct_eq in Hef; [| exact Hssv | do 3 eexists; reflexivity]; subst end;
  lazymatch goal with Hff : Genv.find_funct _ _ = Some _ |- _ => rewrite Hfsv in Hff; inv Hff end;
  lazymatch goal with Hal : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hal; match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gss in Ht; inv Ht end; match goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end end;
  lazymatch goal with Hfc0 : eval_funcall _ _ _ (Internal memory.f_segmented_to_virtual) _ _ _ _ |- _ => destruct (op_full70_segmented_to_virtual_id lp_ _ _ _ _ _ Hfc0) as (-> & -> & -> & _) end;
  lazymatch goal with Htf : type_of_fundef (Internal memory.f_segmented_to_virtual) = _ |- _ => cbn in Htf; inv Htf end;
  eapply ls_exec_global_assign in Ha; [| exact Scc | reflexivity]; destruct Ha as (? & ? & Hea & Hca & Hst3 & -> & -> & _);
  apply ls_eval_temp_eq in Hea; cbn [set_opttemp] in Hea; rewrite PTree.gss in Hea; injection Hea as <-;
  assert (Hvt_vp : ls70_valid_script_ptr (globalenv lp_) m_init_ _ _) by (exact (Hvp12 _ Hvt_vp0));
  lazymatch type of Hvt_vp with ls70_valid_script_ptr _ _ _ ?vt_ =>
  lazymatch goal with Hc1 : sem_cast vt_ _ (tptr tvoid) _ = Some ?v2_, Hc2 : sem_cast ?v2_ _ _ _ = Some ?x0_ |- _ =>
    assert (Ev_eq : x0_ = vt_) by (destruct Hvt_vp as [(? & ? & ? & ? & ? & ? & _ & _ & _ & -> & _) | (? & ? & -> & _)]; unfold sem_cast, classify_cast in Hc1, Hc2; change Archi.ptr64 with false in Hc1, Hc2; cbn in Hc1, Hc2; inv Hc1; inv Hc2; reflexivity); rewrite Ev_eq in * end end;
  destruct (ls70g_priv_step _ _ _ _ _ _ _ _ _ Hsb (or_introl eq_refl) Hst3 (fun b0 Hb0 => conj (proj1 (Hpr12 b0 Hb0)) (conj (proj2 (Hpr12 b0 Hb0)) (Hvt_nb b0 (or_intror Hb0)))) Hvsk12 Hrom12) as (Hu3 & Enb3 & Hpr3 & Hvsk3 & Hrom3 & Hvp3);
  assert (Hsp1 : 1 <= sp + 1) by lia;
  assert (Hfm3 : ls70_frames_match (globalenv lp_) m_init_ _ (lsb_stack sb_) (LSF_Link (Vptr b_cmd_ (Ptrofs.add o_cmd_ (Ptrofs.repr (Int.unsigned sz_)))) :: fs) (sp + 1) ob) by (refine (conj Hsp1 (conj (Hvp3 _ (Hvp12 _ Hret_vp)) (conj _ _))); [eapply ls70g_load_store_ne; [exact Hst3 | eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | replace (4 * (sp + 1 - 1)) with (4 * sp) by lia; exact Hret_ld] | replace (sp + 1 - 1) with sp by lia; eapply ls70e_frames_of_store; [exact Hst3 | left; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact Hvp3 | exact (Hfm12 _ _ Hfm)]]);
  assert (Hrsp' : 0 <= sp + 1 <= 32) by lia;
  assert (Hinv3 : LS70RomStateInv (globalenv lp_) sb_ m_init_ _ _) by (eapply ls70g_rebuild_rom; [exact Hinv | exact (Hvp3 _ Hvt_vp) | exact Hrsp' | eapply ls70g_load_store_ne; [exact Hst3 | eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact Htop12] | eapply ls70g_load_store_ne; [exact Hst3 | symmetry; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | rewrite Hbase12; exact Hbase] | exact Hfm3 | exact Hvt_nb | exact Hpr3 | exact Hvsk3 | exact Hrom3 | intros bx ch ox v0_ Hbx Hl; eapply ls70g_store_priv_keep_6; [exact Hsb | left; reflexivity | exact Hst3 | exact Hbx | exact (H6_12 bx ch ox v0_ Hbx Hl)]]);
  repeat (rewrite E0_left || rewrite E0_right); split; [reflexivity | split; [eapply Mem.unchanged_on_trans; [exact Hu12 | exact Hu3] | split; [congruence | lazymatch type of Hinv3 with LS70RomStateInv _ _ _ _ ?vt_ => exists vt_; split; [rewrite <- (ls70g_valid_ptr_lr _ _ _ _ Hvt_vp); exact (Mem.load_store_same _ _ _ _ _ _ Hst3) | exact Hinv3] end]]].

Theorem op_full70_cmd_jump_and_link : forall lp sb m_init m b_cmd o_cmd op fs sp ob t m' vres,
  jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init -> LS70ScriptBlocksMatch (globalenv lp) sb ->
  Int.unsigned op = 6 -> LS70RomStateInv (globalenv lp) sb m_init m (Vptr b_cmd o_cmd) ->
  Mem.load Mptr m (lsb_curcmd sb) 0 = Some (Vptr b_cmd o_cmd) -> Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op) ->
  Mem.load Mptr m (lsb_stack_top sb) 0 = Some (Vptr (lsb_stack sb) (Ptrofs.repr (4 * sp))) -> Mem.load Mptr m (lsb_stack_base sb) 0 = Some (ls70_base_val (lsb_stack sb) ob) ->
  ls70_frames_match (globalenv lp) m_init m (lsb_stack sb) fs sp ob -> 0 <= sp <= 31 ->
  eval_funcall function_entry2 (globalenv lp) m (Internal level_script.f_level_cmd_jump_and_link) nil t m' vres ->
  ls70f_pure_handler_post (globalenv lp) sb m_init m m' t.
Proof.
  intros lp sb m_init m b_cmd o_cmd op fs sp ob t m' vres H70 Hinit Hsb Eop Hinv Hcc Hop Htop Hbase Hfm Hsp Hfc.
  destruct ls70e_static_checks as (Dsv & _ & _ & _ & Esv & _); apply Pos.eqb_eq in Esv; destruct (linkorder_resolves_funct _ _ _ _ (ls70_LO_mem lp H70) Dsv) as (b_sv & Hssv & Hfsv).
  destruct (ls70_cenv_LevelCommand lp H70) as (co & Eco & Hft & Hfs); pose proof (ls70g2_sb_unpack _ _ Hsb) as [Scc Sst].
  unfold level_script.f_level_cmd_jump_and_link in Hfc; g70_inv_fn Hfc.
  eapply ls_exec_seq_norm in H1; [| intros ? ? ? ? Hs; eapply ls70f_exec_always_norm in Hs; [exact Hs | reflexivity]]; destruct H1 as (? & ? & ? & ? & Hp & H2b & ->).
  eapply ls70g2_exec_push_ret in Hp; [| exact Hsb | exact Hinv | exact Eco | exact Hft | exact Hfs | exact Hcc | exact Hop | exact Htop | exact Hsp | g70_neq | g70_neq | g70_neq | g70_neq | g70_neq]; destruct Hp as (-> & _ & m1 & sz & Hldsz & Hst1 & Hst2).
  eapply ls_exec_seq_norm in H2b; [| intros ? ? ? ? Hs; eapply ls70f_exec_always_norm in Hs; [exact Hs | reflexivity]]; destruct H2b as (? & ? & ? & ? & Hbr & Ha & ->).
  g2_jal_finish H70 Hinit Hsb Hinv Hcc Hop Htop Hbase Hfm fs sp ob Hsp Hldsz Hst1 Hst2 Hbr Ha 1%nat Eop Hssv Hfsv Esv Scc.
Qed.

Theorem op_full70_cmd_jump_and_link_if : forall lp sb m_init m b_cmd o_cmd op fs sp ob t m' vres,
  jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init -> LS70ScriptBlocksMatch (globalenv lp) sb ->
  Int.unsigned op = 13 -> LS70RomStateInv (globalenv lp) sb m_init m (Vptr b_cmd o_cmd) ->
  Mem.load Mptr m (lsb_curcmd sb) 0 = Some (Vptr b_cmd o_cmd) -> Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op) ->
  Mem.load Mptr m (lsb_stack_top sb) 0 = Some (Vptr (lsb_stack sb) (Ptrofs.repr (4 * sp))) -> Mem.load Mptr m (lsb_stack_base sb) 0 = Some (ls70_base_val (lsb_stack sb) ob) ->
  ls70_frames_match (globalenv lp) m_init m (lsb_stack sb) fs sp ob -> 0 <= sp <= 31 ->
  eval_funcall function_entry2 (globalenv lp) m (Internal level_script.f_level_cmd_jump_and_link_if) nil t m' vres ->
  ls70f_pure_handler_post (globalenv lp) sb m_init m m' t.
Proof.
  intros lp sb m_init m b_cmd o_cmd op fs sp ob t m' vres H70 Hinit Hsb Eop Hinv Hcc Hop Htop Hbase Hfm Hsp Hfc.
  destruct ls70e_static_checks as (Dsv & Devo & _ & _ & Esv & _); apply Pos.eqb_eq in Esv; destruct (linkorder_resolves_funct _ _ _ _ (ls70_LO_mem lp H70) Dsv) as (b_sv & Hssv & Hfsv).
  destruct (linkorder_resolves_funct _ _ _ _ (ls70e_LO_ls lp H70) Devo) as (b_ev & Hsev & Hfev); destruct (ls70_cenv_LevelCommand lp H70) as (co & Eco & Hft & Hfs); pose proof (ls70g2_sb_unpack _ _ Hsb) as [Scc Sst].
  unfold level_script.f_level_cmd_jump_and_link_if in Hfc; g70_inv_fn Hfc.
  eapply ls_exec_seq_norm in H1; [| intros ? ? ? ? Hs; eapply ls70f_exec_always_norm in Hs; [exact Hs | reflexivity]]; destruct H1 as (? & ? & ? & ? & Hev & Hif & ->).
  repeat lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => eapply ls_exec_seq_norm in Ha; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Ha as (? & ? & ? & ? & Hs0 & Ha & ->); apply ls_exec_Sset_inv in Hs0 as (? & _ & -> & -> & -> & _) end.
  inv Hev; lazymatch goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply ls_eval_global_funct_eq in Hef; [| exact Hsev | do 3 eexists; reflexivity]; subst end;
  lazymatch goal with Hff : Genv.find_funct _ _ = Some _ |- _ => rewrite Hfev in Hff; inv Hff end;
  repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end; match goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end;
  lazymatch goal with Hfc0 : eval_funcall _ _ _ (Internal level_script.f_eval_script_op) _ _ _ _ |- _ => destruct (ls70g_eval_script_op_pure _ _ _ _ _ _ _ Hfc0) as (-> & ->) end; rewrite ?E0_left, ?E0_right;
  inv Hif; destruct b; [| lazymatch goal with Hb : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => g70_nx Hb H70 Hinit Hsb Hinv (Mem.unchanged_on_refl (fun b _ => ~ In b (lsb_stack sb :: ls70_priv9_blocks sb)) m) Hcc Hop Eco Hft Hfs end].
  lazymatch goal with Hb : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    eapply ls_exec_seq_norm in Hb; [| intros ? ? ? ? Hs; eapply ls70f_exec_always_norm in Hs; [exact Hs | reflexivity]]; destruct Hb as (? & ? & ? & ? & Hp & H2b & ->);
    eapply ls70g2_exec_push_ret in Hp; [| exact Hsb | exact Hinv | exact Eco | exact Hft | exact Hfs | exact Hcc | exact Hop | exact Htop | exact Hsp | g70_neq | g70_neq | g70_neq | g70_neq | g70_neq]; destruct Hp as (-> & _ & m1 & sz & Hldsz & Hst1 & Hst2) end.
  eapply ls_exec_seq_norm in H2b; [| intros ? ? ? ? Hs; eapply ls70f_exec_always_norm in Hs; [exact Hs | reflexivity]]; destruct H2b as (? & ? & ? & ? & Hbr & Ha & ->).
  g2_jal_finish H70 Hinit Hsb Hinv Hcc Hop Htop Hbase Hfm fs sp ob Hsp Hldsz Hst1 Hst2 Hbr Ha 2%nat Eop Hssv Hfsv Esv Scc.
Qed.

Theorem op_full70_cmd_loop_begin : forall lp sb m_init m b_cmd o_cmd op fs sp ob t m' vres,
  jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init -> LS70ScriptBlocksMatch (globalenv lp) sb ->
  LS70RomStateInv (globalenv lp) sb m_init m (Vptr b_cmd o_cmd) ->
  Mem.load Mptr m (lsb_curcmd sb) 0 = Some (Vptr b_cmd o_cmd) -> Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op) ->
  Mem.load Mptr m (lsb_stack_top sb) 0 = Some (Vptr (lsb_stack sb) (Ptrofs.repr (4 * sp))) -> Mem.load Mptr m (lsb_stack_base sb) 0 = Some (ls70_base_val (lsb_stack sb) ob) ->
  ls70_frames_match (globalenv lp) m_init m (lsb_stack sb) fs sp ob -> 0 <= sp <= 30 ->
  eval_funcall function_entry2 (globalenv lp) m (Internal level_script.f_level_cmd_loop_begin) nil t m' vres ->
  ls70f_pure_handler_post (globalenv lp) sb m_init m m' t.
Proof.
  intros lp sb m_init m b_cmd o_cmd op fs sp ob t m' vres H70 Hinit Hsb Hinv Hcc Hop Htop Hbase Hfm Hsp Hfc.
  destruct (ls70_cenv_LevelCommand lp H70) as (co & Eco & Hft & Hfs); pose proof (ls70g2_sb_unpack _ _ Hsb) as [Scc Sst].
  unfold level_script.f_level_cmd_loop_begin in Hfc; g70_inv_fn Hfc.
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
  lazymatch goal with Ho : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Ho; rewrite ?g2_4x in Ho; rewrite (ls70g_ptr_u32_ofs _ _ (sp + 1) 1 _ Oadd ltac:(left; repeat split; lia)) in Ho; inv Ho end.
  unfold sem_cast, classify_cast in Hca2; change Archi.ptr64 with false in Hca2; cbn in Hca2; inv Hca2.
  inv Hwr2; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end; match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gss in Ht; injection Ht as <- end;
  match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in Hc; subst end;
  match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast in Hc; cbn in Hc; inv Hc end.
  lazymatch goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha end;
  lazymatch goal with E : _ = By_value _ |- _ => cbn in E; inv E end;
  lazymatch goal with Hs : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in Hs; rewrite ?g2_4x in Hs end.
  lazymatch goal with Hst4 : Mem.store Mint32 m3 (lsb_stack sb) _ _ = Some m4 |- _ =>
    assert (Hnb0 : forall b0, In b0 (lsb_stack sb :: ls70_priv9_blocks sb) -> spec_val_no_blk b0 (Vptr b_cmd o_cmd)) by (exact (ls70g_valid_ptr_noblk _ _ _ _ _ Hsb (proj1 Hinv) (ls70g2_perm_of_hop _ _ _ _ Hop)));
    assert (Hsp0 : 0 <= sp + 1 <= 32) by lia; assert (Hsp1 : 0 <= sp + 1 <= 31) by lia; assert (Hsp2 : 0 <= sp + 2 <= 32) by lia; assert (Hsp2' : 2 <= sp + 2) by lia; assert (Hsp1' : 1 <= sp + 1) by lia;
    assert (Hfm2 : ls70_frames_match (globalenv lp) m_init m2 (lsb_stack sb) (LSF_Link (Vptr b_cmd (Ptrofs.add o_cmd (Ptrofs.repr (Int.unsigned sz)))) :: fs) (sp + 1) ob)
      by (refine (conj Hsp1' (conj (Hvp12 _ Hret_vp) (conj _ _))); [replace (4 * (sp + 1 - 1)) with (4 * sp) by lia; exact Hret_ld | replace (sp + 1 - 1) with sp by lia; exact (Hfm12 _ _ Hfm)]);
    assert (Hinv2 : LS70RomStateInv (globalenv lp) sb m_init m2 (Vptr b_cmd o_cmd)) by (eapply ls70g_rebuild_rom; [exact Hinv | exact (Hvp12 _ (proj1 Hinv)) | exact Hsp0 | exact Htop12 | rewrite Hbase12; exact Hbase | exact Hfm2 | exact Hnb0 | exact Hpr12 | exact Hvsk12 | exact Hrom12 | exact H6_12]);
    destruct (ls70g2_step_stack_store _ _ _ _ _ m4 (sp + 1) (Vint Int.zero) _ _ Hsb Hinv2 Hsp1 Hst3 Hst4 ltac:(intros; exact I)) as (Hu34 & Enb34 & Hpr34 & Hvsk34 & Hrom34 & Hvp34 & Htop34 & Hcc34 & Hbase34 & H6_34 & Hfm34);
    assert (Hfm4 : ls70_frames_match (globalenv lp) m_init m4 (lsb_stack sb) (LSF_Loop (Vptr b_cmd (Ptrofs.add o_cmd (Ptrofs.repr (Int.unsigned sz)))) Int.zero :: fs) (sp + 2) ob)
      by (refine (conj Hsp2' (conj (Hvp34 _ (Hvp12 _ Hret_vp)) (conj _ (conj _ _)))); [replace (4 * (sp + 2 - 2)) with (4 * sp) by lia; erewrite Mem.load_store_other; [| exact Hst4 | right; left; rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); g70_mptr; cbn [size_chunk]; lia]; eapply ls70g_load_store_ne; [exact Hst3 | eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact Hret_ld] | replace (4 * (sp + 2 - 1)) with (4 * (sp + 1)) by lia; rewrite <- (Ptrofs.unsigned_repr (4 * (sp + 1))) by (change Ptrofs.max_unsigned with 4294967295; lia); exact (Mem.load_store_same _ _ _ _ _ _ Hst4) | replace (sp + 2 - 2) with sp by lia; pose proof (proj2 (proj2 (proj2 (Hfm34 _ _ Hfm2)))) as Hft_; replace (sp + 1 - 1) with sp in Hft_ by lia; exact Hft_]);
    assert (Hinv4 : LS70RomStateInv (globalenv lp) sb m_init m4 (Vptr b_cmd o_cmd))
      by (eapply ls70g_rebuild_rom; [exact Hinv2 | exact (Hvp34 _ (Hvp12 _ (proj1 Hinv))) | exact Hsp2 | replace (sp + 1 + 1) with (sp + 2) in Htop34 by lia; exact Htop34 | rewrite Hbase34, Hbase12; exact Hbase | exact Hfm4 | exact Hnb0 | exact Hpr34 | exact Hvsk34 | exact Hrom34 | exact H6_34]);
    assert (Hu14 : Mem.unchanged_on (fun b _ => ~ In b (lsb_stack sb :: ls70_priv9_blocks sb)) m m4) by (eapply Mem.unchanged_on_trans; [exact Hu12 | exact Hu34]);
    assert (Hop4 : Mem.load Mint8unsigned m4 b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op)) by (eapply ls70f_op_unch; [exact Hsb | exact Hinv | exact Hop | exact Hu14]);
    assert (Hcc4 : Mem.load Mptr m4 (lsb_curcmd sb) 0 = Some (Vptr b_cmd o_cmd)) by (rewrite Hcc34, Hcc12; exact Hcc);
    clear Hst2 Hinv2; g70_nx Hnx H70 Hinit Hsb Hinv4 Hu14 Hcc4 Hop4 Eco Hft Hfs end.
Qed.

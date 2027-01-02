(* ======================================================================= *)
(* OpTopScriptFull70E.v -- Part 5/6 of full `level_script_execute` closure.*)
(* 1. 8th other `verified_9_level_callbacks`:                              *)
(*    `star_select.f_lvl_update_obj_and_load_act_button_actions`.          *)
(* 2. Pure helpers (`segmented_to_virtual`, `eval_script_op`) + reusable   *)
(*    `LS70RomStateInv` store-preservation engine (`ls70e_store_rom_core`).*)
(* 3. Direct `ClightBigstep` proofs on `jrb_linked_full_70 lp` preserving  *)
(*    `LS70RomStateInv` + `Mem.unchanged_on` outside `b_stack :: priv9`    *)
(*    for 13 pure control-flow/stack/var jump-table handlers:              *)
(*    `0x10`, `0x32`, `0x13`, `0x20`, `0x03`, `0x04`, `0x05`, `0x0C`,      *)
(*    `0x06`, `0x07`, `0x0A`, `0x0B`, and `0x3C` (`OP_GET` read-only).     *)
(* ZERO `JRBTopAssembly` dependency, ZERO `Admitted`, ZERO custom axioms.  *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario level_script level_update area memory save_file surface_collision
  object_list_processor level_main_scripts jrb_script star_select.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpSaveBufferExclusivity OpSaveChainAndFraming
  OpSaveFileRestA OpLevelScriptAndInitEval OpROMLevelScripts OpMainLevelScripts
  OpLevelScriptExecLoop OpFull69ReadOnlyTables OpFull70TuCallCollapse
  OpTopFull70Engine OpTopInit70 OpTopROTables70 OpTopSaveCollapse70
  OpTopLevelScriptStepA OpTopLevelScriptStepB OpTopLevelScriptStepC
  OpTopScriptFull70A OpTopScriptFull70B OpTopScriptFull70C OpTopScriptFull70D.
Local Open Scope Z_scope.
Local Opaque jrb_linked_full_70 pt_ls70_14 ids_to_ptree.

Local Ltac e70_inv_fn Hfc :=
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *;
  match goal with Hav : alloc_variables _ _ _ nil ?ma ?mb |- _ => inversion Hav; subst mb; clear Hav end;
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end;
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
Local Ltac e70_neq := apply Pos.eqb_neq; vm_compute; reflexivity.

Lemma ls70e_static_checks :
  (prog_defmap memory.prog) ! memory._segmented_to_virtual = Some (Gfun (Internal memory.f_segmented_to_virtual)) /\
  (prog_defmap level_script.prog) ! level_script._eval_script_op = Some (Gfun (Internal level_script.f_eval_script_op)) /\
  Pos.eqb star_select._area_update_objects area._area_update_objects = true /\
  Pos.eqb star_select._play_sound level_update._play_sound = true /\
  Pos.eqb level_script._segmented_to_virtual memory._segmented_to_virtual = true /\
  forallb (fun id0 => forallb (fun id1 => negb (Pos.eqb id0 id1)) ls70_linked_rom_script_ids) (level_script._sStack :: ls70_priv9_ids) = true /\
  norepet_pos_b (level_script._sStack :: ls70_priv9_ids) = true.
Proof. repeat split; vm_cast_no_check (eq_refl _). Qed.

Lemma ls70e_LO_ls : forall lp, jrb_linked_full_70 lp -> linkorder level_script.prog lp.
Proof. intros lp H; destruct (jrb_linked_full_70_core_prefix lp H) as (lc & Hc & Hlo); exact (linkorder_trans _ _ _ (jrb_core_LO_level_script lc Hc) Hlo). Qed.

(* 1. 8th Other `verified_9_level_callbacks`: `lvl_update_obj_and_load_act_button_actions` *)

Local Fixpoint stmt_always_norm (s : statement) : bool :=
  match s with Sset _ _ | Sassign _ _ | Scall _ _ _ | Sskip => true
  | Ssequence a b | Sifthenelse _ a b => stmt_always_norm a && stmt_always_norm b | _ => false end.
Local Lemma exec_stmt_always_norm : forall ge e le m s t le' m' out,
  stmt_always_norm s = true -> exec_stmt function_entry2 ge e le m s t le' m' out -> out = Out_normal.
Proof.
  intros ge e le m s; revert le m; induction s; intros le m t le' m' out Hok Hx; cbn in Hok; try discriminate;
    try (inv Hx; reflexivity).
  - apply andb_prop in Hok as [H1 H2]; inv Hx; [exact (IHs2 _ _ _ _ _ _ H2 ltac:(eassumption)) | exfalso; exact (ltac:(eauto) (IHs1 _ _ _ _ _ _ H1 ltac:(eassumption)))].
  - apply andb_prop in Hok as [H1 H2]; inv Hx; destruct b; [exact (IHs1 _ _ _ _ _ _ H1 ltac:(eassumption)) | exact (IHs2 _ _ _ _ _ _ H2 ltac:(eassumption))].
Qed.
Local Fixpoint stmt_pure_norm (s : statement) : bool :=
  match s with Sset _ _ | Sskip => true
  | Ssequence a b | Sifthenelse _ a b => stmt_pure_norm a && stmt_pure_norm b | _ => false end.
Local Lemma exec_stmt_pure_norm : forall ge e le m s t le' m' out,
  stmt_pure_norm s = true -> exec_stmt function_entry2 ge e le m s t le' m' out -> t = E0 /\ m' = m /\ out = Out_normal.
Proof.
  intros ge e le m s; revert le m; induction s; intros le m t le' m' out Hok Hx; cbn in Hok; try discriminate;
    try (inv Hx; repeat split; reflexivity).
  - apply andb_prop in Hok as [H1 H2]; inv Hx; [destruct (IHs1 _ _ _ _ _ _ H1 ltac:(eassumption)) as (-> & -> & _); destruct (IHs2 _ _ _ _ _ _ H2 ltac:(eassumption)) as (-> & -> & ->); rewrite E0_left; repeat split | exfalso; destruct (IHs1 _ _ _ _ _ _ H1 ltac:(eassumption)) as (_ & _ & Ho); congruence].
  - apply andb_prop in Hok as [H1 H2]; inv Hx; destruct b; [exact (IHs1 _ _ _ _ _ _ H1 ltac:(eassumption)) | exact (IHs2 _ _ _ _ _ _ H2 ltac:(eassumption))].
Qed.

Theorem op_full70_lvl_update_act_select_dispatch :
  forall lp b_lan b_dca b_tmr m a1 a2 t m' vres,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) star_select._sLoadedActNum = Some b_lan ->
    Genv.find_symbol (globalenv lp) star_select._gDialogCourseActNum = Some b_dca ->
    Genv.find_symbol (globalenv lp) star_select._sActSelectorMenuTimer = Some b_tmr ->
    eval_funcall function_entry2 (globalenv lp) m (Internal star_select.f_lvl_update_obj_and_load_act_button_actions) [a1; a2] t m' vres ->
    exists m1 m2 t1 t2 v_a,
      t = t1 ** t2 /\
      ((t1 = E0 /\ m1 = m) \/
       (exists b_ps fd_ps m1a va_p v_p,
          Genv.find_symbol (globalenv lp) level_update._play_sound = Some b_ps /\
          Genv.find_funct_ptr (globalenv lp) b_ps = Some fd_ps /\
          eval_funcall function_entry2 (globalenv lp) m fd_ps va_p t1 m1a v_p /\
          Mem.unchanged_on (fun b _ => b <> b_lan /\ b <> b_dca) m1a m1)) /\
      eval_funcall function_entry2 (globalenv lp) m1 (Internal area.f_area_update_objects) nil t2 m2 v_a /\
      Mem.unchanged_on (fun b _ => b <> b_tmr) m2 m'.
Proof.
  intros lp b_lan b_dca b_tmr m a1 a2 t m' vres H70 Slan Sdca Stmr Hfc.
  destruct ls70e_static_checks as (_ & _ & Eau & Eps & _); apply Pos.eqb_eq in Eau; apply Pos.eqb_eq in Eps.
  destruct (ls70_resolves_area_update_objects lp H70) as (b_au & Hsau & Hfau); clear H70.
  unfold star_select.f_lvl_update_obj_and_load_act_button_actions in Hfc; e70_inv_fn Hfc.
  lazymatch goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hx; eapply exec_stmt_always_norm in Hx; [exact Hx | reflexivity]]; destruct H as (t1 & t_rest & le1 & m1 & Hpre & Hrest & ->);
    eapply ls_exec_seq_norm in Hrest; [| intros ? ? ? ? Hx; eapply exec_stmt_always_norm in Hx; [exact Hx | reflexivity]]; destruct Hrest as (t2 & t_tl & le2a & m2 & Hcall & Htl & ->);
    eapply ls_exec_seq_norm in Htl; [| intros ? ? ? ? Hx; eapply exec_stmt_always_norm in Hx; [exact Hx | reflexivity]]; destruct Htl as (t3 & t4 & le3 & m3 & Htmr & Hret & ->) end.
  inv Hcall; lazymatch goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ => rewrite Eau in Hef; eapply ls_eval_global_funct_eq in Hef; [| exact Hsau | do 3 eexists; reflexivity]; subst end;
    lazymatch goal with Hff : Genv.find_funct _ _ = Some _ |- _ => rewrite Hfau in Hff; inv Hff end; lazymatch goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end.
  eapply ls_exec_seq_norm in Hret; [| intros ? ? ? ? Hx; eapply exec_stmt_always_norm in Hx; [exact Hx | reflexivity]]; destruct Hret as (? & ? & ? & ? & Hs3 & Hr0 & ->);
    apply ls_exec_Sset_inv in Hs3 as (? & _ & -> & -> & -> & _); inv Hr0.
  inv Htmr; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Ha; contradiction end];
    match goal with Ha : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => apply ls_exec_Sset_inv in Ha as (? & _ & -> & -> & -> & _) end;
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => eapply ls_exec_global_assign in Ha; [| exact Stmr | reflexivity]; destruct Ha as (? & ? & _ & _ & Hst_t & -> & -> & _) end.
  assert (Hu_tmr : Mem.unchanged_on (fun b _ => b <> b_tmr) m2 m') by (eapply Mem.store_unchanged_on; [exact Hst_t | intros ? _ Hne; exact (Hne eq_refl)]).
  repeat (rewrite E0_left || rewrite E0_right); exists m1, m2, t1, t2; eexists; split; [reflexivity | split; [| split; [eassumption | exact Hu_tmr]]].
  eapply ls_exec_seq_norm in Hpre; [| intros ? ? ? ? Hx; eapply exec_stmt_always_norm in Hx; [exact Hx | reflexivity]]; destruct Hpre as (? & ? & ? & ? & Hs5 & Hif1 & ->);
    apply ls_exec_Sset_inv in Hs5 as (? & _ & -> & -> & -> & _); inv Hif1;
    lazymatch goal with Hb : exec_stmt _ _ _ _ _ (if ?b0 then _ else Sskip) _ _ _ _ |- _ => destruct b0; [| inv Hb; rewrite ?E0_left; left; auto] end.
  lazymatch goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) _) _ _ _ _ |- _ =>
    eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hx; eapply exec_stmt_always_norm in Hx; [exact Hx | reflexivity]]; destruct H as (? & ? & ? & ? & Hcnd & Hif2 & ->);
    eapply exec_stmt_pure_norm in Hcnd; [| reflexivity]; destruct Hcnd as (-> & -> & _) end.
  inv Hif2; lazymatch goal with Hb : exec_stmt _ _ _ _ _ (if ?b0 then _ else Sskip) _ _ _ _ |- _ => destruct b0; [| inv Hb; rewrite ?E0_left; left; auto] end;
  lazymatch goal with H : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) _) _ _ _ _ |- _ =>
    eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hx; eapply exec_stmt_always_norm in Hx; [exact Hx | reflexivity]]; destruct H as (? & ? & ? & m1a & Hcps & Hst2 & ->); inv Hcps;
    lazymatch goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ => rewrite Eps in Hef; inv Hef; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate |] end; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate end end;
    lazymatch goal with Hff : Genv.find_funct _ _ = Some _ |- _ => rewrite Genv.find_funct_find_funct_ptr in Hff end;
    eapply ls_exec_seq_norm in Hst2; [| intros ? ? ? ? Hx; eapply exec_stmt_always_norm in Hx; [exact Hx | reflexivity]]; destruct Hst2 as (t_lan & ? & ? & m1b & Hlan & Hdca & ->);
    inv Hdca; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Ha; contradiction end];
    match goal with Ha : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => apply ls_exec_Sset_inv in Ha as (? & _ & -> & -> & -> & _) end;
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => eapply ls_exec_global_assign in Ha; [| exact Sdca | reflexivity]; destruct Ha as (? & ? & _ & _ & Hst_d & -> & -> & _) end;
    assert (Hlan_u : t_lan = E0 /\ Mem.unchanged_on (fun b _ => b <> b_lan /\ b <> b_dca) m1a m1b);
    [ clear - Slan Hlan; repeat lazymatch goal with
      | H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hx; eapply exec_stmt_always_norm in Hx; [exact Hx | reflexivity]]; destruct H as (? & ? & ? & ? & Hs & H & ->); apply ls_exec_Sset_inv in Hs as (? & _ & -> & -> & -> & _)
      | H : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv H; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b end
      end; lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => eapply ls_exec_global_assign in Ha; [| exact Slan | reflexivity]; destruct Ha as (? & ? & _ & _ & Hst_l & -> & -> & _); repeat (rewrite E0_left || rewrite E0_right); split; [reflexivity | eapply Mem.store_unchanged_on; [exact Hst_l | intros ? _ [Hne _]; exact (Hne eq_refl)]] end
    | destruct Hlan_u as [-> Hu_ab]; repeat (rewrite E0_left || rewrite E0_right); right; eexists _, _, m1a, _, _; split; [eassumption | split; [eassumption | split; [eassumption | eapply Mem.unchanged_on_trans; [exact Hu_ab | eapply Mem.store_unchanged_on; [exact Hst_d | intros ? _ [_ Hne]; exact (Hne eq_refl)]]]]] ] end.
Qed.

(* 2. Pure Helpers (`segmented_to_virtual`, `eval_script_op`) & `LS70RomStateInv` Store Engine *)

Theorem op_full70_segmented_to_virtual_id :
  forall lp addr m t m' vres,
    eval_funcall function_entry2 (globalenv lp) m (Internal memory.f_segmented_to_virtual) [addr] t m' vres ->
    t = E0 /\ m' = m /\ vres = addr /\ Cop.sem_cast addr (tptr tvoid) (tptr tvoid) m = Some addr.
Proof.
  intros lp addr m t m' vres Hfc; unfold memory.f_segmented_to_virtual in Hfc; e70_inv_fn Hfc.
  lazymatch goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
  lazymatch goal with He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end] end.
  lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite PTree.gss in Ht; inv Ht end.
  lazymatch goal with Hc1 : sem_cast ?a _ _ _ = Some ?v1, Ho : outcome_result_value _ _ _ _ |- _ =>
    inv Ho; lazymatch goal with Hc2 : sem_cast v1 _ _ _ = Some vres |- _ =>
      destruct a; unfold sem_cast, classify_cast in Hc1, Hc2; change Archi.ptr64 with false in Hc1, Hc2; cbn in Hc1, Hc2; try discriminate Hc1; inv Hc1; inv Hc2; repeat split; reflexivity end end.
Qed.

Theorem op_full70_eval_script_op_pure :
  forall lp op arg m t m' vres,
    eval_funcall function_entry2 (globalenv lp) m (Internal level_script.f_eval_script_op) [Vint op; Vint arg] t m' vres ->
    t = E0 /\ m' = m.
Proof.
  intros lp op arg m t m' vres Hfc; unfold level_script.f_eval_script_op in Hfc; e70_inv_fn Hfc.
  lazymatch goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
    eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct H as (? & ? & ? & ? & Hs0 & H & ->); apply ls_exec_Sset_inv in Hs0 as (? & _ & -> & -> & -> & _) end.
  Local Ltac e70_evop_arm H :=
    cbn [seq_of_labeled_statement] in H; inv H;
    [exfalso; lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ _) (Sset _ _)) Sbreak) _ _ _ _ |- _ =>
       inv Ha; [match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb end | match goal with Hb : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sset _ _)) _ _ _ _ |- _ => inv Hb; [match goal with Hc : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hc; contradiction end | match goal with Hc : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hc; contradiction end] end] end
    | lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ _) (Sset _ _)) Sbreak) _ _ _ _ |- _ =>
        inv Ha; [match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb end | match goal with Hb : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sset _ _)) _ _ _ _ |- _ => inv Hb; [match goal with Hc : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hc; contradiction end | match goal with Hc : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hc; contradiction end] end];
        match goal with Hb : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sset _ _)) _ _ _ _ |- _ => inv Hb; [| match goal with Hc : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hc; contradiction end]; match goal with Hc : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hc end; match goal with Hd : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hd end end; rewrite ?E0_left, ?E0_right; auto end].
  lazymatch goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sswitch _ ?ls0) (Sreturn _)) _ _ _ _ |- _ =>
    assert (Hsw : forall le0 t1 le1 m1 o1, exec_stmt function_entry2 (globalenv lp) empty_env le0 m (Sswitch (Etempvar level_script._op tschar) ls0) t1 le1 m1 o1 -> t1 = E0 /\ m1 = m /\ o1 = Out_normal);
    [ intros le0 t1 le1 m1 o1 Hx; inv Hx; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ =>
        unfold select_switch in Hs; cbn [select_switch_default select_switch_case] in Hs;
        destruct (zeq 0 _); [e70_evop_arm Hs |]; destruct (zeq 1 _); [e70_evop_arm Hs |]; destruct (zeq 2 _); [e70_evop_arm Hs |]; destruct (zeq 3 _); [e70_evop_arm Hs |];
        destruct (zeq 4 _); [e70_evop_arm Hs |]; destruct (zeq 5 _); [e70_evop_arm Hs |]; destruct (zeq 6 _); [e70_evop_arm Hs |]; destruct (zeq 7 _); [e70_evop_arm Hs |];
        cbn [seq_of_labeled_statement] in Hs; inv Hs; auto end
    | inv H; [| exfalso; lazymatch goal with Hx : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ _ |- _ => destruct (Hsw _ _ _ _ _ Hx) as (_ & _ & Ho); subst; contradiction end];
      lazymatch goal with Hx : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ _ |- _ => destruct (Hsw _ _ _ _ _ Hx) as (-> & -> & _) end; lazymatch goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end;
      repeat (rewrite E0_left || rewrite E0_right); auto ] end.
Qed.

Lemma ls70e_priv_blocks_distinct :
  forall ge sb, LS70ScriptBlocksMatch ge sb ->
    list_norepet (lsb_stack sb :: ls70_priv9_blocks sb) /\
    (forall b0 id gv b_scr, In b0 (lsb_stack sb :: ls70_priv9_blocks sb) -> In (id, gv) ls70_linked_rom_scripts -> Genv.find_symbol ge id = Some b_scr -> b0 <> b_scr).
Proof.
  intros ge sb (Scc & Sss & Srg & Ssk & Sst & Ssb & Sd1 & Sd2 & Ssa & Slp & _).
  destruct ls70e_static_checks as (_ & _ & _ & _ & _ & Hdis & Hnr).
  assert (Hsym_of : forall b0, In b0 (lsb_stack sb :: ls70_priv9_blocks sb) -> exists id0, In id0 (level_script._sStack :: ls70_priv9_ids) /\ Genv.find_symbol ge id0 = Some b0)
    by (intros b0 Hb0; cbn [ls70_priv9_blocks In] in Hb0; unfold ls70_priv9_ids; destruct Hb0 as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]]]; (eexists; split; [| eassumption]; cbn [In]; tauto)).
  assert (Hne : forall id1 id2 b1 b2, id1 <> id2 -> Genv.find_symbol ge id1 = Some b1 -> Genv.find_symbol ge id2 = Some b2 -> b1 <> b2) by (intros; eapply Genv.global_addresses_distinct; eassumption).
  split.
  - assert (Hfa : forall ids bs, list_norepet ids -> Forall2 (fun id b => Genv.find_symbol ge id = Some b) ids bs -> list_norepet bs).
    { induction ids as [| i r IH]; intros [| b br] Hn Hf; [constructor | inv Hf | inv Hf |].
      inversion Hf as [| ? ? ? ? H2 H4]; subst; inversion Hn as [| ? ? Hni Hnr0]; subst; constructor; [| exact (IH br Hnr0 H4)].
      intro Hin; assert (Hex : exists i', In i' r /\ Genv.find_symbol ge i' = Some b) by (clear - Hin H4; revert Hin; induction H4; [intros [] | intros [-> | Hr]; [exists x; split; [left; reflexivity | exact H] | destruct (IHForall2 Hr) as (i' & Hi' & Hs'); exists i'; split; [right; exact Hi' | exact Hs']]]);
      destruct Hex as (i' & Hi' & Hs'); assert (Heq : i = i') by (destruct (peq i i'); [exact e | exfalso; exact (Hne _ _ _ _ n H2 Hs' eq_refl)]); subst i'; exact (Hni Hi'). }
    apply (Hfa (level_script._sStack :: ls70_priv9_ids)); [exact (norepet_pos_b_sound _ Hnr) | unfold ls70_priv9_ids, ls70_priv9_blocks; repeat constructor; assumption].
  - intros b0 id gv b_scr Hb0 Hin Hs; destruct (Hsym_of b0 Hb0) as (id0 & Hid0 & Hs0).
    pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Hdis id0 Hid0) id (in_map fst ls70_linked_rom_scripts (id, gv) Hin)) as Hq.
    apply negb_true_iff, Pos.eqb_neq in Hq; exact (Hne id0 id b0 b_scr Hq Hs0 Hs).
Qed.

Lemma ls70e_store_rom_core :
  forall ge sb m_init m m' ch b_dst ofs v,
    LS70ScriptBlocksMatch ge sb -> In b_dst (lsb_stack sb :: ls70_priv9_blocks sb) ->
    Mem.store ch m b_dst ofs v = Some m' ->
    (forall b0, In b0 (ls70_priv9_blocks sb) -> Mem.valid_block m b0 /\ spec_mem_no_blk b0 m /\ spec_val_no_blk b0 v) ->
    Mem.valid_block m (lsb_stack sb) ->
    (forall id gv b_scr, In (id, gv) ls70_linked_rom_scripts -> Genv.find_symbol ge id = Some b_scr -> Mem.unchanged_on (fun b _ => b = b_scr) m_init m) ->
    Mem.unchanged_on (fun b _ => b <> b_dst) m m' /\ Mem.nextblock m' = Mem.nextblock m /\
    Mem.unchanged_on (fun b _ => ~ In b (lsb_stack sb :: ls70_priv9_blocks sb)) m m' /\
    (forall b0, In b0 (ls70_priv9_blocks sb) -> Mem.valid_block m' b0 /\ spec_mem_no_blk b0 m') /\
    Mem.valid_block m' (lsb_stack sb) /\
    (forall id gv b_scr, In (id, gv) ls70_linked_rom_scripts -> Genv.find_symbol ge id = Some b_scr -> Mem.unchanged_on (fun b _ => b = b_scr) m_init m') /\
    (forall vp, ls70_valid_script_ptr ge m_init m vp -> ls70_valid_script_ptr ge m_init m' vp).
Proof.
  intros ge sb m_init m m' ch b_dst ofs v Hsb Hin Hst Hpriv Hvb_sk Hrom.
  destruct (ls70e_priv_blocks_distinct ge sb Hsb) as [_ Hdis].
  assert (Hu : Mem.unchanged_on (fun b _ => b <> b_dst) m m') by (eapply Mem.store_unchanged_on; [exact Hst | intros ? _ Hne; exact (Hne eq_refl)]).
  assert (Hrom' : forall id gv b_scr, In (id, gv) ls70_linked_rom_scripts -> Genv.find_symbol ge id = Some b_scr -> Mem.unchanged_on (fun b _ => b = b_scr) m_init m')
    by (intros id gv b_scr Hi Hs; eapply Mem.unchanged_on_trans; [exact (Hrom _ _ _ Hi Hs) | eapply Mem.unchanged_on_implies; [exact Hu | intros b _ -> _; exact (not_eq_sym (Hdis b_dst id gv b_scr Hin Hi Hs))]]).
  repeat match goal with |- _ /\ _ => split end.
  - exact Hu.
  - exact (Mem.nextblock_store _ _ _ _ _ _ Hst).
  - eapply Mem.unchanged_on_implies; [exact Hu | intros b _ Hni _ ->; exact (Hni Hin)].
  - intros b0 Hb0; destruct (Hpriv b0 Hb0) as (Hv & Hm & Hvv); split; [exact (Mem.store_valid_block_1 _ _ _ _ _ _ Hst b0 Hv) | apply spec_mem_no_blk_iff; eapply osr_mem_store_no_blk; [apply spec_mem_no_blk_iff; exact Hm | apply spec_val_no_blk_iff; exact Hvv | exact Hst]].
  - exact (Mem.store_valid_block_1 _ _ _ _ _ _ Hst _ Hvb_sk).
  - exact Hrom'.
  - intros vp [(id & gv & b & o & cmds & c & Hi & Hs & Hff & -> & Hur & Hdec & Hco) | (b & o & -> & Hff & Hnp)];
      [left; exists id, gv, b, o, cmds, c; repeat match goal with |- _ /\ _ => split end; try reflexivity; try assumption; exact (Hrom' id gv b Hi Hs)
      | right; exists b, o; repeat match goal with |- _ /\ _ => split end; try reflexivity; try assumption; intros k p Hp; exact (Hnp k p (Mem.perm_store_2 _ _ _ _ _ _ Hst _ _ _ _ Hp))].
Qed.

Lemma ls70e_frames_of_store :
  forall ge m_init m m' b_stack ch b_dst ofs v fs sp ob,
    Mem.store ch m b_dst ofs v = Some m' ->
    (b_dst <> b_stack \/ 4 * sp <= ofs) ->
    (forall vp, ls70_valid_script_ptr ge m_init m vp -> ls70_valid_script_ptr ge m_init m' vp) ->
    ls70_frames_match ge m_init m b_stack fs sp ob ->
    ls70_frames_match ge m_init m' b_stack fs sp ob.
Proof.
  intros ge m_init m m' b_stack ch b_dst ofs v fs; induction fs as [| [ret pb | ret | ret cnt] r IH]; intros sp ob Hst Hdis Hvp Hfm; cbn [ls70_frames_match] in Hfm |- *; [exact Hfm | | |].
  - destruct Hfm as (H1 & H2 & H3 & H4 & H5 & H6); repeat split; try assumption; [exact (Hvp _ H3)
    | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst Mptr b_stack (4 * (sp - 2)) ltac:(destruct Hdis as [Hne | Hle]; [left; exact (not_eq_sym Hne) | right; left; unfold Mptr; change Archi.ptr64 with false; cbn [size_chunk]; lia])); exact H4
    | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst Mptr b_stack (4 * (sp - 1)) ltac:(destruct Hdis as [Hne | Hle]; [left; exact (not_eq_sym Hne) | right; left; unfold Mptr; change Archi.ptr64 with false; cbn [size_chunk]; lia])); exact H5
    | exact (IH (sp - 2) pb Hst ltac:(destruct Hdis; [left; assumption | right; lia]) Hvp H6)].
  - destruct Hfm as (H1 & H2 & H3 & H4); repeat split; try assumption; [exact (Hvp _ H2)
    | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst Mptr b_stack (4 * (sp - 1)) ltac:(destruct Hdis as [Hne | Hle]; [left; exact (not_eq_sym Hne) | right; left; unfold Mptr; change Archi.ptr64 with false; cbn [size_chunk]; lia])); exact H3
    | exact (IH (sp - 1) ob Hst ltac:(destruct Hdis; [left; assumption | right; lia]) Hvp H4)].
  - destruct Hfm as (H1 & H2 & H3 & H4 & H5); repeat split; try assumption; [exact (Hvp _ H2)
    | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst Mptr b_stack (4 * (sp - 2)) ltac:(destruct Hdis as [Hne | Hle]; [left; exact (not_eq_sym Hne) | right; left; unfold Mptr; change Archi.ptr64 with false; cbn [size_chunk]; lia])); exact H3
    | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst Mint32 b_stack (4 * (sp - 1)) ltac:(destruct Hdis as [Hne | Hle]; [left; exact (not_eq_sym Hne) | right; left; cbn [size_chunk]; lia])); exact H4
    | exact (IH (sp - 2) ob Hst ltac:(destruct Hdis; [left; assumption | right; lia]) Hvp H5)].
Qed.

Lemma ls70e_cmd_next_preserves_rom_inv :
  forall lp sb m_init m m' b_cmd o_cmd op sz,
    jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init -> LS70ScriptBlocksMatch (globalenv lp) sb ->
    LS70RomStateInv (globalenv lp) sb m_init m (Vptr b_cmd o_cmd) ->
    Mem.load Mptr m (lsb_curcmd sb) 0 = Some (Vptr b_cmd o_cmd) ->
    Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op) ->
    Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned (Ptrofs.add o_cmd (Ptrofs.repr 1))) = Some (Vint sz) ->
    Mem.store Mptr m (lsb_curcmd sb) 0 (Vptr b_cmd (Ptrofs.add o_cmd (Ptrofs.repr (Int.unsigned sz)))) = Some m' ->
    LS70RomStateInv (globalenv lp) sb m_init m' (Vptr b_cmd (Ptrofs.add o_cmd (Ptrofs.repr (Int.unsigned sz)))) /\
    Mem.unchanged_on (fun b _ => ~ In b (lsb_stack sb :: ls70_priv9_blocks sb)) m m' /\ Mem.nextblock m' = Mem.nextblock m.
Proof.
  intros lp sb m_init m m' b_cmd o_cmd op sz H70 Hinit Hsb Hinv Hcc Hop Hsz Hst.
  destruct Hinv as (Hvp & [st Hst0] & [reg Hreg] & [d1 [d2 [Hd1 Hd2]]] & [sai [Hsai Rsai]] & [lpv Hlpv] & (fs & sp & ob & Rsp & Htop & Hbase & Hfm) & Hpriv & Hvb_sk & Hna_sk & Hrom).
  destruct (ls70_rom_cmd_at_exact lp m_init m b_cmd o_cmd op H70 Hinit Hvp Hop) as (id & gv & cmds & c & hdr & _ & _ & _ & _ & _ & _ & _ & Hszb & _ & Hld1 & _ & _ & Hvp_nx & _).
  assert (Esz0 : sz = Int.repr (4 * Z.of_nat (dc_words c))) by congruence; subst sz;
  assert (Esz : Int.unsigned (Int.repr (4 * Z.of_nat (dc_words c))) = 4 * Z.of_nat (dc_words c)) by (apply Int.unsigned_repr; change Int.max_unsigned with 4294967295; clear - Hszb; lia); rewrite Esz in Hst |- *.
  destruct (ls70e_store_rom_core (globalenv lp) sb m_init m m' Mptr (lsb_curcmd sb) 0 _ Hsb (or_intror (or_introl eq_refl)) Hst
              (fun b0 Hb0 => match Hpriv b0 Hb0 with conj A (conj B C) => conj A (conj B C) end) Hvb_sk Hrom) as (Hu1 & Enb & Hu_o & Hpriv' & Hvb_sk' & Hrom' & Hvp').
  destruct (ls70e_priv_blocks_distinct (globalenv lp) sb Hsb) as [Hnr _].
  assert (Hld_o : forall ch bx o v, bx <> lsb_curcmd sb -> Mem.load ch m bx o = Some v -> Mem.load ch m' bx o = Some v)
    by (intros ch bx o v Hne Hl; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst ch bx o (or_introl Hne)); exact Hl).
  assert (Hne_cc : forall bx, In bx [lsb_stack sb; lsb_status sb; lsb_reg sb; lsb_stack_top sb; lsb_stack_base sb; lsb_delay1 sb; lsb_delay2 sb; lsb_scur_area sb; lsb_lvl_pool sb] -> bx <> lsb_curcmd sb)
    by (clear - Hnr; inv Hnr; inv H2; intros bx Hin E; subst bx; cbn [In ls70_priv9_blocks] in *; destruct Hin as [E0 | Hin]; [apply H1; rewrite E0; left; reflexivity | apply H3; exact Hin]).
  split; [| split; assumption]; unfold LS70RomStateInv; repeat match goal with |- _ /\ _ => split end;
    [ exact (Hvp' _ Hvp_nx)
    | exists st; apply Hld_o; [apply Hne_cc; cbn; tauto | exact Hst0]
    | exists reg; apply Hld_o; [apply Hne_cc; cbn; tauto | exact Hreg]
    | exists d1, d2; split; apply Hld_o; [apply Hne_cc; cbn; tauto | exact Hd1 | apply Hne_cc; cbn; tauto | exact Hd2]
    | exists sai; split; [apply Hld_o; [apply Hne_cc; cbn; tauto | exact Hsai] | exact Rsai]
    | exists lpv; apply Hld_o; [apply Hne_cc; cbn; tauto | exact Hlpv]
    | exists fs, sp, ob; split; [exact Rsp | split; [apply Hld_o; [apply Hne_cc; cbn; tauto | exact Htop] | split; [apply Hld_o; [apply Hne_cc; cbn; tauto | exact Hbase] | eapply ls70e_frames_of_store; [exact Hst | left; apply not_eq_sym, Hne_cc; cbn; tauto | exact Hvp' | exact Hfm]]]]
    | intros b0 Hb0; destruct (Hpriv' b0 Hb0) as [A B]; destruct (Hpriv b0 Hb0) as (_ & _ & C); cbn in C |- *; exact (conj A (conj B C))
    | exact Hvb_sk' | cbn in Hna_sk |- *; exact Hna_sk | exact Hrom' ].
Qed.

Lemma ls70e_single_priv_preserves_rom_inv :
  forall ge sb m_init m m' ch b_dst v addr,
    LS70ScriptBlocksMatch ge sb ->
    In b_dst [lsb_status sb; lsb_reg sb; lsb_delay1 sb; lsb_delay2 sb; lsb_scur_area sb] ->
    Mem.store ch m b_dst 0 v = Some m' ->
    (b_dst = lsb_status sb -> ch = Mint16signed /\ exists i, v = Vint i) ->
    (b_dst = lsb_reg sb -> ch = Mint32 /\ forall b0, In b0 (ls70_priv9_blocks sb) -> spec_val_no_blk b0 v) ->
    (b_dst = lsb_delay1 sb -> ch = Mint16unsigned /\ exists i, v = Vint i) ->
    (b_dst = lsb_delay2 sb -> ch = Mint16unsigned /\ exists i, v = Vint i) ->
    (b_dst = lsb_scur_area sb -> ch = Mint16signed /\ exists i, v = Vint i /\ -1 <= Int.signed (Int.sign_ext 16 i) < 8) ->
    LS70RomStateInv ge sb m_init m addr ->
    LS70RomStateInv ge sb m_init m' addr /\
    Mem.unchanged_on (fun b _ => ~ In b (lsb_stack sb :: ls70_priv9_blocks sb)) m m' /\ Mem.nextblock m' = Mem.nextblock m.
Proof.
  intros ge sb m_init m m' ch b_dst v addr Hsb Hin Hst H1 H2 H3 H4 H5 Hinv.
  destruct Hinv as (Hvp & [st Hst0] & [reg Hreg] & [d1 [d2 [Hd1 Hd2]]] & [sai [Hsai Rsai]] & [lpv Hlpv] & (fs & sp & ob & Rsp & Htop & Hbase & Hfm) & Hpriv & Hvb_sk & Hna_sk & Hrom).
  assert (Hvb0 : forall b0, In b0 (ls70_priv9_blocks sb) -> spec_val_no_blk b0 v)
    by (intros b0 Hb0; cbn [In] in Hin; destruct Hin as [<- | [<- | [<- | [<- | [<- | []]]]]];
        [destruct (H1 eq_refl) as [_ [i ->]]; exact I | exact (proj2 (H2 eq_refl) b0 Hb0) | destruct (H3 eq_refl) as [_ [i ->]]; exact I | destruct (H4 eq_refl) as [_ [i ->]]; exact I | destruct (H5 eq_refl) as [_ [i [-> _]]]; exact I]).
  assert (Hin10 : In b_dst (lsb_stack sb :: ls70_priv9_blocks sb)) by (cbn [ls70_priv9_blocks In] in Hin |- *; tauto).
  destruct (ls70e_store_rom_core ge sb m_init m m' ch b_dst 0 v Hsb Hin10 Hst (fun b0 Hb0 => match Hpriv b0 Hb0 with conj A (conj B _) => conj A (conj B (Hvb0 b0 Hb0)) end) Hvb_sk Hrom)
    as (Hu1 & Enb & Hu_o & Hpriv' & Hvb_sk' & Hrom' & Hvp').
  destruct (ls70e_priv_blocks_distinct ge sb Hsb) as [Hnr _].
  assert (Hld_o : forall ch0 bx o v0, bx <> b_dst -> Mem.load ch0 m bx o = Some v0 -> Mem.load ch0 m' bx o = Some v0)
    by (intros ch0 bx o v0 Hne Hl; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst ch0 bx o (or_introl Hne)); exact Hl).
  assert (Hne_of : forall b1 b2 : block, b1 <> b2 -> b2 <> b1) by (intros; auto).
  assert (Hne_other : forall bx, In bx [lsb_lvl_pool sb; lsb_stack_top sb; lsb_stack_base sb; lsb_stack sb] -> bx <> b_dst)
    by (clear - Hsb Hin; destruct Hsb as (_ & Sss & Srg & Ssk & Sst & Ssb' & Sd1 & Sd2 & Ssa & Slp & _); intros bx Hbx; cbn [In] in Hbx, Hin; destruct Hbx as [<- | [<- | [<- | [<- | []]]]]; destruct Hin as [<- | [<- | [<- | [<- | [<- | []]]]]]; (eapply Genv.global_addresses_distinct; [| eassumption | eassumption]; e70_neq)).
  split; [| split; assumption]; unfold LS70RomStateInv; repeat match goal with |- _ /\ _ => split end;
    try exact (Hvp' _ Hvp); try exact Hvb_sk'; try exact Hna_sk; try exact Hrom';
    [ destruct (peq b_dst (lsb_status sb)) as [-> | Hne]; [destruct (H1 eq_refl) as [-> [i ->]]; exists (Int.sign_ext 16 i); pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hl; cbn in Hl; exact Hl | exists st; exact (Hld_o _ _ _ _ (Hne_of _ _ Hne) Hst0)]
    | destruct (peq b_dst (lsb_reg sb)) as [-> | Hne]; [destruct (H2 eq_refl) as [-> _]; eexists; exact (Mem.load_store_same _ _ _ _ _ _ Hst) | exists reg; exact (Hld_o _ _ _ _ (Hne_of _ _ Hne) Hreg)]
    | exists (if peq b_dst (lsb_delay1 sb) then match v with Vint i => Int.zero_ext 16 i | _ => d1 end else d1),
             (if peq b_dst (lsb_delay2 sb) then match v with Vint i => Int.zero_ext 16 i | _ => d2 end else d2);
      split; [destruct (peq b_dst (lsb_delay1 sb)) as [-> | Hne]; [destruct (H3 eq_refl) as [-> [i ->]]; pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hl; cbn in Hl; exact Hl | exact (Hld_o _ _ _ _ (Hne_of _ _ Hne) Hd1)]
            | destruct (peq b_dst (lsb_delay2 sb)) as [-> | Hne]; [destruct (H4 eq_refl) as [-> [i ->]]; pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hl; cbn in Hl; exact Hl | exact (Hld_o _ _ _ _ (Hne_of _ _ Hne) Hd2)]]
    | destruct (peq b_dst (lsb_scur_area sb)) as [-> | Hne]; [destruct (H5 eq_refl) as [-> [i [-> Ri]]]; exists (Int.sign_ext 16 i); split; [pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hl; cbn in Hl; exact Hl | exact Ri] | exists sai; split; [exact (Hld_o _ _ _ _ (Hne_of _ _ Hne) Hsai) | exact Rsai]]
    | exists lpv; apply Hld_o; [apply Hne_other; cbn; tauto | exact Hlpv]
    | exists fs, sp, ob; split; [exact Rsp | split; [apply Hld_o; [apply Hne_other; cbn; tauto | exact Htop] | split; [apply Hld_o; [apply Hne_other; cbn; tauto | exact Hbase] | eapply ls70e_frames_of_store; [exact Hst | left; apply not_eq_sym, Hne_other; cbn; tauto | exact Hvp' | exact Hfm]]]]
    | intros b0 Hb0; destruct (Hpriv' b0 Hb0) as [A B]; destruct (Hpriv b0 Hb0) as (_ & _ & C); exact (conj A (conj B C)) ].
Qed.

Lemma ls70e_set_curcmd_preserves_rom_inv :
  forall ge sb m_init m m' addr0 addr1,
    LS70ScriptBlocksMatch ge sb -> LS70RomStateInv ge sb m_init m addr0 ->
    ls70_valid_script_ptr ge m_init m addr1 ->
    (forall b0, In b0 (lsb_stack sb :: ls70_priv9_blocks sb) -> spec_val_no_blk b0 addr1) ->
    Mem.store Mptr m (lsb_curcmd sb) 0 addr1 = Some m' ->
    LS70RomStateInv ge sb m_init m' addr1 /\
    Mem.unchanged_on (fun b _ => ~ In b (lsb_stack sb :: ls70_priv9_blocks sb)) m m' /\ Mem.nextblock m' = Mem.nextblock m.
Proof.
  intros ge sb m_init m m' addr0 addr1 Hsb Hinv Hvp1 Hnb1 Hst.
  destruct Hinv as (_ & [st Hst0] & [reg Hreg] & [d1 [d2 [Hd1 Hd2]]] & [sai [Hsai Rsai]] & [lpv Hlpv] & (fs & sp & ob & Rsp & Htop & Hbase & Hfm) & Hpriv & Hvb_sk & _ & Hrom).
  destruct (ls70e_store_rom_core ge sb m_init m m' Mptr (lsb_curcmd sb) 0 addr1 Hsb (or_intror (or_introl eq_refl)) Hst
              (fun b0 Hb0 => match Hpriv b0 Hb0 with conj A (conj B _) => conj A (conj B (Hnb1 b0 (or_intror Hb0))) end) Hvb_sk Hrom) as (_ & Enb & Hu_o & Hpriv' & Hvb_sk' & Hrom' & Hvp').
  destruct (ls70e_priv_blocks_distinct ge sb Hsb) as [Hnr _].
  assert (Hld_o : forall ch bx o v, bx <> lsb_curcmd sb -> Mem.load ch m bx o = Some v -> Mem.load ch m' bx o = Some v)
    by (intros ch bx o v Hne Hl; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst ch bx o (or_introl Hne)); exact Hl).
  assert (Hne_cc : forall bx, In bx [lsb_stack sb; lsb_status sb; lsb_reg sb; lsb_stack_top sb; lsb_stack_base sb; lsb_delay1 sb; lsb_delay2 sb; lsb_scur_area sb; lsb_lvl_pool sb] -> bx <> lsb_curcmd sb)
    by (clear - Hnr; inv Hnr; inv H2; intros bx Hin E; subst bx; cbn [In ls70_priv9_blocks] in *; destruct Hin as [E0 | Hin]; [apply H1; rewrite E0; left; reflexivity | apply H3; exact Hin]).
  split; [| split; assumption]; unfold LS70RomStateInv; repeat match goal with |- _ /\ _ => split end;
    [ exact (Hvp' _ Hvp1) | exists st; apply Hld_o; [apply Hne_cc; cbn; tauto | exact Hst0]
    | exists reg; apply Hld_o; [apply Hne_cc; cbn; tauto | exact Hreg]
    | exists d1, d2; split; apply Hld_o; [apply Hne_cc; cbn; tauto | exact Hd1 | apply Hne_cc; cbn; tauto | exact Hd2]
    | exists sai; split; [apply Hld_o; [apply Hne_cc; cbn; tauto | exact Hsai] | exact Rsai]
    | exists lpv; apply Hld_o; [apply Hne_cc; cbn; tauto | exact Hlpv]
    | exists fs, sp, ob; split; [exact Rsp | split; [apply Hld_o; [apply Hne_cc; cbn; tauto | exact Htop] | split; [apply Hld_o; [apply Hne_cc; cbn; tauto | exact Hbase] | eapply ls70e_frames_of_store; [exact Hst | left; apply not_eq_sym, Hne_cc; cbn; tauto | exact Hvp' | exact Hfm]]]]
    | intros b0 Hb0; destruct (Hpriv' b0 Hb0) as [A B]; exact (conj A (conj B (Hnb1 b0 (or_intror Hb0))))
    | exact Hvb_sk' | exact (Hnb1 _ (or_introl eq_refl)) | exact Hrom' ].
Qed.

Lemma ls70e_jump_target_valid :
  forall lp sb m_init m b_cmd o_cmd op w vt,
    jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init -> LS70ScriptBlocksMatch (globalenv lp) sb ->
    LS70RomStateInv (globalenv lp) sb m_init m (Vptr b_cmd o_cmd) ->
    Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op) ->
    ((Int.unsigned op = 5 \/ Int.unsigned op = 6) /\ w = 1%nat \/ Int.unsigned op = 12 /\ w = 2%nat) ->
    Mem.load Mptr m b_cmd (Ptrofs.unsigned (Ptrofs.add o_cmd (Ptrofs.repr (4 * Z.of_nat w)))) = Some vt ->
    ls70_valid_script_ptr (globalenv lp) m_init m vt /\
    (forall b0, In b0 (lsb_stack sb :: ls70_priv9_blocks sb) -> spec_val_no_blk b0 vt).
Proof.
  intros lp sb m_init m b_cmd o_cmd op w vt H70 Hinit Hsb Hinv Hop Hcase Hldw.
  pose proof (proj1 Hinv) as Hvp; pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hinv)))))))))) as Hrom.
  destruct (ls70_rom_cmd_at_exact lp m_init m b_cmd o_cmd op H70 Hinit Hvp Hop) as (_ & _ & _ & c & _ & _ & _ & _ & _ & Hcok & Eop & _ & _ & _ & _ & _ & _ & _ & Had).
  unfold ls70_cmd_ok in Hcok; apply andb_prop in Hcok as [_ Htag].
  assert (Hwa : ls70_word_addrof_in ls70_linked_rom_script_ids c w = true)
    by (destruct Hcase as [[[E | E] ->] | [E ->]]; rewrite <- Eop, E in Htag; exact Htag).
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


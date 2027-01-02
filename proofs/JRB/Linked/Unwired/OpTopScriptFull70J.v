(* OpTopScriptFull70J.v -- 70-TU ClightBigstep proofs & audits for:
   - `0x02` `level_cmd_exit` (100% CLOSED: 0 callee hyps, 0 `spec_extcall_abi_ok`!)
   - `0x00`/`0x01` `load_and_execute`/`exit_and_execute` & `0x1B`/`0x1C`
     `init_level`/`clear_level` (static audits + exact callee/write sets)
   - `area.f_render_game` & `LS70TailRenderLeafHyp` audit (7 direct writes,
     11 callees incl. 4 zero-call leaves, `profiler._osGetTime` whitelisted).
   ZERO `Admitted`, ZERO custom axioms. *)
From Coq Require Import Bool ZArith List Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require level_script area memory game_init profiler surface_collision object_list_processor.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpSaveBufferExclusivity OpSaveFileRestA OpTopSaveCollapse70B OpLevelScriptExecLoop OpTopLevelScriptStepA OpTopLevelScriptStepB OpTopScriptFull70A OpTopScriptFull70B OpTopScriptFull70C OpTopScriptFull70E OpTopScriptFull70F OpTopScriptFull70G OpTopScriptFull70H.
Local Open Scope Z_scope.
Local Opaque jrb_linked_full_70 pt_ls70_14 ids_to_ptree.

(* 1. Static Call & Direct-Write Collectors *)
Fixpoint j70_calls (s : statement) : list ident :=
  match s with Scall _ (Evar id _) _ => [id]
  | Ssequence a b | Sloop a b | Sifthenelse _ a b => j70_calls a ++ j70_calls b
  | Slabel _ a => j70_calls a | Sswitch _ ls => j70_ls_calls ls | _ => [] end
with j70_ls_calls (ls : labeled_statements) : list ident :=
  match ls with LSnil => [] | LScons _ a r => j70_calls a ++ j70_ls_calls r end.
Fixpoint j70_gwrites (s : statement) : list ident :=
  match s with Sassign (Evar id _) _ | Sassign (Efield (Evar id _) _ _) _ => [id]
  | Ssequence a b | Sloop a b | Sifthenelse _ a b => j70_gwrites a ++ j70_gwrites b
  | Slabel _ a => j70_gwrites a | Sswitch _ ls => j70_ls_gwrites ls | _ => [] end
with j70_ls_gwrites (ls : labeled_statements) : list ident :=
  match ls with LSnil => [] | LScons _ a r => j70_gwrites a ++ j70_ls_gwrites r end.
Fixpoint j70_has_loop_sw (s : statement) : bool :=
  match s with Sloop _ _ | Sswitch _ _ => true
  | Ssequence a b | Sifthenelse _ a b => j70_has_loop_sw a || j70_has_loop_sw b
  | Slabel _ a => j70_has_loop_sw a | _ => false end.

(* 2. Complete Static Audit for `0x00..0x02`, `0x1B..0x1C`, `area.f_render_game` & 4 Leaves *)
Definition j70_rg_writes : list ident :=
  [area._D_8032CE74; area._D_8032CE78; game_init._gDisplayListHead; area._gMenuOptSelectIndex;
   area._gSaveOptSelectIndex; area._gWarpTransDelay; area._gWarpTransition].
Definition j70_rg_protected : list ident :=
  level_script._sStack :: ls70_priv9_ids ++ ls70_bounds5_ids ++
  [object_list_processor._gMarioStates; object_list_processor._gObjectPool; game_init._gControllers] ++
  ls70_linked_rom_script_ids.
Definition j70_mp_pop_writes : list ident :=
  [memory._gMainPoolState; memory._sPoolFreeSpace; memory._sPoolListHeadL; memory._sPoolListHeadR].

Theorem j70_static_audits :
  (* `memory.f_main_pool_pop_state`: 0 vars, 0 loops/switches, 0 calls, writes only 4 pool globals *)
  (fn_vars memory.f_main_pool_pop_state = nil /\ j70_has_loop_sw (fn_body memory.f_main_pool_pop_state) = false /\
   j70_calls (fn_body memory.f_main_pool_pop_state) = nil /\
   forallb (fun id => h70_in id j70_mp_pop_writes) (j70_gwrites (fn_body memory.f_main_pool_pop_state)) = true /\
   forallb (fun id => negb (h70_in id (level_script._sStack :: ls70_priv9_ids ++ ls70_linked_rom_script_ids))) j70_mp_pop_writes = true) /\
  (* `0x00..0x02` (`load_and_execute`, `exit_and_execute`, `exit`) *)
  forallb (fun f => match fn_vars f with [] => negb (j70_has_loop_sw (fn_body f)) | _ => false end &&
    forallb (fun id => h70_in id [level_script._sCurrentCmd; level_script._sStackBase; level_script._sStackTop]) (j70_gwrites (fn_body f)) &&
    forallb (fun id => h70_in id [memory._main_pool_push_state; memory._main_pool_pop_state; memory._load_segment; memory._segmented_to_virtual]) (j70_calls (fn_body f)))
    [level_script.f_level_cmd_load_and_execute; level_script.f_level_cmd_exit_and_execute; level_script.f_level_cmd_exit] = true /\
  (* `0x1B..0x1C` (`init_level`, `clear_level`) *)
  forallb (fun f => match fn_vars f with [] => negb (j70_has_loop_sw (fn_body f)) | _ => false end &&
    forallb (fun id => h70_in id [level_script._sCurrentCmd]) (j70_gwrites (fn_body f)) &&
    forallb (fun id => h70_in id [level_script._init_graph_node_start; level_script._clear_objects; level_script._clear_areas;
                                  level_script._clear_area_graph_nodes; memory._main_pool_push_state; memory._main_pool_pop_state]) (j70_calls (fn_body f)))
    [level_script.f_level_cmd_init_level; level_script.f_level_cmd_clear_level] = true /\
  (* `area.f_render_game`: 0 vars, 0 loops/switches, all 7 direct writes disjoint from `j70_rg_protected` *)
  (fn_vars area.f_render_game = nil /\ j70_has_loop_sw (fn_body area.f_render_game) = false /\
   forallb (fun id => h70_in id j70_rg_writes) (j70_gwrites (fn_body area.f_render_game)) = true /\
   forallb (fun id => negb (h70_in id j70_rg_protected)) j70_rg_writes = true) /\
  (* 4 zero-call leaf callees of `f_render_game` pass `70H.h70_fn_ok` directly! *)
  h70_fn_ok [game_init._gDisplayListHead] [] [game_init._gDisplayListHead] [] game_init.f_clear_framebuffer = true /\
  h70_fn_ok [game_init._gDisplayListHead] [] [game_init._gDisplayListHead] [] game_init.f_clear_viewport = true /\
  h70_fn_ok [game_init._gDisplayListHead] [] [game_init._gDisplayListHead] [] game_init.f_make_viewport_clip_rect = true /\
  (* `set_warp_transition_rgb` has 0 calls, 0 vars, writes only `gWarpTrans{Red,Green,Blue,FBSetColor}` *)
  (fn_vars area.f_set_warp_transition_rgb = nil /\ j70_calls (fn_body area.f_set_warp_transition_rgb) = nil /\
   forallb (fun id => h70_in id [area._gWarpTransRed; area._gWarpTransGreen; area._gWarpTransBlue; area._gWarpTransFBSetColor])
           (j70_gwrites (fn_body area.f_set_warp_transition_rgb)) = true /\
   forallb (fun id => negb (h70_in id j70_rg_protected))
           [area._gWarpTransRed; area._gWarpTransGreen; area._gWarpTransBlue; area._gWarpTransFBSetColor] = true) /\
  (* `prog_defmap` checks for `main_pool_pop_state` and `profiler._osGetTime` (whitelisted External!) *)
  (prog_defmap memory.prog) ! memory._main_pool_pop_state = Some (Gfun (Internal memory.f_main_pool_pop_state)) /\
  (prog_defmap profiler.prog) ! profiler._osGetTime = Some (Gfun (External (EF_external "osGetTime"%string (mksignature nil AST.Xlong cc_default)) nil tulong cc_default)) /\
  Pos.eqb level_script._main_pool_pop_state memory._main_pool_pop_state = true /\
  In "osGetTime"%string spec_n64_os_hw_extcalls.
Proof. repeat split; first [vm_cast_no_check (eq_refl _) | unfold spec_n64_os_hw_extcalls; cbn; tauto]. Qed.

(* 3. Standalone CLOSED Write-Set Proof for `memory.f_main_pool_pop_state` *)
Local Lemma j70_mp_step_copy :
  forall (ge : genv) tp id_g b_g t_p t_f fld ty_f ch0 m le t le' m' out,
    Genv.find_symbol ge id_g = Some b_g -> access_mode ty_f = By_value ch0 ->
    exec_stmt function_entry2 ge empty_env le m
      (Ssequence (Sset t_p (Evar memory._gMainPoolState tp))
        (Ssequence (Sset t_f (Efield (Ederef (Etempvar t_p tp) (Tstruct memory._MainPoolState noattr)) fld ty_f))
          (Sassign (Evar id_g ty_f) (Etempvar t_f ty_f)))) t le' m' out ->
    t = E0 /\ out = Out_normal /\
    exists ch v_st, Mem.store ch m b_g 0 v_st = Some m' /\
      (forall b0, spec_mem_no_blk b0 m -> spec_mem_no_blk b0 m').
Proof.
  intros ge tp id_g b_g t_p t_f fld ty_f ch0 m le t le' m' out Sg Ham Hx.
  eapply ls_exec_seq_norm in Hx; [| intros ? ? ? ? Ha; inv Ha; reflexivity].
  destruct Hx as (? & ? & ? & ? & Hs1 & Hx & ->); inv Hs1.
  eapply ls_exec_seq_norm in Hx; [| intros ? ? ? ? Ha; inv Ha; reflexivity].
  destruct Hx as (? & ? & ? & ? & Hs2 & Ha & ->); apply ls_exec_Sset_inv in Hs2 as (vf & Hevf & -> & -> & -> & _).
  eapply ls_exec_global_assign in Ha; [| exact Sg | exact Ham]; destruct Ha as (v0 & v1 & Hea & Hca & Hst & -> & -> & ->).
  apply ls_eval_temp_eq in Hea; rewrite PTree.gss in Hea; inv Hea.
  repeat (rewrite E0_left || rewrite E0_right); split; [reflexivity | split; [reflexivity |]].
  eexists _, v1; split; [exact Hst | intros b0 Hm0].
  assert (Hvf : spec_val_no_blk b0 v0).
  { inv Hevf; match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl end;
    (match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [Mem.loadv] in * end);
    try (match goal with Hld : Mem.load _ _ _ _ = Some _ |- _ => apply spec_val_no_blk_iff; eapply osr_mem_load_no_blk; [apply spec_mem_no_blk_iff; exact Hm0 | exact Hld] end);
    try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; exact I end);
    try (match goal with Hld : access_mode _ = _ |- _ => rewrite Ham in Hld; discriminate Hld end);
    match goal with Hld : _ = _ |- _ => cbn in Hld; rewrite Ham in Hld; discriminate Hld end. }
  apply spec_mem_no_blk_iff; eapply osr_mem_store_no_blk; [apply spec_mem_no_blk_iff; exact Hm0 | eapply osr_sem_cast_no_blk; [apply spec_val_no_blk_iff; exact Hvf | exact Hca] | exact Hst].
Qed.

Lemma op_full70_main_pool_pop_state_writes_only :
  forall lp b_mps b_fs b_hl b_hr m t m' vres,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) memory._gMainPoolState = Some b_mps ->
    Genv.find_symbol (globalenv lp) memory._sPoolFreeSpace = Some b_fs ->
    Genv.find_symbol (globalenv lp) memory._sPoolListHeadL = Some b_hl ->
    Genv.find_symbol (globalenv lp) memory._sPoolListHeadR = Some b_hr ->
    eval_funcall function_entry2 (globalenv lp) m (Internal memory.f_main_pool_pop_state) nil t m' vres ->
    t = E0 /\ Mem.unchanged_on (fun b _ => b <> b_mps /\ b <> b_fs /\ b <> b_hl /\ b <> b_hr) m m' /\
    Mem.nextblock m' = Mem.nextblock m /\ (forall b o k p, Mem.perm m' b o k p -> Mem.perm m b o k p) /\
    (forall b0, spec_mem_no_blk b0 m -> spec_mem_no_blk b0 m').
Proof.
  intros lp b_mps b_fs b_hl b_hr m t m' vres _ Smps Sfs Shl Shr Hfc.
  unfold memory.f_main_pool_pop_state in Hfc.
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *;
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end;
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end;
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end;
  lazymatch goal with H : exec_stmt _ _ _ _ ?m0 _ _ _ _ _ |- _ => rename m0 into m end.
  lazymatch goal with H : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hx; eapply j70_mp_step_copy with (id_g := memory._sPoolFreeSpace) (ty_f := tuint) (ch0 := Mint32) in Hx; [exact (proj1 (proj2 Hx)) | exact Sfs | reflexivity]];
    destruct H as (? & ? & ? & m1 & H1s & H & ->); eapply j70_mp_step_copy with (id_g := memory._sPoolFreeSpace) (ty_f := tuint) (ch0 := Mint32) in H1s; [destruct H1s as (-> & _ & c1 & v1 & Hst1 & Hnb1) | exact Sfs | reflexivity];
    eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hx; eapply j70_mp_step_copy with (id_g := memory._sPoolListHeadL) (ty_f := tptr (Tstruct memory._MainPoolBlock noattr)) (ch0 := Mptr) in Hx; [exact (proj1 (proj2 Hx)) | exact Shl | reflexivity]];
    destruct H as (? & ? & ? & m2 & H2s & H & ->); eapply j70_mp_step_copy with (id_g := memory._sPoolListHeadL) (ty_f := tptr (Tstruct memory._MainPoolBlock noattr)) (ch0 := Mptr) in H2s; [destruct H2s as (-> & _ & c2 & v2 & Hst2 & Hnb2) | exact Shl | reflexivity];
    eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hx; eapply j70_mp_step_copy with (id_g := memory._sPoolListHeadR) (ty_f := tptr (Tstruct memory._MainPoolBlock noattr)) (ch0 := Mptr) in Hx; [exact (proj1 (proj2 Hx)) | exact Shr | reflexivity]];
    destruct H as (? & ? & ? & m3 & H3s & H & ->); eapply j70_mp_step_copy with (id_g := memory._sPoolListHeadR) (ty_f := tptr (Tstruct memory._MainPoolBlock noattr)) (ch0 := Mptr) in H3s; [destruct H3s as (-> & _ & c3 & v3 & Hst3 & Hnb3) | exact Shr | reflexivity];
    eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hx; eapply j70_mp_step_copy with (id_g := memory._gMainPoolState) (ty_f := tptr (Tstruct memory._MainPoolState noattr)) (ch0 := Mptr) in Hx; [exact (proj1 (proj2 Hx)) | exact Smps | reflexivity]];
    destruct H as (? & ? & ? & m4 & H4s & H & ->); eapply j70_mp_step_copy with (id_g := memory._gMainPoolState) (ty_f := tptr (Tstruct memory._MainPoolState noattr)) (ch0 := Mptr) in H4s; [destruct H4s as (-> & _ & c4 & v4 & Hst4 & Hnb4) | exact Smps | reflexivity];
    eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hx; inv Hx; reflexivity];
    destruct H as (? & ? & ? & ? & Hs5 & Hr5 & ->); inv Hs5; inv Hr5
  end.
  repeat (rewrite E0_left || rewrite E0_right).
  split; [reflexivity | split; [
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst1 | intros ? _ (_ & Hn & _); exact (Hn eq_refl)] |];
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst2 | intros ? _ (_ & _ & Hn & _); exact (Hn eq_refl)] |];
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst3 | intros ? _ (_ & _ & _ & Hn); exact (Hn eq_refl)] |];
    eapply Mem.store_unchanged_on; [exact Hst4 | intros ? _ (Hn & _); exact (Hn eq_refl)]
  | split; [erewrite (Mem.nextblock_store _ _ _ _ _ _ Hst4), (Mem.nextblock_store _ _ _ _ _ _ Hst3), (Mem.nextblock_store _ _ _ _ _ _ Hst2), (Mem.nextblock_store _ _ _ _ _ _ Hst1); reflexivity
  | split; [intros b o k p Hp; exact (Mem.perm_store_2 _ _ _ _ _ _ Hst1 _ _ _ _ (Mem.perm_store_2 _ _ _ _ _ _ Hst2 _ _ _ _ (Mem.perm_store_2 _ _ _ _ _ _ Hst3 _ _ _ _ (Mem.perm_store_2 _ _ _ _ _ _ Hst4 _ _ _ _ Hp))))
  | intros b0 Hm0; exact (Hnb4 b0 (Hnb3 b0 (Hnb2 b0 (Hnb1 b0 Hm0))))]]]].
Qed.

(* 4. 100% CLOSED 70-TU Theorem for `0x02` `level_cmd_exit` (0 callee hyps, 0 `spec_extcall_abi_ok`!) *)
Local Ltac j70_inv_ls Hfc :=
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *;
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end;
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end;
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end;
  lazymatch goal with H : exec_stmt _ _ _ _ ?m0 _ _ _ _ _ |- _ => rename m0 into m end.
Local Ltac j70_neq := apply Pos.eqb_neq; vm_compute; reflexivity.

Theorem op_full70_cmd_exit :
  forall lp sb m_init m b_cmd o_cmd ret pb r sp b_mps b_fs b_hl b_hr t m' vres,
    jrb_linked_full_70 lp -> LS70ScriptBlocksMatch (globalenv lp) sb ->
    Genv.find_symbol (globalenv lp) memory._gMainPoolState = Some b_mps ->
    Genv.find_symbol (globalenv lp) memory._sPoolFreeSpace = Some b_fs ->
    Genv.find_symbol (globalenv lp) memory._sPoolListHeadL = Some b_hl ->
    Genv.find_symbol (globalenv lp) memory._sPoolListHeadR = Some b_hr ->
    LS70RomStateInv (globalenv lp) sb m_init m (Vptr b_cmd o_cmd) ->
    Mem.load Mptr m (lsb_stack_top sb) 0 = Some (Vptr (lsb_stack sb) (Ptrofs.repr (4 * sp))) ->
    Mem.load Mptr m (lsb_stack_base sb) 0 = Some (ls70_base_val (lsb_stack sb) (Some sp)) ->
    ls70_frames_match (globalenv lp) m_init m (lsb_stack sb) (LSF_Exec ret pb :: r) sp (Some sp) ->
    2 <= sp <= 32 ->
    (forall b ox, ret = Vptr b ox -> exists k p, Mem.perm m b (Ptrofs.unsigned ox) k p) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal level_script.f_level_cmd_exit) nil t m' vres ->
    t = E0 /\ Mem.unchanged_on (fun b _ => ~ (In b [b_mps; b_fs; b_hl; b_hr] \/ In b (lsb_stack sb :: ls70_priv9_blocks sb))) m m' /\
    Mem.nextblock m' = Mem.nextblock m /\
    exists addr', Mem.load Mptr m' (lsb_curcmd sb) 0 = Some addr' /\ LS70RomStateInv (globalenv lp) sb m_init m' addr'.
Proof.
  intros lp sb m_init m b_cmd o_cmd ret pb r sp b_mps b_fs b_hl b_hr t m' vres H70 Hsb Smps Sfs Shl Shr Hinv Htop Hbase Hfm Hsp Hrlive Hfc.
  destruct j70_static_audits as ((_ & _ & _ & _ & Hmp_disj) & _ & _ & _ & _ & _ & _ & _ & Dmp & _ & Emp & _).
  apply Pos.eqb_eq in Emp; destruct (ls70_LO_mem lp H70) as [LOm _]; destruct (linkorder_resolves_funct _ _ _ _ (ls70_LO_mem lp H70) Dmp) as (b_mp & Hsmp & Hfmp).
  destruct Hfm as (Hsp2 & _ & Hvp_ret & Hld_ret & Hld_pb & Hfm_r).
  pose proof (proj1 Hsb) as Scc; pose proof (proj1 (proj2 (proj2 (proj2 (proj2 Hsb))))) as Sst; pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hsb)))))) as Ssb.
  unfold level_script.f_level_cmd_exit in Hfc; j70_inv_ls Hfc.
  lazymatch goal with H : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) _) _ _ _ _ |- _ =>
    eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hx; inv Hx; reflexivity]; destruct H as (t1 & t_rest & le1 & m1 & Hcall & Hrest & ->) end.
  inv Hcall; lazymatch goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ => rewrite Emp in Hef; eapply ls_eval_global_funct_eq in Hef; [| exact Hsmp | do 3 eexists; reflexivity]; subst end;
  lazymatch goal with Hff : Genv.find_funct _ _ = Some _ |- _ => rewrite Hfmp in Hff; inv Hff end;
  lazymatch goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end.
  lazymatch goal with Hmp : eval_funcall _ _ _ (Internal memory.f_main_pool_pop_state) nil _ _ _ |- _ =>
    destruct (op_full70_main_pool_pop_state_writes_only lp b_mps b_fs b_hl b_hr m t1 m1 _ H70 Smps Sfs Shl Shr Hmp) as (-> & Hu1 & Enb1 & Hpm1 & Hnb1) end.
  (* Prove `m1` preserves `LS70RomStateInv` & stack slots! *)
  assert (Hdis_mp : forall b, In b (lsb_stack sb :: ls70_priv9_blocks sb) -> b <> b_mps /\ b <> b_fs /\ b <> b_hl /\ b <> b_hr).
  { assert (Hd1 : forall id b, In id (level_script._sStack :: ls70_priv9_ids) -> Genv.find_symbol (globalenv lp) id = Some b -> b <> b_mps /\ b <> b_fs /\ b <> b_hl /\ b <> b_hr).
    { intros id b Hi Hs; assert (Hni : forall idw bw, In idw j70_mp_pop_writes -> Genv.find_symbol (globalenv lp) idw = Some bw -> b <> bw).
      { intros idw bw Hw Sw; pose proof (proj1 (forallb_forall _ _) Hmp_disj idw Hw) as Hq; apply negb_true_iff in Hq;
        assert (Hne : id <> idw) by (intro E; subst; unfold h70_in in Hq; assert (Hex : existsb (Pos.eqb idw) (level_script._sStack :: ls70_priv9_ids ++ ls70_linked_rom_script_ids) = true) by (apply existsb_exists; exists idw; split; [destruct Hi as [-> | Hi']; [left; reflexivity | right; apply in_or_app; left; exact Hi'] | exact (Pos.eqb_refl idw)]); rewrite Hex in Hq; discriminate Hq);
        eapply Genv.global_addresses_distinct; [exact Hne | exact Hs | exact Sw]. }
      repeat split; [eapply Hni; [left; reflexivity | exact Smps] | eapply Hni; [right; left; reflexivity | exact Sfs] | eapply Hni; [right; right; left; reflexivity | exact Shl] | eapply Hni; [right; right; right; left; reflexivity | exact Shr]]. }
    destruct Hsb as (Scc' & Sss' & Srg' & Ssk' & Sst' & Ssb' & Sd1' & Sd2' & Ssa' & Slp' & _); intros b Hb; cbn [ls70_priv9_blocks In] in Hb;
    destruct Hb as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]]];
      first [eapply Hd1; [| exact Ssk'] | eapply Hd1; [| exact Scc'] | eapply Hd1; [| exact Sss'] | eapply Hd1; [| exact Srg'] | eapply Hd1; [| exact Sst'] | eapply Hd1; [| exact Ssb'] | eapply Hd1; [| exact Sd1'] | eapply Hd1; [| exact Sd2'] | eapply Hd1; [| exact Ssa'] | eapply Hd1; [| exact Slp']]; unfold ls70_priv9_ids; cbn [In]; tauto. }
  assert (Hdis_rom : forall id gv b_scr, In (id, gv) ls70_linked_rom_scripts -> Genv.find_symbol (globalenv lp) id = Some b_scr -> b_scr <> b_mps /\ b_scr <> b_fs /\ b_scr <> b_hl /\ b_scr <> b_hr).
  { intros id gv b_scr Hi Hs; assert (Hni : forall idw bw, In idw j70_mp_pop_writes -> Genv.find_symbol (globalenv lp) idw = Some bw -> b_scr <> bw).
    { intros idw bw Hw Sw; pose proof (proj1 (forallb_forall _ _) Hmp_disj idw Hw) as Hq; apply negb_true_iff in Hq;
      assert (Hne : id <> idw) by (intro E; subst; unfold h70_in in Hq; assert (Hex : existsb (Pos.eqb idw) (level_script._sStack :: ls70_priv9_ids ++ ls70_linked_rom_script_ids) = true) by (apply existsb_exists; exists idw; split; [right; apply in_or_app; right; exact (in_map fst ls70_linked_rom_scripts (idw, gv) Hi) | exact (Pos.eqb_refl idw)]); rewrite Hex in Hq; discriminate Hq);
      eapply Genv.global_addresses_distinct; [exact Hne | exact Hs | exact Sw]. }
    repeat split; [eapply Hni; [left; reflexivity | exact Smps] | eapply Hni; [right; left; reflexivity | exact Sfs] | eapply Hni; [right; right; left; reflexivity | exact Shl] | eapply Hni; [right; right; right; left; reflexivity | exact Shr]]. }
  assert (Hld1 : forall ch b o v, In b (lsb_stack sb :: ls70_priv9_blocks sb) -> Mem.load ch m b o = Some v -> Mem.load ch m1 b o = Some v)
    by (intros ch b o v Hin Hl; eapply Mem.load_unchanged_on; [exact Hu1 | intros i _; exact (Hdis_mp b Hin) | exact Hl]).
  assert (Hvp1 : forall v, ls70_valid_script_ptr (globalenv lp) m_init m v -> ls70_valid_script_ptr (globalenv lp) m_init m1 v)
    by (intros v [(id & gv & b & o & cmds & c & Hi & Hs & Hff & Ev & Hur & Hdec & Hco) | (b & o & Ev & Hff & Hno)];
        [left; exists id, gv, b, o, cmds, c; refine (conj Hi (conj Hs (conj Hff (conj Ev (conj (Mem.unchanged_on_trans _ _ _ _ Hur (Mem.unchanged_on_implies _ (fun bx _ => bx = b) _ _ Hu1 (fun b0 _ E _ => eq_ind_r (fun z => z <> b_mps /\ z <> b_fs /\ z <> b_hl /\ z <> b_hr) (Hdis_rom id gv b Hi Hs) E))) (conj Hdec Hco))))))
        | right; exists b, o; exact (conj Ev (conj Hff (fun k p hp => Hno k p (Hpm1 b (Ptrofs.unsigned o) k p hp))))]).
  (* Step `sStackTop = sStackBase; sStackBase = *(--sStackTop); sCurrentCmd = *(--sStackTop);` *)
  assert (H4x : forall z, match z with 0 => 0 | Z.pos y' => Z.pos y'~0~0 | Z.neg y' => Z.neg y'~0~0 end = 4 * z) by (destruct z; reflexivity).
  assert (Hbase1 : Mem.load Mptr m1 (lsb_stack_base sb) 0 = Some (Vptr (lsb_stack sb) (Ptrofs.repr (4 * sp)))) by (exact (Hld1 Mptr (lsb_stack_base sb) 0 _ ltac:(cbn [ls70_priv9_blocks In]; tauto) Hbase)).
  assert (Hrld1 : Mem.load Mptr m1 (lsb_stack sb) (4 * (sp - 2)) = Some ret) by (exact (Hld1 Mptr (lsb_stack sb) (4 * (sp - 2)) _ (or_introl eq_refl) Hld_ret)).
  assert (Hpld1 : Mem.load Mptr m1 (lsb_stack sb) (4 * (sp - 1)) = Some (ls70_base_val (lsb_stack sb) pb)) by (exact (Hld1 Mptr (lsb_stack sb) (4 * (sp - 1)) _ (or_introl eq_refl) Hld_pb)).
  assert (Hinv1 : LS70RomStateInv (globalenv lp) sb m_init m1 (Vptr b_cmd o_cmd)).
  { destruct Hinv as (Hvp0 & [st0 Hst0] & [rg0 Hrg0] & [d1 [d2 [Hd1 Hd2]]] & [sa [Hsa Rsa]] & [lp0 Hlp0] & _ & Hpr0 & Hvsk0 & Hna0 & Hrom0).
    unfold LS70RomStateInv; repeat match goal with |- _ /\ _ => split end;
      [ exact (Hvp1 _ Hvp0)
      | exists st0; exact (Hld1 Mint16signed (lsb_status sb) 0 _ ltac:(cbn [ls70_priv9_blocks In]; tauto) Hst0)
      | exists rg0; exact (Hld1 Mint32 (lsb_reg sb) 0 _ ltac:(cbn [ls70_priv9_blocks In]; tauto) Hrg0)
      | exists d1, d2; exact (conj (Hld1 Mint16unsigned (lsb_delay1 sb) 0 _ ltac:(cbn [ls70_priv9_blocks In]; tauto) Hd1) (Hld1 Mint16unsigned (lsb_delay2 sb) 0 _ ltac:(cbn [ls70_priv9_blocks In]; tauto) Hd2))
      | exists sa; exact (conj (Hld1 Mint16signed (lsb_scur_area sb) 0 _ ltac:(cbn [ls70_priv9_blocks In]; tauto) Hsa) Rsa)
      | exists lp0; exact (Hld1 Mptr (lsb_lvl_pool sb) 0 _ ltac:(cbn [ls70_priv9_blocks In]; tauto) Hlp0)
      | exists (LSF_Exec ret pb :: r), sp, (Some sp); repeat split; try lia;
        [ exact (Hld1 Mptr (lsb_stack_top sb) 0 _ ltac:(cbn [ls70_priv9_blocks In]; tauto) Htop)
        | exact Hbase1 | exact (Hvp1 _ Hvp_ret) | exact Hrld1 | exact Hpld1
        | clear - Hfm_r Hld1 Hvp1; revert Hfm_r; generalize (sp - 2) as sp0; generalize pb as ob0;
          induction r as [| [ret0 pb0 | ret0 | ret0 cnt0] rr IH]; intros ob0 sp0 H; cbn [ls70_frames_match] in H |- *; [exact H
          | destruct H as (A & B & C & D & E & F); exact (conj A (conj B (conj (Hvp1 _ C) (conj (Hld1 _ _ _ _ (or_introl eq_refl) D) (conj (Hld1 _ _ _ _ (or_introl eq_refl) E) (IH _ _ F))))))
          | destruct H as (A & B & C & D); exact (conj A (conj (Hvp1 _ B) (conj (Hld1 _ _ _ _ (or_introl eq_refl) C) (IH _ _ D))))
          | destruct H as (A & B & C & D & E); exact (conj A (conj (Hvp1 _ B) (conj (Hld1 _ _ _ _ (or_introl eq_refl) C) (conj (Hld1 _ _ _ _ (or_introl eq_refl) D) (IH _ _ E))))) ] ]
      | intros b0 Hb0; destruct (Hpr0 b0 Hb0) as (Hv0 & Hm0 & Hva0); split; [unfold Mem.valid_block; rewrite Enb1; exact Hv0 | exact (conj (Hnb1 b0 Hm0) Hva0)]
      | unfold Mem.valid_block; rewrite Enb1; exact Hvsk0 | exact Hna0
      | intros id gv b_scr Hi Hs; eapply Mem.unchanged_on_trans; [exact (Hrom0 id gv b_scr Hi Hs) | exact (Mem.unchanged_on_implies _ _ _ _ Hu1 (fun b0 _ E _ => eq_ind_r (fun z => z <> b_mps /\ z <> b_fs /\ z <> b_hl /\ z <> b_hr) (Hdis_rom id gv b_scr Hi Hs) E))] ]. }
  (* Step `sStackTop = sStackBase; sStackBase = (u32* )*(--sStackTop); sCurrentCmd = (LevelCommand* )*(--sStackTop);` *)
  assert (Hsb_full : LS70ScriptBlocksMatch (globalenv lp) sb) by exact Hsb.
  Local Ltac j70_all_norm := intros ? ? ? ? Hx; eapply ls70f_exec_always_norm in Hx; [exact Hx | reflexivity].
  eapply ls_exec_seq_norm in Hrest; [| j70_all_norm].
  destruct Hrest as (? & ? & ? & m2 & Hs_tb & Hrest & ->).
  eapply ls_exec_seq_norm in Hs_tb; [| intros ? ? ? ? Hx; inv Hx; reflexivity]; destruct Hs_tb as (? & ? & ? & ? & Hs_7 & Ha_tb & ->).
  apply ls_exec_Sset_inv in Hs_7 as (? & He7 & -> & -> & -> & _); eapply ls_eval_global_load in He7; [| exact Ssb | reflexivity]; rewrite Hbase1 in He7; inv He7.
  eapply ls_exec_global_assign in Ha_tb; [| exact Sst | reflexivity]; destruct Ha_tb as (? & ? & He_tb & Hc_tb & Hst_tb & -> & -> & _).
  apply ls_eval_temp_eq in He_tb; cl_ptree_lookup; inv He_tb; unfold sem_cast, classify_cast in Hc_tb; change Archi.ptr64 with false in Hc_tb; cbn in Hc_tb; inv Hc_tb.
  (* Pop 1: `sStackTop = sStackTop - 1; sStackBase = (u32* )*sStackTop;` *)
  eapply ls_exec_seq_norm in Hrest; [| j70_all_norm].
  destruct Hrest as (? & ? & ? & m4 & Hpop1 & Hpop2 & ->).
  Local Ltac j70_pop_word Hpop Sst_ Htop_cur sp_val Hsb_ H4x_ :=
    eapply ls_exec_seq_norm in Hpop; [| j70_all_norm]; destruct Hpop as (? & ? & ? & ? & Hdec & Hrd & ->);
    eapply ls_exec_seq_norm in Hdec; [| j70_all_norm]; destruct Hdec as (? & ? & ? & ? & Hs_d & Ha_d & ->);
    eapply ls_exec_seq_norm in Hs_d; [| j70_all_norm]; destruct Hs_d as (? & ? & ? & ? & Hs_g & Hs_s & ->);
    apply ls_exec_Sset_inv in Hs_g as (? & Heg & -> & -> & -> & _); eapply ls_eval_global_load in Heg; [| exact Sst_ | reflexivity]; rewrite Htop_cur in Heg; inv Heg;
    apply ls_exec_Sset_inv in Hs_s as (? & Hes & -> & -> & -> & _); inv Hes; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    match goal with Hb : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv Hb; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; cl_ptree_lookup; inv Ht end;
    match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in Hc; subst end;
    lazymatch goal with Ho : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Ho; rewrite ?H4x_ in Ho; rewrite (ls70g_ptr_u32_ofs _ _ sp_val 1 _ Osub ltac:(right; repeat split; lia)) in Ho; inv Ho end;
    match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast in Hc; change Archi.ptr64 with false in Hc; cbn in Hc; inv Hc end;
    eapply ls_exec_global_assign in Ha_d; [| exact Sst_ | reflexivity]; destruct Ha_d as (? & ? & He_d & Hc_d & Hst_d & -> & -> & _);
    apply ls_eval_temp_eq in He_d; cl_ptree_lookup; inv He_d; unfold sem_cast, classify_cast in Hc_d; change Archi.ptr64 with false in Hc_d; cbn in Hc_d; inv Hc_d;
    eapply ls_exec_seq_norm in Hrd; [| j70_all_norm]; destruct Hrd as (? & ? & ? & ? & Hs_r & Ha_r & ->);
    apply ls_exec_Sset_inv in Hs_r as (? & Her & -> & -> & -> & _); inv Her; match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; cl_ptree_lookup; inv Ht end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
      inv Hd; lazymatch goal with Ha : access_mode _ = _ |- _ => cbn [tuint access_mode] in Ha; inv Ha end;
      match goal with Hl : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in Hl; rewrite ?H4x_ in Hl end end.
  assert (Htop2 : Mem.load Mptr m2 (lsb_stack_top sb) 0 = Some (Vptr (lsb_stack sb) (Ptrofs.repr (4 * sp)))) by exact (Mem.load_store_same _ _ _ _ _ _ Hst_tb).
  eapply ls_exec_seq_norm in Hpop1; [| j70_all_norm].
  destruct Hpop1 as (? & ? & ? & ? & Hdec1 & Hrd1 & ->).
  eapply ls_exec_seq_norm in Hdec1; [| j70_all_norm].
  destruct Hdec1 as (? & ? & ? & ? & Hs_d1 & Ha_d1 & ->).
  eapply ls_exec_seq_norm in Hs_d1; [| j70_all_norm].
  destruct Hs_d1 as (? & ? & ? & ? & Hs_g1 & Hs_s1 & ->).
  apply ls_exec_Sset_inv in Hs_g1 as (? & Heg1 & -> & -> & -> & _).
  eapply ls_eval_global_load in Heg1; [| exact Sst | reflexivity].
  rewrite Htop2 in Heg1; inv Heg1.
  apply ls_exec_Sset_inv in Hs_s1 as (? & Hes1 & -> & -> & -> & _).
  inv Hes1; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv Hb; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; cl_ptree_lookup; inv Ht end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in Hc; subst end.
  lazymatch goal with Ho : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Ho; rewrite ?H4x in Ho; rewrite (ls70g_ptr_u32_ofs _ _ sp 1 _ Osub ltac:(right; repeat split; lia)) in Ho; inv Ho end.
  match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast in Hc; change Archi.ptr64 with false in Hc; cbn in Hc; inv Hc end.
  eapply ls_exec_global_assign in Ha_d1; [| exact Sst | reflexivity].
  destruct Ha_d1 as (? & ? & He_d1 & Hc_d1 & Hst_t1 & -> & -> & _).
  apply ls_eval_temp_eq in He_d1; cl_ptree_lookup; inv He_d1.
  unfold sem_cast, classify_cast in Hc_d1; change Archi.ptr64 with false in Hc_d1; cbn in Hc_d1; inv Hc_d1.
  eapply ls_exec_seq_norm in Hrd1; [| j70_all_norm].
  destruct Hrd1 as (? & ? & ? & ? & Hs_r1 & Ha_b2 & ->).
  apply ls_exec_Sset_inv in Hs_r1 as (? & Her1 & -> & -> & -> & _).
  inv Her1; match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; cl_ptree_lookup; inv Ht end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    inv Hd; lazymatch goal with Ha : access_mode _ = _ |- _ => cbn [tuint access_mode] in Ha; inv Ha end;
    match goal with Hl : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in Hl; rewrite ?H4x in Hl end end.
  assert (Hpb1 : Mem.load Mptr m2 (lsb_stack sb) (4 * (sp - 1)) = Some (ls70_base_val (lsb_stack sb) pb))
    by (eapply ls70g_load_store_ne; [exact Hst_tb | eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact Hpld1]).
  assert (Hpb2 : Mem.load Mptr m2 (lsb_stack sb) (4 * (sp - 1)) = Some (ls70_base_val (lsb_stack sb) pb)) by exact Hpb1.
  (* Pop 2: sStackTop -= 1; sCurrentCmd = (LevelCommand ptr) *sStackTop; *)
  eapply ls_exec_global_assign in Ha_b2; [| exact Ssb | reflexivity]; destruct Ha_b2 as (? & ? & He_b2 & Hc_b2 & Hst_b2 & -> & -> & _).
  match goal with Hld : Mem.load Mint32 _ (lsb_stack sb) _ = Some _ |- _ =>
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_t1) in Hld; [| left; symmetry; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto]];
    rewrite Ptrofs.unsigned_repr in Hld by (change Ptrofs.max_unsigned with 4294967295; lia);
    change Mptr with Mint32 in Hpb1; rewrite Hpb1 in Hld; inv Hld end.
  assert (Htop4 : Mem.load Mptr m4 (lsb_stack_top sb) 0 = Some (Vptr (lsb_stack sb) (Ptrofs.repr (4 * (sp - 1)))))
    by (eapply ls70g_load_store_ne; [exact Hst_b2 | eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact (Mem.load_store_same _ _ _ _ _ _ Hst_t1)]).
  inv He_b2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; cl_ptree_lookup; inv Ht end.
  match goal with Hs : sem_cast (ls70_base_val _ _) _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hc_b2, Hs;
    assert (Hpb_val : match Hst_b2 with _ => True end) by exact I; clear Hpb_val;
    lazymatch type of Hst_b2 with Mem.store _ _ _ _ ?dst = _ =>
      assert (Hx_pb : dst = ls70_base_val (lsb_stack sb) pb) by
        (destruct pb; unfold sem_cast, classify_cast in Hc_b2, Hs; change Archi.ptr64 with false in Hc_b2, Hs; cbn in Hc_b2, Hs; inv Hs; inv Hc_b2; reflexivity);
      rewrite Hx_pb in Hst_b2 end end.
  j70_pop_word Hpop2 Sst Htop4 (sp - 1) Hsb H4x; rename Hst_d into Hst_t2; rename Ha_r into Ha_cc.
  match goal with Hld : Mem.load Mint32 _ (lsb_stack sb) _ = Some _ |- _ =>
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_t2) in Hld; [| left; symmetry; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto]];
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_b2) in Hld; [| left; symmetry; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto]];
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_t1) in Hld; [| left; symmetry; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto]];
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_tb) in Hld; [| left; symmetry; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto]];
    replace (sp - 1 - 1) with (sp - 2) in Hld by lia;
    rewrite Ptrofs.unsigned_repr in Hld by (change Ptrofs.max_unsigned with 4294967295; lia);
    change Mptr with Mint32 in Hrld1; rewrite Hrld1 in Hld; symmetry in Hld; inv Hld end.
  eapply ls_exec_global_assign in Ha_cc; [| exact Scc | reflexivity]; destruct Ha_cc as (? & ? & He_cc & Hc_cc & Hst_cc & -> & -> & _).
  inv He_cc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ls_eval_temp_eq in Ht; cl_ptree_lookup; inv Ht end.
  lazymatch goal with Hs : sem_cast ?v0 (typeof (Etempvar level_script._t'3 tuint)) (tptr _) _ = Some _ |- _ =>
    cbn [typeof] in Hc_cc, Hs;
    lazymatch type of Hst_cc with Mem.store _ _ _ _ ?dst = _ =>
      assert (Ev_ret : dst = v0) by
        (pose proof Hvp_ret as Hvr0;
         destruct Hvr0 as [(? & ? & ? & ? & ? & ? & _ & _ & _ & Eret & _) | (? & ? & Eret & _)];
         rewrite Eret in Hs; unfold sem_cast, classify_cast in Hc_cc, Hs; change Archi.ptr64 with false in Hc_cc, Hs; cbn in Hc_cc, Hs; inv Hs; inv Hc_cc; reflexivity);
      rewrite Ev_ret in Hst_cc end end.
  (* Rebuild `LS70RomStateInv` through the 5 private-global stores *)
  rename v1 into ret.
  assert (Hrlive1 : forall b ox, ret = Vptr b ox -> exists k p, Mem.perm m1 b (Ptrofs.unsigned ox) k p).
  { intros b ox Er; destruct (Hrlive b ox Er) as (k & p & Hp); subst ret;
    destruct Hvp_ret as [(id0 & gv0 & b0 & o0 & _ & _ & Hi0 & Hs0 & _ & Ev0 & _) | (b0 & o0 & Ev0 & _ & Hno0)];
    [exists k, p; eapply Mem.perm_unchanged_on; [exact Hu1 | replace b with b0 by congruence; exact (Hdis_rom id0 gv0 b0 Hi0 Hs0) | exact Hp]
    | exfalso; apply (Hno0 k p); replace b0 with b by congruence; replace o0 with ox by congruence; exact Hp]. }
  pose proof (ls70g_valid_ptr_noblk _ _ _ _ _ Hsb (Hvp1 _ Hvp_ret) Hrlive1) as Hrnb.
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hinv1))))))) as (Hpr1 & Hvsk1 & _ & Hrom1).
  assert (Hpb_nb : forall b0, In b0 (ls70_priv9_blocks sb) -> spec_val_no_blk b0 (ls70_base_val (lsb_stack sb) pb))
    by (intros b0 Hb0; destruct pb; [exact (ls70g_priv9_val_stack _ _ _ Hsb b0 Hb0) | exact I]).
  destruct (ls70g_priv_step _ _ _ _ _ _ _ _ _ Hsb (or_intror (or_introl eq_refl)) Hst_tb (fun b0 Hb0 => conj (proj1 (Hpr1 b0 Hb0)) (conj (proj1 (proj2 (Hpr1 b0 Hb0))) (ls70g_priv9_val_stack _ _ _ Hsb b0 Hb0))) Hvsk1 Hrom1) as (Hu_tb & Enb_tb & Hpr_tb & Hvsk_tb & Hrom_tb & Hvp_tb).
  destruct (ls70g_priv_step _ _ _ _ _ _ _ _ _ Hsb (or_intror (or_introl eq_refl)) Hst_t1 (fun b0 Hb0 => conj (proj1 (Hpr_tb b0 Hb0)) (conj (proj2 (Hpr_tb b0 Hb0)) (ls70g_priv9_val_stack _ _ _ Hsb b0 Hb0))) Hvsk_tb Hrom_tb) as (Hu_t1 & Enb_t1 & Hpr_t1 & Hvsk_t1 & Hrom_t1 & Hvp_t1).
  destruct (ls70e_store_rom_core _ _ _ _ _ _ (lsb_stack_base sb) _ _ Hsb ltac:(cbn [ls70_priv9_blocks In]; tauto) Hst_b2 (fun b0 Hb0 => conj (proj1 (Hpr_t1 b0 Hb0)) (conj (proj2 (Hpr_t1 b0 Hb0)) (Hpb_nb b0 Hb0))) Hvsk_t1 Hrom_t1) as (_ & Enb_b2 & Hu_b2 & Hpr_b2 & Hvsk_b2 & Hrom_b2 & Hvp_b2).
  destruct (ls70g_priv_step _ _ _ _ _ _ _ _ _ Hsb (or_intror (or_introl eq_refl)) Hst_t2 (fun b0 Hb0 => conj (proj1 (Hpr_b2 b0 Hb0)) (conj (proj2 (Hpr_b2 b0 Hb0)) (ls70g_priv9_val_stack _ _ _ Hsb b0 Hb0))) Hvsk_b2 Hrom_b2) as (Hu_t2 & Enb_t2 & Hpr_t2 & Hvsk_t2 & Hrom_t2 & Hvp_t2).
  destruct (ls70g_priv_step _ _ _ _ _ _ _ _ _ Hsb (or_introl eq_refl) Hst_cc (fun b0 Hb0 => conj (proj1 (Hpr_t2 b0 Hb0)) (conj (proj2 (Hpr_t2 b0 Hb0)) (Hrnb b0 (or_intror Hb0)))) Hvsk_t2 Hrom_t2) as (Hu_cc & Enb_cc & Hpr_cc & Hvsk_cc & Hrom_cc & Hvp_cc).
  assert (Htop' : Mem.load Mptr m' (lsb_stack_top sb) 0 = Some (Vptr (lsb_stack sb) (Ptrofs.repr (4 * (sp - 2)))))
    by (replace (sp - 2) with (sp - 1 - 1) by lia; eapply ls70g_load_store_ne; [exact Hst_cc | eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact (Mem.load_store_same _ _ _ _ _ _ Hst_t2)]).
  assert (Hbase' : Mem.load Mptr m' (lsb_stack_base sb) 0 = Some (ls70_base_val (lsb_stack sb) pb))
    by (eapply ls70g_load_store_ne; [exact Hst_cc | symmetry; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | eapply ls70g_load_store_ne; [exact Hst_t2 | symmetry; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_b2) as Hlb; destruct pb; exact Hlb]]).
  assert (Hfm' : ls70_frames_match (globalenv lp) m_init m' (lsb_stack sb) r (sp - 2) pb).
  { eapply ls70e_frames_of_store; [exact Hst_cc | left; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact Hvp_cc |].
    eapply ls70e_frames_of_store; [exact Hst_t2 | left; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact Hvp_t2 |].
    eapply ls70e_frames_of_store; [exact Hst_b2 | left; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact Hvp_b2 |].
    eapply ls70e_frames_of_store; [exact Hst_t1 | left; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact Hvp_t1 |].
    eapply ls70e_frames_of_store; [exact Hst_tb | left; eapply ls70g_sb_distinct; [exact Hsb | cbn; tauto] | exact Hvp_tb |].
    clear - Hfm_r Hld1 Hvp1; revert Hfm_r; generalize (sp - 2) as sp0; generalize pb as ob0;
    induction r as [| [ret0 pb0 | ret0 | ret0 cnt0] rr IH]; intros ob0 sp0 H; cbn [ls70_frames_match] in H |- *; [exact H
    | destruct H as (A & B & C & D & E & F); exact (conj A (conj B (conj (Hvp1 _ C) (conj (Hld1 _ _ _ _ (or_introl eq_refl) D) (conj (Hld1 _ _ _ _ (or_introl eq_refl) E) (IH _ _ F))))))
    | destruct H as (A & B & C & D); exact (conj A (conj (Hvp1 _ B) (conj (Hld1 _ _ _ _ (or_introl eq_refl) C) (IH _ _ D))))
    | destruct H as (A & B & C & D & E); exact (conj A (conj (Hvp1 _ B) (conj (Hld1 _ _ _ _ (or_introl eq_refl) C) (conj (Hld1 _ _ _ _ (or_introl eq_refl) D) (IH _ _ E))))) ]. }
  assert (Hinv' : LS70RomStateInv (globalenv lp) sb m_init m' ret).
  { eapply ls70g_rebuild_rom; [exact Hinv1 | exact (Hvp_cc _ (Hvp_t2 _ (Hvp_b2 _ (Hvp_t1 _ (Hvp_tb _ (Hvp1 _ Hvp_ret)))))) | | exact Htop' | exact Hbase' | exact Hfm' | exact Hrnb | exact Hpr_cc | exact Hvsk_cc | exact Hrom_cc |]; [lia |].
    intros bx ch ox v0 Hbx Hl.
    eapply ls70g_store_priv_keep_6; [exact Hsb | left; reflexivity | exact Hst_cc | exact Hbx |].
    eapply ls70g_store_priv_keep_6; [exact Hsb | right; left; reflexivity | exact Hst_t2 | exact Hbx |].
    eapply ls70g_load_store_ne; [exact Hst_b2 |
      destruct Hsb_full as (_ & Sss & Srg & _ & _ & _ & Sd1 & Sd2 & Ssa & Slp & _);
      cbn [In] in Hbx; repeat (destruct Hbx as [<- | Hbx]; [eapply Genv.global_addresses_distinct; [| exact Ssb | eassumption]; intro E; discriminate E | ]); contradiction |].
    eapply ls70g_store_priv_keep_6; [exact Hsb | right; left; reflexivity | exact Hst_t1 | exact Hbx |].
    eapply ls70g_store_priv_keep_6; [exact Hsb | right; left; reflexivity | exact Hst_tb | exact Hbx | exact Hl]. }
  repeat (rewrite E0_left || rewrite E0_right).
  split; [reflexivity | split; [| split; [congruence | exists ret; split; [rewrite <- (ls70g_valid_ptr_lr _ _ _ _ (Hvp1 _ Hvp_ret)); exact (Mem.load_store_same _ _ _ _ _ _ Hst_cc) | exact Hinv']]]].
  eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu1 | intros bx ox Hn _; cbn [In] in Hn; repeat split; intro; apply Hn; left; subst; tauto] |].
  eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_tb | intros bx ox Hn _; tauto] |].
  eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_t1 | intros bx ox Hn _; tauto] |].
  eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_b2 | intros bx ox Hn _; tauto] |].
  eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_t2 | intros bx ox Hn _; tauto] |].
  eapply Mem.unchanged_on_implies; [exact Hu_cc | intros bx ox Hn _; tauto].
Qed.

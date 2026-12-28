(* OpTopUpdObjSaveSafe8G.v -- 70-TU Indirect-Call Exclusion of 9 Pruned       *)
(* `save_file_*` Callers, Runtime `gCurrSaveFileNum`/`gCurrCourseNum`/        *)
(* `sCapSaveFlags` Preservation, and Save-Safety Composition Modulo Star-3.   *)
(* Zero `Admitted`/`admit`/`Axiom`/`Parameter`, zero restatements, <= 350L.   *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory Memdata Globalenvs Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require mario save_file area object_list_processor interaction
  level_update level_main_scripts math_util sound_init level_script.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec
  OpSaveChainAndFraming OpSaveFileRestA OpSaveFileComplete40 OpFull69ReadOnlyTables
  OpLevelScriptAndInitEval OpStar3CallGraphClosure OpTopFull70Engine
  OpTopROTables70 OpFull70TuCallCollapse OpTopSaveCollapse70A OpTopSaveCollapse70B OpTopSaveCollapse70C
  OpTopSave40All70 OpTopPartitionAndObjsA OpTopUpdObjFull70C OpTopUpdObjWire8
  OpTopUpdObjSaveSafe8 OpTopUpdObjSaveSafe8B OpTopUpdObjSaveSafe8E OpTopUpdObjSaveSafe8F.
Local Open Scope Z_scope.

(* 1. Exact 70-TU Indirect-Call Audit & Runtime Exclusion of 9 Pruned Callers *)
Local Fixpoint sf8g_expr_refs (e : expr) : list ident :=
  match e with Evar i _ => [i] | Eunop _ a _ | Ecast a _ | Ederef a _ | Eaddrof a _ | Efield a _ _ => sf8g_expr_refs a
  | Ebinop _ a b _ => sf8g_expr_refs a ++ sf8g_expr_refs b | _ => [] end.
Local Fixpoint sf8g_stmt_refs (s : statement) : list ident :=
  match s with Sassign a b => sf8g_expr_refs a ++ sf8g_expr_refs b | Sset _ a | Sreturn (Some a) => sf8g_expr_refs a
  | Scall _ a al => sf8g_expr_refs a ++ flat_map sf8g_expr_refs al | Sbuiltin _ _ _ al => flat_map sf8g_expr_refs al
  | Ssequence a b | Sloop a b => sf8g_stmt_refs a ++ sf8g_stmt_refs b
  | Sifthenelse e a b => sf8g_expr_refs e ++ sf8g_stmt_refs a ++ sf8g_stmt_refs b
  | Slabel _ a => sf8g_stmt_refs a | Sswitch e ls => sf8g_expr_refs e ++ sf8g_ls_refs ls | _ => [] end
with sf8g_ls_refs (ls : labeled_statements) : list ident :=
  match ls with LSnil => [] | LScons _ a r => sf8g_stmt_refs a ++ sf8g_ls_refs r end.

Definition sf8g_pruned_7_strict_ids : list ident :=
  filter (fun id0 => negb (Pos.eqb id0 game_init._thread5_game_loop)) sf8e_pruned_8_no_addrof_ids.

(** Exact 70-TU static audit of the 9 pruned `save_file_*` callers:
    - 8/9 (`sf8e_pruned_8_no_escape_ids`: all except `thread5_game_loop`) pass
      `stmt_no_fn_escape` across ALL 70/70 TUs (`jrb_full_70_tus`, incl. `save_file`).
    - 7/9 (`sf8g_pruned_7_strict_ids`: excluding `thread5_game_loop` and
      `lvl_init_from_save_file`) ALSO pass `tu_no_init_addrof` on 70/70 TUs.
    - `game_init._thread5_game_loop` has 0 `Init_addrof` on 70/70 TUs, 0 refs in
      `sf8e_upd_obj_closure` / `save_file_all40_fns`; its sole `stmt_no_fn_escape`
      hit is `main.v` passing it as a thread entry pointer (outside `update_objects`).
    - `level_update._lvl_init_from_save_file` has 0 `stmt_no_fn_escape` hits on
      70/70 TUs and 0 `Init_addrof` on 69/69 non-LMS TUs; its sole `Init_addrof`
      sits in `level_main_scripts._level_main_scripts_entry`, unreferenced by
      `sf8e_upd_obj_closure` or `save_file_all40_fns`. *)
Theorem sf8g_pruned_9_audit_70 :
  (forallb (fun id0 => forallb (fun q => forallb (fun f => stmt_no_fn_escape id0 (fn_body f))
     (prog_internal_fns_ro q)) jrb_full_70_tus) sf8e_pruned_8_no_escape_ids = true) /\
  (forallb (fun id0 => forallb (tu_no_init_addrof id0) jrb_full_70_tus)
     sf8e_pruned_8_no_addrof_ids = true) /\
  (forallb (fun np => forallb (fun pd => match pd with (fid, Gfun (Internal f)) =>
     match PTree.get fid (fst sf8e_upd_obj_closure) with
     | Some _ => stmt_no_fn_escape game_init._thread5_game_loop (fn_body f)
     | None => true end | _ => true end) (prog_defs (snd np))) non_save_69_named = true) /\
  (forallb (tu_no_init_addrof level_update._lvl_init_from_save_file)
     sf8e_non_lms_69_tus = true) /\
  (forallb (fun pd => match snd pd with
     | Gvar v => Pos.eqb (fst pd) level_main_scripts._level_main_scripts_entry ||
                 forallb (init_data_no_addrof level_update._lvl_init_from_save_file) (gvar_init v)
     | _ => true end) (prog_defs level_main_scripts.prog) = true) /\
  (forallb (fun np => forallb (fun pd => match pd with (fid, Gfun (Internal f)) =>
     match PTree.get fid (fst sf8e_upd_obj_closure) with
     | Some _ => negb (existsb (Pos.eqb level_main_scripts._level_main_scripts_entry) (sf8g_stmt_refs (fn_body f)))
     | None => true end | _ => true end) (prog_defs (snd np))) non_save_69_named = true) /\
  (forallb (fun pf => forallb (fun id0 =>
     negb (existsb (Pos.eqb id0) (sf8g_stmt_refs (fn_body (snd pf)))))
     (level_main_scripts._level_main_scripts_entry :: sf8e_pruned_9_ids)) save_file_all40_fns = true).
Proof. repeat split; vm_cast_no_check (eq_refl true). Qed.

Local Lemma sf8g_fn_in_70_no_escape : forall lp id0 b f,
  jrb_linked_full_70 lp ->
  forallb (fun q => forallb (fun fn => stmt_no_fn_escape id0 (fn_body fn)) (prog_internal_fns_ro q)) jrb_full_70_tus = true ->
  Genv.find_funct_ptr (globalenv lp) b = Some (Internal f) ->
  stmt_no_fn_escape id0 (fn_body f) = true /\ stmt_no_ext_builtin (fn_body f) = true.
Proof.
  intros lp id0 b f H70 Hesc Hff.
  destruct (jrb_full70_fn_origin lp b f H70 Hff) as (_ & _ & _ & _ & _ & q & id & Hq & Hfin & _).
  destruct (jrb_full70_fn_ast_guards lp b f H70 Hff) as (Hbi & _ & _).
  assert (Hro : In f (prog_internal_fns_ro q))
    by (unfold prog_internal_fns_ro; apply in_flat_map; exists (id, Gfun (Internal f)); split; [exact Hfin | left; reflexivity]).
  assert (Hq70 : In q jrb_full_70_tus) by (apply in_or_app; left; exact Hq).
  rewrite forallb_forall in Hesc; split; [exact (proj1 (forallb_forall _ _) (Hesc q Hq70) f Hro) | exact Hbi].
Qed.

Local Lemma sf8g_no_escape_preserves_blk :
  forall lp b_save bm b_pool id0 b0,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    forallb (fun q => forallb (fun fn => stmt_no_fn_escape id0 (fn_body fn)) (prog_internal_fns_ro q)) jrb_full_70_tus = true ->
    forall b fd m vargs t m' vres,
      Genv.find_funct_ptr (globalenv lp) b = Some fd ->
      eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
      Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
      Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres.
Proof.
  intros lp b_save bm b_pool id0 b0 H70 Habi Hsym Hall; set (ge := globalenv lp) in *.
  set (P_st := fun e le m s (_ : trace) le' m' out =>
    stmt_no_fn_escape id0 s = true -> stmt_no_ext_builtin s = true ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> env_no_blk b0 e -> tenv_no_blk b0 le ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ tenv_no_blk b0 le' /\
    match out with Out_return (Some (v, _)) => val_no_blk b0 v | _ => True end).
  set (P_fc := fun m fd va (_ : trace) m' vr =>
    (exists bf, Genv.find_funct_ptr ge bf = Some fd) ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) va ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vr).
  assert (Hmut : forall m fd va t m' vr, eval_funcall function_entry2 ge m fd va t m' vr -> P_fc m fd va t m' vr).
  { apply (eval_funcall_ind2 function_entry2 ge P_st P_fc); subst P_st P_fc; cbn beta.
    - intros; repeat split; auto.
    - intros e le m a1 a2 loc ofs bf v2 v m' Hl Hex Hca Ha Hne _ Hvb Hm He Hle; cbn [stmt_no_fn_escape] in Hne; apply andb_prop in Hne as [_ H2];
      destruct (f70_assign_loc_no_blk _ _ _ _ _ _ _ _ _ Hvb Hm (osr_sem_cast_no_blk _ _ _ _ _ _ (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm) _ _ Hex H2) Hca) Ha); repeat split; auto.
    - intros e le m id a v Hex Hne _ Hvb Hm He Hle; cbn [stmt_no_fn_escape] in Hne; pose proof (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm) _ _ Hex Hne) as Hv;
      refine (conj Hvb (conj Hm (conj _ I))); intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hv | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m oid a al ta tr cc vf va f t m' vr _ _ Hal Hff _ _ IH Hne _ Hvb Hm He Hle;
      assert (Hal_no : exprlist_no_var id0 al = true) by (destruct a; cbn [stmt_no_fn_escape] in Hne; try exact Hne; apply andb_prop in Hne as [_ H2]; exact H2);
      assert (Hfp : exists bf, Genv.find_funct_ptr ge bf = Some f) by (unfold Genv.find_funct in Hff; destruct vf; try discriminate Hff; destruct (Ptrofs.eq_dec _ Ptrofs.zero); [eexists; exact Hff | discriminate Hff]);
      destruct (IH Hfp Hvb Hm (f70_eval_exprlist_no_blk _ _ _ _ _ _ _ _ _ Hsym He Hle Hm Hal Hal_no)) as (Hv' & Hm' & Hvr);
      refine (conj Hv' (conj Hm' (conj _ I))); destruct oid as [oid|]; cbn [set_opttemp]; [| exact Hle];
      intros k v0 Eg; destruct (peq k oid) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m oid ef al ta va t m' vr Hal Hec Hne Hbi Hvb Hm He Hle; cbn [stmt_no_fn_escape stmt_no_ext_builtin] in Hne, Hbi;
      destruct (spec_abi_extcall_preserves_any_noblk_unch ge b_save bm b_pool b0 ef va m t vr m' Habi ltac:(destruct ef; try exact I; discriminate Hbi) Hec Hvb Hm (f70_eval_exprlist_no_blk _ _ _ _ _ _ _ _ _ Hsym He Hle Hm Hal Hne)) as (Hv' & Hm' & Hvr & _);
      refine (conj Hv' (conj Hm' (conj _ I))); destruct oid as [oid|]; cbn [set_opttemp]; [| exact Hle];
      intros k v0 Eg; destruct (peq k oid) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m s1 s2 t1 l1 m1 t2 l2 m2 out _ IH1 _ IH2 Hne Hbi Hvb Hm He Hle; cbn [stmt_no_fn_escape stmt_no_ext_builtin] in Hne, Hbi; apply andb_prop in Hne as [H1 H2]; apply andb_prop in Hbi as [B1 B2]; destruct (IH1 H1 B1 Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _); exact (IH2 H2 B2 Hv1 Hm1 He Hle1).
    - intros e le m s1 s2 t1 l1 m1 out _ IH _ Hne Hbi Hvb Hm He Hle; cbn [stmt_no_fn_escape stmt_no_ext_builtin] in Hne, Hbi; exact (IH (proj1 (andb_prop _ _ Hne)) (proj1 (andb_prop _ _ Hbi)) Hvb Hm He Hle).
    - intros e le m a s1 s2 v1 b t l1 m1 out _ _ _ IH Hne Hbi Hvb Hm He Hle; cbn [stmt_no_fn_escape stmt_no_ext_builtin] in Hne, Hbi; apply andb_prop in Hne as [H12 H3]; apply andb_prop in H12 as [_ H2]; apply andb_prop in Hbi as [B1 B2]; destruct b; [exact (IH H2 B1 Hvb Hm He Hle) | exact (IH H3 B2 Hvb Hm He Hle)].
    - intros; repeat split; auto.
    - intros e le m a v Hex Hne _ Hvb Hm He Hle; cbn [stmt_no_fn_escape] in Hne; repeat split; try assumption; exact (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm) _ _ Hex Hne).
    - intros; repeat split; auto.
    - intros; repeat split; auto.
    - intros e le m s1 s2 t l1 m1 o1 out _ IH Hst Hne Hbi Hvb Hm He Hle; cbn [stmt_no_fn_escape stmt_no_ext_builtin] in Hne, Hbi; destruct (IH (proj1 (andb_prop _ _ Hne)) (proj1 (andb_prop _ _ Hbi)) Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Ho1); repeat split; try assumption; inv Hst; exact Ho1.
    - intros e le m s1 s2 t1 l1 m1 o1 t2 l2 m2 o2 out _ IH1 _ _ IH2 Hst Hne Hbi Hvb Hm He Hle; cbn [stmt_no_fn_escape stmt_no_ext_builtin] in Hne, Hbi; apply andb_prop in Hne as [H1 H2]; apply andb_prop in Hbi as [B1 B2]; destruct (IH1 H1 B1 Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _); destruct (IH2 H2 B2 Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & Ho2); repeat split; try assumption; inv Hst; exact Ho2.
    - intros e le m s1 s2 t1 l1 m1 o1 t2 l2 m2 t3 l3 m3 out _ IH1 _ _ IH2 _ IH3 Hne Hbi Hvb Hm He Hle; cbn [stmt_no_fn_escape stmt_no_ext_builtin] in Hne, Hbi; apply andb_prop in Hne as [H1 H2]; apply andb_prop in Hbi as [B1 B2]; destruct (IH1 H1 B1 Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _); destruct (IH2 H2 B2 Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & _); apply IH3; [cbn [stmt_no_fn_escape]; rewrite H1, H2; reflexivity | cbn [stmt_no_ext_builtin]; rewrite B1, B2; reflexivity | exact Hv2 | exact Hm2 | exact He | exact Hle2].
    - intros e le m a t v n sl l1 m1 out _ _ _ IH Hne Hbi Hvb Hm He Hle; cbn [stmt_no_fn_escape stmt_no_ext_builtin] in Hne, Hbi; apply andb_prop in Hne as [_ Hsl]; destruct (IH (s70_no_fn_escape_select_switch _ n sl Hsl) (s70_no_ext_builtin_select_switch n sl Hbi) Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Ho1); repeat split; try assumption; destruct out; cbn; exact Ho1.
    - intros m f va t e l1 l2 m1 m2 out vr m3 Hfe _ IH Horv Hfr [bf Hff] Hvb Hm Hfa.
      destruct (sf8g_fn_in_70_no_escape lp id0 bf f H70 Hall Hff) as [Hne Hbi].
      inv Hfe; lazymatch goal with Hal : alloc_variables _ empty_env m (fn_vars f) e m1, Hbp : bind_parameter_temps _ _ _ = Some l1 |- _ =>
        destruct (f70_alloc_vars_no_blk ge b0 empty_env m (fn_vars f) e m1 Hvb Hm (fun _ _ _ Eg => ltac:(unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate)) Hal) as (Hv1 & Hm1 & He1);
        destruct (IH Hne Hbi Hv1 Hm1 He1 (f70_bind_params_no_blk b0 _ _ _ _ (f70_create_undef_no_blk b0 (fn_temps f)) Hfa Hbp)) as (Hv2 & Hm2 & _ & Ho2);
        assert (Hbl : forall b lo hi, In (b, lo, hi) (blocks_of_env ge e) -> b <> b0) by (intros b lo hi Hinb; apply in_map_iff in Hinb as ([id [b1 ty1]] & E0 & HinE); inv E0; exact (He1 _ _ _ (PTree.elements_complete _ _ _ HinE)));
        destruct (f70_free_list_no_blk b0 _ m2 m3 Hv2 Hm2 Hbl Hfr) as [Hv3 Hm3];
        refine (conj Hv3 (conj Hm3 _)); destruct out as [| | | [[v0 ty0]|]]; cbn in Horv; try contradiction;
        [destruct (fn_return f); cbn in Horv; try contradiction; subst vr; exact I | destruct Horv as [_ Hcast]; eapply osr_sem_cast_no_blk; [exact Ho2 | exact Hcast] | destruct (fn_return f); cbn in Horv; try contradiction; subst vr; exact I] end.
    - intros m ef ta tr cc va t vr m' Hec [bf Hff] Hvb Hm Hfa;
      destruct (spec_abi_extcall_preserves_any_noblk_unch ge b_save bm b_pool b0 ef va m t vr m' Habi (jrb_full70_ext_ef_in_whitelist lp bf ef ta tr cc H70 Hff) Hec Hvb Hm Hfa) as (Hv' & Hm' & Hvr & _); exact (conj Hv' (conj Hm' Hvr)). }
  intros b fd m va t m' vr Hff Hfc Hvb Hm Hfa; exact (Hmut _ _ _ _ _ _ Hfc (ex_intro _ b Hff) Hvb Hm Hfa).
Qed.

(** Runtime exclusion for ALL 7/9 pruned `save_file_*` callers with 0 `Init_addrof`
    and 0 `stmt_no_fn_escape` violations across all 70 TUs (`sf8g_pruned_7_strict_ids`):
    `init_mem` carries no pointer to `b0`, every 70-TU `eval_funcall` preserves
    `mem_no_blk_ptr b0`, and NO `Scall` (direct OR indirect!) inside any non-direct-caller
    can ever target `Vptr b0 Ptrofs.zero`. (`thread5_game_loop` escapes only in `main.v`
    to `osCreateThread`, and `lvl_init_from_save_file` only in `level_main_scripts`.) *)
Theorem sf8g_pruned_7_runtime_excluded_70 :
  forall lp b_save bm b_pool m_init id0 b0,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    In id0 sf8g_pruned_7_strict_ids ->
    Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    Genv.init_mem (program_of_program lp) = Some m_init ->
    (Mem.valid_block m_init b0 /\ mem_no_blk_ptr b0 m_init) /\
    (forall b fd m va t m' vr, Genv.find_funct_ptr (globalenv lp) b = Some fd ->
       eval_funcall function_entry2 (globalenv lp) m fd va t m' vr ->
       Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) va ->
       Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vr) /\
    (forall e le m a vf, stmt_no_fn_escape id0 (Scall None a []) = true ->
       (forall ty, a <> Evar id0 ty) -> env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
       eval_expr (globalenv lp) e le m a vf -> vf <> Vptr b0 Ptrofs.zero).
Proof.
  intros lp b_save bm b_pool m_init id0 b0 H70 Habi Hin Hsym Hinit.
  destruct sf8g_pruned_9_audit_70 as (Hesc8 & Hni8 & _).
  apply filter_In in Hin as [Hin8 Hnet].
  assert (Hni0 : forallb (tu_no_init_addrof id0) jrb_full_70_tus = true) by (exact (proj1 (forallb_forall _ _) Hni8 id0 Hin8)).
  assert (HinE : In id0 sf8e_pruned_8_no_escape_ids) by (apply filter_In; split; [right; exact Hin8 | exact Hnet]).
  assert (Hesc0 : forallb (fun q => forallb (fun f => stmt_no_fn_escape id0 (fn_body f)) (prog_internal_fns_ro q)) jrb_full_70_tus = true)
    by (exact (proj1 (forallb_forall _ _) Hesc8 id0 HinE)).
  split; [exact (full70_init_mem_no_blk_of_no_init_addrof lp m_init id0 b0 H70 Hni0 Hsym Hinit) |].
  split; [exact (sf8g_no_escape_preserves_blk lp b_save bm b_pool id0 b0 H70 Habi Hsym Hesc0) |].
  intros e le m a vf Hne Hnea He Hle Hm Hev ->; destruct a;
    try (cbn [stmt_no_fn_escape] in Hne; apply andb_prop in Hne as [Ha _];
         exact (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm) _ _ Hev Ha eq_refl));
    inv Hev; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end;
    lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
    try (exact (He _ _ _ ltac:(eassumption) eq_refl));
    try (lazymatch goal with Hld : Mem.loadv _ _ _ = _ |- _ => unfold Mem.loadv in Hld; exact (osr_mem_load_no_blk b0 _ m _ _ (Vptr b0 Ptrofs.zero) Hm Hld eq_refl) end);
    try (lazymatch goal with Hlb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hlb; discriminate end);
    lazymatch goal with Hs : Genv.find_symbol ?ge ?fid = Some b0 |- _ =>
      destruct (peq fid id0) as [-> | Hnq]; [exact (Hnea _ eq_refl) | exact (Genv.global_addresses_distinct ge Hnq Hs Hsym eq_refl)] end.
Qed.

(* 2. Runtime `gCurrSaveFileNum`/`gCurrCourseNum`/`sCapSaveFlags` Framing *)
Definition sf8g_sf_extra_ids : list ident :=
  [sound_init._set_sound_mode; sound_init._audio_set_sound_mode; math_util._vec3s_copy; math_util._vec3s_set].
Definition sf8g_closed_pt : PTree.t unit :=
  fold_left (fun acc i => PTree.set i tt acc) (map fst save_file_all40_fns ++ sf8g_sf_extra_ids) (fst sf8e_upd_obj_closure).
Definition sf8g_other_internal_pt : PTree.t unit :=
  fold_left (fun acc q => fold_left (fun a2 pd => match pd with
    | (fid, Gfun (Internal _)) => match PTree.get fid sf8g_closed_pt with Some _ => a2 | None => PTree.set fid tt a2 end
    | _ => a2 end) (prog_defs q) acc) jrb_full_70_tus (PTree.empty unit).
Local Fixpoint sf8g_e_ro (ids : list ident) (e : expr) : bool :=
  match e with Evar i ty => if existsb (Pos.eqb i) ids then is_by_value_ty ty else true
  | Eaddrof a _ => sf8g_l_no ids a | Eunop _ a _ | Ecast a _ | Ederef a _ | Efield a _ _ => sf8g_e_ro ids a
  | Ebinop _ a b _ => sf8g_e_ro ids a && sf8g_e_ro ids b | _ => true end
with sf8g_l_no (ids : list ident) (a : expr) : bool :=
  match a with Evar i _ => negb (existsb (Pos.eqb i) ids)
  | Ederef x _ | Efield x _ _ => sf8g_e_ro ids x | _ => false end.
Local Fixpoint sf8g_s_ok (ids : list ident) (pt_o : PTree.t unit) (s : statement) : bool :=
  match s with
  | Sassign a b => sf8g_l_no ids a && sf8g_e_ro ids b
  | Sset _ a | Sreturn (Some a) => sf8g_e_ro ids a
  | Scall _ (Evar fid (Tfunction _ _ _)) al => negb (match pt_o ! fid with Some _ => true | None => false end) && forallb (sf8g_e_ro ids) al
  | Scall _ f al => sf8g_e_ro ids f && forallb (sf8g_e_ro ids) al
  | Sbuiltin _ _ _ al => forallb (sf8g_e_ro ids) al
  | Ssequence a b | Sloop a b => sf8g_s_ok ids pt_o a && sf8g_s_ok ids pt_o b
  | Sifthenelse c a b => sf8g_e_ro ids c && sf8g_s_ok ids pt_o a && sf8g_s_ok ids pt_o b
  | Slabel _ a => sf8g_s_ok ids pt_o a | Sswitch e ls => sf8g_e_ro ids e && sf8g_ls_ok ids pt_o ls | _ => true end
with sf8g_ls_ok (ids : list ident) (pt_o : PTree.t unit) (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => sf8g_s_ok ids pt_o a && sf8g_ls_ok ids pt_o r end.

Theorem sf8g_closed_sfn_crs_audit_70 :
  (match sf8g_closed_pt ! object_list_processor._update_objects with Some _ => true | None => false end = true) /\
  forallb (fun q => forallb (fun pd => match pd with (fid, Gfun (Internal f)) =>
     match sf8g_closed_pt ! fid with
     | Some _ => forallb (fun p => match snd p with Tfunction _ _ _ => false | _ => true end &&
                                   match sf8g_other_internal_pt ! (fst p) with Some _ => false | None => true end) (fn_vars f) &&
                 sf8g_s_ok sf8f_sfn_crs_ids sf8g_other_internal_pt (fn_body f)
     | None => true end | _ => true end) (prog_defs q)) jrb_full_70_tus = true.
Proof. split; vm_cast_no_check (eq_refl true). Qed.

Local Lemma sf8g_cl_or : forall id f,
  (exists q, In q jrb_full_tus /\ In (id, Gfun (Internal f)) (prog_defs q)) ->
  sf8g_closed_pt ! id = None -> sf8g_other_internal_pt ! id = Some tt.
Proof.
  intros id f (q & Hq & Hf) Hn.
  set (step_pd := fun (a2 : PTree.t unit) (pd : ident * globdef Clight.fundef type) =>
    match pd with (fid, Gfun (Internal _)) => match sf8g_closed_pt ! fid with Some _ => a2 | None => PTree.set fid tt a2 end | _ => a2 end).
  assert (Hst : forall (pds : list (ident * globdef Clight.fundef type)) (a0 : PTree.t unit),
    (forall x, a0 ! x = Some tt -> (fold_left step_pd pds a0) ! x = Some tt) /\
    (forall pd, In pd pds -> match pd with (fid, Gfun (Internal _)) => sf8g_closed_pt ! fid = None -> (fold_left step_pd pds a0) ! fid = Some tt | _ => True end)).
  { induction pds as [| [fi gd] r IHr]; intros a0; [split; [auto | intros ? []] |].
    cbn [fold_left step_pd]; destruct gd as [[fn|]|];
    try (destruct (IHr a0) as [Hm Hi]; split; [exact Hm | intros pd [<- | Hin]; [exact I | exact (Hi pd Hin)]]);
    destruct (sf8g_closed_pt ! fi) eqn:Ecl;
    [ destruct (IHr a0) as [Hm Hi]; split; [exact Hm | intros pd [<- | Hin]; [congruence | exact (Hi pd Hin)]]
    | destruct (IHr (PTree.set fi tt a0)) as [Hm Hi]; split; [intros x Hx; apply Hm; destruct (peq x fi) as [-> | Hneq]; [apply PTree.gss | rewrite PTree.gso by exact Hneq; exact Hx] | intros pd [<- | Hin]; [intros _; apply Hm; apply PTree.gss | exact (Hi pd Hin)]] ]. }
  assert (Haux : forall (qs : list Clight.program) (acc : PTree.t unit),
    (forall x, acc ! x = Some tt -> (fold_left (fun ac qq => fold_left step_pd (prog_defs qq) ac) qs acc) ! x = Some tt) /\
    (forall (qq : Clight.program) pd, In qq qs -> In pd (prog_defs qq) -> match pd with (fid, Gfun (Internal _)) => sf8g_closed_pt ! fid = None -> (fold_left (fun ac q0 => fold_left step_pd (prog_defs q0) ac) qs acc) ! fid = Some tt | _ => True end)).
  { induction qs as [| q0 r IHq]; intros acc; [split; [auto | intros ? ? [] _] |].
    cbn [fold_left]; destruct (Hst (prog_defs q0) acc) as [Hm0 Hi0]; destruct (IHq (fold_left step_pd (prog_defs q0) acc)) as [Hm1 Hi1];
    split; [intros x Hx; exact (Hm1 x (Hm0 x Hx)) | intros qq pd [<- | Hin] Hp; [destruct pd as [fi [[fn|]|]]; try exact I; intro Hc; exact (Hm1 fi (Hi0 _ Hp Hc)) | exact (Hi1 qq pd Hin Hp)]]. }
  exact (proj2 (Haux jrb_full_70_tus (PTree.empty unit)) q (id, Gfun (Internal f)) (in_or_app _ _ _ (or_introl Hq)) Hf Hn).
Qed.
Local Opaque sf8g_closed_pt sf8g_other_internal_pt.

Local Lemma sf8g_eval_ro_sound : forall (ge : genv) ids id0 b0 e le m,
  In id0 ids -> Genv.find_symbol ge id0 = Some b0 ->
  env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
  (forall a v, eval_expr ge e le m a v -> sf8g_e_ro ids a = true -> val_no_blk b0 v) /\
  (forall a loc ofs bf, eval_lvalue ge e le m a loc ofs bf -> sf8g_l_no ids a = true -> loc <> b0).
Proof.
  intros ge ids id0 b0 e le m Hin Hsym He Hle Hm.
  assert (Hmem : forall i, existsb (Pos.eqb i) ids = false -> i <> id0)
    by (intros i Hf ->; assert (Ht : existsb (Pos.eqb id0) ids = true) by (apply existsb_exists; exists id0; split; [exact Hin | apply Pos.eqb_refl]); congruence).
  assert (Hu : forall op v1 t1 v, val_no_blk b0 v1 -> sem_unary_operation op v1 t1 m = Some v -> val_no_blk b0 v)
    by (intros op v1 t1 v Hv H; destruct op; unfold sem_unary_operation, sem_notbool, sem_notint, sem_neg, sem_absfloat in H;
        repeat match goal with H0 : Some _ = Some _ |- _ => inv H0 | H0 : None = Some _ |- _ => discriminate H0 | H0 : option_map _ ?x = Some _ |- _ => destruct x; cbn in H0 | H0 : match ?x with _ => _ end = Some _ |- _ => destruct x | H0 : (if ?c then _ else _) = Some _ |- _ => destruct c end;
        unfold Val.of_bool; repeat match goal with |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact Hv).
  assert (Hb : forall op v1 t1 v2 t2 v, val_no_blk b0 v1 -> val_no_blk b0 v2 -> sem_binary_operation ge op v1 t1 v2 t2 m = Some v -> val_no_blk b0 v)
    by (intros op v1 t1 v2 t2 v H1 H2 H; destruct op; unfold sem_binary_operation, sem_add, sem_sub, sem_mul, sem_div, sem_mod, sem_and, sem_or, sem_xor, sem_shl, sem_shr, sem_cmp, sem_binarith, sem_shift, sem_add_ptr_int, sem_add_ptr_long, cmp_ptr in H;
        repeat match goal with H0 : Some _ = Some _ |- _ => inv H0 | H0 : None = Some _ |- _ => discriminate H0 | H0 : option_map _ ?x = Some _ |- _ => destruct x; cbn in H0 | H0 : match ?x with _ => _ end = Some _ |- _ => destruct x | H0 : (if ?c then _ else _) = Some _ |- _ => destruct c end;
        unfold Val.of_bool, Val.of_optbool; repeat match goal with |- val_no_blk _ (match ?x with _ => _ end) => destruct x | |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact H1; try exact H2).
  apply (eval_expr_lvalue_ind ge e le m (fun a v => sf8g_e_ro ids a = true -> val_no_blk b0 v) (fun a loc ofs bf => sf8g_l_no ids a = true -> loc <> b0));
    intros; cbn in *; try exact I; try (eapply Hle; eassumption); try (apply H0; exact H1);
    try (eapply Hu; [apply H0; exact H2 | exact H1]);
    try (apply andb_prop in H4 as [A B]; eapply Hb; [apply H0; exact A | apply H2; exact B | exact H3]);
    try (eapply osr_sem_cast_no_blk; [apply H0; exact H2 | exact H1]); try (eapply He; eassumption);
    try (match goal with IH : _ -> ?x <> b0, Hx : sf8g_e_ro _ _ = true |- ?x <> b0 => exact (IH Hx) end); try discriminate.
  - inv H1; try (eapply osr_mem_load_no_blk; [exact Hm | eassumption]); try (lazymatch goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf; exact I end);
    (destruct a; try (inv H; fail); cbn [sf8g_e_ro sf8g_l_no typeof] in *;
     [ destruct (existsb (Pos.eqb i) ids) eqn:Eex;
       [ unfold is_by_value_ty in H2; lazymatch goal with Ham : access_mode _ = _ |- _ => rewrite Ham in H2; discriminate end
       | inv H; [exact (He _ _ _ ltac:(eassumption)) | eapply Genv.global_addresses_distinct; [exact (Hmem i Eex) | eassumption | exact Hsym]] ]
     | exact (H0 H2) | exact (H0 H2) ]).
  - apply negb_true_iff in H1; eapply Genv.global_addresses_distinct; [exact (Hmem id H1) | eassumption | exact Hsym].
Qed.

(** Indirect-call contract over `sf8e_upd_obj_closure`: any indirect `Scall`
    (callee expression NOT a direct `Evar` of a function type) preserves
    `valid_block`, `mem_no_blk_ptr`, `val_no_blk`, and `Mem.unchanged_on` for `b0`. *)
Definition sf8g_ind_preserves (lp : Clight.program) (b0 : block) : Prop :=
  forall id f, sf8g_closed_pt ! id = Some tt ->
    (exists q, In q jrb_full_tus /\ In (id, Gfun (Internal f)) (prog_defs q)) ->
    forall e le m0 a al ta vf va fd t0 m1 vr0,
      match a with Evar _ (Tfunction _ _ _) => False | _ => True end ->
      eval_expr (globalenv lp) e le m0 a vf -> eval_exprlist (globalenv lp) e le m0 al ta va ->
      Genv.find_funct (globalenv lp) vf = Some fd -> eval_funcall function_entry2 (globalenv lp) m0 fd va t0 m1 vr0 ->
      Mem.valid_block m0 b0 -> mem_no_blk_ptr b0 m0 -> Forall (val_no_blk b0) va ->
      Mem.valid_block m1 b0 /\ mem_no_blk_ptr b0 m1 /\ val_no_blk b0 vr0 /\ Mem.unchanged_on (fun b _ => b = b0) m0 m1.

Local Lemma sf8g_alloc_no_o : forall (ge : genv) (pt : PTree.t unit) l e0 m0 e1 m1,
  alloc_variables ge e0 m0 l e1 m1 ->
  forall x, e0 ! x = None ->
  forallb (fun p => match snd p with Tfunction _ _ _ => false | _ => true end &&
                    match pt ! (fst p) with Some _ => false | None => true end) l = true ->
  pt ! x = Some tt -> e1 ! x = None.
Proof.
  intros ge pt l e0 m0 e1 m1 Ha; induction Ha; intros x Hx Hf Hm; [exact Hx |].
  cbn [forallb fst snd] in Hf; apply andb_prop in Hf as [A B]; apply andb_prop in A as [_ A].
  apply IHHa; [destruct (peq x id) as [-> | Hn]; [rewrite Hm in A; discriminate | rewrite PTree.gso by exact Hn; exact Hx] | exact B | exact Hm].
Qed.

Local Lemma sf8g_alloc_no_tf : forall (ge : genv) (pt : PTree.t unit) l e0 m0 e1 m1,
  alloc_variables ge e0 m0 l e1 m1 ->
  (forall x b ty, e0 ! x = Some (b, ty) -> match ty with Tfunction _ _ _ => False | _ => True end) ->
  forallb (fun p => match snd p with Tfunction _ _ _ => false | _ => true end &&
                    match pt ! (fst p) with Some _ => false | None => true end) l = true ->
  forall x b ty, e1 ! x = Some (b, ty) -> match ty with Tfunction _ _ _ => False | _ => True end.
Proof.
  intros ge pt l e0 m0 e1 m1 Ha; induction Ha; intros H0 Hf; [exact H0 |].
  cbn [forallb fst snd] in Hf; apply andb_prop in Hf as [A B]; apply andb_prop in A as [At _].
  apply IHHa; [intros x b ty0 Ex; destruct (peq x id) as [-> | Hn]; [rewrite PTree.gss in Ex; inv Ex; destruct ty0; try exact I; discriminate | rewrite PTree.gso in Ex by exact Hn; exact (H0 _ _ _ Ex)] | exact B].
Qed.

Local Lemma sf8g_sym_orig : forall lp id b fn,
  jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) id = Some b ->
  Genv.find_funct_ptr (globalenv lp) b = Some (Internal fn) ->
  exists q, In q jrb_full_tus /\ In (id, Gfun (Internal fn)) (prog_defs q).
Proof.
  intros lp id b fn H70 Hs Hf.
  pose proof (proj2 (Genv.find_def_symbol (program_of_program lp) id (Gfun (Internal fn)))
    (ex_intro _ b (conj Hs (proj1 (Genv.find_funct_ptr_iff (globalenv lp) b (Internal fn)) Hf)))) as Hdm.
  destruct (link_chain_internal_origin _ _ _ _ _ H70 Hdm) as [Hm | (q & Hq & Hqdm)].
  - exists mario.prog; split; [left; reflexivity | exact (in_prog_defmap _ _ Hm)].
  - apply in_app_or in Hq as [Hc | Ht]; [exists q; split; [right; apply in_or_app; left; exact Hc | exact (in_prog_defmap _ _ Hqdm)] |].
    apply in_app_or in Ht as [Hng | [<- | []]]; [exists q; split; [right; apply in_or_app; right; exact Hng | exact (in_prog_defmap _ _ Hqdm)] |].
    assert (Hno_ls : forallb (fun p => match snd p with Gfun (Internal _) => false | _ => true end) (prog_defs level_main_scripts.prog) = true) by (vm_cast_no_check (eq_refl true)).
    pose proof (proj1 (forallb_forall _ _) Hno_ls (id, Gfun (Internal fn)) (in_prog_defmap _ _ Hqdm)) as Hb; discriminate Hb.
Qed.

Local Lemma sf8g_closed_sfn_crs_preserves_blk :
  forall lp b_save bm b_pool id0 b0,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    In id0 sf8f_sfn_crs_ids -> Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    sf8g_ind_preserves lp b0 ->
    forall id_r f_r m va t m' vr,
      sf8g_closed_pt ! id_r = Some tt ->
      (exists q, In q jrb_full_tus /\ In (id_r, Gfun (Internal f_r)) (prog_defs q)) ->
      eval_funcall function_entry2 (globalenv lp) m (Internal f_r) va t m' vr ->
      Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) va ->
      Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vr /\ Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros lp b_save bm b_pool id0 b0 H70 Habi Hin0 Hsym Hind; set (ge := globalenv lp) in *.
  pose proof (proj2 sf8g_closed_sfn_crs_audit_70) as Haud.
  pose proof (proj2 (proj2 (proj2 full70_static_checks_ok))) as Hnobe.
  assert (Hau : forall ty m loc ofs bf v m', loc <> b0 -> assign_loc (genv_cenv ge) ty m loc ofs bf v m' -> Mem.unchanged_on (fun b _ => b = b0) m m')
    by (intros ty m loc ofs bf v m' Hne Ha; inv Ha;
        [ unfold Mem.storev in *; eapply Mem.store_unchanged_on; [eassumption | intros ? _ E; subst; exact (Hne eq_refl)]
        | eapply Mem.storebytes_unchanged_on; [eassumption | intros ? _ E; subst; exact (Hne eq_refl)]
        | lazymatch goal with Hb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hb end; unfold Mem.storev in *; eapply Mem.store_unchanged_on; [eassumption | intros ? _ E; subst; exact (Hne eq_refl)]]).
  assert (Hal_u : forall l e0 m0 e1 m1, Mem.valid_block m0 b0 -> alloc_variables ge e0 m0 l e1 m1 -> Mem.unchanged_on (fun b _ => b = b0) m0 m1)
    by (intros l e0 m0 e1 m1 Hv Ha; induction Ha; [apply Mem.unchanged_on_refl | eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; eassumption | exact (IHHa (Mem.valid_block_alloc _ _ _ _ _ H _ Hv))]]).
  assert (Hfr_u : forall l m0 m1, (forall b lo hi, In (b, lo, hi) l -> b <> b0) -> Mem.free_list m0 l = Some m1 -> Mem.unchanged_on (fun b _ => b = b0) m0 m1)
    by (induction l as [| [[b lo] hi] r IH]; intros m0 m1 Hbl Hf; cbn in Hf; [inv Hf; apply Mem.unchanged_on_refl | destruct (Mem.free m0 b lo hi) as [m'|] eqn:Ef; [| discriminate]; eapply Mem.unchanged_on_trans; [eapply Mem.free_unchanged_on; [exact Ef | intros ? _ E; subst; exact (Hbl _ _ _ (or_introl eq_refl) eq_refl)] | exact (IH _ _ (fun b' lo' hi' Hin => Hbl b' lo' hi' (or_intror Hin)) Hf)]]).
  pose proof sf8g_cl_or as Hcl_or.
  pose proof (fun id b fn => sf8g_sym_orig lp id b fn H70) as Hsym_orig.
  assert (Hfa_ok : forall al, forallb (sf8g_e_ro sf8f_sfn_crs_ids) al = true -> Forall (fun x => sf8g_e_ro sf8f_sfn_crs_ids x = true) al)
    by (intros al H; apply Forall_forall; intros x Hx; exact (proj1 (forallb_forall _ _) H x Hx)).
  assert (Hel : forall e le m al tys va, env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
            eval_exprlist ge e le m al tys va -> Forall (fun x => sf8g_e_ro sf8f_sfn_crs_ids x = true) al -> Forall (val_no_blk b0) va)
    by (intros e le m al tys va He Hle Hm Hex; induction Hex; intro Hfa; [constructor | inversion Hfa as [| ? ? A B]; subst; constructor; [eapply osr_sem_cast_no_blk; [exact (proj1 (sf8g_eval_ro_sound ge _ id0 b0 e le m Hin0 Hsym He Hle Hm) _ _ H A) | exact H0] | exact (IHHex B)]]).
  set (P_st := fun e le m s (_ : trace) le' m' out => forall id_cur f_cur,
    sf8g_closed_pt ! id_cur = Some tt -> (exists q, In q jrb_full_tus /\ In (id_cur, Gfun (Internal f_cur)) (prog_defs q)) ->
    stmt_no_bi_ext s = true -> sf8g_s_ok sf8f_sfn_crs_ids sf8g_other_internal_pt s = true ->
    (forall x, sf8g_other_internal_pt ! x = Some tt -> e ! x = None) ->
    (forall x b ty, e ! x = Some (b, ty) -> match ty with Tfunction _ _ _ => False | _ => True end) ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> env_no_blk b0 e -> tenv_no_blk b0 le ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ tenv_no_blk b0 le' /\
    match out with Out_return (Some (v, _)) => val_no_blk b0 v | _ => True end /\ Mem.unchanged_on (fun b _ => b = b0) m m').
  set (P_fc := fun m fd va (_ : trace) m' vr =>
    ((exists id f, fd = Internal f /\ sf8g_closed_pt ! id = Some tt /\ exists q, In q jrb_full_tus /\ In (id, Gfun (Internal f)) (prog_defs q)) \/
     (exists ef ta tr cc, fd = External ef ta tr cc /\ exists bf, Genv.find_funct_ptr ge bf = Some fd)) ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) va ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vr /\ Mem.unchanged_on (fun b _ => b = b0) m m').
  assert (Hmut : forall m fd va t m' vr, eval_funcall function_entry2 ge m fd va t m' vr -> P_fc m fd va t m' vr).
  { apply (eval_funcall_ind2 function_entry2 ge P_st P_fc); subst P_st P_fc; cbn beta.
    - intros; split; [assumption | split; [assumption | split; [assumption | split; [exact I | apply Mem.unchanged_on_refl]]]].
    - intros e le m a1 a2 loc ofs bf v2 v m' Hl Hex Hca Ha _ _ _ _ _ Hok _ _ Hvb Hm He Hle; cbn [sf8g_s_ok] in Hok; apply andb_prop in Hok as [H1 H2];
      destruct (f70_assign_loc_no_blk _ _ _ _ _ _ _ _ _ Hvb Hm (osr_sem_cast_no_blk _ _ _ _ _ _ (proj1 (sf8g_eval_ro_sound ge _ id0 b0 e le m Hin0 Hsym He Hle Hm) _ _ Hex H2) Hca) Ha) as [Hv' Hm'];
      exact (conj Hv' (conj Hm' (conj Hle (conj I (Hau _ _ _ _ _ _ _ (proj2 (sf8g_eval_ro_sound ge _ id0 b0 e le m Hin0 Hsym He Hle Hm) _ _ _ _ Hl H1) Ha))))).
    - intros e le m id a v Hex _ _ _ _ _ Hok _ _ Hvb Hm He Hle; cbn [sf8g_s_ok] in Hok; pose proof (proj1 (sf8g_eval_ro_sound ge _ id0 b0 e le m Hin0 Hsym He Hle Hm) _ _ Hex Hok) as Hv;
      refine (conj Hvb (conj Hm (conj _ (conj I (Mem.unchanged_on_refl _ _))))); intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hv | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m oid a al ta tr cc vf va fd t m' vr _ Hev Hal Hff _ Hfc IH idc fc Hic Hqc _ Hok Hno_o Hno_tf Hvb Hm He Hle.
      assert (Hres : Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vr /\ Mem.unchanged_on (fun b _ => b = b0) m m').
      { assert (Hdo_ind : sf8g_e_ro sf8f_sfn_crs_ids a && forallb (sf8g_e_ro sf8f_sfn_crs_ids) al = true -> match a with Evar _ (Tfunction _ _ _) => False | _ => True end ->
                  Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vr /\ Mem.unchanged_on (fun b _ => b = b0) m m')
          by (intros Hk Hni; apply andb_prop in Hk as [_ Hfa]; exact (Hind idc fc Hic Hqc e le m a al _ vf va fd t m' vr Hni Hev Hal Hff Hfc Hvb Hm (Hel _ _ _ _ _ _ He Hle Hm Hal (Hfa_ok _ Hfa)))).
        cbn [sf8g_s_ok] in Hok; destruct a; try exact (Hdo_ind Hok I); destruct t0; try exact (Hdo_ind Hok I);
        apply andb_prop in Hok as [Hno Hfa];
        inv Hev; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [exfalso; exact (Hno_tf _ _ _ ltac:(eassumption)) |] end;
        match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; lazymatch goal with Ha : access_mode _ = _ |- _ => cbn [access_mode] in Ha; try discriminate Ha end end;
        try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; cbn [Genv.find_funct] in Hff; discriminate Hff end);
        unfold Genv.find_funct in Hff; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| contradiction];
        destruct fd as [fi | ef ta0 tr0 cc0];
        [ destruct (sf8g_closed_pt ! i) as [[]|] eqn:Ecl;
          [exact (IH (or_introl (ex_intro _ i (ex_intro _ fi (conj eq_refl (conj Ecl (Hsym_orig i _ fi ltac:(eassumption) Hff)))))) Hvb Hm (Hel _ _ _ _ _ _ He Hle Hm Hal (Hfa_ok _ Hfa)))
          | exfalso; rewrite (Hcl_or i fi (Hsym_orig i _ fi ltac:(eassumption) Hff) Ecl) in Hno; discriminate Hno]
        | exact (IH (or_intror (ex_intro _ ef (ex_intro _ ta0 (ex_intro _ tr0 (ex_intro _ cc0 (conj eq_refl (ex_intro _ _ Hff))))))) Hvb Hm (Hel _ _ _ _ _ _ He Hle Hm Hal (Hfa_ok _ Hfa))) ]. }
      destruct Hres as (Hv' & Hm' & Hvr & Hu); refine (conj Hv' (conj Hm' (conj _ (conj I Hu))));
      destruct oid as [id|]; cbn [set_opttemp]; [| exact Hle]; intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m oid ef al ta va t m' vr Hal Hec _ _ _ _ Hnb Hok _ _ Hvb Hm He Hle; cbn [sf8g_s_ok] in Hok;
      destruct (spec_abi_extcall_preserves_any_noblk_unch ge b_save bm b_pool b0 ef va m t vr m' Habi ltac:(destruct ef; try exact I; discriminate Hnb) Hec Hvb Hm (Hel _ _ _ _ _ _ He Hle Hm Hal (Hfa_ok _ Hok))) as (Hv' & Hm' & Hvr & Hu);
      refine (conj Hv' (conj Hm' (conj _ (conj I Hu)))); destruct oid as [id|]; cbn [set_opttemp]; [| exact Hle]; intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m s1 s2 t1 l1 m1 t2 l2 m2 out _ IH1 _ IH2 ic fc Hic Hqc Hnb Hok Hno Hnt Hvb Hm He Hle; cbn [stmt_no_bi_ext sf8g_s_ok] in Hnb, Hok; apply andb_prop in Hnb as [N1 N2]; apply andb_prop in Hok as [O1 O2];
      destruct (IH1 ic fc Hic Hqc N1 O1 Hno Hnt Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _ & Hu1); destruct (IH2 ic fc Hic Hqc N2 O2 Hno Hnt Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & Ho2 & Hu2); exact (conj Hv2 (conj Hm2 (conj Hle2 (conj Ho2 (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2))))).
    - intros e le m s1 s2 t1 l1 m1 out _ IH _ ic fc Hic Hqc Hnb Hok Hno Hnt Hvb Hm He Hle; cbn [stmt_no_bi_ext sf8g_s_ok] in Hnb, Hok; exact (IH ic fc Hic Hqc (proj1 (andb_prop _ _ Hnb)) (proj1 (andb_prop _ _ Hok)) Hno Hnt Hvb Hm He Hle).
    - intros e le m a s1 s2 v1 b t l1 m1 out _ _ _ IH ic fc Hic Hqc Hnb Hok Hno Hnt Hvb Hm He Hle; cbn [stmt_no_bi_ext sf8g_s_ok] in Hnb, Hok; apply andb_prop in Hnb as [N1 N2]; apply andb_prop in Hok as [O1 O2]; apply andb_prop in O1 as [_ O1]; destruct b; [exact (IH ic fc Hic Hqc N1 O1 Hno Hnt Hvb Hm He Hle) | exact (IH ic fc Hic Hqc N2 O2 Hno Hnt Hvb Hm He Hle)].
    - intros; split; [assumption | split; [assumption | split; [assumption | split; [exact I | apply Mem.unchanged_on_refl]]]].
    - intros e le m a v Hex _ _ _ _ _ Hok _ _ Hvb Hm He Hle; cbn [sf8g_s_ok] in Hok; exact (conj Hvb (conj Hm (conj Hle (conj (proj1 (sf8g_eval_ro_sound ge _ id0 b0 e le m Hin0 Hsym He Hle Hm) _ _ Hex Hok) (Mem.unchanged_on_refl _ _))))).
    - intros; split; [assumption | split; [assumption | split; [assumption | split; [exact I | apply Mem.unchanged_on_refl]]]].
    - intros; split; [assumption | split; [assumption | split; [assumption | split; [exact I | apply Mem.unchanged_on_refl]]]].
    - intros e le m s1 s2 t l1 m1 o1 out _ IH Hst ic fc Hic Hqc Hnb Hok Hno Hnt Hvb Hm He Hle; cbn [stmt_no_bi_ext sf8g_s_ok] in Hnb, Hok; destruct (IH ic fc Hic Hqc (proj1 (andb_prop _ _ Hnb)) (proj1 (andb_prop _ _ Hok)) Hno Hnt Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Ho1 & Hu1); split; [exact Hv1 | split; [exact Hm1 | split; [exact Hle1 | split; [inv Hst; exact Ho1 | exact Hu1]]]].
    - intros e le m s1 s2 t1 l1 m1 o1 t2 l2 m2 o2 out _ IH1 _ _ IH2 Hst ic fc Hic Hqc Hnb Hok Hno Hnt Hvb Hm He Hle; cbn [stmt_no_bi_ext sf8g_s_ok] in Hnb, Hok; apply andb_prop in Hnb as [N1 N2]; apply andb_prop in Hok as [O1 O2];
      destruct (IH1 ic fc Hic Hqc N1 O1 Hno Hnt Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _ & Hu1); destruct (IH2 ic fc Hic Hqc N2 O2 Hno Hnt Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & Ho2 & Hu2); split; [exact Hv2 | split; [exact Hm2 | split; [exact Hle2 | split; [inv Hst; exact Ho2 | exact (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2)]]]].
    - intros e le m s1 s2 t1 l1 m1 o1 t2 l2 m2 t3 l3 m3 out _ IH1 _ _ IH2 _ IH3 ic fc Hic Hqc Hnb Hok Hno Hnt Hvb Hm He Hle; pose proof (andb_prop _ _ Hnb) as [N1 N2]; pose proof (andb_prop _ _ Hok) as [O1 O2];
      destruct (IH1 ic fc Hic Hqc N1 O1 Hno Hnt Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _ & Hu1); destruct (IH2 ic fc Hic Hqc N2 O2 Hno Hnt Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & _ & Hu2); destruct (IH3 ic fc Hic Hqc Hnb Hok Hno Hnt Hv2 Hm2 He Hle2) as (Hv3 & Hm3 & Hle3 & Ho3 & Hu3);
      exact (conj Hv3 (conj Hm3 (conj Hle3 (conj Ho3 (Mem.unchanged_on_trans _ _ _ _ Hu1 (Mem.unchanged_on_trans _ _ _ _ Hu2 Hu3)))))).
    - intros e le m a t v n sl l1 m1 out _ _ _ IH ic fc Hic Hqc Hnb Hok Hno Hnt Hvb Hm He Hle; cbn [stmt_no_bi_ext sf8g_s_ok] in Hnb, Hok; apply andb_prop in Hok as [_ Hok];
      assert (Hsel : forall (sk : statement -> bool) (lk : labeled_statements -> bool), (forall l, lk l = true -> sk (seq_of_labeled_statement l) = true) ->
        (forall l, lk l = true -> lk (select_switch_default l) = true /\ match select_switch_case n l with Some l' => lk l' = true | None => True end) -> lk sl = true -> sk (seq_of_labeled_statement (select_switch n sl)) = true)
        by (intros sk lk Hsq Hc Hl; apply Hsq; unfold select_switch; destruct (Hc sl Hl); destruct (select_switch_case n sl); assumption);
      assert (Hnb' : stmt_no_bi_ext (seq_of_labeled_statement (select_switch n sl)) = true) by (eapply Hsel with (lk := ls_no_bi_ext); [induction l; cbn [ls_no_bi_ext seq_of_labeled_statement stmt_no_bi_ext]; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity | induction l as [| [z|] s r IHr]; cbn [ls_no_bi_ext select_switch_default select_switch_case]; auto; intro H; apply andb_prop in H as [A B]; destruct (IHr B); split; auto; try (cbn [ls_no_bi_ext]; rewrite A, B; reflexivity); destruct (zeq z n); [cbn [ls_no_bi_ext]; rewrite A, B; reflexivity | assumption] | exact Hnb]);
      assert (Hok' : sf8g_s_ok sf8f_sfn_crs_ids sf8g_other_internal_pt (seq_of_labeled_statement (select_switch n sl)) = true) by (eapply Hsel with (lk := sf8g_ls_ok sf8f_sfn_crs_ids sf8g_other_internal_pt); [induction l; cbn [sf8g_ls_ok seq_of_labeled_statement sf8g_s_ok]; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity | induction l as [| [z|] s r IHr]; cbn [sf8g_ls_ok select_switch_default select_switch_case]; auto; intro H; apply andb_prop in H as [A B]; destruct (IHr B); split; auto; try (cbn [sf8g_ls_ok]; rewrite A, B; reflexivity); destruct (zeq z n); [cbn [sf8g_ls_ok]; rewrite A, B; reflexivity | assumption] | exact Hok]);
      destruct (IH ic fc Hic Hqc Hnb' Hok' Hno Hnt Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Ho1 & Hu1); split; [exact Hv1 | split; [exact Hm1 | split; [exact Hle1 | split; [destruct out; cbn [outcome_switch]; exact Ho1 | exact Hu1]]]].
    - intros m f va t e l1 l2 m1 m2 out vr m3 Hfe _ IH Horv Hfr [(id & fi & Efi & Hcl & (q & Hq & Hfin)) | (? & ? & ? & ? & E & _)] Hvb Hm Hfa.
      2: discriminate E.
      inv Efi.
      pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Haud q (in_or_app _ _ _ (or_introl Hq))) (id, Gfun (Internal fi)) Hfin) as Hx.
      cbn [fst snd] in Hx; rewrite Hcl in Hx; apply andb_prop in Hx as [Hnv Hsb].
      assert (Hnb : stmt_no_bi_ext (fn_body fi) = true).
      { assert (Hro : In fi (prog_internal_fns_ro q))
          by (unfold prog_internal_fns_ro; apply in_flat_map; exists (id, Gfun (Internal fi)); split; [exact Hfin | left; reflexivity]).
        rewrite forallb_forall in Hnobe; exact (proj1 (forallb_forall _ _) (Hnobe q Hq) fi Hro). }
      inv Hfe.
      clear H H0 H1; rename H2 into Hal; rename H3 into Hbp.
      destruct (f70_alloc_vars_no_blk ge b0 empty_env m (fn_vars fi) e m1 Hvb Hm (fun _ _ _ Eg => ltac:(unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate)) Hal) as (Hv1 & Hm1 & He1).
      pose proof (fun x Hx => sf8g_alloc_no_o ge sf8g_other_internal_pt _ _ _ _ _ Hal x (PTree.gempty _ x) Hnv Hx) as Hno.
      pose proof (sf8g_alloc_no_tf ge sf8g_other_internal_pt _ _ _ _ _ Hal (fun x b ty Ex => ltac:(unfold empty_env in Ex; rewrite PTree.gempty in Ex; discriminate Ex)) Hnv) as Hnt.
      destruct (IH id fi Hcl (ex_intro _ q (conj Hq Hfin)) Hnb Hsb Hno Hnt Hv1 Hm1 He1 (f70_bind_params_no_blk b0 _ _ _ _ (f70_create_undef_no_blk b0 (fn_temps fi)) Hfa Hbp)) as (Hv2 & Hm2 & _ & Ho2 & Hu2).
      assert (Hbl : forall b lo hi, In (b, lo, hi) (blocks_of_env ge e) -> b <> b0).
      { intros b lo hi Hinb; apply in_map_iff in Hinb as ([id1 [b1 ty1]] & E0 & HinE); inv E0; exact (He1 _ _ _ (PTree.elements_complete _ _ _ HinE)). }
      destruct (f70_free_list_no_blk b0 _ m2 m3 Hv2 Hm2 Hbl Hfr) as [Hv3 Hm3].
      refine (conj Hv3 (conj Hm3 (conj _ (Mem.unchanged_on_trans _ _ _ _ (Hal_u _ _ _ _ _ Hvb Hal) (Mem.unchanged_on_trans _ _ _ _ Hu2 (Hfr_u _ _ _ Hbl Hfr)))))).
      destruct out as [| | | [[v0 ty0]|]]; cbn [outcome_result_value] in Horv; try contradiction;
        [destruct (fn_return fi); cbn [outcome_result_value] in Horv; try contradiction; subst vr; exact I
        | destruct Horv as [_ Hcast]; eapply osr_sem_cast_no_blk; [exact Ho2 | exact Hcast]
        | destruct (fn_return fi); cbn [outcome_result_value] in Horv; try contradiction; subst vr; exact I].
    - intros m ef ta tr cc va t vr m' Hec [(? & ? & E & _) | (_ & _ & _ & _ & _ & bf & Hff)] Hvb Hm Hfa; [discriminate E |];
      exact (spec_abi_extcall_preserves_any_noblk_unch ge b_save bm b_pool b0 ef va m t vr m' Habi (jrb_full70_ext_ef_in_whitelist lp bf ef ta tr cc H70 Hff) Hec Hvb Hm Hfa). }
  intros id_r f_r m va t m' vr Hcl Hq Hfc Hvb Hm Hfa; exact (Hmut _ _ _ _ _ _ Hfc (or_introl (ex_intro _ id_r (ex_intro _ f_r (conj eq_refl (conj Hcl Hq))))) Hvb Hm Hfa).
Qed.

Local Lemma sf8g_load_preserved : forall b0 ch ofs m m' v,
  Mem.valid_block m b0 -> Mem.unchanged_on (fun bx _ => bx = b0) m m' ->
  Mem.load ch m b0 ofs = Some v -> Mem.load ch m' b0 ofs = Some v.
Proof. intros b0 ch ofs m m' v _ Hu Hl; eapply Mem.load_unchanged_on; [exact Hu | intros; reflexivity | exact Hl]. Qed.

(** Runtime preservation of `sf8f_sfn_ok` (`1 <= sfn <= 4`), `sf8f_crs_ok`
    (`0 <= crs < 25`), and `sf8f_cap_mem_int` across `f_update_objects`!
    `sCapSaveFlags` is unconditional via `8F.sf8f_sCapSaveFlags_preserved_70`;
    `gCurrSaveFileNum`/`gCurrCourseNum` are modulo `sf8g_ind_preserves`. *)
Theorem sf8g_upd_obj_preserves_sfn_crs_cap_70 :
  forall lp b_save bm b_pool b_sfn b_crs b_cap m m' t vres,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) area._gCurrSaveFileNum = Some b_sfn ->
    Genv.find_symbol (globalenv lp) area._gCurrCourseNum = Some b_crs ->
    Genv.find_symbol (globalenv lp) behavior_actions._sCapSaveFlags = Some b_cap ->
    sf8g_ind_preserves lp b_sfn -> sf8g_ind_preserves lp b_crs ->
    Mem.valid_block m b_sfn -> mem_no_blk_ptr b_sfn m -> sf8f_sfn_ok b_sfn m ->
    Mem.valid_block m b_crs -> mem_no_blk_ptr b_crs m -> sf8f_crs_ok b_crs m ->
    Mem.valid_block m b_cap -> mem_no_blk_ptr b_cap m -> sf8f_cap_mem_int b_cap m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal object_list_processor.f_update_objects) [Vint Int.zero] t m' vres ->
    Mem.unchanged_on (fun bx _ => bx = b_sfn) m m' /\ sf8f_sfn_ok b_sfn m' /\
    Mem.unchanged_on (fun bx _ => bx = b_crs) m m' /\ sf8f_crs_ok b_crs m' /\
    Mem.unchanged_on (fun bx _ => bx = b_cap) m m' /\ sf8f_cap_mem_int b_cap m'.
Proof.
  intros lp b_save bm b_pool b_sfn b_crs b_cap m m' t vres H70 Habi Ssfn Scrs Scap His Hic Hvs Hms [sfn [Lsfn Hsfn]] Hvc Hmc [crs [Lcrs Hcrs]] Hvp Hmp Hcp Hfc.
  destruct (linkorder_resolves_funct lp object_list_processor.prog object_list_processor._update_objects object_list_processor.f_update_objects (po70_LO_olp lp H70) ltac:(vm_compute; reflexivity)) as [b_uo [Suo Fuo]].
  rewrite Genv.find_funct_find_funct_ptr in Fuo.
  assert (Hcl_uo : sf8g_closed_pt ! object_list_processor._update_objects = Some tt)
    by (pose proof (proj1 sf8g_closed_sfn_crs_audit_70) as Hx; destruct (sf8g_closed_pt ! object_list_processor._update_objects) as [[]|]; [reflexivity | discriminate]).
  pose proof (sf8g_sym_orig lp object_list_processor._update_objects b_uo object_list_processor.f_update_objects H70 Suo Fuo) as Hq_uo.
  assert (Hva : forall bx, Forall (val_no_blk bx) [Vint Int.zero]) by (intro; constructor; [exact I | constructor]).
  destruct (sf8g_closed_sfn_crs_preserves_blk lp b_save bm b_pool area._gCurrSaveFileNum b_sfn H70 Habi (or_introl eq_refl) Ssfn His _ _ _ _ _ _ _ Hcl_uo Hq_uo Hfc Hvs Hms (Hva _)) as (_ & _ & _ & Hus).
  destruct (sf8g_closed_sfn_crs_preserves_blk lp b_save bm b_pool area._gCurrCourseNum b_crs H70 Habi (or_intror (or_introl eq_refl)) Scrs Hic _ _ _ _ _ _ _ Hcl_uo Hq_uo Hfc Hvc Hmc (Hva _)) as (_ & _ & _ & Huc).
  destruct (sf8f_sCapSaveFlags_preserved_70 lp b_save bm b_pool b_cap b_uo _ m [Vint Int.zero] t m' vres H70 Habi Scap Fuo Hfc Hvp Hmp (Hva _) Hcp) as (_ & _ & _ & Hup & Hcp').
  refine (conj Hus (conj (ex_intro _ sfn (conj (sf8g_load_preserved _ _ _ _ _ _ Hvs Hus Lsfn) Hsfn))
         (conj Huc (conj (ex_intro _ crs (conj (sf8g_load_preserved _ _ _ _ _ _ Hvc Huc Lcrs) Hcrs))
         (conj Hup Hcp'))))).
Qed.

(* 3. Master Composition: `update_objects` Save-Safety Modulo Star-3 *)
Theorem op_full70_update_objects_save_safe_modulo_star3 :
  forall (lp : Clight.program)
         (b_gm bm b_save b_pool b_col b_ssf b_ew b_sin b_tcrs b_tint b_tls b_sfn b_crs b_cap : block)
         (m_init m_in m' : mem) (eep eep' : Z -> byte) (t : Events.trace) (vres : val),
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._save_file_collect_star_or_key = Some b_col ->
    Genv.find_symbol (globalenv lp) save_file._save_file_set_star_flags = Some b_ssf ->
    Genv.find_symbol (globalenv lp) save_file._osEepromLongWrite = Some b_ew ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some b_sin ->
    Genv.find_symbol (globalenv lp) save_file._gLevelToCourseNumTable = Some b_tcrs ->
    Genv.find_symbol (globalenv lp) interaction._sInteractionHandlers = Some b_tint ->
    Genv.find_symbol (globalenv lp) level_script._LevelScriptJumpTable = Some b_tls ->
    Genv.find_symbol (globalenv lp) area._gCurrSaveFileNum = Some b_sfn ->
    Genv.find_symbol (globalenv lp) area._gCurrCourseNum = Some b_crs ->
    Genv.find_symbol (globalenv lp) behavior_actions._sCapSaveFlags = Some b_cap ->
    Genv.init_mem (program_of_program lp) = Some m_init ->
    sf8g_ind_preserves lp b_sfn -> sf8g_ind_preserves lp b_crs ->
    Mem.valid_block m_in b_sfn -> mem_no_blk_ptr b_sfn m_in -> sf8f_sfn_ok b_sfn m_in ->
    Mem.valid_block m_in b_crs -> mem_no_blk_ptr b_crs m_in -> sf8f_crs_ok b_crs m_in ->
    Mem.valid_block m_in b_cap -> mem_no_blk_ptr b_cap m_in -> sf8f_cap_mem_int b_cap m_in ->
    Mem.valid_block m_in b_save -> spec_mem_no_blk b_save m_in ->
    Mem.valid_block m_in b_col  -> spec_mem_no_blk b_col  m_in ->
    Mem.valid_block m_in b_ssf  -> spec_mem_no_blk b_ssf  m_in ->
    Mem.valid_block m_in b_ew   -> spec_mem_no_blk b_ew   m_in ->
    Mem.valid_block m_in b_sin  -> spec_mem_no_blk b_sin  m_in ->
    Mem.unchanged_on (fun b _ => b = b_gm \/ b = b_sin \/ b = b_tcrs \/ b = b_tint \/ b = b_tls) m_init m_in ->
    (forall b0, In b0 [b_gm; b_tcrs; b_tint; b_tls] -> Mem.valid_block m_in b0 /\ spec_mem_no_blk b0 m_in) ->
    spec_all4_jrb_star3_bit0 b_save m_in -> spec_eeprom_jrb_star3_bit0 eep -> spec_eeprom_trace eep t eep' ->
    eval_funcall function_entry2 (globalenv lp) m_in (Internal object_list_processor.f_update_objects) [Vint Int.zero] t m' vres ->
    (* Remaining open obligation: `interact_star_or_key` Star-3 guard + lifting the
       13/13 (`8F.sf8f_all_13_callers_exec_safe`) & 2 (`8E`) sites into `sf_calls_ok`. *)
    eval_funcall_sf_calls_ok lp b_save m_in (Internal object_list_processor.f_update_objects) [Vint Int.zero] t m' vres ->
    (Mem.valid_block m' b_save /\ spec_mem_no_blk b_save m') /\
    (Mem.valid_block m' b_col  /\ spec_mem_no_blk b_col  m') /\
    (Mem.valid_block m' b_ssf  /\ spec_mem_no_blk b_ssf  m') /\
    (Mem.valid_block m' b_ew   /\ spec_mem_no_blk b_ew   m') /\
    (Mem.valid_block m' b_sin  /\ spec_mem_no_blk b_sin  m') /\
    Mem.unchanged_on (fun b _ => b = b_gm \/ b = b_sin \/ b = b_tcrs \/ b = b_tint \/ b = b_tls) m_init m' /\
    (forall b0, In b0 [b_gm; b_tcrs; b_tint; b_tls] -> Mem.valid_block m' b0 /\ spec_mem_no_blk b0 m') /\
    spec_all4_jrb_star3_bit0 b_save m' /\ spec_eeprom_jrb_star3_bit0 eep' /\
    sf8f_sfn_ok b_sfn m' /\ sf8f_crs_ok b_crs m' /\ sf8f_cap_mem_int b_cap m'.
Proof.
  intros lp b_gm bm b_save b_pool b_col b_ssf b_ew b_sin b_tcrs b_tint b_tls b_sfn b_crs b_cap
         m_init m_in m' eep eep' t vres
         H70 Habi Sgm Ssv Scol Sssf Sew Ssin Stcrs Stint Stls Ssfn Scrs Scap Hinit His Hic
         VsfN NsfN HsfN VcrN NcrN HcrN VcpN NcpN HcpN Vsv Nsv Vcl Ncl Vsf Nsf Vew New Vsin Nsin
         Hro0 Hro4 Hram Hep Htr Hfc Hsfok.
  pose proof (op_full70_update_objects_wire8 lp b_gm bm b_save b_pool b_col b_ssf b_ew b_sin b_tcrs b_tint b_tls
    m_init m_in m' eep eep' t vres H70 Habi Sgm Ssv Scol Sssf Sew Ssin Stcrs Stint Stls Hinit
    Vsv Nsv Vcl Ncl Vsf Nsf Vew New Vsin Nsin Hro0 Hro4 Hram Hep Htr Hfc
    (eval_funcall_save_safe_70_of_sf_calls_ok _ _ _ _ _ _ _ _ Hsfok))
    as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
  destruct (sf8g_upd_obj_preserves_sfn_crs_cap_70 lp b_save bm b_pool b_sfn b_crs b_cap m_in m' t vres
    H70 Habi Ssfn Scrs Scap His Hic VsfN NsfN HsfN VcrN NcrN HcrN VcpN NcpN HcpN Hfc)
    as (_ & HsfN' & _ & HcrN' & _ & HcpN').
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj HsfN' (conj HcrN' HcpN'))))))))))).
Qed.

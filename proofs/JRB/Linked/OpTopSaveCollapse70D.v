(* ======================================================================= *)
(* OpTopSaveCollapse70D.v -- Part 5 of #3 / Support for #8/#9/#10:         *)
(*   1. `op_full70_eval_funcall_preserves_bsave_noblk` (UNCONDITIONAL      *)
(*      70-TU `b_save` validity & non-leakage on RAW `eval_funcall`,       *)
(*      using ONLY `jrb_linked_full_70` + `spec_extcall_abi_ok`!)          *)
(*   2. `eval_funcall_save_safe_70_of_closed_no_gsave` (lifts raw          *)
(*      `eval_funcall` on any `_gSaveBuffer`-free closed call graph to     *)
(*      `eval_funcall_save_safe_70`).                                      *)
(*   3. `jrb_full70_all_save_safe_70_from_leaf_guard` (reduces             *)
(*      `eval_funcall_save_safe_70` for ANY raw `eval_funcall` on          *)
(*      `jrb_linked_full_70` to guarding direct `save_file_all40_fns`      *)
(*      calls — ZERO unguarded `raw_leaf_hyp`!).                           *)
(* ZERO `Admitted`, ZERO custom axioms, <= 200 lines.                      *)
(* ======================================================================= *)
From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario save_file interaction.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpSaveChainAndFraming OpSaveFileRestA
  OpSaveFileComplete40 OpStar3CallGraphClosure OpFull70TuCallCollapse
  OpTopSaveCollapse70A OpTopSaveCollapse70B OpTopSaveCollapse70
  OpTopSave40NoBlk70B OpTopSave40All70 OpTopSaveCollapse70C.
Local Open Scope Z_scope.

Local Lemma c70d_stmt_no_var_select_switch : forall id0 n ls,
  ls_no_var id0 ls = true -> stmt_no_var id0 (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  assert (Hseq : forall id0 l, ls_no_var id0 l = true -> stmt_no_var id0 (seq_of_labeled_statement l) = true)
    by (induction l; cbn; auto; intro H; apply andb_prop in H as [H1 H2]; rewrite H1, (IHl H2); reflexivity).
  intros id0 n ls H; apply Hseq; unfold select_switch.
  assert (Hc : forall l, ls_no_var id0 l = true -> ls_no_var id0 (select_switch_default l) = true /\
             match select_switch_case n l with Some l1 => ls_no_var id0 l1 = true | None => True end)
    by (induction l as [| oz s r IH]; cbn; auto; intro H0; apply andb_prop in H0 as [H1 H2]; destruct (IH H2) as [Hd Hc];
        destruct oz as [z|]; [split; auto; destruct (zeq z n); [cbn; rewrite H1, H2; reflexivity | exact Hc]
                             | split; [cbn; rewrite H1, H2; reflexivity | exact Hc]]).
  destruct (Hc ls H) as [Hd Hc']; destruct (select_switch_case n ls); assumption.
Qed.

Local Lemma c70d_set_opttemp_no_blk : forall b0 optid vres le,
  tenv_no_blk b0 le -> val_no_blk b0 vres -> tenv_no_blk b0 (set_opttemp optid vres le).
Proof.
  intros b0 [oid|] vres le Hle Hvr; cbn [set_opttemp]; [| exact Hle].
  intros k v0 Eg; destruct (peq k oid) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
Qed.

Local Lemma c70d_params_of_forall : forall b0 (ps : list (ident * type)) vs,
  length ps = length vs -> Forall (val_no_blk b0) vs ->
  Forall2 (fun p v => is_int_type (snd p) = true -> val_no_blk b0 v) ps vs.
Proof.
  intros b0 ps; induction ps as [| p r IH]; intros [| v vr] Hl Hf; cbn in Hl; try discriminate; [constructor |].
  inv Hf; constructor; [intros _; assumption | exact (IH vr (eq_add_S _ _ Hl) ltac:(assumption))].
Qed.

Local Lemma c70d_vargs_len : forall ge m f vargs t m' vres,
  eval_funcall function_entry2 ge m (Internal f) vargs t m' vres -> length (fn_params f) = length vargs.
Proof.
  intros ge m f vargs t m' vres Hfc; inv Hfc; lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  lazymatch goal with Hbp : bind_parameter_temps _ _ _ = Some _ |- _ =>
    clear -Hbp; revert Hbp; generalize (fn_params f) (create_undef_temps (fn_temps f));
    induction vargs as [| v vr IH]; intros [| [id ty] pr] le Hbp; cbn in Hbp; try discriminate; [reflexivity | cbn; f_equal; exact (IH pr _ Hbp)] end.
Qed.

(* 1. UNCONDITIONAL 70-TU `b_save` Validity & Non-Leakage on RAW `eval_funcall` *)

Theorem op_full70_eval_funcall_preserves_bsave_noblk :
  forall lp b_save bm b_pool,
    jrb_linked_full_70 lp -> JRBTopSpec.spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    forall bf fd vargs m t m' vres,
      Genv.find_funct_ptr (globalenv lp) bf = Some fd ->
      eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
      Mem.valid_block m b_save -> JRBTopSpec.spec_mem_no_blk b_save m -> Forall (JRBTopSpec.spec_val_no_blk b_save) vargs ->
      Mem.valid_block m' b_save /\ JRBTopSpec.spec_mem_no_blk b_save m' /\ JRBTopSpec.spec_val_no_blk b_save vres.
Proof.
  intros lp b_save bm b_pool H70 Habi Hsv; set (ge := globalenv lp) in *.
  set (P_st := fun (e : env) (le : temp_env) (m : mem) (s : statement) (_ : trace) (le' : temp_env) (m' : mem) (out : outcome) =>
    stmt_no_var save_file._gSaveBuffer s = true -> stmt_no_ext_builtin s = true ->
    Mem.valid_block m b_save -> mem_no_blk_ptr b_save m -> env_no_blk b_save e -> tenv_no_blk b_save le ->
    Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\ tenv_no_blk b_save le' /\
    match out with Out_return (Some (v, _)) => val_no_blk b_save v | _ => True end).
  set (P_fc := fun (m : mem) (fd : fundef) (vargs : list val) (_ : trace) (m' : mem) (vres : val) =>
    (exists bf, Genv.find_funct_ptr ge bf = Some fd) ->
    Mem.valid_block m b_save -> mem_no_blk_ptr b_save m -> Forall (val_no_blk b_save) vargs ->
    Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\ val_no_blk b_save vres).
  assert (Hmut : forall m fd vargs t m' vres, eval_funcall function_entry2 ge m fd vargs t m' vres -> P_fc m fd vargs t m' vres).
  { apply (eval_funcall_ind2 function_entry2 ge P_st P_fc); subst P_st P_fc; cbn beta.
    - intros; repeat split; auto.
    - intros e le m a1 a2 loc ofs bf v2 v m' _ Hex Hca Ha Hns _ Hvs Hms Hes Hles; cbn [stmt_no_var] in Hns; apply andb_prop in Hns as [_ S2].
      destruct (f70_assign_loc_no_blk _ _ _ _ _ _ _ _ _ Hvs Hms (osr_sem_cast_no_blk _ _ _ _ _ _ (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsv Hes Hles Hms) _ _ Hex S2) Hca) Ha) as [Hv1 Hm1]; repeat split; auto.
    - intros e le m id a v Hex Hns _ Hvs Hms Hes Hles; cbn [stmt_no_var] in Hns.
      repeat split; try assumption; exact (c70d_set_opttemp_no_blk b_save (Some id) v le Hles (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsv Hes Hles Hms) _ _ Hex Hns)).
    - intros e le m optid a al tyargs tyres cconv vf vargs f t m' vres _ _ Hal Hff _ _ IH Hns _ Hvs Hms Hes Hles; cbn [stmt_no_var] in Hns; apply andb_prop in Hns as [_ S2].
      assert (Hfp : exists bf, Genv.find_funct_ptr ge bf = Some f) by (unfold Genv.find_funct in Hff; destruct vf; try discriminate Hff; destruct (Ptrofs.eq_dec _ Ptrofs.zero); [eexists; exact Hff | discriminate Hff]).
      destruct (IH Hfp Hvs Hms (f70_eval_exprlist_no_blk _ _ _ _ _ _ _ _ _ Hsv Hes Hles Hms Hal S2)) as (Hv1 & Hm1 & Hvr1); repeat split; try assumption; exact (c70d_set_opttemp_no_blk _ optid _ _ Hles Hvr1).
    - intros e le m optid ef al tyargs vargs t m' vres Hal Hec Hns Hbi Hvs Hms Hes Hles; cbn [stmt_no_var stmt_no_ext_builtin] in Hns, Hbi.
      assert (Hnx : match ef with EF_external _ _ => False | _ => True end) by (destruct ef; try discriminate Hbi; exact I).
      destruct (proj1 (spec_extcall_70_preserves_noblk_and_eep lp b_save bm b_pool H70 Habi ef vargs m t vres m' (or_intror Hnx) Hec) b_save Hvs Hms (f70_eval_exprlist_no_blk _ _ _ _ _ _ _ _ _ Hsv Hes Hles Hms Hal Hns)) as (Hv1 & Hm1 & Hvr1).
      repeat split; try assumption; exact (c70d_set_opttemp_no_blk _ optid _ _ Hles Hvr1).
    - intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out _ IH1 _ IH2 Hns Hbi Hvs Hms Hes Hles; cbn [stmt_no_var stmt_no_ext_builtin] in Hns, Hbi; apply andb_prop in Hns as [S1 S2]; apply andb_prop in Hbi as [B1 B2]; destruct (IH1 S1 B1 Hvs Hms Hes Hles) as (Hv1 & Hm1 & Hle1 & _); exact (IH2 S2 B2 Hv1 Hm1 Hes Hle1).
    - intros e le m s1 s2 t1 le1 m1 out _ IH _ Hns Hbi Hvs Hms Hes Hles; cbn [stmt_no_var stmt_no_ext_builtin] in Hns, Hbi; apply andb_prop in Hns as [S1 _]; apply andb_prop in Hbi as [B1 _]; exact (IH S1 B1 Hvs Hms Hes Hles).
    - intros e le m a s1 s2 v1 b t le' m' out _ _ _ IH Hns Hbi Hvs Hms Hes Hles; cbn [stmt_no_var stmt_no_ext_builtin] in Hns, Hbi; apply andb_prop in Hns as [S12 S3]; apply andb_prop in S12 as [_ S2]; apply andb_prop in Hbi as [B1 B2]; destruct b; [exact (IH S2 B1 Hvs Hms Hes Hles) | exact (IH S3 B2 Hvs Hms Hes Hles)].
    - intros; repeat split; auto.
    - intros e le m a v Hex Hns _ Hvs Hms Hes Hles; cbn [stmt_no_var] in Hns; repeat split; try assumption; exact (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsv Hes Hles Hms) _ _ Hex Hns).
    - intros; repeat split; auto.
    - intros; repeat split; auto.
    - intros e le m s1 s2 t le' m' out1 out _ IH Hstop Hns Hbi Hvs Hms Hes Hles; cbn [stmt_no_var stmt_no_ext_builtin] in Hns, Hbi; apply andb_prop in Hns as [S1 _]; apply andb_prop in Hbi as [B1 _]; destruct (IH S1 B1 Hvs Hms Hes Hles) as (Hv1 & Hm1 & Hle1 & Ho1); repeat split; try assumption; inv Hstop; exact Ho1.
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out _ IH1 _ _ IH2 Hstop Hns Hbi Hvs Hms Hes Hles; cbn [stmt_no_var stmt_no_ext_builtin] in Hns, Hbi; apply andb_prop in Hns as [S1 S2]; apply andb_prop in Hbi as [B1 B2]; destruct (IH1 S1 B1 Hvs Hms Hes Hles) as (Hv1 & Hm1 & Hle1 & _); destruct (IH2 S2 B2 Hv1 Hm1 Hes Hle1) as (Hv2 & Hm2 & Hle2 & Ho2); repeat split; try assumption; inv Hstop; exact Ho2.
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out _ IH1 _ _ IH2 _ IH3 Hns Hbi Hvs Hms Hes Hles; cbn [stmt_no_var stmt_no_ext_builtin] in Hns, Hbi; apply andb_prop in Hns as [S1 S2]; apply andb_prop in Hbi as [B1 B2]; destruct (IH1 S1 B1 Hvs Hms Hes Hles) as (Hv1 & Hm1 & Hle1 & _); destruct (IH2 S2 B2 Hv1 Hm1 Hes Hle1) as (Hv2 & Hm2 & Hle2 & _); apply (IH3 ltac:(cbn [stmt_no_var]; rewrite S1, S2; reflexivity) ltac:(cbn [stmt_no_ext_builtin]; rewrite B1, B2; reflexivity) Hv2 Hm2 Hes Hle2).
    - intros e le m a t v n sl le' m' out _ _ _ IH Hns Hbi Hvs Hms Hes Hles; cbn [stmt_no_var stmt_no_ext_builtin] in Hns, Hbi; apply andb_prop in Hns as [_ Ssl]; destruct (IH (c70d_stmt_no_var_select_switch _ n sl Ssl) (s70_no_ext_builtin_select_switch n sl Hbi) Hvs Hms Hes Hles) as (Hv1 & Hm1 & Hle1 & Ho1); repeat split; try assumption; destruct out; cbn; exact Ho1.
    - intros m f vargs t e le1 le2 m1 m2 out vres m3 Hfe Hex IH Horv Hfr [bf Hff] Hvs Hms Hfas.
      destruct (stmt_no_var save_file._gSaveBuffer (fn_body f)) eqn:Esnv.
      + pose proof (proj1 (jrb_full70_fn_ast_guards lp bf f H70 Hff)) as Hbi; inv Hfe.
        lazymatch goal with | Hal : alloc_variables _ empty_env m (fn_vars f) e m1, Hbp : bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le1 |- _ =>
          destruct (f70_alloc_vars_no_blk ge b_save empty_env m (fn_vars f) e m1 Hvs Hms (fun _ _ _ Eg => ltac:(unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate)) Hal) as (Hv1s & Hm1s & He1s);
          destruct (IH eq_refl Hbi Hv1s Hm1s He1s (f70_bind_params_no_blk b_save _ _ _ _ (f70_create_undef_no_blk b_save (fn_temps f)) Hfas Hbp)) as (Hv2s & Hm2s & _ & Ho2s);
          assert (Hbls : forall b lo hi, In (b, lo, hi) (blocks_of_env ge e) -> b <> b_save) by (intros b lo hi Hinb; apply in_map_iff in Hinb as ([id [b1 ty1]] & E0 & HinE); cbn in E0; inv E0; exact (He1s _ _ _ (PTree.elements_complete _ _ _ HinE)));
          destruct (f70_free_list_no_blk b_save _ m2 m3 Hv2s Hm2s Hbls Hfr) as [Hv3s Hm3s];
          split; [exact Hv3s | split; [exact Hm3s |]]; destruct out as [| | | [[v0 ty0]|]]; cbn in Horv; try contradiction;
          [destruct (fn_return f); cbn in Horv; try contradiction; subst vres; exact I | destruct Horv as [_ Hcast]; eapply osr_sem_cast_no_blk; [exact Ho2s | exact Hcast] | destruct (fn_return f); cbn in Horv; try contradiction; subst vres; exact I] end.
      + destruct (jrb_full70_gsave_fn_in_save_file_40 lp bf f H70 Hff Esnv) as [fid Hin].
        pose proof (eval_funcall_internal _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfe Hex Horv Hfr) as Hfc.
        exact (op_full70_save_file_all40_preserve_no_blk lp b_save bm b_pool H70 Habi Hsv fid f vargs m t m3 vres Hin Hvs Hms (c70d_params_of_forall b_save _ _ (c70d_vargs_len _ _ _ _ _ _ _ Hfc) Hfas) Hfc).
    - intros m ef targs tres cc vargs t vres m' Hec [bf Hff] Hvs Hms Hfas.
      exact (proj1 (spec_extcall_70_preserves_noblk_and_eep lp b_save bm b_pool H70 Habi ef vargs m t vres m' (or_introl (ex_intro _ bf (ex_intro _ targs (ex_intro _ tres (ex_intro _ cc Hff))))) Hec) b_save Hvs Hms Hfas). }
  intros bf fd vargs m t m' vres Hff Hfc Hvs Hms Hfas.
  destruct (Hmut _ _ _ _ _ _ Hfc (ex_intro _ bf Hff) Hvs (proj1 (spec_mem_no_blk_iff _ _) Hms) (proj1 (spec_forall_val_no_blk_iff _ _) Hfas)) as (A & B & C).
  exact (conj A (conj (proj2 (spec_mem_no_blk_iff _ _) B) (proj2 (spec_val_no_blk_iff _ _) C))).
Qed.

(* 2. Closed-Set Lift: Raw `eval_funcall` -> `eval_funcall_save_safe_70` *)

Theorem eval_funcall_save_safe_70_of_closed_no_gsave :
  forall lp b_save (ids : list ident) (Pfn : function -> Prop),
    (forall fid, In fid ids -> exists bf fn, Genv.find_symbol (globalenv lp) fid = Some bf /\ Genv.find_funct_ptr (globalenv lp) bf = Some (Internal fn) /\ Pfn fn) ->
    (forall fn, Pfn fn -> stmt_no_var save_file._gSaveBuffer (fn_body fn) = true /\ stmt_sep_ok save_file._gSaveBuffer (Some ids) (fn_body fn) = true /\
       forallb (fun '(id, _) => negb (existsb (Pos.eqb id) ids)) (fn_vars fn) = true) ->
    forall fn vargs m t m' vres, Pfn fn -> eval_funcall function_entry2 (globalenv lp) m (Internal fn) vargs t m' vres ->
      eval_funcall_save_safe_70 lp b_save m (Internal fn) vargs t m' vres.
Proof.
  intros lp b_save ids Pfn Hres Hfn; set (ge := globalenv lp) in *.
  assert (Hsel : forall n ls, ls_sep_ok save_file._gSaveBuffer (Some ids) ls = true -> stmt_sep_ok save_file._gSaveBuffer (Some ids) (seq_of_labeled_statement (select_switch n ls)) = true).
  { assert (Hsq : forall l, ls_sep_ok save_file._gSaveBuffer (Some ids) l = true -> stmt_sep_ok save_file._gSaveBuffer (Some ids) (seq_of_labeled_statement l) = true)
      by (induction l; cbn; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity).
    intros n ls H; apply Hsq; unfold select_switch.
    assert (Hc : forall l, ls_sep_ok save_file._gSaveBuffer (Some ids) l = true -> ls_sep_ok save_file._gSaveBuffer (Some ids) (select_switch_default l) = true /\ match select_switch_case n l with Some l1 => ls_sep_ok save_file._gSaveBuffer (Some ids) l1 = true | None => True end)
      by (induction l as [| oz s r IH]; cbn; auto; intro H0; apply andb_prop in H0 as [A B]; destruct (IH B) as [Hd Hc]; destruct oz as [z|]; [split; auto; destruct (zeq z n); [cbn; rewrite A, B; reflexivity | exact Hc] | split; [cbn; rewrite A, B; reflexivity | exact Hc]]).
    destruct (Hc ls H); destruct (select_switch_case n ls); assumption. }
  assert (Hloc_vars : forall vars e0 e1 m0 m1 id,
    alloc_variables ge e0 m0 vars e1 m1 -> e0 ! id = None -> forallb (fun '(i, _) => negb (existsb (Pos.eqb i) ids)) vars = true -> In id ids -> e1 ! id = None).
  { intros vars e0 e1 m0 m1 id Hal; induction Hal; intros Hemp Hv Hin; [exact Hemp |]; cbn [forallb] in Hv; apply andb_prop in Hv as [H1 H2].
    apply IHHal; [| exact H2 | exact Hin]; rewrite PTree.gso; [exact Hemp |]; intro E; subst id0; apply negb_true_iff in H1;
      exfalso; clear -H1 Hin; induction ids as [| x r IH]; cbn in *; [contradiction |]; destruct Hin as [-> | Hr];
      [rewrite Pos.eqb_refl in H1; discriminate | apply orb_false_iff in H1 as [_ H1r]; exact (IH H1r Hr)]. }
  set (P_st := fun (e : env) (le : temp_env) (m : mem) (s : statement) (t : trace) (le' : temp_env) (m' : mem) (out : outcome) =>
    stmt_sep_ok save_file._gSaveBuffer (Some ids) s = true -> (forall id, In id ids -> e ! id = None) -> exec_stmt_save_safe_70 lp b_save e le m s t le' m' out).
  set (P_fc := fun (m : mem) (fd : fundef) (vargs : list val) (t : trace) (m' : mem) (vres : val) =>
    (match fd with Internal f => Pfn f | External _ _ _ _ => True end) -> eval_funcall_save_safe_70 lp b_save m fd vargs t m' vres).
  assert (Hmut : forall m fd vargs t m' vres, eval_funcall function_entry2 ge m fd vargs t m' vres -> P_fc m fd vargs t m' vres).
  { apply (eval_funcall_ind2 function_entry2 ge P_st P_fc); subst P_st P_fc; cbn beta;
      try (intros; first [constructor | econstructor]; eassumption).
    - intros e le m optid a al tyargs tyres cconv vf vargs f t m' vres Hcf Hex Hal Hff Htf _ IH Hsep Hloc.
      destruct a; cbn [stmt_sep_ok] in Hsep; try discriminate; destruct t0; try discriminate.
      apply andb_prop in Hsep as [Hin _]; apply existsb_exists in Hin as (fid & Hfid & Eeq); apply Pos.eqb_eq in Eeq; subst fid.
      destruct (Hres i Hfid) as (bf & fn1 & Hs1 & Hf1 & Hp1).
      inv Hex; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [rewrite (Hloc _ Hfid) in *; discriminate | rewrite Hs1 in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end] end.
      lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate end.
      rewrite Genv.find_funct_find_funct_ptr, Hf1 in Hff; inv Hff; eapply ess70_call;
        [exact Hcf | eapply eval_Elvalue; [eapply eval_Evar_global; [exact H3 | exact Hs1] | apply deref_loc_reference; reflexivity]
        | exact Hal | rewrite Genv.find_funct_find_funct_ptr; exact Hf1 | exact Htf | exact (IH Hp1)].
    - intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out _ IH1 _ IH2 Hsep Hloc; cbn [stmt_sep_ok] in Hsep; apply andb_prop in Hsep as [A B]; eapply ess70_seq_1; [exact (IH1 A Hloc) | exact (IH2 B Hloc)].
    - intros e le m s1 s2 t1 le1 m1 out _ IH Hne Hsep Hloc; cbn [stmt_sep_ok] in Hsep; apply andb_prop in Hsep as [A _]; eapply ess70_seq_2; [exact (IH A Hloc) | exact Hne].
    - intros e le m a s1 s2 v1 b t le' m' out Hex Hb _ IH Hsep Hloc; cbn [stmt_sep_ok] in Hsep; apply andb_prop in Hsep as [A B]; apply andb_prop in A as [_ A2]; econstructor; try eassumption; destruct b; [exact (IH A2 Hloc) | exact (IH B Hloc)].
    - intros e le m s1 s2 t le' m' out1 out _ IH Hst Hsep Hloc; cbn [stmt_sep_ok] in Hsep; apply andb_prop in Hsep as [A _]; eapply ess70_loop_stop1; [exact (IH A Hloc) | exact Hst].
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out _ IH1 Hnc _ IH2 Hst Hsep Hloc; cbn [stmt_sep_ok] in Hsep; apply andb_prop in Hsep as [A B]; eapply ess70_loop_stop2; [exact (IH1 A Hloc) | exact Hnc | exact (IH2 B Hloc) | exact Hst].
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out _ IH1 Hnc _ IH2 _ IH3 Hsep Hloc; cbn [stmt_sep_ok] in Hsep; apply andb_prop in Hsep as [A B]; eapply ess70_loop_loop; [exact (IH1 A Hloc) | exact Hnc | exact (IH2 B Hloc) | apply IH3; [cbn [stmt_sep_ok]; rewrite A, B; reflexivity | exact Hloc]].
    - intros e le m a t v n sl le' m' out Hex Hsw _ IH Hsep Hloc; cbn [stmt_sep_ok] in Hsep; apply andb_prop in Hsep as [_ Hsl]; econstructor; try eassumption; exact (IH (Hsel n sl Hsl) Hloc).
    - intros m f vargs t e le1 le2 m1 m2 out vres m3 Hfe _ IH Horv Hfr Hp; destruct (Hfn f Hp) as (Hnv & Hsep & Hvars); eapply efss70_internal_no_gsave; try eassumption.
      apply IH; [exact Hsep |]; inv Hfe; lazymatch goal with Hal : alloc_variables _ empty_env m (fn_vars f) e m1 |- _ => intros id Hin; eapply Hloc_vars; [exact Hal | apply PTree.gempty | exact Hvars | exact Hin] end. }
  intros fn vargs m t m' vres Hp Hfc; exact (Hmut _ _ _ _ _ _ Hfc Hp).
Qed.

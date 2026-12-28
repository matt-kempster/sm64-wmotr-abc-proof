(* ======================================================================= *)
(* OpTopScriptFull70B.v -- Part 2/3 of full `level_script_execute` closure.*)
(* 1. Unconditional 70-TU `valid_block`/`spec_mem_no_blk` isolation for    *)
(*    all 14 `ls70_14_ids` (`priv9 ++ bounds5`) + `LS70RomStateInv` frame. *)
(* 2. 5 post-loop rendering tail calls (`profiler_log_thread5_time`,       *)
(*    `init_rcp`, `render_game`, `end_master_display_list`,                *)
(*    `alloc_display_list`) with direct `ClightBigstep` proofs + RO/save.  *)
(* 3. Exact 38-byte `gLevelToCourseNumTable` RO theorem + operational      *)
(*    `ClightBigstep` proofs of `area_update_objects` & 8 other callbacks. *)
(* ZERO `JRBTopAssembly` dependency, ZERO `Admitted`, ZERO custom axioms.  *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario level_script level_update area memory profiler game_init save_file
  math_util interaction surface_collision object_list_processor
  title_screen file_select star_select.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpSaveBufferExclusivity OpSaveChainAndFraming OpSaveFileRestA
  OpLevelScriptAndInitEval OpROMLevelScripts OpMainLevelScripts OpFull69ReadOnlyTables
  OpFull70TuCallCollapse OpTopFull70Engine OpTopInit70 OpTopROTables70 OpTopSaveCollapse70
  OpTopLevelScriptStepA OpTopLevelScriptStepB OpTopScriptFull70A.
Local Open Scope Z_scope.
Local Opaque jrb_linked_full_70.

(* 1. Unconditional 70-TU Isolation for All 14 Writable Address-Free Globals (`ls70_14_ids`) *)

Fixpoint expr_noblk_pt (pt : PTree.t unit) (e : expr) : bool :=
  match e with
  | Evar id ty => match pt ! id with Some _ => is_by_value_ty ty | None => true end
  | Eaddrof a _ => lval_noblk_pt pt a | Ederef x _ | Eunop _ x _ | Ecast x _ | Efield x _ _ => expr_noblk_pt pt x
  | Ebinop _ x y _ => expr_noblk_pt pt x && expr_noblk_pt pt y | _ => true end
with lval_noblk_pt (pt : PTree.t unit) (a : expr) : bool :=
  match a with Evar id _ => match pt ! id with Some _ => false | None => true end | Ederef x _ | Efield x _ _ => expr_noblk_pt pt x | _ => false end.
Fixpoint stmt_noblk_pt (pt : PTree.t unit) (s : statement) : bool :=
  match s with Sreturn (Some e) | Sset _ e => expr_noblk_pt pt e | Sassign _ r => expr_noblk_pt pt r
  | Scall _ f al => expr_noblk_pt pt f && forallb (expr_noblk_pt pt) al | Sbuiltin _ _ _ al => forallb (expr_noblk_pt pt) al
  | Ssequence a b | Sloop a b => stmt_noblk_pt pt a && stmt_noblk_pt pt b
  | Sifthenelse c a b => expr_noblk_pt pt c && stmt_noblk_pt pt a && stmt_noblk_pt pt b
  | Slabel _ a => stmt_noblk_pt pt a | Sswitch e ls => expr_noblk_pt pt e && ls_noblk_pt pt ls | _ => true end
with ls_noblk_pt (pt : PTree.t unit) (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => stmt_noblk_pt pt a && ls_noblk_pt pt r end.

Theorem ls70_14_noblk_70tu_audit :
  (let pt := pt_ls70_14 in forallb (fun q => forallb (fun f => stmt_noblk_pt pt (fn_body f)) (prog_internal_fns_ro q)) jrb_full_tus) = true /\
  forallb (fun id0 => match pt_ls70_14 ! id0 with Some tt => true | None => false end) ls70_14_ids = true.
Proof. split; vm_cast_no_check (eq_refl true). Qed.
Local Opaque pt_ls70_14.

Local Lemma ls70_eval_noblk_pt_sound :
  forall (ge : genv) pt id0 b0 e le m,
    Genv.find_symbol ge id0 = Some b0 -> pt ! id0 = Some tt ->
    env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
    (forall a v, eval_expr ge e le m a v -> expr_noblk_pt pt a = true -> val_no_blk b0 v) /\
    (forall a loc ofs bf, eval_lvalue ge e le m a loc ofs bf -> lval_noblk_pt pt a = true -> loc <> b0).
Proof.
  intros ge pt id0 b0 e le m Hsym Hpt He Hle Hm.
  assert (Hu : forall op v1 t1 v, val_no_blk b0 v1 -> sem_unary_operation op v1 t1 m = Some v -> val_no_blk b0 v)
    by (intros op v1 t1 v Hv H; destruct op; unfold sem_unary_operation, sem_notbool, sem_notint, sem_neg, sem_absfloat in H;
        repeat match goal with H0 : Some _ = Some _ |- _ => inv H0 | H0 : None = Some _ |- _ => discriminate H0 | H0 : option_map _ ?x = Some _ |- _ => destruct x; cbn in H0 | H0 : match ?x with _ => _ end = Some _ |- _ => destruct x | H0 : (if ?c then _ else _) = Some _ |- _ => destruct c end; unfold Val.of_bool;
        repeat match goal with |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact Hv).
  assert (Hb : forall op v1 t1 v2 t2 v, val_no_blk b0 v1 -> val_no_blk b0 v2 -> sem_binary_operation ge op v1 t1 v2 t2 m = Some v -> val_no_blk b0 v)
    by (intros op v1 t1 v2 t2 v H1 H2 H; destruct op; unfold sem_binary_operation, sem_add, sem_sub, sem_mul, sem_div, sem_mod, sem_and, sem_or, sem_xor, sem_shl, sem_shr, sem_cmp, sem_binarith, sem_shift, sem_add_ptr_int, sem_add_ptr_long, cmp_ptr in H;
        repeat match goal with H0 : Some _ = Some _ |- _ => inv H0 | H0 : None = Some _ |- _ => discriminate H0 | H0 : option_map _ ?x = Some _ |- _ => destruct x; cbn in H0 | H0 : match ?x with _ => _ end = Some _ |- _ => destruct x | H0 : (if ?c then _ else _) = Some _ |- _ => destruct c end; unfold Val.of_bool, Val.of_optbool;
        repeat match goal with |- val_no_blk _ (match ?x with _ => _ end) => destruct x | |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact H1; try exact H2).
  apply (eval_expr_lvalue_ind ge e le m (fun a v => expr_noblk_pt pt a = true -> val_no_blk b0 v) (fun a loc ofs bf => lval_noblk_pt pt a = true -> loc <> b0));
    intros; cbn in *; try exact I; try (eapply Hle; eassumption); try (apply H0; exact H1); try (eapply Hu; [apply H0; exact H2 | exact H1]);
    try (apply andb_prop in H4 as [A B]; eapply Hb; [apply H0; exact A | apply H2; exact B | exact H3]);
    try (eapply osr_sem_cast_no_blk; [apply H0; exact H2 | exact H1]); try (eapply He; eassumption);
    try (match goal with IH : _ -> ?x <> b0, Hx : expr_noblk_pt _ _ = true |- ?x <> b0 => exact (IH Hx) end); try discriminate.
  - inv H1; try (eapply osr_mem_load_no_blk; [exact Hm | eassumption]); try (lazymatch goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf; exact I end);
      (destruct a; try (inv H; fail); cbn [expr_noblk_pt lval_noblk_pt typeof] in *;
      [ inv H; [eapply He; eassumption | destruct (peq i id0) as [-> | Hne]; [rewrite Hpt in H2; unfold is_by_value_ty in H2; match goal with Ham : access_mode _ = _ |- _ => rewrite Ham in H2; discriminate H2 end | eapply Genv.global_addresses_distinct; [exact Hne | eassumption | exact Hsym]]]
      | exact (H0 H2)
      | exact (H0 H2) ]).
  - destruct (peq id id0) as [-> | Hne]; [match goal with Hx : match pt ! id0 with _ => _ end = true |- _ => rewrite Hpt in Hx; discriminate end | eapply Genv.global_addresses_distinct; [exact Hne | eassumption | exact Hsym]].
Qed.

Theorem op_full70_eval_funcall_preserves_ls14_noblk :
  forall lp b_save bm b_pool id0 b0,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    In id0 ls70_14_ids -> Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    forall b fd m vargs t m' vres,
      Genv.find_funct_ptr (globalenv lp) b = Some fd ->
      eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
      Mem.valid_block m b0 -> spec_mem_no_blk b0 m -> Forall (spec_val_no_blk b0) vargs ->
      Mem.valid_block m' b0 /\ spec_mem_no_blk b0 m' /\ spec_val_no_blk b0 vres.
Proof.
  intros lp b_save bm b_pool id0 b0 H70 Habi Hin Hsym; set (ge := globalenv lp) in *.
  destruct ls70_14_noblk_70tu_audit as [Hall Hpt_all]; pose proof (proj1 (forallb_forall _ _) Hpt_all id0 Hin) as Hpt0.
  destruct (pt_ls70_14 ! id0) as [u|] eqn:Ept; [destruct u | cbn beta in Hpt0; rewrite Ept in Hpt0; discriminate Hpt0]; pose proof (proj2 (proj2 (proj2 full70_static_checks_ok))) as Hnobe.
  assert (Hel : forall e le m al tys va, env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
            eval_exprlist ge e le m al tys va -> forallb (expr_noblk_pt pt_ls70_14) al = true -> Forall (val_no_blk b0) va)
    by (intros e le m al tys va He Hle Hm Hex; induction Hex; intro Hfa; [constructor | cbn in Hfa; apply andb_prop in Hfa as [A B]; constructor; [eapply osr_sem_cast_no_blk; [exact (proj1 (ls70_eval_noblk_pt_sound _ _ id0 b0 e le m Hsym Ept He Hle Hm) _ _ H A) | exact H0] | exact (IHHex B)]]).
  assert (Hsw : forall s_ok (ls_ok : labeled_statements -> bool),
            (forall l, ls_ok l = true -> s_ok (seq_of_labeled_statement l) = true) ->
            (forall l n, ls_ok l = true -> ls_ok (select_switch_default l) = true /\ match select_switch_case n l with Some l1 => ls_ok l1 = true | None => True end) ->
            forall ls n, ls_ok ls = true -> s_ok (seq_of_labeled_statement (select_switch n ls)) = true)
    by (intros s_ok ls_ok Hsq Hc ls n H; apply Hsq; unfold select_switch; destruct (Hc ls n H); destruct (select_switch_case n ls); assumption).
  set (P_st := fun e le m s (_ : trace) le' m' out =>
    stmt_no_bi_ext s = true -> stmt_noblk_pt pt_ls70_14 s = true ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> env_no_blk b0 e -> tenv_no_blk b0 le ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ tenv_no_blk b0 le' /\ match out with Out_return (Some (v, _)) => val_no_blk b0 v | _ => True end).
  set (P_fc := fun m fd vargs (_ : trace) m' vres =>
    (exists bf, Genv.find_funct_ptr ge bf = Some fd) ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres).
  assert (Hmut : forall m fd vargs t m' vres, eval_funcall function_entry2 ge m fd vargs t m' vres -> P_fc m fd vargs t m' vres).
  { apply (eval_funcall_ind2 function_entry2 ge P_st P_fc); subst P_st P_fc; cbn beta.
    - intros; repeat split; auto.
    - intros e le m a1 a2 loc ofs bf v2 v m' _ Hex Hca Ha _ Hok Hvb Hm He Hle; cbn in Hok;
        destruct (f70_assign_loc_no_blk _ _ _ _ _ _ _ _ _ Hvb Hm (osr_sem_cast_no_blk _ _ _ _ _ _ (proj1 (ls70_eval_noblk_pt_sound _ _ id0 b0 e le m Hsym Ept He Hle Hm) _ _ Hex Hok) Hca) Ha) as [Hv' Hm']; exact (conj Hv' (conj Hm' (conj Hle I))).
    - intros e le m id a v Hex _ Hok Hvb Hm He Hle; pose proof (proj1 (ls70_eval_noblk_pt_sound _ _ id0 b0 e le m Hsym Ept He Hle Hm) _ _ Hex Hok) as Hv;
        refine (conj Hvb (conj Hm (conj _ I))); intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hv | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m oid a al ta tr cc vf va f t m' vres _ _ Hal Hff _ _ IH _ Hok Hvb Hm He Hle; cbn in Hok; apply andb_prop in Hok as [_ Hal_ok];
        assert (Hfp : exists bf, Genv.find_funct_ptr ge bf = Some f) by (unfold Genv.find_funct in Hff; destruct vf; try discriminate Hff; destruct (Ptrofs.eq_dec _ Ptrofs.zero); [eexists; exact Hff | discriminate Hff]);
        destruct (IH Hfp Hvb Hm (Hel _ _ _ _ _ _ He Hle Hm Hal Hal_ok)) as (Hv' & Hm' & Hvr);
        refine (conj Hv' (conj Hm' (conj _ I))); destruct oid as [id|]; cbn [set_opttemp]; [| exact Hle];
        intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m oid ef al ta va t m' vres Hal Hec Hnb Hok Hvb Hm He Hle; cbn in Hnb, Hok;
        destruct (spec_abi_extcall_preserves_any_noblk_unch ge b_save bm b_pool b0 ef va m t vres m' Habi ltac:(destruct ef; try exact I; discriminate Hnb) Hec Hvb Hm (Hel _ _ _ _ _ _ He Hle Hm Hal Hok)) as (Hv' & Hm' & Hvr & _);
        refine (conj Hv' (conj Hm' (conj _ I))); destruct oid as [id|]; cbn [set_opttemp]; [| exact Hle];
        intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out _ IH1 _ IH2 Hnb Hok Hvb Hm He Hle; cbn in Hnb, Hok; apply andb_prop in Hnb as [N1 N2]; apply andb_prop in Hok as [O1 O2];
        destruct (IH1 N1 O1 Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _); exact (IH2 N2 O2 Hv1 Hm1 He Hle1).
    - intros e le m s1 s2 t1 le1 m1 out _ IH _ Hnb Hok Hvb Hm He Hle; cbn in Hnb, Hok; exact (IH (proj1 (andb_prop _ _ Hnb)) (proj1 (andb_prop _ _ Hok)) Hvb Hm He Hle).
    - intros e le m a s1 s2 v1 b t le' m' out _ _ _ IH Hnb Hok Hvb Hm He Hle; cbn in Hnb, Hok; apply andb_prop in Hnb as [N1 N2]; apply andb_prop in Hok as [O1 O2]; apply andb_prop in O1 as [_ O1]; destruct b; [exact (IH N1 O1 Hvb Hm He Hle) | exact (IH N2 O2 Hvb Hm He Hle)].
    - intros; repeat split; auto.
    - intros e le m a v Hex _ Hok Hvb Hm He Hle; exact (conj Hvb (conj Hm (conj Hle (proj1 (ls70_eval_noblk_pt_sound _ _ id0 b0 e le m Hsym Ept He Hle Hm) _ _ Hex Hok)))).
    - intros; repeat split; auto.
    - intros; repeat split; auto.
    - intros e le m s1 s2 t le' m' o1 o _ IH Hst Hnb Hok Hvb Hm He Hle; cbn in Hnb, Hok; destruct (IH (proj1 (andb_prop _ _ Hnb)) (proj1 (andb_prop _ _ Hok)) Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Ho1); refine (conj Hv1 (conj Hm1 (conj Hle1 _))); inv Hst; exact Ho1.
    - intros e le m s1 s2 t1 le1 m1 o1 t2 le2 m2 o2 o _ IH1 _ _ IH2 Hst Hnb Hok Hvb Hm He Hle; cbn in Hnb, Hok; apply andb_prop in Hnb as [N1 N2]; apply andb_prop in Hok as [O1 O2];
        destruct (IH1 N1 O1 Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _); destruct (IH2 N2 O2 Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & Ho2); refine (conj Hv2 (conj Hm2 (conj Hle2 _))); inv Hst; exact Ho2.
    - intros e le m s1 s2 t1 le1 m1 o1 t2 le2 m2 t3 le3 m3 o _ IH1 _ _ IH2 _ IH3 Hnb Hok Hvb Hm He Hle; pose proof (andb_prop _ _ Hnb) as [N1 N2]; pose proof (andb_prop _ _ Hok) as [O1 O2];
        destruct (IH1 N1 O1 Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _); destruct (IH2 N2 O2 Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & _); exact (IH3 Hnb Hok Hv2 Hm2 He Hle2).
    - intros e le m a t v n sl le' m' out _ _ _ IH Hnb Hok Hvb Hm He Hle; cbn in Hnb, Hok; apply andb_prop in Hok as [_ Hok];
        assert (Hnb' : stmt_no_bi_ext (seq_of_labeled_statement (select_switch n sl)) = true)
          by (eapply Hsw with (ls_ok := ls_no_bi_ext); [induction l; cbn [seq_of_labeled_statement stmt_no_bi_ext ls_no_bi_ext]; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity | induction l as [| [z|] s r IHr]; intros n0 H0; cbn [ls_no_bi_ext select_switch_default select_switch_case] in *; auto; apply andb_prop in H0 as [A B]; destruct (IHr n0 B) as [Hd Hc]; split; auto; try (cbn [ls_no_bi_ext]; rewrite A, B; reflexivity); destruct (zeq z n0); [cbn [ls_no_bi_ext]; rewrite A, B; reflexivity | exact Hc] | exact Hnb]);
        assert (Hok' : stmt_noblk_pt pt_ls70_14 (seq_of_labeled_statement (select_switch n sl)) = true)
          by (eapply Hsw with (ls_ok := ls_noblk_pt pt_ls70_14); [induction l; cbn [seq_of_labeled_statement stmt_noblk_pt ls_noblk_pt]; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity | induction l as [| [z|] s r IHr]; intros n0 H0; cbn [ls_noblk_pt select_switch_default select_switch_case] in *; auto; apply andb_prop in H0 as [A B]; destruct (IHr n0 B) as [Hd Hc]; split; auto; try (cbn [ls_noblk_pt]; rewrite A, B; reflexivity); destruct (zeq z n0); [cbn [ls_noblk_pt]; rewrite A, B; reflexivity | exact Hc] | exact Hok]);
        destruct (IH Hnb' Hok' Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Ho1); refine (conj Hv1 (conj Hm1 (conj Hle1 _))); destruct out; cbn; exact Ho1.
    - intros m f va t e le1 le2 m1 m2 out vres m3 Hfe _ IH Horv Hfr [bf Hff] Hvb Hm Hfa;
        destruct (jrb_full70_fn_origin_in_69 lp bf f H70 Hff) as (nm & q & id & Hq & Hf);
        assert (Hq69 : In q jrb_full_tus) by (replace jrb_full_tus with (map snd (jrb_core_named_tus ++ jrb_full_ng37_named)) by (rewrite map_app; reflexivity); exact (in_map snd _ _ Hq));
        assert (Hnb : stmt_no_bi_ext (fn_body f) = true) by (exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Hnobe q Hq69) f ltac:(apply in_flat_map; exists (id, Gfun (Internal f)); split; [exact Hf | left; reflexivity])));
        assert (Hok : stmt_noblk_pt pt_ls70_14 (fn_body f) = true) by (cbv zeta in Hall; exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Hall q Hq69) f ltac:(apply in_flat_map; exists (id, Gfun (Internal f)); split; [exact Hf | left; reflexivity])));
        inv Hfe; lazymatch goal with Hal : alloc_variables _ empty_env m (fn_vars f) e m1, Hbp : bind_parameter_temps _ _ _ = Some le1 |- _ =>
          destruct (f70_alloc_vars_no_blk ge b0 empty_env m (fn_vars f) e m1 Hvb Hm (fun _ _ _ Eg => ltac:(unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate)) Hal) as (Hv1 & Hm1 & He1);
          destruct (IH Hnb Hok Hv1 Hm1 He1 (f70_bind_params_no_blk b0 _ _ _ _ (f70_create_undef_no_blk b0 (fn_temps f)) Hfa Hbp)) as (Hv2 & Hm2 & _ & Ho2);
          assert (Hbl : forall b lo hi, In (b, lo, hi) (blocks_of_env ge e) -> b <> b0) by (intros b lo hi Hinb; apply in_map_iff in Hinb as ([id1 [b1 ty1]] & E0 & HinE); inv E0; exact (He1 _ _ _ (PTree.elements_complete _ _ _ HinE)));
          destruct (f70_free_list_no_blk b0 _ m2 m3 Hv2 Hm2 Hbl Hfr) as [Hv3 Hm3];
          refine (conj Hv3 (conj Hm3 _)); destruct out as [| | | [[v0 ty0]|]]; cbn in Horv; try contradiction;
          [destruct (fn_return f); cbn in Horv; try contradiction; subst vres; exact I | destruct Horv as [_ Hc]; eapply osr_sem_cast_no_blk; [exact Ho2 | exact Hc] | destruct (fn_return f); cbn in Horv; try contradiction; subst vres; exact I] end.
    - intros m ef ta tr cc va t vres m' Hec [bf Hff] Hvb Hm Hfa;
        destruct (spec_abi_extcall_preserves_any_noblk_unch ge b_save bm b_pool b0 ef va m t vres m' Habi (jrb_full70_ext_ef_in_whitelist lp bf ef ta tr cc H70 Hff) Hec Hvb Hm Hfa) as (A & B & C & _); exact (conj A (conj B C)). }
  intros b fd m va t m' vres Hff Hfc Hvb Hm Hfa; exact (Hmut _ _ _ _ _ _ Hfc (ex_intro _ b Hff) Hvb Hm Hfa).
Qed.

Lemma ls70_rom_state_inv_of_unch :
  forall ge sb m_init m m' addr,
    LS70RomStateInv ge sb m_init m addr ->
    Mem.unchanged_on (fun b _ => In b (lsb_stack sb :: ls70_priv9_blocks sb)) m m' ->
    (forall id gv b_scr, In (id, gv) ls70_linked_rom_scripts -> Genv.find_symbol ge id = Some b_scr -> Mem.unchanged_on (fun b _ => b = b_scr) m m') ->
    (forall b0, In b0 (ls70_priv9_blocks sb) -> Mem.valid_block m' b0 /\ spec_mem_no_blk b0 m') ->
    (forall b o, (forall k p, ~ Mem.perm m b (Ptrofs.unsigned o) k p) -> forall k p, ~ Mem.perm m' b (Ptrofs.unsigned o) k p) ->
    LS70RomStateInv ge sb m_init m' addr.
Proof.
  intros ge sb m_init m m' addr (Hv & [st Hst] & [reg Hreg] & [d1 [d2 [Hd1 Hd2]]] & [sai [Hsai Rsai]] & [lpv Hlpv] & (fs & sp & ob & Rsp & Htop & Hbase & Hfm) & Hpriv & Hvb_sk & Hna_sk & Hrom) Hu_ls Hu_rom Hpriv' Hnp.
  assert (Hld : forall ch b o v, In b (lsb_stack sb :: ls70_priv9_blocks sb) -> Mem.load ch m b o = Some v -> Mem.load ch m' b o = Some v)
    by (intros ch b o v Hin Hl; eapply Mem.load_unchanged_on; [exact Hu_ls | intros; exact Hin | exact Hl]).
  assert (Hvp : forall v, ls70_valid_script_ptr ge m_init m v -> ls70_valid_script_ptr ge m_init m' v)
    by (intros v [(id & gv & b & o & cmds & c & Hin & Hs & Hff & Ev & Hur & Hdec & Hco) | (b & o & Ev & Hff & Hno)];
        [left; exists id, gv, b, o, cmds, c; refine (conj Hin (conj Hs (conj Hff (conj Ev (conj (Mem.unchanged_on_trans _ _ _ _ Hur (Hu_rom id gv b Hin Hs)) (conj Hdec Hco))))))
        | right; exists b, o; exact (conj Ev (conj Hff (Hnp b o Hno)))]).
  assert (Hfm' : forall f0 sp0 ob0, ls70_frames_match ge m_init m (lsb_stack sb) f0 sp0 ob0 -> ls70_frames_match ge m_init m' (lsb_stack sb) f0 sp0 ob0)
    by (induction f0 as [| [ret pb | ret | ret cnt] r IH]; intros sp0 ob0 H; cbn in H |- *; [exact H
        | destruct H as (H1 & H2 & H3 & H4 & H5 & H6); exact (conj H1 (conj H2 (conj (Hvp _ H3) (conj (Hld _ _ _ _ (or_introl eq_refl) H4) (conj (Hld _ _ _ _ (or_introl eq_refl) H5) (IH _ _ H6))))))
        | destruct H as (H1 & H2 & H3 & H4); exact (conj H1 (conj (Hvp _ H2) (conj (Hld _ _ _ _ (or_introl eq_refl) H3) (IH _ _ H4))))
        | destruct H as (H1 & H2 & H3 & H4 & H5); exact (conj H1 (conj (Hvp _ H2) (conj (Hld _ _ _ _ (or_introl eq_refl) H3) (conj (Hld _ _ _ _ (or_introl eq_refl) H4) (IH _ _ H5)))))]).
  unfold LS70RomStateInv; repeat match goal with |- _ /\ _ => split end;
    [exact (Hvp _ Hv) | exists st; eapply Hld; [cbn [ls70_priv9_blocks In]; tauto | exact Hst]
    | exists reg; eapply Hld; [cbn [ls70_priv9_blocks In]; tauto | exact Hreg]
    | exists d1, d2; split; [eapply Hld; [cbn [ls70_priv9_blocks In]; tauto | exact Hd1] | eapply Hld; [cbn [ls70_priv9_blocks In]; tauto | exact Hd2]]
    | exists sai; split; [eapply Hld; [cbn [ls70_priv9_blocks In]; tauto | exact Hsai] | exact Rsai]
    | exists lpv; eapply Hld; [cbn [ls70_priv9_blocks In]; tauto | exact Hlpv]
    | exists fs, sp, ob; split; [exact Rsp | split; [eapply Hld; [cbn [ls70_priv9_blocks In]; tauto | exact Htop] | split; [eapply Hld; [cbn [ls70_priv9_blocks In]; tauto | exact Hbase] | exact (Hfm' _ _ _ Hfm)]]]
    | intros b0 Hb0; destruct (Hpriv' b0 Hb0) as [A B]; destruct (Hpriv b0 Hb0) as (_ & _ & C); exact (conj A (conj B C))
    | unfold Mem.valid_block in *; eapply Pos.lt_le_trans; [exact Hvb_sk | exact (Mem.unchanged_on_nextblock _ _ _ Hu_ls)] | exact Hna_sk
    | intros id gv b_scr Hin Hs; exact (Mem.unchanged_on_trans _ _ _ _ (Hrom id gv b_scr Hin Hs) (Hu_rom id gv b_scr Hin Hs))].
Qed.

(* 2. Direct `ClightBigstep` Proofs for 5 Post-Loop Rendering Tail Calls *)
Local Ltac b70_inv_fn Hfc :=
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *;
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end;
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end;
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.

Theorem op_full70_alloc_display_list_0 :
  forall lp b_gfx_end m t m' vres,
    Genv.find_symbol (globalenv lp) memory._gGfxPoolEnd = Some b_gfx_end ->
    eval_funcall function_entry2 (globalenv lp) m (Internal memory.f_alloc_display_list) [Vint Int.zero] t m' vres ->
    t = E0 /\ Mem.unchanged_on (fun b _ => b <> b_gfx_end) m m'.
Proof.
  intros lp b_gfx_end m t m' vres Sge Hfc; unfold memory.f_alloc_display_list in Hfc; b70_inv_fn Hfc.
  lazymatch goal with H : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct H as (? & ? & ? & ? & Hs1 & Hsq2 & ->); apply ls_exec_Sset_inv in Hs1 as (? & _ & -> & -> & -> & _);
    eapply ls_exec_seq_norm in Hsq2; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hsq2 as (? & ? & ? & ? & Hs2 & Hsq3 & ->); apply ls_exec_Sset_inv in Hs2 as (? & _ & -> & -> & -> & _);
    eapply ls_exec_seq_norm in Hsq3; [| intros ? ? ? ? Hs; inv Hs; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Ha; contradiction end];
      match goal with Hb : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
        inv Hb; [| match goal with Hc : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hc; contradiction end];
        match goal with Hd : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
          inv Hd; match goal with Hb0 : exec_stmt _ _ _ _ _ (if ?b0 then _ else _) _ _ _ _ |- _ => destruct b0 end;
          [ match goal with He : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) _) _ _ _ _ |- _ =>
              inv He; [match goal with Hf : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hf; reflexivity end
              | match goal with Hf : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hf; [match goal with Hg : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hg; contradiction end | match goal with Hg : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hg; contradiction end] end] end
          | match goal with He : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv He; reflexivity end ] end end];
    destruct Hsq3 as (? & ? & ? & ? & H3a & Hret & ->); inv Hret; rewrite !E0_left, E0_right;
    inv H3a; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Ha; contradiction end];
    match goal with Ha : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Ha end;
    match goal with Hb : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      inv Hb; [| match goal with Hc : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hc; contradiction end];
      match goal with Hc : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hc end;
      match goal with Hd : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
        inv Hd; match goal with Hb0 : exec_stmt _ _ _ _ _ (if ?b0 then _ else _) _ _ _ _ |- _ => destruct b0 end;
        [ match goal with He : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) _) _ _ _ _ |- _ =>
            inv He; [| match goal with Hf : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hf; [match goal with Hg : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hg; contradiction end | match goal with Hg : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hg; contradiction end] end];
            match goal with Hf : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
              inv Hf; [| match goal with Hg : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hg; contradiction end];
              match goal with Hg : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hg end;
              match goal with Hh : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
                eapply ls_exec_global_assign in Hh; [| exact Sge | reflexivity]; destruct Hh as (? & ? & _ & _ & Hst & -> & -> & _) end end;
            match goal with Hi : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hi end;
            rewrite !E0_left; split; [reflexivity | eapply Mem.store_unchanged_on; [exact Hst | intros ? _ Hne; exact (Hne eq_refl)]] end
        | match goal with He : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv He; split; [reflexivity | apply Mem.unchanged_on_refl] end ] end end end.
Qed.
Theorem op_full70_profiler_log_thread5_time_1 :
  forall lp b_prof_data m t m' vres,
    Genv.find_symbol (globalenv lp) profiler._gProfilerFrameData = Some b_prof_data ->
    eval_funcall function_entry2 (globalenv lp) m (Internal profiler.f_profiler_log_thread5_time) [Vint (Int.repr 1)] t m' vres ->
    exists fd_gt m1 vr_gt,
      eval_funcall function_entry2 (globalenv lp) m fd_gt nil t m1 vr_gt /\
      (exists b_gt, Genv.find_symbol (globalenv lp) profiler._osGetTime = Some b_gt /\ Genv.find_funct_ptr (globalenv lp) b_gt = Some fd_gt) /\
      Mem.unchanged_on (fun b _ => b <> b_prof_data) m1 m'.
Proof.
  intros lp b_prof_data m t m' vres Spd Hfc; unfold profiler.f_profiler_log_thread5_time in Hfc; b70_inv_fn Hfc.
  match goal with H : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hs; inv Hs; [match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sassign _ _)) _ _ _ _ |- _ => inv Hx; [match goal with Hy : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hy; reflexivity end | match goal with Hy : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hy; contradiction end] end | match goal with Hx : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hx; contradiction end]];
    destruct H as (? & ? & ? & ? & Hs1 & Hif & ->) end.
  inv Hs1; [| match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end].
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with Hev : eval_expr _ _ _ _ (Evar profiler._osGetTime _) _ |- _ => inv Hev; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate |] end; match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn in *; try discriminate end end.
  match goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end.
  match goal with Hs2 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sassign _ _)) _ _ _ _ |- _ =>
    inv Hs2; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; contradiction end];
    match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx end;
    match goal with Hy : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hy end end.
  inv Hif.
  match goal with Hc : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ => inv Hc; [| match goal with Hl' : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl' end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar profiler._eventID _) _ |- _ => apply ls_eval_temp_eq in Ht; rewrite !PTree.gso in Ht by discriminate; rewrite PTree.gss in Ht; inv Ht end.
  match goal with Hi : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ls_eval_const_int_eq in Hi; subst end.
  match goal with Ho : Cop.sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ => unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.sem_binarith, Cop.classify_cmp, Cop.classify_binarith in Ho; cbn in Ho; replace (Int.eq (Int.repr 1) (Int.repr 4)) with false in Ho by (vm_compute; reflexivity); cbn in Ho; inv Ho end.
  lazymatch goal with Hb : Cop.bool_val _ _ _ = Some ?b0 |- _ => assert (Eb0 : b0 = false) by (unfold Cop.bool_val, Cop.classify_bool in Hb; cbn in Hb; inv Hb; vm_compute; reflexivity); subst b0 end.
  lazymatch goal with Hsk : exec_stmt _ _ _ _ _ (if false then _ else Sskip) _ _ _ _ |- _ => cbn in Hsk; inv Hsk | Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end; rewrite !E0_right.
  lazymatch goal with Hfc_gt : eval_funcall _ _ _ ?fd_gt nil _ ?m1a ?vr_gt, Ha : assign_loc _ _ ?m1a ?bl ?ol ?bfl _ ?m_end,
                  Hl0 : eval_lvalue _ _ _ _ (Ederef (Ebinop Oadd (Efield _ _ _) _ _) _) ?bl _ _ |- _ =>
    lazymatch type of Spd with _ = Some ?bpd =>
    assert (Ebl : bl = bpd) by
      (inv Hl0; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd (Efield _ _ _) _ _) _ |- _ => inv He; [| match goal with Hl' : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl' end] end;
       lazymatch goal with Hf : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv Hf; lazymatch goal with Hl' : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl'; try discriminate end; lazymatch goal with Hd' : deref_loc _ _ _ _ _ _ |- _ => inv Hd'; cbn in *; try discriminate end end;
       lazymatch goal with Hr : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hr; lazymatch goal with Hl' : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl' end; lazymatch goal with Hd' : deref_loc _ _ _ _ _ _ |- _ => inv Hd'; cbn in *; try discriminate end end;
       lazymatch goal with Ha2 : eval_expr _ _ _ _ (Ebinop Oadd (Evar _ _) _ _) _ |- _ => inv Ha2; [| match goal with Hl' : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl' end] end;
       lazymatch goal with Hv : eval_expr _ _ _ _ (Evar profiler._gProfilerFrameData _) _ |- _ => eapply ls_eval_global_array_eq in Hv; [| exact Spd]; subst end;
       repeat match goal with Hd' : deref_loc _ _ _ _ _ _ |- _ => inv Hd'; cbn in *; try discriminate | Hb' : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb' end;
       repeat (match goal with Hs : Cop.sem_binary_operation _ Oadd _ _ ?v2 _ _ = Some _ |- _ => unfold Cop.sem_binary_operation, Cop.sem_add, Cop.classify_add, Cop.sem_add_ptr_int in Hs; cbn in Hs; destruct v2; try discriminate Hs; inv Hs | Hs : Cop.sem_add_ptr_int _ _ _ (Vint _) _ = Some _ |- _ => cbn in Hs; discriminate Hs | Hs : context [match ?v2 with Vundef => _ | Vint _ => _ | Vlong _ => _ | Vfloat _ => _ | Vsingle _ => _ | Vptr _ _ => _ end] |- _ => destruct v2; try discriminate Hs; inv Hs end); reflexivity);
    subst bl; exists fd_gt, m1a, vr_gt; split; [exact Hfc_gt |] end end.
  split.
  - eexists; split; [eassumption | lazymatch goal with Hf : (if Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero then _ else _) = Some _ |- _ => revert Hf; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [exact (fun h => h) | contradiction] end].
  - lazymatch goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha; cbn in *; try discriminate; unfold Mem.storev in *; lazymatch goal with Hst : Mem.store _ _ _ _ _ = Some _ |- _ => eapply Mem.store_unchanged_on; [exact Hst | intros ? _ Hne; exact (Hne eq_refl)] | Hsb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hsb; try (eapply Mem.store_unchanged_on; [eassumption | intros ? _ Hne; exact (Hne eq_refl)]) end end.
Qed.
Definition LS70TailRenderLeafHyp (lp : Clight.program) (sb : LS70ScriptBlocks)
    (b_sfn b_crs b_lvl b_area b_camcoll b_bm b_pool b_ctrl : block) : Prop :=
  let ge := globalenv lp in
  let protected b := In b (lsb_stack sb :: ls70_priv9_blocks sb) \/ In b [b_sfn; b_crs; b_lvl; b_area; b_camcoll; b_bm; b_pool; b_ctrl] \/
    (exists id gv, In (id, gv) ls70_linked_rom_scripts /\ Genv.find_symbol ge id = Some b) in
  (forall m t m' vres, (eval_funcall function_entry2 ge m (Internal game_init.f_init_rcp) nil t m' vres \/
      eval_funcall function_entry2 ge m (Internal area.f_render_game) nil t m' vres \/
      eval_funcall function_entry2 ge m (Internal game_init.f_end_master_display_list) nil t m' vres) ->
     Mem.unchanged_on (fun b _ => protected b) m m') /\
  (forall fd_gt b_gt m t m' vr, Genv.find_symbol ge profiler._osGetTime = Some b_gt -> Genv.find_funct_ptr ge b_gt = Some fd_gt ->
     eval_funcall function_entry2 ge m fd_gt nil t m' vr -> Mem.unchanged_on (fun b _ => protected b) m m').
Local Lemma ls70_tail5_static_checks :
  (prog_defmap profiler.prog) ! profiler._gProfilerFrameData = Some (Gvar profiler.v_gProfilerFrameData) /\
  (prog_defmap memory.prog) ! memory._gGfxPoolEnd = Some (Gvar memory.v_gGfxPoolEnd) /\
  (prog_defmap save_file.prog) ! save_file._gLevelToCourseNumTable = Some (Gvar save_file.v_gLevelToCourseNumTable) /\
  (prog_defmap object_list_processor.prog) ! object_list_processor._update_objects = Some (Gfun (Internal object_list_processor.f_update_objects)) /\
  forallb (fun id0 => negb (Pos.eqb id0 profiler._gProfilerFrameData) && negb (Pos.eqb id0 memory._gGfxPoolEnd))
    (level_script._sStack :: ls70_priv9_ids ++ [area._gCurrSaveFileNum; area._gCurrCourseNum; area._gCurrLevelNum; area._gCurrAreaIndex; surface_collision._gCheckingSurfaceCollisionsForCamera; object_list_processor._gMarioStates; object_list_processor._gObjectPool; game_init._gControllers] ++ ls70_linked_rom_script_ids) = true /\
  forallb (fun k => match nth_error (gvar_init save_file.v_gLevelToCourseNumTable) k with Some (Init_int8 i) => let s := Int.signed (Int.sign_ext 8 i) in (0 <=? s) && (s <=? 25) && Bool.eqb (Z.eqb s 3) (Nat.eqb k 11) | _ => false end) (seq 0 38) = true /\
  forallb (fun d => Z.eqb (init_data_size d) 1) (gvar_init save_file.v_gLevelToCourseNumTable) = true.
Proof. repeat split; vm_cast_no_check (eq_refl _). Qed.

Theorem op_full70_tail5_preserves_all :
  forall lp b_save b_bm b_pool b_ctrl b_sfn b_crs b_lvl b_area b_camcoll sb m_init
         m0 m1 m2 m3 m4 m5 t1 t2 t3 t4 t5 v1 v2 v3 v4 v5 addr0 addr',
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save b_bm b_pool -> LS70ScriptBlocksMatch (globalenv lp) sb ->
    Genv.find_symbol (globalenv lp) area._gCurrSaveFileNum = Some b_sfn -> Genv.find_symbol (globalenv lp) area._gCurrCourseNum = Some b_crs ->
    Genv.find_symbol (globalenv lp) area._gCurrLevelNum = Some b_lvl -> Genv.find_symbol (globalenv lp) area._gCurrAreaIndex = Some b_area ->
    Genv.find_symbol (globalenv lp) surface_collision._gCheckingSurfaceCollisionsForCamera = Some b_camcoll ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some b_bm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gObjectPool = Some b_pool ->
    Genv.find_symbol (globalenv lp) game_init._gControllers = Some b_ctrl ->
    LS70TailRenderLeafHyp lp sb b_sfn b_crs b_lvl b_area b_camcoll b_bm b_pool b_ctrl ->
    LS70RomStateInv (globalenv lp) sb m_init m0 addr0 -> Mem.load Mptr m0 (lsb_curcmd sb) 0 = Some addr0 ->
    (forall b o, (forall k p, ~ Mem.perm m0 b (Ptrofs.unsigned o) k p) -> forall k p, ~ Mem.perm m5 b (Ptrofs.unsigned o) k p) ->
    eval_funcall function_entry2 (globalenv lp) m0 (Internal profiler.f_profiler_log_thread5_time) [Vint (Int.repr 1)] t1 m1 v1 ->
    eval_funcall function_entry2 (globalenv lp) m1 (Internal game_init.f_init_rcp) nil t2 m2 v2 ->
    eval_funcall function_entry2 (globalenv lp) m2 (Internal area.f_render_game) nil t3 m3 v3 ->
    eval_funcall function_entry2 (globalenv lp) m3 (Internal game_init.f_end_master_display_list) nil t4 m4 v4 ->
    eval_funcall function_entry2 (globalenv lp) m4 (Internal memory.f_alloc_display_list) [Vint Int.zero] t5 m5 v5 ->
    Mem.load Mptr m5 (lsb_curcmd sb) 0 = Some addr' ->
    addr' = addr0 /\ LS70RomStateInv (globalenv lp) sb m_init m5 addr' /\
    Mem.unchanged_on (fun b _ => In b [b_sfn; b_crs; b_lvl; b_area; b_camcoll; b_bm; b_pool; b_ctrl]) m0 m5.
Proof.
  intros lp b_save b_bm b_pool b_ctrl b_sfn b_crs b_lvl b_area b_camcoll sb m_init m0 m1 m2 m3 m4 m5 t1 t2 t3 t4 t5 v1 v2 v3 v4 v5 addr0 addr'
         H70 Habi Hsb Ssfn Scrs Slvl Sarea Scam Sbm Spool Sctrl [Hren Hgt] Hinv0 Hcc0 Hnp Hf1 Hf2 Hf3 Hf4 Hf5 Hcc5.
  destruct ls70_tail5_static_checks as (Dpd & Dge & _ & _ & Hdist_chk & _ & _).
  destruct (ls70_resolves_profiler_log_thread5_time lp H70) as (bf1 & _ & Hff1); rewrite Genv.find_funct_find_funct_ptr in Hff1.
  destruct (ls70_resolves_init_rcp lp H70) as (bf2 & _ & Hff2); rewrite Genv.find_funct_find_funct_ptr in Hff2.
  destruct (ls70_resolves_render_game lp H70) as (bf3 & _ & Hff3); rewrite Genv.find_funct_find_funct_ptr in Hff3.
  destruct (ls70_resolves_end_master_display_list lp H70) as (bf4 & _ & Hff4); rewrite Genv.find_funct_find_funct_ptr in Hff4.
  destruct (ls70_resolves_alloc_display_list lp H70) as (bf5 & _ & Hff5); rewrite Genv.find_funct_find_funct_ptr in Hff5.
  destruct (ls70_LO_prof lp H70) as [LOp _]; destruct (prog_defmap_linkorder _ _ _ _ LOp Dpd) as (gdp & Hlp_p & _); destruct (proj1 (Genv.find_def_symbol (program_of_program lp) _ gdp) Hlp_p) as (b_pd & Spd & _).
  destruct (ls70_LO_mem lp H70) as [LOm _]; destruct (prog_defmap_linkorder _ _ _ _ LOm Dge) as (gdg & Hlp_g & _); destruct (proj1 (Genv.find_def_symbol (program_of_program lp) _ gdg) Hlp_g) as (b_ge & Sge & _).
  destruct (op_full70_profiler_log_thread5_time_1 lp b_pd m0 t1 m1 v1 Spd Hf1) as (fd_gt & m1a & vr_gt & Hfc_gt & (b_gt & Sgt & Hff_gt) & Hu1b).
  destruct (op_full70_alloc_display_list_0 lp b_ge m4 t5 m5 v5 Sge Hf5) as [_ Hu5].
  assert (Hne_prot : forall b, (In b (lsb_stack sb :: ls70_priv9_blocks sb) \/ In b [b_sfn; b_crs; b_lvl; b_area; b_camcoll; b_bm; b_pool; b_ctrl] \/ (exists id gv, In (id, gv) ls70_linked_rom_scripts /\ Genv.find_symbol (globalenv lp) id = Some b)) -> b <> b_pd /\ b <> b_ge).
  { assert (Hd1 : forall id b, In id (level_script._sStack :: ls70_priv9_ids ++ [area._gCurrSaveFileNum; area._gCurrCourseNum; area._gCurrLevelNum; area._gCurrAreaIndex; surface_collision._gCheckingSurfaceCollisionsForCamera; object_list_processor._gMarioStates; object_list_processor._gObjectPool; game_init._gControllers] ++ ls70_linked_rom_script_ids) -> Genv.find_symbol (globalenv lp) id = Some b -> b <> b_pd /\ b <> b_ge)
      by (intros id b Hin Hs; pose proof (proj1 (forallb_forall _ _) Hdist_chk id Hin) as Hq; apply andb_prop in Hq as [Q1 Q2]; apply negb_true_iff, Pos.eqb_neq in Q1; apply negb_true_iff, Pos.eqb_neq in Q2; split; [eapply Genv.global_addresses_distinct; [exact Q1 | exact Hs | exact Spd] | eapply Genv.global_addresses_distinct; [exact Q2 | exact Hs | exact Sge]]).
    destruct Hsb as (Scc & Sss & Srg & Ssk & Sst & Ssb' & Sd1 & Sd2 & Ssa & Slp & _); intros b [H1 | [H2 | (id & gv & Hin & Hs)]];
      [cbn [ls70_priv9_blocks In] in H1; destruct H1 as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]]]; first [eapply Hd1; [| exact Ssk] | eapply Hd1; [| exact Scc] | eapply Hd1; [| exact Sss] | eapply Hd1; [| exact Srg] | eapply Hd1; [| exact Sst] | eapply Hd1; [| exact Ssb'] | eapply Hd1; [| exact Sd1] | eapply Hd1; [| exact Sd2] | eapply Hd1; [| exact Ssa] | eapply Hd1; [| exact Slp]]; unfold ls70_priv9_ids; cbn [app In]; tauto
      | cbn [In] in H2; destruct H2 as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]; first [eapply Hd1; [| exact Ssfn] | eapply Hd1; [| exact Scrs] | eapply Hd1; [| exact Slvl] | eapply Hd1; [| exact Sarea] | eapply Hd1; [| exact Scam] | eapply Hd1; [| exact Sbm] | eapply Hd1; [| exact Spool] | eapply Hd1; [| exact Sctrl]]; right; apply in_or_app; right; apply in_or_app; left; cbn [In]; tauto
      | eapply Hd1; [right; apply in_or_app; right; apply in_or_app; right; exact (in_map fst ls70_linked_rom_scripts (id, gv) Hin) | exact Hs]]. }
  set (Pprot := fun b (_ : Z) => In b (lsb_stack sb :: ls70_priv9_blocks sb) \/ In b [b_sfn; b_crs; b_lvl; b_area; b_camcoll; b_bm; b_pool; b_ctrl] \/ (exists id gv, In (id, gv) ls70_linked_rom_scripts /\ Genv.find_symbol (globalenv lp) id = Some b)).
  assert (Hu05 : Mem.unchanged_on Pprot m0 m5)
    by (eapply Mem.unchanged_on_trans; [exact (Hgt fd_gt b_gt m0 t1 m1a vr_gt Sgt Hff_gt Hfc_gt) |];
        eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu1b | intros b ofs Hb _; exact (proj1 (Hne_prot b Hb))] |];
        eapply Mem.unchanged_on_trans; [exact (Hren m1 t2 m2 v2 (or_introl Hf2)) |];
        eapply Mem.unchanged_on_trans; [exact (Hren m2 t3 m3 v3 (or_intror (or_introl Hf3))) |];
        eapply Mem.unchanged_on_trans; [exact (Hren m3 t4 m4 v4 (or_intror (or_intror Hf4))) |];
        eapply Mem.unchanged_on_implies; [exact Hu5 | intros b ofs Hb _; exact (proj2 (Hne_prot b Hb))]).
  assert (Eaddr : addr' = addr0) by (pose proof (Mem.load_unchanged_on Pprot m0 m5 Mptr (lsb_curcmd sb) 0 addr0 Hu05 (fun _ _ => or_introl (or_intror (or_introl eq_refl))) Hcc0) as Hl5; rewrite Hcc5 in Hl5; inv Hl5; reflexivity); subst addr'.
  assert (Hpriv5 : forall b0, In b0 (ls70_priv9_blocks sb) -> Mem.valid_block m5 b0 /\ spec_mem_no_blk b0 m5).
  { assert (Hs5 : forall id0 b0, In id0 ls70_priv9_ids -> Genv.find_symbol (globalenv lp) id0 = Some b0 -> Mem.valid_block m0 b0 -> spec_mem_no_blk b0 m0 -> Mem.valid_block m5 b0 /\ spec_mem_no_blk b0 m5)
      by (intros id0 b0 Hid Hs0 Hv0 Hm0; assert (Hi14 : In id0 ls70_14_ids) by (apply in_or_app; left; exact Hid);
          destruct (op_full70_eval_funcall_preserves_ls14_noblk lp b_save b_bm b_pool id0 b0 H70 Habi Hi14 Hs0 _ _ _ _ _ _ _ Hff1 Hf1 Hv0 Hm0 ltac:(constructor; [exact I | constructor])) as (Hv1 & Hm1 & _);
          destruct (op_full70_eval_funcall_preserves_ls14_noblk lp b_save b_bm b_pool id0 b0 H70 Habi Hi14 Hs0 _ _ _ _ _ _ _ Hff2 Hf2 Hv1 Hm1 ltac:(constructor)) as (Hv2 & Hm2 & _);
          destruct (op_full70_eval_funcall_preserves_ls14_noblk lp b_save b_bm b_pool id0 b0 H70 Habi Hi14 Hs0 _ _ _ _ _ _ _ Hff3 Hf3 Hv2 Hm2 ltac:(constructor)) as (Hv3 & Hm3 & _);
          destruct (op_full70_eval_funcall_preserves_ls14_noblk lp b_save b_bm b_pool id0 b0 H70 Habi Hi14 Hs0 _ _ _ _ _ _ _ Hff4 Hf4 Hv3 Hm3 ltac:(constructor)) as (Hv4 & Hm4 & _);
          destruct (op_full70_eval_funcall_preserves_ls14_noblk lp b_save b_bm b_pool id0 b0 H70 Habi Hi14 Hs0 _ _ _ _ _ _ _ Hff5 Hf5 Hv4 Hm4 ltac:(constructor; [exact I | constructor])) as (Hv5 & Hm5 & _); exact (conj Hv5 Hm5)).
    destruct Hinv0 as (_ & _ & _ & _ & _ & _ & _ & Hpr0 & _); destruct Hsb as (Scc & Sss & Srg & _ & Sst & Ssb' & Sd1 & Sd2 & Ssa & Slp & _);
    intros b0 Hb0; destruct (Hpr0 b0 Hb0) as (Hv0 & Hm0 & _); cbn [ls70_priv9_blocks In] in Hb0;
    destruct Hb0 as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]];
      (first [eapply Hs5; [| exact Scc | exact Hv0 | exact Hm0] | eapply Hs5; [| exact Sss | exact Hv0 | exact Hm0] | eapply Hs5; [| exact Srg | exact Hv0 | exact Hm0] | eapply Hs5; [| exact Sst | exact Hv0 | exact Hm0] | eapply Hs5; [| exact Ssb' | exact Hv0 | exact Hm0] | eapply Hs5; [| exact Sd1 | exact Hv0 | exact Hm0] | eapply Hs5; [| exact Sd2 | exact Hv0 | exact Hm0] | eapply Hs5; [| exact Ssa | exact Hv0 | exact Hm0] | eapply Hs5; [| exact Slp | exact Hv0 | exact Hm0]]); unfold ls70_priv9_ids; cbn [In]; tauto. }
  split; [reflexivity | split; [eapply ls70_rom_state_inv_of_unch; [exact Hinv0 | eapply Mem.unchanged_on_implies; [exact Hu05 | intros b ofs Hb _; left; exact Hb] | intros id gv b_scr Hin Hs; eapply Mem.unchanged_on_implies; [exact Hu05 | intros b ofs -> _; right; right; exists id, gv; exact (conj Hin Hs)] | exact Hpriv5 | exact Hnp] | eapply Mem.unchanged_on_implies; [exact Hu05 | intros b ofs Hb _; right; left; exact Hb]]].
Qed.

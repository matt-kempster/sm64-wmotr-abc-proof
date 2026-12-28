(* ======================================================================= *)
(* OpFull70TuSaveFraming.v -- Part 3/3 (Master Entry) of Full 69-TU        *)
(* CompCert-Linked `gSaveBuffer` Framing & Call-Graph Collapse (`#370` #5).*)
(* Re-exports `OpFull70TuSaveOrigin` + `OpFull70TuCallCollapse` and proves:*)
(*   - `op_core32_discharges_save_file_all40_leaf_contract` (40/40 core)   *)
(*   - `op_full69_eval_funcall_save_safe_preserves_star3` (69/69 TUs)      *)
(*   - `op_full69_save_framing_nonvacuous_witness` (concrete 69-TU `lp`)   *)
(* ZERO `Admitted`, ZERO custom `Axiom`, ZERO `Parameter`, ZERO `Abort`.   *)
(* ======================================================================= *)

From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight
  ClightBigstep.

From SM64.Generated Require mario save_file interaction debug_course.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec
  OpSaveBufferExclusivity OpSaveChainAndFraming OpSaveFileRestA
  OpSaveFileComplete40 OpLevelScriptAndInitEval OpStar3CallGraphClosure
  OpNonGameplayRenderGeo OpNonGameplayAudio
  OpNonGameplayDebugMisc OpNonGameplayCameraMenu.
From SM64.Proofs.Linked Require Import OpFull70TuSaveOrigin OpFull70TuCallCollapse.

Local Open Scope Z_scope.

(* ======================================================================= *)
(* 3. Full 69-TU Execution-Tree-Scoped `gSaveBuffer` Preservation          *)
(* ======================================================================= *)

(** Single-call 40/40 `save_file.prog` leaf contract at `(lp, b_save)`.
    On `jrb_linked_core lp`, this contract is 100% DISCHARGED with ZERO seam
    by `OpSaveFileComplete40.op_save_file_all40_non_star3_complete` (proved
    immediately below in `op_core32_discharges_save_file_all40_leaf_contract`). *)
Definition save_file_all40_leaf_contract (lp : Clight.program) (b_save : block) : Prop :=
  forall fid fn vargs m t m' vres,
    In (fid, fn) save_file_all40_fns ->
    save_file_non_star3_call_ok lp b_save fid vargs m ->
    Mem.valid_block m b_save -> mem_no_blk_ptr b_save m ->
    Forall (val_no_blk b_save) vargs ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal fn) vargs t m' vres ->
    Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\
    val_no_blk b_save vres /\ JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m'.

Theorem op_core32_discharges_save_file_all40_leaf_contract :
  forall lp b_save bm b_pool,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    JRBTopSpec.spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    save_file_extcall_no_ptr_leak (globalenv lp) b_save ->
    save_file_all40_leaf_contract lp b_save.
Proof.
  intros lp b_save bm b_pool Hcore Hsv Habi Hext fid fn vargs m t m' vres Hin Hok Hvb Hm Hfa Hall Hfc.
  assert (Hbp : exists le1, bind_parameter_temps (fn_params fn) vargs (create_undef_temps (fn_temps fn)) = Some le1)
    by (inv Hfc; lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end; eauto).
  destruct Hbp as [le1 Hbp].
  assert (Hfa2 : Forall2 (fun p v => is_int_type (snd p) = true -> val_no_blk b_save v) (fn_params fn) vargs).
  { clear -Hfa Hbp; generalize dependent vargs; generalize dependent (create_undef_temps (fn_temps fn));
    induction (fn_params fn) as [| [pid pty] r IH]; intros le0 vargs Hfa Hbp; destruct vargs; cbn in Hbp; try discriminate;
      [constructor | inversion Hfa as [| ? ? Hhd Htl]; subst; constructor; [intros _; exact Hhd | eapply IH; eassumption]]. }
  exact (op_save_file_all40_non_star3_complete lp b_save bm b_pool Hcore Hsv Habi Hext
           fid fn vargs m t m' vres Hin Hok Hvb Hm Hfa2 Hall Hfc).
Qed.

Local Lemma f70_stmt_no_var_select_switch : forall id0 n ls,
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

Local Lemma f70_assign_loc_unchanged : forall (ge : genv) b0 ty m loc ofs bf v m',
  loc <> b0 -> assign_loc ge ty m loc ofs bf v m' -> Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros ge b0 ty m loc ofs bf v m' Hne Ha; inv Ha;
    [ eapply Mem.store_unchanged_on; [eassumption | intros i _ ->; exact (Hne eq_refl)]
    | eapply Mem.storebytes_unchanged_on; [eassumption | intros i _ ->; exact (Hne eq_refl)]
    | lazymatch goal with Hsb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hsb end;
      eapply Mem.store_unchanged_on; [eassumption | intros i _ ->; exact (Hne eq_refl)] ].
Qed.

Local Lemma f70_alloc_vars_unchanged : forall (ge : genv) b0 e m vars e' m',
  Mem.valid_block m b0 -> alloc_variables ge e m vars e' m' -> Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros ge b0 e m vars e' m' Hvb Hal; induction Hal; [apply Mem.unchanged_on_refl |].
  eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact H | apply IHHal; eapply Mem.valid_block_alloc; eassumption].
Qed.

Local Lemma f70_free_list_unchanged : forall b0 l m m',
  (forall b lo hi, In (b, lo, hi) l -> b <> b0) ->
  Mem.free_list m l = Some m' -> Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros b0 l; induction l as [| [[b lo] hi] r IH]; intros m m' Hne Hfr; cbn in Hfr; [inv Hfr; apply Mem.unchanged_on_refl |].
  destruct (Mem.free m b lo hi) as [m1|] eqn:Ef; [| discriminate].
  eapply Mem.unchanged_on_trans;
    [ eapply Mem.free_unchanged_on; [exact Ef | intros i _ ->; exact (Hne _ _ _ (or_introl eq_refl) eq_refl)]
    | eapply IH; [intros; eapply Hne; right; eassumption | exact Hfr] ].
Qed.

(** **FULL 69-TU EXECUTION-TREE-SCOPED `gSaveBuffer` STAR-3 PRESERVATION**:
    Lifts `OpSaveFileComplete40.op_jrb_core_stageB_and_post_mpi_40_closed` from
    32 core TUs to ALL **69 linked TUs** of `JRBLinkFull.jrb_linked_full lp`!
    All 68/69 non-save TUs (31 core + 37 non-gameplay) are discharged directly;
    ONLY concrete executed `save_file_all40_fns` calls invoke the leaf contract. *)
Theorem op_full69_eval_funcall_save_safe_preserves_star3 :
  forall lp b_save bm b_pool,
    jrb_linked_full lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    extcall_save_sep_contract (globalenv lp) b_save bm b_pool ->
    save_file_all40_leaf_contract lp b_save ->
    forall b fd m vargs t m' vres,
      Genv.find_funct_ptr (globalenv lp) b = Some fd ->
      eval_funcall_save_safe lp b_save m fd vargs t m' vres ->
      Mem.valid_block m b_save -> mem_no_blk_ptr b_save m -> Forall (val_no_blk b_save) vargs ->
      JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
      Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\
      val_no_blk b_save vres /\ JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m'.
Proof.
  intros lp b_save bm b_pool Hfull Hsv Hext Hleaf.
  set (ge := globalenv lp) in *.
  set (P_st := fun (e : env) (le : temp_env) (m : mem) (s : statement) (_ : trace) (le' : temp_env) (m' : mem) (out : outcome) =>
    stmt_no_var save_file._gSaveBuffer s = true ->
    Mem.valid_block m b_save -> mem_no_blk_ptr b_save m -> env_no_blk b_save e -> tenv_no_blk b_save le ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
    Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\ tenv_no_blk b_save le' /\
    match out with Out_return (Some (v, _)) => val_no_blk b_save v | _ => True end /\
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m').
  set (P_fc := fun (m : mem) (fd : fundef) (vargs : list val) (_ : trace) (m' : mem) (vres : val) =>
    (exists bf, Genv.find_funct_ptr ge bf = Some fd) ->
    Mem.valid_block m b_save -> mem_no_blk_ptr b_save m -> Forall (val_no_blk b_save) vargs ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
    Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\
    val_no_blk b_save vres /\ JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m').
  assert (Hmut : forall m fd vargs t m' vres, eval_funcall_save_safe lp b_save m fd vargs t m' vres -> P_fc m fd vargs t m' vres).
  { apply (eval_funcall_save_safe_ind2 lp b_save P_st P_fc); subst P_st P_fc; cbn beta.
    - intros; repeat split; auto.
    - intros e le m a1 a2 loc ofs bf v2 v m' Hl Hex Hca Ha Hnv Hvb Hm He Hle Hall; clear Hfull.
      cbn [stmt_no_var] in Hnv; apply andb_prop in Hnv as [H1 H2].
      pose proof (proj2 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsv He Hle Hm) _ _ _ _ Hl H1) as Hne.
      pose proof (osr_sem_cast_no_blk _ _ _ _ _ _ (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsv He Hle Hm) _ _ Hex H2) Hca) as Hv.
      destruct (f70_assign_loc_no_blk _ _ _ _ _ _ _ _ _ Hvb Hm Hv Ha) as [Hv' Hm'].
      pose proof (f70_assign_loc_unchanged _ _ _ _ _ _ _ _ _ Hne Ha) as Hu'.
      split; [exact Hv' | split; [exact Hm' | split; [exact Hle | split; [exact I | exact (spec_all4_unchanged_on _ _ _ Hu' Hall)]]]].
    - intros e le m id a v Hex Hnv Hvb Hm He Hle Hall; clear Hfull.
      cbn [stmt_no_var] in Hnv; pose proof (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsv He Hle Hm) _ _ Hex Hnv) as Hv.
      split; [exact Hvb | split; [exact Hm | split; [| split; [exact I | exact Hall]]]].
      intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hv | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m optid a al tyargs tyres cconv vf vargs f t m' vres _ _ Hal Hff _ _ IH Hnv Hvb Hm He Hle Hall; clear Hfull.
      cbn [stmt_no_var] in Hnv; apply andb_prop in Hnv as [_ H2].
      assert (Hfp : exists bf, Genv.find_funct_ptr ge bf = Some f)
        by (unfold Genv.find_funct in Hff; destruct vf; try discriminate Hff; destruct (Ptrofs.eq_dec _ Ptrofs.zero); [eexists; exact Hff | discriminate Hff]).
      destruct (IH Hfp Hvb Hm (f70_eval_exprlist_no_blk _ _ _ _ _ _ _ _ _ Hsv He Hle Hm Hal H2) Hall) as (Hv' & Hm' & Hvr & Hall').
      split; [exact Hv' | split; [exact Hm' | split; [| split; [exact I | exact Hall']]]].
      destruct optid as [oid|]; cbn [set_opttemp]; [| exact Hle].
      intros k v0 Eg; destruct (peq k oid) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m optid ef al tyargs vargs t m' vres Hal Hec Hnv Hvb Hm He Hle Hall; clear Hfull.
      cbn [stmt_no_var] in Hnv.
      destruct (extcall_save_sep_preserves_all4 _ _ _ _ Hext ef vargs m t vres m' Hvb Hm
                  (f70_eval_exprlist_no_blk _ _ _ _ _ _ _ _ _ Hsv He Hle Hm Hal Hnv) Hall Hec) as (Hv' & Hm' & Hvr & Hall').
      split; [exact Hv' | split; [exact Hm' | split; [| split; [exact I | exact Hall']]]].
      destruct optid as [oid|]; cbn [set_opttemp]; [| exact Hle].
      intros k v0 Eg; destruct (peq k oid) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out _ IH1 _ IH2 Hnv Hvb Hm He Hle Hall; clear Hfull.
      cbn [stmt_no_var] in Hnv; apply andb_prop in Hnv as [H1 H2].
      destruct (IH1 H1 Hvb Hm He Hle Hall) as (Hv1 & Hm1 & Hle1 & _ & Hall1); exact (IH2 H2 Hv1 Hm1 He Hle1 Hall1).
    - intros e le m s1 s2 t1 le1 m1 out _ IH _ Hnv Hvb Hm He Hle Hall; clear Hfull.
      cbn [stmt_no_var] in Hnv; apply andb_prop in Hnv as [H1 _]; exact (IH H1 Hvb Hm He Hle Hall).
    - intros e le m a s1 s2 v1 b t le' m' out _ _ _ IH Hnv Hvb Hm He Hle Hall; clear Hfull.
      cbn [stmt_no_var] in Hnv; apply andb_prop in Hnv as [H12 H3]; apply andb_prop in H12 as [_ H2].
      destruct b; [exact (IH H2 Hvb Hm He Hle Hall) | exact (IH H3 Hvb Hm He Hle Hall)].
    - intros; repeat split; auto.
    - intros e le m a v Hex Hnv Hvb Hm He Hle Hall; clear Hfull.
      cbn [stmt_no_var] in Hnv; repeat split; try assumption; exact (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsv He Hle Hm) _ _ Hex Hnv).
    - intros; repeat split; auto.
    - intros; repeat split; auto.
    - intros e le m s1 s2 t le' m' out1 out _ IH Hstop Hnv Hvb Hm He Hle Hall; clear Hfull.
      cbn [stmt_no_var] in Hnv; apply andb_prop in Hnv as [H1 _].
      destruct (IH H1 Hvb Hm He Hle Hall) as (Hv1 & Hm1 & Hle1 & Ho1 & Hall1); repeat split; try assumption; inv Hstop; exact Ho1.
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out _ IH1 _ _ IH2 Hstop Hnv Hvb Hm He Hle Hall; clear Hfull.
      cbn [stmt_no_var] in Hnv; apply andb_prop in Hnv as [H1 H2].
      destruct (IH1 H1 Hvb Hm He Hle Hall) as (Hv1 & Hm1 & Hle1 & _ & Hall1).
      destruct (IH2 H2 Hv1 Hm1 He Hle1 Hall1) as (Hv2 & Hm2 & Hle2 & Ho2 & Hall2); repeat split; try assumption; inv Hstop; exact Ho2.
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out _ IH1 _ _ IH2 _ IH3 Hnv Hvb Hm He Hle Hall; clear Hfull.
      cbn [stmt_no_var] in Hnv; apply andb_prop in Hnv as [H1 H2].
      destruct (IH1 H1 Hvb Hm He Hle Hall) as (Hv1 & Hm1 & Hle1 & _ & Hall1).
      destruct (IH2 H2 Hv1 Hm1 He Hle1 Hall1) as (Hv2 & Hm2 & Hle2 & _ & Hall2).
      apply IH3; [cbn [stmt_no_var]; rewrite H1, H2; reflexivity | exact Hv2 | exact Hm2 | exact He | exact Hle2 | exact Hall2].
    - intros e le m a t v n sl le' m' out _ _ _ IH Hnv Hvb Hm He Hle Hall; clear Hfull.
      cbn [stmt_no_var] in Hnv; apply andb_prop in Hnv as [_ Hsl].
      destruct (IH (f70_stmt_no_var_select_switch _ n sl Hsl) Hvb Hm He Hle Hall) as (Hv1 & Hm1 & Hle1 & Ho1 & Hall1).
      repeat split; try assumption; destruct out; cbn; exact Ho1.
    - intros m f vargs t e le1 le2 m1 m2 out vres m3 Esnv Hfe Hex IH Horv Hfr _ Hvb Hm Hfa Hall.
      clear Hfull; inv Hfe.
      lazymatch goal with
      | Hal : alloc_variables _ empty_env m (fn_vars f) e m1,
        Hbp : bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le1 |- _ =>
        destruct (f70_alloc_vars_no_blk ge b_save empty_env m (fn_vars f) e m1 Hvb Hm
                    (fun id b ty Eg => ltac:(unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate)) Hal)
          as (Hv1 & Hm1 & He1);
        pose proof (f70_alloc_vars_unchanged _ b_save _ _ _ _ _ Hvb Hal) as Hu1;
        pose proof (f70_bind_params_no_blk b_save _ _ _ _ (f70_create_undef_no_blk b_save (fn_temps f)) Hfa Hbp) as Hle1;
        destruct (IH Esnv Hv1 Hm1 He1 Hle1 (spec_all4_unchanged_on _ _ _ Hu1 Hall)) as (Hv2 & Hm2 & _ & Ho2 & Hall2);
        assert (Hbl : forall b lo hi, In (b, lo, hi) (blocks_of_env ge e) -> b <> b_save)
          by (intros b lo hi Hinb; unfold blocks_of_env in Hinb; apply in_map_iff in Hinb as ([id [b1 ty1]] & E0 & HinE);
              cbn [block_of_binding] in E0; inv E0; exact (He1 _ _ _ (PTree.elements_complete _ _ _ HinE)));
        destruct (f70_free_list_no_blk b_save _ m2 m3 Hv2 Hm2 Hbl Hfr) as [Hv3 Hm3];
        pose proof (f70_free_list_unchanged b_save _ m2 m3 Hbl Hfr) as Hu3;
        split; [exact Hv3 | split; [exact Hm3 | split; [| exact (spec_all4_unchanged_on _ _ _ Hu3 Hall2)]]];
        destruct out as [| | | [[v0 ty0]|]]; cbn in Horv; try contradiction;
        [ destruct (fn_return f); cbn in Horv; try contradiction; subst vres; exact I
        | destruct Horv as [_ Hcast]; eapply osr_sem_cast_no_blk; [exact Ho2 | exact Hcast]
        | destruct (fn_return f); cbn in Horv; try contradiction; subst vres; exact I ]
      end.
    - intros m f vargs t m' vres Esnv Hok_loc Hfc [bf Hff] Hvb Hm Hfa Hall.
      destruct (jrb_full69_gsave_fn_in_save_file_40 lp bf f Hfull Hff Esnv) as [fid Hin].
      exact (Hleaf fid f vargs m t m' vres Hin (Hok_loc fid Hin) Hvb Hm Hfa Hall Hfc).
    - intros m ef targs tres cc vargs t vres m' Hec _ Hvb Hm Hfa Hall.
      exact (extcall_save_sep_preserves_all4 _ _ _ _ Hext ef vargs m t vres m' Hvb Hm Hfa Hall Hec). }
  intros b fd m vargs t m' vres Hff Hfc Hvb Hm Hfa Hall; exact (Hmut _ _ _ _ _ _ Hfc (ex_intro _ b Hff) Hvb Hm Hfa Hall).
Qed.

(* ======================================================================= *)
(* 4. Constructive Joint Non-Vacuity Witness on Inhabited 69-TU `lp`       *)
(* ======================================================================= *)

Theorem op_full69_save_framing_nonvacuous_witness :
  exists lp b_save b_collect b_set_sf b_ng m0,
    jrb_linked_full lp /\
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save /\
    Genv.find_symbol (globalenv lp) save_file._save_file_collect_star_or_key = Some b_collect /\
    Genv.find_symbol (globalenv lp) save_file._save_file_set_star_flags = Some b_set_sf /\
    Genv.find_funct_ptr (globalenv lp) b_ng = Some (Internal debug_course.f_nop_change_course) /\
    Mem.valid_block m0 b_save /\ mem_no_blk_ptr b_save m0 /\
    Mem.valid_block m0 b_collect /\ mem_no_blk_ptr b_collect m0 /\
    Mem.valid_block m0 b_set_sf /\ mem_no_blk_ptr b_set_sf m0 /\
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m0 /\
    eval_funcall_save_safe lp b_save m0 (Internal debug_course.f_nop_change_course) nil E0 m0 Vundef.
Proof.
  destruct jrb_linked_full_inhabited as [lp Hfull].
  assert (Hsym_of : forall q id gd, linkorder q lp -> (prog_defmap q) ! id = Some gd ->
            exists b, Genv.find_symbol (globalenv lp) id = Some b).
  { intros q id gd [Hlo _] Hdm; destruct (prog_defmap_linkorder _ _ _ _ Hlo Hdm) as (gd' & Hgd' & _).
    apply (proj1 (Genv.find_def_symbol _ _ _)) in Hgd' as (b & Hs & _); exists b; exact Hs. }
  pose proof (jrb_full_LO_core_member lp save_file.prog Hfull
                ltac:(unfold jrb_core_tus, jrb_core_rest; cbn [In]; repeat lazymatch goal with |- ?x = ?x \/ _ => left; reflexivity | |- _ \/ _ => right end)) as Hlo_sf.
  pose proof (jrb_full_LO_ng37_member lp "debug_course"%string debug_course.prog Hfull
                ltac:(unfold jrb_full_ng37_named; cbn [In]; repeat lazymatch goal with |- ?x = ?x \/ _ => left; reflexivity | |- _ \/ _ => right end)) as Hlo_dc.
  destruct (Hsym_of save_file.prog save_file._gSaveBuffer (Gvar save_file.v_gSaveBuffer) Hlo_sf ltac:(vm_compute; reflexivity)) as [b_save Hsv].
  destruct (Hsym_of save_file.prog save_file._save_file_collect_star_or_key (Gfun (Internal save_file.f_save_file_collect_star_or_key)) Hlo_sf ltac:(vm_compute; reflexivity)) as [b_col Hcol].
  destruct (Hsym_of save_file.prog save_file._save_file_set_star_flags (Gfun (Internal save_file.f_save_file_set_star_flags)) Hlo_sf ltac:(vm_compute; reflexivity)) as [b_ssf Hssf].
  destruct (SymbolicLinking.linkorder_resolves_funct lp debug_course.prog debug_course._nop_change_course debug_course.f_nop_change_course Hlo_dc ltac:(vm_compute; reflexivity)) as (b_ng & _ & Hff_ng).
  cbn [Genv.find_funct] in Hff_ng; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| contradiction].
  assert (Halloc_n : forall n m,
    (forall b0, mem_no_blk_ptr b0 m) ->
    exists m', Mem.nextblock m' = Pos.of_nat (Pos.to_nat (Mem.nextblock m) + n) /\
               (forall b0, mem_no_blk_ptr b0 m') /\
               (forall b, Plt b (Mem.nextblock m) -> forall o, Mem.perm m b o Cur Writable -> Mem.perm m' b o Cur Writable) /\
               (forall b, Ple (Mem.nextblock m) b -> Plt b (Mem.nextblock m') -> forall o, 0 <= o < 512 -> Mem.perm m' b o Cur Writable)).
  { induction n as [| n IH]; intros m Hm.
    - exists m; rewrite Nat.add_0_r, Pos2Nat.id; repeat split; auto; intros b H1 H2; exfalso; unfold Plt, Ple in *; lia.
    - destruct (Mem.alloc m 0 512) as [m1 b1] eqn:Ea.
      destruct (IH m1 (fun b0 => osr_mem_alloc_no_blk b0 _ _ _ _ _ (Hm b0) Ea)) as (m' & Enb & Hm' & Ho & Hn).
      exists m'; split; [rewrite Enb, (Mem.nextblock_alloc _ _ _ _ _ Ea), Pos2Nat.inj_succ; f_equal; lia | split; [exact Hm' | split]].
      + intros b Hb o Hp; apply Ho; [rewrite (Mem.nextblock_alloc _ _ _ _ _ Ea); unfold Plt in *; lia | eapply Mem.perm_alloc_1; eassumption].
      + intros b Hge Hlt o Hop; destruct (peq b b1) as [-> | Hne].
        * apply Ho; [rewrite (Mem.nextblock_alloc _ _ _ _ _ Ea), (Mem.alloc_result _ _ _ _ _ Ea); apply Plt_succ
                    | eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; eassumption | constructor]].
        * apply Hn; [| exact Hlt | exact Hop]; unfold Ple in *; rewrite (Mem.nextblock_alloc _ _ _ _ _ Ea); rewrite (Mem.alloc_result _ _ _ _ _ Ea) in Hne; lia. }
  assert (Hme : forall b0, mem_no_blk_ptr b0 Mem.empty)
    by (intros b0 b o n bs mv Hlb Hin; destruct (Z_le_gt_dec n 0) as [Hle | Hgt];
        [rewrite (Mem.loadbytes_empty _ _ _ _ Hle) in Hlb; inv Hlb; contradiction
        | exfalso; exact (Mem.perm_empty b o Cur Readable (Mem.loadbytes_range_perm _ _ _ _ _ Hlb o ltac:(lia)))]).
  set (N := Nat.max (Pos.to_nat b_save) (Nat.max (Pos.to_nat b_col) (Pos.to_nat b_ssf))).
  destruct (Halloc_n N Mem.empty Hme) as (ma & Enba & Hma & _ & Hpa).
  assert (Hvb_of : forall b, (Pos.to_nat b <= N)%nat -> Mem.valid_block ma b)
    by (intros b Hb; unfold Mem.valid_block, Plt; rewrite Enba; change (Pos.to_nat (Mem.nextblock Mem.empty)) with 1%nat; apply Pos2Nat.inj_lt; rewrite Nat2Pos.id by lia; lia).
  assert (Hvb_sv : Mem.valid_block ma b_save) by (apply Hvb_of; lia).
  assert (Hvb_c  : Mem.valid_block ma b_col)  by (apply Hvb_of; lia).
  assert (Hvb_s  : Mem.valid_block ma b_ssf)  by (apply Hvb_of; lia).
  assert (Hpw_a : forall o, 0 <= o < 512 -> Mem.perm ma b_save o Cur Writable)
    by (apply Hpa; [change (Mem.nextblock Mem.empty) with 1%positive; unfold Ple; lia | exact Hvb_sv]).
  assert (Hst_b : forall o m, 0 <= o < 512 -> (forall b0, mem_no_blk_ptr b0 m) ->
            Mem.valid_block m b_save -> Mem.valid_block m b_col -> Mem.valid_block m b_ssf ->
            (forall o', 0 <= o' < 512 -> Mem.perm m b_save o' Cur Writable) ->
            exists m', Mem.store Mint8unsigned m b_save o (Vint Int.zero) = Some m' /\
                       (forall b0, mem_no_blk_ptr b0 m') /\
                       Mem.valid_block m' b_save /\ Mem.valid_block m' b_col /\ Mem.valid_block m' b_ssf /\
                       (forall o', 0 <= o' < 512 -> Mem.perm m' b_save o' Cur Writable)).
  { intros o m Ho Hm V1 V2 V3 Hp; destruct (Mem.valid_access_store m Mint8unsigned b_save o (Vint Int.zero)) as [m' Hst];
      [split; [intros o' Ho'; cbn [size_chunk] in Ho'; exact (Hp o' ltac:(lia)) | exists o; cbn [align_chunk]; lia] |].
    exists m'; repeat split; try assumption; try (eapply Mem.store_valid_block_1; eassumption);
      [intro b0; exact (osr_mem_store_no_blk b0 _ _ _ _ (Vint Int.zero) _ (Hm b0) I Hst)
      | intros o' Ho'; eapply Mem.perm_store_1; [exact Hst | exact (Hp o' Ho')]]. }
  destruct (Hst_b 14  ma ltac:(lia) Hma Hvb_sv Hvb_c Hvb_s Hpw_a) as (s1 & S1 & M1 & V1a & V1b & V1c & P1).
  destruct (Hst_b 70  s1 ltac:(lia) M1  V1a    V1b   V1c   P1)    as (s2 & S2 & M2 & V2a & V2b & V2c & P2).
  destruct (Hst_b 126 s2 ltac:(lia) M2  V2a    V2b   V2c   P2)    as (s3 & S3 & M3 & V3a & V3b & V3c & P3).
  destruct (Hst_b 182 s3 ltac:(lia) M3  V3a    V3b   V3c   P3)    as (s4 & S4 & M4 & V4a & V4b & V4c & P4).
  destruct (Hst_b 238 s4 ltac:(lia) M4  V4a    V4b   V4c   P4)    as (s5 & S5 & M5 & V5a & V5b & V5c & P5).
  destruct (Hst_b 294 s5 ltac:(lia) M5  V5a    V5b   V5c   P5)    as (s6 & S6 & M6 & V6a & V6b & V6c & P6).
  destruct (Hst_b 350 s6 ltac:(lia) M6  V6a    V6b   V6c   P6)    as (s7 & S7 & M7 & V7a & V7b & V7c & P7).
  destruct (Hst_b 406 s7 ltac:(lia) M7  V7a    V7b   V7c   P7)    as (m0 & S8 & M0 & V0a & V0b & V0c & P0).
  assert (Hall0 : JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m0).
  { intros fi cp Hfi Hcp; exists Int.zero; split; [| vm_compute; reflexivity].
    assert (Hld : forall o m m', Mem.store Mint8unsigned m b_save o (Vint Int.zero) = Some m' ->
                    Mem.load Mint8unsigned m' b_save o = Some (Vint Int.zero))
      by (intros o m m' S; rewrite (Mem.load_store_same _ _ _ _ _ _ S); f_equal; cbn; f_equal; apply Int.same_if_eq; vm_compute; reflexivity).
    assert (Hoth : forall o1 o2 m m', Mem.store Mint8unsigned m b_save o1 (Vint Int.zero) = Some m' ->
                     o2 + 1 <= o1 \/ o1 + 1 <= o2 ->
                     Mem.load Mint8unsigned m' b_save o2 = Mem.load Mint8unsigned m b_save o2)
      by (intros o1 o2 m m' S Hd; eapply Mem.load_store_other; [exact S | right; cbn [size_chunk]; exact Hd]).
    assert (Hcs : (fi = 0 \/ fi = 1 \/ fi = 2 \/ fi = 3) /\ (cp = 0 \/ cp = 1)) by lia.
    destruct Hcs as [[-> | [-> | [-> | ->]]] [-> | ->]];
      [ replace (112 * 0 + 56 * 0 + 14) with 14  by lia | replace (112 * 0 + 56 * 1 + 14) with 70  by lia
      | replace (112 * 1 + 56 * 0 + 14) with 126 by lia | replace (112 * 1 + 56 * 1 + 14) with 182 by lia
      | replace (112 * 2 + 56 * 0 + 14) with 238 by lia | replace (112 * 2 + 56 * 1 + 14) with 294 by lia
      | replace (112 * 3 + 56 * 0 + 14) with 350 by lia | replace (112 * 3 + 56 * 1 + 14) with 406 by lia ];
      repeat (first [ exact (Hld _ _ _ S8) | exact (Hld _ _ _ S7) | exact (Hld _ _ _ S6) | exact (Hld _ _ _ S5)
                    | exact (Hld _ _ _ S4) | exact (Hld _ _ _ S3) | exact (Hld _ _ _ S2) | exact (Hld _ _ _ S1)
                    | rewrite (Hoth _ _ _ _ S8) by lia | rewrite (Hoth _ _ _ _ S7) by lia
                    | rewrite (Hoth _ _ _ _ S6) by lia | rewrite (Hoth _ _ _ _ S5) by lia
                    | rewrite (Hoth _ _ _ _ S4) by lia | rewrite (Hoth _ _ _ _ S3) by lia
                    | rewrite (Hoth _ _ _ _ S2) by lia ]). }
  assert (Hfc_ng : eval_funcall_save_safe lp b_save m0 (Internal debug_course.f_nop_change_course) nil E0 m0 Vundef).
  { eapply efss_internal_no_gsave with (e := empty_env) (le1 := PTree.empty val) (le2 := PTree.empty val) (m1 := m0) (m2 := m0) (out := Out_normal);
      [ reflexivity
      | constructor; [constructor | constructor | intros x y Hx; inv Hx | constructor | reflexivity]
      | constructor | reflexivity | reflexivity ]. }
  exists lp, b_save, b_col, b_ssf, b_ng, m0; repeat split; try assumption; apply M0.
Qed.

(** Master Export Certificate for Full 69-TU `gSaveBuffer` Framing & Call-Graph Collapse. *)
Definition op_full_70tu_save_framing_certified :=
  ( full69_tus_no_init_addrof_all3,
    op_init_mem_full69_save_and_star3_fn_sep,
    jrb_full69_gsave_fn_in_save_file_40,
    jrb_full69_star3_fn_origin_and_no_escape,
    op_full69_eval_funcall_preserves_star3_fn_ptr_isolation,
    op_full69_scall_star3_caller_unique,
    op_core32_discharges_save_file_all40_leaf_contract,
    op_full69_eval_funcall_save_safe_preserves_star3,
    op_full69_save_framing_nonvacuous_witness ).

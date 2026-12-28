(* ======================================================================= *)
(* OpFull70TuCallCollapse.v -- Part 2/3 of Full 69-TU `gSaveBuffer` Framing*)
(* (`#370` item 5): Operational `ClightBigstep` 69-TU function-pointer     *)
(* isolation (`op_full69_eval_funcall_preserves_star3_fn_ptr_isolation`)   *)
(* and direct+indirect Star-3 call-site uniqueness across ALL 69 TUs       *)
(* (`op_full69_scall_star3_caller_unique`).                                *)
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
From SM64.Proofs.Linked Require Import OpFull70TuSaveOrigin.

Local Open Scope Z_scope.

(** External call contract for function-pointer non-forging: external OS/libc
    calls do not invent pointers to `b0` (`b_collect` / `b_set_sf`). *)
Definition extcall_no_blk_ptr_forge (ge : genv) (b0 : block) : Prop :=
  forall ef vargs m t vres m',
    external_call ef ge vargs m t vres m' ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres.

Lemma f70_eval_exprlist_no_blk :
  forall (ge : genv) id0 b0 e le m al tys vargs,
    Genv.find_symbol ge id0 = Some b0 ->
    env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
    eval_exprlist ge e le m al tys vargs -> exprlist_no_var id0 al = true ->
    Forall (val_no_blk b0) vargs.
Proof.
  intros ge id0 b0 e le m al tys vargs Hsym He Hle Hm Hex; induction Hex; cbn [exprlist_no_var]; intro Hnv; [constructor |].
  apply andb_prop in Hnv as [H1 H2]; constructor; [| exact (IHHex H2)].
  eapply osr_sem_cast_no_blk; [exact (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm) _ _ H H1) | exact H0].
Qed.

Lemma f70_create_undef_no_blk : forall b0 ts, tenv_no_blk b0 (create_undef_temps ts).
Proof.
  intros b0; induction ts as [| [k ty0] r IHr]; intros x v0 Eg;
    [rewrite PTree.gempty in Eg; discriminate | cbn in Eg; destruct (peq x k) as [-> | Hn];
      [rewrite PTree.gss in Eg; inv Eg; exact I | rewrite PTree.gso in Eg by exact Hn; exact (IHr _ _ Eg)]].
Qed.

Lemma f70_bind_params_no_blk :
  forall b0 ps vargs le0 le1,
    tenv_no_blk b0 le0 -> Forall (val_no_blk b0) vargs ->
    bind_parameter_temps ps vargs le0 = Some le1 -> tenv_no_blk b0 le1.
Proof.
  intros b0 ps; induction ps as [| [pid pty] r IH]; intros vargs le0 le1 Hle Hfa Hbp; destruct vargs; cbn in Hbp; try discriminate;
    [inv Hbp; exact Hle | inversion Hfa as [| ? ? Hhd Htl]; subst; eapply IH; [| exact Htl | exact Hbp]].
  intros id0 v0 Eg; destruct (peq id0 pid) as [-> | Hn];
    [rewrite PTree.gss in Eg; inv Eg; exact Hhd | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
Qed.

Lemma f70_alloc_vars_no_blk :
  forall (ge : genv) b0 e m vars e' m',
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> env_no_blk b0 e ->
    alloc_variables ge e m vars e' m' ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ env_no_blk b0 e'.
Proof.
  intros ge b0 e m vars e' m' Hvb Hm He Hal; induction Hal; [repeat split; assumption |].
  apply IHHal; [eapply Mem.valid_block_alloc; eassumption | exact (osr_mem_alloc_no_blk _ _ _ _ _ _ Hm H) |].
  intros id0 b ty0 Eg; destruct (peq id0 id) as [-> | Hn];
    [rewrite PTree.gss in Eg; inv Eg; intro Heq; subst b; exact (Mem.fresh_block_alloc _ _ _ _ _ H Hvb)
    | rewrite PTree.gso in Eg by exact Hn; exact (He _ _ _ Eg)].
Qed.

Lemma f70_free_list_no_blk : forall b0 l m m',
  Mem.valid_block m b0 -> mem_no_blk_ptr b0 m ->
  (forall b lo hi, In (b, lo, hi) l -> b <> b0) ->
  Mem.free_list m l = Some m' -> Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m'.
Proof.
  intros b0 l; induction l as [| [[b lo] hi] r IH]; intros m m' Hvb Hm Hne Hfr; cbn in Hfr; [inv Hfr; split; assumption |].
  destruct (Mem.free m b lo hi) as [m1|] eqn:Ef; [| discriminate].
  eapply IH; [eapply Mem.valid_block_free_1; eassumption | exact (osr_mem_free_no_blk _ _ _ _ _ _ Hm Ef)
             | intros; eapply Hne; right; eassumption | exact Hfr].
Qed.

Lemma f70_assign_loc_no_blk : forall (ge : genv) b0 ty m loc ofs bf v m',
  Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> val_no_blk b0 v ->
  assign_loc ge ty m loc ofs bf v m' ->
  Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m'.
Proof.
  intros ge b0 ty m loc ofs bf v m' Hvb Hm Hv Ha; inv Ha.
  - split; [eapply Mem.store_valid_block_1; eassumption | exact (osr_mem_store_no_blk _ _ _ _ _ _ _ Hm Hv H0)].
  - split; [eapply Mem.storebytes_valid_block_1; eassumption
           | eapply osr_mem_storebytes_no_blk; [exact Hm | intros mv Hin; eapply Hm; eassumption | eassumption]].
  - lazymatch goal with Hsb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hsb end; unfold Mem.storev in *.
    lazymatch goal with Hst : Mem.store ?ch m loc _ (Vint ?n0) = Some m' |- _ =>
      split; [eapply Mem.store_valid_block_1; [exact Hst | exact Hvb]
             | exact (osr_mem_store_no_blk b0 ch m loc (Ptrofs.unsigned ofs) (Vint n0) m' Hm I Hst)] end.
Qed.

Local Lemma f70_no_fn_escape_select_switch : forall id0 n ls,
  ls_no_fn_escape id0 ls = true ->
  stmt_no_fn_escape id0 (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  assert (Hseq : forall id0 l, ls_no_fn_escape id0 l = true -> stmt_no_fn_escape id0 (seq_of_labeled_statement l) = true)
    by (induction l; cbn; auto; intro H; apply andb_prop in H as [H1 H2]; rewrite H1, (IHl H2); reflexivity).
  intros id0 n ls H; apply Hseq; unfold select_switch.
  assert (Hc : forall l, ls_no_fn_escape id0 l = true -> ls_no_fn_escape id0 (select_switch_default l) = true /\
             match select_switch_case n l with Some l1 => ls_no_fn_escape id0 l1 = true | None => True end)
    by (induction l as [| oz s r IH]; cbn; auto; intro H0; apply andb_prop in H0 as [H1 H2]; destruct (IH H2) as [Hd Hc];
        destruct oz as [z|]; [split; auto; destruct (zeq z n); [cbn; rewrite H1, H2; reflexivity | exact Hc]
                             | split; [cbn; rewrite H1, H2; reflexivity | exact Hc]]).
  destruct (Hc ls H) as [Hd Hc']; destruct (select_switch_case n ls); assumption.
Qed.

(** **OPERATIONAL `ClightBigstep` 69-TU FUNCTION-POINTER ISOLATION THEOREM**:
    On UNANNOTATED `ClightBigstep.eval_funcall` over ANY `jrb_linked_full lp`,
    NO execution in all 69 TUs can EVER leak a pointer to `b_collect` or
    `b_set_sf` into memory, temps, locals, or return values! *)
Theorem op_full69_eval_funcall_preserves_star3_fn_ptr_isolation :
  forall lp id0 b0,
    jrb_linked_full lp ->
    (id0 = save_file._save_file_collect_star_or_key \/ id0 = save_file._save_file_set_star_flags) ->
    Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    extcall_no_blk_ptr_forge (globalenv lp) b0 ->
    forall b fd m vargs t m' vres,
      Genv.find_funct_ptr (globalenv lp) b = Some fd ->
      eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
      Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
      Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres.
Proof.
  intros lp id0 b0 Hfull Hid0 Hsym Hext.
  set (ge := globalenv lp) in *.
  set (P_st := fun (e : env) (le : temp_env) (m : mem) (s : statement) (_ : trace) (le' : temp_env) (m' : mem) (out : outcome) =>
    stmt_no_fn_escape id0 s = true ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> env_no_blk b0 e -> tenv_no_blk b0 le ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ tenv_no_blk b0 le' /\
    match out with Out_return (Some (v, _)) => val_no_blk b0 v | _ => True end).
  set (P_fc := fun (m : mem) (fd : fundef) (vargs : list val) (_ : trace) (m' : mem) (vres : val) =>
    (exists bf, Genv.find_funct_ptr ge bf = Some fd) ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres).
  assert (Hmut : forall m fd vargs t m' vres, eval_funcall function_entry2 ge m fd vargs t m' vres -> P_fc m fd vargs t m' vres).
  { apply (eval_funcall_ind2 function_entry2 ge P_st P_fc); subst P_st P_fc; cbn beta.
    - intros; repeat split; auto.
    - intros e le m a1 a2 loc ofs bf v2 v m' Hl Hex Hca Ha Hne Hvb Hm He Hle; clear Hfull.
      cbn [stmt_no_fn_escape] in Hne; apply andb_prop in Hne as [_ H2].
      pose proof (osr_sem_cast_no_blk _ _ _ _ _ _ (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm) _ _ Hex H2) Hca) as Hv.
      destruct (f70_assign_loc_no_blk _ _ _ _ _ _ _ _ _ Hvb Hm Hv Ha) as [Hv' Hm']; repeat split; auto.
    - intros e le m id a v Hex Hne Hvb Hm He Hle; clear Hfull.
      cbn [stmt_no_fn_escape] in Hne; pose proof (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm) _ _ Hex Hne) as Hv.
      split; [exact Hvb | split; [exact Hm | split; [| exact I]]].
      intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hv | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m optid a al tyargs tyres cconv vf vargs f t m' vres _ _ Hal Hff _ _ IH Hne Hvb Hm He Hle; clear Hfull.
      assert (Hal_no : exprlist_no_var id0 al = true)
        by (destruct a; cbn [stmt_no_fn_escape] in Hne; try exact Hne; apply andb_prop in Hne as [_ H2]; exact H2).
      assert (Hfp : exists bf, Genv.find_funct_ptr ge bf = Some f)
        by (unfold Genv.find_funct in Hff; destruct vf; try discriminate Hff; destruct (Ptrofs.eq_dec _ Ptrofs.zero); [eexists; exact Hff | discriminate Hff]).
      destruct (IH Hfp Hvb Hm (f70_eval_exprlist_no_blk _ _ _ _ _ _ _ _ _ Hsym He Hle Hm Hal Hal_no)) as (Hv' & Hm' & Hvr).
      split; [exact Hv' | split; [exact Hm' | split; [| exact I]]].
      destruct optid as [oid|]; cbn [set_opttemp]; [| exact Hle].
      intros k v0 Eg; destruct (peq k oid) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m optid ef al tyargs vargs t m' vres Hal Hec Hne Hvb Hm He Hle; clear Hfull.
      cbn [stmt_no_fn_escape] in Hne.
      destruct (Hext ef vargs m t vres m' Hec Hvb Hm (f70_eval_exprlist_no_blk _ _ _ _ _ _ _ _ _ Hsym He Hle Hm Hal Hne)) as (Hv' & Hm' & Hvr).
      split; [exact Hv' | split; [exact Hm' | split; [| exact I]]].
      destruct optid as [oid|]; cbn [set_opttemp]; [| exact Hle].
      intros k v0 Eg; destruct (peq k oid) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out _ IH1 _ IH2 Hne Hvb Hm He Hle; clear Hfull.
      cbn [stmt_no_fn_escape] in Hne; apply andb_prop in Hne as [H1 H2].
      destruct (IH1 H1 Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _); exact (IH2 H2 Hv1 Hm1 He Hle1).
    - intros e le m s1 s2 t1 le1 m1 out _ IH _ Hne Hvb Hm He Hle; clear Hfull.
      cbn [stmt_no_fn_escape] in Hne; apply andb_prop in Hne as [H1 _]; exact (IH H1 Hvb Hm He Hle).
    - intros e le m a s1 s2 v1 b t le' m' out _ _ _ IH Hne Hvb Hm He Hle; clear Hfull.
      cbn [stmt_no_fn_escape] in Hne; apply andb_prop in Hne as [H12 H3]; apply andb_prop in H12 as [_ H2].
      destruct b; [exact (IH H2 Hvb Hm He Hle) | exact (IH H3 Hvb Hm He Hle)].
    - intros; repeat split; auto.
    - intros e le m a v Hex Hne Hvb Hm He Hle; clear Hfull.
      cbn [stmt_no_fn_escape] in Hne; repeat split; try assumption; exact (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm) _ _ Hex Hne).
    - intros; repeat split; auto.
    - intros; repeat split; auto.
    - intros e le m s1 s2 t le' m' out1 out _ IH Hstop Hne Hvb Hm He Hle; clear Hfull.
      cbn [stmt_no_fn_escape] in Hne; apply andb_prop in Hne as [H1 _].
      destruct (IH H1 Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Ho1); repeat split; try assumption; inv Hstop; exact Ho1.
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out _ IH1 _ _ IH2 Hstop Hne Hvb Hm He Hle; clear Hfull.
      cbn [stmt_no_fn_escape] in Hne; apply andb_prop in Hne as [H1 H2].
      destruct (IH1 H1 Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _); destruct (IH2 H2 Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & Ho2).
      repeat split; try assumption; inv Hstop; exact Ho2.
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out _ IH1 _ _ IH2 _ IH3 Hne Hvb Hm He Hle; clear Hfull.
      cbn [stmt_no_fn_escape] in Hne; apply andb_prop in Hne as [H1 H2].
      destruct (IH1 H1 Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _); destruct (IH2 H2 Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & _).
      apply IH3; [cbn [stmt_no_fn_escape]; rewrite H1, H2; reflexivity | exact Hv2 | exact Hm2 | exact He | exact Hle2].
    - intros e le m a t v n sl le' m' out _ _ _ IH Hne Hvb Hm He Hle; clear Hfull.
      cbn [stmt_no_fn_escape] in Hne; apply andb_prop in Hne as [_ Hsl].
      destruct (IH (f70_no_fn_escape_select_switch _ n sl Hsl) Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Ho1).
      repeat split; try assumption; destruct out; cbn; exact Ho1.
    - intros m f vargs t e le1 le2 m1 m2 out vres m3 Hfe Hex IH Horv Hfr [bf Hff] Hvb Hm Hfa.
      assert (Hne : stmt_no_fn_escape id0 (fn_body f) = true).
      { destruct (jrb_full69_star3_fn_origin_and_no_escape lp bf f Hfull Hff) as (Hne_s & Hne_c & _).
        destruct Hid0 as [-> | ->]; assumption. }
      clear Hfull; inv Hfe.
      lazymatch goal with
      | Hal : alloc_variables _ empty_env m (fn_vars f) e m1,
        Hbp : bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le1 |- _ =>
        destruct (f70_alloc_vars_no_blk ge b0 empty_env m (fn_vars f) e m1 Hvb Hm
                    (fun id b ty Eg => ltac:(unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate)) Hal)
          as (Hv1 & Hm1 & He1);
        pose proof (f70_bind_params_no_blk b0 _ _ _ _ (f70_create_undef_no_blk b0 (fn_temps f)) Hfa Hbp) as Hle1;
        destruct (IH Hne Hv1 Hm1 He1 Hle1) as (Hv2 & Hm2 & _ & Ho2);
        assert (Hbl : forall b lo hi, In (b, lo, hi) (blocks_of_env ge e) -> b <> b0)
          by (intros b lo hi Hinb; unfold blocks_of_env in Hinb; apply in_map_iff in Hinb as ([id [b1 ty1]] & E0 & HinE);
              cbn [block_of_binding] in E0; inv E0; exact (He1 _ _ _ (PTree.elements_complete _ _ _ HinE)));
        destruct (f70_free_list_no_blk b0 _ m2 m3 Hv2 Hm2 Hbl Hfr) as [Hv3 Hm3];
        split; [exact Hv3 | split; [exact Hm3 |]];
        destruct out as [| | | [[v0 ty0]|]]; cbn in Horv; try contradiction;
        [ destruct (fn_return f); cbn in Horv; try contradiction; subst vres; exact I
        | destruct Horv as [_ Hcast]; eapply osr_sem_cast_no_blk; [exact Ho2 | exact Hcast]
        | destruct (fn_return f); cbn in Horv; try contradiction; subst vres; exact I ]
      end.
    - intros m ef targs tres cc vargs t vres m' Hec _ Hvb Hm Hfa; exact (Hext _ _ _ _ _ _ Hec Hvb Hm Hfa). }
  intros b fd m vargs t m' vres Hff Hfc Hvb Hm Hfa; exact (Hmut _ _ _ _ _ _ Hfc (ex_intro _ b Hff) Hvb Hm Hfa).
Qed.

(** **OPERATIONAL `ClightBigstep` STAR-3 CALL-SITE UNIQUENESS (`op_full69_scall_star3_caller_unique`)**:
    In ANY 69-TU linked program `jrb_linked_full lp`, under `mem_no_blk_ptr b0`
    (preserved across ALL 69 TUs by `op_full69_eval_funcall_preserves_star3_fn_ptr_isolation`),
    NO direct OR indirect `Scall` inside ANY linked function `caller` can invoke
    `save_file_collect_star_or_key` unless `caller = interaction.f_interact_star_or_key`,
    or `save_file_set_star_flags` unless `caller = save_file.f_save_file_collect_star_or_key`! *)
Theorem op_full69_scall_star3_caller_unique :
  forall lp id0 b0 b_caller caller e le m optid a al vf,
    jrb_linked_full lp ->
    (id0 = save_file._save_file_collect_star_or_key \/ id0 = save_file._save_file_set_star_flags) ->
    Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    Genv.find_funct_ptr (globalenv lp) b_caller = Some (Internal caller) ->
    (stmt_calls_id id0 (Scall optid a al) = true -> stmt_calls_id id0 (fn_body caller) = true) ->
    stmt_no_fn_escape id0 (Scall optid a al) = true ->
    env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
    eval_expr (globalenv lp) e le m a vf ->
    vf = Vptr b0 Ptrofs.zero ->
    (id0 = save_file._save_file_collect_star_or_key -> caller = interaction.f_interact_star_or_key) /\
    (id0 = save_file._save_file_set_star_flags -> caller = save_file.f_save_file_collect_star_or_key).
Proof.
  intros lp id0 b0 b_caller caller e le m optid a al vf
         Hfull Hid0 Hsym Hff_c Hsub Hne He Hle Hm Hev ->.
  destruct (jrb_full69_star3_fn_origin_and_no_escape lp b_caller caller Hfull Hff_c) as (_ & _ & Hu_ssf & Hu_col).
  clear Hfull.
  destruct a;
    try (cbn [stmt_no_fn_escape] in Hne; apply andb_prop in Hne as [Ha _];
         exfalso; exact (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm) _ _ Hev Ha eq_refl)).
  (* `a = Evar fid ty`: must resolve globally to `b0`, forcing `fid = id0`! *)
  inv Hev; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end;
    lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
    try (exfalso; exact (He _ _ _ ltac:(eassumption) eq_refl));
    try (lazymatch goal with Hld : Mem.loadv _ _ _ = _ |- _ =>
           exfalso; unfold Mem.loadv in Hld;
           exact (osr_mem_load_no_blk b0 _ m _ _ (Vptr b0 Ptrofs.zero) Hm Hld eq_refl) end);
    try (lazymatch goal with Hlb : load_bitfield _ _ _ _ _ _ _ |- _ =>
           inv Hlb; discriminate end);
    lazymatch goal with Hs : Genv.find_symbol ?ge ?fid = Some b0 |- _ =>
    assert (Hfid : fid = id0)
      by (destruct (peq fid id0) as [-> | Hneq]; [reflexivity | exfalso; exact (Genv.global_addresses_distinct ge Hneq Hs Hsym eq_refl)]);
    subst fid;
    assert (Hcall_in : stmt_calls_id id0 (fn_body caller) = true)
      by (apply Hsub; cbn [stmt_calls_id]; apply Pos.eqb_refl);
    split; intros ->; [exact (Hu_col Hcall_in) | exact (Hu_ssf Hcall_in)]
  end.
Qed.


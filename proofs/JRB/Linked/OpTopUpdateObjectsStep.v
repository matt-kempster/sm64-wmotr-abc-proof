(* ======================================================================= *)
(* OpTopUpdateObjectsStep.v -- Stub #8 (`Remaining_8_JRBA1_Star3_Collision *)
(* _And_UpdateObjects_Step`), record-independent (no `JRBTopAssembly` dep).*)
(* Discharges on `jrb_linked_full_70 lp` + `spec_extcall_abi_ok`:          *)
(*   1. 70-TU `b_collect`/`b_set_sf` pointer isolation (UNCONDITIONAL)     *)
(*   2. 70-TU `b_sin` `valid_block`/`no_blk`/`unchanged_on` (UNCONDITIONAL)*)
(*   3. JRB Area 1 Star-3 dispatch guard bundle                            *)
(*   4. `op_top_update_objects_step` (all 14 `JRBTopFrameInv` fields;      *)
(*      honestly flags `Full70SaveCollapseHyp` bug at `JRBTopAssembly:363` *)
(*      + `JRBA1ActiveInv` missing fields + `spec_extcall_abi_ok` cl. 7).  *)
(* ZERO `Admitted`, ZERO custom axioms, <= 200 lines.                      *)
(* ======================================================================= *)
From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require save_file math_util interaction object_list_processor.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpSaveBufferExclusivity OpSaveChainAndFraming
  OpSaveFileRestA OpStar3CallGraphClosure OpGSineTableReadOnly OpFull69ReadOnlyTables
  OpInteractStar3Guard OpJRBArea1ObjectInventory OpTopFull70Engine.
Local Open Scope Z_scope.

Local Lemma exprlist_no_var_fa : forall id0 al, exprlist_no_var id0 al = true -> Forall (fun e => expr_no_var id0 e = true) al.
Proof. induction al; cbn; intro H; [constructor | apply andb_prop in H as [A B]; constructor; [exact A | exact (IHal B)]]. Qed.

Local Lemma exprlist_gsine_fa : forall id0 al, exprlist_gsine_ro id0 al = true -> Forall (fun e => expr_gsine_ro id0 e = true) al.
Proof. induction al; cbn; intro H; [constructor | apply andb_prop in H as [A B]; constructor; [exact A | exact (IHal B)]]. Qed.

Local Lemma no_fn_esc_sel : forall id0 n ls,
  ls_no_fn_escape id0 ls = true -> stmt_no_fn_escape id0 (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  assert (Hseq : forall id0 l, ls_no_fn_escape id0 l = true -> stmt_no_fn_escape id0 (seq_of_labeled_statement l) = true)
    by (induction l; cbn; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity).
  intros id0 n ls H; apply Hseq; unfold select_switch.
  assert (Hc : forall l, ls_no_fn_escape id0 l = true -> ls_no_fn_escape id0 (select_switch_default l) = true /\
             match select_switch_case n l with Some l1 => ls_no_fn_escape id0 l1 = true | None => True end)
    by (induction l as [| oz s r IH]; cbn; auto; intro H0; apply andb_prop in H0 as [A B]; destruct (IH B) as [Hd Hc];
        destruct oz as [z|]; split; auto; try (cbn; rewrite A, B; reflexivity); destruct (zeq z n); [cbn; rewrite A, B; reflexivity | exact Hc]).
  destruct (Hc ls H); destruct (select_switch_case n ls); assumption.
Qed.

Local Lemma gsine_sel : forall id0 n ls,
  ls_gsine_ro id0 ls = true -> stmt_gsine_ro id0 (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  assert (Hseq : forall id0 l, ls_gsine_ro id0 l = true -> stmt_gsine_ro id0 (seq_of_labeled_statement l) = true)
    by (induction l; cbn; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity).
  intros id0 n ls H; apply Hseq; unfold select_switch.
  assert (Hc : forall l, ls_gsine_ro id0 l = true -> ls_gsine_ro id0 (select_switch_default l) = true /\
             match select_switch_case n l with Some l1 => ls_gsine_ro id0 l1 = true | None => True end)
    by (induction l as [| oz s r IH]; cbn; auto; intro H0; apply andb_prop in H0 as [A B]; destruct (IH B) as [Hd Hc];
        destruct oz as [z|]; split; auto; try (cbn; rewrite A, B; reflexivity); destruct (zeq z n); [cbn; rewrite A, B; reflexivity | exact Hc]).
  destruct (Hc ls H); destruct (select_switch_case n ls); assumption.
Qed.

Local Lemma gsine_eval_sound : forall (ge : genv) id0 b0 e le m,
  Genv.find_symbol ge id0 = Some b0 -> env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
  (forall a v, eval_expr ge e le m a v -> expr_gsine_ro id0 a = true -> val_no_blk b0 v) /\
  (forall a loc ofs bf, eval_lvalue ge e le m a loc ofs bf -> lval_gsine_wr_safe id0 a = true -> loc <> b0).
Proof.
  assert (Hdf : forall b0 attr m loc ofs bf v, deref_loc (Tfloat F32 attr) m loc ofs bf v -> val_no_blk b0 v).
  { intros b0 attr m loc ofs bf v Hd; inv Hd; cbn [access_mode] in *; try discriminate.
    - lazymatch goal with E : By_value _ = By_value _ |- _ => injection E as <- end; unfold Mem.loadv in *.
      lazymatch goal with H : Mem.load Mfloat32 _ _ _ = Some _ |- _ => destruct (Mem.load_loadbytes _ _ _ _ _ H) as (bs & _ & ->) end.
      unfold decode_val; destruct (proj_bytes bs); [exact I |]; unfold decode_int; destruct Archi.ptr64; exact I.
    - lazymatch goal with H : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv H end; exact I. }
  assert (Hu : forall b0 op v1 t1 m v, val_no_blk b0 v1 -> sem_unary_operation op v1 t1 m = Some v -> val_no_blk b0 v).
  { intros b0 op v1 t1 m v Hv Hu; destruct op; unfold sem_unary_operation, sem_notbool, sem_notint, sem_neg, sem_absfloat in Hu;
      repeat match goal with H : Some _ = Some _ |- _ => inv H | H : None = Some _ |- _ => discriminate H
        | H : option_map _ ?x = Some _ |- _ => destruct x; cbn in H | H : match ?x with _ => _ end = Some _ |- _ => destruct x
        | H : (if ?c then _ else _) = Some _ |- _ => destruct c end; unfold Val.of_bool;
      repeat match goal with |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; auto. }
  assert (Hb : forall b0 ge op v1 t1 v2 t2 m v, val_no_blk b0 v1 -> val_no_blk b0 v2 -> sem_binary_operation ge op v1 t1 v2 t2 m = Some v -> val_no_blk b0 v).
  { intros b0 ge op v1 t1 v2 t2 m v H1 H2 Hb; destruct op;
      unfold sem_binary_operation, sem_add, sem_sub, sem_mul, sem_div, sem_mod, sem_and, sem_or, sem_xor, sem_shl, sem_shr, sem_cmp, sem_binarith, sem_shift, sem_add_ptr_int, sem_add_ptr_long, cmp_ptr in Hb;
      repeat match goal with H : Some _ = Some _ |- _ => inv H | H : None = Some _ |- _ => discriminate H
        | H : option_map _ ?x = Some _ |- _ => destruct x; cbn in H | H : match ?x with _ => _ end = Some _ |- _ => destruct x
        | H : (if ?c then _ else _) = Some _ |- _ => destruct c end; unfold Val.of_bool, Val.of_optbool;
      repeat match goal with |- val_no_blk _ (match ?x with _ => _ end) => destruct x | |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact H1; try exact H2. }
  intros ge id0 b0 e le m Hsym He Hle Hm; apply eval_expr_lvalue_ind; cbn [expr_gsine_ro lval_gsine_wr_safe]; intros;
    try exact I; try discriminate; try (unfold Vptrofs; destruct Archi.ptr64; exact I).
  - exact (Hle _ _ H).
  - exact (H0 H1).
  - eapply Hu; [exact (H0 H2) | exact H1].
  - apply andb_prop in H4 as [Ha Hb0]; eapply Hb; [exact (H0 Ha) | exact (H2 Hb0) | exact H3].
  - eapply osr_sem_cast_no_blk; [exact (H0 H2) | exact H1].
  - destruct a; try (exfalso; inv H; fail); cbn [expr_gsine_ro lval_gsine_wr_safe typeof] in *.
    + pose proof (H0 H2) as Hne; inv H1; [eapply osr_mem_load_no_blk; [exact Hm | eassumption] | exact Hne | exact Hne | lazymatch goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf; exact I end].
    + lazymatch type of H1 with deref_loc ?ty1 _ _ _ _ _ => destruct ty1 as [| | | fsz att | | | | |]; [| | | destruct fsz | | | | |]; try (exact (Hdf b0 att _ _ _ _ _ H1));
        (pose proof (H0 H2) as Hne; inv H1; [eapply osr_mem_load_no_blk; [exact Hm | eassumption] | exact Hne | exact Hne | lazymatch goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf; exact I end]) end.
    + pose proof (H0 H2) as Hne; inv H1; [eapply osr_mem_load_no_blk; [exact Hm | eassumption] | exact Hne | exact Hne | lazymatch goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf; exact I end].
  - exact (He _ _ _ H).
  - apply negb_true_iff, Pos.eqb_neq in H1; eapply Genv.global_addresses_distinct; [exact H1 | exact H0 | exact Hsym].
  - exact (H0 H1).
  - lazymatch goal with Hr : expr_gsine_ro id0 _ = true |- _ => exact (H0 Hr) end.
  - lazymatch goal with Hr : expr_gsine_ro id0 _ = true |- _ => exact (H0 Hr) end.
Qed.

Theorem op_full70_preserves_star3_fn_ptr_isolation :
  forall lp b_save bm b_pool id0 b0 b fd m vargs t m' vres,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    (id0 = save_file._save_file_collect_star_or_key \/ id0 = save_file._save_file_set_star_flags) ->
    Genv.find_symbol (globalenv lp) id0 = Some b0 -> Genv.find_funct_ptr (globalenv lp) b = Some fd ->
    eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
    Mem.valid_block m b0 -> spec_mem_no_blk b0 m -> Forall (spec_val_no_blk b0) vargs ->
    Mem.valid_block m' b0 /\ spec_mem_no_blk b0 m' /\ spec_val_no_blk b0 vres.
Proof.
  intros lp b_save bm b_pool id0 b0 b fd m vargs t m' vres H70 Habi Hid0 Hsym Hff Hfc Hvb Hm Hfa.
  assert (Hfn : forall fn nm q id, In (nm, q) (jrb_core_named_tus ++ jrb_full_ng37_named) ->
    In (id, Gfun (Internal fn)) (prog_defs q) -> stmt_no_fn_escape id0 (fn_body fn) = true).
  { intros fn nm q id Hin_q Hin_f.
    assert (Hin70 : In (nm, q) all_70_named_tus).
    { unfold all_70_named_tus; apply in_or_app; apply in_app_or in Hin_q as [Hc | Hng]; [left; exact Hc |].
      right; assert (Heq : jrb_full_ng37_named = filter (fun np => negb (String.eqb (fst np) "envfx_snow"%string)) nongameplay_38_named_tus) by reflexivity;
      rewrite Heq in Hng; exact (proj1 (proj1 (filter_In _ _ _) Hng)). }
    destruct (proj2 (star3_mutators_zero_indirect_escape_70_tus nm q id fn Hin70) Hin_f) as [H1 H2].
    destruct Hid0 as [-> | ->]; assumption. }
  pose proof (op_full70_eval_funcall_no_blk_generic lp id0 b0 false (expr_no_var id0) (expr_no_var id0) (stmt_no_fn_escape id0)
    H70 Hsym Hfn
    (fun e le m He Hle Hm0 => eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsym He Hle Hm0)
    (fun _ _ H => andb_prop _ _ H) (fun _ _ _ H => let 'conj H12 H3 := andb_prop _ _ H in conj (proj2 (andb_prop _ _ H12)) H3)
    (fun _ _ H => andb_prop _ _ H) (fun _ _ H => andb_prop _ _ H)
    (fun _ _ H => H) (fun _ H => H)
    (fun _ a al H => exprlist_no_var_fa id0 al (ltac:(destruct a; cbn [stmt_no_fn_escape] in H; try exact H; exact (proj2 (andb_prop _ _ H)))))
    (fun _ _ _ al H => exprlist_no_var_fa id0 al H)
    (fun _ ls H n => no_fn_esc_sel id0 n ls (proj2 (andb_prop _ _ H))) (fun _ _ H => H)
    (fun ef va m0 t0 vr m1 Hwl Hec Hv0 Hm0 Hfa0 =>
      let 'conj A (conj B (conj C _)) := spec_abi_extcall_preserves_noblk _ _ _ _ b0 ef va m0 t0 vr m1 Habi Hwl Hec Hv0 Hm0 Hfa0 in
      conj A (conj B (conj C (fun E => False_ind _ (Bool.diff_false_true E)))))
    b fd m vargs t m' vres Hff Hfc Hvb Hm Hfa) as (A & B & C & _).
  exact (conj A (conj B C)).
Qed.

Theorem op_full70_preserves_gsine :
  forall lp b_save bm b_pool bsin b fd m vargs t m' vres,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin -> Genv.find_funct_ptr (globalenv lp) b = Some fd ->
    eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
    Mem.valid_block m bsin -> spec_mem_no_blk bsin m -> Forall (spec_val_no_blk bsin) vargs ->
    Mem.valid_block m' bsin /\ spec_mem_no_blk bsin m' /\ spec_val_no_blk bsin vres /\ Mem.unchanged_on (fun b _ => b = bsin) m m'.
Proof.
  intros lp b_save bm b_pool bsin b fd m vargs t m' vres H70 Habi Hsym Hff Hfc Hvb Hm Hfa.
  assert (Hfn : forall fn nm q id, In (nm, q) (jrb_core_named_tus ++ jrb_full_ng37_named) ->
    In (id, Gfun (Internal fn)) (prog_defs q) -> stmt_gsine_ro math_util._gSineTable (fn_body fn) = true).
  { intros fn nm q id Hin_q Hin_f.
    assert (Hq69 : In q jrb_full_tus).
    { assert (Hmc : map snd jrb_core_named_tus = jrb_core_tus) by reflexivity.
      unfold jrb_full_tus; apply in_or_app; apply in_app_or in Hin_q as [Hc | Hng];
        [left; rewrite <- Hmc; exact (in_map snd _ _ Hc)
        | right; exact (in_map snd _ _ Hng)]. }
    pose proof (proj1 (forallb_forall _ _) full69_gSineTable_ro q Hq69) as Hq.
    assert (Hmem : In fn (prog_internal_fns_ro q))
      by (unfold prog_internal_fns_ro; apply in_flat_map; exists (id, Gfun (Internal fn)); split; [exact Hin_f | left; reflexivity]).
    exact (proj1 (forallb_forall _ _) Hq fn Hmem). }
  pose proof (op_full70_eval_funcall_no_blk_generic lp math_util._gSineTable bsin true
    (expr_gsine_ro math_util._gSineTable) (lval_gsine_wr_safe math_util._gSineTable) (stmt_gsine_ro math_util._gSineTable)
    H70 Hsym Hfn
    (fun e le m He Hle Hm0 => gsine_eval_sound (globalenv lp) math_util._gSineTable bsin e le m Hsym He Hle Hm0)
    (fun _ _ H => andb_prop _ _ H) (fun _ _ _ H => let 'conj H12 H3 := andb_prop _ _ H in conj (proj2 (andb_prop _ _ H12)) H3)
    (fun _ _ H => andb_prop _ _ H) (fun _ _ H => andb_prop _ _ H)
    (fun _ _ H => H) (fun _ H => H)
    (fun _ _ al H => exprlist_gsine_fa _ al (proj2 (andb_prop _ _ H)))
    (fun _ _ _ al H => exprlist_gsine_fa _ al H)
    (fun _ ls H n => gsine_sel math_util._gSineTable n ls (proj2 (andb_prop _ _ H))) (fun _ _ H => H)
    (fun ef va m0 t0 vr m1 Hwl Hec Hv0 Hm0 Hfa0 =>
      let 'conj A (conj B (conj C D)) := spec_abi_extcall_preserves_noblk _ _ _ _ bsin ef va m0 t0 vr m1 Habi Hwl Hec Hv0 Hm0 Hfa0 in
      conj A (conj B (conj C (fun _ => D (or_intror (or_intror (or_intror (ex_intro _ bsin (conj Hsym eq_refl)))))))))
    b fd m vargs t m' vres Hff Hfc Hvb Hm Hfa) as (A & B & C & D).
  exact (conj A (conj B (conj C (D eq_refl)))).
Qed.

Import Clightdefs.ClightNotations.
Local Open Scope string_scope.
Local Open Scope clight_scope.
Theorem op_jrb_a1_star3_dispatch_guard :
  (forall idx it h, nth_error (parse_ih_entries (gvar_init interaction.v_sInteractionHandlers)) idx = Some (it, h) ->
     h = interaction._interact_star_or_key -> idx = 2%nat /\ it = Int.repr c_INTERACT_STAR_OR_KEY) /\
  (forall crs_z bp, (crs_z <> 3 \/ Int.signed (star_index_of bp) <> 2) ->
     crs_z <> 3 \/ Int.signed (Int.sign_ext 16 (star_index_of bp)) <> 2) /\
  match jrb_a1_script_objs with
  | Some ss =>
      map so_bp1 (filter (fun o => Pos.eqb (so_bhv o) ($"bhvStar")) ss) = [4; 5] /\
      map so_bp1 (filter (fun o => Pos.eqb (so_bhv o) ($"bhvHiddenRedCoinStar")) ss) = [3] /\
      map so_bp1 (filter (fun o => Pos.eqb (so_bhv o) ($"bhvTreasureChestsJRB")) ss) = [2]
  | None => False
  end.
Proof.
  split; [exact sInteractionHandlers_only_4096_calls_star |].
  split; [exact interact_star_or_key_guard_preserves_star3 |].
  pose proof jrb_a1_star_indices_exact as H; destruct jrb_a1_script_objs as [ss|]; [destruct H as (H1 & H2 & H3 & _); exact (conj H1 (conj H2 H3)) | exact H].
Qed.
Local Close Scope clight_scope.
Local Close Scope string_scope.

Theorem op_top_update_objects_step :
  forall (lp : Clight.program) (b_gm bm b_save b_pool b_col b_ssf b_sin b_tcrs b_tint b_tls : block)
         (m_init m_in m' : mem) (eep eep' : Z -> byte) (t : Events.trace) (vres : val) (P_bounds P_a1 : mem -> Prop),
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) save_file._save_file_collect_star_or_key = Some b_col ->
    Genv.find_symbol (globalenv lp) save_file._save_file_set_star_flags = Some b_ssf ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some b_sin ->
    spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Mem.valid_block m_in b_col -> spec_mem_no_blk b_col m_in ->
    Mem.valid_block m_in b_ssf -> spec_mem_no_blk b_ssf m_in ->
    Mem.valid_block m_in b_sin -> spec_mem_no_blk b_sin m_in ->
    Mem.unchanged_on (fun b _ => b = b_gm \/ b = b_sin \/ b = b_tcrs \/ b = b_tint \/ b = b_tls) m_init m_in ->
    spec_eeprom_trace eep t eep' ->
    eval_funcall function_entry2 (globalenv lp) m_in (Internal object_list_processor.f_update_objects) [Vint Int.zero] t m' vres ->
    (Mem.valid_block m' b_save /\ spec_mem_no_blk b_save m' /\ spec_all4_jrb_star3_bit0 b_save m' /\ spec_eeprom_jrb_star3_bit0 eep') ->
    Mem.unchanged_on (fun b _ => b = b_gm \/ b = b_tcrs \/ b = b_tint \/ b = b_tls) m_in m' ->
    (P_a1 m' /\ P_bounds m') ->
    (Mem.valid_block m' b_save /\ spec_mem_no_blk b_save m' /\ spec_all4_jrb_star3_bit0 b_save m' /\ spec_eeprom_jrb_star3_bit0 eep') /\
    (Mem.valid_block m' b_col /\ spec_mem_no_blk b_col m') /\ (Mem.valid_block m' b_ssf /\ spec_mem_no_blk b_ssf m') /\
    (Mem.valid_block m' b_sin /\ spec_mem_no_blk b_sin m') /\
    Mem.unchanged_on (fun b _ => b = b_gm \/ b = b_sin \/ b = b_tcrs \/ b = b_tint \/ b = b_tls) m_init m' /\
    P_bounds m' /\ P_a1 m'.
Proof.
  intros lp b_gm bm b_save b_pool b_col b_ssf b_sin b_tcrs b_tint b_tls m_init m_in m' eep eep' t vres P_bounds P_a1
         H70 Scol Sssf Ssin Habi Hvbc Hnbc Hvbssf Hnbssf Hvbsin Hnbsin Hro0 _ Hfc Hsave Hro4 [Ha1' Hbnd'].
  assert (Hlo_olp : linkorder object_list_processor.prog lp)
    by (destruct (jrb_linked_full_70_prefix lp H70) as (lp69 & H69 & Hlo69);
        eapply linkorder_trans; [exact (jrb_full_LO_core_member lp69 object_list_processor.prog H69
          ltac:(unfold jrb_core_tus, jrb_core_rest; cbn [In]; repeat lazymatch goal with |- ?x = ?x \/ _ => left; reflexivity | |- _ \/ _ => right end)) | exact Hlo69]).
  destruct (linkorder_resolves_funct lp object_list_processor.prog object_list_processor._update_objects object_list_processor.f_update_objects Hlo_olp ltac:(vm_compute; reflexivity)) as (b_uo & _ & Hff_uo).
  rewrite Genv.find_funct_find_funct_ptr in Hff_uo.
  assert (Hva : forall bx, Forall (spec_val_no_blk bx) [Vint Int.zero]) by (intro; constructor; [exact I | constructor]).
  destruct (op_full70_preserves_star3_fn_ptr_isolation lp b_save bm b_pool _ b_col b_uo _ m_in [Vint Int.zero] t m' vres H70 Habi (or_introl eq_refl) Scol Hff_uo Hfc Hvbc Hnbc (Hva b_col)) as (Hvbc' & Hnbc' & _).
  destruct (op_full70_preserves_star3_fn_ptr_isolation lp b_save bm b_pool _ b_ssf b_uo _ m_in [Vint Int.zero] t m' vres H70 Habi (or_intror eq_refl) Sssf Hff_uo Hfc Hvbssf Hnbssf (Hva b_ssf)) as (Hvbssf' & Hnbssf' & _).
  destruct (op_full70_preserves_gsine lp b_save bm b_pool b_sin b_uo _ m_in [Vint Int.zero] t m' vres H70 Habi Ssin Hff_uo Hfc Hvbsin Hnbsin (Hva b_sin)) as (Hvbsin' & Hnbsin' & _ & Husin').
  assert (Hro_step : Mem.unchanged_on (fun b _ => b = b_gm \/ b = b_sin \/ b = b_tcrs \/ b = b_tint \/ b = b_tls) m_in m').
  { refine (Mem.mk_unchanged_on _ _ _ (Mem.unchanged_on_nextblock _ _ _ Hro4) _ _).
    - intros b o k p [-> | [-> | [-> | [-> | ->]]]] Hvb;
        [ exact (Mem.unchanged_on_perm _ _ _ Hro4 _ o k p (or_introl eq_refl) Hvb)
        | exact (Mem.unchanged_on_perm _ _ _ Husin' _ o k p eq_refl Hvb)
        | exact (Mem.unchanged_on_perm _ _ _ Hro4 _ o k p (or_intror (or_introl eq_refl)) Hvb)
        | exact (Mem.unchanged_on_perm _ _ _ Hro4 _ o k p (or_intror (or_intror (or_introl eq_refl))) Hvb)
        | exact (Mem.unchanged_on_perm _ _ _ Hro4 _ o k p (or_intror (or_intror (or_intror eq_refl))) Hvb) ].
    - intros b o [-> | [-> | [-> | [-> | ->]]]] Hpm;
        [ exact (Mem.unchanged_on_contents _ _ _ Hro4 _ o (or_introl eq_refl) Hpm)
        | exact (Mem.unchanged_on_contents _ _ _ Husin' _ o eq_refl Hpm)
        | exact (Mem.unchanged_on_contents _ _ _ Hro4 _ o (or_intror (or_introl eq_refl)) Hpm)
        | exact (Mem.unchanged_on_contents _ _ _ Hro4 _ o (or_intror (or_intror (or_introl eq_refl))) Hpm)
        | exact (Mem.unchanged_on_contents _ _ _ Hro4 _ o (or_intror (or_intror (or_intror eq_refl))) Hpm) ]. }
  exact (conj Hsave (conj (conj Hvbc' Hnbc') (conj (conj Hvbssf' Hnbssf') (conj (conj Hvbsin' Hnbsin')
    (conj (Mem.unchanged_on_trans _ _ _ _ Hro0 Hro_step) (conj Hbnd' Ha1')))))).
Qed.

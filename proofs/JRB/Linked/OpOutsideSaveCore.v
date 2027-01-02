(* OpOutsideSaveCore.v -- Shared ClightBigstep SaveBuffer Infrastructure *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos String Lia Lra.
Import ListNotations.
From Flocq Require Import IEEE754.Binary.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require save_file.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBTopSpec OpStarSpawnAndSave OpJRBCourseAndStar3Unique
  OpPowerOnSavePreservation OpJRBGlueDischarge.

Local Open Scope Z_scope.

Lemma obj_ptr64_false : Archi.ptr64 = false.
Proof. reflexivity. Qed.

Lemma obj_ptrofs_max_unsigned : Ptrofs.max_unsigned = 4294967295.
Proof. vm_compute; reflexivity. Qed.

Definition is_jrb_star3_byte (b_save : block) (b : block) (o : Z) : Prop :=
  b = b_save /\ exists fi cp, 0 <= fi < 4 /\ 0 <= cp < 2 /\ o = jrb_star3_save_ofs fi cp.

Lemma all4_star3_preserved_by_unchanged :
  forall b_save m m',
    Mem.unchanged_on (is_jrb_star3_byte b_save) m m' ->
    all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m'.
Proof.
  intros b_save m m' Hu Hall fi cp Hfi Hcp; destruct (Hall fi cp Hfi Hcp) as (sb & Hld & Hbit).
  exists sb; split; [| exact Hbit]; eapply Mem.load_unchanged_on; [exact Hu | | exact Hld].
  intros o Ho; cbn [size_chunk] in Ho; split; [reflexivity | exists fi, cp; unfold jrb_star3_save_ofs in *; lia].
Qed.

Lemma jrb_star3_bit2_preserved_by_zero_ext_or :
  forall sb sf,
    Int.and sb (Int.repr 4) = Int.zero -> Int.and sf (Int.repr 4) = Int.zero ->
    Int.and (Int.zero_ext 8 (Int.or sb sf)) (Int.repr 4) = Int.zero.
Proof.
  intros sb sf Hsb Hsf; apply Int.same_bits_eq; intros i Hi; rewrite Int.bits_and, Int.bits_zero_ext, Int.bits_zero by lia.
  destruct (zlt i 8); [| rewrite andb_false_l; reflexivity]; rewrite Int.bits_or by lia.
  pose proof (Int.bits_and sb (Int.repr 4) i Hi) as H1; rewrite Hsb, Int.bits_zero in H1.
  pose proof (Int.bits_and sf (Int.repr 4) i Hi) as H2; rewrite Hsf, Int.bits_zero in H2.
  destruct (Int.testbit (Int.repr 4) i); rewrite ?andb_true_r, ?andb_false_r in *; [rewrite <- H1, <- H2 |]; reflexivity.
Qed.

Lemma store_star3_byte_preserves_all4 :
  forall b_save m fi_w ci_w vnew m',
    0 <= fi_w < 4 -> -1 <= ci_w < 25 -> (ci_w = 2 -> Int.and vnew (Int.repr 4) = Int.zero) ->
    Mem.store Mint8unsigned m b_save (112 * fi_w + 12 + ci_w) (Vint vnew) = Some m' ->
    all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m'.
Proof.
  intros b_save m fi_w ci_w vnew m' Hfiw Hciw Hsafe Hst Hall fi cp Hfi Hcp.
  destruct (Z.eq_dec (jrb_star3_save_ofs fi cp) (112 * fi_w + 12 + ci_w)) as [Heq | Hne].
  - unfold jrb_star3_save_ofs in Heq; assert (Hci2 : ci_w = 2 /\ fi = fi_w /\ cp = 0) by lia; destruct Hci2 as (-> & -> & ->).
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hls; cbn [Val.load_result] in Hls.
    exists (Int.zero_ext 8 vnew); split.
    + unfold jrb_star3_save_ofs; replace (112 * fi_w + 56 * 0 + 14) with (112 * fi_w + 12 + 2) by lia; exact Hls.
    + rewrite <- (Int.or_zero vnew); exact (jrb_star3_bit2_preserved_by_zero_ext_or vnew Int.zero (Hsafe eq_refl) (Int.and_zero_l _)).
  - destruct (Hall fi cp Hfi Hcp) as (sb & Hld0 & Hbit0); exists sb; split; [| exact Hbit0].
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst Mint8unsigned b_save (jrb_star3_save_ofs fi cp)); [exact Hld0 | right; cbn [size_chunk]; lia].
Qed.

Local Definition ose_fo_eq (ce : composite_env) (fld : ident) (ms : members) (ofs : Z) : bool :=
  match field_offset ce fld ms with OK (z, Full) => Z.eqb z ofs | _ => false end.

Local Lemma ose_fo_eq_ok : forall ce fld ms ofs, ose_fo_eq ce fld ms ofs = true -> field_offset ce fld ms = OK (ofs, Full).
Proof. intros ce fld ms ofs H; unfold ose_fo_eq in H; destruct (field_offset ce fld ms) as [[z [|]]|]; try discriminate; apply Z.eqb_eq in H; subst; reflexivity. Qed.

Local Definition ose_check_sf_cenv (ce : composite_env) : bool :=
  match ce ! save_file._SaveBuffer, ce ! save_file._SaveFile, ce ! save_file._MainMenuSaveData, ce ! save_file._SaveBlockSignature with
  | Some sb, Some sf, Some mm, Some sg =>
      match co_su sb, co_su sf, co_su mm, co_su sg with
      | Struct, Struct, Struct, Struct =>
          complete_members ce (co_members sb) && complete_members ce (co_members sf) &&
          complete_members ce (co_members mm) && complete_members ce (co_members sg) &&
          Z.eqb (co_sizeof sf) 56 && Z.eqb (co_sizeof mm) 32 && Z.eqb (co_sizeof sg) 4 &&
          ose_fo_eq ce save_file._files (co_members sb) 0 && ose_fo_eq ce save_file._menuData (co_members sb) 448 &&
          ose_fo_eq ce save_file._flags (co_members sf) 8 && ose_fo_eq ce save_file._courseStars (co_members sf) 12 &&
          ose_fo_eq ce save_file._courseCoinScores (co_members sf) 37 && ose_fo_eq ce save_file._coinScoreAges (co_members mm) 0 &&
          ose_fo_eq ce save_file._magic (co_members sg) 0 && ose_fo_eq ce save_file._chksum (co_members sg) 2
      | _, _, _, _ => false end
  | _, _, _, _ => false end.

Local Lemma ose_sf_cenv_self_ok : ose_check_sf_cenv (prog_comp_env save_file.prog) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Definition cenv_has_save_full (ge : genv) : Prop :=
  exists sb sf mm sg,
    (genv_cenv ge) ! save_file._SaveBuffer = Some sb /\ (genv_cenv ge) ! save_file._SaveFile = Some sf /\
    (genv_cenv ge) ! save_file._MainMenuSaveData = Some mm /\ (genv_cenv ge) ! save_file._SaveBlockSignature = Some sg /\
    co_su sb = Struct /\ co_su sf = Struct /\ co_su mm = Struct /\ co_su sg = Struct /\
    sizeof ge (Tstruct save_file._SaveFile noattr) = 56 /\ sizeof ge (Tstruct save_file._MainMenuSaveData noattr) = 32 /\
    sizeof ge (Tstruct save_file._SaveBlockSignature noattr) = 4 /\
    field_offset (genv_cenv ge) save_file._files (co_members sb) = OK (0, Full) /\
    field_offset (genv_cenv ge) save_file._menuData (co_members sb) = OK (448, Full) /\
    field_offset (genv_cenv ge) save_file._flags (co_members sf) = OK (8, Full) /\
    field_offset (genv_cenv ge) save_file._courseStars (co_members sf) = OK (12, Full) /\
    field_offset (genv_cenv ge) save_file._courseCoinScores (co_members sf) = OK (37, Full) /\
    field_offset (genv_cenv ge) save_file._coinScoreAges (co_members mm) = OK (0, Full) /\
    field_offset (genv_cenv ge) save_file._magic (co_members sg) = OK (0, Full) /\
    field_offset (genv_cenv ge) save_file._chksum (co_members sg) = OK (2, Full).

Local Lemma ose_cenv_of_check :
  forall ce, ose_check_sf_cenv ce = true ->
  exists sb sf mm sg,
    ce ! save_file._SaveBuffer = Some sb /\ ce ! save_file._SaveFile = Some sf /\
    ce ! save_file._MainMenuSaveData = Some mm /\ ce ! save_file._SaveBlockSignature = Some sg /\
    co_su sb = Struct /\ co_su sf = Struct /\ co_su mm = Struct /\ co_su sg = Struct /\
    complete_members ce (co_members sb) = true /\ complete_members ce (co_members sf) = true /\
    complete_members ce (co_members mm) = true /\ complete_members ce (co_members sg) = true /\
    co_sizeof sf = 56 /\ co_sizeof mm = 32 /\ co_sizeof sg = 4 /\
    field_offset ce save_file._files (co_members sb) = OK (0, Full) /\
    field_offset ce save_file._menuData (co_members sb) = OK (448, Full) /\
    field_offset ce save_file._flags (co_members sf) = OK (8, Full) /\
    field_offset ce save_file._courseStars (co_members sf) = OK (12, Full) /\
    field_offset ce save_file._courseCoinScores (co_members sf) = OK (37, Full) /\
    field_offset ce save_file._coinScoreAges (co_members mm) = OK (0, Full) /\
    field_offset ce save_file._magic (co_members sg) = OK (0, Full) /\
    field_offset ce save_file._chksum (co_members sg) = OK (2, Full).
Proof.
  intros ce H; unfold ose_check_sf_cenv in H.
  destruct (ce ! save_file._SaveBuffer) as [sb|] eqn:Esb; [| discriminate].
  destruct (ce ! save_file._SaveFile) as [sf|] eqn:Esf; [| discriminate].
  destruct (ce ! save_file._MainMenuSaveData) as [mm|] eqn:Emm; [| discriminate].
  destruct (ce ! save_file._SaveBlockSignature) as [sg|] eqn:Esg; [| discriminate].
  destruct (co_su sb) eqn:U1, (co_su sf) eqn:U2, (co_su mm) eqn:U3, (co_su sg) eqn:U4; try discriminate.
  rewrite !andb_true_iff in H; destruct H as [[[[[[[[[[[[[[H1 H2] H3] H4] H5] H6] H7] H8] H9] H10] H11] H12] H13] H14] H15].
  apply Z.eqb_eq in H5; apply Z.eqb_eq in H6; apply Z.eqb_eq in H7.
  exists sb, sf, mm, sg; repeat split; try assumption; apply ose_fo_eq_ok; assumption.
Qed.

Theorem jrb_linked_core_has_save_full_cenv : forall lp, jrb_linked_core lp -> cenv_has_save_full (globalenv lp).
Proof.
  intros lp Hcore; pose proof (jrb_core_LO_save_file lp Hcore) as LO.
  destruct (ose_cenv_of_check _ ose_sf_cenv_self_ok)
    as (sb & sf & mm & sg & Esb & Esf & Emm & Esg & U1 & U2 & U3 & U4 & C1 & C2 & C3 & C4 & S1 & S2 & S3 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  assert (Hsb_l : (genv_cenv (globalenv lp)) ! save_file._SaveBuffer = Some sb) by (exact (linkorder_genv_cenv_extends lp _ _ _ LO Esb)).
  assert (Hsf_l : (genv_cenv (globalenv lp)) ! save_file._SaveFile = Some sf) by (exact (linkorder_genv_cenv_extends lp _ _ _ LO Esf)).
  assert (Hmm_l : (genv_cenv (globalenv lp)) ! save_file._MainMenuSaveData = Some mm) by (exact (linkorder_genv_cenv_extends lp _ _ _ LO Emm)).
  assert (Hsg_l : (genv_cenv (globalenv lp)) ! save_file._SaveBlockSignature = Some sg) by (exact (linkorder_genv_cenv_extends lp _ _ _ LO Esg)).
  exists sb, sf, mm, sg; repeat split; try assumption;
    try (cbn [sizeof]; rewrite ?Hsf_l, ?Hmm_l, ?Hsg_l; assumption);
    first [ rewrite (linkorder_field_offset_agree_ge lp save_file.prog _ _ LO C1); assumption
          | rewrite (linkorder_field_offset_agree_ge lp save_file.prog _ _ LO C2); assumption
          | rewrite (linkorder_field_offset_agree_ge lp save_file.prog _ _ LO C3); assumption
          | rewrite (linkorder_field_offset_agree_ge lp save_file.prog _ _ LO C4); assumption ].
Qed.

Theorem jrb_linked_core_resolves_all_save_fns :
  forall lp, jrb_linked_core lp ->
    resolves_lp lp save_file._save_file_get_flags (Internal save_file.f_save_file_get_flags) /\
    resolves_lp lp save_file._save_file_get_max_coin_score (Internal save_file.f_save_file_get_max_coin_score) /\
    resolves_lp lp save_file._save_file_get_course_coin_score (Internal save_file.f_save_file_get_course_coin_score) /\
    resolves_lp lp save_file._save_file_get_star_flags (Internal save_file.f_save_file_get_star_flags) /\
    resolves_lp lp save_file._get_coin_score_age (Internal save_file.f_get_coin_score_age) /\
    resolves_lp lp save_file._calc_checksum (Internal save_file.f_calc_checksum) /\
    resolves_lp lp save_file._set_coin_score_age (Internal save_file.f_set_coin_score_age) /\
    resolves_lp lp save_file._touch_coin_score_age (Internal save_file.f_touch_coin_score_age) /\
    resolves_lp lp save_file._touch_high_score_ages (Internal save_file.f_touch_high_score_ages) /\
    resolves_lp lp save_file._add_save_block_signature (Internal save_file.f_add_save_block_signature) /\
    resolves_lp lp save_file._write_eeprom_data (Internal save_file.f_write_eeprom_data) /\
    resolves_lp lp save_file._save_main_menu_data (Internal save_file.f_save_main_menu_data) /\
    resolves_lp lp save_file._save_file_do_save (Internal save_file.f_save_file_do_save) /\
    resolves_lp lp save_file._save_file_erase (Internal save_file.f_save_file_erase) /\
    resolves_lp lp save_file._save_file_copy (Internal save_file.f_save_file_copy) /\
    resolves_lp lp save_file._save_file_set_flags (Internal save_file.f_save_file_set_flags) /\
    resolves_lp lp save_file._save_file_clear_flags (Internal save_file.f_save_file_clear_flags) /\
    resolves_lp lp save_file._save_file_set_cannon_unlocked (Internal save_file.f_save_file_set_cannon_unlocked) /\
    resolves_lp lp save_file._save_file_set_star_flags (Internal save_file.f_save_file_set_star_flags) /\
    resolves_lp lp save_file._save_file_collect_star_or_key (Internal save_file.f_save_file_collect_star_or_key).
Proof.
  intros lp Hcore; pose proof (jrb_core_LO_save_file lp Hcore) as LO.
  repeat split; (eapply SymbolicLinking.linkorder_resolves_funct; [exact LO | match goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end]).
Qed.

(* ======================================================================= *)
(* 2. Generic `ClightBigstep` State-Invariant Engine (`exec_stmt_inv`)     *)
(* ======================================================================= *)

Fixpoint stmt_ok (PS : ident -> expr -> Prop) (PA : expr -> expr -> Prop) (PC : option ident -> expr -> list expr -> Prop) (s : statement) : Prop :=
  match s with
  | Sskip | Sbreak | Scontinue | Sgoto _ | Sreturn _ => True
  | Sset id rhs => PS id rhs
  | Sassign lhs rhs => PA lhs rhs
  | Scall opt fn args => PC opt fn args
  | Sbuiltin _ _ _ _ => False
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 => stmt_ok PS PA PC s1 /\ stmt_ok PS PA PC s2
  | Slabel _ s1 => stmt_ok PS PA PC s1
  | Sswitch _ ls => ls_ok PS PA PC ls
  end
with ls_ok (PS : ident -> expr -> Prop) (PA : expr -> expr -> Prop) (PC : option ident -> expr -> list expr -> Prop) (ls : labeled_statements) : Prop :=
  match ls with LSnil => True | LScons _ s rest => stmt_ok PS PA PC s /\ ls_ok PS PA PC rest end.

Local Lemma ls_ok_select : forall PS PA PC n ls, ls_ok PS PA PC ls -> stmt_ok PS PA PC (seq_of_labeled_statement (select_switch n ls)).
Proof.
  assert (Hseq : forall PS PA PC ls, ls_ok PS PA PC ls -> stmt_ok PS PA PC (seq_of_labeled_statement ls)) by (induction ls; cbn; auto; intros [H1 H2]; auto).
  intros PS PA PC n ls H; apply Hseq; unfold select_switch.
  assert (Hc : forall l, ls_ok PS PA PC l -> ls_ok PS PA PC (select_switch_default l) /\ match select_switch_case n l with Some l1 => ls_ok PS PA PC l1 | None => True end)
    by (induction l as [| [z|] s0 r IH]; cbn; auto; intros [Hs Hr]; destruct (IH Hr) as [Hd Hc]; split; auto; destruct (zeq z n); [split; assumption | exact Hc]).
  destruct (Hc ls H) as [Hd Hc']; destruct (select_switch_case n ls); assumption.
Qed.

(** One-stop inductive `ClightBigstep` invariant theorem: handles `Ssequence`,
    `Sifthenelse`, `Sloop`, `Sswitch`, `Slabel`, `Sreturn` automatically! *)
Lemma exec_stmt_inv :
  forall ge e (I : temp_env -> mem -> Prop) PS PA PC,
    (forall le m id rhs v, I le m -> PS id rhs -> eval_expr ge e le m rhs v -> I (PTree.set id v le) m) ->
    (forall le m lhs rhs b ofs bf v v' m', I le m -> PA lhs rhs ->
       eval_lvalue ge e le m lhs b ofs bf -> eval_expr ge e le m rhs v ->
       sem_cast v (typeof rhs) (typeof lhs) m = Some v' -> assign_loc ge (typeof lhs) m b ofs bf v' m' -> I le m') ->
    (forall le m opt fn args tyargs tyres cc vf fd vargs t m' vres, I le m -> PC opt fn args ->
       classify_fun (typeof fn) = fun_case_f tyargs tyres cc ->
       eval_expr ge e le m fn vf -> eval_exprlist ge e le m args tyargs vargs ->
       Genv.find_funct ge vf = Some fd -> eval_funcall function_entry2 ge m fd vargs t m' vres -> I (set_opttemp opt vres le) m') ->
    forall le m s t le' m' out,
      exec_stmt function_entry2 ge e le m s t le' m' out ->
      stmt_ok PS PA PC s -> I le m -> I le' m'.
Proof.
  intros ge e I PS PA PC HS HA HC le m s t le' m' out Hex Hp Hi.
  assert (Hgo : forall e0 le0 m0 s0 t0 le1 m1 out0,
            exec_stmt function_entry2 ge e0 le0 m0 s0 t0 le1 m1 out0 -> e0 = e -> stmt_ok PS PA PC s0 -> I le0 m0 -> I le1 m1).
  { intros e0 le0 m0 s0 t0 le1 m1 out0 Hx; induction Hx; intros Ee Hp0 Hi0; subst; cbn in Hp0;
      try exact Hi0; try contradiction;
      try (eapply HS; eassumption);
      try (eapply HA; eassumption);
      try (eapply HC; eassumption);
      try (destruct Hp0 as [H1 H2]; exact (IHHx3 eq_refl (conj H1 H2) (IHHx2 eq_refl H2 (IHHx1 eq_refl H1 Hi0))));
      try (destruct Hp0 as [H1 H2]; exact (IHHx2 eq_refl H2 (IHHx1 eq_refl H1 Hi0)));
      try (destruct Hp0 as [H1 H2]; destruct b; [exact (IHHx eq_refl H1 Hi0) | exact (IHHx eq_refl H2 Hi0)]);
      try (destruct Hp0 as [H1 _]; exact (IHHx eq_refl H1 Hi0));
      try (exact (IHHx eq_refl (ls_ok_select _ _ _ _ _ Hp0) Hi0));
      try (exact (IHHx eq_refl Hp0 Hi0)). }
  exact (Hgo _ _ _ _ _ _ _ _ Hex eq_refl Hp Hi).
Qed.

Lemma eval_funcall_no_vars_body :
  forall ge m f vargs t m' vres, fn_vars f = nil ->
    eval_funcall function_entry2 ge m (Internal f) vargs t m' vres ->
    exists le0 le' out, bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le0 /\
      exec_stmt function_entry2 ge empty_env le0 m (fn_body f) t le' m' out.
Proof.
  intros ge m f vargs t m' vres Hnv Hfc; inv Hfc;
    lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
    lazymatch goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => rewrite Hnv in Hal; inv Hal end;
    lazymatch goal with Hfr : Mem.free_list _ _ = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end; eauto.
Qed.

Local Fixpoint sf_pure_s (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sgoto _ | Sset _ _ | Sreturn _ => true
  | Sassign _ _ | Scall _ _ _ | Sbuiltin _ _ _ _ => false
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 => sf_pure_s s1 && sf_pure_s s2
  | Slabel _ s1 => sf_pure_s s1
  | Sswitch _ ls => sf_pure_ls ls
  end
with sf_pure_ls (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ s r => sf_pure_s s && sf_pure_ls r end.

Local Lemma sf_pure_ok : forall PS PA PC s, (forall id rhs, PS id rhs) -> sf_pure_s s = true -> stmt_ok PS PA PC s.
Proof.
  fix IH 4; intros PS PA PC s Hps; destruct s; cbn; intro H; try exact I; try apply Hps; try discriminate;
    try (apply andb_true_iff in H as [H1 H2]; split; [apply IH; assumption | apply IH; assumption]); try (apply IH; assumption).
  clear -IH Hps H; induction l; cbn in *; [exact I | apply andb_true_iff in H as [H1 H2]; split; [apply IH; assumption | exact (IHl H2)]].
Qed.

Lemma sf_getters_readonly :
  forall lp m vargs t m' vres, jrb_linked_core lp ->
    (eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_get_flags) vargs t m' vres -> m' = m) /\
    (eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_get_course_coin_score) vargs t m' vres -> m' = m) /\
    (eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_get_star_flags) vargs t m' vres -> m' = m) /\
    (eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_get_coin_score_age) vargs t m' vres -> m' = m) /\
    (eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_calc_checksum) vargs t m' vres -> m' = m) /\
    (eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_get_max_coin_score) vargs t m' vres -> m' = m).
Proof.
  assert (Hleaf : forall ge f, fn_vars f = nil -> sf_pure_s (fn_body f) = true ->
            forall m vargs t m' vres, eval_funcall function_entry2 ge m (Internal f) vargs t m' vres -> m' = m).
  { intros ge f Hnv Hp m vargs t m' vres Hfc; destruct (eval_funcall_no_vars_body _ _ _ _ _ _ _ Hnv Hfc) as (? & ? & ? & _ & Hex).
    exact (exec_stmt_inv ge empty_env (fun _ mx => mx = m) (fun _ _ => True) (fun _ _ => False) (fun _ _ _ => False)
             (fun _ _ _ _ _ H _ _ => H) (fun _ _ _ _ _ _ _ _ _ _ _ H => False_ind _ H) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H => False_ind _ H)
             _ _ _ _ _ _ _ Hex (sf_pure_ok _ _ _ _ (fun _ _ => I) Hp) eq_refl). }
  intros lp m vargs t m' vres Hcore;
    do 5 (split; [apply Hleaf; [reflexivity | vm_cast_no_check (eq_refl true)] |]).
  intros Hfc; destruct (jrb_linked_core_resolves_all_save_fns lp Hcore) as (_ & _ & (b_cs & Hs_cs & Hf_cs) & (b_sf & Hs_sf & Hf_sf) & (b_ca & Hs_ca & Hf_ca) & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_get_max_coin_score _ _ _ _ eq_refl Hfc) as (? & ? & ? & _ & Hex).
  eapply (exec_stmt_inv (globalenv lp) empty_env (fun _ mx => mx = m) (fun _ _ => True) (fun _ _ => False)
    (fun _ fn _ => exists id ty b f0, fn = Evar id ty /\ access_mode ty = By_reference /\ fn_vars f0 = nil /\ sf_pure_s (fn_body f0) = true /\
                     Genv.find_symbol (globalenv lp) id = Some b /\ Genv.find_funct (globalenv lp) (Vptr b Ptrofs.zero) = Some (Internal f0)));
    [exact (fun _ _ _ _ _ H _ _ => H) | intros; contradiction | | exact Hex | | reflexivity].
  - clear Hex Hcore; intros le m0 opt fn args tyargs tyres cc vf fd vargs0 t0 m1 vres0 -> (id & ty & b & f0 & -> & Ham & Hnv & Hpu & Hs & Hf) _ Hvf _ Hff Hfc0.
    inv Hvf; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [lazymatch goal with Hg : empty_env ! _ = Some _ |- _ => unfold empty_env in Hg; rewrite PTree.gempty in Hg; discriminate end | lazymatch goal with Hs2 : Genv.find_symbol _ id = Some _ |- _ => rewrite Hs in Hs2; injection Hs2 as <- end] end;
      lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; lazymatch goal with E : access_mode _ = _ |- _ => cbn [typeof] in E; rewrite Ham in E; try discriminate end end;
      rewrite Hf in Hff; inv Hff; exact (Hleaf _ _ Hnv Hpu _ _ _ _ _ Hfc0).
  - cbn [fn_body save_file.f_save_file_get_max_coin_score stmt_ok]; repeat split; try exact I;
      first [ exists save_file._save_file_get_star_flags; eexists; exists b_sf, save_file.f_save_file_get_star_flags;
              split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [vm_cast_no_check (eq_refl true) | split; assumption]]]]
            | exists save_file._save_file_get_course_coin_score; eexists; exists b_cs, save_file.f_save_file_get_course_coin_score;
              split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [vm_cast_no_check (eq_refl true) | split; assumption]]]]
            | exists save_file._get_coin_score_age; eexists; exists b_ca, save_file.f_get_coin_score_age;
              split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [vm_cast_no_check (eq_refl true) | split; assumption]]]] ].
Qed.

(* ======================================================================= *)
(* 3. Compact Lvalue & Statement Evaluators (ZERO Brittle Hypothesis Names)*)
(* ======================================================================= *)

Lemma ose_eval_fn :
  forall (ge : genv) e le m id ty b fd vf,
    e ! id = None -> Genv.find_symbol ge id = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> access_mode ty = By_reference ->
    eval_expr ge e le m (Evar id ty) vf -> Genv.find_funct ge vf = Some fd -> vf = Vptr b Ptrofs.zero.
Proof.
  intros ge e le m id ty b fd vf He Hs Hf Ham Hv _; inv Hv;
    lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [congruence | rewrite Hs in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end] end;
    lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof] in *; rewrite Ham in *; try discriminate; reflexivity end.
Qed.

Lemma ose_call_resolve :
  forall {ge : genv} {le m id ta tr cc b fd vf fd'},
    Genv.find_symbol ge id = Some b ->
    Genv.find_funct_ptr ge b = Some fd ->
    eval_expr ge empty_env le m (Evar id (Tfunction ta tr cc)) vf ->
    Genv.find_funct ge vf = Some fd' ->
    fd' = fd.
Proof.
  intros ge le m id ta tr cc b fd vf fd' Hs Hf Hv Hff.
  inv Hv; [lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | rewrite Hs in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end] end];
  lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate end;
  cbn [Genv.find_funct] in Hff; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [congruence | contradiction].
Qed.

Lemma ose_call_resolve_lp :
  forall {lp le m id ta tr cc fd vf fd'},
    resolves_lp lp id fd ->
    eval_expr (globalenv lp) empty_env le m (Evar id (Tfunction ta tr cc)) vf ->
    Genv.find_funct (globalenv lp) vf = Some fd' ->
    fd' = fd.
Proof.
  intros lp le m id ta tr cc fd vf fd' (b & Hs & Hf) Hv Hff.
  exact (ose_call_resolve Hs Hf Hv Hff).
Qed.

Lemma ose_eval_gshort :
  forall (ge : genv) le m id b z v,
    Genv.find_symbol ge id = Some b -> Mem.load Mint16signed m b 0 = Some (Vint (Int.repr z)) ->
    eval_expr ge empty_env le m (Evar id tshort) v -> v = Vint (Int.repr z).
Proof.
  intros ge le m id b z v Hs Hld Hv; inv Hv;
    lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [lazymatch goal with Hg : empty_env ! _ = Some _ |- _ => unfold empty_env in Hg; rewrite PTree.gempty in Hg; discriminate end | rewrite Hs in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end] end;
    lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode tshort] in *; try discriminate;
      lazymatch goal with E : By_value _ = By_value _ |- _ => injection E as <- end;
      unfold Mem.loadv in *; rewrite Ptrofs.unsigned_zero, Hld in *; congruence end.
Qed.

Lemma ose_gvar_store_other :
  forall (ge : genv) e le m b_save id ty b o bf v' m',
    e ! id = None -> Genv.find_symbol ge save_file._gSaveBuffer = Some b_save -> id <> save_file._gSaveBuffer ->
    eval_lvalue ge e le m (Evar id ty) b o bf -> assign_loc ge ty m b o bf v' m' ->
    b <> b_save /\ Mem.unchanged_on (fun b0 _ => b0 = b_save) m m' /\
    (forall b_x id_x, Genv.find_symbol ge id_x = Some b_x -> id <> id_x -> Mem.unchanged_on (fun b0 _ => b0 = b_x) m m').
Proof.
  intros ge e le m b_save id ty b o bf v' m' He Hs Hne Hl Ha.
  inv Hl; [congruence |]; lazymatch goal with Hfs : Genv.find_symbol _ id = Some _ |- _ =>
    assert (Hnb : b <> b_save) by (intros ->; apply Hne; eapply Genv.genv_vars_inj; eassumption);
    assert (Hstore : forall b0, b <> b0 -> Mem.unchanged_on (fun b1 _ => b1 = b0) m m') by
      (intros b0 Hn0; inv Ha;
        [ eapply Mem.store_unchanged_on; [eassumption | intros ? _ ->; exact (Hn0 eq_refl)]
        | eapply Mem.storebytes_unchanged_on; [eassumption | intros ? _ ->; exact (Hn0 eq_refl)] ]);
    refine (conj Hnb (conj (Hstore b_save Hnb) _)); intros b_x id_x Hx Hnx; apply Hstore; intros ->; apply Hnx; eapply Genv.genv_vars_inj; eassumption end.
Qed.

Lemma ose_int_bounds : Int.min_signed = -2147483648 /\ Int.max_signed = 2147483647 /\ Int.max_unsigned = 4294967295.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma ose_files_cp_addr :
  forall ge e le m b_save fi_e fi cp b ofs bf,
    e ! save_file._gSaveBuffer = None -> cenv_has_save_full ge -> Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    typeof fi_e = tint ->
    (forall v, eval_expr ge e le m fi_e v -> v = Vint (Int.repr fi)) -> 0 <= fi < 4 -> 0 <= cp < 2 ->
    eval_lvalue ge e le m
      (Ederef (Ebinop Oadd (Ederef (Ebinop Oadd
        (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr))
          save_file._files (tarray (tarray (Tstruct save_file._SaveFile noattr) 2) 4))
        fi_e (tptr (tarray (Tstruct save_file._SaveFile noattr) 2))) (tarray (Tstruct save_file._SaveFile noattr) 2))
        (Econst_int (Int.repr cp) tint) (tptr (Tstruct save_file._SaveFile noattr)))
        (Tstruct save_file._SaveFile noattr)) b ofs bf ->
    b = b_save /\ Ptrofs.unsigned ofs = 112 * fi + 56 * cp /\ bf = Full.
Proof.
  intros ge e le m b_save fi_e fi cp b ofs bf He Hce Hs Hty_fi Hfi_u Hfi_r Hcp_r Hl.
  destruct Hce as (sb & sf & _ & _ & Hsb & _ & _ & _ & Usb & _ & _ & _ & Hsz_sf & _ & _ & Hf_files & _).
  inv Hl; lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int _ _) _) _ |- _ => inv H1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  lazymatch goal with H1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv H1;
    lazymatch goal with H2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv H2 end;
    lazymatch goal with H3 : deref_loc _ _ _ _ _ _ |- _ => inv H3; cbn [typeof access_mode] in *; try discriminate; try (lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end end.
  lazymatch goal with H1 : eval_expr _ _ _ _ (Ebinop Oadd (Efield _ _ _) _ _) _ |- _ => inv H1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  lazymatch goal with H1 : eval_expr _ _ _ _ (Efield _ save_file._files _) _ |- _ => inv H1;
    lazymatch goal with H2 : eval_lvalue _ _ _ _ (Efield _ save_file._files _) _ _ _ |- _ => inv H2; [| cbn [typeof] in *; discriminate] end;
    lazymatch goal with H3 : deref_loc _ _ _ _ _ _ |- _ => inv H3; cbn [typeof access_mode] in *; try discriminate; try (lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end end.
  lazymatch goal with H1 : eval_expr _ _ _ _ (Evar save_file._gSaveBuffer _) _ |- _ => inv H1;
    lazymatch goal with H2 : eval_lvalue _ _ _ _ (Evar save_file._gSaveBuffer _) _ _ _ |- _ => inv H2; [congruence | rewrite Hs in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end] end;
    lazymatch goal with H3 : deref_loc _ _ _ _ _ _ |- _ => inv H3; cbn [typeof access_mode] in *; try discriminate; try (lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end end.
  try (lazymatch goal with Et : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Et; injection Et as <- <- end);
  try (lazymatch goal with Et : Tstruct _ _ = Tstruct _ _ |- _ => injection Et as <- <- end);
  rewrite Hsb in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end;
  rewrite Hf_files in *; lazymatch goal with E : OK _ = OK _ |- _ => inv E end.
  lazymatch goal with H1 : eval_expr _ _ _ _ fi_e _ |- _ => specialize (Hfi_u _ H1); subst end.
  lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  do 2 (match goal with H1 : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    rewrite ?Hty_fi in H1; cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int tint] in H1; rewrite ?obj_ptr64_false in H1; inv H1 end).
  split; [reflexivity | split; [| reflexivity]].
  cbn [sizeof] in Hsz_sf; rewrite Hsz_sf; change (56 * Z.max 0 2) with 112;
  change (Ptrofs.repr 0) with Ptrofs.zero; rewrite !Ptrofs.add_zero_l;
  unfold Ptrofs.add, Ptrofs.mul, Ptrofs.of_ints;
  rewrite !Int.signed_repr by (destruct ose_int_bounds as (? & ? & _); lia);
  rewrite (Ptrofs.unsigned_repr 112), (Ptrofs.unsigned_repr 56), (Ptrofs.unsigned_repr fi), (Ptrofs.unsigned_repr cp) by (rewrite obj_ptrofs_max_unsigned; lia);
  rewrite (Ptrofs.unsigned_repr (112 * fi)), (Ptrofs.unsigned_repr (56 * cp)) by (rewrite obj_ptrofs_max_unsigned; lia);
  rewrite Ptrofs.unsigned_repr by (rewrite obj_ptrofs_max_unsigned; lia); lia.
Qed.

Lemma ose_files_cp_expr :
  forall ge e le m b_save fi_e fi cp v,
    e ! save_file._gSaveBuffer = None -> cenv_has_save_full ge -> Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    typeof fi_e = tint ->
    (forall v0, eval_expr ge e le m fi_e v0 -> v0 = Vint (Int.repr fi)) -> 0 <= fi < 4 -> 0 <= cp < 2 ->
    eval_expr ge e le m
      (Ebinop Oadd (Ederef (Ebinop Oadd
        (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr))
          save_file._files (tarray (tarray (Tstruct save_file._SaveFile noattr) 2) 4))
        fi_e (tptr (tarray (Tstruct save_file._SaveFile noattr) 2))) (tarray (Tstruct save_file._SaveFile noattr) 2))
        (Econst_int (Int.repr cp) tint) (tptr (Tstruct save_file._SaveFile noattr))) v ->
    v = Vptr b_save (Ptrofs.repr (112 * fi + 56 * cp)).
Proof.
  intros ge e le m b_save fi_e fi cp v He Hce Hs Hty_fi Hfi_u Hfi_r Hcp_r Hv.
  destruct v as [| | | | | b o];
    [exfalso; inv Hv; [
      lazymatch goal with H1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv H1; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate; try (lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end end;
      lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H2; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hs0 : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int] in Hs0; rewrite ?obj_ptr64_false in Hs0; discriminate end
    | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end].. |].
  destruct (ose_files_cp_addr ge e le m b_save fi_e fi cp b o Full He Hce Hs Hty_fi Hfi_u Hfi_r Hcp_r (eval_Ederef _ _ _ _ _ _ _ _ Hv)) as (-> & Ho & _).
  f_equal; rewrite <- Ho, Ptrofs.repr_unsigned; reflexivity.
Qed.

Lemma ose_sf_field_store :
  forall ge le m b_save fi_e fi fld ty chk_w ofs sz m' b o bf v',
    cenv_has_save_full ge -> Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    typeof fi_e = tint ->
    (forall v, eval_expr ge empty_env le m fi_e v -> v = Vint (Int.repr fi)) -> 0 <= fi < 4 ->
    (exists sf, (genv_cenv ge) ! save_file._SaveFile = Some sf /\ co_su sf = Struct /\ field_offset (genv_cenv ge) fld (co_members sf) = OK (ofs, Full)) ->
    (forall fi0 cp0, 0 <= fi0 < 4 -> 0 <= cp0 < 2 -> jrb_star3_save_ofs fi0 cp0 < 112 * fi + ofs \/ 112 * fi + ofs + sz <= jrb_star3_save_ofs fi0 cp0) ->
    access_mode ty = By_value chk_w -> size_chunk chk_w = sz ->
    eval_lvalue ge empty_env le m
      (Efield (Ederef (Ebinop Oadd (Ederef (Ebinop Oadd
        (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr))
          save_file._files (tarray (tarray (Tstruct save_file._SaveFile noattr) 2) 4))
        fi_e (tptr (tarray (Tstruct save_file._SaveFile noattr) 2))) (tarray (Tstruct save_file._SaveFile noattr) 2))
        (Econst_int (Int.repr 0) tint) (tptr (Tstruct save_file._SaveFile noattr)))
        (Tstruct save_file._SaveFile noattr)) fld ty) b o bf ->
    assign_loc ge ty m b o bf v' m' ->
    0 <= ofs <= 52 ->
    Mem.unchanged_on (is_jrb_star3_byte b_save) m m' /\
    (forall b0, b0 <> b_save -> Mem.unchanged_on (fun b1 _ => b1 = b0) m m').
Proof.
  intros ge le m b_save fi_e fi fld ty chk_w ofs sz m' b o bf v' Hce Hs Hty_fi Hfi_u Hfi_r (sf & Hsf & Usf & Hfo) Hdis Ham Hsz Hl Ha Hofs.
  inv Hl; [| cbn [typeof] in *; discriminate]; lazymatch goal with H1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
    inv H1; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate; try (lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end;
    lazymatch goal with H2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ =>
      eapply ose_files_cp_addr in H2; [destruct H2 as (Hb & Ho & _); rewrite Hb in Ha | apply PTree.gempty | exact Hce | exact Hs | exact Hty_fi | exact Hfi_u | exact Hfi_r | lia] end end.
  try (lazymatch goal with Et : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Et; injection Et as <- <- end);
  try (lazymatch goal with Et : Tstruct _ _ = Tstruct _ _ |- _ => injection Et as <- <- end);
  rewrite Hsf in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end;
  rewrite Hfo in *; lazymatch goal with E : OK _ = OK _ |- _ => injection E as <- <- end;
  inv Ha; rewrite Ham in *; try discriminate; lazymatch goal with E : By_value _ = By_value _ |- _ => injection E as <- end; unfold Mem.storev in *.
  split; [eapply Mem.store_unchanged_on; [eassumption | intros ofx Hofx [_ (f0 & c0 & Hf0 & Hc0 & ->)]; specialize (Hdis f0 c0 Hf0 Hc0);
          unfold Ptrofs.add in Hofx; rewrite Ho, (Ptrofs.unsigned_repr ofs), Ptrofs.unsigned_repr in Hofx by (rewrite obj_ptrofs_max_unsigned; lia); lia]
        | intros b0 Hne; eapply Mem.store_unchanged_on; [eassumption | intros ? _ E; exact (Hne (eq_sym E))]].
Qed.

Lemma ose_sub1 :
  forall ge le m id z,
    le ! id = Some (Vint (Int.repr z)) -> 1 <= z <= 4 ->
    forall v, eval_expr ge empty_env le m (Ebinop Osub (Etempvar id tshort) (Econst_int (Int.repr 1) tint) tint) v -> v = Vint (Int.repr (z - 1)).
Proof.
  intros ge le m id z Hle Hz v Hv; inv Hv; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
    lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Ht; [lazymatch goal with E : le ! id = Some _ |- _ => rewrite Hle in E; injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hs : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hs; unfold sem_binary_operation, sem_sub, sem_binarith, classify_sub, classify_binarith, sem_cast, classify_cast in Hs; rewrite !obj_ptr64_false in Hs; cbn in Hs; inv Hs end;
    f_equal; unfold Int.sub; rewrite !Int.unsigned_repr by (destruct ose_int_bounds as (_ & _ & ?); lia); reflexivity.
Qed.

Lemma ose_ptrofs_add_repr : forall a b, Ptrofs.add (Ptrofs.repr a) (Ptrofs.repr b) = Ptrofs.repr (a + b).
Proof. intros a b; unfold Ptrofs.add; apply Ptrofs.eqm_samerepr; apply Ptrofs.eqm_add; apply Ptrofs.eqm_sym; apply Ptrofs.eqm_unsigned_repr. Qed.

Lemma ose_arr_elem_addr :
  forall ge le m b_save fi_e fi ci_e ci fld ofs_arr b o bf,
    cenv_has_save_full ge -> Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    typeof fi_e = tint -> (forall v, eval_expr ge empty_env le m fi_e v -> v = Vint (Int.repr fi)) -> 0 <= fi < 4 ->
    (typeof ci_e = tint \/ typeof ci_e = tshort) -> (forall v, eval_expr ge empty_env le m ci_e v -> v = Vint (Int.repr ci)) -> -1 <= ci < 25 ->
    forall n_arr,
    (exists sf, (genv_cenv ge) ! save_file._SaveFile = Some sf /\ co_su sf = Struct /\ field_offset (genv_cenv ge) fld (co_members sf) = OK (ofs_arr, Full)) ->
    1 <= ofs_arr <= 40 ->
    eval_lvalue ge empty_env le m
      (Ederef (Ebinop Oadd
        (Efield (Ederef (Ebinop Oadd (Ederef (Ebinop Oadd
          (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr))
            save_file._files (tarray (tarray (Tstruct save_file._SaveFile noattr) 2) 4))
          fi_e (tptr (tarray (Tstruct save_file._SaveFile noattr) 2))) (tarray (Tstruct save_file._SaveFile noattr) 2))
          (Econst_int (Int.repr 0) tint) (tptr (Tstruct save_file._SaveFile noattr)))
          (Tstruct save_file._SaveFile noattr)) fld (tarray tuchar n_arr))
        ci_e (tptr tuchar)) tuchar) b o bf ->
    b = b_save /\ Ptrofs.unsigned o = 112 * fi + ofs_arr + ci /\ bf = Full.
Proof.
  intros ge le m b_save fi_e fi ci_e ci fld ofs_arr b o bf Hce Hs Hty_fi Hfi_u Hfi_r Hty_ci Hci_u Hci_r n_arr (sf & Hsf & Usf & Hfo) Hofs Hl.
  inv Hl; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  lazymatch goal with Hf : eval_expr _ _ _ _ (Efield _ fld _) _ |- _ =>
    inv Hf; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate; try (lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end;
    lazymatch goal with Hlf : eval_lvalue _ _ _ _ (Efield _ fld _) _ _ _ |- _ =>
      inv Hlf; [| cbn [typeof] in *; discriminate];
      lazymatch goal with Hed : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
        inv Hed; lazymatch goal with Hd2 : deref_loc _ _ _ _ _ _ |- _ => inv Hd2; cbn [typeof access_mode] in *; try discriminate; try (lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end;
        lazymatch goal with Hld : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ =>
          eapply ose_files_cp_addr in Hld; [destruct Hld as (Hb0 & Ho & _); subst | apply PTree.gempty | exact Hce | exact Hs | exact Hty_fi | exact Hfi_u | exact Hfi_r | lia] end end end end.
  try (lazymatch goal with Et : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Et; injection Et as <- <- end);
  try (lazymatch goal with Et : Tstruct _ _ = Tstruct _ _ |- _ => injection Et as <- <- end);
  rewrite Hsf in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end;
  rewrite Hfo in *; lazymatch goal with E : OK _ = OK _ |- _ => symmetry in E; inv E end.
  lazymatch goal with Hc : eval_expr _ _ _ _ ci_e _ |- _ => specialize (Hci_u _ Hc); subst end.
  lazymatch goal with Hbo : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    destruct Hty_ci as [Ht | Ht]; (rewrite Ht in Hbo;
    cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int tint tshort sizeof tuchar] in Hbo; rewrite ?obj_ptr64_false in Hbo; inv Hbo;
    split; [reflexivity | split; [| reflexivity]];
    unfold Ptrofs.of_ints; rewrite Int.signed_repr by (destruct ose_int_bounds as (? & ? & _); lia);
    rewrite Ptrofs.mul_commut, Ptrofs.mul_one, <- (Ptrofs.repr_unsigned ofs0), Ho, !ose_ptrofs_add_repr, Ptrofs.unsigned_repr by (rewrite obj_ptrofs_max_unsigned; lia); lia) end.
Qed.

Lemma ose_tuchar_store :
  forall ge m b o v' m',
    assign_loc ge tuchar m b o Full v' m' -> Mem.store Mint8unsigned m b (Ptrofs.unsigned o) v' = Some m'.
Proof. intros ge m b o v' m' Ha; inv Ha; cbn [access_mode tuchar] in *; try discriminate; lazymatch goal with E : By_value _ = By_value _ |- _ => injection E as <- end; exact H0. Qed.


Local Lemma ose_no_internal_save_exts :
  forallb (fun p => JRBLinkCore.no_internal_ids p [save_file._bzero; save_file._bcopy; save_file._osEepromLongWrite])
          JRBLinkCore.jrb_core_tus = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Local Lemma ose_resolves_ext :
  forall lp id ef targs tres cc,
    jrb_linked_core lp ->
    In id [save_file._bzero; save_file._bcopy; save_file._osEepromLongWrite] ->
    (prog_defmap save_file.prog) ! id = Some (Gfun (External ef targs tres cc)) ->
    exists b, Genv.find_symbol (globalenv lp) id = Some b /\
              Genv.find_funct_ptr (globalenv lp) b = Some (External ef targs tres cc).
Proof.
  intros lp id ef targs tres cc Hcore Hin Hdm.
  pose proof (jrb_core_LO_save_file lp Hcore) as [Hlo _].
  Local Transparent Linker_program Linker_def Linker_fundef.
  destruct (prog_defmap_linkorder _ _ _ _ Hlo Hdm) as (gd' & Hgd' & Hlo_gd).
  destruct gd' as [[f_int | ef' targs' tres' cc'] |]; [| | inv Hlo_gd].
  - exfalso; unfold jrb_linked_core in Hcore; pose proof ose_no_internal_save_exts as Hni; rewrite forallb_forall in Hni.
    destruct (link_chain_internal_origin _ _ _ _ _ Hcore Hgd') as [Hm0 | (q & Hq & Hqdm)].
    + exact (no_internal_ids_correct mario.prog _ _ f_int (Hni _ (or_introl eq_refl)) Hin Hm0).
    + exact (no_internal_ids_correct q _ _ f_int (Hni _ (or_intror Hq)) Hin Hqdm).
  - inv Hlo_gd; lazymatch goal with Hlf : linkorder (External _ _ _ _) (External _ _ _ _) |- _ => inv Hlf end.
    apply (proj1 (Genv.find_def_symbol _ _ _)) in Hgd' as (b & Hsym & Hdef).
    exists b; split; [exact Hsym | apply Genv.find_funct_ptr_iff; exact Hdef].
Qed.

Definition sg_bzero : signature := mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xvoid cc_default.
Definition sg_bcopy : signature := mksignature (AST.Xptr :: AST.Xptr :: AST.Xint :: nil) AST.Xvoid cc_default.
Definition sg_eeprom_wr : signature := mksignature (AST.Xptr :: AST.Xint8unsigned :: AST.Xptr :: AST.Xint :: nil) AST.Xint cc_default.

Lemma jrb_core_resolves_save_exts :
  forall lp, jrb_linked_core lp ->
    (exists b, Genv.find_symbol (globalenv lp) save_file._bzero = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (External (EF_external "bzero" sg_bzero) ((tptr tvoid) :: tuint :: nil) tvoid cc_default)) /\
    (exists b, Genv.find_symbol (globalenv lp) save_file._bcopy = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (External (EF_external "bcopy" sg_bcopy) ((tptr tvoid) :: (tptr tvoid) :: tuint :: nil) tvoid cc_default)) /\
    (exists b, Genv.find_symbol (globalenv lp) save_file._osEepromLongWrite = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (External (EF_external "osEepromLongWrite" sg_eeprom_wr) ((tptr (Tstruct save_file._OSMesgQueue_s noattr)) :: tuchar :: (tptr tuchar) :: tint :: nil) tint cc_default)).
Proof.
  intros lp Hcore; split; [| split]; eapply ose_resolves_ext;
    first [exact Hcore | simpl; tauto | vm_cast_no_check (eq_refl true) | vm_compute; reflexivity].
Qed.


Lemma exec_loop_inv :
  forall ge e (I I_cont : temp_env -> mem -> Prop) s_b s_s le m t le' m' out,
    (forall le1 m1 t1 le2 m2 out1, I le1 m1 -> exec_stmt function_entry2 ge e le1 m1 s_b t1 le2 m2 out1 ->
       match out1 with Out_normal | Out_continue => I_cont le2 m2 | Out_break => I le2 m2 | Out_return _ => False end) ->
    (forall le1 m1 t1 le2 m2 out1, I_cont le1 m1 -> exec_stmt function_entry2 ge e le1 m1 s_s t1 le2 m2 out1 ->
       I le2 m2 /\ out1 = Out_normal) ->
    exec_stmt function_entry2 ge e le m (Sloop s_b s_s) t le' m' out ->
    I le m -> I le' m' /\ out = Out_normal.
Proof.
  intros ge e I I_cont s_b s_s le m t le' m' out Hb Hs Hlx.
  remember (Sloop s_b s_s) as sl eqn:E; induction Hlx; try discriminate; injection E as <- <-; intro HI.
  - pose proof (Hb _ _ _ _ _ _ HI Hlx) as H1; inv H; [split; [exact H1 | reflexivity] | contradiction].
  - pose proof (Hb _ _ _ _ _ _ HI Hlx1) as H1; inv H; destruct (Hs _ _ _ _ _ _ H1 Hlx2) as [_ ->]; inv H0; discriminate.
  - pose proof (Hb _ _ _ _ _ _ HI Hlx1) as H1; inv H; destruct (Hs _ _ _ _ _ _ H1 Hlx2) as [H2 _]; exact (IHHlx3 Hb Hs eq_refl H2).
Qed.

Lemma exec_seq_inv :
  forall {ge e le m s1 s2 t le' m' out},
    exec_stmt function_entry2 ge e le m (Ssequence s1 s2) t le' m' out ->
    (exists t1 le1 m1 t2, t = t1 ** t2 /\
       exec_stmt function_entry2 ge e le m s1 t1 le1 m1 Out_normal /\
       exec_stmt function_entry2 ge e le1 m1 s2 t2 le' m' out) \/
    (out <> Out_normal /\ exec_stmt function_entry2 ge e le m s1 t le' m' out).
Proof. intros ge e le m s1 s2 t le' m' out H; inv H; [left; repeat eexists; eassumption | right; split; assumption]. Qed.

Lemma exec_set_inv :
  forall {ge e le m id a t le' m' out},
    exec_stmt function_entry2 ge e le m (Sset id a) t le' m' out ->
    exists v, eval_expr ge e le m a v /\ t = E0 /\ le' = PTree.set id v le /\ m' = m /\ out = Out_normal.
Proof. intros ge e le m id a t le' m' out H; inv H; repeat eexists; eassumption. Qed.

Lemma exec_call_inv :
  forall {ge e le m optid a al t le' m' out},
    exec_stmt function_entry2 ge e le m (Scall optid a al) t le' m' out ->
    exists tyargs tyres cconv vf vargs f vres,
      classify_fun (typeof a) = fun_case_f tyargs tyres cconv /\
      eval_expr ge e le m a vf /\ eval_exprlist ge e le m al tyargs vargs /\
      Genv.find_funct ge vf = Some f /\ type_of_fundef f = Tfunction tyargs tyres cconv /\
      eval_funcall function_entry2 ge m f vargs t m' vres /\
      le' = set_opttemp optid vres le /\ out = Out_normal.
Proof. intros ge e le m optid a al t le' m' out H; inv H; repeat eexists; eassumption. Qed.

Lemma exec_call_var_inv :
  forall {ge e le m optid id ta tr cc al t le' m' out},
    exec_stmt function_entry2 ge e le m (Scall optid (Evar id (Tfunction ta tr cc)) al) t le' m' out ->
    exists vf vargs f vres,
      eval_expr ge e le m (Evar id (Tfunction ta tr cc)) vf /\
      eval_exprlist ge e le m al ta vargs /\
      Genv.find_funct ge vf = Some f /\
      eval_funcall function_entry2 ge m f vargs t m' vres /\
      le' = set_opttemp optid vres le /\ out = Out_normal.
Proof. intros ge e le m optid id ta tr cc al t le' m' out H; inv H; cbn [typeof classify_fun] in *; lazymatch goal with E : fun_case_f _ _ _ = fun_case_f _ _ _ |- _ => inv E end; repeat eexists; eassumption. Qed.

Lemma exec_if_inv :
  forall {ge e le m a s1 s2 t le' m' out},
    exec_stmt function_entry2 ge e le m (Sifthenelse a s1 s2) t le' m' out ->
    exists v1 b, eval_expr ge e le m a v1 /\ bool_val v1 (typeof a) m = Some b /\
      exec_stmt function_entry2 ge e le m (if b then s1 else s2) t le' m' out.
Proof. intros ge e le m a s1 s2 t le' m' out H; inv H; repeat eexists; eassumption. Qed.

Lemma exec_assign_inv :
  forall {ge e le m a1 a2 t le' m' out},
    exec_stmt function_entry2 ge e le m (Sassign a1 a2) t le' m' out ->
    exists b ofs bf v2 v,
      eval_lvalue ge e le m a1 b ofs bf /\ eval_expr ge e le m a2 v2 /\
      sem_cast v2 (typeof a2) (typeof a1) m = Some v /\ assign_loc ge (typeof a1) m b ofs bf v m' /\
      t = E0 /\ le' = le /\ out = Out_normal.
Proof. intros ge e le m a1 a2 t le' m' out H; inv H; repeat eexists; eassumption. Qed.

Lemma exec_skip_inv :
  forall {ge e le m t le' m' out},
    exec_stmt function_entry2 ge e le m Sskip t le' m' out ->
    t = E0 /\ le' = le /\ m' = m /\ out = Out_normal.
Proof. intros ge e le m t le' m' out H; inv H; auto. Qed.

Lemma exec_break_inv :
  forall {ge e le m t le' m' out},
    exec_stmt function_entry2 ge e le m Sbreak t le' m' out ->
    t = E0 /\ le' = le /\ m' = m /\ out = Out_break.
Proof. intros ge e le m t le' m' out H; inv H; auto. Qed.


Lemma jrb_core_has_mmod_sym :
  forall lp, jrb_linked_core lp -> exists b_mmod, Genv.find_symbol (globalenv lp) save_file._gMainMenuDataModified = Some b_mmod.
Proof.
  intros lp Hcore; pose proof (jrb_core_LO_save_file lp Hcore) as [Hlo _].
  assert (Hdm : (prog_defmap save_file.prog) ! save_file._gMainMenuDataModified = Some (Gvar save_file.v_gMainMenuDataModified)) by (vm_compute; reflexivity).
  destruct (prog_defmap_linkorder _ _ _ _ Hlo Hdm) as (gd' & Hgd' & _).
  apply (proj1 (Genv.find_def_symbol _ _ _)) in Hgd' as (b & Hs & _); exists b; exact Hs.
Qed.

Lemma ose_abi_bzero :
  forall ge b_save bm b_pool sg b_dst o_dst len m t vres m',
    spec_extcall_abi_ok ge b_save bm b_pool ->
    external_call (EF_external "bzero"%string sg) ge [Vptr b_dst o_dst; Vint len] m t vres m' ->
    Mem.unchanged_on (fun b ofs => b <> b_dst \/ ofs < Ptrofs.unsigned o_dst \/ Ptrofs.unsigned o_dst + Int.unsigned len <= ofs) m m' /\
    (forall ofs, Ptrofs.unsigned o_dst <= ofs < Ptrofs.unsigned o_dst + Int.unsigned len ->
       Mem.load Mint8unsigned m' b_dst ofs = Some (Vint Int.zero)).
Proof.
  intros ge b_save bm b_pool sg b_dst o_dst len m t vres m' Habi Hec.
  destruct (proj1 Habi sg _ m t vres m' Hec) as (bd & od & ln & Heq & _ & _ & _ & Hu & Hlb).
  injection Heq as <- <- <-; split; [exact Hu |].
  intros ofs Hofs.
  pose proof (Hlb ofs Hofs) as Hlb1.
  pose proof (Mem.loadbytes_load Mint8unsigned m' b_dst ofs _ Hlb1 (Z.divide_1_l ofs)) as Hld.
  rewrite Hld; f_equal; vm_compute; reflexivity.
Qed.

Lemma ose_abi_bcopy :
  forall ge b_save bm b_pool sg b_src o_src b_dst o_dst len m t vres m',
    spec_extcall_abi_ok ge b_save bm b_pool ->
    external_call (EF_external "bcopy"%string sg) ge [Vptr b_src o_src; Vptr b_dst o_dst; Vint len] m t vres m' ->
    Mem.unchanged_on (fun b ofs => b <> b_dst \/ ofs < Ptrofs.unsigned o_dst \/ Ptrofs.unsigned o_dst + Int.unsigned len <= ofs) m m' /\
    (forall i, 0 <= i < Int.unsigned len ->
       Mem.load Mint8unsigned m' b_dst (Ptrofs.unsigned o_dst + i) =
       Mem.load Mint8unsigned m b_src (Ptrofs.unsigned o_src + i)).
Proof.
  intros ge b_save bm b_pool sg b_src o_src b_dst o_dst len m t vres m' Habi Hec.
  destruct (proj1 (proj2 Habi) sg _ m t vres m' Hec) as (bs & os & bd & od & ln & Heq & _ & _ & _ & Hu & Hlb).
  injection Heq as <- <- <- <- <-; split; [exact Hu |].
  intros i Hi; pose proof (Hlb i Hi) as Hlb_eq.
  destruct (Mem.load Mint8unsigned m b_src (Ptrofs.unsigned o_src + i)) as [v|] eqn:Es.
  - destruct (Mem.load_loadbytes _ _ _ _ _ Es) as (bytes & Hbs & ->).
    cbn [size_chunk] in Hbs; rewrite Hbs in Hlb_eq.
    apply Mem.loadbytes_load; [exact Hlb_eq | apply Z.divide_1_l].
  - destruct (Mem.load Mint8unsigned m' b_dst (Ptrofs.unsigned o_dst + i)) as [v'|] eqn:Ed; [| reflexivity].
    destruct (Mem.load_loadbytes _ _ _ _ _ Ed) as (bytes & Hbd & _).
    cbn [size_chunk] in Hbd; rewrite Hbd in Hlb_eq.
    pose proof (Mem.loadbytes_load Mint8unsigned m b_src (Ptrofs.unsigned o_src + i) bytes (eq_sym Hlb_eq)
                  (Z.divide_1_l _)) as Ebad.
    congruence.
Qed.

Lemma ose_bzero_files_preserves_all4 :
  forall ge b_save bm b_pool fi m t vres m',
    spec_extcall_abi_ok ge b_save bm b_pool ->
    0 <= fi < 4 ->
    external_call (EF_external "bzero" sg_bzero) ge [Vptr b_save (Ptrofs.repr (112 * fi)); Vint (Int.repr 56)] m t vres m' ->
    all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m'.
Proof.
  intros ge b_save bm b_pool fi m t vres m' Habi Hfi Hec Hall f0 c0 Hf0 Hc0.
  destruct (ose_abi_bzero _ _ _ _ _ _ _ _ _ _ _ _ Habi Hec) as [Hu Hz].
  rewrite Ptrofs.unsigned_repr, Int.unsigned_repr in Hu, Hz by (rewrite ?obj_ptrofs_max_unsigned; destruct ose_int_bounds as (? & ? & ?); lia).
  destruct (Z.eq_dec f0 fi) as [-> | Hne]; [destruct (Z.eq_dec c0 0) as [-> | Hc1] |].
  - exists Int.zero; split; [apply Hz; unfold jrb_star3_save_ofs; lia | vm_compute; reflexivity].
  - destruct (Hall fi c0 Hf0 Hc0) as (sb & Hld & Hbit); exists sb; split; [| exact Hbit].
    eapply Mem.load_unchanged_on; [exact Hu | intros o Ho; cbn [size_chunk] in Ho; right; right; unfold jrb_star3_save_ofs in Ho; lia | exact Hld].
  - destruct (Hall f0 c0 Hf0 Hc0) as (sb & Hld & Hbit); exists sb; split; [| exact Hbit].
    eapply Mem.load_unchanged_on; [exact Hu | intros o Ho; cbn [size_chunk] in Ho; unfold jrb_star3_save_ofs in Ho; destruct (Z_lt_ge_dec f0 fi); [right; left; lia | right; right; lia] | exact Hld].
Qed.

Lemma ose_bcopy_files_preserves_all4 :
  forall ge b_save bm b_pool src_fi src_cp dst_fi dst_cp m t vres m',
    spec_extcall_abi_ok ge b_save bm b_pool ->
    0 <= src_fi < 4 -> 0 <= src_cp < 2 -> 0 <= dst_fi < 4 -> 0 <= dst_cp < 2 ->
    external_call (EF_external "bcopy" sg_bcopy) ge
      [Vptr b_save (Ptrofs.repr (112 * src_fi + 56 * src_cp)); Vptr b_save (Ptrofs.repr (112 * dst_fi + 56 * dst_cp)); Vint (Int.repr 56)] m t vres m' ->
    all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m'.
Proof.
  intros ge b_save bm b_pool sf sc df dc m t vres m' Habi Hsf Hsc Hdf Hdc Hec Hall f0 c0 Hf0 Hc0.
  destruct (ose_abi_bcopy _ _ _ _ _ _ _ _ _ _ _ _ _ _ Habi Hec) as [Hu Hcp].
  rewrite !Ptrofs.unsigned_repr, Int.unsigned_repr in Hu, Hcp by (rewrite ?obj_ptrofs_max_unsigned; destruct ose_int_bounds as (? & ? & ?); lia).
  destruct (Z.eq_dec (112 * f0 + 56 * c0) (112 * df + 56 * dc)) as [Heq | Hne].
  - destruct (Hall sf sc Hsf Hsc) as (sb & Hld & Hbit); exists sb; split; [| exact Hbit].
    unfold jrb_star3_save_ofs in *; rewrite Heq, (Hcp 14 ltac:(lia)), Ptrofs.unsigned_repr by (rewrite obj_ptrofs_max_unsigned; lia); exact Hld.
  - destruct (Hall f0 c0 Hf0 Hc0) as (sb & Hld & Hbit); exists sb; split; [| exact Hbit].
    eapply Mem.load_unchanged_on; [exact Hu | intros o Ho; cbn [size_chunk] in Ho; unfold jrb_star3_save_ofs in Ho;
      destruct (Z_lt_ge_dec (112 * f0 + 56 * c0) (112 * df + 56 * dc)); [right; left; lia | right; right; lia] | exact Hld].
Qed.


Lemma all4_iff_spec_all4 :
  forall b_save m,
    all4_jrb_star3_bit0 b_save m <-> JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m.
Proof. intros b_save m; split; intros H fi cp Hf Hc; exact (H fi cp Hf Hc). Qed.

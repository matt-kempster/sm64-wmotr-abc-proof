(* ======================================================================= *)
(* OpTopSaveCollapse70.v -- Master Entry (Part 3/3) for Stub #3.           *)
(* Re-exports `OpTopSaveCollapse70A` + `OpTopSaveCollapse70B` and proves:  *)
(*   1. `op_full70_eval_funcall_save_collapse_raw` (70-TU RAW `eval_funcall`*)
(*      + `spec_eeprom_trace`, using ONLY frozen `spec_extcall_abi_ok`)    *)
(*   2. `op_full70_interact_star_or_key_guard_bridge` (`OpInteractStar3Guard*)
(*      70-TU `cenv_has_interaction` + `starIndex <> 2` bridge)            *)
(*   3. `op_full70_read_only_table_non_ref_preserves` (70-TU RO tables)    *)
(* ZERO `Admitted`, ZERO custom `Axiom`, ZERO `Parameter`, ZERO `Abort`.   *)
(* ======================================================================= *)

From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario save_file interaction.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpSaveChainAndFraming OpSaveFileRestA
  OpSaveFileComplete40 OpStar3CallGraphClosure OpFull70TuCallCollapse
  OpFull69ReadOnlyTables OpInteractStar3Guard.
From SM64.Proofs.Linked Require Export OpTopSaveCollapse70A OpTopSaveCollapse70B.

Local Open Scope Z_scope.

(* 1. 70-TU 40/40 `save_file.prog` + EEPROM Leaf Contracts & Helpers *)

Definition save_file_all40_70_eeprom_leaf_contract (lp : Clight.program) (b_save b_ew : block) : Prop :=
  forall fid fn vargs m eep eep' t m' vres,
    In (fid, fn) save_file_all40_fns -> save_file_non_star3_call_ok lp b_save fid vargs m ->
    Mem.valid_block m b_save -> JRBTopSpec.spec_mem_no_blk b_save m -> Forall (JRBTopSpec.spec_val_no_blk b_save) vargs ->
    Mem.valid_block m b_ew -> JRBTopSpec.spec_mem_no_blk b_ew m -> Forall (JRBTopSpec.spec_val_no_blk b_ew) vargs ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m -> JRBTopSpec.spec_eeprom_jrb_star3_bit0 eep ->
    JRBTopSpec.spec_eeprom_trace eep t eep' ->
    eval_funcall function_entry2 (globalenv lp) m (Internal fn) vargs t m' vres ->
    Mem.valid_block m' b_save /\ JRBTopSpec.spec_mem_no_blk b_save m' /\ JRBTopSpec.spec_val_no_blk b_save vres /\
    Mem.valid_block m' b_ew /\ JRBTopSpec.spec_mem_no_blk b_ew m' /\ JRBTopSpec.spec_val_no_blk b_ew vres /\
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m' /\ JRBTopSpec.spec_eeprom_jrb_star3_bit0 eep'.

Definition save_file_all40_70_raw_leaf_hyp (lp : Clight.program) (b_save b_ew : block) : Prop :=
  forall fid fn vargs m eep eep' t m' vres,
    In (fid, fn) save_file_all40_fns ->
    Mem.valid_block m b_save -> JRBTopSpec.spec_mem_no_blk b_save m -> Forall (JRBTopSpec.spec_val_no_blk b_save) vargs ->
    Mem.valid_block m b_ew -> JRBTopSpec.spec_mem_no_blk b_ew m -> Forall (JRBTopSpec.spec_val_no_blk b_ew) vargs ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m -> JRBTopSpec.spec_eeprom_jrb_star3_bit0 eep ->
    JRBTopSpec.spec_eeprom_trace eep t eep' ->
    eval_funcall function_entry2 (globalenv lp) m (Internal fn) vargs t m' vres ->
    Mem.valid_block m' b_save /\ JRBTopSpec.spec_mem_no_blk b_save m' /\ JRBTopSpec.spec_val_no_blk b_save vres /\
    Mem.valid_block m' b_ew /\ JRBTopSpec.spec_mem_no_blk b_ew m' /\ JRBTopSpec.spec_val_no_blk b_ew vres /\
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m' /\ JRBTopSpec.spec_eeprom_jrb_star3_bit0 eep'.

Local Lemma c70_stmt_no_var_select_switch : forall id0 n ls,
  ls_no_var id0 ls = true ->
  stmt_no_var id0 (seq_of_labeled_statement (select_switch n ls)) = true.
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

Local Lemma c70_assign_loc_unchanged : forall (ge : genv) b0 ty m loc ofs bf v m',
  loc <> b0 -> assign_loc ge ty m loc ofs bf v m' -> Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros ge b0 ty m loc ofs bf v m' Hne Ha; inv Ha;
    [ eapply Mem.store_unchanged_on; [eassumption | intros i _ ->; exact (Hne eq_refl)]
    | eapply Mem.storebytes_unchanged_on; [eassumption | intros i _ ->; exact (Hne eq_refl)]
    | lazymatch goal with Hsb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hsb end;
      eapply Mem.store_unchanged_on; [eassumption | intros i _ ->; exact (Hne eq_refl)] ].
Qed.

Local Lemma c70_alloc_vars_unchanged : forall (ge : genv) b0 e m vars e' m',
  Mem.valid_block m b0 -> alloc_variables ge e m vars e' m' -> Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros ge b0 e m vars e' m' Hvb Hal; induction Hal; [apply Mem.unchanged_on_refl |].
  eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact H | apply IHHal; eapply Mem.valid_block_alloc; eassumption].
Qed.

Local Lemma c70_free_list_unchanged : forall b0 l m m',
  (forall b lo hi, In (b, lo, hi) l -> b <> b0) ->
  Mem.free_list m l = Some m' -> Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros b0 l; induction l as [| [[b lo] hi] r IH]; intros m m' Hne Hfr; cbn in Hfr; [inv Hfr; apply Mem.unchanged_on_refl |].
  destruct (Mem.free m b lo hi) as [m1|] eqn:Ef; [| discriminate].
  eapply Mem.unchanged_on_trans;
    [ eapply Mem.free_unchanged_on; [exact Ef | intros i _ ->; exact (Hne _ _ _ (or_introl eq_refl) eq_refl)]
    | eapply IH; [intros; eapply Hne; right; eassumption | exact Hfr] ].
Qed.

Local Lemma c70_set_opttemp_no_blk : forall b0 optid vres le,
  tenv_no_blk b0 le -> val_no_blk b0 vres -> tenv_no_blk b0 (set_opttemp optid vres le).
Proof.
  intros b0 [oid|] vres le Hle Hvr; cbn [set_opttemp]; [| exact Hle].
  intros k v0 Eg; destruct (peq k oid) as [-> | Hn];
    [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
Qed.

(* ======================================================================= *)
(* 2. RAW 70-TU `eval_funcall` + `spec_eeprom_trace` Save Collapse         *)
(* ======================================================================= *)

(** **RAW 70-TU `ClightBigstep.eval_funcall` + EEPROM SAVE COLLAPSE**:
    Threads `JRBTopSpec.spec_eeprom_trace eep t eep'` directly through
    `eval_funcall_ind2` over `jrb_linked_full_70 lp` using ONLY frozen
    `JRBTopSpec.spec_extcall_abi_ok`! All 69 non-save TUs are discharged
    internally (including external call completeness & `osEepromLongWrite`
    isolation); ONLY concrete `save_file_all40_fns` calls invoke `Hleaf`. *)
Theorem op_full70_eval_funcall_save_collapse_raw :
  forall lp b_save bm b_pool b_collect b_set_sf b_ew,
    jrb_linked_full_70 lp ->
    JRBTopSpec.spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._save_file_collect_star_or_key = Some b_collect ->
    Genv.find_symbol (globalenv lp) save_file._save_file_set_star_flags = Some b_set_sf ->
    Genv.find_symbol (globalenv lp) save_file._osEepromLongWrite = Some b_ew ->
    save_file_all40_70_raw_leaf_hyp lp b_save b_ew ->
    forall bf fd vargs m m' eep eep' t vres,
      Genv.find_funct_ptr (globalenv lp) bf = Some fd ->
      bf <> b_ew ->
      eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
      Mem.valid_block m b_save -> JRBTopSpec.spec_mem_no_blk b_save m -> Forall (JRBTopSpec.spec_val_no_blk b_save) vargs ->
      Mem.valid_block m b_collect -> JRBTopSpec.spec_mem_no_blk b_collect m -> Forall (JRBTopSpec.spec_val_no_blk b_collect) vargs ->
      Mem.valid_block m b_set_sf -> JRBTopSpec.spec_mem_no_blk b_set_sf m -> Forall (JRBTopSpec.spec_val_no_blk b_set_sf) vargs ->
      Mem.valid_block m b_ew -> JRBTopSpec.spec_mem_no_blk b_ew m -> Forall (JRBTopSpec.spec_val_no_blk b_ew) vargs ->
      JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
      JRBTopSpec.spec_eeprom_jrb_star3_bit0 eep ->
      JRBTopSpec.spec_eeprom_trace eep t eep' ->
      Mem.valid_block m' b_save /\ JRBTopSpec.spec_mem_no_blk b_save m' /\ JRBTopSpec.spec_val_no_blk b_save vres /\
      Mem.valid_block m' b_collect /\ JRBTopSpec.spec_mem_no_blk b_collect m' /\ JRBTopSpec.spec_val_no_blk b_collect vres /\
      Mem.valid_block m' b_set_sf /\ JRBTopSpec.spec_mem_no_blk b_set_sf m' /\ JRBTopSpec.spec_val_no_blk b_set_sf vres /\
      Mem.valid_block m' b_ew /\ JRBTopSpec.spec_mem_no_blk b_ew m' /\ JRBTopSpec.spec_val_no_blk b_ew vres /\
      JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m' /\ JRBTopSpec.spec_eeprom_jrb_star3_bit0 eep'.
Proof.
  intros lp b_save bm b_pool b_collect b_set_sf b_ew H70 Habi Hsv Hcol Hssf Hew Hleaf.
  set (ge := globalenv lp) in *.
  set (P_st := fun (e : env) (le : temp_env) (m : mem) (s : statement) (t : trace) (le' : temp_env) (m' : mem) (out : outcome) =>
    stmt_no_var save_file._gSaveBuffer s = true ->
    stmt_no_var save_file._osEepromLongWrite s = true ->
    stmt_no_ext_builtin s = true ->
    Mem.valid_block m b_save -> mem_no_blk_ptr b_save m -> env_no_blk b_save e -> tenv_no_blk b_save le ->
    Mem.valid_block m b_ew -> mem_no_blk_ptr b_ew m -> env_no_blk b_ew e -> tenv_no_blk b_ew le ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
    forall eep eep', JRBTopSpec.spec_eeprom_jrb_star3_bit0 eep -> JRBTopSpec.spec_eeprom_trace eep t eep' ->
    Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\ tenv_no_blk b_save le' /\
    match out with Out_return (Some (v, _)) => val_no_blk b_save v | _ => True end /\
    Mem.valid_block m' b_ew /\ mem_no_blk_ptr b_ew m' /\ tenv_no_blk b_ew le' /\
    match out with Out_return (Some (v, _)) => val_no_blk b_ew v | _ => True end /\
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m' /\ JRBTopSpec.spec_eeprom_jrb_star3_bit0 eep').
  set (P_fc := fun (m : mem) (fd : fundef) (vargs : list val) (t : trace) (m' : mem) (vres : val) =>
    (exists bf, Genv.find_funct_ptr ge bf = Some fd /\ bf <> b_ew) ->
    Mem.valid_block m b_save -> mem_no_blk_ptr b_save m -> Forall (val_no_blk b_save) vargs ->
    Mem.valid_block m b_ew -> mem_no_blk_ptr b_ew m -> Forall (val_no_blk b_ew) vargs ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
    forall eep eep', JRBTopSpec.spec_eeprom_jrb_star3_bit0 eep -> JRBTopSpec.spec_eeprom_trace eep t eep' ->
    Mem.valid_block m' b_save /\ mem_no_blk_ptr b_save m' /\ val_no_blk b_save vres /\
    Mem.valid_block m' b_ew /\ mem_no_blk_ptr b_ew m' /\ val_no_blk b_ew vres /\
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m' /\ JRBTopSpec.spec_eeprom_jrb_star3_bit0 eep').
  assert (Hmut : forall m fd vargs t m' vres, eval_funcall function_entry2 ge m fd vargs t m' vres -> P_fc m fd vargs t m' vres).
  { apply (eval_funcall_ind2 function_entry2 ge P_st P_fc); subst P_st P_fc; cbn beta.
    - intros e le m _ _ _ Hvs Hms Hes Hles Hve Hme Hee Hlee Hall eep eep' Hep Htr; inv Htr; repeat split; auto.
    - intros e le m a1 a2 loc ofs bf v2 v m' Hl Hex Hca Ha Hns Hne _ Hvs Hms Hes Hles Hve Hme Hee Hlee Hall eep eep' Hep Htr; inv Htr.
      cbn [stmt_no_var] in Hns, Hne; apply andb_prop in Hns as [S1 S2]; apply andb_prop in Hne as [_ E2].
      pose proof (proj2 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsv Hes Hles Hms) _ _ _ _ Hl S1) as Hloc_ne.
      pose proof (osr_sem_cast_no_blk _ _ _ _ _ _ (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsv Hes Hles Hms) _ _ Hex S2) Hca) as Hvs'.
      pose proof (osr_sem_cast_no_blk _ _ _ _ _ _ (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hew Hee Hlee Hme) _ _ Hex E2) Hca) as Hve'.
      destruct (f70_assign_loc_no_blk _ _ _ _ _ _ _ _ _ Hvs Hms Hvs' Ha) as [Hv1 Hm1].
      destruct (f70_assign_loc_no_blk _ _ _ _ _ _ _ _ _ Hve Hme Hve' Ha) as [Hv2 Hm2].
      pose proof (c70_assign_loc_unchanged _ _ _ _ _ _ _ _ _ Hloc_ne Ha) as Hu.
      repeat split; try assumption; exact (spec_all4_unchanged_on _ _ _ Hu Hall).
    - intros e le m id a v Hex Hns Hne _ Hvs Hms Hes Hles Hve Hme Hee Hlee Hall eep eep' Hep Htr; inv Htr.
      cbn [stmt_no_var] in Hns, Hne.
      pose proof (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsv Hes Hles Hms) _ _ Hex Hns) as Hvs'.
      pose proof (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hew Hee Hlee Hme) _ _ Hex Hne) as Hve'.
      repeat split; try assumption;
        [ exact (c70_set_opttemp_no_blk b_save (Some id) v le Hles Hvs')
        | exact (c70_set_opttemp_no_blk b_ew (Some id) v le Hlee Hve') ].
    - intros e le m optid a al tyargs tyres cconv vf vargs f t m' vres _ Hex Hal Hff _ _ IH Hns Hne _ Hvs Hms Hes Hles Hve Hme Hee Hlee Hall eep eep' Hep Htr.
      cbn [stmt_no_var] in Hns, Hne; apply andb_prop in Hns as [_ S2]; apply andb_prop in Hne as [E1 E2].
      pose proof (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hew Hee Hlee Hme) _ _ Hex E1) as Hvf_ne.
      assert (Hfp : exists bf, Genv.find_funct_ptr ge bf = Some f /\ bf <> b_ew)
        by (unfold Genv.find_funct in Hff; destruct vf; try discriminate Hff; destruct (Ptrofs.eq_dec _ Ptrofs.zero); [eexists; split; [exact Hff | exact Hvf_ne] | discriminate Hff]).
      destruct (IH Hfp Hvs Hms (f70_eval_exprlist_no_blk _ _ _ _ _ _ _ _ _ Hsv Hes Hles Hms Hal S2)
                       Hve Hme (f70_eval_exprlist_no_blk _ _ _ _ _ _ _ _ _ Hew Hee Hlee Hme Hal E2) Hall eep eep' Hep Htr)
        as (Hv1 & Hm1 & Hvr1 & Hv2 & Hm2 & Hvr2 & Hall' & Hep').
      repeat split; try assumption; [exact (c70_set_opttemp_no_blk _ optid _ _ Hles Hvr1) | exact (c70_set_opttemp_no_blk _ optid _ _ Hlee Hvr2)].
    - intros e le m optid ef al tyargs vargs t m' vres Hal Hec Hns Hne Hbi Hvs Hms Hes Hles Hve Hme Hee Hlee Hall eep eep' Hep Htr.
      cbn [stmt_no_var stmt_no_ext_builtin] in Hns, Hne, Hbi.
      assert (Hnonext : match ef with EF_external _ _ => False | _ => True end) by (destruct ef; try discriminate Hbi; exact I).
      destruct (spec_extcall_70_preserves_noblk_and_eep lp b_save bm b_pool H70 Habi ef vargs m t vres m' (or_intror Hnonext) Hec) as [Hnb Hsve].
      destruct (Hnb b_save Hvs Hms (f70_eval_exprlist_no_blk _ _ _ _ _ _ _ _ _ Hsv Hes Hles Hms Hal Hns)) as (Hv1 & Hm1 & Hvr1).
      destruct (Hnb b_ew Hve Hme (f70_eval_exprlist_no_blk _ _ _ _ _ _ _ _ _ Hew Hee Hlee Hme Hal Hne)) as (Hv2 & Hm2 & Hvr2).
      destruct (Hsve (fun sg E => ltac:(subst ef; exact Hnonext)) Hvs Hms (f70_eval_exprlist_no_blk _ _ _ _ _ _ _ _ _ Hsv Hes Hles Hms Hal Hns) Hall) as [Heep_eq Hall'].
      rewrite (Heep_eq eep eep' Htr).
      repeat split; try assumption; [exact (c70_set_opttemp_no_blk _ optid _ _ Hles Hvr1) | exact (c70_set_opttemp_no_blk _ optid _ _ Hlee Hvr2)].
    - intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out _ IH1 _ IH2 Hns Hne Hbi Hvs Hms Hes Hles Hve Hme Hee Hlee Hall eep eep' Hep Htr.
      cbn [stmt_no_var stmt_no_ext_builtin] in Hns, Hne, Hbi;
        apply andb_prop in Hns as [S1 S2]; apply andb_prop in Hne as [E1 E2]; apply andb_prop in Hbi as [B1 B2].
      destruct (spec_eeprom_trace_app_inv _ _ _ _ Htr) as (eep1 & Ht1 & Ht2).
      destruct (IH1 S1 E1 B1 Hvs Hms Hes Hles Hve Hme Hee Hlee Hall eep eep1 Hep Ht1) as (Hv1 & Hm1 & Hle1 & _ & Hv1e & Hm1e & Hle1e & _ & Hall1 & Hep1).
      exact (IH2 S2 E2 B2 Hv1 Hm1 Hes Hle1 Hv1e Hm1e Hee Hle1e Hall1 eep1 eep' Hep1 Ht2).
    - intros e le m s1 s2 t1 le1 m1 out _ IH _ Hns Hne Hbi Hvs Hms Hes Hles Hve Hme Hee Hlee Hall eep eep' Hep Htr.
      cbn [stmt_no_var stmt_no_ext_builtin] in Hns, Hne, Hbi;
        apply andb_prop in Hns as [S1 _]; apply andb_prop in Hne as [E1 _]; apply andb_prop in Hbi as [B1 _].
      exact (IH S1 E1 B1 Hvs Hms Hes Hles Hve Hme Hee Hlee Hall eep eep' Hep Htr).
    - intros e le m a s1 s2 v1 b t le' m' out _ _ _ IH Hns Hne Hbi Hvs Hms Hes Hles Hve Hme Hee Hlee Hall eep eep' Hep Htr.
      cbn [stmt_no_var stmt_no_ext_builtin] in Hns, Hne, Hbi;
        apply andb_prop in Hns as [S12 S3]; apply andb_prop in S12 as [_ S2];
        apply andb_prop in Hne as [E12 E3]; apply andb_prop in E12 as [_ E2]; apply andb_prop in Hbi as [B1 B2].
      destruct b; [exact (IH S2 E2 B1 Hvs Hms Hes Hles Hve Hme Hee Hlee Hall eep eep' Hep Htr)
                  | exact (IH S3 E3 B2 Hvs Hms Hes Hles Hve Hme Hee Hlee Hall eep eep' Hep Htr)].
    - intros e le m _ _ _ Hvs Hms Hes Hles Hve Hme Hee Hlee Hall eep eep' Hep Htr; inv Htr; repeat split; auto.
    - intros e le m a v Hex Hns Hne _ Hvs Hms Hes Hles Hve Hme Hee Hlee Hall eep eep' Hep Htr; inv Htr.
      cbn [stmt_no_var] in Hns, Hne; repeat split; try assumption;
        [ exact (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hsv Hes Hles Hms) _ _ Hex Hns)
        | exact (proj1 (eval_expr_lvalue_no_blk _ _ _ _ _ _ Hew Hee Hlee Hme) _ _ Hex Hne) ].
    - intros e le m _ _ _ Hvs Hms Hes Hles Hve Hme Hee Hlee Hall eep eep' Hep Htr; inv Htr; repeat split; auto.
    - intros e le m _ _ _ Hvs Hms Hes Hles Hve Hme Hee Hlee Hall eep eep' Hep Htr; inv Htr; repeat split; auto.
    - intros e le m s1 s2 t le' m' out1 out _ IH Hstop Hns Hne Hbi Hvs Hms Hes Hles Hve Hme Hee Hlee Hall eep eep' Hep Htr.
      cbn [stmt_no_var stmt_no_ext_builtin] in Hns, Hne, Hbi;
        apply andb_prop in Hns as [S1 _]; apply andb_prop in Hne as [E1 _]; apply andb_prop in Hbi as [B1 _].
      destruct (IH S1 E1 B1 Hvs Hms Hes Hles Hve Hme Hee Hlee Hall eep eep' Hep Htr) as (Hv1 & Hm1 & Hle1 & Ho1 & Hv1e & Hm1e & Hle1e & Ho1e & Hall1 & Hep1).
      repeat split; try assumption; inv Hstop; assumption.
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out _ IH1 _ _ IH2 Hstop Hns Hne Hbi Hvs Hms Hes Hles Hve Hme Hee Hlee Hall eep eep' Hep Htr.
      cbn [stmt_no_var stmt_no_ext_builtin] in Hns, Hne, Hbi;
        apply andb_prop in Hns as [S1 S2]; apply andb_prop in Hne as [E1 E2]; apply andb_prop in Hbi as [B1 B2].
      destruct (spec_eeprom_trace_app_inv _ _ _ _ Htr) as (eep1 & Ht1 & Ht2).
      destruct (IH1 S1 E1 B1 Hvs Hms Hes Hles Hve Hme Hee Hlee Hall eep eep1 Hep Ht1) as (Hv1 & Hm1 & Hle1 & _ & Hv1e & Hm1e & Hle1e & _ & Hall1 & Hep1).
      destruct (IH2 S2 E2 B2 Hv1 Hm1 Hes Hle1 Hv1e Hm1e Hee Hle1e Hall1 eep1 eep' Hep1 Ht2) as (Hv2 & Hm2 & Hle2 & Ho2 & Hv2e & Hm2e & Hle2e & Ho2e & Hall2 & Hep2).
      repeat split; try assumption; inv Hstop; assumption.
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out _ IH1 _ _ IH2 _ IH3 Hns Hne Hbi Hvs Hms Hes Hles Hve Hme Hee Hlee Hall eep eep' Hep Htr.
      cbn [stmt_no_var stmt_no_ext_builtin] in Hns, Hne, Hbi;
        apply andb_prop in Hns as [S1 S2]; apply andb_prop in Hne as [E1 E2]; apply andb_prop in Hbi as [B1 B2].
      destruct (spec_eeprom_trace_app_inv _ _ _ _ Htr) as (eep1 & Ht1 & Ht23); destruct (spec_eeprom_trace_app_inv _ _ _ _ Ht23) as (eep2 & Ht2 & Ht3).
      destruct (IH1 S1 E1 B1 Hvs Hms Hes Hles Hve Hme Hee Hlee Hall eep eep1 Hep Ht1) as (Hv1 & Hm1 & Hle1 & _ & Hv1e & Hm1e & Hle1e & _ & Hall1 & Hep1).
      destruct (IH2 S2 E2 B2 Hv1 Hm1 Hes Hle1 Hv1e Hm1e Hee Hle1e Hall1 eep1 eep2 Hep1 Ht2) as (Hv2 & Hm2 & Hle2 & _ & Hv2e & Hm2e & Hle2e & _ & Hall2 & Hep2).
      apply (IH3 ltac:(cbn [stmt_no_var]; rewrite S1, S2; reflexivity) ltac:(cbn [stmt_no_var]; rewrite E1, E2; reflexivity)
                 ltac:(cbn [stmt_no_ext_builtin]; rewrite B1, B2; reflexivity) Hv2 Hm2 Hes Hle2 Hv2e Hm2e Hee Hle2e Hall2 eep2 eep' Hep2 Ht3).
    - intros e le m a t v n sl le' m' out _ _ _ IH Hns Hne Hbi Hvs Hms Hes Hles Hve Hme Hee Hlee Hall eep eep' Hep Htr.
      cbn [stmt_no_var stmt_no_ext_builtin] in Hns, Hne, Hbi; apply andb_prop in Hns as [_ Ssl]; apply andb_prop in Hne as [_ Esl].
      destruct (IH (c70_stmt_no_var_select_switch _ n sl Ssl) (c70_stmt_no_var_select_switch _ n sl Esl)
                   (s70_no_ext_builtin_select_switch n sl Hbi) Hvs Hms Hes Hles Hve Hme Hee Hlee Hall eep eep' Hep Htr)
        as (Hv1 & Hm1 & Hle1 & Ho1 & Hv1e & Hm1e & Hle1e & Ho1e & Hall1 & Hep1).
      repeat split; try assumption; destruct out; cbn; assumption.
    - intros m f vargs t e le1 le2 m1 m2 out vres m3 Hfe Hex IH Horv Hfr (bf & Hff & _) Hvs Hms Hfas Hve Hme Hfae Hall eep eep' Hep Htr.
      destruct (stmt_no_var save_file._gSaveBuffer (fn_body f)) eqn:Esnv.
      + pose proof (jrb_full70_fn_ast_guards lp bf f H70 Hff) as (Hbi & _ & Hgs_ew).
        pose proof (Hgs_ew Esnv) as Hne_ew; inv Hfe.
        lazymatch goal with
        | Hal : alloc_variables _ empty_env m (fn_vars f) e m1,
          Hbp : bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le1 |- _ =>
          destruct (f70_alloc_vars_no_blk ge b_save empty_env m (fn_vars f) e m1 Hvs Hms
                      (fun id b ty Eg => ltac:(unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate)) Hal) as (Hv1s & Hm1s & He1s);
          destruct (f70_alloc_vars_no_blk ge b_ew empty_env m (fn_vars f) e m1 Hve Hme
                      (fun id b ty Eg => ltac:(unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate)) Hal) as (Hv1e & Hm1e & He1e);
          pose proof (c70_alloc_vars_unchanged _ b_save _ _ _ _ _ Hvs Hal) as Hu1;
          pose proof (f70_bind_params_no_blk b_save _ _ _ _ (f70_create_undef_no_blk b_save (fn_temps f)) Hfas Hbp) as Hle1s;
          pose proof (f70_bind_params_no_blk b_ew _ _ _ _ (f70_create_undef_no_blk b_ew (fn_temps f)) Hfae Hbp) as Hle1e;
          destruct (IH eq_refl Hne_ew Hbi Hv1s Hm1s He1s Hle1s Hv1e Hm1e He1e Hle1e (spec_all4_unchanged_on _ _ _ Hu1 Hall) eep eep' Hep Htr)
            as (Hv2s & Hm2s & _ & Ho2s & Hv2e & Hm2e & _ & Ho2e & Hall2 & Hep');
          assert (Hbls : forall b lo hi, In (b, lo, hi) (blocks_of_env ge e) -> b <> b_save)
            by (intros b lo hi Hinb; unfold blocks_of_env in Hinb; apply in_map_iff in Hinb as ([id [b1 ty1]] & E0 & HinE);
                cbn [block_of_binding] in E0; inv E0; exact (He1s _ _ _ (PTree.elements_complete _ _ _ HinE)));
          assert (Hble : forall b lo hi, In (b, lo, hi) (blocks_of_env ge e) -> b <> b_ew)
            by (intros b lo hi Hinb; unfold blocks_of_env in Hinb; apply in_map_iff in Hinb as ([id [b1 ty1]] & E0 & HinE);
                cbn [block_of_binding] in E0; inv E0; exact (He1e _ _ _ (PTree.elements_complete _ _ _ HinE)));
          destruct (f70_free_list_no_blk b_save _ m2 m3 Hv2s Hm2s Hbls Hfr) as [Hv3s Hm3s];
          destruct (f70_free_list_no_blk b_ew _ m2 m3 Hv2e Hm2e Hble Hfr) as [Hv3e Hm3e];
          pose proof (c70_free_list_unchanged b_save _ m2 m3 Hbls Hfr) as Hu3;
          repeat split; try assumption; try exact (spec_all4_unchanged_on _ _ _ Hu3 Hall2);
          destruct out as [| | | [[v0 ty0]|]]; cbn in Horv; try contradiction;
          [ destruct (fn_return f); cbn in Horv; try contradiction; subst vres; exact I
          | destruct Horv as [_ Hcast]; eapply osr_sem_cast_no_blk; [exact Ho2s | exact Hcast]
          | destruct (fn_return f); cbn in Horv; try contradiction; subst vres; exact I
          | destruct (fn_return f); cbn in Horv; try contradiction; subst vres; exact I
          | destruct Horv as [_ Hcast]; eapply osr_sem_cast_no_blk; [exact Ho2e | exact Hcast]
          | destruct (fn_return f); cbn in Horv; try contradiction; subst vres; exact I ] end.
      + destruct (jrb_full70_gsave_fn_in_save_file_40 lp bf f H70 Hff Esnv) as [fid Hin].
        destruct (Hleaf fid f vargs m eep eep' t m3 vres Hin Hvs (proj2 (spec_mem_no_blk_iff _ _) Hms)
                    (proj2 (spec_forall_val_no_blk_iff _ _) Hfas) Hve (proj2 (spec_mem_no_blk_iff _ _) Hme)
                    (proj2 (spec_forall_val_no_blk_iff _ _) Hfae) Hall Hep Htr
                    (eval_funcall_internal _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfe Hex Horv Hfr))
          as (Hv1 & Hm1 & Hvr1 & Hv2 & Hm2 & Hvr2 & Hall' & Hep').
        repeat split; try assumption;
          first [ apply spec_mem_no_blk_iff; assumption | apply spec_val_no_blk_iff; assumption ].
    - intros m ef targs tres cc vargs t vres m' Hec (bf & Hff & Hbf_ne) Hvs Hms Hfas Hve Hme Hfae Hall eep eep' Hep Htr.
      destruct (spec_extcall_70_preserves_noblk_and_eep lp b_save bm b_pool H70 Habi ef vargs m t vres m'
                  (or_introl (ex_intro _ bf (ex_intro _ targs (ex_intro _ tres (ex_intro _ cc Hff))))) Hec) as [Hnb Hsve].
      destruct (Hnb b_save Hvs Hms Hfas) as (Hv1 & Hm1 & Hvr1).
      destruct (Hnb b_ew Hve Hme Hfae) as (Hv2 & Hm2 & Hvr2).
      assert (Hne_ew : forall sg, ef <> EF_external "osEepromLongWrite"%string sg).
      { intros sg Eef; subst ef; destruct (jrb_full70_ext_fn_in_allowed lp bf _ sg targs tres cc H70 Hff) as [_ Hsym_ew].
        pose proof (Hsym_ew eq_refl) as Hbf_sym; change (globalenv lp) with ge in Hbf_sym; rewrite Hew in Hbf_sym; inv Hbf_sym; exact (Hbf_ne eq_refl). }
      destruct (Hsve Hne_ew Hvs Hms Hfas Hall) as [Heep_eq Hall']; rewrite (Heep_eq eep eep' Htr).
      repeat split; assumption. }
  intros bf fd vargs m m' eep eep' t vres Hff Hne_ew Hfc Hvs Hms Hfas Hvc Hmc Hfac Hvss Hmss Hfass Hve Hme Hfae Hall Hep Htr.
  destruct (Hmut _ _ _ _ _ _ Hfc (ex_intro _ bf (conj Hff Hne_ew))
              Hvs (proj1 (spec_mem_no_blk_iff _ _) Hms) (proj1 (spec_forall_val_no_blk_iff _ _) Hfas)
              Hve (proj1 (spec_mem_no_blk_iff _ _) Hme) (proj1 (spec_forall_val_no_blk_iff _ _) Hfae) Hall eep eep' Hep Htr)
    as (Hv1 & Hm1 & Hvr1 & Hv2 & Hm2 & Hvr2 & Hall' & Hep').
  destruct (op_full70_eval_funcall_preserves_fn_ptr_isolation lp b_save bm b_pool save_file._save_file_collect_star_or_key b_collect
              H70 Habi (or_introl eq_refl) Hcol bf fd m vargs t m' vres Hff Hfc Hvc
              (proj1 (spec_mem_no_blk_iff _ _) Hmc) (proj1 (spec_forall_val_no_blk_iff _ _) Hfac)) as (Hvc' & Hmc' & Hvrc').
  destruct (op_full70_eval_funcall_preserves_fn_ptr_isolation lp b_save bm b_pool save_file._save_file_set_star_flags b_set_sf
              H70 Habi (or_intror (or_introl eq_refl)) Hssf bf fd m vargs t m' vres Hff Hfc Hvss
              (proj1 (spec_mem_no_blk_iff _ _) Hmss) (proj1 (spec_forall_val_no_blk_iff _ _) Hfass)) as (Hvss' & Hmss' & Hvrss').
  repeat split; try assumption;
    first [ apply spec_mem_no_blk_iff; assumption | apply spec_val_no_blk_iff; assumption ].
Qed.

(* ======================================================================= *)
(* 3. 70-TU `interact_star_or_key` Guard & Read-Only Table Bridges         *)
(* ======================================================================= *)

Local Lemma c70_lo_cenv_has_prog :
  forall (p lp : Clight.program), linkorder p lp ->
    (forall s f d, cenv_off (prog_comp_env p) s f = OK (d, Full) -> cenv_off (genv_cenv (globalenv lp)) s f = OK (d, Full)) /\
    (forall s co, PTree.get s (prog_comp_env p) = Some co -> PTree.get s (genv_cenv (globalenv lp)) = Some co) /\
    (forall s f d,
       union_field_offset (prog_comp_env p) f (match PTree.get s (prog_comp_env p) with Some co => co_members co | None => nil end) = OK (d, Full) ->
       union_field_offset (genv_cenv (globalenv lp)) f (match PTree.get s (genv_cenv (globalenv lp)) with Some co => co_members co | None => nil end) = OK (d, Full)).
Proof.
  intros p lp Hlo; pose proof (build_composite_env_consistent _ _ (prog_comp_env_eq p)) as Hcons.
  repeat split.
  - intros s f d Hof; unfold cenv_off in *; destruct ((prog_comp_env p) ! s) as [co|] eqn:Eco; [| discriminate].
    rewrite (linkorder_genv_cenv_extends lp p s co Hlo Eco),
            (linkorder_field_offset_agree_ge lp p f (co_members co) Hlo (co_consistent_complete _ _ (Hcons s co Eco))); exact Hof.
  - intros s co Hco; exact (linkorder_genv_cenv_extends lp p s co Hlo Hco).
  - intros s f d Hufo; destruct ((prog_comp_env p) ! s) as [co|] eqn:Eco; [| cbn in Hufo; discriminate].
    assert (Hal0 : forall a, a > 0 -> align 0 a = 0) by (intros a Ha; unfold align; rewrite Z.add_0_l, Z.div_small by lia; reflexivity).
    rewrite (linkorder_genv_cenv_extends lp p s co Hlo Eco); clear -Hufo Hal0; revert Hufo; generalize (co_members co) as ms;
      induction ms as [| [id0 ty0 | id0 sz0 sg0 a0 w0 pad0] r IH]; intro Hufo; cbn in *;
      [ exact Hufo
      | destruct (ident_eq f id0);
          [ rewrite (Hal0 (bitalignof (prog_comp_env p) ty0)) in Hufo by (unfold bitalignof; pose proof (alignof_pos (prog_comp_env p) ty0); lia);
            rewrite (Hal0 (bitalignof (prog_comp_env lp) ty0)) by (unfold bitalignof; pose proof (alignof_pos (prog_comp_env lp) ty0); lia);
            exact Hufo
          | exact (IH Hufo)]
      | destruct (ident_eq f id0); [exact Hufo | exact (IH Hufo)] ].
Qed.

Lemma jrb_full70_cenv_has_interaction :
  forall lp, jrb_linked_full_70 lp -> cenv_has_interaction (globalenv lp).
Proof.
  intros lp H70; apply (c70_lo_cenv_has_prog interaction.prog lp).
  apply (jrb_full70_LO_full69_member lp interaction.prog H70); unfold jrb_full_tus, jrb_core_tus, jrb_core_rest;
    apply in_or_app; left; cbn [In]; do 14 right; left; reflexivity.
Qed.

Theorem op_full70_interact_star_or_key_guard_bridge :
  forall lp e le m b_crs bo crs_z bp t le' m' out,
    jrb_linked_full_70 lp -> le ! interaction._o = Some (Vptr bo Ptrofs.zero) ->
    Mem.load Mint16signed m b_crs 0 = Some (Vint (Int.repr crs_z)) ->
    Mem.load Mint32 m bo 392 = Some (Vint bp) -> (crs_z = 3 -> Int.signed (star_index_of bp) <> 2) ->
    exec_stmt function_entry2 (globalenv lp) e le m
      (Ssequence (Sset interaction._t'8 (Ederef (Ebinop Oadd
        (Efield (Efield (Ederef (Etempvar interaction._o (tptr (Tstruct interaction._Object noattr))) (Tstruct interaction._Object noattr))
          interaction._rawData (Tunion interaction.__727 noattr)) interaction._asS32 (tarray tint 80))
        (Econst_int (Int.repr 64) tint) (tptr tint)) tint))
        (Sset interaction._starIndex (Ebinop Oand (Ebinop Oshr (Etempvar interaction._t'8 tint) (Econst_int (Int.repr 24) tint) tint) (Econst_int (Int.repr 31) tint) tint)))
      t le' m' out ->
    m' = m /\ le' ! interaction._starIndex = Some (Vint (star_index_of bp)) /\
    0 <= Int.signed (star_index_of bp) <= 31 /\ (crs_z <> 3 \/ Int.signed (Int.sign_ext 16 (star_index_of bp)) <> 2).
Proof.
  intros lp e le m b_crs bo crs_z bp t le' m' out H70 Hlo _ Hbp Hguard Hex.
  destruct (exec_star_index_set_exact (globalenv lp) e le m bo bp t le' m' out
              (jrb_full70_cenv_has_interaction lp H70) Hlo Hbp Hex) as (Em & Hsi & Hrng & Hext).
  split; [exact Em | split; [exact Hsi | split; [exact Hrng |]]].
  destruct (Z.eq_dec crs_z 3) as [-> | Hne]; [right; rewrite Hext; exact (Hguard eq_refl) | left; exact Hne].
Qed.

Theorem op_full70_read_only_table_non_ref_preserves :
  forall lp id0 b0 m fd vargs t m' vres,
    jrb_linked_full_70 lp -> In id0 critical_5_ids -> Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    (forall ef va m1 tr vr m2, Mem.valid_block m1 b0 -> mem_no_blk_ptr b0 m1 -> Forall (val_no_blk b0) va ->
      Mem.unchanged_on (fun b _ => b = b0) m m1 -> external_call ef (globalenv lp) va m1 tr vr m2 ->
      Mem.valid_block m2 b0 /\ mem_no_blk_ptr b0 m2 /\ val_no_blk b0 vr /\ Mem.unchanged_on (fun b _ => b = b0) m m2) ->
    (forall fn va m1 tr vr m2, stmt_no_var id0 (fn_body fn) = false -> Mem.valid_block m1 b0 -> mem_no_blk_ptr b0 m1 ->
      Forall (val_no_blk b0) va -> Mem.unchanged_on (fun b _ => b = b0) m m1 ->
      eval_funcall function_entry2 (globalenv lp) m1 (Internal fn) va tr m2 vr ->
      Mem.valid_block m2 b0 /\ mem_no_blk_ptr b0 m2 /\ val_no_blk b0 vr /\ Mem.unchanged_on (fun b _ => b = b0) m m2) ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
    eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres /\ Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros lp id0 b0 m fd vargs t m' vres _ Hin Hsym Hext Href Hvb Hm Hfa Hfc.
  exact (full69_non_ref_call_preserves_table_block (globalenv lp) id0 b0 m fd vargs t m' vres Hin Hsym Hext Href Hvb Hm Hfa Hfc).
Qed.

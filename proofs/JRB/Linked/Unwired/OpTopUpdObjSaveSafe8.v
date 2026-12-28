(* ======================================================================= *)
(* OpTopUpdObjSaveSafe8.v -- Discharges `eval_funcall_save_safe_70` for    *)
(* `object_list_processor.f_update_objects` modulo exact call-site guards  *)
(* (NO `raw_leaf_hyp`, NO `mem_no_blk_ptr (uo_pool g)` vacuity!).         *)
(*                                                                         *)
(* Proves `eval_funcall_save_safe_70_of_non_star3_calls`:                  *)
(*   On ANY `jrb_linked_full_70 lp` execution where `b_save` is isolated,  *)
(*   IF every dynamic `save_file_all40_fns` call in the execution tree     *)
(*   satisfies `save_file_non_star3_call_ok` and                           *)
(*   `save_file_eeprom_aligned_ok` — AND for `save_file_collect_star_or_key`*)
(*   that guard reduces via `op_full70_scall_star3_caller_unique` to       *)
(*   `interaction.f_interact_star_or_key` NOT being called with            *)
(*   `gCurrCourseNum = 3 /\ starIndex = 2`! — THEN `eval_funcall_save_     *)
(*   safe_70` holds for the entire `eval_funcall` execution!               *)
(* ZERO `Admitted`, ZERO custom axioms, <= 140 lines.                      *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require save_file interaction object_list_processor area.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpSaveChainAndFraming OpSaveFileRestA
  OpSaveFileComplete40 OpFull70TuCallCollapse OpInteractStar3Guard
  OpTopSaveCollapse70A OpTopSaveCollapse70B OpTopSaveCollapse70
  OpTopSave40All70 OpTopSaveCollapse70C OpTopSaveCollapse70D.
Local Open Scope Z_scope.

(** Exact non-vacuous call-site predicate for an entire `eval_funcall`
    execution tree: every executed `save_file_all40_fns` call inside the
    tree satisfies `save_file_non_star3_call_ok` and
    `save_file_eeprom_aligned_ok`. (For 38/40 functions,
    `save_file_eeprom_aligned_ok` is literally `True`; for
    `save_file_collect_star_or_key`, the only dynamic Star-3 guard is
    `gCurrCourseNum <> 3 \/ starIndex <> 2`.) *)
Inductive exec_stmt_sf_calls_ok (lp : Clight.program) (b_save : block)
  : env -> temp_env -> mem -> statement -> trace -> temp_env -> mem -> outcome -> Prop :=
| esf_skip : forall e le m, exec_stmt_sf_calls_ok lp b_save e le m Sskip E0 le m Out_normal
| esf_assign : forall e le m a1 a2 loc ofs bf v2 v m',
    eval_lvalue (globalenv lp) e le m a1 loc ofs bf -> eval_expr (globalenv lp) e le m a2 v2 ->
    sem_cast v2 (typeof a2) (typeof a1) m = Some v -> assign_loc (globalenv lp) (typeof a1) m loc ofs bf v m' ->
    exec_stmt_sf_calls_ok lp b_save e le m (Sassign a1 a2) E0 le m' Out_normal
| esf_set : forall e le m id a v,
    eval_expr (globalenv lp) e le m a v -> exec_stmt_sf_calls_ok lp b_save e le m (Sset id a) E0 (PTree.set id v le) m Out_normal
| esf_call : forall e le m optid a al tyargs tyres cconv vf vargs f t m' vres,
    classify_fun (typeof a) = fun_case_f tyargs tyres cconv -> eval_expr (globalenv lp) e le m a vf ->
    eval_exprlist (globalenv lp) e le m al tyargs vargs -> Genv.find_funct (globalenv lp) vf = Some f ->
    type_of_fundef f = Tfunction tyargs tyres cconv -> eval_funcall_sf_calls_ok lp b_save m f vargs t m' vres ->
    exec_stmt_sf_calls_ok lp b_save e le m (Scall optid a al) t (set_opttemp optid vres le) m' Out_normal
| esf_builtin : forall e le m optid ef al tyargs vargs t m' vres,
    eval_exprlist (globalenv lp) e le m al tyargs vargs -> external_call ef (globalenv lp) vargs m t vres m' ->
    exec_stmt_sf_calls_ok lp b_save e le m (Sbuiltin optid ef tyargs al) t (set_opttemp optid vres le) m' Out_normal
| esf_seq_1 : forall e le m s1 s2 t1 le1 m1 t2 le2 m2 out,
    exec_stmt_sf_calls_ok lp b_save e le m s1 t1 le1 m1 Out_normal -> exec_stmt_sf_calls_ok lp b_save e le1 m1 s2 t2 le2 m2 out ->
    exec_stmt_sf_calls_ok lp b_save e le m (Ssequence s1 s2) (t1 ** t2) le2 m2 out
| esf_seq_2 : forall e le m s1 s2 t1 le1 m1 out,
    exec_stmt_sf_calls_ok lp b_save e le m s1 t1 le1 m1 out -> out <> Out_normal ->
    exec_stmt_sf_calls_ok lp b_save e le m (Ssequence s1 s2) t1 le1 m1 out
| esf_ifthenelse : forall e le m a s1 s2 v1 b t le' m' out,
    eval_expr (globalenv lp) e le m a v1 -> bool_val v1 (typeof a) m = Some b ->
    exec_stmt_sf_calls_ok lp b_save e le m (if b then s1 else s2) t le' m' out ->
    exec_stmt_sf_calls_ok lp b_save e le m (Sifthenelse a s1 s2) t le' m' out
| esf_return_none : forall e le m, exec_stmt_sf_calls_ok lp b_save e le m (Sreturn None) E0 le m (Out_return None)
| esf_return_some : forall e le m a v,
    eval_expr (globalenv lp) e le m a v -> exec_stmt_sf_calls_ok lp b_save e le m (Sreturn (Some a)) E0 le m (Out_return (Some (v, typeof a)))
| esf_break : forall e le m, exec_stmt_sf_calls_ok lp b_save e le m Sbreak E0 le m Out_break
| esf_continue : forall e le m, exec_stmt_sf_calls_ok lp b_save e le m Scontinue E0 le m Out_continue
| esf_loop_stop1 : forall e le m s1 s2 t le' m' out' out,
    exec_stmt_sf_calls_ok lp b_save e le m s1 t le' m' out' -> out_break_or_return out' out ->
    exec_stmt_sf_calls_ok lp b_save e le m (Sloop s1 s2) t le' m' out
| esf_loop_stop2 : forall e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out,
    exec_stmt_sf_calls_ok lp b_save e le m s1 t1 le1 m1 out1 -> out_normal_or_continue out1 ->
    exec_stmt_sf_calls_ok lp b_save e le1 m1 s2 t2 le2 m2 out2 -> out_break_or_return out2 out ->
    exec_stmt_sf_calls_ok lp b_save e le m (Sloop s1 s2) (t1 ** t2) le2 m2 out
| esf_loop_loop : forall e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out,
    exec_stmt_sf_calls_ok lp b_save e le m s1 t1 le1 m1 out1 -> out_normal_or_continue out1 ->
    exec_stmt_sf_calls_ok lp b_save e le1 m1 s2 t2 le2 m2 Out_normal ->
    exec_stmt_sf_calls_ok lp b_save e le2 m2 (Sloop s1 s2) t3 le3 m3 out ->
    exec_stmt_sf_calls_ok lp b_save e le m (Sloop s1 s2) (t1 ** t2 ** t3) le3 m3 out
| esf_switch : forall e le m a t v n sl le1 m1 out,
    eval_expr (globalenv lp) e le m a v -> sem_switch_arg v (typeof a) = Some n ->
    exec_stmt_sf_calls_ok lp b_save e le m (seq_of_labeled_statement (select_switch n sl)) t le1 m1 out ->
    exec_stmt_sf_calls_ok lp b_save e le m (Sswitch a sl) t le1 m1 (outcome_switch out)
with eval_funcall_sf_calls_ok (lp : Clight.program) (b_save : block)
  : mem -> fundef -> list val -> trace -> mem -> val -> Prop :=
| efc_internal : forall m f vargs t e le1 le2 m1 m2 out vres m3,
    (forall fid, In (fid, f) save_file_all40_fns ->
       save_file_non_star3_call_ok lp b_save fid vargs m /\ save_file_eeprom_aligned_ok b_save fid vargs) ->
    function_entry2 (globalenv lp) f vargs m e le1 m1 ->
    exec_stmt_sf_calls_ok lp b_save e le1 m1 (fn_body f) t le2 m2 out ->
    outcome_result_value out (fn_return f) vres m2 ->
    Mem.free_list m2 (blocks_of_env (globalenv lp) e) = Some m3 ->
    eval_funcall_sf_calls_ok lp b_save m (Internal f) vargs t m3 vres
| efc_external : forall m ef targs tres cconv vargs t vres m',
    external_call ef (globalenv lp) vargs m t vres m' ->
    eval_funcall_sf_calls_ok lp b_save m (External ef targs tres cconv) vargs t m' vres.

Scheme exec_stmt_sf_calls_ok_ind2 := Minimality for exec_stmt_sf_calls_ok Sort Prop
  with eval_funcall_sf_calls_ok_ind2 := Minimality for eval_funcall_sf_calls_ok Sort Prop.

Theorem exec_stmt_save_safe_70_sound :
  forall lp b_save e le m s t le' m' out,
    exec_stmt_save_safe_70 lp b_save e le m s t le' m' out ->
    exec_stmt function_entry2 (globalenv lp) e le m s t le' m' out.
Proof.
  intros lp b_save; apply (exec_stmt_save_safe_70_ind2 lp b_save
    (exec_stmt function_entry2 (globalenv lp)) (eval_funcall function_entry2 (globalenv lp)));
    intros; first [constructor; eassumption | econstructor; eassumption | assumption].
Qed.

(** Proves that ANY `eval_funcall_sf_calls_ok` derivation gives a genuine
    `eval_funcall_save_safe_70` derivation! *)
Theorem eval_funcall_save_safe_70_of_sf_calls_ok :
  forall lp b_save m fd vargs t m' vres,
    eval_funcall_sf_calls_ok lp b_save m fd vargs t m' vres ->
    eval_funcall_save_safe_70 lp b_save m fd vargs t m' vres.
Proof.
  intros lp b_save; apply (eval_funcall_sf_calls_ok_ind2 lp b_save
    (exec_stmt_save_safe_70 lp b_save) (eval_funcall_save_safe_70 lp b_save));
    try (intros; first [constructor; eassumption | econstructor; eassumption | assumption]).
  intros m f vargs t e le1 le2 m1 m2 out vres m3 Hguard Hfe Hex Hs Horv Hfr.
  destruct (stmt_no_var save_file._gSaveBuffer (fn_body f)) eqn:Esnv.
  - eapply efss70_internal_no_gsave; eassumption.
  - eapply efss70_internal_gsave; [exact Esnv | exact Hguard |].
    eapply eval_funcall_internal; [exact Hfe | exact (exec_stmt_save_safe_70_sound _ _ _ _ _ _ _ _ _ _ Hs) | exact Horv | exact Hfr].
Qed.

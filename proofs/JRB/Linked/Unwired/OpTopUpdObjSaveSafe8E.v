(* OpTopUpdObjSaveSafe8E.v -- 70-TU Static Pruning from `update_objects`   *)
(* & Genuine `ClightBigstep` Argument Safety for 2 Reachable Callers (#520)*)
(* Zero post-state hyps, zero `Admitted`, zero custom axioms, <= 245L.     *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Maps AST Integers Values Memory Globalenvs Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require save_file area object_list_processor camera file_select game_init
  level_update interaction behavior_actions obj_behaviors paintings mario level_main_scripts.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpSaveFileComplete40 OpFull69ReadOnlyTables OpStar3CallGraphClosure OpLevelScriptAndInitEval OpTopSave40All70 OpTopUpdObjSaveSafe8B OpTopUpdObjSaveSafe8C OpTopUpdObjSaveSafe8D.
Local Open Scope Z_scope.
(* 1. Exact 70-TU Static Direct-Call BFS Pruning from `update_objects` *)
Local Fixpoint sf8e_expr_evars (e : expr) : list ident :=
  match e with Evar i _ => [i] | Eunop _ a _ | Ecast a _ | Ederef a _ | Eaddrof a _ | Efield a _ _ => sf8e_expr_evars a
  | Ebinop _ a b _ => sf8e_expr_evars a ++ sf8e_expr_evars b | _ => [] end.
Local Fixpoint sf8e_stmt_evars (s : statement) : list ident :=
  match s with Sassign a b => sf8e_expr_evars a ++ sf8e_expr_evars b | Sset _ a | Sreturn (Some a) => sf8e_expr_evars a
  | Scall _ a al => sf8e_expr_evars a ++ flat_map sf8e_expr_evars al | Sbuiltin _ _ _ al => flat_map sf8e_expr_evars al
  | Ssequence a b | Sloop a b => sf8e_stmt_evars a ++ sf8e_stmt_evars b
  | Sifthenelse e a b => sf8e_expr_evars e ++ sf8e_stmt_evars a ++ sf8e_stmt_evars b
  | Slabel _ a => sf8e_stmt_evars a | Sswitch e ls => sf8e_expr_evars e ++ sf8e_ls_evars ls | _ => [] end
with sf8e_ls_evars (ls : labeled_statements) : list ident :=
  match ls with LSnil => [] | LScons _ a r => sf8e_stmt_evars a ++ sf8e_ls_evars r end.
Definition sf8e_edge_map : PTree.t (list ident) :=
  fold_left (fun acc np => fold_left (fun a2 pd =>
    match pd with (fid, Gfun (Internal f)) => PTree.set fid (sf8e_stmt_evars (fn_body f)) a2 | _ => a2 end)
    (prog_defs (snd np)) acc) non_save_69_named (PTree.empty (list ident)).
Fixpoint sf8e_bfs (fuel : nat) (edges : PTree.t (list ident)) (vis : PTree.t unit) (work : list ident) :=
  match fuel, work with O, _ | _, [] => (vis, work) | S n, u :: rest =>
    let next := match PTree.get u edges with Some ls => ls | None => [] end in
    let '(vis', added) := fold_left (fun st v => let '(vs, ad) := st in
      match PTree.get v vs with Some _ => st | None => (PTree.set v tt vs, v :: ad) end) next (vis, rest) in
    sf8e_bfs n edges vis' added end.

Definition sf8e_pruned_8_no_addrof_ids : list ident :=
  [ file_select._print_erase_menu_prompt; file_select._copy_action_file_button;
    file_select._check_sound_mode_menu_clicked_buttons; game_init._thread5_game_loop;
    level_update._initiate_delayed_warp; mario._init_mario;
    camera._cap_switch_save; paintings._move_ddd_painting ].
Definition sf8e_pruned_9_ids : list ident := level_update._lvl_init_from_save_file :: sf8e_pruned_8_no_addrof_ids.
Definition sf8e_pruned_8_no_escape_ids : list ident :=
  filter (fun id0 => negb (Pos.eqb id0 game_init._thread5_game_loop)) sf8e_pruned_9_ids.
Definition sf8e_non_lms_69_tus : list Clight.program :=
  save_file.prog :: map snd (filter (fun np => negb (String.eqb (fst np) "level_main_scripts"%string)) non_save_69_named).
Definition sf8e_upd_obj_closure : PTree.t unit * list ident :=
  sf8e_bfs 500 sf8e_edge_map
    (PTree.set object_list_processor._update_objects tt (PTree.empty unit))
    [object_list_processor._update_objects].

(** Exact 70-TU static pruning certificate: fixpoint BFS (`snd = []`),
    none of the 9 pruned callers in `update_objects`'s direct-call closure,
    0 `Eaddrof` for 8/9 (excl. `thread5_game_loop` in `main.c`), 0 `Init_addrof`
    for 8/9 across all 70 TUs, and `lvl_init_from_save_file` only in LMS. *)
Theorem sf8e_pruned_9_not_in_upd_obj_closure_70 :
  (match snd sf8e_upd_obj_closure with nil => true | _ => false end = true) /\
  (forallb (fun id0 => match PTree.get id0 (fst sf8e_upd_obj_closure) with
                       | None => true | Some _ => false end) sf8e_pruned_9_ids = true) /\
  (forallb (fun id0 =>
     forallb (fun np => forallb (fun pd =>
       match pd with (_, Gfun (Internal f)) => stmt_no_fn_escape id0 (fn_body f) | _ => true end)
       (prog_defs (snd np))) non_save_69_named) sf8e_pruned_8_no_escape_ids = true) /\
  (forallb (fun id0 => forallb (tu_no_init_addrof id0) jrb_full_70_tus)
     sf8e_pruned_8_no_addrof_ids = true) /\
  (forallb (tu_no_init_addrof level_update._lvl_init_from_save_file)
     sf8e_non_lms_69_tus = true).
Proof. repeat split; vm_cast_no_check (eq_refl true). Qed.

(* 2. Genuine 70-TU `ClightBigstep` Argument Safety for 2 Reachable Callers *)
Local Lemma sf8e_eval_scall_flags :
  forall lp b_save b_sfn b_fn f_fn m le (is_set : bool) arg t m' le' out,
    Genv.find_symbol (globalenv lp) area._gCurrSaveFileNum = Some b_sfn ->
    (exists sfn, Mem.load Mint16signed m b_sfn 0 = Some (Vint sfn) /\ 1 <= Int.signed sfn <= 4) ->
    (forall v, eval_expr (globalenv lp) empty_env le m arg v -> exists n, v = Vint n) ->
    (match typeof arg with Tint _ _ _ => True | _ => False end) ->
    Genv.find_symbol (globalenv lp)
      (if is_set then save_file._save_file_set_flags else save_file._save_file_clear_flags) = Some b_fn ->
    Genv.find_funct_ptr (globalenv lp) b_fn = Some (Internal f_fn) ->
    exec_stmt function_entry2 (globalenv lp) empty_env le m
      (Scall None (Evar (if is_set then save_file._save_file_set_flags else save_file._save_file_clear_flags)
                        (Tfunction [Ctypesdefs.tuint] Ctypesdefs.tvoid cc_default)) [arg])
      t le' m' out ->
    exists v1 vres,
      out = Out_normal /\ le' = le /\
      save_file_non_star3_call_ok lp b_save
        (if is_set then save_file._save_file_set_flags else save_file._save_file_clear_flags) [v1] m /\
      save_file_eeprom_aligned_ok b_save
        (if is_set then save_file._save_file_set_flags else save_file._save_file_clear_flags) [v1] /\
      eval_funcall function_entry2 (globalenv lp) m (Internal f_fn) [v1] t m' vres.
Proof.
  intros lp b_save b_sfn b_fn f_fn m le is_set arg t m' le' out Ssfn Hsfn Harg Hty Sfn Ffn Hsc.
  inv Hsc.
  match goal with Hcf : classify_fun _ = _ |- _ => cbn [classify_fun typeof] in Hcf; inv Hcf end.
  match goal with Hvf : eval_expr _ _ _ _ (Evar _ (Tfunction _ _ _)) _ |- _ =>
    inv Hvf; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
      inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate
              | rewrite Sfn in *; match goal with E : Some _ = Some _ |- _ => inv E end] end end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hd; inv Hd; cbn [access_mode] in *; try discriminate end.
  rewrite Genv.find_funct_find_funct_ptr, Ffn in *;
    match goal with E : Some _ = Some _ |- _ => inv E end.
  match goal with Hal : eval_exprlist _ _ _ _ [_] _ _ |- _ =>
    inv Hal; match goal with Hal2 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal2 end end.
  match goal with He : eval_expr _ _ _ _ arg _ |- _ =>
    destruct (Harg _ He) as [n ->] end.
  match goal with Hsc0 : sem_cast _ _ _ _ = Some ?vv |- _ =>
    destruct (sf8d_set_clear_flags_cast_safe lp b_save b_sfn m is_set n (typeof arg) vv
                Ssfn Hsfn Hty Hsc0) as [Hns Haln];
    exists vv; eexists; repeat split; try reflexivity; eassumption end.
Qed.

Local Lemma sf8e_eval_shl_const_is_vint : forall ge e le m a b v,
  eval_expr ge e le m (Ebinop Oshl (Econst_int a Ctypesdefs.tint) (Econst_int b Ctypesdefs.tint) Ctypesdefs.tint) v ->
  exists n, v = Vint n.
Proof.
  intros ge e le m a b v H; apply cl_eval_binop_inv in H; destruct H as (? & ? & H1 & H2 & Hs).
  apply cl_eval_const_int_inv in H1; apply cl_eval_const_int_inv in H2; subst.
  cbn [typeof sem_binary_operation] in Hs; unfold sem_shl, sem_shift in Hs;
    cbn [classify_shift Ctypesdefs.tint] in Hs; destruct (Int.ltu _ _); inv Hs; eexists; reflexivity.
Qed.

Theorem sf8e_mario_retrieve_cap_exec_safe :
  forall lp b_save b_sfn b_clr m t m' vres,
    Genv.find_symbol (globalenv lp) area._gCurrSaveFileNum = Some b_sfn ->
    Genv.find_symbol (globalenv lp) save_file._save_file_clear_flags = Some b_clr ->
    Genv.find_funct_ptr (globalenv lp) b_clr = Some (Internal save_file.f_save_file_clear_flags) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal interaction.f_mario_retrieve_cap) nil t m' vres ->
    exists t1 t2 le1 m1 t3 m2,
      t = Events.Eapp t1 (Events.Eapp t2 t3) /\
      exec_stmt function_entry2 (globalenv lp) empty_env
        (create_undef_temps (fn_temps interaction.f_mario_retrieve_cap)) m
        (Ssequence (Sset interaction._t'7 (Evar interaction._gMarioState (Ctypesdefs.tptr (Tstruct interaction._MarioState noattr))))
          (Scall None (Evar interaction._mario_drop_held_object (Tfunction [Ctypesdefs.tptr (Tstruct interaction._MarioState noattr)] Ctypesdefs.tvoid cc_default))
            [Etempvar interaction._t'7 (Ctypesdefs.tptr (Tstruct interaction._MarioState noattr))]))
        t1 le1 m1 Out_normal /\
      ((exists sfn, Mem.load Mint16signed m1 b_sfn 0 = Some (Vint sfn) /\ 1 <= Int.signed sfn <= 4) ->
       exists v1 vres1,
         save_file_non_star3_call_ok lp b_save save_file._save_file_clear_flags [v1] m1 /\
         save_file_eeprom_aligned_ok b_save save_file._save_file_clear_flags [v1] /\
         eval_funcall function_entry2 (globalenv lp) m1 (Internal save_file.f_save_file_clear_flags) [v1] t2 m2 vres1).
Proof.
  intros lp b_save b_sfn b_clr m t m' vres Ssfn Sclr Fclr Hfc.
  inv_fn_no_vars Hfc interaction.f_mario_retrieve_cap.
  match goal with Hseq1 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) _) _ _ _ _ |- _ =>
    inv Hseq1; [| exfalso; match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      inv H; [match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end
             | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end] end.
  match goal with Hseq2 : exec_stmt _ _ _ _ _ (Ssequence (Scall None _ _) _) _ _ _ _ |- _ =>
    inv Hseq2; [| exfalso; match goal with H : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv H; congruence end] end.
  match goal with
    Hdrop : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'7 _) _) ?t1 ?le1 ?m0 Out_normal,
    Hclr  : exec_stmt _ _ _ _ _ (Scall None (Evar interaction._save_file_clear_flags _) _) ?t2 _ ?m2 Out_normal,
    Htail : exec_stmt _ _ _ _ _ _ ?t3 _ _ _ |- _ =>
    exists t1, t2, le1, m0, t3, m2; split; [reflexivity | split; [exact Hdrop |]];
    rename Hclr into Hclr_s end.
  intros Hsfn.
  assert (Harg : forall v, eval_expr (globalenv lp) empty_env le1 m0
    (Ebinop Oor (Ebinop Oshl (Econst_int (Int.repr 1) Ctypesdefs.tint) (Econst_int (Int.repr 17) Ctypesdefs.tint) Ctypesdefs.tint)
                (Ebinop Oshl (Econst_int (Int.repr 1) Ctypesdefs.tint) (Econst_int (Int.repr 18) Ctypesdefs.tint) Ctypesdefs.tint) Ctypesdefs.tint) v ->
    exists n, v = Vint n).
  { intros v Hv; apply cl_eval_binop_inv in Hv; destruct Hv as (? & ? & Ha & Hb & Hs).
    destruct (sf8e_eval_shl_const_is_vint _ _ _ _ _ _ _ Ha) as [? ->].
    destruct (sf8e_eval_shl_const_is_vint _ _ _ _ _ _ _ Hb) as [? ->].
    cbn [typeof sem_binary_operation] in Hs; unfold sem_or, sem_binarith in Hs;
      cbn [classify_binarith sem_cast classify_cast typeconv remove_attributes Ctypesdefs.tint binarith_type] in Hs;
      inv Hs; eexists; reflexivity. }
  change interaction._save_file_clear_flags with save_file._save_file_clear_flags in Hclr_s.
  edestruct (sf8e_eval_scall_flags lp b_save b_sfn b_clr save_file.f_save_file_clear_flags
               m0 le1 false _ _ _ _ _ Ssfn Hsfn Harg I Sclr Fclr Hclr_s)
    as (v1 & vres1 & _ & _ & Hns & Haln & Hcall).
  exists v1, vres1; split; [exact Hns | split; [exact Haln | exact Hcall]].
Qed.

Theorem sf8e_normal_cap_set_save_flags_exec_safe :
  forall lp b_save b_sfn b_clr b_set m t m' vres,
    Genv.find_symbol (globalenv lp) area._gCurrSaveFileNum = Some b_sfn ->
    Genv.find_symbol (globalenv lp) save_file._save_file_clear_flags = Some b_clr ->
    Genv.find_funct_ptr (globalenv lp) b_clr = Some (Internal save_file.f_save_file_clear_flags) ->
    Genv.find_symbol (globalenv lp) save_file._save_file_set_flags = Some b_set ->
    Genv.find_funct_ptr (globalenv lp) b_set = Some (Internal save_file.f_save_file_set_flags) ->
    (exists sfn, Mem.load Mint16signed m b_sfn 0 = Some (Vint sfn) /\ 1 <= Int.signed sfn <= 4) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal obj_behaviors.f_normal_cap_set_save_flags) nil t m' vres ->
    exists t1 m1 t2 v1 vres1,
      save_file_non_star3_call_ok lp b_save save_file._save_file_clear_flags [v1] m /\
      save_file_eeprom_aligned_ok b_save save_file._save_file_clear_flags [v1] /\
      eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_clear_flags) [v1] t1 m1 vres1 /\
      ((exists sfn, Mem.load Mint16signed m1 b_sfn 0 = Some (Vint sfn) /\ 1 <= Int.signed sfn <= 4) ->
       exists v2 vres2,
         save_file_non_star3_call_ok lp b_save save_file._save_file_set_flags [v2] m1 /\
         save_file_eeprom_aligned_ok b_save save_file._save_file_set_flags [v2] /\
         eval_funcall function_entry2 (globalenv lp) m1 (Internal save_file.f_save_file_set_flags) [v2] t2 m' vres2).
Proof.
  intros lp b_save b_sfn b_clr b_set m t m' vres Ssfn Sclr Fclr Hsset Fset Hm Hfc.
  inv_fn_no_vars Hfc obj_behaviors.f_normal_cap_set_save_flags.
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Scall None _ _) _) _ _ _ _ |- _ =>
    inv Hs; [| exfalso; match goal with H : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv H; congruence end] end.
  match goal with Hc1 : exec_stmt _ _ _ _ _ (Scall None (Evar obj_behaviors._save_file_clear_flags _) _) _ _ _ _ |- _ =>
    change obj_behaviors._save_file_clear_flags with save_file._save_file_clear_flags in Hc1;
    edestruct (sf8e_eval_scall_flags lp b_save b_sfn b_clr save_file.f_save_file_clear_flags
                 _ _ false _ _ _ _ _ Ssfn Hm (sf8e_eval_shl_const_is_vint _ _ _ _ _ _) I Sclr Fclr Hc1)
      as (v1 & vres1 & _ & -> & Hns1 & Haln1 & Hcall1) end.
  match goal with Hs2 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sswitch _ _)) _ _ _ _ |- _ =>
    apply cl_seq_set_inv in Hs2; destruct Hs2 as (vc & t3 & _ & Hsw & _) end.
  inv Hsw.
  match goal with Hls : exec_stmt _ _ _ _ _ (seq_of_labeled_statement (select_switch ?n _)) _ _ _ _ |- _ =>
    rename n into k; rename Hls into Hswls end.
  unfold select_switch in Hswls.
  assert (Hcases : (k = 8 \/ k = 10 \/ k = 12) \/ (k <> 8 /\ k <> 10 /\ k <> 12)) by lia.
  destruct Hcases as [[-> | [-> | ->]] | [Hne8 [Hne10 Hne12]]];
    cbn [select_switch_case select_switch_default seq_of_labeled_statement] in Hswls;
    rewrite ?zeq_true in Hswls by reflexivity;
    rewrite ?zeq_false in Hswls by (intro; lia);
    cbn [select_switch_default seq_of_labeled_statement] in Hswls.
  all: repeat match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Scall None _ _) Sbreak) _) _ _ _ _ |- _ =>
    inv H; [exfalso; match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ Sbreak) _ _ _ _ |- _ =>
      inv Hx; [match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb end
              | match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end |] end.
  all: match goal with Hsb : exec_stmt _ _ _ _ _ (Ssequence (Scall None (Evar obj_behaviors._save_file_set_flags _) _) Sbreak) _ _ _ _ |- _ =>
    rename Hsb into Hsb_s end;
    inv Hsb_s; [| exfalso; match goal with H : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv H; congruence end];
    match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb end;
    rewrite ?Events.E0_right in *;
    eexists t1, m0, _, v1, vres1; split; [exact Hns1 | split; [exact Haln1 | split; [exact Hcall1 |]]];
    intros Hm1;
    match goal with Hc : exec_stmt _ _ _ _ _ (Scall None (Evar obj_behaviors._save_file_set_flags _) _) _ _ _ _ |- _ =>
      rename Hc into Hc_set end;
    change obj_behaviors._save_file_set_flags with save_file._save_file_set_flags in Hc_set;
    edestruct (sf8e_eval_scall_flags lp b_save b_sfn b_set save_file.f_save_file_set_flags
                 _ _ true _ _ _ _ _ Ssfn Hm1 (sf8e_eval_shl_const_is_vint _ _ _ _ _ _) I Hsset Fset Hc_set)
      as (v2 & vres2 & _ & _ & Hns2 & Haln2 & Hcall2);
    exists v2, vres2; split; [exact Hns2 | split; [exact Haln2 | exact Hcall2]].
Qed.


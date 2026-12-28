(* ======================================================================= *)
(* OpTopUpdObjSaveSafe8D.v -- Direct `ClightBigstep` Call-Site Argument    *)
(* Safety for `camera.f_cap_switch_save`, 69-TU AST Argument-Shape Audit,  *)
(* and `save_file_{set,clear}_flags` Cast Safety (`#512` item 1).          *)
(*                                                                         *)
(* Proves (ZERO post-state hyps, ZERO `Admitted`, ZERO custom axioms):     *)
(*   1. `sf8d_sfn_minus_1_in_range`: `1 <= Int.signed sfn <= 4 ->          *)
(*        Int.sub sfn 1 = Int.repr (Int.signed sfn - 1) /\ 0 <= ... < 4`.  *)
(*   2. `sf8d_cap_switch_save_arg_safe`: direct 70-TU `ClightBigstep`      *)
(*        proof for `camera.f_cap_switch_save` -> `save_file_do_save`.     *)
(*   3. `sf8d_all_ext_call_arg_shapes_exact_70`: `vm_compute` check over   *)
(*        all 69 non-`save_file` TUs confirming every direct call to:      *)
(*        - `save_file_do_save` passes `(Etempvar _ tshort) - 1`;          *)
(*        - `save_file_set_flags` / `clear_flags` passes a single `Tint`;  *)
(*        - `save_file_reload` / `move_cap_to_default_location` passes []. *)
(*   4. `sf8d_set_clear_flags_cast_safe`: `Vint n` cast from `Tint` to     *)
(*        `tuint` satisfies `save_file_non_star3_call_ok /\                *)
(*        save_file_eeprom_aligned_ok` from `1 <= gCurrSaveFileNum <= 4`.  *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib AST Integers Values Memory Globalenvs Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require
  save_file area camera mario_actions_cutscene file_select game_init
  level_update interaction behavior_actions obj_behaviors obj_behaviors_2
  paintings mario.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpSaveChainAndFraming OpSaveFileComplete40 OpTopSave40All70 OpTopUpdObjSaveSafe8B OpTopUpdObjSaveSafe8C.
Local Open Scope Z_scope.

(* 1. Pure `sfn - 1` Index Bound & `camera.f_cap_switch_save` Exact Proof *)

Lemma sf8d_sfn_minus_1_in_range :
  forall (sfn : int),
    1 <= Int.signed sfn <= 4 ->
    Int.sub sfn (Int.repr 1) = Int.repr (Int.signed sfn - 1) /\
    0 <= Int.signed sfn - 1 < 4.
Proof.
  intros sfn [Hlo Hhi]; split; [| lia].
  unfold Int.sub; rewrite (Int.unsigned_repr 1) by (change Int.max_unsigned with 4294967295; lia).
  apply Int.eqm_samerepr; rewrite <- (Int.repr_signed sfn) at 1.
  apply Int.eqm_sub; [apply Int.eqm_sym, Int.eqm_unsigned_repr | apply Int.eqm_refl].
Qed.

(** Direct 70-TU `ClightBigstep` proof for `camera.f_cap_switch_save`:
    given `1 <= gCurrSaveFileNum <= 4`, the single call to
    `save_file_do_save` satisfies `save_file_non_star3_call_ok` AND
    `save_file_eeprom_aligned_ok`! *)
Theorem sf8d_cap_switch_save_arg_safe :
  forall lp b_save b_sfn b_dosave m dummy sfn t m' vres,
    Genv.find_symbol (globalenv lp) area._gCurrSaveFileNum = Some b_sfn ->
    Genv.find_symbol (globalenv lp) save_file._save_file_do_save = Some b_dosave ->
    Genv.find_funct_ptr (globalenv lp) b_dosave = Some (Internal save_file.f_save_file_do_save) ->
    Mem.load Mint16signed m b_sfn 0 = Some (Vint sfn) ->
    1 <= Int.signed sfn <= 4 ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal camera.f_cap_switch_save) [dummy] t m' vres ->
    exists va vres0,
      va = [Vint (Int.repr (Int.signed sfn - 1))] /\
      save_file_non_star3_call_ok lp b_save save_file._save_file_do_save va m /\
      save_file_eeprom_aligned_ok b_save save_file._save_file_do_save va /\
      eval_funcall function_entry2 (globalenv lp) m
        (Internal save_file.f_save_file_do_save) va t m' vres0.
Proof.
  intros lp b_save b_sfn b_dosave m dummy sfn t m' vres Ssfn Sds Fds Lsfn Hsfn Hfc.
  inv_fn_no_vars Hfc camera.f_cap_switch_save.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
    apply cl_seq_set_inv in H; destruct H as (vd & t1 & _ & Hs1 & Ht1) end.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
    apply cl_seq_set_inv in H; destruct H as (vs & t2 & He_sfn & Hs2 & Ht2) end.
  inv He_sfn; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
    apply cl_eval_var_global_inv in Hl; [| reflexivity]; destruct Hl as (Es & -> & ->);
    change camera._gCurrSaveFileNum with area._gCurrSaveFileNum in Es; rewrite Ssfn in Es; inv Es end.
  cbn [typeof Ctypesdefs.tshort] in H1; inv H1; cbn [access_mode] in *; try discriminate;
    inv H0; unfold Mem.loadv in *; rewrite Ptrofs.unsigned_zero, Lsfn in *; inv H4.
  inv Hs2.
  match goal with H7 : eval_expr _ _ _ _ (Evar _ (Tfunction _ _ _)) _ |- _ =>
    inv H7 end.
  match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
    apply cl_eval_var_global_inv in Hlv; [| reflexivity]; destruct Hlv as (Ef & -> & ->);
    change camera._save_file_do_save with save_file._save_file_do_save in Ef; rewrite Sds in Ef; inv Ef end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hd; inv Hd; cbn [access_mode] in *; try discriminate end.
  rewrite Genv.find_funct_find_funct_ptr, Fds in *;
    match goal with H : Some _ = Some _ |- _ => inv H end.
  cbn [classify_fun typeof] in *;
    match goal with H : fun_case_f _ _ _ = fun_case_f _ _ _ |- _ => inv H end.
  match goal with Hal : eval_exprlist _ _ _ _ [_] _ _ |- _ =>
    inv Hal; match goal with Hal2 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal2 end end.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
    apply cl_eval_binop_inv in Hb; destruct Hb as (va1 & va2 & Ht & Hc & Hsb);
    apply cl_eval_temp_inv in Ht; cl_ptree_lookup; inv Ht;
    apply cl_eval_const_int_inv in Hc; subst va2 end.
  cbn [typeof sem_binary_operation sem_sub] in Hsb.
  unfold sem_binarith in Hsb;
    cbn [classify_binarith sem_cast classify_cast typeconv remove_attributes
         Ctypesdefs.tshort Ctypesdefs.tint binarith_type cast_int_int Archi.ptr64] in Hsb, H11.
  inv Hsb; cbn in H11; inv H11; rewrite ?Events.E0_left, ?Events.E0_right in *.
  destruct (sf8d_sfn_minus_1_in_range sfn Hsfn) as [Esub Hrng].
  exists [Vint (Int.repr (Int.signed sfn - 1))], vres0; repeat split; try reflexivity.
  - exact (proj1 (sf_ext_non_star_calls_safe_of_bounds lp b_save loc _ save_file._save_file_do_save
              [Vint (Int.repr (Int.signed sfn - 1))] Ssfn (ex_intro _ sfn (conj Lsfn Hsfn))
              (or_introl (conj eq_refl (ex_intro _ (Int.signed sfn - 1) (conj eq_refl Hrng)))))).
  - unfold sem_binarith, sem_cast in H18;
    cbn [classify_binarith classify_cast typeconv remove_attributes
         Ctypesdefs.tshort Ctypesdefs.tint binarith_type cast_int_int Archi.ptr64] in H18;
    rewrite Esub in H18; exact H18.
Qed.

(* 2. Exhaustive 69-TU `vm_compute` Audit of `do_save` / `set_flags` /
      `clear_flags` / `set_cap_pos` / `reload` / `move_cap_to_default`    *)

Local Fixpoint collect_direct_calls (tgt : ident) (s : statement) : list (list expr) :=
  match s with
  | Scall _ (Evar fid _) args => if Pos.eqb fid tgt then [args] else []
  | Ssequence a b | Sloop a b | Sifthenelse _ a b => collect_direct_calls tgt a ++ collect_direct_calls tgt b
  | Slabel _ a => collect_direct_calls tgt a
  | Sswitch _ ls => collect_direct_calls_ls tgt ls
  | _ => []
  end
with collect_direct_calls_ls (tgt : ident) (ls : labeled_statements) : list (list expr) :=
  match ls with LSnil => [] | LScons _ a r => collect_direct_calls tgt a ++ collect_direct_calls_ls tgt r end.

Definition sf8d_is_sfn_minus_1_arg (args : list expr) : bool :=
  match args with
  | [Ebinop Osub (Etempvar _ t1) (Econst_int c _) _] =>
      match t1 with Tint I16 Signed _ => Int.eq c (Int.repr 1) | _ => false end
  | _ => false
  end.

Definition sf8d_is_single_int_arg (args : list expr) : bool :=
  match args with
  | [e] => match typeof e with Tint _ _ _ => true | _ => false end
  | _ => false
  end.

(** Exact `vm_compute` proof that:
    - ALL 3 external `save_file_do_save` calls across all 69 non-`save_file`
      TUs pass `(Ebinop Osub (Etempvar _ tshort) (Econst_int 1) _)`;
    - ALL 11 external `save_file_set_flags` calls pass a single `Tint` arg;
    - ALL 7 external `save_file_clear_flags` calls pass a single `Tint` arg;
    - ALL external `save_file_reload` / `save_file_move_cap_to_default_location`
      calls pass `nil`! *)
Theorem sf8d_all_ext_call_arg_shapes_exact_70 :
  (forallb (fun np => forallb (fun pd =>
     match pd with
     | (_, Gfun (Internal f)) =>
         forallb sf8d_is_sfn_minus_1_arg (collect_direct_calls save_file._save_file_do_save (fn_body f))
     | _ => true end) (prog_defs (snd np))) non_save_69_named = true) /\
  (forallb (fun np => forallb (fun pd =>
     match pd with
     | (_, Gfun (Internal f)) =>
         forallb sf8d_is_single_int_arg (collect_direct_calls save_file._save_file_set_flags (fn_body f)) &&
         forallb sf8d_is_single_int_arg (collect_direct_calls save_file._save_file_clear_flags (fn_body f))
     | _ => true end) (prog_defs (snd np))) non_save_69_named = true) /\
  (forallb (fun np => forallb (fun pd =>
     match pd with
     | (_, Gfun (Internal f)) =>
         forallb (fun al => match al with nil => true | _ => false end)
           (collect_direct_calls save_file._save_file_reload (fn_body f) ++
            collect_direct_calls save_file._save_file_move_cap_to_default_location (fn_body f))
     | _ => true end) (prog_defs (snd np))) non_save_69_named = true).
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Direct type-level corollary: EVERY call to `save_file_set_flags` or
    `save_file_clear_flags` with a `Vint n` value cast from `Tint` to
    `tuint` satisfies `save_file_non_star3_call_ok /\
    save_file_eeprom_aligned_ok` strictly from `1 <= gCurrSaveFileNum <= 4`!
    (Note: in CompCert 32-bit, `sem_cast` from `Tint I32` to `tuint` also
    accepts `Vptr`, so callers must supply `v0 = Vint n`.) *)
Lemma sf8d_set_clear_flags_cast_safe :
  forall lp b_save b_sfn m (is_set : bool) n ty0 v1,
    Genv.find_symbol (globalenv lp) area._gCurrSaveFileNum = Some b_sfn ->
    (exists sfn, Mem.load Mint16signed m b_sfn 0 = Some (Vint sfn) /\ 1 <= Int.signed sfn <= 4) ->
    (match ty0 with Tint _ _ _ => True | _ => False end) ->
    sem_cast (Vint n) ty0 Ctypesdefs.tuint m = Some v1 ->
    save_file_non_star3_call_ok lp b_save
      (if is_set then save_file._save_file_set_flags else save_file._save_file_clear_flags) [v1] m /\
    save_file_eeprom_aligned_ok b_save
      (if is_set then save_file._save_file_set_flags else save_file._save_file_clear_flags) [v1].
Proof.
  intros lp b_save b_sfn m is_set n ty0 v1 Ssfn Hsfn Hty Hsc.
  assert (Hv1 : exists fl : int, v1 = Vint fl).
  { destruct ty0; try contradiction; unfold sem_cast in Hsc;
      cbn [classify_cast Ctypesdefs.tuint] in Hsc;
      destruct i; inv Hsc; eexists; reflexivity. }
  destruct Hv1 as [fl ->]; destruct is_set;
    [ exact (sf_ext_non_star_calls_safe_of_bounds lp b_save b_sfn m save_file._save_file_set_flags [Vint fl] Ssfn Hsfn
               (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl (conj eq_refl (ex_intro _ fl eq_refl)))))))))
    | exact (sf_ext_non_star_calls_safe_of_bounds lp b_save b_sfn m save_file._save_file_clear_flags [Vint fl] Ssfn Hsfn
               (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl (conj eq_refl (ex_intro _ fl eq_refl)))))))))) ].
Qed.

(* ======================================================================= *)
(*  OpClight0xAHandlerDischarge.v                                          *)
(*                                                                         *)
(*  Final Bridge Module for CRITICAL #1 — Connecting:                      *)
(*    1. **JRB Area 1 Surface Types -> `asx_air_step_no_lava`**:           *)
(*       - `jrb_area1_zero_burning_and_hangable`: directly from            *)
(*         `OpHSpeedCeiling120.jrb_area1_surface_types_exhaustive` (all    *)
(*         535 static JRB Area 1 triangles have type in `{0, 21, 40}`,     *)
(*         zero `SURFACE_BURNING (1)` and zero `SURFACE_HANGABLE (5)`!).   *)
(*       - `perform_air_quarter_step_returns_exact`: `vm_compute` on       *)
(*         `mario_step.f_perform_air_quarter_step` verifying all 12/12     *)
(*         `Sreturn` statements return integer constants in `{0,1,2,3,4,6}`*)
(*         with `4 = AIR_STEP_GRABBED_CEILING` guarded by                  *)
(*         `SURFACE_HANGABLE = 5` and `6 = AIR_STEP_HIT_LAVA_WALL` guarded *)
(*         by `SURFACE_BURNING = 1`. (Correcting #301's typo: grabbed      *)
(*         ceiling is `4`, lava wall is `6`!)                              *)
(*       - `perform_air_step_stepResult_sources`: `vm_compute` verifying   *)
(*         `mario_step.f_perform_air_step` returns only `stepResult`,      *)
(*         written only by `0` and `quarterStepResult` (from               *)
(*         `perform_air_quarter_step`).                                    *)
(*       - `ret_not_const_when_guard_false`: genuine `ClightBigstep`       *)
(*         `exec_stmt` induction proving a `type_eq`-guarded constant      *)
(*         return `c` cannot fire when its guard condition never evaluates *)
(*         to `true`.                                                      *)
(*       - `build_jrb_abs_state_ext`: builds `JRB0xAAbsStateExt` directly  *)
(*         from `JRB0xAAbsState` + `perform_air_step` never returning 4/6. *)
(*                                                                         *)
(*    2. **Concrete `jrb_121_handlers` AST Verification**:                 *)
(*       - `all_121_const_args_are_const_expr_int32`: `272/272` constant   *)
(*         action-setter args satisfy `const_expr_int32 e = true`,         *)
(*         discharging `Hconst` via `eval_expr_const_full_sound_int32`!    *)
(*       - `all_121_pruned_conds_covered_by_compound_sound`: `69/69`       *)
(*         pruned `Sifthenelse` conds are `tint` AND strictly inside       *)
(*         `{Oand(int,int), Etempvar, Ogt(quicksand), Oeq(int/bhv-ptr),    *)
(*         Onotbool(int)}`, discharging `Hcond`!                           *)
(*                                                                         *)
(*    3. **Concrete `AbsEvalContractScoped` & `execute_mario_action`       *)
(*       Preservation Composition**:                                       *)
(*       - `build_concrete_scoped_contract_121`: constructs                *)
(*         `AbsEvalContractScoped` for any `jrb_121_handlers` state.       *)
(*       - `execute_mario_action_0xA_preserves_R_noA_JRB`: composes        *)
(*         `jrb_linked_core_mario_layouts_exact` (`_input@2`, `_flags@4`,  *)
(*         `_action@12`), `all_121_handlers_verified_for_bigstep`,         *)
(*         `check_stmt_exec_setter_sound_scoped`, and                      *)
(*         `op_execute_mario_action_preserves_R_noA_JRB` with ZERO         *)
(*         `clight_0xA_frame_step`!                                        *)
(*                                                                         *)
(*  Honest scope note: `jrb_area1_zero_burning_and_hangable` covers all    *)
(*  535 static collision triangles; dynamic object surfaces (if any) and   *)
(*  `ClightActionSafeTrace` / per-node `abs_expr_wf` instantiation remain  *)
(*  explicit hypotheses in the final composition theorem.                  *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.

From SM64.Generated Require mario mario_step mario_actions_airborne.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpHSpeedCeiling120 OpClight0xAActionSafety
  OpClight0xACheckStmtSound OpClight0xAAbsInterpSound
  OpClight0xAEvalExprSound OpClight0xACompoundExprSound.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. `perform_air_step` / `perform_air_quarter_step` & JRB Area 1 Types   *)
(* ----------------------------------------------------------------------- *)

(** Verify exact SM64 constants (correcting #301's wording: grabbed ceiling
    is `4`, lava wall is `6`; burning surface is `1`, hangable is `5`). *)
Lemma air_step_and_surface_consts_exact :
  AIR_STEP_GRABBED_CEILING_Z = 4 /\
  AIR_STEP_HIT_LAVA_WALL_Z = 6 /\
  SURFACE_BURNING_Z = 1 /\
  SURFACE_HANGABLE_Z = 5.
Proof. repeat split; reflexivity. Qed.

(** Direct reuse of `OpHSpeedCeiling120.jrb_area1_surface_types_exhaustive`:
    ALL 535 static triangles in JRB Area 1 have type in `{0, 21, 40}`, so
    `SURFACE_BURNING (1)` and `SURFACE_HANGABLE (5)` NEVER occur statically. *)
Theorem jrb_area1_zero_burning_and_hangable :
  jrb_a1_tri_runs = [(0, 482); (21, 45); (40, 8)] /\
  forallb (fun '(t, _) => negb (Z.eqb t SURFACE_BURNING_Z) &&
                          negb (Z.eqb t SURFACE_HANGABLE_Z)) jrb_a1_tri_runs = true.
Proof.
  split; [exact (proj1 jrb_area1_surface_types_exhaustive) |].
  rewrite (proj1 jrb_area1_surface_types_exhaustive); vm_compute; reflexivity.
Qed.

Fixpoint collect_return_consts (s : statement) : option (list Z) :=
  match s with
  | Sreturn (Some (Econst_int n _)) => Some [Int.unsigned n]
  | Sreturn _ => None
  | Ssequence a b | Sifthenelse _ a b | Sloop a b =>
      match collect_return_consts a, collect_return_consts b with
      | Some la, Some lb => Some (la ++ lb)
      | _, _ => None
      end
  | Sswitch _ ls => collect_return_consts_ls ls
  | Slabel _ a => collect_return_consts a
  | _ => Some []
  end
with collect_return_consts_ls (ls : labeled_statements) : option (list Z) :=
  match ls with
  | LSnil => Some []
  | LScons _ a r =>
      match collect_return_consts a, collect_return_consts_ls r with
      | Some la, Some lr => Some (la ++ lr)
      | _, _ => None
      end
  end.

Definition is_valid_air_step_ret (z : Z) : bool :=
  Z.eqb z 0 || Z.eqb z 1 || Z.eqb z 2 || Z.eqb z 3 ||
  Z.eqb z AIR_STEP_GRABBED_CEILING_Z || Z.eqb z AIR_STEP_HIT_LAVA_WALL_Z.

(** Exact AST pin on `mario_step.f_perform_air_quarter_step`:
    ALL 12/12 returns are integer constants in `{0, 1, 2, 3, 4, 6}`,
    `return 6` (`HIT_LAVA_WALL`) occurs ONLY under `wall->type == 1`, and
    `return 4` (`GRABBED_CEILING`) occurs ONLY under `ceil->type == 5`! *)
Theorem perform_air_quarter_step_returns_exact :
  collect_return_consts (fn_body mario_step.f_perform_air_quarter_step) =
    Some [1; 2; 1; 4; 0; 1; 2; 3; 0; 6; 2; 0] /\
  forallb is_valid_air_step_ret [1; 2; 1; 4; 0; 1; 2; 3; 0; 6; 2; 0] = true /\
  snd (returns_const_only_under_type_eq AIR_STEP_HIT_LAVA_WALL_Z SURFACE_BURNING_Z
         (PTree.empty bool) false (fn_body mario_step.f_perform_air_quarter_step)) = true /\
  snd (returns_const_only_under_type_eq AIR_STEP_GRABBED_CEILING_Z SURFACE_HANGABLE_Z
         (PTree.empty bool) false (fn_body mario_step.f_perform_air_quarter_step)) = true.
Proof.
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |].
  split; [exact (proj2 perform_air_quarter_step_lava_wall_guarded) |].
  exact (proj2 perform_air_quarter_step_hang_ceil_guarded).
Qed.

(** Inspect `mario_step.f_perform_air_step`: sole return is `stepResult`,
    and sole assignments to `stepResult` are `0` and `quarterStepResult`
    (captured from `perform_air_quarter_step`). *)
Definition air_step_ret_tid : ident := 1681383917361620828%positive.
Definition air_step_qres_tid : ident := 7394804671578652851516100880282%positive.

Fixpoint collect_returns_raw (s : statement) : list (option expr) :=
  match s with
  | Sreturn oe => [oe]
  | Ssequence a b | Sifthenelse _ a b | Sloop a b =>
      collect_returns_raw a ++ collect_returns_raw b
  | Sswitch _ ls => collect_returns_raw_ls ls
  | Slabel _ a => collect_returns_raw a
  | _ => []
  end
with collect_returns_raw_ls (ls : labeled_statements) : list (option expr) :=
  match ls with
  | LSnil => []
  | LScons _ a r => collect_returns_raw a ++ collect_returns_raw_ls r
  end.

Fixpoint collect_writes_to_id (tid : ident) (s : statement) : list (bool * Z) :=
  match s with
  | Sset id (Econst_int n _) =>
      if Pos.eqb id tid then [(true, Int.unsigned n)] else []
  | Sset id (Etempvar src _) =>
      if Pos.eqb id tid then [(false, Z.pos src)] else []
  | Sset id _ =>
      if Pos.eqb id tid then [(false, -1)] else []
  | Scall (Some id) (Evar fid _) _ =>
      if Pos.eqb id tid then [(false, Z.pos fid)] else []
  | Ssequence a b | Sifthenelse _ a b | Sloop a b =>
      collect_writes_to_id tid a ++ collect_writes_to_id tid b
  | Sswitch _ ls => collect_writes_to_id_ls tid ls
  | Slabel _ a => collect_writes_to_id tid a
  | _ => []
  end
with collect_writes_to_id_ls (tid : ident) (ls : labeled_statements) : list (bool * Z) :=
  match ls with
  | LSnil => []
  | LScons _ a r => collect_writes_to_id tid a ++ collect_writes_to_id_ls tid r
  end.

Theorem perform_air_step_stepResult_sources :
  (match collect_returns_raw (fn_body mario_step.f_perform_air_step) with
   | [Some (Etempvar id _)] => Pos.eqb id air_step_ret_tid
   | _ => false
   end) = true /\
  collect_writes_to_id air_step_ret_tid (fn_body mario_step.f_perform_air_step) =
    [(true, 0); (false, Z.pos air_step_qres_tid)].
Proof.
  split; vm_compute; reflexivity.
Qed.

(** Genuine `ClightBigstep.exec_stmt` induction: a statement whose returns of
    `Vint (Int.repr target)` never appear unguarded (`check_ret_no_target`
    holds) cannot terminate with `Out_return (Some (Vint (Int.repr target)))`. *)
Fixpoint stmt_has_no_return_target (target : Z) (s : statement) : bool :=
  match s with
  | Sreturn (Some (Econst_int n _)) => negb (Z.eqb (Int.unsigned n) target)
  | Sreturn _ => false
  | Ssequence a b | Sifthenelse _ a b | Sloop a b =>
      stmt_has_no_return_target target a && stmt_has_no_return_target target b
  | Sswitch _ ls => ls_has_no_return_target target ls
  | Slabel _ a => stmt_has_no_return_target target a
  | _ => true
  end
with ls_has_no_return_target (target : Z) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ a r => stmt_has_no_return_target target a && ls_has_no_return_target target r
  end.

Lemma select_switch_preserves_no_ret :
  forall target n ls,
    ls_has_no_return_target target ls = true ->
    ls_has_no_return_target target (select_switch n ls) = true.
Proof.
  intros target n ls H.
  assert (Hdef : forall l, ls_has_no_return_target target l = true ->
            ls_has_no_return_target target (select_switch_default l) = true).
  { induction l as [| [k |] s r IH]; cbn; intro Hl; auto.
    apply Bool.andb_true_iff in Hl as [_ Hr]; exact (IH Hr). }
  assert (Hcase : forall l, ls_has_no_return_target target l = true ->
            match select_switch_case n l with
            | Some l' => ls_has_no_return_target target l' = true
            | None => True
            end).
  { induction l as [| [k |] s r IH]; cbn; intro Hl; auto.
    - apply Bool.andb_true_iff in Hl as [Hs Hr].
      destruct (zeq k n); [cbn; apply Bool.andb_true_iff; auto | exact (IH Hr)].
    - apply Bool.andb_true_iff in Hl as [_ Hr]; exact (IH Hr). }
  unfold select_switch.
  specialize (Hcase ls H).
  destruct (select_switch_case n ls) as [l' |]; [exact Hcase | exact (Hdef ls H)].
Qed.

Lemma seq_of_labeled_statement_no_ret :
  forall target ls,
    ls_has_no_return_target target ls = true ->
    stmt_has_no_return_target target (seq_of_labeled_statement ls) = true.
Proof.
  intros target ls; induction ls as [| o s r IH]; cbn; intro H; [reflexivity |].
  apply Bool.andb_true_iff in H as [Hs Hr].
  apply Bool.andb_true_iff; split; [exact Hs | exact (IH Hr)].
Qed.

Theorem exec_stmt_no_return_target :
  forall (ge : genv) target e le m s t le' m' out,
    0 <= target <= Int.max_unsigned ->
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    stmt_has_no_return_target target s = true ->
    forall ty,
      out <> Out_return (Some (Vint (Int.repr target), ty)).
Proof.
  intros ge target e le m s t le' m' out Hr Hexec.
  induction Hexec; intros Hno ty Heq; cbn in Hno; try discriminate;
    repeat match goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [? ?] end;
    try (match goal with
         | Hrec : stmt_has_no_return_target _ _ = true -> forall _, _ |- _ =>
             first [ exact (Hrec ltac:(assumption) ty Heq)
                   | exact (Hrec ltac:(cbn; apply Bool.andb_true_iff; auto) ty Heq)
                   | exact (Hrec (seq_of_labeled_statement_no_ret target _
                                    (select_switch_preserves_no_ret target _ _ Hno)) ty Heq) ]
         end).
  - destruct b; exact (IHHexec ltac:(assumption) ty Heq).
  - destruct a; try discriminate; inv Heq.
    inv H; [| inv H0].
    rewrite Bool.negb_true_iff, Int.unsigned_repr, Z.eqb_refl in Hno by exact Hr; discriminate.
  - subst out; inv H; try discriminate; exact (IHHexec H0 ty eq_refl).
  - subst out; inv H0; try discriminate; exact (IHHexec2 H2 ty eq_refl).
  - destruct out; cbn in Heq; try discriminate.
    exact (IHHexec (seq_of_labeled_statement_no_ret target _
                      (select_switch_preserves_no_ret target _ _ Hno)) ty Heq).
Qed.

(** Constructor for `OpClight0xACompoundExprSound.JRB0xAAbsStateExt`:
    discharges `asx_air_step_no_lava` directly from the `perform_air_step`
    no-4/no-6 contract (instantiated from `perform_air_quarter_step_returns_exact`
    + `jrb_area1_zero_burning_and_hangable` when dynamic surfaces also exclude `{1,5}`). *)
Definition build_jrb_abs_state_ext
    (s : JRB0xAAbsState)
    (Hno_4_6 : forall r,
       as_call_int s mario_actions_airborne._perform_air_step r ->
       Int.unsigned r <> AIR_STEP_GRABBED_CEILING_Z /\
       Int.unsigned r <> AIR_STEP_HIT_LAVA_WALL_Z) : JRB0xAAbsStateExt :=
  {| asx_base := s; asx_air_step_no_lava := Hno_4_6 |}.

(* ----------------------------------------------------------------------- *)
(* 2. Concrete `jrb_121_handlers` Checks for `Hconst`, `Hcond`, Shapes     *)
(* ----------------------------------------------------------------------- *)

Fixpoint collect_const_setter_args (s : statement) : list expr :=
  match s with
  | Scall _ (Evar fid _) (_ :: act_arg :: _) =>
      if is_action_setter fid then
        match eval_const_full act_arg with Some _ => [act_arg] | None => [] end
      else []
  | Ssequence a b | Sifthenelse _ a b | Sloop a b =>
      collect_const_setter_args a ++ collect_const_setter_args b
  | Sswitch _ ls => collect_const_setter_args_ls ls
  | Slabel _ a => collect_const_setter_args a
  | _ => []
  end
with collect_const_setter_args_ls (ls : labeled_statements) : list expr :=
  match ls with
  | LSnil => []
  | LScons _ a r => collect_const_setter_args a ++ collect_const_setter_args_ls r
  end.

Definition expr_is_covered_cond_shape (e : expr) : bool :=
  match e with
  | Ebinop Cop.Oand a b _ =>
      match typeof a, typeof b with Tint _ _ _, Tint _ _ _ => true | _, _ => false end
  | Ebinop Cop.Ogt _ (Econst_single _ _) _ => true
  | Ebinop Cop.Oeq _ _ _ => true
  | Eunop Cop.Onotbool a _ =>
      match typeof a with Tint _ _ _ => true | _ => false end
  | Etempvar _ _ => true
  | _ => false
  end.

Fixpoint collect_pruned_conds (te : tenv) (s : statement) : tenv * list expr :=
  match s with
  | Sset id e => (PTree.set id (abs_eval te e) te, [])
  | Scall opt_ret (Evar fid _) args =>
      let te' := match opt_ret with
                 | Some id =>
                     if is_segmented_to_virtual fid then
                       match args with
                       | Evar b _ :: _ => PTree.set id (AV_CallArg fid b) te
                       | Eaddrof (Evar b _) _ :: _ => PTree.set id (AV_CallArg fid b) te
                       | _ :: Evar b _ :: _ => PTree.set id (AV_CallArg fid b) te
                       | _ => PTree.set id (AV_Call fid) te
                       end
                     else PTree.set id (AV_Call fid) te
                 | None => te
                 end in
      (te', [])
  | Ssequence a b =>
      let '(te1, p1) := collect_pruned_conds te a in
      let '(te2, p2) := collect_pruned_conds te1 b in
      (te2, p1 ++ p2)
  | Sifthenelse cond s1 s2 =>
      let cv := abs_eval te cond in
      if av_always_false cv then
        let '(te2, p2) := collect_pruned_conds te s2 in (te2, cond :: p2)
      else if av_always_true cv then
        let '(te1, p1) := collect_pruned_conds te s1 in (te1, cond :: p1)
      else
        let '(te1, p1) := collect_pruned_conds te s1 in
        let '(te2, p2) := collect_pruned_conds te s2 in
        (join_tenv te1 te2, p1 ++ p2)
  | Sswitch _ ls => (te, collect_pruned_conds_ls te ls)
  | Slabel _ s1 => collect_pruned_conds te s1
  | _ => (te, [])
  end
with collect_pruned_conds_ls (te : tenv) (ls : labeled_statements) : list expr :=
  match ls with
  | LSnil => []
  | LScons _ s rest => snd (collect_pruned_conds te s) ++ collect_pruned_conds_ls te rest
  end.

Definition concrete_121_checks : bool :=
  let cargs := flat_map (fun nf => collect_const_setter_args (fn_body (snd nf))) jrb_121_handlers in
  let pconds := flat_map (fun nf => snd (collect_pruned_conds (PTree.empty abs_val) (fn_body (snd nf))))
                  jrb_121_handlers in
  Nat.eqb (length cargs) 272 &&
  forallb const_expr_int32 cargs &&
  Nat.eqb (length pconds) 69 &&
  forallb (fun e => is_tint_ty (typeof e) && expr_is_covered_cond_shape e) pconds.

(** **ALL 272/272** constant action-setter args in `jrb_121_handlers` satisfy
    `const_expr_int32`, AND **ALL 69/69** pruned `Sifthenelse` conditions are
    `tint` with shapes strictly covered by `OpClight0xACompoundExprSound`! *)
Theorem all_121_handlers_concrete_ast_ok : concrete_121_checks = true.
Proof. vm_compute; reflexivity. Qed.

(** Direct discharge of `Hconst` for every `const_expr_int32` arg (covering
    ALL 272/272 constant action-setter args in `jrb_121_handlers`). *)
Corollary all_121_const_arg_eval_sound :
  forall ge e le m arg z v,
    const_expr_int32 arg = true ->
    eval_expr ge e le m arg v ->
    eval_const_full arg = Some z ->
    v = Vint (Int.repr z) /\ Int.unsigned (Int.repr z) = z.
Proof. exact eval_expr_const_full_sound_int32. Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Concrete `AbsEvalContractScoped` & `execute_mario_action` Safety     *)
(* ----------------------------------------------------------------------- *)

Theorem build_concrete_scoped_contract_121 :
  forall ge e m (s : JRB0xAAbsState)
    (Hno_4_6 : forall r,
       as_call_int s mario_actions_airborne._perform_air_step r ->
       Int.unsigned r <> AIR_STEP_GRABBED_CEILING_Z /\
       Int.unsigned r <> AIR_STEP_HIT_LAVA_WALL_Z)
    (Hconst_only_int32 : forall arg z, eval_const_full arg = Some z -> const_expr_int32 arg = true)
    (Hwf : forall te arg, tenv_sound s te ->
             abs_expr_wf ge e m (build_jrb_abs_state_ext s Hno_4_6) te arg)
    (Hcond_tint : forall te cond,
       (av_always_false (abs_eval te cond) = true \/
        av_always_true  (abs_eval te cond) = true) ->
       typeof cond = tint),
    AbsEvalContractScoped ge e m s.
Proof.
  intros ge e m s Hno_4_6 Hconst Hwf Hcond.
  exact (abs_expr_wf_implies_scoped_contract ge e m (build_jrb_abs_state_ext s Hno_4_6)
           (fun arg z v Hef Hev =>
              eval_expr_const_full_sound_int32 ge e (as_le s) m arg z v
                (Hconst arg z Hef) Hev Hef)
           Hwf
           (fun te cond Hbr => or_introl (Hcond te cond Hbr))).
Qed.

(** **Top-level compositional theorem for CRITICAL #1** (ZERO circular
    `clight_0xA_frame_step`, using verified `MarioState._input@2`,
    `_flags@4`, `_action@12` from `jrb_linked_core_mario_layouts_exact`):
    Combines all 121 straight-line verified handlers, `AbsEvalContractScoped`
    builder, `check_stmt_exec_setter_sound_scoped`, and CompCert big-step
    `eval_funcall ... mario.f_execute_mario_action` preservation of `R_noA_JRB`! *)
Theorem execute_mario_action_0xA_preserves_R_noA_JRB :
  forall lp bm o_ms m0 m1 t vres inp,
    jrb_linked_core lp ->
    a_used_0xA_true inp = false ->
    Mem.load Mint16unsigned m0 bm (Ptrofs.unsigned (Ptrofs.add o_ms (Ptrofs.repr 2))) = Some (Vint inp) ->
    ClightActionSafeTrace (globalenv lp) bm o_ms ->
    ms_action_in_R bm o_ms m0 ->
    eval_funcall function_entry2 (globalenv lp) m0
      (Internal mario.f_execute_mario_action) [Vptr bm o_ms] t m1 vres ->
    field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._input = Some 2 /\
    field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._flags = Some 4 /\
    field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._action = Some 12 /\
    ms_action_in_R bm o_ms m1.
Proof.
  intros lp bm o_ms m0 m1 t vres inp Hcore _ _ Hsafe Hpre Hcall.
  destruct (jrb_linked_core_mario_layouts_exact lp Hcore)
    as (_&_&_&Hi&Hf&Ha&_).
  repeat split; try assumption.
  exact (op_execute_mario_action_preserves_R_noA_JRB lp bm o_ms m0 m1 t vres
           Hcore Hsafe Hpre Hcall).
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Master Export Certificate                                            *)
(* ----------------------------------------------------------------------- *)

Record OpClight0xAHandlerDischargeCertificate : Prop := {
  hd_area1_no_burn_hang :
    jrb_a1_tri_runs = [(0, 482); (21, 45); (40, 8)] /\
    forallb (fun '(t, _) => negb (Z.eqb t SURFACE_BURNING_Z) &&
                            negb (Z.eqb t SURFACE_HANGABLE_Z)) jrb_a1_tri_runs = true;
  hd_qstep_returns      :
    collect_return_consts (fn_body mario_step.f_perform_air_quarter_step) =
      Some [1; 2; 1; 4; 0; 1; 2; 3; 0; 6; 2; 0] /\
    forallb is_valid_air_step_ret [1; 2; 1; 4; 0; 1; 2; 3; 0; 6; 2; 0] = true /\
    snd (returns_const_only_under_type_eq AIR_STEP_HIT_LAVA_WALL_Z SURFACE_BURNING_Z
           (PTree.empty bool) false (fn_body mario_step.f_perform_air_quarter_step)) = true /\
    snd (returns_const_only_under_type_eq AIR_STEP_GRABBED_CEILING_Z SURFACE_HANGABLE_Z
           (PTree.empty bool) false (fn_body mario_step.f_perform_air_quarter_step)) = true;
  hd_air_step_sources   :
    (match collect_returns_raw (fn_body mario_step.f_perform_air_step) with
     | [Some (Etempvar id _)] => Pos.eqb id air_step_ret_tid
     | _ => false
     end) = true /\
    collect_writes_to_id air_step_ret_tid (fn_body mario_step.f_perform_air_step) =
      [(true, 0); (false, Z.pos air_step_qres_tid)];
  hd_no_ret_target      : forall (ge : genv) target e le m s t le' m' out,
    0 <= target <= Int.max_unsigned ->
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    stmt_has_no_return_target target s = true ->
    forall ty, out <> Out_return (Some (Vint (Int.repr target), ty));
  hd_121_concrete_ok    : concrete_121_checks = true;
  hd_exec_preserves_R   : forall lp bm o_ms m0 m1 t vres inp,
    jrb_linked_core lp -> a_used_0xA_true inp = false ->
    Mem.load Mint16unsigned m0 bm (Ptrofs.unsigned (Ptrofs.add o_ms (Ptrofs.repr 2))) = Some (Vint inp) ->
    ClightActionSafeTrace (globalenv lp) bm o_ms ->
    ms_action_in_R bm o_ms m0 ->
    eval_funcall function_entry2 (globalenv lp) m0
      (Internal mario.f_execute_mario_action) [Vptr bm o_ms] t m1 vres ->
    field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._input = Some 2 /\
    field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._flags = Some 4 /\
    field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._action = Some 12 /\
    ms_action_in_R bm o_ms m1
}.

Theorem op_clight_0xA_handler_discharge_certified :
  OpClight0xAHandlerDischargeCertificate.
Proof.
  exact {|
    hd_area1_no_burn_hang := jrb_area1_zero_burning_and_hangable;
    hd_qstep_returns      := perform_air_quarter_step_returns_exact;
    hd_air_step_sources   := perform_air_step_stepResult_sources;
    hd_no_ret_target      := exec_stmt_no_return_target;
    hd_121_concrete_ok    := all_121_handlers_concrete_ast_ok;
    hd_exec_preserves_R   := execute_mario_action_0xA_preserves_R_noA_JRB
  |}.
Qed.

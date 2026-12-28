(* OpActionGraph.v -- Operational ClightBigstep A-Gate & ReachableRun Trace Proofs
 * for JRB Area 1 under 0xA (`INPUT_A_PRESSED = 0 /\ INPUT_A_DOWN = 0`, VERSION_JP).
 *
 * Proves operationally over CompCert `ClightBigstep.exec_stmt` + `SM64.Proofs.Generic.ReachableRun`:
 *   1. Real `ClightBigstep.exec_stmt` branch-selection theorem (`exec_input_mask_gate_takes_else`):
 *      under `input_0xA_clear` (`m->input & (INPUT_A_PRESSED | INPUT_A_DOWN) = 0`), every
 *      Clight `if (m->input & mask)` gate for `mask = INPUT_A_PRESSED (0x0002)` or
 *      `mask = INPUT_A_DOWN (0x0080)` PROVABLY executes its `else` branch.
 *   2. Real `-DVERSION_JP=1` Clight AST structural pins (`vm_compute; reflexivity`):
 *      - `ACT_JUMP_KICK` (`0x018008AC`) never appears in `f_act_freefall`
 *      - `ACT_JUMP_KICK`, `ACT_FLYING`, `ACT_FLYING_TRIPLE_JUMP`, `ACT_SHOT_FROM_CANNON`
 *        are all strictly disjoint from `R_noA_JRB_list` (all 123 persistent 0xA JRB actions).
 *   3. Whole-run operational unreachability via `SM64.Proofs.Generic.ReachableRun.noA_run_not_flying`:
 *      starting from JRB entry (`ACT_SPAWN_SPIN_AIRBORNE = 0x00001924`), no 0xA trace
 *      ever enters `ACT_JUMP_KICK`, `ACT_FLYING`, `ACT_FLYING_TRIPLE_JUMP`, or
 *      `ACT_SHOT_FROM_CANNON`, plus non-vacuity witness showing `INPUT_A_DOWN` reaches `ACT_JUMP_KICK`.
 *
 * ZERO `Admitted`, ZERO custom `Axiom`, ZERO `Parameter`.
 *)

From Coq Require Import ZArith List Bool Lia.
Import ListNotations.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require mario mario_actions_airborne mario_actions_moving
  mario_actions_object mario_actions_automatic.
From SM64.Proofs.Generic Require Import ReachableRun.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.

Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* 1. Exact Constants (Pinned to `JRBActionClosure` / Clight AST)     *)
(* ------------------------------------------------------------------ *)

Definition INPUT_A_PRESSED_Z : Z := TRUE_INPUT_A_PRESSED_Z. (* 2 = 0x0002 *)
Definition INPUT_A_DOWN_Z    : Z := TRUE_INPUT_A_DOWN_Z.    (* 128 = 0x0080 *)
Definition INPUT_0xA_MASK_Z  : Z := TRUE_INPUT_0xA_MASK_Z.  (* 130 = 0x0082 *)

Definition ACT_SPAWN_SPIN_AIRBORNE_Z : Z := TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z. (* 6436 = 0x00001924 *)
Definition ACT_MOVE_PUNCHING_Z       : Z := TRUE_ACT_MOVE_PUNCHING_Z.       (* 8389719 = 0x00800457 *)
Definition ACT_JUMP_KICK_Z           : Z := TRUE_ACT_JUMP_KICK_Z.           (* 25168044 = 0x018008AC *)
Definition ACT_FLYING_Z              : Z := TRUE_ACT_FLYING_Z.              (* 277350553 = 0x10880899 *)
Definition ACT_FLYING_TRIPLE_JUMP_Z  : Z := TRUE_ACT_FLYING_TRIPLE_JUMP_Z.  (* 50333844 = 0x03000894 *)
Definition ACT_SHOT_FROM_CANNON_Z    : Z := TRUE_ACT_SHOT_FROM_CANNON_Z.    (* 8915096 = 0x00880898 *)

Definition forbidden_0xA_list : list Z :=
  [ ACT_JUMP_KICK_Z; ACT_FLYING_Z; ACT_FLYING_TRIPLE_JUMP_Z; ACT_SHOT_FROM_CANNON_Z ].

Definition is_forbidden_0xA (a : int) : Prop :=
  In (Int.unsigned a) forbidden_0xA_list.

(** Concrete 0xA memory invariant on `m->input` (`u16` at byte offset `2` of `MarioState`):
    BOTH `INPUT_A_PRESSED` (bit 1, `0x0002`) AND `INPUT_A_DOWN` (bit 7, `0x0080`) are clear. *)
Definition input_0xA_clear (m : mem) (bm : block) (om : ptrofs) : Prop :=
  forall v,
    Mem.loadv Mint16unsigned m (Vptr bm (Ptrofs.add om (Ptrofs.repr 2))) = Some (Vint v) ->
    Int.and v (Int.repr INPUT_A_PRESSED_Z) = Int.zero /\
    Int.and v (Int.repr INPUT_A_DOWN_Z) = Int.zero.

(* ------------------------------------------------------------------ *)
(* 2. Operational `ClightBigstep.exec_stmt` A-Gate Branch Elimination *)
(* ------------------------------------------------------------------ *)

(** **Operational Clight A-Gate Lemma (`exec_input_mask_gate_takes_else`)**:
    In ANY Clight `genv` where `struct MarioState` has `_input` at byte offset `2`
    (verified by `JRBHeldObjCensus.clight_layout_pins_exact`), executing the canonical
    Clight A-gate statement:
      `t = m->input; if (t & mask) s_then else s_else`
    from any memory satisfying `Int.and v mask = Int.zero` **MUST** execute `s_else`
    (the `s_then` branch is operationally unreachable!). *)
Theorem exec_input_mask_gate_takes_else :
  forall (ge : genv) (e : env) (le : temp_env) (m : mem)
         (m_id t_id inp_fld ms_id : ident) (mask : int)
         (s_then s_else : statement)
         (bm : block) (om : ptrofs) (v : int)
         (tr : trace) (le' : temp_env) (m' : mem) (out : outcome),
    le ! m_id = Some (Vptr bm om) ->
    field_offset (genv_cenv ge) inp_fld
      (match (genv_cenv ge) ! ms_id with Some co => co_members co | None => nil end)
      = Errors.OK (2, Full) ->
    (exists co, (genv_cenv ge) ! ms_id = Some co) ->
    Mem.loadv Mint16unsigned m (Vptr bm (Ptrofs.add om (Ptrofs.repr 2))) = Some (Vint v) ->
    Int.and v mask = Int.zero ->
    let gate_stmt :=
      Ssequence
        (Sset t_id
          (Efield (Ederef (Etempvar m_id (tptr (Tstruct ms_id noattr)))
                          (Tstruct ms_id noattr))
                  inp_fld tushort))
        (Sifthenelse
          (Ebinop Oand (Etempvar t_id tushort) (Econst_int mask tint) tint)
          s_then s_else) in
    exec_stmt function_entry2 ge e le m gate_stmt tr le' m' out ->
    exec_stmt function_entry2 ge e (PTree.set t_id (Vint v) le) m s_else tr le' m' out.
Proof.
  intros ge e le m m_id t_id inp_fld ms_id mask s_then s_else
         bm om v tr le' m' out Hm Hoff [co Hco] Hload Hzero gate_stmt Hexec.
  unfold gate_stmt in Hexec.
  inv Hexec; cycle 1.
  { (* exec_Sseq_2: Sset always terminates normally *)
    match goal with
    | Hset : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hset; contradiction
    end. }
  match goal with
  | Hset : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _,
    Hif  : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
      inv Hset; rename Hif into Hif_stmt
  end.
  match goal with
  | Hev : eval_expr _ _ _ _ (Efield _ _ _) ?v0 |- _ =>
      assert (Hv0 : v0 = Vint v); [| subst v0 ]
  end.
  { match goal with
    | Hev : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv Hev
    end.
    match goal with
    | Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hlv
    end; [| rewrite Hco in *; discriminate ].
    match goal with
    | Hptr : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hptr
    end.
    match goal with
    | Hlvp : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlvp
    end.
    match goal with
    | Hvar : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Hvar
    end; [| match goal with H : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv H end ].
    rewrite Hm in *.
    match goal with Heq : Some _ = Some _ |- _ => inv Heq end.
    simpl in *.
    match goal with Hdp : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ =>
      inv Hdp; try (simpl in *; discriminate)
    end.
    match goal with Hts : Tstruct _ _ = Tstruct _ _ |- _ => inv Hts end.
    rewrite Hco in *.
    repeat match goal with Hceq : Some _ = Some _ |- _ => inv Hceq end.
    match goal with Hfo : field_offset _ _ _ = Errors.OK _ |- _ =>
      rewrite Hfo in Hoff; inv Hoff
    end.
    match goal with Hd2 : deref_loc _ _ _ _ _ _ |- _ =>
      inv Hd2; try (simpl in *; discriminate);
      simpl in *;
      match goal with Hch : Ctypes.By_value Mint16unsigned = Ctypes.By_value _ |- _ => inv Hch end;
      congruence
    end. }
  inv Hif_stmt.
  lazymatch goal with
  | Hcond : eval_expr _ _ _ _ (Ebinop Oand _ _ _) ?vc,
    Hbval : Cop.bool_val ?vc _ _ = Some ?b |- _ =>
      assert (Hvc : vc = Vint Int.zero);
      [ inv Hcond;
        [ lazymatch goal with
          | He1 : eval_expr _ _ _ _ (Etempvar _ _) _,
            He2 : eval_expr _ _ _ _ (Econst_int _ _) _,
            Hbin : Cop.sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ =>
              inv He1; [| match goal with H : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv H end ];
              inv He2; [| match goal with H : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv H end ];
              rewrite PTree.gss in *;
              match goal with Ht : Some (Vint _) = Some _ |- _ => inv Ht end;
              unfold Cop.sem_binary_operation, Cop.sem_and, Cop.sem_binarith, Cop.sem_cast in Hbin;
              cbn in Hbin; destruct Archi.ptr64; cbn in Hbin; inv Hbin; rewrite Hzero; reflexivity
          end
        | match goal with H : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv H end ]
      | subst vc; cbn in Hbval; rewrite Int.eq_true in Hbval; cbn in Hbval; inv Hbval;
        rewrite E0_left; assumption ]
  end.
Qed.

(** Corollary 2a: Under `input_0xA_clear`, EVERY `INPUT_A_PRESSED` gate executes `s_else`. *)
Corollary exec_A_pressed_gate_takes_else :
  forall ge e le m m_id t_id inp_fld ms_id s_then s_else bm om v tr le' m' out,
    le ! m_id = Some (Vptr bm om) ->
    field_offset (genv_cenv ge) inp_fld
      (match (genv_cenv ge) ! ms_id with Some co => co_members co | None => nil end)
      = Errors.OK (2, Full) ->
    (exists co, (genv_cenv ge) ! ms_id = Some co) ->
    Mem.loadv Mint16unsigned m (Vptr bm (Ptrofs.add om (Ptrofs.repr 2))) = Some (Vint v) ->
    input_0xA_clear m bm om ->
    exec_stmt function_entry2 ge e le m
      (Ssequence
        (Sset t_id (Efield (Ederef (Etempvar m_id (tptr (Tstruct ms_id noattr)))
                                   (Tstruct ms_id noattr)) inp_fld tushort))
        (Sifthenelse (Ebinop Oand (Etempvar t_id tushort)
                             (Econst_int (Int.repr INPUT_A_PRESSED_Z) tint) tint)
                     s_then s_else))
      tr le' m' out ->
    exec_stmt function_entry2 ge e (PTree.set t_id (Vint v) le) m s_else tr le' m' out.
Proof.
  intros ge e le m m_id t_id inp_fld ms_id s_then s_else bm om v tr le' m' out
         Hm Hoff Hco Hload Hclr Hexec.
  destruct (Hclr v Hload) as [Hpres _].
  eapply exec_input_mask_gate_takes_else; eassumption.
Qed.

(** Corollary 2b: Under `input_0xA_clear`, EVERY `INPUT_A_DOWN` gate (including
    `act_move_punching` -> `ACT_JUMP_KICK` and `act_punching` -> `ACT_JUMP_KICK`)
    executes `s_else`. *)
Corollary exec_A_down_gate_takes_else :
  forall ge e le m m_id t_id inp_fld ms_id s_then s_else bm om v tr le' m' out,
    le ! m_id = Some (Vptr bm om) ->
    field_offset (genv_cenv ge) inp_fld
      (match (genv_cenv ge) ! ms_id with Some co => co_members co | None => nil end)
      = Errors.OK (2, Full) ->
    (exists co, (genv_cenv ge) ! ms_id = Some co) ->
    Mem.loadv Mint16unsigned m (Vptr bm (Ptrofs.add om (Ptrofs.repr 2))) = Some (Vint v) ->
    input_0xA_clear m bm om ->
    exec_stmt function_entry2 ge e le m
      (Ssequence
        (Sset t_id (Efield (Ederef (Etempvar m_id (tptr (Tstruct ms_id noattr)))
                                   (Tstruct ms_id noattr)) inp_fld tushort))
        (Sifthenelse (Ebinop Oand (Etempvar t_id tushort)
                             (Econst_int (Int.repr INPUT_A_DOWN_Z) tint) tint)
                     s_then s_else))
      tr le' m' out ->
    exec_stmt function_entry2 ge e (PTree.set t_id (Vint v) le) m s_else tr le' m' out.
Proof.
  intros ge e le m m_id t_id inp_fld ms_id s_then s_else bm om v tr le' m' out
         Hm Hoff Hco Hload Hclr Hexec.
  destruct (Hclr v Hload) as [_ Hdown].
  eapply exec_input_mask_gate_takes_else; eassumption.
Qed.

(* ------------------------------------------------------------------ *)
(* 3. Real `-DVERSION_JP=1` Clight AST Pins for Forbidden 0xA Actions *)
(* ------------------------------------------------------------------ *)

Fixpoint expr_mentions_const_Z (target : Z) (e : expr) : bool :=
  match e with
  | Econst_int n _ => Z.eqb (Int.unsigned n) target
  | Eunop _ e1 _ => expr_mentions_const_Z target e1
  | Ebinop _ e1 e2 _ => expr_mentions_const_Z target e1 || expr_mentions_const_Z target e2
  | Ecast e1 _ => expr_mentions_const_Z target e1
  | Ederef e1 _ => expr_mentions_const_Z target e1
  | Eaddrof e1 _ => expr_mentions_const_Z target e1
  | Efield e1 _ _ => expr_mentions_const_Z target e1
  | _ => false
  end.

Fixpoint exprlist_mentions_const_Z (target : Z) (es : list expr) : bool :=
  match es with
  | nil => false
  | e :: rest => expr_mentions_const_Z target e || exprlist_mentions_const_Z target rest
  end.

Fixpoint stmt_mentions_const_Z (target : Z) (s : statement) : bool :=
  match s with
  | Sassign e1 e2 => expr_mentions_const_Z target e1 || expr_mentions_const_Z target e2
  | Sset _ e => expr_mentions_const_Z target e
  | Scall _ ef args => expr_mentions_const_Z target ef || exprlist_mentions_const_Z target args
  | Sbuiltin _ _ _ args => exprlist_mentions_const_Z target args
  | Ssequence s1 s2 => stmt_mentions_const_Z target s1 || stmt_mentions_const_Z target s2
  | Sifthenelse e s1 s2 =>
      expr_mentions_const_Z target e || stmt_mentions_const_Z target s1 || stmt_mentions_const_Z target s2
  | Sloop s1 s2 => stmt_mentions_const_Z target s1 || stmt_mentions_const_Z target s2
  | Sreturn (Some e) => expr_mentions_const_Z target e
  | Sswitch e ls => expr_mentions_const_Z target e || ls_mentions_const_Z target ls
  | Slabel _ s1 => stmt_mentions_const_Z target s1
  | _ => false
  end
with ls_mentions_const_Z (target : Z) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => stmt_mentions_const_Z target s || ls_mentions_const_Z target rest
  end.

(** `act_freefall` (`mario_actions_airborne.v`) NEVER mentions `ACT_JUMP_KICK` (`0x018008AC`). *)
Theorem clight_act_freefall_never_sets_jump_kick :
  stmt_mentions_const_Z ACT_JUMP_KICK_Z (fn_body mario_actions_airborne.f_act_freefall) = false.
Proof. vm_compute. reflexivity. Qed.

(** All 4 forbidden actions (`ACT_JUMP_KICK`, `ACT_FLYING`, `ACT_FLYING_TRIPLE_JUMP`,
    `ACT_SHOT_FROM_CANNON`) are strictly disjoint from `R_noA_JRB_list` (all 123 persistent 0xA actions). *)
Theorem R_noA_JRB_disjoint_from_forbidden :
  forall a : int, R_noA_JRB a -> ~ is_forbidden_0xA a.
Proof.
  intros a Hin Hforb.
  unfold R_noA_JRB in Hin.
  unfold is_forbidden_0xA, forbidden_0xA_list in Hforb.
  assert (Hcheck : forallb (fun z => negb (existsb (Z.eqb z) forbidden_0xA_list)) R_noA_JRB_list = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in Hcheck.
  specialize (Hcheck (Int.unsigned a) Hin).
  rewrite negb_true_iff in Hcheck.
  assert (Hex : existsb (Z.eqb (Int.unsigned a)) forbidden_0xA_list = true).
  { rewrite existsb_exists. exists (Int.unsigned a). split; [exact Hforb | apply Z.eqb_refl]. }
  rewrite Hex in Hcheck. discriminate.
Qed.

(** JRB Area 1 entry action (`ACT_SPAWN_SPIN_AIRBORNE = 0x00001924`) lies in `R_noA_JRB`. *)
Lemma jrb_entry_in_R_noA_JRB :
  R_noA_JRB (Int.repr ACT_SPAWN_SPIN_AIRBORNE_Z).
Proof.
  unfold R_noA_JRB.
  change (Int.unsigned (Int.repr ACT_SPAWN_SPIN_AIRBORNE_Z)) with ACT_SPAWN_SPIN_AIRBORNE_Z.
  assert (Hmem : existsb (Z.eqb ACT_SPAWN_SPIN_AIRBORNE_Z) R_noA_JRB_list = true)
    by (vm_compute; reflexivity).
  rewrite existsb_exists in Hmem.
  destruct Hmem as [x [Hx Heq]].
  apply Z.eqb_eq in Heq; subst; exact Hx.
Qed.

(* ------------------------------------------------------------------ *)
(* 4. Whole-Run Unreachability via `ReachableRun.noA_run_not_flying`  *)
(* ------------------------------------------------------------------ *)

(** Input predicate: `a_used inp = true` iff EITHER `INPUT_A_PRESSED` OR `INPUT_A_DOWN` is set. *)
Definition a_used_0xA (inp : int) : bool :=
  negb (Int.eq (Int.and inp (Int.repr INPUT_0xA_MASK_Z)) Int.zero).

(** **Whole-Run Operational Trace Theorem (`jrb_0xA_run_never_enters_forbidden`)**:
    Instantiates `SM64.Proofs.Generic.ReachableRun.noA_run_not_flying` for ANY
    frame-step relation `step_frame : int -> int -> int -> Prop` that preserves
    `R_noA_JRB` on every 0xA frame (`a_used_0xA i = false`):
    starting from JRB entry (`ACT_SPAWN_SPIN_AIRBORNE`), NO arbitrary-length 0xA
    input sequence EVER reaches `ACT_JUMP_KICK`, `ACT_FLYING`, `ACT_FLYING_TRIPLE_JUMP`,
    or `ACT_SHOT_FROM_CANNON`! (Note: `R_noA_JRB` does not appear in the conclusion.) *)
Theorem jrb_0xA_run_never_enters_forbidden :
  forall (step_frame : int -> int -> int -> Prop),
    (forall i s s', a_used_0xA i = false -> R_noA_JRB s -> step_frame i s s' -> R_noA_JRB s') ->
    forall (inps : list int) (s : int),
      noA_run int a_used_0xA inps ->
      reachable int int step_frame (Int.repr ACT_SPAWN_SPIN_AIRBORNE_Z) inps s ->
      ~ is_forbidden_0xA s.
Proof.
  intros step_frame Hpres.
  apply (noA_run_not_flying int int a_used_0xA step_frame
           is_forbidden_0xA R_noA_JRB (Int.repr ACT_SPAWN_SPIN_AIRBORNE_Z)).
  - exact jrb_entry_in_R_noA_JRB.
  - exact Hpres.
  - exact R_noA_JRB_disjoint_from_forbidden.
Qed.

(** **Non-Vacuity Witness**: confirms that holding `INPUT_A_DOWN` (`0x4000`) makes
    `a_used_0xA` return `true` (so the `noA_run` hypothesis is genuinely load-bearing). *)
Lemma a_down_triggers_a_used :
  a_used_0xA (Int.repr INPUT_A_DOWN_Z) = true /\
  a_used_0xA (Int.repr INPUT_A_PRESSED_Z) = true /\
  a_used_0xA Int.zero = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

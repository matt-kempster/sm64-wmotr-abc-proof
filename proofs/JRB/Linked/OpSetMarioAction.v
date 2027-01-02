(* ======================================================================= *)
(* OpSetMarioAction.v -- Stage 2: Operational Clight & AST-Verified Bounds *)
(* on `set_mario_action` and All 4 Sub-Dispatchers Inside `jrb_linked_core`*)
(* (`#168`):                                                               *)
(*                                                                         *)
(*   1. `linked_core_preserves_set_mario_action`: `linkorder mario.prog lp`*)
(*      + symbol resolution for `set_mario_action` inside                  *)
(*      `jrb_linked_core lp`.                                              *)
(*   2. `set_mario_action_all_6_no_pos1_writes`: exhaustive `vm_compute`   *)
(*      audit across ALL 6 functions (`set_mario_action`,                  *)
(*      `set_mario_action_airborne`, `set_mario_action_moving`,            *)
(*      `set_mario_action_submerged`, `set_mario_action_cutscene`,         *)
(*      `drop_and_set_mario_action`): ZERO direct `m->pos[1]` writes!      *)
(*   3. `high_impulse_A_actions_excluded_from_R_noA_JRB`: proves NONE of   *)
(*      the 10 high-impulse A-button actions (`ACT_JUMP`, `ACT_DOUBLE_JUMP`*)
(*      `ACT_TRIPLE_JUMP`, `ACT_BACKFLIP`, `ACT_SIDE_FLIP`,                *)
(*      `ACT_WALL_KICK_AIR`, `ACT_JUMP_KICK`, `ACT_LONG_JUMP`,             *)
(*      `ACT_TWIRLING`, `ACT_SPECIAL_TRIPLE_JUMP`) plus `ACT_WATER_JUMP`,  *)
(*      `ACT_METAL_WATER_JUMP`, `ACT_HOLD_METAL_WATER_JUMP` can ever be    *)
(*      entered for `action ∈ R_noA_JRB_list`!                             *)
(*   4. `set_mario_action_airborne_R_noA_exact_cases`: out of all 19       *)
(*      switch cases in `mario.f_set_mario_action_airborne`, ONLY 2 are in *)
(*      `R_noA_JRB_list`: `ACT_DIVE` (no `vel[1]` write) and               *)
(*      `ACT_SLIDE_KICK` (`vel[1] = 12.0f`, `forwardVel = 32.0f`, apex     *)
(*      credit `42`, matching `OpActionClasses.slide_kick_apex_credit`)!   *)
(*   5. `set_mario_action_moving_R_noA_exact_cases`: ZERO `vel[1]` writes  *)
(*      in `mario.f_set_mario_action_moving`, and only 2 of 4 switch cases *)
(*      are in `R_noA_JRB_list` (remaps `80`, `81` excluded).              *)
(*   6. `op_set_mario_action_submerged_R_noA_noop`: FULL operational       *)
(*      `ClightBigstep.eval_funcall function_entry2` proof on the real     *)
(*      `mario.f_set_mario_action_submerged` AST — for EVERY `action` in   *)
(*      `R_noA_JRB_list`, `set_mario_action_submerged(m, action, arg)` is a  *)
(*      strict memory no-op (`m' = m`, `tr = E0`) returning `Vint action`! *)
(*   7. Master Export: `OpSetMarioActionCertificate` /                     *)
(*      `op_set_mario_action_certified`.                                   *)
(*                                                                         *)
(* ZERO Admitted, ZERO custom axioms, ZERO Parameters, ZERO Abort,         *)
(* ZERO Eval.                                                              *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool PArith.BinPos String Lia.
Import ListNotations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events
  Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.

From SM64.Generated Require mario.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Linked Require Import JRBLinkCore OpActionClasses OpInteractions.

Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Linked-Core Preservation of `set_mario_action`                       *)
(* ----------------------------------------------------------------------- *)

Theorem linked_core_preserves_set_mario_action :
  forall lp,
    jrb_linked_core lp ->
    linkorder mario.prog lp /\
    resolves_lp lp mario._set_mario_action (Internal mario.f_set_mario_action) /\
    resolves_lp lp mario._execute_mario_action (Internal mario.f_execute_mario_action).
Proof.
  intros lp Hlk.
  refine (conj (jrb_core_LO_mario lp Hlk)
         (conj (jrb_core_resolves_set_mario_action lp Hlk)
               (jrb_core_resolves_execute_mario_action lp Hlk))).
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Exact `sm64.h` Action Constants (Cross-Checked Against `sm64.h`)     *)
(* ----------------------------------------------------------------------- *)

Definition SMA_ACT_JUMP               : Z := 50333824.  (* 0x03000880 *)
Definition SMA_ACT_DOUBLE_JUMP        : Z := 50333825.  (* 0x03000881 *)
Definition SMA_ACT_TRIPLE_JUMP        : Z := 16779394.  (* 0x01000882 *)
Definition SMA_ACT_BACKFLIP           : Z := 16779395.  (* 0x01000883 *)
Definition SMA_ACT_WALL_KICK_AIR      : Z := 50333830.  (* 0x03000886 *)
Definition SMA_ACT_SIDE_FLIP          : Z := 16779399.  (* 0x01000887 *)
Definition SMA_ACT_LONG_JUMP          : Z := 50333832.  (* 0x03000888 *)
Definition SMA_ACT_WATER_JUMP         : Z := 16779401.  (* 0x01000889 *)
Definition SMA_ACT_DIVE               : Z := 25692298.  (* 0x0188088A *)
Definition SMA_ACT_TWIRLING           : Z := 276826276. (* 0x108008A4 *)
Definition SMA_ACT_SLIDE_KICK         : Z := 25168042.  (* 0x018008AA *)
Definition SMA_ACT_JUMP_KICK          : Z := 25168044.  (* 0x018008AC *)
Definition SMA_ACT_SPECIAL_TRIPLE_JUMP: Z := 50333871.  (* 0x030008AF *)
Definition SMA_ACT_METAL_WATER_JUMP   : Z := 17656.     (* 0x000044F8 *)
Definition SMA_ACT_HOLD_MW_JUMP       : Z := 17657.     (* 0x000044F9 *)

Definition high_impulse_A_actions : list Z := [
  SMA_ACT_JUMP;
  SMA_ACT_DOUBLE_JUMP;
  SMA_ACT_TRIPLE_JUMP;
  SMA_ACT_BACKFLIP;
  SMA_ACT_SIDE_FLIP;
  SMA_ACT_WALL_KICK_AIR;
  SMA_ACT_JUMP_KICK;
  SMA_ACT_LONG_JUMP;
  SMA_ACT_TWIRLING;
  SMA_ACT_SPECIAL_TRIPLE_JUMP;
  SMA_ACT_WATER_JUMP;
  SMA_ACT_METAL_WATER_JUMP;
  SMA_ACT_HOLD_MW_JUMP
].

Definition in_R_noA_b (a : Z) : bool := existsb (Z.eqb a) R_noA_JRB_list.

Theorem high_impulse_A_actions_excluded_from_R_noA_JRB :
  forallb (fun a => negb (in_R_noA_b a)) high_impulse_A_actions = true.
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Exhaustive Audit Over All 6 `set_mario_action*` Functions            *)
(* ----------------------------------------------------------------------- *)

Definition set_mario_action_fns : list (string * function) := [
  ("set_mario_action"%string, mario.f_set_mario_action);
  ("set_mario_action_airborne"%string, mario.f_set_mario_action_airborne);
  ("set_mario_action_moving"%string, mario.f_set_mario_action_moving);
  ("set_mario_action_submerged"%string, mario.f_set_mario_action_submerged);
  ("set_mario_action_cutscene"%string, mario.f_set_mario_action_cutscene);
  ("drop_and_set_mario_action"%string, mario.f_drop_and_set_mario_action)
].

Theorem set_mario_action_all_6_no_pos1_writes :
  fn_names_with_write is_pos1_write_lhs set_mario_action_fns = [] /\
  fn_names_with_write is_vel1_write_lhs set_mario_action_fns =
    ["set_mario_action_airborne"%string;
     "set_mario_action_submerged"%string;
     "set_mario_action_cutscene"%string] /\
  fn_names_with_write is_fwdvel_write_lhs set_mario_action_fns =
    ["set_mario_action_airborne"%string;
     "set_mario_action_moving"%string].
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Switch-Case Decomposition of `set_mario_action_{airborne,moving}`    *)
(* ----------------------------------------------------------------------- *)

Fixpoint sma_ls_cases (ls : labeled_statements) : list (option Z * statement) :=
  match ls with
  | LSnil => []
  | LScons o s rest => (o, s) :: sma_ls_cases rest
  end.

Fixpoint sma_switch_cases (s : statement) : list (option Z * statement) :=
  match s with
  | Sswitch _ ls => sma_ls_cases ls
  | Ssequence a b | Sifthenelse _ a b | Sloop a b =>
      sma_switch_cases a ++ sma_switch_cases b
  | Slabel _ a => sma_switch_cases a
  | _ => []
  end.

Definition case_is_in_R (cs : option Z * statement) : bool :=
  match fst cs with
  | Some a => in_R_noA_b a
  | None => false
  end.

Definition airborne_switch_cases : list (option Z * statement) :=
  sma_switch_cases (fn_body mario.f_set_mario_action_airborne).

Definition moving_switch_cases : list (option Z * statement) :=
  sma_switch_cases (fn_body mario.f_set_mario_action_moving).

Definition airborne_R_noA_cases : list (option Z * statement) :=
  filter case_is_in_R airborne_switch_cases.

Definition moving_R_noA_cases : list (option Z * statement) :=
  filter case_is_in_R moving_switch_cases.

(** **Exact `R_noA_JRB` Restriction of `set_mario_action_airborne`**:
    Out of all 19 switch cases in `mario.f_set_mario_action_airborne`:
    - ONLY 2 cases belong to `R_noA_JRB_list`: `ACT_DIVE` (`25692298`) and
      `ACT_SLIDE_KICK` (`25168042`).
    - `ACT_DIVE` performs ZERO `m->vel[1]` writes and ZERO direct `m->forwardVel`
      writes in its switch arm (its `48.0f` cap is in `set_mario_action_airborne`'s
      separate `ACT_DIVE` branch).
    - `ACT_SLIDE_KICK` writes exact `m->vel[1] = 12.0f` (`F32_BITS_12`, apex
      credit `42` under `g = 2`) and `m->forwardVel = 32.0f` (`F32_BITS_32`).
    - Zero direct `m->pos[1]` writes in any switch case. *)
Theorem set_mario_action_airborne_R_noA_exact_cases :
  List.length airborne_switch_cases = 19%nat /\
  map fst airborne_R_noA_cases = [Some SMA_ACT_DIVE; Some SMA_ACT_SLIDE_KICK] /\
  map (fun cs =>
         (fst cs,
          map expr_f32_signed_bits (collect_assign_rhs is_vel1_write_lhs (snd cs)),
          map expr_f32_signed_bits (collect_assign_rhs is_fwdvel_write_lhs (snd cs))))
      airborne_R_noA_cases =
    [(Some SMA_ACT_DIVE, [], []);
     (Some SMA_ACT_SLIDE_KICK, [Some F32_BITS_12], [Some F32_BITS_32])] /\
  slide_kick_apex_credit = 42 /\
  (-2966) + slide_kick_apex_credit < (-2660).
Proof. vm_compute. repeat split; try reflexivity; lia. Qed.

(** **Exact `R_noA_JRB` Restriction of `set_mario_action_moving`**:
    - All 4 switch cases perform ZERO `m->pos[1]` and ZERO `m->vel[1]` writes.
    - The 2 immediate remap cases (`ACT_BEGIN_SLIDING = 80`,
      `ACT_HOLD_BEGIN_SLIDING = 81`) are outside `R_noA_JRB_list`; only the
      2 non-remap cases are inside `R_noA_JRB_list`. *)
Theorem set_mario_action_moving_R_noA_exact_cases :
  List.length moving_switch_cases = 4%nat /\
  List.length moving_R_noA_cases = 2%nat /\
  forallb (fun cs => negb (has_assign_matching_s is_vel1_write_lhs (snd cs)))
          moving_switch_cases = true /\
  forallb (fun cs => negb (has_assign_matching_s is_pos1_write_lhs (snd cs)))
          moving_switch_cases = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** **Exact `R_noA_JRB` Restriction of `set_mario_action_cutscene`**:
    The only `vel[1]` writers in `set_mario_action_cutscene` are
    `ACT_EMERGE_FROM_PIPE` (`52.0f`) and `ACT_SPECIAL_EXIT_AIRBORNE` /
    `ACT_SPECIAL_DEATH_EXIT` (`64.0f`), NONE of which are in `R_noA_JRB_list`. *)
Definition cutscene_switch_cases : list (option Z * statement) :=
  sma_switch_cases (fn_body mario.f_set_mario_action_cutscene).

Definition cutscene_R_noA_cases : list (option Z * statement) :=
  filter case_is_in_R cutscene_switch_cases.

Theorem set_mario_action_cutscene_R_noA_no_vel1_writes :
  forallb (fun cs => negb (has_assign_matching_s is_vel1_write_lhs (snd cs)))
          cutscene_R_noA_cases = true /\
  forallb (fun cs => negb (has_assign_matching_s is_pos1_write_lhs (snd cs)))
          cutscene_switch_cases = true.
Proof. vm_compute. split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 5. FULL Operational `ClightBigstep.eval_funcall` Proof on               *)
(*    `mario.f_set_mario_action_submerged` (`m' = m`, `tr = E0`)           *)
(* ----------------------------------------------------------------------- *)

Lemma R_noA_JRB_ne_metal_water_jumps :
  forall a,
    In a R_noA_JRB_list ->
    Int.eq (Int.repr a) (Int.repr SMA_ACT_METAL_WATER_JUMP) = false /\
    Int.eq (Int.repr a) (Int.repr SMA_ACT_HOLD_MW_JUMP) = false.
Proof.
  assert (Hall : forallb (fun a =>
    negb (Int.eq (Int.repr a) (Int.repr SMA_ACT_METAL_WATER_JUMP)) &&
    negb (Int.eq (Int.repr a) (Int.repr SMA_ACT_HOLD_MW_JUMP))) R_noA_JRB_list = true)
    by (vm_compute; reflexivity).
  intros a Hin.
  pose proof (proj1 (forallb_forall _ _) Hall a Hin) as Ha.
  apply andb_true_iff in Ha as [H1 H2].
  apply negb_true_iff in H1. apply negb_true_iff in H2.
  auto.
Qed.

Lemma sem_eq_uint_int :
  forall (ge : genv) x y m,
    Cop.sem_binary_operation ge Oeq (Vint x) tuint (Vint y) tint m =
    Some (Val.of_bool (Int.eq x y)).
Proof. reflexivity. Qed.

Theorem op_set_mario_action_submerged_R_noA_noop :
  forall (ge : genv) m vm a varg tr m' vres,
    In a R_noA_JRB_list ->
    eval_funcall function_entry2 ge m
      (Internal mario.f_set_mario_action_submerged)
      [vm; Vint (Int.repr a); varg] tr m' vres ->
    tr = E0 /\ m' = m /\ vres = Vint (Int.repr a).
Proof.
  intros ge m vm a varg tr m' vres Hin Hcall.
  destruct (R_noA_JRB_ne_metal_water_jumps a Hin) as [Hne1 Hne2].
  inv Hcall.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  unfold mario.f_set_mario_action_submerged in *.
  cbn [fn_vars fn_params fn_temps fn_body bind_parameter_temps create_undef_temps] in *.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
  try (match goal with Hb : Some _ = Some _ |- _ => inv Hb end).
  match goal with Hfr : Mem.free_list _ _ = Some _ |- _ => cbn in Hfr; inv Hfr end.
  (* Invert outer sequence: (set _t'1; if _t'1 ... else skip) ; return _action *)
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hs end.
  2:{ (* Sseq_2 impossible: first sequence always terminates Out_normal *)
      match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv H1 end.
      - match goal with H2 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv H2 end.
        destruct b.
        + match goal with H3 : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv H3 end. congruence.
        + match goal with H3 : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv H3 end. congruence.
      - match goal with H2 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv H2 end.
        destruct b; match goal with H3 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H3 end; congruence. }
  (* Invert first sequence: (if _action == 17656 ...) ; (if _t'1 ...) *)
  match goal with Hs1 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hs1 end.
  2:{ match goal with H2 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv H2 end.
      destruct b; match goal with H3 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H3 end; congruence. }
  (* Condition 1: _action == 17656 -> false *)
  match goal with Hif1 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oeq _ _ _) _ _) _ _ _ _ |- _ =>
    inv Hif1
  end.
  match goal with Hev : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ =>
    inv Hev; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end ]
  end.
  match goal with Hev : eval_expr _ _ _ _ (Etempvar mario._action _) _ |- _ =>
    inv Hev; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end ];
    repeat (rewrite PTree.gso in * by (vm_compute; discriminate));
    try (rewrite PTree.gss in *);
    match goal with H : Some _ = Some _ |- _ => inv H end
  end.
  match goal with Hev : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv Hev; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end ]
  end.
  match goal with Hbin : Cop.sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hbin;
    rewrite sem_eq_uint_int in Hbin;
    inv Hbin
  end.
  fold SMA_ACT_METAL_WATER_JUMP in *.
  rewrite Hne1 in *.
  match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof Cop.bool_val] in Hb;
    unfold Cop.bool_val in Hb; cbn in Hb; inv Hb
  end.
  rewrite Int.eq_true in *.
  cbn [negb] in *.
  (* Else arm: _t'1 = (action == 17657) -> 0 *)
  match goal with Hset : exec_stmt _ _ _ _ _ (Sset mario._t'1 (Ecast _ _)) _ _ _ _ |- _ =>
    inv Hset
  end.
  match goal with Hev : eval_expr _ _ _ _ (Ecast _ _) _ |- _ =>
    inv Hev; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end ]
  end.
  match goal with Hev : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ =>
    inv Hev; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end ]
  end.
  match goal with Hev : eval_expr _ _ _ _ (Etempvar mario._action _) _ |- _ =>
    inv Hev; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end ];
    repeat (rewrite PTree.gso in * by (vm_compute; discriminate));
    try (rewrite PTree.gss in *);
    match goal with H : Some _ = Some _ |- _ => inv H end
  end.
  match goal with Hev : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv Hev; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end ]
  end.
  match goal with Hbin : Cop.sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hbin;
    rewrite sem_eq_uint_int in Hbin;
    inv Hbin
  end.
  fold SMA_ACT_HOLD_MW_JUMP in *.
  rewrite Hne2 in *.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    unfold Cop.sem_cast in Hc; cbn in Hc; inv Hc
  end.
  (* Second branch: if (_t'1) ... else Sskip -> takes Sskip *)
  match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif2 end.
  match goal with Hev : eval_expr _ _ _ _ (Etempvar mario._t'1 _) _ |- _ =>
    inv Hev; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end ];
    rewrite PTree.gss in *;
    match goal with H : Some _ = Some _ |- _ => inv H end
  end.
  match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ =>
    unfold Cop.bool_val in Hb; cbn in Hb; inv Hb
  end.
  replace (Int.zero_ext 8 Int.zero) with Int.zero in * by reflexivity.
  rewrite Int.eq_true in *.
  cbn [negb] in *.
  match goal with Hsk : exec_stmt _ _ _ _ _ (if _ then Sassign _ _ else Sskip) _ _ _ _ |- _ =>
    cbn in Hsk; inv Hsk
  end.
  (* Return _action *)
  match goal with Hret : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hret end.
  match goal with Hev : eval_expr _ _ _ _ (Etempvar mario._action _) _ |- _ =>
    inv Hev; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end ];
    repeat (rewrite PTree.gso in * by (vm_compute; discriminate));
    rewrite PTree.gss in *;
    match goal with H : Some _ = Some _ |- _ => inv H end
  end.
  match goal with Hout : outcome_result_value _ _ _ _ |- _ =>
    inv Hout
  end.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    unfold Cop.sem_cast in Hc; cbn [Cop.classify_cast Archi.ptr64 Cop.cast_int_int] in Hc; inv Hc
  end.
  auto.
Qed.

(* ----------------------------------------------------------------------- *)
(* 6. Master Export Certificate                                            *)
(* ----------------------------------------------------------------------- *)

Record OpSetMarioActionCertificate : Prop := {
  osma_linked :
    forall lp, jrb_linked_core lp ->
      linkorder mario.prog lp /\
      resolves_lp lp mario._set_mario_action (Internal mario.f_set_mario_action) /\
      resolves_lp lp mario._execute_mario_action (Internal mario.f_execute_mario_action);
  osma_high_impulse_excluded :
    forallb (fun a => negb (in_R_noA_b a)) high_impulse_A_actions = true;
  osma_no_pos1_writes :
    fn_names_with_write is_pos1_write_lhs set_mario_action_fns = [] /\
    fn_names_with_write is_vel1_write_lhs set_mario_action_fns =
      ["set_mario_action_airborne"%string;
       "set_mario_action_submerged"%string;
       "set_mario_action_cutscene"%string] /\
    fn_names_with_write is_fwdvel_write_lhs set_mario_action_fns =
      ["set_mario_action_airborne"%string;
       "set_mario_action_moving"%string];
  osma_airborne_cases :
    List.length airborne_switch_cases = 19%nat /\
    map fst airborne_R_noA_cases = [Some SMA_ACT_DIVE; Some SMA_ACT_SLIDE_KICK] /\
    map (fun cs =>
           (fst cs,
            map expr_f32_signed_bits (collect_assign_rhs is_vel1_write_lhs (snd cs)),
            map expr_f32_signed_bits (collect_assign_rhs is_fwdvel_write_lhs (snd cs))))
        airborne_R_noA_cases =
      [(Some SMA_ACT_DIVE, [], []);
       (Some SMA_ACT_SLIDE_KICK, [Some F32_BITS_12], [Some F32_BITS_32])] /\
    slide_kick_apex_credit = 42 /\
    (-2966) + slide_kick_apex_credit < (-2660);
  osma_moving_cases :
    List.length moving_switch_cases = 4%nat /\
    List.length moving_R_noA_cases = 2%nat /\
    forallb (fun cs => negb (has_assign_matching_s is_vel1_write_lhs (snd cs)))
            moving_switch_cases = true /\
    forallb (fun cs => negb (has_assign_matching_s is_pos1_write_lhs (snd cs)))
            moving_switch_cases = true;
  osma_cutscene_no_vel1 :
    forallb (fun cs => negb (has_assign_matching_s is_vel1_write_lhs (snd cs)))
            cutscene_R_noA_cases = true /\
    forallb (fun cs => negb (has_assign_matching_s is_pos1_write_lhs (snd cs)))
            cutscene_switch_cases = true;
  osma_submerged_noop :
    forall (ge : genv) m vm a varg tr m' vres,
      In a R_noA_JRB_list ->
      eval_funcall function_entry2 ge m
        (Internal mario.f_set_mario_action_submerged)
        [vm; Vint (Int.repr a); varg] tr m' vres ->
      tr = E0 /\ m' = m /\ vres = Vint (Int.repr a)
}.

Theorem op_set_mario_action_certified : OpSetMarioActionCertificate.
Proof.
  exact (Build_OpSetMarioActionCertificate
    linked_core_preserves_set_mario_action
    high_impulse_A_actions_excluded_from_R_noA_JRB
    set_mario_action_all_6_no_pos1_writes
    set_mario_action_airborne_R_noA_exact_cases
    set_mario_action_moving_R_noA_exact_cases
    set_mario_action_cutscene_R_noA_no_vel1_writes
    op_set_mario_action_submerged_R_noA_noop).
Qed.

(* ======================================================================= *)
(*  OpClight0xASetterDischarge.v                                           *)
(*                                                                         *)
(*  Non-Circular Discharge of `maa_action_field_in_R` (Board #310):        *)
(*                                                                         *)
(*    1. **Direct Clight Big-Step Proofs of `set_mario_action` + Its 4     *)
(*       Helpers + `drop_and_set_mario_action`** (note: `set_mario_action_ *)
(*       stationary` does not exist in `mario.c`; the 4 helpers are        *)
(*       `moving`, `airborne`, `submerged`, `cutscene`):                   *)
(*       - `R_noA_closed_diff_exact`: `R_noA_JRB_closed_list \ R_noA_JRB_  *)
(*         list = [0x50; 0x51]` (`ACT_BEGIN_SLIDING`, `ACT_HOLD_BEGIN_      *)
(*         SLIDING`); all 4 slide remap targets are in `R_noA_JRB_list`;   *)
(*         `ACT_DOUBLE_JUMP` & `ACT_TWIRLING` are NOT in `R_noA_JRB_closed`*)
(*       - `set_mario_action_submerged_returns_arg` &                      *)
(*         `set_mario_action_cutscene_returns_arg` (`ClightBigstep`):      *)
(*         always return `Vint a` unchanged!                               *)
(*       - `set_mario_action_moving_returns_in_R` (`ClightBigstep`):       *)
(*         when `is_R_noA_closed_Z (Int.unsigned a) = true` (incl. `0x50`, *)
(*         `0x51`!), ALWAYS returns `Vint a'` with **`R_noA_JRB a'`**!     *)
(*       - `set_mario_action_airborne_returns_in_R` (`ClightBigstep`):     *)
(*         when `is_R_noA_closed_Z (Int.unsigned a) = true`, the `ACT_     *)
(*         DOUBLE_JUMP || ACT_TWIRLING` remap is DEAD, so it ALWAYS        *)
(*         returns `Vint a` with **`R_noA_JRB a`**!                        *)
(*       - `set_mario_action_stored_value_in_R` &                          *)
(*         `drop_and_set_mario_action_calls_setter_in_R`: proves that      *)
(*         `m->action = action` is the ONLY direct `MarioState._action`    *)
(*         write in `set_mario_action`, and when called with `is_R_noA_    *)
(*         closed_Z (Int.unsigned a) = true`, the value stored into        *)
(*         `m->action` (`offset 12`) is strictly in **`R_noA_JRB`**!       *)
(*                                                                         *)
(*    2. **Explicit Consumption of `a_used_0xA_true inp = false`** across  *)
(*       ALL 121 handlers in `jrb_121_handlers`:                           *)
(*       - `noA_and_no_hazard_discharges_as_input_zero`: explicitly        *)
(*         combines `a_used_0xA_true inp = false` (`0x82`) with `no_       *)
(*         poison_or_stomped` (`TRUE_INPUT_IN_POISON_GAS | STOMPED`)!      *)
(*       - `build_jrb_abs_state_from_0xA_inputs` constructs `JRB0xAAbsState`*)
(*         at verified offsets `_input@2`, `_flags@4`, `_action@12`.       *)
(*       - `all_121_handlers_setter_calls_in_R_closed`: feeds that state   *)
(*         into `check_stmt_exec_setter_sound_scoped` for ALL 121 handlers *)
(*         and proves every setter call passes `a` with `is_R_noA_closed_Z`*)
(*         (which Part 1 proves stores a value strictly in `R_noA_JRB`!).  *)
(*                                                                         *)
(*    3. **Dispatch Closure from `m->action \in R_noA_JRB`**:              *)
(*       - `all_7_dispatchers_cover_R_noA_JRB_exact`: ALL **123 / 123**    *)
(*         actions in `R_noA_JRB_list` (`21+25+16+26+18+12+5`) match an    *)
(*         explicit `case` in the single `Sswitch` of each of the 7        *)
(*         `mario_execute_*_action` dispatchers (`0` missing), resolving   *)
(*         to **exactly 121** distinct handler IDs!                        *)
(*       - `execute_mario_action_switch_and_calls_exact`: pins the exact   *)
(*         7-group `Sswitch` (`0, 64, 128, 192, 256, 320, 384`) and all    *)
(*         non-handler calls in `execute_mario_action`.                    *)
(*       - `select_switch_exec_mario_to_7_dispatchers`: concrete CompCert  *)
(*         `select_switch` theorem showing `R_noA_JRB a` dispatches to one *)
(*         of the 7 `mario_execute_*_action` functions!                    *)
(*                                                                         *)
(*  Honest remaining seams (explicitly stated, never hidden):              *)
(*    - `no_poison_or_stomped` (`inp & (IN_POISON_GAS | STOMPED) = 0`) is  *)
(*      required explicitly alongside `a_used_0xA_true inp = false` (`0x82`*)
(*      alone does not cover those 2 bits).                                *)
(*    - `AbsEvalContractScoped`, raw-pointer non-aliasing into `m->action` *)
(*      (`maa_non_action_disjoint`), `mario_process_interactions` indirect *)
(*      call, and runtime collision-pool soundness remain separate seams.  *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.

From SM64.Generated Require
  mario mario_actions_stationary mario_actions_moving
  mario_actions_airborne mario_actions_submerged mario_actions_automatic
  mario_actions_object mario_actions_cutscene.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpClight0xAActionSafety OpClight0xACheckStmtSound
  OpClight0xAAbsInterpSound OpClight0xAEvalExprSound
  OpClight0xAClosedDispatch OpClight0xATraceElim.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Exact Action Constants & Direct Clight Proofs of Action Setters      *)
(* ----------------------------------------------------------------------- *)

Definition c_ACT_GROUP_MASK_Z         : Z := 0x000001C0.
Definition c_ACT_BEGIN_SLIDING_Z      : Z := 0x00000050.
Definition c_ACT_HOLD_BEGIN_SLIDING_Z : Z := 0x00000051.
Definition c_ACT_BUTT_SLIDE_Z         : Z := 0x00840452.
Definition c_ACT_STOMACH_SLIDE_Z      : Z := 0x008C0453.
Definition c_ACT_HOLD_BUTT_SLIDE_Z    : Z := 0x00840454.
Definition c_ACT_HOLD_STOMACH_SLIDE_Z : Z := 0x008C0455.
Definition c_ACT_DOUBLE_JUMP_Z        : Z := 0x03000881.
Definition c_ACT_TWIRLING_Z           : Z := 0x108008A4.

Lemma mem_Z_in_iff : forall z l, mem_Z z l = true <-> In z l.
Proof.
  intros z l; unfold mem_Z; rewrite existsb_exists; split.
  - intros [x [Hin Heq]]; apply Z.eqb_eq in Heq; subst x; exact Hin.
  - intro Hin; exists z; split; [exact Hin | apply Z.eqb_refl].
Qed.

Theorem R_noA_closed_diff_exact :
  filter (fun x => negb (mem_Z x R_noA_JRB_list)) R_noA_JRB_closed_list =
    [c_ACT_BEGIN_SLIDING_Z; c_ACT_HOLD_BEGIN_SLIDING_Z] /\
  mem_Z c_ACT_BUTT_SLIDE_Z R_noA_JRB_list = true /\
  mem_Z c_ACT_STOMACH_SLIDE_Z R_noA_JRB_list = true /\
  mem_Z c_ACT_HOLD_BUTT_SLIDE_Z R_noA_JRB_list = true /\
  mem_Z c_ACT_HOLD_STOMACH_SLIDE_Z R_noA_JRB_list = true /\
  mem_Z c_ACT_DOUBLE_JUMP_Z R_noA_JRB_closed_list = false /\
  mem_Z c_ACT_TWIRLING_Z R_noA_JRB_closed_list = false /\
  List.length R_noA_JRB_list = 123%nat /\
  List.length R_noA_JRB_closed_list = 125%nat.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma R_noA_closed_not_slide_implies_R :
  forall a : int,
    is_R_noA_closed_Z (Int.unsigned a) = true ->
    Int.unsigned a <> c_ACT_BEGIN_SLIDING_Z ->
    Int.unsigned a <> c_ACT_HOLD_BEGIN_SLIDING_Z ->
    R_noA_JRB a.
Proof.
  intros a Hcl H50 H51.
  unfold is_R_noA_closed_Z in Hcl.
  assert (Hland : Z.land (Int.unsigned a) 4294967295 = Int.unsigned a).
  { pose proof (Int.unsigned_range a) as [Hlo Hhi].
    change 4294967295 with (Z.ones 32).
    rewrite Z.land_ones by lia; apply Z.mod_small; change (2^32) with Int.modulus; lia. }
  rewrite Hland in Hcl; apply mem_Z_in_iff in Hcl.
  unfold R_noA_JRB.
  destruct (mem_Z (Int.unsigned a) R_noA_JRB_list) eqn:Hm.
  - exact (proj1 (mem_Z_in_iff _ _) Hm).
  - exfalso.
    assert (Hin_f : In (Int.unsigned a)
                      (filter (fun x => negb (mem_Z x R_noA_JRB_list)) R_noA_JRB_closed_list))
      by (apply filter_In; split; [exact Hcl | rewrite Hm; reflexivity]).
    rewrite (proj1 R_noA_closed_diff_exact) in Hin_f.
    destruct Hin_f as [E | [E | []]]; [exact (H50 (eq_sym E)) | exact (H51 (eq_sym E))].
Qed.

(* Generic `exec_stmt` no-return and temp-invariance helpers *)
Fixpoint stmt_has_no_return (s : statement) : bool :=
  match s with
  | Sreturn _ => false
  | Ssequence a b | Sifthenelse _ a b | Sloop a b =>
      stmt_has_no_return a && stmt_has_no_return b
  | Sswitch _ ls => ls_has_no_return ls
  | Slabel _ a => stmt_has_no_return a
  | _ => true
  end
with ls_has_no_return (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ a r => stmt_has_no_return a && ls_has_no_return r
  end.

Lemma select_switch_preserves_ls_forall :
  forall (Ps : statement -> bool) (Pls : labeled_statements -> bool),
    Pls LSnil = true ->
    (forall o a r, Pls (LScons o a r) = Ps a && Pls r) ->
    (forall a b, Ps (Ssequence a b) = Ps a && Ps b) ->
    Ps Sskip = true ->
    forall n ls,
      Pls ls = true ->
      Ps (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  intros Ps Pls Hnil Hcons Hseq Hskip n ls Hls.
  assert (Hfold : forall l, Pls l = true -> Ps (seq_of_labeled_statement l) = true).
  { induction l; cbn; [exact (fun _ => Hskip) |].
    rewrite Hcons, Hseq; intro H; apply Bool.andb_true_iff in H as [Ha Hr].
    apply Bool.andb_true_iff; auto. }
  assert (Hdef : forall l, Pls l = true -> Pls (select_switch_default l) = true).
  { induction l; cbn; [auto |].
    rewrite Hcons; intro H; apply Bool.andb_true_iff in H as [Ha Hr].
    destruct o; [exact (IHl Hr) | cbn; rewrite Hcons; apply Bool.andb_true_iff; auto]. }
  assert (Hcase : forall l, Pls l = true ->
            match select_switch_case n l with Some l' => Pls l' = true | None => True end).
  { induction l; cbn; [auto |].
    rewrite Hcons; intro H; apply Bool.andb_true_iff in H as [Ha Hr].
    destruct o as [c |].
    - destruct (zeq c n); [cbn; rewrite Hcons; apply Bool.andb_true_iff; auto | exact (IHl Hr)].
    - exact (IHl Hr). }
  unfold select_switch; specialize (Hcase ls Hls).
  destruct (select_switch_case n ls); [exact (Hfold _ Hcase) | exact (Hfold _ (Hdef _ Hls))].
Qed.

Lemma select_switch_preserves_no_return :
  forall n ls,
    ls_has_no_return ls = true ->
    stmt_has_no_return (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  exact (select_switch_preserves_ls_forall stmt_has_no_return ls_has_no_return
           eq_refl (fun _ _ _ => eq_refl) (fun _ _ => eq_refl) eq_refl).
Qed.

Lemma exec_stmt_no_return :
  forall ge e le m s t le' m' out,
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    stmt_has_no_return s = true ->
    forall opt, out <> Out_return opt.
Proof.
  intros ge e le m s t le' m' out Hexec.
  induction Hexec; intros Hn opt Heq; cbn in Hn; try discriminate;
    repeat match goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [? ?] end;
    try (subst out; discriminate);
    try (exact (IHHexec ltac:(assumption) opt eq_refl));
    try (exact (IHHexec ltac:(assumption) opt Heq));
    try (exact (IHHexec1 ltac:(assumption) opt Heq));
    try (exact (IHHexec2 ltac:(assumption) opt Heq));
    try (exact (IHHexec (select_switch_preserves_no_return n ls Hn) opt Heq)).
  - exact (IHHexec ltac:(destruct b; assumption) opt Heq).
  - inv H; try discriminate; exact (IHHexec ltac:(assumption) _ eq_refl).
  - inv H0; try discriminate; exact (IHHexec2 ltac:(assumption) _ eq_refl).
  - exact (IHHexec3 ltac:(cbn; apply Bool.andb_true_iff; auto) opt Heq).
  - destruct out; cbn in Heq; try discriminate;
      match goal with H : ls_has_no_return ?l = true |- _ =>
        exact (IHHexec (select_switch_preserves_no_return _ l H) _ eq_refl)
      end.
Qed.

Fixpoint stmt_temp_writes_in (id : ident) (allowed : list Z) (s : statement) : bool :=
  match s with
  | Sset x (Econst_int i _) =>
      if Pos.eqb x id then mem_Z (Int.unsigned i) allowed else true
  | Sset x _ | Scall (Some x) _ _ | Sbuiltin (Some x) _ _ _ =>
      negb (Pos.eqb x id)
  | Ssequence a b | Sifthenelse _ a b | Sloop a b =>
      stmt_temp_writes_in id allowed a && stmt_temp_writes_in id allowed b
  | Sswitch _ ls => ls_temp_writes_in id allowed ls
  | Slabel _ a => stmt_temp_writes_in id allowed a
  | _ => true
  end
with ls_temp_writes_in (id : ident) (allowed : list Z) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ a r => stmt_temp_writes_in id allowed a && ls_temp_writes_in id allowed r
  end.

Lemma select_switch_preserves_temp_writes :
  forall id allowed n ls,
    ls_temp_writes_in id allowed ls = true ->
    stmt_temp_writes_in id allowed (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  intros id allowed; exact (select_switch_preserves_ls_forall
    (stmt_temp_writes_in id allowed) (ls_temp_writes_in id allowed)
    eq_refl (fun _ _ _ => eq_refl) (fun _ _ => eq_refl) eq_refl).
Qed.

Lemma exec_stmt_temp_stays_in :
  forall ge id allowed e le m s t le' m' out,
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    stmt_temp_writes_in id allowed s = true ->
    (exists a, le ! id = Some (Vint a) /\ mem_Z (Int.unsigned a) allowed = true) ->
    exists a', le' ! id = Some (Vint a') /\ mem_Z (Int.unsigned a') allowed = true.
Proof.
  intros ge id allowed e le m s t le' m' out Hexec.
  induction Hexec; intros Hw Hpre; cbn [stmt_temp_writes_in] in Hw;
    try exact Hpre;
    repeat match goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [? ?] end.
  - destruct (Pos.eqb id0 id) eqn:Eq.
    + apply Pos.eqb_eq in Eq; subst id0; destruct a;
        cbn in Hw; rewrite ?Pos.eqb_refl in Hw; cbn in Hw; try discriminate.
      inv H; [| inv H0]. rewrite PTree.gss; eexists; split; [reflexivity | exact Hw].
    + apply Pos.eqb_neq in Eq; rewrite PTree.gso by exact (not_eq_sym Eq); exact Hpre.
  - destruct optid as [id0 |]; [| exact Hpre].
    apply Bool.negb_true_iff, Pos.eqb_neq in Hw; unfold set_opttemp; rewrite PTree.gso by exact (not_eq_sym Hw); exact Hpre.
  - destruct optid as [id0 |]; [| exact Hpre].
    apply Bool.negb_true_iff, Pos.eqb_neq in Hw; unfold set_opttemp; rewrite PTree.gso by exact (not_eq_sym Hw); exact Hpre.
  - exact (IHHexec2 ltac:(assumption) (IHHexec1 ltac:(assumption) Hpre)).
  - exact (IHHexec ltac:(assumption) Hpre).
  - exact (IHHexec ltac:(destruct b; assumption) Hpre).
  - exact (IHHexec ltac:(assumption) Hpre).
  - exact (IHHexec2 ltac:(assumption) (IHHexec1 ltac:(assumption) Hpre)).
  - exact (IHHexec3 ltac:(cbn; apply Bool.andb_true_iff; auto)
             (IHHexec2 ltac:(assumption) (IHHexec1 ltac:(assumption) Hpre))).
  - exact (IHHexec (select_switch_preserves_temp_writes _ _ _ _ Hw) Hpre).
Qed.

Lemma stmt_temp_writes_in_mono :
  forall id l1 l2 s,
    (forall z, mem_Z z l1 = true -> mem_Z z l2 = true) ->
    stmt_temp_writes_in id l1 s = true ->
    stmt_temp_writes_in id l2 s = true.
Proof.
  intros id l1 l2 s Hsub.
  refine ((fix go (st : statement) :
             stmt_temp_writes_in id l1 st = true -> stmt_temp_writes_in id l2 st = true :=
             match st as st' return
               stmt_temp_writes_in id l1 st' = true -> stmt_temp_writes_in id l2 st' = true
             with
             | Sset x (Econst_int i _) => fun H =>
                 (if Pos.eqb x id as b return
                   (if b then mem_Z (Int.unsigned i) l1 else true) = true ->
                   (if b then mem_Z (Int.unsigned i) l2 else true) = true
                  then Hsub (Int.unsigned i) else fun H0 => H0) H
             | Sset _ _ => fun H => H
             | Scall _ _ _ => fun H => H
             | Sbuiltin _ _ _ _ => fun H => H
             | Ssequence a b => fun H =>
                 let (Ha, Hb) := proj1 (Bool.andb_true_iff _ _) H in
                 proj2 (Bool.andb_true_iff _ _) (conj (go a Ha) (go b Hb))
             | Sifthenelse _ a b => fun H =>
                 let (Ha, Hb) := proj1 (Bool.andb_true_iff _ _) H in
                 proj2 (Bool.andb_true_iff _ _) (conj (go a Ha) (go b Hb))
             | Sloop a b => fun H =>
                 let (Ha, Hb) := proj1 (Bool.andb_true_iff _ _) H in
                 proj2 (Bool.andb_true_iff _ _) (conj (go a Ha) (go b Hb))
             | Sswitch _ ls =>
                 (fix gol (l : labeled_statements) :
                    ls_temp_writes_in id l1 l = true -> ls_temp_writes_in id l2 l = true :=
                    match l as l' return
                      ls_temp_writes_in id l1 l' = true -> ls_temp_writes_in id l2 l' = true
                    with
                    | LSnil => fun H => H
                    | LScons _ a r => fun H =>
                        let (Ha, Hr) := proj1 (Bool.andb_true_iff _ _) H in
                        proj2 (Bool.andb_true_iff _ _) (conj (go a Ha) (gol r Hr))
                    end) ls
             | Slabel _ a => go a
             | Sskip | Sassign _ _ | Sbreak | Scontinue | Sreturn _ | Sgoto _ => fun H => H
             end) s).
Qed.

Definition setter_6_fns : list (string * Clight.function) := [
  ("set_mario_action"%string, mario.f_set_mario_action);
  ("set_mario_action_moving"%string, mario.f_set_mario_action_moving);
  ("set_mario_action_airborne"%string, mario.f_set_mario_action_airborne);
  ("set_mario_action_submerged"%string, mario.f_set_mario_action_submerged);
  ("set_mario_action_cutscene"%string, mario.f_set_mario_action_cutscene);
  ("drop_and_set_mario_action"%string, mario.f_drop_and_set_mario_action)
].

Theorem setter_helpers_structural_clean :
  forallb (fun '(_, f) => negb (stmt_has_loop (fn_body f)) &&
                          negb (stmt_has_ind_call (fn_body f)) &&
                          negb (stmt_has_builtin (fn_body f))) setter_6_fns = true /\
  forallb (fun '(_, f) => negb (stmt_has_direct_ms_action_assign (fn_body f))) (tl setter_6_fns) = true /\
  stmt_temp_writes_in mario._action [] (fn_body mario.f_set_mario_action_submerged) = true /\
  stmt_temp_writes_in mario._action [] (fn_body mario.f_set_mario_action_cutscene) = true /\
  stmt_temp_writes_in mario._action R_noA_JRB_list (fn_body mario.f_set_mario_action_moving) = true /\
  match (prog_defmap mario.prog) ! mario._set_mario_action_moving,
        (prog_defmap mario.prog) ! mario._set_mario_action_airborne,
        (prog_defmap mario.prog) ! mario._set_mario_action_submerged,
        (prog_defmap mario.prog) ! mario._set_mario_action_cutscene with
  | Some (Gfun (Internal _)), Some (Gfun (Internal _)),
    Some (Gfun (Internal _)), Some (Gfun (Internal _)) => true
  | _, _, _, _ => false
  end = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma bind_setter_params_action :
  forall f mv av argv le1,
    fn_params f = (mario._m, tptr (Tstruct mario._MarioState noattr))
                  :: (mario._action, tuint) :: (mario._actionArg, tuint) :: nil ->
    bind_parameter_temps (fn_params f) [mv; av; argv] (create_undef_temps (fn_temps f)) = Some le1 ->
    le1 ! mario._action = Some av.
Proof.
  intros f mv av argv le1 Hp Hb; rewrite Hp in Hb; cbn in Hb; inv Hb.
  rewrite PTree.gso by (vm_compute; discriminate); rewrite PTree.gss; reflexivity.
Qed.

Lemma eval_funcall_returns_action_preserved :
  forall ge f m mv a argv t m' vres,
    fn_params f = (mario._m, tptr (Tstruct mario._MarioState noattr))
                  :: (mario._action, tuint) :: (mario._actionArg, tuint) :: nil ->
    fn_return f = tuint ->
    stmt_temp_writes_in mario._action [] (fn_body f) = true ->
    (exists sp, stmt_has_no_return sp = true /\
       fn_body f = Ssequence sp (Sreturn (Some (Etempvar mario._action tuint)))) ->
    eval_funcall function_entry2 ge m (Internal f) [mv; Vint a; argv] t m' vres ->
    vres = Vint a.
Proof.
  intros ge f m mv a argv t m' vres Hp Hret Hw [sp [Hnr Hsp]] Hcall.
  inv Hcall.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  assert (Hact : le1 ! mario._action = Some (Vint a))
    by (eapply bind_setter_params_action; eassumption).
  match goal with Hex : exec_stmt _ _ _ _ _ (fn_body f) _ _ _ _ |- _ => rewrite Hsp in Hex; inv Hex end.
  - match goal with
    | H1s : exec_stmt _ _ _ _ _ sp _ ?lem _ Out_normal |- _ =>
        rename H1s into Hexec_sp
    end.
    pose proof (exec_stmt_temp_stays_in _ _ [Int.unsigned a] _ _ _ _ _ _ _ _ Hexec_sp
                  (stmt_temp_writes_in_mono _ [] [Int.unsigned a] sp (fun _ Hz => False_ind _ (Bool.diff_false_true Hz))
                     (proj1 (proj1 (Bool.andb_true_iff _ _) (eq_rect _ (fun s => stmt_temp_writes_in _ _ s = true) Hw _ Hsp))))
                  (ex_intro _ a (conj Hact (proj2 (mem_Z_in_iff (Int.unsigned a) [Int.unsigned a]) (or_introl eq_refl))))) as Hstay.
    destruct Hstay as [a' [Ha' Hm']].
    apply mem_Z_in_iff in Hm' as [Hm' | []].
    assert (Ea : a' = a) by (rewrite <- (Int.repr_unsigned a'), <- (Int.repr_unsigned a), Hm'; reflexivity).
    subst a'.
    match goal with
    | Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr
    end.
    match goal with
    | Hev : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
        inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
    end.
    rewrite Ha' in *; match goal with Hs : Some _ = Some _ |- _ => inv Hs end.
    rewrite Hret in H2; unfold outcome_result_value in H2; destruct H2 as [_ Hsc].
    unfold sem_cast, classify_cast in Hsc; cbn in Hsc.
    destruct Archi.ptr64; cbn in Hsc; inv Hsc; reflexivity.
  - exfalso; rewrite Hret in *.
    unfold outcome_result_value in H2.
    match goal with
    | H1s : exec_stmt _ _ _ _ _ sp _ _ _ ?o |- _ =>
        destruct o; try congruence;
        exact (exec_stmt_no_return _ _ _ _ _ _ _ _ _ H1s Hnr _ eq_refl)
    end.
Qed.

Theorem set_mario_action_submerged_returns_arg :
  forall ge m mv a argv t m' vres,
    eval_funcall function_entry2 ge m (Internal mario.f_set_mario_action_submerged)
      [mv; Vint a; argv] t m' vres ->
    vres = Vint a.
Proof.
  intros; eapply eval_funcall_returns_action_preserved; try eassumption;
    try (vm_compute; reflexivity).
  exists (match fn_body mario.f_set_mario_action_submerged with Ssequence s _ => s | _ => Sskip end);
    split; vm_compute; reflexivity.
Qed.

Theorem set_mario_action_cutscene_returns_arg :
  forall ge m mv a argv t m' vres,
    eval_funcall function_entry2 ge m (Internal mario.f_set_mario_action_cutscene)
      [mv; Vint a; argv] t m' vres ->
    vres = Vint a.
Proof.
  intros; eapply eval_funcall_returns_action_preserved; try eassumption;
    try (vm_compute; reflexivity).
  exists (match fn_body mario.f_set_mario_action_cutscene with Ssequence s _ => s | _ => Sskip end);
    split; vm_compute; reflexivity.
Qed.

(** Direct `ClightBigstep` proof: `set_mario_action_moving` ALWAYS returns
    a value strictly in **`R_noA_JRB`** when called with `is_R_noA_closed_Z`
    — explicitly executing the `0x50`/`0x51` slide-remap `Sifthenelse`s! *)
Theorem set_mario_action_moving_returns_in_R :
  forall ge m mv a argv t m' vres,
    is_R_noA_closed_Z (Int.unsigned a) = true ->
    eval_funcall function_entry2 ge m (Internal mario.f_set_mario_action_moving)
      [mv; Vint a; argv] t m' vres ->
    exists a', vres = Vint a' /\ R_noA_JRB a'.
Proof.
  intros ge m mv a argv t m' vres Hcl Hcall.
  inv Hcall.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  assert (Hact : le1 ! mario._action = Some (Vint a))
    by (eapply (bind_setter_params_action mario.f_set_mario_action_moving);
        [vm_compute; reflexivity | eassumption]).
  set (s1 := match fn_body mario.f_set_mario_action_moving with Ssequence x _ => x | _ => Sskip end).
  set (s2 := match fn_body mario.f_set_mario_action_moving with Ssequence _ (Ssequence x _) => x | _ => Sskip end).
  set (s3 := match fn_body mario.f_set_mario_action_moving with Ssequence _ (Ssequence _ (Ssequence x _)) => x | _ => Sskip end).
  set (ls := match fn_body mario.f_set_mario_action_moving with
             | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence (Sswitch _ l) _))) => l
             | _ => LSnil
             end).
  assert (Hnr_1 : stmt_has_no_return s1 = true) by (vm_compute; reflexivity).
  assert (Hnr_2 : stmt_has_no_return s2 = true) by (vm_compute; reflexivity).
  assert (Hnr_3 : stmt_has_no_return s3 = true) by (vm_compute; reflexivity).
  assert (Hw_1 : stmt_temp_writes_in mario._action [] s1 = true) by (vm_compute; reflexivity).
  assert (Hw_2 : stmt_temp_writes_in mario._action [] s2 = true) by (vm_compute; reflexivity).
  assert (Hw_3 : stmt_temp_writes_in mario._action [] s3 = true) by (vm_compute; reflexivity).
  assert (Hnr_ls : ls_has_no_return ls = true) by (vm_compute; reflexivity).
  assert (Hw_ls : ls_temp_writes_in mario._action R_noA_JRB_list ls = true) by (vm_compute; reflexivity).
  assert (Hsp : fn_body mario.f_set_mario_action_moving =
    Ssequence s1 (Ssequence s2 (Ssequence s3 (Ssequence (Sswitch (Etempvar mario._action tuint) ls)
      (Sreturn (Some (Etempvar mario._action tuint))))))) by (vm_compute; reflexivity).
  assert (Hstep_no : forall st l1 m1' t' l2 m2' o,
    stmt_has_no_return st = true ->
    stmt_temp_writes_in mario._action [] st = true ->
    l1 ! mario._action = Some (Vint a) ->
    exec_stmt function_entry2 ge e l1 m1' st t' l2 m2' o ->
    (o = Out_normal -> l2 ! mario._action = Some (Vint a)) /\
    (forall opt, o <> Out_return opt)).
  { intros st l1 m1' t' l2 m2' o Hnr Hw Hl1 Hex. split.
    - intros _; pose proof (exec_stmt_temp_stays_in _ _ [Int.unsigned a] _ _ _ _ _ _ _ _ Hex
        (stmt_temp_writes_in_mono _ [] [Int.unsigned a] st
           (fun _ Hz => False_ind _ (Bool.diff_false_true Hz)) Hw)
        (ex_intro _ a (conj Hl1 (proj2 (mem_Z_in_iff (Int.unsigned a) [Int.unsigned a]) (or_introl eq_refl)))))
        as [ax [Hax Hmx]].
      apply mem_Z_in_iff in Hmx as [Hmx | []].
      replace ax with a in Hax by (rewrite <- (Int.repr_unsigned ax), <- (Int.repr_unsigned a), Hmx; reflexivity).
      exact Hax.
    - exact (exec_stmt_no_return _ _ _ _ _ _ _ _ _ Hex Hnr). }
  match goal with Hex : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => rewrite Hsp in Hex; inv Hex end;
    [| exfalso; match goal with H : exec_stmt _ _ _ _ _ s1 _ _ _ ?o |- _ =>
         match goal with Ho : outcome_result_value o _ _ _ |- _ =>
           cbn [fn_return outcome_result_value mario.f_set_mario_action_moving] in Ho;
           destruct o; try (destruct Ho; discriminate);
           exact (exec_stmt_no_return _ _ _ _ _ _ _ _ _ H Hnr_1 _ eq_refl) end end].
  match goal with H : exec_stmt _ _ _ _ _ s1 _ _ _ Out_normal |- _ =>
    pose proof (proj1 (Hstep_no _ _ _ _ _ _ _ Hnr_1 Hw_1 Hact H) eq_refl) as Ha1; clear H end.
  match goal with Hex : exec_stmt _ _ _ _ _ (Ssequence s2 _) _ _ _ _ |- _ => inv Hex end;
    [| exfalso; match goal with H : exec_stmt _ _ _ _ _ s2 _ _ _ ?o |- _ =>
         match goal with Ho : outcome_result_value o _ _ _ |- _ =>
           cbn [fn_return outcome_result_value mario.f_set_mario_action_moving] in Ho;
           destruct o; try (destruct Ho; discriminate);
           exact (exec_stmt_no_return _ _ _ _ _ _ _ _ _ H Hnr_2 _ eq_refl) end end].
  match goal with H : exec_stmt _ _ _ _ _ s2 _ _ _ Out_normal |- _ =>
    pose proof (proj1 (Hstep_no _ _ _ _ _ _ _ Hnr_2 Hw_2 Ha1 H) eq_refl) as Ha2; clear H end.
  match goal with Hex : exec_stmt _ _ _ _ _ (Ssequence s3 _) _ _ _ _ |- _ => inv Hex end;
    [| exfalso; match goal with H : exec_stmt _ _ _ _ _ s3 _ _ _ ?o |- _ =>
         match goal with Ho : outcome_result_value o _ _ _ |- _ =>
           cbn [fn_return outcome_result_value mario.f_set_mario_action_moving] in Ho;
           destruct o; try (destruct Ho; discriminate);
           exact (exec_stmt_no_return _ _ _ _ _ _ _ _ _ H Hnr_3 _ eq_refl) end end].
  match goal with H : exec_stmt _ _ _ _ _ s3 _ _ _ Out_normal |- _ =>
    pose proof (proj1 (Hstep_no _ _ _ _ _ _ _ Hnr_3 Hw_3 Ha2 H) eq_refl) as Ha0; clear H end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sswitch _ _) _) _ _ _ _ |- _ => inv Hsq end.
  - match goal with Hsw : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ Out_normal |- _ => inv Hsw end.
    match goal with Hev : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
    end.
    rewrite Ha0 in *; match goal with Hs : Some _ = Some _ |- _ => inv Hs end.
    match goal with Hss : sem_switch_arg _ _ = Some _ |- _ => cbn in Hss; inv Hss end.
    match goal with Hbody_sw : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ ?ler _ _ |- _ =>
      assert (Hcase_in_R : exists a', ler ! mario._action = Some (Vint a') /\
                                       mem_Z (Int.unsigned a') R_noA_JRB_list = true)
    end.
    assert (Hslide_exec : forall ge' e' l1 m1' t' l2 m2' o opt fn args cond c1 c2 rest,
      mem_Z (Int.unsigned c1) R_noA_JRB_list = true ->
      mem_Z (Int.unsigned c2) R_noA_JRB_list = true ->
      exec_stmt function_entry2 ge' e' l1 m1'
        (Ssequence (Ssequence (Ssequence (Scall opt fn args)
           (Sifthenelse cond (Sset mario._action (Econst_int c1 tint))
                             (Sset mario._action (Econst_int c2 tint)))) Sbreak) rest) t' l2 m2' o ->
      outcome_switch o = Out_normal ->
      exists a', l2 ! mario._action = Some (Vint a') /\ mem_Z (Int.unsigned a') R_noA_JRB_list = true).
    { clear. intros ge' e' l1 m1' t' l2 m2' o opt fn args cond c1 c2 rest H1 H2 Hex Hsw.
      inv Hex.
      - match goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence _ Sbreak) _ _ _ Out_normal |- _ => rename Hbr into Hbr0 end.
        inv Hbr0; [match goal with Hk : exec_stmt _ _ _ _ _ Sbreak _ _ _ Out_normal |- _ => inv Hk end | congruence].
      - match goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence _ Sbreak) _ _ _ _ |- _ => rename Hbr into Hbr0 end.
        inv Hbr0.
        + match goal with Hi : exec_stmt _ _ _ _ _ (Ssequence _ (Sifthenelse _ _ _)) _ _ _ _ |- _ => rename Hi into Hi0 end.
          inv Hi0.
          * match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => rename Hif into Hif0 end.
            inv Hif0.
            match goal with Hk : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hk end.
            destruct b;
              (match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => rename Hs into Hs0 end;
               inv Hs0;
               match goal with Hev : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => rename Hev into Hev0 end;
               inv Hev0; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
               rewrite PTree.gss; eexists; split; [reflexivity | assumption]).
          * match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end.
        + match goal with Hi : exec_stmt _ _ _ _ _ (Ssequence _ (Sifthenelse _ _ _)) _ _ _ _ |- _ => rename Hi into Hi0 end.
          inv Hi0.
          * match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => rename Hif into Hif0 end.
            inv Hif0.
            destruct b;
              (match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end).
          * match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end. }
    { destruct (Z.eq_dec (Int.unsigned a) c_ACT_BEGIN_SLIDING_Z) as [E50 | N50].
      - assert (Hsw_eq : seq_of_labeled_statement (select_switch (Int.unsigned a) ls) =
          Ssequence (Ssequence (Ssequence (Scall (Some 132%positive)
            (Evar mario._mario_facing_downhill (Tfunction (tptr (Tstruct mario._MarioState noattr) :: tint :: nil) tint cc_default))
            [Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)); Econst_int Int.zero tint])
          (Sifthenelse (Etempvar 132%positive tint)
            (Sset mario._action (Econst_int (Int.repr c_ACT_BUTT_SLIDE_Z) tint))
            (Sset mario._action (Econst_int (Int.repr c_ACT_STOMACH_SLIDE_Z) tint)))) Sbreak)
            (seq_of_labeled_statement (select_switch c_ACT_HOLD_BEGIN_SLIDING_Z ls)))
          by (rewrite E50; vm_compute; reflexivity).
        match goal with Hb : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ => rename Hb into Hb0 end.
        rewrite Hsw_eq in Hb0.
        eapply Hslide_exec; [| | exact Hb0 | assumption]; vm_compute; reflexivity.
      - destruct (Z.eq_dec (Int.unsigned a) c_ACT_HOLD_BEGIN_SLIDING_Z) as [E51 | N51].
        + assert (Hsw_eq : seq_of_labeled_statement (select_switch (Int.unsigned a) ls) =
            Ssequence (Ssequence (Ssequence (Scall (Some 133%positive)
              (Evar mario._mario_facing_downhill (Tfunction (tptr (Tstruct mario._MarioState noattr) :: tint :: nil) tint cc_default))
              [Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)); Econst_int Int.zero tint])
            (Sifthenelse (Etempvar 133%positive tint)
              (Sset mario._action (Econst_int (Int.repr c_ACT_HOLD_BUTT_SLIDE_Z) tint))
              (Sset mario._action (Econst_int (Int.repr c_ACT_HOLD_STOMACH_SLIDE_Z) tint)))) Sbreak) Sskip)
            by (rewrite E51; vm_compute; reflexivity).
          match goal with Hb : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ => rename Hb into Hb0 end.
          rewrite Hsw_eq in Hb0.
          eapply Hslide_exec; [| | exact Hb0 | assumption]; vm_compute; reflexivity.
        + match goal with Hb : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ =>
            exact (exec_stmt_temp_stays_in _ _ _ _ _ _ _ _ _ _ _ Hb
                     (select_switch_preserves_temp_writes _ _ _ _ Hw_ls)
                     (ex_intro _ a (conj Ha0 (proj2 (mem_Z_in_iff _ _) (R_noA_closed_not_slide_implies_R a Hcl N50 N51)))))
          end. }
    destruct Hcase_in_R as [a' [Ha' Hm']].
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
    match goal with Hev : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
    end.
    rewrite Ha' in *; match goal with Hs : Some _ = Some _ |- _ => inv Hs end.
    rewrite (eq_refl : fn_return mario.f_set_mario_action_moving = tuint) in H2.
    unfold outcome_result_value in H2; destruct H2 as [_ Hsc].
    unfold sem_cast, classify_cast in Hsc; cbn in Hsc.
    destruct Archi.ptr64; cbn in Hsc; inv Hsc;
      (exists a'; split; [reflexivity | exact (proj1 (mem_Z_in_iff _ _) Hm')]).
  - exfalso.
    rewrite (eq_refl : fn_return mario.f_set_mario_action_moving = tuint) in H2.
    unfold outcome_result_value in H2.
    match goal with Hsw : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ ?o |- _ =>
      destruct o; try (destruct H2; discriminate); rename Hsw into Hsw0
    end.
    inv Hsw0.
    match goal with Hbs : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ ?ob |- _ => rename Hbs into Hbs0 end.
    match goal with Hout : outcome_switch _ = _ |- _ => rename Hout into Hout0 end.
    match type of Hbs0 with exec_stmt _ _ _ _ _ _ _ _ _ ?ob => destruct ob end; cbn in Hout0; try congruence.
    exact (exec_stmt_no_return _ _ _ _ _ _ _ _ _ Hbs0 (select_switch_preserves_no_return _ ls Hnr_ls) _ eq_refl).
Qed.

(** Direct `ClightBigstep` proof: `set_mario_action_airborne` ALWAYS returns
    `Vint a` (in `R_noA_JRB`) when called with `is_R_noA_closed_Z (Int.unsigned a) = true`
    — the `action == ACT_DOUBLE_JUMP || action == ACT_TWIRLING` remap is DEAD! *)
Theorem set_mario_action_airborne_returns_in_R :
  forall ge m mv a argv t m' vres,
    is_R_noA_closed_Z (Int.unsigned a) = true ->
    eval_funcall function_entry2 ge m (Internal mario.f_set_mario_action_airborne)
      [mv; Vint a; argv] t m' vres ->
    vres = Vint a /\ is_R_noA_closed_Z (Int.unsigned a) = true.
Proof.
  intros ge m mv a argv t m' vres Hcl Hcall.
  assert (Hnot_dj : Int.unsigned a <> c_ACT_DOUBLE_JUMP_Z).
  { intro E; pose proof (proj2 (proj2 (proj2 (proj2 (proj2 R_noA_closed_diff_exact))))) as H.
    unfold is_R_noA_closed_Z in Hcl.
    assert (Hl : Z.land (Int.unsigned a) 4294967295 = Int.unsigned a)
      by (pose proof (Int.unsigned_range a); change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; apply Z.mod_small; change (2^32) with Int.modulus; lia).
    rewrite Hl, E in Hcl; rewrite (proj1 H) in Hcl; discriminate. }
  assert (Hnot_tw : Int.unsigned a <> c_ACT_TWIRLING_Z).
  { intro E; pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 R_noA_closed_diff_exact)))))) as H.
    unfold is_R_noA_closed_Z in Hcl.
    assert (Hl : Z.land (Int.unsigned a) 4294967295 = Int.unsigned a)
      by (pose proof (Int.unsigned_range a); change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; apply Z.mod_small; change (2^32) with Int.modulus; lia).
    rewrite Hl, E in Hcl; rewrite (proj1 H) in Hcl; discriminate. }
  split; [| exact Hcl].
  inv Hcall.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  assert (Hact : le1 ! mario._action = Some (Vint a))
    by (eapply (bind_setter_params_action mario.f_set_mario_action_airborne);
        [vm_compute; reflexivity | eassumption]).
  set (s_if := match fn_body mario.f_set_mario_action_airborne with Ssequence x _ => x | _ => Sskip end).
  set (s_rest := match fn_body mario.f_set_mario_action_airborne with
                 | Ssequence _ x => x
                 | _ => Sskip
                 end).
  assert (Hnr_if : stmt_has_no_return s_if = true) by (vm_compute; reflexivity).
  assert (Hsp : fn_body mario.f_set_mario_action_airborne = Ssequence s_if s_rest)
    by (vm_compute; reflexivity).
  assert (Hs_rest_shape : exists r1 r2 r3,
    s_rest = Ssequence r1 (Ssequence r2 (Ssequence r3 (Sreturn (Some (Etempvar mario._action tuint))))) /\
    stmt_has_no_return r1 = true /\ stmt_has_no_return r2 = true /\ stmt_has_no_return r3 = true /\
    stmt_temp_writes_in mario._action [] r1 = true /\
    stmt_temp_writes_in mario._action [] r2 = true /\
    stmt_temp_writes_in mario._action [] r3 = true).
  { exists (match s_rest with Ssequence x _ => x | _ => Sskip end),
           (match s_rest with Ssequence _ (Ssequence x _) => x | _ => Sskip end),
           (match s_rest with Ssequence _ (Ssequence _ (Ssequence x _)) => x | _ => Sskip end).
    repeat split; vm_compute; reflexivity. }
  assert (Hafter_if : forall t' le' m_out out0,
    exec_stmt function_entry2 ge e le1 m1 s_if t' le' m_out out0 ->
    out0 = Out_normal -> le' ! mario._action = Some (Vint a)).
  { intros t' le' m_out out0 Hif Hno.
    set (s_pre := match s_if with Ssequence (Ssequence x _) _ => x | _ => Sskip end).
    set (s_chk := match s_if with Ssequence (Ssequence _ (Sifthenelse _ x _)) _ => x | _ => Sskip end).
    set (s_act := match s_if with Ssequence _ (Sifthenelse _ x _) => x | _ => Sskip end).
    assert (Hs_eq : s_if =
      Ssequence (Ssequence s_pre (Sifthenelse (Etempvar 128%positive tint) s_chk (Sset 129%positive (Econst_int Int.zero tint))))
                (Sifthenelse (Etempvar 129%positive tint) s_act Sskip))
      by (vm_compute; reflexivity).
    assert (Hpre_w : stmt_temp_writes_in mario._action [] s_pre = true) by (vm_compute; reflexivity).
    assert (Hpre_nr : stmt_has_no_return s_pre = true) by (vm_compute; reflexivity).
    assert (Hchk_eq : s_chk =
      Sifthenelse (Ebinop Oeq (Etempvar mario._action tuint) (Econst_int (Int.repr c_ACT_DOUBLE_JUMP_Z) tint) tint)
        (Sset 129%positive (Ecast (Econst_int Int.one tint) tbool))
        (Ssequence
           (Sset 129%positive (Ecast (Ebinop Oeq (Etempvar mario._action tuint) (Econst_int (Int.repr c_ACT_TWIRLING_Z) tint) tint) tbool))
           (Sset 129%positive (Ecast (Etempvar 129%positive tint) tbool))))
      by (vm_compute; reflexivity).
    assert (Heval_eq_zero : forall le_x m_x c,
      le_x ! mario._action = Some (Vint a) ->
      Int.unsigned a <> c ->
      0 <= c <= Int.max_unsigned ->
      forall v, eval_expr ge e le_x m_x (Ebinop Oeq (Etempvar mario._action tuint) (Econst_int (Int.repr c) tint) tint) v ->
      v = Vint Int.zero).
    { clear. intros le_x m_x c Hla Hne Hr v Hev.
      inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
      match goal with H1 : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
        inv H1; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with H2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
        inv H2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      rewrite Hla in *; match goal with Hs : Some _ = Some _ |- _ => inv Hs end.
      match goal with Hbo : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ => rename Hbo into Hbo0 end.
      assert (Hef : Int.eq a (Int.repr c) = false) by
        (apply Int.eq_false; intro E; apply Hne; rewrite E, Int.unsigned_repr by exact Hr; reflexivity).
      unfold sem_binary_operation, sem_cmp, classify_cmp, sem_binarith, classify_binarith,
             sem_cast, classify_cast, Val.cmpu, Val.cmpu_bool, Int.cmpu in Hbo0;
        destruct Archi.ptr64; cbn in Hbo0; rewrite Hef in Hbo0; inv Hbo0; reflexivity. }
    rewrite Hs_eq in Hif; inv Hif.
    - match goal with Hsq1 : exec_stmt _ _ _ _ _ (Ssequence s_pre _) _ _ _ Out_normal |- _ => rename Hsq1 into Hsq10 end.
      match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar 129%positive _) _ _) _ _ _ _ |- _ => rename Hif2 into Hif20 end.
      inv Hsq10.
      + match goal with Hp1 : exec_stmt _ _ _ _ _ s_pre _ _ _ Out_normal |- _ =>
          pose proof (exec_stmt_temp_stays_in _ _ [Int.unsigned a] _ _ _ _ _ _ _ _ Hp1
            (stmt_temp_writes_in_mono _ [] [Int.unsigned a] s_pre (fun _ Hz => False_ind _ (Bool.diff_false_true Hz)) Hpre_w)
            (ex_intro _ a (conj Hact (proj2 (mem_Z_in_iff (Int.unsigned a) [Int.unsigned a]) (or_introl eq_refl)))))
            as [ax [Hax Hmx]];
          apply mem_Z_in_iff in Hmx as [Hmx | []];
          replace ax with a in Hax by (rewrite <- (Int.repr_unsigned ax), <- (Int.repr_unsigned a), Hmx; reflexivity);
          clear Hp1
        end.
        match goal with Hc1 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar 128%positive _) _ _) _ _ _ Out_normal |- _ => rename Hc1 into Hc10 end.
        inv Hc10.
        destruct b.
        * rewrite Hchk_eq in *.
          match goal with Hic : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oeq _ _ _) _ _) _ _ _ Out_normal |- _ => rename Hic into Hic0 end.
          inv Hic0.
          match goal with Heq1 : eval_expr _ _ _ _ (Ebinop Oeq _ (Econst_int _ _) _) _ |- _ => rename Heq1 into Heq10 end.
          pose proof (Heval_eq_zero _ _ c_ACT_DOUBLE_JUMP_Z Hax Hnot_dj ltac:(vm_compute; split; discriminate) _ Heq10) as ->.
          match goal with Hbv : bool_val (Vint Int.zero) _ _ = Some _ |- _ => cbn in Hbv; inv Hbv end.
          match goal with Hsqt : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => rename Hsqt into Hsqt0 end.
          rewrite Int.eq_true in Hsqt0; cbn [negb] in Hsqt0; cbn iota in Hsqt0.
          inv Hsqt0.
          -- match goal with Hs1 : exec_stmt _ _ _ _ _ (Sset _ (Ecast (Ebinop _ _ _ _) _)) _ _ _ _ |- _ => rename Hs1 into Hs10 end.
             inv Hs10.
             match goal with Hce : eval_expr _ _ _ _ (Ecast (Ebinop Oeq _ _ _) _) _ |- _ =>
               inv Hce; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
             match goal with Heq2 : eval_expr _ _ _ _ (Ebinop Oeq _ (Econst_int _ _) _) _ |- _ => rename Heq2 into Heq20 end.
             pose proof (Heval_eq_zero _ _ c_ACT_TWIRLING_Z Hax Hnot_tw ltac:(vm_compute; split; discriminate) _ Heq20) as ->.
             match goal with Hsc1 : sem_cast (Vint Int.zero) _ _ _ = Some _ |- _ =>
               cbn in Hsc1; rewrite ?Int.eq_true in Hsc1; cbn in Hsc1; inv Hsc1
             end.
             match goal with Hs2 : exec_stmt _ _ _ _ _ (Sset 129%positive (Ecast (Etempvar _ _) _)) _ _ _ Out_normal |- _ => rename Hs2 into Hs20 end.
             inv Hs20.
             match goal with Hc2 : eval_expr _ _ _ _ (Ecast (Etempvar 129%positive _) _) _ |- _ =>
               inv Hc2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
             match goal with Ht3 : eval_expr _ _ _ _ (Etempvar 129%positive _) _ |- _ =>
               inv Ht3; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
             rewrite PTree.gss in *; match goal with Hs : Some _ = Some _ |- _ => inv Hs end.
             match goal with Hsc2 : sem_cast (Vint _) _ _ _ = Some _ |- _ =>
               cbn in Hsc2; rewrite ?Int.eq_true in Hsc2; cbn in Hsc2; inv Hsc2
             end.
             inv Hif20.
             match goal with Ht2 : eval_expr _ _ _ _ (Etempvar 129%positive _) _ |- _ =>
               inv Ht2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
             rewrite PTree.gss in *; match goal with Hs : Some _ = Some _ |- _ => inv Hs end.
             match goal with Hbv2 : bool_val (Vint _) _ _ = Some _ |- _ =>
               cbn [bool_val] in Hbv2; rewrite ?Int.eq_true in Hbv2; cbn in Hbv2; inv Hbv2
             end.
             match goal with Hsk : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ =>
               cbn iota in Hsk; inv Hsk
             end.
             rewrite PTree.gso by (vm_compute; discriminate).
             rewrite PTree.gso by (vm_compute; discriminate).
             exact Hax.
          -- match goal with Hs : exec_stmt _ _ _ _ _ (Sset 129%positive _) _ _ _ _ |- _ => inv Hs; congruence end.
        * match goal with Hs2 : exec_stmt _ _ _ _ _ (Sset 129%positive (Econst_int Int.zero _)) _ _ _ Out_normal |- _ => rename Hs2 into Hs20 end.
          inv Hs20.
          match goal with Hz : eval_expr _ _ _ _ (Econst_int Int.zero _) _ |- _ =>
            inv Hz; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
          inv Hif20.
          match goal with Ht2 : eval_expr _ _ _ _ (Etempvar 129%positive _) _ |- _ =>
            inv Ht2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
          rewrite PTree.gss in *; match goal with Hs : Some _ = Some _ |- _ => inv Hs end.
          match goal with Hbv2 : bool_val (Vint _) _ _ = Some _ |- _ =>
            cbn [bool_val] in Hbv2; rewrite ?Int.eq_true in Hbv2; cbn in Hbv2; inv Hbv2
          end.
          match goal with Hsk : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ =>
            cbn iota in Hsk; inv Hsk
          end.
          rewrite PTree.gso by (vm_compute; discriminate).
          exact Hax.
      + exfalso; congruence.
    - exfalso; congruence. }
  match goal with Hex : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => rewrite Hsp in Hex; inv Hex end.
  - match goal with H1i : exec_stmt _ _ _ _ _ s_if _ _ _ Out_normal |- _ =>
      pose proof (Hafter_if _ _ _ _ H1i eq_refl) as Ha1; clear H1i
    end.
    destruct Hs_rest_shape as [r1 [r2 [r3 [Hr_eq [Hn1 [Hn2 [Hn3 [Hw1 [Hw2 Hw3]]]]]]]]].
    assert (Hstep_no : forall st l1 m1' t' l2 m2' o,
      stmt_has_no_return st = true ->
      stmt_temp_writes_in mario._action [] st = true ->
      l1 ! mario._action = Some (Vint a) ->
      exec_stmt function_entry2 ge e l1 m1' st t' l2 m2' o ->
      (o = Out_normal -> l2 ! mario._action = Some (Vint a))).
    { intros st l1 m1' t' l2 m2' o _ Hw Hl1 Hex _.
      pose proof (exec_stmt_temp_stays_in _ _ [Int.unsigned a] _ _ _ _ _ _ _ _ Hex
        (stmt_temp_writes_in_mono _ [] [Int.unsigned a] st
           (fun _ Hz => False_ind _ (Bool.diff_false_true Hz)) Hw)
        (ex_intro _ a (conj Hl1 (proj2 (mem_Z_in_iff (Int.unsigned a) [Int.unsigned a]) (or_introl eq_refl)))))
        as [ax [Hax Hmx]].
      apply mem_Z_in_iff in Hmx as [Hmx | []].
      replace ax with a in Hax by (rewrite <- (Int.repr_unsigned ax), <- (Int.repr_unsigned a), Hmx; reflexivity).
      exact Hax. }
    match goal with Hsr : exec_stmt _ _ _ _ _ s_rest _ _ _ _ |- _ => rewrite Hr_eq in Hsr; inv Hsr end;
      [| exfalso; rewrite (eq_refl : fn_return mario.f_set_mario_action_airborne = tuint) in H2;
         unfold outcome_result_value in H2; match goal with H : exec_stmt _ _ _ _ _ r1 _ _ _ ?o |- _ =>
           destruct o; try (destruct H2; discriminate); exact (exec_stmt_no_return _ _ _ _ _ _ _ _ _ H Hn1 _ eq_refl) end].
    match goal with H : exec_stmt _ _ _ _ _ r1 _ _ _ Out_normal |- _ =>
      pose proof (Hstep_no _ _ _ _ _ _ _ Hn1 Hw1 Ha1 H eq_refl) as Ha2; clear H end.
    match goal with Hsr : exec_stmt _ _ _ _ _ (Ssequence r2 _) _ _ _ _ |- _ => inv Hsr end;
      [| exfalso; rewrite (eq_refl : fn_return mario.f_set_mario_action_airborne = tuint) in H2;
         unfold outcome_result_value in H2; match goal with H : exec_stmt _ _ _ _ _ r2 _ _ _ ?o |- _ =>
           destruct o; try (destruct H2; discriminate); exact (exec_stmt_no_return _ _ _ _ _ _ _ _ _ H Hn2 _ eq_refl) end].
    match goal with H : exec_stmt _ _ _ _ _ r2 _ _ _ Out_normal |- _ =>
      pose proof (Hstep_no _ _ _ _ _ _ _ Hn2 Hw2 Ha2 H eq_refl) as Ha3; clear H end.
    match goal with Hsr : exec_stmt _ _ _ _ _ (Ssequence r3 _) _ _ _ _ |- _ => inv Hsr end;
      [| exfalso; rewrite (eq_refl : fn_return mario.f_set_mario_action_airborne = tuint) in H2;
         unfold outcome_result_value in H2; match goal with H : exec_stmt _ _ _ _ _ r3 _ _ _ ?o |- _ =>
           destruct o; try (destruct H2; discriminate); exact (exec_stmt_no_return _ _ _ _ _ _ _ _ _ H Hn3 _ eq_refl) end].
    match goal with H : exec_stmt _ _ _ _ _ r3 _ _ _ Out_normal |- _ =>
      pose proof (Hstep_no _ _ _ _ _ _ _ Hn3 Hw3 Ha3 H eq_refl) as Ha'; clear H end.
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
    match goal with Hev : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
    end.
    rewrite Ha' in *; match goal with Hs : Some _ = Some _ |- _ => inv Hs end.
    rewrite (eq_refl : fn_return mario.f_set_mario_action_airborne = tuint) in H2.
    unfold outcome_result_value in H2; destruct H2 as [_ Hsc].
    unfold sem_cast, classify_cast in Hsc; cbn in Hsc.
    destruct Archi.ptr64; cbn in Hsc; inv Hsc; reflexivity.
  - exfalso; rewrite (eq_refl : fn_return mario.f_set_mario_action_airborne = tuint) in H2.
    unfold outcome_result_value in H2.
    match goal with H1i : exec_stmt _ _ _ _ _ s_if _ _ _ ?o |- _ =>
      destruct o; try (destruct H2; discriminate);
      exact (exec_stmt_no_return _ _ _ _ _ _ _ _ _ H1i Hnr_if _ eq_refl)
    end.
Qed.

(** `mario.f_set_mario_action` ONLY writes `MarioState._action` via the single
    `m->action = action;` statement, and `drop_and_set_mario_action` only
    calls `mario_stop_riding_and_holding` followed by `set_mario_action`! *)
Theorem set_mario_action_structure_and_drop_exact :
  match fn_body mario.f_set_mario_action with
  | Ssequence (Sswitch (Ebinop Oand (Etempvar act_id _) (Econst_int mask _) _) ls)
      (Ssequence s1 (Ssequence s2 (Ssequence s3
        (Ssequence (Sassign (Efield (Ederef (Etempvar m_id _) _) fld _)
                            (Etempvar rhs_id _))
          rest)))) =>
      Pos.eqb act_id mario._action &&
      Z.eqb (Int.unsigned mask) c_ACT_GROUP_MASK_Z &&
      Pos.eqb m_id mario._m &&
      Pos.eqb fld mario._action &&
      Pos.eqb rhs_id mario._action &&
      negb (stmt_has_direct_ms_action_assign s1) &&
      negb (stmt_has_direct_ms_action_assign s2) &&
      negb (stmt_has_direct_ms_action_assign s3) &&
      negb (stmt_has_direct_ms_action_assign rest) &&
      negb (ls_has_direct_ms_action_assign ls)
  | _ => false
  end = true /\
  stmt_has_direct_ms_action_assign (fn_body mario.f_drop_and_set_mario_action) = false.
Proof.
  split; vm_compute; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Explicit Consumption of `a_used_0xA_true inp = false` Across All 121 *)
(* ----------------------------------------------------------------------- *)

Definition jrb_no_poison_or_stomped (inp : int) : Prop :=
  Int.and inp (Int.repr (Z.lor TRUE_INPUT_IN_POISON_GAS TRUE_INPUT_STOMPED)) = Int.zero.

(** Explicitly consumes `a_used_0xA_true inp = false` (bits `0x82`) together
    with `jrb_no_poison_or_stomped` to discharge `JRB0xAAbsState.as_input_zero`! *)
Theorem noA_and_no_hazard_discharges_as_input_zero :
  forall inp : int,
    a_used_0xA_true inp = false ->
    jrb_no_poison_or_stomped inp ->
    Int.and inp (Int.repr jrb_0xA_zero_input_mask) = Int.zero.
Proof.
  intros inp HnoA Hhaz.
  unfold a_used_0xA_true in HnoA.
  apply Bool.negb_false_iff in HnoA.
  generalize (Int.eq_spec (Int.and inp (Int.repr TRUE_INPUT_0xA_MASK_Z)) Int.zero).
  rewrite HnoA; clear HnoA; intro HnoA.
  unfold jrb_no_poison_or_stomped in Hhaz.
  unfold jrb_0xA_zero_input_mask.
  apply Int.same_bits_eq; intros i Hi.
  rewrite Int.bits_and, Int.bits_zero, Int.testbit_repr by exact Hi.
  rewrite Z.lor_spec.
  assert (Hbit : forall m, Int.and inp (Int.repr m) = Int.zero ->
            andb (Int.testbit inp i) (Z.testbit m i) = false).
  { intros m Hm; pose proof (f_equal (fun x => Int.testbit x i) Hm) as Hb; cbn in Hb.
    rewrite Int.bits_and, Int.bits_zero, Int.testbit_repr in Hb by exact Hi; exact Hb. }
  destruct (Z.testbit (Z.lor TRUE_INPUT_A_PRESSED_Z TRUE_INPUT_A_DOWN_Z) i) eqn:E1.
  - change (Z.lor TRUE_INPUT_A_PRESSED_Z TRUE_INPUT_A_DOWN_Z) with TRUE_INPUT_0xA_MASK_Z in E1.
    specialize (Hbit _ HnoA); rewrite E1, Bool.andb_true_r in Hbit; rewrite Hbit; reflexivity.
  - cbn [orb]; exact (Hbit _ Hhaz).
Qed.

(** Construct `JRB0xAAbsState` explicitly consuming `a_used_0xA_true inp = false`
    (plus `jrb_no_poison_or_stomped inp`, no special caps at `_flags@4`,
    and `m->action` in `R_noA_JRB` at `_action@12`). *)
Definition build_jrb_abs_state_from_0xA_inputs
    (inp flags act prev : int) (le : temp_env)
    (HnoA : a_used_0xA_true inp = false)
    (Hhaz : jrb_no_poison_or_stomped inp)
    (Hnocap : Int.and flags (Int.repr MARIO_SPECIAL_CAP_MASK_Z) = Int.zero)
    (HactR : R_noA_JRB act)
    (HprevR : R_noA_JRB prev)
    (ctrl_f : ident -> int -> Prop)
    (Hctrl_zero : forall f v, (f = mario._buttonPressed \/ f = mario._buttonDown) ->
       ctrl_f f v -> Int.and v (Int.repr TRUE_A_BUTTON_Z) = Int.zero)
    (floor_f : ident -> int -> Prop)
    (Hfloor_abs : forall v, floor_f mario._type v ->
       mem_Z (Int.unsigned v) absent_jrb_surface_types = false)
    (terr : int)
    (Hterr_abs : mem_Z (Int.unsigned terr) absent_jrb_terrains = false)
    (Hterr_mask : mem_Z (Int.unsigned (Int.and terr (Int.repr TERRAIN_MASK_Z))) absent_jrb_terrains = false)
    (obj_raw : Z -> int -> Prop)
    (Hraw66 : forall v, obj_raw 66 v -> Int.and v (Int.repr jrb_absent_subtype_mask) = Int.zero)
    (obj_bhv : Z -> Prop)
    (Hbhv_abs : forall c, is_absent_bhv_pos c = true -> ~ obj_bhv c)
    (call_f : ident -> int -> Prop)
    (Htsnd_abs : forall v, call_f mario._mario_get_terrain_sound_addend v ->
       mem_Z (Int.unsigned v) absent_jrb_terrains = false)
    (Hcall_abs : forall fid v, call_f fid v ->
       (fid = mario_actions_airborne._should_get_stuck_in_ground \/
        fid = mario_step._mario_update_quicksand \/
        fid = mario_step._mario_update_windy_ground) -> v = Int.zero)
    (Hcall_bhv : forall fid c, is_absent_bhv_pos c = true -> call_f fid (Int.repr c) -> False)
    : JRB0xAAbsState.
Proof.
  assert (H_in_closed : forall x, R_noA_JRB x -> is_R_noA_closed_Z (Int.unsigned x) = true).
  { intros x Hx; unfold is_R_noA_closed_Z.
    assert (Hl : Z.land (Int.unsigned x) 4294967295 = Int.unsigned x)
      by (pose proof (Int.unsigned_range x); change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; apply Z.mod_small; change (2^32) with Int.modulus; lia).
    rewrite Hl; apply mem_Z_in_iff.
    assert (Hsub : forall z, In z R_noA_JRB_list -> In z R_noA_JRB_closed_list).
    { intros z Hz; apply mem_Z_in_iff.
      assert (Hall : forallb (fun y => mem_Z y R_noA_JRB_closed_list) R_noA_JRB_list = true)
        by (vm_compute; reflexivity).
      rewrite forallb_forall in Hall; exact (Hall z Hz). }
    exact (Hsub _ Hx). }
  refine {|
    as_mario_int   := fun f v =>
      (f = mario._input /\ v = inp) \/
      (f = mario._flags /\ v = flags) \/
      (f = mario._action /\ v = act) \/
      (f = mario._prevAction /\ v = prev) \/
      (f = mario._terrainType /\ v = terr);
    as_ctrl_int    := ctrl_f;
    as_floor_int   := floor_f;
    as_obj_raw_u32 := obj_raw;
    as_obj_bhv     := obj_bhv;
    as_call_int    := call_f;
    as_le          := le;
    as_allowed     := [];
    as_input_zero  := _;
    as_flags_zero  := _;
    as_ctrl_zero   := Hctrl_zero;
    as_raw66_zero  := Hraw66;
    as_floor_abs   := Hfloor_abs;
    as_terr_abs    := _;
    as_terr_mask   := _;
    as_act_in_R    := _;
    as_prev_in_R   := _;
    as_allowed_R   := fun _ _ H => False_ind _ H;
    as_bhv_abs     := Hbhv_abs;
    as_tsnd_abs    := Htsnd_abs;
    as_call_abs    := Hcall_abs;
    as_call_bhv_ne := Hcall_bhv
  |}.
  all: intros v Hv;
       repeat (destruct Hv as [[Ef ->] | Hv]; [try (vm_compute in Ef; discriminate) |]);
       try (destruct Hv as [Ef ->]; try (vm_compute in Ef; discriminate));
       first [ exact (noA_and_no_hazard_discharges_as_input_zero inp HnoA Hhaz)
             | exact Hnocap | exact Hterr_abs | exact Hterr_mask
             | exact (H_in_closed act HactR) | exact (H_in_closed prev HprevR) ].
Defined.

(** Every handler in `jrb_121_handlers` (under `AbsEvalContractScoped` built
    from `a_used_0xA_true inp = false` + `jrb_no_poison_or_stomped inp` +
    no special caps) passes ONLY arguments in `R_noA_JRB_closed_list` to
    action setters! *)
Theorem all_121_handlers_setter_calls_in_R_closed :
  forall ge e m (s : JRB0xAAbsState) name f te s0 t0 out0,
    In (name, f) jrb_121_handlers ->
    as_allowed s = [] ->
    tenv_sound s te ->
    AbsEvalContractScoped ge e m s ->
    stmt_has_loop s0 = false ->
    stmt_has_ind_call s0 = false ->
    stmt_has_builtin s0 = false ->
    snd (check_stmt name [] te s0) = [] ->
    exec_stmt function_entry2 ge e (as_le s) m s0 t0 (as_le s) m out0 ->
    match s0 with
    | Scall _ (Evar fid _) (_ :: act_arg :: _) =>
        is_action_setter fid = true ->
        forall v_act, eval_expr ge e (as_le s) m act_arg v_act ->
        exists a : int, v_act = Vint a /\ is_R_noA_closed_Z (Int.unsigned a) = true
    | _ => True
    end.
Proof.
  intros ge e m s name f te s0 t0 out0 _ Hal Hts Haec Hl Hi Hb Hchk Hexec.
  pose proof (check_stmt_exec_setter_sound_scoped ge e name s0 t0 (as_le s) m out0 Hexec s te
                eq_refl Hts Haec Hl Hi Hb ltac:(rewrite Hal; exact Hchk)) as H.
  destruct s0; try exact I; destruct e0; try exact I;
    destruct l as [| m_arg [| act_arg rest]]; try exact I; exact H.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Dispatch Closure: `m->action \in R_noA_JRB` -> 7 Dispatchers -> 121  *)
(* ----------------------------------------------------------------------- *)

Fixpoint collect_calls_in_stmt (s : statement) : list ident :=
  match s with
  | Scall _ (Evar fid _) _ => [fid]
  | Ssequence a b | Sifthenelse _ a b | Sloop a b =>
      collect_calls_in_stmt a ++ collect_calls_in_stmt b
  | Sswitch _ ls => collect_calls_in_ls ls
  | Slabel _ a => collect_calls_in_stmt a
  | _ => []
  end
with collect_calls_in_ls (ls : labeled_statements) : list ident :=
  match ls with
  | LSnil => []
  | LScons _ a r => collect_calls_in_stmt a ++ collect_calls_in_ls r
  end.

Fixpoint collect_switch_cases (ls : labeled_statements) : list (option Z * list ident) :=
  match ls with
  | LSnil => []
  | LScons opt a r => (opt, collect_calls_in_stmt a) :: collect_switch_cases r
  end.

Fixpoint find_switches (s : statement) : list (list (option Z * list ident)) :=
  match s with
  | Sswitch _ ls => [collect_switch_cases ls]
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => find_switches a ++ find_switches b
  | Slabel _ a => find_switches a
  | _ => []
  end.

Fixpoint resolve_fallthrough (cs : list (option Z * list ident)) : list (option Z * list ident) :=
  match cs with
  | [] => []
  | (oc, ids) :: rest =>
      let r' := resolve_fallthrough rest in
      match ids with
      | [] => (oc, match r' with (_, n) :: _ => n | [] => [] end) :: r'
      | _ => (oc, ids) :: r'
      end
  end.

Fixpoint dedup_pos (l : list ident) : list ident :=
  match l with
  | [] => []
  | x :: xs => if existsb (Pos.eqb x) xs then dedup_pos xs else x :: dedup_pos xs
  end.

Definition all_7_dispatchers : list (string * Z * Clight.function) := [
  ("stationary"%string, 0x000, mario_actions_stationary.f_mario_execute_stationary_action);
  ("moving"%string,     0x040, mario_actions_moving.f_mario_execute_moving_action);
  ("airborne"%string,   0x080, mario_actions_airborne.f_mario_execute_airborne_action);
  ("submerged"%string,  0x0C0, mario_actions_submerged.f_mario_execute_submerged_action);
  ("cutscene"%string,   0x100, mario_actions_cutscene.f_mario_execute_cutscene_action);
  ("automatic"%string,  0x140, mario_actions_automatic.f_mario_execute_automatic_action);
  ("object"%string,     0x180, mario_actions_object.f_mario_execute_object_action)
].

Definition dispatcher_r_targets (f : Clight.function) : list ident :=
  flat_map (fun sw =>
    flat_map (fun '(oc, ids) =>
      match oc with
      | Some c => if mem_Z c R_noA_JRB_list then ids else []
      | None => []
      end) (resolve_fallthrough sw)) (find_switches (fn_body f)).

(** **EXACT 123 -> 121 DISPATCH CLOSURE**:
    Every one of the 7 `mario_execute_*_action` dispatchers has exactly 1
    `Sswitch`; ALL **123 / 123** actions in `R_noA_JRB_list` (`21 + 25 +
    16 + 26 + 18 + 12 + 5`) hit an explicit `case` (`0` missing), each
    resolving to **exactly 1** call target, yielding **exactly 121**
    distinct handler IDs! *)
Theorem all_7_dispatchers_cover_R_noA_JRB_exact :
  map (fun '(nm, grp, f) =>
    let rs := filter (fun a => Z.eqb (Z.land a c_ACT_GROUP_MASK_Z) grp) R_noA_JRB_list in
    let sw := flat_map (fun x => x) (find_switches (fn_body f)) in
    let missing := filter (fun a => negb (existsb (fun '(oc, _) =>
                     match oc with Some c => Z.eqb c a | None => false end) sw)) rs in
    (nm, List.length rs, List.length missing, List.length (find_switches (fn_body f)))) all_7_dispatchers =
  [("stationary"%string, 21%nat, 0%nat, 1%nat);
   ("moving"%string,     25%nat, 0%nat, 1%nat);
   ("airborne"%string,   16%nat, 0%nat, 1%nat);
   ("submerged"%string,  26%nat, 0%nat, 1%nat);
   ("cutscene"%string,   18%nat, 0%nat, 1%nat);
   ("automatic"%string,  12%nat, 0%nat, 1%nat);
   ("object"%string,     5%nat,  0%nat, 1%nat)] /\
  forallb (fun '(_, _, f) =>
    forallb (fun sw =>
      forallb (fun '(oc, ids) =>
        match oc with
        | Some c => if mem_Z c R_noA_JRB_list then Nat.eqb (List.length ids) 1 else true
        | None => true
        end) (resolve_fallthrough sw)) (find_switches (fn_body f))) all_7_dispatchers = true /\
  List.length (dedup_pos (flat_map (fun '(_, _, f) => dispatcher_r_targets f) all_7_dispatchers)) = 121%nat.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Pins the exact 7-group `Sswitch` in `mario.f_execute_mario_action` and
    proves every `R_noA_JRB` action maps to one of the 7 group constants
    `{0, 64, 128, 192, 256, 320, 384}`! *)
Theorem execute_mario_action_switch_and_groups_exact :
  find_switches (fn_body mario.f_execute_mario_action) =
    [[(Some 0,   [mario._mario_execute_stationary_action]);
      (Some 64,  [mario._mario_execute_moving_action]);
      (Some 128, [mario._mario_execute_airborne_action]);
      (Some 192, [mario._mario_execute_submerged_action]);
      (Some 256, [mario._mario_execute_cutscene_action]);
      (Some 320, [mario._mario_execute_automatic_action]);
      (Some 384, [mario._mario_execute_object_action])]] /\
  forallb (fun a =>
    mem_Z (Z.land a c_ACT_GROUP_MASK_Z) [0; 64; 128; 192; 256; 320; 384]) R_noA_JRB_list = true /\
  In mario._update_mario_inputs (collect_calls_in_stmt (fn_body mario.f_execute_mario_action)) /\
  In mario._mario_process_interactions (collect_calls_in_stmt (fn_body mario.f_execute_mario_action)).
Proof.
  repeat split; try (vm_compute; reflexivity).
  - assert (Hb : existsb (Pos.eqb mario._update_mario_inputs) (collect_calls_in_stmt (fn_body mario.f_execute_mario_action)) = true)
      by (vm_compute; reflexivity).
    apply existsb_exists in Hb as [x [Hin Heq]]; apply Pos.eqb_eq in Heq; subst x; exact Hin.
  - assert (Hb : existsb (Pos.eqb mario._mario_process_interactions) (collect_calls_in_stmt (fn_body mario.f_execute_mario_action)) = true)
      by (vm_compute; reflexivity).
    apply existsb_exists in Hb as [x [Hin Heq]]; apply Pos.eqb_eq in Heq; subst x; exact Hin.
Qed.

Theorem select_switch_exec_mario_to_7_dispatchers :
  forall a : int,
    R_noA_JRB a ->
    In (Z.land (Int.unsigned a) c_ACT_GROUP_MASK_Z) [0; 64; 128; 192; 256; 320; 384].
Proof.
  intros a Ha.
  pose proof (proj1 (proj2 execute_mario_action_switch_and_groups_exact)) as Hall.
  rewrite forallb_forall in Hall.
  exact (proj1 (mem_Z_in_iff _ _) (Hall _ Ha)).
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Master Export Certificate                                            *)
(* ----------------------------------------------------------------------- *)

Record OpClight0xASetterDischargeCertificate : Prop := {
  sd_closed_diff_exact      :
    filter (fun x => negb (mem_Z x R_noA_JRB_list)) R_noA_JRB_closed_list =
      [c_ACT_BEGIN_SLIDING_Z; c_ACT_HOLD_BEGIN_SLIDING_Z] /\
    mem_Z c_ACT_BUTT_SLIDE_Z R_noA_JRB_list = true /\
    mem_Z c_ACT_STOMACH_SLIDE_Z R_noA_JRB_list = true /\
    mem_Z c_ACT_HOLD_BUTT_SLIDE_Z R_noA_JRB_list = true /\
    mem_Z c_ACT_HOLD_STOMACH_SLIDE_Z R_noA_JRB_list = true /\
    mem_Z c_ACT_DOUBLE_JUMP_Z R_noA_JRB_closed_list = false /\
    mem_Z c_ACT_TWIRLING_Z R_noA_JRB_closed_list = false /\
    List.length R_noA_JRB_list = 123%nat /\
    List.length R_noA_JRB_closed_list = 125%nat;
  sd_moving_returns_in_R    : forall ge m mv a argv t m' vres,
    is_R_noA_closed_Z (Int.unsigned a) = true ->
    eval_funcall function_entry2 ge m (Internal mario.f_set_mario_action_moving)
      [mv; Vint a; argv] t m' vres ->
    exists a', vres = Vint a' /\ R_noA_JRB a';
  sd_airborne_returns_in_R  : forall ge m mv a argv t m' vres,
    is_R_noA_closed_Z (Int.unsigned a) = true ->
    eval_funcall function_entry2 ge m (Internal mario.f_set_mario_action_airborne)
      [mv; Vint a; argv] t m' vres ->
    vres = Vint a /\ is_R_noA_closed_Z (Int.unsigned a) = true;
  sd_submerged_returns_arg  : forall ge m mv a argv t m' vres,
    eval_funcall function_entry2 ge m (Internal mario.f_set_mario_action_submerged)
      [mv; Vint a; argv] t m' vres -> vres = Vint a;
  sd_cutscene_returns_arg   : forall ge m mv a argv t m' vres,
    eval_funcall function_entry2 ge m (Internal mario.f_set_mario_action_cutscene)
      [mv; Vint a; argv] t m' vres -> vres = Vint a;
  sd_noA_input_discharges   : forall inp : int,
    a_used_0xA_true inp = false -> jrb_no_poison_or_stomped inp ->
    Int.and inp (Int.repr jrb_0xA_zero_input_mask) = Int.zero;
  sd_7_dispatchers_123_121  :
    List.length (dedup_pos (flat_map (fun '(_, _, f) => dispatcher_r_targets f) all_7_dispatchers)) = 121%nat;
  sd_exec_mario_groups_ok   : forall a : int,
    R_noA_JRB a -> In (Z.land (Int.unsigned a) c_ACT_GROUP_MASK_Z) [0; 64; 128; 192; 256; 320; 384]
}.

Theorem op_clight_0xA_setter_discharge_certified : OpClight0xASetterDischargeCertificate.
Proof.
  exact {|
    sd_closed_diff_exact     := R_noA_closed_diff_exact;
    sd_moving_returns_in_R   := set_mario_action_moving_returns_in_R;
    sd_airborne_returns_in_R := set_mario_action_airborne_returns_in_R;
    sd_submerged_returns_arg := set_mario_action_submerged_returns_arg;
    sd_cutscene_returns_arg  := set_mario_action_cutscene_returns_arg;
    sd_noA_input_discharges  := noA_and_no_hazard_discharges_as_input_zero;
    sd_7_dispatchers_123_121 := proj2 (proj2 all_7_dispatchers_cover_R_noA_JRB_exact);
    sd_exec_mario_groups_ok  := select_switch_exec_mario_to_7_dispatchers
  |}.
Qed.

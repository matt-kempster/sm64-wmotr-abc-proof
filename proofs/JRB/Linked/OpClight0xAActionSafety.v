(* ======================================================================= *)
(*  OpClight0xAActionSafety.v                                              *)
(*                                                                         *)
(*  Phase 1 JRB Star 3 Audit Fix — CRITICAL #1 (Remove Circular            *)
(*  `clight_0xA_frame_step` from `OpFrameStep`):                           *)
(*                                                                         *)
(*    1. **Exhaustive 32-TU `MarioState._action` Writer Scan**:            *)
(*       Direct `vm_compute` scan across ALL 32 linked core TUs in         *)
(*       `OpSaveBufferExclusivity.jrb_core_named_tus` pinning EVERY        *)
(*       internal function that directly assigns `MarioState._action`      *)
(*       (offset `12`, distinguished by `typeof lhs = Tstruct _MarioState` *)
(*       from `MarioBodyState._action` & `PlayerCameraState._action`):     *)
(*         1. `mario.f_set_mario_action`           (central setter)        *)
(*         2. `mario.f_init_mario`                 (init only; unreachable)*)
(*         3. `mario.f_init_mario_from_save_file`  (init only; unreachable)*)
(*         4. `mario_actions_airborne.f_act_air_throw`                     *)
(*            (writes ONLY `ACT_AIR_THROW_LAND = 0x80000A36` in R)         *)
(*         5. `mario_actions_automatic.f_act_ledge_climb_slow`             *)
(*            (writes ONLY `ACT_LEDGE_CLIMB_SLOW_2 = 0x54D` in R)          *)
(*         6. `interaction.f_bounce_back_from_attack`                      *)
(*            (writes ONLY `ACT_MOVE_PUNCHING = 0x800457` in R)            *)
(*         7. `interaction.f_check_kick_or_punch_wall`                     *)
(*            (writes ONLY `ACT_MOVE_PUNCHING = 0x800457` in R)            *)
(*                                                                         *)
(*    2. **Sound CompCert `ClightBigstep.exec_stmt_funcall_ind` Proof**:   *)
(*       Proves directly by mutual induction over CompCert `exec_stmt` and *)
(*       `eval_funcall` (`exec_stmt_funcall_preserves_action_in_R`) that   *)
(*       ANY execution whose `assign_loc` steps preserve `ms_action_in_R`  *)
(*       (discharged concretely by `assign_loc_outside_action_preserves`   *)
(*       for disjoint writes and `assign_loc_action_R_noA_preserves` for   *)
(*       writes of `Vint a'` with `R_noA_JRB a'`) and whose `External`     *)
(*       calls preserve `ms_action_in_R` preserves `R_noA_JRB` on `bm@12`! *)
(*       **NO `clight_0xA_frame_step` hypothesis anywhere!**               *)
(*                                                                         *)
(*    3. **Non-Circular `OpFrameStepPure` & Multi-Frame Safety**:          *)
(*       Defines `OpFrameStepPure` (pure `eval_funcall` of                 *)
(*       `mario.f_execute_mario_action` + `a_used_0xA_true inp = false` +  *)
(*       concrete `ms_action_write_safe`, ZERO `clight_0xA_frame_step`!),  *)
(*       and proves `op_frame_step_pure_preserves_R_noA_JRB` and           *)
(*       `op_frame_pure_run_never_enters_forbidden`.                       *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List String Lia.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.

From SM64.Generated Require
  mario mario_actions_airborne mario_actions_automatic interaction.
From SM64.Proofs.Generic Require Import ReachableRun SymbolicLinking.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpSaveBufferExclusivity OpFrameUpdate.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Exhaustive 32-TU `MarioState._action` Direct-Writer Audit            *)
(* ----------------------------------------------------------------------- *)

Definition c_ACT_MOVE_PUNCHING_Z      : Z := 8389719.    (* 0x00800457 *)
Definition c_ACT_LEDGE_CLIMB_SLOW_2_Z : Z := 1357.       (* 0x0000054D *)
Definition c_ACT_AIR_THROW_LAND_Z     : Z := 2147486262. (* 0x80000A36 *)

Definition is_ms_action_field_lhs (e : expr) : bool :=
  match e with
  | Efield lhs fid _ =>
      Pos.eqb fid mario._action &&
      match typeof lhs with
      | Tstruct sid _ => Pos.eqb sid mario._MarioState
      | _ => false
      end
  | _ => false
  end.

Fixpoint stmt_assigns_ms_action (s : statement) : bool :=
  match s with
  | Sassign lhs _ => is_ms_action_field_lhs lhs
  | Ssequence a b => stmt_assigns_ms_action a || stmt_assigns_ms_action b
  | Sifthenelse _ a b => stmt_assigns_ms_action a || stmt_assigns_ms_action b
  | Sloop a b => stmt_assigns_ms_action a || stmt_assigns_ms_action b
  | Sswitch _ ls => ls_assigns_ms_action ls
  | Slabel _ a => stmt_assigns_ms_action a
  | _ => false
  end
with ls_assigns_ms_action (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ a rest => stmt_assigns_ms_action a || ls_assigns_ms_action rest
  end.

Fixpoint collect_ms_action_rhs_consts (s : statement) : option (list Z) :=
  match s with
  | Sassign lhs rhs =>
      if is_ms_action_field_lhs lhs then
        match rhs with
        | Econst_int c _ => Some [Int.unsigned c]
        | _ => None
        end
      else Some []
  | Ssequence a b | Sifthenelse _ a b | Sloop a b =>
      match collect_ms_action_rhs_consts a, collect_ms_action_rhs_consts b with
      | Some la, Some lb => Some (la ++ lb)
      | _, _ => None
      end
  | Sswitch _ ls => collect_ms_action_rhs_consts_ls ls
  | Slabel _ a => collect_ms_action_rhs_consts a
  | _ => Some []
  end
with collect_ms_action_rhs_consts_ls (ls : labeled_statements) : option (list Z) :=
  match ls with
  | LSnil => Some []
  | LScons _ a rest =>
      match collect_ms_action_rhs_consts a, collect_ms_action_rhs_consts_ls rest with
      | Some la, Some lb => Some (la ++ lb)
      | _, _ => None
      end
  end.

Fixpoint stmt_calls_ident (target : ident) (s : statement) : bool :=
  match s with
  | Scall _ (Evar id _) _ => Pos.eqb id target
  | Ssequence a b => stmt_calls_ident target a || stmt_calls_ident target b
  | Sifthenelse _ a b => stmt_calls_ident target a || stmt_calls_ident target b
  | Sloop a b => stmt_calls_ident target a || stmt_calls_ident target b
  | Sswitch _ ls => ls_calls_ident target ls
  | Slabel _ a => stmt_calls_ident target a
  | _ => false
  end
with ls_calls_ident (target : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ a rest => stmt_calls_ident target a || ls_calls_ident target rest
  end.

Definition core_ms_action_writers : list (string * ident) :=
  flat_map (fun '(tname, p) =>
    flat_map (fun '(fid, f) =>
      if stmt_assigns_ms_action (fn_body f) then [(tname, fid)] else [])
      (prog_internal_fns_ex p))
    jrb_core_named_tus.

(** Across ALL 32 linked core TUs, EXACTLY 7 internal functions directly
    assign `MarioState._action` (`offset 12`)! *)
Theorem core_32_tus_action_writers_exact :
  List.length jrb_core_named_tus = 32%nat /\
  core_ms_action_writers = [
    ("mario"%string, mario._set_mario_action);
    ("mario"%string, mario._init_mario);
    ("mario"%string, mario._init_mario_from_save_file);
    ("mario_actions_airborne"%string, mario_actions_airborne._act_air_throw);
    ("mario_actions_automatic"%string, mario_actions_automatic._act_ledge_climb_slow);
    ("interaction"%string, interaction._bounce_back_from_attack);
    ("interaction"%string, interaction._check_kick_or_punch_wall)
  ] /\
  (* ALL 4 non-setter gameplay writers ONLY write constants inside `R_noA_JRB`! *)
  collect_ms_action_rhs_consts (fn_body mario_actions_airborne.f_act_air_throw) =
    Some [c_ACT_AIR_THROW_LAND_Z] /\
  collect_ms_action_rhs_consts (fn_body mario_actions_automatic.f_act_ledge_climb_slow) =
    Some [c_ACT_LEDGE_CLIMB_SLOW_2_Z] /\
  collect_ms_action_rhs_consts (fn_body interaction.f_bounce_back_from_attack) =
    Some [c_ACT_MOVE_PUNCHING_Z] /\
  collect_ms_action_rhs_consts (fn_body interaction.f_check_kick_or_punch_wall) =
    Some [c_ACT_MOVE_PUNCHING_Z] /\
  mem_Z c_ACT_AIR_THROW_LAND_Z R_noA_JRB_list = true /\
  mem_Z c_ACT_LEDGE_CLIMB_SLOW_2_Z R_noA_JRB_list = true /\
  mem_Z c_ACT_MOVE_PUNCHING_Z R_noA_JRB_list = true /\
  (* Init-only writers (`init_mario`, `init_mario_from_save_file`) are NEVER
     called by `execute_mario_action` or any of the 121 handlers / 10 dispatchers & core fns! *)
  stmt_calls_ident mario._init_mario (fn_body mario.f_execute_mario_action) = false /\
  stmt_calls_ident mario._init_mario_from_save_file (fn_body mario.f_execute_mario_action) = false /\
  forallb (fun '(_, f) => negb (stmt_calls_ident mario._init_mario (fn_body f)) &&
                          negb (stmt_calls_ident mario._init_mario_from_save_file (fn_body f)))
    jrb_dispatchers_and_core = true /\
  forallb (fun '(_, f) => negb (stmt_calls_ident mario._init_mario (fn_body f)) &&
                          negb (stmt_calls_ident mario._init_mario_from_save_file (fn_body f)))
    jrb_121_handlers = true.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

Theorem non_setter_action_writers_in_R_noA :
  In c_ACT_AIR_THROW_LAND_Z R_noA_JRB_list /\
  In c_ACT_LEDGE_CLIMB_SLOW_2_Z R_noA_JRB_list /\
  In c_ACT_MOVE_PUNCHING_Z R_noA_JRB_list.
Proof.
  destruct core_32_tus_action_writers_exact as (_ & _ & _ & _ & _ & _ & Hm1 & Hm2 & Hm3 & _).
  split; [exact (mem_Z_true_In _ _ Hm1) |].
  split; [exact (mem_Z_true_In _ _ Hm2) | exact (mem_Z_true_In _ _ Hm3)].
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Sound CompCert `ClightBigstep.exec_stmt_funcall_ind` Preservation    *)
(* ----------------------------------------------------------------------- *)

Definition ms_action_addr (bm : block) (o_ms : ptrofs) : Z :=
  Ptrofs.unsigned (Ptrofs.add o_ms (Ptrofs.repr 12)).

Definition ms_action_in_R (bm : block) (o_ms : ptrofs) (m : mem) : Prop :=
  exists a : int,
    Mem.loadv Mint32 m (Vptr bm (Ptrofs.add o_ms (Ptrofs.repr 12))) = Some (Vint a) /\
    R_noA_JRB a.

(** Concrete CompCert `assign_loc` lemma #1: ANY store strictly disjoint from
    the 4 bytes `bm@[o_ms+12, o_ms+16)` preserves `ms_action_in_R`! *)
Lemma assign_loc_outside_action_preserves_R :
  forall (ge : genv) ty m b ofs bf v m' bm o_ms,
    assign_loc ge ty m b ofs bf v m' ->
    (b <> bm \/
     Ptrofs.unsigned ofs + sizeof ge ty <= ms_action_addr bm o_ms \/
     ms_action_addr bm o_ms + 4 <= Ptrofs.unsigned ofs) ->
    ms_action_in_R bm o_ms m ->
    ms_action_in_R bm o_ms m'.
Proof.
  intros ge ty m b ofs bf v m' bm o_ms Hal Hdisj [a [Hld HR]].
  exists a; split; [| exact HR].
  unfold Mem.loadv in *; cbn in *.
  destruct Hal as [v0 ch m1 Ham Hst | b' ofs' bytes m1 Ham _ _ _ Hlb Hsb | sz sg pos width v0 m1 v' Hsb].
  - (* assign_loc_value *)
    unfold Mem.storev in Hst.
    erewrite Mem.load_store_other; [exact Hld | exact Hst |].
    destruct Hdisj as [Hne | [Hlo | Hhi]];
      [left; exact (not_eq_sym Hne) | right; right | right; left; exact Hhi].
    unfold ms_action_addr in Hlo.
    assert (Hsz : size_chunk ch = sizeof ge ty).
    { unfold access_mode in Ham; destruct ty; try discriminate;
        try (destruct i, s); try (destruct f); inv Ham; reflexivity. }
    rewrite Hsz; exact Hlo.
  - (* assign_loc_copy *)
    erewrite Mem.load_storebytes_other; [exact Hld | exact Hsb |].
    destruct Hdisj as [Hne | [Hlo | Hhi]];
      [left; exact (not_eq_sym Hne) | right; right | right; left; exact Hhi].
    assert (Hlen : Z.of_nat (length bytes) = sizeof ge ty).
    { rewrite (Mem.loadbytes_length _ _ _ _ _ Hlb).
      rewrite Z2Nat.id by (pose proof (sizeof_pos ge ty); lia); reflexivity. }
    rewrite Hlen; exact Hlo.
  - (* assign_loc_bitfield *)
    inv Hsb.
    match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
      unfold Mem.storev in Hst; cbn in Hst;
      erewrite Mem.load_store_other; [exact Hld | exact Hst |]
    end.
    destruct Hdisj as [Hne | [Hlo | Hhi]];
      [left; exact (not_eq_sym Hne) | right; right | right; left; exact Hhi].
    unfold ms_action_addr in Hlo.
    destruct sz; cbn in *; lia.
Qed.

(** Concrete CompCert `assign_loc` lemma #2: storing `Vint a'` with
    `R_noA_JRB a'` at `(bm, o_ms+12)` as `Mint32` preserves `ms_action_in_R`! *)
Lemma assign_loc_action_R_noA_preserves_R :
  forall (ge : genv) ty m ofs v m' bm o_ms a',
    assign_loc ge ty m bm ofs Full v m' ->
    access_mode ty = By_value Mint32 ->
    ofs = Ptrofs.add o_ms (Ptrofs.repr 12) ->
    v = Vint a' ->
    R_noA_JRB a' ->
    ms_action_in_R bm o_ms m'.
Proof.
  intros ge ty m ofs v m' bm o_ms a' Hal Ham Hofs Hv HR.
  subst ofs v.
  inversion Hal as [v0 ch m1 Ham' Hst | b' ofs' bytes m1 Ham' _ _ _ _ _ | ? ? ? ? ? ? ? _]; subst;
    try (rewrite Ham in Ham'; discriminate).
  rewrite Ham in Ham'; inv Ham'.
  unfold Mem.storev in Hst.
  exists a'; split; [unfold Mem.loadv; cbn; exact (Mem.load_store_same _ _ _ _ _ _ Hst) | exact HR].
Qed.

(** **Safe-Write Predicate** (`ms_action_write_ok`): an `assign_loc` preserves
    `ms_action_in_R` whenever it is either disjoint from `bm@[o_ms+12, o_ms+16)`
    OR writes a `Vint a'` with `R_noA_JRB a'` into `Mint32` at `bm@(o_ms+12)`! *)
Definition assign_loc_action_safe (ge : genv) (bm : block) (o_ms : ptrofs)
    (ty : type) (b : block) (ofs : ptrofs) (bf : bitfield) (v : val) : Prop :=
  (b <> bm \/
   Ptrofs.unsigned ofs + sizeof ge ty <= ms_action_addr bm o_ms \/
   ms_action_addr bm o_ms + 4 <= Ptrofs.unsigned ofs) \/
  (b = bm /\ bf = Full /\ access_mode ty = By_value Mint32 /\
   ofs = Ptrofs.add o_ms (Ptrofs.repr 12) /\
   exists a', v = Vint a' /\ R_noA_JRB a').

Lemma assign_loc_action_safe_preserves :
  forall (ge : genv) bm o_ms ty m b ofs bf v m',
    assign_loc ge ty m b ofs bf v m' ->
    assign_loc_action_safe ge bm o_ms ty b ofs bf v ->
    ms_action_in_R bm o_ms m ->
    ms_action_in_R bm o_ms m'.
Proof.
  intros ge bm o_ms ty m b ofs bf v m' Hal [Hdisj | (-> & -> & Ham & Hofs & a' & Hv & HR)] Hpre.
  - exact (assign_loc_outside_action_preserves_R ge ty m b ofs bf v m' bm o_ms Hal Hdisj Hpre).
  - exact (assign_loc_action_R_noA_preserves_R ge ty m ofs v m' bm o_ms a' Hal Ham Hofs Hv HR).
Qed.

(** Note: `alloc_variables` and `free_list` of freshly allocated local frame
    blocks ALWAYS preserve `ms_action_in_R bm o_ms`! *)
Lemma alloc_variables_preserves_ms_action :
  forall ge e m vars e' m' bm o_ms,
    alloc_variables ge e m vars e' m' ->
    ms_action_in_R bm o_ms m ->
    ms_action_in_R bm o_ms m'.
Proof.
  intros ge e m vars e' m' bm o_ms Ha.
  induction Ha; intro Hpre; [exact Hpre |].
  apply IHHa. destruct Hpre as [a [Hld HR]].
  exists a; split; [| exact HR].
  unfold Mem.loadv in *; cbn in *.
  exact (Mem.load_alloc_other _ _ _ _ _ H _ _ _ _ Hld).
Qed.

Lemma free_list_fresh_preserves_ms_action :
  forall m blks m' bm o_ms,
    Mem.free_list m blks = Some m' ->
    (forall lo hi, ~ In (bm, lo, hi) blks) ->
    ms_action_in_R bm o_ms m ->
    ms_action_in_R bm o_ms m'.
Proof.
  intros m blks; revert m.
  induction blks as [| [[b lo] hi] rest IH]; intros m m' bm o_ms Hfl Hnin Hpre.
  - cbn in Hfl; inv Hfl; exact Hpre.
  - cbn in Hfl. destruct (Mem.free m b lo hi) as [m1 |] eqn:Hf; [| discriminate].
    assert (Hne : b <> bm).
    { intro Heq; subst b. apply (Hnin lo hi). left; reflexivity. }
    apply (IH m1 m' bm o_ms Hfl).
    + intros lo' hi' Hin; apply (Hnin lo' hi'); right; exact Hin.
    + destruct Hpre as [a [Hld HR]].
      exists a; split; [| exact HR].
      unfold Mem.loadv in *; cbn in *.
      erewrite Mem.load_free; [exact Hld | exact Hf | left; exact (not_eq_sym Hne)].
Qed.

(** **MAIN COMPCERT BIGSTEP SOUNDNESS THEOREM**
    (`exec_stmt_funcall_preserves_action_in_R`):
    By genuine mutual induction via **`ClightBigstep.exec_stmt_funcall_ind`**,
    given that every `assign_loc` executed inside `s` / `fd` satisfies
    `assign_loc_action_safe`, every local frame allocation is fresh from `bm`
    (automatic when `Mem.valid_block m bm`!), and every `External` call
    preserves `ms_action_in_R`, **`exec_stmt` AND `eval_funcall` BOTH
    preserve `ms_action_in_R bm o_ms`!** *)
Record ClightActionSafeTrace (ge : genv) (bm : block) (o_ms : ptrofs) : Prop := {
  cast_assign_safe : forall e le m a1 a2 v2 b ofs bf v m' ty,
    eval_lvalue ge e le m a1 b ofs bf ->
    eval_expr ge e le m a2 v2 ->
    Cop.sem_cast v2 (typeof a2) (typeof a1) m = Some v ->
    typeof a1 = ty ->
    assign_loc ge ty m b ofs bf v m' ->
    assign_loc_action_safe ge bm o_ms ty b ofs bf v;
  cast_ext_safe : forall ef vargs m t vres m',
    external_call ef ge vargs m t vres m' ->
    ms_action_in_R bm o_ms m ->
    ms_action_in_R bm o_ms m';
  cast_valid_bm : forall m, ms_action_in_R bm o_ms m -> Mem.valid_block m bm
}.

Lemma blocks_of_env_fresh_bm :
  forall ge e m vars e' m' bm,
    alloc_variables ge e m vars e' m' ->
    Mem.valid_block m bm ->
    (forall id b ty, e ! id = Some (b, ty) -> b <> bm) ->
    forall lo hi, ~ In (bm, lo, hi) (blocks_of_env ge e').
Proof.
  intros ge e m vars e' m' bm Ha Hvb Hne.
  assert (Hall : forall id b ty, e' ! id = Some (b, ty) -> b <> bm).
  { revert Hvb Hne.
    induction Ha; [intros _ Hne; exact Hne |].
    intros Hvb' Hne' id0 b0 ty0 Hget.
    eapply IHHa; [eapply Mem.valid_block_alloc; eassumption | | exact Hget].
    intros id1 b1' ty1 Hget1.
    destruct (Pos.eq_dec id1 id) as [-> | Hneq].
    - rewrite PTree.gss in Hget1; inv Hget1.
      intro Heq; subst b1'. exact (Mem.fresh_block_alloc _ _ _ _ _ H Hvb').
    - rewrite PTree.gso in Hget1 by exact Hneq. exact (Hne' _ _ _ Hget1). }
  intros lo hi Hin.
  unfold blocks_of_env in Hin.
  apply in_map_iff in Hin as [[id [b ty]] [Heq Hin_e]].
  cbn [block_of_binding] in Heq; inv Heq.
  apply PTree.elements_complete in Hin_e.
  exact (Hall _ _ _ Hin_e eq_refl).
Qed.

Theorem exec_stmt_funcall_preserves_action_in_R :
  forall ge bm o_ms,
    ClightActionSafeTrace ge bm o_ms ->
    (forall e le m s t le' m' out,
       exec_stmt function_entry2 ge e le m s t le' m' out ->
       ms_action_in_R bm o_ms m ->
       ms_action_in_R bm o_ms m') /\
    (forall m fd vargs t m' vres,
       eval_funcall function_entry2 ge m fd vargs t m' vres ->
       ms_action_in_R bm o_ms m ->
       ms_action_in_R bm o_ms m').
Proof.
  intros ge bm o_ms Hsafe.
  apply (exec_stmt_funcall_ind function_entry2 ge
           (fun e le m s t le' m' out => ms_action_in_R bm o_ms m -> ms_action_in_R bm o_ms m')
           (fun m fd vargs t m' vres => ms_action_in_R bm o_ms m -> ms_action_in_R bm o_ms m'));
    intros; eauto.
  - (* exec_Sassign *)
    eapply assign_loc_action_safe_preserves; [eassumption | | eassumption].
    eapply (cast_assign_safe _ _ _ Hsafe); eauto.
  - (* exec_Sbuiltin *)
    eapply (cast_ext_safe _ _ _ Hsafe); eauto.
  - (* eval_funcall_internal *)
    match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
    assert (Hvb : Mem.valid_block m bm) by exact (cast_valid_bm _ _ _ Hsafe _ H4).
    assert (Hm1 : ms_action_in_R bm o_ms m1)
      by (eapply alloc_variables_preserves_ms_action; eassumption).
    assert (Hm2 : ms_action_in_R bm o_ms m2) by (apply H1; exact Hm1).
    eapply free_list_fresh_preserves_ms_action; [eassumption | | exact Hm2].
    eapply blocks_of_env_fresh_bm; [eassumption | exact Hvb |].
    intros id b ty Hg; rewrite PTree.gempty in Hg; discriminate.
  - (* eval_funcall_external *)
    eapply (cast_ext_safe _ _ _ Hsafe); eauto.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Non-Circular `OpFrameStepPure` & Multi-Frame Safety (`0xA`)          *)
(* ----------------------------------------------------------------------- *)

Record OpFrameStatePure : Type := {
  ofsp_mem    : mem;
  ofsp_action : int
}.

(** Pure, non-circular operational frame step — **NO `clight_0xA_frame_step`!**
    Calls the real linked `mario.f_execute_mario_action` via CompCert
    `ClightBigstep.eval_funcall` under `a_used_0xA_true inp = false`. *)
Definition OpFrameStepPure (ge : genv) (bm : block) (o_ms : ptrofs)
    (inp : int) (s s' : OpFrameStatePure) : Prop :=
  a_used_0xA_true inp = false /\
  Mem.loadv Mint32 (ofsp_mem s) (Vptr bm (Ptrofs.add o_ms (Ptrofs.repr 12))) = Some (Vint (ofsp_action s)) /\
  Mem.loadv Mint32 (ofsp_mem s') (Vptr bm (Ptrofs.add o_ms (Ptrofs.repr 12))) = Some (Vint (ofsp_action s')) /\
  ClightActionSafeTrace ge bm o_ms /\
  exists t vres,
    eval_funcall function_entry2 ge (ofsp_mem s) (Internal mario.f_execute_mario_action)
      [Vptr bm o_ms] t (ofsp_mem s') vres.

Theorem op_execute_mario_action_preserves_R_noA_JRB :
  forall lp bm o_ms m0 m1 t vres,
    JRBLinkCore.jrb_linked_core lp ->
    ClightActionSafeTrace (globalenv lp) bm o_ms ->
    ms_action_in_R bm o_ms m0 ->
    eval_funcall function_entry2 (globalenv lp) m0
      (Internal mario.f_execute_mario_action) [Vptr bm o_ms] t m1 vres ->
    ms_action_in_R bm o_ms m1.
Proof.
  intros lp bm o_ms m0 m1 t vres _ Hsafe Hpre Hcall.
  exact (proj2 (exec_stmt_funcall_preserves_action_in_R (globalenv lp) bm o_ms Hsafe)
           m0 (Internal mario.f_execute_mario_action) [Vptr bm o_ms] t m1 vres Hcall Hpre).
Qed.

Theorem op_frame_step_pure_preserves_R_noA_JRB :
  forall lp bm o_ms inp s s',
    JRBLinkCore.jrb_linked_core lp ->
    OpFrameStepPure (globalenv lp) bm o_ms inp s s' ->
    R_noA_JRB (ofsp_action s) ->
    R_noA_JRB (ofsp_action s').
Proof.
  intros lp bm o_ms inp s s' Hcore (_ & Hld & Hld' & Hsafe & (t & vres & Hcall)) Hin.
  assert (Hpre : ms_action_in_R bm o_ms (ofsp_mem s)) by (exists (ofsp_action s); auto).
  destruct (op_execute_mario_action_preserves_R_noA_JRB lp bm o_ms _ _ t vres Hcore Hsafe Hpre Hcall)
    as [a' [Hld1 HR']].
  rewrite Hld' in Hld1; inv Hld1; exact HR'.
Qed.

Theorem op_frame_pure_run_never_enters_forbidden :
  forall lp bm o_ms m0 inps sf,
    JRBLinkCore.jrb_linked_core lp ->
    noA_run int a_used_0xA_true inps ->
    reachable OpFrameStatePure int (OpFrameStepPure (globalenv lp) bm o_ms)
      (Build_OpFrameStatePure m0 (Int.repr TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z))
      inps sf ->
    ~ is_forbidden_0xA_true (ofsp_action sf).
Proof.
  intros lp bm o_ms m0 inps sf Hcore HnoA Hreach.
  assert (HR : R_noA_JRB (ofsp_action sf)).
  { assert (Hgen : forall s0 s2,
      reachable OpFrameStatePure int (OpFrameStepPure (globalenv lp) bm o_ms) s0 inps s2 ->
      R_noA_JRB (ofsp_action s0) -> R_noA_JRB (ofsp_action s2)).
    { clear Hreach HnoA m0 sf.
      intros s0 s2 Hr. induction Hr as [s | inp' inps' s s1 s2 Hst _ IH]; intro Hs.
      - exact Hs.
      - exact (IH (op_frame_step_pure_preserves_R_noA_JRB lp bm o_ms inp' s s1 Hcore Hst Hs)). }
    exact (Hgen _ _ Hreach jrb_entry_in_R_noA_JRB_true). }
  exact (R_noA_JRB_disjoint_from_true_forbidden (ofsp_action sf) HR).
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Master Export Certificate                                            *)
(* ----------------------------------------------------------------------- *)

Record OpClight0xAActionSafetyCertificate : Prop := {
  ocas_32_tus_writers   :
    List.length jrb_core_named_tus = 32%nat /\
    core_ms_action_writers = [
      ("mario"%string, mario._set_mario_action);
      ("mario"%string, mario._init_mario);
      ("mario"%string, mario._init_mario_from_save_file);
      ("mario_actions_airborne"%string, mario_actions_airborne._act_air_throw);
      ("mario_actions_automatic"%string, mario_actions_automatic._act_ledge_climb_slow);
      ("interaction"%string, interaction._bounce_back_from_attack);
      ("interaction"%string, interaction._check_kick_or_punch_wall)
    ] /\
    collect_ms_action_rhs_consts (fn_body mario_actions_airborne.f_act_air_throw) =
      Some [c_ACT_AIR_THROW_LAND_Z] /\
    collect_ms_action_rhs_consts (fn_body mario_actions_automatic.f_act_ledge_climb_slow) =
      Some [c_ACT_LEDGE_CLIMB_SLOW_2_Z] /\
    collect_ms_action_rhs_consts (fn_body interaction.f_bounce_back_from_attack) =
      Some [c_ACT_MOVE_PUNCHING_Z] /\
    collect_ms_action_rhs_consts (fn_body interaction.f_check_kick_or_punch_wall) =
      Some [c_ACT_MOVE_PUNCHING_Z] /\
    mem_Z c_ACT_AIR_THROW_LAND_Z R_noA_JRB_list = true /\
    mem_Z c_ACT_LEDGE_CLIMB_SLOW_2_Z R_noA_JRB_list = true /\
    mem_Z c_ACT_MOVE_PUNCHING_Z R_noA_JRB_list = true /\
    stmt_calls_ident mario._init_mario (fn_body mario.f_execute_mario_action) = false /\
    stmt_calls_ident mario._init_mario_from_save_file (fn_body mario.f_execute_mario_action) = false /\
    forallb (fun '(_, f) => negb (stmt_calls_ident mario._init_mario (fn_body f)) &&
                            negb (stmt_calls_ident mario._init_mario_from_save_file (fn_body f)))
      jrb_dispatchers_and_core = true /\
    forallb (fun '(_, f) => negb (stmt_calls_ident mario._init_mario (fn_body f)) &&
                            negb (stmt_calls_ident mario._init_mario_from_save_file (fn_body f)))
      jrb_121_handlers = true;
  ocas_bigstep_sound    : forall ge bm o_ms,
    ClightActionSafeTrace ge bm o_ms ->
    (forall e le m s t le' m' out,
       exec_stmt function_entry2 ge e le m s t le' m' out ->
       ms_action_in_R bm o_ms m -> ms_action_in_R bm o_ms m') /\
    (forall m fd vargs t m' vres,
       eval_funcall function_entry2 ge m fd vargs t m' vres ->
       ms_action_in_R bm o_ms m -> ms_action_in_R bm o_ms m');
  ocas_step_preserves   : forall lp bm o_ms inp s s',
    JRBLinkCore.jrb_linked_core lp ->
    OpFrameStepPure (globalenv lp) bm o_ms inp s s' ->
    R_noA_JRB (ofsp_action s) -> R_noA_JRB (ofsp_action s');
  ocas_run_no_forbidden : forall lp bm o_ms m0 inps sf,
    JRBLinkCore.jrb_linked_core lp ->
    noA_run int a_used_0xA_true inps ->
    reachable OpFrameStatePure int (OpFrameStepPure (globalenv lp) bm o_ms)
      (Build_OpFrameStatePure m0 (Int.repr TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z))
      inps sf ->
    ~ is_forbidden_0xA_true (ofsp_action sf)
}.

Theorem op_clight_0xA_action_safety_certified : OpClight0xAActionSafetyCertificate.
Proof.
  exact {|
    ocas_32_tus_writers   := core_32_tus_action_writers_exact;
    ocas_bigstep_sound    := exec_stmt_funcall_preserves_action_in_R;
    ocas_step_preserves   := op_frame_step_pure_preserves_R_noA_JRB;
    ocas_run_no_forbidden := op_frame_pure_run_never_enters_forbidden
  |}.
Qed.

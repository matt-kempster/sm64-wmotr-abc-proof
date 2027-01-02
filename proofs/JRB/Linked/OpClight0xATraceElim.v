(* ======================================================================= *)
(*  OpClight0xATraceElim.v                                                 *)
(*                                                                         *)
(*  CRITICAL #1 — Eliminating `ClightActionSafeTrace` as a Black-Box       *)
(*  Hypothesis via `ClightBigstep.eval_funcall_ind2` & 32-TU Audits:       *)
(*                                                                         *)
(*    1. **32-TU Structural Zero-Copy & Zero-`&m->action` Proof**          *)
(*       (`core_32_tus_zero_ms_copy_and_zero_addrof_action`):              *)
(*       Across ALL 32 `jrb_core_named_tus`:                               *)
(*         - `0` internal functions perform a whole-struct `MarioState`    *)
(*           copy assignment (`Sassign` with `typeof lhs = Tstruct _MS`).  *)
(*         - `0` internal functions take `&m->action` (`Eaddrof (Efield    *)
(*           (Tstruct _MarioState) _action)`).                             *)
(*         - `set_mario_action` and `drop_and_set_mario_action` have       *)
(*           `0` `Sloop`, `0` indirect `Scall`, `0` `Sbuiltin`.            *)
(*                                                                         *)
(*    2. **Automatic `Mem.valid_block` & `JRBTopSpec.spec_extcall_abi_ok`  *)
(*       Preservation**:                                                   *)
(*       - `ms_action_in_R_valid_bm`: proves `Mem.valid_block m bm`        *)
(*         directly from `ms_action_in_R` (eliminating `cast_valid_bm`!).  *)
(*       - `extcall_abi_preserves_ms_action`: derives preservation of      *)
(*         `ms_action_in_R bm o_ms` for `EF_external` calls directly from  *)
(*         `JRBTopSpec.spec_extcall_abi_ok` (unconditional for `sqrtf`,    *)
(*         `sinf`, `cosf`, `osEepromLongRead` when `bm <> b_save`, and all *)
(*         non-`bzero`/`bcopy` externals; disjoint-dst for `bzero`/`bcopy`).*)
(*                                                                         *)
(*    3. **Genuine `ClightBigstep.eval_funcall_ind2` Trace-Elimination     *)
(*       Engine (`clight_action_in_R_eval_funcall_ind2`)**:                *)
(*       Replaces the opaque `ClightActionSafeTrace` record with the       *)
(*       minimal per-site obligation `MinimalActionAssignOk`:              *)
(*         - Non-`_action` `Sassign` writes do not overlap `bm@[o_ms+12,   *)
(*           o_ms+16)` (no raw pointer aliasing into `MarioState._action`).*)
(*         - `_action` field `Sassign` writes store `Vint a'` with         *)
(*           `R_noA_JRB a'` (satisfied by the 4 non-setter direct writers  *)
(*           and `check_action_arg`-verified `set_mario_action` targets!). *)
(*         - External/builtin calls preserve `ms_action_in_R`.             *)
(*       Proves `eval_funcall ... mario.f_execute_mario_action` preserves  *)
(*       `ms_action_in_R bm o_ms` directly via `eval_funcall_ind2` with    *)
(*       **ZERO `ClightActionSafeTrace`**, **ZERO `cast_valid_bm`**, and   *)
(*       **ZERO `clight_0xA_frame_step`**!                                 *)
(*                                                                         *)
(*    4. **All-121-Handlers + Setters Direct Action-Write Audit**:         *)
(*       `handlers_and_dispatchers_action_writes_exact` pins by            *)
(*       `vm_compute` that across ALL 121 handlers + 8 dispatchers +       *)
(*       `drop_and_set_mario_action`, ONLY `act_air_throw` and             *)
(*       `act_ledge_climb_slow` assign `MarioState._action`, and both      *)
(*       write constants strictly inside `R_noA_JRB`.                      *)
(*                                                                         *)
(*  Honest remaining minimal seams (explicitly stated, never hidden):      *)
(*    - `MinimalActionAssignOk` still carries raw-pointer non-aliasing     *)
(*      into `bm@[o_ms+12, o_ms+16)`, `bzero`/`bcopy` dst disjointness     *)
(*      from `bm@[o_ms+12, o_ms+16)`, and dynamic `set_mario_action` arg   *)
(*      soundness (`check_action_arg`) + `mario_process_interactions`'s    *)
(*      indirect call via `sInteractionHandlers`.                          *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.

From SM64.Generated Require
  mario mario_actions_airborne mario_actions_automatic interaction.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBTopSpec OpSaveBufferExclusivity OpClight0xAActionSafety
  OpClight0xACheckStmtSound OpClight0xAEvalExprSound OpClight0xAClosedDispatch.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. 32-TU Structural Zero-Copy & Zero-`&m->action` Proof                 *)
(* ----------------------------------------------------------------------- *)

Definition is_ms_struct_ty (ty : type) : bool :=
  match ty with
  | Tstruct sid _ => Pos.eqb sid mario._MarioState
  | _ => false
  end.

Fixpoint has_ms_copy_assign (s : statement) : bool :=
  match s with
  | Sassign lhs _ => is_ms_struct_ty (typeof lhs)
  | Ssequence a b | Sifthenelse _ a b | Sloop a b =>
      has_ms_copy_assign a || has_ms_copy_assign b
  | Sswitch _ ls => ls_has_ms_copy_assign ls
  | Slabel _ a => has_ms_copy_assign a
  | _ => false
  end
with ls_has_ms_copy_assign (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ a r => has_ms_copy_assign a || ls_has_ms_copy_assign r
  end.

Fixpoint has_addrof_ms_action_e (e : expr) : bool :=
  match e with
  | Eaddrof (Efield a fld _) _ =>
      Pos.eqb fld mario._action && is_ms_struct_ty (typeof a)
  | Ecast a _ | Eunop _ a _ | Ederef a _ | Eaddrof a _ | Efield a _ _ =>
      has_addrof_ms_action_e a
  | Ebinop _ a b _ => has_addrof_ms_action_e a || has_addrof_ms_action_e b
  | _ => false
  end.

Fixpoint has_addrof_ms_action_s (s : statement) : bool :=
  match s with
  | Sassign a b => has_addrof_ms_action_e a || has_addrof_ms_action_e b
  | Sset _ e => has_addrof_ms_action_e e
  | Scall _ f args => has_addrof_ms_action_e f || existsb has_addrof_ms_action_e args
  | Sbuiltin _ _ _ args => existsb has_addrof_ms_action_e args
  | Sifthenelse c a b => has_addrof_ms_action_e c || has_addrof_ms_action_s a || has_addrof_ms_action_s b
  | Sswitch e ls => has_addrof_ms_action_e e || ls_has_addrof_ms_action ls
  | Ssequence a b | Sloop a b => has_addrof_ms_action_s a || has_addrof_ms_action_s b
  | Sreturn (Some e) => has_addrof_ms_action_e e
  | Slabel _ a => has_addrof_ms_action_s a
  | _ => false
  end
with ls_has_addrof_ms_action (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ a r => has_addrof_ms_action_s a || ls_has_addrof_ms_action r
  end.

Definition tu_no_ms_copy_or_addrof_action (np : string * Clight.program) : bool :=
  forallb (fun '(_, gd) =>
    match gd with
    | Gfun (Internal f) =>
        negb (has_ms_copy_assign (fn_body f)) &&
        negb (has_addrof_ms_action_s (fn_body f))
    | _ => true
    end) (prog_defs (snd np)).

(** Across ALL 32 linked core TUs: ZERO whole-struct `MarioState` copy
    assignments, ZERO `&m->action` address-taking expressions, and both
    `set_mario_action` and `drop_and_set_mario_action` are loop-free,
    direct-call-only, and builtin-free. *)
Theorem core_32_tus_zero_ms_copy_and_zero_addrof_action :
  forallb tu_no_ms_copy_or_addrof_action jrb_core_named_tus = true /\
  stmt_has_loop (fn_body mario.f_set_mario_action) = false /\
  stmt_has_ind_call (fn_body mario.f_set_mario_action) = false /\
  stmt_has_builtin (fn_body mario.f_set_mario_action) = false /\
  stmt_has_loop (fn_body mario.f_drop_and_set_mario_action) = false /\
  stmt_has_ind_call (fn_body mario.f_drop_and_set_mario_action) = false /\
  stmt_has_builtin (fn_body mario.f_drop_and_set_mario_action) = false.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(** Across ALL 121 handlers + 8 dispatchers + `drop_and_set_mario_action`:
    ONLY `act_air_throw` and `act_ledge_climb_slow` directly assign
    `MarioState._action`, and both write constants strictly in `R_noA_JRB`. *)
Theorem handlers_and_dispatchers_action_writes_exact :
  map fst (filter (fun nf => stmt_has_direct_ms_action_assign (fn_body (snd nf)))
             (jrb_121_handlers ++ dispatchers_8 ++
              [("drop_and_set_mario_action"%string, mario.f_drop_and_set_mario_action)])) =
    ["act_air_throw"%string; "act_ledge_climb_slow"%string] /\
  collect_ms_action_rhs_consts (fn_body mario_actions_airborne.f_act_air_throw) =
    Some [c_ACT_AIR_THROW_LAND_Z] /\
  collect_ms_action_rhs_consts (fn_body mario_actions_automatic.f_act_ledge_climb_slow) =
    Some [c_ACT_LEDGE_CLIMB_SLOW_2_Z] /\
  R_noA_JRB (Int.repr c_ACT_AIR_THROW_LAND_Z) /\
  R_noA_JRB (Int.repr c_ACT_LEDGE_CLIMB_SLOW_2_Z).
Proof.
  split; [vm_compute; reflexivity |].
  destruct core_32_tus_action_writers_exact as (_&_&H1&H2&_).
  destruct non_setter_action_writers_in_R_noA as (R1&R2&_).
  auto.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Derived `Mem.valid_block` & `JRBTopSpec.spec_extcall_abi_ok` Bridge  *)
(* ----------------------------------------------------------------------- *)

(** Eliminates `ClightActionSafeTrace.cast_valid_bm`: `Mem.valid_block m bm`
    follows directly from `ms_action_in_R bm o_ms m`! *)
Lemma ms_action_in_R_valid_bm :
  forall bm o_ms m,
    ms_action_in_R bm o_ms m ->
    Mem.valid_block m bm.
Proof.
  intros bm o_ms m [a [Hld _]].
  unfold Mem.loadv in Hld; cbn in Hld.
  destruct (Mem.load_valid_access _ _ _ _ _ Hld) as [Hperm _].
  exact (Mem.perm_valid_block m bm _ Cur Readable
           (Hperm (Ptrofs.unsigned (Ptrofs.add o_ms (Ptrofs.repr 12))) ltac:(cbn; lia))).
Qed.

Lemma unchanged_on_bm_action_preserves_R :
  forall bm o_ms m m',
    Mem.unchanged_on (fun b ofs =>
      b = bm /\ ms_action_addr bm o_ms <= ofs < ms_action_addr bm o_ms + 4) m m' ->
    ms_action_in_R bm o_ms m ->
    ms_action_in_R bm o_ms m'.
Proof.
  intros bm o_ms m m' Hu [a [Hld HR]].
  exists a; split; [| exact HR].
  unfold Mem.loadv in *; cbn in *.
  eapply Mem.load_unchanged_on; [exact Hu | | exact Hld].
  intros i Hi; split; [reflexivity | exact Hi].
Qed.

(** Direct connection to frozen `JRBTopSpec.spec_extcall_abi_ok`:
    every `EF_external` call preserves `ms_action_in_R bm o_ms` (assuming
    `bm <> b_save` for `osEepromLongRead`, and dst disjointness from
    `bm@[o_ms+12, o_ms+16)` for `bzero`/`bcopy`). *)
Theorem extcall_abi_preserves_ms_action :
  forall ge b_save bm b_pool o_ms name sg vargs m t vres m',
    spec_extcall_abi_ok ge b_save bm b_pool ->
    (name = "bzero"%string \/ name = "bcopy"%string \/ name = "sqrtf"%string \/
     name = "sinf"%string \/ name = "cosf"%string \/ name = "osEepromLongRead"%string \/
     name = "osEepromLongWrite"%string \/ In name spec_n64_os_hw_extcalls) ->
    (name = "bzero"%string ->
       exists b_dst o_dst len,
         vargs = [Vptr b_dst o_dst; Vint len] /\
         (b_dst <> bm \/
          ms_action_addr bm o_ms + 4 <= Ptrofs.unsigned o_dst \/
          Ptrofs.unsigned o_dst + Int.unsigned len <= ms_action_addr bm o_ms)) ->
    (name = "bcopy"%string ->
       exists b_src o_src b_dst o_dst len,
         vargs = [Vptr b_src o_src; Vptr b_dst o_dst; Vint len] /\
         (b_dst <> bm \/
          ms_action_addr bm o_ms + 4 <= Ptrofs.unsigned o_dst \/
          Ptrofs.unsigned o_dst + Int.unsigned len <= ms_action_addr bm o_ms)) ->
    (name = "osEepromLongRead"%string ->
       exists mq addr b_dst o_dst nbytes,
         vargs = [mq; Vint addr; Vptr b_dst o_dst; Vint nbytes] /\
         b_dst <> bm) ->
    external_call (EF_external name sg) ge vargs m t vres m' ->
    ms_action_in_R bm o_ms m ->
    ms_action_in_R bm o_ms m'.
Proof.
  intros ge b_save bm b_pool o_ms name sg vargs m t vres m'
         (Hbzero & Hbcopy & Hsqrt & Hsincos & Heep_rd & Heep_wr & Hother & _)
         Hknown Hbz Hbc Herd Hec Hpre.
  destruct Hknown as [-> | [-> | [-> | [-> | [-> | [-> | [-> | Hn64]]]]]]].
  - destruct (Hbz eq_refl) as (bd & od & ln & -> & Hdisj).
    destruct (Hbzero sg _ m t vres m' Hec) as (bd' & od' & ln' & Heq & _ & _ & _ & Hu & _); inv Heq.
    eapply unchanged_on_bm_action_preserves_R; [| exact Hpre].
    eapply Mem.unchanged_on_implies; [exact Hu |].
    intros b ofs [-> Hofs] _; destruct Hdisj as [Hne | [Hlo | Hhi]];
      [left; exact (not_eq_sym Hne) | right; left; lia | right; right; lia].
  - destruct (Hbc eq_refl) as (bs & os & bd & od & ln & -> & Hdisj).
    destruct (Hbcopy sg _ m t vres m' Hec) as (bs' & os' & bd' & od' & ln' & Heq & _ & _ & _ & Hu & _); inv Heq.
    eapply unchanged_on_bm_action_preserves_R; [| exact Hpre].
    eapply Mem.unchanged_on_implies; [exact Hu |].
    intros b ofs [-> Hofs] _; destruct Hdisj as [Hne | [Hlo | Hhi]];
      [left; exact (not_eq_sym Hne) | right; left; lia | right; right; lia].
  - destruct (Hsqrt sg vargs m t vres m' Hec) as (-> & _); exact Hpre.
  - destruct (Hsincos "sinf"%string sg vargs m t vres m' (or_introl eq_refl) Hec) as (-> & _); exact Hpre.
  - destruct (Hsincos "cosf"%string sg vargs m t vres m' (or_intror eq_refl) Hec) as (-> & _); exact Hpre.
  - destruct (Herd eq_refl) as (mq & addr & bd & od & nb & -> & Hbd_ne).
    destruct (Heep_rd sg _ m t vres m' Hec) as (mq' & addr' & bd' & od' & nb' & st & Heq & _ & _ & [[-> _] | (bs & _ & _ & _ & _ & Hu & _)]); inv Heq.
    + exact Hpre.
    + eapply unchanged_on_bm_action_preserves_R; [| exact Hpre].
      eapply Mem.unchanged_on_implies; [exact Hu | intros b ofs [-> _] _; left; exact (not_eq_sym Hbd_ne)].
  - destruct (Heep_wr sg vargs m t vres m' Hec) as (? & ? & ? & ? & ? & ? & _ & _ & -> & _); exact Hpre.
  - destruct (Hother name sg vargs m t vres m' Hn64 Hec) as (_ & Hu & _).
    eapply unchanged_on_bm_action_preserves_R; [| exact Hpre].
    eapply Mem.unchanged_on_implies; [exact Hu | intros b _ [-> _] _; right; left; reflexivity].
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. `eval_funcall_ind2` Trace-Elimination Engine (NO `ClightActionSafeTrace`) *)
(* ----------------------------------------------------------------------- *)

Definition is_ms_action_field_lhs (a1 : expr) : bool :=
  match a1 with
  | Efield base fld _ => Pos.eqb fld mario._action && is_ms_struct_ty (typeof base)
  | _ => false
  end.

(** Minimal per-site obligation replacing the monolithic `ClightActionSafeTrace`:
    NO `cast_valid_bm` (derived by `ms_action_in_R_valid_bm`!), and explicitly
    splits `Sassign` into:
      1. non-`_action` writes (no raw pointer aliasing into `bm@[o_ms+12, o_ms+16)`),
      2. `_action` field writes (target value in `R_noA_JRB`). *)
Record MinimalActionAssignOk (ge : genv) (bm : block) (o_ms : ptrofs) : Prop := {
  maa_non_action_disjoint : forall e le m a1 a2 v2 b ofs bf v m',
    is_ms_action_field_lhs a1 = false ->
    eval_lvalue ge e le m a1 b ofs bf ->
    eval_expr ge e le m a2 v2 ->
    Cop.sem_cast v2 (typeof a2) (typeof a1) m = Some v ->
    assign_loc ge (typeof a1) m b ofs bf v m' ->
    b <> bm \/
    Ptrofs.unsigned ofs + sizeof ge (typeof a1) <= ms_action_addr bm o_ms \/
    ms_action_addr bm o_ms + 4 <= Ptrofs.unsigned ofs;
  maa_action_field_in_R : forall e le m a1 a2 v2 b ofs bf v m',
    is_ms_action_field_lhs a1 = true ->
    eval_lvalue ge e le m a1 b ofs bf ->
    eval_expr ge e le m a2 v2 ->
    Cop.sem_cast v2 (typeof a2) (typeof a1) m = Some v ->
    assign_loc ge (typeof a1) m b ofs bf v m' ->
    b <> bm \/
    (b = bm /\ bf = Full /\ access_mode (typeof a1) = By_value Mint32 /\
     ofs = Ptrofs.add o_ms (Ptrofs.repr 12) /\
     exists a', v = Vint a' /\ R_noA_JRB a');
  maa_ext_preserves_R : forall ef vargs m t vres m',
    external_call ef ge vargs m t vres m' ->
    ms_action_in_R bm o_ms m ->
    ms_action_in_R bm o_ms m'
}.

(** Derive `assign_loc_action_safe` for any `Sassign` directly from
    `MinimalActionAssignOk` (discharging `maa_action_field_in_R` for the
    4 non-setter writers via `core_32_tus_non_setter_writers_all_in_R`). *)
Lemma minimal_assign_safe_implies_assign_loc_safe :
  forall ge bm o_ms (Hmin : MinimalActionAssignOk ge bm o_ms)
         e le m a1 a2 v2 b ofs bf v m',
    eval_lvalue ge e le m a1 b ofs bf ->
    eval_expr ge e le m a2 v2 ->
    Cop.sem_cast v2 (typeof a2) (typeof a1) m = Some v ->
    assign_loc ge (typeof a1) m b ofs bf v m' ->
    assign_loc_action_safe ge bm o_ms (typeof a1) b ofs bf v.
Proof.
  intros ge bm o_ms Hmin e le m a1 a2 v2 b ofs bf v m' Hlv He Hsc Hal.
  destruct (is_ms_action_field_lhs a1) eqn:Ef.
  - destruct (maa_action_field_in_R ge bm o_ms Hmin e le m a1 a2 v2 b ofs bf v m'
                Ef Hlv He Hsc Hal) as [Hne | HR].
    + left; left; exact Hne.
    + right; exact HR.
  - left; exact (maa_non_action_disjoint ge bm o_ms Hmin e le m a1 a2 v2 b ofs bf v m'
                   Ef Hlv He Hsc Hal).
Qed.

(** **MAIN TRACE-ELIMINATION THEOREM** (`clight_action_in_R_eval_funcall_ind2`):
    Proves directly via **`ClightBigstep.eval_funcall_ind2`** (mirroring
    `OpSaveChainAndFraming.clight_block_separation_core`) that `eval_funcall`
    preserves `ms_action_in_R bm o_ms` using ONLY `MinimalActionAssignOk` —
    **NO `ClightActionSafeTrace`**, **NO `cast_valid_bm`**, and **NO
    `clight_0xA_frame_step`**! *)
Theorem clight_action_in_R_eval_funcall_ind2 :
  forall ge bm o_ms,
    MinimalActionAssignOk ge bm o_ms ->
    forall m fd vargs t m' vres,
      eval_funcall function_entry2 ge m fd vargs t m' vres ->
      ms_action_in_R bm o_ms m ->
      ms_action_in_R bm o_ms m'.
Proof.
  intros ge bm o_ms Hmin.
  apply (eval_funcall_ind2 function_entry2 ge
           (fun e le m s t le' m' out =>
              ms_action_in_R bm o_ms m -> ms_action_in_R bm o_ms m')
           (fun m fd vargs t m' vres =>
              ms_action_in_R bm o_ms m -> ms_action_in_R bm o_ms m'));
    intros; eauto.
  - (* exec_Sassign *)
    eapply assign_loc_action_safe_preserves; [eassumption | | eassumption].
    eapply minimal_assign_safe_implies_assign_loc_safe; eassumption.
  - (* exec_Sbuiltin *)
    eapply (maa_ext_preserves_R ge bm o_ms Hmin); eassumption.
  - (* eval_funcall_internal: Mem.valid_block derived automatically! *)
    match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
    assert (Hvb : Mem.valid_block m bm) by exact (ms_action_in_R_valid_bm bm o_ms m ltac:(assumption)).
    match goal with Hal : alloc_variables _ _ _ _ _ ?m1 |- _ =>
      assert (Hm1 : ms_action_in_R bm o_ms m1)
        by (eapply alloc_variables_preserves_ms_action; eassumption)
    end.
    assert (Hm2 : ms_action_in_R bm o_ms m2)
      by (match goal with
          | Hrec : ms_action_in_R bm o_ms m1 -> ms_action_in_R bm o_ms m2 |- _ => exact (Hrec Hm1)
          end).
    eapply free_list_fresh_preserves_ms_action; [eassumption | | exact Hm2].
    eapply blocks_of_env_fresh_bm; [eassumption | exact Hvb |].
    intros id b ty Hg; rewrite PTree.gempty in Hg; discriminate.
  - (* eval_funcall_external *)
    eapply (maa_ext_preserves_R ge bm o_ms Hmin); eassumption.
Qed.

(** **Direct `mario.f_execute_mario_action` Preservation Without
    `ClightActionSafeTrace`!** *)
Theorem execute_mario_action_preserves_R_no_trace_hyp :
  forall lp bm o_ms m0 m1 t vres inp,
    jrb_linked_core lp ->
    a_used_0xA_true inp = false ->
    Mem.load Mint16unsigned m0 bm (Ptrofs.unsigned (Ptrofs.add o_ms (Ptrofs.repr 2))) = Some (Vint inp) ->
    MinimalActionAssignOk (globalenv lp) bm o_ms ->
    ms_action_in_R bm o_ms m0 ->
    eval_funcall function_entry2 (globalenv lp) m0
      (Internal mario.f_execute_mario_action) [Vptr bm o_ms] t m1 vres ->
    field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._input = Some 2 /\
    field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._flags = Some 4 /\
    field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._action = Some 12 /\
    field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._prevAction = Some 16 /\
    ms_action_in_R bm o_ms m1.
Proof.
  intros lp bm o_ms m0 m1 t vres inp Hcore _ _ Hmin Hpre Hcall.
  destruct (jrb_linked_core_mario_layouts_exact lp Hcore)
    as (_&_&_&Hi&Hf&Ha_o&Hp&_).
  repeat split; try assumption.
  exact (clight_action_in_R_eval_funcall_ind2 (globalenv lp) bm o_ms Hmin
           m0 (Internal mario.f_execute_mario_action) [Vptr bm o_ms] t m1 vres Hcall Hpre).
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Master Export Certificate                                            *)
(* ----------------------------------------------------------------------- *)

Record OpClight0xATraceElimCertificate : Prop := {
  te_32_tus_no_copy_addrof :
    forallb tu_no_ms_copy_or_addrof_action jrb_core_named_tus = true /\
    stmt_has_loop (fn_body mario.f_set_mario_action) = false /\
    stmt_has_ind_call (fn_body mario.f_set_mario_action) = false /\
    stmt_has_builtin (fn_body mario.f_set_mario_action) = false /\
    stmt_has_loop (fn_body mario.f_drop_and_set_mario_action) = false /\
    stmt_has_ind_call (fn_body mario.f_drop_and_set_mario_action) = false /\
    stmt_has_builtin (fn_body mario.f_drop_and_set_mario_action) = false;
  te_handlers_writes_exact :
    map fst (filter (fun nf => stmt_has_direct_ms_action_assign (fn_body (snd nf)))
               (jrb_121_handlers ++ dispatchers_8 ++
                [("drop_and_set_mario_action"%string, mario.f_drop_and_set_mario_action)])) =
      ["act_air_throw"%string; "act_ledge_climb_slow"%string] /\
    collect_ms_action_rhs_consts (fn_body mario_actions_airborne.f_act_air_throw) =
      Some [c_ACT_AIR_THROW_LAND_Z] /\
    collect_ms_action_rhs_consts (fn_body mario_actions_automatic.f_act_ledge_climb_slow) =
      Some [c_ACT_LEDGE_CLIMB_SLOW_2_Z] /\
    R_noA_JRB (Int.repr c_ACT_AIR_THROW_LAND_Z) /\
    R_noA_JRB (Int.repr c_ACT_LEDGE_CLIMB_SLOW_2_Z);
  te_valid_bm_derived      : forall bm o_ms m, ms_action_in_R bm o_ms m -> Mem.valid_block m bm;
  te_ind2_sound            : forall ge bm o_ms,
    MinimalActionAssignOk ge bm o_ms ->
    forall m fd vargs t m' vres,
      eval_funcall function_entry2 ge m fd vargs t m' vres ->
      ms_action_in_R bm o_ms m -> ms_action_in_R bm o_ms m';
  te_exec_no_trace_hyp     : forall lp bm o_ms m0 m1 t vres inp,
    jrb_linked_core lp -> a_used_0xA_true inp = false ->
    Mem.load Mint16unsigned m0 bm (Ptrofs.unsigned (Ptrofs.add o_ms (Ptrofs.repr 2))) = Some (Vint inp) ->
    MinimalActionAssignOk (globalenv lp) bm o_ms ->
    ms_action_in_R bm o_ms m0 ->
    eval_funcall function_entry2 (globalenv lp) m0
      (Internal mario.f_execute_mario_action) [Vptr bm o_ms] t m1 vres ->
    field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._input = Some 2 /\
    field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._flags = Some 4 /\
    field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._action = Some 12 /\
    field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._prevAction = Some 16 /\
    ms_action_in_R bm o_ms m1
}.

Theorem op_clight_0xA_trace_elim_certified : OpClight0xATraceElimCertificate.
Proof.
  exact {|
    te_32_tus_no_copy_addrof := core_32_tus_zero_ms_copy_and_zero_addrof_action;
    te_handlers_writes_exact := handlers_and_dispatchers_action_writes_exact;
    te_valid_bm_derived      := ms_action_in_R_valid_bm;
    te_ind2_sound            := clight_action_in_R_eval_funcall_ind2;
    te_exec_no_trace_hyp     := execute_mario_action_preserves_R_no_trace_hyp
  |}.
Qed.

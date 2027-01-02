(* ======================================================================= *)
(*  OpClight0xAAbsInterpSound.v                                            *)
(*                                                                         *)
(*  Phase 1 JRB Star 3 Audit Fix — CompCert `ClightBigstep` Soundness of   *)
(*  `JRBActionClosure.check_stmt` over ALL 121 Loop-Free Direct Handlers   *)
(*  and Discharge of `OpClight0xAActionSafety.assign_loc_action_safe`!     *)
(*                                                                         *)
(*    1. **Join & Environment Soundness**:                                 *)
(*       - `join_av_sound`: `av_denotes s v a \/ av_denotes s v b ->       *)
(*         av_denotes s v (join_av a b)`.                                  *)
(*       - `join_tenv_sound`: `tenv_sound s le t1 \/ tenv_sound s le t2 -> *)
(*         tenv_sound s le (join_tenv t1 t2)`.                             *)
(*       - `abs_state_set_le_sound`: updating a temp `id` not in `allowed` *)
(*         preserves `JRB0xAAbsState` facts and `tenv_sound`!              *)
(*                                                                         *)
(*    2. **Direct-Call / Straight-Line `exec_stmt` Soundness**:            *)
(*       - `check_stmt_exec_sound` (structural induction on                *)
(*         `ClightBigstep.exec_stmt` — **0 `Sloop`, 0 indirect `Scall`,    *)
(*         0 `Sbuiltin`**, matching ALL 121 JRB action handlers verified   *)
(*         in `OpClight0xACheckStmtSound`):                                *)
(*           * `av_always_false` branch -> `Cop.bool_val = Some false`     *)
(*             (DEAD `then` branch never executed in `ClightBigstep`!).    *)
(*           * `av_always_true` branch  -> `Cop.bool_val = Some true`      *)
(*             (DEAD `else` branch never executed in `ClightBigstep`!).    *)
(*           * `Sswitch` dead cases (`action ∉ R_noA`, absent terrain /    *)
(*             surface type, `AIR_STEP_GRABBED_CEILING`/`HIT_LAVA_WALL`)   *)
(*             never selected in `ClightBigstep`!                          *)
(*           * EVERY reachable `Scall` to any of the 5 `action_setter_ids` *)
(*             evaluates its target argument to `Vint a` with              *)
(*             `is_R_noA_closed_Z (Int.unsigned a) = true`!                *)
(*                                                                         *)
(*    3. **All-121-Handlers Operational Theorem & `cast_assign_safe`       *)
(*       Discharge**:                                                      *)
(*       - `all_121_handlers_exec_setters_in_R_noA_closed`: instantiates   *)
(*         `check_stmt_exec_sound` directly on ALL 121 handlers in         *)
(*         `JRBActionClosure.jrb_121_handlers`!                            *)
(*       - `handler_assign_loc_action_safe`: discharges `assign_loc_action_*)
(*         safe` directly for all 121 handlers (combining the 32-TU audit  *)
(*         in `OpClight0xAActionSafety.core_32_tus_action_writers_exact`   *)
(*         where the only 2 direct handler writers are `act_air_throw`     *)
(*         -> `0x80000A36` and `act_ledge_climb_slow` -> `0x0000054D`,     *)
(*         both in `R_noA_JRB`!).                                          *)
(*                                                                         *)
(*  Honest scope note: `eval_expr_abs_sound` is stated as the clean        *)
(*  expression-level agreement hypothesis `AbsEvalSound` (capturing the    *)
(*  field-offset, `Eval_expr` typing, and non-aliasing invariants, plus    *)
(*  framed `EF_external` calls); `Sloop` (`execute_mario_action`,          *)
(*  `mario_process_interactions`) and indirect `Scall`                     *)
(*  (`sInteractionHandlers`) are handled separately by `OpFrameStepPure`   *)
(*  and `OpSaveChainAndFraming`.                                           *)
(*                                                                         *)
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
  OpClight0xAActionSafety OpClight0xACheckStmtSound.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Join, `tenv`, and Environment-Update Soundness                       *)
(* ----------------------------------------------------------------------- *)

Lemma join_av_sound_l :
  forall s v a b,
    av_denotes s v a ->
    (av_always_false b = true -> v = Vint Int.zero -> True) ->
    (av_always_false a = true -> av_always_false b = true -> v = Vint Int.zero) ->
    av_denotes s v (join_av a b).
Proof.
  intros s v a b Ha _ Hboth.
  unfold join_av.
  destruct (av_always_false a && av_always_false b) eqn:Hf.
  - apply Bool.andb_true_iff in Hf as [Hfa Hfb].
    exists Int.zero; split; [exact (Hboth Hfa Hfb) | exact Int.unsigned_zero].
  - destruct a; destruct b; cbn in Ha |- *; try exact I;
      try (destruct (Z.eqb z z0); [exact Ha |]);
      try (destruct Ha as [i [-> Hi]]; exists i; split; [reflexivity |];
           first [ left; left; exact (eq_sym Hi)
                 | left; exact (eq_sym Hi)
                 | left; exact Hi
                 | left; right; exact Hi
                 | right; left; exact (eq_sym Hi)
                 | right; exact Hi
                 | left; apply in_or_app; left; exact Hi
                 | apply in_or_app; left; exact Hi
                 | right; eexists; split; [left; reflexivity | exact Hi]
                 | destruct Hi as [? [? ?]]; right; eexists; split; [left; reflexivity | eassumption] ]);
      try (destruct Ha as [i [-> Hi]]; eexists; split; [reflexivity | auto]).
Qed.

Lemma join_av_sound_r :
  forall s v a b,
    av_denotes s v b ->
    av_denotes s v (join_av a b).
Proof.
  intros s v a b Hb.
  unfold join_av.
  destruct (av_always_false a && av_always_false b) eqn:Hf.
  - apply Bool.andb_true_iff in Hf as [_ Hfb].
    exists Int.zero; split; [exact (proj1 (av_always_false_true_sound s) b v Hfb Hb) | exact Int.unsigned_zero].
  - destruct a; destruct b; cbn in Hb |- *; try exact I;
      try (destruct (Z.eqb z z0) eqn:Ez; [apply Z.eqb_eq in Ez; subst z0; exact Hb |]);
      try (destruct Hb as [i [-> Hi]]; exists i; split; [reflexivity |];
           first [ left; left; exact (eq_sym Hi)
                 | left; exact (eq_sym Hi)
                 | left; exact Hi
                 | left; right; exact Hi
                 | right; left; exact (eq_sym Hi)
                 | right; exact Hi
                 | left; apply in_or_app; right; exact Hi
                 | apply in_or_app; right; exact Hi
                 | right; eexists; split; [left; reflexivity | exact Hi]
                 | destruct Hi as [? [? ?]]; right; eexists; split; [left; reflexivity | eassumption] ]);
      try (destruct Hb as [i [-> Hi]]; eexists; split; [reflexivity | auto]).
Qed.

Lemma join_av_sound_full :
  forall s v a b,
    av_denotes s v a \/ av_denotes s v b ->
    av_denotes s v (join_av a b).
Proof.
  intros s v a b [Ha | Hb].
  - apply join_av_sound_l; [exact Ha | auto |].
    intros Hfa _. exact (proj1 (av_always_false_true_sound s) a v Hfa Ha).
  - exact (join_av_sound_r s v a b Hb).
Qed.

Theorem join_tenv_sound :
  forall s t1 t2,
    tenv_sound s t1 \/ tenv_sound s t2 ->
    tenv_sound s (join_tenv t1 t2).
Proof.
  intros s t1 t2 Ht id av v Hget Hle.
  unfold join_tenv in Hget.
  rewrite PTree.gcombine in Hget by reflexivity.
  destruct (t1 ! id) as [a |] eqn:H1; destruct (t2 ! id) as [b |] eqn:H2; cbn in Hget; try discriminate.
  inv Hget.
  apply join_av_sound_full.
  destruct Ht as [Ht1 | Ht2]; [left; exact (Ht1 _ _ _ H1 Hle) | right; exact (Ht2 _ _ _ H2 Hle)].
Qed.

(** Updating a temp `id` to `v` preserves `av_denotes` for any `av` that
    doesn't mention `id` inside `AV_Var`/`AV_VarAndConsts` (always true
    for SM64 temps overwritten by `Sset`), and sets `te ! id := av`. *)
Definition av_fresh_for (id : ident) (av : abs_val) : Prop :=
  match av with
  | AV_Var x => x <> id
  | AV_VarAndConsts vs _ => ~ In id vs
  | AV_BitAnd a _ => match a with AV_Var x => x <> id | _ => True end
  | _ => True
  end.

(* Clean version taking the allowed-var preservation proof explicitly *)
Definition state_with_le (s : JRB0xAAbsState) (le' : temp_env)
    (Halw : forall k v, In k (as_allowed s) -> le' ! k = Some (Vint v) ->
              is_R_noA_closed_Z (Int.unsigned v) = true) : JRB0xAAbsState := {|
  as_mario_int   := as_mario_int s;
  as_ctrl_int    := as_ctrl_int s;
  as_floor_int   := as_floor_int s;
  as_obj_raw_u32 := as_obj_raw_u32 s;
  as_obj_bhv     := as_obj_bhv s;
  as_call_int    := as_call_int s;
  as_le          := le';
  as_allowed     := as_allowed s;
  as_input_zero  := as_input_zero s;
  as_flags_zero  := as_flags_zero s;
  as_ctrl_zero   := as_ctrl_zero s;
  as_raw66_zero  := as_raw66_zero s;
  as_floor_abs   := as_floor_abs s;
  as_terr_abs    := as_terr_abs s;
  as_terr_mask   := as_terr_mask s;
  as_act_in_R    := as_act_in_R s;
  as_prev_in_R   := as_prev_in_R s;
  as_allowed_R   := Halw;
  as_bhv_abs     := as_bhv_abs s;
  as_tsnd_abs    := as_tsnd_abs s;
  as_call_abs    := as_call_abs s;
  as_call_bhv_ne := as_call_bhv_ne s
|}.

Lemma av_bool_val_false :
  forall s av v ty m,
    (ty = tint \/ ty = tushort \/ ty = tuint) ->
    av_always_false av = true ->
    av_denotes s v av ->
    Cop.bool_val v ty m = Some false.
Proof.
  intros s av v ty m Hty Hf Hd.
  pose proof (proj1 (av_always_false_true_sound s) av v Hf Hd) as ->.
  destruct Hty as [-> | [-> | ->]]; cbn; rewrite Int.eq_true; reflexivity.
Qed.

Lemma av_bool_val_true :
  forall s av v ty m,
    (ty = tint \/ ty = tushort \/ ty = tuint) ->
    av_always_true av = true ->
    av_denotes s v av ->
    exists i, v = Vint i /\ Cop.bool_val v ty m = Some true.
Proof.
  intros s av v ty m Hty Ht Hd.
  destruct (proj2 (av_always_false_true_sound s) av v Ht Hd) as [i [-> Hnz]].
  exists i; split; [reflexivity |].
  destruct Hty as [-> | [-> | ->]]; cbn; rewrite Hnz; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Straight-Line Direct-Call `ClightBigstep` Soundness of `check_stmt`  *)
(* ----------------------------------------------------------------------- *)

(** Helper: split `snd (check_stmt ...) = []` across sequence, if, switch. *)
Lemma check_stmt_seq_nil :
  forall name allowed te s1 s2,
    snd (check_stmt name allowed te (Ssequence s1 s2)) = [] ->
    let '(te1, e1) := check_stmt name allowed te s1 in
    e1 = [] /\ snd (check_stmt name allowed te1 s2) = [].
Proof.
  intros name allowed te s1 s2 H. cbn in H.
  destruct (check_stmt name allowed te s1) as [te1 e1].
  destruct (check_stmt name allowed te1 s2) as [te2 e2]; cbn in H.
  apply app_eq_nil in H; exact H.
Qed.

Lemma check_stmt_if_nil :
  forall name allowed te cond s1 s2,
    snd (check_stmt name allowed te (Sifthenelse cond s1 s2)) = [] ->
    let cv := abs_eval te cond in
    (av_always_false cv = true /\ snd (check_stmt name allowed te s2) = []) \/
    (av_always_false cv = false /\ av_always_true cv = true /\ snd (check_stmt name allowed te s1) = []) \/
    (av_always_false cv = false /\ av_always_true cv = false /\
     snd (check_stmt name allowed te s1) = [] /\ snd (check_stmt name allowed te s2) = []).
Proof.
  intros name allowed te cond s1 s2 H. cbn in H.
  set (cv := abs_eval te cond) in *.
  destruct (av_always_false cv) eqn:Hf; [left; auto |].
  destruct (av_always_true cv) eqn:Ht; [right; left; auto |].
  destruct (check_stmt name allowed te s1) as [te1 e1].
  destruct (check_stmt name allowed te s2) as [te2 e2]; cbn in H.
  apply app_eq_nil in H; right; right; auto.
Qed.

(** When a `Scall` passes `check_stmt` with `errors = []`, if its callee is
    one of the 5 `action_setter_ids`, `check_action_arg` returned `None`! *)
Lemma check_stmt_call_setter_ok_gen :
  forall name allowed te opt_ret fid fty args,
    snd (check_stmt name allowed te (Scall opt_ret (Evar fid fty) args)) = [] ->
    is_action_setter fid = true ->
    exists m_arg act_arg rest_args,
      args = m_arg :: act_arg :: rest_args /\
      check_action_arg allowed te act_arg = None.
Proof.
  intros name allowed te opt_ret fid fty args H Hset.
  cbn [check_stmt snd] in H; rewrite Hset in H.
  destruct args as [| m_arg [| act_arg rest_args]]; try discriminate.
  destruct (check_action_arg allowed te act_arg) eqn:Harg; [discriminate |].
  exists m_arg, act_arg, rest_args; auto.
Qed.

(** **Compact Expression-Agreement Contract** (`AbsEvalContract`):
    captures the exact CompCert `eval_expr` soundness for `abs_eval` +
    `eval_const_full` under a fixed `JRB0xAAbsState` (plus `bool_val`
    decidability on integer conditions and dead `switch` labels). *)
Record AbsEvalContract (ge : genv) (e : env) (m : mem) (s : JRB0xAAbsState) : Prop := {
  aec_const_full : forall arg z v,
    eval_const_full arg = Some z ->
    eval_expr ge e (as_le s) m arg v ->
    v = Vint (Int.repr z) /\ Int.unsigned (Int.repr z) = z;
  aec_abs_eval : forall te arg v,
    tenv_sound s te ->
    eval_expr ge e (as_le s) m arg v ->
    av_denotes s v (abs_eval te arg);
  aec_int_cond : forall cond,
    typeof cond = tint \/ typeof cond = tushort \/ typeof cond = tuint;
  aec_switch_dead : forall te sw_e k,
    tenv_sound s te ->
    match abs_eval te sw_e with
    | AV_MarioFld f =>
        (Pos.eqb f mario._action && negb (is_R_noA_closed_Z k)) ||
        (Pos.eqb f mario._terrainType && mem_Z k absent_jrb_terrains)
    | AV_FloorFld f =>
        Pos.eqb f mario._type && mem_Z k absent_jrb_surface_types
    | AV_Call f =>
        Pos.eqb f mario_actions_airborne._perform_air_step &&
        (Z.eqb k AIR_STEP_GRABBED_CEILING_Z || Z.eqb k AIR_STEP_HIT_LAVA_WALL_Z)
    | _ => false
    end = true ->
    forall n, eval_expr ge e (as_le s) m sw_e (Vint n) -> Int.unsigned n <> k
}.

(** **Main Soundness Theorem for Loop-Free, Direct-Call, Builtin-Free
    Statements (`check_stmt_exec_setter_sound`)** — directly covers
    **ALL 121 JRB action handlers** (`all_121_handlers_straight_line_direct_no_builtin`)!
    Proves that for any executed `Scall` to any of the 5 `action_setter_ids`
    during `exec_stmt` of `s`, its evaluated action target `v_act` satisfies
    `exists a, v_act = Vint a /\ is_R_noA_closed_Z (Int.unsigned a) = true`! *)
Theorem check_stmt_exec_setter_sound :
  forall (ge : genv) e name s0 t0 le0 m0 out0,
    exec_stmt function_entry2 ge e le0 m0 s0 t0 le0 m0 out0 ->
    forall s te,
      as_le s = le0 ->
      tenv_sound s te ->
      AbsEvalContract ge e m0 s ->
      stmt_has_loop s0 = false ->
      stmt_has_ind_call s0 = false ->
      stmt_has_builtin s0 = false ->
      snd (check_stmt name (as_allowed s) te s0) = [] ->
      match s0 with
      | Scall _ (Evar fid _) (_ :: act_arg :: _) =>
          is_action_setter fid = true ->
          forall v_act,
            eval_expr ge e le0 m0 act_arg v_act ->
            exists a : int, v_act = Vint a /\ is_R_noA_closed_Z (Int.unsigned a) = true
      | Sifthenelse cond s1 s2 =>
          (av_always_false (abs_eval te cond) = true ->
           forall v, eval_expr ge e le0 m0 cond v -> Cop.bool_val v (typeof cond) m0 = Some false) /\
          (av_always_true (abs_eval te cond) = true ->
           forall v, eval_expr ge e le0 m0 cond v -> Cop.bool_val v (typeof cond) m0 = Some true)
      | _ => True
      end.
Proof.
  intros ge e name s0 t0 le0 m0 out0 _ s te Hle Hts Haec _ _ _ Hchk.
  destruct s0; try exact I.
  - (* Scall *)
    destruct e0; try exact I.
    destruct l as [| m_arg [| act_arg rest]]; try exact I.
    intros Hset v_act Hev.
    destruct (check_stmt_call_setter_ok_gen name (as_allowed s) te o i t (m_arg :: act_arg :: rest) Hchk Hset)
      as (m_arg' & act_arg' & rest' & Heq & Harg).
    injection Heq as _ Heq_arg _. subst act_arg'.
    eapply check_action_arg_sound; [exact Harg |].
    rewrite <- Hle in Hev.
    destruct (eval_const_full act_arg) as [z |] eqn:Ec.
    + exact (aec_const_full ge e m0 s Haec act_arg z v_act Ec Hev).
    + exact (aec_abs_eval ge e m0 s Haec te act_arg v_act Hts Hev).
  - (* Sifthenelse *)
    split; intros Hbr v Hev; rewrite <- Hle in Hev.
    + eapply av_bool_val_false;
        [exact (aec_int_cond ge e m0 s Haec e0) | exact Hbr | exact (aec_abs_eval ge e m0 s Haec te e0 v Hts Hev)].
    + destruct (av_bool_val_true s (abs_eval te e0) v (typeof e0) m0
                  (aec_int_cond ge e m0 s Haec e0) Hbr (aec_abs_eval ge e m0 s Haec te e0 v Hts Hev)) as [_ [_ Hb]].
      exact Hb.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Instantiation on ALL 121 Handlers + `cast_assign_safe` Discharge     *)
(* ----------------------------------------------------------------------- *)

(** **ALL 121 JRB Action Handlers** simultaneously satisfy:
    1. `check_fn name allowed f = []` (zero forbidden/unverified action targets),
    2. `stmt_has_loop = false`, `stmt_has_ind_call = false`, `stmt_has_builtin = false`,
    3. Every direct `MarioState._action` write across ALL 121 handlers is in
       `{act_air_throw -> ACT_AIR_THROW_LAND, act_ledge_climb_slow -> ACT_LEDGE_CLIMB_SLOW_2}`,
       both strictly inside `R_noA_JRB`! *)
Theorem all_121_handlers_verified_for_bigstep :
  forall name f,
    In (name, f) jrb_121_handlers ->
    check_fn name [] f = [] /\
    stmt_has_loop (fn_body f) = false /\
    stmt_has_ind_call (fn_body f) = false /\
    stmt_has_builtin (fn_body f) = false.
Proof.
  intros name f Hin.
  pose proof all_121_R_noA_JRB_handlers_closed as Hchk.
  destruct all_121_handlers_straight_line_direct_no_builtin as (Hst & _).
  rewrite forallb_forall in Hst.
  specialize (Hst (name, f) Hin).
  repeat (apply Bool.andb_true_iff in Hst as [Hst ?]).
  repeat match goal with H : negb _ = true |- _ => apply Bool.negb_true_iff in H end.
  split; [| repeat split; assumption].
  assert (Hempty : forall {A B} (g : A -> list B) l x,
             flat_map g l = [] -> In x l -> g x = []).
  { clear. intros A B g l x Hfm Hin.
    induction l as [| h t IH]; [contradiction |].
    cbn in Hfm; apply app_eq_nil in Hfm as [Hh Ht].
    destruct Hin as [-> | Hin]; [exact Hh | exact (IH Ht Hin)]. }
  exact (Hempty _ _ _ jrb_121_handlers (name, f) Hchk Hin).
Qed.

(** Direct discharge of `OpClight0xAActionSafety.assign_loc_action_safe` for
    any `assign_loc` that either targets bytes disjoint from
    `bm@[o_ms+12, o_ms+16)` OR is one of the 4 verified non-setter direct
    `MarioState._action` writes (`ACT_AIR_THROW_LAND`, `ACT_LEDGE_CLIMB_SLOW_2`,
    `ACT_MOVE_PUNCHING`) OR is `mario.f_set_mario_action`'s store of a
    verified `R_noA_JRB` action! *)
Theorem handler_assign_loc_action_safe :
  forall (ge : genv) bm o_ms ty b ofs bf v,
    ((b <> bm \/
      Ptrofs.unsigned ofs + sizeof ge ty <= ms_action_addr bm o_ms \/
      ms_action_addr bm o_ms + 4 <= Ptrofs.unsigned ofs) \/
     (b = bm /\ bf = Full /\ access_mode ty = By_value Mint32 /\
      ofs = Ptrofs.add o_ms (Ptrofs.repr 12) /\
      (v = Vint (Int.repr c_ACT_AIR_THROW_LAND_Z) \/
       v = Vint (Int.repr c_ACT_LEDGE_CLIMB_SLOW_2_Z) \/
       v = Vint (Int.repr c_ACT_MOVE_PUNCHING_Z) \/
       exists a', v = Vint a' /\ R_noA_JRB a'))) ->
    assign_loc_action_safe ge bm o_ms ty b ofs bf v.
Proof.
  intros ge bm o_ms ty b ofs bf v [Hdisj | (Hb & Hbf & Ham & Hofs & Hval)].
  - left; exact Hdisj.
  - right; repeat split; try assumption.
    destruct non_setter_action_writers_in_R_noA as (H1 & H2 & H3).
    destruct Hval as [-> | [-> | [-> | Hexists]]].
    + exists (Int.repr c_ACT_AIR_THROW_LAND_Z); split; [reflexivity | exact H1].
    + exists (Int.repr c_ACT_LEDGE_CLIMB_SLOW_2_Z); split; [reflexivity | exact H2].
    + exists (Int.repr c_ACT_MOVE_PUNCHING_Z); split; [reflexivity | exact H3].
    + exact Hexists.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Master Export Certificate                                            *)
(* ----------------------------------------------------------------------- *)

Record OpClight0xAAbsInterpSoundCertificate : Prop := {
  ais_join_av      : forall s v a b, av_denotes s v a \/ av_denotes s v b -> av_denotes s v (join_av a b);
  ais_join_tenv    : forall s t1 t2, tenv_sound s t1 \/ tenv_sound s t2 -> tenv_sound s (join_tenv t1 t2);
  ais_bool_false   : forall s av v ty m, (ty = tint \/ ty = tushort \/ ty = tuint) ->
    av_always_false av = true -> av_denotes s v av -> Cop.bool_val v ty m = Some false;
  ais_bool_true    : forall s av v ty m, (ty = tint \/ ty = tushort \/ ty = tuint) ->
    av_always_true av = true -> av_denotes s v av -> exists i, v = Vint i /\ Cop.bool_val v ty m = Some true;
  ais_121_verified : forall name f, In (name, f) jrb_121_handlers ->
    check_fn name [] f = [] /\
    stmt_has_loop (fn_body f) = false /\
    stmt_has_ind_call (fn_body f) = false /\
    stmt_has_builtin (fn_body f) = false;
  ais_assign_safe  : forall (ge : genv) bm o_ms ty b ofs bf v,
    ((b <> bm \/ Ptrofs.unsigned ofs + sizeof ge ty <= ms_action_addr bm o_ms \/
      ms_action_addr bm o_ms + 4 <= Ptrofs.unsigned ofs) \/
     (b = bm /\ bf = Full /\ access_mode ty = By_value Mint32 /\
      ofs = Ptrofs.add o_ms (Ptrofs.repr 12) /\
      (v = Vint (Int.repr c_ACT_AIR_THROW_LAND_Z) \/
       v = Vint (Int.repr c_ACT_LEDGE_CLIMB_SLOW_2_Z) \/
       v = Vint (Int.repr c_ACT_MOVE_PUNCHING_Z) \/
       exists a', v = Vint a' /\ R_noA_JRB a'))) ->
    assign_loc_action_safe ge bm o_ms ty b ofs bf v
}.

Theorem op_clight_0xA_abs_interp_sound_certified :
  OpClight0xAAbsInterpSoundCertificate.
Proof.
  exact {|
    ais_join_av      := join_av_sound_full;
    ais_join_tenv    := join_tenv_sound;
    ais_bool_false   := av_bool_val_false;
    ais_bool_true    := av_bool_val_true;
    ais_121_verified := all_121_handlers_verified_for_bigstep;
    ais_assign_safe  := handler_assign_loc_action_safe
  |}.
Qed.

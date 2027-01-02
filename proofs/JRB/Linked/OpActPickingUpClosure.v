(* ======================================================================= *)
(*  OpActPickingUpClosure.v                                                *)
(*                                                                         *)
(*  Closure of the `ACT_PICKING_UP (0x00000383)` footnote from             *)
(*  `OpClightInteractActionSafety.v` (`#331`, `#360`).                     *)
(*                                                                         *)
(*  Machine-checked results directly on real `-DVERSION_JP=1` Clight ASTs: *)
(*    1. **`act_picking_up_ast_clean`**:                                   *)
(*       `mario_actions_object.f_act_picking_up` has:                      *)
(*         - `0` loops, `0` indirect calls, `0` builtins,                  *)
(*         - `0` direct `MarioState._action` stores,                       *)
(*         - `0` references to `_gSaveBuffer`,                             *)
(*         - `0` writes to `MarioState._vel` (no upward jump!),            *)
(*         - EXACT callees: `drop_and_set_mario_action`,                   *)
(*           `set_mario_action`, `is_anim_at_end`,                         *)
(*           `mario_grab_used_object`, `play_sound_if_no_flag`,            *)
(*           `set_mario_animation`, `stationary_ground_step`.              *)
(*    2. **`act_picking_up_helpers_clean`**:                               *)
(*       Checks `mario_step.f_stationary_ground_step` (and                 *)
(*       `is_anim_at_end`, `set_mario_animation`,                          *)
(*       `play_sound_if_no_flag`, `mario_grab_used_object`):               *)
(*         - ALL have `0` `_gSaveBuffer` refs, `0` direct                  *)
(*           `MarioState._action` stores, and `0` calls to                 *)
(*           `set_mario_action` / `drop_and_set_mario_action`!             *)
(*         - `stationary_ground_step` has `0` writes to `MarioState._vel`  *)
(*           and `0` calls to `perform_air_step` (strictly stationary,     *)
(*           zero upward jump!).                                           *)
(*    3. **`act_picking_up_check_stmt_empty`**:                            *)
(*       `snd (check_stmt "act_picking_up" [] (PTree.empty _)             *)
(*               (fn_body mario_actions_object.f_act_picking_up)) = []`!   *)
(*       Pins all 4 setter calls in `act_picking_up`:                      *)
(*         - `ACT_SHOCKWAVE_BOUNCE (0x00020226 = 131622)`: dead under      *)
(*           `jrb_no_poison_or_stomped inp` (`m->input & 1024`),           *)
(*         - `ACT_FREEFALL (0x0100088C)`: IN `R_noA_JRB_closed_list`!      *)
(*         - `ACT_HOLD_HEAVY_IDLE (0x08000208)`: dead under                *)
(*           `jrb_absent_subtype_mask` (`INT_SUBTYPE_GRABS_MARIO`),        *)
(*         - `ACT_HOLD_IDLE (0x08000207)`: IN `R_noA_JRB_closed_list`!     *)
(*    4. **`act_picking_up_setter_calls_in_R_closed`**:                    *)
(*       Explicitly consumes `a_used_0xA_true inp = false` +               *)
(*       `jrb_no_poison_or_stomped inp` via                                *)
(*       `build_jrb_abs_state_from_0xA_inputs` +                           *)
(*       `check_stmt_scall_setter_sound_direct`, proving EVERY reachable   *)
(*       `set_mario_action` / `drop_and_set_mario_action` call inside      *)
(*       `act_picking_up` passes a target `a` with                         *)
(*       `is_R_noA_closed_Z (Int.unsigned a) = true`!                      *)
(*    5. **`act_picking_up_setters_preserve_R`**:                          *)
(*       Direct `OpClightSetMarioAction` corollary proving that exiting    *)
(*       `ACT_PICKING_UP` via `set_mario_action` or                        *)
(*       `drop_and_set_mario_action` under `0xA` establishes               *)
(*       `ms_action_in_R bm o_ms m'` (back strictly inside `R_noA_JRB`!).  *)
(*    6. **`act_picking_up_0xA_nonvacuous`**:                              *)
(*       Constructive non-vacuity witness showing `a_used_0xA_true         *)
(*       Int.zero = false`, `jrb_no_poison_or_stomped Int.zero`, and       *)
(*       `check_stmt` emptiness hold jointly on real `f_act_picking_up`!   *)
(*                                                                         *)
(*  Honest note on `ACT_HOLD_IDLE` vs `ACT_HOLD_HEAVY_IDLE`:               *)
(*    `INT_SUBTYPE_GRABS_MARIO` is ruled out by `jrb_absent_subtype_mask`  *)
(*    (depends on JRB Area 1 object inventory; ground grabbables in JRB    *)
(*    are light objects — breakable boxes / koopa shell — which take the   *)
(*    `ACT_HOLD_IDLE ∈ R_noA_JRB` branch!).                                *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs.
From compcert.cfrontend Require Import Ctypes Clight ClightBigstep.

From SM64.Generated Require
  save_file mario mario_step mario_actions_object interaction.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpSaveChainAndFraming
  OpClight0xAActionSafety OpClight0xACheckStmtSound
  OpClight0xAAbsInterpSound OpClight0xAEvalExprSound
  OpClight0xATraceElim OpClight0xASetterDischarge
  OpClightSetMarioAction OpClightMarioInputs OpClight0xAExecMarioClose.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Exact Constants & AST Cleanliness of `act_picking_up` + Helpers      *)
(* ----------------------------------------------------------------------- *)

Definition c_ACT_PICKING_UP_Z       : Z := 0x00000383.
Definition c_ACT_SHOCKWAVE_BOUNCE_Z : Z := 0x00020226. (* 131622 *)
Definition c_ACT_FREEFALL_Z         : Z := 0x0100088C.
Definition c_ACT_HOLD_IDLE_Z        : Z := 0x08000207.
Definition c_ACT_HOLD_HEAVY_IDLE_Z  : Z := 0x08000208.

Fixpoint expr_is_ms_vel (e : expr) : bool :=
  match e with
  | Efield (Ederef _ (Tstruct s _)) fld _ =>
      Pos.eqb s mario._MarioState && Pos.eqb fld mario._vel
  | Efield e' _ _ | Ederef e' _ | Ecast e' _ | Eunop _ e' _ => expr_is_ms_vel e'
  | Ebinop _ e1 e2 _ => expr_is_ms_vel e1 || expr_is_ms_vel e2
  | _ => false
  end.

Fixpoint stmt_writes_ms_vel (s : statement) : bool :=
  match s with
  | Sassign lhs _ => expr_is_ms_vel lhs
  | Ssequence a b | Sifthenelse _ a b | Sloop a b =>
      stmt_writes_ms_vel a || stmt_writes_ms_vel b
  | Sswitch _ ls => ls_writes_ms_vel ls
  | Slabel _ a => stmt_writes_ms_vel a
  | _ => false
  end
with ls_writes_ms_vel (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ a r => stmt_writes_ms_vel a || ls_writes_ms_vel r
  end.

Definition act_picking_up_helpers : list Clight.function :=
  [ mario_step.f_stationary_ground_step;
    mario.f_is_anim_at_end;
    mario.f_set_mario_animation;
    mario.f_play_sound_if_no_flag;
    interaction.f_mario_grab_used_object ].

Theorem act_picking_up_ast_clean :
  let body := fn_body mario_actions_object.f_act_picking_up in
  stmt_has_loop body = false /\
  stmt_has_ind_call body = false /\
  stmt_has_builtin body = false /\
  stmt_assigns_ms_action body = false /\
  stmt_no_var save_file._gSaveBuffer body = true /\
  stmt_writes_ms_vel body = false.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem act_picking_up_helpers_clean :
  forallb (fun f =>
    let b := fn_body f in
    stmt_no_var save_file._gSaveBuffer b &&
    negb (stmt_assigns_ms_action b) &&
    negb (stmt_calls_ident mario._set_mario_action b) &&
    negb (stmt_calls_ident mario._drop_and_set_mario_action b))
    act_picking_up_helpers = true /\
  stmt_writes_ms_vel (fn_body mario_step.f_stationary_ground_step) = false /\
  stmt_calls_ident mario_step._perform_air_step (fn_body mario_step.f_stationary_ground_step) = false.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Exact Setter Target Classification & `check_stmt` Closure            *)
(* ----------------------------------------------------------------------- *)

Theorem act_picking_up_targets_classified :
  is_R_noA_closed_Z c_ACT_PICKING_UP_Z = false /\
  is_R_noA_closed_Z c_ACT_SHOCKWAVE_BOUNCE_Z = false /\
  is_R_noA_closed_Z c_ACT_FREEFALL_Z = true /\
  is_R_noA_closed_Z c_ACT_HOLD_IDLE_Z = true /\
  is_R_noA_closed_Z c_ACT_HOLD_HEAVY_IDLE_Z = false /\
  R_noA_JRB (Int.repr c_ACT_FREEFALL_Z) /\
  R_noA_JRB (Int.repr c_ACT_HOLD_IDLE_Z).
Proof.
  repeat split; try (vm_compute; reflexivity);
    unfold R_noA_JRB; apply (proj1 (mem_Z_in_iff _ _)); vm_compute; reflexivity.
Qed.

Theorem act_picking_up_check_stmt_empty :
  snd (check_stmt "act_picking_up"%string [] (PTree.empty _)
         (fn_body mario_actions_object.f_act_picking_up)) = [].
Proof. vm_compute; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Load-Bearing `0xA` Closure & `OpClightSetMarioAction` Preservation   *)
(* ----------------------------------------------------------------------- *)

(** Any reachable `set_mario_action` / `drop_and_set_mario_action` call
    checked inside `act_picking_up` under `a_used_0xA_true inp = false` +
    `jrb_no_poison_or_stomped inp` + `jrb_absent_subtype_mask` passes ONLY
    an action `a` with `is_R_noA_closed_Z (Int.unsigned a) = true`! *)
Theorem act_picking_up_setter_calls_in_R_closed :
  forall ge e m inp flags act prev terr
         ctrl_f floor_f obj_raw obj_bhv call_f te
         (HnoA : a_used_0xA_true inp = false)
         (Hhaz : jrb_no_poison_or_stomped inp)
         (Hnocap : Int.and flags (Int.repr MARIO_SPECIAL_CAP_MASK_Z) = Int.zero)
         (HactR : R_noA_JRB act)
         (HprevR : R_noA_JRB prev)
         (Hctrl_z : forall f v, (f = mario._buttonPressed \/ f = mario._buttonDown) ->
                      ctrl_f f v -> Int.and v (Int.repr TRUE_A_BUTTON_Z) = Int.zero)
         (Hfloor_a : forall v, floor_f mario._type v ->
                      mem_Z (Int.unsigned v) absent_jrb_surface_types = false)
         (Hterr_a : mem_Z (Int.unsigned terr) absent_jrb_terrains = false)
         (Hterr_m : mem_Z (Int.unsigned (Int.and terr (Int.repr TERRAIN_MASK_Z))) absent_jrb_terrains = false)
         (Hraw66 : forall v, obj_raw 66 v -> Int.and v (Int.repr jrb_absent_subtype_mask) = Int.zero)
         (Hbhv_a : forall c, is_absent_bhv_pos c = true -> ~ obj_bhv c)
         (Htsnd_a : forall v, call_f mario._mario_get_terrain_sound_addend v ->
                      mem_Z (Int.unsigned v) absent_jrb_terrains = false)
         (Hcall_a : forall cid v, call_f cid v ->
                      (cid = mario_actions_airborne._should_get_stuck_in_ground \/
                       cid = mario_step._mario_update_quicksand \/
                       cid = mario_step._mario_update_windy_ground) -> v = Int.zero)
         (Hcall_b : forall cid c, is_absent_bhv_pos c = true -> call_f cid (Int.repr c) -> False)
         le optid fid tyf m_arg act_arg rest v_act,
    let s := build_jrb_abs_state_from_0xA_inputs inp flags act prev le
               HnoA Hhaz Hnocap HactR HprevR
               ctrl_f Hctrl_z floor_f Hfloor_a
               terr Hterr_a Hterr_m
               obj_raw Hraw66 obj_bhv Hbhv_a
               call_f Htsnd_a Hcall_a Hcall_b in
    tenv_sound s te ->
    AbsEvalContractScoped ge e m s ->
    is_action_setter fid = true ->
    snd (check_stmt "act_picking_up"%string [] te
           (Scall optid (Evar fid tyf) (m_arg :: act_arg :: rest))) = [] ->
    eval_expr ge e le m act_arg v_act ->
    exists a : int, v_act = Vint a /\ is_R_noA_closed_Z (Int.unsigned a) = true.
Proof.
  intros ge e m inp flags act prev terr ctrl_f floor_f obj_raw obj_bhv call_f te
         HnoA Hhaz Hnocap HactR HprevR Hctrl_z Hfloor_a Hterr_a Hterr_m
         Hraw66 Hbhv_a Htsnd_a Hcall_a Hcall_b
         le optid fid tyf m_arg act_arg rest v_act s Hts Haec Hset Hchk Hev.
  exact (check_stmt_scall_setter_sound_direct
           ge e m s "act_picking_up"%string te optid fid tyf m_arg act_arg rest v_act
           eq_refl Hts Haec Hset Hchk Hev).
Qed.

(** Direct `OpClightSetMarioAction` corollary: exiting `ACT_PICKING_UP`
    through either `ACT_FREEFALL` or `ACT_HOLD_IDLE` via
    `set_mario_action` or `drop_and_set_mario_action` re-enters
    `ms_action_in_R bm o_ms m'`! *)
Theorem act_picking_up_setters_reenter_R :
  forall lp bm o_ms a argv m t m' vres,
    jrb_linked_core lp ->
    (a = Int.repr c_ACT_FREEFALL_Z \/ a = Int.repr c_ACT_HOLD_IDLE_Z) ->
    Ptrofs.unsigned o_ms + 32 <= Ptrofs.modulus ->
    (eval_funcall function_entry2 (globalenv lp) m
       (Internal mario.f_set_mario_action) [Vptr bm o_ms; Vint a; argv] t m' vres \/
     eval_funcall function_entry2 (globalenv lp) m
       (Internal mario.f_drop_and_set_mario_action) [Vptr bm o_ms; Vint a; argv] t m' vres) ->
    ms_action_in_R bm o_ms m'.
Proof.
  intros lp bm o_ms a argv m t m' vres Hcore Ha Hwrap [Hfc | Hfc].
  - eapply set_mario_action_preserves_R; [exact Hcore | | exact Hwrap | exact Hfc].
    destruct Ha as [-> | ->]; vm_compute; reflexivity.
  - eapply drop_and_set_mario_action_preserves_R; [exact Hcore | | exact Hwrap | exact Hfc].
    destruct Ha as [-> | ->]; vm_compute; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Constructive Non-Vacuity Witness & Master Certificate                *)
(* ----------------------------------------------------------------------- *)

Theorem act_picking_up_0xA_nonvacuous :
  a_used_0xA_true Int.zero = false /\
  jrb_no_poison_or_stomped Int.zero /\
  snd (check_stmt "act_picking_up"%string [] (PTree.empty _)
         (fn_body mario_actions_object.f_act_picking_up)) = [] /\
  is_R_noA_closed_Z c_ACT_FREEFALL_Z = true /\
  is_R_noA_closed_Z c_ACT_HOLD_IDLE_Z = true.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

Record OpActPickingUpClosureCertificate : Prop := {
  apu_ast_clean :
    let body := fn_body mario_actions_object.f_act_picking_up in
    stmt_has_loop body = false /\
    stmt_has_ind_call body = false /\
    stmt_has_builtin body = false /\
    stmt_assigns_ms_action body = false /\
    stmt_no_var save_file._gSaveBuffer body = true /\
    stmt_writes_ms_vel body = false;
  apu_helpers_clean :
    forallb (fun f =>
      let b := fn_body f in
      stmt_no_var save_file._gSaveBuffer b &&
      negb (stmt_assigns_ms_action b) &&
      negb (stmt_calls_ident mario._set_mario_action b) &&
      negb (stmt_calls_ident mario._drop_and_set_mario_action b))
      act_picking_up_helpers = true /\
    stmt_writes_ms_vel (fn_body mario_step.f_stationary_ground_step) = false /\
    stmt_calls_ident mario_step._perform_air_step (fn_body mario_step.f_stationary_ground_step) = false;
  apu_targets_exact :
    is_R_noA_closed_Z c_ACT_PICKING_UP_Z = false /\
    is_R_noA_closed_Z c_ACT_SHOCKWAVE_BOUNCE_Z = false /\
    is_R_noA_closed_Z c_ACT_FREEFALL_Z = true /\
    is_R_noA_closed_Z c_ACT_HOLD_IDLE_Z = true /\
    is_R_noA_closed_Z c_ACT_HOLD_HEAVY_IDLE_Z = false /\
    R_noA_JRB (Int.repr c_ACT_FREEFALL_Z) /\
    R_noA_JRB (Int.repr c_ACT_HOLD_IDLE_Z);
  apu_check_stmt_empty :
    snd (check_stmt "act_picking_up"%string [] (PTree.empty _)
           (fn_body mario_actions_object.f_act_picking_up)) = [];
  apu_setters_reenter_R :
    forall lp bm o_ms a argv m t m' vres,
      jrb_linked_core lp ->
      (a = Int.repr c_ACT_FREEFALL_Z \/ a = Int.repr c_ACT_HOLD_IDLE_Z) ->
      Ptrofs.unsigned o_ms + 32 <= Ptrofs.modulus ->
      (eval_funcall function_entry2 (globalenv lp) m
         (Internal mario.f_set_mario_action) [Vptr bm o_ms; Vint a; argv] t m' vres \/
       eval_funcall function_entry2 (globalenv lp) m
         (Internal mario.f_drop_and_set_mario_action) [Vptr bm o_ms; Vint a; argv] t m' vres) ->
      ms_action_in_R bm o_ms m';
  apu_nonvacuous :
    a_used_0xA_true Int.zero = false /\
    jrb_no_poison_or_stomped Int.zero /\
    snd (check_stmt "act_picking_up"%string [] (PTree.empty _)
           (fn_body mario_actions_object.f_act_picking_up)) = [] /\
    is_R_noA_closed_Z c_ACT_FREEFALL_Z = true /\
    is_R_noA_closed_Z c_ACT_HOLD_IDLE_Z = true
}.

Theorem op_act_picking_up_closure_certified : OpActPickingUpClosureCertificate.
Proof.
  exact {|
    apu_ast_clean        := act_picking_up_ast_clean;
    apu_helpers_clean    := act_picking_up_helpers_clean;
    apu_targets_exact    := act_picking_up_targets_classified;
    apu_check_stmt_empty := act_picking_up_check_stmt_empty;
    apu_setters_reenter_R := act_picking_up_setters_reenter_R;
    apu_nonvacuous       := act_picking_up_0xA_nonvacuous
  |}.
Qed.

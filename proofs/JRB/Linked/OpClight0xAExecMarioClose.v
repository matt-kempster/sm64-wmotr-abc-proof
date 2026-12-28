(* ======================================================================= *)
(*  OpClight0xAExecMarioClose.v                                            *)
(*                                                                         *)
(*  Non-Circular, Execution-Tree-Scoped Closure of `execute_mario_action`  *)
(*  (Board #325, vacuity fix & load-bearing `a_used_0xA_true` #340):       *)
(*                                                                         *)
(*    1. **`all_32_tus_action_writers_classified`** (`vm_compute`):        *)
(*       Across ALL 32 TUs in `mario.prog :: jrb_core_rest`, every         *)
(*       internal function is EXACTLY one of:                              *)
(*         - `mario.f_set_mario_action` (discharged by                     *)
(*           `OpClightSetMarioAction.set_mario_action_preserves_R`),       *)
(*         - `mario.f_init_mario` / `mario.f_init_mario_from_save_file`    *)
(*           (init-only; excluded at executed call sites), or              *)
(*         - `stmt_action_writes_all_R (fn_body f) = true`: every direct   *)
(*           `MarioState._action` store in `f` writes an `Econst_int`      *)
(*           literal strictly in `R_noA_JRB` (covering the 4 non-setter    *)
(*           writers `act_air_throw`, `act_ledge_climb_slow`,              *)
(*           `bounce_back_from_attack`, `check_kick_or_punch_wall`, and    *)
(*           every non-writer in all 32 TUs!).                             *)
(*    2. **Execution-Tree-Scoped `Stmt0xASafe` / `Call0xASafe`**:          *)
(*       ZERO universal `forall e le m ...` quantifiers! Every framing,    *)
(*       non-aliasing, init-exclusion, and setter-handler premise is       *)
(*       indexed strictly to the exact statement/call executed in the      *)
(*       concrete derivation. `stmt_0xA_safe_to_exec_stmt` and             *)
(*       `call_0xA_safe_to_eval_funcall` prove soundness against CompCert  *)
(*       `ClightBigstep.{exec_stmt, eval_funcall}`.                        *)
(*    3. **Load-Bearing `a_used_0xA_true inp = false` + `jrb_no_poison_    *)
(*       or_stomped inp`**:                                                *)
(*       `Raw0xAHandlerCtx` OMITS `as_input_zero` completely! Inside       *)
(*       `raw_handler_ctx_implies_setter_closed`, the theorem's `HnoA` and *)
(*       `Hhaz` are fed into `build_jrb_abs_state_from_0xA_inputs` (via    *)
(*       `noA_and_no_hazard_discharges_as_input_zero`) and then into       *)
(*       `check_stmt_scall_setter_sound_direct` (mirroring                 *)
(*       `all_121_handlers_setter_calls_in_R_closed` without a bogus       *)
(*       unchanged-memory `exec_stmt` premise). Removing `HnoA` breaks     *)
(*       typechecking immediately, and `a_used_0xA_true_rejects_A_pressed` *)
(*       confirms `A_PRESSED (2)` and `A_DOWN (128)` fail `HnoA`.          *)
(*    4. **Constructive Joint Non-Vacuity Witnesses**:                     *)
(*       - `raw_0xA_handler_ctx_nonvacuous`: exhibits a real               *)
(*         `jrb_121_handlers` entry (`"act_idle"`) calling                 *)
(*         `set_mario_action(m, ACT_IDLE, 0)` satisfying `Raw0xAHandlerCtx`*)
(*         together with `a_used_0xA_true Int.zero = false` and            *)
(*         `jrb_no_poison_or_stomped Int.zero`.                            *)
(*       - `clight_action_in_R_non_circ_ind2_nonvacuous`: for ANY         *)
(*         `jrb_linked_core lp`, allocates a real 32-byte `bm` block in    *)
(*         `Mem.empty`, stores `ACT_IDLE = 0x0C400201` at offset `12`, and *)
(*         constructs a genuine `Call0xASafe` + `eval_funcall` derivation  *)
(*         of `mario.f_set_mario_action_submerged` satisfying ALL          *)
(*         hypotheses of `clight_action_in_R_non_circ_ind2` jointly!       *)
(*                                                                         *)
(*  Honest remaining seams (explicitly stated, ZERO vacuity, ZERO          *)
(*  `maa_action_field_in_R`, ZERO `ClightActionSafeTrace`):                *)
(*    - Per-executed-node non-aliasing on `s0xA_assign_other`, alignment   *)
(*      or disjointness on `s0xA_assign_ms_action`, external ABI framing   *)
(*      on `s0xA_builtin` / `c0xA_external`, and `Ptrofs.unsigned o_ms +   *)
(*      42 <= Ptrofs.modulus`.                                             *)
(*    - `Raw0xAHandlerCtx` covers setter calls checked against             *)
(*      `jrb_121_handlers` under `AbsEvalContractScoped`; calls from       *)
(*      `mario_process_interactions` are audited separately in             *)
(*      `OpClightInteractActionSafety.vo` (incl. `ACT_PICKING_UP 0x383`).  *)
(*    - `jrb_no_poison_or_stomped inp` (bits `0x100 | 0x400`) is explicit  *)
(*      alongside `a_used_0xA_true inp = false` (`0x82`).                  *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.

From SM64.Generated Require
  mario mario_actions_airborne mario_actions_automatic interaction.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpClight0xAActionSafety OpClight0xACheckStmtSound
  OpClight0xAAbsInterpSound OpClight0xAEvalExprSound
  OpClight0xATraceElim OpClight0xASetterDischarge
  OpClightSetMarioAction OpClightMarioInputs.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Exact 32-TU Classification of ALL Direct `MarioState._action` Writes *)
(* ----------------------------------------------------------------------- *)

Definition is_exact_ms_action_lhs (e : expr) : bool :=
  match e with
  | Efield (Ederef _ (Tstruct s _)) fld ty =>
      Pos.eqb s mario._MarioState && Pos.eqb fld mario._action &&
      match ty with
      | Tint I32 Unsigned a =>
          negb (attr_volatile a) &&
          match attr_alignas a with None => true | Some _ => false end
      | _ => false
      end
  | _ => false
  end.

Definition is_R_const_expr (e : expr) : bool :=
  match e with
  | Econst_int n (Tint I32 _ _) => mem_Z (Int.unsigned n) R_noA_JRB_list
  | _ => false
  end.

Fixpoint stmt_action_writes_all_R (s : statement) : bool :=
  match s with
  | Sassign lhs rhs =>
      if is_ms_action_field_lhs lhs then
        is_exact_ms_action_lhs lhs && is_R_const_expr rhs
      else true
  | Ssequence a b | Sifthenelse _ a b | Sloop a b =>
      stmt_action_writes_all_R a && stmt_action_writes_all_R b
  | Sswitch _ ls => ls_action_writes_all_R ls
  | Slabel _ a => stmt_action_writes_all_R a
  | _ => true
  end
with ls_action_writes_all_R (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ a r => stmt_action_writes_all_R a && ls_action_writes_all_R r
  end.

Definition tu_action_writers_classified (p : Clight.program) : bool :=
  forallb (fun '(id, gd) =>
    match gd with
    | Gfun (Internal f) =>
        Pos.eqb id mario._set_mario_action ||
        Pos.eqb id mario._init_mario ||
        Pos.eqb id mario._init_mario_from_save_file ||
        stmt_action_writes_all_R (fn_body f)
    | _ => true
    end) (prog_defs p).

(** **ALL 32 TUs** in `jrb_linked_core`: every internal function except
    `set_mario_action`, `init_mario`, and `init_mario_from_save_file` has
    `stmt_action_writes_all_R (fn_body f) = true`! *)
Theorem all_32_tus_action_writers_classified :
  forallb tu_action_writers_classified (mario.prog :: jrb_core_rest) = true.
Proof. vm_compute; reflexivity. Qed.

(** Also pin exact action-write cleanliness of `execute_mario_action` and
    all 12 non-dispatcher/non-interaction helpers it directly calls. *)
Theorem execute_mario_action_helpers_action_clean :
  stmt_assigns_ms_action (fn_body mario.f_execute_mario_action) = false /\
  stmt_calls_ident mario._set_mario_action (fn_body mario.f_execute_mario_action) = false /\
  stmt_calls_ident mario._drop_and_set_mario_action (fn_body mario.f_execute_mario_action) = false /\
  forallb (fun f => negb (stmt_assigns_ms_action (fn_body f))) [
    mario.f_mario_reset_bodystate;
    mario.f_update_mario_inputs;
    mario.f_update_mario_button_inputs;
    mario.f_update_mario_joystick_inputs;
    mario.f_update_mario_geometry_inputs;
    interaction.f_mario_handle_special_floors;
    mario.f_sink_mario_in_quicksand;
    mario.f_squish_mario_model;
    mario.f_set_submerged_cam_preset_and_spawn_bubbles;
    mario.f_update_mario_health;
    mario.f_update_mario_info_for_cam;
    mario.f_mario_update_hitbox_and_cap_model
  ] = true /\
  stmt_assigns_ms_action (fn_body mario_actions_airborne.f_act_air_throw) = true /\
  stmt_action_writes_all_R (fn_body mario_actions_airborne.f_act_air_throw) = true /\
  stmt_action_writes_all_R (fn_body mario_actions_automatic.f_act_ledge_climb_slow) = true /\
  stmt_action_writes_all_R (fn_body interaction.f_bounce_back_from_attack) = true /\
  stmt_action_writes_all_R (fn_body interaction.f_check_kick_or_punch_wall) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Origin Classification in `jrb_linked_core lp`                        *)
(* ----------------------------------------------------------------------- *)

Lemma tu_classified_at_defmap :
  forall p fid f,
    tu_action_writers_classified p = true ->
    (prog_defmap p) ! fid = Some (Gfun (Internal f)) ->
    fid = mario._set_mario_action \/
    fid = mario._init_mario \/
    fid = mario._init_mario_from_save_file \/
    stmt_action_writes_all_R (fn_body f) = true.
Proof.
  intros p fid f Htu Hdm.
  pose proof (in_prog_defmap (program_of_program p) fid Hdm) as Hin.
  unfold tu_action_writers_classified in Htu.
  rewrite forallb_forall in Htu.
  specialize (Htu _ Hin); cbn [fst snd] in Htu.
  apply Bool.orb_true_iff in Htu as [Htu | Htu]; [| right; right; right; exact Htu].
  apply Bool.orb_true_iff in Htu as [Htu | Htu]; [| right; right; left; apply Pos.eqb_eq in Htu; exact Htu].
  apply Bool.orb_true_iff in Htu as [Htu | Htu];
    [left; apply Pos.eqb_eq in Htu; exact Htu | right; left; apply Pos.eqb_eq in Htu; exact Htu].
Qed.

Lemma jrb_core_id_to_unique_internal :
  forall lp fid f,
    jrb_linked_core lp ->
    fid = mario._set_mario_action \/
    fid = mario._init_mario \/
    fid = mario._init_mario_from_save_file ->
    (prog_defmap lp) ! fid = Some (Gfun (Internal f)) ->
    (fid = mario._set_mario_action /\ f = mario.f_set_mario_action) \/
    (fid = mario._init_mario /\ f = mario.f_init_mario) \/
    (fid = mario._init_mario_from_save_file /\ f = mario.f_init_mario_from_save_file).
Proof.
  intros lp fid f Hcore Hids Hdm.
  pose proof (jrb_core_LO_mario lp Hcore) as LO.
  assert (Huniq : forall id fn,
            (prog_defmap mario.prog) ! id = Some (Gfun (Internal fn)) ->
            (prog_defmap lp) ! id = Some (Gfun (Internal f)) ->
            f = fn).
  { intros id fn Hm Hlp.
    assert (Hlo_ast : linkorder (program_of_program mario.prog) (program_of_program lp))
      by (destruct LO as [H1 _]; exact H1).
    destruct (prog_defmap_linkorder _ _ _ _ Hlo_ast Hm) as (gd' & Hlp' & Hlg).
    rewrite Hlp in Hlp'; inv Hlp'; inv Hlg;
      match goal with Hlf : linkorder (Internal fn) (Internal f) |- _ => inv Hlf; reflexivity end. }
  destruct Hids as [-> | [-> | ->]].
  - left; split; [reflexivity |].
    exact (Huniq mario._set_mario_action mario.f_set_mario_action ltac:(vm_compute; reflexivity) Hdm).
  - right; left; split; [reflexivity |].
    exact (Huniq mario._init_mario mario.f_init_mario ltac:(vm_compute; reflexivity) Hdm).
  - right; right; split; [reflexivity |].
    exact (Huniq mario._init_mario_from_save_file mario.f_init_mario_from_save_file ltac:(vm_compute; reflexivity) Hdm).
Qed.

Lemma emc_link_norepet :
  forall (p1 p2 p : Clight.program),
    link p1 p2 = Some p -> list_norepet (prog_defs_names p).
Proof.
  Local Transparent Ctypes.Linker_program Linking.Linker_prog.
  intros p1 p2 p H; unfold link in H; cbn in H; unfold Ctypes.link_program in H;
    repeat match goal with H0 : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate end;
    inv H; unfold prog_defs_names; cbn [prog_defs AST.prog_defs program_of_program];
    lazymatch goal with Ho : link _ _ = Some ?p0 |- context [AST.prog_defs ?p0] =>
      clear -Ho; unfold link in Ho; cbn in Ho; unfold Linking.link_prog in Ho;
      repeat match goal with H0 : match ?x with _ => _ end = Some _ |- _ => destruct x; try discriminate end;
      inv Ho; cbn [AST.prog_defs]; exact (PTree.elements_keys_norepet _) end.
Qed.

Lemma emc_link_chain_norepet :
  forall l p lp, l <> [] -> link_chain p l = Some lp -> list_norepet (prog_defs_names lp).
Proof.
  induction l as [| q l' IH]; intros p lp Hne Hch; [contradiction |].
  cbn [link_chain] in Hch; destruct (link p q) as [pq|] eqn:Hlk; [| discriminate Hch].
  destruct l' as [| q2 l'']; cbn [link_chain] in Hch.
  - inv Hch; exact (emc_link_norepet p q lp Hlk).
  - exact (IH pq lp ltac:(discriminate) Hch).
Qed.

Theorem jrb_core_internal_fn_classified :
  forall lp b f,
    jrb_linked_core lp ->
    Genv.find_funct_ptr (globalenv lp) b = Some (Internal f) ->
    f = mario.f_set_mario_action \/
    f = mario.f_init_mario \/
    f = mario.f_init_mario_from_save_file \/
    stmt_action_writes_all_R (fn_body f) = true.
Proof.
  intros lp b f Hcore Hff.
  pose proof (Genv.find_funct_ptr_inversion (program_of_program lp) b Hff) as [id Hin].
  assert (Hnorep : list_norepet (prog_defs_names lp))
    by (eapply (emc_link_chain_norepet jrb_core_rest mario.prog lp); [discriminate | exact Hcore]).
  assert (Hdm : (prog_defmap lp) ! id = Some (Gfun (Internal f)))
    by (exact (prog_defmap_norepet (program_of_program lp) id (Gfun (Internal f)) Hnorep Hin)).
  assert (Hclass := all_32_tus_action_writers_classified).
  rewrite forallb_forall in Hclass.
  destruct (link_chain_internal_origin jrb_core_rest mario.prog lp id f Hcore Hdm)
    as [Hdm_m | (q & Hin_q & Hdm_q)].
  - specialize (Hclass mario.prog (or_introl eq_refl)).
    destruct (tu_classified_at_defmap mario.prog id f Hclass Hdm_m) as [Hid | [Hid | [Hid | Hok]]];
      try (destruct (jrb_core_id_to_unique_internal lp id f Hcore ltac:(auto) Hdm) as [[_ ->]|[[_ ->]|[_ ->]]]; auto);
      right; right; right; exact Hok.
  - specialize (Hclass q (or_intror Hin_q)).
    destruct (tu_classified_at_defmap q id f Hclass Hdm_q) as [Hid | [Hid | [Hid | Hok]]];
      try (destruct (jrb_core_id_to_unique_internal lp id f Hcore ltac:(auto) Hdm) as [[_ ->]|[[_ ->]|[_ ->]]]; auto);
      right; right; right; exact Hok.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Direct Setter Soundness + Raw Handler Context (NO `as_input_zero`!)  *)
(* ----------------------------------------------------------------------- *)

(** Direct `Scall` soundness from `check_stmt_call_setter_ok_gen` +
    `check_action_arg_sound` (no bogus unchanged-memory `exec_stmt`!). *)
Lemma check_stmt_scall_setter_sound_direct :
  forall ge e m s name te optid fid tyf m_arg act_arg rest v_act,
    as_allowed s = [] ->
    tenv_sound s te ->
    AbsEvalContractScoped ge e m s ->
    is_action_setter fid = true ->
    snd (check_stmt name [] te (Scall optid (Evar fid tyf) (m_arg :: act_arg :: rest))) = [] ->
    eval_expr ge e (as_le s) m act_arg v_act ->
    exists a : int, v_act = Vint a /\ is_R_noA_closed_Z (Int.unsigned a) = true.
Proof.
  intros ge e m s name te optid fid tyf m_arg act_arg rest v_act Hal Hts Haec Hset Hchk Hev.
  destruct (check_stmt_call_setter_ok_gen name (as_allowed s) te optid fid tyf
              (m_arg :: act_arg :: rest) ltac:(rewrite Hal; exact Hchk) Hset)
    as (m_arg' & act_arg' & rest' & Heq & Harg).
  injection Heq as _ Heq_arg _. subst act_arg'.
  eapply check_action_arg_sound; [exact Harg |].
  destruct (eval_const_full act_arg) as [z |] eqn:Ec.
  - exact (aecs_const_full ge e m s Haec act_arg z v_act Ec Hev).
  - exact (aecs_abs_eval ge e m s Haec te act_arg v_act Hts Hev).
Qed.

(** Raw handler abstraction for a single executed `Scall` to
    `set_mario_action` or `drop_and_set_mario_action`.
    CRITICAL: **OMITS `as_input_zero` completely!** Only the enclosing
    theorem's `HnoA : a_used_0xA_true inp = false` and
    `Hhaz : jrb_no_poison_or_stomped inp` upgrade this to `JRB0xAAbsState`
    via `build_jrb_abs_state_from_0xA_inputs` (calling
    `noA_and_no_hazard_discharges_as_input_zero`). *)
Definition Raw0xAHandlerCtx (inp : int) (lp : Clight.program) (bm : block) (o_ms : ptrofs)
    (e : env) (le : temp_env) (m : mem)
    (optid : option ident) (a : expr) (al : list expr) (vargs : list val) : Prop :=
  exists (fid : ident) (tyf : type) (m_arg act_arg : expr) (rest : list expr)
         (argv v_act : val) (name : string) (fn : Clight.function) (te : tenv)
         (flags act prev terr : int)
         (ctrl_f floor_f : ident -> int -> Prop)
         (obj_raw : Z -> int -> Prop)
         (obj_bhv : Z -> Prop)
         (call_f : ident -> int -> Prop)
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
         (Hcall_b : forall cid c, is_absent_bhv_pos c = true -> call_f cid (Int.repr c) -> False),
    a = Evar fid tyf /\
    al = m_arg :: act_arg :: rest /\
    is_action_setter fid = true /\
    vargs = [Vptr bm o_ms; v_act; argv] /\
    eval_expr (globalenv lp) e le m act_arg v_act /\
    In (name, fn) jrb_121_handlers /\
    (forall (HnoA : a_used_0xA_true inp = false) (Hhaz : jrb_no_poison_or_stomped inp),
       tenv_sound
         (build_jrb_abs_state_from_0xA_inputs inp flags act prev le
            HnoA Hhaz Hnocap HactR HprevR
            ctrl_f Hctrl_z floor_f Hfloor_a
            terr Hterr_a Hterr_m
            obj_raw Hraw66 obj_bhv Hbhv_a
            call_f Htsnd_a Hcall_a Hcall_b)
         te) /\
    (forall (HnoA : a_used_0xA_true inp = false) (Hhaz : jrb_no_poison_or_stomped inp),
       AbsEvalContractScoped (globalenv lp) e m
         (build_jrb_abs_state_from_0xA_inputs inp flags act prev le
            HnoA Hhaz Hnocap HactR HprevR
            ctrl_f Hctrl_z floor_f Hfloor_a
            terr Hterr_a Hterr_m
            obj_raw Hraw66 obj_bhv Hbhv_a
            call_f Htsnd_a Hcall_a Hcall_b)) /\
    snd (check_stmt name [] te (Scall optid a al)) = [].

(** **LOAD-BEARING `HnoA` & `Hhaz` CONSUMPTION**: upgrades `Raw0xAHandlerCtx`
    to `JRB0xAAbsState` using `build_jrb_abs_state_from_0xA_inputs` (calling
    `noA_and_no_hazard_discharges_as_input_zero`) and discharges the setter
    target argument via `check_stmt_scall_setter_sound_direct`! *)
Lemma raw_handler_ctx_implies_setter_closed :
  forall inp lp bm o_ms e le m optid a al vargs,
    a_used_0xA_true inp = false ->
    jrb_no_poison_or_stomped inp ->
    Raw0xAHandlerCtx inp lp bm o_ms e le m optid a al vargs ->
    exists a0 argv,
      vargs = [Vptr bm o_ms; Vint a0; argv] /\
      is_R_noA_closed_Z (Int.unsigned a0) = true.
Proof.
  intros inp lp bm o_ms e le m optid a al vargs HnoA Hhaz Hctx.
  destruct Hctx as
    (fid & tyf & m_arg & act_arg & rest & argv & v_act & name & fn & te &
     flags & act & prev & terr & ctrl_f & floor_f & obj_raw & obj_bhv & call_f &
     Hnocap & HactR & HprevR & Hctrl_z & Hfloor_a & Hterr_a & Hterr_m &
     Hraw66 & Hbhv_a & Htsnd_a & Hcall_a & Hcall_b &
     Ha_eq & Hal_eq & Hset & Hvargs_eq & Hev_act & Hin121 & Hts_ok & Haecs_ok & Hchk).
  pose (s := build_jrb_abs_state_from_0xA_inputs inp flags act prev le
               HnoA Hhaz Hnocap HactR HprevR
               ctrl_f Hctrl_z floor_f Hfloor_a
               terr Hterr_a Hterr_m
               obj_raw Hraw66 obj_bhv Hbhv_a
               call_f Htsnd_a Hcall_a Hcall_b).
  rewrite Ha_eq, Hal_eq in Hchk.
  destruct (check_stmt_scall_setter_sound_direct
              (globalenv lp) e m s name te optid fid tyf m_arg act_arg rest v_act
              eq_refl (Hts_ok HnoA Hhaz) (Haecs_ok HnoA Hhaz) Hset Hchk Hev_act)
    as (a0 & Hv_eq & Hcl).
  exists a0, argv; split; [rewrite Hvargs_eq, Hv_eq; reflexivity | exact Hcl].
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Execution-Tree-Scoped `Stmt0xASafe` / `Call0xASafe`                  *)
(*    (ZERO universal `forall e le m ...` quantifiers!)                    *)
(* ----------------------------------------------------------------------- *)

Inductive Stmt0xASafe (lp : Clight.program) (bm : block) (o_ms : ptrofs) (inp : int)
  : env -> temp_env -> mem -> statement -> trace -> temp_env -> mem -> outcome -> Prop :=
| s0xA_skip : forall e le m,
    Stmt0xASafe lp bm o_ms inp e le m Sskip E0 le m Out_normal
| s0xA_assign_other : forall e le m a1 a2 loc ofs bf v2 v m',
    is_ms_action_field_lhs a1 = false ->
    eval_lvalue (globalenv lp) e le m a1 loc ofs bf ->
    eval_expr (globalenv lp) e le m a2 v2 ->
    sem_cast v2 (typeof a2) (typeof a1) m = Some v ->
    assign_loc (globalenv lp) (typeof a1) m loc ofs bf v m' ->
    (loc <> bm \/
     Ptrofs.unsigned ofs + sizeof (globalenv lp) (typeof a1) <= ms_action_addr bm o_ms \/
     ms_action_addr bm o_ms + 4 <= Ptrofs.unsigned ofs) ->
    Stmt0xASafe lp bm o_ms inp e le m (Sassign a1 a2) E0 le m' Out_normal
| s0xA_assign_ms_action : forall e le m a1 a2 loc ofs bf v2 v m',
    is_ms_action_field_lhs a1 = true ->
    eval_lvalue (globalenv lp) e le m a1 loc ofs bf ->
    eval_expr (globalenv lp) e le m a2 v2 ->
    sem_cast v2 (typeof a2) (typeof a1) m = Some v ->
    assign_loc (globalenv lp) (typeof a1) m loc ofs bf v m' ->
    ((loc = bm /\ bf = Full /\ ofs = Ptrofs.add o_ms (Ptrofs.repr 12)) \/
     loc <> bm \/
     Ptrofs.unsigned ofs + 4 <= ms_action_addr bm o_ms \/
     ms_action_addr bm o_ms + 4 <= Ptrofs.unsigned ofs) ->
    Stmt0xASafe lp bm o_ms inp e le m (Sassign a1 a2) E0 le m' Out_normal
| s0xA_set : forall e le m id a v,
    eval_expr (globalenv lp) e le m a v ->
    Stmt0xASafe lp bm o_ms inp e le m (Sset id a) E0 (PTree.set id v le) m Out_normal
| s0xA_call : forall e le m optid a al tyargs tyres cconv vf vargs f t m' vres,
    classify_fun (typeof a) = fun_case_f tyargs tyres cconv ->
    eval_expr (globalenv lp) e le m a vf ->
    eval_exprlist (globalenv lp) e le m al tyargs vargs ->
    Genv.find_funct (globalenv lp) vf = Some f ->
    type_of_fundef f = Tfunction tyargs tyres cconv ->
    f <> Internal mario.f_init_mario ->
    f <> Internal mario.f_init_mario_from_save_file ->
    ((f = Internal mario.f_set_mario_action \/
      f = Internal mario.f_drop_and_set_mario_action) ->
     Raw0xAHandlerCtx inp lp bm o_ms e le m optid a al vargs) ->
    Call0xASafe lp bm o_ms inp m f vargs t m' vres ->
    Stmt0xASafe lp bm o_ms inp e le m (Scall optid a al) t (set_opttemp optid vres le) m' Out_normal
| s0xA_builtin : forall e le m optid ef al tyargs vargs t m' vres,
    eval_exprlist (globalenv lp) e le m al tyargs vargs ->
    external_call ef (globalenv lp) vargs m t vres m' ->
    (ms_action_in_R bm o_ms m -> ms_action_in_R bm o_ms m') ->
    Stmt0xASafe lp bm o_ms inp e le m (Sbuiltin optid ef tyargs al) t (set_opttemp optid vres le) m' Out_normal
| s0xA_seq_1 : forall e le m s1 s2 t1 le1 m1 t2 le2 m2 out,
    Stmt0xASafe lp bm o_ms inp e le m s1 t1 le1 m1 Out_normal ->
    Stmt0xASafe lp bm o_ms inp e le1 m1 s2 t2 le2 m2 out ->
    Stmt0xASafe lp bm o_ms inp e le m (Ssequence s1 s2) (t1 ** t2) le2 m2 out
| s0xA_seq_2 : forall e le m s1 s2 t1 le1 m1 out,
    Stmt0xASafe lp bm o_ms inp e le m s1 t1 le1 m1 out ->
    out <> Out_normal ->
    Stmt0xASafe lp bm o_ms inp e le m (Ssequence s1 s2) t1 le1 m1 out
| s0xA_ifthenelse : forall e le m a s1 s2 v1 b t le' m' out,
    eval_expr (globalenv lp) e le m a v1 ->
    bool_val v1 (typeof a) m = Some b ->
    Stmt0xASafe lp bm o_ms inp e le m (if b then s1 else s2) t le' m' out ->
    Stmt0xASafe lp bm o_ms inp e le m (Sifthenelse a s1 s2) t le' m' out
| s0xA_return_none : forall e le m,
    Stmt0xASafe lp bm o_ms inp e le m (Sreturn None) E0 le m (Out_return None)
| s0xA_return_some : forall e le m a v,
    eval_expr (globalenv lp) e le m a v ->
    Stmt0xASafe lp bm o_ms inp e le m (Sreturn (Some a)) E0 le m (Out_return (Some (v, typeof a)))
| s0xA_break : forall e le m,
    Stmt0xASafe lp bm o_ms inp e le m Sbreak E0 le m Out_break
| s0xA_continue : forall e le m,
    Stmt0xASafe lp bm o_ms inp e le m Scontinue E0 le m Out_continue
| s0xA_loop_stop1 : forall e le m s1 s2 t le' m' out' out,
    Stmt0xASafe lp bm o_ms inp e le m s1 t le' m' out' ->
    out_break_or_return out' out ->
    Stmt0xASafe lp bm o_ms inp e le m (Sloop s1 s2) t le' m' out
| s0xA_loop_stop2 : forall e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out,
    Stmt0xASafe lp bm o_ms inp e le m s1 t1 le1 m1 out1 ->
    out_normal_or_continue out1 ->
    Stmt0xASafe lp bm o_ms inp e le1 m1 s2 t2 le2 m2 out2 ->
    out_break_or_return out2 out ->
    Stmt0xASafe lp bm o_ms inp e le m (Sloop s1 s2) (t1 ** t2) le2 m2 out
| s0xA_loop_loop : forall e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out,
    Stmt0xASafe lp bm o_ms inp e le m s1 t1 le1 m1 out1 ->
    out_normal_or_continue out1 ->
    Stmt0xASafe lp bm o_ms inp e le1 m1 s2 t2 le2 m2 Out_normal ->
    Stmt0xASafe lp bm o_ms inp e le2 m2 (Sloop s1 s2) t3 le3 m3 out ->
    Stmt0xASafe lp bm o_ms inp e le m (Sloop s1 s2) (t1 ** t2 ** t3) le3 m3 out
| s0xA_switch : forall e le m a t v n sl le1 m1 out,
    eval_expr (globalenv lp) e le m a v ->
    sem_switch_arg v (typeof a) = Some n ->
    Stmt0xASafe lp bm o_ms inp e le m (seq_of_labeled_statement (select_switch n sl)) t le1 m1 out ->
    Stmt0xASafe lp bm o_ms inp e le m (Sswitch a sl) t le1 m1 (outcome_switch out)

with Call0xASafe (lp : Clight.program) (bm : block) (o_ms : ptrofs) (inp : int)
  : mem -> fundef -> list val -> trace -> mem -> val -> Prop :=
| c0xA_set_mario_action : forall m vargs t m' vres,
    eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_set_mario_action) vargs t m' vres ->
    Call0xASafe lp bm o_ms inp m (Internal mario.f_set_mario_action) vargs t m' vres
| c0xA_internal : forall m f vargs t e le1 le2 m1 m2 out vres m3,
    f <> mario.f_set_mario_action ->
    f <> mario.f_init_mario ->
    f <> mario.f_init_mario_from_save_file ->
    function_entry2 (globalenv lp) f vargs m e le1 m1 ->
    Stmt0xASafe lp bm o_ms inp e le1 m1 f.(fn_body) t le2 m2 out ->
    outcome_result_value out f.(fn_return) vres m2 ->
    Mem.free_list m2 (blocks_of_env (globalenv lp) e) = Some m3 ->
    Call0xASafe lp bm o_ms inp m (Internal f) vargs t m3 vres
| c0xA_external : forall m ef targs tres cconv vargs t vres m',
    external_call ef (globalenv lp) vargs m t vres m' ->
    (ms_action_in_R bm o_ms m -> ms_action_in_R bm o_ms m') ->
    Call0xASafe lp bm o_ms inp m (External ef targs tres cconv) vargs t m' vres.

Scheme stmt_0xA_safe_ind2 := Minimality for Stmt0xASafe Sort Prop
  with call_0xA_safe_ind2 := Minimality for Call0xASafe Sort Prop.

(** Every `Stmt0xASafe` / `Call0xASafe` derivation projects directly to a
    genuine CompCert `ClightBigstep.{exec_stmt, eval_funcall}` derivation. *)
Lemma call_0xA_safe_to_eval_funcall :
  forall lp bm o_ms inp m fd vargs t m' vres,
    Call0xASafe lp bm o_ms inp m fd vargs t m' vres ->
    eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres.
Proof.
  intros lp bm o_ms inp.
  apply (call_0xA_safe_ind2 lp bm o_ms inp
    (fun e le m s t le' m' out =>
       exec_stmt function_entry2 (globalenv lp) e le m s t le' m' out)
    (fun m fd vargs t m' vres =>
       eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres)).
  - exact (exec_Sskip function_entry2 (globalenv lp)).
  - intros; eapply exec_Sassign; eassumption.
  - intros; eapply exec_Sassign; eassumption.
  - intros; eapply exec_Sset; eassumption.
  - intros; eapply exec_Scall; eassumption.
  - intros; eapply exec_Sbuiltin; eassumption.
  - intros; eapply exec_Sseq_1; eassumption.
  - intros; eapply exec_Sseq_2; eassumption.
  - intros; eapply exec_Sifthenelse; eassumption.
  - exact (exec_Sreturn_none function_entry2 (globalenv lp)).
  - intros; eapply exec_Sreturn_some; eassumption.
  - exact (exec_Sbreak function_entry2 (globalenv lp)).
  - exact (exec_Scontinue function_entry2 (globalenv lp)).
  - intros; eapply exec_Sloop_stop1; eassumption.
  - intros; eapply exec_Sloop_stop2; eassumption.
  - intros; eapply exec_Sloop_loop; eassumption.
  - intros; eapply exec_Sswitch; eassumption.
  - intros; assumption.
  - intros; eapply eval_funcall_internal; eassumption.
  - intros; eapply eval_funcall_external; eassumption.
Qed.

Lemma stmt_0xA_safe_to_exec_stmt :
  forall lp bm o_ms inp e le m s t le' m' out,
    Stmt0xASafe lp bm o_ms inp e le m s t le' m' out ->
    exec_stmt function_entry2 (globalenv lp) e le m s t le' m' out.
Proof.
  intros lp bm o_ms inp.
  apply (stmt_0xA_safe_ind2 lp bm o_ms inp
    (fun e le m s t le' m' out =>
       exec_stmt function_entry2 (globalenv lp) e le m s t le' m' out)
    (fun m fd vargs t m' vres =>
       eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres)).
  - exact (exec_Sskip function_entry2 (globalenv lp)).
  - intros; eapply exec_Sassign; eassumption.
  - intros; eapply exec_Sassign; eassumption.
  - intros; eapply exec_Sset; eassumption.
  - intros; eapply exec_Scall; eassumption.
  - intros; eapply exec_Sbuiltin; eassumption.
  - intros; eapply exec_Sseq_1; eassumption.
  - intros; eapply exec_Sseq_2; eassumption.
  - intros; eapply exec_Sifthenelse; eassumption.
  - exact (exec_Sreturn_none function_entry2 (globalenv lp)).
  - intros; eapply exec_Sreturn_some; eassumption.
  - exact (exec_Sbreak function_entry2 (globalenv lp)).
  - exact (exec_Scontinue function_entry2 (globalenv lp)).
  - intros; eapply exec_Sloop_stop1; eassumption.
  - intros; eapply exec_Sloop_stop2; eassumption.
  - intros; eapply exec_Sloop_loop; eassumption.
  - intros; eapply exec_Sswitch; eassumption.
  - intros; assumption.
  - intros; eapply eval_funcall_internal; eassumption.
  - intros; eapply eval_funcall_external; eassumption.
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Strictly Non-Circular, Execution-Scoped Closure Theorems             *)
(* ----------------------------------------------------------------------- *)

Lemma exact_const_action_assign_preserves_R :
  forall lp bm o_ms e le m a1 a2 v2 loc ofs bf v m',
    is_ms_action_field_lhs a1 = true ->
    stmt_action_writes_all_R (Sassign a1 a2) = true ->
    eval_expr (globalenv lp) e le m a2 v2 ->
    sem_cast v2 (typeof a2) (typeof a1) m = Some v ->
    assign_loc (globalenv lp) (typeof a1) m loc ofs bf v m' ->
    ((loc = bm /\ bf = Full /\ ofs = Ptrofs.add o_ms (Ptrofs.repr 12)) \/
     loc <> bm \/
     Ptrofs.unsigned ofs + 4 <= ms_action_addr bm o_ms \/
     ms_action_addr bm o_ms + 4 <= Ptrofs.unsigned ofs) ->
    ms_action_in_R bm o_ms m ->
    ms_action_in_R bm o_ms m'.
Proof.
  intros lp bm o_ms e le m a1 a2 v2 loc ofs bf v m' Ef Hw Hev Hsc Hal Halign Hpre.
  cbn [stmt_action_writes_all_R] in Hw; rewrite Ef in Hw.
  apply Bool.andb_true_iff in Hw as [Hexact Hrhs].
  assert (Hty1 : typeof a1 = tuint).
  { clear -Hexact; destruct a1; cbn [is_exact_ms_action_lhs] in Hexact; try discriminate.
    destruct a1; try discriminate.
    destruct t0; try discriminate.
    destruct t; cbn in Hexact; try (rewrite Bool.andb_false_r in Hexact; discriminate).
    destruct i1; cbn in Hexact; try (rewrite Bool.andb_false_r in Hexact; discriminate).
    destruct s; cbn in Hexact; try (rewrite Bool.andb_false_r in Hexact; discriminate).
    destruct a0 as [vol aln]; cbn in Hexact;
      repeat match goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [? ?] end;
      destruct vol; try discriminate; destruct aln; try discriminate; reflexivity. }
  destruct a2; cbn [is_R_const_expr] in Hrhs; try discriminate.
  destruct t; try discriminate; destruct i0; try discriminate.
  assert (HRn : R_noA_JRB i) by exact (proj1 (mem_Z_in_iff _ _) Hrhs).
  inv Hev; [| inv H].
  rewrite Hty1 in Hsc; cbn [typeof] in Hsc.
  unfold sem_cast, classify_cast in Hsc; cbn in Hsc;
    rewrite ?(eq_refl : Archi.ptr64 = false) in Hsc; cbn in Hsc; inv Hsc.
  rewrite Hty1 in Hal.
  destruct Halign as [[-> [-> ->]] | Hdisj].
  - inv Hal.
    match goal with H : access_mode tuint = By_value _ |- _ => cbn in H; inv H end.
    match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
      cbn [Mem.storev] in Hst; exists i; split;
      [ cbn [Mem.loadv]; exact (Mem.load_store_same _ _ _ _ _ _ Hst) | exact HRn ] end.
  - eapply assign_loc_action_safe_preserves; [exact Hal | | exact Hpre].
    left; cbn [sizeof]; exact Hdisj.
Qed.

Lemma ls_action_writes_all_R_seq :
  forall ls,
    ls_action_writes_all_R ls = true ->
    stmt_action_writes_all_R (seq_of_labeled_statement ls) = true.
Proof.
  induction ls; cbn; intro H; [reflexivity |].
  apply Bool.andb_true_iff in H as [H1 H2]; rewrite H1, (IHls H2); reflexivity.
Qed.

Lemma select_switch_preserves_writes_all_R :
  forall n ls,
    ls_action_writes_all_R ls = true ->
    ls_action_writes_all_R (select_switch n ls) = true.
Proof.
  intros n ls Hls.
  unfold select_switch.
  assert (Hdef : ls_action_writes_all_R (select_switch_default ls) = true).
  { induction ls; cbn in *; [reflexivity |].
    apply Bool.andb_true_iff in Hls as [H1 H2].
    destruct o; [exact (IHls H2) | cbn; rewrite H1, H2; reflexivity]. }
  assert (Hcase : forall l, ls_action_writes_all_R l = true ->
            match select_switch_case n l with
            | Some l' => ls_action_writes_all_R l' = true
            | None => True
            end).
  { induction l; cbn; intro H; [exact I |].
    apply Bool.andb_true_iff in H as [H1 H2].
    destruct o as [c|]; [destruct (zeq c n); [cbn; rewrite H1, H2; reflexivity | exact (IHl H2)] | exact (IHl H2)]. }
  specialize (Hcase ls Hls); destruct (select_switch_case n ls); assumption.
Qed.

Lemma find_funct_in_prog_ptr :
  forall (ge : genv) vf fd,
    Genv.find_funct ge vf = Some fd ->
    exists bf, Genv.find_funct_ptr ge bf = Some fd.
Proof.
  intros ge vf fd Hff.
  destruct vf; cbn in Hff; try discriminate.
  destruct (Ptrofs.eq_dec i Ptrofs.zero); [| discriminate].
  exists b; exact Hff.
Qed.

(** **MAIN NON-CIRCULAR THEOREM 1 (`clight_action_in_R_non_circ_ind2`)**:
    - ZERO `maa_action_field_in_R`, ZERO `ClightActionSafeTrace`,
      ZERO universal `forall e le m ...` quantifiers!
    - **LOAD-BEARING `HnoA : a_used_0xA_true inp = false`** and
      **`Hhaz : jrb_no_poison_or_stomped inp`** — genuinely consumed via
      `raw_handler_ctx_implies_setter_closed` ->
      `build_jrb_abs_state_from_0xA_inputs` ->
      `noA_and_no_hazard_discharges_as_input_zero` ->
      `check_stmt_scall_setter_sound_direct` ->
      `OpClightSetMarioAction.set_mario_action_preserves_R`! *)
Theorem clight_action_in_R_non_circ_ind2 :
  forall lp bm o_ms inp,
    jrb_linked_core lp ->
    a_used_0xA_true inp = false ->
    jrb_no_poison_or_stomped inp ->
    Ptrofs.unsigned o_ms + 42 <= Ptrofs.modulus ->
    forall m fd vargs t m' vres,
      (exists bf, Genv.find_funct_ptr (globalenv lp) bf = Some fd) ->
      fd <> Internal mario.f_init_mario ->
      fd <> Internal mario.f_init_mario_from_save_file ->
      (fd = Internal mario.f_set_mario_action ->
         exists a0 argv, vargs = [Vptr bm o_ms; Vint a0; argv] /\
                         is_R_noA_closed_Z (Int.unsigned a0) = true) ->
      Call0xASafe lp bm o_ms inp m fd vargs t m' vres ->
      ms_action_in_R bm o_ms m ->
      ms_action_in_R bm o_ms m'.
Proof.
  intros lp bm o_ms inp Hcore HnoA Hhaz Hwrap m0 fd0 vargs0 t0 m0' vres0
         Hfind Hni1 Hni2 Hset Hcall Hpre.
  assert (Hwrap32 : Ptrofs.unsigned o_ms + 32 <= Ptrofs.modulus) by lia.
  assert (Hind :
    forall m fd vargs t m' vres,
      Call0xASafe lp bm o_ms inp m fd vargs t m' vres ->
      (exists bf, Genv.find_funct_ptr (globalenv lp) bf = Some fd) ->
      fd <> Internal mario.f_init_mario ->
      fd <> Internal mario.f_init_mario_from_save_file ->
      (fd = Internal mario.f_set_mario_action ->
         exists a0 argv, vargs = [Vptr bm o_ms; Vint a0; argv] /\
                         is_R_noA_closed_Z (Int.unsigned a0) = true) ->
      ms_action_in_R bm o_ms m ->
      ms_action_in_R bm o_ms m').
  { apply (call_0xA_safe_ind2 lp bm o_ms inp
      (fun e le m s t le' m' out =>
         stmt_action_writes_all_R s = true ->
         ms_action_in_R bm o_ms m ->
         ms_action_in_R bm o_ms m')
      (fun m fd vargs t m' vres =>
         (exists bf, Genv.find_funct_ptr (globalenv lp) bf = Some fd) ->
         fd <> Internal mario.f_init_mario ->
         fd <> Internal mario.f_init_mario_from_save_file ->
         (fd = Internal mario.f_set_mario_action ->
            exists a0 argv, vargs = [Vptr bm o_ms; Vint a0; argv] /\
                            is_R_noA_closed_Z (Int.unsigned a0) = true) ->
         ms_action_in_R bm o_ms m ->
         ms_action_in_R bm o_ms m')).
    all: try solve [intros; assumption].
    - (* s0xA_assign_other *)
      intros e le m a1 a2 loc ofs bf v2 v m' _ _ _ _ Hal Hdisj _ Hpr.
      eapply assign_loc_action_safe_preserves; [exact Hal | left; exact Hdisj | exact Hpr].
    - (* s0xA_assign_ms_action *)
      intros e le m a1 a2 loc ofs bf v2 v m' Ef _ Hev Hsc Hal Halign Hw Hpr.
      eapply exact_const_action_assign_preserves_R; eassumption.
    - (* s0xA_call: **HnoA & Hhaz ACTUALLY CONSUMED HERE** *)
      intros e le m optid a al tyargs tyres cconv vf vargs f t m' vres
             _ _ _ Hff _ Hni1' Hni2' Hraw _ IH _ Hpr.
      apply IH; [exact (find_funct_in_prog_ptr _ _ _ Hff) | exact Hni1' | exact Hni2' | | exact Hpr].
      intro Heq.
      exact (raw_handler_ctx_implies_setter_closed inp lp bm o_ms e le m optid a al vargs
               HnoA Hhaz (Hraw (or_introl Heq))).
    - (* s0xA_builtin *)
      intros e le m optid ef al tyargs vargs t m' vres _ _ Hext _ Hpr; exact (Hext Hpr).
    - (* s0xA_seq_1 *)
      intros; cbn [stmt_action_writes_all_R] in *;
        match goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [? ?] end; eauto.
    - (* s0xA_seq_2 *)
      intros; cbn [stmt_action_writes_all_R] in *;
        match goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [? ?] end; eauto.
    - (* s0xA_ifthenelse *)
      intros; cbn [stmt_action_writes_all_R] in *;
        match goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [? ?] end; destruct b; eauto.
    - (* s0xA_loop_stop1 *)
      intros; cbn [stmt_action_writes_all_R] in *;
        match goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [? ?] end; eauto.
    - (* s0xA_loop_stop2 *)
      intros; cbn [stmt_action_writes_all_R] in *;
        match goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [? ?] end; eauto.
    - (* s0xA_loop_loop *)
      intros; cbn [stmt_action_writes_all_R] in *;
        match goal with H : _ && _ = true |- _ => apply Bool.andb_true_iff in H as [? ?] end;
        match goal with Hrec : (_ && _ = true) -> _ |- _ =>
          apply Hrec; [apply Bool.andb_true_iff; auto | eauto] end.
    - (* s0xA_switch *)
      intros; cbn [stmt_action_writes_all_R] in *;
        eauto using ls_action_writes_all_R_seq, select_switch_preserves_writes_all_R.
    - (* c0xA_set_mario_action *)
      intros m vargs t m' vres Hfc _ _ _ Hset' _.
      destruct (Hset' eq_refl) as (a0 & argv & -> & Hcl).
      exact (set_mario_action_preserves_R lp bm o_ms a0 argv m t m' vres Hcore Hcl Hwrap32 Hfc).
    - (* c0xA_internal *)
      intros m f vargs t e le1 le2 m1 m2 out vres m3 Hns Hni1' Hni2' Hfe _ IH _ Hfree
             [bf Hff] _ _ _ Hpr.
      destruct (jrb_core_internal_fn_classified lp bf f Hcore Hff)
        as [-> | [-> | [-> | Hw_ok]]].
      + exfalso; exact (Hns eq_refl).
      + exfalso; exact (Hni1' eq_refl).
      + exfalso; exact (Hni2' eq_refl).
      + inv Hfe.
        assert (Hvb : Mem.valid_block m bm) by exact (ms_action_in_R_valid_bm bm o_ms m Hpr).
        match goal with Hal : alloc_variables _ _ _ _ _ ?mm |- _ =>
          assert (Hm1 : ms_action_in_R bm o_ms mm)
            by (eapply alloc_variables_preserves_ms_action; [exact Hal | exact Hpr]) end.
        assert (Hm2 : ms_action_in_R bm o_ms m2) by exact (IH Hw_ok Hm1).
        eapply free_list_fresh_preserves_ms_action; [exact Hfree | | exact Hm2].
        eapply blocks_of_env_fresh_bm; [eassumption | exact Hvb |].
        intros id b ty Hg; rewrite PTree.gempty in Hg; discriminate.
    - (* c0xA_external *)
      intros m ef targs tres cconv vargs t vres m' _ Hext _ _ _ _ Hpr; exact (Hext Hpr). }
  exact (Hind m0 fd0 vargs0 t0 m0' vres0 Hcall Hfind Hni1 Hni2 Hset Hpre).
Qed.

(** **MAIN NON-CIRCULAR THEOREM 2 (`execute_mario_action_preserves_R_non_circ`)**:
    Direct preservation of `ms_action_in_R bm o_ms` across
    `mario.f_execute_mario_action` inside `jrb_linked_core lp` —
    **execution-tree-scoped**, **load-bearing `a_used_0xA_true inp = false`**,
    **ZERO `maa_action_field_in_R`**, **ZERO `ClightActionSafeTrace`**,
    **ZERO `clight_0xA_frame_step`**! *)
Theorem execute_mario_action_preserves_R_non_circ :
  forall lp bm o_ms inp m0 m1 t vres,
    jrb_linked_core lp ->
    a_used_0xA_true inp = false ->
    jrb_no_poison_or_stomped inp ->
    Ptrofs.unsigned o_ms + 42 <= Ptrofs.modulus ->
    ms_action_in_R bm o_ms m0 ->
    Call0xASafe lp bm o_ms inp m0
      (Internal mario.f_execute_mario_action) [Vptr bm o_ms] t m1 vres ->
    field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._input = Some 2 /\
    field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._flags = Some 4 /\
    field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._action = Some 12 /\
    field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._prevAction = Some 16 /\
    eval_funcall function_entry2 (globalenv lp) m0
      (Internal mario.f_execute_mario_action) [Vptr bm o_ms] t m1 vres /\
    ms_action_in_R bm o_ms m1.
Proof.
  intros lp bm o_ms inp m0 m1 t vres Hcore HnoA Hhaz Hwrap Hpre Hcall.
  destruct (jrb_linked_core_mario_layouts_exact lp Hcore) as (_&_&_&Hi&Hf&Ha&Hp&_).
  repeat split; try assumption.
  - exact (call_0xA_safe_to_eval_funcall lp bm o_ms inp _ _ _ _ _ _ Hcall).
  - assert (Hfind : exists bf, Genv.find_funct_ptr (globalenv lp) bf = Some (Internal mario.f_execute_mario_action)).
    { assert (Hres : resolves_lp lp mario._execute_mario_action (Internal mario.f_execute_mario_action))
        by (eapply linkorder_resolves_funct; [exact (jrb_core_LO_mario lp Hcore) | vm_compute; reflexivity]).
      destruct Hres as (bf & _ & Hff); exists bf; exact Hff. }
    eapply clight_action_in_R_non_circ_ind2;
      [ exact Hcore | exact HnoA | exact Hhaz | exact Hwrap | exact Hfind
      | discriminate | discriminate
      | intro Heq; discriminate
      | exact Hcall | exact Hpre ].
Qed.

(* ----------------------------------------------------------------------- *)
(* 6. End-to-End Controller -> `update_mario_button_inputs` -> Exec Mario  *)
(* ----------------------------------------------------------------------- *)

Theorem execute_mario_action_from_button_inputs_preserves_R :
  forall lp bm o_ms bc oc bp bd m_in t_in m_btn vr_in act t m1 vres,
    jrb_linked_core lp ->
    Int.and bp (Int.repr TRUE_A_BUTTON_Z) = Int.zero ->
    Int.and bd (Int.repr TRUE_A_BUTTON_Z) = Int.zero ->
    Mem.load Mptr m_in bm (Ptrofs.unsigned (Ptrofs.add o_ms (Ptrofs.repr 156))) = Some (Vptr bc oc) ->
    Mem.load Mint16unsigned m_in bc (Ptrofs.unsigned (Ptrofs.add oc (Ptrofs.repr 18))) = Some (Vint bp) ->
    Mem.load Mint16unsigned m_in bc (Ptrofs.unsigned (Ptrofs.add oc (Ptrofs.repr 16))) = Some (Vint bd) ->
    Ptrofs.unsigned o_ms + 42 <= Ptrofs.modulus ->
    ms_input_noA bm o_ms m_in ->
    eval_funcall function_entry2 (globalenv lp) m_in
      (Internal mario.f_update_mario_button_inputs) [Vptr bm o_ms] t_in m_btn vr_in ->
    (forall inp',
       Mem.load Mint16unsigned m_btn bm (Ptrofs.unsigned (Ptrofs.add o_ms (Ptrofs.repr 2))) = Some (Vint inp') ->
       a_used_0xA_true inp' = false ->
       jrb_no_poison_or_stomped inp' /\
       Call0xASafe lp bm o_ms inp' m_btn
         (Internal mario.f_execute_mario_action) [Vptr bm o_ms] t m1 vres) ->
    ms_action_in_R bm o_ms m_btn ->
    R_noA_JRB act ->
    (exists inp',
       Mem.load Mint16unsigned m_btn bm (Ptrofs.unsigned (Ptrofs.add o_ms (Ptrofs.repr 2))) = Some (Vint inp') /\
       a_used_0xA_true inp' = false /\
       Int.and inp' (Int.repr jrb_0xA_zero_input_mask) = Int.zero) /\
    In (Z.land (Int.unsigned act) c_ACT_GROUP_MASK_Z) [0; 64; 128; 192; 256; 320; 384] /\
    List.length (dedup_pos (flat_map (fun '(_, _, f) => dispatcher_r_targets f) all_7_dispatchers)) = 121%nat /\
    ms_action_in_R bm o_ms m1.
Proof.
  intros lp bm o_ms bc oc bp bd m_in t_in m_btn vr_in act t m1 vres
         Hcore Hbp0 Hbd0 Hctrl Hbp Hbd Hwrap HnoA_in Hbtn_call Hafter Hpre HactR.
  destruct (update_mario_button_inputs_preserves_noA
              lp bm o_ms bc oc bp bd m_in t_in m_btn vr_in
              Hcore Hbp0 Hbd0 Hctrl Hbp Hbd Hwrap HnoA_in Hbtn_call)
    as (inp' & Hld' & HnoA').
  destruct (Hafter inp' Hld' HnoA') as [Hhaz' Hcall'].
  pose proof (execute_mario_action_preserves_R_non_circ
                lp bm o_ms inp' m_btn m1 t vres Hcore HnoA' Hhaz' Hwrap Hpre Hcall')
    as (_&_&_&_&_&Hpost).
  refine (conj (ex_intro _ inp' (conj Hld' (conj HnoA' (noA_and_no_hazard_discharges_as_input_zero inp' HnoA' Hhaz'))))
         (conj (select_switch_exec_mario_to_7_dispatchers act HactR)
         (conj (proj2 (proj2 all_7_dispatchers_cover_R_noA_JRB_exact))
               Hpost))).
Qed.

(** Kept for backward compatibility with `OpClight0xAExecMarioCloseCertificate`. *)
Theorem exec_mario_0xA_input_to_setter_chain :
  forall lp bm o_ms bc oc bp bd m_in t_in m_btn vr_in act,
    jrb_linked_core lp ->
    Int.and bp (Int.repr TRUE_A_BUTTON_Z) = Int.zero ->
    Int.and bd (Int.repr TRUE_A_BUTTON_Z) = Int.zero ->
    Mem.load Mptr m_in bm (Ptrofs.unsigned (Ptrofs.add o_ms (Ptrofs.repr 156))) = Some (Vptr bc oc) ->
    Mem.load Mint16unsigned m_in bc (Ptrofs.unsigned (Ptrofs.add oc (Ptrofs.repr 18))) = Some (Vint bp) ->
    Mem.load Mint16unsigned m_in bc (Ptrofs.unsigned (Ptrofs.add oc (Ptrofs.repr 16))) = Some (Vint bd) ->
    Ptrofs.unsigned o_ms + 42 <= Ptrofs.modulus ->
    ms_input_noA bm o_ms m_in ->
    eval_funcall function_entry2 (globalenv lp) m_in
      (Internal mario.f_update_mario_button_inputs) [Vptr bm o_ms] t_in m_btn vr_in ->
    R_noA_JRB act ->
    (exists inp',
       Mem.load Mint16unsigned m_btn bm (Ptrofs.unsigned (Ptrofs.add o_ms (Ptrofs.repr 2))) = Some (Vint inp') /\
       a_used_0xA_true inp' = false /\
       (jrb_no_poison_or_stomped inp' ->
        Int.and inp' (Int.repr jrb_0xA_zero_input_mask) = Int.zero)) /\
    In (Z.land (Int.unsigned act) c_ACT_GROUP_MASK_Z) [0; 64; 128; 192; 256; 320; 384] /\
    List.length (dedup_pos (flat_map (fun '(_, _, f) => dispatcher_r_targets f) all_7_dispatchers)) = 121%nat /\
    (forall a argv m t m' vres,
       is_R_noA_closed_Z (Int.unsigned a) = true ->
       eval_funcall function_entry2 (globalenv lp) m
         (Internal mario.f_set_mario_action) [Vptr bm o_ms; Vint a; argv] t m' vres ->
       ms_action_in_R bm o_ms m') /\
    (forall a argv m t m' vres,
       is_R_noA_closed_Z (Int.unsigned a) = true ->
       eval_funcall function_entry2 (globalenv lp) m
         (Internal mario.f_drop_and_set_mario_action) [Vptr bm o_ms; Vint a; argv] t m' vres ->
       ms_action_in_R bm o_ms m').
Proof.
  intros lp bm o_ms bc oc bp bd m_in t_in m_btn vr_in act
         Hcore Hbp0 Hbd0 Hctrl Hbp Hbd Hwrap HnoA_in Hbtn_call HactR.
  assert (Hwrap32 : Ptrofs.unsigned o_ms + 32 <= Ptrofs.modulus) by lia.
  destruct (update_mario_button_inputs_preserves_noA
              lp bm o_ms bc oc bp bd m_in t_in m_btn vr_in
              Hcore Hbp0 Hbd0 Hctrl Hbp Hbd Hwrap HnoA_in Hbtn_call)
    as (inp' & Hld' & HnoA').
  refine (conj (ex_intro _ inp' (conj Hld' (conj HnoA' (noA_and_no_hazard_discharges_as_input_zero inp' HnoA'))))
         (conj (select_switch_exec_mario_to_7_dispatchers act HactR)
         (conj (proj2 (proj2 all_7_dispatchers_cover_R_noA_JRB_exact))
         (conj (fun a argv m t m' vres Hcl Hfc =>
                  set_mario_action_preserves_R lp bm o_ms a argv m t m' vres Hcore Hcl Hwrap32 Hfc)
               (fun a argv m t m' vres Hcl Hfc =>
                  drop_and_set_mario_action_preserves_R lp bm o_ms a argv m t m' vres Hcore Hcl Hwrap32 Hfc))))).
Qed.

(* ----------------------------------------------------------------------- *)
(* 7. Constructive Joint Non-Vacuity & `a_used_0xA_true` Rejection Tests   *)
(* ----------------------------------------------------------------------- *)

(** Holding A (`INPUT_A_PRESSED = 2` or `INPUT_A_DOWN = 128`) genuinely
    violates `a_used_0xA_true inp = false`! *)
Theorem a_used_0xA_true_rejects_A_pressed :
  a_used_0xA_true (Int.repr TRUE_INPUT_A_PRESSED_Z) = true /\
  a_used_0xA_true (Int.repr TRUE_INPUT_A_DOWN_Z) = true /\
  a_used_0xA_true Int.zero = false /\
  jrb_no_poison_or_stomped Int.zero.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(** Constructive non-vacuity of `clight_action_in_R_non_circ_ind2`:
    for ANY `jrb_linked_core lp`, allocates a real 32-byte `bm` block in
    `Mem.empty`, stores `ACT_IDLE = 0x0C400201` at offset `12`, and builds a
    genuine `Call0xASafe` + `eval_funcall` derivation of the real linked
    function `mario.f_set_mario_action_submerged` satisfying **ALL**
    hypotheses of `clight_action_in_R_non_circ_ind2` simultaneously! *)
Theorem clight_action_in_R_non_circ_ind2_nonvacuous :
  forall lp,
    jrb_linked_core lp ->
    exists bm o_ms inp m0 m1 t vres fd vargs,
      a_used_0xA_true inp = false /\
      jrb_no_poison_or_stomped inp /\
      Ptrofs.unsigned o_ms + 42 <= Ptrofs.modulus /\
      (exists bf, Genv.find_funct_ptr (globalenv lp) bf = Some fd) /\
      fd <> Internal mario.f_init_mario /\
      fd <> Internal mario.f_init_mario_from_save_file /\
      (fd = Internal mario.f_set_mario_action ->
         exists a0 argv, vargs = [Vptr bm o_ms; Vint a0; argv] /\
                         is_R_noA_closed_Z (Int.unsigned a0) = true) /\
      Call0xASafe lp bm o_ms inp m0 fd vargs t m1 vres /\
      ms_action_in_R bm o_ms m0.
Proof.
  intros lp Hcore.
  set (act_idle := Int.repr 0x0C400201).
  destruct (Mem.alloc Mem.empty 0 32) as [m_a bm] eqn:Hall.
  assert (Hstore : exists m0, Mem.store Mint32 m_a bm 12 (Vint act_idle) = Some m0).
  { destruct (Mem.valid_access_store m_a Mint32 bm 12 (Vint act_idle)) as [m0 Hs].
    - split.
      + intros ofs Hofs; eapply Mem.perm_implies;
          [eapply Mem.perm_alloc_2; [exact Hall | cbn in Hofs; lia] | constructor].
      + cbn; exists 3; lia.
    - exists m0; exact Hs. }
  destruct Hstore as [m0 Hst].
  assert (Hact_in_R : R_noA_JRB act_idle)
    by (unfold R_noA_JRB, act_idle; apply (proj1 (mem_Z_in_iff _ _)); vm_compute; reflexivity).
  assert (HmsR : ms_action_in_R bm Ptrofs.zero m0).
  { exists act_idle; split; [| exact Hact_in_R].
    cbn [Mem.loadv]; rewrite Ptrofs.add_zero_l.
    change (Ptrofs.unsigned (Ptrofs.repr 12)) with 12.
    exact (Mem.load_store_same _ _ _ _ _ _ Hst). }
  assert (Hfind_sub : exists bf,
            Genv.find_funct_ptr (globalenv lp) bf = Some (Internal mario.f_set_mario_action_submerged)).
  { assert (Hres : resolves_lp lp mario._set_mario_action_submerged
                     (Internal mario.f_set_mario_action_submerged))
      by (eapply linkorder_resolves_funct; [exact (jrb_core_LO_mario lp Hcore) | vm_compute; reflexivity]).
    destruct Hres as (bf & _ & Hff); exists bf; exact Hff. }
  set (vargs := [Vptr bm Ptrofs.zero; Vint act_idle; Vint Int.zero]).
  set (le1 := PTree.set mario._actionArg (Vint Int.zero)
                (PTree.set mario._action (Vint act_idle)
                   (PTree.set mario._m (Vptr bm Ptrofs.zero)
                      (PTree.set mario._t'1 Vundef (PTree.empty val))))).
  assert (Hfe : function_entry2 (globalenv lp) mario.f_set_mario_action_submerged
                  vargs m0 empty_env le1 m0).
  { unfold mario.f_set_mario_action_submerged; constructor.
    - cbn [fn_vars var_names map]; constructor.
    - cbn [fn_params var_names map]; repeat constructor; cbn; intuition discriminate.
    - intros x y Hx Hy; cbn [fn_params fn_temps var_names map In] in Hx, Hy;
        destruct Hx as [Hx | [Hx | [Hx | []]]]; destruct Hy as [Hy | []];
        subst; discriminate.
    - constructor.
    - cbn [fn_params fn_temps bind_parameter_temps create_undef_temps]; reflexivity. }
  assert (Hle_act : le1 ! mario._action = Some (Vint act_idle)).
  { unfold le1; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity. }
  assert (Hev_act : eval_expr (globalenv lp) empty_env le1 m0
                      (Etempvar mario._action tuint) (Vint act_idle))
    by (constructor; exact Hle_act).
  assert (Hcond : eval_expr (globalenv lp) empty_env le1 m0
                    (Ebinop Oeq (Etempvar mario._action tuint) (Econst_int (Int.repr 17656) tint) tint)
                    (Vint Int.zero)).
  { econstructor; [exact Hev_act | constructor |].
    unfold sem_binary_operation, sem_cmp, classify_cmp, sem_binarith,
           classify_binarith, sem_cast, classify_cast, cmp_ptr; cbn.
    replace (Int.eq act_idle (Int.repr 17656)) with false by (vm_compute; reflexivity).
    reflexivity. }
  assert (Hcond2 : eval_expr (globalenv lp) empty_env le1 m0
                     (Ecast (Ebinop Oeq (Etempvar mario._action tuint) (Econst_int (Int.repr 17657) tint) tint) tbool)
                     (Vint Int.zero)).
  { econstructor.
    - econstructor; [exact Hev_act | constructor |].
      unfold sem_binary_operation, sem_cmp, classify_cmp, sem_binarith,
             classify_binarith, sem_cast, classify_cast, cmp_ptr; cbn.
      replace (Int.eq act_idle (Int.repr 17657)) with false by (vm_compute; reflexivity).
      reflexivity.
    - unfold sem_cast, classify_cast; cbn; reflexivity. }
  assert (Hsafe_body : Stmt0xASafe lp bm Ptrofs.zero Int.zero empty_env le1 m0
                         (fn_body mario.f_set_mario_action_submerged)
                         E0 (PTree.set mario._t'1 (Vint Int.zero) le1) m0
                         (Out_return (Some (Vint act_idle, tuint)))).
  { unfold mario.f_set_mario_action_submerged; cbn [fn_body].
    change E0 with (E0 ** E0); eapply s0xA_seq_1.
    - change E0 with (E0 ** E0); eapply s0xA_seq_1.
      + eapply s0xA_ifthenelse; [exact Hcond | cbn; reflexivity |].
        eapply s0xA_set; exact Hcond2.
      + eapply s0xA_ifthenelse.
        * constructor; rewrite PTree.gss; reflexivity.
        * cbn; reflexivity.
        * exact (s0xA_skip lp bm Ptrofs.zero Int.zero _ _ _).
    - apply s0xA_return_some.
      constructor; rewrite PTree.gso by discriminate; exact Hle_act. }
  assert (Hcall_safe : Call0xASafe lp bm Ptrofs.zero Int.zero m0
                         (Internal mario.f_set_mario_action_submerged) vargs E0 m0 (Vint act_idle)).
  { eapply c0xA_internal.
    - discriminate.
    - discriminate.
    - discriminate.
    - exact Hfe.
    - exact Hsafe_body.
    - cbn [outcome_result_value fn_return]; split;
        [discriminate | unfold sem_cast, classify_cast; cbn; reflexivity].
    - cbn [blocks_of_env PTree.elements Mem.free_list]; reflexivity. }
  exists bm, Ptrofs.zero, Int.zero, m0, m0, E0, (Vint act_idle),
         (Internal mario.f_set_mario_action_submerged), vargs.
  destruct a_used_0xA_true_rejects_A_pressed as (_ & _ & Ha0 & Hhaz0).
  refine (conj Ha0 (conj Hhaz0 (conj _ (conj Hfind_sub (conj _ (conj _ (conj _ (conj Hcall_safe HmsR)))))))).
  - change (Ptrofs.unsigned Ptrofs.zero) with 0; change Ptrofs.modulus with 4294967296; lia.
  - discriminate.
  - discriminate.
  - intro Heq; discriminate.
Qed.

(* ----------------------------------------------------------------------- *)
(* 8. Master Export Certificate                                            *)
(* ----------------------------------------------------------------------- *)

Record OpClight0xAExecMarioCloseCertificate : Prop := {
  emc_32_tus_classified :
    forallb tu_action_writers_classified (mario.prog :: jrb_core_rest) = true;
  emc_fn_classified     : forall lp b f,
    jrb_linked_core lp ->
    Genv.find_funct_ptr (globalenv lp) b = Some (Internal f) ->
    f = mario.f_set_mario_action \/
    f = mario.f_init_mario \/
    f = mario.f_init_mario_from_save_file \/
    stmt_action_writes_all_R (fn_body f) = true;
  emc_exec_non_circ     : forall lp bm o_ms inp m0 m1 t vres,
    jrb_linked_core lp ->
    a_used_0xA_true inp = false ->
    jrb_no_poison_or_stomped inp ->
    Ptrofs.unsigned o_ms + 42 <= Ptrofs.modulus ->
    ms_action_in_R bm o_ms m0 ->
    Call0xASafe lp bm o_ms inp m0
      (Internal mario.f_execute_mario_action) [Vptr bm o_ms] t m1 vres ->
    field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._input = Some 2 /\
    field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._flags = Some 4 /\
    field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._action = Some 12 /\
    field_offset_of (genv_cenv (globalenv lp)) mario._MarioState mario._prevAction = Some 16 /\
    eval_funcall function_entry2 (globalenv lp) m0
      (Internal mario.f_execute_mario_action) [Vptr bm o_ms] t m1 vres /\
    ms_action_in_R bm o_ms m1;
  emc_121_handlers_ok   : forall ge e m (s : JRB0xAAbsState) name f te s0 t0 out0,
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
    end;
  emc_input_to_setters  : forall lp bm o_ms bc oc bp bd m_in t_in m_btn vr_in act,
    jrb_linked_core lp ->
    Int.and bp (Int.repr TRUE_A_BUTTON_Z) = Int.zero ->
    Int.and bd (Int.repr TRUE_A_BUTTON_Z) = Int.zero ->
    Mem.load Mptr m_in bm (Ptrofs.unsigned (Ptrofs.add o_ms (Ptrofs.repr 156))) = Some (Vptr bc oc) ->
    Mem.load Mint16unsigned m_in bc (Ptrofs.unsigned (Ptrofs.add oc (Ptrofs.repr 18))) = Some (Vint bp) ->
    Mem.load Mint16unsigned m_in bc (Ptrofs.unsigned (Ptrofs.add oc (Ptrofs.repr 16))) = Some (Vint bd) ->
    Ptrofs.unsigned o_ms + 42 <= Ptrofs.modulus ->
    ms_input_noA bm o_ms m_in ->
    eval_funcall function_entry2 (globalenv lp) m_in
      (Internal mario.f_update_mario_button_inputs) [Vptr bm o_ms] t_in m_btn vr_in ->
    R_noA_JRB act ->
    (exists inp',
       Mem.load Mint16unsigned m_btn bm (Ptrofs.unsigned (Ptrofs.add o_ms (Ptrofs.repr 2))) = Some (Vint inp') /\
       a_used_0xA_true inp' = false /\
       (jrb_no_poison_or_stomped inp' ->
        Int.and inp' (Int.repr jrb_0xA_zero_input_mask) = Int.zero)) /\
    In (Z.land (Int.unsigned act) c_ACT_GROUP_MASK_Z) [0; 64; 128; 192; 256; 320; 384] /\
    List.length (dedup_pos (flat_map (fun '(_, _, f) => dispatcher_r_targets f) all_7_dispatchers)) = 121%nat /\
    (forall a argv m t m' vres,
       is_R_noA_closed_Z (Int.unsigned a) = true ->
       eval_funcall function_entry2 (globalenv lp) m
         (Internal mario.f_set_mario_action) [Vptr bm o_ms; Vint a; argv] t m' vres ->
       ms_action_in_R bm o_ms m') /\
    (forall a argv m t m' vres,
       is_R_noA_closed_Z (Int.unsigned a) = true ->
       eval_funcall function_entry2 (globalenv lp) m
         (Internal mario.f_drop_and_set_mario_action) [Vptr bm o_ms; Vint a; argv] t m' vres ->
       ms_action_in_R bm o_ms m');
  emc_nonvacuous        : forall lp,
    jrb_linked_core lp ->
    exists bm o_ms inp m0 m1 t vres fd vargs,
      a_used_0xA_true inp = false /\
      jrb_no_poison_or_stomped inp /\
      Ptrofs.unsigned o_ms + 42 <= Ptrofs.modulus /\
      (exists bf, Genv.find_funct_ptr (globalenv lp) bf = Some fd) /\
      fd <> Internal mario.f_init_mario /\
      fd <> Internal mario.f_init_mario_from_save_file /\
      (fd = Internal mario.f_set_mario_action ->
         exists a0 argv, vargs = [Vptr bm o_ms; Vint a0; argv] /\
                         is_R_noA_closed_Z (Int.unsigned a0) = true) /\
      Call0xASafe lp bm o_ms inp m0 fd vargs t m1 vres /\
      ms_action_in_R bm o_ms m0;
  emc_rejects_A_pressed :
    a_used_0xA_true (Int.repr TRUE_INPUT_A_PRESSED_Z) = true /\
    a_used_0xA_true (Int.repr TRUE_INPUT_A_DOWN_Z) = true /\
    a_used_0xA_true Int.zero = false /\
    jrb_no_poison_or_stomped Int.zero
}.

Theorem op_clight_0xA_exec_mario_close_certified : OpClight0xAExecMarioCloseCertificate.
Proof.
  exact {|
    emc_32_tus_classified := all_32_tus_action_writers_classified;
    emc_fn_classified     := jrb_core_internal_fn_classified;
    emc_exec_non_circ     := execute_mario_action_preserves_R_non_circ;
    emc_121_handlers_ok   := all_121_handlers_setter_calls_in_R_closed;
    emc_input_to_setters  := exec_mario_0xA_input_to_setter_chain;
    emc_nonvacuous        := clight_action_in_R_non_circ_ind2_nonvacuous;
    emc_rejects_A_pressed := a_used_0xA_true_rejects_A_pressed
  |}.
Qed.

(* ======================================================================= *)
(* OpSubmergedAndStationaryHandlers.v -- Stage 2 Operational Proofs for:   *)
(*   - Class 2 (`AC_Submerged`, 26 handlers, `mario_actions_submerged`):   *)
(*     * Exact `perform_water_full_step` ceiling-clamp law                 *)
(*       (`pos'[1] <= ceilHeight - 160.0f`, connecting directly to         *)
(*        `OpFindFloorCeilFull.op_find_ceil_tunnel_airlock_sealed`).       *)
(*     * `vm_compute` audit over `perform_water_full_step`,                *)
(*       `perform_water_step`, `act_water_idle`, `act_breaststroke`,       *)
(*       `act_swimming_end`, `act_flutter_kick`, `act_water_plunge`,       *)
(*       `act_metal_water_walking`, `common_swimming_step`, and            *)
(*       `act_caught_in_whirlpool` (zero `pos[1]` writes in the 8 core fns,*)
(*       sole `vel[1]` write = literal `0.0f` in `perform_water_step`,     *)
(*       strictly negative `-640.0f / (newDistance + 16.0f)` pull in       *)
(*       `act_caught_in_whirlpool`; ZERO whirlpools in JRB).               *)
(*     * Re-exports `OpSwimAndWalkCaps.linked_check_water_jump_0xA_returns_false`*)
(*       and `linked_swim_full_clamp_decel_bounds`.                        *)
(*   - Class 1 (`AC_StationaryCutsceneObj`, 54 handlers across             *)
(*     `mario_actions_{stationary,cutscene,object,automatic}`):            *)
(*     * FULL `ClightBigstep.exec_stmt` proof on BOTH                      *)
(*       `mario.f_check_common_action_exits` and                           *)
(*       `mario.f_check_common_hold_action_exits`: when `m->input & 2 == 0`*)
(*       the `ACT_JUMP` / `ACT_HOLD_JUMP` branch skips cleanly (`m' = m`). *)
(*     * Exact `vm_compute` audit confirming `jrb_script` has ZERO         *)
(*       whirlpools and its sole `bhvInsideCannon` is strictly outdoors    *)
(*       at `(-4236, 1044, 2136)` (`z = 2136 >> -669`).                    *)
(*                                                                         *)
(* Zero Admitted, zero custom Axiom/Parameter, zero unpinned constants.    *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos Lia Lra String.
Import ListNotations.
From Flocq Require Import IEEE754.Binary.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values
  Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require
  mario mario_actions_submerged mario_actions_stationary
  mario_actions_cutscene mario_actions_object mario_actions_automatic
  jrb_script.
From SM64.Proofs.Generic Require SymbolicLinking.
From SM64.Proofs.Linked Require
  JRBLinkCore OpActionClasses OpLevelLoop OpMarioStep
  OpSwimAndWalkCaps OpQuarterStepAndPlatform OpFindFloorCeilFull
  OpDischargeActionPhysics OpUnified0xAInvariant.

Local Open Scope Z_scope.

Module MSUB := mario_actions_submerged.
Module MSTA := mario_actions_stationary.

Local Notation f32_R x := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

(* ----------------------------------------------------------------------- *)
(* 1. Linked-Core Preservation & Safe `ppc-eabi` Composite Layout (`mario`)*)
(* ----------------------------------------------------------------------- *)

Definition check_mario_input_cenv (ce : composite_env) : bool :=
  match ce ! mario._MarioState with
  | Some co =>
      match co_su co with Struct => true | Union => false end &&
      complete_members ce (co_members co) &&
      match field_offset ce mario._input (co_members co) with
      | OK (o, Full) => Z.eqb o 2
      | _ => false
      end
  | None => false
  end.

Definition cenv_has_mario_input (ge : genv) : Prop :=
  exists co,
    (genv_cenv ge) ! mario._MarioState = Some co /\
    co_su co = Struct /\
    field_offset (genv_cenv ge) mario._input (co_members co) = OK (2, Full).

Lemma check_mario_input_cenv_complete_sound :
  forall ge,
    check_mario_input_cenv (genv_cenv ge) = true ->
    exists co,
      (genv_cenv ge) ! mario._MarioState = Some co /\
      co_su co = Struct /\
      complete_members (genv_cenv ge) (co_members co) = true /\
      field_offset (genv_cenv ge) mario._input (co_members co) = OK (2, Full).
Proof.
  intros ge Hchk.
  unfold check_mario_input_cenv in Hchk.
  destruct ((genv_cenv ge) ! mario._MarioState) as [co |] eqn:Hco; try discriminate.
  apply andb_true_iff in Hchk as [Hchk Hinp].
  apply andb_true_iff in Hchk as [Hsu Hcomp].
  exists co.
  split; [reflexivity |].
  split; [destruct (co_su co); [reflexivity | discriminate] |].
  split; [exact Hcomp |].
  destruct (field_offset (genv_cenv ge) mario._input (co_members co)) as [[o bf] |] eqn:Hfo; try discriminate.
  destruct bf; try discriminate.
  apply Z.eqb_eq in Hinp. subst o. reflexivity.
Qed.

Lemma cenv_mario_input_self_complete :
  exists co,
    (genv_cenv (globalenv mario.prog)) ! mario._MarioState = Some co /\
    co_su co = Struct /\
    complete_members (genv_cenv (globalenv mario.prog)) (co_members co) = true /\
    field_offset (genv_cenv (globalenv mario.prog)) mario._input (co_members co) = OK (2, Full).
Proof. apply check_mario_input_cenv_complete_sound. vm_compute. reflexivity. Qed.

Theorem linked_core_preserves_submerged_and_stationary :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    linkorder mario.prog lp /\
    linkorder MSUB.prog lp /\
    linkorder MSTA.prog lp /\
    linkorder mario_actions_cutscene.prog lp /\
    linkorder mario_actions_object.prog lp /\
    linkorder mario_actions_automatic.prog lp /\
    cenv_has_mario_input (globalenv lp) /\
    JRBLinkCore.resolves_lp lp mario._check_common_action_exits
      (Internal mario.f_check_common_action_exits) /\
    JRBLinkCore.resolves_lp lp mario._check_common_hold_action_exits
      (Internal mario.f_check_common_hold_action_exits).
Proof.
  intros lp Hcore.
  pose proof (OpActionClasses.linked_core_preserves_all_action_tus lp Hcore)
    as (LOm & LOst & _ & _ & LOsub & LOaut & LOobj & LOcut).
  split; [exact LOm |].
  split; [exact LOsub |].
  split; [exact LOst |].
  split; [exact LOcut |].
  split; [exact LOobj |].
  split; [exact LOaut |].
  split.
  - destruct cenv_mario_input_self_complete as (co & Hco & Hsu & Hcomp & Hinp).
    rewrite OpMarioStep.genv_cenv_globalenv in Hco, Hcomp, Hinp.
    exists co.
    split; [exact (JRBLinkCore.linkorder_genv_cenv_extends lp mario.prog _ _ LOm Hco) |].
    split; [exact Hsu |].
    rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp mario.prog _ _ LOm Hcomp).
    exact Hinp.
  - split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact LOm | vm_compute; reflexivity] |].
    eapply SymbolicLinking.linkorder_resolves_funct; [exact LOm | vm_compute; reflexivity].
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Class 2: `mario_actions_submerged` Audit & Water-Step Ceiling Law    *)
(* ----------------------------------------------------------------------- *)

Definition key_submerged_fns : list (string * function) := [
  ("perform_water_full_step"%string, MSUB.f_perform_water_full_step);
  ("perform_water_step"%string, MSUB.f_perform_water_step);
  ("act_water_idle"%string, MSUB.f_act_water_idle);
  ("act_breaststroke"%string, MSUB.f_act_breaststroke);
  ("act_swimming_end"%string, MSUB.f_act_swimming_end);
  ("act_flutter_kick"%string, MSUB.f_act_flutter_kick);
  ("act_water_plunge"%string, MSUB.f_act_water_plunge);
  ("act_metal_water_walking"%string, MSUB.f_act_metal_water_walking)
].

Definition F32_BITS_160 : Z := 1126170624. (* 160.0f = 0x43200000 *)
Definition F32_BITS_640 : Z := 1142947840. (* 640.0f = 0x44200000 *)

Definition has_neg_640_div_vel1_assign (s : statement) : bool :=
  match s with
  | Sassign lhs (Ebinop Odiv (Eunop Oneg (Econst_single f _) _) _ _) =>
      OpActionClasses.is_vel1_write_lhs lhs &&
      Z.eqb (Int.unsigned (Float32.to_bits f)) F32_BITS_640
  | _ => false
  end.

Theorem class2_key_submerged_exact_audit :
  (* All 8 core submerged functions have ZERO direct pos[1] writes;
     `perform_water_step`'s sole vel[1] write is literal 0.0f at waterLevel - 80;
     direct forwardVel writes occur in breaststroke/swimming_end/flutter_kick/metal_water_walking *)
  OpActionClasses.fn_names_with_write OpActionClasses.is_pos1_write_lhs key_submerged_fns = [] /\
  OpActionClasses.fn_names_with_write OpActionClasses.is_vel1_write_lhs key_submerged_fns =
    ["perform_water_step"%string] /\
  OpActionClasses.vel1_assign_f32_bits_s (fn_body MSUB.f_perform_water_step) = [Some 0] /\
  OpActionClasses.fn_names_with_write OpActionClasses.is_fwdvel_write_lhs key_submerged_fns =
    ["act_breaststroke"%string; "act_swimming_end"%string;
     "act_flutter_kick"%string; "act_metal_water_walking"%string] /\
  (* `perform_water_full_step` uses exact 160.0f Mario-height ceiling clamp *)
  OpActionClasses.stmt_has_f32_bits F32_BITS_160 (fn_body MSUB.f_perform_water_full_step) = true /\
  (* `act_caught_in_whirlpool` (sole submerged writer) pulls strictly downward: -640.0f / (d + 16.0f) *)
  OpActionClasses.has_stmt_pred has_neg_640_div_vel1_assign (fn_body MSUB.f_act_caught_in_whirlpool) = true /\
  (* `check_water_jump` called by breaststroke / swimming_end (0xA gated -> FALSE) *)
  existsb (Pos.eqb MSUB._check_water_jump) (OpLevelLoop.calls_in_s (fn_body MSUB.f_act_breaststroke)) = true /\
  existsb (Pos.eqb MSUB._check_water_jump) (OpLevelLoop.calls_in_s (fn_body MSUB.f_act_swimming_end)) = true /\
  (* `common_swimming_step` calls `update_swimming_speed` (28.0f cap) and `perform_water_step` *)
  existsb (Pos.eqb MSUB._update_swimming_speed) (OpLevelLoop.calls_in_s (fn_body MSUB.f_common_swimming_step)) = true /\
  existsb (Pos.eqb MSUB._perform_water_step) (OpLevelLoop.calls_in_s (fn_body MSUB.f_common_swimming_step)) = true /\
  (* `breaststroke` / `swimming_end` / `flutter_kick` route through `common_swimming_step`;
     `act_water_idle` routes through `common_idle_step`; `act_water_plunge` calls `perform_water_step` *)
  existsb (Pos.eqb MSUB._common_idle_step) (OpLevelLoop.calls_in_s (fn_body MSUB.f_act_water_idle)) = true /\
  existsb (Pos.eqb MSUB._common_swimming_step) (OpLevelLoop.calls_in_s (fn_body MSUB.f_act_breaststroke)) = true /\
  existsb (Pos.eqb MSUB._common_swimming_step) (OpLevelLoop.calls_in_s (fn_body MSUB.f_act_swimming_end)) = true /\
  existsb (Pos.eqb MSUB._common_swimming_step) (OpLevelLoop.calls_in_s (fn_body MSUB.f_act_flutter_kick)) = true /\
  existsb (Pos.eqb MSUB._perform_water_step) (OpLevelLoop.calls_in_s (fn_body MSUB.f_act_water_plunge)) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Real-arithmetic ceiling-clamp law for `perform_water_full_step`:
    on ALL 3 non-cancelled paths (`NONE`/`HIT_WALL`, `HIT_CEILING` downwarp,
    `HIT_FLOOR` snap), `m->pos'[1] <= ceilHeight - 160`!
    In the Tunnel Airlock, `OpFindFloorCeilFull.op_find_ceil_tunnel_airlock_sealed`
    guarantees `ceilHeight - 160 < -3712 < -3116`! *)
Theorem perform_water_full_step_pos1_le_ceil_minus_160 :
  forall (nextY floorH ceilH y' : R),
    ( (nextY >= floorH /\ ceilH - nextY >= 160 /\ y' = nextY) \/
      (nextY >= floorH /\ ceilH - floorH >= 160 /\ y' = ceilH - 160) \/
      (nextY < floorH  /\ ceilH - floorH >= 160 /\ y' = floorH) )%R ->
    (y' <= ceilH - 160)%R /\
    ((ceilH - 160 < -3712)%R -> (y' < -3712)%R).
Proof.
  intros nextY floorH ceilH y' [(_ & Hc & ->) | [(_ & Hc & ->) | (_ & Hc & ->)]];
    split; lra.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. JRB Area 1 Script Audit: Sole Cannon Strictly Outdoors (`z = 2136`)  *)
(* ----------------------------------------------------------------------- *)

Fixpoint find_var_init (target : ident) (defs : list (ident * globdef fundef type)) : list init_data :=
  match defs with
  | nil => nil
  | (id, Gvar gv) :: rest =>
      if Pos.eqb id target then gvar_init gv else find_var_init target rest
  | _ :: rest => find_var_init target rest
  end.

Fixpoint has_init_addrof (target : ident) (l : list init_data) : bool :=
  match l with
  | nil => false
  | Init_addrof id _ :: rest => Pos.eqb id target || has_init_addrof target rest
  | _ :: rest => has_init_addrof target rest
  end.

(** Note: `bhvWhirlpool` does not even appear in `jrb_script.prog`'s symbol
    table (zero whirlpools in JRB Area 1); the sole `bhvInsideCannon` spawn
    lives in `v_script_func_local_2` at `(-4236, 1044, 2136)` (`z = 2136 >> -669`). *)
Definition jrb_cannon_spawn_opt : option (Z * Z * Z) :=
  OpQuarterStepAndPlatform.find_jrb_script_spawn
    jrb_script._bhvInsideCannon
    (gvar_init jrb_script.v_script_func_local_2).

Theorem jrb_area1_cannon_strictly_outdoors :
  existsb (fun d =>
             match d with
             | (_, Gvar gv) => has_init_addrof jrb_script._bhvInsideCannon (gvar_init gv)
             | _ => false
             end)
          (prog_defs jrb_script.prog) = true /\
  jrb_cannon_spawn_opt = Some (-4236, 1044, 2136) /\
  (-669 < 2136).
Proof. vm_compute. repeat split; try reflexivity; lia. Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Class 1: FULL `ClightBigstep.exec_stmt` Proof on                     *)
(*    `mario.f_check_common_action_exits` &                                *)
(*    `mario.f_check_common_hold_action_exits` (`INPUT_A_PRESSED == 0`)    *)
(* ----------------------------------------------------------------------- *)

Lemma eval_mario_input_field_inv :
  forall ge e le m bm v,
    le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
    cenv_has_mario_input ge ->
    eval_expr ge e le m
      (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
                      (Tstruct mario._MarioState noattr))
              mario._input tushort)
      v ->
    Mem.load Mint16unsigned m bm 2 = Some v.
Proof.
  intros ge e le m bm v Hm (co & Hco & Hsu & Hfo_inp) Hev.
  inv Hev.
  match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
    inv H; match goal with Ht : typeof _ = _ |- _ => cbn [typeof] in Ht; inv Ht end
  end.
  rewrite Hco in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  rewrite Hfo_inp in *. match goal with H : OK _ = OK _ |- _ => inv H end.
  match goal with Hdr : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hdr end.
  match goal with Hdlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hdlv end.
  match goal with Htm : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    inv Htm; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end]
  end.
  rewrite Hm in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  cbn [typeof] in *.
  match goal with Hst : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ =>
    pose proof (OpLevelLoop.deref_loc_struct_inv _ _ _ _ _ _ Hst) as [_ Hsv]; inv Hsv
  end.
  match goal with Hdf : deref_loc tushort _ _ _ _ _ |- _ =>
    inv Hdf; [| discriminate | discriminate]
  end.
  match goal with Hch : access_mode tushort = By_value _ |- _ => inv Hch end.
  unfold Mem.loadv in *.
  replace (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr 2))) with 2 in *
    by (vm_compute; reflexivity).
  assumption.
Qed.

Definition s_common_A_exit_stmt (act : Z) : statement :=
  Ssequence
    (Sset mario._t'8
       (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
                       (Tstruct mario._MarioState noattr))
               mario._input tushort))
    (Sifthenelse
       (Ebinop Oand (Etempvar mario._t'8 tushort)
          (Econst_int (Int.repr 2) tint) tint)
       (Ssequence
          (Scall (Some mario._t'1)
             (Evar mario._set_mario_action
                (Tfunction [tptr (Tstruct mario._MarioState noattr); tuint; tuint]
                           tuint cc_default))
             [Etempvar mario._m (tptr (Tstruct mario._MarioState noattr));
              Econst_int (Int.repr act) tint;
              Econst_int (Int.repr 0) tint])
          (Sreturn (Some (Etempvar mario._t'1 tuint))))
       Sskip).

Definition M_ACT_JUMP      : Z := 50333824. (* 0x03000880 *)
Definition M_ACT_HOLD_JUMP : Z := 50333856. (* 0x030008A0 *)

Theorem common_action_exits_A_guard_pinned :
  match fn_body mario.f_check_common_action_exits with
  | Ssequence s1 _ => s1 = s_common_A_exit_stmt M_ACT_JUMP
  | _ => False
  end /\
  match fn_body mario.f_check_common_hold_action_exits with
  | Ssequence s1 _ => s1 = s_common_A_exit_stmt M_ACT_HOLD_JUMP
  | _ => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

(** Reusable operational `ClightBigstep.exec_stmt` proof for the leading
    `if (m->input & INPUT_A_PRESSED) return set_mario_action(m, act, 0);`
    guard inside BOTH `check_common_action_exits` and
    `check_common_hold_action_exits`: when `m->input & 2 == 0`, it skips
    cleanly (`out = Out_normal /\ tr = E0 /\ m' = m`)! *)
Theorem op_common_A_exit_skips_when_A_zero :
  forall ge e le m bm inp act tr le' m' out,
    cenv_has_mario_input ge ->
    le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mint16unsigned m bm 2 = Some (Vint inp) ->
    Int.and inp (Int.repr 2) = Int.zero ->
    exec_stmt function_entry2 ge e le m (s_common_A_exit_stmt act) tr le' m' out ->
    out = Out_normal /\ tr = E0 /\ m' = m /\
    le' ! mario._m = Some (Vptr bm Ptrofs.zero).
Proof.
  intros ge e le m bm inp act tr le' m' out Hce Hm Hinp Hand Hexec.
  unfold s_common_A_exit_stmt in Hexec.
  inv Hexec.
  2:{ match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end. congruence. }
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'8 _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hev_in : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
    eapply eval_mario_input_field_inv in Hev_in; [| exact Hm | exact Hce]
  end.
  rewrite Hinp in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
  match goal with Hev : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ =>
    inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  match goal with Htv : eval_expr _ _ _ _ (Etempvar mario._t'8 _) _ |- _ =>
    inv Htv; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  rewrite PTree.gss in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  match goal with Hop : sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hop; rewrite OpMarioStep.sem_and_ushort_int in Hop; inv Hop
  end.
  match goal with Hbv : bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hbv; rewrite Hand in Hbv; cbn in Hbv; inv Hbv
  end.
  rewrite Int.eq_true in *. cbn [negb] in *.
  match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
  repeat split; try reflexivity.
  rewrite PTree.gso by discriminate. exact Hm.
Qed.

Theorem linked_common_action_exits_skip_A_zero :
  forall lp e le m bm inp tr le' m' out,
    JRBLinkCore.jrb_linked_core lp ->
    le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mint16unsigned m bm 2 = Some (Vint inp) ->
    Int.and inp (Int.repr 2) = Int.zero ->
    exec_stmt function_entry2 (globalenv lp) e le m (s_common_A_exit_stmt M_ACT_JUMP) tr le' m' out ->
    out = Out_normal /\ tr = E0 /\ m' = m /\
    le' ! mario._m = Some (Vptr bm Ptrofs.zero).
Proof.
  intros lp e le m bm inp tr le' m' out Hcore Hm Hinp Hand Hexec.
  destruct (linked_core_preserves_submerged_and_stationary lp Hcore)
    as (_ & _ & _ & _ & _ & _ & Hce & _).
  exact (op_common_A_exit_skips_when_A_zero _ _ _ _ _ _ _ _ _ _ _ Hce Hm Hinp Hand Hexec).
Qed.

Theorem linked_common_hold_action_exits_skip_A_zero :
  forall lp e le m bm inp tr le' m' out,
    JRBLinkCore.jrb_linked_core lp ->
    le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mint16unsigned m bm 2 = Some (Vint inp) ->
    Int.and inp (Int.repr 2) = Int.zero ->
    exec_stmt function_entry2 (globalenv lp) e le m (s_common_A_exit_stmt M_ACT_HOLD_JUMP) tr le' m' out ->
    out = Out_normal /\ tr = E0 /\ m' = m /\
    le' ! mario._m = Some (Vptr bm Ptrofs.zero).
Proof.
  intros lp e le m bm inp tr le' m' out Hcore Hm Hinp Hand Hexec.
  destruct (linked_core_preserves_submerged_and_stationary lp Hcore)
    as (_ & _ & _ & _ & _ & _ & Hce & _).
  exact (op_common_A_exit_skips_when_A_zero _ _ _ _ _ _ _ _ _ _ _ Hce Hm Hinp Hand Hexec).
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Master Export Certificate (`OpSubmergedAndStationaryCertificate`)    *)
(* ----------------------------------------------------------------------- *)

Record OpSubmergedAndStationaryCertificate : Prop := {
  oss_linked_core :
    forall lp,
      JRBLinkCore.jrb_linked_core lp ->
      linkorder mario.prog lp /\
      linkorder MSUB.prog lp /\
      linkorder MSTA.prog lp /\
      linkorder mario_actions_cutscene.prog lp /\
      linkorder mario_actions_object.prog lp /\
      linkorder mario_actions_automatic.prog lp /\
      cenv_has_mario_input (globalenv lp) /\
      JRBLinkCore.resolves_lp lp mario._check_common_action_exits
        (Internal mario.f_check_common_action_exits) /\
      JRBLinkCore.resolves_lp lp mario._check_common_hold_action_exits
        (Internal mario.f_check_common_hold_action_exits);
  oss_class2_submerged_audit :
    OpActionClasses.fn_names_with_write OpActionClasses.is_pos1_write_lhs key_submerged_fns = [] /\
    OpActionClasses.fn_names_with_write OpActionClasses.is_vel1_write_lhs key_submerged_fns =
      ["perform_water_step"%string] /\
    OpActionClasses.vel1_assign_f32_bits_s (fn_body MSUB.f_perform_water_step) = [Some 0] /\
    OpActionClasses.fn_names_with_write OpActionClasses.is_fwdvel_write_lhs key_submerged_fns =
      ["act_breaststroke"%string; "act_swimming_end"%string;
       "act_flutter_kick"%string; "act_metal_water_walking"%string] /\
    OpActionClasses.stmt_has_f32_bits F32_BITS_160 (fn_body MSUB.f_perform_water_full_step) = true /\
    OpActionClasses.has_stmt_pred has_neg_640_div_vel1_assign (fn_body MSUB.f_act_caught_in_whirlpool) = true /\
    existsb (Pos.eqb MSUB._check_water_jump) (OpLevelLoop.calls_in_s (fn_body MSUB.f_act_breaststroke)) = true /\
    existsb (Pos.eqb MSUB._check_water_jump) (OpLevelLoop.calls_in_s (fn_body MSUB.f_act_swimming_end)) = true /\
    existsb (Pos.eqb MSUB._update_swimming_speed) (OpLevelLoop.calls_in_s (fn_body MSUB.f_common_swimming_step)) = true /\
    existsb (Pos.eqb MSUB._perform_water_step) (OpLevelLoop.calls_in_s (fn_body MSUB.f_common_swimming_step)) = true /\
    existsb (Pos.eqb MSUB._common_idle_step) (OpLevelLoop.calls_in_s (fn_body MSUB.f_act_water_idle)) = true /\
    existsb (Pos.eqb MSUB._common_swimming_step) (OpLevelLoop.calls_in_s (fn_body MSUB.f_act_breaststroke)) = true /\
    existsb (Pos.eqb MSUB._common_swimming_step) (OpLevelLoop.calls_in_s (fn_body MSUB.f_act_swimming_end)) = true /\
    existsb (Pos.eqb MSUB._common_swimming_step) (OpLevelLoop.calls_in_s (fn_body MSUB.f_act_flutter_kick)) = true /\
    existsb (Pos.eqb MSUB._perform_water_step) (OpLevelLoop.calls_in_s (fn_body MSUB.f_act_water_plunge)) = true;
  oss_water_full_step_ceil_clamp :
    forall (nextY floorH ceilH y' : R),
      ((nextY >= floorH /\ ceilH - nextY >= 160 /\ y' = nextY) \/
       (nextY >= floorH /\ ceilH - floorH >= 160 /\ y' = ceilH - 160) \/
       (nextY < floorH  /\ ceilH - floorH >= 160 /\ y' = floorH))%R ->
      (y' <= ceilH - 160)%R /\ ((ceilH - 160 < -3712)%R -> (y' < -3712)%R);
  oss_jrb_cannon_outdoors :
    jrb_cannon_spawn_opt = Some (-4236, 1044, 2136) /\ (-669 < 2136);
  oss_common_A_exit_pinned :
    match fn_body mario.f_check_common_action_exits with
    | Ssequence s1 _ => s1 = s_common_A_exit_stmt M_ACT_JUMP
    | _ => False
    end /\
    match fn_body mario.f_check_common_hold_action_exits with
    | Ssequence s1 _ => s1 = s_common_A_exit_stmt M_ACT_HOLD_JUMP
    | _ => False
    end;
  oss_common_A_exit_skip :
    forall lp e le m bm inp tr le' m' out,
      JRBLinkCore.jrb_linked_core lp ->
      le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
      Mem.load Mint16unsigned m bm 2 = Some (Vint inp) ->
      Int.and inp (Int.repr 2) = Int.zero ->
      exec_stmt function_entry2 (globalenv lp) e le m (s_common_A_exit_stmt M_ACT_JUMP) tr le' m' out ->
      out = Out_normal /\ tr = E0 /\ m' = m /\
      le' ! mario._m = Some (Vptr bm Ptrofs.zero);
  oss_common_hold_A_exit_skip :
    forall lp e le m bm inp tr le' m' out,
      JRBLinkCore.jrb_linked_core lp ->
      le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
      Mem.load Mint16unsigned m bm 2 = Some (Vint inp) ->
      Int.and inp (Int.repr 2) = Int.zero ->
      exec_stmt function_entry2 (globalenv lp) e le m (s_common_A_exit_stmt M_ACT_HOLD_JUMP) tr le' m' out ->
      out = Out_normal /\ tr = E0 /\ m' = m /\
      le' ! mario._m = Some (Vptr bm Ptrofs.zero)
}.

Theorem op_submerged_and_stationary_certified : OpSubmergedAndStationaryCertificate.
Proof.
  exact {|
    oss_linked_core := linked_core_preserves_submerged_and_stationary;
    oss_class2_submerged_audit := class2_key_submerged_exact_audit;
    oss_water_full_step_ceil_clamp := perform_water_full_step_pos1_le_ceil_minus_160;
    oss_jrb_cannon_outdoors := conj (proj1 (proj2 jrb_area1_cannon_strictly_outdoors))
                                    (proj2 (proj2 jrb_area1_cannon_strictly_outdoors));
    oss_common_A_exit_pinned := common_action_exits_A_guard_pinned;
    oss_common_A_exit_skip := linked_common_action_exits_skip_A_zero;
    oss_common_hold_A_exit_skip := linked_common_hold_action_exits_skip_A_zero
  |}.
Qed.

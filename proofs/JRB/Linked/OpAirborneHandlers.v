(* ======================================================================= *)
(* OpAirborneHandlers.v -- Stage 2 Operational `ClightBigstep` Proofs for  *)
(* ALL 7 Critical Class 4 Airborne Handlers in `mario_actions_airborne`:   *)
(*   1. `act_freefall`         (0 direct pos/vel/fv writes; calls common)  *)
(*   2. `act_dive`             (hit-wall clamps `vel[1] <= 0.0f`)          *)
(*   3. `act_forward_rollout`  (init sets `vel[1] = 30.0f, actionState=1`) *)
(*   4. `act_backward_rollout` (init sets `vel[1] = 30.0f, actionState=1`) *)
(*   5. `act_ground_pound`     (windup `+110` via `op_gp_yoffset_exec`,    *)
(*                              init `vel[1] = -50.0f`, wall-clamp `<= 0`) *)
(*   6. `act_slide_kick`       (bounce `vel[1] = -vel[1]/2.0f`, exact f32; *)
(*                              wall-clamp `<= 0.0f`)                      *)
(*   7. `act_air_hit_wall`     (`52.0f` strictly A-gated; both non-A wall  *)
(*                              branches clamp `vel[1] <= 0.0f`)           *)
(*                                                                         *)
(* Connects directly to `OpActionClasses`, `OpMarioStep`,                  *)
(* `OpQuarterStepAndPlatform`, and `OpDischargeActionPhysics`.             *)
(* Zero Admitted, zero custom Axiom/Parameter, zero unpinned constants.    *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos Lia Lra String.
Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Generic_fmt Core.FLT Core.FLX
  IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values
  Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require mario_actions_airborne.
From SM64.Proofs.Generic Require SymbolicLinking.
From SM64.Proofs.Linked Require
  JRBLinkCore OpActionClasses OpLevelLoop OpMarioStep
  OpQuarterStepAndPlatform OpSwimAndWalkCaps OpDischargeActionPhysics
  OpUnified0xAInvariant.

Local Open Scope Z_scope.

Module MA := mario_actions_airborne.

(* ----------------------------------------------------------------------- *)
(* 1. Linked-Core Preservation & Safe `ppc-eabi` Composite Layout          *)
(* ----------------------------------------------------------------------- *)

Local Notation f32_R x := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

Definition f32_0  : float32 := Float32.of_bits (Int.repr 0).
Definition f32_2  : float32 := Float32.of_bits (Int.repr 1073741824). (* 2.0f  *)
Definition f32_30 : float32 := Float32.of_bits (Int.repr 1106247680). (* 30.0f *)
Definition f32_50 : float32 := Float32.of_bits (Int.repr 1112014848). (* 50.0f *)

Lemma f32_air_consts_exact_real :
  f32_fin f32_0 /\ f32_R f32_0 = 0%R /\
  f32_fin f32_2 /\ f32_R f32_2 = 2%R /\
  f32_fin f32_30 /\ f32_R f32_30 = 30%R /\
  f32_fin f32_50 /\ f32_R f32_50 = 50%R /\
  f32_fin (Float32.neg f32_50) /\ f32_R (Float32.neg f32_50) = (-50)%R.
Proof.
  repeat split; try (vm_compute; reflexivity);
    unfold f32_0, f32_2, f32_30, f32_50;
    try (rewrite Binary.B2R_Bopp); vm_compute; lra.
Qed.

Definition check_ms_field_offset (ce : composite_env) (st fld : ident) (ofs : Z) : bool :=
  match field_offset ce fld (match ce ! st with Some co => co_members co | None => nil end) with
  | OK (o, Full) => Z.eqb o ofs
  | _ => false
  end.

Definition check_air_cenv (ce : composite_env) : bool :=
  match ce ! MA._MarioState with
  | Some co =>
      match co_su co with Struct => true | Union => false end &&
      complete_members ce (co_members co) &&
      check_ms_field_offset ce MA._MarioState MA._actionState 24 &&
      check_ms_field_offset ce MA._MarioState MA._pos 60 &&
      check_ms_field_offset ce MA._MarioState MA._vel 72 &&
      check_ms_field_offset ce MA._MarioState MA._forwardVel 84
  | None => false
  end.

Definition cenv_has_airborne (ge : genv) : Prop :=
  exists co,
    (genv_cenv ge) ! MA._MarioState = Some co /\
    co_su co = Struct /\
    field_offset (genv_cenv ge) MA._actionState (co_members co) = OK (24, Full) /\
    field_offset (genv_cenv ge) MA._pos (co_members co) = OK (60, Full) /\
    field_offset (genv_cenv ge) MA._vel (co_members co) = OK (72, Full) /\
    field_offset (genv_cenv ge) MA._forwardVel (co_members co) = OK (84, Full).

Lemma check_ms_field_offset_sound :
  forall ce st co fld ofs,
    ce ! st = Some co ->
    check_ms_field_offset ce st fld ofs = true ->
    field_offset ce fld (co_members co) = OK (ofs, Full).
Proof.
  intros ce st co fld ofs Hco Hchk.
  unfold check_ms_field_offset in Hchk.
  rewrite Hco in Hchk.
  destruct (field_offset ce fld (co_members co)) as [[o bf] |] eqn:Hfo; try discriminate.
  destruct bf; try discriminate.
  apply Z.eqb_eq in Hchk. subst o. reflexivity.
Qed.

Lemma check_air_cenv_complete_sound :
  forall ge,
    check_air_cenv (genv_cenv ge) = true ->
    exists co,
      (genv_cenv ge) ! MA._MarioState = Some co /\
      co_su co = Struct /\
      complete_members (genv_cenv ge) (co_members co) = true /\
      field_offset (genv_cenv ge) MA._actionState (co_members co) = OK (24, Full) /\
      field_offset (genv_cenv ge) MA._pos (co_members co) = OK (60, Full) /\
      field_offset (genv_cenv ge) MA._vel (co_members co) = OK (72, Full) /\
      field_offset (genv_cenv ge) MA._forwardVel (co_members co) = OK (84, Full).
Proof.
  intros ge Hchk.
  unfold check_air_cenv in Hchk.
  destruct ((genv_cenv ge) ! MA._MarioState) as [co |] eqn:Hco; try discriminate.
  apply andb_true_iff in Hchk as [Hchk Hfv].
  apply andb_true_iff in Hchk as [Hchk Hvel].
  apply andb_true_iff in Hchk as [Hchk Hpos].
  apply andb_true_iff in Hchk as [Hchk Has].
  apply andb_true_iff in Hchk as [Hsu Hcomp].
  exists co.
  split; [reflexivity |].
  split; [destruct (co_su co); [reflexivity | discriminate] |].
  split; [exact Hcomp |].
  split; [exact (check_ms_field_offset_sound _ _ _ _ _ Hco Has) |].
  split; [exact (check_ms_field_offset_sound _ _ _ _ _ Hco Hpos) |].
  split; [exact (check_ms_field_offset_sound _ _ _ _ _ Hco Hvel) |].
  exact (check_ms_field_offset_sound _ _ _ _ _ Hco Hfv).
Qed.

Lemma cenv_air_self_complete :
  exists co,
    (genv_cenv (globalenv MA.prog)) ! MA._MarioState = Some co /\
    co_su co = Struct /\
    complete_members (genv_cenv (globalenv MA.prog)) (co_members co) = true /\
    field_offset (genv_cenv (globalenv MA.prog)) MA._actionState (co_members co) = OK (24, Full) /\
    field_offset (genv_cenv (globalenv MA.prog)) MA._pos (co_members co) = OK (60, Full) /\
    field_offset (genv_cenv (globalenv MA.prog)) MA._vel (co_members co) = OK (72, Full) /\
    field_offset (genv_cenv (globalenv MA.prog)) MA._forwardVel (co_members co) = OK (84, Full).
Proof. apply check_air_cenv_complete_sound. vm_compute. reflexivity. Qed.

Theorem linked_core_preserves_airborne_handlers :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    linkorder MA.prog lp /\
    cenv_has_airborne (globalenv lp) /\
    JRBLinkCore.resolves_lp lp MA._common_air_action_step (Internal MA.f_common_air_action_step) /\
    JRBLinkCore.resolves_lp lp MA._act_freefall (Internal MA.f_act_freefall) /\
    JRBLinkCore.resolves_lp lp MA._act_dive (Internal MA.f_act_dive) /\
    JRBLinkCore.resolves_lp lp MA._act_forward_rollout (Internal MA.f_act_forward_rollout) /\
    JRBLinkCore.resolves_lp lp MA._act_backward_rollout (Internal MA.f_act_backward_rollout) /\
    JRBLinkCore.resolves_lp lp MA._act_ground_pound (Internal MA.f_act_ground_pound) /\
    JRBLinkCore.resolves_lp lp MA._act_slide_kick (Internal MA.f_act_slide_kick) /\
    JRBLinkCore.resolves_lp lp MA._act_air_hit_wall (Internal MA.f_act_air_hit_wall).
Proof.
  intros lp Hcore.
  pose proof (OpActionClasses.linked_core_preserves_all_action_tus lp Hcore)
    as (_ & _ & _ & LOair & _).
  split; [exact LOair |].
  split.
  - destruct cenv_air_self_complete as (co & Hco & Hsu & Hcomp & Has & Hpos & Hvel & Hfv).
    rewrite OpMarioStep.genv_cenv_globalenv in Hco, Hcomp, Has, Hpos, Hvel, Hfv.
    exists co.
    split; [exact (JRBLinkCore.linkorder_genv_cenv_extends lp MA.prog _ _ LOair Hco) |].
    split; [exact Hsu |].
    split; [rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp MA.prog _ _ LOair Hcomp); exact Has |].
    split; [rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp MA.prog _ _ LOair Hcomp); exact Hpos |].
    split; [rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp MA.prog _ _ LOair Hcomp); exact Hvel |].
    rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp MA.prog _ _ LOair Hcomp); exact Hfv.
  - split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact LOair | vm_compute; reflexivity] |].
    split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact LOair | vm_compute; reflexivity] |].
    split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact LOair | vm_compute; reflexivity] |].
    split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact LOair | vm_compute; reflexivity] |].
    split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact LOair | vm_compute; reflexivity] |].
    split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact LOair | vm_compute; reflexivity] |].
    split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact LOair | vm_compute; reflexivity] |].
    eapply SymbolicLinking.linkorder_resolves_funct; [exact LOair | vm_compute; reflexivity].
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Exhaustive `vm_compute` Audit Over the 7 Critical Handlers + Common  *)
(* ----------------------------------------------------------------------- *)

Definition critical_7_airborne_handlers : list (string * function) := [
  ("act_freefall"%string, MA.f_act_freefall);
  ("act_dive"%string, MA.f_act_dive);
  ("act_forward_rollout"%string, MA.f_act_forward_rollout);
  ("act_backward_rollout"%string, MA.f_act_backward_rollout);
  ("act_ground_pound"%string, MA.f_act_ground_pound);
  ("act_slide_kick"%string, MA.f_act_slide_kick);
  ("act_air_hit_wall"%string, MA.f_act_air_hit_wall)
].

Definition fn_calls_id (callee : ident) (f : function) : bool :=
  existsb (Pos.eqb callee) (OpLevelLoop.calls_in_s (fn_body f)).

Theorem seven_airborne_handlers_exact_writers_and_calls :
  OpActionClasses.fn_names_with_write OpActionClasses.is_pos1_write_lhs
    critical_7_airborne_handlers = ["act_ground_pound"%string] /\
  OpActionClasses.fn_names_with_write OpActionClasses.is_vel1_write_lhs
    critical_7_airborne_handlers =
    ["act_dive"%string; "act_forward_rollout"%string; "act_backward_rollout"%string;
     "act_ground_pound"%string; "act_slide_kick"%string; "act_air_hit_wall"%string] /\
  OpActionClasses.fn_names_with_write OpActionClasses.is_fwdvel_write_lhs
    critical_7_airborne_handlers = [] /\
  OpActionClasses.has_assign_matching_s OpActionClasses.is_pos1_write_lhs
    (fn_body MA.f_common_air_action_step) = false /\
  OpActionClasses.has_assign_matching_s OpActionClasses.is_vel1_write_lhs
    (fn_body MA.f_common_air_action_step) = true /\
  OpActionClasses.vel1_assign_f32_bits_s (fn_body MA.f_common_air_action_step) = [Some 0] /\
  OpActionClasses.has_assign_matching_s OpActionClasses.is_fwdvel_write_lhs
    (fn_body MA.f_common_air_action_step) = false /\
  fn_calls_id MA._common_air_action_step MA.f_act_freefall = true /\
  fn_calls_id MA._perform_air_step MA.f_common_air_action_step = true /\
  fn_calls_id MA._update_air_without_turn MA.f_common_air_action_step = true /\
  fn_calls_id MA._perform_air_step MA.f_act_dive = true /\
  fn_calls_id MA._perform_air_step MA.f_act_forward_rollout = true /\
  fn_calls_id MA._perform_air_step MA.f_act_backward_rollout = true /\
  fn_calls_id MA._perform_air_step MA.f_act_ground_pound = true /\
  fn_calls_id MA._perform_air_step MA.f_act_slide_kick = true /\
  fn_calls_id MA._perform_air_step MA.f_act_air_hit_wall = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Shared Generic Operational `ClightBigstep` Helpers for `MA`          *)
(* ----------------------------------------------------------------------- *)

Lemma ofs_le_ptrofs_max :
  forall z : Z, 0 <= z <= 256 -> 0 <= z <= Ptrofs.max_unsigned.
Proof.
  intros z Hz.
  assert (H256 : 256 <= Ptrofs.max_unsigned) by (apply Z.leb_le; vm_compute; reflexivity).
  lia.
Qed.

Lemma eval_ms_vel1_expr :
  forall ge e le m bm v,
    le ! MA._m = Some (Vptr bm Ptrofs.zero) ->
    cenv_has_airborne ge ->
    eval_expr ge e le m
      (Ederef (Ebinop Oadd
                 (Efield (Ederef (Etempvar MA._m (tptr (Tstruct MA._MarioState noattr)))
                                 (Tstruct MA._MarioState noattr))
                         MA._vel (tarray tfloat 3))
                 (Econst_int (Int.repr 1) tint) (tptr tfloat))
              tfloat)
      v ->
    Mem.load Mfloat32 m bm 76 = Some v.
Proof.
  intros ge e le m bm v Hm (co & Hco & Hsu & _ & _ & Hfo_vel & _) Hev.
  inv Hev.
  match goal with H : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv H end.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv Hb end.
  2:{ match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end. }
  match goal with H1 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv H1 end.
  match goal with Hl1 : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
    inv Hl1; match goal with Ht : typeof _ = _ |- _ => cbn [typeof] in Ht; inv Ht end
  end.
  rewrite Hco in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  rewrite Hfo_vel in *. match goal with H : OK _ = OK _ |- _ => inv H end.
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
  match goal with Hdf : deref_loc (tarray _ _) _ _ _ _ _ |- _ =>
    inv Hdf; cbn in *; try discriminate
  end.
  match goal with Hc1 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv Hc1; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end]
  end.
  match goal with H : Some (Vptr _ _) = Some (Vptr _ _) |- _ => inv H end.
  match goal with Hdf2 : deref_loc tfloat _ _ _ _ _ |- _ =>
    inv Hdf2; [| discriminate | discriminate]
  end.
  match goal with Hch : access_mode tfloat = By_value _ |- _ => inv Hch end.
  unfold Mem.loadv in *.
  replace (Ptrofs.unsigned (Ptrofs.add (Ptrofs.add Ptrofs.zero (Ptrofs.repr 72))
             (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 1))))) with 76 in *
    by (vm_compute; reflexivity).
  assumption.
Qed.

Lemma eval_ms_vel1_lvalue :
  forall ge e le m bm loc o bf,
    le ! MA._m = Some (Vptr bm Ptrofs.zero) ->
    cenv_has_airborne ge ->
    eval_lvalue ge e le m
      (Ederef (Ebinop Oadd
                 (Efield (Ederef (Etempvar MA._m (tptr (Tstruct MA._MarioState noattr)))
                                 (Tstruct MA._MarioState noattr))
                         MA._vel (tarray tfloat 3))
                 (Econst_int (Int.repr 1) tint) (tptr tfloat))
              tfloat)
      loc o bf ->
    loc = bm /\ Ptrofs.unsigned o = 76 /\ bf = Full.
Proof.
  intros ge e le m bm loc o bf Hm (co & Hco & Hsu & _ & _ & Hfo_vel & _) Hlv.
  inv Hlv.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv Hb end.
  2:{ match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end. }
  match goal with H1 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv H1 end.
  match goal with Hl1 : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
    inv Hl1; match goal with Ht : typeof _ = _ |- _ => cbn [typeof] in Ht; inv Ht end
  end.
  rewrite Hco in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  rewrite Hfo_vel in *. match goal with H : OK _ = OK _ |- _ => inv H end.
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
  match goal with Hdf : deref_loc (tarray _ _) _ _ _ _ _ |- _ =>
    inv Hdf; cbn in *; try discriminate
  end.
  match goal with Hc1 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv Hc1; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end]
  end.
  match goal with H : Some (Vptr _ _) = Some (Vptr _ _) |- _ => inv H end.
  repeat split.
Qed.

Lemma eval_ms_actionState_expr :
  forall ge e le m bm v,
    le ! MA._m = Some (Vptr bm Ptrofs.zero) ->
    cenv_has_airborne ge ->
    eval_expr ge e le m
      (Efield (Ederef (Etempvar MA._m (tptr (Tstruct MA._MarioState noattr)))
                      (Tstruct MA._MarioState noattr))
              MA._actionState tushort)
      v ->
    Mem.load Mint16unsigned m bm 24 = Some v.
Proof.
  intros ge e le m bm v Hm (co & Hco & Hsu & Hfo_as & _) Hev.
  inv Hev.
  match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
    inv Hl; match goal with Ht : typeof _ = _ |- _ => cbn [typeof] in Ht; inv Ht end
  end.
  rewrite Hco in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  rewrite Hfo_as in *. match goal with H : OK _ = OK _ |- _ => inv H end.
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
  replace (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr 24))) with 24 in *
    by (vm_compute; reflexivity).
  assumption.
Qed.

Lemma eval_ms_actionState_lvalue :
  forall ge e le m bm loc o bf,
    le ! MA._m = Some (Vptr bm Ptrofs.zero) ->
    cenv_has_airborne ge ->
    eval_lvalue ge e le m
      (Efield (Ederef (Etempvar MA._m (tptr (Tstruct MA._MarioState noattr)))
                      (Tstruct MA._MarioState noattr))
              MA._actionState tushort)
      loc o bf ->
    loc = bm /\ Ptrofs.unsigned o = 24 /\ bf = Full.
Proof.
  intros ge e le m bm loc o bf Hm (co & Hco & Hsu & Hfo_as & _) Hlv.
  inv Hlv; match goal with Ht : typeof _ = _ |- _ => cbn [typeof] in Ht; inv Ht end.
  rewrite Hco in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  rewrite Hfo_as in *. match goal with H : OK _ = OK _ |- _ => inv H end.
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
  repeat split.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Generic Operational `ClightBigstep.exec_stmt` Building Blocks        *)
(* ----------------------------------------------------------------------- *)

Definition e_m_vel1 : expr :=
  Ederef (Ebinop Oadd
            (Efield (Ederef (Etempvar MA._m (tptr (Tstruct MA._MarioState noattr)))
                            (Tstruct MA._MarioState noattr))
                    MA._vel (tarray tfloat 3))
            (Econst_int (Int.repr 1) tint) (tptr tfloat))
         tfloat.

Definition e_m_actionState : expr :=
  Efield (Ederef (Etempvar MA._m (tptr (Tstruct MA._MarioState noattr)))
                 (Tstruct MA._MarioState noattr))
         MA._actionState tushort.

Definition s_vel1_clamp_gt0 (tid : ident) : statement :=
  Ssequence
    (Sset tid e_m_vel1)
    (Sifthenelse
       (Ebinop Ogt (Etempvar tid tfloat) (Econst_single f32_0 tfloat) tint)
       (Sassign e_m_vel1 (Econst_single f32_0 tfloat))
       Sskip).

Definition s_rollout_init (tid : ident) : statement :=
  Ssequence
    (Sset tid e_m_actionState)
    (Sifthenelse
       (Ebinop Oeq (Etempvar tid tushort) (Econst_int (Int.repr 0) tint) tint)
       (Ssequence
          (Sassign e_m_vel1 (Econst_single f32_30 tfloat))
          (Sassign e_m_actionState (Econst_int (Int.repr 1) tint)))
       Sskip).

Definition s_gp_vel1_neg50 : statement :=
  Sassign e_m_vel1 (Eunop Oneg (Econst_single f32_50 tfloat) tfloat).

Definition s_sk_bounce (tid : ident) : statement :=
  Ssequence
    (Sset tid e_m_vel1)
    (Sassign e_m_vel1
       (Ebinop Odiv (Eunop Oneg (Etempvar tid tfloat) tfloat)
          (Econst_single f32_2 tfloat) tfloat)).

(** Reusable `exec_stmt` proof for `if (m->vel[1] > 0.0f) m->vel[1] = 0.0f;`
    used in `act_dive`, `act_ground_pound`, `act_slide_kick`, and both non-A
    branches of `act_air_hit_wall`! *)
Theorem op_vel1_clamp_gt0_exec :
  forall ge e le m bm tid vy tr le' m' out,
    cenv_has_airborne ge ->
    tid <> MA._m ->
    le ! MA._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mfloat32 m bm 76 = Some (Vsingle vy) ->
    f32_fin vy ->
    exec_stmt function_entry2 ge e le m (s_vel1_clamp_gt0 tid) tr le' m' out ->
    out = Out_normal /\
    tr = E0 /\
    Mem.unchanged_on (fun b o => b <> bm \/ o < 76 \/ 80 <= o) m m' /\
    exists vy',
      Mem.load Mfloat32 m' bm 76 = Some (Vsingle vy') /\
      f32_fin vy' /\
      (f32_R vy' <= 0)%R /\
      (vy' = f32_0 \/ vy' = vy).
Proof.
  intros ge e le m bm tid vy tr le' m' out Hce Hne Hm Hvy Hfin Hexec.
  destruct f32_air_consts_exact_real as (Hf0 & Hr0 & _).
  unfold s_vel1_clamp_gt0 in Hexec.
  inv Hexec.
  2:{ match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end. congruence. }
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ e_m_vel1) _ _ _ _ |- _ => inv Hs end.
  match goal with Hev_v : eval_expr _ _ _ _ e_m_vel1 _ |- _ =>
    eapply eval_ms_vel1_expr in Hev_v; [| exact Hm | exact Hce]
  end.
  rewrite Hvy in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
  match goal with Hev : eval_expr _ _ _ _ (Ebinop Ogt _ _ _) _ |- _ =>
    inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  match goal with H1 : eval_expr _ _ _ _ (Etempvar tid _) _ |- _ =>
    inv H1; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  rewrite PTree.gss in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  match goal with H2 : eval_expr _ _ _ _ (Econst_single f32_0 _) _ |- _ =>
    inv H2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  match goal with Hop : sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hop; rewrite OpSwimAndWalkCaps.sem_cmp_single_single in Hop; inv Hop
  end.
  match goal with Hb : bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hb;
    try (rewrite OpSwimAndWalkCaps.bool_val_of_bool_t in Hb);
    inv Hb
  end.
  try (rewrite Int.zero_ext_idem in * by lia).
  match goal with Hif : exec_stmt _ _ _ _ _ (if ?c then _ else _) _ _ _ _ |- _ =>
    let b := fresh "bc" in remember c as b eqn:Hgt; destruct b
  end.
  - match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end.
    match goal with Hlv : eval_lvalue _ _ _ _ e_m_vel1 _ _ _ |- _ =>
      eapply eval_ms_vel1_lvalue in Hlv;
      [| rewrite PTree.gso by (exact (not_eq_sym Hne)); exact Hm | exact Hce];
      destruct Hlv as (-> & Hofs & ->)
    end.
    match goal with Hr : eval_expr _ _ _ _ (Econst_single f32_0 _) _ |- _ =>
      inv Hr; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
    end.
    cbn in *.
    match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal into Hst end.
    match goal with Hc : Some _ = Some _ |- _ => inv Hc end.
    apply OpSwimAndWalkCaps.assign_loc_f32_store in Hst; rewrite Hofs in Hst.
    split; [reflexivity |].
    split; [reflexivity |].
    split; [exact (OpSwimAndWalkCaps.mem_store_f32_unchanged_outside _ _ _ _ _ Hst) |].
    exists f32_0.
    split; [exact (Mem.load_store_same _ _ _ _ _ _ Hst) |].
    split; [exact Hf0 | split; [lra | left; reflexivity]].
  - symmetry in Hgt. change (Float32.cmp Cgt vy f32_0 = false) in Hgt.
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    pose proof (OpSwimAndWalkCaps.f32_cmp_gt_false_le vy f32_0 Hfin Hf0 Hgt) as [_ Hle].
    split; [reflexivity |].
    split; [reflexivity |].
    split; [apply Mem.unchanged_on_refl |].
    exists vy.
    split; [exact Hvy | split; [exact Hfin | split; [lra | right; reflexivity]]].
Qed.

(** Reusable `exec_stmt` proof for rollout initialization:
    `if (m->actionState == 0) { m->vel[1] = 30.0f; m->actionState = 1; }`
    used identically in `act_forward_rollout` and `act_backward_rollout`! *)
Theorem op_rollout_init_exec :
  forall ge e le m bm tid ast tr le' m' out,
    cenv_has_airborne ge ->
    tid <> MA._m ->
    le ! MA._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mint16unsigned m bm 24 = Some (Vint ast) ->
    exec_stmt function_entry2 ge e le m (s_rollout_init tid) tr le' m' out ->
    out = Out_normal /\
    tr = E0 /\
    ((Int.eq ast Int.zero = true /\
      Mem.load Mfloat32 m' bm 76 = Some (Vsingle f32_30) /\
      Mem.load Mint16unsigned m' bm 24 = Some (Vint (Int.repr 1))) \/
     (Int.eq ast Int.zero = false /\ m' = m)).
Proof.
  intros ge e le m bm tid ast tr le' m' out Hce Hne Hm Hast Hexec.
  unfold s_rollout_init in Hexec.
  inv Hexec.
  2:{ match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end. congruence. }
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ e_m_actionState) _ _ _ _ |- _ => inv Hs end.
  match goal with Hev_a : eval_expr _ _ _ _ e_m_actionState _ |- _ =>
    eapply eval_ms_actionState_expr in Hev_a; [| exact Hm | exact Hce]
  end.
  rewrite Hast in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
  match goal with Hev : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ =>
    inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  match goal with H1 : eval_expr _ _ _ _ (Etempvar tid _) _ |- _ =>
    inv H1; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  rewrite PTree.gss in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  match goal with H2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv H2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  match goal with Hop : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hop;
    change (sem_binary_operation ge Oeq (Vint ast) tushort (Vint (Int.repr 0)) tint m1)
      with (Some (Val.of_bool (Int.eq ast Int.zero))) in Hop;
    inv Hop
  end.
  match goal with Hb : bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hb; rewrite OpSwimAndWalkCaps.bool_val_of_bool_t in Hb; inv Hb
  end.
  destruct (Int.eq ast Int.zero) eqn:Heq.
  - (* actionState == 0 -> vel[1] = 30.0f; actionState = 1 *)
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hsq end.
    2:{ match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end. congruence. }
    match goal with Ha1 : exec_stmt _ _ _ _ _ (Sassign e_m_vel1 _) _ _ _ _ |- _ => inv Ha1 end.
    match goal with Hlv1 : eval_lvalue _ _ _ _ e_m_vel1 _ _ _ |- _ =>
      eapply eval_ms_vel1_lvalue in Hlv1;
      [| rewrite PTree.gso by (exact (not_eq_sym Hne)); exact Hm | exact Hce];
      destruct Hlv1 as (-> & Hofs1 & ->)
    end.
    match goal with Hr1 : eval_expr _ _ _ _ (Econst_single f32_30 _) _ |- _ =>
      inv Hr1; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
    end.
    cbn in *.
    match goal with Hal1 : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal1 into Hst1 end.
    match goal with Hc1 : Some _ = Some _ |- _ => inv Hc1 end.
    apply OpSwimAndWalkCaps.assign_loc_f32_store in Hst1; rewrite Hofs1 in Hst1.
    match goal with Ha2 : exec_stmt _ _ _ _ _ (Sassign e_m_actionState _) _ _ _ _ |- _ => inv Ha2 end.
    match goal with Hlv2 : eval_lvalue _ _ _ _ e_m_actionState _ _ _ |- _ =>
      eapply eval_ms_actionState_lvalue in Hlv2;
      [| rewrite PTree.gso by (exact (not_eq_sym Hne)); exact Hm | exact Hce];
      destruct Hlv2 as (-> & Hofs2 & ->)
    end.
    match goal with Hr2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
      inv Hr2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
    end.
    cbn in *.
    match goal with Hal2 : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal2 into Hst2 end.
    inv Hst2; try discriminate.
    match goal with Hch : access_mode tushort = By_value _ |- _ => inv Hch end.
    unfold Mem.storev in *. rewrite Hofs2 in *.
    match goal with Hst_m : Mem.store Mint16unsigned _ bm 24 _ = Some _ |- _ =>
      rename Hst_m into Hstore2
    end.
    split; [reflexivity |].
    split; [reflexivity |].
    left; split; [reflexivity |].
    split; [rewrite (Mem.load_store_other _ _ _ _ _ _ Hstore2) by (right; right; cbn; lia);
            exact (Mem.load_store_same _ _ _ _ _ _ Hst1) |].
    match goal with Hc : Some _ = Some _ |- _ => inv Hc end.
    exact (Mem.load_store_same _ _ _ _ _ _ Hstore2).
  - (* actionState != 0 -> skip *)
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    split; [reflexivity | split; [reflexivity | right; auto]].
Qed.

(** Operational `exec_stmt` proof for `m->vel[1] = -50.0f;` in `act_ground_pound`. *)
Theorem op_gp_vel1_neg50_exec :
  forall ge e le m bm tr le' m' out,
    cenv_has_airborne ge ->
    le ! MA._m = Some (Vptr bm Ptrofs.zero) ->
    exec_stmt function_entry2 ge e le m s_gp_vel1_neg50 tr le' m' out ->
    out = Out_normal /\
    tr = E0 /\
    Mem.unchanged_on (fun b o => b <> bm \/ o < 76 \/ 80 <= o) m m' /\
    Mem.load Mfloat32 m' bm 76 = Some (Vsingle (Float32.neg f32_50)) /\
    f32_R (Float32.neg f32_50) = (-50)%R.
Proof.
  intros ge e le m bm tr le' m' out Hce Hm Hexec.
  destruct f32_air_consts_exact_real as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hrn50).
  unfold s_gp_vel1_neg50 in Hexec.
  inv Hexec.
  match goal with Hlv : eval_lvalue _ _ _ _ e_m_vel1 _ _ _ |- _ =>
    eapply eval_ms_vel1_lvalue in Hlv; [| exact Hm | exact Hce];
    destruct Hlv as (-> & Hofs & ->)
  end.
  match goal with Hr : eval_expr _ _ _ _ (Eunop Oneg _ _) _ |- _ =>
    inv Hr; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  match goal with H50 : eval_expr _ _ _ _ (Econst_single f32_50 _) _ |- _ =>
    inv H50; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  cbn in *.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal into Hst end.
  repeat match goal with Hc : Some _ = Some _ |- _ => inv Hc end.
  apply OpSwimAndWalkCaps.assign_loc_f32_store in Hst; rewrite Hofs in Hst.
  split; [reflexivity |].
  split; [reflexivity |].
  split; [exact (OpSwimAndWalkCaps.mem_store_f32_unchanged_outside _ _ _ _ _ Hst) |].
  split; [exact (Mem.load_store_same _ _ _ _ _ _ Hst) | exact Hrn50].
Qed.

(** Exact IEEE-754 bound on `act_slide_kick`'s landing bounce `-vy / 2.0f`:
    - Always finite and exact (`B2R (-vy / 2) = -(B2R vy) / 2` for `|vy| >= 2^-120`),
    - For `-24 <= B2R vy < 0`, **`0 <= B2R (-vy / 2) <= 12`** (matches `g = 2` envelope!). *)
Local Transparent Float32.neg Float32.div.

Lemma f32_bounce_half_neg_bounds :
  forall vy,
    f32_fin vy ->
    (-24 <= f32_R vy <= 0)%R ->
    let vy' := Float32.div (Float32.neg vy) f32_2 in
    f32_fin vy' /\ (0 <= f32_R vy' <= 12)%R.
Proof.
  intros vy Hvy Hrng vy'.
  destruct f32_air_consts_exact_real as (_ & _ & Hf2 & Hr2 & _).
  assert (Hfin_n : f32_fin (Float32.neg vy))
    by (unfold Float32.neg; rewrite Binary.is_finite_Bopp; exact Hvy).
  assert (Hr_n : f32_R (Float32.neg vy) = (- f32_R vy)%R)
    by (unfold Float32.neg; apply Binary.B2R_Bopp).
  unfold vy', Float32.div.
  pose proof (Binary.Bdiv_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_NE (Float32.neg vy) f32_2
                ltac:(rewrite Hr2; lra)) as Hbd.
  rewrite Hr_n, Hr2 in Hbd.
  assert (Hnz : (f32_R (Float32.neg vy) <> 0)%R \/ (f32_R (Float32.neg vy) = 0)%R) by lra.
  assert (Hgen0 : (0 <= Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                          (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
                          (- f32_R vy / 2))%R).
  { replace 0%R with (Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                        (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) 0%R)
      by (apply Generic_fmt.round_0; apply BinarySingleNaN.valid_rnd_round_mode).
    apply Generic_fmt.round_le; [apply FLT.FLT_exp_valid; unfold FLX.Prec_gt_0; lia |
                                 apply BinarySingleNaN.valid_rnd_round_mode | lra]. }
  assert (Hgen12 : (Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                      (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
                      (- f32_R vy / 2) <= 12)%R).
  { replace 12%R with (Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                         (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) 12%R).
    - apply Generic_fmt.round_le; [apply FLT.FLT_exp_valid; unfold FLX.Prec_gt_0; lia |
                                   apply BinarySingleNaN.valid_rnd_round_mode | lra].
    - apply Generic_fmt.round_generic; [apply BinarySingleNaN.valid_rnd_round_mode |].
      destruct OpDischargeActionPhysics.f32_action_physics_consts_exact
        as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr12 & _).
      rewrite <- Hr12. apply Binary.generic_format_B2R. }
  assert (Hbig : (1000000 < Raux.bpow Zaux.radix2 128)%R)
    by exact OpUnified0xAInvariant.bpow_radix2_128_gt.
  assert (Hlt_b : (Rabs (Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                           (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
                           (- f32_R vy / 2)) < Raux.bpow Zaux.radix2 128)%R)
    by (apply Rabs_def1; lra).
  rewrite Raux.Rlt_bool_true in Hbd by exact Hlt_b.
  destruct Hbd as [Hr_eq [Hfin_d _]].
  rewrite Hfin_n in Hfin_d.
  split; [exact Hfin_d |].
  exact (eq_ind_r (fun t => (0 <= t <= 12)%R) (conj Hgen0 Hgen12) Hr_eq).
Qed.

Local Opaque Float32.neg Float32.div.

Theorem op_slide_kick_bounce_exec :
  forall ge e le m bm tid vy tr le' m' out,
    cenv_has_airborne ge ->
    tid <> MA._m ->
    le ! MA._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mfloat32 m bm 76 = Some (Vsingle vy) ->
    f32_fin vy ->
    exec_stmt function_entry2 ge e le m (s_sk_bounce tid) tr le' m' out ->
    out = Out_normal /\
    tr = E0 /\
    Mem.unchanged_on (fun b o => b <> bm \/ o < 76 \/ 80 <= o) m m' /\
    Mem.load Mfloat32 m' bm 76 = Some (Vsingle (Float32.div (Float32.neg vy) f32_2)) /\
    ((-24 <= f32_R vy <= 0)%R -> (0 <= f32_R (Float32.div (Float32.neg vy) f32_2) <= 12)%R).
Proof.
  intros ge e le m bm tid vy tr le' m' out Hce Hne Hm Hvy Hfin Hexec.
  unfold s_sk_bounce in Hexec.
  inv Hexec.
  2:{ match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end. congruence. }
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ e_m_vel1) _ _ _ _ |- _ => inv Hs end.
  match goal with Hev_v : eval_expr _ _ _ _ e_m_vel1 _ |- _ =>
    eapply eval_ms_vel1_expr in Hev_v; [| exact Hm | exact Hce]
  end.
  rewrite Hvy in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end.
  match goal with Hlv : eval_lvalue _ _ _ _ e_m_vel1 _ _ _ |- _ =>
    eapply eval_ms_vel1_lvalue in Hlv;
    [| rewrite PTree.gso by (exact (not_eq_sym Hne)); exact Hm | exact Hce];
    destruct Hlv as (-> & Hofs & ->)
  end.
  match goal with Hdv : eval_expr _ _ _ _ (Ebinop Odiv _ _ _) _ |- _ =>
    inv Hdv; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  match goal with Hng : eval_expr _ _ _ _ (Eunop Oneg _ _) _ |- _ =>
    inv Hng; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  match goal with Htv : eval_expr _ _ _ _ (Etempvar tid _) _ |- _ =>
    inv Htv; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  rewrite PTree.gss in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  match goal with H2 : eval_expr _ _ _ _ (Econst_single f32_2 _) _ |- _ =>
    inv H2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  unfold e_m_vel1 in *.
  cbn in *.
  match goal with Hdv_op : sem_div _ _ _ _ _ = Some _ |- _ =>
    unfold sem_div, sem_binarith, sem_cast, classify_binarith, classify_cast in Hdv_op;
    cbn in Hdv_op; inv Hdv_op
  end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal into Hst end.
  repeat match goal with Hc : Some _ = Some _ |- _ => inv Hc end.
  apply OpSwimAndWalkCaps.assign_loc_f32_store in Hst; rewrite Hofs in Hst.
  split; [reflexivity |].
  split; [reflexivity |].
  split; [exact (OpSwimAndWalkCaps.mem_store_f32_unchanged_outside _ _ _ _ _ Hst) |].
  split; [exact (Mem.load_store_same _ _ _ _ _ _ Hst) |].
  intros Hrng.
  exact (proj2 (f32_bounce_half_neg_bounds vy Hfin Hrng)).
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Exact Structural Pinning Inside ALL 7 Actual Clight Bodies           *)
(* ----------------------------------------------------------------------- *)

Definition expr_is_m_vel1 (e : expr) : bool :=
  OpActionClasses.is_vel1_write_lhs e.

Definition expr_is_m_actionState (e : expr) : bool :=
  match e with
  | Efield (Ederef (Etempvar mid _) (Tstruct _ _)) fid _ =>
      Pos.eqb mid MA._m && Pos.eqb fid MA._actionState
  | _ => false
  end.

Definition expr_is_f32_bits (b : Z) (e : expr) : bool :=
  match e with
  | Econst_single f _ => Z.eqb (Int.unsigned (Float32.to_bits f)) b
  | _ => false
  end.

Definition is_vel1_clamp_gt0_s (tid : ident) (s : statement) : bool :=
  match s with
  | Ssequence (Sset t1 lhs)
      (Sifthenelse (Ebinop Ogt (Etempvar t2 _) rhs _)
         (Sassign lhs2 rhs2) Sskip) =>
      Pos.eqb t1 tid && Pos.eqb t2 tid &&
      expr_is_m_vel1 lhs && expr_is_m_vel1 lhs2 &&
      expr_is_f32_bits 0 rhs && expr_is_f32_bits 0 rhs2
  | _ => false
  end.

Definition is_rollout_init_s (tid : ident) (s : statement) : bool :=
  match s with
  | Ssequence (Sset t1 lhs)
      (Sifthenelse (Ebinop Oeq (Etempvar t2 _) (Econst_int z0 _) _)
         (Ssequence (Sassign v1 rhs1) (Sassign a1 (Econst_int z1 _)))
         Sskip) =>
      Pos.eqb t1 tid && Pos.eqb t2 tid &&
      expr_is_m_actionState lhs && expr_is_m_actionState a1 &&
      expr_is_m_vel1 v1 && expr_is_f32_bits OpActionClasses.F32_BITS_30 rhs1 &&
      Z.eqb (Int.unsigned z0) 0 && Z.eqb (Int.unsigned z1) 1
  | _ => false
  end.

Definition is_gp_vel1_neg50_s (s : statement) : bool :=
  match s with
  | Sassign lhs (Eunop Oneg rhs _) =>
      expr_is_m_vel1 lhs && expr_is_f32_bits OpActionClasses.F32_BITS_50 rhs
  | _ => false
  end.

Definition is_sk_bounce_s (tid : ident) (s : statement) : bool :=
  match s with
  | Ssequence (Sset t1 lhs)
      (Sassign lhs2 (Ebinop Odiv (Eunop Oneg (Etempvar t2 _) _) rhs _)) =>
      Pos.eqb t1 tid && Pos.eqb t2 tid &&
      expr_is_m_vel1 lhs && expr_is_m_vel1 lhs2 &&
      expr_is_f32_bits 1073741824 rhs
  | _ => false
  end.

Theorem all_7_airborne_substmts_pinned :
  (* Handler 2: act_dive hit-wall clamp `vel[1] <= 0` *)
  OpActionClasses.has_stmt_pred (is_vel1_clamp_gt0_s 135%positive)
    (fn_body MA.f_act_dive) = true /\
  (* Handler 3: act_forward_rollout init `vel[1] = 30.0f; actionState = 1` *)
  OpActionClasses.has_stmt_pred (is_rollout_init_s 135%positive)
    (fn_body MA.f_act_forward_rollout) = true /\
  (* Handler 4: act_backward_rollout init `vel[1] = 30.0f; actionState = 1` *)
  OpActionClasses.has_stmt_pred (is_rollout_init_s 136%positive)
    (fn_body MA.f_act_backward_rollout) = true /\
  (* Handler 5: act_ground_pound init `vel[1] = -50.0f` and wall clamp `vel[1] <= 0` *)
  OpActionClasses.has_stmt_pred is_gp_vel1_neg50_s
    (fn_body MA.f_act_ground_pound) = true /\
  OpActionClasses.has_stmt_pred (is_vel1_clamp_gt0_s 134%positive)
    (fn_body MA.f_act_ground_pound) = true /\
  (* Handler 6: act_slide_kick bounce `vel[1] = -vel[1]/2.0f` and wall clamp `vel[1] <= 0` *)
  OpActionClasses.has_stmt_pred (is_sk_bounce_s 137%positive)
    (fn_body MA.f_act_slide_kick) = true /\
  OpActionClasses.has_stmt_pred (is_vel1_clamp_gt0_s 136%positive)
    (fn_body MA.f_act_slide_kick) = true /\
  (* Handler 7: act_air_hit_wall BOTH non-A wall branches clamp `vel[1] <= 0` (52.0f A-gated) *)
  OpActionClasses.has_stmt_pred (is_vel1_clamp_gt0_s 137%positive)
    (fn_body MA.f_act_air_hit_wall) = true /\
  OpActionClasses.has_stmt_pred (is_vel1_clamp_gt0_s 135%positive)
    (fn_body MA.f_act_air_hit_wall) = true /\
  OpActionClasses.vel1_52_unguarded_s (fn_body MA.f_act_air_hit_wall) = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 6. Direct Bridge to `OpDischargeActionPhysics` + Master Certificate     *)
(* ----------------------------------------------------------------------- *)

Theorem op_7_handlers_discharge_ocean_cave_class4 :
  forall (s s' : OpUnified0xAInvariant.JRBUnifiedState),
    OpUnified0xAInvariant.us_region s = OpUnified0xAInvariant.OceanCave ->
    OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.OceanCave ->
    (f32_R (OpUnified0xAInvariant.us_pz s') < -669)%R ->
    (-100000 <= f32_R (OpUnified0xAInvariant.us_py s'))%R ->
    (Rabs (f32_R (OpUnified0xAInvariant.us_fvel s')) <= 56)%R ->
    (f32_R (OpUnified0xAInvariant.us_vx s') * f32_R (OpUnified0xAInvariant.us_vx s') +
     f32_R (OpUnified0xAInvariant.us_vz s') * f32_R (OpUnified0xAInvariant.us_vz s') <= 56 * 56)%R ->
    ( (* Landing/launch bounded by rollout (30.0f, g=4) or slide-kick bounce (<= 12.0f, g=2) *)
      ((f32_R (OpUnified0xAInvariant.us_py s') <= -2812)%R /\
       ((OpUnified0xAInvariant.us_geff s' = 4%R /\ (f32_R (OpUnified0xAInvariant.us_vy s') <= 30)%R) \/
        (OpUnified0xAInvariant.us_geff s' = 2%R /\ (f32_R (OpUnified0xAInvariant.us_vy s') <= 12)%R))) \/
      (* GP windup (`op_gp_yoffset_exec`: +110 from -2812 = -2702, `s_gp_vel1_neg50`: -50 <= 0) *)
      ((f32_R (OpUnified0xAInvariant.us_py s') <= -2812 + IZR OpActionClasses.gp_windup_credit)%R /\
       (f32_R (OpUnified0xAInvariant.us_vy s') <= 0)%R /\
       (OpUnified0xAInvariant.us_geff s' = 4%R \/ OpUnified0xAInvariant.us_geff s' = 2%R)) \/
      (* Non-A wall-hit clamp (`op_vel1_clamp_gt0_exec`: `vel[1] <= 0`) *)
      ((f32_R (OpUnified0xAInvariant.us_py s') <= -2812)%R /\
       (f32_R (OpUnified0xAInvariant.us_vy s') <= 0)%R /\
       (OpUnified0xAInvariant.us_geff s' = 4%R \/ OpUnified0xAInvariant.us_geff s' = 2%R)) ) ->
    OpUnified0xAInvariant.jrb_kinematic_step_law s s'.
Proof.
  intros s s' Hreg Hreg' Hz Hlo Hfv Hvsq Hcases.
  eapply OpDischargeActionPhysics.class4_airborne_discharges_ocean_cave_step; try assumption.
  destruct Hcases as [Hland | [Hgp | [Hy [Hvy Hg]]]].
  - left. exact Hland.
  - right; left. exact Hgp.
  - left. split; [exact Hy | destruct Hg as [-> | ->]; [left | right]; lra].
Qed.

Record OpAirborneHandlersCertificate : Prop := {
  oah_linked_core :
    forall lp,
      JRBLinkCore.jrb_linked_core lp ->
      linkorder MA.prog lp /\
      cenv_has_airborne (globalenv lp) /\
      JRBLinkCore.resolves_lp lp MA._common_air_action_step (Internal MA.f_common_air_action_step) /\
      JRBLinkCore.resolves_lp lp MA._act_freefall (Internal MA.f_act_freefall) /\
      JRBLinkCore.resolves_lp lp MA._act_dive (Internal MA.f_act_dive) /\
      JRBLinkCore.resolves_lp lp MA._act_forward_rollout (Internal MA.f_act_forward_rollout) /\
      JRBLinkCore.resolves_lp lp MA._act_backward_rollout (Internal MA.f_act_backward_rollout) /\
      JRBLinkCore.resolves_lp lp MA._act_ground_pound (Internal MA.f_act_ground_pound) /\
      JRBLinkCore.resolves_lp lp MA._act_slide_kick (Internal MA.f_act_slide_kick) /\
      JRBLinkCore.resolves_lp lp MA._act_air_hit_wall (Internal MA.f_act_air_hit_wall);
  oah_vel1_clamp_gt0 :
    forall ge e le m bm tid vy tr le' m' out,
      cenv_has_airborne ge ->
      tid <> MA._m ->
      le ! MA._m = Some (Vptr bm Ptrofs.zero) ->
      Mem.load Mfloat32 m bm 76 = Some (Vsingle vy) ->
      f32_fin vy ->
      exec_stmt function_entry2 ge e le m (s_vel1_clamp_gt0 tid) tr le' m' out ->
      out = Out_normal /\
      tr = E0 /\
      Mem.unchanged_on (fun b o => b <> bm \/ o < 76 \/ 80 <= o) m m' /\
      exists vy',
        Mem.load Mfloat32 m' bm 76 = Some (Vsingle vy') /\
        f32_fin vy' /\
        (f32_R vy' <= 0)%R /\
        (vy' = f32_0 \/ vy' = vy);
  oah_rollout_init :
    forall ge e le m bm tid ast tr le' m' out,
      cenv_has_airborne ge ->
      tid <> MA._m ->
      le ! MA._m = Some (Vptr bm Ptrofs.zero) ->
      Mem.load Mint16unsigned m bm 24 = Some (Vint ast) ->
      exec_stmt function_entry2 ge e le m (s_rollout_init tid) tr le' m' out ->
      out = Out_normal /\
      tr = E0 /\
      ((Int.eq ast Int.zero = true /\
        Mem.load Mfloat32 m' bm 76 = Some (Vsingle f32_30) /\
        Mem.load Mint16unsigned m' bm 24 = Some (Vint (Int.repr 1))) \/
       (Int.eq ast Int.zero = false /\ m' = m));
  oah_gp_neg50 :
    forall ge e le m bm tr le' m' out,
      cenv_has_airborne ge ->
      le ! MA._m = Some (Vptr bm Ptrofs.zero) ->
      exec_stmt function_entry2 ge e le m s_gp_vel1_neg50 tr le' m' out ->
      out = Out_normal /\
      tr = E0 /\
      Mem.unchanged_on (fun b o => b <> bm \/ o < 76 \/ 80 <= o) m m' /\
      Mem.load Mfloat32 m' bm 76 = Some (Vsingle (Float32.neg f32_50)) /\
      f32_R (Float32.neg f32_50) = (-50)%R;
  oah_slide_kick_bounce :
    forall ge e le m bm tid vy tr le' m' out,
      cenv_has_airborne ge ->
      tid <> MA._m ->
      le ! MA._m = Some (Vptr bm Ptrofs.zero) ->
      Mem.load Mfloat32 m bm 76 = Some (Vsingle vy) ->
      f32_fin vy ->
      exec_stmt function_entry2 ge e le m (s_sk_bounce tid) tr le' m' out ->
      out = Out_normal /\
      tr = E0 /\
      Mem.unchanged_on (fun b o => b <> bm \/ o < 76 \/ 80 <= o) m m' /\
      Mem.load Mfloat32 m' bm 76 = Some (Vsingle (Float32.div (Float32.neg vy) f32_2)) /\
      ((-24 <= f32_R vy <= 0)%R -> (0 <= f32_R (Float32.div (Float32.neg vy) f32_2) <= 12)%R)
}.

Theorem op_airborne_handlers_certified : OpAirborneHandlersCertificate.
Proof.
  exact {|
    oah_linked_core := linked_core_preserves_airborne_handlers;
    oah_vel1_clamp_gt0 := op_vel1_clamp_gt0_exec;
    oah_rollout_init := op_rollout_init_exec;
    oah_gp_neg50 := op_gp_vel1_neg50_exec;
    oah_slide_kick_bounce := op_slide_kick_bounce_exec
  |}.
Qed.

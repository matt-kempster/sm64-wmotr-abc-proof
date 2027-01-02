(* ======================================================================= *)
(* OpSwimAndWalkCaps.v -- Stage 2 Operational `ClightBigstep` Proofs for:  *)
(*   1. `mario_actions_submerged.f_check_water_jump`: full `eval_funcall`  *)
(*      proving `INPUT_A_PRESSED == 0` -> returns `0` (`m' = m`, `tr = E0`) *)
(*      (so `ACT_WATER_JUMP` / `ACT_HOLD_WATER_JUMP` unreachable in 0xA).  *)
(*   2. `mario_actions_submerged.f_update_swimming_speed`: exact `exec_stmt`*)
(*      proving clamp + decel yields `|forwardVel'| <= 28.0f <= 32.0f`.    *)
(*   3. `mario_actions_moving.f_update_walking_speed`: exact `exec_stmt`   *)
(*      proving `forwardVel' <= 48.0f <= 56.0f` and zero trailing writes.  *)
(*                                                                         *)
(* Zero Admitted, zero custom Axiom/Parameter, zero unpinned constants.    *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos Lia Lra.
Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Generic_fmt Core.FLT Core.FLX
  IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values
  Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require mario_actions_submerged mario_actions_moving.
From SM64.Proofs.Generic Require SymbolicLinking.
From SM64.Proofs.Linked Require
  JRBLinkCore OpActionClasses OpLevelLoop OpMarioStep.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Linked-Core Preservation, Safe `ppc-eabi` Composite Layouts & Helpers*)
(* ----------------------------------------------------------------------- *)

Local Notation f32_R x := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

Definition f32_0   : float32 := Float32.of_bits (Int.repr 0).
Definition f32_0_5 : float32 := Float32.of_bits (Int.repr 1056964608). (* 0.5f = 0x3F000000 *)
Definition f32_1_5 : float32 := Float32.of_bits (Int.repr 1069547520). (* 1.5f = 0x3FC00000 *)
Definition f32_28  : float32 := Float32.of_bits (Int.repr 1105199104). (* 28.0f = 0x41E00000 *)
Definition f32_48  : float32 := Float32.of_bits (Int.repr 1111490560). (* 48.0f = 0x42400000 *)

Definition c_INPUT_A_PRESSED : Z := 2.

Lemma f32_caps_exact_real :
  f32_fin f32_0 /\ f32_R f32_0 = 0%R /\
  f32_fin f32_0_5 /\ f32_R f32_0_5 = (1 / 2)%R /\
  f32_fin f32_1_5 /\ f32_R f32_1_5 = (3 / 2)%R /\
  f32_fin f32_28 /\ f32_R f32_28 = 28%R /\
  f32_fin f32_48 /\ f32_R f32_48 = 48%R.
Proof.
  repeat split; try (vm_compute; reflexivity);
    unfold f32_0, f32_0_5, f32_1_5, f32_28, f32_48;
    vm_compute; lra.
Qed.

(** Safe `ce`-generic composite checks (never run `vm_compute` on `prog_comp_env` hyps). *)
Definition check_ms_field_offset (ce : composite_env) (st fld : ident) (ofs : Z) : bool :=
  match field_offset ce fld (match ce ! st with Some co => co_members co | None => nil end) with
  | OK (o, Full) => Z.eqb o ofs
  | _ => false
  end.

Definition check_sub_cenv (ce : composite_env) : bool :=
  match ce ! mario_actions_submerged._MarioState with
  | Some co =>
      match co_su co with Struct => true | Union => false end &&
      complete_members ce (co_members co) &&
      check_ms_field_offset ce mario_actions_submerged._MarioState mario_actions_submerged._input 2 &&
      check_ms_field_offset ce mario_actions_submerged._MarioState mario_actions_submerged._pos 60 &&
      check_ms_field_offset ce mario_actions_submerged._MarioState mario_actions_submerged._forwardVel 84
  | None => false
  end.

Definition check_mov_cenv (ce : composite_env) : bool :=
  match ce ! mario_actions_moving._MarioState with
  | Some co =>
      match co_su co with Struct => true | Union => false end &&
      complete_members ce (co_members co) &&
      check_ms_field_offset ce mario_actions_moving._MarioState mario_actions_moving._forwardVel 84
  | None => false
  end.

Definition cenv_has_submerged (ge : genv) : Prop :=
  exists co,
    (genv_cenv ge) ! mario_actions_submerged._MarioState = Some co /\
    co_su co = Struct /\
    field_offset (genv_cenv ge) mario_actions_submerged._input (co_members co) = OK (2, Full) /\
    field_offset (genv_cenv ge) mario_actions_submerged._pos (co_members co) = OK (60, Full) /\
    field_offset (genv_cenv ge) mario_actions_submerged._forwardVel (co_members co) = OK (84, Full).

Definition cenv_has_moving (ge : genv) : Prop :=
  exists co,
    (genv_cenv ge) ! mario_actions_moving._MarioState = Some co /\
    co_su co = Struct /\
    field_offset (genv_cenv ge) mario_actions_moving._forwardVel (co_members co) = OK (84, Full).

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

Lemma check_sub_cenv_sound :
  forall ge, check_sub_cenv (genv_cenv ge) = true -> cenv_has_submerged ge.
Proof.
  intros ge Hchk.
  unfold check_sub_cenv in Hchk.
  destruct ((genv_cenv ge) ! mario_actions_submerged._MarioState) as [co |] eqn:Hco; try discriminate.
  apply andb_true_iff in Hchk as [Hchk Hfv].
  apply andb_true_iff in Hchk as [Hchk Hpos].
  apply andb_true_iff in Hchk as [Hchk Hinp].
  apply andb_true_iff in Hchk as [Hsu _].
  exists co.
  split; [exact Hco |].
  split; [destruct (co_su co); [reflexivity | discriminate] |].
  split; [exact (check_ms_field_offset_sound _ _ _ _ _ Hco Hinp) |].
  split; [exact (check_ms_field_offset_sound _ _ _ _ _ Hco Hpos) |].
  exact (check_ms_field_offset_sound _ _ _ _ _ Hco Hfv).
Qed.

Lemma check_mov_cenv_sound :
  forall ge, check_mov_cenv (genv_cenv ge) = true -> cenv_has_moving ge.
Proof.
  intros ge Hchk.
  unfold check_mov_cenv in Hchk.
  destruct ((genv_cenv ge) ! mario_actions_moving._MarioState) as [co |] eqn:Hco; try discriminate.
  apply andb_true_iff in Hchk as [Hchk Hfv].
  apply andb_true_iff in Hchk as [Hsu _].
  exists co.
  split; [exact Hco |].
  split; [destruct (co_su co); [reflexivity | discriminate] |].
  exact (check_ms_field_offset_sound _ _ _ _ _ Hco Hfv).
Qed.

Lemma cenv_has_submerged_self : cenv_has_submerged (globalenv mario_actions_submerged.prog).
Proof. apply check_sub_cenv_sound. vm_compute. reflexivity. Qed.

Lemma cenv_has_moving_self : cenv_has_moving (globalenv mario_actions_moving.prog).
Proof. apply check_mov_cenv_sound. vm_compute. reflexivity. Qed.

Lemma check_sub_cenv_complete_sound :
  forall ge,
    check_sub_cenv (genv_cenv ge) = true ->
    exists co,
      (genv_cenv ge) ! mario_actions_submerged._MarioState = Some co /\
      co_su co = Struct /\
      complete_members (genv_cenv ge) (co_members co) = true /\
      field_offset (genv_cenv ge) mario_actions_submerged._input (co_members co) = OK (2, Full) /\
      field_offset (genv_cenv ge) mario_actions_submerged._pos (co_members co) = OK (60, Full) /\
      field_offset (genv_cenv ge) mario_actions_submerged._forwardVel (co_members co) = OK (84, Full).
Proof.
  intros ge Hchk.
  unfold check_sub_cenv in Hchk.
  destruct ((genv_cenv ge) ! mario_actions_submerged._MarioState) as [co |] eqn:Hco; try discriminate.
  apply andb_true_iff in Hchk as [Hchk Hfv].
  apply andb_true_iff in Hchk as [Hchk Hpos].
  apply andb_true_iff in Hchk as [Hchk Hinp].
  apply andb_true_iff in Hchk as [Hsu Hcomp].
  exists co.
  split; [reflexivity |].
  split; [destruct (co_su co); [reflexivity | discriminate] |].
  split; [exact Hcomp |].
  split; [exact (check_ms_field_offset_sound _ _ _ _ _ Hco Hinp) |].
  split; [exact (check_ms_field_offset_sound _ _ _ _ _ Hco Hpos) |].
  exact (check_ms_field_offset_sound _ _ _ _ _ Hco Hfv).
Qed.

Lemma check_mov_cenv_complete_sound :
  forall ge,
    check_mov_cenv (genv_cenv ge) = true ->
    exists co,
      (genv_cenv ge) ! mario_actions_moving._MarioState = Some co /\
      co_su co = Struct /\
      complete_members (genv_cenv ge) (co_members co) = true /\
      field_offset (genv_cenv ge) mario_actions_moving._forwardVel (co_members co) = OK (84, Full).
Proof.
  intros ge Hchk.
  unfold check_mov_cenv in Hchk.
  destruct ((genv_cenv ge) ! mario_actions_moving._MarioState) as [co |] eqn:Hco; try discriminate.
  apply andb_true_iff in Hchk as [Hchk Hfv].
  apply andb_true_iff in Hchk as [Hsu Hcomp].
  exists co.
  split; [reflexivity |].
  split; [destruct (co_su co); [reflexivity | discriminate] |].
  split; [exact Hcomp |].
  exact (check_ms_field_offset_sound _ _ _ _ _ Hco Hfv).
Qed.

Lemma cenv_sub_self_complete :
  exists co,
    (genv_cenv (globalenv mario_actions_submerged.prog)) ! mario_actions_submerged._MarioState = Some co /\
    co_su co = Struct /\
    complete_members (genv_cenv (globalenv mario_actions_submerged.prog)) (co_members co) = true /\
    field_offset (genv_cenv (globalenv mario_actions_submerged.prog)) mario_actions_submerged._input (co_members co) = OK (2, Full) /\
    field_offset (genv_cenv (globalenv mario_actions_submerged.prog)) mario_actions_submerged._pos (co_members co) = OK (60, Full) /\
    field_offset (genv_cenv (globalenv mario_actions_submerged.prog)) mario_actions_submerged._forwardVel (co_members co) = OK (84, Full).
Proof. apply check_sub_cenv_complete_sound. vm_compute. reflexivity. Qed.

Lemma cenv_mov_self_complete :
  exists co,
    (genv_cenv (globalenv mario_actions_moving.prog)) ! mario_actions_moving._MarioState = Some co /\
    co_su co = Struct /\
    complete_members (genv_cenv (globalenv mario_actions_moving.prog)) (co_members co) = true /\
    field_offset (genv_cenv (globalenv mario_actions_moving.prog)) mario_actions_moving._forwardVel (co_members co) = OK (84, Full).
Proof. apply check_mov_cenv_complete_sound. vm_compute. reflexivity. Qed.

Theorem linked_core_preserves_swim_and_walk :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    linkorder mario_actions_submerged.prog lp /\
    linkorder mario_actions_moving.prog lp /\
    cenv_has_submerged (globalenv lp) /\
    cenv_has_moving (globalenv lp) /\
    JRBLinkCore.resolves_lp lp mario_actions_moving._update_walking_speed
      (Internal mario_actions_moving.f_update_walking_speed).
Proof.
  intros lp Hcore.
  pose proof (OpActionClasses.linked_core_preserves_all_action_tus lp Hcore)
    as (_ & _ & LOmov & _ & LOsub & _).
  split; [exact LOsub |].
  split; [exact LOmov |].
  split.
  - destruct cenv_sub_self_complete as (co & Hco & Hsu & Hcomp & Hinp & Hpos & Hfv).
    rewrite OpMarioStep.genv_cenv_globalenv in Hco, Hcomp, Hinp, Hpos, Hfv.
    exists co.
    split; [exact (JRBLinkCore.linkorder_genv_cenv_extends lp mario_actions_submerged.prog _ _ LOsub Hco) |].
    split; [exact Hsu |].
    split; [rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp mario_actions_submerged.prog _ _ LOsub Hcomp); exact Hinp |].
    split; [rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp mario_actions_submerged.prog _ _ LOsub Hcomp); exact Hpos |].
    rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp mario_actions_submerged.prog _ _ LOsub Hcomp); exact Hfv.
  - split.
    + destruct cenv_mov_self_complete as (co & Hco & Hsu & Hcomp & Hfv).
      rewrite OpMarioStep.genv_cenv_globalenv in Hco, Hcomp, Hfv.
      exists co.
      split; [exact (JRBLinkCore.linkorder_genv_cenv_extends lp mario_actions_moving.prog _ _ LOmov Hco) |].
      split; [exact Hsu |].
      rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp mario_actions_moving.prog _ _ LOmov Hcomp); exact Hfv.
    + eapply SymbolicLinking.linkorder_resolves_funct; [exact LOmov | vm_compute; reflexivity].
Qed.

(** Generic field load/store and Float32 comparison helpers. *)
Lemma eval_ms_f32_field_inv :
  forall ge e le m id_m id_st id_fld bm ofs v,
    le ! id_m = Some (Vptr bm Ptrofs.zero) ->
    (exists co,
        (genv_cenv ge) ! id_st = Some co /\
        co_su co = Struct /\
        field_offset (genv_cenv ge) id_fld (co_members co) = OK (ofs, Full)) ->
    0 <= ofs <= Ptrofs.max_unsigned ->
    eval_expr ge e le m
      (Efield (Ederef (Etempvar id_m (tptr (Tstruct id_st noattr)))
                      (Tstruct id_st noattr)) id_fld tfloat)
      v ->
    Mem.load Mfloat32 m bm ofs = Some v.
Proof.
  intros ge e le m id_m id_st id_fld bm ofs v Hm (co & Hco & Hsu & Hfo) Hbnd Hev.
  inv Hev.
  match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end;
    match goal with Ht : typeof _ = _ |- _ => cbn [typeof] in Ht; inv Ht end.
  rewrite Hco in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  rewrite Hfo in *. match goal with H : OK _ = OK _ |- _ => inv H end.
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
  match goal with Hdf : deref_loc _ _ _ _ _ _ |- _ =>
    inv Hdf; [| discriminate | discriminate]
  end.
  match goal with Hch : access_mode tfloat = By_value _ |- _ => inv Hch end.
  unfold Mem.loadv in *.
  try (rewrite Ptrofs.add_zero_l in *).
  rewrite Ptrofs.unsigned_repr in * by exact Hbnd.
  assumption.
Qed.

Lemma eval_ms_f32_lvalue_inv :
  forall ge e le m id_m id_st id_fld bm ofs loc o bf,
    le ! id_m = Some (Vptr bm Ptrofs.zero) ->
    (exists co,
        (genv_cenv ge) ! id_st = Some co /\
        co_su co = Struct /\
        field_offset (genv_cenv ge) id_fld (co_members co) = OK (ofs, Full)) ->
    0 <= ofs <= Ptrofs.max_unsigned ->
    eval_lvalue ge e le m
      (Efield (Ederef (Etempvar id_m (tptr (Tstruct id_st noattr)))
                      (Tstruct id_st noattr)) id_fld tfloat)
      loc o bf ->
    loc = bm /\ Ptrofs.unsigned o = ofs /\ bf = Full.
Proof.
  intros ge e le m id_m id_st id_fld bm ofs loc o bf Hm (co & Hco & Hsu & Hfo) Hbnd Hlv.
  inv Hlv; match goal with Ht : typeof _ = _ |- _ => cbn [typeof] in Ht; inv Ht end.
  rewrite Hco in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  rewrite Hfo in *. match goal with H : OK _ = OK _ |- _ => inv H end.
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
  repeat split. rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by exact Hbnd. reflexivity.
Qed.

Lemma assign_loc_f32_store :
  forall ge m bm o v m',
    assign_loc (genv_cenv ge) tfloat m bm o Full (Vsingle v) m' ->
    Mem.store Mfloat32 m bm (Ptrofs.unsigned o) (Vsingle v) = Some m'.
Proof.
  intros ge m bm o v m' Ha.
  inv Ha; try discriminate.
  match goal with Hch : access_mode tfloat = By_value _ |- _ => inv Hch end.
  unfold Mem.storev in *. assumption.
Qed.

Lemma mem_store_f32_unchanged_outside :
  forall m bm ofs v m',
    Mem.store Mfloat32 m bm ofs (Vsingle v) = Some m' ->
    Mem.unchanged_on (fun b o => b <> bm \/ o < ofs \/ ofs + 4 <= o) m m'.
Proof.
  intros m bm ofs v m' Hs.
  eapply Mem.store_unchanged_on; [exact Hs |].
  intros i Hi [Hne | [Hlo | Hhi]]; try contradiction;
    cbn [size_chunk] in Hi; lia.
Qed.

Lemma sem_cmp_single_single :
  forall (ce : composite_env) op x y m,
    Cop.sem_binary_operation ce op (Vsingle x) tfloat (Vsingle y) tfloat m =
    match op with
    | Olt => Some (Val.of_bool (Float32.cmp Clt x y))
    | Ogt => Some (Val.of_bool (Float32.cmp Cgt x y))
    | _   => Cop.sem_binary_operation ce op (Vsingle x) tfloat (Vsingle y) tfloat m
    end.
Proof.
  intros ce op x y m. destruct op; reflexivity.
Qed.

Lemma bool_val_of_bool_t :
  forall b m, Cop.bool_val (Val.of_bool b) tint m = Some b.
Proof. destruct b; reflexivity. Qed.

Local Transparent Float32.cmp Float32.compare.

Lemma f32_cmp_gt_false_le :
  forall a b : float32,
    f32_fin a -> f32_fin b ->
    Float32.cmp Cgt a b = false ->
    Float32.cmp Cle a b = true /\ (f32_R a <= f32_R b)%R.
Proof.
  intros a b Ha Hb Hgt.
  unfold Float32.cmp, Float32.compare in *.
  rewrite Binary.Bcompare_correct in * by assumption.
  destruct (Rcompare (f32_R a) (f32_R b)) eqn:E; cbn in Hgt; try discriminate.
  - split; [reflexivity |]. apply Rcompare_Eq_inv in E. lra.
  - split; [reflexivity |]. apply Rcompare_Lt_inv in E. lra.
Qed.

Lemma f32_cmp_lt_true_lt :
  forall a b : float32,
    f32_fin a -> f32_fin b ->
    Float32.cmp Clt a b = true ->
    (f32_R a < f32_R b)%R.
Proof.
  intros a b Ha Hb Hlt.
  unfold Float32.cmp, Float32.compare in Hlt.
  rewrite Binary.Bcompare_correct in Hlt by assumption.
  destruct (Rcompare (f32_R a) (f32_R b)) eqn:E; cbn in Hlt; try discriminate.
  exact (Rcompare_Lt_inv _ _ E).
Qed.

Lemma f32_cmp_lt_false_ge :
  forall a b : float32,
    f32_fin a -> f32_fin b ->
    Float32.cmp Clt a b = false ->
    (f32_R b <= f32_R a)%R.
Proof.
  intros a b Ha Hb Hlt.
  unfold Float32.cmp, Float32.compare in Hlt.
  rewrite Binary.Bcompare_correct in Hlt by assumption.
  destruct (Rcompare (f32_R a) (f32_R b)) eqn:E; cbn in Hlt; try discriminate.
  - apply Rcompare_Eq_inv in E. lra.
  - apply Rcompare_Gt_inv in E. lra.
Qed.

Lemma f32_cmp_gt_true_gt :
  forall a b : float32,
    f32_fin a -> f32_fin b ->
    Float32.cmp Cgt a b = true ->
    (f32_R b < f32_R a)%R.
Proof.
  intros a b Ha Hb Hgt.
  unfold Float32.cmp, Float32.compare in Hgt.
  rewrite Binary.Bcompare_correct in Hgt by assumption.
  destruct (Rcompare (f32_R a) (f32_R b)) eqn:E; cbn in Hgt; try discriminate.
  exact (Rcompare_Gt_inv _ _ E).
Qed.

Lemma f32_cmp_refl_le :
  forall a : float32, f32_fin a -> Float32.cmp Cle a a = true.
Proof.
  intros a Ha.
  unfold Float32.cmp, Float32.compare.
  rewrite Binary.Bcompare_correct by exact Ha.
  rewrite Rcompare_Eq by reflexivity. reflexivity.
Qed.

Local Transparent Float32.sub Float32.neg.

Lemma f32_sub_0_5_bounds :
  forall fv,
    f32_fin fv ->
    (0 <= f32_R fv <= 28)%R ->
    let fv' := Float32.sub fv f32_0_5 in
    f32_fin fv' /\ (-(1 / 2) <= f32_R fv' <= 28)%R.
Proof.
  intros fv Hfv Hrng fv'.
  destruct f32_caps_exact_real as (_ & _ & Hf05 & Hr05 & _).
  unfold fv', Float32.sub.
  pose proof (Binary.Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_NE fv f32_0_5 Hfv Hf05) as Hbm.
  rewrite Hr05 in Hbm.
  (* Note: exact round of x in [-1/2, 27.5] stays inside [-1/2, 28] since -1/2 and 28 are exact binary32 *)
  assert (Hge_neg05 : (-(1 / 2) <= Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                                     (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
                                     (f32_R fv - 1 / 2))%R).
  { replace (-(1 / 2))%R with (Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                                 (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (-(1 / 2))%R).
    - apply Generic_fmt.round_le; [apply FLT.FLT_exp_valid; unfold FLX.Prec_gt_0; lia | apply BinarySingleNaN.valid_rnd_round_mode | lra].
    - apply Generic_fmt.round_generic; [apply BinarySingleNaN.valid_rnd_round_mode |].
      replace (-(1 / 2))%R with (f32_R (Float32.neg f32_0_5))
        by (unfold Float32.neg; rewrite Binary.B2R_Bopp; lra).
      apply Binary.generic_format_B2R. }
  assert (Hle_28 : (Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                      (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
                      (f32_R fv - 1 / 2) <= 28)%R).
  { destruct f32_caps_exact_real as (_ & _ & _ & _ & _ & _ & _ & Hr28 & _).
    replace 28%R with (Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                         (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) 28%R).
    - apply Generic_fmt.round_le; [apply FLT.FLT_exp_valid; unfold FLX.Prec_gt_0; lia | apply BinarySingleNaN.valid_rnd_round_mode | lra].
    - apply Generic_fmt.round_generic; [apply BinarySingleNaN.valid_rnd_round_mode |].
      rewrite <- Hr28. apply Binary.generic_format_B2R. }
  assert (Hbig : (1000000 < Raux.bpow Zaux.radix2 128)%R).
  { unfold Raux.bpow. simpl. lra. }
  assert (Hlt_bpow : (Rabs (Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                              (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
                              (f32_R fv - 1 / 2)) < Raux.bpow Zaux.radix2 128)%R).
  { apply Rabs_def1; lra. }
  rewrite Raux.Rlt_bool_true in Hbm by exact Hlt_bpow.
  destruct Hbm as [Hr_eq [Hfin _]].
  split; [exact Hfin |].
  exact (eq_ind_r (fun t => (-(1 / 2) <= t <= 28)%R) (conj Hge_neg05 Hle_28) Hr_eq).
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. `mario_actions_submerged.f_check_water_jump`: Full `eval_funcall`    *)
(*    (`INPUT_A_PRESSED == 0` -> returns `0`, `m' = m`, `tr = E0`)         *)
(* ----------------------------------------------------------------------- *)

Lemma eval_ms_u16_field_inv :
  forall ge e le m id_m id_st id_fld bm ofs v,
    le ! id_m = Some (Vptr bm Ptrofs.zero) ->
    (exists co,
        (genv_cenv ge) ! id_st = Some co /\
        co_su co = Struct /\
        field_offset (genv_cenv ge) id_fld (co_members co) = OK (ofs, Full)) ->
    0 <= ofs <= Ptrofs.max_unsigned ->
    eval_expr ge e le m
      (Efield (Ederef (Etempvar id_m (tptr (Tstruct id_st noattr)))
                      (Tstruct id_st noattr)) id_fld tushort)
      v ->
    Mem.load Mint16unsigned m bm ofs = Some v.
Proof.
  intros ge e le m id_m id_st id_fld bm ofs v Hm (co & Hco & Hsu & Hfo) Hbnd Hev.
  inv Hev.
  match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end;
    match goal with Ht : typeof _ = _ |- _ => cbn [typeof] in Ht; inv Ht end.
  rewrite Hco in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  rewrite Hfo in *. match goal with H : OK _ = OK _ |- _ => inv H end.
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
  match goal with Hdf : deref_loc _ _ _ _ _ _ |- _ =>
    inv Hdf; [| discriminate | discriminate]
  end.
  match goal with Hch : access_mode tushort = By_value _ |- _ => inv Hch end.
  unfold Mem.loadv in *.
  try (rewrite Ptrofs.add_zero_l in *).
  rewrite Ptrofs.unsigned_repr in * by exact Hbnd.
  assumption.
Qed.

Lemma int_and_zero_ext16_two_zero :
  forall inp : int,
    Int.and inp (Int.repr 2) = Int.zero ->
    Int.and (Int.zero_ext 16 inp) (Int.repr 2) = Int.zero.
Proof.
  intros inp Hand.
  apply Int.same_bits_eq. intros i Hi.
  rewrite Int.bits_and by exact Hi.
  rewrite Int.bits_zero_ext by lia.
  destruct (zlt i 16) as [Hlt16 | Hge16].
  - rewrite <- Int.bits_and by exact Hi.
    rewrite Hand. reflexivity.
  - assert (H2 : Int.testbit (Int.repr 2) i = false).
    { rewrite Int.testbit_repr by exact Hi.
      change 2 with (2^1).
      rewrite Z.pow2_bits_false by lia. reflexivity. }
    rewrite H2, andb_false_r, Int.bits_zero. reflexivity.
Qed.

Theorem op_check_water_jump_0xA_returns_false :
  forall ge m bm py inp n_probe tr m' vres,
    cenv_has_submerged ge ->
    Mem.load Mfloat32 m bm 64 = Some (Vsingle py) ->
    Float32.to_int (Float32.add py f32_1_5) = Some n_probe ->
    Mem.load Mint16unsigned m bm 2 = Some (Vint inp) ->
    Int.and inp (Int.repr c_INPUT_A_PRESSED) = Int.zero ->
    eval_funcall function_entry2 ge m
      (Internal mario_actions_submerged.f_check_water_jump)
      [Vptr bm Ptrofs.zero] tr m' vres ->
    tr = E0 /\ m' = m /\ vres = Vint Int.zero.
Proof.
  intros ge m bm py inp n_probe tr m' vres Hce Hpy Htoi Hinp Hand Hcall.
  destruct Hce as (co & Hco & Hsu & Hfo_inp & Hfo_pos & _).
  assert (Hinp_ce : exists co0, (genv_cenv ge) ! mario_actions_submerged._MarioState = Some co0 /\
                    co_su co0 = Struct /\
                    field_offset (genv_cenv ge) mario_actions_submerged._input (co_members co0) = OK (2, Full))
    by (exists co; repeat split; assumption).
  unfold c_INPUT_A_PRESSED in Hand.
  pose proof (int_and_zero_ext16_two_zero inp Hand) as Hze.
  inv Hcall.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  unfold mario_actions_submerged.f_check_water_jump in *.
  cbn [fn_vars fn_params fn_temps fn_body bind_parameter_temps create_undef_temps] in *.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
  match goal with Hb : Some _ = Some _ |- _ => inv Hb end.
  match goal with Hfr : Mem.free_list _ _ = Some _ |- _ => cbn in Hfr; inv Hfr end.
  (* Step 1: outer sequence (probe setup) ; (input check ; return 0) *)
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hs end.
  2:{ match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sset _ _)) _ _ _ _ |- _ =>
        eapply OpMarioStep.exec_stmt_no_abrupt_normal in H; [congruence | reflexivity]
      end. }
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sset _ _)) _ _ _ _ |- _ => inv H1 end.
  2:{ match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ =>
        eapply OpMarioStep.exec_stmt_no_abrupt_normal in H2; [congruence | reflexivity]
      end. }
  match goal with Ht11 : exec_stmt _ _ _ _ _ (Sset mario_actions_submerged._t'11 _) _ _ _ _ |- _ => inv Ht11 end.
  match goal with Hpr : exec_stmt _ _ _ _ _ (Sset mario_actions_submerged._probe _) _ _ _ _ |- _ => inv Hpr end.
  (* Helper assertion: evaluate (t'5 = m->input; if (t'5 & 2) ... else skip) *)
  assert (Hinput_branch : forall e_b le0 m_b tr0 le1 m1 out0,
    le0 ! mario_actions_submerged._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mint16unsigned m_b bm 2 = Some (Vint inp) ->
    exec_stmt function_entry2 ge e_b le0 m_b
      (match fn_body mario_actions_submerged.f_check_water_jump with
       | Ssequence _ (Ssequence s _) => s
       | _ => Sskip
       end)
      tr0 le1 m1 out0 ->
    out0 = Out_normal /\ tr0 = E0 /\ m1 = m_b).
  { intros e_b le0 m_b tr0 le1 m1 out0 Hm0 Hinp0 Hex.
    cbn [fn_body mario_actions_submerged.f_check_water_jump] in Hex.
    inv Hex.
    2:{ match goal with Ht5 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ =>
          eapply OpMarioStep.exec_stmt_no_abrupt_normal in Ht5; [congruence | reflexivity]
        end. }
    match goal with Ht5 : exec_stmt _ _ _ _ _ (Sset mario_actions_submerged._t'5 _) _ _ _ _ |- _ => inv Ht5 end.
    match goal with Hev_in : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
      eapply eval_ms_u16_field_inv in Hev_in
    end.
    2:{ exact Hm0. }
    2:{ exact Hinp_ce. }
    2:{ split; [lia | apply Z.leb_le; vm_compute; reflexivity]. }
    rewrite Hinp0 in *.
    match goal with H : Some _ = Some _ |- _ => inv H end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
    match goal with Hev : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ =>
      inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
    end.
    match goal with Htv : eval_expr _ _ _ _ (Etempvar mario_actions_submerged._t'5 _) _ |- _ =>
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
    auto. }
  assert (Hm_cur : forall le_b v_a v_b,
    le_b ! mario_actions_submerged._m = Some (Vptr bm Ptrofs.zero) ->
    (PTree.set mario_actions_submerged._probe v_b
       (PTree.set mario_actions_submerged._t'11 v_a le_b))
      ! mario_actions_submerged._m = Some (Vptr bm Ptrofs.zero)).
  { intros le_b v_a v_b Hmb.
    repeat (rewrite PTree.gso by (vm_compute; discriminate)). exact Hmb. }
  (* Step 2: (input check) ; return 0 *)
  match goal with Hs2 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hs2 end.
  2:{ match goal with Hinb : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_actions_submerged._t'5 _) _) _ _ _ _ |- _ =>
        pose proof (Hinput_branch _ _ _ _ _ _ _ (Hm_cur _ _ _ ltac:(repeat (rewrite PTree.gso by (vm_compute; discriminate)); rewrite PTree.gss; reflexivity)) Hinp Hinb) as (Ho & _)
      end. congruence. }
  match goal with Hinb : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_actions_submerged._t'5 _) _) _ _ _ _ |- _ =>
    pose proof (Hinput_branch _ _ _ _ _ _ _ (Hm_cur _ _ _ ltac:(repeat (rewrite PTree.gso by (vm_compute; discriminate)); rewrite PTree.gss; reflexivity)) Hinp Hinb) as (_ & -> & ->)
  end.
  match goal with Hret : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hret end.
  match goal with Hr0 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv Hr0; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  match goal with Hov : outcome_result_value _ _ _ _ |- _ => inv Hov end.
  cbn in *.
  repeat match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end.
  repeat split; try reflexivity.
Qed.

Theorem linked_check_water_jump_0xA_returns_false :
  forall lp m bm py inp n_probe tr m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    Mem.load Mfloat32 m bm 64 = Some (Vsingle py) ->
    Float32.to_int (Float32.add py f32_1_5) = Some n_probe ->
    Mem.load Mint16unsigned m bm 2 = Some (Vint inp) ->
    Int.and inp (Int.repr c_INPUT_A_PRESSED) = Int.zero ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal mario_actions_submerged.f_check_water_jump)
      [Vptr bm Ptrofs.zero] tr m' vres ->
    tr = E0 /\ m' = m /\ vres = Vint Int.zero.
Proof.
  intros lp m bm py inp n_probe tr m' vres Hcore Hpy Htoi Hinp Hand Hcall.
  destruct (linked_core_preserves_swim_and_walk lp Hcore) as (_ & _ & Hce & _).
  exact (op_check_water_jump_0xA_returns_false _ _ _ _ _ _ _ _ _ Hce Hpy Htoi Hinp Hand Hcall).
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. `mario_actions_submerged.f_update_swimming_speed`: Exact `exec_stmt` *)
(*    (`|forwardVel'| <= 28.0f <= 32.0f`)                                  *)
(* ----------------------------------------------------------------------- *)

Definition s_swim_set_max : statement :=
  Sset mario_actions_submerged._maxSpeed (Econst_single f32_28 tfloat).

Definition s_swim_clamp_lo : statement :=
  Ssequence
    (Sset mario_actions_submerged._t'18
       (Efield (Ederef (Etempvar mario_actions_submerged._m
                          (tptr (Tstruct mario_actions_submerged._MarioState noattr)))
                       (Tstruct mario_actions_submerged._MarioState noattr))
               mario_actions_submerged._forwardVel tfloat))
    (Sifthenelse
       (Ebinop Olt (Etempvar mario_actions_submerged._t'18 tfloat)
          (Econst_single f32_0 tfloat) tint)
       (Sassign
          (Efield (Ederef (Etempvar mario_actions_submerged._m
                             (tptr (Tstruct mario_actions_submerged._MarioState noattr)))
                          (Tstruct mario_actions_submerged._MarioState noattr))
                  mario_actions_submerged._forwardVel tfloat)
          (Econst_single f32_0 tfloat))
       Sskip).

Definition s_swim_clamp_hi : statement :=
  Ssequence
    (Sset mario_actions_submerged._t'17
       (Efield (Ederef (Etempvar mario_actions_submerged._m
                          (tptr (Tstruct mario_actions_submerged._MarioState noattr)))
                       (Tstruct mario_actions_submerged._MarioState noattr))
               mario_actions_submerged._forwardVel tfloat))
    (Sifthenelse
       (Ebinop Ogt (Etempvar mario_actions_submerged._t'17 tfloat)
          (Etempvar mario_actions_submerged._maxSpeed tfloat) tint)
       (Sassign
          (Efield (Ederef (Etempvar mario_actions_submerged._m
                             (tptr (Tstruct mario_actions_submerged._MarioState noattr)))
                          (Tstruct mario_actions_submerged._MarioState noattr))
                  mario_actions_submerged._forwardVel tfloat)
          (Etempvar mario_actions_submerged._maxSpeed tfloat))
       Sskip).

Definition s_swim_decel : statement :=
  Ssequence
    (Sset mario_actions_submerged._t'15
       (Efield (Ederef (Etempvar mario_actions_submerged._m
                          (tptr (Tstruct mario_actions_submerged._MarioState noattr)))
                       (Tstruct mario_actions_submerged._MarioState noattr))
               mario_actions_submerged._forwardVel tfloat))
    (Sifthenelse
       (Ebinop Ogt (Etempvar mario_actions_submerged._t'15 tfloat)
          (Etempvar mario_actions_submerged._decelThreshold tfloat) tint)
       (Ssequence
          (Sset mario_actions_submerged._t'16
             (Efield (Ederef (Etempvar mario_actions_submerged._m
                                (tptr (Tstruct mario_actions_submerged._MarioState noattr)))
                             (Tstruct mario_actions_submerged._MarioState noattr))
                     mario_actions_submerged._forwardVel tfloat))
          (Sassign
             (Efield (Ederef (Etempvar mario_actions_submerged._m
                                (tptr (Tstruct mario_actions_submerged._MarioState noattr)))
                             (Tstruct mario_actions_submerged._MarioState noattr))
                     mario_actions_submerged._forwardVel tfloat)
             (Ebinop Osub (Etempvar mario_actions_submerged._t'16 tfloat)
                (Econst_single f32_0_5 tfloat) tfloat)))
       Sskip).

Definition s_swim_clamps_seq : statement :=
  Ssequence s_swim_set_max (Ssequence s_swim_clamp_lo s_swim_clamp_hi).

Definition s_swim_clamps_and_decel : statement :=
  Ssequence s_swim_clamps_seq s_swim_decel.

(** Pin the exact clamp and decel sub-statements directly inside
    `mario_actions_submerged.f_update_swimming_speed.(fn_body)`. *)
Theorem swim_clamps_pinned :
  match fn_body mario_actions_submerged.f_update_swimming_speed with
  | Ssequence _ (Ssequence s_max (Ssequence _ (Ssequence s_lo (Ssequence s_hi (Ssequence s_dec _))))) =>
      s_max = s_swim_set_max /\
      s_lo = s_swim_clamp_lo /\
      s_hi = s_swim_clamp_hi /\
      s_dec = s_swim_decel
  | _ => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma op_swim_clamp_lo_exec :
  forall ge e le m bm fv tr le' m' out,
    cenv_has_submerged ge ->
    le ! mario_actions_submerged._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mfloat32 m bm 84 = Some (Vsingle fv) ->
    f32_fin fv ->
    exec_stmt function_entry2 ge e le m s_swim_clamp_lo tr le' m' out ->
    out = Out_normal /\
    tr = E0 /\
    le' ! mario_actions_submerged._m = Some (Vptr bm Ptrofs.zero) /\
    le' ! mario_actions_submerged._maxSpeed = le ! mario_actions_submerged._maxSpeed /\
    le' ! mario_actions_submerged._decelThreshold = le ! mario_actions_submerged._decelThreshold /\
    Mem.unchanged_on (fun b o => b <> bm \/ o < 84 \/ 88 <= o) m m' /\
    exists fv',
      Mem.load Mfloat32 m' bm 84 = Some (Vsingle fv') /\
      f32_fin fv' /\
      (0 <= f32_R fv')%R /\
      (fv' = f32_0 \/ fv' = fv).
Proof.
  intros ge e le m bm fv tr le' m' out Hce Hm Hfv Hfin Hexec.
  destruct Hce as (co & Hco & Hsu & _ & _ & Hfo_fv).
  assert (Hfv_ce : exists co0, (genv_cenv ge) ! mario_actions_submerged._MarioState = Some co0 /\
                   co_su co0 = Struct /\
                   field_offset (genv_cenv ge) mario_actions_submerged._forwardVel (co_members co0) = OK (84, Full))
    by (exists co; repeat split; assumption).
  destruct f32_caps_exact_real as (Hf0 & Hr0 & _).
  unfold s_swim_clamp_lo in Hexec.
  inv Hexec.
  2:{ match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end. congruence. }
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_actions_submerged._t'18 _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hev_f : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
    eapply eval_ms_f32_field_inv in Hev_f;
    [| exact Hm | exact Hfv_ce | split; [lia | apply Z.leb_le; vm_compute; reflexivity]]
  end.
  rewrite Hfv in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
  match goal with Hev : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ =>
    inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  match goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_submerged._t'18 _) _ |- _ =>
    inv H1; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  rewrite PTree.gss in *.
  match goal with H : Some _ = Some _ |- _ => inv H end.
  match goal with H2 : eval_expr _ _ _ _ (Econst_single f32_0 _) _ |- _ =>
    inv H2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  match goal with Hop : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hop; rewrite sem_cmp_single_single in Hop; inv Hop
  end.
  match goal with Hb : bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hb; rewrite bool_val_of_bool_t in Hb; inv Hb
  end.
  match goal with Hif : exec_stmt _ _ _ _ _ (if ?c then _ else _) _ _ _ _ |- _ =>
    let b := fresh "bc" in remember c as b eqn:Hlt; destruct b
  end.
  - (* fv < 0.0f -> m->forwardVel = 0.0f *)
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end.
    match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
      eapply eval_ms_f32_lvalue_inv in Hlv;
      [| rewrite PTree.gso by (vm_compute; discriminate); exact Hm
       | exact Hfv_ce
       | split; [lia | apply Z.leb_le; vm_compute; reflexivity]];
      destruct Hlv as (-> & Hofs & ->)
    end.
    match goal with Hr : eval_expr _ _ _ _ (Econst_single f32_0 _) _ |- _ =>
      inv Hr; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
    end.
    cbn in *.
    match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal into Hst end.
    match goal with Hc : Some _ = Some _ |- _ => inv Hc end.
    apply assign_loc_f32_store in Hst; rewrite Hofs in Hst.
    split; [reflexivity |].
    split; [reflexivity |].
    split; [try (rewrite PTree.gso by (vm_compute; discriminate)); exact Hm |].
    split; [repeat (rewrite PTree.gso by (vm_compute; discriminate)); reflexivity |].
    split; [repeat (rewrite PTree.gso by (vm_compute; discriminate)); reflexivity |].
    split; [exact (mem_store_f32_unchanged_outside _ _ _ _ _ Hst) |].
    exists f32_0; split; [exact (Mem.load_store_same _ _ _ _ _ _ Hst) |].
    split; [exact Hf0 | split; [lra | left; reflexivity]].
  - (* fv >= 0.0f -> skip *)
    symmetry in Hlt. change (Float32.cmp Clt fv f32_0 = false) in Hlt.
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    pose proof (f32_cmp_lt_false_ge fv f32_0 Hfin Hf0 Hlt) as Hge.
    split; [reflexivity |].
    split; [reflexivity |].
    split; [rewrite PTree.gso by (vm_compute; discriminate); exact Hm |].
    split; [rewrite PTree.gso by (vm_compute; discriminate); reflexivity |].
    split; [rewrite PTree.gso by (vm_compute; discriminate); reflexivity |].
    split; [apply Mem.unchanged_on_refl |].
    exists fv. split; [exact Hfv | split; [exact Hfin | split; [lra | right; reflexivity]]].
Qed.

Lemma op_swim_clamp_hi_exec :
  forall ge e le m bm fv tr le' m' out,
    cenv_has_submerged ge ->
    le ! mario_actions_submerged._m = Some (Vptr bm Ptrofs.zero) ->
    le ! mario_actions_submerged._maxSpeed = Some (Vsingle f32_28) ->
    Mem.load Mfloat32 m bm 84 = Some (Vsingle fv) ->
    f32_fin fv ->
    (0 <= f32_R fv)%R ->
    exec_stmt function_entry2 ge e le m s_swim_clamp_hi tr le' m' out ->
    out = Out_normal /\
    tr = E0 /\
    le' ! mario_actions_submerged._m = Some (Vptr bm Ptrofs.zero) /\
    le' ! mario_actions_submerged._decelThreshold = le ! mario_actions_submerged._decelThreshold /\
    Mem.unchanged_on (fun b o => b <> bm \/ o < 84 \/ 88 <= o) m m' /\
    exists fv',
      Mem.load Mfloat32 m' bm 84 = Some (Vsingle fv') /\
      f32_fin fv' /\
      (0 <= f32_R fv' <= 28)%R.
Proof.
  intros ge e le m bm fv tr le' m' out Hce Hm Hmax Hfv Hfin Hge0 Hexec.
  destruct Hce as (co & Hco & Hsu & _ & _ & Hfo_fv).
  assert (Hfv_ce : exists co0, (genv_cenv ge) ! mario_actions_submerged._MarioState = Some co0 /\
                   co_su co0 = Struct /\
                   field_offset (genv_cenv ge) mario_actions_submerged._forwardVel (co_members co0) = OK (84, Full))
    by (exists co; repeat split; assumption).
  destruct f32_caps_exact_real as (_ & _ & _ & _ & _ & _ & Hf28 & Hr28 & _).
  unfold s_swim_clamp_hi in Hexec.
  inv Hexec.
  2:{ match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end. congruence. }
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_actions_submerged._t'17 _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hev_f : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
    eapply eval_ms_f32_field_inv in Hev_f;
    [| exact Hm | exact Hfv_ce | split; [lia | apply Z.leb_le; vm_compute; reflexivity]]
  end.
  rewrite Hfv in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
  match goal with Hev : eval_expr _ _ _ _ (Ebinop Ogt _ _ _) _ |- _ =>
    inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  match goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_submerged._t'17 _) _ |- _ =>
    inv H1; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  rewrite PTree.gss in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  match goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_submerged._maxSpeed _) _ |- _ =>
    inv H2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  rewrite PTree.gso in * by (vm_compute; discriminate).
  rewrite Hmax in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  match goal with Hop : sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hop; rewrite sem_cmp_single_single in Hop; inv Hop
  end.
  match goal with Hb : bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hb; rewrite bool_val_of_bool_t in Hb; inv Hb
  end.
  match goal with Hif : exec_stmt _ _ _ _ _ (if ?c then _ else _) _ _ _ _ |- _ =>
    let b := fresh "bc" in remember c as b eqn:Hgt; destruct b
  end.
  -
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end.
    match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
      eapply eval_ms_f32_lvalue_inv in Hlv;
      [| rewrite PTree.gso by (vm_compute; discriminate); exact Hm
       | exact Hfv_ce
       | split; [lia | apply Z.leb_le; vm_compute; reflexivity]];
      destruct Hlv as (-> & Hofs & ->)
    end.
    match goal with Hr : eval_expr _ _ _ _ (Etempvar mario_actions_submerged._maxSpeed _) _ |- _ =>
      inv Hr; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
    end.
    rewrite PTree.gso in * by (vm_compute; discriminate).
    rewrite Hmax in *. match goal with H : Some _ = Some _ |- _ => inv H end.
    cbn in *.
    match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal into Hst end.
    match goal with Hc : Some _ = Some _ |- _ => inv Hc end.
    apply assign_loc_f32_store in Hst; rewrite Hofs in Hst.
    split; [reflexivity |].
    split; [reflexivity |].
    split; [try (rewrite PTree.gso by (vm_compute; discriminate)); exact Hm |].
    split; [repeat (rewrite PTree.gso by (vm_compute; discriminate)); reflexivity |].
    split; [exact (mem_store_f32_unchanged_outside _ _ _ _ _ Hst) |].
    exists f32_28; split; [exact (Mem.load_store_same _ _ _ _ _ _ Hst) |].
    split; [exact Hf28 | lra].
  - symmetry in Hgt. change (Float32.cmp Cgt fv f32_28 = false) in Hgt.
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    pose proof (f32_cmp_gt_false_le fv f32_28 Hfin Hf28 Hgt) as [_ Hle].
    split; [reflexivity |].
    split; [reflexivity |].
    split; [rewrite PTree.gso by (vm_compute; discriminate); exact Hm |].
    split; [rewrite PTree.gso by (vm_compute; discriminate); reflexivity |].
    split; [apply Mem.unchanged_on_refl |].
    exists fv. split; [exact Hfv | split; [exact Hfin | lra]].
Qed.

Theorem op_swim_clamp_lo_hi_bounds :
  forall ge e le m bm fv tr le' m' out,
    cenv_has_submerged ge ->
    le ! mario_actions_submerged._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mfloat32 m bm 84 = Some (Vsingle fv) ->
    f32_fin fv ->
    exec_stmt function_entry2 ge e le m s_swim_clamps_seq tr le' m' out ->
    out = Out_normal /\
    tr = E0 /\
    Mem.unchanged_on (fun b o => b <> bm \/ o < 84 \/ 88 <= o) m m' /\
    exists fv',
      Mem.load Mfloat32 m' bm 84 = Some (Vsingle fv') /\
      f32_fin fv' /\
      (0 <= f32_R fv' <= 28)%R /\
      (f32_R fv' <= 32)%R.
Proof.
  intros ge e le m bm fv tr le' m' out Hce Hm Hfv Hfin Hexec.
  unfold s_swim_clamps_seq in Hexec.
  inv Hexec.
  2:{ match goal with Hs : exec_stmt _ _ _ _ _ s_swim_set_max _ _ _ _ |- _ => inv Hs end. congruence. }
  match goal with Hset : exec_stmt _ _ _ _ _ s_swim_set_max _ _ _ _ |- _ =>
    unfold s_swim_set_max in Hset; inv Hset
  end.
  match goal with Hev : eval_expr _ _ _ _ (Econst_single f32_28 _) _ |- _ =>
    inv Hev; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end ]
  end.
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence s_swim_clamp_lo s_swim_clamp_hi) _ _ _ _ |- _ =>
    inv Hseq
  end.
  2:{ match goal with Hlo : exec_stmt _ _ _ _ _ s_swim_clamp_lo _ _ _ _ |- _ =>
        eapply op_swim_clamp_lo_exec in Hlo;
        [destruct Hlo as (Hout & _); congruence
        | exact Hce
        | rewrite PTree.gso by discriminate; exact Hm
        | exact Hfv
        | exact Hfin]
      end. }
  match goal with Hlo : exec_stmt _ _ _ _ _ s_swim_clamp_lo _ _ _ _ |- _ =>
    eapply op_swim_clamp_lo_exec in Hlo;
    [destruct Hlo as (_ & -> & Hm1 & Hmax1 & _ & Hunc1 & fv1 & Hfv1 & Hfin1 & Hge1 & _)
    | exact Hce
    | rewrite PTree.gso by discriminate; exact Hm
    | exact Hfv
    | exact Hfin]
  end.
  rewrite PTree.gss in Hmax1.
  match goal with Hhi : exec_stmt _ _ _ _ _ s_swim_clamp_hi _ _ _ _ |- _ =>
    pose proof (op_swim_clamp_hi_exec _ _ _ _ _ _ _ _ _ _ Hce Hm1 Hmax1 Hfv1 Hfin1 Hge1 Hhi)
      as (Hout2 & -> & _ & _ & Hunc2 & fv2 & Hfv2 & Hfin2 & Hrng2)
  end.
  split; [exact Hout2 |].
  split; [reflexivity |].
  split; [eapply Mem.unchanged_on_trans; [exact Hunc1 | exact Hunc2] |].
  exists fv2. split; [exact Hfv2 | split; [exact Hfin2 | lra]].
Qed.

Theorem op_swim_full_clamp_decel_bounds :
  forall ge e le m bm fv decel tr le' m' out,
    cenv_has_submerged ge ->
    le ! mario_actions_submerged._m = Some (Vptr bm Ptrofs.zero) ->
    le ! mario_actions_submerged._decelThreshold = Some (Vsingle decel) ->
    Mem.load Mfloat32 m bm 84 = Some (Vsingle fv) ->
    f32_fin fv ->
    f32_fin decel ->
    exec_stmt function_entry2 ge e le m s_swim_clamps_and_decel tr le' m' out ->
    out = Out_normal /\
    tr = E0 /\
    Mem.unchanged_on (fun b o => b <> bm \/ o < 84 \/ 88 <= o) m m' /\
    exists fv',
      Mem.load Mfloat32 m' bm 84 = Some (Vsingle fv') /\
      f32_fin fv' /\
      (-(1 / 2) <= f32_R fv' <= 28)%R /\
      (Rabs (f32_R fv') <= 28)%R /\
      (Rabs (f32_R fv') <= 32)%R.
Proof.
  intros ge e le m bm fv decel tr le' m' out Hce Hm Hdec Hfv Hfin Hfdec Hexec.
  pose proof Hce as Hce'.
  destruct Hce' as (co & Hco & Hsu & _ & _ & Hfo_fv).
  assert (Hfv_ce : exists co0, (genv_cenv ge) ! mario_actions_submerged._MarioState = Some co0 /\
                   co_su co0 = Struct /\
                   field_offset (genv_cenv ge) mario_actions_submerged._forwardVel (co_members co0) = OK (84, Full))
    by (exists co; repeat split; assumption).
  unfold s_swim_clamps_and_decel in Hexec.
  inv Hexec.
  2:{ match goal with Hcl : exec_stmt _ _ _ _ _ s_swim_clamps_seq _ _ _ _ |- _ =>
        pose proof (op_swim_clamp_lo_hi_bounds _ _ _ _ _ _ _ _ _ _ Hce Hm Hfv Hfin Hcl) as (Ho & _); congruence
      end. }
  (* Step through s_swim_clamps_seq preserving _m and _decelThreshold *)
  match goal with Hcl : exec_stmt _ _ _ _ _ s_swim_clamps_seq _ _ _ _ |- _ =>
    unfold s_swim_clamps_seq in Hcl; inv Hcl
  end.
  2:{ match goal with Hs : exec_stmt _ _ _ _ _ s_swim_set_max _ _ _ _ |- _ => inv Hs end. congruence. }
  match goal with Hset : exec_stmt _ _ _ _ _ s_swim_set_max _ _ _ _ |- _ =>
    unfold s_swim_set_max in Hset; inv Hset
  end.
  match goal with Hev : eval_expr _ _ _ _ (Econst_single f32_28 _) _ |- _ =>
    inv Hev; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end ]
  end.
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence s_swim_clamp_lo s_swim_clamp_hi) _ _ _ _ |- _ =>
    inv Hseq
  end.
  2:{ match goal with Hlo : exec_stmt _ _ _ _ _ s_swim_clamp_lo _ _ _ _ |- _ =>
        eapply op_swim_clamp_lo_exec in Hlo;
        [destruct Hlo as (Ho & _); congruence
        | exact Hce
        | rewrite PTree.gso by discriminate; exact Hm
        | exact Hfv
        | exact Hfin]
      end. }
  match goal with Hlo : exec_stmt _ _ _ _ _ s_swim_clamp_lo _ _ _ _ |- _ =>
    eapply op_swim_clamp_lo_exec in Hlo;
    [destruct Hlo as (_ & -> & Hm1 & Hmax1 & Hdec1 & Hunc1 & fv1 & Hfv1 & Hfin1 & Hge1 & _)
    | exact Hce
    | rewrite PTree.gso by discriminate; exact Hm
    | exact Hfv
    | exact Hfin]
  end.
  rewrite PTree.gss in Hmax1.
  rewrite PTree.gso in Hdec1 by (vm_compute; discriminate).
  rewrite Hdec in Hdec1.
  match goal with Hhi : exec_stmt _ _ _ _ _ s_swim_clamp_hi _ _ _ _ |- _ =>
    pose proof (op_swim_clamp_hi_exec _ _ _ _ _ _ _ _ _ _ Hce Hm1 Hmax1 Hfv1 Hfin1 Hge1 Hhi)
      as (_ & -> & Hm2 & Hdec2 & Hunc2 & fv2 & Hfv2 & Hfin2 & Hrng2)
  end.
  rewrite Hdec1 in Hdec2.
  (* Now execute s_swim_decel *)
  match goal with Hd : exec_stmt _ _ _ _ _ s_swim_decel _ _ _ _ |- _ =>
    unfold s_swim_decel in Hd; inv Hd
  end.
  2:{ match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end. congruence. }
  match goal with Hs15 : exec_stmt _ _ _ _ _ (Sset mario_actions_submerged._t'15 _) _ _ _ _ |- _ => inv Hs15 end.
  match goal with Hev_f : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
    eapply eval_ms_f32_field_inv in Hev_f;
    [| exact Hm2 | exact Hfv_ce | split; [lia | apply Z.leb_le; vm_compute; reflexivity]]
  end.
  rewrite Hfv2 in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
  match goal with Hev : eval_expr _ _ _ _ (Ebinop Ogt _ _ _) _ |- _ =>
    inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  match goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_submerged._t'15 _) _ |- _ =>
    inv H1; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  rewrite PTree.gss in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  match goal with H2 : eval_expr _ _ _ _ (Etempvar mario_actions_submerged._decelThreshold _) _ |- _ =>
    inv H2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  rewrite PTree.gso in * by (vm_compute; discriminate).
  rewrite Hdec2 in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  match goal with Hop : sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hop; rewrite sem_cmp_single_single in Hop; inv Hop
  end.
  match goal with Hb : bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hb; rewrite bool_val_of_bool_t in Hb; inv Hb
  end.
  match goal with Hif : exec_stmt _ _ _ _ _ (if ?c then _ else _) _ _ _ _ |- _ =>
    let b := fresh "bc" in remember c as b eqn:Hgt; destruct b
  end.
  - (* forwardVel -= 0.5f *)
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hsq end.
    2:{ match goal with Hs16 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs16 end. congruence. }
    match goal with Hs16 : exec_stmt _ _ _ _ _ (Sset mario_actions_submerged._t'16 _) _ _ _ _ |- _ => inv Hs16 end.
    match goal with Hev_f2 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
      eapply eval_ms_f32_field_inv in Hev_f2;
      [| rewrite PTree.gso by (vm_compute; discriminate); exact Hm2 | exact Hfv_ce | split; [lia | apply Z.leb_le; vm_compute; reflexivity]]
    end.
    rewrite Hfv2 in *. match goal with H : Some _ = Some _ |- _ => inv H end.
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end.
    match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
      eapply eval_ms_f32_lvalue_inv in Hlv;
      [| repeat (rewrite PTree.gso by (vm_compute; discriminate)); exact Hm2
       | exact Hfv_ce
       | split; [lia | apply Z.leb_le; vm_compute; reflexivity]];
      destruct Hlv as (-> & Hofs & ->)
    end.
    match goal with Hsub : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
      inv Hsub; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
    end.
    match goal with Ht16 : eval_expr _ _ _ _ (Etempvar mario_actions_submerged._t'16 _) _ |- _ =>
      inv Ht16; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
    end.
    rewrite PTree.gss in *. match goal with H : Some _ = Some _ |- _ => inv H end.
    match goal with H05 : eval_expr _ _ _ _ (Econst_single f32_0_5 _) _ |- _ =>
      inv H05; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
    end.
    cbn in *.
    match goal with Hsb : Some _ = Some _ |- _ => inv Hsb end.
    match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal into Hst end.
    match goal with Hc : Some _ = Some _ |- _ => inv Hc end.
    apply assign_loc_f32_store in Hst; rewrite Hofs in Hst.
    pose proof (mem_store_f32_unchanged_outside _ _ _ _ _ Hst) as Hunc3.
    pose proof (f32_sub_0_5_bounds fv2 Hfin2 Hrng2) as [Hfin3 Hrng3].
    split; [reflexivity |].
    split; [reflexivity |].
    split; [eapply Mem.unchanged_on_trans; [exact Hunc1 | eapply Mem.unchanged_on_trans; [exact Hunc2 | exact Hunc3]] |].
    exists (Float32.sub fv2 f32_0_5).
    split; [exact (Mem.load_store_same _ _ _ _ _ _ Hst) |].
    split; [exact Hfin3 |].
    split; [exact Hrng3 |].
    split; [apply Rabs_le; lra | apply Rabs_le; lra].
  - (* skip *)
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    split; [reflexivity |].
    split; [reflexivity |].
    split; [eapply Mem.unchanged_on_trans; [exact Hunc1 | exact Hunc2] |].
    exists fv2.
    split; [exact Hfv2 |].
    split; [exact Hfin2 |].
    split; [lra |].
    split; [rewrite Rabs_right by lra; lra | rewrite Rabs_right by lra; lra].
Qed.

Theorem linked_swim_full_clamp_decel_bounds :
  forall lp e le m bm fv decel tr le' m' out,
    JRBLinkCore.jrb_linked_core lp ->
    le ! mario_actions_submerged._m = Some (Vptr bm Ptrofs.zero) ->
    le ! mario_actions_submerged._decelThreshold = Some (Vsingle decel) ->
    Mem.load Mfloat32 m bm 84 = Some (Vsingle fv) ->
    f32_fin fv ->
    f32_fin decel ->
    exec_stmt function_entry2 (globalenv lp) e le m s_swim_clamps_and_decel tr le' m' out ->
    out = Out_normal /\
    tr = E0 /\
    Mem.unchanged_on (fun b o => b <> bm \/ o < 84 \/ 88 <= o) m m' /\
    exists fv',
      Mem.load Mfloat32 m' bm 84 = Some (Vsingle fv') /\
      f32_fin fv' /\
      (-(1 / 2) <= f32_R fv' <= 28)%R /\
      (Rabs (f32_R fv') <= 28)%R /\
      (Rabs (f32_R fv') <= 32)%R.
Proof.
  intros lp e le m bm fv decel tr le' m' out Hcore Hm Hdec Hfv Hfin Hfdec Hexec.
  destruct (linked_core_preserves_swim_and_walk lp Hcore) as (_ & _ & Hce & _).
  exact (op_swim_full_clamp_decel_bounds _ _ _ _ _ _ _ _ _ _ _ Hce Hm Hdec Hfv Hfin Hfdec Hexec).
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. `mario_actions_moving.f_update_walking_speed`: Exact `exec_stmt`     *)
(*    (`forwardVel' <= 48.0f <= 56.0f`, zero trailing `forwardVel` writes) *)
(* ----------------------------------------------------------------------- *)

Definition s_walk_clamp_48 : statement :=
  Ssequence
    (Sset mario_actions_moving._t'7
       (Efield (Ederef (Etempvar mario_actions_moving._m
                          (tptr (Tstruct mario_actions_moving._MarioState noattr)))
                       (Tstruct mario_actions_moving._MarioState noattr))
               mario_actions_moving._forwardVel tfloat))
    (Sifthenelse
       (Ebinop Ogt (Etempvar mario_actions_moving._t'7 tfloat)
          (Econst_single f32_48 tfloat) tint)
       (Sassign
          (Efield (Ederef (Etempvar mario_actions_moving._m
                             (tptr (Tstruct mario_actions_moving._MarioState noattr)))
                          (Tstruct mario_actions_moving._MarioState noattr))
                  mario_actions_moving._forwardVel tfloat)
          (Econst_single f32_48 tfloat))
       Sskip).

(** Pin `s_walk_clamp_48` inside `mario_actions_moving.f_update_walking_speed.(fn_body)`
    and prove the trailing statements perform ZERO direct `m->forwardVel` writes. *)
Theorem walk_clamp_48_pinned_and_tail_clean :
  match fn_body mario_actions_moving.f_update_walking_speed with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence s_cl s_tail)))) =>
      s_cl = s_walk_clamp_48 /\
      OpActionClasses.has_assign_matching_s OpActionClasses.is_fwdvel_write_lhs s_tail = false
  | _ => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

Theorem op_walk_clamp_48_exec :
  forall ge e le m bm fv tr le' m' out,
    cenv_has_moving ge ->
    le ! mario_actions_moving._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mfloat32 m bm 84 = Some (Vsingle fv) ->
    f32_fin fv ->
    exec_stmt function_entry2 ge e le m s_walk_clamp_48 tr le' m' out ->
    out = Out_normal /\
    tr = E0 /\
    Mem.unchanged_on (fun b o => b <> bm \/ o < 84 \/ 88 <= o) m m' /\
    exists fv',
      Mem.load Mfloat32 m' bm 84 = Some (Vsingle fv') /\
      f32_fin fv' /\
      Float32.cmp Cle fv' f32_48 = true /\
      (f32_R fv' <= 48)%R /\
      (f32_R fv' <= 56)%R.
Proof.
  intros ge e le m bm fv tr le' m' out Hce Hm Hfv Hfin Hexec.
  destruct Hce as (co & Hco & Hsu & Hfo_fv).
  assert (Hfv_ce : exists co0, (genv_cenv ge) ! mario_actions_moving._MarioState = Some co0 /\
                   co_su co0 = Struct /\
                   field_offset (genv_cenv ge) mario_actions_moving._forwardVel (co_members co0) = OK (84, Full))
    by (exists co; repeat split; assumption).
  destruct f32_caps_exact_real as (_ & _ & _ & _ & _ & _ & _ & _ & Hf48 & Hr48).
  unfold s_walk_clamp_48 in Hexec.
  inv Hexec.
  2:{ match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end. congruence. }
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_actions_moving._t'7 _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hev_f : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
    eapply eval_ms_f32_field_inv in Hev_f;
    [| exact Hm | exact Hfv_ce | split; [lia | apply Z.leb_le; vm_compute; reflexivity]]
  end.
  rewrite Hfv in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
  match goal with Hev : eval_expr _ _ _ _ (Ebinop Ogt _ _ _) _ |- _ =>
    inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  match goal with H1 : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'7 _) _ |- _ =>
    inv H1; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  rewrite PTree.gss in *. match goal with H : Some _ = Some _ |- _ => inv H end.
  match goal with H2 : eval_expr _ _ _ _ (Econst_single f32_48 _) _ |- _ =>
    inv H2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
  end.
  match goal with Hop : sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hop; rewrite sem_cmp_single_single in Hop; inv Hop
  end.
  match goal with Hb : bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hb; rewrite bool_val_of_bool_t in Hb; inv Hb
  end.
  match goal with Hif : exec_stmt _ _ _ _ _ (if ?c then _ else _) _ _ _ _ |- _ =>
    let b := fresh "bc" in remember c as b eqn:Hgt; destruct b
  end.
  - (* fv > 48.0f -> m->forwardVel = 48.0f *)
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end.
    match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
      eapply eval_ms_f32_lvalue_inv in Hlv;
      [| rewrite PTree.gso by (vm_compute; discriminate); exact Hm
       | exact Hfv_ce
       | split; [lia | apply Z.leb_le; vm_compute; reflexivity]];
      destruct Hlv as (-> & Hofs & ->)
    end.
    match goal with Hr : eval_expr _ _ _ _ (Econst_single f32_48 _) _ |- _ =>
      inv Hr; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ]
    end.
    cbn in *.
    match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal into Hst end.
    match goal with Hc : Some _ = Some _ |- _ => inv Hc end.
    apply assign_loc_f32_store in Hst; rewrite Hofs in Hst.
    split; [reflexivity |].
    split; [reflexivity |].
    split; [exact (mem_store_f32_unchanged_outside _ _ _ _ _ Hst) |].
    exists f32_48.
    split; [exact (Mem.load_store_same _ _ _ _ _ _ Hst) |].
    split; [exact Hf48 |].
    split; [exact (f32_cmp_refl_le f32_48 Hf48) | lra].
  - (* fv <= 48.0f -> skip *)
    symmetry in Hgt. change (Float32.cmp Cgt fv f32_48 = false) in Hgt.
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    pose proof (f32_cmp_gt_false_le fv f32_48 Hfin Hf48 Hgt) as [Hcle Hle].
    split; [reflexivity |].
    split; [reflexivity |].
    split; [apply Mem.unchanged_on_refl |].
    exists fv.
    split; [exact Hfv |].
    split; [exact Hfin |].
    split; [exact Hcle | lra].
Qed.

Theorem linked_walk_clamp_48_exec :
  forall lp e le m bm fv tr le' m' out,
    JRBLinkCore.jrb_linked_core lp ->
    le ! mario_actions_moving._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mfloat32 m bm 84 = Some (Vsingle fv) ->
    f32_fin fv ->
    exec_stmt function_entry2 (globalenv lp) e le m s_walk_clamp_48 tr le' m' out ->
    out = Out_normal /\
    tr = E0 /\
    Mem.unchanged_on (fun b o => b <> bm \/ o < 84 \/ 88 <= o) m m' /\
    exists fv',
      Mem.load Mfloat32 m' bm 84 = Some (Vsingle fv') /\
      f32_fin fv' /\
      Float32.cmp Cle fv' f32_48 = true /\
      (f32_R fv' <= 48)%R /\
      (f32_R fv' <= 56)%R.
Proof.
  intros lp e le m bm fv tr le' m' out Hcore Hm Hfv Hfin Hexec.
  destruct (linked_core_preserves_swim_and_walk lp Hcore) as (_ & _ & _ & Hce & _).
  exact (op_walk_clamp_48_exec _ _ _ _ _ _ _ _ _ _ Hce Hm Hfv Hfin Hexec).
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Master Export Certificate                                            *)
(* ----------------------------------------------------------------------- *)

Record OpSwimAndWalkCapsCertificate : Prop := {
  oswc_linked_core :
    forall lp,
      JRBLinkCore.jrb_linked_core lp ->
      linkorder mario_actions_submerged.prog lp /\
      linkorder mario_actions_moving.prog lp /\
      cenv_has_submerged (globalenv lp) /\
      cenv_has_moving (globalenv lp) /\
      JRBLinkCore.resolves_lp lp mario_actions_moving._update_walking_speed
        (Internal mario_actions_moving.f_update_walking_speed);
  oswc_check_water_jump_false :
    forall lp m bm py inp n_probe tr m' vres,
      JRBLinkCore.jrb_linked_core lp ->
      Mem.load Mfloat32 m bm 64 = Some (Vsingle py) ->
      Float32.to_int (Float32.add py f32_1_5) = Some n_probe ->
      Mem.load Mint16unsigned m bm 2 = Some (Vint inp) ->
      Int.and inp (Int.repr c_INPUT_A_PRESSED) = Int.zero ->
      eval_funcall function_entry2 (globalenv lp) m
        (Internal mario_actions_submerged.f_check_water_jump)
        [Vptr bm Ptrofs.zero] tr m' vres ->
      tr = E0 /\ m' = m /\ vres = Vint Int.zero;
  oswc_swim_clamps_pinned :
    match fn_body mario_actions_submerged.f_update_swimming_speed with
    | Ssequence _ (Ssequence s_max (Ssequence _ (Ssequence s_lo (Ssequence s_hi (Ssequence s_dec _))))) =>
        s_max = s_swim_set_max /\
        s_lo = s_swim_clamp_lo /\
        s_hi = s_swim_clamp_hi /\
        s_dec = s_swim_decel
    | _ => False
    end;
  oswc_swim_full_bounds :
    forall lp e le m bm fv decel tr le' m' out,
      JRBLinkCore.jrb_linked_core lp ->
      le ! mario_actions_submerged._m = Some (Vptr bm Ptrofs.zero) ->
      le ! mario_actions_submerged._decelThreshold = Some (Vsingle decel) ->
      Mem.load Mfloat32 m bm 84 = Some (Vsingle fv) ->
      f32_fin fv ->
      f32_fin decel ->
      exec_stmt function_entry2 (globalenv lp) e le m s_swim_clamps_and_decel tr le' m' out ->
      out = Out_normal /\
      tr = E0 /\
      Mem.unchanged_on (fun b o => b <> bm \/ o < 84 \/ 88 <= o) m m' /\
      exists fv',
        Mem.load Mfloat32 m' bm 84 = Some (Vsingle fv') /\
        f32_fin fv' /\
        (-(1 / 2) <= f32_R fv' <= 28)%R /\
        (Rabs (f32_R fv') <= 28)%R /\
        (Rabs (f32_R fv') <= 32)%R;
  oswc_walk_clamp_pinned :
    match fn_body mario_actions_moving.f_update_walking_speed with
    | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence s_cl s_tail)))) =>
        s_cl = s_walk_clamp_48 /\
        OpActionClasses.has_assign_matching_s OpActionClasses.is_fwdvel_write_lhs s_tail = false
    | _ => False
    end;
  oswc_walk_clamp_48 :
    forall lp e le m bm fv tr le' m' out,
      JRBLinkCore.jrb_linked_core lp ->
      le ! mario_actions_moving._m = Some (Vptr bm Ptrofs.zero) ->
      Mem.load Mfloat32 m bm 84 = Some (Vsingle fv) ->
      f32_fin fv ->
      exec_stmt function_entry2 (globalenv lp) e le m s_walk_clamp_48 tr le' m' out ->
      out = Out_normal /\
      tr = E0 /\
      Mem.unchanged_on (fun b o => b <> bm \/ o < 84 \/ 88 <= o) m m' /\
      exists fv',
        Mem.load Mfloat32 m' bm 84 = Some (Vsingle fv') /\
        f32_fin fv' /\
        Float32.cmp Cle fv' f32_48 = true /\
        (f32_R fv' <= 48)%R /\
        (f32_R fv' <= 56)%R
}.

Theorem op_swim_and_walk_caps_certified : OpSwimAndWalkCapsCertificate.
Proof.
  exact {|
    oswc_linked_core := linked_core_preserves_swim_and_walk;
    oswc_check_water_jump_false := linked_check_water_jump_0xA_returns_false;
    oswc_swim_clamps_pinned := swim_clamps_pinned;
    oswc_swim_full_bounds := linked_swim_full_clamp_decel_bounds;
    oswc_walk_clamp_pinned := walk_clamp_48_pinned_and_tail_clean;
    oswc_walk_clamp_48 := linked_walk_clamp_48_exec
  |}.
Qed.

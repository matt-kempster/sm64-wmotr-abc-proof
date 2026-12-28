(* ======================================================================= *)
(*  OpClightMarioInputs.v                                                  *)
(*                                                                         *)
(*  Clight discharge of `m->input` A-button & poison/stomped seams (#319): *)
(*                                                                         *)
(*    1. **`update_mario_button_inputs_preserves_noA`** (`ClightBigstep`): *)
(*       Inside `jrb_linked_core lp`, full `eval_funcall` proof of         *)
(*       `mario.f_update_mario_button_inputs` reusing                      *)
(*       `OpLevelLoop.op_A_button_gate_skips_when_A_zero`:                 *)
(*       when `ctrl->buttonPressed & 0x8000 = 0`,                          *)
(*            `ctrl->buttonDown    & 0x8000 = 0`,                          *)
(*            `a_used_0xA_true inp0 = false` (`inp0 & 0x0082 = 0`),        *)
(*       and `Ptrofs.unsigned om + 42 <= Ptrofs.modulus`,                  *)
(*       the post-state `m->input` (`@2`) satisfies                        *)
(*       `a_used_0xA_true inp' = false` (`inp' & 0x0082 = 0`).             *)
(*       (Note: real `sm64.h` constants are `INPUT_A_PRESSED = 0x0002`,    *)
(*        `INPUT_A_DOWN = 0x0080`, OR = `0x0082`, NOT `0x0081`.)           *)
(*                                                                         *)
(*    2. **`all_32_tus_input_writes_exact`** (`vm_compute`):               *)
(*       Scans ALL 32 TUs in `jrb_core_all` and proves the exact 13        *)
(*       functions that directly assign `MarioState._input`:               *)
(*         - `INPUT_IN_POISON_GAS (256)` ONLY in                           *)
(*           `mario.f_update_mario_geometry_inputs`                        *)
(*         - `INPUT_STOMPED (1024)` ONLY in                                *)
(*           `mario.f_update_mario_inputs`                                 *)
(*         - `INPUT_A_PRESSED (2)` ONLY in                                 *)
(*           `mario.f_update_mario_button_inputs`                          *)
(*         - `INPUT_A_DOWN (128)` ONLY in `update_mario_button_inputs`     *)
(*           and the 2 non-`R_noA_JRB` cutscene helpers                    *)
(*           (`jumbo_star_cutscene_falling`,                               *)
(*            `end_peach_cutscene_mario_falling`).                         *)
(*                                                                         *)
(*    3. **`jrb_area1_water_boxes_zero_poison_gas`** (`vm_compute`):       *)
(*       Directly extracts all 3 water boxes from                          *)
(*       `jrb_level_data.v_jrb_seg7_area_1_collision` (IDs `[0; 1; 51]`:   *)
(*       `0 < 50`, `1 < 50`, and `51 mod 10 = 1 <> 0`), plus pins          *)
(*       `surface_collision.f_find_poison_gas_level`'s exact guard         *)
(*       (`gasLevel = -11000`, `val >= 50`, `val % 10 == 0`).              *)
(*                                                                         *)
(*    4. **`update_mario_inputs_stomped_guard_exact`**:                    *)
(*       Pins `mario.f_update_mario_inputs`'s exact guard on               *)
(*       `INPUT_STOMPED (1024)`: `m->marioObj->rawData.asS32[43]`          *)
(*       (`oInteractStatus`, offset `0x134`) masked with `0x13`            *)
(*       (`INT_STATUS_MARIO_STUNNED | KNOCKBACK_DMG | SHOCKWAVE`).         *)
(*       Honest seam note: `behavior_actions` defines Bowser & shock wave  *)
(*       behaviors and `object_helpers.set_mario_interact_true_if_in_range`*)
(*       is unused; discharging `oInteractStatus & 0x13 = 0` at runtime    *)
(*       depends on JRB Area 1 not spawning Bowser/shock-wave objects.     *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List Lia PArith.BinPos.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.

From SM64.Generated Require
  mario mario_actions_stationary mario_actions_moving
  mario_actions_cutscene interaction surface_collision jrb_level_data.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Actions233 Require Import JRBActionClosure.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpLevelLoop OpClight0xAActionSafety OpClight0xAEvalExprSound
  OpClight0xASetterDischarge OpClightSetMarioAction.

Local Open Scope Z_scope.
Local Opaque mario.prog prog_comp_env.

(* ----------------------------------------------------------------------- *)
(* 1. `ClightBigstep` Proof of `mario.f_update_mario_button_inputs`        *)
(* ----------------------------------------------------------------------- *)

Lemma jrb_core_resolves_update_mario_button_inputs :
  forall lp,
    jrb_linked_core lp ->
    resolves_lp lp mario._update_mario_button_inputs
      (Internal mario.f_update_mario_button_inputs).
Proof.
  intros lp Hcore.
  eapply linkorder_resolves_funct; [exact (jrb_core_LO_mario lp Hcore) | vm_compute; reflexivity].
Qed.

Lemma mario_frames_since_offsets_in_linked :
  forall lp,
    jrb_linked_core lp ->
    let ce := genv_cenv (globalenv lp) in
    exists ms_co,
      ce ! mario._MarioState = Some ms_co /\
      co_su ms_co = Struct /\
      field_offset ce mario._input (co_members ms_co) = Errors.OK (2, Full) /\
      field_offset ce mario._framesSinceA (co_members ms_co) = Errors.OK (40, Full) /\
      field_offset ce mario._framesSinceB (co_members ms_co) = Errors.OK (41, Full).
Proof.
  intros lp Hcore ce.
  pose proof (jrb_core_LO_mario lp Hcore) as LO.
  pose proof (jrb_linked_core_has_mario_ctrl lp Hcore) as (ms_co & _ & Hsu & _ & Hco & _ & Hin & _).
  assert (Hce_fa : field_offset_of ce mario._MarioState mario._framesSinceA = Some 40).
  { destruct (check_field_ce_decode mario_ce mario._MarioState mario._framesSinceA 40 None
                ltac:(vm_compute; reflexivity)) as (co & Hco_m & Hcomp & Hfo).
    unfold field_offset_of, ce.
    rewrite (linkorder_genv_cenv_extends lp mario.prog mario._MarioState co LO Hco_m).
    rewrite (linkorder_field_offset_agree_ge lp mario.prog mario._framesSinceA (co_members co) LO Hcomp).
    change (prog_comp_env mario.prog) with mario_ce; rewrite Hfo; reflexivity. }
  assert (Hce_fb : field_offset_of ce mario._MarioState mario._framesSinceB = Some 41).
  { destruct (check_field_ce_decode mario_ce mario._MarioState mario._framesSinceB 41 None
                ltac:(vm_compute; reflexivity)) as (co & Hco_m & Hcomp & Hfo).
    unfold field_offset_of, ce.
    rewrite (linkorder_genv_cenv_extends lp mario.prog mario._MarioState co LO Hco_m).
    rewrite (linkorder_field_offset_agree_ge lp mario.prog mario._framesSinceB (co_members co) LO Hcomp).
    change (prog_comp_env mario.prog) with mario_ce; rewrite Hfo; reflexivity. }
  unfold field_offset_of in Hce_fa, Hce_fb; fold ce in Hco, Hin.
  rewrite Hco in Hce_fa, Hce_fb.
  destruct (field_offset ce mario._framesSinceA (co_members ms_co)) as [[a [|]]|] eqn:Hfa;
    [| discriminate Hce_fa | discriminate Hce_fa].
  destruct (field_offset ce mario._framesSinceB (co_members ms_co)) as [[b [|]]|] eqn:Hfb;
    [| discriminate Hce_fb | discriminate Hce_fb].
  inv Hce_fa; inv Hce_fb.
  exists ms_co; auto.
Qed.

Definition ms_input_noA (bm : block) (om : ptrofs) (m : mem) : Prop :=
  exists inp : int,
    Mem.load Mint16unsigned m bm (Ptrofs.unsigned (Ptrofs.add om (Ptrofs.repr 2))) = Some (Vint inp) /\
    a_used_0xA_true inp = false.

Lemma a_used_0xA_true_iff_and_zero :
  forall inp : int,
    a_used_0xA_true inp = false <->
    Int.and inp (Int.repr TRUE_INPUT_0xA_MASK_Z) = Int.zero.
Proof.
  intro inp; unfold a_used_0xA_true; rewrite Bool.negb_false_iff.
  generalize (Int.eq_spec (Int.and inp (Int.repr TRUE_INPUT_0xA_MASK_Z)) Int.zero).
  destruct (Int.eq (Int.and inp (Int.repr TRUE_INPUT_0xA_MASK_Z)) Int.zero);
    split; intro H0; try reflexivity; try discriminate; try contradiction; exact H.
Qed.

Lemma eval_temp_eq_in :
  forall ge e le m id ty v,
    eval_expr ge e le m (Etempvar id ty) v -> le ! id = Some v.
Proof.
  intros ge e le m id ty v Hev; inv Hev; [assumption | inv H].
Qed.

Lemma eval_ms_field_lval_inv :
  forall ge e le m bm om ms_co fld ofs ty b' o' bf',
    le ! mario._m = Some (Vptr bm om) ->
    (genv_cenv ge) ! mario._MarioState = Some ms_co ->
    co_su ms_co = Struct ->
    field_offset (genv_cenv ge) fld (co_members ms_co) = Errors.OK (ofs, Full) ->
    eval_lvalue ge e le m
      (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
                      (Tstruct mario._MarioState noattr)) fld ty) b' o' bf' ->
    b' = bm /\ o' = Ptrofs.add om (Ptrofs.repr ofs) /\ bf' = Full.
Proof.
  intros ge e le m bm om ms_co fld ofs ty b' o' bf' Hm Hco Hsu Hfo Hlv.
  eapply eval_field_deref_temp_addr; [exact Hm | | exact Hlv].
  unfold field_offset_of; rewrite Hco, Hfo; reflexivity.
Qed.

Lemma store_ms_u8_preserves_input :
  forall bm om m ofs v m',
    (ofs = 40 \/ ofs = 41) ->
    Ptrofs.unsigned om + 42 <= Ptrofs.modulus ->
    Mem.storev Mint8unsigned m (Vptr bm (Ptrofs.add om (Ptrofs.repr ofs))) v = Some m' ->
    ms_input_noA bm om m ->
    ms_input_noA bm om m'.
Proof.
  intros bm om m ofs v m' Hofs Hwrap Hst (inp & Hld & HnoA).
  cbn [Mem.storev] in Hst.
  exists inp; split; [| exact HnoA].
  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst Mint16unsigned bm (Ptrofs.unsigned (Ptrofs.add om (Ptrofs.repr 2)))).
  - exact Hld.
  - right; left.
    assert (Hmax : Ptrofs.max_unsigned = 4294967295) by (vm_compute; reflexivity).
    assert (Hmod : Ptrofs.modulus = 4294967296) by (vm_compute; reflexivity).
    assert (Ho_rng : 0 <= Ptrofs.unsigned om < 4294967296)
      by (pose proof (Ptrofs.unsigned_range om); rewrite Hmod in *; lia).
    rewrite Hmod in Hwrap.
    assert (H2 : Ptrofs.unsigned (Ptrofs.add om (Ptrofs.repr 2)) = Ptrofs.unsigned om + 2).
    { rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr 2) by (rewrite Hmax; lia).
      exact (Ptrofs.unsigned_repr (Ptrofs.unsigned om + 2) ltac:(rewrite Hmax; lia)). }
    assert (Ho : Ptrofs.unsigned (Ptrofs.add om (Ptrofs.repr ofs)) = Ptrofs.unsigned om + ofs).
    { rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr ofs) by (rewrite Hmax; destruct Hofs as [-> | ->]; lia).
      exact (Ptrofs.unsigned_repr (Ptrofs.unsigned om + ofs) ltac:(rewrite Hmax; destruct Hofs as [-> | ->]; lia)). }
    rewrite H2, Ho; cbn [size_chunk]; destruct Hofs as [-> | ->]; lia.
Qed.

Lemma zero_ext_16_or_disjoint_preserves_noA :
  forall inp out_bit,
    Int.and inp (Int.repr TRUE_INPUT_0xA_MASK_Z) = Int.zero ->
    (out_bit = 8192 \/ out_bit = 16384 \/ out_bit = 32768) ->
    Int.and (Int.zero_ext 16 (Int.or inp (Int.repr out_bit))) (Int.repr TRUE_INPUT_0xA_MASK_Z) = Int.zero.
Proof.
  intros inp ob HnoA Hob.
  apply Int.same_bits_eq; intros i Hi.
  rewrite Int.bits_and, Int.bits_zero, Int.bits_zero_ext, Int.testbit_repr by (exact Hi || lia).
  destruct (zlt i 16) as [Hlt | Hge]; [| cbn; reflexivity].
  rewrite Int.bits_or, Int.testbit_repr by (exact Hi || lia).
  assert (Hbit : andb (Int.testbit inp i) (Z.testbit TRUE_INPUT_0xA_MASK_Z i) = false).
  { pose proof (f_equal (fun x => Int.testbit x i) HnoA) as Hb; cbn in Hb.
    rewrite Int.bits_and, Int.bits_zero, Int.testbit_repr in Hb by exact Hi; exact Hb. }
  assert (Hdisj : andb (Z.testbit ob i) (Z.testbit TRUE_INPUT_0xA_MASK_Z i) = false).
  { destruct Hob as [-> | [-> | ->]];
      [ assert (Hz : Int.and (Int.repr 8192) (Int.repr TRUE_INPUT_0xA_MASK_Z) = Int.zero) by (vm_compute; reflexivity)
      | assert (Hz : Int.and (Int.repr 16384) (Int.repr TRUE_INPUT_0xA_MASK_Z) = Int.zero) by (vm_compute; reflexivity)
      | assert (Hz : Int.and (Int.repr 32768) (Int.repr TRUE_INPUT_0xA_MASK_Z) = Int.zero) by (vm_compute; reflexivity) ];
      pose proof (f_equal (fun x => Int.testbit x i) Hz) as Hb; cbn in Hb;
      rewrite Int.bits_and, Int.bits_zero, !Int.testbit_repr in Hb by exact Hi; exact Hb. }
  rewrite Bool.andb_orb_distrib_l, Hbit, Hdisj; reflexivity.
Qed.

(** Operational helper: any `if (ctrl->fld & mask) m->input |= out_bit` block
    with `out_bit ∈ {8192, 16384, 32768}` preserves `ms_input_noA` AND
    `le ! mario._m = Some (Vptr bm om)` regardless of whether the branch is
    taken or skipped! *)
Lemma op_non_A_input_gate_preserves_noA :
  forall ge e le m bm om ms_co t1 t2 t3 cf mask out_bit tr le' m' out,
    (genv_cenv ge) ! mario._MarioState = Some ms_co ->
    co_su ms_co = Struct ->
    field_offset (genv_cenv ge) mario._input (co_members ms_co) = Errors.OK (2, Full) ->
    le ! mario._m = Some (Vptr bm om) ->
    t1 <> mario._m -> t2 <> mario._m -> t3 <> mario._m ->
    (out_bit = 8192 \/ out_bit = 16384 \/ out_bit = 32768) ->
    ms_input_noA bm om m ->
    exec_stmt function_entry2 ge e le m
      (Ssequence
        (Sset t1
          (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
                    (Tstruct mario._MarioState noattr)) mario._controller
            (tptr (Tstruct mario._Controller noattr))))
        (Ssequence
          (Sset t2
            (Efield (Ederef (Etempvar t1 (tptr (Tstruct mario._Controller noattr)))
                      (Tstruct mario._Controller noattr)) cf tushort))
          (Sifthenelse (Ebinop Oand (Etempvar t2 tushort)
                         (Econst_int (Int.repr mask) tint) tint)
            (Ssequence
              (Sset t3
                (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
                          (Tstruct mario._MarioState noattr)) mario._input tushort))
              (Sassign
                (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
                          (Tstruct mario._MarioState noattr)) mario._input tushort)
                (Ebinop Oor (Etempvar t3 tushort)
                  (Econst_int (Int.repr out_bit) tint) tint)))
            Sskip)))
      tr le' m' out ->
    out = Out_normal /\ le' ! mario._m = Some (Vptr bm om) /\ ms_input_noA bm om m'.
Proof.
  intros ge e le m bm om ms_co t1 t2 t3 cf mask ob tr le' m' out
         Hco Hsu Hin Hm Hne1 Hne2 Hne3 Hob HnoA Hexec.
  inv Hexec; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end; congruence].
  match goal with H1 : exec_stmt _ _ _ _ _ (Sset t1 _) _ _ _ _ |- _ =>
    apply exec_Sset_other_inv in H1; [| exact Hne1];
    destruct H1 as [v1 [_ [-> [-> [_ [-> _]]]]]] end.
  match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Sset t2 _) _) _ _ _ _ |- _ =>
    inv Hq; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end; congruence] end.
  match goal with H2 : exec_stmt _ _ _ _ _ (Sset t2 _) _ _ _ _ |- _ =>
    apply exec_Sset_other_inv in H2; [| exact Hne2];
    destruct H2 as [v2 [_ [-> [-> [_ [-> _]]]]]] end.
  assert (Hm2 : (PTree.set t2 v2 (PTree.set t1 v1 le)) ! mario._m = Some (Vptr bm om))
    by (rewrite !PTree.gso by congruence; exact Hm).
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
  destruct b.
  - match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset t3 _) _) _ _ _ _ |- _ =>
      inv Hs; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end; congruence] end.
    match goal with H3 : exec_stmt _ _ _ _ _ (Sset t3 _) _ _ _ _ |- _ => inv H3 end.
    destruct HnoA as (inp0 & Hld0 & Hna0).
    apply a_used_0xA_true_iff_and_zero in Hna0.
    match goal with Hev3 : eval_expr _ _ _ _ (Efield _ mario._input _) _ |- _ => inv Hev3 end.
    match goal with Hlv3 : eval_lvalue _ _ _ _ (Efield _ mario._input _) _ _ _ |- _ =>
      destruct (eval_ms_field_lval_inv _ _ _ _ _ _ _ _ _ _ _ _ _ Hm2 Hco Hsu Hin Hlv3) as (-> & -> & ->) end.
    match goal with Hd3 : deref_loc _ _ _ _ _ _ |- _ =>
      inv Hd3; [| match goal with H : access_mode _ = By_reference |- _ => cbn [typeof access_mode] in H; discriminate end
                | match goal with H : access_mode _ = By_copy |- _ => cbn [typeof access_mode] in H; discriminate end] end.
    match goal with Ham : access_mode _ = By_value _ |- _ => cbn [typeof access_mode] in Ham; inv Ham end.
    cbn [Mem.loadv] in *; rewrite Hld0 in *; match goal with Hs : Some _ = Some _ |- _ => inv Hs end.
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end.
    assert (Hm3 : (PTree.set t3 (Vint inp0) (PTree.set t2 v2 (PTree.set t1 v1 le))) ! mario._m = Some (Vptr bm om))
      by (rewrite PTree.gso by congruence; exact Hm2).
    match goal with Hlv4 : eval_lvalue _ _ _ _ (Efield _ mario._input _) _ _ _ |- _ =>
      destruct (eval_ms_field_lval_inv _ _ _ _ _ _ _ _ _ _ _ _ _ Hm3 Hco Hsu Hin Hlv4) as (-> & -> & ->) end.
    match goal with Hev_r : eval_expr _ _ _ _ (Ebinop Oor _ _ _) _ |- _ =>
      inv Hev_r; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end] end.
    match goal with Ht3v : eval_expr _ _ _ _ (Etempvar t3 _) _ |- _ =>
      apply eval_temp_eq_in in Ht3v; rewrite PTree.gss in Ht3v; inv Ht3v end.
    match goal with Hcv : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
      inv Hcv; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end] end.
    match goal with Hor : sem_binary_operation _ Oor _ _ _ _ _ = Some _ |- _ =>
      unfold sem_binary_operation, sem_or, sem_binarith, sem_cast, classify_binarith, classify_cast in Hor;
      cbn [typeof Archi.ptr64 cast_int_int] in Hor; inv Hor end.
    match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ =>
      unfold sem_cast, classify_cast in Hsc; cbn [typeof Archi.ptr64 cast_int_int] in Hsc; inv Hsc end.
    match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Hal end.
    match goal with Ham : access_mode _ = By_value _ |- _ => cbn [typeof access_mode] in Ham; inv Ham end.
    match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
      cbn [Mem.storev] in Hst;
      refine (conj eq_refl (conj Hm3 _));
      exists (Int.zero_ext 16 (Int.or inp0 (Int.repr ob))); split;
      [ cbn [Mem.loadv];
        pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hls;
        cbn [Val.load_result] in Hls; rewrite Int.zero_ext_idem in Hls by lia; exact Hls
      | apply a_used_0xA_true_iff_and_zero;
        exact (zero_ext_16_or_disjoint_preserves_noA inp0 ob Hna0 Hob) ] end.
  - match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    exact (conj eq_refl (conj Hm2 HnoA)).
Qed.

(** Operational helper: `framesSinceA` / `framesSinceB` update block only
    writes offset `40` or `41` (`tuchar`), preserving `ms_input_noA` (`@2`). *)
Lemma op_frames_since_preserves_noA :
  forall ge e le m bm om ms_co fld ofs mask t1 t2 t3 tr le' m' out,
    (genv_cenv ge) ! mario._MarioState = Some ms_co ->
    co_su ms_co = Struct ->
    (fld = mario._framesSinceA /\ ofs = 40 \/ fld = mario._framesSinceB /\ ofs = 41) ->
    field_offset (genv_cenv ge) fld (co_members ms_co) = Errors.OK (ofs, Full) ->
    le ! mario._m = Some (Vptr bm om) ->
    Ptrofs.unsigned om + 42 <= Ptrofs.modulus ->
    t1 <> mario._m -> t2 <> mario._m -> t3 <> mario._m ->
    ms_input_noA bm om m ->
    exec_stmt function_entry2 ge e le m
      (Ssequence
        (Sset t1
          (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
                    (Tstruct mario._MarioState noattr)) mario._input tushort))
        (Sifthenelse (Ebinop Oand (Etempvar t1 tushort) (Econst_int (Int.repr mask) tint) tint)
          (Sassign
            (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
                      (Tstruct mario._MarioState noattr)) fld tuchar)
            (Econst_int Int.zero tint))
          (Ssequence
            (Sset t2
              (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
                        (Tstruct mario._MarioState noattr)) fld tuchar))
            (Sifthenelse (Ebinop Olt (Etempvar t2 tuchar) (Econst_int (Int.repr 255) tint) tint)
              (Ssequence
                (Sset t3
                  (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
                            (Tstruct mario._MarioState noattr)) fld tuchar))
                (Sassign
                  (Efield (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
                            (Tstruct mario._MarioState noattr)) fld tuchar)
                  (Ebinop Oadd (Etempvar t3 tuchar) (Econst_int Int.one tint) tint)))
              Sskip))))
      tr le' m' out ->
    out = Out_normal /\ ms_input_noA bm om m'.
Proof.
  intros ge e le m bm om ms_co fld ofs mask t1 t2 t3 tr le' m' out
         Hco Hsu Hfo_spec Hfo Hm Hwrap Hne1 Hne2 Hne3 HnoA Hexec.
  assert (Hofs : ofs = 40 \/ ofs = 41) by (destruct Hfo_spec as [[_ ->]|[_ ->]]; auto).
  inv Hexec; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end; congruence].
  match goal with H1 : exec_stmt _ _ _ _ _ (Sset t1 _) _ _ _ _ |- _ =>
    apply exec_Sset_other_inv in H1; [| exact Hne1];
    destruct H1 as [v1 [_ [-> [-> [_ [-> _]]]]]] end.
  assert (Hm1 : (PTree.set t1 v1 le) ! mario._m = Some (Vptr bm om))
    by (rewrite PTree.gso by congruence; exact Hm).
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
  destruct b.
  - match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end.
    match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ fld _) _ _ _ |- _ =>
      destruct (eval_ms_field_lval_inv _ _ _ _ _ _ _ _ _ _ _ _ _ Hm1 Hco Hsu Hfo Hlv) as (-> & -> & ->) end.
    match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      inv Hal; [| match goal with H : access_mode _ = By_copy |- _ => cbn [typeof access_mode] in H; discriminate end] end.
    match goal with Ham : access_mode _ = By_value _ |- _ => cbn [typeof access_mode] in Ham; inv Ham end.
    match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
      exact (conj eq_refl (store_ms_u8_preserves_input bm om m ofs _ _ Hofs Hwrap Hst HnoA)) end.
  - match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Sset t2 _) _) _ _ _ _ |- _ =>
      inv Hq; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end; congruence] end.
    match goal with H2 : exec_stmt _ _ _ _ _ (Sset t2 _) _ _ _ _ |- _ =>
      apply exec_Sset_other_inv in H2; [| exact Hne2];
      destruct H2 as [v2 [_ [-> [-> [_ [-> _]]]]]] end.
    assert (Hm2 : (PTree.set t2 v2 (PTree.set t1 v1 le)) ! mario._m = Some (Vptr bm om))
      by (rewrite !PTree.gso by congruence; exact Hm).
    match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif2 end.
    destruct b.
    + match goal with Hq3 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
        inv Hq3; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end; congruence] end.
      match goal with H3 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H3 end.
      match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
        clear -Hco Hsu Hfo Hm2 Hofs Hwrap HnoA Hne3 Ha; inv Ha end.
      match goal with Hlv : eval_lvalue _ _ ?ltemp _ (Efield _ fld _) _ _ _ |- _ =>
        assert (Hm3 : ltemp ! mario._m = Some (Vptr bm om)) by (rewrite PTree.gso by congruence; exact Hm2);
        destruct (eval_ms_field_lval_inv _ _ _ _ _ _ _ _ _ _ _ _ _ Hm3 Hco Hsu Hfo Hlv) as (-> & -> & ->) end.
      match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
        inv Hal; [| match goal with H : access_mode _ = By_copy |- _ => cbn [typeof access_mode] in H; discriminate end] end.
      match goal with Ham : access_mode _ = By_value _ |- _ => cbn [typeof access_mode] in Ham; inv Ham end.
      match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
        exact (conj eq_refl (store_ms_u8_preserves_input _ _ _ _ _ _ Hofs Hwrap Hst HnoA)) end.
    + match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
      exact (conj eq_refl HnoA).
Qed.

Fixpoint stmt_only_normal (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ | Sassign _ _ => true
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 => stmt_only_normal s1 && stmt_only_normal s2
  | _ => false
  end.

Lemma exec_stmt_only_normal :
  forall ge e le m s t le' m' o,
    exec_stmt function_entry2 ge e le m s t le' m' o ->
    stmt_only_normal s = true ->
    o = Out_normal.
Proof.
  intros ge e le m s t le' m' o Hexec; induction Hexec; cbn [stmt_only_normal];
    intro Hn; try reflexivity; try discriminate;
    apply Bool.andb_true_iff in Hn as [H1 H2].
  - exact (IHHexec2 H2).
  - exfalso; exact (H (IHHexec H1)).
  - destruct b; [exact (IHHexec H1) | exact (IHHexec H2)].
Qed.

(** **MAIN THEOREM 1 (`update_mario_button_inputs_preserves_noA`)**:
    Full `ClightBigstep.eval_funcall` proof of
    `mario.f_update_mario_button_inputs` inside `jrb_linked_core lp`! *)
Theorem update_mario_button_inputs_preserves_noA :
  forall lp bm om bc oc bp bd m t m' vres,
    jrb_linked_core lp ->
    Int.and bp (Int.repr TRUE_A_BUTTON_Z) = Int.zero ->
    Int.and bd (Int.repr TRUE_A_BUTTON_Z) = Int.zero ->
    Mem.load Mptr m bm (Ptrofs.unsigned (Ptrofs.add om (Ptrofs.repr 156))) = Some (Vptr bc oc) ->
    Mem.load Mint16unsigned m bc (Ptrofs.unsigned (Ptrofs.add oc (Ptrofs.repr 18))) = Some (Vint bp) ->
    Mem.load Mint16unsigned m bc (Ptrofs.unsigned (Ptrofs.add oc (Ptrofs.repr 16))) = Some (Vint bd) ->
    Ptrofs.unsigned om + 42 <= Ptrofs.modulus ->
    ms_input_noA bm om m ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal mario.f_update_mario_button_inputs) [Vptr bm om] t m' vres ->
    ms_input_noA bm om m'.
Proof.
  intros lp bm om bc oc bp bd m t m' vres
         Hcore Hbp0 Hbd0 Hctrl Hbp Hbd Hwrap HnoA Hcall.
  pose proof (jrb_linked_core_has_mario_ctrl lp Hcore) as Hce.
  destruct (mario_frames_since_offsets_in_linked lp Hcore) as (ms_co & Hco & Hsu & Hin & Hfa & Hfb).
  inv Hcall.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  assert (Hvars : fn_vars mario.f_update_mario_button_inputs = []) by (vm_compute; reflexivity).
  rewrite Hvars in *; match goal with Hal : alloc_variables _ _ _ [] _ _ |- _ => inv Hal end.
  assert (Hfree : m2 = m')
    by (cbn [blocks_of_env] in *; match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf; reflexivity end).
  subst m'.
  assert (Hm0 : le1 ! mario._m = Some (Vptr bm om))
    by (match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
          cbn [fn_params mario.f_update_mario_button_inputs] in Hb; inv Hb; rewrite PTree.gss; reflexivity end).
  (* Decompose the 5 top-level statements of `f_update_mario_button_inputs` *)
  cbn [fn_body mario.f_update_mario_button_inputs] in *.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv H end;
    [| exfalso; match goal with H1 : exec_stmt _ _ _ _ _ _ _ _ _ ?o, Ho : ?o <> Out_normal |- _ =>
         exact (Ho (exec_stmt_only_normal _ _ _ _ _ _ _ _ _ H1 ltac:(vm_compute; reflexivity))) end].
  match goal with H1 : exec_stmt _ _ _ _ _ _ _ _ _ Out_normal |- _ => rename H1 into Hstep1 end.
  eapply op_A_button_gate_skips_when_A_zero in Hstep1;
    [ destruct Hstep1 as (_ & _ & -> & Hm1)
    | exact Hce | exact Hm0 | vm_compute; discriminate | vm_compute; discriminate
    | exact Hbp0 | exact (or_introl (conj eq_refl Hbp)) | exact Hctrl ].
  (* Step 2: `if (m->controller->buttonDown & 0x8000) m->input |= 128` -> SKIP! *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv H end;
    [| exfalso; match goal with H2 : exec_stmt _ _ _ _ _ _ _ _ _ ?o, Ho : ?o <> Out_normal |- _ =>
         exact (Ho (exec_stmt_only_normal _ _ _ _ _ _ _ _ _ H2 ltac:(vm_compute; reflexivity))) end].
  match goal with H2 : exec_stmt _ _ _ _ _ _ _ _ _ Out_normal |- _ => rename H2 into Hstep2 end.
  eapply op_A_button_gate_skips_when_A_zero in Hstep2;
    [ destruct Hstep2 as (_ & _ & -> & Hm2)
    | exact Hce | exact Hm1 | vm_compute; discriminate | vm_compute; discriminate
    | exact Hbd0 | exact (or_intror (conj eq_refl Hbd)) | exact Hctrl ].
  (* Step 3: `if (m->squishTimer == 0) { ... 8192 ... 16384 ... 32768 ... }` *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv H end;
    [| exfalso; match goal with H3 : exec_stmt _ _ _ _ _ _ _ _ _ ?o, Ho : ?o <> Out_normal |- _ =>
         exact (Ho (exec_stmt_only_normal _ _ _ _ _ _ _ _ _ H3 ltac:(vm_compute; reflexivity))) end].
  match goal with H3 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sifthenelse _ _ _)) _ _ _ Out_normal |- _ => rename H3 into Hstep3 end.
  inv Hstep3; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset ?tsq _) _ _ _ Out_normal |- _ =>
    apply exec_Sset_other_inv in Hs; [| vm_compute; discriminate];
    destruct Hs as [v_sq [_ [-> [-> [_ [-> _]]]]]];
    assert (Hm3a : (PTree.set tsq v_sq _) ! mario._m = Some (Vptr bm om))
      by (rewrite PTree.gso by (vm_compute; discriminate); exact Hm2) end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ Out_normal |- _ => inv Hif end.
  destruct b.
  - match goal with Hs3 : exec_stmt _ _ _ _ _ (Ssequence _ (Ssequence _ _)) _ _ _ _ |- _ =>
      inv Hs3; [| exfalso; match goal with Ha : exec_stmt _ _ _ _ _ _ _ _ _ ?o, Ho : ?o <> Out_normal |- _ =>
                     exact (Ho (exec_stmt_only_normal _ _ _ _ _ _ _ _ _ Ha ltac:(vm_compute; reflexivity))) end] end.
    match goal with Ha : exec_stmt _ _ _ _ _ _ _ _ _ Out_normal |- _ =>
      eapply op_non_A_input_gate_preserves_noA in Ha;
        [ destruct Ha as (_ & Hm3b & HnoA3b)
        | exact Hco | exact Hsu | exact Hin | exact Hm3a
        | vm_compute; discriminate | vm_compute; discriminate | vm_compute; discriminate
        | exact (or_introl eq_refl) | exact HnoA ] end.
    match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
      inv Hq; [| exfalso; match goal with Hb : exec_stmt _ _ _ _ _ _ _ _ _ ?o, Ho : ?o <> Out_normal |- _ =>
                     exact (Ho (exec_stmt_only_normal _ _ _ _ _ _ _ _ _ Hb ltac:(vm_compute; reflexivity))) end] end.
    match goal with Hb : exec_stmt _ _ _ _ _ _ _ _ _ Out_normal |- _ =>
      eapply op_non_A_input_gate_preserves_noA in Hb;
        [ destruct Hb as (_ & Hm3c & HnoA3c)
        | exact Hco | exact Hsu | exact Hin | exact Hm3b
        | vm_compute; discriminate | vm_compute; discriminate | vm_compute; discriminate
        | exact (or_intror (or_introl eq_refl)) | exact HnoA3b ] end.
    match goal with Hc : exec_stmt _ _ _ _ _ _ _ _ _ Out_normal |- _ =>
      eapply op_non_A_input_gate_preserves_noA in Hc;
        [ destruct Hc as (_ & Hm3 & HnoA3)
        | exact Hco | exact Hsu | exact Hin | exact Hm3c
        | vm_compute; discriminate | vm_compute; discriminate | vm_compute; discriminate
        | exact (or_intror (or_intror eq_refl)) | exact HnoA3c ] end.
    match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
      inv H; [| exfalso; match goal with H4 : exec_stmt _ _ _ _ _ _ _ _ _ ?o, Ho : ?o <> Out_normal |- _ =>
                   exact (Ho (exec_stmt_only_normal _ _ _ _ _ _ _ _ _ H4 ltac:(vm_compute; reflexivity))) end] end.
    match goal with H4 : exec_stmt _ _ _ _ _ _ _ _ _ Out_normal |- _ =>
      assert (Hm4 : _ ! mario._m = Some (Vptr bm om))
        by (eapply exec_stmt_preserves_temp_gen; [exact H4 | vm_compute; reflexivity | exact Hm3]);
      eapply op_frames_since_preserves_noA in H4;
        [ destruct H4 as [_ HnoA4]
        | exact Hco | exact Hsu | exact (or_introl (conj eq_refl eq_refl))
        | exact Hfa | exact Hm3 | exact Hwrap
        | vm_compute; discriminate | vm_compute; discriminate | vm_compute; discriminate
        | exact HnoA3 ] end.
    match goal with H5 : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      eapply op_frames_since_preserves_noA in H5;
        [ exact (proj2 H5)
        | exact Hco | exact Hsu | exact (or_intror (conj eq_refl eq_refl))
        | exact Hfb | exact Hm4 | exact Hwrap
        | vm_compute; discriminate | vm_compute; discriminate | vm_compute; discriminate
        | exact HnoA4 ] end.
  - match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    match goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
      inv H; [| exfalso; match goal with H4 : exec_stmt _ _ _ _ _ _ _ _ _ ?o, Ho : ?o <> Out_normal |- _ =>
                   exact (Ho (exec_stmt_only_normal _ _ _ _ _ _ _ _ _ H4 ltac:(vm_compute; reflexivity))) end] end.
    match goal with H4 : exec_stmt _ _ _ _ _ _ _ _ _ Out_normal |- _ =>
      assert (Hm4 : _ ! mario._m = Some (Vptr bm om))
        by (eapply exec_stmt_preserves_temp_gen; [exact H4 | vm_compute; reflexivity | exact Hm3a]);
      eapply op_frames_since_preserves_noA in H4;
        [ destruct H4 as [_ HnoA4]
        | exact Hco | exact Hsu | exact (or_introl (conj eq_refl eq_refl))
        | exact Hfa | exact Hm3a | exact Hwrap
        | vm_compute; discriminate | vm_compute; discriminate | vm_compute; discriminate
        | exact HnoA ] end.
    match goal with H5 : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      eapply op_frames_since_preserves_noA in H5;
        [ exact (proj2 H5)
        | exact Hco | exact Hsu | exact (or_intror (conj eq_refl eq_refl))
        | exact Hfb | exact Hm4 | exact Hwrap
        | vm_compute; discriminate | vm_compute; discriminate | vm_compute; discriminate
        | exact HnoA4 ] end.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. 32-TU AST Audit of ALL Direct Writes to `MarioState._input`          *)
(* ----------------------------------------------------------------------- *)

Definition is_ms_input_lval (e : expr) : bool :=
  match e with
  | Efield (Ederef _ (Tstruct s _)) f _ => Pos.eqb s mario._MarioState && Pos.eqb f mario._input
  | _ => false
  end.

Fixpoint stmt_collect_input_writes (s : statement) : list (option Z) :=
  match s with
  | Sassign lhs rhs =>
      if is_ms_input_lval lhs then
        match rhs with
        | Econst_int n _ => [Some (Int.unsigned n)]
        | Ebinop Oor _ (Econst_int n _) _ => [Some (Int.unsigned n)]
        | Ebinop Oand _ _ _ => [None] (* bitwise clear `&= ~...` *)
        | _ => [Some (-1)]
        end
      else []
  | Ssequence s1 s2 => stmt_collect_input_writes s1 ++ stmt_collect_input_writes s2
  | Sifthenelse _ s1 s2 => stmt_collect_input_writes s1 ++ stmt_collect_input_writes s2
  | Sloop s1 s2 => stmt_collect_input_writes s1 ++ stmt_collect_input_writes s2
  | Sswitch _ ls => ls_collect_input_writes ls
  | Slabel _ s1 => stmt_collect_input_writes s1
  | _ => []
  end
with ls_collect_input_writes (ls : labeled_statements) : list (option Z) :=
  match ls with
  | LSnil => []
  | LScons _ s rest => stmt_collect_input_writes s ++ ls_collect_input_writes rest
  end.

Definition tu_input_writers (p : Clight.program) : list (ident * list (option Z)) :=
  flat_map (fun ig =>
    match ig with
    | (id, Gfun (Internal f)) =>
        match stmt_collect_input_writes (fn_body f) with
        | [] => []
        | ws => [(id, ws)]
        end
    | _ => []
    end) (prog_defs p).

Definition jrb_core_32_input_writers : list (ident * list (option Z)) :=
  flat_map tu_input_writers (mario.prog :: jrb_core_rest).

Theorem all_32_tus_input_writes_exact :
  jrb_core_32_input_writers =
    [ (mario._update_mario_button_inputs,          [Some 2; Some 128; Some 8192; Some 16384; Some 32768]);
      (mario._update_mario_joystick_inputs,        [Some 1]);
      (mario._update_mario_geometry_inputs,        [Some 8; Some 64; Some 4; Some 512; Some 256]);
      (mario._update_mario_inputs,                 [Some 0; Some 16; Some 32; Some 1024]);
      (mario_actions_stationary._act_backflip_land_stop,   [None]);
      (mario_actions_stationary._act_lava_boost_land,      [None]);
      (mario_actions_stationary._act_long_jump_land_stop,  [None]);
      (mario_actions_moving._act_long_jump_land,           [None]);
      (mario_actions_moving._act_triple_jump_land,         [None]);
      (mario_actions_moving._act_backflip_land,            [None]);
      (mario_actions_cutscene._jumbo_star_cutscene_falling,       [Some 128]);
      (mario_actions_cutscene._end_peach_cutscene_mario_falling,  [Some 128]);
      (interaction._interact_grabbable,            [Some 2048]) ].
Proof. vm_compute; reflexivity. Qed.

Theorem input_writers_bit_exclusivity :
  forall id ws,
    In (id, ws) jrb_core_32_input_writers ->
    (In (Some TRUE_INPUT_IN_POISON_GAS) ws -> id = mario._update_mario_geometry_inputs) /\
    (In (Some TRUE_INPUT_STOMPED) ws -> id = mario._update_mario_inputs) /\
    (In (Some TRUE_INPUT_A_PRESSED_Z) ws -> id = mario._update_mario_button_inputs) /\
    (In (Some TRUE_INPUT_A_DOWN_Z) ws ->
       id = mario._update_mario_button_inputs \/
       id = mario_actions_cutscene._jumbo_star_cutscene_falling \/
       id = mario_actions_cutscene._end_peach_cutscene_mario_falling).
Proof.
  intros id ws Hin; rewrite all_32_tus_input_writes_exact in Hin.
  simpl in Hin.
  repeat (destruct Hin as [H | Hin];
    [ inv H; repeat split; intros Hx; simpl in Hx;
      repeat (destruct Hx as [Hx | Hx]; [try discriminate Hx; auto |]); contradiction
    | ]).
  contradiction.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. JRB Area 1 Water Boxes & `find_poison_gas_level` Guard               *)
(* ----------------------------------------------------------------------- *)

Definition extract_init_i16 (d : init_data) : option Z :=
  match d with Init_int16 n => Some (Int.signed n) | _ => None end.

Definition jrb_area1_water_box_section : list Z :=
  let raw := gvar_init jrb_level_data.v_jrb_seg7_area_1_collision in
  flat_map (fun d => match extract_init_i16 d with Some z => [z] | None => [] end)
           (skipn (List.length raw - 21) raw).

Definition jrb_area1_water_box_ids : list Z :=
  match jrb_area1_water_box_section with
  | 68 :: 3 :: id0 :: _ :: _ :: _ :: _ :: _
      :: id1 :: _ :: _ :: _ :: _ :: _
      :: id2 :: _ :: _ :: _ :: _ :: _
      :: 66 :: nil => [id0; id1; id2]
  | _ => []
  end.

Definition is_poison_gas_box_id (v : Z) : bool :=
  (50 <=? v) && (Z.rem v 10 =? 0).

(** Exact verification directly on `jrb_level_data.v_jrb_seg7_area_1_collision`:
    all 3 water boxes have IDs `[0; 1; 51]`, and NONE satisfies
    `val >= 50 && val % 10 == 0` (`51` is mist, `51 % 10 = 1 <> 0`). *)
Theorem jrb_area1_water_boxes_zero_poison_gas :
  jrb_area1_water_box_ids = [0; 1; 51] /\
  forallb (fun v => negb (is_poison_gas_box_id v)) jrb_area1_water_box_ids = true /\
  (forall v, In v jrb_area1_water_box_ids -> v < 50 \/ Z.rem v 10 <> 0).
Proof.
  assert (Hids : jrb_area1_water_box_ids = [0; 1; 51]) by (vm_compute; reflexivity).
  split; [exact Hids | split; [vm_compute; reflexivity |]].
  rewrite Hids; intros v [Hv | [Hv | [Hv | []]]]; subst v; [left; lia | left; lia | right; vm_compute; discriminate].
Qed.

(** Pin the exact `find_poison_gas_level` AST guards in `surface_collision.v`:
    default `-11000` (`FLOOR_LOWER_LIMIT`), `val >= 50`, `val % 10 == 0`. *)
Fixpoint stmt_has_gas_guards (s : statement) : bool * bool * bool :=
  match s with
  | Sset _ (Ecast (Eunop Oneg (Econst_int n _) _) _) => (Z.eqb (Int.unsigned n) 11000, false, false)
  | Sifthenelse (Ebinop Oge _ (Econst_int n _) _) s1 s2 =>
      let '(a1, b1, c1) := stmt_has_gas_guards s1 in
      let '(a2, b2, c2) := stmt_has_gas_guards s2 in
      (a1 || a2, Z.eqb (Int.unsigned n) 50 || b1 || b2, c1 || c2)
  | Sset _ (Ecast (Ebinop Oeq (Ebinop Omod _ (Econst_int n _) _) (Econst_int z _) _) _) =>
      (false, false, Z.eqb (Int.unsigned n) 10 && Z.eqb (Int.unsigned z) 0)
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      let '(a1, b1, c1) := stmt_has_gas_guards s1 in
      let '(a2, b2, c2) := stmt_has_gas_guards s2 in
      (a1 || a2, b1 || b2, c1 || c2)
  | Slabel _ s1 => stmt_has_gas_guards s1
  | _ => (false, false, false)
  end.

Theorem find_poison_gas_level_guards_exact :
  stmt_has_gas_guards (fn_body surface_collision.f_find_poison_gas_level) = (true, true, true).
Proof. vm_compute; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Exact `INPUT_STOMPED` Guard in `mario.f_update_mario_inputs`         *)
(* ----------------------------------------------------------------------- *)

Fixpoint find_stomped_guard (s : statement) : option (Z * Z) :=
  match s with
  | Sifthenelse
      (Ebinop Oand _
        (Ebinop Oor
          (Ebinop Oor (Ebinop Oshl (Econst_int a1 _) (Econst_int s1 _) _)
                      (Ebinop Oshl (Econst_int a2 _) (Econst_int s2 _) _) _)
          (Ebinop Oshl (Econst_int a3 _) (Econst_int s3 _) _) _) _)
      (Ssequence _ (Sassign lhs (Ebinop Oor _ (Econst_int n _) _)))
      Sskip =>
      if is_ms_input_lval lhs then
        let m := Z.lor (Z.lor (Z.shiftl (Int.unsigned a1) (Int.unsigned s1))
                              (Z.shiftl (Int.unsigned a2) (Int.unsigned s2)))
                       (Z.shiftl (Int.unsigned a3) (Int.unsigned s3)) in
        Some (m, Int.unsigned n)
      else None
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      match find_stomped_guard s1 with Some r => Some r | None => find_stomped_guard s2 end
  | Slabel _ s1 => find_stomped_guard s1
  | _ => None
  end.

(** Exact pin: `INPUT_STOMPED (1024)` is guarded strictly by
    `m->marioObj->oInteractStatus & 0x13` (`(1<<0) | (1<<1) | (1<<4) = 19`). *)
Theorem update_mario_inputs_stomped_guard_exact :
  find_stomped_guard (fn_body mario.f_update_mario_inputs) =
    Some (19, TRUE_INPUT_STOMPED).
Proof. vm_compute; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Master Certificate                                                   *)
(* ----------------------------------------------------------------------- *)

Record OpClightMarioInputsCertificate : Prop := {
  omi_button_inputs_noA :
    forall lp bm om bc oc bp bd m t m' vres,
      jrb_linked_core lp ->
      Int.and bp (Int.repr TRUE_A_BUTTON_Z) = Int.zero ->
      Int.and bd (Int.repr TRUE_A_BUTTON_Z) = Int.zero ->
      Mem.load Mptr m bm (Ptrofs.unsigned (Ptrofs.add om (Ptrofs.repr 156))) = Some (Vptr bc oc) ->
      Mem.load Mint16unsigned m bc (Ptrofs.unsigned (Ptrofs.add oc (Ptrofs.repr 18))) = Some (Vint bp) ->
      Mem.load Mint16unsigned m bc (Ptrofs.unsigned (Ptrofs.add oc (Ptrofs.repr 16))) = Some (Vint bd) ->
      Ptrofs.unsigned om + 42 <= Ptrofs.modulus ->
      ms_input_noA bm om m ->
      eval_funcall function_entry2 (globalenv lp) m
        (Internal mario.f_update_mario_button_inputs) [Vptr bm om] t m' vres ->
      ms_input_noA bm om m';
  omi_button_inputs_plus_no_hazard :
    forall inp,
      a_used_0xA_true inp = false ->
      jrb_no_poison_or_stomped inp ->
      Int.and inp (Int.repr jrb_0xA_zero_input_mask) = Int.zero;
  omi_32_tus_input_exclusivity :
    forall id ws,
      In (id, ws) jrb_core_32_input_writers ->
      (In (Some TRUE_INPUT_IN_POISON_GAS) ws -> id = mario._update_mario_geometry_inputs) /\
      (In (Some TRUE_INPUT_STOMPED) ws -> id = mario._update_mario_inputs) /\
      (In (Some TRUE_INPUT_A_PRESSED_Z) ws -> id = mario._update_mario_button_inputs) /\
      (In (Some TRUE_INPUT_A_DOWN_Z) ws ->
         id = mario._update_mario_button_inputs \/
         id = mario_actions_cutscene._jumbo_star_cutscene_falling \/
         id = mario_actions_cutscene._end_peach_cutscene_mario_falling);
  omi_jrb_water_boxes_no_gas :
    jrb_area1_water_box_ids = [0; 1; 51] /\
    forallb (fun v => negb (is_poison_gas_box_id v)) jrb_area1_water_box_ids = true /\
    (forall v, In v jrb_area1_water_box_ids -> v < 50 \/ Z.rem v 10 <> 0);
  omi_find_poison_gas_guards :
    stmt_has_gas_guards (fn_body surface_collision.f_find_poison_gas_level) = (true, true, true);
  omi_stomped_guard :
    find_stomped_guard (fn_body mario.f_update_mario_inputs) = Some (19, TRUE_INPUT_STOMPED)
}.

Theorem op_clight_mario_inputs_certified : OpClightMarioInputsCertificate.
Proof.
  exact {|
    omi_button_inputs_noA          := update_mario_button_inputs_preserves_noA;
    omi_button_inputs_plus_no_hazard := noA_and_no_hazard_discharges_as_input_zero;
    omi_32_tus_input_exclusivity   := input_writers_bit_exclusivity;
    omi_jrb_water_boxes_no_gas     := jrb_area1_water_boxes_zero_poison_gas;
    omi_find_poison_gas_guards     := find_poison_gas_level_guards_exact;
    omi_stomped_guard              := update_mario_inputs_stomped_guard_exact
  |}.
Qed.

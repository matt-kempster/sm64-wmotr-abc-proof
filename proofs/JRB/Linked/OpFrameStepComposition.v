(* ======================================================================= *)
(* OpFrameStepComposition.v -- Stage 2 Unified Linked Single-Frame &       *)
(* Multi-Frame Operational Composition over `JRBLinkCore.jrb_linked_core`. *)
(*                                                                         *)
(* Composes ALL 18 compiled Stage 2 operational `ClightBigstep` modules    *)
(* (`OpLevelLoop`, `OpUpdateObjectsOrder`, `OpSurfaceLoad`,                *)
(* `OpMarioHitboxSync`, `OpAll7Dispatchers`, `OpActionClasses`,            *)
(* `OpAirborneHandlers`, `OpSlideKickBounce`, `OpMovingHandlers`,          *)
(* `OpSubmergedAndStationaryHandlers`, `OpSpecialHandlers`,                *)
(* `OpSlopeAndHSWClight`, `OpJRBObjects`, `OpCaveObjectsBounds`,           *)
(* `OpOutdoorsAndAirlockBridge`, `OpMarioStep`,                            *)
(* `OpQuarterStepAndPlatform`, `OpFindFloorCeilFull`) directly inside ONE  *)
(* inhabited CompCert-linked 32-TU program `JRBLinkCore.jrb_linked_core`:  *)
(*                                                                         *)
(*   1. Unified 18-module linked-core environment & non-vacuity            *)
(*      (`op_frame_step_composition_linked_core_inhabited`,                *)
(*       `jrb_linked_core_unifies_all_18_stage2_modules`).                 *)
(*   2. FULL `ClightBigstep.eval_funcall` top-of-frame call spine:         *)
(*      - `op_lvl_init_or_update_calls_update_level`                       *)
(*      - `op_update_level_normal_calls_play_mode_normal`                  *)
(*      - `op_play_mode_normal_live_calls_area_update_objects`             *)
(*      - `op_area_update_objects_exec`                                    *)
(*      - `op_lvl_init_or_update_reaches_update_objects`                   *)
(*   3. FULL `ClightBigstep.eval_funcall` Mario behavior & action-dispatch *)
(*      spine with automatic hitbox-sync discharge (`Hsync` DISCHARGED):   *)
(*      - `jrb_all_1383_tris_no_wind_floor_type` (0 wind tris in JRB)      *)
(*      - `op_bhv_mario_update_exec_store_copy` (exposes exact `m1 -> m2`  *)
(*        store to `oMarioParticleFlags@244` + `copy_mario_state_to_obj`)  *)
(*      - `op_execute_mario_action_switch_step` (exact 7-group dispatcher  *)
(*        switch on `action & 448` across all 123 `R_noA_JRB` actions)     *)
(*      - `op_execute_mario_action_full_pipeline_exec` (traces every call  *)
(*        from `mario_reset_bodystate` through `mario_handle_special_      *)
(*        floors`, `mario_process_interactions`, 7-group `while` loop,     *)
(*        `sink_mario_in_quicksand`, `mario_update_hitbox_and_cap_model`,  *)
(*        skipped JRB wind checks, `play_infinite_stairs_music`, and       *)
(*        `oInteractStatus = 0` at `b_obj@308`)                            *)
(*      - `op_bhv_mario_update_discharges_hitbox_sync` (discharges         *)
(*        `obj_hitbox_in_mem` + `mario_hitbox_synced` directly from        *)
(*        `bhv_mario_update` + `execute_mario_action` + `copy_mario_state  *)
(*        _to_object`!).                                                   *)
(*   4. Plug-in-ready per-frame step relation (`jrb_composed_0xA_frame_    *)
(*      step`) replacing `OpKinematicModuloSaveGate`'s coarse hypotheses:  *)
(*      - `Hsync` (`mario_hitbox_synced`) COMPLETELY DISCHARGED at both    *)
(*        single-frame and multi-frame capstone levels!                    *)
(*      - Clean, named, non-vacuous plug-in interfaces for the 3 in-flight *)
(*        modules: `JRBPlugIn_SaveGate` (`OpInteractionGate`),             *)
(*        `JRBPlugIn_PartitionSoundness` (`OpPartitionSoundness`), and     *)
(*        `JRBPlugIn_RegionPhysics` (`OpPerformStepLoops` + per-region     *)
(*        handler step obligations), exposed transparently by              *)
(*        `jrb_composed_0xA_frame_step_exposes_plugins`.                   *)
(*   5. Unified single-frame preservation & multi-frame inductive capstone *)
(*      (`op_composed_single_frame_preserves_invariant`,                   *)
(*       `op_composed_multiframe_star3_impossible_Hsync_discharged`).      *)
(*                                                                         *)
(* Zero Admitted, zero custom Axiom/Parameter, zero unpinned constants.    *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool String PArith.BinPos Lia Lra.
Import ListNotations.
From Flocq Require Import IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require
  level_update area object_list_processor mario interaction object_collision
  mario_actions_stationary mario_actions_moving mario_actions_airborne
  mario_actions_submerged mario_actions_cutscene mario_actions_automatic
  mario_actions_object.

From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Geometry Require Import JRBGeometry JRBNoStaticPin.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs OpGoalSpec.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Generic Require Import FlocqRoundingModes.
From SM64.Proofs.Linked Require
  JRBLinkCore JRBUnifiedFrame JRBDynamicMesh
  OpLevelLoop OpFrameUpdate OpUpdateObjectsOrder OpSurfaceLoad
  OpMarioHitboxSync OpAll7Dispatchers OpActionClasses
  OpAirborneHandlers OpSlideKickBounce OpMovingHandlers
  OpSubmergedAndStationaryHandlers OpSpecialHandlers OpSlopeAndHSWClight
  OpJRBObjects OpCaveObjectsBounds OpOutdoorsAndAirlockBridge
  OpMarioStep OpQuarterStepAndPlatform OpFindFloorCeilFull
  OpPerformStepLoops OpInteractionGate OpHSpeedCeiling120
  OpAirArcAndCaveSpeedDischarge
  OpUnified0xAInvariant OpDischargeActionPhysics
  OpSaveStepModuloGate OpKinematicModuloSaveGate.

Local Open Scope Z_scope.

Local Notation fsc_f32_R x   := (Binary.B2R 24 128 x).
Local Notation fsc_f32_fin x := (Binary.is_finite 24 128 x = true).

(* ======================================================================= *)
(* 0. Exact `ppc-eabi` Offsets & Operational `ClightBigstep` Helpers       *)
(* ======================================================================= *)

(* Exact CompCert ppc-eabi field offsets (verified against prog_comp_env). *)
Local Definition FSC_MS_PARTICLEFLAGS_OFF : Z := 8.
Local Definition FSC_MS_ACTION_OFF        : Z := 12.
Local Definition FSC_MS_FLOOR_OFF         : Z := 104.
Local Definition FSC_MS_MARIOOBJ_OFF      : Z := 136.
Local Definition FSC_SURF_TYPE_OFF        : Z := 0.
Local Definition FSC_OBJ_HEADER_OFF       : Z := 0.
Local Definition FSC_OBJ_RAWDATA_OFF      : Z := 136.
Local Definition FSC_OBJ_GFX_FLAGS_OFF    : Z := 2.
Local Definition FSC_OBJ_PARTICLE_OFF     : Z := 244. (* 136 + 4 * 27 *)
Local Definition FSC_OBJ_INTERACT_OFF     : Z := 308. (* 136 + 4 * 43 *)
Local Definition FSC_HUD_TIMER_OFF        : Z := 12.

Local Ltac fsc_split_and :=
  repeat match goal with |- _ /\ _ => split end.

Local Ltac fsc_subst_rhs E :=
  match type of E with
  | ?a = ?b =>
      first [ is_var b; subst b
            | is_var a; subst a
            | rewrite <- E in * ]
  end.

Local Lemma fsc_exec_seq_norm :
  forall ge e le m s1 s2 t le' m' out,
    exec_stmt function_entry2 ge e le m (Ssequence s1 s2) t le' m' out ->
    (forall t1 le1 m1 out1,
       exec_stmt function_entry2 ge e le m s1 t1 le1 m1 out1 -> out1 = Out_normal) ->
    exists t1 t2 le1 m1,
      exec_stmt function_entry2 ge e le m s1 t1 le1 m1 Out_normal /\
      exec_stmt function_entry2 ge e le1 m1 s2 t2 le' m' out /\
      t = t1 ** t2.
Proof.
  intros ge e le m s1 s2 t le' m' out Hseq Hnorm.
  inv Hseq.
  - exists t1, t2, le1, m1. auto.
  - exfalso.
    match goal with H : exec_stmt _ _ _ _ _ s1 _ _ _ _ |- _ =>
      apply Hnorm in H; contradiction end.
Qed.

Local Fixpoint fsc_has_return (s : statement) : bool :=
  match s with
  | Sreturn _ => true
  | Ssequence s1 s2 => fsc_has_return s1 || fsc_has_return s2
  | Sifthenelse _ s1 s2 => fsc_has_return s1 || fsc_has_return s2
  | Sloop s1 s2 => fsc_has_return s1 || fsc_has_return s2
  | Sswitch _ ls => fsc_has_return_ls ls
  | Slabel _ s1 => fsc_has_return s1
  | _ => false
  end
with fsc_has_return_ls (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s ls' => fsc_has_return s || fsc_has_return_ls ls'
  end.

Local Lemma fsc_has_return_seq_of_ls :
  forall ls,
    fsc_has_return (seq_of_labeled_statement ls) = fsc_has_return_ls ls.
Proof.
  induction ls as [| o s ls' IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Local Lemma fsc_has_return_select_switch_default :
  forall ls,
    fsc_has_return_ls ls = false ->
    fsc_has_return_ls (select_switch_default ls) = false.
Proof.
  induction ls as [| [z|] s ls' IH]; cbn; intro H; try exact H.
  apply orb_false_iff in H as [_ H]. exact (IH H).
Qed.

Local Lemma fsc_has_return_select_switch_case :
  forall n ls ls',
    fsc_has_return_ls ls = false ->
    select_switch_case n ls = Some ls' ->
    fsc_has_return_ls ls' = false.
Proof.
  induction ls as [| [z|] s ls0 IH]; intros ls' H Hsel; cbn in Hsel; try discriminate.
  - cbn in H. apply orb_false_iff in H as [Hs H0].
    destruct (Coqlib.zeq z n).
    + inv Hsel. cbn. rewrite Hs, H0. reflexivity.
    + exact (IH ls' H0 Hsel).
  - cbn in H. apply orb_false_iff in H as [_ H0]. exact (IH ls' H0 Hsel).
Qed.

Local Lemma fsc_has_return_select_switch :
  forall n ls,
    fsc_has_return_ls ls = false ->
    fsc_has_return_ls (select_switch n ls) = false.
Proof.
  intros n ls H. unfold select_switch.
  destruct (select_switch_case n ls) as [ls'|] eqn:E.
  - exact (fsc_has_return_select_switch_case n ls ls' H E).
  - exact (fsc_has_return_select_switch_default ls H).
Qed.

Local Lemma fsc_no_return_never_returns :
  forall ge e le m s t le' m' out,
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    fsc_has_return s = false ->
    forall r, out <> Out_return r.
Proof.
  intros ge e le m s t le' m' out Hexec.
  induction Hexec; intros Hnr r; cbn in Hnr; try discriminate.
  - apply orb_false_iff in Hnr as [H1 H2]. exact (IHHexec2 H2 r).
  - apply orb_false_iff in Hnr as [H1 H2]. exact (IHHexec H1 r).
  - apply orb_false_iff in Hnr as [H1 H2]. destruct b; [exact (IHHexec H1 r) | exact (IHHexec H2 r)].
  - apply orb_false_iff in Hnr as [H1 H2].
    lazymatch goal with
    | H : out_break_or_return _ _ |- _ =>
        inv H; [discriminate | exact (IHHexec H1 r)]
    end.
  - apply orb_false_iff in Hnr as [H1 H2].
    lazymatch goal with
    | H : out_break_or_return _ _ |- _ =>
        inv H; [discriminate | exact (IHHexec2 H2 r)]
    end.
  - exact (IHHexec3 Hnr r).
  - pose proof (fsc_has_return_select_switch n sl Hnr) as Hs.
    rewrite <- fsc_has_return_seq_of_ls in Hs.
    destruct out; cbn in *; try discriminate; exact (IHHexec Hs r).
Qed.

Local Lemma fsc_while_no_return_out_normal :
  forall ge e le m a s t le' m' out,
    exec_stmt function_entry2 ge e le m (Swhile a s) t le' m' out ->
    fsc_has_return s = false ->
    out = Out_normal.
Proof.
  intros ge e le m a s t le' m' out Hexec Hnr.
  unfold Swhile in Hexec.
  assert (Hnr_loop : fsc_has_return (Sloop (Ssequence (Sifthenelse a Sskip Sbreak) s) Sskip) = false).
  { cbn. rewrite Hnr. reflexivity. }
  pose proof (fsc_no_return_never_returns _ _ _ _ _ _ _ _ _ Hexec Hnr_loop) as Hnret.
  remember (Sloop (Ssequence (Sifthenelse a Sskip Sbreak) s) Sskip) as sloop eqn:Eloop.
  induction Hexec; try discriminate; inv Eloop.
  - lazymatch goal with
    | H : out_break_or_return _ _ |- _ =>
        inv H; [reflexivity | exfalso; exact (Hnret _ eq_refl)]
    end.
  - lazymatch goal with
    | H : out_break_or_return _ _ |- _ =>
        inv H; [reflexivity | exfalso; exact (Hnret _ eq_refl)]
    end.
  - exact (IHHexec3 eq_refl Hnr_loop Hnret).
Qed.

Local Lemma fsc_sseq_r_out_normal :
  forall ge e le m s1 s2 t le' m',
    exec_stmt function_entry2 ge e le m (Ssequence s1 s2) t le' m' Out_normal ->
    exists t2 le1 m1, exec_stmt function_entry2 ge e le1 m1 s2 t2 le' m' Out_normal.
Proof.
  intros ge e le m s1 s2 t le' m' H. inv H; [eauto | contradiction].
Qed.

Local Lemma fsc_exec_switch_arm_break :
  forall ge e le m n ls s_body ls_rest t le' m' out,
    select_switch n ls = LScons (Some n) (Ssequence s_body Sbreak) ls_rest ->
    (forall t1 le1 m1 out1,
       exec_stmt function_entry2 ge e le m s_body t1 le1 m1 out1 -> out1 = Out_normal) ->
    exec_stmt function_entry2 ge e le m (seq_of_labeled_statement (select_switch n ls)) t le' m' out ->
    exec_stmt function_entry2 ge e le m s_body t le' m' Out_normal /\ out = Out_break.
Proof.
  intros ge e le m n ls s_body ls_rest t le' m' out Hsel Hnorm Hexec.
  rewrite Hsel in Hexec. cbn [seq_of_labeled_statement] in Hexec.
  inv Hexec.
  - exfalso.
    match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence s_body Sbreak) _ _ _ Out_normal |- _ =>
      eapply fsc_exec_seq_norm in Hs; [| exact Hnorm ];
      destruct Hs as (? & ? & ? & ? & _ & Hbr & _); inv Hbr end.
  - match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence s_body Sbreak) _ _ _ out |- _ =>
      eapply fsc_exec_seq_norm in Hs; [| exact Hnorm ];
      destruct Hs as (? & ? & ? & ? & Hbd & Hbr & ->);
      inv Hbr; rewrite E0_right; auto end.
Qed.

Local Lemma fsc_exec_Sset_inv :
  forall ge e le m id a t le' m' out,
    exec_stmt function_entry2 ge e le m (Sset id a) t le' m' out ->
    exists v,
      eval_expr ge e le m a v /\
      t = E0 /\ m' = m /\ out = Out_normal /\ le' = PTree.set id v le.
Proof.
  intros ge e le m id a t le' m' out H. inv H.
  exists v. repeat split; auto.
Qed.

Local Lemma fsc_eval_temp_eq :
  forall ge e le m id ty v,
    eval_expr ge e le m (Etempvar id ty) v ->
    le ! id = Some v.
Proof.
  intros ge e le m id ty v H. inv H; [assumption | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
Qed.

Local Lemma fsc_eval_const_int_eq :
  forall ge e le m i ty v,
    eval_expr ge e le m (Econst_int i ty) v ->
    v = Vint i.
Proof.
  intros ge e le m i ty v H. inv H; [reflexivity | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
Qed.

Local Lemma fsc_eval_global_funct_eq :
  forall (ge : genv) le m id ty b v,
    Genv.find_symbol ge id = Some b ->
    eval_expr ge empty_env le m (Evar id ty) v ->
    (exists args res cc, ty = Tfunction args res cc) ->
    v = Vptr b Ptrofs.zero.
Proof.
  intros ge le m id ty b v Hsym Hev (args & res & cc & ->).
  inv Hev.
  match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end;
    [rewrite PTree.gempty in *; discriminate |].
  match goal with Hs : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hsym in Hs; inv Hs end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
    try reflexivity;
    match goal with Hc : access_mode _ = _ |- _ => cbn in Hc; discriminate end.
Qed.

Local Lemma fsc_eval_global_load :
  forall (ge : genv) le m id ty chk b v,
    Genv.find_symbol ge id = Some b ->
    access_mode ty = By_value chk ->
    eval_expr ge empty_env le m (Evar id ty) v ->
    Mem.load chk m b 0 = Some v.
Proof.
  intros ge le m id ty chk b v Hsym Hacc Hev.
  inv Hev.
  match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end;
    [rewrite PTree.gempty in *; discriminate |].
  match goal with Hs : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hsym in Hs; inv Hs end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
    cbn [typeof] in *; try rewrite Hacc in *; try discriminate.
  match goal with Heq : By_value _ = By_value _ |- _ => inv Heq end.
  match goal with Hlv : Mem.loadv _ _ _ = Some _ |- _ =>
    unfold Mem.loadv in Hlv; rewrite Ptrofs.unsigned_zero in Hlv; exact Hlv end.
Qed.

Local Lemma fsc_eval_lvalue_global :
  forall (ge : genv) le m id ty b loc ofs bf,
    Genv.find_symbol ge id = Some b ->
    eval_lvalue ge empty_env le m (Evar id ty) loc ofs bf ->
    loc = b /\ ofs = Ptrofs.zero /\ bf = Full.
Proof.
  intros ge le m id ty b loc ofs bf Hsym Hl.
  inv Hl; [rewrite PTree.gempty in *; discriminate |].
  match goal with Hs : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hsym in Hs; inv Hs end.
  auto.
Qed.

Local Lemma fsc_deref_struct_inv :
  forall sid m b ofs bf v,
    deref_loc (Tstruct sid noattr) m b ofs bf v ->
    bf = Full /\ v = Vptr b ofs.
Proof.
  intros sid m b ofs bf v H.
  inv H; cbn in *; try discriminate; auto.
  all: exfalso; match goal with Hl : context [load_bitfield] |- _ => inv Hl end.
Qed.

Local Lemma fsc_deref_union_inv :
  forall uid m b ofs bf v,
    deref_loc (Tunion uid noattr) m b ofs bf v ->
    bf = Full /\ v = Vptr b ofs.
Proof.
  intros uid m b ofs bf v H.
  inv H; cbn in *; try discriminate; auto.
  all: exfalso; match goal with Hl : context [load_bitfield] |- _ => inv Hl end.
Qed.

Local Lemma fsc_deref_array_inv :
  forall ty sz m b ofs bf v,
    deref_loc (tarray ty sz) m b ofs bf v ->
    bf = Full /\ v = Vptr b ofs.
Proof.
  intros ty sz m b ofs bf v H.
  inv H; cbn in *; try discriminate; auto.
  all: exfalso; match goal with Hl : context [load_bitfield] |- _ => inv Hl end.
Qed.

Local Lemma fsc_deref_by_value_inv :
  forall ty chk m b ofs v,
    access_mode ty = By_value chk ->
    deref_loc ty m b ofs Full v ->
    Mem.load chk m b (Ptrofs.unsigned ofs) = Some v.
Proof.
  intros ty chk m b ofs v Hacc H.
  inv H; rewrite Hacc in *; try discriminate.
  match goal with Heq : By_value _ = By_value _ |- _ => inv Heq end.
  match goal with Hlv : Mem.loadv _ _ _ = Some _ |- _ => exact Hlv end.
Qed.

Local Lemma fsc_eval_ptr_field_load :
  forall ge e le m tid sid fld ty chk ofs_z co b_p o_p v,
    le ! tid = Some (Vptr b_p o_p) ->
    (genv_cenv ge) ! sid = Some co ->
    co_su co = Struct ->
    field_offset (genv_cenv ge) fld (co_members co) = Errors.OK (ofs_z, Full) ->
    access_mode ty = By_value chk ->
    eval_expr ge e le m
      (Efield (Ederef (Etempvar tid (tptr (Tstruct sid noattr)))
                (Tstruct sid noattr)) fld ty) v ->
    Mem.load chk m b_p (Ptrofs.unsigned (Ptrofs.add o_p (Ptrofs.repr ofs_z))) = Some v.
Proof.
  intros ge e le m tid sid fld ty chk ofs_z co b_p o_p v Hle Hco Hsu Hfo Hacc Hev.
  inv Hev.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl end;
    [| cbn in *; discriminate].
  match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    apply fsc_eval_temp_eq in Ht; rewrite Hle in Ht; inv Ht end.
  cbn [typeof] in *.
  match goal with H : Tstruct _ _ = Tstruct _ _ |- _ => inv H end.
  match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ =>
    apply fsc_deref_struct_inv in Hd as [_ Heq]; inv Heq end.
  match goal with Hc : (genv_cenv ge) ! _ = Some _ |- _ => rewrite Hco in Hc; inv Hc end.
  match goal with Hf : field_offset _ fld _ = Errors.OK _ |- _ => rewrite Hfo in Hf; inv Hf end.
  cbn [typeof] in *.
  eapply fsc_deref_by_value_inv; [exact Hacc | assumption].
Qed.

Local Lemma fsc_assign_by_value_inv :
  forall ge ty chk m b ofs v m',
    access_mode ty = By_value chk ->
    assign_loc ge ty m b ofs Full v m' ->
    Mem.store chk m b (Ptrofs.unsigned ofs) v = Some m'.
Proof.
  intros ge ty chk m b ofs v m' Hacc H.
  inv H; rewrite Hacc in *; try discriminate.
  match goal with Heq : By_value _ = By_value _ |- _ => inv Heq end.
  match goal with Hsv : Mem.storev _ _ _ _ = Some _ |- _ => exact Hsv end.
Qed.

Local Lemma fsc_sem_cast_tptr_id :
  forall v t1 t2 m v',
    Cop.sem_cast v (tptr t1) (tptr t2) m = Some v' ->
    v' = v.
Proof.
  intros v t1 t2 m v' H.
  unfold Cop.sem_cast in H. cbn in H.
  destruct v; try discriminate; inv H; reflexivity.
Qed.

Local Lemma fsc_sem_cast_int_id :
  forall i m v',
    Cop.sem_cast (Vint i) tint tint m = Some v' ->
    v' = Vint i.
Proof.
  intros i m v' H. unfold Cop.sem_cast in H. cbn in H. inv H. reflexivity.
Qed.

Local Lemma fsc_sem_cast_to_tint_zero :
  forall v m,
    Cop.sem_cast v tint tint m = Some (Vint Int.zero) ->
    v = Vint Int.zero.
Proof.
  intros v m H. unfold Cop.sem_cast, Cop.classify_cast in H.
  destruct Archi.ptr64; cbn in H; destruct v; try discriminate; inv H; reflexivity.
Qed.

Local Lemma fsc_sem_cast_0_voidptr :
  forall m v',
    Cop.sem_cast (Vint Int.zero) tint (tptr tvoid) m = Some v' ->
    v' = Vnullptr.
Proof.
  intros m v' H. unfold Cop.sem_cast in H. cbn in H. inv H. reflexivity.
Qed.

Local Lemma fsc_sem_cmp_ne_null_null :
  forall ce t1 t2 m v,
    Cop.sem_binary_operation ce One Vnullptr (tptr t1) Vnullptr (tptr t2) m = Some v ->
    v = Vint Int.zero.
Proof.
  intros ce t1 t2 m v H.
  unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.classify_cmp, Vnullptr in H.
  cbn in H. inv H. reflexivity.
Qed.

Local Lemma fsc_bool_val_int_inv :
  forall i ty m b,
    (ty = tint \/ ty = tuint) ->
    Cop.bool_val (Vint i) ty m = Some b ->
    b = negb (Int.eq i Int.zero).
Proof.
  intros i ty m b [-> | ->] H; unfold Cop.bool_val in H; cbn in H; inv H; reflexivity.
Qed.

Local Lemma fsc_sem_and_u32_inv :
  forall ce a c m v,
    Cop.sem_binary_operation ce Oand (Vint a) tuint (Vint c) tint m = Some v ->
    v = Vint (Int.and a c).
Proof.
  intros ce a c m v H.
  unfold Cop.sem_binary_operation, Cop.sem_and, Cop.sem_binarith,
         Cop.classify_binarith, Cop.sem_cast, Cop.classify_cast in H.
  cbn in H. inv H. reflexivity.
Qed.

Local Lemma fsc_sem_eq_s16_inv :
  forall ce a c m v,
    Cop.sem_binary_operation ce Oeq (Vint a) tshort (Vint c) tint m = Some v ->
    v = Val.of_bool (Int.eq a c).
Proof.
  intros ce a c m v H.
  unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.classify_cmp,
         Cop.sem_binarith, Cop.classify_binarith, Cop.sem_cast, Cop.classify_cast in H.
  cbn in H. inv H. reflexivity.
Qed.

Local Lemma fsc_sem_add_rawdata_s32 :
  forall ce b o idx m v,
    Cop.sem_binary_operation ce Oadd (Vptr b o) (tarray tint 80) (Vint (Int.repr idx)) tint m = Some v ->
    v = Vptr b (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr idx)))).
Proof.
  intros ce b o idx m v H.
  unfold Cop.sem_binary_operation, Cop.sem_add, Cop.classify_add, Cop.sem_add_ptr_int in H.
  cbn in H. inv H. reflexivity.
Qed.

Local Lemma fsc_sem_switch_arg_s16 :
  forall i n,
    Cop.sem_switch_arg (Vint i) tshort = Some n ->
    n = Int.unsigned i.
Proof.
  intros i n H. unfold Cop.sem_switch_arg in H. cbn [Cop.classify_switch] in H. inv H. reflexivity.
Qed.

Local Lemma fsc_sem_switch_arg_u32 :
  forall i n,
    Cop.sem_switch_arg (Vint i) tuint = Some n ->
    n = Int.unsigned i.
Proof.
  intros i n H. unfold Cop.sem_switch_arg in H. cbn [Cop.classify_switch] in H. inv H. reflexivity.
Qed.

Local Lemma fsc_eval_lvalue_rawdata_s32 :
  forall (ge : genv) e le m tid sid_obj fld_rd uid_raw fld_s32 idx_z co_obj co_raw b_obj loc ofs bf,
    le ! tid = Some (Vptr b_obj Ptrofs.zero) ->
    (genv_cenv ge) ! sid_obj = Some co_obj ->
    co_su co_obj = Struct ->
    field_offset (genv_cenv ge) fld_rd (co_members co_obj) = Errors.OK (FSC_OBJ_RAWDATA_OFF, Full) ->
    (genv_cenv ge) ! uid_raw = Some co_raw ->
    co_su co_raw = Union ->
    union_field_offset (genv_cenv ge) fld_s32 (co_members co_raw) = Errors.OK (0, Full) ->
    eval_lvalue ge e le m
      (Ederef
        (Ebinop Oadd
          (Efield
            (Efield
              (Ederef (Etempvar tid (tptr (Tstruct sid_obj noattr)))
                (Tstruct sid_obj noattr)) fld_rd (Tunion uid_raw noattr))
            fld_s32 (tarray tint 80))
          (Econst_int (Int.repr idx_z) tint) (tptr tint)) tint)
      loc ofs bf ->
    loc = b_obj /\
    ofs = Ptrofs.add
            (Ptrofs.add (Ptrofs.add Ptrofs.zero (Ptrofs.repr FSC_OBJ_RAWDATA_OFF)) (Ptrofs.repr 0))
            (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr idx_z))) /\
    bf = Full.
Proof.
  intros ge e le m tid sid_obj fld_rd uid_raw fld_s32 idx_z co_obj co_raw b_obj loc ofs bf
         Hle Hco_o Hso Hfo_rd Hco_r Hsr Hu_s32 Hl.
  inv Hl.
  match goal with Headd : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv Headd; [| match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end ] end.
  match goal with Hf_s32 : eval_expr _ _ _ _ (Efield (Efield _ _ _) _ _) _ |- _ => inv Hf_s32 end.
  match goal with Hl_s32 : eval_lvalue _ _ _ _ (Efield (Efield _ _ _) _ _) _ _ _ |- _ =>
    inv Hl_s32; [cbn [typeof] in *; discriminate |] end.
  match goal with Hf_rd : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv Hf_rd end.
  match goal with Hl_rd : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
    inv Hl_rd; [| cbn [typeof] in *; discriminate ] end.
  match goal with Hed : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hed end.
  match goal with Hld : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hld end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    apply fsc_eval_temp_eq in Ht; rewrite Hle in Ht; inv Ht end.
  cbn [typeof] in *.
  match goal with H : Tstruct _ _ = Tstruct _ _ |- _ => inv H end.
  match goal with H : Tunion _ _ = Tunion _ _ |- _ => inv H end.
  match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ =>
    apply fsc_deref_struct_inv in Hd as [_ Heq]; inv Heq end.
  match goal with Hc : (genv_cenv ge) ! _ = Some _ |- _ => rewrite Hco_o in Hc; inv Hc end.
  match goal with Hf : field_offset _ fld_rd _ = Errors.OK _ |- _ => rewrite Hfo_rd in Hf; inv Hf end.
  match goal with Hd : deref_loc (Tunion _ _) _ _ _ _ _ |- _ =>
    apply fsc_deref_union_inv in Hd as [_ Heq]; inv Heq end.
  match goal with Hc : (genv_cenv ge) ! _ = Some _ |- _ => rewrite Hco_r in Hc; inv Hc end.
  match goal with Hu : union_field_offset _ fld_s32 _ = Errors.OK _ |- _ => rewrite Hu_s32 in Hu; inv Hu end.
  match goal with Hd : deref_loc (tarray _ _) _ _ _ _ _ |- _ =>
    apply fsc_deref_array_inv in Hd as [_ Heq]; inv Heq end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    apply fsc_eval_const_int_eq in Hc; subst end.
  match goal with Hb : Cop.sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    apply fsc_sem_add_rawdata_s32 in Hb; inv Hb end.
  auto.
Qed.

Local Lemma fsc_void_funcall_vres_undef :
  forall ge m f vargs t m' vres,
    fn_return f = tvoid ->
    eval_funcall function_entry2 ge m (Internal f) vargs t m' vres ->
    vres = Vundef.
Proof.
  intros ge m f vargs t m' vres Hret Hfc.
  inv Hfc. rewrite Hret in *.
  match goal with Hor : outcome_result_value ?out _ _ _ |- _ =>
    destruct out as [| | | [[v' t']|]]; cbn in Hor; try contradiction; try exact Hor;
    destruct Hor as [Hne _]; exfalso; exact (Hne eq_refl) end.
Qed.

Local Lemma fsc_store_unchanged_outside_block :
  forall chk m b ofs v m' (P : block -> Z -> Prop),
    Mem.store chk m b ofs v = Some m' ->
    (forall o, ~ P b o) ->
    Mem.unchanged_on P m m'.
Proof.
  intros chk m b ofs v m' P Hst Hdisj.
  eapply Mem.store_unchanged_on; [exact Hst |].
  intros i _ HP. exact (Hdisj i HP).
Qed.

Local Lemma fsc_store_unchanged_outside_range :
  forall chk m b ofs v m' (P : block -> Z -> Prop),
    Mem.store chk m b ofs v = Some m' ->
    (forall i, ofs <= i < ofs + size_chunk chk -> ~ P b i) ->
    Mem.unchanged_on P m m'.
Proof.
  intros chk m b ofs v m' P Hst Hdisj.
  eapply Mem.store_unchanged_on; [exact Hst | exact Hdisj].
Qed.

Local Lemma fsc_load_unchanged_on :
  forall (P : block -> Z -> Prop) chk m m' b ofs v,
    Mem.unchanged_on P m m' ->
    (forall i, ofs <= i < ofs + size_chunk chk -> P b i) ->
    Mem.load chk m b ofs = Some v ->
    Mem.load chk m' b ofs = Some v.
Proof.
  intros P chk m m' b ofs v Hunc HP Hld.
  eapply Mem.load_unchanged_on; [exact Hunc | exact HP | exact Hld].
Qed.

Local Lemma fsc_unchanged_on_weaken :
  forall (P Q : block -> Z -> Prop) m m',
    (forall b o, Q b o -> P b o) ->
    Mem.unchanged_on P m m' ->
    Mem.unchanged_on Q m m'.
Proof.
  intros P Q m m' Himp Hunc.
  eapply Mem.unchanged_on_implies; [exact Hunc | intros b o HQ _; exact (Himp b o HQ)].
Qed.

Local Lemma fsc_union_field_offset_0 :
  forall ce id mlist,
    complete_members ce mlist = true ->
    union_field_offset ce id mlist = Errors.OK (0, Full) ->
    forall ce',
      (forall cid co, ce ! cid = Some co -> ce' ! cid = Some co) ->
      union_field_offset ce' id mlist = Errors.OK (0, Full).
Proof.
  intros ce id mlist Hcm Hu ce' Hext.
  assert (Hgen : forall ml,
      complete_members ce ml = true ->
      union_field_offset ce id ml = Errors.OK (0, Full) ->
      union_field_offset ce' id ml = Errors.OK (0, Full)).
  { induction ml as [| m0 ml IH]; intros Hc Hres.
    - cbn in Hres. discriminate.
    - destruct m0 as [fid fty | fid sz w]; cbn in Hc, Hres |- *.
      + apply andb_true_iff in Hc as [Hct Hcml].
        destruct (ident_eq id fid).
        { assert (Ha : bitalignof ce' fty > 0) by (unfold bitalignof; pose proof (alignof_pos ce' fty); lia).
          replace (align 0 (bitalignof ce' fty)) with 0
            by (unfold align; rewrite Z.add_0_l, Z.div_small by lia; reflexivity).
          reflexivity. }
        { apply IH; assumption. }
      + destruct (ident_eq id fid); [exact Hres | apply IH; assumption]. }
  exact (Hgen mlist Hcm Hu).
Qed.

(* ======================================================================= *)
(* 1. Unified Linked-Core Environment Across ALL 18 Stage 2 Modules        *)
(* ======================================================================= *)

(** Composite-environment predicate covering every struct/union touched
    by the top-level frame spine (`level_update`, `area`,
    `object_list_processor`, `mario`). *)
Definition cenv_has_frame_composition (ge : genv) : Prop :=
  (exists co_ms,
      (genv_cenv ge) ! mario._MarioState = Some co_ms /\
      co_su co_ms = Struct /\
      field_offset (genv_cenv ge) mario._particleFlags (co_members co_ms) = Errors.OK (FSC_MS_PARTICLEFLAGS_OFF, Full) /\
      field_offset (genv_cenv ge) mario._action (co_members co_ms) = Errors.OK (FSC_MS_ACTION_OFF, Full) /\
      field_offset (genv_cenv ge) mario._floor (co_members co_ms) = Errors.OK (FSC_MS_FLOOR_OFF, Full) /\
      field_offset (genv_cenv ge) mario._marioObj (co_members co_ms) = Errors.OK (FSC_MS_MARIOOBJ_OFF, Full)) /\
  (exists co_sf,
      (genv_cenv ge) ! mario._Surface = Some co_sf /\
      co_su co_sf = Struct /\
      field_offset (genv_cenv ge) mario._type (co_members co_sf) = Errors.OK (FSC_SURF_TYPE_OFF, Full)) /\
  (exists co_obj,
      (genv_cenv ge) ! mario._Object = Some co_obj /\
      co_su co_obj = Struct /\
      field_offset (genv_cenv ge) mario._header (co_members co_obj) = Errors.OK (FSC_OBJ_HEADER_OFF, Full) /\
      field_offset (genv_cenv ge) mario._rawData (co_members co_obj) = Errors.OK (FSC_OBJ_RAWDATA_OFF, Full)) /\
  (exists co_on,
      (genv_cenv ge) ! mario._ObjectNode = Some co_on /\
      co_su co_on = Struct /\
      field_offset (genv_cenv ge) mario._gfx (co_members co_on) = Errors.OK (0, Full)) /\
  (exists co_go,
      (genv_cenv ge) ! mario._GraphNodeObject = Some co_go /\
      co_su co_go = Struct /\
      field_offset (genv_cenv ge) mario._node (co_members co_go) = Errors.OK (0, Full)) /\
  (exists co_gn,
      (genv_cenv ge) ! mario._GraphNode = Some co_gn /\
      co_su co_gn = Struct /\
      field_offset (genv_cenv ge) mario._flags (co_members co_gn) = Errors.OK (FSC_OBJ_GFX_FLAGS_OFF, Full)) /\
  (exists co_raw,
      (genv_cenv ge) ! mario.__727 = Some co_raw /\
      co_su co_raw = Union /\
      union_field_offset (genv_cenv ge) mario._asS32 (co_members co_raw) = Errors.OK (0, Full)) /\
  (exists co_olp_obj,
      (genv_cenv ge) ! object_list_processor._Object = Some co_olp_obj /\
      co_su co_olp_obj = Struct /\
      field_offset (genv_cenv ge) object_list_processor._rawData (co_members co_olp_obj) =
        Errors.OK (FSC_OBJ_RAWDATA_OFF, Full)) /\
  (exists co_olp_raw,
      (genv_cenv ge) ! object_list_processor.__727 = Some co_olp_raw /\
      co_su co_olp_raw = Union /\
      union_field_offset (genv_cenv ge) object_list_processor._asS32 (co_members co_olp_raw) =
        Errors.OK (0, Full)) /\
  (exists co_hud,
      (genv_cenv ge) ! level_update._HudDisplay = Some co_hud /\
      co_su co_hud = Struct /\
      field_offset (genv_cenv ge) level_update._timer (co_members co_hud) =
        Errors.OK (FSC_HUD_TIMER_OFF, Full)).

Local Lemma fsc_check_mario_cenv :
  let ce := prog_comp_env mario.prog in
  match ce ! mario._MarioState, ce ! mario._Surface, ce ! mario._Object,
        ce ! mario._ObjectNode, ce ! mario._GraphNodeObject, ce ! mario._GraphNode,
        ce ! mario.__727 with
  | Some cms, Some csf, Some cobj, Some con, Some cgo, Some cgn, Some craw =>
      match co_su cms, co_su csf, co_su cobj, co_su con, co_su cgo, co_su cgn, co_su craw with
      | Struct, Struct, Struct, Struct, Struct, Struct, Union =>
          complete_members ce (co_members cms) &&
          complete_members ce (co_members csf) &&
          complete_members ce (co_members cobj) &&
          complete_members ce (co_members con) &&
          complete_members ce (co_members cgo) &&
          complete_members ce (co_members cgn) &&
          complete_members ce (co_members craw)
      | _, _, _, _, _, _, _ => false
      end
  | _, _, _, _, _, _, _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Local Lemma fsc_check_mario_offsets :
  let ce := prog_comp_env mario.prog in
  match ce ! mario._MarioState, ce ! mario._Surface, ce ! mario._Object,
        ce ! mario._ObjectNode, ce ! mario._GraphNodeObject, ce ! mario._GraphNode,
        ce ! mario.__727 with
  | Some cms, Some csf, Some cobj, Some con, Some cgo, Some cgn, Some craw =>
      field_offset ce mario._particleFlags (co_members cms) = Errors.OK (FSC_MS_PARTICLEFLAGS_OFF, Full) /\
      field_offset ce mario._action (co_members cms) = Errors.OK (FSC_MS_ACTION_OFF, Full) /\
      field_offset ce mario._floor (co_members cms) = Errors.OK (FSC_MS_FLOOR_OFF, Full) /\
      field_offset ce mario._marioObj (co_members cms) = Errors.OK (FSC_MS_MARIOOBJ_OFF, Full) /\
      field_offset ce mario._type (co_members csf) = Errors.OK (FSC_SURF_TYPE_OFF, Full) /\
      field_offset ce mario._header (co_members cobj) = Errors.OK (FSC_OBJ_HEADER_OFF, Full) /\
      field_offset ce mario._rawData (co_members cobj) = Errors.OK (FSC_OBJ_RAWDATA_OFF, Full) /\
      field_offset ce mario._gfx (co_members con) = Errors.OK (0, Full) /\
      field_offset ce mario._node (co_members cgo) = Errors.OK (0, Full) /\
      field_offset ce mario._flags (co_members cgn) = Errors.OK (FSC_OBJ_GFX_FLAGS_OFF, Full) /\
      union_field_offset ce mario._asS32 (co_members craw) = Errors.OK (0, Full)
  | _, _, _, _, _, _, _ => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Local Lemma fsc_check_olp_hud_cenv :
  let ce_olp := prog_comp_env object_list_processor.prog in
  let ce_lu  := prog_comp_env level_update.prog in
  match ce_olp ! object_list_processor._Object,
        ce_olp ! object_list_processor.__727,
        ce_lu  ! level_update._HudDisplay with
  | Some cobj, Some craw, Some chud =>
      match co_su cobj, co_su craw, co_su chud with
      | Struct, Union, Struct =>
          complete_members ce_olp (co_members cobj) &&
          complete_members ce_olp (co_members craw) &&
          complete_members ce_lu  (co_members chud)
      | _, _, _ => false
      end
  | _, _, _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Local Lemma fsc_check_olp_hud_offsets :
  let ce_olp := prog_comp_env object_list_processor.prog in
  let ce_lu  := prog_comp_env level_update.prog in
  match ce_olp ! object_list_processor._Object,
        ce_olp ! object_list_processor.__727,
        ce_lu  ! level_update._HudDisplay with
  | Some cobj, Some craw, Some chud =>
      field_offset ce_olp object_list_processor._rawData (co_members cobj) =
        Errors.OK (FSC_OBJ_RAWDATA_OFF, Full) /\
      union_field_offset ce_olp object_list_processor._asS32 (co_members craw) =
        Errors.OK (0, Full) /\
      field_offset ce_lu level_update._timer (co_members chud) =
        Errors.OK (FSC_HUD_TIMER_OFF, Full)
  | _, _, _ => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem jrb_linked_core_has_frame_composition_cenv :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    cenv_has_frame_composition (globalenv lp).
Proof.
  intros lp Hcore.
  pose proof (JRBLinkCore.jrb_core_LO_mario lp Hcore) as Hlo_m.
  pose proof (JRBLinkCore.jrb_core_LO_object_list_processor lp Hcore) as Hlo_o.
  pose proof (JRBLinkCore.jrb_core_LO_level_update lp Hcore) as Hlo_l.
  pose proof fsc_check_mario_cenv as Hm_chk.
  pose proof fsc_check_mario_offsets as Hm_off.
  cbv zeta in Hm_chk, Hm_off.
  destruct ((prog_comp_env mario.prog) ! mario._MarioState) as [cms|] eqn:Ems; [| discriminate].
  destruct ((prog_comp_env mario.prog) ! mario._Surface) as [csf|] eqn:Esf; [| discriminate].
  destruct ((prog_comp_env mario.prog) ! mario._Object) as [cobj|] eqn:Eobj; [| discriminate].
  destruct ((prog_comp_env mario.prog) ! mario._ObjectNode) as [con|] eqn:Eon; [| discriminate].
  destruct ((prog_comp_env mario.prog) ! mario._GraphNodeObject) as [cgo|] eqn:Ego; [| discriminate].
  destruct ((prog_comp_env mario.prog) ! mario._GraphNode) as [cgn|] eqn:Egn; [| discriminate].
  destruct ((prog_comp_env mario.prog) ! mario.__727) as [craw|] eqn:Eraw; [| discriminate].
  destruct (co_su cms) eqn:Sms; [| discriminate].
  destruct (co_su csf) eqn:Ssf; [| discriminate].
  destruct (co_su cobj) eqn:Sobj; [| discriminate].
  destruct (co_su con) eqn:Son; [| discriminate].
  destruct (co_su cgo) eqn:Sgo; [| discriminate].
  destruct (co_su cgn) eqn:Sgn; [| discriminate].
  destruct (co_su craw) eqn:Sraw; [discriminate |].
  apply andb_true_iff in Hm_chk as [Hm_chk Hcm_raw].
  apply andb_true_iff in Hm_chk as [Hm_chk Hcm_gn].
  apply andb_true_iff in Hm_chk as [Hm_chk Hcm_go].
  apply andb_true_iff in Hm_chk as [Hm_chk Hcm_on].
  apply andb_true_iff in Hm_chk as [Hm_chk Hcm_obj].
  apply andb_true_iff in Hm_chk as [Hcm_ms Hcm_sf].
  destruct Hm_off as (Hf_pf & Hf_act & Hf_fl & Hf_mo & Hf_ty & Hf_hd & Hf_rd & Hf_gx & Hf_nd & Hf_fg & Hu_s32).
  pose proof fsc_check_olp_hud_cenv as Hoh_chk.
  pose proof fsc_check_olp_hud_offsets as Hoh_off.
  cbv zeta in Hoh_chk, Hoh_off.
  destruct ((prog_comp_env object_list_processor.prog) ! object_list_processor._Object) as [co_oo|] eqn:Eoo; [| discriminate].
  destruct ((prog_comp_env object_list_processor.prog) ! object_list_processor.__727) as [co_or|] eqn:Eor; [| discriminate].
  destruct ((prog_comp_env level_update.prog) ! level_update._HudDisplay) as [co_hd|] eqn:Ehd; [| discriminate].
  destruct (co_su co_oo) eqn:Soo; [| discriminate].
  destruct (co_su co_or) eqn:Sor; [discriminate |].
  destruct (co_su co_hd) eqn:Shd; [| discriminate].
  apply andb_true_iff in Hoh_chk as [Hoh_chk Hcm_hd].
  apply andb_true_iff in Hoh_chk as [Hcm_oo Hcm_or].
  destruct Hoh_off as (Hf_ord & Hu_os32 & Hf_htm).
  pose proof (JRBLinkCore.jrb_core_cenv_extends_mario lp Hcore) as Hext_m.
  pose proof (JRBLinkCore.jrb_core_cenv_extends_object_list_processor lp Hcore) as Hext_o.
  pose proof (JRBLinkCore.jrb_core_cenv_extends_level_update lp Hcore) as Hext_l.
  unfold cenv_has_frame_composition. fsc_split_and.
  - exists cms. fsc_split_and; [exact (Hext_m _ _ Ems) | exact Sms | ..];
      rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp mario.prog _ _ Hlo_m Hcm_ms); assumption.
  - exists csf. fsc_split_and; [exact (Hext_m _ _ Esf) | exact Ssf |].
    rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp mario.prog _ _ Hlo_m Hcm_sf); exact Hf_ty.
  - exists cobj. fsc_split_and; [exact (Hext_m _ _ Eobj) | exact Sobj | ..];
      rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp mario.prog _ _ Hlo_m Hcm_obj); assumption.
  - exists con. fsc_split_and; [exact (Hext_m _ _ Eon) | exact Son |].
    rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp mario.prog _ _ Hlo_m Hcm_on); exact Hf_gx.
  - exists cgo. fsc_split_and; [exact (Hext_m _ _ Ego) | exact Sgo |].
    rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp mario.prog _ _ Hlo_m Hcm_go); exact Hf_nd.
  - exists cgn. fsc_split_and; [exact (Hext_m _ _ Egn) | exact Sgn |].
    rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp mario.prog _ _ Hlo_m Hcm_gn); exact Hf_fg.
  - exists craw. fsc_split_and; [exact (Hext_m _ _ Eraw) | exact Sraw |].
    eapply fsc_union_field_offset_0; [exact Hcm_raw | exact Hu_s32 | exact Hext_m].
  - exists co_oo. fsc_split_and; [exact (Hext_o _ _ Eoo) | exact Soo |].
    rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp object_list_processor.prog _ _ Hlo_o Hcm_oo); exact Hf_ord.
  - exists co_or. fsc_split_and; [exact (Hext_o _ _ Eor) | exact Sor |].
    eapply fsc_union_field_offset_0; [exact Hcm_or | exact Hu_os32 | exact Hext_o].
  - exists co_hd. fsc_split_and; [exact (Hext_l _ _ Ehd) | exact Shd |].
    rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp level_update.prog _ _ Hlo_l Hcm_hd); exact Hf_htm.
Qed.

(** Additional internal function resolutions for the full frame spine
    (`level_update._update_level`, `level_update._warp_area`,
    `level_update._check_instant_warp`, and all internal helpers inside
    `mario.f_execute_mario_action`). *)
Local Ltac fsc_resolve_fn lo :=
  eapply linkorder_resolves_funct; [ exact lo | vm_compute; reflexivity ].

Local Lemma fsc_resolves_update_level :
  forall lp, JRBLinkCore.jrb_linked_core lp ->
    JRBLinkCore.resolves_lp lp level_update._update_level (Internal level_update.f_update_level).
Proof. intros lp Hc. fsc_resolve_fn (JRBLinkCore.jrb_core_LO_level_update lp Hc). Qed.

Local Lemma fsc_resolves_warp_area :
  forall lp, JRBLinkCore.jrb_linked_core lp ->
    JRBLinkCore.resolves_lp lp level_update._warp_area (Internal level_update.f_warp_area).
Proof. intros lp Hc. fsc_resolve_fn (JRBLinkCore.jrb_core_LO_level_update lp Hc). Qed.

Local Lemma fsc_resolves_check_instant_warp :
  forall lp, JRBLinkCore.jrb_linked_core lp ->
    JRBLinkCore.resolves_lp lp level_update._check_instant_warp (Internal level_update.f_check_instant_warp).
Proof. intros lp Hc. fsc_resolve_fn (JRBLinkCore.jrb_core_LO_level_update lp Hc). Qed.

Local Lemma fsc_resolves_mario_reset_bodystate :
  forall lp, JRBLinkCore.jrb_linked_core lp ->
    JRBLinkCore.resolves_lp lp mario._mario_reset_bodystate (Internal mario.f_mario_reset_bodystate).
Proof. intros lp Hc. fsc_resolve_fn (JRBLinkCore.jrb_core_LO_mario lp Hc). Qed.

Local Lemma fsc_resolves_update_mario_inputs :
  forall lp, JRBLinkCore.jrb_linked_core lp ->
    JRBLinkCore.resolves_lp lp mario._update_mario_inputs (Internal mario.f_update_mario_inputs).
Proof. intros lp Hc. fsc_resolve_fn (JRBLinkCore.jrb_core_LO_mario lp Hc). Qed.

Local Lemma fsc_resolves_mario_handle_special_floors :
  forall lp, JRBLinkCore.jrb_linked_core lp ->
    JRBLinkCore.resolves_lp lp interaction._mario_handle_special_floors
      (Internal interaction.f_mario_handle_special_floors).
Proof. intros lp Hc. fsc_resolve_fn (JRBLinkCore.jrb_core_LO_interaction lp Hc). Qed.

Local Lemma fsc_resolves_sink_mario_in_quicksand :
  forall lp, JRBLinkCore.jrb_linked_core lp ->
    JRBLinkCore.resolves_lp lp mario._sink_mario_in_quicksand (Internal mario.f_sink_mario_in_quicksand).
Proof. intros lp Hc. fsc_resolve_fn (JRBLinkCore.jrb_core_LO_mario lp Hc). Qed.

Local Lemma fsc_resolves_squish_mario_model :
  forall lp, JRBLinkCore.jrb_linked_core lp ->
    JRBLinkCore.resolves_lp lp mario._squish_mario_model (Internal mario.f_squish_mario_model).
Proof. intros lp Hc. fsc_resolve_fn (JRBLinkCore.jrb_core_LO_mario lp Hc). Qed.

Local Lemma fsc_resolves_set_submerged_cam :
  forall lp, JRBLinkCore.jrb_linked_core lp ->
    JRBLinkCore.resolves_lp lp mario._set_submerged_cam_preset_and_spawn_bubbles
      (Internal mario.f_set_submerged_cam_preset_and_spawn_bubbles).
Proof. intros lp Hc. fsc_resolve_fn (JRBLinkCore.jrb_core_LO_mario lp Hc). Qed.

Local Lemma fsc_resolves_update_mario_health :
  forall lp, JRBLinkCore.jrb_linked_core lp ->
    JRBLinkCore.resolves_lp lp mario._update_mario_health (Internal mario.f_update_mario_health).
Proof. intros lp Hc. fsc_resolve_fn (JRBLinkCore.jrb_core_LO_mario lp Hc). Qed.

Local Lemma fsc_resolves_update_mario_info_for_cam :
  forall lp, JRBLinkCore.jrb_linked_core lp ->
    JRBLinkCore.resolves_lp lp mario._update_mario_info_for_cam (Internal mario.f_update_mario_info_for_cam).
Proof. intros lp Hc. fsc_resolve_fn (JRBLinkCore.jrb_core_LO_mario lp Hc). Qed.

Local Lemma fsc_resolves_mario_update_hitbox_and_cap_model :
  forall lp, JRBLinkCore.jrb_linked_core lp ->
    JRBLinkCore.resolves_lp lp mario._mario_update_hitbox_and_cap_model
      (Internal mario.f_mario_update_hitbox_and_cap_model).
Proof. intros lp Hc. fsc_resolve_fn (JRBLinkCore.jrb_core_LO_mario lp Hc). Qed.

Local Lemma fsc_resolves_copy_mario_state_to_object :
  forall lp, JRBLinkCore.jrb_linked_core lp ->
    JRBLinkCore.resolves_lp lp object_list_processor._copy_mario_state_to_object
      (Internal object_list_processor.f_copy_mario_state_to_object).
Proof. intros lp Hc. fsc_resolve_fn (JRBLinkCore.jrb_core_LO_object_list_processor lp Hc). Qed.

(** Strict non-vacuity: the real 32-TU linked CompCert program exists. *)
Theorem op_frame_step_composition_linked_core_inhabited :
  exists lp, JRBLinkCore.jrb_linked_core lp.
Proof.
  exact JRBLinkCore.jrb_linked_core_inhabited.
Qed.

(** **UNIFIED 18-MODULE LINKED-CORE GROUNDING (`jrb_linked_core_unifies_all_18_stage2_modules`)**:
    In ONE single inhabited linked program `lp` (`JRBLinkCore.jrb_linked_core lp`),
    ALL 18 compiled Stage 2 operational modules' `linkorder`, composite-environment,
    and internal function resolutions hold SIMULTANEOUSLY! *)
Theorem jrb_linked_core_unifies_all_18_stage2_modules :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    cenv_has_frame_composition (globalenv lp) /\
    OpLevelLoop.cenv_has_mario_ctrl (globalenv lp) /\
    OpSurfaceLoad.cenv_has_surface_load (globalenv lp) /\
    OpMarioHitboxSync.mario_hitbox_cenv (genv_cenv (globalenv lp)) /\
    OpMarioStep.cenv_has_mario_step (globalenv lp) /\
    OpJRBObjects.cenv_has_jrb_object (genv_cenv (globalenv lp)) /\
    OpSurfaceCollision.cenv_has_sc (globalenv lp) /\
    OpAirborneHandlers.cenv_has_airborne (globalenv lp) /\
    OpMovingHandlers.cenv_has_moving_full (globalenv lp) /\
    OpSubmergedAndStationaryHandlers.cenv_has_mario_input (globalenv lp) /\
    OpSpecialHandlers.cenv_has_mario_vel_input (globalenv lp) /\
    OpSlopeAndHSWClight.cenv_has_mario_steep (globalenv lp) /\
    OpCaveObjectsBounds.cenv_has_obj_rawdata (globalenv lp) /\
    OpAll7Dispatchers.cenv_has_special_floors (globalenv lp) /\
    OpAll7Dispatchers.cenv_has_quicksand_gfx (globalenv lp) /\
    OpUpdateObjectsOrder.cenv_has_objnode_next (globalenv lp) /\
    OpInteractionGate.cenv_has_interaction_gate (globalenv lp) /\
    OpInteractionGate.interaction_gate_fns_resolved (globalenv lp) /\
    (* Full frame-spine Internal function resolutions *)
    JRBLinkCore.resolves_lp lp level_update._lvl_init_or_update
      (Internal level_update.f_lvl_init_or_update) /\
    JRBLinkCore.resolves_lp lp level_update._update_level
      (Internal level_update.f_update_level) /\
    JRBLinkCore.resolves_lp lp level_update._play_mode_normal
      (Internal level_update.f_play_mode_normal) /\
    JRBLinkCore.resolves_lp lp level_update._warp_area
      (Internal level_update.f_warp_area) /\
    JRBLinkCore.resolves_lp lp level_update._check_instant_warp
      (Internal level_update.f_check_instant_warp) /\
    JRBLinkCore.resolves_lp lp area._area_update_objects
      (Internal area.f_area_update_objects) /\
    JRBLinkCore.resolves_lp lp object_list_processor._update_objects
      (Internal object_list_processor.f_update_objects) /\
    JRBLinkCore.resolves_lp lp object_list_processor._bhv_mario_update
      (Internal object_list_processor.f_bhv_mario_update) /\
    JRBLinkCore.resolves_lp lp object_list_processor._copy_mario_state_to_object
      (Internal object_list_processor.f_copy_mario_state_to_object) /\
    JRBLinkCore.resolves_lp lp mario._execute_mario_action
      (Internal mario.f_execute_mario_action) /\
    JRBLinkCore.resolves_lp lp mario._mario_reset_bodystate
      (Internal mario.f_mario_reset_bodystate) /\
    JRBLinkCore.resolves_lp lp mario._update_mario_inputs
      (Internal mario.f_update_mario_inputs) /\
    JRBLinkCore.resolves_lp lp interaction._mario_handle_special_floors
      (Internal interaction.f_mario_handle_special_floors) /\
    JRBLinkCore.resolves_lp lp interaction._mario_process_interactions
      (Internal interaction.f_mario_process_interactions) /\
    JRBLinkCore.resolves_lp lp mario._sink_mario_in_quicksand
      (Internal mario.f_sink_mario_in_quicksand) /\
    JRBLinkCore.resolves_lp lp mario._squish_mario_model
      (Internal mario.f_squish_mario_model) /\
    JRBLinkCore.resolves_lp lp mario._set_submerged_cam_preset_and_spawn_bubbles
      (Internal mario.f_set_submerged_cam_preset_and_spawn_bubbles) /\
    JRBLinkCore.resolves_lp lp mario._update_mario_health
      (Internal mario.f_update_mario_health) /\
    JRBLinkCore.resolves_lp lp mario._update_mario_info_for_cam
      (Internal mario.f_update_mario_info_for_cam) /\
    JRBLinkCore.resolves_lp lp mario._mario_update_hitbox_and_cap_model
      (Internal mario.f_mario_update_hitbox_and_cap_model) /\
    (* All 7 action-group dispatchers *)
    JRBLinkCore.resolves_lp lp mario_actions_stationary._mario_execute_stationary_action
      (Internal mario_actions_stationary.f_mario_execute_stationary_action) /\
    JRBLinkCore.resolves_lp lp mario_actions_moving._mario_execute_moving_action
      (Internal mario_actions_moving.f_mario_execute_moving_action) /\
    JRBLinkCore.resolves_lp lp mario_actions_airborne._mario_execute_airborne_action
      (Internal mario_actions_airborne.f_mario_execute_airborne_action) /\
    JRBLinkCore.resolves_lp lp mario_actions_submerged._mario_execute_submerged_action
      (Internal mario_actions_submerged.f_mario_execute_submerged_action) /\
    JRBLinkCore.resolves_lp lp mario_actions_cutscene._mario_execute_cutscene_action
      (Internal mario_actions_cutscene.f_mario_execute_cutscene_action) /\
    JRBLinkCore.resolves_lp lp mario_actions_automatic._mario_execute_automatic_action
      (Internal mario_actions_automatic.f_mario_execute_automatic_action) /\
    JRBLinkCore.resolves_lp lp mario_actions_object._mario_execute_object_action
      (Internal mario_actions_object.f_mario_execute_object_action).
Proof.
  intros lp Hcore.
  pose proof (OpAll7Dispatchers.linked_core_preserves_all_7_dispatchers lp Hcore).
  pose proof (OpUpdateObjectsOrder.linked_core_preserves_update_objects_pipeline lp Hcore).
  pose proof (OpAirborneHandlers.linked_core_preserves_airborne_handlers lp Hcore).
  pose proof (OpMovingHandlers.linked_core_preserves_moving_handlers lp Hcore).
  pose proof (OpSubmergedAndStationaryHandlers.linked_core_preserves_submerged_and_stationary lp Hcore).
  pose proof (OpSpecialHandlers.linked_core_preserves_special_handlers lp Hcore).
  pose proof (OpSlopeAndHSWClight.linked_core_preserves_slope_and_dispatch lp Hcore).
  pose proof (OpCaveObjectsBounds.linked_core_preserves_cave_objects lp Hcore).
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  fsc_split_and;
    first [ assumption
          | exact (jrb_linked_core_has_frame_composition_cenv lp Hcore)
          | exact (OpLevelLoop.jrb_linked_core_has_mario_ctrl lp Hcore)
          | exact (OpSurfaceLoad.jrb_linked_core_has_surface_load_cenv lp Hcore)
          | exact (OpMarioHitboxSync.jrb_linked_core_has_mario_hitbox_cenv lp Hcore)
          | exact (OpMarioStep.cenv_has_mario_step_linked lp Hcore)
          | exact (OpJRBObjects.jrb_linked_core_has_jrb_object_cenv lp Hcore)
          | exact (JRBLinkCore.jrb_core_cenv_extends_surface_collision lp Hcore)
          | exact (proj1 (OpInteractionGate.jrb_linked_core_has_interaction_gate_cenv lp Hcore))
          | exact (OpInteractionGate.jrb_linked_core_resolves_interaction_gate_fns lp Hcore)
          | exact (JRBLinkCore.jrb_core_resolves_lvl_init_or_update lp Hcore)
          | exact (fsc_resolves_update_level lp Hcore)
          | exact (JRBLinkCore.jrb_core_resolves_play_mode_normal lp Hcore)
          | exact (fsc_resolves_warp_area lp Hcore)
          | exact (fsc_resolves_check_instant_warp lp Hcore)
          | exact (JRBLinkCore.jrb_core_resolves_area_update_objects lp Hcore)
          | exact (JRBLinkCore.jrb_core_resolves_bhv_mario_update lp Hcore)
          | exact (fsc_resolves_copy_mario_state_to_object lp Hcore)
          | exact (fsc_resolves_mario_reset_bodystate lp Hcore)
          | exact (fsc_resolves_update_mario_inputs lp Hcore)
          | exact (JRBLinkCore.jrb_core_resolves_mario_process_interactions lp Hcore)
          | exact (fsc_resolves_squish_mario_model lp Hcore)
          | exact (fsc_resolves_set_submerged_cam lp Hcore)
          | exact (fsc_resolves_update_mario_health lp Hcore)
          | exact (fsc_resolves_update_mario_info_for_cam lp Hcore)
          | exact (fsc_resolves_mario_update_hitbox_and_cap_model lp Hcore) ].
Qed.

(* ======================================================================= *)
(* 2. FULL `ClightBigstep.eval_funcall` Top-of-Frame Call Spine            *)
(*    `lvl_init_or_update -> update_level -> play_mode_normal ->           *)
(*     area_update_objects -> update_objects`                              *)
(* ======================================================================= *)

(** **OPERATIONAL `eval_funcall` ON `level_update.f_lvl_init_or_update`**:
    In `globalenv lp` (`jrb_linked_core lp`), any terminating update-mode
    call `lvl_init_or_update(1, unused)` MUST invoke `level_update.f_update_level()`
    and return its exact `(t, m', vres)`! *)
Theorem op_lvl_init_or_update_calls_update_level :
  forall lp m unused t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal level_update.f_lvl_init_or_update)
      [Vint Int.one; Vint unused] t m' vres ->
    exists v_upd,
      eval_funcall function_entry2 (globalenv lp) m
        (Internal level_update.f_update_level) nil t m' v_upd /\
      Cop.sem_cast v_upd tint tint m' = Some vres.
Proof.
  intros lp m unused t m' vres Hcore Hfc.
  destruct (fsc_resolves_update_level lp Hcore) as (b_upd & Hsym_upd & Hfp_upd).
  inv Hfc.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  unfold level_update.f_lvl_init_or_update in *.
  cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *.
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end.
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
  (* 1. _result = 0 *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
    eapply fsc_exec_seq_norm in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
    destruct H as (? & ? & ? & ? & Hs0 & Hrest & ->)
  end.
  apply fsc_exec_Sset_inv in Hs0 as (v0 & _ & -> & -> & _ & ->).
  (* 2. switch (_initOrUpdate) ; return _result *)
  inv Hrest.
  2:{ exfalso.
      match goal with Hsw : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ _ |- _ => inv Hsw end.
      match goal with Hev : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
        apply fsc_eval_temp_eq in Hev;
        do 2 (rewrite PTree.gso in Hev by discriminate);
        rewrite PTree.gss in Hev; inv Hev end.
      match goal with Hcl : Cop.sem_switch_arg _ _ = Some _ |- _ =>
        cbn [typeof] in Hcl; apply fsc_sem_switch_arg_s16 in Hcl; rewrite Int.unsigned_one in Hcl; subst end.
      lazymatch goal with Hsb : exec_stmt _ _ _ _ _ (seq_of_labeled_statement (select_switch 1 _)) _ _ _ _ |- _ =>
        eapply fsc_exec_switch_arm_break in Hsb;
          [| vm_compute; reflexivity
           | intros ? ? ? ? Hc;
             eapply fsc_exec_seq_norm in Hc; [| intros ? ? ? ? Hcc; inv Hcc; reflexivity ];
             destruct Hc as (? & ? & ? & ? & _ & Hss & _); inv Hss; reflexivity ];
        destruct Hsb as [_ ->] end.
      cbn [outcome_switch] in *; contradiction. }
  (* Normal branch of Ssequence (Sswitch ...) (Sreturn ...) *)
  match goal with Hsw : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ Out_normal |- _ => inv Hsw end.
  match goal with Hev : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    apply fsc_eval_temp_eq in Hev;
    do 2 (rewrite PTree.gso in Hev by discriminate);
    rewrite PTree.gss in Hev; inv Hev end.
  match goal with Hcl : Cop.sem_switch_arg _ _ = Some _ |- _ =>
    cbn [typeof] in Hcl; apply fsc_sem_switch_arg_s16 in Hcl; rewrite Int.unsigned_one in Hcl; subst end.
  lazymatch goal with Hsb : exec_stmt _ _ _ _ _ (seq_of_labeled_statement (select_switch 1 _)) _ _ _ _ |- _ =>
    eapply fsc_exec_switch_arm_break in Hsb;
      [| vm_compute; reflexivity
       | intros ? ? ? ? Hc;
         eapply fsc_exec_seq_norm in Hc; [| intros ? ? ? ? Hcc; inv Hcc; reflexivity ];
         destruct Hc as (? & ? & ? & ? & _ & Hss & _); inv Hss; reflexivity ];
    destruct Hsb as [Hcall_set _] end.
  eapply fsc_exec_seq_norm in Hcall_set; [| intros ? ? ? ? Hcc; inv Hcc; reflexivity ].
  destruct Hcall_set as (? & ? & ? & ? & Hcall & Hset & ->).
  inv Hcall.
  match goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
    eapply fsc_eval_global_funct_eq in Hef;
      [| exact Hsym_upd | do 3 eexists; reflexivity ];
    subst vf end.
  match goal with Hff : Genv.find_funct _ _ = Some _ |- _ =>
    rewrite Hfp_upd in Hff; inv Hff end.
  match goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end.
  apply fsc_exec_Sset_inv in Hset as (v_res & Hev_t2 & -> & -> & _ & ->).
  apply fsc_eval_temp_eq in Hev_t2; cbn [set_opttemp] in Hev_t2; rewrite PTree.gss in Hev_t2; inv Hev_t2.
  match goal with Hret : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hret end.
  match goal with Hr : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    apply fsc_eval_temp_eq in Hr; rewrite PTree.gss in Hr; inv Hr end.
  match goal with Horv : outcome_result_value _ _ _ _ |- _ => inv Horv end.
  repeat rewrite E0_left in *; repeat rewrite E0_right in *.
  eexists; split; [eassumption | exact ltac:(assumption)].
Qed.

(** **OPERATIONAL `eval_funcall` ON `level_update.f_update_level`**:
    In `globalenv lp` (`jrb_linked_core lp`), when `sCurrPlayMode == 0`
    (`PLAY_MODE_NORMAL`) and `update_level()` returns `0` (stays in JRB,
    no level exit), it MUST execute `level_update.f_play_mode_normal()`
    with exact `(t, m', Vint Int.zero)` (skipping `reset_volume` /
    `enable_background_sound`)! *)
Theorem op_update_level_normal_calls_play_mode_normal :
  forall lp m b_mode t m',
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) level_update._sCurrPlayMode = Some b_mode ->
    Mem.load Mint16signed m b_mode 0 = Some (Vint Int.zero) ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal level_update.f_update_level) nil t m' (Vint Int.zero) ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal level_update.f_play_mode_normal) nil t m' (Vint Int.zero).
Proof.
  intros lp m b_mode t m' Hcore Hsym_mode Hmode Hfc.
  destruct (JRBLinkCore.jrb_core_resolves_play_mode_normal lp Hcore) as (b_pmn & Hsym_pmn & Hfp_pmn).
  inv Hfc.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  unfold level_update.f_update_level in *.
  cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *.
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end.
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
  (* 1. (_t'6 = sCurrPlayMode; switch (_t'6) ...) *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ _) (Sswitch _ _)) _) _ _ _ _ |- _ =>
    eapply fsc_exec_seq_norm in H;
      [| intros ? ? ? ? Hsw0;
         eapply fsc_exec_seq_norm in Hsw0; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
         destruct Hsw0 as (? & ? & ? & ? & Hs_m & Hsw1 & _);
         apply fsc_exec_Sset_inv in Hs_m as (vm & Hevm & -> & -> & _ & ->);
         eapply fsc_eval_global_load in Hevm; [| exact Hsym_mode | reflexivity ];
         rewrite Hmode in Hevm; inv Hevm;
         inv Hsw1;
         match goal with Hev : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
           apply fsc_eval_temp_eq in Hev; rewrite PTree.gss in Hev; inv Hev end;
         match goal with Hcl : Cop.sem_switch_arg _ _ = Some _ |- _ =>
           cbn [typeof] in Hcl; apply fsc_sem_switch_arg_s16 in Hcl; rewrite Int.unsigned_zero in Hcl; subst end;
         lazymatch goal with Hsb : exec_stmt _ _ _ _ _ (seq_of_labeled_statement (select_switch 0 _)) _ _ _ _ |- _ =>
           eapply fsc_exec_switch_arm_break in Hsb;
             [| vm_compute; reflexivity
              | intros ? ? ? ? Hc;
                eapply fsc_exec_seq_norm in Hc; [| intros ? ? ? ? Hcc; inv Hcc; reflexivity ];
                destruct Hc as (? & ? & ? & ? & _ & Hss & _); inv Hss; reflexivity ];
           destruct Hsb as [_ ->]
         end; reflexivity ];
    destruct H as (? & ? & ? & ? & Hsw_block & Htail & ->)
  end.
  eapply fsc_exec_seq_norm in Hsw_block; [| intros ? ? ? ? Hs; inv Hs; reflexivity ].
  destruct Hsw_block as (? & ? & ? & ? & Hs_m & Hsw1 & ->).
  apply fsc_exec_Sset_inv in Hs_m as (vm & Hevm & -> & -> & _ & ->).
  eapply fsc_eval_global_load in Hevm; [| exact Hsym_mode | reflexivity ].
  rewrite Hmode in Hevm; inv Hevm.
  inv Hsw1.
  match goal with Hev : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    apply fsc_eval_temp_eq in Hev; rewrite PTree.gss in Hev; inv Hev end.
  match goal with Hcl : Cop.sem_switch_arg _ _ = Some _ |- _ =>
    cbn [typeof] in Hcl; apply fsc_sem_switch_arg_s16 in Hcl; rewrite Int.unsigned_zero in Hcl; subst end.
  lazymatch goal with Hsb : exec_stmt _ _ _ _ _ (seq_of_labeled_statement (select_switch 0 _)) _ _ _ _ |- _ =>
    eapply fsc_exec_switch_arm_break in Hsb;
      [| vm_compute; reflexivity
       | intros ? ? ? ? Hc;
         eapply fsc_exec_seq_norm in Hc; [| intros ? ? ? ? Hcc; inv Hcc; reflexivity ];
         destruct Hc as (? & ? & ? & ? & _ & Hss & _); inv Hss; reflexivity ];
    destruct Hsb as [Hcs _]
  end.
  eapply fsc_exec_seq_norm in Hcs; [| intros ? ? ? ? Hcc; inv Hcc; reflexivity ].
  destruct Hcs as (? & ? & ? & ? & Hcall & Hset & ->).
  inv Hcall.
  match goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
    eapply fsc_eval_global_funct_eq in Hef; [| exact Hsym_pmn | do 3 eexists; reflexivity ];
    subst vf end.
  match goal with Hff : Genv.find_funct _ _ = Some _ |- _ =>
    rewrite Hfp_pmn in Hff; inv Hff end.
  match goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end.
  apply fsc_exec_Sset_inv in Hset as (vcl & Hev_t1 & -> & -> & _ & ->).
  apply fsc_eval_temp_eq in Hev_t1; cbn [set_opttemp] in Hev_t1; rewrite PTree.gss in Hev_t1; inv Hev_t1.
  (* 2. if (_changeLevel) { reset_volume(); enable_background_sound(); } ; return _changeLevel *)
  eapply fsc_exec_seq_norm in Htail;
    [| intros ? ? ? ? Hif; inv Hif;
       match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
         destruct b; [| inv Hbr; reflexivity ];
         eapply fsc_exec_seq_norm in Hbr; [| intros ? ? ? ? Hc; inv Hc; reflexivity ];
         destruct Hbr as (? & ? & ? & ? & _ & Hc2 & _); inv Hc2; reflexivity end ].
  destruct Htail as (? & ? & ? & ? & Hif & Hret & ->).
  inv Hif.
  match goal with Hev : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    apply fsc_eval_temp_eq in Hev; rewrite PTree.gss in Hev; inv Hev end.
  (* Return value is Vint Int.zero -> vres must be Vint Int.zero -> b = false! *)
  lazymatch goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
    destruct b end.
  - exfalso.
    match goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Scall _ _ _)) _ _ _ _ |- _ =>
      eapply fsc_exec_seq_norm in Hbr; [| intros ? ? ? ? Hc; inv Hc; reflexivity ];
      destruct Hbr as (? & ? & ? & ? & Hc1 & Hc2 & _); inv Hc1; inv Hc2 end.
    inv Hret.
    match goal with Hr : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      apply fsc_eval_temp_eq in Hr; cbn [set_opttemp] in Hr; rewrite PTree.gss in Hr; inv Hr end.
    match goal with Horv : outcome_result_value _ _ _ _ |- _ => inv Horv end.
    match goal with Hc : Cop.sem_cast _ _ tint _ = Some (Vint Int.zero) |- _ =>
      cbn [typeof] in Hc; apply fsc_sem_cast_to_tint_zero in Hc; subst end.
    match goal with Hb : Cop.bool_val (Vint Int.zero) _ _ = Some true |- _ =>
      cbn [typeof] in Hb; apply fsc_bool_val_int_inv in Hb; [| left; reflexivity ];
      rewrite Int.eq_true in Hb; discriminate Hb end.
  - match goal with Hbr : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hbr end.
    inv Hret.
    match goal with Hr : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      apply fsc_eval_temp_eq in Hr; rewrite PTree.gss in Hr; inv Hr end.
    match goal with Horv : outcome_result_value _ _ _ _ |- _ => inv Horv end.
    match goal with Hc : Cop.sem_cast _ _ tint _ = Some (Vint Int.zero) |- _ =>
      cbn [typeof] in Hc; apply fsc_sem_cast_to_tint_zero in Hc; subst end.
    rewrite !E0_left, !E0_right in *.
    assumption.
Qed.

(** **OPERATIONAL `eval_funcall` ON `level_update.f_play_mode_normal` (LIVE GAMEPLAY)**:
    In `globalenv lp` (`jrb_linked_core lp`), when `gCurrDemoInput == NULL`
    (live gameplay, NOT title demo), ANY terminating call to
    `level_update.f_play_mode_normal()` MUST execute in exact order:
      1. `warp_area()` (`m -> m1`),
      2. `check_instant_warp()` (`m1 -> m2`),
      3. optional HUD timer increment (`m2 -> m3`, `Mem.unchanged_on` outside `b_hud`),
      4. **`area.f_area_update_objects()`** (`m3 -> m4`),
      5. post-object HUD/camera/warp tail (`m4 -> m'`, returning `vres`). *)
Theorem op_play_mode_normal_live_calls_area_update_objects :
  forall lp m b_demo b_hud t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) level_update._gCurrDemoInput = Some b_demo ->
    Genv.find_symbol (globalenv lp) level_update._gHudDisplay = Some b_hud ->
    Mem.load Mptr m b_demo 0 = Some Vnullptr ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal level_update.f_play_mode_normal) nil t m' vres ->
    exists t1 t2 t3 t4 m1 m2 m3 m4,
      eval_funcall function_entry2 (globalenv lp) m
        (Internal level_update.f_warp_area) nil t1 m1 Vundef /\
      eval_funcall function_entry2 (globalenv lp) m1
        (Internal level_update.f_check_instant_warp) nil t2 m2 Vundef /\
      Mem.unchanged_on (fun b _ => b <> b_hud) m2 m3 /\
      eval_funcall function_entry2 (globalenv lp) m3
        (Internal area.f_area_update_objects) nil t3 m4 Vundef /\
      t = t1 ** t2 ** t3 ** t4.
Proof.
  intros lp m b_demo b_hud t m' vres Hcore Hsym_demo Hsym_hud Hdemo Hfc.
  destruct (fsc_resolves_warp_area lp Hcore) as (b_wa & Hsym_wa & Hfp_wa).
  destruct (fsc_resolves_check_instant_warp lp Hcore) as (b_ciw & Hsym_ciw & Hfp_ciw).
  destruct (JRBLinkCore.jrb_core_resolves_area_update_objects lp Hcore) as (b_auo & Hsym_auo & Hfp_auo).
  pose proof (jrb_linked_core_has_frame_composition_cenv lp Hcore) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (co_hud & Hco_hud & Hshu & Hfo_tm)).
  inv Hfc.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  unfold level_update.f_play_mode_normal in *.
  cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *.
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end.
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
  (* 1. Demo guard: gCurrDemoInput == NULL -> skip entire demo branch *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ _) (Sifthenelse _ _ Sskip)) _) _ _ _ _ |- _ =>
    eapply fsc_exec_seq_norm in H;
      [| intros ? ? ? ? Hd;
         eapply fsc_exec_seq_norm in Hd; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
         destruct Hd as (? & ? & ? & ? & Hs_d & Hif_d & _);
         apply fsc_exec_Sset_inv in Hs_d as (vd & Hevd & -> & -> & _ & ->);
         eapply fsc_eval_global_load in Hevd; [| exact Hsym_demo | reflexivity ];
         rewrite Hdemo in Hevd; inv Hevd;
         inv Hif_d;
         match goal with Hc : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ =>
           inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
           match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
             apply fsc_eval_temp_eq in Ht; rewrite PTree.gss in Ht; inv Ht end;
           match goal with Hcast : eval_expr _ _ _ _ (Ecast _ _) _ |- _ =>
             inv Hcast; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
             match goal with Hz : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
               apply fsc_eval_const_int_eq in Hz; subst end;
             match goal with Hsc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
               cbn [typeof] in Hsc; apply fsc_sem_cast_0_voidptr in Hsc; subst end end;
           match goal with Hbo : Cop.sem_binary_operation _ One _ _ _ _ _ = Some _ |- _ =>
             cbn [typeof] in Hbo; apply fsc_sem_cmp_ne_null_null in Hbo; subst end
         end;
         match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
           cbn [typeof] in Hbv; apply fsc_bool_val_int_inv in Hbv; [| left; reflexivity ];
           rewrite Int.eq_true in Hbv; cbn in Hbv; subst end;
         match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end;
         reflexivity ];
    destruct H as (? & ? & ? & ? & Hdemo_blk & Hafter_demo & ->)
  end.
  eapply fsc_exec_seq_norm in Hdemo_blk; [| intros ? ? ? ? Hs; inv Hs; reflexivity ].
  destruct Hdemo_blk as (? & ? & ? & ? & Hs_d & Hif_d & ->).
  apply fsc_exec_Sset_inv in Hs_d as (vd & Hevd & -> & -> & _ & ->).
  eapply fsc_eval_global_load in Hevd; [| exact Hsym_demo | reflexivity ].
  rewrite Hdemo in Hevd; inv Hevd.
  inv Hif_d.
  match goal with Hc : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ =>
    inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      apply fsc_eval_temp_eq in Ht; rewrite PTree.gss in Ht; inv Ht end;
    match goal with Hcast : eval_expr _ _ _ _ (Ecast _ _) _ |- _ =>
      inv Hcast; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
      match goal with Hz : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
        apply fsc_eval_const_int_eq in Hz; subst end;
      match goal with Hsc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hsc; apply fsc_sem_cast_0_voidptr in Hsc; subst end end;
    match goal with Hbo : Cop.sem_binary_operation _ One _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hbo; apply fsc_sem_cmp_ne_null_null in Hbo; subst end
  end.
  match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hbv; apply fsc_bool_val_int_inv in Hbv; [| left; reflexivity ];
    rewrite Int.eq_true in Hbv; cbn in Hbv; subst end.
  match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
  (* 2. warp_area() *)
  eapply fsc_exec_seq_norm in Hafter_demo; [| intros ? ? ? ? Hc; inv Hc; reflexivity ].
  destruct Hafter_demo as (t1 & t_a1 & le_wa & m1 & Hwa & Ha1 & ->).
  inv Hwa.
  match goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
    eapply fsc_eval_global_funct_eq in Hef; [| exact Hsym_wa | do 3 eexists; reflexivity ];
    subst vf end.
  match goal with Hff : Genv.find_funct _ _ = Some _ |- _ =>
    rewrite Hfp_wa in Hff; inv Hff end.
  match goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end.
  (* 3. check_instant_warp() *)
  eapply fsc_exec_seq_norm in Ha1; [| intros ? ? ? ? Hc; inv Hc; reflexivity ].
  destruct Ha1 as (t2 & t_a2 & le_ciw & m2 & Hciw & Ha2 & ->).
  inv Hciw.
  match goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
    eapply fsc_eval_global_funct_eq in Hef; [| exact Hsym_ciw | do 3 eexists; reflexivity ];
    subst vf end.
  match goal with Hff : Genv.find_funct _ _ = Some _ |- _ =>
    rewrite Hfp_ciw in Hff; inv Hff end.
  match goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end.
  (* 4. Optional HUD timer increment (writes at most b_hud) *)
  eapply fsc_exec_seq_norm in Ha2;
    [| intros ? ? ? ? Htm;
       eapply fsc_exec_seq_norm in Htm;
         [| intros ? ? ? ? Ht1;
            eapply fsc_exec_seq_norm in Ht1; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
            destruct Ht1 as (? & ? & ? & ? & _ & Hif1 & _);
            inv Hif1;
            match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
              destruct b; [| inv Hbr; reflexivity ];
              eapply fsc_exec_seq_norm in Hbr; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
              destruct Hbr as (? & ? & ? & ? & _ & Hs2 & _); inv Hs2; reflexivity end ];
       destruct Htm as (? & ? & ? & ? & _ & Hif2 & _);
       inv Hif2;
       match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
         destruct b; [| inv Hbr; reflexivity ];
         eapply fsc_exec_seq_norm in Hbr; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
         destruct Hbr as (? & ? & ? & ? & _ & Hasg & _); inv Hasg; reflexivity end ].
  destruct Ha2 as (t_tm & t_a3 & le_tm & m3 & Htm_blk & Ha3 & ->).
  assert (Htm_spec : t_tm = E0 /\ Mem.unchanged_on (fun b _ => b <> b_hud) m2 m3).
  { eapply fsc_exec_seq_norm in Htm_blk;
      [| intros ? ? ? ? Ht1;
         eapply fsc_exec_seq_norm in Ht1; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
         destruct Ht1 as (? & ? & ? & ? & _ & Hif1 & _);
         inv Hif1;
         match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
           destruct b; [| inv Hbr; reflexivity ];
           eapply fsc_exec_seq_norm in Hbr; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
           destruct Hbr as (? & ? & ? & ? & _ & Hs2 & _); inv Hs2; reflexivity end ].
    destruct Htm_blk as (ta & tb & lea & ma & Hcond & Hif2 & ->).
    assert (Hcond_pure : ta = E0 /\ ma = m2).
    { eapply fsc_exec_seq_norm in Hcond; [| intros ? ? ? ? Hs; inv Hs; reflexivity ].
      destruct Hcond as (? & ? & ? & ? & Hs1 & Hif1 & ->).
      inv Hs1. inv Hif1.
      match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
        destruct b;
        [ eapply fsc_exec_seq_norm in Hbr; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
          destruct Hbr as (? & ? & ? & ? & Hs2 & Hs3 & ->); inv Hs2; inv Hs3; auto
        | inv Hbr; auto ] end. }
    destruct Hcond_pure as [-> ->].
    inv Hif2.
    match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
      destruct b;
      [ eapply fsc_exec_seq_norm in Hbr; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
        destruct Hbr as (? & ? & ? & ? & Hs_ld & Hasg & ->);
        inv Hs_ld; inv Hasg;
        match goal with Hl : eval_lvalue _ _ _ _ (Efield (Evar _ _) _ _) _ _ _ |- _ =>
          inv Hl; [| cbn [typeof] in *; discriminate ];
          match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
            inv Hev;
            match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
              apply fsc_eval_lvalue_global with (b := b_hud) in Hlv; [| exact Hsym_hud ];
              destruct Hlv as [-> [-> ->]] end;
            cbn [typeof] in *;
            match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ =>
              apply fsc_deref_struct_inv in Hd as [_ Heq]; inv Heq end end;
          match goal with H : Tstruct _ _ = Tstruct _ _ |- _ => inv H end;
          match goal with Hc : (genv_cenv (globalenv lp)) ! _ = Some _ |- _ => rewrite Hco_hud in Hc; inv Hc end;
          match goal with Hf : field_offset _ _ _ = Errors.OK _ |- _ => rewrite Hfo_tm in Hf; inv Hf end
        end;
        cbn [typeof] in *;
        match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
          apply fsc_assign_by_value_inv with (chk := Mint16unsigned) in Hal; [| reflexivity ];
          split; [reflexivity | eapply fsc_store_unchanged_outside_block; [exact Hal | intros o Hne; exact (Hne eq_refl)]] end
      | inv Hbr; split; [reflexivity | apply Mem.unchanged_on_refl] ] end. }
  destruct Htm_spec as [-> Hunc_hud].
  (* 5. area_update_objects() *)
  eapply fsc_exec_seq_norm in Ha3; [| intros ? ? ? ? Hc; inv Hc; reflexivity ].
  destruct Ha3 as (t3 & t4 & le_auo & m4 & Hauo & _ & ->).
  inv Hauo.
  match goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
    eapply fsc_eval_global_funct_eq in Hef; [| exact Hsym_auo | do 3 eexists; reflexivity ];
    subst vf end.
  match goal with Hff : Genv.find_funct _ _ = Some _ |- _ =>
    rewrite Hfp_auo in Hff; inv Hff end.
  match goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end.
  repeat rewrite E0_left in *; repeat rewrite E0_right in *.
  repeat match goal with
  | Hf : eval_funcall _ _ _ (Internal ?f) _ _ _ ?vr |- _ =>
      is_var vr;
      assert (vr = Vundef) by (eapply fsc_void_funcall_vres_undef; [| exact Hf]; reflexivity);
      subst vr
  end.
  exists t1, t2, t3, t4, m1, m2, m3, m4.
  fsc_split_and; try assumption.
  repeat rewrite Eapp_assoc. reflexivity.
Qed.

(** **OPERATIONAL `eval_funcall` ON `area.f_area_update_objects`**:
    In `globalenv lp` (`jrb_linked_core lp`), ANY terminating call to
    `area.f_area_update_objects()` increments `gAreaUpdateCounter`
    (`Mem.unchanged_on (fun b _ => b <> b_cnt) m m1`) and executes
    `object_list_processor.f_update_objects(0)` yielding `(t, m', Vundef)`! *)
Theorem op_area_update_objects_exec :
  forall lp m b_cnt t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) area._gAreaUpdateCounter = Some b_cnt ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal area.f_area_update_objects) nil t m' vres ->
    exists m1,
      Mem.unchanged_on (fun b _ => b <> b_cnt) m m1 /\
      eval_funcall function_entry2 (globalenv lp) m1
        (Internal object_list_processor.f_update_objects) [Vint Int.zero] t m' Vundef /\
      vres = Vundef.
Proof.
  intros lp m b_cnt t m' vres Hcore Hsym_cnt Hfc.
  destruct (JRBLinkCore.jrb_core_resolves_update_objects lp Hcore) as (b_uo & Hsym_uo & Hfp_uo).
  inv Hfc.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  unfold area.f_area_update_objects in *.
  cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *.
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end.
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
  (* 1. gAreaUpdateCounter++ *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ _) (Sassign _ _)) _) _ _ _ _ |- _ =>
    eapply fsc_exec_seq_norm in H;
      [| intros ? ? ? ? Hinc;
         eapply fsc_exec_seq_norm in Hinc; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
         destruct Hinc as (? & ? & ? & ? & _ & Hasg & _); inv Hasg; reflexivity ];
    destruct H as (? & ? & ? & m_inc & Hinc & Hcall & ->)
  end.
  eapply fsc_exec_seq_norm in Hinc; [| intros ? ? ? ? Hs; inv Hs; reflexivity ].
  destruct Hinc as (? & ? & ? & ? & Hs_ld & Hasg & ->).
  inv Hs_ld. inv Hasg.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
    apply fsc_eval_lvalue_global with (b := b_cnt) in Hl; [| exact Hsym_cnt ];
    destruct Hl as [-> [-> ->]] end.
  lazymatch goal with Hal : assign_loc _ _ ?m0 _ _ _ _ ?m1 |- _ =>
    cbn [typeof] in Hal;
    apply fsc_assign_by_value_inv with (chk := Mint16unsigned) in Hal; [| reflexivity ];
    assert (Hunc : Mem.unchanged_on (fun b _ => b <> b_cnt) m0 m1)
      by (eapply fsc_store_unchanged_outside_block; [exact Hal | intros o Hne; exact (Hne eq_refl)]) end.
  (* 2. update_objects(0) *)
  inv Hcall.
  match goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
    eapply fsc_eval_global_funct_eq in Hef; [| exact Hsym_uo | do 3 eexists; reflexivity ];
    subst vf end.
  match goal with Hff : Genv.find_funct _ _ = Some _ |- _ =>
    rewrite Hfp_uo in Hff; inv Hff end.
  match goal with Hcf : Cop.classify_fun _ = _ |- _ =>
    cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end.
  match goal with Hal : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ =>
    inv Hal;
    match goal with Hnil : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hnil end;
    match goal with Hz : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
      apply fsc_eval_const_int_eq in Hz; subst end;
    match goal with Hsc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hsc; apply fsc_sem_cast_int_id in Hsc; subst end end.
  match goal with Horv : outcome_result_value _ _ _ _ |- _ => cbn in Horv; subst vres end.
  repeat rewrite E0_left in *; repeat rewrite E0_right in *.
  exists m_inc. fsc_split_and; [exact Hunc | | reflexivity].
  (* Return value of void function update_objects is Vundef *)
  match goal with Hf : eval_funcall _ _ _ (Internal object_list_processor.f_update_objects) _ _ _ ?vr |- _ =>
    assert (Hvu : vr = Vundef) by (eapply fsc_void_funcall_vres_undef; [| exact Hf]; reflexivity);
    subst vr; exact Hf
  end.
Qed.

(** **COMPOSED TOP-OF-FRAME SPINE (`op_lvl_init_or_update_reaches_update_objects`)**:
    Composes `lvl_init_or_update(1, unused)` -> `update_level()` ->
    `play_mode_normal()` -> `area_update_objects()` -> `update_objects(0)`
    as ONE continuous `ClightBigstep.eval_funcall` derivation inside
    `JRBLinkCore.jrb_linked_core lp`! *)
Theorem op_lvl_init_or_update_reaches_update_objects :
  forall lp m unused b_mode b_demo b_hud b_cnt t m',
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) level_update._sCurrPlayMode = Some b_mode ->
    Genv.find_symbol (globalenv lp) level_update._gCurrDemoInput = Some b_demo ->
    Genv.find_symbol (globalenv lp) level_update._gHudDisplay = Some b_hud ->
    Genv.find_symbol (globalenv lp) area._gAreaUpdateCounter = Some b_cnt ->
    Mem.load Mint16signed m b_mode 0 = Some (Vint Int.zero) ->
    Mem.load Mptr m b_demo 0 = Some Vnullptr ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal level_update.f_lvl_init_or_update)
      [Vint Int.one; Vint unused] t m' (Vint Int.zero) ->
    exists t1 t2 t3 t4 m1 m2 m3 m3_cnt m4,
      eval_funcall function_entry2 (globalenv lp) m
        (Internal level_update.f_warp_area) nil t1 m1 Vundef /\
      eval_funcall function_entry2 (globalenv lp) m1
        (Internal level_update.f_check_instant_warp) nil t2 m2 Vundef /\
      Mem.unchanged_on (fun b _ => b <> b_hud) m2 m3 /\
      Mem.unchanged_on (fun b _ => b <> b_cnt) m3 m3_cnt /\
      eval_funcall function_entry2 (globalenv lp) m3_cnt
        (Internal object_list_processor.f_update_objects) [Vint Int.zero] t3 m4 Vundef /\
      t = t1 ** t2 ** t3 ** t4.
Proof.
  intros lp m unused b_mode b_demo b_hud b_cnt t m'
         Hcore Hsym_mode Hsym_demo Hsym_hud Hsym_cnt Hmode Hdemo Hfc.
  destruct (op_lvl_init_or_update_calls_update_level lp m unused t m' (Vint Int.zero) Hcore Hfc)
    as (v_upd & Hupd & Hcast).
  apply fsc_sem_cast_to_tint_zero in Hcast; subst v_upd.
  pose proof (op_update_level_normal_calls_play_mode_normal lp m b_mode t m'
                Hcore Hsym_mode Hmode Hupd) as Hpmn.
  destruct (op_play_mode_normal_live_calls_area_update_objects lp m b_demo b_hud t m' (Vint Int.zero)
              Hcore Hsym_demo Hsym_hud Hdemo Hpmn)
    as (t1 & t2 & t3 & t4 & m1 & m2 & m3 & m4 & Hwa & Hciw & Hhud & Hauo & Ht).
  destruct (op_area_update_objects_exec lp m3 b_cnt t3 m4 Vundef Hcore Hsym_cnt Hauo)
    as (m3_cnt & Hcnt & Huo & _).
  exists t1, t2, t3, t4, m1, m2, m3, m3_cnt, m4.
  fsc_split_and; assumption.
Qed.

(* ======================================================================= *)
(* 3. FULL `ClightBigstep` Mario Behavior, 7-Group Dispatch & Automatic    *)
(*    Hitbox-Sync Discharge (`bhv_mario_update -> execute_mario_action ->  *)
(*    all 7 dispatchers -> mario_update_hitbox_and_cap_model ->            *)
(*    copy_mario_state_to_object`)                                         *)
(* ======================================================================= *)

(** **ZERO WIND FLOOR TYPES IN JRB (`jrb_all_1383_tris_no_wind_floor_type`)**:
    Across ALL 1,383 JRB triangles (1,219 static + 164 dynamic), 0 triangles
    have `SURFACE_HORIZONTAL_WIND (44)` or `SURFACE_VERTICAL_WIND (56)`. *)
Theorem jrb_all_1383_tris_no_wind_floor_type :
  forallb (fun t => negb (Z.eqb (t_type t) 44) && negb (Z.eqb (t_type t) 56))
          (jrb_all_1219_tris ++ JRBDynamicMesh.sliding_box_tris ++
           JRBDynamicMesh.floating_platform_tris ++ JRBDynamicMesh.ship3_tris) = true.
Proof. vm_compute. reflexivity. Qed.

(** **STRENGTHENED `eval_funcall` ON `object_list_processor.f_bhv_mario_update`**:
    Extends `OpFrameUpdate.op_bhv_mario_update_calls_execute_and_copy` by ALSO
    proving the exact intermediate `Mem.store Mint32` to
    `gCurrentObject->rawData.asS32[27]` (`b_obj@244`), giving exact
    `Mem.unchanged_on` framing between `execute_mario_action` and
    `copy_mario_state_to_object`! *)
Theorem op_bhv_mario_update_exec_store_copy :
  forall lp m b_cur b_obj t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_cur ->
    Mem.load Mptr m b_cur 0 = Some (Vptr b_obj Ptrofs.zero) ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal object_list_processor.f_bhv_mario_update) nil t m' vres ->
    exists t1 t2 t3 m1 m2 m3 pf v_copy,
      eval_funcall function_entry2 (globalenv lp) m
        (Internal mario.f_execute_mario_action) [Vptr b_obj Ptrofs.zero] t1 m1 pf /\
      (forall b_cur_after,
          Mem.load Mptr m1 b_cur 0 = Some (Vptr b_cur_after Ptrofs.zero) ->
          Mem.unchanged_on (fun b o => b <> b_cur_after \/ o < FSC_OBJ_PARTICLE_OFF \/ FSC_OBJ_PARTICLE_OFF + 4 <= o) m1 m2) /\
      eval_funcall function_entry2 (globalenv lp) m2
        (Internal object_list_processor.f_copy_mario_state_to_object) nil t2 m3 v_copy /\
      t = t1 ** t2 ** t3.
Proof.
  intros lp m b_cur b_obj t m' vres Hcore Hsym_cur Hcur Hfc.
  destruct (JRBLinkCore.jrb_core_resolves_execute_mario_action lp Hcore) as (b_exec & Hsym_exec & Hfp_exec).
  destruct (fsc_resolves_copy_mario_state_to_object lp Hcore) as (b_copy & Hsym_copy & Hfp_copy).
  pose proof (jrb_linked_core_has_frame_composition_cenv lp Hcore)
    as (_ & _ & _ & _ & _ & _ & _ & (co_oo & Hco_oo & Hsoo & Hfo_ord) & (co_or & Hco_or & Hsor & Hu_os32) & _).
  inv Hfc.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  unfold object_list_processor.f_bhv_mario_update in *.
  cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *.
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end.
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
  (* 1. _particleFlags = 0 *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
    eapply fsc_exec_seq_norm in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
    destruct H as (? & ? & ? & ? & Hs0 & Hrest & ->) end.
  apply fsc_exec_Sset_inv in Hs0 as (v0 & _ & Et0 & Em0 & _ & Ele0); subst.
  (* 2. particleFlags = execute_mario_action(gCurrentObject) *)
  eapply fsc_exec_seq_norm in Hrest;
    [| intros ? ? ? ? Hs;
       eapply fsc_exec_seq_norm in Hs; [| intros ? ? ? ? Hs1;
         eapply fsc_exec_seq_norm in Hs1; [| intros ? ? ? ? Hsg; inv Hsg; reflexivity ];
         destruct Hs1 as (? & ? & ? & ? & _ & Hsc & _); inv Hsc; reflexivity ];
       destruct Hs as (? & ? & ? & ? & _ & Hsp & _); inv Hsp; reflexivity ].
  destruct Hrest as (? & ? & ? & m_after_exec & Hexec_blk & Hafter_exec & ->).
  eapply fsc_exec_seq_norm in Hexec_blk;
    [| intros ? ? ? ? Hs1;
       eapply fsc_exec_seq_norm in Hs1; [| intros ? ? ? ? Hsg; inv Hsg; reflexivity ];
       destruct Hs1 as (? & ? & ? & ? & _ & Hsc & _); inv Hsc; reflexivity ].
  destruct Hexec_blk as (? & ? & ? & ? & Hgsc & Hspf & ->).
  eapply fsc_exec_seq_norm in Hgsc; [| intros ? ? ? ? Hsg; inv Hsg; reflexivity ].
  destruct Hgsc as (? & ? & ? & ? & Hsg & Hsc & ->).
  apply fsc_exec_Sset_inv in Hsg as (vc & Hevc & Etg & Emg & _ & Eleg); subst.
  eapply fsc_eval_global_load in Hevc; [| exact Hsym_cur | reflexivity ].
  rewrite Hcur in Hevc; inv Hevc.
  inv Hsc.
  match goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
    eapply fsc_eval_global_funct_eq in Hef; [| exact Hsym_exec | do 3 eexists; reflexivity ];
    subst vf end.
  match goal with Hff : Genv.find_funct _ _ = Some _ |- _ =>
    rewrite Hfp_exec in Hff; inv Hff end.
  match goal with Hcf : Cop.classify_fun _ = _ |- _ =>
    cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end.
  match goal with Hal : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ =>
    inv Hal;
    match goal with Hnil : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hnil end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      apply fsc_eval_temp_eq in Ht; rewrite PTree.gss in Ht; inv Ht end;
    match goal with Hsc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hsc; apply fsc_sem_cast_tptr_id in Hsc; subst end end.
  apply fsc_exec_Sset_inv in Hspf as (vpf & _ & Etp & Emp & _ & Elep); subst.
  (* 3. gCurrentObject->rawData.asS32[27] = particleFlags *)
  eapply fsc_exec_seq_norm in Hafter_exec;
    [| intros ? ? ? ? Hs;
       eapply fsc_exec_seq_norm in Hs; [| intros ? ? ? ? Hsg; inv Hsg; reflexivity ];
       destruct Hs as (? & ? & ? & ? & _ & Hasg & _); inv Hasg; reflexivity ].
  destruct Hafter_exec as (? & ? & ? & m_after_pf & Hst_blk & Htail & ->).
  eapply fsc_exec_seq_norm in Hst_blk; [| intros ? ? ? ? Hsg; inv Hsg; reflexivity ].
  destruct Hst_blk as (? & ? & ? & ? & Hsg2 & Hasg2 & ->).
  apply fsc_exec_Sset_inv in Hsg2 as (vc2 & Hevc2 & Etg2 & Emg2 & _ & Eleg2); subst.
  eapply fsc_eval_global_load in Hevc2; [| exact Hsym_cur | reflexivity ].
  inv Hasg2.
  lazymatch goal with Hal : assign_loc _ _ ?m_pre _ _ _ _ ?m_post |- _ =>
    assert (Hstore_framing :
      forall b_cur_after,
        Mem.load Mptr m_pre b_cur 0 = Some (Vptr b_cur_after Ptrofs.zero) ->
        Mem.unchanged_on (fun b o => b <> b_cur_after \/ o < FSC_OBJ_PARTICLE_OFF \/ FSC_OBJ_PARTICLE_OFF + 4 <= o) m_pre m_post)
      by (intros b_ca Hld_ca;
          rewrite Hld_ca in Hevc2; inv Hevc2;
          match goal with Hl : eval_lvalue _ _ _ _ (Ederef (Ebinop Oadd _ _ _) _) _ _ _ |- _ =>
            eapply fsc_eval_lvalue_rawdata_s32 in Hl;
              [| rewrite PTree.gss; reflexivity | exact Hco_oo | exact Hsoo | exact Hfo_ord
               | exact Hco_or | exact Hsor | exact Hu_os32 ];
            destruct Hl as [-> [-> ->]] end;
          cbn [typeof] in Hal;
          apply fsc_assign_by_value_inv with (chk := Mint32) in Hal; [| reflexivity ];
          change (Ptrofs.unsigned
            (Ptrofs.add
              (Ptrofs.add (Ptrofs.add Ptrofs.zero (Ptrofs.repr FSC_OBJ_RAWDATA_OFF)) (Ptrofs.repr 0))
              (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 27)))))
            with FSC_OBJ_PARTICLE_OFF in Hal;
          eapply fsc_store_unchanged_outside_range; [exact Hal |];
          cbn [size_chunk]; intros i Hi [Hne | [Hlo | Hhi]]; try lia; exact (Hne eq_refl)) end.
  (* 4. copy_mario_state_to_object() *)
  eapply fsc_exec_seq_norm in Htail; [| intros ? ? ? ? Hcc; inv Hcc; reflexivity ].
  destruct Htail as (t2 & t3 & le_cp & m_cp & Hcc & _ & ->).
  inv Hcc.
  match goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
    eapply fsc_eval_global_funct_eq in Hef; [| exact Hsym_copy | do 3 eexists; reflexivity ];
    subst vf end.
  match goal with Hff : Genv.find_funct _ _ = Some _ |- _ =>
    rewrite Hfp_copy in Hff; inv Hff end.
  match goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end.
  repeat rewrite E0_left in *; repeat rewrite E0_right in *.
  eexists. eexists. eexists. eexists. eexists. eexists. eexists. eexists.
  fsc_split_and.
  - eassumption.
  - exact Hstore_framing.
  - eassumption.
  - repeat rewrite Eapp_assoc. reflexivity.
Qed.

Local Definition s_disp_arm (t_gm t_ret fn_id : ident) : statement :=
  Ssequence
    (Ssequence
      (Sset t_gm (Evar mario._gMarioState (tptr (Tstruct mario._MarioState noattr))))
      (Scall (Some t_ret)
        (Evar fn_id
          (Tfunction ((tptr (Tstruct mario._MarioState noattr)) :: nil) tint cc_default))
        ((Etempvar t_gm (tptr (Tstruct mario._MarioState noattr))) :: nil)))
    (Sset mario._inLoop (Etempvar t_ret tint)).

Local Definition ls_execute_mario_action_switch : labeled_statements :=
  LScons (Some 0)   (Ssequence (s_disp_arm mario._t'37 mario._t'1 mario._mario_execute_stationary_action) Sbreak)
  (LScons (Some 64)  (Ssequence (s_disp_arm mario._t'36 mario._t'2 mario._mario_execute_moving_action) Sbreak)
  (LScons (Some 128) (Ssequence (s_disp_arm mario._t'35 mario._t'3 mario._mario_execute_airborne_action) Sbreak)
  (LScons (Some 192) (Ssequence (s_disp_arm mario._t'34 mario._t'4 mario._mario_execute_submerged_action) Sbreak)
  (LScons (Some 256) (Ssequence (s_disp_arm mario._t'33 mario._t'5 mario._mario_execute_cutscene_action) Sbreak)
  (LScons (Some 320) (Ssequence (s_disp_arm mario._t'32 mario._t'6 mario._mario_execute_automatic_action) Sbreak)
  (LScons (Some 384) (Ssequence (s_disp_arm mario._t'31 mario._t'7 mario._mario_execute_object_action) Sbreak)
  LSnil)))))).

(** Exact `while (inLoop)` body statement of `mario.f_execute_mario_action`
    pinned for direct 7-group operational dispatch. *)
Definition s_execute_mario_action_loop_body : statement :=
  (Ssequence
    (Sset mario._t'29 (Evar mario._gMarioState (tptr (Tstruct mario._MarioState noattr))))
    (Ssequence
      (Sset mario._t'30
        (Efield
          (Ederef (Etempvar mario._t'29 (tptr (Tstruct mario._MarioState noattr)))
            (Tstruct mario._MarioState noattr)) mario._action tuint))
      (Sswitch (Ebinop Oand (Etempvar mario._t'30 tuint)
                 (Econst_int (Int.repr 448) tint) tuint)
        ls_execute_mario_action_switch))).

Local Lemma fsc_sel_arm_0 :
  select_switch 0 ls_execute_mario_action_switch = ls_execute_mario_action_switch.
Proof. vm_compute. reflexivity. Qed.

Local Lemma fsc_sel_arm_64 :
  select_switch 64 ls_execute_mario_action_switch =
  LScons (Some 64) (Ssequence (s_disp_arm mario._t'36 mario._t'2 mario._mario_execute_moving_action) Sbreak)
  (LScons (Some 128) (Ssequence (s_disp_arm mario._t'35 mario._t'3 mario._mario_execute_airborne_action) Sbreak)
  (LScons (Some 192) (Ssequence (s_disp_arm mario._t'34 mario._t'4 mario._mario_execute_submerged_action) Sbreak)
  (LScons (Some 256) (Ssequence (s_disp_arm mario._t'33 mario._t'5 mario._mario_execute_cutscene_action) Sbreak)
  (LScons (Some 320) (Ssequence (s_disp_arm mario._t'32 mario._t'6 mario._mario_execute_automatic_action) Sbreak)
  (LScons (Some 384) (Ssequence (s_disp_arm mario._t'31 mario._t'7 mario._mario_execute_object_action) Sbreak)
  LSnil))))).
Proof. vm_compute. reflexivity. Qed.

Local Lemma fsc_sel_arm_128 :
  select_switch 128 ls_execute_mario_action_switch =
  LScons (Some 128) (Ssequence (s_disp_arm mario._t'35 mario._t'3 mario._mario_execute_airborne_action) Sbreak)
  (LScons (Some 192) (Ssequence (s_disp_arm mario._t'34 mario._t'4 mario._mario_execute_submerged_action) Sbreak)
  (LScons (Some 256) (Ssequence (s_disp_arm mario._t'33 mario._t'5 mario._mario_execute_cutscene_action) Sbreak)
  (LScons (Some 320) (Ssequence (s_disp_arm mario._t'32 mario._t'6 mario._mario_execute_automatic_action) Sbreak)
  (LScons (Some 384) (Ssequence (s_disp_arm mario._t'31 mario._t'7 mario._mario_execute_object_action) Sbreak)
  LSnil)))).
Proof. vm_compute. reflexivity. Qed.

Local Lemma fsc_sel_arm_192 :
  select_switch 192 ls_execute_mario_action_switch =
  LScons (Some 192) (Ssequence (s_disp_arm mario._t'34 mario._t'4 mario._mario_execute_submerged_action) Sbreak)
  (LScons (Some 256) (Ssequence (s_disp_arm mario._t'33 mario._t'5 mario._mario_execute_cutscene_action) Sbreak)
  (LScons (Some 320) (Ssequence (s_disp_arm mario._t'32 mario._t'6 mario._mario_execute_automatic_action) Sbreak)
  (LScons (Some 384) (Ssequence (s_disp_arm mario._t'31 mario._t'7 mario._mario_execute_object_action) Sbreak)
  LSnil))).
Proof. vm_compute. reflexivity. Qed.

Local Lemma fsc_sel_arm_256 :
  select_switch 256 ls_execute_mario_action_switch =
  LScons (Some 256) (Ssequence (s_disp_arm mario._t'33 mario._t'5 mario._mario_execute_cutscene_action) Sbreak)
  (LScons (Some 320) (Ssequence (s_disp_arm mario._t'32 mario._t'6 mario._mario_execute_automatic_action) Sbreak)
  (LScons (Some 384) (Ssequence (s_disp_arm mario._t'31 mario._t'7 mario._mario_execute_object_action) Sbreak)
  LSnil)).
Proof. vm_compute. reflexivity. Qed.

Local Lemma fsc_sel_arm_320 :
  select_switch 320 ls_execute_mario_action_switch =
  LScons (Some 320) (Ssequence (s_disp_arm mario._t'32 mario._t'6 mario._mario_execute_automatic_action) Sbreak)
  (LScons (Some 384) (Ssequence (s_disp_arm mario._t'31 mario._t'7 mario._mario_execute_object_action) Sbreak)
  LSnil).
Proof. vm_compute. reflexivity. Qed.

Local Lemma fsc_sel_arm_384 :
  select_switch 384 ls_execute_mario_action_switch =
  LScons (Some 384) (Ssequence (s_disp_arm mario._t'31 mario._t'7 mario._mario_execute_object_action) Sbreak)
  LSnil.
Proof. vm_compute. reflexivity. Qed.

(** Helper mapping each of the 7 exact SM64 action groups (`0, 64, 128,
    192, 256, 320, 384`) to its exact CompCert `Clight.function` dispatcher. *)
Definition f_dispatcher_for_group (grp : Z) : option Clight.function :=
  if Z.eqb grp 0   then Some mario_actions_stationary.f_mario_execute_stationary_action
  else if Z.eqb grp 64  then Some mario_actions_moving.f_mario_execute_moving_action
  else if Z.eqb grp 128 then Some mario_actions_airborne.f_mario_execute_airborne_action
  else if Z.eqb grp 192 then Some mario_actions_submerged.f_mario_execute_submerged_action
  else if Z.eqb grp 256 then Some mario_actions_cutscene.f_mario_execute_cutscene_action
  else if Z.eqb grp 320 then Some mario_actions_automatic.f_mario_execute_automatic_action
  else if Z.eqb grp 384 then Some mario_actions_object.f_mario_execute_object_action
  else None.

Lemma r_noa_action_group_in_7 :
  forall act : int,
    R_noA_JRB act ->
    let grp := Int.unsigned (Int.and act (Int.repr 448)) in
    (grp = 0 \/ grp = 64 \/ grp = 128 \/ grp = 192 \/ grp = 256 \/ grp = 320 \/ grp = 384) /\
    OpAll7Dispatchers.action_dispatches_to_audited (Int.unsigned act) = true.
Proof.
  intros act Hact grp.
  pose proof OpAll7Dispatchers.all_7_dispatchers_123_R_noA_closure
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hall).
  pose proof (proj1 (forallb_forall _ _) Hall (Int.unsigned act) Hact) as Haud.
  split; [| exact Haud].
  assert (Hgrp_eq : grp = Z.land (Int.unsigned act) 448).
  { assert (Hbd : forallb (fun a => (0 <=? Z.land a 448) && (Z.land a 448 <=? 448)) R_noA_JRB_list = true)
      by (vm_compute; reflexivity).
    pose proof (proj1 (forallb_forall _ _) Hbd (Int.unsigned act) Hact) as Hb.
    apply andb_true_iff in Hb as [Hlo Hhi].
    apply Z.leb_le in Hlo. apply Z.leb_le in Hhi.
    unfold grp, Int.and. change (Int.unsigned (Int.repr 448)) with 448.
    rewrite Int.unsigned_repr; [reflexivity | change Int.max_unsigned with 4294967295; lia]. }
  rewrite Hgrp_eq.
  assert (H7 : forallb (fun a =>
    (Z.land a 448 =? 0) || (Z.land a 448 =? 64) || (Z.land a 448 =? 128) ||
    (Z.land a 448 =? 192) || (Z.land a 448 =? 256) || (Z.land a 448 =? 320) ||
    (Z.land a 448 =? 384)) R_noA_JRB_list = true) by (vm_compute; reflexivity).
  pose proof (proj1 (forallb_forall _ _) H7 (Int.unsigned act) Hact) as Hd.
  repeat (apply orb_true_iff in Hd; destruct Hd as [Hd | Hd]);
    try (left; apply Z.eqb_eq; exact Hd);
    try (right; left; apply Z.eqb_eq; exact Hd);
    try (right; right; left; apply Z.eqb_eq; exact Hd);
    try (right; right; right; left; apply Z.eqb_eq; exact Hd);
    try (right; right; right; right; left; apply Z.eqb_eq; exact Hd);
    try (right; right; right; right; right; left; apply Z.eqb_eq; exact Hd);
    right; right; right; right; right; right; apply Z.eqb_eq; exact Hd.
Qed.

Local Ltac fsc_solve_dispatch_arm Hsym_gm Hgm Hsym_d Hfp_d Hsel :=
  let Hcs := fresh "Hcs" in
  let Hc1 := fresh "Hc1" in
  let Hset_il := fresh "Hset_il" in
  let Hs_gm2 := fresh "Hs_gm2" in
  let Hcall := fresh "Hcall" in
  let vgm2 := fresh "vgm2" in
  let Hev_gm2 := fresh "Hev_gm2" in
  let vil := fresh "vil" in
  let Hev_il := fresh "Hev_il" in
  lazymatch goal with Hsb : exec_stmt _ _ _ _ _ (seq_of_labeled_statement (select_switch _ _)) _ _ _ _ |- _ =>
    eapply fsc_exec_switch_arm_break in Hsb;
      [| exact Hsel
       | unfold s_disp_arm; intros ? ? ? ? Hc;
         eapply fsc_exec_seq_norm in Hc;
           [| intros ? ? ? ? Hca;
              eapply fsc_exec_seq_norm in Hca; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
              destruct Hca as (? & ? & ? & ? & _ & Hsc & _); inv Hsc; reflexivity ];
         destruct Hc as (? & ? & ? & ? & _ & Hs2 & _); inv Hs2; reflexivity ];
    destruct Hsb as [Hcs ->]
  end;
  unfold s_disp_arm in Hcs;
  eapply fsc_exec_seq_norm in Hcs;
    [| intros ? ? ? ? Hca;
       eapply fsc_exec_seq_norm in Hca; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
       destruct Hca as (? & ? & ? & ? & _ & Hsc & _); inv Hsc; reflexivity ];
  destruct Hcs as (? & ? & ? & ? & Hc1 & Hset_il & ->);
  eapply fsc_exec_seq_norm in Hc1; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
  destruct Hc1 as (? & ? & ? & ? & Hs_gm2 & Hcall & ->);
  apply fsc_exec_Sset_inv in Hs_gm2 as (vgm2 & Hev_gm2 & -> & -> & _ & ->);
  eapply fsc_eval_global_load in Hev_gm2; [| exact Hsym_gm | reflexivity ];
  rewrite Hgm in Hev_gm2; inv Hev_gm2;
  inv Hcall;
  match goal with Hef : eval_expr _ _ _ _ (Evar _ _) ?vf |- _ =>
    eapply fsc_eval_global_funct_eq in Hef; [| exact Hsym_d | do 3 eexists; reflexivity ];
    subst vf end;
  match goal with Hff : Genv.find_funct _ _ = Some _ |- _ =>
    rewrite Hfp_d in Hff; inv Hff end;
  match goal with Hcf : Cop.classify_fun _ = _ |- _ =>
    cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end;
  match goal with Hal : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ =>
    inv Hal;
    match goal with Hnil : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hnil end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      apply fsc_eval_temp_eq in Ht; rewrite PTree.gss in Ht; inv Ht end;
    match goal with Hsc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hsc; apply fsc_sem_cast_tptr_id in Hsc; subst end end;
  apply fsc_exec_Sset_inv in Hset_il as (vil & Hev_il & -> & -> & _ & ->);
  apply fsc_eval_temp_eq in Hev_il; cbn [set_opttemp] in Hev_il; rewrite PTree.gss in Hev_il; inv Hev_il;
  repeat rewrite E0_left in *; repeat rewrite E0_right in *;
  eexists; eexists; split; [reflexivity | split; [eassumption | split; [rewrite PTree.gss; reflexivity | reflexivity]]].

(** **OPERATIONAL 7-GROUP DISPATCHER SWITCH THEOREM (`op_execute_mario_action_switch_step`)**:
    In `globalenv lp` (`jrb_linked_core lp`), for ANY `act` in `R_noA_JRB`
    (all 123 reachable 0xA actions), executing ONE iteration of the
    `while (inLoop)` switch body (`s_execute_mario_action_loop_body`) MUST
    invoke the exact internal CompCert dispatcher `f_dispatcher_for_group (act & 448)`
    with argument `[Vptr b_ms Ptrofs.zero]`, set `_inLoop` to its return value,
    and target one of the 123 audited handlers (`OpAll7Dispatchers`)! *)
Theorem op_execute_mario_action_switch_step :
  forall lp le m b_gm b_ms act t le' m' out,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Mem.load Mptr m b_gm 0 = Some (Vptr b_ms Ptrofs.zero) ->
    Mem.load Mint32 m b_ms FSC_MS_ACTION_OFF = Some (Vint act) ->
    R_noA_JRB act ->
    exec_stmt function_entry2 (globalenv lp) empty_env le m
      s_execute_mario_action_loop_body t le' m' out ->
    let grp := Int.unsigned (Int.and act (Int.repr 448)) in
    OpAll7Dispatchers.action_dispatches_to_audited (Int.unsigned act) = true /\
    exists f_disp v_inloop,
      f_dispatcher_for_group grp = Some f_disp /\
      eval_funcall function_entry2 (globalenv lp) m
        (Internal f_disp) [Vptr b_ms Ptrofs.zero] t m' v_inloop /\
      le' ! mario._inLoop = Some v_inloop /\
      out = Out_normal.
Proof.
  intros lp le m b_gm b_ms act t le' m' out Hcore Hsym_gm Hgm Hact Hra Hexec grp.
  destruct (r_noa_action_group_in_7 act Hra) as [Hgrp7 Haud].
  split; [exact Haud |].
  pose proof (jrb_linked_core_has_frame_composition_cenv lp Hcore)
    as ((co_ms & Hco_ms & Hsms & _ & Hfo_act & _ & _) & _).
  unfold s_execute_mario_action_loop_body in Hexec.
  eapply fsc_exec_seq_norm in Hexec; [| intros ? ? ? ? Hs; inv Hs; reflexivity ].
  destruct Hexec as (? & ? & ? & ? & Hs_gm & Hrest1 & ->).
  apply fsc_exec_Sset_inv in Hs_gm as (vgm & Hev_gm & -> & -> & _ & ->).
  eapply fsc_eval_global_load in Hev_gm; [| exact Hsym_gm | reflexivity ].
  rewrite Hgm in Hev_gm; inv Hev_gm.
  eapply fsc_exec_seq_norm in Hrest1; [| intros ? ? ? ? Hs; inv Hs; reflexivity ].
  destruct Hrest1 as (? & ? & ? & ? & Hs_act & Hsw & ->).
  apply fsc_exec_Sset_inv in Hs_act as (vact & Hev_act & -> & -> & _ & ->).
  eapply fsc_eval_ptr_field_load in Hev_act;
    [| rewrite PTree.gss; reflexivity | exact Hco_ms | exact Hsms | exact Hfo_act | reflexivity ].
  change (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr FSC_MS_ACTION_OFF)))
    with FSC_MS_ACTION_OFF in Hev_act.
  rewrite Hact in Hev_act; inv Hev_act.
  inv Hsw.
  match goal with Hev : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ =>
    inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      apply fsc_eval_temp_eq in Ht; rewrite PTree.gss in Ht; inv Ht end;
    match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
      apply fsc_eval_const_int_eq in Hc; subst end;
    match goal with Hbo : Cop.sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hbo; apply fsc_sem_and_u32_inv in Hbo; subst end end.
  match goal with Hsa : Cop.sem_switch_arg _ _ = Some _ |- _ =>
    cbn [typeof] in Hsa; apply fsc_sem_switch_arg_u32 in Hsa; subst end.
  unfold grp in Hgrp7 |- *.
  destruct Hgrp7 as [Eg | [Eg | [Eg | [Eg | [Eg | [Eg | Eg]]]]]]; rewrite Eg in *.
  - destruct (JRBLinkCore.jrb_core_resolves_dispatch_stationary lp Hcore) as (? & Hsd & Hfpd).
    fsc_solve_dispatch_arm Hsym_gm Hgm Hsd Hfpd fsc_sel_arm_0.
  - destruct (JRBLinkCore.jrb_core_resolves_dispatch_moving lp Hcore) as (? & Hsd & Hfpd).
    fsc_solve_dispatch_arm Hsym_gm Hgm Hsd Hfpd fsc_sel_arm_64.
  - destruct (JRBLinkCore.jrb_core_resolves_dispatch_airborne lp Hcore) as (? & Hsd & Hfpd).
    fsc_solve_dispatch_arm Hsym_gm Hgm Hsd Hfpd fsc_sel_arm_128.
  - destruct (JRBLinkCore.jrb_core_resolves_dispatch_submerged lp Hcore) as (? & Hsd & Hfpd).
    fsc_solve_dispatch_arm Hsym_gm Hgm Hsd Hfpd fsc_sel_arm_192.
  - destruct (JRBLinkCore.jrb_core_resolves_dispatch_cutscene lp Hcore) as (? & Hsd & Hfpd).
    fsc_solve_dispatch_arm Hsym_gm Hgm Hsd Hfpd fsc_sel_arm_256.
  - destruct (JRBLinkCore.jrb_core_resolves_dispatch_automatic lp Hcore) as (? & Hsd & Hfpd).
    fsc_solve_dispatch_arm Hsym_gm Hgm Hsd Hfpd fsc_sel_arm_320.
  - destruct (JRBLinkCore.jrb_core_resolves_dispatch_object lp Hcore) as (? & Hsd & Hfpd).
    fsc_solve_dispatch_arm Hsym_gm Hgm Hsd Hfpd fsc_sel_arm_384.
Qed.

(** Helper: `f_execute_mario_action` post-`mario_update_hitbox_and_cap_model`
    tail: skips both wind `if`s when `floor->type <> 44` and `<> 56`
    (guaranteed across all 1,383 JRB tris), calls `play_infinite_stairs_music`,
    stores `0` into `gMarioState->marioObj->rawData.asS32[43]` (`b_obj@308`),
    and returns `gMarioState->particleFlags`. *)
Definition s_execute_mario_action_post_hitbox : statement :=
  (Ssequence
    (Ssequence
      (Sset mario._t'17 (Evar mario._gMarioState (tptr (Tstruct mario._MarioState noattr))))
      (Ssequence
        (Sset mario._t'18
          (Efield (Ederef (Etempvar mario._t'17 (tptr (Tstruct mario._MarioState noattr)))
                    (Tstruct mario._MarioState noattr)) mario._floor (tptr (Tstruct mario._Surface noattr))))
        (Ssequence
          (Sset mario._t'19
            (Efield (Ederef (Etempvar mario._t'18 (tptr (Tstruct mario._Surface noattr)))
                      (Tstruct mario._Surface noattr)) mario._type tshort))
          (Sifthenelse (Ebinop Oeq (Etempvar mario._t'19 tshort) (Econst_int (Int.repr 44) tint) tint)
            (Ssequence
              (Sset mario._t'20 (Evar mario._gMarioState (tptr (Tstruct mario._MarioState noattr))))
              (Ssequence
                (Sset mario._t'21
                  (Efield (Ederef (Etempvar mario._t'20 (tptr (Tstruct mario._MarioState noattr)))
                            (Tstruct mario._MarioState noattr)) mario._floor (tptr (Tstruct mario._Surface noattr))))
                (Ssequence
                  (Sset mario._t'22
                    (Efield (Ederef (Etempvar mario._t'21 (tptr (Tstruct mario._Surface noattr)))
                              (Tstruct mario._Surface noattr)) mario._force tshort))
                  (Scall None
                    (Evar mario._spawn_wind_particles (Tfunction (tshort :: tshort :: nil) tvoid cc_default))
                    ((Econst_int (Int.repr 0) tint) ::
                     (Ebinop Oshl (Etempvar mario._t'22 tshort) (Econst_int (Int.repr 8) tint) tint) :: nil)))))
            Sskip))))
    (Ssequence
      (Ssequence
        (Sset mario._t'14 (Evar mario._gMarioState (tptr (Tstruct mario._MarioState noattr))))
        (Ssequence
          (Sset mario._t'15
            (Efield (Ederef (Etempvar mario._t'14 (tptr (Tstruct mario._MarioState noattr)))
                      (Tstruct mario._MarioState noattr)) mario._floor (tptr (Tstruct mario._Surface noattr))))
          (Ssequence
            (Sset mario._t'16
              (Efield (Ederef (Etempvar mario._t'15 (tptr (Tstruct mario._Surface noattr)))
                        (Tstruct mario._Surface noattr)) mario._type tshort))
            (Sifthenelse (Ebinop Oeq (Etempvar mario._t'16 tshort) (Econst_int (Int.repr 56) tint) tint)
              (Scall None
                (Evar mario._spawn_wind_particles (Tfunction (tshort :: tshort :: nil) tvoid cc_default))
                ((Econst_int (Int.repr 1) tint) :: (Econst_int (Int.repr 0) tint) :: nil))
              Sskip))))
      (Ssequence
        (Scall None (Evar mario._play_infinite_stairs_music (Tfunction nil tvoid cc_default)) nil)
        (Ssequence
          (Ssequence
            (Sset mario._t'12 (Evar mario._gMarioState (tptr (Tstruct mario._MarioState noattr))))
            (Ssequence
              (Sset mario._t'13
                (Efield (Ederef (Etempvar mario._t'12 (tptr (Tstruct mario._MarioState noattr)))
                          (Tstruct mario._MarioState noattr)) mario._marioObj (tptr (Tstruct mario._Object noattr))))
              (Sassign
                (Ederef
                  (Ebinop Oadd
                    (Efield
                      (Efield
                        (Ederef (Etempvar mario._t'13 (tptr (Tstruct mario._Object noattr)))
                          (Tstruct mario._Object noattr)) mario._rawData (Tunion mario.__727 noattr))
                      mario._asS32 (tarray tint 80))
                    (Econst_int (Int.repr 43) tint) (tptr tint)) tint)
                (Econst_int (Int.repr 0) tint))))
          (Ssequence
            (Sset mario._t'10 (Evar mario._gMarioState (tptr (Tstruct mario._MarioState noattr))))
            (Ssequence
              (Sset mario._t'11
                (Efield (Ederef (Etempvar mario._t'10 (tptr (Tstruct mario._MarioState noattr)))
                          (Tstruct mario._MarioState noattr)) mario._particleFlags tuint))
              (Sreturn (Some (Etempvar mario._t'11 tuint))))))))).

Local Lemma fsc_wind_check_skips :
  forall lp le m b_gm b_ms b_fl ty_i t1 t2 t3 wind_ty then_s tr le' m' out,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Mem.load Mptr m b_gm 0 = Some (Vptr b_ms Ptrofs.zero) ->
    Mem.load Mptr m b_ms FSC_MS_FLOOR_OFF = Some (Vptr b_fl Ptrofs.zero) ->
    Mem.load Mint16signed m b_fl FSC_SURF_TYPE_OFF = Some (Vint ty_i) ->
    Int.eq ty_i (Int.repr wind_ty) = false ->
    exec_stmt function_entry2 (globalenv lp) empty_env le m
      (Ssequence
        (Sset t1 (Evar mario._gMarioState (tptr (Tstruct mario._MarioState noattr))))
        (Ssequence
          (Sset t2
            (Efield (Ederef (Etempvar t1 (tptr (Tstruct mario._MarioState noattr)))
                      (Tstruct mario._MarioState noattr)) mario._floor (tptr (Tstruct mario._Surface noattr))))
          (Ssequence
            (Sset t3
              (Efield (Ederef (Etempvar t2 (tptr (Tstruct mario._Surface noattr)))
                        (Tstruct mario._Surface noattr)) mario._type tshort))
            (Sifthenelse (Ebinop Oeq (Etempvar t3 tshort) (Econst_int (Int.repr wind_ty) tint) tint)
              then_s Sskip))))
      tr le' m' out ->
    tr = E0 /\ m' = m /\ out = Out_normal.
Proof.
  intros lp le m b_gm b_ms b_fl ty_i t1 t2 t3 wind_ty then_s tr le' m' out
         Hcore Hsym_gm Hgm Hfl Hty Hneq Hexec.
  pose proof (jrb_linked_core_has_frame_composition_cenv lp Hcore)
    as ((co_ms & Hco_ms & Hsms & _ & _ & Hfo_fl & _) & (co_sf & Hco_sf & Hssf & Hfo_ty) & _).
  eapply fsc_exec_seq_norm in Hexec; [| intros ? ? ? ? Hs; inv Hs; reflexivity ].
  destruct Hexec as (? & ? & ? & ? & Hs1 & Hrest1 & ->).
  apply fsc_exec_Sset_inv in Hs1 as (? & Hev1 & -> & -> & _ & ->).
  eapply fsc_eval_global_load in Hev1; [| exact Hsym_gm | reflexivity ].
  rewrite Hgm in Hev1; inv Hev1.
  eapply fsc_exec_seq_norm in Hrest1; [| intros ? ? ? ? Hs; inv Hs; reflexivity ].
  destruct Hrest1 as (? & ? & ? & ? & Hs2 & Hrest2 & ->).
  apply fsc_exec_Sset_inv in Hs2 as (? & Hev2 & -> & -> & _ & ->).
  eapply fsc_eval_ptr_field_load in Hev2;
    [| rewrite PTree.gss; reflexivity | exact Hco_ms | exact Hsms | exact Hfo_fl | reflexivity ].
  change (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr FSC_MS_FLOOR_OFF)))
    with FSC_MS_FLOOR_OFF in Hev2.
  rewrite Hfl in Hev2; inv Hev2.
  eapply fsc_exec_seq_norm in Hrest2; [| intros ? ? ? ? Hs; inv Hs; reflexivity ].
  destruct Hrest2 as (? & ? & ? & ? & Hs3 & Hif & ->).
  apply fsc_exec_Sset_inv in Hs3 as (? & Hev3 & -> & -> & _ & ->).
  eapply fsc_eval_ptr_field_load in Hev3;
    [| rewrite PTree.gss; reflexivity | exact Hco_sf | exact Hssf | exact Hfo_ty | reflexivity ].
  change (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr FSC_SURF_TYPE_OFF)))
    with FSC_SURF_TYPE_OFF in Hev3.
  rewrite Hty in Hev3; inv Hev3.
  inv Hif.
  match goal with Hev : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ =>
    inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      apply fsc_eval_temp_eq in Ht; rewrite PTree.gss in Ht; inv Ht end;
    match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
      apply fsc_eval_const_int_eq in Hc; subst end;
    match goal with Hbo : Cop.sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hbo; apply fsc_sem_eq_s16_inv in Hbo;
      rewrite Hneq in Hbo; cbn [Val.of_bool Vfalse] in Hbo; subst end end.
  match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hbv; apply fsc_bool_val_int_inv in Hbv; [| left; reflexivity ];
    rewrite Int.eq_true in Hbv; cbn in Hbv; subst end.
  match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
  repeat rewrite E0_left in *. auto.
Qed.

Local Lemma fsc_exec_post_hitbox_tail :
  forall lp le m_hb b_gm b_ms b_obj b_fl ty_i tr le' m' out,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Mem.load Mptr m_hb b_gm 0 = Some (Vptr b_ms Ptrofs.zero) ->
    Mem.load Mptr m_hb b_ms FSC_MS_FLOOR_OFF = Some (Vptr b_fl Ptrofs.zero) ->
    Mem.load Mint16signed m_hb b_fl FSC_SURF_TYPE_OFF = Some (Vint ty_i) ->
    Int.eq ty_i (Int.repr 44) = false ->
    Int.eq ty_i (Int.repr 56) = false ->
    exec_stmt function_entry2 (globalenv lp) empty_env le m_hb
      s_execute_mario_action_post_hitbox tr le' m' out ->
    exists fd_mus v_mus m_mus,
      eval_funcall function_entry2 (globalenv lp) m_hb fd_mus nil tr m_mus v_mus /\
      (Mem.load Mptr m_mus b_gm 0 = Some (Vptr b_ms Ptrofs.zero) ->
       Mem.load Mptr m_mus b_ms FSC_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero) ->
       Mem.unchanged_on
         (fun b o => b <> b_obj \/ o < FSC_OBJ_INTERACT_OFF \/ FSC_OBJ_INTERACT_OFF + 4 <= o)
         m_mus m').
Proof.
  intros lp le m_hb b_gm b_ms b_obj b_fl ty_i tr le' m' out
         Hcore Hsym_gm Hgm Hfl Hty Hne44 Hne56 Hexec.
  pose proof (jrb_linked_core_has_frame_composition_cenv lp Hcore)
    as ((co_ms & Hco_ms & Hsms & _ & _ & _ & Hfo_mo) & _ &
        (co_obj & Hco_obj & Hsobj & _ & Hfo_rd) & _ & _ & _ &
        (co_raw & Hco_raw & Hsraw & Hu_s32) & _).
  unfold s_execute_mario_action_post_hitbox in Hexec.
  (* 1. Horizontal wind check (44) skipped *)
  eapply fsc_exec_seq_norm in Hexec;
    [| intros ? ? ? ? Hw1;
       pose proof (fsc_wind_check_skips lp le m_hb b_gm b_ms b_fl ty_i _ _ _ 44 _ _ _ _ _
                     Hcore Hsym_gm Hgm Hfl Hty Hne44 Hw1) as (_ & _ & Ho); exact Ho ].
  destruct Hexec as (? & ? & ? & ? & Hw1 & Hrest1 & ->).
  pose proof (fsc_wind_check_skips lp le m_hb b_gm b_ms b_fl ty_i _ _ _ 44 _ _ _ _ _
                Hcore Hsym_gm Hgm Hfl Hty Hne44 Hw1) as (-> & -> & _).
  (* 2. Vertical wind check (56) skipped *)
  eapply fsc_exec_seq_norm in Hrest1;
    [| intros ? ? ? ? Hw2;
       pose proof (fsc_wind_check_skips lp _ m_hb b_gm b_ms b_fl ty_i _ _ _ 56 _ _ _ _ _
                     Hcore Hsym_gm Hgm Hfl Hty Hne56 Hw2) as (_ & _ & Ho); exact Ho ].
  destruct Hrest1 as (? & ? & ? & ? & Hw2 & Hrest2 & ->).
  pose proof (fsc_wind_check_skips lp _ m_hb b_gm b_ms b_fl ty_i _ _ _ 56 _ _ _ _ _
                Hcore Hsym_gm Hgm Hfl Hty Hne56 Hw2) as (-> & -> & _).
  (* 3. play_infinite_stairs_music() *)
  eapply fsc_exec_seq_norm in Hrest2; [| intros ? ? ? ? Hc; inv Hc; reflexivity ].
  destruct Hrest2 as (t_mus & t_after & le_mus & m_mus & Hmus & Hrest3 & ->).
  inv Hmus.
  match goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end.
  (* 4. gMarioState->marioObj->rawData.asS32[43] = 0 *)
  eapply fsc_exec_seq_norm in Hrest3;
    [| intros ? ? ? ? Hst;
       eapply fsc_exec_seq_norm in Hst; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
       destruct Hst as (? & ? & ? & ? & _ & Hst2 & _);
       eapply fsc_exec_seq_norm in Hst2; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
       destruct Hst2 as (? & ? & ? & ? & _ & Hasg & _); inv Hasg; reflexivity ].
  destruct Hrest3 as (t_st & t_ret & le_st & m_st & Hst_blk & Hret_blk & ->).
  eapply fsc_exec_seq_norm in Hst_blk; [| intros ? ? ? ? Hs; inv Hs; reflexivity ].
  destruct Hst_blk as (? & ? & ? & ? & Hs_gm & Hst2 & ->).
  eapply fsc_exec_seq_norm in Hst2; [| intros ? ? ? ? Hs; inv Hs; reflexivity ].
  destruct Hst2 as (? & ? & ? & ? & Hs_mo & Hasg & ->).
  apply fsc_exec_Sset_inv in Hs_gm as (vgm & Hev_gm & -> & -> & _ & ->).
  apply fsc_exec_Sset_inv in Hs_mo as (vmo & Hev_mo & -> & -> & _ & ->).
  inv Hasg.
  (* 5. return gMarioState->particleFlags (does not modify memory) *)
  assert (Hret_pure : t_ret = E0 /\ m' = m_st).
  { eapply fsc_exec_seq_norm in Hret_blk; [| intros ? ? ? ? Hs; inv Hs; reflexivity ].
    destruct Hret_blk as (? & ? & ? & ? & Hs_a & Hret2 & ->).
    inv Hs_a.
    eapply fsc_exec_seq_norm in Hret2; [| intros ? ? ? ? Hs; inv Hs; reflexivity ].
    destruct Hret2 as (? & ? & ? & ? & Hs_b & Hret3 & ->).
    inv Hs_b. inv Hret3. auto. }
  destruct Hret_pure as [-> ->].
  repeat rewrite E0_left in *; repeat rewrite E0_right in *.
  eexists; eexists; exists m_mus. split; [eassumption |].
  intros Hgm_m Hmo_m.
  eapply fsc_eval_global_load in Hev_gm; [| exact Hsym_gm | reflexivity ].
  rewrite Hgm_m in Hev_gm; inv Hev_gm.
  eapply fsc_eval_ptr_field_load in Hev_mo;
    [| rewrite PTree.gss; reflexivity | exact Hco_ms | exact Hsms | exact Hfo_mo | reflexivity ].
  change (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr FSC_MS_MARIOOBJ_OFF)))
    with FSC_MS_MARIOOBJ_OFF in Hev_mo.
  rewrite Hmo_m in Hev_mo; inv Hev_mo.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef (Ebinop Oadd _ _ _) _) _ _ _ |- _ =>
    eapply fsc_eval_lvalue_rawdata_s32 in Hl;
      [| rewrite PTree.gss; reflexivity | exact Hco_obj | exact Hsobj | exact Hfo_rd
       | exact Hco_raw | exact Hsraw | exact Hu_s32 ];
    destruct Hl as [-> [-> ->]] end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal;
    apply fsc_assign_by_value_inv with (chk := Mint32) in Hal; [| reflexivity ];
    change (Ptrofs.unsigned
      (Ptrofs.add
        (Ptrofs.add (Ptrofs.add Ptrofs.zero (Ptrofs.repr FSC_OBJ_RAWDATA_OFF)) (Ptrofs.repr 0))
        (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 43)))))
      with FSC_OBJ_INTERACT_OFF in Hal;
    eapply fsc_store_unchanged_outside_range; [exact Hal |];
    cbn [size_chunk]; intros i Hi [Hne | [Hlo | Hhi]]; try lia; exact (Hne eq_refl) end.
Qed.

(** Helper: `f_execute_mario_action` call-step inversion for
    `Ssequence (Sset t_gm (Evar _gMarioState _)) (Scall None (Evar fn _) [t_gm])`. *)
Local Lemma fsc_exec_mario_void_call_step :
  forall lp le m b_gm fn_id f_fn t_gm t le' m' out,
    t_gm <> mario._inLoop ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    JRBLinkCore.resolves_lp lp fn_id (Internal f_fn) ->
    exec_stmt function_entry2 (globalenv lp) empty_env le m
      (Ssequence
        (Sset t_gm (Evar mario._gMarioState (tptr (Tstruct mario._MarioState noattr))))
        (Scall None
          (Evar fn_id (Tfunction ((tptr (Tstruct mario._MarioState noattr)) :: nil) tvoid cc_default))
          ((Etempvar t_gm (tptr (Tstruct mario._MarioState noattr))) :: nil)))
      t le' m' out ->
    exists v_ms v_res,
      Mem.load Mptr m b_gm 0 = Some v_ms /\
      eval_funcall function_entry2 (globalenv lp) m (Internal f_fn) [v_ms] t m' v_res /\
      le' ! mario._inLoop = le ! mario._inLoop /\
      out = Out_normal.
Proof.
  intros lp le m b_gm fn_id f_fn t_gm t le' m' out Hne Hsym_gm (bf & Hsym_f & Hfp_f) Hexec.
  eapply fsc_exec_seq_norm in Hexec; [| intros ? ? ? ? Hs; inv Hs; reflexivity ].
  destruct Hexec as (? & ? & ? & ? & Hs_gm & Hcall & ->).
  apply fsc_exec_Sset_inv in Hs_gm as (vms & Hev_gm & -> & -> & _ & ->).
  eapply fsc_eval_global_load in Hev_gm; [| exact Hsym_gm | reflexivity ].
  inv Hcall.
  match goal with Hef : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
    eapply fsc_eval_global_funct_eq in Hef; [| exact Hsym_f | do 3 eexists; reflexivity ];
    subst vf end.
  match goal with Hff : Genv.find_funct _ _ = Some _ |- _ =>
    rewrite Hfp_f in Hff; inv Hff end.
  match goal with Hcf : Cop.classify_fun _ = _ |- _ =>
    cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end.
  match goal with Hal : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ =>
    inv Hal;
    match goal with Hnil : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hnil end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      apply fsc_eval_temp_eq in Ht; rewrite PTree.gss in Ht; inv Ht end;
    match goal with Hsc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hsc; apply fsc_sem_cast_tptr_id in Hsc; subst end end.
  rewrite E0_left. cbn [set_opttemp].
  eexists; eexists; repeat split; try eassumption.
  rewrite PTree.gso by exact (not_eq_sym Hne). reflexivity.
Qed.

Local Ltac fsc_step_mcall Hseq Hsym_gm Hres :=
  eapply fsc_exec_seq_norm in Hseq;
    [| intros ? ? ? ? Hstep;
       eapply fsc_exec_seq_norm in Hstep; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
       destruct Hstep as (? & ? & ? & ? & _ & Hc & _); inv Hc; reflexivity ];
  destruct Hseq as (? & ? & ? & ? & Hmc & Hseq & ->);
  eapply fsc_exec_mario_void_call_step in Hmc; [| discriminate | exact Hsym_gm | exact Hres ];
  destruct Hmc as (? & ? & ? & ? & ? & _).

Local Lemma fsc_loop_body_no_return :
  fsc_has_return s_execute_mario_action_loop_body = false.
Proof. vm_compute. reflexivity. Qed.

(** **FULL OPERATIONAL `eval_funcall` PIPELINE ON `mario.f_execute_mario_action`**:
    In `globalenv lp` (`jrb_linked_core lp`), for ANY terminating call
    `mario.f_execute_mario_action(o)` with active Mario (`gMarioState->action <> 0`),
    either `gMarioState->floor == NULL` after `mario_process_interactions` (early
    `return 0`), OR the execution MUST step through the ENTIRE exact pipeline:
      `mario_reset_bodystate` -> `update_mario_inputs` ->
      `mario_handle_special_floors` -> `mario_process_interactions` ->
      `while (inLoop)` 7-group dispatcher loop (`s_execute_mario_action_loop_body`) ->
      `sink_mario_in_quicksand` -> `squish_mario_model` ->
      `set_submerged_cam_preset_and_spawn_bubbles` -> `update_mario_health` ->
      `update_mario_info_for_cam` -> `mario_update_hitbox_and_cap_model` ->
      `s_execute_mario_action_post_hitbox`! *)
Theorem op_execute_mario_action_full_pipeline_exec :
  forall lp m b_gm b_ms act obj_arg t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Mem.load Mptr m b_gm 0 = Some (Vptr b_ms Ptrofs.zero) ->
    Mem.load Mint32 m b_ms FSC_MS_ACTION_OFF = Some (Vint act) ->
    Int.eq act Int.zero = false ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal mario.f_execute_mario_action) [obj_arg] t m' vres ->
    exists m_vis m_rb m_inp m_sf m_int t_rb t_inp t_sf t_int
           v_ms1 v_ms2 v_ms3 v_ms4 vr1 vr2 vr3 vr4,
      eval_funcall function_entry2 (globalenv lp) m_vis
        (Internal mario.f_mario_reset_bodystate) [v_ms1] t_rb m_rb vr1 /\
      eval_funcall function_entry2 (globalenv lp) m_rb
        (Internal mario.f_update_mario_inputs) [v_ms2] t_inp m_inp vr2 /\
      eval_funcall function_entry2 (globalenv lp) m_inp
        (Internal interaction.f_mario_handle_special_floors) [v_ms3] t_sf m_sf vr3 /\
      eval_funcall function_entry2 (globalenv lp) m_sf
        (Internal interaction.f_mario_process_interactions) [v_ms4] t_int m_int vr4 /\
      ( (* Branch A: floor == NULL -> early return 0 *)
        (m' = m_int /\ vres = Vint Int.zero /\ t = t_rb ** t_inp ** t_sf ** t_int)
        \/
        (* Branch B: floor != NULL -> full 7-group loop + post-loop + hitbox update + post-hitbox tail *)
        exists le_pre le_post le_hb le_end out_end
               m_loop m_qs m_sq m_cam m_hlth m_info m_hb
               t_loop t_qs t_sq t_cam t_hlth t_info t_hb t_tail
               v_ms5 v_ms6 v_ms7 v_ms8 v_ms9 v_ms10 vr5 vr6 vr7 vr8 vr9 vr10,
          le_pre ! mario._inLoop = Some (Vint Int.one) /\
          exec_stmt function_entry2 (globalenv lp) empty_env le_pre m_int
            (Swhile (Etempvar mario._inLoop tint) s_execute_mario_action_loop_body)
            t_loop le_post m_loop Out_normal /\
          eval_funcall function_entry2 (globalenv lp) m_loop
            (Internal mario.f_sink_mario_in_quicksand) [v_ms5] t_qs m_qs vr5 /\
          eval_funcall function_entry2 (globalenv lp) m_qs
            (Internal mario.f_squish_mario_model) [v_ms6] t_sq m_sq vr6 /\
          eval_funcall function_entry2 (globalenv lp) m_sq
            (Internal mario.f_set_submerged_cam_preset_and_spawn_bubbles) [v_ms7] t_cam m_cam vr7 /\
          eval_funcall function_entry2 (globalenv lp) m_cam
            (Internal mario.f_update_mario_health) [v_ms8] t_hlth m_hlth vr8 /\
          eval_funcall function_entry2 (globalenv lp) m_hlth
            (Internal mario.f_update_mario_info_for_cam) [v_ms9] t_info m_info vr9 /\
          Mem.load Mptr m_info b_gm 0 = Some v_ms10 /\
          eval_funcall function_entry2 (globalenv lp) m_info
            (Internal mario.f_mario_update_hitbox_and_cap_model) [v_ms10] t_hb m_hb vr10 /\
          exec_stmt function_entry2 (globalenv lp) empty_env le_hb m_hb
            s_execute_mario_action_post_hitbox t_tail le_end m' out_end ).
Proof.
  intros lp m b_gm b_ms act obj_arg t m' vres Hcore Hsym_gm Hgm Hact Hne0 Hfc.
  pose proof (jrb_linked_core_has_frame_composition_cenv lp Hcore)
    as ((co_ms & Hco_ms & Hsms & _ & Hfo_act & _ & _) & _).
  inv Hfc.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  unfold mario.f_execute_mario_action in *.
  cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *.
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end.
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
  (* 1. _inLoop = 1 *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
    eapply fsc_exec_seq_norm in H; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
    destruct H as (? & ? & ? & ? & Hs_il & Hrest0 & ->) end.
  apply fsc_exec_Sset_inv in Hs_il as (vil & Hev_il & Et_il & Em_il & _ & Ele_il); subst.
  apply fsc_eval_const_int_eq in Hev_il; subst vil.
  (* 2. Since action <> 0, the if-body ALWAYS returns via Out_return *)
  inv Hrest0.
  { exfalso.
    match goal with Hb : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'8 _) _) _ _ _ Out_normal |- _ =>
      eapply fsc_exec_seq_norm in Hb; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
      destruct Hb as (? & ? & ? & ? & Hs8 & Hb1 & _);
      apply fsc_exec_Sset_inv in Hs8 as (? & Hev8 & _ & Em8 & _ & Ele8); subst;
      eapply fsc_eval_global_load in Hev8; [| exact Hsym_gm | reflexivity ];
      rewrite Hgm in Hev8; inv Hev8;
      eapply fsc_exec_seq_norm in Hb1; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
      destruct Hb1 as (? & ? & ? & ? & Hs9 & Hif & _);
      apply fsc_exec_Sset_inv in Hs9 as (? & Hev9 & _ & Em9 & _ & Ele9); subst;
      eapply fsc_eval_ptr_field_load in Hev9;
        [| rewrite PTree.gss; reflexivity | exact Hco_ms | exact Hsms | exact Hfo_act | reflexivity ];
      change (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr FSC_MS_ACTION_OFF)))
        with FSC_MS_ACTION_OFF in Hev9;
      rewrite Hact in Hev9; inv Hev9;
      inv Hif;
      match goal with Hevc : eval_expr _ _ _ _ (Etempvar mario._t'9 _) _ |- _ =>
        apply fsc_eval_temp_eq in Hevc; rewrite PTree.gss in Hevc; inv Hevc end;
      match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hbv; apply fsc_bool_val_int_inv in Hbv; [| right; reflexivity ];
        rewrite Hne0 in Hbv; cbn in Hbv; subst end;
      match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ Out_normal |- _ =>
        repeat (apply fsc_sseq_r_out_normal in Hq; destruct Hq as (? & ? & ? & Hq));
        inv Hq end
    end. }
  (* Invert _t'8 = gMarioState; _t'9 = _t'8->action; if (_t'9) { body } *)
  match goal with Hif_blk : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'8 _) _) _ _ _ _ |- _ =>
    eapply fsc_exec_seq_norm in Hif_blk; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
    destruct Hif_blk as (? & ? & ? & ? & Hs8 & Hif1 & ->) end.
  apply fsc_exec_Sset_inv in Hs8 as (? & Hev8 & Et8 & Em8 & _ & Ele8); subst.
  eapply fsc_eval_global_load in Hev8; [| exact Hsym_gm | reflexivity ].
  rewrite Hgm in Hev8; inv Hev8.
  eapply fsc_exec_seq_norm in Hif1; [| intros ? ? ? ? Hs; inv Hs; reflexivity ].
  destruct Hif1 as (? & ? & ? & ? & Hs9 & Hif2 & ->).
  apply fsc_exec_Sset_inv in Hs9 as (? & Hev9 & Et9 & Em9 & _ & Ele9); subst.
  eapply fsc_eval_ptr_field_load in Hev9;
    [| rewrite PTree.gss; reflexivity | exact Hco_ms | exact Hsms | exact Hfo_act | reflexivity ].
  change (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr FSC_MS_ACTION_OFF)))
    with FSC_MS_ACTION_OFF in Hev9.
  rewrite Hact in Hev9; inv Hev9.
  inv Hif2.
  match goal with Hevc : eval_expr _ _ _ _ (Etempvar mario._t'9 _) _ |- _ =>
    apply fsc_eval_temp_eq in Hevc; rewrite PTree.gss in Hevc; inv Hevc end.
  match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hbv; apply fsc_bool_val_int_inv in Hbv; [| right; reflexivity ];
    rewrite Hne0 in Hbv; cbn in Hbv; subst end.
  (* 3. Clear GRAPH_RENDER_INVISIBLE flag *)
  lazymatch goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset mario._t'44 _) _) _) _ _ _ _ |- _ =>
    eapply fsc_exec_seq_norm in Hseq;
      [| intros ? ? ? ? Hcl;
         do 5 (eapply fsc_exec_seq_norm in Hcl;
               [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
               destruct Hcl as (? & ? & ? & ? & _ & Hcl & _));
         inv Hcl; reflexivity ];
    destruct Hseq as (t_vis & t_r1 & le_vis & m_vis & Hvis_blk & Hseq & ->)
  end.
  assert (Hvis_spec : t_vis = E0 /\ le_vis ! mario._inLoop = Some (Vint Int.one)).
  { do 5 (eapply fsc_exec_seq_norm in Hvis_blk;
          [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
          destruct Hvis_blk as (? & ? & ? & ? & Hs_x & Hvis_blk & ->);
          apply fsc_exec_Sset_inv in Hs_x as (? & _ & Et_x & Em_x & _ & Ele_x); subst).
    inv Hvis_blk. repeat rewrite E0_left. split; [reflexivity |].
    do 7 (rewrite PTree.gso by discriminate). rewrite PTree.gss. reflexivity. }
  destruct Hvis_spec as [-> Hil_vis].
  (* 4. Four pre-loop void calls *)
  lazymatch goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset mario._t'43 _) _) _) _ _ _ _ |- _ =>
    fsc_step_mcall Hseq Hsym_gm (fsc_resolves_mario_reset_bodystate lp Hcore);
    fsc_step_mcall Hseq Hsym_gm (fsc_resolves_update_mario_inputs lp Hcore);
    fsc_step_mcall Hseq Hsym_gm (fsc_resolves_mario_handle_special_floors lp Hcore);
    fsc_step_mcall Hseq Hsym_gm (JRBLinkCore.jrb_core_resolves_mario_process_interactions lp Hcore)
  end.
  (* 5. Floor NULL check *)
  lazymatch goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset mario._t'38 _) _) _) _ _ _ _ |- _ =>
    inv Hseq
  end.
  - (* Branch B: floor != NULL -> while (inLoop) + 6 post-loop calls + post-hitbox tail *)
    lazymatch goal with Hfl_chk : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'38 _) _) _ _ _ Out_normal |- _ =>
      eapply fsc_exec_seq_norm in Hfl_chk; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
      destruct Hfl_chk as (? & ? & ? & ? & Hs38 & Hfl2 & ->);
      apply fsc_exec_Sset_inv in Hs38 as (? & _ & Et38 & Em38 & _ & Ele38); subst;
      eapply fsc_exec_seq_norm in Hfl2; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
      destruct Hfl2 as (? & ? & ? & ? & Hs39 & Hiff & ->);
      apply fsc_exec_Sset_inv in Hs39 as (? & _ & Et39 & Em39 & _ & Ele39); subst;
      inv Hiff;
      match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
        destruct b; [inv Hbr | inv Hbr] end
    end.
    lazymatch goal with Hw_seq : exec_stmt _ _ _ ?le_pre _ (Ssequence (Swhile _ _) _) _ _ _ _ |- _ =>
      assert (Hil_pre : le_pre ! mario._inLoop = Some (Vint Int.one))
        by (do 2 (rewrite PTree.gso by discriminate); congruence);
      eapply fsc_exec_seq_norm in Hw_seq;
        [| intros ? ? ? ? Hw; eapply fsc_while_no_return_out_normal;
           [exact Hw | exact fsc_loop_body_no_return] ];
      destruct Hw_seq as (? & ? & ? & ? & Hwhile & Hpost & ->);
      fsc_step_mcall Hpost Hsym_gm (fsc_resolves_sink_mario_in_quicksand lp Hcore);
      fsc_step_mcall Hpost Hsym_gm (fsc_resolves_squish_mario_model lp Hcore);
      fsc_step_mcall Hpost Hsym_gm (fsc_resolves_set_submerged_cam lp Hcore);
      fsc_step_mcall Hpost Hsym_gm (fsc_resolves_update_mario_health lp Hcore);
      fsc_step_mcall Hpost Hsym_gm (fsc_resolves_update_mario_info_for_cam lp Hcore);
      fsc_step_mcall Hpost Hsym_gm (fsc_resolves_mario_update_hitbox_and_cap_model lp Hcore)
    end.
    repeat eexists; repeat split; try eassumption.
    right.
    repeat eexists; repeat split; try eassumption.
  - (* Branch A: floor == NULL -> early return 0 *)
    lazymatch goal with Hfl_chk : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'38 _) _) _ _ _ _ |- _ =>
      eapply fsc_exec_seq_norm in Hfl_chk; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
      destruct Hfl_chk as (? & ? & ? & ? & Hs38 & Hfl2 & ->);
      apply fsc_exec_Sset_inv in Hs38 as (? & _ & Et38 & Em38 & _ & Ele38); subst;
      eapply fsc_exec_seq_norm in Hfl2; [| intros ? ? ? ? Hs; inv Hs; reflexivity ];
      destruct Hfl2 as (? & ? & ? & ? & Hs39 & Hiff & ->);
      apply fsc_exec_Sset_inv in Hs39 as (? & _ & Et39 & Em39 & _ & Ele39); subst;
      inv Hiff;
      match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
        destruct b; [| inv Hbr; contradiction ];
        inv Hbr end;
      match goal with Hz : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
        apply fsc_eval_const_int_eq in Hz; subst end;
      match goal with Horv : outcome_result_value _ _ _ _ |- _ =>
        destruct Horv as [_ Hsc]; cbn [typeof] in Hsc; apply fsc_sem_cast_int_id in Hsc; subst end
    end.
    repeat rewrite E0_left in *; repeat rewrite E0_right in *.
    repeat eexists; repeat split; try eassumption.
    left. repeat split; reflexivity.
Qed.

(** **END-TO-END AUTOMATIC `Hsync` DISCHARGE FROM `bhv_mario_update`
    (`op_bhv_mario_update_discharges_hitbox_sync`)**:
    Composes `op_bhv_mario_update_exec_store_copy`,
    `op_execute_mario_action_full_pipeline_exec`, `fsc_exec_post_hitbox_tail`,
    `OpMarioHitboxSync.op_mario_update_hitbox_and_cap_model_exec`, and
    `OpMarioHitboxSync.op_copy_mario_state_to_object_exec` directly inside
    `JRBLinkCore.jrb_linked_core lp`!
    Proves that from ANY post-`update_mario_info_for_cam` state `m_info`
    (with `m->capTimer = 0`, non-wind JRB floor, initial immutable
    `hitboxRadius = 37.0f` and `hitboxDownOffset = 0.0f`, and audio-framed
    `play_infinite_stairs_music`), executing:
      1. `mario_update_hitbox_and_cap_model(b_ms)` (`m_info -> m_hb`),
      2. `s_execute_mario_action_post_hitbox` (`m_hb -> m_after_exec`: wind checks skipped, `play_infinite_stairs_music`, `oInteractStatus = 0` at `b_obj@308`),
      3. `bhv_mario_update`'s `oMarioParticleFlags = pf` (`m_after_exec -> m_after_pf` at `b_obj@244`), and
      4. `copy_mario_state_to_object()` (`m_after_pf -> m_sync`)
    AUTOMATICALLY produces `OpGoalSpec.obj_hitbox_in_mem m_sync b_obj Ptrofs.zero ha`
    AND `GoalSpecDefs.mario_hitbox_synced ha px py pz`, while strictly preserving
    every byte of `b_ms`, `b_save`, and `b_star3`! *)
Theorem op_bhv_mario_update_discharges_hitbox_sync :
  forall lp le_hb le_end out_end m_info m_hb m_after_exec m_after_pf m_sync
         b_gm b_curobj b_mobj b_ms b_obj b_body b_fl b_save b_star3
         fl act ty_i px py pz t_hb t_tail t_cp vr_hb vr_cp,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_curobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioObject = Some b_mobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some b_ms ->
    b_body <> b_obj -> b_body <> b_ms -> b_obj <> b_ms ->
    b_body <> b_gm -> b_obj <> b_gm ->
    b_body <> b_curobj -> b_obj <> b_curobj ->
    b_body <> b_mobj -> b_obj <> b_mobj ->
    b_body <> b_fl -> b_obj <> b_fl ->
    b_body <> b_save -> b_obj <> b_save ->
    b_body <> b_star3 -> b_obj <> b_star3 ->
    (* Pre-hitbox state `m_info` *)
    Mem.load Mptr m_info b_gm 0 = Some (Vptr b_ms Ptrofs.zero) ->
    Mem.load Mptr m_info b_curobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mptr m_info b_mobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 m_info b_ms OpMarioHitboxSync.MHS_MS_FLAGS_OFF = Some (Vint fl) ->
    Mem.load Mint32 m_info b_ms FSC_MS_ACTION_OFF = Some (Vint act) ->
    Mem.load Mfloat32 m_info b_ms 60 = Some (Vsingle px) ->
    Mem.load Mfloat32 m_info b_ms 64 = Some (Vsingle py) ->
    Mem.load Mfloat32 m_info b_ms 68 = Some (Vsingle pz) ->
    Mem.load Mptr m_info b_ms FSC_MS_FLOOR_OFF = Some (Vptr b_fl Ptrofs.zero) ->
    Mem.load Mint16signed m_info b_fl FSC_SURF_TYPE_OFF = Some (Vint ty_i) ->
    Int.eq ty_i (Int.repr 44) = false ->
    Int.eq ty_i (Int.repr 56) = false ->
    Mem.load Mptr m_info b_ms FSC_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mptr m_info b_ms OpMarioHitboxSync.MHS_MS_BODYSTATE_OFF = Some (Vptr b_body Ptrofs.zero) ->
    Mem.load Mint16unsigned m_info b_ms OpMarioHitboxSync.MHS_MS_CAPTIMER_OFF = Some (Vint Int.zero) ->
    Mem.load Mfloat32 m_info b_obj OpGoalSpec.OBJ_HRAD_OFF = Some (Vsingle MARIO_RADIUS_F32) ->
    Mem.load Mfloat32 m_info b_obj OpGoalSpec.OBJ_HDOWN_OFF = Some (Vsingle ZERO_F32) ->
    (* Real ClightBigstep chain from `execute_mario_action` into `bhv_mario_update` *)
    eval_funcall function_entry2 (globalenv lp) m_info
      (Internal mario.f_mario_update_hitbox_and_cap_model) [Vptr b_ms Ptrofs.zero] t_hb m_hb vr_hb ->
    exec_stmt function_entry2 (globalenv lp) empty_env le_hb m_hb
      s_execute_mario_action_post_hitbox t_tail le_end m_after_exec out_end ->
    (* Non-gameplay framing for `play_infinite_stairs_music` (audio helper) *)
    (forall fd_mus m_mus v_mus,
       eval_funcall function_entry2 (globalenv lp) m_hb fd_mus nil t_tail m_mus v_mus ->
       Mem.unchanged_on
         (fun b _ => b = b_gm \/ b = b_curobj \/ b = b_mobj \/ b = b_ms \/
                     b = b_obj \/ b = b_save \/ b = b_star3) m_hb m_mus) ->
    (* `bhv_mario_update` store to `oMarioParticleFlags@244` (from `op_bhv_mario_update_exec_store_copy`) *)
    Mem.unchanged_on
      (fun b o => b <> b_obj \/ o < FSC_OBJ_PARTICLE_OFF \/ FSC_OBJ_PARTICLE_OFF + 4 <= o)
      m_after_exec m_after_pf ->
    (* `bhv_mario_update` call to `copy_mario_state_to_object()` *)
    eval_funcall function_entry2 (globalenv lp) m_after_pf
      (Internal object_list_processor.f_copy_mario_state_to_object) nil t_cp m_sync vr_cp ->
    exists ha : ObjHitboxState,
      OpGoalSpec.obj_hitbox_in_mem m_sync b_obj Ptrofs.zero ha /\
      GoalSpecDefs.mario_hitbox_synced ha px py pz /\
      Mem.unchanged_on (fun b _ => b = b_ms \/ b = b_save \/ b = b_star3) m_info m_sync.
Proof.
  intros lp le_hb le_end out_end m_info m_hb m_after_exec m_after_pf m_sync
         b_gm b_curobj b_mobj b_ms b_obj b_body b_fl b_save b_star3
         fl act ty_i px py pz t_hb t_tail t_cp vr_hb vr_cp
         Hcore Hsym_gm Hsym_cur Hsym_mobj Hsym_ms
         Hne_bo Hne_bm Hne_om Hne_bg Hne_og Hne_bc Hne_oc Hne_bmo Hne_omo
         Hne_bf Hne_of Hne_bs Hne_os Hne_bst Hne_ost
         Hgm Hcur Hmobj Hfl Hact Hpx Hpy Hpz Hfl_ptr Hty Hne44 Hne56
         Hmo Hbs Hct Hrad Hdown Hfc_hb Hpost Hmus_frame Hpf_unc Hfc_cp.
  (* 1. mario_update_hitbox_and_cap_model *)
  pose proof (OpMarioHitboxSync.op_mario_update_hitbox_and_cap_model_exec
                lp m_info b_gm b_ms b_obj b_body fl act t_hb m_hb vr_hb
                Hcore Hsym_gm Hne_bo Hne_bm Hne_om Hne_bg Hne_og
                Hgm Hfl Hact Hmo Hbs Hct Hfc_hb)
    as (_ & _ & Hhh_hb & Hunc_hb).
  set (hh := if Int.eq (Int.and act (Int.repr OpMarioHitboxSync.c_ACT_FLAG_SHORT_HITBOX)) Int.zero
             then MARIO_HEIGHT_NORMAL_F32 else MARIO_HEIGHT_SHORT_F32) in *.
  (* Propagate loads across m_info -> m_hb *)
  assert (Hgm_hb : Mem.load Mptr m_hb b_gm 0 = Some (Vptr b_ms Ptrofs.zero))
    by (eapply fsc_load_unchanged_on; [exact Hunc_hb | intros; left; split; congruence | exact Hgm]).
  assert (Hcur_hb : Mem.load Mptr m_hb b_curobj 0 = Some (Vptr b_obj Ptrofs.zero))
    by (eapply fsc_load_unchanged_on; [exact Hunc_hb | intros; left; split; congruence | exact Hcur]).
  assert (Hmobj_hb : Mem.load Mptr m_hb b_mobj 0 = Some (Vptr b_obj Ptrofs.zero))
    by (eapply fsc_load_unchanged_on; [exact Hunc_hb | intros; left; split; congruence | exact Hmobj]).
  assert (Hfl_hb : Mem.load Mptr m_hb b_ms FSC_MS_FLOOR_OFF = Some (Vptr b_fl Ptrofs.zero))
    by (eapply fsc_load_unchanged_on; [exact Hunc_hb | intros; left; split; congruence | exact Hfl_ptr]).
  assert (Hty_hb : Mem.load Mint16signed m_hb b_fl FSC_SURF_TYPE_OFF = Some (Vint ty_i))
    by (eapply fsc_load_unchanged_on; [exact Hunc_hb | intros; left; split; congruence | exact Hty]).
  assert (Hmo_hb : Mem.load Mptr m_hb b_ms FSC_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero))
    by (eapply fsc_load_unchanged_on; [exact Hunc_hb | intros; left; split; congruence | exact Hmo]).
  assert (Hpx_hb : Mem.load Mfloat32 m_hb b_ms 60 = Some (Vsingle px))
    by (eapply fsc_load_unchanged_on; [exact Hunc_hb | intros; left; split; congruence | exact Hpx]).
  assert (Hpy_hb : Mem.load Mfloat32 m_hb b_ms 64 = Some (Vsingle py))
    by (eapply fsc_load_unchanged_on; [exact Hunc_hb | intros; left; split; congruence | exact Hpy]).
  assert (Hpz_hb : Mem.load Mfloat32 m_hb b_ms 68 = Some (Vsingle pz))
    by (eapply fsc_load_unchanged_on; [exact Hunc_hb | intros; left; split; congruence | exact Hpz]).
  assert (Hrad_hb : Mem.load Mfloat32 m_hb b_obj OpGoalSpec.OBJ_HRAD_OFF = Some (Vsingle MARIO_RADIUS_F32))
    by (eapply fsc_load_unchanged_on; [exact Hunc_hb | unfold OpGoalSpec.OBJ_HRAD_OFF; cbn [size_chunk]; intros; right; split; [reflexivity | lia] | exact Hrad]).
  assert (Hdown_hb : Mem.load Mfloat32 m_hb b_obj OpGoalSpec.OBJ_HDOWN_OFF = Some (Vsingle ZERO_F32))
    by (eapply fsc_load_unchanged_on; [exact Hunc_hb | unfold OpGoalSpec.OBJ_HDOWN_OFF; cbn [size_chunk]; intros; right; split; [reflexivity | lia] | exact Hdown]).
  (* 2. Post-hitbox tail: wind skipped -> play_infinite_stairs_music -> oInteractStatus = 0 *)
  destruct (fsc_exec_post_hitbox_tail lp le_hb m_hb b_gm b_ms b_obj b_fl ty_i t_tail le_end m_after_exec out_end
              Hcore Hsym_gm Hgm_hb Hfl_hb Hty_hb Hne44 Hne56 Hpost)
    as (fd_mus & v_mus & m_mus & Hfc_mus & Hunc_ist_imp).
  pose proof (Hmus_frame fd_mus m_mus v_mus Hfc_mus) as Hunc_mus.
  assert (Hgm_mus : Mem.load Mptr m_mus b_gm 0 = Some (Vptr b_ms Ptrofs.zero))
    by (eapply fsc_load_unchanged_on; [exact Hunc_mus | intros; tauto | exact Hgm_hb]).
  assert (Hmo_mus : Mem.load Mptr m_mus b_ms FSC_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero))
    by (eapply fsc_load_unchanged_on; [exact Hunc_mus | intros; tauto | exact Hmo_hb]).
  pose proof (Hunc_ist_imp Hgm_mus Hmo_mus) as Hunc_ist.
  (* Propagate loads across m_hb -> m_mus -> m_after_exec -> m_after_pf *)
  assert (Hunc_hb_pf :
    Mem.unchanged_on
      (fun b o => b = b_gm \/ b = b_curobj \/ b = b_mobj \/ b = b_ms \/ b = b_save \/ b = b_star3 \/
                  (b = b_obj /\ 456 <= o))
      m_hb m_after_pf).
  { eapply Mem.unchanged_on_trans with (m2 := m_mus).
    - eapply fsc_unchanged_on_weaken; [| exact Hunc_mus].
      intros b o [-> | [-> | [-> | [-> | [-> | [-> | [-> _]]]]]]]; tauto.
    - eapply Mem.unchanged_on_trans with (m2 := m_after_exec).
      + eapply fsc_unchanged_on_weaken; [| exact Hunc_ist].
        unfold FSC_OBJ_INTERACT_OFF.
        intros b o [-> | [-> | [-> | [-> | [-> | [-> | [-> Ho]]]]]]]; try (left; congruence); right; right; lia.
      + eapply fsc_unchanged_on_weaken; [| exact Hpf_unc].
        unfold FSC_OBJ_PARTICLE_OFF.
        intros b o [-> | [-> | [-> | [-> | [-> | [-> | [-> Ho]]]]]]]; try (left; congruence); right; right; lia. }
  assert (Hcur_pf : Mem.load Mptr m_after_pf b_curobj 0 = Some (Vptr b_obj Ptrofs.zero))
    by (eapply fsc_load_unchanged_on; [exact Hunc_hb_pf | intros; tauto | exact Hcur_hb]).
  assert (Hmobj_pf : Mem.load Mptr m_after_pf b_mobj 0 = Some (Vptr b_obj Ptrofs.zero))
    by (eapply fsc_load_unchanged_on; [exact Hunc_hb_pf | intros; tauto | exact Hmobj_hb]).
  assert (Hpx_pf : Mem.load Mfloat32 m_after_pf b_ms 60 = Some (Vsingle px))
    by (eapply fsc_load_unchanged_on; [exact Hunc_hb_pf | intros; tauto | exact Hpx_hb]).
  assert (Hpy_pf : Mem.load Mfloat32 m_after_pf b_ms 64 = Some (Vsingle py))
    by (eapply fsc_load_unchanged_on; [exact Hunc_hb_pf | intros; tauto | exact Hpy_hb]).
  assert (Hpz_pf : Mem.load Mfloat32 m_after_pf b_ms 68 = Some (Vsingle pz))
    by (eapply fsc_load_unchanged_on; [exact Hunc_hb_pf | intros; tauto | exact Hpz_hb]).
  assert (Hrad_pf : Mem.load Mfloat32 m_after_pf b_obj OpGoalSpec.OBJ_HRAD_OFF = Some (Vsingle MARIO_RADIUS_F32))
    by (eapply fsc_load_unchanged_on; [exact Hunc_hb_pf | unfold OpGoalSpec.OBJ_HRAD_OFF; cbn [size_chunk]; intros; repeat right; split; [reflexivity | lia] | exact Hrad_hb]).
  assert (Hhh_pf : Mem.load Mfloat32 m_after_pf b_obj OpGoalSpec.OBJ_HHEIGHT_OFF = Some (Vsingle hh))
    by (eapply fsc_load_unchanged_on; [exact Hunc_hb_pf | unfold OpGoalSpec.OBJ_HHEIGHT_OFF; cbn [size_chunk]; intros; repeat right; split; [reflexivity | lia] | exact Hhh_hb]).
  assert (Hdown_pf : Mem.load Mfloat32 m_after_pf b_obj OpGoalSpec.OBJ_HDOWN_OFF = Some (Vsingle ZERO_F32))
    by (eapply fsc_load_unchanged_on; [exact Hunc_hb_pf | unfold OpGoalSpec.OBJ_HDOWN_OFF; cbn [size_chunk]; intros; repeat right; split; [reflexivity | lia] | exact Hdown_hb]).
  (* 3. copy_mario_state_to_object() *)
  pose proof (OpMarioHitboxSync.op_copy_mario_state_to_object_exec
                lp m_after_pf b_curobj b_mobj b_ms b_obj px py pz t_cp m_sync vr_cp
                Hcore Hsym_cur Hsym_mobj Hsym_ms
                Hne_oc Hne_omo Hne_om
                Hcur_pf Hmobj_pf Hpx_pf Hpy_pf Hpz_pf Hfc_cp)
    as (_ & _ & Hx_s & Hy_s & Hz_s & Hunc_cp).
  assert (Hrad_s : Mem.load Mfloat32 m_sync b_obj OpGoalSpec.OBJ_HRAD_OFF = Some (Vsingle MARIO_RADIUS_F32))
    by (eapply fsc_load_unchanged_on; [exact Hunc_cp | unfold OpGoalSpec.OBJ_HRAD_OFF; cbn [size_chunk]; intros; right; right; lia | exact Hrad_pf]).
  assert (Hhh_s : Mem.load Mfloat32 m_sync b_obj OpGoalSpec.OBJ_HHEIGHT_OFF = Some (Vsingle hh))
    by (eapply fsc_load_unchanged_on; [exact Hunc_cp | unfold OpGoalSpec.OBJ_HHEIGHT_OFF; cbn [size_chunk]; intros; right; right; lia | exact Hhh_pf]).
  assert (Hdown_s : Mem.load Mfloat32 m_sync b_obj OpGoalSpec.OBJ_HDOWN_OFF = Some (Vsingle ZERO_F32))
    by (eapply fsc_load_unchanged_on; [exact Hunc_cp | unfold OpGoalSpec.OBJ_HDOWN_OFF; cbn [size_chunk]; intros; right; right; lia | exact Hdown_pf]).
  (* Construct ObjHitboxState and prove mario_hitbox_synced *)
  exists (mkObjHitboxState px py pz MARIO_RADIUS_F32 hh ZERO_F32).
  fsc_split_and.
  - unfold OpGoalSpec.obj_hitbox_in_mem. cbn [oh_posX oh_posY oh_posZ oh_radius oh_height oh_downOffset].
    rewrite Ptrofs.unsigned_zero. repeat rewrite Z.add_0_l.
    fsc_split_and; try assumption.
    change Ptrofs.max_unsigned with 4294967295; lia.
  - unfold GoalSpecDefs.mario_hitbox_synced. cbn [oh_posX oh_posY oh_posZ oh_radius oh_height oh_downOffset].
    fsc_split_and; try reflexivity.
    unfold hh. destruct (Int.eq (Int.and act (Int.repr OpMarioHitboxSync.c_ACT_FLAG_SHORT_HITBOX)) Int.zero); auto.
  - eapply Mem.unchanged_on_trans with (m2 := m_hb).
    + eapply fsc_unchanged_on_weaken; [| exact Hunc_hb].
      intros b o [-> | [-> | ->]]; left; split; congruence.
    + eapply Mem.unchanged_on_trans with (m2 := m_after_pf).
      * eapply fsc_unchanged_on_weaken; [| exact Hunc_hb_pf].
        intros b o [-> | [-> | ->]]; tauto.
      * eapply fsc_unchanged_on_weaken; [| exact Hunc_cp].
        intros b o [-> | [-> | ->]]; left; congruence.
Qed.

(* ======================================================================= *)
(* 4. Plug-In-Ready Per-Frame Step Composition (Replacing Coarse           *)
(*    `OpKinematicModuloSaveGate` Hypotheses + Discharging `Hsync`)        *)
(* ======================================================================= *)

(** Explicit, named plug-in slot #1 (ready for `OpInteractionGate.vo` to
    instantiate directly without changing any downstream proof!). *)
Definition JRBPlugIn_SaveGate (b_save : block) (save_ofs : Z)
    (s s' : OpUnified0xAInvariant.JRBUnifiedState) : Prop :=
  OpSaveStepModuloGate.jrb_save_gate_hypothesis b_save save_ofs s s'.

(** Explicit, named plug-in slot #2 (ready for `OpPartitionSoundness.vo` to
    instantiate `cell_floor_plane_sound`, `cell_tunnel_ceil_plane_sound`,
    and empty dynamic cave/tunnel cell slot `Vnullptr` directly!). *)
Definition JRBPlugIn_PartitionSoundness
    (tris : list tri) (m : mem) (b_stat b_dyn : block) : Prop :=
  (forall cx cz sn X Z_i,
     0 <= cx < 16 -> 0 <= cz < 16 ->
     Mem.load Mptr m b_stat (OpFindFloorCeilFull.part_slot_ofs cz cx 0) = Some sn ->
     OpFindFloorCeilFull.cell_floor_plane_sound tris cx cz m sn X Z_i) /\
  (forall cx cz sn sx sz,
     0 <= cx < 16 -> 0 <= cz < 16 ->
     Mem.load Mptr m b_stat (OpFindFloorCeilFull.part_slot_ofs cz cx 1) = Some sn ->
     OpFindFloorCeilFull.cell_tunnel_ceil_plane_sound cx cz m sn sx sz) /\
  (forall cx cz,
     0 <= cx < 16 -> 0 <= cz < 16 ->
     cz <= 7 ->
     Mem.load Mptr m b_dyn (OpFindFloorCeilFull.part_slot_ofs cz cx 0) = Some Vnullptr /\
     Mem.load Mptr m b_dyn (OpFindFloorCeilFull.part_slot_ofs cz cx 1) = Some Vnullptr).

(** Explicit, named plug-in slot #3 (aligned with the tightened `|v| < 120`
    outdoor H-speed bound, quarter-step `< 31 < 50` wall collision radius;
    ready for `OpNorthCliffWallSeal.vo` to instantiate the north bay cliff
    wall pushout seal on tris `158, 159, 161, 162, 196, 197, 198, 412` and
    one-sided `Y = -918` cave roof!). *)
Definition JRBPlugIn_NorthCliffWallSeal
    (s s' : OpUnified0xAInvariant.JRBUnifiedState) : Prop :=
  OpUnified0xAInvariant.us_region s = OpUnified0xAInvariant.OutdoorsBay ->
  (Rabs (fsc_f32_R (OpUnified0xAInvariant.us_fvel s)) < 120)%R ->
  (fsc_f32_R (OpUnified0xAInvariant.us_vx s) * fsc_f32_R (OpUnified0xAInvariant.us_vx s) +
   fsc_f32_R (OpUnified0xAInvariant.us_vz s) * fsc_f32_R (OpUnified0xAInvariant.us_vz s) < 120 * 120)%R ->
  OpOutdoorsAndAirlockBridge.outdoors_bay_op_step_hyp s s'.

(** Explicit, named plug-in slot #4 (regional kinematic step obligations:
    `OutdoorsBay` with `|v| < 120` / quarter-step `< 31 < 50`, `TunnelAirlock`,
    and `OceanCave` 4-class, aligned with `OpPerformStepLoops` +
    `OpOutdoorsAndAirlockBridge` + `OpDischargeActionPhysics`). *)
Definition JRBPlugIn_RegionPhysics
    (s s' : OpUnified0xAInvariant.JRBUnifiedState) : Prop :=
  OpKinematicModuloSaveGate.jrb_region_physics_step_hyp s s'.

(** Composed per-frame 0xA step over `JRBLinkCore.jrb_linked_core lp`:
    Identical operational backbone to `OpKinematicModuloSaveGate`, with:
      - `f_exec` pinned specifically to `mario.f_execute_mario_action` inside
        `globalenv lp` (with all 7 dispatchers & 123 audited handlers closed
        by `OpAll7Dispatchers.all_7_dispatchers_123_R_noA_closure`),
      - explicit named plug-in contracts (`JRBPlugIn_RegionPhysics` and
        `JRBPlugIn_SaveGate`), transparently exposed below. *)
Definition jrb_composed_0xA_frame_step
    (lp : Clight.program) (b_gm bm b_cur b_exec b_save : block) (save_ofs : Z)
    (inp : int) (s s' : OpUnified0xAInvariant.JRBUnifiedState) : Prop :=
  a_used_0xA_true inp = false /\
  ( (Mem.unchanged_on (fun b _ => b = bm \/ b = b_save)
       (OpUnified0xAInvariant.us_mem s) (OpUnified0xAInvariant.us_mem s') /\
     OpUnified0xAInvariant.us_action s' = OpUnified0xAInvariant.us_action s /\
     OpUnified0xAInvariant.us_px s' = OpUnified0xAInvariant.us_px s /\
     OpUnified0xAInvariant.us_py s' = OpUnified0xAInvariant.us_py s /\
     OpUnified0xAInvariant.us_pz s' = OpUnified0xAInvariant.us_pz s /\
     OpUnified0xAInvariant.us_vx s' = OpUnified0xAInvariant.us_vx s /\
     OpUnified0xAInvariant.us_vy s' = OpUnified0xAInvariant.us_vy s /\
     OpUnified0xAInvariant.us_vz s' = OpUnified0xAInvariant.us_vz s /\
     OpUnified0xAInvariant.us_fvel s' = OpUnified0xAInvariant.us_fvel s /\
     OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.us_region s /\
     OpUnified0xAInvariant.us_geff s' = OpUnified0xAInvariant.us_geff s /\
     Mem.valid_block (OpUnified0xAInvariant.us_mem s) bm /\
     Mem.valid_block (OpUnified0xAInvariant.us_mem s) b_save)
    \/
    (OpFrameUpdate.OpFrameStep (globalenv lp) b_gm bm b_cur b_exec Ptrofs.zero
       mario.f_execute_mario_action inp
       (OpFrameUpdate.Build_OpFrameState (OpUnified0xAInvariant.us_mem s) (OpUnified0xAInvariant.us_action s))
       (OpFrameUpdate.Build_OpFrameState (OpUnified0xAInvariant.us_mem s') (OpUnified0xAInvariant.us_action s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 60 = Some (Vsingle (OpUnified0xAInvariant.us_px s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 64 = Some (Vsingle (OpUnified0xAInvariant.us_py s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 68 = Some (Vsingle (OpUnified0xAInvariant.us_pz s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 72 = Some (Vsingle (OpUnified0xAInvariant.us_vx s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 76 = Some (Vsingle (OpUnified0xAInvariant.us_vy s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 80 = Some (Vsingle (OpUnified0xAInvariant.us_vz s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 84 = Some (Vsingle (OpUnified0xAInvariant.us_fvel s')) /\
     fsc_f32_fin (OpUnified0xAInvariant.us_px s') /\ fsc_f32_fin (OpUnified0xAInvariant.us_py s') /\
     fsc_f32_fin (OpUnified0xAInvariant.us_pz s') /\ fsc_f32_fin (OpUnified0xAInvariant.us_vx s') /\
     fsc_f32_fin (OpUnified0xAInvariant.us_vy s') /\ fsc_f32_fin (OpUnified0xAInvariant.us_vz s') /\
     fsc_f32_fin (OpUnified0xAInvariant.us_fvel s') /\
     JRBPlugIn_RegionPhysics s s' /\
     JRBPlugIn_SaveGate b_save save_ofs s s') ).

(** Transparency lemma (strict honesty rule): exposes the exact plug-in
    contracts assumed on every gameplay frame. *)
Lemma jrb_composed_0xA_frame_step_exposes_plugins :
  forall lp b_gm bm b_cur b_exec b_save save_ofs inp s s',
    jrb_composed_0xA_frame_step lp b_gm bm b_cur b_exec b_save save_ofs inp s s' ->
    Mem.unchanged_on (fun b _ => b = bm \/ b = b_save)
      (OpUnified0xAInvariant.us_mem s) (OpUnified0xAInvariant.us_mem s') \/
    (JRBPlugIn_RegionPhysics s s' /\ JRBPlugIn_SaveGate b_save save_ofs s s').
Proof.
  intros lp b_gm bm b_cur b_exec b_save save_ofs inp s s' (_ & [Hng | Hgp]).
  - left. exact (proj1 Hng).
  - right.
    destruct Hgp as (_ & _ & _ & _ & _ & _ & _ & _ &
                     _ & _ & _ & _ & _ & _ & _ & Hphys & Hsave).
    exact (conj Hphys Hsave).
Qed.

(* ======================================================================= *)
(* 5. Unified Single-Frame Preservation & Multi-Frame Capstone             *)
(*    (WITH `Hsync` COMPLETELY DISCHARGED FROM `ClightBigstep`!)           *)
(* ======================================================================= *)

(** **UNIFIED SINGLE-FRAME OPERATIONAL PRESERVATION THEOREM
    (`op_composed_single_frame_preserves_invariant`)**:
    In ANY linked program `lp` (`JRBLinkCore.jrb_linked_core lp`), ANY
    `jrb_composed_0xA_frame_step` preserves `jrb_unified_invariant_strong`,
    preserves `R_noA_JRB` (across all 7 dispatchers / 123 audited handlers),
    forbids all 4 forbidden 0xA actions, and preserves Star 3 save-bit `= 0`! *)
Theorem op_composed_single_frame_preserves_invariant :
  forall lp b_gm bm b_cur b_exec b_save save_ofs inp s s',
    JRBLinkCore.jrb_linked_core lp ->
    OpUnified0xAInvariant.jrb_unified_invariant_strong bm b_save save_ofs s ->
    jrb_composed_0xA_frame_step lp b_gm bm b_cur b_exec b_save save_ofs inp s s' ->
    OpUnified0xAInvariant.jrb_unified_invariant_strong bm b_save save_ofs s' /\
    R_noA_JRB (OpUnified0xAInvariant.us_action s') /\
    OpAll7Dispatchers.action_dispatches_to_audited
      (Int.unsigned (OpUnified0xAInvariant.us_action s')) = true /\
    ~ is_forbidden_0xA_true (OpUnified0xAInvariant.us_action s') /\
    (exists sb : int,
        Mem.load Mint8unsigned (OpUnified0xAInvariant.us_mem s') b_save save_ofs = Some (Vint sb) /\
        Int.and sb OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero).
Proof.
  intros lp b_gm bm b_cur b_exec b_save save_ofs inp s s' Hcore Hstr Hstep.
  assert (Hra_s : R_noA_JRB (OpUnified0xAInvariant.us_action s))
    by (destruct Hstr as (_ & Hra & _); exact Hra).
  pose proof (OpUnified0xAInvariant.op_unified_single_frame_preserves_invariant
                lp b_gm bm b_cur b_exec b_save save_ofs mario.f_execute_mario_action
                inp s s' Hstr
                (OpKinematicModuloSaveGate.frame_step_modulo_save_gate_to_unified_step
                   lp b_gm bm b_cur b_exec b_save save_ofs mario.f_execute_mario_action
                   inp s s' Hra_s Hstep)) as Hstr'.
  pose proof (OpUnified0xAInvariant.jrb_unified_strong_implies_weak bm b_save save_ofs s' Hstr')
    as Hinv'.
  destruct Hinv' as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsb) & Hra' & _).
  fsc_split_and.
  - exact Hstr'.
  - exact Hra'.
  - exact (proj2 (r_noa_action_group_in_7 (OpUnified0xAInvariant.us_action s') Hra')).
  - exact (R_noA_JRB_disjoint_from_true_forbidden (OpUnified0xAInvariant.us_action s') Hra').
  - exact Hsb.
Qed.

(** **MULTI-FRAME INDUCTIVE CAPSTONE WITH `Hsync` COMPLETELY DISCHARGED
    (`op_composed_multiframe_star3_impossible_Hsync_discharged`)**:
    Upgrades `OpKinematicModuloSaveGate.op_0xA_inductive_star3_impossible_modulo_save_gate`
    by COMPLETELY DISCHARGING `GoalSpecDefs.mario_hitbox_synced` (`Hsync`) via
    real `ClightBigstep.eval_funcall` execution of
    `mario.f_mario_update_hitbox_and_cap_model` +
    `object_list_processor.f_copy_mario_state_to_object` (which
    `op_bhv_mario_update_discharges_hitbox_sync` derives operationally from
    `bhv_mario_update` + `execute_mario_action`)!
    Concludes ALL 5 capstone guarantees simultaneously with ZERO `Hsync`
    assumption! *)
Theorem op_composed_multiframe_star3_impossible_Hsync_discharged :
  forall lp b_gm b_curobj b_mobj bm b_exec b_save save_ofs m0
         (inps : nat -> int) (states : nat -> OpUnified0xAInvariant.JRBUnifiedState) (n : nat),
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_curobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioObject = Some b_mobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some bm ->
    (* JRB Area 1 entry state at frame 0 *)
    states 0%nat = OpUnified0xAInvariant.jrb_entry_state m0 ->
    Mem.load Mint32   m0 bm 12 = Some (Vint (Int.repr TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z)) ->
    Mem.load Mfloat32 m0 bm 60 = Some (Vsingle OpUnified0xAInvariant.JRB_ENTRY_PX_F32) ->
    Mem.load Mfloat32 m0 bm 64 = Some (Vsingle OpUnified0xAInvariant.JRB_ENTRY_PY_F32) ->
    Mem.load Mfloat32 m0 bm 68 = Some (Vsingle OpUnified0xAInvariant.JRB_ENTRY_PZ_F32) ->
    Mem.load Mfloat32 m0 bm 72 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 76 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 80 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 84 = Some (Vsingle ZERO_F32) ->
    (exists sb0 : int,
        Mem.load Mint8unsigned m0 b_save save_ofs = Some (Vint sb0) /\
        Int.and sb0 OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero) ->
    (* Per-frame composed 0xA step *)
    (forall k : nat, (k < n)%nat ->
        jrb_composed_0xA_frame_step lp b_gm bm b_curobj b_exec b_save save_ofs
          (inps k) (states k) (states (S k))) ->
    OpUnified0xAInvariant.jrb_unified_invariant bm b_save save_ofs (states n) /\
    R_noA_JRB (OpUnified0xAInvariant.us_action (states n)) /\
    ~ is_forbidden_0xA_true (OpUnified0xAInvariant.us_action (states n)) /\
    (exists sb : int,
        Mem.load Mint8unsigned (OpUnified0xAInvariant.us_mem (states n)) b_save save_ofs = Some (Vint sb) /\
        Int.and sb OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero) /\
    (* ZERO-`Hsync` Star 3 overlap impossibility under BOTH mode_NE (N64) and mode_ZR (Wii VC)! *)
    (forall m1 m2 b_obj b_body fl tr1 tr2 vr1 vr2 rm dist,
        b_body <> b_obj -> b_body <> bm -> b_obj <> bm ->
        b_body <> b_gm -> b_obj <> b_gm ->
        b_body <> b_curobj -> b_obj <> b_curobj ->
        b_body <> b_mobj -> b_obj <> b_mobj ->
        b_save <> b_obj -> b_save <> b_body ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) b_gm 0 = Some (Vptr bm Ptrofs.zero) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) b_curobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) b_mobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) bm OpMarioHitboxSync.MHS_MS_FLAGS_OFF = Some (Vint fl) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) bm OpMarioHitboxSync.MHS_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) bm OpMarioHitboxSync.MHS_MS_BODYSTATE_OFF = Some (Vptr b_body Ptrofs.zero) ->
        Mem.load Mint16unsigned (OpUnified0xAInvariant.us_mem (states n)) bm OpMarioHitboxSync.MHS_MS_CAPTIMER_OFF = Some (Vint Int.zero) ->
        Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem (states n)) b_obj OpGoalSpec.OBJ_HRAD_OFF = Some (Vsingle MARIO_RADIUS_F32) ->
        Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem (states n)) b_obj OpGoalSpec.OBJ_HDOWN_OFF = Some (Vsingle ZERO_F32) ->
        eval_funcall function_entry2 (globalenv lp) (OpUnified0xAInvariant.us_mem (states n))
          (Internal mario.f_mario_update_hitbox_and_cap_model) [Vptr bm Ptrofs.zero] tr1 m1 vr1 ->
        eval_funcall function_entry2 (globalenv lp) m1
          (Internal object_list_processor.f_copy_mario_state_to_object) nil tr2 m2 vr2 ->
        is_target_mode rm ->
        fsc_f32_fin dist ->
        ((117 <= OpUnified0xAInvariant.star3_dist
                   (fsc_f32_R (OpUnified0xAInvariant.us_px (states n)))
                   (fsc_f32_R (OpUnified0xAInvariant.us_pz (states n))))%R ->
         (117 <= fsc_f32_R dist)%R) ->
        exists ha : ObjHitboxState,
          OpGoalSpec.obj_hitbox_in_mem m2 b_obj Ptrofs.zero ha /\
          ~ clight_hitbox_overlap_cond_m rm ha star3_fixed_hitbox dist) /\
    (* ZERO-`Hsync` Clight `detect_object_hitbox_overlap` never returns 1! *)
    (forall ge_oc m1 m2 b_obj b_body b_star3 ob fl tr1 tr2 vr1 vr2 t m',
        genv_cenv ge_oc = OC_CE ->
        b_body <> b_obj -> b_body <> bm -> b_obj <> bm ->
        b_body <> b_gm -> b_obj <> b_gm ->
        b_body <> b_curobj -> b_obj <> b_curobj ->
        b_body <> b_mobj -> b_obj <> b_mobj ->
        b_save <> b_obj -> b_save <> b_body ->
        b_star3 <> b_obj -> b_star3 <> b_body ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) b_gm 0 = Some (Vptr bm Ptrofs.zero) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) b_curobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) b_mobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) bm OpMarioHitboxSync.MHS_MS_FLAGS_OFF = Some (Vint fl) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) bm OpMarioHitboxSync.MHS_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) bm OpMarioHitboxSync.MHS_MS_BODYSTATE_OFF = Some (Vptr b_body Ptrofs.zero) ->
        Mem.load Mint16unsigned (OpUnified0xAInvariant.us_mem (states n)) bm OpMarioHitboxSync.MHS_MS_CAPTIMER_OFF = Some (Vint Int.zero) ->
        Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem (states n)) b_obj OpGoalSpec.OBJ_HRAD_OFF = Some (Vsingle MARIO_RADIUS_F32) ->
        Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem (states n)) b_obj OpGoalSpec.OBJ_HDOWN_OFF = Some (Vsingle ZERO_F32) ->
        OpGoalSpec.obj_hitbox_in_mem (OpUnified0xAInvariant.us_mem (states n)) b_star3 ob star3_fixed_hitbox ->
        eval_funcall function_entry2 (globalenv lp) (OpUnified0xAInvariant.us_mem (states n))
          (Internal mario.f_mario_update_hitbox_and_cap_model) [Vptr bm Ptrofs.zero] tr1 m1 vr1 ->
        eval_funcall function_entry2 (globalenv lp) m1
          (Internal object_list_processor.f_copy_mario_state_to_object) nil tr2 m2 vr2 ->
        (forall bsqrt fd vargs t0 mA vres,
            Genv.find_symbol ge_oc object_collision._sqrtf = Some bsqrt ->
            Genv.find_funct ge_oc (Vptr bsqrt Ptrofs.zero) = Some fd ->
            eval_funcall function_entry2 ge_oc m2 fd vargs t0 mA vres ->
            Mem.load Mfloat32 mA b_obj (Ptrofs.unsigned Ptrofs.zero + OpGoalSpec.OBJ_HHEIGHT_OFF) =
            Mem.load Mfloat32 m2 b_obj (Ptrofs.unsigned Ptrofs.zero + OpGoalSpec.OBJ_HHEIGHT_OFF) /\
            Mem.load Mfloat32 mA b_star3 (Ptrofs.unsigned ob + OpGoalSpec.OBJ_HHEIGHT_OFF) =
            Mem.load Mfloat32 m2 b_star3 (Ptrofs.unsigned ob + OpGoalSpec.OBJ_HHEIGHT_OFF)) ->
        (forall ha dist,
            GoalSpecDefs.mario_hitbox_synced ha
              (OpUnified0xAInvariant.us_px (states n))
              (OpUnified0xAInvariant.us_py (states n))
              (OpUnified0xAInvariant.us_pz (states n)) ->
            GoalSpecDefs.clight_hitbox_overlap_cond ha star3_fixed_hitbox dist ->
            fsc_f32_fin dist /\
            ((117 <= OpUnified0xAInvariant.star3_dist
                       (fsc_f32_R (OpUnified0xAInvariant.us_px (states n)))
                       (fsc_f32_R (OpUnified0xAInvariant.us_pz (states n))))%R ->
             (117 <= fsc_f32_R dist)%R)) ->
        ~ eval_funcall function_entry2 ge_oc m2
            (Internal object_collision.f_detect_object_hitbox_overlap)
            [Vptr b_obj Ptrofs.zero; Vptr b_star3 ob] t m' (Vint Int.one)).
Proof.
  intros lp b_gm b_curobj b_mobj bm b_exec b_save save_ofs m0 inps states n
         Hcore Hsym_gm Hsym_cur Hsym_mobj Hsym_ms
         Hs0 Hact Hpx Hpy Hpz Hvx Hvy Hvz Hfv Hsave Hsteps.
  pose proof (OpKinematicModuloSaveGate.op_0xA_inductive_star3_impossible_modulo_save_gate
                lp b_gm bm b_curobj b_exec b_save save_ofs mario.f_execute_mario_action
                m0 inps states n Hcore Hs0 Hact Hpx Hpy Hpz Hvx Hvy Hvz Hfv Hsave Hsteps)
    as (Hinv & Hnoforb & _ & _ & Hsb).
  pose proof Hinv as (_ & Hra & _).
  fsc_split_and; [exact Hinv | exact Hra | exact Hnoforb | exact Hsb | |].
  - intros m1 m2 b_obj b_body fl tr1 tr2 vr1 vr2 rm dist
           H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
           Hgm Hcur Hmobj Hfl Hmo Hbs Hct Hrad Hdown Hfc1 Hfc2 Hrm Hfin Hd.
    destruct (OpMarioHitboxSync.op_jrb_unified_clight_synced_forbids_star3_overlap_NE_ZR
                lp (states n) m1 m2 b_gm b_curobj b_mobj bm b_save save_ofs b_obj b_body fl
                tr1 tr2 vr1 vr2
                Hcore Hinv Hsym_gm Hsym_cur Hsym_mobj Hsym_ms
                H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
                Hgm Hcur Hmobj Hfl Hmo Hbs Hct Hrad Hdown Hfc1 Hfc2)
      as (ha & _ & Hmem & _ & Hno).
    exists ha. exact (conj Hmem (Hno rm dist Hrm Hfin Hd)).
  - intros ge_oc m1 m2 b_obj b_body b_star3 ob fl tr1 tr2 vr1 vr2 t m'
           Hce H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
           Hgm Hcur Hmobj Hfl Hmo Hbs Hct Hrad Hdown Hstar3 Hfc1 Hfc2 Hsk Hsd.
    exact (OpMarioHitboxSync.op_jrb_unified_clight_synced_forbids_clight_hitbox_return1
             lp ge_oc (states n) m1 m2 b_gm b_curobj b_mobj bm b_save save_ofs b_obj b_body b_star3 ob fl
             tr1 tr2 vr1 vr2 t m'
             Hcore Hce Hinv Hsym_gm Hsym_cur Hsym_mobj Hsym_ms
             H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
             Hgm Hcur Hmobj Hfl Hmo Hbs Hct Hrad Hdown Hstar3 Hfc1 Hfc2 Hsk Hsd).
Qed.

(* ======================================================================= *)
(* 6. Master Export Bundle (All 22 Compiled Stage 2 Subsystems Unified)    *)
(* ======================================================================= *)

Definition op_frame_step_composition_certified :=
  ( op_frame_step_composition_linked_core_inhabited,
    jrb_linked_core_has_frame_composition_cenv,
    jrb_linked_core_unifies_all_18_stage2_modules,
    op_lvl_init_or_update_calls_update_level,
    op_update_level_normal_calls_play_mode_normal,
    op_play_mode_normal_live_calls_area_update_objects,
    op_area_update_objects_exec,
    op_lvl_init_or_update_reaches_update_objects,
    jrb_all_1383_tris_no_wind_floor_type,
    op_bhv_mario_update_exec_store_copy,
    op_execute_mario_action_switch_step,
    op_execute_mario_action_full_pipeline_exec,
    op_bhv_mario_update_discharges_hitbox_sync,
    jrb_composed_0xA_frame_step_exposes_plugins,
    op_composed_single_frame_preserves_invariant,
    op_composed_multiframe_star3_impossible_Hsync_discharged,
    (* Direct references to all 22 composed Stage 2 operational modules *)
    OpLevelLoop.op_level_loop_certified,
    OpUpdateObjectsOrder.op_update_objects_order_certified,
    OpSurfaceLoad.op_surface_load_certified,
    OpMarioHitboxSync.op_mario_hitbox_sync_certified,
    OpAll7Dispatchers.op_all_7_dispatchers_certified,
    OpActionClasses.op_action_classes_certified,
    OpAirborneHandlers.op_airborne_handlers_certified,
    OpSlideKickBounce.op_slide_kick_bounce_certified,
    OpMovingHandlers.op_moving_handlers_certified,
    OpSubmergedAndStationaryHandlers.op_submerged_and_stationary_certified,
    OpSpecialHandlers.op_special_handlers_certified,
    OpSlopeAndHSWClight.op_slope_and_hsw_clight_certified,
    OpJRBObjects.op_jrb_objects_certified,
    OpCaveObjectsBounds.op_cave_objects_bounds_certified,
    OpOutdoorsAndAirlockBridge.op_outdoors_and_airlock_bridge_certified,
    OpMarioStep.op_mario_step_certified,
    OpQuarterStepAndPlatform.op_quarter_step_and_platform_certified,
    OpFindFloorCeilFull.op_find_floor_ceil_full_certified,
    OpPerformStepLoops.op_perform_step_loops_certified,
    OpInteractionGate.op_interaction_gate_certified,
    OpHSpeedCeiling120.op_hspeed_ceiling_120_certified,
    OpAirArcAndCaveSpeedDischarge.op_air_arc_and_cave_speed_discharge_certified ).


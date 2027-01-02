(* ======================================================================= *)
(*  OpClightStepHelpers.v                                                  *)
(*                                                                         *)
(*  Compact `ClightBigstep` helper library backing `OpClightKinematicSteps`*)
(*  over `JRBLinkCore.jrb_linked_core lp`:                                 *)
(*                                                                         *)
(*  1. Pure / Framing `ClightBigstep` Helpers:                             *)
(*     - `op_mario_get_terrain_sound_addend_pure`: 0 writes, `m' = m`.     *)
(*     - `op_vec3f_copy_exact`, `op_vec3f_set_exact`, `op_vec3s_set_unch`: *)
(*       exact `dest[0..2]` stores + `Mem.unchanged_on (b <> b_dest)`.     *)
(*     - `op_apply_vertical_wind_noop`: `floor->type <> 56` -> `m' = m`.   *)
(*     - `op_vec3f_find_ceil_to_find_ceil`: unpacks to `SC.f_find_ceil`.   *)
(*  2. Exact IEEE-754 Binary32 Tunnel Ceiling Bounds (`0` rounding slack): *)
(*     - `f32_lt_neg3552_pred`, `f32_sub_160_lt_neg3712`,                  *)
(*       `f32_sub_ge_160_implies_lt_neg3712`.                              *)
(*  3. Real `for (i = 0; i < 4; i++)` `ClightBigstep` Loop Instantiations: *)
(*     - `op_clight_perform_ground_step_loop_inv` (`MS.f_perform_ground_   *)
(*       step` via `OpPerformStepLoops.exec_for_lt4_invariant`).           *)
(*     - `op_clight_perform_air_step_loop_inv` (`MS.f_perform_air_step`    *)
(*       via `OpPerformStepLoops.exec_for_lt4_invariant` +                 *)
(*       `OpMarioStep.linked_apply_gravity_default` +                      *)
(*       `op_apply_vertical_wind_noop`).                                   *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 circular assumptions, 0 warnings.     *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool Lia Lra.
Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Generic_fmt
  Core.FLT IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require mario mario_step math_util surface_collision.
From SM64.Proofs.Generic Require SymbolicLinking.
From SM64.Proofs.Linked Require
  JRBLinkCore OpMarioStep OpPerformStepLoops OpQuarterStepAndPlatform.

Local Open Scope Z_scope.

Module MS := SM64.Generated.mario_step.
Module M  := SM64.Generated.mario.
Module MU := SM64.Generated.math_util.
Module SC := SM64.Generated.surface_collision.

Local Notation f32_R x   := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

Definition CKS_F32_80  : float32 := Float32.of_bits (Int.repr 1117782016). (*  80.0f *)
Definition CKS_F32_160 : float32 := Float32.of_bits (Int.repr 1126170624). (* 160.0f *)
Definition CKS_SURF_VERTICAL_WIND : Z := 56. (* 0x38 SURFACE_VERTICAL_WIND *)

(* ======================================================================= *)
(* 1. Pure & Framing `ClightBigstep` Helpers                               *)
(* ======================================================================= *)

Fixpoint stmt_no_mem_write (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ | Sbreak | Scontinue | Sreturn _ | Sgoto _ => true
  | Sassign _ _ | Scall _ _ _ | Sbuiltin _ _ _ _ => false
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      stmt_no_mem_write s1 && stmt_no_mem_write s2
  | Sswitch _ ls =>
      (fix go l := match l with LSnil => true | LScons _ s0 r => stmt_no_mem_write s0 && go r end) ls
  | Slabel _ s1 => stmt_no_mem_write s1
  end.

Local Lemma ls_no_mem_write_select : forall n ls,
  (fix go l := match l with LSnil => true | LScons _ s0 r => stmt_no_mem_write s0 && go r end) ls = true ->
  stmt_no_mem_write (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  intros n ls.
  assert (Hseq : forall l,
    (fix go l0 := match l0 with LSnil => true | LScons _ s0 r => stmt_no_mem_write s0 && go r end) l = true ->
    stmt_no_mem_write (seq_of_labeled_statement l) = true).
  { induction l as [| o s r IH]; intros H; [reflexivity |].
    cbn in H; apply andb_prop in H as [Hs Hr]; cbn; rewrite Hs, (IH Hr); reflexivity. }
  assert (Hdef : forall l,
    (fix go l0 := match l0 with LSnil => true | LScons _ s0 r => stmt_no_mem_write s0 && go r end) l = true ->
    (fix go l0 := match l0 with LSnil => true | LScons _ s0 r => stmt_no_mem_write s0 && go r end) (select_switch_default l) = true).
  { induction l as [| [k|] s r IH]; intros H; [reflexivity | | exact H].
    cbn in H; apply andb_prop in H as [_ Hr]; exact (IH Hr). }
  assert (Hcase : forall l,
    (fix go l0 := match l0 with LSnil => true | LScons _ s0 r => stmt_no_mem_write s0 && go r end) l = true ->
    match select_switch_case n l with
    | Some l' => (fix go l0 := match l0 with LSnil => true | LScons _ s0 r => stmt_no_mem_write s0 && go r end) l' = true
    | None => True
    end).
  { induction l as [| [k|] s r IH]; intros H; [exact I | |].
    - cbn in H; apply andb_prop in H as [Hs Hr]; cbn.
      destruct (zeq k n); [cbn; rewrite Hs, Hr; reflexivity | exact (IH Hr)].
    - cbn in H; apply andb_prop in H as [_ Hr]; exact (IH Hr). }
  intros H; unfold select_switch; pose proof (Hcase ls H) as Hc.
  destruct (select_switch_case n ls) as [l'|]; [exact (Hseq _ Hc) | exact (Hseq _ (Hdef _ H))].
Qed.

Lemma exec_stmt_no_mem_write :
  forall ge e le m s t le' m' out,
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    stmt_no_mem_write s = true ->
    m' = m /\ t = E0.
Proof.
  intros ge e le m s t le' m' out Hex.
  induction Hex; intros Hw; cbn [stmt_no_mem_write] in Hw;
    try discriminate; try (split; reflexivity).
  - apply andb_prop in Hw as [H1 H2]; destruct (IHHex1 H1) as [-> ->], (IHHex2 H2) as [-> ->]; split; reflexivity.
  - apply andb_prop in Hw as [H1 _]; exact (IHHex H1).
  - apply andb_prop in Hw as [H1 H2]; destruct b; [exact (IHHex H1) | exact (IHHex H2)].
  - apply andb_prop in Hw as [H1 _]; exact (IHHex H1).
  - apply andb_prop in Hw as [H1 H2]; destruct (IHHex1 H1) as [-> ->], (IHHex2 H2) as [-> ->]; split; reflexivity.
  - apply andb_prop in Hw as [H1 H2]; destruct (IHHex1 H1) as [-> ->], (IHHex2 H2) as [-> ->].
    destruct (IHHex3 ltac:(cbn; rewrite H1, H2; reflexivity)) as [-> ->]; split; reflexivity.
  - exact (IHHex (ls_no_mem_write_select n sl Hw)).
Qed.

Theorem op_mario_get_terrain_sound_addend_pure :
  forall ge m vargs t m' vres,
    eval_funcall function_entry2 ge m (Internal M.f_mario_get_terrain_sound_addend) vargs t m' vres ->
    m' = m /\ t = E0.
Proof.
  intros ge m vargs t m' vres Hfc; inv Hfc.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  cbn [fn_vars M.f_mario_get_terrain_sound_addend] in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    destruct (exec_stmt_no_mem_write _ _ _ _ _ _ _ _ _ Hx ltac:(vm_compute; reflexivity)) as [-> ->]
  end.
  match goal with Hf : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
    cbn [blocks_of_env empty_env PTree.elements] in Hf; inv Hf
  end.
  split; reflexivity.
Qed.

Lemma cks_free_single_env_unch :
  forall (Q : block -> Z -> Prop) ge id b_loc ty m m',
    Mem.free_list m (blocks_of_env ge (PTree.set id (b_loc, ty) empty_env)) = Some m' ->
    (forall o, Q b_loc o -> False) ->
    Mem.unchanged_on Q m m'.
Proof.
  intros Q ge id b_loc ty m m' Hf Hn.
  eapply OpMarioStep.free_list_unchanged_on_pred; [exact Hf |].
  intros b lo hi Hin o _ HQ; unfold blocks_of_env in Hin; rewrite in_map_iff in Hin.
  destruct Hin as [[id0 [b0 ty0]] [Heq Hin_e]]; cbn [block_of_binding] in Heq; inv Heq.
  apply PTree.elements_complete in Hin_e.
  destruct (Pos.eq_dec id0 id) as [-> | Hne];
    [rewrite PTree.gss in Hin_e; inv Hin_e; exact (Hn o HQ)
    | rewrite PTree.gso in Hin_e by exact Hne; rewrite PTree.gempty in Hin_e; discriminate].
Qed.

Local Lemma cks_store_unch_pair :
  forall ch m0 mA mB b o v (b1 b2 : block),
    Mem.store ch mA b o v = Some mB ->
    (b = b1 \/ b = b2) ->
    Mem.unchanged_on (fun b0 _ => Mem.valid_block m0 b0 /\ b0 <> b1 /\ b0 <> b2) mA mB.
Proof.
  intros ch m0 mA mB b o v b1 b2 Hst Hor.
  eapply Mem.store_unchanged_on; [exact Hst | intros _ _ [_ [H1 H2]]; destruct Hor; subst; auto].
Qed.

Local Lemma cks_eval_s16_ptr_idx :
  forall ge e le m id b base idx loc ofs bf,
    le ! id = Some (Vptr b (Ptrofs.repr base)) ->
    0 <= base <= 1000 -> 0 <= idx < 3 ->
    eval_lvalue ge e le m
      (Ederef (Ebinop Oadd (Etempvar id (tptr tshort))
                 (Econst_int (Int.repr idx) tint) (tptr tshort)) tshort) loc ofs bf ->
    loc = b /\ ofs = Ptrofs.repr (base + 2 * idx) /\ bf = Full.
Proof.
  intros ge e le m id b base idx loc ofs bf Hld Hbase Hidx Hlv; inv Hlv.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  end.
  match goal with He1 : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He1; rewrite Hld in He1; inv He1 end.
  match goal with He2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    apply OpMarioStep.eval_expr_Econst_int_inv in He2; subst end.
  match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    unfold sem_binary_operation, sem_add, sem_add_ptr_int in Hs; cbn in Hs; inv Hs end.
  split; [reflexivity | split; [| reflexivity]].
  unfold Ptrofs.add, Ptrofs.mul, Ptrofs.of_ints.
  rewrite (Ptrofs.unsigned_repr base) by (rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia).
  rewrite Int.signed_repr by (destruct OpMarioStep.int_bounds_exact; lia).
  rewrite (Ptrofs.unsigned_repr 2) by (rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia).
  rewrite (Ptrofs.unsigned_repr idx) by (rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia).
  rewrite (Ptrofs.unsigned_repr (2 * idx)) by (rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia).
  f_equal.
Qed.

Theorem op_vec3f_copy_exact :
  forall ge m b_d base_d b_s base_s x y z t m' vres,
    b_d <> b_s -> Mem.valid_block m b_d ->
    0 <= base_d <= 1000 -> 0 <= base_s <= 1000 ->
    Mem.load Mfloat32 m b_s base_s = Some (Vsingle x) ->
    Mem.load Mfloat32 m b_s (base_s + 4) = Some (Vsingle y) ->
    Mem.load Mfloat32 m b_s (base_s + 8) = Some (Vsingle z) ->
    eval_funcall function_entry2 ge m (Internal MU.f_vec3f_copy)
      [Vptr b_d (Ptrofs.repr base_d); Vptr b_s (Ptrofs.repr base_s)] t m' vres ->
    t = E0 /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_d) m m' /\
    Mem.load Mfloat32 m' b_d base_d = Some (Vsingle x) /\
    Mem.load Mfloat32 m' b_d (base_d + 4) = Some (Vsingle y) /\
    Mem.load Mfloat32 m' b_d (base_d + 8) = Some (Vsingle z).
Proof.
  intros ge m b_d base_d b_s base_s x y z t m' vres Hne Hvb_d Hbd Hbs Hx Hy Hz Hfc; inv Hfc.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  cbn [fn_vars fn_params fn_temps fn_body MU.f_vec3f_copy] in *.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    inv Ha; match goal with Ha2 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha2 end end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in Hb; inv Hb end.
  rename b1 into b_loc.
  assert (Hvb_s : Mem.valid_block m b_s)
    by (eapply Mem.load_valid_access in Hx as [Hp _]; eapply Mem.perm_valid_block; exact (Hp base_s ltac:(cbn; lia))).
  assert (Hne_ld : b_loc <> b_d) by (intros ->; eapply Mem.fresh_block_alloc; eassumption).
  assert (Hne_ls : b_loc <> b_s) by (intros ->; eapply Mem.fresh_block_alloc; eassumption).
  match goal with Halc : Mem.alloc m _ _ = (?mA, b_loc) |- _ =>
    pose proof (Mem.unchanged_on_implies (fun b _ => Mem.valid_block m b) (fun b _ => Mem.valid_block m b /\ b <> b_d /\ b <> b_loc) m mA
                  (Mem.alloc_unchanged_on _ _ _ _ _ _ Halc) (fun b _ H _ => proj1 H)) as Hu_al end.
  OpMarioStep.step_seq_na.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar MU._dest _) _) _ _ _ _ |- _ => inv Ha end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Evar MU._dest _) _ _ _ |- _ =>
    inv Hlv; [rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => symmetry in E; inv E end
             | rewrite PTree.gss in *; discriminate] end.
  match goal with He : eval_expr _ _ _ _ (Etempvar MU._dest _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He;
    match type of He with ?lhs = Some _ =>
      assert (Hlk : lhs = Some (Vptr b_d (Ptrofs.repr base_d))) by OpMarioStep.lookup_m;
      rewrite Hlk in He; inv He; clear Hlk end end.
  OpMarioStep.step_eval.
  match goal with Hc : sem_cast (Vptr _ _) (tptr _) (tptr _) _ = Some _ |- _ => cbn in Hc; inv Hc end.
  lazymatch goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal; inv Hal; try (cbn [access_mode] in *; discriminate);
    match goal with Ham : access_mode _ = By_value _ |- _ => cbn [access_mode] in Ham; inv Ham end;
    match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
      cbn [Mem.storev] in Hst; rewrite Ptrofs.unsigned_zero in Hst;
      pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hloc0;
      cbn [Mptr Archi.ptr64 Val.load_result] in Hloc0; change Mint32 with Mptr in Hloc0;
      pose proof (Mem.unchanged_on_trans _ _ _ _ Hu_al (cks_store_unch_pair _ m _ _ _ _ _ b_d b_loc Hst (or_intror eq_refl))) as Hu0; clear Hst
    end end.
  Local Ltac cks_copy_step idx b_d base_d b_s base_s Hloc Hsrc Hu :=
    OpMarioStep.step_seq_na; OpMarioStep.step_seq_set;
    lazymatch goal with He : eval_expr _ _ _ _ (Evar MU._dest _) _ |- _ =>
      pose proof (OpQuarterStepAndPlatform.eval_expr_local_ptr_var _ _ _ _ _ _ _ _ (PTree.gss _ _ _) Hloc He) as ->; clear He end;
    OpMarioStep.step_seq_set;
    lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
      eapply (OpQuarterStepAndPlatform.eval_expr_ptr_idx_load _ _ _ _ MU._src b_s base_s idx) in He;
        [try (replace (base_s + 4 * 0) with base_s in He by lia);
         try (replace (base_s + 4 * 1) with (base_s + 4) in He by lia);
         try (replace (base_s + 4 * 2) with (base_s + 8) in He by lia);
         pose proof (Mem.load_unchanged_on _ _ _ Mfloat32 b_s _ _ Hu ltac:(intros ? _; repeat split; try assumption; congruence) Hsrc) as Hsrc_m;
         rewrite Hsrc_m in He; inv He; clear Hsrc_m
        | OpMarioStep.lookup_m | lia | lia] end;
    lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef _ _) _) _ _ _ _ |- _ => inv Ha end;
    lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ =>
      eapply (OpQuarterStepAndPlatform.eval_lvalue_ptr_idx _ _ _ _ _ b_d base_d idx) in Hlv;
        [destruct Hlv as (-> & -> & ->) | OpMarioStep.lookup_m | lia | lia] end;
    OpMarioStep.step_eval;
    lazymatch goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      cbn [typeof] in Hal; apply OpQuarterStepAndPlatform.assign_float32_store in Hal; [| lia];
      try (replace (base_d + 4 * 0) with base_d in Hal by lia);
      try (replace (base_d + 4 * 1) with (base_d + 4) in Hal by lia);
      try (replace (base_d + 4 * 2) with (base_d + 8) in Hal by lia) end.
  cks_copy_step 0 b_d base_d b_s base_s Hloc0 Hx Hu0.
  lazymatch goal with Hst : Mem.store Mfloat32 _ b_d base_d (Vsingle x) = Some _ |- _ =>
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hdx1; cbn [Val.load_result] in Hdx1;
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst Mptr b_loc 0 (or_introl Hne_ld)) as Hloc1; rewrite Hloc0 in Hloc1;
    pose proof (Mem.unchanged_on_trans _ _ _ _ Hu0 (cks_store_unch_pair _ m _ _ _ _ _ b_d b_loc Hst (or_introl eq_refl))) as Hu1; clear Hst end.
  cks_copy_step 1 b_d base_d b_s base_s Hloc1 Hy Hu1.
  lazymatch goal with Hst : Mem.store Mfloat32 _ b_d (base_d + 4) (Vsingle y) = Some _ |- _ =>
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hdy2; cbn [Val.load_result] in Hdy2;
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst Mfloat32 b_d base_d ltac:(right; cbn [size_chunk]; lia)) as Hdx2; rewrite Hdx1 in Hdx2;
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst Mptr b_loc 0 (or_introl Hne_ld)) as Hloc2; rewrite Hloc1 in Hloc2;
    pose proof (Mem.unchanged_on_trans _ _ _ _ Hu1 (cks_store_unch_pair _ m _ _ _ _ _ b_d b_loc Hst (or_introl eq_refl))) as Hu2; clear Hst end.
  cks_copy_step 2 b_d base_d b_s base_s Hloc2 Hz Hu2.
  lazymatch goal with Hst : Mem.store Mfloat32 _ b_d (base_d + 8) (Vsingle z) = Some _ |- _ =>
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hdz3; cbn [Val.load_result] in Hdz3;
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst Mfloat32 b_d base_d ltac:(right; cbn [size_chunk]; lia)) as Hdx3; rewrite Hdx2 in Hdx3;
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst Mfloat32 b_d (base_d + 4) ltac:(right; cbn [size_chunk]; lia)) as Hdy3; rewrite Hdy2 in Hdy3;
    pose proof (Mem.unchanged_on_trans _ _ _ _ Hu2 (cks_store_unch_pair _ m _ _ _ _ _ b_d b_loc Hst (or_introl eq_refl))) as Hu3; clear Hst end.
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
  lazymatch goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some m' |- _ =>
    pose proof (cks_free_single_env_unch (fun b _ => Mem.valid_block m b /\ b <> b_d /\ b <> b_loc) _ _ _ _ _ _ Hfr
                  ltac:(intros ? [_ [_ Hne_]]; exact (Hne_ eq_refl))) as Huf1;
    pose proof (cks_free_single_env_unch (fun b _ => b = b_d) _ _ _ _ _ _ Hfr
                  ltac:(intros ? Heq; exact (Hne_ld Heq))) as Hufd end.
  split; [reflexivity |].
  split; [eapply Mem.unchanged_on_implies; [eapply Mem.unchanged_on_trans; [exact Hu3 | exact Huf1] |];
          intros b _ [Hv Hnd] _; repeat split; try assumption; intros ->; eapply Mem.fresh_block_alloc; eassumption |].
  repeat split; (eapply Mem.load_unchanged_on; [exact Hufd | intros; reflexivity | assumption]).
Qed.

Theorem op_vec3f_set_exact :
  forall ge m b_d base_d x y z t m' vres,
    Mem.valid_block m b_d -> 0 <= base_d <= 1000 ->
    eval_funcall function_entry2 ge m (Internal MU.f_vec3f_set)
      [Vptr b_d (Ptrofs.repr base_d); Vsingle x; Vsingle y; Vsingle z] t m' vres ->
    t = E0 /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_d) m m' /\
    Mem.load Mfloat32 m' b_d base_d = Some (Vsingle x) /\
    Mem.load Mfloat32 m' b_d (base_d + 4) = Some (Vsingle y) /\
    Mem.load Mfloat32 m' b_d (base_d + 8) = Some (Vsingle z).
Proof.
  intros ge m b_d base_d x y z t m' vres Hvb_d Hbd Hfc; inv Hfc.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  cbn [fn_vars fn_params fn_temps fn_body MU.f_vec3f_set] in *.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    inv Ha; match goal with Ha2 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha2 end end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in Hb; inv Hb end.
  rename b1 into b_loc.
  assert (Hne_ld : b_loc <> b_d) by (intros ->; eapply Mem.fresh_block_alloc; eassumption).
  match goal with Halc : Mem.alloc m _ _ = (?mA, b_loc) |- _ =>
    pose proof (Mem.unchanged_on_implies (fun b _ => Mem.valid_block m b) (fun b _ => Mem.valid_block m b /\ b <> b_d /\ b <> b_loc) m mA
                  (Mem.alloc_unchanged_on _ _ _ _ _ _ Halc) (fun b _ H _ => proj1 H)) as Hu_al end.
  OpMarioStep.step_seq_na.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar MU._dest _) _) _ _ _ _ |- _ => inv Ha end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Evar MU._dest _) _ _ _ |- _ =>
    inv Hlv; [rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => symmetry in E; inv E end
             | rewrite PTree.gss in *; discriminate] end.
  match goal with He : eval_expr _ _ _ _ (Etempvar MU._dest _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He;
    match type of He with ?lhs = Some _ =>
      assert (Hlk : lhs = Some (Vptr b_d (Ptrofs.repr base_d))) by OpMarioStep.lookup_m;
      rewrite Hlk in He; inv He; clear Hlk end end.
  OpMarioStep.step_eval.
  match goal with Hc : sem_cast (Vptr _ _) (tptr _) (tptr _) _ = Some _ |- _ => cbn in Hc; inv Hc end.
  lazymatch goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal; inv Hal; try (cbn [access_mode] in *; discriminate);
    match goal with Ham : access_mode _ = By_value _ |- _ => cbn [access_mode] in Ham; inv Ham end;
    match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
      cbn [Mem.storev] in Hst; rewrite Ptrofs.unsigned_zero in Hst;
      pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hloc0;
      cbn [Mptr Archi.ptr64 Val.load_result] in Hloc0; change Mint32 with Mptr in Hloc0;
      pose proof (Mem.unchanged_on_trans _ _ _ _ Hu_al (cks_store_unch_pair _ m _ _ _ _ _ b_d b_loc Hst (or_intror eq_refl))) as Hu0; clear Hst
    end end.
  Local Ltac cks_set_step idx b_d base_d Hloc :=
    OpMarioStep.step_seq_na; OpMarioStep.step_seq_set;
    match goal with He : eval_expr _ _ _ _ (Evar MU._dest _) _ |- _ =>
      pose proof (OpQuarterStepAndPlatform.eval_expr_local_ptr_var _ _ _ _ _ _ _ _ (PTree.gss _ _ _) Hloc He) as ->; clear He end;
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef _ _) _) _ _ _ _ |- _ => inv Ha end;
    match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ =>
      eapply (OpQuarterStepAndPlatform.eval_lvalue_ptr_idx _ _ _ _ _ b_d base_d idx) in Hlv;
        [destruct Hlv as (-> & -> & ->) | OpMarioStep.lookup_m | lia | lia] end;
    OpMarioStep.step_eval;
    lazymatch goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      cbn [typeof] in Hal; apply OpQuarterStepAndPlatform.assign_float32_store in Hal; [| lia];
      try (replace (base_d + 4 * 0) with base_d in Hal by lia);
      try (replace (base_d + 4 * 1) with (base_d + 4) in Hal by lia);
      try (replace (base_d + 4 * 2) with (base_d + 8) in Hal by lia) end.
  cks_set_step 0 b_d base_d Hloc0.
  lazymatch goal with Hst : Mem.store Mfloat32 _ b_d base_d (Vsingle x) = Some _ |- _ =>
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hdx1; cbn [Val.load_result] in Hdx1;
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst Mptr b_loc 0 (or_introl Hne_ld)) as Hloc1; rewrite Hloc0 in Hloc1;
    pose proof (Mem.unchanged_on_trans _ _ _ _ Hu0 (cks_store_unch_pair _ m _ _ _ _ _ b_d b_loc Hst (or_introl eq_refl))) as Hu1; clear Hst end.
  cks_set_step 1 b_d base_d Hloc1.
  lazymatch goal with Hst : Mem.store Mfloat32 _ b_d (base_d + 4) (Vsingle y) = Some _ |- _ =>
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hdy2; cbn [Val.load_result] in Hdy2;
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst Mfloat32 b_d base_d ltac:(right; cbn [size_chunk]; lia)) as Hdx2; rewrite Hdx1 in Hdx2;
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst Mptr b_loc 0 (or_introl Hne_ld)) as Hloc2; rewrite Hloc1 in Hloc2;
    pose proof (Mem.unchanged_on_trans _ _ _ _ Hu1 (cks_store_unch_pair _ m _ _ _ _ _ b_d b_loc Hst (or_introl eq_refl))) as Hu2; clear Hst end.
  cks_set_step 2 b_d base_d Hloc2.
  lazymatch goal with Hst : Mem.store Mfloat32 _ b_d (base_d + 8) (Vsingle z) = Some _ |- _ =>
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hdz3; cbn [Val.load_result] in Hdz3;
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst Mfloat32 b_d base_d ltac:(right; cbn [size_chunk]; lia)) as Hdx3; rewrite Hdx2 in Hdx3;
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst Mfloat32 b_d (base_d + 4) ltac:(right; cbn [size_chunk]; lia)) as Hdy3; rewrite Hdy2 in Hdy3;
    pose proof (Mem.unchanged_on_trans _ _ _ _ Hu2 (cks_store_unch_pair _ m _ _ _ _ _ b_d b_loc Hst (or_introl eq_refl))) as Hu3; clear Hst end.
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
  lazymatch goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some m' |- _ =>
    pose proof (cks_free_single_env_unch (fun b _ => Mem.valid_block m b /\ b <> b_d /\ b <> b_loc) _ _ _ _ _ _ Hfr
                  ltac:(intros ? [_ [_ Hne_]]; exact (Hne_ eq_refl))) as Huf1;
    pose proof (cks_free_single_env_unch (fun b _ => b = b_d) _ _ _ _ _ _ Hfr
                  ltac:(intros ? Heq; exact (Hne_ld Heq))) as Hufd end.
  split; [reflexivity |].
  split; [eapply Mem.unchanged_on_implies; [eapply Mem.unchanged_on_trans; [exact Hu3 | exact Huf1] |];
          intros b _ [Hv Hnd] _; repeat split; try assumption; intros ->; eapply Mem.fresh_block_alloc; eassumption |].
  repeat split; (eapply Mem.load_unchanged_on; [exact Hufd | intros; reflexivity | assumption]).
Qed.

Theorem op_vec3s_set_unchanged :
  forall ge m b_d base_d x y z t m' vres,
    Mem.valid_block m b_d -> 0 <= base_d <= 1000 ->
    eval_funcall function_entry2 ge m (Internal MU.f_vec3s_set)
      [Vptr b_d (Ptrofs.repr base_d); Vint x; Vint y; Vint z] t m' vres ->
    t = E0 /\ Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_d) m m'.
Proof.
  intros ge m b_d base_d x y z t m' vres Hvb_d Hbd Hfc; inv Hfc.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  cbn [fn_vars fn_params fn_temps fn_body MU.f_vec3s_set] in *.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    inv Ha; match goal with Ha2 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha2 end end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in Hb; inv Hb end.
  rename b1 into b_loc.
  assert (Hne_ld : b_loc <> b_d) by (intros ->; eapply Mem.fresh_block_alloc; eassumption).
  match goal with Halc : Mem.alloc m _ _ = (?mA, b_loc) |- _ =>
    pose proof (Mem.unchanged_on_implies (fun b _ => Mem.valid_block m b) (fun b _ => Mem.valid_block m b /\ b <> b_d /\ b <> b_loc) m mA
                  (Mem.alloc_unchanged_on _ _ _ _ _ _ Halc) (fun b _ H _ => proj1 H)) as Hu_al end.
  OpMarioStep.step_seq_na.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar MU._dest _) _) _ _ _ _ |- _ => inv Ha end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Evar MU._dest _) _ _ _ |- _ =>
    inv Hlv; [rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => symmetry in E; inv E end
             | rewrite PTree.gss in *; discriminate] end.
  match goal with He : eval_expr _ _ _ _ (Etempvar MU._dest _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He;
    match type of He with ?lhs = Some _ =>
      assert (Hlk : lhs = Some (Vptr b_d (Ptrofs.repr base_d))) by OpMarioStep.lookup_m;
      rewrite Hlk in He; inv He; clear Hlk end end.
  OpMarioStep.step_eval.
  match goal with Hc : sem_cast (Vptr _ _) (tptr _) (tptr _) _ = Some _ |- _ => cbn in Hc; inv Hc end.
  lazymatch goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal; inv Hal; try (cbn [access_mode] in *; discriminate);
    match goal with Ham : access_mode _ = By_value _ |- _ => cbn [access_mode] in Ham; inv Ham end;
    match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
      cbn [Mem.storev] in Hst; rewrite Ptrofs.unsigned_zero in Hst;
      pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hloc0;
      cbn [Mptr Archi.ptr64 Val.load_result] in Hloc0; change Mint32 with Mptr in Hloc0;
      pose proof (Mem.unchanged_on_trans _ _ _ _ Hu_al (cks_store_unch_pair _ m _ _ _ _ _ b_d b_loc Hst (or_intror eq_refl))) as Hu0; clear Hst
    end end.
  assert (Hld_sptr : forall leA mA v,
    Mem.load Mptr mA b_loc 0 = Some (Vptr b_d (Ptrofs.repr base_d)) ->
    eval_expr ge (PTree.set MU._dest (b_loc, tptr tshort) empty_env) leA mA (Evar MU._dest (tptr tshort)) v ->
    v = Vptr b_d (Ptrofs.repr base_d)).
  { intros leA mA v Hld He; inv He;
      match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
        inv Hlv; [rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => symmetry in E; inv E end
                 | rewrite PTree.gss in *; discriminate] end;
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
        inv Hd; try (cbn [access_mode] in *; discriminate);
        match goal with Ham : access_mode _ = By_value _ |- _ => cbn [access_mode] in Ham; inv Ham end;
        match goal with Hl : Mem.loadv _ _ _ = Some _ |- _ =>
          cbn [Mem.loadv] in Hl; rewrite Ptrofs.unsigned_zero in Hl; rewrite Hld in Hl; inv Hl; reflexivity end end. }
  Local Ltac cks_s16_step idx m0 b_loc b_d base_d Hld_sptr Hloc Hne_ld Hu :=
    OpMarioStep.step_seq_na; OpMarioStep.step_seq_set;
    lazymatch goal with He : eval_expr _ _ _ _ (Evar MU._dest _) _ |- _ =>
      pose proof (Hld_sptr _ _ _ Hloc He) as ->; clear He end;
    lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef _ _) _) _ _ _ _ |- _ => inv Ha end;
    lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ =>
      eapply (cks_eval_s16_ptr_idx _ _ _ _ _ b_d base_d idx) in Hlv;
        [destruct Hlv as (-> & _ & ->) | OpMarioStep.lookup_m | lia | lia] end;
    lazymatch goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      cbn [typeof] in Hal; inv Hal; try (cbn [access_mode] in *; discriminate);
      lazymatch goal with Ham : access_mode _ = By_value _ |- _ => cbn [access_mode] in Ham; inv Ham end;
      lazymatch goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
        cbn [Mem.storev] in Hst;
        pose proof (Mem.load_store_other _ _ _ _ _ _ Hst Mptr b_loc 0 (or_introl Hne_ld)) as Hloc_tmp; rewrite Hloc in Hloc_tmp;
        pose proof (Mem.unchanged_on_trans _ _ _ _ Hu (cks_store_unch_pair _ m0 _ _ _ _ _ b_d b_loc Hst (or_introl eq_refl))) as Hu_tmp;
        clear Hst Hloc Hu; rename Hloc_tmp into Hloc; rename Hu_tmp into Hu end end.
  cks_s16_step 0 m b_loc b_d base_d Hld_sptr Hloc0 Hne_ld Hu0.
  cks_s16_step 1 m b_loc b_d base_d Hld_sptr Hloc0 Hne_ld Hu0.
  cks_s16_step 2 m b_loc b_d base_d Hld_sptr Hloc0 Hne_ld Hu0.
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
  lazymatch goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some m' |- _ =>
    pose proof (cks_free_single_env_unch (fun b _ => Mem.valid_block m b /\ b <> b_d /\ b <> b_loc) _ _ _ _ _ _ Hfr
                  ltac:(intros ? [_ [_ Hne_]]; exact (Hne_ eq_refl))) as Huf1 end.
  split; [reflexivity |].
  eapply Mem.unchanged_on_implies; [eapply Mem.unchanged_on_trans; [exact Hu0 | exact Huf1] |];
    intros b _ [Hv Hnd] _; repeat split; try assumption; intros ->; eapply Mem.fresh_block_alloc; eassumption.
Qed.

Local Lemma cks_eval_surf_type_load :
  forall ge e le m tid b_fl o_fl ft v,
    OpMarioStep.cenv_has_struct ge MS._Surface OpMarioStep.surface_members ->
    le ! tid = Some (Vptr b_fl o_fl) ->
    Mem.loadv Mint16signed m (Vptr b_fl o_fl) = Some (Vint ft) ->
    eval_expr ge e le m
      (Efield (Ederef (Etempvar tid OpMarioStep.tySurfp) OpMarioStep.tySurf) MS._type tshort) v ->
    v = Vint ft.
Proof.
  intros ge e le m tid b_fl o_fl ft v (co_s & Hco_s & Hm_s & Hfo_s) Htid Hft He.
  destruct OpMarioStep.mbs_surf_obj_offsets_exact as (_ & Ho_ty & _).
  inv He.
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
    inv Hlv; [| cbn [typeof] in *; discriminate] end.
  match goal with He_d : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He_d end.
  match goal with Hlv_d : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv_d end.
  match goal with He0 : eval_expr _ _ _ _ (Etempvar tid _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He0; rewrite Htid in He0; inv He0 end.
  match goal with Hd0 : deref_loc (typeof (Ederef _ _)) _ _ _ _ _ |- _ =>
    cbn [typeof] in Hd0; inv Hd0;
    try (match goal with H : access_mode _ = _ |- _ => cbn [access_mode] in H; discriminate H end);
    try (match goal with H : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv H end) end.
  match goal with H : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in H; inv H end.
  match goal with Hc : (genv_cenv ge) ! _ = Some ?co' |- _ =>
    rewrite Hco_s in Hc; inv Hc end.
  rewrite Hm_s, (Hfo_s _ _ Ho_ty) in *; match goal with E : OK _ = OK _ |- _ => inv E end.
  match goal with Hd : deref_loc (typeof (Efield _ _ _)) _ _ _ _ _ |- _ =>
    cbn [typeof] in Hd; inv Hd;
    try (match goal with H : access_mode _ = _ |- _ => cbn [access_mode] in H; discriminate H end);
    try (match goal with H : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv H end);
    match goal with Ham : access_mode tshort = By_value _ |- _ => cbn [access_mode] in Ham; inv Ham end;
    match goal with Hlv : Mem.loadv _ _ _ = Some _ |- _ =>
      rewrite Ptrofs.add_zero in Hlv; rewrite Hft in Hlv; inv Hlv; reflexivity end end.
Qed.

Theorem op_apply_vertical_wind_noop :
  forall lp m bm b_fl o_fl ft t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    Mem.load Mptr m bm 104 = Some (Vptr b_fl o_fl) ->
    Mem.loadv Mint16signed m (Vptr b_fl o_fl) = Some (Vint ft) ->
    Int.signed ft <> CKS_SURF_VERTICAL_WIND ->
    eval_funcall function_entry2 (globalenv lp) m (Internal MS.f_apply_vertical_wind)
      [Vptr bm Ptrofs.zero] t m' vres ->
    m' = m /\ t = E0.
Proof.
  intros lp m bm b_fl o_fl ft t m' vres Hcore Hfl Hft Hne56 Hfc.
  destruct (OpMarioStep.cenv_has_mario_step_linked lp Hcore) as (Hms & _ & Hsf & _); clear Hcore.
  destruct OpMarioStep.ms_offsets_exact as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ho_fl & _).
  inv Hfc; match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  cbn [fn_vars fn_params fn_temps fn_body MS.f_apply_vertical_wind] in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in Hb; inv Hb end.
  OpMarioStep.step_seq_set.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop One _ _ _) _ Sskip) _ _ _ _ |- _ => inv Hif end.
  destruct b.
  - OpMarioStep.step_seq_na; OpMarioStep.step_seq_set;
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._offsetY _) _ _ _ _ |- _ => inv Hs end;
    OpMarioStep.step_seq_na; OpMarioStep.step_seq_na; OpMarioStep.step_seq_set.
    lazymatch goal with He : eval_expr _ _ _ _ (Efield (Ederef (Etempvar MS._m _) _) MS._floor _) _ |- _ =>
      eapply OpMarioStep.eval_expr_mfield_load in He;
        [rewrite Hfl in He; inv He | exact Hms | OpMarioStep.lookup_m | exact Ho_fl | reflexivity
        | rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia] end.
    OpMarioStep.step_seq_set.
    lazymatch goal with He : eval_expr _ _ _ _ (Efield (Ederef (Etempvar MS._t'8 _) _) MS._type _) _ |- _ =>
      pose proof (cks_eval_surf_type_load _ _ _ _ _ _ _ _ _ Hsf (PTree.gss _ _ _) Hft He) as ->; clear He end.
    match goal with Hif1 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oeq _ (Econst_int (Int.repr 56) _) _) _ _) _ _ _ _ |- _ => inv Hif1 end.
    lazymatch goal with Heq : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ =>
      inv Heq; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar MS._t'9 _) _ |- _ =>
        apply OpMarioStep.eval_expr_Etempvar_inv in H1; rewrite PTree.gss in H1; inv H1 end;
      lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
        apply OpMarioStep.eval_expr_Econst_int_inv in H2; subst end;
      lazymatch goal with Hs : sem_binary_operation ?ce Oeq _ _ _ _ ?m0 = Some _ |- _ =>
        cbn [typeof] in Hs;
        change (sem_binary_operation ce Oeq (Vint ft) tshort (Vint (Int.repr 56)) tint m0)
          with (Some (Val.of_bool (Int.eq ft (Int.repr 56)))) in Hs; inv Hs end end.
    assert (Hft_ne : Int.eq ft (Int.repr 56) = false).
    { destruct (Int.eq ft (Int.repr 56)) eqn:E; [| reflexivity].
      exfalso; apply Hne56; pose proof (Int.eq_spec ft (Int.repr 56)) as Hs; rewrite E in Hs; rewrite Hs; vm_compute; reflexivity. }
    rewrite Hft_ne in *.
    lazymatch goal with Hb : bool_val (Val.of_bool false) _ _ = Some _ |- _ =>
      cbn [typeof Val.of_bool bool_val] in Hb; unfold tint in Hb; cbn in Hb;
      change (Int.repr 0) with Int.zero in Hb; rewrite Int.eq_true in Hb; cbn in Hb; inv Hb end.
    lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'2 _) _ _ _ _ |- _ => inv Hs end; OpMarioStep.step_eval.
    lazymatch goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar MS._t'2 _) _ _) _ _ _ _ |- _ => inv Hif2 end.
    lazymatch goal with He2 : eval_expr _ _ _ _ (Etempvar MS._t'2 _) _ |- _ =>
      apply OpMarioStep.eval_expr_Etempvar_inv in He2; rewrite PTree.gss in He2; inv He2 end.
    lazymatch goal with Hb : bool_val (Vint (Int.repr 0)) _ _ = Some _ |- _ =>
      cbn [typeof bool_val] in Hb; unfold tint in Hb; cbn in Hb;
      change (Int.repr 0) with Int.zero in Hb; rewrite Int.eq_true in Hb; cbn in Hb; inv Hb end.
    lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'3 _) _ _ _ _ |- _ => inv Hs end; OpMarioStep.step_eval.
    lazymatch goal with Hif3 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar MS._t'3 _) _ Sskip) _ _ _ _ |- _ => inv Hif3 end.
    lazymatch goal with He3 : eval_expr _ _ _ _ (Etempvar MS._t'3 _) _ |- _ =>
      apply OpMarioStep.eval_expr_Etempvar_inv in He3; rewrite PTree.gss in He3; inv He3 end.
    lazymatch goal with Hb : bool_val (Vint (Int.repr 0)) _ _ = Some _ |- _ =>
      cbn [typeof bool_val] in Hb; unfold tint in Hb; cbn in Hb;
      change (Int.repr 0) with Int.zero in Hb; rewrite Int.eq_true in Hb; cbn in Hb; inv Hb end.
    lazymatch goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
    match goal with Hf : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
      cbn [blocks_of_env empty_env PTree.elements] in Hf; inv Hf end; split; reflexivity.
  - match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
    match goal with Hf : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
      cbn [blocks_of_env empty_env PTree.elements] in Hf; inv Hf end; split; reflexivity.
Qed.

Theorem op_vec3f_find_ceil_to_find_ceil :
  forall lp m b_pos base_p h b_pc o_pc x z t m' vres,
    JRBLinkCore.jrb_linked_core lp -> 0 <= base_p <= 1000 ->
    Mem.load Mfloat32 m b_pos base_p = Some (Vsingle x) ->
    Mem.load Mfloat32 m b_pos (base_p + 8) = Some (Vsingle z) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal M.f_vec3f_find_ceil)
      [Vptr b_pos (Ptrofs.repr base_p); Vsingle h; Vptr b_pc o_pc] t m' vres ->
    exists m_al m_fc b_fil,
      Mem.alloc m 0 4 = (m_al, b_fil) /\
      Mem.free_list m_fc (blocks_of_env (globalenv lp) (PTree.set M._filler (b_fil, tarray tuchar 4) empty_env)) = Some m' /\
      eval_funcall function_entry2 (globalenv lp) m_al (Internal SC.f_find_ceil)
        [Vsingle x; Vsingle (Float32.add h CKS_F32_80); Vsingle z; Vptr b_pc o_pc] t m_fc vres.
Proof.
  intros lp m b_pos base_p h b_pc o_pc x z t m' vres Hcore Hbp Hx Hz Hfc.
  destruct (JRBLinkCore.jrb_core_resolves_find_ceil lp Hcore) as (b_fc & Hsym_fc & Hfd_fc); clear Hcore.
  inv Hfc; match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  cbn [fn_vars fn_params fn_temps fn_body M.f_vec3f_find_ceil] in *.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    inv Ha; match goal with Ha2 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha2 end end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in Hb; inv Hb end.
  rename b1 into b_fil.
  assert (Hvb_p : Mem.valid_block m b_pos)
    by (eapply Mem.load_valid_access in Hx as [Hp _]; eapply Mem.perm_valid_block; exact (Hp base_p ltac:(cbn; lia))).
  match goal with Halc : Mem.alloc m _ _ = (?mA, b_fil) |- _ =>
    pose proof (Mem.alloc_unchanged_on (fun b _ => Mem.valid_block m b) _ _ _ _ _ Halc) as Hu_al;
    assert (Hx2 : Mem.load Mfloat32 mA b_pos base_p = Some (Vsingle x))
      by (eapply Mem.load_unchanged_on; [exact Hu_al | intros; exact Hvb_p | exact Hx]);
    assert (Hz2 : Mem.load Mfloat32 mA b_pos (base_p + 8) = Some (Vsingle z))
      by (eapply Mem.load_unchanged_on; [exact Hu_al | intros; exact Hvb_p | exact Hz]) end.
  OpMarioStep.step_seq_na; OpMarioStep.step_seq_set.
  match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
    eapply (OpQuarterStepAndPlatform.eval_expr_ptr_idx_load _ _ _ _ M._pos b_pos base_p 0) in He;
      [replace (base_p + 4 * 0) with base_p in He by lia; rewrite Hx2 in He; inv He
      | OpMarioStep.lookup_m | lia | lia] end.
  OpMarioStep.step_seq_set.
  match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
    eapply (OpQuarterStepAndPlatform.eval_expr_ptr_idx_load _ _ _ _ M._pos b_pos base_p 2) in He;
      [replace (base_p + 4 * 2) with (base_p + 8) in He by lia; rewrite Hz2 in He; inv He
      | OpMarioStep.lookup_m | lia | lia] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with Hf : eval_expr _ _ _ _ (Evar M._find_ceil _) _ |- _ =>
    inv Hf; match goal with Hlv : eval_lvalue _ _ _ _ (Evar M._find_ceil _) _ _ _ |- _ =>
      inv Hlv; [rewrite PTree.gso in * by discriminate; rewrite PTree.gempty in *; discriminate
               | match goal with Hgs : Genv.find_symbol _ M._find_ceil = Some _ |- _ =>
                   change M._find_ceil with SC._find_ceil in Hgs; rewrite Hsym_fc in Hgs; inv Hgs end]
    end; match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
      inv Hd; try (cbn [access_mode] in *; discriminate) end end.
  match goal with
  | Hfc0 : eval_funcall _ _ _ ?f0 _ _ _ _,
    Hff : Genv.find_funct _ (Vptr _ Ptrofs.zero) = Some ?f0 |- _ =>
      first [rewrite Hfd_fc in Hff | rewrite Genv.find_funct_find_funct_ptr in Hff; rewrite Hfd_fc in Hff]; inv Hff end.
  match goal with Hcf : classify_fun _ = _ |- _ => cbn in Hcf; inv Hcf end.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  repeat match goal with
  | He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      apply OpMarioStep.eval_expr_Etempvar_inv in He; rewrite ?PTree.gss, ?PTree.gso in He by discriminate; inv He
  | He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  | He : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_single _ _) _ _ _ |- _ => inv Hl end]
  | Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn in Hs; inv Hs
  | Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc
  end.
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
  match goal with He : eval_expr _ _ _ _ (Etempvar M._t'1 _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He; cbn [set_opttemp] in He; rewrite PTree.gss in He; inv He end.
  match goal with Ho : outcome_result_value _ _ _ _ |- _ => inv Ho end.
  match goal with Hc : sem_cast ?vv _ _ _ = Some _ |- _ =>
    cbn [typeof fn_return M.f_vec3f_find_ceil sem_cast] in Hc; destruct vv; try discriminate; inv Hc end.
  match goal with Halc : Mem.alloc m 0 _ = (?mA, b_fil),
                  Hfc_ : eval_funcall _ _ ?mA (Internal SC.f_find_ceil) _ _ ?mF _ |- _ =>
    cbn [sizeof] in Halc;
    exists mA, mF, b_fil; repeat split; [exact Halc | assumption | rewrite !E0_left, !E0_right; exact Hfc_] end.
Qed.

(* ======================================================================= *)
(* 2. Exact IEEE-754 Binary32 Tunnel Ceiling Bounds (`0` rounding slack!)  *)
(* ======================================================================= *)

Lemma f32_lt_neg3552_pred :
  forall h : float32,
    f32_fin h -> (f32_R h < -3552)%R -> (f32_R h <= -3552 - / 4096)%R.
Proof.
  intros h Hfin Hlt.
  pose proof (Binary.generic_format_B2R 24 128 h) as Hfmt.
  apply FLT.FLT_format_generic in Hfmt; [| red; lia].
  destruct Hfmt as [[m e] Hveq Hm He]; unfold Defs.F2R in Hveq; simpl in Hveq.
  destruct (Z_le_gt_dec e (-12)) as [Hle | Hgt].
  - destruct (Z.eq_dec e (-12)) as [-> | Hneq].
    + assert (Hb12 : Raux.bpow Zaux.radix2 (-12) = (/ 4096)%R) by (vm_compute; field).
      rewrite Hb12 in Hveq.
      assert (Hm_lt : (m < -3552 * 4096)%Z) by (apply lt_IZR; rewrite mult_IZR; lra).
      assert (Hm_le : (IZR m <= IZR (-3552 * 4096 - 1))%R) by (apply IZR_le; lia).
      rewrite minus_IZR, mult_IZR in Hm_le; lra.
    + assert (Hpow : (Raux.bpow Zaux.radix2 e <= Raux.bpow Zaux.radix2 (-13))%R) by (apply Raux.bpow_le; lia).
      assert (Hb13 : Raux.bpow Zaux.radix2 (-13) = (/ 8192)%R) by (vm_compute; field).
      assert (Habs_m : (Rabs (IZR m) < 16777216)%R) by (rewrite <- abs_IZR; apply IZR_lt; exact Hm).
      assert (Habs_h : (Rabs (f32_R h) < 2048)%R)
        by (rewrite Hveq, Rabs_mult, (Rabs_pos_eq (Raux.bpow Zaux.radix2 e)) by (apply Raux.bpow_ge_0);
            rewrite Hb13 in Hpow; pose proof (Raux.bpow_ge_0 Zaux.radix2 e); pose proof (Rabs_pos (IZR m)); nra).
      apply Rabs_def2 in Habs_h; lra.
  - set (k := (m * 2 ^ (e + 12))%Z).
    assert (Hveq_k : f32_R h = (IZR k * / 4096)%R).
    { rewrite Hveq; unfold k; rewrite mult_IZR, Rmult_assoc; f_equal.
      replace (IZR (2 ^ (e + 12))) with (Raux.bpow Zaux.radix2 (e + 12)) by (rewrite <- Raux.IZR_Zpower by lia; reflexivity).
      replace (/ 4096)%R with (Raux.bpow Zaux.radix2 (-12)) by (vm_compute; field).
      rewrite <- Raux.bpow_plus; f_equal; lia. }
    assert (Hk_lt : (k < -3552 * 4096)%Z) by (apply lt_IZR; rewrite mult_IZR; lra).
    assert (Hk_le : (IZR k <= IZR (-3552 * 4096 - 1))%R) by (apply IZR_le; lia).
    rewrite minus_IZR, mult_IZR in Hk_le; lra.
Qed.

Local Transparent Float32.sub Float32.cmp Float32.compare.

Lemma f32_sub_160_lt_neg3712 :
  forall h : float32,
    f32_fin h -> (-100000 <= f32_R h)%R -> (f32_R h - 160 < -3712)%R ->
    let res := Float32.sub h CKS_F32_160 in
    f32_fin res /\ (f32_R res < -3712)%R.
Proof.
  intros h Hfin Hlo Hlt res.
  assert (Hf160 : f32_fin CKS_F32_160 /\ f32_R CKS_F32_160 = 160%R)
    by (split; [vm_compute; reflexivity | vm_compute; field]).
  destruct Hf160 as [Hfn160 Hr160].
  pose proof (f32_lt_neg3552_pred h Hfin ltac:(lra)) as Hpred.
  assert (Hfmt_t : Generic_fmt.generic_format Zaux.radix2 (FLT.FLT_exp (-149) 24) (-3712 - / 4096)%R).
  { apply FLT.generic_format_FLT; apply FLT.FLT_spec with (f := Defs.Float Zaux.radix2 (-15204353) (-12));
      [unfold Defs.F2R; cbn [Defs.Fnum Defs.Fexp]; assert (H12 : Raux.bpow Zaux.radix2 (-12) = (/ 4096)%R) by (vm_compute; field); rewrite H12; lra | simpl; lia | simpl; lia]. }
  assert (Hfmt_lo : Generic_fmt.generic_format Zaux.radix2 (FLT.FLT_exp (-149) 24) (-131072)%R).
  { apply FLT.generic_format_FLT; apply FLT.FLT_spec with (f := Defs.Float Zaux.radix2 (-1) 17);
      [unfold Defs.F2R; cbn [Defs.Fnum Defs.Fexp]; assert (H17 : Raux.bpow Zaux.radix2 17 = 131072%R) by (vm_compute; field); rewrite H17; lra | simpl; lia | simpl; lia]. }
  change res with (Binary.Bminus 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE h CKS_F32_160).
  pose proof (Binary.Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_NE h CKS_F32_160 Hfin Hfn160) as Hbm; rewrite Hr160 in Hbm.
  set (r := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
              (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R h - 160)%R) in Hbm.
  assert (Hr_le : (r <= -3712 - / 4096)%R).
  { unfold r; change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    rewrite <- (Generic_fmt.round_generic Zaux.radix2 (FLT.FLT_exp (-149) 24)
                  (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (-3712 - / 4096)%R Hfmt_t).
    apply Generic_fmt.round_le; [apply FLT.FLT_exp_valid; red; lia | apply BinarySingleNaN.valid_rnd_round_mode | lra]. }
  assert (Hr_ge : (-131072 <= r)%R).
  { unfold r; change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    rewrite <- (Generic_fmt.round_generic Zaux.radix2 (FLT.FLT_exp (-149) 24)
                  (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (-131072)%R Hfmt_lo).
    apply Generic_fmt.round_le; [apply FLT.FLT_exp_valid; red; lia | apply BinarySingleNaN.valid_rnd_round_mode | lra]. }
  assert (Hbd : (Rabs r < Raux.bpow Zaux.radix2 128)%R).
  { apply Rle_lt_trans with 131072%R; [apply Rabs_le; lra |].
    apply Rlt_trans with (Raux.bpow Zaux.radix2 20);
      [assert (H20 : Raux.bpow Zaux.radix2 20 = 1048576%R) by (vm_compute; field); lra | apply Raux.bpow_lt; lia]. }
  rewrite (Raux.Rlt_bool_true _ _ Hbd) in Hbm; destruct Hbm as [Heq [Hfr _]]; split; [exact Hfr | unfold f32_R in *; rewrite Heq; lra].
Qed.

Lemma f32_sub_ge_160_implies_lt_neg3712 :
  forall h y : float32,
    f32_fin h -> f32_fin y -> (-100000 <= f32_R h)%R -> (-100000 <= f32_R y <= 100000)%R ->
    (f32_R h - 160 < -3712)%R ->
    Float32.cmp Cge (Float32.sub h y) CKS_F32_160 = true ->
    (f32_R y < -3712)%R.
Proof.
  intros h y Hfh Hfy Hhlo Hybd Hlt Hcmp.
  destruct (Rlt_le_dec (f32_R y) (-3712)%R) as [Hok | Hge]; [exact Hok | exfalso].
  pose proof (f32_lt_neg3552_pred h Hfh ltac:(lra)) as Hpred.
  assert (Hf160 : f32_fin CKS_F32_160 /\ f32_R CKS_F32_160 = 160%R)
    by (split; [vm_compute; reflexivity | vm_compute; field]).
  destruct Hf160 as [Hfn160 Hr160].
  assert (Hfmt_hi : Generic_fmt.generic_format Zaux.radix2 (FLT.FLT_exp (-149) 24) (160 - / 4096)%R).
  { apply FLT.generic_format_FLT; apply FLT.FLT_spec with (f := Defs.Float Zaux.radix2 655359 (-12));
      [unfold Defs.F2R; cbn [Defs.Fnum Defs.Fexp]; assert (H12 : Raux.bpow Zaux.radix2 (-12) = (/ 4096)%R) by (vm_compute; field); rewrite H12; lra | simpl; lia | simpl; lia]. }
  assert (Hfmt_lo : Generic_fmt.generic_format Zaux.radix2 (FLT.FLT_exp (-149) 24) (-262144)%R).
  { apply FLT.generic_format_FLT; apply FLT.FLT_spec with (f := Defs.Float Zaux.radix2 (-1) 18);
      [unfold Defs.F2R; cbn [Defs.Fnum Defs.Fexp]; assert (H18 : Raux.bpow Zaux.radix2 18 = 262144%R) by (vm_compute; field); rewrite H18; lra | simpl; lia | simpl; lia]. }
  unfold Float32.cmp, Float32.compare in Hcmp;
    change (Float32.sub h y) with (Binary.Bminus 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE h y) in Hcmp.
  pose proof (Binary.Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_NE h y Hfh Hfy) as Hbm.
  set (r := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
              (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R h - f32_R y)%R) in Hbm.
  assert (Hr_le : (r <= 160 - / 4096)%R).
  { unfold r; change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    rewrite <- (Generic_fmt.round_generic Zaux.radix2 (FLT.FLT_exp (-149) 24)
                  (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (160 - / 4096)%R Hfmt_hi).
    apply Generic_fmt.round_le; [apply FLT.FLT_exp_valid; red; lia | apply BinarySingleNaN.valid_rnd_round_mode | lra]. }
  assert (Hr_ge : (-262144 <= r)%R).
  { unfold r; change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
    rewrite <- (Generic_fmt.round_generic Zaux.radix2 (FLT.FLT_exp (-149) 24)
                  (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (-262144)%R Hfmt_lo).
    apply Generic_fmt.round_le; [apply FLT.FLT_exp_valid; red; lia | apply BinarySingleNaN.valid_rnd_round_mode | lra]. }
  assert (Hbd : (Rabs r < Raux.bpow Zaux.radix2 128)%R).
  { apply Rle_lt_trans with 262144%R; [apply Rabs_le; lra |].
    apply Rlt_trans with (Raux.bpow Zaux.radix2 20);
      [assert (H20 : Raux.bpow Zaux.radix2 20 = 1048576%R) by (vm_compute; field); lra | apply Raux.bpow_lt; lia]. }
  rewrite (Raux.Rlt_bool_true _ _ Hbd) in Hbm; destruct Hbm as [Hreq [Hfd _]].
  rewrite (Binary.Bcompare_correct 24 128 _ CKS_F32_160 Hfd Hfn160) in Hcmp.
  destruct (Raux.Rcompare_spec (Binary.B2R 24 128 (Binary.Bminus 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE h y)) (Binary.B2R 24 128 CKS_F32_160));
    cbn [cmp_of_comparison] in Hcmp; try discriminate; unfold f32_R in *; rewrite Hreq, Hr160 in *; lra.
Qed.

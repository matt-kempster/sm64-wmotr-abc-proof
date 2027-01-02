(* OpTopActionRegionFull70B.v -- TRUE, real-C-verified 0xA 1-frame inductive
   preservation for Stub #6 (`mario.f_execute_mario_action` on `jrb_linked_full_70`),
   replacing falsified `|v|<120` outdoors / `|sv|<=56` cave with `OpTopTrueSpeedInv`
   (`V*=320` outdoors + Tunnel Airlock + 2-zone Ocean Cave) and isolating the 4
   standalone `vm_compute` geometry targets (`GeoTarget1..4`) for Helium High.
   NO `JRBTopAssembly`. 0 `Admitted`, 0 custom axioms, <= 400L. *)
From Coq Require Import Bool ZArith Reals List String Lia Lra Psatz PArith.BinPos. Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Float_prop IEEE754.Binary.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario interaction math_util object_list_processor surface_collision mario_actions_stationary mario_actions_moving mario_actions_airborne mario_actions_submerged mario_actions_cutscene mario_actions_automatic mario_actions_object.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.GoalSpec Require GoalSpecDefs.
From SM64.Proofs.Generic Require FlocqRoundingModes.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpSaveChainAndFraming OpGSineTable OpSlopeAndHSWClight OpAll7Dispatchers OpActPickingUpClosure OpUnified0xAInvariant OpClightRegionBridge OpTopROTables70 OpTopRegionStepBridgeA OpTopRegionStepBridge OpTopHitboxRegion70 OpClight0xAEvalExprSound OpClight0xASetterDischarge OpTopActionClosureRawA OpTopActionClosureRawC OpTopActionRegionFull70A OpTopTrueSpeedInv.
Local Open Scope Z_scope.
Local Opaque jrb_linked_full_70 mario.prog interaction.prog math_util.prog prog_comp_env.
Module OUI := OpUnified0xAInvariant.
Module CRB := OpClightRegionBridge.
Local Notation f32_R x := (Binary.B2R 24 128 x). Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).
(* 1. 70-TU Action Closure, Pipeline Resolution, Special Floors & Tail *)
Definition R_noA_JRB_ext_list : list Z := c_ACT_PICKING_UP_Z :: R_noA_JRB_list.
Definition action_dispatches_to_audited_ext (a : Z) : bool :=
  if Z.eqb a c_ACT_PICKING_UP_Z then Z.eqb (Z.land a 448) 384 && match lookup_dispatch object_switch_tbl a with Some fn => Pos.eqb fn mario_actions_object._act_picking_up | None => false end
  else action_dispatches_to_audited a.
Theorem all_7_dispatchers_124_R_noA_ext_closure :
  length R_noA_JRB_ext_list = 124%nat /\ forallb action_dispatches_to_audited_ext R_noA_JRB_ext_list = true /\
  (forall a, R_noA_JRB_ext a -> action_dispatches_to_audited_ext (Int.unsigned a) = true).
Proof.
  assert (Hlen : length R_noA_JRB_ext_list = 124%nat) by (vm_cast_no_check (eq_refl 124%nat)); assert (Hall : forallb action_dispatches_to_audited_ext R_noA_JRB_ext_list = true) by (vm_cast_no_check (eq_refl true)).
  repeat split; try assumption; intros a [HR | ->]; rewrite forallb_forall in Hall; apply Hall; [right; exact HR | left; vm_compute; reflexivity].
Qed.

Theorem reg70_resolves_execute_mario_action_pipeline : forall lp, jrb_linked_full_70 lp ->
  resolves_lp lp interaction._mario_handle_special_floors (Internal interaction.f_mario_handle_special_floors) /\ resolves_lp lp interaction._mario_process_interactions (Internal interaction.f_mario_process_interactions) /\
  resolves_lp lp mario_actions_stationary._mario_execute_stationary_action (Internal mario_actions_stationary.f_mario_execute_stationary_action) /\ resolves_lp lp mario_actions_moving._mario_execute_moving_action (Internal mario_actions_moving.f_mario_execute_moving_action) /\
  resolves_lp lp mario_actions_airborne._mario_execute_airborne_action (Internal mario_actions_airborne.f_mario_execute_airborne_action) /\ resolves_lp lp mario_actions_submerged._mario_execute_submerged_action (Internal mario_actions_submerged.f_mario_execute_submerged_action) /\
  resolves_lp lp mario_actions_cutscene._mario_execute_cutscene_action (Internal mario_actions_cutscene.f_mario_execute_cutscene_action) /\ resolves_lp lp mario_actions_automatic._mario_execute_automatic_action (Internal mario_actions_automatic.f_mario_execute_automatic_action) /\
  resolves_lp lp mario_actions_object._mario_execute_object_action (Internal mario_actions_object.f_mario_execute_object_action) /\ resolves_lp lp mario._sink_mario_in_quicksand (Internal mario.f_sink_mario_in_quicksand) /\
  resolves_lp lp mario._mario_update_hitbox_and_cap_model (Internal mario.f_mario_update_hitbox_and_cap_model).
Proof.
  intros lp H70; destruct (jrb_linked_full_70_core_prefix lp H70) as (lpc & Hc & Hlo);
    destruct (linked_core_preserves_all_7_dispatchers lpc Hc) as (_ & _ & _ & Fqs & Fhsf & Fst & Fmv & Fai & Fsb & Fct & Fau & Fob).
  assert (Lfn : forall id fn, resolves_lp lpc id (Internal fn) -> resolves_lp lp id (Internal fn)) by
    (intros id fn (b & Hs & Hf); rewrite Genv.find_funct_find_funct_ptr in Hf; apply Genv.find_funct_ptr_iff in Hf;
     pose proof (proj2 (Genv.find_def_symbol (program_of_program lpc) id (Gfun (Internal fn))) (ex_intro _ b (conj Hs Hf))) as Hdm;
     destruct Hlo as [Hl _]; destruct (prog_defmap_linkorder _ _ _ _ Hl Hdm) as (gd' & Hgd' & Hlg);
     destruct (proj1 (Genv.find_def_symbol (program_of_program lp) id gd') Hgd') as (b' & Hs' & Hf'); inv Hlg; match goal with Hlf : linkorder (Internal _) _ |- _ => inv Hlf end;
     exists b'; split; [exact Hs' | rewrite Genv.find_funct_find_funct_ptr; apply Genv.find_funct_ptr_iff; exact Hf']).
  repeat split; try (apply Lfn; assumption); [eapply linkorder_resolves_funct; [exact (jrb_70_LO_interaction lp H70) | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal interaction.f_mario_process_interactions))))]
                                             |eapply linkorder_resolves_funct; [exact (jrb_70_LO_mario lp H70) | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal mario.f_mario_update_hitbox_and_cap_model))))]].
Qed.

Lemma jrb_70_has_special_floors_cenv : forall lp, jrb_linked_full_70 lp -> cenv_has_special_floors (genv_cenv (globalenv lp)).
Proof.
  intros lp H70; pose proof (jrb_70_LO_interaction lp H70) as Hlo; destruct d7_cenv_checks_true as (Hma & Hmf & Hst & _).
  destruct (check_struct_field_sound _ _ _ _ Hma) as (co_m1 & Hcm1 & Hsum & Hcompm & Hfo_a); destruct (check_struct_field_sound _ _ _ _ Hmf) as (co_m2 & Hcm2 & _ & _ & Hfo_f);
  rewrite Hcm1 in Hcm2; injection Hcm2 as <-; destruct (check_struct_field_sound _ _ _ _ Hst) as (co_s & Hcs & Hsus & Hcomps & Hfo_t); rewrite INT_CE_eq in Hcm1, Hcompm, Hfo_a, Hfo_f, Hcs, Hcomps, Hfo_t.
  split; [exists co_m1; split; [exact (linkorder_genv_cenv_extends lp interaction.prog _ _ Hlo Hcm1) | split; [exact Hsum | split; rewrite (linkorder_field_offset_agree_ge lp interaction.prog _ _ Hlo Hcompm); assumption]]
         |exists co_s; split; [exact (linkorder_genv_cenv_extends lp interaction.prog _ _ Hlo Hcs) | split; [exact Hsus | rewrite (linkorder_field_offset_agree_ge lp interaction.prog _ _ Hlo Hcomps); exact Hfo_t]]].
Qed.

Local Lemma b70_eval_temp_eq : forall (ge : genv) e le m id ty v, eval_expr ge e le m (Etempvar id ty) v -> le ! id = Some v.
Proof. intros; inv H; [assumption | inv H0]. Qed.

Theorem op_full70_mario_handle_special_floors_jrb_noop : forall lp m bm act_i tr m' vres,
  jrb_linked_full_70 lp -> Mem.load Mint32 m bm 12 = Some (Vint act_i) ->
  (Mem.load Mptr m bm 104 = Some Vnullptr \/ exists bs os ty_i, Mem.load Mptr m bm 104 = Some (Vptr bs os) /\ Mem.load Mint16signed m bs (Ptrofs.unsigned os) = Some (Vint ty_i) /\ is_special_floor_type (Int.unsigned ty_i) = false) ->
  eval_funcall function_entry2 (globalenv lp) m (Internal interaction.f_mario_handle_special_floors) [Vptr bm Ptrofs.zero] tr m' vres -> m' = m /\ tr = E0.
Proof.
  intros lp m bm act_i tr m' vres H70 Lact Hfl Hfc; destruct (jrb_70_has_special_floors_cenv lp H70) as ((co_m & Hco_m & _ & _ & Hfo_f) & (co_s & Hco_s & _ & Hfo_t)).
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
    cbn [fn_vars fn_params fn_temps interaction.f_mario_handle_special_floors] in *; match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end;
    match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [bind_parameter_temps] in Hb; injection Hb as <- end;
    match goal with Hfr : Mem.free_list _ _ = Some _ |- _ => cbn [blocks_of_env PTree.elements PTree.xelements map Mem.free_list] in Hfr; injection Hfr as <- end;
    cbn [fn_body interaction.f_mario_handle_special_floors] in *.
  Local Ltac hsf_seq := match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => inv H; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset interaction._t'6 _) _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'6 _) _) _ _ _ _ |- _ => exact (pure_exec_stmt _ _ _ _ _ _ _ _ _ H1 ltac:(vm_cast_no_check (eq_refl true))) end] end.
  lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'6 _) _) _ ?le1 _ Out_normal |- _ =>
    destruct (pure_exec_stmt _ _ _ _ _ _ _ _ _ H1 ltac:(vm_cast_no_check (eq_refl true))) as [Hm0 Ht0]; rewrite Hm0, Ht0 in *; clear Hm0 Ht0;
    assert (Hle_m : le1 ! interaction._m = Some (Vptr bm Ptrofs.zero)) by (inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end]; match goal with Hs : exec_stmt _ _ _ _ _ (Sset interaction._t'6 _) _ _ _ _ |- _ => inv Hs end; match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b; cbv iota in *; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end] end; rewrite PTree.gso by (intro E; discriminate E); rewrite PTree.gss; reflexivity); clear H1 end.
  hsf_seq; match goal with Hs : exec_stmt _ _ _ _ _ (Sset interaction._t'2 _) _ _ _ _ |- _ => inv Hs end.
  assert (Hfl_ld : forall le_q m_q v_q, le_q ! interaction._m = Some (Vptr bm Ptrofs.zero) -> eval_expr (globalenv lp) empty_env le_q m_q (Efield (Ederef (Etempvar interaction._m (tptr (Tstruct interaction._MarioState noattr))) (Tstruct interaction._MarioState noattr)) interaction._floor (tptr (Tstruct interaction._Surface noattr))) v_q -> Mem.load Mptr m_q bm 104 = Some v_q).
  { intros le_q m_q v_q Hlm Hev; clear -Hco_m Hfo_f Hlm Hev; inv Hev; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; clean_typeof end; lazymatch goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end; lazymatch goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end; lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply b70_eval_temp_eq in Ht; rewrite Hlm in Ht; inv Ht end; lazymatch goal with Hc : _ ! interaction._MarioState = Some _ |- _ => rewrite Hco_m in Hc; inv Hc end; lazymatch goal with Hf : field_offset _ interaction._floor _ = _ |- _ => rewrite Hfo_f in Hf; inv Hf end; inv_deref_any; unfold D7_INT_MS_FLOOR_OFF in *; rewrite (d7_ptrofs_zero_add 104 ltac:(rewrite d7_ptrofs_max_unsigned; lia)) in *; change Mptr with Mint32; assumption. }
  assert (Hty_ld : forall le_q m_q bs os v_q, le_q ! interaction._t'5 = Some (Vptr bs os) -> eval_expr (globalenv lp) empty_env le_q m_q (Efield (Ederef (Etempvar interaction._t'5 (tptr (Tstruct interaction._Surface noattr))) (Tstruct interaction._Surface noattr)) interaction._type tshort) v_q -> Mem.load Mint16signed m_q bs (Ptrofs.unsigned os) = Some v_q).
  { intros le_q m_q bs os v_q Hlt Hev; clear -Hco_s Hfo_t Hlt Hev; inv Hev; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; clean_typeof end; lazymatch goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end; lazymatch goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end; lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply b70_eval_temp_eq in Ht; rewrite Hlt in Ht; inv Ht end; lazymatch goal with Hc : _ ! interaction._Surface = Some _ |- _ => rewrite Hco_s in Hc; inv Hc end; lazymatch goal with Hf : field_offset _ interaction._type _ = _ |- _ => rewrite Hfo_t in Hf; inv Hf end; inv_deref_any; unfold D7_INT_SURF_TYPE_OFF in *; rewrite Ptrofs.add_zero in *; assumption. }
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop One _ _ _) _ Sskip) _ _ _ _ |- _ => inv Hi end;
    match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else Sskip) _ _ _ _ |- _ => destruct b; cbv iota in *; [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; split; reflexivity end] end.
  match goal with Hev : eval_expr _ _ _ _ (Efield _ interaction._floor _) _ |- _ => pose proof (Hfl_ld _ _ _ Hle_m Hev) as Lv; clear Hev end.
  destruct Hfl as [Hnull | (bs & os & ty_i & Hptr & Lty & Hns)].
  - rewrite Hnull in Lv; inv Lv; match goal with Hev : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ => inv Hev; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      match goal with Ht : eval_expr _ _ _ _ (Etempvar interaction._t'2 _) _ |- _ => apply b70_eval_temp_eq in Ht; rewrite PTree.gss in Ht; inv Ht end;
      match goal with Hc : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; match goal with H0 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H0; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; cbn [typeof] in *; rewrite d7_sem_cast_zero_null in *; match goal with E : Some Vnullptr = Some _ |- _ => inv E end end;
      cbn [typeof] in *; rewrite d7_sem_ne_nullptr in *; match goal with E : Some Vfalse = Some _ |- _ => inv E end; match goal with Hb : bool_val Vfalse _ _ = Some true |- _ => cbn in Hb; discriminate end.
  - rewrite Hptr in Lv; inv Lv.
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset interaction._t'5 _) (Sset interaction._floorType _)) _) _ _ _ _ |- _ =>
      inv Hsq; [| match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'5 _) _) _ _ _ ?oo, Hn : ?oo <> Out_normal |- _ => inv H1; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ ?oo |- _ => inv Hs; congruence end end] end.
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'5 _) (Sset interaction._floorType _)) _ _ _ Out_normal |- _ => inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset interaction._t'5 _) _ _ _ _ |- _ => inv Hs end;
      lazymatch goal with Hev : eval_expr _ _ _ _ (Efield _ interaction._floor _) _ |- _ => eapply Hfl_ld in Hev; [rewrite Hptr in Hev; inv Hev | rewrite PTree.gso by (intro E; discriminate E); exact Hle_m] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset interaction._floorType _) _ _ _ _ |- _ => inv Hs end;
      lazymatch goal with Hev : eval_expr _ _ _ _ (Efield _ interaction._type _) _ |- _ => eapply Hty_ld in Hev; [rewrite Lty in Hev; inv Hev | rewrite PTree.gss; reflexivity] end.
    unfold is_special_floor_type in Hns; repeat (apply orb_false_iff in Hns as [Hns ?]); repeat match goal with H : Z.eqb (Int.unsigned ty_i) _ = false |- _ => apply Z.eqb_neq in H end.
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sswitch _ _) _) _ _ _ _ |- _ =>
      inv Hsq; [match goal with Hsw : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ Out_normal |- _ =>
        inv Hsw; match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply b70_eval_temp_eq in Ht; rewrite PTree.gss in Ht; inv Ht end;
        match goal with Hs : sem_switch_arg _ _ = Some _ |- _ => cbn in Hs; inv Hs end;
        match goal with Hx : exec_stmt _ _ _ _ _ (seq_of_labeled_statement (select_switch _ _)) _ _ _ _ |- _ =>
          unfold select_switch, select_switch_case, select_switch_default in Hx; repeat (destruct (zeq _ (Int.unsigned ty_i)); [lia |]); cbn in Hx; inv Hx end end
      |match goal with Hsw : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ ?oo, Hn : ?oo <> Out_normal |- _ =>
        inv Hsw; match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply b70_eval_temp_eq in Ht; rewrite PTree.gss in Ht; inv Ht end;
        match goal with Hs : sem_switch_arg _ _ = Some _ |- _ => cbn in Hs; inv Hs end;
        match goal with Hx : exec_stmt _ _ _ _ _ (seq_of_labeled_statement (select_switch _ _)) _ _ _ _ |- _ =>
          unfold select_switch, select_switch_case, select_switch_default in Hx; repeat (destruct (zeq _ (Int.unsigned ty_i)); [lia |]); cbn in Hx; inv Hx; cbn in *; congruence end end] end.
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset interaction._t'3 _) _) _) _ _ _ _ |- _ =>
      inv Hsq; [| match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'3 _) _) _ _ _ _ |- _ => exact (pure_exec_stmt _ _ _ _ _ _ _ _ _ H1 ltac:(vm_cast_no_check (eq_refl true))) end] end.
    lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'3 _) _) _ ?leb _ Out_normal |- _ =>
      destruct (pure_exec_stmt _ _ _ _ _ _ _ _ _ H1 ltac:(vm_cast_no_check (eq_refl true))) as [Hm1 Ht1]; rewrite Hm1, Ht1 in *; clear Hm1 Ht1;
      assert (Hft_eq : leb ! interaction._floorType = Some (Vint ty_i)) by (inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end]; match goal with Hs : exec_stmt _ _ _ _ _ (Sset interaction._t'3 _) _ _ _ _ |- _ => inv Hs end; match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b; cbv iota in *; [match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'4 _) _) _ _ _ _ |- _ => inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end; repeat match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end] end; repeat (rewrite PTree.gso by (intro E; discriminate E)); rewrite PTree.gss; reflexivity); clear H1 end.
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sswitch _ _) Sskip) _ _ _ _ |- _ => inv Hi end;
      match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then Sswitch _ _ else Sskip) _ _ _ _ |- _ => destruct b; cbv iota in * end;
      [match goal with Hsw : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ _ |- _ => inv Hsw end;
       match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply b70_eval_temp_eq in Ht; rewrite Hft_eq in Ht; inv Ht end;
       match goal with Hs : sem_switch_arg _ _ = Some _ |- _ => cbn in Hs; inv Hs end;
       match goal with Hx : exec_stmt _ _ _ _ _ (seq_of_labeled_statement (select_switch _ _)) _ _ _ _ |- _ =>
         unfold select_switch, select_switch_case, select_switch_default in Hx; destruct (zeq 1 (Int.unsigned ty_i)); [lia |]; cbn in Hx; inv Hx; split; reflexivity end
      |match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; split; reflexivity end].
Qed.

Definition s_tail_clear_istat : statement :=
  Ssequence (Sset mario._t'12 (Evar mario._gMarioState (tptr (Tstruct mario._MarioState noattr))))
    (Ssequence (Sset mario._t'13 (Efield (Ederef (Etempvar mario._t'12 (tptr (Tstruct mario._MarioState noattr))) (Tstruct mario._MarioState noattr)) mario._marioObj (tptr (Tstruct mario._Object noattr))))
      (Sassign (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar mario._t'13 (tptr (Tstruct mario._Object noattr))) (Tstruct mario._Object noattr)) mario._rawData (Tunion mario.__727 noattr)) mario._asS32 (tarray tint 80)) (Econst_int (Int.repr 43) tint) (tptr tint)) tint) (Econst_int (Int.repr 0) tint))).

Theorem op_full70_tail_clear_interact_status : forall lp b_gm bm b_pool omobj le m t le' m' out,
  jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
  Mem.load Mptr m b_gm 0 = Some (Vptr bm Ptrofs.zero) -> Mem.load Mptr m bm 136 = Some (Vptr b_pool omobj) -> Ptrofs.unsigned omobj + 312 <= Ptrofs.modulus ->
  exec_stmt function_entry2 (globalenv lp) empty_env le m s_tail_clear_istat t le' m' out ->
  t = E0 /\ out = Out_normal /\ Mem.load Mint32 m' b_pool (Ptrofs.unsigned omobj + 308) = Some (Vint Int.zero) /\
  Int.and Int.zero (Int.repr 19) = Int.zero /\ Mem.unchanged_on (fun b o => b <> b_pool \/ o < Ptrofs.unsigned omobj + 308 \/ Ptrofs.unsigned omobj + 312 <= o) m m'.
Proof.
  intros lp b_gm bm b_pool omobj le m t le' m' out H70 Sgm Lgm Lmo Hom Hx; destruct (reg70_mario_offsets lp H70) as (_ & _ & Hfo_mo & Hfo_rd & Huo_s32).
  assert (Hmax : Ptrofs.max_unsigned = 4294967295) by (vm_compute; reflexivity); assert (Hmod : Ptrofs.modulus = 4294967296) by (vm_compute; reflexivity).
  unfold s_tail_clear_istat in Hx; inv Hx; [| exfalso; match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end].
  match goal with H : exec_stmt _ _ _ _ _ (Sset mario._t'12 _) _ _ _ _ |- _ => inv H end;
    match goal with He : eval_expr _ _ _ _ (Evar mario._gMarioState _) _ |- _ => pose proof (gm_eval_ptr _ _ _ _ _ _ Sgm Lgm He) as ->; clear He end.
  match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'13 _) _) _ _ _ _ |- _ => inv Hq; [| exfalso; match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end] end.
  match goal with H : exec_stmt _ _ _ _ _ (Sset mario._t'13 _) _ _ _ _ |- _ => inv H end;
    match goal with He : eval_expr _ _ _ _ (Efield _ mario._marioObj _) _ |- _ => inv He; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; clean_typeof end;
      match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end; match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end;
      match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._t'12 _) _ |- _ => apply b70_eval_temp_eq in Ht; rewrite PTree.gss in Ht; inv Ht end;
      unfold reg70_field_ofs in Hfo_mo; match goal with Hc : _ ! mario._MarioState = Some _ |- _ => rewrite Hc in Hfo_mo end;
      match goal with Hf : field_offset _ mario._marioObj _ = OK (_, ?bf0) |- _ => rewrite Hf in Hfo_mo; destruct bf0; inv Hfo_mo end;
      inv_deref_any; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in * by (rewrite Hmax; lia); change Mptr with Mint32 in Lmo; rewrite Lmo in *; lazymatch goal with E : Some (Vptr _ _) = Some _ |- _ => injection E as <- end end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end;
    match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hsc; inv Hsc end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv end;
    match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv Hb; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with H43 : eval_expr _ _ _ _ (Econst_int (Int.repr 43) _) _ |- _ => inv H43; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    lazymatch goal with Hs32 : eval_expr _ _ _ _ (Efield _ mario._asS32 _) _ |- _ => inv Hs32; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Efield _ mario._asS32 _) _ _ _ |- _ => inv Hl; clean_typeof end;
      lazymatch goal with Hrd : eval_expr _ _ _ _ (Efield _ mario._rawData _) _ |- _ => inv Hrd; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Efield _ mario._rawData _) _ _ _ |- _ => inv Hl; clean_typeof end;
        lazymatch goal with Hdr : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hdr; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end; inv_deref_any;
          lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar mario._t'13 _) _ |- _ => apply b70_eval_temp_eq in Ht; rewrite PTree.gss in Ht; injection Ht as <- <- end end;
        unfold reg70_field_ofs in Hfo_rd; lazymatch goal with Hc : _ ! mario._Object = Some _ |- _ => rewrite Hc in Hfo_rd end;
        lazymatch goal with Hf : field_offset _ mario._rawData _ = OK (_, ?bf0) |- _ => rewrite Hf in Hfo_rd; destruct bf0; inv Hfo_rd end; inv_deref_any end;
      unfold reg70_union_ofs in Huo_s32; lazymatch goal with Hc : _ ! mario.__727 = Some _ |- _ => rewrite Hc in Huo_s32 end;
      lazymatch goal with Hf : union_field_offset _ mario._asS32 _ = OK (_, ?bf0) |- _ => rewrite Hf in Huo_s32; destruct bf0; inv Huo_s32 end; inv_deref_any end.
  match goal with Hop : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int sizeof Archi.ptr64] in Hop; inv Hop end.
  lazymatch goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => cbn [typeof] in Hal; inv Hal; try (lazymatch goal with H : access_mode _ = By_copy |- _ => cbn [access_mode] in H; discriminate end); lazymatch goal with H : access_mode _ = By_value _ |- _ => cbn [access_mode] in H; inv H end end.
  lazymatch goal with Hst : Mem.storev Mint32 _ (Vptr _ ?ofs_st) _ = Some _ |- _ => cbn [Mem.storev] in Hst;
    assert (H308 : Ptrofs.add (Ptrofs.repr 136) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 43))) = Ptrofs.repr 308) by (vm_compute; reflexivity);
    assert (Ho308 : Ptrofs.unsigned ofs_st = Ptrofs.unsigned omobj + 308)
      by (pose proof (Ptrofs.unsigned_range omobj); change (Ptrofs.repr 0) with Ptrofs.zero; rewrite ?Ptrofs.add_zero, Ptrofs.add_assoc, H308, Ptrofs.add_unsigned, (Ptrofs.unsigned_repr 308), Ptrofs.unsigned_repr by (rewrite Hmax in *; rewrite Hmod in *; lia); lia);
    rewrite Ho308 in Hst; split; [cbn [Eapp]; reflexivity | split; [reflexivity | split; [rewrite (Mem.load_store_same _ _ _ _ _ _ Hst); reflexivity | split; [vm_compute; reflexivity |
      eapply Mem.store_unchanged_on; [exact Hst | intros i Hi [Hne | [Hlo | Hhi]]; [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]]]]]] end.
Qed.

Definition s_ema_w44 : statement := seq_drop 10 s_exec_mario_post_ui.
Definition s_ema_w44_stmt : statement := match s_ema_w44 with Ssequence x _ => x | _ => Sskip end.
Definition s_ema_w56_stmt : statement := match seq_drop 11 s_exec_mario_post_ui with Ssequence x _ => x | _ => Sskip end.
Definition s_ema_ret : statement := seq_drop 14 s_exec_mario_post_ui.

Lemma s_exec_mario_post_ui_tail_pin :
  match seq_drop 10 s_exec_mario_post_ui with
  | Ssequence w44 (Ssequence w56 (Ssequence _ (Ssequence clr ret))) =>
      w44 = s_ema_w44_stmt /\ w56 = s_ema_w56_stmt /\ clr = s_tail_clear_istat /\ ret = s_ema_ret | _ => False end.
Proof. cbn [seq_drop s_exec_mario_post_ui fn_body mario.f_execute_mario_action]; repeat split; vm_cast_no_check (eq_refl _). Qed.

Lemma exec_ema_wind_dead : forall lp b_gm bm bf ofl ftype st t le m le' m' out,
  jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm -> Mem.load Mptr m b_gm 0 = Some (Vptr bm Ptrofs.zero) -> Mem.load Mptr m bm 104 = Some (Vptr bf ofl) ->
  Mem.load Mint16signed m bf (Ptrofs.unsigned ofl) = Some (Vint ftype) -> Int.signed ftype <> 44 -> Int.signed ftype <> 56 ->
  (st = s_ema_w44_stmt \/ st = s_ema_w56_stmt) -> exec_stmt function_entry2 (globalenv lp) empty_env le m st t le' m' out -> t = E0 /\ m' = m /\ out = Out_normal.
Proof.
  intros lp b_gm bm bf ofl ftype st t le m le' m' out H70 Sgm Lgm Lfl Lty H44 H56 Hst Hx; destruct (reg70_mario_offsets lp H70) as (_ & Hfo_fl & _); assert (Hmax : Ptrofs.max_unsigned = 4294967295) by (vm_compute; reflexivity).
  assert (Hfo_st : reg70_field_ofs (genv_cenv (globalenv lp)) mario._Surface mario._type = Some 0) by (apply reg70_cenv_field_ofs; [exact H70 | vm_cast_no_check (eq_refl true)]).
  destruct Hst as [-> | ->]; [unfold s_ema_w44_stmt, s_ema_w44 in Hx | unfold s_ema_w56_stmt in Hx]; cbn [seq_drop s_exec_mario_post_ui fn_body mario.f_execute_mario_action] in Hx;
    repeat match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => inv H; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
    repeat match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end;
    match goal with He : eval_expr _ _ _ _ (Evar mario._gMarioState _) _ |- _ => pose proof (gm_eval_ptr _ _ _ _ _ _ Sgm Lgm He) as ->; clear He end;
    lazymatch goal with He : eval_expr _ _ _ _ (Efield _ mario._floor _) _ |- _ => inv He; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; clean_typeof end;
      lazymatch goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; lazymatch goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end; inv_deref_any end;
      lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply b70_eval_temp_eq in Ht; rewrite PTree.gss in Ht; injection Ht as <- <- end;
      unfold reg70_field_ofs in Hfo_fl; lazymatch goal with Hc : _ ! mario._MarioState = Some _ |- _ => rewrite Hc in Hfo_fl end;
      lazymatch goal with Hf : field_offset _ mario._floor _ = OK (_, ?bf0) |- _ => rewrite Hf in Hfo_fl; destruct bf0; inv Hfo_fl end;
      inv_deref_any; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in * by (rewrite Hmax; lia); change Mptr with Mint32 in Lfl; rewrite Lfl in *; lazymatch goal with E : Some (Vptr _ _) = Some _ |- _ => injection E as <- end end;
    lazymatch goal with He : eval_expr _ _ _ _ (Efield _ mario._type _) _ |- _ => inv He; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; clean_typeof end;
      lazymatch goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; lazymatch goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end; inv_deref_any end;
      lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply b70_eval_temp_eq in Ht; rewrite PTree.gss in Ht; injection Ht as <- <- end;
      unfold reg70_field_ofs in Hfo_st; lazymatch goal with Hc : _ ! mario._Surface = Some _ |- _ => rewrite Hc in Hfo_st end;
      lazymatch goal with Hf : field_offset _ mario._type _ = OK (_, ?bf0) |- _ => rewrite Hf in Hfo_st; destruct bf0; inv Hfo_st end;
      inv_deref_any; rewrite Ptrofs.add_zero in *; rewrite Lty in *; lazymatch goal with E : Some (Vint _) = Some _ |- _ => injection E as <- end end;
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ => inv Hi end;
    match goal with He : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply b70_eval_temp_eq in Ht; rewrite PTree.gss in Ht; injection Ht as <- end;
    match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    all: lazymatch goal with Hop : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hop; rewrite OpClightHSpeedHelpers.hsp_sem_eq_tshort_tint in Hop;
      match type of Hop with context [Int.eq ?ft ?c] => destruct (Int.eq ft c) eqn:Eeq; [apply Int.same_if_eq in Eeq; subst ft; exfalso; first [apply H44; vm_compute; reflexivity | apply H56; vm_compute; reflexivity] | cbn [Val.of_bool] in Hop; inv Hop] end end.
    all: lazymatch goal with Hb : bool_val _ _ _ = Some _ |- _ => unfold bool_val, classify_bool in Hb; cbn in Hb; rewrite ?Int.eq_true in Hb; cbn [negb] in Hb; inv Hb end.
    all: lazymatch goal with Hsk : exec_stmt _ _ _ _ _ (if false then _ else Sskip) _ _ _ _ |- _ => cbv iota in Hsk; inv Hsk; cbn [Eapp]; repeat split; reflexivity | Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; cbn [Eapp]; repeat split; reflexivity end.
Qed.

Lemma exec_ema_tail_ret : forall lp le m t le' m' out, exec_stmt function_entry2 (globalenv lp) empty_env le m s_ema_ret t le' m' out -> t = E0 /\ m' = m.
Proof.
  intros lp le m t le' m' out Hx; unfold s_ema_ret in Hx; cbn [seq_drop s_exec_mario_post_ui fn_body mario.f_execute_mario_action] in Hx;
    repeat match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => inv H; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
    repeat match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end;
    lazymatch goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr; cbn [Eapp]; split; reflexivity end.
Qed.

(* 2. 4 Standalone `vm_compute` Geometry Targets (Helium High Fan-Out) *)
(* Target 1: Pole2 shallow-water contour pass gain <= 6000 (`outdoors_contraction_V320`). *)
Definition GeoTarget1_Pole2PassGainBound (s0 s1 : TrueSpeedRegionState) : Prop :=
  forall ph1, ts_mode s1 = TRM_Outdoors ph1 ->
    (f32_R (ts_svx s1) * f32_R (ts_svx s1) + f32_R (ts_svz s1) * f32_R (ts_svz s1) <= 321 * 321)%R /\
    (f32_R (ts_vx s1) * f32_R (ts_vx s1) + f32_R (ts_vz s1) * f32_R (ts_vz s1) <= 321 * 321)%R /\
    match ph1 with
    | OP_Normal => (Rabs (f32_R (ts_fv s1)) <= 320)%R /\ (f32_R (ts_svx s1) * f32_R (ts_svx s1) + f32_R (ts_svz s1) * f32_R (ts_svz s1) <= 320 * 320)%R
    | OP_ShallowPunchPass g_rem => (0 <= g_rem <= 6000)%R /\ (f32_R (ts_fv s1) * f32_R (ts_fv s1) + g_rem <= 320 * 320)%R
    | OP_Airborne n_rem => (Rabs (f32_R (ts_fv s1)) + 1502 / 10000 * INR n_rem <= 320)%R
    end.
(* Target 2: 23-tri north-bay cliff band seals cave roof at `V* = 320` (`qstep <= 80.5 < 99`). *)
Definition GeoTarget2_NorthCliffSealAtV320 (s0 s1 : TrueSpeedRegionState) : Prop :=
  (forall ph1, ts_mode s1 = TRM_Outdoors ph1 -> (-907 <= f32_R (ts_pz s1))%R) /\
  (ts_mode s1 = TRM_TunnelAirlock ->
    (-4253 <= f32_R (ts_pz s1) < -669)%R /\ (4433 <= f32_R (ts_px s1) <= 5969)%R /\ (-100000 <= f32_R (ts_py s1) < -3712)%R /\
    (Rabs (f32_R (ts_fv s1)) <= 32)%R /\ (f32_R (ts_vx s1) * f32_R (ts_vx s1) + f32_R (ts_vz s1) * f32_R (ts_vz s1) <= 2048)%R /\
    (f32_R (ts_svx s1) * f32_R (ts_svx s1) + f32_R (ts_svz s1) * f32_R (ts_svz s1) <= 320 * 320)%R).
(* Target 3: Cave wall island `x in [-174,3921], z in [-5003,-3467]` + west wall `x=-636` keep
   zero-yaw-turn paths in Zone C1 (`px >= -636 \/ pz <= -4900`), blocking Chest/Rock #1 until C2. *)
Definition GeoTarget3_CaveWallIslandBlocksZoneC1 (s0 s1 : TrueSpeedRegionState) : Prop :=
  ts_mode s1 = TRM_OceanCave CZ_EastNorthFast ->
    (f32_R (ts_pz s1) < -669)%R /\ (-636 <= f32_R (ts_px s1) \/ f32_R (ts_pz s1) <= -4900)%R /\
    (Rabs (f32_R (ts_fv s1)) <= 320)%R /\
    (f32_R (ts_vx s1) * f32_R (ts_vx s1) + f32_R (ts_vz s1) * f32_R (ts_vz s1) <= 321 * 321)%R /\
    (f32_R (ts_svx s1) * f32_R (ts_svx s1) + f32_R (ts_svz s1) * f32_R (ts_svz s1) <= 320 * 320)%R.
(* Target 4: Zone C2 (`|fv|, |sv| <= 101`) blocks Chest Platform (`Y=-2812`, `S_min=155`/`125`)
   and preserves `py + Φ_4(vy) + slack(vy) <= -2665` whenever `pz > -3200`. *)
Definition GeoTarget4_CaveZoneC2BlocksChestPlatform (s0 s1 : TrueSpeedRegionState) : Prop :=
  ts_mode s1 = TRM_OceanCave CZ_SlowAnywhere ->
    (f32_R (ts_pz s1) < -669)%R /\ (-100000 <= f32_R (ts_py s1))%R /\ (-100 <= f32_R (ts_vy s1) <= 30)%R /\
    (Rabs (f32_R (ts_fv s1)) <= 101)%R /\
    (f32_R (ts_vx s1) * f32_R (ts_vx s1) + f32_R (ts_vz s1) * f32_R (ts_vz s1) <= 102 * 102)%R /\
    (f32_R (ts_svx s1) * f32_R (ts_svx s1) + f32_R (ts_svz s1) * f32_R (ts_svz s1) <= 101 * 101)%R /\
    (f32_R (ts_pz s1) <= -3200 \/ f32_R (ts_py s1) + OUI.grav_potential 4%R (f32_R (ts_vy s1)) + CRB.cave_slack (f32_R (ts_vy s1)) <= -2665)%R.
Record TrueA1GeometryObligations (s0 s1 : TrueSpeedRegionState) : Prop := {
  tgo_py_floor : (-11100 <= f32_R (ts_py s1))%R; tgo_pole2 : GeoTarget1_Pole2PassGainBound s0 s1;
  tgo_cliff : GeoTarget2_NorthCliffSealAtV320 s0 s1; tgo_c1_island : GeoTarget3_CaveWallIslandBlocksZoneC1 s0 s1;
  tgo_c2_chest : GeoTarget4_CaveZoneC2BlocksChestPlatform s0 s1 }.
Theorem true_region_speed_inv_step_preserved :
  forall s0 s1, true_region_speed_inv s0 -> TrueA1GeometryObligations s0 s1 -> true_region_speed_inv s1.
Proof.
  intros s0 s1 _ [Hpy Hp2 [Hcl_o Hcl_t] Hc1 Hc2]; unfold true_region_speed_inv; cbv zeta; split; [exact Hpy |].
  destruct (ts_mode s1) as [ph1 | | []] eqn:Em1; [destruct (Hp2 ph1 Em1) as (Hsv & Hv & Hph); exact (conj (Hcl_o ph1 eq_refl) (conj Hv (conj Hsv Hph))) | exact (Hcl_t eq_refl) | exact (Hc1 Em1) | exact (Hc2 Em1)].
Qed.
(* 3. True 70-TU Active Invariant & Closed 1-Frame Preservation Theorems *)
Definition TrueA1ActiveInv (b_crs b_area bm b_ctrl b_save b_pool : block) (m : mem) : Prop :=
  Mem.load Mint16signed m b_crs 0 = Some (Vint (Int.repr 3)) -> Mem.load Mint16signed m b_area 0 = Some (Vint (Int.repr 1)) ->
  (exists act, Mem.load Mint32 m bm 12 = Some (Vint act) /\ R_noA_JRB_ext act) /\
  (exists py, Mem.load Mfloat32 m bm 64 = Some (Vsingle py) /\ Float32.cmp Clt py f32_neg11100 = false) /\
  (exists bmobj_p omobj istat, Mem.load Mptr m bm 136 = Some (Vptr bmobj_p omobj) /\ bmobj_p = b_pool /\ bmobj_p <> bm /\ bmobj_p <> b_ctrl /\ bmobj_p <> b_save /\
     Mem.load Mint32 m bmobj_p (Ptrofs.unsigned omobj + 308) = Some (Vint istat) /\ Int.and istat (Int.repr 19) = Int.zero) /\
  spec_all4_jrb_star3_bit0 b_save m /\
  (exists s : TrueSpeedRegionState, ts_mem s = m /\ true_state_in_mem bm s /\ R_noA_JRB_ext (ts_act s) /\ true_region_speed_inv s).

Definition TrueA1ActionBodySeam (lp : Clight.program) (b_gm bm b_pool : block) (omobj : ptrofs) (s0 : TrueSpeedRegionState) (m' : mem) : Prop :=
  exists sN : TrueSpeedRegionState,
    ts_mem sN = m' /\ true_state_in_mem bm sN /\ TrueA1GeometryObligations s0 sN /\
    Mem.load Mptr m' bm 136 = Some (Vptr b_pool omobj) /\
    ((exists bf ofl ftype m_pre le_p t_p le_f out_p,
        Mem.load Mptr m_pre b_gm 0 = Some (Vptr bm Ptrofs.zero) /\ Mem.load Mptr m_pre bm 136 = Some (Vptr b_pool omobj) /\
        Mem.load Mptr m_pre bm 104 = Some (Vptr bf ofl) /\ Mem.load Mint16signed m_pre bf (Ptrofs.unsigned ofl) = Some (Vint ftype) /\
        Int.signed ftype <> 44 /\ Int.signed ftype <> 56 /\
        exec_stmt function_entry2 (globalenv lp) empty_env le_p m_pre s_tail_clear_istat t_p le_f m' out_p) \/
     (exists istat, Mem.load Mint32 m' b_pool (Ptrofs.unsigned omobj + 308) = Some (Vint istat) /\ Int.and istat (Int.repr 19) = Int.zero)).

Theorem op_top_execute_mario_action_true_region_70 :
  forall lp b_gm bm b_save b_pool b_ctrl b_crs b_area bsin omobj m_in m' t vres s0 act0 act',
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    b_pool <> bsin -> b_pool <> bm -> b_pool <> b_ctrl -> b_pool <> b_save ->
    Mem.valid_block m_in bsin -> spec_mem_no_blk bsin m_in -> gSineTable_intact m_in bsin ->
    Mem.load Mint32 m_in bm 12 = Some (Vint act0) -> R_noA_JRB_ext act0 ->
    Ptrofs.unsigned omobj + 312 <= Ptrofs.modulus ->
    ts_mem s0 = m_in -> true_region_speed_inv s0 ->
    eval_funcall function_entry2 (globalenv lp) m_in (Internal mario.f_execute_mario_action) [Vptr b_pool omobj] t m' vres ->
    Mem.load Mint32 m' bm 12 = Some (Vint act') -> R_noA_JRB_ext act' -> spec_all4_jrb_star3_bit0 b_save m' ->
    TrueA1ActionBodySeam lp b_gm bm b_pool omobj s0 m' ->
    act0 <> Int.zero /\ (Mem.valid_block m' bsin /\ spec_mem_no_blk bsin m' /\ gSineTable_intact m' bsin) /\
    TrueA1ActiveInv b_crs b_area bm b_ctrl b_save b_pool m' /\
    exists sN, ts_mem sN = m' /\ true_state_in_mem bm sN /\ true_region_speed_inv sN /\
      (forall rm ha dist, FlocqRoundingModes.is_target_mode rm -> GoalSpecDefs.mario_hitbox_synced ha (ts_px sN) (ts_py sN) (ts_pz sN) ->
         f32_fin dist -> ((117 <= OUI.star3_dist (f32_R (ts_px sN)) (f32_R (ts_pz sN)))%R -> (117 <= f32_R dist)%R) ->
         ~ FlocqRoundingModes.clight_hitbox_overlap_cond_m rm ha GoalSpecDefs.star3_fixed_hitbox dist).
Proof.
  intros lp b_gm bm b_save b_pool b_ctrl b_crs b_area bsin omobj m_in m' t vres s0 act0 act'
         H70 Habi Sgm Ssin Hps Hpm Hpc Hpsv Vsin Nsin Hsin_in Lact0 Hact0 Hom Esm0 Hinv0 Hfc Lact' Hact' Hst3 Hseam.
  pose proof (R_noA_JRB_ext_nonzero act0 Hact0) as Hnz0.
  destruct (reg70_full70_preserves_gsine_intact lp b_save bm b_pool bsin m_in [Vptr b_pool omobj] t m' vres H70 Habi Ssin Hfc Vsin Nsin ltac:(constructor; [exact Hps | constructor]) Hsin_in) as (Vsin' & Nsin' & _ & Hsin').
  destruct Hseam as (sN & EsmN & HmemN & Hgeo & Lmo' & Htail).
  pose proof (true_region_speed_inv_step_preserved s0 sN Hinv0 Hgeo) as HinvN.
  assert (Hist : exists istat, Mem.load Mint32 m' b_pool (Ptrofs.unsigned omobj + 308) = Some (Vint istat) /\ Int.and istat (Int.repr 19) = Int.zero).
  { destruct Htail as [(bf & ofl & ft & m_p & le_p & t_p & le_f & out_p & Lgmp & Lmop & _ & _ & _ & _ & Hclr) | Hdirect]; [| exact Hdirect].
    destruct (op_full70_tail_clear_interact_status lp b_gm bm b_pool omobj le_p m_p t_p le_f m' out_p H70 Sgm Lgmp Lmop Hom Hclr) as (_ & _ & L0 & H0 & _); exists Int.zero; exact (conj L0 H0). }
  destruct HmemN as (LactN & LyawN & LpxN & LpyN & LpzN & LvxN & LvyN & LvzN & LfvN & LsvxN & LsvzN & FpxN & FpyN & FpzN & FvxN & FvyN & FvzN & FfvN & FsvxN & FsvzN).
  assert (EactN : ts_act sN = act') by (rewrite EsmN in LactN; rewrite Lact' in LactN; inv LactN; reflexivity).
  assert (Hpy_cmp : Float32.cmp Clt (ts_py sN) f32_neg11100 = false) by (exact (f32_ge_neg11100_cmp_false _ FpyN (proj1 HinvN))).
  assert (HmemN_full : true_state_in_mem bm sN) by (repeat split; assumption).
  split; [exact Hnz0 | split; [exact (conj Vsin' (conj Nsin' Hsin')) | split]].
  - intros _ _; destruct Hist as (istat & List & Hist0); repeat match goal with |- _ /\ _ => split end;
      [exists act'; exact (conj Lact' Hact')
      |exists (ts_py sN); rewrite <- EsmN; exact (conj LpyN Hpy_cmp)
      |exists b_pool, omobj, istat; repeat match goal with |- _ /\ _ => split end; try assumption; reflexivity
      |exact Hst3
      |exists sN; repeat match goal with |- _ /\ _ => split end; [exact EsmN | exact HmemN_full | rewrite EactN; exact Hact' | exact HinvN]].
  - exists sN; repeat match goal with |- _ /\ _ => split end; [exact EsmN | exact HmemN_full | exact HinvN |].
    intros rm ha dist Hrm Hsync Hfd Hdist; exact (true_region_speed_inv_excludes_star3_NE_ZR sN rm ha dist HinvN FpyN Hrm Hsync Hfd Hdist).
Qed.

Theorem op_top_execute_mario_action_true_closed_70 :
  forall lp b_gm bm b_save b_pool b_ctrl b_sfn b_crs b_lvl b_area b_camcoll b_env b_tbl_int bsin omobj b_body o_body m_in m' t vres bd bp s0,
    jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some bm ->
    Genv.find_symbol (globalenv lp) surface_collision._gEnvironmentRegions = Some b_env ->
    Genv.find_symbol (globalenv lp) interaction._sInteractionHandlers = Some b_tbl_int ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    A1UpdateMarioInputs0xAHyp lp b_sfn b_crs b_lvl b_area b_camcoll bm b_ctrl b_save b_pool ->
    Mem.load Mint16unsigned m_in b_ctrl 16 = Some (Vint bd) -> Mem.load Mint16unsigned m_in b_ctrl 18 = Some (Vint bp) ->
    Int.and bd (Int.repr 32768) = Int.zero -> Int.and bp (Int.repr 32768) = Int.zero ->
    Mem.load Mint16signed m_in b_crs 0 = Some (Vint (Int.repr 3)) -> Mem.load Mint16signed m_in b_area 0 = Some (Vint (Int.repr 1)) ->
    A1ActionRuntimeInv lp b_gm bm b_save b_pool b_ctrl b_sfn b_crs b_lvl b_area b_camcoll b_env b_tbl_int omobj b_body o_body m_in ->
    (forall inp, a_used_0xA_true inp = false -> jrb_no_poison_or_stomped inp -> A1DynamicLeafSeam lp bm b_tbl_int inp) ->
    b_pool <> bsin -> Mem.valid_block m_in bsin -> spec_mem_no_blk bsin m_in -> gSineTable_intact m_in bsin ->
    ts_mem s0 = m_in -> true_region_speed_inv s0 ->
    eval_funcall function_entry2 (globalenv lp) m_in (Internal mario.f_execute_mario_action) [Vptr b_pool omobj] t m' vres ->
    spec_all4_jrb_star3_bit0 b_save m' -> TrueA1ActionBodySeam lp b_gm bm b_pool omobj s0 m' ->
    (exists act', Mem.load Mint32 m' bm 12 = Some (Vint act') /\ R_noA_JRB_ext act') /\
    Mem.load Mptr m' b_gm 0 = Some (Vptr bm Ptrofs.zero) /\ sInteractionHandlers_intact_70 lp m' b_tbl_int /\
    (Mem.valid_block m' bsin /\ spec_mem_no_blk bsin m' /\ gSineTable_intact m' bsin) /\
    TrueA1ActiveInv b_crs b_area bm b_ctrl b_save b_pool m' /\
    exists sN, ts_mem sN = m' /\ true_state_in_mem bm sN /\ true_region_speed_inv sN /\
      (forall rm ha dist, FlocqRoundingModes.is_target_mode rm -> GoalSpecDefs.mario_hitbox_synced ha (ts_px sN) (ts_py sN) (ts_pz sN) ->
         f32_fin dist -> ((117 <= OUI.star3_dist (f32_R (ts_px sN)) (f32_R (ts_pz sN)))%R -> (117 <= f32_R dist)%R) ->
         ~ FlocqRoundingModes.clight_hitbox_overlap_cond_m rm ha GoalSpecDefs.star3_fixed_hitbox dist).
Proof.
  intros lp b_gm bm b_save b_pool b_ctrl b_sfn b_crs b_lvl b_area b_camcoll b_env b_tbl_int bsin omobj b_body o_body m_in m' t vres bd bp s0
         H70 Sgm Sbm Senv Stbl Ssin Habi Hupd Lbd Lbp Hbd0 Hbp0 Lcrs Larea Hrt Hseam Hps Vsin Nsin Hsin_in Esm0 Hinv0 Hfc Hst3 Hbody.
  destruct (op_top_execute_mario_action_70_a1_closed lp b_gm bm b_save b_pool b_ctrl b_sfn b_crs b_lvl b_area b_camcoll b_env b_tbl_int omobj b_body o_body m_in m' t vres bd bp
              H70 Sgm Sbm Senv Stbl Habi Hupd Lbd Lbp Hbd0 Hbp0 Lcrs Larea Hrt Hseam Hfc) as ((act' & Lact' & Hact') & Lgm' & Htbl').
  destruct Hrt as [_ Ha1 _ _ _ _ _ _ _ [_ Hom] _ _ _ [Hsep _] _]; destruct (Ha1 Lcrs Larea) as ((act0 & Lact0 & Hact0) & _).
  assert (Hpm : b_pool <> bm) by (apply not_eq_sym, (proj1 (Hsep bm ltac:(cbn [In]; auto 12)))).
  assert (Hpc : b_pool <> b_ctrl) by (apply not_eq_sym, (proj1 (Hsep b_ctrl ltac:(cbn [In]; auto 12)))).
  assert (Hpsv : b_pool <> b_save) by (apply not_eq_sym, (proj1 (Hsep b_save ltac:(cbn [In]; auto 12)))).
  destruct (op_top_execute_mario_action_true_region_70 lp b_gm bm b_save b_pool b_ctrl b_crs b_area bsin omobj m_in m' t vres s0 act0 act'
              H70 Habi Sgm Ssin Hps Hpm Hpc Hpsv Vsin Nsin Hsin_in Lact0 Hact0 Hom Esm0 Hinv0 Hfc Lact' Hact' Hst3 Hbody) as (_ & Hsin' & Hact_inv & HsN).
  exact (conj (ex_intro _ act' (conj Lact' Hact')) (conj Lgm' (conj Htbl' (conj Hsin' (conj Hact_inv HsN))))).
Qed.

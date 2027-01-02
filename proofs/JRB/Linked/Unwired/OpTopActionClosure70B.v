(* ======================================================================= *)
(* OpTopActionClosure70B.v -- Stub #5 Part B: 70-TU ClightBigstep Lift of  *)
(* OpClightInteractActionSafety (31 entries / 29 distinct handlers +       *)
(* JRB Area 1's 38 behaviors) onto jrb_linked_full_70 lp.                  *)
(* NO universal A1DynamicLeafSeam, 0 Admitted, 0 custom axioms, <= 250L.   *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking Errors.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require mario interaction behavior_data.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpClight0xAActionSafety OpClight0xACheckStmtSound OpClight0xAEvalExprSound OpClight0xATraceElim OpClight0xASetterDischarge OpClight0xAExecMarioClose OpActPickingUpClosure OpClightInteractActionSafety OpJRBArea1ObjectInventory OpTopActionClosureRawA OpTopActionClosureRawB OpTopActionRegionFull70A OpTopActionClosure70A.

Local Open Scope Z_scope.
Local Opaque jrb_linked_full_70 mario.prog interaction.prog prog_comp_env.

(* ----------------------------------------------------------------------- *)
(* 1. All 29 Distinct `sInteractionHandlers` Fns Resolved & Clean on 70 TU *)
(* ----------------------------------------------------------------------- *)
Lemma interact_all_29_dm_and_writes_R :
  forallb (fun '(_, id) =>
    match (prog_defmap interaction.prog) ! id with
    | Some (Gfun (Internal f)) =>
        stmt_action_writes_all_R (fn_body f) &&
        negb (stmt_assigns_ms_action (fn_body f)) &&
        negb (stmt_has_loop (fn_body f)) &&
        negb (stmt_has_ind_call (fn_body f)) &&
        negb (stmt_has_builtin (fn_body f)) &&
        stmt_builtins_safe_bm (fn_body f)
    | _ => false end) named_29_interact_handlers = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Local Opaque prog_defmap.
Lemma interact_all_29_dm_sound :
  forall (dm : PTree.t (globdef fundef type)),
    forallb (fun '(_, id) =>
      match dm ! id with
      | Some (Gfun (Internal f)) =>
          stmt_action_writes_all_R (fn_body f) && negb (stmt_assigns_ms_action (fn_body f)) &&
          negb (stmt_has_loop (fn_body f)) && negb (stmt_has_ind_call (fn_body f)) &&
          negb (stmt_has_builtin (fn_body f)) && stmt_builtins_safe_bm (fn_body f)
      | _ => false end) named_29_interact_handlers = true ->
    forall nm fid, In (nm, fid) named_29_interact_handlers ->
      exists fn, dm ! fid = Some (Gfun (Internal fn)) /\
        stmt_action_writes_all_R (fn_body fn) = true /\ stmt_assigns_ms_action (fn_body fn) = false /\
        stmt_has_loop (fn_body fn) = false /\ stmt_has_ind_call (fn_body fn) = false /\ stmt_has_builtin (fn_body fn) = false.
Proof.
  intros dm Hcl nm fid Hinn; rewrite forallb_forall in Hcl; specialize (Hcl (nm, fid) Hinn); cbn [fst snd] in Hcl.
  destruct (dm ! fid) as [[[fn|]|]|] eqn:Hdm; try discriminate.
  repeat match goal with H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?] end.
  repeat match goal with H : negb _ = true |- _ => apply negb_true_iff in H end.
  exists fn; repeat split; assumption.
Qed.

Theorem op_full70_all_29_interact_handlers_resolved :
  forall lp mask fid, jrb_linked_full_70 lp -> In (mask, fid) extract_interact_entries ->
    exists bf fn,
      Genv.find_symbol (globalenv lp) fid = Some bf /\
      Genv.find_funct_ptr (globalenv lp) bf = Some (Internal fn) /\
      stmt_action_writes_all_R (fn_body fn) = true /\
      stmt_assigns_ms_action (fn_body fn) = false /\
      stmt_has_loop (fn_body fn) = false /\
      stmt_has_ind_call (fn_body fn) = false /\
      stmt_has_builtin (fn_body fn) = false.
Proof.
  intros lp mask fid H70 Hin.
  destruct sInteractionHandlers_31_entries_29_distinct_exact as (_ & _ & _ & _ & Hcov & _).
  rewrite forallb_forall in Hcov; specialize (Hcov fid (in_map snd _ _ Hin)).
  apply existsb_exists in Hcov as [[nm nid] [Hinn Heq]]; apply Pos.eqb_eq in Heq; subst nid.
  destruct (interact_all_29_dm_sound (prog_defmap interaction.prog) interact_all_29_dm_and_writes_R nm fid Hinn)
    as (fn & Hdm & Hw & Ha & Hl & Hi & Hb).
  destruct (linkorder_resolves_funct lp interaction.prog fid fn (jrb_70_LO_interaction lp H70) Hdm) as (bf & Hs & Hf).
  rewrite Genv.find_funct_find_funct_ptr in Hf.
  exists bf, fn; repeat split; assumption.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. 70-TU `sInteractionHandlers` Layout & `mpi` Indirect Dispatch Step   *)
(* ----------------------------------------------------------------------- *)
Lemma jrb_70_interaction_handler_sizeof :
  forall lp, jrb_linked_full_70 lp ->
    let ce := genv_cenv (globalenv lp) in
    sizeof ce (Tstruct interaction._InteractionHandler noattr) = 8 /\
    field_offset_of ce interaction._InteractionHandler interaction._interactType = Some 0 /\
    field_offset_of ce interaction._InteractionHandler interaction._handler = Some 4.
Proof.
  intros lp H70; pose proof (jrb_70_LO_interaction lp H70) as LO.
  assert (Hce : forall s f ofs, check_field_ce (prog_comp_env interaction.prog) s f ofs None = true ->
            field_offset_of (genv_cenv (globalenv lp)) s f = Some ofs).
  { intros s f ofs Hchk; destruct (check_field_ce_decode (prog_comp_env interaction.prog) s f ofs None Hchk) as (co & Hco & Hcomp & Hfo).
    unfold field_offset_of; rewrite (linkorder_genv_cenv_extends lp interaction.prog s co LO Hco).
    rewrite (linkorder_field_offset_agree_ge lp interaction.prog f (co_members co) LO Hcomp); rewrite Hfo; reflexivity. }
  split; [| split; apply Hce; vm_cast_no_check (eq_refl true)].
  assert (Hct : complete_type (prog_comp_env interaction.prog) (Tstruct interaction._InteractionHandler noattr) = true) by (vm_cast_no_check (eq_refl true)).
  rewrite (linkorder_sizeof_agree lp interaction.prog (Tstruct interaction._InteractionHandler noattr) LO Hct).
  vm_cast_no_check (eq_refl 8).
Qed.

Lemma ptrofs_mul8_k : forall k : nat, (k < 31)%nat ->
  Ptrofs.unsigned (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints (Int.repr (Z.of_nat k)))) = 8 * Z.of_nat k /\
  Ptrofs.unsigned (Ptrofs.add (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints (Int.repr (Z.of_nat k)))) (Ptrofs.repr 4)) = 8 * Z.of_nat k + 4.
Proof.
  intros k Hlt; assert (Hk : 0 <= Z.of_nat k < 31) by lia.
  assert (Hmax : Ptrofs.max_unsigned = 4294967295) by (vm_compute; reflexivity).
  assert (Hmin : Int.min_signed = -2147483648) by (vm_compute; reflexivity).
  assert (Hmaxs : Int.max_signed = 2147483647) by (vm_compute; reflexivity).
  assert (Hm : Ptrofs.unsigned (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints (Int.repr (Z.of_nat k)))) = 8 * Z.of_nat k).
  { unfold Ptrofs.of_ints, Ptrofs.mul; rewrite Int.signed_repr by lia.
    rewrite (Ptrofs.unsigned_repr 8) by lia; rewrite (Ptrofs.unsigned_repr (Z.of_nat k)) by lia.
    exact (Ptrofs.unsigned_repr (8 * Z.of_nat k) ltac:(lia)). }
  split; [exact Hm | rewrite Ptrofs.add_unsigned, Hm, (Ptrofs.unsigned_repr 4) by lia; exact (Ptrofs.unsigned_repr (8 * Z.of_nat k + 4) ltac:(lia))].
Qed.

Theorem op_full70_mpi_table_lookup_exact :
  forall lp m b_tbl_int le (k : nat) mask fid,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) interaction._sInteractionHandlers = Some b_tbl_int ->
    sInteractionHandlers_intact_70 lp m b_tbl_int ->
    (k < 31)%nat ->
    nth_error extract_interact_entries k = Some (mask, fid) ->
    le ! interaction._i = Some (Vint (Int.repr (Z.of_nat k))) ->
    let elem_e := Ederef (Ebinop Oadd (Evar interaction._sInteractionHandlers (tarray (Tstruct interaction._InteractionHandler noattr) 31))
                                      (Etempvar interaction._i tint) (tptr (Tstruct interaction._InteractionHandler noattr)))
                         (Tstruct interaction._InteractionHandler noattr) in
    let ty_e := Efield elem_e interaction._interactType tuint in
    let fn_e := Efield elem_e interaction._handler (tptr (Tfunction [tptr (Tstruct interaction._MarioState noattr); tuint; tptr (Tstruct interaction._Object noattr)] tuint cc_default)) in
    eval_expr (globalenv lp) empty_env le m ty_e (Vint (Int.repr mask)) /\
    exists b_fn fn,
      eval_expr (globalenv lp) empty_env le m fn_e (Vptr b_fn Ptrofs.zero) /\
      Genv.find_symbol (globalenv lp) fid = Some b_fn /\
      Genv.find_funct_ptr (globalenv lp) b_fn = Some (Internal fn) /\
      In (mask, fid) extract_interact_entries.
Proof.
  intros lp m b_tbl_int le k mask fid H70 Stbl Hint Hlt Hnth Hi.
  destruct (Hint k mask fid Hnth) as (Lmask & b_fn & fn & Lptr & Hsfn & Hffn).
  destruct (jrb_70_interaction_handler_sizeof lp H70) as (Hsz & Hfo0 & Hfo4).
  assert (Hsz' : sizeof (globalenv lp) (Tstruct interaction._InteractionHandler noattr) = 8) by exact Hsz.
  destruct (ptrofs_mul8_k k Hlt) as [Hidx Hidx4].
  unfold field_offset_of in Hfo0, Hfo4.
  generalize Hfo0 Hfo4; set (ce := genv_cenv (globalenv lp)); destruct (ce ! interaction._InteractionHandler) as [co|] eqn:Eco; intros E0 E4; [| discriminate E0].
  destruct (field_offset ce interaction._interactType (co_members co)) as [[z0 [|]]|] eqn:Ef0; try discriminate E0; inv E0.
  destruct (field_offset ce interaction._handler (co_members co)) as [[z4 [|]]|] eqn:Ef4; try discriminate E4; inv E4.
  split.
  - eapply eval_Elvalue.
    + eapply eval_Efield_struct; [eapply eval_Elvalue | reflexivity | exact Eco | exact Ef0].
      * eapply eval_Ederef; eapply eval_Ebinop with (v1 := Vptr b_tbl_int Ptrofs.zero) (v2 := Vint (Int.repr (Z.of_nat k))).
        -- eapply eval_Elvalue; [eapply eval_Evar_global; [apply PTree.gempty | exact Stbl] | apply deref_loc_reference; reflexivity].
        -- apply eval_Etempvar; exact Hi.
        -- reflexivity.
      * apply deref_loc_copy; reflexivity.
    + eapply deref_loc_value; [reflexivity | cbn [Mem.loadv]; change (ptrofs_of_int Signed) with Ptrofs.of_ints; rewrite Hsz', Ptrofs.add_zero, Ptrofs.add_zero_l, Hidx; exact Lmask].
  - exists b_fn, fn; repeat split; try assumption; [| exact (nth_error_In _ _ Hnth)].
    eapply eval_Elvalue.
    + eapply eval_Efield_struct; [eapply eval_Elvalue | reflexivity | exact Eco | exact Ef4].
      * eapply eval_Ederef; eapply eval_Ebinop with (v1 := Vptr b_tbl_int Ptrofs.zero) (v2 := Vint (Int.repr (Z.of_nat k))).
        -- eapply eval_Elvalue; [eapply eval_Evar_global; [apply PTree.gempty | exact Stbl] | apply deref_loc_reference; reflexivity].
        -- apply eval_Etempvar; exact Hi.
        -- reflexivity.
      * apply deref_loc_copy; reflexivity.
    + eapply deref_loc_value; [reflexivity | cbn [Mem.loadv]; change (ptrofs_of_int Signed) with Ptrofs.of_ints; rewrite Hsz', Ptrofs.add_zero_l, Hidx4; exact Lptr].
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. 70-TU Interaction Setter Preservation & JRB A1 38-Behavior Closure   *)
(* ----------------------------------------------------------------------- *)
Theorem op_full70_interact_setter_preserves_R_ext :
  forall lp bm o_ms a argv m t m' vres,
    jrb_linked_full_70 lp ->
    (is_R_noA_closed_Z (Int.unsigned a) = true \/ a = Int.repr c_ACT_PICKING_UP_Z) ->
    Ptrofs.unsigned o_ms + 32 <= Ptrofs.modulus ->
    (eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_set_mario_action) [Vptr bm o_ms; Vint a; argv] t m' vres \/
     eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_drop_and_set_mario_action) [Vptr bm o_ms; Vint a; argv] t m' vres) ->
    ms_action_in_R_ext bm o_ms m'.
Proof.
  intros lp bm o_ms a argv m t m' vres H70 Ht Hwrap [Hs | Hd].
  - exact (set_mario_action_preserves_R_ext_70 lp bm o_ms a argv m t m' vres H70 Ht Hwrap Hs).
  - exact (drop_and_set_mario_action_preserves_R_ext_70 lp bm o_ms a argv m t m' vres H70 Ht Hwrap Hd).
Qed.

Theorem op_full70_jrb_a1_38_bhvs_and_interact_certified :
  forall lp, jrb_linked_full_70 lp ->
    (* All 38 JRB Area 1 behaviors have 0 absent enemies & 0 absent subtypes *)
    (match jrb_a1_all_bhvs with Some l => List.length l | None => O end) = 38%nat /\
    (match jrb_a1_all_bhvs with Some bhvs => forallb (fun b => negb (existsb (Pos.eqb b) absent_jrb_a1_enemy_bhvs)) bhvs | None => false end) = true /\
    (match jrb_a1_all_bhvs with Some bhvs => forallb (fun b => match find_bhv_gv b with Some gv => check_bhv_subtypes_clean (gvar_init gv) | None => true end) bhvs | None => false end) = true /\
    (* All 18/18 knockback actions & 2 direct interaction writers are in R_noA_JRB *)
    forallb (fun a => mem_Z a R_noA_JRB_closed_list) (extract_u32_table interaction.v_sForwardKnockbackActions) = true /\
    forallb (fun a => mem_Z a R_noA_JRB_closed_list) (extract_u32_table interaction.v_sBackwardKnockbackActions) = true /\
    stmt_action_writes_all_R (fn_body interaction.f_bounce_back_from_attack) = true /\
    stmt_action_writes_all_R (fn_body interaction.f_check_kick_or_punch_wall) = true /\
    (* All 31 entries / 29 distinct handlers resolve in globalenv lp *)
    (forall mask fid, In (mask, fid) extract_interact_entries ->
       exists bf fn, Genv.find_symbol (globalenv lp) fid = Some bf /\ Genv.find_funct_ptr (globalenv lp) bf = Some (Internal fn)) /\
    (* Every interaction setter call in R_noA_closed \/ {0x383} establishes R_noA_JRB_ext *)
    (forall bm o_ms a argv m t m' vres,
       (is_R_noA_closed_Z (Int.unsigned a) = true \/ a = Int.repr c_ACT_PICKING_UP_Z) ->
       Ptrofs.unsigned o_ms + 32 <= Ptrofs.modulus ->
       (eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_set_mario_action) [Vptr bm o_ms; Vint a; argv] t m' vres \/
        eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_drop_and_set_mario_action) [Vptr bm o_ms; Vint a; argv] t m' vres) ->
       ms_action_in_R_ext bm o_ms m').
Proof.
  intros lp H70; destruct jrb_a1_counts_exact as (_ & _ & _ & H38).
  destruct knockback_tables_all_18_in_R_closed as (_ & _ & Hkf & Hkb).
  destruct interaction_misc_targets_classified as (Hbb & Hck & _).
  refine (conj H38 (conj jrb_a1_zero_stomped_or_absent_enemies (conj jrb_a1_behavior_data_no_absent_subtypes (conj Hkf (conj Hkb (conj Hbb (conj Hck (conj _ _)))))))).
  - intros m0 f0 Hin; destruct (op_full70_all_29_interact_handlers_resolved lp m0 f0 H70 Hin) as (bf & fn & Hs & Hf & _); exact (ex_intro _ bf (ex_intro _ fn (conj Hs Hf))).
  - intros bm o_ms a argv m t m' vres Ht Hw Hfc; exact (op_full70_interact_setter_preserves_R_ext lp bm o_ms a argv m t m' vres H70 Ht Hw Hfc).
Qed.

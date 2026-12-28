(* ======================================================================= *)
(* OpTopHitboxSync70B.v -- 70-TU Lift of `OpMarioHitboxSync.v` (Part 2/2): *)
(*   - `op_full70_mario_update_hitbox_and_cap_model_exec`                  *)
(* ZERO `Admitted`, ZERO custom axioms, <= 300 lines.                      *)
(* ======================================================================= *)
From Coq Require Import ZArith Reals List Bool PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs OpGoalSpec.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull OpMarioHitboxSync OpTopHitboxSync70A.

Local Open Scope Z_scope.
Local Opaque Float32.of_int Float32.of_bits Float32.to_bits.

Local Ltac hr70_if_bs lp b_ms b_body Pframe Hlem Hlbs Hbody_to_P Hunc_out :=
  let handle_branch Hbr :=
    first
    [ inv Hbr; split; [reflexivity | split; [reflexivity | split; [exact Hlem | split; [exact Hlbs | apply Mem.unchanged_on_refl]]]]
    | destruct (exec_assign_bodystate_field _ _ _ _ _ _ _ _ _ _ _ Hlbs Hbr) as (-> & -> & -> & Hu);
      split; [reflexivity | split; [reflexivity | split; [exact Hlem | split; [exact Hlbs | exact (Hbody_to_P _ _ Hu)]]]]
    | eapply (exec_set_assign_bodystate_field _ _ _ b_body) in Hbr;
      [ destruct Hbr as (-> & -> & Hlm & Hlb & _ & Hu); rewrite Hlem in Hlm; rewrite Hlbs in Hlb;
        split; [reflexivity | split; [reflexivity | split; [exact Hlm | split; [exact Hlb | exact (Hbody_to_P _ _ Hu)]]]]
      | fast_id_neq | fast_id_neq | fast_id_neq | exact Hlbs ]
    | inv Hbr; lazymatch goal with Hbr2 : exec_stmt _ _ _ _ _ (if ?b2 then _ else _) _ _ _ _ |- _ =>
        destruct b2; cbv iota in *;
        (eapply (exec_assign_bodystate_field _ _ _ b_body) in Hbr2;
         [ destruct Hbr2 as (-> & -> & -> & Hu);
           split; [reflexivity | split; [reflexivity | split; [exact Hlem | split; [exact Hlbs | exact (Hbody_to_P _ _ Hu)]]]]
         | exact Hlbs ]) end ] in
  lazymatch goal with Hsq : exec_stmt _ _ empty_env ?le_c ?m_c (Ssequence (Sifthenelse ?ec ?st ?sf) ?srest) _ _ _ _ |- _ =>
    assert (Hif : forall tr_i le_i m_i out_i,
        exec_stmt function_entry2 (globalenv lp) empty_env le_c m_c (Sifthenelse ec st sf) tr_i le_i m_i out_i ->
        tr_i = E0 /\ out_i = Out_normal /\ le_i ! mario._m = Some (Vptr b_ms Ptrofs.zero) /\
        le_i ! mario._bodyState = Some (Vptr b_body Ptrofs.zero) /\ Mem.unchanged_on Pframe m_c m_i);
    [ intros tr_i le_i m_i out_i Hi; inv Hi;
      lazymatch goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b; cbv iota in *; handle_branch Hbr end
    | inv Hsq;
      [ match goal with Hi0 : exec_stmt _ _ _ _ _ (Sifthenelse ec st sf) _ _ _ Out_normal |- _ =>
          destruct (Hif _ _ _ _ Hi0) as (-> & _ & Hlem_n & Hlbs_n & Hunc_out); clear Hif Hlem Hlbs; rename Hlem_n into Hlem; rename Hlbs_n into Hlbs end
      | match goal with Hi0 : exec_stmt _ _ _ _ _ (Sifthenelse ec st sf) _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
          destruct (Hif _ _ _ _ Hi0) as (_ & Ho & _); congruence end ] ] end.

Theorem op_full70_mario_update_hitbox_and_cap_model_exec :
  forall lp m b_gm b_ms b_obj b_body fl act tr m' vres,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    b_body <> b_obj -> b_body <> b_ms -> b_obj <> b_ms -> b_body <> b_gm -> b_obj <> b_gm ->
    Mem.load Mint32 m b_gm 0 = Some (Vptr b_ms Ptrofs.zero) ->
    Mem.load Mint32 m b_ms MHS_MS_FLAGS_OFF = Some (Vint fl) ->
    Mem.load Mint32 m b_ms MHS_MS_ACTION_OFF = Some (Vint act) ->
    Mem.load Mint32 m b_ms MHS_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 m b_ms MHS_MS_BODYSTATE_OFF = Some (Vptr b_body Ptrofs.zero) ->
    Mem.load Mint16unsigned m b_ms MHS_MS_CAPTIMER_OFF = Some (Vint Int.zero) ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal mario.f_mario_update_hitbox_and_cap_model) [Vptr b_ms Ptrofs.zero] tr m' vres ->
    tr = E0 /\ vres = Vundef /\
    Mem.load Mfloat32 m' b_obj OpGoalSpec.OBJ_HHEIGHT_OFF =
      Some (Vsingle (if Int.eq (Int.and act (Int.repr c_ACT_FLAG_SHORT_HITBOX)) Int.zero
                     then MARIO_HEIGHT_NORMAL_F32 else MARIO_HEIGHT_SHORT_F32)) /\
    Mem.unchanged_on
      (fun b o => (b <> b_body /\ b <> b_obj) \/ (b = b_obj /\ ((4 <= o /\ o < 508) \/ 512 <= o))) m m'.
Proof.
  intros lp m b_gm b_ms b_obj b_body fl act tr m' vres
         H70 Hsym_gm Hne_bo Hne_bm Hne_om Hne_bg Hne_og Hld_gm Hfl Hact Hmo Hbs Hct Hfun.
  pose proof (jrb_linked_full_70_has_mario_hitbox_cenv lp H70) as Hce.
  destruct (linked_full_70_preserves_mario_hitbox_sync lp H70)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (b_cap & Hsym_cap & Hfn_cap) & _).
  destruct Hce as (Hms_ce & Hob_ce & Hon_ce & Hgo_ce & Hgn_ce & Hbs_ce & Hu727_ce).
  assert (Hce_all : mario_hitbox_cenv (genv_cenv (globalenv lp))) by (repeat split; assumption).
  destruct Hms_ce as (co_ms & Hco_ms & Hsu_ms & _ & _ & _ & _ & _ & _ & Hfo_mo & Hfo_bs & _).
  destruct Hob_ce as (co_ob & Hco_ob & Hsu_ob & Hfo_hd & _).
  destruct Hon_ce as (co_on & Hco_on & Hsu_on & Hfo_gfx).
  destruct Hgo_ce as (co_go & Hco_go & Hsu_go & Hfo_nd & _).
  destruct Hgn_ce as (co_gn & Hco_gn & Hsu_gn & Hfo_gfl).
  inv Hfun; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [fn_vars fn_params fn_temps mario.f_mario_update_hitbox_and_cap_model] in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [bind_parameter_temps] in Hb; injection Hb as <- end.
  match goal with Hfr : Mem.free_list _ _ = Some _ |- _ => cbn [blocks_of_env PTree.elements PTree.xelements map Mem.free_list] in Hfr; injection Hfr as <- end.
  cbn [fn_body mario.f_mario_update_hitbox_and_cap_model] in *.
  set (Pframe := fun (b : block) (o : Z) => (b <> b_body /\ b <> b_obj) \/ (b = b_obj /\ ((4 <= o /\ o < 508) \/ 512 <= o))).
  assert (Hbody_to_P : forall mA mB, Mem.unchanged_on (fun b _ => b <> b_body) mA mB -> Mem.unchanged_on Pframe mA mB)
    by (intros mA mB Hu; eapply Mem.unchanged_on_implies; [exact Hu | intros b0 o0 [[Hn _] | [-> _]] _; [exact Hn | exact (not_eq_sym Hne_bo)]]).
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._bodyState _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._bodyState _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Efield _ mario._marioBodyState _) _ |- _ =>
    inv He; match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; clean_typeof end;
    match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end;
    match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._m _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    resolve_temp_lookup; repeat match goal with H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; inv H2 | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; inv H2 end;
    inv_deref_any; rewrite (mhs_ptrofs_zero_add MHS_MS_BODYSTATE_OFF ltac:(unfold MHS_MS_BODYSTATE_OFF; rewrite mhs_ptrofs_max_unsigned; lia)) in *; rewrite Hbs in *;
    match goal with E : Some (Vptr b_body Ptrofs.zero) = Some _ |- _ => first [subst_rhs2 E | subst_rhs E] end end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Scall (Some mario._t'1) _ _) (Sset mario._flags _)) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
      inv H1; [match goal with Hs0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs0; congruence end | match goal with Hc0 : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc0; congruence end] end] end.
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some mario._t'1) _ _) (Sset mario._flags _)) _ _ _ Out_normal |- _ =>
    inv H1; [| match goal with Hc0 : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc0; congruence end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some mario._t'1) _ _) _ _ _ Out_normal |- _ => inv Hc end; cbn [set_opttemp] in *.
  match goal with He : eval_expr _ _ _ _ (Evar mario._update_and_return_cap_flags _) _ |- _ =>
    inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
    inv_deref_any; rewrite Hsym_cap in *; match goal with E : Some b_cap = Some _ |- _ => subst_rhs E end end.
  match goal with Hff : Genv.find_funct _ (Vptr _ Ptrofs.zero) = Some _ |- _ => rewrite Hfn_cap in Hff; inv Hff end.
  match goal with Hcf : classify_fun _ = fun_case_f _ _ _ |- _ => cbn [typeof classify_fun] in Hcf; inv Hcf end.
  match goal with Hel : eval_exprlist _ _ _ _ ((Etempvar mario._m _) :: nil) _ _ |- _ =>
    inv Hel; match goal with Hel2 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hel2 end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._m _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    resolve_temp_lookup; match goal with Hca : sem_cast (Vptr b_ms Ptrofs.zero) _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hca; unfold tptr in Hca; rewrite mhs_sem_cast_ptr_id in Hca by (left; eexists; eexists; reflexivity); inv Hca end end.
  match goal with Hcall : eval_funcall _ _ ?m0 (Internal mario.f_update_and_return_cap_flags) _ _ _ _ |- _ =>
    destruct (op_full70_update_and_return_cap_flags_capTimer0_pure lp m0 b_ms fl _ _ _ H70 Hfl Hct Hcall) as (-> & -> & ->) end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._flags _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._t'1 _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; resolve_temp_lookup.
  match goal with Hrem : exec_stmt _ _ empty_env ?le2 _ _ _ _ _ _ |- _ =>
    assert (Hlem2 : le2 ! mario._m = Some (Vptr b_ms Ptrofs.zero)) by (repeat (rewrite PTree.gso by fast_id_neq); rewrite PTree.gss; reflexivity);
    assert (Hlbs2 : le2 ! mario._bodyState = Some (Vptr b_body Ptrofs.zero)) by (repeat (rewrite PTree.gso by fast_id_neq); rewrite PTree.gss; reflexivity) end.
  hr70_if_bs lp b_ms b_body Pframe Hlem2 Hlbs2 Hbody_to_P Hunc3.
  hr70_if_bs lp b_ms b_body Pframe Hlem2 Hlbs2 Hbody_to_P Hunc4.
  hr70_if_bs lp b_ms b_body Pframe Hlem2 Hlbs2 Hbody_to_P Hunc5.
  match type of Hunc3 with Mem.unchanged_on _ ?mA _ => match type of Hunc5 with Mem.unchanged_on _ _ ?mB =>
    assert (Hunc35 : Mem.unchanged_on Pframe mA mB) by (eapply Mem.unchanged_on_trans; [exact Hunc3 | eapply Mem.unchanged_on_trans; [exact Hunc4 | exact Hunc5]]) end end.
  assert (Hld_gm5 : Mem.load Mint32 _ b_gm 0 = Some (Vptr b_ms Ptrofs.zero))
    by (eapply mhs_load_unchanged_on; [exact Hunc35 | intros; left; split; [exact (not_eq_sym Hne_bg) | exact (not_eq_sym Hne_og)] | exact Hld_gm]).
  assert (Hmo5 : Mem.load Mint32 _ b_ms MHS_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero))
    by (eapply mhs_load_unchanged_on; [exact Hunc35 | intros; left; split; [exact (not_eq_sym Hne_bm) | exact (not_eq_sym Hne_om)] | exact Hmo]).
  match goal with Hsq : exec_stmt _ _ empty_env ?le5 ?m5 (Ssequence (Ssequence ?scond (Sifthenelse (Etempvar mario._t'2 tint) ?sbody Sskip)) ?srest) _ _ _ _ |- _ =>
    set (le5_cur := le5) in *; set (m5_cur := m5) in *; set (scond6 := scond) in Hsq; set (sbody6 := sbody) in Hsq end.
  assert (Hstep6 : forall tr6 le6 m6 out6,
      exec_stmt function_entry2 (globalenv lp) empty_env le5_cur m5_cur (Ssequence scond6 (Sifthenelse (Etempvar mario._t'2 tint) sbody6 Sskip)) tr6 le6 m6 out6 ->
      tr6 = E0 /\ out6 = Out_normal /\ le6 ! mario._m = Some (Vptr b_ms Ptrofs.zero) /\ le6 ! mario._bodyState = Some (Vptr b_body Ptrofs.zero) /\ Mem.unchanged_on Pframe m5_cur m6).
  { intros tr6 le6 m6 out6 H6.
    assert (Hcond6 : forall trc lec mc outc, exec_stmt function_entry2 (globalenv lp) empty_env le5_cur m5_cur scond6 trc lec mc outc ->
        trc = E0 /\ mc = m5_cur /\ outc = Out_normal /\ lec ! mario._m = Some (Vptr b_ms Ptrofs.zero) /\ lec ! mario._bodyState = Some (Vptr b_body Ptrofs.zero)).
    { intros trc lec mc outc Hc6; subst scond6.
      inv Hc6; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end].
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'17 _) _ _ _ Out_normal |- _ => inv Hs end.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
      match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b; cbv iota in *;
        [ inv Hbr; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end];
          match goal with Hs1 : exec_stmt _ _ _ _ _ (Sset mario._t'18 _) _ _ _ _ |- _ => inv Hs1 end;
          match goal with Hs2 : exec_stmt _ _ _ _ _ (Sset mario._t'2 _) _ _ _ _ |- _ => inv Hs2 end;
          repeat (rewrite E0_left || rewrite E0_right); repeat split; repeat (rewrite PTree.gso by fast_id_neq); assumption
        | inv Hbr; repeat (rewrite E0_left || rewrite E0_right); repeat split; repeat (rewrite PTree.gso by fast_id_neq); assumption ] end. }
    inv H6; [| match goal with Hc0 : exec_stmt _ _ _ _ _ scond6 _ _ _ ?o, Hn : ?o <> Out_normal |- _ => destruct (Hcond6 _ _ _ _ Hc0) as (_ & _ & Ho & _); congruence end].
    match goal with Hc0 : exec_stmt _ _ _ _ _ scond6 _ _ _ Out_normal |- _ => destruct (Hcond6 _ _ _ _ Hc0) as (-> & -> & _ & Hlm6 & Hlb6) end.
    match goal with Hi6 : exec_stmt _ _ _ _ _ (Sifthenelse _ sbody6 Sskip) _ _ _ _ |- _ => inv Hi6 end.
    match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then sbody6 else Sskip) _ _ _ _ |- _ => destruct b; cbv iota in *;
      [| inv Hbr; repeat (rewrite E0_left || rewrite E0_right); split_and; [reflexivity | reflexivity | exact Hlm6 | exact Hlb6 | apply Mem.unchanged_on_refl]] end.
    subst sbody6.
    match goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'12 _) _) _ _ _ _ |- _ => inv Hbr; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'12 _) _ _ _ Out_normal |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Evar mario._gMarioState _) _ |- _ =>
      inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
      inv_deref_any; rewrite Hsym_gm in *; match goal with E : Some b_gm = Some _ |- _ => subst_rhs E end;
      rewrite Ptrofs.unsigned_zero in *; rewrite Hld_gm5 in *; match goal with E : Some (Vptr b_ms Ptrofs.zero) = Some _ |- _ => first [subst_rhs2 E | subst_rhs E] end end.
    match goal with Hsq1 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'13 _) _) _ _ _ _ |- _ => inv Hsq1; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'13 _) _ _ _ Out_normal |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Efield _ mario._marioObj _) _ |- _ =>
      inv He; match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; clean_typeof end;
      match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end;
      match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end;
      match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._t'12 _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      resolve_temp_lookup; repeat match goal with H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; inv H2 | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; inv H2 end;
      inv_deref_any; rewrite (mhs_ptrofs_zero_add MHS_MS_MARIOOBJ_OFF ltac:(unfold MHS_MS_MARIOOBJ_OFF; rewrite mhs_ptrofs_max_unsigned; lia)) in *; rewrite Hmo5 in *;
      match goal with E : Some (Vptr b_obj Ptrofs.zero) = Some _ |- _ => first [subst_rhs2 E | subst_rhs E] end end.
    repeat match goal with Hsqp : exec_stmt _ _ _ _ _ (Ssequence (Sset ?tp _) _) _ _ _ _ |- _ =>
      inv Hsqp; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end];
      match goal with Hsp : exec_stmt _ _ _ _ _ (Sset tp _) _ _ _ Out_normal |- _ => inv Hsp end end.
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ mario._flags tshort) _) _ _ _ _ |- _ => inv Ha end.
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ mario._flags _) _ _ _ |- _ => inv Hl; clean_typeof end.
    match goal with He1 : eval_expr _ _ _ _ (Efield _ mario._node _) _ |- _ => inv He1; inv_deref_any; match goal with Hl1 : eval_lvalue _ _ _ _ (Efield _ mario._node _) _ _ _ |- _ => inv Hl1; clean_typeof end end.
    match goal with He2 : eval_expr _ _ _ _ (Efield _ mario._gfx _) _ |- _ => inv He2; inv_deref_any; match goal with Hl2 : eval_lvalue _ _ _ _ (Efield _ mario._gfx _) _ _ _ |- _ => inv Hl2; clean_typeof end end.
    match goal with He3 : eval_expr _ _ _ _ (Efield _ mario._header _) _ |- _ => inv He3; inv_deref_any; match goal with Hl3 : eval_lvalue _ _ _ _ (Efield _ mario._header _) _ _ _ |- _ => inv Hl3; clean_typeof end end.
    match goal with He4 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He4; inv_deref_any; match goal with Hl4 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl4 end end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._t'13 _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; resolve_temp_lookup.
    repeat match goal with H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; inv H2 | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; inv H2 end.
    inv_assign_any; unfold MHS_OBJ_HEADER_OFF in *; change (Ptrofs.repr 0) with Ptrofs.zero in *;
    repeat (rewrite Ptrofs.add_zero_l in * || rewrite Ptrofs.add_zero in *);
    rewrite Ptrofs.unsigned_repr in * by (unfold MHS_OBJ_GFX_FLAGS_OFF; rewrite mhs_ptrofs_max_unsigned; lia).
    match goal with Hst : Mem.store Mint16signed _ b_obj MHS_OBJ_GFX_FLAGS_OFF _ = Some _ |- _ =>
      repeat (rewrite E0_left || rewrite E0_right); split_and;
      [ reflexivity | reflexivity | repeat (rewrite PTree.gso by fast_id_neq); exact Hlm6 | repeat (rewrite PTree.gso by fast_id_neq); exact Hlb6
      | eapply Mem.store_unchanged_on; [exact Hst |]; unfold Pframe; intros i Hi [[_ Hno] | [_ Ho]]; [exact (Hno eq_refl) | unfold MHS_OBJ_GFX_FLAGS_OFF in *; cbn [size_chunk] in *; lia]] end. }
  match goal with Hsq : exec_stmt _ _ empty_env le5_cur m5_cur (Ssequence (Ssequence scond6 _) _) _ _ _ _ |- _ =>
    inv Hsq; [match goal with H6 : exec_stmt _ _ _ _ _ (Ssequence scond6 _) _ _ _ Out_normal |- _ => destruct (Hstep6 _ _ _ _ H6) as (-> & _ & Hlem6 & Hlbs6 & Hunc6); clear Hstep6 Hlem2 Hlbs2; rename Hlem6 into Hlem2; rename Hlbs6 into Hlbs2 end
    | match goal with H6 : exec_stmt _ _ _ _ _ (Ssequence scond6 _) _ _ _ ?o, Hn : ?o <> Out_normal |- _ => destruct (Hstep6 _ _ _ _ H6) as (_ & Ho & _); congruence end] end.
  subst le5_cur m5_cur scond6 sbody6.
  hr70_if_bs lp b_ms b_body Pframe Hlem2 Hlbs2 Hbody_to_P Hunc7.
  hr70_if_bs lp b_ms b_body Pframe Hlem2 Hlbs2 Hbody_to_P Hunc8.
  match type of Hunc35 with Mem.unchanged_on _ ?mA _ => match type of Hunc8 with Mem.unchanged_on _ _ ?mB =>
    assert (Hunc38 : Mem.unchanged_on Pframe mA mB) by (eapply Mem.unchanged_on_trans; [exact Hunc35 | eapply Mem.unchanged_on_trans; [exact Hunc6 | eapply Mem.unchanged_on_trans; [exact Hunc7 | exact Hunc8]]]) end end.
  assert (Hact8 : Mem.load Mint32 _ b_ms MHS_MS_ACTION_OFF = Some (Vint act))
    by (eapply mhs_load_unchanged_on; [exact Hunc38 | intros; left; split; [exact (not_eq_sym Hne_bm) | exact (not_eq_sym Hne_om)] | exact Hact]).
  assert (Hmo8 : Mem.load Mint32 _ b_ms MHS_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero))
    by (eapply mhs_load_unchanged_on; [exact Hunc38 | intros; left; split; [exact (not_eq_sym Hne_bm) | exact (not_eq_sym Hne_om)] | exact Hmo]).
  match goal with Hsq : exec_stmt _ _ empty_env ?le8 ?m8 (Ssequence ?shh ?s10) _ _ _ _ |- _ =>
    change shh with s_mario_update_hitbox_height in Hsq; inv Hsq;
    [ match goal with Hhh : exec_stmt _ _ empty_env le8 m8 s_mario_update_hitbox_height _ _ ?m9 Out_normal |- _ =>
        destruct (op_mario_update_hitbox_height_stmt_exec _ _ _ b_ms b_obj act _ _ _ _ Hce_all Hlem2 Hact8 Hmo8 Hhh) as (-> & _ & Hlem9 & Hlbs9 & Hres_hh9 & Hunc9);
        rewrite Hlem2 in Hlem9; rewrite Hlbs2 in Hlbs9; clear Hlem2 Hlbs2; rename Hlem9 into Hlem2; rename Hlbs9 into Hlbs2 end
    | match goal with Hhh : exec_stmt _ _ empty_env le8 m8 s_mario_update_hitbox_height _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
        destruct (op_mario_update_hitbox_height_stmt_exec _ _ _ b_ms b_obj act _ _ _ _ Hce_all Hlem2 Hact8 Hmo8 Hhh) as (_ & Ho & _); congruence end] end.
  match type of Hunc9 with Mem.unchanged_on _ ?mA ?mB => assert (Hunc9_P : Mem.unchanged_on Pframe mA mB) by (eapply Mem.unchanged_on_implies; [exact Hunc9 | intros b0 o0 [[_ Hno] | [-> Ho]] _; [left; exact Hno | right; lia]]) end.
  match goal with H10 : exec_stmt _ _ empty_env ?le9 ?m9 (Ssequence ?sc10 (Sifthenelse (Etempvar mario._t'3 tint) ?sb10 Sskip)) _ _ ?m_fin _ |- _ =>
    set (le9_cur := le9) in *; set (m9_cur := m9) in *; set (mfin_cur := m_fin) in *; set (sc10_s := sc10) in H10; set (sb10_s := sb10) in H10 end.
  assert (Hcond10 : forall trc lec mc outc, exec_stmt function_entry2 (globalenv lp) empty_env le9_cur m9_cur sc10_s trc lec mc outc ->
      trc = E0 /\ mc = m9_cur /\ outc = Out_normal /\ lec ! mario._bodyState = Some (Vptr b_body Ptrofs.zero)).
  { intros trc lec mc outc Hc10; subst sc10_s.
    inv Hc10; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end].
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'7 _) _ _ _ Out_normal |- _ => inv Hs end.
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
    match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b; cbv iota in *;
      [ inv Hbr; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end];
        match goal with Hs1 : exec_stmt _ _ _ _ _ (Sset mario._t'8 _) _ _ _ _ |- _ => inv Hs1 end;
        match goal with Hs2 : exec_stmt _ _ _ _ _ (Sset mario._t'3 _) _ _ _ _ |- _ => inv Hs2 end;
        repeat (rewrite E0_left || rewrite E0_right); repeat split; repeat (rewrite PTree.gso by fast_id_neq); exact Hlbs2
      | inv Hbr; repeat (rewrite E0_left || rewrite E0_right); repeat split; repeat (rewrite PTree.gso by fast_id_neq); exact Hlbs2 ] end. }
  match goal with H10 : exec_stmt _ _ empty_env le9_cur m9_cur (Ssequence sc10_s _) _ _ mfin_cur _ |- _ =>
    inv H10; [| match goal with Hc0 : exec_stmt _ _ _ _ _ sc10_s _ _ _ ?o, Hn : ?o <> Out_normal |- _ => destruct (Hcond10 _ _ _ _ Hc0) as (_ & _ & Ho & _); congruence end] end.
  match goal with Hc0 : exec_stmt _ _ _ _ _ sc10_s _ _ _ Out_normal |- _ => destruct (Hcond10 _ _ _ _ Hc0) as (-> & -> & _ & Hlb10) end.
  match goal with Hi10 : exec_stmt _ _ _ _ _ (Sifthenelse _ sb10_s Sskip) _ _ _ _ |- _ => inv Hi10 end.
  match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then sb10_s else Sskip) _ _ _ _ |- _ => destruct b; cbv iota in * end.
  - subst sb10_s.
    match goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset mario._t'6 _) _) _) _ _ _ _ |- _ =>
      inv Hbr; [| match goal with Hs1 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'6 _) _) _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
        eapply (exec_set_assign_bodystate_field _ _ _ b_body) in Hs1; [destruct Hs1 as (_ & Ho & _); congruence | fast_id_neq | fast_id_neq | fast_id_neq | exact Hlb10] end] end.
    match goal with Hs1 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'6 _) _) _ _ _ Out_normal |- _ =>
      eapply (exec_set_assign_bodystate_field _ _ _ b_body) in Hs1; [destruct Hs1 as (-> & _ & _ & Hlb10b & _ & Hunc10a); rewrite Hlb10 in Hlb10b | fast_id_neq | fast_id_neq | fast_id_neq | exact Hlb10] end.
    match goal with Hs2 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'4 _) (Ssequence (Sset mario._t'5 _) _)) _ _ _ _ |- _ =>
      inv Hs2; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
    match goal with H4 : exec_stmt _ _ _ _ _ (Sset mario._t'4 _) _ _ _ Out_normal |- _ => inv H4 end.
    match goal with H5a : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'5 _) _) _ _ _ _ |- _ =>
      eapply (exec_set_assign_bodystate_field _ _ _ b_body) in H5a; [destruct H5a as (-> & -> & _ & _ & _ & Hunc10b) | fast_id_neq | fast_id_neq | fast_id_neq | rewrite PTree.gso by fast_id_neq; exact Hlb10b] end.
    assert (Hunc10 : Mem.unchanged_on (fun b _ => b <> b_body) m9_cur mfin_cur) by (eapply Mem.unchanged_on_trans; [exact Hunc10a | exact Hunc10b]).
    subst le9_cur m9_cur mfin_cur sc10_s; match goal with Ho : outcome_result_value Out_normal _ _ _ |- _ => cbn [outcome_result_value fn_return mario.f_mario_update_hitbox_and_cap_model tvoid] in Ho; subst end.
    repeat (rewrite E0_left || rewrite E0_right); split_and; [reflexivity | reflexivity | eapply mhs_load_unchanged_on; [exact Hunc10 | intros; exact (not_eq_sym Hne_bo) | exact Hres_hh9] | eapply Mem.unchanged_on_trans; [exact Hunc38 | eapply Mem.unchanged_on_trans; [exact Hunc9_P | exact (Hbody_to_P _ _ Hunc10)]]].
  - subst le9_cur m9_cur mfin_cur sc10_s sb10_s; match goal with Hbr : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hbr end.
    match goal with Ho : outcome_result_value Out_normal _ _ _ |- _ => cbn [outcome_result_value fn_return mario.f_mario_update_hitbox_and_cap_model tvoid] in Ho; subst end.
    repeat (rewrite E0_left || rewrite E0_right); split_and; [reflexivity | reflexivity | exact Hres_hh9 | eapply Mem.unchanged_on_trans; [exact Hunc38 | exact Hunc9_P]].
Qed.

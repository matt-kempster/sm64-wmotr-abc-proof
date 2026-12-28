(* OpTopActionClosure70E.v -- Stub #5E: Full `Sloop` induction for
   `interaction.f_mario_process_interactions` directly on `jrb_linked_full_70 lp`.
   0 Admitted, 0 custom axioms, <= 250L. *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking Errors.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require mario interaction.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpClight0xAActionSafety OpClight0xACheckStmtSound OpClight0xAEvalExprSound OpClight0xATraceElim OpClight0xASetterDischarge OpClight0xAExecMarioClose OpActPickingUpClosure OpClightInteractActionSafety OpTopActionClosureRawA OpTopActionClosureRawB OpTopActionRegionFull70A OpTopActionClosure70A OpTopActionClosure70B OpTopActionClosure70C OpTopActionClosure70D.

Local Open Scope Z_scope.
Local Opaque jrb_linked_full_70 mario.prog interaction.prog prog_comp_env.

Local Ltac split_seq H la ma H1 H2 :=
  let t1 := fresh "t" in let t2 := fresh "t" in
  eapply exec_stmt_seq_normal in H; [destruct H as [t1 [t2 [la [ma [H1 H2]]]]] | reflexivity].

Theorem op_full70_mpi_loop_preserves_R_ext : forall lp bm b_tbl le m t le' m' out,
  jrb_linked_full_70 lp ->
  Genv.find_symbol (globalenv lp) interaction._sInteractionHandlers = Some b_tbl ->
  bm <> b_tbl ->
  mpi_29_handlers_contract lp bm b_tbl ->
  le ! interaction._m = Some (Vptr bm Ptrofs.zero) ->
  (exists k : nat, (k <= 31)%nat /\ le ! interaction._i = Some (Vint (Int.repr (Z.of_nat k)))) ->
  sInteractionHandlers_intact_70 lp m b_tbl ->
  ms_action_in_R_ext bm Ptrofs.zero m ->
  exec_stmt function_entry2 (globalenv lp) empty_env le m s_mpi_loop_stmt t le' m' out ->
  out = Out_normal /\
  le' ! interaction._m = Some (Vptr bm Ptrofs.zero) /\
  ms_action_in_R_ext bm Ptrofs.zero m' /\ sInteractionHandlers_intact_70 lp m' b_tbl.
Proof.
  intros lp bm b_tbl le m t le' m' out H70 Stbl Hbt H29 Hm Hi Hint Hpre Hx.
  destruct (jrb_70_mpi_mario_offsets lp H70) as (_ & _ & _ & _ & Hfo_col).
  assert (Hsz_ih : sizeof (globalenv lp) (Tstruct interaction._InteractionHandler noattr) = 8)
    by (exact (proj1 (jrb_70_interaction_handler_sizeof lp H70))).
  destruct (linkorder_resolves_funct lp interaction.prog interaction._mario_get_collided_object interaction.f_mario_get_collided_object
              (jrb_70_LO_interaction lp H70)
              ltac:(vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal interaction.f_mario_get_collided_object))))))
    as (bmg & Smg & Fmg).
  assert (Hlen_ent : List.length extract_interact_entries = 31%nat) by (vm_cast_no_check (eq_refl 31%nat)).
  assert (Hbody : forall l0 m0 t0 l1 m1 o0,
    l0 ! interaction._m = Some (Vptr bm Ptrofs.zero) ->
    (exists k : nat, (k <= 31)%nat /\ l0 ! interaction._i = Some (Vint (Int.repr (Z.of_nat k)))) ->
    sInteractionHandlers_intact_70 lp m0 b_tbl -> ms_action_in_R_ext bm Ptrofs.zero m0 ->
    exec_stmt function_entry2 (globalenv lp) empty_env l0 m0 s_mpi_loop_body t0 l1 m1 o0 ->
    ((o0 = Out_normal /\ exists k : nat, (k < 31)%nat /\ l1 ! interaction._i = Some (Vint (Int.repr (Z.of_nat k)))) \/
     o0 = Out_break) /\
    l1 ! interaction._m = Some (Vptr bm Ptrofs.zero) /\
    ms_action_in_R_ext bm Ptrofs.zero m1 /\ sInteractionHandlers_intact_70 lp m1 b_tbl).
  { intros l0 m0 t0 l1 m1 o0 Hl0 [k [Hkle Hk]] Hi0 Hp0 Hb.
    unfold s_mpi_loop_body, s_mpi_loop_stmt in Hb; cbn [fn_body interaction.f_mario_process_interactions] in Hb.
    inv Hb;
      [| match goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ =>
           inv Hg; destruct b;
           [match goal with H : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv H; congruence end
           |match goal with H : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv H; exact (conj (or_intror eq_refl) (conj Hl0 (conj Hp0 Hi0))) end] end].
    match goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ Out_normal |- _ =>
      inv Hg; destruct b;
      [match goal with H : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv H end
      |match goal with H : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv H; congruence end] end.
    assert (Hlt : (k < 31)%nat).
    { destruct (Nat.lt_ge_cases k 31) as [Hlt | Hge]; [exact Hlt |].
      exfalso; assert (Heq31 : k = 31%nat) by lia; subst k.
      match goal with Hbop : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ =>
        destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ Hbop) as (w1 & w2 & Hv1 & Hv2 & Hop) end.
      apply cl_eval_temp_inv in Hv1; rewrite Hk in Hv1; inv Hv1.
      inv Hv2; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
      match goal with H : eval_expr _ _ _ _ (Ebinop Odiv _ _ _) _ |- _ =>
        destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ H) as (va & vb & Ha & Hb0 & Hdiv) end.
      inv Ha; inv Hb0; try (match goal with H0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H0 end).
      cbn [typeof] in Hdiv;
      assert (Hsz_arr : sizeof (globalenv lp) (tarray (Tstruct interaction._InteractionHandler noattr) 31) = 248)
        by (cbn [tarray sizeof]; exact (f_equal (fun z => z * 31) Hsz_ih));
      rewrite Hsz_arr, Hsz_ih in Hdiv;
      unfold sem_binary_operation, sem_div, classify_binarith, sem_binarith, Vptrofs in Hdiv;
      cbn [Archi.ptr64 typeof] in Hdiv; inv Hdiv.
      match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast in Hsc; cbn [typeof Archi.ptr64] in Hsc; inv Hsc end.
      cbn [typeof sem_binary_operation sem_cmp classify_cmp] in Hop; inv Hop.
      match goal with Hbv : bool_val _ _ _ = Some true |- _ => cbn [typeof bool_val] in Hbv; vm_compute in Hbv; discriminate end. }
    destruct (nth_error extract_interact_entries k) as [[mask fid]|] eqn:Hnth;
      [| exfalso; apply nth_error_None in Hnth; lia].
    match goal with Hr : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._interactType _) _) _ _ _ _ |- _ =>
      split_seq Hr li mi Hseti Hr2 end.
    inv Hseti.
    match goal with Hev : eval_expr _ _ _ _ (Efield _ interaction._interactType tuint) _ |- _ =>
      pose proof (mpi_lookup_interactType_eq lp _ b_tbl _ k mask fid H70 Stbl Hi0 Hlt Hnth Hk _ Hev) as -> end.
    split_seq Hr2 l14 m14 Hs14 Hif_col.
    inv Hs14.
    match goal with Hif : exec_stmt _ _ _ ?lx _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ =>
      assert (Hm14 : lx ! interaction._m = Some (Vptr bm Ptrofs.zero)) by (cl_ptree_lookup; exact Hl0);
      assert (Hi14 : lx ! interaction._i = Some (Vint (Int.repr (Z.of_nat k)))) by (cl_ptree_lookup; exact Hk);
      assert (Ht14 : lx ! interaction._interactType = Some (Vint (Int.repr mask))) by (cl_ptree_lookup; reflexivity);
      inv Hif; destruct b end.
    - match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Scall (Some interaction._t'2) _ _) _) _) _ _ _ _ |- _ =>
        split_seq H lo mo Hget_st Hr3 end.
      split_seq Hget_st lt2 mt2 Hcall_mg Hset_obj.
      inv Hcall_mg.
      match goal with Hcf : classify_fun _ = _ |- _ => cbn [typeof classify_fun] in Hcf; inv Hcf end.
      match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hev end.
      match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hlv; [rewrite PTree.gempty in *; discriminate |] end.
      match goal with Hg : Genv.find_symbol _ interaction._mario_get_collided_object = Some _ |- _ => rewrite Smg in Hg; inv Hg end.
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; [cbn [typeof access_mode] in *; discriminate | | cbn [typeof access_mode] in *; discriminate] end.
      rewrite Fmg in *; match goal with E : Some _ = Some _ |- _ => inv E end.
      match goal with Hfc : eval_funcall _ _ _ (Internal interaction.f_mario_get_collided_object) _ _ _ _ |- _ =>
        pose proof (mario_get_collided_object_no_mem_write _ _ _ _ _ _ Hfc) as -> end.
      inv Hset_obj.
      split_seq Hr3 lc mc Hcol_st Hr4.
      split_seq Hcol_st l17 m17 Hs17 Hass_col.
      inv Hs17;
      lazymatch goal with H2 : exec_stmt _ _ _ ?lx _ (Sassign _ _) _ _ _ _ |- _ =>
        assert (Hm17 : lx ! interaction._m = Some (Vptr bm Ptrofs.zero)) by (cbn [set_opttemp]; repeat (rewrite PTree.gso by cl_ident_neq); exact Hl0);
        pose proof (mpi_store_ms_stmt_preserves lp bm b_tbl interaction._collidedObjInteractTypes 164 tuint _ _ _ _ _ _ _
                      (or_intror (or_intror eq_refl)) ltac:(change (sizeof (globalenv lp) tuint) with 4; lia) Hbt Hfo_col Hm17 H2 Hp0 Hi0) as [Hp1 Hi1];
        inv H2 end.
      split_seq Hr4 l15 m15 Hs15 Hif_st.
      inv Hs15.
      lazymatch goal with Hif : exec_stmt _ _ _ ?lx ?mx (Sifthenelse _ _ Sskip) _ _ _ _ |- _ =>
        assert (Hobj_ptr : exists bo oo, lx ! interaction._object = Some (Vptr bo oo)) end.
      { match goal with Hev : eval_expr _ _ _ _ (Ederef (Ebinop Oadd _ _ _) _) _ |- _ => inv Hev end.
        match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv end.
        match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ Hb) as (u1 & u2 & Hu1 & Hu2 & Hop) end.
        match goal with Hf1 : eval_expr _ _ _ _ (Efield (Efield _ _ _) _ _) _ |- _ => inv Hf1 end.
        match goal with Hl1 : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl1; [cbn [typeof] in *; discriminate |] end.
        match goal with Hf2 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv Hf2 end.
        match goal with Hl2 : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl2; [| cbn [typeof] in *; discriminate] end.
        match goal with Heo : eval_expr _ _ _ _ (Ederef (Etempvar interaction._object _) _) _ |- _ => inv Heo end.
        match goal with Hlo : eval_lvalue _ _ _ _ (Ederef (Etempvar interaction._object _) _) _ _ _ |- _ => inv Hlo end.
        match goal with Ht : eval_expr _ _ _ _ (Etempvar interaction._object _) _ |- _ => apply cl_eval_temp_inv in Ht end.
        eexists _, _; rewrite PTree.gso by cl_ident_neq; eassumption. }
      destruct Hobj_ptr as (b_obj & o_obj & Hobj).
      lazymatch goal with Hif : exec_stmt _ _ _ ?lx ?mx (Sifthenelse _ _ Sskip) _ _ _ _ |- _ =>
        assert (Hmc_i : lx ! interaction._i = Some (Vint (Int.repr (Z.of_nat k)))) by (cbn [set_opttemp]; repeat (rewrite PTree.gso by cl_ident_neq); exact Hk);
        assert (Hmc_m : lx ! interaction._m = Some (Vptr bm Ptrofs.zero)) by (cbn [set_opttemp]; repeat (rewrite PTree.gso by cl_ident_neq); exact Hl0);
        assert (Hmc_t : lx ! interaction._interactType = Some (Vint (Int.repr mask))) by (cbn [set_opttemp]; repeat (rewrite PTree.gso by cl_ident_neq); apply PTree.gss);
        inv Hif; destruct b end.
      + fold s_mpi_handler_ty in *; fold s_mpi_ind_call in *.
        lazymatch goal with Hsq : exec_stmt _ _ _ ?lx ?mx (Ssequence s_mpi_ind_call _) _ _ _ _ |- _ =>
          inv Hsq end.
        * lazymatch goal with Hic : exec_stmt _ _ _ ?lx ?mx s_mpi_ind_call _ ?ly _ Out_normal |- _ =>
            destruct (op_full70_mpi_indirect_call_step lp mx b_tbl bm b_obj o_obj lx k mask fid _ _ _ Out_normal
                        H70 Stbl Hi1 Hlt Hnth Hmc_i Hmc_m Hmc_t Hobj Hic)
              as (_ & b_fn & fn & vr & Hin & Hsfn & Hffn & Hw & Ha & Hl & Hic_f & Hb_f & Hfc);
            destruct (H29 _ _ _ _ _ _ _ _ _ _ Hin Hsfn Hffn Hw Ha Hl Hic_f Hb_f Hfc Hp1 Hi1) as [Hp2 Hi2];
            assert (Hly : ly ! interaction._m = Some (Vptr bm Ptrofs.zero) /\
                          ly ! interaction._i = Some (Vint (Int.repr (Z.of_nat k))))
              by (unfold s_mpi_ind_call in Hic; split_seq Hic lt16 mt16 Hs16 Hc3;
                  inv Hs16; inv Hc3;
                  split; cbn [set_opttemp]; repeat (rewrite PTree.gso by cl_ident_neq); [exact Hl0 | exact Hk]);
            destruct Hly as [Hly_m Hly_i] end.
          match goal with Hbr : exec_stmt _ _ _ _ _ (Sifthenelse _ Sbreak Sskip) _ _ _ _ |- _ =>
            inv Hbr; destruct b; match goal with H : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => inv H end end;
            [exact (conj (or_intror eq_refl) (conj Hly_m (conj Hp2 Hi2)))
            |exact (conj (or_introl (conj eq_refl (ex_intro _ k (conj Hlt Hly_i)))) (conj Hly_m (conj Hp2 Hi2)))].
        * exfalso; lazymatch goal with Hic : exec_stmt _ _ _ ?lx ?mx s_mpi_ind_call _ _ _ ?oo0, Hneq : ?oo0 <> Out_normal |- _ =>
            exact (Hneq (proj1 (op_full70_mpi_indirect_call_step lp mx b_tbl bm b_obj o_obj lx k mask fid _ _ _ oo0 H70 Stbl Hi1 Hlt Hnth Hmc_i Hmc_m Hmc_t Hobj Hic))) end.
      + match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
        exact (conj (or_introl (conj eq_refl (ex_intro _ k (conj Hlt Hmc_i)))) (conj Hmc_m (conj Hp1 Hi1))).
    - match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
      exact (conj (or_introl (conj eq_refl (ex_intro _ k (conj Hlt Hi14)))) (conj Hm14 (conj Hp0 Hi0))). }
  assert (Hlp_gen : forall ee l0 m0 s0 t0 l1 m1 o0,
    exec_stmt function_entry2 (globalenv lp) ee l0 m0 s0 t0 l1 m1 o0 ->
    ee = empty_env -> s0 = s_mpi_loop_stmt ->
    l0 ! interaction._m = Some (Vptr bm Ptrofs.zero) ->
    (exists k : nat, (k <= 31)%nat /\ l0 ! interaction._i = Some (Vint (Int.repr (Z.of_nat k)))) ->
    sInteractionHandlers_intact_70 lp m0 b_tbl -> ms_action_in_R_ext bm Ptrofs.zero m0 ->
    o0 = Out_normal /\ l1 ! interaction._m = Some (Vptr bm Ptrofs.zero) /\
    ms_action_in_R_ext bm Ptrofs.zero m1 /\ sInteractionHandlers_intact_70 lp m1 b_tbl).
  { intros ee l0 m0 s0 t0 l1 m1 o0 Hex; induction Hex; intros Hee Hsl Hm0 Hi0 Hint0 Hp0;
      try discriminate Hsl; inv Hsl; subst.
    - (* exec_Sloop_stop1 *)
      destruct (Hbody _ _ _ _ _ _ Hm0 Hi0 Hint0 Hp0 Hex) as ([[-> _] | ->] & Hm1 & Hp1 & Hi1);
        match goal with H : out_break_or_return _ _ |- _ => inv H end;
        exact (conj eq_refl (conj Hm1 (conj Hp1 Hi1))).
    - (* exec_Sloop_stop2 *)
      destruct (Hbody _ _ _ _ _ _ Hm0 Hi0 Hint0 Hp0 Hex1) as ([[-> _] | ->] & Hm1 & Hp1 & Hi1);
        [exfalso; inv Hex2; match goal with H : out_break_or_return _ _ |- _ => inv H end
        |exfalso; match goal with H : out_normal_or_continue _ |- _ => inv H end].
    - (* exec_Sloop_loop *)
      destruct (Hbody _ _ _ _ _ _ Hm0 Hi0 Hint0 Hp0 Hex1) as ([[-> [k1 [Hk1lt Hk1]]] | ->] & Hm1 & Hp1 & Hi1).
      + inv Hex2.
        lazymatch goal with Hev : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
          destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ Hev) as (u1 & u2 & Hv1 & Hv2 & Hop);
          apply cl_eval_temp_inv in Hv1; rewrite Hk1 in Hv1; inv Hv1;
          inv Hv2; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end];
          cbn [typeof sem_binary_operation sem_add classify_add] in Hop; inv Hop end.
        assert (Hsk1_le : (S k1 <= 31)%nat) by lia.
        assert (Hsk1_i : (PTree.set interaction._i (Vint (Int.add (Int.repr (Z.of_nat k1)) (Int.repr 1))) le1) ! interaction._i = Some (Vint (Int.repr (Z.of_nat (S k1))))).
        { rewrite PTree.gss; f_equal; f_equal; unfold Int.add; rewrite (Int.unsigned_repr (Z.of_nat k1)), (Int.unsigned_repr 1) by (change Int.max_unsigned with 4294967295; lia); f_equal; lia. }
        exact (IHHex3 eq_refl eq_refl ltac:(rewrite PTree.gso by cl_ident_neq; exact Hm1) (ex_intro _ (S k1) (conj Hsk1_le Hsk1_i)) Hi1 Hp1).
      + exfalso; match goal with H : out_normal_or_continue _ |- _ => inv H end. }
  exact (Hlp_gen _ _ _ _ _ _ _ _ Hx eq_refl eq_refl Hm Hi Hint Hpre).
Qed.

(* 4. Top-Level `eval_funcall` Theorem for `f_mario_process_interactions` *)
Theorem op_full70_mario_process_interactions_preserves_R_ext :
  forall lp bm b_tbl b_sdit b_sinv b_ddt b_jt m t m' vres,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) interaction._sInteractionHandlers = Some b_tbl ->
    Genv.find_symbol (globalenv lp) interaction._sDelayInvincTimer = Some b_sdit ->
    Genv.find_symbol (globalenv lp) interaction._sInvulnerable = Some b_sinv ->
    Genv.find_symbol (globalenv lp) interaction._sDisplayingDoorText = Some b_ddt ->
    Genv.find_symbol (globalenv lp) interaction._sJustTeleported = Some b_jt ->
    bm <> b_tbl -> b_sdit <> bm -> b_sdit <> b_tbl -> b_sinv <> bm -> b_sinv <> b_tbl ->
    b_ddt <> bm -> b_jt <> bm -> b_ddt <> b_tbl -> b_jt <> b_tbl ->
    mpi_29_handlers_contract lp bm b_tbl ->
    (forall m0 t0 m1 vr0, eval_funcall function_entry2 (globalenv lp) m0
       (Internal interaction.f_check_kick_or_punch_wall) [Vptr bm Ptrofs.zero] t0 m1 vr0 ->
       ms_action_in_R_ext bm Ptrofs.zero m0 -> sInteractionHandlers_intact_70 lp m0 b_tbl ->
       ms_action_in_R_ext bm Ptrofs.zero m1 /\ sInteractionHandlers_intact_70 lp m1 b_tbl) ->
    sInteractionHandlers_intact_70 lp m b_tbl ->
    ms_action_in_R_ext bm Ptrofs.zero m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal interaction.f_mario_process_interactions)
      [Vptr bm Ptrofs.zero] t m' vres ->
    ms_action_in_R_ext bm Ptrofs.zero m' /\ sInteractionHandlers_intact_70 lp m' b_tbl.
Proof.
  intros lp bm b_tbl b_sdit b_sinv b_ddt b_jt m t m' vres H70 Stbl Ssdit Ssinv Sddt Sjt
    Hbt Hsdm Hsdt Hsvm Hsvt Hdb Hjb Hdt Hjt H29 Hkick Hint Hpre Hfc.
  inv Hfc; match goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf end.
  cbn [interaction.f_mario_process_interactions fn_vars blocks_of_env fn_params fn_temps bind_parameter_temps create_undef_temps] in *.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf end.
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end.
  cbn [interaction.f_mario_process_interactions fn_body] in *.
  assert (Hm0 : _ ! interaction._m = Some (Vptr bm Ptrofs.zero)) by (cl_ptree_lookup; reflexivity).
  lazymatch goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sassign (Evar interaction._sDelayInvincTimer _) _) _) _ _ _ _ |- _ =>
    split_seq H lm1 mm1 Hs1 Hr1 end.
  assert (Hm1 : lm1 ! interaction._m = Some (Vptr bm Ptrofs.zero)) by (inv Hs1; exact Hm0).
  pose proof (mpi_assign_global_stmt_preserves lp _ _ bm b_tbl tuchar _ _ _ _ _ _ _ Ssdit Hsdm Hsdt Hs1 Hpre Hint) as [Hp1 Hi1].
  split_seq Hr1 lm2 mm2 Hs2 Hr2.
  split_seq Hs2 l2a m2a Hs2a Hass_inv.
  split_seq Hs2a l2b m2b Hs2b Hif_inv.
  inv Hs2b.
  assert (Hl2a : l2a ! interaction._m = Some (Vptr bm Ptrofs.zero) /\ m2a = m2b).
  { inv Hif_inv; destruct b.
    - match goal with H : exec_stmt _ _ _ _ _ (Sset interaction._t'1 _) _ _ _ _ |- _ => inv H end; split; [cl_ptree_lookup; exact Hm1 | reflexivity].
    - match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'21 _) _) _ _ _ _ |- _ => split_seq H lc mc Hc1 Hc2 end; inv Hc1; inv Hc2; split; [cl_ptree_lookup; exact Hm1 | reflexivity]. }
  destruct Hl2a as [Hm2a ->].
  pose proof (mpi_assign_global_stmt_preserves lp _ _ bm b_tbl tshort _ _ _ _ _ _ _ Ssinv Hsvm Hsvt Hass_inv Hp1 Hi1) as [Hp2 Hi2].
  assert (Hm2 : lm2 ! interaction._m = Some (Vptr bm Ptrofs.zero)) by (inv Hass_inv; exact Hm2a).
  inv Hr2.
  - (* S3 exited Out_normal *)
    match goal with Hs3 : exec_stmt _ _ _ _ _ (Ssequence _ (Sifthenelse _ _ Sskip)) _ _ _ Out_normal |- _ =>
      split_seq Hs3 l3a m3a Hs3a Hif_loop end.
    split_seq Hs3a l3b m3b Hs3b Hif_g.
    inv Hs3b.
    assert (Hm3a : l3a ! interaction._m = Some (Vptr bm Ptrofs.zero) /\ m3a = m3b).
    { inv Hif_g; destruct b.
      - match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'19 _) _) _ _ _ _ |- _ => split_seq H lc mc Hc1 Hc2 end; inv Hc1; inv Hc2; split; [cl_ptree_lookup; exact Hm2 | reflexivity].
      - match goal with H : exec_stmt _ _ _ _ _ (Sset interaction._t'4 _) _ _ _ _ |- _ => inv H end; split; [cl_ptree_lookup; exact Hm2 | reflexivity]. }
    destruct Hm3a as [Hm3a ->].
    fold s_mpi_epilogue in *.
    inv Hif_loop; destruct b.
    + match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._i _) _) _ _ _ _ |- _ => split_seq H li0 mi0 Hset0 Hlp end.
      inv Hset0.
      match goal with Hev : eval_expr _ _ _ _ (Econst_int (Int.repr 0) tint) _ |- _ => inv Hev; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end] end.
      eapply op_full70_mpi_loop_preserves_R_ext in Hlp;
        [destruct Hlp as (_ & Hml & Hpl & Hil) | exact H70 | exact Stbl | exact Hbt | exact H29
        | rewrite PTree.gso by cl_ident_neq; exact Hm3a
        | exists 0%nat; split; [lia | apply PTree.gss] | exact Hi2 | exact Hp2].
      lazymatch goal with Hepi : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Ssequence (Sset interaction._t'12 _) _) _) _) _ _ _ _ |- _ =>
        exact (op_full70_mpi_epilogue_preserves_R_ext lp bm b_tbl b_ddt b_jt _ _ _ _ _ _
                 H70 Sddt Sjt Hdb Hjb Hdt Hjt Hbt Hkick Hml Hil Hpl Hepi) end.
    + match goal with H : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv H end.
      lazymatch goal with Hepi : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Ssequence (Sset interaction._t'12 _) _) _) _) _ _ _ _ |- _ =>
        exact (op_full70_mpi_epilogue_preserves_R_ext lp bm b_tbl b_ddt b_jt _ _ _ _ _ _
                 H70 Sddt Sjt Hdb Hjb Hdt Hjt Hbt Hkick Hm3a Hi2 Hp2 Hepi) end.
  - (* S3 cannot exit abnormally *)
    exfalso.
    match goal with Hn : exec_stmt _ _ _ _ _ (Ssequence _ (Sifthenelse _ _ Sskip)) _ _ _ ?oo |- _ =>
      split_seq Hn l3a m3a Hs3a Hif_loop end.
    split_seq Hs3a l3b m3b Hs3b Hif_g; inv Hs3b.
    assert (Hm3a : l3a ! interaction._m = Some (Vptr bm Ptrofs.zero) /\ m3a = m3b).
    { inv Hif_g; destruct b.
      - match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'19 _) _) _ _ _ _ |- _ => split_seq H lc mc Hc1 Hc2 end; inv Hc1; inv Hc2; split; [cl_ptree_lookup; exact Hm2 | reflexivity].
      - match goal with H : exec_stmt _ _ _ _ _ (Sset interaction._t'4 _) _ _ _ _ |- _ => inv H end; split; [cl_ptree_lookup; exact Hm2 | reflexivity]. }
    destruct Hm3a as [Hm3a ->].
    inv Hif_loop; destruct b.
    + match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._i _) _) _ _ _ _ |- _ =>
        split_seq H2 li0 mi0 Hset0 Hlp end.
      inv Hset0.
      match goal with Hev : eval_expr _ _ _ _ (Econst_int (Int.repr 0) tint) _ |- _ => inv Hev; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end] end.
      eapply op_full70_mpi_loop_preserves_R_ext in Hlp;
        [destruct Hlp as [Hlo _]; congruence | exact H70 | exact Stbl | exact Hbt | exact H29
        | rewrite PTree.gso by cl_ident_neq; exact Hm3a
        | exists 0%nat; split; [lia | apply PTree.gss] | exact Hi2 | exact Hp2].
    + match goal with H2 : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv H2; contradiction end.
Qed.

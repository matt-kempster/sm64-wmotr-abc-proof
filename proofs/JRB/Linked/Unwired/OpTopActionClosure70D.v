(* OpTopActionClosure70D.v -- Stub #5D: `f_mario_get_collided_object` read-only
   proof + `f_mario_process_interactions` epilogue + `interactType` table lookup
   directly on `jrb_linked_full_70 lp`. 0 Admitted, 0 custom axioms, <= 250L. *)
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
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpClight0xAActionSafety OpClight0xACheckStmtSound OpClight0xAEvalExprSound OpClight0xATraceElim OpClight0xASetterDischarge OpClight0xAExecMarioClose OpActPickingUpClosure OpClightInteractActionSafety OpTopActionClosureRawA OpTopActionClosureRawB OpTopActionRegionFull70A OpTopActionClosure70A OpTopActionClosure70B OpTopActionClosure70C.

Local Open Scope Z_scope.
Local Opaque jrb_linked_full_70 mario.prog interaction.prog prog_comp_env.

(* 1. `f_mario_get_collided_object` is Syntactically Read-Only -> `m' = m` *)
Fixpoint stmt_read_only (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ | Sbreak | Scontinue | Sreturn _ => true
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => stmt_read_only a && stmt_read_only b
  | _ => false end.

Lemma exec_stmt_read_only_mem_eq : forall ge e s la ma ta lb mb ob,
  stmt_read_only s = true -> exec_stmt function_entry2 ge e la ma s ta lb mb ob -> mb = ma.
Proof.
  intros ge e s la ma ta lb mb ob Hro Hex; revert Hro; induction Hex; intro Hro;
    try discriminate Hro; try reflexivity; cbn [stmt_read_only andb] in Hro;
    try (apply andb_true_iff in Hro as [Ha Hb]).
  - exact (eq_trans (IHHex2 Hb) (IHHex1 Ha)).
  - exact (IHHex Ha).
  - destruct b; [exact (IHHex Ha) | exact (IHHex Hb)].
  - exact (IHHex Ha).
  - exact (eq_trans (IHHex2 Hb) (IHHex1 Ha)).
  - exact (eq_trans (IHHex3 (proj2 (andb_true_iff _ _) (conj Ha Hb))) (eq_trans (IHHex2 Hb) (IHHex1 Ha))).
Qed.

Theorem mario_get_collided_object_no_mem_write : forall (ge : genv) m argv t m' vres,
  eval_funcall function_entry2 ge m (Internal interaction.f_mario_get_collided_object) argv t m' vres ->
  m' = m.
Proof.
  intros ge m argv t m' vres Hfc; inv Hfc.
  match goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf end.
  cbn [interaction.f_mario_get_collided_object fn_vars blocks_of_env] in *.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf end.
  exact (exec_stmt_read_only_mem_eq _ _ _ _ _ _ _ _ _ ltac:(vm_cast_no_check (eq_refl true)) ltac:(eassumption)).
Qed.

(* 2. Epilogue of `f_mario_process_interactions` *)
Definition s_mpi_epilogue : statement :=
  match fn_body interaction.f_mario_process_interactions with
  | Ssequence _ (Ssequence _ (Ssequence _ x)) => x | _ => Sskip end.

Local Ltac split_seq H la ma H1 H2 :=
  let t1 := fresh "t" in let t2 := fresh "t" in
  eapply exec_stmt_seq_normal in H; [destruct H as [t1 [t2 [la [ma [H1 H2]]]]] | reflexivity].

Theorem op_full70_mpi_epilogue_preserves_R_ext : forall lp bm b_tbl b_ddt b_jt le m t le' m' out,
  jrb_linked_full_70 lp ->
  Genv.find_symbol (globalenv lp) interaction._sDisplayingDoorText = Some b_ddt ->
  Genv.find_symbol (globalenv lp) interaction._sJustTeleported = Some b_jt ->
  b_ddt <> bm -> b_jt <> bm -> b_ddt <> b_tbl -> b_jt <> b_tbl -> bm <> b_tbl ->
  (forall m0 t0 m1 vr0, eval_funcall function_entry2 (globalenv lp) m0
     (Internal interaction.f_check_kick_or_punch_wall) [Vptr bm Ptrofs.zero] t0 m1 vr0 ->
     ms_action_in_R_ext bm Ptrofs.zero m0 -> sInteractionHandlers_intact_70 lp m0 b_tbl ->
     ms_action_in_R_ext bm Ptrofs.zero m1 /\ sInteractionHandlers_intact_70 lp m1 b_tbl) ->
  le ! interaction._m = Some (Vptr bm Ptrofs.zero) ->
  sInteractionHandlers_intact_70 lp m b_tbl ->
  ms_action_in_R_ext bm Ptrofs.zero m ->
  exec_stmt function_entry2 (globalenv lp) empty_env le m s_mpi_epilogue t le' m' out ->
  ms_action_in_R_ext bm Ptrofs.zero m' /\ sInteractionHandlers_intact_70 lp m' b_tbl.
Proof.
  intros lp bm b_tbl b_ddt b_jt le m t le' m' out H70 Sddt Sjt Hdb Hjb Hdt Hjt Hbt Hkick Hm Hint Hpre Hx.
  destruct (jrb_70_mpi_mario_offsets lp H70) as (Hfo_fl & _ & Hfo_it & _ & _).
  destruct (jrb_70_check_kick_or_punch_wall_clean lp H70) as ([bk [Hsk Hfk]] & _).
  unfold s_mpi_epilogue in Hx; cbn [fn_body interaction.f_mario_process_interactions] in Hx.
  split_seq Hx l1 m1 Hs_inv Hr1.
  split_seq Hs_inv la ma Ha1 Ha2.
  split_seq Ha1 lb mb Hb1 Hb2.
  inv Hb1.
  assert (Hla : la ! interaction._m = Some (Vptr bm Ptrofs.zero) /\ ma = mb).
  { inv Hb2; destruct b.
    - match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'13 _) _) _ _ _ _ |- _ => split_seq H lc mc Hc1 Hc2 end.
      inv Hc1; inv Hc2; split; [cl_ptree_lookup; exact Hm | reflexivity].
    - match goal with H : exec_stmt _ _ _ _ _ (Sset interaction._t'5 _) _ _ _ _ |- _ => inv H end;
        split; [cl_ptree_lookup; exact Hm | reflexivity]. }
  destruct Hla as [Hm_la ->].
  assert (H1 : l1 ! interaction._m = Some (Vptr bm Ptrofs.zero) /\
               ms_action_in_R_ext bm Ptrofs.zero m1 /\ sInteractionHandlers_intact_70 lp m1 b_tbl).
  { inv Ha2; destruct b.
    - match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'11 _) _) _ _ _ _ |- _ => split_seq H lc mc Hc1 Hc2 end.
      inv Hc1.
      lazymatch goal with H2 : exec_stmt _ _ _ ?lx _ (Sassign _ _) _ _ _ _ |- _ =>
        assert (Hm_lc : lx ! interaction._m = Some (Vptr bm Ptrofs.zero)) by (cl_ptree_lookup; exact Hm_la);
        pose proof (mpi_store_ms_stmt_preserves lp bm b_tbl interaction._invincTimer 38 tshort _ _ _ _ _ _ _
                      (or_intror (or_introl eq_refl)) ltac:(change (sizeof (globalenv lp) tshort) with 2; lia) Hbt Hfo_it Hm_lc H2 Hpre Hint) as Hp1;
        inv H2; exact (conj Hm_lc Hp1) end.
    - match goal with H : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv H end; exact (conj Hm_la (conj Hpre Hint)). }
  destruct H1 as [Hm1 [Hp1 Hi1]].
  split_seq Hr1 l2 m2 Hc Hr2.
  inv Hc; match goal with Hcf : classify_fun _ = _ |- _ => cbn [typeof classify_fun] in Hcf; inv Hcf end.
  match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hev end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hlv; [rewrite PTree.gempty in *; discriminate |] end.
  match goal with Hg : Genv.find_symbol _ interaction._check_kick_or_punch_wall = Some _ |- _ => rewrite Hsk in Hg; inv Hg end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; [cbn [typeof access_mode] in *; discriminate | | cbn [typeof access_mode] in *; discriminate] end.
  rewrite Hfk in *; match goal with E : Some _ = Some _ |- _ => inv E end.
  match goal with Hal : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hal end.
  match goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end.
  match goal with Hev : eval_expr _ _ _ _ (Etempvar interaction._m _) _ |- _ => apply cl_eval_temp_inv in Hev; rewrite Hm1 in Hev; inv Hev end.
  match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast in Hsc; cbn [typeof Archi.ptr64] in Hsc; inv Hsc end.
  match goal with Hfc : eval_funcall _ _ _ (Internal interaction.f_check_kick_or_punch_wall) _ _ _ _ |- _ =>
    destruct (Hkick _ _ _ _ Hfc Hp1 Hi1) as [Hp2 Hi2] end.
  split_seq Hr2 l3 m3 Hf_st Hr3.
  split_seq Hf_st l3a m3a Hs10 Hass_fl.
  inv Hs10;
  match goal with H2 : exec_stmt _ _ _ ?lx _ (Sassign _ _) _ _ _ _ |- _ =>
    assert (Hm3a : lx ! interaction._m = Some (Vptr bm Ptrofs.zero)) by (cl_ptree_lookup; exact Hm1);
    pose proof (mpi_store_ms_stmt_preserves lp bm b_tbl interaction._flags 4 tuint _ _ _ _ _ _ _
                  (or_introl eq_refl) ltac:(change (sizeof (globalenv lp) tuint) with 4; lia) Hbt Hfo_fl Hm3a H2 Hp2 Hi2) as [Hp3 Hi3] end.
  split_seq Hr3 l4 m4 Hddt_st Hjt_st.
  split_seq Hddt_st l4a m4a Hs8 Hddt_b.
  split_seq Hddt_b l4b m4b Hs9 Hddt_if.
  inv Hs8; inv Hs9.
  assert (H4 : ms_action_in_R_ext bm Ptrofs.zero m4 /\ sInteractionHandlers_intact_70 lp m4 b_tbl).
  { inv Hddt_if; destruct b;
      [exact (mpi_assign_global_stmt_preserves lp _ _ bm b_tbl tuchar _ _ _ _ _ _ _ Sddt Hdb Hdt ltac:(eassumption) Hp3 Hi3)
      |match goal with H : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv H end; exact (conj Hp3 Hi3)]. }
  destruct H4 as [Hp4 Hi4].
  split_seq Hjt_st l5a m5a Hs6 Hjt_b.
  split_seq Hjt_b l5b m5b Hs7 Hjt_if.
  inv Hs6; inv Hs7; inv Hjt_if; destruct b;
    [exact (mpi_assign_global_stmt_preserves lp _ _ bm b_tbl tuchar _ _ _ _ _ _ _ Sjt Hjb Hjt ltac:(eassumption) Hp4 Hi4)
    |match goal with H : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv H end; exact (conj Hp4 Hi4)].
Qed.

(* 3. Handler Contract & `interactType` Table Lookup *)
Definition mpi_29_handlers_contract (lp : program) (bm b_tbl : block) : Prop :=
  forall mask fid bf fn bo oo m0 t0 m1 vr0,
    In (mask, fid) extract_interact_entries ->
    Genv.find_symbol (globalenv lp) fid = Some bf ->
    Genv.find_funct_ptr (globalenv lp) bf = Some (Internal fn) ->
    stmt_action_writes_all_R (fn_body fn) = true ->
    stmt_assigns_ms_action (fn_body fn) = false ->
    stmt_has_loop (fn_body fn) = false ->
    stmt_has_ind_call (fn_body fn) = false ->
    stmt_has_builtin (fn_body fn) = false ->
    eval_funcall function_entry2 (globalenv lp) m0 (Internal fn)
      [Vptr bm Ptrofs.zero; Vint (Int.repr mask); Vptr bo oo] t0 m1 vr0 ->
    ms_action_in_R_ext bm Ptrofs.zero m0 ->
    sInteractionHandlers_intact_70 lp m0 b_tbl ->
    ms_action_in_R_ext bm Ptrofs.zero m1 /\ sInteractionHandlers_intact_70 lp m1 b_tbl.

Lemma mpi_lookup_interactType_eq : forall lp m b_tbl le (k : nat) mask fid,
  jrb_linked_full_70 lp ->
  Genv.find_symbol (globalenv lp) interaction._sInteractionHandlers = Some b_tbl ->
  sInteractionHandlers_intact_70 lp m b_tbl ->
  (k < 31)%nat -> nth_error extract_interact_entries k = Some (mask, fid) ->
  le ! interaction._i = Some (Vint (Int.repr (Z.of_nat k))) ->
  forall v, eval_expr (globalenv lp) empty_env le m
    (Efield (Ederef (Ebinop Oadd (Evar interaction._sInteractionHandlers (tarray (Tstruct interaction._InteractionHandler noattr) 31))
                                 (Etempvar interaction._i tint) (tptr (Tstruct interaction._InteractionHandler noattr)))
                    (Tstruct interaction._InteractionHandler noattr)) interaction._interactType tuint) v ->
  v = Vint (Int.repr mask).
Proof.
  intros lp m b_tbl le k mask fid H70 Stbl Hint Hlt Hnth Hi v Hev.
  destruct (Hint k mask fid Hnth) as (Lmask & _).
  destruct (jrb_70_interaction_handler_sizeof lp H70) as (Hsz & Hfo0 & _); destruct (ptrofs_mul8_k k Hlt) as [Hidx _].
  unfold field_offset_of in Hfo0; generalize Hfo0; set (ce := genv_cenv (globalenv lp)); destruct (ce ! interaction._InteractionHandler) as [co|] eqn:Eco; intro E0; [| discriminate E0].
  destruct (field_offset ce interaction._interactType (co_members co)) as [[z0 [|]]|] eqn:Ef0; try discriminate E0; inv E0.
  inv Hev; match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hlv; [| cbn [typeof] in *; discriminate] end.
  match goal with Hc : _ ! _ = Some ?c |- _ => rewrite Eco in Hc; inv Hc end; match goal with Hf : field_offset _ _ _ = OK _ |- _ => rewrite Ef0 in Hf; inv Hf end.
  match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1 end.
  match goal with Hd : deref_loc (typeof (Ederef _ _)) _ _ _ _ _ |- _ => inv Hd; [cbn [typeof access_mode] in *; discriminate | cbn [typeof access_mode] in *; discriminate | | match goal with Hlb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hlb end] end.
  match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ Hb) as (v1 & v2 & Hv1 & Hv2 & Hop) end.
  match goal with Hv : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hv end.
  match goal with Hgv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hgv; [rewrite PTree.gempty in *; discriminate |] end.
  match goal with Hs : Genv.find_symbol _ interaction._sInteractionHandlers = Some _ |- _ => rewrite Stbl in Hs; inv Hs end.
  match goal with Hd : deref_loc (typeof (Evar _ _)) _ _ _ _ _ |- _ => inv Hd; [cbn [typeof tarray access_mode] in *; discriminate | | cbn [typeof tarray access_mode] in *; discriminate] end.
  match goal with Ht0 : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht0; rewrite Hi in Ht0; inv Ht0 end.
  cbn [typeof] in Hop; unfold sem_binary_operation, sem_add, classify_add, tarray, tint, typeconv in Hop; cbn [Archi.ptr64] in Hop; unfold sem_add_ptr_int in Hop; cbn [Archi.ptr64] in Hop; inv Hop.
  cbn [typeof access_mode] in H0; inv H0; [| discriminate | discriminate | match goal with Hlb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hlb end].
  cbn [typeof] in H5; inv H5; rewrite H9, H10 in Hfo0; inv Hfo0;
  cbn [access_mode] in H1; inv H1; cbn [Mem.loadv] in H2;
  change (match (prog_comp_env lp) ! interaction._InteractionHandler with Some co => co_sizeof co | None => 0 end)
    with (sizeof (globalenv lp) (Tstruct interaction._InteractionHandler noattr)) in H2;
  rewrite Hsz, Ptrofs.add_zero, Ptrofs.add_zero_l, Hidx in H2; rewrite Lmask in H2; inv H2; reflexivity.
  cbn [typeof] in H5; inv H5; rewrite H9, H10 in Hfo0; discriminate.
Qed.

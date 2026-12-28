(* OpTopActionClosure70C.v -- Stub #5C: 70-TU ClightBigstep stepping of
   `mario_process_interactions` indirect dispatch + disjoint-store helpers. *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking Errors.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require mario interaction object_list_processor.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpClight0xAActionSafety OpClight0xACheckStmtSound OpClight0xAEvalExprSound OpClight0xATraceElim OpClight0xASetterDischarge OpClight0xAExecMarioClose OpActPickingUpClosure OpClightInteractActionSafety OpTopActionClosureRawA OpTopActionClosureRawB OpTopActionRegionFull70A OpTopActionClosure70A OpTopActionClosure70B.

Local Open Scope Z_scope.
Local Opaque jrb_linked_full_70 mario.prog interaction.prog prog_comp_env.

(* 1. 70-TU Offsets, Symbol Distinctness & `check_kick_or_punch_wall` Audit *)
Theorem jrb_70_mpi_mario_offsets : forall lp, jrb_linked_full_70 lp ->
  let ce := genv_cenv (globalenv lp) in
  field_offset_of ce interaction._MarioState interaction._flags = Some 4 /\
  field_offset_of ce interaction._MarioState interaction._action = Some 12 /\
  field_offset_of ce interaction._MarioState interaction._invincTimer = Some 38 /\
  field_offset_of ce interaction._MarioState interaction._marioObj = Some 136 /\
  field_offset_of ce interaction._MarioState interaction._collidedObjInteractTypes = Some 164.
Proof.
  intros lp H70; pose proof (jrb_70_LO_interaction lp H70) as LO.
  assert (Hce : forall s f ofs, check_field_ce (prog_comp_env interaction.prog) s f ofs None = true ->
            field_offset_of (genv_cenv (globalenv lp)) s f = Some ofs).
  { intros s f ofs Hchk; destruct (check_field_ce_decode (prog_comp_env interaction.prog) s f ofs None Hchk) as (co & Hco & Hcomp & Hfo).
    unfold field_offset_of; rewrite (linkorder_genv_cenv_extends lp interaction.prog s co LO Hco).
    rewrite (linkorder_field_offset_agree_ge lp interaction.prog f (co_members co) LO Hcomp); rewrite Hfo; reflexivity. }
  repeat split; apply Hce; vm_cast_no_check (eq_refl true).
Qed.

Theorem jrb_70_check_kick_or_punch_wall_clean : forall lp, jrb_linked_full_70 lp ->
  resolves_lp lp interaction._check_kick_or_punch_wall (Internal interaction.f_check_kick_or_punch_wall) /\
  stmt_action_writes_all_R (fn_body interaction.f_check_kick_or_punch_wall) = true /\
  stmt_has_loop (fn_body interaction.f_check_kick_or_punch_wall) = false /\
  stmt_has_ind_call (fn_body interaction.f_check_kick_or_punch_wall) = false /\
  stmt_has_builtin (fn_body interaction.f_check_kick_or_punch_wall) = false /\
  stmt_calls_ident mario._set_mario_action (fn_body interaction.f_check_kick_or_punch_wall) = false /\
  stmt_calls_ident mario._drop_and_set_mario_action (fn_body interaction.f_check_kick_or_punch_wall) = false.
Proof.
  intros lp H70; split; [eapply linkorder_resolves_funct; [exact (jrb_70_LO_interaction lp H70) | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal interaction.f_check_kick_or_punch_wall))))] | repeat split; vm_cast_no_check (eq_refl _)].
Qed.

(* 2. Disjoint Store Preservation for `bm@12` & `sInteractionHandlers` *)
Lemma mpi_assign_global_preserves : forall (ge : genv) id b_g b_bm b_tbl ty m v m' a,
  Genv.find_symbol ge id = Some b_g ->
  b_g <> b_bm -> b_g <> b_tbl ->
  assign_loc ge ty m b_g Ptrofs.zero Full v m' ->
  (Mem.loadv Mint32 m (Vptr b_bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 12))) = Some a ->
   Mem.loadv Mint32 m' (Vptr b_bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 12))) = Some a) /\
  Mem.unchanged_on (fun b _ => b = b_tbl) m m'.
Proof.
  intros ge id b_g b_bm b_tbl ty m v m' a _ Hbm Htbl Hal; split.
  - intro Hld; eapply assign_loc_disj_preserves_action_loadv; [exact Hal | left; exact Hbm | exact Hld].
  - destruct (assign_loc_unchanged_other_block ge ty m b_g Ptrofs.zero Full v m' Hal) as [Hu _].
    eapply Mem.unchanged_on_implies; [exact Hu | intros b _ -> _; exact (not_eq_sym Htbl)].
Qed.

Lemma mpi_store_ms_field_preserves : forall (ge : genv) bm b_tbl fty ofs v m m' a,
  (ofs = 4 \/ ofs = 38 \/ ofs = 164) ->
  sizeof ge fty <= 4 ->
  bm <> b_tbl ->
  assign_loc ge fty m bm (Ptrofs.repr ofs) Full v m' ->
  (Mem.loadv Mint32 m (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 12))) = Some a ->
   Mem.loadv Mint32 m' (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr 12))) = Some a) /\
  Mem.unchanged_on (fun b _ => b = b_tbl) m m'.
Proof.
  intros ge bm b_tbl fty ofs v m m' a Hofs Hsz Hne Hal; split.
  - intro Hld; eapply assign_loc_disj_preserves_action_loadv; [exact Hal | right; replace (ms_action_addr bm Ptrofs.zero) with 12 by (unfold ms_action_addr; vm_compute; reflexivity); rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); destruct Hofs as [-> | [-> | ->]]; lia | exact Hld].
  - destruct (assign_loc_unchanged_other_block ge fty m bm (Ptrofs.repr ofs) Full v m' Hal) as [Hu _].
    eapply Mem.unchanged_on_implies; [exact Hu | intros b _ -> _; exact (not_eq_sym Hne)].
Qed.

Lemma mpi_store_ms_stmt_preserves : forall lp bm b_tbl fid ofs fty e_v l0 m0 t0 l1 m1 o0,
  (ofs = 4 \/ ofs = 38 \/ ofs = 164) ->
  sizeof (globalenv lp) fty <= 4 ->
  bm <> b_tbl ->
  field_offset_of (genv_cenv (globalenv lp)) interaction._MarioState fid = Some ofs ->
  l0 ! interaction._m = Some (Vptr bm Ptrofs.zero) ->
  exec_stmt function_entry2 (globalenv lp) empty_env l0 m0
    (Sassign (Efield (Ederef (Etempvar interaction._m (tptr (Tstruct interaction._MarioState noattr)))
                             (Tstruct interaction._MarioState noattr)) fid fty) e_v) t0 l1 m1 o0 ->
  ms_action_in_R_ext bm Ptrofs.zero m0 -> sInteractionHandlers_intact_70 lp m0 b_tbl ->
  ms_action_in_R_ext bm Ptrofs.zero m1 /\ sInteractionHandlers_intact_70 lp m1 b_tbl.
Proof.
  intros lp bm b_tbl fid ofs fty e_v l0 m0 t0 l1 m1 o0 Ho Hsz Hbt Hfo Hl0 Hs [a0 [L0 HR0]] Hi0.
  inv_sassign Hs.
  unfold field_offset_of in Hfo; generalize Hfo; set (ce := genv_cenv (globalenv lp)).
  destruct (ce ! interaction._MarioState) as [co|] eqn:Eco; intro Efo; [| discriminate Efo].
  destruct (field_offset ce fid (co_members co)) as [[z [|]]|] eqn:Ef; try discriminate Efo; inv Efo.
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hlv; [| cbn [typeof] in *; discriminate] end.
  match goal with H0 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv H0 end.
  match goal with H0 : typeof (Ederef _ _) = Tstruct _ _ |- _ => cbn [typeof] in H0; inv H0 end.
  match goal with Hc : _ ! interaction._MarioState = Some ?c, Hf : field_offset _ _ (co_members ?c) = OK (_, _) |- _ =>
    change (genv_cenv (globalenv lp)) with ce in Hc, Hf; rewrite Eco in Hc; inv Hc; rewrite Ef in Hf; inv Hf end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; [cbn [typeof access_mode] in *; discriminate | cbn [typeof access_mode] in *; discriminate | | match goal with Hlb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hlb end] end.
  match goal with H0 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv H0 end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite Hl0 in Ht; inv Ht end.
  rewrite Ptrofs.add_zero_l in *.
  lazymatch goal with Hal : assign_loc _ _ _ ?b0 (Ptrofs.repr ?o0) _ _ _ |- _ =>
    cbn [typeof] in Hal;
    pose proof (fun a => mpi_store_ms_field_preserves (globalenv lp) b0 b_tbl fty o0 v m0 m1 a Ho Hsz Hbt Hal) as Hp end.
  split; [exists a0; exact (conj (proj1 (Hp (Vint a0)) L0) HR0) | exact (sInteractionHandlers_intact_unchanged _ _ _ _ (proj2 (Hp Vundef)) Hi0)].
Qed.

Lemma mpi_assign_global_stmt_preserves : forall lp id bg bm b_tbl ty e_v l0 m0 t0 l1 m1 o0,
  Genv.find_symbol (globalenv lp) id = Some bg -> bg <> bm -> bg <> b_tbl ->
  exec_stmt function_entry2 (globalenv lp) empty_env l0 m0 (Sassign (Evar id ty) e_v) t0 l1 m1 o0 ->
  ms_action_in_R_ext bm Ptrofs.zero m0 -> sInteractionHandlers_intact_70 lp m0 b_tbl ->
  ms_action_in_R_ext bm Ptrofs.zero m1 /\ sInteractionHandlers_intact_70 lp m1 b_tbl.
Proof.
  intros lp id bg bm b_tbl ty e_v l0 m0 t0 l1 m1 o0 Sg Hbm Ht Hs [a0 [L0 HR0]] Hi0.
  inv_sassign Hs.
  match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hlv; [rewrite PTree.gempty in *; discriminate |] end.
  match goal with Hg : Genv.find_symbol _ id = Some _ |- _ => rewrite Sg in Hg; inv Hg end.
  lazymatch goal with Hal : assign_loc _ _ _ ?b0 _ _ _ _ |- _ =>
    cbn [typeof] in Hal;
    pose proof (fun a => mpi_assign_global_preserves (globalenv lp) id b0 bm b_tbl ty m0 v m1 a Sg Hbm Ht Hal) as Hp end.
  split; [exists a0; exact (conj (proj1 (Hp (Vint a0)) L0) HR0) | exact (sInteractionHandlers_intact_unchanged _ _ _ _ (proj2 (Hp Vundef)) Hi0)].
Qed.

(* 3. Normal-Outcome Sequence Helpers (reused by 70D) *)
Fixpoint stmt_no_abn (s : statement) : bool :=
  match s with
  | Sskip | Sassign _ _ | Sset _ _ | Scall _ _ _ | Sbuiltin _ _ _ _ => true
  | Ssequence a b | Sifthenelse _ a b => stmt_no_abn a && stmt_no_abn b
  | _ => false end.

Lemma exec_stmt_no_abn : forall ge e s l0 m0 t0 l1 m1 o0,
  stmt_no_abn s = true -> exec_stmt function_entry2 ge e l0 m0 s t0 l1 m1 o0 -> o0 = Out_normal.
Proof.
  intros ge e s; induction s; intros la ma ta lb mb ob Hnr Hex; try discriminate Hnr; inv Hex; try reflexivity;
    cbn [stmt_no_abn andb] in Hnr; apply andb_true_iff in Hnr as [Ha Hb];
    try exact (IHs1 _ _ _ _ _ _ Ha ltac:(eassumption));
    try exact (IHs2 _ _ _ _ _ _ Hb ltac:(eassumption));
    try (match goal with H : exec_stmt _ _ _ _ _ _ _ _ _ ?ox |- _ => pose proof (IHs1 _ _ _ _ _ _ Ha H) as ->; contradiction end);
    destruct b; [exact (IHs1 _ _ _ _ _ _ Ha ltac:(eassumption)) | exact (IHs2 _ _ _ _ _ _ Hb ltac:(eassumption))].
Qed.

Lemma exec_stmt_seq_normal : forall ge e s1 s2 l0 m0 t0 l1 m1 o0,
  stmt_no_abn s1 = true ->
  exec_stmt function_entry2 ge e l0 m0 (Ssequence s1 s2) t0 l1 m1 o0 ->
  exists t1 t2 la ma, exec_stmt function_entry2 ge e l0 m0 s1 t1 la ma Out_normal /\
                      exec_stmt function_entry2 ge e la ma s2 t2 l1 m1 o0.
Proof.
  intros ge e s1 s2 l0 m0 t0 l1 m1 o0 Hnr Hsq; inv Hsq;
    [eauto 6 | exfalso; pose proof (exec_stmt_no_abn _ _ _ _ _ _ _ _ _ Hnr ltac:(eassumption)); contradiction].
Qed.

(* 4. Concrete `ClightBigstep` Indirect-Call Dispatch Step in `mpi` *)
Definition s_mpi_handler_ty : type :=
  Tfunction [tptr (Tstruct interaction._MarioState noattr); tuint; tptr (Tstruct interaction._Object noattr)] tuint cc_default.

Definition s_mpi_ind_call : statement :=
  Ssequence
    (Sset interaction._t'16
      (Efield (Ederef (Ebinop Oadd (Evar interaction._sInteractionHandlers (tarray (Tstruct interaction._InteractionHandler noattr) 31))
                                   (Etempvar interaction._i tint) (tptr (Tstruct interaction._InteractionHandler noattr)))
                      (Tstruct interaction._InteractionHandler noattr))
              interaction._handler (tptr s_mpi_handler_ty)))
    (Scall (Some interaction._t'3) (Etempvar interaction._t'16 (tptr s_mpi_handler_ty))
      [Etempvar interaction._m (tptr (Tstruct interaction._MarioState noattr));
       Etempvar interaction._interactType tuint;
       Etempvar interaction._object (tptr (Tstruct interaction._Object noattr))]).

Theorem op_full70_mpi_indirect_call_step :
  forall lp m b_tbl_int bm b_obj o_obj le (k : nat) mask fid t le' m' out,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) interaction._sInteractionHandlers = Some b_tbl_int ->
    sInteractionHandlers_intact_70 lp m b_tbl_int ->
    (k < 31)%nat ->
    nth_error extract_interact_entries k = Some (mask, fid) ->
    le ! interaction._i = Some (Vint (Int.repr (Z.of_nat k))) ->
    le ! interaction._m = Some (Vptr bm Ptrofs.zero) ->
    le ! interaction._interactType = Some (Vint (Int.repr mask)) ->
    le ! interaction._object = Some (Vptr b_obj o_obj) ->
    exec_stmt function_entry2 (globalenv lp) empty_env le m s_mpi_ind_call t le' m' out ->
    out = Out_normal /\
    exists b_fn fn vres,
      In (mask, fid) extract_interact_entries /\
      Genv.find_symbol (globalenv lp) fid = Some b_fn /\
      Genv.find_funct_ptr (globalenv lp) b_fn = Some (Internal fn) /\
      stmt_action_writes_all_R (fn_body fn) = true /\
      stmt_assigns_ms_action (fn_body fn) = false /\
      stmt_has_loop (fn_body fn) = false /\
      stmt_has_ind_call (fn_body fn) = false /\
      stmt_has_builtin (fn_body fn) = false /\
      eval_funcall function_entry2 (globalenv lp) m (Internal fn)
        [Vptr bm Ptrofs.zero; Vint (Int.repr mask); Vptr b_obj o_obj] t m' vres.
Proof.
  intros lp m b_tbl_int bm b_obj o_obj le k mask fid t le' m' out H70 Stbl Hint Hlt Hnth Hi Hm Ht Ho Hx.
  unfold s_mpi_ind_call in Hx; inv_sseq Hx.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset interaction._t'16 _) _ _ _ Out_normal |- _ => inv Hs end.
  destruct (Hint k mask fid Hnth) as (_ & b_fn & fn & Lptr & Hsfn & Hffn).
  pose proof (nth_error_In _ _ Hnth) as Hin.
  assert (Hfn_eq : v = Vptr b_fn Ptrofs.zero).
  { destruct (jrb_70_interaction_handler_sizeof lp H70) as (Hsz & _ & Hfo4); destruct (ptrofs_mul8_k k Hlt) as [_ Hidx4].
    unfold field_offset_of in Hfo4; generalize Hfo4; set (ce := genv_cenv (globalenv lp)); destruct (ce ! interaction._InteractionHandler) as [co|] eqn:Eco; intro E4; [| discriminate E4].
    destruct (field_offset ce interaction._handler (co_members co)) as [[z4 [|]]|] eqn:Ef4; try discriminate E4; inv E4.
    match goal with Hev : eval_expr _ _ _ _ (Efield _ _ _) v |- _ => inv Hev end.
    match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hlv; [| match goal with H : typeof _ = Tunion _ _ |- _ => cbn [typeof] in H; discriminate end] end.
    match goal with Hc : _ ! _ = Some ?c |- _ => rewrite Eco in Hc; inv Hc end; match goal with Hf : field_offset _ _ _ = OK _ |- _ => rewrite Ef4 in Hf; inv Hf end.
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
    cbn [typeof] in H5; inv H5; rewrite H10, H11 in Hfo4; inv Hfo4;
    cbn [access_mode] in H1; inv H1; cbn [Mem.loadv] in H2;
    change (match (prog_comp_env lp) ! interaction._InteractionHandler with Some co => co_sizeof co | None => 0 end)
      with (sizeof (globalenv lp) (Tstruct interaction._InteractionHandler noattr)) in H2;
    rewrite Hsz, Ptrofs.add_zero_l, Hidx4 in H2; rewrite Lptr in H2; inv H2; reflexivity. }
  subst v.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with Ht16 : eval_expr _ _ _ _ (Etempvar interaction._t'16 _) _ |- _ => apply cl_eval_temp_inv in Ht16; rewrite PTree.gss in Ht16; inv Ht16 end.
  match goal with Hff : Genv.find_funct _ (Vptr b_fn Ptrofs.zero) = Some _ |- _ => rewrite Genv.find_funct_find_funct_ptr in Hff; rewrite Hffn in Hff; inv Hff end.
  match goal with Hcf : classify_fun _ = _ |- _ => cbn [typeof classify_fun s_mpi_handler_ty] in Hcf; inv Hcf end.
  match goal with Hal : eval_exprlist _ _ _ _ (_ :: _ :: _ :: nil) _ _ |- _ => inv Hal end.
  match goal with Hal : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ => inv Hal end.
  match goal with Hal : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hal end.
  match goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end.
  repeat match goal with Hev : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Hev; rewrite ?PTree.gso in Hev by cl_ident_neq end.
  rewrite Hm, Ht, Ho in *; repeat match goal with E : Some _ = Some _ |- _ => inv E end.
  repeat match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast in Hsc; cbn [Archi.ptr64] in Hsc; inv Hsc end.
  destruct (op_full70_all_29_interact_handlers_resolved lp mask fid H70 Hin) as (bf2 & fn2 & Hs2 & Hf2 & Hw & Ha & Hl & Hic & Hb).
  rewrite Hsfn in Hs2; inv Hs2; rewrite Hffn in Hf2; inv Hf2.
  match goal with Hfc : eval_funcall _ _ _ (Internal ?fn0) _ _ _ ?vr, Hs : Genv.find_symbol _ fid = Some ?bf0 |- _ =>
    split; [reflexivity | exists bf0, fn0, vr; repeat split; try assumption; cbn [Eapp]; exact Hfc] end.
Qed.

Definition s_mpi_loop_stmt : statement :=
  match fn_body interaction.f_mario_process_interactions with
  | Ssequence _ (Ssequence _ (Ssequence (Ssequence _ (Sifthenelse _ (Ssequence _ x) _)) _)) => x | _ => Sskip end.

Definition s_mpi_loop_body : statement := match s_mpi_loop_stmt with Sloop x _ => x | _ => Sskip end.
Definition s_mpi_loop_incr : statement := match s_mpi_loop_stmt with Sloop _ x => x | _ => Sskip end.

(* ======================================================================= *)
(*  OpClightWriteSets.v                                                    *)
(*                                                                         *)
(*  Reusable `ClightBigstep` Purity & Write-Set Framing Engine over        *)
(*  `JRBLinkCore.jrb_linked_core lp`:                                      *)
(*  - `op_find_water_level_pure`, `op_atan2_lookup_pure`, `op_atan2s_pure` *)
(*  - `stmt_writes_only`, `exec_stmt_writes_only`                          *)
(*  - `op_fwcfl_writes_only`, `op_fwc_writes_only`, `op_rwr_writes_only`   *)
(*  - `op_find_floor_from_list_writes_only`, `op_find_floor_writes_only`   *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 circular assumptions, 0 warnings.     *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require mario mario_step math_util surface_collision.
From SM64.Proofs.Generic Require SymbolicLinking.
From SM64.Proofs.Linked Require
  JRBLinkCore OpMarioStep OpClightStepHelpers.

Local Open Scope Z_scope.

Module MS  := SM64.Generated.mario_step.
Module M   := SM64.Generated.mario.
Module MU  := SM64.Generated.math_util.
Module SC  := SM64.Generated.surface_collision.
Module CSH := OpClightStepHelpers.

(* ======================================================================= *)
(* 1. Pure Calls (`find_water_level`, `atan2s`) & Generic Write-Set Engine *)
(* ======================================================================= *)

Theorem op_find_water_level_pure :
  forall ge m args t m' vres,
    eval_funcall function_entry2 ge m (Internal SC.f_find_water_level) args t m' vres ->
    m' = m /\ t = E0.
Proof.
  intros ge m args t m' vres Hfc; inv Hfc.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  cbn [fn_vars SC.f_find_water_level] in *;
    match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body SC.f_find_water_level) _ _ _ _ |- _ =>
    destruct (CSH.exec_stmt_no_mem_write _ _ _ _ _ _ _ _ _ Hx ltac:(vm_compute; reflexivity)) as [-> ->] end.
  match goal with Hf : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
    cbn [blocks_of_env empty_env PTree.elements] in Hf; inv Hf end; split; reflexivity.
Qed.

Theorem op_atan2_lookup_pure :
  forall ge m args t m' vres,
    eval_funcall function_entry2 ge m (Internal MU.f_atan2_lookup) args t m' vres ->
    m' = m /\ t = E0.
Proof.
  intros ge m args t m' vres Hfc; inv Hfc.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  cbn [fn_vars MU.f_atan2_lookup] in *;
    match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body MU.f_atan2_lookup) _ _ _ _ |- _ =>
    destruct (CSH.exec_stmt_no_mem_write _ _ _ _ _ _ _ _ _ Hx ltac:(vm_compute; reflexivity)) as [-> ->] end.
  match goal with Hf : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
    cbn [blocks_of_env empty_env PTree.elements] in Hf; inv Hf end; split; reflexivity.
Qed.

Fixpoint stmt_pure_or_calls (allowed_fns : list ident) (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ | Sbreak | Scontinue | Sreturn _ | Sgoto _ => true
  | Sassign _ _ | Sbuiltin _ _ _ _ => false
  | Scall _ (Evar fid (Tfunction _ _ _)) _ => existsb (Pos.eqb fid) allowed_fns
  | Scall _ _ _ => false
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      stmt_pure_or_calls allowed_fns s1 && stmt_pure_or_calls allowed_fns s2
  | Slabel _ s1 => stmt_pure_or_calls allowed_fns s1
  | Sswitch _ _ => false
  end.

Lemma exec_stmt_pure_or_calls :
  forall (ge : genv) allowed_fns e le m s t le' m' out,
    (forall id, In id allowed_fns ->
       e ! id = None /\
       forall b fd m0 args t0 m1 vr,
         Genv.find_symbol ge id = Some b ->
         Genv.find_funct_ptr ge b = Some fd ->
         eval_funcall function_entry2 ge m0 fd args t0 m1 vr ->
         m1 = m0 /\ t0 = E0) ->
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    stmt_pure_or_calls allowed_fns s = true ->
    m' = m /\ t = E0.
Proof.
  intros ge allowed_fns e le m s t le' m' out Hfn Hexec; induction Hexec; intros Hp;
    cbn [stmt_pure_or_calls] in Hp; try discriminate; try (split; reflexivity).
  - destruct a; try discriminate; destruct t0; try discriminate.
    apply existsb_exists in Hp as (fid & Hin & Heq); apply Pos.eqb_eq in Heq; subst fid.
    destruct (Hfn i Hin) as [Hnone Hpure].
    match goal with He : eval_expr _ _ _ _ (Evar i _) _ |- _ => inv He end.
    match goal with Hlv : eval_lvalue _ _ _ _ (Evar i _) _ _ _ |- _ =>
      inv Hlv; [rewrite Hnone in *; discriminate |] end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate) end.
    match goal with Hgs : Genv.find_symbol _ i = Some ?bf,
                    Hff : Genv.find_funct _ (Vptr ?bf Ptrofs.zero) = Some ?fd,
                    Hfc : eval_funcall _ _ _ ?fd _ _ _ _ |- _ =>
      rewrite Genv.find_funct_find_funct_ptr in Hff; exact (Hpure _ _ _ _ _ _ _ Hgs Hff Hfc) end.
  - apply andb_prop in Hp as [H1 H2]; destruct (IHHexec1 Hfn H1) as [-> ->]; destruct (IHHexec2 Hfn H2) as [-> ->]; split; reflexivity.
  - apply andb_prop in Hp as [H1 _]; exact (IHHexec Hfn H1).
  - apply andb_prop in Hp as [H1 H2]; destruct b; [exact (IHHexec Hfn H1) | exact (IHHexec Hfn H2)].
  - apply andb_prop in Hp as [H1 _]; exact (IHHexec Hfn H1).
  - apply andb_prop in Hp as [H1 H2]; destruct (IHHexec1 Hfn H1) as [-> ->]; exact (IHHexec2 Hfn H2).
  - apply andb_prop in Hp as [H1 H2]; destruct (IHHexec1 Hfn H1) as [-> ->]; destruct (IHHexec2 Hfn H2) as [-> ->];
      destruct (IHHexec3 Hfn (proj2 (andb_true_iff _ _) (conj H1 H2))) as [-> ->]; split; reflexivity.
Qed.

Theorem op_atan2s_pure :
  forall lp m args t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    eval_funcall function_entry2 (globalenv lp) m (Internal MU.f_atan2s) args t m' vres ->
    m' = m /\ t = E0.
Proof.
  intros lp m args t m' vres Hcore Hfc.
  pose proof (SymbolicLinking.linkorder_resolves_funct lp math_util.prog MU._atan2_lookup
                MU.f_atan2_lookup (JRBLinkCore.jrb_core_LO_math_util lp Hcore)
                ltac:(vm_compute; reflexivity)) as (b_lu & Hsym_lu & Hfd_lu); clear Hcore.
  inv Hfc; match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  cbn [fn_vars MU.f_atan2s] in *; match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body MU.f_atan2s) _ _ _ _ |- _ =>
    eapply (exec_stmt_pure_or_calls _ [MU._atan2_lookup]) in Hx;
      [destruct Hx as [-> ->] | | vm_compute; reflexivity] end.
  - match goal with Hf : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
      cbn [blocks_of_env empty_env PTree.elements] in Hf; inv Hf end; split; reflexivity.
  - intros id [<- | []]; split; [apply PTree.gempty |].
    intros b fd m0 a0 t0 m0' vr Hs Hf Hc.
    rewrite Hsym_lu in Hs; inv Hs; rewrite Genv.find_funct_find_funct_ptr in Hfd_lu; rewrite Hfd_lu in Hf; inv Hf.
    exact (op_atan2_lookup_pure _ _ _ _ _ _ Hc).
Qed.

(* Generic write-set checker with pointer-argument tracking for calls. *)
Definition is_aggr_ty (t : type) : bool :=
  match t with Tstruct _ _ | Tunion _ _ | Tarray _ _ _ => true | _ => false end.

Fixpoint lval_root_in (av atp : list ident) (a : expr) : bool :=
  match a with
  | Evar id _ => existsb (Pos.eqb id) av
  | Efield a1 _ _ => is_aggr_ty (typeof a1) && lval_root_in av atp a1
  | Ederef (Etempvar id _) _ => existsb (Pos.eqb id) atp
  | Ederef (Ebinop Oadd (Etempvar id (Tpointer _ _)) _ _) _ => existsb (Pos.eqb id) atp
  | Ederef (Ebinop Oadd (Efield (Ederef (Etempvar id _) (Tstruct _ _)) _ (Tarray _ _ _)) _ _) _ =>
      existsb (Pos.eqb id) atp
  | _ => false
  end.

Definition ptr_arg_in (av atp : list ident) (a : expr) : bool :=
  match a with
  | Etempvar id _ => existsb (Pos.eqb id) atp
  | Eaddrof (Evar id _) _ => existsb (Pos.eqb id) av
  | _ => false
  end.

Fixpoint stmt_writes_only (av atp : list ident) (afn : list (ident * nat)) (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn _ | Sgoto _ => true
  | Sset id _ => negb (existsb (Pos.eqb id) atp)
  | Sassign a _ => lval_root_in av atp a
  | Scall optid (Evar fid (Tfunction _ _ _)) el =>
      (match optid with None => true | Some id => negb (existsb (Pos.eqb id) atp) end) &&
      existsb (fun p => Pos.eqb fid (fst p) &&
        match nth_error el (snd p) with Some a => ptr_arg_in av atp a | None => false end) afn
  | Scall _ _ _ | Sbuiltin _ _ _ _ | Sswitch _ _ => false
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      stmt_writes_only av atp afn s1 && stmt_writes_only av atp afn s2
  | Slabel _ s1 => stmt_writes_only av atp afn s1
  end.

Local Lemma deref_aggr_ptr_same :
  forall ty m b ofs bf v,
    is_aggr_ty ty = true ->
    deref_loc ty m b ofs bf v ->
    v = Vptr b ofs.
Proof.
  intros ty m b ofs bf v Hag Hd; destruct ty; cbn [is_aggr_ty] in Hag; try discriminate;
    inv Hd; try (cbn [access_mode] in *; discriminate);
    try (match goal with H : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv H end); reflexivity.
Qed.

Local Lemma sem_add_ptr_left_blk :
  forall (ce : composite_env) ty1 ty2 m v1 v2 blk o,
    (match ty1 with Tpointer _ _ | Tarray _ _ _ => True | _ => False end) ->
    sem_binary_operation ce Oadd v1 ty1 v2 ty2 m = Some (Vptr blk o) ->
    exists o1, v1 = Vptr blk o1.
Proof.
  intros ce ty1 ty2 m v1 v2 blk o Hptr Hs.
  destruct ty1; try contradiction;
    unfold sem_binary_operation, sem_add, sem_add_ptr_int, sem_add_ptr_long, classify_add, typeconv in Hs;
    destruct ty2; try (cbn in Hs; discriminate);
    try (destruct i; cbn in Hs);
    destruct v1; destruct v2; try (cbn in Hs; discriminate);
    try (cbn [Archi.ptr64] in Hs; discriminate);
    inv Hs; eexists; reflexivity.
Qed.

Local Lemma eval_lvalue_root_forbidden :
  forall (ge : genv) e le m av atp (P : block -> Z -> Prop) a blk ofs bf,
    (forall id b0 ty0, In id av -> e ! id = Some (b0, ty0) -> forall o, ~ P b0 o) ->
    (forall id b0, In id av -> e ! id = None -> Genv.find_symbol ge id = Some b0 -> forall o, ~ P b0 o) ->
    (forall id b0 o0, In id atp -> le ! id = Some (Vptr b0 o0) -> forall o, ~ P b0 o) ->
    lval_root_in av atp a = true ->
    eval_lvalue ge e le m a blk ofs bf ->
    forall o, ~ P blk o.
Proof.
  intros ge e le m av atp P a; induction a; intros blk ofs bf Hloc Hglb Htmp Hin Hlv;
    cbn [lval_root_in] in Hin; try discriminate.
  - apply existsb_exists in Hin as (id & Hi & Heq); apply Pos.eqb_eq in Heq; subst id.
    inv Hlv; [eapply Hloc; eassumption | eapply Hglb; eassumption].
  - destruct a; try discriminate.
    + apply existsb_exists in Hin as (id & Hi & Heq); apply Pos.eqb_eq in Heq; subst id.
      inv Hlv; match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
        apply OpMarioStep.eval_expr_Etempvar_inv in He; exact (Htmp _ _ _ Hi He) end.
    + destruct b; try discriminate; destruct a1; try discriminate.
      * destruct t1; try discriminate.
        apply existsb_exists in Hin as (id & Hi & Heq); apply Pos.eqb_eq in Heq; subst id.
        inv Hlv; match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
          inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
        lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some (Vptr _ _) |- _ =>
          cbn [typeof] in Hs; apply sem_add_ptr_left_blk in Hs as [o1 Hv1]; [subst | exact I] end.
        match goal with He1 : eval_expr _ _ _ _ (Etempvar _ _) (Vptr _ o1) |- _ =>
          apply OpMarioStep.eval_expr_Etempvar_inv in He1; exact (Htmp _ _ _ Hi He1) end.
      * destruct a1; try discriminate; destruct a1; try discriminate;
          destruct t1; try discriminate; destruct t2; try discriminate.
        apply existsb_exists in Hin as (id & Hi & Heq); apply Pos.eqb_eq in Heq; subst id.
        inv Hlv; match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
          inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
        lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some (Vptr _ _) |- _ =>
          cbn [typeof] in Hs; apply sem_add_ptr_left_blk in Hs as [o1 Hv1]; [subst | exact I] end.
        lazymatch goal with He1 : eval_expr _ _ _ _ (Efield _ _ _) (Vptr _ _) |- _ =>
          inv He1; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
            cbn [typeof] in Hd; apply deref_aggr_ptr_same in Hd as Hpeq; [inv Hpeq | reflexivity] end end.
        lazymatch goal with Hlvf : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
          inv Hlvf; lazymatch goal with Hea : eval_expr _ _ _ _ (Ederef _ _) (Vptr _ _) |- _ =>
            inv Hea; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
              cbn [typeof] in Hd; apply deref_aggr_ptr_same in Hd as Hpeq; [inv Hpeq | reflexivity] end;
            lazymatch goal with Hld : eval_lvalue _ _ _ _ (Ederef (Etempvar _ _) _) _ _ _ |- _ =>
              inv Hld; lazymatch goal with Het : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
                apply OpMarioStep.eval_expr_Etempvar_inv in Het; exact (Htmp _ _ _ Hi Het) end end end end.
  - apply andb_prop in Hin as [Hag Hin1].
    inv Hlv; match goal with He : eval_expr _ _ _ _ a (Vptr blk _) |- _ =>
      inv He; try (cbn [is_aggr_ty typeof] in Hag; discriminate);
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
        pose proof (deref_aggr_ptr_same _ _ _ _ _ _ Hag Hd) as Hpeq; inv Hpeq end;
      eapply IHa; [exact Hloc | exact Hglb | exact Htmp | exact Hin1 | eassumption] end.
Qed.

Local Lemma eval_ptr_arg_forbidden :
  forall (ge : genv) e le m av atp (P : block -> Z -> Prop) el tyl args k a,
    (forall id b0 ty0, In id av -> e ! id = Some (b0, ty0) -> forall o, ~ P b0 o) ->
    (forall id b0, In id av -> e ! id = None -> Genv.find_symbol ge id = Some b0 -> forall o, ~ P b0 o) ->
    (forall id b0 o0, In id atp -> le ! id = Some (Vptr b0 o0) -> forall o, ~ P b0 o) ->
    eval_exprlist ge e le m el tyl args ->
    nth_error el k = Some a ->
    ptr_arg_in av atp a = true ->
    exists v, nth_error args k = Some v /\ (forall b0 o0, v = Vptr b0 o0 -> forall o, ~ P b0 o).
Proof.
  intros ge e le m av atp P el tyl args k ae Hloc Hglb Htmp Hel; revert k ae.
  induction Hel; intros [| k'] ae Hnth Hp; cbn [nth_error] in Hnth; try discriminate.
  - inv Hnth; exists v2; split; [reflexivity |].
    intros b0 o0 ->.
    assert (Hv1_ptr : exists o1, v1 = Vptr b0 o1).
    { lazymatch goal with Hcs : sem_cast v1 _ _ _ = Some (Vptr b0 o0) |- _ =>
        unfold sem_cast in Hcs; destruct (classify_cast (typeof ae) ty);
        destruct v1; cbn [Archi.ptr64] in Hcs; try discriminate;
        try (destruct (Mem.weak_valid_pointer _ _ _); discriminate);
        try (destruct (cast_float_int _ _); discriminate);
        try (destruct (cast_single_int _ _); discriminate);
        try (destruct (cast_float_long _ _); discriminate);
        try (destruct (cast_single_long _ _); discriminate);
        try (destruct (ident_eq _ _); [inv Hcs; eexists; reflexivity | discriminate]);
        try (unfold sem_cast_pointer in Hcs; destruct (Archi.ptr64); inv Hcs; eexists; reflexivity);
        inv Hcs; eexists; reflexivity end. }
    destruct Hv1_ptr as [o1 ->].
    destruct ae; cbn [ptr_arg_in] in Hp; try discriminate.
    + apply existsb_exists in Hp as (id & Hi & Heq); apply Pos.eqb_eq in Heq; subst id.
      apply OpMarioStep.eval_expr_Etempvar_inv in H; exact (Htmp _ _ _ Hi H).
    + destruct ae; try discriminate; apply existsb_exists in Hp as (id & Hi & Heq); apply Pos.eqb_eq in Heq; subst id.
      inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end].
      match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) b0 _ _ |- _ =>
        inv Hlv; [eapply Hloc; eassumption | eapply Hglb; eassumption] end.
  - exact (IHHel k' ae Hnth Hp).
Qed.

Local Lemma assign_loc_unchanged_forbidden :
  forall ge ty m b ofs bf v m' (P : block -> Z -> Prop),
    (forall o, ~ P b o) ->
    assign_loc ge ty m b ofs bf v m' ->
    Mem.unchanged_on P m m'.
Proof.
  intros ge ty m b ofs bf v m' P Hforb Hal; inv Hal.
  - cbn [Mem.storev] in H0; eapply Mem.store_unchanged_on; [exact H0 | intros; exact (Hforb _)].
  - eapply Mem.storebytes_unchanged_on; [exact H4 | intros; exact (Hforb _)].
  - inv H; cbn [Mem.storev] in H5; eapply Mem.store_unchanged_on; [exact H5 | intros; exact (Hforb _)].
Qed.

Lemma exec_stmt_writes_only :
  forall (ge : genv) av atp afn (P : block -> Z -> Prop) e le m s t le' m' out,
    (forall id b0 ty0, In id av -> e ! id = Some (b0, ty0) -> forall o, ~ P b0 o) ->
    (forall id b0, In id av -> e ! id = None -> Genv.find_symbol ge id = Some b0 -> forall o, ~ P b0 o) ->
    (forall id b0 o0, In id atp -> le ! id = Some (Vptr b0 o0) -> forall o, ~ P b0 o) ->
    (forall fid idx, In (fid, idx) afn ->
       e ! fid = None /\
       forall b fd m0 args varg t0 m1 vr,
         Genv.find_symbol ge fid = Some b ->
         Genv.find_funct_ptr ge b = Some fd ->
         nth_error args idx = Some varg ->
         (forall b0 o0, varg = Vptr b0 o0 -> forall o, ~ P b0 o) ->
         eval_funcall function_entry2 ge m0 fd args t0 m1 vr ->
         t0 = E0 /\ Mem.unchanged_on P m0 m1) ->
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    stmt_writes_only av atp afn s = true ->
    t = E0 /\ Mem.unchanged_on P m m' /\ (forall id, In id atp -> le' ! id = le ! id).
Proof.
  intros ge av atp afn P e le m s t le' m' out Hloc Hglb Htmp Hcall Hexec; revert Htmp.
  induction Hexec; intros Htmp Hw; cbn [stmt_writes_only] in Hw; try discriminate;
    try (split; [reflexivity | split; [apply Mem.unchanged_on_refl | intros; reflexivity]]).
  - split; [reflexivity | split; [eapply assign_loc_unchanged_forbidden; [eapply eval_lvalue_root_forbidden; eauto | exact H2] | intros; reflexivity]].
  - assert (Hne : forall id', In id' atp -> id' <> id).
    { intros id' Hi ->; assert (Hex : existsb (Pos.eqb id) atp = true)
        by (apply existsb_exists; exists id; split; [exact Hi | apply Pos.eqb_refl]); rewrite Hex in Hw; discriminate. }
    split; [reflexivity | split; [apply Mem.unchanged_on_refl | intros id' Hi; apply PTree.gso; exact (Hne id' Hi)]].
  - destruct a; try discriminate; destruct t0; try discriminate; apply andb_prop in Hw as [Hopt Hfn].
    apply existsb_exists in Hfn as ([fid idx] & Hin & Hcond); cbn [fst snd] in Hcond.
    apply andb_prop in Hcond as [Heq Harg]; apply Pos.eqb_eq in Heq; subst fid.
    lazymatch goal with Hel : eval_exprlist _ _ _ _ ?el _ _ |- _ =>
      destruct (nth_error el idx) as [aarg|] eqn:Enth; [| discriminate];
      destruct (eval_ptr_arg_forbidden _ _ _ _ _ _ _ _ _ _ _ _ Hloc Hglb Htmp Hel Enth Harg) as (varg & Hnth_v & Hforb_v) end.
    destruct (Hcall i idx Hin) as [Hnone Hcf].
    match goal with He : eval_expr _ _ _ _ (Evar i _) _ |- _ => inv He end.
    match goal with Hlv : eval_lvalue _ _ _ _ (Evar i _) _ _ _ |- _ =>
      inv Hlv; [rewrite Hnone in *; discriminate |] end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate) end.
    match goal with Hgs : Genv.find_symbol _ i = Some ?bf,
                    Hff : Genv.find_funct _ (Vptr ?bf Ptrofs.zero) = Some ?fd,
                    Hfc : eval_funcall _ _ _ ?fd _ _ _ _ |- _ =>
      rewrite Genv.find_funct_find_funct_ptr in Hff;
      destruct (Hcf _ _ _ _ _ _ _ _ Hgs Hff Hnth_v Hforb_v Hfc) as [Ht Hu] end.
    split; [exact Ht | split; [exact Hu |]].
    intros id' Hi; destruct optid as [id|]; [| reflexivity]; cbn [set_opttemp].
    apply PTree.gso; intros ->; assert (Hex : existsb (Pos.eqb id) atp = true)
      by (apply existsb_exists; exists id; split; [exact Hi | apply Pos.eqb_refl]); rewrite Hex in Hopt; discriminate.
  - apply andb_prop in Hw as [Hw1 Hw2].
    destruct (IHHexec1 Hloc Hglb Hcall Htmp Hw1) as (-> & Hu1 & Hk1).
    assert (Htmp1 : forall id b0 o0, In id atp -> le1 ! id = Some (Vptr b0 o0) -> forall o, ~ P b0 o)
      by (intros id b0 o0 Hi Hl; rewrite Hk1 in Hl by exact Hi; exact (Htmp _ _ _ Hi Hl)).
    destruct (IHHexec2 Hloc Hglb Hcall Htmp1 Hw2) as (-> & Hu2 & Hk2).
    split; [reflexivity | split; [eapply Mem.unchanged_on_trans; eauto | intros id Hi; rewrite Hk2, Hk1 by exact Hi; reflexivity]].
  - apply andb_prop in Hw as [Hw1 _]; exact (IHHexec Hloc Hglb Hcall Htmp Hw1).
  - apply andb_prop in Hw as [Hw1 Hw2]; destruct b; [exact (IHHexec Hloc Hglb Hcall Htmp Hw1) | exact (IHHexec Hloc Hglb Hcall Htmp Hw2)].
  - apply andb_prop in Hw as [Hw1 _]; exact (IHHexec Hloc Hglb Hcall Htmp Hw1).
  - apply andb_prop in Hw as [Hw1 Hw2].
    destruct (IHHexec1 Hloc Hglb Hcall Htmp Hw1) as (-> & Hu1 & Hk1).
    assert (Htmp1 : forall id b0 o0, In id atp -> le1 ! id = Some (Vptr b0 o0) -> forall o, ~ P b0 o)
      by (intros id b0 o0 Hi Hl; rewrite Hk1 in Hl by exact Hi; exact (Htmp _ _ _ Hi Hl)).
    destruct (IHHexec2 Hloc Hglb Hcall Htmp1 Hw2) as (-> & Hu2 & Hk2).
    split; [reflexivity | split; [eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2] | intros id Hi; rewrite Hk2, Hk1 by exact Hi; reflexivity]].
  - apply andb_prop in Hw as [Hw1 Hw2].
    destruct (IHHexec1 Hloc Hglb Hcall Htmp Hw1) as (-> & Hu1 & Hk1).
    assert (Htmp1 : forall id b0 o0, In id atp -> le1 ! id = Some (Vptr b0 o0) -> forall o, ~ P b0 o)
      by (intros id b0 o0 Hi Hl; rewrite Hk1 in Hl by exact Hi; exact (Htmp _ _ _ Hi Hl)).
    destruct (IHHexec2 Hloc Hglb Hcall Htmp1 Hw2) as (-> & Hu2 & Hk2).
    assert (Htmp2 : forall id b0 o0, In id atp -> le2 ! id = Some (Vptr b0 o0) -> forall o, ~ P b0 o)
      by (intros id b0 o0 Hi Hl; rewrite Hk2, Hk1 in Hl by exact Hi; exact (Htmp _ _ _ Hi Hl)).
    destruct (IHHexec3 Hloc Hglb Hcall Htmp2 (proj2 (andb_true_iff _ _) (conj Hw1 Hw2))) as (-> & Hu3 & Hk3).
    split; [reflexivity | split; [eapply Mem.unchanged_on_trans; [exact Hu1 | eapply Mem.unchanged_on_trans; [exact Hu2 | exact Hu3]] | intros id Hi; rewrite Hk3, Hk2, Hk1 by exact Hi; reflexivity]].
Qed.

Local Lemma alloc_free_fresh_unchanged_list :
  forall ge (P : block -> Z -> Prop) vars m e_in m_al e_out m_mid m',
    (forall id b ty, e_in ! id = Some (b, ty) -> ~ Mem.valid_block m b) ->
    alloc_variables ge e_in m vars e_out m_al ->
    Mem.unchanged_on (fun b o => Mem.valid_block m b /\ P b o) m_al m_mid ->
    Mem.free_list m_mid (blocks_of_env ge e_out) = Some m' ->
    Mem.unchanged_on (fun b o => Mem.valid_block m b /\ P b o) m m'.
Proof.
  intros ge P vars m e_in m_al e_out m_mid m' Hinv Hal Hu Hfr.
  assert (Hall_aux : forall vs m0 e0 e1 m1,
    (forall id b ty, e0 ! id = Some (b, ty) -> ~ Mem.valid_block m b) ->
    (forall b, Mem.valid_block m b -> Mem.valid_block m0 b) ->
    alloc_variables ge e0 m0 vs e1 m1 ->
    Mem.unchanged_on (fun b _ => Mem.valid_block m b) m0 m1 /\
    (forall id b ty, e1 ! id = Some (b, ty) -> ~ Mem.valid_block m b)).
  { intros vs; induction vs as [| [id ty] vs IH]; intros m0 e0 e1 m1 Hn Hvb Ha; inv Ha.
    - split; [apply Mem.unchanged_on_refl | exact Hn].
    - lazymatch goal with Halc : Mem.alloc m0 _ _ = (?m2, ?b1), Hrest : alloc_variables _ _ ?m2 vs e1 m1 |- _ =>
        pose proof (Mem.alloc_unchanged_on (fun b _ => Mem.valid_block m b) _ _ _ _ _ Halc) as Hu1;
        assert (Hfresh : ~ Mem.valid_block m b1) by (intros Hv; exact (Mem.fresh_block_alloc _ _ _ _ _ Halc (Hvb b1 Hv)));
        destruct (IH m2 (PTree.set id (b1, ty) e0) e1 m1) as [Hu2 Hn2];
          [intros i0 b0 t0 Hs; destruct (Pos.eq_dec i0 id) as [-> | Hne];
             [rewrite PTree.gss in Hs; inv Hs; exact Hfresh | rewrite PTree.gso in Hs by exact Hne; exact (Hn _ _ _ Hs)]
          | intros b Hv; eapply Mem.valid_block_alloc; [exact Halc | exact (Hvb b Hv)]
          | exact Hrest |];
        split; [eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2] | exact Hn2] end. }
  destruct (Hall_aux vars m e_in e_out m_al Hinv (fun _ H => H) Hal) as [Hu_al Hout_fresh].
  assert (Hu_fr : Mem.unchanged_on (fun b _ => Mem.valid_block m b) m_mid m').
  { eapply OpMarioStep.free_list_unchanged_on_pred; [exact Hfr |].
    intros b lo hi Hin o _ Hvb.
    unfold blocks_of_env in Hin; rewrite in_map_iff in Hin.
    destruct Hin as [[id [b0 ty0]] [Heq Hin_e]]; cbn [block_of_binding] in Heq; inv Heq.
    apply PTree.elements_complete in Hin_e; exact (Hout_fresh _ _ _ Hin_e Hvb). }
  eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_al | intros ? ? [Hv _] _; exact Hv] |].
  eapply Mem.unchanged_on_trans; [exact Hu | eapply Mem.unchanged_on_implies; [exact Hu_fr | intros ? ? [Hv _] _; exact Hv]].
Qed.

Theorem op_fwcfl_writes_only :
  forall ge (P : block -> Z -> Prop) m v_sn v_cd t m' vres,
    (forall b0 o0, v_cd = Vptr b0 o0 -> forall o, ~ P b0 o) ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_wall_collisions_from_list)
      [v_sn; v_cd] t m' vres ->
    t = E0 /\ Mem.unchanged_on P m m'.
Proof.
  intros ge P m v_sn v_cd t m' vres Hforb Hfc; inv Hfc.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  cbn [fn_vars SC.f_find_wall_collisions_from_list] in *;
    match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [fn_params fn_temps SC.f_find_wall_collisions_from_list create_undef_temps bind_parameter_temps] in Hb; inv Hb end.
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body SC.f_find_wall_collisions_from_list) _ _ _ _ |- _ =>
    eapply (exec_stmt_writes_only _ [] [SC._data] [] P) in Hx;
      [destruct Hx as (-> & Hu & _) | intros ? ? ? [] | intros ? ? [] | | intros ? ? [] | vm_compute; reflexivity] end.
  - match goal with Hf : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
      cbn [blocks_of_env empty_env PTree.elements] in Hf; inv Hf end; split; [reflexivity | exact Hu].
  - intros id b0 o0 [<- | []] Hl o; rewrite PTree.gss in Hl; inv Hl; exact (Hforb _ _ eq_refl o).
Qed.

Theorem op_fwc_writes_only :
  forall lp (P : block -> Z -> Prop) m v_cd b_nc t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) SC._gNumCalls = Some b_nc ->
    (forall b0 o0, v_cd = Vptr b0 o0 -> forall o, ~ P b0 o) ->
    (forall o, ~ P b_nc o) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_wall_collisions)
      [v_cd] t m' vres ->
    t = E0 /\ Mem.unchanged_on P m m'.
Proof.
  intros lp P m v_cd b_nc t m' vres Hcore Hsym_nc Hforb_cd Hforb_nc Hfc.
  destruct (JRBLinkCore.jrb_core_resolves_find_wall_collisions_from_list lp Hcore) as (b_fl & Hsym_fl & Hfd_fl); clear Hcore.
  inv Hfc; match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  cbn [fn_vars SC.f_find_wall_collisions] in *;
    match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [fn_params fn_temps SC.f_find_wall_collisions create_undef_temps bind_parameter_temps] in Hb; inv Hb end.
  lazymatch goal with Hx : exec_stmt _ _ _ _ _ (fn_body SC.f_find_wall_collisions) _ _ _ _ |- _ =>
    eapply (exec_stmt_writes_only _ [SC._gNumCalls] [SC._colData] [(SC._find_wall_collisions_from_list, 1%nat)] P) in Hx;
      [destruct Hx as (-> & Hu & _) | | | | | vm_compute; reflexivity] end.
  - match goal with Hf : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
      cbn [blocks_of_env empty_env PTree.elements] in Hf; inv Hf end; split; [reflexivity | exact Hu].
  - intros id b0 ty0 [<- | []] Hl; rewrite PTree.gempty in Hl; discriminate Hl.
  - intros id b0 [<- | []] _ Hs o; rewrite Hsym_nc in Hs; inv Hs; exact (Hforb_nc o).
  - intros id b0 o0 [<- | []] Hl o; rewrite PTree.gss in Hl; inv Hl; exact (Hforb_cd _ _ eq_refl o).
  - intros fid idx [Heq | []]; inv Heq; split; [apply PTree.gempty |].
    intros b fd m0 args varg t0 m0' vr Hs Hf Hnth Hforb Hc.
    rewrite Hsym_fl in Hs; inv Hs; rewrite Genv.find_funct_find_funct_ptr in Hfd_fl; rewrite Hfd_fl in Hf; inv Hf.
    destruct args as [| v0 [| v1 [| ? ?]]]; cbn [nth_error] in Hnth; try discriminate; inv Hnth;
      try (inv Hc; match goal with He2 : function_entry2 _ _ _ _ _ _ _ |- _ => inv He2 end;
           cbn [fn_params fn_temps SC.f_find_wall_collisions_from_list create_undef_temps bind_parameter_temps] in *; discriminate).
    exact (op_fwcfl_writes_only _ P _ _ _ _ _ _ Hforb Hc).
Qed.

Theorem op_rwr_writes_only :
  forall lp m b_pos o_pos offY rad b_nc t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) SC._gNumCalls = Some b_nc ->
    eval_funcall function_entry2 (globalenv lp) m (Internal M.f_resolve_and_return_wall_collisions)
      [Vptr b_pos o_pos; Vsingle offY; Vsingle rad] t m' vres ->
    t = E0 /\ Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pos /\ b <> b_nc) m m'.
Proof.
  intros lp m b_pos o_pos offY rad b_nc t m' vres Hcore Hsym_nc Hfc.
  destruct (JRBLinkCore.jrb_core_resolves_find_wall_collisions lp Hcore) as (b_fwc & Hsym_fwc & Hfd_fwc).
  inv Hfc; match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [fn_params fn_temps M.f_resolve_and_return_wall_collisions create_undef_temps bind_parameter_temps] in Hb; inv Hb end.
  assert (Hinv_e : forall id b ty, empty_env ! id = Some (b, ty) -> ~ Mem.valid_block m b)
    by (intros ? ? ? Hge; rewrite PTree.gempty in Hge; discriminate Hge).
  match goal with Hal : alloc_variables _ _ _ _ ?e1 ?m1 |- _ =>
    assert (Hal_copy : alloc_variables (globalenv lp) empty_env m (fn_vars M.f_resolve_and_return_wall_collisions) e1 m1) by exact Hal;
    cbn [fn_vars M.f_resolve_and_return_wall_collisions] in Hal;
    inv Hal; match goal with Hal2 : alloc_variables _ _ _ nil _ _ |- _ => inv Hal2 end end.
  rename b1 into b_cd.
  assert (Hfresh : ~ Mem.valid_block m b_cd) by (eapply Mem.fresh_block_alloc; eassumption).
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body M.f_resolve_and_return_wall_collisions) _ _ _ _ |- _ =>
    eapply (exec_stmt_writes_only _ [M._collisionData] [M._pos] [(M._find_wall_collisions, 0%nat)]
              (fun b _ => Mem.valid_block m b /\ b <> b_pos /\ b <> b_nc)) in Hx;
      [destruct Hx as (-> & Hu & _) | | | | | vm_compute; reflexivity] end.
  - split; [reflexivity | eapply alloc_free_fresh_unchanged_list; eassumption].
  - intros id b0 ty0 [<- | []] Hl o [Hvb _]; rewrite PTree.gss in Hl; inv Hl; exact (Hfresh Hvb).
  - intros id b0 [<- | []] Hl; rewrite PTree.gss in Hl; discriminate Hl.
  - intros id b0 o0 [<- | []] Hl o [_ [Hne _]];
      repeat (rewrite PTree.gso in Hl by (intro H_; discriminate H_)); rewrite PTree.gss in Hl; inv Hl; exact (Hne eq_refl).
  - intros fid idx [Heq | []]; inv Heq; split; [rewrite PTree.gso by (intro H_; discriminate H_); apply PTree.gempty |].
    intros b fd m0 args varg t0 m0' vr Hs Hf Hnth Hforb Hc.
    change M._find_wall_collisions with SC._find_wall_collisions in Hs.
    rewrite Hsym_fwc in Hs; inv Hs; rewrite Genv.find_funct_find_funct_ptr in Hfd_fwc; rewrite Hfd_fwc in Hf; inv Hf.
    destruct args as [| v0 [| ? ?]]; cbn [nth_error] in Hnth;
      [discriminate Hnth
      | inv Hnth; exact (op_fwc_writes_only lp _ m0 varg b_nc t0 m0' vr Hcore Hsym_nc Hforb (fun _ Hp => proj2 (proj2 Hp) eq_refl) Hc)
      | inv Hc; match goal with He2 : function_entry2 _ _ _ _ _ _ _ |- _ => inv He2 end;
        match goal with Hb2 : bind_parameter_temps _ _ _ = Some _ |- _ =>
          cbn [fn_params fn_temps SC.f_find_wall_collisions create_undef_temps bind_parameter_temps] in Hb2; discriminate Hb2 end].
Qed.

Theorem op_find_floor_from_list_writes_only :
  forall ge (P : block -> Z -> Prop) m sn sx sy sz v_ph t m' vres,
    (forall b0 o0, v_ph = Vptr b0 o0 -> forall o, ~ P b0 o) ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_floor_from_list)
      [sn; sx; sy; sz; v_ph] t m' vres ->
    t = E0 /\ Mem.unchanged_on P m m'.
Proof.
  intros ge P m sn sx sy sz v_ph t m' vres Hforb Hfc; inv Hfc.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  cbn [fn_vars SC.f_find_floor_from_list] in *;
    match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [fn_params fn_temps SC.f_find_floor_from_list create_undef_temps bind_parameter_temps] in Hb; inv Hb end.
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body SC.f_find_floor_from_list) _ _ _ _ |- _ =>
    eapply (exec_stmt_writes_only _ [] [SC._pheight] [] P) in Hx;
      [destruct Hx as (-> & Hu & _) | intros ? ? ? [] | intros ? ? [] | | intros ? ? [] | vm_compute; reflexivity] end.
  - match goal with Hf : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
      cbn [blocks_of_env empty_env PTree.elements] in Hf; inv Hf end; split; [reflexivity | exact Hu].
  - intros id b0 o0 [<- | []] Hl o; rewrite PTree.gss in Hl; inv Hl; exact (Hforb _ _ eq_refl o).
Qed.

Theorem op_find_floor_writes_only :
  forall lp m xPos yPos zPos b_pf o_pf t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_floor)
      [xPos; yPos; zPos; Vptr b_pf o_pf] t m' vres ->
    t = E0 /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pf /\
      (forall id, Genv.find_symbol (globalenv lp) id = Some b ->
         id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible)) m m'.
Proof.
  intros lp m xPos yPos zPos b_pf o_pf t m' vres Hcore Hfc.
  destruct (JRBLinkCore.jrb_core_resolves_find_floor_from_list lp Hcore) as (b_fl & Hsym_fl & Hfd_fl); clear Hcore.
  inv Hfc; match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [fn_params fn_temps SC.f_find_floor create_undef_temps bind_parameter_temps] in Hb; inv Hb end.
  assert (Hinv_e : forall id b ty, empty_env ! id = Some (b, ty) -> ~ Mem.valid_block m b)
    by (intros ? ? ? Hge; rewrite PTree.gempty in Hge; discriminate Hge).
  match goal with Hal : alloc_variables _ _ _ _ ?e1 ?m1 |- _ =>
    assert (Hal_copy : alloc_variables (globalenv lp) empty_env m (fn_vars SC.f_find_floor) e1 m1) by exact Hal;
    cbn [fn_vars SC.f_find_floor] in Hal;
    inv Hal; match goal with Hal2 : alloc_variables _ _ _ _ _ _ |- _ => inv Hal2;
      match goal with Hal3 : alloc_variables _ _ _ nil _ _ |- _ => inv Hal3 end end end.
  lazymatch goal with
  | Ha1 : Mem.alloc m _ _ = (?ma1, ?b_ht),
    Ha2 : Mem.alloc ?ma1 _ _ = (?ma2, ?b_dh) |- _ =>
    assert (Hfr1 : ~ Mem.valid_block m b_ht) by (eapply Mem.fresh_block_alloc; exact Ha1);
    assert (Hfr2 : ~ Mem.valid_block m b_dh) by (intros Hv; eapply Mem.fresh_block_alloc; [exact Ha2 | eapply Mem.valid_block_alloc; [exact Ha1 | exact Hv]]) end.
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body SC.f_find_floor) _ _ _ _ |- _ =>
    eapply (exec_stmt_writes_only _
              [SC._dynamicHeight; SC._height;
               SC._gNumCalls; SC._gNumFindFloorMisses; SC._gFindFloorIncludeSurfaceIntangible]
              [SC._pfloor] [(SC._find_floor_from_list, 4%nat)]
              (fun b _ => Mem.valid_block m b /\ b <> b_pf /\
                 (forall id, Genv.find_symbol (globalenv lp) id = Some b ->
                    id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible))) in Hx;
      [destruct Hx as (-> & Hu & _) | | | | | vm_compute; reflexivity] end.
  - split; [reflexivity | eapply alloc_free_fresh_unchanged_list; eassumption].
  - intros id blk0 ty0 Hin Hl o [Hvb _];
      destruct Hin as [<- | [<- | [<- | [<- | [<- | []]]]]];
      repeat (first [rewrite PTree.gss in Hl; inv Hl; first [exact (Hfr1 Hvb) | exact (Hfr2 Hvb)] | rewrite PTree.gso in Hl by (intro H_; discriminate H_) | rewrite PTree.gempty in Hl; discriminate Hl]).
  - intros id blk0 Hin Hl Hs o [_ [_ Hglb]];
      destruct Hin as [<- | [<- | [<- | [<- | [<- | []]]]]];
      [rewrite PTree.gss in Hl; discriminate Hl
      | rewrite PTree.gso in Hl by (intro H_; discriminate H_); rewrite PTree.gss in Hl; discriminate Hl
      | destruct (Hglb _ Hs) as (Hg1 & _); exact (Hg1 eq_refl)
      | destruct (Hglb _ Hs) as (_ & Hg2 & _); exact (Hg2 eq_refl)
      | destruct (Hglb _ Hs) as (_ & _ & Hg3); exact (Hg3 eq_refl)].
  - intros id blk0 o0 [<- | []] Hl o [_ [Hne _]]; rewrite PTree.gss in Hl; inv Hl; exact (Hne eq_refl).
  - intros fid idx [Heq | []]; inv Heq; split;
      [repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gempty |].
    intros blk fd m0 args varg t0 m0' vr Hs Hf Hnth Hforb Hc.
    rewrite Hsym_fl in Hs; inv Hs; rewrite Genv.find_funct_find_funct_ptr in Hfd_fl; rewrite Hfd_fl in Hf; inv Hf.
    destruct args as [| v0 [| v1 [| v2 [| v3 [| v4 [| ? ?]]]]]]; cbn [nth_error] in Hnth;
      try (discriminate Hnth);
      try (inv Hc; match goal with He2 : function_entry2 _ _ _ _ _ _ _ |- _ => inv He2 end;
           match goal with Hb2 : bind_parameter_temps _ _ _ = Some _ |- _ =>
             cbn [fn_params fn_temps SC.f_find_floor_from_list create_undef_temps bind_parameter_temps] in Hb2; discriminate Hb2 end).
    inv Hnth; exact (op_find_floor_from_list_writes_only _ _ _ _ _ _ _ _ _ _ _ Hforb Hc).
Qed.

Theorem op_find_ceil_from_list_writes_only :
  forall ge (P : block -> Z -> Prop) m sn sx sy sz v_ph t m' vres,
    (forall b0 o0, v_ph = Vptr b0 o0 -> forall o, ~ P b0 o) ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_ceil_from_list)
      [sn; sx; sy; sz; v_ph] t m' vres ->
    t = E0 /\ Mem.unchanged_on P m m'.
Proof.
  intros ge P m sn sx sy sz v_ph t m' vres Hforb Hfc; inv Hfc.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  cbn [fn_vars SC.f_find_ceil_from_list] in *;
    match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [fn_params fn_temps SC.f_find_ceil_from_list create_undef_temps bind_parameter_temps] in Hb; inv Hb end.
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body SC.f_find_ceil_from_list) _ _ _ _ |- _ =>
    eapply (exec_stmt_writes_only _ [] [SC._pheight] [] P) in Hx;
      [destruct Hx as (-> & Hu & _) | intros ? ? ? [] | intros ? ? [] | | intros ? ? [] | vm_compute; reflexivity] end.
  - match goal with Hf : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
      cbn [blocks_of_env empty_env PTree.elements] in Hf; inv Hf end; split; [reflexivity | exact Hu].
  - intros id b0 o0 [<- | []] Hl o; rewrite PTree.gss in Hl; inv Hl; exact (Hforb _ _ eq_refl o).
Qed.

Theorem op_find_ceil_writes_only :
  forall lp m xPos yPos zPos b_pc o_pc t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_ceil)
      [xPos; yPos; zPos; Vptr b_pc o_pc] t m' vres ->
    t = E0 /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pc /\
      (forall id, Genv.find_symbol (globalenv lp) id = Some b -> id <> SC._gNumCalls)) m m'.
Proof.
  intros lp m xPos yPos zPos b_pc o_pc t m' vres Hcore Hfc.
  destruct (JRBLinkCore.jrb_core_resolves_find_ceil_from_list lp Hcore) as (b_cl & Hsym_cl & Hfd_cl); clear Hcore.
  inv Hfc; match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [fn_params fn_temps SC.f_find_ceil create_undef_temps bind_parameter_temps] in Hb; inv Hb end.
  assert (Hinv_e : forall id b ty, empty_env ! id = Some (b, ty) -> ~ Mem.valid_block m b)
    by (intros ? ? ? Hge; rewrite PTree.gempty in Hge; discriminate Hge).
  match goal with Hal : alloc_variables _ _ _ _ ?e1 ?m1 |- _ =>
    assert (Hal_copy : alloc_variables (globalenv lp) empty_env m (fn_vars SC.f_find_ceil) e1 m1) by exact Hal;
    cbn [fn_vars SC.f_find_ceil] in Hal;
    inv Hal; match goal with Hal2 : alloc_variables _ _ _ _ _ _ |- _ => inv Hal2;
      match goal with Hal3 : alloc_variables _ _ _ nil _ _ |- _ => inv Hal3 end end end.
  lazymatch goal with
  | Ha1 : Mem.alloc m _ _ = (?ma1, ?b_ht),
    Ha2 : Mem.alloc ?ma1 _ _ = (?ma2, ?b_dh) |- _ =>
    assert (Hfr1 : ~ Mem.valid_block m b_ht) by (eapply Mem.fresh_block_alloc; exact Ha1);
    assert (Hfr2 : ~ Mem.valid_block m b_dh) by (intros Hv; eapply Mem.fresh_block_alloc; [exact Ha2 | eapply Mem.valid_block_alloc; [exact Ha1 | exact Hv]]) end.
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body SC.f_find_ceil) _ _ _ _ |- _ =>
    eapply (exec_stmt_writes_only _ [SC._dynamicHeight; SC._height; SC._gNumCalls]
              [SC._pceil] [(SC._find_ceil_from_list, 4%nat)]
              (fun b _ => Mem.valid_block m b /\ b <> b_pc /\
                 (forall id, Genv.find_symbol (globalenv lp) id = Some b -> id <> SC._gNumCalls))) in Hx;
      [destruct Hx as (-> & Hu & _) | | | | | vm_compute; reflexivity] end.
  - split; [reflexivity | eapply alloc_free_fresh_unchanged_list; eassumption].
  - intros id blk0 ty0 Hin Hl o [Hvb _];
      destruct Hin as [<- | [<- | [<- | []]]];
      repeat (first [rewrite PTree.gss in Hl; inv Hl; first [exact (Hfr1 Hvb) | exact (Hfr2 Hvb)] | rewrite PTree.gso in Hl by (intro H_; discriminate H_) | rewrite PTree.gempty in Hl; discriminate Hl]).
  - intros id blk0 Hin Hl Hs o [_ [_ Hglb]];
      destruct Hin as [<- | [<- | [<- | []]]];
      [rewrite PTree.gss in Hl; discriminate Hl
      | rewrite PTree.gso in Hl by (intro H_; discriminate H_); rewrite PTree.gss in Hl; discriminate Hl
      | exact (Hglb _ Hs eq_refl)].
  - intros id blk0 o0 [<- | []] Hl o [_ [Hne _]]; rewrite PTree.gss in Hl; inv Hl; exact (Hne eq_refl).
  - intros fid idx [Heq | []]; inv Heq; split;
      [repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gempty |].
    intros blk fd m0 args varg t0 m0' vr Hs Hf Hnth Hforb Hc.
    rewrite Hsym_cl in Hs; inv Hs; rewrite Genv.find_funct_find_funct_ptr in Hfd_cl; rewrite Hfd_cl in Hf; inv Hf.
    destruct args as [| v0 [| v1 [| v2 [| v3 [| v4 [| ? ?]]]]]]; cbn [nth_error] in Hnth;
      try (discriminate Hnth);
      try (inv Hc; match goal with He2 : function_entry2 _ _ _ _ _ _ _ |- _ => inv He2 end;
           match goal with Hb2 : bind_parameter_temps _ _ _ = Some _ |- _ =>
             cbn [fn_params fn_temps SC.f_find_ceil_from_list create_undef_temps bind_parameter_temps] in Hb2; discriminate Hb2 end).
    inv Hnth; exact (op_find_ceil_from_list_writes_only _ _ _ _ _ _ _ _ _ _ _ Hforb Hc).
Qed.


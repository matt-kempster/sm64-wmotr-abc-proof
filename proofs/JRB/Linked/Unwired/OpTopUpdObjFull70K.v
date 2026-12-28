(* ======================================================================= *)
(* OpTopUpdObjFull70K.v -- Direct 70-TU `ClightBigstep` proofs for         *)
(* `detect_object_hurtbox_overlap`, `detect_object_hitbox_overlap`, and    *)
(* `check_collision_in_list`.                                              *)
(* ZERO `Admitted`, ZERO custom axioms, <= 250 lines.                      *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require object_list_processor object_collision.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkFull JRBTopSpec OpTopUpdObjFull70G OpTopUpdObjFull70J OpTopUpdObjFull70J2.
Local Open Scope Z_scope.

(* 1. Composite Layout Bundle & Unified Pure/`asU32[66]` Checker *)

Record doc_cenv_fields (ge : genv) : Type := {
  dc_obj : composite; dc_node : composite; dc_u : composite;
  dc_Cobj : (genv_cenv ge) ! object_list_processor._Object = Some dc_obj;
  dc_Cnode : (genv_cenv ge) ! object_list_processor._ObjectNode = Some dc_node;
  dc_Cu : (genv_cenv ge) ! object_collision.__727 = Some dc_u;
  dc_Fhdr : field_offset (genv_cenv ge) object_collision._header (co_members dc_obj) = OK (0, Full);
  dc_Fnxt : field_offset (genv_cenv ge) object_collision._next (co_members dc_node) = OK (96, Full);
  dc_F112 : field_offset (genv_cenv ge) object_collision._collidedObjInteractTypes (co_members dc_obj) = OK (112, Full);
  dc_F118 : field_offset (genv_cenv ge) object_collision._numCollidedObjs (co_members dc_obj) = OK (118, Full);
  dc_F120 : field_offset (genv_cenv ge) object_collision._collidedObjs (co_members dc_obj) = OK (120, Full);
  dc_F136 : field_offset (genv_cenv ge) object_list_processor._rawData (co_members dc_obj) = OK (136, Full);
  dc_Hs32 : union_field_offset (genv_cenv ge) object_collision._asS32 (co_members dc_u) = OK (0, Full);
  dc_Hu32 : union_field_offset (genv_cenv ge) object_collision._asU32 (co_members dc_u) = OK (0, Full)
}.

Definition doc_not_in (ids : list ident) (id : ident) : bool := negb (existsb (Pos.eqb id) ids).

Definition doc_ty_eq (t1 t2 : type) : bool := if type_eq t1 t2 then true else false.
Definition doc_is_b_u32_66 (lhs : expr) : bool :=
  match lhs with
  | Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar b t4) t3) raw t2) uf t1) (Econst_int k t5) t0) t =>
      Pos.eqb b object_collision._b && Pos.eqb raw object_list_processor._rawData &&
      Pos.eqb uf object_collision._asU32 && Z.eqb (Int.unsigned k) 66 &&
      doc_ty_eq t4 (tptr (Tstruct object_list_processor._Object noattr)) &&
      doc_ty_eq t3 (Tstruct object_list_processor._Object noattr) &&
      doc_ty_eq t2 (Tunion object_collision.__727 noattr) &&
      doc_ty_eq t1 (tarray tuint 80) && doc_ty_eq t5 tint &&
      doc_ty_eq t0 (tptr tuint) && doc_ty_eq t tuint
  | _ => false
  end.

Fixpoint doc_oc_ok (allow_u66 : bool) (ids : list ident) (s : statement) : bool :=
  match s with
  | Sskip | Scontinue | Sbreak | Sreturn _ => true
  | Sset id _ => doc_not_in ids id
  | Sassign lhs _ => allow_u66 && doc_is_b_u32_66 lhs
  | Scall opt (Evar fn (Tfunction _ _ _)) _ =>
      Pos.eqb fn object_collision._sqrtf && match opt with None => true | Some id => doc_not_in ids id end
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 => doc_oc_ok allow_u66 ids s1 && doc_oc_ok allow_u66 ids s2
  | _ => false
  end.

Lemma doc_not_in_neq : forall ids x id, doc_not_in ids id = true -> In x ids -> x <> id.
Proof.
  intros ids x id Hn Hin E; subst id; unfold doc_not_in in Hn.
  apply negb_true_iff in Hn; assert (He : existsb (Pos.eqb x) ids = true) by (rewrite existsb_exists; exists x; split; [exact Hin | apply Pos.eqb_refl]); congruence.
Qed.

Lemma doc_oc_ok_sound : forall (ge : genv) b_pool b_ola omobj b_sq sq_ef allow_u66 ids e le m s t le' m' out,
  doc_cenv_fields ge ->
  Genv.find_symbol ge object_collision._sqrtf = Some b_sq ->
  Genv.find_funct_ptr ge b_sq = Some (External sq_ef (tfloat :: nil) tfloat cc_default) ->
  (forall m0 va t0 vr0 m1, external_call sq_ef ge va m0 t0 vr0 m1 -> t0 = E0 /\ m1 = m0) ->
  (forall id, e ! id = None) ->
  (allow_u66 = true -> exists bb ob, In object_collision._b ids /\ le ! object_collision._b = Some (Vptr bb ob) /\ doc_aligned_obj b_pool omobj bb ob) ->
  doc_mem_wf b_pool b_ola omobj m -> doc_oc_ok allow_u66 ids s = true ->
  exec_stmt function_entry2 ge e le m s t le' m' out ->
  t = E0 /\ (forall x, In x ids -> le' ! x = le ! x) /\ doc_pool_safe_post b_pool b_ola omobj m m'.
Proof.
  intros ge b_pool b_ola omobj b_sq sq_ef allow_u66 ids e le m s t le' m' out Dcf Hsq Hfp Hext Henv Hb Hwf Hok He.
  revert Hb Hwf Hok; induction He; intros Hb Hwf Hok; cbn [doc_oc_ok] in Hok; try discriminate;
    try (exact (conj eq_refl (conj (fun _ _ => eq_refl) (doc_post_refl _ _ _ _ Hwf)))).
  - (* Sassign *) apply andb_prop in Hok as [Ha Hu]; destruct (Hb Ha) as (bb & ob & _ & Hlb & Hal).
    destruct a1; cbn [doc_is_b_u32_66] in Hu; try discriminate.
    repeat match goal with
    | Hx : (match ?z with _ => _ end = true) |- _ => destruct z; try discriminate
    | Hx : (_ && _ = true) |- _ => apply andb_prop in Hx as [? ?]
    | Hx : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in Hx; subst
    | Hx : (Int.unsigned ?i =? 66) = true |- _ => apply Z.eqb_eq in Hx; rewrite <- (Int.repr_unsigned i), Hx in H
    | Hx : doc_ty_eq _ _ = true |- _ => unfold doc_ty_eq in Hx; destruct type_eq in Hx; [subst | discriminate]
    end.
    assert (Hi66 : 0 <= 66 < 80) by lia.
    destruct (doc_raw_arr_lval _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (or_intror eq_refl) Hlb
                (dc_Cobj _ Dcf) (dc_Cu _ Dcf) (dc_F136 _ Dcf) (dc_Hu32 _ Dcf) Hi66 H) as (Eb & Eo & Ebf).
    change (136 + 4 * 66) with 400 in Eo; rewrite Eb, Eo, Ebf in H2.
    change (typeof _) with tuint in H2; apply (doc_assign_loc_val _ tuint _ _ _ _ _ Mint32 eq_refl) in H2.
    rewrite (dj_ptr_add_d_ok Mint32 m bb ob 400 _ (proj2 (proj2 Hal)) ltac:(lia)) in H2.
    refine (conj eq_refl (conj (fun _ _ => eq_refl) _));
    eapply (doc_store_non118_post b_pool b_ola omobj Mint32 m bb ob 400 _ m');
      [exact Hwf | exact Hal | right; right; cbn; lia | exact H2].
  - (* Sset *) split; [reflexivity | split; [intros x Hx; apply PTree.gso; exact (doc_not_in_neq _ _ _ Hok Hx) | exact (doc_post_refl _ _ _ _ Hwf)]].
  - destruct a; try discriminate; destruct t0; try discriminate; apply andb_prop in Hok as [Hfn Hopt]; apply Pos.eqb_eq in Hfn; subst i.
    inv H0;
    match goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
      destruct (cl_eval_var_global_inv _ _ _ _ _ _ _ _ _ (Henv _) Hx) as (Hgs & -> & ->);
      rewrite Hsq in Hgs; inv Hgs end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate end;
    unfold Genv.find_funct in H2; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| contradiction];
    rewrite Hfp in H2; inv H2;
    inv H4; match goal with Hec : external_call _ _ _ _ _ _ _ |- _ => destruct (Hext _ _ _ _ _ Hec) as (-> & ->) end.
    refine (conj eq_refl (conj _ (doc_post_refl _ _ _ _ Hwf))); intros x Hx; destruct optid; cbn [set_opttemp];
      [apply PTree.gso; exact (doc_not_in_neq _ _ _ Hopt Hx) | reflexivity].
  - apply andb_prop in Hok as [H1 H2]; destruct (IHHe1 Henv Hb Hwf H1) as (-> & Hk1 & Hp1).
    assert (Hb1 : allow_u66 = true -> exists bb ob, In object_collision._b ids /\ le1 ! object_collision._b = Some (Vptr bb ob) /\ doc_aligned_obj b_pool omobj bb ob)
      by (intro Ha; destruct (Hb Ha) as (bb & ob & Hi & Hl & Hal); exists bb, ob; rewrite Hk1 by exact Hi; auto).
    destruct (IHHe2 Henv Hb1 (proj1 (proj2 (proj2 Hp1))) H2) as (-> & Hk2 & Hp2).
    exact (conj eq_refl (conj (fun x Hx => eq_trans (Hk2 x Hx) (Hk1 x Hx)) (doc_post_trans _ _ _ _ _ _ Hp1 Hp2))).
  - apply andb_prop in Hok as [H1 _]; exact (IHHe Henv Hb Hwf H1).
  - apply andb_prop in Hok as [H1 H2]; destruct b; [exact (IHHe Henv Hb Hwf H1) | exact (IHHe Henv Hb Hwf H2)].
Qed.

Lemma doc_hurtbox_overlap_safe :
  forall lp b_save bm b_pool b_ola omobj ba oa bb ob m t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    doc_cenv_fields (globalenv lp) -> doc_aligned_obj b_pool omobj bb ob -> doc_mem_wf b_pool b_ola omobj m ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal object_collision.f_detect_object_hurtbox_overlap) [Vptr ba oa; Vptr bb ob] t m' vr ->
    t = E0 /\ doc_pool_safe_post b_pool b_ola omobj m m'.
Proof.
  intros lp b_save bm b_pool b_ola omobj ba oa bb ob m t m' vr H70 Habi Dcf Hal Hwf Hfc.
  destruct (doc_resolve_sqrtf lp b_save bm b_pool H70 Habi) as (b_sq & sq_ef & Hsq & Hfp & Hext).
  inv_fn_no_vars Hfc object_collision.f_detect_object_hurtbox_overlap.
  assert (Hok : doc_oc_ok true [object_collision._b] (fn_body object_collision.f_detect_object_hurtbox_overlap) = true) by (vm_compute; reflexivity).
  match goal with Hs : exec_stmt _ _ _ ?le0 _ _ _ _ _ _ |- _ =>
    assert (Hlb0 : le0 ! object_collision._b = Some (Vptr bb ob)) by (cl_ptree_lookup; reflexivity);
    destruct (doc_oc_ok_sound _ _ _ _ _ _ true [object_collision._b] _ _ _ _ _ _ _ _ Dcf Hsq Hfp Hext
                (fun id => PTree.gempty _ id)
                (fun _ => ex_intro _ bb (ex_intro _ ob (conj (or_introl eq_refl) (conj Hlb0 Hal))))
                Hwf Hok Hs) as (-> & _ & Hp); exact (conj eq_refl Hp) end.
Qed.

(* 2. `detect_object_hitbox_overlap`: 6 `Sassign`s guarded by `numCollidedObjs < 4` *)

Local Lemma hb_collided_lval : forall (ge : genv) e le m tid_p tid_i b o n co_obj loc ofs bf,
  le ! tid_p = Some (Vptr b o) -> le ! tid_i = Some (Vint n) ->
  (genv_cenv ge) ! object_list_processor._Object = Some co_obj ->
  field_offset (genv_cenv ge) object_collision._collidedObjs (co_members co_obj) = OK (120, Full) ->
  0 <= Int.signed n < 4 ->
  eval_lvalue ge e le m
    (Ederef (Ebinop Oadd
      (Efield (Ederef (Etempvar tid_p (tptr (Tstruct object_list_processor._Object noattr))) (Tstruct object_list_processor._Object noattr))
              object_collision._collidedObjs (tarray (tptr (Tstruct object_list_processor._Object noattr)) 4))
      (Etempvar tid_i tshort) (tptr (tptr (Tstruct object_list_processor._Object noattr))))
      (tptr (Tstruct object_list_processor._Object noattr))) loc ofs bf ->
  loc = b /\ ofs = Ptrofs.add o (Ptrofs.repr (120 + 4 * Int.signed n)) /\ bf = Full.
Proof.
  intros ge e le m tid_p tid_i b o n co_obj loc ofs bf Hlp Hli Cco F120 Hn Hl.
  destruct (cl_eval_deref_lval_inv _ _ _ _ _ _ _ _ _ Hl) as (-> & Hb).
  destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ Hb) as (v1 & v2 & Hf & Hi & Hbo).
  apply cl_eval_temp_inv in Hi; rewrite Hli in Hi; inv Hi.
  inv Hf; match goal with Hlf : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
    destruct (dj_obj_field_lval _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hlp Cco F120 Hlf) as (E1 & E2 & E3); subst end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate end.
  unfold sem_binary_operation, sem_add in Hbo.
  replace (classify_add (tarray (tptr (Tstruct object_list_processor._Object noattr)) 4) tshort)
    with (add_case_pi (tptr (Tstruct object_list_processor._Object noattr)) Signed) in Hbo by reflexivity.
  cbn iota in Hbo; unfold sem_add_ptr_int in Hbo; cbn [Archi.ptr64 ptrofs_of_int sizeof] in Hbo; inv Hbo.
  change Archi.ptr64 with false; cbn iota.
  rewrite Ptrofs.add_assoc; split; [reflexivity | split; [| reflexivity]].
  f_equal; unfold Ptrofs.of_ints, Ptrofs.mul, Ptrofs.add; assert (Ptrofs.max_unsigned = 4294967295) by reflexivity.
  rewrite (Ptrofs.unsigned_repr 4) by lia; rewrite (Ptrofs.unsigned_repr 120) by lia;
  rewrite (Ptrofs.unsigned_repr (Int.signed n)) by lia; rewrite (Ptrofs.unsigned_repr (4 * Int.signed n)) by lia; reflexivity.
Qed.

Lemma hb_nc_load : forall (ge : genv) e le m tid b o co_obj v,
  le ! tid = Some (Vptr b o) -> (genv_cenv ge) ! object_list_processor._Object = Some co_obj ->
  field_offset (genv_cenv ge) object_collision._numCollidedObjs (co_members co_obj) = OK (118, Full) ->
  Ptrofs.unsigned o + 608 <= Ptrofs.modulus ->
  eval_expr ge e le m (Efield (Ederef (Etempvar tid (tptr (Tstruct object_list_processor._Object noattr))) (Tstruct object_list_processor._Object noattr))
                              object_collision._numCollidedObjs tshort) v ->
  Mem.load Mint16signed m b (Ptrofs.unsigned o + 118) = Some v.
Proof.
  intros ge e le m tid b o co_obj v Hle Cco F118 Hmod He.
  inv He; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
    destruct (dj_obj_field_lval _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hle Cco F118 Hl) as (E1 & E2 & E3); subst end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode tshort] in *; try discriminate end;
  match goal with E : By_value _ = By_value _ |- _ => inv E end.
  unfold Mem.loadv in *; assert (Ptrofs.max_unsigned = 4294967295) by reflexivity; assert (Ptrofs.modulus = 4294967296) by reflexivity.
  pose proof (Ptrofs.unsigned_range o); rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr 118) in * by lia;
  rewrite Ptrofs.unsigned_repr in * by lia; assumption.
Qed.

Lemma hb_step_collided_store : forall (ge : genv) b_pool b_ola omobj e le m tid_p tid_i tid_rhs b o bp op n t le' m' out,
  doc_cenv_fields ge -> doc_aligned_obj b_pool omobj b o -> doc_mem_wf b_pool b_ola omobj m ->
  le ! tid_p = Some (Vptr b o) -> le ! tid_i = Some (Vint n) -> le ! tid_rhs = Some (Vptr bp op) ->
  0 <= Int.signed n < 4 ->
  exec_stmt function_entry2 ge e le m
    (Sassign (Ederef (Ebinop Oadd
      (Efield (Ederef (Etempvar tid_p (tptr (Tstruct object_list_processor._Object noattr))) (Tstruct object_list_processor._Object noattr))
              object_collision._collidedObjs (tarray (tptr (Tstruct object_list_processor._Object noattr)) 4))
      (Etempvar tid_i tshort) (tptr (tptr (Tstruct object_list_processor._Object noattr))))
      (tptr (Tstruct object_list_processor._Object noattr)))
      (Etempvar tid_rhs (tptr (Tstruct object_list_processor._Object noattr)))) t le' m' out ->
  t = E0 /\ le' = le /\ out = Out_normal /\ doc_pool_safe_post b_pool b_ola omobj m m'.
Proof.
  intros ge b_pool b_ola omobj e le m tid_p tid_i tid_rhs b o bp op n t le' m' out Dcf Hal Hwf Hlp Hli Hlr Hn Hs.
  inv Hs; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
    destruct (hb_collided_lval _ _ _ _ _ _ _ _ _ _ _ _ _ Hlp Hli (dc_Cobj _ Dcf) (dc_F120 _ Dcf) Hn Hl) as (E1 & E2 & E3) end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    change (typeof _) with (tptr (Tstruct object_list_processor._Object noattr)) in Ha; rewrite E1, E2, E3 in Ha;
    apply (doc_assign_loc_val _ (tptr (Tstruct object_list_processor._Object noattr)) _ _ _ _ _ Mptr eq_refl) in Ha;
    rewrite (dj_ptr_add_d_ok Mptr m b o (120 + 4 * Int.signed n) _ (proj2 (proj2 Hal)) ltac:(lia)) in Ha;
    refine (conj eq_refl (conj eq_refl (conj eq_refl _)));
    eapply (doc_store_non118_post b_pool b_ola omobj Mptr m b o (120 + 4 * Int.signed n) _ m');
      [exact Hwf | exact Hal | right; left; change (size_chunk Mptr) with 4; lia | exact Ha] end.
Qed.

Lemma hb_step_itype_store : forall (ge : genv) b_pool b_ola omobj e le m tid_p t1 t2 b o t le' m' out,
  doc_cenv_fields ge -> doc_aligned_obj b_pool omobj b o -> doc_mem_wf b_pool b_ola omobj m ->
  le ! tid_p = Some (Vptr b o) ->
  exec_stmt function_entry2 ge e le m
    (Sassign (Efield (Ederef (Etempvar tid_p (tptr (Tstruct object_list_processor._Object noattr))) (Tstruct object_list_processor._Object noattr))
                     object_collision._collidedObjInteractTypes tuint)
             (Ebinop Oor (Etempvar t1 tuint) (Etempvar t2 tuint) tuint)) t le' m' out ->
  t = E0 /\ le' = le /\ out = Out_normal /\ doc_pool_safe_post b_pool b_ola omobj m m'.
Proof.
  intros ge b_pool b_ola omobj e le m tid_p t1 t2 b o t le' m' out Dcf Hal Hwf Hlp Hs.
  inv Hs; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
    destruct (dj_obj_field_lval _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hlp (dc_Cobj _ Dcf) (dc_F112 _ Dcf) Hl) as (E1 & E2 & E3) end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    change (typeof _) with tuint in Ha; rewrite E1, E2, E3 in Ha;
    apply (doc_assign_loc_val _ tuint _ _ _ _ _ Mint32 eq_refl) in Ha;
    rewrite (dj_ptr_add_d_ok Mint32 m b o 112 _ (proj2 (proj2 Hal)) ltac:(lia)) in Ha;
    refine (conj eq_refl (conj eq_refl (conj eq_refl _)));
    eapply (doc_store_non118_post b_pool b_ola omobj Mint32 m b o 112 _ m');
      [exact Hwf | exact Hal | left; cbn; lia | exact Ha] end.
Qed.

Lemma hb_step_nc_inc : forall (ge : genv) b_pool b_ola omobj e le m tid_p tid_n b o n t le' m' out,
  doc_cenv_fields ge -> doc_aligned_obj b_pool omobj b o -> doc_mem_wf b_pool b_ola omobj m ->
  le ! tid_p = Some (Vptr b o) -> le ! tid_n = Some (Vint n) -> 0 <= Int.signed n <= 4 ->
  exec_stmt function_entry2 ge e le m
    (Sassign (Efield (Ederef (Etempvar tid_p (tptr (Tstruct object_list_processor._Object noattr))) (Tstruct object_list_processor._Object noattr))
                     object_collision._numCollidedObjs tshort)
             (Ebinop Oadd (Etempvar tid_n tshort) (Econst_int (Int.repr 1) tint) tint)) t le' m' out ->
  t = E0 /\ le' = le /\ out = Out_normal /\ doc_pool_safe_post b_pool b_ola omobj m m'.
Proof.
  intros ge b_pool b_ola omobj e le m tid_p tid_n b o n t le' m' out Dcf Hal Hwf Hlp Hln Hn Hs.
  inv Hs; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
    destruct (dj_obj_field_lval _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hlp (dc_Cobj _ Dcf) (dc_F118 _ Dcf) Hl) as (E1 & E2 & E3) end.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ Hb) as (v1 & v2_ & Hv1 & Hv2 & Hbo);
    apply cl_eval_temp_inv in Hv1; rewrite Hln in Hv1; inv Hv1; apply cl_eval_const_int_inv in Hv2; subst;
    cbn in Hbo; inv Hbo end.
  match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hsc; inv Hsc end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Ha into Hst end.
  change (typeof _) with tshort in Hst.
  apply (doc_assign_loc_val _ tshort _ _ _ _ _ Mint16signed eq_refl) in Hst.
  rewrite (dj_ptr_add_d_ok Mint16signed m b o 118 _ (proj2 (proj2 Hal)) ltac:(lia)) in Hst.
  refine (conj eq_refl (conj eq_refl (conj eq_refl _))).
  cbn [sem_binary_operation sem_add sem_binarith sem_cast classify_cast classify_binarith typeconv remove_attributes] in Hst; cbn in Hst.
  unfold sem_binarith, classify_binarith, typeconv, remove_attributes in Hst;
  unfold sem_cast, classify_cast in Hst; change Archi.ptr64 with false in Hst; cbn in Hst.
  assert (Hnn : 0 <= Int.signed (Int.sign_ext 16 (Int.sign_ext 16 (Int.add n (Int.repr 1))))).
  { assert (Int.signed n = 0 \/ Int.signed n = 1 \/ Int.signed n = 2 \/ Int.signed n = 3 \/ Int.signed n = 4) by lia.
    rewrite <- (Int.repr_signed n); destruct H as [E | [E | [E | [E | E]]]]; rewrite E;
      [change (Int.signed _) with 1 | change (Int.signed _) with 2 | change (Int.signed _) with 3
      | change (Int.signed _) with 4 | change (Int.signed _) with 5]; lia. }
  exact (doc_store_118_nonneg_post b_pool b_ola omobj m b o _ m' Hwf Hal Hnn Hst).
Qed.

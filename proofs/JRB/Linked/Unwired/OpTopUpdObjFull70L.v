(* OpTopUpdObjFull70L.v -- Direct 70-TU `ClightBigstep` proofs for Target 2b: *)
(* `doc_cenv_fields` discharge, `check_{player,pushable,destructive}_object_collision`, *)
(* and `op_full70_doc_preserves_pool_and_istat`. ZERO `Admitted`, <= 250 lines. *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require object_list_processor object_collision.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpTopPartitionAndObjsA OpTopPartitionAndObjsC OpTopUpdObjFull70A OpTopUpdObjFull70B OpTopUpdObjFull70E OpTopUpdObjFull70G OpTopUpdObjFull70J OpTopUpdObjFull70J2 OpTopUpdObjFull70K OpTopUpdObjFull70K2.
Local Open Scope Z_scope.

Fixpoint dl_only_norm (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ | Sassign _ _ | Scall _ _ _ => true
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 => dl_only_norm s1 && dl_only_norm s2
  | _ => false
  end.
Lemma dl_only_norm_sound : forall ge e le m s t le' m' out,
  dl_only_norm s = true -> exec_stmt function_entry2 ge e le m s t le' m' out -> out = Out_normal.
Proof.
  intros ge e le m s t le' m' out Hn He; revert Hn; induction He; intro Hn; cbn [dl_only_norm] in Hn; try discriminate; auto.
  - apply andb_prop in Hn as [_ H2]; exact (IHHe2 H2).
  - apply andb_prop in Hn as [H1 _]; exfalso; exact (H (IHHe H1)).
  - apply andb_prop in Hn as [H1 H2]; destruct b; auto.
Qed.
Lemma dl_seq_norm : forall ge e le m s1 s2 t le' m' out,
  dl_only_norm s1 = true -> exec_stmt function_entry2 ge e le m (Ssequence s1 s2) t le' m' out ->
  exists t1 t2 le1 m1, exec_stmt function_entry2 ge e le m s1 t1 le1 m1 Out_normal /\
    exec_stmt function_entry2 ge e le1 m1 s2 t2 le' m' out /\ t = t1 ** t2.
Proof. intros ge e le m s1 s2 t le' m' out Hn Hs; eapply dj_seq_norm; [exact Hs | intros; eapply dl_only_norm_sound; eassumption]. Qed.
Ltac dl_seq_no_br Hs := eapply dl_seq_norm in Hs; [destruct Hs as (? & ? & ? & ? & ? & ? & ->) | vm_compute; reflexivity].

(* 1. Discharging `doc_cenv_fields` from `jrb_linked_full_70` *)
Local Lemma dl_hdr_chk : forall (ce : composite_env),
  match ce ! object_list_processor._Object with
  | Some c => match field_offset ce object_collision._header (co_members c) with
              | OK (0, Full) => complete_members ce (co_members c) | _ => false end
  | None => false end = true ->
  exists c, ce ! object_list_processor._Object = Some c /\
    field_offset ce object_collision._header (co_members c) = OK (0, Full) /\
    complete_members ce (co_members c) = true.
Proof.
  intros ce H; destruct (ce ! object_list_processor._Object) as [c|] eqn:E; [| discriminate];
  destruct (field_offset ce object_collision._header (co_members c)) as [[d [|]]|] eqn:F; try discriminate;
  destruct d; try discriminate; exists c; auto.
Qed.
Local Lemma dl_u727_chk : forall (ce : composite_env),
  match ce ! object_collision.__727 with
  | Some c => match co_members c with Member_plain i1 _ :: Member_plain i2 _ :: _ =>
      Pos.eqb i1 object_collision._asU32 && Pos.eqb i2 object_collision._asS32 | _ => false end
  | None => false end = true ->
  exists c t1 t2 r, ce ! object_collision.__727 = Some c /\
    co_members c = Member_plain object_collision._asU32 t1 :: Member_plain object_collision._asS32 t2 :: r.
Proof.
  intros ce H; destruct (ce ! object_collision.__727) as [c|] eqn:E; [| discriminate];
  destruct (co_members c) as [| [i1 t1 | ? ? ?] [| [i2 t2 | ? ? ?] r]] eqn:Hm; try discriminate;
  apply andb_prop in H as [E1 E2]; apply Pos.eqb_eq in E1; apply Pos.eqb_eq in E2; subst; exists c, t1, t2, r; auto.
Qed.
Lemma doc_cenv_fields_ex : forall lp, jrb_linked_full_70 lp -> exists (_ : doc_cenv_fields (globalenv lp)), True.
Proof.
  intros lp H70.
  destruct (uo70_cenv_obj_ms_ext lp H70) as [(co_obj & Cobj & _ & F112 & _ & F118 & F120 & F136 & _ & _) _].
  destruct (uo70_cenv_object_layout lp H70) as [(co_node & Cnode & _ & Fnext & _) _].
  pose proof (po70_LO_oc lp H70) as Loc.
  destruct (dl_hdr_chk (prog_comp_env object_collision.prog) ltac:(vm_compute; reflexivity)) as (c0 & E0 & Fh0 & Hcm0).
  pose proof (linkorder_genv_cenv_extends lp _ _ _ Loc E0) as Ec0; rewrite Cobj in Ec0; inv Ec0.
  assert (Fhdr : field_offset (genv_cenv (globalenv lp)) object_collision._header (co_members c0) = OK (0, Full))
    by (rewrite (linkorder_field_offset_agree_ge lp _ _ _ Loc Hcm0); exact Fh0).
  destruct (dl_u727_chk (prog_comp_env object_collision.prog) ltac:(vm_compute; reflexivity)) as (cu & t1 & t2 & r & Eu & Hm).
  assert (Cu : (genv_cenv (globalenv lp)) ! object_collision.__727 = Some cu) by exact (linkorder_genv_cenv_extends lp _ _ _ Loc Eu).
  assert (Hz : forall n, n > 0 -> align 0 n = 0) by (intros n Hn; unfold align; rewrite Z.add_0_l, Z.div_small by lia; reflexivity).
  assert (Hs32 : union_field_offset (genv_cenv (globalenv lp)) object_collision._asS32 (co_members cu) = OK (0, Full)).
  { rewrite Hm; cbn [union_field_offset name_member].
    destruct (ident_eq object_collision._asS32 object_collision._asU32) as [He|]; [vm_compute in He; discriminate |].
    destruct (ident_eq object_collision._asS32 object_collision._asS32) as [_|Hn]; [| exfalso; exact (Hn eq_refl)].
    unfold layout_field; rewrite Hz by (unfold bitalignof; pose proof (alignof_pos (genv_cenv (globalenv lp)) t2); lia); reflexivity. }
  assert (Hu32 : union_field_offset (genv_cenv (globalenv lp)) object_collision._asU32 (co_members cu) = OK (0, Full)).
  { rewrite Hm; cbn [union_field_offset name_member].
    destruct (ident_eq object_collision._asU32 object_collision._asU32) as [_|Hn]; [| exfalso; exact (Hn eq_refl)].
    unfold layout_field; rewrite Hz by (unfold bitalignof; pose proof (alignof_pos (genv_cenv (globalenv lp)) t1); lia); reflexivity. }
  exact (ex_intro _ (Build_doc_cenv_fields _ c0 co_node cu Cobj Cnode Cu Fhdr Fnext F112 F118 F120 F136 Hs32 Hu32) I).
Qed.

(* 2. `gObjectLists` sentinel & call helpers *)
Lemma doc_cast_ptr_id : forall v t1 t2 m v', sem_cast v (tptr t1) (tptr t2) m = Some v' -> v' = v.
Proof. intros [] t1 t2 m v' H; cbv [sem_cast classify_cast typeconv remove_attributes tptr Archi.ptr64] in H; inv H; reflexivity. Qed.

Local Lemma doc_ptrofs_104 : forall k, 0 <= k < 16 ->
  Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 104) (Ptrofs.of_ints (Int.repr k))) = Ptrofs.repr (104 * k).
Proof.
  intros k Hk; rewrite Ptrofs.add_zero_l; unfold Ptrofs.of_ints, Ptrofs.mul.
  assert (Int.min_signed = -2147483648) by reflexivity; assert (Int.max_signed = 2147483647) by reflexivity.
  assert (Ptrofs.max_unsigned = 4294967295) by reflexivity.
  rewrite (Int.signed_repr k), (Ptrofs.unsigned_repr 104), (Ptrofs.unsigned_repr k) by lia; reflexivity.
Qed.

Lemma doc_node_add_k : forall (ge : genv) le m tid b_ola k v,
  sizeof (genv_cenv ge) (Tstruct object_list_processor._ObjectNode noattr) = 104 ->
  le ! tid = Some (Vptr b_ola Ptrofs.zero) -> 0 <= k < 16 ->
  eval_expr ge empty_env le m
    (Ebinop Oadd (Etempvar tid (tptr (Tstruct object_list_processor._ObjectNode noattr)))
                 (Econst_int (Int.repr k) tint) (tptr (Tstruct object_list_processor._ObjectNode noattr))) v ->
  v = Vptr b_ola (Ptrofs.repr (104 * k)).
Proof.
  intros ge le m tid b_ola k v Hsz Hle Hk He; destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ He) as (v1 & v2 & Hv1 & Hv2 & Hbo).
  apply cl_eval_temp_inv in Hv1; rewrite Hle in Hv1; inv Hv1; apply cl_eval_const_int_inv in Hv2; subst.
  unfold sem_binary_operation, sem_add in Hbo; cbn [typeof] in Hbo.
  replace (classify_add (tptr (Tstruct object_list_processor._ObjectNode noattr)) tint)
    with (add_case_pi (Tstruct object_list_processor._ObjectNode noattr) Signed) in Hbo by reflexivity.
  cbn iota in Hbo; unfold sem_add_ptr_int in Hbo; cbn [Archi.ptr64 ptrofs_of_int] in Hbo; rewrite Hsz in Hbo; inv Hbo.
  rewrite doc_ptrofs_104 by exact Hk; reflexivity.
Qed.

Lemma doc_node_next_load : forall (ge : genv) le m tid b_ola k co_node v,
  sizeof (genv_cenv ge) (Tstruct object_list_processor._ObjectNode noattr) = 104 ->
  (genv_cenv ge) ! object_list_processor._ObjectNode = Some co_node ->
  field_offset (genv_cenv ge) object_collision._next (co_members co_node) = OK (96, Full) ->
  le ! tid = Some (Vptr b_ola Ptrofs.zero) -> 0 <= k < 16 ->
  eval_expr ge empty_env le m
    (Efield (Ederef (Ebinop Oadd (Etempvar tid (tptr (Tstruct object_list_processor._ObjectNode noattr)))
                                 (Econst_int (Int.repr k) tint) (tptr (Tstruct object_list_processor._ObjectNode noattr)))
                    (Tstruct object_list_processor._ObjectNode noattr))
            object_collision._next (tptr (Tstruct object_list_processor._ObjectNode noattr))) v ->
  Mem.load Mptr m b_ola (104 * k + 96) = Some v.
Proof.
  intros ge le m tid b_ola k co_node v Hsz Cnd Fnxt Hle Hk He; inv He.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
    inv Hl; cbn [typeof] in *; try discriminate; match goal with E : Tstruct _ _ = Tstruct _ _ |- _ => inv E end end.
  rewrite Cnd in *; match goal with E : Some _ = Some _ |- _ => inv E end.
  rewrite Fnxt in *; match goal with E : OK _ = OK _ |- _ => inv E end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode tptr] in *; try discriminate end.
  match goal with E : By_value Mptr = By_value _ |- _ => inv E end.
  match goal with Hld : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
    inv Hld; match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv end;
    match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ => inv Hdr; cbn [typeof access_mode] in *; try discriminate end end.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => pose proof (doc_node_add_k _ _ _ _ _ _ _ Hsz Hle Hk Hb) as E_a; inv E_a end.
  unfold Mem.loadv in *; assert (Ptrofs.max_unsigned = 4294967295) by reflexivity; assert (Ptrofs.modulus = 4294967296) by reflexivity.
  match goal with Hl : Mem.load Mptr m b_ola _ = Some v |- _ =>
    change (Ptrofs.repr (match k with | 0 => 0 | Z.pos y' => Z.pos (y' + (y' + y'~0)~0~0)~0~0~0 | Z.neg y' => Z.neg (y' + (y' + y'~0)~0~0)~0~0~0 end)) with (Ptrofs.repr (104 * k)) in Hl;
    rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr (104 * k)), (Ptrofs.unsigned_repr 96), (Ptrofs.unsigned_repr (104 * k + 96)) in Hl by lia; exact Hl end.
Qed.

Local Lemma dl_deref_fun_inv : forall ty m b o v,
  access_mode ty = By_reference -> deref_loc ty m b o Full v -> v = Vptr b o.
Proof. intros ty m b o v Ha Hd; inv Hd; congruence. Qed.

Lemma doc_call_cil_same : forall lp b_save bm b_pool b_ola omobj b_cil le m ba oa k t le' m' out,
  jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
  doc_cenv_fields (globalenv lp) ->
  Genv.find_symbol (globalenv lp) object_collision._check_collision_in_list = Some b_cil ->
  Genv.find_funct (globalenv lp) (Vptr b_cil Ptrofs.zero) = Some (Internal object_collision.f_check_collision_in_list) ->
  doc_aligned_obj b_pool omobj ba oa -> doc_mem_wf b_pool b_ola omobj m -> 0 <= k < 16 ->
  forall tid_a tid_b tid_c,
    le ! tid_a = Some (Vptr ba oa) ->
    (forall vb, eval_expr (globalenv lp) empty_env le m (Ecast (Etempvar tid_b (tptr (Tstruct object_list_processor._ObjectNode noattr))) (tptr (Tstruct object_list_processor._Object noattr))) vb ->
       exists bb ob, vb = Vptr bb ob /\ doc_chain b_pool omobj m (b_ola, Ptrofs.repr (104 * k)) bb ob) ->
    le ! tid_c = Some (Vptr b_ola (Ptrofs.repr (104 * k))) ->
    exec_stmt function_entry2 (globalenv lp) empty_env le m
      (Scall None (Evar object_collision._check_collision_in_list (Tfunction [tptr (Tstruct object_list_processor._Object noattr); tptr (Tstruct object_list_processor._Object noattr); tptr (Tstruct object_list_processor._Object noattr)] tvoid cc_default))
        [Etempvar tid_a (tptr (Tstruct object_list_processor._Object noattr));
         Ecast (Etempvar tid_b (tptr (Tstruct object_list_processor._ObjectNode noattr))) (tptr (Tstruct object_list_processor._Object noattr));
         Etempvar tid_c (tptr (Tstruct object_list_processor._Object noattr))]) t le' m' out ->
    t = E0 /\ le' = le /\ out = Out_normal /\ doc_pool_safe_post b_pool b_ola omobj m m'.
Proof.
  intros lp b_save bm b_pool b_ola omobj b_cil le m ba oa k t le' m' out H70 Habi Dcf Scil Fcil Hala Hwf Hk tid_a tid_b tid_c Ha Hb Hc Hs.
  inv Hs; match goal with Hvf : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hvf end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => destruct (cl_eval_var_global_inv _ _ _ _ _ _ _ _ _ (PTree.gempty _ _) Hlv) as (Hgs & -> & ->); rewrite Scil in Hgs; inv Hgs end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => apply dl_deref_fun_inv in Hd; [subst | reflexivity] end.
  rewrite Fcil in *; match goal with E : Some _ = Some _ |- _ => inv E end.
  match goal with Hcf : classify_fun _ = _ |- _ => cbn [classify_fun] in Hcf; inv Hcf end.
  match goal with Hal : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hal end.
  match goal with Hal : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hal end.
  match goal with Hal : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hal end.
  match goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end.
  repeat match goal with E : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in E end.
  match goal with Ea : le ! tid_a = Some _, Ec : le ! tid_c = Some _ |- _ => rewrite Ha in Ea; rewrite Hc in Ec; inv Ea; inv Ec end.
  match goal with Eb : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => destruct (Hb _ Eb) as (bb & ob & -> & Hch) end.
  repeat match goal with Esc : sem_cast _ _ _ _ = Some _ |- _ => apply doc_cast_ptr_id in Esc; subst end.
  match goal with Hfc : eval_funcall _ _ _ _ _ _ _ _ |- _ => destruct (doc_check_collision_in_list_safe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H70 Habi Dcf Hala Hwf Hch Hfc) as (-> & Hp) end.
  exact (conj eq_refl (conj eq_refl (conj eq_refl Hp))).
Qed.

Lemma doc_call_cil_k : forall lp b_save bm b_pool b_ola omobj b_ol b_cil le m ba oa k t le' m' out,
  jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
  doc_cenv_fields (globalenv lp) -> sizeof (genv_cenv (globalenv lp)) (Tstruct object_list_processor._ObjectNode noattr) = 104 ->
  Genv.find_symbol (globalenv lp) object_list_processor._gObjectLists = Some b_ol ->
  Genv.find_symbol (globalenv lp) object_collision._check_collision_in_list = Some b_cil ->
  Genv.find_funct (globalenv lp) (Vptr b_cil Ptrofs.zero) = Some (Internal object_collision.f_check_collision_in_list) ->
  Mem.load Mptr m b_ol 0 = Some (Vptr b_ola Ptrofs.zero) ->
  doc_aligned_obj b_pool omobj ba oa -> doc_mem_wf b_pool b_ola omobj m -> 0 <= k < 16 ->
  forall tid_a t1 t2 t3, tid_a <> t1 -> tid_a <> t2 -> tid_a <> t3 -> t2 <> t3 -> le ! tid_a = Some (Vptr ba oa) ->
    exec_stmt function_entry2 (globalenv lp) empty_env le m
      (Ssequence (Sset t1 (Evar object_list_processor._gObjectLists (tptr (Tstruct object_list_processor._ObjectNode noattr))))
        (Ssequence (Sset t2 (Efield (Ederef (Ebinop Oadd (Etempvar t1 (tptr (Tstruct object_list_processor._ObjectNode noattr))) (Econst_int (Int.repr k) tint) (tptr (Tstruct object_list_processor._ObjectNode noattr))) (Tstruct object_list_processor._ObjectNode noattr)) object_collision._next (tptr (Tstruct object_list_processor._ObjectNode noattr))))
          (Ssequence (Sset t3 (Evar object_list_processor._gObjectLists (tptr (Tstruct object_list_processor._ObjectNode noattr))))
            (Scall None (Evar object_collision._check_collision_in_list (Tfunction [tptr (Tstruct object_list_processor._Object noattr); tptr (Tstruct object_list_processor._Object noattr); tptr (Tstruct object_list_processor._Object noattr)] tvoid cc_default))
              [Etempvar tid_a (tptr (Tstruct object_list_processor._Object noattr));
               Ecast (Etempvar t2 (tptr (Tstruct object_list_processor._ObjectNode noattr))) (tptr (Tstruct object_list_processor._Object noattr));
               Ecast (Ebinop Oadd (Etempvar t3 (tptr (Tstruct object_list_processor._ObjectNode noattr))) (Econst_int (Int.repr k) tint) (tptr (Tstruct object_list_processor._ObjectNode noattr))) (tptr (Tstruct object_list_processor._Object noattr))])))) t le' m' out ->
    t = E0 /\ out = Out_normal /\ doc_pool_safe_post b_pool b_ola omobj m m' /\ (forall x, x <> t1 -> x <> t2 -> x <> t3 -> le' ! x = le ! x).
Proof.
  intros lp b_save bm b_pool b_ola omobj b_ol b_cil le m ba oa k t le' m' out H70 Habi Dcf Hsz Sol Scil Fcil Lol Hala Hwf Hk tid_a t1 t2 t3 D1 D2 D3 D23 Ha Hs.
  destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs) as (? & ? & He1 & Hs1 & ->).
  eapply uo_eval_gvar_load in He1; [rewrite Lol in He1; inv He1 | exact Sol | reflexivity].
  destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs1) as (? & ? & He2 & Hs2 & ->).
  eapply doc_node_next_load in He2; [| exact Hsz | exact (dc_Cnode _ Dcf) | exact (dc_Fnxt _ Dcf) | exact (PTree.gss _ _ _) | exact Hk].
  destruct (proj1 (proj2 (proj2 Hwf)) k Hk) as (bb & ob & Lbb & Hch); rewrite Lbb in He2; inv He2.
  destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs2) as (? & ? & He3 & Hc & ->).
  eapply uo_eval_gvar_load in He3; [rewrite Lol in He3; inv He3 | exact Sol | reflexivity].
  inv Hc; match goal with Hvf : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hvf end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => destruct (cl_eval_var_global_inv _ _ _ _ _ _ _ _ _ (PTree.gempty _ _) Hlv) as (Hgs & -> & ->); rewrite Scil in Hgs; inv Hgs end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => apply dl_deref_fun_inv in Hd; [subst | reflexivity] end.
  rewrite Fcil in *; match goal with E : Some _ = Some _ |- _ => inv E end.
  match goal with Hcf : classify_fun _ = _ |- _ => cbn [classify_fun] in Hcf; inv Hcf end.
  repeat match goal with Hal : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hal end; match goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end.
  match goal with E1 : eval_expr _ _ _ _ (Etempvar tid_a _) _ |- _ => apply cl_eval_temp_inv in E1; repeat rewrite PTree.gso in E1 by assumption; rewrite Ha in E1; inv E1 end.
  match goal with E2 : eval_expr _ _ _ _ (Ecast (Etempvar t2 _) _) _ |- _ => inv E2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    match goal with Ht : eval_expr _ _ _ _ (Etempvar t2 _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gso in Ht by exact D23; rewrite PTree.gss in Ht; inv Ht end end.
  match goal with E3 : eval_expr _ _ _ _ (Ecast (Ebinop Oadd _ _ _) _) _ |- _ => inv E3; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => pose proof (doc_node_add_k _ _ _ _ _ _ _ Hsz (PTree.gss _ _ _) Hk Hb) as E_a; inv E_a end end.
  repeat match goal with Esc : sem_cast _ _ _ _ = Some _ |- _ => apply doc_cast_ptr_id in Esc; subst end.
  match goal with Hfc : eval_funcall _ _ _ _ _ _ _ _ |- _ => destruct (doc_check_collision_in_list_safe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H70 Habi Dcf Hala Hwf Hch Hfc) as (-> & Hp) end.
  cbn [Eapp set_opttemp]; refine (conj eq_refl (conj eq_refl (conj Hp _))); intros x Ht1 Ht2 Ht3; repeat rewrite PTree.gso by assumption; reflexivity.
Qed.

(* 3. Stepping wrappers for `check_collision_in_list` *)

Lemma doc_call_cil_k_step : forall lp b_save bm b_pool b_ola omobj b_ol b_cil,
  jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
  doc_cenv_fields (globalenv lp) -> sizeof (genv_cenv (globalenv lp)) (Tstruct object_list_processor._ObjectNode noattr) = 104 ->
  Genv.find_symbol (globalenv lp) object_list_processor._gObjectLists = Some b_ol ->
  Genv.find_symbol (globalenv lp) object_collision._check_collision_in_list = Some b_cil ->
  Genv.find_funct (globalenv lp) (Vptr b_cil Ptrofs.zero) = Some (Internal object_collision.f_check_collision_in_list) ->
  b_pool <> b_ol -> forall k tid_a t1 t2 t3, 0 <= k < 16 -> tid_a <> t1 -> tid_a <> t2 -> tid_a <> t3 -> t2 <> t3 ->
  forall ba oa le m s_rest t le' m' out,
    doc_aligned_obj b_pool omobj ba oa -> doc_mem_wf b_pool b_ola omobj m ->
    Mem.load Mptr m b_ol 0 = Some (Vptr b_ola Ptrofs.zero) -> le ! tid_a = Some (Vptr ba oa) ->
    exec_stmt function_entry2 (globalenv lp) empty_env le m
      (Ssequence (Ssequence (Sset t1 (Evar object_list_processor._gObjectLists (tptr (Tstruct object_list_processor._ObjectNode noattr))))
        (Ssequence (Sset t2 (Efield (Ederef (Ebinop Oadd (Etempvar t1 (tptr (Tstruct object_list_processor._ObjectNode noattr))) (Econst_int (Int.repr k) tint) (tptr (Tstruct object_list_processor._ObjectNode noattr))) (Tstruct object_list_processor._ObjectNode noattr)) object_collision._next (tptr (Tstruct object_list_processor._ObjectNode noattr))))
          (Ssequence (Sset t3 (Evar object_list_processor._gObjectLists (tptr (Tstruct object_list_processor._ObjectNode noattr))))
            (Scall None (Evar object_collision._check_collision_in_list (Tfunction [tptr (Tstruct object_list_processor._Object noattr); tptr (Tstruct object_list_processor._Object noattr); tptr (Tstruct object_list_processor._Object noattr)] tvoid cc_default))
              [Etempvar tid_a (tptr (Tstruct object_list_processor._Object noattr));
               Ecast (Etempvar t2 (tptr (Tstruct object_list_processor._ObjectNode noattr))) (tptr (Tstruct object_list_processor._Object noattr));
               Ecast (Ebinop Oadd (Etempvar t3 (tptr (Tstruct object_list_processor._ObjectNode noattr))) (Econst_int (Int.repr k) tint) (tptr (Tstruct object_list_processor._ObjectNode noattr))) (tptr (Tstruct object_list_processor._Object noattr))])))) s_rest) t le' m' out ->
    exists le1 m1, doc_pool_safe_post b_pool b_ola omobj m m1 /\ Mem.load Mptr m1 b_ol 0 = Some (Vptr b_ola Ptrofs.zero) /\
      (forall x, x <> t1 -> x <> t2 -> x <> t3 -> le1 ! x = le ! x) /\
      exec_stmt function_entry2 (globalenv lp) empty_env le1 m1 s_rest t le' m' out.
Proof.
  intros lp b_save bm b_pool b_ola omobj b_ol b_cil H70 Habi Dcf Hsz Sol Scil Fcil Hne k tid_a t1 t2 t3 Hk D1 D2 D3 D23 ba oa le m s_rest t le' m' out Hala Hwf Lol Ha Hs.
  dl_seq_no_br Hs.
  match goal with Hc : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    eapply doc_call_cil_k in Hc; [destruct Hc as (-> & _ & Hp & Hkp) | exact H70 | exact Habi | exact Dcf | exact Hsz | exact Sol | exact Scil | exact Fcil | exact Lol | exact Hala | exact Hwf | exact Hk | exact D1 | exact D2 | exact D3 | exact D23 | exact Ha] end.
  eexists _, _; split; [exact Hp | split; [exact (cl_load_unch _ _ _ _ _ _ _ (proj1 (proj2 Hp)) (fun _ _ => or_introl (not_eq_sym Hne)) Lol) | split; [exact Hkp | rewrite E0_left; eassumption]]].
Qed.

Lemma doc_call_cil_head : forall lp b_save bm b_pool b_ola omobj b_ol b_cil,
  jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
  doc_cenv_fields (globalenv lp) -> Genv.find_symbol (globalenv lp) object_collision._check_collision_in_list = Some b_cil ->
  Genv.find_funct (globalenv lp) (Vptr b_cil Ptrofs.zero) = Some (Internal object_collision.f_check_collision_in_list) ->
  b_pool <> b_ol -> forall k tid_a tid_c t_n b_n o_n b_c o_c le m s_rest t le' m' out,
    0 <= k < 16 -> tid_a <> t_n -> tid_c <> t_n -> doc_aligned_obj b_pool omobj b_c o_c -> doc_mem_wf b_pool b_ola omobj m ->
    Mem.load Mptr m b_ol 0 = Some (Vptr b_ola Ptrofs.zero) -> Mem.load Mptr m b_c (Ptrofs.unsigned o_c + 96) = Some (Vptr b_n o_n) ->
    doc_chain b_pool omobj m (b_ola, Ptrofs.repr (104 * k)) b_n o_n ->
    le ! tid_a = Some (Vptr b_c o_c) -> le ! tid_c = Some (Vptr b_ola (Ptrofs.repr (104 * k))) ->
    exec_stmt function_entry2 (globalenv lp) empty_env le m
      (Ssequence (Ssequence (Sset t_n (Efield (Efield (Ederef (Etempvar tid_a (tptr (Tstruct object_list_processor._Object noattr))) (Tstruct object_list_processor._Object noattr)) object_collision._header (Tstruct object_list_processor._ObjectNode noattr)) object_collision._next (tptr (Tstruct object_list_processor._ObjectNode noattr))))
        (Scall None (Evar object_collision._check_collision_in_list (Tfunction [tptr (Tstruct object_list_processor._Object noattr); tptr (Tstruct object_list_processor._Object noattr); tptr (Tstruct object_list_processor._Object noattr)] tvoid cc_default))
          [Etempvar tid_a (tptr (Tstruct object_list_processor._Object noattr));
           Ecast (Etempvar t_n (tptr (Tstruct object_list_processor._ObjectNode noattr))) (tptr (Tstruct object_list_processor._Object noattr));
           Etempvar tid_c (tptr (Tstruct object_list_processor._Object noattr))])) s_rest) t le' m' out ->
    exists le1 m1, doc_pool_safe_post b_pool b_ola omobj m m1 /\ Mem.load Mptr m1 b_ol 0 = Some (Vptr b_ola Ptrofs.zero) /\
      (forall x, x <> t_n -> le1 ! x = le ! x) /\
      exec_stmt function_entry2 (globalenv lp) empty_env le1 m1 s_rest t le' m' out.
Proof.
  intros lp b_save bm b_pool b_ola omobj b_ol b_cil H70 Habi Dcf Scil Fcil Hne k tid_a tid_c t_n b_n o_n b_c o_c le m s_rest t le' m' out Hk Da Dc Hal Hwf Lol Lnxt Hch Ha Hc Hs.
  dl_seq_no_br Hs.
  match goal with Hh : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Scall _ _ _)) _ _ _ _ |- _ =>
    destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hh) as (? & ? & Hen & Hsc & ->) end.
  eapply dj_obj_next_load in Hen; [| exact Ha | exact (dc_Cobj _ Dcf) | exact (dc_Cnode _ Dcf) | exact (dc_Fhdr _ Dcf) | exact (dc_Fnxt _ Dcf)].
  apply dj_ptr_add_96_ok in Hen; [rewrite Lnxt in Hen; inv Hen | exact (proj2 (proj2 Hal))].
  eapply doc_call_cil_same in Hsc; [destruct Hsc as (-> & -> & _ & Hp) | exact H70 | exact Habi | exact Dcf | exact Scil | exact Fcil | exact Hal | exact Hwf | exact Hk | rewrite PTree.gso by exact Da; exact Ha | | rewrite PTree.gso by exact Dc; exact Hc].
  - eexists _, _; split; [exact Hp | split; [exact (cl_load_unch _ _ _ _ _ _ _ (proj1 (proj2 Hp)) (fun _ _ => or_introl (not_eq_sym Hne)) Lol) | split; [intros x Hx; apply PTree.gso; exact Hx | rewrite !E0_left; eassumption]]].
  - intros vb Evb; inv Evb; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end.
    match goal with Esc : sem_cast _ _ _ _ = Some _ |- _ => apply doc_cast_ptr_id in Esc; subst end; exists b_n, o_n; auto.
Qed.

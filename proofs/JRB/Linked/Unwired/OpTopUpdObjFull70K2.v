(* OpTopUpdObjFull70K2.v -- Direct 70-TU `ClightBigstep` proofs for *)
(* `detect_object_hitbox_overlap` and `check_collision_in_list`. *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require object_list_processor object_collision.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkFull JRBTopSpec OpTopPartitionAndObjsA OpTopUpdObjFull70G OpTopUpdObjFull70J OpTopUpdObjFull70J2 OpTopUpdObjFull70K.
Local Open Scope Z_scope.

(* 1. Helpers: `numCollidedObjs` guards, framing, and safe non-118 stores *)
Definition hb_118 (b_pool : block) (omobj : Z) (b' : block) (x : Z) : Prop :=
  b' = b_pool /\ ((x - omobj) mod 608 = 118 \/ (x - omobj) mod 608 = 119).

Local Lemma hb_ge4_false : forall (ge : genv) e le m tid n v,
  le ! tid = Some (Vint n) ->
  eval_expr ge e le m (Ebinop Oge (Etempvar tid tshort) (Econst_int (Int.repr 4) tint) tint) v ->
  bool_val v tint m = Some false -> Int.signed n < 4.
Proof.
  intros ge e le m tid n v Hle He Hb; destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ He) as (v1 & v2 & Hv1 & Hv2 & Hbo).
  apply cl_eval_temp_inv in Hv1; rewrite Hle in Hv1; inv Hv1; apply cl_eval_const_int_inv in Hv2; subst.
  unfold sem_binary_operation, sem_cmp, sem_binarith, sem_cast, classify_cast, classify_cmp, classify_binarith, typeconv, remove_attributes in Hbo;
  change Archi.ptr64 with false in Hbo; cbn in Hbo; inv Hbo; unfold bool_val, Int.lt in Hb; cbn [classify_bool] in Hb.
  destruct (zlt (Int.signed n) (Int.signed (Int.repr 4))) as [Hlt |]; [exact Hlt | discriminate].
Qed.

Local Lemma hb_load118_ge4_vint : forall (ge : genv) e le m tid v w b_r,
  le ! tid = Some v ->
  eval_expr ge e le m (Ebinop Oge (Etempvar tid tshort) (Econst_int (Int.repr 4) tint) tint) w ->
  bool_val w tint m = Some b_r -> exists n, v = Vint n.
Proof.
  intros ge e le m tid v w b_r Hle He _; destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ He) as (v1 & v2 & Hv1 & Hv2 & Hbo).
  apply cl_eval_temp_inv in Hv1; rewrite Hle in Hv1; inv Hv1; apply cl_eval_const_int_inv in Hv2; subst.
  destruct v1; unfold sem_binary_operation, sem_cmp, sem_binarith, sem_cast, classify_cast, classify_cmp, classify_binarith, typeconv, remove_attributes in Hbo;
    change Archi.ptr64 with false in Hbo; cbn in Hbo; try discriminate; exists i; reflexivity.
Qed.

Local Lemma hb_safe_118_unch : forall b_pool omobj m1 m2 b o v,
  doc_aligned_obj b_pool omobj b o -> Mem.unchanged_on (hb_118 b_pool omobj) m1 m2 ->
  Mem.load Mint16signed m1 b (Ptrofs.unsigned o + 118) = Some v -> Mem.load Mint16signed m2 b (Ptrofs.unsigned o + 118) = Some v.
Proof.
  intros b_pool omobj m1 m2 b o v (-> & Hm & _) Hu Hl; eapply cl_load_unch; [exact Hu | | exact Hl].
  intros x Hx; split; [reflexivity |]; change (size_chunk Mint16signed) with 2 in Hx.
  replace (x - omobj) with ((Ptrofs.unsigned o - omobj) + (x - Ptrofs.unsigned o)) by lia.
  rewrite Z.add_mod by lia; rewrite Hm, Z.add_0_l, (Z.mod_small (x - Ptrofs.unsigned o)) by lia; rewrite Z.mod_small by lia; lia.
Qed.

Local Lemma hb_store_non118_u : forall b_pool omobj ch m1 b0 o0 d v m2,
  doc_aligned_obj b_pool omobj b0 o0 -> (d + size_chunk ch <= 118 \/ 120 <= d) -> 0 <= d -> d + size_chunk ch <= 608 ->
  Mem.store ch m1 b0 (Ptrofs.unsigned o0 + d) v = Some m2 -> Mem.unchanged_on (hb_118 b_pool omobj) m1 m2.
Proof.
  intros b_pool omobj ch m1 b0 o0 d v m2 (-> & Hm & _) Hr Hd1 Hd2 Hst.
  eapply Mem.store_unchanged_on; [exact Hst | intros x Hx [_ Hs]].
  replace (x - omobj) with ((Ptrofs.unsigned o0 - omobj) + (d + (x - (Ptrofs.unsigned o0 + d)))) in Hs by lia.
  rewrite Z.add_mod in Hs by lia; rewrite Hm, Z.add_0_l in Hs; rewrite (Z.mod_small (d + (x - (Ptrofs.unsigned o0 + d)))) in Hs by lia; rewrite Z.mod_small in Hs by lia; lia.
Qed.

Local Lemma hb_step_coll_both : forall (ge : genv) b_pool b_ola omobj e le m tid_p tid_i tid_rhs b o n t le' m' out,
  doc_cenv_fields ge -> doc_aligned_obj b_pool omobj b o -> doc_mem_wf b_pool b_ola omobj m ->
  le ! tid_p = Some (Vptr b o) -> le ! tid_i = Some (Vint n) -> 0 <= Int.signed n < 4 ->
  exec_stmt function_entry2 ge e le m
    (Sassign (Ederef (Ebinop Oadd
      (Efield (Ederef (Etempvar tid_p (tptr (Tstruct object_list_processor._Object noattr))) (Tstruct object_list_processor._Object noattr))
              object_collision._collidedObjs (tarray (tptr (Tstruct object_list_processor._Object noattr)) 4))
      (Etempvar tid_i tshort) (tptr (tptr (Tstruct object_list_processor._Object noattr))))
      (tptr (Tstruct object_list_processor._Object noattr)))
      (Etempvar tid_rhs (tptr (Tstruct object_list_processor._Object noattr)))) t le' m' out ->
  t = E0 /\ le' = le /\ out = Out_normal /\ Mem.unchanged_on (hb_118 b_pool omobj) m m' /\ doc_pool_safe_post b_pool b_ola omobj m m'.
Proof.
  intros ge b_pool b_ola omobj e le m tid_p tid_i tid_rhs b o n t le' m' out Dcf Hal Hwf Hlp Hli Hn Hs.
  inv Hs; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (cl_eval_deref_lval_inv _ _ _ _ _ _ _ _ _ Hl) as (-> & Hb) end.
  destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ Hb) as (v1_ & v2_ & Hf & Hi & Hbo).
  apply cl_eval_temp_inv in Hi; rewrite Hli in Hi; inv Hi.
  inv Hf; match goal with Hlf : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (dj_obj_field_lval _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hlp (dc_Cobj _ Dcf) (dc_F120 _ Dcf) Hlf) as (E1 & E2 & E3); subst end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate end.
  unfold sem_binary_operation, sem_add in Hbo.
  replace (classify_add (tarray (tptr (Tstruct object_list_processor._Object noattr)) 4) tshort) with (add_case_pi (tptr (Tstruct object_list_processor._Object noattr)) Signed) in Hbo by reflexivity.
  cbn iota in Hbo; unfold sem_add_ptr_int in Hbo; cbn [Archi.ptr64 ptrofs_of_int sizeof] in Hbo; cbn iota in Hbo; inv Hbo.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Ha into Hst end.
  change Archi.ptr64 with false in Hst; cbn iota in Hst; rewrite Ptrofs.add_assoc in Hst.
  replace (Ptrofs.add (Ptrofs.repr 120) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints n))) with (Ptrofs.repr (120 + 4 * Int.signed n)) in Hst
    by (unfold Ptrofs.of_ints, Ptrofs.mul, Ptrofs.add; assert (Ptrofs.max_unsigned = 4294967295) by reflexivity;
        rewrite (Ptrofs.unsigned_repr 4), (Ptrofs.unsigned_repr 120), (Ptrofs.unsigned_repr (Int.signed n)), (Ptrofs.unsigned_repr (4 * Int.signed n)) by lia; reflexivity).
  apply (doc_assign_loc_val _ (tptr (Tstruct object_list_processor._Object noattr)) _ _ _ _ _ Mptr eq_refl) in Hst.
  rewrite (dj_ptr_add_d_ok Mptr m loc o (120 + 4 * Int.signed n) _ (proj2 (proj2 Hal)) ltac:(lia)) in Hst.
  refine (conj eq_refl (conj eq_refl (conj eq_refl (conj _ _))));
  [ eapply (hb_store_non118_u b_pool omobj Mptr m loc o (120 + 4 * Int.signed n) _ m' Hal); [right; lia | lia | change (size_chunk Mptr) with 4; lia | exact Hst]
  | eapply (doc_store_non118_post b_pool b_ola omobj Mptr m loc o (120 + 4 * Int.signed n) _ m'); [exact Hwf | exact Hal | right; left; change (size_chunk Mptr) with 4; lia | exact Hst] ].
Qed.

Local Lemma hb_step_itype_both : forall (ge : genv) b_pool b_ola omobj e le m tid_p t1 t2 b o t le' m' out,
  doc_cenv_fields ge -> doc_aligned_obj b_pool omobj b o -> doc_mem_wf b_pool b_ola omobj m -> le ! tid_p = Some (Vptr b o) ->
  exec_stmt function_entry2 ge e le m
    (Sassign (Efield (Ederef (Etempvar tid_p (tptr (Tstruct object_list_processor._Object noattr))) (Tstruct object_list_processor._Object noattr))
                     object_collision._collidedObjInteractTypes tuint)
             (Ebinop Oor (Etempvar t1 tuint) (Etempvar t2 tuint) tuint)) t le' m' out ->
  t = E0 /\ le' = le /\ out = Out_normal /\ Mem.unchanged_on (hb_118 b_pool omobj) m m' /\ doc_pool_safe_post b_pool b_ola omobj m m'.
Proof.
  intros ge b_pool b_ola omobj e le m tid_p t1 t2 b o t le' m' out Dcf Hal Hwf Hlp Hs.
  inv Hs; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (dj_obj_field_lval _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hlp (dc_Cobj _ Dcf) (dc_F112 _ Dcf) Hl) as (E1 & E2 & E3) end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Ha into Hst end.
  change (typeof _) with tuint in Hst; rewrite E1, E2, E3 in Hst; apply (doc_assign_loc_val _ tuint _ _ _ _ _ Mint32 eq_refl) in Hst.
  rewrite (dj_ptr_add_d_ok Mint32 m b o 112 _ (proj2 (proj2 Hal)) ltac:(lia)) in Hst; refine (conj eq_refl (conj eq_refl (conj eq_refl (conj _ _))));
  [ eapply (hb_store_non118_u b_pool omobj Mint32 m b o 112 _ m' Hal); [left; cbn; lia | lia | cbn; lia | exact Hst]
  | eapply (doc_store_non118_post b_pool b_ola omobj Mint32 m b o 112 _ m'); [exact Hwf | exact Hal | left; cbn; lia | exact Hst] ].
Qed.

Local Lemma hb_step_nc_inc_mem : forall (ge : genv) b_pool b_ola omobj e le m tid_p tid_n b o n t le' m' out,
  doc_cenv_fields ge -> doc_aligned_obj b_pool omobj b o -> doc_mem_wf b_pool b_ola omobj m ->
  le ! tid_p = Some (Vptr b o) -> le ! tid_n = Some (Vint n) -> 0 <= Int.signed n <= 4 ->
  exec_stmt function_entry2 ge e le m
    (Sassign (Efield (Ederef (Etempvar tid_p (tptr (Tstruct object_list_processor._Object noattr))) (Tstruct object_list_processor._Object noattr))
                     object_collision._numCollidedObjs tshort)
             (Ebinop Oadd (Etempvar tid_n tshort) (Econst_int (Int.repr 1) tint) tint)) t le' m' out ->
  t = E0 /\ le' = le /\ out = Out_normal /\ doc_pool_safe_post b_pool b_ola omobj m m' /\
  Mem.store Mint16signed m b (Ptrofs.unsigned o + 118) (Vint (Int.sign_ext 16 (Int.add n (Int.repr 1)))) = Some m'.
Proof.
  intros ge b_pool b_ola omobj e le m tid_p tid_n b o n t le' m' out Dcf Hal Hwf Hlp Hln Hn Hs.
  inv Hs; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (dj_obj_field_lval _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hlp (dc_Cobj _ Dcf) (dc_F118 _ Dcf) Hl) as (E1 & E2 & E3) end.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ Hb) as (v1 & v2_ & Hv1 & Hv2 & Hbo);
    apply cl_eval_temp_inv in Hv1; rewrite Hln in Hv1; inv Hv1; apply cl_eval_const_int_inv in Hv2; subst; cbn in Hbo; inv Hbo end.
  match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hsc; inv Hsc end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Ha into Hst end.
  change (typeof _) with tshort in Hst; apply (doc_assign_loc_val _ tshort _ _ _ _ _ Mint16signed eq_refl) in Hst.
  rewrite (dj_ptr_add_d_ok Mint16signed m b o 118 _ (proj2 (proj2 Hal)) ltac:(lia)) in Hst.
  unfold sem_binarith, classify_binarith, typeconv, remove_attributes, sem_cast, classify_cast in Hst; change Archi.ptr64 with false in Hst; cbn in Hst.
  assert (Hnn : 0 <= Int.signed (Int.sign_ext 16 (Int.sign_ext 16 (Int.add n (Int.repr 1))))).
  { assert (Int.signed n = 0 \/ Int.signed n = 1 \/ Int.signed n = 2 \/ Int.signed n = 3 \/ Int.signed n = 4) by lia.
    rewrite <- (Int.repr_signed n); destruct H as [E | [E | [E | [E | E]]]]; rewrite E;
      [change (Int.signed _) with 1 | change (Int.signed _) with 2 | change (Int.signed _) with 3 | change (Int.signed _) with 4 | change (Int.signed _) with 5]; lia. }
  exact (conj eq_refl (conj eq_refl (conj eq_refl (conj (doc_store_118_nonneg_post _ _ _ _ _ _ _ _ Hwf Hal Hnn Hst) Hst)))).
Qed.

Local Lemma hb_after_nc_inc_le4 : forall b_pool omobj m1 m2 ba oa bb ob na nb,
  doc_aligned_obj b_pool omobj ba oa -> doc_aligned_obj b_pool omobj bb ob -> 0 <= Int.signed na < 4 -> 0 <= Int.signed nb < 4 ->
  Mem.load Mint16signed m1 bb (Ptrofs.unsigned ob + 118) = Some (Vint nb) ->
  Mem.store Mint16signed m1 ba (Ptrofs.unsigned oa + 118) (Vint (Int.sign_ext 16 (Int.add na (Int.repr 1)))) = Some m2 ->
  exists nb', Mem.load Mint16signed m2 bb (Ptrofs.unsigned ob + 118) = Some (Vint nb') /\ 0 <= Int.signed nb' <= 4.
Proof.
  intros b_pool omobj m1 m2 ba oa bb ob na nb (-> & Hma & _) (-> & Hmb & _) Hna Hnb Lnb Hst.
  destruct (Z.eq_dec (Ptrofs.unsigned oa) (Ptrofs.unsigned ob)) as [Eeq | Hne].
  - rewrite Eeq in Hst; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst); cbn [Val.load_result]; eexists; split; [reflexivity |].
    assert (Int.signed na = 0 \/ Int.signed na = 1 \/ Int.signed na = 2 \/ Int.signed na = 3) by lia.
    rewrite <- (Int.repr_signed na); destruct H as [E | [E | [E | E]]]; rewrite E;
      [change (Int.signed _) with 1 | change (Int.signed _) with 2 | change (Int.signed _) with 3 | change (Int.signed _) with 4]; lia.
  - assert (Hd : (Ptrofs.unsigned ob - Ptrofs.unsigned oa) mod 608 = 0)
      by (replace (Ptrofs.unsigned ob - Ptrofs.unsigned oa) with ((Ptrofs.unsigned ob - omobj) - (Ptrofs.unsigned oa - omobj)) by lia; rewrite Zminus_mod by lia; rewrite Hmb, Hma; reflexivity).
    apply Z.mod_divide in Hd as [q Hq]; [| lia]; assert (q <> 0) by (intro; subst; lia).
    exists nb; split; [| lia]; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact Lnb | right; change (size_chunk Mint16signed) with 2; lia].
Qed.

Local Ltac hb_peel_sets := repeat (match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs) as (? & ? & _ & ? & ->) end).
Local Ltac hb_guard_ret0 Hp0 :=
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ (Sreturn _) Sskip) _) _ _ _ _ |- _ =>
    inv Hs; match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) Sskip) _ _ _ _ |- _ =>
      inv Hi; match goal with Hbv : bool_val _ _ _ = Some ?bv |- _ => destruct bv end;
      [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr; exact (conj eq_refl Hp0) end
      | match goal with Hk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv_sskip Hk; try contradiction end] end end.
Fixpoint hb_only_norm (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ | Sassign _ _ | Scall _ _ _ => true
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 => hb_only_norm s1 && hb_only_norm s2
  | _ => false
  end.
Local Lemma hb_only_norm_sound : forall ge e le m s t le' m' out,
  hb_only_norm s = true -> exec_stmt function_entry2 ge e le m s t le' m' out -> out = Out_normal.
Proof.
  intros ge e le m s t le' m' out Hn He; revert Hn; induction He; intro Hn; cbn [hb_only_norm] in Hn; try discriminate; auto.
  - apply andb_prop in Hn as [_ H2]; exact (IHHe2 H2).
  - apply andb_prop in Hn as [H1 _]; exfalso; exact (H (IHHe H1)).
  - apply andb_prop in Hn as [H1 H2]; destruct b; auto.
Qed.
Local Lemma hb_seq_norm : forall ge e le m s1 s2 t le' m' out,
  hb_only_norm s1 = true -> exec_stmt function_entry2 ge e le m (Ssequence s1 s2) t le' m' out ->
  exists t1 t2 le1 m1, exec_stmt function_entry2 ge e le m s1 t1 le1 m1 Out_normal /\
    exec_stmt function_entry2 ge e le1 m1 s2 t2 le' m' out /\ t = t1 ** t2.
Proof. intros ge e le m s1 s2 t le' m' out Hn Hs; eapply dj_seq_norm; [exact Hs | intros; eapply hb_only_norm_sound; eassumption]. Qed.
Local Ltac hb_seq_norm_call Hs :=
  eapply hb_seq_norm in Hs; [destruct Hs as (? & ? & ? & ? & ? & ? & ->) | reflexivity].
Local Ltac hb_seq_no_br Hs :=
  eapply hb_seq_norm in Hs; [destruct Hs as (? & ? & ? & ? & ? & ? & ->) | vm_compute; reflexivity].
Local Ltac hb_seq_no_br_to Hs H1 H2 :=
  eapply hb_seq_norm in Hs; [destruct Hs as (? & ? & ? & ? & H1 & H2 & ->) | vm_compute; reflexivity].
Local Ltac hb_p Hpure Hwf := match goal with Hs : exec_stmt _ _ _ ?le0 _ (Ssequence ?s1 _) _ _ _ _ |- _ =>
  hb_seq_no_br Hs; match goal with Hc : exec_stmt _ _ _ ?le0 _ s1 _ ?le1 _ _ |- _ =>
    let Hp := fresh "Hp" in let Ha := fresh "Hla" in let Hb := fresh "Hlb" in
    eapply Hpure in Hc; [destruct Hc as (-> & Ha & Hb & Hp);
      repeat first [rewrite PTree.gss in Ha | rewrite PTree.gso in Ha by cl_ident_neq];
      repeat first [rewrite PTree.gss in Hb | rewrite PTree.gso in Hb by cl_ident_neq]
    | exact Hwf | vm_compute; reflexivity] end end.
Local Ltac hb_p_next Hpure := match goal with Hp : doc_pool_safe_post _ _ _ _ ?mx, Hs : exec_stmt _ _ _ ?le0 ?mx (Ssequence ?s1 _) _ _ _ _ |- _ =>
  hb_seq_no_br Hs; match goal with Hc : exec_stmt _ _ _ ?le0 ?mx s1 _ _ _ _ |- _ =>
    let Hp' := fresh "Hp'" in let Ha' := fresh "Ha'" in let Hb' := fresh "Hb'" in
    eapply Hpure in Hc; [destruct Hc as (-> & Ha' & Hb' & Hp');
      let Hp0 := fresh "Hp" in pose proof (doc_post_trans _ _ _ _ _ _ Hp Hp') as Hp0; clear Hp Hp';
      match goal with Hla : le0 ! object_collision._a = Some ?va |- _ => rewrite Hla in Ha'; clear Hla end;
      match goal with Hlb : le0 ! object_collision._b = Some ?vb |- _ => rewrite Hlb in Hb'; clear Hlb end
    | exact (proj1 (proj2 (proj2 Hp))) | vm_compute; reflexivity] end end.

Local Lemma hb_seq_nc_guard_inv : forall ge e le m id expr cond s2 t le' m' out,
  exec_stmt function_entry2 ge e le m (Ssequence (Ssequence (Sset id expr) (Sifthenelse cond (Sreturn (Some (Econst_int Int.zero tint))) Sskip)) s2) t le' m' out ->
  (t = E0 /\ m' = m) \/
  (exists v w, eval_expr ge e le m expr v /\ eval_expr ge e (PTree.set id v le) m cond w /\ bool_val w (typeof cond) m = Some false /\
     exec_stmt function_entry2 ge e (PTree.set id v le) m s2 t le' m' out).
Proof.
  intros ge e le m id expr cond s2 t le' m' out Hs.
  inv Hs; match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => rename H1 into Hs1 end.
  - destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs1) as (v & t2_ & He & Hif & Ht);
    inv Hif; destruct b; cbn in *;
    [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end
    | match goal with Hk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv_sskip Hk end];
    right; rewrite !E0_left; eauto 8.
  - destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs1) as (v & t2_ & He & Hif & Ht);
    inv Hif; destruct b; cbn in *;
    [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr; left; split; reflexivity end
    | match goal with Hk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv_sskip Hk; exfalso; congruence end].
Qed.

Local Ltac hb_lk H := repeat first [exact H | rewrite PTree.gso by cl_ident_neq].
(* 2. `detect_object_hitbox_overlap` *)
Lemma doc_hitbox_overlap_safe :
  forall lp b_save bm b_pool b_ola omobj ba oa bb ob m t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    doc_cenv_fields (globalenv lp) -> doc_aligned_obj b_pool omobj ba oa -> doc_aligned_obj b_pool omobj bb ob ->
    doc_mem_wf b_pool b_ola omobj m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal object_collision.f_detect_object_hitbox_overlap) [Vptr ba oa; Vptr bb ob] t m' vr ->
    t = E0 /\ doc_pool_safe_post b_pool b_ola omobj m m'.
Proof.
  intros lp b_save bm b_pool b_ola omobj ba oa bb ob m t m' vr H70 Habi Dcf Hala Halb Hwf Hfc.
  destruct (doc_resolve_sqrtf lp b_save bm b_pool H70 Habi) as (b_sq & sq_ef & Hsq & Hfp & Hext).
  inv_fn_no_vars Hfc object_collision.f_detect_object_hitbox_overlap.
  assert (Hpure : forall le0 m0 s0 t0 le1 m1_ o0,
    doc_mem_wf b_pool b_ola omobj m0 -> doc_oc_ok false [object_collision._a; object_collision._b] s0 = true ->
    exec_stmt function_entry2 (globalenv lp) empty_env le0 m0 s0 t0 le1 m1_ o0 ->
    t0 = E0 /\ le1 ! object_collision._a = le0 ! object_collision._a /\ le1 ! object_collision._b = le0 ! object_collision._b /\ doc_pool_safe_post b_pool b_ola omobj m0 m1_).
  { intros le0 m0 s0 t0 le1 m1_ o0 Hw0 Hok0 He0.
    destruct (doc_oc_ok_sound _ _ _ _ _ _ false [object_collision._a; object_collision._b] _ _ _ _ _ _ _ _ Dcf Hsq Hfp Hext (fun id => PTree.gempty _ id) ltac:(discriminate) Hw0 Hok0 He0) as (-> & Hk & Hp).
    exact (conj eq_refl (conj (Hk _ (or_introl eq_refl)) (conj (Hk _ (or_intror (or_introl eq_refl))) Hp))). }
  hb_p Hpure Hwf; repeat hb_p_next Hpure.
  match goal with Hp : doc_pool_safe_post _ _ _ m1 ?mcur |- _ => rename Hp into Hp0; pose proof (proj1 (proj2 (proj2 Hp0))) as Hwf0 end.
  match goal with Hla : _ ! object_collision._a = Some (Vptr ba oa) |- _ => rename Hla into Hla0 end.
  match goal with Hlb : _ ! object_collision._b = Some (Vptr bb ob) |- _ => rename Hlb into Hlb0 end.
  match goal with Hs : exec_stmt _ _ _ ?lecur ?mcur (Ssequence (Sifthenelse _ ?tb Sskip) (Sreturn _)) _ _ _ _ |- _ =>
    rename Hs into Hmain_s;
    cut (forall t0 le0 m0 o0, exec_stmt function_entry2 (globalenv lp) empty_env lecur mcur tb t0 le0 m0 o0 ->
      t0 = E0 /\ doc_pool_safe_post b_pool b_ola omobj m1 m0) end.
  { intro Htb; inv Hmain_s; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end |];
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ =>
      inv Hif; match goal with Hbv : bool_val _ _ _ = Some ?bv |- _ => destruct bv end;
      [match goal with Htt : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => destruct (Htb _ _ _ _ Htt) as (-> & Hp_fin); exact (conj eq_refl Hp_fin) end
      | match goal with Hk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv_sskip Hk; try contradiction; exact (conj eq_refl Hp0) end] end. }
  intros t0 le0 m0 o0 Hmain_tb; clear Hmain_s.
  hb_p_next Hpure; hb_p_next Hpure.
  match goal with Hp : doc_pool_safe_post _ _ _ m1 _ |- _ => clear Hwf0; rename Hp into Hp0; pose proof (proj1 (proj2 (proj2 Hp0))) as Hwf0 end.
  match goal with Hla : _ ! object_collision._a = Some (Vptr ba oa) |- _ => rename Hla into Hla0 end.
  match goal with Hlb : _ ! object_collision._b = Some (Vptr bb ob) |- _ => rename Hlb into Hlb0 end.
  hb_guard_ret0 Hp0; hb_guard_ret0 Hp0.
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ _) (Sifthenelse _ _ _)) _) _ _ _ _ |- _ =>
    destruct (hb_seq_nc_guard_inv _ _ _ _ _ _ _ _ _ _ _ _ Hs) as [(-> & ->) | (vna & wa & Hena & Hca & Hba & Hs_next)] end;
    [exact (conj eq_refl Hp0) |].
  destruct (hb_load118_ge4_vint _ _ _ _ _ _ _ _ (PTree.gss _ _ _) Hca Hba) as [na ->];
  pose proof (hb_ge4_false _ _ _ _ _ _ _ (PTree.gss _ _ _) Hca Hba) as Hna_lt.
  eapply hb_nc_load in Hena; [| exact Hla0 | exact (dc_Cobj _ Dcf) | exact (dc_F118 _ Dcf) | exact (proj2 (proj2 Hala))].
  pose proof (proj2 (proj2 (proj2 Hwf0)) oa (proj1 (proj2 Hala)) (proj2 (proj2 Hala)) na (eq_rect ba (fun b0 => Mem.load Mint16signed _ b0 _ = _) Hena b_pool (proj1 Hala))) as Hna_nn.
  destruct (hb_seq_nc_guard_inv _ _ _ _ _ _ _ _ _ _ _ _ Hs_next) as [(-> & ->) | (vnb & wb & Henb & Hcb & Hbb & Hs_s1)];
    [exact (conj eq_refl Hp0) |].
  destruct (hb_load118_ge4_vint _ _ _ _ _ _ _ _ (PTree.gss _ _ _) Hcb Hbb) as [nb ->];
  pose proof (hb_ge4_false _ _ _ _ _ _ _ (PTree.gss _ _ _) Hcb Hbb) as Hnb_lt.
  eapply hb_nc_load in Henb; [| rewrite PTree.gso by cl_ident_neq; exact Hlb0 | exact (dc_Cobj _ Dcf) | exact (dc_F118 _ Dcf) | exact (proj2 (proj2 Halb))].
  pose proof (proj2 (proj2 (proj2 Hwf0)) ob (proj1 (proj2 Halb)) (proj2 (proj2 Halb)) nb (eq_rect bb (fun b0 => Mem.load Mint16signed _ b0 _ = _) Henb b_pool (proj1 Halb))) as Hnb_nn.
  assert (Hla_s : _ ! object_collision._a = Some (Vptr ba oa)) by (repeat (rewrite PTree.gso by cl_ident_neq); exact Hla0).
  assert (Hlb_s : _ ! object_collision._b = Some (Vptr bb ob)) by (repeat (rewrite PTree.gso by cl_ident_neq); exact Hlb0).
  clear Hla0 Hlb0; rename Hla_s into Hla0; rename Hlb_s into Hlb0.
  hb_seq_no_br_to Hs_s1 Hs1 Hr1.
  destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs1) as (? & ? & He1 & Ha1 & ->).
  eapply hb_nc_load in He1; [| hb_lk Hla0 | exact (dc_Cobj _ Dcf) | exact (dc_F118 _ Dcf) | exact (proj2 (proj2 Hala))]; rewrite Hena in He1; inv He1.
  eapply hb_step_coll_both in Ha1; [destruct Ha1 as (-> & -> & _ & Hu1 & Hp1) | exact Dcf | exact Hala | exact Hwf0 | hb_lk Hla0 | exact (PTree.gss _ _ _) | exact (conj Hna_nn Hna_lt)].
  hb_seq_no_br_to Hr1 Hs2 Hr2.
  destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs2) as (? & ? & He2 & Ha2 & ->).
  eapply hb_nc_load in He2; [| hb_lk Hlb0 | exact (dc_Cobj _ Dcf) | exact (dc_F118 _ Dcf) | exact (proj2 (proj2 Halb))].
  pose proof (hb_safe_118_unch _ _ _ _ _ _ _ Halb Hu1 Henb) as Henb2; rewrite Henb2 in He2; inv He2.
  eapply hb_step_coll_both in Ha2; [destruct Ha2 as (-> & -> & _ & Hu2 & Hp2) | exact Dcf | exact Halb | exact (proj1 (proj2 (proj2 Hp1))) | hb_lk Hlb0 | exact (PTree.gss _ _ _) | exact (conj Hnb_nn Hnb_lt)].
  hb_seq_no_br_to Hr2 Hs3 Hr3.
  destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs3) as (? & ? & _ & Hs3' & ->); destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs3') as (? & ? & _ & Ha3 & ->).
  eapply hb_step_itype_both in Ha3; [destruct Ha3 as (-> & -> & _ & Hu3 & Hp3) | exact Dcf | exact Hala | exact (proj1 (proj2 (proj2 Hp2))) | hb_lk Hla0].
  hb_seq_no_br_to Hr3 Hs4 Hr4.
  destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs4) as (? & ? & _ & Hs4' & ->); destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs4') as (? & ? & _ & Ha4 & ->).
  eapply hb_step_itype_both in Ha4; [destruct Ha4 as (-> & -> & _ & Hu4 & Hp4) | exact Dcf | exact Halb | exact (proj1 (proj2 (proj2 Hp3))) | hb_lk Hlb0].
  assert (Hu14 : Mem.unchanged_on (hb_118 b_pool omobj) _ _) by exact (Mem.unchanged_on_trans _ _ _ _ (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2) (Mem.unchanged_on_trans _ _ _ _ Hu3 Hu4)).
  hb_seq_no_br_to Hr4 Hs5 Hr5.
  destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs5) as (? & ? & He5 & Ha5 & ->).
  eapply hb_nc_load in He5; [| hb_lk Hla0 | exact (dc_Cobj _ Dcf) | exact (dc_F118 _ Dcf) | exact (proj2 (proj2 Hala))].
  pose proof (hb_safe_118_unch _ _ _ _ _ _ _ Hala Hu14 Hena) as Hena5; rewrite Hena5 in He5; inv He5.
  eapply hb_step_nc_inc_mem in Ha5; [destruct Ha5 as (-> & -> & _ & Hp5 & Hst5) | exact Dcf | exact Hala | exact (proj1 (proj2 (proj2 Hp4))) | hb_lk Hla0 | exact (PTree.gss _ _ _) | lia].
  destruct (hb_after_nc_inc_le4 _ _ _ _ _ _ _ _ na nb Hala Halb (conj Hna_nn Hna_lt) (conj Hnb_nn Hnb_lt) (hb_safe_118_unch _ _ _ _ _ _ _ Halb Hu14 Henb) Hst5) as (nb' & Lnb' & Hnb'_rng).
  inv Hr5; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end |].
  all: match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sassign _ _)) _ _ _ _ |- _ =>
    destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs) as (? & ? & He6 & Ha6 & ->);
    eapply hb_nc_load in He6; [| hb_lk Hlb0 | exact (dc_Cobj _ Dcf) | exact (dc_F118 _ Dcf) | exact (proj2 (proj2 Halb))]; rewrite Lnb' in He6; inv He6;
    eapply hb_step_nc_inc in Ha6; [destruct Ha6 as (-> & -> & _ & Hp6) | exact Dcf | exact Halb | exact (proj1 (proj2 (proj2 Hp5))) | hb_lk Hlb0 | exact (PTree.gss _ _ _) | exact Hnb'_rng];
    cbn [Eapp]; exact (conj eq_refl (doc_post_trans _ _ _ _ _ _ Hp0 (doc_post_trans _ _ _ _ _ _ Hp1 (doc_post_trans _ _ _ _ _ _ Hp2 (doc_post_trans _ _ _ _ _ _ Hp3 (doc_post_trans _ _ _ _ _ _ Hp4 (doc_post_trans _ _ _ _ _ _ Hp5 Hp6))))))) end.
Qed.

(* 3. `check_collision_in_list` *)
Local Lemma cil_call_ab_safe : forall (ge : genv) fn_id fn bf le m b_pool b_ola omobj ba oa bb ob opt rty t le' m' out,
  Genv.find_symbol ge fn_id = Some bf -> Genv.find_funct ge (Vptr bf Ptrofs.zero) = Some (Internal fn) ->
  le ! object_collision._a = Some (Vptr ba oa) -> le ! object_collision._b = Some (Vptr bb ob) ->
  (forall t0 m1 vr0, eval_funcall function_entry2 ge m (Internal fn) [Vptr ba oa; Vptr bb ob] t0 m1 vr0 -> t0 = E0 /\ doc_pool_safe_post b_pool b_ola omobj m m1) ->
  exec_stmt function_entry2 ge empty_env le m
    (Scall opt (Evar fn_id (Tfunction [tptr (Tstruct object_list_processor._Object noattr); tptr (Tstruct object_list_processor._Object noattr)] rty cc_default))
      [Etempvar object_collision._a (tptr (Tstruct object_list_processor._Object noattr)); Etempvar object_collision._b (tptr (Tstruct object_list_processor._Object noattr))]) t le' m' out ->
  t = E0 /\ out = Out_normal /\ doc_pool_safe_post b_pool b_ola omobj m m' /\ (forall x, (match opt with Some id => x <> id | None => True end) -> le' ! x = le ! x).
Proof.
  intros ge fn_id fn bf le m b_pool b_ola omobj ba oa bb ob opt rty t le' m' out Hs Hf Ha Hb Hsafe Hc.
  inv Hc; match goal with Hvf : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hvf end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => destruct (cl_eval_var_global_inv _ _ _ _ _ _ _ _ _ (PTree.gempty _ _) Hlv) as (Hgs & -> & ->); rewrite Hs in Hgs; inv Hgs end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate end.
  rewrite Hf in *; match goal with E : Some _ = Some _ |- _ => inv E end.
  match goal with Hcf : classify_fun _ = _ |- _ => cbn [classify_fun] in Hcf; inv Hcf end.
  match goal with H4_ : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv H4_ end.
  match goal with H4_ : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv H4_ end.
  match goal with H4_ : eval_exprlist _ _ _ _ nil _ _ |- _ => inv H4_ end.
  repeat match goal with E : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in E end.
  match goal with E1 : le ! object_collision._a = Some _, E2 : le ! object_collision._b = Some _ |- _ =>
    rewrite Ha in E1; rewrite Hb in E2; inv E1; inv E2 end.
  cbv [typeof sem_cast classify_cast typeconv remove_attributes tptr Archi.ptr64] in *; repeat match goal with E : Some _ = Some _ |- _ => inv E end.
  match goal with Hfc0 : eval_funcall _ _ _ _ _ _ _ _ |- _ => destruct (Hsafe _ _ _ Hfc0) as (-> & Hp) end.
  refine (conj eq_refl (conj eq_refl (conj Hp _))); intros x Hx; destruct opt as [id|]; [apply PTree.gso; exact Hx | reflexivity].
Qed.

Lemma doc_check_collision_in_list_safe :
  forall lp b_save bm b_pool b_ola omobj ba oa sent_b sent_o b_b o_b m t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    doc_cenv_fields (globalenv lp) -> doc_aligned_obj b_pool omobj ba oa -> doc_mem_wf b_pool b_ola omobj m ->
    doc_chain b_pool omobj m (sent_b, sent_o) b_b o_b ->
    eval_funcall function_entry2 (globalenv lp) m (Internal object_collision.f_check_collision_in_list) [Vptr ba oa; Vptr b_b o_b; Vptr sent_b sent_o] t m' vr ->
    t = E0 /\ doc_pool_safe_post b_pool b_ola omobj m m'.
Proof.
  intros lp b_save bm b_pool b_ola omobj ba oa sent_b sent_o b_b o_b m t m' vr H70 Habi Dcf Hala Hwf Hch Hfc.
  pose proof (po70_LO_oc lp H70) as Loc.
  destruct (linkorder_resolves_funct lp object_collision.prog object_collision._detect_object_hitbox_overlap object_collision.f_detect_object_hitbox_overlap Loc ltac:(vm_compute; reflexivity)) as (bhb & Shb & Fhb).
  destruct (linkorder_resolves_funct lp object_collision.prog object_collision._detect_object_hurtbox_overlap object_collision.f_detect_object_hurtbox_overlap Loc ltac:(vm_compute; reflexivity)) as (bhu & Shu & Fhu).
  destruct (doc_chain_to_k _ _ _ _ _ _ Hch) as [k Hk].
  inv_fn_no_vars Hfc object_collision.f_check_collision_in_list.
  destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ ltac:(match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => exact Hs end)) as (v_i & t_i & _ & Hi & Ht_top).
  inv Hi; destruct b; [| match goal with Hk0 : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv_sskip Hk0; exact (conj eq_refl (doc_post_refl _ _ _ _ Hwf)) end].
  assert (Hloop : forall k0 b_c o_c m_c le_c t_c le_f m_f out_f,
    doc_chain_k b_pool omobj m_c (sent_b, sent_o) k0 b_c o_c -> doc_mem_wf b_pool b_ola omobj m_c ->
    le_c ! object_collision._a = Some (Vptr ba oa) -> le_c ! object_collision._b = Some (Vptr b_c o_c) -> le_c ! object_collision._c = Some (Vptr sent_b sent_o) ->
    exec_stmt function_entry2 (globalenv lp) empty_env le_c m_c (match object_collision.f_check_collision_in_list.(fn_body) with Ssequence _ (Sifthenelse _ w _) => w | _ => Sskip end) t_c le_f m_f out_f ->
    t_c = E0 /\ out_f = Out_normal /\ doc_pool_safe_post b_pool b_ola omobj m_c m_f).
  { induction k0 as [| k0 IH]; intros b_c o_c m_c le_c t_c le_f m_f out_f Hch0 Hwf_c Ha_lk Hb_lk Hc_lk Hw;
      cbn [object_collision.f_check_collision_in_list fn_body] in Hw; apply doc_swhile_inv in Hw; [inv Hch0 | inversion Hch0 as [| ? ? ? b_n o_n Hal Lnext Hch_r]; subst].
    - cbn [fst snd] in *; destruct Hw as [(? & _ & _ & -> & _ & -> & ->) | (? & ? & ? & ? & ? & ? & Hec & Hbt & _)]; [exact (conj eq_refl (conj eq_refl (doc_post_refl _ _ _ _ Hwf_c))) | exfalso; exact (doc_ptr_one_same_false _ _ _ _ _ _ _ _ _ _ _ Hb_lk Hc_lk Hec Hbt)].
    - destruct Hw as [(? & _ & _ & -> & _ & -> & ->) | (? & tb & ttail & leb & mb & ob & _ & _ & Hbd & Hdisp)]; [exact (conj eq_refl (conj eq_refl (doc_post_refl _ _ _ _ Hwf_c))) |].
      destruct Hdisp as [(Hbr & _) | (_ & Hcont & ->)]; [exfalso; apply doc_no_break_ret_sound in Hbd; [destruct Hbd as [-> | ->]; inv Hbr | reflexivity] |].
      eapply hb_seq_norm in Hbd; [destruct Hbd as (t_b1 & t_b2 & le_m & m_m & Hbd_chk & Hbd_adv & Ht_bd) | vm_compute; reflexivity].
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hbd_chk) as (? & t_chk & _ & Hif & Ht_chk).
      assert (Hbd_ok : t_chk = E0 /\ doc_pool_safe_post b_pool b_ola omobj m_c m_m /\ le_m ! object_collision._a = Some (Vptr ba oa) /\ le_m ! object_collision._b = Some (Vptr b_c o_c) /\ le_m ! object_collision._c = Some (Vptr sent_b sent_o)).
      { inv Hif; destruct b;
          [| match goal with Hk0 : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv_sskip Hk0; refine (conj eq_refl (conj (doc_post_refl _ _ _ _ Hwf_c) _)); repeat split; hb_lk Ha_lk; try hb_lk Hb_lk; try hb_lk Hc_lk end].
        match goal with Hs1 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Scall _ _ _) _) _) _ _ _ _ |- _ => hb_seq_no_br_to Hs1 Hs_p1 Hs_p2 end.
        hb_seq_norm_call Hs_p1.
        match goal with Hc1 : exec_stmt _ _ _ _ _ (Scall (Some object_collision._t'1) _ _) _ _ _ _ |- _ => rename Hc1 into Hcall1 end.
        eapply cil_call_ab_safe in Hcall1; [destruct Hcall1 as (-> & _ & Hp1 & Hkp1) | exact Shb | exact Fhb | hb_lk Ha_lk | hb_lk Hb_lk | intros t0 m1_ vr0 Hfc1; eapply doc_hitbox_overlap_safe; [exact H70 | exact Habi | exact Dcf | exact Hala | exact Hal | exact Hwf_c | exact Hfc1]].
        match goal with Hif1 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar object_collision._t'1 _) _ _) _ _ _ _ |- _ =>
          inv Hif1; destruct b;
          [match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sset _ _)) _ _ _ _ |- _ => destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hq) as (? & ? & _ & Hs2 & ->); inv Hs2 end
          | match goal with Hs2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs2 end] end;
        match type of Hs_p2 with exec_stmt _ _ _ ?le_a _ _ _ _ _ _ =>
          assert (Ha_t : le_a ! object_collision._a = Some (Vptr ba oa)) by (repeat rewrite PTree.gso by cl_ident_neq; rewrite Hkp1 by cl_ident_neq; hb_lk Ha_lk);
          assert (Hb_t : le_a ! object_collision._b = Some (Vptr b_c o_c)) by (repeat rewrite PTree.gso by cl_ident_neq; rewrite Hkp1 by cl_ident_neq; hb_lk Hb_lk);
          assert (Hc_t : le_a ! object_collision._c = Some (Vptr sent_b sent_o)) by (repeat rewrite PTree.gso by cl_ident_neq; rewrite Hkp1 by cl_ident_neq; hb_lk Hc_lk) end;
        inv Hs_p2; destruct b;
          first [match goal with Hc2 : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ _ |- _ =>
                   eapply cil_call_ab_safe in Hc2; [destruct Hc2 as (-> & _ & Hp2 & Hkp2) | exact Shu | exact Fhu | exact Ha_t | exact Hb_t | intros t0 m1_ vr0 Hfc2; eapply doc_hurtbox_overlap_safe; [exact H70 | exact Habi | exact Dcf | exact Hal | exact (proj1 (proj2 (proj2 Hp1))) | exact Hfc2]];
                   refine (conj _ (conj (doc_post_trans _ _ _ _ _ _ Hp1 Hp2) (conj _ (conj _ _)))); [rewrite !E0_left; reflexivity | rewrite Hkp2 by exact I; exact Ha_t | rewrite Hkp2 by exact I; exact Hb_t | rewrite Hkp2 by exact I; exact Hc_t] end
                | match goal with Hk0 : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv_sskip Hk0; refine (conj _ (conj Hp1 (conj Ha_t (conj Hb_t Hc_t)))); rewrite !E0_left; reflexivity end]. }
      destruct Hbd_ok as (Et_chk & Hp_b & Ha_b & Hb_b & Hc_b).
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hbd_adv) as (? & ? & Hen & Hsb & Ht_adv).
      eapply dj_obj_next_load in Hen; [| exact Hb_b | exact (dc_Cobj _ Dcf) | exact (dc_Cnode _ Dcf) | exact (dc_Fhdr _ Dcf) | exact (dc_Fnxt _ Dcf)].
      apply dj_ptr_add_96_ok in Hen; [| exact (proj2 (proj2 Hal))].
      assert (Lnext' : Mem.load Mptr m_m b_c (Ptrofs.unsigned o_c + 96) = Some (Vptr b_n o_n)).
      { destruct Hal as (Hb_eq & Hmod & _); rewrite Hb_eq in *; eapply cl_load_unch; [exact (proj1 (proj2 Hp_b)) | | exact Lnext].
        intros i Hi; replace i with (Ptrofs.unsigned o_c + 96 + (i - (Ptrofs.unsigned o_c + 96))) by lia; apply doc_safe_next; [exact Hmod | change (size_chunk Mptr) with 4 in Hi; lia]. }
      rewrite Lnext' in Hen; inv Hen; inv Hsb.
      match goal with Hc : eval_expr _ _ _ _ (Ecast _ _) _ |- _ =>
        inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end;
        match goal with Hs : sem_cast _ _ _ _ = Some _ |- _ => cbv [typeof sem_cast classify_cast typeconv remove_attributes tptr Archi.ptr64] in Hs; inv Hs end end.
      eapply IH in Hcont; [destruct Hcont as (-> & -> & Hp_r) | exact (doc_chain_k_unch _ _ _ _ _ _ _ _ (proj1 (proj2 Hp_b)) Hch_r) | exact (proj1 (proj2 (proj2 Hp_b))) | hb_lk Ha_b | exact (PTree.gss _ _ _) | hb_lk Hc_b].
      rewrite !E0_left; exact (conj eq_refl (conj eq_refl (doc_post_trans _ _ _ _ _ _ Hp_b Hp_r))). }
  match goal with Hi_w : exec_stmt _ _ _ _ _ (Swhile _ _) _ _ _ _ |- _ =>
    eapply Hloop in Hi_w; [destruct Hi_w as (-> & _ & Hp); rewrite !E0_left; exact (conj eq_refl Hp) | exact Hk | exact Hwf | cl_ptree_lookup; reflexivity | cl_ptree_lookup; reflexivity | cl_ptree_lookup; reflexivity] end.
Qed.

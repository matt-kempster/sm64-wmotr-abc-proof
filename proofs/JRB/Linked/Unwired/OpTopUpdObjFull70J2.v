(* ======================================================================= *)
(* OpTopUpdObjFull70J2.v -- Reusable `Swhile` / `rawData` / `One` helpers  *)
(* and direct 70-TU `ClightBigstep` proof of `clear_object_collision`.     *)
(* ZERO `Admitted`, ZERO custom axioms, <= 250 lines.                      *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require object_list_processor object_collision.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkFull OpTopUpdObjFull70G OpTopUpdObjFull70J.
Local Open Scope Z_scope.

(* 1. Reusable `Swhile`, Normal-Outcome, `Ebinop One`, and `rawData` Helpers *)

Lemma doc_assign_loc_val : forall ce ty m b ofs v m' ch,
  access_mode ty = By_value ch -> assign_loc ce ty m b ofs Full v m' ->
  Mem.store ch m b (Ptrofs.unsigned ofs) v = Some m'.
Proof. intros ce ty m b ofs v m' ch Hm Ha; inv Ha; rewrite Hm in *; try discriminate; match goal with E : By_value _ = By_value _ |- _ => inv E end; assumption. Qed.

Local Lemma doc_se16_zero_nonneg : 0 <= Int.signed (Int.sign_ext 16 Int.zero).
Proof. change (Int.signed (Int.sign_ext 16 Int.zero)) with 0; lia. Qed.

Inductive doc_chain_k (b_pool : block) (omobj : Z) (m : mem) (sent : block * ptrofs) : nat -> block -> ptrofs -> Prop :=
| dck_nil : doc_chain_k b_pool omobj m sent O (fst sent) (snd sent)
| dck_cons : forall k b o b' o', doc_aligned_obj b_pool omobj b o ->
    Mem.load Mptr m b (Ptrofs.unsigned o + 96) = Some (Vptr b' o') ->
    doc_chain_k b_pool omobj m sent k b' o' -> doc_chain_k b_pool omobj m sent (S k) b o.

Lemma doc_chain_to_k : forall b_pool omobj m sent b o,
  doc_chain b_pool omobj m sent b o -> exists k, doc_chain_k b_pool omobj m sent k b o.
Proof.
  intros b_pool omobj m sent b o H; induction H; [exists O; apply dck_nil | destruct IHdoc_chain as [k Hk]; exists (S k); eapply dck_cons; eassumption].
Qed.

Lemma doc_chain_k_unch : forall b_pool omobj m m' sent k b o,
  Mem.unchanged_on (doc_safe b_pool omobj) m m' ->
  doc_chain_k b_pool omobj m sent k b o -> doc_chain_k b_pool omobj m' sent k b o.
Proof.
  intros b_pool omobj m m' sent k b o Hu H; induction H; [apply dck_nil |].
  eapply dck_cons; [exact H | | exact IHdoc_chain_k].
  destruct H as (-> & Hmod & _); eapply cl_load_unch; [exact Hu | | exact H0].
  intros i Hi; replace i with (Ptrofs.unsigned o + 96 + (i - (Ptrofs.unsigned o + 96))) by lia.
  apply doc_safe_next; [exact Hmod | change (size_chunk Mptr) with 4 in Hi; lia].
Qed.

Fixpoint doc_no_break_ret (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ | Sassign _ _ | Scall _ _ _ | Sbuiltin _ _ _ _ | Scontinue => true
  | Sbreak | Sreturn _ | Sgoto _ | Sswitch _ _ | Sloop _ _ => false
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 => doc_no_break_ret s1 && doc_no_break_ret s2
  | Slabel _ s1 => doc_no_break_ret s1
  end.

Lemma doc_no_break_ret_sound : forall ge e le m s t le' m' out,
  doc_no_break_ret s = true -> exec_stmt function_entry2 ge e le m s t le' m' out ->
  out = Out_normal \/ out = Out_continue.
Proof.
  intros ge e le m s t le' m' out Hnb He; revert Hnb; induction He; intro Hnb;
    cbn [doc_no_break_ret] in Hnb; try discriminate; auto.
  - apply andb_prop in Hnb as [_ H2]; exact (IHHe2 H2).
  - apply andb_prop in Hnb as [H1 _]; destruct (IHHe H1) as [-> | ->]; [contradiction | auto].
  - apply andb_prop in Hnb as [H1 H2]; destruct b; auto.
Qed.

Lemma doc_swhile_inv : forall ge e le m cond body t le' m' out,
  exec_stmt function_entry2 ge e le m (Swhile cond body) t le' m' out ->
  (exists v, eval_expr ge e le m cond v /\ bool_val v (typeof cond) m = Some false /\ t = E0 /\ le' = le /\ m' = m /\ out = Out_normal) \/
  (exists v t1 t2 le1 m1 out1, eval_expr ge e le m cond v /\ bool_val v (typeof cond) m = Some true /\
     exec_stmt function_entry2 ge e le m body t1 le1 m1 out1 /\
     ((out_break_or_return out1 out /\ t = t1 /\ le' = le1 /\ m' = m1) \/
      (out_normal_or_continue out1 /\ exec_stmt function_entry2 ge e le1 m1 (Swhile cond body) t2 le' m' out /\ t = t1 ** t2))).
Proof.
  intros ge e le m cond body t le' m' out Hw; unfold Swhile in Hw; inv Hw.
  - match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hs end;
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end; destruct b;
      try (match goal with Hk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hk; try contradiction end);
      try (match goal with Hk : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hk end);
      try (match goal with Hbr : out_break_or_return Out_break _ |- _ => inv Hbr end);
      [right; match goal with H : exec_stmt _ _ _ _ _ body ?t1 ?le1 ?m1 ?out1 |- _ =>
         eexists _, t1, E0, le1, m1, out1; repeat split; try eassumption; left; auto end
       | left; eexists; repeat split; eassumption].
  - match goal with Hk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hk end;
    match goal with Hbr : out_break_or_return Out_normal _ |- _ => inv Hbr end.
  - match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hs end;
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end; destruct b;
      try (match goal with Hk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hk; try contradiction end);
      try (match goal with Hk : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hk end);
      try (match goal with Honc : out_normal_or_continue Out_break |- _ => inv Honc end);
      match goal with Hk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hk end;
      right; do 6 eexists; repeat split; try eassumption; right; repeat split; eassumption.
Qed.

Lemma doc_ptr_one_same_false : forall (ge : genv) e le m id1 id2 ty1 ty2 b o v0,
  le ! id1 = Some (Vptr b o) -> le ! id2 = Some (Vptr b o) ->
  eval_expr ge e le m (Ebinop One (Etempvar id1 (tptr ty1)) (Etempvar id2 (tptr ty2)) tint) v0 ->
  bool_val v0 tint m = Some true -> False.
Proof.
  intros ge e le m id1 id2 ty1 ty2 b o v0 H1 H2 He Hb.
  destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ He) as (v1 & v2 & Hv1 & Hv2 & Hbo).
  apply cl_eval_temp_inv in Hv1; apply cl_eval_temp_inv in Hv2.
  rewrite H1 in Hv1; rewrite H2 in Hv2; inv Hv1; inv Hv2.
  unfold sem_binary_operation, sem_cmp, cmp_ptr, Val.cmpu_bool, Val.cmplu_bool in Hbo; cbn in Hbo;
  rewrite ?peq_true, ?Ptrofs.eq_true in Hbo;
  repeat match type of Hbo with context [if ?c then _ else _] => destruct c end;
    cbn in Hbo; try discriminate; inv Hbo; unfold bool_val in Hb; cbn in Hb; discriminate.
Qed.

Lemma doc_ptr_one_diff_true : forall (ge : genv) e le m id1 id2 ty1 ty2 b1 o1 b2 o2 v0,
  le ! id1 = Some (Vptr b1 o1) -> le ! id2 = Some (Vptr b2 o2) -> (b1 <> b2 \/ o1 <> o2) ->
  eval_expr ge e le m (Ebinop One (Etempvar id1 (tptr ty1)) (Etempvar id2 (tptr ty2)) tint) v0 ->
  bool_val v0 tint m = Some false -> False.
Proof.
  intros ge e le m id1 id2 ty1 ty2 b1 o1 b2 o2 v0 H1 H2 Hne He Hb.
  destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ He) as (v1 & v2 & Hv1 & Hv2 & Hbo).
  apply cl_eval_temp_inv in Hv1; apply cl_eval_temp_inv in Hv2.
  rewrite H1 in Hv1; rewrite H2 in Hv2; inv Hv1; inv Hv2.
  unfold sem_binary_operation, sem_cmp, cmp_ptr, Val.cmpu_bool, Val.cmplu_bool in Hbo; cbn in Hbo;
  repeat match type of Hbo with context [if ?c then _ else _] => destruct c eqn:? end;
    cbn in Hbo; try discriminate; inv Hbo; unfold bool_val in Hb; cbn in Hb; try discriminate;
    destruct (Ptrofs.eq o1 o2) eqn:Eo;
    [destruct Hne as [Hbn | Hon]; [exact (Hbn eq_refl) | exact (Hon (Ptrofs.same_if_eq _ _ Eo))] | cbn in Hb; discriminate].
Qed.

Lemma doc_ptrofs_136_4 : forall idx, 0 <= idx < 80 ->
  Ptrofs.add (Ptrofs.repr 136) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr idx))) =
  Ptrofs.repr (136 + 4 * idx).
Proof.
  intros idx Hidx; unfold Ptrofs.of_ints.
  assert (Int.min_signed = -2147483648) by reflexivity; assert (Int.max_signed = 2147483647) by reflexivity.
  assert (Ptrofs.max_unsigned = 4294967295) by reflexivity.
  rewrite (Int.signed_repr idx) by lia; unfold Ptrofs.mul, Ptrofs.add.
  rewrite (Ptrofs.unsigned_repr 4) by lia; rewrite (Ptrofs.unsigned_repr idx) by lia;
  rewrite (Ptrofs.unsigned_repr 136) by lia; rewrite (Ptrofs.unsigned_repr (4 * idx)) by lia; reflexivity.
Qed.

Lemma doc_raw_arr_lval : forall (ge : genv) e le m tid b o co_obj co_u uf et idx loc ofs bf,
  (et = tint \/ et = tuint) -> le ! tid = Some (Vptr b o) ->
  (genv_cenv ge) ! object_list_processor._Object = Some co_obj ->
  (genv_cenv ge) ! object_collision.__727 = Some co_u ->
  field_offset (genv_cenv ge) object_list_processor._rawData (co_members co_obj) = OK (136, Full) ->
  union_field_offset (genv_cenv ge) uf (co_members co_u) = OK (0, Full) ->
  0 <= idx < 80 ->
  eval_lvalue ge e le m
    (Ederef (Ebinop Oadd
      (Efield (Efield (Ederef (Etempvar tid (tptr (Tstruct object_list_processor._Object noattr)))
                              (Tstruct object_list_processor._Object noattr))
                      object_list_processor._rawData (Tunion object_collision.__727 noattr))
              uf (tarray et 80))
      (Econst_int (Int.repr idx) tint) (tptr et)) et) loc ofs bf ->
  loc = b /\ ofs = Ptrofs.add o (Ptrofs.repr (136 + 4 * idx)) /\ bf = Full.
Proof.
  intros ge e le m tid b o co_obj co_u uf et idx loc ofs bf Het Hle Cco Cu F136 Huf Hidx Hl.
  destruct (cl_eval_deref_lval_inv _ _ _ _ _ _ _ _ _ Hl) as (-> & Hb).
  destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ Hb) as (v1 & v2 & Hf & Hc & Hbo).
  apply cl_eval_const_int_inv in Hc; subst v2; inv Hf.
  match goal with Hlf : eval_lvalue _ _ _ _ (Efield (Efield _ _ _) _ _) _ _ _ |- _ =>
    inv Hlf; cbn [typeof] in *; try discriminate; match goal with E : Tunion _ _ = Tunion _ _ |- _ => inv E end end.
  rewrite Cu in *; match goal with E : Some _ = Some _ |- _ => inv E end.
  rewrite Huf in *; match goal with E : OK _ = OK _ |- _ => inv E end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate end.
  match goal with Hf2 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
    inv Hf2; match goal with Hlf2 : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
      destruct (dj_obj_field_lval _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hle Cco F136 Hlf2) as (-> & -> & ->) end;
    match goal with Hd2 : deref_loc _ _ _ _ _ _ |- _ => inv Hd2; cbn [typeof access_mode] in *; try discriminate end end.
  unfold sem_binary_operation, sem_add in Hbo; destruct Het as [-> | ->];
  [ replace (classify_add (tarray tint 80) tint) with (add_case_pi tint Signed) in Hbo by reflexivity
  | replace (classify_add (tarray tuint 80) tint) with (add_case_pi tuint Signed) in Hbo by reflexivity ];
  cbn iota in Hbo; unfold sem_add_ptr_int in Hbo; cbn [Archi.ptr64 ptrofs_of_int sizeof] in Hbo; inv Hbo;
  rewrite !Ptrofs.add_assoc, Ptrofs.add_zero_l, (doc_ptrofs_136_4 idx Hidx); auto.
Qed.

(* 2. Direct Proof: `clear_object_collision` *)

Lemma doc_clear_object_collision_safe :
  forall lp b_pool b_ola omobj sent_b sent_o co_obj co_node co_u,
    jrb_linked_full_70 lp ->
    (genv_cenv (globalenv lp)) ! object_list_processor._Object = Some co_obj ->
    (genv_cenv (globalenv lp)) ! object_list_processor._ObjectNode = Some co_node ->
    (genv_cenv (globalenv lp)) ! object_collision.__727 = Some co_u ->
    field_offset (genv_cenv (globalenv lp)) object_collision._header (co_members co_obj) = OK (0, Full) ->
    field_offset (genv_cenv (globalenv lp)) object_collision._next (co_members co_node) = OK (96, Full) ->
    field_offset (genv_cenv (globalenv lp)) object_collision._collidedObjInteractTypes (co_members co_obj) = OK (112, Full) ->
    field_offset (genv_cenv (globalenv lp)) object_collision._numCollidedObjs (co_members co_obj) = OK (118, Full) ->
    field_offset (genv_cenv (globalenv lp)) object_list_processor._rawData (co_members co_obj) = OK (136, Full) ->
    union_field_offset (genv_cenv (globalenv lp)) object_collision._asS32 (co_members co_u) = OK (0, Full) ->
    forall m b_first o_first t m' vr,
      doc_mem_wf b_pool b_ola omobj m ->
      Mem.load Mptr m sent_b (Ptrofs.unsigned (Ptrofs.add sent_o (Ptrofs.repr 96))) = Some (Vptr b_first o_first) ->
      doc_chain b_pool omobj m (sent_b, sent_o) b_first o_first ->
      eval_funcall function_entry2 (globalenv lp) m
        (Internal object_collision.f_clear_object_collision) [Vptr sent_b sent_o] t m' vr ->
      t = E0 /\ doc_pool_safe_post b_pool b_ola omobj m m'.
Proof.
  intros lp b_pool b_ola omobj sent_b sent_o co_obj co_node co_u H70 Cco Cnd Cu Fhdr Fnxt F112 F118 F136 Hs32
         m b_first o_first t m' vr Hwf Lfirst Hch Hfc.
  inv_fn_no_vars Hfc object_collision.f_clear_object_collision.
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) _) _ _ _ _ |- _ =>
    inv Hs; [| exfalso; match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      inv H0; match goal with H10 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H10; congruence end end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => rename Hs into Hinit end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Swhile _ _) _ _ _ _ |- _ => rename Hs into Hwhile end.
  destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hinit) as (vt4 & ti1b & Het4 & Hset_sp & ->).
  eapply dj_obj_next_load in Het4; [rewrite Lfirst in Het4; inv Het4 | cl_ptree_lookup; reflexivity | exact Cco | exact Cnd | exact Fhdr | exact Fnxt].
  inv Hset_sp.
  match goal with Hc : eval_expr _ _ _ _ (Ecast _ _) _ |- _ =>
    inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end;
    match goal with Hs : sem_cast _ _ _ _ = Some _ |- _ => cbv [typeof sem_cast classify_cast typeconv remove_attributes tptr Archi.ptr64] in Hs; inv Hs end end.
  match type of Hwhile with exec_stmt _ _ _ ?le_i _ _ _ _ _ _ =>
    assert (Ha0 : le_i ! object_collision._a = Some (Vptr sent_b sent_o)) by (cl_ptree_lookup; reflexivity);
    assert (Hsp0 : le_i ! object_collision._sp4 = Some (Vptr b_first o_first)) by (cl_ptree_lookup; reflexivity) end.
  clear Hinit.
  assert (Hloop : forall k b_c o_c m_c le_c t_c le_f m_f out_f,
    doc_chain_k b_pool omobj m_c (sent_b, sent_o) k b_c o_c -> doc_mem_wf b_pool b_ola omobj m_c ->
    le_c ! object_collision._a = Some (Vptr sent_b sent_o) -> le_c ! object_collision._sp4 = Some (Vptr b_c o_c) ->
    exec_stmt function_entry2 (globalenv lp) empty_env le_c m_c
      (match object_collision.f_clear_object_collision.(fn_body) with Ssequence _ w => w | _ => Sskip end)
      t_c le_f m_f out_f ->
    t_c = E0 /\ out_f = Out_normal /\ doc_pool_safe_post b_pool b_ola omobj m_c m_f).
  { induction k as [| k IH]; intros b_c o_c m_c le_c t_c le_f m_f out_f Hch0 Hwf_c Ha_lk Hsp_lk Hw;
      cbn [object_collision.f_clear_object_collision fn_body] in Hw; apply doc_swhile_inv in Hw;
      try clear H H3 H5 H2 Hch Lfirst Hwf H0;
      [inv Hch0 | inversion Hch0 as [| ? ? ? b_n o_n Hal Lnext Hch_r]; subst].
    - cbn [fst snd] in *; destruct Hw as [(? & ? & ? & -> & _ & -> & ->) | (? & ? & ? & ? & ? & ? & Hec & Hbt & _)];
        [exact (conj eq_refl (conj eq_refl (doc_post_refl _ _ _ _ Hwf_c))) | exfalso; exact (doc_ptr_one_same_false _ _ _ _ _ _ _ _ _ _ _ Hsp_lk Ha_lk Hec Hbt)].
    - destruct Hw as [(? & _ & _ & -> & _ & -> & ->) | (? & tb & ttail & leb & mb & ob & _ & _ & Hbd & Hdisp)];
        [exact (conj eq_refl (conj eq_refl (doc_post_refl _ _ _ _ Hwf_c))) |].
      destruct Hdisp as [(Hbr & _) | (_ & Hcont & ->)];
        [exfalso; apply doc_no_break_ret_sound in Hbd; [destruct Hbd as [-> | ->]; inv Hbr | reflexivity] |].
      destruct (cl_seq_assign_inv _ _ _ _ _ _ _ _ _ _ _ Hbd) as (tb1 & mb1 & Hs_nc & Hbd1 & ->).
      inv Hs_nc.
      match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => eapply dj_obj_field_lval in Hl; [destruct Hl as (Eb & Eo & Ebf); subst | exact Hsp_lk | exact Cco | exact F118] end.
      match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in Hc; subst end.
      match goal with Hs : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hs; inv Hs end.
      match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Ha into Hst1 end.
      change (typeof _) with tshort in Hst1.
      apply (doc_assign_loc_val _ tshort _ _ _ _ _ Mint16signed eq_refl) in Hst1.
      rewrite (dj_ptr_add_d_ok Mint16signed m_c b_c o_c 118 _ (proj2 (proj2 Hal)) ltac:(lia)) in Hst1.
      pose proof (doc_store_118_nonneg_post b_pool b_ola omobj m_c b_c o_c _ mb1 Hwf_c Hal doc_se16_zero_nonneg Hst1) as Hp1.
      destruct (cl_seq_assign_inv _ _ _ _ _ _ _ _ _ _ _ Hbd1) as (tb2 & mb2 & Hs_it & Hbd2 & ->).
      inv Hs_it.
      match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => eapply dj_obj_field_lval in Hl; [destruct Hl as (Eb & Eo & Ebf); subst | exact Hsp_lk | exact Cco | exact F112] end.
      match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in Hc; subst end.
      match goal with Hs : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hs; inv Hs end.
      match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Ha into Hst2 end.
      change (typeof _) with tuint in Hst2.
      apply (doc_assign_loc_val _ tuint _ _ _ _ _ Mint32 eq_refl) in Hst2.
      rewrite (dj_ptr_add_d_ok Mint32 mb1 b_c o_c 112 _ (proj2 (proj2 Hal)) ltac:(lia)) in Hst2.
      assert (Hp2 : doc_pool_safe_post b_pool b_ola omobj mb1 mb2)
        by (eapply (doc_store_non118_post b_pool b_ola omobj Mint32 mb1 b_c o_c 112 _ mb2);
            [exact (proj1 (proj2 (proj2 Hp1))) | exact Hal | left; cbn; lia | exact Hst2]).
      inv Hbd2; [| exfalso; match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sifthenelse _ _ _)) _ _ _ _ |- _ =>
        inv H0; [match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
          inv Hi; destruct b; [match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
            inv Hq; match goal with Ha : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => inv Ha; congruence end end
          | match goal with Hk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hk; congruence end] end
        | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end].
      match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sifthenelse _ _ _)) _ _ _ _ |- _ => rename H0 into Hs_ti end.
      match goal with H0 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sset _ _)) _ _ _ _ |- _ => rename H0 into Hs_adv end.
      match type of Hs_ti with exec_stmt _ _ _ _ _ _ ?tb3 ?leb3 ?mb3 _ =>
        assert (Hp3_ok : tb3 = E0 /\ doc_pool_safe_post b_pool b_ola omobj mb2 mb3 /\
          leb3 ! object_collision._a = Some (Vptr sent_b sent_o) /\ leb3 ! object_collision._sp4 = Some (Vptr b_c o_c)) end.
      { destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs_ti) as (vt2 & tti & _ & Hi & ->).
        inv Hi; destruct b.
        - match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
            destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hq) as (vt3 & ta & _ & Ha & ->) end.
          inv Ha.
          match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
            eapply doc_raw_arr_lval in Hl; [destruct Hl as (Eb & Eo & Ebf) | left; reflexivity | cl_ptree_lookup; exact Hsp_lk | exact Cco | exact Cu | exact F136 | exact Hs32 | lia] end.
          match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Has into Hst3 end.
          change (typeof _) with tint in Hst3; rewrite Eb, Eo, Ebf in Hst3.
          apply (doc_assign_loc_val _ tint _ _ _ _ _ Mint32 eq_refl) in Hst3.
          change (136 + 4 * 5) with 156 in Hst3.
          match type of Hst3 with Mem.store _ ?m_s _ _ _ = Some ?mb3 =>
            rewrite (dj_ptr_add_d_ok Mint32 m_s b_c o_c 156 _ (proj2 (proj2 Hal)) ltac:(lia)) in Hst3;
            assert (Hp3 : doc_pool_safe_post b_pool b_ola omobj m_s mb3)
              by (eapply (doc_store_non118_post b_pool b_ola omobj Mint32 m_s b_c o_c 156 _ mb3);
                  [exact (proj1 (proj2 (proj2 Hp2))) | exact Hal | right; left; cbn; lia | exact Hst3]) end.
          refine (conj eq_refl (conj Hp3 (conj _ _))); cl_ptree_lookup; assumption.
        - match goal with Hk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv_sskip Hk end.
          refine (conj eq_refl (conj (doc_post_refl _ _ _ _ (proj1 (proj2 (proj2 Hp2)))) (conj _ _))); cl_ptree_lookup; assumption. }
      destruct Hp3_ok as (-> & Hp3 & Ha3 & Hsp3).
      pose proof (doc_post_trans _ _ _ _ _ _ Hp1 (doc_post_trans _ _ _ _ _ _ Hp2 Hp3)) as Hp123.
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs_adv) as (vt1 & tsh & Het1 & Hs_sp & ->).
      match type of Het1 with eval_expr _ _ _ ?m3 _ _ =>
        assert (Lnext3 : Mem.load Mptr m3 b_c (Ptrofs.unsigned o_c + 96) = Some (Vptr b_n o_n));
        [ destruct Hal as (Hb_eq & Hmod & _); rewrite Hb_eq in *; eapply cl_load_unch; [exact (proj1 (proj2 Hp123)) | | exact Lnext];
          intros i Hi; replace i with (Ptrofs.unsigned o_c + 96 + (i - (Ptrofs.unsigned o_c + 96))) by lia;
          apply doc_safe_next; [exact Hmod | change (size_chunk Mptr) with 4 in Hi; lia] |];
        assert (Hch_r3 : doc_chain_k b_pool omobj m3 (sent_b, sent_o) k b_n o_n)
          by exact (doc_chain_k_unch _ _ _ _ _ _ _ _ (proj1 (proj2 Hp123)) Hch_r) end.
      eapply dj_obj_next_load in Het1; [| exact Hsp3 | exact Cco | exact Cnd | exact Fhdr | exact Fnxt].
      apply dj_ptr_add_96_ok in Het1; [| exact (proj2 (proj2 Hal))]. rewrite Lnext3 in Het1; inv Het1.
      inv Hs_sp; match goal with Hc : eval_expr _ _ _ _ (Ecast _ _) _ |- _ =>
        inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end;
        match goal with Hs : sem_cast _ _ _ _ = Some _ |- _ => cbv [typeof sem_cast classify_cast typeconv remove_attributes tptr Archi.ptr64] in Hs; inv Hs end end.
      eapply IH in Hcont;
        [destruct Hcont as (-> & -> & Hp_tail) | exact Hch_r3 | exact (proj1 (proj2 (proj2 Hp123)))
        | cl_ptree_lookup; exact Ha3 | cl_ptree_lookup; reflexivity].
      exact (conj eq_refl (conj eq_refl (doc_post_trans _ _ _ _ _ _ Hp123 Hp_tail))). }
  destruct (doc_chain_to_k _ _ _ _ _ _ Hch) as [k Hk].
  destruct (Hloop k _ _ _ _ _ _ _ _ Hk Hwf Ha0 Hsp0 Hwhile) as (-> & _ & Hp); exact (conj eq_refl Hp).
Qed.

(* ======================================================================= *)
(* OpMarioGetCollidedObj.v -- Operational ClightBigstep Proof on           *)
(* interaction.f_mario_get_collided_object (#378 item 2(c)).               *)
(* Zero Admitted, zero custom Axiom/Parameter.                             *)
(* ======================================================================= *)
From Coq Require Import Bool List ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Integers Values Events
  Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require interaction.
From SM64.Proofs.Linked Require Import OpInteractStar3Guard.
Local Open Scope Z_scope.

(* Operational ClightBigstep proof on f_mario_get_collided_object *)
Local Lemma load_int16signed_le :
  forall m b ofs n, Mem.load Mint16signed m b ofs = Some (Vint n) -> Int.signed n <= 32767.
Proof.
  intros m b ofs n Hld. apply Mem.load_result in Hld.
  unfold decode_val in Hld. destruct (proj_bytes _); [| discriminate Hld].
  inv Hld. pose proof (Int.sign_ext_range 16 (Int.repr (decode_int l)) ltac:(change Int.zwordsize with 32; lia)).
  change (two_p (16 - 1)) with 32768 in H. lia.
Qed.

Local Lemma ptrofs_col_ofs :
  forall i : int, 0 <= Int.signed i <= 32767 ->
    Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr 120) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints i))) =
    120 + 4 * Int.signed i.
Proof.
  intros i Hi. unfold Ptrofs.add, Ptrofs.mul, Ptrofs.of_ints.
  rewrite (Ptrofs.unsigned_repr (Int.signed i)) by (change Ptrofs.max_unsigned with 4294967295; lia).
  rewrite (Ptrofs.unsigned_repr 4) by (change Ptrofs.max_unsigned with 4294967295; lia).
  rewrite (Ptrofs.unsigned_repr (4 * Int.signed i)) by (change Ptrofs.max_unsigned with 4294967295; lia).
  rewrite (Ptrofs.unsigned_repr 120) by (change Ptrofs.max_unsigned with 4294967295; lia).
  rewrite (Ptrofs.unsigned_repr (120 + 4 * Int.signed i)) by (change Ptrofs.max_unsigned with 4294967295; lia).
  reflexivity.
Qed.

Local Ltac simp_temp :=
  do 6 (try match goal with
  | H : (PTree.set ?k _ _) ! ?k = Some _ |- _ => rewrite PTree.gss in H
  | H : (PTree.set _ _ _) ! _ = Some _ |- _ => rewrite PTree.gso in H by discriminate
  end).

Local Lemma sem_lt_int_short :
  forall ge i n m v,
    sem_binary_operation ge Olt (Vint i) tint (Vint n) tshort m = Some v ->
    v = Val.of_bool (Int.lt i n).
Proof.
  intros ge i n m v H. unfold sem_binary_operation, sem_cmp in H.
  replace (classify_cmp tint tshort) with cmp_default in H by reflexivity.
  unfold sem_binarith in H.
  replace (classify_binarith tint tshort) with (bin_case_i Signed) in H by reflexivity.
  replace (binarith_type (bin_case_i Signed)) with tint in H by reflexivity.
  replace (sem_cast (Vint i) tint tint m) with (Some (Vint i)) in H by reflexivity.
  replace (sem_cast (Vint n) tshort tint m) with (Some (Vint n)) in H by reflexivity.
  cbn iota in H. unfold Int.cmp in H. congruence.
Qed.

Local Lemma sem_eq_val_uint :
  forall ge v b m r,
    sem_binary_operation ge Oeq v tuint (Vint b) tuint m = Some r ->
    bool_val r tint m = Some true ->
    v = Vint b.
Proof.
  intros ge v b m r Hcmp Hb. unfold sem_binary_operation, sem_cmp in Hcmp.
  replace (classify_cmp tuint tuint) with cmp_default in Hcmp by reflexivity.
  unfold sem_binarith in Hcmp.
  replace (classify_binarith tuint tuint) with (bin_case_i Unsigned) in Hcmp by reflexivity.
  replace (binarith_type (bin_case_i Unsigned)) with tuint in Hcmp by reflexivity.
  replace (sem_cast (Vint b) tuint tuint m) with (Some (Vint b)) in Hcmp by reflexivity.
  destruct v; try (cbn in Hcmp; discriminate).
  change (sem_cast (Vint i) tuint tuint m) with (Some (Vint i)) in Hcmp.
  cbn iota in Hcmp. unfold Int.cmpu in Hcmp.
  destruct (Int.eq i b) eqn:Eeq; cbn [Val.of_bool] in Hcmp; inv Hcmp;
  [f_equal; exact (Int.same_if_eq _ _ Eeq) | replace (bool_val Vfalse tint m) with (Some false) in Hb by reflexivity; discriminate Hb].
Qed.

Local Lemma sem_add_int_one :
  forall ge i m v,
    sem_binary_operation ge Oadd (Vint i) tint (Vint (Int.repr 1)) tint m = Some v ->
    v = Vint (Int.add i Int.one).
Proof.
  intros ge i m v H. unfold sem_binary_operation, sem_add in H.
  replace (classify_add tint tint) with add_default in H by reflexivity.
  unfold sem_binarith in H.
  replace (classify_binarith tint tint) with (bin_case_i Signed) in H by reflexivity.
  replace (binarith_type (bin_case_i Signed)) with tint in H by reflexivity.
  replace (sem_cast (Vint i) tint tint m) with (Some (Vint i)) in H by reflexivity.
  replace (sem_cast (Vint (Int.repr 1)) tint tint m) with (Some (Vint (Int.repr 1))) in H by reflexivity.
  cbn iota in H. inv H. reflexivity.
Qed.

Definition mgco_loop_body : statement :=
  match interaction.f_mario_get_collided_object.(fn_body) with Ssequence (Ssequence _ (Sloop b _)) _ => b | _ => Sskip end.
Definition mgco_loop_incr : statement :=
  match interaction.f_mario_get_collided_object.(fn_body) with Ssequence (Ssequence _ (Sloop _ inc)) _ => inc | _ => Sskip end.

Local Lemma exec_mgco_body_spec :
  forall ge e le m bm bmobj n_col it i t le' m' out,
    cenv_has_interaction ge ->
    Mem.load Mptr m bm 136 = Some (Vptr bmobj Ptrofs.zero) ->
    Mem.load Mint16signed m bmobj 118 = Some (Vint n_col) ->
    le ! interaction._m = Some (Vptr bm Ptrofs.zero) ->
    le ! interaction._interactType = Some (Vint it) ->
    le ! interaction._i = Some (Vint i) ->
    0 <= Int.signed i ->
    exec_stmt function_entry2 ge e le m mgco_loop_body t le' m' out ->
    m' = m /\ (
      out = Out_break \/
      (out = Out_normal /\ Int.signed i < Int.signed n_col /\
       le' ! interaction._m = Some (Vptr bm Ptrofs.zero) /\
       le' ! interaction._interactType = Some (Vint it) /\
       le' ! interaction._i = Some (Vint i)) \/
      (exists v, out = Out_return (Some (v, tptr (Tstruct interaction._Object noattr))) /\ Int.signed i < Int.signed n_col /\
       Mem.load Mptr m bmobj (120 + 4 * Int.signed i) = Some v /\
       (forall bo, v = Vptr bo Ptrofs.zero -> Mem.load Mint32 m bo 304 = Some (Vint it)))).
Proof.
  intros ge e le m bm bmobj n_col it i t le' m' out [Hoff [_ Hufo]] Hmo Hnc Hm Hit Hi Hnn Hex.
  pose proof (load_int16signed_le _ _ _ _ Hnc) as Hn_ub.
  assert (Hmo_ge : forall c d bf, PTree.get interaction._MarioState (genv_cenv ge) = Some c ->
                   field_offset (genv_cenv ge) interaction._marioObj (co_members c) = OK (d, bf) -> d = 136 /\ bf = Full)
    by (prove_field_off Hoff interaction._MarioState interaction._marioObj 136).
  assert (Hnc_ge : forall c d bf, PTree.get interaction._Object (genv_cenv ge) = Some c ->
                   field_offset (genv_cenv ge) interaction._numCollidedObjs (co_members c) = OK (d, bf) -> d = 118 /\ bf = Full)
    by (prove_field_off Hoff interaction._Object interaction._numCollidedObjs 118).
  assert (Hco_ge : forall c d bf, PTree.get interaction._Object (genv_cenv ge) = Some c ->
                   field_offset (genv_cenv ge) interaction._collidedObjs (co_members c) = OK (d, bf) -> d = 120 /\ bf = Full)
    by (prove_field_off Hoff interaction._Object interaction._collidedObjs 120).
  assert (Hraw_ge : forall c d bf, PTree.get interaction._Object (genv_cenv ge) = Some c ->
                    field_offset (genv_cenv ge) interaction._rawData (co_members c) = OK (d, bf) -> d = 136 /\ bf = Full)
    by (prove_field_off Hoff interaction._Object interaction._rawData 136).
  assert (Hau_ge : forall c d bf, PTree.get interaction.__727 (genv_cenv ge) = Some c ->
                   union_field_offset (genv_cenv ge) interaction._asU32 (co_members c) = OK (d, bf) -> d = 0 /\ bf = Full)
    by (prove_union_off Hufo interaction._asU32 0).
  Ltac eval_mobj_tac Hmo_ge Hm Hmo :=
    do 5 inv_ev_step; rewrite Hm in *; inv_some_eq; clear_derefs; normalize_cenv;
    match goal with Hc : _ ! interaction._MarioState = Some ?c, Hfd : field_offset _ interaction._marioObj (co_members ?c) = OK (_, _) |- _ =>
      pose proof (Hmo_ge _ _ _ Hc Hfd) as [-> Habs]; clear Habs Hfd end;
    match goal with Ha : access_mode (typeof (Efield _ interaction._marioObj _)) = By_value _ |- _ =>
      cbn [typeof access_mode] in Ha; inv Ha end;
    match goal with Hld : Mem.loadv _ _ _ = Some _ |- _ =>
      cbn [Mem.loadv] in Hld; rewrite ?Ptrofs.add_zero_l, ?Ptrofs.add_zero in Hld;
      change (Ptrofs.unsigned (Ptrofs.repr 136)) with 136 in Hld;
      unfold Mptr in Hld, Hmo; cbn [Archi.ptr64] in Hld, Hmo; rewrite Hmo in Hld; inv Hld end.
  unfold mgco_loop_body in Hex. cbn [interaction.f_mario_get_collided_object fn_body] in Hex.
  inv Hex; [| match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'3 _) _) _ _ _ _ |- _ =>
    inv H; [| match goal with H' : exec_stmt _ _ _ _ _ (Sset interaction._t'3 _) _ _ _ _ |- _ => inv H'; congruence end];
    match goal with H' : exec_stmt _ _ _ _ _ (Sset interaction._t'3 _) _ _ _ _ |- _ => inv H' end;
    match goal with H' : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'4 _) _) _ _ _ _ |- _ =>
      inv H'; [| match goal with H'' : exec_stmt _ _ _ _ _ (Sset interaction._t'4 _) _ _ _ _ |- _ => inv H''; congruence end];
      match goal with H'' : exec_stmt _ _ _ _ _ (Sset interaction._t'4 _) _ _ _ _ |- _ => inv H'' end;
      match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ =>
        inv Hif; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then Sskip else Sbreak) _ _ _ _ |- _ =>
          destruct b; inv Hb; try congruence; split; [reflexivity | left; reflexivity] end end end end].
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'3 _) _) _ _ _ _ |- _ =>
    inv H; [| match goal with H' : exec_stmt _ _ _ _ _ (Sset interaction._t'3 _) _ _ _ _ |- _ => inv H'; congruence end] end.
  match goal with H : exec_stmt _ _ _ _ _ (Sset interaction._t'3 _) _ _ _ _ |- _ => inv H end.
  eval_mobj_tac Hmo_ge Hm Hmo.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'4 _) _) _ _ _ _ |- _ =>
    inv H; [| match goal with H' : exec_stmt _ _ _ _ _ (Sset interaction._t'4 _) _ _ _ _ |- _ => inv H'; congruence end] end.
  match goal with H : exec_stmt _ _ _ _ _ (Sset interaction._t'4 _) _ _ _ _ |- _ => inv H end.
  do 5 inv_ev_step; rewrite PTree.gss in *; inv_some_eq; clear_derefs; normalize_cenv.
  all: try match goal with
  | Hc : _ ! interaction._Object = Some ?c, Hfd : field_offset _ interaction._numCollidedObjs (co_members ?c) = OK (_, Bits _ _ _ _) |- _ =>
      pose proof (Hnc_ge _ _ _ Hc Hfd) as [_ Habs]; discriminate Habs
  | Hc : _ ! interaction._MarioState = Some ?c, Hfd : field_offset _ interaction._marioObj (co_members ?c) = OK (_, Bits _ _ _ _) |- _ =>
      pose proof (Hmo_ge _ _ _ Hc Hfd) as [_ Habs]; discriminate Habs
  end.
  match goal with Hc : _ ! interaction._Object = Some ?c, Hfd : field_offset _ interaction._numCollidedObjs (co_members ?c) = OK _ |- _ =>
    pose proof (Hnc_ge _ _ _ Hc Hfd) as [-> _]; clear Hfd end.
  match goal with Ha : access_mode (typeof (Efield _ interaction._numCollidedObjs _)) = By_value _ |- _ =>
    cbn [typeof access_mode] in Ha; inv Ha end.
  match goal with Hld : Mem.loadv _ _ _ = Some _ |- _ =>
    cbn [Mem.loadv] in Hld; rewrite ?Ptrofs.add_zero_l, ?Ptrofs.add_zero in Hld;
    change (Ptrofs.unsigned (Ptrofs.repr 118)) with 118 in Hld; rewrite Hnc in Hld; inv Hld end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ => inv Hif end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  do 2 (inv_ev_step; simp_temp; rewrite ?Hi in *; inv_some_eq).
  match goal with Hlt : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hlt; apply sem_lt_int_short in Hlt; subst end.
  match goal with Hb : bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof bool_val] in Hb; destruct (Int.lt i n_col) eqn:Elt; cbn [Val.of_bool bool_val] in Hb; inv Hb end;
  try (match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then Sskip else Sbreak) _ _ _ _ |- _ =>
    inv Hbr; try congruence end).
  all: try (split; [reflexivity | left; reflexivity]).
  (* i < n_col -> Sskip, read collidedObjs[i], check rawData.asU32[42] == it *)
  assert (Hi_lt : Int.signed i < Int.signed n_col).
  { unfold Int.lt in Elt. destruct (zlt (Int.signed i) (Int.signed n_col)); [exact l | discriminate Elt]. }
    match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset interaction._t'2 _) _) _) _ _ _ _ |- _ =>
      inv H; [| match goal with H' : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'2 _) _) _ _ _ _ |- _ =>
        inv H'; [| match goal with H'' : exec_stmt _ _ _ _ _ (Sset interaction._t'2 _) _ _ _ _ |- _ => inv H''; congruence end];
        match goal with H'' : exec_stmt _ _ _ _ _ (Sset interaction._t'2 _) _ _ _ _ |- _ => inv H'' end;
        match goal with H'' : exec_stmt _ _ _ _ _ (Sset interaction._object _) _ _ _ _ |- _ => inv H''; congruence end end] end.
    match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'2 _) _) _ _ _ _ |- _ =>
      inv H; [| match goal with H' : exec_stmt _ _ _ _ _ (Sset interaction._t'2 _) _ _ _ _ |- _ => inv H'; congruence end] end.
    match goal with H : exec_stmt _ _ _ _ _ (Sset interaction._t'2 _) _ _ _ _ |- _ => inv H end.
    match goal with H : eval_expr _ _ ?le_cur _ (Efield _ interaction._marioObj _) _ |- _ =>
      let Hm2 := fresh "Hm2" in
      assert (Hm2 : le_cur ! interaction._m = le ! interaction._m) by (rewrite !PTree.gso by discriminate; reflexivity);
      rewrite Hm in Hm2;
      eval_mobj_tac Hmo_ge Hm2 Hmo
    end.
    match goal with H : exec_stmt _ _ _ _ _ (Sset interaction._object _) _ _ _ _ |- _ => inv H end.
    do 9 inv_ev_step; simp_temp; rewrite ?Hi in *; inv_some_eq; clear_derefs; normalize_cenv.
    match goal with Hc : _ ! interaction._Object = Some ?c, Hfd : field_offset _ interaction._collidedObjs (co_members ?c) = OK _ |- _ =>
      pose proof (Hco_ge _ _ _ Hc Hfd) as [-> _]; clear Hfd end.
    match goal with Ha : access_mode (typeof (Ederef _ _)) = By_value _ |- _ => cbn [typeof access_mode] in Ha; inv Ha end.
    match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
      unfold sem_binary_operation, sem_add in Hs; cbn [typeof classify_add] in Hs;
      unfold sem_add_ptr_int in Hs; cbn [Archi.ptr64 sizeof] in Hs; inv Hs end.
    match goal with Hld : Mem.loadv Mptr _ (Vptr _ (Ptrofs.add _ _)) = Some _ |- _ => rename Hld into Hobj_ld end.
    cbn [Mem.loadv] in Hobj_ld. rewrite ?Ptrofs.add_zero_l, ?Ptrofs.add_zero in Hobj_ld.
    change Archi.ptr64 with false in Hobj_ld. cbn iota in Hobj_ld.
    rewrite (ptrofs_col_ofs i ltac:(lia)) in Hobj_ld.
    match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'1 _) _) _ _ _ _ |- _ =>
      inv H; [| match goal with H' : exec_stmt _ _ _ _ _ (Sset interaction._t'1 _) _ _ _ _ |- _ => inv H'; congruence end] end.
    match goal with H : exec_stmt _ _ _ _ _ (Sset interaction._t'1 _) _ _ _ _ |- _ => inv H end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) Sskip) _ _ _ _ |- _ => inv Hif end.
    match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then Sreturn _ else Sskip) _ _ _ _ |- _ => destruct b eqn:Eeq end.
    + (* return _object *)
      match goal with Hbr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hbr end. split; [reflexivity |].
      match goal with Hr : eval_expr _ _ _ _ (Etempvar interaction._object _) _ |- _ =>
        inv Hr; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      simp_temp. inv_some_eq.
      right; right; eexists; split; [reflexivity | split; [exact Hi_lt | split; [exact Hobj_ld |]]].
      intros bo ->.
      match goal with Heq : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ =>
        inv Heq; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      do 2 (match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
        inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
        simp_temp; rewrite ?Hit in *; inv_some_eq).
      match goal with Hcmp : sem_binary_operation _ Oeq _ _ _ _ _ = Some _,
                        Hb : bool_val _ _ _ = Some true |- _ =>
        cbn [typeof] in Hcmp, Hb; pose proof (sem_eq_val_uint _ _ _ _ _ Hcmp Hb) as -> end.
      do 11 inv_ev_step; simp_temp; inv_some_eq; clear_derefs; normalize_cenv.
      match goal with Hc : _ ! interaction._Object = Some ?c, Hfd : field_offset _ interaction._rawData (co_members ?c) = OK _ |- _ =>
        pose proof (Hraw_ge _ _ _ Hc Hfd) as [-> _]; clear Hfd end.
      match goal with Hc : _ ! interaction.__727 = Some ?c, Hfd : union_field_offset _ interaction._asU32 (co_members ?c) = OK _ |- _ =>
        pose proof (Hau_ge _ _ _ Hc Hfd) as [-> _]; clear Hfd end.
      match goal with Ha : access_mode (typeof (Ederef _ tuint)) = By_value _ |- _ => cbn [typeof access_mode] in Ha; inv Ha end.
      match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
        unfold sem_binary_operation, sem_add in Hs; cbn [typeof classify_add] in Hs;
        unfold sem_add_ptr_int in Hs; cbn [Archi.ptr64 sizeof] in Hs; inv Hs end.
      match goal with Hld : Mem.loadv Mint32 _ _ = Some _ |- _ =>
        cbn [Mem.loadv] in Hld; rewrite ?Ptrofs.add_zero_l, ?Ptrofs.add_zero in Hld;
        change (Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr 136)
                  (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 42))))) with 304 in Hld;
        exact Hld end.
    + (* Sskip -> Out_normal *)
      match goal with Hbr : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hbr end.
      split; [reflexivity | right; left; repeat split; try assumption;
      repeat (rewrite PTree.gso by discriminate); assumption].
  all: try match goal with
  | Hc : _ ! interaction._Object = Some ?c, Hfd : field_offset _ interaction._numCollidedObjs (co_members ?c) = OK (_, Bits _ _ _ _) |- _ =>
      pose proof (Hnc_ge _ _ _ Hc Hfd) as [_ Habs]; discriminate Habs
  | Hc : _ ! interaction._Object = Some ?c, Hfd : field_offset _ interaction._collidedObjs (co_members ?c) = OK (_, Bits _ _ _ _) |- _ =>
      pose proof (Hco_ge _ _ _ Hc Hfd) as [_ Habs]; discriminate Habs
  | Hc : _ ! interaction._Object = Some ?c, Hfd : field_offset _ interaction._rawData (co_members ?c) = OK (_, Bits _ _ _ _) |- _ =>
      pose proof (Hraw_ge _ _ _ Hc Hfd) as [_ Habs]; discriminate Habs
  | Hc : _ ! interaction._MarioState = Some ?c, Hfd : field_offset _ interaction._marioObj (co_members ?c) = OK (_, Bits _ _ _ _) |- _ =>
      pose proof (Hmo_ge _ _ _ Hc Hfd) as [_ Habs]; discriminate Habs
  end.
Qed.

Theorem mario_get_collided_object_star_spec :
  forall ge m bm bmobj n_col bo t m',
    cenv_has_interaction ge ->
    Mem.load Mptr m bm 136 = Some (Vptr bmobj Ptrofs.zero) ->
    Mem.load Mint16signed m bmobj 118 = Some (Vint n_col) ->
    eval_funcall function_entry2 ge m (Internal interaction.f_mario_get_collided_object)
      (Vptr bm Ptrofs.zero :: Vint (Int.repr c_INTERACT_STAR_OR_KEY) :: nil) t m' (Vptr bo Ptrofs.zero) ->
    m' = m /\ exists i, 0 <= i < Int.signed n_col /\
      Mem.load Mptr m bmobj (120 + 4 * i) = Some (Vptr bo Ptrofs.zero) /\
      Mem.load Mint32 m bo 304 = Some (Vint (Int.repr c_INTERACT_STAR_OR_KEY)) /\
      Int.and (Int.repr c_INTERACT_STAR_OR_KEY) (Int.repr c_INTERACT_STAR_OR_KEY) <> Int.zero.
Proof.
  intros ge m bm bmobj n_col bo t m' Hce Hmo Hnc Hcall.
  pose proof (load_int16signed_le _ _ _ _ Hnc) as Hn_ub.
  assert (Hloop : forall s e le1 m1 t1 le2 m2 out,
    exec_stmt function_entry2 ge e le1 m1 s t1 le2 m2 out ->
    s = Sloop mgco_loop_body mgco_loop_incr -> m1 = m ->
    le1 ! interaction._m = Some (Vptr bm Ptrofs.zero) ->
    le1 ! interaction._interactType = Some (Vint (Int.repr c_INTERACT_STAR_OR_KEY)) ->
    (exists i0, le1 ! interaction._i = Some (Vint i0) /\ 0 <= Int.signed i0) ->
    (exists v ty, out = Out_return (Some (v, ty)) /\
       sem_cast v ty (tptr (Tstruct interaction._Object noattr)) m2 = Some (Vptr bo Ptrofs.zero)) ->
    m2 = m /\ exists i, 0 <= i < Int.signed n_col /\
      Mem.load Mptr m bmobj (120 + 4 * i) = Some (Vptr bo Ptrofs.zero) /\
      Mem.load Mint32 m bo 304 = Some (Vint (Int.repr c_INTERACT_STAR_OR_KEY))).
  { intros s e le1 m1 t1 le2 m2 out Hex.
    induction Hex; intros Hs Hm1 Hm Hit [i0 [Hi0 Hnn]] [vr [ty [Hout Hsc]]]; try discriminate Hs; inv Hs; subst.
    - (* exec_Sloop_stop1 *)
      destruct (exec_mgco_body_spec _ _ _ _ _ _ _ _ _ _ _ _ _ Hce Hmo Hnc Hm Hit Hi0 Hnn Hex)
        as (Hm2 & [Hout' | [(Hout' & _) | (v & Hout' & Hlt & Hcol & Hraw)]]);
        subst; inv H; try discriminate.
      cbn [sem_cast classify_cast] in Hsc.
      change Archi.ptr64 with false in Hsc. destruct vr; try (cbn in Hsc; discriminate).
      inv Hsc. split; [reflexivity | exists (Int.signed i0); auto].
    - (* exec_Sloop_stop2 *)
      destruct (exec_mgco_body_spec _ _ _ _ _ _ _ _ _ _ _ _ _ Hce Hmo Hnc Hm Hit Hi0 Hnn Hex1)
        as (Hm2 & [Hout' | [(Hout' & Hlt & Hm' & Hit' & Hi') | (v & Hout' & _)]]);
        subst; try (exfalso; inv H; discriminate).
      unfold mgco_loop_incr in Hex2. cbn [interaction.f_mario_get_collided_object fn_body] in Hex2.
      inv Hex2. inv H0.
    - (* exec_Sloop_loop *)
      destruct (exec_mgco_body_spec _ _ _ _ _ _ _ _ _ _ _ _ _ Hce Hmo Hnc Hm Hit Hi0 Hnn Hex1)
        as (Hm2 & [Hout' | [(Hout' & Hlt & Hm' & Hit' & Hi') | (v & Hout' & _)]]);
        subst; try (exfalso; inv H; discriminate).
      unfold mgco_loop_incr in Hex2. cbn [interaction.f_mario_get_collided_object fn_body] in Hex2.
      inv Hex2. do 3 inv_ev_step; rewrite ?Hi' in *; inv_some_eq.
      match goal with Ha : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof] in Ha; apply sem_add_int_one in Ha; subst end.
      assert (Hadd : 0 <= Int.signed (Int.add i0 Int.one)).
      { rewrite Int.add_signed.
        rewrite Int.signed_repr
          by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; change (Int.signed Int.one) with 1; lia).
        change (Int.signed Int.one) with 1. lia. }
      exact (IHHex3 eq_refl eq_refl ltac:(rewrite PTree.gso by discriminate; exact Hm')
               ltac:(rewrite PTree.gso by discriminate; exact Hit')
               ltac:(exists (Int.add i0 Int.one); split; [apply PTree.gss | exact Hadd])
               (ex_intro _ vr (ex_intro _ _ (conj eq_refl Hsc)))). }
  inv Hcall. match goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf end.
  cbn [interaction.f_mario_get_collided_object fn_body fn_vars fn_params fn_temps fn_return
       blocks_of_env bind_parameter_temps create_undef_temps] in *.
  inv_some_eq.
  match goal with Hf : alloc_variables _ _ _ _ _ _ |- _ => inv Hf end.
  match goal with Hfr : Mem.free_list _ _ = Some _ |- _ => cbn in Hfr; inv Hfr end.
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset interaction._i _) _) _) _ _ _ _ |- _ =>
    inv H end.
  - (* exec_Sseq_1: loop exited normally, return NULL *)
    match goal with Hret : exec_stmt _ _ _ _ _ (Sreturn (Some (Ecast _ _))) _ _ _ _ |- _ =>
      inv Hret end.
    match goal with He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    inv_ev_step.
    match goal with Hc : outcome_result_value _ _ _ _ |- _ => inv Hc end.
    match goal with Hs : sem_cast (Vint (Int.repr 0)) _ _ _ = Some _ |- _ =>
      cbn [typeof sem_cast classify_cast] in Hs; change Archi.ptr64 with false in Hs; cbn iota in Hs; inv Hs end.
    match goal with Hs : sem_cast _ _ _ _ = Some (Vptr _ _) |- _ =>
      cbn [typeof sem_cast classify_cast] in Hs; change Archi.ptr64 with false in Hs; cbn iota in Hs; inv Hs end; discriminate.
  - (* exec_Sseq_2: loop returned directly *)
    match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._i _) _) _ _ _ _ |- _ =>
      inv H; [| match goal with H' : exec_stmt _ _ _ _ _ (Sset interaction._i _) _ _ _ _ |- _ => inv H'; congruence end] end.
    match goal with H : exec_stmt _ _ _ _ _ (Sset interaction._i _) _ _ _ _ |- _ => inv H end.
    inv_ev_step.
    match goal with Hrv : outcome_result_value _ _ _ _ |- _ =>
      unfold outcome_result_value in Hrv; destruct out; try contradiction;
      destruct o as [[vr tr]|]; try contradiction; destruct Hrv as [_ Hsc] end.
    match goal with Hl : exec_stmt _ _ _ _ _ (Sloop _ _) _ _ _ _,
                    Hsc : sem_cast ?v ?t _ _ = Some _ |- _ =>
      destruct (Hloop _ _ _ _ _ _ _ _ Hl eq_refl eq_refl
        ltac:(rewrite PTree.gso by discriminate; reflexivity)
        ltac:(rewrite PTree.gso by discriminate; reflexivity)
        ltac:(exists Int.zero; split; [apply PTree.gss | change (Int.signed Int.zero) with 0; lia])
        (ex_intro _ v (ex_intro _ t (conj eq_refl Hsc)))) as [-> [i [Hi [Hcol Hraw]]]] end.
    split; [reflexivity | exists i; split; [exact Hi | split; [exact Hcol | split; [exact Hraw |]]]].
    rewrite Int.and_idem. unfold c_INTERACT_STAR_OR_KEY. discriminate.
Qed.


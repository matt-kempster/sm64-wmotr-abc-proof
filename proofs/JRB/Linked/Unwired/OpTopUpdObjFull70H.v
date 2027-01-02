(* OpTopUpdObjFull70H.v -- Platform rawData lvalues & zero-rot init step.
   All helpers for apply_platform_displacement on jrb_linked_full_70 lp.
   ZERO Admitted, ZERO custom axioms, <= 300 lines. *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario area save_file math_util object_list_processor surface_load
  surface_collision platform_displacement object_collision debug object_helpers.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpSaveChainAndFraming OpSaveFileRestA
  OpTopPartitionAndObjsA OpTopPartitionAndObjsB OpTopPartitionAndObjsC
  OpTopUpdObjFull70A OpTopUpdObjFull70B OpTopUpdObjFull70C OpTopUpdObjFull70E OpTopUpdObjFull70F.
Local Open Scope Z_scope.
Local Lemma pd_seq_norm : forall ge e le m s1 s2 t le' m' out,
  exec_stmt function_entry2 ge e le m (Ssequence s1 s2) t le' m' out ->
  (forall t1 le1 m1 out1, exec_stmt function_entry2 ge e le m s1 t1 le1 m1 out1 -> out1 = Out_normal) ->
  exists t1 t2 le1 m1, exec_stmt function_entry2 ge e le m s1 t1 le1 m1 Out_normal /\
    exec_stmt function_entry2 ge e le1 m1 s2 t2 le' m' out /\ t = t1 ** t2.
Proof.
  intros ge e le m s1 s2 t le' m' out H Hn; inv H; [do 4 eexists; repeat split; eassumption |].
  match goal with Hs : exec_stmt _ _ _ _ _ s1 _ _ _ ?o |- _ => specialize (Hn _ _ _ _ Hs); subst o; contradiction end.
Qed.
(* 3. Union `__727` Layout & Object Raw-Data Lvalue Helpers *)
Local Lemma pd_align_zero : forall n, n > 0 -> align 0 n = 0.
Proof. intros n Hn; unfold align; rewrite Z.add_0_l, Z.div_small by lia; reflexivity. Qed.
Local Lemma pd_u727_chk : forall (ce : composite_env),
  match ce ! platform_displacement.__727 with
  | Some c => match co_members c with
      | Member_plain i1 _ :: Member_plain i2 _ :: Member_plain i3 _ :: Member_plain i4 _ :: _ =>
          Pos.eqb i1 platform_displacement._asU32 && Pos.eqb i2 platform_displacement._asS32 &&
          Pos.eqb i3 platform_displacement._asS16 && Pos.eqb i4 platform_displacement._asF32
      | _ => false end
  | None => false end = true ->
  exists c t1 t2 t3 t4 r, ce ! platform_displacement.__727 = Some c /\
    co_members c = Member_plain platform_displacement._asU32 t1 ::
      Member_plain platform_displacement._asS32 t2 ::
      Member_plain platform_displacement._asS16 t3 ::
      Member_plain platform_displacement._asF32 t4 :: r.
Proof.
  intros ce H; destruct (ce ! platform_displacement.__727) as [c|] eqn:E; [| discriminate];
  destruct (co_members c) as [| [i1 t1 | ? ? ?] [| [i2 t2 | ? ? ?] [| [i3 t3 | ? ? ?] [| [i4 t4 | ? ? ?] r]]]] eqn:Hm; try discriminate;
  repeat match goal with H0 : (_ && _)%bool = true |- _ => apply andb_prop in H0 as [? ?] end;
  repeat match goal with H0 : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in H0 end; subst;
  exists c, t1, t2, t3, t4, r; auto.
Qed.
Lemma pd_union727_ok : forall lp,
  jrb_linked_full_70 lp ->
  exists co_u, (genv_cenv (globalenv lp)) ! platform_displacement.__727 = Some co_u /\
    union_field_offset (genv_cenv (globalenv lp)) platform_displacement._asS32 (co_members co_u) = OK (0, Full) /\
    union_field_offset (genv_cenv (globalenv lp)) platform_displacement._asF32 (co_members co_u) = OK (0, Full).
Proof.
  intros lp H70; pose proof (po70_LO_pd lp H70) as Lpd.
  destruct (pd_u727_chk (prog_comp_env platform_displacement.prog) (ltac:(vm_compute; reflexivity)))
    as (cu & t1 & t2 & t3 & t4 & r & Eu & Hm).
  exists cu; split; [exact (linkorder_genv_cenv_extends lp _ _ _ Lpd Eu) |].
  rewrite Hm; split; cbn [union_field_offset name_member].
  - destruct (ident_eq platform_displacement._asS32 platform_displacement._asU32) as [He|]; [vm_compute in He; discriminate |].
    destruct (ident_eq platform_displacement._asS32 platform_displacement._asS32) as [_|Hn]; [| exfalso; exact (Hn eq_refl)].
    unfold layout_field; rewrite pd_align_zero by (unfold bitalignof; pose proof (alignof_pos (genv_cenv (globalenv lp)) t2); lia); reflexivity.
  - destruct (ident_eq platform_displacement._asF32 platform_displacement._asU32) as [He|]; [vm_compute in He; discriminate |].
    destruct (ident_eq platform_displacement._asF32 platform_displacement._asS32) as [He|]; [vm_compute in He; discriminate |].
    destruct (ident_eq platform_displacement._asF32 platform_displacement._asS16) as [He|]; [vm_compute in He; discriminate |].
    destruct (ident_eq platform_displacement._asF32 platform_displacement._asF32) as [_|Hn]; [| exfalso; exact (Hn eq_refl)].
    unfold layout_field; rewrite pd_align_zero by (unfold bitalignof; pose proof (alignof_pos (genv_cenv (globalenv lp)) t4); lia); reflexivity.
Qed.
Lemma pd_obj_raw_lval : forall (ge : genv) e le m b_pool op co_obj co_u fld ety k loc ofs bf,
  le ! platform_displacement._platform = Some (Vptr b_pool op) ->
  (genv_cenv ge) ! object_list_processor._Object = Some co_obj ->
  field_offset (genv_cenv ge) object_list_processor._rawData (co_members co_obj) = OK (136, Full) ->
  (genv_cenv ge) ! platform_displacement.__727 = Some co_u ->
  union_field_offset (genv_cenv ge) fld (co_members co_u) = OK (0, Full) ->
  (fld = platform_displacement._asS32 /\ ety = tint \/ fld = platform_displacement._asF32 /\ ety = tfloat) ->
  0 <= k < 80 ->
  eval_lvalue ge e le m
    (Ederef (Ebinop Oadd
      (Efield (Efield (Ederef (Etempvar platform_displacement._platform (tptr (Tstruct object_list_processor._Object noattr)))
                              (Tstruct object_list_processor._Object noattr))
                      object_list_processor._rawData (Tunion platform_displacement.__727 noattr))
              fld (tarray ety 80))
      (Econst_int (Int.repr k) tint) (tptr ety)) ety) loc ofs bf ->
  loc = b_pool /\ Ptrofs.unsigned ofs = Ptrofs.unsigned (Ptrofs.add op (Ptrofs.repr (136 + 4 * k))) /\ bf = Full.
Proof.
  intros ge e le m b_pool op co_obj co_u fld ety k loc ofs bf Hpl Cco Frd Cu Fu Hfety Hk Hl.
  inv Hl.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv Hb; [| match goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  match goal with Hf : eval_expr _ _ _ _ (Efield (Efield _ _ _) _ _) _ |- _ =>
    inv Hf;
    match goal with Hlf : eval_lvalue _ _ _ _ (Efield (Efield _ _ _) _ _) _ _ _ |- _ =>
      inv Hlf; cbn [typeof] in *; try discriminate; match goal with E : Tunion _ _ = Tunion _ _ |- _ => inv E end end;
    rewrite Cu in *; match goal with E : Some _ = Some _ |- _ => inv E end;
    rewrite Fu in *; match goal with E : OK _ = OK _ |- _ => inv E end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate end end.
  match goal with Hf2 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
    inv Hf2;
    match goal with Hlf2 : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
      inv Hlf2; cbn [typeof] in *; try discriminate; match goal with E : Tstruct _ _ = Tstruct _ _ |- _ => inv E end end;
    rewrite Cco in *; match goal with E : Some _ = Some _ |- _ => inv E end;
    rewrite Frd in *; match goal with E : OK _ = OK _ |- _ => inv E end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate end end.
  match goal with Hd : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
    inv Hd; match goal with Hld : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hld end;
    match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ => inv Hdr; cbn [typeof access_mode] in *; try discriminate end end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    inv Ht; [| match goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
    rewrite Hpl in *; match goal with E : Some _ = Some _ |- _ => inv E end end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv Hc; [| match goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  destruct Hfety as [[-> ->] | [-> ->]];
  lazymatch goal with Hbo : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    unfold sem_binary_operation, sem_add in Hbo;
    (replace (classify_add (tarray tint 80) tint) with (add_case_pi tint Signed) in Hbo by reflexivity ||
     replace (classify_add (tarray tfloat 80) tint) with (add_case_pi tfloat Signed) in Hbo by reflexivity);
    cbn iota in Hbo; unfold sem_add_ptr_int in Hbo; cbn [Archi.ptr64 ptrofs_of_int sizeof] in Hbo; inv Hbo end;
  repeat split; try reflexivity;
  assert (Hmu : Ptrofs.max_unsigned = 4294967295) by (vm_compute; reflexivity);
  rewrite !Ptrofs.add_assoc, Ptrofs.add_zero_l; f_equal; f_equal;
  replace (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr k))) with (Ptrofs.repr (4 * k))
    by (unfold Ptrofs.of_ints; rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia);
        unfold Ptrofs.mul; rewrite !Ptrofs.unsigned_repr by lia; reflexivity);
  unfold Ptrofs.add; rewrite !Ptrofs.unsigned_repr by lia; reflexivity.
Qed.
Lemma pd_eval_local_arr_lval : forall (ge : genv) e le m id b ty k loc ofs bf,
  e ! id = Some (b, tarray ty 3) -> 0 <= k <= 2 ->
  eval_lvalue ge e le m (Ederef (Ebinop Oadd (Evar id (tarray ty 3)) (Econst_int (Int.repr k) tint) (tptr ty)) ty) loc ofs bf ->
  loc = b /\ ofs = Ptrofs.mul (Ptrofs.repr (sizeof (genv_cenv ge) ty)) (Ptrofs.of_ints (Int.repr k)) /\ bf = Full.
Proof.
  intros ge e le m id b ty k loc ofs bf He Hk Hl; inv Hl.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv Hb; [| match goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  match goal with Hv : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
    inv Hv; lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hlv; [rewrite He in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | congruence] end;
    match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ => inv Hdr; cbn [typeof access_mode] in *; try discriminate end end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc; [| match goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  lazymatch goal with Hbo : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    unfold sem_binary_operation, sem_add in Hbo;
    replace (classify_add (tarray ty 3) tint) with (add_case_pi ty Signed) in Hbo by reflexivity;
    cbn iota in Hbo; unfold sem_add_ptr_int in Hbo; cbn [Archi.ptr64 ptrofs_of_int] in Hbo; inv Hbo end.
  rewrite Ptrofs.add_zero_l; auto.
Qed.
Lemma pd_eval_local_addrof : forall (ge : genv) e le m id b ty v,
  e ! id = Some (b, ty) ->
  eval_expr ge e le m (Eaddrof (Evar id ty) (tptr ty)) v -> v = Vptr b Ptrofs.zero.
Proof.
  intros ge e le m id b ty v He Hv; inv Hv; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
  match goal with H : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv H; [rewrite He in *; match goal with E : Some _ = Some _ |- _ => inv E end; reflexivity | congruence] end.
Qed.
(* 4. `apply_platform_displacement` & `apply_mario_platform_displacement`   *)
(*    Non-NULL Translational Step (exact float32 pos + full framing!)       *)
Local Lemma pd_load_add_ok : forall m b op k ch v,
  Ptrofs.unsigned op + 608 <= Ptrofs.modulus -> 0 <= k < 80 ->
  Mem.load ch m b (Ptrofs.unsigned op + 136 + 4 * k) = Some v ->
  Mem.load ch m b (Ptrofs.unsigned (Ptrofs.add op (Ptrofs.repr (136 + 4 * k)))) = Some v.
Proof.
  intros m b op k ch v Hop Hk Hl.
  pose proof (Ptrofs.unsigned_range op) as Hr.
  assert (Hmu : Ptrofs.max_unsigned = 4294967295) by (vm_compute; reflexivity).
  assert (Hm : Ptrofs.modulus = 4294967296) by (vm_compute; reflexivity).
  rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr (136 + 4 * k)) by lia.
  rewrite Ptrofs.unsigned_repr by lia.
  replace (Ptrofs.unsigned op + (136 + 4 * k)) with (Ptrofs.unsigned op + 136 + 4 * k) by lia; exact Hl.
Qed.
Lemma pd_rot_init_step : forall (ge : genv) e le m b_pool op brot co_obj co_u t tid k m' le' out,
  le ! platform_displacement._platform = Some (Vptr b_pool op) ->
  e ! platform_displacement._rotation = Some (brot, tarray tshort 3) ->
  (genv_cenv ge) ! object_list_processor._Object = Some co_obj ->
  field_offset (genv_cenv ge) object_list_processor._rawData (co_members co_obj) = OK (136, Full) ->
  (genv_cenv ge) ! platform_displacement.__727 = Some co_u ->
  union_field_offset (genv_cenv ge) platform_displacement._asS32 (co_members co_u) = OK (0, Full) ->
  0 <= k <= 2 ->
  Ptrofs.unsigned op + 608 <= Ptrofs.modulus ->
  Mem.load Mint32 m b_pool (Ptrofs.unsigned op + 136 + 4 * (35 + k)) = Some (Vint Int.zero) ->
  exec_stmt function_entry2 ge e le m
    (Ssequence
      (Sset tid (Ederef (Ebinop Oadd
        (Efield (Efield (Ederef (Etempvar platform_displacement._platform (tptr (Tstruct object_list_processor._Object noattr)))
                                (Tstruct object_list_processor._Object noattr))
                        object_list_processor._rawData (Tunion platform_displacement.__727 noattr))
                platform_displacement._asS32 (tarray tint 80))
        (Econst_int (Int.repr (35 + k)) tint) (tptr tint)) tint))
      (Sassign (Ederef (Ebinop Oadd (Evar platform_displacement._rotation (tarray tshort 3))
        (Econst_int (Int.repr k) tint) (tptr tshort)) tshort) (Etempvar tid tint)))
    t le' m' out ->
  out = Out_normal /\ t = E0 /\
  Mem.store Mint16signed m brot (2 * k) (Vint Int.zero) = Some m' /\
  le' = PTree.set tid (Vint Int.zero) le.
Proof.
  intros ge e le m b_pool op brot co_obj co_u t tid k m' le' out Hpl Erot Cco Frd Cu Fu Hk Hop Lav Hx.
  eapply pd_seq_norm in Hx; [| intros ? ? ? ? Hs; inv Hs; reflexivity].
  destruct Hx as (t1 & t2 & le1 & m1 & Hs & Ha & ->); inv Hs; inv Ha.
  assert (H35 : 0 <= 35 + k < 80) by lia.
  inv H7.
  eapply pd_obj_raw_lval in H;
    [| exact Hpl | exact Cco | exact Frd | exact Cu | exact Fu | exact (or_introl (conj eq_refl eq_refl)) | exact H35].
  destruct H as (-> & Ho & ->).
  inv H0; cbn [typeof access_mode] in *; try discriminate.
  match goal with Hch : access_mode tint = By_value _ |- _ => cbn [access_mode] in Hch; inv Hch end.
  match goal with Hl : Mem.loadv Mint32 _ _ = Some v |- _ => unfold Mem.loadv in Hl; rewrite Ho in Hl; rename Hl into H4 end.
  eapply pd_load_add_ok in Lav; [| exact Hop | exact H35].
  assert (Hv : v = Vint Int.zero).
  { destruct Hk as [Hk0 Hk2]; assert (k = 0 \/ k = 1 \/ k = 2) as [-> | [-> | ->]] by lia.
    - change (Ptrofs.add op (Ptrofs.repr (136 + 4 * (35 + 0)))) with (Ptrofs.add op (Ptrofs.repr 276)) in Lav.
      assert (He : Mem.load Mint32 m1 b_pool (Ptrofs.unsigned (Ptrofs.add op (Ptrofs.repr 276))) = Some v) by exact H4.
      rewrite Lav in He; inv He; reflexivity.
    - change (Ptrofs.add op (Ptrofs.repr (136 + 4 * (35 + 1)))) with (Ptrofs.add op (Ptrofs.repr 280)) in Lav.
      assert (He : Mem.load Mint32 m1 b_pool (Ptrofs.unsigned (Ptrofs.add op (Ptrofs.repr 280))) = Some v) by exact H4.
      rewrite Lav in He; inv He; reflexivity.
    - change (Ptrofs.add op (Ptrofs.repr (136 + 4 * (35 + 2)))) with (Ptrofs.add op (Ptrofs.repr 284)) in Lav.
      assert (He : Mem.load Mint32 m1 b_pool (Ptrofs.unsigned (Ptrofs.add op (Ptrofs.repr 284))) = Some v) by exact H4.
      rewrite Lav in He; inv He; reflexivity. }
  subst v.
  eapply pd_eval_local_arr_lval in H1; [| exact Erot | exact Hk].
  destruct H1 as (-> & Hof & ->).
  inv H2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  match goal with Hlk : (PTree.set _ _ _) ! _ = Some _ |- _ => rewrite PTree.gss in Hlk; inv Hlk end.
  cbn [typeof sem_cast classify_cast] in H6; inv H6.
  inv H12; cbn [typeof access_mode] in *; try discriminate.
  match goal with Hch : access_mode tshort = By_value _ |- _ => cbn [access_mode] in Hch; inv Hch end.
  lazymatch goal with Hs : Mem.storev _ _ _ _ = Some m' |- _ =>
    unfold Mem.storev in Hs; cbn [sizeof] in Hs;
    replace (Int.sign_ext 16 Int.zero) with Int.zero in Hs by (apply Int.same_if_eq; vm_compute; reflexivity);
    destruct Hk as [Hk0 Hk2]; assert (k = 0 \/ k = 1 \/ k = 2) as [-> | [-> | ->]] by lia;
    [ change (Ptrofs.unsigned (Ptrofs.mul (Ptrofs.repr 2) (Ptrofs.of_ints (Int.repr 0)))) with 0 in Hs
    | change (Ptrofs.unsigned (Ptrofs.mul (Ptrofs.repr 2) (Ptrofs.of_ints (Int.repr 1)))) with 2 in Hs
    | change (Ptrofs.unsigned (Ptrofs.mul (Ptrofs.repr 2) (Ptrofs.of_ints (Int.repr 2)))) with 4 in Hs ];
    rewrite E0_left; cbn [Z.mul]; repeat split; try reflexivity; exact Hs end.
Qed.
Lemma pd_eval_local_var_load : forall (ge : genv) e le m id b ty ch v,
  e ! id = Some (b, ty) -> access_mode ty = By_value ch ->
  eval_expr ge e le m (Evar id ty) v -> Mem.load ch m b 0 = Some v.
Proof.
  intros ge e le m id b ty ch v He Ham Hv; inv Hv;
  match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
    inv Hl; [rewrite He in *; match goal with E : Some _ = Some _ |- _ => inv E end | congruence] end;
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    inv Hd; cbn [typeof] in *; rewrite Ham in *; try discriminate;
    match goal with E : By_value _ = By_value _ |- _ => inv E end;
    unfold Mem.loadv in *; rewrite Ptrofs.unsigned_zero in *; assumption end.
Qed.

(* ======================================================================= *)
(* OpTopUpdObjFull70I.v -- Reusable `ClightBigstep` helpers for Target 3   *)
(* (`apply_mario_platform_displacement` non-NULL translational step).      *)
(* ZERO `Admitted`, ZERO custom axioms, <= 250 lines.                      *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  object_list_processor platform_displacement.
From SM64.Proofs.Linked Require Import
  OpTopUpdObjFull70H.
Local Open Scope Z_scope.

Lemma pi_seq_norm : forall ge e le m s1 s2 t le' m' out,
  exec_stmt function_entry2 ge e le m (Ssequence s1 s2) t le' m' out ->
  (forall t1 le1 m1 out1, exec_stmt function_entry2 ge e le m s1 t1 le1 m1 out1 -> out1 = Out_normal) ->
  exists t1 t2 le1 m1, exec_stmt function_entry2 ge e le m s1 t1 le1 m1 Out_normal /\
    exec_stmt function_entry2 ge e le1 m1 s2 t2 le' m' out /\ t = t1 ** t2.
Proof.
  intros ge e le m s1 s2 t le' m' out H Hn; inv H; [do 4 eexists; repeat split; eassumption |].
  match goal with Hs : exec_stmt _ _ _ _ _ s1 _ _ _ ?o |- _ => specialize (Hn _ _ _ _ Hs); subst o; contradiction end.
Qed.

Lemma pi_eval_gvar_lval : forall (ge : genv) e le m id ty b loc ofs bf,
  e ! id = None -> Genv.find_symbol ge id = Some b ->
  eval_lvalue ge e le m (Evar id ty) loc ofs bf -> loc = b /\ ofs = Ptrofs.zero /\ bf = Full.
Proof. intros ge e le m id ty b loc ofs bf He Hs Hl; inv Hl; [congruence | rewrite Hs in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end; auto]. Qed.

Lemma pi_eval_gvar_load : forall (ge : genv) e le m id ty ch b v,
  e ! id = None -> Genv.find_symbol ge id = Some b -> access_mode ty = By_value ch ->
  eval_expr ge e le m (Evar id ty) v -> Mem.load ch m b 0 = Some v.
Proof.
  intros ge e le m id ty ch b v He Hs Ham Hv; inv Hv;
  lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [congruence | rewrite Hs in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end] end;
  lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof] in *; try rewrite Ham in *; try discriminate; lazymatch goal with E : By_value _ = By_value _ |- _ => inv E end; unfold Mem.loadv in *; rewrite Ptrofs.unsigned_zero in *; assumption end.
Qed.

Lemma pi_eval_gfun : forall (ge : genv) e le m id ty b v,
  e ! id = None -> Genv.find_symbol ge id = Some b -> (exists ps r cc, ty = Tfunction ps r cc) ->
  eval_expr ge e le m (Evar id ty) v -> v = Vptr b Ptrofs.zero.
Proof.
  intros ge e le m id ty b v He Hs (ps & r & cc & ->) Hv; inv Hv;
  lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [congruence | rewrite Hs in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end] end;
  lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn in *; try discriminate; reflexivity end.
Qed.

Lemma pi_alloc_unch : forall (ge : genv) e m vars e' m' (W : block -> Z -> Prop),
  (forall b o, W b o -> Mem.valid_block m b) -> alloc_variables ge e m vars e' m' ->
  Mem.unchanged_on W m m'.
Proof.
  intros ge e m vars e' m' W Hv Hal; revert Hv; induction Hal; intro Hv; [apply Mem.unchanged_on_refl |].
  eapply Mem.unchanged_on_trans;
  [eapply Mem.alloc_unchanged_on; eassumption
  | apply IHHal; intros b o Hw; exact (Mem.valid_block_alloc _ _ _ _ _ H _ (Hv b o Hw))].
Qed.

Lemma pi_free_unch : forall (W : block -> Z -> Prop) l m m',
  (forall b lo hi, In (b, lo, hi) l -> forall o, ~ W b o) ->
  Mem.free_list m l = Some m' -> Mem.unchanged_on W m m'.
Proof.
  induction l as [| [[b lo] hi] r IH]; intros m m' Hne Hfr; cbn in Hfr; [inv Hfr; apply Mem.unchanged_on_refl |].
  destruct (Mem.free m b lo hi) as [m1|] eqn:Ef; [| discriminate].
  eapply Mem.unchanged_on_trans;
  [eapply Mem.free_unchanged_on; [exact Ef | intros i _ Hw; exact (Hne _ _ _ (or_introl eq_refl) i Hw)]
  | eapply IH; [intros; eapply Hne; right; eassumption | exact Hfr]].
Qed.

Lemma pi_load_short_arr : forall (ge : genv) e le m id b k v,
  e ! id = Some (b, tarray tshort 3) -> 0 <= k <= 2 ->
  eval_expr ge e le m (Ederef (Ebinop Oadd (Evar id (tarray tshort 3)) (Econst_int (Int.repr k) tint) (tptr tshort)) tshort) v ->
  Mem.load Mint16signed m b (2 * k) = Some v.
Proof.
  intros ge e le m id b k v He Hk Hv; inv Hv.
  eapply pd_eval_local_arr_lval in H; [| exact He | exact Hk].
  destruct H as (-> & Hof & ->).
  inv H0; cbn [typeof access_mode] in *; try discriminate.
  match goal with Hch : access_mode tshort = By_value _ |- _ => cbn [access_mode] in Hch; inv Hch end.
  destruct Hk as [Hk0 Hk2]; assert (k = 0 \/ k = 1 \/ k = 2) as [-> | [-> | ->]] by lia;
  [ change (Ptrofs.unsigned (Ptrofs.mul (Ptrofs.repr (sizeof ge tshort)) (Ptrofs.of_ints (Int.repr 0)))) with 0 in *
  | change (Ptrofs.unsigned (Ptrofs.mul (Ptrofs.repr (sizeof ge tshort)) (Ptrofs.of_ints (Int.repr 1)))) with 2 in *
  | change (Ptrofs.unsigned (Ptrofs.mul (Ptrofs.repr (sizeof ge tshort)) (Ptrofs.of_ints (Int.repr 2)))) with 4 in * ];
  exact H1.
Qed.

Lemma pi_add_vel_step : forall (ge : genv) e le m id b_id b_pool op co_obj co_u t tid1 tid2 k m' le' out,
  e ! id = Some (b_id, tfloat) ->
  le ! platform_displacement._platform = Some (Vptr b_pool op) ->
  (genv_cenv ge) ! object_list_processor._Object = Some co_obj ->
  field_offset (genv_cenv ge) object_list_processor._rawData (co_members co_obj) = OK (136, Full) ->
  (genv_cenv ge) ! platform_displacement.__727 = Some co_u ->
  union_field_offset (genv_cenv ge) platform_displacement._asF32 (co_members co_u) = OK (0, Full) ->
  0 <= k < 80 -> tid1 <> tid2 ->
  exec_stmt function_entry2 ge e le m
    (Ssequence (Sset tid1 (Evar id tfloat))
      (Ssequence
        (Sset tid2 (Ederef (Ebinop Oadd
          (Efield (Efield (Ederef (Etempvar platform_displacement._platform (tptr (Tstruct object_list_processor._Object noattr)))
                                  (Tstruct object_list_processor._Object noattr))
                          object_list_processor._rawData (Tunion platform_displacement.__727 noattr))
                  platform_displacement._asF32 (tarray tfloat 80))
          (Econst_int (Int.repr k) tint) (tptr tfloat)) tfloat))
        (Sassign (Evar id tfloat) (Ebinop Oadd (Etempvar tid1 tfloat) (Etempvar tid2 tfloat) tfloat))))
    t le' m' out ->
  out = Out_normal /\ t = E0 /\
  exists f1 f2,
    Mem.load Mfloat32 m b_id 0 = Some (Vsingle f1) /\
    Mem.store Mfloat32 m b_id 0 (Vsingle (Float32.add f1 f2)) = Some m' /\
    le' = PTree.set tid2 (Vsingle f2) (PTree.set tid1 (Vsingle f1) le).
Proof.
  intros ge e le m id b_id b_pool op co_obj co_u t tid1 tid2 k m' le' out Eid Hpl Cco Frd Cu Fu Hk Hne Hx.
  eapply pi_seq_norm in Hx; [| intros ? ? ? ? Hs; inv Hs; reflexivity].
  destruct Hx as (t1 & tr1 & le1 & m1 & Hs1 & Hx2 & ->); inv Hs1.
  eapply pi_seq_norm in Hx2; [| intros ? ? ? ? Hs; inv Hs; reflexivity].
  destruct Hx2 as (t2 & t3 & le2 & m2 & Hs2 & Ha & ->); inv Hs2; inv Ha.
  match goal with Ev : eval_expr _ _ _ _ (Evar id tfloat) _ |- _ =>
    pose proof (pd_eval_local_var_load _ _ _ _ _ _ _ _ _ Eid eq_refl Ev) as L1 end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar id tfloat) _ _ _ |- _ =>
    inv Hl; [rewrite Eid in *; match goal with E : Some _ = Some _ |- _ => inv E end | congruence] end.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ tfloat) _ |- _ => inv Hb; [| match goal with H0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H0 end] end.
  repeat match goal with Ht : eval_expr _ _ _ _ (Etempvar _ tfloat) _ |- _ =>
    inv Ht; [| match goal with H0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H0 end] end.
  repeat match goal with Hlk : (PTree.set _ _ _) ! _ = Some _ |- _ =>
    first [rewrite PTree.gss in Hlk; inv Hlk | rewrite PTree.gso in Hlk by (exact Hne || exact (not_eq_sym Hne))] end.
  cbn [typeof] in *.
  match goal with Hbo : sem_binary_operation _ Oadd ?va tfloat ?vb tfloat _ = Some _ |- _ =>
    destruct va; destruct vb; cbn [sem_binary_operation sem_add classify_add sem_binarith classify_binarith sem_cast classify_cast] in Hbo; try discriminate; inv Hbo end.
  match goal with Hca : sem_cast (Vsingle _) tfloat tfloat _ = Some _ |- _ => cbn [sem_cast classify_cast] in Hca; inv Hca end.
  match goal with Has : assign_loc _ tfloat _ _ _ Full _ _ |- _ => inv Has; cbn [access_mode] in *; try discriminate; unfold Mem.storev in * end.
  match goal with Hch : access_mode tfloat = By_value _ |- _ => cbn [access_mode] in Hch; inv Hch end.
  rewrite Ptrofs.unsigned_zero in *.
  rewrite !E0_left; repeat split; try reflexivity; eexists _, _; split; [exact L1 | split; [eassumption | reflexivity]].
Qed.

Lemma pi_ampd_cond_noop : forall ge le m le' m' t out,
  exec_stmt function_entry2 ge empty_env le m
    (Ssequence
      (Ssequence
        (Sset platform_displacement._t'3 (Evar platform_displacement._gTimeStopState tuint))
        (Sifthenelse (Eunop Onotbool (Ebinop Oand (Etempvar platform_displacement._t'3 tuint)
          (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 6) tint) tint) tuint) tint)
          (Ssequence
            (Sset platform_displacement._t'4 (Evar platform_displacement._gMarioObject (tptr (Tstruct object_list_processor._Object noattr))))
            (Sset platform_displacement._t'1 (Ecast (Ebinop One (Etempvar platform_displacement._t'4 (tptr (Tstruct object_list_processor._Object noattr)))
              (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint) tbool)))
          (Sset platform_displacement._t'1 (Econst_int (Int.repr 0) tint))))
      (Sifthenelse (Etempvar platform_displacement._t'1 tint)
        (Sset platform_displacement._t'2 (Ecast (Ebinop One (Etempvar platform_displacement._platform (tptr (Tstruct object_list_processor._Object noattr)))
          (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint) tbool))
        (Sset platform_displacement._t'2 (Econst_int (Int.repr 0) tint))))
    t le' m' out ->
  out = Out_normal /\ t = E0 /\ m' = m /\ le' ! platform_displacement._platform = le ! platform_displacement._platform.
Proof.
  intros ge le m le' m' t out H.
  eapply pi_seq_norm in H; [| intros ? ? ? ? H1; inv H1;
    [ match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
        inv Hi; destruct b;
        [ match goal with Hb : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
            inv Hb; [match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; reflexivity end
                    | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end
        | match goal with Hb : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hb; reflexivity end ] end
    | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end ]].
  destruct H as (t1 & t2 & le1 & m1 & H1 & H2 & ->).
  inv H1; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; contradiction end].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset platform_displacement._t'3 _) _ _ _ _,
                  Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hs; inv Hi end.
  destruct b.
  - match goal with Hb : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
      inv Hb; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; contradiction end];
      match goal with Ha : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _, Hb0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Ha; inv Hb0 end end;
    inv H2; destruct b; match goal with Hb : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hb end;
    rewrite !E0_left; repeat split; try reflexivity;
    repeat rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity); reflexivity.
  - match goal with Hb : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hb end;
    inv H2; destruct b; match goal with Hb : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hb end;
    rewrite !E0_left; repeat split; try reflexivity;
    repeat rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity); reflexivity.
Qed.

Lemma pi_rot_check_zero : forall ge e le m b6 t le' m' out,
  e ! platform_displacement._rotation = Some (b6, tarray tshort 3) ->
  (forall k, 0 <= k <= 2 -> Mem.load Mint16signed m b6 (2 * k) = Some (Vint Int.zero)) ->
  le ! platform_displacement._isMario = Some (Vint Int.one) ->
  exec_stmt function_entry2 ge e le m
    (Ssequence
      (Ssequence
        (Sset platform_displacement._t'33
          (Ederef (Ebinop Oadd (Evar platform_displacement._rotation (tarray tshort 3))
            (Econst_int (Int.repr 0) tint) (tptr tshort)) tshort))
        (Sifthenelse (Ebinop One (Etempvar platform_displacement._t'33 tshort) (Econst_int (Int.repr 0) tint) tint)
          (Sset platform_displacement._t'1 (Econst_int (Int.repr 1) tint))
          (Ssequence
            (Sset platform_displacement._t'34
              (Ederef (Ebinop Oadd (Evar platform_displacement._rotation (tarray tshort 3))
                (Econst_int (Int.repr 1) tint) (tptr tshort)) tshort))
            (Sset platform_displacement._t'1
              (Ecast (Ebinop One (Etempvar platform_displacement._t'34 tshort) (Econst_int (Int.repr 0) tint) tint) tbool)))))
      (Sifthenelse (Etempvar platform_displacement._t'1 tint)
        (Sset platform_displacement._t'2 (Econst_int (Int.repr 1) tint))
        (Ssequence
          (Sset platform_displacement._t'32
            (Ederef (Ebinop Oadd (Evar platform_displacement._rotation (tarray tshort 3))
              (Econst_int (Int.repr 2) tint) (tptr tshort)) tshort))
          (Sset platform_displacement._t'2
            (Ecast (Ebinop One (Etempvar platform_displacement._t'32 tshort) (Econst_int (Int.repr 0) tint) tint) tbool)))))
    t le' m' out ->
  out = Out_normal /\ t = E0 /\ m' = m /\
  le' ! platform_displacement._t'2 = Some (Vint Int.zero) /\
  le' ! platform_displacement._isMario = Some (Vint Int.one).
Proof.
  intros ge e le m b6 t le' m' out He Lrot HisM Hrc.
  eapply pi_seq_norm in Hrc; [| intros ? ? ? ? H0; inv H0;
    [ match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
        inv Hi; destruct b;
        [ match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; reflexivity end
        | match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
            inv Hq; [match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; reflexivity end
                    | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end ] end
    | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end ]].
  destruct Hrc as (t1 & t2 & le1 & m1 & H1 & H2 & ->).
  inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _, Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hs; inv Hi end.
  assert (Hld_r : forall le0 k v, 0 <= k <= 2 ->
    eval_expr ge e le0 m2 (Ederef (Ebinop Oadd (Evar platform_displacement._rotation (tarray tshort 3)) (Econst_int (Int.repr k) tint) (tptr tshort)) tshort) v ->
    v = Vint Int.zero).
  { intros le0 k v0 Hk Ev; pose proof (pi_load_short_arr _ _ _ _ _ _ _ _ He Hk Ev) as L; rewrite (Lrot k Hk) in L; inv L; reflexivity. }
  match goal with Ev : eval_expr ge e le m2 (Ederef _ tshort) _ |- _ =>
    pose proof (Hld_r _ 0 _ ltac:(lia) Ev); subst end.
  destruct b.
  - exfalso.
    match goal with Hn : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ =>
      inv Hn; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ tshort) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end end.
    match goal with Hc : eval_expr _ _ _ _ (Econst_int _ tint) _ |- _ =>
      inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Hbo : sem_binary_operation _ One _ _ _ _ _ = Some _ |- _ => vm_compute in Hbo; inv Hbo end.
    match goal with Hb : bool_val _ _ _ = Some _ |- _ => vm_compute in Hb; inv Hb end.
  - match goal with Hn : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ =>
      inv Hn; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ tshort) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end end.
    match goal with Hc : eval_expr _ _ _ _ (Econst_int _ tint) _ |- _ =>
      inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Hbo : sem_binary_operation _ One _ _ _ _ _ = Some _ |- _ => vm_compute in Hbo; inv Hbo end.
    match goal with Hb : bool_val _ _ _ = Some _ |- _ => vm_compute in Hb; inv Hb end.
    match goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sset _ _)) _ _ _ _ |- _ =>
      inv Hbr; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
      match goal with Hs1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _, Hs2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs1; inv Hs2 end end.
    match goal with Ev : eval_expr ge e _ _ (Ederef _ tshort) _ |- _ =>
      pose proof (Hld_r _ 1 _ ltac:(lia) Ev); subst end.
    inv H2.
    destruct b.
    + exfalso.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar platform_displacement._t'1 tint) _ |- _ =>
        inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end end.
      match goal with Hc : eval_expr _ _ _ _ (Ecast (Ebinop One _ _ _) tbool) _ |- _ =>
        inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Hn : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ =>
        inv Hn; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar _ tshort) _ |- _ =>
        inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end end.
      match goal with Hc : eval_expr _ _ _ _ (Econst_int _ tint) _ |- _ =>
        inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Hbo : sem_binary_operation _ One _ _ _ _ _ = Some _ |- _ => vm_compute in Hbo; inv Hbo end.
      match goal with Hsc : sem_cast _ _ tbool _ = Some _ |- _ => vm_compute in Hsc; inv Hsc end.
      match goal with Hb : bool_val _ _ _ = Some _ |- _ => vm_compute in Hb; inv Hb end.
    + match goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sset _ _)) _ _ _ _ |- _ =>
        inv Hbr; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
        match goal with Hs1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _, Hs2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs1; inv Hs2 end end.
      match goal with Ev : eval_expr ge e _ _ (Ederef _ tshort) _ |- _ =>
        pose proof (Hld_r _ 2 _ ltac:(lia) Ev); subst end.
      match goal with Hc : eval_expr _ _ _ _ (Ecast (Ebinop One _ _ _) tbool) _ |- _ =>
        inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Hn : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ =>
        inv Hn; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar _ tshort) _ |- _ =>
        inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end end.
      match goal with Hc : eval_expr _ _ _ _ (Econst_int _ tint) _ |- _ =>
        inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Hbo : sem_binary_operation _ One _ _ _ _ _ = Some _ |- _ => vm_compute in Hbo; inv Hbo end.
      match goal with Hsc : sem_cast _ _ tbool _ = Some _ |- _ => vm_compute in Hsc; inv Hsc end.
      rewrite !E0_left; repeat split; try reflexivity;
        repeat (first [rewrite PTree.gss | rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity)]);
        try exact HisM; reflexivity.
Qed.

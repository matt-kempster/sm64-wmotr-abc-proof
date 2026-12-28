(* ======================================================================= *)
(*  OpTopMarioGeoInputsA.v — Generic write-set preservation engine and     *)
(*  exact ClightBigstep frame lemmas for all callees of                    *)
(*  `mario.f_update_mario_geometry_inputs`.                                *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith List Lia. Import ListNotations.
From compcert.lib Require Import Coqlib Integers Floats Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require
  mario math_util surface_collision level_update area audio_external.
From SM64.Proofs.Linked Require Import JRBLinkCore OpOutsideSaveCore.

Local Open Scope Z_scope.
Local Opaque mario.prog math_util.prog surface_collision.prog
  level_update.prog area.prog audio_external.prog prog_comp_env.
Module M := mario.
Module SC := surface_collision.
Module LU := level_update.
Module AR := area.
Module AE := audio_external.

Definition tmi_geo_write_globals : list ident :=
  [SC._gNumCalls; SC._gNumFindFloorMisses; SC._gFindFloorIncludeSurfaceIntangible;
   LU._sDelayedWarpOp; LU._sDelayedWarpArg; LU._sDelayedWarpTimer;
   LU._sSourceWarpNodeId; LU._gSavedCourseNum;
   AR._gWarpTransition; AR._gWarpTransRed; AR._gWarpTransGreen;
   AR._gWarpTransBlue; AR._gWarpTransFBSetColor;
   AE._sSoundRequests; AE._sSoundRequestCount].

Definition tmi_in_id (x : ident) (xs : list ident) : bool := existsb (Pos.eqb x) xs.
Definition tmi_by_value_b (ty : type) : bool := match access_mode ty with By_value _ => true | _ => false end.
Definition tmi_is_int_ty (ty : type) : bool := match ty with Tint _ _ _ => true | _ => false end.
Definition tmi_is_arr_ty (ty : type) : bool := match ty with Tarray _ _ _ => true | _ => false end.

Lemma tmi_in_id_spec : forall x xs, tmi_in_id x xs = true <-> In x xs.
Proof.
  intros x xs; unfold tmi_in_id; rewrite existsb_exists.
  split; [intros (y & Hy & Heq); apply Pos.eqb_eq in Heq; subst; exact Hy | intros H; exists x; exact (conj H (Pos.eqb_refl x))].
Qed.

Fixpoint tmi_field_evar_root (av : list ident) (e : expr) : bool :=
  match e with
  | Evar id _ => tmi_in_id id av
  | Efield e' _ _ => tmi_field_evar_root av e'
  | Ederef (Ebinop Oadd (Evar id tv) idx _) _ => tmi_in_id id av && tmi_is_arr_ty tv && tmi_is_int_ty (typeof idx)
  | _ => false
  end.

Definition tmi_lhs_ok (av ap ff : list ident) (lhs : expr) : bool :=
  tmi_by_value_b (typeof lhs) &&
  match lhs with
  | Evar id _ => tmi_in_id id av
  | Efield e' f _ =>
      tmi_field_evar_root av e' ||
      match e' with Ederef (Etempvar t _) _ => tmi_in_id t ap && negb (tmi_in_id f ff) | _ => false end
  | Ederef (Ebinop Oadd (Evar id tv) idx _) _ => tmi_in_id id av && tmi_is_arr_ty tv && tmi_is_int_ty (typeof idx)
  | Ederef (Etempvar t _) _ => tmi_in_id t ap
  | Ederef (Ebinop Oadd (Efield (Ederef (Etempvar t _) _) f tf) idx _) _ =>
      tmi_in_id t ap && negb (tmi_in_id f ff) && tmi_is_arr_ty tf && tmi_is_int_ty (typeof idx)
  | _ => false
  end.

Fixpoint tmi_stmt_writes_ok (av ap ff ac : list ident) (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn _ => true
  | Sset id _ => negb (tmi_in_id id ap)
  | Sassign lhs _ => tmi_lhs_ok av ap ff lhs
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      tmi_stmt_writes_ok av ap ff ac s1 && tmi_stmt_writes_ok av ap ff ac s2
  | Sswitch _ ls => tmi_lstmt_writes_ok av ap ff ac ls
  | Slabel _ s1 => tmi_stmt_writes_ok av ap ff ac s1
  | Scall optid (Evar fid fty) _ =>
      match optid with Some id => negb (tmi_in_id id ap) | None => true end &&
      match fty with Tfunction _ _ _ => tmi_in_id fid ac | _ => false end
  | _ => false
  end
with tmi_lstmt_writes_ok (av ap ff ac : list ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ s ls' => tmi_stmt_writes_ok av ap ff ac s && tmi_lstmt_writes_ok av ap ff ac ls'
  end.

Lemma tmi_select_switch_writes_ok : forall av ap ff ac n ls,
  tmi_lstmt_writes_ok av ap ff ac ls = true ->
  tmi_stmt_writes_ok av ap ff ac (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  intros av ap ff ac n ls H.
  assert (Hseq : forall ls', tmi_lstmt_writes_ok av ap ff ac ls' = true ->
    tmi_stmt_writes_ok av ap ff ac (seq_of_labeled_statement ls') = true).
  { induction ls'; cbn; intro Hl; [reflexivity |]. apply andb_true_iff in Hl as [H1 H2]; rewrite H1, (IHls' H2); reflexivity. }
  apply Hseq; unfold select_switch; destruct (select_switch_case n ls) eqn:Hc.
  - revert l Hc H; induction ls; cbn; intros l0 Heq Hp; [discriminate |].
    apply andb_true_iff in Hp as [H1 H2]; destruct o; [destruct (zeq z n); [inv Heq; cbn; rewrite H1, H2; reflexivity |] |]; exact (IHls l0 Heq H2).
  - clear Hc; induction ls; cbn in *; [reflexivity |].
    apply andb_true_iff in H as [H1 H2]; destruct o; [exact (IHls H2) | cbn; rewrite H1, H2; reflexivity].
Qed.

Local Lemma tmi_eval_evar_loc : forall (ge : genv) e le m id ty loc ofs bf,
  eval_lvalue ge e le m (Evar id ty) loc ofs bf ->
  (exists ty0, e ! id = Some (loc, ty0)) \/ Genv.find_symbol ge id = Some loc.
Proof. intros ge e le m id ty loc ofs bf H; inv H; [left; eauto | right; eauto]. Qed.

Local Lemma tmi_eval_deref_temp_base : forall (ge : genv) e le m t t0 ty loc ofs bf,
  eval_lvalue ge e le m (Ederef (Etempvar t t0) ty) loc ofs bf -> exists o, le ! t = Some (Vptr loc o).
Proof.
  intros ge e le m t t0 ty loc ofs bf H; inv H.
  match goal with He : eval_expr _ _ _ _ (Etempvar t _) _ |- _ => inv He; [eauto | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
Qed.

Local Lemma tmi_deref_vptr_same_blk : forall ty m b o bf b' o',
  deref_loc ty m b o bf (Vptr b' o') ->
  (match access_mode ty with By_reference | By_copy => True | _ => False end) ->
  b' = b.
Proof.
  intros ty m b o bf b' o' Hd Ham; inv Hd;
    try (match goal with H : access_mode _ = By_value _ |- _ => rewrite H in Ham; contradiction end);
    try reflexivity;
    try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; cbn in Ham; contradiction end).
Qed.

Local Lemma tmi_sem_add_ptr_int_blk : forall (ge : genv) (idx : expr) t1 m v1 v2 b o,
  tmi_is_int_ty (typeof idx) = true ->
  sem_binary_operation ge Oadd v1 t1 v2 (typeof idx) m = Some (Vptr b o) ->
  (match t1 with Tpointer _ _ | Tarray _ _ _ => True | _ => False end) ->
  exists o1, v1 = Vptr b o1.
Proof.
  intros ge idx t1 m v1 v2 b o Hint Hs Ht1.
  destruct (typeof idx) eqn:Hti; cbn in Hint; try discriminate.
  destruct t1; cbn in Ht1; try contradiction;
    unfold sem_binary_operation, sem_add, classify_add in Hs;
    try (destruct i); try (destruct s); cbn in Hs;
    unfold sem_add_ptr_int in Hs;
    destruct v1; destruct v2; cbn [Archi.ptr64] in Hs; try discriminate; inv Hs; eauto.
Qed.

Local Lemma tmi_eval_ptr_add_lval_blk : forall (ge : genv) e le m a idx t ty loc ofs bf,
  tmi_is_int_ty (typeof idx) = true ->
  (match typeof a with Tpointer _ _ | Tarray _ _ _ => True | _ => False end) ->
  eval_lvalue ge e le m (Ederef (Ebinop Oadd a idx t) ty) loc ofs bf ->
  exists o1, eval_expr ge e le m a (Vptr loc o1).
Proof.
  intros ge e le m a idx t ty loc ofs bf Hint Ht1 Hlv; inv Hlv.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some (Vptr _ _) |- _ =>
    destruct (tmi_sem_add_ptr_int_blk ge idx _ _ _ _ _ _ Hint Hs Ht1) as (o1 & ->); eauto end.
Qed.

Lemma tmi_lhs_write_disjoint_W :
  forall (ge : genv) e le m av ap ff (W : block -> Z -> Prop) lhs loc ofs bf,
    tmi_lhs_ok av ap ff lhs = true ->
    (forall id b ty, In id av -> e ! id = Some (b, ty) -> forall o, ~ W b o) ->
    (forall id b, In id av -> Genv.find_symbol ge id = Some b -> forall o, ~ W b o) ->
    (forall t b o, In t ap -> le ! t = Some (Vptr b o) -> forall x, ~ W b x) ->
    eval_lvalue ge e le m lhs loc ofs bf -> forall x, ~ W loc x.
Proof.
  intros ge e le m av ap ff W lhs loc ofs bf Hok Henv Hsym Hptr Hlv x.
  unfold tmi_lhs_ok in Hok; apply andb_true_iff in Hok as [_ Hok].
  assert (Hev_evar_ptr : forall id ty o0, eval_expr ge e le m (Evar id ty) (Vptr loc o0) ->
            (match ty with Tarray _ _ _ | Tstruct _ _ | Tunion _ _ => True | _ => False end) ->
            (exists ty0, e ! id = Some (loc, ty0)) \/ Genv.find_symbol ge id = Some loc).
  { intros id ty o0 He Hty; inv He;
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd;
        pose proof (tmi_deref_vptr_same_blk _ _ _ _ _ _ _ Hd (ltac:(destruct ty; cbn in Hty |- *; try contradiction; exact I))) as <- end;
      match goal with Hl0 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => exact (tmi_eval_evar_loc _ _ _ _ _ _ _ _ _ Hl0) end. }
  assert (Hev_field_temp_ptr : forall t t0 t1 f tf o0,
            eval_expr ge e le m (Efield (Ederef (Etempvar t t0) t1) f tf) (Vptr loc o0) ->
            (match t1 with Tstruct _ _ | Tunion _ _ => True | _ => False end) ->
            (match tf with Tarray _ _ _ | Tstruct _ _ | Tunion _ _ => True | _ => False end) ->
            exists o1, le ! t = Some (Vptr loc o1)).
  { intros t t0 t1 f tf o0 He Ht1 Htf; inv He;
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd;
        pose proof (tmi_deref_vptr_same_blk _ _ _ _ _ _ _ Hd (ltac:(destruct tf; cbn in Htf |- *; try contradiction; exact I))) as <- end;
      match goal with Hl0 : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl0 end;
      match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1 end;
      match goal with Hd1 : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd1;
        pose proof (tmi_deref_vptr_same_blk _ _ _ _ _ _ _ Hd1 (ltac:(destruct t1; cbn in Ht1 |- *; try contradiction; exact I))) as <- end;
      match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => exact (tmi_eval_deref_temp_base _ _ _ _ _ _ _ _ _ _ Hl1) end. }
  destruct lhs; cbn in Hok; try discriminate.
  - apply tmi_in_id_spec in Hok; destruct (tmi_eval_evar_loc _ _ _ _ _ _ _ _ _ Hlv) as [(ty0 & He) | Hs];
      [exact (Henv _ _ _ Hok He x) | exact (Hsym _ _ Hok Hs x)].
  - destruct lhs; cbn in Hok; try discriminate.
    + apply tmi_in_id_spec in Hok; destruct (tmi_eval_deref_temp_base _ _ _ _ _ _ _ _ _ _ Hlv) as (o1 & Hlt); exact (Hptr _ _ _ Hok Hlt x).
    + destruct b; cbn in Hok; try discriminate; destruct lhs1; cbn in Hok; try discriminate.
      * apply andb_true_iff in Hok as [Hia Hint]; apply andb_true_iff in Hia as [Hid Harr]; apply tmi_in_id_spec in Hid.
        destruct t1; cbn in Harr; try discriminate.
        apply tmi_eval_ptr_add_lval_blk in Hlv as (o1 & Hb); [| exact Hint | exact I].
        destruct (Hev_evar_ptr _ _ _ Hb I) as [(ty0 & He0) | Hs0]; [exact (Henv _ _ _ Hid He0 x) | exact (Hsym _ _ Hid Hs0 x)].
      * destruct lhs1; cbn in Hok; try discriminate; destruct lhs1; cbn in Hok; try discriminate.
        apply andb_true_iff in Hok as [Hia Hint]; apply andb_true_iff in Hia as [Htf Harr]; apply andb_true_iff in Htf as [Ht _]; apply tmi_in_id_spec in Ht.
        destruct t1; cbn in Harr; try discriminate.
        pose proof Hlv as Hlv0; apply tmi_eval_ptr_add_lval_blk in Hlv0 as (o1 & Hb); [| exact Hint | exact I].
        inv Hlv; match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
        destruct (Hev_field_temp_ptr _ _ _ _ _ _ Hb (ltac:(match goal with Ha : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv Ha; match goal with Hl0 : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl0; match goal with Hty : typeof (Ederef _ _) = _ |- _ => cbn [typeof] in Hty; rewrite Hty; exact I end end end)) I) as (o2 & Hlt).
        exact (Hptr _ _ _ Ht Hlt x).
  - assert (Hroot : forall e0 o0, tmi_field_evar_root av e0 = true -> eval_expr ge e le m e0 (Vptr loc o0) ->
              (match typeof e0 with Tstruct _ _ | Tunion _ _ | Tarray _ _ _ => True | _ => False end) ->
              forall y, ~ W loc y).
    { induction e0; intros o0 Hr He0 Hty y; cbn [tmi_field_evar_root] in Hr; try discriminate.
      - apply tmi_in_id_spec in Hr; destruct (Hev_evar_ptr _ _ _ He0 Hty) as [(ty0 & He) | Hs]; [exact (Henv _ _ _ Hr He y) | exact (Hsym _ _ Hr Hs y)].
      - destruct e0; try discriminate; destruct b; try discriminate; destruct e0_1; try discriminate.
        apply andb_true_iff in Hr as [Hia Hint]; apply andb_true_iff in Hia as [Hid Harr]; apply tmi_in_id_spec in Hid.
        destruct t2; cbn in Harr; try discriminate; inv He0;
          match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd;
            pose proof (tmi_deref_vptr_same_blk _ _ _ _ _ _ _ Hd (ltac:(destruct t0; cbn in Hty |- *; try contradiction; exact I))) as <- end;
          match goal with Hl0 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ =>
            apply tmi_eval_ptr_add_lval_blk in Hl0 as (o1 & Hb); [| exact Hint | exact I];
            destruct (Hev_evar_ptr _ _ _ Hb I) as [(ty0 & He) | Hs]; [exact (Henv _ _ _ Hid He y) | exact (Hsym _ _ Hid Hs y)] end.
      - inv He0; match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd;
            pose proof (tmi_deref_vptr_same_blk _ _ _ _ _ _ _ Hd (ltac:(cbn [typeof] in Hty; destruct t0; cbn in Hty |- *; try contradiction; exact I))) as <- end;
          match goal with Hl0 : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl0 end;
          match goal with He1 : eval_expr _ _ _ _ e0 _ |- _ =>
            exact (IHe0 _ Hr He1 (ltac:(match goal with Hty1 : typeof e0 = _ |- _ => rewrite Hty1; exact I end)) y) end. }
    apply orb_true_iff in Hok as [Hr | Hp].
    + inv Hlv; match goal with He0 : eval_expr _ _ _ _ lhs _ |- _ =>
        exact (Hroot lhs _ Hr He0 (ltac:(match goal with Hty1 : typeof lhs = _ |- _ => rewrite Hty1; exact I end)) x) end.
    + destruct lhs; cbn in Hp; try discriminate; destruct lhs; cbn in Hp; try discriminate.
      apply andb_true_iff in Hp as [Ht _]; apply tmi_in_id_spec in Ht; inv Hlv;
        match goal with Ha : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Ha end;
        match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd;
          pose proof (tmi_deref_vptr_same_blk _ _ _ _ _ _ _ Hd (ltac:(match goal with Hty : typeof (Ederef _ _) = _ |- _ => cbn in Hty; rewrite Hty; exact I end))) as <- end;
        match goal with Hl0 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => destruct (tmi_eval_deref_temp_base _ _ _ _ _ _ _ _ _ _ Hl0) as (o1 & Hlt); exact (Hptr _ _ _ Ht Hlt x) end.
Qed.

Lemma tmi_exec_writes_ok :
  forall (ge : genv) e le m s t le' m' out av ap ff ac (W : block -> Z -> Prop),
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    tmi_stmt_writes_ok av ap ff ac s = true ->
    (forall id b ty, In id av -> e ! id = Some (b, ty) -> forall o, ~ W b o) ->
    (forall id b, In id av -> Genv.find_symbol ge id = Some b -> forall o, ~ W b o) ->
    (forall id b o, In id ap -> le ! id = Some (Vptr b o) -> forall x, ~ W b x) ->
    (forall fid, In fid ac -> e ! fid = None) ->
    (forall fid b fd vargs t0 m0 m1 vr,
       In fid ac -> Genv.find_symbol ge fid = Some b ->
       Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
       eval_funcall function_entry2 ge m0 fd vargs t0 m1 vr ->
       Mem.unchanged_on W m0 m1 /\ Mem.nextblock m1 = Mem.nextblock m0) ->
    Mem.unchanged_on W m m' /\ Mem.nextblock m' = Mem.nextblock m /\
    (forall id, In id ap -> le' ! id = le ! id).
Proof.
  intros ge e le m s t le' m' out av ap ff ac W Hexec.
  induction Hexec; intros Hok Henv Hsym Hptr Hnl Hcall; cbn [tmi_stmt_writes_ok] in Hok; try discriminate.
  - split; [apply Mem.unchanged_on_refl | split; [reflexivity | auto]].
  - unfold tmi_lhs_ok in Hok; apply andb_true_iff in Hok as [Hbv Hlhs].
    assert (Hdisj : forall x, ~ W loc x)
      by (eapply tmi_lhs_write_disjoint_W; [unfold tmi_lhs_ok; rewrite Hbv, Hlhs; reflexivity | exact Henv | exact Hsym | exact Hptr | exact H]).
    match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Has end.
    + cbn [Mem.storev] in *; split; [eapply Mem.store_unchanged_on; [eassumption | intros i _ Hw; exact (Hdisj i Hw)] | split; [eapply Mem.nextblock_store; eassumption | auto]].
    + unfold tmi_by_value_b in Hbv; match goal with Ham : access_mode _ = By_copy |- _ => rewrite Ham in Hbv; discriminate end.
    + match goal with Hst : context [store_bitfield] |- _ => inv Hst end;
      split; [eapply Mem.store_unchanged_on; [eassumption | intros i _ Hw; exact (Hdisj i Hw)] | split; [eapply Mem.nextblock_store; eassumption | auto]].
  - split; [apply Mem.unchanged_on_refl | split; [reflexivity | intros id0 Hid0]].
    apply negb_true_iff in Hok; rewrite PTree.gso; [reflexivity |].
    intro Heq; subst; rewrite (proj2 (tmi_in_id_spec id ap) Hid0) in Hok; discriminate.
  - destruct a; try discriminate; destruct t0; try (rewrite andb_false_r in Hok; discriminate).
    apply andb_true_iff in Hok as [Hopt Hfid]; apply tmi_in_id_spec in Hfid.
    match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hev end.
    match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      destruct (tmi_eval_evar_loc _ _ _ _ _ _ _ _ _ Hl) as [(ty0 & He) | Hs];
      [rewrite (Hnl _ Hfid) in He; discriminate |] end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.
    match goal with Hfp : Genv.find_funct _ _ = Some _ |- _ => rename Hfp into Hfp0 end.
    match goal with Hfc : eval_funcall _ _ _ _ _ _ _ _ |- _ => rename Hfc into Hfc0 end.
    unfold Genv.find_funct in Hfp0; destruct (Ptrofs.eq_dec ofs Ptrofs.zero) as [-> |]; [| discriminate].
    assert (Hfp0' : Genv.find_funct ge (Vptr loc Ptrofs.zero) = Some f) by (unfold Genv.find_funct; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [exact Hfp0 | congruence]).
    destruct (Hcall _ _ _ _ _ _ _ _ Hfid Hs Hfp0' Hfc0) as [Hu Hnb].
    split; [exact Hu | split; [exact Hnb | intros id0 Hid0]].
    destruct optid; cbn [set_opttemp]; [| reflexivity].
    rewrite PTree.gso; [reflexivity | intro Heq; subst; apply negb_true_iff in Hopt; rewrite (proj2 (tmi_in_id_spec _ ap) Hid0) in Hopt; discriminate].
  - apply andb_true_iff in Hok as [H1 H2]; destruct (IHHexec1 H1 Henv Hsym Hptr Hnl Hcall) as [Hu1 [Hnb1 Hk1]].
    assert (Hptr1 : forall id b o, In id ap -> le1 ! id = Some (Vptr b o) -> forall x, ~ W b x) by (intros id b o Hi Hli; rewrite (Hk1 id Hi) in Hli; exact (Hptr id b o Hi Hli)).
    destruct (IHHexec2 H2 Henv Hsym Hptr1 Hnl Hcall) as [Hu2 [Hnb2 Hk2]].
    split; [eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2] | split; [congruence | intros id Hi; rewrite (Hk2 id Hi), (Hk1 id Hi); reflexivity]].
  - apply andb_true_iff in Hok as [H1 _]; exact (IHHexec H1 Henv Hsym Hptr Hnl Hcall).
  - apply andb_true_iff in Hok as [H1 H2]; destruct b; [exact (IHHexec H1 Henv Hsym Hptr Hnl Hcall) | exact (IHHexec H2 Henv Hsym Hptr Hnl Hcall)].
  - split; [apply Mem.unchanged_on_refl | split; [reflexivity | auto]].
  - split; [apply Mem.unchanged_on_refl | split; [reflexivity | auto]].
  - split; [apply Mem.unchanged_on_refl | split; [reflexivity | auto]].
  - split; [apply Mem.unchanged_on_refl | split; [reflexivity | auto]].
  - apply andb_true_iff in Hok as [H1 _]; exact (IHHexec H1 Henv Hsym Hptr Hnl Hcall).
  - apply andb_true_iff in Hok as [H1 H2]; destruct (IHHexec1 H1 Henv Hsym Hptr Hnl Hcall) as [Hu1 [Hnb1 Hk1]].
    assert (Hptr1 : forall id b o, In id ap -> le1 ! id = Some (Vptr b o) -> forall x, ~ W b x) by (intros id b o Hi Hli; rewrite (Hk1 id Hi) in Hli; exact (Hptr id b o Hi Hli)).
    destruct (IHHexec2 H2 Henv Hsym Hptr1 Hnl Hcall) as [Hu2 [Hnb2 Hk2]].
    split; [eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2] | split; [congruence | intros id Hi; rewrite (Hk2 id Hi), (Hk1 id Hi); reflexivity]].
  - apply andb_true_iff in Hok as [H1 H2]; destruct (IHHexec1 H1 Henv Hsym Hptr Hnl Hcall) as [Hu1 [Hnb1 Hk1]].
    assert (Hptr1 : forall id b o, In id ap -> le1 ! id = Some (Vptr b o) -> forall x, ~ W b x) by (intros id b o Hi Hli; rewrite (Hk1 id Hi) in Hli; exact (Hptr id b o Hi Hli)).
    destruct (IHHexec2 H2 Henv Hsym Hptr1 Hnl Hcall) as [Hu2 [Hnb2 Hk2]].
    assert (Hptr2 : forall id b o, In id ap -> le2 ! id = Some (Vptr b o) -> forall x, ~ W b x) by (intros id b o Hi Hli; rewrite (Hk2 id Hi), (Hk1 id Hi) in Hli; exact (Hptr id b o Hi Hli)).
    destruct (IHHexec3 (proj2 (andb_true_iff _ _) (conj H1 H2)) Henv Hsym Hptr2 Hnl Hcall) as [Hu3 [Hnb3 Hk3]].
    split; [eapply Mem.unchanged_on_trans; [exact Hu1 | eapply Mem.unchanged_on_trans; [exact Hu2 | exact Hu3]] | split; [congruence | intros id Hi; rewrite (Hk3 id Hi), (Hk2 id Hi), (Hk1 id Hi); reflexivity]].
  - exact (IHHexec (tmi_select_switch_writes_ok _ _ _ _ _ _ Hok) Henv Hsym Hptr Hnl Hcall).
Qed.

Lemma tmi_alloc_vars_fresh_unch : forall (ge : genv) e m vars e' m' (W : block -> Z -> Prop),
  alloc_variables ge e m vars e' m' -> (forall b o, W b o -> Mem.valid_block m b) ->
  Mem.unchanged_on W m m' /\
  (forall id b ty, e' ! id = Some (b, ty) -> e ! id = Some (b, ty) \/ ~ Mem.valid_block m b).
Proof.
  intros ge e m vars e' m' W Hal; induction Hal; intro Hval.
  - split; [apply Mem.unchanged_on_refl | intros; left; assumption].
  - assert (Hu0 : Mem.unchanged_on W m m1) by (eapply Mem.alloc_unchanged_on; exact H).
    assert (Hval1 : forall b o, W b o -> Mem.valid_block m1 b) by (intros b o Hw; exact (Mem.valid_block_alloc _ _ _ _ _ H _ (Hval b o Hw))).
    destruct (IHHal Hval1) as [Hu1 He1]; split; [eapply Mem.unchanged_on_trans; [exact Hu0 | exact Hu1] |].
    intros id0 b0 ty0 H0; destruct (He1 _ _ _ H0) as [Hl | Hnf].
    + destruct (ident_eq id0 id); [subst; rewrite PTree.gss in Hl; inv Hl; right; exact (Mem.fresh_block_alloc _ _ _ _ _ H) | rewrite PTree.gso in Hl by congruence; left; exact Hl].
    + right; intro Hv; exact (Hnf (Mem.valid_block_alloc _ _ _ _ _ H _ Hv)).
Qed.

Lemma tmi_free_blocks_of_env_unch : forall (ge : genv) e m m' (W : block -> Z -> Prop),
  (forall id b ty, e ! id = Some (b, ty) -> forall o, ~ W b o) ->
  Mem.free_list m (blocks_of_env ge e) = Some m' ->
  Mem.unchanged_on W m m'.
Proof.
  intros ge e m m' W Hfresh Hf.
  assert (Hgen : forall l m0 m1, Mem.free_list m0 l = Some m1 ->
            (forall b lo hi, In (b, lo, hi) l -> forall o, ~ W b o) -> Mem.unchanged_on W m0 m1).
  { induction l as [| [[b lo] hi] l IH]; intros m0 m1 Hf0 Hdisj; cbn in Hf0; [inv Hf0; apply Mem.unchanged_on_refl |].
    destruct (Mem.free m0 b lo hi) as [m2 |] eqn:Hfr; [| discriminate].
    assert (Hfr_u : Mem.unchanged_on W m0 m2) by (eapply Mem.free_unchanged_on; [exact Hfr | intros o _ Hw; exact (Hdisj b lo hi (or_introl eq_refl) o Hw)]).
    eapply Mem.unchanged_on_trans; [exact Hfr_u | exact (IH _ _ Hf0 (fun b0 l0 h0 Hi => Hdisj b0 l0 h0 (or_intror Hi)))]. }
  apply (Hgen _ _ _ Hf); intros b lo hi Hin o.
  unfold blocks_of_env in Hin; apply in_map_iff in Hin as [[id [b0 ty0]] [Heq Hel]]; cbn [block_of_binding] in Heq; inv Heq.
  exact (Hfresh _ _ _ (PTree.elements_complete _ _ _ Hel) o).
Qed.

Lemma tmi_alloc_vars_dom : forall (ge : genv) e m vars e' m' id,
  alloc_variables ge e m vars e' m' -> e ! id = None -> ~ In id (map fst vars) -> e' ! id = None.
Proof.
  intros ge e m vars e' m' id Hal; induction Hal; intros Hn Hni; [exact Hn |].
  apply IHHal; [rewrite PTree.gso; [exact Hn | intro Heq; subst; exact (Hni (or_introl eq_refl))] | intro Hin; exact (Hni (or_intror Hin))].
Qed.

Lemma tmi_eval_funcall_writes_ok :
  forall (ge : genv) m (f : Clight.function) vargs t m' vres av ap ff ac (W : block -> Z -> Prop),
    eval_funcall function_entry2 ge m (Internal f) vargs t m' vres ->
    tmi_stmt_writes_ok av ap ff ac (fn_body f) = true ->
    forallb (fun id => negb (tmi_in_id id (map fst (fn_vars f)))) ac = true ->
    (forall b o, W b o -> Mem.valid_block m b) ->
    (forall id b, In id av -> Genv.find_symbol ge id = Some b -> forall o, ~ W b o) ->
    (forall le0 id b o,
       bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le0 ->
       In id ap -> le0 ! id = Some (Vptr b o) -> forall x, ~ W b x) ->
    (forall fid b fd va t0 m0 m1 vr,
       In fid ac -> Genv.find_symbol ge fid = Some b ->
       Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
       eval_funcall function_entry2 ge m0 fd va t0 m1 vr ->
       Mem.unchanged_on W m0 m1 /\ Mem.nextblock m1 = Mem.nextblock m0) ->
    Mem.unchanged_on W m m'.
Proof.
  intros ge m f vargs t m' vres av ap ff ac W Hfc Hok Hnl_b Hval Hsym Hptr Hcall.
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  match goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => rename Hal into Hal0 end.
  destruct (tmi_alloc_vars_fresh_unch _ _ _ _ _ _ W Hal0 Hval) as [Hu_a He_a].
  assert (Hnl : forall fid, In fid ac -> e ! fid = None)
    by (intros fid Hf; eapply (tmi_alloc_vars_dom _ _ _ _ _ _ fid Hal0 (PTree.gempty _ fid));
        rewrite forallb_forall in Hnl_b; pose proof (Hnl_b fid Hf) as Hb0; apply negb_true_iff in Hb0;
        intro Hin; rewrite (proj2 (tmi_in_id_spec fid _) Hin) in Hb0; discriminate).
  assert (Hfresh : forall id b ty, e ! id = Some (b, ty) -> forall o, ~ W b o)
    by (intros id b ty H0 o Hw; destruct (He_a _ _ _ H0) as [Hm | Hnf]; [rewrite PTree.gempty in Hm; discriminate | exact (Hnf (Hval b o Hw))]).
  match goal with Hb : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rename Hb into Hb0 end.
  match goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ => rename Hbt into Hbt0 end.
  destruct (tmi_exec_writes_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hb0 Hok
              (fun id b ty _ He => Hfresh id b ty He) Hsym (fun id b o Hi Hl => Hptr _ id b o Hbt0 Hi Hl) Hnl Hcall) as [Hu_b _].
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ =>
    pose proof (tmi_free_blocks_of_env_unch ge _ _ _ W Hfresh Hf) as Hu_f end.
  eapply Mem.unchanged_on_trans; [exact Hu_a | eapply Mem.unchanged_on_trans; [exact Hu_b | exact Hu_f]].
Qed.

(* OpTopMarioGeoInputsD.v — Exact `ClightBigstep` frame lemma for
   `find_wall_collisions_from_list` and reusable `tmi_exec_wcd_ok` engine.
   0 `Admitted`, 0 custom axioms, 0 warnings. *)
From Coq Require Import Bool ZArith List Lia. Import ListNotations.
From compcert.lib Require Import Coqlib Integers Floats Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require mario surface_collision.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpClight0xAActionSafety OpTopMarioGeoInputsA OpTopMarioGeoInputsB.

Local Open Scope Z_scope.
Local Opaque mario.prog surface_collision.prog prog_comp_env.
Module SC := surface_collision.

Definition tmi_wcd_inc_b (s : statement) : bool :=
  match s with
  | Ssequence
      (Sset i7 (Efield (Ederef (Etempvar id1 _) (Tstruct st1 _)) fn1 (Tint I16 Signed _)))
      (Sifthenelse (Ebinop Olt (Etempvar i7' (Tint I16 Signed _)) (Econst_int c4 (Tint I32 Signed _)) (Tint I32 Signed _))
        (Ssequence
          (Ssequence
            (Sset i6 (Efield (Ederef (Etempvar id2 _) (Tstruct st2 _)) fn2 (Tint I16 Signed _)))
            (Sassign (Efield (Ederef (Etempvar id3 _) (Tstruct st3 _)) fn3 (Tint I16 Signed _))
              (Ebinop Oadd (Etempvar i6' (Tint I16 Signed _)) (Econst_int c1 (Tint I32 Signed _)) (Tint I32 Signed _))))
          (Sassign
            (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar id4 _) (Tstruct st4 _)) fw (Tarray (Tpointer _ _) _ _))
              (Etempvar i6'' (Tint I16 Signed _)) (Tpointer (Tpointer _ _) _)) (Tpointer _ _))
            (Etempvar _ _)))
        Sskip) =>
    Pos.eqb i7 SC._t'7 && Pos.eqb i7' SC._t'7 && Pos.eqb i6 SC._t'6 && Pos.eqb i6' SC._t'6 &&
    Pos.eqb i6'' SC._t'6 && Pos.eqb id1 SC._data && Pos.eqb id2 SC._data && Pos.eqb id3 SC._data &&
    Pos.eqb id4 SC._data && Pos.eqb st1 SC._WallCollisionData && Pos.eqb st2 SC._WallCollisionData &&
    Pos.eqb st3 SC._WallCollisionData && Pos.eqb st4 SC._WallCollisionData &&
    Pos.eqb fn1 SC._numWalls && Pos.eqb fn2 SC._numWalls && Pos.eqb fn3 SC._numWalls &&
    Pos.eqb fw SC._walls && Int.eq c4 (Int.repr 4) && Int.eq c1 (Int.repr 1)
  | _ => false
  end.

Fixpoint tmi_wcd_ok (av ap ac : list ident) (s : statement) : bool :=
  if tmi_wcd_inc_b s then tmi_in_id SC._data ap && negb (tmi_in_id SC._t'6 ap) && negb (tmi_in_id SC._t'7 ap)
  else match s with
  | Sskip | Sbreak | Scontinue | Sreturn _ => true
  | Sset id _ => negb (tmi_in_id id ap)
  | Sassign lhs _ =>
      match lhs with
      | Evar id _ => tmi_in_id id av && tmi_by_value_b (typeof lhs)
      | Efield (Evar id _) _ _ => tmi_in_id id av && tmi_by_value_b (typeof lhs)
      | Efield (Ederef (Etempvar t _) (Tstruct st _)) f _ =>
          tmi_in_id t ap && Pos.eqb st SC._WallCollisionData && (Pos.eqb f SC._x || Pos.eqb f SC._z) &&
          match access_mode (typeof lhs) with By_value ch => size_chunk ch <=? 4 | _ => false end
      | _ => false
      end
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 => tmi_wcd_ok av ap ac s1 && tmi_wcd_ok av ap ac s2
  | Sswitch _ _ => false
  | Slabel _ s1 => tmi_wcd_ok av ap ac s1
  | Scall optid (Evar fid fty) args =>
      match optid with Some id => negb (tmi_in_id id ap) | None => true end &&
      match fty with Tfunction ptys _ _ =>
        tmi_in_id fid ac &&
        match rev args, rev ptys with
        | Etempvar id _ :: _, Tpointer _ _ :: _ => tmi_in_id id ap
        | _, _ => false end
      | _ => false end
  | _ => false
  end.

Lemma tmi_wcd_checks :
  tmi_wcd_ok [] [SC._data] [] (fn_body SC.f_find_wall_collisions_from_list) = true /\
  tmi_wcd_ok [SC._gNumCalls] [SC._colData] [SC._find_wall_collisions_from_list]
    (match fn_body SC.f_find_wall_collisions with
     | Ssequence a (Ssequence b (Ssequence c (Ssequence _ d))) => Ssequence a (Ssequence b (Ssequence c d))
     | s => s end) = true.
Proof. split; vm_compute; reflexivity. Qed.

Definition tmi_wcd_disj (W : block -> Z -> Prop) (bd : block) (od : ptrofs) : Prop :=
  (forall j, Ptrofs.unsigned od <= j < Ptrofs.unsigned od + 4 -> ~ W bd j) /\
  (forall j, Ptrofs.unsigned od + 8 <= j < Ptrofs.unsigned od + 12 -> ~ W bd j) /\
  (forall j, Ptrofs.unsigned od + 22 <= j < Ptrofs.unsigned od + 40 -> ~ W bd j).

Definition tmi_wcd_nw_inv (m : mem) (bd : block) (od : ptrofs) : Prop :=
  exists nw, Mem.load Mint16signed m bd (Ptrofs.unsigned od + 22) = Some (Vint nw) /\ 0 <= Int.signed nw <= 4.

Lemma tmi_wcd_field_lval : forall (ge : genv) e le m bd od co p t0 t1 f tf ofs loc o0 bf,
  (genv_cenv ge) ! SC._WallCollisionData = Some co -> co_su co = Struct ->
  field_offset (genv_cenv ge) f (co_members co) = Errors.OK (ofs, Full) ->
  le ! p = Some (Vptr bd od) ->
  eval_lvalue ge e le m (Efield (Ederef (Etempvar p t0) (Tstruct SC._WallCollisionData t1)) f tf) loc o0 bf ->
  loc = bd /\ bf = Full /\ o0 = Ptrofs.add od (Ptrofs.repr ofs).
Proof.
  intros ge e le m bd od co p t0 t1 f tf ofs loc o0 bf Hco Hsu Hfo Hp Hlv.
  revert Hfo; inv Hlv; [| cbn [typeof] in *; match goal with Hty : Tstruct _ _ = Tunion _ _ |- _ => inv Hty end].
  cbn [typeof] in *; match goal with Hty : Tstruct _ _ = Tstruct _ _ |- _ => inv Hty end.
  match goal with Hc : _ ! SC._WallCollisionData = Some _ |- _ => rewrite Hco in Hc; inv Hc end.
  intro Hfo; match goal with |- _ /\ _ /\ Ptrofs.add _ (Ptrofs.repr ?d) = _ =>
    match goal with Hfd : field_offset _ f _ = Errors.OK (d, _) |- _ => rewrite Hfo in Hfd; inv Hfd end end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end.
  match goal with Hd : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hd end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar p _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  rewrite Hp in *; match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end); repeat split; reflexivity end.
  all: repeat split; reflexivity.
Qed.

Lemma tmi_ptrofs_add_small : forall od k,
  Ptrofs.unsigned od + 40 <= Ptrofs.modulus -> 0 <= k <= 36 ->
  Ptrofs.unsigned (Ptrofs.add od (Ptrofs.repr k)) = Ptrofs.unsigned od + k.
Proof.
  intros od k Hm Hk; unfold Ptrofs.add.
  rewrite (Ptrofs.unsigned_repr k) by (change Ptrofs.max_unsigned with 4294967295; change Ptrofs.modulus with 4294967296 in Hm; lia).
  rewrite Ptrofs.unsigned_repr by (pose proof (Ptrofs.unsigned_range od); change Ptrofs.max_unsigned with 4294967295; change Ptrofs.modulus with 4294967296 in Hm; lia); reflexivity.
Qed.

Local Lemma tmi_step_wcd_inc_b :
  forall (ge : genv) e le m s t le' m' out co bd od (W : block -> Z -> Prop),
    tmi_wcd_inc_b s = true ->
    (genv_cenv ge) ! SC._WallCollisionData = Some co -> co_su co = Struct ->
    field_offset (genv_cenv ge) SC._numWalls (co_members co) = Errors.OK (22, Full) ->
    field_offset (genv_cenv ge) SC._walls (co_members co) = Errors.OK (24, Full) ->
    Ptrofs.unsigned od + 40 <= Ptrofs.modulus ->
    tmi_wcd_disj W bd od -> tmi_wcd_nw_inv m bd od -> le ! SC._data = Some (Vptr bd od) ->
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    out = Out_normal /\ Mem.unchanged_on W m m' /\ tmi_wcd_nw_inv m' bd od /\
    (forall id, id <> SC._t'6 -> id <> SC._t'7 -> le' ! id = le ! id).
Proof.
  intros ge e le m s t le' m' out co bd od W Hb Hco Hsu Hfnw Hfw Hmod (_ & _ & Hdisj) (nw & Hnw_ld & Hnw_rg) Hd Hexec.
  destruct s; cbn [tmi_wcd_inc_b] in Hb; try discriminate.
  repeat match type of Hb with context [match ?x with _ => _ end] => destruct x; try discriminate end.
  repeat match goal with H0 : _ && _ = true |- _ => apply andb_true_iff in H0 as [? ?] end.
  repeat match goal with H0 : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in H0; subst end.
  repeat match goal with H0 : Int.eq _ _ = true |- _ => apply Int.same_if_eq in H0; subst end.
  inv Hexec; [| match goal with Hx : exec_stmt _ _ _ _ _ (Sset SC._t'7 _) _ _ _ _ |- _ => inv Hx; congruence end].
  match goal with H1 : exec_stmt _ _ _ _ _ (Sset SC._t'7 _) _ _ _ _ |- _ => inv H1 end.
  match goal with He : eval_expr _ _ _ _ (Efield _ SC._numWalls _) _ |- _ => inv He end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ SC._numWalls _) _ _ _ |- _ =>
    pose proof (tmi_wcd_field_lval _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hco Hsu Hfnw Hd Hlv) as (-> & -> & ->); clear Hlv end.
  match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hdr; inv Hdr; [| discriminate | discriminate] end.
  cbn [access_mode] in *; match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end.
  match goal with Hl : Mem.loadv Mint16signed _ _ = Some _ |- _ =>
    unfold Mem.loadv in Hl; rewrite (tmi_ptrofs_add_small od 22 Hmod ltac:(lia)), Hnw_ld in Hl; inv Hl end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
  destruct b; [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ =>
    inv Hsk; split; [reflexivity | split; [apply Mem.unchanged_on_refl | split; [exists nw; exact (conj Hnw_ld Hnw_rg) | intros id0 _ Hn7; rewrite PTree.gso by exact Hn7; reflexivity]]] end].
  assert (Hlt4 : Int.signed nw < 4).
  { match goal with He : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar SC._t'7 _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    rewrite PTree.gss in *; match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
    match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Hs : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ =>
      unfold sem_binary_operation, sem_cmp, classify_cmp, sem_binarith, classify_binarith, binarith_type, sem_cast, classify_cast in Hs; cbn [typeof Archi.ptr64] in Hs; cbn in Hs; inv Hs end.
    match goal with Hbv : bool_val _ _ _ = Some true |- _ =>
      unfold bool_val in Hbv; cbn [classify_bool] in Hbv; destruct (Int.lt nw (Int.repr 4)) eqn:Hlt;
      [unfold Int.lt in Hlt; destruct (zlt (Int.signed nw) (Int.signed (Int.repr 4))); [change (Int.signed (Int.repr 4)) with 4 in *; lia | discriminate]
      | cbn in Hbv; try rewrite Int.eq_true in Hbv; discriminate] end. }
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hsq; [| match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'6 _) _) _ _ _ _ |- _ => inv Hx; [| match goal with Hy : exec_stmt _ _ _ _ _ (Sset SC._t'6 _) _ _ _ _ |- _ => inv Hy; congruence end]; match goal with Hy : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hy; congruence end end] end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'6 _) _) _ _ _ _ |- _ => inv Hsq; [| match goal with Hy : exec_stmt _ _ _ _ _ (Sset SC._t'6 _) _ _ _ _ |- _ => inv Hy; congruence end] end.
  match goal with Hs6 : exec_stmt _ _ _ _ _ (Sset SC._t'6 _) _ _ _ _ |- _ => inv Hs6 end.
  match goal with He : eval_expr _ _ _ _ (Efield _ SC._numWalls _) _ |- _ => inv He end.
  assert (Hne_d7 : SC._data <> SC._t'7) by (unfold SC._data, SC._t'7; discriminate).
  assert (Hne_d6 : SC._data <> SC._t'6) by (unfold SC._data, SC._t'6; discriminate).
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ SC._numWalls _) _ _ _ |- _ =>
    pose proof (tmi_wcd_field_lval _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hco Hsu Hfnw ltac:(rewrite PTree.gso by exact Hne_d7; exact Hd) Hlv) as (-> & -> & ->); clear Hlv end.
  match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hdr; inv Hdr; [| discriminate | discriminate] end.
  cbn [access_mode] in *; match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end.
  match goal with Hl : Mem.loadv Mint16signed _ _ = Some _ |- _ => unfold Mem.loadv in Hl; rewrite (tmi_ptrofs_add_small od 22 Hmod ltac:(lia)), Hnw_ld in Hl; inv Hl end.
  match goal with Has : exec_stmt _ _ _ _ _ (Sassign (Efield _ SC._numWalls _) _) _ _ _ _ |- _ => inv Has end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ SC._numWalls _) _ _ _ |- _ =>
    pose proof (tmi_wcd_field_lval _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hco Hsu Hfnw ltac:(rewrite PTree.gso by exact Hne_d6; rewrite PTree.gso by exact Hne_d7; exact Hd) Hlv) as (-> & -> & ->); clear Hlv end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SC._t'6 _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  rewrite PTree.gss in *; match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    unfold sem_binary_operation, sem_add, sem_binarith, classify_binarith, binarith_type, sem_cast, classify_cast in Hs; cbn [typeof Archi.ptr64] in Hs; cbn in Hs; inv Hs end.
  match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast in Hsc; cbn in Hsc; inv Hsc end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal into Hal0 end.
  cbn [typeof] in Hal0; inv Hal0.
  cbn [access_mode] in *; match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end.
  unfold Mem.storev in *; rewrite (tmi_ptrofs_add_small od 22 Hmod ltac:(lia)) in *.
  match goal with Hst1 : Mem.store Mint16signed _ bd (Ptrofs.unsigned od + 22) _ = Some ?m1 |- _ =>
    assert (Hu1 : Mem.unchanged_on W _ m1) by (eapply Mem.store_unchanged_on; [exact Hst1 | intros j Hj Hw; exact (Hdisj j (ltac:(cbn in Hj; lia)) Hw)]);
    assert (Hnw1 : Mem.load Mint16signed m1 bd (Ptrofs.unsigned od + 22) = Some (Vint (Int.sign_ext 16 (Int.add nw (Int.repr 1)))))
      by (pose proof (Mem.load_store_same _ _ _ _ _ _ Hst1) as Ls; cbn [Val.load_result] in Ls; rewrite Int.sign_ext_widen in Ls by lia; exact Ls) end.
  assert (Hnw_s : Int.signed (Int.sign_ext 16 (Int.add nw (Int.repr 1))) = Int.signed nw + 1).
  { assert (Int.signed nw = 0 \/ Int.signed nw = 1 \/ Int.signed nw = 2 \/ Int.signed nw = 3) as Hc by lia.
    rewrite <- (Int.repr_signed nw); destruct Hc as [-> | [-> | [-> | ->]]]; vm_compute; reflexivity. }
  match goal with Has2 : exec_stmt _ _ _ _ _ (Sassign (Ederef _ _) _) _ _ _ _ |- _ => inv Has2 end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hf : eval_expr _ _ _ _ (Efield _ SC._walls _) _ |- _ => inv Hf end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ SC._walls _) _ _ _ |- _ =>
    pose proof (tmi_wcd_field_lval _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hco Hsu Hfw ltac:(rewrite PTree.gso by exact Hne_d6; rewrite PTree.gso by exact Hne_d7; exact Hd) Hlv) as (-> & -> & ->); clear Hlv end.
  match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hdr; inv Hdr; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SC._t'6 _) _ |- _ => inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  rewrite PTree.gss in *; match goal with Hv : Some _ = Some _ |- _ => inv Hv end.
  match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    unfold sem_binary_operation, sem_add, sem_add_ptr_int in Hs; cbn [typeof classify_add sizeof Archi.ptr64] in Hs; inv Hs end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal into Hal0 end.
  cbn [typeof] in Hal0; inv Hal0; [| cbn [access_mode] in *; discriminate].
  cbn [access_mode Archi.ptr64] in *; match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end.
  unfold Mem.storev, Mptr in *; cbn [Archi.ptr64] in *.
  assert (Hofs_w : Ptrofs.unsigned (Ptrofs.add (Ptrofs.add od (Ptrofs.repr 24)) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints nw))) = Ptrofs.unsigned od + 24 + 4 * Int.signed nw).
  { rewrite Ptrofs.add_assoc; assert (Int.signed nw = 0 \/ Int.signed nw = 1 \/ Int.signed nw = 2 \/ Int.signed nw = 3) as Hc by lia.
    destruct Hc as [Hn | [Hn | [Hn | Hn]]];
      (assert (Hnw_r : nw = Int.repr (Int.signed nw)) by (symmetry; apply Int.repr_signed); rewrite Hn in Hnw_r; rewrite Hn, Hnw_r);
      [replace (Ptrofs.add (Ptrofs.repr 24) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 0)))) with (Ptrofs.repr 24) by (rewrite <- (Ptrofs.repr_unsigned (Ptrofs.add (Ptrofs.repr 24) _)); f_equal; vm_compute; reflexivity); rewrite (tmi_ptrofs_add_small od 24 Hmod ltac:(lia)); lia
      |replace (Ptrofs.add (Ptrofs.repr 24) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 1)))) with (Ptrofs.repr 28) by (rewrite <- (Ptrofs.repr_unsigned (Ptrofs.add (Ptrofs.repr 24) _)); f_equal; vm_compute; reflexivity); rewrite (tmi_ptrofs_add_small od 28 Hmod ltac:(lia)); lia
      |replace (Ptrofs.add (Ptrofs.repr 24) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 2)))) with (Ptrofs.repr 32) by (rewrite <- (Ptrofs.repr_unsigned (Ptrofs.add (Ptrofs.repr 24) _)); f_equal; vm_compute; reflexivity); rewrite (tmi_ptrofs_add_small od 32 Hmod ltac:(lia)); lia
      |replace (Ptrofs.add (Ptrofs.repr 24) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 3)))) with (Ptrofs.repr 36) by (rewrite <- (Ptrofs.repr_unsigned (Ptrofs.add (Ptrofs.repr 24) _)); f_equal; vm_compute; reflexivity); rewrite (tmi_ptrofs_add_small od 36 Hmod ltac:(lia)); lia]. }
  match goal with Hst2 : Mem.store Mint32 _ loc _ _ = Some _ |- _ => rename Hst2 into Hst_2 end.
  rewrite Hofs_w in Hst_2.
  assert (Hu2 : Mem.unchanged_on W m0 m') by (eapply Mem.store_unchanged_on; [exact Hst_2 | intros j Hj Hw; exact (Hdisj j (ltac:(change (size_chunk Mint32) with 4 in Hj; lia)) Hw)]).
  assert (Hnw2 : Mem.load Mint16signed m' loc (Ptrofs.unsigned od + 22) = Some (Vint (Int.sign_ext 16 (Int.add nw (Int.repr 1))))).
  { rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_2 Mint16signed loc (Ptrofs.unsigned od + 22)); [exact Hnw1 | right; left; change (size_chunk Mint16signed) with 2; lia]. }
  split. { reflexivity. }
  split. { eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2]. }
  split. { exists (Int.sign_ext 16 (Int.add nw (Int.repr 1))); split; [exact Hnw2 | rewrite Hnw_s; lia]. }
  intros id0 Hn6 Hn7; rewrite !PTree.gso by assumption; reflexivity.
Qed.

Local Lemma tmi_eval_exprlist_last_wcd : forall ge e le m args tys va id t0 ty0 att,
  eval_exprlist ge e le m args tys va ->
  hd_error (rev args) = Some (Etempvar id t0) -> hd_error (rev tys) = Some (Tpointer ty0 att) ->
  forall b o, le ! id = Some (Vptr b o) -> hd_error (rev va) = Some (Vptr b o).
Proof.
  intros ge e le m args tys va id t0 ty0 att He; induction He; intros Hha Hht b o Hli; [cbn in Hha; discriminate |].
  cbn [rev] in *; destruct (rev bl) eqn:Hr.
  - destruct bl; [| assert (rev (e0 :: bl) <> []) by (cbn; intro Hx; apply app_eq_nil in Hx; discriminate (proj2 Hx)); congruence].
    inv He; cbn in Hha, Hht; inv Hha; inv Hht; inv H; [rewrite Hli in *; match goal with Hq : Some _ = Some _ |- _ => inv Hq end; unfold sem_cast, classify_cast in H0; cbn [Archi.ptr64] in H0; destruct t0; cbn [Archi.ptr64] in H0; try discriminate; inv H0; reflexivity | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  - cbn [app hd_error] in Hha; destruct (rev tyl) eqn:Hrt.
    + exfalso; assert (Hl : length tyl = length bl) by (clear -He; induction He; cbn; auto).
      apply (f_equal (@length _)) in Hr; apply (f_equal (@length _)) in Hrt; rewrite rev_length in Hr, Hrt; cbn [length] in Hr, Hrt; lia.
    + cbn [app hd_error] in Hht; pose proof (IHHe Hha Hht b o Hli) as Hv.
      destruct (rev vl) eqn:Hrv;
        [exfalso; assert (Hl : length vl = length bl) by (clear -He; induction He; cbn; auto); apply (f_equal (@length _)) in Hr; apply (f_equal (@length _)) in Hrv; rewrite rev_length in Hr, Hrv; cbn [length] in Hr, Hrv; lia
        | cbn [app hd_error]; exact Hv].
Qed.

Lemma tmi_exec_wcd_ok :
  forall (ge : genv) e le m s t le' m' out av ap ac co bd od (W : block -> Z -> Prop),
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    tmi_wcd_ok av ap ac s = true ->
    (genv_cenv ge) ! SC._WallCollisionData = Some co -> co_su co = Struct ->
    field_offset (genv_cenv ge) SC._x (co_members co) = Errors.OK (0, Full) ->
    field_offset (genv_cenv ge) SC._z (co_members co) = Errors.OK (8, Full) ->
    field_offset (genv_cenv ge) SC._numWalls (co_members co) = Errors.OK (22, Full) ->
    field_offset (genv_cenv ge) SC._walls (co_members co) = Errors.OK (24, Full) ->
    Ptrofs.unsigned od + 40 <= Ptrofs.modulus ->
    tmi_wcd_disj W bd od -> tmi_wcd_nw_inv m bd od ->
    (forall b o, W b o -> Mem.valid_block m b) ->
    (forall id b, In id av -> Genv.find_symbol ge id = Some b -> forall o, ~ W b o /\ b <> bd) ->
    (forall id, In id av -> e ! id = None) -> (forall fid, In fid ac -> e ! fid = None) ->
    (forall id, In id ap -> le ! id = Some (Vptr bd od)) ->
    (forall fid b fd va t0 m0 m1 vr,
       In fid ac -> Genv.find_symbol ge fid = Some b ->
       Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
       (forall b0 o0, W b0 o0 -> Mem.valid_block m0 b0) -> tmi_wcd_nw_inv m0 bd od ->
       hd_error (rev va) = Some (Vptr bd od) ->
       eval_funcall function_entry2 ge m0 fd va t0 m1 vr ->
       Mem.unchanged_on W m0 m1 /\ tmi_wcd_nw_inv m1 bd od) ->
    Mem.unchanged_on W m m' /\ tmi_wcd_nw_inv m' bd od /\ (forall id, In id ap -> le' ! id = le ! id).
Proof.
  intros ge e le m s t le' m' out av ap ac co bd od W Hexec.
  induction Hexec; intros Hok Hco Hsu Hfx Hfz Hfnw Hfw Hmod Hdisj Hnw Hval Hsym Henv_av Hnl Hptr Hcall;
    cbn [tmi_wcd_ok] in Hok;
    try (match type of Hok with (if tmi_wcd_inc_b ?ss then _ else _) = true => destruct (tmi_wcd_inc_b ss) eqn:Hinc; [| discriminate] end; discriminate).
  - split; [apply Mem.unchanged_on_refl | exact (conj Hnw (fun _ _ => eq_refl))].
  - destruct a1; try discriminate.
    + apply andb_true_iff in Hok as [Hlhs Hbv]; apply tmi_in_id_spec in Hlhs.
      inv H; [match goal with He : e ! _ = Some _ |- _ => rewrite (Henv_av _ Hlhs) in He; discriminate end |].
      destruct (Hsym _ _ Hlhs ltac:(eassumption) 0) as [_ Hne]; destruct Hnw as (nw & Hnw_ld & Hnw_rg).
      match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Has end;
        try (unfold tmi_by_value_b in Hbv; match goal with Ham : access_mode _ = By_copy |- _ => rewrite Ham in Hbv; discriminate end).
      cbn [Mem.storev] in *; split; [eapply Mem.store_unchanged_on; [eassumption | intros j _ Hw; exact (proj1 (Hsym _ _ Hlhs ltac:(eassumption) j) Hw)] | split; [exists nw; split; [match goal with Hst : Mem.store _ _ _ _ _ = _ |- _ => rewrite (Mem.load_store_other _ _ _ _ _ _ Hst Mint16signed bd _ (or_introl (not_eq_sym Hne))); exact Hnw_ld end | exact Hnw_rg] | auto]].
    + destruct a1; try discriminate.
      * apply andb_true_iff in Hok as [Hlhs Hbv]; apply tmi_in_id_spec in Hlhs.
        assert (Hsym_loc : Genv.find_symbol ge i0 = Some loc).
        { inv H; match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv He end;
            match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [rewrite (Henv_av _ Hlhs) in *; discriminate |] end;
            match goal with Hty : typeof (Evar _ _) = _ |- _ => cbn [typeof] in Hty; subst t0 end;
            match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end;
            assumption. }
        destruct (Hsym _ _ Hlhs Hsym_loc 0) as [_ Hne]; destruct Hnw as (nw & Hnw_ld & Hnw_rg).
        match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Has end;
          try (unfold tmi_by_value_b in Hbv; match goal with Ham : access_mode _ = By_copy |- _ => rewrite Ham in Hbv; discriminate end).
        -- cbn [Mem.storev] in *; split; [eapply Mem.store_unchanged_on; [eassumption | intros j _ Hw; exact (proj1 (Hsym _ _ Hlhs Hsym_loc j) Hw)] | split; [exists nw; split; [match goal with Hst : Mem.store _ _ _ _ _ = _ |- _ => rewrite (Mem.load_store_other _ _ _ _ _ _ Hst Mint16signed bd _ (or_introl (not_eq_sym Hne))); exact Hnw_ld end | exact Hnw_rg] | auto]].
        -- match goal with Hst : context [store_bitfield] |- _ => inv Hst end.
           cbn [Mem.storev] in *; split; [eapply Mem.store_unchanged_on; [eassumption | intros j _ Hw; exact (proj1 (Hsym _ _ Hlhs Hsym_loc j) Hw)] |].
           split; [exists nw; split; [| exact Hnw_rg] | auto].
           eapply (Mem.load_unchanged_on (fun b _ => b <> loc)); [eapply Mem.store_unchanged_on; [eassumption | intros j _ Hne0; exact (Hne0 eq_refl)] | intros _ _; exact (not_eq_sym Hne) | exact Hnw_ld].
      * destruct a1; try discriminate; destruct t0; try discriminate.
        apply andb_true_iff in Hok as [Hlf Hbv]; apply andb_true_iff in Hlf as [Hlf2 Hxz]; apply andb_true_iff in Hlf2 as [Hip Hst].
        apply Pos.eqb_eq in Hst; subst; apply tmi_in_id_spec in Hip; pose proof (Hptr _ Hip) as Hp0.
        assert (Hfo_ok : exists off, (off = 0 \/ off = 8) /\ field_offset (genv_cenv ge) i (co_members co) = Errors.OK (off, Full))
          by (apply orb_true_iff in Hxz as [Hx | Hz]; [apply Pos.eqb_eq in Hx; rewrite Hx; exists 0; exact (conj (or_introl eq_refl) Hfx) | apply Pos.eqb_eq in Hz; rewrite Hz; exists 8; exact (conj (or_intror eq_refl) Hfz)]).
        destruct Hfo_ok as (off & Hofs & Hfo).
        pose proof (tmi_wcd_field_lval _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hco Hsu Hfo Hp0 H) as (-> & -> & ->).
        destruct Hdisj as (Hdx & Hdz & _); destruct Hnw as (nw & Hnw_ld & Hnw_rg).
        match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Has; [| match goal with Ham : access_mode _ = By_copy |- _ => rewrite Ham in Hbv; discriminate end] end.
        assert (Hsz : size_chunk chunk <= 4) by (match goal with Ha : access_mode _ = By_value chunk |- _ => rewrite Ha in Hbv; apply Z.leb_le in Hbv; exact Hbv end).
        cbn [Mem.storev] in *; rewrite (tmi_ptrofs_add_small od off Hmod ltac:(destruct Hofs; lia)) in *.
        split; [eapply Mem.store_unchanged_on; [eassumption | intros j Hj Hw; destruct Hofs as [-> | ->]; [exact (Hdx j ltac:(lia) Hw) | exact (Hdz j ltac:(lia) Hw)]]
               | split; [exists nw; split; [| exact Hnw_rg] | auto]].
        match goal with Hst0 : Mem.store _ _ _ _ _ = Some _ |- _ => rewrite (Mem.load_store_other _ _ _ _ _ _ Hst0 Mint16signed bd (Ptrofs.unsigned od + 22)); [exact Hnw_ld | right; right; destruct Hofs; lia] end.
  - split; [apply Mem.unchanged_on_refl | split; [exact Hnw | intros id0 Hid0]].
    apply negb_true_iff in Hok; rewrite PTree.gso; [reflexivity | intro Heq; subst; rewrite (proj2 (tmi_in_id_spec id ap) Hid0) in Hok; discriminate].
  - destruct a; try discriminate; destruct t0; try (rewrite andb_false_r in Hok; discriminate).
    apply andb_true_iff in Hok as [Hopt Hfc0]; apply andb_true_iff in Hfc0 as [Hfid Harg]; apply tmi_in_id_spec in Hfid.
    match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hev end.
    match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [match goal with He : e ! _ = Some _ |- _ => rewrite (Hnl _ Hfid) in He; discriminate end |] end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (cbn [access_mode] in *; discriminate); try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.
    match goal with Hct : classify_fun _ = _ |- _ => cbn [classify_fun] in Hct; inv Hct end.
    match goal with Hev : eval_exprlist _ _ _ _ ?al ?tl0 _ |- _ => set (argl := al) in *; set (ptyl := tl0) in *; rename Hev into Hevl end.
    destruct (rev argl) as [| a0 rr] eqn:Hra; [discriminate |]; destruct a0; try discriminate.
    destruct (rev ptyl) as [| tlast tr] eqn:Hrt; [discriminate |]; destruct tlast; try discriminate.
    apply tmi_in_id_spec in Harg.
    assert (Hlast : hd_error (rev vargs) = Some (Vptr bd od))
      by (eapply tmi_eval_exprlist_last_wcd; [exact Hevl | rewrite Hra; reflexivity | rewrite Hrt; reflexivity | exact (Hptr _ Harg)]).
    destruct (Hcall _ _ _ _ _ _ _ _ Hfid ltac:(eassumption) ltac:(eassumption) Hval Hnw Hlast ltac:(eassumption)) as [Hu Hnw'].
    split; [exact Hu | split; [exact Hnw' | intros id0 Hid0; destruct optid; cbn [set_opttemp]; [rewrite PTree.gso; [reflexivity | intro Heq; subst; apply negb_true_iff in Hopt; rewrite (proj2 (tmi_in_id_spec _ ap) Hid0) in Hopt; discriminate] | reflexivity]]].
  - destruct (tmi_wcd_inc_b (Ssequence s1 s2)) eqn:Hinc.
    + apply andb_true_iff in Hok as [Hdt Hn7]; apply andb_true_iff in Hdt as [Hd_in Hn6]; apply tmi_in_id_spec in Hd_in; apply negb_true_iff in Hn6, Hn7.
      pose proof (tmi_step_wcd_inc_b ge e le m (Ssequence s1 s2) (t1 ** t2) le2 m2 out co bd od W Hinc Hco Hsu Hfnw Hfw Hmod Hdisj Hnw (Hptr _ Hd_in) ltac:(eapply exec_Sseq_1; eassumption)) as (_ & Hu & Hnw' & Hkp).
      split; [exact Hu | split; [exact Hnw' | intros id0 Hid0; exact (Hkp id0 (fun Hx => ltac:(subst; rewrite (proj2 (tmi_in_id_spec _ _) Hid0) in Hn6; discriminate)) (fun Hx => ltac:(subst; rewrite (proj2 (tmi_in_id_spec _ _) Hid0) in Hn7; discriminate)))]].
    + apply andb_true_iff in Hok as [H1 H2]; destruct (IHHexec1 H1 Hco Hsu Hfx Hfz Hfnw Hfw Hmod Hdisj Hnw Hval Hsym Henv_av Hnl Hptr Hcall) as (Hu1 & Hnw1 & Hk1).
      assert (Hval1 : forall b o, W b o -> Mem.valid_block m1 b) by (intros b o Hw; exact (Mem.valid_block_unchanged_on _ _ _ _ Hu1 (Hval b o Hw))).
      assert (Hptr1 : forall id, In id ap -> le1 ! id = Some (Vptr bd od)) by (intros id Hi; rewrite (Hk1 id Hi); exact (Hptr id Hi)).
      destruct (IHHexec2 H2 Hco Hsu Hfx Hfz Hfnw Hfw Hmod Hdisj Hnw1 Hval1 Hsym Henv_av Hnl Hptr1 Hcall) as (Hu2 & Hnw2 & Hk2).
      split; [eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2] | split; [exact Hnw2 | intros id Hi; rewrite (Hk2 id Hi), (Hk1 id Hi); reflexivity]].
  - destruct (tmi_wcd_inc_b (Ssequence s1 s2)) eqn:Hinc.
    + apply andb_true_iff in Hok as [Hdt _]; apply andb_true_iff in Hdt as [Hd_in _]; apply tmi_in_id_spec in Hd_in.
      exfalso; exact (H (proj1 (tmi_step_wcd_inc_b ge e le m (Ssequence s1 s2) _ le1 m1 out co bd od W Hinc Hco Hsu Hfnw Hfw Hmod Hdisj Hnw (Hptr _ Hd_in) ltac:(eapply exec_Sseq_2; eassumption)))).
    + apply andb_true_iff in Hok as [H1 _]; exact (IHHexec H1 Hco Hsu Hfx Hfz Hfnw Hfw Hmod Hdisj Hnw Hval Hsym Henv_av Hnl Hptr Hcall).
  - apply andb_true_iff in Hok as [H1 H2]; destruct b; [exact (IHHexec H1 Hco Hsu Hfx Hfz Hfnw Hfw Hmod Hdisj Hnw Hval Hsym Henv_av Hnl Hptr Hcall) | exact (IHHexec H2 Hco Hsu Hfx Hfz Hfnw Hfw Hmod Hdisj Hnw Hval Hsym Henv_av Hnl Hptr Hcall)].
  - split; [apply Mem.unchanged_on_refl | exact (conj Hnw (fun _ _ => eq_refl))].
  - split; [apply Mem.unchanged_on_refl | exact (conj Hnw (fun _ _ => eq_refl))].
  - split; [apply Mem.unchanged_on_refl | exact (conj Hnw (fun _ _ => eq_refl))].
  - split; [apply Mem.unchanged_on_refl | exact (conj Hnw (fun _ _ => eq_refl))].
  - apply andb_true_iff in Hok as [H1 _]; exact (IHHexec H1 Hco Hsu Hfx Hfz Hfnw Hfw Hmod Hdisj Hnw Hval Hsym Henv_av Hnl Hptr Hcall).
  - apply andb_true_iff in Hok as [H1 H2]; destruct (IHHexec1 H1 Hco Hsu Hfx Hfz Hfnw Hfw Hmod Hdisj Hnw Hval Hsym Henv_av Hnl Hptr Hcall) as (Hu1 & Hnw1 & Hk1).
    assert (Hval1 : forall b o, W b o -> Mem.valid_block m1 b) by (intros b o Hw; exact (Mem.valid_block_unchanged_on _ _ _ _ Hu1 (Hval b o Hw))).
    assert (Hptr1 : forall id, In id ap -> le1 ! id = Some (Vptr bd od)) by (intros id Hi; rewrite (Hk1 id Hi); exact (Hptr id Hi)).
    destruct (IHHexec2 H2 Hco Hsu Hfx Hfz Hfnw Hfw Hmod Hdisj Hnw1 Hval1 Hsym Henv_av Hnl Hptr1 Hcall) as (Hu2 & Hnw2 & Hk2).
    split; [eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2] | split; [exact Hnw2 | intros id Hi; rewrite (Hk2 id Hi), (Hk1 id Hi); reflexivity]].
  - apply andb_true_iff in Hok as [H1 H2]; destruct (IHHexec1 H1 Hco Hsu Hfx Hfz Hfnw Hfw Hmod Hdisj Hnw Hval Hsym Henv_av Hnl Hptr Hcall) as (Hu1 & Hnw1 & Hk1).
    assert (Hval1 : forall b o, W b o -> Mem.valid_block m1 b) by (intros b o Hw; exact (Mem.valid_block_unchanged_on _ _ _ _ Hu1 (Hval b o Hw))).
    assert (Hptr1 : forall id, In id ap -> le1 ! id = Some (Vptr bd od)) by (intros id Hi; rewrite (Hk1 id Hi); exact (Hptr id Hi)).
    destruct (IHHexec2 H2 Hco Hsu Hfx Hfz Hfnw Hfw Hmod Hdisj Hnw1 Hval1 Hsym Henv_av Hnl Hptr1 Hcall) as (Hu2 & Hnw2 & Hk2).
    assert (Hval2 : forall b o, W b o -> Mem.valid_block m2 b) by (intros b o Hw; exact (Mem.valid_block_unchanged_on _ _ _ _ Hu2 (Hval1 b o Hw))).
    assert (Hptr2 : forall id, In id ap -> le2 ! id = Some (Vptr bd od)) by (intros id Hi; rewrite (Hk2 id Hi), (Hk1 id Hi); exact (Hptr id Hi)).
    destruct (IHHexec3 (proj2 (andb_true_iff _ _) (conj H1 H2)) Hco Hsu Hfx Hfz Hfnw Hfw Hmod Hdisj Hnw2 Hval2 Hsym Henv_av Hnl Hptr2 Hcall) as (Hu3 & Hnw3 & Hk3).
    split; [eapply Mem.unchanged_on_trans; [exact Hu1 | eapply Mem.unchanged_on_trans; [exact Hu2 | exact Hu3]] | split; [exact Hnw3 | intros id Hi; rewrite (Hk3 id Hi), (Hk2 id Hi), (Hk1 id Hi); reflexivity]].
Qed.

Lemma tmi_find_wall_collisions_from_list_frame :
  forall (ge : genv) m sn bd od t m' vres co (W : block -> Z -> Prop),
    (genv_cenv ge) ! SC._WallCollisionData = Some co -> co_su co = Struct ->
    field_offset (genv_cenv ge) SC._x (co_members co) = Errors.OK (0, Full) ->
    field_offset (genv_cenv ge) SC._z (co_members co) = Errors.OK (8, Full) ->
    field_offset (genv_cenv ge) SC._numWalls (co_members co) = Errors.OK (22, Full) ->
    field_offset (genv_cenv ge) SC._walls (co_members co) = Errors.OK (24, Full) ->
    Ptrofs.unsigned od + 40 <= Ptrofs.modulus ->
    tmi_wcd_disj W bd od -> tmi_wcd_nw_inv m bd od ->
    (forall b o, W b o -> Mem.valid_block m b) ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_wall_collisions_from_list) [sn; Vptr bd od] t m' vres ->
    Mem.unchanged_on W m m' /\ tmi_wcd_nw_inv m' bd od.
Proof.
  intros ge m sn bd od t m' vres co W Hco Hsu Hfx Hfz Hfnw Hfw Hmod Hdisj Hnw Hval Hfc.
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [fn_vars SC.f_find_wall_collisions_from_list] in *; match goal with Hal : alloc_variables _ _ _ [] _ _ |- _ => inv Hal end.
  match goal with Hf : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env in Hf; cbn in Hf; inv Hf end.
  match goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params SC.f_find_wall_collisions_from_list bind_parameter_temps] in Hbt; inv Hbt end.
  match goal with Hb : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rename Hb into Hb0 end.
  pose proof (tmi_exec_wcd_ok ge empty_env _ _ _ t _ _ _ [] [SC._data] [] co bd od W Hb0 (proj1 tmi_wcd_checks)
                Hco Hsu Hfx Hfz Hfnw Hfw Hmod Hdisj Hnw Hval
                (fun _ _ Hi => False_rect _ Hi) (fun _ Hi => False_rect _ Hi) (fun _ Hi => False_rect _ Hi)
                (fun id Hi => ltac:(cbn in Hi; destruct Hi as [<- | []]; rewrite PTree.gss; reflexivity))
                (fun _ _ _ _ _ _ _ _ Hi => False_rect _ Hi)) as (Hu & Hnw' & _).
  exact (conj Hu Hnw').
Qed.

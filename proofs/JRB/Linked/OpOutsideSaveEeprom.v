(* OpOutsideSaveEeprom.v -- ClightBigstep Proofs: signature, eeprom, menu, do_save, erase, copy *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos String Lia Lra.
Import ListNotations.
From Flocq Require Import IEEE754.Binary.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require save_file.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBTopSpec OpStarSpawnAndSave OpJRBCourseAndStar3Unique
  OpPowerOnSavePreservation OpJRBGlueDischarge OpOutsideSaveCore OpOutsideSaveMutatorsA.

Local Open Scope Z_scope.

Local Lemma ose_cast_ptr_void :
  forall b o ty m v,
    sem_cast (Vptr b o) (tptr ty) (tptr tvoid) m = Some v -> v = Vptr b o.
Proof. intros b o ty m v H; cbn [sem_cast classify_cast] in H; inv H; reflexivity. Qed.

Local Lemma ose_cast_sizeof :
  forall ge ty sz ty2 m v,
    sizeof ge ty = sz -> 0 <= sz <= 4294967295 -> (ty2 = tint \/ ty2 = tuint) ->
    sem_cast (Vptrofs (Ptrofs.repr (sizeof ge ty))) tuint ty2 m = Some v ->
    v = Vint (Int.repr sz).
Proof.
  intros ge ty sz ty2 m v Hsz Hr [-> | ->] H; unfold Vptrofs, Ptrofs.to_int in H;
    rewrite obj_ptr64_false, Hsz, Ptrofs.unsigned_repr in H by (rewrite obj_ptrofs_max_unsigned; lia);
    cbn [sem_cast classify_cast] in H; inv H; reflexivity.
Qed.

Lemma op_add_save_block_signature_unchanged :
  forall lp m b_save ofs sz mag t m' vres,
    jrb_linked_core lp ->
    0 <= ofs -> 4 <= sz <= 64 -> ofs + sz <= 512 ->
    (forall fi cp, 0 <= fi < 4 -> 0 <= cp < 2 -> jrb_star3_save_ofs fi cp < ofs + sz - 4 \/ ofs + sz <= jrb_star3_save_ofs fi cp) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_add_save_block_signature)
      [Vptr b_save (Ptrofs.repr ofs); Vint (Int.repr sz); mag] t m' vres ->
    Mem.unchanged_on (is_jrb_star3_byte b_save) m m'.
Proof.
  intros lp m b_save ofs sz mag t m' vres Hcore Hofs Hsz Hhi Hdisj Hfc.
  pose proof (jrb_linked_core_has_save_full_cenv lp Hcore) as Hce.
  destruct Hce as (_ & _ & _ & sg & _ & _ & _ & Hsg & _ & _ & _ & Usg & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hf_mag & Hf_chk).
  destruct (jrb_linked_core_resolves_all_save_fns lp Hcore) as (_ & _ & _ & _ & _ & Hr_chk & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_add_save_block_signature _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  clear Hfc; cbn [fn_body save_file.f_add_save_block_signature] in Hex.
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & _ & Hs_sig & Hs_rest) | [Hne Hs_sig]];
    [| destruct (exec_set_inv Hs_sig) as (? & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_set_inv Hs_sig) as (vsig & Hvsig & _ & -> & -> & _).
  assert (Hsig_val : vsig = Vptr b_save (Ptrofs.repr (ofs + (sz - 4)))).
  { inv Hvsig; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end].
    lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
    lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
    lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._size _) _ |- _ => inv He; [lazymatch goal with E : _ ! save_file._size = Some _ |- _ => cbn in E; injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
    lazymatch goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr 4) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
    lazymatch goal with He : eval_expr _ _ _ _ (Ecast (Etempvar save_file._buffer _) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      lazymatch goal with He2 : eval_expr _ _ _ _ (Etempvar save_file._buffer _) _ |- _ => inv He2; [lazymatch goal with E : _ ! save_file._buffer = Some _ |- _ => cbn in E; injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end end.
    lazymatch goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_sub, sem_binarith, classify_sub, classify_binarith, sem_cast, classify_cast in Hs; rewrite !obj_ptr64_false in Hs; cbn in Hs; inv Hs end.
    lazymatch goal with Hc : sem_cast (Vptr b_save _) _ _ _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hc; inv Hc end.
    lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int sizeof tuchar] in Hs; rewrite ?obj_ptr64_false in Hs; inv Hs end.
    lazymatch goal with Hc : sem_cast (Vptr b_save _) _ _ _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hc; inv Hc end.
    f_equal; unfold Ptrofs.of_ints; rewrite Int.sub_signed, (Int.signed_repr sz), (Int.signed_repr 4), (Int.signed_repr (sz - 4)) by (destruct ose_int_bounds as (? & ? & _); lia);
    rewrite Ptrofs.mul_commut, Ptrofs.mul_one, ose_ptrofs_add_repr; reflexivity. }
  subst vsig.
  destruct (exec_seq_inv Hs_rest) as [(? & le2 & m2 & ? & _ & Ha_mag & Hs_rest2) | [Hne Ha_mag]];
    [| destruct (exec_assign_inv Ha_mag) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_assign_inv Ha_mag) as (b1 & o1 & bf1 & ? & v1 & Hl1 & _ & _ & Has1 & _ & -> & _).
  destruct (exec_seq_inv Hs_rest2) as [(? & le3 & m3 & ? & _ & Hc_chk & Ha_chk) | [Hne Hc_chk]];
    [| destruct (exec_call_inv Hc_chk) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_call_inv Hc_chk) as (? & ? & ? & vf1 & ? & fd1 & vr1 & _ & Ha_f1 & _ & Hff1 & _ & Hfc1 & -> & _).
  destruct (exec_assign_inv Ha_chk) as (b2 & o2 & bf2 & ? & v2 & Hl2 & _ & _ & Has2 & _ & _ & _).
  pose proof (ose_call_resolve_lp Hr_chk Ha_f1 Hff1) as ->.
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (sf_getters_readonly _ _ _ _ _ _ Hcore))))) Hfc1) as ->.
  assert (Hsig_store : forall leX mX mY fld fofs bX oX bfX vX,
    leX ! save_file._sig = Some (Vptr b_save (Ptrofs.repr (ofs + (sz - 4)))) ->
    field_offset (genv_cenv (globalenv lp)) fld (co_members sg) = OK (fofs, Full) ->
    (fofs = 0 \/ fofs = 2) ->
    eval_lvalue (globalenv lp) empty_env leX mX (Efield (Ederef (Etempvar save_file._sig (tptr (Tstruct save_file._SaveBlockSignature noattr))) (Tstruct save_file._SaveBlockSignature noattr)) fld tushort) bX oX bfX ->
    assign_loc (globalenv lp) tushort mX bX oX bfX vX mY ->
    Mem.unchanged_on (is_jrb_star3_byte b_save) mX mY).
  { clear Hcore Hex; intros leX mX mY fld fofs bX oX bfX vX Hsl Hfo Hf_r HlX HaX.
    inv HlX; [| cbn [typeof] in *; discriminate];
      lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He;
        lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate; try (lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end;
        lazymatch goal with Hld : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hld;
          lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar save_file._sig _) _ |- _ => inv Ht; [lazymatch goal with E : leX ! save_file._sig = Some _ |- _ => rewrite Hsl in E; injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end end end.
    try (lazymatch goal with Et : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Et; injection Et as <- <- end);
    try (lazymatch goal with Et : Tstruct _ _ = Tstruct _ _ |- _ => injection Et as <- <- end);
    rewrite Hsg in *; lazymatch goal with E : Some _ = Some _ |- _ => symmetry in E; inv E end;
    rewrite Hfo in *; lazymatch goal with E : OK _ = OK _ |- _ => symmetry in E; inv E end.
    inv HaX; cbn [access_mode tushort] in *; try discriminate; lazymatch goal with E : By_value _ = By_value _ |- _ => injection E as <- end; unfold Mem.storev in *.
    eapply Mem.store_unchanged_on; [eassumption | intros o Ho [_ (f0 & c0 & Hf0 & Hc0 & ->)]].
    cbn [size_chunk] in Ho; rewrite ose_ptrofs_add_repr, Ptrofs.unsigned_repr in Ho by (rewrite obj_ptrofs_max_unsigned; lia).
    destruct (Hdisj f0 c0 Hf0 Hc0); lia. }
  cbn [typeof] in Has1, Has2.
  eapply (Hsig_store _ _ _ save_file._magic 0) in Hl1; [| apply PTree.gss | exact Hf_mag | left; reflexivity | exact Has1].
  eapply (Hsig_store _ _ _ save_file._chksum 2) in Hl2; [| cbn [set_opttemp]; rewrite PTree.gso by discriminate; apply PTree.gss | exact Hf_chk | right; reflexivity | exact Has2].
  exact (Mem.unchanged_on_trans _ _ _ _ Hl1 Hl2).
Qed.

Lemma op_write_eeprom_data_unchanged :
  forall lp m b_save bm b_pool vargs t m' vres,
    jrb_linked_core lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_write_eeprom_data) vargs t m' vres ->
    Mem.unchanged_on (fun b _ => b = b_save) m m'.
Proof.
  intros lp m b_save bm b_pool vargs t m' vres Hcore Habi Hfc.
  destruct (jrb_core_resolves_save_exts lp Hcore) as (_ & _ & (b_ew & Hs_ew & Hf_ew)).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_write_eeprom_data _ _ _ _ eq_refl Hfc) as (le0 & le' & out & _ & Hex).
  eapply (exec_stmt_inv (globalenv lp) empty_env (fun _ mx => Mem.unchanged_on (fun b _ => b = b_save) m mx)
    (fun _ _ => True) (fun _ _ => False)
    (fun _ fn _ => fn = Evar save_file._osEepromLongWrite (Tfunction ((tptr (Tstruct save_file._OSMesgQueue_s noattr)) :: tuchar :: (tptr tuchar) :: tint :: nil) tint cc_default)));
    [exact (fun _ _ _ _ _ H _ _ => H) | intros; contradiction | | exact Hex | | apply Mem.unchanged_on_refl].
  - clear Hex Hcore Hfc; intros le mx opt fn args tyf tyr cc vf fd vargs0 t0 my vres0 Hu -> _ Hvf _ Hff Hfc0.
    pose proof (ose_call_resolve Hs_ew Hf_ew Hvf Hff) as ->; inv Hfc0.
    destruct Habi as (_ & _ & _ & _ & _ & Hwr & _ & _).
    destruct (Hwr _ _ _ _ _ _ ltac:(eassumption)) as (? & ? & ? & ? & ? & ? & _ & _ & -> & _).
    exact Hu.
  - cbn [fn_body save_file.f_write_eeprom_data stmt_ok]; repeat split; try exact I; reflexivity.
Qed.

Local Lemma ose_eval_menu_ptr :
  forall ge le m b_save cp v,
    cenv_has_save_full ge -> Genv.find_symbol ge save_file._gSaveBuffer = Some b_save -> (cp = 0 \/ cp = 1) ->
    eval_expr ge empty_env le m
      (Ebinop Oadd (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr))
        save_file._menuData (tarray (Tstruct save_file._MainMenuSaveData noattr) 2))
        (Econst_int (Int.repr cp) tint) (tptr (Tstruct save_file._MainMenuSaveData noattr))) v ->
    v = Vptr b_save (Ptrofs.repr (448 + 32 * cp)).
Proof.
  intros ge le m b_save cp v Hce Hs Hcp Hv.
  destruct Hce as (sb & _ & mm & _ & Hsb & _ & Hmm & _ & Usb & _ & Umm & _ & _ & Hmm_sz & _ & _ & Hf_menu & _).
  inv Hv; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end].
  lazymatch goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr cp) _) _ |- _ => inv Hc; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  lazymatch goal with Hf : eval_expr _ _ _ _ (Efield _ save_file._menuData _) _ |- _ =>
    inv Hf; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate; try (lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end;
    lazymatch goal with Hlf : eval_lvalue _ _ _ _ (Efield _ save_file._menuData _) _ _ _ |- _ => inv Hlf; [| cbn [typeof] in *; discriminate] end end.
  lazymatch goal with Hv0 : eval_expr _ _ _ _ (Evar save_file._gSaveBuffer _) _ |- _ =>
    inv Hv0; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate; try (lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end;
    lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Evar save_file._gSaveBuffer _) _ _ _ |- _ => inv Hlv; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | rewrite Hs in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end] end end.
  try (lazymatch goal with Et : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Et; injection Et as <- <- end);
  try (lazymatch goal with Et : Tstruct _ _ = Tstruct _ _ |- _ => injection Et as <- <- end);
  rewrite Hsb in *; lazymatch goal with E : Some _ = Some _ |- _ => symmetry in E; inv E end;
  rewrite Hf_menu in *; lazymatch goal with E : OK _ = OK _ |- _ => symmetry in E; inv E end.
  cbn [sizeof] in Hmm_sz; rewrite Hmm in Hmm_sz.
  lazymatch goal with Hbo : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int tint] in Hbo; rewrite ?obj_ptr64_false in Hbo; cbn in Hbo; rewrite Hmm, Hmm_sz in Hbo; inv Hbo end.
  f_equal; unfold Ptrofs.of_ints, Ptrofs.mul; rewrite Int.signed_repr by (destruct ose_int_bounds as (? & ? & _); lia);
  rewrite Ptrofs.add_zero_l, (Ptrofs.unsigned_repr 32), (Ptrofs.unsigned_repr cp), ose_ptrofs_add_repr by (rewrite obj_ptrofs_max_unsigned; lia); reflexivity.
Qed.

Lemma op_save_main_menu_data_unchanged :
  forall lp m b_save bm b_pool t m' vres,
    jrb_linked_core lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_main_menu_data) nil t m' vres ->
    Mem.unchanged_on (is_jrb_star3_byte b_save) m m'.
Proof.
  intros lp m b_save bm b_pool t m' vres Hcore Habi Hs_sb Hfc.
  pose proof (jrb_linked_core_has_save_full_cenv lp Hcore) as Hce.
  pose proof Hce as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hmm_sz & _).
  destruct (jrb_linked_core_resolves_all_save_fns lp Hcore) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hr_sig & Hr_wr & _).
  destruct (jrb_core_resolves_save_exts lp Hcore) as (_ & (b_bc & Hs_bc & Hf_bc) & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_main_menu_data _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  clear Hfc; cbn [fn_body save_file.f_save_main_menu_data] in Hex.
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & _ & Hs_set & Hif) | [Hne Hs_set]];
    [| destruct (exec_set_inv Hs_set) as (? & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_set_inv Hs_set) as (? & _ & _ & -> & -> & _).
  destruct (exec_if_inv Hif) as (? & b_if & _ & _ & Hbr).
  destruct b_if; [| destruct (exec_skip_inv Hbr) as (_ & _ & -> & _); apply Mem.unchanged_on_refl].
  destruct (exec_seq_inv Hbr) as [(? & le2 & m2 & ? & _ & Hc1 & Hr1) | [Hne Hc1]];
    [| destruct (exec_call_inv Hc1) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_seq_inv Hr1) as [(? & le3 & m3 & ? & _ & Hc2 & Hr2) | [Hne Hc2]];
    [| destruct (exec_call_inv Hc2) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_seq_inv Hr2) as [(? & le4 & m4 & ? & _ & Hc3 & Ha4) | [Hne Hc3]];
    [| destruct (exec_call_inv Hc3) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_call_var_inv Hc1) as (vf1 & va1 & fd1 & vr1 & Ha1 & Harg1 & Hff1 & Hfc1 & _ & _).
  destruct (exec_call_var_inv Hc2) as (vf2 & va2 & fd2 & vr2 & Ha2 & Harg2 & Hff2 & Hfc2 & _ & _).
  destruct (exec_call_var_inv Hc3) as (vf3 & va3 & fd3 & vr3 & Ha3 & _ & Hff3 & Hfc3 & _ & _).
  destruct (exec_assign_inv Ha4) as (b4 & o4 & bf4 & ? & v4 & Hl4 & _ & _ & Has4 & _ & _ & _).
  pose proof (ose_call_resolve_lp Hr_sig Ha1 Hff1) as ->.
  pose proof (ose_call_resolve Hs_bc Hf_bc Ha2 Hff2) as ->.
  pose proof (ose_call_resolve_lp Hr_wr Ha3 Hff3) as ->.
  (* 1. add_save_block_signature(menuData[0], 32, 18505) *)
  inv Harg1; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => pose proof (ose_eval_menu_ptr _ _ _ _ 0 _ Hce Hs_sb (or_introl eq_refl) He) as Eptr; subst end;
    lazymatch goal with Hca : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (ose_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast (Vptrofs _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (ose_cast_sizeof _ _ 32 _ _ _ Hmm_sz ltac:(lia) (or_introl eq_refl) Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  pose proof (op_add_save_block_signature_unchanged _ _ _ 448 32 _ _ _ _ Hcore ltac:(lia) ltac:(lia) ltac:(lia) (fun f0 c0 Hf0 Hc0 => ltac:(unfold jrb_star3_save_ofs; lia)) Hfc1) as Hu1.
  (* 2. bcopy(menuData[0], menuData[1], 32) *)
  inv Harg2; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int (Int.repr 0) _) _) _ |- _ => pose proof (ose_eval_menu_ptr _ _ _ _ 0 _ Hce Hs_sb (or_introl eq_refl) He) as Eptr; subst end;
    lazymatch goal with Hca : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (ose_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int (Int.repr 1) _) _) _ |- _ => pose proof (ose_eval_menu_ptr _ _ _ _ 1 _ Hce Hs_sb (or_intror eq_refl) He) as Eptr; subst end;
    lazymatch goal with Hca : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (ose_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast (Vptrofs _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (ose_cast_sizeof _ _ 32 _ _ _ Hmm_sz ltac:(lia) (or_intror eq_refl) Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  inv Hfc2; lazymatch goal with Hec : external_call _ _ _ _ _ _ _ |- _ => destruct (ose_abi_bcopy _ _ _ _ _ _ _ _ _ _ _ _ _ _ Habi Hec) as [Hu2_raw _] end.
  assert (Hu2 : Mem.unchanged_on (is_jrb_star3_byte b_save) m2 m3).
  { eapply Mem.unchanged_on_implies; [exact Hu2_raw | intros b0 o0 [-> (f0 & c0 & Hf0 & Hc0 & ->)]].
    right; left; rewrite Ptrofs.unsigned_repr by (rewrite obj_ptrofs_max_unsigned; lia); unfold jrb_star3_save_ofs; lia. }
  (* 3. write_eeprom_data *)
  pose proof (op_write_eeprom_data_unchanged _ _ _ _ _ _ _ _ _ Hcore Habi Hfc3) as Hu3_raw.
  (* 4. gMainMenuDataModified = 0 *)
  destruct (ose_gvar_store_other _ _ _ _ b_save save_file._gMainMenuDataModified _ _ _ _ _ _ (PTree.gempty _ _) Hs_sb ltac:(discriminate) Hl4 Has4) as (_ & Hu4_raw & _).
  eapply Mem.unchanged_on_trans; [exact Hu1 | eapply Mem.unchanged_on_trans; [exact Hu2 | eapply Mem.unchanged_on_trans]].
  - eapply Mem.unchanged_on_implies; [exact Hu3_raw | intros ? ? [-> _]; reflexivity].
  - eapply Mem.unchanged_on_implies; [exact Hu4_raw | intros ? ? [-> _]; reflexivity].
Qed.

Theorem op_save_file_do_save_preserves_all4 :
  forall lp m b_save bm b_pool fi t m' vres,
    jrb_linked_core lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    0 <= fi < 4 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_do_save) [Vint (Int.repr fi)] t m' vres ->
    all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m'.
Proof.
  intros lp m b_save bm b_pool fi t m' vres Hcore Habi Hs_sb Hfi Hfc Hall.
  pose proof (jrb_linked_core_has_save_full_cenv lp Hcore) as Hce.
  pose proof Hce as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsf_sz & _).
  destruct (jrb_linked_core_resolves_all_save_fns lp Hcore) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hr_sig & Hr_wr & Hr_menu & _).
  destruct (jrb_core_resolves_save_exts lp Hcore) as (_ & (b_bc & Hs_bc & Hf_bc) & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_do_save _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  clear Hfc; cbn [fn_body save_file.f_save_file_do_save] in Hex.
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & _ & Hs_blk & Hc_menu) | [Hne Hs_blk]].
  2: { destruct (exec_seq_inv Hs_blk) as [(? & ? & ? & ? & _ & _ & Hif) | [_ Hset]];
       [destruct (exec_if_inv Hif) as (? & b0 & _ & _ & Hbr); destruct b0;
        [destruct (exec_seq_inv Hbr) as [(? & ? & ? & ? & _ & _ & Hr1) | [_ Hc]];
         [destruct (exec_seq_inv Hr1) as [(? & ? & ? & ? & _ & _ & Hr2) | [_ Hc]];
          [destruct (exec_seq_inv Hr2) as [(? & ? & ? & ? & _ & _ & Has) | [_ Hc]];
           [destruct (exec_assign_inv Has) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))
           | destruct (exec_call_inv Hc) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))]
          | destruct (exec_call_inv Hc) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))]
         | destruct (exec_call_inv Hc) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))]
        | destruct (exec_skip_inv Hbr) as (_ & _ & _ & Hout); exact (False_ind _ (Hne Hout))]
       | destruct (exec_set_inv Hset) as (? & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))]. }
  assert (Hall1 : all4_jrb_star3_bit0 b_save m1).
  { destruct (exec_seq_inv Hs_blk) as [(? & leA & mA & ? & _ & Hs_set & Hif) | [Hne Hs_set]];
      [| destruct (exec_set_inv Hs_set) as (? & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
    destruct (exec_set_inv Hs_set) as (vt1 & _ & _ & -> & -> & _).
    destruct (exec_if_inv Hif) as (? & b_if & _ & _ & Hbr).
    destruct b_if; [| destruct (exec_skip_inv Hbr) as (_ & _ & -> & _); exact Hall].
    destruct (exec_seq_inv Hbr) as [(? & le2 & m2 & ? & _ & Hc1 & Hr1) | [Hne Hc1]];
      [| destruct (exec_call_inv Hc1) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
    destruct (exec_seq_inv Hr1) as [(? & le3 & m3 & ? & _ & Hc2 & Hr2) | [Hne Hc2]];
      [| destruct (exec_call_inv Hc2) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
    destruct (exec_seq_inv Hr2) as [(? & le4 & m4 & ? & _ & Hc3 & Ha4) | [Hne Hc3]];
      [| destruct (exec_call_inv Hc3) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
    destruct (exec_call_var_inv Hc1) as (vf1 & va1 & fd1 & vr1 & Ha1 & Harg1 & Hff1 & Hfc1 & -> & _).
    destruct (exec_call_var_inv Hc2) as (vf2 & va2 & fd2 & vr2 & Ha2 & Harg2 & Hff2 & Hfc2 & -> & _).
    destruct (exec_call_var_inv Hc3) as (vf3 & va3 & fd3 & vr3 & Ha3 & _ & Hff3 & Hfc3 & _ & _).
    destruct (exec_assign_inv Ha4) as (b4 & o4 & bf4 & ? & v4 & Hl4 & _ & _ & Has4 & _ & _ & _).
    pose proof (ose_call_resolve_lp Hr_sig Ha1 Hff1) as ->.
    pose proof (ose_call_resolve Hs_bc Hf_bc Ha2 Hff2) as ->.
    pose proof (ose_call_resolve_lp Hr_wr Ha3 Hff3) as ->.
    assert (Hfi_eval : forall mX v, eval_expr (globalenv lp) empty_env (PTree.set save_file._t'1 vt1 (PTree.set save_file._fileIndex (Vint (Int.repr fi)) (PTree.set save_file._t'1 Vundef (PTree.empty val)))) mX (Etempvar save_file._fileIndex tint) v -> v = Vint (Int.repr fi)).
    { clear; intros mX v Hv; inv Hv; [lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gso, PTree.gss in E by discriminate; inv E; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end]. }
    (* 1. add_save_block_signature(&files[fi][0], 56, 17473) *)
    inv Harg1.
    lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int (Int.repr 0) _) _) _ |- _ =>
      eapply ose_files_cp_expr in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca; cbn [typeof] in Hca; pose proof (ose_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end | apply PTree.gempty | exact Hce | exact Hs_sb | reflexivity | exact (Hfi_eval _) | exact Hfi | lia] end.
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ => inv Hl end.
    lazymatch goal with He : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
    lazymatch goal with Hca : sem_cast (Vptrofs _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (ose_cast_sizeof _ _ 56 _ _ _ Hsf_sz ltac:(lia) (or_introl eq_refl) Hca) as Ev; subst end.
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end.
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
    replace (112 * fi + 56 * 0) with (112 * fi) in Hfc1 by lia.
    pose proof (op_add_save_block_signature_unchanged _ _ _ (112 * fi) 56 _ _ _ _ Hcore ltac:(lia) ltac:(lia) ltac:(lia) (fun f0 c0 Hf0 Hc0 => ltac:(unfold jrb_star3_save_ofs; lia)) Hfc1) as Hu1.
    (* 2. bcopy(&files[fi][0], &files[fi][1], 56) *)
    cbn [set_opttemp] in Harg2.
    inv Harg2; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int (Int.repr 0) _) _) _ |- _ =>
      eapply ose_files_cp_expr in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca; cbn [typeof] in Hca; pose proof (ose_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end | apply PTree.gempty | exact Hce | exact Hs_sb | reflexivity | exact (Hfi_eval _) | exact Hfi | lia] end;
      lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ => inv Hl end;
      lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int (Int.repr 1) _) _) _ |- _ =>
        eapply ose_files_cp_expr in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca; cbn [typeof] in Hca; pose proof (ose_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end | apply PTree.gempty | exact Hce | exact Hs_sb | reflexivity | exact (Hfi_eval _) | exact Hfi | lia] end;
      lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
      lazymatch goal with He : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hca : sem_cast (Vptrofs _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (ose_cast_sizeof _ _ 56 _ _ _ Hsf_sz ltac:(lia) (or_intror eq_refl) Hca) as Ev; subst end;
      lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
    inv Hfc2; lazymatch goal with Hec : external_call _ _ _ _ _ _ _ |- _ =>
      pose proof (ose_bcopy_files_preserves_all4 _ _ _ _ fi 0 fi 1 _ _ _ _ Habi Hfi ltac:(lia) Hfi ltac:(lia) Hec (all4_star3_preserved_by_unchanged _ _ _ Hu1 Hall)) as Hall3 end.
    (* 3. write_eeprom_data + 4. gSaveFileModified = 0 *)
    pose proof (op_write_eeprom_data_unchanged _ _ _ _ _ _ _ _ _ Hcore Habi Hfc3) as Hu3.
    destruct (ose_gvar_store_other _ _ _ _ b_save save_file._gSaveFileModified _ _ _ _ _ _ (PTree.gempty _ _) Hs_sb ltac:(discriminate) Hl4 Has4) as (_ & Hu4 & _).
    eapply all4_star3_preserved_by_unchanged; [eapply Mem.unchanged_on_implies; [exact Hu4 | intros ? ? [-> _]; reflexivity]
      | eapply all4_star3_preserved_by_unchanged; [eapply Mem.unchanged_on_implies; [exact Hu3 | intros ? ? [-> _]; reflexivity] | exact Hall3]]. }
  destruct (exec_call_var_inv Hc_menu) as (vfM & vaM & fdM & vrM & HaM & HargM & HffM & HfcM & _ & _).
  pose proof (ose_call_resolve_lp Hr_menu HaM HffM) as ->; inv HargM.
  exact (all4_star3_preserved_by_unchanged _ _ _ (op_save_main_menu_data_unchanged _ _ _ _ _ _ _ _ Hcore Habi Hs_sb HfcM) Hall1).
Qed.

Theorem op_save_file_erase_preserves_all4 :
  forall lp m b_save bm b_pool fi t m' vres,
    jrb_linked_core lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    0 <= fi < 4 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_erase) [Vint (Int.repr fi)] t m' vres ->
    all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m'.
Proof.
  intros lp m b_save bm b_pool fi t m' vres Hcore Habi Hs_sb Hfi Hfc Hall.
  pose proof (jrb_linked_core_has_save_full_cenv lp Hcore) as Hce.
  pose proof Hce as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsf_sz & _).
  destruct (jrb_core_has_mmod_sym lp Hcore) as (b_mm & Hs_mm).
  destruct (jrb_linked_core_resolves_all_save_fns lp Hcore) as (_ & _ & _ & _ & _ & _ & _ & _ & Hr_th & _ & _ & _ & Hr_ds & _).
  destruct (jrb_core_resolves_save_exts lp Hcore) as ((b_bz & Hs_bz & Hf_bz) & _ & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_erase _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  clear Hfc; cbn [fn_body save_file.f_save_file_erase] in Hex.
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & _ & Hc1 & Hr1) | [Hne Hc1]];
    [| destruct (exec_call_inv Hc1) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_seq_inv Hr1) as [(? & le2 & m2 & ? & _ & Hc2 & Hr2) | [Hne Hc2]];
    [| destruct (exec_call_inv Hc2) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_seq_inv Hr2) as [(? & le3 & m3 & ? & _ & Ha3 & Hc4) | [Hne Ha3]];
    [| destruct (exec_assign_inv Ha3) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_call_var_inv Hc1) as (vf1 & va1 & fd1 & vr1 & Ha1 & Harg1 & Hff1 & Hfc1 & -> & _).
  destruct (exec_call_var_inv Hc2) as (vf2 & va2 & fd2 & vr2 & Ha2 & Harg2 & Hff2 & Hfc2 & -> & _).
  destruct (exec_assign_inv Ha3) as (b3 & o3 & bf3 & ? & v3 & Hl3 & _ & _ & Has3 & _ & -> & _).
  destruct (exec_call_var_inv Hc4) as (vf4 & va4 & fd4 & vr4 & Ha4 & Harg4 & Hff4 & Hfc4 & _ & _).
  pose proof (ose_call_resolve_lp Hr_th Ha1 Hff1) as ->.
  pose proof (ose_call_resolve Hs_bz Hf_bz Ha2 Hff2) as ->.
  pose proof (ose_call_resolve_lp Hr_ds Ha4 Hff4) as ->.
  (* 1. touch_high_score_ages(fi) *)
  inv Harg1; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._fileIndex _) _ |- _ => inv He; [lazymatch goal with E : _ ! save_file._fileIndex = Some _ |- _ => cbn in E; inv E end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  pose proof (op_touch_high_score_ages_unchanged _ _ _ _ _ _ _ _ Hcore Hs_sb Hs_mm Hfi Hfc1) as Hu1.
  assert (Hall1 : all4_jrb_star3_bit0 b_save m1)
    by (eapply all4_star3_preserved_by_unchanged; [eapply Mem.unchanged_on_implies; [exact Hu1 | intros ? ? [-> (f0 & c0 & Hf0 & Hc0 & ->)]; left; split; [reflexivity | unfold jrb_star3_save_ofs; lia]] | exact Hall]).
  (* 2. bzero(&files[fi][0], 56) *)
  cbn [set_opttemp] in Harg2, Hl3, Harg4.
  assert (Hfi_e : forall mX v, eval_expr (globalenv lp) empty_env (PTree.set save_file._fileIndex (Vint (Int.repr fi)) (PTree.empty val)) mX (Etempvar save_file._fileIndex tint) v -> v = Vint (Int.repr fi))
    by (clear; intros mX v Hv; inv Hv; [lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gss in E; inv E; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end]).
  inv Harg2; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int (Int.repr 0) _) _) _ |- _ =>
    eapply ose_files_cp_expr in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca; cbn [typeof] in Hca; pose proof (ose_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end | apply PTree.gempty | exact Hce | exact Hs_sb | reflexivity | exact (Hfi_e _) | exact Hfi | lia] end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast (Vptrofs _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (ose_cast_sizeof _ _ 56 _ _ _ Hsf_sz ltac:(lia) (or_intror eq_refl) Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  inv Hfc2; lazymatch goal with Hec : external_call _ _ _ _ _ _ _ |- _ => replace (112 * fi + 56 * 0) with (112 * fi) in Hec by lia;
    pose proof (ose_bzero_files_preserves_all4 _ _ _ _ _ _ _ _ _ Habi Hfi Hec Hall1) as Hall2 end.
  (* 3. gSaveFileModified = 1 *)
  destruct (ose_gvar_store_other _ _ _ _ b_save save_file._gSaveFileModified _ _ _ _ _ _ (PTree.gempty _ _) Hs_sb ltac:(discriminate) Hl3 Has3) as (_ & Hu3 & _).
  assert (Hall3 : all4_jrb_star3_bit0 b_save m3) by (eapply all4_star3_preserved_by_unchanged; [eapply Mem.unchanged_on_implies; [exact Hu3 | intros ? ? [-> _]; reflexivity] | exact Hall2]).
  (* 4. save_file_do_save(fi) *)
  inv Harg4; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._fileIndex _) _ |- _ => pose proof (Hfi_e _ _ He) as Efi; subst end;
    lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  exact (op_save_file_do_save_preserves_all4 _ _ _ _ _ _ _ _ _ Hcore Habi Hs_sb Hfi Hfc4 Hall3).
Qed.

Local Lemma ose_free_list_unchanged :
  forall l m m' b_save,
    (forall b lo hi, In (b, lo, hi) l -> b <> b_save) ->
    Mem.free_list m l = Some m' ->
    Mem.unchanged_on (fun b _ => b = b_save) m m'.
Proof.
  induction l as [| [[b lo] hi] r IH]; intros m m' b_save Hn Hfr; cbn in Hfr;
    [inv Hfr; apply Mem.unchanged_on_refl |].
  destruct (Mem.free m b lo hi) as [m1 |] eqn:Ef; [| discriminate].
  eapply Mem.unchanged_on_trans;
    [eapply Mem.free_unchanged_on; [exact Ef | intros ? _ Hb; exact (Hn b lo hi (or_introl eq_refl) Hb)]
    | exact (IH _ _ _ (fun b0 l0 h0 Hi => Hn b0 l0 h0 (or_intror Hi)) Hfr)].
Qed.

Theorem op_save_file_copy_preserves_all4 :
  forall lp m b_save bm b_pool src dst t m' vres,
    jrb_linked_core lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    0 <= src < 4 -> 0 <= dst < 4 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_copy) [Vint (Int.repr src); Vint (Int.repr dst)] t m' vres ->
    all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m'.
Proof.
  intros lp m b_save bm b_pool src dst t m' vres Hcore Habi Hs_sb Hsrc Hdst Hfc Hall.
  pose proof (jrb_linked_core_has_save_full_cenv lp Hcore) as Hce.
  pose proof Hce as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsf_sz & _).
  destruct (jrb_core_has_mmod_sym lp Hcore) as (b_mm & Hs_mm).
  destruct (jrb_linked_core_resolves_all_save_fns lp Hcore) as (_ & _ & _ & _ & _ & _ & _ & _ & Hr_th & _ & _ & _ & Hr_ds & _).
  destruct (jrb_core_resolves_save_exts lp Hcore) as (_ & (b_bc & Hs_bc & Hf_bc) & _).
  assert (Hvb : Mem.valid_block m b_save).
  { destruct (Hall 0 0 ltac:(lia) ltac:(lia)) as (sb & Hld & _).
    eapply Mem.valid_access_valid_block; eapply Mem.valid_access_implies; [exact (Mem.load_valid_access _ _ _ _ _ Hld) | constructor]. }
  inv Hfc; lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  lazymatch goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => inv Hal; lazymatch goal with Hal2 : alloc_variables _ _ _ nil _ _ |- _ => inv Hal2 end end.
  lazymatch goal with Hbp : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in Hbp; inv Hbp end.
  lazymatch goal with Halloc : Mem.alloc m 0 _ = (m1, ?bf) |- _ =>
    assert (Hne_fl : bf <> b_save) by (intro Heq; subst bf; exact (Mem.fresh_block_alloc _ _ _ _ _ Halloc Hvb));
    pose proof (Mem.alloc_unchanged_on (fun b _ => b = b_save) _ _ _ _ _ Halloc) as Hu_al end.
  assert (Hall_a : all4_jrb_star3_bit0 b_save m1)
    by (eapply all4_star3_preserved_by_unchanged; [eapply Mem.unchanged_on_implies; [exact Hu_al | intros ? ? [-> _]; reflexivity] | exact Hall]).
  lazymatch goal with Hfr : Mem.free_list m2 _ = Some m' |- _ =>
    assert (Hu_fr : Mem.unchanged_on (fun b _ => b = b_save) m2 m');
    [ eapply ose_free_list_unchanged; [| exact Hfr];
      intros b0 l0 h0 Hin; unfold blocks_of_env in Hin; apply in_map_iff in Hin as ([id0 [b2 ty0]] & E & Hel);
      unfold block_of_binding in E; inv E; apply PTree.elements_complete in Hel;
      destruct (Pos.eq_dec id0 save_file._filler) as [-> | Hne];
      [rewrite PTree.gss in Hel; inv Hel; exact Hne_fl | rewrite PTree.gso in Hel by exact Hne; unfold empty_env in Hel; rewrite PTree.gempty in Hel; discriminate]
    | apply (all4_star3_preserved_by_unchanged _ _ _ ltac:(eapply Mem.unchanged_on_implies; [exact Hu_fr | intros ? ? [-> _]; reflexivity]));
      clear Hu_fr Hfr Hu_al Hvb ] end.
  lazymatch goal with Hex : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => cbn [fn_body save_file.f_save_file_copy] in Hex end.
  (* Note: e = PTree.set _filler (b1, tarray tuchar 4) empty_env; none of the globals used here equals _filler! *)
  assert (He_ne : forall id, id <> save_file._filler -> (PTree.set save_file._filler (b1, tarray tuchar 4) empty_env) ! id = None)
    by (intros id Hne; rewrite PTree.gso by exact Hne; apply PTree.gempty).
  lazymatch goal with Hex : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    destruct (exec_seq_inv Hex) as [(? & leA & mA & ? & _ & Hc1 & Hr1) | [Hne Hc1]];
    [| destruct (exec_call_inv Hc1) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))] end.
  destruct (exec_seq_inv Hr1) as [(? & leB & mB & ? & _ & Hc2 & Hr2) | [Hne Hc2]];
    [| destruct (exec_call_inv Hc2) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_seq_inv Hr2) as [(? & leC & mC & ? & _ & Ha3 & Hc4) | [Hne Ha3]];
    [| destruct (exec_assign_inv Ha3) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_call_var_inv Hc1) as (vf1 & va1 & fd1 & vr1 & Ha1 & Harg1 & Hff1 & Hfc1 & -> & _).
  destruct (exec_call_var_inv Hc2) as (vf2 & va2 & fd2 & vr2 & Ha2 & Harg2 & Hff2 & Hfc2 & -> & _).
  destruct (exec_assign_inv Ha3) as (b3 & o3 & bf3 & ? & v3 & Hl3 & _ & _ & Has3 & _ & -> & _).
  destruct (exec_call_var_inv Hc4) as (vf4 & va4 & fd4 & vr4 & Ha4 & Harg4 & Hff4 & Hfc4 & _ & _).
  assert (Hres_e : forall eX leX mX id ta tr cc bX fdX vfX fdX',
    eX ! id = None -> Genv.find_symbol (globalenv lp) id = Some bX -> Genv.find_funct_ptr (globalenv lp) bX = Some fdX ->
    eval_expr (globalenv lp) eX leX mX (Evar id (Tfunction ta tr cc)) vfX -> Genv.find_funct (globalenv lp) vfX = Some fdX' -> fdX' = fdX).
  { clear; intros eX leX mX id ta tr cc bX fdX vfX fdX' Hn Hs Hf Hv Hff;
    inv Hv; [lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [congruence | rewrite Hs in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end] end];
    lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate end;
    cbn [Genv.find_funct] in Hff; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [congruence | contradiction]. }
  destruct Hr_th as (b_th & Hs_th & Hf_th); destruct Hr_ds as (b_ds & Hs_ds & Hf_ds).
  pose proof (Hres_e _ _ _ _ _ _ _ _ _ _ _ (He_ne save_file._touch_high_score_ages ltac:(discriminate)) Hs_th Hf_th Ha1 Hff1) as ->.
  pose proof (Hres_e _ _ _ _ _ _ _ _ _ _ _ (He_ne save_file._bcopy ltac:(discriminate)) Hs_bc Hf_bc Ha2 Hff2) as ->.
  pose proof (Hres_e _ _ _ _ _ _ _ _ _ _ _ (He_ne save_file._save_file_do_save ltac:(discriminate)) Hs_ds Hf_ds Ha4 Hff4) as ->.
  (* 1. touch_high_score_ages(dst) *)
  inv Harg1; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._destFileIndex _) _ |- _ => inv He; [lazymatch goal with E : _ ! save_file._destFileIndex = Some _ |- _ => cbn in E; inv E end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  pose proof (op_touch_high_score_ages_unchanged _ _ _ _ _ _ _ _ Hcore Hs_sb Hs_mm Hdst Hfc1) as Hu1.
  assert (Hall1 : all4_jrb_star3_bit0 b_save mA)
    by (eapply all4_star3_preserved_by_unchanged; [eapply Mem.unchanged_on_implies; [exact Hu1 | intros ? ? [-> (f0 & c0 & Hf0 & Hc0 & ->)]; left; split; [reflexivity | unfold jrb_star3_save_ofs; lia]] | exact Hall_a]).
  (* 2. bcopy(&files[src][0], &files[dst][0], 56) *)
  cbn [set_opttemp] in Harg2, Hl3, Harg4.
  assert (Hsrc_e : forall mX v, eval_expr (globalenv lp) (PTree.set save_file._filler (b1, tarray tuchar 4) empty_env) (PTree.set save_file._destFileIndex (Vint (Int.repr dst)) (PTree.set save_file._srcFileIndex (Vint (Int.repr src)) (PTree.empty val))) mX (Etempvar save_file._srcFileIndex tint) v -> v = Vint (Int.repr src))
    by (clear; intros mX v Hv; inv Hv; [lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gso, PTree.gss in E by discriminate; inv E; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end]).
  assert (Hdst_e : forall mX v, eval_expr (globalenv lp) (PTree.set save_file._filler (b1, tarray tuchar 4) empty_env) (PTree.set save_file._destFileIndex (Vint (Int.repr dst)) (PTree.set save_file._srcFileIndex (Vint (Int.repr src)) (PTree.empty val))) mX (Etempvar save_file._destFileIndex tint) v -> v = Vint (Int.repr dst))
    by (clear; intros mX v Hv; inv Hv; [lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gss in E; inv E; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end]).
  inv Harg2; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int (Int.repr 0) _) _) _ |- _ =>
    eapply ose_files_cp_expr in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca; cbn [typeof] in Hca; pose proof (ose_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end | exact (He_ne save_file._gSaveBuffer ltac:(discriminate)) | exact Hce | exact Hs_sb | reflexivity | exact (Hsrc_e _) | exact Hsrc | lia] end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int (Int.repr 0) _) _) _ |- _ =>
      eapply ose_files_cp_expr in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca; cbn [typeof] in Hca; pose proof (ose_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end | exact (He_ne save_file._gSaveBuffer ltac:(discriminate)) | exact Hce | exact Hs_sb | reflexivity | exact (Hdst_e _) | exact Hdst | lia] end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast (Vptrofs _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (ose_cast_sizeof _ _ 56 _ _ _ Hsf_sz ltac:(lia) (or_intror eq_refl) Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  inv Hfc2; lazymatch goal with Hec : external_call _ _ _ _ _ _ _ |- _ =>
    pose proof (ose_bcopy_files_preserves_all4 _ _ _ _ src 0 dst 0 _ _ _ _ Habi Hsrc ltac:(lia) Hdst ltac:(lia) Hec Hall1) as Hall2 end.
  (* 3. gSaveFileModified = 1 *)
  destruct (ose_gvar_store_other _ _ _ _ b_save save_file._gSaveFileModified _ _ _ _ _ _ (He_ne save_file._gSaveFileModified ltac:(discriminate)) Hs_sb ltac:(discriminate) Hl3 Has3) as (_ & Hu3 & _).
  assert (Hall3 : all4_jrb_star3_bit0 b_save mC) by (eapply all4_star3_preserved_by_unchanged; [eapply Mem.unchanged_on_implies; [exact Hu3 | intros ? ? [-> _]; reflexivity] | exact Hall2]).
  (* 4. save_file_do_save(dst) *)
  inv Harg4; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._destFileIndex _) _ |- _ => pose proof (Hdst_e _ _ He) as Edst; subst end;
    lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  exact (op_save_file_do_save_preserves_all4 _ _ _ _ _ _ _ _ _ Hcore Habi Hs_sb Hdst Hfc4 Hall3).
Qed.

(* ======================================================================= *)
(* 7. `save_file_collect_star_or_key` (non-JRB, JRB A2 Star 1 & 100-Coin)  *)
(* ======================================================================= *)


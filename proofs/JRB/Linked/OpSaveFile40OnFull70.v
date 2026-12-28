(* ======================================================================= *)
(* OpSaveFile40OnFull70.v -- 70-TU Operational Proof of `save_file_erase`  *)
(* and `save_file_copy` (discharging `Remaining_2` in `JRBTopAssembly.v`). *)
(* Zero Admitted, zero custom Axiom/Parameter.                             *)
(* ======================================================================= *)
From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight
  ClightBigstep.
From SM64.Generated Require save_file.
From SM64.Proofs.Linked Require Import
  JRBLinkFull JRBTopSpec OpSaveHwAbi OpEepromHardwareTrace
  OpOutsideSaveCore OpSaveFileRestA OpSaveFileComplete40
  OpSaveFileMenu70 OpSaveFileMenu70B OpSaveFileMenu70C OpSaveFileMenu70D.
Local Open Scope Z_scope.
Local Ltac sf_nl := lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H; try (lazymatch goal with E : typeof _ = Tunion _ _ |- _ => cbn [typeof] in E; discriminate E end) end.
Local Ltac sf_dr := lazymatch goal with H : deref_loc _ _ _ _ _ _ |- _ => inv H; cbn [typeof access_mode] in *; try discriminate; try (lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.

Local Lemma sf70_eval_sizeof_sf :
  forall ge le m v, cenv_has_save_full ge ->
    eval_expr ge empty_env le m (Esizeof (Tstruct save_file._SaveFile noattr) tuint) v ->
    v = Vint (Int.repr 56).
Proof.
  intros ge le m v (_ & sf & _ & _ & _ & Hsf & _ & _ & _ & _ & _ & _ & Hsz & _) He.
  inv He; [cbn [sizeof] in *; rewrite Hsf in Hsz |- *; cbn in *; rewrite Hsz; reflexivity | sf_nl].
Qed.

Local Lemma sf70_eval_sizeof_mm :
  forall ge le m v, cenv_has_save_full ge ->
    eval_expr ge empty_env le m (Esizeof (Tstruct save_file._MainMenuSaveData noattr) tuint) v ->
    v = Vint (Int.repr 32).
Proof.
  intros ge le m v (_ & _ & mm & _ & _ & _ & Hmm & _ & _ & _ & _ & _ & _ & Hsz & _) He.
  inv He; [cbn [sizeof] in *; rewrite Hmm in Hsz |- *; cbn in *; rewrite Hsz; reflexivity | sf_nl].
Qed.

Local Lemma sf70_eval_sizeof_sf2 :
  forall ge le m v, cenv_has_save_full ge ->
    eval_expr ge empty_env le m (Esizeof (tarray (Tstruct save_file._SaveFile noattr) 2) tuint) v ->
    v = Vint (Int.repr 112).
Proof.
  intros ge le m v (_ & sf & _ & _ & _ & Hsf & _ & _ & _ & _ & _ & _ & Hsz & _) He.
  inv He; [clear - Hsf Hsz; cbn [sizeof tarray] in Hsz |- *; rewrite Hsf in Hsz |- *; cbn in Hsz |- *; rewrite Hsz; unfold Vptrofs; rewrite obj_ptr64_false; reflexivity | sf_nl].
Qed.

Local Lemma sf70_eval_sizeof_mm2 :
  forall ge le m v, cenv_has_save_full ge ->
    eval_expr ge empty_env le m (Esizeof (tarray (Tstruct save_file._MainMenuSaveData noattr) 2) tuint) v ->
    v = Vint (Int.repr 64).
Proof.
  intros ge le m v (_ & _ & mm & _ & _ & _ & Hmm & _ & _ & _ & _ & _ & _ & Hsz & _) He.
  inv He; [clear - Hmm Hsz; cbn [sizeof tarray] in Hsz |- *; rewrite Hmm in Hsz |- *; cbn in Hsz |- *; rewrite Hsz; unfold Vptrofs; rewrite obj_ptr64_false; reflexivity | sf_nl].
Qed.

Local Lemma sf70_eval_menu_base :
  forall ge le m b_save v, cenv_has_save_full ge -> Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    eval_expr ge empty_env le m
      (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr)) save_file._menuData
        (tarray (Tstruct save_file._MainMenuSaveData noattr) 2)) v ->
    v = Vptr b_save (Ptrofs.repr 448).
Proof.
  intros ge le m b_save v (sb & _ & _ & _ & Hsb & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfm & _) Hsv He.
  inv He; sf_dr; sf_nl.
  lazymatch goal with Hv : eval_expr _ _ _ _ (Evar save_file._gSaveBuffer _) _ |- _ => inv Hv; sf_dr; sf_nl end.
  all: try (unfold empty_env in *; rewrite PTree.gempty in *; discriminate).
  all: repeat match goal with H : Tstruct _ _ = Tstruct _ _ |- _ => inv H end.
  all: repeat match goal with H : Genv.find_symbol _ _ = Some _ |- _ => first [ constr_eq H Hsv; fail | rewrite Hsv in H; inv H ] end.
  all: repeat match goal with H : (genv_cenv _) ! _ = Some _ |- _ => first [ constr_eq H Hsb; fail | rewrite Hsb in H; inv H ] end.
  all: repeat match goal with H : field_offset _ _ _ = _ |- _ => first [ constr_eq H Hfm; fail | rewrite Hfm in H; inv H ] end.
  reflexivity.
Qed.

Local Lemma sf70_eval_files_base :
  forall ge le m b_save fi v, cenv_has_save_full ge -> Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    le ! save_file._fileIndex = Some (Vint (Int.repr fi)) -> 0 <= fi < 4 ->
    eval_expr ge empty_env le m
      (Ederef (Ebinop Oadd
        (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr)) save_file._files
          (tarray (tarray (Tstruct save_file._SaveFile noattr) 2) 4))
        (Etempvar save_file._fileIndex tint) (tptr (tarray (Tstruct save_file._SaveFile noattr) 2)))
        (tarray (Tstruct save_file._SaveFile noattr) 2)) v ->
    v = Vptr b_save (Ptrofs.repr (112 * fi)).
Proof.
  intros ge le m b_save fi v (sb & sf & _ & _ & Hsb & Hsf & _ & _ & _ & _ & _ & _ & Hsf_sz & _ & _ & Hff & _) Hsv Hfi Hf He.
  inv He; sf_dr; sf_nl.
  lazymatch goal with Ha : eval_expr _ _ _ _ (Ebinop Oadd (Efield _ _ _) _ _) _ |- _ => inv Ha; [| sf_nl] end.
  lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar save_file._fileIndex _) _ |- _ => inv Ht; [match goal with E : _ ! save_file._fileIndex = Some _ |- _ => rewrite Hfi in E; inv E end | sf_nl] end.
  lazymatch goal with Hf0 : eval_expr _ _ _ _ (Efield _ save_file._files _) _ |- _ => inv Hf0; sf_dr; sf_nl end.
  lazymatch goal with Hv : eval_expr _ _ _ _ (Evar save_file._gSaveBuffer _) _ |- _ => inv Hv; sf_dr; sf_nl end.
  all: try (unfold empty_env in *; rewrite PTree.gempty in *; discriminate).
  all: repeat match goal with H : Tstruct _ _ = Tstruct _ _ |- _ => inv H end.
  all: repeat match goal with H : Genv.find_symbol _ _ = Some _ |- _ => first [ constr_eq H Hsv; fail | rewrite Hsv in H; inv H ] end.
  all: repeat match goal with H : (genv_cenv _) ! _ = Some _ |- _ => first [ constr_eq H Hsb; fail | constr_eq H Hsf; fail | (rewrite Hsb in H || rewrite Hsf in H); inv H ] end.
  all: repeat match goal with H : field_offset _ _ _ = _ |- _ => first [ constr_eq H Hff; fail | rewrite Hff in H; inv H ] end.
  all: repeat match goal with H : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int sizeof] in H; rewrite ?obj_ptr64_false, ?Hsf, ?Hsf_sz in H; cbn in H; inv H end.
  all: cbn [sizeof] in Hsf_sz; rewrite ?Hsf, ?Hsf_sz.
  all: f_equal; unfold Ptrofs.of_ints, Ptrofs.mul; rewrite !Int.signed_repr by (pose proof ose_int_bounds as (? & ? & ?); lia);
    rewrite ?Ptrofs.add_zero_l, ?Ptrofs.add_zero; repeat (rewrite Ptrofs.unsigned_repr by (rewrite obj_ptrofs_max_unsigned; lia));
    rewrite ?ose_ptrofs_add_repr; repeat f_equal; lia.
Qed.

Lemma op_full70_save_main_menu_data :
  forall lp b_save b_sfm b_mmm bm b_pool m0 m m' t vres eep eep',
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    b_sfm <> b_save -> b_mmm <> b_save ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gMainMenuDataModified = Some b_mmm ->
    spec_eeprom_trace eep t eep' ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_main_menu_data) [] t m' vres ->
    sf70_inv b_save b_sfm b_mmm m0 m eep -> sf70_inv b_save b_sfm b_mmm m0 m' eep'.
Proof.
  intros lp b_save b_sfm b_mmm bm b_pool m0 m m' t vres eep eep' H70 Habi Hsfm Hmmm Hsv Hsm Htr Hfc Hinv.
  pose proof (jrb_full70_has_save_cenv lp H70) as Hce.
  pose proof (jrb_full70_resolves_save_fn lp save_file._add_save_block_signature save_file.f_add_save_block_signature H70 ltac:(vm_compute; reflexivity)) as Hr_sig.
  pose proof (jrb_full70_resolves_save_fn lp save_file._write_eeprom_data save_file.f_write_eeprom_data H70 ltac:(vm_compute; reflexivity)) as Hr_wr.
  destruct (jrb_full70_resolves_save_ext3 lp H70) as (_ & (bc & Hsc & Hfc_p) & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_main_menu_data _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  cbn [fn_body save_file.f_save_main_menu_data] in Hex.
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & -> & Hs1 & Hif) | [Hne Hs1]];
    [| destruct (exec_set_inv Hs1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_set_inv Hs1) as (? & _ & -> & -> & -> & _).
  destruct (exec_if_inv Hif) as (? & bb & _ & _ & Hbr).
  destruct bb; [| destruct (exec_skip_inv Hbr) as (-> & -> & -> & _); rewrite ?E0_left, ?E0_right in Htr; inv Htr; exact Hinv].
  destruct (exec_seq_inv Hbr) as [(? & le2 & m2 & ? & -> & Hcsig & Hr1) | [Hne Hcsig]];
    [| destruct (exec_call_inv Hcsig) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_call_var_inv Hcsig) as (vf1 & va1 & fd1 & vr1 & Ha1 & Hargs1 & Hff1 & Hfc1 & _ & _).
  pose proof (ose_call_resolve_lp Hr_sig Ha1 Hff1) as ->.
  inversion Hargs1 as [| ? ? ? ? ? ? ? E1 C1 A2]; inversion A2 as [| ? ? ? ? ? ? ? E2 C2 A3]; inversion A3 as [| ? ? ? ? ? ? ? E3 C3 A4]; inv A4.
  pose proof (sf70_eval_menu_ptr _ _ _ _ 0 _ Hce Hsv ltac:(lia) E1) as ->.
  pose proof (sf70_eval_sizeof_mm _ _ _ _ Hce E2) as ->; inv E3; [| sf_nl].
  cbn [typeof sem_cast classify_cast] in C1, C2, C3; rewrite ?obj_ptr64_false in C1, C2, C3; inv C1; inv C2; inv C3.
  destruct (op_full70_add_save_block_signature _ _ _ _ _ _ _ 448 32 _ _ _ _ H70 Hsfm Hmmm ltac:(lia) ltac:(lia) ltac:(lia)
              (fun f0 c0 Hf0 Hc0 => ltac:(lia)) Hfc1 Hinv) as [-> Hi1].
  destruct (exec_seq_inv Hr1) as [(? & le3 & m3 & ? & -> & Hcbc & Hr2) | [Hne Hcbc]];
    [| destruct (exec_call_inv Hcbc) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_call_var_inv Hcbc) as (vf2 & va2 & fd2 & vr2 & Ha2 & Hargs2 & Hff2 & Hfc2 & -> & _).
  pose proof (ose_call_resolve_lp (ex_intro _ bc (conj Hsc Hfc_p)) Ha2 Hff2) as ->.
  inversion Hargs2 as [| ? ? ? ? ? ? ? F1 D1 B2]; inversion B2 as [| ? ? ? ? ? ? ? F2 D2 B3]; inversion B3 as [| ? ? ? ? ? ? ? F3 D3 B4]; inv B4.
  pose proof (sf70_eval_menu_ptr _ _ _ _ 0 _ Hce Hsv ltac:(lia) F1) as ->.
  pose proof (sf70_eval_menu_ptr _ _ _ _ 1 _ Hce Hsv ltac:(lia) F2) as ->.
  pose proof (sf70_eval_sizeof_mm _ _ _ _ Hce F3) as ->.
  cbn [typeof sem_cast classify_cast] in D1, D2, D3; rewrite ?obj_ptr64_false in D1, D2, D3; inv D1; inv D2; inv D3.
  inv Hfc2; lazymatch goal with He : external_call _ _ _ _ _ _ _ |- _ =>
    destruct (sf70_bcopy_step _ _ _ _ _ _ _ _ _ _ _ _ 448 480 32 Habi ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                (fun f0 c0 Hf0 Hc0 Hin => ltac:(lia)) He Hi1) as [-> Hi2] end.
  destruct (exec_seq_inv Hr2) as [(? & le4 & m4 & ? & -> & Hcwr & Has) | [Hne Hcwr]];
    [| destruct (exec_call_inv Hcwr) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_call_var_inv Hcwr) as (vf3 & va3 & fd3 & vr3 & Ha3 & Hargs3 & Hff3 & Hfc3 & _ & _).
  pose proof (ose_call_resolve_lp Hr_wr Ha3 Hff3) as ->.
  inversion Hargs3 as [| ? ? ? ? ? ? ? G1 K1 W2]; inversion W2 as [| ? ? ? ? ? ? ? G2 K2 W3]; inv W3.
  pose proof (sf70_eval_menu_base _ _ _ _ _ Hce Hsv G1) as ->.
  pose proof (sf70_eval_sizeof_mm2 _ _ _ _ Hce G2) as ->.
  cbn [typeof tuint tint sem_cast classify_cast] in K1, K2; rewrite ?obj_ptr64_false in K1, K2; cbn [sem_cast classify_cast] in K1, K2; inv K1; inv K2.
  destruct (exec_assign_inv Has) as (bg & og & bfg & v0 & vg & Hlg & Heg & Hsc_g & Hag & -> & _ & _).
  rewrite ?E0_left, ?E0_right in Htr.
  eapply op_full70_write_eeprom_data in Hfc3 as [_ Hi3];
    [| exact H70 | exact Habi | exact Hsv | lia | reflexivity | lia | lia | exact Htr | exact Hi2].
  assert (Hnv : match vg with Vptr _ _ => False | _ => True end) by (inv Heg; [cbn [typeof sem_cast classify_cast] in Hsc_g; inv Hsc_g; exact Logic.I | sf_nl]).
  exact (sf70_assign_gvar_schar _ _ _ _ _ _ _ _ _ _ _ Hsfm Hmmm (or_intror eq_refl) Hsm Hnv _ _ _ _ Hlg Hag Hi3).
Qed.

Lemma op_full70_save_file_do_save :
  forall lp b_save b_sfm b_mmm bm b_pool m0 m m' fi t vres eep eep',
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    b_sfm <> b_save -> b_mmm <> b_save ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gSaveFileModified = Some b_sfm ->
    Genv.find_symbol (globalenv lp) save_file._gMainMenuDataModified = Some b_mmm -> 0 <= fi < 4 ->
    spec_eeprom_trace eep t eep' ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_do_save) [Vint (Int.repr fi)] t m' vres ->
    sf70_inv b_save b_sfm b_mmm m0 m eep -> sf70_inv b_save b_sfm b_mmm m0 m' eep'.
Proof.
  intros lp b_save b_sfm b_mmm bm b_pool m0 m m' fi t vres eep eep' H70 Habi Hsfm Hmmm Hsv Hsf Hsm Hfi Htr Hfc Hinv.
  pose proof (jrb_full70_has_save_cenv lp H70) as Hce.
  pose proof (jrb_full70_resolves_save_fn lp save_file._add_save_block_signature save_file.f_add_save_block_signature H70 ltac:(vm_compute; reflexivity)) as Hr_sig.
  pose proof (jrb_full70_resolves_save_fn lp save_file._write_eeprom_data save_file.f_write_eeprom_data H70 ltac:(vm_compute; reflexivity)) as Hr_wr.
  pose proof (jrb_full70_resolves_save_fn lp save_file._save_main_menu_data save_file.f_save_main_menu_data H70 ltac:(vm_compute; reflexivity)) as Hr_mm.
  destruct (jrb_full70_resolves_save_ext3 lp H70) as (_ & (bc & Hsc & Hfc_p) & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_do_save _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  cbn [fn_body save_file.f_save_file_do_save] in Hex.
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & -> & Hmod & Hcm) | [Hne Hmod]];
    [| destruct (exec_seq_inv Hmod) as [(? & ? & ? & ? & _ & _ & Hif) | [_ Hs1]];
       [| destruct (exec_set_inv Hs1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))]].
  2: { destruct (exec_if_inv Hif) as (? & bb & _ & _ & Hbr); destruct bb; [| destruct (exec_skip_inv Hbr) as (_ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
       destruct (exec_seq_inv Hbr) as [(? & ? & ? & ? & _ & _ & Hr) | [_ Hc]]; [| destruct (exec_call_inv Hc) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
       destruct (exec_seq_inv Hr) as [(? & ? & ? & ? & _ & _ & Hr2) | [_ Hc]]; [| destruct (exec_call_inv Hc) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
       destruct (exec_seq_inv Hr2) as [(? & ? & ? & ? & _ & _ & Has) | [_ Hc]]; [destruct (exec_assign_inv Has) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho)) | destruct (exec_call_inv Hc) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))]. }
  destruct (spec_eep_trace_app_inv _ _ _ _ Htr) as (ep_mid & Ht_mod & Ht_mm).
  assert (Hstep_mod : sf70_inv b_save b_sfm b_mmm m0 m1 ep_mid).
  { destruct (exec_seq_inv Hmod) as [(? & lea & ma & ? & -> & Hs1 & Hif) | [Hne Hs1]];
      [| destruct (exec_set_inv Hs1) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
    destruct (exec_set_inv Hs1) as (vt1 & _ & -> & -> & -> & _).
    destruct (exec_if_inv Hif) as (? & bb & _ & _ & Hbr).
    destruct bb; [| destruct (exec_skip_inv Hbr) as (-> & -> & -> & _); rewrite ?E0_left, ?E0_right in Ht_mod; inv Ht_mod; exact Hinv].
    assert (Hfl0 : (PTree.set save_file._t'1 vt1 (PTree.set save_file._fileIndex (Vint (Int.repr fi)) (create_undef_temps (fn_temps save_file.f_save_file_do_save)))) ! save_file._fileIndex = Some (Vint (Int.repr fi)))
      by (rewrite PTree.gso by discriminate; apply PTree.gss).
    destruct (exec_seq_inv Hbr) as [(? & le2 & m2 & ? & -> & Hcsig & Hr1) | [Hne Hcsig]];
      [| destruct (exec_call_inv Hcsig) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
    destruct (exec_call_var_inv Hcsig) as (vf1 & va1 & fd1 & vr1 & Ha1 & Hargs1 & Hff1 & Hfc1 & -> & _).
    pose proof (ose_call_resolve_lp Hr_sig Ha1 Hff1) as ->.
    inversion Hargs1 as [| ? ? ? ? ? ? ? E1 C1 A2]; inversion A2 as [| ? ? ? ? ? ? ? E2 C2 A3]; inversion A3 as [| ? ? ? ? ? ? ? E3 C3 A4]; inv A4.
    pose proof (sf70_eval_files_ptr _ _ _ _ fi 0 _ Hce Hsv Hfl0 Hfi ltac:(lia) E1) as ->.
    pose proof (sf70_eval_sizeof_sf _ _ _ _ Hce E2) as ->; inv E3; [| sf_nl].
    cbn [typeof sem_cast classify_cast] in C1, C2, C3; rewrite ?obj_ptr64_false in C1, C2, C3; inv C1; inv C2; inv C3.
    destruct (op_full70_add_save_block_signature _ _ _ _ _ _ _ (112 * fi + 56 * 0) 56 _ _ _ _ H70 Hsfm Hmmm ltac:(lia) ltac:(lia) ltac:(lia)
                (fun f0 c0 Hf0 Hc0 => ltac:(lia)) Hfc1 Hinv) as [-> Hi1].
    destruct (exec_seq_inv Hr1) as [(? & le3 & m3 & ? & -> & Hcbc & Hr2) | [Hne Hcbc]];
      [| destruct (exec_call_inv Hcbc) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
    destruct (exec_call_var_inv Hcbc) as (vf2 & va2 & fd2 & vr2 & Ha2 & Hargs2 & Hff2 & Hfc2 & -> & _).
    pose proof (ose_call_resolve_lp (ex_intro _ bc (conj Hsc Hfc_p)) Ha2 Hff2) as ->.
    inversion Hargs2 as [| ? ? ? ? ? ? ? F1 D1 B2]; inversion B2 as [| ? ? ? ? ? ? ? F2 D2 B3]; inversion B3 as [| ? ? ? ? ? ? ? F3 D3 B4]; inv B4.
    pose proof (sf70_eval_files_ptr _ _ _ _ fi 0 _ Hce Hsv Hfl0 Hfi ltac:(lia) F1) as ->.
    pose proof (sf70_eval_files_ptr _ _ _ _ fi 1 _ Hce Hsv Hfl0 Hfi ltac:(lia) F2) as ->.
    pose proof (sf70_eval_sizeof_sf _ _ _ _ Hce F3) as ->.
    cbn [typeof tuint sem_cast classify_cast] in D1, D2, D3; rewrite ?obj_ptr64_false in D1, D2, D3; unfold sem_cast, classify_cast in D3; cbn in D3; rewrite ?obj_ptr64_false in D3; cbn in D3; inv D1; inv D2; inv D3.
    inv Hfc2; lazymatch goal with He : external_call _ _ [Vptr _ (Ptrofs.repr ?a); Vptr _ (Ptrofs.repr ?b); _] _ _ _ _ |- _ =>
      replace a with (112 * fi) in He by (assert (fi = 0 \/ fi = 1 \/ fi = 2 \/ fi = 3) by lia; intuition subst; reflexivity);
      replace b with (112 * fi + 56) in He by (assert (fi = 0 \/ fi = 1 \/ fi = 2 \/ fi = 3) by lia; intuition subst; reflexivity);
      destruct (sf70_bcopy_step _ _ _ _ _ _ _ _ _ _ _ _ (112 * fi) (112 * fi + 56) 56 Habi ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  (fun f0 c0 Hf0 Hc0 Hin => ltac:(exists fi, 0; repeat split; lia)) He Hi1) as [-> Hi2] end.
    destruct (exec_seq_inv Hr2) as [(? & le4 & m4 & ? & -> & Hcwr & Has) | [Hne Hcwr]];
      [| destruct (exec_call_inv Hcwr) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
    destruct (exec_call_var_inv Hcwr) as (vf3 & va3 & fd3 & vr3 & Ha3 & Hargs3 & Hff3 & Hfc3 & _ & _).
    pose proof (ose_call_resolve_lp Hr_wr Ha3 Hff3) as ->.
    inversion Hargs3 as [| ? ? ? ? ? ? ? G1 K1 W2]; inversion W2 as [| ? ? ? ? ? ? ? G2 K2 W3]; inv W3.
    pose proof (sf70_eval_files_base _ _ _ _ fi _ Hce Hsv Hfl0 Hfi G1) as ->.
    pose proof (sf70_eval_sizeof_sf2 _ _ _ _ Hce G2) as ->.
    cbn [typeof tuint tint sem_cast classify_cast] in K1, K2; rewrite ?obj_ptr64_false in K1, K2; cbn [sem_cast classify_cast] in K1, K2; inv K1; inv K2.
    destruct (exec_assign_inv Has) as (bg & og & bfg & v0 & vg & Hlg & Heg & Hsc_g & Hag & -> & _ & _).
    rewrite ?E0_left, ?E0_right in Ht_mod.
    eapply op_full70_write_eeprom_data in Hfc3 as [_ Hi3];
      [| exact H70 | exact Habi | exact Hsv
       | (assert (fi = 0 \/ fi = 1 \/ fi = 2 \/ fi = 3) by lia; intuition subst; lia)
       | (assert (fi = 0 \/ fi = 1 \/ fi = 2 \/ fi = 3) by lia; intuition subst; reflexivity)
       | lia
       | (assert (fi = 0 \/ fi = 1 \/ fi = 2 \/ fi = 3) by lia; intuition subst; lia)
       | exact Ht_mod | exact Hi2].
    assert (Hnv : match vg with Vptr _ _ => False | _ => True end) by (inv Heg; [cbn [typeof sem_cast classify_cast] in Hsc_g; inv Hsc_g; exact Logic.I | sf_nl]).
    exact (sf70_assign_gvar_schar _ _ _ _ _ _ _ _ _ _ _ Hsfm Hmmm (or_introl eq_refl) Hsf Hnv _ _ _ _ Hlg Hag Hi3). }
  destruct (exec_call_var_inv Hcm) as (vfM & vaM & fdM & vrM & HaM & HargsM & HffM & HfcM & _ & _).
  pose proof (ose_call_resolve_lp Hr_mm HaM HffM) as ->; inv HargsM.
  exact (op_full70_save_main_menu_data _ _ _ _ _ _ _ _ _ _ _ _ _ H70 Habi Hsfm Hmmm Hsv Hsm Ht_mm HfcM Hstep_mod).
Qed.

Lemma op_full70_save_file_erase :
  forall lp b_save b_sfm b_mmm bm b_pool m0 m m' (fi : int) t vres eep eep',
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    b_sfm <> b_save -> b_mmm <> b_save ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gSaveFileModified = Some b_sfm ->
    Genv.find_symbol (globalenv lp) save_file._gMainMenuDataModified = Some b_mmm -> 0 <= Int.signed fi < 4 ->
    spec_eeprom_trace eep t eep' ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_erase) [Vint fi] t m' vres ->
    sf70_inv b_save b_sfm b_mmm m0 m eep -> sf70_inv b_save b_sfm b_mmm m0 m' eep'.
Proof.
  intros lp b_save b_sfm b_mmm bm b_pool m0 m m' fi t vres eep eep' H70 Habi Hsfm Hmmm Hsv Hsf Hsm Hfi Htr Hfc Hinv.
  remember (Int.signed fi) as fz eqn:Efz; assert (Efi : fi = Int.repr fz) by (subst fz; symmetry; apply Int.repr_signed); rewrite Efi in Hfc; clear Efi Efz fi.
  pose proof (jrb_full70_has_save_cenv lp H70) as Hce.
  pose proof (jrb_full70_resolves_save_fn lp save_file._touch_high_score_ages save_file.f_touch_high_score_ages H70 ltac:(vm_compute; reflexivity)) as Hr_t.
  pose proof (jrb_full70_resolves_save_fn lp save_file._save_file_do_save save_file.f_save_file_do_save H70 ltac:(vm_compute; reflexivity)) as Hr_ds.
  destruct (jrb_full70_resolves_save_ext3 lp H70) as ((bz & Hsz & Hfz_p) & _ & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_erase _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  cbn [fn_body save_file.f_save_file_erase] in Hex.
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & -> & Hct & Hr1) | [Hne Hct]];
    [| destruct (exec_call_inv Hct) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_call_var_inv Hct) as (vf1 & va1 & fd1 & vr1 & Ha1 & Hargs1 & Hff1 & Hfc1 & -> & _).
  pose proof (ose_call_resolve_lp Hr_t Ha1 Hff1) as ->.
  inversion Hargs1 as [| ? ? ? ? ? ? ? E1 C1 A2]; inv A2; inv E1; [match goal with E : _ ! save_file._fileIndex = Some _ |- _ => rewrite PTree.gss in E; inv E end | sf_nl].
  cbn [typeof sem_cast classify_cast] in C1; inv C1.
  destruct (op_full70_touch_high_score_ages _ _ _ _ _ _ _ _ _ _ _ H70 Hsfm Hmmm Hsv Hsm Hfi Hfc1 Hinv) as [-> Hi1].
  destruct (exec_seq_inv Hr1) as [(? & le2 & m2 & ? & -> & Hcbz & Hr2) | [Hne Hcbz]];
    [| destruct (exec_call_inv Hcbz) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_call_var_inv Hcbz) as (vf2 & va2 & fd2 & vr2 & Ha2 & Hargs2 & Hff2 & Hfc2 & -> & _).
  pose proof (ose_call_resolve_lp (ex_intro _ bz (conj Hsz Hfz_p)) Ha2 Hff2) as ->.
  inversion Hargs2 as [| ? ? ? ? ? ? ? F1 D1 B2]; inversion B2 as [| ? ? ? ? ? ? ? F2 D2 B3]; inv B3.
  pose proof (sf70_eval_files_ptr _ _ _ _ fz 0 _ Hce Hsv (PTree.gss _ _ _) Hfi ltac:(lia) F1) as ->.
  pose proof (sf70_eval_sizeof_sf _ _ _ _ Hce F2) as ->.
  cbn [typeof tuint sem_cast classify_cast] in D1, D2; rewrite ?obj_ptr64_false in D1, D2; unfold sem_cast, classify_cast in D2; cbn in D2; rewrite ?obj_ptr64_false in D2; cbn in D2; inv D1; inv D2.
  inv Hfc2; lazymatch goal with He : external_call _ _ [Vptr _ (Ptrofs.repr ?a); _] _ _ _ _ |- _ =>
    replace a with (112 * fz) in He by (assert (fz = 0 \/ fz = 1 \/ fz = 2 \/ fz = 3) by lia; intuition subst; reflexivity);
    destruct (sf70_bzero_step _ _ _ _ _ _ _ _ _ _ _ _ (112 * fz) 56 Habi ltac:(lia) ltac:(lia) ltac:(lia) He Hi1) as [-> Hi2] end.
  destruct (exec_seq_inv Hr2) as [(? & le3 & m3 & ? & -> & Has & Hcds) | [Hne Has]];
    [| destruct (exec_assign_inv Has) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_assign_inv Has) as (bg & og & bfg & v0 & vg & Hlg & Heg & Hsc_g & Hag & -> & -> & _).
  assert (Hnv : match vg with Vptr _ _ => False | _ => True end) by (inv Heg; [cbn [typeof sem_cast classify_cast] in Hsc_g; inv Hsc_g; exact Logic.I | sf_nl]).
  pose proof (sf70_assign_gvar_schar _ _ _ _ _ _ _ _ _ _ _ Hsfm Hmmm (or_introl eq_refl) Hsf Hnv _ _ _ _ Hlg Hag Hi2) as Hi3.
  destruct (exec_call_var_inv Hcds) as (vf3 & va3 & fd3 & vr3 & Ha3 & Hargs3 & Hff3 & Hfc3 & _ & _).
  pose proof (ose_call_resolve_lp Hr_ds Ha3 Hff3) as ->.
  inversion Hargs3 as [| ? ? ? ? ? ? ? G1 K1 W2]; inv W2; inv G1; [match goal with E : _ ! save_file._fileIndex = Some _ |- _ => cbn [set_opttemp] in E; rewrite PTree.gss in E; inv E end | sf_nl].
  cbn [typeof sem_cast classify_cast] in K1; inv K1; rewrite ?E0_left, ?E0_right in Htr.
  exact (op_full70_save_file_do_save _ _ _ _ _ _ _ _ _ _ _ _ _ _ H70 Habi Hsfm Hmmm Hsv Hsf Hsm Hfi Htr Hfc3 Hi3).
Qed.

Lemma op_full70_save_file_copy :
  forall lp b_save b_sfm b_mmm bm b_pool m0 m m' (src dst : int) t vres eep eep',
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    b_sfm <> b_save -> b_mmm <> b_save -> Mem.valid_block m b_save ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gSaveFileModified = Some b_sfm ->
    Genv.find_symbol (globalenv lp) save_file._gMainMenuDataModified = Some b_mmm ->
    0 <= Int.signed src < 4 -> 0 <= Int.signed dst < 4 ->
    spec_eeprom_trace eep t eep' ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_copy) [Vint src; Vint dst] t m' vres ->
    sf70_inv b_save b_sfm b_mmm m0 m eep -> Ple (Mem.nextblock m0) (Mem.nextblock m) ->
    sf70_inv b_save b_sfm b_mmm m0 m' eep'.
Proof.
  intros lp b_save b_sfm b_mmm bm b_pool m0 m m' src dst t vres eep eep' H70 Habi Hsfm Hmmm Hvb_sv Hsv Hsf Hsm Hsrc Hdst Htr Hfc Hinv Hple0.
  remember (Int.signed src) as sz eqn:Esz; remember (Int.signed dst) as dz eqn:Edz.
  assert (Es : src = Int.repr sz) by (subst sz; symmetry; apply Int.repr_signed); assert (Ed : dst = Int.repr dz) by (subst dz; symmetry; apply Int.repr_signed); rewrite Es, Ed in Hfc; clear Es Ed Esz Edz src dst.
  pose proof (jrb_full70_has_save_cenv lp H70) as Hce.
  pose proof (jrb_full70_resolves_save_fn lp save_file._touch_high_score_ages save_file.f_touch_high_score_ages H70 ltac:(vm_compute; reflexivity)) as Hr_t.
  pose proof (jrb_full70_resolves_save_fn lp save_file._save_file_do_save save_file.f_save_file_do_save H70 ltac:(vm_compute; reflexivity)) as Hr_ds.
  destruct (jrb_full70_resolves_save_ext3 lp H70) as (_ & (bc & Hsc & Hfc_p) & _).
  inv Hfc; lazymatch goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf end.
  cbn [fn_vars fn_params fn_temps bind_parameter_temps create_undef_temps save_file.f_save_file_copy sizeof tarray tuchar] in *.
  lazymatch goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => inv Hal end.
  lazymatch goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => inv Hal end.
  lazymatch goal with Ha : Mem.alloc m 0 _ = (_, ?bf) |- _ =>
    cbn in Ha;
    assert (Hnf : ~ Mem.valid_block m0 bf) by (pose proof (Mem.fresh_block_alloc _ _ _ _ _ Ha) as Hfb; intro Hv; apply Hfb; exact (Pos.lt_le_trans _ _ _ Hv Hple0));
    destruct (sf70_alloc_filler_ok _ _ _ _ _ _ _ _ Hvb_sv Ha Hinv) as [Hbf_ne Hi0] end.
  lazymatch goal with Hb : Some _ = Some _ |- _ => inv Hb end.
  lazymatch goal with Hfr : Mem.free_list ?mm (blocks_of_env (globalenv lp) (PTree.set ?k (?bb, tarray tuchar 4) empty_env)) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; rewrite ptree_elements_singleton in Hfr;
    unfold map, block_of_binding, Mem.free_list in Hfr;
    rewrite (ltac:(reflexivity) : sizeof (globalenv lp) (tarray tuchar 4) = 4) in Hfr;
    destruct (Mem.free mm bb 0 4) as [mf|] eqn:Hfree; [inv Hfr | discriminate] end.
  lazymatch goal with Hex : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [fn_body save_file.f_save_file_copy] in Hex;
    destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & -> & Hct & Hr1) | [Hne Hct]];
      [| destruct (exec_call_inv Hct) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))] end.
  destruct (exec_call_var_inv Hct) as (vf1 & va1 & fd1 & vr1 & Ha1 & Hargs1 & Hff1 & Hfc1 & -> & _).
  assert (Efd1 : fd1 = Internal save_file.f_touch_high_score_ages)
    by (eapply sf70_resolve_call_env; [| exact Hr_t | exact Ha1 | exact Hff1]; unfold empty_env; rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity); apply PTree.gempty); rewrite Efd1 in Hfc1.
  inversion Hargs1 as [| ? ? ? ? ? ? ? E1 C1 A2]; inv A2; inv E1; [match goal with E : _ ! save_file._destFileIndex = Some _ |- _ => rewrite PTree.gss in E; inv E end | sf_nl].
  cbn [typeof sem_cast classify_cast] in C1; inv C1.
  destruct (op_full70_touch_high_score_ages _ _ _ _ _ _ _ _ _ _ _ H70 Hsfm Hmmm Hsv Hsm Hdst Hfc1 Hi0) as [-> Hi1].
  destruct (exec_seq_inv Hr1) as [(? & le2a & m2a & ? & -> & Hcbc & Hr2) | [Hne Hcbc]];
    [| destruct (exec_call_inv Hcbc) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_call_var_inv Hcbc) as (vf2 & va2 & fd2 & vr2 & Ha2 & Hargs2 & Hff2 & Hfc2 & -> & _).
  assert (Efd2 : fd2 = External (EF_external "bcopy"%string sg_bcopy_hw) [tptr tvoid; tptr tvoid; tuint] tvoid cc_default)
    by (eapply sf70_resolve_call_env; [| exact (ex_intro _ bc (conj Hsc Hfc_p)) | exact Ha2 | exact Hff2]; unfold empty_env; rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity); apply PTree.gempty); rewrite Efd2 in Hfc2.
  inversion Hargs2 as [| ? ? ? ? ? ? ? F1 D1 B2]; inversion B2 as [| ? ? ? ? ? ? ? F2 D2 B3]; inversion B3 as [| ? ? ? ? ? ? ? F3 D3 B4]; inv B4.
  assert (He_sv : (PTree.set save_file._filler (b1, tarray tuchar 4) empty_env) ! save_file._gSaveBuffer = None)
    by (unfold empty_env; rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity); apply PTree.gempty).
  assert (Hl_src : (PTree.set save_file._destFileIndex (Vint (Int.repr dz)) (PTree.set save_file._srcFileIndex (Vint (Int.repr sz)) (PTree.empty val))) ! save_file._srcFileIndex = Some (Vint (Int.repr sz)))
    by (rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity); apply PTree.gss).
  pose proof (sf70_eval_files_ptr_env _ _ _ _ _ save_file._srcFileIndex sz 0 _ Hce Hsv He_sv Hl_src Hsrc ltac:(lia) F1) as Ev1; rewrite Ev1 in D1.
  pose proof (sf70_eval_files_ptr_env _ _ _ _ _ save_file._destFileIndex dz 0 _ Hce Hsv He_sv
    (PTree.gss _ _ _) Hdst ltac:(lia) F2) as Ev2; rewrite Ev2 in D2.
  pose proof (sf70_eval_sizeof_sf_env _ _ _ _ _ Hce F3) as ->.
  cbn [typeof tuint sem_cast classify_cast] in D1, D2, D3; rewrite ?obj_ptr64_false in D1, D2, D3; unfold sem_cast, classify_cast in D3; cbn in D3; rewrite ?obj_ptr64_false in D3; cbn in D3; inv D1; inv D2; inv D3.
  inv Hfc2; lazymatch goal with He : external_call _ _ [Vptr _ (Ptrofs.repr ?a); Vptr _ (Ptrofs.repr ?b); _] _ _ _ _ |- _ =>
    replace a with (112 * sz) in He by (assert (sz = 0 \/ sz = 1 \/ sz = 2 \/ sz = 3) by lia; intuition subst; reflexivity);
    replace b with (112 * dz) in He by (assert (dz = 0 \/ dz = 1 \/ dz = 2 \/ dz = 3) by lia; intuition subst; reflexivity);
    destruct (sf70_bcopy_step _ _ _ _ _ _ _ _ _ _ _ _ (112 * sz) (112 * dz) 56 Habi ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                (fun f0 c0 Hf0 Hc0 Hin => ltac:(exists sz, 0; repeat split; lia)) He Hi1) as [-> Hi2] end.
  destruct (exec_seq_inv Hr2) as [(? & le3a & m3a & ? & -> & Has & Hcds) | [Hne Has]];
    [| destruct (exec_assign_inv Has) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_assign_inv Has) as (bg & og & bfg & v0 & vg & Hlg & Heg & Hsc_g & Hag & -> & -> & _).
  assert (Hnv : match vg with Vptr _ _ => False | _ => True end) by (inv Heg; [cbn [typeof sem_cast classify_cast] in Hsc_g; inv Hsc_g; exact Logic.I | sf_nl]).
  assert (Hi3 : sf70_inv b_save b_sfm b_mmm m0 m3a eep).
  { clear H70; inv Hlg; [rewrite PTree.gso in * by (apply Pos.eqb_neq; vm_compute; reflexivity); unfold empty_env in *; rewrite PTree.gempty in *; discriminate |].
    match goal with E : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hsf in E; inv E end.
    eapply sf70_assign_int_step; try eassumption; [cbn; reflexivity | right; left; reflexivity]. }
  destruct (exec_call_var_inv Hcds) as (vf3 & va3 & fd3 & vr3 & Ha3 & Hargs3 & Hff3 & Hfc3 & _ & _).
  assert (Efd3 : fd3 = Internal save_file.f_save_file_do_save)
    by (eapply sf70_resolve_call_env; [| exact Hr_ds | exact Ha3 | exact Hff3]; unfold empty_env; rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity); apply PTree.gempty); rewrite Efd3 in Hfc3.
  inversion Hargs3 as [| ? ? ? ? ? ? ? G1 K1 W2]; inv W2; inv G1; [match goal with E : _ ! save_file._destFileIndex = Some _ |- _ => cbn [set_opttemp] in E; rewrite PTree.gss in E; inv E end | sf_nl].
  cbn [typeof sem_cast classify_cast] in K1; inv K1; rewrite ?E0_left, ?E0_right in Htr.
  pose proof (op_full70_save_file_do_save _ _ _ _ _ _ _ _ _ _ _ _ _ _ H70 Habi Hsfm Hmmm Hsv Hsf Hsm Hdst Htr Hfc3 Hi3) as Hi4.
  exact (sf70_free_filler_ok _ _ _ _ _ _ _ _ Hnf Hbf_ne Hfree Hi4).
Qed.

Theorem op_full70_erase_copy_preserves_sf70 :
  forall lp b_save b_sfm b_mmm bm b_pool m_in m' eep eep' t vres,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    b_sfm <> b_save -> b_mmm <> b_save -> Mem.valid_block m_in b_save ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gSaveFileModified = Some b_sfm ->
    Genv.find_symbol (globalenv lp) save_file._gMainMenuDataModified = Some b_mmm ->
    spec_all4_jrb_star3_bit0 b_save m_in -> spec_eeprom_jrb_star3_bit0 eep -> spec_eeprom_trace eep t eep' ->
    ((exists fi : int, 0 <= Int.signed fi < 4 /\
        eval_funcall function_entry2 (globalenv lp) m_in (Internal save_file.f_save_file_erase) [Vint fi] t m' vres) \/
     (exists src dst : int, 0 <= Int.signed src < 4 /\ 0 <= Int.signed dst < 4 /\
        eval_funcall function_entry2 (globalenv lp) m_in (Internal save_file.f_save_file_copy) [Vint src; Vint dst] t m' vres)) ->
    sf70_inv b_save b_sfm b_mmm m_in m' eep'.
Proof.
  intros lp b_save b_sfm b_mmm bm b_pool m_in m' eep eep' t vres H70 Habi Hsfm Hmmm Hvb Hsv Hsf Hsm Hst Hep Htr Hcase.
  pose proof (sf70_inv_refl b_save b_sfm b_mmm m_in eep Hst Hep) as Hinv0.
  destruct Hcase as [(fi & Hfi & Hfc) | (src & dst & Hsrc & Hdst & Hfc)].
  - exact (op_full70_save_file_erase _ _ _ _ _ _ _ _ _ _ _ _ _ _ H70 Habi Hsfm Hmmm Hsv Hsf Hsm Hfi Htr Hfc Hinv0).
  - exact (op_full70_save_file_copy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H70 Habi Hsfm Hmmm Hvb Hsv Hsf Hsm Hsrc Hdst Htr Hfc Hinv0 (Ple_refl _)).
Qed.

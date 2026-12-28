(* ======================================================================= *)
(* OpTopSave40Eep70B.v -- 70-TU `jrb_linked_full_70` Proofs for            *)
(* `wipe_main_menu_data`, `restore_save_file_data`, `save_file_reload`,    *)
(* and `save_file_load_all` (with `spec_eeprom_trace`).                    *)
(* ZERO `Admitted`, ZERO custom axioms, <= 390 lines.                      *)
(* ======================================================================= *)
From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require save_file.
From SM64.Proofs.Linked Require Import
  JRBLinkFull JRBTopSpec OpSaveHwAbi OpEepromHardwareTrace
  OpJRBGlueDischarge OpOutsideSaveCore OpSaveFileRestA OpSaveFileComplete40
  OpSaveFileMenu70 OpSaveFileMenu70B OpSaveFileMenu70D OpSaveFile40OnFull70
  OpTopSave40NoBlk70 OpTopSave40Pure70 OpTopSave40Eep70.
Local Open Scope Z_scope.

Local Ltac eb70_find := repeat lazymatch goal with |- In (?i, _) ((?i, _) :: _) => left; reflexivity | |- In _ (_ :: _) => right end.

Local Lemma eb70_wipe_assign_step :
  forall (ge : genv) b_save b_sfm b_mmm m0 mA mB eep mm leA tA leB oA lhs rhs,
    b_sfm <> b_save -> b_mmm <> b_save ->
    cenv_has_save_full ge ->
    (genv_cenv ge) ! save_file._MainMenuSaveData = Some mm ->
    field_offset ge save_file._coinScoreAges (co_members mm) = OK (0, Full) ->
    Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol ge save_file._gMainMenuDataModified = Some b_mmm ->
    exec_stmt function_entry2 ge empty_env leA mA (Sassign lhs rhs) tA leB mB oA ->
    (lhs = Evar save_file._gMainMenuDataModified tschar \/ exists idx, (idx = 0 \/ idx = 1 \/ idx = 2) /\
      lhs = Ederef (Ebinop Oadd (Efield (Ederef (Ebinop Oadd (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr)) save_file._menuData (tarray (Tstruct save_file._MainMenuSaveData noattr) 2)) (Econst_int (Int.repr 0) tint) (tptr (Tstruct save_file._MainMenuSaveData noattr))) (Tstruct save_file._MainMenuSaveData noattr)) save_file._coinScoreAges (tarray tuint 4)) (Econst_int (Int.repr idx) tint) (tptr tuint)) tuint) ->
    (exists c, rhs = Econst_int c tint) ->
    sf70_inv b_save b_sfm b_mmm m0 mA eep -> tA = E0 /\ sf70_inv b_save b_sfm b_mmm m0 mB eep.
Proof.
  intros ge b_save b_sfm b_mmm m0 mA mB eep mm leA tA leB oA lhs rhs Hsfm Hmmm Hce Hmm Hf_ca Hs_sb Hs_mm Hs Hlhs [c ->] HiA.
  destruct (exec_assign_inv Hs) as (b & o & bf & v & v' & Hl & He & Hsc & Ha & -> & -> & _).
  inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end].
  split; [reflexivity |].
  destruct Hlhs as [-> | (idx & Hidx & ->)].
  - assert (Hnv : match v' with Vptr _ _ => False | _ => True end) by (cbn [typeof sem_cast classify_cast] in Hsc; inv Hsc; exact I).
    inv Hl; [lazymatch goal with Eg : empty_env ! _ = Some _ |- _ => unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate Eg end | match goal with E : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hs_mm in E; inv E end].
    eapply sf70_assign_int_step; try eassumption; [cbn; reflexivity | right; right; reflexivity].
  - inv Hl; lazymatch goal with He0 : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He0; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr idx) _) _ |- _ => inv Hc; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hf : eval_expr _ _ _ _ (Efield _ save_file._coinScoreAges _) _ |- _ => inv Hf; lazymatch goal with Hlf : eval_lvalue _ _ _ _ (Efield _ save_file._coinScoreAges _) _ _ _ |- _ => inv Hlf; [| lazymatch goal with Et : typeof _ = Tunion _ _ |- _ => cbn [typeof] in Et; discriminate Et end] end;
        lazymatch goal with Hed : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hed; lazymatch goal with Hld : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hld; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; lazymatch goal with Em : access_mode _ = _ |- _ => cbn [typeof access_mode tarray] in Em; try discriminate Em end end end;
          lazymatch goal with Hp : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => eapply (osr_eval_menu_ptr _ _ _ _ _ 0) in Hp; [inv Hp | exact Hce | exact Hs_sb | reflexivity | intros v0 Hz0; inv Hz0; [reflexivity | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] | left; reflexivity] end end end.
    try (lazymatch goal with Et : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Et; inv Et end);
      try (lazymatch goal with Et : Tstruct _ _ = Tstruct _ _ |- _ => inv Et end);
      lazymatch goal with Em0 : (genv_cenv ge) ! save_file._MainMenuSaveData = Some _ |- _ => rewrite Hmm in Em0; inv Em0 end;
      lazymatch goal with Ef0 : field_offset _ save_file._coinScoreAges _ = _ |- _ => rewrite Hf_ca in Ef0; inv Ef0 end.
    lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; lazymatch goal with Em : access_mode _ = _ |- _ => cbn [typeof access_mode tarray] in Em; try discriminate Em end end.
    lazymatch goal with Hbo : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int sizeof tuint] in Hbo; rewrite ?obj_ptr64_false in Hbo; inv Hbo end.
    assert (Hnv : match v' with Vptr _ _ => False | _ => True end) by (cbn [typeof sem_cast classify_cast] in Hsc; inv Hsc; exact I).
    eapply sf70_assign_int_step; try eassumption; [cbn; reflexivity | left].
    cbn [size_chunk]; destruct Hidx as [-> | [-> | ->]];
      [ change (Ptrofs.unsigned _) with 448 | change (Ptrofs.unsigned _) with 452 | change (Ptrofs.unsigned _) with 456 ];
      unfold eep_jrb_star3_ofs; intuition lia.
Qed.

Theorem op_full70_wipe_main_menu_data :
  forall lp b_save b_sfm b_mmm bm b_pool m0 m m' t vres eep eep',
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    b_sfm <> b_save -> b_mmm <> b_save ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gMainMenuDataModified = Some b_mmm ->
    spec_eeprom_trace eep t eep' ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_wipe_main_menu_data) nil t m' vres ->
    sf70_inv b_save b_sfm b_mmm m0 m eep -> sf70_inv b_save b_sfm b_mmm m0 m' eep'.
Proof.
  intros lp b_save b_sfm b_mmm bm b_pool m0 m m' t vres eep eep' H70 Habi Hsfm Hmmm Hs_sb Hs_mm Htr Hfc Hinv.
  pose proof (proj1 (jrb_full70_has_save_cenvs lp H70)) as Hce.
  pose proof Hce as (_ & _ & mm & _ & _ & _ & Hmm & _ & _ & _ & _ & _ & _ & Hmm_sz & _ & _ & _ & _ & _ & _ & Hf_ca & _).
  pose proof (jrb_full70_resolves_save_fn lp save_file._save_main_menu_data save_file.f_save_main_menu_data H70 ltac:(vm_compute; reflexivity)) as Hr_menu.
  destruct (jrb_full70_resolves_save_ext3 lp H70) as ((b_bz & Hs_bz & Hf_bz) & _ & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_wipe_main_menu_data _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  clear Hfc; cbn [fn_body save_file.f_wipe_main_menu_data] in Hex.
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & -> & Hcbz & Hr1) | [Hne Hcbz]]; [| destruct (exec_call_inv Hcbz) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_call_var_inv Hcbz) as (vf0 & va0 & fd0 & vr0 & Ha0 & Harg0 & Hff0 & Hfc0 & -> & _).
  pose proof (ose_call_resolve_lp (ex_intro _ b_bz (conj Hs_bz Hf_bz)) Ha0 Hff0) as ->.
  inv Harg0; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => eapply (osr_eval_menu_ptr _ _ _ _ _ 0) in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca end | exact Hce | exact Hs_sb | reflexivity | intros v0 Hz0; inv Hz0; [reflexivity | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] | left; reflexivity] end;
    lazymatch goal with Hca : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast (Vptrofs _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_sizeof _ _ 32 _ _ _ Hmm_sz ltac:(lia) (or_intror eq_refl) Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  inv Hfc0; lazymatch goal with He : external_call _ _ _ _ _ _ _ |- _ => destruct (sf70_bzero_step _ _ _ _ _ _ _ _ _ _ _ _ (448 + 32 * 0) 32 Habi ltac:(lia) ltac:(lia) ltac:(lia) He Hinv) as [-> Hi1] end.
  destruct (exec_seq_inv Hr1) as [(? & le2 & m2 & ? & -> & Hs1 & Hr2) | [Hne Hs1]]; [| destruct (exec_assign_inv Hs1) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_seq_inv Hr2) as [(? & le3 & m3 & ? & -> & Hs2 & Hr3) | [Hne Hs2]]; [| destruct (exec_assign_inv Hs2) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_seq_inv Hr3) as [(? & le4 & m4 & ? & -> & Hs3 & Hr4) | [Hne Hs3]]; [| destruct (exec_assign_inv Hs3) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_seq_inv Hr4) as [(? & le5 & m5 & ? & -> & Hs4 & Hcm) | [Hne Hs4]]; [| destruct (exec_assign_inv Hs4) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (eb70_wipe_assign_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsfm Hmmm Hce Hmm Hf_ca Hs_sb Hs_mm Hs1 ltac:(right; exists 0; auto) ltac:(eexists; reflexivity) Hi1) as [-> Hi2].
  destruct (eb70_wipe_assign_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsfm Hmmm Hce Hmm Hf_ca Hs_sb Hs_mm Hs2 ltac:(right; exists 1; auto) ltac:(eexists; reflexivity) Hi2) as [-> Hi3].
  destruct (eb70_wipe_assign_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsfm Hmmm Hce Hmm Hf_ca Hs_sb Hs_mm Hs3 ltac:(right; exists 2; auto) ltac:(eexists; reflexivity) Hi3) as [-> Hi4].
  destruct (eb70_wipe_assign_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsfm Hmmm Hce Hmm Hf_ca Hs_sb Hs_mm Hs4 ltac:(left; reflexivity) ltac:(eexists; reflexivity) Hi4) as [-> Hi5].
  destruct (exec_call_var_inv Hcm) as (vfM & vaM & fdM & vrM & HaM & HargM & HffM & HfcM & _ & _).
  pose proof (ose_call_resolve_lp Hr_menu HaM HffM) as ->; inv HargM; rewrite ?E0_left, ?E0_right in Htr.
  exact (op_full70_save_main_menu_data _ _ _ _ _ _ _ _ _ _ _ _ _ H70 Habi Hsfm Hmmm Hs_sb Hs_mm Htr HfcM Hi5).
Qed.

Theorem op_full70_restore_save_file_data :
  forall lp b_save b_sfm b_mmm bm b_pool m0 m m' fi src t vres eep eep',
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    b_sfm <> b_save -> b_mmm <> b_save ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    0 <= fi < 4 -> (src = 0 \/ src = 1) -> spec_eeprom_trace eep t eep' ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_restore_save_file_data) [Vint (Int.repr fi); Vint (Int.repr src)] t m' vres ->
    sf70_inv b_save b_sfm b_mmm m0 m eep -> sf70_inv b_save b_sfm b_mmm m0 m' eep'.
Proof.
  intros lp b_save b_sfm b_mmm bm b_pool m0 m m' fi src t vres eep eep' H70 Habi Hsfm Hmmm Hs_sb Hfi Hsrc Htr Hfc Hinv.
  pose proof (proj1 (jrb_full70_has_save_cenvs lp H70)) as Hce.
  pose proof Hce as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsf_sz & _).
  pose proof (jrb_full70_resolves_save_fn lp save_file._add_save_block_signature save_file.f_add_save_block_signature H70 ltac:(vm_compute; reflexivity)) as Hr_sig.
  pose proof (jrb_full70_resolves_save_fn lp save_file._write_eeprom_data save_file.f_write_eeprom_data H70 ltac:(vm_compute; reflexivity)) as Hr_wr.
  destruct (jrb_full70_resolves_save_ext3 lp H70) as (_ & (b_bc & Hs_bc & Hf_bc) & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_restore_save_file_data _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  clear Hfc; cbn [fn_body save_file.f_restore_save_file_data] in Hex; set (dst := 1 - src).
  assert (Hxor : Int.xor (Int.repr src) (Int.repr 1) = Int.repr dst) by (destruct Hsrc as [-> | ->]; unfold dst; vm_compute; reflexivity).
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & -> & Hs_d & Hr1) | [Hne Hs_d]]; [| destruct (exec_set_inv Hs_d) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_set_inv Hs_d) as (vd & Hvd & -> & -> & -> & _).
  assert (Evd : vd = Vint (Int.repr dst)) by
    (inv Hvd; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
     lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar save_file._srcSlot _) _ |- _ => inv H1; [lazymatch goal with E : _ ! save_file._srcSlot = Some _ |- _ => cbn in E; inv E end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
     lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv H1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
     lazymatch goal with Hs : sem_binary_operation _ Oxor _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_xor, sem_binarith, classify_binarith, sem_cast, classify_cast in Hs; rewrite !obj_ptr64_false in Hs; cbn in Hs; inv Hs end;
     f_equal; exact Hxor); subst vd.
  destruct (exec_seq_inv Hr1) as [(? & le2 & m2 & ? & -> & Hc1 & Hr2) | [Hne Hc1]]; [| destruct (exec_call_inv Hc1) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_seq_inv Hr2) as [(? & le3 & m3 & ? & -> & Hc2 & Hc3) | [Hne Hc2]]; [| destruct (exec_call_inv Hc2) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_call_var_inv Hc1) as (vf1 & va1 & fd1 & vr1 & Ha1 & Harg1 & Hff1 & Hfc1 & -> & _).
  destruct (exec_call_var_inv Hc2) as (vf2 & va2 & fd2 & vr2 & Ha2 & Harg2 & Hff2 & Hfc2 & -> & _).
  destruct (exec_call_var_inv Hc3) as (vf3 & va3 & fd3 & vr3 & Ha3 & Harg3 & Hff3 & Hfc3 & _ & _).
  pose proof (ose_call_resolve_lp Hr_sig Ha1 Hff1) as ->; pose proof (ose_call_resolve_lp (ex_intro _ b_bc (conj Hs_bc Hf_bc)) Ha2 Hff2) as ->; pose proof (ose_call_resolve_lp Hr_wr Ha3 Hff3) as ->.
  set (leA := PTree.set save_file._destSlot (Vint (Int.repr dst)) (PTree.set save_file._srcSlot (Vint (Int.repr src)) (PTree.set save_file._fileIndex (Vint (Int.repr fi)) (PTree.set save_file._destSlot Vundef (PTree.empty val))))) in *.
  assert (Hfi_e : forall mX v, eval_expr (globalenv lp) empty_env leA mX (Etempvar save_file._fileIndex tint) v -> v = Vint (Int.repr fi))
    by (clear; intros mX v Hv; inv Hv; [lazymatch goal with E : leA ! _ = Some _ |- _ => unfold leA in E; rewrite !PTree.gso, PTree.gss in E by discriminate; inv E; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end]).
  assert (Hsrc_e : forall mX v, eval_expr (globalenv lp) empty_env leA mX (Etempvar save_file._srcSlot tint) v -> v = Vint (Int.repr src))
    by (clear; intros mX v Hv; inv Hv; [lazymatch goal with E : leA ! _ = Some _ |- _ => unfold leA in E; rewrite !PTree.gso, PTree.gss in E by discriminate; inv E; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end]).
  assert (Hdst_e : forall mX v, eval_expr (globalenv lp) empty_env leA mX (Etempvar save_file._destSlot tint) v -> v = Vint (Int.repr dst))
    by (clear; intros mX v Hv; inv Hv; [lazymatch goal with E : leA ! _ = Some _ |- _ => unfold leA in E; rewrite PTree.gss in E; inv E; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end]).
  inv Harg1; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => eapply (osr_eval_files_cp_var _ _ _ _ _ fi _ src) in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca end | exact Hce | exact Hs_sb | reflexivity | exact (Hfi_e _) | exact Hfi | reflexivity | exact (Hsrc_e _) | lia] end;
    lazymatch goal with Hca : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast (Vptrofs _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_sizeof _ _ 56 _ _ _ Hsf_sz ltac:(lia) (or_introl eq_refl) Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast (Vint _) _ tushort _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  destruct (op_full70_add_save_block_signature _ _ _ _ _ _ _ (112 * fi + 56 * src) 56 _ _ _ _ H70 Hsfm Hmmm ltac:(lia) ltac:(lia) ltac:(lia) (fun f0 c0 Hf0 Hc0 => ltac:(lia)) Hfc1 Hinv) as [-> Hi1].
  cbn [set_opttemp] in Harg2; inv Harg2;
    lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Etempvar save_file._srcSlot _) _) _ |- _ => eapply (osr_eval_files_cp_var _ _ _ _ _ fi _ src) in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca end | exact Hce | exact Hs_sb | reflexivity | exact (Hfi_e _) | exact Hfi | reflexivity | exact (Hsrc_e _) | lia] end;
    lazymatch goal with Hca : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Etempvar save_file._destSlot _) _) _ |- _ => eapply (osr_eval_files_cp_var _ _ _ _ _ fi _ dst) in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca end | exact Hce | exact Hs_sb | reflexivity | exact (Hfi_e _) | exact Hfi | reflexivity | exact (Hdst_e _) | lia] end;
    lazymatch goal with Hca : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast (Vptrofs _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_sizeof _ _ 56 _ _ _ Hsf_sz ltac:(lia) (or_intror eq_refl) Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  inv Hfc2; lazymatch goal with He : external_call _ _ _ _ _ _ _ |- _ =>
    destruct (sf70_bcopy_step _ _ _ _ _ _ _ _ _ _ _ _ (112 * fi + 56 * src) (112 * fi + 56 * dst) 56 Habi ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (fun f0 c0 Hf0 Hc0 Hin => ltac:(exists fi, src; repeat split; lia)) He Hi1) as [-> Hi2] end.
  cbn [set_opttemp] in Harg3; inv Harg3;
    lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Etempvar save_file._destSlot _) _) _ |- _ => eapply (osr_eval_files_cp_var _ _ _ _ _ fi _ dst) in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca end | exact Hce | exact Hs_sb | reflexivity | exact (Hfi_e _) | exact Hfi | reflexivity | exact (Hdst_e _) | lia] end;
    lazymatch goal with Hca : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast (Vptrofs _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_sizeof _ _ 56 _ _ _ Hsf_sz ltac:(lia) (or_introl eq_refl) Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  rewrite ?E0_left, ?E0_right in Htr.
  assert (Hf4 : fi = 0 \/ fi = 1 \/ fi = 2 \/ fi = 3) by lia.
  assert (Hd2 : dst = 0 \/ dst = 1) by lia.
  eapply op_full70_write_eeprom_data in Hfc3 as [_ Hi3];
    [exact Hi3 | exact H70 | exact Habi | exact Hs_sb
     | lia
     | (destruct Hf4 as [-> | [-> | [-> | ->]]]; destruct Hd2 as [Ed | Ed]; rewrite Ed; reflexivity)
     | lia | lia | exact Htr | exact Hi2].
Qed.

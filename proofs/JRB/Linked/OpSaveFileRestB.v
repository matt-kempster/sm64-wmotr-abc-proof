(* OpSaveFileRestB.v -- ClightBigstep Proofs: read_eeprom, restore_menu/file, wipe_menu, reload, load_all *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos String Lia Lra.
Import ListNotations.
From Flocq Require Import IEEE754.Binary.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require save_file.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBTopSpec OpJRBGlueDischarge OpOutsideSaveCore
  OpOutsideSaveMutatorsA OpOutsideSaveEeprom OpSaveFileRestA.

Local Open Scope Z_scope.

(* ======================================================================= *)
(* 1. `read_eeprom_data` (ONLY calls `osEepromLongRead`)                   *)
(* ======================================================================= *)

Theorem op_read_eeprom_data_preserves_all4 :
  forall lp m b_save bm b_pool vargs t m' vres,
    jrb_linked_core lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    (forall sg va mx tr vr my,
       external_call (EF_external "osEepromLongRead"%string sg) (globalenv lp) va mx tr vr my ->
       Mem.unchanged_on (fun b _ => b <> b_save) mx my /\
       (spec_all4_jrb_star3_bit0 b_save mx -> spec_all4_jrb_star3_bit0 b_save my)) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_read_eeprom_data) vargs t m' vres ->
    Mem.unchanged_on (fun b _ => b <> b_save) m m' /\
    (all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m').
Proof.
  intros lp m b_save bm b_pool vargs t m' vres Hcore Habi Heep Hfc.
  destruct (jrb_core_resolves_save_exts_extra lp Hcore) as [(b_er & Hs_er & Hf_er) _].
  destruct (eval_funcall_no_vars_body _ _ save_file.f_read_eeprom_data _ _ _ _ eq_refl Hfc) as (le0 & le' & out & _ & Hex).
  eapply (exec_stmt_inv (globalenv lp) empty_env
            (fun _ mx => Mem.unchanged_on (fun b _ => b <> b_save) m mx /\ (all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save mx))
            (fun _ _ => True) (fun _ _ => False)
            (fun _ fn _ => fn = Evar save_file._osEepromLongRead (Tfunction ((tptr (Tstruct save_file._OSMesgQueue_s noattr)) :: tuchar :: (tptr tuchar) :: tint :: nil) tint cc_default)));
    [exact (fun _ _ _ _ _ H _ _ => H) | intros; contradiction | | exact Hex | | split; [apply Mem.unchanged_on_refl | exact (fun H => H)]].
  - clear Hex Hcore Hfc; intros le mx opt fn args tyf tyr cc vf fd va0 t0 my vr0 [HuX HaX] -> _ Hvf _ Hff Hfc0.
    pose proof (ose_call_resolve Hs_er Hf_er Hvf Hff) as ->; inv Hfc0.
    destruct (Heep _ _ _ _ _ _ ltac:(eassumption)) as [Hu0 Ha0].
    split; [eapply Mem.unchanged_on_trans; eassumption | intro Hall; apply all4_iff_spec_all4; exact (Ha0 (proj1 (all4_iff_spec_all4 _ _) (HaX Hall)))].
  - cbn [fn_body save_file.f_read_eeprom_data stmt_ok]; repeat split; try exact I; reflexivity.
Qed.

(* ======================================================================= *)
(* 2. `restore_main_menu_data` & `wipe_main_menu_data`                     *)
(* ======================================================================= *)

Theorem op_restore_main_menu_data_unchanged :
  forall lp m b_save bm b_pool src t m' vres,
    jrb_linked_core lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    (src = 0 \/ src = 1) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_restore_main_menu_data) [Vint (Int.repr src)] t m' vres ->
    Mem.unchanged_on (is_jrb_star3_byte b_save) m m'.
Proof.
  intros lp m b_save bm b_pool src t m' vres Hcore Habi Hs_sb Hsrc Hfc.
  pose proof (jrb_linked_core_has_save_full_cenv lp Hcore) as Hce.
  pose proof Hce as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hmm_sz & _).
  destruct (jrb_linked_core_resolves_all_save_fns lp Hcore) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hr_sig & Hr_wr & _).
  destruct (jrb_core_resolves_save_exts lp Hcore) as (_ & (b_bc & Hs_bc & Hf_bc) & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_restore_main_menu_data _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  clear Hfc; cbn [fn_body save_file.f_restore_main_menu_data] in Hex.
  set (dst := 1 - src).
  assert (Hdst : dst = 0 \/ dst = 1) by lia.
  assert (Hxor : Int.xor (Int.repr src) (Int.repr 1) = Int.repr dst) by (destruct Hsrc as [-> | ->]; unfold dst; vm_compute; reflexivity).
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & _ & Hs_d & Hr1) | [Hne Hs_d]];
    [| destruct (exec_set_inv Hs_d) as (? & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_set_inv Hs_d) as (vd & Hvd & _ & -> & -> & _).
  assert (Evd : vd = Vint (Int.repr dst)).
  { inv Hvd; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar save_file._srcSlot _) _ |- _ => inv H1; [lazymatch goal with E : _ ! save_file._srcSlot = Some _ |- _ => cbn in E; injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv H1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hs : sem_binary_operation _ Oxor _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_xor, sem_binarith, classify_binarith, sem_cast, classify_cast in Hs; rewrite !obj_ptr64_false in Hs; cbn in Hs; inv Hs end;
      f_equal; exact Hxor. }
  subst vd.
  destruct (exec_seq_inv Hr1) as [(? & le2 & m2 & ? & _ & Hc1 & Hr2) | [Hne Hc1]];
    [| destruct (exec_call_inv Hc1) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_seq_inv Hr2) as [(? & le3 & m3 & ? & _ & Hc2 & Hc3) | [Hne Hc2]];
    [| destruct (exec_call_inv Hc2) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_call_var_inv Hc1) as (vf1 & va1 & fd1 & vr1 & Ha1 & Harg1 & Hff1 & Hfc1 & -> & _).
  destruct (exec_call_var_inv Hc2) as (vf2 & va2 & fd2 & vr2 & Ha2 & Harg2 & Hff2 & Hfc2 & -> & _).
  destruct (exec_call_var_inv Hc3) as (vf3 & va3 & fd3 & vr3 & Ha3 & _ & Hff3 & Hfc3 & _ & _).
  pose proof (ose_call_resolve_lp Hr_sig Ha1 Hff1) as ->.
  pose proof (ose_call_resolve Hs_bc Hf_bc Ha2 Hff2) as ->.
  pose proof (ose_call_resolve_lp Hr_wr Ha3 Hff3) as ->.
  assert (Hsrc_e : forall mX v, eval_expr (globalenv lp) empty_env (PTree.set save_file._destSlot (Vint (Int.repr dst)) (PTree.set save_file._srcSlot (Vint (Int.repr src)) (PTree.set save_file._destSlot Vundef (PTree.empty val)))) mX (Etempvar save_file._srcSlot tint) v -> v = Vint (Int.repr src))
    by (clear; intros mX v Hv; inv Hv; [lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gso, PTree.gss in E by discriminate; injection E as <-; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end]).
  assert (Hdst_e : forall mX v, eval_expr (globalenv lp) empty_env (PTree.set save_file._destSlot (Vint (Int.repr dst)) (PTree.set save_file._srcSlot (Vint (Int.repr src)) (PTree.set save_file._destSlot Vundef (PTree.empty val)))) mX (Etempvar save_file._destSlot tint) v -> v = Vint (Int.repr dst))
    by (clear; intros mX v Hv; inv Hv; [lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gss in E; injection E as <-; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end]).
  inv Harg1; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => eapply (osr_eval_menu_ptr _ _ _ _ _ src) in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca end | exact Hce | exact Hs_sb | reflexivity | exact (Hsrc_e _) | exact Hsrc] end;
    lazymatch goal with Hca : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast (Vptrofs _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_sizeof _ _ 32 _ _ _ Hmm_sz ltac:(lia) (or_introl eq_refl) Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  pose proof (op_add_save_block_signature_unchanged _ _ _ (448 + 32 * src) 32 _ _ _ _ Hcore ltac:(lia) ltac:(lia) ltac:(lia) (fun f0 c0 Hf0 Hc0 => ltac:(unfold jrb_star3_save_ofs; lia)) Hfc1) as Hu1.
  cbn [set_opttemp] in Harg2; inv Harg2;
    lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Etempvar save_file._srcSlot _) _) _ |- _ => eapply (osr_eval_menu_ptr _ _ _ _ _ src) in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca end | exact Hce | exact Hs_sb | reflexivity | exact (Hsrc_e _) | exact Hsrc] end;
    lazymatch goal with Hca : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Etempvar save_file._destSlot _) _) _ |- _ => eapply (osr_eval_menu_ptr _ _ _ _ _ dst) in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca end | exact Hce | exact Hs_sb | reflexivity | exact (Hdst_e _) | exact Hdst] end;
    lazymatch goal with Hca : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast (Vptrofs _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_sizeof _ _ 32 _ _ _ Hmm_sz ltac:(lia) (or_intror eq_refl) Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  inv Hfc2; lazymatch goal with Hec : external_call _ _ _ _ _ _ _ |- _ => destruct (ose_abi_bcopy _ _ _ _ _ _ _ _ _ _ _ _ _ _ Habi Hec) as [Hu2_raw _] end.
  assert (Hu2 : Mem.unchanged_on (is_jrb_star3_byte b_save) m2 m3).
  { eapply Mem.unchanged_on_implies; [exact Hu2_raw | intros b0 o0 [-> (f0 & c0 & Hf0 & Hc0 & ->)]].
    right; left; rewrite Ptrofs.unsigned_repr by (rewrite obj_ptrofs_max_unsigned; lia); unfold jrb_star3_save_ofs; lia. }
  pose proof (op_write_eeprom_data_unchanged _ _ _ _ _ _ _ _ _ Hcore Habi Hfc3) as Hu3.
  eapply Mem.unchanged_on_trans; [exact Hu1 | eapply Mem.unchanged_on_trans; [exact Hu2 | eapply Mem.unchanged_on_implies; [exact Hu3 | intros ? ? [-> _]; reflexivity]]].
Qed.

Theorem op_wipe_main_menu_data_unchanged :
  forall lp m b_save bm b_pool t m' vres,
    jrb_linked_core lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_wipe_main_menu_data) nil t m' vres ->
    Mem.unchanged_on (is_jrb_star3_byte b_save) m m'.
Proof.
  intros lp m b_save bm b_pool t m' vres Hcore Habi Hs_sb Hfc.
  pose proof (jrb_linked_core_has_save_full_cenv lp Hcore) as Hce.
  pose proof Hce as (_ & _ & mm & _ & _ & _ & Hmm & _ & _ & _ & Umm & _ & _ & Hmm_sz & _ & _ & _ & _ & _ & _ & Hf_ca & _).
  destruct (jrb_linked_core_resolves_all_save_fns lp Hcore) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr_menu & _).
  destruct (jrb_core_resolves_save_exts lp Hcore) as ((b_bz & Hs_bz & Hf_bz) & _ & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_wipe_main_menu_data _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  eapply (exec_stmt_inv (globalenv lp) empty_env (fun _ mx => Mem.unchanged_on (is_jrb_star3_byte b_save) m mx)
    (fun _ _ => True)
    (fun lhs _ => lhs = Evar save_file._gMainMenuDataModified tschar \/
                  exists idx, (idx = 0 \/ idx = 1 \/ idx = 2) /\
                    lhs = Ederef (Ebinop Oadd (Efield (Ederef (Ebinop Oadd (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr)) save_file._menuData (tarray (Tstruct save_file._MainMenuSaveData noattr) 2)) (Econst_int (Int.repr 0) tint) (tptr (Tstruct save_file._MainMenuSaveData noattr))) (Tstruct save_file._MainMenuSaveData noattr)) save_file._coinScoreAges (tarray tuint 4)) (Econst_int (Int.repr idx) tint) (tptr tuint)) tuint)
    (fun _ fn args => (fn = Evar save_file._bzero (Tfunction ((tptr tvoid) :: tuint :: nil) tvoid cc_default) /\
                       args = [Ebinop Oadd (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr)) save_file._menuData (tarray (Tstruct save_file._MainMenuSaveData noattr) 2)) (Econst_int (Int.repr 0) tint) (tptr (Tstruct save_file._MainMenuSaveData noattr)); Esizeof (Tstruct save_file._MainMenuSaveData noattr) tuint]) \/
                      (fn = Evar save_file._save_main_menu_data (Tfunction nil tvoid cc_default) /\ args = nil)));
    [exact (fun _ _ _ _ _ H _ _ => H) | | | exact Hex | | apply Mem.unchanged_on_refl].
  - clear Hex Hcore; intros le mx lhs rhs b o bf v v' my HuX [-> | (idx & Hidx & ->)] Hl _ _ Ha.
    + destruct (ose_gvar_store_other _ _ _ _ b_save save_file._gMainMenuDataModified _ _ _ _ _ _ (PTree.gempty _ _) Hs_sb ltac:(discriminate) Hl Ha) as (_ & Hub & _).
      eapply Mem.unchanged_on_trans; [exact HuX | eapply Mem.unchanged_on_implies; [exact Hub | intros ? ? [-> _]; reflexivity]].
    + inv Hl; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
        lazymatch goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr idx) _) _ |- _ => inv Hc; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
        lazymatch goal with Hf : eval_expr _ _ _ _ (Efield _ save_file._coinScoreAges _) _ |- _ =>
          inv Hf; lazymatch goal with Hlf : eval_lvalue _ _ _ _ (Efield _ save_file._coinScoreAges _) _ _ _ |- _ => inv Hlf; [| lazymatch goal with E : typeof _ = Tunion _ _ |- _ => cbn [typeof] in E; discriminate end] end;
          lazymatch goal with Hed : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
            inv Hed; lazymatch goal with Hld : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hld; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; lazymatch goal with E : access_mode _ = _ |- _ => cbn [typeof access_mode tarray] in E; try discriminate end end; lazymatch goal with Hp : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
              eapply (osr_eval_menu_ptr _ _ _ _ _ 0) in Hp; [symmetry in Hp; inv Hp | exact Hce | exact Hs_sb | reflexivity | intros v0 Hz0; inv Hz0; [reflexivity | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] | left; reflexivity] end end end end.
      try (lazymatch goal with Et : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Et; injection Et as <- <- end);
      try (lazymatch goal with Et : Tstruct _ _ = Tstruct _ _ |- _ => injection Et as <- <- end);
      rewrite Hmm in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end;
      rewrite Hf_ca in *; lazymatch goal with E : OK _ = OK _ |- _ => symmetry in E; inv E end.
      lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; lazymatch goal with E : access_mode _ = _ |- _ => cbn [typeof access_mode tarray] in E; try discriminate end end.
      lazymatch goal with Hbo : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int sizeof tuint] in Hbo; rewrite ?obj_ptr64_false in Hbo; inv Hbo end.
      inv Ha; lazymatch goal with E : access_mode _ = _ |- _ => cbn [typeof access_mode tuint] in E; try discriminate; injection E as <- end; unfold Mem.storev in *.
      eapply Mem.unchanged_on_trans; [exact HuX | eapply Mem.store_unchanged_on; [eassumption | intros o0 Ho0 [_ (f0 & c0 & Hf0 & Hc0 & ->)]]].
      cbn [size_chunk] in Ho0; unfold Ptrofs.of_ints, Ptrofs.mul in Ho0; rewrite Int.signed_repr in Ho0 by (destruct ose_int_bounds as (? & ? & _); lia);
      rewrite !ose_ptrofs_add_repr, (Ptrofs.unsigned_repr 4), (Ptrofs.unsigned_repr idx), Ptrofs.unsigned_repr in Ho0 by (rewrite obj_ptrofs_max_unsigned; lia); unfold jrb_star3_save_ofs in Ho0; lia.
  - intros le mx opt fn args tyf tyr cc vf fd va0 t0 my vr0 HuX [[-> ->] | [-> ->]] Hcf Hvf Hargs Hff Hfc0.
    + cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve Hs_bz Hf_bz Hvf Hff) as ->.
      inv Hargs; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => eapply (osr_eval_menu_ptr _ _ _ _ _ 0) in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca end | exact Hce | exact Hs_sb | reflexivity | intros v0 Hz0; inv Hz0; [reflexivity | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] | left; reflexivity] end;
        lazymatch goal with Hca : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end;
        lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
        lazymatch goal with He : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
        lazymatch goal with Hca : sem_cast (Vptrofs _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_sizeof _ _ 32 _ _ _ Hmm_sz ltac:(lia) (or_intror eq_refl) Hca) as Ev; subst end;
        lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
      inv Hfc0; lazymatch goal with Hec : external_call _ _ _ _ _ _ _ |- _ => destruct (ose_abi_bzero _ _ _ _ _ _ _ _ _ _ _ _ Habi Hec) as [Hub _] end.
      eapply Mem.unchanged_on_trans; [exact HuX | eapply Mem.unchanged_on_implies; [exact Hub | intros b0 o0 [-> (f0 & c0 & Hf0 & Hc0 & ->)]; right; left; rewrite Ptrofs.unsigned_repr by (rewrite obj_ptrofs_max_unsigned; lia); unfold jrb_star3_save_ofs; lia]].
    + pose proof (ose_call_resolve_lp Hr_menu Hvf Hff) as ->; inv Hargs.
      eapply Mem.unchanged_on_trans; [exact HuX | exact (op_save_main_menu_data_unchanged _ _ _ _ _ _ _ _ Hcore Habi Hs_sb Hfc0)].
  - cbn [fn_body save_file.f_wipe_main_menu_data stmt_ok]; repeat split;
      [ left; split; reflexivity
      | right; exists 0; split; [left; reflexivity | reflexivity]
      | right; exists 1; split; [right; left; reflexivity | reflexivity]
      | right; exists 2; split; [right; right; reflexivity | reflexivity]
      | left; reflexivity
      | right; split; reflexivity ].
Qed.

(* ======================================================================= *)
(* 3. `restore_save_file_data`, `save_file_reload`, `save_file_load_all`   *)
(* ======================================================================= *)

Theorem op_restore_save_file_data_preserves_all4 :
  forall lp m b_save bm b_pool fi src t m' vres,
    jrb_linked_core lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    0 <= fi < 4 -> (src = 0 \/ src = 1) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_restore_save_file_data) [Vint (Int.repr fi); Vint (Int.repr src)] t m' vres ->
    all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m'.
Proof.
  intros lp m b_save bm b_pool fi src t m' vres Hcore Habi Hs_sb Hfi Hsrc Hfc Hall.
  pose proof (jrb_linked_core_has_save_full_cenv lp Hcore) as Hce.
  pose proof Hce as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsf_sz & _).
  destruct (jrb_linked_core_resolves_all_save_fns lp Hcore) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hr_sig & Hr_wr & _).
  destruct (jrb_core_resolves_save_exts lp Hcore) as (_ & (b_bc & Hs_bc & Hf_bc) & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_restore_save_file_data _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  clear Hfc; cbn [fn_body save_file.f_restore_save_file_data] in Hex.
  set (dst := 1 - src).
  assert (Hxor : Int.xor (Int.repr src) (Int.repr 1) = Int.repr dst) by (destruct Hsrc as [-> | ->]; unfold dst; vm_compute; reflexivity).
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & _ & Hs_d & Hr1) | [Hne Hs_d]];
    [| destruct (exec_set_inv Hs_d) as (? & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_set_inv Hs_d) as (vd & Hvd & _ & -> & -> & _).
  assert (Evd : vd = Vint (Int.repr dst)).
  { inv Hvd; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar save_file._srcSlot _) _ |- _ => inv H1; [lazymatch goal with E : _ ! save_file._srcSlot = Some _ |- _ => cbn in E; injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv H1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hs : sem_binary_operation _ Oxor _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_xor, sem_binarith, classify_binarith, sem_cast, classify_cast in Hs; rewrite !obj_ptr64_false in Hs; cbn in Hs; inv Hs end;
      f_equal; exact Hxor. }
  subst vd.
  destruct (exec_seq_inv Hr1) as [(? & le2 & m2 & ? & _ & Hc1 & Hr2) | [Hne Hc1]];
    [| destruct (exec_call_inv Hc1) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_seq_inv Hr2) as [(? & le3 & m3 & ? & _ & Hc2 & Hc3) | [Hne Hc2]];
    [| destruct (exec_call_inv Hc2) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_call_var_inv Hc1) as (vf1 & va1 & fd1 & vr1 & Ha1 & Harg1 & Hff1 & Hfc1 & -> & _).
  destruct (exec_call_var_inv Hc2) as (vf2 & va2 & fd2 & vr2 & Ha2 & Harg2 & Hff2 & Hfc2 & -> & _).
  destruct (exec_call_var_inv Hc3) as (vf3 & va3 & fd3 & vr3 & Ha3 & _ & Hff3 & Hfc3 & _ & _).
  pose proof (ose_call_resolve_lp Hr_sig Ha1 Hff1) as ->.
  pose proof (ose_call_resolve Hs_bc Hf_bc Ha2 Hff2) as ->.
  pose proof (ose_call_resolve_lp Hr_wr Ha3 Hff3) as ->.
  set (leA := PTree.set save_file._destSlot (Vint (Int.repr dst)) (PTree.set save_file._srcSlot (Vint (Int.repr src)) (PTree.set save_file._fileIndex (Vint (Int.repr fi)) (PTree.set save_file._destSlot Vundef (PTree.empty val))))) in *.
  assert (Hfi_e : forall mX v, eval_expr (globalenv lp) empty_env leA mX (Etempvar save_file._fileIndex tint) v -> v = Vint (Int.repr fi))
    by (clear; intros mX v Hv; inv Hv; [lazymatch goal with E : leA ! _ = Some _ |- _ => unfold leA in E; rewrite !PTree.gso, PTree.gss in E by discriminate; injection E as <-; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end]).
  assert (Hsrc_e : forall mX v, eval_expr (globalenv lp) empty_env leA mX (Etempvar save_file._srcSlot tint) v -> v = Vint (Int.repr src))
    by (clear; intros mX v Hv; inv Hv; [lazymatch goal with E : leA ! _ = Some _ |- _ => unfold leA in E; rewrite !PTree.gso, PTree.gss in E by discriminate; injection E as <-; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end]).
  assert (Hdst_e : forall mX v, eval_expr (globalenv lp) empty_env leA mX (Etempvar save_file._destSlot tint) v -> v = Vint (Int.repr dst))
    by (clear; intros mX v Hv; inv Hv; [lazymatch goal with E : leA ! _ = Some _ |- _ => unfold leA in E; rewrite PTree.gss in E; injection E as <-; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end]).
  inv Harg1; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => eapply (osr_eval_files_cp_var _ _ _ _ _ fi _ src) in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca end | exact Hce | exact Hs_sb | reflexivity | exact (Hfi_e _) | exact Hfi | reflexivity | exact (Hsrc_e _) | lia] end;
    lazymatch goal with Hca : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast (Vptrofs _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_sizeof _ _ 56 _ _ _ Hsf_sz ltac:(lia) (or_introl eq_refl) Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  pose proof (op_add_save_block_signature_unchanged _ _ _ (112 * fi + 56 * src) 56 _ _ _ _ Hcore ltac:(lia) ltac:(lia) ltac:(lia) (fun f0 c0 Hf0 Hc0 => ltac:(unfold jrb_star3_save_ofs; lia)) Hfc1) as Hu1.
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
  inv Hfc2; lazymatch goal with Hec : external_call _ _ _ _ _ _ _ |- _ =>
    pose proof (ose_bcopy_files_preserves_all4 _ _ _ _ fi src fi dst _ _ _ _ Habi Hfi ltac:(lia) Hfi ltac:(lia) Hec (all4_star3_preserved_by_unchanged _ _ _ Hu1 Hall)) as Hall3 end.
  pose proof (op_write_eeprom_data_unchanged _ _ _ _ _ _ _ _ _ Hcore Habi Hfc3) as Hu3.
  eapply all4_star3_preserved_by_unchanged; [eapply Mem.unchanged_on_implies; [exact Hu3 | intros ? ? [-> _]; reflexivity] | exact Hall3].
Qed.

Theorem op_save_file_reload_preserves_all4 :
  forall lp m b_save bm b_pool b_sfn fn_z t m' vres,
    jrb_linked_core lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gCurrSaveFileNum = Some b_sfn ->
    Mem.load Mint16signed m b_sfn 0 = Some (Vint (Int.repr fn_z)) -> 1 <= fn_z <= 4 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_reload) nil t m' vres ->
    all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m'.
Proof.
  intros lp m b_save bm b_pool b_sfn fn_z t m' vres Hcore Habi Hs_sb Hs_fn Hfn Hfn_r Hfc Hall.
  pose proof (jrb_linked_core_has_save_full_cenv lp Hcore) as Hce.
  pose proof Hce as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsf_sz & Hmm_sz & _).
  destruct (jrb_core_resolves_save_exts lp Hcore) as (_ & (b_bc & Hs_bc & Hf_bc) & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_reload _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  clear Hfc Hcore; cbn [fn_body save_file.f_save_file_reload] in Hex.
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & _ & Hs_blk & Hr1) | [Hne Hs_blk]];
    [| destruct (exec_seq_inv Hs_blk) as [(? & ? & ? & ? & _ & _ & Hr0) | [_ Hset]];
       [destruct (exec_seq_inv Hr0) as [(? & ? & ? & ? & _ & _ & Hc0) | [_ Hset]];
        [destruct (exec_call_inv Hc0) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))
        | destruct (exec_set_inv Hset) as (? & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))]
       | destruct (exec_set_inv Hset) as (? & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))] ].
  destruct (exec_seq_inv Hs_blk) as [(? & leA & mA & ? & _ & Hs1 & Hs_blk2) | [Hne Hs1]];
    [| destruct (exec_set_inv Hs1) as (? & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_set_inv Hs1) as (v1 & Hv1 & _ & -> & -> & _); pose proof (ose_eval_gshort _ _ _ _ _ _ _ Hs_fn Hfn Hv1) as ->.
  destruct (exec_seq_inv Hs_blk2) as [(? & leB & mB & ? & _ & Hs2 & Hc1) | [Hne Hs2]];
    [| destruct (exec_set_inv Hs2) as (? & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_set_inv Hs2) as (v2 & Hv2 & _ & -> & -> & _); pose proof (ose_eval_gshort _ _ _ _ _ _ _ Hs_fn Hfn Hv2) as ->.
  destruct (exec_call_var_inv Hc1) as (vf1 & va1 & fd1 & vr1 & Ha1 & Harg1 & Hff1 & Hfc1 & _ & _).
  pose proof (ose_call_resolve Hs_bc Hf_bc Ha1 Hff1) as ->.
  inv Harg1;
    lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int (Int.repr 1) _) _) _ |- _ =>
      eapply ose_files_cp_expr in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca; cbn [typeof] in Hca; pose proof (osr_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end | apply PTree.gempty | exact Hce | exact Hs_sb | reflexivity | intros ? Hx; eapply (ose_sub1 _ _ _ _ fn_z) in Hx; [exact Hx | cbn; reflexivity | exact Hfn_r] | lia | lia] end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int (Int.repr 0) _) _) _ |- _ =>
      eapply ose_files_cp_expr in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca; cbn [typeof] in Hca; pose proof (osr_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end | apply PTree.gempty | exact Hce | exact Hs_sb | reflexivity | intros ? Hx; eapply (ose_sub1 _ _ _ _ fn_z) in Hx; [exact Hx | cbn; reflexivity | exact Hfn_r] | lia | lia] end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast (Vptrofs _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_sizeof _ _ 56 _ _ _ Hsf_sz ltac:(lia) (or_intror eq_refl) Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  inv Hfc1; lazymatch goal with Hec : external_call _ _ _ _ _ _ _ |- _ =>
    pose proof (ose_bcopy_files_preserves_all4 _ _ _ _ (fn_z - 1) 1 (fn_z - 1) 0 _ _ _ _ Habi ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hec Hall) as Hall1 end.
  destruct (exec_seq_inv Hr1) as [(? & le2 & m2 & ? & _ & Hc2 & Hr2) | [Hne Hc2]];
    [| destruct (exec_call_inv Hc2) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_call_var_inv Hc2) as (vf2 & va2 & fd2 & vr2 & Ha2 & Harg2 & Hff2 & Hfc2 & _ & _).
  pose proof (ose_call_resolve Hs_bc Hf_bc Ha2 Hff2) as ->.
  inv Harg2;
    lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int (Int.repr 1) _) _) _ |- _ => eapply (osr_eval_menu_ptr _ _ _ _ _ 1) in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca end | exact Hce | exact Hs_sb | reflexivity | intros v0 Hz0; inv Hz0; [reflexivity | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] | right; reflexivity] end;
    lazymatch goal with Hca : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int (Int.repr 0) _) _) _ |- _ => eapply (osr_eval_menu_ptr _ _ _ _ _ 0) in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca end | exact Hce | exact Hs_sb | reflexivity | intros v0 Hz0; inv Hz0; [reflexivity | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] | left; reflexivity] end;
    lazymatch goal with Hca : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast (Vptrofs _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_sizeof _ _ 32 _ _ _ Hmm_sz ltac:(lia) (or_intror eq_refl) Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  inv Hfc2; lazymatch goal with Hec : external_call _ _ _ _ _ _ _ |- _ => destruct (ose_abi_bcopy _ _ _ _ _ _ _ _ _ _ _ _ _ _ Habi Hec) as [Hu2_raw _] end.
  assert (Hall2 : all4_jrb_star3_bit0 b_save m2)
    by (eapply all4_star3_preserved_by_unchanged; [eapply Mem.unchanged_on_implies; [exact Hu2_raw | intros b0 o0 [-> (f0 & c0 & Hf0 & Hc0 & ->)]; right; left; rewrite Ptrofs.unsigned_repr by (rewrite obj_ptrofs_max_unsigned; lia); unfold jrb_star3_save_ofs; lia] | exact Hall1]).
  destruct (exec_seq_inv Hr2) as [(? & le3 & m3 & ? & _ & Ha3 & Ha4) | [Hne Ha3]];
    [| destruct (exec_assign_inv Ha3) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_assign_inv Ha3) as (? & ? & ? & ? & ? & Hl3 & _ & _ & Has3 & _ & _ & _).
  destruct (exec_assign_inv Ha4) as (? & ? & ? & ? & ? & Hl4 & _ & _ & Has4 & _ & _ & _).
  destruct (ose_gvar_store_other _ _ _ _ b_save save_file._gMainMenuDataModified _ _ _ _ _ _ (PTree.gempty _ _) Hs_sb ltac:(discriminate) Hl3 Has3) as (_ & Hu3 & _).
  destruct (ose_gvar_store_other _ _ _ _ b_save save_file._gSaveFileModified _ _ _ _ _ _ (PTree.gempty _ _) Hs_sb ltac:(discriminate) Hl4 Has4) as (_ & Hu4 & _).
  eapply all4_star3_preserved_by_unchanged; [eapply Mem.unchanged_on_implies; [exact Hu4 | intros ? ? [-> _]; reflexivity]
    | eapply all4_star3_preserved_by_unchanged; [eapply Mem.unchanged_on_implies; [exact Hu3 | intros ? ? [-> _]; reflexivity] | exact Hall2]].
Qed.

Local Fixpoint osr_no_ret (s : statement) : bool :=
  match s with
  | Sreturn _ | Sgoto _ | Scontinue => false
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => osr_no_ret a && osr_no_ret b
  | Slabel _ a => osr_no_ret a
  | Sswitch _ ls => osr_no_ret_ls ls
  | _ => true
  end
with osr_no_ret_ls (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => osr_no_ret a && osr_no_ret_ls r end.

Local Lemma osr_no_ret_select : forall n ls, osr_no_ret_ls ls = true -> osr_no_ret (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  assert (Hseq : forall ls, osr_no_ret_ls ls = true -> osr_no_ret (seq_of_labeled_statement ls) = true)
    by (induction ls; cbn; auto; intro H; apply andb_true_iff in H as [H1 H2]; apply andb_true_iff; auto).
  intros n ls H; apply Hseq; unfold select_switch.
  assert (Hc : forall l, osr_no_ret_ls l = true -> osr_no_ret_ls (select_switch_default l) = true /\ match select_switch_case n l with Some l1 => osr_no_ret_ls l1 = true | None => True end)
    by (induction l as [| oz s0 r IH]; cbn; auto; intro H0; apply andb_true_iff in H0 as [H1 H2]; destruct (IH H2) as [Hd Hc];
        destruct oz as [z|]; [split; auto; destruct (zeq z n); [cbn; apply andb_true_iff; auto | exact Hc] | split; [cbn; apply andb_true_iff; auto | exact Hc]]).
  destruct (Hc ls H) as [Hd Hc']; destruct (select_switch_case n ls); assumption.
Qed.

Local Lemma osr_exec_no_ret : forall ge e le m s t le' m' out,
  exec_stmt function_entry2 ge e le m s t le' m' out -> osr_no_ret s = true ->
  match out with Out_return _ | Out_continue => False | _ => True end.
Proof.
  intros ge e le m s t le' m' out Hex; induction Hex; cbn [osr_no_ret]; intro Hnr; try exact I; try discriminate.
  - apply andb_prop in Hnr as [Hnr1 Hnr2]; exact (IHHex2 Hnr2).
  - apply andb_prop in Hnr as [Hnr1 Hnr2]; exact (IHHex Hnr1).
  - apply andb_prop in Hnr as [Hnr1 Hnr2]; destruct b; [exact (IHHex Hnr1) | exact (IHHex Hnr2)].
  - apply andb_prop in Hnr as [Hnr1 Hnr2]; pose proof (IHHex Hnr1) as Hr; inv H; exact Hr || exact I.
  - apply andb_prop in Hnr as [Hnr1 Hnr2]; pose proof (IHHex2 Hnr2) as Hr; inv H0; exact Hr || exact I.
  - apply andb_prop in Hnr as [Hnr1 Hnr2]; exact (IHHex3 (proj2 (andb_true_iff _ _) (conj Hnr1 Hnr2))).
  - pose proof (IHHex (osr_no_ret_select _ _ Hnr)) as Hr; destruct out; cbn in *; exact I || exact Hr.
Qed.

Local Lemma osr_exec_switch_normal : forall ge e le m a ls t le' m' out,
  exec_stmt function_entry2 ge e le m (Sswitch a ls) t le' m' out -> osr_no_ret_ls ls = true -> out = Out_normal.
Proof.
  intros ge e le m a ls t le' m' out Hex Hnr; inv Hex;
    lazymatch goal with Hs : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ ?o0 |- _ =>
      pose proof (osr_exec_no_ret _ _ _ _ _ _ _ _ _ Hs (osr_no_ret_select _ _ Hnr)) as Hr;
      destruct o0; cbn in *; try contradiction; reflexivity end.
Qed.

Local Lemma osr_exec_loop_normal : forall ge e le m s1 s2 t le' m' out,
  exec_stmt function_entry2 ge e le m (Sloop s1 s2) t le' m' out -> osr_no_ret s1 = true -> osr_no_ret s2 = true -> out = Out_normal.
Proof.
  intros ge e le m s1 s2 t le' m' out Hex H1 H2;
    remember (Sloop s1 s2) as sl eqn:E; induction Hex; try discriminate; inv E;
    [ pose proof (osr_exec_no_ret _ _ _ _ _ _ _ _ _ Hex H1) as Hr; lazymatch goal with Ho : out_break_or_return _ _ |- _ => inv Ho; [reflexivity | contradiction] end
    | pose proof (osr_exec_no_ret _ _ _ _ _ _ _ _ _ Hex2 H2) as Hr; lazymatch goal with Ho : out_break_or_return _ _ |- _ => inv Ho; [reflexivity | contradiction] end
    | exact (IHHex3 eq_refl) ].
Qed.

Theorem op_save_file_load_all_preserves_all4 :
  forall lp m b_save bm b_pool t m' vres,
    jrb_linked_core lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    (forall sg va mx tr vr my,
       external_call (EF_external "osEepromLongRead"%string sg) (globalenv lp) va mx tr vr my ->
       Mem.unchanged_on (fun b _ => b <> b_save) mx my /\
       (spec_all4_jrb_star3_bit0 b_save mx -> spec_all4_jrb_star3_bit0 b_save my)) ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_load_all) nil t m' vres ->
    all4_jrb_star3_bit0 b_save m'.
Proof.
  intros lp m b_save bm b_pool t m' vres Hcore Habi Heep Hs_sb Hfc.
  pose proof (jrb_linked_core_has_save_extra_cenv lp Hcore) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hsb_sz & _).
  destruct (jrb_core_resolves_save_exts lp Hcore) as ((b_bz & Hs_bz & Hf_bz) & _ & _).
  destruct (jrb_linked_core_resolves_all_save_fns lp Hcore) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr_er & _).
  destruct (jrb_core_resolves_save_rest20 lp Hcore) as (Hr_st & Hr_rd & Hr_vr & Hr_rmm & Hr_wmm & Hr_rsf & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_load_all _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  clear Hfc; cbn [fn_body save_file.f_save_file_load_all] in Hex.
  (* 1..3: gMainMenuDataModified=0; gSaveFileModified=0; bzero(&gSaveBuffer, 512) *)
  destruct (exec_seq_inv Hex) as [(? & ? & m1 & ? & _ & Ha1 & Hr1) | [Hne Ha1]];
    [| destruct (exec_assign_inv Ha1) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_seq_inv Hr1) as [(? & ? & m2 & ? & _ & Ha2 & Hr2) | [Hne Ha2]];
    [| destruct (exec_assign_inv Ha2) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_seq_inv Hr2) as [(? & le3 & m3 & ? & _ & Hc_bz & Hr3) | [Hne Hc_bz]];
    [| destruct (exec_call_inv Hc_bz) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_call_var_inv Hc_bz) as (vf_bz & va_bz & fd_bz & vr_bz & Ha_bz & Harg_bz & Hff_bz & Hfc_bz & _ & _).
  pose proof (ose_call_resolve Hs_bz Hf_bz Ha_bz Hff_bz) as ->.
  inv Harg_bz;
    lazymatch goal with He : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ =>
      inv He; [lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar save_file._gSaveBuffer _) _ _ _ |- _ =>
        inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | rewrite Hs_sb in *; lazymatch goal with E : Some _ = Some _ |- _ => symmetry in E; inv E end] end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast (Vptrofs _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_sizeof _ _ 512 _ _ _ Hsb_sz ltac:(lia) (or_intror eq_refl) Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  assert (Hall3 : all4_jrb_star3_bit0 b_save m3).
  { inv Hfc_bz; lazymatch goal with Hec : external_call _ _ _ _ _ _ _ |- _ => destruct (ose_abi_bzero _ _ _ _ _ _ _ _ _ _ _ _ Habi Hec) as [_ Hz] end.
    intros fi cp Hfi Hcp; exists Int.zero; split; [apply Hz; rewrite Ptrofs.unsigned_zero, Int.unsigned_repr by (destruct ose_int_bounds as (? & ? & ?); lia); unfold jrb_star3_save_ofs; lia | vm_compute; reflexivity]. }
  (* 4..7: read_eeprom_data; verify_menu_0; verify_menu_1; switch menu *)
  destruct (exec_seq_inv Hr3) as [(? & le4 & m4 & ? & _ & Hc_rd & Hr4) | [Hne Hc_rd]];
    [| destruct (exec_call_inv Hc_rd) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_call_var_inv Hc_rd) as (vf_rd & va_rd & fd_rd & vr_rd & Ha_rd & _ & Hff_rd & Hfc_rd & _ & _).
  pose proof (ose_call_resolve_lp Hr_rd Ha_rd Hff_rd) as ->.
  pose proof (proj2 (op_read_eeprom_data_preserves_all4 _ _ _ _ _ _ _ _ _ Hcore Habi Heep Hfc_rd) Hall3) as Hall4.
  destruct (exec_seq_inv Hr4) as [(? & le5 & m5 & ? & _ & Hs_v1 & Hr5) | [Hne Hs_v1]];
    [| destruct (exec_seq_inv Hs_v1) as [(? & ? & ? & ? & _ & _ & Hst) | [_ Hc]];
       [destruct (exec_set_inv Hst) as (? & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))
       | destruct (exec_call_inv Hc) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))] ].
  destruct (exec_seq_inv Hr5) as [(? & le6 & m6 & ? & _ & Hs_v2 & Hr6) | [Hne Hs_v2]];
    [| destruct (exec_seq_inv Hs_v2) as [(? & ? & ? & ? & _ & _ & Hst) | [_ Hc]];
       [destruct (exec_set_inv Hst) as (? & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))
       | destruct (exec_call_inv Hc) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))] ].
  assert (Hver_m : forall leX mX sX tX leY mY oX,
    stmt_ok (fun _ _ => True) (fun _ _ => False) (fun _ fn _ => fn = Evar save_file._verify_save_block_signature (Tfunction ((tptr tvoid) :: tint :: tushort :: nil) tint cc_default)) sX ->
    exec_stmt function_entry2 (globalenv lp) empty_env leX mX sX tX leY mY oX -> mY = mX).
  { intros leX mX sX tX leY mY oX Hok Hx.
    eapply (exec_stmt_inv (globalenv lp) empty_env (fun _ mx => mx = mX) (fun _ _ => True) (fun _ _ => False)
              (fun _ fn _ => fn = Evar save_file._verify_save_block_signature (Tfunction ((tptr tvoid) :: tint :: tushort :: nil) tint cc_default)));
      [exact (fun _ _ _ _ _ H _ _ => H) | intros; contradiction | | exact Hx | exact Hok | reflexivity].
    intros le mx opt fn args tyf tyr cc vf fd va0 t0 my vr0 -> -> _ Hvf _ Hff Hfc0.
    pose proof (ose_call_resolve_lp Hr_vr Hvf Hff) as ->; exact (proj1 (proj2 (proj2 (proj2 (op_save_rest_getters_readonly _ _ _ _ _ _ Hcore)))) Hfc0). }
  eapply Hver_m in Hs_v1; [subst m5 | cbn [stmt_ok]; split; [reflexivity | exact I]].
  eapply Hver_m in Hs_v2; [subst m6 | cbn [stmt_ok]; split; [reflexivity | exact I]].
  destruct (exec_seq_inv Hr6) as [(? & le7 & m7 & ? & _ & Hsw_m & Hr7) | [Hne Hsw_m]];
    [| exact (False_ind _ (Hne (osr_exec_switch_normal _ _ _ _ _ _ _ _ _ _ Hsw_m eq_refl)))].
  assert (Hall7 : all4_jrb_star3_bit0 b_save m7).
  { eapply (exec_stmt_inv (globalenv lp) empty_env (fun _ mx => all4_jrb_star3_bit0 b_save mx)
      (fun _ _ => True) (fun _ _ => False)
      (fun _ fn args =>
         (fn = Evar save_file._wipe_main_menu_data (Tfunction nil tvoid cc_default) /\ args = nil) \/
         (fn = Evar save_file._restore_main_menu_data (Tfunction (tint :: nil) tvoid cc_default) /\ exists s, (s = 0 \/ s = 1) /\ args = [Econst_int (Int.repr s) tint])));
      [exact (fun _ _ _ _ _ H _ _ => H) | intros; contradiction | | exact Hsw_m | | exact Hall4].
    - intros le mx opt fn args tyf tyr cc vf fd va0 t0 my vr0 HaX [[-> ->] | [-> (s & Hs & ->)]] Hcf Hvf Hargs Hff Hfc0.
      + pose proof (ose_call_resolve_lp Hr_wmm Hvf Hff) as ->; inv Hargs.
        exact (all4_star3_preserved_by_unchanged _ _ _ (op_wipe_main_menu_data_unchanged _ _ _ _ _ _ _ _ Hcore Habi Hs_sb Hfc0) HaX).
      + cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_rmm Hvf Hff) as ->.
        inv Hargs; lazymatch goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr s) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with Hca : sem_cast _ _ tint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
          lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
        exact (all4_star3_preserved_by_unchanged _ _ _ (op_restore_main_menu_data_unchanged _ _ _ _ _ _ _ _ _ Hcore Habi Hs_sb Hs Hfc0) HaX).
    - cbn [stmt_ok ls_ok]; repeat split; [left; split; reflexivity | right; split; [reflexivity | exists 0; auto] | right; split; [reflexivity | exists 1; auto]]. }
  (* 8: for (file = 0; file < 4; file++) ...; 9: stub_save_file_1() *)
  destruct (exec_seq_inv Hr7) as [(? & le8 & m8 & ? & _ & Hfor & Hc_st) | [Hne Hfor]];
    [| destruct (exec_seq_inv Hfor) as [(? & ? & ? & ? & _ & _ & Hlp) | [_ Hset]];
       [exact (False_ind _ (Hne (osr_exec_loop_normal _ _ _ _ _ _ _ _ _ _ Hlp eq_refl eq_refl)))
       | destruct (exec_set_inv Hset) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))] ].
  destruct (exec_seq_inv Hfor) as [(? & leF0 & mF0 & ? & _ & Hset0 & Hloop) | [Hne Hset0]];
    [| destruct (exec_set_inv Hset0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_set_inv Hset0) as (v0 & Hv0 & _ & -> & -> & _); inv Hv0; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end].
  set (I_lp := fun (le : temp_env) (mx : mem) => all4_jrb_star3_bit0 b_save mx /\ exists fz, 0 <= fz <= 4 /\ le ! save_file._file = Some (Vint (Int.repr fz))).
  set (I_ct := fun (le : temp_env) (mx : mem) => all4_jrb_star3_bit0 b_save mx /\ exists fz, 0 <= fz < 4 /\ le ! save_file._file = Some (Vint (Int.repr fz))).
  assert (Hlp_res : I_lp le8 m8 /\ Out_normal = Out_normal).
  { eapply (exec_loop_inv _ _ I_lp I_ct); [| | exact Hloop | split; [exact Hall7 | exists 0; split; [lia | apply PTree.gss]]].
    - intros leA mA tA leB mB oA (HaA & fz & Hfz & Hfl) HbA.
      destruct (exec_seq_inv HbA) as [(? & leI & mI & ? & _ & Hif & Hrest) | [Hne Hif]].
      + destruct (exec_if_inv Hif) as (vc & bc & Hvc & Hbc & Hbr); destruct bc;
          [destruct (exec_skip_inv Hbr) as (_ & -> & -> & _) | destruct (exec_break_inv Hbr) as (_ & _ & _ & Hbad); discriminate Hbad].
        assert (Hfz_lt : 0 <= fz < 4).
        { inv Hvc; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
            lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar save_file._file _) _ |- _ => inv H1; [rewrite Hfl in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 4) _) _ |- _ => inv H1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with Hs : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_cmp, sem_binarith, classify_cmp, classify_binarith, sem_cast, classify_cast in Hs; rewrite !obj_ptr64_false in Hs; cbn in Hs; inv Hs end;
            cbn [typeof bool_val classify_bool] in Hbc; unfold Int.lt in Hbc; rewrite !Int.signed_repr in Hbc by (destruct ose_int_bounds as (? & ? & _); lia);
            destruct (zlt fz 4); [lia | cbn in Hbc; inv Hbc]. }
        assert (Hct : I_ct leB mB).
        { eapply (exec_stmt_inv (globalenv lp) empty_env I_ct
            (fun id _ => id <> save_file._file) (fun _ _ => False)
            (fun opt fn args =>
               (match opt with None => True | Some id => id <> save_file._file end) /\
               (fn = Evar save_file._verify_save_block_signature (Tfunction ((tptr tvoid) :: tint :: tushort :: nil) tint cc_default) \/
                (fn = Evar save_file._save_file_erase (Tfunction (tint :: nil) tvoid cc_default) /\ args = [Etempvar save_file._file tint]) \/
                (fn = Evar save_file._restore_save_file_data (Tfunction (tint :: tint :: nil) tvoid cc_default) /\ exists s, (s = 0 \/ s = 1) /\ args = [Etempvar save_file._file tint; Econst_int (Int.repr s) tint]))));
            [| intros; contradiction | | exact Hrest | | split; [exact HaA | exists fz; auto]].
          - intros le mx id rhs v (HaX & f0 & Hf0 & Hfl0) Hne0 _; split; [exact HaX | exists f0; split; [exact Hf0 | rewrite PTree.gso by (exact (not_eq_sym Hne0)); exact Hfl0]].
          - intros le mx opt fn args tyf tyr cc vf fd va0 t0 my vr0 (HaX & f0 & Hf0 & Hfl0) (Hopt & [-> | [[-> ->] | [-> (s & Hs & ->)]]]) Hcf Hvf Hargs Hff Hfc0.
            + pose proof (ose_call_resolve_lp Hr_vr Hvf Hff) as ->; pose proof (proj1 (proj2 (proj2 (proj2 (op_save_rest_getters_readonly _ _ _ _ _ _ Hcore)))) Hfc0) as ->.
              split; [exact HaX | exists f0; split; [exact Hf0 | destruct opt as [id|]; [cbn; rewrite PTree.gso by (exact (not_eq_sym Hopt)); exact Hfl0 | exact Hfl0]]].
            + cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_er Hvf Hff) as ->.
              inv Hargs; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._file _) _ |- _ => inv He; [rewrite Hfl0 in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
                lazymatch goal with Hca : sem_cast _ _ tint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
                lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
              split; [exact (op_save_file_erase_preserves_all4 _ _ _ _ _ _ _ _ _ Hcore Habi Hs_sb Hf0 Hfc0 HaX) | exists f0; split; [exact Hf0 | destruct opt as [id|]; [cbn; rewrite PTree.gso by (exact (not_eq_sym Hopt)); exact Hfl0 | exact Hfl0]]].
            + cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_rsf Hvf Hff) as ->.
              inv Hargs; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._file _) _ |- _ => inv He; [rewrite Hfl0 in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
                lazymatch goal with Hca : sem_cast _ _ tint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
                lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
                lazymatch goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr s) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
                lazymatch goal with Hca : sem_cast _ _ tint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
                lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
              split; [exact (op_restore_save_file_data_preserves_all4 _ _ _ _ _ _ _ _ _ _ Hcore Habi Hs_sb Hf0 Hs Hfc0 HaX) | exists f0; split; [exact Hf0 | destruct opt as [id|]; [cbn; rewrite PTree.gso by (exact (not_eq_sym Hopt)); exact Hfl0 | exact Hfl0]]].
          - cbn [stmt_ok ls_ok]; repeat split; try (apply Pos.eqb_neq; reflexivity); try exact I;
              [ left; reflexivity | left; reflexivity | right; left; split; reflexivity | right; right; split; [reflexivity | exists 0; auto] | right; right; split; [reflexivity | exists 1; auto] ]. }
        destruct oA; try exact Hct.
        * destruct Hct as (HaB & f0 & Hf0 & Hfl0); split; [exact HaB | exists f0; split; [lia | exact Hfl0]].
        * pose proof (osr_exec_no_ret _ _ _ _ _ _ _ _ _ Hrest eq_refl) as Hr; exact Hr.
      + destruct (exec_if_inv Hif) as (? & bi & _ & _ & Hbr); destruct bi;
          [destruct (exec_skip_inv Hbr) as (_ & _ & _ & Ho); exact (False_ind _ (Hne Ho))
          | destruct (exec_break_inv Hbr) as (_ & -> & -> & ->); split; [exact HaA | exists fz; auto]].
    - intros leA mA tA leB mB oA (HaA & fz & Hfz & Hfl) HsA.
      destruct (exec_set_inv HsA) as (vn & Hvn & _ & -> & -> & ->).
      inv Hvn; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
        lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar save_file._file _) _ |- _ => inv H1; [rewrite Hfl in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
        lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv H1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
        lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_add, sem_binarith, classify_add, classify_binarith, sem_cast, classify_cast in Hs; rewrite !obj_ptr64_false in Hs; cbn in Hs; inv Hs end.
      split; [split; [exact HaA | exists (fz + 1); split; [lia | rewrite PTree.gss; f_equal; f_equal; rewrite Int.add_signed, !Int.signed_repr by (destruct ose_int_bounds as (? & ? & _); lia); reflexivity]] | reflexivity]. }
  destruct Hlp_res as [[Hall8 _] _].
  destruct (exec_call_var_inv Hc_st) as (vf_st & va_st & fd_st & vr_st & Ha_st & _ & Hff_st & Hfc_st & _ & _).
  pose proof (ose_call_resolve_lp Hr_st Ha_st Hff_st) as ->.
  eapply all4_star3_preserved_by_unchanged; [eapply Mem.unchanged_on_implies; [exact (op_stub_save_file_1_unchanged _ _ _ _ _ _ Hfc_st) | intros ? ? [-> _] Hvb; exact Hvb] | exact Hall8].
Qed.

(* ======================================================================= *)
(* OpTopSave40Load70.v -- 70-TU `jrb_linked_full_70` Proof for             *)
(* `save_file_load_all` (with `spec_eeprom_trace` & frozen ABI).           *)
(* ZERO `Admitted`, ZERO custom axioms, <= 200 lines.                      *)
(* ======================================================================= *)
From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require save_file.
From SM64.Proofs.Linked Require Import
  JRBLinkFull JRBTopSpec OpSaveHwAbi OpEepromHardwareTrace
  OpJRBGlueDischarge OpOutsideSaveCore OpSaveFileRestA OpSaveFileComplete40
  OpSaveFileMenu70 OpSaveFileMenu70B OpSaveFileMenu70C OpSaveFileMenu70D
  OpSaveFile40OnFull70 OpTopSave40NoBlk70 OpTopSave40Pure70
  OpTopSave40Eep70 OpTopSave40Eep70B OpTopSave40Eep70C.
Local Open Scope Z_scope.

Local Lemma ld70_blocks_singleton :
  forall ge id b ty, blocks_of_env ge (PTree.set id (b, ty) empty_env) = [(b, 0, sizeof ge ty)].
Proof.
  intros ge id b ty; unfold blocks_of_env.
  assert (He : PTree.elements (PTree.set id (b, ty) empty_env) = [(id, (b, ty))]).
  { pose proof (PTree.elements_correct (PTree.set id (b, ty) empty_env) id (PTree.gss id (b, ty) empty_env)) as Hin.
    pose proof (PTree.elements_keys_norepet (PTree.set id (b, ty) empty_env)) as Hnr.
    destruct (PTree.elements (PTree.set id (b, ty) empty_env)) as [| [k v] rest] eqn:Ee; [inversion Hin |].
    pose proof (PTree.elements_complete (PTree.set id (b, ty) empty_env) k v ltac:(rewrite Ee; left; reflexivity)) as Hk.
    destruct (Pos.eq_dec k id) as [-> | Hne]; [| rewrite PTree.gso in Hk by assumption; unfold empty_env in Hk; rewrite PTree.gempty in Hk; discriminate].
    rewrite PTree.gss in Hk; inv Hk; f_equal; destruct rest as [| [k2 v2] r2]; [reflexivity |].
    pose proof (PTree.elements_complete (PTree.set id (b, ty) empty_env) k2 v2 ltac:(rewrite Ee; right; left; reflexivity)) as Hk2.
    destruct (Pos.eq_dec k2 id) as [-> | Hne2]; [inv Hnr; exfalso; apply H1; left; reflexivity | rewrite PTree.gso in Hk2 by assumption; unfold empty_env in Hk2; rewrite PTree.gempty in Hk2; discriminate]. }
  rewrite He; reflexivity.
Qed.

Local Ltac ld70_find := repeat lazymatch goal with |- In (?i, _) ((?i, _) :: _) => left; reflexivity | |- In _ (_ :: _) => right end.

Local Lemma ld70_int_lt4 : forall (ge : genv) le m fz vc bc,
  le ! save_file._file = Some (Vint (Int.repr fz)) -> 0 <= fz <= 4 ->
  eval_expr ge empty_env le m (Ebinop Olt (Etempvar save_file._file tint) (Econst_int (Int.repr 4) tint) tint) vc ->
  bool_val vc tint m = Some bc -> bc = true -> 0 <= fz < 4.
Proof.
  intros ge le m fz vc bc Hfl Hfz Hvc Hbc ->.
  inv Hvc; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
    lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar save_file._file _) _ |- _ => inv H1; [rewrite Hfl in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 4) _) _ |- _ => inv H1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hs : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_cmp, sem_binarith, classify_cmp, classify_binarith, sem_cast, classify_cast in Hs; rewrite !obj_ptr64_false in Hs; cbn in Hs; inv Hs end;
    cbn [typeof bool_val classify_bool] in Hbc; unfold Int.lt in Hbc; rewrite !Int.signed_repr in Hbc by (destruct ose_int_bounds as (? & ? & _); lia);
    destruct (zlt fz 4); [lia | cbn in Hbc; inv Hbc].
Qed.

Local Lemma ld70_inc_file : forall (ge : genv) le m fz vn,
  le ! save_file._file = Some (Vint (Int.repr fz)) -> 0 <= fz < 4 ->
  eval_expr ge empty_env le m (Ebinop Oadd (Etempvar save_file._file tint) (Econst_int (Int.repr 1) tint) tint) vn ->
  vn = Vint (Int.repr (fz + 1)).
Proof.
  intros ge le m fz vn Hfl Hfz Hvn.
  inv Hvn; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
    lazymatch goal with H1 : eval_expr _ _ _ _ (Etempvar save_file._file _) _ |- _ => inv H1; [rewrite Hfl in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv H1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_add, sem_binarith, classify_add, classify_binarith, sem_cast, classify_cast in Hs; rewrite !obj_ptr64_false in Hs; cbn in Hs; inv Hs end.
  f_equal; rewrite Int.add_signed, !Int.signed_repr by (destruct ose_int_bounds as (? & ? & _); lia); reflexivity.
Qed.

Theorem op_full70_save_file_load_all :
  forall lp b_save b_sfm b_mmm bm b_pool m0 m m' t vres eep eep',
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    b_sfm <> b_save -> b_mmm <> b_save ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gSaveFileModified = Some b_sfm ->
    Genv.find_symbol (globalenv lp) save_file._gMainMenuDataModified = Some b_mmm ->
    spec_eeprom_trace eep t eep' ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_load_all) nil t m' vres ->
    sf70_inv b_save b_sfm b_mmm m0 m eep -> sf70_inv b_save b_sfm b_mmm m0 m' eep'.
Proof.
  intros lp b_save b_sfm b_mmm bm b_pool m0 m m' t vres eep eep' H70 Habi Hsfm Hmmm Hs_sb Hs_sf Hs_mm Htr Hfc Hinv.
  pose proof (proj2 (jrb_full70_has_save_cenvs lp H70)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hsb_sz & _).
  destruct (jrb_full70_resolves_save_ext3 lp H70) as ((b_bz & Hs_bz & Hf_bz) & _ & _).
  pose proof (jrb_full70_resolves_save_fn lp save_file._stub_save_file_1 save_file.f_stub_save_file_1 H70 ltac:(vm_compute; reflexivity)) as Hr_st.
  pose proof (jrb_full70_resolves_save_fn lp save_file._read_eeprom_data save_file.f_read_eeprom_data H70 ltac:(vm_compute; reflexivity)) as Hr_rd.
  pose proof (jrb_full70_resolves_save_fn lp save_file._verify_save_block_signature save_file.f_verify_save_block_signature H70 ltac:(vm_compute; reflexivity)) as Hr_vr.
  pose proof (jrb_full70_resolves_save_fn lp save_file._restore_main_menu_data save_file.f_restore_main_menu_data H70 ltac:(vm_compute; reflexivity)) as Hr_rmm.
  pose proof (jrb_full70_resolves_save_fn lp save_file._wipe_main_menu_data save_file.f_wipe_main_menu_data H70 ltac:(vm_compute; reflexivity)) as Hr_wmm.
  pose proof (jrb_full70_resolves_save_fn lp save_file._restore_save_file_data save_file.f_restore_save_file_data H70 ltac:(vm_compute; reflexivity)) as Hr_rsf.
  pose proof (jrb_full70_resolves_save_fn lp save_file._save_file_erase save_file.f_save_file_erase H70 ltac:(vm_compute; reflexivity)) as Hr_er.
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_load_all _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn [fn_params bind_parameter_temps] in Hbp; injection Hbp as <-.
  clear Hfc; cbn [fn_body save_file.f_save_file_load_all] in Hex.
  destruct (exec_seq_inv Hex) as [(? & ? & m1 & ? & -> & Ha1 & Hr1) | [Hne Ha1]]; [| destruct (exec_assign_inv Ha1) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_seq_inv Hr1) as [(? & ? & m2 & ? & -> & Ha2 & Hr2) | [Hne Ha2]]; [| destruct (exec_assign_inv Ha2) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_assign_inv Ha1) as (? & ? & ? & v0a & va & Hl1 & He1 & Hs1 & Has1 & -> & -> & _).
  destruct (exec_assign_inv Ha2) as (? & ? & ? & v0b & vb & Hl2 & He2 & Hs2 & Has2 & -> & -> & _).
  assert (Hnva : match va with Vptr _ _ => False | _ => True end) by (inv He1; [cbn [typeof sem_cast classify_cast] in Hs1; inv Hs1; exact I | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end]).
  assert (Hnvb : match vb with Vptr _ _ => False | _ => True end) by (inv He2; [cbn [typeof sem_cast classify_cast] in Hs2; inv Hs2; exact I | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end]).
  pose proof (sf70_assign_gvar_schar _ _ _ _ _ _ _ _ _ _ _ Hsfm Hmmm (or_intror eq_refl) Hs_mm Hnva _ _ _ _ Hl1 Has1 Hinv) as Hi1.
  pose proof (sf70_assign_gvar_schar _ _ _ _ _ _ _ _ _ _ _ Hsfm Hmmm (or_introl eq_refl) Hs_sf Hnvb _ _ _ _ Hl2 Has2 Hi1) as Hi2.
  destruct (exec_seq_inv Hr2) as [(? & le3 & m3 & ? & -> & Hc_bz & Hr3) | [Hne Hc_bz]]; [| destruct (exec_call_inv Hc_bz) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_call_var_inv Hc_bz) as (vf_bz & va_bz & fd_bz & vr_bz & Ha_bz & Harg_bz & Hff_bz & Hfc_bz & -> & _).
  pose proof (ose_call_resolve_lp (ex_intro _ b_bz (conj Hs_bz Hf_bz)) Ha_bz Hff_bz) as ->.
  inv Harg_bz;
    lazymatch goal with He : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => inv He; [lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar save_file._gSaveBuffer _) _ _ _ |- _ => inv Hl; [lazymatch goal with Eg : empty_env ! _ = Some _ |- _ => unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate Eg end | lazymatch goal with E : Genv.find_symbol _ save_file._gSaveBuffer = Some _ |- _ => rewrite Hs_sb in E; injection E as <- end] end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast (Vptrofs _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_sizeof _ _ 512 _ _ _ Hsb_sz ltac:(lia) (or_intror eq_refl) Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  inv Hfc_bz; lazymatch goal with He : external_call _ _ _ _ _ _ _ |- _ => destruct (sf70_bzero_step _ _ _ _ _ _ _ _ _ _ _ _ 0 512 Habi ltac:(lia) ltac:(lia) ltac:(lia) He Hi2) as [-> Hi3] end.
  destruct (exec_seq_inv Hr3) as [(t_rd & le4 & m4 & ? & -> & Hc_rd & Hr4) | [Hne Hc_rd]]; [| destruct (exec_call_inv Hc_rd) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_call_var_inv Hc_rd) as (vf_rd & va_rd & fd_rd & vr_rd & Ha_rd & Harg_rd & Hff_rd & Hfc_rd & _ & _).
  pose proof (ose_call_resolve_lp Hr_rd Ha_rd Hff_rd) as ->.
  inversion Harg_rd as [| ? ? ? ? ? ? ? E_rd C_rd A_rd2]; subst;
    inv E_rd; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
    lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar save_file._gSaveBuffer _) _ _ _ |- _ =>
      inv Hl; [lazymatch goal with Eg : empty_env ! _ = Some _ |- _ => unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate Eg end | lazymatch goal with E : Genv.find_symbol _ save_file._gSaveBuffer = Some _ |- _ => rewrite Hs_sb in E; injection E as <- end] end;
    cbn [typeof sem_cast classify_cast] in C_rd; rewrite ?obj_ptr64_false in C_rd; inv C_rd;
    inversion A_rd2 as [| ? ? ? ? ? ? ? E_sz C_sz A_nil]; subst; inv A_nil.
  rewrite ?E0_left, ?E0_right in Htr; destruct (spec_eep_trace_app_inv _ _ _ _ Htr) as (ep4 & Ht_rd & Ht_r4).
  change Ptrofs.zero with (Ptrofs.repr 0) in Hfc_rd.
  destruct (op_full70_read_eeprom_data_aligned lp b_save b_sfm b_mmm bm b_pool m0 m3 m4 0 _ t_rd _ eep ep4 H70 Habi Hs_sb ltac:(lia) eq_refl Ht_rd Hfc_rd Hi3) as (_ & _ & _ & Hi4).
  destruct (exec_seq_inv Hr4) as [(? & le5 & m5 & ? & -> & Hs_v1 & Hr5) | [Hne Hs_v1]];
    [| destruct (exec_seq_inv Hs_v1) as [(? & ? & ? & ? & _ & _ & Hst) | [_ Hc]]; [destruct (exec_set_inv Hst) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho)) | destruct (exec_call_inv Hc) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))]].
  destruct (exec_seq_inv Hr5) as [(? & le6 & m6 & ? & -> & Hs_v2 & Hr6) | [Hne Hs_v2]];
    [| destruct (exec_seq_inv Hs_v2) as [(? & ? & ? & ? & _ & _ & Hst) | [_ Hc]]; [destruct (exec_set_inv Hst) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho)) | destruct (exec_call_inv Hc) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))]].
  eapply ec70_ver_ro in Hs_v1 as [-> ->]; [| exact H70 | exact eq_refl | cbn [stmt_ok]; split; [reflexivity | exact I]].
  eapply ec70_ver_ro in Hs_v2 as [-> ->]; [| exact H70 | exact eq_refl | cbn [stmt_ok]; split; [reflexivity | exact I]].
  rewrite ?E0_left, ?E0_right in Ht_r4.
  destruct (exec_seq_inv Hr6) as [(t_sw & le7 & m7 & ? & -> & Hsw_m & Hr7) | [Hne Hsw_m]];
    [| exact (False_ind _ (Hne (ec70_sw_normal _ _ _ _ _ _ _ _ _ _ Hsw_m eq_refl)))].
  destruct (spec_eep_trace_app_inv _ _ _ _ Ht_r4) as (ep7 & Ht_sw & Ht_r7).
  assert (Hi7 : sf70_inv b_save b_sfm b_mmm m0 m7 ep7).
  { eapply (ec70_stmt_inv (globalenv lp) (fun _ mx ep => sf70_inv b_save b_sfm b_mmm m0 mx ep)
      (fun _ _ => True)
      (fun _ fn args =>
         (fn = Evar save_file._wipe_main_menu_data (Tfunction nil tvoid cc_default) /\ args = nil) \/
         (fn = Evar save_file._restore_main_menu_data (Tfunction (tint :: nil) tvoid cc_default) /\ exists s, (s = 0 \/ s = 1) /\ args = [Econst_int (Int.repr s) tint])));
      [exact (fun _ _ _ _ _ _ H _ _ => H) | | exact eq_refl | | exact Hsw_m | exact Hi4 | exact Ht_sw].
    - intros le mx ep ep' opt fn args tyf tyr cc vf fd va0 t0 my vr0 HiX Ht0 [[-> ->] | [-> (s & Hs & ->)]] Hcf Hvf Hargs Hff Hfc0.
      + pose proof (ose_call_resolve_lp Hr_wmm Hvf Hff) as ->; inv Hargs.
        exact (op_full70_wipe_main_menu_data _ _ _ _ _ _ _ _ _ _ _ _ _ H70 Habi Hsfm Hmmm Hs_sb Hs_mm Ht0 Hfc0 HiX).
      + cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_rmm Hvf Hff) as ->.
        inv Hargs; lazymatch goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr s) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with Hca : sem_cast _ _ tint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
          lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
        exact (op_full70_restore_main_menu_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ H70 Habi Hsfm Hmmm Hs_sb Hs Ht0 Hfc0 HiX).
    - cbn [stmt_ok ls_ok]; repeat split; [left; split; reflexivity | right; split; [reflexivity | exists 0; auto] | right; split; [reflexivity | exists 1; auto]]. }
  destruct (exec_seq_inv Hr7) as [(t_lp & le8 & m8 & ? & -> & Hfor & Hc_st) | [Hne Hfor]];
    [| destruct (exec_seq_inv Hfor) as [(? & ? & ? & ? & _ & _ & Hlp) | [_ Hset]];
       [exact (False_ind _ (Hne (ec70_lp_normal _ _ _ _ _ _ _ _ _ _ Hlp eq_refl eq_refl)))
       | destruct (exec_set_inv Hset) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))]].
  destruct (spec_eep_trace_app_inv _ _ _ _ Ht_r7) as (ep8 & Ht_lp & Ht_st).
  destruct (exec_seq_inv Hfor) as [(? & leF0 & mF0 & ? & -> & Hset0 & Hloop) | [Hne Hset0]];
    [| destruct (exec_set_inv Hset0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_set_inv Hset0) as (v0 & Hv0 & -> & -> & -> & _); inv Hv0; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end].
  rewrite ?E0_left, ?E0_right in Ht_lp.
  set (I_lp := fun (le : temp_env) (mx : mem) (ep : Z -> byte) => sf70_inv b_save b_sfm b_mmm m0 mx ep /\ exists fz, 0 <= fz <= 4 /\ le ! save_file._file = Some (Vint (Int.repr fz))).
  set (I_ct := fun (le : temp_env) (mx : mem) (ep : Z -> byte) => sf70_inv b_save b_sfm b_mmm m0 mx ep /\ exists fz, 0 <= fz < 4 /\ le ! save_file._file = Some (Vint (Int.repr fz))).
  assert (Hi8_pack : I_lp le8 m8 ep8).
  { eapply (ec70_loop_inv (globalenv lp) empty_env I_lp I_ct); [| | exact Hloop | split; [exact Hi7 | exists 0; split; [lia | apply PTree.gss]] | exact Ht_lp].
    - intros leA mA tA leB mB oA epA epB (HiA & fz & Hfz & Hfl) HtA HbA.
      destruct (exec_seq_inv HbA) as [(? & leI & mI & ? & -> & Hif & Hrest) | [Hne Hif]].
      + destruct (exec_if_inv Hif) as (vc & bc & Hvc & Hbc & Hbr); destruct bc;
          [destruct (exec_skip_inv Hbr) as (-> & -> & -> & _) | destruct (exec_break_inv Hbr) as (_ & _ & _ & Hbad); discriminate Hbad].
        rewrite ?E0_left, ?E0_right in HtA.
        pose proof (ld70_int_lt4 _ _ _ _ _ _ Hfl Hfz Hvc Hbc eq_refl) as Hfz_lt.
        assert (Hct : I_ct leB mB epB).
        { eapply (ec70_stmt_inv (globalenv lp) I_ct (fun id _ => id <> save_file._file)
            (fun opt fn args => (match opt with None => True | Some id => id <> save_file._file end) /\
              (fn = Evar save_file._verify_save_block_signature (Tfunction ((tptr tvoid) :: tint :: tushort :: nil) tint cc_default) \/
               (fn = Evar save_file._save_file_erase (Tfunction (tint :: nil) tvoid cc_default) /\ args = [Etempvar save_file._file tint]) \/
               (fn = Evar save_file._restore_save_file_data (Tfunction (tint :: tint :: nil) tvoid cc_default) /\ exists s, (s = 0 \/ s = 1) /\ args = [Etempvar save_file._file tint; Econst_int (Int.repr s) tint]))));
            [| | exact eq_refl | | exact Hrest | split; [exact HiA | exists fz; auto] | exact HtA].
          - intros le mx ep id rhs v (HiX & f0 & Hf0 & Hfl0) Hne0 _; split; [exact HiX | exists f0; split; [exact Hf0 | rewrite PTree.gso by (exact (not_eq_sym Hne0)); exact Hfl0]].
          - intros le mx ep ep' opt fn args tyf tyr cc vf fd va0 t0 my vr0 (HiX & f0 & Hf0 & Hfl0) Ht0 (Hopt & [-> | [[-> ->] | [-> (s & Hs & ->)]]]) Hcf Hvf Hargs Hff Hfc0.
            + pose proof (ose_call_resolve_lp Hr_vr Hvf Hff) as ->.
              destruct (op_full70_12_getters_readonly lp save_file._verify_save_block_signature save_file.f_verify_save_block_signature _ _ _ _ _ H70 ltac:(unfold s70_12_getters; ld70_find) Hfc0) as [-> ->].
              inv Ht0; split; [exact HiX | exists f0; split; [exact Hf0 | destruct opt as [id|]; [cbn; rewrite PTree.gso by (exact (not_eq_sym Hopt)); exact Hfl0 | exact Hfl0]]].
            + cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_er Hvf Hff) as ->.
              inv Hargs; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._file _) _ |- _ => inv He; [rewrite Hfl0 in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
                lazymatch goal with Hca : sem_cast _ _ tint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
                lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
              assert (Hfi_s : 0 <= Int.signed (Int.repr f0) < 4) by (rewrite Int.signed_repr by (destruct ose_int_bounds as (? & ? & _); lia); exact Hf0).
              split; [exact (op_full70_save_file_erase _ _ _ _ _ _ _ _ _ _ _ _ _ _ H70 Habi Hsfm Hmmm Hs_sb Hs_sf Hs_mm Hfi_s Ht0 Hfc0 HiX)
                     | exists f0; split; [exact Hf0 | destruct opt as [id|]; [cbn; rewrite PTree.gso by (exact (not_eq_sym Hopt)); exact Hfl0 | exact Hfl0]]].
            + cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_rsf Hvf Hff) as ->.
              inv Hargs; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._file _) _ |- _ => inv He; [rewrite Hfl0 in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
                lazymatch goal with Hca : sem_cast _ _ tint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
                lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
                lazymatch goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr s) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
                lazymatch goal with Hca : sem_cast _ _ tint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
                lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
              split; [exact (op_full70_restore_save_file_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H70 Habi Hsfm Hmmm Hs_sb Hf0 Hs Ht0 Hfc0 HiX)
                     | exists f0; split; [exact Hf0 | destruct opt as [id|]; [cbn; rewrite PTree.gso by (exact (not_eq_sym Hopt)); exact Hfl0 | exact Hfl0]]].
          - cbn [stmt_ok ls_ok]; repeat split; try (intro E; discriminate E); try exact I;
              [left; reflexivity | left; reflexivity | right; left; split; reflexivity | right; right; split; [reflexivity | exists 0; auto] | right; right; split; [reflexivity | exists 1; auto]]. }
        destruct oA; try exact Hct.
        * destruct Hct as (HiB & f0 & Hf0 & Hfl0); split; [exact HiB | exists f0; split; [lia | exact Hfl0]].
        * exact (ec70_exec_no_ret _ _ _ _ _ _ _ _ _ Hrest eq_refl).
      + destruct (exec_if_inv Hif) as (? & bi & _ & _ & Hbr); destruct bi;
          [destruct (exec_skip_inv Hbr) as (_ & _ & _ & Ho); exact (False_ind _ (Hne Ho))
          | destruct (exec_break_inv Hbr) as (-> & -> & -> & ->); inv HtA; split; [exact HiA | exists fz; auto]].
    - intros leA mA tA leB mB oA epA epB (HiA & fz & Hfz & Hfl) HtA HsA.
      destruct (exec_set_inv HsA) as (vn & Hvn & -> & -> & -> & ->); inv HtA.
      pose proof (ld70_inc_file _ _ _ _ _ Hfl Hfz Hvn) as ->.
      split; [split; [exact HiA | exists (fz + 1); split; [lia | apply PTree.gss]] | reflexivity]. }
  destruct Hi8_pack as [Hi8 _].
  destruct (exec_call_var_inv Hc_st) as (vf_st & va_st & fd_st & vr_st & Ha_st & Harg_st & Hff_st & Hfc_st & _ & _).
  pose proof (ose_call_resolve_lp Hr_st Ha_st Hff_st) as ->; inv Harg_st.
  destruct (op_full70_stub_and_warp3_unchanged lp save_file._stub_save_file_1 save_file.f_stub_save_file_1 b_save nil _ _ _ _ H70 Hs_sb (Forall_nil _) (or_introl (conj eq_refl eq_refl)) Hfc_st) as [-> _].
  inv Ht_st.
  pose proof (op_stub_save_file_1_unchanged _ _ _ _ _ _ Hfc_st) as Hu_all.
  assert (Hstub_raw : Ple (Mem.nextblock m8) (Mem.nextblock m') /\
    forall b0, spec_mem_no_blk b0 m8 -> spec_mem_no_blk b0 m').
  { clear -Hfc_st.
    inv Hfc_st; lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
      lazymatch goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => inv Hal end;
      lazymatch goal with Hal2 : alloc_variables _ _ _ _ _ _ |- _ => inv Hal2 end;
      lazymatch goal with Hex : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => inv Hex end.
    lazymatch goal with Ha : Mem.alloc _ _ _ = (?m1_, ?b1_), Hfr : Mem.free_list _ _ = Some _ |- _ =>
      cbn [sizeof tarray tuchar] in Ha;
      rewrite ld70_blocks_singleton in Hfr; cbn [Mem.free_list sizeof tarray tuchar] in Hfr;
      destruct (Mem.free _ _ _ _) as [m_fr|] eqn:Ef; [inv Hfr | discriminate];
      change (1 * Z.max 0 4) with 4 in Ha, Ef;
      split; [rewrite (Mem.nextblock_free _ _ _ _ _ Ef), (Mem.nextblock_alloc _ _ _ _ _ Ha); apply Ple_succ |];
      intros b0 Hnb0 b ofs sz bytes mv Hlb Hin;
      destruct (peq b b1_) as [-> | Hne];
        [assert (Hemp : bytes = nil);
         [destruct (zlt 0 sz) as [Hp | Hnp];
          [exfalso; pose proof (Mem.loadbytes_range_perm _ _ _ _ _ Hlb ofs ltac:(lia)) as Hrp;
           pose proof (Mem.perm_free_3 _ _ _ _ _ Ef _ _ _ _ Hrp) as Hp1;
           pose proof (Mem.perm_alloc_3 _ _ _ _ _ Ha _ _ _ Hp1) as Hbd;
           destruct (zlt ofs 0); [lia | destruct (zlt ofs 4); [exact (Mem.perm_free_2 _ _ _ _ _ Ef ofs Cur Readable ltac:(lia) Hrp) | lia]]
          | pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb) as Hl; destruct bytes; cbn in Hl; [reflexivity | lia]]
         | subst bytes; contradiction]
        | assert (Hrp0 : Mem.range_perm m8 b ofs (ofs + sz) Cur Readable) by (intros i Hi; eapply Mem.perm_alloc_4; [exact Ha | eapply Mem.perm_free_3; [exact Ef | exact (Mem.loadbytes_range_perm _ _ _ _ _ Hlb i Hi)] | exact Hne]);
          assert (Hvb : Mem.valid_block m8 b) by (destruct (zlt 0 sz) as [Hp | Hnp];
            [exact (Mem.perm_valid_block _ _ _ _ _ (Hrp0 ofs ltac:(lia)))
            | pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb) as Hl; destruct bytes; cbn in Hl; [contradiction | lia]]);
          destruct (Mem.range_perm_loadbytes _ _ _ _ Hrp0) as [bytes0 Hlb0];
          assert (Hlb1 : Mem.loadbytes m1_ b ofs sz = Some bytes0) by (eapply Mem.loadbytes_unchanged_on; [exact (Mem.alloc_unchanged_on (fun b' _ => Mem.valid_block m8 b') _ _ _ _ _ Ha) | intros; exact Hvb | exact Hlb0]);
          assert (Hlb2 : Mem.loadbytes m' b ofs sz = Some bytes0) by (eapply Mem.loadbytes_unchanged_on; [eapply (Mem.free_unchanged_on (fun b' _ => b' <> b1_)); [exact Ef | intros i _ Hbad; exact (Hbad eq_refl)] | intros; exact Hne | exact Hlb1]);
          rewrite Hlb in Hlb2; injection Hlb2 as <-; exact (Hnb0 b ofs sz bytes mv Hlb0 Hin)] end. }
  destruct Hstub_raw as [Hple_st Hsnb_st].
  constructor;
    [ exact (Pos.le_trans _ _ _ (sfi_ple _ _ _ _ _ _ Hi8) Hple_st)
    | eapply Mem.unchanged_on_trans; [exact (sfi_u _ _ _ _ _ _ Hi8) | eapply Mem.unchanged_on_implies; [exact Hu_all | intros b o _ Hvb; exact Hvb]]
    | intros fi cp Hfi Hcp; destruct (sfi_st _ _ _ _ _ _ Hi8 fi cp Hfi Hcp) as (sb & Hld & Hz); exists sb; split; [eapply Mem.load_unchanged_on; [exact Hu_all | intros o Ho; exact (Mem.perm_valid_block _ _ _ _ _ (proj1 (Mem.load_valid_access _ _ _ _ _ Hld) o Ho)) | exact Hld] | exact Hz]
    | exact (sfi_ep _ _ _ _ _ _ Hi8)
    | intros b0 Hnb0; exact (Hsnb_st b0 (sfi_noblk _ _ _ _ _ _ Hi8 b0 Hnb0)) ].
Qed.

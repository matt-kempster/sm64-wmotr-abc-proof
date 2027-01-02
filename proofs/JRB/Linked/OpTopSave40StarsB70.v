(* ======================================================================= *)
(* OpTopSave40StarsB70.v -- 70-TU `jrb_linked_full_70` Proof for           *)
(* `save_file_collect_star_or_key` (`t = E0`).                             *)
(* ZERO `Admitted`, ZERO custom axioms, <= 240 lines.                      *)
(* ======================================================================= *)
From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require save_file.
From SM64.Proofs.Linked Require Import
  JRBLinkFull OpJRBGlueDischarge OpOutsideSaveCore OpSaveFileComplete40
  OpSaveFileMenu70 OpSaveFileMenu70C OpTopSave40NoBlk70 OpTopSave40Pure70
  OpTopSave40FlagsCap70 OpTopSave40StarsA70.
Local Open Scope Z_scope.

Local Lemma sb70_shl_bit2_zero : forall star_z, 0 <= star_z < 32 -> star_z <> 2 ->
  Int.and (Int.shl (Int.repr 1) (Int.repr star_z)) (Int.repr 4) = Int.zero.
Proof.
  intros star_z Hr Hne; assert (Hs : In star_z [0;1;3;4;5;6;7;8;9;10;11;12;13;14;15;16;17;18;19;20;21;22;23;24;25;26;27;28;29;30;31]) by (cbn; lia).
  repeat (destruct Hs as [<- | Hs]; [vm_compute; reflexivity |]); contradiction.
Qed.

Local Ltac sb70_find := repeat lazymatch goal with |- In (?i, _) ((?i, _) :: _) => left; reflexivity | |- In _ (_ :: _) => right end.

Theorem op_full70_save_file_collect_star_or_key :
  forall lp m b_save b_sfn b_crs coin_z star_z fn_z crs_z t m' vres,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gCurrSaveFileNum = Some b_sfn ->
    Genv.find_symbol (globalenv lp) save_file._gCurrCourseNum = Some b_crs ->
    Mem.load Mint16signed m b_sfn 0 = Some (Vint (Int.repr fn_z)) ->
    Mem.load Mint16signed m b_crs 0 = Some (Vint (Int.repr crs_z)) ->
    1 <= fn_z <= 4 -> 0 <= crs_z <= 25 -> 0 <= star_z < 32 -> (crs_z <> 3 \/ star_z <> 2) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_collect_star_or_key)
      [Vint (Int.repr coin_z); Vint (Int.repr star_z)] t m' vres ->
    t = E0 /\ (all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m').
Proof.
  intros lp m b_save b_sfn b_crs coin_z star_z fn_z crs_z t m' vres H70 Hs_sb Hs_fn Hs_cr Hfn Hcr Hfn_r Hcr_r Hst_r Hsafe Hfc.
  split; [eapply (op_full70_pure28_trace_E0 _ save_file._save_file_collect_star_or_key); [exact H70 | unfold s70_pure28_fns; sb70_find | exact Hfc] |].
  intro Hall; destruct (jrb_full70_has_save_cenvs lp H70) as [Hce _].
  pose proof Hce as (_ & sf & _ & _ & _ & Hsf & _ & _ & _ & Usf & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hf_coins & _).
  destruct (jrb_full70_resolves_save_helpers lp H70) as (_ & _ & _ & _ & _ & _ & (b_mm & Hs_mm) & (b_sfm & Hs_sfm) & _).
  pose proof (jrb_full70_resolves_save_all40 lp save_file._save_file_get_flags save_file.f_save_file_get_flags H70 ltac:(unfold save_file_all40_fns; sb70_find)) as Hr_gf.
  pose proof (jrb_full70_resolves_save_all40 lp save_file._save_file_get_max_coin_score save_file.f_save_file_get_max_coin_score H70 ltac:(unfold save_file_all40_fns; sb70_find)) as Hr_gmc.
  pose proof (jrb_full70_resolves_save_all40 lp save_file._save_file_get_course_coin_score save_file.f_save_file_get_course_coin_score H70 ltac:(unfold save_file_all40_fns; sb70_find)) as Hr_gcc.
  pose proof (jrb_full70_resolves_save_all40 lp save_file._save_file_get_star_flags save_file.f_save_file_get_star_flags H70 ltac:(unfold save_file_all40_fns; sb70_find)) as Hr_gsf.
  pose proof (jrb_full70_resolves_save_all40 lp save_file._touch_coin_score_age save_file.f_touch_coin_score_age H70 ltac:(unfold save_file_all40_fns; sb70_find)) as Hr_tc.
  pose proof (jrb_full70_resolves_save_all40 lp save_file._save_file_set_flags save_file.f_save_file_set_flags H70 ltac:(unfold save_file_all40_fns; sb70_find)) as Hr_sf.
  pose proof (jrb_full70_resolves_save_all40 lp save_file._save_file_set_star_flags save_file.f_save_file_set_star_flags H70 ltac:(unfold save_file_all40_fns; sb70_find)) as Hr_ssf.
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_collect_star_or_key _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  assert (Hne_sfn : b_sfn <> b_save) by (intros ->; assert (save_file._gCurrSaveFileNum = save_file._gSaveBuffer) by (eapply Genv.genv_vars_inj; eassumption); discriminate).
  assert (Hne_cr : b_crs <> b_save) by (intros ->; assert (save_file._gCurrCourseNum = save_file._gSaveBuffer) by (eapply Genv.genv_vars_inj; eassumption); discriminate).
  assert (Hne_sfm : b_sfm <> b_save) by (intros ->; assert (save_file._gSaveFileModified = save_file._gSaveBuffer) by (eapply Genv.genv_vars_inj; eassumption); discriminate).
  assert (Hne_mmm : b_mm <> b_save) by (intros ->; assert (save_file._gMainMenuDataModified = save_file._gSaveBuffer) by (eapply Genv.genv_vars_inj; eassumption); discriminate).
  assert (Hne_mm_fn : b_sfn <> b_mm) by (intros ->; assert (save_file._gCurrSaveFileNum = save_file._gMainMenuDataModified) by (eapply Genv.genv_vars_inj; eassumption); discriminate).
  assert (Hne_mm_cr : b_crs <> b_mm) by (intros ->; assert (save_file._gCurrCourseNum = save_file._gMainMenuDataModified) by (eapply Genv.genv_vars_inj; eassumption); discriminate).
  assert (Hne_sfm_fn : b_sfn <> b_sfm) by (intros ->; assert (save_file._gCurrSaveFileNum = save_file._gSaveFileModified) by (eapply Genv.genv_vars_inj; eassumption); discriminate).
  assert (Hne_sfm_cr : b_crs <> b_sfm) by (intros ->; assert (save_file._gCurrCourseNum = save_file._gSaveFileModified) by (eapply Genv.genv_vars_inj; eassumption); discriminate).
  set (I := fun (le : temp_env) (mx : mem) =>
    all4_jrb_star3_bit0 b_save mx /\ Mem.load Mint16signed mx b_sfn 0 = Some (Vint (Int.repr fn_z)) /\ Mem.load Mint16signed mx b_crs 0 = Some (Vint (Int.repr crs_z)) /\
    le ! save_file._starIndex = Some (Vint (Int.repr star_z)) /\
    (forall v, le ! save_file._t'10 = Some v -> v = Vundef \/ v = Vint (Int.repr fn_z)) /\
    (forall v, le ! save_file._t'9 = Some v -> v = Vundef \/ v = Vint (Int.repr crs_z)) /\
    (forall v, le ! save_file._fileIndex = Some v -> v = Vundef \/ v = Vint (Int.repr (fn_z - 1))) /\
    (forall v, le ! save_file._courseIndex = Some v -> v = Vundef \/ v = Vint (Int.repr (crs_z - 1))) /\
    (forall v, le ! save_file._starFlag = Some v -> v = Vundef \/ v = Vint (Int.shl (Int.repr 1) (Int.repr star_z)))).
  assert (Hinv : I le' m').
  { eapply (exec_stmt_inv (globalenv lp) empty_env I
      (fun id rhs => id <> save_file._starIndex /\ (id = save_file._t'10 -> rhs = Evar save_file._gCurrSaveFileNum tshort) /\
         (id = save_file._t'9 -> rhs = Evar save_file._gCurrCourseNum tshort) /\
         (id = save_file._fileIndex -> rhs = Ebinop Osub (Etempvar save_file._t'10 tshort) (Econst_int (Int.repr 1) tint) tint) /\
         (id = save_file._courseIndex -> rhs = Ebinop Osub (Etempvar save_file._t'9 tshort) (Econst_int (Int.repr 1) tint) tint) /\
         (id = save_file._starFlag -> rhs = Ebinop Oshl (Econst_int (Int.repr 1) tint) (Etempvar save_file._starIndex tshort) tint))
      (fun lhs _ => (exists id ty, lhs = Evar id ty /\ id <> save_file._gSaveBuffer /\ id <> save_file._gCurrSaveFileNum /\ id <> save_file._gCurrCourseNum) \/
         lhs = Ederef (Ebinop Oadd (Efield (Ederef (Ebinop Oadd (Ederef (Ebinop Oadd
            (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr)) save_file._files (tarray (tarray (Tstruct save_file._SaveFile noattr) 2) 4))
            (Etempvar save_file._fileIndex tint) (tptr (tarray (Tstruct save_file._SaveFile noattr) 2)))
            (tarray (Tstruct save_file._SaveFile noattr) 2)) (Econst_int (Int.repr 0) tint) (tptr (Tstruct save_file._SaveFile noattr)))
            (Tstruct save_file._SaveFile noattr)) save_file._courseCoinScores (tarray tuchar 15)) (Etempvar save_file._courseIndex tint) (tptr tuchar)) tuchar)
      (fun optid fn args => (match optid with None => True | Some id => id <> save_file._starIndex /\ id <> save_file._t'10 /\ id <> save_file._t'9 /\ id <> save_file._fileIndex /\ id <> save_file._courseIndex /\ id <> save_file._starFlag end) /\
         (fn = Evar save_file._save_file_get_flags (Tfunction nil tuint cc_default) \/
          fn = Evar save_file._save_file_get_max_coin_score (Tfunction (tint :: nil) tuint cc_default) \/
          fn = Evar save_file._save_file_get_course_coin_score (Tfunction (tint :: tint :: nil) tint cc_default) \/
          fn = Evar save_file._save_file_get_star_flags (Tfunction (tint :: tint :: nil) tuint cc_default) \/
          (fn = Evar save_file._touch_coin_score_age (Tfunction (tint :: tint :: nil) tvoid cc_default) /\ args = [Etempvar save_file._fileIndex tint; Etempvar save_file._courseIndex tint]) \/
          (fn = Evar save_file._save_file_set_flags (Tfunction (tuint :: nil) tvoid cc_default) /\ exists sh, args = [Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr sh) tint) tint]) \/
          (fn = Evar save_file._save_file_set_star_flags (Tfunction (tint :: tint :: tuint :: nil) tvoid cc_default) /\
           args = [Etempvar save_file._fileIndex tint; Etempvar save_file._courseIndex tint; Etempvar save_file._starFlag tint])))); [| | | exact Hex | |].
    - clear Hex H70 Hfc; intros le mx id rhs v (HaX & HfnX & HcrX & Hsi & H10 & H9 & HfiL & HciL & HsfL) (Hnsi & Hp10 & Hp9 & Hpfi & Hpci & Hpsf) Hv.
      split; [exact HaX | split; [exact HfnX | split; [exact HcrX | split; [rewrite PTree.gso by (exact (not_eq_sym Hnsi)); exact Hsi | split; [| split; [| split; [| split]]]]]]].
      + intros v0 E; destruct (Pos.eq_dec id save_file._t'10) as [-> | Hne]; [rewrite PTree.gss in E; injection E as ->; specialize (Hp10 eq_refl); subst rhs; right; exact (ose_eval_gshort _ _ _ _ _ _ _ Hs_fn HfnX Hv) | rewrite PTree.gso in E by (exact (not_eq_sym Hne)); exact (H10 v0 E)].
      + intros v0 E; destruct (Pos.eq_dec id save_file._t'9) as [-> | Hne]; [rewrite PTree.gss in E; injection E as ->; specialize (Hp9 eq_refl); subst rhs; right; exact (ose_eval_gshort _ _ _ _ _ _ _ Hs_cr HcrX Hv) | rewrite PTree.gso in E by (exact (not_eq_sym Hne)); exact (H9 v0 E)].
      + intros v0 E; destruct (Pos.eq_dec id save_file._fileIndex) as [-> | Hne];
          [rewrite PTree.gss in E; injection E as ->; specialize (Hpfi eq_refl); subst rhs; right; inv Hv; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
           lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._t'10 _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
           lazymatch goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
           lazymatch goal with E1 : le ! save_file._t'10 = Some ?v1 |- _ => destruct (H10 v1 E1) as [-> | ->] end;
           lazymatch goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_sub, sem_binarith, classify_sub, classify_binarith, sem_cast, classify_cast in Hs; rewrite !obj_ptr64_false in Hs; cbn in Hs; inv Hs end;
           f_equal; rewrite Int.sub_signed, !Int.signed_repr by (destruct ose_int_bounds as (? & ? & _); lia); reflexivity | rewrite PTree.gso in E by (exact (not_eq_sym Hne)); exact (HfiL v0 E)].
      + intros v0 E; destruct (Pos.eq_dec id save_file._courseIndex) as [-> | Hne];
          [rewrite PTree.gss in E; injection E as ->; specialize (Hpci eq_refl); subst rhs; right; inv Hv; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
           lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._t'9 _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
           lazymatch goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
           lazymatch goal with E1 : le ! save_file._t'9 = Some ?v1 |- _ => destruct (H9 v1 E1) as [-> | ->] end;
           lazymatch goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_sub, sem_binarith, classify_sub, classify_binarith, sem_cast, classify_cast in Hs; rewrite !obj_ptr64_false in Hs; cbn in Hs; inv Hs end;
           f_equal; rewrite Int.sub_signed, !Int.signed_repr by (destruct ose_int_bounds as (? & ? & _); lia); reflexivity | rewrite PTree.gso in E by (exact (not_eq_sym Hne)); exact (HciL v0 E)].
      + intros v0 E; destruct (Pos.eq_dec id save_file._starFlag) as [-> | Hne];
          [rewrite PTree.gss in E; injection E as ->; specialize (Hpsf eq_refl); subst rhs; right; inv Hv; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
           lazymatch goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
           lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._starIndex _) _ |- _ => inv He; [lazymatch goal with E1 : le ! save_file._starIndex = Some _ |- _ => rewrite Hsi in E1; injection E1 as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
           lazymatch goal with Hs : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_shl, sem_shift, classify_shift in Hs; cbn in Hs; destruct (Int.ltu (Int.repr star_z) Int.iwordsize); inv Hs; reflexivity end | rewrite PTree.gso in E by (exact (not_eq_sym Hne)); exact (HsfL v0 E)].
    - clear Hex H70 Hfc; intros le mx lhs rhs b o bf v v' my (HaX & HfnX & HcrX & Hsi & H10 & H9 & HfiL & HciL & HsfL) [(id & ty & -> & Hn1 & Hn2 & Hn3) | ->] Hl _ _ Ha.
      + destruct (ose_gvar_store_other _ _ _ _ b_save id ty _ _ _ _ _ (PTree.gempty _ _) Hs_sb Hn1 Hl Ha) as (_ & Hub & Hoth).
        split; [eapply all4_star3_preserved_by_unchanged; [eapply Mem.unchanged_on_implies; [exact Hub | intros ? ? [-> _]; reflexivity] | exact HaX]
               | split; [eapply Mem.load_unchanged_on; [exact (Hoth b_sfn save_file._gCurrSaveFileNum Hs_fn Hn2) | intros ? _; reflexivity | exact HfnX]
               | split; [eapply Mem.load_unchanged_on; [exact (Hoth b_crs save_file._gCurrCourseNum Hs_cr Hn3) | intros ? _; reflexivity | exact HcrX] | repeat split; assumption]]].
      + assert (Hfi_u : forall v0, eval_expr (globalenv lp) empty_env le mx (Etempvar save_file._fileIndex tint) v0 -> v0 = Vint (Int.repr (fn_z - 1))) by
          (intros v0 Hv0; inv Hv0; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end]; lazymatch goal with E : le ! save_file._fileIndex = Some v0 |- _ => destruct (HfiL v0 E) as [-> | ->]; [| reflexivity] end; exfalso;
           inv Hl; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
           lazymatch goal with He : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv He; lazymatch goal with H2 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H2; [| cbn [typeof] in *; discriminate] end end;
           lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He; lazymatch goal with H2 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H2 end end;
           lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int _ _) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
           lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He; lazymatch goal with H2 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H2 end end;
           lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd (Efield _ _ _) _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
           lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._fileIndex _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
           lazymatch goal with E1 : le ! save_file._fileIndex = Some Vundef, E2 : le ! save_file._fileIndex = Some _ |- _ => rewrite E1 in E2; inv E2 end;
           lazymatch goal with Hs0 : sem_binary_operation _ Oadd ?vp _ Vundef _ _ = Some _ |- _ => cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int tint] in Hs0; rewrite ?obj_ptr64_false in Hs0; destruct vp; discriminate end).
        assert (Hci_u : forall v0, eval_expr (globalenv lp) empty_env le mx (Etempvar save_file._courseIndex tint) v0 -> v0 = Vint (Int.repr (crs_z - 1))) by
          (intros v0 Hv0; inv Hv0; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end]; lazymatch goal with E : le ! save_file._courseIndex = Some v0 |- _ => destruct (HciL v0 E) as [-> | ->]; [| reflexivity] end; exfalso;
           inv Hl; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
           lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._courseIndex _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
           lazymatch goal with E1 : le ! save_file._courseIndex = Some Vundef, E2 : le ! save_file._courseIndex = Some _ |- _ => rewrite E1 in E2; inv E2 end;
           lazymatch goal with Hs0 : sem_binary_operation _ Oadd ?vp _ Vundef _ _ = Some _ |- _ => cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int tint] in Hs0; rewrite ?obj_ptr64_false in Hs0; destruct vp; discriminate end).
        eapply ose_arr_elem_addr in Hl; [destruct Hl as (Hb0 & Ho & Hbf0); subst | exact Hce | exact Hs_sb | reflexivity | exact Hfi_u | lia | left; reflexivity | exact Hci_u | lia | exact (ex_intro _ sf (conj Hsf (conj Usf Hf_coins))) | lia].
        pose proof (ose_tuchar_store _ _ _ _ _ _ Ha) as Hst; rewrite Hb0, Ho in Hst.
        split; [eapply all4_star3_preserved_by_unchanged; [eapply Mem.store_unchanged_on; [exact Hst | intros o0 Ho0 [_ (f0 & c0 & Hf0 & Hc0 & ->)]; cbn [size_chunk] in Ho0; unfold jrb_star3_save_ofs in Ho0; lia] | exact HaX]
               | split; [rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact HfnX | left; exact Hne_sfn]
               | split; [rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact HcrX | left; exact Hne_cr] | repeat split; assumption]]].
    - clear Hex Hfc; intros le mx opt fn args tyf tyr cc vf fd vargs0 t0 my vres0 (HaX & HfnX & HcrX & Hsi & H10 & H9 & HfiL & HciL & HsfL) (Hopt & Hcall) Hcf Ha Hargs Hff Hfc0.
      assert (Hle_pres : forall le1, le1 = set_opttemp opt vres0 le ->
        le1 ! save_file._starIndex = Some (Vint (Int.repr star_z)) /\ (forall v, le1 ! save_file._t'10 = Some v -> v = Vundef \/ v = Vint (Int.repr fn_z)) /\
        (forall v, le1 ! save_file._t'9 = Some v -> v = Vundef \/ v = Vint (Int.repr crs_z)) /\ (forall v, le1 ! save_file._fileIndex = Some v -> v = Vundef \/ v = Vint (Int.repr (fn_z - 1))) /\
        (forall v, le1 ! save_file._courseIndex = Some v -> v = Vundef \/ v = Vint (Int.repr (crs_z - 1))) /\ (forall v, le1 ! save_file._starFlag = Some v -> v = Vundef \/ v = Vint (Int.shl (Int.repr 1) (Int.repr star_z)))).
      { intros le1 ->; destruct opt as [id |]; [destruct Hopt as (N1 & N2 & N3 & N4 & N5 & N6); cbn [set_opttemp]; repeat split;
          try (rewrite PTree.gso by (exact (not_eq_sym N1)); exact Hsi);
          intros v E; rewrite PTree.gso in E by (first [exact (not_eq_sym N2) | exact (not_eq_sym N3) | exact (not_eq_sym N4) | exact (not_eq_sym N5) | exact (not_eq_sym N6)]); auto | cbn [set_opttemp]; repeat split; assumption]. }
      pose proof (Hle_pres _ eq_refl) as (Hs' & H10' & H9' & Hfi' & Hci' & Hsf').
      destruct Hcall as [-> | [-> | [-> | [-> | [[-> ->] | [[-> (sh & ->)] | [-> ->]]]]]]].
      + pose proof (ose_call_resolve_lp Hr_gf Ha Hff) as ->; destruct (op_full70_12_getters_readonly lp save_file._save_file_get_flags _ _ _ _ _ _ H70 ltac:(unfold s70_12_getters; sb70_find) Hfc0) as [-> _]; repeat split; assumption.
      + pose proof (ose_call_resolve_lp Hr_gmc Ha Hff) as ->; destruct (op_full70_12_getters_readonly lp save_file._save_file_get_max_coin_score _ _ _ _ _ _ H70 ltac:(unfold s70_12_getters; sb70_find) Hfc0) as [-> _]; repeat split; assumption.
      + pose proof (ose_call_resolve_lp Hr_gcc Ha Hff) as ->; destruct (op_full70_12_getters_readonly lp save_file._save_file_get_course_coin_score _ _ _ _ _ _ H70 ltac:(unfold s70_12_getters; sb70_find) Hfc0) as [-> _]; repeat split; assumption.
      + pose proof (ose_call_resolve_lp Hr_gsf Ha Hff) as ->; destruct (op_full70_12_getters_readonly lp save_file._save_file_get_star_flags _ _ _ _ _ _ H70 ltac:(unfold s70_12_getters; sb70_find) Hfc0) as [-> _]; repeat split; assumption.
      + cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_tc Ha Hff) as ->.
        inv Hargs; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._fileIndex _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with E1 : le ! save_file._fileIndex = Some ?v1 |- _ => destruct (HfiL v1 E1) as [-> | ->] end; lazymatch goal with Hca : sem_cast _ _ tint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
          lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end; lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
        assert (Hinv0 : sf70_inv b_save b_sfm b_mm mx mx (fun _ => Byte.zero)) by (apply sf70_inv_refl; [exact (proj1 (all4_iff_spec_all4 b_save mx) HaX) | intros f0 c0 _ _; exact (Int.and_zero_l (Int.repr 4))]).
        destruct (op_full70_touch_coin_score_age lp b_save b_sfm b_mm mx mx my (fn_z - 1) _ t0 vres0 (fun _ => Byte.zero) H70 Hne_sfm Hne_mmm Hs_sb Hs_mm ltac:(lia) Hfc0 Hinv0) as [_ Hi'].
        split; [exact (proj2 (all4_iff_spec_all4 b_save my) (sfi_st _ _ _ _ _ _ Hi'))
               | split; [eapply Mem.load_unchanged_on; [exact (sfi_u _ _ _ _ _ _ Hi') | intros ? _; right; auto | exact HfnX]
               | split; [eapply Mem.load_unchanged_on; [exact (sfi_u _ _ _ _ _ _ Hi') | intros ? _; right; auto | exact HcrX] | repeat split; assumption]]].
      + cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_sf Ha Hff) as ->.
        inv Hargs; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
          lazymatch goal with Hc1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv Hc1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with Hc2 : eval_expr _ _ _ _ (Econst_int (Int.repr sh) _) _ |- _ => inv Hc2; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with Hs : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_shl, sem_shift, classify_shift in Hs; cbn in Hs; destruct (Int.ltu (Int.repr sh) Int.iwordsize); inv Hs end end;
          lazymatch goal with Hca : sem_cast _ _ tuint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end; lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
        destruct (op_full70_save_file_set_flags _ _ _ _ _ _ _ _ _ H70 Hs_sb Hs_fn HfnX Hfn_r Hfc0) as (_ & _ & Hpres & Hoth).
        split; [exact (Hpres HaX)
               | split; [eapply Mem.load_unchanged_on; [exact (Hoth _ _ Hs_fn ltac:(discriminate) ltac:(discriminate)) | intros ? _; reflexivity | exact HfnX]
               | split; [eapply Mem.load_unchanged_on; [exact (Hoth _ _ Hs_cr ltac:(discriminate) ltac:(discriminate)) | intros ? _; reflexivity | exact HcrX] | repeat split; assumption]]].
      + cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_ssf Ha Hff) as ->.
        inv Hargs; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._fileIndex _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with E1 : le ! save_file._fileIndex = Some ?v1 |- _ => destruct (HfiL v1 E1) as [-> | ->] end; lazymatch goal with Hca : sem_cast _ _ tint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
          lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ => inv Hl end;
          lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._courseIndex _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with E2 : le ! save_file._courseIndex = Some ?v2 |- _ => destruct (HciL v2 E2) as [-> | ->] end; lazymatch goal with Hca : sem_cast _ _ tint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
          lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
          lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._starFlag _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with E3 : le ! save_file._starFlag = Some ?v3 |- _ => destruct (HsfL v3 E3) as [-> | ->] end; lazymatch goal with Hca : sem_cast _ _ tuint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
          lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
        destruct (op_full70_save_file_set_star_flags _ _ _ (fn_z - 1) (crs_z - 1) (Int.shl (Int.repr 1) (Int.repr star_z)) _ _ _ H70 Hs_sb ltac:(lia) ltac:(lia)
                    (fun Hc2 => match Hsafe with or_introl Hne => ltac:(lia) | or_intror Hns => sb70_shl_bit2_zero star_z Hst_r Hns end) Hfc0) as (_ & Hpres & Hoth).
        split; [exact (Hpres HaX)
               | split; [eapply Mem.load_unchanged_on; [exact (Hoth _ _ Hs_fn ltac:(discriminate) ltac:(discriminate)) | intros ? _; reflexivity | exact HfnX]
               | split; [eapply Mem.load_unchanged_on; [exact (Hoth _ _ Hs_cr ltac:(discriminate) ltac:(discriminate)) | intros ? _; reflexivity | exact HcrX] | repeat split; assumption]]].
    - clear; cbn [fn_body save_file.f_save_file_collect_star_or_key stmt_ok ls_ok];
        repeat (first [apply conj | exact I | reflexivity | apply Pos.eqb_neq; reflexivity | intro E; exfalso; revert E; apply Pos.eqb_neq; reflexivity | intro E; subst; reflexivity
                      | left; eexists _, _; split; [reflexivity | repeat split; apply Pos.eqb_neq; reflexivity] | right; reflexivity | left; reflexivity | right; left; reflexivity
                      | right; right; left; reflexivity | right; right; right; left; reflexivity | right; right; right; right; left; split; reflexivity
                      | right; right; right; right; right; left; split; [reflexivity | eexists; reflexivity] | right; right; right; right; right; right; split; reflexivity]).
    - split; [exact Hall | split; [exact Hfn | split; [exact Hcr | split; [reflexivity | repeat split; intros v E; cbn in E; injection E as <-; left; reflexivity]]]]. }
  exact (proj1 Hinv).
Qed.

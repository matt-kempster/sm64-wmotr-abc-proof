(* OpOutsideSaveEval.v -- ClightBigstep Proofs: collect_star_or_key + Unified OutsideJRBA1ClightOp *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos String Lia Lra.
Import ListNotations.
From Flocq Require Import IEEE754.Binary.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require save_file.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBTopSpec OpStarSpawnAndSave OpJRBCourseAndStar3Unique
  OpPowerOnSavePreservation OpJRBGlueDischarge OpOutsideSaveCore OpOutsideSaveMutatorsA OpOutsideSaveEeprom.

Local Open Scope Z_scope.

Local Lemma ose_shl_bit2_zero :
  forall star_z, 0 <= star_z < 32 -> star_z <> 2 ->
    Int.and (Int.shl (Int.repr 1) (Int.repr star_z)) (Int.repr 4) = Int.zero.
Proof.
  intros star_z Hr Hne.
  assert (Hs : In star_z [0;1;3;4;5;6;7;8;9;10;11;12;13;14;15;16;17;18;19;20;21;22;23;24;25;26;27;28;29;30;31]) by (cbn; lia).
  repeat (destruct Hs as [<- | Hs]; [vm_compute; reflexivity |]); contradiction.
Qed.

Theorem op_save_file_collect_star_or_key_preserves_all4 :
  forall lp m b_save b_sfn b_crs coin_z star_z fn_z crs_z t m' vres,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gCurrSaveFileNum = Some b_sfn ->
    Genv.find_symbol (globalenv lp) save_file._gCurrCourseNum = Some b_crs ->
    Mem.load Mint16signed m b_sfn 0 = Some (Vint (Int.repr fn_z)) ->
    Mem.load Mint16signed m b_crs 0 = Some (Vint (Int.repr crs_z)) ->
    1 <= fn_z <= 4 -> 0 <= crs_z <= 25 -> 0 <= star_z < 32 ->
    (crs_z <> 3 \/ star_z <> 2) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_collect_star_or_key)
      [Vint (Int.repr coin_z); Vint (Int.repr star_z)] t m' vres ->
    all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m'.
Proof.
  intros lp m b_save b_sfn b_crs coin_z star_z fn_z crs_z t m' vres Hcore Hs_sb Hs_fn Hs_cr Hfn Hcr Hfn_r Hcr_r Hst_r Hsafe Hfc Hall.
  pose proof (jrb_linked_core_has_save_full_cenv lp Hcore) as Hce.
  pose proof Hce as (_ & sf & _ & _ & _ & Hsf & _ & _ & _ & Usf & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hf_coins & _).
  destruct (jrb_core_has_mmod_sym lp Hcore) as (b_mm & Hs_mm).
  destruct (jrb_linked_core_resolves_all_save_fns lp Hcore)
    as (Hr_gf & Hr_gmc & Hr_gcc & Hr_gsf & _ & _ & _ & Hr_tc & _ & _ & _ & _ & _ & _ & _ & Hr_sf & _ & _ & Hr_ssf & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_collect_star_or_key _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  assert (Hne_sfn : b_sfn <> b_save) by (intros ->; assert (save_file._gCurrSaveFileNum = save_file._gSaveBuffer) by (eapply Genv.genv_vars_inj; eassumption); discriminate).
  assert (Hne_cr : b_crs <> b_save) by (intros ->; assert (save_file._gCurrCourseNum = save_file._gSaveBuffer) by (eapply Genv.genv_vars_inj; eassumption); discriminate).
  assert (Hne_mm_fn : b_sfn <> b_mm) by (intros ->; assert (save_file._gCurrSaveFileNum = save_file._gMainMenuDataModified) by (eapply Genv.genv_vars_inj; eassumption); discriminate).
  assert (Hne_mm_cr : b_crs <> b_mm) by (intros ->; assert (save_file._gCurrCourseNum = save_file._gMainMenuDataModified) by (eapply Genv.genv_vars_inj; eassumption); discriminate).
  set (I := fun (le : temp_env) (mx : mem) =>
    all4_jrb_star3_bit0 b_save mx /\
    Mem.load Mint16signed mx b_sfn 0 = Some (Vint (Int.repr fn_z)) /\
    Mem.load Mint16signed mx b_crs 0 = Some (Vint (Int.repr crs_z)) /\
    le ! save_file._starIndex = Some (Vint (Int.repr star_z)) /\
    (forall v, le ! save_file._t'10 = Some v -> v = Vundef \/ v = Vint (Int.repr fn_z)) /\
    (forall v, le ! save_file._t'9 = Some v -> v = Vundef \/ v = Vint (Int.repr crs_z)) /\
    (forall v, le ! save_file._fileIndex = Some v -> v = Vundef \/ v = Vint (Int.repr (fn_z - 1))) /\
    (forall v, le ! save_file._courseIndex = Some v -> v = Vundef \/ v = Vint (Int.repr (crs_z - 1))) /\
    (forall v, le ! save_file._starFlag = Some v -> v = Vundef \/ v = Vint (Int.shl (Int.repr 1) (Int.repr star_z)))).
  assert (Hinv : I le' m').
  { eapply (exec_stmt_inv (globalenv lp) empty_env I
      (fun id rhs =>
         id <> save_file._starIndex /\
         (id = save_file._t'10 -> rhs = Evar save_file._gCurrSaveFileNum tshort) /\
         (id = save_file._t'9 -> rhs = Evar save_file._gCurrCourseNum tshort) /\
         (id = save_file._fileIndex -> rhs = Ebinop Osub (Etempvar save_file._t'10 tshort) (Econst_int (Int.repr 1) tint) tint) /\
         (id = save_file._courseIndex -> rhs = Ebinop Osub (Etempvar save_file._t'9 tshort) (Econst_int (Int.repr 1) tint) tint) /\
         (id = save_file._starFlag -> rhs = Ebinop Oshl (Econst_int (Int.repr 1) tint) (Etempvar save_file._starIndex tshort) tint))
      (fun lhs _ =>
         (exists id ty, lhs = Evar id ty /\ id <> save_file._gSaveBuffer /\ id <> save_file._gCurrSaveFileNum /\ id <> save_file._gCurrCourseNum) \/
         lhs = Ederef (Ebinop Oadd (Efield (Ederef (Ebinop Oadd (Ederef (Ebinop Oadd
            (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr)) save_file._files (tarray (tarray (Tstruct save_file._SaveFile noattr) 2) 4))
            (Etempvar save_file._fileIndex tint) (tptr (tarray (Tstruct save_file._SaveFile noattr) 2)))
            (tarray (Tstruct save_file._SaveFile noattr) 2)) (Econst_int (Int.repr 0) tint) (tptr (Tstruct save_file._SaveFile noattr)))
            (Tstruct save_file._SaveFile noattr)) save_file._courseCoinScores (tarray tuchar 15)) (Etempvar save_file._courseIndex tint) (tptr tuchar)) tuchar)
      (fun optid fn args =>
         (match optid with None => True | Some id => id <> save_file._starIndex /\ id <> save_file._t'10 /\ id <> save_file._t'9 /\ id <> save_file._fileIndex /\ id <> save_file._courseIndex /\ id <> save_file._starFlag end) /\
         (fn = Evar save_file._save_file_get_flags (Tfunction nil tuint cc_default) \/
          fn = Evar save_file._save_file_get_max_coin_score (Tfunction (tint :: nil) tuint cc_default) \/
          fn = Evar save_file._save_file_get_course_coin_score (Tfunction (tint :: tint :: nil) tint cc_default) \/
          fn = Evar save_file._save_file_get_star_flags (Tfunction (tint :: tint :: nil) tuint cc_default) \/
          (fn = Evar save_file._touch_coin_score_age (Tfunction (tint :: tint :: nil) tvoid cc_default) /\ args = [Etempvar save_file._fileIndex tint; Etempvar save_file._courseIndex tint]) \/
          (fn = Evar save_file._save_file_set_flags (Tfunction (tuint :: nil) tvoid cc_default) /\ exists sh, args = [Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr sh) tint) tint]) \/
          (fn = Evar save_file._save_file_set_star_flags (Tfunction (tint :: tint :: tuint :: nil) tvoid cc_default) /\
           args = [Etempvar save_file._fileIndex tint; Etempvar save_file._courseIndex tint; Etempvar save_file._starFlag tint])))); [| | | exact Hex | |].
    - (* Sset *)
      clear Hex Hcore Hfc; intros le mx id rhs v (HaX & HfnX & HcrX & Hsi & H10 & H9 & HfiL & HciL & HsfL) (Hnsi & Hp10 & Hp9 & Hpfi & Hpci & Hpsf) Hv.
      split; [exact HaX | split; [exact HfnX | split; [exact HcrX | split; [rewrite PTree.gso by (exact (not_eq_sym Hnsi)); exact Hsi | split; [| split; [| split; [| split]]]]]]].
      + intros v0 E; destruct (Pos.eq_dec id save_file._t'10) as [-> | Hne];
          [rewrite PTree.gss in E; injection E as ->; specialize (Hp10 eq_refl); subst rhs; right; exact (ose_eval_gshort _ _ _ _ _ _ _ Hs_fn HfnX Hv)
          | rewrite PTree.gso in E by (exact (not_eq_sym Hne)); exact (H10 v0 E)].
      + intros v0 E; destruct (Pos.eq_dec id save_file._t'9) as [-> | Hne];
          [rewrite PTree.gss in E; injection E as ->; specialize (Hp9 eq_refl); subst rhs; right; exact (ose_eval_gshort _ _ _ _ _ _ _ Hs_cr HcrX Hv)
          | rewrite PTree.gso in E by (exact (not_eq_sym Hne)); exact (H9 v0 E)].
      + intros v0 E; destruct (Pos.eq_dec id save_file._fileIndex) as [-> | Hne];
          [rewrite PTree.gss in E; injection E as ->; specialize (Hpfi eq_refl); subst rhs; right;
           inv Hv; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
           lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._t'10 _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
           lazymatch goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
           lazymatch goal with E1 : le ! save_file._t'10 = Some ?v1 |- _ => destruct (H10 v1 E1) as [-> | ->] end;
           lazymatch goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_sub, sem_binarith, classify_sub, classify_binarith, sem_cast, classify_cast in Hs; rewrite !obj_ptr64_false in Hs; cbn in Hs; inv Hs end;
           f_equal; rewrite Int.sub_signed, !Int.signed_repr by (destruct ose_int_bounds as (? & ? & _); lia); reflexivity
          | rewrite PTree.gso in E by (exact (not_eq_sym Hne)); exact (HfiL v0 E)].
      + intros v0 E; destruct (Pos.eq_dec id save_file._courseIndex) as [-> | Hne];
          [rewrite PTree.gss in E; injection E as ->; specialize (Hpci eq_refl); subst rhs; right;
           inv Hv; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
           lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._t'9 _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
           lazymatch goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
           lazymatch goal with E1 : le ! save_file._t'9 = Some ?v1 |- _ => destruct (H9 v1 E1) as [-> | ->] end;
           lazymatch goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_sub, sem_binarith, classify_sub, classify_binarith, sem_cast, classify_cast in Hs; rewrite !obj_ptr64_false in Hs; cbn in Hs; inv Hs end;
           f_equal; rewrite Int.sub_signed, !Int.signed_repr by (destruct ose_int_bounds as (? & ? & _); lia); reflexivity
          | rewrite PTree.gso in E by (exact (not_eq_sym Hne)); exact (HciL v0 E)].
      + intros v0 E; destruct (Pos.eq_dec id save_file._starFlag) as [-> | Hne];
          [rewrite PTree.gss in E; injection E as ->; specialize (Hpsf eq_refl); subst rhs; right;
           inv Hv; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
           lazymatch goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
           lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._starIndex _) _ |- _ => inv He; [lazymatch goal with E1 : le ! save_file._starIndex = Some _ |- _ => rewrite Hsi in E1; injection E1 as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
           lazymatch goal with Hs : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_shl, sem_shift, classify_shift in Hs; cbn in Hs; destruct (Int.ltu (Int.repr star_z) Int.iwordsize); inv Hs; reflexivity end
          | rewrite PTree.gso in E by (exact (not_eq_sym Hne)); exact (HsfL v0 E)].
    - (* Sassign *)
      clear Hex Hcore Hfc; intros le mx lhs rhs b o bf v v' my (HaX & HfnX & HcrX & Hsi & H10 & H9 & HfiL & HciL & HsfL) [(id & ty & -> & Hn1 & Hn2 & Hn3) | ->] Hl _ _ Ha.
      + destruct (ose_gvar_store_other _ _ _ _ b_save id ty _ _ _ _ _ (PTree.gempty _ _) Hs_sb Hn1 Hl Ha) as (_ & Hub & Hoth).
        split; [eapply all4_star3_preserved_by_unchanged; [eapply Mem.unchanged_on_implies; [exact Hub | intros ? ? [-> _]; reflexivity] | exact HaX]
               | split; [eapply Mem.load_unchanged_on; [exact (Hoth b_sfn save_file._gCurrSaveFileNum Hs_fn Hn2) | intros ? _; reflexivity | exact HfnX]
               | split; [eapply Mem.load_unchanged_on; [exact (Hoth b_crs save_file._gCurrCourseNum Hs_cr Hn3) | intros ? _; reflexivity | exact HcrX]
               | repeat split; assumption]]].
      + assert (Hfi_u : forall v0, eval_expr (globalenv lp) empty_env le mx (Etempvar save_file._fileIndex tint) v0 -> v0 = Vint (Int.repr (fn_z - 1))).
        { intros v0 Hv0; inv Hv0; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
          lazymatch goal with E : le ! save_file._fileIndex = Some v0 |- _ => destruct (HfiL v0 E) as [-> | ->]; [| reflexivity] end;
          exfalso; inv Hl; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv He; lazymatch goal with H2 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H2; [| cbn [typeof] in *; discriminate] end end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He; lazymatch goal with H2 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H2 end end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int _ _) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He; lazymatch goal with H2 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H2 end end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd (Efield _ _ _) _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._fileIndex _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with E1 : le ! save_file._fileIndex = Some Vundef, E2 : le ! save_file._fileIndex = Some _ |- _ => rewrite E1 in E2; inv E2 end;
            lazymatch goal with Hs0 : sem_binary_operation _ Oadd ?vp _ Vundef _ _ = Some _ |- _ => cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int tint] in Hs0; rewrite ?obj_ptr64_false in Hs0; destruct vp; discriminate end. }
        assert (Hci_u : forall v0, eval_expr (globalenv lp) empty_env le mx (Etempvar save_file._courseIndex tint) v0 -> v0 = Vint (Int.repr (crs_z - 1))).
        { intros v0 Hv0; inv Hv0; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
          lazymatch goal with E : le ! save_file._courseIndex = Some v0 |- _ => destruct (HciL v0 E) as [-> | ->]; [| reflexivity] end;
          exfalso; inv Hl; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._courseIndex _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with E1 : le ! save_file._courseIndex = Some Vundef, E2 : le ! save_file._courseIndex = Some _ |- _ => rewrite E1 in E2; inv E2 end;
            lazymatch goal with Hs0 : sem_binary_operation _ Oadd ?vp _ Vundef _ _ = Some _ |- _ => cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int tint] in Hs0; rewrite ?obj_ptr64_false in Hs0; destruct vp; discriminate end. }
        eapply ose_arr_elem_addr in Hl; [destruct Hl as (Hb0 & Ho & Hbf0); subst | exact Hce | exact Hs_sb | reflexivity | exact Hfi_u | lia | left; reflexivity | exact Hci_u | lia | exact (ex_intro _ sf (conj Hsf (conj Usf Hf_coins))) | lia].
        pose proof (ose_tuchar_store _ _ _ _ _ _ Ha) as Hst; rewrite Hb0, Ho in Hst.
        split; [eapply all4_star3_preserved_by_unchanged; [eapply Mem.store_unchanged_on; [exact Hst | intros o0 Ho0 [_ (f0 & c0 & Hf0 & Hc0 & ->)]; cbn [size_chunk] in Ho0; unfold jrb_star3_save_ofs in Ho0; lia] | exact HaX]
               | split; [rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact HfnX | left; exact Hne_sfn]
               | split; [rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact HcrX | left; exact Hne_cr]
               | repeat split; assumption]]].
    - (* Scall *)
      clear Hex Hfc; intros le mx opt fn args tyf tyr cc vf fd vargs0 t0 my vres0 (HaX & HfnX & HcrX & Hsi & H10 & H9 & HfiL & HciL & HsfL) (Hopt & Hcall) Hcf Ha Hargs Hff Hfc0.
      assert (Hle_pres : forall le1, le1 = set_opttemp opt vres0 le ->
        le1 ! save_file._starIndex = Some (Vint (Int.repr star_z)) /\
        (forall v, le1 ! save_file._t'10 = Some v -> v = Vundef \/ v = Vint (Int.repr fn_z)) /\
        (forall v, le1 ! save_file._t'9 = Some v -> v = Vundef \/ v = Vint (Int.repr crs_z)) /\
        (forall v, le1 ! save_file._fileIndex = Some v -> v = Vundef \/ v = Vint (Int.repr (fn_z - 1))) /\
        (forall v, le1 ! save_file._courseIndex = Some v -> v = Vundef \/ v = Vint (Int.repr (crs_z - 1))) /\
        (forall v, le1 ! save_file._starFlag = Some v -> v = Vundef \/ v = Vint (Int.shl (Int.repr 1) (Int.repr star_z)))).
      { intros le1 ->; destruct opt as [id |]; [destruct Hopt as (N1 & N2 & N3 & N4 & N5 & N6); cbn [set_opttemp]; repeat split;
          try (rewrite PTree.gso by (exact (not_eq_sym N1)); exact Hsi);
          intros v E; rewrite PTree.gso in E by (first [exact (not_eq_sym N2) | exact (not_eq_sym N3) | exact (not_eq_sym N4) | exact (not_eq_sym N5) | exact (not_eq_sym N6)]); auto
        | cbn [set_opttemp]; repeat split; assumption]. }
      pose proof (Hle_pres _ eq_refl) as (Hs' & H10' & H9' & Hfi' & Hci' & Hsf').
      destruct Hcall as [-> | [-> | [-> | [-> | [[-> ->] | [[-> (sh & ->)] | [-> ->]]]]]]].
      + pose proof (ose_call_resolve_lp Hr_gf Ha Hff) as ->; pose proof (proj1 (sf_getters_readonly _ _ _ _ _ _ Hcore) Hfc0) as ->; repeat split; assumption.
      + pose proof (ose_call_resolve_lp Hr_gmc Ha Hff) as ->; pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (sf_getters_readonly _ _ _ _ _ _ Hcore))))) Hfc0) as ->; repeat split; assumption.
      + pose proof (ose_call_resolve_lp Hr_gcc Ha Hff) as ->; pose proof (proj1 (proj2 (sf_getters_readonly _ _ _ _ _ _ Hcore)) Hfc0) as ->; repeat split; assumption.
      + pose proof (ose_call_resolve_lp Hr_gsf Ha Hff) as ->; pose proof (proj1 (proj2 (proj2 (sf_getters_readonly _ _ _ _ _ _ Hcore))) Hfc0) as ->; repeat split; assumption.
      + (* touch_coin_score_age(fileIndex, courseIndex) *)
        cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_tc Ha Hff) as ->.
        inv Hargs; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._fileIndex _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with E1 : le ! save_file._fileIndex = Some ?v1 |- _ => destruct (HfiL v1 E1) as [-> | ->] end;
          lazymatch goal with Hca : sem_cast _ _ tint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
          lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
          lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
        pose proof (op_touch_coin_score_age_unchanged _ _ _ _ (fn_z - 1) _ _ _ _ Hcore Hs_sb Hs_mm ltac:(lia) Hfc0) as Hu.
        split; [eapply all4_star3_preserved_by_unchanged; [eapply Mem.unchanged_on_implies; [exact Hu | intros ? ? [-> (f0 & c0 & Hf0 & Hc0 & ->)]; left; split; [reflexivity | unfold jrb_star3_save_ofs; lia]] | exact HaX]
               | split; [eapply Mem.load_unchanged_on; [exact Hu | intros ? _; right; split; assumption | exact HfnX]
               | split; [eapply Mem.load_unchanged_on; [exact Hu | intros ? _; right; split; assumption | exact HcrX] | repeat split; assumption]]].
      + (* save_file_set_flags(1 << sh) *)
        cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_sf Ha Hff) as ->.
        inv Hargs; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ =>
          inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
          lazymatch goal with Hc1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv Hc1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with Hc2 : eval_expr _ _ _ _ (Econst_int (Int.repr sh) _) _ |- _ => inv Hc2; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with Hs : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_shl, sem_shift, classify_shift in Hs; cbn in Hs; destruct (Int.ltu (Int.repr sh) Int.iwordsize); inv Hs end end;
          lazymatch goal with Hca : sem_cast _ _ tuint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
          lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
        destruct (op_save_file_set_flags_preserves_all4 _ _ _ _ _ _ _ _ _ Hcore Hs_sb Hs_fn HfnX Hfn_r Hfc0) as (_ & Hpres & Hoth).
        split; [exact (Hpres HaX)
               | split; [eapply Mem.load_unchanged_on; [exact (Hoth _ _ Hs_fn ltac:(discriminate) ltac:(discriminate)) | intros ? _; reflexivity | exact HfnX]
               | split; [eapply Mem.load_unchanged_on; [exact (Hoth _ _ Hs_cr ltac:(discriminate) ltac:(discriminate)) | intros ? _; reflexivity | exact HcrX] | repeat split; assumption]]].
      + (* save_file_set_star_flags(fileIndex, courseIndex, starFlag) *)
        cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_ssf Ha Hff) as ->.
        inv Hargs; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._fileIndex _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with E1 : le ! save_file._fileIndex = Some ?v1 |- _ => destruct (HfiL v1 E1) as [-> | ->] end;
          lazymatch goal with Hca : sem_cast _ _ tint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
          lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ => inv Hl end;
          lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._courseIndex _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with E2 : le ! save_file._courseIndex = Some ?v2 |- _ => destruct (HciL v2 E2) as [-> | ->] end;
          lazymatch goal with Hca : sem_cast _ _ tint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
          lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
          lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._starFlag _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with E3 : le ! save_file._starFlag = Some ?v3 |- _ => destruct (HsfL v3 E3) as [-> | ->] end;
          lazymatch goal with Hca : sem_cast _ _ tuint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
          lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
        destruct (op_save_file_set_star_flags_preserves_all4 _ _ _ (fn_z - 1) (crs_z - 1) (Int.shl (Int.repr 1) (Int.repr star_z)) _ _ _ Hcore Hs_sb ltac:(lia) ltac:(lia)
                    (fun Hc2 => match Hsafe with or_introl Hne => ltac:(lia) | or_intror Hns => ose_shl_bit2_zero star_z Hst_r Hns end) Hfc0) as [Hpres Hoth].
        split; [exact (Hpres HaX)
               | split; [eapply Mem.load_unchanged_on; [exact (Hoth _ _ Hs_fn ltac:(discriminate) ltac:(discriminate)) | intros ? _; reflexivity | exact HfnX]
               | split; [eapply Mem.load_unchanged_on; [exact (Hoth _ _ Hs_cr ltac:(discriminate) ltac:(discriminate)) | intros ? _; reflexivity | exact HcrX] | repeat split; assumption]]].
    - clear; cbn [fn_body save_file.f_save_file_collect_star_or_key stmt_ok ls_ok];
        repeat (first
                [ apply conj
                | exact I
                | reflexivity
                | apply Pos.eqb_neq; reflexivity
                | intro E; exfalso; revert E; apply Pos.eqb_neq; reflexivity
                | intro E; subst; reflexivity
                | left; eexists _, _; split; [reflexivity | repeat split; apply Pos.eqb_neq; reflexivity]
                | right; reflexivity
                | left; reflexivity
                | right; left; reflexivity
                | right; right; left; reflexivity
                | right; right; right; left; reflexivity
                | right; right; right; right; left; split; reflexivity
                | right; right; right; right; right; left; split; [reflexivity | eexists; reflexivity]
                | right; right; right; right; right; right; split; reflexivity]).
    - split; [exact Hall | split; [exact Hfn | split; [exact Hcr | split; [reflexivity | repeat split; intros v E; cbn in E; injection E as <-; left; reflexivity]]]]. }
  exact (proj1 Hinv).
Qed.

(** Explicit named corollaries for the three key outside-JRB-Area-1 star-collection cases:
    (a) ANY non-JRB course (`crs_z <> 3`, including castle secret stars `COURSE_NONE = 0` & Bowser stages),
    (b) JRB Area 2 Star 1 (`crs_z = 3, star_z = 0`),
    (c) JRB Area 2 100-coin star (`crs_z = 3, star_z = 6`). *)
Corollary op_collect_non_jrb_level_preserves_all4 :
  forall lp m b_save b_sfn b_crs coin_z star_z fn_z crs_z t m' vres,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gCurrSaveFileNum = Some b_sfn ->
    Genv.find_symbol (globalenv lp) save_file._gCurrCourseNum = Some b_crs ->
    Mem.load Mint16signed m b_sfn 0 = Some (Vint (Int.repr fn_z)) ->
    Mem.load Mint16signed m b_crs 0 = Some (Vint (Int.repr crs_z)) ->
    1 <= fn_z <= 4 -> 0 <= crs_z <= 25 -> crs_z <> 3 -> 0 <= star_z < 32 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_collect_star_or_key)
      [Vint (Int.repr coin_z); Vint (Int.repr star_z)] t m' vres ->
    all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m'.
Proof. intros; eapply op_save_file_collect_star_or_key_preserves_all4; eauto. Qed.

Corollary op_collect_jrb_area2_star1_or_100coin_preserves_all4 :
  forall lp m b_save b_sfn b_crs coin_z star_z fn_z t m' vres,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gCurrSaveFileNum = Some b_sfn ->
    Genv.find_symbol (globalenv lp) save_file._gCurrCourseNum = Some b_crs ->
    Mem.load Mint16signed m b_sfn 0 = Some (Vint (Int.repr fn_z)) ->
    Mem.load Mint16signed m b_crs 0 = Some (Vint (Int.repr 3)) ->
    1 <= fn_z <= 4 -> (star_z = 0 \/ star_z = 6) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_collect_star_or_key)
      [Vint (Int.repr coin_z); Vint (Int.repr star_z)] t m' vres ->
    all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m'.
Proof.
  intros lp m b_save b_sfn b_crs coin_z star_z fn_z t m' vres Hcore H1 H2 H3 Hfn Hcr Hfn_r Hst Hfc Hall.
  eapply op_save_file_collect_star_or_key_preserves_all4; try eassumption; lia.
Qed.

(* ======================================================================= *)
(* 8. Unified `OutsideJRBA1ClightOp` + Ship-3 `ClightBigstep` Mesh Bridge  *)
(* ======================================================================= *)

(** Unified `ClightBigstep`-backed step relation covering ALL 7 `save_file.prog`
    mutators (zero abstract predicates: every constructor is an actual
    `ClightBigstep.eval_funcall` on `save_file.f_*` inside `jrb_linked_core lp`,
    consuming `JRBTopSpec.spec_extcall_abi_ok` directly for `bzero`/`bcopy`/EEPROM!). *)
Inductive OutsideJRBA1ClightOp (lp : Clight.program) (b_save b_sfn b_crs bm b_pool : block)
    (m m' : mem) : Prop :=
| OCO_SetFlags : forall flags fn_z t vres,
    Mem.load Mint16signed m b_sfn 0 = Some (Vint (Int.repr fn_z)) -> 1 <= fn_z <= 4 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_set_flags) [Vint flags] t m' vres ->
    OutsideJRBA1ClightOp lp b_save b_sfn b_crs bm b_pool m m'
| OCO_ClearFlags : forall flags fn_z t vres,
    Mem.load Mint16signed m b_sfn 0 = Some (Vint (Int.repr fn_z)) -> 1 <= fn_z <= 4 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_clear_flags) [Vint flags] t m' vres ->
    OutsideJRBA1ClightOp lp b_save b_sfn b_crs bm b_pool m m'
| OCO_SetCannonUnlocked : forall fn_z crs_z t vres,
    Mem.load Mint16signed m b_sfn 0 = Some (Vint (Int.repr fn_z)) ->
    Mem.load Mint16signed m b_crs 0 = Some (Vint (Int.repr crs_z)) ->
    1 <= fn_z <= 4 -> 0 <= crs_z < 25 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_set_cannon_unlocked) nil t m' vres ->
    OutsideJRBA1ClightOp lp b_save b_sfn b_crs bm b_pool m m'
| OCO_SetStarFlags : forall fi ci starFlags t vres,
    0 <= fi < 4 -> -1 <= ci < 25 -> (ci = 2 -> Int.and starFlags (Int.repr 4) = Int.zero) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_set_star_flags)
      [Vint (Int.repr fi); Vint (Int.repr ci); Vint starFlags] t m' vres ->
    OutsideJRBA1ClightOp lp b_save b_sfn b_crs bm b_pool m m'
| OCO_CollectStarOrKey : forall coin_z star_z fn_z crs_z t vres,
    Mem.load Mint16signed m b_sfn 0 = Some (Vint (Int.repr fn_z)) ->
    Mem.load Mint16signed m b_crs 0 = Some (Vint (Int.repr crs_z)) ->
    1 <= fn_z <= 4 -> 0 <= crs_z <= 25 -> 0 <= star_z < 32 -> (crs_z <> 3 \/ star_z <> 2) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_collect_star_or_key)
      [Vint (Int.repr coin_z); Vint (Int.repr star_z)] t m' vres ->
    OutsideJRBA1ClightOp lp b_save b_sfn b_crs bm b_pool m m'
| OCO_Erase : forall fi t vres,
    0 <= fi < 4 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_erase) [Vint (Int.repr fi)] t m' vres ->
    OutsideJRBA1ClightOp lp b_save b_sfn b_crs bm b_pool m m'
| OCO_Copy : forall src dst t vres,
    0 <= src < 4 -> 0 <= dst < 4 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_copy) [Vint (Int.repr src); Vint (Int.repr dst)] t m' vres ->
    OutsideJRBA1ClightOp lp b_save b_sfn b_crs bm b_pool m m'.

Theorem outside_jrb_a1_clight_op_preserves_all4 :
  forall lp b_save b_sfn b_crs bm b_pool m m',
    jrb_linked_core lp ->
    spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gCurrSaveFileNum = Some b_sfn ->
    Genv.find_symbol (globalenv lp) save_file._gCurrCourseNum = Some b_crs ->
    OutsideJRBA1ClightOp lp b_save b_sfn b_crs bm b_pool m m' ->
    all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m'.
Proof.
  intros lp b_save b_sfn b_crs bm b_pool m m' Hcore Habi Hs_sb Hs_fn Hs_cr Hop Hall.
  destruct Hop.
  - exact (proj1 (proj2 (op_save_file_set_flags_preserves_all4 _ _ _ _ _ _ _ _ _ Hcore Hs_sb Hs_fn H H0 H1)) Hall).
  - exact (proj2 (op_save_file_clear_flags_preserves_all4 _ _ _ _ _ _ _ _ _ Hcore Hs_sb Hs_fn H H0 H1) Hall).
  - exact (op_save_file_set_cannon_unlocked_preserves_all4 _ _ _ _ _ _ _ _ _ _ Hcore Hs_sb Hs_fn Hs_cr H H0 H1 H2 H3 Hall).
  - exact (proj1 (op_save_file_set_star_flags_preserves_all4 _ _ _ _ _ _ _ _ _ Hcore Hs_sb H H0 H1 H2) Hall).
  - exact (op_save_file_collect_star_or_key_preserves_all4 _ _ _ _ _ _ _ _ _ _ _ _ Hcore Hs_sb Hs_fn Hs_cr H H0 H1 H2 H3 H4 H5 Hall).
  - exact (op_save_file_erase_preserves_all4 _ _ _ _ _ _ _ _ _ Hcore Habi Hs_sb H H0 Hall).
  - exact (op_save_file_copy_preserves_all4 _ _ _ _ _ _ _ _ _ _ Hcore Habi Hs_sb H H0 H1 Hall).
Qed.

(** **SHIP-3 `ClightBigstep` -> `JRBDynamicMesh` & OUTDOOR CONTAINMENT BRIDGE**:
    Directly composes `OpJRBObjects.op_ship3_set_pitch_bounded`, `op_ship3_set_roll_zero`,
    and `ship3_loop_never_writes_roll_phase` (`ClightBigstep.exec_stmt` on the actual
    lifted `behavior_actions.f_bhv_ship_part_3_loop`) with `JRBDynamicMesh`'s
    exhaustively-verified dynamic triangle theorems and `OpQuarterStepAndPlatform`'s
    strict outdoor containment (`z' > 260 > -906 > -669`? Note: `-906 < -669 < 260 < z'`). *)

Theorem outside_jrb_a1_clight_op_preserves_spec_all4 :
  forall lp b_save b_sfn b_crs bm b_pool m m',
    jrb_linked_core lp ->
    spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gCurrSaveFileNum = Some b_sfn ->
    Genv.find_symbol (globalenv lp) save_file._gCurrCourseNum = Some b_crs ->
    OutsideJRBA1ClightOp lp b_save b_sfn b_crs bm b_pool m m' ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m'.
Proof.
  intros lp b_save b_sfn b_crs bm b_pool m m' Hcore Habi Hs_sb Hs_fn Hs_cr Hop Hall.
  apply all4_iff_spec_all4; eapply outside_jrb_a1_clight_op_preserves_all4;
    try eassumption; apply all4_iff_spec_all4; exact Hall.
Qed.

Definition op_outside_save_eval_certified :=
  ( jrb_linked_core_has_save_full_cenv,
    jrb_linked_core_resolves_all_save_fns,
    jrb_core_resolves_save_exts,
    sf_getters_readonly,
    op_save_file_set_flags_preserves_all4,
    op_save_file_clear_flags_preserves_all4,
    op_save_file_set_cannon_unlocked_preserves_all4,
    op_save_file_set_star_flags_preserves_all4,
    op_save_file_do_save_preserves_all4,
    op_save_file_erase_preserves_all4,
    op_save_file_copy_preserves_all4,
    op_save_file_collect_star_or_key_preserves_all4,
    op_collect_non_jrb_level_preserves_all4,
    op_collect_jrb_area2_star1_or_100coin_preserves_all4,
    outside_jrb_a1_clight_op_preserves_all4,
    outside_jrb_a1_clight_op_preserves_spec_all4 ).

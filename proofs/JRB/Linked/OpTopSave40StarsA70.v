(* ======================================================================= *)
(* OpTopSave40StarsA70.v -- 70-TU `jrb_linked_full_70` Proofs for          *)
(* `save_file_set_cannon_unlocked` & `save_file_set_star_flags` (`t = E0`).*)
(* ZERO `Admitted`, ZERO custom axioms, <= 290 lines.                      *)
(* ======================================================================= *)
From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require save_file.
From SM64.Proofs.Linked Require Import
  JRBLinkFull OpJRBGlueDischarge OpOutsideSaveCore OpSaveFileRestA
  OpSaveFileComplete40 OpTopSave40NoBlk70 OpTopSave40Pure70.
Local Open Scope Z_scope.

Local Ltac sa70_find := repeat lazymatch goal with |- In (?i, _) ((?i, _) :: _) => left; reflexivity | |- In _ (_ :: _) => right end.

Local Lemma sa70_vundef_sub_absurd :
  forall ge le m id b o bf, le ! id = Some Vundef ->
    ~ eval_lvalue ge empty_env le m
        (Efield (Ederef (Ebinop Oadd (Ederef (Ebinop Oadd
          (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr))
            save_file._files (tarray (tarray (Tstruct save_file._SaveFile noattr) 2) 4))
          (Ebinop Osub (Etempvar id tshort) (Econst_int (Int.repr 1) tint) tint) (tptr (tarray (Tstruct save_file._SaveFile noattr) 2)))
          (tarray (Tstruct save_file._SaveFile noattr) 2)) (Econst_int (Int.repr 0) tint) (tptr (Tstruct save_file._SaveFile noattr)))
          (Tstruct save_file._SaveFile noattr)) save_file._flags tuint) b o bf.
Proof.
  intros ge le m id b o bf Hu Hl; inv Hl; [| cbn [typeof] in *; discriminate];
    lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He; lazymatch goal with H2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv H2 end end;
    lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int _ _) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He; lazymatch goal with H2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv H2 end end;
    lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd (Efield _ _ _) _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He; [lazymatch goal with E : le ! id = Some _ |- _ => rewrite Hu in E; inv E end; lazymatch goal with Hs : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_sub, sem_binarith, classify_sub, classify_binarith, sem_cast, classify_cast in Hs; rewrite !obj_ptr64_false in Hs; cbn in Hs; discriminate end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
Qed.

Theorem op_full70_save_file_set_cannon_unlocked :
  forall lp m b_save b_sfn b_crs fn_z crs_z t m' vres,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gCurrSaveFileNum = Some b_sfn ->
    Genv.find_symbol (globalenv lp) save_file._gCurrCourseNum = Some b_crs ->
    Mem.load Mint16signed m b_sfn 0 = Some (Vint (Int.repr fn_z)) ->
    Mem.load Mint16signed m b_crs 0 = Some (Vint (Int.repr crs_z)) -> 1 <= fn_z <= 4 -> 0 <= crs_z < 25 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_set_cannon_unlocked) nil t m' vres ->
    t = E0 /\ (all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m').
Proof.
  intros lp m b_save b_sfn b_crs fn_z crs_z t m' vres H70 Hs_sb Hs_fn Hs_cr Hfn Hcr Hfn_r Hcr_r Hfc.
  split; [eapply (op_full70_pure28_trace_E0 _ save_file._save_file_set_cannon_unlocked); [exact H70 | unfold s70_pure28_fns; sa70_find | exact Hfc] |].
  intro Hall; destruct (jrb_full70_has_save_cenvs lp H70) as [Hce _].
  pose proof Hce as (_ & sf & _ & _ & _ & Hsf & _ & _ & _ & Usf & _ & _ & _ & _ & _ & _ & _ & Hf_flags & Hf_stars & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_set_cannon_unlocked _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  assert (Hne_sfn : b_sfn <> b_save) by (intros ->; assert (save_file._gCurrSaveFileNum = save_file._gSaveBuffer) by (eapply Genv.genv_vars_inj; eassumption); discriminate).
  assert (Hne_cr : b_crs <> b_save) by (intros ->; assert (save_file._gCurrCourseNum = save_file._gSaveBuffer) by (eapply Genv.genv_vars_inj; eassumption); discriminate).
  set (I := fun (le : temp_env) (mx : mem) =>
    all4_jrb_star3_bit0 b_save mx /\ Mem.load Mint16signed mx b_sfn 0 = Some (Vint (Int.repr fn_z)) /\ Mem.load Mint16signed mx b_crs 0 = Some (Vint (Int.repr crs_z)) /\
    (forall id, (id = save_file._t'1 \/ id = save_file._t'4 \/ id = save_file._t'6) -> le ! id = Some Vundef \/ le ! id = Some (Vint (Int.repr fn_z))) /\
    (forall id, (id = save_file._t'5 \/ id = save_file._t'7) -> le ! id = Some Vundef \/ le ! id = Some (Vint (Int.repr crs_z))) /\
    (forall ob, le ! save_file._t'8 = Some (Vint ob) -> crs_z = 2 -> Int.and ob (Int.repr 4) = Int.zero)).
  assert (Hinv : I le' m').
  { eapply (exec_stmt_inv (globalenv lp) empty_env I
      (fun id rhs => ((id = save_file._t'1 \/ id = save_file._t'4 \/ id = save_file._t'6) -> rhs = Evar save_file._gCurrSaveFileNum tshort) /\
         ((id = save_file._t'5 \/ id = save_file._t'7) -> rhs = Evar save_file._gCurrCourseNum tshort) /\
         (id = save_file._t'8 -> rhs = Ederef (Ebinop Oadd (Efield (Ederef (Ebinop Oadd (Ederef (Ebinop Oadd
            (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr)) save_file._files (tarray (tarray (Tstruct save_file._SaveFile noattr) 2) 4))
            (Ebinop Osub (Etempvar save_file._t'6 tshort) (Econst_int (Int.repr 1) tint) tint) (tptr (tarray (Tstruct save_file._SaveFile noattr) 2)))
            (tarray (Tstruct save_file._SaveFile noattr) 2)) (Econst_int (Int.repr 0) tint) (tptr (Tstruct save_file._SaveFile noattr)))
            (Tstruct save_file._SaveFile noattr)) save_file._courseStars (tarray tuchar 25)) (Etempvar save_file._t'7 tshort) (tptr tuchar)) tuchar))
      (fun lhs rhs => (lhs = Evar save_file._gSaveFileModified tschar) \/
         (lhs = Efield (Ederef (Ebinop Oadd (Ederef (Ebinop Oadd
            (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr)) save_file._files (tarray (tarray (Tstruct save_file._SaveFile noattr) 2) 4))
            (Ebinop Osub (Etempvar save_file._t'1 tshort) (Econst_int (Int.repr 1) tint) tint) (tptr (tarray (Tstruct save_file._SaveFile noattr) 2)))
            (tarray (Tstruct save_file._SaveFile noattr) 2)) (Econst_int (Int.repr 0) tint) (tptr (Tstruct save_file._SaveFile noattr)))
            (Tstruct save_file._SaveFile noattr)) save_file._flags tuint) \/
         (lhs = Ederef (Ebinop Oadd (Efield (Ederef (Ebinop Oadd (Ederef (Ebinop Oadd
            (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr)) save_file._files (tarray (tarray (Tstruct save_file._SaveFile noattr) 2) 4))
            (Ebinop Osub (Etempvar save_file._t'4 tshort) (Econst_int (Int.repr 1) tint) tint) (tptr (tarray (Tstruct save_file._SaveFile noattr) 2)))
            (tarray (Tstruct save_file._SaveFile noattr) 2)) (Econst_int (Int.repr 0) tint) (tptr (Tstruct save_file._SaveFile noattr)))
            (Tstruct save_file._SaveFile noattr)) save_file._courseStars (tarray tuchar 25)) (Etempvar save_file._t'5 tshort) (tptr tuchar)) tuchar /\
          rhs = Ebinop Oor (Etempvar save_file._t'8 tuchar) (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 7) tint) tint) tint))
      (fun _ _ _ => False)); [| | intros; contradiction | exact Hex | |].
    - clear Hex H70 Hfc; intros le mx id rhs v (HaX & HfnX & HcrX & Hfids & Hcids & H8) (Hp1 & Hp2 & Hp3) Hv.
      split; [exact HaX | split; [exact HfnX | split; [exact HcrX | split; [| split]]]].
      + intros id0 Hid0; destruct (Pos.eq_dec id id0) as [-> | Hne]; [pose proof (ose_eval_gshort _ _ _ _ _ _ _ Hs_fn HfnX ltac:(rewrite <- (Hp1 Hid0); exact Hv)) as ->; right; apply PTree.gss | rewrite PTree.gso by (exact (not_eq_sym Hne)); exact (Hfids id0 Hid0)].
      + intros id0 Hid0; destruct (Pos.eq_dec id id0) as [-> | Hne]; [pose proof (ose_eval_gshort _ _ _ _ _ _ _ Hs_cr HcrX ltac:(rewrite <- (Hp2 Hid0); exact Hv)) as ->; right; apply PTree.gss | rewrite PTree.gso by (exact (not_eq_sym Hne)); exact (Hcids id0 Hid0)].
      + destruct (Pos.eq_dec id save_file._t'8) as [-> | Hne]; [| intros ob E; rewrite PTree.gso in E by (exact (not_eq_sym Hne)); exact (H8 ob E)].
        specialize (Hp3 eq_refl); subst rhs; inv Hv.
        assert (H6 : le ! save_file._t'6 = Some (Vint (Int.repr fn_z))) by
          (destruct (Hfids save_file._t'6 (or_intror (or_intror eq_refl))) as [Hu | Hs]; [exfalso; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
            inv Hl; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv He; lazymatch goal with Hl2 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl2; [| cbn [typeof] in *; discriminate] end end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He; lazymatch goal with Hl2 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl2 end end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int _ _) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He; lazymatch goal with Hl2 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl2 end end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd (Efield _ _ _) _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He; [lazymatch goal with E : le ! save_file._t'6 = Some _ |- _ => rewrite Hu in E; inv E end; lazymatch goal with Hs0 : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs0; unfold sem_binary_operation, sem_sub, sem_binarith, classify_sub, classify_binarith, sem_cast, classify_cast in Hs0; rewrite !obj_ptr64_false in Hs0; cbn in Hs0; discriminate end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end end | exact Hs]).
        assert (H7 : le ! save_file._t'7 = Some (Vint (Int.repr crs_z))) by
          (destruct (Hcids save_file._t'7 (or_intror eq_refl)) as [Hu | Hs]; [exfalso; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
            inv Hl; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._t'7 _) _ |- _ => inv He; [lazymatch goal with E : le ! save_file._t'7 = Some _ |- _ => rewrite Hu in E; inv E end; lazymatch goal with Hs0 : sem_binary_operation _ _ ?v1 _ Vundef _ _ = Some _ |- _ => cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int tshort] in Hs0; rewrite ?obj_ptr64_false in Hs0; destruct v1; discriminate end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end end | exact Hs]).
        lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
          eapply ose_arr_elem_addr in Hl; [destruct Hl as (Hb0 & Ho & Hbf0); subst | exact Hce | exact Hs_sb | reflexivity | exact (ose_sub1 _ _ _ _ _ H6 Hfn_r) | lia | right; reflexivity | intros ? Hv0; inv Hv0; [lazymatch goal with E : le ! save_file._t'7 = Some _ |- _ => rewrite H7 in E; inv E; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] | lia | exact (ex_intro _ sf (conj Hsf (conj Usf Hf_stars))) | lia] end.
        lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; [lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [typeof access_mode tuchar] in Hm; inv Hm end | cbn [typeof access_mode tuchar] in *; discriminate | cbn [typeof access_mode tuchar] in *; discriminate] end.
        lazymatch goal with Hld : Mem.loadv _ _ _ = Some _ |- _ => unfold Mem.loadv in Hld; rewrite Ho in Hld end.
        intros ob E Hc2; rewrite PTree.gss in E; injection E as ->; subst crs_z.
        destruct (HaX (fn_z - 1) 0 ltac:(lia) ltac:(lia)) as (sb & Hls & Hbit).
        unfold jrb_star3_save_ofs in Hls; replace (112 * (fn_z - 1) + 56 * 0 + 14) with (112 * (fn_z - 1) + 12 + 2) in Hls by lia.
        lazymatch goal with Hld : Mem.load Mint8unsigned mx b_save _ = Some (Vint ob) |- _ => rewrite Hld in Hls; inv Hls; exact Hbit end.
    - clear Hex H70 Hfc; intros le mx lhs rhs b o bf v v' my (HaX & HfnX & HcrX & Hfids & Hcids & H8) [-> | [-> | [-> ->]]] Hl Hr Hc Ha.
      + destruct (ose_gvar_store_other _ _ _ _ b_save save_file._gSaveFileModified _ _ _ _ _ _ (PTree.gempty _ _) Hs_sb ltac:(discriminate) Hl Ha) as (_ & Hub & Hoth).
        split; [eapply all4_star3_preserved_by_unchanged; [eapply Mem.unchanged_on_implies; [exact Hub | intros ? ? [-> _]; reflexivity] | exact HaX]
               | split; [eapply Mem.load_unchanged_on; [exact (Hoth b_sfn save_file._gCurrSaveFileNum Hs_fn ltac:(discriminate)) | intros ? _; reflexivity | exact HfnX]
               | split; [eapply Mem.load_unchanged_on; [exact (Hoth b_crs save_file._gCurrCourseNum Hs_cr ltac:(discriminate)) | intros ? _; reflexivity | exact HcrX] | repeat split; assumption]]].
      + assert (H1 : le ! save_file._t'1 = Some (Vint (Int.repr fn_z))) by (destruct (Hfids save_file._t'1 (or_introl eq_refl)) as [Hu | Hs]; [exfalso; exact (sa70_vundef_sub_absurd _ _ _ _ _ _ _ Hu Hl) | exact Hs]).
        destruct (ose_sf_field_store (globalenv lp) le mx b_save (Ebinop Osub (Etempvar save_file._t'1 tshort) (Econst_int (Int.repr 1) tint) tint)
                    (fn_z - 1) save_file._flags tuint Mint32 8 4 my b o bf v' Hce Hs_sb eq_refl (ose_sub1 _ _ _ _ _ H1 Hfn_r) ltac:(lia)
                    (ex_intro _ sf (conj Hsf (conj Usf Hf_flags))) (fun f0 c0 Hf0 Hc0 => ltac:(unfold jrb_star3_save_ofs; lia)) eq_refl eq_refl Hl Ha ltac:(lia)) as [Hu1 Hoth].
        split; [exact (all4_star3_preserved_by_unchanged _ _ _ Hu1 HaX)
               | split; [eapply Mem.load_unchanged_on; [exact (Hoth b_sfn Hne_sfn) | intros ? _; reflexivity | exact HfnX]
               | split; [eapply Mem.load_unchanged_on; [exact (Hoth b_crs Hne_cr) | intros ? _; reflexivity | exact HcrX] | repeat split; assumption]]].
      + assert (H4 : le ! save_file._t'4 = Some (Vint (Int.repr fn_z))) by
          (destruct (Hfids save_file._t'4 (or_intror (or_introl eq_refl))) as [Hu | Hs]; [exfalso; inv Hl;
            lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv He; lazymatch goal with Hl2 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl2; [| cbn [typeof] in *; discriminate] end end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He; lazymatch goal with Hl2 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl2 end end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int _ _) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He; lazymatch goal with Hl2 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl2 end end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd (Efield _ _ _) _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He; [lazymatch goal with E : le ! save_file._t'4 = Some _ |- _ => rewrite Hu in E; inv E end; lazymatch goal with Hs0 : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs0; unfold sem_binary_operation, sem_sub, sem_binarith, classify_sub, classify_binarith, sem_cast, classify_cast in Hs0; rewrite !obj_ptr64_false in Hs0; cbn in Hs0; discriminate end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end | exact Hs]).
        assert (H5 : le ! save_file._t'5 = Some (Vint (Int.repr crs_z))) by
          (destruct (Hcids save_file._t'5 (or_introl eq_refl)) as [Hu | Hs]; [exfalso; inv Hl;
            lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._t'5 _) _ |- _ => inv He; [lazymatch goal with E : le ! save_file._t'5 = Some _ |- _ => rewrite Hu in E; inv E end; lazymatch goal with Hs0 : sem_binary_operation _ _ ?v1 _ Vundef _ _ = Some _ |- _ => cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int tshort] in Hs0; rewrite ?obj_ptr64_false in Hs0; destruct v1; discriminate end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end | exact Hs]).
        eapply ose_arr_elem_addr in Hl; [destruct Hl as (Hb0 & Ho & Hbf0); subst | exact Hce | exact Hs_sb | reflexivity | exact (ose_sub1 _ _ _ _ _ H4 Hfn_r) | lia | right; reflexivity | intros ? Hv0; inv Hv0; [lazymatch goal with E : le ! save_file._t'5 = Some _ |- _ => rewrite H5 in E; inv E; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] | lia | exact (ex_intro _ sf (conj Hsf (conj Usf Hf_stars))) | lia].
        inv Hr; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
          lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._t'8 _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
            lazymatch goal with Hc1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv Hc1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with Hc2 : eval_expr _ _ _ _ (Econst_int (Int.repr 7) _) _ |- _ => inv Hc2; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with Hs1 : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs1; unfold sem_binary_operation, sem_shl, sem_shift, classify_shift in Hs1; cbn in Hs1; inv Hs1 end end;
          lazymatch goal with Hs2 : sem_binary_operation _ Oor ?v8 _ _ _ _ = Some _ |- _ => destruct v8 as [| ob | | | |]; cbn [typeof] in Hs2; unfold sem_binary_operation, sem_or, sem_binarith, classify_binarith, sem_cast, classify_cast in Hs2; rewrite !obj_ptr64_false in Hs2; cbn in Hs2; inv Hs2 end;
          cbn [typeof] in Hc; unfold sem_cast, classify_cast, cast_int_int in Hc; rewrite !obj_ptr64_false in Hc; cbn in Hc; inv Hc.
        pose proof (ose_tuchar_store _ _ _ _ _ _ Ha) as Hst; rewrite Ho in Hst.
        assert (Hbit_ob : crs_z = 2 -> Int.and ob (Int.repr 4) = Int.zero) by (lazymatch goal with Hl8 : le ! save_file._t'8 = Some (Vint ob) |- _ => exact (H8 ob Hl8) end).
        split; [eapply (store_star3_byte_preserves_all4 b_save mx (fn_z - 1) crs_z); [lia | lia | intro Hc2; exact (jrb_star3_bit2_preserved_by_zero_ext_or ob (Int.shl (Int.repr 1) (Int.repr 7)) (Hbit_ob Hc2) ltac:(vm_compute; reflexivity)) | exact Hst | exact HaX]
               | split; [rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact HfnX | left; exact Hne_sfn]
               | split; [rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact HcrX | left; exact Hne_cr] | repeat split; assumption]]].
    - cbn [fn_body save_file.f_save_file_set_cannon_unlocked stmt_ok]; repeat split; try (intros [E | [E | E]]; discriminate E); try (intros [E | E]; discriminate E); try (intro E; discriminate E); try reflexivity;
        [right; right; split; reflexivity | right; left; reflexivity | left; reflexivity].
    - split; [exact Hall | split; [exact Hfn | split; [exact Hcr | split; [intros id0 [-> | [-> | ->]]; left; reflexivity | split; [intros id0 [-> | ->]; left; reflexivity | intros ob E; cbn in E; discriminate E]]]]]. }
  exact (proj1 Hinv).
Qed.

Theorem op_full70_save_file_set_star_flags :
  forall lp m b_save fi ci starFlags t m' vres,
    jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    0 <= fi < 4 -> -1 <= ci < 25 -> (ci = 2 -> Int.and starFlags (Int.repr 4) = Int.zero) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_set_star_flags) [Vint (Int.repr fi); Vint (Int.repr ci); Vint starFlags] t m' vres ->
    t = E0 /\ (all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m') /\
    (forall id b_id, Genv.find_symbol (globalenv lp) id = Some b_id ->
       id <> save_file._gSaveBuffer -> id <> save_file._gSaveFileModified -> Mem.unchanged_on (fun b _ => b = b_id) m m').
Proof.
  intros lp m b_save fi ci starFlags t m' vres H70 Hs_sb Hfi Hci Hsafe Hfc.
  split; [eapply (op_full70_pure28_trace_E0 _ save_file._save_file_set_star_flags); [exact H70 | unfold s70_pure28_fns; sa70_find | exact Hfc] |].
  destruct (jrb_full70_has_save_cenvs lp H70) as [Hce _].
  pose proof Hce as (_ & sf & _ & _ & _ & Hsf & _ & _ & _ & Usf & _ & _ & _ & _ & _ & _ & _ & Hf_flags & Hf_stars & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_set_star_flags _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  set (I := fun (le : temp_env) (mx : mem) =>
    (all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save mx) /\
    (forall id b_id, Genv.find_symbol (globalenv lp) id = Some b_id ->
       id <> save_file._gSaveBuffer -> id <> save_file._gSaveFileModified -> Mem.unchanged_on (fun b _ => b = b_id) m mx) /\
    le ! save_file._fileIndex = Some (Vint (Int.repr fi)) /\ le ! save_file._courseIndex = Some (Vint (Int.repr ci)) /\ le ! save_file._starFlags = Some (Vint starFlags) /\
    (forall ob, all4_jrb_star3_bit0 b_save m -> le ! save_file._t'2 = Some (Vint ob) -> ci = 2 -> Int.and ob (Int.repr 4) = Int.zero)).
  assert (Hinv : I le' m').
  { eapply (exec_stmt_inv (globalenv lp) empty_env I
      (fun id rhs => id <> save_file._fileIndex /\ id <> save_file._courseIndex /\ id <> save_file._starFlags /\
         (id = save_file._t'2 -> rhs = Ederef (Ebinop Oadd (Efield (Ederef (Ebinop Oadd (Ederef (Ebinop Oadd
            (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr)) save_file._files (tarray (tarray (Tstruct save_file._SaveFile noattr) 2) 4))
            (Etempvar save_file._fileIndex tint) (tptr (tarray (Tstruct save_file._SaveFile noattr) 2)))
            (tarray (Tstruct save_file._SaveFile noattr) 2)) (Econst_int (Int.repr 0) tint) (tptr (Tstruct save_file._SaveFile noattr)))
            (Tstruct save_file._SaveFile noattr)) save_file._courseStars (tarray tuchar 25)) (Etempvar save_file._courseIndex tint) (tptr tuchar)) tuchar))
      (fun lhs rhs => (lhs = Evar save_file._gSaveFileModified tschar) \/
         (lhs = Efield (Ederef (Ebinop Oadd (Ederef (Ebinop Oadd
            (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr)) save_file._files (tarray (tarray (Tstruct save_file._SaveFile noattr) 2) 4))
            (Etempvar save_file._fileIndex tint) (tptr (tarray (Tstruct save_file._SaveFile noattr) 2)))
            (tarray (Tstruct save_file._SaveFile noattr) 2)) (Econst_int (Int.repr 0) tint) (tptr (Tstruct save_file._SaveFile noattr)))
            (Tstruct save_file._SaveFile noattr)) save_file._flags tuint) \/
         (lhs = Ederef (Ebinop Oadd (Efield (Ederef (Ebinop Oadd (Ederef (Ebinop Oadd
            (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr)) save_file._files (tarray (tarray (Tstruct save_file._SaveFile noattr) 2) 4))
            (Etempvar save_file._fileIndex tint) (tptr (tarray (Tstruct save_file._SaveFile noattr) 2)))
            (tarray (Tstruct save_file._SaveFile noattr) 2)) (Econst_int (Int.repr 0) tint) (tptr (Tstruct save_file._SaveFile noattr)))
            (Tstruct save_file._SaveFile noattr)) save_file._courseStars (tarray tuchar 25)) (Etempvar save_file._courseIndex tint) (tptr tuchar)) tuchar /\
          rhs = Ebinop Oor (Etempvar save_file._t'2 tuchar) (Etempvar save_file._starFlags tuint) tuint))
      (fun _ _ _ => False)); [| | intros; contradiction | exact Hex | |].
    - clear Hex H70 Hfc; intros le mx id rhs v (HaX & HothI & HfiL & HciL & HsfL & H2) (Hn1 & Hn2 & Hn3 & Hp2) Hv.
      split; [exact HaX | split; [exact HothI | split; [rewrite PTree.gso by (exact (not_eq_sym Hn1)); exact HfiL | split; [rewrite PTree.gso by (exact (not_eq_sym Hn2)); exact HciL | split; [rewrite PTree.gso by (exact (not_eq_sym Hn3)); exact HsfL |]]]]].
      destruct (Pos.eq_dec id save_file._t'2) as [-> | Hne]; [| intros ob Hall E; rewrite PTree.gso in E by (exact (not_eq_sym Hne)); exact (H2 ob Hall E)].
      specialize (Hp2 eq_refl); subst rhs; inv Hv.
      lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
        eapply ose_arr_elem_addr in Hl; [destruct Hl as (Hb0 & Ho & Hbf0); subst | exact Hce | exact Hs_sb | reflexivity
          | intros ? Hv0; inv Hv0; [lazymatch goal with E : le ! save_file._fileIndex = Some _ |- _ => rewrite HfiL in E; inv E; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] | exact Hfi | left; reflexivity
          | intros ? Hv0; inv Hv0; [lazymatch goal with E : le ! save_file._courseIndex = Some _ |- _ => rewrite HciL in E; inv E; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] | exact Hci
          | exact (ex_intro _ sf (conj Hsf (conj Usf Hf_stars))) | lia] end.
      lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; [lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [typeof access_mode tuchar] in Hm; inv Hm end | cbn [typeof access_mode tuchar] in *; discriminate | cbn [typeof access_mode tuchar] in *; discriminate] end.
      lazymatch goal with Hld : Mem.loadv _ _ _ = Some _ |- _ => unfold Mem.loadv in Hld; rewrite Ho in Hld end.
      intros ob Hall E Hc2; rewrite PTree.gss in E; injection E as ->; subst ci.
      destruct (HaX Hall fi 0 Hfi ltac:(lia)) as (sb & Hls & Hbit).
      unfold jrb_star3_save_ofs in Hls; replace (112 * fi + 56 * 0 + 14) with (112 * fi + 12 + 2) in Hls by lia.
      lazymatch goal with Hld : Mem.load Mint8unsigned mx b_save _ = Some (Vint ob) |- _ => rewrite Hld in Hls; inv Hls; exact Hbit end.
    - clear Hex H70 Hfc; intros le mx lhs rhs b o bf v v' my (HaX & HothI & HfiL & HciL & HsfL & H2) [-> | [-> | [-> ->]]] Hl Hr Hc Ha.
      + destruct (ose_gvar_store_other _ _ _ _ b_save save_file._gSaveFileModified _ _ _ _ _ _ (PTree.gempty _ _) Hs_sb ltac:(discriminate) Hl Ha) as (_ & Hub & Hoth).
        split; [intro Hall; eapply all4_star3_preserved_by_unchanged; [eapply Mem.unchanged_on_implies; [exact Hub | intros ? ? [-> _]; reflexivity] | exact (HaX Hall)]
               | split; [intros id0 b0 Hs0 Hn1 Hn2; eapply Mem.unchanged_on_trans; [exact (HothI id0 b0 Hs0 Hn1 Hn2) | exact (Hoth b0 id0 Hs0 (not_eq_sym Hn2))] | repeat split; assumption]].
      + destruct (ose_sf_field_store (globalenv lp) le mx b_save (Etempvar save_file._fileIndex tint) fi save_file._flags tuint Mint32 8 4 my b o bf v' Hce Hs_sb eq_refl
                    (fun v0 Hv0 => ltac:(inv Hv0; [lazymatch goal with E : le ! save_file._fileIndex = Some _ |- _ => rewrite HfiL in E; inv E; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end])) Hfi
                    (ex_intro _ sf (conj Hsf (conj Usf Hf_flags))) (fun f0 c0 Hf0 Hc0 => ltac:(unfold jrb_star3_save_ofs; lia)) eq_refl eq_refl Hl Ha ltac:(lia)) as [Hu1 Hoth].
        split; [intro Hall; exact (all4_star3_preserved_by_unchanged _ _ _ Hu1 (HaX Hall))
               | split; [intros id0 b0 Hs0 Hn1 Hn2; assert (Hneb : b0 <> b_save) by (intros ->; apply Hn1; eapply Genv.genv_vars_inj; eassumption); eapply Mem.unchanged_on_trans; [exact (HothI id0 b0 Hs0 Hn1 Hn2) | exact (Hoth b0 Hneb)] | repeat split; assumption]].
      + eapply ose_arr_elem_addr in Hl; [destruct Hl as (Hb0 & Ho & Hbf0); subst | exact Hce | exact Hs_sb | reflexivity
          | intros ? Hv0; inv Hv0; [lazymatch goal with E : le ! save_file._fileIndex = Some _ |- _ => rewrite HfiL in E; inv E; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] | exact Hfi | left; reflexivity
          | intros ? Hv0; inv Hv0; [lazymatch goal with E : le ! save_file._courseIndex = Some _ |- _ => rewrite HciL in E; inv E; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] | exact Hci
          | exact (ex_intro _ sf (conj Hsf (conj Usf Hf_stars))) | lia].
        inv Hr; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
          lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._t'2 _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._starFlags _) _ |- _ => inv He; [lazymatch goal with E : le ! save_file._starFlags = Some _ |- _ => rewrite HsfL in E; injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with Hs2 : sem_binary_operation _ Oor ?v2 _ _ _ _ = Some _ |- _ => destruct v2 as [| ob | | | |]; cbn [typeof] in Hs2; unfold sem_binary_operation, sem_or, sem_binarith, classify_binarith, sem_cast, classify_cast in Hs2; rewrite !obj_ptr64_false in Hs2; cbn in Hs2; inv Hs2 end;
          cbn [typeof] in Hc; unfold sem_cast, classify_cast, cast_int_int in Hc; rewrite !obj_ptr64_false in Hc; cbn in Hc; inv Hc.
        pose proof (ose_tuchar_store _ _ _ _ _ _ Ha) as Hst; rewrite Ho in Hst.
        assert (Hbit_ob : all4_jrb_star3_bit0 b_save m -> ci = 2 -> Int.and ob (Int.repr 4) = Int.zero) by (lazymatch goal with Hl2 : le ! save_file._t'2 = Some (Vint ob) |- _ => exact (fun Hall => H2 ob Hall Hl2) end).
        split; [intro Hall; eapply (store_star3_byte_preserves_all4 b_save mx fi ci); [exact Hfi | exact Hci | intro Hc2; exact (jrb_star3_bit2_preserved_by_zero_ext_or ob starFlags (Hbit_ob Hall Hc2) (Hsafe Hc2)) | exact Hst | exact (HaX Hall)]
               | split; [intros id0 b0 Hs0 Hn1 Hn2; assert (Hneb : b0 <> b_save) by (intros ->; apply Hn1; eapply Genv.genv_vars_inj; eassumption); eapply Mem.unchanged_on_trans; [exact (HothI id0 b0 Hs0 Hn1 Hn2) | eapply Mem.store_unchanged_on; [exact Hst | intros ? _ ->; exact (not_eq_sym Hneb eq_refl)]] | repeat split; assumption]].
    - cbn [fn_body save_file.f_save_file_set_star_flags stmt_ok]; repeat split; try (intro E; discriminate E); try reflexivity;
        [right; left; reflexivity | right; right; split; reflexivity | right; left; reflexivity | left; reflexivity].
    - split; [intro Hall; exact Hall | split; [intros; apply Mem.unchanged_on_refl | split; [reflexivity | split; [reflexivity | split; [reflexivity | intros ob _ E; cbn in E; discriminate E]]]]]. }
  destruct Hinv as (Ha & HothI & _); split; [exact Ha | exact HothI].
Qed.

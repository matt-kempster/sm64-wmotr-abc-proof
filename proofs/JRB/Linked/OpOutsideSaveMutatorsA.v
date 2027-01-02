(* OpOutsideSaveMutatorsA.v -- ClightBigstep Proofs: set/clear flags, cannon, set_star_flags, age helpers *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos String Lia Lra.
Import ListNotations.
From Flocq Require Import IEEE754.Binary.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require save_file.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBTopSpec OpStarSpawnAndSave OpJRBCourseAndStar3Unique
  OpPowerOnSavePreservation OpJRBGlueDischarge OpOutsideSaveCore.

Local Open Scope Z_scope.


(** **THEOREMS 1 & 2 (`op_save_file_{set,clear}_flags_preserves_all4`)**:
    ZERO external calls! Proved directly via `exec_stmt_inv`! *)
Theorem op_save_file_set_flags_preserves_all4 :
  forall lp m b_save b_sfn flags fn_z t m' vres,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gCurrSaveFileNum = Some b_sfn ->
    Mem.load Mint16signed m b_sfn 0 = Some (Vint (Int.repr fn_z)) -> 1 <= fn_z <= 4 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_set_flags) [Vint flags] t m' vres ->
    Mem.unchanged_on (is_jrb_star3_byte b_save) m m' /\
    (all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m') /\
    (forall id b_id, Genv.find_symbol (globalenv lp) id = Some b_id ->
       id <> save_file._gSaveBuffer -> id <> save_file._gSaveFileModified ->
       Mem.unchanged_on (fun b _ => b = b_id) m m').
Proof.
  intros lp m b_save b_sfn flags fn_z t m' vres Hcore Hs_sb Hs_fn Hfn Hfn_r Hfc.
  pose proof (jrb_linked_core_has_save_full_cenv lp Hcore) as Hce.
  pose proof Hce as (_ & sf & _ & _ & _ & Hsf & _ & _ & _ & Usf & _ & _ & _ & _ & _ & _ & _ & Hf_flags & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_set_flags _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  set (I := fun (le : temp_env) (mx : mem) =>
    Mem.unchanged_on (is_jrb_star3_byte b_save) m mx /\
    (forall id b_id, Genv.find_symbol (globalenv lp) id = Some b_id ->
       id <> save_file._gSaveBuffer -> id <> save_file._gSaveFileModified ->
       Mem.unchanged_on (fun b _ => b = b_id) m mx) /\
    (le ! save_file._t'1 = Some Vundef \/ le ! save_file._t'1 = Some (Vint (Int.repr fn_z)))).
  assert (Hinv : I le' m').
  { eapply (exec_stmt_inv (globalenv lp) empty_env I
      (fun id rhs => (id = save_file._t'1 -> rhs = Evar save_file._gCurrSaveFileNum tshort))
      (fun lhs _ => (lhs = Evar save_file._gSaveFileModified tschar) \/
                    (lhs = Efield (Ederef (Ebinop Oadd (Ederef (Ebinop Oadd
                        (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr))
                          save_file._files (tarray (tarray (Tstruct save_file._SaveFile noattr) 2) 4))
                        (Ebinop Osub (Etempvar save_file._t'1 tshort) (Econst_int (Int.repr 1) tint) tint) (tptr (tarray (Tstruct save_file._SaveFile noattr) 2)))
                        (tarray (Tstruct save_file._SaveFile noattr) 2)) (Econst_int (Int.repr 0) tint) (tptr (Tstruct save_file._SaveFile noattr)))
                        (Tstruct save_file._SaveFile noattr)) save_file._flags tuint))
      (fun _ _ _ => False)); [| | intros; contradiction | exact Hex | |].
    - clear Hex Hcore; intros le mx id rhs v (Hu & HothI & Ho) Hps Hv; split; [exact Hu | split; [exact HothI |]].
      assert (Hfnx : Mem.load Mint16signed mx b_sfn 0 = Some (Vint (Int.repr fn_z)))
        by (eapply Mem.load_unchanged_on; [exact (HothI save_file._gCurrSaveFileNum b_sfn Hs_fn ltac:(discriminate) ltac:(discriminate)) | intros ? _; reflexivity | exact Hfn]).
      destruct (Pos.eq_dec id save_file._t'1) as [-> | Hne];
        [ specialize (Hps eq_refl); subst rhs; pose proof (ose_eval_gshort _ _ _ _ _ _ _ Hs_fn Hfnx Hv) as ->; right; apply PTree.gss
        | rewrite PTree.gso by (exact (not_eq_sym Hne)); exact Ho ].
    - clear Hex Hcore; intros le mx lhs rhs b o bf v v' my (Hu & HothI & Ho) [-> | ->] Hl _ _ Ha.
      + destruct (ose_gvar_store_other _ _ _ _ b_save save_file._gSaveFileModified _ _ _ _ _ _ (PTree.gempty _ _) Hs_sb ltac:(discriminate) Hl Ha) as (_ & Hub & Hoth).
        split; [eapply Mem.unchanged_on_trans; [exact Hu | eapply Mem.unchanged_on_implies; [exact Hub | intros ? ? [-> _]; reflexivity]]
               | split; [intros id0 b0 Hs0 Hn1 Hn2; eapply Mem.unchanged_on_trans; [exact (HothI id0 b0 Hs0 Hn1 Hn2) | exact (Hoth b0 id0 Hs0 (not_eq_sym Hn2))] | exact Ho]].
      + assert (Hlt1 : le ! save_file._t'1 = Some (Vint (Int.repr fn_z))).
        { destruct Ho as [Hu1 | Hs]; [exfalso; inv Hl; [| cbn [typeof] in *; discriminate]; lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
            inv He; lazymatch goal with H2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv H2 end end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int _ _) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He; lazymatch goal with H2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv H2 end end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd (Efield _ _ _) _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He; [lazymatch goal with E : le ! save_file._t'1 = Some _ |- _ => rewrite Hu1 in E; inv E end; lazymatch goal with Hs : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_sub, sem_binarith, classify_sub, classify_binarith, sem_cast, classify_cast in Hs; rewrite !obj_ptr64_false in Hs; cbn in Hs; discriminate end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end
          | exact Hs]. }
        destruct (ose_sf_field_store (globalenv lp) le mx b_save
                    (Ebinop Osub (Etempvar save_file._t'1 tshort) (Econst_int (Int.repr 1) tint) tint)
                    (fn_z - 1) save_file._flags tuint Mint32 8 4 my b o bf v' Hce Hs_sb eq_refl
                    (ose_sub1 _ _ _ _ _ Hlt1 Hfn_r) ltac:(lia) (ex_intro _ sf (conj Hsf (conj Usf Hf_flags)))
                    (fun f0 c0 Hf0 Hc0 => ltac:(unfold jrb_star3_save_ofs; lia)) eq_refl eq_refl Hl Ha ltac:(lia)) as [Hu1 Hoth].
        split; [eapply Mem.unchanged_on_trans; [exact Hu | exact Hu1]
               | split; [intros id0 b0 Hs0 Hn1 Hn2; assert (Hneb : b0 <> b_save) by (intros ->; apply Hn1; eapply Genv.genv_vars_inj; eassumption); eapply Mem.unchanged_on_trans; [exact (HothI id0 b0 Hs0 Hn1 Hn2) | exact (Hoth b0 Hneb)] | exact Ho]].
    - cbn [fn_body save_file.f_save_file_set_flags stmt_ok]; repeat split;
        try (intro E; discriminate E); try reflexivity; [right; reflexivity | left; reflexivity].
    - split; [apply Mem.unchanged_on_refl | split; [intros; apply Mem.unchanged_on_refl | left; rewrite PTree.gso, PTree.gso, PTree.gso, PTree.gss by discriminate; reflexivity]]. }
  destruct Hinv as (Hu & HothI & _); split; [exact Hu | split; [exact (all4_star3_preserved_by_unchanged _ _ _ Hu) | exact HothI]].
Qed.

Local Lemma ose_vundef_sub_absurd :
  forall ge le m id b o bf,
    le ! id = Some Vundef ->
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

Theorem op_save_file_clear_flags_preserves_all4 :
  forall lp m b_save b_sfn flags fn_z t m' vres,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gCurrSaveFileNum = Some b_sfn ->
    Mem.load Mint16signed m b_sfn 0 = Some (Vint (Int.repr fn_z)) -> 1 <= fn_z <= 4 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_clear_flags) [Vint flags] t m' vres ->
    Mem.unchanged_on (is_jrb_star3_byte b_save) m m' /\
    (all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m').
Proof.
  intros lp m b_save b_sfn flags fn_z t m' vres Hcore Hs_sb Hs_fn Hfn Hfn_r Hfc.
  pose proof (jrb_linked_core_has_save_full_cenv lp Hcore) as Hce.
  pose proof Hce as (_ & sf & _ & _ & _ & Hsf & _ & _ & _ & Usf & _ & _ & _ & _ & _ & _ & _ & Hf_flags & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_clear_flags _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  set (I := fun (le : temp_env) (mx : mem) =>
    Mem.unchanged_on (is_jrb_star3_byte b_save) m mx /\
    Mem.load Mint16signed mx b_sfn 0 = Some (Vint (Int.repr fn_z)) /\
    (le ! save_file._t'1 = Some Vundef \/ le ! save_file._t'1 = Some (Vint (Int.repr fn_z))) /\
    (le ! save_file._t'4 = Some Vundef \/ le ! save_file._t'4 = Some (Vint (Int.repr fn_z)))).
  assert (Hinv : I le' m').
  { eapply (exec_stmt_inv (globalenv lp) empty_env I
      (fun id rhs => ((id = save_file._t'1 \/ id = save_file._t'4) -> rhs = Evar save_file._gCurrSaveFileNum tshort))
      (fun lhs _ => (lhs = Evar save_file._gSaveFileModified tschar) \/
                    (exists id, (id = save_file._t'1 \/ id = save_file._t'4) /\
                      lhs = Efield (Ederef (Ebinop Oadd (Ederef (Ebinop Oadd
                        (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr))
                          save_file._files (tarray (tarray (Tstruct save_file._SaveFile noattr) 2) 4))
                        (Ebinop Osub (Etempvar id tshort) (Econst_int (Int.repr 1) tint) tint) (tptr (tarray (Tstruct save_file._SaveFile noattr) 2)))
                        (tarray (Tstruct save_file._SaveFile noattr) 2)) (Econst_int (Int.repr 0) tint) (tptr (Tstruct save_file._SaveFile noattr)))
                        (Tstruct save_file._SaveFile noattr)) save_file._flags tuint))
      (fun _ _ _ => False)); [| | intros; contradiction | exact Hex | |].
    - clear Hex Hcore; intros le mx id rhs v (Hu & Hfnx & H1 & H4) Hps Hv; split; [exact Hu | split; [exact Hfnx | split]].
      + destruct (Pos.eq_dec id save_file._t'1) as [-> | Hne];
          [specialize (Hps (or_introl eq_refl)); subst rhs; pose proof (ose_eval_gshort _ _ _ _ _ _ _ Hs_fn Hfnx Hv) as ->; right; apply PTree.gss
          | rewrite PTree.gso by (exact (not_eq_sym Hne)); exact H1].
      + destruct (Pos.eq_dec id save_file._t'4) as [-> | Hne];
          [specialize (Hps (or_intror eq_refl)); subst rhs; pose proof (ose_eval_gshort _ _ _ _ _ _ _ Hs_fn Hfnx Hv) as ->; right; apply PTree.gss
          | rewrite PTree.gso by (exact (not_eq_sym Hne)); exact H4].
    - clear Hex Hcore; intros le mx lhs rhs b o bf v v' my (Hu & Hfnx & H1 & H4) [-> | (id & Hid & ->)] Hl _ _ Ha.
      + destruct (ose_gvar_store_other _ _ _ _ b_save save_file._gSaveFileModified _ _ _ _ _ _ (PTree.gempty _ _) Hs_sb ltac:(discriminate) Hl Ha) as (_ & Hub & Hoth).
        split; [eapply Mem.unchanged_on_trans; [exact Hu | eapply Mem.unchanged_on_implies; [exact Hub | intros ? ? [-> _]; reflexivity]]
               | split; [eapply Mem.load_unchanged_on; [exact (Hoth b_sfn save_file._gCurrSaveFileNum Hs_fn ltac:(discriminate)) | intros ? _; reflexivity | exact Hfnx] | split; assumption]].
      + assert (Hne_sfn : b_sfn <> b_save) by (intros ->; assert (save_file._gCurrSaveFileNum = save_file._gSaveBuffer) by (eapply Genv.genv_vars_inj; eassumption); discriminate).
        assert (Hlt : le ! id = Some (Vint (Int.repr fn_z)))
          by (destruct Hid as [-> | ->]; [destruct H1 as [Hu1 | Hs]; [exfalso; exact (ose_vundef_sub_absurd _ _ _ _ _ _ _ Hu1 Hl) | exact Hs]
                                        | destruct H4 as [Hu4 | Hs]; [exfalso; exact (ose_vundef_sub_absurd _ _ _ _ _ _ _ Hu4 Hl) | exact Hs]]).
        destruct (ose_sf_field_store (globalenv lp) le mx b_save (Ebinop Osub (Etempvar id tshort) (Econst_int (Int.repr 1) tint) tint)
                    (fn_z - 1) save_file._flags tuint Mint32 8 4 my b o bf v' Hce Hs_sb eq_refl (ose_sub1 _ _ _ _ _ Hlt Hfn_r) ltac:(lia)
                    (ex_intro _ sf (conj Hsf (conj Usf Hf_flags))) (fun f0 c0 Hf0 Hc0 => ltac:(unfold jrb_star3_save_ofs; lia)) eq_refl eq_refl Hl Ha ltac:(lia)) as [Hu1 Hoth].
        split; [eapply Mem.unchanged_on_trans; [exact Hu | exact Hu1]
               | split; [eapply Mem.load_unchanged_on; [exact (Hoth b_sfn Hne_sfn) | intros ? _; reflexivity | exact Hfnx] | split; assumption]].
    - cbn [fn_body save_file.f_save_file_clear_flags stmt_ok]; repeat split;
        try (intros [E | E]; discriminate E); try reflexivity;
        [right; exists save_file._t'4; split; [right; reflexivity | reflexivity]
        | right; exists save_file._t'1; split; [left; reflexivity | reflexivity]
        | left; reflexivity].
    - split; [apply Mem.unchanged_on_refl | split; [exact Hfn | split; left; reflexivity]]. }
  destruct Hinv as [Hu _]; split; [exact Hu | exact (all4_star3_preserved_by_unchanged _ _ _ Hu)].
Qed.


(** **THEOREM 3 (`op_save_file_set_cannon_unlocked_preserves_all4`)**:
    FULL `ClightBigstep.eval_funcall` on `save_file.f_save_file_set_cannon_unlocked`! *)
Theorem op_save_file_set_cannon_unlocked_preserves_all4 :
  forall lp m b_save b_sfn b_crs fn_z crs_z t m' vres,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gCurrSaveFileNum = Some b_sfn ->
    Genv.find_symbol (globalenv lp) save_file._gCurrCourseNum = Some b_crs ->
    Mem.load Mint16signed m b_sfn 0 = Some (Vint (Int.repr fn_z)) ->
    Mem.load Mint16signed m b_crs 0 = Some (Vint (Int.repr crs_z)) -> 1 <= fn_z <= 4 -> 0 <= crs_z < 25 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_set_cannon_unlocked) nil t m' vres ->
    all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m'.
Proof.
  intros lp m b_save b_sfn b_crs fn_z crs_z t m' vres Hcore Hs_sb Hs_fn Hs_cr Hfn Hcr Hfn_r Hcr_r Hfc Hall.
  pose proof (jrb_linked_core_has_save_full_cenv lp Hcore) as Hce.
  pose proof Hce as (_ & sf & _ & _ & _ & Hsf & _ & _ & _ & Usf & _ & _ & _ & _ & _ & _ & _ & Hf_flags & Hf_stars & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_set_cannon_unlocked _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  assert (Hne_sfn : b_sfn <> b_save) by (intros ->; assert (save_file._gCurrSaveFileNum = save_file._gSaveBuffer) by (eapply Genv.genv_vars_inj; eassumption); discriminate).
  set (I := fun (le : temp_env) (mx : mem) =>
    all4_jrb_star3_bit0 b_save mx /\
    Mem.load Mint16signed mx b_sfn 0 = Some (Vint (Int.repr fn_z)) /\
    Mem.load Mint16signed mx b_crs 0 = Some (Vint (Int.repr crs_z)) /\
    (forall id, (id = save_file._t'1 \/ id = save_file._t'4 \/ id = save_file._t'6) -> le ! id = Some Vundef \/ le ! id = Some (Vint (Int.repr fn_z))) /\
    (forall id, (id = save_file._t'5 \/ id = save_file._t'7) -> le ! id = Some Vundef \/ le ! id = Some (Vint (Int.repr crs_z))) /\
    (forall ob, le ! save_file._t'8 = Some (Vint ob) -> crs_z = 2 -> Int.and ob (Int.repr 4) = Int.zero)).
  assert (Hinv : I le' m').
  { eapply (exec_stmt_inv (globalenv lp) empty_env I
      (fun id rhs =>
         ((id = save_file._t'1 \/ id = save_file._t'4 \/ id = save_file._t'6) -> rhs = Evar save_file._gCurrSaveFileNum tshort) /\
         ((id = save_file._t'5 \/ id = save_file._t'7) -> rhs = Evar save_file._gCurrCourseNum tshort) /\
         (id = save_file._t'8 -> rhs = Ederef (Ebinop Oadd (Efield (Ederef (Ebinop Oadd (Ederef (Ebinop Oadd
            (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr)) save_file._files (tarray (tarray (Tstruct save_file._SaveFile noattr) 2) 4))
            (Ebinop Osub (Etempvar save_file._t'6 tshort) (Econst_int (Int.repr 1) tint) tint) (tptr (tarray (Tstruct save_file._SaveFile noattr) 2)))
            (tarray (Tstruct save_file._SaveFile noattr) 2)) (Econst_int (Int.repr 0) tint) (tptr (Tstruct save_file._SaveFile noattr)))
            (Tstruct save_file._SaveFile noattr)) save_file._courseStars (tarray tuchar 25)) (Etempvar save_file._t'7 tshort) (tptr tuchar)) tuchar))
      (fun lhs rhs =>
         (lhs = Evar save_file._gSaveFileModified tschar) \/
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
    - clear Hex Hcore Hfc; intros le mx id rhs v (HaX & HfnX & HcrX & Hfids & Hcids & H8) (Hp1 & Hp2 & Hp3) Hv.
      split; [exact HaX | split; [exact HfnX | split; [exact HcrX | split; [| split]]]].
      + intros id0 Hid0; destruct (Pos.eq_dec id id0) as [-> | Hne];
          [pose proof (ose_eval_gshort _ _ _ _ _ _ _ Hs_fn HfnX ltac:(rewrite <- (Hp1 Hid0); exact Hv)) as ->; right; apply PTree.gss
          | rewrite PTree.gso by (exact (not_eq_sym Hne)); exact (Hfids id0 Hid0)].
      + intros id0 Hid0; destruct (Pos.eq_dec id id0) as [-> | Hne];
          [pose proof (ose_eval_gshort _ _ _ _ _ _ _ Hs_cr HcrX ltac:(rewrite <- (Hp2 Hid0); exact Hv)) as ->; right; apply PTree.gss
          | rewrite PTree.gso by (exact (not_eq_sym Hne)); exact (Hcids id0 Hid0)].
      + destruct (Pos.eq_dec id save_file._t'8) as [-> | Hne]; [| intros ob E; rewrite PTree.gso in E by (exact (not_eq_sym Hne)); exact (H8 ob E)].
        specialize (Hp3 eq_refl); subst rhs; inv Hv.
        assert (H6 : le ! save_file._t'6 = Some (Vint (Int.repr fn_z))).
        { destruct (Hfids save_file._t'6 (or_intror (or_intror eq_refl))) as [Hu | Hs]; [| exact Hs].
          exfalso; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
            inv Hl; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv He; lazymatch goal with Hl2 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl2; [| cbn [typeof] in *; discriminate] end end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He; lazymatch goal with Hl2 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl2 end end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int _ _) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He; lazymatch goal with Hl2 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl2 end end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd (Efield _ _ _) _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He; [lazymatch goal with E : le ! save_file._t'6 = Some _ |- _ => rewrite Hu in E; inv E end; lazymatch goal with Hs0 : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs0; unfold sem_binary_operation, sem_sub, sem_binarith, classify_sub, classify_binarith, sem_cast, classify_cast in Hs0; rewrite !obj_ptr64_false in Hs0; cbn in Hs0; discriminate end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end end. }
        assert (H7 : le ! save_file._t'7 = Some (Vint (Int.repr crs_z))).
        { destruct (Hcids save_file._t'7 (or_intror eq_refl)) as [Hu | Hs]; [| exact Hs].
          exfalso; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
            inv Hl; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._t'7 _) _ |- _ => inv He; [lazymatch goal with E : le ! save_file._t'7 = Some _ |- _ => rewrite Hu in E; inv E end; lazymatch goal with Hs0 : sem_binary_operation _ _ ?v1 _ Vundef _ _ = Some _ |- _ => cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int tshort] in Hs0; rewrite ?obj_ptr64_false in Hs0; destruct v1; discriminate end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end end. }
        lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
          eapply ose_arr_elem_addr in Hl; [destruct Hl as (Hb0 & Ho & Hbf0); subst | exact Hce | exact Hs_sb | reflexivity | exact (ose_sub1 _ _ _ _ _ H6 Hfn_r) | lia | right; reflexivity | intros ? Hv0; inv Hv0; [lazymatch goal with E : le ! save_file._t'7 = Some _ |- _ => rewrite H7 in E; inv E; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] | lia | exact (ex_intro _ sf (conj Hsf (conj Usf Hf_stars))) | lia] end.
        lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
          inv Hd; [lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [typeof access_mode tuchar] in Hm; injection Hm as <- end
                  | lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [typeof access_mode tuchar] in Hm; discriminate end
                  | lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [typeof access_mode tuchar] in Hm; discriminate end] end.
        lazymatch goal with Hld : Mem.loadv _ _ _ = Some _ |- _ => unfold Mem.loadv in Hld; rewrite Ho in Hld end.
        intros ob E Hc2; rewrite PTree.gss in E; injection E as ->; subst crs_z.
        destruct (HaX (fn_z - 1) 0 ltac:(lia) ltac:(lia)) as (sb & Hls & Hbit).
        unfold jrb_star3_save_ofs in Hls; replace (112 * (fn_z - 1) + 56 * 0 + 14) with (112 * (fn_z - 1) + 12 + 2) in Hls by lia.
        lazymatch goal with Hld : Mem.load Mint8unsigned mx b_save _ = Some (Vint ob) |- _ => rewrite Hld in Hls; injection Hls as <-; exact Hbit end.
    - clear Hex Hcore Hfc; intros le mx lhs rhs b o bf v v' my (HaX & HfnX & HcrX & Hfids & Hcids & H8) [-> | [-> | [-> ->]]] Hl Hr Hc Ha.
      + destruct (ose_gvar_store_other _ _ _ _ b_save save_file._gSaveFileModified _ _ _ _ _ _ (PTree.gempty _ _) Hs_sb ltac:(discriminate) Hl Ha) as (_ & Hub & Hoth).
        split; [eapply all4_star3_preserved_by_unchanged; [eapply Mem.unchanged_on_implies; [exact Hub | intros ? ? [-> _]; reflexivity] | exact HaX]
               | split; [eapply Mem.load_unchanged_on; [exact (Hoth b_sfn save_file._gCurrSaveFileNum Hs_fn ltac:(discriminate)) | intros ? _; reflexivity | exact HfnX]
               | split; [eapply Mem.load_unchanged_on; [exact (Hoth b_crs save_file._gCurrCourseNum Hs_cr ltac:(discriminate)) | intros ? _; reflexivity | exact HcrX]
               | split; [exact Hfids | split; [exact Hcids | exact H8]]]]].
      + assert (H1 : le ! save_file._t'1 = Some (Vint (Int.repr fn_z)))
          by (destruct (Hfids save_file._t'1 (or_introl eq_refl)) as [Hu | Hs]; [exfalso; exact (ose_vundef_sub_absurd _ _ _ _ _ _ _ Hu Hl) | exact Hs]).
        assert (Hne_cr : b_crs <> b_save) by (intros ->; assert (save_file._gCurrCourseNum = save_file._gSaveBuffer) by (eapply Genv.genv_vars_inj; eassumption); discriminate).
        destruct (ose_sf_field_store (globalenv lp) le mx b_save (Ebinop Osub (Etempvar save_file._t'1 tshort) (Econst_int (Int.repr 1) tint) tint)
                    (fn_z - 1) save_file._flags tuint Mint32 8 4 my b o bf v' Hce Hs_sb eq_refl (ose_sub1 _ _ _ _ _ H1 Hfn_r) ltac:(lia)
                    (ex_intro _ sf (conj Hsf (conj Usf Hf_flags))) (fun f0 c0 Hf0 Hc0 => ltac:(unfold jrb_star3_save_ofs; lia)) eq_refl eq_refl Hl Ha ltac:(lia)) as [Hu1 Hoth].
        split; [exact (all4_star3_preserved_by_unchanged _ _ _ Hu1 HaX)
               | split; [eapply Mem.load_unchanged_on; [exact (Hoth b_sfn Hne_sfn) | intros ? _; reflexivity | exact HfnX]
               | split; [eapply Mem.load_unchanged_on; [exact (Hoth b_crs Hne_cr) | intros ? _; reflexivity | exact HcrX]
               | split; [exact Hfids | split; [exact Hcids | exact H8]]]]].
      + (* courseStars[crs_z] |= (1 << 7) *)
        assert (H4 : le ! save_file._t'4 = Some (Vint (Int.repr fn_z))).
        { destruct (Hfids save_file._t'4 (or_intror (or_introl eq_refl))) as [Hu | Hs]; [| exact Hs].
          exfalso; inv Hl; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv He; lazymatch goal with Hl2 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl2; [| cbn [typeof] in *; discriminate] end end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He; lazymatch goal with Hl2 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl2 end end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int _ _) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He; lazymatch goal with Hl2 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl2 end end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd (Efield _ _ _) _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He; [lazymatch goal with E : le ! save_file._t'4 = Some _ |- _ => rewrite Hu in E; inv E end; lazymatch goal with Hs0 : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs0; unfold sem_binary_operation, sem_sub, sem_binarith, classify_sub, classify_binarith, sem_cast, classify_cast in Hs0; rewrite !obj_ptr64_false in Hs0; cbn in Hs0; discriminate end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end. }
        assert (H5 : le ! save_file._t'5 = Some (Vint (Int.repr crs_z))).
        { destruct (Hcids save_file._t'5 (or_introl eq_refl)) as [Hu | Hs]; [| exact Hs].
          exfalso; inv Hl; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._t'5 _) _ |- _ => inv He; [lazymatch goal with E : le ! save_file._t'5 = Some _ |- _ => rewrite Hu in E; inv E end; lazymatch goal with Hs0 : sem_binary_operation _ _ ?v1 _ Vundef _ _ = Some _ |- _ => cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int tshort] in Hs0; rewrite ?obj_ptr64_false in Hs0; destruct v1; discriminate end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end. }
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
        assert (Hne_cr : b_crs <> b_save) by (intros ->; assert (save_file._gCurrCourseNum = save_file._gSaveBuffer) by (eapply Genv.genv_vars_inj; eassumption); discriminate).
        assert (Hbit_ob : crs_z = 2 -> Int.and ob (Int.repr 4) = Int.zero)
          by (lazymatch goal with Hl8 : le ! save_file._t'8 = Some (Vint ob) |- _ => exact (H8 ob Hl8) end).
        split; [eapply (store_star3_byte_preserves_all4 b_save mx (fn_z - 1) crs_z); [lia | lia | intro Hc2; exact (jrb_star3_bit2_preserved_by_zero_ext_or ob (Int.shl (Int.repr 1) (Int.repr 7)) (Hbit_ob Hc2) ltac:(vm_compute; reflexivity)) | exact Hst | exact HaX]
               | split; [rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact HfnX | left; exact Hne_sfn]
               | split; [rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact HcrX | left; exact Hne_cr]
               | split; [exact Hfids | split; [exact Hcids | exact H8]]]]].
    - cbn [fn_body save_file.f_save_file_set_cannon_unlocked stmt_ok]; repeat split;
        try (intros [E | [E | E]]; discriminate E); try (intros [E | E]; discriminate E); try (intro E; discriminate E); try reflexivity;
        [right; right; split; reflexivity | right; left; reflexivity | left; reflexivity].
    - split; [exact Hall | split; [exact Hfn | split; [exact Hcr | split; [intros id0 [-> | [-> | ->]]; left; reflexivity
                                                                         | split; [intros id0 [-> | ->]; left; reflexivity
                                                                                  | intros ob E; cbn in E; discriminate E]]]]]. }
  exact (proj1 Hinv).
Qed.

(* ======================================================================= *)
(* 5. `save_file_set_star_flags` + External Resolution + Age Helpers       *)
(* ======================================================================= *)

Theorem op_save_file_set_star_flags_preserves_all4 :
  forall lp m b_save fi ci starFlags t m' vres,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    0 <= fi < 4 -> -1 <= ci < 25 ->
    (ci = 2 -> Int.and starFlags (Int.repr 4) = Int.zero) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_set_star_flags)
      [Vint (Int.repr fi); Vint (Int.repr ci); Vint starFlags] t m' vres ->
    (all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m') /\
    (forall id b_id, Genv.find_symbol (globalenv lp) id = Some b_id ->
       id <> save_file._gSaveBuffer -> id <> save_file._gSaveFileModified ->
       Mem.unchanged_on (fun b _ => b = b_id) m m').
Proof.
  intros lp m b_save fi ci starFlags t m' vres Hcore Hs_sb Hfi Hci Hsafe Hfc.
  pose proof (jrb_linked_core_has_save_full_cenv lp Hcore) as Hce.
  pose proof Hce as (_ & sf & _ & _ & _ & Hsf & _ & _ & _ & Usf & _ & _ & _ & _ & _ & _ & _ & Hf_flags & Hf_stars & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_set_star_flags _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  set (I := fun (le : temp_env) (mx : mem) =>
    (all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save mx) /\
    (forall id b_id, Genv.find_symbol (globalenv lp) id = Some b_id ->
       id <> save_file._gSaveBuffer -> id <> save_file._gSaveFileModified ->
       Mem.unchanged_on (fun b _ => b = b_id) m mx) /\
    le ! save_file._fileIndex = Some (Vint (Int.repr fi)) /\
    le ! save_file._courseIndex = Some (Vint (Int.repr ci)) /\
    le ! save_file._starFlags = Some (Vint starFlags) /\
    (forall ob, all4_jrb_star3_bit0 b_save m -> le ! save_file._t'2 = Some (Vint ob) -> ci = 2 -> Int.and ob (Int.repr 4) = Int.zero)).
  assert (Hinv : I le' m').
  { eapply (exec_stmt_inv (globalenv lp) empty_env I
      (fun id rhs =>
         id <> save_file._fileIndex /\ id <> save_file._courseIndex /\ id <> save_file._starFlags /\
         (id = save_file._t'2 -> rhs = Ederef (Ebinop Oadd (Efield (Ederef (Ebinop Oadd (Ederef (Ebinop Oadd
            (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr)) save_file._files (tarray (tarray (Tstruct save_file._SaveFile noattr) 2) 4))
            (Etempvar save_file._fileIndex tint) (tptr (tarray (Tstruct save_file._SaveFile noattr) 2)))
            (tarray (Tstruct save_file._SaveFile noattr) 2)) (Econst_int (Int.repr 0) tint) (tptr (Tstruct save_file._SaveFile noattr)))
            (Tstruct save_file._SaveFile noattr)) save_file._courseStars (tarray tuchar 25)) (Etempvar save_file._courseIndex tint) (tptr tuchar)) tuchar))
      (fun lhs rhs =>
         (lhs = Evar save_file._gSaveFileModified tschar) \/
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
    - clear Hex Hcore Hfc; intros le mx id rhs v (HaX & HothI & HfiL & HciL & HsfL & H2) (Hn1 & Hn2 & Hn3 & Hp2) Hv.
      split; [exact HaX | split; [exact HothI | split; [rewrite PTree.gso by (exact (not_eq_sym Hn1)); exact HfiL
                                 | split; [rewrite PTree.gso by (exact (not_eq_sym Hn2)); exact HciL
                                          | split; [rewrite PTree.gso by (exact (not_eq_sym Hn3)); exact HsfL |]]]]].
      destruct (Pos.eq_dec id save_file._t'2) as [-> | Hne]; [| intros ob Hall E; rewrite PTree.gso in E by (exact (not_eq_sym Hne)); exact (H2 ob Hall E)].
      specialize (Hp2 eq_refl); subst rhs; inv Hv.
      lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
        eapply ose_arr_elem_addr in Hl; [destruct Hl as (Hb0 & Ho & Hbf0); subst | exact Hce | exact Hs_sb | reflexivity
          | intros ? Hv0; inv Hv0; [lazymatch goal with E : le ! save_file._fileIndex = Some _ |- _ => rewrite HfiL in E; inv E; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] | exact Hfi
          | left; reflexivity
          | intros ? Hv0; inv Hv0; [lazymatch goal with E : le ! save_file._courseIndex = Some _ |- _ => rewrite HciL in E; inv E; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] | exact Hci
          | exact (ex_intro _ sf (conj Hsf (conj Usf Hf_stars))) | lia] end.
      lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
        inv Hd; [lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [typeof access_mode tuchar] in Hm; injection Hm as <- end
                | lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [typeof access_mode tuchar] in Hm; discriminate end
                | lazymatch goal with Hm : access_mode _ = _ |- _ => cbn [typeof access_mode tuchar] in Hm; discriminate end] end.
      lazymatch goal with Hld : Mem.loadv _ _ _ = Some _ |- _ => unfold Mem.loadv in Hld; rewrite Ho in Hld end.
      intros ob Hall E Hc2; rewrite PTree.gss in E; injection E as ->; subst ci.
      destruct (HaX Hall fi 0 Hfi ltac:(lia)) as (sb & Hls & Hbit).
      unfold jrb_star3_save_ofs in Hls; replace (112 * fi + 56 * 0 + 14) with (112 * fi + 12 + 2) in Hls by lia.
      lazymatch goal with Hld : Mem.load Mint8unsigned mx b_save _ = Some (Vint ob) |- _ => rewrite Hld in Hls; injection Hls as <-; exact Hbit end.
    - clear Hex Hcore Hfc; intros le mx lhs rhs b o bf v v' my (HaX & HothI & HfiL & HciL & HsfL & H2) [-> | [-> | [-> ->]]] Hl Hr Hc Ha.
      + destruct (ose_gvar_store_other _ _ _ _ b_save save_file._gSaveFileModified _ _ _ _ _ _ (PTree.gempty _ _) Hs_sb ltac:(discriminate) Hl Ha) as (_ & Hub & Hoth).
        split; [intro Hall; eapply all4_star3_preserved_by_unchanged; [eapply Mem.unchanged_on_implies; [exact Hub | intros ? ? [-> _]; reflexivity] | exact (HaX Hall)]
               | split; [intros id0 b0 Hs0 Hn1 Hn2; eapply Mem.unchanged_on_trans; [exact (HothI id0 b0 Hs0 Hn1 Hn2) | exact (Hoth b0 id0 Hs0 (not_eq_sym Hn2))] | repeat split; assumption]].
      + destruct (ose_sf_field_store (globalenv lp) le mx b_save (Etempvar save_file._fileIndex tint) fi save_file._flags tuint Mint32 8 4 my b o bf v' Hce Hs_sb eq_refl
                    (fun v0 Hv0 => ltac:(inv Hv0; [lazymatch goal with E : le ! save_file._fileIndex = Some _ |- _ => rewrite HfiL in E; inv E; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end])) Hfi
                    (ex_intro _ sf (conj Hsf (conj Usf Hf_flags))) (fun f0 c0 Hf0 Hc0 => ltac:(unfold jrb_star3_save_ofs; lia)) eq_refl eq_refl Hl Ha ltac:(lia)) as [Hu1 Hoth].
        split; [intro Hall; exact (all4_star3_preserved_by_unchanged _ _ _ Hu1 (HaX Hall))
               | split; [intros id0 b0 Hs0 Hn1 Hn2; assert (Hneb : b0 <> b_save) by (intros ->; apply Hn1; eapply Genv.genv_vars_inj; eassumption); eapply Mem.unchanged_on_trans; [exact (HothI id0 b0 Hs0 Hn1 Hn2) | exact (Hoth b0 Hneb)] | repeat split; assumption]].
      + eapply ose_arr_elem_addr in Hl; [destruct Hl as (Hb0 & Ho & Hbf0); subst | exact Hce | exact Hs_sb | reflexivity
          | intros ? Hv0; inv Hv0; [lazymatch goal with E : le ! save_file._fileIndex = Some _ |- _ => rewrite HfiL in E; inv E; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] | exact Hfi
          | left; reflexivity
          | intros ? Hv0; inv Hv0; [lazymatch goal with E : le ! save_file._courseIndex = Some _ |- _ => rewrite HciL in E; inv E; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] | exact Hci
          | exact (ex_intro _ sf (conj Hsf (conj Usf Hf_stars))) | lia].
        inv Hr; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
          lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._t'2 _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._starFlags _) _ |- _ => inv He; [lazymatch goal with E : le ! save_file._starFlags = Some _ |- _ => rewrite HsfL in E; injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with Hs2 : sem_binary_operation _ Oor ?v2 _ _ _ _ = Some _ |- _ => destruct v2 as [| ob | | | |]; cbn [typeof] in Hs2; unfold sem_binary_operation, sem_or, sem_binarith, classify_binarith, sem_cast, classify_cast in Hs2; rewrite !obj_ptr64_false in Hs2; cbn in Hs2; inv Hs2 end;
          cbn [typeof] in Hc; unfold sem_cast, classify_cast, cast_int_int in Hc; rewrite !obj_ptr64_false in Hc; cbn in Hc; inv Hc.
        pose proof (ose_tuchar_store _ _ _ _ _ _ Ha) as Hst; rewrite Ho in Hst.
        assert (Hbit_ob : all4_jrb_star3_bit0 b_save m -> ci = 2 -> Int.and ob (Int.repr 4) = Int.zero)
          by (lazymatch goal with Hl2 : le ! save_file._t'2 = Some (Vint ob) |- _ => exact (fun Hall => H2 ob Hall Hl2) end).
        split; [intro Hall; eapply (store_star3_byte_preserves_all4 b_save mx fi ci); [exact Hfi | exact Hci | intro Hc2; exact (jrb_star3_bit2_preserved_by_zero_ext_or ob starFlags (Hbit_ob Hall Hc2) (Hsafe Hc2)) | exact Hst | exact (HaX Hall)]
               | split; [intros id0 b0 Hs0 Hn1 Hn2; assert (Hneb : b0 <> b_save) by (intros ->; apply Hn1; eapply Genv.genv_vars_inj; eassumption); eapply Mem.unchanged_on_trans; [exact (HothI id0 b0 Hs0 Hn1 Hn2) | eapply Mem.store_unchanged_on; [exact Hst | intros ? _ ->; exact (not_eq_sym Hneb eq_refl)]] | repeat split; assumption]].
    - cbn [fn_body save_file.f_save_file_set_star_flags stmt_ok]; repeat split;
        try (intro E; discriminate E); try reflexivity;
        [right; left; reflexivity | right; right; split; reflexivity | right; left; reflexivity | left; reflexivity].
    - split; [intro Hall; exact Hall | split; [intros; apply Mem.unchanged_on_refl | split; [reflexivity | split; [reflexivity | split; [reflexivity | intros ob _ E; cbn in E; discriminate E]]]]]. }
  destruct Hinv as (Ha & HothI & _); split; [exact Ha | exact HothI].
Qed.


Local Lemma ose_menu_ages_store :
  forall ge le m b_save fi m' b o bf v',
    cenv_has_save_full ge -> Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    le ! save_file._fileIndex = Some (Vint (Int.repr fi)) -> 0 <= fi < 4 ->
    eval_lvalue ge empty_env le m
      (Ederef (Ebinop Oadd
        (Efield (Ederef (Ebinop Oadd
          (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr))
            save_file._menuData (tarray (Tstruct save_file._MainMenuSaveData noattr) 2))
          (Econst_int (Int.repr 0) tint) (tptr (Tstruct save_file._MainMenuSaveData noattr)))
          (Tstruct save_file._MainMenuSaveData noattr)) save_file._coinScoreAges (tarray tuint 4))
        (Etempvar save_file._fileIndex tint) (tptr tuint)) tuint) b o bf ->
    assign_loc ge tuint m b o bf v' m' ->
    Mem.unchanged_on (fun b0 o0 => b0 <> b_save \/ o0 < 448) m m'.
Proof.
  intros ge le m b_save fi m' b o bf v' Hce Hs HfiL Hfi Hl Ha.
  destruct Hce as (sb & _ & mm & _ & Hsb & _ & Hmm & _ & Usb & _ & Umm & _ & _ & Hmm_sz & _ & _ & Hf_menu & _ & _ & _ & Hf_ages & _).
  inv Hl; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._fileIndex _) _ |- _ => inv He; [rewrite HfiL in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  lazymatch goal with Hf : eval_expr _ _ _ _ (Efield _ save_file._coinScoreAges _) _ |- _ =>
    inv Hf; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate; try (lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end;
    lazymatch goal with Hlf : eval_lvalue _ _ _ _ (Efield _ save_file._coinScoreAges _) _ _ _ |- _ => inv Hlf; [| cbn [typeof] in *; discriminate] end end.
  lazymatch goal with Hed : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
    inv Hed; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate; try (lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end;
    lazymatch goal with Hld : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hld end end.
  lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int _ _) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  lazymatch goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ => inv Hc; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  lazymatch goal with Hf : eval_expr _ _ _ _ (Efield _ save_file._menuData _) _ |- _ =>
    inv Hf; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate; try (lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end;
    lazymatch goal with Hlf : eval_lvalue _ _ _ _ (Efield _ save_file._menuData _) _ _ _ |- _ => inv Hlf; [| cbn [typeof] in *; discriminate] end end.
  lazymatch goal with Hv : eval_expr _ _ _ _ (Evar save_file._gSaveBuffer _) _ |- _ =>
    inv Hv; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate; try (lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end;
    lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Evar save_file._gSaveBuffer _) _ _ _ |- _ => inv Hlv; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | rewrite Hs in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end] end end.
  repeat (lazymatch goal with Et : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Et; injection Et as <- <- end);
  repeat (lazymatch goal with Et : Tstruct _ _ = Tstruct _ _ |- _ => injection Et as <- <- end);
  rewrite Hsb, Hmm in *; repeat (lazymatch goal with E : Some _ = Some _ |- _ => inv E end);
  rewrite Hf_menu, Hf_ages in *; repeat (lazymatch goal with E : OK _ = OK _ |- _ => symmetry in E; inv E end).
  lazymatch goal with Hbo : sem_binary_operation _ Oadd _ _ (Vint (Int.repr 0)) _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int tint] in Hbo; rewrite ?obj_ptr64_false in Hbo; cbn in Hbo; rewrite ?Hmm_sz in Hbo; inv Hbo end.
  lazymatch goal with Hbo : sem_binary_operation _ Oadd _ _ (Vint (Int.repr fi)) _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int tint tuint sizeof] in Hbo; rewrite ?obj_ptr64_false in Hbo; inv Hbo end.
  inv Ha; cbn [access_mode tuint] in *; try discriminate; lazymatch goal with E : By_value _ = By_value _ |- _ => injection E as <- end; unfold Mem.storev in *.
  eapply Mem.store_unchanged_on; [eassumption | intros o0 Ho0 [Hne | Hlt]; [exact (Hne eq_refl) |]].
  cbn [size_chunk] in Ho0; unfold Ptrofs.of_ints in Ho0; rewrite !Int.signed_repr in Ho0 by (destruct ose_int_bounds as (? & ? & _); lia);
  change (Ptrofs.repr 0) with Ptrofs.zero in Ho0; rewrite ?Ptrofs.mul_zero, ?Ptrofs.add_zero, ?Ptrofs.add_zero_l in Ho0;
  unfold Ptrofs.mul in Ho0; rewrite ?(Ptrofs.unsigned_repr 4), ?(Ptrofs.unsigned_repr fi), !ose_ptrofs_add_repr, Ptrofs.unsigned_repr in Ho0 by (rewrite obj_ptrofs_max_unsigned; lia); lia.
Qed.

Lemma op_set_coin_score_age_unchanged :
  forall lp m b_save fi ci_v age_v t m' vres,
    jrb_linked_core lp -> Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    0 <= fi < 4 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_set_coin_score_age) [Vint (Int.repr fi); ci_v; age_v] t m' vres ->
    Mem.unchanged_on (fun b o => b <> b_save \/ o < 448) m m'.
Proof.
  intros lp m b_save fi ci_v age_v t m' vres Hcore Hs_sb Hfi Hfc.
  pose proof (jrb_linked_core_has_save_full_cenv lp Hcore) as Hce.
  destruct (eval_funcall_no_vars_body _ _ save_file.f_set_coin_score_age _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  set (I := fun (le : temp_env) (mx : mem) => Mem.unchanged_on (fun b o => b <> b_save \/ o < 448) m mx /\ le ! save_file._fileIndex = Some (Vint (Int.repr fi))).
  assert (Hinv : I le' m').
  { eapply (exec_stmt_inv (globalenv lp) empty_env I
      (fun id _ => id <> save_file._fileIndex)
      (fun lhs _ => lhs = Ederef (Ebinop Oadd
        (Efield (Ederef (Ebinop Oadd
          (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr))
            save_file._menuData (tarray (Tstruct save_file._MainMenuSaveData noattr) 2))
          (Econst_int (Int.repr 0) tint) (tptr (Tstruct save_file._MainMenuSaveData noattr)))
          (Tstruct save_file._MainMenuSaveData noattr)) save_file._coinScoreAges (tarray tuint 4))
        (Etempvar save_file._fileIndex tint) (tptr tuint)) tuint)
      (fun _ _ _ => False)); [| | intros; contradiction | exact Hex | |].
    - clear Hex Hcore Hfc; intros le mx id rhs v [Hu HfiL] Hne _; split; [exact Hu | rewrite PTree.gso by (exact (not_eq_sym Hne)); exact HfiL].
    - clear Hex Hcore Hfc; intros le mx lhs rhs b o bf v v' my [Hu HfiL] -> Hl _ _ Ha.
      split; [eapply Mem.unchanged_on_trans; [exact Hu | exact (ose_menu_ages_store _ _ _ _ _ _ _ _ _ _ Hce Hs_sb HfiL Hfi Hl Ha)] | exact HfiL].
    - cbn [fn_body save_file.f_set_coin_score_age stmt_ok]; repeat split; try (intro E; discriminate E); reflexivity.
    - split; [apply Mem.unchanged_on_refl | reflexivity]. }
  exact (proj1 Hinv).
Qed.


Lemma op_touch_coin_score_age_unchanged :
  forall lp m b_save b_mmod fi ci_v t m' vres,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gMainMenuDataModified = Some b_mmod ->
    0 <= fi < 4 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_touch_coin_score_age) [Vint (Int.repr fi); ci_v] t m' vres ->
    Mem.unchanged_on (fun b o => (b = b_save /\ o < 448) \/ (b <> b_save /\ b <> b_mmod)) m m'.
Proof.
  intros lp m b_save b_mmod fi ci_v t m' vres Hcore Hs_sb Hs_mm Hfi Hfc.
  pose proof (jrb_linked_core_resolves_all_save_fns lp Hcore) as Hfns.
  destruct Hfns as (_ & _ & _ & _ & Hr_get & _ & Hr_set & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_touch_coin_score_age _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  clear Hfc; set (P := fun b o => (b = b_save /\ o < 448) \/ (b <> b_save /\ b <> b_mmod)).
  cbn [fn_body save_file.f_touch_coin_score_age] in Hex.
  destruct (exec_seq_inv Hex) as [(t1 & le1 & m1 & t2 & _ & Hs1 & Hs2) | [Hne Hs1]];
    [| destruct (exec_seq_inv Hs1) as [(? & ? & ? & ? & _ & _ & Hset) | [_ Hcall]];
       [destruct (exec_set_inv Hset) as (? & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))
       | destruct (exec_call_inv Hcall) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))]].
  destruct (exec_seq_inv Hs1) as [(? & le1a & m1a & ? & _ & Hc1 & Hset1) | [Hne Hc1]];
    [| destruct (exec_call_inv Hc1) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_call_inv Hc1) as (? & ? & ? & vf1 & ? & fd1 & vr1 & _ & Ha1 & _ & Hff1 & _ & Hfc1 & -> & _).
  destruct (exec_set_inv Hset1) as (vca & _ & _ & -> & -> & _).
  pose proof (ose_call_resolve_lp Hr_get Ha1 Hff1) as ->.
  pose proof (proj1 (proj2 (proj2 (proj2 (sf_getters_readonly _ _ _ _ _ _ Hcore)))) Hfc1) as ->.
  destruct (exec_if_inv Hs2) as (? & b_if & _ & _ & Hbr).
  destruct b_if; [| destruct (exec_skip_inv Hbr) as (_ & _ & -> & _); apply Mem.unchanged_on_refl].
  set (I := fun (le : temp_env) (mx : mem) => Mem.unchanged_on P m mx /\ le ! save_file._fileIndex = Some (Vint (Int.repr fi)) /\ exists i0, le ! save_file._i = Some (Vint (Int.repr i0)) /\ 0 <= i0 <= 4).
  set (Ic := fun (le : temp_env) (mx : mem) => Mem.unchanged_on P m mx /\ le ! save_file._fileIndex = Some (Vint (Int.repr fi)) /\ exists i0, le ! save_file._i = Some (Vint (Int.repr i0)) /\ 0 <= i0 < 4).
  assert (Hlp_run : forall leA mA tA leB mB outA,
    exec_stmt function_entry2 (globalenv lp) empty_env leA mA
      (Ssequence (Sset save_file._i (Econst_int (Int.repr 0) tint))
        (Sloop (Ssequence (Sifthenelse (Ebinop Olt (Etempvar save_file._i tint) (Econst_int (Int.repr 4) tint) tint) Sskip Sbreak)
                 (Ssequence (Ssequence (Scall (Some save_file._t'2) (Evar save_file._get_coin_score_age (Tfunction (tint :: tint :: nil) tint cc_default))
                                          (Etempvar save_file._i tint :: Etempvar save_file._courseIndex tint :: nil))
                                       (Sset save_file._age (Etempvar save_file._t'2 tint)))
                            (Sifthenelse (Ebinop Olt (Etempvar save_file._age tuint) (Etempvar save_file._currentAge tuint) tint)
                              (Scall None (Evar save_file._set_coin_score_age (Tfunction (tint :: tint :: tint :: nil) tvoid cc_default))
                                (Etempvar save_file._i tint :: Etempvar save_file._courseIndex tint ::
                                 Ebinop Oadd (Etempvar save_file._age tuint) (Econst_int (Int.repr 1) tint) tuint :: nil)) Sskip)))
               (Sset save_file._i (Ebinop Oadd (Etempvar save_file._i tint) (Econst_int (Int.repr 1) tint) tint))))
      tA leB mB outA ->
    leA ! save_file._fileIndex = Some (Vint (Int.repr fi)) -> mA = m ->
    I leB mB /\ outA = Out_normal).
  { intros leA mA tA leB mB outA Hsq Hfi0 ->.
    destruct (exec_seq_inv Hsq) as [(? & leI & mI & ? & _ & Hset0 & Hlp) | [Hne Hset0]];
      [| destruct (exec_set_inv Hset0) as (? & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
    destruct (exec_set_inv Hset0) as (v0 & Hv0 & _ & -> & -> & _).
    inv Hv0; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end].
    eapply (exec_loop_inv (globalenv lp) empty_env I Ic) in Hlp;
      [exact Hlp | | | split; [apply Mem.unchanged_on_refl | split; [rewrite PTree.gso by discriminate; exact Hfi0 | exists 0; split; [apply PTree.gss | lia]]]].
    - intros leX mX tX leY mY outX (HuX & HfiX & i0 & Hi0 & Hr0) Hsb.
      destruct (exec_seq_inv Hsb) as [(? & leX1 & mX1 & ? & _ & Hif0 & Hbody) | [Hne Hif0]].
      + destruct (exec_if_inv Hif0) as (vlt & blt & Helt & Hblt & Hsk).
        destruct blt; [destruct (exec_skip_inv Hsk) as (_ & -> & -> & _)
                      | destruct (exec_break_inv Hsk) as (_ & _ & _ & Hbad); discriminate Hbad].
        assert (Hi_lt : 0 <= i0 < 4).
        { inv Helt; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
          lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._i _) _ |- _ => inv He; [lazymatch goal with E : leX ! save_file._i = Some _ |- _ => rewrite Hi0 in E; injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr 4) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with Hs : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_cmp, sem_binarith, classify_cmp, classify_binarith, sem_cast, classify_cast in Hs; rewrite !obj_ptr64_false in Hs; cbn in Hs; unfold Int.lt in Hs; rewrite !Int.signed_repr in Hs by (destruct ose_int_bounds as (? & ? & _); lia); destruct (zlt i0 4); inv Hs; [lia | unfold bool_val, classify_bool, Val.of_bool in Hblt; cbn in Hblt; rewrite ?Int.eq_true in Hblt; discriminate] end. }
        destruct (exec_seq_inv Hbody) as [(? & leX2 & mX2 & ? & _ & Hga & Hif2) | [Hne Hga]];
          [| destruct (exec_seq_inv Hga) as [(? & ? & ? & ? & _ & _ & HsA) | [_ HcA]];
             [destruct (exec_set_inv HsA) as (? & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))
             | destruct (exec_call_inv HcA) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))]].
        destruct (exec_seq_inv Hga) as [(? & leX1a & mX1a & ? & _ & HcA & HsA) | [Hne HcA]];
          [| destruct (exec_call_inv HcA) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
        destruct (exec_call_inv HcA) as (? & ? & ? & vfA & ? & fdA & vrA & _ & HaA & _ & HffA & _ & HfcA & -> & _).
        destruct (exec_set_inv HsA) as (vage & _ & _ & -> & -> & _).
        pose proof (ose_call_resolve_lp Hr_get HaA HffA) as ->.
        pose proof (proj1 (proj2 (proj2 (proj2 (sf_getters_readonly _ _ _ _ _ _ Hcore)))) HfcA) as ->.
        destruct (exec_if_inv Hif2) as (? & b2 & _ & _ & Hbr2).
        destruct b2.
        * destruct (exec_call_var_inv Hbr2) as (vfB & vargsB & fdB & vrB & HaB & HargsB & HffB & HfcB & -> & ->).
          pose proof (ose_call_resolve_lp Hr_set HaB HffB) as ->.
          inv HargsB; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._i _) _ |- _ => inv He; [lazymatch goal with E : _ ! save_file._i = Some _ |- _ => cbn [set_opttemp] in E; rewrite !PTree.gso, Hi0 in E by discriminate; inv E end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with Hca : sem_cast (Vint (Int.repr i0)) _ tint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
          lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end;
          lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
          lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
          pose proof (op_set_coin_score_age_unchanged _ _ _ _ _ _ _ _ _ Hcore Hs_sb Hi_lt HfcB) as HuB.
          split; [eapply Mem.unchanged_on_trans; [exact HuX | eapply Mem.unchanged_on_implies; [exact HuB | intros ? ? [[-> ?] | [? ?]]; [right; assumption | left; assumption]]]
                 | split; [cbn [set_opttemp]; rewrite !PTree.gso by discriminate; exact HfiX | exists i0; split; [cbn [set_opttemp]; rewrite !PTree.gso by discriminate; exact Hi0 | exact Hi_lt]]].
        * destruct (exec_skip_inv Hbr2) as (_ & -> & -> & ->).
          split; [exact HuX | split; [cbn [set_opttemp]; rewrite !PTree.gso by discriminate; exact HfiX | exists i0; split; [cbn [set_opttemp]; rewrite !PTree.gso by discriminate; exact Hi0 | exact Hi_lt]]].
      + destruct (exec_if_inv Hif0) as (? & blt & _ & _ & Hbr0).
        destruct blt; [destruct (exec_skip_inv Hbr0) as (_ & _ & _ & Hout); exact (False_ind _ (Hne Hout))
                      | destruct (exec_break_inv Hbr0) as (_ & -> & -> & ->); exact (conj HuX (conj HfiX (ex_intro _ i0 (conj Hi0 Hr0))))].
    - intros leX mX tX leY mY outX (HuX & HfiX & i0 & Hi0 & Hi_lt) Hss.
      destruct (exec_set_inv Hss) as (v1 & Hv1 & _ & -> & -> & ->).
      inv Hv1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
        lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._i _) _ |- _ => inv He; [lazymatch goal with E : leX ! save_file._i = Some _ |- _ => rewrite Hi0 in E; injection E as <- end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
        lazymatch goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
        lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_add, classify_add, sem_binarith, classify_binarith, sem_cast, classify_cast in Hs; rewrite !obj_ptr64_false in Hs; cbn in Hs; inv Hs end.
      split; [split; [exact HuX | split; [rewrite PTree.gso by discriminate; exact HfiX | exists (i0 + 1); split; [rewrite PTree.gss, Int.add_signed, !Int.signed_repr by (destruct ose_int_bounds as (? & ? & _); lia); reflexivity | lia]]] | reflexivity]. }
  destruct (exec_seq_inv Hbr) as [(? & leL & mL & ? & _ & HlpS & Htail) | [Hne HlpS]];
    [| destruct (Hlp_run _ _ _ _ _ _ HlpS eq_refl eq_refl) as [_ Hout]; exact (False_ind _ (Hne Hout))].
  destruct (Hlp_run _ _ _ _ _ _ HlpS eq_refl eq_refl) as [(Hul & HfiL & _) _].
  destruct (exec_seq_inv Htail) as [(? & leT & mT & ? & _ & HcT & HasT) | [Hne HcT]];
    [| destruct (exec_call_inv HcT) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_call_var_inv HcT) as (vfT & vargsT & fdT & vrT & HaT & HargsT & HffT & HfcT & _ & _).
  destruct (exec_assign_inv HasT) as (bm0 & om0 & bfm0 & ? & vm0 & HlT & _ & _ & HaM & _ & _ & _).
  pose proof (ose_call_resolve_lp Hr_set HaT HffT) as ->.
  inv HargsT; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._fileIndex _) _ |- _ => inv He; [lazymatch goal with E : _ ! save_file._fileIndex = Some _ |- _ => rewrite HfiL in E; inv E end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
  lazymatch goal with Hca : sem_cast (Vint (Int.repr fi)) _ tint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
  lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end;
  lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
  lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  pose proof (op_set_coin_score_age_unchanged _ _ _ _ _ _ _ _ _ Hcore Hs_sb Hfi HfcT) as Hus.
  assert (Hne_mm : b_mmod <> b_save) by (intros ->; assert (save_file._gMainMenuDataModified = save_file._gSaveBuffer) by (eapply Genv.genv_vars_inj; eassumption); discriminate).
  eapply Mem.unchanged_on_trans; [exact Hul | eapply Mem.unchanged_on_trans].
  - eapply Mem.unchanged_on_implies; [exact Hus | intros ? ? [[-> ?] | [? ?]]; [right; assumption | left; assumption]].
  - clear Hcore Hex; inv HlT; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | rewrite Hs_mm in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end];
    inv HaM; cbn [typeof access_mode tschar] in *; try discriminate; lazymatch goal with E : By_value _ = By_value _ |- _ => injection E as <- end;
    eapply Mem.store_unchanged_on; [eassumption | intros ? _ [[-> _] | [_ Hne]]; [exact (not_eq_sym Hne_mm eq_refl) | exact (Hne eq_refl)]].
Qed.

Lemma op_touch_high_score_ages_unchanged :
  forall lp m b_save b_mmod fi t m' vres,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gMainMenuDataModified = Some b_mmod ->
    0 <= fi < 4 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_touch_high_score_ages) [Vint (Int.repr fi)] t m' vres ->
    Mem.unchanged_on (fun b o => (b = b_save /\ o < 448) \/ (b <> b_save /\ b <> b_mmod)) m m'.
Proof.
  intros lp m b_save b_mmod fi t m' vres Hcore Hs_sb Hs_mm Hfi Hfc.
  pose proof (jrb_linked_core_resolves_all_save_fns lp Hcore) as Hfns.
  destruct Hfns as (_ & _ & _ & _ & _ & _ & _ & Hr_touch & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_touch_high_score_ages _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  set (P := fun b o => (b = b_save /\ o < 448) \/ (b <> b_save /\ b <> b_mmod)).
  set (I := fun (le : temp_env) (mx : mem) => Mem.unchanged_on P m mx /\ le ! save_file._fileIndex = Some (Vint (Int.repr fi))).
  assert (Hinv : I le' m').
  { eapply (exec_stmt_inv (globalenv lp) empty_env I
      (fun id _ => id <> save_file._fileIndex)
      (fun _ _ => False)
      (fun optid a args => optid = None /\ a = Evar save_file._touch_coin_score_age (Tfunction (tint :: tint :: nil) tvoid cc_default) /\
                           exists e2, args = [Etempvar save_file._fileIndex tint; e2])); [| intros; contradiction | | exact Hex | |].
    - clear Hex Hcore Hfc; intros le mx id rhs v [Hu HfiL] Hne _; split; [exact Hu | rewrite PTree.gso by (exact (not_eq_sym Hne)); exact HfiL].
    - clear Hex Hfc; intros le mx optid a args tyf tyr cc vf vargs fd t1 vres1 my [Hu HfiL] (-> & -> & e2 & ->) Hcf Ha Hargs Hff Hfc1.
      cbn [typeof classify_fun] in Hcf; inv Hcf.
      pose proof (ose_call_resolve_lp Hr_touch Ha Hff) as ->.
      inv Hargs; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._fileIndex _) _ |- _ => inv He; [lazymatch goal with E : le ! save_file._fileIndex = Some _ |- _ => rewrite HfiL in E; inv E end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hca : sem_cast (Vint (Int.repr fi)) _ tint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
      lazymatch goal with Hargs : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hargs end;
      lazymatch goal with Hargs : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hargs end.
      split; [eapply Mem.unchanged_on_trans; [exact Hu | exact (op_touch_coin_score_age_unchanged _ _ _ _ _ _ _ _ _ Hcore Hs_sb Hs_mm Hfi Hfc1)] | exact HfiL].
    - cbn [fn_body save_file.f_touch_high_score_ages stmt_ok]; repeat split;
        try (intro E; discriminate E); try reflexivity; exists (Etempvar save_file._i tint); reflexivity.
    - split; [apply Mem.unchanged_on_refl | reflexivity]. }
  exact (proj1 Hinv).
Qed.

(* ======================================================================= *)
(* 6. `add_save_block_signature`, `write_eeprom_data`, `save_main_menu`,   *)
(*    `save_file_do_save`, `save_file_erase`, `save_file_copy`             *)
(* ======================================================================= *)


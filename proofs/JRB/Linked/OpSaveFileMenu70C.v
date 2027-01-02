(* ======================================================================= *)
(* OpSaveFileMenu70C.v -- 70-TU `set/touch_coin_score_age`,                *)
(* `touch_high_score_ages`, and `write_eeprom_data` on `sf70_inv`.         *)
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
  OpOutsideSaveCore OpSaveFileRestA OpSaveFileComplete40 OpSaveFileMenu70 OpSaveFileMenu70B.
Local Open Scope Z_scope.
Local Ltac sf_nl := lazymatch goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H; try (lazymatch goal with E : typeof _ = Tunion _ _ |- _ => cbn [typeof] in E; discriminate E end) end.
Local Ltac sf_dr := lazymatch goal with H : deref_loc _ _ _ _ _ _ |- _ => inv H; cbn [typeof access_mode] in *; try discriminate; try (lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end) end.

Local Fixpoint sf70_nc (s0 : statement) : bool :=
  match s0 with Sskip | Sbreak | Scontinue | Sreturn _ | Sset _ _ | Sassign _ _ => true
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => sf70_nc a && sf70_nc b | _ => false end.

Local Lemma sf70_nc_E0 : forall ge e s la ma ta lb mb oa,
  exec_stmt function_entry2 ge e la ma s ta lb mb oa -> sf70_nc s = true -> ta = E0.
Proof.
  intros ge e s la ma ta lb mb oa Hs; induction Hs; intros Hk; cbn in Hk; try discriminate; try reflexivity;
    try (apply andb_prop in Hk as [H1 H2]); try (exact (IHHs H1)); try (destruct b; [exact (IHHs H1) | exact (IHHs H2)]);
    rewrite (IHHs1 H1), (IHHs2 H2); try rewrite (IHHs3 (andb_true_intro (conj H1 H2))); reflexivity.
Qed.

Local Fixpoint touch_ok (s0 : statement) : bool :=
  match s0 with Sskip | Sbreak | Scontinue | Sreturn _ | Sset _ _ | Sassign _ _ => true
  | Scall _ (Evar f (Tfunction _ _ _)) _ => Pos.eqb f save_file._get_coin_score_age || Pos.eqb f save_file._set_coin_score_age
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => touch_ok a && touch_ok b | _ => false end.

Local Lemma sf70_resolve_call : forall (ge : genv) id fd le m ta tr cc vf f',
  (exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct_ptr ge b = Some fd) ->
  eval_expr ge empty_env le m (Evar id (Tfunction ta tr cc)) vf -> Genv.find_funct ge vf = Some f' -> f' = fd.
Proof.
  intros ge id fd le m ta tr cc vf f' (b & Hs & Hf) Hev Hff.
  inv Hev; lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end;
    [unfold empty_env in *; rewrite PTree.gempty in *; discriminate |].
  match goal with E : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hs in E; inv E end.
  sf_dr; unfold Genv.find_funct in Hff; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [rewrite Hf in Hff; inv Hff; reflexivity | contradiction].
Qed.

Local Lemma touch_ok_E0 : forall (ge : genv) e s la ma ta lb mb oa,
  e = empty_env ->
  (exists b, Genv.find_symbol ge save_file._get_coin_score_age = Some b /\ Genv.find_funct_ptr ge b = Some (Internal save_file.f_get_coin_score_age)) ->
  (exists b, Genv.find_symbol ge save_file._set_coin_score_age = Some b /\ Genv.find_funct_ptr ge b = Some (Internal save_file.f_set_coin_score_age)) ->
  (forall m va t m' vr, eval_funcall function_entry2 ge m (Internal save_file.f_get_coin_score_age) va t m' vr -> t = E0) ->
  exec_stmt function_entry2 ge e la ma s ta lb mb oa -> touch_ok s = true -> ta = E0.
Proof.
  intros ge e s la ma ta lb mb oa He Hr_g Hr_s HgE Hs; revert He; induction Hs; intros He Hk; cbn in Hk; try discriminate; try reflexivity.
  - subst e; destruct a; try discriminate; destruct t0; try discriminate.
    change (Pos.eqb i save_file._get_coin_score_age || Pos.eqb i save_file._set_coin_score_age = true) in Hk.
    apply orb_prop in Hk as [E1 | E2]; [apply Pos.eqb_eq in E1 | apply Pos.eqb_eq in E2]; subst.
    + pose proof (sf70_resolve_call _ _ _ _ _ _ _ _ _ _ Hr_g H0 H2) as ->; exact (HgE _ _ _ _ _ H4).
    + pose proof (sf70_resolve_call _ _ _ _ _ _ _ _ _ _ Hr_s H0 H2) as ->.
      destruct (eval_funcall_no_vars_body _ _ save_file.f_set_coin_score_age _ _ _ _ eq_refl H4) as (? & ? & ? & _ & Hsx).
      exact (sf70_nc_E0 _ _ (fn_body save_file.f_set_coin_score_age) _ _ _ _ _ _ Hsx ltac:(vm_compute; reflexivity)).
  - apply andb_prop in Hk as [H1 H2]; rewrite (IHHs1 He H1), (IHHs2 He H2); reflexivity.
  - apply andb_prop in Hk as [H1 _]; exact (IHHs He H1).
  - apply andb_prop in Hk as [H1 H2]; destruct b; [exact (IHHs He H1) | exact (IHHs He H2)].
  - apply andb_prop in Hk as [H1 _]; exact (IHHs He H1).
  - apply andb_prop in Hk as [H1 H2]; rewrite (IHHs1 He H1), (IHHs2 He H2); reflexivity.
  - apply andb_prop in Hk as [H1 H2]; rewrite (IHHs1 He H1), (IHHs2 He H2), (IHHs3 He (andb_true_intro (conj H1 H2))); reflexivity.
Qed.

Lemma op_full70_set_coin_score_age :
  forall lp b_save b_sfm b_mmm m0 m m' fi ci_v age_v t vres eep,
    jrb_linked_full_70 lp -> b_sfm <> b_save -> b_mmm <> b_save ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save -> 0 <= fi < 4 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_set_coin_score_age) [Vint (Int.repr fi); ci_v; age_v] t m' vres ->
    sf70_inv b_save b_sfm b_mmm m0 m eep -> t = E0 /\ sf70_inv b_save b_sfm b_mmm m0 m' eep.
Proof.
  intros lp b_save b_sfm b_mmm m0 m m' fi ci_v age_v t vres eep H70 Hsfm Hmmm Hsv Hfi Hfc Hinv.
  pose proof (jrb_full70_has_save_cenv lp H70) as (sb & _ & mm & _ & Hsb & _ & Hmm & _ & _ & _ & _ & _ & _ & Hmm_sz & _ & _ & Hfm & _ & _ & _ & Hfa & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_set_coin_score_age _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  assert (Hwr : forall leX mx my b o bf vX, leX ! save_file._fileIndex = Some (Vint (Int.repr fi)) ->
    eval_lvalue (globalenv lp) empty_env leX mx
      (Ederef (Ebinop Oadd (Efield (Ederef (Ebinop Oadd (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr))
        save_file._menuData (tarray (Tstruct save_file._MainMenuSaveData noattr) 2)) (Econst_int (Int.repr 0) tint)
        (tptr (Tstruct save_file._MainMenuSaveData noattr))) (Tstruct save_file._MainMenuSaveData noattr)) save_file._coinScoreAges (tarray tuint 4))
        (Etempvar save_file._fileIndex tint) (tptr tuint)) tuint) b o bf ->
    assign_loc (globalenv lp) tuint mx b o bf vX my ->
    (match vX with Vptr _ _ => False | _ => True end) -> sf70_inv b_save b_sfm b_mmm m0 mx eep -> sf70_inv b_save b_sfm b_mmm m0 my eep).
  { intros leX mx my b o bf vX Hfl Hl Ha Hnv HiX; pose proof (jrb_full70_has_save_cenv lp H70) as Hce0; clear H70; inv Hl.
    lazymatch goal with H : eval_expr _ _ _ _ (Ebinop Oadd _ (Etempvar _ _) _) _ |- _ => inv H; [| sf_nl] end.
    lazymatch goal with H : eval_expr _ _ _ _ (Etempvar save_file._fileIndex _) _ |- _ => inv H; [match goal with E : _ ! save_file._fileIndex = Some _ |- _ => rewrite Hfl in E; inv E end | sf_nl] end.
    lazymatch goal with H : eval_expr _ _ _ _ (Efield _ save_file._coinScoreAges _) _ |- _ => inv H; sf_dr; sf_nl end.
    lazymatch goal with H : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv H; sf_dr; sf_nl end.
    lazymatch goal with H : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int _ _) _) _ |- _ =>
      pose proof (sf70_eval_menu_ptr _ _ _ _ 0 _ Hce0 Hsv ltac:(lia) H) as Em; inv Em end.
    all: try (unfold empty_env in *; rewrite PTree.gempty in *; discriminate).
    all: repeat match goal with H : Tstruct _ _ = Tstruct _ _ |- _ => inv H end.
    all: repeat match goal with H : (genv_cenv _) ! _ = Some _ |- _ => first [ constr_eq H Hsb; fail | constr_eq H Hmm; fail | (rewrite Hsb in H || rewrite Hmm in H); inv H ] end.
    all: repeat match goal with H : field_offset _ _ _ = _ |- _ => first [ constr_eq H Hfa; fail | rewrite Hfa in H; inv H ] end.
    all: repeat match goal with H : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int sizeof] in H; rewrite ?obj_ptr64_false in H; cbn in H; inv H end.
    eapply sf70_assign_int_step; try eassumption; [reflexivity | left].
    unfold Ptrofs.of_ints, Ptrofs.mul; rewrite !Int.signed_repr by (pose proof ose_int_bounds as (? & ? & ?); lia);
      rewrite (Ptrofs.unsigned_repr 4), (Ptrofs.unsigned_repr fi) by (rewrite obj_ptrofs_max_unsigned; lia);
      rewrite !ose_ptrofs_add_repr, Ptrofs.unsigned_repr by (rewrite obj_ptrofs_max_unsigned; lia).
    cbn [size_chunk]; split; [reflexivity | split; [lia | split; [lia | intros f0 c0 Hf0 Hc0; unfold eep_jrb_star3_ofs; lia]]]. }
  assert (Hval_nv : forall leX mx eX vX, (match eX with Ebinop Oand _ _ t0 => t0 = tuint | Ebinop Oor _ _ t0 => t0 = tuint | _ => False end) ->
    eval_expr (globalenv lp) empty_env leX mx eX vX -> match vX with Vptr _ _ => False | _ => True end).
  { clear H70 Hfc Hex; intros leX mx eX vX Hk He; destruct eX; try contradiction; inv He; [| sf_nl]; destruct b; try contradiction;
      match goal with Hs : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
        unfold sem_binary_operation, sem_and, sem_or, sem_binarith in Hs;
        destruct (classify_binarith _ _); try discriminate;
        lazymatch type of Hs with match sem_cast ?a ?b ?c ?d with _ => _ end = _ =>
          destruct (sem_cast a b c d) as [va|]; [| discriminate]; destruct va; try discriminate end;
        lazymatch type of Hs with match sem_cast ?a ?b ?c ?d with _ => _ end = _ =>
          destruct (sem_cast a b c d) as [vb|]; [| discriminate]; destruct vb; try discriminate end;
        inv Hs; exact I end. }
  split; [exact (sf70_nc_E0 _ _ (fn_body save_file.f_set_coin_score_age) _ _ _ _ _ _ Hex ltac:(vm_compute; reflexivity)) |].
  assert (Hinv' : sf70_inv b_save b_sfm b_mmm m0 m' eep /\ le' ! save_file._fileIndex = Some (Vint (Int.repr fi))).
  { eapply (exec_stmt_inv (globalenv lp) empty_env
      (fun le mx => sf70_inv b_save b_sfm b_mmm m0 mx eep /\ le ! save_file._fileIndex = Some (Vint (Int.repr fi)))
      (fun id _ => id <> save_file._fileIndex)
      (fun lhs rhs => lhs = Ederef (Ebinop Oadd (Efield (Ederef (Ebinop Oadd (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr))
          save_file._menuData (tarray (Tstruct save_file._MainMenuSaveData noattr) 2)) (Econst_int (Int.repr 0) tint)
          (tptr (Tstruct save_file._MainMenuSaveData noattr))) (Tstruct save_file._MainMenuSaveData noattr)) save_file._coinScoreAges (tarray tuint 4))
          (Etempvar save_file._fileIndex tint) (tptr tuint)) tuint /\
        (match rhs with Ebinop Oand _ _ t0 => t0 = tuint | Ebinop Oor _ _ t0 => t0 = tuint | _ => False end))
      (fun _ _ _ => False)); [| | intros; contradiction | exact Hex | |].
    - intros le mx id rhs v [Hi Hfl] Hne _; split; [exact Hi | rewrite PTree.gso by (exact (not_eq_sym Hne)); exact Hfl].
    - intros le mx lhs rhs b o bf v v' my [Hi Hfl] (-> & Hr) Hl He Hsc Ha.
      assert (Hnv0 : match v with Vptr _ _ => False | _ => True end) by exact (Hval_nv _ _ _ _ Hr He).
      assert (Hnv' : match v' with Vptr _ _ => False | _ => True end).
      { clear - Hnv0 Hsc Hr; destruct rhs; try contradiction; destruct b; try contradiction; rewrite Hr in Hsc;
          cbn [typeof sem_cast classify_cast] in Hsc; destruct v; try contradiction; try discriminate; inv Hsc; exact I. }
      split; [exact (Hwr _ _ _ _ _ _ _ Hfl Hl Ha Hnv' Hi) | exact Hfl].
    - cbn [fn_body save_file.f_set_coin_score_age stmt_ok]; repeat split; try (intro E; discriminate E); try reflexivity; exact I.
    - split; [exact Hinv | reflexivity]. }
  exact (proj1 Hinv').
Qed.

Lemma sf70_assign_gvar_schar :
  forall (ge : genv) b_save b_sfm b_mmm b_g m0 m m' eep id vX,
    b_sfm <> b_save -> b_mmm <> b_save -> (b_g = b_sfm \/ b_g = b_mmm) ->
    Genv.find_symbol ge id = Some b_g ->
    (match vX with Vptr _ _ => False | _ => True end) ->
    forall le b o bf,
      eval_lvalue ge empty_env le m (Evar id tschar) b o bf ->
      assign_loc ge tschar m b o bf vX m' ->
      sf70_inv b_save b_sfm b_mmm m0 m eep -> sf70_inv b_save b_sfm b_mmm m0 m' eep.
Proof.
  intros ge b_save b_sfm b_mmm b_g m0 m m' eep id vX Hsfm Hmmm Hbg Hsg Hnv le b o bf Hl Ha Hi.
  inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | match goal with E : Genv.find_symbol _ _ = Some _ |- _ => rewrite Hsg in E; inv E end].
  eapply sf70_assign_int_step; try eassumption; [reflexivity | right; exact Hbg].
Qed.

Lemma op_full70_touch_coin_score_age :
  forall lp b_save b_sfm b_mmm m0 m m' fi ci_v t vres eep,
    jrb_linked_full_70 lp -> b_sfm <> b_save -> b_mmm <> b_save ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gMainMenuDataModified = Some b_mmm -> 0 <= fi < 4 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_touch_coin_score_age) [Vint (Int.repr fi); ci_v] t m' vres ->
    sf70_inv b_save b_sfm b_mmm m0 m eep -> t = E0 /\ sf70_inv b_save b_sfm b_mmm m0 m' eep.
Proof.
  intros lp b_save b_sfm b_mmm m0 m m' fi ci_v t vres eep H70 Hsfm Hmmm Hsv Hsm Hfi Hfc Hinv.
  pose proof (jrb_full70_resolves_save_fn lp save_file._get_coin_score_age save_file.f_get_coin_score_age H70 ltac:(vm_compute; reflexivity)) as Hr_g.
  pose proof (jrb_full70_resolves_save_fn lp save_file._set_coin_score_age save_file.f_set_coin_score_age H70 ltac:(vm_compute; reflexivity)) as Hr_s.
  destruct (eval_funcall_no_vars_body _ _ save_file.f_touch_coin_score_age _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  split; [exact (touch_ok_E0 (globalenv lp) empty_env (fn_body save_file.f_touch_coin_score_age) _ _ _ _ _ _ eq_refl Hr_g Hr_s
                   (fun m' va' t' m'' vr' H' => proj1 (op_full70_get_coin_score_age lp m' va' t' m'' vr' H70 H')) Hex ltac:(vm_compute; reflexivity)) |].
  cbn [fn_body save_file.f_touch_coin_score_age] in Hex.
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & -> & Hs1 & Hs2) | [Hne Hs1]];
    [| destruct (exec_seq_inv Hs1) as [(? & ? & ? & ? & _ & _ & Hs) | [_ Hc]];
       [destruct (exec_set_inv Hs) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))
       | destruct (exec_call_inv Hc) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))]].
  destruct (exec_seq_inv Hs1) as [(? & le1a & m1a & ? & -> & Hc1 & Hset1) | [Hne Hc1]];
    [| destruct (exec_call_inv Hc1) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_call_inv Hc1) as (? & ? & ? & vf1 & ? & fd1 & vr1 & _ & Ha1 & _ & Hff1 & _ & Hfc1 & -> & _).
  destruct (exec_set_inv Hset1) as (? & _ & -> & -> & -> & _).
  pose proof (ose_call_resolve_lp Hr_g Ha1 Hff1) as ->.
  destruct (op_full70_get_coin_score_age _ _ _ _ _ _ H70 Hfc1) as [-> ->].
  destruct (exec_if_inv Hs2) as (? & b_if & _ & _ & Hbr).
  destruct b_if; [| destruct (exec_skip_inv Hbr) as (_ & -> & -> & _); exact Hinv].
  set (I := fun (le : temp_env) (mx : mem) => sf70_inv b_save b_sfm b_mmm m0 mx eep /\ le ! save_file._fileIndex = Some (Vint (Int.repr fi)) /\ exists i0, le ! save_file._i = Some (Vint (Int.repr i0)) /\ 0 <= i0 <= 4).
  set (Ic := fun (le : temp_env) (mx : mem) => sf70_inv b_save b_sfm b_mmm m0 mx eep /\ le ! save_file._fileIndex = Some (Vint (Int.repr fi)) /\ exists i0, le ! save_file._i = Some (Vint (Int.repr i0)) /\ 0 <= i0 < 4).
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
    leA ! save_file._fileIndex = Some (Vint (Int.repr fi)) -> mA = m -> I leB mB /\ outA = Out_normal).
  { intros leA mA tA leB mB outA Hsq Hfi0 ->.
    destruct (exec_seq_inv Hsq) as [(? & leI & mI & ? & _ & Hset0 & Hlp) | [Hne Hset0]];
      [| destruct (exec_set_inv Hset0) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
    destruct (exec_set_inv Hset0) as (v0 & Hv0 & _ & -> & -> & _).
    inv Hv0; [| sf_nl].
    eapply (exec_loop_inv (globalenv lp) empty_env I Ic) in Hlp.
    - exact Hlp.
    - intros la ma ta lb mb oa (HiX & HfiX & i0 & Hi0 & Hr0) Hsb.
      destruct (exec_seq_inv Hsb) as [(? & lx1 & mx1 & ? & _ & Hif0 & Hbd) | [Hne Hif0]].
      + destruct (exec_if_inv Hif0) as (vl & bl & Hel & Hbl & Hsk); destruct bl; [destruct (exec_skip_inv Hsk) as (_ & -> & -> & _) | destruct (exec_break_inv Hsk) as (_ & _ & _ & Hb); discriminate Hb].
        assert (Hi_lt : 0 <= i0 < 4) by (inv Hel; [| sf_nl];
          lazymatch goal with H : eval_expr _ _ _ _ (Etempvar save_file._i _) _ |- _ => inv H; [match goal with E : _ ! save_file._i = Some _ |- _ => rewrite Hi0 in E; inv E end | sf_nl] end;
          lazymatch goal with H : eval_expr _ _ _ _ (Econst_int (Int.repr 4) _) _ |- _ => inv H; [| sf_nl] end;
          lazymatch goal with Hs : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ =>
            cbn [typeof] in Hs; unfold sem_binary_operation, sem_cmp, sem_binarith, classify_cmp, classify_binarith, sem_cast, classify_cast in Hs; rewrite ?obj_ptr64_false in Hs; cbn in Hs; unfold Int.lt in Hs;
            rewrite !Int.signed_repr in Hs by (pose proof ose_int_bounds as (? & ? & ?); lia); destruct (zlt i0 4); inv Hs; [lia | unfold bool_val, classify_bool, Val.of_bool in Hbl; cbn in Hbl; rewrite ?Int.eq_true in Hbl; discriminate] end).
        destruct (exec_seq_inv Hbd) as [(? & lx2 & mx2 & ? & _ & Hga & Hif2) | [Hne Hga]];
          [| destruct (exec_seq_inv Hga) as [(? & ? & ? & ? & _ & _ & HsA) | [_ HcA]];
             [destruct (exec_set_inv HsA) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))
             | destruct (exec_call_inv HcA) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))]].
        destruct (exec_seq_inv Hga) as [(? & lx1a & mx1a & ? & _ & HcA & HsA) | [Hne HcA]];
          [| destruct (exec_call_inv HcA) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
        destruct (exec_call_inv HcA) as (? & ? & ? & vfA & ? & fdA & vrA & _ & HaA & _ & HffA & _ & HfcA & -> & _).
        destruct (exec_set_inv HsA) as (? & _ & _ & -> & -> & _).
        pose proof (ose_call_resolve_lp Hr_g HaA HffA) as ->; destruct (op_full70_get_coin_score_age _ _ _ _ _ _ H70 HfcA) as [-> ->].
        destruct (exec_if_inv Hif2) as (? & b2 & _ & _ & Hbr2); destruct b2.
        * destruct (exec_call_var_inv Hbr2) as (vfB & vaB & fdB & vrB & HaB & HargsB & HffB & HfcB & -> & ->).
          pose proof (ose_call_resolve_lp Hr_s HaB HffB) as ->.
          inv HargsB; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._i _) _ |- _ => inv He; [match goal with E : _ ! save_file._i = Some _ |- _ => cbn [set_opttemp] in E; rewrite !PTree.gso, Hi0 in E by discriminate; inv E end | sf_nl] end.
          lazymatch goal with Hc : sem_cast (Vint (Int.repr i0)) _ tint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hc; inv Hc end.
          lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end;
          lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
          lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
          destruct (op_full70_set_coin_score_age _ _ _ _ _ _ _ _ _ _ _ _ _ H70 Hsfm Hmmm Hsv Hi_lt HfcB HiX) as [_ Hi'].
          split; [exact Hi' | split; [cbn [set_opttemp]; rewrite ?PTree.gso by discriminate; exact HfiX | exists i0; split; [cbn [set_opttemp]; rewrite ?PTree.gso by discriminate; exact Hi0 | lia]]].
        * destruct (exec_skip_inv Hbr2) as (_ & -> & -> & ->).
          split; [exact HiX | split; [cbn [set_opttemp]; rewrite ?PTree.gso by discriminate; exact HfiX | exists i0; split; [cbn [set_opttemp]; rewrite ?PTree.gso by discriminate; exact Hi0 | lia]]].
      + destruct (exec_if_inv Hif0) as (? & bl & _ & _ & Hbr0); destruct bl;
          [destruct (exec_skip_inv Hbr0) as (_ & _ & _ & Ho); exact (False_ind _ (Hne Ho))
          | destruct (exec_break_inv Hbr0) as (_ & -> & -> & ->); exact (conj HiX (conj HfiX (ex_intro _ i0 (conj Hi0 Hr0))))].
    - intros la ma ta lb mb oa (HiX & HfiX & i0 & Hi0 & Hr0) Hss.
      destruct (exec_set_inv Hss) as (v1 & Hv1 & _ & -> & -> & ->).
      inv Hv1; [| sf_nl].
      lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._i _) _ |- _ => inv He; [match goal with E : _ ! save_file._i = Some _ |- _ => rewrite Hi0 in E; inv E end | sf_nl] end.
      lazymatch goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv He; [| sf_nl] end.
      lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_add, classify_add, sem_binarith, classify_binarith, sem_cast, classify_cast in Hs; rewrite ?obj_ptr64_false in Hs; cbn in Hs; inv Hs end.
      split; [split; [exact HiX | split; [rewrite PTree.gso by discriminate; exact HfiX | exists (i0 + 1); split; [rewrite PTree.gss, Int.add_signed, !Int.signed_repr by (pose proof ose_int_bounds as (? & ? & ?); lia); reflexivity | lia]]] | reflexivity].
    - split; [exact Hinv | split; [rewrite PTree.gso by discriminate; exact Hfi0 | exists 0; split; [apply PTree.gss | lia]]]. }
  destruct (exec_seq_inv Hbr) as [(? & leL & mL & ? & _ & HlpS & Htail) | [Hne HlpS]];
    [| destruct (Hlp_run _ _ _ _ _ _ HlpS eq_refl eq_refl) as (_ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (Hlp_run _ _ _ _ _ _ HlpS eq_refl eq_refl) as [(Hul & HfiL & _) _].
  destruct (exec_seq_inv Htail) as [(? & leT & mT & ? & _ & HcT & HasT) | [Hne HcT]];
    [| destruct (exec_call_inv HcT) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_call_var_inv HcT) as (vfT & vargsT & fdT & vrT & HaT & HargsT & HffT & HfcT & _ & _).
  destruct (exec_assign_inv HasT) as (bm0 & om0 & bfm0 & ? & vm0 & HlT & HeT & HscT & HaM & _ & _ & _).
  pose proof (ose_call_resolve_lp Hr_s HaT HffT) as ->.
  inv HargsT; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._fileIndex _) _ |- _ => inv He; [match goal with E : _ ! save_file._fileIndex = Some _ |- _ => rewrite HfiL in E; inv E end | sf_nl] end.
  lazymatch goal with Hc : sem_cast (Vint (Int.repr fi)) _ tint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hc; inv Hc end.
  lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end;
  lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
  lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  destruct (op_full70_set_coin_score_age _ _ _ _ _ _ _ _ _ _ _ _ _ H70 Hsfm Hmmm Hsv Hfi HfcT Hul) as [_ Hus].
  assert (Hnv : match vm0 with Vptr _ _ => False | _ => True end) by (inv HeT; [cbn [typeof sem_cast classify_cast] in HscT; inv HscT; exact Logic.I | sf_nl]).
  exact (sf70_assign_gvar_schar _ _ _ _ _ _ _ _ _ _ _ Hsfm Hmmm (or_intror eq_refl) Hsm Hnv _ _ _ _ HlT HaM Hus).
Qed.

Local Fixpoint high_ok (s0 : statement) : bool :=
  match s0 with Sset id _ => negb (Pos.eqb id save_file._fileIndex)
  | Scall None (Evar f (Tfunction (t1 :: _) _ _)) (Etempvar i ti :: _ :: nil) =>
      Pos.eqb f save_file._touch_coin_score_age && Pos.eqb i save_file._fileIndex &&
      (if type_eq t1 tint then true else false) && (if type_eq ti tint then true else false)
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => high_ok a && high_ok b
  | Sskip | Sbreak | Scontinue => true | _ => false end.

Local Lemma high_ok_run : forall (ge : genv) b_save b_sfm b_mmm m0 fi eep e s leA mA tA leB mB outA,
  e = empty_env ->
  (exists b, Genv.find_symbol ge save_file._touch_coin_score_age = Some b /\ Genv.find_funct_ptr ge b = Some (Internal save_file.f_touch_coin_score_age)) ->
  (forall m va t m' vr, eval_funcall function_entry2 ge m (Internal save_file.f_touch_coin_score_age) (Vint (Int.repr fi) :: va) t m' vr ->
     sf70_inv b_save b_sfm b_mmm m0 m eep -> t = E0 /\ sf70_inv b_save b_sfm b_mmm m0 m' eep) ->
  exec_stmt function_entry2 ge e leA mA s tA leB mB outA -> high_ok s = true ->
  sf70_inv b_save b_sfm b_mmm m0 mA eep -> leA ! save_file._fileIndex = Some (Vint (Int.repr fi)) ->
  tA = E0 /\ sf70_inv b_save b_sfm b_mmm m0 mB eep /\ leB ! save_file._fileIndex = Some (Vint (Int.repr fi)).
Proof.
  intros ge b_save b_sfm b_mmm m0 fi eep e s leA mA tA leB mB outA He Hr_t Hts Hs; revert He; induction Hs; intros He Hok Hi Hfl;
    cbn in Hok; try discriminate; try (exact (conj eq_refl (conj Hi Hfl))).
  - apply negb_true_iff in Hok; change (Pos.eqb id save_file._fileIndex = false) in Hok; apply Pos.eqb_neq in Hok;
      exact (conj eq_refl (conj Hi (eq_trans (PTree.gso _ _ (not_eq_sym Hok)) Hfl))).
  - subst e; destruct optid; try discriminate; destruct a; try discriminate;
      destruct t0 as [| | | | | | ta tr cc | |]; try discriminate;
      destruct ta as [| t1 tr2]; try discriminate;
      destruct al as [| e1 [| e2 [|]]]; try discriminate; destruct e1; try discriminate.
    change (((Pos.eqb i save_file._touch_coin_score_age && Pos.eqb i0 save_file._fileIndex) &&
      (if type_eq t1 tint then true else false)) && (if type_eq t0 tint then true else false) = true) in Hok.
    apply andb_prop in Hok as [Hok Hti]; apply andb_prop in Hok as [Hok Hty]; apply andb_prop in Hok as [Hf Hi0];
      apply Pos.eqb_eq in Hf; apply Pos.eqb_eq in Hi0; subst.
    destruct (type_eq t1 tint) as [-> |]; [| discriminate].
    destruct (type_eq t0 tint) as [-> |]; [| discriminate].
    cbn [typeof classify_fun] in H; inv H.
    pose proof (sf70_resolve_call _ _ _ _ _ _ _ _ _ _ Hr_t H0 H2) as ->.
    inv H1; lazymatch goal with He0 : eval_expr _ _ _ _ (Etempvar save_file._fileIndex _) _ |- _ =>
      inv He0; [match goal with E : _ ! save_file._fileIndex = Some _ |- _ => rewrite Hfl in E; inv E end | sf_nl] end.
    lazymatch goal with Hc : sem_cast (Vint (Int.repr fi)) _ tint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hc; inv Hc end.
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
    destruct (Hts _ _ _ _ _ H4 Hi) as [-> Hi']; exact (conj eq_refl (conj Hi' Hfl)).
  - apply andb_prop in Hok as [H1 H2]; destruct (IHHs1 He H1 Hi Hfl) as (-> & Hi1 & Hf1); exact (IHHs2 He H2 Hi1 Hf1).
  - apply andb_prop in Hok as [H1 _]; exact (IHHs He H1 Hi Hfl).
  - apply andb_prop in Hok as [H1 H2]; destruct b; [exact (IHHs He H1 Hi Hfl) | exact (IHHs He H2 Hi Hfl)].
  - apply andb_prop in Hok as [H1 _]; exact (IHHs He H1 Hi Hfl).
  - apply andb_prop in Hok as [H1 H2]; destruct (IHHs1 He H1 Hi Hfl) as (-> & Hi1 & Hf1); exact (IHHs2 He H2 Hi1 Hf1).
  - apply andb_prop in Hok as [H1 H2]; destruct (IHHs1 He H1 Hi Hfl) as (-> & Hi1 & Hf1); destruct (IHHs2 He H2 Hi1 Hf1) as (-> & Hi2 & Hf2);
      exact (IHHs3 He (andb_true_intro (conj H1 H2)) Hi2 Hf2).
Qed.

Lemma op_full70_touch_high_score_ages :
  forall lp b_save b_sfm b_mmm m0 m m' fi t vres eep,
    jrb_linked_full_70 lp -> b_sfm <> b_save -> b_mmm <> b_save ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gMainMenuDataModified = Some b_mmm -> 0 <= fi < 4 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_touch_high_score_ages) [Vint (Int.repr fi)] t m' vres ->
    sf70_inv b_save b_sfm b_mmm m0 m eep -> t = E0 /\ sf70_inv b_save b_sfm b_mmm m0 m' eep.
Proof.
  intros lp b_save b_sfm b_mmm m0 m m' fi t vres eep H70 Hsfm Hmmm Hsv Hsm Hfi Hfc Hinv.
  pose proof (jrb_full70_resolves_save_fn lp save_file._touch_coin_score_age save_file.f_touch_coin_score_age H70 ltac:(vm_compute; reflexivity)) as Hr_t.
  destruct (eval_funcall_no_vars_body _ _ save_file.f_touch_high_score_ages _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  assert (Hts : forall mx va tx my vr, eval_funcall function_entry2 (globalenv lp) mx (Internal save_file.f_touch_coin_score_age) (Vint (Int.repr fi) :: va) tx my vr ->
    sf70_inv b_save b_sfm b_mmm m0 mx eep -> tx = E0 /\ sf70_inv b_save b_sfm b_mmm m0 my eep).
  { intros mx va tx my vr Hfc1 Hi1; destruct va as [| cv [|]];
      [ inv Hfc1; lazymatch goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf end;
        lazymatch goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params bind_parameter_temps save_file.f_touch_coin_score_age] in Hb; discriminate Hb end
      | exact (op_full70_touch_coin_score_age _ _ _ _ _ _ _ _ _ _ _ _ H70 Hsfm Hmmm Hsv Hsm Hfi Hfc1 Hi1)
      | inv Hfc1; lazymatch goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf end;
        lazymatch goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params bind_parameter_temps save_file.f_touch_coin_score_age] in Hb; discriminate Hb end ]. }
  destruct (high_ok_run (globalenv lp) b_save b_sfm b_mmm m0 fi eep empty_env (fn_body save_file.f_touch_high_score_ages) _ _ _ _ _ _ eq_refl Hr_t Hts Hex ltac:(vm_compute; reflexivity) Hinv eq_refl) as (-> & Hi' & _); exact (conj eq_refl Hi').
Qed.


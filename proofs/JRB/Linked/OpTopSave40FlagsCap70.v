(* ======================================================================= *)
(* OpTopSave40FlagsCap70.v -- 70-TU `jrb_linked_full_70` Proofs for        *)
(* `set_flags`, `clear_flags`, `set_cap_pos`, `get_cap_pos`, and           *)
(* `move_cap_to_default_location` (5/40 `save_file` fns, `t = E0`).        *)
(* ZERO `Admitted`, ZERO custom axioms, <= 380 lines.                      *)
(* ======================================================================= *)
From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require save_file.
From SM64.Proofs.Linked Require Import
  JRBLinkFull OpSaveChainAndFraming OpJRBGlueDischarge OpOutsideSaveCore OpSaveFileRestA
  OpSaveFileComplete40 OpTopSave40NoBlk70 OpTopSave40Pure70.
Local Open Scope Z_scope.

Local Ltac fc70_find := repeat lazymatch goal with |- In (?i, _) ((?i, _) :: _) => left; reflexivity | |- In _ (_ :: _) => right end.

Local Lemma fc70_vundef_sub_absurd :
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

Theorem op_full70_save_file_set_flags :
  forall lp m b_save b_sfn flags fn_z t m' vres,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gCurrSaveFileNum = Some b_sfn ->
    Mem.load Mint16signed m b_sfn 0 = Some (Vint (Int.repr fn_z)) -> 1 <= fn_z <= 4 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_set_flags) [Vint flags] t m' vres ->
    t = E0 /\ Mem.unchanged_on (is_jrb_star3_byte b_save) m m' /\
    (all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m') /\
    (forall id b_id, Genv.find_symbol (globalenv lp) id = Some b_id ->
       id <> save_file._gSaveBuffer -> id <> save_file._gSaveFileModified -> Mem.unchanged_on (fun b _ => b = b_id) m m').
Proof.
  intros lp m b_save b_sfn flags fn_z t m' vres H70 Hs_sb Hs_fn Hfn Hfn_r Hfc.
  split; [eapply (op_full70_pure28_trace_E0 _ save_file._save_file_set_flags); [exact H70 | unfold s70_pure28_fns; fc70_find | exact Hfc] |].
  destruct (jrb_full70_has_save_cenvs lp H70) as [Hce _].
  pose proof Hce as (_ & sf & _ & _ & _ & Hsf & _ & _ & _ & Usf & _ & _ & _ & _ & _ & _ & _ & Hf_flags & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_set_flags _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  set (I := fun (le : temp_env) (mx : mem) =>
    Mem.unchanged_on (is_jrb_star3_byte b_save) m mx /\
    (forall id b_id, Genv.find_symbol (globalenv lp) id = Some b_id ->
       id <> save_file._gSaveBuffer -> id <> save_file._gSaveFileModified -> Mem.unchanged_on (fun b _ => b = b_id) m mx) /\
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
    - clear Hex H70; intros le mx id rhs v (Hu & HothI & Ho) Hps Hv; split; [exact Hu | split; [exact HothI |]].
      assert (Hfnx : Mem.load Mint16signed mx b_sfn 0 = Some (Vint (Int.repr fn_z)))
        by (eapply Mem.load_unchanged_on; [exact (HothI save_file._gCurrSaveFileNum b_sfn Hs_fn ltac:(discriminate) ltac:(discriminate)) | intros ? _; reflexivity | exact Hfn]).
      destruct (Pos.eq_dec id save_file._t'1) as [-> | Hne];
        [specialize (Hps eq_refl); subst rhs; pose proof (ose_eval_gshort _ _ _ _ _ _ _ Hs_fn Hfnx Hv) as ->; right; apply PTree.gss | rewrite PTree.gso by (exact (not_eq_sym Hne)); exact Ho].
    - clear Hex H70; intros le mx lhs rhs b o bf v v' my (Hu & HothI & Ho) [-> | ->] Hl _ _ Ha.
      + destruct (ose_gvar_store_other _ _ _ _ b_save save_file._gSaveFileModified _ _ _ _ _ _ (PTree.gempty _ _) Hs_sb ltac:(discriminate) Hl Ha) as (_ & Hub & Hoth).
        split; [eapply Mem.unchanged_on_trans; [exact Hu | eapply Mem.unchanged_on_implies; [exact Hub | intros ? ? [-> _]; reflexivity]]
               | split; [intros id0 b0 Hs0 Hn1 Hn2; eapply Mem.unchanged_on_trans; [exact (HothI id0 b0 Hs0 Hn1 Hn2) | exact (Hoth b0 id0 Hs0 (not_eq_sym Hn2))] | exact Ho]].
      + assert (Hlt1 : le ! save_file._t'1 = Some (Vint (Int.repr fn_z))) by (destruct Ho as [Hu1 | Hs]; [exfalso; exact (fc70_vundef_sub_absurd _ _ _ _ _ _ _ Hu1 Hl) | exact Hs]).
        destruct (ose_sf_field_store (globalenv lp) le mx b_save (Ebinop Osub (Etempvar save_file._t'1 tshort) (Econst_int (Int.repr 1) tint) tint)
                    (fn_z - 1) save_file._flags tuint Mint32 8 4 my b o bf v' Hce Hs_sb eq_refl (ose_sub1 _ _ _ _ _ Hlt1 Hfn_r) ltac:(lia)
                    (ex_intro _ sf (conj Hsf (conj Usf Hf_flags))) (fun f0 c0 Hf0 Hc0 => ltac:(unfold jrb_star3_save_ofs; lia)) eq_refl eq_refl Hl Ha ltac:(lia)) as [Hu1 Hoth].
        split; [eapply Mem.unchanged_on_trans; [exact Hu | exact Hu1]
               | split; [intros id0 b0 Hs0 Hn1 Hn2; assert (Hneb : b0 <> b_save) by (intros ->; apply Hn1; eapply Genv.genv_vars_inj; eassumption); eapply Mem.unchanged_on_trans; [exact (HothI id0 b0 Hs0 Hn1 Hn2) | exact (Hoth b0 Hneb)] | exact Ho]].
    - cbn [fn_body save_file.f_save_file_set_flags stmt_ok]; repeat split; try (intro E; discriminate E); try reflexivity; [right; reflexivity | left; reflexivity].
    - split; [apply Mem.unchanged_on_refl | split; [intros; apply Mem.unchanged_on_refl | left; rewrite PTree.gso, PTree.gso, PTree.gso, PTree.gss by discriminate; reflexivity]]. }
  destruct Hinv as (Hu & HothI & _); split; [exact Hu | split; [exact (all4_star3_preserved_by_unchanged _ _ _ Hu) | exact HothI]].
Qed.

Theorem op_full70_save_file_clear_flags :
  forall lp m b_save b_sfn flags fn_z t m' vres,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gCurrSaveFileNum = Some b_sfn ->
    Mem.load Mint16signed m b_sfn 0 = Some (Vint (Int.repr fn_z)) -> 1 <= fn_z <= 4 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_clear_flags) [Vint flags] t m' vres ->
    t = E0 /\ Mem.unchanged_on (is_jrb_star3_byte b_save) m m' /\
    (all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m').
Proof.
  intros lp m b_save b_sfn flags fn_z t m' vres H70 Hs_sb Hs_fn Hfn Hfn_r Hfc.
  split; [eapply (op_full70_pure28_trace_E0 _ save_file._save_file_clear_flags); [exact H70 | unfold s70_pure28_fns; fc70_find | exact Hfc] |].
  destruct (jrb_full70_has_save_cenvs lp H70) as [Hce _].
  pose proof Hce as (_ & sf & _ & _ & _ & Hsf & _ & _ & _ & Usf & _ & _ & _ & _ & _ & _ & _ & Hf_flags & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_clear_flags _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  set (I := fun (le : temp_env) (mx : mem) =>
    Mem.unchanged_on (is_jrb_star3_byte b_save) m mx /\ Mem.load Mint16signed mx b_sfn 0 = Some (Vint (Int.repr fn_z)) /\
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
    - clear Hex H70; intros le mx id rhs v (Hu & Hfnx & H1 & H4) Hps Hv; split; [exact Hu | split; [exact Hfnx | split]].
      + destruct (Pos.eq_dec id save_file._t'1) as [-> | Hne]; [specialize (Hps (or_introl eq_refl)); subst rhs; pose proof (ose_eval_gshort _ _ _ _ _ _ _ Hs_fn Hfnx Hv) as ->; right; apply PTree.gss | rewrite PTree.gso by (exact (not_eq_sym Hne)); exact H1].
      + destruct (Pos.eq_dec id save_file._t'4) as [-> | Hne]; [specialize (Hps (or_intror eq_refl)); subst rhs; pose proof (ose_eval_gshort _ _ _ _ _ _ _ Hs_fn Hfnx Hv) as ->; right; apply PTree.gss | rewrite PTree.gso by (exact (not_eq_sym Hne)); exact H4].
    - clear Hex H70; intros le mx lhs rhs b o bf v v' my (Hu & Hfnx & H1 & H4) [-> | (id & Hid & ->)] Hl _ _ Ha.
      + destruct (ose_gvar_store_other _ _ _ _ b_save save_file._gSaveFileModified _ _ _ _ _ _ (PTree.gempty _ _) Hs_sb ltac:(discriminate) Hl Ha) as (_ & Hub & Hoth).
        split; [eapply Mem.unchanged_on_trans; [exact Hu | eapply Mem.unchanged_on_implies; [exact Hub | intros ? ? [-> _]; reflexivity]]
               | split; [eapply Mem.load_unchanged_on; [exact (Hoth b_sfn save_file._gCurrSaveFileNum Hs_fn ltac:(discriminate)) | intros ? _; reflexivity | exact Hfnx] | split; assumption]].
      + assert (Hne_sfn : b_sfn <> b_save) by (intros ->; assert (save_file._gCurrSaveFileNum = save_file._gSaveBuffer) by (eapply Genv.genv_vars_inj; eassumption); discriminate).
        assert (Hlt : le ! id = Some (Vint (Int.repr fn_z)))
          by (destruct Hid as [-> | ->]; [destruct H1 as [Hu1 | Hs]; [exfalso; exact (fc70_vundef_sub_absurd _ _ _ _ _ _ _ Hu1 Hl) | exact Hs] | destruct H4 as [Hu4 | Hs]; [exfalso; exact (fc70_vundef_sub_absurd _ _ _ _ _ _ _ Hu4 Hl) | exact Hs]]).
        destruct (ose_sf_field_store (globalenv lp) le mx b_save (Ebinop Osub (Etempvar id tshort) (Econst_int (Int.repr 1) tint) tint)
                    (fn_z - 1) save_file._flags tuint Mint32 8 4 my b o bf v' Hce Hs_sb eq_refl (ose_sub1 _ _ _ _ _ Hlt Hfn_r) ltac:(lia)
                    (ex_intro _ sf (conj Hsf (conj Usf Hf_flags))) (fun f0 c0 Hf0 Hc0 => ltac:(unfold jrb_star3_save_ofs; lia)) eq_refl eq_refl Hl Ha ltac:(lia)) as [Hu1 Hoth].
        split; [eapply Mem.unchanged_on_trans; [exact Hu | exact Hu1]
               | split; [eapply Mem.load_unchanged_on; [exact (Hoth b_sfn Hne_sfn) | intros ? _; reflexivity | exact Hfnx] | split; assumption]].
    - cbn [fn_body save_file.f_save_file_clear_flags stmt_ok]; repeat split; try (intros [E | E]; discriminate E); try reflexivity;
        [right; exists save_file._t'4; split; [right; reflexivity | reflexivity] | right; exists save_file._t'1; split; [left; reflexivity | reflexivity] | left; reflexivity].
    - split; [apply Mem.unchanged_on_refl | split; [exact Hfn | split; left; reflexivity]]. }
  destruct Hinv as [Hu _]; split; [exact Hu | exact (all4_star3_preserved_by_unchanged _ _ _ Hu)].
Qed.

Theorem op_full70_save_file_get_cap_pos :
  forall lp m b_save vcap t m' vres,
    jrb_linked_full_70 lp -> Mem.valid_block m b_save -> mem_no_blk_ptr b_save m -> val_no_blk b_save vcap ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_get_cap_pos) [vcap] t m' vres ->
    t = E0 /\ Mem.unchanged_on (fun b _ => b = b_save) m m'.
Proof.
  intros lp m b_save vcap t m' vres H70 Hvb Hm Hvc Hfc.
  split; [eapply (op_full70_pure28_trace_E0 _ save_file._save_file_get_cap_pos); [exact H70 | unfold s70_pure28_fns; fc70_find | exact Hfc] |].
  pose proof (jrb_full70_resolves_save_all40 lp save_file._save_file_get_flags save_file.f_save_file_get_flags H70 ltac:(unfold save_file_all40_fns; fc70_find)) as Hr_gf.
  destruct (jrb_full70_resolves_save_helpers lp H70) as (Hr_vc & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_get_cap_pos _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  set (I := fun (le : temp_env) (mx : mem) => Mem.valid_block mx b_save /\ mem_no_blk_ptr b_save mx /\ Mem.unchanged_on (fun b _ => b = b_save) m mx /\ le ! save_file._capPos = Some vcap).
  assert (Hinv : I le' m').
  { eapply (exec_stmt_inv (globalenv lp) empty_env I (fun id _ => id <> save_file._capPos) (fun _ _ => False)
      (fun opt fn args => (match opt with None => True | Some id => id <> save_file._capPos end) /\
         (fn = Evar save_file._save_file_get_flags (Tfunction nil tuint cc_default) \/
          (fn = Evar save_file._vec3s_copy (Tfunction ((tptr tshort) :: (tptr tshort) :: nil) (tptr tvoid) cc_default) /\ exists e2, args = [Etempvar save_file._capPos (tptr tshort); e2]))));
      [| intros; contradiction | | exact Hex | |].
    - intros le mx id rhs v (HvX & HnbX & HuX & HcpX) Hne _; split; [exact HvX | split; [exact HnbX | split; [exact HuX | rewrite PTree.gso by (exact (not_eq_sym Hne)); exact HcpX]]].
    - intros le mx opt fn args tyf tyr cc vf fd va0 t0 my vr0 (HvX & HnbX & HuX & HcpX) (Hopt & [-> | [-> (e2 & ->)]]) Hcf Hvf Hargs Hff Hfc0.
      + pose proof (ose_call_resolve_lp Hr_gf Hvf Hff) as ->.
        destruct (op_full70_12_getters_readonly lp save_file._save_file_get_flags _ _ _ _ _ _ H70 ltac:(unfold s70_12_getters; fc70_find) Hfc0) as [-> _].
        split; [exact HvX | split; [exact HnbX | split; [exact HuX | destruct opt as [id|]; [cbn; rewrite PTree.gso by (exact (not_eq_sym Hopt)); exact HcpX | exact HcpX]]]].
      + cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_vc Hvf Hff) as ->.
        inv Hargs; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar save_file._capPos _) _ |- _ => inv He; [rewrite HcpX in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end; lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
        lazymatch goal with Hsc : sem_cast _ (typeof (Etempvar save_file._capPos (tptr tshort))) _ _ = Some ?v1_ |- _ => assert (Hv1 : val_no_blk b_save v1_) by (eapply osr_sem_cast_no_blk; [exact Hvc | exact Hsc]) end.
        destruct (op_vec3s_copy_preserves_save _ _ _ _ _ _ _ _ HvX HnbX Hv1 Hfc0) as (HvY & HnbY & HuY).
        split; [exact HvY | split; [exact HnbY | split; [eapply Mem.unchanged_on_trans; eassumption | destruct opt as [id|]; [cbn; rewrite PTree.gso by (exact (not_eq_sym Hopt)); exact HcpX | exact HcpX]]]].
    - cbn [fn_body save_file.f_save_file_get_cap_pos stmt_ok]; repeat split; try (apply Pos.eqb_neq; reflexivity); try exact Logic.I; [left; reflexivity | right; split; [reflexivity | eexists; reflexivity]].
    - split; [exact Hvb | split; [exact Hm | split; [apply Mem.unchanged_on_refl | cbn; reflexivity]]]. }
  exact (proj1 (proj2 (proj2 Hinv))).
Qed.

Theorem op_full70_save_file_set_cap_pos :
  forall lp m b_save b_sfn fn_z vx vy vz t m' vres,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gCurrSaveFileNum = Some b_sfn ->
    Mem.valid_block m b_save -> Mem.load Mint16signed m b_sfn 0 = Some (Vint (Int.repr fn_z)) -> 1 <= fn_z <= 4 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_set_cap_pos) [vx; vy; vz] t m' vres ->
    t = E0 /\ Mem.unchanged_on (is_jrb_star3_byte b_save) m m' /\
    (all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m').
Proof.
  intros lp m b_save b_sfn fn_z vx vy vz t m' vres H70 Hs_sb Hs_fn Hvb Hfn Hfn_r Hfc.
  split; [eapply (op_full70_pure28_trace_E0 _ save_file._save_file_set_cap_pos); [exact H70 | unfold s70_pure28_fns; fc70_find | exact Hfc] |].
  destruct (jrb_full70_has_save_cenvs lp H70) as [Hce Hcex].
  destruct Hcex as (_ & sf & _ & _ & Hsf & _ & _ & Usf & _ & _ & Hf_cl & Hf_ca & Hf_cp & _).
  pose proof (jrb_full70_resolves_save_all40 lp save_file._save_file_set_flags save_file.f_save_file_set_flags H70 ltac:(unfold save_file_all40_fns; fc70_find)) as Hr_sf.
  destruct (jrb_full70_resolves_save_helpers lp H70) as (_ & Hr_vs & _).
  assert (Hne_sfn : b_sfn <> b_save) by (intros ->; assert (save_file._gCurrSaveFileNum = save_file._gSaveBuffer) by (eapply Genv.genv_vars_inj; eassumption); discriminate).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_set_cap_pos _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp; clear Hfc; cbn [fn_body save_file.f_save_file_set_cap_pos] in Hex.
  set (base_ofs := 112 * (fn_z - 1)); assert (Hbase : base_ofs <= 112 * (fn_z - 1) /\ 112 * (fn_z - 1) <= base_ofs) by lia; clearbody base_ofs.
  set (I := fun (le : temp_env) (mx : mem) => Mem.valid_block mx b_save /\ Mem.unchanged_on (is_jrb_star3_byte b_save) m mx /\ Mem.load Mint16signed mx b_sfn 0 = Some (Vint (Int.repr fn_z)) /\
    (le ! save_file._t'3 = Some Vundef \/ le ! save_file._t'3 = Some (Vint (Int.repr fn_z))) /\ (le ! save_file._saveFile = Some Vundef \/ le ! save_file._saveFile = Some (Vptr b_save (Ptrofs.repr base_ofs)))).
  assert (Hinv : I le' m').
  { eapply (exec_stmt_inv (globalenv lp) empty_env I
      (fun id rhs => (id = save_file._t'3 -> rhs = Evar save_file._gCurrSaveFileNum tshort) /\
                     (id = save_file._saveFile -> rhs = Ebinop Oadd (Ederef (Ebinop Oadd (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr)) save_file._files (tarray (tarray (Tstruct save_file._SaveFile noattr) 2) 4)) (Ebinop Osub (Etempvar save_file._t'3 tshort) (Econst_int (Int.repr 1) tint) tint) (tptr (tarray (Tstruct save_file._SaveFile noattr) 2))) (tarray (Tstruct save_file._SaveFile noattr) 2)) (Econst_int (Int.repr 0) tint) (tptr (Tstruct save_file._SaveFile noattr))))
      (fun lhs _ => exists fld fofs, (fld = save_file._capLevel /\ fofs = 0 \/ fld = save_file._capArea /\ fofs = 1) /\ lhs = Efield (Ederef (Etempvar save_file._saveFile (tptr (Tstruct save_file._SaveFile noattr))) (Tstruct save_file._SaveFile noattr)) fld tuchar)
      (fun opt fn args => opt = None /\ ((fn = Evar save_file._vec3s_set (Tfunction ((tptr tshort) :: tshort :: tshort :: tshort :: nil) (tptr tvoid) cc_default) /\ exists e1 e2 e3, args = [Efield (Ederef (Etempvar save_file._saveFile (tptr (Tstruct save_file._SaveFile noattr))) (Tstruct save_file._SaveFile noattr)) save_file._capPos (tarray tshort 3); e1; e2; e3]) \/
          (fn = Evar save_file._save_file_set_flags (Tfunction (tuint :: nil) tvoid cc_default) /\ args = [Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 16) tint) tint])))); [| | | exact Hex | |].
    - clear Hex H70; intros le mx id rhs v (HvX & HuX & HfnX & H3 & HsfL) (Hp3 & Hpsf) Hv; split; [exact HvX | split; [exact HuX | split; [exact HfnX | split]]].
      + destruct (Pos.eq_dec id save_file._t'3) as [-> | Hne]; [specialize (Hp3 eq_refl); subst rhs; pose proof (ose_eval_gshort _ _ _ _ _ _ _ Hs_fn HfnX Hv) as ->; right; apply PTree.gss | rewrite PTree.gso by (exact (not_eq_sym Hne)); exact H3].
      + destruct (Pos.eq_dec id save_file._saveFile) as [-> | Hne]; [| rewrite PTree.gso by (exact (not_eq_sym Hne)); exact HsfL].
        specialize (Hpsf eq_refl); subst rhs; right; rewrite PTree.gss; f_equal.
        assert (Ht3 : le ! save_file._t'3 = Some (Vint (Int.repr fn_z))) by
          (destruct H3 as [Hu | Hs]; [exfalso; inv Hv; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
            lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He; lazymatch goal with H2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv H2 end end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
            lazymatch goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He; [rewrite Hu in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end; lazymatch goal with Hs0 : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs0; unfold sem_binary_operation, sem_sub, sem_binarith, classify_sub, classify_binarith, sem_cast, classify_cast in Hs0; rewrite !obj_ptr64_false in Hs0; cbn in Hs0; discriminate end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end | exact Hs]).
        eapply ose_files_cp_expr in Hv; [| apply PTree.gempty | exact Hce | exact Hs_sb | reflexivity | exact (ose_sub1 _ _ _ _ _ Ht3 Hfn_r) | lia | lia]; replace (112 * (fn_z - 1) + 56 * 0) with base_ofs in Hv by lia; exact Hv.
    - clear Hex H70; intros le mx lhs rhs b o bf v v' my (HvX & HuX & HfnX & H3 & HsfL) (fld & fofs & Hff & ->) Hl _ _ Ha.
      inv Hl; [| cbn [typeof] in *; discriminate];
        lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He; lazymatch goal with Hld : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hld; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; lazymatch goal with E : access_mode _ = _ |- _ => cbn [typeof access_mode tarray] in E; try discriminate end end; lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar save_file._saveFile _) _ |- _ => inv Ht; [destruct HsfL as [Hu | Hs]; [rewrite Hu in *; discriminate | rewrite Hs in *; lazymatch goal with E : Some _ = Some _ |- _ => symmetry in E; inv E end] | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end end end.
      try (lazymatch goal with Et : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Et; inv Et end); try (lazymatch goal with Et : Tstruct _ _ = Tstruct _ _ |- _ => inv Et end); rewrite Hsf in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end.
      destruct Hff as [[-> ->] | [-> ->]]; [rewrite Hf_cl in * | rewrite Hf_ca in *];
        (lazymatch goal with E : OK _ = OK _ |- _ => symmetry in E; inv E end; cbn [typeof] in Ha; pose proof (ose_tuchar_store _ _ _ _ _ _ Ha) as Hst; rewrite ose_ptrofs_add_repr, Ptrofs.unsigned_repr in Hst by (rewrite obj_ptrofs_max_unsigned; lia);
         split; [eapply Mem.store_valid_block_1; eassumption | split; [eapply Mem.unchanged_on_trans; [exact HuX | eapply Mem.store_unchanged_on; [exact Hst | intros o0 Ho0 [_ (f0 & c0 & Hf0 & Hc0 & ->)]; cbn [size_chunk] in Ho0; unfold jrb_star3_save_ofs in Ho0; lia]] | split; [rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact HfnX | left; exact Hne_sfn] | split; [exact H3 | right; exact Hs]]]]).
    - clear Hex; intros le mx opt fn args tyf tyr cc vf fd va0 t0 my vr0 (HvX & HuX & HfnX & H3 & HsfL) (-> & [[-> (e1 & e2 & e3 & ->)] | [-> ->]]) Hcf Hvf Hargs Hff Hfc0.
      + clear H70; cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_vs Hvf Hff) as ->.
        inv Hargs; lazymatch goal with He : eval_expr _ _ _ _ (Efield _ save_file._capPos _) _ |- _ =>
          inv He; lazymatch goal with Hlf : eval_lvalue _ _ _ _ (Efield _ save_file._capPos _) _ _ _ |- _ => inv Hlf; [| lazymatch goal with E : typeof _ = Tunion _ _ |- _ => cbn [typeof] in E; discriminate end] end;
          lazymatch goal with He2 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He2; lazymatch goal with Hld : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hld; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; lazymatch goal with E : access_mode _ = _ |- _ => cbn [typeof access_mode tarray] in E; try discriminate end end; lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar save_file._saveFile _) _ |- _ => inv Ht; [destruct HsfL as [Hu | Hs]; [rewrite Hu in *; discriminate | rewrite Hs in *; lazymatch goal with E : Some _ = Some _ |- _ => symmetry in E; inv E end] | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end end end end.
        try (lazymatch goal with Et : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Et; inv Et end); try (lazymatch goal with Et : Tstruct _ _ = Tstruct _ _ |- _ => inv Et end); rewrite Hsf in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end; rewrite Hf_cp in *; lazymatch goal with E : OK _ = OK _ |- _ => symmetry in E; inv E end.
        lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; lazymatch goal with E : access_mode _ = _ |- _ => cbn [typeof access_mode tarray] in E; try discriminate end end; lazymatch goal with Hca : sem_cast _ _ (tptr tshort) _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end.
        do 3 (lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end); lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
        assert (Hvb_fnX : Mem.valid_block mx b_sfn) by (eapply Mem.perm_valid_block; exact (proj1 (Mem.load_valid_access _ _ _ _ _ HfnX) 0 ltac:(cbn [size_chunk]; lia))).
        eapply (op_vec3s_set_preserves_save _ _ b_save _ (fn_z - 1)) in Hfc0; [destruct Hfc0 as (HvY & _ & HuY & HoY) | exact HvX | lia | rewrite ose_ptrofs_add_repr, Ptrofs.unsigned_repr by (rewrite obj_ptrofs_max_unsigned; lia); lia].
        split; [exact HvY | split; [eapply Mem.unchanged_on_trans; eassumption | split; [eapply Mem.load_unchanged_on; [exact (HoY b_sfn Hne_sfn Hvb_fnX) | intros; reflexivity | exact HfnX] | split; [exact H3 | right; exact Hs]]]].
      + cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_sf Hvf Hff) as ->.
        inv Hargs; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
          lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv H1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_int (Int.repr 16) _) _ |- _ => inv H2; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
          lazymatch goal with Hs : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_shl, sem_shift, classify_shift in Hs; cbn in Hs; inv Hs end end;
          lazymatch goal with Hca : sem_cast _ _ tuint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end; lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
        destruct (op_full70_save_file_set_flags _ _ _ _ _ _ _ _ _ H70 Hs_sb Hs_fn HfnX Hfn_r Hfc0) as (_ & HuY & _ & HoY).
        split; [eapply Plt_Ple_trans; [exact HvX | eapply Mem.unchanged_on_nextblock; exact HuY] | split; [eapply Mem.unchanged_on_trans; eassumption | split; [eapply Mem.load_unchanged_on; [exact (HoY _ _ Hs_fn ltac:(discriminate) ltac:(discriminate)) | intros; reflexivity | exact HfnX] | split; assumption]]].
    - cbn [fn_body save_file.f_save_file_set_cap_pos stmt_ok]; repeat split; try reflexivity; try (intro E; exfalso; revert E; apply Pos.eqb_neq; reflexivity); try (intro E; reflexivity);
        [eexists save_file._capLevel, 0; split; [left; auto | reflexivity] | eexists save_file._capArea, 1; split; [right; auto | reflexivity] | left; split; [reflexivity | eexists _, _, _; reflexivity] | right; split; reflexivity].
    - split; [exact Hvb | split; [apply Mem.unchanged_on_refl | split; [exact Hfn | split; left; cbn; reflexivity]]]. }
  destruct Hinv as (_ & Hu & _); split; [exact Hu | exact (all4_star3_preserved_by_unchanged _ _ _ Hu)].
Qed.

Theorem op_full70_save_file_move_cap_to_default :
  forall lp m b_save b_sfn fn_z t m' vres,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gCurrSaveFileNum = Some b_sfn ->
    Mem.load Mint16signed m b_sfn 0 = Some (Vint (Int.repr fn_z)) -> 1 <= fn_z <= 4 ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_move_cap_to_default_location) nil t m' vres ->
    t = E0 /\ Mem.unchanged_on (is_jrb_star3_byte b_save) m m' /\
    (all4_jrb_star3_bit0 b_save m -> all4_jrb_star3_bit0 b_save m').
Proof.
  intros lp m b_save b_sfn fn_z t m' vres H70 Hs_sb Hs_fn Hfn Hfn_r Hfc.
  split; [eapply (op_full70_pure28_trace_E0 _ save_file._save_file_move_cap_to_default_location); [exact H70 | unfold s70_pure28_fns; fc70_find | exact Hfc] |].
  pose proof (jrb_full70_resolves_save_all40 lp save_file._save_file_get_flags save_file.f_save_file_get_flags H70 ltac:(unfold save_file_all40_fns; fc70_find)) as Hr_gf.
  pose proof (jrb_full70_resolves_save_all40 lp save_file._save_file_set_flags save_file.f_save_file_set_flags H70 ltac:(unfold save_file_all40_fns; fc70_find)) as Hr_sf.
  pose proof (jrb_full70_resolves_save_all40 lp save_file._save_file_clear_flags save_file.f_save_file_clear_flags H70 ltac:(unfold save_file_all40_fns; fc70_find)) as Hr_cf.
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_move_cap_to_default_location _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp; clear Hfc; cbn [fn_body save_file.f_save_file_move_cap_to_default_location] in Hex.
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & _ & Hc_gf & Hif) | [Hne Hc_gf]]; [| destruct (exec_call_inv Hc_gf) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Hout); exact (False_ind _ (Hne Hout))].
  destruct (exec_call_var_inv Hc_gf) as (vf0 & va0 & fd0 & vr0 & Ha0 & _ & Hff0 & Hfc0 & _ & _).
  pose proof (ose_call_resolve_lp Hr_gf Ha0 Hff0) as ->; destruct (op_full70_12_getters_readonly lp save_file._save_file_get_flags _ _ _ _ _ _ H70 ltac:(unfold s70_12_getters; fc70_find) Hfc0) as [-> _].
  destruct (exec_if_inv Hif) as (? & bif & _ & _ & Hbr); destruct bif; [| destruct (exec_skip_inv Hbr) as (_ & _ & -> & _); split; [apply Mem.unchanged_on_refl | exact (fun H => H)]].
  assert (Hsw_lem : forall leA mA tA leB mB outA sw,
    exec_stmt function_entry2 (globalenv lp) empty_env leA mA sw tA leB mB outA ->
    stmt_ok (fun _ _ => True) (fun _ _ => False) (fun _ fn args => fn = Evar save_file._save_file_set_flags (Tfunction (tuint :: nil) tvoid cc_default) /\ exists sh, args = [Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr sh) tint) tint]) sw ->
    mA = m -> Mem.unchanged_on (is_jrb_star3_byte b_save) m mB /\ Mem.load Mint16signed mB b_sfn 0 = Some (Vint (Int.repr fn_z))).
  { intros leA mA tA leB mB outA sw Hsw Hok ->.
    eapply (exec_stmt_inv (globalenv lp) empty_env (fun _ mx => Mem.unchanged_on (is_jrb_star3_byte b_save) m mx /\ Mem.load Mint16signed mx b_sfn 0 = Some (Vint (Int.repr fn_z))) (fun _ _ => True) (fun _ _ => False)
      (fun _ fn args => fn = Evar save_file._save_file_set_flags (Tfunction (tuint :: nil) tvoid cc_default) /\ exists sh, args = [Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr sh) tint) tint]));
      [exact (fun _ _ _ _ _ H _ _ => H) | intros; contradiction | | exact Hsw | exact Hok | split; [apply Mem.unchanged_on_refl | exact Hfn]].
    intros le mx opt fn args tyf tyr cc vf fd va1 t1 my vr1 [HuX HfnX] [-> (sh & ->)] Hcf Hvf Hargs Hff Hfc1.
    cbn [typeof classify_fun] in Hcf; inv Hcf; pose proof (ose_call_resolve_lp Hr_sf Hvf Hff) as ->.
    inv Hargs; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv H1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_int (Int.repr sh) _) _ |- _ => inv H2; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hs : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_shl, sem_shift, classify_shift in Hs; cbn in Hs; destruct (Int.ltu (Int.repr sh) Int.iwordsize); inv Hs end end;
      lazymatch goal with Hca : sem_cast _ _ tuint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end; lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
    destruct (op_full70_save_file_set_flags _ _ _ _ _ _ _ _ _ H70 Hs_sb Hs_fn HfnX Hfn_r Hfc1) as (_ & HuY & _ & HoY).
    split; [eapply Mem.unchanged_on_trans; eassumption | eapply Mem.load_unchanged_on; [exact (HoY _ _ Hs_fn ltac:(discriminate) ltac:(discriminate)) | intros; reflexivity | exact HfnX]]. }
  destruct (exec_seq_inv Hbr) as [(? & le2 & m2 & ? & _ & Hsw & Hc_cf) | [Hne Hsw]].
  - destruct (Hsw_lem _ _ _ _ _ _ _ Hsw ltac:(cbn [stmt_ok ls_ok]; repeat split; try exact I; eexists; reflexivity) eq_refl) as [Hu1 Hfn2].
    destruct (exec_call_var_inv Hc_cf) as (vf2 & va2 & fd2 & vr2 & Ha2 & Harg2 & Hff2 & Hfc2 & _ & _); pose proof (ose_call_resolve_lp Hr_cf Ha2 Hff2) as ->.
    inv Harg2; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
      lazymatch goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ => inv H1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with H2 : eval_expr _ _ _ _ (Econst_int (Int.repr 16) _) _ |- _ => inv H2; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
      lazymatch goal with Hs : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ => cbn [typeof] in Hs; unfold sem_binary_operation, sem_shl, sem_shift, classify_shift in Hs; cbn in Hs; inv Hs end end;
      lazymatch goal with Hca : sem_cast _ _ tuint _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end; lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
    destruct (op_full70_save_file_clear_flags _ _ _ _ _ _ _ _ _ H70 Hs_sb Hs_fn Hfn2 Hfn_r Hfc2) as (_ & Hu2 & _).
    pose proof (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2) as Hu; split; [exact Hu | exact (all4_star3_preserved_by_unchanged _ _ _ Hu)].
  - destruct (Hsw_lem _ _ _ _ _ _ _ Hsw ltac:(cbn [stmt_ok ls_ok]; repeat split; try exact I; eexists; reflexivity) eq_refl) as [Hu _]; split; [exact Hu | exact (all4_star3_preserved_by_unchanged _ _ _ Hu)].
Qed.

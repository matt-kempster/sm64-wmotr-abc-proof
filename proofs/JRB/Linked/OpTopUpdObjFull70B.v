(* OpTopUpdObjFull70B.v -- Closing `PO70UpdateObjectsRuntimeSeam` Sub-Seams:
   disjointness, `rdo`/`cds` pool, `ampd` 6-block + NULL no-op, `ump` `camcoll`
   RO, `try_print_debug_mario_object_info` exact no-op, and `UO70RuntimeInv`. *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario area save_file math_util interaction level_script level_main_scripts object_list_processor surface_load surface_collision platform_displacement object_collision debug object_helpers behavior_script.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpSaveChainAndFraming OpSaveFileRestA OpFull70TuCallCollapse OpQuarterStepAndPlatform OpTopROTables70 OpTopPartitionAndObjsA OpTopPartitionAndObjsB OpTopPartitionAndObjsC OpTopPartitionAndObjs OpTopUpdObjFull70A.
Local Open Scope Z_scope.

(* 1. Unconditional Block Disjointness + `rdo`/`cds`/`ampd` Framing *)

Local Ltac uo_id_neq := apply Pos.eqb_neq; vm_compute; reflexivity.

Theorem op_full70_rs_blocks_and_camcoll_disj :
  forall lp g b_ts b_r1 b_r2 b_ol b_prev,
    POGlobalBlocksMatch (globalenv lp) g ->
    Genv.find_symbol (globalenv lp) object_list_processor._gTimeStopState = Some b_ts ->
    Genv.find_symbol (globalenv lp) object_list_processor._gNumRoomedObjectsInMarioRoom = Some b_r1 ->
    Genv.find_symbol (globalenv lp) object_list_processor._gNumRoomedObjectsNotInMarioRoom = Some b_r2 ->
    Genv.find_symbol (globalenv lp) object_list_processor._gObjectLists = Some b_ol ->
    Genv.find_symbol (globalenv lp) object_list_processor._gPrevFrameObjectCount = Some b_prev ->
    (forall b, In b [po_bm g; po_save g; po_sfn g; po_crs g; po_lvl g; po_area g; po_camcoll g] ->
       b <> b_ts /\ b <> b_r1 /\ b <> b_r2 /\ b <> b_ol /\ b <> b_prev) /\
    (forall b, In b [po_bm g; po_save g; po_sfn g; po_crs g; po_lvl g; po_area g] -> b <> po_camcoll g).
Proof.
  intros lp g b_ts b_r1 b_r2 b_ol b_prev Hmatch Sts Sr1 Sr2 Sol Sprev.
  destruct Hmatch as (_ & Sbm & _ & _ & _ & Ssv & _ & _ & _ & _ & _ & Ssfn & Scrs & Slvl & Sarea & Scam & _).
  assert (Hne : forall id1 b1 id2 b2, Genv.find_symbol (globalenv lp) id1 = Some b1 ->
    Genv.find_symbol (globalenv lp) id2 = Some b2 -> id1 <> id2 -> b1 <> b2)
    by (intros id1 b1 id2 b2 H1 H2 Hn; eapply Genv.global_addresses_distinct; [exact Hn | exact H1 | exact H2]).
  split; intros b Hin;
  [ destruct Hin as [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]
  | destruct Hin as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]] ];
  repeat split; eapply Hne;
  first [exact Sbm | exact Ssv | exact Ssfn | exact Scrs | exact Slvl | exact Sarea | exact Scam
        | exact Sts | exact Sr1 | exact Sr2 | exact Sol | exact Sprev | uo_id_neq].
Qed.

Local Ltac uo_close_noext fns Hchk Hres id0 b0 m m' vr Hsym Hfc Hvb Hm :=
  let Pc := fresh "Pc" in set (Pc := fun fd : fundef => exists fn fid, fd = Internal fn /\ In (fid, fn) fns);
  destruct (po70_closed_set_preserves_block (globalenv _) id0 b0 (map fst fns) Pc Hsym
    (fun fid Hf => ltac:(apply in_map_iff in Hf as ([id1 fn1] & E1 & Hin1); cbn in E1; subst id1;
      destruct (Hres fid fn1 Hin1) as (bf & Hs & Hf0); exists bf, (Internal fn1);
      repeat split; try assumption; eexists _, _; split; [reflexivity | exact Hin1]))
    (fun fn Hpc => ltac:(destruct Hpc as (fn0 & fid & E0 & Hin0); inv E0; exact (Hchk fid fn0 Hin0)))
    (fun _ _ _ _ _ _ _ _ _ Hpc => ltac:(destruct Hpc as (? & ? & E & _); discriminate E))
    _ nil m _ m' vr (ex_intro _ _ (ex_intro _ _ (conj eq_refl (or_introl eq_refl)))) Hfc Hvb Hm (Forall_nil _))
    as (A & B & _ & C); exact (conj A (conj B C)).

Theorem op_full70_rdo_cds_preserve_pool :
  forall lp b_pool m t m' vr,
    jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) object_list_processor._gObjectPool = Some b_pool ->
    Mem.valid_block m b_pool -> mem_no_blk_ptr b_pool m ->
    (eval_funcall function_entry2 (globalenv lp) m (Internal debug.f_reset_debug_objectinfo) nil t m' vr \/
     eval_funcall function_entry2 (globalenv lp) m (Internal surface_load.f_clear_dynamic_surfaces) nil t m' vr) ->
    Mem.valid_block m' b_pool /\ mem_no_blk_ptr b_pool m' /\ Mem.unchanged_on (fun b _ => b = b_pool) m m'.
Proof.
  intros lp b_pool m t m' vr H70 Spool Hvb Hm [Hfc | Hfc]; destruct uo70_closed_stages_extra_audits as (_ & Hrdo & Hcds & _).
  - pose proof (po70_LO_debug lp H70) as L;
    assert (Hr : forall fid fn, In (fid, fn) po_rdo_fns -> exists bf, Genv.find_symbol (globalenv lp) fid = Some bf /\ Genv.find_funct_ptr (globalenv lp) bf = Some (Internal fn))
      by (intros fid fn H; unfold po_rdo_fns in H; repeat (destruct H as [E|H]; [inv E; eapply linkorder_resolves_funct; [exact L | vm_compute; reflexivity] |]); contradiction);
    assert (Hc : forall fid fn, In (fid, fn) po_rdo_fns -> stmt_sep_ok object_list_processor._gObjectPool (Some (map fst po_rdo_fns)) (fn_body fn) = true /\ forallb (fun '(id, _) => negb (existsb (Pos.eqb id) (map fst po_rdo_fns))) (fn_vars fn) = true)
      by (intros fid fn Hin; rewrite forallb_forall in Hrdo; exact (andb_prop _ _ (Hrdo (fid, fn) Hin)));
    uo_close_noext po_rdo_fns Hc Hr object_list_processor._gObjectPool b_pool m m' vr Spool Hfc Hvb Hm.
  - pose proof (po70_LO_sl lp H70) as L;
    assert (Hr : forall fid fn, In (fid, fn) po_cds_fns -> exists bf, Genv.find_symbol (globalenv lp) fid = Some bf /\ Genv.find_funct_ptr (globalenv lp) bf = Some (Internal fn))
      by (intros fid fn H; unfold po_cds_fns in H; repeat (destruct H as [E|H]; [inv E; eapply linkorder_resolves_funct; [exact L | vm_compute; reflexivity] |]); contradiction);
    assert (Hc : forall fid fn, In (fid, fn) po_cds_fns -> stmt_sep_ok object_list_processor._gObjectPool (Some (map fst po_cds_fns)) (fn_body fn) = true /\ forallb (fun '(id, _) => negb (existsb (Pos.eqb id) (map fst po_cds_fns))) (fn_vars fn) = true)
      by (intros fid fn Hin; rewrite forallb_forall in Hcds; exact (andb_prop _ _ (Hcds (fid, fn) Hin)));
    uo_close_noext po_cds_fns Hc Hr object_list_processor._gObjectPool b_pool m m' vr Spool Hfc Hvb Hm.
Qed.

Theorem op_full70_ampd_preserves_6blocks :
  forall lp id0 b0 m t m' vr,
    jrb_linked_full_70 lp -> In id0 uo_nonbm_6 -> Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal platform_displacement.f_apply_mario_platform_displacement) nil t m' vr ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros lp id0 b0 m t m' vr H70 Hin Hsym Hvb Hm Hfc; destruct uo70_closed_stages_extra_audits as (Hampd & _);
  destruct (po70_pipeline_resolved lp H70) as [_ _ _ _ _ _ _ _ [bamp [Samp Famp]] _ _ _ _ _ _ _ _ _ _ _ _ _ _];
  destruct (uo70_extra_resolved lp H70) as [_ _ [bapd [Sapd Fapd]] [bgmp [Sgmp Fgmp]] [bsmp [Ssmp Fsmp]] [bmtx [Smtx Fmtx]] [blm [Slm Flm]] [blt [Slt Flt]] _ _ _ _ _ _ _ _ _ _ _];
  rewrite Genv.find_funct_find_funct_ptr in Famp, Fapd, Fgmp, Fsmp, Fmtx, Flm, Flt.
  assert (Hr : forall fid fn, In (fid, fn) uo_ampd_7fns -> exists bf, Genv.find_symbol (globalenv lp) fid = Some bf /\ Genv.find_funct_ptr (globalenv lp) bf = Some (Internal fn))
    by (intros fid fn H; unfold uo_ampd_7fns in H; destruct H as [E|[E|[E|[E|[E|[E|[E|[]]]]]]]]; inv E;
        [exists bamp | exists bapd | exists bgmp | exists bsmp | exists bmtx | exists blt | exists blm]; split; assumption).
  assert (Hc : forall fid fn, In (fid, fn) uo_ampd_7fns -> stmt_sep_ok id0 (Some (map fst uo_ampd_7fns)) (fn_body fn) = true /\ forallb (fun '(id, _) => negb (existsb (Pos.eqb id) (map fst uo_ampd_7fns))) (fn_vars fn) = true)
    by (intros fid fn H; rewrite forallb_forall in Hampd; pose proof (Hampd id0 Hin) as H1; rewrite forallb_forall in H1; exact (andb_prop _ _ (H1 (fid, fn) H))).
  uo_close_noext uo_ampd_7fns Hc Hr id0 b0 m m' vr Hsym Hfc Hvb Hm.
Qed.

Theorem op_full70_ampd_null_noop :
  forall lp b_plat b_ts b_mobj m0 vplat ts vmobj t m1 vres,
    Genv.find_symbol (globalenv lp) platform_displacement._gMarioPlatform = Some b_plat -> Genv.find_symbol (globalenv lp) platform_displacement._gTimeStopState = Some b_ts ->
    Genv.find_symbol (globalenv lp) platform_displacement._gMarioObject = Some b_mobj -> Mem.load Mptr m0 b_plat 0 = Some vplat ->
    Mem.load Mint32 m0 b_ts 0 = Some (Vint ts) -> Mem.load Mptr m0 b_mobj 0 = Some vmobj ->
    (vplat = Vnullptr \/ vmobj = Vnullptr \/ Int.and ts (Int.shl (Int.repr 1) (Int.repr 6)) <> Int.zero) ->
    eval_funcall function_entry2 (globalenv lp) m0 (Internal platform_displacement.f_apply_mario_platform_displacement) nil t m1 vres -> m1 = m0 /\ t = E0.
Proof. intros; eapply OpQuarterStepAndPlatform.eval_funcall_apply_mario_platform_displacement_null_noop; eassumption. Qed.

(* 2. Abstract Closed-Set By-Value RO Engine & `update_mario_platform` `camcoll` *)

Local Lemma uo_pv_eval_sound : forall (ge : genv) id0 b0 e le m,
  Genv.find_symbol ge id0 = Some b0 -> env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
  (forall a v, eval_expr ge e le m a v -> expr_pv id0 a = true -> val_no_blk b0 v) /\
  (forall a loc ofs bf, eval_lvalue ge e le m a loc ofs bf -> lval_pv id0 a = true -> loc <> b0).
Proof.
  assert (Hbv : forall b0 ty m loc ofs bf v, mem_no_blk_ptr b0 m -> is_by_value_ty ty = true -> deref_loc ty m loc ofs bf v -> val_no_blk b0 v)
    by (intros b0 ty m loc ofs bf v Hm Hbv Hd; unfold is_by_value_ty in Hbv; inv Hd; try (eapply osr_mem_load_no_blk; [exact Hm | eassumption]);
        try (lazymatch goal with H : access_mode _ = _ |- _ => rewrite H in Hbv; discriminate end); lazymatch goal with H : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv H; exact I end).
  assert (Hu : forall b0 op v1 t1 m v, val_no_blk b0 v1 -> sem_unary_operation op v1 t1 m = Some v -> val_no_blk b0 v)
    by (intros b0 op v1 t1 m v Hv Hu; destruct op; unfold sem_unary_operation, sem_notbool, sem_notint, sem_neg, sem_absfloat in Hu;
        repeat match goal with H : Some _ = Some _ |- _ => inv H | H : None = Some _ |- _ => discriminate H | H : option_map _ ?x = Some _ |- _ => destruct x; cbn in H
        | H : match ?x with _ => _ end = Some _ |- _ => destruct x | H : (if ?c then _ else _) = Some _ |- _ => destruct c end;
        unfold Val.of_bool; repeat match goal with |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; exact Hv).
  assert (Hb : forall b0 ge op v1 t1 v2 t2 m v, val_no_blk b0 v1 -> val_no_blk b0 v2 -> sem_binary_operation ge op v1 t1 v2 t2 m = Some v -> val_no_blk b0 v)
    by (intros b0 ge op v1 t1 v2 t2 m v H1 H2 Hb; destruct op;
        unfold sem_binary_operation, sem_add, sem_sub, sem_mul, sem_div, sem_mod, sem_and, sem_or, sem_xor, sem_shl, sem_shr, sem_cmp, sem_binarith, sem_shift, sem_add_ptr_int, sem_add_ptr_long, cmp_ptr in Hb;
        repeat match goal with H : Some _ = Some _ |- _ => inv H | H : None = Some _ |- _ => discriminate H | H : option_map _ ?x = Some _ |- _ => destruct x; cbn in H
        | H : match ?x with _ => _ end = Some _ |- _ => destruct x | H : (if ?c then _ else _) = Some _ |- _ => destruct c end;
        unfold Val.of_bool, Val.of_optbool; repeat match goal with |- val_no_blk _ (match ?x with _ => _ end) => destruct x | |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact H1; exact H2).
  intros ge id0 b0 e le m Hsym He Hle Hm; apply eval_expr_lvalue_ind; cbn [expr_pv lval_pv]; intros; try exact I; try discriminate; try (unfold Vptrofs; destruct Archi.ptr64; exact I).
  - exact (Hle _ _ H). - exact (H0 H1). - eapply Hu; [exact (H0 H2) | exact H1].
  - apply andb_prop in H4 as [A B]; eapply Hb; [exact (H0 A) | exact (H2 B) | exact H3].
  - eapply osr_sem_cast_no_blk; [exact (H0 H2) | exact H1].
  - destruct a; try (exfalso; inv H; fail); cbn [expr_pv lval_pv typeof] in *;
    [ destruct (Pos.eqb i id0) eqn:Eq; [exact (Hbv b0 t _ _ _ _ _ Hm H2 H1) |
        assert (Hne : loc <> b0) by (inv H; [exact (He _ _ _ ltac:(eassumption)) | eapply Genv.global_addresses_distinct; [exact (proj1 (Pos.eqb_neq i id0) Eq) | eassumption | exact Hsym]]);
        inv H1; [eapply osr_mem_load_no_blk; [exact Hm | eassumption] | exact Hne | exact Hne | lazymatch goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf; exact I end]]
    | pose proof (H0 H2) as Hne; inv H1; [eapply osr_mem_load_no_blk; [exact Hm | eassumption] | exact Hne | exact Hne | lazymatch goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf; exact I end]
    | pose proof (H0 H2) as Hne; inv H1; [eapply osr_mem_load_no_blk; [exact Hm | eassumption] | exact Hne | exact Hne | lazymatch goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf; exact I end] ].
  - exact (He _ _ _ H). - apply negb_true_iff, Pos.eqb_neq in H1; eapply Genv.global_addresses_distinct; [exact H1 | exact H0 | exact Hsym].
  - exact (H0 H1). - lazymatch goal with Hr : _ id0 _ = true |- _ => exact (H0 Hr) end. - lazymatch goal with Hr : _ id0 _ = true |- _ => exact (H0 Hr) end.
Qed.

Theorem uo70_closed_set_preserves_pv :
  forall (ge : genv) (id0 idc : ident) (b0 : block) (ids : list ident) (Pfn : function -> Prop),
    Genv.find_symbol ge id0 = Some b0 ->
    (forall fid, In fid ids -> exists bf fn, Genv.find_symbol ge fid = Some bf /\ Genv.find_funct_ptr ge bf = Some (Internal fn) /\ Pfn fn) ->
    (forall fn, Pfn fn -> stmt_pv id0 (fn_body fn) = true /\ stmt_sep_ok idc (Some ids) (fn_body fn) = true /\
       forallb (fun '(id, _) => negb (existsb (Pos.eqb id) ids)) (fn_vars fn) = true) ->
    forall fn va m t m' vr, Pfn fn -> eval_funcall function_entry2 ge m (Internal fn) va t m' vr ->
      Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) va ->
      Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vr /\ Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros ge id0 idc b0 ids Pfn Hsym Hres Hfn.
  assert (Hel : forall e le m0 al tys va, env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m0 -> eval_exprlist ge e le m0 al tys va -> exprlist_pv id0 al = true -> Forall (val_no_blk b0) va)
    by (intros e le m0 al tys va He Hle Hm0 Hex; induction Hex; intro Hnv; [constructor | cbn in Hnv; apply andb_prop in Hnv as [A B]; constructor; [eapply osr_sem_cast_no_blk; [exact (proj1 (uo_pv_eval_sound _ _ _ _ _ _ Hsym He Hle Hm0) _ _ H A) | exact H0] | exact (IHHex B)]]).
  assert (Hsel_pv : forall n ls, ls_pv id0 ls = true -> stmt_pv id0 (seq_of_labeled_statement (select_switch n ls)) = true)
    by (assert (Hs : forall l, ls_pv id0 l = true -> stmt_pv id0 (seq_of_labeled_statement l) = true) by (induction l; cbn; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity);
        intros n ls H; apply Hs; unfold select_switch; assert (Hc : forall l, ls_pv id0 l = true -> ls_pv id0 (select_switch_default l) = true /\ match select_switch_case n l with Some l1 => ls_pv id0 l1 = true | None => True end) by (induction l as [| oz s r IH]; cbn; auto; intro H0; apply andb_prop in H0 as [A B]; destruct (IH B) as [Hd Hc]; destruct oz as [z|]; [split; auto; destruct (zeq z n); [cbn; rewrite A, B; reflexivity | exact Hc] | split; [cbn; rewrite A, B; reflexivity | exact Hc]]); destruct (Hc ls H); destruct (select_switch_case n ls); assumption).
  assert (Hsel_cl : forall n ls, ls_sep_ok idc (Some ids) ls = true -> stmt_sep_ok idc (Some ids) (seq_of_labeled_statement (select_switch n ls)) = true)
    by (assert (Hs : forall l, ls_sep_ok idc (Some ids) l = true -> stmt_sep_ok idc (Some ids) (seq_of_labeled_statement l) = true) by (induction l; cbn; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity);
        intros n ls H; apply Hs; unfold select_switch; assert (Hc : forall l, ls_sep_ok idc (Some ids) l = true -> ls_sep_ok idc (Some ids) (select_switch_default l) = true /\ match select_switch_case n l with Some l1 => ls_sep_ok idc (Some ids) l1 = true | None => True end) by (induction l as [| oz s r IH]; cbn; auto; intro H0; apply andb_prop in H0 as [A B]; destruct (IH B) as [Hd Hc]; destruct oz as [z|]; [split; auto; destruct (zeq z n); [cbn; rewrite A, B; reflexivity | exact Hc] | split; [cbn; rewrite A, B; reflexivity | exact Hc]]); destruct (Hc ls H); destruct (select_switch_case n ls); assumption).
  set (Ps := fun e le m0 s (_ : trace) le' m1 out => stmt_pv id0 s = true -> stmt_sep_ok idc (Some ids) s = true ->
    (forall id, In id ids -> e ! id = None) -> Mem.valid_block m0 b0 -> mem_no_blk_ptr b0 m0 -> env_no_blk b0 e -> tenv_no_blk b0 le ->
    Mem.valid_block m1 b0 /\ mem_no_blk_ptr b0 m1 /\ tenv_no_blk b0 le' /\ match out with Out_return (Some (v, _)) => val_no_blk b0 v | _ => True end /\ Mem.unchanged_on (fun b _ => b = b0) m0 m1).
  set (Pf := fun m0 fd va (_ : trace) m1 vr0 => (exists fn, fd = Internal fn /\ Pfn fn) ->
    Mem.valid_block m0 b0 -> mem_no_blk_ptr b0 m0 -> Forall (val_no_blk b0) va -> Mem.valid_block m1 b0 /\ mem_no_blk_ptr b0 m1 /\ val_no_blk b0 vr0 /\ Mem.unchanged_on (fun b _ => b = b0) m0 m1).
  assert (Hm_ind : forall m0 fd va t0 m1 vr0, eval_funcall function_entry2 ge m0 fd va t0 m1 vr0 -> Pf m0 fd va t0 m1 vr0).
  { apply (eval_funcall_ind2 function_entry2 ge Ps Pf); subst Ps Pf; cbn beta;
    try solve [intros; refine (conj _ (conj _ (conj _ (conj I (Mem.unchanged_on_refl _ _))))); assumption].
    - intros e le m0 a1 a2 loc ofs bf v2 v m1 Hl Hex Hca Ha Hpv _ _ Hv0 Hm0 He Hle; cbn in Hpv; apply andb_prop in Hpv as [H1 H2].
      pose proof (proj2 (uo_pv_eval_sound _ _ _ _ _ _ Hsym He Hle Hm0) _ _ _ _ Hl H1) as Hne;
      pose proof (osr_sem_cast_no_blk _ _ _ _ _ _ (proj1 (uo_pv_eval_sound _ _ _ _ _ _ Hsym He Hle Hm0) _ _ Hex H2) Hca) as Hv;
      destruct (f70_assign_loc_no_blk _ _ _ _ _ _ _ _ _ Hv0 Hm0 Hv Ha) as [Hv' Hm'];
      assert (Hu : Mem.unchanged_on (fun b _ => b = b0) m0 m1) by (inv Ha; [eapply Mem.store_unchanged_on; [eassumption | intros ? _ ->; exact (Hne eq_refl)] | eapply Mem.storebytes_unchanged_on; [eassumption | intros ? _ ->; exact (Hne eq_refl)] | lazymatch goal with Hsb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hsb; eapply Mem.store_unchanged_on; [eassumption | intros ? _ ->; exact (Hne eq_refl)] end]);
      exact (conj Hv' (conj Hm' (conj Hle (conj I Hu)))).
    - intros e le m0 id a v Hex Hpv _ _ Hv0 Hm0 He Hle; cbn in Hpv; pose proof (proj1 (uo_pv_eval_sound _ _ _ _ _ _ Hsym He Hle Hm0) _ _ Hex Hpv) as Hv;
      split; [exact Hv0 | split; [exact Hm0 | split; [| exact (conj I (Mem.unchanged_on_refl _ _))]]]; intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hv | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m0 oid a al ta tr cc vf va f t0 m1 vr0 Hty Hev Hal Hff _ _ IH Hpv Hcl Hd Hv0 Hm0 He Hle; destruct a; cbn [stmt_sep_ok] in Hcl; try discriminate;
      lazymatch type of Hcl with match ?ty with _ => _ end = true => destruct ty; try discriminate end; apply andb_prop in Hcl as [Hinb _]; destruct (proj1 (existsb_exists _ _) Hinb) as [fid [Hfin Eeq]]; apply Pos.eqb_eq in Eeq; subst fid;
      destruct (Hres _ Hfin) as (bf & fn1 & Hsf & Hff0 & Hp1); inv Hev; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [rewrite (Hd _ Hfin) in *; discriminate | rewrite Hsf in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end] end;
      lazymatch goal with Hd0 : deref_loc _ _ _ _ _ _ |- _ => inv Hd0; try (cbn in *; discriminate); cbn [Genv.find_funct] in Hff; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| contradiction]; rewrite Hff0 in Hff; inv Hff end;
      cbn [stmt_pv] in Hpv; apply andb_prop in Hpv as [_ Halok]; destruct (IH (ex_intro _ fn1 (conj eq_refl Hp1)) Hv0 Hm0 (Hel _ _ _ _ _ _ He Hle Hm0 Hal Halok)) as (Hv' & Hm' & Hvr & Hu);
      split; [exact Hv' | split; [exact Hm' | split; [| exact (conj I Hu)]]]; destruct oid as [id2|]; cbn [set_opttemp]; [| exact Hle]; intros k v0 Eg; destruct (peq k id2) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros; cbn [stmt_sep_ok] in *; discriminate.
    - intros e le m0 s1 s2 t1 le1 m1 t2 le2 m2 out _ IH1 _ IH2 Hpv Hcl Hd Hv0 Hm0 He Hle; cbn in Hpv, Hcl; apply andb_prop in Hpv as [P1 P2]; apply andb_prop in Hcl as [C1 C2];
      destruct (IH1 P1 C1 Hd Hv0 Hm0 He Hle) as (Hv1 & Hm1 & Hle1 & _ & Hu1); destruct (IH2 P2 C2 Hd Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & Ho2 & Hu2); exact (conj Hv2 (conj Hm2 (conj Hle2 (conj Ho2 (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2))))).
    - intros e le m0 s1 s2 t1 le1 m1 out _ IH _ Hpv Hcl Hd Hv0 Hm0 He Hle; cbn in Hpv, Hcl; exact (IH (proj1 (andb_prop _ _ Hpv)) (proj1 (andb_prop _ _ Hcl)) Hd Hv0 Hm0 He Hle).
    - intros e le m0 a s1 s2 v1 b t0 le' m1 out _ _ _ IH Hpv Hcl Hd Hv0 Hm0 He Hle; cbn in Hpv, Hcl; apply andb_prop in Hpv as [P12 P3]; apply andb_prop in P12 as [_ P2]; apply andb_prop in Hcl as [C12 C3]; apply andb_prop in C12 as [_ C2]; destruct b; [exact (IH P2 C2 Hd Hv0 Hm0 He Hle) | exact (IH P3 C3 Hd Hv0 Hm0 He Hle)].
    - intros e le m0 a v Hex Hpv _ _ Hv0 Hm0 He Hle; cbn in Hpv; exact (conj Hv0 (conj Hm0 (conj Hle (conj (proj1 (uo_pv_eval_sound _ _ _ _ _ _ Hsym He Hle Hm0) _ _ Hex Hpv) (Mem.unchanged_on_refl _ _))))).
    - intros e le m0 s1 s2 t0 le' m1 out1 out _ IH Hst Hpv Hcl Hd Hv0 Hm0 He Hle; cbn in Hpv, Hcl; destruct (IH (proj1 (andb_prop _ _ Hpv)) (proj1 (andb_prop _ _ Hcl)) Hd Hv0 Hm0 He Hle) as (Hv1 & Hm1 & Hle1 & Ho1 & Hu1); split; [exact Hv1 | split; [exact Hm1 | split; [exact Hle1 | split; [inv Hst; exact Ho1 | exact Hu1]]]].
    - intros e le m0 s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out _ IH1 _ _ IH2 Hst Hpv Hcl Hd Hv0 Hm0 He Hle; cbn in Hpv, Hcl; apply andb_prop in Hpv as [P1 P2]; apply andb_prop in Hcl as [C1 C2];
      destruct (IH1 P1 C1 Hd Hv0 Hm0 He Hle) as (Hv1 & Hm1 & Hle1 & _ & Hu1); destruct (IH2 P2 C2 Hd Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & Ho2 & Hu2); split; [exact Hv2 | split; [exact Hm2 | split; [exact Hle2 | split; [inv Hst; exact Ho2 | exact (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2)]]]].
    - intros e le m0 s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out _ IH1 _ _ IH2 _ IH3 Hpv Hcl Hd Hv0 Hm0 He Hle; pose proof (andb_prop _ _ Hpv) as [P1 P2]; pose proof (andb_prop _ _ Hcl) as [C1 C2];
      destruct (IH1 P1 C1 Hd Hv0 Hm0 He Hle) as (Hv1 & Hm1 & Hle1 & _ & Hu1); destruct (IH2 P2 C2 Hd Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & _ & Hu2); destruct (IH3 Hpv Hcl Hd Hv2 Hm2 He Hle2) as (Hv3 & Hm3 & Hle3 & Ho3 & Hu3);
      exact (conj Hv3 (conj Hm3 (conj Hle3 (conj Ho3 (Mem.unchanged_on_trans _ _ _ _ Hu1 (Mem.unchanged_on_trans _ _ _ _ Hu2 Hu3)))))).
    - intros e le m0 a t0 v n sl le' m1 out _ _ _ IH Hpv Hcl Hd Hv0 Hm0 He Hle; cbn in Hpv, Hcl;
      destruct (IH (Hsel_pv n sl (proj2 (andb_prop _ _ Hpv))) (Hsel_cl n sl (proj2 (andb_prop _ _ Hcl))) Hd Hv0 Hm0 He Hle) as (Hv1 & Hm1 & Hle1 & Ho1 & Hu1); split; [exact Hv1 | split; [exact Hm1 | split; [exact Hle1 | split; [destruct out; cbn; exact Ho1 | exact Hu1]]]].
    - intros m0 f va t0 e le1 le2 m1 m2 out vr0 m3 Hfe _ IH Horv Hfr (fn0 & E0 & Hp0) Hv0 Hm0 Hfa; inv E0; inv Hfe; destruct (Hfn fn0 Hp0) as (Hpv & Hcl0 & Hvd);
      lazymatch goal with Hal : alloc_variables _ empty_env m0 (fn_vars fn0) e m1, Hbp : bind_parameter_temps _ _ _ = Some le1 |- _ =>
        destruct (f70_alloc_vars_no_blk ge b0 empty_env m0 (fn_vars fn0) e m1 Hv0 Hm0 (fun _ _ _ Eg => ltac:(unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate)) Hal) as (Hv1 & Hm1 & He1);
        assert (Hd1 : forall id, In id ids -> e ! id = None) by (assert (Hg : forall e0 mA vs eB mB, alloc_variables ge e0 mA vs eB mB -> (forall id, In id ids -> e0 ! id = None) -> forallb (fun '(id, _) => negb (existsb (Pos.eqb id) ids)) vs = true -> forall id, In id ids -> eB ! id = None) by (induction 1; intros He0 Hv_d id1 Hi; [exact (He0 id1 Hi) | cbn in Hv_d; apply andb_prop in Hv_d as [H1d H2d]; apply IHalloc_variables; [intros k Hk; destruct (peq k id) as [-> | Hn]; [apply negb_true_iff in H1d; exfalso; eapply diff_false_true; rewrite <- H1d; apply existsb_exists; exists id; split; [exact Hk | apply Pos.eqb_refl] | rewrite PTree.gso by exact Hn; exact (He0 k Hk)] | exact H2d | exact Hi]]); exact (Hg _ _ _ _ _ Hal (fun id _ => PTree.gempty _ id) Hvd));
        assert (Hal_u : Mem.unchanged_on (fun b _ => b = b0) m0 m1) by (assert (Ha : forall e0 mA vs eB mB, alloc_variables ge e0 mA vs eB mB -> Mem.valid_block mA b0 -> Mem.unchanged_on (fun b _ => b = b0) mA mB) by (induction 1; intro Hva; [apply Mem.unchanged_on_refl | eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; eassumption | apply IHalloc_variables; eapply Mem.valid_block_alloc; eassumption]]); exact (Ha _ _ _ _ _ Hal Hv0));
        destruct (IH Hpv Hcl0 Hd1 Hv1 Hm1 He1 (f70_bind_params_no_blk b0 _ _ _ _ (f70_create_undef_no_blk b0 (fn_temps fn0)) Hfa Hbp)) as (Hv2 & Hm2 & _ & Ho2 & Hu2);
        assert (Hbl : forall b lo hi, In (b, lo, hi) (blocks_of_env ge e) -> b <> b0) by (intros b lo hi Hinb; apply in_map_iff in Hinb as ([id2 [b2 ty2]] & E2 & HinE); inv E2; exact (He1 _ _ _ (PTree.elements_complete _ _ _ HinE)));
        destruct (f70_free_list_no_blk b0 _ m2 m3 Hv2 Hm2 Hbl Hfr) as [Hv3 Hm3];
        assert (Hfr_u : Mem.unchanged_on (fun b _ => b = b0) m2 m3) by (clear -Hfr Hbl; revert m2 m3 Hfr; induction (blocks_of_env ge e) as [| [[b lo] hi] r IHr]; intros mA mB Hf; cbn in Hf; [inv Hf; apply Mem.unchanged_on_refl | destruct (Mem.free mA b lo hi) as [mC|] eqn:Ef; [| discriminate]; eapply Mem.unchanged_on_trans; [eapply Mem.free_unchanged_on; [exact Ef | intros ? _ ->; exact (Hbl _ _ _ (or_introl eq_refl) eq_refl)] | exact (IHr (fun b1 l1 h1 Hi => Hbl _ _ _ (or_intror Hi)) mC mB Hf)]]);
        refine (conj Hv3 (conj Hm3 (conj _ (Mem.unchanged_on_trans _ _ _ _ Hal_u (Mem.unchanged_on_trans _ _ _ _ Hu2 Hfr_u)))));
        destruct out as [| | | [[v0 ty0]|]]; cbn in Horv; try contradiction; [destruct (fn_return fn0); cbn in Horv; try contradiction; subst vr0; exact I | destruct Horv as [_ Hcast]; eapply osr_sem_cast_no_blk; [exact Ho2 | exact Hcast] | destruct (fn_return fn0); cbn in Horv; try contradiction; subst vr0; exact I] end.
    - intros ? ? ? ? ? ? ? ? ? _ (? & E & _); discriminate E. }
  intros fn va m t m' vr Hp Hfc Hvb Hm Hfa; exact (Hm_ind _ _ _ _ _ _ Hfc (ex_intro _ fn (conj eq_refl Hp)) Hvb Hm Hfa).
Qed.

Local Definition uo_ump_ids : list ident :=
  [ platform_displacement._update_mario_platform; surface_collision._find_floor; surface_collision._find_floor_from_list; object_helpers._absf ].
Local Lemma uo_ump_closed_checks :
  forallb (fun nf => stmt_pv surface_collision._gCheckingSurfaceCollisionsForCamera (fn_body (snd nf)) &&
    stmt_sep_ok save_file._gSaveBuffer (Some uo_ump_ids) (fn_body (snd nf)) && forallb (fun '(id, _) => negb (existsb (Pos.eqb id) uo_ump_ids)) (fn_vars (snd nf))) po_ump_fns = true.
Proof. vm_compute; reflexivity. Qed.

Theorem op_full70_ump_preserves_camcoll :
  forall lp b_cam m t m' vr,
    jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) surface_collision._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
    Mem.valid_block m b_cam -> mem_no_blk_ptr b_cam m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal platform_displacement.f_update_mario_platform) nil t m' vr ->
    Mem.valid_block m' b_cam /\ mem_no_blk_ptr b_cam m' /\ Mem.unchanged_on (fun b _ => b = b_cam) m m'.
Proof.
  intros lp b_cam m t m' vr H70 Hsym Hvb Hm Hfc; pose proof (po70_LO_pd lp H70) as L1; pose proof (po70_LO_sc lp H70) as L2; pose proof (po70_LO_oh lp H70) as L3.
  destruct (uo70_closed_set_preserves_pv (globalenv lp) surface_collision._gCheckingSurfaceCollisionsForCamera save_file._gSaveBuffer b_cam uo_ump_ids (fun fn => exists fid, In (fid, fn) po_ump_fns) Hsym
    (fun fid H => ltac:(unfold uo_ump_ids in H; destruct H as [<-|[<-|[<-|[<-|[]]]]];
      [ assert (R : exists b, Genv.find_symbol (globalenv lp) platform_displacement._update_mario_platform = Some b /\ Genv.find_funct_ptr (globalenv lp) b = Some (Internal platform_displacement.f_update_mario_platform)) by (eapply linkorder_resolves_funct; [exact L1 | vm_compute; reflexivity]); destruct R as [b [A B]]; exists b, platform_displacement.f_update_mario_platform; repeat split; try assumption; eexists; left; reflexivity
      | assert (R : exists b, Genv.find_symbol (globalenv lp) surface_collision._find_floor = Some b /\ Genv.find_funct_ptr (globalenv lp) b = Some (Internal surface_collision.f_find_floor)) by (eapply linkorder_resolves_funct; [exact L2 | vm_compute; reflexivity]); destruct R as [b [A B]]; exists b, surface_collision.f_find_floor; repeat split; try assumption; eexists; right; left; reflexivity
      | assert (R : exists b, Genv.find_symbol (globalenv lp) surface_collision._find_floor_from_list = Some b /\ Genv.find_funct_ptr (globalenv lp) b = Some (Internal surface_collision.f_find_floor_from_list)) by (eapply linkorder_resolves_funct; [exact L2 | vm_compute; reflexivity]); destruct R as [b [A B]]; exists b, surface_collision.f_find_floor_from_list; repeat split; try assumption; eexists; right; right; left; reflexivity
      | assert (R : exists b, Genv.find_symbol (globalenv lp) object_helpers._absf = Some b /\ Genv.find_funct_ptr (globalenv lp) b = Some (Internal object_helpers.f_absf)) by (eapply linkorder_resolves_funct; [exact L3 | vm_compute; reflexivity]); destruct R as [b [A B]]; exists b, object_helpers.f_absf; repeat split; try assumption; eexists; right; right; right; left; reflexivity ]))
    (fun fn H => ltac:(destruct H as [fid Hin]; pose proof (proj1 (forallb_forall _ _) uo_ump_closed_checks (fid, fn) Hin) as Hc; apply andb_prop in Hc as [Hc Hvd]; apply andb_prop in Hc as [Hp Hs]; exact (conj Hp (conj Hs Hvd))))
    _ nil m t m' vr (ex_intro _ _ (or_introl eq_refl)) Hfc Hvb Hm (Forall_nil _)) as (A & B & _ & C); exact (conj A (conj B C)).
Qed.

(* 3. Unconditional Byte-for-Byte No-Op for `try_print_debug_mario_object_info` *)

Lemma uo_eval_gvar_load : forall (ge : genv) le m id ty ch b v,
  Genv.find_symbol ge id = Some b -> access_mode ty = By_value ch -> eval_expr ge empty_env le m (Evar id ty) v -> Mem.load ch m b 0 = Some v.
Proof.
  intros ge le m id ty ch b v Hsym Ham He; inv He;
  lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | rewrite Hsym in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end] end;
  lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof] in *; try rewrite Ham in *; try discriminate; lazymatch goal with E : By_value _ = By_value _ |- _ => inv E end; unfold Mem.loadv in *; rewrite Ptrofs.unsigned_zero in *; assumption end.
Qed.

Lemma uo_eval_gfun : forall (ge : genv) le m id ty b v,
  Genv.find_symbol ge id = Some b -> (exists ps r cc, ty = Tfunction ps r cc) -> eval_expr ge empty_env le m (Evar id ty) v -> v = Vptr b Ptrofs.zero.
Proof.
  intros ge le m id ty b v Hsym (ps & r & cc & ->) He; inv He;
  lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | rewrite Hsym in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end] end;
  lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn in *; try discriminate; reflexivity end.
Qed.

Local Lemma uo_dflags_bit0_false : forall (ge : genv) le m tid dflags v b,
  le ! tid = Some (Vint dflags) -> Int.and dflags (Int.repr 1) = Int.zero ->
  eval_expr ge empty_env le m (Ebinop Oand (Etempvar tid tint) (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 0) tint) tint) tint) v ->
  bool_val v tint m = Some b -> b = false.
Proof.
  intros ge le m tid dflags v b Hle Hz He Hb; inv He; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
  lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Ht; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; rewrite Hle in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end end;
  lazymatch goal with Hs : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ => inv Hs; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; repeat lazymatch goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Hc; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end; lazymatch goal with Hsh : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ => cbv [typeof sem_binary_operation sem_shl sem_shift classify_shift typeconv remove_attributes tint cast_int_int] in Hsh; change (Int.ltu (Int.repr 0) Int.iwordsize) with true in Hsh; cbn iota in Hsh; inv Hsh end end;
  lazymatch goal with Ha : sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ => cbv [typeof sem_binary_operation sem_and sem_binarith classify_binarith sem_cast classify_cast typeconv remove_attributes tint binarith_type cast_int_int Archi.ptr64] in Ha; inv Ha end;
  replace (Int.shl (Int.repr 1) (Int.repr 0)) with (Int.repr 1) in Hb by (apply Int.same_if_eq; vm_compute; reflexivity);
  rewrite Hz in Hb; unfold tint in Hb; rewrite OpMarioStep.bool_val_int in Hb; rewrite Int.eq_true in Hb; cbn [negb] in Hb; inv Hb; reflexivity.
Qed.

Local Lemma uo_pd_botup_noop : forall (ge : genv) b_df dflags m va t m' vr,
  Genv.find_symbol ge debug._gDebugInfoFlags = Some b_df -> Mem.load Mint32 m b_df 0 = Some (Vint dflags) -> Int.and dflags (Int.repr 1) = Int.zero ->
  eval_funcall function_entry2 ge m (Internal debug.f_print_debug_bottom_up) va t m' vr -> m' = m /\ t = E0.
Proof.
  intros ge b_df dflags m va t m' vr Sdf Ldf Hz Hfc; inv Hfc; lazymatch goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end;
  cbn [debug.f_print_debug_bottom_up fn_vars fn_params fn_temps fn_body fn_return] in *; lazymatch goal with H : alloc_variables _ _ _ nil _ _ |- _ => inv H end;
  lazymatch goal with H : Mem.free_list _ _ = Some _ |- _ => unfold blocks_of_env, empty_env in H; cbn in H; inv H end;
  lazymatch goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => inv H; [| lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end;
  lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _, Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hs; inv Hi end;
  lazymatch goal with He : eval_expr _ _ _ _ (Evar debug._gDebugInfoFlags _) _ |- _ => eapply uo_eval_gvar_load in He; [rewrite Ldf in He; inv He | exact Sdf | reflexivity] end;
  lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _, Hb : bool_val _ _ _ = Some ?bb |- _ => pose proof (uo_dflags_bit0_false _ _ _ _ _ _ bb (PTree.gss _ _ _) Hz He Hb) as -> end;
  lazymatch goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end; rewrite E0_left; auto.
Qed.

Local Lemma uo_pd_mapinfo_noop : forall (ge : genv) b_df dflags m va t m' vr,
  Genv.find_symbol ge debug._gDebugInfoFlags = Some b_df -> Mem.load Mint32 m b_df 0 = Some (Vint dflags) -> Int.and dflags (Int.repr 1) = Int.zero ->
  eval_funcall function_entry2 ge m (Internal debug.f_print_debug_top_down_mapinfo) va t m' vr -> m' = m /\ t = E0.
Proof.
  intros ge b_df dflags m va t m' vr Sdf Ldf Hz Hfc; inv Hfc; lazymatch goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end;
  cbn [debug.f_print_debug_top_down_mapinfo fn_vars fn_params fn_temps fn_body fn_return] in *; lazymatch goal with H : alloc_variables _ _ _ nil _ _ |- _ => inv H end;
  lazymatch goal with H : Mem.free_list _ _ = Some _ |- _ => unfold blocks_of_env, empty_env in H; cbn in H; inv H end;
  lazymatch goal with H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv H end;
  [ lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sifthenelse _ _ _)) _ _ _ _, H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sifthenelse _ _ _)) _ _ _ _ |- _ =>
      inv H1; [| lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
      lazymatch goal with Hs1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _, Hi1 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hs1; inv Hi1; lazymatch goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ => destruct bb; inv Hbr end end;
      inv H2; [| lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
      lazymatch goal with Hs2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _, Hi2 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
        inv Hs2; inv Hi2; lazymatch goal with He : eval_expr _ _ _ _ (Evar debug._gDebugInfoFlags _) _ |- _ => eapply uo_eval_gvar_load in He; [rewrite Ldf in He; inv He | exact Sdf | reflexivity] end;
        lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _, Hb : bool_val _ _ _ = Some ?bb |- _ => pose proof (uo_dflags_bit0_false _ _ _ _ _ _ bb (PTree.gss _ _ _) Hz He Hb) as -> end;
        lazymatch goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end end; rewrite !E0_left; auto
  | lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sifthenelse _ _ _)) _ _ _ _ |- _ =>
      inv H1; [| lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
      lazymatch goal with Hs1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _, Hi1 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
        inv Hs1; inv Hi1; lazymatch goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ => destruct bb; [inv Hbr; rewrite E0_left; auto | inv Hbr; contradiction] end end end ].
Qed.

Theorem op_full70_try_print_debug_noop :
  forall lp b_dpage b_dflags dflags m t m' vres,
    jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) debug._sDebugPage = Some b_dpage ->
    Genv.find_symbol (globalenv lp) debug._gDebugInfoFlags = Some b_dflags ->
    Mem.load Mint8signed m b_dpage 0 = Some (Vint Int.zero) -> Mem.load Mint32 m b_dflags 0 = Some (Vint dflags) ->
    Int.and dflags (Int.repr 1) = Int.zero ->
    eval_funcall function_entry2 (globalenv lp) m (Internal debug.f_try_print_debug_mario_object_info) nil t m' vres -> m' = m /\ t = E0.
Proof.
  intros lp b_dpage b_dflags dflags m t m' vres H70 Sdp Sdf Ldp Ldf Hz Hfc;
  pose proof (uo70_extra_resolved lp H70) as Hres; destruct (er_pd_mapinfo _ Hres) as [bmi [Smi Fmi]]; destruct (er_pd_botup _ Hres) as [bbu [Sbu Fbu]]; clear Hres.
  assert (H1_norm : forall le0 t0 le1 m1 out1, exec_stmt function_entry2 (globalenv lp) empty_env le0 m (Ssequence (Sset debug._t'6 (Evar debug._gMarioObject (tptr (Tstruct debug._Object noattr)))) (Sifthenelse (Ebinop One (Etempvar debug._t'6 (tptr (Tstruct debug._Object noattr))) (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint) (Ssequence (Sset debug._t'7 (Evar debug._sDebugPage tschar)) (Sswitch (Etempvar debug._t'7 tschar) (LScons (Some 1) (Ssequence (Scall None (Evar debug._print_surfaceinfo (Tfunction nil tvoid cc_default)) nil) Sbreak) (LScons (Some 4) (Ssequence (Scall None (Evar debug._print_effectinfo (Tfunction nil tvoid cc_default)) nil) Sbreak) (LScons (Some 5) (Ssequence (Scall None (Evar debug._print_enemyinfo (Tfunction nil tvoid cc_default)) nil) Sbreak) (LScons None Sbreak LSnil)))))) Sskip)) t0 le1 m1 out1 -> t0 = E0 /\ m1 = m /\ out1 = Out_normal)
    by (intros le0 t0 le1 m1 out1 Hx; inv Hx; [| lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
        lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _, Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hs; inv Hi end;
        lazymatch goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ => destruct bb; [| inv Hbr; rewrite E0_left; auto] end;
        lazymatch goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sswitch _ _)) _ _ _ _ |- _ =>
          inv Hbr; [| lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
          lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _, Hsw : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ _ |- _ => inv Hs; inv Hsw end;
          lazymatch goal with He : eval_expr _ _ _ _ (Evar debug._sDebugPage _) _ |- _ => eapply uo_eval_gvar_load in He; [rewrite Ldp in He; inv He | exact Sdp | reflexivity] end;
          lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar debug._t'7 _) _ |- _ => inv Ht; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]; rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => inv E end end;
          lazymatch goal with Hsa : sem_switch_arg _ _ = Some _ |- _ => unfold sem_switch_arg, classify_switch, tschar in Hsa; cbn iota in Hsa; inv Hsa end;
          lazymatch goal with Hsl : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ => replace (seq_of_labeled_statement _) with (Ssequence Sbreak Sskip) in Hsl by (vm_compute; reflexivity); inv Hsl; [lazymatch goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb end | lazymatch goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb; rewrite !E0_left; auto end] end end).
  assert (H2_noop : forall le0 t0 le1 m1 out1, exec_stmt function_entry2 (globalenv lp) empty_env le0 m (Ssequence (Sset debug._t'5 (Evar debug._gObjectCounter tuint)) (Scall None (Evar debug._print_debug_top_down_mapinfo (Tfunction (tptr tuchar :: tint :: nil) tvoid cc_default)) (Evar debug.___stringlit_36 (tarray tuchar 8) :: Etempvar debug._t'5 tuint :: nil))) t0 le1 m1 out1 -> t0 = E0 /\ m1 = m /\ out1 = Out_normal)
    by (intros le0 t0 le1 m1 out1 Hx; inv Hx; [| lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
        lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _, Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hs; inv Hc end;
        lazymatch goal with He : eval_expr _ _ _ _ (Evar debug._print_debug_top_down_mapinfo _) _ |- _ => pose proof (uo_eval_gfun _ _ _ _ _ _ _ Smi (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ eq_refl))) He) as -> end;
        lazymatch goal with Hf : Genv.find_funct _ _ = Some _ |- _ => rewrite Fmi in Hf; inv Hf end;
        lazymatch goal with Hc : eval_funcall _ _ _ (Internal debug.f_print_debug_top_down_mapinfo) _ _ _ _ |- _ => destruct (uo_pd_mapinfo_noop _ _ _ _ _ _ _ _ Sdf Ldf Hz Hc) as [-> ->] end; rewrite E0_left; auto).
  assert (Hbu_blk : forall idA idB idG idS le0 t0 le1 m1 out1, exec_stmt function_entry2 (globalenv lp) empty_env le0 m (Ssequence (Sset idA (Evar idG tint)) (Sifthenelse (Ebinop One (Etempvar idA tint) (Econst_int (Int.repr 0) tint) tint) (Ssequence (Sset idB (Evar idG tint)) (Scall None (Evar debug._print_debug_bottom_up (Tfunction (tptr tuchar :: tint :: nil) tvoid cc_default)) (Evar idS (tarray tuchar 10) :: Etempvar idB tint :: nil))) Sskip)) t0 le1 m1 out1 -> t0 = E0 /\ m1 = m /\ out1 = Out_normal)
    by (intros idA idB idG idS le0 t0 le1 m1 out1 Hx; inv Hx; [| lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
        lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _, Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hs; inv Hi end;
        lazymatch goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ => destruct bb; [| inv Hbr; rewrite E0_left; auto] end;
        lazymatch goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Scall _ _ _)) _ _ _ _ |- _ =>
          inv Hbr; [| lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
          lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _, Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hs; inv Hc end;
          lazymatch goal with He : eval_expr _ _ _ _ (Evar debug._print_debug_bottom_up _) _ |- _ => pose proof (uo_eval_gfun _ _ _ _ _ _ _ Sbu (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ eq_refl))) He) as -> end;
          lazymatch goal with Hf : Genv.find_funct _ _ = Some _ |- _ => rewrite Fbu in Hf; inv Hf end;
          lazymatch goal with Hc : eval_funcall _ _ _ (Internal debug.f_print_debug_bottom_up) _ _ _ _ |- _ => destruct (uo_pd_botup_noop _ _ _ _ _ _ _ _ Sdf Ldf Hz Hc) as [-> ->] end; rewrite !E0_left; auto end).
  inv Hfc; lazymatch goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end; cbn [debug.f_try_print_debug_mario_object_info fn_vars fn_params fn_temps fn_body fn_return] in *;
  lazymatch goal with H : alloc_variables _ _ _ nil _ _ |- _ => inv H end; lazymatch goal with H : Mem.free_list _ _ = Some _ |- _ => unfold blocks_of_env, empty_env in H; cbn in H; inv H end.
  lazymatch goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset debug._t'6 _) _) _) _ _ _ _ |- _ => inv H; [| lazymatch goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset debug._t'6 _) _) _ _ _ _ |- _ => destruct (H1_norm _ _ _ _ _ Hx) as (_ & _ & ->); contradiction end]; lazymatch goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset debug._t'6 _) _) _ _ _ _ |- _ => destruct (H1_norm _ _ _ _ _ Hx) as (-> & -> & _); clear Hx end end;
  lazymatch goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset debug._t'5 _) _) _) _ _ _ _ |- _ => inv H; [| lazymatch goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset debug._t'5 _) _) _ _ _ _ |- _ => destruct (H2_noop _ _ _ _ _ Hx) as (_ & _ & ->); contradiction end]; lazymatch goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset debug._t'5 _) _) _ _ _ _ |- _ => destruct (H2_noop _ _ _ _ _ Hx) as (-> & -> & _); clear Hx end end;
  lazymatch goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset debug._t'3 _) _) _) _ _ _ _ |- _ => inv H; [| lazymatch goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset debug._t'3 _) _) _ _ _ _ |- _ => destruct (Hbu_blk _ _ _ _ _ _ _ _ _ Hx) as (_ & _ & ->); contradiction end]; lazymatch goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset debug._t'3 _) _) _ _ _ _ |- _ => destruct (Hbu_blk _ _ _ _ _ _ _ _ _ Hx) as (-> & -> & _); clear Hx end; lazymatch goal with Hy : exec_stmt _ _ _ _ _ (Ssequence (Sset debug._t'1 _) _) _ _ _ _ |- _ => destruct (Hbu_blk _ _ _ _ _ _ _ _ _ Hy) as (-> & -> & _); clear Hy end end;
  rewrite !E0_left; auto.
Qed.

(* 4. Concrete Runtime Invariant & `PO70UpdateObjectsRuntimeSeam` Builder *)

Definition UO70RuntimeInv (g : POGlobalBlocks) (b_dpage b_dflags b_plat b_ord : block) (m : mem) : Prop :=
  Mem.load Mint8signed m b_dpage 0 = Some (Vint Int.zero) /\ (exists df, Mem.load Mint32 m b_dflags 0 = Some (Vint df) /\ Int.and df (Int.repr 1) = Int.zero) /\
  Mem.load Mptr m (po_mobj g) 0 = Mem.load Mptr m (po_bm g) 136 /\
  (exists v_plat, Mem.load Mptr m b_plat 0 = Some v_plat /\ (v_plat = Vnullptr \/ exists o_p, v_plat = Vptr (po_pool g) o_p /\ Ptrofs.unsigned o_p mod 608 = 0)) /\
  (forall k z, nth_error [11; 9; 10; 0; 5; 4; 2; 6; 8; 12; -1] k = Some z -> Mem.load Mint8signed m b_ord (Z.of_nat k) = Some (Vint (Int.repr z))) /\
  (forall crs area, Mem.load Mint16signed m (po_crs g) 0 = Some (Vint crs) -> Mem.load Mint16signed m (po_area g) 0 = Some (Vint area) -> Int.signed crs <> 3 \/ Int.signed area = 1 \/ Int.signed area = 2).

Record UO70MinimalDynamicLeafSeam (lp : Clight.program) (g : POGlobalBlocks) (b_dpage b_dflags b_plat : block) : Prop := {
  ls_doc_udo_ump_istat : forall m1 m2 t v, POGlobalHygiene g m1 ->
    (eval_funcall function_entry2 (globalenv lp) m1 (Internal object_collision.f_detect_object_collisions) nil t m2 v \/
     eval_funcall function_entry2 (globalenv lp) m1 (Internal object_list_processor.f_unload_deactivated_objects) nil t m2 v \/
     eval_funcall function_entry2 (globalenv lp) m1 (Internal platform_displacement.f_update_mario_platform) nil t m2 v) ->
    forall bo oo ist, Mem.load Mptr m1 (po_bm g) 136 = Some (Vptr bo oo) -> Mem.load Mint32 m1 bo (Ptrofs.unsigned oo + 308) = Some (Vint ist) -> Mem.load Mint32 m2 bo (Ptrofs.unsigned oo + 308) = Some (Vint ist);
  ls_dbg_flags_hold : forall m1, POGlobalHygiene g m1 -> POGlobalBoundsInv g m1 ->
    Mem.load Mint8signed m1 b_dpage 0 = Some (Vint Int.zero) /\ exists df, Mem.load Mint32 m1 b_dflags 0 = Some (Vint df) /\ Int.and df (Int.repr 1) = Int.zero;
  ls_ampd_nonnull_step : forall m1 m2 t v, POGlobalHygiene g m1 -> POGlobalBoundsInv g m1 -> POA1ActiveInv g m1 ->
    (exists o_p, Mem.load Mptr m1 b_plat 0 = Some (Vptr (po_pool g) o_p)) ->
    eval_funcall function_entry2 (globalenv lp) m1 (Internal platform_displacement.f_apply_mario_platform_displacement) nil t m2 v -> POGlobalHygiene g m2 /\ POGlobalBoundsInv g m2 /\ POA1ActiveInv g m2;
  ls_plat_ptr_wf : forall m1, POGlobalHygiene g m1 -> POGlobalBoundsInv g m1 -> exists v_p, Mem.load Mptr m1 b_plat 0 = Some v_p /\ (v_p = Vnullptr \/ exists o_p, v_p = Vptr (po_pool g) o_p);
  ls_uto_unto_step : forall m1 m2 t v, POGlobalHygiene g m1 -> POGlobalBoundsInv g m1 -> POA1ActiveInv g m1 ->
    (eval_funcall function_entry2 (globalenv lp) m1 (Internal object_list_processor.f_update_terrain_objects) nil t m2 v \/
     eval_funcall function_entry2 (globalenv lp) m1 (Internal object_list_processor.f_update_non_terrain_objects) nil t m2 v) -> POGlobalHygiene g m2 /\ POGlobalBoundsInv g m2 /\ POA1ActiveInv g m2
}.

Theorem op_full70_build_po_runtime_seam :
  forall lp g b_ts b_r1 b_r2 b_ol b_prev b_dpage b_dflags b_plat,
    jrb_linked_full_70 lp -> POGlobalBlocksMatch (globalenv lp) g -> spec_extcall_abi_ok (globalenv lp) (po_save g) (po_bm g) (po_pool g) ->
    Genv.find_symbol (globalenv lp) object_list_processor._gTimeStopState = Some b_ts ->
    Genv.find_symbol (globalenv lp) object_list_processor._gNumRoomedObjectsInMarioRoom = Some b_r1 ->
    Genv.find_symbol (globalenv lp) object_list_processor._gNumRoomedObjectsNotInMarioRoom = Some b_r2 ->
    Genv.find_symbol (globalenv lp) object_list_processor._gObjectLists = Some b_ol ->
    Genv.find_symbol (globalenv lp) object_list_processor._gPrevFrameObjectCount = Some b_prev ->
    Genv.find_symbol (globalenv lp) debug._sDebugPage = Some b_dpage ->
    Genv.find_symbol (globalenv lp) debug._gDebugInfoFlags = Some b_dflags ->
    Genv.find_symbol (globalenv lp) platform_displacement._gMarioPlatform = Some b_plat ->
    (forall m1, POGlobalHygiene g m1 -> Mem.valid_block m1 (po_pool g) /\ mem_no_blk_ptr (po_pool g) m1 /\
       (forall bo oo, Mem.load Mptr m1 (po_bm g) 136 = Some (Vptr bo oo) -> bo = po_pool g) /\
       (exists ts, Mem.load Mint32 m1 b_ts 0 = Some (Vint ts)) /\ (exists vm, Mem.load Mptr m1 (po_mobj g) 0 = Some vm)) ->
    UO70MinimalDynamicLeafSeam lp g b_dpage b_dflags b_plat -> PO70UpdateObjectsRuntimeSeam lp g b_ts b_r1 b_r2 b_ol b_prev.
Proof.
  intros lp g b_ts b_r1 b_r2 b_ol b_prev b_dpage b_dflags b_plat H70 Hmatch Habi Sts Sr1 Sr2 Sol Sprev Sdp Sdf Splat Hpool Hleaf.
  destruct (op_full70_rs_blocks_and_camcoll_disj lp g b_ts b_r1 b_r2 b_ol b_prev Hmatch Sts Sr1 Sr2 Sol Sprev) as [Hdisj Hcamd];
  destruct Hmatch as (_ & _ & _ & Smobj & Spool & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Scam & _); constructor; [exact Hdisj | exact Hcamd | |].
  - intros m1 m2 Hhy (t0 & v0 & Hcall); assert (Hcam7 : In surface_collision._gCheckingSurfaceCollisionsForCamera po_protected_7) by (unfold po_protected_7; cbn [In]; repeat first [left; reflexivity | right]); destruct (Hhy (po_camcoll g) ltac:(cbn; tauto)) as [Hv_c Hn_c]; destruct (Hpool m1 Hhy) as (Hv_p & Hn_p & Hbm_p & _); destruct Hcall as [Hc | [Hc | [Hc | [Hc | Hc]]]].
    + destruct (op_full70_rdo_cds_preserve_pool lp (po_pool g) m1 t0 m2 v0 H70 Spool Hv_p Hn_p (or_introl Hc)) as (_ & _ & Hup); destruct (op_full70_rdo_cds_udo_ump_preserve_blocks lp surface_collision._gCheckingSurfaceCollisionsForCamera (po_camcoll g) m1 t0 m2 v0 H70 Scam Hv_c Hn_c (or_introl (conj Hcam7 Hc))) as (_ & Hnc2 & Huc2); split; [intros bo oo ist Lm List; pose proof (Hbm_p bo oo Lm) as ->; exact (Mem.load_unchanged_on _ _ _ _ _ _ _ Hup (fun _ _ => eq_refl) List) | exact (conj Huc2 Hnc2)].
    + destruct (op_full70_rdo_cds_preserve_pool lp (po_pool g) m1 t0 m2 v0 H70 Spool Hv_p Hn_p (or_intror Hc)) as (_ & _ & Hup); destruct (op_full70_rdo_cds_udo_ump_preserve_blocks lp surface_collision._gCheckingSurfaceCollisionsForCamera (po_camcoll g) m1 t0 m2 v0 H70 Scam Hv_c Hn_c (or_intror (or_introl (conj Hcam7 Hc)))) as (_ & Hnc2 & Huc2); split; [intros bo oo ist Lm List; pose proof (Hbm_p bo oo Lm) as ->; exact (Mem.load_unchanged_on _ _ _ _ _ _ _ Hup (fun _ _ => eq_refl) List) | exact (conj Huc2 Hnc2)].
    + destruct (op_full70_doc_preserves_blocks lp (po_save g) (po_bm g) (po_pool g) surface_collision._gCheckingSurfaceCollisionsForCamera (po_camcoll g) m1 t0 m2 v0 H70 Habi Scam Hcam7 Hv_c Hn_c Hc) as (_ & Hnc2 & Huc2); exact (conj (ls_doc_udo_ump_istat _ _ _ _ _ Hleaf m1 m2 t0 v0 Hhy (or_introl Hc)) (conj Huc2 Hnc2)).
    + destruct (op_full70_rdo_cds_udo_ump_preserve_blocks lp surface_collision._gCheckingSurfaceCollisionsForCamera (po_camcoll g) m1 t0 m2 v0 H70 Scam Hv_c Hn_c (or_intror (or_intror (or_introl (conj Hcam7 Hc))))) as (_ & Hnc2 & Huc2); exact (conj (ls_doc_udo_ump_istat _ _ _ _ _ Hleaf m1 m2 t0 v0 Hhy (or_intror (or_introl Hc))) (conj Huc2 Hnc2)).
    + destruct (op_full70_ump_preserves_camcoll lp (po_camcoll g) m1 t0 m2 v0 H70 Scam Hv_c Hn_c Hc) as (_ & Hnc2 & Huc2); exact (conj (ls_doc_udo_ump_istat _ _ _ _ _ Hleaf m1 m2 t0 v0 Hhy (or_intror (or_intror Hc))) (conj Huc2 Hnc2)).
  - intros m1 m2 t0 v0 Hhy Hb Ha [Hc | [Hc | [Hc | Hc]]]; [exact (ls_uto_unto_step _ _ _ _ _ Hleaf m1 m2 t0 v0 Hhy Hb Ha (or_introl Hc)) | | exact (ls_uto_unto_step _ _ _ _ _ Hleaf m1 m2 t0 v0 Hhy Hb Ha (or_intror Hc)) |].
    + destruct (ls_plat_ptr_wf _ _ _ _ _ Hleaf m1 Hhy Hb) as (vp & Lvp & [-> | (op & ->)]); [destruct (Hpool m1 Hhy) as (_ & _ & _ & [ts Lts] & [vm Lvm]); destruct (op_full70_ampd_null_noop lp b_plat b_ts (po_mobj g) m1 Vnullptr ts vm t0 m2 v0 Splat Sts Smobj Lvp Lts Lvm (or_introl eq_refl) Hc) as [-> _]; exact (conj Hhy (conj Hb Ha)) | exact (ls_ampd_nonnull_step _ _ _ _ _ Hleaf m1 m2 t0 v0 Hhy Hb Ha (ex_intro _ op Lvp) Hc)].
    + destruct (ls_dbg_flags_hold _ _ _ _ _ Hleaf m1 Hhy Hb) as (Ldp & df & Ldf & Hz); destruct (op_full70_try_print_debug_noop lp b_dpage b_dflags df m1 t0 m2 v0 H70 Sdp Sdf Ldp Ldf Hz Hc) as [-> _]; exact (conj Hhy (conj Hb Ha)).
Qed.

(* ======================================================================= *)
(* OpTopSave40Eep70.v -- 70-TU `jrb_linked_full_70` Proofs for             *)
(* `read_eeprom_data` (reusing `OpEepromRetryLoops`), `stub_save_file_1`,  *)
(* 3 warp-checkpoint fns, `restore/wipe_main_menu_data`, and               *)
(* `restore_save_file_data`. ZERO `Admitted`, ZERO custom axioms.          *)
(* ======================================================================= *)
From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require save_file.
From SM64.Proofs.Linked Require Import
  JRBLinkFull JRBTopSpec OpSaveChainAndFraming OpSaveHwAbi OpEepromHardwareTrace OpEepromRetryLoops
  OpJRBGlueDischarge OpOutsideSaveCore OpSaveFileRestA OpSaveFileComplete40
  OpSaveFileMenu70 OpSaveFileMenu70B OpSaveFileMenu70D
  OpTopSave40NoBlk70 OpTopSave40Pure70.
From SM64.Proofs.Linked Require Export OpTopSave40Read70.
Local Open Scope Z_scope.
Local Ltac e70_find := repeat lazymatch goal with |- In (?i, _) ((?i, _) :: _) => left; reflexivity | |- In _ (_ :: _) => right end.

Local Lemma e70_warp_unch :
  forall (ge : genv) b_save b_wc fn vargs m t m' vres,
    Genv.find_symbol ge save_file._gWarpCheckpoint = Some b_wc ->
    b_wc <> b_save ->
    Forall (val_no_blk b_save) vargs ->
    (fn = save_file.f_disable_warp_checkpoint \/
     fn = save_file.f_check_if_should_set_warp_checkpoint \/
     fn = save_file.f_check_warp_checkpoint) ->
    eval_funcall function_entry2 ge m (Internal fn) vargs t m' vres ->
    Mem.unchanged_on (fun b _ => b = b_save /\ Mem.valid_block m b) m m'.
Proof.
  intros ge b_save b_wc fn vargs m t m' vres Hwc Hne_wc Hfa Hwarp Hfc.
  assert (Hbody : exists le0 le' out,
    (forall w, le0 ! save_file._warpNode = Some w -> val_no_blk b_save w) /\
    exec_stmt function_entry2 ge empty_env le0 m (fn_body fn) t le' m' out).
  { destruct Hwarp as [-> | [-> | ->]];
      (inversion Hfc; subst;
       lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inversion Hfe; subst end;
       lazymatch goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => inversion Hal; subst end;
       lazymatch goal with Hf : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ => cbn [blocks_of_env Mem.free_list] in Hf; injection Hf as <- end;
       lazymatch goal with Hbp : bind_parameter_temps _ _ _ = Some _ |- _ =>
         destruct vargs as [| v0 [|]];
         cbn [fn_params save_file.f_disable_warp_checkpoint save_file.f_check_if_should_set_warp_checkpoint save_file.f_check_warp_checkpoint bind_parameter_temps] in Hbp;
         try discriminate; injection Hbp as <-; eexists _, _, _; split; [| eassumption] end).
    - intros w Ew; cbn [fn_temps save_file.f_disable_warp_checkpoint create_undef_temps] in Ew; rewrite PTree.gempty in Ew; discriminate Ew.
    - inversion Hfa; subst; intros w Ew; rewrite PTree.gss in Ew; injection Ew as <-; assumption.
    - inversion Hfa; subst; intros w Ew; rewrite PTree.gss in Ew; injection Ew as <-; assumption. }
  destruct Hbody as (le0 & le' & out & Hwn0 & Hex).
  set (Pinv := fun (le : temp_env) (mx : mem) =>
    Mem.unchanged_on (fun bx _ => bx = b_save /\ Mem.valid_block m bx) m mx /\
    (forall w, le ! save_file._warpNode = Some w -> val_no_blk b_save w)).
  set (Plhs := fun (lhs : expr) (_ : expr) =>
    (exists fld ty, lhs = Efield (Evar save_file._gWarpCheckpoint (Tstruct save_file._WarpCheckpoint noattr)) fld ty) \/
    (exists fld ty, lhs = Efield (Ederef (Etempvar save_file._warpNode (tptr (Tstruct save_file._WarpNode noattr))) (Tstruct save_file._WarpNode noattr)) fld ty)).
  assert (Hok : stmt_ok (fun id _ => id <> save_file._warpNode) Plhs (fun _ _ _ => False) (fn_body fn)).
  { destruct Hwarp as [-> | [-> | ->]];
      cbn [fn_body save_file.f_disable_warp_checkpoint save_file.f_check_if_should_set_warp_checkpoint save_file.f_check_warp_checkpoint stmt_ok];
      repeat split; try (intro E; discriminate E); try exact I;
      try (left; eexists _, _; reflexivity); try (right; eexists _, _; reflexivity). }
  assert (Hres : Pinv le' m').
  { eapply (exec_stmt_inv ge empty_env Pinv (fun id _ => id <> save_file._warpNode) Plhs (fun _ _ _ => False));
      [| | intros; contradiction | exact Hex | exact Hok | exact (conj (Mem.unchanged_on_refl _ _) Hwn0)].
    - intros le mx id rhs v [Hu Hw] Hne _; split; [exact Hu | intros w Ew; rewrite PTree.gso in Ew by (exact (not_eq_sym Hne)); exact (Hw w Ew)].
    - intros le mx lhs rhs b o bf v v' my [Hu Hw] Hlhs Hl _ _ Ha.
      assert (Hb_ne : b <> b_save).
      { destruct Hlhs as [(fld & ty & ->) | (fld & ty & ->)].
        - inversion Hl; subst; [| lazymatch goal with Et : typeof _ = Tunion _ _ |- _ => cbn [typeof] in Et; discriminate Et end].
          lazymatch goal with He : eval_expr _ _ _ _ (Evar save_file._gWarpCheckpoint _) _ |- _ =>
            inversion He; subst; lazymatch goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
              inversion Hl0; subst; [lazymatch goal with Eg : empty_env ! _ = Some _ |- _ => unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate Eg end |] end end.
          lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inversion Hd; subst; lazymatch goal with Em : access_mode _ = _ |- _ => cbn [access_mode] in Em; try discriminate Em end end.
          lazymatch goal with Hs0 : Genv.find_symbol _ save_file._gWarpCheckpoint = Some _ |- _ => rewrite Hwc in Hs0; injection Hs0 as <-; exact Hne_wc end.
        - inversion Hl; subst; [| lazymatch goal with Et : typeof _ = Tunion _ _ |- _ => cbn [typeof] in Et; discriminate Et end].
          lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inversion He; subst; lazymatch goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl0; subst end end.
          lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inversion Hd; subst; lazymatch goal with Em : access_mode _ = _ |- _ => cbn [access_mode] in Em; try discriminate Em end end.
          lazymatch goal with Ht0 : eval_expr _ _ _ _ (Etempvar save_file._warpNode _) _ |- _ =>
            inversion Ht0; subst; [exact (Hw _ ltac:(eassumption)) | lazymatch goal with Hl1 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl1 end] end. }
      split; [| exact Hw]; eapply Mem.unchanged_on_trans; [exact Hu |].
      destruct Hlhs; destruct Ha;
        first [ eapply Mem.store_unchanged_on; [eassumption | intros i _ [-> _]; exact (Hb_ne eq_refl)]
              | eapply Mem.storebytes_unchanged_on; [eassumption | intros i _ [-> _]; exact (Hb_ne eq_refl)]
              | lazymatch goal with Hs : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inversion Hs; subst end;
                eapply Mem.store_unchanged_on; [eassumption | intros i _ [-> _]; exact (Hb_ne eq_refl)] ]. }
  exact (proj1 Hres).
Qed.

(* 2. `stub_save_file_1` & 3 Warp-Checkpoint Fns (Zero Writes to `b_save`, `t = E0`) *)
Theorem op_full70_stub_and_warp3_unchanged :
  forall lp fid fn b_save vargs m t m' vres,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Forall (val_no_blk b_save) vargs ->
    (fid = save_file._stub_save_file_1 /\ fn = save_file.f_stub_save_file_1 \/
     fid = save_file._disable_warp_checkpoint /\ fn = save_file.f_disable_warp_checkpoint \/
     fid = save_file._check_if_should_set_warp_checkpoint /\ fn = save_file.f_check_if_should_set_warp_checkpoint \/
     fid = save_file._check_warp_checkpoint /\ fn = save_file.f_check_warp_checkpoint) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal fn) vargs t m' vres ->
    t = E0 /\ Mem.unchanged_on (fun b _ => b = b_save /\ Mem.valid_block m b) m m'.
Proof.
  intros lp fid fn b_save vargs m t m' vres H70 Hsv Hfa Hcase Hfc.
  assert (Ht : t = E0).
  { eapply (op_full70_pure28_trace_E0 lp fid fn); [exact H70 | | exact Hfc].
    destruct Hcase as [[-> ->] | [[-> ->] | [[-> ->] | [-> ->]]]]; unfold s70_pure28_fns; e70_find. }
  split; [exact Ht |].
  destruct Hcase as [[-> ->] | Hwarp];
    [eapply Mem.unchanged_on_implies; [exact (op_stub_save_file_1_unchanged _ _ _ _ _ _ Hfc) | intros b o [_ Hvb] _; exact Hvb] |].
  assert (Hwc : exists b_wc, Genv.find_symbol (globalenv lp) save_file._gWarpCheckpoint = Some b_wc).
  { destruct (jrb_full70_LO_save_file lp H70) as [Hlo _].
    assert (Hdm : (prog_defmap save_file.prog) ! save_file._gWarpCheckpoint = Some (Gvar save_file.v_gWarpCheckpoint))
      by (vm_compute; reflexivity).
    destruct (prog_defmap_linkorder _ _ _ _ Hlo Hdm) as (gd' & Hgd' & _).
    destruct (proj1 (Genv.find_def_symbol (program_of_program lp) save_file._gWarpCheckpoint gd') Hgd') as (b & Hs & _); exists b; exact Hs. }
  destruct Hwc as [b_wc Hwc]; assert (Hne_wc : b_wc <> b_save) by (intros ->; assert (E : save_file._gWarpCheckpoint = save_file._gSaveBuffer) by (eapply Genv.genv_vars_inj; [exact Hwc | exact Hsv]); discriminate E).
  assert (Hfw : fn = save_file.f_disable_warp_checkpoint \/ fn = save_file.f_check_if_should_set_warp_checkpoint \/ fn = save_file.f_check_warp_checkpoint)
    by (destruct Hwarp as [[_ ->] | [[_ ->] | [_ ->]]]; auto).
  exact (e70_warp_unch (globalenv lp) b_save b_wc fn vargs m t m' vres Hwc Hne_wc Hfa Hfw Hfc).
Qed.

(* 3. `restore_main_menu_data`, `wipe_main_menu_data`, `restore_save_file_data` *)
Theorem op_full70_restore_main_menu_data :
  forall lp b_save b_sfm b_mmm bm b_pool m0 m m' src t vres eep eep',
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    b_sfm <> b_save -> b_mmm <> b_save ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    (src = 0 \/ src = 1) -> spec_eeprom_trace eep t eep' ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_restore_main_menu_data) [Vint (Int.repr src)] t m' vres ->
    sf70_inv b_save b_sfm b_mmm m0 m eep -> sf70_inv b_save b_sfm b_mmm m0 m' eep'.
Proof.
  intros lp b_save b_sfm b_mmm bm b_pool m0 m m' src t vres eep eep' H70 Habi Hsfm Hmmm Hs_sb Hsrc Htr Hfc Hinv.
  pose proof (proj1 (jrb_full70_has_save_cenvs lp H70)) as Hce.
  pose proof Hce as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hmm_sz & _).
  pose proof (jrb_full70_resolves_save_fn lp save_file._add_save_block_signature save_file.f_add_save_block_signature H70 ltac:(vm_compute; reflexivity)) as Hr_sig.
  pose proof (jrb_full70_resolves_save_fn lp save_file._write_eeprom_data save_file.f_write_eeprom_data H70 ltac:(vm_compute; reflexivity)) as Hr_wr.
  destruct (jrb_full70_resolves_save_ext3 lp H70) as (_ & (b_bc & Hs_bc & Hf_bc) & _).
  destruct (eval_funcall_no_vars_body _ _ save_file.f_restore_main_menu_data _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn in Hbp; inv Hbp.
  clear Hfc; cbn [fn_body save_file.f_restore_main_menu_data] in Hex; set (dst := 1 - src).
  assert (Hdst : dst = 0 \/ dst = 1) by lia.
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
  assert (Hsrc_e : forall mX v, eval_expr (globalenv lp) empty_env (PTree.set save_file._destSlot (Vint (Int.repr dst)) (PTree.set save_file._srcSlot (Vint (Int.repr src)) (PTree.set save_file._destSlot Vundef (PTree.empty val)))) mX (Etempvar save_file._srcSlot tint) v -> v = Vint (Int.repr src))
    by (clear; intros mX v Hv; inv Hv; [lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gso, PTree.gss in E by discriminate; inv E; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end]).
  assert (Hdst_e : forall mX v, eval_expr (globalenv lp) empty_env (PTree.set save_file._destSlot (Vint (Int.repr dst)) (PTree.set save_file._srcSlot (Vint (Int.repr src)) (PTree.set save_file._destSlot Vundef (PTree.empty val)))) mX (Etempvar save_file._destSlot tint) v -> v = Vint (Int.repr dst))
    by (clear; intros mX v Hv; inv Hv; [lazymatch goal with E : _ ! _ = Some _ |- _ => rewrite PTree.gss in E; inv E; reflexivity end | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end]).
  inv Harg1; lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => eapply (osr_eval_menu_ptr _ _ _ _ _ src) in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca end | exact Hce | exact Hs_sb | reflexivity | exact (Hsrc_e _) | exact Hsrc] end;
    lazymatch goal with Hca : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast (Vptrofs _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_sizeof _ _ 32 _ _ _ Hmm_sz ltac:(lia) (or_introl eq_refl) Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast (Vint _) _ tushort _ = Some _ |- _ => cbn [typeof sem_cast classify_cast] in Hca; inv Hca end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  destruct (op_full70_add_save_block_signature _ _ _ _ _ _ _ (448 + 32 * src) 32 _ _ _ _ H70 Hsfm Hmmm ltac:(lia) ltac:(lia) ltac:(lia) (fun f0 c0 Hf0 Hc0 => ltac:(lia)) Hfc1 Hinv) as [-> Hi1].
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
  inv Hfc2; lazymatch goal with He : external_call _ _ _ _ _ _ _ |- _ => destruct (sf70_bcopy_step _ _ _ _ _ _ _ _ _ _ _ _ (448 + 32 * src) (448 + 32 * dst) 32 Habi ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (fun f0 c0 Hf0 Hc0 Hin => ltac:(lia)) He Hi1) as [-> Hi2] end.
  cbn [set_opttemp] in Harg3; inv Harg3;
    lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Etempvar save_file._destSlot _) _) _ |- _ => eapply (osr_eval_menu_ptr _ _ _ _ _ dst) in He; [lazymatch goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rewrite He in Hca end | exact Hce | exact Hs_sb | reflexivity | exact (Hdst_e _) | exact Hdst] end;
    lazymatch goal with Hca : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_ptr_void _ _ _ _ _ Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end;
    lazymatch goal with He : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with Hca : sem_cast (Vptrofs _) _ _ _ = Some _ |- _ => cbn [typeof] in Hca; pose proof (osr_cast_sizeof _ _ 32 _ _ _ Hmm_sz ltac:(lia) (or_introl eq_refl) Hca) as Ev; subst end;
    lazymatch goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  rewrite ?E0_left, ?E0_right in Htr.
  eapply op_full70_write_eeprom_data in Hfc3 as [_ Hi3];
    [exact Hi3 | exact H70 | exact Habi | exact Hs_sb | lia | (destruct Hdst as [Ed | Ed]; rewrite Ed; reflexivity) | lia | lia | exact Htr | exact Hi2].
Qed.

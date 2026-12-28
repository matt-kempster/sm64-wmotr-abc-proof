(* ======================================================================= *)
(* OpTopSave40All70.v -- 70-TU `jrb_linked_full_70` Master Assembly for    *)
(* ALL 40/40 Functions in `save_file_all40_fns` (Task A).                  *)
(* Combines:                                                               *)
(*   - 12 getters: `OpTopSave40Pure70.op_full70_12_getters_readonly`       *)
(*   - 9 menu/save/erase/copy: `OpSaveFileMenu70{,B,C,D}` +                *)
(*                             `OpSaveFile40OnFull70`                      *)
(*   - 5 flags/cap: `OpTopSave40FlagsCap70`                                *)
(*   - 3 star/cannon: `OpTopSave40Stars{A,B}70`                            *)
(*   - 1 `set_sound_mode`: `OpTopSave40NoBlk70`                            *)
(*   - 10 stub/warp/read/restore/wipe/reload/load_all: `OpTopSave40Eep70*` *)
(*   - `b_save` isolation: `OpTopSave40NoBlk70B` (40/40 universal)         *)
(*   - `b_ew` isolation: `OpTopSaveCollapse70B` (universal)                *)
(* Uses ONLY frozen `JRBTopSpec.spec_extcall_abi_ok`!                      *)
(* ZERO `Admitted`, ZERO custom axioms, <= 340 lines.                      *)
(* ======================================================================= *)
From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require save_file.
From SM64.Proofs.Linked Require Import
  JRBLinkFull JRBTopSpec OpSaveChainAndFraming OpOutsideSaveCore OpEepromHardwareTrace
  OpSaveFileRestA OpSaveFileComplete40
  OpSaveFileMenu70 OpSaveFileMenu70B OpSaveFileMenu70C OpSaveFileMenu70D
  OpSaveFile40OnFull70 OpTopSaveCollapse70 OpTopSaveCollapse70B
  OpTopSave40NoBlk70 OpTopSave40NoBlk70B OpTopSave40Pure70
  OpTopSave40FlagsCap70 OpTopSave40StarsA70 OpTopSave40StarsB70
  OpTopSave40Eep70 OpTopSave40Eep70B OpTopSave40Eep70C OpTopSave40Load70.
Local Open Scope Z_scope.

(** Exact 8-byte EEPROM alignment guard for direct `read_eeprom_data` /
    `write_eeprom_data` calls (automatically satisfied by ALL 38/40 other
    `save_file` functions including `save_file_load_all`, `save_file_reload`,
    `save_file_do_save`, `save_file_erase`, `save_file_copy`,
    `save_main_menu_data`, `wipe_main_menu_data`, `restore_*`).
    Note: `OpSaveFileComplete40.save_file_non_star3_call_ok` falls through
    to `True` for `read_eeprom_data` and `write_eeprom_data`, which is
    genuinely unsafe in SM64 C if called with unaligned `buffer` offsets. *)
Definition save_file_eeprom_aligned_ok (b_save : block) (fid : ident) (vargs : list val) : Prop :=
  if Pos.eqb fid save_file._read_eeprom_data then
    exists ofs sz_v, vargs = [Vptr b_save (Ptrofs.repr ofs); sz_v] /\ 0 <= ofs < 512 /\ ofs mod 8 = 0
  else if Pos.eqb fid save_file._write_eeprom_data then
    exists ofs len, vargs = [Vptr b_save (Ptrofs.repr ofs); Vint (Int.repr len)] /\
                    0 <= ofs /\ ofs mod 8 = 0 /\ 0 <= len /\ ofs + len <= 512
  else True.

Local Lemma sa70_params_of_forall : forall b0 (ps : list (ident * type)) vs,
  length ps = length vs -> Forall (val_no_blk b0) vs ->
  Forall2 (fun p v => is_int_type (snd p) = true -> val_no_blk b0 v) ps vs.
Proof.
  intros b0 ps; induction ps as [| p r IH]; intros [| v vr] Hl Hf; cbn in Hl; try discriminate; [constructor |].
  inv Hf; constructor; [intros _; assumption | exact (IH vr (eq_add_S _ _ Hl) ltac:(assumption))].
Qed.

Local Lemma sa70_vargs_len : forall ge m f vargs t m' vres,
  eval_funcall function_entry2 ge m (Internal f) vargs t m' vres -> length (fn_params f) = length vargs.
Proof.
  intros ge m f vargs t m' vres Hfc; inv Hfc; lazymatch goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  lazymatch goal with Hbp : bind_parameter_temps _ _ _ = Some _ |- _ =>
    clear -Hbp; revert Hbp; generalize (fn_params f) (create_undef_temps (fn_temps f));
    induction vargs as [| v vr IH]; intros [| [id ty] pr] le Hbp; cbn in Hbp; try discriminate; [reflexivity |];
    cbn; f_equal; exact (IH pr _ Hbp) end.
Qed.

Local Lemma sa70_all4_of_unch : forall b_save m m',
  Mem.unchanged_on (fun b _ => b = b_save) m m' ->
  spec_all4_jrb_star3_bit0 b_save m -> spec_all4_jrb_star3_bit0 b_save m'.
Proof.
  intros b_save m m' Hu H0 fi cp Hfi Hcp; destruct (H0 fi cp Hfi Hcp) as (sb & Hld & Hz).
  exists sb; split; [eapply Mem.load_unchanged_on; [exact Hu | intros; reflexivity | exact Hld] | exact Hz].
Qed.

Local Lemma sa70_distinct : forall lp id1 id2 b1 b2,
  id1 <> id2 -> Genv.find_symbol (globalenv lp) id1 = Some b1 -> Genv.find_symbol (globalenv lp) id2 = Some b2 -> b1 <> b2.
Proof. intros lp id1 id2 b1 b2 Hne H1 H2 ->; exact (Hne (ltac:(eapply Genv.genv_vars_inj; [exact H1 | exact H2]))). Qed.

Local Lemma sa70_int_repr_signed_range : forall (v : int) lo hi,
  lo <= Int.signed v < hi -> exists z, v = Int.repr z /\ lo <= z < hi.
Proof. intros v lo hi Hr; exists (Int.signed v); split; [symmetry; apply Int.repr_signed | exact Hr]. Qed.

Local Lemma sa70_vargs0 : forall ge m f vargs t m' vres,
  eval_funcall function_entry2 ge m (Internal f) vargs t m' vres -> fn_params f = nil -> vargs = nil.
Proof. intros ge m f vargs t m' vres Hfc Hp; pose proof (sa70_vargs_len _ _ _ _ _ _ _ Hfc) as Hl; rewrite Hp in Hl; destruct vargs; cbn in Hl; congruence. Qed.

Local Lemma sa70_vargs1 : forall ge m f p1 vargs t m' vres,
  eval_funcall function_entry2 ge m (Internal f) vargs t m' vres -> fn_params f = [p1] -> exists v1, vargs = [v1].
Proof. intros ge m f p1 vargs t m' vres Hfc Hp; pose proof (sa70_vargs_len _ _ _ _ _ _ _ Hfc) as Hl; rewrite Hp in Hl; destruct vargs as [| v1 [|]]; cbn in Hl; try congruence; exists v1; reflexivity. Qed.

Local Lemma sa70_vargs3 : forall ge m f p1 p2 p3 vargs t m' vres,
  eval_funcall function_entry2 ge m (Internal f) vargs t m' vres -> fn_params f = [p1; p2; p3] -> exists v1 v2 v3, vargs = [v1; v2; v3].
Proof. intros ge m f p1 p2 p3 vargs t m' vres Hfc Hp; pose proof (sa70_vargs_len _ _ _ _ _ _ _ Hfc) as Hl; rewrite Hp in Hl; destruct vargs as [| v1 [| v2 [| v3 [|]]]]; cbn in Hl; try congruence; exists v1, v2, v3; reflexivity. Qed.

Local Lemma sa70_add_sig_mag_int :
  forall (ge : genv) b_save ofs sz mag m t m' vres,
    eval_funcall function_entry2 ge m (Internal save_file.f_add_save_block_signature)
      [Vptr b_save (Ptrofs.repr ofs); Vint (Int.repr sz); mag] t m' vres ->
    exists mi, mag = Vint mi.
Proof.
  intros ge b_save ofs sz mag m t m' vres Hfc.
  destruct (eval_funcall_no_vars_body _ _ save_file.f_add_save_block_signature _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex).
  cbn [fn_params bind_parameter_temps] in Hbp; injection Hbp as <-.
  cbn [fn_body save_file.f_add_save_block_signature] in Hex.
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & -> & Hs_sig & Hr1) | [Hne Hs_sig]];
    [| destruct (exec_set_inv Hs_sig) as (? & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_set_inv Hs_sig) as (vsig & _ & -> & -> & -> & _).
  destruct (exec_seq_inv Hr1) as [(? & le2 & m2 & ? & -> & Ha1 & _) | [Hne Ha1]];
    [| destruct (exec_assign_inv Ha1) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_assign_inv Ha1) as (? & ? & ? & v0 & v1 & _ & He1 & Hsc1 & _ & _ & _ & _).
  inversion He1; subst; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hx end].
  lazymatch goal with E : _ ! save_file._magic = Some _ |- _ =>
    rewrite PTree.gso in E by (intro E0; discriminate E0);
    rewrite PTree.gss in E; injection E as <- end.
  cbn [typeof sem_cast classify_cast] in Hsc1; destruct mag; try discriminate; eexists; reflexivity.
Qed.

Local Ltac sa70_if_eval H :=
  unfold save_file_non_star3_call_ok in H || unfold save_file_eeprom_aligned_ok in H;
  repeat lazymatch type of H with
  | if (?a =? ?b)%positive then _ else _ =>
      first [ rewrite (proj2 (Pos.eqb_eq a b) eq_refl) in H
            | rewrite (proj2 (Pos.eqb_neq a b) (ltac:(let E := fresh in intro E; discriminate E))) in H ];
      cbn iota in H
  | _ => fail end.

Local Lemma sa70_sound_mode_step :
  forall (ge : genv) b_save b_sfm b_mmm m1 m2 eep mm le1 vm0 b1 o1 bf1 v0a va,
    b_sfm <> b_save -> b_mmm <> b_save ->
    cenv_has_save_full ge ->
    (genv_cenv ge) ! save_file._MainMenuSaveData = Some mm ->
    field_offset (genv_cenv ge) save_file._soundMode (co_members mm) = OK (16, Full) ->
    Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    le1 ! save_file._mode = Some vm0 ->
    eval_lvalue ge empty_env le1 m1
      (Efield (Ederef (Ebinop Oadd
        (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr)) save_file._menuData (tarray (Tstruct save_file._MainMenuSaveData noattr) 2))
        (Econst_int (Int.repr 0) tint) (tptr (Tstruct save_file._MainMenuSaveData noattr)))
        (Tstruct save_file._MainMenuSaveData noattr)) save_file._soundMode tushort) b1 o1 bf1 ->
    eval_expr ge empty_env le1 m1 (Etempvar save_file._mode tushort) v0a ->
    sem_cast v0a (typeof (Etempvar save_file._mode tushort)) tushort m1 = Some va ->
    assign_loc ge tushort m1 b1 o1 bf1 va m2 ->
    sf70_inv b_save b_sfm b_mmm m1 m1 eep -> sf70_inv b_save b_sfm b_mmm m1 m2 eep.
Proof.
  intros ge b_save b_sfm b_mmm m1 m2 eep mm le1 vm0 b1 o1 bf1 v0a va Hsfm Hmmm Hce Hmm Hfo_sm Hs_sb Hmode Hl1 He1 Hsc1 Has1 Hi1.
  assert (Hnva : match va with Vptr _ _ => False | _ => True end).
  { inversion He1; subst; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hx end].
    rewrite Hmode in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <- end.
    cbn [typeof sem_cast classify_cast] in Hsc1; destruct vm0; try discriminate; inv Hsc1; exact I. }
  inversion Hl1; subst; [| lazymatch goal with Et : typeof _ = Tunion _ _ |- _ => cbn [typeof] in Et; discriminate Et end].
  lazymatch goal with Hed : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
    inversion Hed; subst; lazymatch goal with Hld : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ =>
      inversion Hld; subst; lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
        inversion Hd; subst; lazymatch goal with Em : access_mode _ = _ |- _ => cbn [typeof access_mode tarray] in Em; try discriminate Em end end end;
    lazymatch goal with Hp : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
      eapply (osr_eval_menu_ptr _ _ _ _ _ 0) in Hp; [inv Hp | exact Hce | exact Hs_sb | reflexivity | intros v0 Hz0; inv Hz0; [reflexivity | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] | left; reflexivity] end end.
  lazymatch goal with Et : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Et; inv Et end.
  lazymatch goal with Em0 : (genv_cenv ge) ! save_file._MainMenuSaveData = Some _ |- _ => rewrite Hmm in Em0; injection Em0 as <- end.
  lazymatch goal with Hfo : field_offset _ save_file._soundMode _ = OK _ |- _ => rewrite Hfo_sm in Hfo; injection Hfo as <- <- end.
  eapply sf70_assign_int_step; try eassumption; [cbn; reflexivity | left].
  cbn [size_chunk]; unfold eep_jrb_star3_ofs; split; [reflexivity | split; [vm_compute; discriminate | split; [vm_compute; discriminate | intros fi cp Hfi Hcp; left; change (Ptrofs.unsigned _) with 464; lia]]].
Qed.

Local Lemma sa70_save_file_set_sound_mode :
  forall lp b_save b_sfm b_mmm bm b_pool m0 m m' vm0 t vres eep eep',
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    b_sfm <> b_save -> b_mmm <> b_save ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._gMainMenuDataModified = Some b_mmm ->
    spec_eeprom_trace eep t eep' ->
    eval_funcall function_entry2 (globalenv lp) m (Internal save_file.f_save_file_set_sound_mode) [vm0] t m' vres ->
    sf70_inv b_save b_sfm b_mmm m0 m eep -> spec_all4_jrb_star3_bit0 b_save m' /\ spec_eeprom_jrb_star3_bit0 eep'.
Proof.
  intros lp b_save b_sfm b_mmm bm b_pool m0 m m' vm0 t vres eep eep' H70 Habi Hsfm Hmmm Hs_sb Hs_mm Htr Hfc Hinv.
  destruct (jrb_full70_has_save_cenvs lp H70) as [Hce (_ & _ & mm & _ & _ & Hmm & _ & _ & _ & _ & _ & _ & _ & Hfo_sm)].
  destruct (jrb_full70_resolves_save_helpers lp H70) as (_ & _ & (b_sm & Hs_sm & Hf_sm) & _).
  pose proof (jrb_full70_resolves_save_fn lp save_file._save_main_menu_data save_file.f_save_main_menu_data H70 ltac:(vm_compute; reflexivity)) as Hr_menu.
  destruct (eval_funcall_no_vars_body _ _ save_file.f_save_file_set_sound_mode _ _ _ _ eq_refl Hfc) as (le0 & le' & out & Hbp & Hex); cbn [fn_params bind_parameter_temps] in Hbp; injection Hbp as <-.
  clear Hfc; cbn [fn_body save_file.f_save_file_set_sound_mode] in Hex.
  destruct (exec_seq_inv Hex) as [(? & le1 & m1 & ? & -> & Hc1 & Hr1) | [Hne Hc1]]; [| destruct (exec_call_inv Hc1) as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_call_var_inv Hc1) as (vf1 & va1 & fd1 & vr1 & Ha1 & Harg1 & Hff1 & Hfc1 & -> & _).
  pose proof (ose_call_resolve_lp (ex_intro _ b_sm (conj Hs_sm Hf_sm)) Ha1 Hff1) as ->.
  destruct (op_full70_set_sound_mode_preserves_save lp b_save va1 m _ m1 vr1 H70 Hs_sb Hfc1) as (-> & _ & _ & Hu1 & _).
  pose proof (sf70_inv_refl b_save b_sfm b_mmm m1 eep (sa70_all4_of_unch _ _ _ Hu1 (sfi_st _ _ _ _ _ _ Hinv)) (sfi_ep _ _ _ _ _ _ Hinv)) as Hi1.
  destruct (exec_seq_inv Hr1) as [(? & le2 & m2 & ? & -> & Ha1_ & Hr2) | [Hne Ha1_]]; [| destruct (exec_assign_inv Ha1_) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_assign_inv Ha1_) as (b1 & o1 & bf1 & v0a & va & Hl1 & He1 & Hsc1 & Has1 & -> & -> & _).
  pose proof (sa70_sound_mode_step (globalenv lp) b_save b_sfm b_mmm m1 m2 eep mm _ vm0 b1 o1 bf1 v0a va Hsfm Hmmm Hce Hmm Hfo_sm Hs_sb (PTree.gss _ _ _) Hl1 He1 Hsc1 Has1 Hi1) as Hi2.
  destruct (exec_seq_inv Hr2) as [(? & le3 & m3 & ? & -> & Ha2 & Hcm) | [Hne Ha2]]; [| destruct (exec_assign_inv Ha2) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Ho); exact (False_ind _ (Hne Ho))].
  destruct (exec_assign_inv Ha2) as (? & ? & ? & v0b & vb & Hl2 & He2 & Hsc2 & Has2 & -> & -> & _).
  assert (Hnvb : match vb with Vptr _ _ => False | _ => True end) by (clear -He2 Hsc2; inversion He2; subst; [cbn [typeof sem_cast classify_cast] in Hsc2; inv Hsc2; exact I | lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hx end]).
  pose proof (sf70_assign_gvar_schar _ _ _ _ _ _ _ _ _ _ _ Hsfm Hmmm (or_intror eq_refl) Hs_mm Hnvb _ _ _ _ Hl2 Has2 Hi2) as Hi3.
  destruct (exec_call_var_inv Hcm) as (vfM & vaM & fdM & vrM & HaM & HargM & HffM & HfcM & _ & _).
  pose proof (ose_call_resolve_lp Hr_menu HaM HffM) as ->; inv HargM; rewrite ?E0_left, ?E0_right in Htr.
  pose proof (op_full70_save_main_menu_data _ _ _ _ _ _ _ _ _ _ _ _ _ H70 Habi Hsfm Hmmm Hs_sb Hs_mm Htr HfcM Hi3) as Hi4.
  exact (conj (sfi_st _ _ _ _ _ _ Hi4) (sfi_ep _ _ _ _ _ _ Hi4)).
Qed.

Local Ltac sa70_getter :=
  lazymatch goal with H70 : jrb_linked_full_70 _, Hok : save_file_non_star3_call_ok _ _ ?fid _ _, Hfc : eval_funcall _ _ _ (Internal ?fn) _ ?t _ _, Htr : spec_eeprom_trace _ ?t _ |- _ =>
    destruct (op_full70_12_getters_readonly _ fid fn _ _ _ _ _ H70
      ltac:(unfold s70_12_getters; repeat lazymatch goal with |- In (?i, _) ((?i, _) :: _) => left; reflexivity | |- In _ (_ :: _) => right end) Hfc) as [-> ->];
    inv Htr; split; [assumption | assumption] end.

Local Ltac sa70_sf70 :=
  lazymatch goal with H : sf70_inv _ _ _ _ _ _ |- _ => exact (conj (sfi_st _ _ _ _ _ _ H) (sfi_ep _ _ _ _ _ _ H)) end.

(** **Master 70-TU 40/40 `save_file.prog` + EEPROM Contract**:
    Proves that ANY call in `save_file_all40_fns` on `jrb_linked_full_70 lp`
    with frozen `JRBTopSpec.spec_extcall_abi_ok` satisfying
    `save_file_non_star3_call_ok` and `save_file_eeprom_aligned_ok` preserves:
    - `b_save` validity, `spec_mem_no_blk b_save`, `spec_val_no_blk b_save vres`
    - `b_ew` validity, `spec_mem_no_blk b_ew`, `spec_val_no_blk b_ew vres`
    - `spec_all4_jrb_star3_bit0 b_save`
    - `spec_eeprom_jrb_star3_bit0 eep`. *)
Theorem op_full70_save_file_all40_eeprom_leaf_aligned :
  forall lp b_save bm b_pool b_ew,
    jrb_linked_full_70 lp ->
    spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._osEepromLongWrite = Some b_ew ->
    forall fid fn vargs m eep eep' t m' vres,
      In (fid, fn) save_file_all40_fns ->
      save_file_non_star3_call_ok lp b_save fid vargs m ->
      save_file_eeprom_aligned_ok b_save fid vargs ->
      Mem.valid_block m b_save -> spec_mem_no_blk b_save m -> Forall (spec_val_no_blk b_save) vargs ->
      Mem.valid_block m b_ew -> spec_mem_no_blk b_ew m -> Forall (spec_val_no_blk b_ew) vargs ->
      spec_all4_jrb_star3_bit0 b_save m -> spec_eeprom_jrb_star3_bit0 eep ->
      spec_eeprom_trace eep t eep' ->
      eval_funcall function_entry2 (globalenv lp) m (Internal fn) vargs t m' vres ->
      Mem.valid_block m' b_save /\ spec_mem_no_blk b_save m' /\ spec_val_no_blk b_save vres /\
      Mem.valid_block m' b_ew /\ spec_mem_no_blk b_ew m' /\ spec_val_no_blk b_ew vres /\
      spec_all4_jrb_star3_bit0 b_save m' /\ spec_eeprom_jrb_star3_bit0 eep'.
Proof.
  intros lp b_save bm b_pool b_ew H70 Habi Hsv Hew fid fn vargs m eep eep' t m' vres
         Hin Hok Hal Hvbs Hnbs Hfas Hvbe Hnbe Hfae Hall Hep Htr Hfc.
  destruct (jrb_full70_find_save_globals lp H70) as (_ & (b_sfm & Hsfm) & (b_mmm & Hmmm) & _).
  assert (Hne_sfm : b_sfm <> b_save) by (exact (sa70_distinct lp save_file._gSaveFileModified save_file._gSaveBuffer b_sfm b_save (ltac:(intro E; discriminate E)) Hsfm Hsv)).
  assert (Hne_mmm : b_mmm <> b_save) by (exact (sa70_distinct lp save_file._gMainMenuDataModified save_file._gSaveBuffer b_mmm b_save (ltac:(intro E; discriminate E)) Hmmm Hsv)).
  pose proof (sf70_inv_refl b_save b_sfm b_mmm m eep Hall Hep) as Hinv0.
  (* 1. Universal `b_save` non-leakage across all 40/40 functions *)
  destruct (op_full70_save_file_all40_preserve_no_blk lp b_save bm b_pool H70 Habi Hsv fid fn vargs m t m' vres
              Hin Hvbs (proj1 (spec_mem_no_blk_iff _ _) Hnbs)
              (sa70_params_of_forall b_save _ _ (sa70_vargs_len _ _ _ _ _ _ _ Hfc) (proj1 (spec_forall_val_no_blk_iff _ _) Hfas)) Hfc)
    as (Hvbs' & Hnbs' & Hvrs').
  (* 2. Universal `b_ew` isolation across all 40/40 functions (zero circularity!) *)
  assert (Hres_fn : exists bf, Genv.find_funct_ptr (globalenv lp) bf = Some (Internal fn)).
  { destruct (jrb_full70_resolves_save_all40 lp fid fn H70 Hin) as (bf & _ & Hf).
    rewrite Genv.find_funct_find_funct_ptr in Hf; exists bf; exact Hf. }
  destruct Hres_fn as [bf Hbf].
  destruct (op_full70_eval_funcall_preserves_fn_ptr_isolation lp b_save bm b_pool save_file._osEepromLongWrite b_ew
              H70 Habi (or_intror (or_intror eq_refl)) Hew bf (Internal fn) m vargs t m' vres Hbf Hfc
              Hvbe (proj1 (spec_mem_no_blk_iff _ _) Hnbe) (proj1 (spec_forall_val_no_blk_iff _ _) Hfae))
    as (Hvbe' & Hnbe' & Hvre').
  assert (Hstar_eep : spec_all4_jrb_star3_bit0 b_save m' /\ spec_eeprom_jrb_star3_bit0 eep').
  { unfold save_file_all40_fns in Hin; cbn [In] in Hin;
      repeat (destruct Hin as [E_fn | Hin]; [injection E_fn as <- <- | ]); try contradiction.
    - (* 1. stub_save_file_1 *)
      destruct (op_full70_stub_and_warp3_unchanged lp save_file._stub_save_file_1 _ b_save _ _ _ _ _ H70 Hsv (proj1 (spec_forall_val_no_blk_iff _ _) Hfas) (or_introl (conj eq_refl eq_refl)) Hfc) as [-> Hu]; inv Htr; exact (conj (sa70_all4_of_unch _ _ _ (ltac:(eapply Mem.unchanged_on_implies; [exact Hu | intros b o -> _; exact (conj eq_refl Hvbs)])) Hall) Hep).
    - (* 2. read_eeprom_data *)
      sa70_if_eval Hal; destruct Hal as (ofs & sz_v & -> & Hofs & Hmod).
      destruct (op_full70_read_eeprom_data_aligned lp b_save b_sfm b_mmm bm b_pool m m m' ofs sz_v t vres eep eep' H70 Habi Hsv Hofs Hmod Htr Hfc Hinv0) as (_ & _ & _ & Hi'); sa70_sf70.
    - (* 3. write_eeprom_data *)
      sa70_if_eval Hal; destruct Hal as (ofs & len & -> & Hofs & Hmod & Hlen & Hhi).
      destruct (op_full70_write_eeprom_data lp b_save b_sfm b_mmm bm b_pool m m m' ofs len t vres eep eep' H70 Habi Hsv Hofs Hmod Hlen Hhi Htr Hfc Hinv0) as [_ Hi']; sa70_sf70.
    - (* 4. calc_checksum *) sa70_getter.
    - (* 5. verify_save_block_signature *) sa70_getter.
    - (* 6. add_save_block_signature *)
      sa70_if_eval Hok; destruct Hok as (ofs & sz & mag & -> & Hofs & Hsz & Hhi & Hdisj).
      destruct (sa70_add_sig_mag_int _ _ _ _ _ _ _ _ _ Hfc) as [mi ->].
      destruct (op_full70_add_save_block_signature lp b_save b_sfm b_mmm m m m' ofs sz mi t vres eep H70 Hne_sfm Hne_mmm Hofs Hsz Hhi Hdisj Hfc Hinv0) as [-> Hi']; inv Htr; sa70_sf70.
    - (* 7. restore_main_menu_data *)
      sa70_if_eval Hok; destruct Hok as (src & -> & Hsrc).
      pose proof (op_full70_restore_main_menu_data lp b_save b_sfm b_mmm bm b_pool m m m' src t vres eep eep' H70 Habi Hne_sfm Hne_mmm Hsv Hsrc Htr Hfc Hinv0) as Hi'; sa70_sf70.
    - (* 8. save_main_menu_data *)
      pose proof (sa70_vargs0 _ _ _ _ _ _ _ Hfc eq_refl) as ->.
      pose proof (op_full70_save_main_menu_data lp b_save b_sfm b_mmm bm b_pool m m m' t vres eep eep' H70 Habi Hne_sfm Hne_mmm Hsv Hmmm Htr Hfc Hinv0) as Hi'; sa70_sf70.
    - (* 9. wipe_main_menu_data *)
      pose proof (sa70_vargs0 _ _ _ _ _ _ _ Hfc eq_refl) as ->.
      pose proof (op_full70_wipe_main_menu_data lp b_save b_sfm b_mmm bm b_pool m m m' t vres eep eep' H70 Habi Hne_sfm Hne_mmm Hsv Hmmm Htr Hfc Hinv0) as Hi'; sa70_sf70.
    - (* 10. get_coin_score_age *) sa70_getter.
    - (* 11. set_coin_score_age *)
      sa70_if_eval Hok; destruct Hok as (fi & ci_v & age_v & -> & Hfi).
      destruct (op_full70_set_coin_score_age lp b_save b_sfm b_mmm m m m' fi ci_v age_v t vres eep H70 Hne_sfm Hne_mmm Hsv Hfi Hfc Hinv0) as [-> Hi']; inv Htr; sa70_sf70.
    - (* 12. touch_coin_score_age *)
      sa70_if_eval Hok; destruct Hok as (fi & ci_v & -> & Hfi).
      destruct (op_full70_touch_coin_score_age lp b_save b_sfm b_mmm m m m' fi ci_v t vres eep H70 Hne_sfm Hne_mmm Hsv Hmmm Hfi Hfc Hinv0) as [-> Hi']; inv Htr; sa70_sf70.
    - (* 13. touch_high_score_ages *)
      sa70_if_eval Hok; destruct Hok as (fi & -> & Hfi).
      destruct (op_full70_touch_high_score_ages lp b_save b_sfm b_mmm m m m' fi t vres eep H70 Hne_sfm Hne_mmm Hsv Hmmm Hfi Hfc Hinv0) as [-> Hi']; inv Htr; sa70_sf70.
    - (* 14. restore_save_file_data *)
      sa70_if_eval Hok; destruct Hok as (fi & src & -> & Hfi & Hsrc).
      pose proof (op_full70_restore_save_file_data lp b_save b_sfm b_mmm bm b_pool m m m' fi src t vres eep eep' H70 Habi Hne_sfm Hne_mmm Hsv Hfi Hsrc Htr Hfc Hinv0) as Hi'; sa70_sf70.
    - (* 15. save_file_do_save *)
      sa70_if_eval Hok; destruct Hok as (fi & -> & Hfi).
      pose proof (op_full70_save_file_do_save lp b_save b_sfm b_mmm bm b_pool m m m' fi t vres eep eep' H70 Habi Hne_sfm Hne_mmm Hsv Hsfm Hmmm Hfi Htr Hfc Hinv0) as Hi'; sa70_sf70.
    - (* 16. save_file_erase *)
      sa70_if_eval Hok; destruct Hok as (fi & -> & Hfi).
      assert (Hfis : 0 <= Int.signed (Int.repr fi) < 4) by (rewrite Int.signed_repr by (destruct ose_int_bounds as (? & ? & _); lia); exact Hfi).
      pose proof (op_full70_save_file_erase lp b_save b_sfm b_mmm bm b_pool m m m' (Int.repr fi) t vres eep eep' H70 Habi Hne_sfm Hne_mmm Hsv Hsfm Hmmm Hfis Htr Hfc Hinv0) as Hi'; sa70_sf70.
    - (* 17. save_file_copy *)
      sa70_if_eval Hok; destruct Hok as (src & dst & -> & Hsrc & Hdst).
      assert (Hs_s : 0 <= Int.signed (Int.repr src) < 4) by (rewrite Int.signed_repr by (destruct ose_int_bounds as (? & ? & _); lia); exact Hsrc).
      assert (Hd_s : 0 <= Int.signed (Int.repr dst) < 4) by (rewrite Int.signed_repr by (destruct ose_int_bounds as (? & ? & _); lia); exact Hdst).
      pose proof (op_full70_save_file_copy lp b_save b_sfm b_mmm bm b_pool m m m' (Int.repr src) (Int.repr dst) t vres eep eep' H70 Habi Hne_sfm Hne_mmm Hvbs Hsv Hsfm Hmmm Hs_s Hd_s Htr Hfc Hinv0 (Ple_refl _)) as Hi'; sa70_sf70.
    - (* 18. save_file_load_all *)
      pose proof (sa70_vargs0 _ _ _ _ _ _ _ Hfc eq_refl) as ->.
      pose proof (op_full70_save_file_load_all lp b_save b_sfm b_mmm bm b_pool m m m' t vres eep eep' H70 Habi Hne_sfm Hne_mmm Hsv Hsfm Hmmm Htr Hfc Hinv0) as Hi'; sa70_sf70.
    - (* 19. save_file_reload *)
      sa70_if_eval Hok; destruct Hok as (b_sfn & fn_z & Hs_fn & Hfn & Hfn_r).
      pose proof (sa70_vargs0 _ _ _ _ _ _ _ Hfc eq_refl) as ->.
      pose proof (op_full70_save_file_reload lp b_save b_sfm b_mmm b_sfn bm b_pool m m m' fn_z t vres eep eep' H70 Habi Hne_sfm Hne_mmm Hsv Hsfm Hmmm Hs_fn Hfn Hfn_r Htr Hfc Hinv0) as Hi'; sa70_sf70.
    - (* 20. save_file_collect_star_or_key *)
      sa70_if_eval Hok; destruct Hok as ((b_sfn & fn_z & Hs_fn & Hfn & Hfn_r) & (b_crs & crs_z & coin_z & star_z & Hs_cr & Hcr & Hcr_r & -> & Hst_r & Hns3)).
      destruct (op_full70_save_file_collect_star_or_key lp m b_save b_sfn b_crs coin_z star_z fn_z crs_z t m' vres H70 Hsv Hs_fn Hs_cr Hfn Hcr Hfn_r Hcr_r Hst_r Hns3 Hfc) as [-> Hpres].
      inv Htr; exact (conj (Hpres Hall) Hep).
    - (* 21. save_file_exists *) sa70_getter.
    - (* 22. save_file_get_max_coin_score *) sa70_getter.
    - (* 23. save_file_get_course_star_count *) sa70_getter.
    - (* 24. save_file_get_total_star_count *) sa70_getter.
    - (* 25. save_file_set_flags *)
      sa70_if_eval Hok; destruct Hok as ((flags & ->) & (b_sfn & fn_z & Hs_fn & Hfn & Hfn_r)).
      destruct (op_full70_save_file_set_flags lp m b_save b_sfn flags fn_z t m' vres H70 Hsv Hs_fn Hfn Hfn_r Hfc) as [-> (_ & Hpres & _)].
      inv Htr; exact (conj (Hpres Hall) Hep).
    - (* 26. save_file_clear_flags *)
      sa70_if_eval Hok; destruct Hok as ((flags & ->) & (b_sfn & fn_z & Hs_fn & Hfn & Hfn_r)).
      destruct (op_full70_save_file_clear_flags lp m b_save b_sfn flags fn_z t m' vres H70 Hsv Hs_fn Hfn Hfn_r Hfc) as [-> (_ & Hpres)].
      inv Htr; exact (conj (Hpres Hall) Hep).
    - (* 27. save_file_get_flags *) sa70_getter.
    - (* 28. save_file_get_star_flags *) sa70_getter.
    - (* 29. save_file_set_star_flags *)
      sa70_if_eval Hok; destruct Hok as (fi & ci & sf & -> & Hfi & Hci & Hsafe).
      destruct (op_full70_save_file_set_star_flags lp m b_save fi ci sf t m' vres H70 Hsv Hfi Hci Hsafe Hfc) as [-> (Hpres & _)].
      inv Htr; exact (conj (Hpres Hall) Hep).
    - (* 30. save_file_get_course_coin_score *) sa70_getter.
    - (* 31. save_file_is_cannon_unlocked *) sa70_getter.
    - (* 32. save_file_set_cannon_unlocked *)
      sa70_if_eval Hok; destruct Hok as ((b_sfn & fn_z & Hs_fn & Hfn & Hfn_r) & (b_crs & crs_z & Hs_cr & Hcr & Hcr_r)).
      pose proof (sa70_vargs0 _ _ _ _ _ _ _ Hfc eq_refl) as ->.
      destruct (op_full70_save_file_set_cannon_unlocked lp m b_save b_sfn b_crs fn_z crs_z t m' vres H70 Hsv Hs_fn Hs_cr Hfn Hcr Hfn_r Hcr_r Hfc) as [-> Hpres].
      inv Htr; exact (conj (Hpres Hall) Hep).
    - (* 33. save_file_set_cap_pos *)
      sa70_if_eval Hok; destruct Hok as (b_sfn & fn_z & Hs_fn & Hfn & Hfn_r).
      destruct (sa70_vargs3 _ _ _ _ _ _ _ _ _ _ Hfc eq_refl) as (vx & vy & vz & ->).
      destruct (op_full70_save_file_set_cap_pos lp m b_save b_sfn fn_z vx vy vz t m' vres H70 Hsv Hs_fn Hvbs Hfn Hfn_r Hfc) as [-> (_ & Hpres)].
      inv Htr; exact (conj (Hpres Hall) Hep).
    - (* 34. save_file_get_cap_pos *)
      sa70_if_eval Hok; destruct Hok as (vcap & -> & Hvc).
      destruct (op_full70_save_file_get_cap_pos lp m b_save vcap t m' vres H70 Hvbs (proj1 (spec_mem_no_blk_iff _ _) Hnbs) Hvc Hfc) as [-> Hu].
      inv Htr; exact (conj (sa70_all4_of_unch _ _ _ Hu Hall) Hep).
    - (* 35. save_file_set_sound_mode *)
      destruct (sa70_vargs1 _ _ _ _ _ _ _ _ Hfc eq_refl) as (vm0 & ->).
      exact (sa70_save_file_set_sound_mode lp b_save b_sfm b_mmm bm b_pool m m m' vm0 t vres eep eep' H70 Habi Hne_sfm Hne_mmm Hsv Hmmm Htr Hfc Hinv0).
    - (* 36. save_file_get_sound_mode *) sa70_getter.
    - (* 37. save_file_move_cap_to_default_location *)
      sa70_if_eval Hok; destruct Hok as (b_sfn & fn_z & Hs_fn & Hfn & Hfn_r).
      pose proof (sa70_vargs0 _ _ _ _ _ _ _ Hfc eq_refl) as ->.
      destruct (op_full70_save_file_move_cap_to_default lp m b_save b_sfn fn_z t m' vres H70 Hsv Hs_fn Hfn Hfn_r Hfc) as [-> (_ & Hpres)].
      inv Htr; exact (conj (Hpres Hall) Hep).
    - (* 38. disable_warp_checkpoint *)
      destruct (op_full70_stub_and_warp3_unchanged lp save_file._disable_warp_checkpoint _ b_save _ _ _ _ _ H70 Hsv (proj1 (spec_forall_val_no_blk_iff _ _) Hfas) (or_intror (or_introl (conj eq_refl eq_refl))) Hfc) as [-> Hu]; inv Htr; exact (conj (sa70_all4_of_unch _ _ _ (ltac:(eapply Mem.unchanged_on_implies; [exact Hu | intros b o -> _; exact (conj eq_refl Hvbs)])) Hall) Hep).
    - (* 39. check_if_should_set_warp_checkpoint *)
      destruct (op_full70_stub_and_warp3_unchanged lp save_file._check_if_should_set_warp_checkpoint _ b_save _ _ _ _ _ H70 Hsv (proj1 (spec_forall_val_no_blk_iff _ _) Hfas) (or_intror (or_intror (or_introl (conj eq_refl eq_refl)))) Hfc) as [-> Hu]; inv Htr; exact (conj (sa70_all4_of_unch _ _ _ (ltac:(eapply Mem.unchanged_on_implies; [exact Hu | intros b o -> _; exact (conj eq_refl Hvbs)])) Hall) Hep).
    - (* 40. check_warp_checkpoint *)
      destruct (op_full70_stub_and_warp3_unchanged lp save_file._check_warp_checkpoint _ b_save _ _ _ _ _ H70 Hsv (proj1 (spec_forall_val_no_blk_iff _ _) Hfas) (or_intror (or_intror (or_intror (conj eq_refl eq_refl)))) Hfc) as [-> Hu]; inv Htr; exact (conj (sa70_all4_of_unch _ _ _ (ltac:(eapply Mem.unchanged_on_implies; [exact Hu | intros b o -> _; exact (conj eq_refl Hvbs)])) Hall) Hep). }
  destruct Hstar_eep as [Hall' Hep'].
  split; [exact Hvbs' | split; [exact (proj2 (spec_mem_no_blk_iff _ _) Hnbs') | split; [exact Hvrs' |
  split; [exact Hvbe' | split; [exact (proj2 (spec_mem_no_blk_iff _ _) Hnbe') | split; [exact Hvre' |
  exact (conj Hall' Hep')]]]]]].
Qed.

(** Direct discharge of `OpTopSaveCollapse70.save_file_all40_70_eeprom_leaf_contract`
    when direct `read_eeprom_data` / `write_eeprom_data` calls satisfy
    `save_file_eeprom_aligned_ok` (all 38/40 other functions are unconditional
    beyond `save_file_non_star3_call_ok`). *)
Theorem save_file_all40_70_eeprom_leaf_contract_of_aligned :
  forall lp b_save bm b_pool b_ew,
    jrb_linked_full_70 lp ->
    spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) save_file._osEepromLongWrite = Some b_ew ->
    (forall fid fn vargs m,
       In (fid, fn) save_file_all40_fns ->
       save_file_non_star3_call_ok lp b_save fid vargs m ->
       save_file_eeprom_aligned_ok b_save fid vargs) ->
    save_file_all40_70_eeprom_leaf_contract lp b_save b_ew.
Proof.
  intros lp b_save bm b_pool b_ew H70 Habi Hsv Hew Hal fid fn vargs m eep eep' t m' vres Hin Hok.
  exact (op_full70_save_file_all40_eeprom_leaf_aligned lp b_save bm b_pool b_ew H70 Habi Hsv Hew
           fid fn vargs m eep eep' t m' vres Hin Hok (Hal _ _ _ _ Hin Hok)).
Qed.

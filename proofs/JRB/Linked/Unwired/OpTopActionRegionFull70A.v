(* ======================================================================= *)
(* OpTopActionRegionFull70A.v -- Closing #5 (`ActionTreeLeafSafe` ->       *)
(* `Remaining_5_ExecuteMarioAction_Raw_0xA_Closure`) on all 70 TUs.        *)
(* NO import of `JRBTopAssembly`. 0 `Admitted`, 0 custom axioms, <= 400L.  *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert.lib Require Import Coqlib Integers Floats Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking Errors.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require mario mario_step interaction object_list_processor surface_collision level_update save_file level_script level_main_scripts mario_actions_stationary mario_actions_moving mario_actions_airborne mario_actions_submerged mario_actions_cutscene mario_actions_automatic mario_actions_object.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpSaveChainAndFraming OpLevelScriptAndInitEval OpFull69ReadOnlyTables OpClight0xAActionSafety OpClight0xAEvalExprSound OpClight0xATraceElim OpClight0xASetterDischarge OpClightSetMarioAction OpClight0xAExecMarioClose OpActPickingUpClosure OpClightInteractActionSafety OpJRBArea1ObjectInventory OpTopMarioInputsPure OpUnified0xAInvariant OpTopSaveCollapse70A OpTopROTables70 OpTopActionClosureRawA OpTopActionClosureRawB OpTopActionClosureRawC OpTopActionClosureRaw.
Local Open Scope Z_scope.
Local Opaque jrb_linked_full_70 mario.prog interaction.prog level_update.prog prog_comp_env.
(* 1. 70-TU Static Audits Discharging Leaf Clauses *)
Definition mario_10_tus : list Clight.program :=
  [mario.prog; mario_step.prog; interaction.prog; mario_actions_stationary.prog; mario_actions_moving.prog; mario_actions_airborne.prog; mario_actions_submerged.prog; mario_actions_cutscene.prog; mario_actions_automatic.prog; mario_actions_object.prog].
Definition forbidden_action_ids : list ident := [mario._init_mario; mario._init_mario_from_save_file; save_file._bzero; save_file._bcopy; save_file._osEepromLongRead].
Fixpoint expr_no_addrof_ids (ids : list ident) (e : expr) : bool :=
  match e with Eaddrof (Evar id _) _ => negb (existsb (Pos.eqb id) ids) | Eaddrof a _ | Ederef a _ | Eunop _ a _ | Ecast a _ | Efield a _ _ => expr_no_addrof_ids ids a | Ebinop _ a b _ => expr_no_addrof_ids ids a && expr_no_addrof_ids ids b | _ => true end.
Fixpoint stmt_no_addrof_ids (ids : list ident) (s : statement) : bool :=
  match s with Sreturn (Some e) | Sset _ e => expr_no_addrof_ids ids e | Sassign l r => expr_no_addrof_ids ids l && expr_no_addrof_ids ids r
  | Scall _ f al => expr_no_addrof_ids ids f && forallb (expr_no_addrof_ids ids) al | Sbuiltin _ _ _ al => forallb (expr_no_addrof_ids ids) al
  | Ssequence a b | Sloop a b => stmt_no_addrof_ids ids a && stmt_no_addrof_ids ids b | Sifthenelse c a b => expr_no_addrof_ids ids c && stmt_no_addrof_ids ids a && stmt_no_addrof_ids ids b
  | Slabel _ a => stmt_no_addrof_ids ids a | Sswitch e ls => expr_no_addrof_ids ids e && ls_no_addrof_ids ids ls | _ => true end
with ls_no_addrof_ids (ids : list ident) (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => stmt_no_addrof_ids ids a && ls_no_addrof_ids ids r end.
Fixpoint stmt_no_direct_call_ids (ids : list ident) (s : statement) : bool :=
  match s with Scall _ (Evar fid _) _ => negb (existsb (Pos.eqb fid) ids) | Ssequence a b | Sifthenelse _ a b | Sloop a b => stmt_no_direct_call_ids ids a && stmt_no_direct_call_ids ids b
  | Sswitch _ ls => ls_no_direct_call_ids ids ls | Slabel _ a => stmt_no_direct_call_ids ids a | _ => true end
with ls_no_direct_call_ids (ids : list ident) (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => stmt_no_direct_call_ids ids a && ls_no_direct_call_ids ids r end.
Definition tu_non_ef_ext_ids (p : Clight.program) : list ident :=
  flat_map (fun '(id, gd) => match gd with Gfun (External (EF_external _ _) _ _ _) => [] | Gfun (External _ _ _ _) => [id] | _ => [] end) (prog_defs p).
Theorem full70_init_mario_and_builtins_static_audit :
  forallb (fun id0 => forallb (tu_no_init_addrof id0) jrb_full_70_tus) [mario._init_mario; mario._init_mario_from_save_file] = true /\
  forallb (fun q => forallb (fun f => stmt_no_addrof_ids [mario._init_mario; mario._init_mario_from_save_file] (fn_body f)) (prog_internal_fns_ro q)) jrb_full_70_tus = true /\
  forallb (fun q => forallb (fun f => stmt_no_direct_call_ids forbidden_action_ids (fn_body f)) (prog_internal_fns_ro q)) mario_10_tus = true /\
  forallb (fun q => let bad := tu_non_ef_ext_ids q in forallb (fun f => stmt_no_direct_call_ids bad (fn_body f)) (prog_internal_fns_ro q)) jrb_full_70_tus = true.
Proof. repeat split; vm_cast_no_check (eq_refl true). Qed.
Definition ms_non_action_fields_disj_chk (ce : composite_env) : bool :=
  match ce ! mario._MarioState with
  | Some co => complete_members ce (co_members co) &&
      forallb (fun mb => let fld := name_member mb in if Pos.eqb fld mario._action then true
        else match field_offset ce fld (co_members co) with
             | OK (ofs, Full) => let ty := type_member mb in complete_type ce ty && (0 <=? ofs) && (ofs <=? 200) && ((ofs + sizeof ce ty <=? 12) || (16 <=? ofs))
             | _ => false end) (co_members co) | None => false end.
Lemma ms_non_action_fields_disj_true : ms_non_action_fields_disj_chk mario_ce = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Local Lemma ms_non_action_fields_disj_sound : forall ce, ms_non_action_fields_disj_chk ce = true ->
  exists co, ce ! mario._MarioState = Some co /\ complete_members ce (co_members co) = true /\
    forall fld ty ofs bf, fld <> mario._action -> field_offset ce fld (co_members co) = OK (ofs, bf) -> field_type fld (co_members co) = OK ty -> complete_type ce ty = true /\ 0 <= ofs <= 200 /\ (ofs + sizeof ce ty <= 12 \/ 16 <= ofs).
Proof.
  intros ce Hchk; unfold ms_non_action_fields_disj_chk in Hchk; destruct (ce ! mario._MarioState) as [co|] eqn:Hco; [| discriminate]; apply andb_prop in Hchk as [Hcmp Hall]; exists co; split; [reflexivity | split; [exact Hcmp |]].
  intros fld ty ofs bf Hne Hfo Hft; assert (Hmb : exists mb, In mb (co_members co) /\ name_member mb = fld /\ type_member mb = ty) by (clear -Hft; induction (co_members co) as [| m r IH]; cbn in Hft; [discriminate |]; destruct m as [i0 t0 | i0 sz0 sg0 a0 w0 p0]; cbn in Hft; destruct (ident_eq fld i0) as [-> | ?]; try (inv Hft; eexists; split; [left; reflexivity | split; reflexivity]); destruct (IH Hft) as (mb & H1 & H2 & H3); exists mb; exact (conj (or_intror H1) (conj H2 H3))).
  destruct Hmb as (mb & Hin & Hnm & Htm); rewrite forallb_forall in Hall; specialize (Hall mb Hin); cbv zeta in Hall; rewrite Hnm, Htm in Hall; destruct (Pos.eqb fld mario._action) eqn:Ef; [apply Pos.eqb_eq in Ef; exfalso; exact (Hne Ef) |].
  rewrite Hfo in Hall; destruct bf; [| discriminate]; apply andb_prop in Hall as [H1 Hdisj]; apply andb_prop in H1 as [H2 Hhi2]; apply andb_prop in H2 as [Hct Hlo0]; split; [exact Hct | split; [apply Z.leb_le in Hlo0; apply Z.leb_le in Hhi2; lia |]].
  apply orb_prop in Hdisj as [Hlo | Hhi]; [left; apply Z.leb_le in Hlo; exact Hlo | right; apply Z.leb_le in Hhi; exact Hhi].
Qed.
Theorem jrb_full70_mario_non_action_field_disj : forall lp fld ty co ofs bf, jrb_linked_full_70 lp -> fld <> mario._action ->
  (genv_cenv (globalenv lp)) ! mario._MarioState = Some co -> field_offset (genv_cenv (globalenv lp)) fld (co_members co) = OK (ofs, bf) -> field_type fld (co_members co) = OK ty -> 0 <= ofs <= 200 /\ (ofs + sizeof (genv_cenv (globalenv lp)) ty <= 12 \/ 16 <= ofs).
Proof.
  intros lp fld ty co ofs bf H70 Hne Hco Hfo Hft; pose proof (jrb_70_LO_mario lp H70) as LO; destruct (ms_non_action_fields_disj_sound mario_ce ms_non_action_fields_disj_true) as (co0 & Eco0 & Hcmp & Hper).
  rewrite (linkorder_genv_cenv_extends lp mario.prog mario._MarioState co0 LO Eco0) in Hco; inv Hco; rewrite (linkorder_field_offset_agree_ge lp mario.prog fld (co_members co) LO Hcmp) in Hfo; destruct (Hper fld ty ofs bf Hne Hfo Hft) as (Hct & Hrng & Hdisj); rewrite (linkorder_sizeof_agree lp mario.prog ty LO Hct); exact (conj Hrng Hdisj).
Qed.
(* 2. 70-TU `gMarioState` & `sInteractionHandlers` Init + RO Preservation *)
Lemma jrb_70_LO_interaction : forall lp, jrb_linked_full_70 lp -> linkorder interaction.prog lp.
Proof. intros lp H; destruct (jrb_linked_full_70_core_prefix lp H) as (lc & Hc & Hl); exact (linkorder_trans _ _ _ (jrb_core_LO_interaction lc Hc) Hl). Qed.
Lemma jrb_70_LO_level_update : forall lp, jrb_linked_full_70 lp -> linkorder level_update.prog lp.
Proof. intros lp H; destruct (jrb_linked_full_70_core_prefix lp H) as (lc & Hc & Hl); exact (linkorder_trans _ _ _ (jrb_core_LO_level_update lc Hc) Hl). Qed.
Definition sInteractionHandlers_intact_70 (lp : Clight.program) (m : mem) (b_tbl_int : block) : Prop :=
  forall k mask fid, nth_error extract_interact_entries k = Some (mask, fid) ->
    Mem.load Mint32 m b_tbl_int (8 * Z.of_nat k) = Some (Vint (Int.repr mask)) /\
    exists b_fn fn, Mem.load Mptr m b_tbl_int (8 * Z.of_nat k + 4) = Some (Vptr b_fn Ptrofs.zero) /\
      Genv.find_symbol (globalenv lp) fid = Some b_fn /\ Genv.find_funct_ptr (globalenv lp) b_fn = Some (Internal fn).
Lemma sInteractionHandlers_intact_unchanged : forall lp m m' bt,
  Mem.unchanged_on (fun b _ => b = bt) m m' -> sInteractionHandlers_intact_70 lp m bt -> sInteractionHandlers_intact_70 lp m' bt.
Proof.
  intros lp m m' bt Hu Hi k mask fid Hnth; destruct (Hi k mask fid Hnth) as (Lm & bf & fn & Lp & Hs & Hf).
  split; [eapply Mem.load_unchanged_on; [exact Hu | intros; reflexivity | exact Lm] | exists bf, fn; repeat split; try assumption; eapply Mem.load_unchanged_on; [exact Hu | intros; reflexivity | exact Lp]].
Qed.
Local Fixpoint interact_pairs (l : list init_data) : list (Z * ident) := match l with Init_int32 n :: Init_addrof id _ :: r => (Int.unsigned n, id) :: interact_pairs r | _ => [] end.
Local Fixpoint interact_wf (l : list init_data) : bool := match l with [] => true | Init_int32 _ :: Init_addrof _ o :: r => Ptrofs.eq o Ptrofs.zero && interact_wf r | _ => false end.
Local Lemma interact_handlers_all_defined : forallb (fun '(_, fid) => match (prog_defmap interaction.prog) ! fid with Some (Gfun (Internal _)) => true | _ => false end) extract_interact_entries = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Local Lemma interact_handlers_defined_sound : forall (dm : PTree.t (globdef fundef type)), forallb (fun '(_, fid) => match dm ! fid with Some (Gfun (Internal _)) => true | _ => false end) extract_interact_entries = true -> forall mask fid, In (mask, fid) extract_interact_entries -> exists fn, dm ! fid = Some (Gfun (Internal fn)).
Proof. intros dm H m0 f0 Hin; rewrite forallb_forall in H; specialize (H (m0, f0) Hin); cbn in H; destruct (dm ! f0) as [[[]|]|] eqn:E; try discriminate; eexists; reflexivity. Qed.
Local Lemma interact_pairs_eq_extract : interact_pairs (gvar_init interaction.v_sInteractionHandlers) = extract_interact_entries.
Proof. vm_cast_no_check (eq_refl extract_interact_entries). Qed.
Local Lemma interact_wf_true : interact_wf (gvar_init interaction.v_sInteractionHandlers) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Local Lemma load_store_interact_pairs : forall lp m bt n ds base, (length ds <= n)%nat ->
  (forall mask fid, In (mask, fid) (interact_pairs ds) -> exists bf fn, Genv.find_symbol (globalenv lp) fid = Some bf /\ Genv.find_funct_ptr (globalenv lp) bf = Some (Internal fn)) ->
  interact_wf ds = true -> Genv.load_store_init_data (globalenv lp) m bt base ds ->
  forall k mask fid, nth_error (interact_pairs ds) k = Some (mask, fid) ->
    Mem.load Mint32 m bt (base + 8 * Z.of_nat k) = Some (Vint (Int.repr mask)) /\ exists bf fn, Mem.load Mptr m bt (base + 8 * Z.of_nat k + 4) = Some (Vptr bf Ptrofs.zero) /\ Genv.find_symbol (globalenv lp) fid = Some bf /\ Genv.find_funct_ptr (globalenv lp) bf = Some (Internal fn).
Proof.
  intros lp m bt; induction n as [| n IH]; intros ds base Hle Hres Hwf Hls k mask fid Hnth;
    (destruct ds as [| d1 [| d2 r]]; [destruct k; discriminate | destruct d1; discriminate |]);
    try (cbn in Hle; lia); destruct d1; try discriminate; destruct d2; try discriminate; cbn [interact_wf] in Hwf.
  apply andb_prop in Hwf as [Ho Hwf']; pose proof (Ptrofs.same_if_eq _ _ Ho) as ->; cbn [Genv.load_store_init_data] in Hls; destruct Hls as (L1 & (b0 & Hs0 & L2) & Hls').
  destruct k as [| k']; cbn [interact_pairs nth_error] in Hnth.
  - inv Hnth; rewrite Int.repr_unsigned; destruct (Hres _ _ (or_introl eq_refl)) as (bf & fn & Hsf & Hff).
    rewrite Hsf in Hs0; inv Hs0; split; [replace (base + 8 * Z.of_nat 0) with base by lia; exact L1 | exists b0, fn; repeat split; try assumption; replace (base + 8 * Z.of_nat 0 + 4) with (base + 4) by lia; exact L2].
  - replace (base + 4 + size_chunk Mptr) with (base + 8) in Hls' by (change (size_chunk Mptr) with 4; lia);
    destruct (IH r (base + 8) ltac:(cbn in Hle; lia) (fun m0 f0 Hin => Hres m0 f0 (or_intror Hin)) Hwf' Hls' k' mask fid Hnth) as [Lm Hp].
    split; [replace (base + 8 * Z.of_nat (S k')) with (base + 8 + 8 * Z.of_nat k') by lia; exact Lm
           |replace (base + 8 * Z.of_nat (S k') + 4) with (base + 8 + 8 * Z.of_nat k' + 4) by lia; exact Hp].
Qed.
Theorem full70_init_mem_gm_and_interact_table_intact :
  forall lp m_init b_gm bm b_tbl_int, jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm -> Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some bm ->
    Genv.find_symbol (globalenv lp) interaction._sInteractionHandlers = Some b_tbl_int -> Genv.init_mem (program_of_program lp) = Some m_init ->
    Mem.load Mptr m_init b_gm 0 = Some (Vptr bm Ptrofs.zero) /\ sInteractionHandlers_intact_70 lp m_init b_tbl_int.
Proof.
  intros lp m_init b_gm bm b_tbl_int H70 Sgm Sbm Stbl Hinit; split.
  - assert (Hdm_gm : (prog_defmap level_update.prog) ! level_update._gMarioState = Some (Gvar level_update.v_gMarioState))
      by (vm_cast_no_check (eq_refl (Some (@Gvar fundef type level_update.v_gMarioState)))).
    destruct (linkorder_resolves_gvar_definite lp level_update.prog level_update._gMarioState level_update.v_gMarioState (jrb_70_LO_level_update lp H70) Hdm_gm eq_refl) as (bg' & Sg' & Hdef_g).
    change level_update._gMarioState with mario._gMarioState in Sg'; rewrite Sgm in Sg'; injection Sg' as <-.
    assert (Hvi : Genv.find_var_info (Genv.globalenv (program_of_program lp)) b_gm = Some level_update.v_gMarioState) by (unfold Genv.find_var_info; exact (eq_trans (f_equal (fun o => match o with Some (Gvar v) => Some v | _ => None end) Hdef_g) eq_refl)).
    destruct (Genv.init_mem_characterization _ _ Hvi Hinit) as (_ & _ & Hls & _); specialize (Hls eq_refl); cbn [gvar_init level_update.v_gMarioState Genv.load_store_init_data] in Hls; destruct Hls as ((b0 & Hs0 & L0) & _).
    change (Genv.find_symbol (Genv.globalenv (program_of_program lp)) level_update._gMarioStates) with (Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates) in Hs0; rewrite Sbm in Hs0; injection Hs0 as <-; exact L0.
  - assert (Hdm_tb : (prog_defmap interaction.prog) ! interaction._sInteractionHandlers = Some (Gvar interaction.v_sInteractionHandlers))
      by (vm_cast_no_check (eq_refl (Some (@Gvar fundef type interaction.v_sInteractionHandlers)))).
    destruct (linkorder_resolves_gvar_definite lp interaction.prog interaction._sInteractionHandlers interaction.v_sInteractionHandlers (jrb_70_LO_interaction lp H70) Hdm_tb eq_refl) as (bt' & St' & Hdef_t).
    rewrite Stbl in St'; injection St' as <-.
    assert (Hvi : Genv.find_var_info (Genv.globalenv (program_of_program lp)) b_tbl_int = Some interaction.v_sInteractionHandlers) by (unfold Genv.find_var_info; exact (eq_trans (f_equal (fun o => match o with Some (Gvar v) => Some v | _ => None end) Hdef_t) eq_refl)).
    destruct (Genv.init_mem_characterization _ _ Hvi Hinit) as (_ & _ & Hls & _); specialize (Hls eq_refl); intros k mask fid Hnth.
    pose proof (load_store_interact_pairs lp m_init b_tbl_int (length (gvar_init interaction.v_sInteractionHandlers)) (gvar_init interaction.v_sInteractionHandlers) 0 (Nat.le_refl _)) as Hlp.
    rewrite interact_pairs_eq_extract in Hlp.
    destruct (Hlp ltac:(intros m0 f0 Hin; destruct (interact_handlers_defined_sound _ interact_handlers_all_defined m0 f0 Hin) as [fn Efn];
                        destruct (linkorder_resolves_funct lp interaction.prog f0 fn (jrb_70_LO_interaction lp H70) Efn) as (bf & Hs & Hf); rewrite Genv.find_funct_find_funct_ptr in Hf; exists bf, fn; exact (conj Hs Hf))
                  interact_wf_true Hls k mask fid Hnth) as [Lm Hp]; exact (conj Lm Hp).
Qed.
Theorem full70_ro_preserves_gm_and_interact_table :
  forall lp b_save bm b_pool b_gm b_tbl_int b fd m vargs t m' vres,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm -> Genv.find_symbol (globalenv lp) interaction._sInteractionHandlers = Some b_tbl_int ->
    Genv.find_funct_ptr (globalenv lp) b = Some fd -> eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
    Mem.valid_block m b_gm -> spec_mem_no_blk b_gm m -> Forall (spec_val_no_blk b_gm) vargs ->
    Mem.valid_block m b_tbl_int -> spec_mem_no_blk b_tbl_int m -> Forall (spec_val_no_blk b_tbl_int) vargs ->
    Mem.load Mptr m b_gm 0 = Some (Vptr bm Ptrofs.zero) -> sInteractionHandlers_intact_70 lp m b_tbl_int ->
    Mem.valid_block m' b_gm /\ spec_mem_no_blk b_gm m' /\ Mem.load Mptr m' b_gm 0 = Some (Vptr bm Ptrofs.zero) /\
    Mem.valid_block m' b_tbl_int /\ spec_mem_no_blk b_tbl_int m' /\ sInteractionHandlers_intact_70 lp m' b_tbl_int.
Proof.
  intros lp b_save bm b_pool b_gm b_tbl_int b fd m vargs t m' vres H70 Habi Sgm Stbl Hff Hfc Vgm Ngm Fgm Vtb Ntb Ftb Lgm Htbl.
  destruct full70_ro4_static_checks as [Hpv Hst]; rewrite forallb_forall in Hst.
  destruct (op_full70_eval_funcall_preserves_ro_ptrvar lp b_save bm b_pool mario._gMarioState b_gm H70 Habi Sgm Hpv b fd m vargs t m' vres Hff Hfc Vgm Ngm Fgm) as (Vgm' & Ngm' & _ & Ugm).
  destruct (op_full70_eval_funcall_preserves_ro_table lp b_save bm b_pool interaction._sInteractionHandlers b_tbl_int H70 Habi Stbl (Hst _ ltac:(cbn; auto)) b fd m vargs t m' vres Hff Hfc Vtb Ntb Ftb) as (Vtb' & Ntb' & _ & Utb).
  refine (conj Vgm' (conj Ngm' (conj _ (conj Vtb' (conj Ntb' (sInteractionHandlers_intact_unchanged lp m m' b_tbl_int Utb Htbl)))))).
  eapply Mem.load_unchanged_on; [exact Ugm | intros; reflexivity | exact Lgm].
Qed.
(* 3. Shared `f_execute_mario_action` Prefix Step + `A1ActionRuntimeInv` *)
Definition s_exec_mario_post_ui : statement :=
  match fn_body mario.f_execute_mario_action with Ssequence _ (Ssequence (Ssequence _ (Ssequence _ (Sifthenelse _ (Ssequence _ (Ssequence _ (Ssequence _ x))) _))) _) => x | _ => Sskip end.
Lemma gm_eval_ptr : forall (ge : genv) b_gm bm le m v,
  Genv.find_symbol ge mario._gMarioState = Some b_gm -> Mem.load Mptr m b_gm 0 = Some (Vptr bm Ptrofs.zero) ->
  eval_expr ge empty_env le m (Evar mario._gMarioState (tptr (Tstruct mario._MarioState noattr))) v -> v = Vptr bm Ptrofs.zero.
Proof.
  intros ge b_gm bm le m v Sgm Lx Hev; inv Hev; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [rewrite PTree.gempty in *; discriminate |] end.
  match goal with Hs : Genv.find_symbol _ _ = _ |- _ => rewrite Sgm in Hs; inv Hs end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd;
    [match goal with Ha : access_mode _ = _, Hl : Mem.loadv _ _ _ = _ |- _ => cbn [access_mode] in Ha; inv Ha; cbn [Mem.loadv] in Hl; rewrite Ptrofs.unsigned_zero in Hl; congruence end
    |match goal with Ha : access_mode _ = _ |- _ => cbn [access_mode] in Ha; discriminate end | match goal with Ha : access_mode _ = _ |- _ => cbn [access_mode] in Ha; discriminate end] end.
Qed.
Lemma exec_1arg_gm_call : forall lp b_gm bm fid fn tid le m t le' m' out,
  Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm -> Mem.load Mptr m b_gm 0 = Some (Vptr bm Ptrofs.zero) -> resolves_lp lp fid (Internal fn) ->
  exec_stmt function_entry2 (globalenv lp) empty_env le m
    (Ssequence (Sset tid (Evar mario._gMarioState (tptr (Tstruct mario._MarioState noattr))))
      (Scall None (Evar fid (Tfunction [tptr (Tstruct mario._MarioState noattr)] tvoid cc_default)) [Etempvar tid (tptr (Tstruct mario._MarioState noattr))])) t le' m' out ->
  out = Out_normal /\ le' = PTree.set tid (Vptr bm Ptrofs.zero) le /\ exists vr, eval_funcall function_entry2 (globalenv lp) m (Internal fn) [Vptr bm Ptrofs.zero] t m' vr.
Proof.
  intros lp b_gm bm fid fn tid le m t le' m' out Sgm Lgm [bf [Hs Hf]] Hx.
  inv Hx; [| exfalso; match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end].
  match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end;
    match goal with He : eval_expr _ _ _ _ (Evar mario._gMarioState _) _ |- _ => pose proof (gm_eval_ptr _ _ _ _ _ _ Sgm Lgm He) as ->; clear He end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc end;
    match goal with Hcf : classify_fun _ = _ |- _ => cbn [typeof classify_fun] in Hcf; inv Hcf end.
  match goal with H : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv H end;
    match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [rewrite PTree.gempty in *; discriminate |] end.
  match goal with H : Genv.find_symbol _ fid = Some _ |- _ => rewrite Hs in H; inv H end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (match goal with Ha : access_mode _ = _ |- _ => cbn [typeof access_mode] in Ha; discriminate end); try (match goal with H : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv H end) end.
  match goal with H : Genv.find_funct _ _ = Some _ |- _ => rewrite Hf in H; inv H end; repeat match goal with Hal : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hal end.
  match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply eval_temp_eq in He; rewrite PTree.gss in He; inv He end.
  match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast, classify_cast in Hsc; cbn in Hsc; rewrite ?(eq_refl : Archi.ptr64 = false) in Hsc; cbn in Hsc; inv Hsc end.
  match goal with Hfc : eval_funcall _ _ _ (Internal fn) _ _ _ ?vr |- _ => rewrite E0_left; repeat split; try reflexivity; exists vr; exact Hfc end.
Qed.
Theorem exec_mario_action_prefix_70 :
  forall lp b_gm bm bmobj_p omobj b_body o_body v_arg act0 m_in t m' vres,
    jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Mem.load Mptr m_in b_gm 0 = Some (Vptr bm Ptrofs.zero) -> Mem.load Mint32 m_in bm 12 = Some (Vint act0) -> act0 <> Int.zero ->
    Mem.load Mptr m_in bm 136 = Some (Vptr bmobj_p omobj) -> Ptrofs.unsigned omobj + 312 <= Ptrofs.modulus -> Mem.load Mptr m_in bm 152 = Some (Vptr b_body o_body) ->
    b_gm <> bmobj_p -> b_gm <> b_body -> bm <> bmobj_p -> bm <> b_body -> b_body <> bmobj_p ->
    eval_funcall function_entry2 (globalenv lp) m_in (Internal mario.f_execute_mario_action) [v_arg] t m' vres ->
    exists m2 m3 t_ui vr_ui t_rst le_u le_f out_f,
      Mem.unchanged_on (fun b ofs => b <> b_body /\ (b <> bmobj_p \/ ofs < Ptrofs.unsigned omobj + 2 \/ Ptrofs.unsigned omobj + 4 <= ofs) /\ (b <> bm \/ ofs < 4 \/ 8 <= ofs)) m_in m2 /\
      eval_funcall function_entry2 (globalenv lp) m2 (Internal mario.f_update_mario_inputs) [Vptr bm Ptrofs.zero] t_ui m3 vr_ui /\
      exec_stmt function_entry2 (globalenv lp) empty_env le_u m3 s_exec_mario_post_ui t_rst le_f m' out_f /\
      le_u ! mario._inLoop = Some (Vint (Int.repr 1)) /\ (out_f = Out_normal \/ outcome_result_value out_f tint vres m').
Proof.
  intros lp b_gm bm bmobj_p omobj b_body o_body v_arg act0 m_in t m' vres H70 Sgm Lgm Lact0 Hnz0 Lmobj Hom Lbody Hgm_o Hgm_b Hbm_o Hbm_b Hbo Hfc.
  assert (Hmax : Ptrofs.max_unsigned = 4294967295) by (vm_compute; reflexivity); assert (Hmod : Ptrofs.modulus = 4294967296) by (vm_compute; reflexivity).
  pose proof (jrb_70_LO_mario lp H70) as LO; destruct (jrb_70_mario_action_offsets lp H70) as (Hfo_act & _ & _ & _ & _ & Hfo_mo & _); destruct (jrb_70_obj_gfx_flags_offsets lp H70) as (Hfo_hdr & Hfo_gfx & Hfo_nod & Hfo_gfl).
  assert (Hres_rb : resolves_lp lp mario._mario_reset_bodystate (Internal mario.f_mario_reset_bodystate)) by (eapply linkorder_resolves_funct; [exact LO | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal mario.f_mario_reset_bodystate))))]).
  assert (Hres_ui : resolves_lp lp mario._update_mario_inputs (Internal mario.f_update_mario_inputs)) by (eapply linkorder_resolves_funct; [exact LO | vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal mario.f_update_mario_inputs))))]).
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  assert (Hvars : fn_vars mario.f_execute_mario_action = []) by (vm_compute; reflexivity); rewrite Hvars in *.
  match goal with Hal : alloc_variables _ _ _ [] ?ev ?mv |- _ => inversion Hal; subst ev mv; clear Hal end.
  cbn [blocks_of_env] in *; match goal with Hf : Mem.free_list ?m2_v _ = Some _ |- _ => cbn in Hf; inversion Hf; subst m2_v; clear Hf end.
  set (s_gfx := match fn_body mario.f_execute_mario_action with Ssequence _ (Ssequence (Ssequence _ (Ssequence _ (Sifthenelse _ (Ssequence x _) _))) _) => x | _ => Sskip end).
  set (s_rb  := match fn_body mario.f_execute_mario_action with Ssequence _ (Ssequence (Ssequence _ (Ssequence _ (Sifthenelse _ (Ssequence _ (Ssequence x _)) _))) _) => x | _ => Sskip end).
  set (s_ui  := match fn_body mario.f_execute_mario_action with Ssequence _ (Ssequence (Ssequence _ (Ssequence _ (Sifthenelse _ (Ssequence _ (Ssequence _ (Ssequence x _))) _))) _) => x | _ => Sskip end).
  assert (Hbody : fn_body mario.f_execute_mario_action =
    Ssequence (Sset mario._inLoop (Econst_int (Int.repr 1) tint)) (Ssequence (Ssequence (Sset mario._t'8 (Evar mario._gMarioState (tptr (Tstruct mario._MarioState noattr))))
      (Ssequence (Sset mario._t'9 (Efield (Ederef (Etempvar mario._t'8 (tptr (Tstruct mario._MarioState noattr))) (Tstruct mario._MarioState noattr)) mario._action tuint))
        (Sifthenelse (Etempvar mario._t'9 tuint) (Ssequence s_gfx (Ssequence s_rb (Ssequence s_ui s_exec_mario_post_ui))) Sskip))) (Sreturn (Some (Econst_int (Int.repr 0) tint))))) by (vm_cast_no_check (eq_refl (fn_body mario.f_execute_mario_action))).
  match goal with Hex : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => rewrite Hbody in Hex; inv Hex end; [| exfalso; match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end].
  match goal with H : exec_stmt _ _ _ _ _ (Sset mario._inLoop _) _ _ _ _ |- _ => inv H end; match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end] end.
  assert (Hthen_ex : exists le_i t_i le_f out_f, exec_stmt function_entry2 (globalenv lp) empty_env le_i m1 (Ssequence s_gfx (Ssequence s_rb (Ssequence s_ui s_exec_mario_post_ui))) t_i le_f m' out_f /\ le_i ! mario._inLoop = Some (Vint (Int.repr 1)) /\ (out_f = Out_normal \/ outcome_result_value out_f tint vres m')).
  { match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset mario._t'8 _) _) (Sreturn _)) _ _ _ _ |- _ => inv Hq; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end |] end;
    match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'8 _) _) _ _ _ _ |- _ => inv Hq; [| exfalso; match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end] end;
    match goal with H : exec_stmt _ _ _ _ _ (Sset mario._t'8 _) _ _ _ _ |- _ => inv H end;
    match goal with Hev : eval_expr _ _ _ _ (Evar mario._gMarioState _) _ |- _ => pose proof (gm_eval_ptr _ _ _ _ _ _ Sgm Lgm Hev) as ->; clear Hev end;
    match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'9 _) _) _ _ _ _ |- _ => inv Hq; [| exfalso; match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end] end;
    match goal with H : exec_stmt _ _ _ _ _ (Sset mario._t'9 _) _ _ _ _ |- _ => inv H end;
    (match goal with Hev : eval_expr _ _ _ _ (Efield _ mario._action _) _ |- _ => inv Hev; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (eval_field_deref_temp_addr _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(rewrite PTree.gss; reflexivity) Hfo_act Hl) as (-> & -> & ->); clear Hl end;
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; [match goal with Ha : access_mode _ = _, Hl : Mem.loadv _ _ _ = _ |- _ => cbn [access_mode] in Ha; inv Ha; cbn [Mem.loadv] in Hl; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Hl by (rewrite Hmax; lia); rewrite Lact0 in Hl; inv Hl end | match goal with Ha : access_mode _ = _ |- _ => cbn [access_mode] in Ha; discriminate end | match goal with Ha : access_mode _ = _ |- _ => cbn [access_mode] in Ha; discriminate end] end end);
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end;
    match goal with Hev : eval_expr _ _ _ _ (Etempvar mario._t'9 _) _ |- _ => apply eval_temp_eq in Hev; rewrite PTree.gss in Hev; inv Hev end;
    match goal with Hb : bool_val (Vint act0) _ _ = Some _ |- _ => cbn [typeof bool_val] in Hb; inv Hb; assert (Hnz : Int.eq act0 Int.zero = false) by (destruct (Int.eq act0 Int.zero) eqn:E; [apply Int.same_if_eq in E; exfalso; exact (Hnz0 E) | reflexivity]); rewrite Hnz in *; cbn [negb] in * end;
    match goal with Ht : exec_stmt _ _ _ ?le_i _ (Ssequence s_gfx _) ?t_i ?le_f ?mf ?of |- _ => exists le_i, t_i, le_f, of; split; [exact Ht | split; [rewrite PTree.gso by (intro E; discriminate E); rewrite PTree.gso by (intro E; discriminate E); rewrite PTree.gss; reflexivity | try (left; reflexivity); right; assumption]] end. }
  destruct Hthen_ex as (le_i & t_i & le_f & out_f & Hthen & Hloop_i & Hout_ok).
  assert (Hout_nr : forall st le0 t0 l0 m0 oo, exec_stmt function_entry2 (globalenv lp) empty_env le0 m0 st t0 l0 m' oo -> stmt_has_no_return st = true -> oo <> Out_normal -> (oo = Out_normal \/ outcome_result_value oo tint vres m') -> False)
    by (intros st le0 t0 l0 m0 oo Hx Hnr Hne [-> | Ho]; [exact (Hne eq_refl) | destruct oo; cbn [outcome_result_value] in Ho; try contradiction; exact (exec_stmt_no_return _ _ _ _ _ _ _ _ _ Hx Hnr _ eq_refl)]).
  inv Hthen; [| exfalso; eapply Hout_nr; [eassumption | vm_cast_no_check (eq_refl true) | assumption | exact Hout_ok]].
  match goal with Hgfx : exec_stmt _ _ _ _ _ s_gfx _ ?le1 ?m2 Out_normal |- _ =>
    assert (Hu1 : Mem.unchanged_on (fun b ofs => b <> bmobj_p \/ ofs < Ptrofs.unsigned omobj + 2 \/ Ptrofs.unsigned omobj + 4 <= ofs) m1 m2 /\ le1 ! mario._inLoop = Some (Vint (Int.repr 1))) end.
  { split; [| eapply exec_stmt_preserves_temp_gen; [eassumption | vm_cast_no_check (eq_refl true) | exact Hloop_i]].
    match goal with Hgfx : exec_stmt _ _ _ _ _ s_gfx _ _ _ Out_normal |- _ => unfold s_gfx in Hgfx; cbn [fn_body mario.f_execute_mario_action] in Hgfx end.
    Ltac ssetA := match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => inv H; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
    ssetA; match goal with H : exec_stmt _ _ _ _ _ (Sset mario._t'44 _) _ _ _ _ |- _ => inv H end; match goal with Hev : eval_expr _ _ _ _ (Evar mario._gMarioState _) _ |- _ => pose proof (gm_eval_ptr _ _ _ _ _ _ Sgm Lgm Hev) as ->; clear Hev end;
    ssetA; match goal with H : exec_stmt _ _ _ _ _ (Sset mario._t'45 _) _ _ _ _ |- _ => inv H end;
    match goal with Hev : eval_expr _ _ _ _ (Efield _ mario._marioObj _) _ |- _ => inv Hev; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (eval_field_deref_temp_addr _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(rewrite PTree.gss; reflexivity) Hfo_mo Hl) as (-> & -> & ->); clear Hl end end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; [match goal with Ha : access_mode _ = _, Hl : Mem.loadv _ _ _ = _ |- _ => cbn [access_mode] in Ha; inv Ha; cbn [Mem.loadv] in Hl; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Hl by (rewrite Hmax; lia); rewrite Lmobj in Hl; inv Hl end | match goal with Ha : access_mode _ = _ |- _ => cbn [access_mode] in Ha; discriminate end | match goal with Ha : access_mode _ = _ |- _ => cbn [access_mode] in Ha; discriminate end] end;
    ssetA; ssetA; ssetA; repeat match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end; match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end;
    match goal with Hlv : eval_lvalue _ _ ?le_a _ (Efield _ mario._flags _) _ _ _ |- _ =>
      assert (Ht45 : le_a ! mario._t'45 = Some (Vptr bmobj_p omobj)) by (rewrite PTree.gso by (intro E; discriminate E); rewrite PTree.gso by (intro E; discriminate E); rewrite PTree.gso by (intro E; discriminate E); rewrite PTree.gss; reflexivity);
      destruct (eval_lvalue_obj_gfx_flags_addr _ _ _ _ mario._t'45 bmobj_p omobj _ _ _ Ht45 Hfo_hdr Hfo_gfx Hfo_nod Hfo_gfl Hlv) as (-> & -> & ->); clear Hlv end;
    match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => cbn [typeof] in Hal; inv Hal; [match goal with H : access_mode tshort = By_value _ |- _ => cbn [access_mode] in H; inv H end | match goal with H : access_mode tshort = By_copy |- _ => cbn [access_mode] in H; discriminate end] end;
    match goal with Hst : Mem.storev Mint16signed _ _ _ = Some _ |- _ => cbn [Mem.storev] in Hst; eapply Mem.store_unchanged_on; [exact Hst | intros i Hi Hc; pose proof (Ptrofs.unsigned_range omobj);
      rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr 2), Ptrofs.unsigned_repr in Hi by (rewrite Hmax in *; rewrite Hmod in *; lia); destruct Hc as [Hne | [Hlo | Hhi]]; [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]] end. }
  destruct Hu1 as [Hu1 Hloop1]; match goal with Hgfx : exec_stmt _ _ _ _ _ s_gfx _ _ _ Out_normal |- _ => clear Hgfx end.
  match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence s_rb _) _ _ _ _ |- _ => inv Hq; [| exfalso; eapply Hout_nr; [eassumption | vm_cast_no_check (eq_refl true) | assumption | exact Hout_ok]] end.
  match goal with Hrb : exec_stmt _ _ _ ?le1a ?m1a s_rb _ ?le2 ?m2 Out_normal |- _ =>
    assert (Lgm1 : Mem.load Mptr m1a b_gm 0 = Some (Vptr bm Ptrofs.zero)) by (eapply Mem.load_unchanged_on; [exact Hu1 | intros; left; exact Hgm_o | exact Lgm]);
    unfold s_rb in Hrb; cbn [fn_body mario.f_execute_mario_action] in Hrb; destruct (exec_1arg_gm_call lp b_gm bm mario._mario_reset_bodystate mario.f_mario_reset_bodystate mario._t'43 _ _ _ _ _ _ Sgm Lgm1 Hres_rb Hrb) as (_ & -> & vr_rb & Hfc_rb);
    assert (Lbody1 : Mem.load Mptr m1a bm 152 = Some (Vptr b_body o_body)) by (eapply Mem.load_unchanged_on; [exact Hu1 | intros; left; exact Hbm_o | exact Lbody]);
    destruct (mario_reset_bodystate_exec_70 lp bm b_body o_body _ _ _ _ H70 Lbody1 (not_eq_sym Hbm_b) Hfc_rb) as (_ & _ & Hu_rb & _);
    assert (Hu2 : Mem.unchanged_on (fun b ofs => b <> b_body /\ (b <> bmobj_p \/ ofs < Ptrofs.unsigned omobj + 2 \/ Ptrofs.unsigned omobj + 4 <= ofs) /\ (b <> bm \/ ofs < 4 \/ 8 <= ofs)) m1 m2)
      by (eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu1 | intros bb oo (_ & Ho & _) _; exact Ho] | eapply Mem.unchanged_on_implies; [exact Hu_rb | intros bb oo (Hb & _ & Hm) _; exact (conj Hb Hm)]]);
    assert (Hloop2 : (PTree.set mario._t'43 (Vptr bm Ptrofs.zero) le1a) ! mario._inLoop = Some (Vint (Int.repr 1))) by (rewrite PTree.gso by (intro E; discriminate E); exact Hloop1) end.
  match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence s_ui _) _ _ _ _ |- _ => inv Hq; [| exfalso; eapply Hout_nr; [eassumption | vm_cast_no_check (eq_refl true) | assumption | exact Hout_ok]] end.
  lazymatch goal with Hui : exec_stmt _ _ _ ?le2a ?m2 s_ui ?tu ?le3 ?m3 Out_normal, Hrst : exec_stmt _ _ _ ?le3 ?m3 s_exec_mario_post_ui ?tr ?lf ?mf ?of |- _ =>
    assert (Lgm2 : Mem.load Mptr m2 b_gm 0 = Some (Vptr bm Ptrofs.zero)) by (eapply Mem.load_unchanged_on; [exact Hu2 | intros i Hi; repeat split; [exact Hgm_b | left; exact Hgm_o | right; left; unfold Mptr in Hi; replace Archi.ptr64 with false in Hi by reflexivity; cbn [size_chunk] in Hi; lia] | exact Lgm]);
    unfold s_ui in Hui; cbn [fn_body mario.f_execute_mario_action] in Hui; destruct (exec_1arg_gm_call lp b_gm bm mario._update_mario_inputs mario.f_update_mario_inputs mario._t'42 _ _ _ _ _ _ Sgm Lgm2 Hres_ui Hui) as (_ & -> & vr_ui & Hfc_ui);
    exists m2, m3, tu, vr_ui, tr, (PTree.set mario._t'42 (Vptr bm Ptrofs.zero) le2a), lf, of;
    refine (conj Hu2 (conj Hfc_ui (conj Hrst (conj _ Hout_ok)))); rewrite PTree.gso by (intro E; discriminate E); exact Hloop2 end.
Qed.
Definition A1ActiveInvExt (b_crs b_area bm b_ctrl b_save b_pool : block) (m : mem) : Prop :=
  Mem.load Mint16signed m b_crs 0 = Some (Vint (Int.repr 3)) -> Mem.load Mint16signed m b_area 0 = Some (Vint (Int.repr 1)) ->
  (exists act, Mem.load Mint32 m bm 12 = Some (Vint act) /\ R_noA_JRB_ext act) /\
  (exists py, Mem.load Mfloat32 m bm 64 = Some (Vsingle py) /\ Float32.cmp Clt py (Float32.of_int (Int.repr (-11100))) = false) /\
  (exists bmobj_p omobj istat, Mem.load Mptr m bm 136 = Some (Vptr bmobj_p omobj) /\ bmobj_p = b_pool /\ bmobj_p <> bm /\ bmobj_p <> b_ctrl /\ bmobj_p <> b_save /\ Mem.load Mint32 m bmobj_p (Ptrofs.unsigned omobj + 308) = Some (Vint istat) /\ Int.and istat (Int.repr 19) = Int.zero) /\
  (exists s : OpUnified0xAInvariant.JRBUnifiedState, OpUnified0xAInvariant.us_mem s = m /\ (forall fi cp, 0 <= fi < 4 -> 0 <= cp < 2 -> OpUnified0xAInvariant.jrb_state_in_mem bm b_save (112 * fi + 56 * cp + 14) s /\ R_noA_JRB_ext (OpUnified0xAInvariant.us_action s) /\ OpUnified0xAInvariant.region_kinematic_invariant s)).
Record A1ActionRuntimeInv (lp : Clight.program) (b_gm bm b_save b_pool b_ctrl b_sfn b_crs b_lvl b_area b_camcoll b_env b_tbl_int : block) (omobj : ptrofs) (b_body : block) (o_body : ptrofs) (m : mem) : Prop := {
  ari_bounds : RawGlobalBoundsInv b_sfn b_crs b_lvl b_area b_camcoll bm b_ctrl m; ari_active : A1ActiveInvExt b_crs b_area bm b_ctrl b_save b_pool m;
  ari_gm_ptr : Mem.load Mptr m b_gm 0 = Some (Vptr bm Ptrofs.zero); ari_gm_hyg : Mem.valid_block m b_gm /\ spec_mem_no_blk b_gm m;
  ari_tbl_int : sInteractionHandlers_intact_70 lp m b_tbl_int; ari_tbl_hyg : Mem.valid_block m b_tbl_int /\ spec_mem_no_blk b_tbl_int m;
  ari_flags_cap : exists fl, Mem.load Mint32 m bm 4 = Some (Vint fl) /\ Int.and fl (Int.repr MARIO_SPECIAL_CAP_MASK_Z) = Int.zero;
  ari_prev_act : exists prev, Mem.load Mint32 m bm 16 = Some (Vint prev) /\ R_noA_JRB_ext prev; ari_quicksand : Mem.load Mfloat32 m bm 192 = Some (Vsingle Float32.zero);
  ari_mobj_ptr : Mem.load Mptr m bm 136 = Some (Vptr b_pool omobj) /\ Ptrofs.unsigned omobj + 312 <= Ptrofs.modulus; ari_body_ptr : Mem.load Mptr m bm 152 = Some (Vptr b_body o_body);
  ari_env_nogas : env_regions_no_poison_gas m b_env; ari_env_disj : forall b_er o_er, Mem.load Mptr m b_env 0 = Some (Vptr b_er o_er) -> b_er <> bm /\ b_er <> b_pool /\ b_er <> b_body;
  ari_blk_sep : (forall b, In b [b_gm; bm; b_ctrl; b_sfn; b_crs; b_lvl; b_area; b_camcoll; b_save; b_env; b_tbl_int] -> b <> b_pool /\ b <> b_body) /\ b_body <> b_pool;
  ari_obj_inv : OpJRBArea1ObjectInventoryCertificate }.
Definition A1UpdateMarioInputs0xAHyp (lp : Clight.program) (b_sfn b_crs b_lvl b_area b_camcoll bm b_ctrl b_save b_pool : block) : Prop :=
  forall m_in m' t vres bd bp,
    Mem.load Mint16unsigned m_in b_ctrl 16 = Some (Vint bd) -> Mem.load Mint16unsigned m_in b_ctrl 18 = Some (Vint bp) -> Int.and bd (Int.repr 32768) = Int.zero -> Int.and bp (Int.repr 32768) = Int.zero ->
    Mem.load Mint16signed m_in b_crs 0 = Some (Vint (Int.repr 3)) -> Mem.load Mint16signed m_in b_area 0 = Some (Vint (Int.repr 1)) ->
    (exists b_env, Genv.find_symbol (globalenv lp) surface_collision._gEnvironmentRegions = Some b_env /\ env_regions_no_poison_gas m_in b_env /\ (forall b_er o_er, Mem.load Mptr m_in b_env 0 = Some (Vptr b_er o_er) -> b_er <> bm)) ->
    RawGlobalBoundsInv b_sfn b_crs b_lvl b_area b_camcoll bm b_ctrl m_in -> A1ActiveInvExt b_crs b_area bm b_ctrl b_save b_pool m_in ->
    eval_funcall function_entry2 (globalenv lp) m_in (Internal mario.f_update_mario_inputs) [Vptr bm Ptrofs.zero] t m' vres ->
    exists inp, Mem.load Mint16unsigned m' bm 2 = Some (Vint inp) /\ Int.and inp (Int.repr 130) = Int.zero /\ Int.and inp (Int.repr 1280) = Int.zero.
(* 4. Discharging `ActionTreeLeafSafe` & Closed 70-TU `#5` Theorem *)
Record A1DynamicLeafSeam (lp : Clight.program) (bm b_tbl_int : block) (inp : int) : Prop := {
  adls_non_ms_assign : forall e le m a1 a2 loc ofs bf v2 v m',
    is_ms_action_field_lhs a1 = false -> eval_lvalue (globalenv lp) e le m a1 loc ofs bf -> eval_expr (globalenv lp) e le m a2 v2 -> sem_cast v2 (typeof a2) (typeof a1) m = Some v -> assign_loc (globalenv lp) (typeof a1) m loc ofs bf v m' ->
    (match a1 with Efield (Ederef p (Tstruct s _)) fld ty_f => ~ (s = mario._MarioState /\ fld <> mario._action /\ (forall o, eval_expr (globalenv lp) e le m p (Vptr bm o) -> o = Ptrofs.zero) /\ exists co, (genv_cenv (globalenv lp)) ! s = Some co /\ field_type fld (co_members co) = OK ty_f) | _ => True end) ->
    loc <> bm \/ Ptrofs.unsigned ofs + sizeof (globalenv lp) (typeof a1) <= 12 \/ 16 <= Ptrofs.unsigned ofs;
  adls_action_assign : forall e le m a1 a2 loc ofs bf v2 v m',
    is_ms_action_field_lhs a1 = true -> eval_lvalue (globalenv lp) e le m a1 loc ofs bf -> eval_expr (globalenv lp) e le m a2 v2 -> sem_cast v2 (typeof a2) (typeof a1) m = Some v -> assign_loc (globalenv lp) (typeof a1) m loc ofs bf v m' ->
    (loc = bm /\ bf = Full /\ ofs = Ptrofs.repr 12) \/ loc <> bm \/ Ptrofs.unsigned ofs + 4 <= 12 \/ 16 <= Ptrofs.unsigned ofs;
  adls_no_init_or_bad_ext : forall e le m (optid : option ident) a al tyargs tyres cconv vf vargs f,
    classify_fun (typeof a) = fun_case_f tyargs tyres cconv -> eval_expr (globalenv lp) e le m a vf -> eval_exprlist (globalenv lp) e le m al tyargs vargs -> Genv.find_funct (globalenv lp) vf = Some f ->
    f <> Internal mario.f_init_mario /\ f <> Internal mario.f_init_mario_from_save_file /\ (forall ef ta tr cc, f = External ef ta tr cc -> exists nm sg, ef = EF_external nm sg);
  adls_ext_buf_disj : forall nm sg vargs m t vres m', external_call (EF_external nm sg) (globalenv lp) vargs m t vres m' ->
    (nm = "bzero"%string -> exists bd od len, vargs = [Vptr bd od; Vint len] /\ (bd <> bm \/ 16 <= Ptrofs.unsigned od \/ Ptrofs.unsigned od + Int.unsigned len <= 12)) /\
    (nm = "bcopy"%string -> exists bs os bd od len, vargs = [Vptr bs os; Vptr bd od; Vint len] /\ (bd <> bm \/ 16 <= Ptrofs.unsigned od \/ Ptrofs.unsigned od + Int.unsigned len <= 12)) /\
    (nm = "osEepromLongRead"%string -> exists mq addr bd od nb, vargs = [mq; Vint addr; Vptr bd od; Vint nb] /\ bd <> bm);
  adls_setter_target : forall e le m optid a al tyargs tyres cconv vf vargs,
    classify_fun (typeof a) = fun_case_f tyargs tyres cconv -> eval_expr (globalenv lp) e le m a vf -> eval_exprlist (globalenv lp) e le m al tyargs vargs -> Genv.find_funct (globalenv lp) vf = Some (Internal mario.f_set_mario_action) ->
    Raw0xAHandlerCtx inp lp bm Ptrofs.zero e le m optid a al vargs \/ (exists a0 argv, vargs = [Vptr bm Ptrofs.zero; Vint a0; argv] /\ (is_R_noA_closed_Z (Int.unsigned a0) = true \/ a0 = Int.repr c_ACT_PICKING_UP_Z)) }.
Theorem a1_dynamic_seam_discharges_action_tree_leaf_safe :
  forall lp bm b_tbl_int inp, jrb_linked_full_70 lp -> A1DynamicLeafSeam lp bm b_tbl_int inp -> ActionTreeLeafSafe true lp bm inp.
Proof.
  intros lp bm b_tbl_int inp H70 Hd; constructor; try exact (adls_action_assign _ _ _ _ Hd); try exact (adls_no_init_or_bad_ext _ _ _ _ Hd); try exact (adls_ext_buf_disj _ _ _ _ Hd).
  - intros e le m a1 a2 loc ofs bf v2 v m' Hf Hlv Hev Hsc Hal.
    destruct a1 eqn:Ea1; try (eapply adls_non_ms_assign; try eassumption; exact I).
    destruct e0 eqn:Ee0; try (eapply adls_non_ms_assign; try eassumption; exact I).
    destruct t0 eqn:Et0; try (eapply adls_non_ms_assign; try eassumption; exact I).
    destruct (Pos.eqb i0 mario._MarioState) eqn:Es; [apply Pos.eqb_eq in Es; subst i0 | apply Pos.eqb_neq in Es; eapply adls_non_ms_assign; try eassumption; intros [H1 _]; exact (Es H1)].
    destruct (Pos.eqb i mario._action) eqn:Ef; [apply Pos.eqb_eq in Ef; subst i; eapply adls_non_ms_assign; try eassumption; intros [_ [H2 _]]; exact (H2 eq_refl) | apply Pos.eqb_neq in Ef].
    pose proof Hlv as Hlv0; inv Hlv; [| cbn [typeof] in *; discriminate]; lazymatch goal with Ht : typeof (Ederef _ _) = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end.
    lazymatch goal with H1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv H1; lazymatch goal with Hd1 : deref_loc _ _ _ _ _ _ |- _ => inv Hd1; [cbn [typeof access_mode] in *; discriminate | cbn [typeof access_mode] in *; discriminate | | match goal with Hlb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hlb end] end end;
      lazymatch goal with H2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv H2 end.
    destruct (peq loc bm) as [-> | Hne]; [| left; exact Hne]; destruct (Ptrofs.eq_dec ofs0 Ptrofs.zero) as [-> | Ho_ne].
    + lazymatch goal with Hc : (genv_cenv _) ! _ = Some ?co, Hfo : field_offset _ _ _ = OK (?d, _) |- _ =>
        destruct (field_type i (co_members co)) as [ty0|] eqn:Hft;
        [destruct (type_eq ty0 t) as [-> | Hty_ne];
         [destruct (jrb_full70_mario_non_action_field_disj lp i t co d bf H70 Ef Hc Hfo Hft) as [Hrng Hdj];
          rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); cbn [typeof]; right; exact Hdj
         |eapply (adls_non_ms_assign _ _ _ _ Hd _ _ _ _ _ _ _ _ _ _ _ Hf Hlv0 Hev Hsc Hal); intros (_ & _ & _ & co' & Hc' & Hft'); rewrite Hc in Hc'; inv Hc'; rewrite Hft in Hft'; inv Hft'; exact (Hty_ne eq_refl)]
        |eapply (adls_non_ms_assign _ _ _ _ Hd _ _ _ _ _ _ _ _ _ _ _ Hf Hlv0 Hev Hsc Hal); intros (_ & _ & _ & co' & Hc' & Hft'); rewrite Hc in Hc'; inv Hc'; rewrite Hft in Hft'; discriminate] end.
    + eapply (adls_non_ms_assign _ _ _ _ Hd _ _ _ _ _ _ _ _ _ _ _ Hf Hlv0 Hev Hsc Hal); intros (_ & _ & H0 & _); lazymatch goal with Hp : eval_expr _ _ _ _ e1 (Vptr bm ofs0) |- _ => exact (Ho_ne (H0 ofs0 Hp)) end.
  - intros e le m optid a al tyargs tyres cconv vf vargs Hcf Hev Hal Hff.
    destruct (adls_setter_target _ _ _ _ Hd e le m optid a al tyargs tyres cconv vf vargs Hcf Hev Hal Hff) as [Hraw | (a0 & argv & Hv & Hc)];
      [left; exact Hraw | right; exists a0, argv; split; [exact Hv | destruct Hc as [H1 | H2]; [left; exact H1 | right; exact (conj eq_refl H2)]]].
Qed.
Local Ltac in_l := cbn [In]; repeat lazymatch goal with |- ?x = ?x \/ _ => left; reflexivity | |- _ \/ _ => right end.
Theorem op_top_execute_mario_action_70_a1_closed :
  forall lp b_gm bm b_save b_pool b_ctrl b_sfn b_crs b_lvl b_area b_camcoll b_env b_tbl_int omobj b_body o_body m_in m' t vres bd bp,
    jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm -> Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some bm ->
    Genv.find_symbol (globalenv lp) surface_collision._gEnvironmentRegions = Some b_env -> Genv.find_symbol (globalenv lp) interaction._sInteractionHandlers = Some b_tbl_int ->
    spec_extcall_abi_ok (globalenv lp) b_save bm b_pool -> A1UpdateMarioInputs0xAHyp lp b_sfn b_crs b_lvl b_area b_camcoll bm b_ctrl b_save b_pool ->
    Mem.load Mint16unsigned m_in b_ctrl 16 = Some (Vint bd) -> Mem.load Mint16unsigned m_in b_ctrl 18 = Some (Vint bp) -> Int.and bd (Int.repr 32768) = Int.zero -> Int.and bp (Int.repr 32768) = Int.zero ->
    Mem.load Mint16signed m_in b_crs 0 = Some (Vint (Int.repr 3)) -> Mem.load Mint16signed m_in b_area 0 = Some (Vint (Int.repr 1)) ->
    A1ActionRuntimeInv lp b_gm bm b_save b_pool b_ctrl b_sfn b_crs b_lvl b_area b_camcoll b_env b_tbl_int omobj b_body o_body m_in ->
    (forall inp, a_used_0xA_true inp = false -> jrb_no_poison_or_stomped inp -> A1DynamicLeafSeam lp bm b_tbl_int inp) ->
    eval_funcall function_entry2 (globalenv lp) m_in (Internal mario.f_execute_mario_action) [Vptr b_pool omobj] t m' vres ->
    (exists act', Mem.load Mint32 m' bm 12 = Some (Vint act') /\ R_noA_JRB_ext act') /\ Mem.load Mptr m' b_gm 0 = Some (Vptr bm Ptrofs.zero) /\ sInteractionHandlers_intact_70 lp m' b_tbl_int.
Proof.
  intros lp b_gm bm b_save b_pool b_ctrl b_sfn b_crs b_lvl b_area b_camcoll b_env b_tbl_int omobj b_body o_body m_in m' t vres bd bp
         H70 Sgm Sbm Senv Stbl Habi Hupd Lbd Lbp Hbd0 Hbp0 Lcrs Larea [Hbnd Ha1 Lgm [Vgm Ngm] Htbl [Vtb Ntb] _ _ _ [Lmobj Hom] Lbody Henv Her [Hsep Hbo] _] Hseam Hfc.
  destruct (linkorder_resolves_funct lp mario.prog mario._execute_mario_action mario.f_execute_mario_action (jrb_70_LO_mario lp H70) ltac:(vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal mario.f_execute_mario_action)))))) as (bf_em & _ & Hff_em).
  rewrite Genv.find_funct_find_funct_ptr in Hff_em.
  destruct (full70_ro_preserves_gm_and_interact_table lp b_save bm b_pool b_gm b_tbl_int bf_em _ m_in [Vptr b_pool omobj] t m' vres H70 Habi Sgm Stbl Hff_em Hfc
              Vgm Ngm ltac:(constructor; [cbn; exact (not_eq_sym (proj1 (Hsep b_gm ltac:(in_l)))) | constructor])
              Vtb Ntb ltac:(constructor; [cbn; exact (not_eq_sym (proj1 (Hsep b_tbl_int ltac:(in_l)))) | constructor]) Lgm Htbl) as (_ & _ & Lgm' & _ & _ & Htbl').
  split; [| exact (conj Lgm' Htbl')]; destruct (Ha1 Lcrs Larea) as ((act0 & Lact0 & Hact0) & _).
  destruct (exec_mario_action_prefix_70 lp b_gm bm b_pool omobj b_body o_body (Vptr b_pool omobj) act0 m_in t m' vres H70 Sgm Lgm Lact0 (R_noA_JRB_ext_nonzero act0 Hact0) Lmobj Hom Lbody
              (proj1 (Hsep b_gm ltac:(in_l))) (proj2 (Hsep b_gm ltac:(in_l))) (proj1 (Hsep bm ltac:(in_l))) (proj2 (Hsep bm ltac:(in_l))) Hbo Hfc) as (m2 & m3 & t_ui & vr_ui & t_r & le_u & le_f & out_f & Hu2 & Hfc_ui & Hrst & _ & _).
  assert (Hld_u : forall ch b o v, In b [b_gm; bm; b_ctrl; b_sfn; b_crs; b_lvl; b_area; b_camcoll; b_save; b_env; b_tbl_int] -> (b <> bm \/ o + size_chunk ch <= 4 \/ 8 <= o) -> Mem.load ch m_in b o = Some v -> Mem.load ch m2 b o = Some v)
    by (intros ch b o v Hin Hor Hld; eapply Mem.load_unchanged_on; [exact Hu2 | intros i Hi; pose proof (Hsep b Hin) as [A B]; repeat split; [exact B | left; exact A | destruct Hor as [H1 | [H2 | H3]]; [left; exact H1 | right; left; lia | right; right; lia]] | exact Hld]).
  assert (Henv2 : exists be, Genv.find_symbol (globalenv lp) surface_collision._gEnvironmentRegions = Some be /\ env_regions_no_poison_gas m2 be /\ (forall b_er o_er, Mem.load Mptr m2 be 0 = Some (Vptr b_er o_er) -> b_er <> bm))
    by (exists b_env; split; [exact Senv |]; destruct (unchanged_preserves_env_regions _ m_in m2 b_env Hu2 (fun o Ho => let '(conj A B) := Hsep b_env ltac:(in_l) in conj B (conj (or_introl A) (or_intror (or_introl (proj2 Ho)))))
      (fun b_er o_er o L => let '(conj E1 (conj E2 E3)) := Her b_er o_er L in conj E3 (conj (or_introl E2) (or_introl E1))) Henv) as [He2 Hr2]; split; [exact He2 | intros b_er o_er L2; exact (proj1 (Her b_er o_er (Hr2 b_er o_er L2)))]).
  assert (Hbnd2 : RawGlobalBoundsInv b_sfn b_crs b_lvl b_area b_camcoll bm b_ctrl m2) by
    (destruct Hbnd as ((sfn & L1 & H1) & (crs & lvl & L2 & L3 & H2 & H3) & L4 & Hctrl); split;
     [exists sfn; split; [apply Hld_u; [in_l | right; left; cbn; lia | exact L1] | exact H1] | split;
     [exists crs, lvl; split; [apply Hld_u; [in_l | right; left; cbn; lia | exact L2] | split; [apply Hld_u; [in_l | right; left; cbn; lia | exact L3] | exact (conj H2 H3)]] | split;
     [apply Hld_u; [in_l | right; left; cbn; lia | exact L4] | intros ai _ _; apply Hld_u; [in_l | right; right; lia | exact (Hctrl (Int.repr 1) Larea Lcrs)]]]]).
  assert (Ha12 : A1ActiveInvExt b_crs b_area bm b_ctrl b_save b_pool m2).
  { intros _ _; destruct (Ha1 Lcrs Larea) as ((a0 & La0 & Ha0) & (py & Lpy & Hpy) & (bp0 & op0 & ist & Lmo & Ebp & H1 & H2 & H3 & List & Hist) & (s & Hsm & Huni)); rewrite Lmo in Lmobj; injection Lmobj as -> ->; split;
      [exists a0; split; [apply Hld_u; [in_l | right; right; lia | exact La0] | exact Ha0] | split;
      [exists py; split; [apply Hld_u; [in_l | right; right; lia | exact Lpy] | exact Hpy] | split;
      [exists b_pool, omobj, ist; repeat split; try assumption; [apply Hld_u; [in_l | right; right; lia | exact Lmo] | eapply Mem.load_unchanged_on; [exact Hu2 | intros i Hi; repeat split; [exact (not_eq_sym Hbo) | right; right; cbn in Hi; lia | left; exact (not_eq_sym (proj1 (Hsep bm ltac:(in_l))))] | exact List]] |]]].
    exists (mkJRBUnifiedState m2 (us_action s) (us_px s) (us_py s) (us_pz s) (us_vx s) (us_vy s) (us_vz s) (us_fvel s) (us_region s) (us_geff s)); split; [reflexivity |].
    intros fi cp Hfi Hcp; destruct (Huni fi cp Hfi Hcp) as ((L12 & L60 & L64 & L68 & L72 & L76 & L80 & L84 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & sb & Lsb & Hsb) & HR & Hrg); rewrite Hsm in *.
    split; [unfold jrb_state_in_mem; cbn [us_mem us_action us_px us_py us_pz us_vx us_vy us_vz us_fvel];
      assert (Hl : forall ch b o v, In b [b_gm; bm; b_ctrl; b_sfn; b_crs; b_lvl; b_area; b_camcoll; b_save; b_env; b_tbl_int] -> 8 <= o -> Mem.load ch m_in b o = Some v -> Mem.load ch m2 b o = Some v) by (intros ch b o v Hi Ho; apply Hld_u; [exact Hi | right; right; exact Ho]);
      exact (conj (Hl _ bm 12 _ ltac:(in_l) ltac:(lia) L12) (conj (Hl _ bm 60 _ ltac:(in_l) ltac:(lia) L60) (conj (Hl _ bm 64 _ ltac:(in_l) ltac:(lia) L64) (conj (Hl _ bm 68 _ ltac:(in_l) ltac:(lia) L68) (conj (Hl _ bm 72 _ ltac:(in_l) ltac:(lia) L72) (conj (Hl _ bm 76 _ ltac:(in_l) ltac:(lia) L76) (conj (Hl _ bm 80 _ ltac:(in_l) ltac:(lia) L80) (conj (Hl _ bm 84 _ ltac:(in_l) ltac:(lia) L84) (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7 (ex_intro _ sb (conj (Hl _ b_save (112 * fi + 56 * cp + 14) _ ltac:(in_l) ltac:(lia) Lsb) Hsb))))))))))))))))) | exact (conj HR Hrg)]. }
  destruct (Hupd m2 m3 t_ui vr_ui bd bp (Hld_u Mint16unsigned b_ctrl 16 _ ltac:(in_l) ltac:(right; right; lia) Lbd) (Hld_u Mint16unsigned b_ctrl 18 _ ltac:(in_l) ltac:(right; right; lia) Lbp) Hbd0 Hbp0 (Hld_u Mint16signed b_crs 0 _ ltac:(in_l) ltac:(right; left; cbn; lia) Lcrs) (Hld_u Mint16signed b_area 0 _ ltac:(in_l) ltac:(right; left; cbn; lia) Larea) Henv2 Hbnd2 Ha12 Hfc_ui) as (inp & _ & H130 & H1280).
  assert (HnoA : a_used_0xA_true inp = false) by (unfold a_used_0xA_true; change TRUE_INPUT_0xA_MASK_Z with 130; rewrite H130, Int.eq_true; reflexivity).
  assert (Hhaz : jrb_no_poison_or_stomped inp) by (unfold jrb_no_poison_or_stomped; change (Z.lor TRUE_INPUT_IN_POISON_GAS TRUE_INPUT_STOMPED) with 1280; exact H1280).
  pose proof (raw_exec_70_preserves_P true lp b_save bm b_pool inp H70 Sbm Habi HnoA Hhaz (a1_dynamic_seam_discharges_action_tree_leaf_safe lp bm b_tbl_int inp H70 (Hseam inp HnoA Hhaz))) as [Hst Hcl].
  destruct (linkorder_resolves_funct lp mario.prog mario._update_mario_inputs mario.f_update_mario_inputs (jrb_70_LO_mario lp H70) ltac:(vm_cast_no_check (eq_refl (Some (@Gfun fundef type (Internal mario.f_update_mario_inputs)))))) as (b_ui & _ & Hff_ui).
  assert (Hm3 : ms_action_in_P true bm m3) by (eapply Hcl; [exact Hfc_ui | exact (find_funct_in_prog_ptr _ _ _ Hff_ui) | discriminate | discriminate | intros ? ? ? ? E; discriminate | intro E; discriminate | exists act0; split; [apply Hld_u; [in_l | right; right; lia | exact Lact0] | exact Hact0]]).
  exact (Hst empty_env le_u m3 s_exec_mario_post_ui t_r le_f m' out_f Hrst (fun _ _ _ H => ltac:(rewrite PTree.gempty in H; discriminate)) ltac:(vm_cast_no_check (eq_refl true)) ltac:(vm_cast_no_check (eq_refl true)) Hm3).
Qed.

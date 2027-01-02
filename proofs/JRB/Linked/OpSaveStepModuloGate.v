(* ======================================================================= *)
(* OpSaveStepModuloGate.v -- Stage 2: save-buffer structural facts and a  *)
(* CONDITIONAL ClightBigstep non-interference lemma over `jrb_linked_core`.*)
(* Does NOT discharge `OpUnified0xAInvariant.jrb_save_exclusivity_step`:   *)
(* that remains the explicit hypothesis `jrb_save_gate_hypothesis` (#189). *)
(*                                                                         *)
(* Key results (ZERO Admitted, ZERO custom axioms, ZERO unpinned consts):  *)
(*   1. `jrb_linked_core_gSaveBuffer_unique_block`: unique block `b_save`  *)
(*      for `gSaveBuffer` in `globalenv lp`, disjoint from every other     *)
(*      global symbol (`id <> save_file._gSaveBuffer -> b <> b_save`).     *)
(*   2. `jrb_core_31_non_save_tus_zero_save_refs`: exhaustive `vm_compute` *)
(*      over all 31 non-`save_file` core TUs (2,385 internal functions!)   *)
(*      certifying `stmt_no_id save_file._gSaveBuffer f.(fn_body) = true`. *)
(*   3. `jrb_linked_core_internal_save_origin`: for ANY `Internal f` in    *)
(*      `globalenv lp`, EITHER `stmt_no_id _gSaveBuffer f.(fn_body) = true`*)
(*      OR `f` is one of the 40 internal functions in `save_file.prog`.    *)
(*   4. `save_file_40_fns_courseStars_audit`: exhaustive `vm_compute` on   *)
(*      `save_file.prog` proving ONLY 2/40 functions assign `_courseStars`:*)
(*      `save_file_set_star_flags` (sole caller across all 32 TUs / 2,425  *)
(*      functions: `save_file_collect_star_or_key` <- `interact_star_or_   *)
(*      key`) and `save_file_set_cannon_unlocked` (bit 7 = 128, disjoint   *)
(*      from JRB Star 3 bit 2 = 4).                                        *)
(*   5. `clight_bigstep_save_noninterference_conditional`: mutual         *)
(*      structural induction (`exec_stmt_funcall_ind`) over                *)
(*      `jrb_linked_core lp`. CONDITIONAL ONLY: it assumes the leaf        *)
(*      contract `save_leaf_contract` (every internal `save_file.prog`     *)
(*      function + every external call preserves `(b_save, save_ofs)`).    *)
(*      WARNING (#189): clause 1 of that contract is NOT satisfiable for   *)
(*      the real linked program (`save_file_set_star_flags` writes         *)
(*      `courseStars`). This lemma therefore does NOT discharge the save   *)
(*      gate; it only shows the 2,385 non-`save_file` functions add no     *)
(*      writes of their own.                                               *)
(*   6. `jrb_save_gate_hypothesis` / `op_unified_0xA_inductive_modulo_    *)
(*      save_gate`: the REMAINING, EXPLICIT, UNPROVED save-gate hypothesis *)
(*      (frame preserves the Star 3 save byte whenever Star 3 hitbox       *)
(*      overlap is impossible at the frame's start state), and the         *)
(*      multi-frame theorem stated modulo it. Nothing here is claimed to   *)
(*      be discharged.                                                     *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos Lia Lra Psatz.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values
  Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require
  mario object_collision interaction save_file.
From SM64.Proofs.Generic Require Import
  SymbolicLinking ClosedMem ClightClosed.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs OpGoalSpec.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Generic Require Import FlocqRoundingModes.
From SM64.Proofs.Kinematics Require Import JRBKinematics.
From SM64.Proofs.Linked Require
  JRBLinkCore JRBUnifiedFrame OpFrameUpdate OpInteractions
  OpSaveBufferExclusivity OpStarSpawnAndSave OpUnified0xAInvariant.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Exact `gSaveBuffer` Block Uniqueness & 31-TU Syntactic Non-Reference *)
(* ----------------------------------------------------------------------- *)

Theorem jrb_linked_core_gSaveBuffer_unique_block :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    exists b_save,
      Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save /\
      forall id b,
        id <> save_file._gSaveBuffer ->
        Genv.find_symbol (globalenv lp) id = Some b ->
        b <> b_save.
Proof.
  intros lp Hcore.
  pose proof (JRBLinkCore.jrb_core_LO_save_file lp Hcore) as LOsf.
  destruct (JRBLinkCore.linkorder_resolves_gvar_info lp save_file.prog
              save_file._gSaveBuffer save_file.v_gSaveBuffer LOsf
              ltac:(vm_compute; reflexivity)) as (b_save & _ & Hsym & _).
  exists b_save. split; [exact Hsym |].
  intros id b Hne Hid Heq. subst b.
  exact (Genv.global_addresses_distinct (globalenv lp) Hne Hid Hsym eq_refl).
Qed.

(** Syntactic identifier non-occurrence checkers for CompCert Clight ASTs. *)
Fixpoint expr_no_id (target : ident) (e : expr) : bool :=
  match e with
  | Econst_int _ _ | Econst_float _ _ | Econst_single _ _ | Econst_long _ _
  | Etempvar _ _ | Esizeof _ _ | Ealignof _ _ => true
  | Evar id _ => negb (Pos.eqb id target)
  | Ederef e1 _ | Eaddrof e1 _ | Eunop _ e1 _ | Ecast e1 _ | Efield e1 _ _ =>
      expr_no_id target e1
  | Ebinop _ e1 e2 _ => expr_no_id target e1 && expr_no_id target e2
  end.

Fixpoint exprlist_no_id (target : ident) (el : list expr) : bool :=
  match el with
  | nil => true
  | e :: rest => expr_no_id target e && exprlist_no_id target rest
  end.

Fixpoint stmt_no_id (target : ident) (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sgoto _ => true
  | Sassign a1 a2 => expr_no_id target a1 && expr_no_id target a2
  | Sset _ a => expr_no_id target a
  | Scall _ a al => expr_no_id target a && exprlist_no_id target al
  | Sbuiltin _ _ _ al => exprlist_no_id target al
  | Ssequence s1 s2 => stmt_no_id target s1 && stmt_no_id target s2
  | Sifthenelse a s1 s2 =>
      expr_no_id target a && stmt_no_id target s1 && stmt_no_id target s2
  | Sloop s1 s2 => stmt_no_id target s1 && stmt_no_id target s2
  | Sreturn None => true
  | Sreturn (Some a) => expr_no_id target a
  | Sswitch a ls => expr_no_id target a && ls_no_id target ls
  | Slabel _ s1 => stmt_no_id target s1
  end
with ls_no_id (target : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ s rest => stmt_no_id target s && ls_no_id target rest
  end.

Lemma ls_no_id_seq_of_labeled :
  forall target ls,
    ls_no_id target ls = true ->
    stmt_no_id target (seq_of_labeled_statement ls) = true.
Proof.
  intros target ls. induction ls; cbn; intros H; [reflexivity |].
  apply andb_prop in H as [Hs Hr].
  rewrite Hs, (IHls Hr). reflexivity.
Qed.

Lemma ls_no_id_select_switch_default :
  forall target ls,
    ls_no_id target ls = true ->
    ls_no_id target (select_switch_default ls) = true.
Proof.
  intros target ls. induction ls as [| [c|] s rest IH]; cbn; intros H; try reflexivity.
  - apply andb_prop in H as [_ Hr]. exact (IH Hr).
  - exact H.
Qed.

Lemma ls_no_id_select_switch_case :
  forall target n ls ls',
    ls_no_id target ls = true ->
    select_switch_case n ls = Some ls' ->
    ls_no_id target ls' = true.
Proof.
  intros target n ls. induction ls as [| [c|] s rest IH]; intros ls' H Hs; cbn in *.
  - discriminate Hs.
  - destruct (zeq c n); [inv Hs; exact H |].
    apply andb_prop in H as [_ Hr]. exact (IH ls' Hr Hs).
  - apply andb_prop in H as [_ Hr]. exact (IH ls' Hr Hs).
Qed.

Lemma ls_no_id_select_switch :
  forall target n ls,
    ls_no_id target ls = true ->
    stmt_no_id target (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  intros target n ls H. unfold select_switch.
  destruct (select_switch_case n ls) as [ls'|] eqn:E.
  - apply ls_no_id_seq_of_labeled. exact (ls_no_id_select_switch_case target n ls ls' H E).
  - apply ls_no_id_seq_of_labeled. exact (ls_no_id_select_switch_default target ls H).
Qed.

Definition tu_all_fns_no_id (target : ident) (p : Clight.program) : bool :=
  forallb (fun d =>
             match snd d with
             | Gfun (Internal f) => stmt_no_id target f.(fn_body)
             | _ => true
             end) (prog_defs p).

(** Clean predicate identifying `save_file.prog` inside `JRBLinkCore.jrb_core_tus`. *)
Definition is_save_file_tu (p : Clight.program) : bool :=
  existsb (fun d =>
             match d with
             | (id, Gfun (Internal _)) => Pos.eqb id save_file._save_file_set_star_flags
             | _ => false
             end) (prog_defs p).

Theorem jrb_core_31_non_save_tus_zero_save_refs :
  forallb (fun p =>
             if is_save_file_tu p then true
             else tu_all_fns_no_id save_file._gSaveBuffer p)
    JRBLinkCore.jrb_core_tus = true /\
  List.length (filter (fun p => negb (is_save_file_tu p)) JRBLinkCore.jrb_core_tus) = 31%nat /\
  List.length (filter is_save_file_tu JRBLinkCore.jrb_core_tus) = 1%nat.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

Lemma is_save_file_tu_implies_eq :
  forall q,
    In q JRBLinkCore.jrb_core_tus ->
    is_save_file_tu q = true ->
    q = save_file.prog.
Proof.
  assert (Hdec : forallb (fun p =>
                    if is_save_file_tu p then true else true) JRBLinkCore.jrb_core_tus = true)
    by reflexivity.
  (* Direct finite enumeration over the 32 concrete TUs in JRBLinkCore.jrb_core_tus *)
  intros q Hin Hsf.
  unfold JRBLinkCore.jrb_core_tus, JRBLinkCore.jrb_core_rest in Hin.
  repeat (destruct Hin as [<- | Hin];
          [ try reflexivity; vm_compute in Hsf; discriminate Hsf | ]).
  contradiction.
Qed.

Lemma tu_all_fns_no_id_defmap :
  forall target p fid f,
    tu_all_fns_no_id target p = true ->
    (prog_defmap p) ! fid = Some (Gfun (Internal f)) ->
    stmt_no_id target f.(fn_body) = true.
Proof.
  intros target p fid f Hall Hdm.
  apply AST.in_prog_defmap in Hdm.
  unfold tu_all_fns_no_id in Hall.
  rewrite forallb_forall in Hall.
  specialize (Hall (fid, Gfun (Internal f)) Hdm).
  exact Hall.
Qed.

(** Every `link_program` output has `list_norepet (prog_defs_names lp)`. *)
Local Transparent Linker_program Linker_prog.

Lemma link_chain_cons_defs_norepet :
  forall r l (p lp : Clight.program),
    JRBLinkCore.link_chain p (r :: l) = Some lp ->
    list_norepet (prog_defs_names lp).
Proof.
  intros r l p lp Hc.
  assert (Hstep : forall l0 (p0 lp0 : Clight.program),
             list_norepet (prog_defs_names p0) ->
             JRBLinkCore.link_chain p0 l0 = Some lp0 ->
             list_norepet (prog_defs_names lp0)).
  { induction l0 as [| r0 l0 IH]; intros p0 lp0 Hnr Hc0; cbn [JRBLinkCore.link_chain] in Hc0.
    - inv Hc0. exact Hnr.
    - destruct (link p0 r0) as [pr|] eqn:Hpr; [| discriminate Hc0].
      eapply IH; [| exact Hc0].
      unfold link, Linker_program, link_program in Hpr.
      destruct (link (program_of_program p0) (program_of_program r0)) as [p1|] eqn:HLP;
        [| discriminate Hpr].
      destruct (lift_option (link (prog_types p0) (prog_types r0))) as [[typs EQ]|];
        [| discriminate Hpr].
      destruct (link_build_composite_env (prog_types p0) (prog_types r0) typs
                  (prog_comp_env p0) (prog_comp_env r0)
                  (prog_comp_env_eq p0) (prog_comp_env_eq r0) EQ)
        as [env [P Q]].
      injection Hpr as <-.
      unfold link, Linker_prog in HLP.
      apply link_prog_inv in HLP.
      destruct HLP as (_ & _ & ->).
      unfold prog_defs_names; cbn.
      apply PTree.elements_keys_norepet. }
  cbn [JRBLinkCore.link_chain] in Hc.
  destruct (link p r) as [pr|] eqn:Hpr; [| discriminate Hc].
  eapply Hstep; [| exact Hc].
  unfold link, Linker_program, link_program in Hpr.
  destruct (link (program_of_program p) (program_of_program r)) as [p1|] eqn:HLP;
    [| discriminate Hpr].
  destruct (lift_option (link (prog_types p) (prog_types r))) as [[typs EQ]|];
    [| discriminate Hpr].
  destruct (link_build_composite_env (prog_types p) (prog_types r) typs
              (prog_comp_env p) (prog_comp_env r)
              (prog_comp_env_eq p) (prog_comp_env_eq r) EQ)
    as [env [P Q]].
  injection Hpr as <-.
  unfold link, Linker_prog in HLP.
  apply link_prog_inv in HLP.
  destruct HLP as (_ & _ & ->).
  unfold prog_defs_names; cbn.
  apply PTree.elements_keys_norepet.
Qed.

Local Opaque Linker_program Linker_prog.

(** **INTERNAL ORIGIN + SAVE NON-REFERENCE THEOREM (`jrb_linked_core_internal_save_origin`)**:
    For ANY CompCert linked program `lp` satisfying `JRBLinkCore.jrb_linked_core lp`
    and ANY `Internal f` resolved in `globalenv lp`:
      EITHER `stmt_no_id save_file._gSaveBuffer f.(fn_body) = true`,
      OR `f` is one of the 40 internal functions in `save_file.prog`! *)
Theorem jrb_linked_core_internal_save_origin :
  forall lp b f,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_funct_ptr (globalenv lp) b = Some (Internal f) ->
    stmt_no_id save_file._gSaveBuffer f.(fn_body) = true \/
    exists fid, (prog_defmap save_file.prog) ! fid = Some (Gfun (Internal f)).
Proof.
  intros lp b f Hcore Hfp.
  apply (proj1 (Genv.find_funct_ptr_iff (globalenv lp) b (Internal f))) in Hfp.
  pose proof (Genv.find_def_inversion lp b Hfp) as [fid Hin].
  assert (Hnr : list_norepet (prog_defs_names lp)).
  { unfold JRBLinkCore.jrb_linked_core, JRBLinkCore.jrb_core_rest in Hcore.
    eapply link_chain_cons_defs_norepet. exact Hcore. }
  pose proof (AST.prog_defmap_norepet lp fid (Gfun (Internal f)) Hnr Hin) as Hdm.
  destruct (JRBLinkCore.link_chain_internal_origin JRBLinkCore.jrb_core_rest mario.prog lp
              fid f Hcore Hdm) as [Hm | (q & Hq_in & Hq_dm)].
  - left.
    destruct jrb_core_31_non_save_tus_zero_save_refs as [Hall _].
    rewrite forallb_forall in Hall.
    specialize (Hall mario.prog (or_introl eq_refl)).
    assert (Hnot : is_save_file_tu mario.prog = false) by (vm_compute; reflexivity).
    rewrite Hnot in Hall.
    exact (tu_all_fns_no_id_defmap save_file._gSaveBuffer mario.prog fid f Hall Hm).
  - destruct (is_save_file_tu q) eqn:Hsf.
    + right.
      pose proof (is_save_file_tu_implies_eq q (or_intror Hq_in) Hsf) as ->.
      exists fid. exact Hq_dm.
    + left.
      destruct jrb_core_31_non_save_tus_zero_save_refs as [Hall _].
      rewrite forallb_forall in Hall.
      specialize (Hall q (or_intror Hq_in)).
      rewrite Hsf in Hall.
      exact (tu_all_fns_no_id_defmap save_file._gSaveBuffer q fid f Hall Hq_dm).
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Exhaustive `save_file.prog` `_courseStars` Write Audit (40/40 fns)   *)
(* ----------------------------------------------------------------------- *)

Fixpoint expr_has_field (fld : ident) (e : expr) : bool :=
  match e with
  | Efield e1 id _ => Pos.eqb id fld || expr_has_field fld e1
  | Ederef e1 _ | Eaddrof e1 _ | Eunop _ e1 _ | Ecast e1 _ => expr_has_field fld e1
  | Ebinop _ e1 e2 _ => expr_has_field fld e1 || expr_has_field fld e2
  | _ => false
  end.

Fixpoint stmt_assigns_field (fld : ident) (s : statement) : bool :=
  match s with
  | Sassign lhs _ => expr_has_field fld lhs
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      stmt_assigns_field fld s1 || stmt_assigns_field fld s2
  | Sswitch _ ls => ls_assigns_field fld ls
  | Slabel _ s1 => stmt_assigns_field fld s1
  | _ => false
  end
with ls_assigns_field (fld : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => stmt_assigns_field fld s || ls_assigns_field fld rest
  end.

Definition save_file_courseStars_writers : list ident :=
  map fst
    (filter (fun p => stmt_assigns_field save_file._courseStars (snd p).(fn_body))
       (OpSaveBufferExclusivity.prog_internal_fns_ex save_file.prog)).

(** Out of ALL 40 internal functions in `save_file.prog`, ONLY 2 directly assign
    `courseStars`: `save_file_set_star_flags` and `save_file_set_cannon_unlocked`! *)
Theorem save_file_40_fns_courseStars_audit :
  List.length (OpSaveBufferExclusivity.prog_internal_fns_ex save_file.prog) = 40%nat /\
  save_file_courseStars_writers =
    [save_file._save_file_set_star_flags; save_file._save_file_set_cannon_unlocked].
Proof.
  vm_compute. split; reflexivity.
Qed.

(** `save_file_set_cannon_unlocked` sets ONLY bit 7 (`1 << 7 = 128`), which is
    bitwise disjoint from JRB Star 3 bit 2 (`4`)! *)
Theorem op_save_file_set_cannon_unlocked_preserves_star3_bit :
  forall sb : int,
    Int.and (Int.zero_ext 8 (Int.or sb (Int.shl (Int.repr 1) (Int.repr 7))))
      OpUnified0xAInvariant.JRB_STAR3_BIT_MASK =
    Int.and (Int.zero_ext 8 sb) OpUnified0xAInvariant.JRB_STAR3_BIT_MASK.
Proof.
  intros sb.
  unfold OpUnified0xAInvariant.JRB_STAR3_BIT_MASK.
  apply Int.same_bits_eq. intros i Hi.
  rewrite !Int.bits_and by exact Hi.
  rewrite !Int.bits_zero_ext by lia.
  destruct (zlt i 8); [| rewrite !andb_false_l; reflexivity].
  rewrite Int.bits_or by exact Hi.
  change (Int.shl (Int.repr 1) (Int.repr 7)) with (Int.repr 128).
  destruct (Z.eq_dec i 2) as [-> | Hne].
  - change (Int.testbit (Int.repr 128) 2) with false.
    rewrite orb_false_r. reflexivity.
  - assert (Hbit4 : Int.testbit (Int.repr 4) i = false).
    { rewrite Int.testbit_repr by exact Hi.
      destruct (Z.eq_dec i 0); [subst; reflexivity |].
      destruct (Z.eq_dec i 1); [subst; reflexivity |].
      destruct (Z.eq_dec i 3); [subst; reflexivity |].
      destruct (Z.eq_dec i 4); [subst; reflexivity |].
      destruct (Z.eq_dec i 5); [subst; reflexivity |].
      destruct (Z.eq_dec i 6); [subst; reflexivity |].
      destruct (Z.eq_dec i 7); [subst; reflexivity |].
      lia. }
    rewrite Hbit4, !andb_false_r. reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Full Mutual Structural Induction on CompCert `ClightBigstep`         *)
(*    (`exec_stmt_funcall_ind`) for `b_save` Non-Interference!             *)
(* ----------------------------------------------------------------------- *)

(** Global-symbol injection that maps EVERY global block EXCEPT `b_save` to
    itself (`g b = Some (b, 0)`), while leaving `b_save` strictly unmapped
    (`g b_save = None`). *)
Definition syms_except_save (ge : genv) (b_save : block) (g : meminj) : Prop :=
  g b_save = None /\
  forall id b,
    id <> save_file._gSaveBuffer ->
    Genv.find_symbol ge id = Some b ->
    g b = Some (b, 0).

Lemma syms_except_save_incr :
  forall ge b_save g g',
    inject_incr g g' ->
    g' b_save = None ->
    syms_except_save ge b_save g ->
    syms_except_save ge b_save g'.
Proof.
  intros ge b_save g g' Hinc Hg' [Hgb Hs].
  split; [exact Hg' |].
  intros id b Hne Hid. exact (Hinc _ _ _ (Hs id b Hne Hid)).
Qed.

(** Helper: `eval_expr` and `eval_lvalue` on ANY expression `a` satisfying
    `expr_no_id save_file._gSaveBuffer a = true` preserve `vok g` and ONLY
    produce lvalue blocks `loc` with `g loc = Some (loc, 0)` (hence `loc <> b_save`)! *)
Lemma eval_expr_no_save_ok :
  forall (ge : genv) b_save g e le m,
    closed_by g m ->
    syms_except_save ge b_save g ->
    env_mapped g e ->
    temps_ok g le ->
    (forall a v,
        eval_expr ge e le m a v ->
        expr_no_id save_file._gSaveBuffer a = true ->
        vok g v) /\
    (forall a b o bf,
        eval_lvalue ge e le m a b o bf ->
        expr_no_id save_file._gSaveBuffer a = true ->
        g b = Some (b, 0)).
Proof.
  intros ge b_save g e le m HC [Hgb HS] HE HT.
  pose proof HC as (Hfl & Hmi).
  apply eval_expr_lvalue_ind; intros; cbn [expr_no_id] in *; try constructor.
  - (* Etempvar *) exact (HT _ _ H).
  - (* Eaddrof *) exact (vok_mk_ptr g _ _ (H0 H1)).
  - (* Eunop *)
    destruct (sem_unary_operation_inject _ _ _ _ _ _ _ _ H1 (H0 H2) Hmi) as (v' & E & Hv).
    rewrite H1 in E; inv E; exact Hv.
  - (* Ebinop *)
    apply andb_prop in H4 as [H4a H4b].
    destruct (sem_binary_operation_inject _ _ _ _ _ _ _ _ _ _ _ _ H3 (H0 H4a) (H2 H4b) Hmi) as (v' & E & Hv).
    rewrite H3 in E; inv E; exact Hv.
  - (* Ecast *)
    destruct (sem_cast_inject _ _ _ _ _ _ _ _ H1 (H0 H2) Hmi) as (v' & E & Hv).
    rewrite H1 in E; inv E; exact Hv.
  - (* Elvalue *)
    pose proof (H0 H2) as Hgb0.
    inv H1.
    + (* deref_loc_value *)
      cbn [Mem.loadv] in H4.
      exact (vok_load g m chunk loc (Ptrofs.unsigned ofs) v HC ltac:(congruence) H4).
    + (* deref_loc_reference *) exact (vok_mk_ptr g _ _ Hgb0).
    + (* deref_loc_copy *) exact (vok_mk_ptr g _ _ Hgb0).
    + (* deref_loc_bitfield *) inv H3. constructor.
  - (* Evar local *) exact (HE _ _ _ H).
  - (* Evar global: id <> _gSaveBuffer! *)
    apply HS with (id := id); [| exact H0].
    intro Heq; subst id; rewrite Pos.eqb_refl in H1; discriminate H1.
  - (* Ederef *) exact (vok_ptr g m _ _ HC (H0 H1)).
  - (* Efield struct *) exact (vok_ptr g m _ _ HC (H0 H4)).
  - (* Efield union *) exact (vok_ptr g m _ _ HC (H0 H4)).
Qed.

Lemma eval_exprlist_no_save_ok :
  forall (ge : genv) b_save g e le m al tys vs,
    closed_by g m ->
    syms_except_save ge b_save g ->
    env_mapped g e ->
    temps_ok g le ->
    eval_exprlist ge e le m al tys vs ->
    exprlist_no_id save_file._gSaveBuffer al = true ->
    Forall (vok g) vs.
Proof.
  intros ge b_save g e le m al tys vs HC HS HE HT H.
  induction H; intros Hok; cbn [exprlist_no_id] in Hok; [constructor |].
  apply andb_prop in Hok as [Ha Hr].
  pose proof (proj1 (eval_expr_no_save_ok ge b_save g e le m HC HS HE HT) _ _ H Ha) as Hv1.
  destruct (sem_cast_inject _ _ _ _ _ _ _ _ H0 Hv1 (proj2 HC)) as (tv & E & Htv).
  rewrite H0 in E; inv E.
  constructor; [exact Htv | exact (IHeval_exprlist Hr)].
Qed.

(** `assign_loc` at ANY mapped block `g loc = Some (loc, 0)` preserves `b_save`
    byte-for-byte (since `g b_save = None -> loc <> b_save`)! *)
Lemma assign_loc_mapped_preserves_b_save :
  forall ge b_save g ty m loc ofs bf v m',
    g b_save = None ->
    g loc = Some (loc, 0) ->
    assign_loc ge ty m loc ofs bf v m' ->
    Mem.unchanged_on (fun b _ => b = b_save) m m'.
Proof.
  intros ge b_save g ty m loc ofs bf v m' Hgb Hgloc Hal.
  assert (Hne : loc <> b_save) by congruence.
  inv Hal.
  - (* assign_loc_value *)
    cbn [Mem.storev] in H0.
    eapply Mem.store_unchanged_on; [exact H0 |].
    intros i _ Heq. exact (Hne Heq).
  - (* assign_loc_copy *)
    eapply Mem.storebytes_unchanged_on; [exact H4 |].
    intros i _ Heq. exact (Hne Heq).
  - (* assign_loc_bitfield *)
    inv H.
    cbn [Mem.storev] in H5.
    eapply Mem.store_unchanged_on; [exact H5 |].
    intros i _ Heq. exact (Hne Heq).
Qed.

(** `alloc_variables` preserves `b_save` byte-for-byte (allocates only fresh blocks)! *)
Lemma alloc_variables_preserves_b_save :
  forall ge b_save e m vars e' m',
    Mem.valid_block m b_save ->
    alloc_variables ge e m vars e' m' ->
    Mem.unchanged_on (fun b _ => b = b_save) m m'.
Proof.
  intros ge b_save e m vars e' m' Hvb H.
  induction H.
  - apply Mem.unchanged_on_refl.
  - assert (Hu1 : Mem.unchanged_on (fun b _ => b = b_save) m m1).
    { eapply Mem.alloc_unchanged_on; exact H. }
    assert (Hvb1 : Mem.valid_block m1 b_save) by (eapply Mem.valid_block_alloc; eauto).
    eapply Mem.unchanged_on_trans; [exact Hu1 | exact (IHalloc_variables Hvb1)].
Qed.

(** `free_list` of mapped blocks (`env_mapped g e`) preserves `b_save` byte-for-byte
    (since every freed block `b` satisfies `g b = Some (b, 0)`, hence `b <> b_save`)! *)
Lemma free_list_mapped_preserves_b_save :
  forall ge b_save g e m m',
    g b_save = None ->
    env_mapped g e ->
    Mem.free_list m (blocks_of_env ge e) = Some m' ->
    Mem.unchanged_on (fun b _ => b = b_save) m m'.
Proof.
  intros ge b_save g e m m' Hgb He Hfr.
  assert (Hgen : forall l mA mB,
             Mem.free_list mA l = Some mB ->
             (forall b lo hi, In (b, lo, hi) l -> b <> b_save) ->
             Mem.unchanged_on (fun b _ => b = b_save) mA mB).
  { induction l as [| [[b lo] hi] rest IH]; intros mA mB Hf Hdisj; cbn in Hf.
    - inv Hf. apply Mem.unchanged_on_refl.
    - destruct (Mem.free mA b lo hi) as [m1|] eqn:E; [| discriminate Hf].
      assert (Hu1 : Mem.unchanged_on (fun x _ => x = b_save) mA m1).
      { eapply Mem.free_unchanged_on; [exact E |].
        intros _ _ Heq. exact (Hdisj b lo hi (or_introl eq_refl) Heq). }
      eapply Mem.unchanged_on_trans; [exact Hu1 |].
      eapply IH; [exact Hf |].
      intros b' lo' hi' Hin. exact (Hdisj b' lo' hi' (or_intror Hin)). }
  eapply Hgen; [exact Hfr |].
  intros b lo hi Hin Heq. subst b.
  unfold blocks_of_env in Hin. rewrite in_map_iff in Hin.
  destruct Hin as [[id [b0 ty0]] [Hb Hin_e]].
  cbn [block_of_binding] in Hb. inv Hb.
  apply PTree.elements_complete in Hin_e.
  pose proof (He id b_save ty0 Hin_e) as Hsome.
  congruence.
Qed.

(** CONDITIONAL leaf contract. WARNING (#189): clause 1 below is FALSE for any
    `jrb_linked_core lp` (`save_file_set_star_flags` modifies `courseStars`), so any
    theorem that instantiates this contract for the real program is vacuous.
    It is kept only as the hypothesis of the conditional lemma
    `clight_bigstep_save_noninterference_conditional`.
    Original description — contract for the two escape hatches outside the 31 non-`save_file` TUs:
      1. `save_file.prog` internal functions (40 functions, the ONLY ones in all
         32 core TUs that can reference `gSaveBuffer`), and
      2. External calls / builtins (`sqrtf`, `sinf`, `cosf`, etc.).
    Notice that for ALL 2,385 functions across the other 31 core TUs, **ZERO**
    assumptions are needed — their `b_save` preservation is proved automatically
    by structural induction on CompCert `ClightBigstep`! *)
Definition save_leaf_contract
  (lp : Clight.program) (b_save : block) (save_ofs : Z) : Prop :=
  (* 1. Any invoked `save_file.prog` internal function preserves `(b_save, save_ofs)` and closure *)
  (forall fid f mA vargs t mB vres g,
      (prog_defmap save_file.prog) ! fid = Some (Gfun (Internal f)) ->
      eval_funcall function_entry2 (globalenv lp) mA (Internal f) vargs t mB vres ->
      closed_by g mA ->
      syms_except_save (globalenv lp) b_save g ->
      Forall (vok g) vargs ->
      Mem.valid_block mA b_save ->
      exists g',
        inject_incr g g' /\ closed_by g' mB /\ g' b_save = None /\ vok g' vres /\
        sep_from g g' mA /\
        Mem.load Mint8unsigned mB b_save save_ofs = Mem.load Mint8unsigned mA b_save save_ofs) /\
  (* 2. Any invoked `External` call / `Sbuiltin` preserves `(b_save, save_ofs)` and closure *)
  (forall ef mA vargs t vres mB g,
      external_call ef (globalenv lp) vargs mA t vres mB ->
      closed_by g mA ->
      syms_except_save (globalenv lp) b_save g ->
      Forall (vok g) vargs ->
      Mem.valid_block mA b_save ->
      exists g',
        inject_incr g g' /\ closed_by g' mB /\ g' b_save = None /\ vok g' vres /\
        sep_from g g' mA /\
        Mem.load Mint8unsigned mB b_save save_ofs = Mem.load Mint8unsigned mA b_save save_ofs).

(** CONDITIONAL `ClightBigstep` non-interference
    (`clight_bigstep_save_noninterference_conditional`), by mutual structural
    induction (`exec_stmt_funcall_ind`) over `globalenv lp`. Functions with
    `stmt_no_id _gSaveBuffer f.(fn_body) = true` (the 2,385 non-`save_file`
    functions) are handled without per-function assumptions, but the result
    ASSUMES `save_leaf_contract`, which is false for the real program (#189). *)
Lemma unchanged_on_load_eq :
  forall ch m m' b ofs,
    Mem.valid_block m b ->
    Mem.unchanged_on (fun x _ => x = b) m m' ->
    Mem.load ch m' b ofs = Mem.load ch m b ofs.
Proof.
  intros ch m m' b ofs Hvb Hu.
  destruct (Mem.load ch m b ofs) as [v0|] eqn:E0.
  - eapply Mem.load_unchanged_on; [exact Hu | intros i _; reflexivity | exact E0].
  - destruct (Mem.load ch m' b ofs) as [v1|] eqn:E1; [| reflexivity].
    exfalso.
    pose proof (Mem.load_valid_access _ _ _ _ _ E1) as [Hrp Hal].
    assert (Hva0 : Mem.valid_access m ch b ofs Readable).
    { split; [| exact Hal].
      intros o Ho.
      exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu b o Cur Readable eq_refl Hvb) (Hrp o Ho)). }
    destruct (Mem.valid_access_load m ch b ofs Hva0) as [v' Hv'].
    congruence.
Qed.

Local Ltac split_and := repeat match goal with |- _ /\ _ => apply conj end.

Section ClightSaveNonInterference.
  Variable lp : Clight.program.
  Hypothesis Hcore : JRBLinkCore.jrb_linked_core lp.
  Variable b_save : block.
  Variable save_ofs : Z.
  Hypothesis Hext_sf : save_leaf_contract lp b_save save_ofs.

  Let ge : genv := globalenv lp.

  Definition sni_stmt_P (e : env) (le : temp_env) (m : mem) (s : statement) (t : trace)
      (le' : temp_env) (m' : mem) (out : outcome) : Prop :=
    forall g,
      stmt_no_id save_file._gSaveBuffer s = true ->
      closed_by g m ->
      syms_except_save ge b_save g ->
      env_mapped g e ->
      temps_ok g le ->
      Mem.valid_block m b_save ->
      exists g',
        inject_incr g g' /\
        closed_by g' m' /\
        g' b_save = None /\
        temps_ok g' le' /\
        out_ok g' out /\
        sep_from g g' m /\
        Mem.load Mint8unsigned m' b_save save_ofs = Mem.load Mint8unsigned m b_save save_ofs.

  Definition sni_call_P (m : mem) (fd : fundef) (vs : list val) (t : trace)
      (m' : mem) (v : val) : Prop :=
    forall g,
      (forall f, fd = Internal f -> exists bf, Genv.find_funct_ptr ge bf = Some (Internal f)) ->
      closed_by g m ->
      syms_except_save ge b_save g ->
      Forall (vok g) vs ->
      Mem.valid_block m b_save ->
      exists g',
        inject_incr g g' /\
        closed_by g' m' /\
        g' b_save = None /\
        vok g' v /\
        sep_from g g' m /\
        Mem.load Mint8unsigned m' b_save save_ofs = Mem.load Mint8unsigned m b_save save_ofs.

  Lemma sni_exec_valid_stmt :
    forall e le m s t le' m' out,
      exec_stmt function_entry2 ge e le m s t le' m' out ->
      Mem.valid_block m b_save -> Mem.valid_block m' b_save.
  Proof.
    intros e le m s t le' m' out H Hvb.
    exact (proj1 (exec_valid ge) _ _ _ _ _ _ _ _ H b_save Hvb).
  Qed.

  Theorem clight_bigstep_save_noninterference_mut :
    (forall e le m s t le' m' out,
        exec_stmt function_entry2 ge e le m s t le' m' out ->
        sni_stmt_P e le m s t le' m' out) /\
    (forall m fd vs t m' v,
        eval_funcall function_entry2 ge m fd vs t m' v ->
        sni_call_P m fd vs t m' v).
  Proof.
    apply exec_stmt_funcall_ind; unfold sni_stmt_P, sni_call_P.
    - (* Sskip *)
      intros e le m g _ HC [Hgb HS] HE HT Hvb.
      exists g. split_and; try assumption; try apply incr_refl; try apply sep_refl; try exact I; reflexivity.
    - (* Sassign *)
      intros e le m a1 a2 loc ofs bf v2 v m' Hl He Hc Ha g Hok HC HS HE HT Hvb.
      cbn [stmt_no_id] in Hok. apply andb_prop in Hok as [Hok1 Hok2].
      destruct HS as [Hgb HS0].
      pose proof (proj2 (eval_expr_no_save_ok ge b_save g e le m HC (conj Hgb HS0) HE HT)
                    _ _ _ _ Hl Hok1) as Hgloc.
      pose proof (proj1 (eval_expr_no_save_ok ge b_save g e le m HC (conj Hgb HS0) HE HT)
                    _ _ He Hok2) as Hv2.
      destruct (sem_cast_inject _ _ _ _ _ _ _ _ Hc Hv2 (proj2 HC)) as (tv & E & Htv).
      rewrite Hc in E; injection E as <-.
      pose proof (assign_loc_closed ge g m _ loc ofs bf v m' HC Hgloc Htv Ha) as HC'.
      pose proof (assign_loc_mapped_preserves_b_save ge b_save g _ m loc ofs bf v m' Hgb Hgloc Ha) as Hu.
      exists g.
      split_and; try assumption; try apply incr_refl; try apply sep_refl; try exact I.
      exact (unchanged_on_load_eq Mint8unsigned m m' b_save save_ofs Hvb Hu).
    - (* Sset *)
      intros e le m id a v He g Hok HC HS HE HT Hvb.
      cbn [stmt_no_id] in Hok.
      pose proof (proj1 (eval_expr_no_save_ok ge b_save g e le m HC HS HE HT) _ _ He Hok) as Hv.
      destruct HS as [Hgb _].
      exists g. split_and; try assumption; try apply incr_refl; try apply sep_refl; try exact I;
        [exact (temps_set _ _ _ _ HT Hv) | reflexivity].
    - (* Scall *)
      intros e le m optid a al tyargs tyres cconv vf vargs fd t m' vres
             Hty He Hal Hff Htf Hfc IH g Hok HC HS HE HT Hvb.
      cbn [stmt_no_id] in Hok. apply andb_prop in Hok as [Hoka Hokal].
      pose proof (eval_exprlist_no_save_ok ge b_save g e le m _ _ _ HC HS HE HT Hal Hokal) as Hvs.
      assert (Hinfd : forall f, fd = Internal f -> exists bf, Genv.find_funct_ptr ge bf = Some (Internal f)).
      { intros f ->.
        destruct vf; try discriminate Htf; try discriminate Hff.
        cbn [Genv.find_funct] in Hff.
        destruct (Ptrofs.eq_dec i Ptrofs.zero); [| discriminate Hff].
        exists b. exact Hff. }
      destruct (IH g Hinfd HC HS Hvs Hvb) as (g' & I1 & HC' & Hgb' & Hv' & Sp & Hld).
      exists g'.
      split_and; try assumption; [exact (temps_setopt _ _ _ _ (temps_incr _ _ _ I1 HT) Hv') | exact I].
    - (* Sbuiltin *)
      intros e le m optid ef al tyargs vargs t m' vres Hal Hext g Hok HC HS HE HT Hvb.
      cbn [stmt_no_id] in Hok.
      pose proof (eval_exprlist_no_save_ok ge b_save g e le m _ _ _ HC HS HE HT Hal Hok) as Hvs.
      destruct Hext_sf as [_ Hext_pres].
      destruct (Hext_pres ef m vargs t vres m' g Hext HC HS Hvs Hvb)
        as (g' & I1 & HC' & Hgb' & Hv' & Sp & Hld).
      exists g'.
      split_and; try assumption; [exact (temps_setopt _ _ _ _ (temps_incr _ _ _ I1 HT) Hv') | exact I].
    - (* Sseq 1 *)
      intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out X1 IH1 X2 IH2 g Hok HC HS HE HT Hvb.
      cbn [stmt_no_id] in Hok. apply andb_prop in Hok as [H1 H2].
      destruct (IH1 g H1 HC HS HE HT Hvb) as (g1 & I1 & C1 & Hgb1 & T1 & _ & S1 & Hld1).
      pose proof (sni_exec_valid_stmt _ _ _ _ _ _ _ _ X1 Hvb) as Hvb1.
      destruct (IH2 g1 H2 C1 (syms_except_save_incr ge b_save g g1 I1 Hgb1 HS)
                  (env_incr _ _ _ I1 HE) T1 Hvb1) as (g2 & I2 & C2 & Hgb2 & T2 & O2 & S2 & Hld2).
      exists g2.
      split_and; try assumption.
      + exact (incr_trans _ _ _ I1 I2).
      + exact (sep_trans _ _ _ _ _ (proj1 (exec_valid ge) _ _ _ _ _ _ _ _ X1) S1 S2).
      + rewrite Hld2, Hld1. reflexivity.
    - (* Sseq 2 *)
      intros e le m s1 s2 t1 le1 m1 out X1 IH1 _ g Hok HC HS HE HT Hvb.
      cbn [stmt_no_id] in Hok. apply andb_prop in Hok as [H1 _].
      exact (IH1 g H1 HC HS HE HT Hvb).
    - (* Sifthenelse *)
      intros e le m a s1 s2 v1 b t le' m' out _ _ _ IH g Hok HC HS HE HT Hvb.
      cbn [stmt_no_id] in Hok.
      apply andb_prop in Hok as [H12 H3].
      apply andb_prop in H12 as [_ H2].
      destruct b; [exact (IH g H2 HC HS HE HT Hvb) | exact (IH g H3 HC HS HE HT Hvb)].
    - (* Sreturn None *)
      intros e le m g _ HC [Hgb _] HE HT Hvb.
      exists g. split_and; try assumption; try apply incr_refl; try apply sep_refl; try exact I; reflexivity.
    - (* Sreturn Some *)
      intros e le m a v He g Hok HC HS HE HT Hvb.
      cbn [stmt_no_id] in Hok.
      pose proof (proj1 (eval_expr_no_save_ok ge b_save g e le m HC HS HE HT) _ _ He Hok) as Hv.
      destruct HS as [Hgb _].
      exists g. split_and; try assumption; try apply incr_refl; try apply sep_refl; reflexivity.
    - (* Sbreak *)
      intros e le m g _ HC [Hgb _] HE HT Hvb.
      exists g. split_and; try assumption; try apply incr_refl; try apply sep_refl; try exact I; reflexivity.
    - (* Scontinue *)
      intros e le m g _ HC [Hgb _] HE HT Hvb.
      exists g. split_and; try assumption; try apply incr_refl; try apply sep_refl; try exact I; reflexivity.
    - (* Sloop stop 1 *)
      intros e le m s1 s2 t le' m' out' out X1 IH1 Hbr g Hok HC HS HE HT Hvb.
      cbn [stmt_no_id] in Hok. apply andb_prop in Hok as [H1 _].
      destruct (IH1 g H1 HC HS HE HT Hvb) as (g1 & I1 & C1 & Hgb1 & T1 & O1 & S1 & Hld1).
      exists g1. split_and; try assumption.
      inv Hbr; cbn in *; auto.
    - (* Sloop stop 2 *)
      intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out X1 IH1 _ X2 IH2 Hbr g Hok HC HS HE HT Hvb.
      cbn [stmt_no_id] in Hok. apply andb_prop in Hok as [H1 H2].
      destruct (IH1 g H1 HC HS HE HT Hvb) as (g1 & I1 & C1 & Hgb1 & T1 & _ & S1 & Hld1).
      pose proof (sni_exec_valid_stmt _ _ _ _ _ _ _ _ X1 Hvb) as Hvb1.
      destruct (IH2 g1 H2 C1 (syms_except_save_incr ge b_save g g1 I1 Hgb1 HS)
                  (env_incr _ _ _ I1 HE) T1 Hvb1) as (g2 & I2 & C2 & Hgb2 & T2 & O2 & S2 & Hld2).
      exists g2. split_and; try assumption.
      + exact (incr_trans _ _ _ I1 I2).
      + inv Hbr; cbn in *; auto.
      + exact (sep_trans _ _ _ _ _ (proj1 (exec_valid ge) _ _ _ _ _ _ _ _ X1) S1 S2).
      + rewrite Hld2, Hld1. reflexivity.
    - (* Sloop loop *)
      intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out X1 IH1 _ X2 IH2 _ IH3 g Hok HC HS HE HT Hvb.
      cbn [stmt_no_id] in Hok. apply andb_prop in Hok as [H1 H2].
      destruct (IH1 g H1 HC HS HE HT Hvb) as (g1 & I1 & C1 & Hgb1 & T1 & _ & S1 & Hld1).
      pose proof (sni_exec_valid_stmt _ _ _ _ _ _ _ _ X1 Hvb) as Hvb1.
      pose proof (syms_except_save_incr ge b_save g g1 I1 Hgb1 HS) as HS1.
      destruct (IH2 g1 H2 C1 HS1 (env_incr _ _ _ I1 HE) T1 Hvb1)
        as (g2 & I2 & C2 & Hgb2 & T2 & _ & S2 & Hld2).
      pose proof (sni_exec_valid_stmt _ _ _ _ _ _ _ _ X2 Hvb1) as Hvb2.
      pose proof (syms_except_save_incr ge b_save g1 g2 I2 Hgb2 HS1) as HS2.
      assert (Hloop : stmt_no_id save_file._gSaveBuffer (Sloop s1 s2) = true)
        by (cbn; rewrite H1, H2; reflexivity).
      destruct (IH3 g2 Hloop C2 HS2 (env_incr _ _ _ (incr_trans _ _ _ I1 I2) HE) T2 Hvb2)
        as (g3 & I3 & C3 & Hgb3 & T3 & O3 & S3 & Hld3).
      exists g3. split_and; try assumption.
      + exact (incr_trans _ _ _ (incr_trans _ _ _ I1 I2) I3).
      + exact (sep_trans _ _ _ _ _ (proj1 (exec_valid ge) _ _ _ _ _ _ _ _ X1) S1
                 (sep_trans _ _ _ _ _ (proj1 (exec_valid ge) _ _ _ _ _ _ _ _ X2) S2 S3)).
      + rewrite Hld3, Hld2, Hld1. reflexivity.
    - (* Sswitch *)
      intros e le m a t v n sl le1 m1 out _ _ _ IH g Hok HC HS HE HT Hvb.
      cbn [stmt_no_id] in Hok. apply andb_prop in Hok as [_ Hsl].
      pose proof (ls_no_id_select_switch save_file._gSaveBuffer n sl Hsl) as Hsel.
      destruct (IH g Hsel HC HS HE HT Hvb) as (g1 & I1 & C1 & Hgb1 & T1 & O1 & S1 & Hld1).
      exists g1. split_and; try assumption.
      destruct out as [| | | [[]|]]; cbn in *; auto.
    - (* eval_funcall internal: AUTOMATIC for all 2,385 non-save_file functions! *)
      intros m f vargs t e le1 le2 m1 m2 out vres m3 Hfe X IH Hres Hfree g Hinfd HC HS Hvs Hvb.
      destruct (Hinfd f eq_refl) as [bf Hfp].
      destruct (jrb_linked_core_internal_save_origin lp bf f Hcore Hfp) as [Hno | [fid Hsf_dm]].
      + (* Case A: `stmt_no_id _gSaveBuffer f.(fn_body) = true` -> 100% AUTOMATIC via IH! *)
        inv Hfe.
        match goal with Ha : alloc_variables _ _ _ _ _ _, Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
          pose proof (alloc_variables_valid ge _ _ _ _ _ Ha) as V0;
          pose proof (alloc_variables_preserves_b_save ge b_save _ _ _ _ _ Hvb Ha) as Hu_alloc;
          destruct (alloc_vars_closed ge _ _ _ _ _ Ha g HC
                      ltac:(intros id b ty E; rewrite PTree.gempty in E; discriminate))
            as (g1 & I1 & C1 & E1 & S1);
          pose proof (bind_ok g1 _ _ _ _ (create_undef_ok g1 _)
                        (Forall_impl _ (fun v => vok_incr _ _ v I1) Hvs) Hb) as T1
        end.
        assert (Hgb1 : g1 b_save = None) by (exact (S1 b_save Hvb (proj1 HS))).
        pose proof (V0 b_save Hvb) as Hvb1.
        pose proof (syms_except_save_incr ge b_save g g1 I1 Hgb1 HS) as HS1.
        destruct (IH g1 Hno C1 HS1 E1 T1 Hvb1) as (g2 & I2 & C2 & Hgb2 & T2 & O2 & S2 & Hld2).
        pose proof (free_list_closed g2 _ _ _ C2 Hfree) as C3.
        pose proof (free_list_mapped_preserves_b_save ge b_save g2 e m2 m3 Hgb2
                      (env_incr _ _ _ I2 E1) Hfree) as Hu_free.
        pose proof (sni_exec_valid_stmt _ _ _ _ _ _ _ _ X Hvb1) as Hvb2.
        pose proof (unchanged_on_load_eq Mint8unsigned m m1 b_save save_ofs Hvb Hu_alloc) as Hld_alloc.
        pose proof (unchanged_on_load_eq Mint8unsigned m2 m3 b_save save_ofs Hvb2 Hu_free) as Hld_free.
        exists g2.
        split_and; try assumption.
        * exact (incr_trans _ _ _ I1 I2).
        * unfold outcome_result_value in Hres.
          destruct out as [| | | [[v' t']|]]; destruct (fn_return f); try contradiction;
            try (subst; constructor); try (destruct Hres as (_ & Hres));
            try (destruct (sem_cast_inject _ _ _ _ _ _ _ _ Hres O2 (proj2 C2)) as (tv & E & V);
                 rewrite Hres in E; injection E as <-; exact V).
        * exact (sep_trans _ _ _ _ _ V0 S1 S2).
        * rewrite Hld_free, Hld2, Hld_alloc. reflexivity.
      + (* Case B: `f` is one of the 40 internal functions in `save_file.prog` *)
        destruct Hext_sf as [Hsf_pres _].
        assert (Hcall : eval_funcall function_entry2 ge m (Internal f) vargs t m3 vres).
        { eapply eval_funcall_internal; eauto. }
        exact (Hsf_pres fid f m vargs t m3 vres g Hsf_dm Hcall HC HS Hvs Hvb).
    - (* eval_funcall external *)
      intros m ef targs tres cconv vargs t vres m' Hext g _ HC HS Hvs Hvb.
      destruct Hext_sf as [_ Hext_pres].
      exact (Hext_pres ef m vargs t vres m' g Hext HC HS Hvs Hvb).
  Qed.

  Theorem clight_bigstep_save_noninterference_conditional :
    forall m0 f vargs t m1 vres bf g,
      Genv.find_funct_ptr ge bf = Some (Internal f) ->
      eval_funcall function_entry2 ge m0 (Internal f) vargs t m1 vres ->
      closed_by g m0 ->
      syms_except_save ge b_save g ->
      Forall (vok g) vargs ->
      Mem.valid_block m0 b_save ->
      exists g',
        inject_incr g g' /\
        closed_by g' m1 /\
        g' b_save = None /\
        vok g' vres /\
        sep_from g g' m0 /\
        Mem.load Mint8unsigned m1 b_save save_ofs = Mem.load Mint8unsigned m0 b_save save_ofs.
  Proof.
    intros m0 f vargs t m1 vres bf g Hfp Hcall HC HS Hvs Hvb.
    eapply (proj2 clight_bigstep_save_noninterference_mut); eauto.
    intros f0 Heq. inv Heq. exists bf. exact Hfp.
  Qed.

End ClightSaveNonInterference.


(* ----------------------------------------------------------------------- *)
(* 4. Explicit Remaining Save-Gate Hypothesis (NOT discharged, see #189)   *)
(* ----------------------------------------------------------------------- *)

(** **REMAINING EXPLICIT HYPOTHESIS (`jrb_save_gate_hypothesis`)**:
    For one linked gameplay frame `s -> s'`: IF Star 3 hitbox overlap is
    impossible at `s` (for every target rounding mode and every synced Mario
    hitbox), THEN the frame leaves the Star 3 save byte `(b_save, save_ofs)`
    unchanged. Informally: the collided object handed to `interact_star_or_key`
    in this frame is never Star 3.
    This is exactly `OpUnified0xAInvariant.jrb_save_exclusivity_step`; it is an
    execution-level hypothesis (satisfiable per frame), NOT a universal claim
    about `save_file.prog`. It is NOT proved anywhere yet. Closing it requires an
    operational proof that `mario_process_interactions` never dispatches Star 3
    to `interact_star_or_key` when `detect_object_hitbox_overlap` returns 0
    (walk `collidedObjs` + `sInteractionHandlers`). *)
Definition jrb_save_gate_hypothesis
  (b_save : block) (save_ofs : Z) (s s' : OpUnified0xAInvariant.JRBUnifiedState) : Prop :=
  OpUnified0xAInvariant.jrb_save_exclusivity_step b_save save_ofs s s'.

(** Single-frame step relation with the save gate as an explicit, named hypothesis
    (identical to `OpUnified0xAInvariant.jrb_linked_0xA_frame_step`). *)
Definition jrb_linked_0xA_frame_step_modulo_save_gate :=
  OpUnified0xAInvariant.jrb_linked_0xA_frame_step.

Lemma jrb_linked_0xA_frame_step_modulo_save_gate_exposes_hyp :
  forall lp b_gm bm b_cur b_exec b_save save_ofs f_exec inp s s',
    jrb_linked_0xA_frame_step_modulo_save_gate lp b_gm bm b_cur b_exec b_save save_ofs f_exec inp s s' ->
    (* either a non-gameplay frame, or a gameplay frame that ASSUMES the save gate *)
    (Mem.unchanged_on (fun b _ => b = bm \/ b = b_save)
       (OpUnified0xAInvariant.us_mem s) (OpUnified0xAInvariant.us_mem s')) \/
    jrb_save_gate_hypothesis b_save save_ofs s s'.
Proof.
  intros lp b_gm bm b_cur b_exec b_save save_ofs f_exec inp s s' (_ & [Hng | Hgp]).
  - left. exact (proj1 Hng).
  - right. unfold jrb_save_gate_hypothesis.
    repeat match type of Hgp with _ /\ ?r => let H := fresh in destruct Hgp as [H Hgp] end.
    exact Hgp.
Qed.

(** **MULTI-FRAME THEOREM MODULO THE SAVE GATE**: re-export of
    `OpUnified0xAInvariant.op_unified_0xA_inductive_star3_impossible`, whose step
    relation contains BOTH `jrb_kinematic_step_law` AND `jrb_save_gate_hypothesis`
    (= `jrb_save_exclusivity_step`) as explicit per-frame hypotheses. *)
Definition op_unified_0xA_inductive_modulo_save_gate :=
  OpUnified0xAInvariant.op_unified_0xA_inductive_star3_impossible.

(* ----------------------------------------------------------------------- *)
(* 5. Master Export Bundle (true structural facts + conditional lemma)     *)
(* ----------------------------------------------------------------------- *)

Definition op_save_step_structural_facts :=
  ( jrb_linked_core_gSaveBuffer_unique_block,
    jrb_core_31_non_save_tus_zero_save_refs,
    jrb_linked_core_internal_save_origin,
    save_file_40_fns_courseStars_audit,
    op_save_file_set_cannon_unlocked_preserves_star3_bit,
    clight_bigstep_save_noninterference_conditional,
    jrb_linked_0xA_frame_step_modulo_save_gate_exposes_hyp,
    op_unified_0xA_inductive_modulo_save_gate ).

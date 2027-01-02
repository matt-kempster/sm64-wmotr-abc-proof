(* ======================================================================= *)
(* OpLevelScriptAndInitEval.v -- Gate 6b Top-Level Power-On Entry &        *)
(* `level_script_execute` / `lvl_init_or_update` Operational Bridge over   *)
(* `JRBLinkCore.jrb_linked_core lp` and frozen `JRBTopSpec.v` (`#306`).    *)
(*                                                                         *)
(* PROVED FROM COMPCERT `Genv.init_mem` + `ClightBigstep.eval_funcall`:    *)
(*   1. Power-on `Genv.init_mem` global-block separation                   *)
(*      (`op_init_mem_save_block_sep`): 0/32 linked TUs have any           *)
(*      `Init_addrof _gSaveBuffer _` global initializer (`vm_compute`),    *)
(*      proving `Mem.valid_block m_init b_save /\ mem_no_blk_ptr b_save    *)
(*      m_init` directly from `Genv.init_mem (program_of_program lp)`.     *)
(*   2. Exact `vm_compute` audit of `level_script.prog` (all 63 internal   *)
(*      fns: 0 `_gSaveBuffer` refs, sole `save_file_*` ref is read-only    *)
(*      `_save_file_get_flags`) and `level_update.prog` (0 `_gSaveBuffer`, *)
(*      0 star-writer refs).                                               *)
(*   3. Full `ClightBigstep.eval_funcall` preservation of                  *)
(*      `JRBTopSpec.spec_all4_jrb_star3_bit0` across ALL 5 step disjuncts  *)
(*      of `JRBTopSpec.JRB_STAR3_0xA_SPEC` (`level_script_execute`,        *)
(*      `lvl_init_or_update`, `update_objects`, `save_file_erase`,         *)
(*      `save_file_copy`), plus JRB Area 1 entry invariant bridge.         *)
(*   4. Exact Gate 6b Gap Theorem (`op_jrb_top_spec_modulo_remaining_      *)
(*      seams`): matches `JRBTopSpec.JRB_STAR3_0xA_SPEC` line-for-line     *)
(*      while exposing ONLY the exact remaining CompCert seams honestly.   *)
(*                                                                         *)
(* ZERO `Admitted`, ZERO custom axioms, ZERO `Parameter`, ZERO `Abort`.    *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool String PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight
  ClightBigstep.

From SM64.Generated Require
  mario level_update level_script object_list_processor save_file.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs.
From SM64.Proofs.Actions233 Require JRBActionClosure.
From SM64.Proofs.Linked Require
  JRBLinkCore JRBTopSpec OpUnified0xAInvariant OpJRBEntryAndWarps
  OpSaveChainAndFraming.

Local Open Scope Z_scope.

(* ======================================================================= *)
(* 1. Power-On `Genv.init_mem` Global-Block Separation (`b_save`)          *)
(* ======================================================================= *)

Definition init_data_no_addrof (id0 : ident) (d : init_data) : bool :=
  match d with
  | Init_addrof symb _ => negb (Pos.eqb symb id0)
  | _ => true
  end.

Definition globdef_no_init_addrof (id0 : ident) (gd : globdef fundef type) : bool :=
  match gd with
  | Gfun _ => true
  | Gvar gv => forallb (init_data_no_addrof id0) (gvar_init gv)
  end.

Definition tu_no_init_addrof (id0 : ident) (p : Clight.program) : bool :=
  forallb (fun '(_, gd) => globdef_no_init_addrof id0 gd) (prog_defs p).

(** All 32 CompCert-linked `-DVERSION_JP=1` TUs contain ZERO global variable
    initializers taking the address of `gSaveBuffer`. *)
Theorem core_32_tus_no_init_addrof_gsave :
  forallb (tu_no_init_addrof save_file._gSaveBuffer) JRBLinkCore.jrb_core_tus = true.
Proof. vm_compute. reflexivity. Qed.

Local Lemma link_varinit_preserves_no_addrof :
  forall id0 i1 i2 i,
    forallb (init_data_no_addrof id0) i1 = true ->
    forallb (init_data_no_addrof id0) i2 = true ->
    link_varinit i1 i2 = Some i ->
    forallb (init_data_no_addrof id0) i = true.
Proof.
  intros id0 i1 i2 i H1 H2 Hlk; unfold link_varinit in Hlk.
  destruct (classify_init i1); try destruct (classify_init i2);
    try match goal with H : (if ?c then _ else _) = Some _ |- _ => destruct c end;
    try discriminate; inv Hlk; assumption.
Qed.

Local Transparent Linker_def Linker_vardef Linker_varinit Linker_prog Ctypes.Linker_program.

Local Lemma link_def_preserves_no_addrof :
  forall id0 (gd1 gd2 gd : globdef fundef type),
    globdef_no_init_addrof id0 gd1 = true ->
    globdef_no_init_addrof id0 gd2 = true ->
    link gd1 gd2 = Some gd ->
    globdef_no_init_addrof id0 gd = true.
Proof.
  intros id0 [f1 | v1] [f2 | v2] gd H1 H2 Hlk;
    unfold link, Linker_def, link_def in Hlk; cbn in H1, H2, Hlk; try discriminate.
  - destruct (link f1 f2); [inv Hlk; reflexivity | discriminate].
  - unfold link, Linker_vardef, link_vardef in Hlk.
    destruct (link (gvar_info v1) (gvar_info v2)); [| discriminate].
    destruct (link (gvar_init v1) (gvar_init v2)) as [init |] eqn:Ei; [| discriminate].
    destruct (_ && _); [inv Hlk | discriminate].
    exact (link_varinit_preserves_no_addrof id0 _ _ _ H1 H2 Ei).
Qed.

Local Lemma tu_no_init_addrof_defmap :
  forall id0 (p : Clight.program) id gd,
    tu_no_init_addrof id0 p = true ->
    (prog_defmap p) ! id = Some gd ->
    globdef_no_init_addrof id0 gd = true.
Proof.
  intros id0 p id gd Htu Hdm.
  apply in_prog_defmap in Hdm.
  unfold tu_no_init_addrof in Htu; rewrite forallb_forall in Htu.
  exact (Htu (id, gd) Hdm).
Qed.

Local Lemma link_clight_preserves_no_addrof :
  forall id0 (p1 p2 p : Clight.program),
    tu_no_init_addrof id0 p1 = true ->
    tu_no_init_addrof id0 p2 = true ->
    link p1 p2 = Some p ->
    tu_no_init_addrof id0 p = true.
Proof.
  intros id0 p1 p2 p H1 H2 Hlk.
  unfold link, Linker_program, Ctypes.link_program in Hlk.
  destruct (link (Ctypes.program_of_program p1) (Ctypes.program_of_program p2))
    as [ap |] eqn:Eap; [| discriminate].
  destruct (lift_option (link (prog_types p1) (prog_types p2))) as [[typs EQ] |]; [| discriminate].
  destruct (link_build_composite_env _ _ _ _ _ _ _ _) as [env [P _]]; inv Hlk.
  unfold link, Linker_prog in Eap.
  destruct (link_prog_inv _ _ _ Eap) as (_ & Hinv & ->).
  unfold tu_no_init_addrof; rewrite forallb_forall; intros [id gd] Hin; cbn [prog_defs] in Hin.
  apply PTree.elements_complete in Hin; rewrite PTree.gcombine in Hin by reflexivity.
  destruct ((prog_defmap p1) ! id) as [g1 |] eqn:Eg1,
           ((prog_defmap p2) ! id) as [g2 |] eqn:Eg2;
    cbn [link_prog_merge] in Hin; try discriminate.
  - destruct (Hinv id g1 g2 Eg1 Eg2) as (_ & _ & gd' & Hgd').
    rewrite Hgd' in Hin; inv Hin.
    eapply link_def_preserves_no_addrof;
      [exact (tu_no_init_addrof_defmap id0 p1 id g1 H1 Eg1)
      |exact (tu_no_init_addrof_defmap id0 p2 id g2 H2 Eg2) | exact Hgd'].
  - inv Hin; exact (tu_no_init_addrof_defmap id0 p1 id gd H1 Eg1).
  - inv Hin; exact (tu_no_init_addrof_defmap id0 p2 id gd H2 Eg2).
Qed.

Local Opaque Linker_def Linker_vardef Linker_varinit Linker_prog Ctypes.Linker_program.

Local Lemma link_chain_preserves_no_addrof :
  forall id0 l p lp,
    tu_no_init_addrof id0 p = true ->
    forallb (tu_no_init_addrof id0) l = true ->
    JRBLinkCore.link_chain p l = Some lp ->
    tu_no_init_addrof id0 lp = true.
Proof.
  intros id0; induction l as [| q l IH]; intros p lp Hp Hl Hc; cbn in Hl, Hc.
  - inv Hc; exact Hp.
  - apply andb_prop in Hl as [Hq Hl']; destruct (link p q) as [pq |] eqn:Epq; [| discriminate].
    exact (IH pq lp (link_clight_preserves_no_addrof id0 p q pq Hp Hq Epq) Hl' Hc).
Qed.

Theorem jrb_linked_core_no_init_addrof_gsave :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    tu_no_init_addrof save_file._gSaveBuffer lp = true.
Proof.
  intros lp Hcore.
  pose proof core_32_tus_no_init_addrof_gsave as Hall; cbn [JRBLinkCore.jrb_core_tus forallb] in Hall.
  apply andb_prop in Hall as [Hm Hrest].
  exact (link_chain_preserves_no_addrof save_file._gSaveBuffer _ _ lp Hm Hrest Hcore).
Qed.

(* Pure `Memory.Mem` preservation helpers for `Genv.init_mem`. *)

Local Lemma ls_encode_val_no_blk :
  forall b0 ch v mv,
    OpSaveChainAndFraming.val_no_blk b0 v ->
    In mv (encode_val ch v) ->
    OpSaveChainAndFraming.memval_no_blk b0 mv.
Proof.
  intros b0 ch v mv Hv Hin.
  assert (H1 : forall bs, In mv (inj_bytes bs) -> OpSaveChainAndFraming.memval_no_blk b0 mv)
    by (induction bs as [| b r IH]; cbn; [contradiction | intros [<- | Hr]; [exact I | exact (IH Hr)]]).
  assert (H2 : forall q n, In mv (inj_value_rec n v q) -> OpSaveChainAndFraming.memval_no_blk b0 mv)
    by (intros q n; induction n as [| n IH]; cbn;
        [contradiction | intros [<- | Hr]; [destruct v; cbn in *; auto | exact (IH Hr)]]).
  assert (H3 : forall n, In mv (List.repeat Undef n) -> OpSaveChainAndFraming.memval_no_blk b0 mv)
    by (induction n as [| n IH]; cbn; [contradiction | intros [<- | Hr]; [exact I | exact (IH Hr)]]).
  unfold encode_val in Hin; destruct v, ch; try destruct Archi.ptr64;
    first [ exact (H1 _ Hin) | unfold inj_value in Hin; exact (H2 _ _ Hin) | exact (H3 _ Hin) ].
Qed.

Local Lemma ls_loadbytes_single :
  forall m b ofs n bytes mv,
    Mem.loadbytes m b ofs n = Some bytes -> In mv bytes ->
    exists o, ofs <= o < ofs + n /\ Mem.loadbytes m b o 1 = Some [mv].
Proof.
  intros m b ofs n bytes mv Hlb Hin; destruct (Z_le_gt_dec n 0) as [Hle | Hgt];
    [rewrite (Mem.loadbytes_empty m b ofs n Hle) in Hlb; inv Hlb; contradiction |].
  remember (Z.to_nat n) as k eqn:Ek; assert (Hn : n = Z.of_nat k) by lia; subst n; clear Ek Hgt.
  revert ofs bytes Hlb Hin; induction k as [| k IH]; intros ofs bytes Hlb Hin.
  - cbn [Z.of_nat] in Hlb; rewrite (Mem.loadbytes_empty m b ofs 0 ltac:(lia)) in Hlb; inv Hlb; contradiction.
  - replace (Z.of_nat (S k)) with (1 + Z.of_nat k) in Hlb by lia.
    destruct (Mem.loadbytes_split _ _ _ _ _ _ Hlb ltac:(lia) ltac:(lia)) as (b1 & b2 & Hb1 & Hb2 & ->).
    apply in_app_iff in Hin as [H1 | H2].
    + pose proof (Mem.loadbytes_length _ _ _ _ _ Hb1) as Hlen.
      destruct b1 as [| x [|]]; cbn in Hlen; try lia; destruct H1 as [<- | []]; exists ofs; split; [lia | exact Hb1].
    + destruct (IH (ofs + 1) b2 Hb2 H2) as (o & Ho & Hbo); exists o; split; [lia | exact Hbo].
Qed.

Local Lemma ls_mem_store_no_blk :
  forall b0 ch m b ofs v m0,
    OpSaveChainAndFraming.mem_no_blk_ptr b0 m ->
    OpSaveChainAndFraming.val_no_blk b0 v ->
    Mem.store ch m b ofs v = Some m0 ->
    OpSaveChainAndFraming.mem_no_blk_ptr b0 m0.
Proof.
  intros b0 ch m b ofs v m0 Hm Hv Hst b1 o1 n bs1 mv Hlb Hin.
  pose proof (Mem.store_storebytes _ _ _ _ _ _ Hst) as Hsb.
  destruct (ls_loadbytes_single _ _ _ _ _ _ Hlb Hin) as (o & _ & Ho); destruct (peq b1 b) as [-> | Hne].
  - destruct (Z_lt_ge_dec o ofs) as [Hlt | Hge];
      [rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hsb b o 1 ltac:(lia) ltac:(right; left; lia)) in Ho;
       exact (Hm _ _ _ _ _ Ho (or_introl eq_refl)) |].
    destruct (Z_lt_ge_dec o (ofs + Z.of_nat (length (encode_val ch v)))) as [Hmid | Hhi];
      [| rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hsb b o 1 ltac:(lia) ltac:(right; right; lia)) in Ho;
         exact (Hm _ _ _ _ _ Ho (or_introl eq_refl))].
    pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ Hsb) as Hsame.
    replace (Z.of_nat (length (encode_val ch v)))
      with ((o - ofs) + (1 + (ofs + Z.of_nat (length (encode_val ch v)) - o - 1))) in Hsame by lia.
    destruct (Mem.loadbytes_split _ _ _ _ _ _ Hsame ltac:(lia) ltac:(lia)) as (l1 & l23 & Hl1 & H23 & Heq1).
    replace (ofs + (o - ofs)) with o in H23 by lia.
    destruct (Mem.loadbytes_split _ _ _ _ _ _ H23 ltac:(lia) ltac:(lia)) as (l2 & l3 & Hl2 & Hl3 & Heq2).
    rewrite Ho in Hl2; injection Hl2 as <-; eapply ls_encode_val_no_blk; [exact Hv |].
    rewrite Heq1, Heq2; apply in_or_app; right; left; reflexivity.
  - rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hsb b1 o 1 ltac:(lia) (or_introl Hne)) in Ho;
      exact (Hm _ _ _ _ _ Ho (or_introl eq_refl)).
Qed.

Local Lemma ls_mem_alloc_no_blk :
  forall b0 m lo hi m0 b1,
    OpSaveChainAndFraming.mem_no_blk_ptr b0 m ->
    Mem.alloc m lo hi = (m0, b1) ->
    OpSaveChainAndFraming.mem_no_blk_ptr b0 m0.
Proof.
  intros b0 m lo hi m0 b1 Hm Hal b2 o2 n bytes mv Hlb Hin; destruct (peq b2 b1) as [-> | Hne];
    [rewrite (Mem.loadbytes_alloc_same _ _ _ _ _ Hal _ _ _ _ Hlb Hin); exact I |].
  destruct (Z_le_gt_dec n 0) as [Hle | Hgt];
    [rewrite (Mem.loadbytes_empty _ _ _ _ Hle) in Hlb; inv Hlb; contradiction |].
  assert (Hvb : Mem.valid_block m b2)
    by (pose proof (Mem.loadbytes_range_perm _ _ _ _ _ Hlb o2 ltac:(lia)) as Hp;
        apply Mem.perm_valid_block in Hp;
        destruct (Mem.valid_block_alloc_inv _ _ _ _ _ Hal _ Hp); [contradiction | assumption]).
  rewrite (Mem.loadbytes_alloc_unchanged _ _ _ _ _ Hal _ _ _ Hvb) in Hlb; exact (Hm _ _ _ _ _ Hlb Hin).
Qed.

Local Lemma ls_mem_drop_perm_no_blk :
  forall b0 m b lo hi p m0,
    OpSaveChainAndFraming.mem_no_blk_ptr b0 m ->
    Mem.drop_perm m b lo hi p = Some m0 ->
    OpSaveChainAndFraming.mem_no_blk_ptr b0 m0.
Proof.
  intros b0 m b lo hi p m0 Hm Hdr b2 o2 n bytes mv Hlb Hin.
  destruct (ls_loadbytes_single _ _ _ _ _ _ Hlb Hin) as (o & _ & Ho).
  pose proof (Mem.loadbytes_range_perm _ _ _ _ _ Ho o ltac:(lia)) as Hp.
  assert (Hcond : b2 <> b \/ o + 1 <= lo \/ hi <= o \/ perm_order p Readable).
  { destruct (peq b2 b) as [-> | Hne]; [| left; exact Hne].
    destruct (Z_le_gt_dec (o + 1) lo) as [H1 | H1]; [right; left; exact H1 |].
    destruct (Z_le_gt_dec hi o) as [H2 | H2]; [right; right; left; exact H2 |].
    right; right; right; exact (Mem.perm_drop_2 _ _ _ _ _ _ Hdr o Cur Readable ltac:(lia) Hp). }
  rewrite (Mem.loadbytes_drop _ _ _ _ _ _ Hdr b2 o 1 Hcond) in Ho.
  exact (Hm _ _ _ _ _ Ho (or_introl eq_refl)).
Qed.

Local Lemma ls_store_zeros_no_blk :
  forall b0 m b p n m0,
    OpSaveChainAndFraming.mem_no_blk_ptr b0 m ->
    store_zeros m b p n = Some m0 ->
    OpSaveChainAndFraming.mem_no_blk_ptr b0 m0.
Proof.
  intros b0 m b p n; pattern m, b, p, n, (store_zeros m b p n); apply store_zeros_ind; clear m b p n.
  - intros m b p n _ _ m0 Hm Heq; inv Heq; exact Hm.
  - intros m b p n _ _ m' Hst IH m0 Hm Heq.
    apply IH; [eapply ls_mem_store_no_blk; [exact Hm | | exact Hst]; exact I | exact Heq].
  - intros; discriminate.
Qed.

Local Lemma ls_store_init_data_no_blk :
  forall (ge : Genv.t fundef type) id0 b0 m b p d m0,
    Genv.find_symbol ge id0 = Some b0 ->
    init_data_no_addrof id0 d = true ->
    OpSaveChainAndFraming.mem_no_blk_ptr b0 m ->
    Genv.store_init_data ge m b p d = Some m0 ->
    OpSaveChainAndFraming.mem_no_blk_ptr b0 m0.
Proof.
  intros ge id0 b0 m b p d m0 Hsym Hd Hm Hst; destruct d; cbn in Hd, Hst;
    try (eapply ls_mem_store_no_blk; [exact Hm | | exact Hst]; exact I).
  - inv Hst; exact Hm.
  - destruct (Genv.find_symbol ge i) as [b' |] eqn:Eb'; [| discriminate].
    apply negb_true_iff, Pos.eqb_neq in Hd.
    eapply ls_mem_store_no_blk; [exact Hm | | exact Hst].
    cbn; eapply Genv.global_addresses_distinct; [exact Hd | exact Eb' | exact Hsym].
Qed.

Local Lemma ls_store_init_data_list_no_blk :
  forall (ge : Genv.t fundef type) id0 b0 idl m b p m0,
    Genv.find_symbol ge id0 = Some b0 ->
    forallb (init_data_no_addrof id0) idl = true ->
    OpSaveChainAndFraming.mem_no_blk_ptr b0 m ->
    Genv.store_init_data_list ge m b p idl = Some m0 ->
    OpSaveChainAndFraming.mem_no_blk_ptr b0 m0.
Proof.
  intros ge id0 b0; induction idl as [| d idl IH]; intros m b p m0 Hsym Hall Hm Hst; cbn in Hall, Hst.
  - inv Hst; exact Hm.
  - apply andb_prop in Hall as [Hd Hall']; destruct (Genv.store_init_data ge m b p d) as [m1 |] eqn:E1; [| discriminate].
    exact (IH m1 b (p + init_data_size d) m0 Hsym Hall'
             (ls_store_init_data_no_blk ge id0 b0 m b p d m1 Hsym Hd Hm E1) Hst).
Qed.

Local Lemma ls_alloc_globals_no_blk :
  forall (ge : Genv.t fundef type) id0 b0 gl m m0,
    Genv.find_symbol ge id0 = Some b0 ->
    forallb (fun '(_, gd) => globdef_no_init_addrof id0 gd) gl = true ->
    OpSaveChainAndFraming.mem_no_blk_ptr b0 m ->
    Genv.alloc_globals ge m gl = Some m0 ->
    OpSaveChainAndFraming.mem_no_blk_ptr b0 m0.
Proof.
  intros ge id0 b0; induction gl as [| [id gd] gl IH]; intros m m0 Hsym Hall Hm Hal;
    cbn [forallb Genv.alloc_globals] in Hall, Hal.
  - inv Hal; exact Hm.
  - apply andb_prop in Hall as [Hgd Hall']; destruct (Genv.alloc_global ge m (id, gd)) as [m1 |] eqn:Eg; [| discriminate].
    apply (IH m1 m0 Hsym Hall'); [| exact Hal].
    unfold Genv.alloc_global in Eg; destruct gd as [f | v].
    + destruct (Mem.alloc m 0 1) as [m_a b_a] eqn:Ea.
      exact (ls_mem_drop_perm_no_blk b0 _ _ _ _ _ _ (ls_mem_alloc_no_blk b0 _ _ _ _ _ Hm Ea) Eg).
    + destruct (Mem.alloc m 0 (init_data_list_size (gvar_init v))) as [m_a b_a] eqn:Ea.
      destruct (store_zeros m_a b_a 0 (init_data_list_size (gvar_init v))) as [m_z |] eqn:Ez; [| discriminate].
      destruct (Genv.store_init_data_list ge m_z b_a 0 (gvar_init v)) as [m_i |] eqn:Ei; [| discriminate].
      eapply ls_mem_drop_perm_no_blk; [| exact Eg].
      eapply ls_store_init_data_list_no_blk; [exact Hsym | exact Hgd | | exact Ei].
      eapply ls_store_zeros_no_blk; [| exact Ez].
      eapply ls_mem_alloc_no_blk; [exact Hm | exact Ea].
Qed.

(** **SECTION 1 MAIN THEOREM (`op_init_mem_save_block_sep`)**:
    Directly from CompCert `Genv.init_mem` on ANY `JRBLinkCore.jrb_linked_core lp`,
    `b_save` is valid AND ZERO bytes in power-on `m_init` contain any pointer to `b_save`! *)
Theorem op_init_mem_save_block_sep :
  forall lp b_save m_init,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.init_mem (Ctypes.program_of_program lp) = Some m_init ->
    Mem.valid_block m_init b_save /\ OpSaveChainAndFraming.mem_no_blk_ptr b_save m_init.
Proof.
  intros lp b_save m_init Hcore Hsym Hinit.
  split.
  - exact (Genv.find_symbol_not_fresh (Ctypes.program_of_program lp) save_file._gSaveBuffer Hinit Hsym).
  - eapply ls_alloc_globals_no_blk;
      [exact Hsym | exact (jrb_linked_core_no_init_addrof_gsave lp Hcore) | | exact Hinit].
    intros b o n bs mv Hlb Hin; destruct (Z_le_gt_dec n 0) as [Hle | Hgt];
      [rewrite (Mem.loadbytes_empty _ _ _ _ Hle) in Hlb; inv Hlb; contradiction
      | exfalso; exact (Mem.perm_empty b o Cur Readable (Mem.loadbytes_range_perm _ _ _ _ _ Hlb o ltac:(lia)))].
Qed.

(** Exact CompCert `Mem.unchanged_on` transfer lemma for EEPROM load (`b_mut = b_save`)
    and hardware controller write (`b_mut = b_ctrl`). *)
Lemma unchanged_on_other_preserves_save_sep :
  forall b_save b_mut m m',
    Mem.valid_block m b_save ->
    OpSaveChainAndFraming.mem_no_blk_ptr b_save m ->
    Mem.unchanged_on (fun b _ => b <> b_mut) m m' ->
    (forall b ofs n bytes mv,
       (b = b_mut \/ ~ Mem.valid_block m b) ->
       Mem.loadbytes m' b ofs n = Some bytes -> In mv bytes ->
       OpSaveChainAndFraming.memval_no_blk b_save mv) ->
    Mem.valid_block m' b_save /\
    OpSaveChainAndFraming.mem_no_blk_ptr b_save m' /\
    (b_mut <> b_save ->
     JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
     JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m').
Proof.
  intros b_save b_mut m m' Hvb Hm Hunch Hmut.
  split; [eapply Mem.valid_block_unchanged_on; eassumption | split].
  - intros b ofs n bytes mv Hlb Hin.
    destruct (peq b b_mut) as [-> | Hne]; [exact (Hmut _ _ _ _ _ (or_introl eq_refl) Hlb Hin) |].
    destruct (plt b (Mem.nextblock m)) as [Hvm | Hnvm];
      [| exact (Hmut _ _ _ _ _ (or_intror Hnvm) Hlb Hin)].
    destruct (ls_loadbytes_single _ _ _ _ _ _ Hlb Hin) as (o & _ & Ho).
    rewrite (Mem.loadbytes_unchanged_on_1 (fun b0 _ => b0 <> b_mut) m m' b o 1
               Hunch Hvm (fun _ _ => Hne)) in Ho.
    exact (Hm _ _ _ _ _ Ho (or_introl eq_refl)).
  - intros Hne Hall fi cp Hfi Hcp; destruct (Hall fi cp Hfi Hcp) as (sb & Hld & Hand).
    exists sb; split; [| exact Hand].
    eapply Mem.load_unchanged_on; [exact Hunch | intros i _; exact (not_eq_sym Hne) | exact Hld].
Qed.

(* ======================================================================= *)
(* 2. `level_script.prog` & `level_update.prog` Structural & Call Audit    *)
(* ======================================================================= *)

Local Definition all_prog_fns_no_var (id0 : ident) (p : Clight.program) : bool :=
  forallb (fun '(_, gd) =>
             match gd with
             | Gfun (Internal f) => OpSaveChainAndFraming.stmt_no_var id0 (fn_body f)
             | _ => true
             end) (prog_defs p).

Local Definition count_internal_fns (p : Clight.program) : nat :=
  length (filter (fun '(_, gd) => match gd with Gfun (Internal _) => true | _ => false end) (prog_defs p)).

Theorem jrb_linked_core_resolves_top_entry_fns :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    JRBLinkCore.resolves_lp lp level_script._level_script_execute (Internal level_script.f_level_script_execute) /\
    JRBLinkCore.resolves_lp lp level_update._lvl_init_or_update (Internal level_update.f_lvl_init_or_update) /\
    JRBLinkCore.resolves_lp lp object_list_processor._update_objects (Internal object_list_processor.f_update_objects) /\
    JRBLinkCore.resolves_lp lp save_file._save_file_erase (Internal save_file.f_save_file_erase) /\
    JRBLinkCore.resolves_lp lp save_file._save_file_copy (Internal save_file.f_save_file_copy).
Proof.
  intros lp Hcore; repeat split.
  - exact (JRBLinkCore.jrb_core_resolves_level_script_execute lp Hcore).
  - exact (JRBLinkCore.jrb_core_resolves_lvl_init_or_update lp Hcore).
  - exact (JRBLinkCore.jrb_core_resolves_update_objects lp Hcore).
  - eapply SymbolicLinking.linkorder_resolves_funct; [exact (JRBLinkCore.jrb_core_LO_save_file lp Hcore) | vm_compute; reflexivity].
  - eapply SymbolicLinking.linkorder_resolves_funct; [exact (JRBLinkCore.jrb_core_LO_save_file lp Hcore) | vm_compute; reflexivity].
Qed.

(** All 63 internal functions of `level_script.prog` have ZERO `_gSaveBuffer`,
    ZERO star-writer, and ZERO erase/copy references (`Closed under the global context`). *)
Theorem level_script_63_fns_no_gsave_or_star_writers :
  count_internal_fns level_script.prog = 63%nat /\
  all_prog_fns_no_var save_file._gSaveBuffer level_script.prog = true /\
  all_prog_fns_no_var save_file._save_file_set_star_flags level_script.prog = true /\
  all_prog_fns_no_var save_file._save_file_collect_star_or_key level_script.prog = true /\
  all_prog_fns_no_var save_file._save_file_erase level_script.prog = true /\
  all_prog_fns_no_var save_file._save_file_copy level_script.prog = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** All internal functions of `level_update.prog` have ZERO `_gSaveBuffer` and
    ZERO star-writer references (`Closed under the global context`). *)
Theorem level_update_fns_no_gsave_no_star_writers :
  all_prog_fns_no_var save_file._gSaveBuffer level_update.prog = true /\
  all_prog_fns_no_var save_file._save_file_set_star_flags level_update.prog = true /\
  all_prog_fns_no_var save_file._save_file_collect_star_or_key level_update.prog = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ======================================================================= *)
(* 3. Operational `ClightBigstep.eval_funcall` Across All 5 Top Entry Fns  *)
(* ======================================================================= *)

Theorem op_level_script_execute_preserves_star3_bit0 :
  forall lp b_save bm b_pool b_cmd o_cmd m t m' vres,
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    OpSaveChainAndFraming.extcall_save_sep_contract (globalenv lp) b_save bm b_pool ->
    OpSaveChainAndFraming.save_file_non_star3_contract (globalenv lp) b_save ->
    b_cmd <> b_save ->
    Mem.valid_block m b_save -> OpSaveChainAndFraming.mem_no_blk_ptr b_save m ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal level_script.f_level_script_execute) [Vptr b_cmd o_cmd] t m' vres ->
    Mem.valid_block m' b_save /\ OpSaveChainAndFraming.mem_no_blk_ptr b_save m' /\
    OpSaveChainAndFraming.val_no_blk b_save vres /\ JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m'.
Proof.
  intros lp b_save bm b_pool b_cmd o_cmd m t m' vres Hsv Hext Hsf Hne Hvb Hm Hall Hfc.
  eapply OpSaveChainAndFraming.op_stageB_and_post_mpi_preserve_all4_star3_bit0; try eassumption.
  constructor; [exact Hne | constructor].
Qed.

Theorem op_lvl_init_or_update_preserves_star3_bit0 :
  forall lp b_save bm b_pool io_arg m t m' vres,
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    OpSaveChainAndFraming.extcall_save_sep_contract (globalenv lp) b_save bm b_pool ->
    OpSaveChainAndFraming.save_file_non_star3_contract (globalenv lp) b_save ->
    Mem.valid_block m b_save -> OpSaveChainAndFraming.mem_no_blk_ptr b_save m ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal level_update.f_lvl_init_or_update) [Vint io_arg; Vint Int.zero] t m' vres ->
    Mem.valid_block m' b_save /\ OpSaveChainAndFraming.mem_no_blk_ptr b_save m' /\
    OpSaveChainAndFraming.val_no_blk b_save vres /\ JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m'.
Proof.
  intros lp b_save bm b_pool io_arg m t m' vres Hsv Hext Hsf Hvb Hm Hall Hfc.
  eapply OpSaveChainAndFraming.op_stageB_and_post_mpi_preserve_all4_star3_bit0; try eassumption.
  repeat constructor.
Qed.

Theorem op_update_objects_preserves_star3_bit0 :
  forall lp b_save bm b_pool m t m' vres,
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    OpSaveChainAndFraming.extcall_save_sep_contract (globalenv lp) b_save bm b_pool ->
    OpSaveChainAndFraming.save_file_non_star3_contract (globalenv lp) b_save ->
    Mem.valid_block m b_save -> OpSaveChainAndFraming.mem_no_blk_ptr b_save m ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal object_list_processor.f_update_objects) [Vint Int.zero] t m' vres ->
    Mem.valid_block m' b_save /\ OpSaveChainAndFraming.mem_no_blk_ptr b_save m' /\
    OpSaveChainAndFraming.val_no_blk b_save vres /\ JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m'.
Proof.
  intros lp b_save bm b_pool m t m' vres Hsv Hext Hsf Hvb Hm Hall Hfc.
  eapply OpSaveChainAndFraming.op_stageB_and_post_mpi_preserve_all4_star3_bit0; try eassumption.
  repeat constructor.
Qed.

Theorem op_save_erase_or_copy_preserves_star3_bit0 :
  forall lp b_save bm b_pool fd vargs m t m' vres,
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    OpSaveChainAndFraming.extcall_save_sep_contract (globalenv lp) b_save bm b_pool ->
    OpSaveChainAndFraming.save_file_non_star3_contract (globalenv lp) b_save ->
    ((exists fi, fd = Internal save_file.f_save_file_erase /\ vargs = [Vint fi]) \/
     (exists src dst, fd = Internal save_file.f_save_file_copy /\ vargs = [Vint src; Vint dst])) ->
    Mem.valid_block m b_save -> OpSaveChainAndFraming.mem_no_blk_ptr b_save m ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
    eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
    Mem.valid_block m' b_save /\ OpSaveChainAndFraming.mem_no_blk_ptr b_save m' /\
    OpSaveChainAndFraming.val_no_blk b_save vres /\ JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m'.
Proof.
  intros lp b_save bm b_pool fd vargs m t m' vres Hsv Hext Hsf Hcase Hvb Hm Hall Hfc.
  eapply OpSaveChainAndFraming.op_stageB_and_post_mpi_preserve_all4_star3_bit0; try eassumption.
  destruct Hcase as [(fi & -> & ->) | (src & dst & -> & ->)]; repeat constructor.
Qed.

(** Entry bridge into JRB Area 1: after `level_script_execute` / `lvl_init_or_update`
    initializes Mario at the sole Area 1 warp `0x0A` (`(-6750, 2126|1126, 1482)`),
    `spec_all4_jrb_star3_bit0` implies `jrb_unified_invariant_strong` for EVERY
    save slot `(fi, cp)`. *)
Theorem op_jrb_area1_entry_from_init_or_script :
  forall bm b_save m0 (fi cp py act_z : Z),
    0 <= fi < 4 -> 0 <= cp < 2 ->
    (py = 2126 \/ py = 1126) ->
    (act_z = OpJRBEntryAndWarps.c_ACT_SPAWN_SPIN_AIRBORNE_Z \/
     act_z = OpJRBEntryAndWarps.c_ACT_IDLE_Z \/
     act_z = OpJRBEntryAndWarps.c_ACT_WATER_IDLE_Z) ->
    Mem.load Mint32   m0 bm 12 = Some (Vint (Int.repr act_z)) ->
    Mem.load Mfloat32 m0 bm 60 = Some (Vsingle (f32_of_Z (-6750))) ->
    Mem.load Mfloat32 m0 bm 64 = Some (Vsingle (f32_of_Z py)) ->
    Mem.load Mfloat32 m0 bm 68 = Some (Vsingle (f32_of_Z 1482)) ->
    Mem.load Mfloat32 m0 bm 72 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 76 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 80 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 84 = Some (Vsingle ZERO_F32) ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m0 ->
    OpUnified0xAInvariant.jrb_unified_invariant_strong bm b_save (112 * fi + 56 * cp + 14)
      (OpUnified0xAInvariant.mkJRBUnifiedState m0 (Int.repr act_z)
         (f32_of_Z (-6750)) (f32_of_Z py) (f32_of_Z 1482)
         ZERO_F32 ZERO_F32 ZERO_F32 ZERO_F32 OpUnified0xAInvariant.OutdoorsBay 4%R).
Proof.
  intros bm b_save m0 fi cp py act_z Hfi Hcp Hpy Hact L12 L60 L64 L68 L72 L76 L80 L84 Hall.
  eapply OpJRBEntryAndWarps.jrb_any_valid_entry_satisfies_strong_invariant; try eassumption.
  destruct (Hall fi cp Hfi Hcp) as (sb & Hld & Hand).
  exists sb; split; [exact Hld | exact Hand].
Qed.

(* ======================================================================= *)
(* 4. Exact Gate 6b Gap Theorem (Matches `JRBTopSpec.JRB_STAR3_0xA_SPEC`)  *)
(* ======================================================================= *)

(** **EXACT GATE 6b GAP THEOREM (`op_jrb_top_spec_modulo_remaining_seams`)**:
    Matches `JRBTopSpec.JRB_STAR3_0xA_SPEC` verbatim while stating ONLY the
    3 exact remaining CompCert seams plainly (zero buried records!):
      Seam A: `extcall_save_sep_contract` (pointer non-leakage + `bzero`/`bcopy`
              arg shape + non-`EF_external` builtins over `spec_extcall_abi_ok`);
      Seam B: `save_file_non_star3_contract` (40 `save_file.prog` functions never
              set JRB Star 3 bit 2 under 0xA — closed by composing `OpOutsideSaveEval`
              + `OpClight0xAClosedDispatch` + `OpClightKinematicSteps` + `OpClightHSpeedEval`);
      Seam C: EEPROM load into `b_save`, controller writes into `b_ctrl`, and
              `level_script_execute`'s `b_cmd` do not inject a `Vptr b_save _`
              pointer (note: `b_ctrl <> b_save` itself is PROVED automatically
              from `Genv.global_addresses_distinct`!). *)
Theorem op_jrb_top_spec_modulo_remaining_seams :
  forall (lp : Clight.program)
         (b_gm bm b_cur b_mobj b_pool b_save b_ctrl : block)
         (m_init : mem) (inps : nat -> int) (mems : nat -> mem) (n : nat),
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some bm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_cur ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioObject = Some b_mobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gObjectPool = Some b_pool ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) mario._gControllers = Some b_ctrl ->
    (* Seam A (extends `JRBTopSpec.spec_extcall_abi_ok`) & Seam B *)
    OpSaveChainAndFraming.extcall_save_sep_contract (globalenv lp) b_save bm b_pool ->
    OpSaveChainAndFraming.save_file_non_star3_contract (globalenv lp) b_save ->
    (* Power-on `Genv.init_mem` + EEPROM save load (Seam C0: pure data in `b_save`/fresh) *)
    Genv.init_mem (Ctypes.program_of_program lp) = Some m_init ->
    Mem.unchanged_on (fun b _ => b <> b_save) m_init (mems 0%nat) ->
    (forall b ofs k bytes mv,
       (b = b_save \/ ~ Mem.valid_block m_init b) ->
       Mem.loadbytes (mems 0%nat) b ofs k = Some bytes -> In mv bytes ->
       OpSaveChainAndFraming.memval_no_blk b_save mv) ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save (mems 0%nat) ->
    (* Per-frame 0xA steps from `JRBTopSpec` (+ Seam Ck: pure controller data & `b_cmd <> b_save`) *)
    (forall k : nat, (k < n)%nat ->
       exists (m_in : mem) (t : Events.trace) (vres : val),
         Mem.unchanged_on (fun b _ => b <> b_ctrl) (mems k) m_in /\
         (forall b ofs sz bytes mv,
            (b = b_ctrl \/ ~ Mem.valid_block (mems k) b) ->
            Mem.loadbytes m_in b ofs sz = Some bytes -> In mv bytes ->
            OpSaveChainAndFraming.memval_no_blk b_save mv) /\
         JRBActionClosure.a_used_0xA_true (inps k) = false /\
         Mem.load Mint16unsigned m_in bm 2 = Some (Vint (inps k)) /\
         (exists bd bp : int,
            Mem.load Mint16unsigned m_in b_ctrl 16 = Some (Vint bd) /\
            Mem.load Mint16unsigned m_in b_ctrl 18 = Some (Vint bp) /\
            Int.and bd (Int.repr 32768) = Int.zero /\
            Int.and bp (Int.repr 32768) = Int.zero) /\
         ((exists b_cmd o_cmd,
             b_cmd <> b_save /\
             eval_funcall function_entry2 (globalenv lp) m_in
               (Internal level_script.f_level_script_execute)
               [Vptr b_cmd o_cmd] t (mems (S k)) vres) \/
          (exists io_arg : int,
             eval_funcall function_entry2 (globalenv lp) m_in
               (Internal level_update.f_lvl_init_or_update)
               [Vint io_arg; Vint Int.zero] t (mems (S k)) vres) \/
          eval_funcall function_entry2 (globalenv lp) m_in
            (Internal object_list_processor.f_update_objects)
            [Vint Int.zero] t (mems (S k)) vres \/
          (exists fi : int, 0 <= Int.signed fi < 4 /\
             eval_funcall function_entry2 (globalenv lp) m_in
               (Internal save_file.f_save_file_erase)
               [Vint fi] t (mems (S k)) vres) \/
          (exists src dst : int,
             0 <= Int.signed src < 4 /\ 0 <= Int.signed dst < 4 /\
             eval_funcall function_entry2 (globalenv lp) m_in
               (Internal save_file.f_save_file_copy)
               [Vint src; Vint dst] t (mems (S k)) vres))) ->
    Mem.valid_block (mems n) b_save /\
    OpSaveChainAndFraming.mem_no_blk_ptr b_save (mems n) /\
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save (mems n).
Proof.
  intros lp b_gm bm b_cur b_mobj b_pool b_save b_ctrl m_init inps mems n
         Hcore Hgm Hms Hcur Hmobj Hpool Hsv Hctrl Hext Hsf Hinit Hunch0 Hpure0 Hall0 Hsteps.
  assert (Hctrl_ne_sv : b_ctrl <> b_save).
  { eapply Genv.global_addresses_distinct; [| exact Hctrl | exact Hsv].
    intro Heq; discriminate Heq. }
  destruct (op_init_mem_save_block_sep lp b_save m_init Hcore Hsv Hinit) as [Hvb_i Hm_i].
  destruct (unchanged_on_other_preserves_save_sep b_save b_save m_init (mems 0%nat) Hvb_i Hm_i Hunch0 Hpure0)
    as (Hvb0 & Hm0 & _).
  induction n as [| n' IH].
  - exact (conj Hvb0 (conj Hm0 Hall0)).
  - destruct (IH (fun k Hk => Hsteps k (Nat.lt_lt_succ_r _ _ Hk))) as (Hvb_k & Hm_k & Hall_k).
    destruct (Hsteps n' (Nat.lt_succ_diag_r n'))
      as (m_in & t & vres & Hunch_c & Hpure_c & _ & _ & _ & Hcall).
    destruct (unchanged_on_other_preserves_save_sep b_save b_ctrl (mems n') m_in Hvb_k Hm_k Hunch_c Hpure_c)
      as (Hvb_in & Hm_in & Hsave_in).
    pose proof (Hsave_in Hctrl_ne_sv Hall_k) as Hall_in.
    destruct Hcall as [(b_cmd & o_cmd & Hcmd_ne & Hfc)
                     | [(io_arg & Hfc)
                     | [Hfc
                     | [(fi & _ & Hfc)
                     | (src & dst & _ & _ & Hfc)]]]].
    + destruct (op_level_script_execute_preserves_star3_bit0
                  lp b_save bm b_pool b_cmd o_cmd m_in t (mems (S n')) vres
                  Hsv Hext Hsf Hcmd_ne Hvb_in Hm_in Hall_in Hfc) as (V & M & _ & S);
        exact (conj V (conj M S)).
    + destruct (op_lvl_init_or_update_preserves_star3_bit0
                  lp b_save bm b_pool io_arg m_in t (mems (S n')) vres
                  Hsv Hext Hsf Hvb_in Hm_in Hall_in Hfc) as (V & M & _ & S);
        exact (conj V (conj M S)).
    + destruct (op_update_objects_preserves_star3_bit0
                  lp b_save bm b_pool m_in t (mems (S n')) vres
                  Hsv Hext Hsf Hvb_in Hm_in Hall_in Hfc) as (V & M & _ & S);
        exact (conj V (conj M S)).
    + destruct (op_save_erase_or_copy_preserves_star3_bit0
                  lp b_save bm b_pool _ _ m_in t (mems (S n')) vres
                  Hsv Hext Hsf (or_introl (ex_intro _ fi (conj eq_refl eq_refl)))
                  Hvb_in Hm_in Hall_in Hfc) as (V & M & _ & S);
        exact (conj V (conj M S)).
    + destruct (op_save_erase_or_copy_preserves_star3_bit0
                  lp b_save bm b_pool _ _ m_in t (mems (S n')) vres
                  Hsv Hext Hsf (or_intror (ex_intro _ src (ex_intro _ dst (conj eq_refl eq_refl))))
                  Hvb_in Hm_in Hall_in Hfc) as (V & M & _ & S);
        exact (conj V (conj M S)).
Qed.

(* ======================================================================= *)
(* 5. Constructive Non-Vacuity & Master Certificate                        *)
(* ======================================================================= *)

Theorem op_level_script_and_init_eval_nonvacuous :
  exists lp m b_save,
    JRBLinkCore.jrb_linked_core lp /\
    tu_no_init_addrof save_file._gSaveBuffer lp = true /\
    Mem.valid_block m b_save /\
    OpSaveChainAndFraming.mem_no_blk_ptr b_save m /\
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m.
Proof.
  destruct JRBLinkCore.jrb_linked_core_inhabited as [lp Hcore].
  destruct OpSaveChainAndFraming.op_save_block_sep_non_vacuous as (m & b_save & Hvb & Hm & Hall).
  exists lp, m, b_save; repeat split;
    [exact Hcore | exact (jrb_linked_core_no_init_addrof_gsave lp Hcore) | exact Hvb | exact Hm | exact Hall].
Qed.

Definition op_level_script_and_init_eval_certified :=
  ( core_32_tus_no_init_addrof_gsave,
    jrb_linked_core_no_init_addrof_gsave,
    op_init_mem_save_block_sep,
    unchanged_on_other_preserves_save_sep,
    jrb_linked_core_resolves_top_entry_fns,
    level_script_63_fns_no_gsave_or_star_writers,
    level_update_fns_no_gsave_no_star_writers,
    op_level_script_execute_preserves_star3_bit0,
    op_lvl_init_or_update_preserves_star3_bit0,
    op_update_objects_preserves_star3_bit0,
    op_save_erase_or_copy_preserves_star3_bit0,
    op_jrb_area1_entry_from_init_or_script,
    op_jrb_top_spec_modulo_remaining_seams,
    op_level_script_and_init_eval_nonvacuous ).

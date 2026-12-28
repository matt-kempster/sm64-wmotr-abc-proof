(* ======================================================================= *)
(*  OpTopInit70.v                                                          *)
(*                                                                         *)
(*  Discharges `JRBTopAssembly.Remaining_1_InitMem_70TU_Invariants`        *)
(*  (Wave 1, Board `#391`): power-on `Genv.init_mem` invariants across     *)
(*  ALL 70 linked TUs of `JRBLinkFull.jrb_linked_full_70 lp`!              *)
(*                                                                         *)
(*  Exports a record-independent flat conjunction **`op_top_init_70`**     *)
(*  matching every single conjunct of `Remaining_1_InitMem_70TU_Invariants`*)
(*  (zero circular dependency on `JRBTopAssembly.v`!).                     *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Memdata Memory Globalenvs Linking.
From compcert.cfrontend Require Import Ctypes Clight.

From SM64.Generated Require
  mario level_update level_script object_list_processor save_file
  math_util interaction area surface_collision level_main_scripts.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpLevelScriptAndInitEval.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. 70-TU `Init_addrof` Absence for All 4 Pointer-Isolated Blocks        *)
(* ----------------------------------------------------------------------- *)

Definition top_init_isolated_4_ids : list ident :=
  [ save_file._gSaveBuffer;
    save_file._save_file_collect_star_or_key;
    save_file._save_file_set_star_flags;
    save_file._osEepromLongWrite;
    math_util._gSineTable ].

(** Zero `Init_addrof` references to `_gSaveBuffer`,
    `_save_file_collect_star_or_key`, `_save_file_set_star_flags`, or
    `_gSineTable` across ALL 70 linked TUs of `JRBLinkFull.jrb_full_70_tus`! *)
Theorem full70_no_init_addrof_isolated_4 :
  List.length jrb_full_70_tus = 70%nat /\
  forallb (fun p => forallb (fun id0 => tu_no_init_addrof id0 p) top_init_isolated_4_ids)
    jrb_full_70_tus = true.
Proof. split; [exact jrb_full_70_counts | vm_compute; reflexivity]. Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Link-Chain Preservation of `tu_no_init_addrof`                       *)
(* ----------------------------------------------------------------------- *)

Local Lemma ti_link_varinit_no_addrof :
  forall id0 v1 v2 v,
    forallb (init_data_no_addrof id0) v1 = true ->
    forallb (init_data_no_addrof id0) v2 = true ->
    link_varinit v1 v2 = Some v ->
    forallb (init_data_no_addrof id0) v = true.
Proof.
  intros id0 v1 v2 v H1 H2 Hlk; unfold link_varinit in Hlk.
  destruct (classify_init v1); destruct (classify_init v2); inv Hlk; try assumption;
    repeat match goal with H : (if ?c then _ else _) = Some _ |- _ => destruct c; inv H end;
    try assumption; reflexivity.
Qed.

Local Lemma ti_link_def_no_addrof :
  forall id0 (gd1 gd2 gd : globdef fundef type),
    globdef_no_init_addrof id0 gd1 = true ->
    globdef_no_init_addrof id0 gd2 = true ->
    link gd1 gd2 = Some gd ->
    globdef_no_init_addrof id0 gd = true.
Proof.
  Local Transparent Linker_def Linker_vardef.
  intros id0 [f1 | v1] [f2 | v2] gd H1 H2 Hlk;
    unfold link, Linker_def, link_def in Hlk; cbn in H1, H2, Hlk; try discriminate.
  - destruct (link f1 f2); [inv Hlk; reflexivity | discriminate].
  - unfold link, Linker_vardef, link_vardef in Hlk.
    destruct (link (gvar_info v1) (gvar_info v2)); [| discriminate].
    destruct (link (gvar_init v1) (gvar_init v2)) as [init |] eqn:Ei; [| discriminate].
    destruct (_ && _); [inv Hlk | discriminate].
    exact (ti_link_varinit_no_addrof id0 _ _ _ H1 H2 Ei).
Qed.

(* Direct `prog_defmap` preservation via `link_prog_merge` *)
Local Lemma ti_link_defmap_no_addrof :
  forall id0 (p1 p2 p : Clight.program),
    tu_no_init_addrof id0 p1 = true ->
    tu_no_init_addrof id0 p2 = true ->
    link p1 p2 = Some p ->
    tu_no_init_addrof id0 p = true.
Proof.
  Local Transparent Ctypes.Linker_program Linking.Linker_prog.
  intros id0 p1 p2 p H1 H2 Hlk.
  assert (Hdm1 : forall id gd, (prog_defmap p1) ! id = Some gd -> globdef_no_init_addrof id0 gd = true).
  { intros id gd Hg; pose proof (in_prog_defmap _ _ Hg) as Hin.
    unfold tu_no_init_addrof in H1; rewrite forallb_forall in H1; exact (H1 _ Hin). }
  assert (Hdm2 : forall id gd, (prog_defmap p2) ! id = Some gd -> globdef_no_init_addrof id0 gd = true).
  { intros id gd Hg; pose proof (in_prog_defmap _ _ Hg) as Hin.
    unfold tu_no_init_addrof in H2; rewrite forallb_forall in H2; exact (H2 _ Hin). }
  unfold tu_no_init_addrof; apply forallb_forall; intros [id gd] Hin.
  unfold link in Hlk; cbn in Hlk; unfold Ctypes.link_program in Hlk.
  repeat match goal with H : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate end.
  inv Hlk.
  match goal with Ho : link _ _ = Some _ |- _ =>
    unfold link in Ho; cbn in Ho; unfold Linking.link_prog in Ho;
    repeat match goal with H : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate end;
    inv Ho; cbn [prog_defs AST.prog_defs program_of_program] in Hin;
    apply PTree.elements_complete in Hin;
    rewrite PTree.gcombine in Hin by reflexivity
  end.
  unfold link_prog_merge in Hin.
  destruct ((prog_defmap p1) ! id) as [g1 |] eqn:E1;
    destruct ((prog_defmap p2) ! id) as [g2 |] eqn:E2; cbn in Hin; try discriminate.
  - exact (ti_link_def_no_addrof id0 g1 g2 gd (Hdm1 _ _ E1) (Hdm2 _ _ E2) Hin).
  - inv Hin; exact (Hdm1 _ _ E1).
  - inv Hin; exact (Hdm2 _ _ E2).
Qed.

Local Lemma ti_link_chain_no_addrof :
  forall id0 l p lp,
    tu_no_init_addrof id0 p = true ->
    forallb (tu_no_init_addrof id0) l = true ->
    link_chain p l = Some lp ->
    tu_no_init_addrof id0 lp = true.
Proof.
  intros id0 l; induction l as [| q l' IH]; intros p lp Hp Hl Hch; cbn [forallb link_chain] in Hl, Hch.
  - inv Hch; exact Hp.
  - apply andb_true_iff in Hl as [Hq Hl'].
    destruct (link p q) as [pq |] eqn:Hpq; [| discriminate Hch].
    exact (IH pq lp (ti_link_defmap_no_addrof id0 p q pq Hp Hq Hpq) Hl' Hch).
Qed.

Lemma jrb_linked_full_70_no_init_addrof :
  forall lp id0,
    jrb_linked_full_70 lp ->
    In id0 top_init_isolated_4_ids ->
    tu_no_init_addrof id0 lp = true.
Proof.
  intros lp id0 H70 Hin.
  pose proof (proj2 full70_no_init_addrof_isolated_4) as Hall.
  rewrite forallb_forall in Hall.
  unfold jrb_linked_full_70 in H70.
  apply (ti_link_chain_no_addrof id0 (jrb_core_rest ++ jrb_full_ng37 ++ [level_main_scripts.prog]) mario.prog lp); [| | exact H70].
  - specialize (Hall mario.prog (or_introl eq_refl)).
    rewrite forallb_forall in Hall; exact (Hall id0 Hin).
  - apply forallb_forall; intros q Hq.
    specialize (Hall q (or_intror Hq)).
    rewrite forallb_forall in Hall; exact (Hall id0 Hin).
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. `Genv.init_mem` -> `Mem.valid_block` & `spec_mem_no_blk`             *)
(* ----------------------------------------------------------------------- *)

Local Lemma ti_encode_val_no_blk :
  forall b0 ch v mv,
    (match v with Vptr b _ => b <> b0 | _ => True end) ->
    In mv (encode_val ch v) ->
    match mv with Fragment (Vptr b _) _ _ => b <> b0 | _ => True end.
Proof.
  intros b0 ch v mv Hv Hin; destruct ch, v; cbn in Hin;
    repeat (destruct Hin as [<- | Hin]; [try exact I; try exact Hv |]); try contradiction;
    try (apply in_repeat in Hin || apply repeat_spec in Hin; subst; exact I).
Qed.

Local Lemma ti_loadbytes_single :
  forall m b ofs n bytes mv,
    Mem.loadbytes m b ofs n = Some bytes ->
    In mv bytes ->
    exists o, ofs <= o < ofs + n /\ Mem.loadbytes m b o 1 = Some [mv].
Proof.
  intros m b ofs n bytes mv Hlb Hin.
  destruct (In_nth bytes mv Undef Hin) as (k & Hk & <-).
  pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb) as Hlen.
  assert (Hlb1 : Mem.loadbytes m b ofs (Z.of_nat k + (n - Z.of_nat k)) = Some bytes)
    by (replace (Z.of_nat k + (n - Z.of_nat k)) with n by lia; exact Hlb).
  destruct (Mem.loadbytes_split _ _ _ (Z.of_nat k) (n - Z.of_nat k) _ Hlb1 ltac:(lia) ltac:(lia))
    as (b1 & b2 & Hb1 & Hb2 & Ecat).
  assert (Hb2' : Mem.loadbytes m b (ofs + Z.of_nat k) (1 + (n - Z.of_nat k - 1)) = Some b2)
    by (replace (1 + (n - Z.of_nat k - 1)) with (n - Z.of_nat k) by lia; exact Hb2).
  destruct (Mem.loadbytes_split _ _ _ 1 (n - Z.of_nat k - 1) _ Hb2' ltac:(lia) ltac:(lia))
    as (bm & b3 & Hbm & _ & Ecat2).
  pose proof (Mem.loadbytes_length _ _ _ _ _ Hb1) as L1;
  pose proof (Mem.loadbytes_length _ _ _ _ _ Hbm) as Lm.
  destruct bm as [| m0 [|]]; cbn in Lm; try lia.
  exists (ofs + Z.of_nat k); split; [lia |].
  assert (Em0 : nth k bytes Undef = m0)
    by (rewrite Ecat, Ecat2, app_nth2 by lia; replace (k - List.length b1)%nat with 0%nat by lia; reflexivity).
  rewrite Em0; exact Hbm.
Qed.

Local Lemma ti_mem_store_no_blk :
  forall b0 ch m b ofs v m',
    spec_mem_no_blk b0 m ->
    (match v with Vptr bp _ => bp <> b0 | _ => True end) ->
    Mem.store ch m b ofs v = Some m' ->
    spec_mem_no_blk b0 m'.
Proof.
  intros b0 ch m b ofs v m' Hm Hv Hst b2 o2 n bytes mv Hlb Hin.
  destruct (ti_loadbytes_single _ _ _ _ _ _ Hlb Hin) as (o & _ & Ho).
  destruct (peq b2 b) as [-> | Hne].
  - destruct (Z_le_gt_dec (o + 1) ofs) as [H1 | H1].
    + rewrite (Mem.loadbytes_store_other _ _ _ _ _ _ Hst b o 1 (or_intror (or_intror (or_introl H1)))) in Ho.
      exact (Hm _ _ _ _ _ Ho (or_introl eq_refl)).
    + destruct (Z_le_gt_dec (ofs + size_chunk ch) o) as [H2 | H2].
      * rewrite (Mem.loadbytes_store_other _ _ _ _ _ _ Hst b o 1 (or_intror (or_intror (or_intror H2)))) in Ho.
        exact (Hm _ _ _ _ _ Ho (or_introl eq_refl)).
      * pose proof (Mem.loadbytes_store_same _ _ _ _ _ _ Hst) as Hsame.
        assert (Hsplit : Mem.loadbytes m' b ofs (size_chunk ch) = Some (encode_val ch v)) by exact Hsame.
        assert (Hpos : 0 <= o - ofs < size_chunk ch) by lia.
        assert (Hrem : 1 <= size_chunk ch - (o - ofs)) by lia.
        assert (Hsp1 : Mem.loadbytes m' b ofs ((o - ofs) + (size_chunk ch - (o - ofs))) = Some (encode_val ch v))
          by (replace ((o - ofs) + (size_chunk ch - (o - ofs))) with (size_chunk ch) by lia; exact Hsplit).
        destruct (Mem.loadbytes_split _ _ _ (o - ofs) (size_chunk ch - (o - ofs)) _ Hsp1 ltac:(lia) ltac:(lia))
          as (l1 & l2 & _ & Hl2 & E1).
        assert (Hsp2 : Mem.loadbytes m' b (ofs + (o - ofs)) (1 + (size_chunk ch - (o - ofs) - 1)) = Some l2)
          by (replace (1 + (size_chunk ch - (o - ofs) - 1)) with (size_chunk ch - (o - ofs)) by lia; exact Hl2).
        destruct (Mem.loadbytes_split _ _ _ 1 (size_chunk ch - (o - ofs) - 1) _ Hsp2 ltac:(lia) ltac:(lia))
          as (lm & l3 & Hlm & _ & E2).
        replace (ofs + (o - ofs)) with o in Hlm by lia.
        rewrite Ho in Hlm; injection Hlm as <-.
        apply (ti_encode_val_no_blk b0 ch v mv Hv).
        rewrite E1, E2; apply in_or_app; right; apply in_or_app; left; left; reflexivity.
  - rewrite (Mem.loadbytes_store_other _ _ _ _ _ _ Hst b2 o 1 (or_introl Hne)) in Ho.
    exact (Hm _ _ _ _ _ Ho (or_introl eq_refl)).
Qed.

Local Lemma ti_mem_alloc_no_blk :
  forall b0 m lo hi m' b1,
    spec_mem_no_blk b0 m ->
    Mem.alloc m lo hi = (m', b1) ->
    spec_mem_no_blk b0 m'.
Proof.
  intros b0 m lo hi m' b1 Hm Hal b2 o2 n bytes mv Hlb Hin.
  destruct (peq b2 b1) as [-> | Hne];
    [rewrite (Mem.loadbytes_alloc_same _ _ _ _ _ Hal _ _ _ _ Hlb Hin); exact I |].
  destruct (Z_le_gt_dec n 0) as [Hle | Hgt];
    [rewrite (Mem.loadbytes_empty _ _ _ _ Hle) in Hlb; inv Hlb; contradiction |].
  assert (Hvb : Mem.valid_block m b2).
  { pose proof (Mem.loadbytes_range_perm _ _ _ _ _ Hlb o2 ltac:(lia)) as Hp.
    apply Mem.perm_valid_block in Hp.
    destruct (Mem.valid_block_alloc_inv _ _ _ _ _ Hal _ Hp); [contradiction | assumption]. }
  rewrite (Mem.loadbytes_alloc_unchanged _ _ _ _ _ Hal _ _ _ Hvb) in Hlb.
  exact (Hm _ _ _ _ _ Hlb Hin).
Qed.

Local Lemma ti_mem_drop_perm_no_blk :
  forall b0 m b lo hi p m',
    spec_mem_no_blk b0 m ->
    Mem.drop_perm m b lo hi p = Some m' ->
    spec_mem_no_blk b0 m'.
Proof.
  intros b0 m b lo hi p m' Hm Hdr b2 o2 n bytes mv Hlb Hin.
  destruct (ti_loadbytes_single _ _ _ _ _ _ Hlb Hin) as (o & _ & Ho).
  pose proof (Mem.loadbytes_range_perm _ _ _ _ _ Ho o ltac:(lia)) as Hp.
  assert (Hcond : b2 <> b \/ o + 1 <= lo \/ hi <= o \/ perm_order p Readable).
  { destruct (peq b2 b) as [-> | Hne]; [| left; exact Hne].
    destruct (Z_le_gt_dec (o + 1) lo) as [H1 | H1]; [right; left; exact H1 |].
    destruct (Z_le_gt_dec hi o) as [H2 | H2]; [right; right; left; exact H2 |].
    right; right; right; exact (Mem.perm_drop_2 _ _ _ _ _ _ Hdr o Cur Readable ltac:(lia) Hp). }
  rewrite (Mem.loadbytes_drop _ _ _ _ _ _ Hdr b2 o 1 Hcond) in Ho.
  exact (Hm _ _ _ _ _ Ho (or_introl eq_refl)).
Qed.

Local Lemma ti_store_zeros_no_blk :
  forall b0 m b p n m',
    spec_mem_no_blk b0 m ->
    store_zeros m b p n = Some m' ->
    spec_mem_no_blk b0 m'.
Proof.
  intros b0 m b p n; pattern m, b, p, n, (store_zeros m b p n); apply store_zeros_ind; clear m b p n.
  - intros m b p n _ _ m' Hm Heq; inv Heq; exact Hm.
  - intros m b p n _ _ m1 Hst IH m' Hm Heq.
    apply IH; [exact (ti_mem_store_no_blk b0 Mint8unsigned m b p Vzero m1 Hm I Hst) | exact Heq].
  - intros; discriminate.
Qed.

Local Lemma ti_store_init_data_no_blk :
  forall (ge : Genv.t fundef type) id0 b0 m b p d m',
    Genv.find_symbol ge id0 = Some b0 ->
    init_data_no_addrof id0 d = true ->
    spec_mem_no_blk b0 m ->
    Genv.store_init_data ge m b p d = Some m' ->
    spec_mem_no_blk b0 m'.
Proof.
  intros ge id0 b0 m b p d m' Hsym Hd Hm Hst; destruct d; cbn in Hd, Hst;
    try (eapply ti_mem_store_no_blk; [exact Hm | | exact Hst]; exact I).
  - inv Hst; exact Hm.
  - destruct (Genv.find_symbol ge i) as [b' |] eqn:Eb'; [| discriminate].
    apply negb_true_iff, Pos.eqb_neq in Hd.
    eapply ti_mem_store_no_blk; [exact Hm | | exact Hst].
    cbn; eapply Genv.global_addresses_distinct; [exact Hd | exact Eb' | exact Hsym].
Qed.

Local Lemma ti_store_init_data_list_no_blk :
  forall (ge : Genv.t fundef type) id0 b0 idl m b p m',
    Genv.find_symbol ge id0 = Some b0 ->
    forallb (init_data_no_addrof id0) idl = true ->
    spec_mem_no_blk b0 m ->
    Genv.store_init_data_list ge m b p idl = Some m' ->
    spec_mem_no_blk b0 m'.
Proof.
  intros ge id0 b0; induction idl as [| d idl IH]; intros m b p m' Hsym Hall Hm Hst; cbn in Hall, Hst.
  - inv Hst; exact Hm.
  - apply andb_true_iff in Hall as [Hd Hall'].
    destruct (Genv.store_init_data ge m b p d) as [m1 |] eqn:E1; [| discriminate].
    exact (IH m1 b (p + init_data_size d) m' Hsym Hall'
             (ti_store_init_data_no_blk ge id0 b0 m b p d m1 Hsym Hd Hm E1) Hst).
Qed.

Local Lemma ti_alloc_globals_no_blk :
  forall (ge : Genv.t fundef type) id0 b0 gl m m',
    Genv.find_symbol ge id0 = Some b0 ->
    forallb (fun '(_, gd) => globdef_no_init_addrof id0 gd) gl = true ->
    spec_mem_no_blk b0 m ->
    Genv.alloc_globals ge m gl = Some m' ->
    spec_mem_no_blk b0 m'.
Proof.
  intros ge id0 b0; induction gl as [| [id gd] gl IH]; intros m m' Hsym Hall Hm Hal;
    cbn [forallb Genv.alloc_globals] in Hall, Hal.
  - inv Hal; exact Hm.
  - apply andb_true_iff in Hall as [Hgd Hall'].
    destruct (Genv.alloc_global ge m (id, gd)) as [m1 |] eqn:Eg; [| discriminate].
    apply (IH m1 m' Hsym Hall'); [| exact Hal].
    unfold Genv.alloc_global in Eg; destruct gd as [f | v].
    + destruct (Mem.alloc m 0 1) as [m_a b_a] eqn:Ea.
      exact (ti_mem_drop_perm_no_blk b0 _ _ _ _ _ _ (ti_mem_alloc_no_blk b0 _ _ _ _ _ Hm Ea) Eg).
    + destruct (Mem.alloc m 0 (init_data_list_size (gvar_init v))) as [m_a b_a] eqn:Ea.
      destruct (store_zeros m_a b_a 0 (init_data_list_size (gvar_init v))) as [m_z |] eqn:Ez; [| discriminate].
      destruct (Genv.store_init_data_list ge m_z b_a 0 (gvar_init v)) as [m_i |] eqn:Ei; [| discriminate].
      eapply ti_mem_drop_perm_no_blk; [| exact Eg].
      eapply ti_store_init_data_list_no_blk; [exact Hsym | exact Hgd | | exact Ei].
      eapply ti_store_zeros_no_blk; [| exact Ez].
      eapply ti_mem_alloc_no_blk; [exact Hm | exact Ea].
Qed.

Lemma full70_init_mem_isolated_block :
  forall lp m_init id0 b0,
    jrb_linked_full_70 lp ->
    In id0 top_init_isolated_4_ids ->
    Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    Genv.init_mem (program_of_program lp) = Some m_init ->
    Mem.valid_block m_init b0 /\ spec_mem_no_blk b0 m_init.
Proof.
  intros lp m_init id0 b0 H70 Hin Hsym Hinit.
  split.
  - unfold Mem.valid_block; rewrite <- (Genv.init_mem_genv_next _ Hinit).
    exact (Genv.genv_symb_range (globalenv lp) id0 Hsym).
  - pose proof (jrb_linked_full_70_no_init_addrof lp id0 H70 Hin) as Hno.
    eapply (ti_alloc_globals_no_blk (globalenv lp) id0 b0 (AST.prog_defs (program_of_program lp)) Mem.empty m_init);
      [exact Hsym | exact Hno | | exact Hinit].
    intros b o n bytes mv Hlb Hmb.
    destruct (zlt 0 n) as [Hpos | Hnle].
    + exfalso; exact (Mem.perm_empty b o Cur Readable (Mem.loadbytes_range_perm _ _ _ _ _ Hlb o ltac:(lia))).
    + assert (Hle : n <= 0) by lia; rewrite (Mem.loadbytes_empty _ _ _ _ Hle) in Hlb; inv Hlb; contradiction.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Symbol Resolution & Power-On Load Helpers                            *)
(* ----------------------------------------------------------------------- *)

Local Lemma ti_link_chain_lo_start :
  forall l p lp, link_chain p l = Some lp -> linkorder p lp.
Proof.
  induction l as [| q l' IH]; intros p lp Hch; cbn [link_chain] in Hch.
  - inv Hch; apply linkorder_refl.
  - destruct (link p q) as [pq |] eqn:Hlk; [| discriminate Hch].
    exact (linkorder_trans _ _ _ (proj1 (link_linkorder _ _ _ Hlk)) (IH pq lp Hch)).
Qed.

Local Lemma ti_link_chain_member_lo :
  forall l p lp q, In q l -> link_chain p l = Some lp -> linkorder q lp.
Proof.
  induction l as [| r l' IH]; intros p lp q Hin Hch; [contradiction |].
  cbn [link_chain] in Hch; destruct (link p r) as [pr |] eqn:Hlk; [| discriminate Hch].
  destruct Hin as [-> | Hr].
  - exact (linkorder_trans _ _ _ (proj2 (link_linkorder _ _ _ Hlk)) (ti_link_chain_lo_start l' pr lp Hch)).
  - exact (IH pr lp q Hr Hch).
Qed.

Lemma jrb_full_70_LO_tu :
  forall q lp,
    jrb_linked_full_70 lp ->
    In q jrb_full_70_tus ->
    linkorder q lp.
Proof.
  intros q lp H70 Hin.
  unfold jrb_full_70_tus, jrb_full_tus, jrb_core_tus in Hin.
  destruct (in_app_or _ _ _ Hin) as [H69_in | Hlms].
  - destruct (jrb_linked_full_70_prefix lp H70) as (lp69 & H69 & Hlo69).
    apply (linkorder_trans q lp69 lp); [| exact Hlo69].
    destruct (in_app_or _ _ _ H69_in) as [Hcore | Hng37].
    + destruct (in_inv Hcore) as [<- | Hrest].
      * exact (ti_link_chain_lo_start (jrb_core_rest ++ jrb_full_ng37) mario.prog lp69 H69).
      * apply (ti_link_chain_member_lo (jrb_core_rest ++ jrb_full_ng37) mario.prog lp69 q);
          [apply in_or_app; left; exact Hrest | exact H69].
    + apply (ti_link_chain_member_lo (jrb_core_rest ++ jrb_full_ng37) mario.prog lp69 q);
        [apply in_or_app; right; exact Hng37 | exact H69].
  - destruct Hlms as [<- | []].
    exact (jrb_full_70_LO_lms lp H70).
Qed.

Lemma lo_resolves_symbol :
  forall (tu lp : Clight.program) id gd,
    linkorder tu lp ->
    (prog_defmap tu) ! id = Some gd ->
    exists b, Genv.find_symbol (globalenv lp) id = Some b.
Proof.
  intros tu lp id gd [LO_ast _] Hdm.
  destruct (prog_defmap_linkorder _ _ _ _ LO_ast Hdm) as (gd' & Hlp & _).
  exact (Genv.find_symbol_exists (program_of_program lp) id gd' (in_prog_defmap _ _ Hlp)).
Qed.

Local Lemma ti_link_chain_norepet :
  forall l p lp, l <> [] -> link_chain p l = Some lp -> list_norepet (prog_defs_names lp).
Proof.
  Local Transparent Ctypes.Linker_program Linking.Linker_prog.
  assert (Hlk_nr : forall (p1 p2 p : Clight.program),
            link p1 p2 = Some p -> list_norepet (prog_defs_names p)).
  { intros p1 p2 p H; unfold link in H; cbn in H; unfold Ctypes.link_program in H;
      repeat match goal with H0 : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate end;
      inv H; unfold prog_defs_names; cbn [prog_defs AST.prog_defs program_of_program];
      lazymatch goal with Ho : link _ _ = Some ?p0 |- context [AST.prog_defs ?p0] =>
        clear -Ho; unfold link in Ho; cbn in Ho; unfold Linking.link_prog in Ho;
        repeat match goal with H0 : match ?x with _ => _ end = Some _ |- _ => destruct x; try discriminate end;
        inv Ho; cbn [AST.prog_defs]; exact (PTree.elements_keys_norepet _) end. }
  induction l as [| q l' IH]; intros p lp Hne Hch; [contradiction |].
  cbn [link_chain] in Hch; destruct (link p q) as [pq |] eqn:Hlk; [| discriminate Hch].
  destruct l' as [| q2 l'']; cbn [link_chain] in Hch.
  - inv Hch; exact (Hlk_nr p q lp Hlk).
  - exact (IH pq lp ltac:(discriminate) Hch).
Qed.

Lemma lo_resolves_gvar_init_def :
  forall (tu lp : Clight.program) id gv,
    list_norepet (prog_defs_names lp) ->
    linkorder tu lp ->
    (prog_defmap tu) ! id = Some (Gvar gv) ->
    gvar_init gv <> [] ->
    (forall sz, gvar_init gv <> [Init_space sz]) ->
    exists b gv',
      Genv.find_symbol (globalenv lp) id = Some b /\
      Genv.find_var_info (globalenv lp) b = Some gv' /\
      gvar_init gv' = gvar_init gv /\
      gvar_volatile gv' = gvar_volatile gv.
Proof.
  Local Transparent Linker_vardef Linker_varinit.
  intros tu lp id gv Hnr [LO_ast _] Hdm Hne Hnosp.
  destruct (prog_defmap_linkorder _ _ _ _ LO_ast Hdm) as (gd' & Hlp & Hlg).
  inversion Hlg as [| ? gv' Hgv]; subst.
  destruct (Genv.find_def_symbol (program_of_program lp) id (Gvar gv')) as [Hfd _].
  destruct (Hfd Hlp) as (b & Hsym & Hdef).
  exists b, gv'; split; [exact Hsym |].
  split; [exact (proj2 (Genv.find_var_info_iff (globalenv lp) b gv') Hdef) |].
  destruct Hgv as [? ? i1 i2 ? ? _ Hi]; cbn in Hne, Hnosp |- *.
  split; [| reflexivity].
  inversion Hi; subst; [reflexivity | contradiction | exfalso; exact (Hnosp _ eq_refl)].
Qed.

Local Definition id_eqb_init (a b : init_data) : bool :=
  match a, b with
  | Init_space x, Init_space y => Z.eqb x y
  | _, _ => false
  end.

Definition tu_gvar_space_or_ext (id0 : ident) (sz : Z) (p : Clight.program) : bool :=
  forallb (fun '(id, gd) =>
    if Pos.eqb id id0 then
      match gd with
      | Gvar gv =>
          match gvar_init gv with
          | [] => true
          | [Init_space s] => Z.eqb s sz
          | _ => false
          end
      | Gfun _ => false
      end
    else true) (prog_defs p).

Local Lemma ti_link_chain_space_or_ext :
  forall id0 sz l p lp,
    tu_gvar_space_or_ext id0 sz p = true ->
    forallb (tu_gvar_space_or_ext id0 sz) l = true ->
    link_chain p l = Some lp ->
    tu_gvar_space_or_ext id0 sz lp = true.
Proof.
  Local Transparent Ctypes.Linker_program Linking.Linker_prog Linker_def Linker_vardef Linker_varinit.
  assert (Hstep : forall id0 sz (p1 p2 p : Clight.program),
            tu_gvar_space_or_ext id0 sz p1 = true ->
            tu_gvar_space_or_ext id0 sz p2 = true ->
            link p1 p2 = Some p ->
            tu_gvar_space_or_ext id0 sz p = true).
  { intros id0 sz p1 p2 p H1 H2 Hlk.
    assert (D1 : forall gd, (prog_defmap p1) ! id0 = Some gd ->
                  match gd with Gvar gv => match gvar_init gv with [] => true | [Init_space s] => Z.eqb s sz | _ => false end | _ => false end = true).
    { intros gd Hg; pose proof (in_prog_defmap _ _ Hg) as Hin.
      unfold tu_gvar_space_or_ext in H1; rewrite forallb_forall in H1.
      specialize (H1 _ Hin); cbn in H1; rewrite Pos.eqb_refl in H1; exact H1. }
    assert (D2 : forall gd, (prog_defmap p2) ! id0 = Some gd ->
                  match gd with Gvar gv => match gvar_init gv with [] => true | [Init_space s] => Z.eqb s sz | _ => false end | _ => false end = true).
    { intros gd Hg; pose proof (in_prog_defmap _ _ Hg) as Hin.
      unfold tu_gvar_space_or_ext in H2; rewrite forallb_forall in H2.
      specialize (H2 _ Hin); cbn in H2; rewrite Pos.eqb_refl in H2; exact H2. }
    unfold tu_gvar_space_or_ext; apply forallb_forall; intros [id gd] Hin.
    destruct (Pos.eqb_spec id id0) as [-> | _]; [| reflexivity].
    unfold link in Hlk; cbn in Hlk; unfold Ctypes.link_program in Hlk.
    repeat match goal with H : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate end.
    inv Hlk; match goal with Ho : link _ _ = Some _ |- _ =>
      unfold link in Ho; cbn in Ho; unfold Linking.link_prog in Ho;
      repeat match goal with H : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate end;
      inv Ho; cbn [prog_defs AST.prog_defs program_of_program] in Hin;
      apply PTree.elements_complete in Hin; rewrite PTree.gcombine in Hin by reflexivity end.
    unfold link_prog_merge in Hin.
    destruct ((prog_defmap p1) ! id0) as [g1 |] eqn:E1;
      destruct ((prog_defmap p2) ! id0) as [g2 |] eqn:E2; cbn in Hin; try discriminate.
    - pose proof (D1 _ eq_refl) as Q1; pose proof (D2 _ eq_refl) as Q2.
      destruct g1 as [| v1]; [discriminate Q1 |]; destruct g2 as [| v2]; [discriminate Q2 |].
      unfold link_def, link, Linker_vardef, link_vardef in Hin.
      destruct (link (gvar_info v1) (gvar_info v2)); [| discriminate].
      destruct (link (gvar_init v1) (gvar_init v2)) as [init |] eqn:Ei; [| discriminate].
      destruct (eqb (gvar_readonly v1) (gvar_readonly v2) && eqb (gvar_volatile v1) (gvar_volatile v2)); [inv Hin | discriminate].
      cbn in Q1, Q2 |- *; unfold link, Linker_varinit, link_varinit in Ei.
      destruct (gvar_init v1) as [| [| | | | | | |] [|]]; try discriminate Q1;
      destruct (gvar_init v2) as [| [| | | | | | |] [|]]; try discriminate Q2;
        cbn in Ei, Q1, Q2;
        repeat (match goal with H : context [if ?c then _ else _] |- _ => destruct c end; try discriminate Ei);
        inv Ei; cbn; try exact Q1; try exact Q2; reflexivity.
    - inv Hin; exact (D1 _ eq_refl).
    - inv Hin; exact (D2 _ eq_refl). }
  intros id0 sz l; induction l as [| q l' IH]; intros p lp Hp Hl Hch; cbn [forallb link_chain] in Hl, Hch.
  - inv Hch; exact Hp.
  - apply andb_true_iff in Hl as [Hq Hl'].
    destruct (link p q) as [pq |] eqn:Hpq; [| discriminate Hch].
    exact (IH pq lp (Hstep id0 sz p q pq Hp Hq Hpq) Hl' Hch).
Qed.

Theorem full70_crs_camcoll_space2_or_ext :
  forallb (tu_gvar_space_or_ext area._gCurrCourseNum 2) jrb_full_70_tus = true /\
  forallb (tu_gvar_space_or_ext surface_collision._gCheckingSurfaceCollisionsForCamera 2) jrb_full_70_tus = true.
Proof. split; vm_compute; reflexivity. Qed.

Local Lemma lo_resolves_gvar_space2 :
  forall (tu lp : Clight.program) id gv,
    jrb_linked_full_70 lp ->
    forallb (tu_gvar_space_or_ext id 2) jrb_full_70_tus = true ->
    linkorder tu lp ->
    (prog_defmap tu) ! id = Some (Gvar gv) ->
    gvar_init gv = [Init_space 2] ->
    exists b gv',
      Genv.find_symbol (globalenv lp) id = Some b /\
      Genv.find_var_info (globalenv lp) b = Some gv' /\
      gvar_init gv' = [Init_space 2] /\
      gvar_volatile gv' = gvar_volatile gv.
Proof.
  Local Transparent Linker_vardef Linker_varinit.
  intros tu lp id gv H70 Hall [LO_ast _] Hdm Hgi.
  rewrite forallb_forall in Hall.
  assert (Hlp_ok : tu_gvar_space_or_ext id 2 lp = true).
  { unfold jrb_linked_full_70 in H70.
    apply (ti_link_chain_space_or_ext id 2 (jrb_core_rest ++ jrb_full_ng37 ++ [level_main_scripts.prog]) mario.prog lp);
      [exact (Hall mario.prog (or_introl eq_refl)) | | exact H70].
    apply forallb_forall; intros q Hq; exact (Hall q (or_intror Hq)). }
  destruct (prog_defmap_linkorder _ _ _ _ LO_ast Hdm) as (gd' & Hlp & Hlg).
  inversion Hlg as [| ? gv' Hgv]; subst.
  destruct (Genv.find_def_symbol (program_of_program lp) id (Gvar gv')) as [Hfd _].
  destruct (Hfd Hlp) as (b & Hsym & Hdef).
  exists b, gv'; split; [exact Hsym |].
  split; [exact (proj2 (Genv.find_var_info_iff (globalenv lp) b gv') Hdef) |].
  pose proof (in_prog_defmap _ _ Hlp) as Hin.
  unfold tu_gvar_space_or_ext in Hlp_ok; rewrite forallb_forall in Hlp_ok.
  specialize (Hlp_ok _ Hin); cbn in Hlp_ok; rewrite Pos.eqb_refl in Hlp_ok.
  destruct Hgv as [? ? i1 i2 ? ? _ Hi]; cbn in Hgi, Hlp_ok |- *.
  split; [| reflexivity].
  rewrite Hgi in Hi; inversion Hi; subst.
  - reflexivity.
  - destruct i2 as [| [| | | | | | |] [|]]; try contradiction; try discriminate Hlp_ok.
    apply Z.eqb_eq in Hlp_ok; subst; reflexivity.
Qed.

Lemma load_init_mem_int16s :
  forall (lp : Clight.program) (m_init : mem) (b : block) (gv : globvar type) (z : Z),
    Genv.init_mem (program_of_program lp) = Some m_init ->
    Genv.find_var_info (globalenv lp) b = Some gv ->
    gvar_init gv = [Init_int16 (Int.repr z)] ->
    gvar_volatile gv = false ->
    Mem.load Mint16signed m_init b 0 = Some (Vint (Int.sign_ext 16 (Int.repr z))).
Proof.
  intros lp m_init b gv z Hinit Hvi Hgi Hnv.
  pose proof (Genv.init_mem_characterization _ _ Hvi Hinit) as [_ [_ [Hld _]]].
  specialize (Hld Hnv); rewrite Hgi in Hld; cbn [Genv.load_store_init_data] in Hld.
  destruct Hld as [Hl _]; cbn in Hl.
  pose proof (Mem.load_int16_signed_unsigned m_init b 0) as Hsu.
  rewrite Hl in Hsu; cbn in Hsu; rewrite Int.sign_ext_zero_ext in Hsu by lia; exact Hsu.
Qed.

Lemma load_init_mem_space2_int16s_and_int8s :
  forall (lp : Clight.program) (m_init : mem) (b : block) (gv : globvar type),
    Genv.init_mem (program_of_program lp) = Some m_init ->
    Genv.find_var_info (globalenv lp) b = Some gv ->
    gvar_init gv = [Init_space 2] ->
    gvar_volatile gv = false ->
    Mem.load Mint16signed m_init b 0 = Some (Vint Int.zero) /\
    Mem.load Mint8signed m_init b 0 = Some (Vint Int.zero).
Proof.
  intros lp m_init b gv Hinit Hvi Hgi Hnv.
  pose proof (Genv.init_mem_characterization _ _ Hvi Hinit) as [_ [_ [_ Hlb]]].
  specialize (Hlb Hnv); rewrite Hgi in Hlb; cbn [init_data_list_size init_data_size] in Hlb.
  assert (Hlb2 : Mem.loadbytes m_init b 0 2 = Some [Byte Byte.zero; Byte Byte.zero])
    by (exact Hlb).
  split.
  - pose proof (Mem.loadbytes_load Mint16signed m_init b 0 _ Hlb2 (ex_intro _ 0 eq_refl)) as H.
    assert (Hd : decode_val Mint16signed [Byte Byte.zero; Byte Byte.zero] = Vint Int.zero)
      by (vm_compute; reflexivity).
    rewrite Hd in H; exact H.
  - destruct (Mem.loadbytes_split _ _ _ 1 1 _ Hlb2 ltac:(lia) ltac:(lia))
      as (b1 & b2 & Hb1 & _ & Ecat).
    pose proof (Mem.loadbytes_length _ _ _ _ _ Hb1) as L1.
    destruct b1 as [| x [|]]; cbn in L1; try lia.
    inv Ecat.
    pose proof (Mem.loadbytes_load Mint8signed m_init b 0 _ Hb1 (ex_intro _ 0 eq_refl)) as H.
    assert (Hd : decode_val Mint8signed [Byte Byte.zero] = Vint Int.zero)
      by (vm_compute; reflexivity).
    rewrite Hd in H; exact H.
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Main Exported Theorem Matching `Remaining_1_InitMem_70TU_Invariants` *)
(* ----------------------------------------------------------------------- *)

Local Ltac prove_in_tu :=
  unfold jrb_full_70_tus, jrb_full_tus, jrb_core_tus, jrb_core_rest;
  apply in_or_app; left; apply in_or_app; left;
  repeat lazymatch goal with
  | |- In ?x (?y :: ?tl) => first [constr_eq x y; apply in_eq | apply in_cons]
  end.

Theorem op_top_init_70 :
  forall lp b_save b_main m_init,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    Genv.find_symbol (globalenv lp) level_main_scripts._level_main_scripts_entry = Some b_main ->
    Genv.init_mem (program_of_program lp) = Some m_init ->
    exists b_collect b_set_sf b_sin b_sfn b_crs b_lvl b_area b_camcoll
           b_tbl_crs b_tbl_int b_tbl_ls,
      Genv.find_symbol (globalenv lp) save_file._save_file_collect_star_or_key = Some b_collect /\
      Genv.find_symbol (globalenv lp) save_file._save_file_set_star_flags = Some b_set_sf /\
      Genv.find_symbol (globalenv lp) math_util._gSineTable = Some b_sin /\
      Genv.find_symbol (globalenv lp) area._gCurrSaveFileNum = Some b_sfn /\
      Genv.find_symbol (globalenv lp) area._gCurrCourseNum = Some b_crs /\
      Genv.find_symbol (globalenv lp) area._gCurrLevelNum = Some b_lvl /\
      Genv.find_symbol (globalenv lp) area._gCurrAreaIndex = Some b_area /\
      Genv.find_symbol (globalenv lp) surface_collision._gCheckingSurfaceCollisionsForCamera = Some b_camcoll /\
      Genv.find_symbol (globalenv lp) save_file._gLevelToCourseNumTable = Some b_tbl_crs /\
      Genv.find_symbol (globalenv lp) interaction._sInteractionHandlers = Some b_tbl_int /\
      Genv.find_symbol (globalenv lp) level_script._LevelScriptJumpTable = Some b_tbl_ls /\
      Mem.valid_block m_init b_save /\ spec_mem_no_blk b_save m_init /\
      Mem.valid_block m_init b_collect /\ spec_mem_no_blk b_collect m_init /\
      Mem.valid_block m_init b_set_sf /\ spec_mem_no_blk b_set_sf m_init /\
      Mem.valid_block m_init b_sin /\ spec_mem_no_blk b_sin m_init /\
      Mem.load Mint16signed m_init b_sfn 0 = Some (Vint (Int.repr 1)) /\
      Mem.load Mint16signed m_init b_crs 0 = Some (Vint Int.zero) /\
      Mem.load Mint16signed m_init b_lvl 0 = Some (Vint (Int.repr 1)) /\
      Mem.load Mint8signed m_init b_camcoll 0 = Some (Vint Int.zero) /\
      spec_val_no_blk b_save (Vptr b_main Ptrofs.zero) /\
      spec_val_no_blk b_collect (Vptr b_main Ptrofs.zero) /\
      spec_val_no_blk b_set_sf (Vptr b_main Ptrofs.zero) /\
      Genv.find_funct_ptr (globalenv lp) b_main = None.
Proof.
  intros lp b_save b_main m_init H70 Hsv Hmain Hinit.
  assert (Hnr : list_norepet (prog_defs_names lp))
    by (exact (ti_link_chain_norepet (jrb_core_rest ++ jrb_full_ng37 ++ [level_main_scripts.prog]) mario.prog lp ltac:(intro Hc; apply (f_equal (@List.length _)) in Hc; rewrite !app_length in Hc; cbn [List.length] in Hc; lia) H70)).
  assert (LO_in : forall q,
    In q jrb_full_70_tus -> linkorder q lp) by (intros q Hq; exact (jrb_full_70_LO_tu q lp H70 Hq)).
  assert (LO_sf  : linkorder save_file.prog lp) by (apply LO_in; prove_in_tu).
  assert (LO_mu  : linkorder math_util.prog lp) by (apply LO_in; prove_in_tu).
  assert (LO_ar  : linkorder area.prog lp) by (apply LO_in; prove_in_tu).
  assert (LO_olp : linkorder object_list_processor.prog lp) by (apply LO_in; prove_in_tu).
  assert (LO_int : linkorder interaction.prog lp) by (apply LO_in; prove_in_tu).
  assert (LO_ls  : linkorder level_script.prog lp) by (apply LO_in; prove_in_tu).
  assert (LO_lms : linkorder level_main_scripts.prog lp) by (exact (jrb_full_70_LO_lms lp H70)).
  destruct (lo_resolves_symbol save_file.prog lp save_file._save_file_collect_star_or_key
              (Gfun (Internal save_file.f_save_file_collect_star_or_key)) LO_sf ltac:(vm_compute; reflexivity))
    as [b_collect Scol].
  destruct (lo_resolves_symbol save_file.prog lp save_file._save_file_set_star_flags
              (Gfun (Internal save_file.f_save_file_set_star_flags)) LO_sf ltac:(vm_compute; reflexivity))
    as [b_set_sf Sssf].
  destruct (lo_resolves_symbol math_util.prog lp math_util._gSineTable
              (Gvar math_util.v_gSineTable) LO_mu ltac:(vm_compute; reflexivity))
    as [b_sin Ssin].
  destruct (lo_resolves_gvar_init_def area.prog lp area._gCurrSaveFileNum area.v_gCurrSaveFileNum
              Hnr LO_ar ltac:(vm_compute; reflexivity) ltac:(discriminate) ltac:(intros ? H; discriminate H))
    as (b_sfn & gv_sfn & Ssfn & Vis & Gis & Nvs).
  destruct (lo_resolves_gvar_space2 area.prog lp area._gCurrCourseNum area.v_gCurrCourseNum
              H70 (proj1 full70_crs_camcoll_space2_or_ext) LO_ar ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity))
    as (b_crs & gv_crs & Scrs & Vic & Gic & Nvc).
  destruct (lo_resolves_gvar_init_def area.prog lp area._gCurrLevelNum area.v_gCurrLevelNum
              Hnr LO_ar ltac:(vm_compute; reflexivity) ltac:(discriminate) ltac:(intros ? H; discriminate H))
    as (b_lvl & gv_lvl & Slvl & Vil & Gil & Nvl).
  destruct (lo_resolves_symbol area.prog lp area._gCurrAreaIndex
              (Gvar area.v_gCurrAreaIndex) LO_ar ltac:(vm_compute; reflexivity))
    as [b_area Sarea].
  destruct (lo_resolves_gvar_space2 object_list_processor.prog lp
              object_list_processor._gCheckingSurfaceCollisionsForCamera
              object_list_processor.v_gCheckingSurfaceCollisionsForCamera
              H70 (proj2 full70_crs_camcoll_space2_or_ext) LO_olp ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity))
    as (b_camcoll & gv_cam & Scam & Vicam & Gicam & Nvcam).
  destruct (lo_resolves_symbol save_file.prog lp save_file._gLevelToCourseNumTable
              (Gvar save_file.v_gLevelToCourseNumTable) LO_sf ltac:(vm_compute; reflexivity))
    as [b_tbl_crs Stcrs].
  destruct (lo_resolves_symbol interaction.prog lp interaction._sInteractionHandlers
              (Gvar interaction.v_sInteractionHandlers) LO_int ltac:(vm_compute; reflexivity))
    as [b_tbl_int Stint].
  destruct (lo_resolves_symbol level_script.prog lp level_script._LevelScriptJumpTable
              (Gvar level_script.v_LevelScriptJumpTable) LO_ls ltac:(vm_compute; reflexivity))
    as [b_tbl_ls Stls].
  destruct (full70_init_mem_isolated_block lp m_init save_file._gSaveBuffer b_save H70 ltac:(simpl; tauto) Hsv Hinit) as [Vsv Nsv].
  destruct (full70_init_mem_isolated_block lp m_init save_file._save_file_collect_star_or_key b_collect H70 ltac:(simpl; tauto) Scol Hinit) as [Vcol Ncol].
  destruct (full70_init_mem_isolated_block lp m_init save_file._save_file_set_star_flags b_set_sf H70 ltac:(simpl; tauto) Sssf Hinit) as [Vssf Nssf].
  destruct (full70_init_mem_isolated_block lp m_init math_util._gSineTable b_sin H70 ltac:(simpl; tauto) Ssin Hinit) as [Vsin Nsin].
  pose proof (load_init_mem_int16s lp m_init b_sfn gv_sfn 1 Hinit Vis Gis Nvs) as Lsfn.
  change (Int.sign_ext 16 (Int.repr 1)) with (Int.repr 1) in Lsfn.
  pose proof (load_init_mem_int16s lp m_init b_lvl gv_lvl 1 Hinit Vil Gil Nvl) as Llvl.
  change (Int.sign_ext 16 (Int.repr 1)) with (Int.repr 1) in Llvl.
  pose proof (proj1 (load_init_mem_space2_int16s_and_int8s lp m_init b_crs gv_crs Hinit Vic Gic Nvc)) as Lcrs.
  pose proof (proj2 (load_init_mem_space2_int16s_and_int8s lp m_init b_camcoll gv_cam Hinit Vicam Gicam Nvcam)) as Lcam.
  assert (Hff_none : Genv.find_funct_ptr (globalenv lp) b_main = None).
  { destruct (lo_resolves_gvar_init_def level_main_scripts.prog lp
                level_main_scripts._level_main_scripts_entry
                level_main_scripts.v_level_main_scripts_entry
                Hnr LO_lms ltac:(vm_compute; reflexivity) ltac:(discriminate) ltac:(intros ? H; discriminate H))
      as (b' & gv' & Sb' & Hv' & _ & _).
    rewrite Hmain in Sb'; inv Sb'.
    apply Genv.find_var_info_iff in Hv'.
    unfold Genv.find_funct_ptr, Genv.find_def in *; rewrite Hv'; reflexivity. }
  exists b_collect, b_set_sf, b_sin, b_sfn, b_crs, b_lvl, b_area, b_camcoll,
         b_tbl_crs, b_tbl_int, b_tbl_ls.
  repeat split; try assumption.
  - cbn; eapply Genv.global_addresses_distinct; [| exact Hmain | exact Hsv]; apply Pos.eqb_neq; vm_compute; reflexivity.
  - cbn; eapply Genv.global_addresses_distinct; [| exact Hmain | exact Scol]; apply Pos.eqb_neq; vm_compute; reflexivity.
  - cbn; eapply Genv.global_addresses_distinct; [| exact Hmain | exact Sssf]; apply Pos.eqb_neq; vm_compute; reflexivity.
Qed.

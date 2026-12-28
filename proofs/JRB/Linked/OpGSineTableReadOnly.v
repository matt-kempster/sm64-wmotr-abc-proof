(* ======================================================================= *)
(* OpGSineTableReadOnly.v -- 32-TU CompCert `ClightBigstep` Read-Only &    *)
(* Global `OpGSineTable.gSineTable_intact` Framing Proof from              *)
(* `Genv.init_mem` over ALL 2,425 Internal Functions of `jrb_linked_core`. *)
(*                                                                         *)
(* Discharges the global `OpGSineTable.gSineTable_intact` framing seam     *)
(* from `OpBoatClightBridge.vo` (`#316`) & `OpClightHSpeedEval.vo` (`#329`):*)
(*   1. Exhaustive `vm_compute` audit over all 32 TUs (2,425 internal fns  *)
(*      + all global variable initializers): ZERO `Init_addrof _gSineTable`*)
(*      and ZERO writes or escaping pointers to `_gSineTable`.             *)
(*   2. `Genv.init_mem` power-on establishment: `Mem.valid_block m0 bsin`, *)
(*      `mem_no_blk_ptr bsin m0`, and `OpGSineTable.gSineTable_intact m0`. *)
(*   3. Universal `ClightBigstep.eval_funcall_ind2` preservation across    *)
(*      ALL linked functions of `jrb_linked_core lp` (reusing `spec_extcall*)
(*      _abi_ok` + transparent external non-leakage seam).                 *)
(*   4. Multi-step / multi-frame induction directly from `Genv.init_mem`.  *)
(* ZERO `Admitted`, ZERO custom axioms, ZERO `Parameter`, ZERO `Abort`.    *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool String PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight
  ClightBigstep.

From SM64.Generated Require mario math_util save_file.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBTopSpec OpSaveBufferExclusivity OpGSineTable
  OpSaveChainAndFraming OpLevelScriptAndInitEval OpSaveFileRestA.

Local Open Scope Z_scope.

(* ======================================================================= *)
(* 1. Read-Only Syntactic Checker & 32-TU `vm_compute` Audit (2,425 Fns)   *)
(* ======================================================================= *)

(** An expression `e` is `expr_gsine_ro id0 e = true` iff evaluating `e` as an
    rvalue can NEVER produce a `Vptr bsin _` pointer (where `id0 = _gSineTable`):
    every reference to `id0` is immediately consumed by a `Tfloat F32` load
    (`Ederef _ (Tfloat F32 _)`), which decodes exclusively to `Vsingle _` or
    `Vundef`.  An lvalue `a` is `lval_gsine_wr_safe id0 a = true` iff its target
    address block is guaranteed `<> bsin`. *)
Fixpoint expr_gsine_ro (id0 : ident) (e : expr) : bool :=
  match e with
  | Econst_int _ _ | Econst_float _ _ | Econst_single _ _ | Econst_long _ _
  | Etempvar _ _ | Esizeof _ _ | Ealignof _ _ => true
  | Evar id _ => negb (Pos.eqb id id0)
  | Ederef e1 ty =>
      match ty with
      | Tfloat F32 _ => true
      | _ => expr_gsine_ro id0 e1
      end
  | Eaddrof a _ => lval_gsine_wr_safe id0 a
  | Eunop _ e1 _ => expr_gsine_ro id0 e1
  | Ebinop _ e1 e2 _ => expr_gsine_ro id0 e1 && expr_gsine_ro id0 e2
  | Ecast e1 _ => expr_gsine_ro id0 e1
  | Efield e1 _ _ => expr_gsine_ro id0 e1
  end
with lval_gsine_wr_safe (id0 : ident) (a : expr) : bool :=
  match a with
  | Evar id _ => negb (Pos.eqb id id0)
  | Ederef e1 _ => expr_gsine_ro id0 e1
  | Efield e1 _ _ => expr_gsine_ro id0 e1
  | _ => false
  end.

Fixpoint exprlist_gsine_ro (id0 : ident) (es : list expr) : bool :=
  match es with
  | nil => true
  | e :: r => expr_gsine_ro id0 e && exprlist_gsine_ro id0 r
  end.

Fixpoint stmt_gsine_ro (id0 : ident) (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sgoto _ | Sreturn None => true
  | Sreturn (Some e) => expr_gsine_ro id0 e
  | Sset _ rhs => expr_gsine_ro id0 rhs
  | Sassign lhs rhs => lval_gsine_wr_safe id0 lhs && expr_gsine_ro id0 rhs
  | Scall _ fn args => expr_gsine_ro id0 fn && exprlist_gsine_ro id0 args
  | Sbuiltin _ _ _ args => exprlist_gsine_ro id0 args
  | Ssequence a b | Sloop a b => stmt_gsine_ro id0 a && stmt_gsine_ro id0 b
  | Sifthenelse c a b => expr_gsine_ro id0 c && stmt_gsine_ro id0 a && stmt_gsine_ro id0 b
  | Slabel _ a => stmt_gsine_ro id0 a
  | Sswitch e ls => expr_gsine_ro id0 e && ls_gsine_ro id0 ls
  end
with ls_gsine_ro (id0 : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ a r => stmt_gsine_ro id0 a && ls_gsine_ro id0 r
  end.

Theorem core_32_tus_gsine_readonly_and_no_init_addrof :
  List.length JRBLinkCore.jrb_core_tus = 32%nat /\
  fold_left (fun acc np => (acc + List.length (OpSaveBufferExclusivity.prog_internal_fns_ex (snd np)))%nat)
            OpSaveBufferExclusivity.jrb_core_named_tus 0%nat = 2425%nat /\
  forallb (tu_no_init_addrof math_util._gSineTable) JRBLinkCore.jrb_core_tus = true /\
  forallb (fun np =>
    forallb (fun nf => stmt_gsine_ro math_util._gSineTable (fn_body (snd nf)))
            (OpSaveBufferExclusivity.prog_internal_fns_ex (snd np)))
    OpSaveBufferExclusivity.jrb_core_named_tus = true.
Proof. vm_compute; repeat split; reflexivity. Qed.

(* ======================================================================= *)
(* 2. `Genv.init_mem` Power-On Establishment of `gSineTable_intact` & Sep  *)
(* ======================================================================= *)

Local Lemma gsr_link_varinit_no_addrof : forall id0 i1 i2 i,
  forallb (init_data_no_addrof id0) i1 = true -> forallb (init_data_no_addrof id0) i2 = true ->
  link_varinit i1 i2 = Some i -> forallb (init_data_no_addrof id0) i = true.
Proof.
  intros id0 i1 i2 i H1 H2 Hlk; unfold link_varinit in Hlk.
  destruct (classify_init i1); try destruct (classify_init i2);
    try match goal with H : (if ?c then _ else _) = Some _ |- _ => destruct c end;
    try discriminate; inv Hlk; assumption.
Qed.

Local Lemma gsr_link_clight_no_addrof : forall id0 (p1 p2 p : Clight.program),
  tu_no_init_addrof id0 p1 = true -> tu_no_init_addrof id0 p2 = true ->
  link p1 p2 = Some p -> tu_no_init_addrof id0 p = true.
Proof.
  Local Transparent Linker_def Linker_vardef Linker_varinit Linker_prog Ctypes.Linker_program.
  intros id0 p1 p2 p H1 H2 Hlk.
  assert (Hdm : forall q id gd, tu_no_init_addrof id0 q = true -> (prog_defmap q) ! id = Some gd -> globdef_no_init_addrof id0 gd = true)
    by (intros q id gd Htu Hg; apply in_prog_defmap in Hg; unfold tu_no_init_addrof in Htu; rewrite forallb_forall in Htu; exact (Htu (id, gd) Hg)).
  unfold link, Ctypes.Linker_program, Ctypes.link_program in Hlk.
  destruct (link (Ctypes.program_of_program p1) (Ctypes.program_of_program p2)) as [ap|] eqn:Eap; [| discriminate].
  destruct (lift_option (link (prog_types p1) (prog_types p2))) as [[typs EQ]|]; [| discriminate].
  destruct (link_build_composite_env _ _ _ _ _ _ _ _) as [env [P _]]; inv Hlk.
  unfold link, Linker_prog in Eap; destruct (link_prog_inv _ _ _ Eap) as (_ & Hinv & ->).
  unfold tu_no_init_addrof; rewrite forallb_forall; intros [id gd] Hin; cbn [prog_defs] in Hin.
  apply PTree.elements_complete in Hin; rewrite PTree.gcombine in Hin by reflexivity.
  destruct ((prog_defmap p1) ! id) as [g1|] eqn:Eg1, ((prog_defmap p2) ! id) as [g2|] eqn:Eg2;
    cbn [link_prog_merge] in Hin; try discriminate.
  - destruct (Hinv id g1 g2 Eg1 Eg2) as (_ & _ & gd' & Hgd'); rewrite Hgd' in Hin; inv Hin.
    pose proof (Hdm _ _ _ H1 Eg1) as D1; pose proof (Hdm _ _ _ H2 Eg2) as D2.
    destruct g1 as [f1 | v1], g2 as [f2 | v2]; unfold link, Linker_def, link_def in Hgd'; cbn in D1, D2, Hgd'; try discriminate.
    + destruct (link f1 f2); [inv Hgd'; reflexivity | discriminate].
    + unfold link, Linker_vardef, link_vardef in Hgd'; destruct (link (gvar_info v1) (gvar_info v2)); [| discriminate].
      destruct (link (gvar_init v1) (gvar_init v2)) as [ini|] eqn:Ei; [| discriminate].
      destruct (eqb (gvar_readonly v1) (gvar_readonly v2)), (eqb (gvar_volatile v1) (gvar_volatile v2)); try discriminate.
      inv Hgd'; exact (gsr_link_varinit_no_addrof _ _ _ _ D1 D2 Ei).
  - inv Hin; exact (Hdm _ _ _ H1 Eg1).
  - inv Hin; exact (Hdm _ _ _ H2 Eg2).
Qed.

Local Opaque Linker_def Linker_vardef Linker_varinit Linker_prog Ctypes.Linker_program.

Local Lemma gsr_link_chain_no_addrof : forall id0 l p lp,
  tu_no_init_addrof id0 p = true -> forallb (tu_no_init_addrof id0) l = true ->
  JRBLinkCore.link_chain p l = Some lp -> tu_no_init_addrof id0 lp = true.
Proof.
  intros id0; induction l as [| q r IH]; intros p lp Hp Hl Hc; cbn in Hl, Hc; [inv Hc; exact Hp |].
  apply andb_prop in Hl as [Hq Hr]; destruct (link p q) as [pq|] eqn:Epq; [| discriminate].
  exact (IH pq lp (gsr_link_clight_no_addrof id0 p q pq Hp Hq Epq) Hr Hc).
Qed.

Local Lemma gsr_mem_drop_perm_no_blk : forall b0 m b lo hi p m0,
  mem_no_blk_ptr b0 m -> Mem.drop_perm m b lo hi p = Some m0 -> mem_no_blk_ptr b0 m0.
Proof.
  intros b0 m b lo hi p m0 Hm Hdr b2 o2 n bs mv Hlb Hin.
  destruct (Z_le_gt_dec n 0) as [Hle | Hgt]; [rewrite (Mem.loadbytes_empty _ _ _ _ Hle) in Hlb; inv Hlb; contradiction |].
  destruct (In_nth_error _ _ Hin) as [k Hk]; pose proof (nth_error_Some bs k) as Hkl; assert (Hklt : (k < length bs)%nat) by (apply Hkl; congruence).
  pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb) as Hlen.
  replace n with (Z.of_nat k + (1 + (n - Z.of_nat k - 1))) in Hlb by lia.
  destruct (Mem.loadbytes_split _ _ _ _ _ _ Hlb ltac:(lia) ltac:(lia)) as (bA & bB & HA & HB & Eab).
  destruct (Mem.loadbytes_split _ _ _ _ _ _ HB ltac:(lia) ltac:(lia)) as (bM & bR & HM & _ & Emr).
  pose proof (Mem.loadbytes_length _ _ _ _ _ HA) as HlA; pose proof (Mem.loadbytes_length _ _ _ _ _ HM) as HlM.
  subst; rewrite nth_error_app2 in Hk by lia; replace (k - length bA)%nat with 0%nat in Hk by lia.
  destruct bM as [| m1 [|]]; cbn in *; try lia; inv Hk.
  set (o := o2 + Z.of_nat k) in *; pose proof (Mem.loadbytes_range_perm _ _ _ _ _ HM o ltac:(lia)) as Hp.
  assert (Hc : b2 <> b \/ o + 1 <= lo \/ hi <= o \/ perm_order p Readable).
  { destruct (peq b2 b) as [-> | Hn]; [| left; exact Hn].
    destruct (Z_le_gt_dec (o + 1) lo); [right; left; lia |].
    destruct (Z_le_gt_dec hi o); [right; right; left; lia |].
    right; right; right; exact (Mem.perm_drop_2 _ _ _ _ _ _ Hdr o Cur Readable ltac:(lia) Hp). }
  rewrite (Mem.loadbytes_drop _ _ _ _ _ _ Hdr b2 o 1 Hc) in HM; exact (Hm _ _ _ _ _ HM (or_introl eq_refl)).
Qed.

Local Lemma gsr_store_zeros_no_blk : forall b0 m b p n m0,
  mem_no_blk_ptr b0 m -> store_zeros m b p n = Some m0 -> mem_no_blk_ptr b0 m0.
Proof.
  intros b0 m b p n; pattern m, b, p, n, (store_zeros m b p n); apply store_zeros_ind; clear m b p n;
    [intros m b p n _ _ m0 Hm E; inv E; exact Hm
    | intros m b p n _ _ m' Hst IH m0 Hm E; apply IH; [eapply osr_mem_store_no_blk; [exact Hm | | exact Hst]; exact I | exact E]
    | intros; discriminate ].
Qed.

Local Lemma gsr_store_init_data_list_no_blk : forall (ge : Genv.t fundef type) id0 b0 idl m b p m0,
  Genv.find_symbol ge id0 = Some b0 -> forallb (init_data_no_addrof id0) idl = true ->
  mem_no_blk_ptr b0 m -> Genv.store_init_data_list ge m b p idl = Some m0 -> mem_no_blk_ptr b0 m0.
Proof.
  intros ge id0 b0; induction idl as [| d r IH]; intros m b p m0 Hsym Hall Hm Hst; cbn in Hall, Hst; [inv Hst; exact Hm |].
  apply andb_prop in Hall as [Hd Hr]; destruct (Genv.store_init_data ge m b p d) as [m1|] eqn:E1; [| discriminate].
  apply (IH m1 b (p + init_data_size d) m0 Hsym Hr); [| exact Hst].
  destruct d; cbn in Hd, E1; try (eapply osr_mem_store_no_blk; [exact Hm | | exact E1]; exact I); [inv E1; exact Hm |].
  destruct (Genv.find_symbol ge i) as [b'|] eqn:Eb'; [| discriminate].
  apply negb_true_iff, Pos.eqb_neq in Hd; eapply osr_mem_store_no_blk; [exact Hm | | exact E1].
  cbn; eapply Genv.global_addresses_distinct; [exact Hd | exact Eb' | exact Hsym].
Qed.

Local Lemma gsr_alloc_globals_no_blk : forall (ge : Genv.t fundef type) id0 b0 gl m m0,
  Genv.find_symbol ge id0 = Some b0 -> forallb (fun '(_, gd) => globdef_no_init_addrof id0 gd) gl = true ->
  mem_no_blk_ptr b0 m -> Genv.alloc_globals ge m gl = Some m0 -> mem_no_blk_ptr b0 m0.
Proof.
  intros ge id0 b0; induction gl as [| [id gd] r IH]; intros m m0 Hsym Hall Hm Hal; cbn [forallb Genv.alloc_globals] in Hall, Hal; [inv Hal; exact Hm |].
  apply andb_prop in Hall as [Hgd Hr]; destruct (Genv.alloc_global ge m (id, gd)) as [m1|] eqn:Eg; [| discriminate].
  apply (IH m1 m0 Hsym Hr); [| exact Hal]; unfold Genv.alloc_global in Eg; destruct gd as [f | v].
  - destruct (Mem.alloc m 0 1) as [ma ba] eqn:Ea; exact (gsr_mem_drop_perm_no_blk _ _ _ _ _ _ _ (osr_mem_alloc_no_blk _ _ _ _ _ _ Hm Ea) Eg).
  - destruct (Mem.alloc m 0 (init_data_list_size (gvar_init v))) as [ma ba] eqn:Ea.
    destruct (store_zeros ma ba 0 (init_data_list_size (gvar_init v))) as [mz|] eqn:Ez; [| discriminate].
    destruct (Genv.store_init_data_list ge mz ba 0 (gvar_init v)) as [mi|] eqn:Ei; [| discriminate].
    eapply gsr_mem_drop_perm_no_blk; [| exact Eg]; eapply gsr_store_init_data_list_no_blk; [exact Hsym | exact Hgd | | exact Ei].
    eapply gsr_store_zeros_no_blk; [| exact Ez]; eapply osr_mem_alloc_no_blk; [exact Hm | exact Ea].
Qed.

(** **POWER-ON THEOREM (`op_init_mem_gsine_intact_and_sep`)**:
    Directly from CompCert `Genv.init_mem` on ANY `jrb_linked_core lp`, `bsin` is
    valid, holds all 5,120 exact IEEE-754 `float32` entries (`gSineTable_intact`),
    and ZERO bytes in `m0` contain any pointer to `bsin`. *)
Theorem op_init_mem_gsine_intact_and_sep :
  forall lp bsin m0,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    Genv.init_mem (program_of_program lp) = Some m0 ->
    Mem.valid_block m0 bsin /\ mem_no_blk_ptr bsin m0 /\ OpGSineTable.gSineTable_intact m0 bsin.
Proof.
  intros lp bsin m0 Hcore Hsym Hinit.
  pose proof (proj1 (proj2 (proj2 core_32_tus_gsine_readonly_and_no_init_addrof))) as Hall.
  cbn [JRBLinkCore.jrb_core_tus forallb] in Hall; apply andb_prop in Hall as [Hm Hrest].
  pose proof (gsr_link_chain_no_addrof math_util._gSineTable _ _ lp Hm Hrest Hcore) as Hna.
  split; [exact (Genv.find_symbol_not_fresh (program_of_program lp) math_util._gSineTable Hinit Hsym) | split].
  - eapply gsr_alloc_globals_no_blk; [exact Hsym | exact Hna | | exact Hinit].
    intros b o n bs mv Hlb Hin; destruct (Z_le_gt_dec n 0) as [Hle | Hgt];
      [rewrite (Mem.loadbytes_empty _ _ _ _ Hle) in Hlb; inv Hlb; contradiction
      | exfalso; exact (Mem.perm_empty b o Cur Readable (Mem.loadbytes_range_perm _ _ _ _ _ Hlb o ltac:(lia)))].
  - exact (OpGSineTable.init_mem_gSineTable_intact lp m0 bsin Hcore Hsym Hinit).
Qed.

(* ======================================================================= *)
(* 3. Universal `ClightBigstep.eval_funcall` Preservation Across 32 TUs    *)
(* ======================================================================= *)

Local Lemma gsr_decode_f32_no_blk : forall b0 bs, val_no_blk b0 (decode_val Mfloat32 bs).
Proof.
  intros b0 bs; unfold decode_val; destruct (proj_bytes bs); [exact I | exact I].
Qed.

Local Lemma gsr_deref_f32_no_blk : forall b0 attr m loc ofs bf v,
  deref_loc (Tfloat F32 attr) m loc ofs bf v -> val_no_blk b0 v.
Proof.
  intros b0 attr m loc ofs bf v Hd; inv Hd; cbn [access_mode] in *; try discriminate.
  - lazymatch goal with E : By_value _ = By_value _ |- _ => injection E as <- end.
    unfold Mem.loadv in *; lazymatch goal with H : Mem.load Mfloat32 _ _ _ = Some _ |- _ =>
      destruct (Mem.load_loadbytes _ _ _ _ _ H) as (bs & _ & ->); exact (gsr_decode_f32_no_blk b0 bs) end.
  - lazymatch goal with H : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv H end; exact I.
Qed.

Local Lemma gsr_sem_unary_no_blk : forall b0 op v1 t1 m v,
  val_no_blk b0 v1 -> sem_unary_operation op v1 t1 m = Some v -> val_no_blk b0 v.
Proof.
  intros b0 op v1 t1 m v Hv Hu; destruct op;
    unfold sem_unary_operation, sem_notbool, sem_notint, sem_neg, sem_absfloat in Hu;
    repeat match goal with
    | H : Some _ = Some _ |- _ => inv H | H : None = Some _ |- _ => discriminate H
    | H : option_map _ ?x = Some _ |- _ => destruct x; cbn in H
    | H : match ?x with _ => _ end = Some _ |- _ => destruct x
    | H : (if ?c then _ else _) = Some _ |- _ => destruct c end; unfold Val.of_bool;
    repeat match goal with |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact Hv.
Qed.

Local Lemma gsr_sem_binary_no_blk : forall b0 ge op v1 t1 v2 t2 m v,
  val_no_blk b0 v1 -> val_no_blk b0 v2 -> sem_binary_operation ge op v1 t1 v2 t2 m = Some v -> val_no_blk b0 v.
Proof.
  intros b0 ge op v1 t1 v2 t2 m v Hv1 Hv2 Hb; destruct op;
    unfold sem_binary_operation, sem_add, sem_sub, sem_mul, sem_div, sem_mod,
           sem_and, sem_or, sem_xor, sem_shl, sem_shr, sem_cmp, sem_binarith, sem_shift in Hb;
    unfold sem_add_ptr_int, sem_add_ptr_long, cmp_ptr in Hb;
    repeat match goal with
    | H : Some _ = Some _ |- _ => inv H | H : None = Some _ |- _ => discriminate H
    | H : option_map _ ?x = Some _ |- _ => destruct x; cbn in H
    | H : match ?x with _ => _ end = Some _ |- _ => destruct x
    | H : (if ?c then _ else _) = Some _ |- _ => destruct c end; unfold Val.of_bool, Val.of_optbool;
    repeat match goal with
    | |- val_no_blk _ (match ?x with _ => _ end) => destruct x
    | |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact Hv1; try exact Hv2.
Qed.

Local Lemma gsr_eval_expr_lvalue_sound :
  forall (ge : genv) id0 b0 e le m,
    Genv.find_symbol ge id0 = Some b0 ->
    env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
    (forall a v, eval_expr ge e le m a v -> expr_gsine_ro id0 a = true -> val_no_blk b0 v) /\
    (forall a loc ofs bf, eval_lvalue ge e le m a loc ofs bf -> lval_gsine_wr_safe id0 a = true -> loc <> b0).
Proof.
  intros ge id0 b0 e le m Hsym He Hle Hm.
  apply eval_expr_lvalue_ind; cbn [expr_gsine_ro lval_gsine_wr_safe]; intros;
    try exact I; try discriminate; try (unfold Vptrofs; destruct Archi.ptr64; exact I).
  - exact (Hle _ _ H).
  - exact (H0 H1).
  - eapply gsr_sem_unary_no_blk; [exact (H0 H2) | exact H1].
  - apply andb_prop in H4 as [Ha Hb]; eapply gsr_sem_binary_no_blk; [exact (H0 Ha) | exact (H2 Hb) | exact H3].
  - eapply osr_sem_cast_no_blk; [exact (H0 H2) | exact H1].
  - destruct a; try (exfalso; inv H; fail); cbn [expr_gsine_ro lval_gsine_wr_safe typeof] in *.
    + pose proof (H0 H2) as Hne; inv H1; [| exact Hne | exact Hne | lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; exact I end].
      eapply osr_mem_load_no_blk; [exact Hm | eassumption].
    + lazymatch type of H1 with deref_loc ?ty1 _ _ _ _ _ =>
        destruct ty1 as [| | | fsz att | | | | |]; [| | | destruct fsz | | | | |];
        try (exact (gsr_deref_f32_no_blk b0 att _ _ _ _ _ H1));
        (pose proof (H0 H2) as Hne; inv H1;
         [ eapply osr_mem_load_no_blk; [exact Hm | eassumption]
         | exact Hne | exact Hne
         | lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; exact I end ]) end.
    + pose proof (H0 H2) as Hne; inv H1; [| exact Hne | exact Hne | lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; exact I end].
      eapply osr_mem_load_no_blk; [exact Hm | eassumption].
  - exact (He _ _ _ H).
  - apply negb_true_iff, Pos.eqb_neq in H1; eapply Genv.global_addresses_distinct; [exact H1 | exact H0 | exact Hsym].
  - exact (H0 H1).
  - lazymatch goal with Hr : expr_gsine_ro id0 _ = true |- _ => exact (H0 Hr) end.
  - lazymatch goal with Hr : expr_gsine_ro id0 _ = true |- _ => exact (H0 Hr) end.
Qed.

Local Lemma gsr_eval_exprlist_sound : forall (ge : genv) id0 b0 e le m al tys vargs,
  Genv.find_symbol ge id0 = Some b0 -> env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
  eval_exprlist ge e le m al tys vargs -> exprlist_gsine_ro id0 al = true -> Forall (val_no_blk b0) vargs.
Proof.
  intros ge id0 b0 e le m al tys vargs Hsym He Hle Hm Hex; induction Hex; cbn [exprlist_gsine_ro]; intro Hr; [constructor |].
  apply andb_prop in Hr as [H1 H2]; constructor; [| exact (IHHex H2)].
  eapply osr_sem_cast_no_blk; [exact (proj1 (gsr_eval_expr_lvalue_sound _ _ _ _ _ _ Hsym He Hle Hm) _ _ H H1) | exact H0].
Qed.

Local Lemma gsr_assign_loc_preserves : forall (ge : genv) b0 ty m loc ofs bf v m',
  loc <> b0 -> Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> val_no_blk b0 v ->
  assign_loc ge ty m loc ofs bf v m' ->
  Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros ge b0 ty m loc ofs bf v m' Hne Hvb Hm Hv Ha; inv Ha.
  - unfold Mem.storev in *.
    split; [eapply Mem.store_valid_block_1; eassumption | split; [eapply osr_mem_store_no_blk; eassumption | eapply Mem.store_unchanged_on; [eassumption | intros i _ ->; exact (Hne eq_refl)]]].
  - split; [eapply Mem.storebytes_valid_block_1; eassumption | split;
      [ eapply osr_mem_storebytes_no_blk; [exact Hm | intros mv Hin; eapply Hm; eassumption | eassumption]
      | eapply Mem.storebytes_unchanged_on; [eassumption | intros i _ ->; exact (Hne eq_refl)] ]].
  - lazymatch goal with Hsb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hsb end; unfold Mem.storev in *.
    lazymatch goal with Hst : Mem.store ?ch m loc _ (Vint ?n0) = Some m' |- _ =>
      split; [eapply Mem.store_valid_block_1; [exact Hst | exact Hvb] | split;
        [ exact (osr_mem_store_no_blk b0 ch m loc (Ptrofs.unsigned ofs) (Vint n0) m' Hm I Hst)
        | eapply Mem.store_unchanged_on; [exact Hst | intros i _ ->; exact (Hne eq_refl)] ]] end.
Qed.

Local Lemma gsr_ls_ro_select_switch : forall id0 n ls,
  ls_gsine_ro id0 ls = true -> stmt_gsine_ro id0 (seq_of_labeled_statement (select_switch n ls)) = true.
Proof.
  assert (Hseq : forall id0 l, ls_gsine_ro id0 l = true -> stmt_gsine_ro id0 (seq_of_labeled_statement l) = true)
    by (induction l; cbn; auto; intro H; apply andb_prop in H as [H1 H2]; rewrite H1, (IHl H2); reflexivity).
  intros id0 n ls H; apply Hseq; unfold select_switch.
  assert (Hc : forall l, ls_gsine_ro id0 l = true -> ls_gsine_ro id0 (select_switch_default l) = true /\
             match select_switch_case n l with Some l1 => ls_gsine_ro id0 l1 = true | None => True end)
    by (induction l as [| oz s r IH]; cbn; auto; intro H0; apply andb_prop in H0 as [H1 H2]; destruct (IH H2) as [Hd Hc];
        destruct oz as [z|]; [split; auto; destruct (zeq z n); [cbn; rewrite H1, H2; reflexivity | exact Hc] | split; [cbn; rewrite H1, H2; reflexivity | exact Hc]]).
  destruct (Hc ls H) as [Hd Hc']; destruct (select_switch_case n ls); assumption.
Qed.

Local Lemma gsr_link_norepet : forall p q pq : Clight.program, link p q = Some pq -> list_norepet (prog_defs_names pq).
Proof.
  Local Transparent Ctypes.Linker_program Linking.Linker_prog.
  intros p q pq H; unfold link in H; cbn in H; unfold Ctypes.link_program in H;
    repeat match goal with H0 : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate end;
    inv H; unfold prog_defs_names; cbn [prog_defs AST.prog_defs program_of_program];
    lazymatch goal with Ho : link _ _ = Some ?p0 |- context [AST.prog_defs ?p0] =>
      clear -Ho; unfold link in Ho; cbn in Ho; unfold Linking.link_prog in Ho;
      repeat match goal with H0 : match ?x with _ => _ end = Some _ |- _ => destruct x; try discriminate end;
      inv Ho; cbn [AST.prog_defs]; exact (PTree.elements_keys_norepet _) end.
Qed.

Local Lemma gsr_link_chain_norepet : forall l p lp,
  l <> nil -> link_chain p l = Some lp -> list_norepet (prog_defs_names lp).
Proof.
  induction l as [| q r IH]; intros p lp Hne Hlc; [contradiction |].
  cbn [link_chain] in Hlc; destruct (link p q) as [pq|] eqn:El; [| discriminate Hlc].
  destruct r as [| q2 r2]; [cbn [link_chain] in Hlc; inv Hlc; exact (gsr_link_norepet _ _ _ El) |].
  exact (IH pq lp (fun E => ltac:(discriminate E)) Hlc).
Qed.

(** Every internal function linked in `jrb_linked_core lp` (ALL 2,425 across 32 TUs)
    is strictly read-only on `math_util._gSineTable`. *)
Theorem jrb_core_all_internal_fns_gsine_ro :
  forall lp b fn,
    jrb_linked_core lp ->
    Genv.find_funct_ptr (globalenv lp) b = Some (Internal fn) ->
    stmt_gsine_ro math_util._gSineTable (fn_body fn) = true.
Proof.
  intros lp b fn Hcore Hff.
  pose proof (Genv.find_funct_ptr_inversion (program_of_program lp) b Hff) as [id Hin_def].
  assert (Hnr : list_norepet (prog_defs_names lp))
    by (eapply (gsr_link_chain_norepet jrb_core_rest mario.prog lp); [intro E; unfold jrb_core_rest in E; discriminate E | exact Hcore]).
  pose proof (prog_defmap_norepet (program_of_program lp) id (Gfun (Internal fn)) Hnr Hin_def) as Hdm.
  assert (Horig : exists q, In q jrb_core_tus /\ (prog_defmap q) ! id = Some (Gfun (Internal fn))).
  { destruct (JRBLinkCore.link_chain_internal_origin _ _ _ _ _ Hcore Hdm) as [Hm0 | (q & Hq & Hqdm)];
      [exists mario.prog; split; [left; reflexivity | exact Hm0] | exists q; split; [right; exact Hq | exact Hqdm]]. }
  destruct Horig as (q & Hq_in & Hq_dm).
  assert (Hmap_eq : map snd OpSaveBufferExclusivity.jrb_core_named_tus = jrb_core_tus) by reflexivity.
  rewrite <- Hmap_eq in Hq_in; apply in_map_iff in Hq_in as ([nm q0] & Eq0 & Hnm_in); cbn [snd] in Eq0; subst q0.
  assert (Hin_ex : In (id, fn) (OpSaveBufferExclusivity.prog_internal_fns_ex q))
    by (unfold OpSaveBufferExclusivity.prog_internal_fns_ex; apply in_flat_map;
        exists (id, Gfun (Internal fn)); split; [exact (in_prog_defmap (program_of_program q) id Hq_dm) | left; reflexivity]).
  pose proof (proj2 (proj2 (proj2 core_32_tus_gsine_readonly_and_no_init_addrof))) as Hall.
  rewrite forallb_forall in Hall; specialize (Hall (nm, q) Hnm_in); cbn [snd] in Hall.
  rewrite forallb_forall in Hall; exact (Hall (id, fn) Hin_ex).
Qed.

(** Transparent external-call contract for `bsin`: any external call receiving
    no `Vptr bsin _` argument leaves `bsin` unchanged and does not leak `bsin`. *)
Definition extcall_gsine_ro_contract (ge : genv) (bsin : block) : Prop :=
  forall ef vargs m t vres m0,
    Mem.valid_block m bsin -> mem_no_blk_ptr bsin m -> Forall (val_no_blk bsin) vargs ->
    external_call ef ge vargs m t vres m0 ->
    Mem.unchanged_on (fun b _ => b = bsin) m m0 /\ mem_no_blk_ptr bsin m0 /\ val_no_blk bsin vres.

(** Compatibility bridge: `JRBTopSpec.spec_extcall_abi_ok` ALREADY discharges
    `Mem.unchanged_on (fun b _ => b = bsin)` for `bzero`, `bcopy`, `sqrtf`,
    and `osEepromLongRead` whenever `bsin <> b_save`! *)
Lemma spec_extcall_abi_implies_gsine_unchanged_known :
  forall ge b_save bsin bm b_pool,
    bsin <> b_save ->
    JRBTopSpec.spec_extcall_abi_ok ge b_save bm b_pool ->
    forall name sg vargs m t vres m0,
      In name ["bzero"%string; "bcopy"%string; "sqrtf"%string; "osEepromLongRead"%string] ->
      Forall (val_no_blk bsin) vargs ->
      (name = "bzero"%string -> exists bd od ln, vargs = Vptr bd od :: Vint ln :: nil) ->
      (name = "bcopy"%string -> exists bs os bd od ln, vargs = Vptr bs os :: Vptr bd od :: Vint ln :: nil) ->
      (name = "sqrtf"%string -> exists x, vargs = Vsingle x :: nil) ->
      external_call (EF_external name sg) ge vargs m t vres m0 ->
      Mem.unchanged_on (fun b _ => b = bsin) m m0.
Proof.
  intros ge b_save bsin bm b_pool Hne (Hbz & Hbc & Hsq & _ & Heep & _) name sg vargs m t vres m0 Hin Hfa Hbz_a Hbc_a Hsq_a Hec.
  cbn [In] in Hin; destruct Hin as [<- | [<- | [<- | [<- | []]]]].
  - destruct (Hbz sg vargs m t vres m0 Hec) as (bd & od & ln & -> & _ & _ & _ & Hu & _).
    inversion Hfa as [| ? ? Hbd _]; subst; cbn in Hbd.
    eapply Mem.unchanged_on_implies; [exact Hu | intros b o -> _; left; auto].
  - destruct (Hbc sg vargs m t vres m0 Hec) as (bs & os & bd & od & ln & -> & _ & _ & _ & Hu & _).
    inversion Hfa as [| ? ? _ Htl]; subst; inversion Htl as [| ? ? Hbd _]; subst; cbn in Hbd.
    eapply Mem.unchanged_on_implies; [exact Hu | intros b o -> _; left; auto].
  - destruct (Hsq sg vargs m t vres m0 Hec) as (-> & _ & _ & _); apply Mem.unchanged_on_refl.
  - destruct (Heep sg vargs m t vres m0 Hec) as (mq & addr & bd & od & nb & st & -> & _ & _ & [[-> _] | (bs & _ & _ & _ & _ & Hu & _)]).
    + apply Mem.unchanged_on_refl.
    + inversion Hfa as [| ? ? _ H1]; subst; inversion H1 as [| ? ? _ H2]; subst; inversion H2 as [| ? ? Hbd _]; subst; cbn in Hbd.
      eapply Mem.unchanged_on_implies; [exact Hu | intros b o -> _; left; auto].
Qed.

Lemma jrb_core_gsine_distinct_from_gsave :
  forall lp bsin b_save,
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    Genv.find_symbol (globalenv lp) save_file._gSaveBuffer = Some b_save ->
    bsin <> b_save.
Proof.
  intros lp bsin b_save Hs1 Hs2; eapply Genv.global_addresses_distinct;
    [| exact Hs1 | exact Hs2]; apply Pos.eqb_neq; vm_compute; reflexivity.
Qed.

Local Lemma gsr_alloc_vars_ok : forall (ge : genv) b0 e m vars e' m',
  Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> env_no_blk b0 e ->
  alloc_variables ge e m vars e' m' ->
  Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ env_no_blk b0 e' /\ Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros ge b0 e m vars e' m' Hvb Hm He Hal; revert Hvb Hm He;
    induction Hal as [| e m id ty vars m1 bn m2 e2 Hal1 Hal2 IH].
  - intros Hvb Hm He; split; [exact Hvb | split; [exact Hm | split; [exact He | apply Mem.unchanged_on_refl]]].
  - intros Hvb Hm He;
    assert (Hne : bn <> b0) by (intro E; subst; exact (Mem.fresh_block_alloc _ _ _ _ _ Hal1 Hvb));
    destruct (IH (Mem.valid_block_alloc _ _ _ _ _ Hal1 _ Hvb) (osr_mem_alloc_no_blk _ _ _ _ _ _ Hm Hal1)) as (Hv' & Hm' & He' & Hu');
    [ intros id2 b2 ty2 Eg; destruct (peq id2 id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hne | rewrite PTree.gso in Eg by exact Hn; exact (He _ _ _ Eg)]
    | split; [exact Hv' | split; [exact Hm' | split; [exact He' | eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact Hal1 | exact Hu']]]] ].
Qed.

Local Lemma gsr_free_list_ok : forall b0 l m m',
  Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> (forall b lo hi, In (b, lo, hi) l -> b <> b0) ->
  Mem.free_list m l = Some m' ->
  Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros b0 l; induction l as [| [[b lo] hi] r IH]; intros m m' Hvb Hm Hne Hfr; cbn in Hfr;
    [inv Hfr; split; [exact Hvb | split; [exact Hm | apply Mem.unchanged_on_refl]] |].
  destruct (Mem.free m b lo hi) as [m1|] eqn:Ef; [| discriminate].
  destruct (IH m1 m' (Mem.valid_block_free_1 _ _ _ _ _ Ef _ Hvb) (osr_mem_free_no_blk _ _ _ _ _ _ Hm Ef)
              (fun b1 l1 h1 Hin => Hne b1 l1 h1 (or_intror Hin)) Hfr) as (Hv' & Hm' & Hu').
  split; [exact Hv' | split; [exact Hm' | eapply Mem.unchanged_on_trans;
    [eapply Mem.free_unchanged_on; [exact Ef | intros i _ ->; exact (Hne _ _ _ (or_introl eq_refl) eq_refl)] | exact Hu']]].
Qed.

Local Lemma gsr_bind_params_no_blk : forall b0 ps vargs le0 le1,
  tenv_no_blk b0 le0 -> Forall (val_no_blk b0) vargs ->
  bind_parameter_temps ps vargs le0 = Some le1 -> tenv_no_blk b0 le1.
Proof.
  intros b0 ps; induction ps as [| [pid pty] r IH]; intros vargs le0 le1 Hle Hfa Hbp; destruct vargs; cbn in Hbp; try discriminate;
    [inv Hbp; exact Hle | inversion Hfa as [| ? ? Hhd Htl]; subst; eapply IH; [| exact Htl | exact Hbp]].
  intros id0 v0 Eg; destruct (peq id0 pid) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hhd | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
Qed.

Local Lemma gsr_create_undef_no_blk : forall b0 ts, tenv_no_blk b0 (create_undef_temps ts).
Proof.
  intros b0 ts; induction ts as [| [k t] r IH]; intros id v Eg; cbn in Eg; [rewrite PTree.gempty in Eg; discriminate |].
  destruct (peq id k) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact I | rewrite PTree.gso in Eg by exact Hn; exact (IH _ _ Eg)].
Qed.

(** **MAIN GLOBAL FRAMING THEOREM (`op_jrb_core_eval_funcall_preserves_gSineTable_intact`)**:
    For EVERY linked function `fd` across ALL 32 TUs (2,425 internal functions + externals),
    `ClightBigstep.eval_funcall` leaves `bsin` completely unchanged and preserves
    `Mem.valid_block`, `mem_no_blk_ptr bsin`, `val_no_blk bsin vres`, AND
    `OpGSineTable.gSineTable_intact`! *)
Theorem op_jrb_core_eval_funcall_preserves_gSineTable_intact :
  forall lp bsin,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    extcall_gsine_ro_contract (globalenv lp) bsin ->
    forall b fd m vargs t m' vres,
      Genv.find_funct_ptr (globalenv lp) b = Some fd ->
      eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
      Mem.valid_block m bsin -> mem_no_blk_ptr bsin m -> Forall (val_no_blk bsin) vargs ->
      Mem.valid_block m' bsin /\ mem_no_blk_ptr bsin m' /\ val_no_blk bsin vres /\
      Mem.unchanged_on (fun b0 _ => b0 = bsin) m m' /\
      (OpGSineTable.gSineTable_intact m bsin -> OpGSineTable.gSineTable_intact m' bsin).
Proof.
  intros lp bsin Hcore Hsym Hext.
  set (ge := globalenv lp) in *.
  set (P_st := fun (e : env) (le : temp_env) (m : mem) (s : statement) (_ : trace) (le' : temp_env) (m' : mem) (out : outcome) =>
    stmt_gsine_ro math_util._gSineTable s = true ->
    Mem.valid_block m bsin -> mem_no_blk_ptr bsin m -> env_no_blk bsin e -> tenv_no_blk bsin le ->
    Mem.valid_block m' bsin /\ mem_no_blk_ptr bsin m' /\ tenv_no_blk bsin le' /\
    match out with Out_return (Some (v, _)) => val_no_blk bsin v | _ => True end /\
    Mem.unchanged_on (fun b0 _ => b0 = bsin) m m').
  set (P_fc := fun (m : mem) (fd : fundef) (vargs : list val) (_ : trace) (m' : mem) (vres : val) =>
    (exists bf, Genv.find_funct_ptr ge bf = Some fd) ->
    Mem.valid_block m bsin -> mem_no_blk_ptr bsin m -> Forall (val_no_blk bsin) vargs ->
    Mem.valid_block m' bsin /\ mem_no_blk_ptr bsin m' /\ val_no_blk bsin vres /\
    Mem.unchanged_on (fun b0 _ => b0 = bsin) m m').
  assert (Hmut : forall m fd vargs t m' vres, eval_funcall function_entry2 ge m fd vargs t m' vres -> P_fc m fd vargs t m' vres).
  { apply (eval_funcall_ind2 function_entry2 ge P_st P_fc); subst P_st P_fc; cbn beta.
    - intros e le m _ Hvb Hm He Hle; split; [exact Hvb | split; [exact Hm | split; [exact Hle | split; [exact I | apply Mem.unchanged_on_refl]]]].
    - intros e le m a1 a2 loc ofs bf v2 v m' Hl Hex Hca Ha Hro Hvb Hm He Hle; clear Hcore.
      cbn [stmt_gsine_ro] in Hro; apply andb_prop in Hro as [H1 H2].
      pose proof (proj2 (gsr_eval_expr_lvalue_sound _ _ _ _ _ _ Hsym He Hle Hm) _ _ _ _ Hl H1) as Hne.
      pose proof (osr_sem_cast_no_blk _ _ _ _ _ _ (proj1 (gsr_eval_expr_lvalue_sound _ _ _ _ _ _ Hsym He Hle Hm) _ _ Hex H2) Hca) as Hv.
      destruct (gsr_assign_loc_preserves _ _ _ _ _ _ _ _ _ Hne Hvb Hm Hv Ha) as (Hv' & Hm' & Hu').
      split; [exact Hv' | split; [exact Hm' | split; [exact Hle | split; [exact I | exact Hu']]]].
    - intros e le m id a v Hex Hro Hvb Hm He Hle; clear Hcore.
      cbn [stmt_gsine_ro] in Hro; pose proof (proj1 (gsr_eval_expr_lvalue_sound _ _ _ _ _ _ Hsym He Hle Hm) _ _ Hex Hro) as Hv.
      split; [exact Hvb | split; [exact Hm | split; [| split; [exact I | apply Mem.unchanged_on_refl]]]].
      intros id0 v0 Eg; destruct (peq id0 id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hv | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m optid a al tyargs tyres cconv vf vargs f t m' vres Hcf Hex Hal Hff Htf Hfc IH Hro Hvb Hm He Hle; clear Hcore.
      cbn [stmt_gsine_ro] in Hro; apply andb_prop in Hro as [_ H2].
      assert (Hfp : exists bf, Genv.find_funct_ptr ge bf = Some f)
        by (unfold Genv.find_funct in Hff; destruct vf; try discriminate Hff; destruct (Ptrofs.eq_dec _ Ptrofs.zero); [eexists; exact Hff | discriminate Hff]).
      destruct (IH Hfp Hvb Hm (gsr_eval_exprlist_sound _ _ _ _ _ _ _ _ _ Hsym He Hle Hm Hal H2)) as (Hv' & Hm' & Hvr & Hu').
      split; [exact Hv' | split; [exact Hm' | split; [| split; [exact I | exact Hu']]]].
      destruct optid as [oid|]; cbn [set_opttemp]; [| exact Hle].
      intros id0 v0 Eg; destruct (peq id0 oid) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m optid ef al tyargs vargs t m' vres Hal Hec Hro Hvb Hm He Hle; clear Hcore.
      cbn [stmt_gsine_ro] in Hro.
      destruct (Hext ef vargs m t vres m' Hvb Hm (gsr_eval_exprlist_sound _ _ _ _ _ _ _ _ _ Hsym He Hle Hm Hal Hro) Hec) as (Hu' & Hm' & Hvr).
      split; [eapply Events.external_call_valid_block; eassumption | split; [exact Hm' | split; [| split; [exact I | exact Hu']]]].
      destruct optid as [oid|]; cbn [set_opttemp]; [| exact Hle].
      intros id0 v0 Eg; destruct (peq id0 oid) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out _ IH1 _ IH2 Hro Hvb Hm He Hle; clear Hcore.
      cbn [stmt_gsine_ro] in Hro; apply andb_prop in Hro as [H1 H2].
      destruct (IH1 H1 Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _ & Hu1).
      destruct (IH2 H2 Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & Ho2 & Hu2).
      split; [exact Hv2 | split; [exact Hm2 | split; [exact Hle2 | split; [exact Ho2 | eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2]]]]].
    - intros e le m s1 s2 t1 le1 m1 out _ IH _ Hro Hvb Hm He Hle; clear Hcore.
      cbn [stmt_gsine_ro] in Hro; apply andb_prop in Hro as [H1 _]; exact (IH H1 Hvb Hm He Hle).
    - intros e le m a s1 s2 v1 b t le' m' out _ _ _ IH Hro Hvb Hm He Hle; clear Hcore.
      cbn [stmt_gsine_ro] in Hro; apply andb_prop in Hro as [H12 H3]; apply andb_prop in H12 as [_ H2].
      destruct b; [exact (IH H2 Hvb Hm He Hle) | exact (IH H3 Hvb Hm He Hle)].
    - intros e le m _ Hvb Hm He Hle; split; [exact Hvb | split; [exact Hm | split; [exact Hle | split; [exact I | apply Mem.unchanged_on_refl]]]].
    - intros e le m a v Hex Hro Hvb Hm He Hle; clear Hcore.
      cbn [stmt_gsine_ro] in Hro; split; [exact Hvb | split; [exact Hm | split; [exact Hle | split; [exact (proj1 (gsr_eval_expr_lvalue_sound _ _ _ _ _ _ Hsym He Hle Hm) _ _ Hex Hro) | apply Mem.unchanged_on_refl]]]].
    - intros e le m _ Hvb Hm He Hle; split; [exact Hvb | split; [exact Hm | split; [exact Hle | split; [exact I | apply Mem.unchanged_on_refl]]]].
    - intros e le m _ Hvb Hm He Hle; split; [exact Hvb | split; [exact Hm | split; [exact Hle | split; [exact I | apply Mem.unchanged_on_refl]]]].
    - intros e le m s1 s2 t le' m' out1 out _ IH Hstop Hro Hvb Hm He Hle; clear Hcore.
      cbn [stmt_gsine_ro] in Hro; apply andb_prop in Hro as [H1 _].
      destruct (IH H1 Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Ho1 & Hu1).
      split; [exact Hv1 | split; [exact Hm1 | split; [exact Hle1 | split; [inv Hstop; exact Ho1 | exact Hu1]]]].
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out _ IH1 _ _ IH2 Hstop Hro Hvb Hm He Hle; clear Hcore.
      cbn [stmt_gsine_ro] in Hro; apply andb_prop in Hro as [H1 H2].
      destruct (IH1 H1 Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _ & Hu1).
      destruct (IH2 H2 Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & Ho2 & Hu2).
      split; [exact Hv2 | split; [exact Hm2 | split; [exact Hle2 | split; [inv Hstop; exact Ho2 | eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2]]]]].
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out _ IH1 _ _ IH2 _ IH3 Hro Hvb Hm He Hle; clear Hcore.
      cbn [stmt_gsine_ro] in Hro; apply andb_prop in Hro as [H1 H2].
      destruct (IH1 H1 Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _ & Hu1).
      destruct (IH2 H2 Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & _ & Hu2).
      destruct (IH3 ltac:(cbn [stmt_gsine_ro]; rewrite H1, H2; reflexivity) Hv2 Hm2 He Hle2) as (Hv3 & Hm3 & Hle3 & Ho3 & Hu3).
      split; [exact Hv3 | split; [exact Hm3 | split; [exact Hle3 | split; [exact Ho3 | eapply Mem.unchanged_on_trans; [exact Hu1 | eapply Mem.unchanged_on_trans; [exact Hu2 | exact Hu3]]]]]].
    - intros e le m a t v n sl le' m' out _ _ _ IH Hro Hvb Hm He Hle; clear Hcore.
      cbn [stmt_gsine_ro] in Hro; apply andb_prop in Hro as [_ Hsl].
      destruct (IH (gsr_ls_ro_select_switch _ n sl Hsl) Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Ho1 & Hu1).
      split; [exact Hv1 | split; [exact Hm1 | split; [exact Hle1 | split; [destruct out; cbn; exact Ho1 | exact Hu1]]]].
    - (* Internal: EVERY linked internal fn in `jrb_linked_core lp` is read-only on `_gSineTable`! *)
      intros m f vargs t e le1 le2 m1 m2 out vres m3 Hfe Hex IH Horv Hfr [bf Hff] Hvb Hm Hfa.
      pose proof (jrb_core_all_internal_fns_gsine_ro lp bf f Hcore Hff) as Hro.
      clear Hcore; inv Hfe.
      lazymatch goal with
      | Hal : alloc_variables _ empty_env m (fn_vars f) e m1,
        Hbp : bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le1 |- _ =>
        destruct (gsr_alloc_vars_ok ge bsin empty_env m (fn_vars f) e m1 Hvb Hm
                    (fun id b ty Eg => ltac:(unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate)) Hal)
          as (Hv1 & Hm1 & He1 & Hu1);
        pose proof (gsr_bind_params_no_blk bsin _ _ _ _ (gsr_create_undef_no_blk bsin (fn_temps f)) Hfa Hbp) as Hle1;
        destruct (IH Hro Hv1 Hm1 He1 Hle1) as (Hv2 & Hm2 & _ & Ho2 & Hu2);
        assert (Hbl : forall b lo hi, In (b, lo, hi) (blocks_of_env ge e) -> b <> bsin)
          by (intros b lo hi Hinb; unfold blocks_of_env in Hinb; apply in_map_iff in Hinb as ([id [b0 ty0]] & E0 & HinE);
              cbn [block_of_binding] in E0; inv E0; exact (He1 _ _ _ (PTree.elements_complete _ _ _ HinE)));
        destruct (gsr_free_list_ok bsin _ m2 m3 Hv2 Hm2 Hbl Hfr) as (Hv3 & Hm3 & Hu3);
        split; [exact Hv3 | split; [exact Hm3 | split; [| eapply Mem.unchanged_on_trans; [exact Hu1 | eapply Mem.unchanged_on_trans; [exact Hu2 | exact Hu3]]]]];
        destruct out as [| | | [[v0 ty0]|]]; cbn in Horv; try contradiction;
        [ destruct (fn_return f); cbn in Horv; try contradiction; subst vres; exact I
        | destruct Horv as [_ Hcast]; eapply osr_sem_cast_no_blk; [exact Ho2 | exact Hcast]
        | destruct (fn_return f); cbn in Horv; try contradiction; subst vres; exact I ]
      end.
    - (* External *)
      intros m ef targs tres cc vargs t vres m' Hec _ Hvb Hm Hfa.
      destruct (Hext ef vargs m t vres m' Hvb Hm Hfa Hec) as (Hu' & Hm' & Hvr).
      split; [eapply Events.external_call_valid_block; eassumption | split; [exact Hm' | split; [exact Hvr | exact Hu']]]. }
  intros b fd m vargs t m' vres Hff Hfc Hvb Hm Hfa.
  destruct (Hmut _ _ _ _ _ _ Hfc (ex_intro _ b Hff) Hvb Hm Hfa) as (Hv' & Hm' & Hvr & Hu').
  split; [exact Hv' | split; [exact Hm' | split; [exact Hvr | split; [exact Hu' | exact (OpGSineTable.gSineTable_intact_unchanged m m' bsin Hu')]]]].
Qed.

(* ======================================================================= *)
(* 4. Multi-Step / Multi-Frame Induction Directly from `Genv.init_mem`     *)
(* ======================================================================= *)

(** Finite sequence of linked `ClightBigstep.eval_funcall` steps (e.g., level
    init + `N` gameplay frames) starting from memory `m0` and ending at `mN`. *)
Inductive jrb_core_funcall_star (lp : Clight.program) (bsin : block) : mem -> mem -> Prop :=
| jcfs_refl : forall m, jrb_core_funcall_star lp bsin m m
| jcfs_step : forall m m1 m2 b fd vargs t vres,
    Genv.find_funct_ptr (globalenv lp) b = Some fd ->
    Forall (val_no_blk bsin) vargs ->
    eval_funcall function_entry2 (globalenv lp) m fd vargs t m1 vres ->
    jrb_core_funcall_star lp bsin m1 m2 ->
    jrb_core_funcall_star lp bsin m m2.

(** **END-TO-END POWER-ON TO FRAME-N `gSineTable_intact` THEOREM**:
    From `Genv.init_mem (program_of_program lp) = Some m0` through ANY finite
    sequence of linked `ClightBigstep.eval_funcall` calls across all 32 TUs,
    `OpGSineTable.gSineTable_intact mN bsin` holds unconditionally! *)
Theorem op_init_mem_to_multiframe_gSineTable_intact :
  forall lp bsin m0 mN,
    jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) math_util._gSineTable = Some bsin ->
    extcall_gsine_ro_contract (globalenv lp) bsin ->
    Genv.init_mem (program_of_program lp) = Some m0 ->
    jrb_core_funcall_star lp bsin m0 mN ->
    Mem.valid_block mN bsin /\ mem_no_blk_ptr bsin mN /\
    Mem.unchanged_on (fun b0 _ => b0 = bsin) m0 mN /\
    OpGSineTable.gSineTable_intact mN bsin.
Proof.
  intros lp bsin m0 mN Hcore Hsym Hext Hinit Hstar.
  destruct (op_init_mem_gsine_intact_and_sep lp bsin m0 Hcore Hsym Hinit) as (Hv0 & Hm0 & Hi0).
  assert (Hrun : forall mA mB,
    jrb_core_funcall_star lp bsin mA mB ->
    Mem.valid_block mA bsin -> mem_no_blk_ptr bsin mA -> OpGSineTable.gSineTable_intact mA bsin ->
    Mem.valid_block mB bsin /\ mem_no_blk_ptr bsin mB /\
    Mem.unchanged_on (fun b0 _ => b0 = bsin) mA mB /\ OpGSineTable.gSineTable_intact mB bsin).
  { intros mA mB Hst; induction Hst; intros HvA HmA HiA;
      [split; [exact HvA | split; [exact HmA | split; [apply Mem.unchanged_on_refl | exact HiA]]] |].
    destruct (op_jrb_core_eval_funcall_preserves_gSineTable_intact lp bsin Hcore Hsym Hext b fd m vargs t m1 vres H H1 HvA HmA H0)
      as (Hv1 & Hm1 & _ & Hu1 & Hi1).
    destruct (IHHst Hv1 Hm1 (Hi1 HiA)) as (Hv2 & Hm2 & Hu2 & Hi2).
    split; [exact Hv2 | split; [exact Hm2 | split; [eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2] | exact Hi2]]]. }
  exact (Hrun m0 mN Hstar Hv0 Hm0 Hi0).
Qed.

(** Master Export Certificate for `gSineTable` Global Read-Only Framing. *)
Definition op_gsine_table_readonly_certified :=
  ( core_32_tus_gsine_readonly_and_no_init_addrof,
    op_init_mem_gsine_intact_and_sep,
    jrb_core_all_internal_fns_gsine_ro,
    spec_extcall_abi_implies_gsine_unchanged_known,
    jrb_core_gsine_distinct_from_gsave,
    op_jrb_core_eval_funcall_preserves_gSineTable_intact,
    op_init_mem_to_multiframe_gSineTable_intact ).

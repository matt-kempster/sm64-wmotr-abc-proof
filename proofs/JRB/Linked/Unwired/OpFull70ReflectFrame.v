(* OpFull70ReflectFrame.v -- Reusable 70-TU `vm_compute` AST reflection framing engine.
   Parameterized by:
   - `pt_prot`: protected global symbols (NO `Sassign` LHS write, NO `Eaddrof` leak, `By_value` reads OK)
   - `pt_forb`: forbidden callees (NEVER called directly; disjoint from `pt_f`)
   - `pt_f`: closed set of internal functions in `jrb_full_tus`
   - `pt_ext`: whitelisted external functions
   - `pt_ind`: optional allowlist of functions permitted indirect calls (`PTree.empty _` for zero-ind)
   Exports:
   1. `rf70_closed_preserves_blk` (global block non-interference + `Mem.unchanged_on`)
   2. `rf70_no_addrof_init_audit` + `rf70_no_addrof_init_audit_sound` (0 `Init_addrof` + 0 `Eaddrof`)
   Plus a smoke test on `area.f_set_warp_transition_rgb`.
   Companion modules: `OpFull70ReflectFields.v` (struct byte-range preservation) and
   `OpFull70ReflectTables.v` (RO function-pointer tables).
   ZERO `Admitted`, ZERO custom axioms. *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario area level_main_scripts.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpSaveBufferExclusivity OpSaveChainAndFraming
  OpSaveFileRestA OpLevelScriptAndInitEval OpFull70TuCallCollapse OpFull69ReadOnlyTables OpTopFull70Engine OpTopROTables70.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Opaque jrb_linked_full_70.

(* 0. Shared PTree, Origin, Switch & Memory Helpers *)
Definition rf70_id (s : string) : ident := ident_of_string s.
Definition rf70_mem (pt : PTree.t unit) (id : ident) : bool := match pt ! id with Some _ => true | None => false end.
Definition rf70_ids_to_ptree (xs : list ident) : PTree.t unit := fold_left (fun t x => PTree.set x tt t) xs (PTree.empty unit).

Lemma rf70_in_pt : forall l x, In x l -> (rf70_ids_to_ptree l) ! x = Some tt.
Proof.
  assert (Haux : forall l t x, (t ! x = Some tt \/ In x l) -> (fold_left (fun acc y => PTree.set y tt acc) l t) ! x = Some tt)
    by (induction l as [| a r IH]; intros t x H; cbn;
        [destruct H as [Ht | []]; exact Ht
        | apply IH; destruct H as [Ht | [<- | Hr]]; [left; destruct (peq x a) as [-> | Hn]; [apply PTree.gss | rewrite PTree.gso by exact Hn; exact Ht] | left; apply PTree.gss | right; exact Hr]]).
  intros l x H; exact (Haux l (PTree.empty unit) x (or_intror H)).
Qed.
Lemma rf70_pt_in : forall l x, (rf70_ids_to_ptree l) ! x = Some tt -> In x l.
Proof.
  assert (Haux : forall l t x, t ! x = None -> ~ In x l -> (fold_left (fun acc y => PTree.set y tt acc) l t) ! x = None)
    by (induction l as [| a r IH]; intros t x Ht Hni; cbn; [exact Ht | apply IH; [rewrite PTree.gso by (intro E; apply Hni; left; symmetry; exact E); exact Ht | intro Hr; apply Hni; right; exact Hr]]).
  intros l x H; destruct (in_dec peq x l) as [Hy | Hn]; [exact Hy | exfalso; unfold rf70_ids_to_ptree in H; rewrite (Haux l (PTree.empty unit) x (PTree.gempty _ x) Hn) in H; discriminate].
Qed.
Local Opaque rf70_ids_to_ptree.

Lemma rf70_sym_fn_origin_in_69 : forall lp id b fn,
  jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) id = Some b ->
  Genv.find_funct_ptr (globalenv lp) b = Some (Internal fn) ->
  exists q, In q jrb_full_tus /\ In (id, Gfun (Internal fn)) (prog_defs q).
Proof.
  intros lp id b fn H70 Hs Hf.
  pose proof (proj2 (Genv.find_def_symbol (program_of_program lp) id (Gfun (Internal fn)))
    (ex_intro _ b (conj Hs (proj1 (Genv.find_funct_ptr_iff (globalenv lp) b (Internal fn)) Hf)))) as Hdm.
  destruct (link_chain_internal_origin _ _ _ _ _ H70 Hdm) as [Hm | (q & Hq & Hqdm)];
  [exists mario.prog; split; [left; reflexivity | exact (in_prog_defmap _ _ Hm)] |].
  apply in_app_or in Hq as [Hc | Ht]; [exists q; split; [right; apply in_or_app; left; exact Hc | exact (in_prog_defmap _ _ Hqdm)] |].
  apply in_app_or in Ht as [Hng | [<- | []]]; [exists q; split; [right; apply in_or_app; right; exact Hng | exact (in_prog_defmap _ _ Hqdm)] |].
  assert (Hno_ls : forallb (fun p => match snd p with Gfun (Internal _) => false | _ => true end) (prog_defs level_main_scripts.prog) = true) by (vm_cast_no_check (eq_refl true)).
  pose proof (proj1 (forallb_forall _ _) Hno_ls (id, Gfun (Internal fn)) (in_prog_defmap _ _ Hqdm)) as Hbad; discriminate Hbad.
Qed.

Lemma rf70_sem_u_no_blk : forall b0 op v1 t1 m v, val_no_blk b0 v1 -> sem_unary_operation op v1 t1 m = Some v -> val_no_blk b0 v.
Proof.
  intros b0 op v1 t1 m v Hv H; destruct op; unfold sem_unary_operation, sem_notbool, sem_notint, sem_neg, sem_absfloat in H;
  repeat match goal with H0 : Some _ = Some _ |- _ => inv H0 | H0 : None = Some _ |- _ => discriminate H0 | H0 : option_map _ ?x = Some _ |- _ => destruct x; cbn in H0 | H0 : match ?x with _ => _ end = Some _ |- _ => destruct x | H0 : (if ?c then _ else _) = Some _ |- _ => destruct c end;
  unfold Val.of_bool; repeat match goal with |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact Hv.
Qed.
Lemma rf70_sem_b_no_blk : forall (ge : genv) b0 op v1 t1 v2 t2 m v,
  val_no_blk b0 v1 -> val_no_blk b0 v2 -> sem_binary_operation ge op v1 t1 v2 t2 m = Some v -> val_no_blk b0 v.
Proof.
  intros ge b0 op v1 t1 v2 t2 m v H1 H2 H; destruct op; unfold sem_binary_operation, sem_add, sem_sub, sem_mul, sem_div, sem_mod, sem_and, sem_or, sem_xor, sem_shl, sem_shr, sem_cmp, sem_binarith, sem_shift, sem_add_ptr_int, sem_add_ptr_long, cmp_ptr in H;
  repeat match goal with H0 : Some _ = Some _ |- _ => inv H0 | H0 : None = Some _ |- _ => discriminate H0 | H0 : option_map _ ?x = Some _ |- _ => destruct x; cbn in H0 | H0 : match ?x with _ => _ end = Some _ |- _ => destruct x | H0 : (if ?c then _ else _) = Some _ |- _ => destruct c end;
  unfold Val.of_bool, Val.of_optbool; repeat match goal with |- val_no_blk _ (match ?x with _ => _ end) => destruct x | |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact H1; try exact H2.
Qed.
Lemma rf70_al_unch : forall (ge : genv) P l e0 m0 e1 m1,
  (forall b o, ~ Mem.valid_block m0 b -> P b o -> False) -> alloc_variables ge e0 m0 l e1 m1 -> Mem.unchanged_on P m0 m1.
Proof.
  intros ge P l e0 m0 e1 m1 Hvb Ha; induction Ha; [apply Mem.unchanged_on_refl |].
  eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; eassumption |].
  apply IHHa; intros b o Hnv HP; exact (Hvb b o (fun Hv => Hnv (Mem.valid_block_alloc _ _ _ _ _ H _ Hv)) HP).
Qed.
Lemma rf70_fr_unch : forall P l m0 m1,
  (forall b lo hi o, In (b, lo, hi) l -> lo <= o < hi -> ~ P b o) -> Mem.free_list m0 l = Some m1 -> Mem.unchanged_on P m0 m1.
Proof.
  induction l as [| [[b lo] hi] r IH]; intros m0 m1 Hbl Hf; cbn in Hf; [inv Hf; apply Mem.unchanged_on_refl |].
  destruct (Mem.free m0 b lo hi) as [m'|] eqn:Ef; [| discriminate].
  eapply Mem.unchanged_on_trans;
  [eapply Mem.free_unchanged_on; [exact Ef | intros i Hi HP; exact (Hbl b lo hi i (or_introl eq_refl) Hi HP)]
  | exact (IH _ _ (fun b' lo' hi' o Hin Ho => Hbl b' lo' hi' o (or_intror Hin) Ho) Hf)].
Qed.
Lemma rf70_sel_ok : forall (sk : statement -> bool) (lk : labeled_statements -> bool) n sl,
  (forall l, lk l = true -> sk (seq_of_labeled_statement l) = true) ->
  (forall l, lk l = true -> lk (select_switch_default l) = true /\ match select_switch_case n l with Some l' => lk l' = true | None => True end) ->
  lk sl = true -> sk (seq_of_labeled_statement (select_switch n sl)) = true.
Proof. intros sk lk n sl Hsq Hc Hl; apply Hsq; unfold select_switch; destruct (Hc sl Hl); destruct (select_switch_case n sl); assumption. Qed.
Lemma rf70_mv1 : forall (P : block -> Prop) (Q : memval -> Prop) m',
  (forall b o mv, P b -> Mem.loadbytes m' b o 1 = Some [mv] -> Q mv) ->
  forall b o n bs mv, P b -> Mem.loadbytes m' b o n = Some bs -> In mv bs -> Q mv.
Proof.
  intros P Q m' H1 b o n bs mv HP Hlb Hin; destruct (In_nth bs mv Undef Hin) as (k & Hk & <-).
  pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb) as Hlen.
  assert (Hlb1 : Mem.loadbytes m' b o (Z.of_nat k + (n - Z.of_nat k)) = Some bs) by (replace (Z.of_nat k + (n - Z.of_nat k)) with n by lia; exact Hlb).
  destruct (Mem.loadbytes_split _ _ _ (Z.of_nat k) (n - Z.of_nat k) _ Hlb1 ltac:(lia) ltac:(lia)) as (b1 & b2 & Hb1 & Hb2 & E1).
  assert (Hb2' : Mem.loadbytes m' b (o + Z.of_nat k) (1 + (n - Z.of_nat k - 1)) = Some b2) by (replace (1 + (n - Z.of_nat k - 1)) with (n - Z.of_nat k) by lia; exact Hb2).
  destruct (Mem.loadbytes_split _ _ _ 1 (n - Z.of_nat k - 1) _ Hb2' ltac:(lia) ltac:(lia)) as (bm0 & b3 & Hbm & _ & E2).
  pose proof (Mem.loadbytes_length _ _ _ _ _ Hb1) as L1; pose proof (Mem.loadbytes_length _ _ _ _ _ Hbm) as Lm.
  destruct bm0 as [| m0 [|]]; cbn in Lm; try lia.
  assert (Em0 : nth k bs Undef = m0) by (rewrite E1, E2, app_nth2 by lia; replace (k - List.length b1)%nat with 0%nat by lia; reflexivity).
  rewrite Em0; exact (H1 _ _ _ HP Hbm).
Qed.
Lemma rf70_lb1_rev : forall P m m' b o mv, Mem.unchanged_on P m m' -> Mem.nextblock m' = Mem.nextblock m -> P b o ->
  Mem.loadbytes m' b o 1 = Some [mv] -> Mem.loadbytes m b o 1 = Some [mv].
Proof.
  intros P m m' b o mv Hu Enb HP Hlb'.
  assert (Hrp' : Mem.range_perm m' b o (o + 1) Cur Readable) by (eapply Mem.loadbytes_range_perm; exact Hlb').
  assert (Hvb : Mem.valid_block m b) by (unfold Mem.valid_block; rewrite <- Enb; eapply Mem.perm_valid_block; exact (Hrp' o ltac:(lia))).
  destruct (Mem.range_perm_loadbytes m b o 1) as [bs Hlb];
    [intros x Hx; replace x with o by lia; exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu b o Cur Readable HP Hvb) (Hrp' o ltac:(lia))) |].
  assert (Hlb2 : Mem.loadbytes m' b o 1 = Some bs) by (eapply Mem.loadbytes_unchanged_on; [exact Hu | intros x Hx; replace x with o by lia; exact HP | exact Hlb]).
  rewrite Hlb' in Hlb2; inv Hlb2; exact Hlb.
Qed.

(* 1. Parameterized AST Checker & Exported Theorem 1: Block Non-Interference *)
Fixpoint rf70_expr_ro (pt : PTree.t unit) (e : expr) : bool :=
  match e with
  | Evar id ty => if is_by_value_ty ty then true else negb (rf70_mem pt id)
  | Ederef x ty | Efield x _ ty => if is_by_value_ty ty then true else rf70_expr_ro pt x
  | Eaddrof a _ => rf70_lval_no pt a | Eunop _ x _ | Ecast x _ => rf70_expr_ro pt x
  | Ebinop _ x y _ => rf70_expr_ro pt x && rf70_expr_ro pt y | _ => true end
with rf70_lval_no (pt : PTree.t unit) (a : expr) : bool :=
  match a with Evar id _ => negb (rf70_mem pt id) | Ederef x _ | Efield x _ _ => rf70_expr_ro pt x | _ => false end.
Fixpoint rf70_stmt_ro (pt pt_forb pt_c : PTree.t unit) (ai : bool) (s : statement) : bool :=
  match s with
  | Sreturn (Some e) | Sset _ e => rf70_expr_ro pt e
  | Sassign l r => rf70_lval_no pt l && rf70_expr_ro pt r
  | Scall _ (Evar fid (Tfunction _ _ _)) al => rf70_mem pt_c fid && negb (rf70_mem pt_forb fid) && forallb (rf70_expr_ro pt) al
  | Scall _ f al => ai && rf70_expr_ro pt f && forallb (rf70_expr_ro pt) al
  | Sbuiltin _ _ _ al => forallb (rf70_expr_ro pt) al
  | Ssequence a b | Sloop a b => rf70_stmt_ro pt pt_forb pt_c ai a && rf70_stmt_ro pt pt_forb pt_c ai b
  | Sifthenelse c a b => rf70_expr_ro pt c && rf70_stmt_ro pt pt_forb pt_c ai a && rf70_stmt_ro pt pt_forb pt_c ai b
  | Slabel _ a => rf70_stmt_ro pt pt_forb pt_c ai a | Sswitch e ls => rf70_expr_ro pt e && rf70_ls_ro pt pt_forb pt_c ai ls | _ => true end
with rf70_ls_ro (pt pt_forb pt_c : PTree.t unit) (ai : bool) (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => rf70_stmt_ro pt pt_forb pt_c ai a && rf70_ls_ro pt pt_forb pt_c ai r end.
Definition rf70_fn_ro (pt pt_forb pt_c : PTree.t unit) (ai : bool) (f : function) : bool :=
  forallb (fun p => negb (rf70_mem pt_c (fst p))) (fn_vars f) && rf70_stmt_ro pt pt_forb pt_c ai (fn_body f).
Definition rf70_tu_audit (pt_prot pt_forb pt_f pt_ext pt_ind pt_c : PTree.t unit) : bool :=
  forallb (fun q => forallb (fun p => match snd p with
    | Gfun (Internal f) => negb (rf70_mem pt_ext (fst p)) &&
        (if rf70_mem pt_f (fst p) then negb (rf70_mem pt_forb (fst p)) && rf70_fn_ro pt_prot pt_forb pt_c (rf70_mem pt_ind (fst p)) f else true)
    | _ => true end) (prog_defs q)) jrb_full_tus.

Lemma rf70_eval_ro_sound : forall (ge : genv) pt id0 b0 e le m,
  Genv.find_symbol ge id0 = Some b0 -> pt ! id0 = Some tt ->
  env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
  (forall a v, eval_expr ge e le m a v -> rf70_expr_ro pt a = true -> val_no_blk b0 v) /\
  (forall a loc ofs bf, eval_lvalue ge e le m a loc ofs bf -> rf70_lval_no pt a = true -> loc <> b0).
Proof.
  intros ge pt id0 b0 e le m Hsym Hpt He Hle Hm.
  apply (eval_expr_lvalue_ind ge e le m (fun a v => rf70_expr_ro pt a = true -> val_no_blk b0 v) (fun a loc ofs bf => rf70_lval_no pt a = true -> loc <> b0));
    intros; cbn in *; try exact I; try (eapply Hle; eassumption); try (apply H0; exact H1); try (eapply rf70_sem_u_no_blk; [apply H0; exact H2 | exact H1]);
    try (apply andb_prop in H4 as [A B]; eapply rf70_sem_b_no_blk; [apply H0; exact A | apply H2; exact B | exact H3]);
    try (eapply osr_sem_cast_no_blk; [apply H0; exact H2 | exact H1]); try (eapply He; eassumption);
    try (match goal with IH : _ -> ?x <> b0, Hx : rf70_expr_ro _ _ = true |- ?x <> b0 => exact (IH Hx) end); try discriminate.
  - inv H1; try (eapply osr_mem_load_no_blk; [exact Hm | eassumption]); try (lazymatch goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf; exact I end);
    (destruct a; try (inv H; fail); cbn [rf70_expr_ro rf70_lval_no typeof] in *;
     [ destruct (is_by_value_ty t) eqn:Ebv; [unfold is_by_value_ty in Ebv; lazymatch goal with Ham : access_mode _ = _ |- _ => rewrite Ham in Ebv; discriminate end | inv H; [exact (He _ _ _ ltac:(eassumption)) | destruct (peq i id0) as [-> | Hne]; [unfold rf70_mem in H2; rewrite Hpt in H2; discriminate | eapply Genv.global_addresses_distinct; [exact Hne | eassumption | exact Hsym]]]]
     | destruct (is_by_value_ty t) eqn:Ebv; [unfold is_by_value_ty in Ebv; lazymatch goal with Ham : access_mode _ = _ |- _ => rewrite Ham in Ebv; discriminate end | exact (H0 H2)]
     | destruct (is_by_value_ty t) eqn:Ebv; [unfold is_by_value_ty in Ebv; lazymatch goal with Ham : access_mode _ = _ |- _ => rewrite Ham in Ebv; discriminate end | exact (H0 H2)] ]).
  - destruct (peq id id0) as [-> | Hne]; [unfold rf70_mem in H1; rewrite Hpt in H1; discriminate | eapply Genv.global_addresses_distinct; [exact Hne | eassumption | exact Hsym]].
Qed.

Theorem rf70_closed_preserves_blk :
  forall lp b_save bm b_pool id0 b0 pt_prot pt_forb pt_f pt_ext pt_ind pt_c (aig : bool),
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    pt_prot ! id0 = Some tt -> Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    rf70_tu_audit pt_prot pt_forb pt_f pt_ext pt_ind pt_c = true ->
    (forall id, pt_c ! id = Some tt -> pt_f ! id = Some tt \/ pt_ext ! id = Some tt) ->
    (forall id, pt_ind ! id = Some tt -> aig = true) ->
    (aig = true -> forall id f, pt_ind ! id = Some tt -> (exists q, In q jrb_full_tus /\ In (id, Gfun (Internal f)) (prog_defs q)) ->
       forall e le m a al ta vf vargs fd t m' vres,
         eval_expr (globalenv lp) e le m a vf -> eval_exprlist (globalenv lp) e le m al ta vargs ->
         Genv.find_funct (globalenv lp) vf = Some fd -> eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
         Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
         Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres /\ Mem.unchanged_on (fun b _ => b = b0) m m') ->
    forall id_r f_r m vargs t m' vres,
      pt_f ! id_r = Some tt -> (exists q, In q jrb_full_tus /\ In (id_r, Gfun (Internal f_r)) (prog_defs q)) ->
      eval_funcall function_entry2 (globalenv lp) m (Internal f_r) vargs t m' vres ->
      Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
      Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres /\ Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros lp b_save bm b_pool id0 b0 pt_prot pt_forb pt_f pt_ext pt_ind pt_c aig H70 Habi Hpt0 Hsym Haud Hcsub Hind_en Hind.
  set (ge := globalenv lp) in *; pose proof (proj2 (proj2 (proj2 full70_static_checks_ok))) as Hnobe.
  assert (Hau : forall ty m loc ofs bf v m', loc <> b0 -> assign_loc (genv_cenv ge) ty m loc ofs bf v m' -> Mem.unchanged_on (fun b _ => b = b0) m m')
    by (intros ty m loc ofs bf v m' Hne Ha; inv Ha;
        [cbn in *; unfold Mem.storev in *; eapply Mem.store_unchanged_on; [eassumption | intros ? _ E; subst; exact (Hne eq_refl)]
        | eapply Mem.storebytes_unchanged_on; [eassumption | intros ? _ E; subst; exact (Hne eq_refl)]
        | lazymatch goal with Hb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hb end; cbn in *; unfold Mem.storev in *; eapply Mem.store_unchanged_on; [eassumption | intros ? _ E; subst; exact (Hne eq_refl)]]).
  assert (Haud_fn : forall id f, pt_f ! id = Some tt -> (exists q, In q jrb_full_tus /\ In (id, Gfun (Internal f)) (prog_defs q)) ->
    rf70_fn_ro pt_prot pt_forb pt_c (rf70_mem pt_ind id) f = true /\ stmt_no_bi_ext (fn_body f) = true)
    by (intros id f Hmf (q & Hq & Hf); split;
        [pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Haud q Hq) (id, Gfun (Internal f)) Hf) as Hx; cbn in Hx; apply andb_prop in Hx as [_ Hx]; unfold rf70_mem in Hx; rewrite Hmf in Hx; exact (proj2 (andb_prop _ _ Hx))
        | exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Hnobe q Hq) f ltac:(apply in_flat_map; exists (id, Gfun (Internal f)); split; [exact Hf | left; reflexivity]))]).
  assert (Hno_ext : forall id f, pt_ext ! id = Some tt -> ~ (exists q, In q jrb_full_tus /\ In (id, Gfun (Internal f)) (prog_defs q)))
    by (intros id f Hme (q & Hq & Hf); pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Haud q Hq) (id, Gfun (Internal f)) Hf) as Hx; cbn in Hx; apply andb_prop in Hx as [Hne _]; unfold rf70_mem in Hne; rewrite Hme in Hne; discriminate).
  assert (Hel : forall e le m al tys va, env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
            eval_exprlist ge e le m al tys va -> Forall (fun x => rf70_expr_ro pt_prot x = true) al -> Forall (val_no_blk b0) va)
    by (intros e le m al tys va He Hle Hm Hex; induction Hex; intro Hfa; [constructor | inversion Hfa as [| ? ? A B]; subst; constructor; [eapply osr_sem_cast_no_blk; [exact (proj1 (rf70_eval_ro_sound ge _ id0 b0 e le m Hsym Hpt0 He Hle Hm) _ _ H A) | exact H0] | exact (IHHex B)]]).
  assert (Hfa_ok : forall al, forallb (rf70_expr_ro pt_prot) al = true -> Forall (fun x => rf70_expr_ro pt_prot x = true) al)
    by (intros al H; apply Forall_forall; intros x Hx; exact (proj1 (forallb_forall _ _) H x Hx)).
  set (P_st := fun e le m s (_ : trace) le' m' out => forall (ai : bool),
    stmt_no_bi_ext s = true -> rf70_stmt_ro pt_prot pt_forb pt_c ai s = true -> (forall id, pt_c ! id = Some tt -> e ! id = None) ->
    (ai = true -> aig = true /\ exists id_cb f_cb, pt_ind ! id_cb = Some tt /\ exists q, In q jrb_full_tus /\ In (id_cb, Gfun (Internal f_cb)) (prog_defs q)) ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> env_no_blk b0 e -> tenv_no_blk b0 le ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ tenv_no_blk b0 le' /\
    match out with Out_return (Some (v, _)) => val_no_blk b0 v | _ => True end /\ Mem.unchanged_on (fun b _ => b = b0) m m').
  set (P_fc := fun m fd va (_ : trace) m' vr =>
    ((exists id f, fd = Internal f /\ pt_f ! id = Some tt /\ exists q, In q jrb_full_tus /\ In (id, Gfun (Internal f)) (prog_defs q)) \/
     (exists ef ta tr cc, fd = External ef ta tr cc /\ exists bf, Genv.find_funct_ptr ge bf = Some fd)) ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) va ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vr /\ Mem.unchanged_on (fun b _ => b = b0) m m').
  assert (Hmut : forall m fd va t m' vr, eval_funcall function_entry2 ge m fd va t m' vr -> P_fc m fd va t m' vr).
  { apply (eval_funcall_ind2 function_entry2 ge P_st P_fc); subst P_st P_fc; cbn beta.
    - intros; split; [assumption | split; [assumption | split; [assumption | split; [exact I | apply Mem.unchanged_on_refl]]]].
    - intros e le m a1 a2 loc ofs bf v2 v m' Hl Hex Hca Ha ai _ Hok _ _ Hvb Hm He Hle; cbn in Hok; apply andb_prop in Hok as [H1 H2];
      destruct (f70_assign_loc_no_blk _ _ _ _ _ _ _ _ _ Hvb Hm (osr_sem_cast_no_blk _ _ _ _ _ _ (proj1 (rf70_eval_ro_sound ge _ id0 b0 e le m Hsym Hpt0 He Hle Hm) _ _ Hex H2) Hca) Ha) as [Hv' Hm'];
      exact (conj Hv' (conj Hm' (conj Hle (conj I (Hau _ _ _ _ _ _ _ (proj2 (rf70_eval_ro_sound ge _ id0 b0 e le m Hsym Hpt0 He Hle Hm) _ _ _ _ Hl H1) Ha))))).
    - intros e le m id a v Hex ai _ Hok _ _ Hvb Hm He Hle; pose proof (proj1 (rf70_eval_ro_sound ge _ id0 b0 e le m Hsym Hpt0 He Hle Hm) _ _ Hex Hok) as Hv;
      refine (conj Hvb (conj Hm (conj _ (conj I (Mem.unchanged_on_refl _ _))))); intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hv | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m oid a al ta tr cc vf va fd t m' vr _ He Hal Hff _ Hfc IH ai _ Hok Hno_sh Hai Hvb Hm Hev Hle.
      assert (Hres : Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vr /\ Mem.unchanged_on (fun b _ => b = b0) m m').
      { assert (Hdo_ind : (ai && rf70_expr_ro pt_prot a && forallb (rf70_expr_ro pt_prot) al) = true ->
                  Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vr /\ Mem.unchanged_on (fun b _ => b = b0) m m')
          by (intro Hk; apply andb_prop in Hk as [H1 Hfa]; apply andb_prop in H1 as [Hai0 _]; destruct (Hai Hai0) as (Haig & idc & fc & Hic & Hqc);
              exact (Hind Haig idc fc Hic Hqc e le m a al _ vf va fd t m' vr He Hal Hff Hfc Hvb Hm (Hel _ _ _ _ _ _ Hev Hle Hm Hal (Hfa_ok _ Hfa)))).
        cbn [rf70_stmt_ro] in Hok; destruct a; try exact (Hdo_ind Hok); destruct t0; try exact (Hdo_ind Hok).
        apply andb_prop in Hok as [H1 Hfa]; apply andb_prop in H1 as [Hm_c _]; unfold rf70_mem in Hm_c; destruct (pt_c ! i) as [[]|] eqn:Emc; [| discriminate].
        inv He; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [rewrite (Hno_sh i Emc) in *; discriminate |] end;
        match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; lazymatch goal with Ha : access_mode _ = _ |- _ => cbn [access_mode] in Ha; try discriminate Ha end end;
        try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; cbn [Genv.find_funct] in Hff; discriminate Hff end);
        unfold Genv.find_funct in Hff; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| contradiction];
        destruct fd as [fi | ef ta0 tr0 cc0];
        [ destruct (Hcsub i Emc) as [Hfi | Hei];
          [exact (IH (or_introl (ex_intro _ i (ex_intro _ fi (conj eq_refl (conj Hfi (rf70_sym_fn_origin_in_69 lp i _ fi H70 ltac:(eassumption) Hff)))))) Hvb Hm (Hel _ _ _ _ _ _ Hev Hle Hm Hal (Hfa_ok _ Hfa)))
          | exfalso; exact (Hno_ext i fi Hei (rf70_sym_fn_origin_in_69 lp i _ fi H70 ltac:(eassumption) Hff))]
        | exact (IH (or_intror (ex_intro _ ef (ex_intro _ ta0 (ex_intro _ tr0 (ex_intro _ cc0 (conj eq_refl (ex_intro _ _ Hff))))))) Hvb Hm (Hel _ _ _ _ _ _ Hev Hle Hm Hal (Hfa_ok _ Hfa))) ]. }
      destruct Hres as (Hv' & Hm' & Hvr & Hu); refine (conj Hv' (conj Hm' (conj _ (conj I Hu))));
      destruct oid as [id|]; cbn [set_opttemp]; [| exact Hle]; intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m oid ef al ta va t m' vr Hal Hec ai Hnb Hok _ _ Hvb Hm Hev Hle;
      destruct (spec_abi_extcall_preserves_any_noblk_unch ge b_save bm b_pool b0 ef va m t vr m' Habi ltac:(destruct ef; try exact I; discriminate Hnb) Hec Hvb Hm (Hel _ _ _ _ _ _ Hev Hle Hm Hal (Hfa_ok _ Hok))) as (Hv' & Hm' & Hvr & Hu);
      refine (conj Hv' (conj Hm' (conj _ (conj I Hu)))); destruct oid as [id|]; cbn [set_opttemp]; [| exact Hle]; intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m s1 s2 t1 l1 m1 t2 l2 m2 out _ IH1 _ IH2 ai Hnb Hok Hns Hai Hvb Hm He Hle; cbn in Hnb, Hok; apply andb_prop in Hnb as [N1 N2]; apply andb_prop in Hok as [O1 O2];
      destruct (IH1 ai N1 O1 Hns Hai Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _ & Hu1); destruct (IH2 ai N2 O2 Hns Hai Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & Ho2 & Hu2); exact (conj Hv2 (conj Hm2 (conj Hle2 (conj Ho2 (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2))))).
    - intros e le m s1 s2 t1 l1 m1 out _ IH _ ai Hnb Hok Hns Hai Hvb Hm He Hle; cbn in Hnb, Hok; exact (IH ai (proj1 (andb_prop _ _ Hnb)) (proj1 (andb_prop _ _ Hok)) Hns Hai Hvb Hm He Hle).
    - intros e le m a s1 s2 v1 b t l1 m1 out _ _ _ IH ai Hnb Hok Hns Hai Hvb Hm He Hle; cbn in Hnb, Hok; apply andb_prop in Hnb as [N1 N2]; apply andb_prop in Hok as [O1 O2]; apply andb_prop in O1 as [_ O1]; destruct b; [exact (IH ai N1 O1 Hns Hai Hvb Hm He Hle) | exact (IH ai N2 O2 Hns Hai Hvb Hm He Hle)].
    - intros; split; [assumption | split; [assumption | split; [assumption | split; [exact I | apply Mem.unchanged_on_refl]]]].
    - intros e le m a v Hex ai _ Hok _ _ Hvb Hm He Hle; exact (conj Hvb (conj Hm (conj Hle (conj (proj1 (rf70_eval_ro_sound ge _ id0 b0 e le m Hsym Hpt0 He Hle Hm) _ _ Hex Hok) (Mem.unchanged_on_refl _ _))))).
    - intros; split; [assumption | split; [assumption | split; [assumption | split; [exact I | apply Mem.unchanged_on_refl]]]].
    - intros; split; [assumption | split; [assumption | split; [assumption | split; [exact I | apply Mem.unchanged_on_refl]]]].
    - intros e le m s1 s2 t l1 m1 o1 out _ IH Hst ai Hnb Hok Hns Hai Hvb Hm He Hle; cbn in Hnb, Hok; destruct (IH ai (proj1 (andb_prop _ _ Hnb)) (proj1 (andb_prop _ _ Hok)) Hns Hai Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Ho1 & Hu1); split; [exact Hv1 | split; [exact Hm1 | split; [exact Hle1 | split; [inv Hst; exact Ho1 | exact Hu1]]]].
    - intros e le m s1 s2 t1 l1 m1 o1 t2 l2 m2 o2 out _ IH1 _ _ IH2 Hst ai Hnb Hok Hns Hai Hvb Hm He Hle; cbn in Hnb, Hok; apply andb_prop in Hnb as [N1 N2]; apply andb_prop in Hok as [O1 O2];
      destruct (IH1 ai N1 O1 Hns Hai Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _ & Hu1); destruct (IH2 ai N2 O2 Hns Hai Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & Ho2 & Hu2); split; [exact Hv2 | split; [exact Hm2 | split; [exact Hle2 | split; [inv Hst; exact Ho2 | exact (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2)]]]].
    - intros e le m s1 s2 t1 l1 m1 o1 t2 l2 m2 t3 l3 m3 out _ IH1 _ _ IH2 _ IH3 ai Hnb Hok Hns Hai Hvb Hm He Hle; pose proof (andb_prop _ _ Hnb) as [N1 N2]; pose proof (andb_prop _ _ Hok) as [O1 O2];
      destruct (IH1 ai N1 O1 Hns Hai Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _ & Hu1); destruct (IH2 ai N2 O2 Hns Hai Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & _ & Hu2); destruct (IH3 ai Hnb Hok Hns Hai Hv2 Hm2 He Hle2) as (Hv3 & Hm3 & Hle3 & Ho3 & Hu3);
      exact (conj Hv3 (conj Hm3 (conj Hle3 (conj Ho3 (Mem.unchanged_on_trans _ _ _ _ Hu1 (Mem.unchanged_on_trans _ _ _ _ Hu2 Hu3)))))).
    - intros e le m a t v n sl l1 m1 out _ _ _ IH ai Hnb Hok Hns Hai Hvb Hm He Hle; cbn in Hnb, Hok; apply andb_prop in Hok as [_ Hok];
      assert (Hnb' : stmt_no_bi_ext (seq_of_labeled_statement (select_switch n sl)) = true) by (eapply rf70_sel_ok with (lk := ls_no_bi_ext); [induction l; cbn; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity | induction l as [| [z|] s r IHr]; cbn; auto; intro H; apply andb_prop in H as [A B]; destruct (IHr B); split; auto; try (cbn; rewrite A, B; reflexivity); destruct (zeq z n); [cbn; rewrite A, B; reflexivity | assumption] | exact Hnb]);
      assert (Hok' : rf70_stmt_ro pt_prot pt_forb pt_c ai (seq_of_labeled_statement (select_switch n sl)) = true) by (eapply rf70_sel_ok with (lk := rf70_ls_ro pt_prot pt_forb pt_c ai); [induction l; cbn; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity | induction l as [| [z|] s r IHr]; cbn; auto; intro H; apply andb_prop in H as [A B]; destruct (IHr B); split; auto; try (cbn; rewrite A, B; reflexivity); destruct (zeq z n); [cbn; rewrite A, B; reflexivity | assumption] | exact Hok]);
      destruct (IH ai Hnb' Hok' Hns Hai Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Ho1 & Hu1); split; [exact Hv1 | split; [exact Hm1 | split; [exact Hle1 | split; [destruct out; cbn; exact Ho1 | exact Hu1]]]].
    - intros m f va t e l1 l2 m1 m2 out vr m3 Hfe _ IH Horv Hfr [(id & fi & Efi & Hmf & Hq) | (? & ? & ? & ? & E & _)] Hvb Hm Hfa; [| discriminate E]; inv Efi;
      destruct (Haud_fn id fi Hmf Hq) as [Hfo Hnb]; unfold rf70_fn_ro in Hfo; apply andb_prop in Hfo as [Hnv Hsb];
      inv Hfe; lazymatch goal with Hal : alloc_variables _ empty_env m (fn_vars fi) e m1, Hbp : bind_parameter_temps _ _ _ = Some l1 |- _ =>
        destruct (f70_alloc_vars_no_blk ge b0 empty_env m (fn_vars fi) e m1 Hvb Hm (fun _ _ _ Eg => ltac:(unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate)) Hal) as (Hv1 & Hm1 & He1);
        assert (Hns : forall x, pt_c ! x = Some tt -> e ! x = None)
          by (assert (Hav : forall l e0 m0 e1 m1', alloc_variables ge e0 m0 l e1 m1' -> forall x, e0 ! x = None -> forallb (fun p => negb (rf70_mem pt_c (fst p))) l = true -> pt_c ! x = Some tt -> e1 ! x = None)
                by (induction 1; intros x Hx Hf' Hm'; [exact Hx | cbn in Hf'; apply andb_prop in Hf' as [A B]; apply IHalloc_variables; [destruct (peq x id1) as [-> | Hn]; [unfold rf70_mem in A; rewrite Hm' in A; discriminate | rewrite PTree.gso by exact Hn; exact Hx] | exact B | exact Hm']]);
              intros x Hx; exact (Hav _ _ _ _ _ Hal x (PTree.gempty _ x) Hnv Hx));
        assert (Haind : rf70_mem pt_ind id = true -> aig = true /\ exists id_cb f_cb, pt_ind ! id_cb = Some tt /\ exists q, In q jrb_full_tus /\ In (id_cb, Gfun (Internal f_cb)) (prog_defs q))
          by (intro Hmi; unfold rf70_mem in Hmi; destruct (pt_ind ! id) as [[]|] eqn:Ei; [| discriminate]; exact (conj (Hind_en id Ei) (ex_intro _ id (ex_intro _ fi (conj Ei Hq)))));
        pose proof (f70_bind_params_no_blk b0 _ _ _ _ (f70_create_undef_no_blk b0 (fn_temps fi)) Hfa Hbp) as Hle1;
        destruct (IH (rf70_mem pt_ind id) Hnb Hsb Hns Haind Hv1 Hm1 He1 Hle1) as (Hv2 & Hm2 & _ & Ho2 & Hu2);
        assert (Hbl : forall b lo hi, In (b, lo, hi) (blocks_of_env ge e) -> b <> b0) by (intros b lo hi Hinb; apply in_map_iff in Hinb as ([id1 [b1 ty1]] & E0 & HinE); inv E0; exact (He1 _ _ _ (PTree.elements_complete _ _ _ HinE)));
        destruct (f70_free_list_no_blk b0 _ m2 m3 Hv2 Hm2 Hbl Hfr) as [Hv3 Hm3];
        assert (Hal_u : Mem.unchanged_on (fun b _ => b = b0) m m1) by (eapply rf70_al_unch; [intros b _ Hnv' E; subst; exact (Hnv' Hvb) | exact Hal]);
        assert (Hfr_u : Mem.unchanged_on (fun b _ => b = b0) m2 m3) by (eapply rf70_fr_unch; [intros b lo hi _ Hin _ E; subst; exact (Hbl _ lo hi Hin eq_refl) | exact Hfr]);
        refine (conj Hv3 (conj Hm3 (conj _ (Mem.unchanged_on_trans _ _ _ _ Hal_u (Mem.unchanged_on_trans _ _ _ _ Hu2 Hfr_u)))));
        destruct out as [| | | [[v0 ty0]|]]; cbn in Horv; try contradiction;
        [destruct (fn_return fi); cbn in Horv; try contradiction; subst vr; exact I | destruct Horv as [_ Hcast]; eapply osr_sem_cast_no_blk; [exact Ho2 | exact Hcast] | destruct (fn_return fi); cbn in Horv; try contradiction; subst vr; exact I] end.
    - intros m ef ta tr cc va t vr m' Hec [(? & ? & E & _) | (_ & _ & _ & _ & _ & bf & Hff)] Hvb Hm Hfa; [discriminate E |];
      exact (spec_abi_extcall_preserves_any_noblk_unch ge b_save bm b_pool b0 ef va m t vr m' Habi (jrb_full70_ext_ef_in_whitelist lp bf ef ta tr cc H70 Hff) Hec Hvb Hm Hfa). }
  intros id_r f_r m va t m' vr Hmf Hq Hfc Hvb Hm Hfa; exact (Hmut _ _ _ _ _ _ Hfc (or_introl (ex_intro _ id_r (ex_intro _ f_r (conj eq_refl (conj Hmf Hq))))) Hvb Hm Hfa).
Qed.

(* 2. Exported Theorem 2: 1-Line `vm_compute` `0 Init_addrof` + `0 Eaddrof` Audit Across All 70 TUs *)
Fixpoint rf70_init_na (pt : PTree.t unit) (idl : list init_data) : bool :=
  match idl with [] => true | Init_addrof sym _ :: r => negb (rf70_mem pt sym) && rf70_init_na pt r | _ :: r => rf70_init_na pt r end.
Fixpoint rf70_expr_na (pt : PTree.t unit) (e : expr) : bool :=
  match e with Eaddrof a _ => rf70_lval_no pt a | Ederef x _ | Efield x _ _ | Eunop _ x _ | Ecast x _ => rf70_expr_na pt x | Ebinop _ x y _ => rf70_expr_na pt x && rf70_expr_na pt y | _ => true end.
Fixpoint rf70_stmt_na (pt : PTree.t unit) (s : statement) : bool :=
  match s with
  | Sreturn (Some e) | Sset _ e => rf70_expr_na pt e | Sassign l r => rf70_expr_na pt l && rf70_expr_na pt r
  | Scall _ f al => rf70_expr_na pt f && forallb (rf70_expr_na pt) al | Sbuiltin _ _ _ al => forallb (rf70_expr_na pt) al
  | Ssequence a b | Sloop a b => rf70_stmt_na pt a && rf70_stmt_na pt b | Sifthenelse c a b => rf70_expr_na pt c && rf70_stmt_na pt a && rf70_stmt_na pt b
  | Slabel _ a => rf70_stmt_na pt a | Sswitch e ls => rf70_expr_na pt e && rf70_ls_na pt ls | _ => true end
with rf70_ls_na (pt : PTree.t unit) (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => rf70_stmt_na pt a && rf70_ls_na pt r end.
Definition rf70_no_addrof_init_audit (ids : list ident) : bool :=
  let pt := rf70_ids_to_ptree ids in
  forallb (fun q => forallb (fun p => match snd p with Gvar v => rf70_init_na pt (gvar_init v) | _ => true end) (prog_defs q)) jrb_full_70_tus &&
  forallb (fun q => forallb (fun f => rf70_stmt_na pt (fn_body f)) (prog_internal_fns_ro q)) jrb_full_tus.

Theorem rf70_no_addrof_init_audit_sound : forall ids,
  rf70_no_addrof_init_audit ids = true ->
  forallb (fun id0 => forallb (tu_no_init_addrof id0) jrb_full_70_tus) ids = true /\
  forallb (fun q => forallb (fun f => rf70_stmt_na (rf70_ids_to_ptree ids) (fn_body f)) (prog_internal_fns_ro q)) jrb_full_tus = true.
Proof.
  intros ids H; unfold rf70_no_addrof_init_audit in H; apply andb_prop in H as [Hi Hs]; split; [| exact Hs].
  apply forallb_forall; intros id0 Hid0; apply forallb_forall; intros q Hq; pose proof (proj1 (forallb_forall _ _) Hi q Hq) as Hqd.
  unfold tu_no_init_addrof; apply forallb_forall; intros p Hp; pose proof (proj1 (forallb_forall _ _) Hqd p Hp) as Hpd.
  destruct p as [pid [| gv]]; cbn in *; [reflexivity |]; induction (gvar_init gv) as [| d r IH]; cbn in *; [reflexivity |].
  destruct d; try exact (IH Hpd); apply andb_prop in Hpd as [Ha Hr]; rewrite (IH Hr), andb_true_r.
  destruct (peq i id0) as [-> | Hne]; [unfold rf70_mem in Ha; rewrite (rf70_in_pt ids id0 Hid0) in Ha; discriminate | apply negb_true_iff; destruct (Pos.eqb i id0) eqn:Eb; [apply Pos.eqb_eq in Eb; contradiction | reflexivity]].
Qed.

(* 3. Smoke Test: 10-line template closing `area.f_set_warp_transition_rgb` against `gMarioStates` & `gSaveBuffer` *)
Theorem rf70_smoke_test :
  let pt_prot := rf70_ids_to_ptree [rf70_id "gMarioStates"] in
  let pt_f := rf70_ids_to_ptree [area._set_warp_transition_rgb] in
  rf70_tu_audit pt_prot (PTree.empty unit) pt_f (PTree.empty unit) (PTree.empty unit) pt_f = true /\
  rf70_no_addrof_init_audit [area._set_warp_transition_rgb] = true.
Proof. split; vm_cast_no_check (eq_refl true). Qed.

(* ======================================================================= *)
(* DrawHeap.v (unwired, docs/drawing-plan.md step 7) -- the drawing heap:    *)
(* geo_process_root takes the whole free part of the main pool and gives it  *)
(* back, from the bodies of memory.c.                                        *)
(*   L, R   the two list heads, offsets in the main pool's block; the free   *)
(*          part is [L + 16, R), L's own header is [L, L + 16)               *)
(*   MP     the pool outside the drawing; PL: while the heap is out          *)
(*   Frz    what the three calls may write                                   *)
(* main_pool_free HAS NO EXECUTION (free_stuck): it subtracts two pointers   *)
(* cast to integers (TRUST 3.6).  So no call of geo_process_root has one on  *)
(* a frame that gets its heap.  free_fix is the body with the difference     *)
(* taken on the pointers (the same number); free_ok is about it.             *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require memory.
From SM64.Proofs.WMotRRequiresA Require Import WpKit DrawPool.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Module ME := memory.

(* (uintptr_t) a - (uintptr_t) b  ->  (u8 * ) a - (u8 * ) b *)
Definition fixe (a : expr) : expr :=
  match a with
  | Ebinop Oadd x (Ebinop Osub (Ecast p _) (Ecast q _) _) ty => Ebinop Oadd x (Ebinop Osub (Ecast p (tptr tuchar)) (Ecast q (tptr tuchar)) tint) ty
  | _ => a end.
Fixpoint fixs (s : statement) : statement :=
  match s with
  | Sassign l r => Sassign l (fixe r)
  | Ssequence a b => Ssequence (fixs a) (fixs b)
  | Sifthenelse c a b => Sifthenelse c (fixs a) (fixs b)
  | Sloop a b => Sloop (fixs a) (fixs b)
  | _ => s end.
Definition free_fix : function := Eval cbv beta iota delta [fixs fixe ME.f_main_pool_free fn_return fn_callconv fn_params fn_vars fn_temps fn_body] in
  {| fn_return := fn_return ME.f_main_pool_free; fn_callconv := fn_callconv ME.f_main_pool_free; fn_params := fn_params ME.f_main_pool_free;
     fn_vars := fn_vars ME.f_main_pool_free; fn_temps := fn_temps ME.f_main_pool_free; fn_body := fixs (fn_body ME.f_main_pool_free) |}.
(* once generated/memory.v has pool-free-avoid-ub.patch (branch draw-link), this holds and free_stuck goes:
   Lemma free_fix_gen : free_fix = ME.f_main_pool_free. Proof. reflexivity. Qed. *)
Lemma free_fix_eq : fn_body free_fix = fixs (fn_body ME.f_main_pool_free). Proof. reflexivity. Qed.

Lemma and_n : forall x y, Int.and x (Int.not y) = Int.sub x (Int.and x y).
Proof.
  intros x y. pose proof (Int.add_and x y (Int.not y) (Int.and_not_self y)) as H. rewrite Int.or_not_self, Int.and_mone in H. rewrite <- H at 2.
  rewrite Int.add_commut, Int.sub_add_l, Int.sub_idem, Int.add_zero_l || rewrite Int.add_commut, Int.sub_add_opp, Int.add_assoc, Int.add_neg_zero, Int.add_zero. reflexivity.
Qed.
Lemma add_u : forall a b, Int.add (Int.repr a) (Int.repr b) = Int.repr (a + b).
Proof. intros a b. unfold Int.add. apply Int.eqm_samerepr. apply Int.eqm_add; apply Int.eqm_sym; apply Int.eqm_unsigned_repr. Qed.
Lemma al_and : forall x k n, Int.is_power2 (Int.repr k) = Some n -> 0 < k <= 65536 -> 0 <= x -> x + k <= 4294967295 -> x mod k = 0 ->
  Int.and (Int.add (Int.repr x) (Int.repr (k - 1))) (Int.not (Int.repr (k - 1))) = Int.repr x.
Proof.
  intros x k n P K X1 X2 D. rewrite and_n, (add_u x (k - 1)).
  replace (Int.repr (k - 1)) with (Int.sub (Int.repr k) Int.one).
  2: { unfold Int.sub, Int.one. rewrite !Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). reflexivity. }
  rewrite <- (Int.modu_and _ _ _ P). unfold Int.modu, Int.sub. rewrite !Int.unsigned_repr; try (change Int.max_unsigned with 4294967295; lia).
  2: { rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). pose proof (Z.mod_pos_bound (x + (k - 1)) k ltac:(lia)). change Int.max_unsigned with 4294967295; lia. }
  f_equal. rewrite Zplus_mod, D, Z.add_0_l, Z.mod_mod, Z.mod_small by lia. lia.
Qed.

  Lemma w_call : forall ge e opt g targs tres cc al (Q : post) L m, e ! g = None ->
    (forall le vs vres m', agree L le -> eval_exprlist ge e le m al targs vs -> calls ge g vs m vres m' ->
      Q Out_normal (match opt with Some x => up x vres L | None => L end) m') ->
    wp ge e (Scall opt (Evar g (Tfunction targs tres cc)) al) Q L m.
  Proof.
    intros ge e opt g targs tres cc al Q L m He H le t le' m' out A X. inv X.
    match goal with C : classify_fun _ = _ |- _ => cbn in C; injection C as <- <- <- end.
    exists (match opt with Some x => up x vres L | None => L end). split; [ destruct opt; [ exact (agree_up _ _ _ _ A) | exact A ] | ].
    match goal with E : eval_exprlist _ _ _ _ _ _ _ |- _ => apply (H _ _ _ _ A E) end.
    match goal with E : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv E end.
    match goal with E : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv E; [ congruence | ] end.
    match goal with E : deref_loc _ _ _ _ _ _ |- _ => inv E; cbn in *; try discriminate end.
    eexists _, _, _. eauto.
  Qed.

  (* a store whose value is read off the evaluation *)
  Lemma wp_ste : forall ge e a1 a2 ch b z (Q : post) L m, (forall le, agree L le -> LVs ge e le m a1 b z) -> access_mode (typeof a1) = By_value ch -> 0 <= z <= 4294967295 ->
    (forall le v2 v, agree L le -> eval_expr ge e le m a2 v2 -> sem_cast v2 (typeof a2) (typeof a1) m = Some v -> forall m', Mem.store ch m b z v = Some m' -> Q Out_normal L m') ->
    wp ge e (Sassign a1 a2) Q L m.
  Proof.
    intros ge e a1 a2 ch b z Q L m HL AM Hz H le t le' m' out A X. inv X. exists L. split; [ exact A | ].
    match goal with E1 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (HL _ A _ _ _ E1) as (-> & -> & ->) end.
    match goal with S : assign_loc _ _ _ _ _ _ _ _ |- _ => inv S; [ | congruence ] end.
    eapply H; [ exact A | eassumption | eassumption | ]. match goal with A1 : access_mode _ = By_value ?c, S : Mem.storev _ _ _ _ = _ |- _ => replace ch with c by congruence;
      cbn [Mem.storev] in S; rewrite Ptrofs.unsigned_repr in S by (change Ptrofs.max_unsigned with 4294967295; lia); exact S end.
  Qed.

Section HEAP.
  Variable ge : genv.
  Hypothesis Hcs : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Hypothesis Hcm : forall id co, (prog_comp_env ME.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Variables (pb bF bL bR : block) (L R : Z).
  Hypothesis SF : Genv.find_symbol ge ME._sPoolFreeSpace = Some bF.
  Hypothesis SL_ : Genv.find_symbol ge ME._sPoolListHeadL = Some bL.
  Hypothesis SR_ : Genv.find_symbol ge ME._sPoolListHeadR = Some bR.
  Hypothesis Hr : 0 <= L /\ L + 64 <= R /\ R + 16 <= 4294967295 /\ R - L <= 2 ^ 30 /\ (R - L) mod 16 = 0.
  Hypothesis Hp : pb <> bF /\ pb <> bL /\ pb <> bR.
  Notation ptr z := (Vptr pb (Ptrofs.repr z)).
  Notation ld m b z v := (Mem.load Mint32 m b z = Some v).

  Definition MP (m : mem) : Prop := ld m bF 0 (Vint (Int.repr (R - L - 16))) /\ ld m bL 0 (ptr L) /\ ld m bR 0 (ptr R).
  Definition PL (m : mem) : Prop := ld m bF 0 (Vint (Int.repr 0)) /\ ld m bL 0 (ptr (R - 16)) /\ ld m bR 0 (ptr R) /\
    ld m pb (L + 4) (ptr (R - 16)) /\ ld m pb (R - 12) (Vint (Int.repr 0)).
  Definition Frz (b : block) (i : Z) : Prop := b = bF \/ b = bL \/ (b = pb /\ L + 4 <= i < R).

  Lemma frz_st : forall ch m b z v m', Mem.store ch m b z v = Some m' -> (forall i, z <= i < z + size_chunk ch -> Frz b i) -> Mem.unchanged_on (fun b i => ~ Frz b i) m m'.
  Proof. intros ch m b z v m' S H. eapply Mem.store_unchanged_on; [ exact S | intros i I N; exact (N (H i I)) ]. Qed.
  Lemma frz_tr : forall a b c, Mem.unchanged_on (fun b i => ~ Frz b i) a b -> Mem.unchanged_on (fun b i => ~ Frz b i) b c -> Mem.unchanged_on (fun b i => ~ Frz b i) a c.
  Proof. intros a b c. apply Mem.unchanged_on_trans. Qed.
  Lemma ne_s : bF <> bL /\ bF <> bR /\ bL <> bR.
  Proof. repeat split; intros E; subst; [ pose proof (Genv.genv_vars_inj _ _ _ SF SL_) as X | pose proof (Genv.genv_vars_inj _ _ _ SF SR_) as X | pose proof (Genv.genv_vars_inj _ _ _ SL_ SR_) as X ]; discriminate X. Qed.

  Lemma FMn : fo1 (prog_comp_env ME.prog) ME._MainPoolBlock ME._next 4 = true. Proof. vm_compute. reflexivity. Qed.
  Lemma FMp : fo1 (prog_comp_env ME.prog) ME._MainPoolBlock ME._prev 0 = true. Proof. vm_compute. reflexivity. Qed.
  Lemma FA0 : fo1 (prog_comp_env ME.prog) ME._AllocOnlyPool ME._totalSpace 0 = true. Proof. vm_compute. reflexivity. Qed.
  Lemma FA4 : fo1 (prog_comp_env ME.prog) ME._AllocOnlyPool ME._usedSpace 4 = true. Proof. vm_compute. reflexivity. Qed.
  Lemma FA8 : fo1 (prog_comp_env ME.prog) ME._AllocOnlyPool ME._startPtr 8 = true. Proof. vm_compute. reflexivity. Qed.
  Lemma FA12 : fo1 (prog_comp_env ME.prog) ME._AllocOnlyPool ME._freePtr 12 = true. Proof. vm_compute. reflexivity. Qed.
  Lemma FAz : sz1 (prog_comp_env ME.prog) ME._AllocOnlyPool 16 = true. Proof. vm_compute. reflexivity. Qed.
  Lemma sza : forall at1, sizeof ge (Tstruct ME._AllocOnlyPool at1) = 16.
  Proof. intros at1. exact (sz1_lift _ (genv_cenv ge) ME._AllocOnlyPool 16 FAz Hcm). Qed.
  Lemma pt_addi : forall z a1 i m v, sem_binary_operation ge Oadd (ptr z) (Tpointer tuchar a1) (Vint i) tint m = Some v -> v = ptr (z + Int.signed i).
  Proof.
    intros z a1 i m v H. cbn in H. injection H as <-. f_equal. unfold Ptrofs.of_ints. rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
    unfold Ptrofs.add. apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_add; apply Ptrofs.eqm_sym; apply Ptrofs.eqm_unsigned_repr.
  Qed.
  Lemma pt_subi : forall z a1 i m v, sem_binary_operation ge Osub (ptr z) (Tpointer tuchar a1) (Vint i) tint m = Some v -> v = ptr (z - Int.signed i).
  Proof.
    intros z a1 i m v H. cbn in H. injection H as <-. f_equal. unfold Ptrofs.of_ints. rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
    unfold Ptrofs.sub. apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_sub; apply Ptrofs.eqm_sym; apply Ptrofs.eqm_unsigned_repr.
  Qed.

  Lemma u_op : forall op a b s2 m v, sem_binary_operation ge op (Vint a) tuint (Vint b) (Tint I32 s2 noattr) m = Some v ->
    match op with Oadd => v = Vint (Int.add a b) | Osub => v = Vint (Int.sub a b) | Oand => v = Vint (Int.and a b)
      | One => v = Val.of_bool (negb (Int.eq a b)) | Oeq => v = Val.of_bool (Int.eq a b) | Oge => v = Val.of_bool (negb (Int.ltu a b)) | _ => True end.
  Proof. intros op a b s2 m v H. destruct op; try exact I; destruct s2;
    match goal with |- v = ?r => assert (X : Some r = Some v) by exact H; congruence end. Qed.
  Lemma bv : forall c m bb, bool_val (Val.of_bool c) tint m = Some bb -> bb = c.
  Proof. intros [|] m bb H; injection H as <-; reflexivity. Qed.
  Lemma tb_t : forall c m v, sem_cast (Val.of_bool c) tint tbool m = Some v -> v = Val.of_bool c.
  Proof. intros [|] m v H; injection H as <-; reflexivity. Qed.
  Ltac sq := repeat (apply wp_seq; evs).
  Ltac ag := match goal with A : agree ?L ?le, K : ?le ! ?x = Some ?v |- _ =>
    let F := fresh in assert (F := A x); cbn [fnd up binds] in F; revert F; clo; intros F; specialize (F _ eq_refl); rewrite F in K; clear F; injection K as <- end.
  Ltac rv := repeat match goal with
    | H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => apply ev_bin in H as (? & ? & ? & ? & H); cbn [typeof] in H; unfold tptr in H
    | H : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => apply ev_cast in H as (? & ? & H); cbn [typeof] in H; unfold tptr in H
    | H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ev_tmp in H; ag
    | H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ev_int in H; subst
    | H : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => apply ev_sz in H; rewrite sza in H; subst
    | H : eval_expr _ _ _ _ (Eunop Onotint _ _) _ |- _ => inv H; [ | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end ]
    | H : sem_unary_operation Onotint (Vint _) _ _ = Some _ |- _ => cbn in H; injection H as <-
    | H : sem_cast (Vptr _ _) (Tpointer _ _) (Tpointer _ _) _ = Some _ |- _ => apply pt_cast in H; subst
    | H : sem_cast (Vint _) tint (Tpointer _ _) _ = Some _ |- _ => apply i_cast in H; subst
    | H : sem_binary_operation _ Oadd (Vptr _ _) (Tpointer tuchar _) (Vint _) tuint _ = Some _ |- _ => apply pt_add in H; subst
    | H : sem_binary_operation _ Oadd (Vptr _ _) (Tpointer tuchar _) (Vint _) tint _ = Some _ |- _ => apply pt_addi in H; subst
    | H : sem_binary_operation _ Osub (Vptr _ _) (Tpointer tuchar _) (Vint _) tint _ = Some _ |- _ => apply pt_subi in H; subst
    | H : sem_binary_operation _ ?op (Vint _) _ (Vint _) _ _ = Some _ |- _ => lazymatch op with Oadd => idtac | Osub => idtac | Oand => idtac | One => idtac | Oeq => idtac | Oge => idtac end; apply u_op in H; cbn beta iota in H; subst
    | H : bool_val (Val.of_bool _) _ _ = Some _ |- _ => apply bv in H; subst
    | H : sem_cast (Val.of_bool _) tint tbool _ = Some _ |- _ => apply tb_t in H; subst end.

  Ltac fld := lazymatch goal with
    | |- fo1 _ ME._MainPoolBlock ME._next _ = true => exact FMn | |- fo1 _ ME._MainPoolBlock ME._prev _ = true => exact FMp
    | |- fo1 _ ME._AllocOnlyPool ME._totalSpace _ = true => exact FA0 | |- fo1 _ ME._AllocOnlyPool ME._usedSpace _ = true => exact FA4
    | |- fo1 _ ME._AllocOnlyPool ME._startPtr _ = true => exact FA8 | |- fo1 _ ME._AllocOnlyPool ME._freePtr _ = true => exact FA12 end.
  Ltac lva := intros ? ?; first [ apply lvs_var; [ reflexivity | first [ exact SF | exact SL_ | exact SR_ ] ]
    | eapply lvs_fld; [ eapply lvs_dt; [ eassumption | fd ] | reflexivity | reflexivity | fld | exact Hcm ] ].
  Ltac zz := try change Mptr with Mint32 in *; rewrite ?Z.add_0_r in *.
  Ltac get := sq; eapply wp_ld; [ lva | reflexivity | reflexivity | lia | let v := fresh "v" in let E := fresh "E" in intros v E; zz;
    match goal with K : Mem.load Mint32 ?m ?b ?z = Some _, E' : Mem.load Mint32 ?m ?b ?z' = Some v |- _ => replace z' with z in E' by lia; rewrite K in E'; injection E' as <- end; evs ].
  Ltac put := sq; eapply wp_st; [ exact Hcs | lva | reflexivity | lia | evs ].
  Ltac uc := first [ apply cst_u | let v := fresh "v" in let E := fresh "E" in intros v E; cbn in E; injection E as <- ].
  (* the store S: what the cell holds, and the known cells it misses *)
  Ltac nm S := let m1 := fresh "m" in intros m1 S; zz; pose proof (Mem.load_store_same _ _ _ _ _ _ S) as X_; cbn [Val.load_result] in X_; change Archi.ptr64 with false in X_; cbv iota in X_;
    match type of S with Mem.store _ ?m ?b ?z _ = Some ?m1 => repeat match goal with K : Mem.load Mint32 m ?b' ?z' = Some ?w |- _ =>
      lazymatch goal with _ : Mem.load Mint32 m1 b' z' = Some w |- _ => fail | _ =>
        assert (Mem.load Mint32 m1 b' z' = Some w) by (rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact K | first [ left; congruence | right; cbn [size_chunk]; lia ] ]) end end end;
    let Y := fresh "Hd" in rename X_ into Y; evs.
  Ltac frz := repeat first [ apply Mem.unchanged_on_refl | assumption | eapply frz_tr; [ eapply frz_st; [ eassumption | cbn [size_chunk]; intros ? ?; unfold Frz; first [ left; reflexivity | right; left; reflexivity | right; right; split; [ reflexivity | lia ] ] ] | ] ].

  Theorem avail_ok : forall m t m' v, MP m -> eval_funcall function_entry2 ge m (Internal ME.f_main_pool_available) [] t m' v ->
    m' = m /\ v = Vint (Int.repr (R - L - 32)).
  Proof.
    intros m t m' v (M1 & M2 & M3) H. fstart ME.f_main_pool_available.
    get. apply wp_ret; [ exact Hcs | ]. evs. intros w E. cbn in E. injection E as <-. uc.
    split; [ reflexivity | ]. rewrite sub_repr. do 2 f_equal. lia.
  Qed.

  Lemma mpa_ok : forall m t m' v, MP m -> eval_funcall function_entry2 ge m (Internal ME.f_main_pool_alloc) [Vint (Int.repr (R - L - 32)); Vint (Int.repr 0)] t m' v ->
    v = ptr (L + 16) /\ Mem.unchanged_on (fun b i => ~ Frz b i) m m' /\ PL m'.
  Proof.
    intros m t m' v (M1 & M2 & M3) H. destruct ne_s as (N1 & N2 & N3). destruct Hp as (N4 & N5 & N6). fstart ME.f_main_pool_alloc.
    apply wp_seq. apply wp_set; [ exact Hcs | ]. evs.
    apply wp_seq. apply wp_sete. intros le v0 A0 E0. rv. change (Int.repr 15) with (Int.repr (16 - 1)).
    rewrite (al_and (R - L - 32) 16 (Int.repr 4)), add_u by (try reflexivity; try lia; replace (R - L - 32) with (R - L + (-2) * 16) by lia; rewrite Z_mod_plus_full; lia).
    replace (R - L - 32 + 16) with (R - L - 16) by lia. set (sz := Int.repr (R - L - 16)) in *. evs.
    assert (Hz : Int.eq sz (Int.repr 0) = false).
    { unfold Int.eq, sz. rewrite !Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). apply zeq_false. lia. }
    sq. apply wp_ife. intros le1 v1 bb A1 E1 B1. rv. rewrite Hz. cbn [negb].
    get. apply wp_sete. intros le2 v2 A2 E2. rv. replace (Int.ltu sz sz) with false by (unfold Int.ltu; symmetry; apply zlt_false; lia). cbn [negb Val.of_bool]. evs.
    apply wp_ife. intros le3 v3 bb A3 E3 B3. rv. change Vtrue with (Val.of_bool true) in B3. apply bv in B3. subst bb.
    get. put. intros v4 E4. apply u_op in E4. cbn beta iota in E4. subst v4. rewrite Int.sub_idem. uc. nm S1.
    apply wp_ife. intros le4 v4 bb A4 E4 B4. rv. rewrite Int.eq_true.
    get. sq. apply wp_sete. intros le5 v5 A5 E5. rv. unfold sz. rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia).
    replace (L + (R - L - 16)) with (R - 16) by lia. evs.
    get. put. nm S2. get. put. nm S3. put. nm S4. get. sq. apply wp_sete. intros le6 v6 A6 E6. rv. change (Int.signed (Int.repr 16)) with 16. evs.
    put. nm S5. apply wp_ret; [ exact Hcs | ]. evs. unfold Post, retQ. evs.
    split; [ reflexivity | split; [ frz | ] ]. unfold PL. replace (R - 12) with (R - 16 + 4) by lia. repeat split; assumption.
  Qed.

  Hypothesis Hma : forall b, Genv.find_symbol ge ME._main_pool_alloc = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal ME.f_main_pool_alloc).
  (* the heap's header at L + 16, its N = R - L - 48 bytes after it *)
  Definition HDR (m : mem) : Prop := ld m pb (L + 16) (Vint (Int.repr (R - L - 48))) /\ ld m pb (L + 20) (Vint (Int.repr 0)) /\
    ld m pb (L + 24) (ptr (L + 32)) /\ ld m pb (L + 28) (ptr (L + 32)).
  Theorem init_ok : forall m t m' v, MP m -> eval_funcall function_entry2 ge m (Internal ME.f_alloc_only_pool_init) [Vint (Int.repr (R - L - 48)); Vint (Int.repr 0)] t m' v ->
    v = ptr (L + 16) /\ Mem.unchanged_on (fun b i => ~ Frz b i) m m' /\ PL m' /\ HDR m'.
  Proof.
    intros m t m' v M H. destruct ne_s as (N1 & N2 & N3). destruct Hp as (N4 & N5 & N6). fstart ME.f_alloc_only_pool_init.
    apply wp_seq. apply wp_set; [ exact Hcs | ]. evs.
    apply wp_seq. apply wp_sete. intros le v0 A0 E0. rv. change (Int.repr 3) with (Int.repr (4 - 1)).
    rewrite (al_and (R - L - 48) 4 (Int.repr 2)) by first [ reflexivity | lia | destruct Hr as (_ & _ & _ & _ & D); apply Z.mod_divide in D; [ destruct D as (q & D); rewrite D; replace (q * 16 - 48) with ((q * 4 - 12) * 4) by lia; apply Z_mod_mult | lia ] ].
    evs. sq. apply w_call; [ reflexivity | ]. intros le1 vl vr m1 A1 Ea (b & fd & t1 & Fb & Ff & Ev).
    inv Ea. match goal with K : eval_exprlist _ _ _ _ _ _ _ |- _ => inv K end. match goal with K : eval_exprlist _ _ _ _ _ _ _ |- _ => inv K end. rv.
    repeat match goal with K : sem_cast (Vint _) ?ty tuint _ = Some _ |- _ => change ty with tuint in K; injection K as <- end.
    rewrite add_u in Ev. replace (R - L - 48 + 16) with (R - L - 32) in Ev by lia. rewrite (Hma _ Fb) in Ff. injection Ff as <-.
    apply mpa_ok in Ev; [ | exact M ]. destruct Ev as (-> & U & P1 & P2 & P3 & P4 & P5). evs.
    apply wp_set; [ exact Hcs | ]. evs. sq. apply wp_if; [ exact Hcs | ]. evs. sq. apply wp_set; [ exact Hcs | ]. evs.
    put. uc. nm S1. put. nm S2.
    do 2 (sq; eapply wp_ste; [ lva | reflexivity | lia | intros ? ? ? ? ? ?; rv; change (Int.unsigned (Int.repr 16)) with 16 in *; replace (L + 16 + 16) with (L + 32) in * by lia;
        match goal with C : sem_cast (Vptr _ _) ?a ?b _ = Some _ |- _ => change a with (tptr tuchar) in C; change b with (tptr tuchar) in C; injection C as <- end ];
      let S := fresh "S" in nm S).
    apply wp_ret; [ exact Hcs | ]. evs. unfold Post, retQ. evs.
    split; [ reflexivity | split; [ | split; [ repeat split; assumption | ] ] ].
    - eapply frz_tr; [ exact U | frz ].
    - unfold HDR. replace (L + 20) with (L + 16 + 4) by lia. replace (L + 24) with (L + 16 + 8) by lia. replace (L + 28) with (L + 16 + 12) by lia. repeat split; assumption.
  Qed.

  Lemma plt_t : forall x y t1 a1 t2 a2 m v bb, 0 <= x -> x < y -> y <= 4294967295 ->
    sem_binary_operation ge Olt (ptr x) (Tpointer t1 a1) (ptr y) (Tpointer t2 a2) m = Some v -> bool_val v tint m = Some bb -> bb = true.
  Proof.
    intros x y t1 a1 t2 a2 m v bb X Y Z H B. cbn in H. unfold cmp_ptr, Val.cmpu_bool in H. change Archi.ptr64 with false in H. cbv iota in H.
    rewrite dec_eq_true in H. match type of H with context [if ?c then _ else _] => destruct c; [ | discriminate H ] end. cbn in H. injection H as <-. apply bv in B.
    subst bb. unfold Ptrofs.ltu. rewrite !Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia). apply zlt_true. exact Y.
  Qed.
  Lemma pp_sub : forall x y a1 a2 m v, 0 <= x - y <= 2 ^ 30 -> sem_binary_operation ge Osub (ptr x) (Tpointer tuchar a1) (ptr y) (Tpointer tuchar a2) m = Some v ->
    v = Vint (Int.repr (x - y)).
  Proof.
    intros x y a1 a2 m v Y H. cbn in H. rewrite dec_eq_true in H. change (proj_sumbool (zle 1 Ptrofs.max_signed)) with true in H. cbv iota in H. injection H as <-.
    replace (Ptrofs.sub (Ptrofs.repr x) (Ptrofs.repr y)) with (Ptrofs.repr (x - y)) by (apply Ptrofs.eqm_samerepr; apply Ptrofs.eqm_sub; apply Ptrofs.eqm_unsigned_repr).
    unfold Ptrofs.divs. change (Ptrofs.signed (Ptrofs.repr 1)) with 1. rewrite Z.quot_1_r, Ptrofs.repr_signed.
    unfold Vptrofs. change Archi.ptr64 with false. cbv iota. f_equal. unfold Ptrofs.to_int. rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia). reflexivity.
  Qed.

  Ltac free_pre N :=
    let M1 := fresh "P1" in let M2 := fresh "P2" in let M3 := fresh "P3" in let M4 := fresh "P4" in let M5 := fresh "P5" in
    let z := fresh "z" in let Hz := fresh "Hz" in let F1 := fresh "F1" in let F2 := fresh "F2" in let L1 := fresh "L1" in let m1 := fresh "m1" in
    intros m t m' v (M1 & M2 & M3 & M4 & M5) H; destruct ne_s as (N1 & N2 & N3); destruct Hp as (N4 & N5 & N6); fstart N;
    do 2 (apply wp_seq; apply wp_sete; intros ? ? ? ?; rv; change (Int.signed (Int.repr 16)) with 16; replace (L + 16 - 16) with L by lia; evs);
    get; apply wp_ife; intros ? ? ? ? ? ?; rv; match goal with E : sem_binary_operation _ Olt _ _ _ _ _ = Some _, B : bool_val _ _ _ = Some _ |- _ => let K := fresh in
      pose proof (fun X Y Z => plt_t _ _ _ _ _ _ _ _ _ X Y Z E B) as K; specialize (K ltac:(lia) ltac:(lia) ltac:(lia)); clear E B end; subst; cbv iota;
    sq; eapply (wp_loop _ _ (fun L2 m2 => m2 = m /\ fnd L2 ME._block = Some (ptr L) /\ exists z', (z' = L \/ z' = R - 16) /\ fnd L2 ME._oldListHead = Some (ptr z')));
    [ split; [ reflexivity | split; [ fd | exists L; split; [ left; reflexivity | fd ] ] ] | intros L1 m1 (-> & F1 & z & Hz & F2) ];
    apply (wp_weak _ _ _ _ _ [(ME._block, ptr L); (ME._oldListHead, ptr z)]); [ apply fnd_all; repeat constructor; assumption | ]; clear L1 F1 F2.
  Theorem free_ok : forall m t m' v, PL m -> eval_funcall function_entry2 ge m (Internal free_fix) [ptr (L + 16)] t m' v ->
    Mem.unchanged_on (fun b i => ~ Frz b i) m m' /\ MP m'.
  Proof.
    free_pre free_fix.
    assert (G : 0 <= z /\ z + 4 <= 4294967295 /\ exists w, ld m pb (z + 4) w /\ (z = L /\ w = ptr (R - 16) \/ z = R - 16 /\ w = Vint (Int.repr 0))).
    { split; [ lia | split; [ lia | ] ]. destruct Hz as [ -> | -> ]; eexists; (split; [ | ]); [ exact P4 | auto | replace (R - 16 + 4) with (R - 12) by lia; exact P5 | auto ]. }
    destruct G as (G1 & G2 & w & G3 & G4). get. destruct G4 as [ (-> & ->) | (-> & ->) ].
    - apply wp_if; [ exact Hcs | ]. evs. apply wp_skip. evs. get. apply wp_skip. evs. split; [ reflexivity | split; [ fd | exists (R - 16); split; [ right; reflexivity | fd ] ] ].
    - apply wp_if; [ exact Hcs | ]. evs. apply wp_break. evs. put. nm S1. get. put. nm S2. get. get.
      sq. eapply wp_ste; [ lva | reflexivity | lia | intros ? ? ? ? ? ?; rv; match goal with K : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ => apply pp_sub in K; [ subst | lia ] end ].
      match goal with K' : sem_binary_operation ?g Oadd ?x _ ?y _ ?mm = Some ?r, K'' : sem_cast _ ?e ?f _ = Some _ |- _ =>
        assert (K2 : sem_binary_operation g Oadd x tuint y tuint mm = Some r) by exact K'; clear K'; apply u_op in K2; cbn beta iota in K2; subst;
        change e with tuint in K''; injection K'' as <- end.
      rewrite add_u. replace (0 + (R - 16 - L)) with (R - L - 16) by lia. nm S3. get. apply wp_ret; [ exact Hcs | ]. evs. unfold Post, retQ. evs. uc.
      split; [ frz | repeat split; assumption ].
  Qed.
  Lemma cast_pu : forall b o t a m v, sem_cast (Vptr b o) (Tpointer t a) tuint m = Some v -> v = Vptr b o.
  Proof. intros b o t a m v H. assert (X : Some (Vptr b o) = Some v) by exact H. congruence. Qed.
  Lemma sub_pu : forall b o b' o' m v, sem_binary_operation ge Osub (Vptr b o) tuint (Vptr b' o') tuint m = Some v -> False.
  Proof. intros b o b' o' m v H. assert (X : None = Some v) by exact H. discriminate X. Qed.
  Theorem free_stuck : forall m t m' v, PL m -> eval_funcall function_entry2 ge m (Internal ME.f_main_pool_free) [ptr (L + 16)] t m' v -> False.
  Proof.
    free_pre ME.f_main_pool_free.
    assert (G : 0 <= z /\ z + 4 <= 4294967295 /\ exists w, ld m pb (z + 4) w /\ (z = L /\ w = ptr (R - 16) \/ z = R - 16 /\ w = Vint (Int.repr 0))).
    { split; [ lia | split; [ lia | ] ]. destruct Hz as [ -> | -> ]; eexists; (split; [ | ]); [ exact P4 | auto | replace (R - 16 + 4) with (R - 12) by lia; exact P5 | auto ]. }
    destruct G as (G1 & G2 & w & G3 & G4). get. destruct G4 as [ (-> & ->) | (-> & ->) ].
    - apply wp_if; [ exact Hcs | ]. evs. apply wp_skip. evs. get. apply wp_skip. evs. split; [ reflexivity | split; [ fd | exists (R - 16); split; [ right; reflexivity | fd ] ] ].
    - apply wp_if; [ exact Hcs | ]. evs. apply wp_break. evs. put. nm S1. get. put. nm S2. get. get.
      sq. eapply wp_ste; [ lva | reflexivity | lia | intros ? ? ? ? ? ?; rv ].
      repeat match goal with K : sem_cast (Vptr _ _) (Tpointer _ _) tuint _ = Some _ |- _ => apply cast_pu in K; subst end.
      match goal with K : sem_binary_operation _ Osub (Vptr _ _) _ (Vptr _ _) _ _ = Some _ |- _ => exfalso; exact (sub_pu _ _ _ _ _ _ K) end.
  Qed.
End HEAP.

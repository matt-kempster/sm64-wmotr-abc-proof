(* ======================================================================= *)
(* CamKnow.v -- CamKnowTab's walk is sound, from a memory where the known    *)
(* cells hold (KF).  RESULTS, in WMotR:                                     *)
(*   init_fun    init_camera leaves Camera.cutscene = 0, and keeps the timer *)
(*               and the stop word                                          *)
(*   course_fun  camera_course_processing keeps every shared cell           *)
(*   door_fun    cutscene_door_mode keeps them, or ends its cutscene (STOP)  *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import String List ZArith Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clight ClightBigstep Linking Clightdefs Errors.
From SM64.Generated Require camera.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 Generic.PermWalk.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit CamFootSound CamFootTable ObjTable CamFootInst.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import CamFlag CamHoleTab CamHole CamEffTab CamEff CamKnowTab.
From SM64.Proofs Require FpuFloor OsDmaFloor MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require AudioInv TabDef Tabs.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

(* ---- 1. pure: integers do not look at memory ---- *)
Lemma cast_m : forall n t1 t2 m m', sem_cast (Vint n) t1 t2 m = sem_cast (Vint n) t1 t2 m'.
Proof. intros. unfold sem_cast. destruct (classify_cast t1 t2); reflexivity. Qed.
Lemma bool_m : forall n t m m', bool_val (Vint n) t m = bool_val (Vint n) t m'.
Proof. intros. unfold bool_val. destruct (classify_bool t); reflexivity. Qed.
Lemma arith_m : forall f g h k i j t1 t2 m m', sem_binarith f g h k (Vint i) t1 (Vint j) t2 m = sem_binarith f g h k (Vint i) t1 (Vint j) t2 m'.
Proof. intros. unfold sem_binarith. rewrite (cast_m i t1 _ m m'), (cast_m j t2 _ m m'). reflexivity. Qed.
Lemma cmp_m : forall c i j t1 t2 m m', sem_cmp c (Vint i) t1 (Vint j) t2 m = sem_cmp c (Vint i) t1 (Vint j) t2 m'.
Proof. intros. unfold sem_cmp. destruct (classify_cmp t1 t2); try reflexivity; try apply arith_m. Qed.
Lemma binop_m : forall ce op i j t1 t2 m, is_cmp op || (ity t1 && ity t2) = true ->
  sem_binary_operation (PTree.empty _) op (Vint i) t1 (Vint j) t2 Mem.empty = sem_binary_operation ce op (Vint i) t1 (Vint j) t2 m.
Proof.
  intros ce op i j t1 t2 m H. destruct op; try (cbn [sem_binary_operation]; apply cmp_m);
    cbn [is_cmp orb] in H; apply andb_prop in H as (A & B); destruct t1; try discriminate A; destruct t2; try discriminate B; cbn [sem_binary_operation];
    unfold sem_add, sem_sub, sem_mul, sem_div, sem_mod, sem_and, sem_or, sem_xor, sem_shl, sem_shr;
    try (destruct i0; destruct s; destruct i1; destruct s0; cbn [classify_add classify_sub typeconv remove_attributes change_attributes]; apply arith_m); try apply arith_m; reflexivity.
Qed.
Lemma vint_i : forall o n, vint o = Some n -> o = Some (Vint n).
Proof. intros [[]|] n H; try discriminate H. injection H as ->. reflexivity. Qed.

Fixpoint noret (s : statement) : bool :=
  match s with
  | Sreturn _ => false
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => noret a && noret b
  | Sswitch _ l => noret_ls l
  | Slabel _ a => noret a
  | _ => true end%bool
with noret_ls (l : labeled_statements) : bool := match l with LSnil => true | LScons _ s r => noret s && noret_ls r end%bool.
Lemma ls_seq : forall (f : statement -> bool) (g : labeled_statements -> bool), (forall a b, f (Ssequence a b) = f a && f b)%bool -> f Sskip = true ->
  (forall o s r, g (LScons o s r) = f s && g r)%bool -> forall n l, g l = true -> f (seq_of_labeled_statement (select_switch n l)) = true.
Proof.
  intros f g Fs Fk Gc n l H. assert (G : g (select_switch n l) = true) by (apply (suf_select (fun x => g x = true)); [ intros o s r Q; rewrite Gc in Q; apply andb_prop in Q; tauto | exact H ]).
  revert G. induction (select_switch n l) as [| o s r IH]; intros G; [ exact Fk | ]. cbn [seq_of_labeled_statement]. rewrite Gc in G. apply andb_prop in G as (A & B). rewrite Fs, A, (IH B). reflexivity.
Qed.
Lemma noret_ok : forall ge e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> noret s = true -> forall v, out <> Out_return v.
Proof.
  intros ge e le m s t le' m' out X. induction X; intros N v0; cbn [noret] in N; try discriminate N;
    try (apply andb_prop in N as (N1 & N2)); try discriminate; eauto.
  - destruct b; eauto.
  - specialize (IHX N1 v0). match goal with H : out_break_or_return _ _ |- _ => inv H end; [ discriminate | exact IHX ].
  - specialize (IHX2 N2 v0). match goal with H : out_break_or_return _ _ |- _ => inv H end; [ discriminate | exact IHX2 ].
  - apply IHX3. cbn [noret]. rewrite N1, N2. reflexivity.
  - specialize (IHX (ls_seq noret noret_ls (fun _ _ => eq_refl) eq_refl (fun _ _ _ => eq_refl) _ _ N) v0). destruct out; cbn [outcome_switch]; congruence.
Qed.
(* a temporary the statement does not assign *)
Definition nin (x : ident) (l : list ident) : bool := negb (mem_idf x l).
Lemma nin_app : forall x a b, nin x (a ++ b) = (nin x a && nin x b)%bool.
Proof. intros. unfold nin, mem_idf. rewrite existsb_app, negb_orb. reflexivity. Qed.
Lemma asgd_ok : forall ge x e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> nin x (asgd s) = true -> le' ! x = le ! x.
Proof.
  intros ge x e le m s t le' m' out X.
  assert (O : forall i v (l : temp_env), nin x [i] = true -> (PTree.set i v l) ! x = l ! x).
  { intros i v l N. unfold nin, mem_idf in N. cbn [existsb] in N. rewrite orb_false_r in N. apply negb_true_iff, Pos.eqb_neq in N. apply PTree.gso. exact N. }
  induction X; intros N; cbn [asgd] in N; try rewrite nin_app in N; try (apply andb_prop in N as (N1 & N2)); try reflexivity; auto.
  - destruct optid; [ exact (O _ _ _ N) | reflexivity ].
  - destruct optid; [ exact (O _ _ _ N) | reflexivity ].
  - rewrite IHX2, IHX1 by assumption. reflexivity.
  - destruct b; auto.
  - rewrite IHX2, IHX1 by assumption. reflexivity.
  - rewrite IHX3, IHX2, IHX1 by (try assumption; cbn [asgd]; rewrite nin_app, N1, N2; reflexivity). reflexivity.
  - apply IHX. exact (ls_seq (fun s => nin x (asgd s)) (fun l => nin x (asgd_ls l)) (fun a b => nin_app x (asgd a) (asgd b)) eq_refl (fun o s r => nin_app x (asgd s) (asgd_ls r)) _ _ N).
Qed.
Lemma kkill_get : forall k s x n, (kkill k s) ! x = Some n -> k ! x = Some n /\ nin x (asgd s) = true.
Proof.
  intros k s x n. unfold kkill. induction (asgd s) as [| y l IH]; cbn [fold_right]; intros H; [ auto | ].
  rewrite PTree.grspec in H. destruct (PTree.elt_eq x y) as [| N]; [ discriminate H | ]. destruct (IH H) as (A & B). split; [ exact A | ].
  unfold nin, mem_idf in *. cbn [existsb]. rewrite (proj2 (Pos.eqb_neq x y) N). exact B.
Qed.
Lemma facts_off : forallb (fun f => let '(x, _, _, _) := f in negb (mem_idf x ch_FP) && negb (mem_idf x XP2) && negb (mem_idf x (map fst ch_pins))) kfacts = true.
Proof. vm_compute. reflexivity. Qed.
Definition Kok (k : PTree.t int) (le : temp_env) : Prop := forall x n, k ! x = Some n -> le ! x = Some (Vint n).

Section KNOW.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation ge := (lp_ge lp).
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Hypothesis Hlsai : AudioInv.ls_frame_ai lp.
  Hypothesis Hfloor : OsDmaFloor.os_dma_floor.
  Variables (cb : block) (co : Z).
  Hypothesis HSZ : 0 <= co /\ co + cf_SZ <= Ptrofs.max_unsigned.
  Hypothesis Hgcb : forall g b, Genv.find_symbol ge g = Some b -> b <> cb.
  Variable nl : block.
  Hypothesis HG : forall g b, Genv.find_symbol ge g = Some b -> Plt b nl.
  Hypothesis Hcbnl : Plt cb nl.
  Notation AI := (AudioInv.AudioInv ge).
  Notation vokm := (vokm ge ch_FP cb co cf_SZ nl).
  Notation St := (St ge ch_FP ch_pins cb co cf_SZ nl AI).
  Notation FR := (FR ge ch_FP ch_pins cb co cf_SZ nl).
  Notation KTP := (KTP ge ch_FP cb co cf_SZ nl).
  Notation KEIL := (KEIL nl).
  Notation CEok := (CEok ge).
  Notation out_ok := (out_ok ge ch_FP cb co cf_SZ nl).
  Notation FK := (FK ge).
  Notation EF := (EF lp cb co).
  Notation did := (did lp cb co).
  (* the known cells *)
  Definition KF (m : mem) : Prop := forall x ch z v b, In (x, ch, z, v) kfacts -> Genv.find_symbol ge x = Some b -> Mem.load ch m b z = Some (Vint v).
  Lemma KF_fr : forall m m', FR XP2 m m' -> St m -> KF m -> KF m'.
  Proof.
    intros m m' (_ & U) (_ & Hnl) K x ch z v b I S. rewrite <- (K x ch z v b I S).
    pose proof (proj1 (forallb_forall _ _) facts_off _ I) as E. cbv beta iota in E.
    apply andb_prop in E as (E & E3). apply andb_prop in E as (E1 & E2). apply negb_true_iff in E1, E2, E3.
    apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ exact (Plt_Ple_trans _ _ _ (HG _ _ S) Hnl) | ]. intros i _. split; [ | split ].
    - intros [(g & Hg & Hsg) | [Hl | (Eb & _)]].
      + rewrite (Genv.genv_vars_inj ge _ _ Hsg S) in Hg. congruence.
      + exact (Plt_strict _ (Plt_Ple_trans _ _ _ (HG _ _ S) Hl)).
      + exact (Hgcb _ _ S Eb).
    - intros (y & c & Hp & Hsx & _). rewrite (Genv.genv_vars_inj ge _ _ Hsx S) in Hp. rewrite (In_mem_idf _ _ (pin_of_in _ _ _ Hp)) in E3. discriminate E3.
    - intros (g & Hg & Hsg). rewrite (Genv.genv_vars_inj ge _ _ Hsg S) in Hg. congruence.
  Qed.
  Lemma KF_old : forall m m1, (forall b ch z, Plt b nl -> Mem.load ch m1 b z = Mem.load ch m b z) -> KF m -> KF m1.
  Proof. intros m m1 L K x ch z v b I S. rewrite (L _ _ _ (HG _ _ S)). exact (K x ch z v b I S). Qed.
  Lemma kfind_in : forall x ch z n, kfind x ch z = Some n -> In (x, ch, z, n) kfacts.
  Proof.
    intros x ch z n H. unfold kfind in H. match type of H with match ?q with _ => _ end = _ => destruct q as [[[[y c] o] v]|] eqn:F; [ | discriminate H ] end. injection H as <-.
    destruct (find_some _ _ F) as (I & E). apply andb_prop in E as (E & Ez). apply andb_prop in E as (Ex & Ec).
    apply Pos.eqb_eq in Ex. apply Z.eqb_eq in Ez. destruct (chunk_eq ch c) as [-> | ]; [ | discriminate Ec ]. subst. exact I.
  Qed.

  Lemma kev_ok : forall lv k e le m a n v, KEIL m lv e -> KF m -> Kok k le -> kev lv k a = Some n -> eval_expr ge e le m a v -> v = Vint n.
  Proof.
    intros lv k e le m a n v K Kf Kk. revert a n v. fix IH 1. intros a n w H X. destruct a; try discriminate H.
    - cbn [kev] in H. injection H as <-. inv X; [ reflexivity | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
    - (* a global *) cbn [kev] in H. destruct (mem_idf i lv) eqn:Nl; [ discriminate H | ]. destruct (access_mode t) as [ch | | | ] eqn:Am; try discriminate H.
      inv X. match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end; [ match goal with E : e ! i = Some _ |- _ => destruct (proj1 K _ _ _ E) as (Q & _); congruence end | ].
      match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; cbn [typeof] in *; try congruence end.
      match goal with E : access_mode t = By_value ?c, E' : access_mode t = By_value ch |- _ => rewrite E' in E; injection E as <- end.
      match goal with L : Mem.loadv _ _ _ = _, S : Genv.find_symbol _ _ = Some _ |- _ => cbn [Mem.loadv] in L; change (Ptrofs.unsigned Ptrofs.zero) with 0 in L; rewrite (Kf _ _ _ _ _ (kfind_in _ _ _ _ H) S) in L; congruence end.
    - cbn [kev] in H. exact (tv_inv _ _ _ _ _ _ _ _ X (Kk _ _ H)).
    - (* a table cell *) destruct a as [ | | | | | | | | | op a1 a2 t1 | | | | ]; try discriminate H. destruct op; try discriminate H.
      destruct a1 as [ | | | | x tx | | | | | | | | | ]; try discriminate H. destruct tx as [ | | | | | [ | | | | t0 a0 | | | | ] sz at1 | | | ]; try discriminate H.
      destruct t1 as [ | | | | t1 a1 | | | | ]; try discriminate H. destruct t as [ | | | | t a | | | | ]; try discriminate H. cbn [kev] in H.
      destruct (mem_idf x lv) eqn:Nl; [ discriminate H | ]. destruct (typeof a2) as [ | sz2 si2 at2 | | | | | | | ] eqn:T2; try discriminate H. cbn [ity negb orb] in H.
      destruct (kev lv k a2) as [i|] eqn:Ki; [ | discriminate H ].
      assert (IH2 : forall w, eval_expr ge e le m a2 w -> w = Vint i) by (intros w' X'; exact (IH a2 i w' Ki X')).
      inv X. match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end.
      match goal with L : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv L; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ] end.
      match goal with L : eval_expr _ _ _ _ a2 _ |- _ => apply IH2 in L; subst end.
      match goal with L : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv L end.
      match goal with L : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv L end; [ match goal with E : e ! x = Some _ |- _ => destruct (proj1 K _ _ _ E) as (Q & _); congruence end | ].
      cbn [typeof] in *. match goal with D : deref_loc (Tarray _ _ _) _ _ _ _ _ |- _ => inv D; try am_no end.
      match goal with B : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => rewrite T2 in B; cbn [typeof sem_binary_operation] in B; unfold sem_add in B;
        assert (Cl : classify_add (Tarray (Tpointer t0 a0) sz at1) (Tint sz2 si2 at2) = add_case_pi (Tpointer t0 a0) (pro sz2 si2)) by (destruct sz2, si2; reflexivity);
        rewrite Cl in B; unfold sem_add_ptr_int in B; cbn [complete_type sizeof] in B; injection B as <- <- end.
      match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; try am_no end.
      match goal with E : access_mode _ = By_value _ |- _ => injection E as <- end.
      match goal with L : Mem.loadv _ _ _ = _, S : Genv.find_symbol _ _ = Some _ |- _ => pose proof (eq_trans (eq_sym L) (Kf _ _ _ _ _ (kfind_in _ _ _ _ H) S)) as Q; injection Q as ->; reflexivity end.
    - (* an operation *) cbn [kev] in H. destruct (is_cmp b || (ity (typeof a1) && ity (typeof a2))) eqn:Ty; [ | discriminate H ].
      destruct (kev lv k a1) as [i|] eqn:K1; [ | discriminate H ]. destruct (kev lv k a2) as [j|] eqn:K2; [ | discriminate H ]. apply vint_i in H.
      inv X; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
      match goal with A : eval_expr _ _ _ _ a1 _, B : eval_expr _ _ _ _ a2 _ |- _ => pose proof (IH _ _ _ K1 A); pose proof (IH _ _ _ K2 B); subst end.
      rewrite (binop_m (genv_cenv ge) _ _ _ _ _ m Ty) in H. match goal with S : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => change (prog_comp_env lp) with (genv_cenv ge) in S; congruence end.
    - cbn [kev] in H. destruct (kev lv k a) as [i|] eqn:K1; [ | discriminate H ]. apply vint_i in H. inv X; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
      match goal with A : eval_expr _ _ _ _ a _ |- _ => pose proof (IH _ _ _ K1 A); subst end. rewrite (cast_m _ _ _ _ m) in H. congruence.
  Qed.
  Lemma ktest_ok : forall lv k e le m a b v b', KEIL m lv e -> KF m -> Kok k le -> ktest lv k a = Some b -> eval_expr ge e le m a v -> bool_val v (typeof a) m = Some b' -> b' = b.
  Proof.
    intros lv k e le m a b v b' K Kf Kk H X B. unfold ktest in H. destruct (kev lv k a) as [n|] eqn:E; [ | discriminate H ].
    rewrite (kev_ok _ _ _ _ _ _ _ _ K Kf Kk E X), (bool_m _ _ _ Mem.empty) in B. congruence.
  Qed.

  (* what a function does from a memory with the known cells *)
  Definition kfsd (fd : Clight.fundef) (s : fsig) (l : list eff) : Prop := forall m vargs t m' vres, KF m -> eval_funcall function_entry2 ge m fd vargs t m' vres ->
    Forall2 (vokm m) (fst s) vargs -> St m -> FR XP2 m m' /\ St m' /\ vokm m' (snd s) vres /\ FK m m' /\ exists x, In x l /\ EF x m m'.
  Definition KT (t3 : etab) : Prop := forall g s l, et_find g t3 = Some (s, l) -> forall b fd, Genv.find_symbol ge g = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> kfsd fd s l.
  Section W.
  Variables (ce : composite_env) (lv : list ident) (tc : ident -> fcls) (rc : fcls) (t2 t3 : etab).
  Hypothesis Hce : CEok ce.
  Hypothesis Ht2 : TG lp cb co nl t2.
  Hypothesis Ht3 : KT t3.
  Notation Snd0 := (Sound lp cb co nl ce lv tc rc).
  Definition KS (k : PTree.t int) (s : statement) (r : res) (k' : PTree.t int) : Prop :=
    forall e le m t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> KF m -> Kok k le -> KEIL m lv e -> KTP m tc le -> St m ->
      FR XP2 m m' /\ St m' /\ KTP m' tc le' /\ out_ok m' rc out /\ FK m m' /\ did r out m m' /\ (out = Out_normal -> Kok k' le').
  Lemma ks_kill : forall s r k, (forall e le m t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> KF m -> Kok k le -> KEIL m lv e -> KTP m tc le -> St m ->
      FR XP2 m m' /\ St m' /\ KTP m' tc le' /\ out_ok m' rc out /\ FK m m' /\ did r out m m') -> KS k s r (kkill k s).
  Proof.
    intros s r k H e le m t le' m' out X Kf Kk K P S. destruct (H _ _ _ _ _ _ _ X Kf Kk K P S) as (F & S' & P' & O & Fk & D).
    refine (conj F (conj S' (conj P' (conj O (conj Fk (conj D _)))))). intros _ x n G. destruct (kkill_get _ _ _ _ G) as (A & B).
    rewrite (asgd_ok _ _ _ _ _ _ _ _ _ _ X B). exact (Kk _ _ A).
  Qed.
  Lemma ks_es : forall s r k, es ce lv tc rc t2 s = Some r -> KS k s r (kkill k s).
  Proof. intros s r k E. apply ks_kill. intros e le m t le' m' out X _ _. exact (proj1 (es_sound lp H12 Hsq Hlsai Hfloor cb co HSZ Hgcb nl HG Hcbnl ce lv tc rc t2 Hce Ht2) _ _ E _ _ _ _ _ _ _ X). Qed.
  Lemma ks_opt : forall s k r k', option_map (fun r => (r, kkill k s)) (es ce lv tc rc t2 s) = Some (r, k') -> KS k s r k'.
  Proof. intros s k r k' H. destruct (es ce lv tc rc t2 s) as [x|] eqn:E; [ | discriminate H ]. injection H as <- <-. exact (ks_es _ _ _ E). Qed.
  Lemma k_call_ok : forall k a al l, k_call ce lv tc t3 a al = Some l -> KS k (Scall None a al) (r_one l) (kkill k (Scall None a al)).
  Proof.
    intros k a al l H. apply ks_kill. intros e le m t le' m' out X Kf Kk K P S. unfold k_call in H.
    destruct a as [ | | | | g [ | | | | | | targs' tres' cc' | | ] | | | | | | | | | ]; try discriminate H. destruct (mem_idf g lv) eqn:Ng; [ discriminate H | ].
    destruct (et_find g t3) as [[[pcs rc'] l']|] eqn:Eg; [ | discriminate H ]. destruct (fargs_ok ce ch_FP ch_pins lv tc al pcs) eqn:Ea; [ | discriminate H ]. injection H as <-.
    inv X. match goal with C : classify_fun _ = _ |- _ => cbn in C; injection C as <- <- <- end.
    match goal with C : eval_expr _ _ _ _ (Evar g _) _ |- _ => destruct (MathGeomGated.evar_fun_val _ _ _ _ _ _ _ _ _ C (nv_none _ _ m e g K Ng)) as (bf & Sy & ->) end.
    match goal with C : Genv.find_funct _ _ = Some _, D : eval_exprlist _ _ _ _ _ _ _, X0 : eval_funcall _ _ _ _ _ _ _ _ |- _ =>
      pose proof (fargs_sound ge e le m ce ch_FP ch_pins lv tc cb co cf_SZ nl Hce HSZ P (proj1 K) (proj2 K) (proj1 (proj1 S)) _ _ _ D _ Ea) as A;
      destruct (Ht3 g _ _ Eg bf _ Sy C _ _ _ _ _ Kf X0 A S) as (F & S' & _ & Fk & E0) end.
    exact (conj F (conj S' (conj (CamFootSound.KTP_mono ge ch_FP cb co cf_SZ nl _ _ _ _ (FR_n lp cb co nl _ _ _ F) P) (conj I (conj Fk E0))))).
  Qed.
  Theorem kw_sound : forall s k r k', kw ce lv tc rc t2 t3 k s = Some (r, k') -> KS k s r k'.
  Proof.
    induction s; intros k r k' H; cbn [kw] in H; try exact (ks_opt _ _ _ _ H).
    - (* set *) destruct (good ce lv tc rc (Sset i e)) eqn:G; [ | discriminate H ]. injection H as <- <-. intros e0 le m t le' m' out X Kf Kk K P S.
      destruct (good_snd lp H12 Hsq Hlsai Hfloor cb co HSZ Hgcb nl HG Hcbnl ce lv tc rc Hce _ G _ _ _ _ _ _ _ X K P S) as (F & S' & P' & O & Fk & E).
      refine (conj F (conj S' (conj P' (conj O (conj Fk (conj _ _)))))).
      + inv X. exists e_id. split; [ left; reflexivity | exact E ].
      + intros _ x n Q. inv X. match goal with A : eval_expr _ _ _ _ e _ |- _ => rename A into Xe end. destruct (kev lv k e) as [n0|] eqn:Ke.
        * rewrite PTree.gsspec in *. destruct (peq x i); [ injection Q as <-; f_equal; exact (kev_ok _ _ _ _ _ _ _ _ K Kf Kk Ke Xe) | exact (Kk _ _ Q) ].
        * rewrite PTree.grspec in Q. destruct (PTree.elt_eq x i) as [| N]; [ discriminate Q | ]. rewrite PTree.gso by exact N. exact (Kk _ _ Q).
    - (* call *) destruct o; [ exact (ks_opt _ _ _ _ H) | ]. destruct (k_call ce lv tc t3 e l) as [l1|] eqn:Ec; [ injection H as <- <-; exact (k_call_ok _ _ _ _ Ec) | exact (ks_opt _ _ _ _ H) ].
    - (* seq *) destruct (fl_pair lv s1 s2); [ exact (ks_opt (Ssequence s1 s2) _ _ _ H) | ].
      destruct (kw ce lv tc rc t2 t3 k s1) as [[x k1]|] eqn:E1; [ | discriminate H ]. destruct (kw ce lv tc rc t2 t3 k1 s2) as [[y k2]|] eqn:E2; [ | discriminate H ]. injection H as <- <-.
      pose proof (IHs1 _ _ _ E1) as Ha. pose proof (IHs2 _ _ _ E2) as Hb. intros e le m t le' m' out X Kf Kk K P S. inv X.
      + match goal with A : exec_stmt _ _ _ _ _ s1 _ _ _ _, B : exec_stmt _ _ _ _ _ s2 _ _ _ _ |- _ => rename A into Xa; rename B into Xb end.
        destruct (Ha _ _ _ _ _ _ _ Xa Kf Kk K P S) as (F1 & S1 & P1 & _ & K1 & D1 & Q1).
        destruct (Hb _ _ _ _ _ _ _ Xb (KF_fr _ _ F1 S Kf) (Q1 eq_refl) (CamFootSound.KEIL_mono nl _ _ _ _ (FR_n lp cb co nl _ _ _ F1) K) P1 S1) as (F2 & S2 & P2 & O2 & K2 & D2 & Q2).
        refine (conj (FR_tr lp cb co nl _ _ _ _ F1 F2) (conj S2 (conj P2 (conj O2 (conj (FK_tr lp _ _ _ K1 K2) (conj _ Q2)))))).
        unfold CamEff.did in *. cbn [pick] in D1. destruct D1 as (u & Iu & Eu).
        destruct out; cbn [pick r_seq r_n r_b r_r] in *; auto; destruct D2 as (v & Iv & Ev); exists (e_seq u v); (split; [ | exact (EF_seq lp cb co _ _ _ _ _ Eu Ev) ]);
          [ apply un_r | | apply un_r ]; exact (cp_in _ _ _ _ Iu Iv).
      + match goal with A : exec_stmt _ _ _ _ _ s1 _ _ _ _ |- _ => destruct (Ha _ _ _ _ _ _ _ A Kf Kk K P S) as (F1 & S1 & P1 & O1 & K1 & D1 & _) end.
        refine (conj F1 (conj S1 (conj P1 (conj O1 (conj K1 (conj _ _)))))); [ | intros Q; congruence ]. unfold CamEff.did in *.
        destruct out; cbn [pick r_seq r_n r_b r_r] in *; auto; try congruence; destruct D1 as (u & Iu & Eu); exists u; (split; [ apply un_l; exact Iu | exact Eu ]).
    - (* if *) destruct (ktest lv k e) as [b|] eqn:Kt.
      + intros e0 le m t le' m' out X Kf Kk K P S. inv X.
        match goal with A : eval_expr _ _ _ _ e _, B : bool_val _ _ _ = Some _ |- _ => pose proof (ktest_ok _ _ _ _ _ _ _ _ _ K Kf Kk Kt A B); subst end.
        destruct b; [ eapply (IHs1 _ _ _ H) | eapply (IHs2 _ _ _ H) ]; eassumption.
      + destruct (kw ce lv tc rc t2 t3 k s1) as [[x k1]|] eqn:E1; [ | discriminate H ]. destruct (kw ce lv tc rc t2 t3 k s2) as [[y k2]|] eqn:E2; [ | discriminate H ]. injection H as <- <-.
        apply ks_kill. intros e0 le m t le' m' out X Kf Kk K P S. inv X. match goal with A : exec_stmt _ _ _ _ _ (if ?q then _ else _) _ _ _ _ |- _ => rename A into Xc; destruct q end;
          [ destruct (IHs1 _ _ _ E1 _ _ _ _ _ _ _ Xc Kf Kk K P S) as (F & S' & P' & O & Fk & D & _) | destruct (IHs2 _ _ _ E2 _ _ _ _ _ _ _ Xc Kf Kk K P S) as (F & S' & P' & O & Fk & D & _) ];
          refine (conj F (conj S' (conj P' (conj O (conj Fk _))))); unfold CamEff.did in *; destruct out; cbn [pick r_un r_n r_b r_r] in *; auto; destruct D as (u & Iu & Eu); exists u;
          (split; [ first [ apply un_l; exact Iu | apply un_r; exact Iu ] | exact Eu ]).
    - (* switch *) destruct (kev lv k e) as [n|] eqn:Ke; [ | exact (ks_opt (Sswitch e l) _ _ _ H) ]. destruct (typeof e) as [ | sz sg a | | | | | | | ] eqn:Te; try exact (ks_opt (Sswitch e l) _ _ _ H).
      destruct (es ce lv tc rc t2 (seq_of_labeled_statement (select_switch (Int.unsigned n) l))) as [x|] eqn:Ex; [ | discriminate H ]. injection H as <- <-.
      apply ks_kill. intros e0 le m t le' m' out X Kf Kk K P S. inv X.
      match goal with A : eval_expr _ _ _ _ e _, B : sem_switch_arg _ _ = Some _ |- _ => rewrite (kev_ok _ _ _ _ _ _ _ _ K Kf Kk Ke A), Te in B; cbn in B; injection B as <- end.
      match goal with A : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ ?o |- _ => rename A into Xc; rename o into o1 end.
      destruct (proj1 (es_sound lp H12 Hsq Hlsai Hfloor cb co HSZ Hgcb nl HG Hcbnl ce lv tc rc t2 Hce Ht2) _ _ Ex _ _ _ _ _ _ _ Xc K P S) as (F & S' & P' & O & Fk & D).
      refine (conj F (conj S' (conj P' (conj _ (conj Fk _))))); [ destruct o1; cbn; auto | ].
      unfold CamEff.did in *. destruct o1; cbn [outcome_switch pick r_n r_r] in *; auto; destruct D as (u & Iu & Eu); exists u; (split; [ | exact Eu ]);
        first [ exact Iu | apply un_l; exact Iu | apply un_r; exact Iu ].
  Qed.
  End W.
  (* a body without a return falls through *)
  Definition outs (f : Clight.function) (r : res) : list eff := if noret (fn_body f) then r_n r else un (r_n r) (r_r r).
  Theorem kw_fun : forall ce t2 t3 f pcs rc r k' tc, CEok ce -> TG lp cb co nl t2 -> KT t3 -> tc = ftc_of ce ch_FP ch_pins (ch_tab ++ et_sig t2)%list ch_it pcs f ->
    fpar_ok tc (map fst (fn_params f)) pcs = true -> kw ce (map fst (fn_vars f)) tc rc t2 t3 (PTree.empty _) (fn_body f) = Some (r, k') ->
    forall m vargs t m' vres, KF m -> eval_funcall function_entry2 ge m (Internal f) vargs t m' vres -> Forall2 (vokm m) pcs vargs -> St m ->
      FR XP2 m m' /\ St m' /\ vokm m' rc vres /\ FK m m' /\ exists x, In x (outs f r) /\ EF x m m'.
  Proof.
    intros ce t2 t3 f pcs rc r k' tc Hce Ht Ht3 _ Hp Kw m vargs t m' vres Kf X A S.
    refine (body_gen lp cb co Hgcb nl HG Hcbnl f pcs rc _ tc (outs f r) KF eq_refl Hp _ m vargs t m' vres X A S (fun m1 L => KF_old m m1 L Kf)).
    intros e le m0 t0 le' m1 out Xb Kf0 K P S1. unfold outs.
    destruct (kw_sound ce _ tc rc t2 t3 Hce Ht Ht3 _ _ _ _ Kw _ _ _ _ _ _ _ Xb Kf0 ltac:(intros x n Q; rewrite PTree.gempty in Q; discriminate Q) K P S1) as (F & S' & _ & O & Fk & D & _).
    refine (conj F (conj S' (conj O (conj Fk _)))). unfold CamEff.did in D. destruct out; cbn [pick] in D; auto; destruct D as (u & Iu & Eu); exists u; (split; [ | exact Eu ]).
    - destruct (noret (fn_body f)); [ exact Iu | apply un_l; exact Iu ].
    - destruct (noret (fn_body f)) eqn:Nr; [ exfalso; exact (noret_ok _ _ _ _ _ _ _ _ _ Xb Nr _ eq_refl) | apply un_r; exact Iu ].
  Qed.

  Lemma cam_ce : CEok (prog_comp_env camera.prog).
  Proof. exact (fun id c Hc => linkorder_comp_env_extends lp _ id c (cfLO lp H12 34%nat _ eq_refl) Hc). Qed.
  Lemma cam_int : forall g f b fd, (prog_defmap camera.prog) ! g = Some (Gfun (Internal f)) -> Genv.find_symbol ge g = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> fd = Internal f.
  Proof. intros g f b fd D. exact (find_int lp H12 _ 34%nat g f b fd eq_refl D). Qed.
  (* a camera function, called on the Camera in WMotR *)
  Notation S1 := ([fC cf_SZ], fN).
  Definition cfun (g : ident) (l : list eff) : Prop := forall b fd, Genv.find_symbol ge g = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> kfsd fd S1 l.
  Definition kc_ok (t3 : etab) (f : Clight.function) (l : list eff) : bool :=
    let tc := ftc_of (prog_comp_env camera.prog) ch_FP ch_pins (ch_tab ++ et_sig ef_tab)%list ch_it [fC cf_SZ] f in
    fpar_ok tc (map fst (fn_params f)) [fC cf_SZ] &&
    match kw (prog_comp_env camera.prog) (map fst (fn_vars f)) tc fN ef_tab t3 (PTree.empty _) (fn_body f) with Some (r, _) => eff_same (outs f r) l | None => false end.
  Lemma kc_fun : forall t3 g f l, KT t3 -> (prog_defmap camera.prog) ! g = Some (Gfun (Internal f)) -> kc_ok t3 f l = true -> cfun g l.
  Proof.
    intros t3 g f l Ht3 D H b fd S F m vargs t m' vres Kf X A S0. rewrite (cam_int g f b fd D S F) in X. unfold kc_ok in H. apply andb_prop in H as (H1 & H3).
    destruct (kw _ _ _ _ _ _ _ _) as [[r k']|] eqn:Kw; [ | discriminate H3 ]. unfold eff_same in H3. destruct (list_eq_dec eff_eq (outs f r) l) as [<- | ]; [ | discriminate H3 ].
    exact (kw_fun _ ef_tab t3 f [fC cf_SZ] fN r k' _ cam_ce (ef_sound lp H12 Hsq Hlsai Hfloor cb co HSZ Hgcb nl HG Hcbnl) Ht3 eq_refl H1 Kw m vargs t m' vres Kf X A S0).
  Qed.
  Lemma KT_nil : KT [].
  Proof. intros g s l H. discriminate H. Qed.
  Lemma KT_cons : forall g l t, cfun g l -> KT t -> KT ((g, (S1, l)) :: t).
  Proof.
    intros g l t C T h s l0 H. unfold et_find in H. cbn [find fst] in H. destruct (Pos.eqb_spec g h) as [<- | N]; [ injection H as <- <-; exact C | exact (T h s l0 H) ].
  Qed.
  Theorem init_fun : cfun camera._init_camera [E true None None].
  Proof. apply (kc_fun [] _ camera.f_init_camera); [ exact KT_nil | vm_compute; reflexivity .. ]. Qed.
  Theorem course_fun : cfun camera._camera_course_processing [e_id].
  Proof. apply (kc_fun [] _ camera.f_camera_course_processing); [ exact KT_nil | vm_compute; reflexivity .. ]. Qed.
  Theorem door_fun : cfun camera._cutscene_door_mode [E true (Some (-32768)) None; e_id].
  Proof.
    apply (kc_fun [(camera._camera_course_processing, (S1, [e_id]))] _ camera.f_cutscene_door_mode); [ exact (KT_cons _ _ _ course_fun KT_nil) | vm_compute; reflexivity .. ].
  Qed.
End KNOW.
(* the known cells, from the frame world's level pin and TABS *)
Lemma KF_tabs : forall lp m, TabDef.TABS (lp_ge lp) m ->
  (forall b, Genv.find_symbol (lp_ge lp) camera._gCurrLevelNum = Some b -> Mem.load Mint16signed m b 0 = Some (Vint (Int.repr 31))) -> KF lp m.
Proof.
  intros lp m T L x ch z v b [E | [E | []]] S; injection E as <- <- <- <-; [ exact (L b S) | ].
  assert (Q : Tabs.cell_val (lp_ge lp) m b 124 (Init_int32 Int.zero)); [ | destruct Q as (w & Lw & Ew); rewrite Lw; cbn in Ew; subst w; reflexivity ].
  refine (Tabs.tabs_cell _ m _ b 124 (Init_int32 Int.zero) T _ S _); [ apply (nth_error_In TabDef.tab_ids 11) | apply (nth_error_In _ 31) ]; vm_compute; reflexivity.
Qed.

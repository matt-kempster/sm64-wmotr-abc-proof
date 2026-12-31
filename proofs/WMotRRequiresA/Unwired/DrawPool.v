(* ======================================================================= *)
(* DrawPool.v (unwired: waits for the drawing calls in the frame,            *)
(* docs/drawing-plan.md) -- mem_pool_alloc and mem_pool_free on a pool that   *)
(* lies at offset pa of a block it shares with other data (the main pool).    *)
(*   fl m z l    the next-cell at z starts the chain of free chunks l         *)
(*   seg m z l y the same, up to the next-cell at y, which is not read         *)
(*   PST m free live   free chunks and handed-out chunks are pairwise disjoint *)
(*               ranges inside the pool, with their real sizes in the headers *)
(* A chunk (a, s) includes its 8-byte header at a (next, size).               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool Permutation.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require memory.
From SM64.Proofs.WMotRRequiresA Require Import WpKit.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Module ME := memory.

Section LVS.
  Variables (ge : genv) (e : env).
  Hypothesis Hcs : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Definition LVs (le : temp_env) (m : mem) (a : expr) (b : block) (z : Z) : Prop :=
    forall b' o' bf, eval_lvalue ge e le m a b' o' bf -> b' = b /\ o' = Ptrofs.repr z /\ bf = Full.
  Lemma ev_tmp : forall le m x ty v, eval_expr ge e le m (Etempvar x ty) v -> le ! x = Some v.
  Proof. intros le m x ty v H. inv H; [ assumption | ]. match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end. Qed.
  Lemma lvs_dt : forall L le m p pt ty b z, agree L le -> fnd L p = Some (Vptr b (Ptrofs.repr z)) -> LVs le m (Ederef (Etempvar p pt) ty) b z.
  Proof.
    intros L le m p pt ty b z A F b' o' bf H. inv H. match goal with K : eval_expr _ _ _ _ _ _ |- _ => apply ev_tmp in K; rewrite (A _ _ F) in K; injection K as <- <- end.
    repeat split; reflexivity.
  Qed.
  Lemma lvs_var : forall le m x ty b, e ! x = None -> Genv.find_symbol ge x = Some b -> LVs le m (Evar x ty) b 0.
  Proof. intros le m x ty b N S b' o' bf H. inv H; [ congruence | ]. split; [ congruence | split; reflexivity ]. Qed.
  Lemma lvs_loc : forall le m x ty ty' b, e ! x = Some (b, ty') -> LVs le m (Evar x ty) b 0.
  Proof. intros le m x ty ty' b N b' o' bf H. inv H; [ | congruence ]. split; [ congruence | split; reflexivity ]. Qed.
  Definition lvsh (a : expr) : bool := match a with Evar _ _ | Ederef _ _ | Efield _ _ _ => true | _ => false end.
  Lemma lvs_ev : forall le m a b z v, LVs le m a b z -> (access_mode (typeof a) = By_reference \/ access_mode (typeof a) = By_copy) -> lvsh a = true ->
    eval_expr ge e le m a v -> v = Vptr b (Ptrofs.repr z).
  Proof.
    intros le m a b z v L AM Sh K.
    assert (X : exists b0 o0 bf, eval_lvalue ge e le m a b0 o0 bf /\ deref_loc (typeof a) m b0 o0 bf v)
      by (destruct a; try discriminate Sh; inv K; do 3 eexists; split; eassumption).
    destruct X as (b0 & o0 & bf & X1 & X2). destruct (L _ _ _ X1) as (-> & -> & ->). inv X2; try reflexivity. destruct AM; congruence.
  Qed.
  Lemma lvs_fld : forall ce le m A f ty b z S at1 d, LVs le m A b z -> lvsh A = true -> typeof A = Tstruct S at1 -> fo1 ce S f d = true ->
    (forall id co, ce ! id = Some co -> (genv_cenv ge) ! id = Some co) -> LVs le m (Efield A f ty) b (z + d).
  Proof.
    intros ce le m A f ty b z S at1 d L Sh TA F Hx b' o' bf H. inv H.
    - match goal with K : eval_expr _ _ _ _ _ _ |- _ => apply (lvs_ev _ _ _ _ _ _ L) in K; [ | right; rewrite TA; reflexivity | exact Sh ]; injection K as -> -> end.
      match goal with T : typeof A = Tstruct _ _, C : _ ! _ = Some ?co, FO : field_offset _ _ _ = _ |- _ => rewrite TA in T; injection T as <- <-;
        rewrite (fo1_lift ce (genv_cenv ge) S f d co F Hx C) in FO; injection FO as <- <- end.
      split; [ reflexivity | split; [ unfold Ptrofs.add; apply Ptrofs.eqm_samerepr; apply Ptrofs.eqm_add; apply Ptrofs.eqm_sym; apply Ptrofs.eqm_unsigned_repr | reflexivity ] ].
    - match goal with T : typeof A = Tunion _ _ |- _ => rewrite TA in T; discriminate T end.
  Qed.
  Lemma wp_ld : forall x a ch b z (Q : post) L m, (forall le, agree L le -> LVs le m a b z) -> lvsh a = true -> access_mode (typeof a) = By_value ch ->
    0 <= z <= 4294967295 -> (forall v, Mem.load ch m b z = Some v -> Q Out_normal (up x v L) m) -> wp ge e (Sset x a) Q L m.
  Proof.
    intros x a ch b z Q L m HL Sh AM Hz H le t le' m' out A X. inv X. exists (up x v L). split; [ apply agree_up; exact A | ].
    assert (Y : exists b0 o0 bf, eval_lvalue ge e le m' a b0 o0 bf /\ deref_loc (typeof a) m' b0 o0 bf v)
      by (match goal with K : eval_expr _ _ _ _ _ _ |- _ => destruct a; try discriminate Sh; inv K; do 3 eexists; split; eassumption end).
    destruct Y as (b0 & o0 & bf & Y1 & Y2). destruct (HL _ A _ _ _ Y1) as (-> & -> & ->). inv Y2; try congruence.
    apply H. match goal with K : Mem.loadv ?c _ _ = _ |- _ => cbn [Mem.loadv] in K; rewrite Ptrofs.unsigned_repr in K by (change Ptrofs.max_unsigned with 4294967295; lia);
      replace ch with c by congruence; exact K end.
  Qed.
  Lemma wp_st : forall a1 a2 ch b z (Q : post) L m, (forall le, agree L le -> LVs le m a1 b z) -> access_mode (typeof a1) = By_value ch ->
    0 <= z <= 4294967295 ->
    evP ge e m L a2 (fun v2 => cst m v2 (typeof a2) (typeof a1) (fun v => forall m', Mem.store ch m b z v = Some m' -> Q Out_normal L m')) ->
    wp ge e (Sassign a1 a2) Q L m.
  Proof.
    intros a1 a2 ch b z Q L m HL AM Hz H le t le' m' out A X. inv X. exists L. split; [ exact A | ].
    match goal with E1 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (HL _ A _ _ _ E1) as (-> & -> & ->) end.
    lazymatch goal with E2 : eval_expr _ _ _ _ _ _, C : sem_cast _ _ _ _ = Some _ |- _ =>
      pose proof (cst_ok _ _ _ _ _ _ C (proj1 (ev_ok ge Hcs e _ L _ A) _ _ E2 _ H)) as K; cbn beta in K end.
    match goal with S : assign_loc _ _ _ _ _ _ _ _ |- _ => inv S; [ | congruence ] end.
    apply K. match goal with A1 : access_mode _ = By_value ?c, S : Mem.storev _ _ _ _ = _ |- _ => assert (c = ch) by congruence; subst c;
      cbn [Mem.storev] in S; rewrite Ptrofs.unsigned_repr in S by (change Ptrofs.max_unsigned with 4294967295; lia); exact S end.
  Qed.
  Lemma wp_set_any : forall x a (Q : post) L m, (forall v, Q Out_normal (up x v L) m) -> wp ge e (Sset x a) Q L m.
  Proof. intros x a Q L m H le t le' m' out A X. inv X. eexists. split; [ apply agree_up; exact A | apply H ]. Qed.
  Lemma wp_if_any : forall c a b (Q : post) L m, wp ge e a Q L m -> wp ge e b Q L m -> wp ge e (Sifthenelse c a b) Q L m.
  Proof. intros c a b Q L m Ha Hb le t le' m' out A X. inv X. match goal with X : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ => destruct bb; [ exact (Ha _ _ _ _ _ A X) | exact (Hb _ _ _ _ _ A X) ] end. Qed.
  Lemma wp_sete : forall x a (Q : post) L m, (forall le v, agree L le -> eval_expr ge e le m a v -> Q Out_normal (up x v L) m) -> wp ge e (Sset x a) Q L m.
  Proof. intros x a Q L m H le t le' m' out A X. inv X. eexists. split; [ apply agree_up; exact A | eapply H; eassumption ]. Qed.
  (* a branch whose test is decided by its value *)
  Lemma wp_ife : forall c a b (Q : post) L m,
    (forall le v bb, agree L le -> eval_expr ge e le m c v -> bool_val v (typeof c) m = Some bb -> wp ge e (if bb then a else b) Q L m) -> wp ge e (Sifthenelse c a b) Q L m.
  Proof. intros c a b Q L m H le t le' m' out A X. inv X. match goal with E : eval_expr _ _ _ _ _ _, B : bool_val _ _ _ = Some _, X : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => exact (H _ _ _ A E B _ _ _ _ _ A X) end. Qed.
  Lemma ev_bin : forall le m op a b ty v, eval_expr ge e le m (Ebinop op a b ty) v ->
    exists v1 v2, eval_expr ge e le m a v1 /\ eval_expr ge e le m b v2 /\ sem_binary_operation ge op v1 (typeof a) v2 (typeof b) m = Some v.
  Proof. intros le m op a b ty v H. inv H; [ eauto | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end ]. Qed.
  Lemma ev_cast : forall le m a ty v, eval_expr ge e le m (Ecast a ty) v -> exists v1, eval_expr ge e le m a v1 /\ sem_cast v1 (typeof a) ty m = Some v.
  Proof. intros le m a ty v H. inv H; [ eauto | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end ]. Qed.
  Lemma ev_int : forall le m n ty v, eval_expr ge e le m (Econst_int n ty) v -> v = Vint n.
  Proof. intros le m n ty v H. inv H; [ reflexivity | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end ]. Qed.
  Lemma ev_sz : forall le m ty t v, eval_expr ge e le m (Esizeof ty t) v -> v = Vint (Int.repr (sizeof ge ty)).
  Proof. intros le m ty t v H. inv H; [ unfold Vptrofs; change Archi.ptr64 with false; cbv iota; f_equal; unfold Ptrofs.to_int; rewrite Ptrofs.unsigned_repr_eq; apply Int.eqm_samerepr; exists (- (sizeof ge ty / Ptrofs.modulus)); pose proof (Z.div_mod (sizeof ge ty) Ptrofs.modulus ltac:(discriminate)); change Int.modulus with Ptrofs.modulus; lia | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end ]. Qed.
End LVS.

Ltac fd := cbn [fnd up binds]; clo; reflexivity.

(* ---- chunks: ranges [fst, fst + snd) ---- *)
Definition dsj (p q : Z * Z) : Prop := fst p + snd p <= fst q \/ fst q + snd q <= fst p.
Fixpoint pw (l : list (Z * Z)) : Prop := match l with [] => True | p :: r => Forall (dsj p) r /\ pw r end.
Lemma dsj_sym : forall p q, dsj p q -> dsj q p. Proof. intros p q [H | H]; [ right | left ]; exact H. Qed.
Lemma pw_perm : forall l l', Permutation l l' -> pw l -> pw l'.
Proof.
  intros l l' P. induction P; cbn [pw]; intros H.
  - exact I.
  - destruct H as (H1 & H2). split; [ eapply Permutation_Forall; eassumption | auto ].
  - destruct H as (H1 & H2 & H3). inversion H1; subst. split; [ constructor; [ apply dsj_sym; assumption | assumption ] | split; assumption ].
  - auto.
Qed.

Section POOL.
  Variable ge : genv.
  Hypothesis Hcs : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Hypothesis Hcm : forall id co, (prog_comp_env ME.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Variables (pb : block) (pa N : Z).
  Hypothesis Hr : 0 <= pa /\ 0 <= N /\ pa + 16 + N <= 4294967295.
  Notation ptr z := (Vptr pb (Ptrofs.repr z)).
  Notation ld m z v := (Mem.load Mint32 m pb z = Some v).

  Definition rng (p : Z * Z) : Prop := pa + 16 <= fst p /\ 8 <= snd p /\ fst p + snd p <= pa + 16 + N.
  Definition wfc (l : list (Z * Z)) : Prop := Forall rng l /\ pw l.
  Fixpoint fl (m : mem) (z : Z) (l : list (Z * Z)) : Prop :=
    match l with [] => ld m z (Vint Int.zero) | (a, s) :: r => ld m z (ptr a) /\ ld m (a + 4) (Vint (Int.repr s)) /\ fl m a r end.
  Fixpoint seg (m : mem) (z : Z) (l : list (Z * Z)) (y : Z) : Prop :=
    match l with [] => z = y | (a, s) :: r => ld m z (ptr a) /\ ld m (a + 4) (Vint (Int.repr s)) /\ seg m a r y end.
  Definition PST (m : mem) (free live : list (Z * Z)) : Prop :=
    fl m (pa + 8) free /\ wfc (live ++ free) /\ Forall (fun p => ld m (fst p + 4) (Vint (Int.repr (snd p)))) live.
  Definition inp (b : block) (z : Z) : Prop := b = pb /\ pa <= z < pa + 16 + N.
  Definition OUT (m m' : mem) : Prop := Mem.unchanged_on (fun b z => ~ inp b z) m m'.

  Lemma wfc_perm : forall l l', Permutation l l' -> wfc l -> wfc l'.
  Proof. intros l l' P (H1 & H2). split; [ eapply Permutation_Forall; eassumption | eapply pw_perm; eassumption ]. Qed.
  Lemma wfc_split : forall a s k K, wfc ((a, s) :: K) -> 8 <= k -> k + 8 <= s -> wfc ((a, k) :: (a + k, s - k) :: K).
  Proof.
    intros a s k K (H1 & H2) Hk Hs. inversion H1 as [ | ? ? R1 R2 ]; subst. destruct H2 as (H2 & H3). unfold rng in *. cbn [fst snd] in *. split.
    - constructor; [ unfold rng; cbn [fst snd]; lia | constructor; [ unfold rng; cbn [fst snd]; lia | assumption ] ].
    - cbn [pw]. split; [ constructor; [ left; cbn [fst snd]; lia | ] | split; [ | exact H3 ] ];
        (eapply Forall_impl; [ | exact H2 ]); intros (b, t) [ D | D ]; unfold dsj; cbn [fst snd] in *; lia.
  Qed.
  Lemma wfc_join : forall a s t K, wfc ((a, s) :: (a + s, t) :: K) -> wfc ((a, s + t) :: K).
  Proof.
    intros a s t K (H1 & H2). inversion H1 as [ | ? ? R1 R2 ]; subst. inversion R2 as [ | ? ? R3 R4 ]; subst. destruct H2 as (H2 & H3 & H4). inversion H2; subst.
    unfold rng in *. cbn [fst snd] in *. split; [ constructor; [ unfold rng; cbn [fst snd]; lia | assumption ] | ]. cbn [pw]. split; [ | exact H4 ].
    apply Forall_forall. intros (b, u) I.
    match goal with X : Forall (dsj (a, s)) K |- _ => pose proof (proj1 (Forall_forall _ _) X _ I) as D1 end.
    pose proof (proj1 (Forall_forall _ _) H3 _ I) as D2. pose proof (proj1 (Forall_forall _ _) R4 _ I) as D3.
    unfold dsj, rng in *; cbn [fst snd] in *; lia.
  Qed.
  Lemma wfc_tl : forall p K, wfc (p :: K) -> wfc K.
  Proof. intros p K (H1 & H2). inversion H1; subst. split; [ assumption | exact (proj2 H2) ]. Qed.
  Lemma wfc_in : forall p K q, wfc (p :: K) -> In q K -> rng p /\ rng q /\ dsj p q.
  Proof. intros p K q (H1 & H2) I. inversion H1 as [ | ? ? A B ]; subst. destruct H2 as (H2 & _). rewrite Forall_forall in *. auto. Qed.

  Lemma fl_app : forall m l1 z l2, fl m z (l1 ++ l2) <-> exists y, seg m z l1 y /\ fl m y l2.
  Proof.
    intros m l1. induction l1 as [ | (a, s) r IH ]; intros z l2; cbn [app fl seg].
    - split; [ intros H; exists z; auto | intros (y & -> & H); exact H ].
    - rewrite IH. split; [ intros (H1 & H2 & y & H3 & H4); exists y; auto | intros (y & (H1 & H2 & H3) & H4); eauto ].
  Qed.
  Lemma seg_snoc : forall m l z a s y, seg m z l y -> ld m y (ptr a) -> ld m (a + 4) (Vint (Int.repr s)) -> seg m z (l ++ [(a, s)]) a.
  Proof. intros m l. induction l as [ | (b, t) r IH ]; intros z a s y H A B; cbn [app seg] in *; [ subst; auto | destruct H as (H1 & H2 & H3); eauto ]. Qed.
  Lemma seg_end : forall m l z y, seg m z l y -> (l = [] /\ y = z) \/ exists r s, l = r ++ [(y, s)].
  Proof.
    intros m l. induction l as [ | (b, t) r IH ]; intros z y H; cbn [seg] in H; [ left; auto | right ]. destruct H as (_ & _ & H).
    destruct (IH _ _ H) as [ (-> & ->) | (r' & s & ->) ]; [ exists [], t; reflexivity | exists ((b, t) :: r'), s; reflexivity ].
  Qed.
  Lemma fl_k : forall m m' l z, fl m z l -> Mem.load Mint32 m' pb z = Mem.load Mint32 m pb z ->
    (forall a s, In (a, s) l -> Mem.load Mint32 m' pb a = Mem.load Mint32 m pb a /\ Mem.load Mint32 m' pb (a + 4) = Mem.load Mint32 m pb (a + 4)) -> fl m' z l.
  Proof.
    intros m m' l. induction l as [ | (a, s) r IH ]; intros z H Z K; cbn [fl] in *; [ rewrite Z; exact H | ].
    destruct H as (H1 & H2 & H3). destruct (K a s (or_introl eq_refl)) as (K1 & K2). rewrite Z, K2. split; [ exact H1 | split; [ exact H2 | ] ].
    apply (IH _ H3 K1). intros b t I. exact (K b t (or_intror I)).
  Qed.
  (* the last next-cell of a segment is the one it does not read *)
  Lemma seg_k : forall m m' l z y, seg m z l y -> (l <> [] -> Mem.load Mint32 m' pb z = Mem.load Mint32 m pb z) ->
    (forall a s, In (a, s) l -> (a = y \/ Mem.load Mint32 m' pb a = Mem.load Mint32 m pb a) /\ Mem.load Mint32 m' pb (a + 4) = Mem.load Mint32 m pb (a + 4)) ->
    pw l -> Forall (fun p => 8 <= snd p) l -> seg m' z l y.
  Proof.
    intros m m' l. induction l as [ | (a, s) r IH ]; intros z y H Z K P G; cbn [seg] in *; [ exact H | ].
    destruct H as (H1 & H2 & H3). destruct (K a s (or_introl eq_refl)) as (K1 & K2). rewrite (Z ltac:(discriminate)), K2. split; [ exact H1 | split; [ exact H2 | ] ].
    destruct P as (P1 & P2). inversion G; subst.
    apply (IH _ _ H3); [ | intros b t I; exact (K b t (or_intror I)) | exact P2 | assumption ].
    intros N1. destruct K1 as [ -> | K1 ]; [ exfalso | exact K1 ].
    destruct (seg_end _ _ _ _ H3) as [ (E & _) | (r' & t & ->) ]; [ exact (N1 E) | ].
    rewrite Forall_forall in *. pose proof (P1 (y, t) ltac:(apply in_or_app; right; left; reflexivity)) as D.
    match goal with X : forall x, In x (r' ++ _) -> _ |- _ => pose proof (X (y, t) ltac:(apply in_or_app; right; left; reflexivity)) as E end.
    unfold dsj in D; cbn [fst snd] in *; lia.
  Qed.

  Lemma OUT_refl : forall m, OUT m m. Proof. intros m. apply Mem.unchanged_on_refl. Qed.
  Lemma OUT_tr : forall a b c, OUT a b -> OUT b c -> OUT a c. Proof. intros a b c. apply Mem.unchanged_on_trans. Qed.
  Lemma OUT_st : forall ch m z v m', Mem.store ch m pb z v = Some m' -> pa <= z -> z + size_chunk ch <= pa + 16 + N -> OUT m m'.
  Proof. intros ch m z v m' S A B. eapply Mem.store_unchanged_on; [ exact S | ]. intros i Hi H. apply H. split; [ reflexivity | lia ]. Qed.
  Lemma st_o : forall m z v m' x, Mem.store Mint32 m pb z v = Some m' -> x + 4 <= z \/ z + 4 <= x -> Mem.load Mint32 m' pb x = Mem.load Mint32 m pb x.
  Proof. intros m z v m' x S H. apply (Mem.load_store_other _ _ _ _ _ _ S). right. exact H. Qed.
  Lemma st_p : forall m z a m', Mem.store Mint32 m pb z (ptr a) = Some m' -> ld m' z (ptr a).
  Proof. intros m z a m' S. exact (Mem.load_store_same _ _ _ _ _ _ S). Qed.
  Lemma st_i : forall m z i m', Mem.store Mint32 m pb z (Vint i) = Some m' -> ld m' z (Vint i).
  Proof. intros m z a m' S. exact (Mem.load_store_same _ _ _ _ _ _ S). Qed.
  (* the pool's state depends on the pool's bytes only *)
  Lemma PST_unch : forall P m m' free live, Mem.unchanged_on P m m' -> Mem.valid_block m pb -> (forall z, pa <= z < pa + 16 + N -> P pb z) ->
    PST m free live -> PST m' free live.
  Proof.
    intros P m m' free live U V HP (H1 & (H2 & H3) & H4).
    assert (K : forall x, pa <= x -> x + 4 <= pa + 16 + N -> Mem.load Mint32 m' pb x = Mem.load Mint32 m pb x).
    { intros x A B. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U V). cbn [size_chunk]. intros i Hi. apply HP. lia. }
    split; [ | split; [ split; assumption | ] ].
    - apply (fl_k _ _ _ _ H1); [ apply K; lia | ]. intros a s I. rewrite Forall_forall in H2. pose proof (H2 (a, s) (in_or_app _ _ _ (or_intror I))) as R. unfold rng in R. cbn [fst snd] in R. split; apply K; lia.
    - rewrite Forall_forall in *. intros p I. pose proof (H2 p (in_or_app _ _ _ (or_introl I))) as R. unfold rng in R. rewrite K by lia. exact (H4 p I).
  Qed.

  (* ---- the bodies ---- *)
  Lemma FN : fo1 (prog_comp_env ME.prog) ME._MemoryBlock ME._next 0 = true. Proof. vm_compute. reflexivity. Qed.
  Lemma FS : fo1 (prog_comp_env ME.prog) ME._MemoryBlock ME._size 4 = true. Proof. vm_compute. reflexivity. Qed.
  Lemma FF : fo1 (prog_comp_env ME.prog) ME._MemoryPool ME._freeList 8 = true. Proof. vm_compute. reflexivity. Qed.
  Lemma FZ : sz1 (prog_comp_env ME.prog) ME._MemoryBlock 8 = true. Proof. vm_compute. reflexivity. Qed.
  Lemma szb : forall at1, sizeof ge (Tstruct ME._MemoryBlock at1) = 8.
  Proof. intros at1. exact (sz1_lift _ (genv_cenv ge) ME._MemoryBlock 8 FZ Hcm). Qed.
  Lemma pt_cast : forall b z t1 a1 t2 a2 m v, sem_cast (Vptr b z) (Tpointer t1 a1) (Tpointer t2 a2) m = Some v -> v = Vptr b z.
  Proof. intros b z t1 a1 t2 a2 m v H. cbn in H. injection H as <-. reflexivity. Qed.
  Lemma pt_add : forall z a1 i m v, sem_binary_operation ge Oadd (ptr z) (Tpointer tuchar a1) (Vint i) tuint m = Some v -> v = ptr (z + Int.unsigned i).
  Proof.
    intros z a1 i m v H. cbn in H. injection H as <-. f_equal. unfold Ptrofs.of_intu, Ptrofs.of_int. rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
    unfold Ptrofs.add. apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_add; apply Ptrofs.eqm_sym; apply Ptrofs.eqm_unsigned_repr.
  Qed.
  Lemma pt_sub : forall z a1 i m v, sem_binary_operation ge Osub (ptr z) (Tpointer tuchar a1) (Vint i) tuint m = Some v -> v = ptr (z - Int.unsigned i).
  Proof.
    intros z a1 i m v H. cbn in H. injection H as <-. f_equal. unfold Ptrofs.of_intu, Ptrofs.of_int. rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
    unfold Ptrofs.sub. apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_sub; apply Ptrofs.eqm_sym; apply Ptrofs.eqm_unsigned_repr.
  Qed.
  Lemma u_add : forall a b m v, sem_binary_operation ge Oadd (Vint a) tuint (Vint b) tuint m = Some v -> v = Vint (Int.add a b).
  Proof. intros a b m v H. cbn in H. injection H as <-. reflexivity. Qed.
  Lemma u_sub : forall a b m v, sem_binary_operation ge Osub (Vint a) tuint (Vint b) tuint m = Some v -> v = Vint (Int.sub a b).
  Proof. intros a b m v H. cbn in H. injection H as <-. reflexivity. Qed.
  Lemma bv : forall c m bb, bool_val (Val.of_bool c) tint m = Some bb -> bb = c.
  Proof. intros [|] m bb H; injection H as <-; reflexivity. Qed.
  Lemma u_ge : forall a b m v bb, sem_binary_operation ge Oge (Vint a) tuint (Vint b) tuint m = Some v -> bool_val v tint m = Some bb -> bb = true -> Int.unsigned b <= Int.unsigned a.
  Proof.
    intros a b m v bb H B ->. cbn in H. injection H as <-. apply bv in B. unfold Int.ltu in B. destruct (zlt (Int.unsigned a) (Int.unsigned b)); [ discriminate B | lia ].
  Qed.
  Lemma u_le : forall a b m v bb, sem_binary_operation ge Ole (Vint a) tuint (Vint b) tuint m = Some v -> bool_val v tint m = Some bb -> bb = false -> Int.unsigned b < Int.unsigned a.
  Proof.
    intros a b m v bb H B ->. cbn in H. injection H as <-. apply bv in B. unfold Int.ltu in B. destruct (zlt (Int.unsigned b) (Int.unsigned a)); [ assumption | discriminate B ].
  Qed.
  (* a pointer test that came out true or false *)
  Lemma nul_p : forall z t a1 a2 a3 c m v bb, (c = Oeq \/ c = One) ->
    sem_binary_operation ge c (ptr z) (Tpointer t a1) (Vint (Int.repr 0)) (Tpointer a2 a3) m = Some v -> bool_val v tint m = Some bb -> bb = match c with One => true | _ => false end.
  Proof.
    intros z t a1 a2 a3 c m v bb C H B. destruct C as [ -> | -> ]; cbn in H; unfold Val.cmpu_bool, cmp_ptr in H; cbn in H; change Archi.ptr64 with false in H; cbv iota in H;
      change (Int.eq (Int.repr 0) Int.zero) with true in H; cbn [andb] in H;
      match type of H with context [if ?x then _ else _] => destruct x; [ | discriminate H ] end; cbn in H; injection H as <-; first [ exact (bv false _ _ B) | exact (bv true _ _ B) ].
  Qed.
  Lemma nul_i : forall t a1 a2 a3 c m v bb, (c = Oeq \/ c = One) ->
    sem_binary_operation ge c (Vint Int.zero) (Tpointer t a1) (Vint (Int.repr 0)) (Tpointer a2 a3) m = Some v -> bool_val v tint m = Some bb -> bb = match c with One => false | _ => true end.
  Proof. intros t a1 a2 a3 c m v bb C H B. destruct C as [ -> | -> ]; cbn in H; injection H as <-; first [ exact (bv false _ _ B) | exact (bv true _ _ B) ]. Qed.
  Lemma peq_p : forall x y t1 a1 t2 a2 m v bb, 0 <= x <= 4294967295 -> 0 <= y <= 4294967295 ->
    sem_binary_operation ge Oeq (ptr x) (Tpointer t1 a1) (ptr y) (Tpointer t2 a2) m = Some v -> bool_val v tint m = Some bb -> bb = true -> x = y.
  Proof.
    intros x y t1 a1 t2 a2 m v bb X Y H B ->. cbn in H. unfold cmp_ptr, Val.cmpu_bool in H. change Archi.ptr64 with false in H. cbv iota in H.
    rewrite dec_eq_true in H. match type of H with context [if ?c then _ else _] => destruct c; [ | discriminate H ] end. cbn in H. injection H as <-. apply bv in B.
    unfold Ptrofs.eq in B. rewrite !Ptrofs.unsigned_repr in B by (change Ptrofs.max_unsigned with 4294967295; lia). destruct (zeq x y); [ assumption | discriminate B ].
  Qed.
  Lemma i_cast : forall i t a1 m v, sem_cast (Vint i) tint (Tpointer t a1) m = Some v -> v = Vint i.
  Proof. intros i t a1 m v H. cbn in H. injection H as <-. reflexivity. Qed.


  Lemma ev_adr : forall e le m a ty b z v, LVs ge e le m a b z -> eval_expr ge e le m (Eaddrof a ty) v -> v = Vptr b (Ptrofs.repr z).
  Proof. intros e le m a ty b z v L H. inv H; [ destruct (L _ _ _ ltac:(eassumption)) as (-> & -> & _); reflexivity | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end ]. Qed.
  Definition hdv (l : list (Z * Z)) : val := match l with [] => Vint Int.zero | (a, _) :: _ => ptr a end.
  Lemma fl_hd : forall m z l, fl m z l -> ld m z (hdv l). Proof. intros m z [ | (a, s) r ] H; [ exact H | exact (proj1 H) ]. Qed.
  Lemma st_hd : forall m z l m', Mem.store Mint32 m pb z (hdv l) = Some m' -> ld m' z (hdv l).
  Proof. intros m z [ | (a, s) r ] m' S; [ exact (st_i _ _ _ _ S) | exact (st_p _ _ _ _ S) ]. Qed.
  Lemma cst_hd : forall m l t1 a1 t2 a2 (K : val -> Prop), K (hdv l) -> cst m (hdv l) (Tpointer t1 a1) (Tpointer t2 a2) K.
  Proof. intros m [ | (a, s) r ] t1 a1 t2 a2 K H; exact H. Qed.
  Lemma cst_u : forall m i (K : val -> Prop), K (Vint i) -> cst m (Vint i) tuint tuint K.
  Proof. intros m i K H v' E. cbn in E. injection E as <-. exact H. Qed.
  Lemma seg_rng : forall m l1 z, seg m (pa + 8) l1 z -> Forall rng l1 -> pa + 8 <= z /\ z + 8 <= pa + 16 + N.
  Proof.
    intros m l1 z H F. destruct (seg_end _ _ _ _ H) as [ (_ & ->) | (r & s & ->) ]; [ lia | ].
    apply Forall_app in F as (_ & F). inversion F as [ | ? ? A _ ]; subst. unfold rng in A. cbn [fst snd] in A. lia.
  Qed.
  Lemma wfc_app : forall l1 l2, wfc (l1 ++ l2) -> wfc l1 /\ wfc l2.
  Proof.
    intros l1 l2. induction l1 as [ | p r IH ]; cbn [app]; intros H; [ split; [ split; [ constructor | exact I ] | exact H ] | ].
    destruct (IH (wfc_tl _ _ H)) as (A & B). split; [ | exact B ]. destruct H as (H1 & H2). inversion H1; subst. destruct A as (A1 & A2).
    split; [ constructor; assumption | split; [ exact (proj1 (proj1 (Forall_app _ _ _) (proj1 H2))) | exact A2 ] ].
  Qed.
  (* what stores into the chunks K and the next-cell z leave of the rest *)
  Lemma reb : forall m m' live l1 K R z, seg m (pa + 8) l1 z -> wfc (K ++ live ++ l1 ++ R) -> Forall (fun p => ld m (fst p + 4) (Vint (Int.repr (snd p)))) live ->
    (forall x, pa <= x -> x + 4 <= z \/ z + 4 <= x -> (forall q, In q K -> x + 4 <= fst q \/ fst q + snd q <= x) -> Mem.load Mint32 m' pb x = Mem.load Mint32 m pb x) ->
    seg m' (pa + 8) l1 z /\ Forall (fun p => ld m' (fst p + 4) (Vint (Int.repr (snd p)))) live
    /\ (forall y0 y, fl m y0 R -> Mem.load Mint32 m' pb y = Mem.load Mint32 m pb y0 -> fl m' y R).
  Proof.
    intros m m' live l1 K R z Sg W Hd H.
    assert (Kd : forall p q, In p K -> In q (live ++ l1 ++ R) -> dsj p q).
    { clear - W. induction K as [ | k K IH ]; intros p q; [ intros [] | ]. cbn [app] in W. intros [ <- | I ] J; [ exact (proj2 (proj2 (wfc_in _ _ _ W (in_or_app _ _ _ (or_intror J))))) | exact (IH (wfc_tl _ _ W) _ _ I J) ]. }
    assert (KR : forall q, In q K -> rng q) by exact (proj1 (Forall_forall _ _) (proj1 (proj1 (wfc_app _ _ W)))).
    apply wfc_app in W as (_ & W). assert (Rg : forall q, In q (live ++ l1 ++ R) -> rng q) by exact (proj1 (Forall_forall _ _) (proj1 W)).
    assert (Kf : forall q x, In q (live ++ l1 ++ R) -> fst q <= x -> x + 4 <= fst q + 8 -> x + 4 <= z \/ z + 4 <= x -> Mem.load Mint32 m' pb x = Mem.load Mint32 m pb x).
    { intros q x I A B C. pose proof (Rg q I) as G. unfold rng in G. apply H; [ lia | exact C | ]. intros k Ik. pose proof (Kd k q Ik I) as D. unfold dsj in D. lia. }
    (* z is pa + 8 or the start of a chunk of l1 *)
    assert (Zs : forall q, In q (live ++ l1 ++ R) -> fst q = z \/ fst q + 8 <= z \/ z + 8 <= fst q).
    { intros q I. pose proof (Rg q I) as G. unfold rng in G. destruct (seg_end _ _ _ _ Sg) as [ (_ & ->) | (r & s & E) ]; [ lia | ].
      assert (I' : In (z, s) (live ++ l1 ++ R)) by (rewrite E, !in_app_iff; cbn; auto).
      pose proof (Rg _ I') as G'. unfold rng in G'. cbn [fst snd] in G'. apply in_split in I' as (u & v & E'). rewrite E' in W, I.
      apply (wfc_perm _ _ (Permutation_sym (Permutation_middle _ _ _))) in W. apply in_app_iff in I as [ I | [ <- | I ] ];
        [ | left; reflexivity | ]; pose proof (proj2 (proj2 (wfc_in _ _ q W ltac:(apply in_app_iff; auto)))) as D; unfold dsj in D; cbn [fst snd] in D; lia. }
    assert (K4 : forall q, In q (live ++ l1 ++ R) -> Mem.load Mint32 m' pb (fst q + 4) = Mem.load Mint32 m pb (fst q + 4)).
    { intros q I. pose proof (Zs q I). apply (Kf q); [ exact I | lia | lia | lia ]. }
    split; [ | split ].
    - apply (seg_k _ _ _ _ _ Sg).
      + intros Ne. apply H; [ lia | | ].
        * destruct (seg_end _ _ _ _ Sg) as [ (E & _) | (r & s & E) ]; [ destruct (Ne E) | ]. pose proof (Rg (z, s) ltac:(rewrite E, !in_app_iff; cbn; auto)) as G. unfold rng in G. cbn [fst snd] in G. lia.
        * intros k Ik. destruct l1 as [ | q r ]; [ destruct (Ne eq_refl) | ].
          pose proof (KR k Ik) as G. unfold rng in G. lia.
      + intros a s I. assert (I' : In (a, s) (live ++ l1 ++ R)) by (rewrite !in_app_iff; auto). split; [ | exact (K4 _ I') ].
        destruct (Zs _ I') as [ E | D ]; [ left; exact E | right ]. cbn [fst] in D. apply (Kf (a, s)); cbn [fst snd]; [ exact I' | lia | lia | lia ].
      + apply wfc_app in W as (_ & W). apply wfc_app in W as (W & _). exact (proj2 W).
      + apply Forall_forall. intros q I. pose proof (Rg q ltac:(rewrite !in_app_iff; auto)) as G. unfold rng in G. lia.
    - apply Forall_forall. intros q I. rewrite K4 by (rewrite in_app_iff; auto). exact (proj1 (Forall_forall _ _) Hd q I).
    - intros y0 y F E. destruct R as [ | (a, s) r ]; cbn [fl] in *; [ rewrite E; exact F | ]. destruct F as (F1 & F2 & F3). rewrite E.
      assert (Nz : forall q, In q ((a, s) :: r) -> fst q <> z).
      { intros q I Eq. pose proof (Rg q ltac:(rewrite !in_app_iff; auto)) as G. unfold rng in G. destruct (seg_end _ _ _ _ Sg) as [ (_ & ->) | (u & t & El) ]; [ lia | ].
        apply wfc_app in W as (_ & W). rewrite El, <- app_assoc in W. apply (wfc_perm _ _ (Permutation_sym (Permutation_middle _ _ _))) in W.
        pose proof (proj2 (proj2 (wfc_in _ _ q W ltac:(apply in_app_iff; auto)))) as D. unfold dsj in D. cbn [fst snd] in D.
        pose proof (Rg (z, t) ltac:(rewrite El, !in_app_iff; cbn; auto)) as G'. unfold rng in G'. cbn [fst snd] in G'. lia. }
      assert (Kn : forall b t, In (b, t) ((a, s) :: r) -> Mem.load Mint32 m' pb b = Mem.load Mint32 m pb b /\ Mem.load Mint32 m' pb (b + 4) = Mem.load Mint32 m pb (b + 4)).
      { intros b t I. assert (I' : In (b, t) (live ++ l1 ++ (a, s) :: r)) by (rewrite !in_app_iff; auto). split; [ | exact (K4 _ I') ].
        pose proof (Nz _ I). cbn [fst] in *. destruct (Zs _ I') as [ X | X ]; [ contradiction | ]. cbn [fst] in X. apply (Kf (b, t)); cbn [fst snd]; [ exact I' | lia | lia | lia ]. }
      destruct (Kn a s (or_introl eq_refl)) as (K1 & K2). rewrite K2. split; [ exact F1 | split; [ exact F2 | ] ].
      apply (fl_k _ _ _ _ F3 K1). intros b t I. exact (Kn b t (or_intror I)).
  Qed.

  Ltac sq := repeat (apply wp_seq; evs).
  Ltac ag := match goal with A : agree ?L ?le, K : ?le ! ?x = Some ?v |- _ =>
    let F := fresh in assert (F := A x); cbn [fnd up binds] in F; revert F; clo; intros F; specialize (F _ eq_refl); rewrite F in K; clear F; injection K as <- end.
  Ltac rv := repeat match goal with
    | H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => apply ev_bin in H as (? & ? & ? & ? & H); cbn [typeof] in H; unfold tptr in H
    | H : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => apply ev_cast in H as (? & ? & H); cbn [typeof] in H; unfold tptr in H
    | H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ev_tmp in H; ag
    | H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ev_int in H; subst
    | H : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => apply ev_sz in H; rewrite szb in H; subst
    | H : sem_cast (Vptr _ _) (Tpointer _ _) (Tpointer _ _) _ = Some _ |- _ => apply pt_cast in H; subst
    | H : sem_cast (Vint _) tint (Tpointer _ _) _ = Some _ |- _ => apply i_cast in H; subst
    | H : sem_binary_operation _ Oadd (Vptr _ _) _ _ _ _ = Some _ |- _ => apply pt_add in H; subst
    | H : sem_binary_operation _ Osub (Vptr _ _) _ _ _ _ = Some _ |- _ => apply pt_sub in H; subst
    | H : sem_binary_operation _ Oadd (Vint _) tuint (Vint _) tuint _ = Some _ |- _ => apply u_add in H; subst
    | H : sem_binary_operation _ Osub (Vint _) tuint (Vint _) tuint _ = Some _ |- _ => apply u_sub in H; subst end.
  Ltac fld := lazymatch goal with
    | |- fo1 _ ME._MemoryBlock ME._next _ = true => exact FN | |- fo1 _ ME._MemoryBlock ME._size _ = true => exact FS
    | |- fo1 _ ME._MemoryPool ME._freeList _ = true => exact FF end.
  (* the address of x->f, or of x->g.f *)
  Ltac lva := intros ? ?; first
    [ eapply lvs_fld; [ eapply lvs_dt; [ eassumption | fd ] | reflexivity | reflexivity | fld | exact Hcm ]
    | eapply lvs_fld; [ eapply lvs_fld; [ eapply lvs_dt; [ eassumption | fd ] | reflexivity | reflexivity | fld | exact Hcm ] | reflexivity | reflexivity | fld | exact Hcm ] ].
  Ltac zz := try change Mptr with Mint32 in *; rewrite ?Z.add_0_r in *.
  Ltac get := sq; eapply wp_ld; [ lva | reflexivity | reflexivity | lia | let v := fresh "v" in let E := fresh "E" in intros v E; zz;
    match goal with K : Mem.load Mint32 ?m pb ?z = Some _, E' : Mem.load Mint32 ?m pb ?z = Some v |- _ => rewrite K in E'; injection E' as <- end; evs ].
  Ltac put := sq; eapply wp_st; [ exact Hcs | lva | reflexivity | lia | evs ].
  (* the known pool cells over the store S *)
  Ltac fwd S := match type of S with Mem.store Mint32 ?m pb ?z ?v = Some ?m1 =>
    first [ pose proof (st_p _ _ _ _ S) | pose proof (st_i _ _ _ _ S) | pose proof (st_hd _ _ _ _ S) ];
    repeat match goal with K : Mem.load Mint32 m pb ?x = Some ?w |- _ => lazymatch goal with _ : Mem.load Mint32 m1 pb x = Some w |- _ => fail | _ =>
      assert (Mem.load Mint32 m1 pb x = Some w) by (rewrite (st_o _ _ _ _ _ S) by lia; exact K) end end end.
  Ltac nm S := let m1 := fresh "m" in intros m1 S; zz; fwd S; evs.
  Ltac uc := first [ apply cst_u | let v := fresh "v" in let E := fresh "E" in intros v E; cbn in E; injection E as <- ].
  Lemma sep : forall m l1 z a s K, seg m (pa + 8) l1 z -> wfc ((a, s) :: K) -> (forall q, In q l1 -> In q K) -> z + 8 <= a \/ a + s <= z.
  Proof.
    intros m l1 z a s K Sg W I. destruct (seg_end _ _ _ _ Sg) as [ (_ & ->) | (r & t & ->) ].
    - pose proof (proj1 (Forall_forall _ _) (proj1 W) _ (or_introl eq_refl)) as G. unfold rng in G. cbn [fst snd] in G. lia.
    - destruct (wfc_in _ _ (z, t) W ltac:(apply I; apply in_or_app; right; left; reflexivity)) as (_ & G & D). unfold rng, dsj in *. cbn [fst snd] in *. lia.
  Qed.
  Lemma sub_u : forall s k, 0 <= s <= 4294967295 -> Int.sub (Int.repr s) k = Int.repr (s - Int.unsigned k).
  Proof. intros s k H. unfold Int.sub. rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). reflexivity. Qed.
  (* ALIGN4(n) + 8 *)
  Definition asz (n : int) : int := Int.add (Int.and (Int.add n (Int.repr 3)) (Int.not (Int.repr 3))) (Int.repr 8).
  Lemma ev_asz : forall e L le m n v, agree L le -> fnd L ME._size = Some (Vint n) ->
    eval_expr ge e le m (Ebinop Oadd (Ebinop Oand (Ebinop Oadd (Etempvar ME._size tuint) (Econst_int (Int.repr 3) tint) tuint)
      (Eunop Onotint (Econst_int (Int.repr 3) tint) tint) tuint) (Esizeof (Tstruct ME._MemoryBlock noattr) tuint) tuint) v -> v = Vint (asz n).
  Proof.
    intros e L le m n v A F H. apply ev_bin in H as (x & y & H1 & H2 & H). apply ev_sz in H2. rewrite szb in H2. subst y.
    apply ev_bin in H1 as (x1 & y1 & H1 & H2 & H3). apply ev_bin in H1 as (x2 & y2 & H1 & H4 & H5). apply ev_tmp in H1. rewrite (A _ _ F) in H1. injection H1 as <-.
    apply ev_int in H4. subst y2. inv H2; [ | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end ].
    match goal with K : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ev_int in K; subst end.
    match goal with K : sem_unary_operation _ _ _ _ = _ |- _ => cbn in K; injection K as <- end.
    cbn in H5. injection H5 as <-. cbn in H3. injection H3 as <-. cbn in H. injection H as <-. reflexivity.
  Qed.
  Theorem alloc_ok : forall m free live n t m' v, PST m free live -> 8 <= Int.unsigned (asz n) ->
    eval_funcall function_entry2 ge m (Internal ME.f_mem_pool_alloc) [ptr pa; Vint n] t m' v ->
    OUT m m' /\ ((v = Vint Int.zero /\ PST m' free live)
      \/ exists a s free', v = ptr (a + 8) /\ Int.unsigned (asz n) <= s /\ PST m' free' ((a, s) :: live)).
  Proof.
    intros m free live n t m' v (HF & HW & HL) Hn H. fstart ME.f_mem_pool_alloc.
    apply wp_seq. apply wp_sete. intros le v0 A0 E0. eapply ev_adr in E0; [ | eapply lvs_fld; [ eapply lvs_dt; [ exact A0 | fd ] | reflexivity | reflexivity | fld | exact Hcm ] ]. subst v0. evs.
    apply wp_seq. apply wp_set; [ exact Hcs | ]. evs.
    apply wp_seq. apply wp_sete. intros le1 v1 A1 E1. eapply ev_asz in E1; [ | exact A1 | fd ]. subst v1. evs.
    set (k := asz n) in *. pose proof (Int.unsigned_range k) as Rk. change Int.modulus with 4294967296 in Rk. apply wp_seq.
    apply (wp_loop _ _ (fun L m1 => m1 = m /\ exists l1 l2 z, free = l1 ++ l2 /\ seg m (pa + 8) l1 z /\ fl m z l2 /\
      fnd L ME._freeBlock = Some (ptr z) /\ fnd L ME._addr = Some (Vint Int.zero) /\ fnd L ME._size = Some (Vint k))).
    { split; [ reflexivity | ]. exists [], free, (pa + 8). split; [ reflexivity | ]. split; [ reflexivity | split; [ exact HF | split; [ fd | split; fd ] ] ]. }
    intros L m1 (-> & l1 & l2 & z & -> & Sg & Fl & F1 & F2 & F3).
    apply (wp_weak _ _ _ _ _ [(ME._freeBlock, ptr z); (ME._addr, Vint Int.zero); (ME._size, Vint k)]); [ apply fnd_all; repeat constructor; assumption | ].
    clear L F1 F2 F3. assert (Rl : Forall rng (l1 ++ l2)) by exact (proj1 (proj2 (wfc_app _ _ HW))).
    pose proof (seg_rng _ _ _ Sg (proj1 (proj1 (Forall_app _ _ _) Rl))) as Rz. pose proof (fl_hd _ _ _ Fl) as Hz.
    get. destruct l2 as [ | (a, s) R ]; cbn [hdv].
    { apply wp_ife. intros le2 v2 bb A2 E2 B2. rv. pose proof (nul_i _ _ _ _ _ _ _ _ (or_intror eq_refl) E2 B2) as X; cbn in X; subst bb. apply wp_break. evs.
      apply wp_ret; [ exact Hcs | ]. evs. unfold Post, retQ. evs. split; [ apply OUT_refl | left; split; [ reflexivity | split; [ exact HF | split; assumption ] ] ]. }
    destruct Fl as (Fz & Fs & Fr). cbn [hdv] in *.
    assert (Ra : rng (a, s)) by (apply (proj1 (Forall_forall _ _) Rl); apply in_or_app; right; left; reflexivity).
    unfold rng in Ra. cbn [fst snd] in Ra.
    apply wp_ife. intros le2 v2 bb A2 E2 B2. rv. pose proof (nul_p _ _ _ _ _ _ _ _ _ (or_intror eq_refl) E2 B2) as X; cbn in X; subst bb. apply wp_skip. evs.
    get. get. apply wp_ife. intros le3 v3 bb A3 E3 B3. rv. destruct bb.
    2: { apply wp_skip. evs. get. apply wp_skip. evs. split; [ reflexivity | ].
         exists (l1 ++ [(a, s)]), R, a. split; [ rewrite <- app_assoc; reflexivity | ]. split; [ exact (seg_snoc _ _ _ _ _ _ Sg Fz Fs) | split; [ exact Fr | split; [ fd | split; fd ] ] ]. }
    pose proof (u_ge _ _ _ _ _ E3 B3 eq_refl) as Hs. rewrite Int.unsigned_repr in Hs by (change Int.max_unsigned with 4294967295; lia).
    get. sq. apply wp_sete. intros le4 v4 A4 E4. rv. evs. change (Int.unsigned (Int.repr 8)) with 8. get. get.
    assert (W : wfc ([(a, s)] ++ live ++ l1 ++ R)).
    { refine (wfc_perm _ _ _ HW). cbn [app]. rewrite !app_assoc. apply Permutation_sym, Permutation_middle. }
    pose proof (sep _ _ _ _ _ _ Sg W ltac:(intros q I; rewrite !in_app_iff; auto)) as Sp.
    apply wp_ife. intros le5 v5 bb A5 E5 B5. rv. pose proof (fl_hd _ _ _ Fr) as Hn1. destruct bb.
    - clear E5 B5. get. get. put. apply cst_hd. nm S1. apply wp_break. evs. apply wp_ret; [ exact Hcs | ]. evs. unfold Post, retQ. evs.
      split; [ apply (OUT_st _ _ _ _ _ S1); cbn [size_chunk]; lia | right; exists a, s, (l1 ++ R); split; [ reflexivity | split; [ exact Hs | ] ] ].
      destruct (reb _ m0 _ _ _ _ _ Sg W HL (fun x _ D _ => st_o _ _ _ _ _ S1 D)) as (Sg1 & Hd1 & Fl1).
      split; [ | split; [ exact W | constructor; [ assumption | exact Hd1 ] ] ].
      apply fl_app. exists z. split; [ exact Sg1 | apply (Fl1 a z Fr); congruence ].
    - pose proof (u_le _ _ _ _ _ E5 B5 eq_refl) as Hk. rewrite sub_u in Hk by lia. change (Int.unsigned (Int.repr 8)) with 8 in Hk.
      set (kk := Int.unsigned k) in *. assert (Hk' : kk + 8 < s) by (rewrite Int.unsigned_repr in Hk by (change Int.max_unsigned with 4294967295; lia); lia). clear E5 B5 Hk.
      get. sq. apply wp_sete. intros le6 v6 A6 E6. rv. evs. fold kk.
      get. get. put. intros v7 E7. apply u_sub in E7. subst v7. rewrite sub_u by lia. fold kk. apply cst_u. nm S1.
      get. get. put. apply cst_hd. nm S2.
      get. put. uc. nm S3.
      put. nm S4. apply wp_break. evs. apply wp_ret; [ exact Hcs | ]. evs. unfold Post, retQ. evs.
      match type of S4 with _ = Some ?mm => destruct (reb _ mm _ _ _ _ _ Sg W HL) as (Sg1 & Hd1 & Fl1) end.
      { intros x _ D Q. pose proof (Q _ (or_introl eq_refl)) as D'. cbn [fst snd] in D'.
        rewrite (st_o _ _ _ _ _ S4), (st_o _ _ _ _ _ S3), (st_o _ _ _ _ _ S2), (st_o _ _ _ _ _ S1) by lia. reflexivity. }
      split; [ | right; exists a, kk, (l1 ++ (a + kk, s - kk) :: R); split; [ reflexivity | split; [ lia | ] ] ].
      { eapply OUT_tr; [ apply (OUT_st _ _ _ _ _ S1); cbn [size_chunk]; lia | ]. eapply OUT_tr; [ apply (OUT_st _ _ _ _ _ S2); cbn [size_chunk]; lia | ].
        eapply OUT_tr; [ apply (OUT_st _ _ _ _ _ S3); cbn [size_chunk]; lia | apply (OUT_st _ _ _ _ _ S4); cbn [size_chunk]; lia ]. }
      split; [ | split ].
      + apply fl_app. exists z. split; [ exact Sg1 | ]. cbn [fl]. split; [ assumption | split; [ assumption | apply (Fl1 a (a + kk) Fr); congruence ] ].
      + refine (wfc_perm _ _ _ (wfc_split a s kk _ W Hn ltac:(lia))). cbn [app]. constructor. rewrite !app_assoc. apply Permutation_middle.
      + constructor; [ cbn [fst snd]; unfold kk; rewrite Int.repr_unsigned; assumption | exact Hd1 ].
  Qed.

  Lemma zz_dec : forall x y : Z * Z, {x = y} + {x <> y}. Proof. decide equality; apply Z.eq_dec. Qed.
  Ltac pm := apply (Permutation_count_occ zz_dec); let q := fresh "q" in intros q; cbn [app]; repeat (progress (rewrite ?count_occ_app; cbn [count_occ app]));
    repeat match goal with |- context [zz_dec ?u ?w] => destruct (zz_dec u w) end; lia.
  Lemma peq_b : forall x y t1 a1 t2 a2 m w v bb, 0 <= x <= 4294967295 -> 0 <= y <= 4294967295 ->
    sem_binary_operation ge Oeq (ptr x) (Tpointer t1 a1) (ptr y) (Tpointer t2 a2) m = Some w -> sem_cast w tint tbool m = Some v -> bool_val v tint m = Some bb -> bb = true -> x = y.
  Proof.
    intros x y t1 a1 t2 a2 m w v bb X Y H C B E. refine (peq_p x y _ _ _ _ m w bb X Y H _ E). cbn in H. unfold cmp_ptr in H. destruct (Val.cmpu_bool _ _ _ _) as [ [|] | ]; [ | | discriminate H ];
      injection H as <-; injection C as <-; injection B as <-; reflexivity.
  Qed.
  Lemma add_u : forall a b, Int.add (Int.repr a) (Int.repr b) = Int.repr (a + b).
  Proof. intros a b. unfold Int.add. apply Int.eqm_samerepr. apply Int.eqm_add; apply Int.eqm_sym; apply Int.eqm_unsigned_repr. Qed.
  Lemma PST_perm : forall m free l l', Permutation l l' -> PST m free l -> PST m free l'.
  Proof. intros m free l l' P (H1 & H2 & H3). split; [ exact H1 | split; [ exact (wfc_perm _ _ (Permutation_app_tail _ P) H2) | exact (Permutation_Forall P H3) ] ]. Qed.
  Ltac un := rewrite Int.unsigned_repr in * by (change Int.max_unsigned with 4294967295; lia).
  Ltac outs := repeat first [ apply OUT_refl | assumption | eapply OUT_tr; [ first [ eassumption | eapply OUT_st; [ eassumption | cbn [size_chunk]; lia | cbn [size_chunk]; lia ] ] | ] ].
  Theorem free_ok : forall m free lv a s t m' v, PST m free ((a, s) :: lv) ->
    eval_funcall function_entry2 ge m (Internal ME.f_mem_pool_free) [ptr pa; ptr (a + 8)] t m' v -> OUT m m' /\ exists free', PST m' free' lv.
  Proof.
    intros m free lv a s t m' v (HF & HW & HL) H. inversion HL as [ | ? ? Ha HL' ]; subst. cbn [fst snd] in Ha.
    pose proof (proj1 (Forall_forall _ _) (proj1 HW) _ (or_introl eq_refl)) as Ra. unfold rng in Ra. cbn [fst snd] in Ra.
    fstart ME.f_mem_pool_free. set (F := fun m2 : mem => OUT m m2 /\ exists free', PST m2 free' lv).
    sq. apply wp_sete. intros le v0 A0 E0. rv. change (Int.unsigned (Int.repr 8)) with 8. replace (a + 8 - 8) with a by lia. evs. clear A0.
    pose proof (fl_hd _ _ _ HF) as Hh. get. get. destruct free as [ | (h, sh) r ]; cbn [hdv] in *.
    { apply wp_ife. intros le2 v2 bb A2 E2 B2. rv. pose proof (nul_i _ _ _ _ _ _ _ _ (or_introl eq_refl) E2 B2) as X; cbn in X; subst bb. clear E2 B2 A2.
      put. nm S1. put. nm S2. unfold Post, retQ. evs. fold F.
      match type of S2 with _ = Some ?mm => destruct (reb _ mm lv [] [(a, s)] [] (pa + 8) eq_refl ltac:(refine (wfc_perm _ _ _ HW); pm) HL') as (_ & Hd1 & _) end.
      { intros x _ D Q. pose proof (Q _ (or_introl eq_refl)) as D'. cbn [fst snd] in D'. rewrite (st_o _ _ _ _ _ S2), (st_o _ _ _ _ _ S1) by lia. reflexivity. }
      split; [ outs | exists [(a, s)]; split; [ cbn [fl]; split; [ assumption | split; [ assumption | assumption ] ] | split; [ refine (wfc_perm _ _ _ HW); pm | exact Hd1 ] ] ]. }
    destruct HF as (Fz & Fs & Fr). pose proof (fl_hd _ _ _ Fr) as Hn1.
    apply wp_ife. intros le2 v2 bb A2 E2 B2. rv. pose proof (nul_p _ _ _ _ _ _ _ _ _ (or_introl eq_refl) E2 B2) as X; cbn in X; subst bb. clear E2 B2 A2.
    destruct (wfc_in _ _ (h, sh) HW ltac:(apply in_or_app; right; left; reflexivity)) as (_ & Rh & Dh). unfold rng, dsj in Rh, Dh. cbn [fst snd] in Rh, Dh.
    get. apply wp_if_any.
    { get. get. apply wp_ife. intros le3 v3 bb A3 E3 B3. rv. un. destruct bb.
      - assert (X : h = a + s) by (eapply peq_p; [ | | exact E3 | exact B3 | reflexivity ]; lia). subst h. clear E3 B3 A3.
        get. get. put. intros v7 E7. apply u_add in E7. subst v7. rewrite add_u. uc. nm S1. get. put. apply cst_hd. nm S2. put. nm S3. unfold Post, retQ. evs. fold F.
        match type of S3 with _ = Some ?mm => destruct (reb _ mm lv [] [(a, s); (a + s, sh)] r (pa + 8) eq_refl ltac:(refine (wfc_perm _ _ _ HW); pm) HL') as (_ & Hd1 & Fl1) end.
        { intros x _ D Q. pose proof (Q _ (or_introl eq_refl)) as D'. pose proof (Q _ (or_intror (or_introl eq_refl))) as D2. cbn [fst snd] in D', D2.
          rewrite (st_o _ _ _ _ _ S3), (st_o _ _ _ _ _ S2), (st_o _ _ _ _ _ S1) by lia. reflexivity. }
        split; [ outs | exists ((a, s + sh) :: r); split; [ cbn [fl]; split; [ assumption | split; [ assumption | apply (Fl1 _ _ Fr); congruence ] ] | split; [ | exact Hd1 ] ] ].
        assert (W : wfc ((a, s) :: (a + s, sh) :: lv ++ r)) by (refine (wfc_perm _ _ _ HW); pm). apply wfc_join in W. refine (wfc_perm _ _ _ W). pm.
      - clear E3 B3 A3. get. put. nm S1. put. nm S2. unfold Post, retQ. evs. fold F.
        match type of S2 with _ = Some ?mm => destruct (reb _ mm lv [] [(a, s)] ((h, sh) :: r) (pa + 8) eq_refl ltac:(refine (wfc_perm _ _ _ HW); pm) HL') as (_ & Hd1 & Fl1) end.
        { intros x _ D Q. pose proof (Q _ (or_introl eq_refl)) as D'. cbn [fst snd] in D'. rewrite (st_o _ _ _ _ _ S2), (st_o _ _ _ _ _ S1) by lia. reflexivity. }
        split; [ outs | exists ((a, s) :: (h, sh) :: r); split; [ | split; [ refine (wfc_perm _ _ _ HW); pm | exact Hd1 ] ] ].
        cbn [fl]. split; [ assumption | split; [ assumption | ] ]. refine (Fl1 (pa + 8) a (conj Fz (conj Fs Fr)) _). congruence. }
    (* the walk to the chunk c the freed one goes after *)
    refine (wp_mid ge empty_env _ _ (fun o L m1 => o = Out_normal /\ m1 = m /\ exists l1 c sc l2 y, (h, sh) :: r = l1 ++ (c, sc) :: l2 /\ seg m (pa + 8) l1 y /\
      ld m y (ptr c) /\ ld m (c + 4) (Vint (Int.repr sc)) /\ fl m c l2 /\ fnd L ME._freeList = Some (ptr c) /\ fnd L ME._block = Some (ptr a)) _ _ _ _ _).
    { apply (wp_loop _ _ (fun L m1 => m1 = m /\ exists l1 c sc l2 y, (h, sh) :: r = l1 ++ (c, sc) :: l2 /\ seg m (pa + 8) l1 y /\
        ld m y (ptr c) /\ ld m (c + 4) (Vint (Int.repr sc)) /\ fl m c l2 /\ fnd L ME._freeList = Some (ptr c) /\ fnd L ME._block = Some (ptr a))).
      { split; [ reflexivity | ]. exists [], h, sh, r, (pa + 8). split; [ reflexivity | split; [ reflexivity | split; [ exact Fz | split; [ exact Fs | split; [ exact Fr | split; fd ] ] ] ] ]. }
      intros L m1 (-> & l1 & c & sc & l2 & y & Eq & Sg & Fc & Fcs & Fl2 & F1 & F2).
      apply (wp_weak _ _ _ _ _ [(ME._freeList, ptr c); (ME._block, ptr a)]); [ apply fnd_all; repeat constructor; assumption | ]. clear L F1 F2.
      assert (Rc : rng (c, sc)) by (apply (proj1 (Forall_forall _ _) (proj1 HW)); right; apply in_or_app; right; rewrite Eq; apply in_or_app; right; left; reflexivity). unfold rng in Rc. cbn [fst snd] in Rc.
      pose proof (fl_hd _ _ _ Fl2) as Hc. get. apply wp_ife. intros le3 v3 bb A3 E3 B3. rv.
      destruct l2 as [ | (d, sd) l2 ]; cbn [hdv] in *.
      { pose proof (nul_i _ _ _ _ _ _ _ _ (or_intror eq_refl) E3 B3) as X; cbn in X; subst bb. apply wp_break. evs. split; [ reflexivity | split; [ reflexivity | ] ].
        exists l1, c, sc, [], y. split; [ exact Eq | split; [ exact Sg | split; [ exact Fc | split; [ exact Fcs | split; [ exact Fl2 | split; fd ] ] ] ] ]. }
      pose proof (nul_p _ _ _ _ _ _ _ _ _ (or_intror eq_refl) E3 B3) as X; cbn in X; subst bb. apply wp_skip. evs. clear E3 B3 A3.
      sq. apply wp_if_any; [ get; sq; apply wp_set_any; intros vt; evs | sq; apply wp_set_any; intros vt; evs ].
      all: apply wp_if_any; [ apply wp_break; evs; split; [ reflexivity | split; [ reflexivity | ] ];
          exists l1, c, sc, ((d, sd) :: l2), y; split; [ exact Eq | split; [ exact Sg | split; [ exact Fc | split; [ exact Fcs | split; [ exact Fl2 | split; fd ] ] ] ] ]
        | apply wp_skip; evs; get; apply wp_skip; evs; split; [ reflexivity | ];
          destruct Fl2 as (G1 & G2 & G3); exists (l1 ++ [(c, sc)]), d, sd, l2, c; split; [ rewrite <- app_assoc; exact Eq | split; [ exact (seg_snoc _ _ _ _ _ _ Sg Fc Fcs) | split; [ exact G1 | split; [ exact G2 | split; [ exact G3 | split; fd ] ] ] ] ] ]. }
    intros o L m1 (-> & -> & l1 & c & sc & l2 & y & Eq & Sg & Fc & Fcs & Fl2 & F1 & F2). rewrite Eq in *. clear Eq Fz Fs Fr Hn1 Rh Dh Hh.
    apply (wp_weak _ _ _ _ _ [(ME._freeList, ptr c); (ME._block, ptr a)]); [ apply fnd_all; repeat constructor; assumption | ]. clear L F1 F2.
    assert (Icc : In (c, sc) (lv ++ l1 ++ (c, sc) :: l2)) by (rewrite !in_app_iff; cbn; auto).
    destruct (wfc_in _ _ (c, sc) HW Icc) as (_ & Rc & Dc). unfold rng, dsj in Rc, Dc. cbn [fst snd] in Rc, Dc.
    assert (Wc : wfc ((c, sc) :: (a, s) :: lv ++ l1 ++ l2)) by (refine (wfc_perm _ _ _ HW); pm).
    pose proof (seg_rng _ _ _ Sg (proj1 (proj1 (wfc_app l1 _ (proj2 (wfc_app lv _ (wfc_tl _ _ HW))))))) as Ry.
    pose proof (sep _ _ _ _ _ _ Sg HW ltac:(intros q I; rewrite !in_app_iff; auto)) as Sa.
    pose proof (sep _ _ _ _ _ _ Sg Wc ltac:(intros q I; right; rewrite !in_app_iff; auto)) as Sc.
    pose proof (fl_hd _ _ _ Fl2) as Hc.
    refine (wp_mid ge empty_env _ _ (fun o L m1 => o = Out_normal /\ exists k1 b sb k2, fnd L ME._block = Some (ptr b) /\ OUT m m1 /\ PST m1 (k1 ++ (b, sb) :: k2) lv) _ _ _ _ _).
    { get. apply wp_ife. intros le3 v3 bb A3 E3 B3. rv. un. destruct bb.
      - assert (X : a = c + sc) by (eapply peq_p; [ | | exact E3 | exact B3 | reflexivity ]; lia). subst a. clear E3 B3 A3.
        get. get. put. intros v7 E7. apply u_add in E7. subst v7. rewrite add_u. uc. nm S1. apply wp_set; [ exact Hcs | ]. evs.
        split; [ reflexivity | ]. exists l1, c, (sc + s), l2. split; [ fd | split; [ outs | ] ].
        match type of S1 with _ = Some ?mm => destruct (reb _ mm lv l1 [(c, sc); (c + sc, s)] l2 y Sg ltac:(refine (wfc_perm _ _ _ HW); pm) HL') as (Sg1 & Hd1 & Fl1) end.
        { intros x _ D Q. pose proof (Q _ (or_introl eq_refl)) as D'. cbn [fst snd] in D'. apply (st_o _ _ _ _ _ S1). lia. }
        split; [ apply fl_app; exists y; split; [ exact Sg1 | cbn [fl]; split; [ assumption | split; [ assumption | apply (Fl1 _ _ Fl2); congruence ] ] ] | split; [ | exact Hd1 ] ].
        apply wfc_join in Wc. refine (wfc_perm _ _ _ Wc). pm.
      - clear E3 B3 A3. get. put. apply cst_hd. nm S1. put. nm S2.
        split; [ reflexivity | ]. exists (l1 ++ [(c, sc)]), a, s, l2. split; [ fd | split; [ outs | ] ].
        match type of S2 with _ = Some ?mm => destruct (reb _ mm lv (l1 ++ [(c, sc)]) [(a, s)] l2 c (seg_snoc _ _ _ _ _ _ Sg Fc Fcs) ltac:(refine (wfc_perm _ _ _ HW); pm) HL') as (Sg1 & Hd1 & Fl1) end.
        { intros x _ D Q. pose proof (Q _ (or_introl eq_refl)) as D'. cbn [fst snd] in D'. rewrite (st_o _ _ _ _ _ S2), (st_o _ _ _ _ _ S1) by lia. reflexivity. }
        split; [ apply fl_app; exists c; split; [ exact Sg1 | cbn [fl]; split; [ assumption | split; [ assumption | apply (Fl1 _ _ Fl2); congruence ] ] ] | split; [ refine (wfc_perm _ _ _ HW); pm | exact Hd1 ] ]. }
    clear - Hr Hcs Hcm HL' F. intros o L m1 (-> & l1 & b & sb & l2 & F1 & O1 & HF & HW & HL).
    apply (wp_weak _ _ _ _ _ [(ME._block, ptr b)]); [ apply fnd_all; repeat constructor; assumption | ]. clear L F1.
    assert (Icc : wfc ((b, sb) :: lv ++ l1 ++ l2)) by (refine (wfc_perm _ _ _ HW); pm).
    pose proof (proj1 (Forall_forall _ _) (proj1 Icc) _ (or_introl eq_refl)) as Rb. unfold rng in Rb. cbn [fst snd] in Rb.
    assert (Dn : F m1) by (split; [ exact O1 | exists (l1 ++ (b, sb) :: l2); split; [ exact HF | split; assumption ] ]).
    apply fl_app in HF as (y & Sg & Fz & Fs & Fr). pose proof (fl_hd _ _ _ Fr) as Hn1. get. destruct l2 as [ | (d, sd) l2 ]; cbn [hdv] in *.
    { apply wp_ife. intros le3 v3 bb A3 E3 B3. rv. pose proof (nul_i _ _ _ _ _ _ _ _ (or_intror eq_refl) E3 B3) as X; cbn in X; subst bb.
      apply wp_set; [ exact Hcs | ]. evs. stp. evs. apply wp_skip. unfold Post, retQ. evs. exact Dn. }
    pose proof (sep _ _ _ _ _ _ Sg Icc ltac:(intros q I; rewrite !in_app_iff; auto)) as Sb.
    destruct (wfc_in _ _ (d, sd) Icc ltac:(rewrite !in_app_iff; cbn; auto)) as (_ & Rd & Dd). unfold rng, dsj in Rd, Dd. cbn [fst snd] in Rd, Dd.
    apply wp_ife. intros le3 v3 bb A3 E3 B3. rv. pose proof (nul_p _ _ _ _ _ _ _ _ _ (or_intror eq_refl) E3 B3) as X; cbn in X; subst bb. clear E3 B3 A3.
    destruct Fr as (Fd & Fds & Fr). pose proof (fl_hd _ _ _ Fr) as Hn2.
    get. get. apply wp_sete. intros le5 v5 A5 E5. rv. try un. evs. apply wp_ife. intros le4 v4 bb A4 E4 B4. rv. destruct bb; [ | stp; evs; unfold Post, retQ; evs; exact Dn ].
    match goal with C : sem_cast _ tint tbool _ = Some _ |- _ => assert (X : d = b + sb) by (eapply peq_b; [ | | eassumption | exact C | exact B4 | reflexivity ]; lia) end. subst d.
    get. get. get. put. intros v7 E7. apply u_add in E7. subst v7. rewrite add_u. uc. nm S1. get. get. put. apply cst_hd. nm S2.
    unfold Post, retQ. evs. fold F. match type of S2 with _ = Some ?mm => destruct (reb _ mm lv l1 [(b, sb); (b + sb, sd)] l2 y Sg ltac:(refine (wfc_perm _ _ _ HW); pm) HL) as (Sg1 & Hd1 & Fl1) end.
    { intros x9 _ D Q. pose proof (Q _ (or_introl eq_refl)) as D'. cbn [fst snd] in D'. rewrite (st_o _ _ _ _ _ S2), (st_o _ _ _ _ _ S1) by lia. reflexivity. }
    split; [ eapply OUT_tr; [ exact O1 | outs ] | exists (l1 ++ (b, sb + sd) :: l2) ].
    split; [ apply fl_app; exists y; split; [ exact Sg1 | cbn [fl]; split; [ assumption | split; [ assumption | apply (Fl1 _ _ Fr); congruence ] ] ] | split; [ | exact Hd1 ] ].
    assert (W : wfc ((b, sb) :: (b + sb, sd) :: lv ++ l1 ++ l2)) by (refine (wfc_perm _ _ _ HW); pm). apply wfc_join in W. refine (wfc_perm _ _ _ W). pm.
  Qed.
End POOL.

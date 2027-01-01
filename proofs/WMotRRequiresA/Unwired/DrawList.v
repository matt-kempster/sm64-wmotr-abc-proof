(* ======================================================================= *)
(* DrawList.v (unwired, docs/drawing-plan.md step 7) -- the master lists:     *)
(* geo_append_display_list and geo_process_master_list from their bodies.     *)
(*   ML     the drawing heap's header, and gCurGraphNodeMasterList: NULL, or   *)
(*          a master-list node where each layer's head is NULL or its tail is  *)
(*          a list node in the heap                                            *)
(*   JC c   ML while gCurGraphNodeMasterList holds c.  The walk runs twice:    *)
(*          first with c a node, where geo_process_master_list does nothing;   *)
(*          then with c NULL, where it uses the first                          *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require rendering_graph_node memory.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs Require MtxfBody.
From SM64.Proofs.WMotRRequiresA Require PollFlank FootWalk.
From SM64.Proofs.WMotRRequiresA Require Import WpKit DrawWalk DrawGraph DrawScene.
Import ListNotations.
Local Open Scope Z_scope.
Module RGN := rendering_graph_node.
Module FW := FootWalk.
Set Default Timeout 60.

(* WpKit's triples with the expressions left to the caller *)
Section CALC.
  Variable ge : genv.
  Variable e : env.
  Lemma w_set : forall x a (Q : post) L m, (forall le v, agree L le -> eval_expr ge e le m a v -> Q Out_normal (up x v L) m) -> wp ge e (Sset x a) Q L m.
  Proof. intros x a Q L m H le t le' m' out A X. inv X. eexists. split; [ apply agree_up; exact A | eapply H; eassumption ]. Qed.
  Lemma w_asg : forall l r (Q : post) L m, (forall le b o bf v2 v m', agree L le -> eval_lvalue ge e le m l b o bf -> eval_expr ge e le m r v2 ->
    sem_cast v2 (typeof r) (typeof l) m = Some v -> assign_loc ge (typeof l) m b o bf v m' -> Q Out_normal L m') -> wp ge e (Sassign l r) Q L m.
  Proof. intros l r Q L m H le t le' m' out A X. inv X. exists L. split; [ exact A | eapply H; eassumption ]. Qed.
  Lemma w_if : forall c a b (Q : post) L m, (forall le v bb, agree L le -> eval_expr ge e le m c v -> bool_val v (typeof c) m = Some bb ->
    if bb then wp ge e a Q L m else wp ge e b Q L m) -> wp ge e (Sifthenelse c a b) Q L m.
  Proof.
    intros c a b Q L m H le t le' m' out A X. inv X.
    match goal with E : eval_expr _ _ _ _ _ _, B : bool_val _ _ _ = Some ?bb, X : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      pose proof (H _ _ _ A E B) as W; destruct bb; exact (W _ _ _ _ _ A X) end.
  Qed.
  Lemma w_call : forall opt g targs tres cc al (Q : post) L m, e ! g = None ->
    (forall le vs vres m', agree L le -> eval_exprlist ge e le m al targs vs -> calls ge g vs m vres m' ->
      Q Out_normal (match opt with Some x => up x vres L | None => L end) m') ->
    wp ge e (Scall opt (Evar g (Tfunction targs tres cc)) al) Q L m.
  Proof.
    intros opt g targs tres cc al Q L m He H le t le' m' out A X. inv X.
    match goal with C : classify_fun _ = _ |- _ => cbn in C; injection C as <- <- <- end.
    exists (match opt with Some x => up x vres L | None => L end). split; [ destruct opt; [ exact (agree_up _ _ _ _ A) | exact A ] | ].
    match goal with E : eval_exprlist _ _ _ _ _ _ _ |- _ => apply (H _ _ _ _ A E) end.
    match goal with E : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv E end.
    match goal with E : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv E; [ congruence | ] end.
    match goal with E : deref_loc _ _ _ _ _ _ |- _ => inv E; cbn in *; try discriminate end.
    eexists _, _, _. eauto.
  Qed.
  Lemma w_ret : forall a (Q : post) L m, (forall le v, agree L le -> eval_expr ge e le m a v -> Q (Out_return (Some (v, typeof a))) L m) -> wp ge e (Sreturn (Some a)) Q L m.
  Proof. intros a Q L m H le t le' m' out A X. inv X. exists L. split; [ exact A | eapply H; eassumption ]. Qed.
  Lemma e_tmp : forall L le m x ty v w, agree L le -> eval_expr ge e le m (Etempvar x ty) v -> fnd L x = Some w -> v = w.
  Proof. intros L le m x ty v w A E F. apply A in F. inv E; [ congruence | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ]. Qed.
  Lemma e_int : forall le m i ty v, eval_expr ge e le m (Econst_int i ty) v -> v = Vint i.
  Proof. intros le m i ty v E. inv E; [ reflexivity | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ]. Qed.
  Lemma e_glv : forall le m g ty b o bf, e ! g = None -> eval_lvalue ge e le m (Evar g ty) b o bf -> Genv.find_symbol ge g = Some b /\ o = Ptrofs.zero /\ bf = Full.
  Proof. intros le m g ty b o bf N E. inv E; [ congruence | auto ]. Qed.
  Lemma e_gl : forall le m g ty v ch, e ! g = None -> access_mode ty = By_value ch -> eval_expr ge e le m (Evar g ty) v ->
    exists b, Genv.find_symbol ge g = Some b /\ Mem.load ch m b 0 = Some v.
  Proof.
    intros le m g ty v ch N A E. inv E. match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (e_glv _ _ _ _ _ _ _ N L) as (S & -> & ->) end.
    exists loc. split; [ exact S | ]. match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; cbn [typeof] in *; try congruence end.
    match goal with X : access_mode ty = By_value ?c |- _ => assert (c = ch) by congruence; subst c end. assumption.
  Qed.
  Lemma e_bin : forall le m op a b ty v, eval_expr ge e le m (Ebinop op a b ty) v -> exists v1 v2, eval_expr ge e le m a v1 /\ eval_expr ge e le m b v2 /\
    sem_binary_operation ge op v1 (typeof a) v2 (typeof b) m = Some v.
  Proof. intros le m op a b ty v E. inv E; [ eauto | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ]. Qed.
  Lemma e_cst : forall le m a ty v, eval_expr ge e le m (Ecast a ty) v -> exists v1, eval_expr ge e le m a v1 /\ sem_cast v1 (typeof a) ty m = Some v.
  Proof. intros le m a ty v E. inv E; [ eauto | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ]. Qed.
  Lemma asg : forall ty ch m b o v m', access_mode ty = By_value ch -> assign_loc ge ty m b o Full v m' -> Mem.store ch m b (Ptrofs.unsigned o) v = Some m'.
  Proof. intros ty ch m b o v m' T A. inv A; try congruence. match goal with X : access_mode _ = By_value ?c |- _ => assert (c = ch) by congruence; subst c end. assumption. Qed.
End CALC.
(* the comparison with NULL: what the taken branch says of the value *)
Lemma cmp0 : forall ge m t1 t2 w v bb (eq : bool), sem_binary_operation ge (if eq then Oeq else One) w (tptr t1) (Vint (Int.repr 0)) (tptr t2) m = Some v ->
  bool_val v tint m = Some bb -> if Bool.eqb bb eq then w = Vint Int.zero else w <> Vint Int.zero.
Proof.
  intros ge m t1 t2 w v bb eq S B.
  assert (X : exists r, Val.cmpu_bool (Mem.valid_pointer m) (if eq then Ceq else Cne) w (Vint (Int.repr 0)) = Some r /\ v = Val.of_bool r).
  { assert (Y : option_map Val.of_bool (Val.cmpu_bool (Mem.valid_pointer m) (if eq then Ceq else Cne) w (Vint (Int.repr 0))) = Some v) by (destruct eq; exact S).
    destruct (Val.cmpu_bool _ _ _ _) as [ r | ]; [ injection Y as <-; eauto | discriminate Y ]. }
  destruct X as (r & X & ->). assert (r = bb) by (destruct r; cbn in B; injection B as <-; reflexivity). subst r. clear S B.
  destruct w as [ | i | | | | b o ]; try (destruct eq; discriminate X).
  - destruct eq; cbn in X; injection X as <-; destruct (Int.eq i (Int.repr 0)) eqn:Q; cbn;
      try (apply Int.same_if_eq in Q; subst i; reflexivity); intros Y; injection Y as ->; discriminate Q.
  - assert (Y : Bool.eqb bb eq = false); [ | rewrite Y; discriminate ].
    unfold Val.cmpu_bool in X. change Archi.ptr64 with false in X. cbn iota in X. destruct (Int.eq (Int.repr 0) Int.zero && _) in X; [ | discriminate X ].
    destruct eq; cbn in X; injection X as <-; reflexivity.
Qed.

Ltac nd E := match type of E with context [at_ ?o ?d] => let r := eval vm_compute in d in change (at_ o d) with (at_ o r) in E end; change Mptr with Mint32 in E.
(* int operators and tests without unfolding them *)
Lemma ibo : forall (ge : genv) m op a b v, sem_binary_operation ge op (Vint a) tint (Vint b) tint m = Some v -> forall r, ibin op a b = Some r -> v = Vint r.
Proof. intros ge m op a b v H r I. exact (ibin_ok ge m op a b r tint tint v eq_refl eq_refl I H). Qed.
Lemma bvi : forall m i bb, bool_val (Vint i) tint m = Some bb -> bb = negb (Int.eq i Int.zero).
Proof. intros m i bb H. cbn in H. injection H as <-. reflexivity. Qed.
Lemma tbl : forall m c v, sem_cast (Vint (b2i c)) tint tbool m = Some v -> v = Vint (b2i c).
Proof. intros m [ | ] v H; cbn in H; injection H as <-; reflexivity. Qed.
Lemma padr : forall a b, Ptrofs.add (Ptrofs.repr a) (Ptrofs.repr b) = Ptrofs.repr (a + b).
Proof. intros. apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_add; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr. Qed.
Ltac io E := let F := fresh in pose proof (ibo _ _ _ _ _ _ E _ eq_refl) as F; clear E; subst.
(* a temp; a field of the struct a temp points to; the same as an lvalue *)
Ltac tm A E := eapply e_tmp in E; [ | exact A | reflexivity ]; subst.
Ltac rd H A E := eapply H in E; [ | exact A | reflexivity | reflexivity | reflexivity ]; nd E.
Ltac lvs H A E Eo := eapply H in E; [ | exact A | reflexivity | reflexivity ]; destruct E as (-> & Eo & ->); nd Eo.

Section LIST.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Variable m0 : mem.
  Variable SR : block -> Z -> Prop.
  Variable JE : mem -> Prop.
  Variable ND : block -> ptrofs -> Prop.
  (* gCurGraphNodeMasterList's block; the drawing heap: block, offset of its header, bytes after the header *)
  Variables (bc hb : block) (hlo N : Z).
  Notation HBx := (HB lp G_WG m0).
  Notation PBx := (PB lp G_PG).
  Notation Lkx := (Lk m0 ND).
  Notation Hdx := (Hd m0 ND).
  Notation Wrx := (Wr m0 ND).
  Notation tagx := (tagv m0).

  Definition Mn (b : block) (i : Z) : Prop := exists o, ND b o /\ tagx b o 4 /\ at_ o 0 + 20 <= i < at_ o 0 + 84.
  Definition Hp (b : block) (i : Z) : Prop := b = hb /\ hlo <= i < hlo + 16 + N.
  Definition Ms (b : block) (i : Z) : Prop := b = bc \/ Mn b i \/ Hp b i.
  Record Lists : Prop := {
    l_cur : Genv.find_symbol ge RGN._gCurGraphNodeMasterList = Some bc;
    l_rng : 0 <= hlo /\ 0 <= N <= 2 ^ 30 /\ hlo + 16 + N < Ptrofs.modulus;
    l_ms : forall b i, Ms b i -> Mem.valid_block m0 b /\ ~ HBx b /\ ~ PBx b /\ SR b i /\ ~ Lkx b i /\ ~ Hdx b i /\ ~ Wrx b i;
    l_g : forall gb i, Genv.find_symbol ge RGN._gDisplayListHeap = Some gb -> 0 <= i < 4 -> ~ HBx gb /\ ~ PBx gb /\ ~ Ms gb i /\ ~ Wrx gb i;
    l_fit : forall b o, ND b o -> tagx b o 4 -> at_ o 0 + 84 <= Ptrofs.modulus;
    l_bc : hb <> bc /\ forall i, ~ Mn bc i;
    l_sep : forall b i, Mn b i -> ~ Hp b i }.
  Hypothesis HL : Lists.

  (* a list node in the heap *)
  Definition HN (v : val) : Prop := exists z, v = Vptr hb (Ptrofs.repr z) /\ hlo + 16 <= z /\ z + 12 <= hlo + 16 + N.
  Definition Lst (m : mem) (b : block) (o : ptrofs) (l : Z) : Prop :=
    Mem.load Mint32 m b (at_ o 0 + 20 + 4 * l) = Some (Vint Int.zero) \/ forall w, Mem.load Mint32 m b (at_ o 0 + 52 + 4 * l) = Some w -> HN w.
  Definition Heap (m : mem) (u : Z) : Prop := 0 <= u <= N /\ Mem.load Mint32 m hb (hlo + 12) = Some (Vptr hb (Ptrofs.repr (hlo + 16 + u))) /\
    Mem.load Mint32 m hb (hlo + 4) = Some (Vint (Int.repr u)) /\ Mem.load Mint32 m hb hlo = Some (Vint (Int.repr N)).
  Record ML (m : mem) : Prop := {
    ml_nb : Ple (Mem.nextblock m0) (Mem.nextblock m);
    ml_g : forall gb, Genv.find_symbol ge RGN._gDisplayListHeap = Some gb -> Mem.load Mint32 m gb 0 = Some (Vptr hb (Ptrofs.repr hlo));
    ml_p : exists u, Heap m u;
    ml_c : forall v, Mem.load Mint32 m bc 0 = Some v -> v = Vint Int.zero \/
      exists b o, v = Vptr b o /\ ND b o /\ tagx b o 4 /\ forall l, 0 <= l < 8 -> Lst m b o l }.
  Definition JC (c : option val) (m : mem) : Prop := ML m /\ JE m /\ Mem.load Mint32 m bc 0 = c.

  Lemma ms_v : forall m b i, Ple (Mem.nextblock m0) (Mem.nextblock m) -> Ms b i -> Mem.valid_block m b.
  Proof. intros m b i P M. apply (Plt_Ple_trans _ _ _ (proj1 (l_ms HL _ _ M)) P). Qed.
  Lemma bc_ms : forall i, Ms bc i. Proof. intros i. left. reflexivity. Qed.
  Lemma mn_ms : forall b o i, ND b o -> tagx b o 4 -> at_ o 0 + 20 <= i < at_ o 0 + 84 -> Mn b i.
  Proof. intros b o i A B C. exists o. auto. Qed.
  (* a change off the three regions keeps ML *)
  Lemma ml_keep : forall (P : block -> Z -> Prop) m m', Mem.unchanged_on P m m' -> (forall b i, Ms b i -> P b i) ->
    (forall gb i, Genv.find_symbol ge RGN._gDisplayListHeap = Some gb -> 0 <= i < 4 -> P gb i) -> ML m -> ML m' /\ Mem.load Mint32 m' bc 0 = Mem.load Mint32 m bc 0.
  Proof.
    intros P m m' U HP Hg [ A B (u & Hu & C1 & C2 & C3) D ].
    assert (K : forall b z, (forall i, z <= i < z + 4 -> Ms b i) -> Mem.load Mint32 m' b z = Mem.load Mint32 m b z).
    { intros b z X. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ exact (ms_v _ _ z A (X z ltac:(lia))) | intros i Hi; exact (HP _ _ (X i Hi)) ]. }
    assert (Kc : Mem.load Mint32 m' bc 0 = Mem.load Mint32 m bc 0) by (apply K; intros; apply bc_ms).
    split; [ | exact Kc ]. constructor.
    - exact (Ple_trans _ _ _ A (Mem.unchanged_on_nextblock _ _ _ U)).
    - intros gb S. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ intros i Hi; exact (Hg _ _ S Hi) | exact (B _ S) ].
    - exists u. split; [ exact Hu | ]. rewrite !K by (intros i Hi; right; right; split; [ reflexivity | lia ]). auto.
    - intros v L. rewrite Kc in L. destruct (D v L) as [ Z | (b & o & E & Nd & T & X) ]; [ left; exact Z | right ].
      exists b, o. split; [ exact E | split; [ exact Nd | split; [ exact T | ] ] ]. intros l Hl. unfold Lst.
      rewrite !K by (intros i Hi; right; left; exists o; split; [ exact Nd | split; [ exact T | lia ] ]). exact (X l Hl).
  Qed.
  Hypothesis Hje : forall m m', Mem.unchanged_on (fun b i => R lp G_WG G_PG m0 b i /\ ~ Wrx b i /\ ~ Ms b i) m m' -> JE m -> JE m'.
  Lemma jc_keep : forall c m m', Mem.unchanged_on (fun b i => R lp G_WG G_PG m0 b i /\ ~ Wrx b i) m m' -> JC c m -> JC c m'.
  Proof.
    intros c m m' U (A & B & C).
    destruct (ml_keep _ _ _ U) as (A' & C'); [ | | exact A | ].
    - intros b i M. destruct (l_ms HL _ _ M) as (_ & X & Y & _ & _ & _ & Z). split; [ split; assumption | exact Z ].
    - intros gb i S Hi. destruct (l_g HL _ _ S Hi) as (X & Y & _ & Z). split; [ split; assumption | exact Z ].
    - split; [ exact A' | split; [ | congruence ] ]. refine (Hje _ _ _ B). eapply Mem.unchanged_on_implies; [ exact U | ]. intros b i (X & Y & _) _. split; assumption.
  Qed.

  Notation Invc c := (Inv lp G_WP G_PG [] m0 (JX m0 (JC c) ND)).
  Notation RGc c := (RG lp G_WP G_WG G_PG m0 SR (JC c) ND).
  Variable CB : list (Z * ident).
  Hypothesis HG : Graph lp G_WG G_PG CB m0 SR ND.
  Hypothesis Hglob : forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m0 b.
  (* what a step leaves alone whatever JC says *)
  Definition K0 (m m' : mem) : Prop := Mem.unchanged_on (Q lp G_WG G_PG m0 SR) m m' /\ TH m0 ND m m'.
  Lemma k0_trans : forall a b c, K0 a b -> K0 b c -> K0 a c.
  Proof.
    intros a b c (U1 & T1) (U2 & T2). split; [ exact (Mem.unchanged_on_trans _ _ _ _ U1 U2) | ].
    intros x o Nx T. exact (two_step _ _ _ _ (T1 x o Nx T) (T2 x o Nx T)).
  Qed.
  Lemma rg_k0 : forall c m m', RGc c m m' -> Invc c m' /\ K0 m m'.
  Proof. intros c m m' ((I & U) & T). split; [ exact I | split; assumption ]. Qed.
  Lemma k0_rg : forall c m m', Invc c m' -> K0 m m' -> RGc c m m'.
  Proof. intros c m m' I (U & T). split; [ split; assumption | exact T ]. Qed.
  Lemma ms_step : forall c c' m m', Invc c m -> Mem.unchanged_on (fun b i => ~ Ms b i) m m' -> ML m' -> Mem.load Mint32 m' bc 0 = c' -> Invc c' m' /\ K0 m m'.
  Proof.
    intros c c' m m' I U M C. destruct (i_jx _ _ _ _ _ _ _ I) as (L & (H1 & H2) & _ & J & _).
    assert (V : forall b, Mem.valid_block m0 b -> Mem.valid_block m b) by (intros b V; exact (Plt_Ple_trans _ _ _ V (i_nb _ _ _ _ _ _ _ I))).
    assert (Kh : forall b lo ch, (forall i, lo <= i < lo + size_chunk ch -> Hdx b i) -> Mem.load ch m' b lo = Mem.load ch m b lo).
    { intros b lo ch D. pose proof (size_chunk_pos ch). apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
      - apply V. apply (g_lk _ _ _ _ _ _ _ HG b lo). right. apply D. lia.
      - intros i Hi X. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (l_ms HL _ _ X)))))) (D i Hi)). }
    split; [ constructor | split ].
    - exact (ml_nb _ M).
    - intros g b G S. destruct (i_pg _ _ _ _ _ _ _ I g b G S) as (v & Lv & Sv). exists v. split; [ | exact Sv ].
      apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact Lv ]. intros i _ X. apply (proj1 (proj2 (proj2 (l_ms HL _ _ X)))). exists g. split; assumption.
    - intros g b v [].
    - split; [ | split; [ split | split; [ exact M | split; [ | exact C ] ] ] ].
      + apply (Mem.unchanged_on_trans _ _ _ _ L). eapply Mem.unchanged_on_implies; [ exact U | ]. intros b i K _ X. exact (proj1 (proj2 (proj2 (proj2 (proj2 (l_ms HL _ _ X))))) K).
      + intros b o v Nd T Lv. rewrite Kh in Lv; [ exact (H1 b o v Nd T Lv) | ]. intros i Hi. exists o. split; [ exact Nd | left; split; [ exact T | exact Hi ] ].
      + intros b o z i Nd Z T Lv. rewrite Kh in Lv; [ exact (H2 b o z i Nd Z T Lv) | ]. intros j Hj. exists o. split; [ exact Nd | right; split; [ exists z; split; assumption | exact Hj ] ].
      + refine (Hje _ _ _ J). eapply Mem.unchanged_on_implies; [ exact U | intros b i (_ & _ & X) _; exact X ].
    - eapply Mem.unchanged_on_implies; [ exact U | ]. intros b i (_ & _ & X) _ Y. exact (X (proj1 (proj2 (proj2 (proj2 (l_ms HL _ _ Y)))))).
    - intros b o Nd T. left. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
      + apply V. apply (g_wr _ _ _ _ _ _ _ HG b (at_ o O_THR)). left. exists o. split; [ exact Nd | split; [ exact T | lia ] ].
      + intros i Hi X. apply (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (l_ms HL _ _ X))))))). left. exists o. split; [ exact Nd | split; [ exact T | exact Hi ] ].
  Qed.

  (* field offsets *)
  Hypothesis Hcs : forall id co, (prog_comp_env RGN.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Lemma Hfo : forall St f z co d bf, In (St, f, z) G_FO -> (genv_cenv ge) ! St = Some co -> field_offset (genv_cenv ge) f (co_members co) = OK (d, bf) -> d = z /\ bf = Full.
  Proof.
    intros St f z co d bf In1 C D. pose proof G_FO_ok as K. rewrite forallb_forall in K. specialize (K _ In1). cbn [fst snd] in K.
    pose proof (WpKit.fo1_lift _ _ _ _ _ _ K Hcs C) as X. rewrite X in D. injection D as <- <-. split; reflexivity.
  Qed.
  Lemma hat : forall d, 0 <= d <= 16 -> at_ (Ptrofs.repr hlo) d = hlo + d.
  Proof.
    intros d Hd. destruct (l_rng HL) as (A & B & C). unfold at_, Ptrofs.add. rewrite !Ptrofs.unsigned_repr; unfold Ptrofs.max_unsigned; change Ptrofs.modulus with 4294967296 in *; rewrite ?Ptrofs.unsigned_repr; unfold Ptrofs.max_unsigned; change Ptrofs.modulus with 4294967296; lia.
  Qed.
  Lemma zat : forall z d, 0 <= z -> 0 <= d -> z + d < Ptrofs.modulus -> at_ (Ptrofs.repr z) d = z + d.
  Proof.
    intros z d A B C. unfold at_, Ptrofs.add. change Ptrofs.modulus with 4294967296 in *.
    rewrite (Ptrofs.unsigned_repr z), (Ptrofs.unsigned_repr d) by (unfold Ptrofs.max_unsigned; change Ptrofs.modulus with 4294967296; lia).
    apply Ptrofs.unsigned_repr. unfold Ptrofs.max_unsigned. change Ptrofs.modulus with 4294967296. lia.
  Qed.
  (* field d of the struct temp x points to *)
  Lemma flv : forall e L le m a x d b o bl w bf, agree L le -> npath G_FO a = Some (x, d) -> fnd L x = Some (Vptr b o) -> eval_lvalue ge e le m a bl w bf ->
    bl = b /\ Ptrofs.unsigned w = at_ o d /\ bf = Full.
  Proof.
    intros e L le m a x d b o bl w bf A P F E. destruct (npath_ok lp G_FO Hfo e le m a x d bl w bf P E) as (-> & o' & X & ->).
    rewrite (A _ _ F) in X. injection X as <- <-. auto.
  Qed.
  Lemma frd : forall e L le m a x d b o v ch, agree L le -> npath G_FO a = Some (x, d) -> access_mode (typeof a) = By_value ch -> fnd L x = Some (Vptr b o) ->
    eval_expr ge e le m a v -> Mem.load ch m b (at_ o d) = Some v.
  Proof.
    intros e L le m a x d b o v ch A P Am F E. inv E; cbn [npath] in P; try discriminate P.
    match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (flv _ _ _ _ _ _ _ _ _ _ _ _ A P F X) as (-> & W & ->) end. rewrite <- W.
    match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; try congruence end.
    match goal with X : access_mode _ = By_value ?c |- _ => assert (c = ch) by congruence; subst c end. assumption.
  Qed.
  (* the lists are only reached through a pointer: a field of anything else is stuck *)
  Lemma fptr : forall e L le m a x d v bl w bf, agree L le -> npath G_FO a = Some (x, d) -> fnd L x = Some v -> eval_lvalue ge e le m a bl w bf -> exists b o, v = Vptr b o.
  Proof.
    intros e L le m a x d v bl w bf A P F E. destruct (npath_ok lp G_FO Hfo e le m a x d bl w bf P E) as (-> & o' & X & ->).
    rewrite (A _ _ F) in X. injection X as ->. eauto.
  Qed.
  (* element l of an array of 8 pointers at path d of x *)
  Lemma arr : forall e L le m a T t0 x d b o y ty i bl w bf, agree L le -> npath G_FO a = Some (x, d) -> typeof a = tarray (tptr T) 8 -> fnd L x = Some (Vptr b o) ->
    sint ty = true -> fnd L y = Some (Vint i) -> eval_lvalue ge e le m (Ederef (Ebinop Oadd a (Etempvar y ty) (tptr (tptr T))) t0) bl w bf ->
    bl = b /\ Ptrofs.unsigned w = at_ o (d + 4 * Int.signed i) /\ bf = Full.
  Proof.
    intros e L le m a T t0 x d b o y ty i bl w bf A P Ta F St Fy E. inv E.
    match goal with X : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => apply e_bin in X as (v1 & v2 & E1 & E2 & Op) end.
    apply (e_tmp _ _ _ _ _ _ _ _ _ A E2) in Fy. subst v2.
    destruct v1 as [ | iu | | | | bu ou ]; try (rewrite Ta in Op; destruct ty as [ | [] [] ? | | | | | | | ]; cbn in Op; discriminate).
    destruct (ref_ok lp G_FO e le m _ _ _ _ _ P ltac:(rewrite Ta; left; reflexivity) E1) as (bf' & X).
    destruct (npath_ok lp G_FO Hfo e le m a x d bu ou bf' P X) as (_ & o' & X' & ->). rewrite (A _ _ F) in X'. injection X' as <- <-.
    rewrite Ta in Op. assert (Y : Vptr b (Ptrofs.add (Ptrofs.add o (Ptrofs.repr d)) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints i))) = Vptr bl w)
      by (destruct ty as [ | [] [] ? | | | | | | | ]; try discriminate St; cbn in Op; injection Op as <- <-; reflexivity).
    injection Y as <- <-. split; [ reflexivity | split; [ | reflexivity ] ]. unfold at_. rewrite <- add_at. do 2 f_equal.
    unfold Ptrofs.of_ints, Ptrofs.mul. apply Ptrofs.eqm_samerepr.
    change (Ptrofs.eqm (Ptrofs.unsigned (Ptrofs.repr 4) * Ptrofs.unsigned (Ptrofs.repr (Int.signed i))) (4 * Int.signed i)).
    apply Ptrofs.eqm_mult; apply Ptrofs.eqm_sym; apply Ptrofs.eqm_unsigned_repr.
  Qed.

  Lemma alloc_ok : forall m t m' v u, Heap m u ->
    eval_funcall function_entry2 ge m (Internal memory.f_alloc_only_pool_alloc) [Vptr hb (Ptrofs.repr hlo); Vint (Int.repr 12)] t m' v ->
    (v = Vint Int.zero /\ m' = m) \/
    (u + 12 <= N /\ v = Vptr hb (Ptrofs.repr (hlo + 16 + u)) /\ exists m1, Mem.store Mint32 m hb (hlo + 12) (Vptr hb (Ptrofs.repr (hlo + 16 + u + 12))) = Some m1 /\
      Mem.store Mint32 m1 hb (hlo + 4) (Vint (Int.repr (u + 12))) = Some m').
  Proof.
    intros m t m' v u (Hu & H1 & H2 & H3) E. destruct (l_rng HL) as (Rh & Rn & Rm). change Ptrofs.modulus with 4294967296 in Rm. change (2 ^ 30) with 1073741824 in Rn.
    pattern v, m'. match goal with |- ?Q v m' => refine (fn_wp ge memory.f_alloc_only_pool_alloc _ m t m' v Q eq_refl E _) end. clear E.
    unfold memory.f_alloc_only_pool_alloc. cbn [fn_body fn_params fn_return].
    apply wp_seq, w_set. intros le0 v0 _ E0. apply e_cst in E0 as (v0' & E0 & C0). apply e_int in E0. subst v0'. cbn in C0. injection C0 as <-. apply wp_seq, w_set. intros le1 v1 A1 E1.
    assert (v1 = Vint (Int.repr 12)) as ->.
    { apply e_bin in E1 as (a & b & Ea & Eb & Op). apply e_bin in Ea as (a1 & a2 & Ea1 & Ea2 & Op1). eapply e_tmp in Ea1; [ | exact A1 | reflexivity ]. subst a1.
      apply e_int in Ea2. subst a2. io Op1. inv Eb; [ | match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X end ].
      match goal with X : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply e_int in X; subst end.
      match goal with X : sem_unary_operation _ _ _ _ = Some _ |- _ => cbn in X; injection X as <- end.
      exact (ibo _ _ _ _ _ _ Op _ eq_refl). }
    clear A1 E1 le0 le1. apply wp_seq, wp_seq, w_if. intros le w bb A Ec B. apply e_bin in Ec as (a & b & Ea & Eb & Op).
    eapply e_tmp in Ea; [ | exact A | reflexivity ]. apply e_int in Eb. subst a b. io Op. cbn [typeof] in B. apply bvi in B. rewrite b2i_eq in B. subst bb. change (negb (negb (Int.lt (Int.repr 0) (Int.repr 12)))) with true. cbv iota. clear A le.
    apply wp_seq, w_set. intros le x A Ex. rd frd A Ex. rewrite hat, H2 in Ex by lia. injection Ex as <-.
    apply wp_seq, w_set. intros le' x A' Ex. rd frd A' Ex. rewrite hat, Z.add_0_r, H3 in Ex by lia. injection Ex as <-.
    clear A A' le le'. apply w_set. intros le x A Ex. apply e_cst in Ex as (y & Ey & C). apply e_bin in Ey as (a & b & Ea & Eb & Op). apply e_bin in Ea as (a1 & a2 & Ea1 & Ea2 & Op1).
    eapply e_tmp in Ea1; [ | exact A | reflexivity ]. eapply e_tmp in Ea2; [ | exact A | reflexivity ]. eapply e_tmp in Eb; [ | exact A | reflexivity ]. subst a1 a2 b.
    io Op1. rewrite add_repr in Op. io Op. cbn [typeof] in C. apply tbl in C. subst x. clear A le.
    apply w_if. intros le z bb A Ez B. eapply e_tmp in Ez; [ | exact A | reflexivity ]. subst z.
    assert (bb = (u + 12 <=? N)).
    { cbn [typeof] in B. apply bvi in B. rewrite b2i_eq, negb_involutive in B. subst bb. assert (Lt : Int.lt (Int.repr N) (Int.repr (u + 12)) = negb (u + 12 <=? N)).
      { unfold Int.lt. rewrite !Int.signed_repr by num. destruct (zlt N (u + 12)); destruct (Z.leb_spec (u + 12) N); try lia; reflexivity. }
      rewrite Lt. apply negb_involutive. }
    subst bb. clear B A le. destruct (Z.leb_spec (u + 12) N) as [ Le | Gt ].
    - apply wp_seq, w_set. intros le y A Ey. rd frd A Ey. rewrite hat, H1 in Ey by lia. injection Ey as <-. clear A le.
      apply wp_seq, wp_seq, w_set. intros le y A Ey. rd frd A Ey. rewrite hat, H1 in Ey by lia. injection Ey as <-. clear A le.
      apply w_asg. intros le b o bf v2 w m1 A El Er C St. lvs flv A El Eo.
      eapply asg in St; [ | reflexivity ]. rewrite Eo, hat in St by lia. clear Eo.
      apply e_bin in Er as (a & b & Ea & Eb & Op). eapply e_tmp in Ea; [ | exact A | reflexivity ]. eapply e_tmp in Eb; [ | exact A | reflexivity ]. subst a b.
      cbn in Op. injection Op as <-. cbn in C. injection C as <-.
      replace (Ptrofs.add (Ptrofs.repr (hlo + 16 + u)) (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_ints (Int.repr 12)))) with (Ptrofs.repr (hlo + 16 + u + 12)) in St
        by (change (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_ints (Int.repr 12))) with (Ptrofs.repr 12); symmetry; apply padr).
      assert (H2' : Mem.load Mint32 m1 hb (hlo + 4) = Some (Vint (Int.repr u))) by (rewrite (Mem.load_store_other _ _ _ _ _ _ St); [ exact H2 | right; cbn; lia ]).
      clear A le. apply wp_seq, w_set. intros le y A Ey. rd frd A Ey. rewrite hat, H2' in Ey by lia. injection Ey as <-. clear A le.
      apply w_asg. intros le b o' bf' v2 w m2 A El Er C St2. lvs flv A El Eo.
      eapply asg in St2; [ | reflexivity ]. rewrite Eo, hat in St2 by lia. clear Eo.
      apply e_bin in Er as (a & b & Ea & Eb & Op). eapply e_tmp in Ea; [ | exact A | reflexivity ]. eapply e_tmp in Eb; [ | exact A | reflexivity ]. subst a b.
      io Op. rewrite add_repr in C. cbn in C. injection C as <-. clear A le.
      apply w_ret. intros le x A Ex. tm A Ex. cbn. right. split; [ exact Le | split; [ reflexivity | exists m1; split; assumption ] ].
    - apply wp_skip. apply w_ret. intros le x A Ex. tm A Ex. cbn. left. split; reflexivity.
  Qed.
End LIST.

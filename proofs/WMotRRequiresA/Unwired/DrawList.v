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

(* the calls still by contract *)
Definition G_LF1 : list (ident * (list cls * bool)) :=
  filter (fun p => negb (Pos.eqb (fst p) RGN._geo_append_display_list || Pos.eqb (fst p) RGN._geo_process_master_list)) G_LF0.
Lemma in_one : forall (x : ident) y l, In (x, y) G_LF0 -> filter (fun p => Pos.eqb (fst p) x) G_LF0 = [(x, l)] -> y = l.
Proof.
  intros x y l H F. assert (K : In (x, y) [(x, l)]) by (rewrite <- F; apply filter_In; split; [ exact H | apply Pos.eqb_refl ]).
  destruct K as [ K | [] ]. congruence.
Qed.
Lemma lf0_app : forall y, In (RGN._geo_append_display_list, y) G_LF0 -> y = ([CAny; CLay], false).
Proof. intros y H. apply (in_one _ _ _ H). vm_compute. reflexivity. Qed.
Lemma lf0_ml : forall y, In (RGN._geo_process_master_list, y) G_LF0 -> y = ([CTy 4], false).
Proof. intros y H. apply (in_one _ _ _ H). vm_compute. reflexivity. Qed.
Lemma sub_row : exists r, find_g RGN._geo_process_master_list_sub G_GT = Some r /\ g_pz r = Some 4.
Proof. eexists. split; vm_compute; reflexivity. Qed.
(* a straight-line statement and a temp it does not set *)
Fixpoint ns (x : ident) (s : statement) : bool :=
  match s with Sskip | Sassign _ _ => true | Sset y _ => negb (Pos.eqb x y) | Ssequence a b => ns x a && ns x b | _ => false end.
Lemma ns_ok : forall ge e x le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> ns x s = true -> le' ! x = le ! x.
Proof.
  intros ge e x le m s t le' m' out E. induction E; intros K; try discriminate K; try reflexivity; cbn [ns] in K.
  - apply PTree.gso. intros ->. rewrite Pos.eqb_refl in K. discriminate K.
  - apply andb_prop in K as (K1 & K2). rewrite IHE2, IHE1 by assumption. reflexivity.
  - apply andb_prop in K as (K1 & _). auto.
Qed.
Lemma some_inj : forall (A : Type) (x y : A), Some x = Some y -> x = y.
Proof. intros A x y H. injection H as H. exact H. Qed.
Definition hd_ (s : statement) : statement := match s with Ssequence a _ => a | _ => s end.
Definition tl_ (s : statement) : statement := match s with Ssequence _ b => b | _ => s end.
(* geo_append_display_list: the look-at commands, then the list node *)
Definition app_a : statement := Eval cbv beta iota delta [RGN.f_geo_append_display_list fn_body hd_] in hd_ (fn_body RGN.f_geo_append_display_list).
Definition app_b : statement := Eval cbv beta iota delta [RGN.f_geo_append_display_list fn_body tl_] in tl_ (fn_body RGN.f_geo_append_display_list).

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

  (* the typed globals: off the lists; what they hold is a matter of JE *)
  Hypothesis Hto : Tgo lp G_WG G_PG G_TG m0 SR ND.
  Hypothesis Hte : Tgk lp G_TG m0 JE ND.
  Hypothesis Htm : forall b i, TGc lp G_TG b i -> ~ Ms b i.
  Lemma jc_tg : forall c, Tgk lp G_TG m0 (JC c) ND.
  Proof.
    intros c g z b v m m' I S Nv St (A & B & C).
    assert (T : forall i, 0 <= i < 4 -> TGc lp G_TG b i) by (intros i Hi; exists g, z; auto).
    assert (U : Mem.unchanged_on (fun b' i => b' <> b \/ ~ 0 <= i < 4) m m').
    { eapply Mem.store_unchanged_on; [ exact St | ]. intros i Hi [ X | X ]; [ exact (X eq_refl) | exact (X Hi) ]. }
    destruct (ml_keep _ _ _ U) as (A' & C'); [ | | exact A | split; [ exact A' | split; [ exact (Hte _ _ _ _ _ _ I S Nv St B) | congruence ] ] ].
    - intros b' i M. destruct (eq_block b' b) as [ -> | Nb ]; [ right; intros Hi; exact (Htm _ _ (T i Hi) M) | left; exact Nb ].
    - intros gb i Sg _. left. intros ->. refine (Genv.global_addresses_distinct ge _ S Sg eq_refl). intros ->.
      cbn [G_TG In] in I. destruct I as [ I | [ I | [] ] ]; discriminate I.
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
  Lemma dln_size : sizeof ge (Tstruct RGN._DisplayListNode noattr) = 12.
  Proof.
    cbn [sizeof]. pose proof (WpKit.sz1_lift (prog_comp_env RGN.prog) (genv_cenv ge) RGN._DisplayListNode 12 ltac:(vm_compute; reflexivity) Hcs) as H.
    destruct (_ ! _) as [ co | ] in *; exact H.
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
      eapply (asg _ _ Mint32) in St; [ | reflexivity ]. rewrite Eo, hat in St by lia. clear Eo.
      apply e_bin in Er as (a & b & Ea & Eb & Op). eapply e_tmp in Ea; [ | exact A | reflexivity ]. eapply e_tmp in Eb; [ | exact A | reflexivity ]. subst a b.
      cbn in Op. injection Op as <-. cbn in C. injection C as <-.
      replace (Ptrofs.add (Ptrofs.repr (hlo + 16 + u)) (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_ints (Int.repr 12)))) with (Ptrofs.repr (hlo + 16 + u + 12)) in St
        by (change (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_ints (Int.repr 12))) with (Ptrofs.repr 12); symmetry; apply padr).
      assert (H2' : Mem.load Mint32 m1 hb (hlo + 4) = Some (Vint (Int.repr u))) by (rewrite (Mem.load_store_other _ _ _ _ _ _ St); [ exact H2 | right; cbn; lia ]).
      clear A le. apply wp_seq, w_set. intros le y A Ey. rd frd A Ey. rewrite hat, H2' in Ey by lia. injection Ey as <-. clear A le.
      apply w_asg. intros le b o' bf' v2 w m2 A El Er C St2. lvs flv A El Eo.
      eapply (asg _ _ Mint32) in St2; [ | reflexivity ]. rewrite Eo, hat in St2 by lia. clear Eo.
      apply e_bin in Er as (a & b & Ea & Eb & Op). eapply e_tmp in Ea; [ | exact A | reflexivity ]. eapply e_tmp in Eb; [ | exact A | reflexivity ]. subst a b.
      io Op. rewrite add_repr in C. cbn in C. injection C as <-. clear A le.
      apply w_ret. intros le x A Ex. tm A Ex. cbn. right. split; [ exact Le | split; [ reflexivity | exists m1; split; assumption ] ].
    - apply wp_skip. apply w_ret. intros le x A Ex. tm A Ex. cbn. left. split; reflexivity.
  Qed.

  Definition Zn (b : block) (i : Z) : Prop := b = hb /\ hlo + 16 <= i < hlo + 16 + N.
  Lemma store_u : forall (P : block -> Z -> Prop) ch m b z v m', Mem.store ch m b z v = Some m' -> (forall i, z <= i < z + size_chunk ch -> ~ P b i) -> Mem.unchanged_on P m m'.
  Proof. intros. eapply Mem.store_unchanged_on; eassumption. Qed.
  Lemma unch_w : forall (P P' : block -> Z -> Prop) m m', Mem.unchanged_on P m m' -> (forall b i, P' b i -> P b i) -> Mem.unchanged_on P' m m'.
  Proof. intros P P' m m' U H. eapply Mem.unchanged_on_implies; [ exact U | intros b i X _; exact (H b i X) ]. Qed.
  (* what the stores of geo_append_display_list leave: z the new node, l the layer *)
  Lemma app_fin : forall m u b o l ma mB m4 m5, ML m -> Mem.load Mint32 m bc 0 = Some (Vptr b o) -> ND b o -> tagx b o 4 -> 0 <= l < 8 ->
    Heap m u -> u + 12 <= N -> Mem.store Mint32 m hb (hlo + 12) (Vptr hb (Ptrofs.repr (hlo + 16 + u + 12))) = Some ma ->
    Mem.store Mint32 ma hb (hlo + 4) (Vint (Int.repr (u + 12))) = Some mB ->
    Mem.unchanged_on (fun b' i => ~ Zn b' i /\ ~ (b' = b /\ at_ o 0 + 20 + 4 * l <= i < at_ o 0 + 20 + 4 * l + 4)) mB m4 ->
    Mem.store Mint32 m4 b (at_ o 0 + 52 + 4 * l) (Vptr hb (Ptrofs.repr (hlo + 16 + u))) = Some m5 ->
    Mem.unchanged_on (fun b' i => ~ Ms b' i) m m5 /\ ML m5 /\ Mem.load Mint32 m5 bc 0 = Mem.load Mint32 m bc 0.
  Proof.
    intros m u b o l ma mB m4 m5 M C Nd T Hl (Hu & H1 & H2 & H3) Le S1 S2 U4 S5. destruct (l_rng HL) as (Rh & Rn & _).
    set (P5 := fun b' i => ~ Hp b' i /\ ~ (b' = b /\ at_ o 0 + 20 + 4 * l <= i < at_ o 0 + 20 + 4 * l + 4) /\ ~ (b' = b /\ at_ o 0 + 52 + 4 * l <= i < at_ o 0 + 52 + 4 * l + 4)).
    assert (U5 : Mem.unchanged_on (fun b' i => ~ (b' = b /\ at_ o 0 + 52 + 4 * l <= i < at_ o 0 + 52 + 4 * l + 4)) m4 m5)
      by (apply (store_u _ _ _ _ _ _ _ S5); intros i Hi X; apply X; split; [ reflexivity | exact Hi ]).
    assert (ZH : forall b' i, Zn b' i -> Hp b' i) by (intros b' i (-> & Hi); split; [ reflexivity | lia ]).
    assert (U : Mem.unchanged_on P5 m m5).
    { apply Mem.unchanged_on_trans with ma; [ apply (store_u _ _ _ _ _ _ _ S1); intros i Hi (X & _); apply X; split; [ reflexivity | cbn [size_chunk] in Hi; lia ] | ].
      apply Mem.unchanged_on_trans with mB; [ apply (store_u _ _ _ _ _ _ _ S2); intros i Hi (X & _); apply X; split; [ reflexivity | cbn [size_chunk] in Hi; lia ] | ].
      apply Mem.unchanged_on_trans with m4; [ apply (unch_w _ _ _ _ U4); intros b' i (X & Y & _); split; [ intros Z; exact (X (ZH _ _ Z)) | exact Y ] | ].
      apply (unch_w _ _ _ _ U5). intros b' i (_ & _ & X). exact X. }
    assert (Mnb : forall i, at_ o 0 + 20 <= i < at_ o 0 + 84 -> Mn b i) by (intros i Hi; exists o; auto).
    assert (MP : forall b' i, ~ Ms b' i -> P5 b' i).
    { intros b' i X. split; [ | split ]; intros Y; apply X; [ right; right; exact Y | destruct Y as (-> & Y); right; left; apply Mnb; lia .. ]. }
    assert (K : forall b' z, (forall i, z <= i < z + 4 -> Ms b' i /\ P5 b' i) -> Mem.load Mint32 m5 b' z = Mem.load Mint32 m b' z).
    { intros b' z X. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ exact (ms_v _ _ z (ml_nb _ M) (proj1 (X z ltac:(lia)))) | intros i Hi; exact (proj2 (X i Hi)) ]. }
    destruct (l_bc HL) as (Nbc & Nmn).
    assert (Kc : Mem.load Mint32 m5 bc 0 = Mem.load Mint32 m bc 0).
    { apply K. intros i Hi. split; [ apply bc_ms | split; [ | split ] ]; [ intros (E & _); exact (Nbc (eq_sym E)) | | ]; intros (E & X); subst b; exact (Nmn i (Mnb i ltac:(lia))). }
    (* a header cell in mB is the same in m5 *)
    assert (Hh : forall d v, 0 <= d <= 12 -> Mem.load Mint32 mB hb (hlo + d) = Some v -> Mem.load Mint32 m5 hb (hlo + d) = Some v).
    { intros d v Hd L. assert (X : forall i, hlo + d <= i < hlo + d + size_chunk Mint32 -> Hp hb i) by (intros i Hi; cbn [size_chunk] in Hi; split; [ reflexivity | lia ]).
      apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U5).
      { intros i Hi (E & Y). apply (l_sep HL b i (Mnb i ltac:(lia))). rewrite <- E. exact (X i Hi). }
      apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U4); [ | exact L ].
      intros i Hi. split; [ intros (_ & Y); cbn [size_chunk] in Hi; lia | ]. intros (E & Y). apply (l_sep HL b i (Mnb i ltac:(lia))). rewrite <- E. exact (X i Hi). }
    split; [ exact (unch_w _ _ _ _ U MP) | split; [ constructor | exact Kc ] ].
    - exact (Ple_trans _ _ _ (ml_nb _ M) (Mem.unchanged_on_nextblock _ _ _ U)).
    - intros gb Sg. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact (ml_g _ M _ Sg) ]. intros i Hi. apply MP. exact (proj1 (proj2 (proj2 (l_g HL _ _ Sg Hi)))).
    - exists (u + 12). split; [ lia | split; [ | split ] ].
      + replace (hlo + 16 + (u + 12)) with (hlo + 16 + u + 12) by lia. apply Hh; [ lia | ].
        rewrite (Mem.load_store_other _ _ _ _ _ _ S2) by (right; cbn; lia). exact (Mem.load_store_same _ _ _ _ _ _ S1).
      + apply Hh; [ lia | ]. exact (Mem.load_store_same _ _ _ _ _ _ S2).
      + replace hlo with (hlo + 0) at 1 by lia. apply Hh; [ lia | ]. rewrite Z.add_0_r, (Mem.load_store_other _ _ _ _ _ _ S2) by (right; cbn; lia).
        rewrite (Mem.load_store_other _ _ _ _ _ _ S1) by (right; cbn; lia). exact H3.
    - intros v Lv. rewrite Kc, C in Lv. injection Lv as <-. right. exists b, o. split; [ reflexivity | split; [ exact Nd | split; [ exact T | ] ] ].
      intros l' Hl'. destruct (Z.eq_dec l' l) as [ -> | Ne ].
      + right. intros w Lw. rewrite (Mem.load_store_same _ _ _ _ _ _ S5) in Lw. injection Lw as <-. exists (hlo + 16 + u). split; [ reflexivity | lia ].
      + destruct (ml_c _ M _ C) as [ X | (b1 & o1 & X & _ & _ & Y) ]; [ discriminate X | ]. injection X as <- <-. specialize (Y l' Hl'). unfold Lst in *.
        rewrite !K; [ exact Y | | ]; intros i Hi; (split; [ right; left; apply Mnb; lia | ]); (split; [ apply (l_sep HL); apply Mnb; lia | split; intros (_ & X); lia ]).
  Qed.

  Lemma arr_rd : forall e L le m a T x d b o y ty i v, agree L le -> npath G_FO a = Some (x, d) -> typeof a = tarray (tptr T) 8 -> fnd L x = Some (Vptr b o) ->
    sint ty = true -> fnd L y = Some (Vint i) -> eval_expr ge e le m (Ederef (Ebinop Oadd a (Etempvar y ty) (tptr (tptr T))) (tptr T)) v ->
    Mem.load Mint32 m b (at_ o (d + 4 * Int.signed i)) = Some v.
  Proof.
    intros e L le m a T x d b o y ty i v A P Ta F St Fy E. inv E.
    match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (arr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A P Ta F St Fy X) as (-> & W & ->) end. rewrite <- W.
    match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; cbn [typeof tptr access_mode] in *; try discriminate end.
    match goal with X : By_value _ = By_value _ |- _ => injection X as <- end. assumption.
  Qed.
  Hypothesis Hal : forall b, Genv.find_symbol ge RGN._alloc_only_pool_alloc = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal memory.f_alloc_only_pool_alloc).
  Lemma app_b_ok : forall c m dl li, Invc c m -> 0 <= Int.signed li < 8 ->
    wp ge empty_env app_b (fun _ _ m' => RGc c m m') [(RGN._displayList, dl); (RGN._layer, Vint li)] m.
  Proof.
    intros c m dl li I Hl. pose proof (i_jx _ _ _ _ _ _ _ I) as (_ & _ & M & _ & C).
    assert (Cur : forall b', Genv.find_symbol ge RGN._gCurGraphNodeMasterList = Some b' -> b' = bc) by (intros b' X; rewrite (l_cur HL) in X; congruence).
    unfold app_b. apply wp_seq, w_set. intros le v A E. eapply (e_gl _ _ _ _ _ _ _ Mint32) in E; [ | reflexivity | reflexivity ]. destruct E as (b' & Sb & L). apply Cur in Sb. subst b'.
    apply w_if. intros le' x bb A' E B. apply e_bin in E as (a & b & Ea & Eb & Op). eapply e_tmp in Ea; [ | exact A' | reflexivity ]. subst a.
    apply e_cst in Eb as (w & Eb & Cb). apply e_int in Eb. subst w. cbn in Cb. injection Cb as <-.
    pose proof (cmp0 _ _ _ _ _ _ _ false Op B) as Z. clear A A' Op B le le'.
    destruct bb; cbn in Z; [ | apply wp_skip; apply rg_refl with (CB := CB); assumption || (try exact I); try reflexivity; exact (jc_keep c) ].
    destruct (ml_c _ M _ L) as [ X | (b & o & -> & Nd & T & _) ]; [ destruct (Z X) | ]. clear Z.
    destruct (ml_p _ M) as (u & Hh). pose proof (proj1 Hh) as Hu. pose proof (l_fit HL _ _ Nd T) as Fit. destruct (l_rng HL) as (Rh & Rn & Rm). destruct (l_bc HL) as (Nbc & Nmn).
    apply wp_seq, wp_seq, wp_seq, w_set. intros le v A E. eapply (e_gl _ _ _ _ _ _ _ Mint32) in E; [ | reflexivity | reflexivity ]. destruct E as (gb & Sg & Lg).
    rewrite (ml_g _ M _ Sg) in Lg. injection Lg as <-. clear A le.
    apply w_call; [ reflexivity | ]. intros le vs v mB A E (fb & fd & t & F1 & F2 & Ev). rewrite (Hal _ F1) in F2. injection F2 as <-.
    assert (vs = [Vptr hb (Ptrofs.repr hlo); Vint (Int.repr 12)]) as ->.
    { inv E. match goal with X : eval_exprlist _ _ _ _ [_] _ _ |- _ => inv X end. match goal with X : eval_exprlist _ _ _ _ [] _ _ |- _ => inv X end.
      match goal with X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => eapply e_tmp in X; [ | exact A | reflexivity ]; subst end.
      match goal with X : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn in X; injection X as <- end. f_equal.
      match goal with X : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv X; [ | match goal with Y : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Y end ] end.
      rewrite dln_size in *. match goal with X : sem_cast _ _ _ _ = Some _ |- _ => cbn in X; injection X as <- end. reflexivity. }
    apply (alloc_ok _ _ _ _ _ Hh) in Ev. clear A le E.
    apply w_set. intros le x0 A E. eapply e_tmp in E; [ | exact A | reflexivity ]. subst x0. clear A le.
    (* a store through the new node *)
    assert (NS : forall a r fd k (Q : post) L m1, npath G_FO a = Some (RGN._listNode, k) -> access_mode (typeof a) = By_value Mint32 -> fnd L RGN._listNode = Some v ->
      0 <= k <= 8 -> fd = tt ->
      (forall m2, u + 12 <= N -> v = Vptr hb (Ptrofs.repr (hlo + 16 + u)) -> Mem.unchanged_on (fun b i => ~ Zn b i) m1 m2 -> Q Out_normal L m2) -> wp ge empty_env (Sassign a r) Q L m1).
    { intros a r fd' k Q L1 m1 P Am F Hk _ H. apply w_asg. intros le lb lo bf v2 v3 m2 A El Er Ca St.
      destruct Ev as [ (-> & _) | (Le & -> & _) ]; [ destruct (fptr _ _ _ _ _ _ _ _ _ _ _ A P F El) as (? & ? & X); discriminate X | ].
      destruct (flv _ _ _ _ _ _ _ _ _ _ _ _ A P F El) as (-> & Eo & ->). apply (asg _ _ Mint32) in St; [ | exact Am ]. rewrite Eo, zat in St by (change Ptrofs.modulus with 4294967296 in *; lia).
      apply (H m2 Le eq_refl). apply (store_u _ _ _ _ _ _ _ St). intros i Hi X. apply X. cbn [size_chunk] in Hi. split; [ reflexivity | lia ]. }
    apply wp_seq, wp_seq, w_set. intros le x1 _ _. apply wp_seq, w_set. intros le' x2 _ _.
    eapply (NS _ _ tt 0); [ reflexivity | reflexivity | reflexivity | lia | reflexivity | ]. intros m1 Le -> U1. clear le le'.
    destruct Ev as [ (X & _) | (_ & _ & ma & S1 & S2) ]; [ discriminate X | ].
    apply wp_seq. eapply (NS _ _ tt 4); [ reflexivity | reflexivity | reflexivity | lia | reflexivity | ]. intros m2 _ _ U2.
    apply wp_seq. eapply (NS _ _ tt 8); [ reflexivity | reflexivity | reflexivity | lia | reflexivity | ]. intros m3 _ _ U3. clear NS.
    pose proof (Mem.unchanged_on_trans _ _ _ _ (Mem.unchanged_on_trans _ _ _ _ U1 U2) U3) as U13. clear U1 U2 U3.
    set (l := Int.signed li) in *. set (z := hlo + 16 + u) in *.
    assert (Mnb : forall i, at_ o 0 + 20 <= i < at_ o 0 + 84 -> Mn b i) by (intros i Hi; exists o; auto).
    (* the current list is still the node *)
    set (P4 := fun b' i => ~ Zn b' i /\ ~ (b' = b /\ at_ o 0 + 20 + 4 * l <= i < at_ o 0 + 20 + 4 * l + 4)).
    assert (UB : Mem.unchanged_on (fun b' i => ~ Hp b' i) m mB).
    { apply Mem.unchanged_on_trans with ma; [ apply (store_u _ _ _ _ _ _ _ S1) | apply (store_u _ _ _ _ _ _ _ S2) ]; intros i Hi X; apply X; split; try reflexivity; cbn [size_chunk] in Hi; lia. }
    assert (U3 : Mem.unchanged_on P4 mB m3) by (apply (unch_w _ _ _ _ U13); intros b' i (X & _); exact X).
    assert (Hm : forall ch b' z' m', Mem.unchanged_on P4 mB m' -> (forall i, z' <= i < z' + size_chunk ch -> ~ Hp b' i /\ P4 b' i) -> Mem.valid_block m b' ->
      Mem.load ch m' b' z' = Mem.load ch m b' z').
    { intros ch b' z' m' U X V. refine (Mem.load_unchanged_on_1 (fun b' i => ~ Hp b' i /\ P4 b' i) _ _ _ _ _ _ V X).
      apply Mem.unchanged_on_trans with mB; [ apply (unch_w _ _ _ _ UB); tauto | apply (unch_w _ _ _ _ U); tauto ]. }
    assert (Kc : forall m', Mem.unchanged_on P4 mB m' -> Mem.load Mint32 m' bc 0 = Some (Vptr b o)).
    { intros m' U. rewrite (Hm Mint32 bc 0 m' U); [ exact L | | exact (ms_v _ _ 0 (ml_nb _ M) (bc_ms 0)) ].
      intros i Hi. split; [ intros (E & _); exact (Nbc (eq_sym E)) | split; [ intros (E & _); exact (Nbc (eq_sym E)) | ] ]. intros (E & X). subst b. exact (Nmn i (Mnb i ltac:(lia))). }
    assert (Vb : Mem.valid_block m b) by exact (ms_v _ _ _ (ml_nb _ M) (or_intror (or_introl (Mnb (at_ o 0 + 20) ltac:(lia))))).
    assert (HdE : at_ o (0 + 20 + 4 * l) = at_ o 0 + 20 + 4 * l) by (rewrite (at_fit o _ 4) by lia; lia).
    assert (TlE : at_ o (0 + 52 + 4 * l) = at_ o 0 + 52 + 4 * l) by (rewrite (at_fit o _ 4) by lia; lia).
    assert (Cg : forall L1 m' x (Q : post), Mem.unchanged_on P4 mB m' -> Q Out_normal (up x (Vptr b o) L1) m' ->
      wp ge empty_env (Sset x (Evar RGN._gCurGraphNodeMasterList (tptr (Tstruct RGN._GraphNodeMasterList noattr)))) Q L1 m').
    { intros L1 m' y0 Q U H. apply w_set. intros le v A E. eapply (e_gl _ _ _ _ _ _ _ Mint32) in E; [ | reflexivity | reflexivity ]. destruct E as (b' & Sb & Lv). apply Cur in Sb. subst b'.
      rewrite (Kc _ U) in Lv. injection Lv as <-. exact H. }
    apply wp_mid with (R := fun out L1 m4 => out = Out_normal /\ fnd L1 RGN._listNode = Some (Vptr hb (Ptrofs.repr z)) /\ fnd L1 RGN._layer = Some (Vint li) /\ Mem.unchanged_on P4 mB m4).
    - apply wp_seq, (Cg _ _ _ _ U3). apply wp_seq, w_set. intros le v7 A E. eapply arr_rd in E; [ | exact A | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity ].
      fold l in E. rewrite HdE in E. clear A le.
      assert (Hh7 : v7 <> Vint Int.zero -> forall w, Mem.load Mint32 m3 b (at_ o 0 + 52 + 4 * l) = Some w -> HN w).
      { intros X w Lw. destruct (ml_c _ M _ L) as [ Y | (b1 & o1 & Y & _ & _ & W) ]; [ discriminate Y | ]. injection Y as <- <-. specialize (W l Hl). destruct W as [ W | W ].
        - exfalso. apply X. cut (Mem.load Mint32 m3 b (at_ o 0 + 20 + 4 * l) = Some (Vint Int.zero)); [ congruence | ].
          assert (W' : Mem.load Mint32 mB b (at_ o 0 + 20 + 4 * l) = Some (Vint Int.zero))
            by (apply (Mem.load_unchanged_on _ _ _ _ _ _ _ UB); [ intros i Hi; cbn [size_chunk] in Hi; apply (l_sep HL), Mnb; lia | exact W ]).
          apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U13); [ | exact W' ]. intros i Hi (Y1 & Y2). cbn [size_chunk] in Hi. apply (l_sep HL b i (Mnb i ltac:(lia))). split; [ exact Y1 | lia ].
        - apply W. rewrite <- Lw. symmetry. apply (Hm _ _ _ _ U3); [ | exact Vb ]. intros i Hi. cbn [size_chunk] in Hi. split; [ apply (l_sep HL), Mnb; lia | ].
          split; [ intros (Y1 & Y2); apply (l_sep HL b i (Mnb i ltac:(lia))); split; [ exact Y1 | lia ] | intros (_ & Y); lia ]. }
      apply w_if. intros le x3 bb A Ec B. apply e_bin in Ec as (a & b0 & Ea & Eb & Op). eapply e_tmp in Ea; [ | exact A | reflexivity ]. subst a.
      apply e_cst in Eb as (w & Eb & Cb). apply e_int in Eb. subst w. cbn in Cb. injection Cb as <-. pose proof (cmp0 _ _ _ _ _ _ _ true Op B) as Z. clear A Op B le.
      destruct bb; cbn in Z.
      + apply wp_seq, (Cg _ _ _ _ U3). apply w_asg. intros le lb lo bf v2 v3 m4 A El Er Ca St.
        eapply arr in El; [ | exact A | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity ]. destruct El as (-> & Eo & ->). fold l in Eo. rewrite HdE in Eo.
        eapply (asg _ _ Mint32) in St; [ | reflexivity ]. rewrite Eo in St. split; [ reflexivity | split; [ reflexivity | split; [ reflexivity | ] ] ].
        apply Mem.unchanged_on_trans with m3; [ exact U3 | ]. apply (store_u _ _ _ _ _ _ _ St). intros i Hi (_ & X). apply X. split; [ reflexivity | cbn [size_chunk] in Hi; lia ].
      + apply wp_seq, (Cg _ _ _ _ U3). apply wp_seq, w_set. intros le v9 A E9. eapply arr_rd in E9; [ | exact A | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity ].
        fold l in E9. rewrite TlE in E9. destruct (Hh7 Z _ E9) as (z1 & -> & B1 & B2). clear A le.
        apply w_asg. intros le lb lo bf v2 v3 m4 A El Er Ca St. lvs flv A El Eo.
        eapply (asg _ _ Mint32) in St; [ | reflexivity ]. rewrite Eo, zat in St by (change Ptrofs.modulus with 4294967296 in *; lia).
        split; [ reflexivity | split; [ reflexivity | split; [ reflexivity | ] ] ].
        apply Mem.unchanged_on_trans with m3; [ exact U3 | ]. apply (store_u _ _ _ _ _ _ _ St). intros i Hi (X & _). apply X. split; [ reflexivity | cbn [size_chunk] in Hi; lia ].
    - intros out L1 m4 (-> & F1' & F2' & U4). apply wp_seq, (Cg _ _ _ _ U4). apply w_asg. intros le lb lo bf v2 v3 m5 A El Er Ca St.
      assert (G1 : fnd (up RGN._t'5 (Vptr b o) L1) RGN._layer = Some (Vint li)) by (rewrite fnd_up; exact F2').
      assert (G2 : fnd (up RGN._t'5 (Vptr b o) L1) RGN._listNode = Some (Vptr hb (Ptrofs.repr z))) by (rewrite fnd_up; exact F1').
      assert (G3 : fnd (up RGN._t'5 (Vptr b o) L1) RGN._t'5 = Some (Vptr b o)) by (rewrite fnd_up; reflexivity).
      eapply arr in El; [ | exact A | reflexivity | reflexivity | exact G3 | reflexivity | exact G1 ]. destruct El as (-> & Eo & ->). fold l in Eo. rewrite TlE in Eo.
      eapply (asg _ _ Mint32) in St; [ | reflexivity ]. rewrite Eo in St. apply (e_tmp _ _ _ _ _ _ _ _ _ A Er) in G2. subst v2. cbn in Ca. injection Ca as <-.
      destruct (app_fin m u b o l ma mB m4 m5 M L Nd T Hl Hh Le S1 S2 U4 St) as (U & M5 & C5).
      destruct (ms_step c c m m5 I U M5 (eq_trans C5 C)) as (I5 & K5). exact (k0_rg _ _ _ I5 K5).
  Qed.

  (* the callbacks, whatever the current list *)
  Hypothesis Hcb : forall cc z id b fd m nb no c mt t m' v, In (z, id) CB -> Genv.find_symbol ge id = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> ND nb no -> tagx nb no z -> Mem.load Mint32 m0 nb (at_ no 20) = Some (Vptr b Ptrofs.zero) ->
    c = Int.one \/ (c = Int.repr 5 /\ z = 302) -> HPv lp G_WG m0 mt -> Invc cc m ->
    eval_funcall function_entry2 ge m fd [Vint c; Vptr nb no; mt] t m' v -> RGc cc m m'.
  Theorem append_leaf : forall c m vs t m' v, Invc c m -> Forall2 (clv lp G_WG m0 ND) [CAny; CLay] vs ->
    eval_funcall function_entry2 ge m (Internal RGN.f_geo_append_display_list) vs t m' v -> RGc c m m'.
  Proof.
    intros c m vs t m' v I F E. inv F. match goal with X : Forall2 _ [CLay] _ |- _ => inv X end. match goal with X : Forall2 _ [] _ |- _ => inv X end.
    match goal with X : clv _ _ _ _ CLay _ |- _ => destruct X as (li & -> & Hl) end. match goal with X : clv _ _ _ _ CAny ?y |- _ => clear X; rename y into dl end.
    inv E. match goal with X : function_entry2 _ _ _ _ _ _ _ |- _ => destruct X as [ _ _ _ Av Bp ] end. cbn [fn_vars RGN.f_geo_append_display_list] in Av.
    match goal with X : exec_stmt ?f ?g ?e ?l ?ma _ ?tr ?l' ?mb ?o |- _ => change (exec_stmt f g e l ma (Ssequence app_a app_b) tr l' mb o) in X; rename X into Ex end.
    pose proof (FW.entry_env lp G_WG m0 _ _ _ _ Av (i_nb _ _ _ _ _ _ _ I)) as HE. inversion Av; subst; clear Av.
    match goal with X : Mem.free_list _ _ = Some _ |- _ => cbn in X; injection X as <- end.
    match type of Bp with _ = Some ?l => change (Some (PTree.set RGN._layer (Vint li) (PTree.set RGN._displayList dl (create_undef_temps (fn_temps RGN.f_geo_append_display_list)))) = Some l) in Bp end.
    apply some_inj in Bp. subst.
    match type of Ex with exec_stmt _ _ _ ?l ?ma _ _ _ _ _ => set (le0 := l) in *; rename ma into mm end.
    assert (P : ST lp G_WP G_WG m0 ND [RGN._displayList; RGN._layer] [RGN._t'1; RGN._t'2] [] RGN._displayList None 1%positive Ptrofs.zero le0).
    { constructor; [ | intros x y w X; discriminate X | intros z X; discriminate X ]. unfold FP, le0.
      apply Pt_set; [ apply Pt_set; [ | discriminate | discriminate | discriminate ] | discriminate | discriminate | discriminate ].
      assert (U : forall x w, (create_undef_temps (fn_temps RGN.f_geo_append_display_list)) ! x = Some w -> w = Vundef) by (intros x w; exact (MtxfBody.create_undef_temps_get _ _ _)).
      split; [ apply FW.undef_Pt | split; [ intros x w X; discriminate X | intros x w _ X; left; exact (U _ _ X) ] ]. }
    assert (A1 : forall t1 le1 mz out1, exec_stmt function_entry2 ge empty_env le0 mm app_a t1 le1 mz out1 -> out1 = Out_normal /\ RGc c mm mz /\
      agree [(RGN._displayList, dl); (RGN._layer, Vint li)] le1).
    { intros t1 le1 mz out1 X. split; [ exact (nb_normal lp _ _ _ _ _ _ _ _ X eq_refl) | split ].
      - apply (proj1 (run_g lp G_WP G_WG G_PG G_FO [] [] [] CB m0 SR (JC c) ND HG (fun b i X => match X with ex_intro _ _ (ex_intro _ _ (conj Y _)) => match Y with end end) (fun g z b v m m' Y => match Y with end) Hglob eq_refl eq_refl (jc_keep c) Hfo eq_refl (fun id r X => match X with end)
          (fun fid cs g b fd m vs t m' v X => match X with end) (Hcb c)) _ _ _ _ _ _ _ _ X [] _ _ [] RGN._displayList None false 1%positive Ptrofs.zero None None HE P Logic.I Logic.I
          ltac:(discriminate)) in I; [ | vm_compute; reflexivity ]. destruct I as [ R1 _ _ _ ]. refine (rge_rg _ _ _ _ _ _ _ _ None _ _ R1 _). exact Logic.I.
      - intros x w G. cbn [fnd] in G. destruct (Pos.eqb_spec x RGN._displayList) as [ -> | _ ]; [ injection G as <- | destruct (Pos.eqb_spec x RGN._layer) as [ -> | _ ]; [ injection G as <- | discriminate G ] ].
        + rewrite (ns_ok _ _ RGN._displayList _ _ _ _ _ _ _ X ltac:(vm_compute; reflexivity)). reflexivity.
        + rewrite (ns_ok _ _ RGN._layer _ _ _ _ _ _ _ X ltac:(vm_compute; reflexivity)). reflexivity. }
    inversion Ex; subst.
    - match goal with X : exec_stmt _ _ _ _ _ app_a _ _ _ _ |- _ => destruct (A1 _ _ _ _ X) as (_ & R1 & G1) end.
      match goal with X : exec_stmt _ _ _ _ _ app_b _ _ _ _ |- _ => destruct (app_b_ok c _ dl li (rg_inv _ _ _ _ _ _ _ _ _ _ R1) Hl _ _ _ _ _ G1 X) as (_ & _ & R2) end.
      exact (rg_trans _ _ _ _ _ _ _ _ _ _ _ R1 R2).
    - exfalso. match goal with X : exec_stmt _ _ _ _ _ app_a _ _ _ _ |- _ => destruct (A1 _ _ _ _ X) as (Y & _) end. contradiction.
  Qed.

  (* gCurGraphNodeMasterList and the heads written, the heap not *)
  Lemma ml_set : forall m m', ML m -> Mem.unchanged_on (fun b i => b <> bc /\ ~ Mn b i) m m' ->
    (forall v, Mem.load Mint32 m' bc 0 = Some v -> v = Vint Int.zero \/ exists b o, v = Vptr b o /\ ND b o /\ tagx b o 4 /\ forall l, 0 <= l < 8 -> Lst m' b o l) -> ML m'.
  Proof.
    intros m m' [ A B (u & Hu & C1 & C2 & C3) _ ] U D. destruct (l_rng HL) as (Rh & Rn & _).
    assert (K : forall z v, hlo <= z -> z + 4 <= hlo + 16 + N -> Mem.load Mint32 m hb z = Some v -> Mem.load Mint32 m' hb z = Some v).
    { intros z v Z1 Z2 L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact L ]. intros i Hi. cbn [size_chunk] in Hi. split; [ exact (proj1 (l_bc HL)) | ].
      intros X. apply (l_sep HL _ _ X). split; [ reflexivity | lia ]. }
    constructor; [ exact (Ple_trans _ _ _ A (Mem.unchanged_on_nextblock _ _ _ U)) | | | exact D ].
    - intros gb S. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact (B _ S) ]. intros i Hi. destruct (l_g HL _ _ S Hi) as (_ & _ & X & _).
      split; intros Y; apply X; [ left; exact Y | right; left; exact Y ].
    - exists u. split; [ exact Hu | split; [ | split ] ]; (apply K; [ lia | lia | assumption ]).
  Qed.
  Lemma set_ms : forall m m', Mem.unchanged_on (fun b i => b <> bc /\ ~ Mn b i) m m' -> Mem.unchanged_on (fun b i => ~ Ms b i) m m'.
  Proof. intros m m' U. apply (unch_w _ _ _ _ U). intros b i X. split; intros Y; apply X; [ left; exact Y | right; left; exact Y ]. Qed.

  (* the walk while the current list is a node, and the lists' own walk *)
  Definition Pc (c : option val) : Prop := c <> Some (Vint Int.zero).
  Definition WalkC : Prop := forall c m v vr m', Pc c -> Invc c m -> NDv ND v -> calls ge RGN._geo_process_node_and_siblings [v] m vr m' -> RGc c m m'.
  Definition SubC : Prop := forall c m v vr m', Pc c -> Invc c m -> clv lp G_WG m0 ND (CTy 4) v -> calls ge RGN._geo_process_master_list_sub [v] m vr m' -> RGc c m m'.
  Lemma child_nd : forall c m b o v, Invc c m -> ND b o -> Mem.load Mint32 m b (at_ o 16) = Some v -> NDv ND v.
  Proof.
    intros c m b o v I Nk L. apply (g_next _ _ _ _ _ _ _ HG b o 16 v Nk (or_intror eq_refl)).
    refine (lk_load lp G_WP G_WG G_PG CB m0 SR (JC c) ND HG m b _ Mint32 v I _ L). intros i Hi. exists o, 16, 4.
    split; [ exact Nk | split; [ left; right; right; left; reflexivity | exact Hi ] ].
  Qed.
  Theorem master_leaf : forall c m vs t m' v, (c = Some (Vint Int.zero) -> WalkC /\ SubC) -> Invc c m -> Forall2 (clv lp G_WG m0 ND) [CTy 4] vs ->
    eval_funcall function_entry2 ge m (Internal RGN.f_geo_process_master_list) vs t m' v -> RGc c m m'.
  Proof.
    intros c m vs t m' v Hw I F E. inv F. match goal with X : Forall2 _ [] _ |- _ => inv X end.
    match goal with X : clv _ _ _ _ _ _ |- _ => destruct X as (b & o & -> & Nd & T) end.
    pattern v, m'. match goal with |- ?Q v m' => refine (fn_wpv ge RGN.f_geo_process_master_list _ m t m' v Q E _) end. clear E t v.
    intros e m1 Av. pose proof (FW.entry_env lp G_WG m0 _ _ _ _ Av (i_nb _ _ _ _ _ _ _ I)) as HE.
    assert (R0 : RGc c m m1).
    { apply (rg_hb lp G_WP G_WG G_PG CB m0 SR (JC c) ND HG Hglob eq_refl (jc_keep c) _ _ I). inversion Av; subst.
      match goal with X : alloc_variables _ _ _ [] _ _ |- _ => inversion X; subst end. eapply Mem.alloc_unchanged_on; eassumption. }
    clear Av. pose proof (rg_inv _ _ _ _ _ _ _ _ _ _ R0) as I1.
    assert (Fin : forall m2 mf, RGc c m1 m2 -> Mem.free_list m2 (blocks_of_env ge e) = Some mf -> RGc c m mf).
    { intros m2 mf R Fr. apply (rg_trans _ _ _ _ _ _ _ _ _ _ _ R0). apply (rg_trans _ _ _ _ _ _ _ _ _ _ _ R).
      apply (rg_hb lp G_WP G_WG G_PG CB m0 SR (JC c) ND HG Hglob eq_refl (jc_keep c) _ _ (rg_inv _ _ _ _ _ _ _ _ _ _ R)).
      apply (PollFlank.free_env_unch ge e m2 _ _ Fr). intros x b' ty Hx z Nb. exact (Nb (proj1 HE x b' ty Hx)). }
    assert (Refl : RGc c m1 m1) by (apply (rg_hb lp G_WP G_WG G_PG CB m0 SR (JC c) ND HG Hglob eq_refl (jc_keep c) _ _ I1); apply Mem.unchanged_on_refl).
    assert (En : forall g, mem_id g [RGN._filler] = false -> e ! g = None) by exact (proj1 (proj2 HE)).
    pose proof (i_jx _ _ _ _ _ _ _ I1) as (_ & _ & M & _ & C).
    assert (Cur : forall b', Genv.find_symbol ge RGN._gCurGraphNodeMasterList = Some b' -> b' = bc) by (intros b' X; rewrite (l_cur HL) in X; congruence).
    unfold RGN.f_geo_process_master_list. cbn [fn_body fn_params fn_return fn_vars binds].
    (* entered with another list current: nothing *)
    apply wp_mid with (R := fun out L ma => out = Out_normal /\ ma = m1 /\ fnd L RGN._node = Some (Vptr b o) /\
      (fnd L RGN._t'1 = Some (Vint Int.zero) \/ c = Some (Vint Int.zero))).
    - apply wp_seq, w_set. intros le x A E. eapply (e_gl _ _ _ _ _ _ _ Mint32) in E; [ | apply En; reflexivity | reflexivity ]. destruct E as (b' & Sb & L). apply Cur in Sb. subst b'.
      apply w_if. intros le' y bb A' Ec B. apply e_bin in Ec as (a & b0 & Ea & Eb & Op). eapply e_tmp in Ea; [ | exact A' | reflexivity ]. subst a.
      apply e_cst in Eb as (w & Eb & Cb). apply e_int in Eb. subst w. cbn in Cb. injection Cb as <-. pose proof (cmp0 _ _ _ _ _ _ _ true Op B) as Z. clear A A' Op B le le'.
      destruct bb; cbn in Z.
      + subst x. apply wp_seq, w_set. intros le x1 _ _. apply w_set. intros le' x2 _ _. split; [ reflexivity | split; [ reflexivity | split; [ reflexivity | right; congruence ] ] ].
      + apply w_set. intros le x1 _ E. apply e_int in E. subst x1. split; [ reflexivity | split; [ reflexivity | split; [ reflexivity | left; reflexivity ] ] ].
    - intros out L ma (-> & -> & Gn & Gz). apply w_if. intros le y bb A Ey B.
      destruct bb; [ | apply wp_skip; exact (fun mf Fr => Fin _ _ Refl Fr) ].
      assert (Cz : c = Some (Vint Int.zero)).
      { destruct Gz as [ G | G ]; [ exfalso | exact G ]. apply (e_tmp _ _ _ _ _ _ _ _ _ A Ey) in G. subst y. cbn in B. discriminate B. }
      destruct (Hw Cz) as (Wk & Sb). clear Hw Gz Ey B A le. rewrite Cz in C.
      pose proof (l_fit HL _ _ Nd T) as Fit. destruct (l_bc HL) as (Nbc & Nmn).
      assert (Mnb : forall i, at_ o 0 + 20 <= i < at_ o 0 + 84 -> Mn b i) by (intros i Hi; exists o; auto).
      set (NV := Some (Vptr b o)). set (Ps := fun b' i => b' <> bc /\ ~ Mn b' i).
      apply wp_seq, w_asg. intros le lb lo bf v2 v3 m2 A El Er Ca St. destruct (e_glv _ _ _ _ _ _ _ _ _ (En RGN._gCurGraphNodeMasterList eq_refl) El) as (Sc & -> & ->). apply Cur in Sc. subst lb.
      apply (e_tmp _ _ _ _ _ _ _ _ _ A Er) in Gn as Ev2. subst v2. cbn in Ca. injection Ca as <-. apply (asg _ _ Mint32) in St; [ | reflexivity ]. rewrite Ptrofs.unsigned_zero in St.
      assert (U2 : Mem.unchanged_on Ps m1 m2) by (apply (store_u _ _ _ _ _ _ _ St); intros i _ (X & _); exact (X eq_refl)).
      assert (C2 : Mem.load Mint32 m2 bc 0 = NV) by exact (Mem.load_store_same _ _ _ _ _ _ St). clear A El Er St le.
      (* the heads *)
      apply wp_mid with (R := fun out L3 m3 => out = Out_normal /\ fnd L3 RGN._node = Some (Vptr b o) /\ Mem.unchanged_on Ps m1 m3 /\ Mem.load Mint32 m3 bc 0 = NV /\
        forall j, 0 <= j < 8 -> Mem.load Mint32 m3 b (at_ o 0 + 20 + 4 * j) = Some (Vint Int.zero)).
      { apply wp_seq, w_set. intros le x _ E. apply e_int in E. subst x.
        apply wp_loop with (I := fun L3 m3 => exists i, 0 <= i <= 8 /\ fnd L3 RGN._node = Some (Vptr b o) /\ fnd L3 RGN._i = Some (Vint (Int.repr i)) /\ Mem.unchanged_on Ps m1 m3 /\
          Mem.load Mint32 m3 bc 0 = NV /\ forall j, 0 <= j < i -> Mem.load Mint32 m3 b (at_ o 0 + 20 + 4 * j) = Some (Vint Int.zero)).
        { exists 0. split; [ lia | split; [ rewrite fnd_up; exact Gn | split; [ rewrite fnd_up; reflexivity | split; [ exact U2 | split; [ exact C2 | intros j Hj; lia ] ] ] ] ]. }
        intros L3 m3 (i & Hi & G1 & G2 & U3 & C3 & Z3). apply wp_seq, w_if. intros le' y' bb A Ec B. apply e_bin in Ec as (a & b0 & Ea & Eb & Op).
        apply (e_tmp _ _ _ _ _ _ _ _ _ A Ea) in G2 as X. subst a. apply e_int in Eb. subst b0. io Op. cbn [typeof] in B. apply bvi in B. rewrite b2i_eq, negb_involutive in B.
        rewrite lt_repr in B by lia. subst bb. destruct (Z.ltb_spec i 8) as [ Lt | Ge ].
        - apply wp_skip. apply w_asg. intros le4 lb lo bf v2 v3 m4 A4 El Er Ca St.
          eapply arr in El; [ | exact A4 | reflexivity | reflexivity | exact G1 | reflexivity | exact G2 ]. destruct El as (-> & Eo & ->).
          rewrite Int.signed_repr in Eo by num. rewrite (at_fit o _ 4) in Eo by lia.
          apply e_cst in Er as (w & Er & Cb). apply e_int in Er. subst w. cbn in Cb. injection Cb as <-. cbn in Ca. injection Ca as <-.
          apply (asg _ _ Mint32) in St; [ | reflexivity ]. rewrite Eo in St. replace (at_ o 0 + (0 + 20 + 4 * i)) with (at_ o 0 + 20 + 4 * i) in St by lia.
          apply w_set. intros le5 x5 A5 E5. apply e_bin in E5 as (a & b0 & Ea5 & Eb5 & Op5). apply (e_tmp _ _ _ _ _ _ _ _ _ A5 Ea5) in G2 as X. subst a. apply e_int in Eb5. subst b0. io Op5. rewrite add_repr.
          exists (i + 1). split; [ lia | split; [ rewrite fnd_up; exact G1 | split; [ rewrite fnd_up; reflexivity | split; [ | split ] ] ] ].
          + apply Mem.unchanged_on_trans with m3; [ exact U3 | ]. apply (store_u _ _ _ _ _ _ _ St). intros k Hk (_ & X). cbn [size_chunk] in Hk. apply X, Mnb. lia.
          + rewrite (Mem.load_store_other _ _ _ _ _ _ St); [ exact C3 | left ]. intros X. subst b. exact (Nmn (at_ o 0 + 20) (Mnb (at_ o 0 + 20) ltac:(lia))).
          + intros j Hj. destruct (Z.eq_dec j i) as [ -> | Ne ]; [ exact (Mem.load_store_same _ _ _ _ _ _ St) | ].
            rewrite (Mem.load_store_other _ _ _ _ _ _ St) by (right; cbn [size_chunk]; lia). apply Z3. lia.
        - apply wp_break. assert (i = 8) by lia. subst i. split; [ reflexivity | split; [ exact G1 | split; [ exact U3 | split; [ exact C3 | exact Z3 ] ] ] ]. }
      intros out L3 m3 (-> & G3 & U3 & C3 & Z3). clear U2 C2 m2.
      assert (M3 : ML m3).
      { apply (ml_set m1 m3 M U3). intros v Lv. rewrite C3 in Lv. injection Lv as <-. right. exists b, o. split; [ reflexivity | split; [ exact Nd | split; [ exact T | ] ] ].
        intros l Hl. left. exact (Z3 l Hl). }
      destruct (ms_step c NV m1 m3 I1 (set_ms _ _ U3) M3 C3) as (I3 & K3).
      assert (PN : Pc NV) by discriminate.
      apply wp_seq, wp_seq, w_set. intros le x A E. eapply frd in E; [ | exact A | reflexivity | reflexivity | exact G3 ]. nd E. pose proof (child_nd _ _ _ _ _ I3 Nd E) as Nx. clear A E le.
      apply w_call; [ apply En; reflexivity | ]. intros le vs vr m4 A E Cl.
      assert (vs = [x]) as ->.
      { inv E. match goal with X : eval_exprlist _ _ _ _ [] _ _ |- _ => inv X end. match goal with X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => eapply e_tmp in X; [ | exact A | rewrite fnd_up; reflexivity ]; subst end.
        match goal with X : sem_cast _ _ _ _ = Some _ |- _ => apply cast_pp in X; [ destruct X as (-> & _); reflexivity | reflexivity | reflexivity ] end. }
      pose proof (Wk NV m3 x vr m4 PN I3 Nx Cl) as R4. clear A E Cl le.
      apply wp_seq, w_call; [ apply En; reflexivity | ]. intros le vs vr' m5 A E Cl.
      assert (G4 : fnd (up RGN._t'2 x L3) RGN._node = Some (Vptr b o)) by (rewrite fnd_up; exact G3).
      assert (vs = [Vptr b o]) as ->.
      { inv E. match goal with X : eval_exprlist _ _ _ _ [] _ _ |- _ => inv X end. match goal with X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => eapply e_tmp in X; [ | exact A | exact G4 ]; subst end.
        match goal with X : sem_cast _ _ _ _ = Some _ |- _ => apply cast_pp in X; [ destruct X as (-> & _); reflexivity | reflexivity | reflexivity ] end. }
      pose proof (Sb NV m4 (Vptr b o) vr' m5 PN (rg_inv _ _ _ _ _ _ _ _ _ _ R4) (ex_intro _ b (ex_intro _ o (conj eq_refl (conj Nd T)))) Cl) as R5. clear A E Cl le.
      destruct (rg_k0 _ _ _ (rg_trans _ _ _ _ _ _ _ _ _ _ _ R4 R5)) as (I5 & K5).
      apply w_asg. intros le lb lo bf v2 v3 m6 A El Er Ca St. destruct (e_glv _ _ _ _ _ _ _ _ _ (En RGN._gCurGraphNodeMasterList eq_refl) El) as (Sc & -> & ->). apply Cur in Sc. subst lb.
      apply e_cst in Er as (w & Er & Cb). apply e_int in Er. subst w. cbn in Cb. injection Cb as <-. cbn in Ca. injection Ca as <-. apply (asg _ _ Mint32) in St; [ | reflexivity ]. rewrite Ptrofs.unsigned_zero in St.
      assert (U6 : Mem.unchanged_on Ps m5 m6) by (apply (store_u _ _ _ _ _ _ _ St); intros i _ (X & _); exact (X eq_refl)).
      assert (C6 : Mem.load Mint32 m6 bc 0 = Some (Vint Int.zero)) by exact (Mem.load_store_same _ _ _ _ _ _ St).
      pose proof (i_jx _ _ _ _ _ _ _ I5) as (_ & _ & M5 & _).
      assert (M6 : ML m6) by (apply (ml_set m5 m6 M5 U6); intros v Lv; rewrite C6 in Lv; injection Lv as <-; left; reflexivity).
      destruct (ms_step NV c m5 m6 I5 (set_ms _ _ U6) M6 (eq_trans C6 (eq_sym Cz))) as (I6 & K6).
      intros mf Fr. refine (Fin _ _ (k0_rg _ _ _ I6 _) Fr). exact (k0_trans _ _ _ (k0_trans _ _ _ K3 K5) K6).
  Qed.

  Hypothesis HR : Res lp.
  Hypothesis Hap : forall b, Genv.find_symbol ge RGN._geo_append_display_list = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal RGN.f_geo_append_display_list).
  Hypothesis Hml : forall b, Genv.find_symbol ge RGN._geo_process_master_list = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal RGN.f_geo_process_master_list).
  Hypothesis Hlf1 : forall c, Lf lp m0 SR (JC c) ND G_LF1.
  Definition Tab (c : option val) : Prop := forall id r m v vr m', In (id, r) G_GT -> Invc c m -> clv lp G_WG m0 ND (cls_of r) v -> calls ge id [v] m vr m' -> RGc c m m'.
  Lemma tab_c : forall c, (c = Some (Vint Int.zero) -> WalkC /\ SubC) -> Tab c.
  Proof.
    intros c Hw id r m v vr m' It I V (b & fd & t & S & F & E).
    eapply (scene_any lp CB m0 SR (JC c) ND); try eassumption; [ exact (jc_keep c) | exact (jc_tg c) | | exact (Hcb c) ].
    intros fid cs g b1 fd1 m1 vs t1 m2 v1 J S1 F1 I1 A1 E1.
    destruct (Pos.eqb_spec fid RGN._geo_append_display_list) as [ -> | N1 ].
    { assert (X : (cs, g) = ([CAny; CLay], false)) by (eapply lf0_app; exact J). injection X as -> ->. rewrite (Hap _ S1) in F1. injection F1 as <-.
      split; [ eapply append_leaf; eassumption | discriminate ]. }
    destruct (Pos.eqb_spec fid RGN._geo_process_master_list) as [ -> | N2 ].
    { assert (X : (cs, g) = ([CTy 4], false)) by (eapply lf0_ml; exact J). injection X as -> ->. rewrite (Hml _ S1) in F1. injection F1 as <-.
      split; [ eapply master_leaf; eassumption | discriminate ]. }
    eapply (Hlf1 c); try eassumption. unfold G_LF1. apply filter_In. split; [ exact J | ]. cbn [fst].
    apply Pos.eqb_neq in N1. apply Pos.eqb_neq in N2. rewrite N1, N2. reflexivity.
  Qed.
  (* the whole table, lists included *)
  Theorem tab_all : forall c, Tab c.
  Proof.
    assert (Hp1 : forall c, Pc c -> Tab c) by (intros c P; apply tab_c; intros X; destruct (P X)).
    intros c. apply tab_c. intros _. split.
    - intros c' m v vr m' P I V E. eapply (Hp1 c' P); [ left; reflexivity | exact I | exact V | exact E ].
    - intros c' m v vr m' P I V E. destruct sub_row as (r & Fr & Zr).
      refine (Hp1 c' P RGN._geo_process_master_list_sub r m v vr m' (find_g_in _ _ G_GT _ Fr) I _ E). unfold cls_of. rewrite Zr. exact V.
  Qed.
End LIST.

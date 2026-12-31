(* DrySound.v -- DryCk.ck is sound: a run of a checked function keeps Iv. *)
(* Iv: `dry' for cell 8; where the pointer cells of Mario's state, of gMarioState, of gMarioAnimsBuf and of SafeB's blocks point (MWF_real gives these *)
(* at each call of execute_mario_action); and any K that reads only the cells 20, 112, 118 of Mario's state. *)
From Coq Require Import ZArith Lia List Bool String.
From compcert Require Import Coqlib Maps Integers Floats Values AST Events Ctypes Cop Clight ClightBigstep Memory Globalenvs Linking.
From SM64.Generated Require level_update mario interaction mario_actions_moving.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit.
From SM64.Proofs Require CensusV2.
From SM64.Proofs.WMotRRequiresA Require ObjTable ObjKit SpawnNv FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.DryCk.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Definition np (v : val) : Prop := forall b o, v <> Vptr b o.
Definition DP (v : val) : Prop := exists p, v = Vint p /\ Int.and p (Int.repr 4448) = Int.zero.

Lemma cast_ptr : forall v t1 t2 m b o, sem_cast v t1 t2 m = Some (Vptr b o) -> v = Vptr b o /\ small t2 = false.
Proof.
  intros v t1 t2 m b o H. unfold sem_cast in H.
  destruct t2 as [ | [ | | | ] ? ? | ? ? | [ | ] ? | ? ? | ? ? ? | ? ? ? | ? ? | ? ? ]; destruct t1 as [ | [ | | | ] ? ? | ? ? | [ | ] ? | ? ? | ? ? ? | ? ? ? | ? ? | ? ? ];
    cbn in H; try discriminate H; destruct v; cbn in H; try discriminate H;
    repeat match type of H with context [match ?x with _ => _ end] => destruct x end; try discriminate H; injection H as <- <-; auto.
Qed.
Lemma cast32 : forall v t1 t2 m v', is32 t1 = true -> is32 t2 = true -> sem_cast v t1 t2 m = Some v' -> v' = v /\ v <> Vundef.
Proof.
  intros v t1 t2 m v' A B H. destruct t1 as [ | [ | | | ] ? ? | | | | | | | ]; try discriminate A. destruct t2 as [ | [ | | | ] ? ? | | | | | | | ]; try discriminate B.
  assert (E : sem_cast v (Tint I32 s a) (Tint I32 s0 a0) m = match v with Vint _ | Vptr _ _ => Some v | _ => None end) by (destruct v; reflexivity).
  rewrite E in H. destruct v; try discriminate H; injection H as <-; split; first [ reflexivity | discriminate ].
Qed.
Lemma opt_np : forall o, np (Val.of_optbool o).
Proof. intros [[|]|] b o; discriminate. Qed.
Lemma binarith_np : forall fi fl ff fs v1 t1 v2 t2 m v,
  (forall s a b v, fi s a b = Some v -> np v) -> (forall s a b v, fl s a b = Some v -> np v) -> (forall a b v, ff a b = Some v -> np v) -> (forall a b v, fs a b = Some v -> np v) ->
  sem_binarith fi fl ff fs v1 t1 v2 t2 m = Some v -> np v.
Proof.
  intros fi fl ff fs v1 t1 v2 t2 m v A B C D H. unfold sem_binarith in H.
  destruct (sem_cast v1 _ _ m) as [w1|]; [ | discriminate H ]. destruct (sem_cast v2 _ _ m) as [w2|]; [ | discriminate H ].
  destruct (classify_binarith t1 t2); try discriminate H; destruct w1; try discriminate H; destruct w2; try discriminate H; eauto.
Qed.
Ltac npv := intros; match goal with E : _ = Some ?v |- np ?v => repeat match type of E with context [match ?x with _ => _ end] => destruct x; try discriminate E end; try discriminate E; injection E as <-; intros ? ?; try discriminate end.
Ltac bnp H := revert H; apply binarith_np; npv.
Lemma cmp_np : forall c v1 t1 v2 t2 m v, sem_cmp c v1 t1 v2 t2 m = Some v -> np v.
Proof.
  intros c v1 t1 v2 t2 m v H. unfold sem_cmp in H.
  assert (P : forall o v, option_map Val.of_bool o = Some v -> np v) by (intros [[|]|] w E; inv E; intros ? ?; discriminate).
  destruct (classify_cmp t1 t2); unfold cmp_ptr in H;
    try (repeat match type of H with context [match ?x with _ => _ end] => destruct x; try discriminate H end; exact (P _ _ H)).
  revert H; apply binarith_np; intros; match goal with E : Some _ = Some _ |- _ => inv E end; intros ? ?; match goal with |- Val.of_bool ?b <> _ => destruct b; discriminate end.
Qed.
Lemma shift_np : forall f g v1 t1 v2 t2 v, sem_shift f g v1 t1 v2 t2 = Some v -> np v.
Proof. intros f g v1 t1 v2 t2 v H. unfold sem_shift in H. destruct (classify_shift t1 t2); npv. Qed.
Lemma un_np : forall o v1 t1 m v, sem_unary_operation o v1 t1 m = Some v -> np v.
Proof.
  intros o v1 t1 m v H. destruct o; cbn in H; unfold sem_notbool, sem_notint, sem_neg, sem_absfloat in H.
  - destruct (bool_val v1 t1 m) as [[|]|]; inv H; intros ? ?; discriminate.
  - destruct (classify_notint t1); npv.
  - destruct (classify_neg t1); npv.
  - destruct (classify_neg t1); npv.
Qed.
Lemma sub_ptr : forall ce v1 t1 v2 t2 m b o, sem_sub ce v1 t1 v2 t2 m = Some (Vptr b o) -> exists o', v1 = Vptr b o'.
Proof.
  intros ce v1 t1 v2 t2 m b o H. unfold sem_sub in H. destruct (classify_sub t1 t2);
    try (repeat match type of H with context [match ?x with _ => _ end] => destruct x; try discriminate H end; inv H; eexists; reflexivity).
  exfalso. match goal with E : sem_binarith _ _ _ _ _ _ _ _ _ = _ |- _ => assert (Np : np (Vptr b o)) by (bnp E); exact (Np b o eq_refl) end.
Qed.
Lemma add_ptr : forall ce v1 t1 v2 t2 m b o, sem_add ce v1 t1 v2 t2 m = Some (Vptr b o) -> (exists o', v1 = Vptr b o') \/ exists o', v2 = Vptr b o'.
Proof.
  intros ce v1 t1 v2 t2 m b o H. unfold sem_add in H. destruct (classify_add t1 t2); unfold sem_add_ptr_int, sem_add_ptr_long in H;
    try (repeat match type of H with context [match ?x with _ => _ end] => destruct x; try discriminate H end; inv H; first [ left; eexists; reflexivity | right; eexists; reflexivity ]).
  exfalso. match goal with E : sem_binarith _ _ _ _ _ _ _ _ _ = _ |- _ => assert (Np : np (Vptr b o)) by (bnp E); exact (Np b o eq_refl) end.
Qed.
Lemma bin_np : forall ce o v1 t1 v2 t2 m v, sem_binary_operation ce o v1 t1 v2 t2 m = Some v -> o <> Oadd -> o <> Osub -> np v.
Proof.
  intros ce o v1 t1 v2 t2 m v H A B. destruct o; try congruence; cbn in H; try exact (cmp_np _ _ _ _ _ _ _ H); try exact (shift_np _ _ _ _ _ _ _ H);
    unfold sem_mul, sem_div, sem_mod, sem_and, sem_or, sem_xor in H; bnp H.
Qed.
Lemma flat_sz : forall ce t, flat t = true -> sizeof ce t = sizeof (PTree.empty _) t.
Proof. intros ce t. induction t; cbn; intros H; try discriminate H; auto. rewrite (IHt H). reflexivity. Qed.
Lemma add_k : forall ce v1 t1 s n sg a m b o, psz t1 = Some s -> sem_add ce v1 t1 (Vint n) (Tint I32 Signed a) m = Some (Vptr b o) -> sg = Signed ->
  exists o', v1 = Vptr b o' /\ o = Ptrofs.add o' (Ptrofs.repr (s * Int.signed n)).
Proof.
  intros ce v1 t1 s n sg a m b o P H _. unfold psz in P.
  assert (Q : exists t', classify_add t1 (Tint I32 Signed a) = add_case_pi t' Signed /\ sizeof ce t' = s).
  { destruct t1; try discriminate P; destruct (flat t1) eqn:F; try discriminate P; injection P as <-; eexists; (split; [ reflexivity | exact (flat_sz ce _ F) ]). }
  destruct Q as (t' & C & Z). unfold sem_add in H. rewrite C in H. unfold sem_add_ptr_int in H. destruct v1; try discriminate H.
  all: repeat match type of H with context [if ?x then _ else _] => destruct x; try discriminate H end; try discriminate H.
  injection H as <- <-. eexists. split; [ reflexivity | ]. f_equal. rewrite Z. unfold ptrofs_of_int. unfold Ptrofs.of_ints, Ptrofs.mul.
  apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_mult; apply Ptrofs.eqm_sym; apply Ptrofs.eqm_unsigned_repr.
Qed.
Lemma andor32 : forall ce (o : binary_operation) v1 t1 v2 t2 m v, is32 t1 = true -> is32 t2 = true -> (o = Oand \/ o = Oor) -> sem_binary_operation ce o v1 t1 v2 t2 m = Some v ->
  exists a b, v1 = Vint a /\ v2 = Vint b /\ v = Vint (match o with Oand => Int.and a b | _ => Int.or a b end).
Proof.
  intros ce o v1 t1 v2 t2 m v A B O H. destruct t1 as [ | [ | | | ] s1 a1 | | | | | | | ]; try discriminate A. destruct t2 as [ | [ | | | ] s2 a2 | | | | | | | ]; try discriminate B.
  destruct O as [-> | ->]; cbn in H; unfold sem_and, sem_or, sem_binarith in H; cbn in H; destruct s1, s2; cbn in H; destruct v1; cbn in H; try discriminate H; destruct v2; cbn in H; try discriminate H;
    injection H as <-; do 2 eexists; auto.
Qed.
Lemma dryn_ok : forall n, dryn (Int.unsigned n) = true -> Int.and n (Int.repr 4448) = Int.zero.
Proof. intros n H. apply Z.eqb_eq in H. unfold Int.and. change (Int.unsigned (Int.repr 4448)) with 4448. rewrite H. reflexivity. Qed.
Lemma and_dry : forall a b p, Int.and a p = Int.zero -> Int.and (Int.and a b) p = Int.zero.
Proof. intros a b p H. rewrite (Int.and_commut a b), Int.and_assoc, H. apply Int.and_zero. Qed.
Lemma or_dry : forall a b p, Int.and a p = Int.zero -> Int.and b p = Int.zero -> Int.and (Int.or a b) p = Int.zero.
Proof. intros a b p H1 H2. rewrite Int.and_commut, Int.and_or_distrib, (Int.and_commut p a), (Int.and_commut p b), H1, H2. reflexivity. Qed.
Lemma load_np : forall ch m b z v, Mem.load ch m b z = Some v -> (exists t, access_mode t = By_value ch) -> ch <> Mint32 -> np v.
Proof.
  intros ch m b z v H (t & A) N b' o ->. apply Mem.load_result in H. 
  assert (Q : ch <> Many32 /\ ch <> Many64) by (destruct t as [ | [ | | | ] [ | ] ? | ? ? | [ | ] ? | ? ? | ? ? ? | ? ? ? | ? ? | ? ? ]; cbn in A; inv A; split; discriminate).
  destruct Q as (Q1 & Q2). symmetry in H. unfold decode_val in H. destruct (proj_bytes _); destruct ch; try discriminate H; try congruence.
  unfold Val.norm_bool in H. match type of H with (if ?c then _ else _) = _ => destruct c end; discriminate H.
Qed.

Lemma radd : forall a b, Ptrofs.add (Ptrofs.repr a) (Ptrofs.repr b) = Ptrofs.repr (a + b).
Proof. intros a b. unfold Ptrofs.add. apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_add; apply Ptrofs.eqm_sym; apply Ptrofs.eqm_unsigned_repr. Qed.
Definition CELLS : list (memory_chunk * Z) := [(Mint32, 20); (Mfloat32, 112); (Mint16signed, 118)].
Section SD.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation ge := (lp_ge lp).
Variables bm gb ab tb : block.
Variable SafeB : block -> Prop.
Hypothesis Sbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
Hypothesis Sgb : Genv.find_symbol ge mario._gMarioState = Some gb.
Hypothesis Sab : Genv.find_symbol ge mario._gMarioAnimsBuf = Some ab.
Hypothesis Stb : Genv.find_symbol ge interaction._gGlobalTimer = Some tb.
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Variable K : mem -> Prop.
Hypothesis K_st : forall m m', (forall ch z, In (ch, z) CELLS -> Mem.load ch m' bm z = Mem.load ch m bm z) -> K m -> K m'.

Definition Hb (b : block) : Prop := b <> bm /\ b <> gb /\ b <> ab /\ b <> tb.
Definition pc (a : av) (b : block) (o : ptrofs) : Prop := match a with
  | AT => True | AN | AD => False | AS => SafeB b | AH => Hb b /\ ~ SafeB b | AX => Hb b
  | AP z => b = bm /\ o = Ptrofs.repr z | AB z => b = ab /\ o = Ptrofs.repr z | AG => b = gb /\ o = Ptrofs.zero end.
Definition vc (a : av) (v : val) : Prop := (forall b o, v = Vptr b o -> pc a b o) /\ (a = AD -> v = Vundef \/ DP v).
(* what a cell may point to *)
Definition pr (b : block) (z : Z) (b' : block) (o : ptrofs) : Prop :=
  (b = gb -> z = 0 -> b' = bm /\ o = Ptrofs.zero) /\ (b = bm -> In z SROOTS -> SafeB b') /\ (SafeB b -> SafeB b') /\
  (b = bm -> z = 160 -> b' = ab /\ o = Ptrofs.zero) /\ (b = ab -> z = 8 -> SafeB b') /\ (b = tb -> z = 0 -> False).
Definition PR (m : mem) : Prop := forall b z b' o, Mem.load Mint32 m b z = Some (Vptr b' o) -> pr b z b' o.
Definition VB (m : mem) : Prop := Mem.valid_block m bm /\ Mem.valid_block m gb /\ Mem.valid_block m ab /\ Mem.valid_block m tb /\ forall b, SafeB b -> Mem.valid_block m b.
Definition dry8 (m : mem) : Prop := exists v, Mem.load Mint32 m bm 8 = Some v /\ DP v.
Definition Iv (m : mem) : Prop := VB m /\ PR m /\ dry8 m /\ K m.

Lemma sneq : forall x y b c, Genv.find_symbol ge x = Some b -> Genv.find_symbol ge y = Some c -> x <> y -> b <> c.
Proof. intros x y b c A B N. exact (Genv.global_addresses_distinct ge N A B). Qed.
Lemma sf_h : forall b, SafeB b -> Hb b.
Proof.
  intros b S. assert (Q : forall x c, Genv.find_symbol ge x = Some c -> CensusV2.mem_id x non_safeb_syms = true -> b <> c).
  { intros x c X M ->. rewrite (sbs_neg lp SafeB Hsyms x c X S) in M. discriminate M. }
  repeat split; eapply Q; try eassumption; vm_compute; reflexivity.
Qed.
Lemma d_bg : bm <> gb /\ bm <> ab /\ bm <> tb /\ gb <> ab /\ gb <> tb /\ ab <> tb.
Proof. repeat split; eapply sneq; try eassumption; discriminate. Qed.
Lemma aveq_ok : forall a b, aveq a b = true -> a = b.
Proof. intros a b H; destruct a, b; try discriminate H; try reflexivity; apply Z.eqb_eq in H; subst; reflexivity. Qed.
Lemma le_ok : forall a b v, le_av a b = true -> vc a v -> vc b v.
Proof.
  intros a b v H (P & Q). unfold le_av in H. destruct (aveq a b) eqn:E; [ apply aveq_ok in E; subst b; split; assumption | ].
  split; [ | intros ->; destruct a; try discriminate H; discriminate E ].
  intros b0 o V. specialize (P b0 o V). destruct a, b; try discriminate H; first [ exact I | exact (sf_h _ P) | exact (proj1 P) | exact P | destruct P ].
Qed.
Lemma le_rf : forall a, le_av a a = true.
Proof. intros a. unfold le_av. destruct a; cbn; rewrite ?Z.eqb_refl; reflexivity. Qed.
Lemma ptr_vc : forall a b o, pc a b o -> vc a (Vptr b o).
Proof. intros a b o P. split; [ intros b' o' E; injection E as <- <-; exact P | intros ->; destruct P ]. Qed.
Lemma jn_ptr : forall a b b0 o, pc a b0 o \/ pc b b0 o -> pc (jn a b) b0 o.
Proof.
  intros a b b0 o H. unfold jn. destruct (le_av a b) eqn:E1; [ | destruct (le_av b a) eqn:E2 ].
  - destruct H as [H | H]; [ | exact H ]. exact (proj1 (le_ok a b (Vptr b0 o) E1 (ptr_vc a b0 o H)) b0 o eq_refl).
  - destruct H as [H | H]; [ exact H | ]. exact (proj1 (le_ok b a (Vptr b0 o) E2 (ptr_vc b b0 o H)) b0 o eq_refl).
  - destruct a, b; try exact I; try discriminate E1; try discriminate E2; destruct H as [H | H]; first [ exact (sf_h _ H) | exact (proj1 H) | destruct H ].
Qed.
Lemma np_vc : forall a v, np v -> a <> AD -> vc a v.
Proof. intros a v N D. split; [ intros b o E; destruct (N b o E) | intros E; destruct (D E) ]. Qed.
Lemma asty_ok : forall v t1 t2 m v' a, sem_cast v t1 t2 m = Some v' -> vc a v -> vc (asty t2 a) v'.
Proof.
  intros v t1 t2 m v' a C (P & Q). split; [ | unfold asty; destruct (small t2); destruct a; discriminate ].
  intros b o ->. destruct (cast_ptr _ _ _ _ _ _ C) as (-> & S). unfold asty. rewrite S. specialize (P b o eq_refl). destruct a; exact P.
Qed.

Definition TT (T : tenv) (le : temp_env) : Prop := forall x v, le ! x = Some v -> vc (gt T x) v.
Definition EE (L : list ident) (e : env) : Prop := forall x, if D.memi x L then exists b t, e ! x = Some (b, t) /\ Hb b /\ ~ SafeB b else e ! x = None.
Lemma undef_vc : forall a, a <> AD -> vc a Vundef.
Proof. intros a D. apply np_vc; [ intros b o; discriminate | exact D ]. Qed.
Lemma undef_vc' : forall a, vc a Vundef.
Proof. intros a. split; [ discriminate | auto ]. Qed.

Lemma memi_in : forall x l, D.memi x l = true -> In x l.
Proof. induction l as [ | y l IH ]; cbn; intros H; [ discriminate H | ]. destruct (Pos.eqb_spec x y); [ left; auto | right; exact (IH H) ]. Qed.
Lemma in_mem : forall x l, In x l -> CensusV2.mem_id x l = true.
Proof. intros x l H. unfold CensusV2.mem_id. apply existsb_exists. exists x. split; [ exact H | apply Pos.eqb_refl ]. Qed.
Lemma stab_ok : forall x a, STAB ! x = Some a -> (a = AS /\ In x SAFE) \/ (a = AH /\ In x non_safeb_syms).
Proof.
  assert (F : forall (a : av) l (T : PTree.t av) x b, (fold_right (fun x t => PTree.set x a t) T l) ! x = Some b -> (b = a /\ In x l) \/ T ! x = Some b).
  { induction l as [ | y l IH ]; cbn [fold_right In]; intros T x b H; [ right; exact H | ]. rewrite PTree.gsspec in H. destruct (peq x y); [ injection H as <-; left; auto | ].
    destruct (IH _ _ _ H) as [(A & B) | A]; auto. }
  intros x a H. unfold STAB in H. destruct (F _ _ _ _ _ H) as [A | A]; [ left; exact A | ]. destruct (F _ _ _ _ _ A) as [B | B]; [ right; exact B | rewrite PTree.gempty in B; discriminate B ].
Qed.
Lemma gcls_ok : forall x b, Genv.find_symbol ge x = Some b -> pc (gcls x) b Ptrofs.zero.
Proof.
  intros x b S. unfold gcls.
  destruct (Pos.eqb_spec x mario._gMarioState) as [-> | N1]; [ rewrite Sgb in S; injection S as <-; split; reflexivity | ].
  destruct (Pos.eqb_spec x level_update._gMarioStates) as [-> | N2]; [ rewrite Sbm in S; injection S as <-; split; reflexivity | ].
  destruct (Pos.eqb_spec x mario._gMarioAnimsBuf) as [-> | N3]; [ rewrite Sab in S; injection S as <-; split; reflexivity | ].
  destruct (Pos.eqb_spec x interaction._gGlobalTimer) as [-> | N4]; [ exact I | ].
  assert (HB : Hb b) by (repeat split; eapply sneq; eassumption).
  destruct (STAB ! x) as [a | ] eqn:E; [ | exact HB ]. destruct (stab_ok x a E) as [(-> & Q) | (-> & Q)].
  - unfold SAFE in Q. destruct Q as [<- | Q]; [ exact (sbs_fam lp SafeB Hsyms b S) | ]. apply in_app_or in Q as [Q | Q]; apply in_mem in Q.
    + exact (sbs_ptr lp SafeB Hsyms x b Q S). + exact (sbs_bhv lp SafeB Hsyms x b Q S).
  - split; [ exact HB | ]. intros F. apply in_mem in Q. pose proof (sbs_neg lp SafeB Hsyms x b S F) as Q'. rewrite Q in Q'. discriminate Q'.
Qed.

Lemma vint_vc : forall a n, a <> AD -> vc a (Vint n).
Proof. intros a n D. apply np_vc; [ intros b o; discriminate | exact D ]. Qed.
Lemma dp_vc : forall a v, DP v -> vc a v.
Proof. intros a v D. split; [ intros b o ->; destruct D as (p & E & _); discriminate E | auto ]. Qed.
Lemma bf_vc : forall ch m b z a v, Mem.load ch m b z = Some v -> (exists t, access_mode t = By_value ch) -> ch <> Mint32 -> a <> AD -> vc a v.
Proof. intros. apply np_vc; [ eapply load_np; eassumption | assumption ]. Qed.
Lemma vcd : forall A x, vc A (Vint x) -> A = AD -> Int.and x (Int.repr 4448) = Int.zero.
Proof. intros A x (_ & D) E. destruct (D E) as [V | (p & V & Z0)]; [ discriminate V | injection V as ->; exact Z0 ]. Qed.
Lemma dint : forall x, Int.and x (Int.repr 4448) = Int.zero -> vc AD (Vint x).
Proof. intros x H. apply dp_vc. exists x. split; [ reflexivity | exact H ]. Qed.
Lemma and_vc : forall A B x y, vc A (Vint x) -> vc B (Vint y) -> vc (match A, B with AD, _ | _, AD => AD | _, _ => AN end) (Vint (Int.and x y)).
Proof.
  intros A B x y HA HB. pose proof (vcd A x HA) as DA. pose proof (vcd B y HB) as DB. clear HA HB.
  assert (N : vc AN (Vint (Int.and x y))) by (apply vint_vc; discriminate).
  assert (DX : B = AD -> vc AD (Vint (Int.and x y))) by (intros E; apply dint; rewrite (Int.and_commut x y); exact (and_dry _ _ _ (DB E))).
  assert (DY : A = AD -> vc AD (Vint (Int.and x y))) by (intros E; apply dint; exact (and_dry _ _ _ (DA E))).
  destruct A; try exact (DY eq_refl); destruct B; first [ exact N | exact (DX eq_refl) ].
Qed.
Lemma or_vc : forall A B x y, vc A (Vint x) -> vc B (Vint y) -> vc (match A, B with AD, AD => AD | _, _ => AN end) (Vint (Int.or x y)).
Proof.
  intros A B x y HA HB. pose proof (vcd A x HA) as DA. pose proof (vcd B y HB) as DB. clear HA HB.
  assert (N : vc AN (Vint (Int.or x y))) by (apply vint_vc; discriminate).
  destruct A; try exact N; destruct B; try exact N. exact (dint _ (or_dry _ _ _ (DA eq_refl) (DB eq_refl))).
Qed.
Definition plain (a : av) : bool := match a with AP _ | AB _ | AG => false | _ => true end.
(* what a location of class A holds *)
Lemma load_ok : forall m ty b o v A, Iv m -> pc A b o -> deref_loc ty m b o Full v -> vc (loadc ty A) v.
Proof.
  intros m ty b o v A (_ & PM & (w & Lw & Dw) & _) P D. unfold loadc. inv D.
  - match goal with H : access_mode ty = _ |- _ => rename H into AM end. match goal with H : Mem.loadv _ _ _ = _ |- _ => rename H into L end. rewrite AM. cbn [Mem.loadv] in L.
    assert (Q : chunk = Mint32 \/ chunk <> Mint32) by (destruct chunk; auto; right; discriminate).
    destruct Q as [-> | Q]; [ | replace (match chunk with Mint32 => _ | _ => AN end) with AN by (destruct chunk; congruence); apply np_vc; [ exact (load_np _ _ _ _ _ L (ex_intro _ ty AM) Q) | discriminate ] ].
    assert (PP : forall b' o', v = Vptr b' o' -> pr b (Ptrofs.unsigned o) b' o') by (intros b' o' ->; exact (PM _ _ _ _ L)).
    destruct A as [ z | z | | | | | | | ]; try (split; [ intros; exact I | discriminate ]); try destruct P.
    + subst b o. destruct (Z.eqb_spec z 8) as [-> | N8].
      { change (Ptrofs.unsigned (Ptrofs.repr 8)) with 8 in L. rewrite Lw in L. injection L as <-. exact (dp_vc _ _ Dw). }
      destruct (existsb (Z.eqb z) SROOTS) eqn:R.
      { apply existsb_exists in R as (y & I0 & E). apply Z.eqb_eq in E. subst y. split; [ | discriminate ]. intros b' o' E. destruct (PP b' o' E) as (_ & Q & _).
        apply (Q eq_refl). replace (Ptrofs.unsigned (Ptrofs.repr z)) with z; [ exact I0 | ].
        unfold SROOTS in I0. cbn [In] in I0. repeat (destruct I0 as [<- | I0]; [ reflexivity | ]). destruct I0. }
      destruct (Z.eqb_spec z 160) as [-> | N160]; [ | split; [ intros; exact I | discriminate ] ].
      split; [ | discriminate ]. intros b' o' E. destruct (PP b' o' E) as (_ & _ & _ & Q & _). exact (Q eq_refl eq_refl).
    + subst b o. destruct (Z.eqb_spec z 8) as [-> | N8]; [ | split; [ intros; exact I | discriminate ] ].
      split; [ | discriminate ]. intros b' o' E. destruct (PP b' o' E) as (_ & _ & _ & _ & Q & _). exact (Q eq_refl eq_refl).
    + subst b o. split; [ | discriminate ]. intros b' o' E. destruct (PP b' o' E) as (Q & _). exact (Q eq_refl eq_refl).
    + split; [ | discriminate ]. intros b' o' E. destruct (PP b' o' E) as (_ & _ & Q & _). exact (Q P).
  - match goal with H : access_mode ty = _ |- _ => rewrite H end. split; [ intros b' o' E; injection E as <- <-; exact P | intros ->; destruct P ].
  - match goal with H : access_mode ty = _ |- _ => rewrite H end. split; [ intros b' o' E; injection E as <- <-; exact P | intros ->; destruct P ].
Qed.
Lemma loadbf_ok : forall m ty b o sz sg p w v A, plain A = true -> A <> AD -> deref_loc ty m b o (Bits sz sg p w) v -> vc (loadc ty A) v.
Proof.
  intros m ty b o sz sg p w v A PA NA D. inv D. match goal with H : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv H end.
  apply vint_vc. clear - PA NA. generalize (if zlt w (bitsize_intsize sz) then Signed else sg). intros g E.
  destruct sz, g; cbn in E; try discriminate E; destruct A; try discriminate E; discriminate PA.
Qed.

Section EX.
Variables (e : env) (L : list ident) (T : tenv) (le : temp_env) (m : mem).
Hypothesis HE : EE L e.
Hypothesis HT : TT T le.
Hypothesis HI : Iv m.
Lemma fo_lk : forall sn f co p, (genv_cenv ge) ! sn = Some co -> FrameSplit.mario_fo sn f = Some p -> field_offset (genv_cenv ge) f (co_members co) = Errors.OK p.
Proof. exact (FrameSplit.lp_fo lp (linked12_LO_mario lp H12)). Qed.
Lemma fo_inv : forall sn f d, fo sn f = Some d -> FrameSplit.mario_fo sn f = Some (d, Full).
Proof.
  intros sn f d. unfold fo. generalize (FrameSplit.mario_fo sn f). intros [ [z [ | ]] | ] F; try discriminate F. injection F as ->. reflexivity.
Qed.
Lemma fo_ok : forall sn f d co dl bf, fo sn f = Some d -> (genv_cenv ge) ! sn = Some co -> field_offset (genv_cenv ge) f (co_members co) = Errors.OK (dl, bf) -> dl = d /\ bf = Full.
Proof.
  intros sn f d co dl bf F C O. pose proof (fo_lk sn f co (d, Full) C (fo_inv sn f d F)) as O'. clear F C. revert O O'. generalize (field_offset (genv_cenv ge) f (co_members co)).
  intros r -> E. injection E as -> ->. split; reflexivity.
Qed.
Lemma lv_gen : forall ty A b o bf, pc A b o -> bf = Full \/ plain A = true -> pc A b o /\ (bf = Full \/ plain A = true) /\ forall v, deref_loc ty m b o bf v -> vc (loadc ty A) v.
Proof.
  intros ty A b o bf P B. split; [ exact P | split; [ exact B | ] ]. intros v D. destruct bf; [ exact (load_ok m ty _ _ v _ HI P D) | ].
  destruct B as [B | B]; [ discriminate B | ]. refine (loadbf_ok _ _ _ _ _ _ _ _ _ _ B _ D). intros ->. exact P.
Qed.
Theorem ex_ok : (forall a v, eval_expr ge e le m a v -> vc (ae L T a) v) /\
  (forall a b o bf, eval_lvalue ge e le m a b o bf -> pc (al L T a) b o /\ (bf = Full \/ plain (al L T a) = true) /\ forall v, deref_loc (typeof a) m b o bf v -> vc (ae L T a) v).
Proof using H12 Sbm Sgb Sab Stb Hsyms HE HT HI.
  apply eval_expr_lvalue_ind; unfold ae, al.
  - intros i ty. cbn [ax fst snd]. destruct (dryn (Int.unsigned i)) eqn:D; [ apply dp_vc; exists i; split; [ reflexivity | exact (dryn_ok i D) ] | apply vint_vc; discriminate ].
  - intros. apply np_vc; [ intros ? ?; discriminate | discriminate ].
  - intros. apply np_vc; [ intros ? ?; discriminate | discriminate ].
  - intros. apply np_vc; [ intros ? ?; discriminate | discriminate ].
  - intros id ty v H. exact (HT id v H).
  - intros a ty loc ofs Lv (P & _ & _). cbn [ax fst snd]. split; [ intros b o E; injection E as <- <-; exact P | intros E; rewrite E in P; destruct P ].
  - intros op a ty v1 v H1 IH H. apply np_vc; [ exact (un_np _ _ _ _ _ H) | discriminate ].
  - intros op a1 a2 ty v1 v2 v H1 IH1 H2 IH2 H. cbn [ax fst snd].
    set (A := snd (ax L T a1)) in *. set (B := snd (ax L T a2)) in *.
    clearbody A B. assert (NN : op <> Oadd -> op <> Osub -> vc AN v) by (intros X1 X2; apply np_vc; [ exact (bin_np _ _ _ _ _ _ _ _ H X1 X2) | discriminate ]).
    destruct op; [ | | exact (NN ltac:(discriminate) ltac:(discriminate)) | exact (NN ltac:(discriminate) ltac:(discriminate)) | exact (NN ltac:(discriminate) ltac:(discriminate)) | | | exact (NN ltac:(discriminate) ltac:(discriminate)) | | exact (NN ltac:(discriminate) ltac:(discriminate)) .. ].
    + assert (G : vc (jn (blk A) (blk B)) v).
      { split; [ | intros E; exfalso; unfold jn in E; destruct A, B; cbn in E; discriminate E ]. intros b o ->. apply jn_ptr. destruct (add_ptr _ _ _ _ _ _ _ _ H) as [(o' & ->) | (o' & ->)]; [ left | right ].
        - pose proof (proj1 IH1 b o' eq_refl) as Q. destruct A; try exact I; exact Q. - pose proof (proj1 IH2 b o' eq_refl) as Q. destruct B; try exact I; exact Q. }
      destruct A as [ z | | | | | | | | ] eqn:EA; try exact G. destruct (psz (typeof a1)) as [s | ] eqn:PZ; [ | exact G ].
      destruct a2 as [ n t2 | | | | | | | | | | | | | ]; try exact G. destruct t2 as [ | [ | | | ] [ | ] at0 | | | | | | | ]; try exact G.
      inv H2; [ | match goal with X : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv X end ].
      cbn [sem_binary_operation] in H. split; [ | discriminate ]. intros b o ->.
      destruct (add_k _ _ _ _ _ Signed _ _ _ _ PZ H eq_refl) as (o' & -> & ->).
      destruct (proj1 IH1 b o' eq_refl) as (-> & ->). split; [ reflexivity | exact (radd _ _) ].
    + split; [ | destruct A; discriminate ]. intros b o ->. destruct (sub_ptr _ _ _ _ _ _ _ _ H) as (o' & ->). pose proof (proj1 IH1 b o' eq_refl) as Q. destruct A; try exact I; exact Q.
    + destruct (is32 (typeof a1) && is32 (typeof a2)) eqn:Q; [ | exact (NN ltac:(discriminate) ltac:(discriminate)) ].
      apply andb_prop in Q as (Q1 & Q2). destruct (andor32 _ _ _ _ _ _ _ _ Q1 Q2 (or_introl eq_refl) H) as (x & y & -> & -> & ->). exact (and_vc A B x y IH1 IH2).
    + destruct (is32 (typeof a1) && is32 (typeof a2)) eqn:Q; [ | exact (NN ltac:(discriminate) ltac:(discriminate)) ].
      apply andb_prop in Q as (Q1 & Q2). destruct (andor32 _ _ _ _ _ _ _ _ Q1 Q2 (or_intror eq_refl) H) as (x & y & -> & -> & ->). exact (or_vc A B x y IH1 IH2).
    + pose proof (NN ltac:(discriminate) ltac:(discriminate)) as G.
      destruct a1 as [ n t1 | | | | | | | | | | | | | ]; try exact G. destruct t1 as [ | [ | | | ] sg1 at1 | | | | | | | ]; try exact G.
      destruct a2 as [ n2 t2 | | | | | | | | | | | | | ]; try exact G. destruct t2 as [ | [ | | | ] sg2 at2 | | | | | | | ]; try exact G.
      destruct (dryn (Int.unsigned (Int.shl n n2))) eqn:Q; [ | exact G ].
      inv H1; [ | match goal with X : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv X end ]. inv H2; [ | match goal with X : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv X end ].
      assert (v = Vint (Int.shl n n2)) as -> by (destruct sg1, sg2; cbn in H; unfold sem_shl, sem_shift in H; cbn in H; destruct (Int.ltu n2 Int.iwordsize) in H; try discriminate H; injection H as <-; reflexivity).
      exact (dint _ (dryn_ok _ Q)).
  - intros a ty v1 v H1 IH H. cbn [ax fst snd]. destruct (is32 ty && is32 (typeof a)) eqn:Q; [ | exact (asty_ok _ _ _ _ _ _ H IH) ].
    apply andb_prop in Q as (Q1 & Q2). destruct (cast32 _ _ _ _ _ Q2 Q1 H) as (-> & _). exact IH.
  - intros. unfold Vptrofs. destruct Archi.ptr64; apply np_vc; first [ intros ? ?; discriminate | discriminate ].
  - intros. unfold Vptrofs. destruct Archi.ptr64; apply np_vc; first [ intros ? ?; discriminate | discriminate ].
  - intros a loc ofs bf v Lv (_ & _ & Q) D. exact (Q v D).
  - intros id b ty H. cbn [ax fst snd typeof]. pose proof (HE id) as X. destruct (D.memi id L); [ | rewrite X in H; discriminate H ]. destruct X as (b' & t & E & P). rewrite E in H. injection H as <- <-.
    split; [ exact P | split; [ auto | ] ]. intros v D. exact (load_ok m t b' _ v AH HI P D).
  - intros id b ty H S. cbn [ax fst snd typeof]. pose proof (HE id) as X. destruct (D.memi id L); [ destruct X as (b' & t & E & _); rewrite E in H; discriminate H | ].
    pose proof (gcls_ok id b S) as P. split; [ exact P | split; [ auto | ] ]. intros v D. cbn [negb andb].
    destruct (Pos.eqb_spec id interaction._gGlobalTimer) as [-> | N]; [ | exact (load_ok m ty b _ v _ HI P D) ].
    destruct (access_mode ty) as [ ch | | | ] eqn:AM; try exact (load_ok m ty b _ v _ HI P D). rewrite Stb in S. injection S as <-.
    inv D; match goal with K : access_mode ty = _ |- _ => rewrite AM in K; inv K end. match goal with K : Mem.loadv _ _ _ = _ |- _ => rename K into L0 end. cbn [Mem.loadv] in L0.
    apply np_vc; [ | discriminate ]. assert (Q : chunk = Mint32 \/ chunk <> Mint32) by (destruct chunk; auto; right; discriminate).
    destruct Q as [-> | Q]; [ | exact (load_np _ _ _ _ _ L0 (ex_intro _ ty AM) Q) ].
    intros b' o' ->. destruct (proj1 (proj2 HI) _ _ _ _ L0) as (_ & _ & _ & _ & _ & F). exact (F eq_refl eq_refl).
  - intros a ty loc ofs H (P & _). cbn [ax fst snd typeof]. specialize (P loc ofs eq_refl). split; [ exact P | split; [ auto | ] ]. intros v D. exact (load_ok m ty _ _ v _ HI P D).
  - intros a i ty loc ofs id co att dl bf H (P & _) Et C O. cbn [ax fst snd typeof]. rewrite Et. specialize (P loc ofs eq_refl).
    destruct (snd (ax L T a)) as [ z | z | | | | | | | ].
    + destruct (fo id i) as [d | ] eqn:F; [ | exact (lv_gen ty AT _ _ _ I (or_intror eq_refl)) ].
      destruct (fo_ok id i d co dl bf F C O) as (-> & ->). destruct P as (-> & ->). exact (lv_gen ty (AP (z + d)) _ _ _ (conj eq_refl (radd _ _)) (or_introl eq_refl)).
    + destruct (fo id i) as [d | ] eqn:F; [ | exact (lv_gen ty AT _ _ _ I (or_intror eq_refl)) ].
      destruct (fo_ok id i d co dl bf F C O) as (-> & ->). destruct P as (-> & ->). exact (lv_gen ty (AB (z + d)) _ _ _ (conj eq_refl (radd _ _)) (or_introl eq_refl)).
    + exact (lv_gen ty AT _ _ _ I (or_intror eq_refl)).
    + destruct P.
    + destruct P.
    + refine (lv_gen ty AS _ _ _ _ _); [ exact P | right; reflexivity ].
    + refine (lv_gen ty AH _ _ _ _ _); [ exact P | right; reflexivity ].
    + refine (lv_gen ty AX _ _ _ _ _); [ exact P | right; reflexivity ].
    + refine (lv_gen ty AT _ _ _ _ _); [ exact P | right; reflexivity ].
  - intros a i ty loc ofs id co att dl bf H (P & _) Et C O. cbn [ax fst snd typeof]. rewrite Et. specialize (P loc ofs eq_refl).
    destruct (snd (ax L T a)) as [ z | z | | | | | | | ].
    + exact (lv_gen ty AT _ _ _ I (or_intror eq_refl)).
    + exact (lv_gen ty AT _ _ _ I (or_intror eq_refl)).
    + exact (lv_gen ty AT _ _ _ I (or_intror eq_refl)).
    + destruct P.
    + destruct P.
    + refine (lv_gen ty AS _ _ _ _ _); [ exact P | right; reflexivity ].
    + refine (lv_gen ty AH _ _ _ _ _); [ exact P | right; reflexivity ].
    + refine (lv_gen ty AX _ _ _ _ _); [ exact P | right; reflexivity ].
    + refine (lv_gen ty AT _ _ _ _ _); [ exact P | right; reflexivity ].
Qed.
End EX.

(* ---- memory: stores, locals ---- *)
Definition apart (ch : memory_chunk) (b : block) (z : Z) : Prop := b <> bm \/ forall w, In w [(8,4);(20,4);(112,4);(118,2)] -> z + size_chunk ch <= fst w \/ fst w + snd w <= z.
Lemma st_keep : forall ch m b z v m' c y, Mem.store ch m b z v = Some m' -> apart ch b z -> In (c, y) ((Mint32, 8) :: CELLS) -> Mem.load c m' bm y = Mem.load c m bm y.
Proof.
  intros ch m b z v m' c y S A I0. eapply Mem.load_store_other; [ exact S | ]. destruct A as [A | A]; [ left; intros E; exact (A (eq_sym E)) | right ].
  unfold CELLS in I0. cbn [In] in I0. repeat (destruct I0 as [E | I0]; [ injection E as <- <-; cbn [size_chunk] | ]); try contradiction.
  - destruct (A (8,4) ltac:(cbn; auto)); cbn [fst snd] in *; auto.
  - destruct (A (20,4) ltac:(cbn; auto)); cbn [fst snd] in *; auto.
  - destruct (A (112,4) ltac:(cbn; auto)); cbn [fst snd] in *; auto.
  - destruct (A (118,2) ltac:(cbn; auto)); cbn [fst snd] in *; auto.
Qed.
Lemma vb_mono : forall m m', (forall b, Mem.valid_block m b -> Mem.valid_block m' b) -> VB m -> VB m'.
Proof. intros m m' H (A & B & C & D & E). repeat split; auto. Qed.
Lemma pr_store : forall ch m b z v m', Mem.store ch m b z v = Some m' -> PR m -> (forall b' o, v = Vptr b' o -> pr b z b' o) -> PR m'.
Proof.
  intros ch m b z v m' S P Q b1 z1 b' o L. destruct (Mem.load_pointer_store _ _ _ _ _ _ _ _ _ _ _ S L) as [(E & _ & -> & ->) | D]; [ exact (Q b' o E) | ].
  apply P. rewrite <- L. symmetry. eapply Mem.load_store_other; [ exact S | exact D ].
Qed.
Lemma iv_store : forall ch m b z v m', Mem.store ch m b z v = Some m' -> apart ch b z -> (forall b' o, v = Vptr b' o -> pr b z b' o) -> Iv m -> Iv m'.
Proof using K_st.
  intros ch m b z v m' S A Q (V & P & (w & L & D) & Km). split; [ | split; [ | split ] ].
  - exact (vb_mono m m' (fun b0 => Mem.store_valid_block_1 _ _ _ _ _ _ S b0) V).
  - exact (pr_store _ _ _ _ _ _ S P Q).
  - exists w. split; [ rewrite (st_keep _ _ _ _ _ _ Mint32 8 S A (or_introl eq_refl)); exact L | exact D ].
  - exact (K_st m m' (fun c y I0 => st_keep _ _ _ _ _ _ c y S A (or_intror I0)) Km).
Qed.
Lemma iv_store8 : forall m v m', Mem.store Mint32 m bm 8 v = Some m' -> DP v -> Iv m -> Iv m'.
Proof using K_st.
  intros m v m' S D (V & P & _ & Km). split; [ | split; [ | split ] ].
  - exact (vb_mono m m' (fun b0 => Mem.store_valid_block_1 _ _ _ _ _ _ S b0) V).
  - refine (pr_store _ _ _ _ _ _ S P _). intros b' o E. destruct D as (p & E' & _). rewrite E' in E. discriminate E.
  - exists v. split; [ | exact D ]. rewrite (Mem.load_store_same _ _ _ _ _ _ S). destruct D as (p & -> & _). reflexivity.
  - refine (K_st m m' _ Km). intros c y I0. eapply Mem.load_store_other; [ exact S | right ]. unfold CELLS in I0. cbn [In] in I0.
    repeat (destruct I0 as [E | I0]; [ injection E as <- <-; cbn [size_chunk]; lia | ]). contradiction.
Qed.
Lemma iv_alloc : forall m lo hi m' b, Mem.alloc m lo hi = (m', b) -> Iv m -> Iv m' /\ Hb b /\ ~ SafeB b.
Proof using K_st.
  intros m lo hi m' b A (V & P & (w & L & D) & Km). pose proof V as (V1 & V2 & V3 & V4 & V5). pose proof (Mem.fresh_block_alloc _ _ _ _ _ A) as F.
  split; [ | split; [ repeat split; intros ->; exact (F ltac:(assumption)) | intros X; exact (F (V5 b X)) ] ]. split; [ | split; [ | split ] ].
  - exact (vb_mono m m' (fun b0 => Mem.valid_block_alloc _ _ _ _ _ A b0) V).
  - intros b1 z1 b' o L1. destruct (peq b1 b) as [-> | N].
    + pose proof (Mem.load_alloc_same _ _ _ _ _ A _ _ _ L1) as E. discriminate E.
    + apply P. rewrite <- L1. symmetry. eapply Mem.load_alloc_unchanged; [ exact A | ].
      pose proof (Mem.load_valid_access _ _ _ _ _ L1) as (R & _). specialize (R z1 ltac:(cbn [size_chunk]; lia)). apply Mem.perm_valid_block in R.
      destruct (Mem.valid_block_alloc_inv _ _ _ _ _ A _ R); [ contradiction | assumption ].
  - exists w. split; [ rewrite (Mem.load_alloc_unchanged _ _ _ _ _ A Mint32 bm 8 V1); exact L | exact D ].
  - exact (K_st m m' (fun c y _ => Mem.load_alloc_unchanged _ _ _ _ _ A c bm y V1) Km).
Qed.
Lemma iv_free : forall m b lo hi m', Mem.free m b lo hi = Some m' -> b <> bm -> Iv m -> Iv m'.
Proof using K_st.
  intros m b lo hi m' F N (V & P & (w & L & D) & Km). split; [ | split; [ | split ] ].
  - exact (vb_mono m m' (fun b0 => Mem.valid_block_free_1 _ _ _ _ _ F b0) V).
  - intros b1 z1 b' o L1. exact (P _ _ _ _ (Mem.load_free_2 _ _ _ _ _ F _ _ _ _ L1)).
  - exists w. split; [ rewrite (Mem.load_free _ _ _ _ _ F Mint32 bm 8 (or_introl (fun E => N (eq_sym E)))); exact L | exact D ].
  - exact (K_st m m' (fun c y _ => Mem.load_free _ _ _ _ _ F c bm y (or_introl (fun E => N (eq_sym E)))) Km).
Qed.
Lemma iv_free_list : forall l m m', Mem.free_list m l = Some m' -> (forall b lo hi, In (b, lo, hi) l -> b <> bm) -> Iv m -> Iv m'.
Proof using K_st.
  induction l as [ | [[b lo] hi] l IH ]; intros m m' F N I0; cbn in F; [ injection F as <-; exact I0 | ].
  destruct (Mem.free m b lo hi) as [m1 | ] eqn:E; [ | discriminate F ].
  exact (IH m1 m' F (fun b1 lo1 hi1 X => N b1 lo1 hi1 (or_intror X)) (iv_free _ _ _ _ _ E (N b lo hi (or_introl eq_refl)) I0)).
Qed.
Definition okb (e : env) : Prop := forall x b t, e ! x = Some (b, t) -> Hb b /\ ~ SafeB b.
Lemma iv_vars : forall e0 m vs e m', alloc_variables ge e0 m vs e m' -> Iv m -> okb e0 -> Iv m' /\ okb e /\ forall x, D.memi x (map fst vs) = true \/ (exists p, e0 ! x = Some p) <-> exists p, e ! x = Some p.
Proof using K_st.
  intros e0 m vs e m' A. induction A as [ e m | e m id ty vars m1 b1 m2 e2 A1 A2 IH ]; intros I0 O0.
  - split; [ exact I0 | split; [ exact O0 | ] ]. intros x. cbn. split; [ intros [H | H]; [ discriminate H | exact H ] | auto ].
  - destruct (iv_alloc _ _ _ _ _ A1 I0) as (I1 & Q1). destruct (IH I1) as (I2 & O2 & X2).
    { intros x b t H. rewrite PTree.gsspec in H. destruct (peq x id); [ injection H as <- <-; exact Q1 | exact (O0 x b t H) ]. }
    split; [ exact I2 | split; [ exact O2 | ] ]. intros x. rewrite <- (X2 x). cbn [map fst D.memi]. rewrite PTree.gsspec. destruct (Pos.eqb_spec x id) as [-> | N].
    + rewrite peq_true. split; intros _; [ right; eauto | left; reflexivity ].
    + rewrite (peq_false _ _ _ _ N). cbn [orb]. tauto.
Qed.
End SD.

(* Copy of DryActSound.v with the bit of PARTICLE_FIRE added to the mask (4448 -> 6496); delete it when DryActSound.v's own mask has the bit. *)
(* FireActSound.v -- FireSound for FireActCk.ck: the mask mk of the bits that stay clear, the protected cells W and one more protected block tb2 are parameters. *)
(* Iv: `dry' for cell 8; where the pointer cells of Mario's state, of gMarioState, of gMarioAnimsBuf and of SafeB's blocks point (MWF_real gives these *)
(* at each call of execute_mario_action); and any K that reads only the cells 20, 112, 118 of Mario's state. *)
From Coq Require Import ZArith Lia List Bool String.
From compcert Require Import Coqlib Maps Integers Floats Values AST Events Ctypes Cop Clight ClightBigstep Memory Globalenvs Linking.
From SM64.Generated Require level_update mario interaction mario_actions_moving camera area.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit.
From SM64.Proofs Require CensusV2 MWFReal CameraModeBody InitMemSat.
From SM64.Proofs.WMotRRequiresA Require AudioInv LsContract ObjTable ObjKit SpawnNv FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import AnimData.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import FireActCk.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Definition np (v : val) : Prop := forall b o, v <> Vptr b o.
Definition DPm (mk : Z) (v : val) : Prop := exists p, v = Vint p /\ Int.and p (Int.repr mk) = Int.zero.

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
Lemma dryn_ok : forall n, dryn (Int.unsigned n) = true -> Int.and n (Int.repr 6496) = Int.zero.
Proof. intros n H. apply Z.eqb_eq in H. unfold Int.and. change (Int.unsigned (Int.repr 6496)) with 6496. rewrite H. reflexivity. Qed.
Lemma dryn_mk : forall mk n, mk = 6496 \/ mk = 0 -> dryn (Int.unsigned n) = true -> Int.and n (Int.repr mk) = Int.zero.
Proof. intros mk n [-> | ->] H; [ exact (dryn_ok n H) | apply Int.and_zero ]. Qed.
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
Lemma camf_eq : CAMF = ofty CAMTY.
Proof. vm_compute. reflexivity. Qed.
Lemma intf_eq : INTF = ofty INTTY.
Proof. vm_compute. reflexivity. Qed.
Lemma actf_eq : ACTF = ofty ACTTY.
Proof. vm_compute. reflexivity. Qed.
Definition CELLS (W : list (Z * Z)) : list (memory_chunk * Z) := filter (fun c => existsb (fun w => fst w =? snd c) W) [(Mint32, 20); (Mint32, 104); (Mfloat32, 112); (Mint16signed, 118)].
(* the animation buffer's target (block, offset) and the area (block, offset) *)
Record xblk := XB { xt : block; xo : ptrofs; ya : block; yo : ptrofs }.
Definition Xok (ge : genv) (SafeB : block -> Prop) (rb : block) (x : xblk) : Prop :=
  (SafeB (xt x) /\ xt x <> rb) /\ (SafeB (ya x) /\ ya x <> rb)
  /\ (xt x <> ya x \/ Ptrofs.unsigned (xo x) + BUFSZ <= Ptrofs.unsigned (Ptrofs.add (yo x) (Ptrofs.repr 36)) \/ Ptrofs.unsigned (Ptrofs.add (yo x) (Ptrofs.repr 36)) + 4 <= Ptrofs.unsigned (xo x))
  /\ Ptrofs.unsigned (xo x) + BUFSZ < Ptrofs.modulus
  /\ (forall c, Genv.find_symbol ge camera._sMarioCamState = Some c -> xt x <> c)
  /\ (forall g, Genv.find_symbol ge g = Some (ya x) -> g = area._gAreaData).
Section SD.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation ge := (lp_ge lp).
Variables bm gb ab tb rb : block.   (* rb: sTerrainSounds *)
Variable yx : xblk.
Variable SafeB : block -> Prop.
Hypothesis Sbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
Hypothesis Sgb : Genv.find_symbol ge mario._gMarioState = Some gb.
Hypothesis Sab : Genv.find_symbol ge mario._gMarioAnimsBuf = Some ab.
Hypothesis Stb : Genv.find_symbol ge interaction._gGlobalTimer = Some tb.
Hypothesis Srb : Genv.find_symbol ge mario._sTerrainSounds = Some rb.
Hypothesis Hrb : Xok ge SafeB rb yx.
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Variable mk : Z.
Hypothesis Hmk : mk = 6496 \/ mk = 0.
Variable W : list (Z * Z).
Hypothesis HW : W = W0 \/ W = W1.
Notation DP := (DPm mk).
Variable K : mem -> Prop.
Hypothesis K_st : forall m m', (forall ch z, In (ch, z) (CELLS W) -> Mem.load ch m' bm z = Mem.load ch m bm z) -> (forall ch z, Mem.load ch m' rb z = Mem.load ch m rb z) -> K m -> K m'.

Definition QB (b : block) : Prop := LsContract.gblk ge LsContract.ls_ids b.
Hypothesis HQ : forall b, SafeB b -> ~ QB b.
Definition Ho (b : block) : Prop := b <> bm /\ b <> gb /\ b <> ab /\ b <> tb /\ b <> rb.
Definition Hb (b : block) : Prop := Ho b /\ ~ QB b.
(* a block of SafeB off sTerrainSounds and the two cells gc *)
Definition Ob (b : block) : Prop := SafeB b /\ b <> rb /\ b <> ya yx /\ forall c, Genv.find_symbol ge camera._sMarioCamState = Some c -> b <> c.
(* the cells area->camera and sMarioCamState: never a pointer to sTerrainSounds *)
Definition gc (b : block) (z : Z) : Prop := (b = ya yx /\ z = Ptrofs.unsigned (Ptrofs.add (yo yx) (Ptrofs.repr 36))) \/ (Genv.find_symbol ge camera._sMarioCamState = Some b /\ z = 0).
Definition pc (a : av) (b : block) (o : ptrofs) : Prop := match a with
  | AT => True | AN | AD => False | AS => SafeB b /\ b <> rb | AO => Ob b | AU => SafeB b | AE z => b = ya yx /\ o = Ptrofs.add (yo yx) (Ptrofs.repr z) | AF z => b = xt yx /\ o = Ptrofs.add (xo yx) (Ptrofs.repr z) | AH => Hb b /\ ~ SafeB b | AX => Hb b | AQ => QB b | AI x => forall bx, Genv.find_symbol ge x = Some bx -> SafeB bx -> SafeB b
  | AP z => b = bm /\ o = Ptrofs.repr z | AB z => b = ab /\ o = Ptrofs.repr z | AG => b = gb /\ o = Ptrofs.zero end.
Definition vc (a : av) (v : val) : Prop := (forall b o, v = Vptr b o -> pc a b o) /\ (a = AD -> v = Vundef \/ DP v).
(* what a cell may point to *)
Definition pr (b : block) (z : Z) (b' : block) (o : ptrofs) : Prop :=
  (b = gb -> z = 0 -> b' = bm /\ o = Ptrofs.zero) /\ (b = bm -> In z SROOTS -> z <> 144 -> Ob b') /\ (SafeB b -> SafeB b') /\
  (b = bm -> z = 160 -> b' = ab /\ o = Ptrofs.zero) /\ (b = ab -> z = 8 -> b' = xt yx /\ o = xo yx) /\ (b = tb -> z = 0 -> False) /\
  (b = bm -> z = 144 -> b' = ya yx /\ o = yo yx) /\ (gc b z -> b' <> rb).
Definition PR (m : mem) : Prop := forall b (z : ptrofs) b' o, Mem.load Mint32 m b (Ptrofs.unsigned z) = Some (Vptr b' o) -> pr b (Ptrofs.unsigned z) b' o.
Definition VB (m : mem) : Prop := Mem.valid_block m bm /\ Mem.valid_block m gb /\ Mem.valid_block m ab /\ Mem.valid_block m tb /\ Mem.valid_block m rb /\ (forall b, SafeB b -> Mem.valid_block m b) /\ forall b, QB b -> Mem.valid_block m b.
Definition dry8 (m : mem) : Prop := exists v, Mem.load Mint32 m bm 8 = Some v /\ DP v.
Definition Iv (m : mem) : Prop := VB m /\ PR m /\ dry8 m /\ K m /\ AudioInv.AudioInv ge m.

Lemma sneq : forall x y b c, Genv.find_symbol ge x = Some b -> Genv.find_symbol ge y = Some c -> x <> y -> b <> c.
Proof. intros x y b c A B N. exact (Genv.global_addresses_distinct ge N A B). Qed.
Lemma sf_h : forall b, SafeB b -> b <> rb -> Hb b.
Proof.
  intros b S NR. assert (Q : forall x c, Genv.find_symbol ge x = Some c -> CensusV2.mem_id x non_safeb_syms = true -> b <> c).
  { intros x c X M ->. rewrite (sbs_neg lp SafeB Hsyms x c X S) in M. discriminate M. }
  split; [ repeat split; try exact NR; eapply Q; try eassumption; vm_compute; reflexivity | exact (HQ b S) ].
Qed.
Lemma x_t : SafeB (xt yx) /\ xt yx <> rb.
Proof. exact (proj1 Hrb). Qed.
Lemma x_a : SafeB (ya yx) /\ ya yx <> rb.
Proof. exact (proj1 (proj2 Hrb)). Qed.
Lemma sf_c : forall c, Genv.find_symbol ge camera._sMarioCamState = Some c -> SafeB c.
Proof. intros c S. refine (sbs_ptr lp SafeB Hsyms _ c _ S). vm_compute. reflexivity. Qed.
Lemma gc_s : forall b z, gc b z -> SafeB b.
Proof. intros b z [(-> & _) | (S & _)]; [ exact (proj1 x_a) | exact (sf_c b S) ]. Qed.
Lemma ob_gc : forall b z, Ob b -> ~ gc b z.
Proof. intros b z (_ & _ & A & B) [(E & _) | (S & _)]; [ exact (A E) | exact (B b S eq_refl) ]. Qed.
Lemma pc_dn : forall a b o, pc a b o -> pc (dn a) b o.
Proof. intros a b o P. destruct a; try exact P; [ exact (conj (proj1 P) (proj1 (proj2 P))) | destruct P as (-> & _); exact x_a | destruct P as (-> & _); exact x_t ]. Qed.
Lemma d_bg : bm <> gb /\ bm <> ab /\ bm <> tb /\ gb <> ab /\ gb <> tb /\ ab <> tb.
Proof. repeat split; eapply sneq; try eassumption; discriminate. Qed.
Lemma d_rb : bm <> rb /\ ab <> rb.
Proof. split; eapply sneq; try eassumption; discriminate. Qed.
Lemma memi_c : forall x l, In x l -> D.memi x l = true.
Proof. induction l as [ | y l IH ]; cbn; [ intros [ ] | ]; intros [E | E]; [ subst y; rewrite Pos.eqb_refl; reflexivity | rewrite (IH E); apply orb_true_r ]. Qed.
Lemma qb_nm : forall x b, Genv.find_symbol ge x = Some b -> D.memi x LsContract.ls_ids = false -> ~ QB b.
Proof.
  intros x b S M (g & Hg & Hs). assert (g = x) by (eapply Genv.genv_vars_inj; eassumption). subst g.
  rewrite (memi_c _ _ Hg) in M. discriminate M.
Qed.
Lemma qb_o : forall b, QB b -> Ho b.
Proof. intros b H. repeat split; intros ->; revert H; eapply qb_nm; try eassumption; vm_compute; reflexivity. Qed.
Lemma aveq_ok : forall a b, aveq a b = true -> a = b.
Proof. intros a b H; destruct a, b; try discriminate H; try reflexivity; first [ apply Z.eqb_eq in H | apply Pos.eqb_eq in H ]; subst; reflexivity. Qed.
Lemma le_ok : forall a b v, le_av a b = true -> vc a v -> vc b v.
Proof.
  intros a b v H (P & Q). unfold le_av in H. destruct (aveq a b) eqn:E; [ apply aveq_ok in E; subst b; split; assumption | ].
  split; [ | intros ->; destruct a; try discriminate H; discriminate E ].
  intros b0 o V. specialize (P b0 o V). assert (H0 : pc (dn a) b0 o) by exact (pc_dn a b0 o P).
  destruct a, b; try discriminate H; first [ exact I | exact (sf_h _ (proj1 H0) (proj2 H0)) | exact H0 | exact (proj1 H0) | destruct P ].
Qed.
Lemma le_rf : forall a, le_av a a = true.
Proof. intros a. unfold le_av. destruct a; cbn; rewrite ?Z.eqb_refl, ?Pos.eqb_refl; reflexivity. Qed.
Lemma ptr_vc : forall a b o, pc a b o -> vc a (Vptr b o).
Proof. intros a b o P. split; [ intros b' o' E; injection E as <- <-; exact P | intros ->; destruct P ]. Qed.
Lemma jn_ptr : forall a b b0 o, pc a b0 o \/ pc b b0 o -> pc (jn a b) b0 o.
Proof.
  intros a b b0 o H. unfold jn. destruct (le_av a b) eqn:E1; [ | destruct (le_av b a) eqn:E2 ].
  - destruct H as [H | H]; [ | exact H ]. exact (proj1 (le_ok a b (Vptr b0 o) E1 (ptr_vc a b0 o H)) b0 o eq_refl).
  - destruct H as [H | H]; [ exact H | ]. exact (proj1 (le_ok b a (Vptr b0 o) E2 (ptr_vc b b0 o H)) b0 o eq_refl).
  - assert (H' : pc (dn a) b0 o \/ pc (dn b) b0 o) by (destruct H as [H | H]; [ left | right ]; exact (pc_dn _ _ _ H)). clear H E1 E2.
    destruct (dn a), (dn b); try exact I; destruct H' as [H | H]; first [ exact H | exact (proj1 H) | exact (sf_h _ (proj1 H) (proj2 H)) | exact (conj (proj1 H) (proj2 H)) | destruct H ].
Qed.
Lemma jn_nad : forall a b, a <> AD -> b <> AD -> jn a b <> AD.
Proof.
  intros a b A B. unfold jn. destruct (le_av a b); [ exact B | ]. destruct (le_av b a); [ exact A | ]. destruct (dn a), (dn b); discriminate.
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
Lemma stab_q : forallb (fun x => match STAB ! x with Some AQ => true | _ => false end) LsContract.ls_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma stab_n : forall x, STAB ! x <> Some AQ -> D.memi x LsContract.ls_ids = false.
Proof.
  intros x N. destruct (D.memi x LsContract.ls_ids) eqn:M; [ | reflexivity ]. pose proof (proj1 (forallb_forall _ _) stab_q x (memi_in _ _ M)) as Q. cbv beta in Q.
  destruct (STAB ! x) as [[ ] | ]; try discriminate Q. congruence.
Qed.
Lemma stab_ok : forall x a, STAB ! x = Some a -> (a = AS /\ In x SAFE) \/ (a = AH /\ In x non_safeb_syms) \/ (a = AQ /\ In x LsContract.ls_ids).
Proof.
  assert (F : forall (a : av) l (T : PTree.t av) x b, (fold_right (fun x t => PTree.set x a t) T l) ! x = Some b -> (b = a /\ In x l) \/ T ! x = Some b).
  { induction l as [ | y l IH ]; cbn [fold_right In]; intros T x b H; [ right; exact H | ]. rewrite PTree.gsspec in H. destruct (peq x y); [ injection H as <-; left; auto | ].
    destruct (IH _ _ _ H) as [(A & B) | A]; auto. }
  intros x a H. unfold STAB in H. destruct (F _ _ _ _ _ H) as [Z0 | Z0]; [ right; right; exact Z0 | ]. destruct (F _ _ _ _ _ Z0) as [A | A]; [ left; exact A | ]. destruct (F _ _ _ _ _ A) as [B | B]; [ right; left; exact B | rewrite PTree.gempty in B; discriminate B ].
Qed.
Lemma gcls_ok : forall x b, Genv.find_symbol ge x = Some b -> pc (gcls x) b Ptrofs.zero.
Proof.
  intros x b S. unfold gcls.
  destruct (Pos.eqb_spec x mario._gMarioState) as [-> | N1]; [ rewrite Sgb in S; injection S as <-; split; reflexivity | ].
  destruct (Pos.eqb_spec x level_update._gMarioStates) as [-> | N2]; [ rewrite Sbm in S; injection S as <-; split; reflexivity | ].
  destruct (Pos.eqb_spec x mario._gMarioAnimsBuf) as [-> | N3]; [ rewrite Sab in S; injection S as <-; split; reflexivity | ].
  destruct (Pos.eqb_spec x interaction._gGlobalTimer) as [-> | N4]; [ exact I | ].
  destruct (Pos.eqb_spec x mario._sTerrainSounds) as [-> | N5]; [ exact I | ].
  assert (NR : b <> rb) by (eapply sneq; eassumption).
  assert (HB : STAB ! x <> Some AQ -> Hb b) by (intros NQ; split; [ repeat split; eapply sneq; eassumption | exact (qb_nm x b S (stab_n x NQ)) ]).
  destruct (STAB ! x) as [a | ] eqn:E; [ | exact (HB ltac:(discriminate)) ]. destruct (stab_ok x a E) as [(-> & Q) | [(-> & Q) | (-> & Q)]].
  - unfold SAFE in Q. destruct Q as [<- | Q]; [ exact (conj (sbs_fam lp SafeB Hsyms b S) NR) | ]. apply in_app_or in Q as [Q | Q]; apply in_mem in Q.
    + exact (conj (sbs_ptr lp SafeB Hsyms x b Q S) NR). + exact (conj (sbs_bhv lp SafeB Hsyms x b Q S) NR).
  - split; [ exact (HB ltac:(discriminate)) | ]. intros F. apply in_mem in Q. pose proof (sbs_neg lp SafeB Hsyms x b S F) as Q'. rewrite Q in Q'. discriminate Q'.
  - exists x. split; [ exact Q | exact S ].
Qed.

Lemma vint_vc : forall a n, a <> AD -> vc a (Vint n).
Proof. intros a n D. apply np_vc; [ intros b o; discriminate | exact D ]. Qed.
Lemma dp_vc : forall a v, DP v -> vc a v.
Proof. intros a v D. split; [ intros b o ->; destruct D as (p & E & _); discriminate E | auto ]. Qed.
Lemma bf_vc : forall ch m b z a v, Mem.load ch m b z = Some v -> (exists t, access_mode t = By_value ch) -> ch <> Mint32 -> a <> AD -> vc a v.
Proof. intros. apply np_vc; [ eapply load_np; eassumption | assumption ]. Qed.
Lemma vcd : forall A x, vc A (Vint x) -> A = AD -> Int.and x (Int.repr mk) = Int.zero.
Proof. intros A x (_ & D) E. destruct (D E) as [V | (p & V & Z0)]; [ discriminate V | injection V as ->; exact Z0 ]. Qed.
Lemma dint : forall x, Int.and x (Int.repr mk) = Int.zero -> vc AD (Vint x).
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
Definition plain (a : av) : bool := match a with AP _ | AB _ | AG | AE _ | AF _ => false | _ => true end.
(* what a location of class A holds *)
Lemma load_ok : forall m ty b o v A, Iv m -> pc A b o -> deref_loc ty m b o Full v -> vc (loadc ty A) v.
Proof.
  intros m ty b o v A (_ & PM & (w & Lw & Dw) & _) P D. unfold loadc. inv D.
  - match goal with H : access_mode ty = _ |- _ => rename H into AM end. match goal with H : Mem.loadv _ _ _ = _ |- _ => rename H into L end. rewrite AM. cbn [Mem.loadv] in L.
    assert (Q : chunk = Mint32 \/ chunk <> Mint32) by (destruct chunk; auto; right; discriminate).
    destruct Q as [-> | Q]; [ | replace (match chunk with Mint32 => _ | _ => AN end) with AN by (destruct chunk; congruence); apply np_vc; [ exact (load_np _ _ _ _ _ L (ex_intro _ ty AM) Q) | discriminate ] ].
    assert (PP : forall b' o', v = Vptr b' o' -> pr b (Ptrofs.unsigned o) b' o') by (intros b' o' ->; exact (PM _ _ _ _ L)).
    assert (UU : SafeB b -> vc AU v) by (intros SB; split; [ | discriminate ]; intros b' o' E; destruct (PP b' o' E) as (_ & _ & Q & _); exact (Q SB)).
    destruct A as [ z | z | | | | | | z | z | | | | | | ]; try (split; [ intros; exact I | discriminate ]); try exact (UU P); try exact (UU (proj1 P)); try destruct P.
    + subst b o. destruct (Z.eqb_spec z 8) as [-> | N8].
      { change (Ptrofs.unsigned (Ptrofs.repr 8)) with 8 in L. rewrite Lw in L. injection L as <-. exact (dp_vc _ _ Dw). }
      destruct (Z.eqb_spec z 144) as [-> | N144].
      { split; [ | discriminate ]. intros b' o' E. destruct (PP b' o' E) as (_ & _ & _ & _ & _ & _ & Q & _). destruct (Q eq_refl eq_refl) as (-> & ->). split; [ reflexivity | symmetry; exact (Ptrofs.add_zero _) ]. }
      destruct (existsb (Z.eqb z) SROOTS) eqn:R.
      { apply existsb_exists in R as (y & I0 & E). apply Z.eqb_eq in E. subst y. split; [ | discriminate ]. intros b' o' E. destruct (PP b' o' E) as (_ & Q & _).
        assert (UZ : Ptrofs.unsigned (Ptrofs.repr z) = z) by (unfold SROOTS in I0; cbn [In] in I0; repeat (destruct I0 as [<- | I0]; [ reflexivity | ]); destruct I0).
        rewrite UZ in Q. exact (Q eq_refl I0 N144). }
      destruct (Z.eqb_spec z 160) as [-> | N160]; [ | split; [ intros; exact I | discriminate ] ].
      split; [ | discriminate ]. intros b' o' E. destruct (PP b' o' E) as (_ & _ & _ & Q & _). exact (Q eq_refl eq_refl).
    + subst b o. destruct (Z.eqb_spec z 8) as [-> | N8]; [ | split; [ intros; exact I | discriminate ] ].
      split; [ | discriminate ]. intros b' o' E. destruct (PP b' o' E) as (_ & _ & _ & _ & Q & _). destruct (Q eq_refl eq_refl) as (-> & ->). split; [ reflexivity | symmetry; exact (Ptrofs.add_zero _) ].
    + subst b o. split; [ | discriminate ]. intros b' o' E. destruct (PP b' o' E) as (Q & _). exact (Q eq_refl eq_refl).
    + subst b o. pose proof (UU (proj1 x_a)) as U0. destruct (Z.eqb_spec z 36) as [-> | N36]; [ | exact U0 ].
      split; [ | discriminate ]. intros b' o' E. split; [ exact (proj1 U0 b' o' E) | ]. destruct (PP b' o' E) as (_ & _ & _ & _ & _ & _ & _ & Q). exact (Q (or_introl (conj eq_refl eq_refl))).
    + subst b o. exact (UU (proj1 x_t)).
  - match goal with H : access_mode ty = _ |- _ => rewrite H end. split; [ intros b' o' E; injection E as <- <-; exact P | intros ->; destruct P ].
  - match goal with H : access_mode ty = _ |- _ => rewrite H end. split; [ intros b' o' E; injection E as <- <-; exact P | intros ->; destruct P ].
Qed.
Lemma loadbf_ok : forall m ty b o sz sg p w v A, plain A = true -> A <> AD -> deref_loc ty m b o (Bits sz sg p w) v -> vc (loadc ty A) v.
Proof.
  intros m ty b o sz sg p w v A PA NA D. inv D. match goal with H : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv H end.
  apply vint_vc. clear - PA NA. generalize (if zlt w (bitsize_intsize sz) then Signed else sg). intros g E.
  destruct sz, g; cbn in E; try discriminate E; destruct A; try discriminate E; discriminate PA.
Qed.

Lemma load_gl : forall m id ty b v, Iv m -> Genv.find_symbol ge id = Some b -> pc (gcls id) b Ptrofs.zero -> deref_loc ty m b Ptrofs.zero Full v ->
  vc (glc id (gcls id) (loadc ty (gcls id))) v.
Proof.
  intros m id ty b v I0 S P D. pose proof (load_ok m ty b _ v _ I0 P D) as V. destruct (gcls id); try exact V; cbn [glc].
  { destruct (Pos.eqb_spec id camera._sMarioCamState) as [-> | _]; [ | exact V ]. destruct (loadc ty AS) eqn:E; try exact V. split; [ | discriminate ]. intros b' o ->. split; [ exact (proj1 V b' o eq_refl) | ].
    unfold loadc in E. inv D; match goal with H : access_mode ty = _ |- _ => rewrite H in E end; try discriminate E. destruct chunk; try discriminate E.
    match goal with H : Mem.loadv _ _ _ = _ |- _ => destruct (proj1 (proj2 I0) _ _ _ _ H) as (_ & _ & _ & _ & _ & _ & _ & Q) end. exact (Q (or_intror (conj S eq_refl))). }
  destruct (loadc ty AX) eqn:E; try exact V.
  split; [ | discriminate ]. intros b' o -> bx Sx SB. rewrite S in Sx. injection Sx as <-. unfold loadc in E. inv D; match goal with H : access_mode ty = _ |- _ => rewrite H in E end; try discriminate E.
  destruct chunk; try discriminate E. match goal with H : Mem.loadv _ _ _ = _ |- _ => exact (proj1 (proj2 (proj2 (proj1 (proj2 I0) _ _ _ _ H))) SB) end.
Qed.

Lemma blk_ok : forall a b o o', pc a b o -> pc (blk a) b o'.
Proof. intros a b o o' P. destruct a; try exact I; try exact P; [ destruct P as (-> & _); exact x_a | destruct P as (-> & _); exact x_t ]. Qed.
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
Proof using H12 Sbm Sgb Sab Stb Srb Hrb Hmk Hsyms HQ HE HT HI.
  apply eval_expr_lvalue_ind; unfold ae, al.
  - intros i ty. cbn [ax fst snd]. destruct (dryn (Int.unsigned i)) eqn:D; [ apply dp_vc; exists i; split; [ reflexivity | exact (dryn_mk mk i Hmk D) ] | apply vint_vc; discriminate ].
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
      { split; [ | intros E; exfalso; revert E; apply jn_nad; [ destruct A | destruct B ]; discriminate ]. intros b o ->. apply jn_ptr. destruct (add_ptr _ _ _ _ _ _ _ _ H) as [(o' & ->) | (o' & ->)]; [ left | right ].
        - exact (blk_ok _ _ _ _ (proj1 IH1 b o' eq_refl)). - exact (blk_ok _ _ _ _ (proj1 IH2 b o' eq_refl)). }
      destruct A as [ z | | | | | | | | | | | | | | ] eqn:EA; try exact G. destruct (psz (typeof a1)) as [s | ] eqn:PZ; [ | exact G ].
      destruct a2 as [ n t2 | | | | | | | | | | | | | ]; try exact G. destruct t2 as [ | [ | | | ] [ | ] at0 | | | | | | | ]; try exact G.
      inv H2; [ | match goal with X : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv X end ].
      cbn [sem_binary_operation] in H. split; [ | discriminate ]. intros b o ->.
      destruct (add_k _ _ _ _ _ Signed _ _ _ _ PZ H eq_refl) as (o' & -> & ->).
      destruct (proj1 IH1 b o' eq_refl) as (-> & ->). split; [ reflexivity | exact (radd _ _) ].
    + split; [ | destruct A; discriminate ]. intros b o ->. destruct (sub_ptr _ _ _ _ _ _ _ _ H) as (o' & ->). exact (blk_ok _ _ _ _ (proj1 IH1 b o' eq_refl)).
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
      exact (dint _ (dryn_mk mk _ Hmk Q)).
  - intros a ty v1 v H1 IH H. cbn [ax fst snd]. destruct (is32 ty && is32 (typeof a)) eqn:Q; [ | exact (asty_ok _ _ _ _ _ _ H IH) ].
    apply andb_prop in Q as (Q1 & Q2). destruct (cast32 _ _ _ _ _ Q2 Q1 H) as (-> & _). exact IH.
  - intros. unfold Vptrofs. destruct Archi.ptr64; apply np_vc; first [ intros ? ?; discriminate | discriminate ].
  - intros. unfold Vptrofs. destruct Archi.ptr64; apply np_vc; first [ intros ? ?; discriminate | discriminate ].
  - intros a loc ofs bf v Lv (_ & _ & Q) D. exact (Q v D).
  - intros id b ty H. cbn [ax fst snd typeof]. pose proof (HE id) as X. destruct (D.memi id L); [ | rewrite X in H; discriminate H ]. destruct X as (b' & t & E & P). rewrite E in H. injection H as <- <-.
    split; [ exact P | split; [ auto | ] ]. intros v D. exact (load_ok m t b' _ v AH HI P D).
  - intros id b ty H S. cbn [ax fst snd typeof]. pose proof (HE id) as X. destruct (D.memi id L); [ destruct X as (b' & t & E & _); rewrite E in H; discriminate H | ].
    pose proof (gcls_ok id b S) as P. split; [ exact P | split; [ auto | ] ]. intros v D. cbn [negb andb].
    destruct (Pos.eqb_spec id interaction._gGlobalTimer) as [-> | N]; [ | exact (load_gl m id ty b v HI S P D) ].
    destruct (access_mode ty) as [ ch | | | ] eqn:AM; try exact (load_ok m ty b _ v _ HI P D). rewrite Stb in S. injection S as <-.
    inv D; match goal with K : access_mode ty = _ |- _ => rewrite AM in K; inv K end. match goal with K : Mem.loadv _ _ _ = _ |- _ => rename K into L0 end. cbn [Mem.loadv] in L0.
    apply np_vc; [ | discriminate ]. assert (Q : chunk = Mint32 \/ chunk <> Mint32) by (destruct chunk; auto; right; discriminate).
    destruct Q as [-> | Q]; [ | exact (load_np _ _ _ _ _ L0 (ex_intro _ ty AM) Q) ].
    intros b' o' ->. destruct (proj1 (proj2 HI) _ _ _ _ L0) as (_ & _ & _ & _ & _ & F & _). exact (F eq_refl eq_refl).
  - intros a ty loc ofs H (P & _). cbn [ax fst snd typeof]. specialize (P loc ofs eq_refl). split; [ exact P | split; [ auto | ] ]. intros v D. exact (load_ok m ty _ _ v _ HI P D).
  - intros a i ty loc ofs id co att dl bf H (P & _) Et C O. cbn [ax fst snd typeof]. rewrite Et. specialize (P loc ofs eq_refl).
    destruct (snd (ax L T a)) as [ z | z | | | | | | z | z | | | x | | | ].
    + destruct (fo id i) as [d | ] eqn:F; [ | exact (lv_gen ty AT _ _ _ I (or_intror eq_refl)) ].
      destruct (fo_ok id i d co dl bf F C O) as (-> & ->). destruct P as (-> & ->). exact (lv_gen ty (AP (z + d)) _ _ _ (conj eq_refl (radd _ _)) (or_introl eq_refl)).
    + destruct (fo id i) as [d | ] eqn:F; [ | exact (lv_gen ty AT _ _ _ I (or_intror eq_refl)) ].
      destruct (fo_ok id i d co dl bf F C O) as (-> & ->). destruct P as (-> & ->). exact (lv_gen ty (AB (z + d)) _ _ _ (conj eq_refl (radd _ _)) (or_introl eq_refl)).
    + exact (lv_gen ty AT _ _ _ I (or_intror eq_refl)).
    + destruct P.
    + destruct P.
    + refine (lv_gen ty AS _ _ _ _ _); [ exact P | right; reflexivity ].
    + refine (lv_gen ty AO _ _ _ _ _); [ exact P | right; reflexivity ].
    + destruct (fo id i) as [d | ] eqn:F; [ | refine (lv_gen ty AS _ _ _ _ (or_intror eq_refl)); exact (blk_ok (AE z) _ _ _ P) ].
      destruct (fo_ok id i d co dl bf F C O) as (-> & ->). destruct P as (-> & ->). refine (lv_gen ty (AE (z + d)) _ _ _ (conj eq_refl _) (or_introl eq_refl)). rewrite Ptrofs.add_assoc, radd. reflexivity.
    + destruct (fo id i) as [d | ] eqn:F; [ | refine (lv_gen ty AS _ _ _ _ (or_intror eq_refl)); exact (blk_ok (AF z) _ _ _ P) ].
      destruct (fo_ok id i d co dl bf F C O) as (-> & ->). destruct P as (-> & ->). refine (lv_gen ty (AF (z + d)) _ _ _ (conj eq_refl _) (or_introl eq_refl)). rewrite Ptrofs.add_assoc, radd. reflexivity.
    + refine (lv_gen ty AU _ _ _ _ _); [ exact P | right; reflexivity ].
    + refine (lv_gen ty AQ _ _ _ _ _); [ exact P | right; reflexivity ].
    + refine (lv_gen ty (AI x) _ _ _ _ _); [ exact P | right; reflexivity ].
    + refine (lv_gen ty AH _ _ _ _ _); [ exact P | right; reflexivity ].
    + refine (lv_gen ty AX _ _ _ _ _); [ exact P | right; reflexivity ].
    + refine (lv_gen ty AT _ _ _ _ _); [ exact P | right; reflexivity ].
  - intros a i ty loc ofs id co att dl bf H (P & _) Et C O. cbn [ax fst snd typeof]. rewrite Et. specialize (P loc ofs eq_refl).
    destruct (snd (ax L T a)) as [ z | z | | | | | | z | z | | | x | | | ].
    + exact (lv_gen ty AT _ _ _ I (or_intror eq_refl)).
    + exact (lv_gen ty AT _ _ _ I (or_intror eq_refl)).
    + exact (lv_gen ty AT _ _ _ I (or_intror eq_refl)).
    + destruct P.
    + destruct P.
    + refine (lv_gen ty AS _ _ _ _ _); [ exact P | right; reflexivity ].
    + refine (lv_gen ty AO _ _ _ _ _); [ exact P | right; reflexivity ].
    + refine (lv_gen ty AS _ _ _ _ (or_intror eq_refl)); exact (blk_ok (AE z) _ _ _ P).
    + refine (lv_gen ty AS _ _ _ _ (or_intror eq_refl)); exact (blk_ok (AF z) _ _ _ P).
    + refine (lv_gen ty AU _ _ _ _ _); [ exact P | right; reflexivity ].
    + refine (lv_gen ty AQ _ _ _ _ _); [ exact P | right; reflexivity ].
    + refine (lv_gen ty (AI x) _ _ _ _ _); [ exact P | right; reflexivity ].
    + refine (lv_gen ty AH _ _ _ _ _); [ exact P | right; reflexivity ].
    + refine (lv_gen ty AX _ _ _ _ _); [ exact P | right; reflexivity ].
    + refine (lv_gen ty AT _ _ _ _ _); [ exact P | right; reflexivity ].
Qed.
End EX.

(* ---- memory: stores, locals ---- *)
Definition apart (ch : memory_chunk) (b : block) (z : Z) : Prop := b <> bm \/ forall w, In w W -> z + size_chunk ch <= fst w \/ fst w + snd w <= z.
Lemma st_keep : forall ch m b z v m' c y, Mem.store ch m b z v = Some m' -> apart ch b z -> In (c, y) ((Mint32, 8) :: CELLS W) -> Mem.load c m' bm y = Mem.load c m bm y.
Proof.
  intros ch m b z v m' c y S A I0. eapply Mem.load_store_other; [ exact S | ]. destruct A as [A | A]; [ left; intros E; exact (A (eq_sym E)) | right ].
  destruct HW as [E0 | E0]; rewrite E0 in A, I0; cbn in I0; repeat (destruct I0 as [E | I0]; [ injection E as <- <- | ]); try contradiction;
    first [ solve [destruct (A (8,4) ltac:(cbn; auto 10)); cbn [fst snd size_chunk] in *; auto] | solve [destruct (A (20,4) ltac:(cbn; auto 10)); cbn [fst snd size_chunk] in *; auto]
      | solve [destruct (A (104,4) ltac:(cbn; auto 10)); cbn [fst snd size_chunk] in *; auto] | solve [destruct (A (112,4) ltac:(cbn; auto 10)); cbn [fst snd size_chunk] in *; auto]
      | solve [destruct (A (118,2) ltac:(cbn; auto 10)); cbn [fst snd size_chunk] in *; auto] ].
Qed.
Lemma vb_mono : forall m m', (forall b, Mem.valid_block m b -> Mem.valid_block m' b) -> VB m -> VB m'.
Proof. intros m m' H (A & B & C & D & E & F & G). repeat split; auto. Qed.
Lemma pr_store : forall ch m b z v m', Mem.store ch m b z v = Some m' -> PR m -> (forall b' o, v = Vptr b' o -> pr b z b' o) -> PR m'.
Proof.
  intros ch m b z v m' S P Q b1 z1 b' o L. destruct (Mem.load_pointer_store _ _ _ _ _ _ _ _ _ _ _ S L) as [(E & _ & -> & ->) | D]; [ exact (Q b' o E) | ].
  apply P. rewrite <- L. symmetry. eapply Mem.load_store_other; [ exact S | exact D ].
Qed.
Lemma qb_dec : forall b, QB b \/ ~ QB b.
Proof.
  intros b. unfold QB, LsContract.gblk. induction LsContract.ls_ids as [ | g l [IH | IH] ]; [ right; intros (g & [ ] & _) | left; destruct IH as (h & A & B); exists h; split; [ right; exact A | exact B ] | ].
  destruct (Genv.find_symbol ge g) as [c | ] eqn:E; [ destruct (peq c b) as [-> | N]; [ left; exists g; split; [ left; reflexivity | exact E ] | ] | ]; right; intros (h & [<- | A] & B); try congruence; apply IH; exists h; auto.
Qed.
Lemma qb_bm : ~ QB bm.
Proof. eapply qb_nm; [ exact Sbm | vm_compute; reflexivity ]. Qed.
Lemma qb_ab : ~ QB ab.
Proof. eapply qb_nm; [ exact Sab | vm_compute; reflexivity ]. Qed.
Lemma iv_store : forall ch m b z v m', Mem.store ch m b z v = Some m' -> b <> rb -> apart ch b z -> (forall b' o, v = Vptr b' o -> pr b z b' o) -> (QB b -> np v) -> Iv m -> Iv m'.
Proof using All.
  intros ch m b z v m' S NR A Q NP (V & P & (w & L & D) & Km & Au). split; [ | split; [ | split; [ | split ] ] ].
  - exact (vb_mono m m' (fun b0 => Mem.store_valid_block_1 _ _ _ _ _ _ S b0) V).
  - exact (pr_store _ _ _ _ _ _ S P Q).
  - exists w. split; [ rewrite (st_keep _ _ _ _ _ _ Mint32 8 S A (or_introl eq_refl)); exact L | exact D ].
  - exact (K_st m m' (fun c y I0 => st_keep _ _ _ _ _ _ c y S A (or_intror I0)) (fun c y => Mem.load_store_other _ _ _ _ _ _ S c rb y (or_introl (fun E => NR (eq_sym E)))) Km).
  - destruct (qb_dec b) as [Y | N]; [ exact (MWFReal.maud_w_store_np _ _ _ _ _ _ _ S (NP Y) Au) | exact (MWFReal.maud_w_store_other _ _ _ _ _ _ _ S N Au) ].
Qed.
Lemma iv_store8 : forall m v m', Mem.store Mint32 m bm 8 v = Some m' -> DP v -> Iv m -> Iv m'.
Proof using All.
  intros m v m' S D (V & P & _ & Km & Au). split; [ | split; [ | split; [ | split ] ] ].
  - exact (vb_mono m m' (fun b0 => Mem.store_valid_block_1 _ _ _ _ _ _ S b0) V).
  - refine (pr_store _ _ _ _ _ _ S P _). intros b' o E. destruct D as (p & E' & _). rewrite E' in E. discriminate E.
  - exists v. split; [ | exact D ]. rewrite (Mem.load_store_same _ _ _ _ _ _ S). destruct D as (p & -> & _). reflexivity.
  - refine (K_st m m' _ (fun c y => Mem.load_store_other _ _ _ _ _ _ S c rb y (or_introl (fun E => proj1 d_rb (eq_sym E)))) Km). intros c y I0. eapply Mem.load_store_other; [ exact S | right ]. apply filter_In in I0 as (I0 & _). cbn [In] in I0.
    repeat (destruct I0 as [E | I0]; [ injection E as <- <-; cbn [size_chunk]; lia | ]). contradiction.
  - exact (MWFReal.maud_w_store_other _ _ _ _ _ _ _ S qb_bm Au).
Qed.
Lemma iv_alloc : forall m lo hi m' b, Mem.alloc m lo hi = (m', b) -> Iv m -> Iv m' /\ Hb b /\ ~ SafeB b.
Proof using All.
  intros m lo hi m' b A (V & P & (w & L & D) & Km & Au). pose proof V as (V1 & V2 & V3 & V4 & VR & V5 & V6). pose proof (Mem.fresh_block_alloc _ _ _ _ _ A) as F.
  split; [ | split; [ split; [ repeat split; intros ->; exact (F ltac:(assumption)) | intros X; exact (F (V6 b X)) ] | intros X; exact (F (V5 b X)) ] ]. split; [ | split; [ | split; [ | split ] ] ].
  - exact (vb_mono m m' (fun b0 => Mem.valid_block_alloc _ _ _ _ _ A b0) V).
  - intros b1 z1 b' o L1. destruct (peq b1 b) as [-> | N].
    + pose proof (Mem.load_alloc_same _ _ _ _ _ A _ _ _ L1) as E. discriminate E.
    + apply P. rewrite <- L1. symmetry. eapply Mem.load_alloc_unchanged; [ exact A | ].
      pose proof (Mem.load_valid_access _ _ _ _ _ L1) as (R & _). specialize (R (Ptrofs.unsigned z1) ltac:(cbn [size_chunk]; lia)). apply Mem.perm_valid_block in R.
      destruct (Mem.valid_block_alloc_inv _ _ _ _ _ A _ R); [ contradiction | assumption ].
  - exists w. split; [ rewrite (Mem.load_alloc_unchanged _ _ _ _ _ A Mint32 bm 8 V1); exact L | exact D ].
  - exact (K_st m m' (fun c y _ => Mem.load_alloc_unchanged _ _ _ _ _ A c bm y V1) (fun c y => Mem.load_alloc_unchanged _ _ _ _ _ A c rb y VR) Km).
  - refine (MWFReal.maud_w_sub _ _ _ _ Au). intros ch b1 z1 b' o Q L1. rewrite <- L1. symmetry. exact (Mem.load_alloc_unchanged _ _ _ _ _ A ch b1 z1 (V6 b1 Q)).
Qed.
Lemma iv_free : forall m b lo hi m', Mem.free m b lo hi = Some m' -> b <> bm /\ b <> rb -> Iv m -> Iv m'.
Proof using All.
  intros m b lo hi m' F (N & NR) (V & P & (w & L & D) & Km & Au). split; [ | split; [ | split; [ | split ] ] ].
  - exact (vb_mono m m' (fun b0 => Mem.valid_block_free_1 _ _ _ _ _ F b0) V).
  - intros b1 z1 b' o L1. exact (P _ _ _ _ (Mem.load_free_2 _ _ _ _ _ F _ _ _ _ L1)).
  - exists w. split; [ rewrite (Mem.load_free _ _ _ _ _ F Mint32 bm 8 (or_introl (fun E => N (eq_sym E)))); exact L | exact D ].
  - exact (K_st m m' (fun c y _ => Mem.load_free _ _ _ _ _ F c bm y (or_introl (fun E => N (eq_sym E)))) (fun c y => Mem.load_free _ _ _ _ _ F c rb y (or_introl (fun E => NR (eq_sym E)))) Km).
  - refine (MWFReal.maud_w_sub _ _ _ _ Au). intros ch b1 z1 b' o _ L1. exact (Mem.load_free_2 _ _ _ _ _ F _ _ _ _ L1).
Qed.
Lemma iv_free_list : forall l m m', Mem.free_list m l = Some m' -> (forall b lo hi, In (b, lo, hi) l -> b <> bm /\ b <> rb) -> Iv m -> Iv m'.
Proof using All.
  induction l as [ | [[b lo] hi] l IH ]; intros m m' F N I0; cbn in F; [ injection F as <-; exact I0 | ].
  destruct (Mem.free m b lo hi) as [m1 | ] eqn:E; [ | discriminate F ].
  exact (IH m1 m' F (fun b1 lo1 hi1 X => N b1 lo1 hi1 (or_intror X)) (iv_free _ _ _ _ _ E (N b lo hi (or_introl eq_refl)) I0)).
Qed.
Definition okb (e : env) : Prop := forall x b t, e ! x = Some (b, t) -> Hb b /\ ~ SafeB b.
Lemma iv_vars : forall e0 m vs e m', alloc_variables ge e0 m vs e m' -> Iv m -> okb e0 -> Iv m' /\ okb e /\ forall x, D.memi x (map fst vs) = true \/ (exists p, e0 ! x = Some p) <-> exists p, e ! x = Some p.
Proof using All.
  intros e0 m vs e m' A. induction A as [ e m | e m id ty vars m1 b1 m2 e2 A1 A2 IH ]; intros I0 O0.
  - split; [ exact I0 | split; [ exact O0 | ] ]. intros x. cbn. split; [ intros [H | H]; [ discriminate H | exact H ] | auto ].
  - destruct (iv_alloc _ _ _ _ _ A1 I0) as (I1 & Q1). destruct (IH I1) as (I2 & O2 & X2).
    { intros x b t H. rewrite PTree.gsspec in H. destruct (peq x id); [ injection H as <- <-; exact Q1 | exact (O0 x b t H) ]. }
    split; [ exact I2 | split; [ exact O2 | ] ]. intros x. rewrite <- (X2 x). cbn [map fst D.memi]. rewrite PTree.gsspec. destruct (Pos.eqb_spec x id) as [-> | N]; [ destruct (peq id id); [ | congruence ] | destruct (peq x id); [ congruence | ] ].
    + split; intros _; [ right; eauto | left; reflexivity ].
    + cbn [orb]. tauto.
Qed.

Lemma safe_ptr : forall a v b o, safe a = true -> vc a v -> v = Vptr b o -> SafeB b /\ b <> rb.
Proof. intros a v b o S (P & _) E. pose proof (pc_dn _ _ _ (P b o E)) as Q. destruct a; try discriminate S; first [ exact Q | destruct Q; fail ]. Qed.
Lemma safeU_ptr : forall a v b o, safeU a = true -> vc a v -> v = Vptr b o -> SafeB b.
Proof. intros a v b o S V E. destruct a; try exact (proj1 (safe_ptr _ v b o S V E)). exact (proj1 V b o E). Qed.
Lemma root_ptr : forall a v b o, rootv a = true -> vc a v -> v = Vptr b o -> Ob b.
Proof. intros a v b o S (P & _) E. specialize (P b o E). destruct a; try discriminate S; first [ exact P | destruct P; fail ]. Qed.
Lemma sz_pos : forall ch, 0 < size_chunk ch.
Proof. destruct ch; reflexivity. Qed.
Lemma pr_oth : forall b z b' o, Ho b -> (SafeB b -> SafeB b') -> (gc b z -> b' <> rb) -> pr b z b' o.
Proof. intros b z b' o (A & B & C & D & _) S N. repeat split; try exact S; try exact N; intros; contradiction. Qed.
Lemma store_plain : forall ch m b z v m', Ho b -> (forall b' o, v = Vptr b' o -> SafeB b -> SafeB b') -> (QB b -> np v) -> (forall b' o, v = Vptr b' o -> gc b z -> b' <> rb) -> Mem.store ch m b z v = Some m' -> Iv m -> Iv m'.
Proof using All. intros ch m b z v m' HB S Q N St I0. refine (iv_store _ _ _ _ _ _ St (proj2 (proj2 (proj2 (proj2 HB)))) (or_introl (proj1 HB)) _ Q I0). intros b' o E. exact (pr_oth _ _ _ _ HB (S b' o E) (N b' o E)). Qed.
Lemma assign_ok : forall e L T le m a1 a2 loc ofs bf v2 v m', EE L e -> TT T le -> Iv m -> store_ok W L T a1 a2 = true ->
  eval_lvalue ge e le m a1 loc ofs bf -> eval_expr ge e le m a2 v2 -> sem_cast v2 (typeof a2) (typeof a1) m = Some v -> assign_loc ge (typeof a1) m loc ofs bf v m' -> Iv m'.
Proof using All.
  intros e L T le m a1 a2 loc ofs bf v2 v m' HE HT I0 S Ev1 Ev2 C As. pose proof Ev1 as Ev0. destruct (ex_ok e L T le m HE HT I0) as (X & Y).
  destruct (Y _ _ _ _ Ev1) as (P & B & _). pose proof (X _ _ Ev2) as V2. pose proof (asty_ok _ _ _ _ _ _ C V2) as V. clear X Y Ev1 Ev2.
  unfold store_ok, szc in S. destruct (access_mode (typeof a1)) as [ ch0 | | | ] eqn:AM; try discriminate S.
  remember (al L T a1) as A eqn:EA0. symmetry in EA0. set (a := asty (typeof a1) (ae L T a2)) in *.
  assert (SV : forall b' o, v = Vptr b' o -> safe a = true -> SafeB b' /\ b' <> rb) by (intros b' o E SA; exact (safe_ptr a v b' o SA V E)).
  assert (FIN : Ho loc -> (forall b' o, v = Vptr b' o -> SafeB loc -> SafeB b') -> (QB loc -> np v) -> (forall b' o, v = Vptr b' o -> gc loc (Ptrofs.unsigned ofs) -> b' <> rb) -> Iv m').
  { intros G1 G2 G3 G4. inv As.
    - match goal with K1 : Mem.storev _ _ _ _ = _ |- _ => exact (store_plain _ _ _ _ _ _ G1 G2 G3 G4 K1 I0) end.
    - congruence.
    - match goal with K0 : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv K0 end. match goal with K1 : Mem.storev _ _ _ _ = _ |- _ => refine (store_plain _ _ _ _ _ _ G1 _ _ _ K1 I0) end; [ intros b' o E; discriminate E | intros _ b' o E; discriminate E | intros b' o E; discriminate E ]. }
  assert (FS : SafeB loc /\ loc <> rb -> safe a = true -> Iv m').
  { intros (P1 & P2) SA. apply FIN; [ exact (proj1 (sf_h _ P1 P2)) | intros b' o E _; exact (proj1 (SV b' o E SA)) | intros Q; destruct (HQ _ P1 Q) | intros b' o E _; exact (proj2 (SV b' o E SA)) ]. }
  destruct A as [ z | z | | | | | | z | z | | | | | | ]; try discriminate S.
  3: exact (FS P S).
  3: { destruct P as (P1 & P2 & P3). apply FIN; [ exact (proj1 (sf_h _ P1 P2)) | intros b' o E _; exact (safeU_ptr a v b' o S V E) | intros Q; destruct (HQ _ P1 Q) | intros b' o E G; destruct (ob_gc _ _ (conj P1 (conj P2 P3)) G) ]. }
  3: { destruct P as (-> & _). exact (FS x_a S). }
  3: { destruct P as (-> & ->). apply andb_prop in S as (S & Sv). apply andb_prop in S as (S1 & S2). apply Z.leb_le in S1, S2. destruct x_t as (P1 & P2).
    destruct B as [-> | B]; [ | discriminate B ].
    apply FIN; [ exact (proj1 (sf_h _ P1 P2)) | intros b' o E _; exact (safeU_ptr a v b' o Sv V E) | intros Q; destruct (HQ _ P1 Q) | ].
    intros b' o E G. exfalso. destruct Hrb as (_ & _ & DJ & BD & NC & _). destruct G as [(E1 & E2) | (E1 & _)]; [ | exact (NC _ E1 eq_refl) ].
    assert (U : Ptrofs.unsigned (Ptrofs.add (xo yx) (Ptrofs.repr z)) = Ptrofs.unsigned (xo yx) + z).
    { pose proof (sz_pos ch0). pose proof (Ptrofs.unsigned_range (xo yx)). change Ptrofs.modulus with 4294967296 in *. unfold Ptrofs.add. rewrite (Ptrofs.unsigned_repr z) by (change Ptrofs.max_unsigned with 4294967295; lia). apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. lia. }
    rewrite U in E2. pose proof (sz_pos ch0). destruct DJ as [DJ | DJ]; [ exact (DJ E1) | ]. rewrite <- E2 in DJ. unfold szc in *. rewrite ?AM in *. lia. }
  3: { apply FIN; [ exact (qb_o _ P) | intros b' o E Q; destruct (HQ _ Q P) | intros _ b' o E | intros b' o E _ ]; pose proof (proj1 V b' o E) as X; destruct a; try discriminate S; destruct X. }
  3: { destruct P as ((P & NQ) & NS). apply FIN; [ exact P | intros b' o E Q; destruct (NS Q) | intros Q; destruct (NQ Q) | intros b' o E G; destruct (NS (gc_s _ _ G)) ]. }
  3: { destruct P as (P & NQ). apply orb_prop in S as [S | S].
    { apply FIN; [ exact P | intros b' o E _; exact (proj1 (SV b' o E S)) | intros Q; destruct (NQ Q) | intros b' o E _; exact (proj2 (SV b' o E S)) ]. }
    unfold same in S. destruct a1 as [ | | | | x0 t0 | | | | | | | | | ]; try discriminate S. destruct a as [ | | | | | | | | | | | y0 | | | ]; try discriminate S. apply andb_prop in S as (S1 & S2). apply negb_true_iff in S1. apply Pos.eqb_eq in S2. subst y0. pose proof (HE x0) as X. change (D.memi x0 L = false) in S1. rewrite S1 in X.
    assert (GX : gcls x0 = AX) by (revert EA0; unfold al; cbn [ax fst]; change (D.memi x0 L) with (memi x0 L); rewrite S1; exact (fun q => q)).
    inv Ev0; [ congruence | ]. match goal with X1 : Genv.find_symbol _ x0 = Some loc |- _ => rename X1 into Sx end.
    apply FIN; [ exact P | intros b' o E Q; exact (proj1 V b' o E _ Sx Q) | intros Q; destruct (NQ Q) | intros b' o E [(E1 & _) | (E1 & _)] ]; exfalso.
    - rewrite E1 in Sx. pose proof (proj2 (proj2 (proj2 (proj2 (proj2 Hrb)))) x0 Sx) as ->. vm_compute in GX. discriminate GX.
    - assert (x0 = camera._sMarioCamState) as -> by (eapply Genv.genv_vars_inj; eassumption). vm_compute in GX. discriminate GX. }
  1: destruct B as [-> | B]; [ | discriminate B ]. 2: destruct B as [-> | B]; [ | discriminate B ].
  - destruct P as (-> & ->). inv As; [ | congruence ].
    match goal with K0 : access_mode _ = By_value chunk |- _ => rewrite AM in K0; injection K0 as -> end. match goal with K0 : Mem.storev _ _ _ _ = _ |- _ => rename K0 into St end. cbn [Mem.storev] in St.
    destruct (Z.eqb_spec z 8) as [-> | N8].
    + apply andb_prop in S as (S & Sd). apply andb_prop in S as (S1 & S2). destruct (cast32 _ _ _ _ _ S2 S1 C) as (-> & NU).
      assert (chunk = Mint32) as -> by (destruct (typeof a1) as [ | [ | | | ] ? ? | | | | | | | ]; try discriminate S1; injection AM as <-; reflexivity).
      refine (iv_store8 m v2 m' St _ I0). destruct V2 as (_ & D). destruct (ae L T a2); try discriminate Sd. destruct (D eq_refl) as [E | E]; [ contradiction | exact E ].
    + apply andb_prop in S as (S & Z200). apply andb_prop in S as (S & Z0). apply andb_prop in S as (S & _). apply andb_prop in S as (SW & SR). apply Z.leb_le in Z200, Z0. rewrite forallb_forall in SW.
      assert (U : Ptrofs.unsigned (Ptrofs.repr z) = z) by (apply Ptrofs.unsigned_repr; pose proof (sz_pos chunk); change Ptrofs.max_unsigned with 4294967295; lia). rewrite U in St.
      assert (WW : forall w, In w W -> z + size_chunk chunk <= fst w \/ fst w + snd w <= z) by (intros w Hw; specialize (SW w Hw); apply orb_prop in SW as [Q | Q]; apply Z.leb_le in Q; auto).
      refine (iv_store _ _ _ _ _ _ St (proj1 d_rb) (or_intror WW) _ (fun Q => False_ind _ (qb_bm Q)) I0).
      intros b' o E. pose proof d_bg as (D1 & D2 & D3 & _). assert (NS : ~ SafeB bm) by (intros Q; destruct (sf_h _ Q (proj1 d_rb)) as ((Q' & _) & _); exact (Q' eq_refl)).
      assert (RT0 : In z SROOTS -> z <> 144 /\ Ob b').
      { intros HR. apply orb_prop in SR as [SR | SR]; [ exfalso; apply negb_true_iff in SR; assert (existsb (Z.eqb z) SROOTS = true) by (apply existsb_exists; exists z; split; [ exact HR | apply Z.eqb_refl ]); congruence | ].
        apply andb_prop in SR as (S1 & S2). apply negb_true_iff in S1. apply Z.eqb_neq in S1. exact (conj S1 (root_ptr a v b' o S2 V E)). }
      split; [ intros Q; contradiction | ]. split; [ intros _ HR _; exact (proj2 (RT0 HR)) | ]. split; [ intros Q; contradiction | ].
      split; [ intros _ -> | split; [ intros Q; contradiction | split; [ intros Q; contradiction | split; [ intros _ -> | intros G; destruct (NS (gc_s _ _ G)) ] ] ] ]; exfalso.
      * pose proof (sz_pos chunk). destruct (WW (160,4) ltac:(destruct HW as [-> | ->]; cbn; auto 10)) as [Q | Q]; cbn [fst snd] in Q; lia.
      * exact (proj1 (RT0 ltac:(cbn; auto 10)) eq_refl).
  - destruct P as (-> & ->). inv As; [ | congruence ].
    match goal with K0 : access_mode _ = By_value chunk |- _ => rewrite AM in K0; injection K0 as -> end. match goal with K0 : Mem.storev _ _ _ _ = _ |- _ => rename K0 into St end. cbn [Mem.storev] in St.
    apply andb_prop in S as (S & Z200). apply andb_prop in S as (Z0 & S). apply Z.leb_le in Z200, Z0.
    assert (U : Ptrofs.unsigned (Ptrofs.repr z) = z) by (apply Ptrofs.unsigned_repr; pose proof (sz_pos chunk); change Ptrofs.max_unsigned with 4294967295; lia). rewrite U in St.
    pose proof d_bg as (D1 & D2 & D3 & D4 & D5 & D6). refine (iv_store _ _ _ _ _ _ St (proj2 d_rb) (or_introl (fun E => D2 (eq_sym E))) _ (fun Q => False_ind _ (qb_ab Q)) I0).
    intros b' o E. assert (NS : ~ SafeB ab) by (intros Q; destruct (sf_h _ Q (proj2 d_rb)) as ((_ & _ & Q' & _) & _); exact (Q' eq_refl)).
    assert (N8 : z <> 8) by (intros ->; pose proof (sz_pos chunk); apply orb_prop in S as [Q | Q]; apply Z.leb_le in Q; lia).
    repeat split; intros; try contradiction; try congruence. match goal with G : gc _ _ |- _ => destruct (NS (gc_s _ _ G)) end.
Qed.

Lemma psd_run : forall e L T le m a b t1 le1 m1 o1 t2 le2 m2 out, psd L T a b = true -> EE L e -> TT T le -> Iv m -> exec_stmt function_entry2 ge e le m a t1 le1 m1 o1 -> o1 = Out_normal /\
  (exec_stmt function_entry2 ge e le1 m1 b t2 le2 m2 out -> Iv m2 /\ TT T le2 /\ out = Out_normal).
Proof using All.
  intros e L T le m a b t1 le1 m1 o1 t2 le2 m2 out P HE HT I0 X. unfold psd in P.
  repeat match type of P with match ?x with _ => _ end = true => destruct x; try discriminate P end.
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as (? & ?) end.
  repeat match goal with H : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in H; subst end.
  inv X. split; [ reflexivity | intros X2 ].
  rename H1 into CG. apply aveq_ok in H0. apply negb_true_iff in H2.
  pose proof (HE i2) as Lf. change (D.memi i2 L = true) in H3. rewrite H3 in Lf. destruct Lf as (bf0 & tf & Ef & (Of & NQf) & NSf).
  pose proof (HE i0) as Lg. change (D.memi i0 L = false) in H2. rewrite H2 in Lg.
  assert (Eg : exists bg, Genv.find_symbol ge i0 = Some bg /\ v2 = Vptr bg Ptrofs.zero).
  { inv H6; [ | match goal with X : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv X end ]. match goal with X : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv X; [ congruence | eauto ] end. }
  destruct Eg as (bg & Sg & ->). assert (v = Vptr bg Ptrofs.zero) as -> by (cbn in H10; injection H10 as <-; reflexivity).
  assert (HG : Hb bg) by (pose proof (gcls_ok i0 bg Sg) as Q; destruct (gcls i0); try discriminate CG; [ exact (proj1 Q) | exact Q ]).
  inv H5; [ | congruence ]. match goal with X : e ! i2 = Some (?l, _) |- _ => rewrite Ef in X; injection X as <- _ end.
  inv H16; match goal with X : access_mode _ = _ |- _ => cbn in X; try discriminate X; injection X as <- end.
  match goal with X : Mem.storev _ _ _ _ = _ |- _ => cbn [Mem.storev] in X; rename X into St end.
  assert (I1 : Iv m1) by (refine (store_plain _ _ _ _ _ _ Of (fun _ _ _ Q => False_ind _ (NSf Q)) (fun Q => False_ind _ (NQf Q)) (fun _ _ _ G => False_ind _ (NSf (gc_s _ _ G))) St I0)).
  pose proof (Mem.load_store_same _ _ _ _ _ _ St) as Ld. change (Val.load_result Mptr (Vptr bg Ptrofs.zero)) with (Vptr bg Ptrofs.zero) in Ld.
  inv X2; [ | match goal with X : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv X; congruence end ].
  match goal with X : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv X end.
  match goal with X : eval_expr _ _ _ _ (Evar _ _) ?w |- _ => assert (w = Vptr bg Ptrofs.zero) as -> end.
  { match goal with X : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv X end. match goal with X : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv X; [ | congruence ] end.
    match goal with X : e ! i2 = Some (?l, _), Y : e ! i2 = _ |- _ => rewrite X in Y; injection Y as <- _ end.
    match goal with X : deref_loc _ _ _ _ _ _ |- _ => inv X; match goal with X : access_mode _ = _ |- _ => cbn in X; try discriminate X; injection X as <- end end. cbn [Mem.loadv] in *.
    congruence. }
  assert (T1 : TT T (PTree.set i4 (Vptr bg Ptrofs.zero) le1)) by (intros y w G1; rewrite PTree.gsspec in G1; destruct (peq y i4) as [-> | ]; [ rewrite H0; split; [ intros; exact I | discriminate ] | exact (HT y w G1) ]).
  match goal with X : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv X end. split; [ | split; [ exact T1 | reflexivity ] ].
  match goal with X : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => assert (LB : loc = bg) end.
  { match goal with X : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv X end;
      match goal with X : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv X end; match goal with X : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv X end;
      match goal with X : deref_loc _ _ _ _ _ _ |- _ => inv X; match goal with X : access_mode _ = _ |- _ => cbn in X; try discriminate X end end;
      match goal with X : eval_expr _ _ _ _ (Etempvar _ _) (Vptr _ _) |- _ => inv X; [ | match goal with X : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv X end ] end;
      match goal with X : (PTree.set _ _ _) ! _ = _ |- _ => rewrite PTree.gss in X; congruence end. }
  subst loc. match goal with X : sem_cast _ _ (typeof (Efield _ _ _)) _ = Some ?w |- _ => assert (NP : np w) by (intros b' o' ->; destruct (cast_ptr _ _ _ _ _ _ X) as (_ & Z); discriminate Z) end.
  match goal with X : assign_loc _ _ _ _ _ _ _ _ |- _ => inv X end.
  - match goal with X : Mem.storev _ _ _ _ = Some m2 |- _ => exact (store_plain _ _ _ _ _ _ (proj1 HG) (fun b' o E => False_ind _ (NP b' o E)) (fun _ => NP) (fun b' o E => False_ind _ (NP b' o E)) X I1) end.
  - match goal with X : access_mode _ = _ |- _ => discriminate X end.
  - match goal with K0 : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv K0 end.
Qed.
(* ---- runs ---- *)
Section RUN.
Notation evf := (eval_funcall function_entry2 ge).
Variable RT : ident -> list av -> av.
Variable ok : ident * list av -> Prop.
Definition resolves (f : ident) (fd : Clight.fundef) : Prop := exists b, Genv.find_symbol ge f = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd.
Definition rty (fd : Clight.fundef) : type := match type_of_fundef fd with Tfunction _ t _ => t | _ => Tvoid end.
Definition rcl (t : type) (a : av) : av := if small t then AN else weak a.
(* a contract of a function for the classes l of its arguments *)
Definition FG (f : ident) (l : list av) (fd : Clight.fundef) : Prop := forall vs m t m' vr, evf m fd vs t m' vr -> Forall2 vc l vs -> Iv m -> Iv m' /\ vc (rcl (rty fd) (RT f l)) vr.
(* a call that is allowed has a checked body or a contract *)
Hypothesis Hok : forall f l, ok (f, l) -> forall fd, resolves f fd ->
  (exists fn, fd = Internal fn /\ pb (ckf W RT fn l (RT f l)) = [] /\ forall c, In c (cl (ckf W RT fn l (RT f l))) -> ok c) \/ FG f l fd.
Lemma ind_ok : forall vf fd t, Genv.find_funct ge vf = Some fd -> type_of_fundef fd = t -> IND t <> [] -> exists g, In g (IND t) /\ resolves g fd.
Proof using H12.
  intros vf fd t F Ty N. destruct (Genv.find_funct_inv _ _ F) as (b & ->). rewrite Genv.find_funct_find_funct_ptr in F. apply Genv.find_funct_ptr_iff in F.
  destruct (Genv.find_def_inversion _ _ F) as (id & Hin). pose proof H12 as H0. unfold linked12 in H0.
  assert (Hnr : list_norepet (prog_defs_names lp)) by (apply (InitMemSat.link_chain_norepet tu_rest mario.prog lp); [ discriminate | exact H0 ]).
  assert (Hdm : (prog_defmap lp) ! id = Some (Gfun fd)) by (apply prog_defmap_norepet; assumption).
  assert (Q : exists q, In q ObjTable.lprogs /\ (prog_defmap q) ! id = Some (Gfun fd)).
  { destruct (CameraModeBody.link_chain_def_origin _ _ _ _ _ H0 Hdm) as [Hq | (q & Hq & Hqd)]; [ exists mario.prog; split; [ left; reflexivity | exact Hq ] | exists q; split; [ right; exact Hq | exact Hqd ] ]. }
  destruct Q as (q & Iq & Dq). exists id. split.
  - assert (O : In id (ofty t)).
    { unfold ofty. apply nodup_In. apply in_flat_map. exists (prog_defmap q). split; [ exact (in_map (fun p : Clight.program => prog_defmap p) _ _ Iq) | ].
      apply in_flat_map. exists (id, Gfun fd). split; [ exact (PTree.elements_correct _ _ Dq) | ]. cbn [fst snd]. rewrite Ty. destruct (type_eq t t); [ left; reflexivity | congruence ]. }
    unfold IND in *. destruct (type_eq t CAMTY) as [-> | ]; [ rewrite camf_eq; exact O | ]. destruct (type_eq t INTTY) as [-> | ]; [ rewrite intf_eq; exact O | ]. destruct (type_eq t ACTTY) as [-> | ]; [ rewrite actf_eq; exact O | congruence ].
  - destruct (proj1 (Genv.find_def_symbol _ _ _) Hdm) as (b' & Hs' & Hd'). exists b'. split; [ exact Hs' | ]. rewrite Genv.find_funct_find_funct_ptr. apply Genv.find_funct_ptr_iff. exact Hd'.
Qed.
Definition CR (r : res) : Prop := pb r = [] /\ forall c, In c (cl r) -> ok c.
Lemma cr_app : forall a b, CR (app a b) -> CR a /\ CR b.
Proof. intros a b (P & Q). cbn [app pb cl] in *. apply app_eq_nil in P as (P1 & P2). split; (split; [ assumption | intros c I0; apply Q; apply in_or_app; auto ]). Qed.
Lemma app_cr : forall a b, CR a -> CR b -> CR (app a b).
Proof. intros a b (P1 & Q1) (P2 & Q2). split; cbn [app pb cl]; [ rewrite P1, P2; reflexivity | intros c I0; apply in_app_or in I0 as [I0 | I0]; auto ]. Qed.
Lemma ck_seq : forall L T r l, CR (ckl W RT r L T l) -> CR (ck W RT r L T (seq_of_labeled_statement l)).
Proof. intros L T r. induction l as [ | c s l IH ]; intros H; [ exact H | ]. cbn [ckl] in H. apply cr_app in H as (A & B). cbn [seq_of_labeled_statement ck]. destruct (psd L T s _); [ split; [ reflexivity | intros ? [ ] ] | exact (app_cr _ _ A (IH B)) ]. Qed.
Lemma ck_sel : forall L T r n l, CR (ckl W RT r L T l) -> CR (ckl W RT r L T (select_switch n l)).
Proof.
  intros L T r n l H. unfold select_switch.
  assert (D : CR (ckl W RT r L T (select_switch_default l))).
  { induction l as [ | [c | ] s l IH ]; cbn [select_switch_default]; [ exact H | cbn [ckl] in H; apply cr_app in H as (_ & B); exact (IH B) | exact H ]. }
  assert (C : forall l', select_switch_case n l = Some l' -> CR (ckl W RT r L T l')).
  { clear D. induction l as [ | [c | ] s l IH ]; intros l' E; cbn [select_switch_case] in E; [ discriminate E | | cbn [ckl] in H; apply cr_app in H as (_ & B); exact (IH B l' E) ].
    destruct (zeq c n); [ injection E as <-; exact H | cbn [ckl] in H; apply cr_app in H as (_ & B); exact (IH B l' E) ]. }
  destruct (select_switch_case n l) as [ l' | ]; [ exact (C l' eq_refl) | exact D ].
Qed.
Lemma chk_nil : forall b s, chkb b s = [] -> b = true.
Proof. intros [ | ] s H; [ reflexivity | discriminate H ]. Qed.
Lemma tt_set : forall T le x v, TT T le -> vc (gt T x) v -> TT T (PTree.set x v le).
Proof. intros T le x v H V y w G. rewrite PTree.gsspec in G. destruct (peq y x) as [-> | N]; [ injection G as <-; exact V | exact (H y w G) ]. Qed.
Lemma wid_ok : forall t a v, vc a v -> vc (wid t a) v.
Proof.
  intros t a v H. destruct t; try exact H. destruct a; try exact H.
  - exact (le_ok AN AO v eq_refl H). - exact (le_ok AD AO v eq_refl H).
Qed.
Lemma args_ok : forall e L T le m, EE L e -> TT T le -> Iv m -> forall al ts vs, eval_exprlist ge e le m al ts vs ->
  Forall2 vc (map (fun x => wid (fst x) (asty (fst x) (ae L T (snd x)))) (combine ts al)) vs.
Proof using All.
  intros e L T le m HE HT I0 al ts vs H. induction H; [ constructor | ]. cbn [combine map fst snd]. constructor; [ | assumption ].
  apply wid_ok. eapply asty_ok; [ eassumption | ]. exact (proj1 (ex_ok e L T le m HE HT I0) _ _ ltac:(eassumption)).
Qed.
Lemma bind_ok : forall T ps l vs le0 le, les T ps l = true -> Forall2 vc l vs -> bind_parameter_temps ps vs le0 = Some le -> TT T le0 -> TT T le.
Proof using All.
  intros T. induction ps as [ | [x t] ps IH ]; intros [ | a l ] vs le0 le H F B H0; cbn [les] in H; try discriminate H; inv F; cbn [bind_parameter_temps] in B; [ injection B as <-; exact H0 | ].
  apply andb_prop in H as (H1 & H2). eapply IH; [ exact H2 | eassumption | exact B | ]. apply tt_set; [ exact H0 | ]. eapply le_ok; [ exact H1 | assumption ].
Qed.
Lemma undef_ok : forall T l, TT T (create_undef_temps l).
Proof.
  intros T l x v. revert v. induction l as [ | [y t] l IH ]; intros v G; cbn [create_undef_temps] in G; [ rewrite PTree.gempty in G; discriminate G | ].
  rewrite PTree.gsspec in G. destruct (peq x y); [ injection G as <-; apply undef_vc' | exact (IH v G) ].
Qed.
Lemma weak_ok : forall a v, vc a v -> vc (weak a) v.
Proof. intros a v H. destruct a; try exact H. exact (le_ok AD AN v eq_refl H). Qed.
Definition RO (r : av) (out : outcome) : Prop := forall v ty, out = Out_return (Some (v, ty)) -> vc r v.
Definition PS (e : env) (le : temp_env) (m : mem) (s : statement) (t : trace) (le' : temp_env) (m' : mem) (out : outcome) : Prop :=
  forall L T r, EE L e -> TT T le -> Iv m -> CR (ck W RT r L T s) -> Iv m' /\ TT T le' /\ RO r out.
Definition PF (m : mem) (fd : Clight.fundef) (vs : list val) (t : trace) (m' : mem) (vr : val) : Prop :=
  forall f l, ok (f, l) -> resolves f fd -> Forall2 vc l vs -> Iv m -> Iv m' /\ vc (rcl (rty fd) (RT f l)) vr.
Lemma ro_lp : forall r o o', out_break_or_return o o' -> RO r o -> RO r o'.
Proof. intros r o o' H R. inv H; [ intros v ty E; discriminate E | exact R ]. Qed.
Theorem run_ok : (forall e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> PS e le m s t le' m' out) /\
  (forall m fd vs t m' vr, evf m fd vs t m' vr -> PF m fd vs t m' vr).
Proof using All.
  apply (exec_stmt_funcall_ind function_entry2 ge PS PF).
  - intros e le m L T r HE HT I0 C. split; [ exact I0 | split; [ exact HT | discriminate ] ].
  - intros e le m a1 a2 loc ofs bf v2 v m' E1 E2 Ca As L T r HE HT I0 (C & _). cbn [ck pb] in C. apply chk_nil in C.
    split; [ exact (assign_ok e L T le m a1 a2 loc ofs bf v2 v m' HE HT I0 C E1 E2 Ca As) | split; [ exact HT | discriminate ] ].
  - intros e le m id a v E1 L T r HE HT I0 (C & _). cbn [ck pb] in C. apply chk_nil in C.
    split; [ exact I0 | split; [ | discriminate ] ]. apply tt_set; [ exact HT | ]. exact (le_ok _ _ _ C (proj1 (ex_ok e L T le m HE HT I0) _ _ E1)).
  - intros e le m o a al tyargs tyres cc vf vargs fd t m' vres Cf E1 E2 Ff Ty Ev IH L T r HE HT I0 C.
    assert (AA : (exists g tg, a = Evar g tg) \/ ck W RT r L T (Scall o a al) = R (chkb (match IND (fty (typeof a)) with [] => false | _ => true end && match o with Some x => aveq (gt T x) AT | None => true end) ("indirect " ++ D.sh a)) (map (fun g => (g, args L T a al)) (IND (fty (typeof a)))))
      by (destruct a; first [ left; do 2 eexists; reflexivity | right; reflexivity ]).
    destruct AA as [ (g & tg & ->) | AA ].
    2: { rewrite AA in C. destruct C as (C & Q). cbn [pb cl] in C, Q. apply chk_nil in C. apply andb_prop in C as (C1 & C2).
      assert (FT : fty (typeof a) = Tfunction tyargs tyres cc) by (destruct (typeof a) as [ | | | | [ ] | | | | ]; try discriminate Cf; injection Cf as -> -> ->; reflexivity).
      rewrite FT in *. destruct (ind_ok vf fd _ Ff Ty ltac:(intros E; rewrite E in C1; discriminate C1)) as (g & Ig & R).
      assert (AV : Forall2 vc (args L T a al) vargs) by (unfold args; rewrite FT; exact (args_ok e L T le m HE HT I0 al tyargs vargs E2)).
      destruct (IH g (args L T a al) (Q _ (in_map _ _ _ Ig)) R AV I0) as (I1 & _). split; [ exact I1 | split; [ | discriminate ] ].
      destruct o as [ x | ]; [ | exact HT ]. cbn [set_opttemp]. apply tt_set; [ exact HT | ]. apply aveq_ok in C2. rewrite C2. split; [ intros; exact I | discriminate ]. }
    destruct C as (C & Q). cbn [ck pb cl] in C, Q. apply chk_nil in C.
    apply andb_prop in C as (C & Cx). apply andb_prop in C as (C1 & C2). apply negb_true_iff in C1. cbn [typeof] in *. destruct tg as [ | | | | | | ts tr cc' | | ]; try discriminate C2. cbn in Cf. injection Cf as -> -> ->.
    assert (R : resolves g fd).
    { pose proof (HE g) as X. rewrite C1 in X. inv E1. match goal with X1 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X1; [ congruence | ] end.
      match goal with X1 : deref_loc _ _ _ _ _ _ |- _ => inv X1; try (match goal with X2 : access_mode _ = _ |- _ => discriminate X2 end) end. eexists; split; eassumption. }
    destruct (IH g (args L T (Evar g (Tfunction tyargs tyres cc)) al) (Q _ (or_introl eq_refl)) R (args_ok e L T le m HE HT I0 al tyargs vargs E2) I0) as (I1 & V).
    split; [ exact I1 | split; [ | discriminate ] ]. destruct o as [ x | ]; [ | exact HT ]. cbn [set_opttemp]. apply tt_set; [ exact HT | ]. refine (le_ok _ _ _ Cx _).
    unfold rty in V. rewrite Ty in V. exact V.
  - intros. intros L T r HE HT I0 (C & _). discriminate C.
  - intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out X1 IH1 X2 IH2 L T r HE HT I0 C. cbn [ck] in C. destruct (psd L T s1 s2) eqn:PD.
    { destruct (psd_run e L T le m s1 s2 t1 le1 m1 _ t2 le2 m2 out PD HE HT I0 X1) as (_ & Z1). destruct (Z1 X2) as (Z2 & Z3 & ->). split; [ exact Z2 | split; [ exact Z3 | discriminate ] ]. }
    apply cr_app in C as (C1 & C2).
    destruct (IH1 L T r HE HT I0 C1) as (I1 & T1 & _). exact (IH2 L T r HE T1 I1 C2).
  - intros e le m s1 s2 t1 le1 m1 out X1 IH1 N1 L T r HE HT I0 C. cbn [ck] in C. destruct (psd L T s1 s2) eqn:PD.
    { destruct (psd_run e L T le m s1 s2 t1 le1 m1 _ t1 le1 m1 out PD HE HT I0 X1) as (Z1 & _). destruct (N1 Z1). }
    apply cr_app in C as (C1 & C2). exact (IH1 L T r HE HT I0 C1).
  - intros e le m a s1 s2 v1 b t le' m' out _ _ _ IH L T r HE HT I0 C. cbn [ck] in C. apply cr_app in C as (C1 & C2). destruct b; [ exact (IH L T r HE HT I0 C1) | exact (IH L T r HE HT I0 C2) ].
  - intros e le m L T r HE HT I0 C. split; [ exact I0 | split; [ exact HT | discriminate ] ].
  - intros e le m a v E1 L T r HE HT I0 (C & _). cbn [ck pb] in C. apply chk_nil in C. split; [ exact I0 | split; [ exact HT | ] ].
    intros v0 ty E. injection E as <- <-. exact (le_ok _ _ _ C (proj1 (ex_ok e L T le m HE HT I0) _ _ E1)).
  - intros e le m L T r HE HT I0 C. split; [ exact I0 | split; [ exact HT | discriminate ] ].
  - intros e le m L T r HE HT I0 C. split; [ exact I0 | split; [ exact HT | discriminate ] ].
  - intros e le m s1 s2 t le' m' out' out _ IH O L T r HE HT I0 C. cbn [ck] in C. apply cr_app in C as (C1 & C2). destruct (IH L T r HE HT I0 C1) as (I1 & T1 & R). split; [ exact I1 | split; [ exact T1 | exact (ro_lp _ _ _ O R) ] ].
  - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out _ IH1 _ _ IH2 O L T r HE HT I0 C. cbn [ck] in C. apply cr_app in C as (C1 & C2).
    destruct (IH1 L T r HE HT I0 C1) as (I1 & T1 & _). destruct (IH2 L T r HE T1 I1 C2) as (I2 & T2 & R). split; [ exact I2 | split; [ exact T2 | exact (ro_lp _ _ _ O R) ] ].
  - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out _ IH1 _ _ IH2 _ IH3 L T r HE HT I0 C. pose proof C as C0. cbn [ck] in C. apply cr_app in C as (C1 & C2).
    destruct (IH1 L T r HE HT I0 C1) as (I1 & T1 & _). destruct (IH2 L T r HE T1 I1 C2) as (I2 & T2 & _). exact (IH3 L T r HE T2 I2 C0).
  - intros e le m a t v n sl le1 m1 out _ _ _ IH L T r HE HT I0 C. cbn [ck] in C. destruct (IH L T r HE HT I0 (ck_seq _ _ _ _ (ck_sel _ _ _ n _ C))) as (I1 & T1 & R).
    split; [ exact I1 | split; [ exact T1 | ] ]. intros v0 ty E. destruct out; cbn in E; try discriminate E. exact (R v0 ty E).
  - intros m fn vargs t e le1 le2 m1 m2 out vres m3 En Ex IH Or Fr f l O R F I0.
    destruct (Hok f l O _ R) as [(fn' & E & P & Q) | G]; [ | exact (G vargs m t m3 vres (eval_funcall_internal _ _ _ _ _ _ _ _ _ _ _ _ _ _ En Ex Or Fr) F I0) ].
    injection E as <-. unfold ckf in P, Q. cbn [pb cl] in P, Q. apply app_eq_nil in P as (P1 & P2). apply chk_nil in P1.
    set (T := infer RT fn l) in *. clearbody T. inv En. match goal with A : alloc_variables _ _ _ _ _ _ |- _ => destruct (iv_vars _ _ _ _ _ A I0 (fun x b t H => ltac:(rewrite PTree.gempty in H; discriminate H))) as (I1 & O1 & X1) end.
    assert (HE : EE (map fst (fn_vars fn)) e).
    { intros x. specialize (X1 x). destruct (D.memi x (map fst (fn_vars fn))) eqn:M.
      - destruct (proj1 X1 (or_introl eq_refl)) as ([b t0] & E). exists b, t0. split; [ exact E | exact (O1 x b t0 E) ].
      - destruct (e ! x) as [p | ] eqn:E; [ | reflexivity ]. destruct (proj2 X1 (ex_intro _ p eq_refl)) as [Z1 | (p' & Z1)]; [ discriminate Z1 | rewrite PTree.gempty in Z1; discriminate Z1 ]. }
    match goal with B : bind_parameter_temps _ _ _ = Some _ |- _ => pose proof (bind_ok T _ _ _ _ _ P1 F B (undef_ok T _)) as T1 end.
    destruct (IH _ T (RT f l) HE T1 I1 (conj P2 Q)) as (I2 & _ & RR). split.
    + refine (iv_free_list _ _ _ Fr _ I2). intros b lo hi X. unfold blocks_of_env in X. apply in_map_iff in X as ([x [b0 t0]] & E & X). unfold block_of_binding in E. injection E as -> _ _.
      apply PTree.elements_complete in X. destruct (proj1 (proj1 (O1 x b t0 X))) as (Y1 & _ & _ & _ & Y2). exact (conj Y1 Y2).
    + unfold rty. cbn [type_of_fundef]. unfold type_of_function. clear - Or RR. unfold outcome_result_value in Or. destruct out as [ | | | [[v0 ty] | ] ]; try contradiction.
      * destruct (fn_return fn); try contradiction. rewrite Or. apply undef_vc'.
      * destruct Or as (_ & Or). pose proof (asty_ok _ _ _ _ _ _ Or (RR v0 ty eq_refl)) as V. unfold rcl, asty in *. destruct (small (fn_return fn)); [ exact V | ]. unfold weak. destruct (RT f l); exact V.
      * destruct (fn_return fn); try contradiction. rewrite Or. apply undef_vc'.
  - intros m ef targs tres cc vargs t vres m' Ec f l O R F I0. destruct (Hok f l O _ R) as [(fn' & E & _) | G]; [ discriminate E | ]. exact (G vargs m t m' vres ltac:(econstructor; exact Ec) F I0).
Qed.
End RUN.
End SD.

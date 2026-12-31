(* ======================================================================= *)
(* DrawText.v (unwired: waits for the drawing calls in the frame,            *)
(* docs/drawing-plan.md) -- print_text on any HUD literal and                *)
(* print_text_fmt_int on "%d", "%0d" and "%02d" keep the labels' invariant JX *)
(* and write only the pool, the label slots and the count (SR).              *)
(*   mi       the memory at the call                                         *)
(*   St m     JC, and nothing valid in mi outside SR has changed             *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool Permutation.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require hud print memory.
From SM64.Proofs Require LocalVarsSurface.
From SM64.Proofs.WMotRRequiresA Require PollFlank.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs.WMotRRequiresA Require Import WpKit DrawPool DrawFmt.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk DrawHud DrawLabels.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.

(* an assignment whose value does not matter, and a call whose arguments are inverted by hand *)
Lemma wp_sta : forall ge e a1 a2 ch b z (Q : post) L m, (forall le, agree L le -> LVs ge e le m a1 b z) -> access_mode (typeof a1) = By_value ch ->
  0 <= z <= 4294967295 -> (forall v m', Mem.store ch m b z v = Some m' -> Q Out_normal L m') -> wp ge e (Sassign a1 a2) Q L m.
Proof.
  intros ge e a1 a2 ch b z Q L m HL AM Hz H le t le' m' out A X. inv X. exists L. split; [ exact A | ].
  match goal with E1 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (HL _ A _ _ _ E1) as (-> & -> & ->) end.
  match goal with S : assign_loc _ _ _ _ _ _ _ _ |- _ => inv S; [ | congruence ] end.
  match goal with A1 : access_mode _ = By_value ?c |- _ => assert (c = ch) by congruence; subst c end.
  match goal with S : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in S; rewrite Ptrofs.unsigned_repr in S by (change Ptrofs.max_unsigned with 4294967295; lia); exact (H _ _ S) end.
Qed.
Lemma wp_callx : forall ge e opt g targs tres cc al (Q : post) L m, e ! g = None ->
  (forall le vargs vres m', agree L le -> eval_exprlist ge e le m al targs vargs -> calls ge g vargs m vres m' ->
     Q Out_normal (match opt with Some x => up x vres L | None => L end) m') ->
  wp ge e (Scall opt (Evar g (Tfunction targs tres cc)) al) Q L m.
Proof.
  intros ge e opt g targs tres cc al Q L m He H le t le' m' out A X. inv X.
  match goal with C : classify_fun _ = _ |- _ => cbn in C; injection C as <- <- <- end.
  exists (match opt with Some x => up x vres L | None => L end). split.
  - destruct opt; [ exact (agree_up _ _ _ _ A) | exact A ].
  - match goal with E : eval_exprlist _ _ _ _ _ _ _ |- _ => apply (H _ _ _ _ A E) end.
    match goal with E : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv E end.
    match goal with E : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv E; [ congruence | ] end.
    match goal with E : deref_loc _ _ _ _ _ _ |- _ => inv E; cbn in *; try discriminate end.
    eexists _, _, _. eauto.
Qed.
Notation TL := (Tstruct PR._TextLabel noattr).
Lemma FX : fo1 (prog_comp_env PR.prog) PR._TextLabel PR._x 0 = true. Proof. vm_compute. reflexivity. Qed.
Lemma FY : fo1 (prog_comp_env PR.prog) PR._TextLabel PR._y 4 = true. Proof. vm_compute. reflexivity. Qed.
Lemma FL : fo1 (prog_comp_env PR.prog) PR._TextLabel PR._length 8 = true. Proof. vm_compute. reflexivity. Qed.
Lemma FB : fo1 (prog_comp_env PR.prog) PR._TextLabel PR._buffer 10 = true. Proof. vm_compute. reflexivity. Qed.
Lemma TZ : sz1 (prog_comp_env PR.prog) PR._TextLabel 60 = true. Proof. vm_compute. reflexivity. Qed.
(* a slot of sTextLabels *)
Definition slot (t : ident) (ty : type) : expr := Ebinop Oadd (Evar PR._sTextLabels (tarray (tptr TL) 52)) (Etempvar t ty) (tptr (tptr TL)).
Lemma s_add : forall ge b j m v ty, ty = tshort \/ ty = tint -> 0 <= j <= 52 ->
  sem_binary_operation ge Oadd (Vptr b (Ptrofs.repr 0)) (tarray (tptr TL) 52) (Vint (Int.repr j)) ty m = Some v -> v = Vptr b (Ptrofs.repr (4 * j)).
Proof.
  intros ge b j m v ty T Hj H. destruct T as [ -> | -> ]; cbn in H; injection H as <-; f_equal; rewrite Ptrofs.add_zero_l; unfold Ptrofs.mul, Ptrofs.of_ints; rewrite Int.signed_repr by num;
    rewrite (Ptrofs.unsigned_repr j) by num; reflexivity.
Qed.

Definition BD : list (ident * Clight.function) := [(memory._mem_pool_alloc, memory.f_mem_pool_alloc); (memory._mem_pool_free, memory.f_mem_pool_free);
  (PR._parse_width_field, PR.f_parse_width_field); (PR._format_integer, PR.f_format_integer); (PR._int_pow, PR.f_int_pow)].
Definition GN : list ident := own ++ map fst BD.
Lemma gn_in : forall g, existsb (Pos.eqb g) GN = true -> In g GN.
Proof. intros g H. apply existsb_exists in H as (x & I & E). apply Pos.eqb_eq in E. subst x. exact I. Qed.

Lemma forallb_not_in : forall (x : ident) l, forallb (fun y => negb (Pos.eqb x y)) l = true -> ~ In x l.
Proof. intros x l H I. rewrite forallb_forall in H. specialize (H _ I). rewrite Pos.eqb_refl in H. discriminate H. Qed.

Section TXT.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Hypothesis Hcs : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Hypothesis Hcm : forall id co, (prog_comp_env memory.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Hypothesis Hcp : forall id co, (prog_comp_env PR.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Hypothesis Hbd : forall g f, In (g, f) BD -> exists b, Genv.find_symbol ge g = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f).
  Hypothesis Hex : forall g, In g own -> exists b, Genv.find_symbol ge g = Some b.
  Variables (pb : block) (pa N : Z).
  Hypothesis Hr : 0 <= pa /\ 0 <= N /\ pa + 16 + N <= 4294967295.
  Hypothesis Np : forall g, In g own -> Genv.find_symbol ge g <> Some pb.
  Notation ptr z := (Vptr pb (Ptrofs.repr z)).
  Notation JC := (JC lp pb pa N).
  Notation SR := (SR lp pb pa N).
  Lemma body_of : forall g f b fd, In (g, f) BD -> Genv.find_symbol ge g = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> fd = Internal f.
  Proof. intros g f b fd I S F. destruct (Hbd _ _ I) as (b' & S' & F'). congruence. Qed.

  Section CALL.
    Variable mi : mem.
    Hypothesis Vg : forall g b, In g own -> Genv.find_symbol ge g = Some b -> Mem.valid_block mi b.
    Hypothesis Vp : Mem.valid_block mi pb.
    Definition KP (b : block) (z : Z) : Prop := Mem.valid_block mi b /\ ~ SR b z.
    Definition St (m : mem) (live L : list (Z * Z)) (n : Z) : Prop := JC m live L n /\ Mem.unchanged_on KP mi m.
    Lemma st_gen : forall P m m' live L n, Mem.unchanged_on P m m' -> (forall z, pa <= z < pa + 16 + N -> hdr live z -> P pb z) ->
      (forall g b z, In g own -> Genv.find_symbol ge g = Some b -> P b z) -> (forall b z, KP b z -> P b z) -> St m live L n -> St m' live L n.
    Proof.
      intros P m m' live L n U H1 H2 H3 (J & K). split; [ exact (JC_off lp pb pa N Hr _ _ _ _ _ _ U H1 H2 J) | ]. apply (Mem.unchanged_on_trans _ _ _ _ K).
      eapply Mem.unchanged_on_implies; [ exact U | ]. intros b z Hb _. exact (H3 _ _ Hb).
    Qed.
    Lemma chunk_in : forall m live L n a s, St m live L n -> In (a, s) live -> pa + 16 <= a /\ 68 <= s /\ a + s <= pa + 16 + N.
    Proof.
      intros m live L n a s (J & _) I. destruct (c_pst _ _ _ _ _ _ _ _ J) as (free & _ & (W & _) & _). rewrite Forall_forall in W. pose proof (W _ (in_or_app _ _ _ (or_introl I))) as R. unfold rng in R.
      pose proof (proj1 (Forall_forall _ _) (c_len _ _ _ _ _ _ _ _ J) _ I) as R2. cbn [fst snd] in *. lia.
    Qed.
    (* a change inside a label *)
    Lemma st_in : forall (P : block -> Z -> Prop) m m' live L n a s, St m live L n -> In (a, s) live -> Mem.unchanged_on P m m' ->
      (forall b z, Mem.valid_block mi b -> ~ (b = pb /\ a + 8 <= z < a + s) -> P b z) -> St m' live L n.
    Proof.
      intros P m m' live L n a s H I U Hp. pose proof (chunk_in _ _ _ _ _ _ H I) as R. apply (st_gen _ _ _ _ _ _ U); [ | | | exact H ].
      - intros z _ Hh. apply Hp; [ exact Vp | ]. intros (_ & Z). exact (Hh _ _ I Z).
      - intros g b z G S. apply Hp; [ exact (Vg _ _ G S) | ]. intros (-> & _). exact (Np _ G S).
      - intros b z (V & Ns). apply Hp; [ exact V | ]. intros (-> & Z). apply Ns. left. split; [ reflexivity | lia ].
    Qed.
    Lemma st_lab : forall ch m m' live L n a s z v, St m live L n -> In (a, s) live -> Mem.store ch m pb z v = Some m' -> a + 8 <= z -> z + size_chunk ch <= a + s -> St m' live L n.
    Proof.
      intros ch m m' live L n a s z v H I S A B. apply (st_in (fun b x => ~ (b = pb /\ a + 8 <= x < a + s)) _ _ _ _ _ _ _ H I); [ | intros b x _ X; exact X ].
      apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros i Hi X. apply X. split; [ reflexivity | lia ].
    Qed.
    (* a change of blocks born since the call *)
    Lemma st_new : forall (P : block -> Z -> Prop) m m' live L n, St m live L n -> Mem.unchanged_on P m m' -> (forall b z, Mem.valid_block mi b -> P b z) -> St m' live L n.
    Proof.
      intros P m m' live L n H U Hp. apply (st_gen _ _ _ _ _ _ U); [ intros z _ _; exact (Hp _ _ Vp) | intros g b z G S; exact (Hp _ _ (Vg _ _ G S)) | intros b z (V & _); exact (Hp _ _ V) | exact H ].
    Qed.
    Lemma st_loc : forall ch m m' live L n b z v, St m live L n -> Mem.store ch m b z v = Some m' -> ~ Mem.valid_block mi b -> St m' live L n.
    Proof.
      intros ch m m' live L n b z v H S Nv. apply (st_new (fun x _ => Mem.valid_block mi x) _ _ _ _ _ H); [ | intros x _ X; exact X ].
      apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros i _ X. exact (Nv X).
    Qed.
    Lemma own_ne : forall g g' b, In g own -> Genv.find_symbol ge g = Some b -> Genv.find_symbol ge g' = Some b -> g = g'.
    Proof. intros g g' b _ S S'. exact (Genv.genv_vars_inj _ _ _ S S'). Qed.
    Lemma sr_store : forall ch g m m' b z v, In g [PR._sTextLabels; PR._sTextLabelsCount] -> Genv.find_symbol ge g = Some b -> Mem.store ch m b z v = Some m' ->
      Mem.unchanged_on KP mi m -> Mem.unchanged_on KP mi m'.
    Proof.
      intros ch g m m' b z v G S W U. apply (un_st _ _ _ _ _ _ _ _ U W). intros i _ (_ & Ns). apply Ns. right. destruct G as [ <- | [ <- | [] ] ]; [ left | right ]; exact S.
    Qed.
    Lemma pst_store : forall ch m m' g b z v live, In g own -> Genv.find_symbol ge g = Some b -> Mem.store ch m b z v = Some m' ->
      (exists free, PST pb pa N m free live) -> exists free, PST pb pa N m' free live.
    Proof.
      intros ch m m' g b z v live G S W (free & F). exists free. refine (PST_off pb pa N Hr (fun x _ => x <> b) _ _ _ _ _ _ F).
      - apply (Mem.store_unchanged_on _ _ _ _ _ _ _ W). intros i _ X. exact (X eq_refl).
      - intros x _ _ <-. exact (Np _ G S).
    Qed.
    Ltac other W := rewrite (Mem.load_store_other _ _ _ _ _ _ W); [ | left; intros -> ].
    Lemma st_cnt : forall m m' live L n n' b, St m live L n -> Genv.find_symbol ge PR._sTextLabelsCount = Some b -> Mem.store Mint16signed m b 0 (Vint (Int.repr n')) = Some m' ->
      -32768 <= n' < 32768 -> St m' live L n'.
    Proof.
      intros m m' live L n n' b ([ J1 J2 J3 J4 J5 J6 J7 ] & K) S W Hn. split; [ | exact (sr_store _ _ _ _ _ _ _ (or_intror (or_introl eq_refl)) S W K) ].
      constructor.
      - intros b' S'. other W; [ exact (J1 _ S') | ]. discriminate (own_ne _ _ _ (or_introl eq_refl) S' S).
      - exact (pst_store _ _ _ _ _ _ _ _ (or_intror (or_intror (or_introl eq_refl))) S W J2).
      - exact J3.
      - intros b' S'. rewrite S in S'. injection S' as <-. rewrite (Mem.load_store_same _ _ _ _ _ _ W). cbn [Val.load_result]. rewrite sext_small by exact Hn. reflexivity.
      - intros b' i p S' I. other W; [ exact (J5 _ _ _ S' I) | ]. discriminate (own_ne _ _ _ (or_intror (or_introl eq_refl)) S' S).
      - intros b' S'. destruct (J6 _ S') as (V & Pm). split; [ exact (Mem.store_valid_block_1 _ _ _ _ _ _ W _ V) | ]. intros z k p H. exact (Pm z k p (Mem.perm_store_2 _ _ _ _ _ _ W _ _ _ _ H)).
      - intros g bs b' i c I S' Nt. other W; [ exact (J7 _ _ _ _ _ I S' Nt) | ]. pose proof (Genv.genv_vars_inj _ _ _ S' S) as E. subst g.
        apply (in_map fst) in I. cbn [fst] in I. revert I. apply forallb_not_in. vm_compute. reflexivity.
    Qed.
    (* the next slot *)
    Lemma st_slot : forall m m' live L n b v, St m live L n -> Genv.find_symbol ge PR._sTextLabels = Some b -> Mem.store Mint32 m b (4 * Z.of_nat (length L)) v = Some m' ->
      Z.of_nat (length L) < 52 /\ St m' live L n /\ (forall a s, v = ptr (a + 8) -> St m' live (L ++ [(a, s)]) n).
    Proof.
      intros m m' live L n b v ([ J1 J2 J3 J4 J5 J6 J7 ] & K) S W. pose proof (sr_store _ _ _ _ _ _ _ (or_introl eq_refl) S W K) as K'.
      assert (B : Z.of_nat (length L) < 52).
      { destruct (Mem.store_valid_access_3 _ _ _ _ _ _ W) as (Rp & _). pose proof (proj2 (J6 _ S) _ _ _ (Rp (4 * Z.of_nat (length L) + 3) ltac:(cbn [size_chunk]; lia))). lia. }
      assert (H5 : forall b' i p, Genv.find_symbol ge PR._sTextLabels = Some b' -> nth_error L i = Some p -> Mem.load Mint32 m' b' (4 * Z.of_nat i) = Some (ptr (fst p + 8))).
      { intros b' i p S' I. rewrite S in S'. injection S' as <-. rewrite (Mem.load_store_other _ _ _ _ _ _ W); [ exact (J5 _ _ _ S I) | right; left ].
        assert (i < length L)%nat by (apply nth_error_Some; congruence). cbn [size_chunk]. lia. }
      assert (X : forall L', (forall b' i p, Genv.find_symbol ge PR._sTextLabels = Some b' -> nth_error L' i = Some p -> Mem.load Mint32 m' b' (4 * Z.of_nat i) = Some (ptr (fst p + 8))) -> St m' live L' n).
      { intros L' H5'. split; [ | exact K' ]. constructor.
        - intros b' S'. other W; [ exact (J1 _ S') | ]. discriminate (own_ne _ _ _ (or_introl eq_refl) S' S).
        - exact (pst_store _ _ _ _ _ _ _ _ (or_intror (or_introl eq_refl)) S W J2).
        - exact J3.
        - intros b' S'. other W; [ exact (J4 _ S') | ]. discriminate (own_ne _ _ _ (or_intror (or_intror (or_introl eq_refl))) S' S).
        - exact H5'.
        - intros b' S'. destruct (J6 _ S') as (V & Pm). split; [ exact (Mem.store_valid_block_1 _ _ _ _ _ _ W _ V) | ]. intros z k p H. exact (Pm z k p (Mem.perm_store_2 _ _ _ _ _ _ W _ _ _ _ H)).
        - intros g bs b' i c I S' Nt. other W; [ exact (J7 _ _ _ _ _ I S' Nt) | ]. pose proof (Genv.genv_vars_inj _ _ _ S' S) as E. subst g.
          apply (in_map fst) in I. cbn [fst] in I. revert I. apply forallb_not_in. vm_compute. reflexivity. }
      split; [ exact B | split; [ exact (X L H5) | ] ]. intros a s ->. apply X. intros b' i p S' I. destruct (Nat.lt_ge_cases i (length L)) as [ C | C ].
      - rewrite nth_error_app1 in I by exact C. exact (H5 _ _ _ S' I).
      - rewrite nth_error_app2 in I by exact C. destruct (i - length L)%nat as [ | [ | ] ] eqn:E; try discriminate I. injection I as <-. replace i with (length L) by lia.
        rewrite S in S'. injection S' as <-. rewrite (Mem.load_store_same _ _ _ _ _ _ W). reflexivity.
    Qed.

    (* ---- the statements both print functions share ---- *)
    Definition allocs (tp tc : ident) : statement := Ssequence (Ssequence
      (Ssequence (Ssequence (Sset tp (Evar PR._gEffectsMemoryPool (tptr (Tstruct PR._MemoryPool noattr))))
          (Scall (Some PR._t'1) (Evar PR._mem_pool_alloc (Tfunction ((tptr (Tstruct PR._MemoryPool noattr)) :: tuint :: nil) (tptr tvoid) cc_default))
            ((Etempvar tp (tptr (Tstruct PR._MemoryPool noattr))) :: (Esizeof TL tuint) :: nil)))
        (Sset PR._t'2 (Ecast (Etempvar PR._t'1 (tptr tvoid)) (tptr TL))))
      (Ssequence (Sset tc (Evar PR._sTextLabelsCount tshort)) (Sassign (Ederef (slot tc tshort) (tptr TL)) (Etempvar PR._t'2 (tptr TL)))))
      (Sifthenelse (Ebinop Oeq (Etempvar PR._t'2 (tptr TL)) (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint) (Sreturn None) Sskip).
    Definition labs (tc tl : ident) (s : statement) : statement :=
      Ssequence (Sset tc (Evar PR._sTextLabelsCount tshort)) (Ssequence (Sset tl (Ederef (slot tc tshort) (tptr TL))) s).
    Section ENV.
    Variable e : env.
    Hypothesis He : forall g, In g GN -> e ! g = None.
    Lemma in_own : forall g, In g own -> In g GN. Proof. intros g I. apply in_or_app. left. exact I. Qed.
    Lemma in_bd : forall g f, In (g, f) BD -> In g GN. Proof. intros g f I. apply in_or_app. right. exact (in_map fst _ _ I). Qed.
    Lemma lvs_slot : forall Lx le m t ty b j, agree Lx le -> ty = tshort \/ ty = tint -> fnd Lx t = Some (Vint (Int.repr j)) -> 0 <= j <= 52 -> Genv.find_symbol ge PR._sTextLabels = Some b ->
      LVs ge e le m (Ederef (slot t ty) (tptr TL)) b (4 * j).
    Proof.
      intros Lx le m t ty b j A T F Hj S b' o' bf H. inv H. match goal with K : eval_expr _ _ _ _ _ _ |- _ => apply ev_bin in K as (v1 & v2 & K1 & K2 & K) end.
      apply ev_tmp in K2. rewrite (A _ _ F) in K2. injection K2 as <-.
      eapply lvs_ev in K1; [ | exact (lvs_var ge e le m _ (tarray (tptr TL) 52) _ (He _ (in_own _ ltac:(right; left; reflexivity))) S) | left; reflexivity | reflexivity ]. subst v1.
      match goal with X : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn [typeof] in X; apply (s_add ge b j m _ ty T Hj) in X; injection X as -> -> end. repeat split; reflexivity.
    Qed.
    Lemma lab_st : forall tc tl s (Q : post) Lx m live L n i a sz, St m live L n -> n = Z.of_nat i -> n < 52 -> nth_error L i = Some (a, sz) ->
      wp ge e s Q (up tl (ptr (a + 8)) (up tc (Vint (Int.repr n)) Lx)) m -> wp ge e (labs tc tl s) Q Lx m.
    Proof.
      intros tc tl s Q Lx m live L n i a sz (J & _) En Hn Nt H. unfold labs.
      destruct (Hex PR._sTextLabelsCount ltac:(right; right; left; reflexivity)) as (bc & Sc). destruct (Hex PR._sTextLabels ltac:(right; left; reflexivity)) as (bt & Sl).
      apply wp_seq. apply (wp_ld ge e _ _ Mint16signed bc 0); [ intros le _; exact (lvs_var ge e le m _ _ _ (He _ (in_own _ ltac:(right; right; left; reflexivity))) Sc) | reflexivity | reflexivity | lia | ].
      intros v E. rewrite (c_cnt _ _ _ _ _ _ _ _ J _ Sc) in E. injection E as <-.
      apply wp_seq. apply (wp_ld ge e _ _ Mint32 bt (4 * n)); [ | reflexivity | reflexivity | lia | ].
      - intros le A. apply (lvs_slot _ _ _ _ _ _ _ A (or_introl eq_refl)); [ rewrite fnd_up, Pos.eqb_refl; reflexivity | lia | exact Sl ].
      - intros v E. subst n. rewrite (c_lab _ _ _ _ _ _ _ _ J _ _ _ Sl Nt) in E. injection E as <-. exact H.
    Qed.
    Lemma alloc_st : forall tp tc (Q : post) Lx m L, St m L L (Z.of_nat (length L)) -> Z.of_nat (length L) <= 52 ->
      forallb (fun x => match fnd Lx x with None => true | _ => false end) [tp; tc; PR._t'1; PR._t'2] = true -> Pos.eqb PR._t'2 tc = false ->
      (forall L1 m1, St m1 L L (Z.of_nat (length L)) -> Q (Out_return None) L1 m1) ->
      (forall L1 m1 a s, lsub Lx L1 -> Z.of_nat (length L) < 52 -> St m1 (L ++ [(a, s)]) (L ++ [(a, s)]) (Z.of_nat (length L)) ->
        Mem.unchanged_on (fun b z => ~ SR b z) m m1 -> Q Out_normal L1 m1) ->
      wp ge e (allocs tp tc) Q Lx m.
    Proof.
      intros tp tc Q Lx m L (J & U) Bl Nf Ntc H0 H1. unfold allocs.
      destruct (Hex PR._sTextLabelsCount ltac:(right; right; left; reflexivity)) as (bc & Sc). destruct (Hex PR._sTextLabels ltac:(right; left; reflexivity)) as (bt & Sl).
      destruct (Hex PR._gEffectsMemoryPool ltac:(left; reflexivity)) as (bp & Sp).
      do 4 apply wp_seq. apply (wp_ld ge e _ _ Mint32 bp 0); [ intros le _; exact (lvs_var ge e le m _ _ _ (He _ (in_own _ ltac:(left; reflexivity))) Sp) | reflexivity | reflexivity | lia | ].
      intros v E. rewrite (c_pool _ _ _ _ _ _ _ _ J _ Sp) in E. injection E as <-.
      apply wp_callx; [ exact (He _ (in_bd _ _ (or_introl eq_refl))) | ]. intros le vargs vres m1 A El (b & fd & t0 & F1 & F2 & Ev).
      rewrite (body_of _ _ _ _ (or_introl eq_refl) F1 F2) in Ev. clear F1 F2 b fd.
      assert (Va : vargs = [ptr pa; Vint (Int.repr 60)]).
      { inv El. match goal with X : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv X end. match goal with X : eval_exprlist _ _ _ _ nil _ _ |- _ => inv X end.
        match goal with X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ev_tmp in X; rewrite (A tp (ptr pa)) in X by (rewrite fnd_up, Pos.eqb_refl; reflexivity); injection X as <- end.
        match goal with X : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => apply ev_sz in X; subst end.
        replace (sizeof ge TL) with 60 in * by (symmetry; exact (sz1_lift _ (genv_cenv ge) PR._TextLabel 60 TZ Hcp)).
        repeat match goal with X : sem_cast _ _ _ _ = Some _ |- _ => cbn in X; injection X as <- end. reflexivity. }
      subst vargs. clear A El le. destruct (c_pst _ _ _ _ _ _ _ _ J) as (free & Fr).
      destruct (alloc_ok ge Hcs Hcm pb pa N Hr m free L (Int.repr 60) t0 m1 vres Fr ltac:(vm_compute; discriminate) Ev) as (O & Res). clear Ev.
      assert (J1 : exists live', JC m1 live' L (Z.of_nat (length L)) /\ ((vres = Vint Int.zero /\ live' = L) \/ exists a s, vres = ptr (a + 8) /\ live' = L ++ [(a, s)])).
      { assert (Ow : forall g b z, In g own -> Genv.find_symbol ge g = Some b -> ~ inp pb pa N b z) by (intros g b z G S (-> & _); exact (Np _ G S)).
        destruct Res as [ (-> & F') | (a & s & free' & -> & Hs & F') ].
        - exists L. split; [ exact (JC_re lp pb pa N _ _ _ _ _ _ _ O Ow (ex_intro (fun f => PST pb pa N m1 f L) _ F') (c_len _ _ _ _ _ _ _ _ J) J) | left; split; reflexivity ].
        - exists (L ++ [(a, s)]). split; [ | right; exists a, s; split; reflexivity ].
          refine (JC_re lp pb pa N _ _ _ _ _ _ _ O Ow _ _ J).
          + exists free'. exact (PST_perm pb pa N _ _ _ _ (Permutation_cons_append _ _) F').
          + apply Forall_app. split; [ exact (c_len _ _ _ _ _ _ _ _ J) | constructor; [ | constructor ] ]. change (Int.unsigned (asz (Int.repr 60))) with 68 in Hs. exact Hs. }
      assert (U1 : Mem.unchanged_on KP mi m1).
      { apply (Mem.unchanged_on_trans _ _ _ _ U). eapply Mem.unchanged_on_implies; [ exact O | ]. intros b z (_ & Ns) _ X. apply Ns. left. exact X. }
      assert (O2 : Mem.unchanged_on (fun b z => ~ SR b z) m m1) by (eapply Mem.unchanged_on_implies; [ exact O | intros b z Ns _ X; apply Ns; left; exact X ]).
      destruct J1 as (live' & J1 & R). clear O Res Fr free J U.
      apply (wp_set ge Hcs). cbn [evP]. rewrite fnd_up, Pos.eqb_refl.
      assert (X : forall w, w = vres -> St m1 live' L (Z.of_nat (length L))) by (intros w _; split; assumption).
      assert (Cv : forall (K : val -> Prop), K vres -> cst m1 vres (tptr tvoid) (tptr TL) K) by (intros K HK; destruct R as [ (-> & _) | (a & s & -> & _) ]; exact HK).
      cbn [typeof]. apply Cv. clear Cv. set (L2 := up PR._t'2 vres _).
      apply wp_seq. apply (wp_ld ge e _ _ Mint16signed bc 0); [ intros le _; exact (lvs_var ge e le m1 _ _ _ (He _ (in_own _ ltac:(right; right; left; reflexivity))) Sc) | reflexivity | reflexivity | lia | ].
      intros v E. rewrite (c_cnt _ _ _ _ _ _ _ _ J1 _ Sc) in E. injection E as <-.
      set (L3 := up tc _ L2).
      assert (F2 : fnd L3 PR._t'2 = Some vres) by (unfold L3, L2; rewrite fnd_up, Ntc, fnd_up, Pos.eqb_refl; reflexivity).
      assert (Sub : lsub Lx L3).
      { intros x w Fx. unfold L3, L2. rewrite !fnd_up. cbn [forallb] in Nf.
        repeat match goal with |- context [Pos.eqb x ?y] => destruct (Pos.eqb_spec x y) as [ -> | _ ]; [ rewrite Fx, ?andb_false_r in Nf; discriminate Nf | ] end. exact Fx. }
      apply (wp_assign ge Hcs e _ _ Mint32); [ reflexivity | ]. unfold slot. cbn [lvP evP]. unfold vK. rewrite (He _ (in_own _ ltac:(right; left; reflexivity))). intros b Sb. rewrite Sl in Sb. injection Sb as <-.
      cbn [drf access_mode tarray]. unfold L3 at 1. rewrite fnd_up, Pos.eqb_refl. cbn [typeof].
      intros v Ea. apply (s_add _ _ _ _ _ _ (or_introl eq_refl)) in Ea; [ | lia ]. subst v. cbn [dK]. split; [ reflexivity | ]. rewrite F2.
      assert (Cv : forall (K : val -> Prop), K vres -> cst m1 vres (tptr TL) (tptr TL) K) by (intros K HK; destruct R as [ (-> & _) | (a & s & -> & _) ]; exact HK).
      apply Cv. clear Cv. intros m2 W. rewrite Ptrofs.unsigned_repr in W by num.
      destruct (st_slot _ _ _ _ _ _ _ (X _ eq_refl) Sl W) as (Bn & S1 & S2). destruct R as [ (-> & ->) | (a & s & -> & ->) ].
      - apply wp_ife. intros le v bb A E B. apply ev_bin in E as (w1 & w2 & E1 & E2 & E). apply ev_tmp in E1. rewrite (A _ _ F2) in E1. injection E1 as <-.
        apply ev_cast in E2 as (w3 & E2 & E3). apply ev_int in E2. subst w3. cbn in E3. injection E3 as <-.
        pose proof (nul_i ge _ _ _ _ _ _ _ _ (or_introl eq_refl) E B) as Y. cbn in Y. subst bb. apply wp_ret0. exact (H0 _ _ S1).
      - apply wp_ife. intros le v bb A E B. apply ev_bin in E as (w1 & w2 & E1 & E2 & E). apply ev_tmp in E1. rewrite (A _ _ F2) in E1. injection E1 as <-.
        apply ev_cast in E2 as (w3 & E2 & E3). apply ev_int in E2. subst w3. cbn in E3. injection E3 as <-.
        pose proof (nul_p ge pb _ _ _ _ _ _ _ _ _ (or_introl eq_refl) E B) as Y. cbn in Y. subst bb. apply wp_skip. refine (H1 _ _ _ _ Sub Bn (S2 _ _ eq_refl) _).
        apply (un_st _ _ _ _ _ _ _ _ O2 W). intros i _ Ns. apply Ns. right. left. exact Sl.
    Qed.
    (* the lvalues of a label's fields *)
    Lemma lvs_f : forall f ty d Lx le m tl z, fo1 (prog_comp_env PR.prog) PR._TextLabel f d = true -> agree Lx le -> fnd Lx tl = Some (ptr z) ->
      LVs ge e le m (Efield (Ederef (Etempvar tl (tptr TL)) TL) f ty) pb (z + d).
    Proof. intros f ty d Lx le m tl z F A Fl. eapply lvs_fld; [ exact (lvs_dt ge e _ _ _ _ _ _ _ _ A Fl) | reflexivity | reflexivity | exact F | exact Hcp ]. Qed.
    Lemma buf_ev : forall Lx le m tl tj z j v, agree Lx le -> fnd Lx tl = Some (ptr z) -> fnd Lx tj = Some (Vint (Int.repr j)) -> 0 <= j <= 1000 ->
      eval_expr ge e le m (Ebinop Oadd (Efield (Ederef (Etempvar tl (tptr TL)) TL) PR._buffer (tarray tuchar 50)) (Etempvar tj tint) (tptr tuchar)) v -> v = ptr (z + 10 + j).
    Proof.
      intros Lx le m tl tj z j v A F1 F2 Hj H. apply ev_bin in H as (v1 & v2 & K1 & K2 & K). apply ev_tmp in K2. rewrite (A _ _ F2) in K2. injection K2 as <-.
      eapply lvs_ev in K1; [ | exact (lvs_f _ _ _ _ _ m _ _ FB A F1) | left; reflexivity | reflexivity ]. subst v1. cbn [typeof] in K. exact (c_add ge pb (z + 10) j m v ltac:(lia) K).
    Qed.
    Lemma lvs_buf : forall Lx le m tl tj z j, agree Lx le -> fnd Lx tl = Some (ptr z) -> fnd Lx tj = Some (Vint (Int.repr j)) -> 0 <= j <= 1000 ->
      LVs ge e le m (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar tl (tptr TL)) TL) PR._buffer (tarray tuchar 50)) (Etempvar tj tint) (tptr tuchar)) tuchar) pb (z + 10 + j).
    Proof.
      intros Lx le m tl tj z j A F1 F2 Hj b o bf H. inv H. match goal with K : eval_expr _ _ _ _ _ _ |- _ => apply (buf_ev _ _ _ _ _ _ _ _ A F1 F2 Hj) in K; injection K as -> -> end. repeat split; reflexivity.
    Qed.
    Lemma st_f : forall f ty ch d tl z rhs (Q : post) Lx m, fnd Lx tl = Some (ptr z) -> fo1 (prog_comp_env PR.prog) PR._TextLabel f d = true -> access_mode ty = By_value ch ->
      0 <= z + d <= 4294967295 -> (forall v m', Mem.store ch m pb (z + d) v = Some m' -> Q Out_normal Lx m') -> wp ge e (Sassign (Efield (Ederef (Etempvar tl (tptr TL)) TL) f ty) rhs) Q Lx m.
    Proof. intros f ty ch d tl z rhs Q Lx m F Fo Am Hz H. exact (wp_sta ge e _ _ ch pb (z + d) Q Lx m (fun le A => lvs_f _ _ _ _ _ _ _ _ Fo A F) Am Hz H). Qed.
    Lemma st_b : forall tl tj z j rhs (Q : post) Lx m, fnd Lx tl = Some (ptr z) -> fnd Lx tj = Some (Vint (Int.repr j)) -> 0 <= j <= 1000 -> 0 <= z -> z + 10 + j <= 4294967295 ->
      (forall v m', Mem.store Mint8unsigned m pb (z + 10 + j) v = Some m' -> Q Out_normal Lx m') ->
      wp ge e (Sassign (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar tl (tptr TL)) TL) PR._buffer (tarray tuchar 50)) (Etempvar tj tint) (tptr tuchar)) tuchar) rhs) Q Lx m.
    Proof. intros tl tj z j rhs Q Lx m F1 F2 Hj H0 H1 H. exact (wp_sta ge e _ _ Mint8unsigned pb _ Q Lx m (fun le A => lvs_buf _ _ m _ _ _ _ A F1 F2 Hj) eq_refl ltac:(lia) H). Qed.
    Lemma cnt_st : forall t (Q : post) Lx m live L n, St m live L n -> 0 <= n < 52 -> (forall L1 m', St m' live L (n + 1) -> Q Out_normal L1 m') ->
      wp ge e (Ssequence (Sset t (Evar PR._sTextLabelsCount tshort)) (Sassign (Evar PR._sTextLabelsCount tshort) (Ebinop Oadd (Etempvar t tshort) (Econst_int (Int.repr 1) tint) tint))) Q Lx m.
    Proof.
      intros t Q Lx m live L n S Hn H. pose proof S as (J & _). destruct (Hex PR._sTextLabelsCount ltac:(right; right; left; reflexivity)) as (bc & Sc).
      pose proof (He _ (in_own _ ltac:(right; right; left; reflexivity)) : e ! PR._sTextLabelsCount = None) as Ec.
      apply wp_seq. apply (wp_ld ge e _ _ Mint16signed bc 0); [ intros le _; exact (lvs_var ge e le m _ _ _ Ec Sc) | reflexivity | reflexivity | lia | ].
      intros v E. rewrite (c_cnt _ _ _ _ _ _ _ _ J _ Sc) in E. injection E as <-.
      eapply (wp_assign ge Hcs); [ reflexivity | ]. cbn [lvP]. unfold vK. rewrite Ec. intros b Sb. rewrite Sc in Sb. injection Sb as <-. split; [ reflexivity | ].
      cbn [evP]. rewrite fnd_up, Pos.eqb_refl. evs. rewrite add_repr, sext_small by lia. intros m' W. change (Ptrofs.unsigned (Ptrofs.repr 0)) with 0 in W.
      exact (H _ _ (st_cnt _ _ _ _ _ _ _ S Sc W ltac:(lia))).
    Qed.
    End ENV.

    Lemma nth_app : forall (A : Type) (l : list A) x, nth_error (l ++ [x]) (length l) = Some x.
    Proof. intros A l x. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. Qed.
    Lemma str_lit : forall g, In g STR -> exists bs, In (g, bs) LIT /\ (2 <= length bs <= 5)%nat /\ last bs Int.one = Int.zero.
    Proof.
      intros g I. change STR with (map fst LIT) in I. apply in_map_iff in I as ((g' & bs) & <- & I). exists bs. split; [ exact I | ].
      pose proof LIT_len as B. rewrite forallb_forall in B. specialize (B _ I). cbn [snd] in B. apply andb_prop in B as (B & B3). apply andb_prop in B as (B1 & B2).
      split; [ split; apply Nat.leb_le; assumption | exact (Int.same_if_eq _ _ B3) ].
    Qed.
    Lemma nptr : forall v i m w, (forall b o, v <> Vptr b o) -> sem_binary_operation ge Oadd v (tptr tuchar) (Vint i) tint m = Some w -> forall K, dK w K.
    Proof. intros v i m w Nv H K. destruct v; try (cbn in H; discriminate H); [ cbn in H; injection H as <-; exact I | destruct (Nv _ _ eq_refl) ]. Qed.
    Lemma fin_st : forall m L a s n, St m (L ++ [(a, s)]) (L ++ [(a, s)]) n -> Z.of_nat (length L) < 52 -> n = Z.of_nat (length L) + 1 -> JX lp pb pa N m /\ Mem.unchanged_on KP mi m.
    Proof.
      intros m L a s n (J & U) B ->. split; [ | exact U ]. exists (L ++ [(a, s)]). rewrite app_length. cbn [length]. rewrite Nat2Z.inj_add. change (Z.of_nat 1) with 1. split; [ lia | exact J ].
    Qed.
    Lemma st0 : JX lp pb pa N mi -> exists L, Z.of_nat (length L) <= 52 /\ St mi L L (Z.of_nat (length L)).
    Proof. intros (L & B & J). exists L. split; [ exact B | split; [ exact J | apply Mem.unchanged_on_refl ] ]. Qed.

    (* H : St m live (L ++ [(a, s)]) (length L), the label at a + 8 being filled *)
    Ltac lab E0 H Bn := refine (lab_st _ E0 _ _ _ _ _ _ _ _ _ _ _ _ H eq_refl Bn (nth_app _ _ _) _); evs.
    Ltac wsub := let z := fresh in let w := fresh in let Fz := fresh in intros z w Fz; match goal with K : lsub _ ?L |- fnd ?L _ = _ => apply K end; revert Fz; cbn [fnd];
      repeat match goal with |- context [Pos.eqb z ?q] => destruct (Pos.eqb_spec z q) as [ -> | _ ]; [ intros Fz; injection Fz as <-; reflexivity | ] end; discriminate.
    Theorem text_ok : forall x y vs t m' v, (forall b o, vs = Vptr b o -> o = Ptrofs.zero /\ exists g, In g STR /\ Genv.find_symbol ge g = Some b) ->
      JX lp pb pa N mi -> eval_funcall function_entry2 ge mi (Internal PR.f_print_text) [x; y; vs] t m' v -> JX lp pb pa N m' /\ Mem.unchanged_on KP mi m'.
    Proof.
      intros x y vs t m' v Hs J0 H. destruct (st0 J0) as (L & Bl & S0). clear J0. fstart PR.f_print_text.
      assert (E0 : forall g, In g GN -> empty_env ! g = None) by (intros g _; apply PTree.gempty). do 2 stp. uca. nrm. do 4 stp.
      apply wp_seq. refine (alloc_st empty_env E0 PR._t'15 PR._t'14 _ _ _ L S0 Bl _ eq_refl _ _); [ reflexivity | | ].
      { intros L1 m1 S1. unfold Post, retQ. evs. destruct S1 as (J1 & U1). split; [ exists L; split; assumption | exact U1 ]. }
      intros L1 m1 a s Sub Bn S1 _. assert (Ia : In (a, s) (L ++ [(a, s)])) by (apply in_or_app; right; left; reflexivity).
      assert (HL : lsub [(PR._str, vs); (PR._length, Vint (Int.repr 0)); (PR._srcIndex, Vint (Int.repr 0))] L1) by wsub.
      refine (wp_weak _ _ _ _ _ _ _ HL _). clear HL Sub L1 S0. pose proof (chunk_in _ _ _ _ _ _ S1 Ia) as Rg.
      apply wp_seq. lab E0 S1 Bn.
      eapply (st_f empty_env); [ reflexivity | exact FX | reflexivity | lia | ]. intros v1 m2 W1. pose proof (st_lab _ _ _ _ _ _ _ _ _ _ S1 Ia W1 ltac:(lia) ltac:(cbn [size_chunk]; lia)) as S2. clear S1 W1 m1.
      apply wp_seq. lab E0 S2 Bn.
      eapply (st_f empty_env); [ reflexivity | exact FY | reflexivity | lia | ]. intros v2 m1 W1. pose proof (st_lab _ _ _ _ _ _ _ _ _ _ S2 Ia W1 ltac:(lia) ltac:(cbn [size_chunk]; lia)) as S1. clear S2 W1 m2.
      assert (NP : (forall b o, vs <> Vptr b o) \/ exists b, vs = Vptr b (Ptrofs.repr 0) /\ exists g, In g STR /\ Genv.find_symbol ge g = Some b).
      { destruct vs as [ | | | | | b o ]; try (left; intros ? ?; discriminate). right. destruct (Hs _ _ eq_refl) as (-> & G). exists b. split; [ reflexivity | exact G ]. }
      clear Hs. do 3 stp. destruct NP as [ NP | (b & -> & g & G & Sg) ]; [ destruct vs; try (destruct (NP _ _ eq_refl)); evs; intros w Ew; exact (nptr _ _ _ _ NP Ew _) | ].
      destruct (str_lit _ G) as (bs & Il & Lb & Eb).
      assert (Ch : forall m k ck, St m (L ++ [(a, s)]) (L ++ [(a, s)]) (Z.of_nat (length L)) -> nth_error bs k = Some ck -> Mem.load Mint8unsigned m b (Z.of_nat k) = Some (Vint ck) /\ Int.zero_ext 8 ck = ck).
      { intros m k ck (J & _) Nt. pose proof (c_lit _ _ _ _ _ _ _ _ J _ _ _ _ _ Il Sg Nt) as Ld. split; [ exact Ld | ]. pose proof (Mem.load_cast _ _ _ _ _ Ld) as C. cbn in C. injection C as C. symmetry. exact C. }
      evs. cp. intros w Ew. ofs Ew.
      assert (B0 : exists c0, nth_error bs 0 = Some c0) by (destruct bs as [ | c0 ? ]; [ cbn in Lb; lia | exists c0; reflexivity ]). destruct B0 as (c0 & N0). destruct (Ch m1 0%nat c0 S1 N0) as (Lc & Zc).
      change (0 + 0) with 0 in Ew. change (Z.of_nat 0) with 0 in Lc. rewrite Lc in Ew. injection Ew as <-. evs. stp. uca. rewrite Zc. evs. stp.
      set (LI := fun k ck => [(PR._str, Vptr b (Ptrofs.repr 0)); (PR._length, Vint (Int.repr k)); (PR._srcIndex, Vint (Int.repr k)); (PR._c, Vint ck)]).
      unfold Swhile. apply (wp_loop _ _ (fun L1 m => St m (L ++ [(a, s)]) (L ++ [(a, s)]) (Z.of_nat (length L)) /\ exists k ck, nth_error bs k = Some ck /\ lsub (LI (Z.of_nat k) ck) L1)).
      { split; [ exact S1 | ]. exists 0%nat, c0. split; [ exact N0 | unfold LI; known ]. }
      clear m1 S1 c0 N0 Lc Zc. intros L1 m1 (S1 & k & ck & Nk & HL). refine (wp_weak _ _ _ _ _ _ _ HL _). clear HL L1. unfold LI.
      assert (Bk : (k < length bs)%nat) by (apply nth_error_Some; congruence).
      do 2 stp. bv1. rewrite negb_involutive. destruct (Int.eq ck (Int.repr 0)) eqn:Z0; evs; stp.
      - apply wp_seq. lab E0 S1 Bn.
        eapply (st_f empty_env); [ reflexivity | exact FL | reflexivity | lia | ]. intros v3 m2 W1. pose proof (st_lab _ _ _ _ _ _ _ _ _ _ S1 Ia W1 ltac:(lia) ltac:(cbn [size_chunk]; lia)) as S2. clear S1 W1 m1.
        apply (cnt_st empty_env E0 _ _ _ _ _ _ _ S2 ltac:(lia)). intros L1 m1 S1. unfold Post, retQ. evs. exact (fin_st _ _ _ _ _ S1 Bn eq_refl).
      - assert (Bk2 : (S k < length bs)%nat).
        { destruct (Nat.eq_dec (S k) (length bs)) as [ E | E ]; [ exfalso | lia ].
          assert (X : ck = Int.zero).
          { rewrite <- Eb. destruct (exists_last (l := bs)) as (r & w & Er); [ intros ->; cbn in Bk; lia | ]. rewrite Er in Nk |- *. rewrite last_last. rewrite Er, app_length in E. cbn [length] in E.
            replace k with (length r) in Nk by lia. rewrite nth_app in Nk. injection Nk as <-. reflexivity. }
          subst ck. discriminate Z0. }
        apply wp_seq. lab E0 S1 Bn.
        eapply (st_b empty_env); [ reflexivity | reflexivity | lia | lia | lia | ].
        intros v3 m2 W1. pose proof (st_lab _ _ _ _ _ _ _ _ _ _ S1 Ia W1 ltac:(lia) ltac:(cbn [size_chunk]; lia)) as S2. clear S1 W1 m1. do 6 stp.
        destruct (nth_error bs (S k)) as [ c1 | ] eqn:N1; [ | apply nth_error_None in N1; lia ]. destruct (Ch m2 (S k) c1 S2 N1) as (Lc & Zc).
        rewrite !add_repr. replace (Z.of_nat k + 1) with (Z.of_nat (S k)) by lia. cp. intros w Ew. ofs Ew. change (0 + Z.of_nat (S k)) with (Z.of_nat (S k)) in Ew. rewrite Lc in Ew. injection Ew as <-. evs. stp. uca. rewrite Zc. evs. stp.
        split; [ exact S2 | ]. exists (S k), c1. split; [ exact N1 | unfold LI; known ].
    Qed.

    (* ---- print_text_fmt_int ---- *)
    Definition STRF : list ident := [hud.___stringlit_3; hud.___stringlit_8; hud.___stringlit_9].
    Definition VP (b : block) (_ : Z) : Prop := Mem.valid_block mi b.
    Lemma strf_lit : forall g, In g STRF -> exists l r, In (g, map Int.repr l) LIT /\ In (l, r) PW.
    Proof.
      intros g [ <- | [ <- | [ <- | [] ] ] ];
        [ exists [37; 100; 0], (1, 0, 0) | exists [37; 48; 100; 0], (2, 0, 1) | exists [37; 48; 50; 100; 0], (3, 2, 1) ];
        (split; [ | cbn; auto ]).
      - do 2 right. left. vm_compute. reflexivity.
      - do 7 right. left. vm_compute. reflexivity.
      - do 8 right. left. vm_compute. reflexivity.
    Qed.
    Ltac offP H ::= contradiction.
    (* run up to the next label operation or call *)
    Ltac go := repeat (lazymatch goal with
      | |- wp _ _ (Ssequence (Sset _ (Evar PR._sTextLabelsCount _)) _) _ _ _ => fail
      | |- wp _ _ (Ssequence (Ssequence (Ssequence (Ssequence (Sset _ (Evar PR._gEffectsMemoryPool _)) _) _) _) _) _ _ _ => fail
      | |- wp _ _ (Scall _ _ _) _ _ _ => fail | _ => idtac end; cst1).
    Ltac cm := repeat match goal with m : mem |- _ => clear m | m : Mem.mem' |- _ => clear m end.
    (* the known loads across U : unchanged_on P m m'; t closes P at a cell *)
    Ltac cu U t := lazymatch type of U with Mem.unchanged_on _ ?m ?m' => repeat match goal with K : Mem.load ?ch m ?b ?z = Some ?w |- _ =>
      assert (Mem.load ch m' b z = Some w) by (apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ intros ? _; t K | exact K ]); clear K end end.
    Ltac agt := match goal with A : agree ?L ?le, K : ?le ! ?x = Some ?v |- _ => let F := fresh in pose proof (A x _ eq_refl) as F; rewrite F in K; clear F; injection K as <- end.
    Ltac bys := let k := fresh in let c := fresh in let Nt := fresh in intros k c Nt; do 5 (destruct k as [ | k ]; [ cbn in Nt; first [ discriminate Nt | injection Nt as <-; assumption ] | ]); destruct k; discriminate Nt.
    (* S : St m1 .. and unchanged_on VP m1 m give St m *)
    Ltac sync S := match goal with U : Mem.unchanged_on VP _ _ |- _ => apply (st_new VP _ _ _ _ _ S) in U; [ | let X := fresh in intros ? ? X; exact X ]; clear S; rename U into S; cm end.
    Ltac inbd := apply gn_in; vm_compute; reflexivity.
    Theorem fmt_text_ok : forall x y vs vn t m' v, (forall b o, vs = Vptr b o -> o = Ptrofs.zero /\ exists g, In g STRF /\ Genv.find_symbol ge g = Some b) ->
      JX lp pb pa N mi -> eval_funcall function_entry2 ge mi (Internal PR.f_print_text_fmt_int) [x; y; vs; vn] t m' v -> JX lp pb pa N m' /\ Mem.unchanged_on KP mi m'.
    Proof.
      intros x y vs vn t m' v Hs J0 H. destruct (st0 J0) as (L & Bl & S0). clear J0.
      pattern v, m'. match goal with |- ?Q v m' => refine (fn_wpv ge _ _ _ _ _ _ Q H _) end. clear H v m' t.
      intros e m1 Al.
      assert (Fin : forall m2 mf L', Z.of_nat (length L') <= 52 -> St m2 L' L' (Z.of_nat (length L')) -> Mem.free_list m2 (blocks_of_env ge e) = Some mf -> JX lp pb pa N mf /\ Mem.unchanged_on KP mi mf).
      { intros m2 mf L' B' S' Fr. assert (Sf : St mf L' L' (Z.of_nat (length L'))).
        { apply (st_new VP _ _ _ _ _ S'); [ | intros b z X; exact X ]. apply (PollFlank.free_env_unch ge e m2 _ _ Fr). intros z b ty Hz i Vb.
          destruct (LocalVarsSurface.alloc_variables_not_valid _ _ _ _ _ _ Al _ _ _ Hz) as [ (? & X) | X ]; [ rewrite PTree.gempty in X; discriminate X | exact (X Vb) ]. }
        destruct Sf as (Jf & Uf). split; [ exists L'; split; assumption | exact Uf ]. }
      cbn [fn_vars PR.f_print_text_fmt_int] in Al. do 4 (inv Al; match goal with X : alloc_variables _ _ _ _ _ _ |- _ => rename X into Al end). inv Al.
      match goal with A1 : Mem.alloc mi _ _ = (?m1, ?b1), A2 : Mem.alloc ?m1 _ _ = (?m2, ?b2), A3 : Mem.alloc ?m2 _ _ = (?m3, ?b3), A4 : Mem.alloc ?m3 _ _ = (?m4, ?b4) |- _ =>
        rename b1 into bz; rename b2 into bw; rename b3 into bl; rename b4 into bi; rename m4 into ms;
        pose proof (Mem.fresh_block_alloc _ _ _ _ _ A1) as Vz; pose proof (Mem.valid_new_block _ _ _ _ _ A1) as Y1; pose proof (Mem.fresh_block_alloc _ _ _ _ _ A2) as X2;
        pose proof (Mem.valid_new_block _ _ _ _ _ A2) as Y2; pose proof (Mem.fresh_block_alloc _ _ _ _ _ A3) as X3; pose proof (Mem.valid_new_block _ _ _ _ _ A3) as Y3; pose proof (Mem.fresh_block_alloc _ _ _ _ _ A4) as X4;
        pose proof (Mem.valid_block_alloc _ _ _ _ _ A1) as W1; pose proof (Mem.valid_block_alloc _ _ _ _ _ A2) as W2; pose proof (Mem.valid_block_alloc _ _ _ _ _ A3) as W3;
        assert (S1 : St ms L L (Z.of_nat (length L))) by
          (apply (st_new VP _ _ _ _ _ S0); [ | intros b z X; exact X ];
           apply (Mem.unchanged_on_trans _ _ _ _ (Mem.alloc_unchanged_on _ _ _ _ _ _ A1)); apply (Mem.unchanged_on_trans _ _ _ _ (Mem.alloc_unchanged_on _ _ _ _ _ _ A2));
           apply (Mem.unchanged_on_trans _ _ _ _ (Mem.alloc_unchanged_on _ _ _ _ _ _ A3)); exact (Mem.alloc_unchanged_on _ _ _ _ _ _ A4)); clear A1 A2 A3 A4 end.
      assert (Vw : ~ Mem.valid_block mi bw) by auto. assert (Vl : ~ Mem.valid_block mi bl) by auto. assert (Vi : ~ Mem.valid_block mi bi) by auto 10.
      assert (D1 : bz <> bw) by (intros ->; auto). assert (D2 : bz <> bl) by (intros ->; auto). assert (D3 : bz <> bi) by (intros ->; auto).
      assert (D4 : bw <> bl) by (intros ->; auto). assert (D5 : bw <> bi) by (intros ->; auto). assert (D6 : bl <> bi) by (intros ->; auto).
      assert (Q1 : bz <> pb) by (intros ->; auto). assert (Q2 : bw <> pb) by (intros ->; auto). assert (Q3 : bl <> pb) by (intros ->; auto). assert (Q4 : bi <> pb) by (intros ->; auto 10).
      clear S0 Y1 Y2 Y3 X2 X3 X4 W1 W2 W3.
      match goal with |- wp _ ?e _ _ _ _ => assert (E0 : forall g, In g GN -> e ! g = None) end.
      { intros g I. rewrite !PTree.gso by (intros ->; revert I; apply forallb_not_in; vm_compute; reflexivity). apply PTree.gempty. }
      match goal with |- wp _ ?e _ (retQ _ ?q) _ _ => assert (Fin' : forall o Lz mm L', o = Out_normal \/ o = Out_return None -> Z.of_nat (length L') <= 52 -> St mm L' L' (Z.of_nat (length L')) -> retQ tvoid q o Lz mm) end.
      { intros o Lz mm L' [ -> | -> ] B' S' mf Fr; exact (Fin mm mf L' B' S' Fr). }
      clear Fin. change (fn_return PR.f_print_text_fmt_int) with tvoid. set (Post := retQ tvoid _) in *. clearbody Post.
      unfold PR.f_print_text_fmt_int. cbn [fn_body fn_params]. evs. change Ptrofs.zero with (Ptrofs.repr 0) in Hs.
      pose proof (Mem.unchanged_on_refl VP ms) as U.
      go. apply (st_new VP _ _ _ _ _ S1) in U; [ | intros b z X; exact X ]. clear S1. rename U into S1. cm.
      refine (alloc_st _ E0 PR._t'37 PR._t'36 _ _ _ L S1 Bl _ eq_refl _ _); [ reflexivity | | ].
      { intros Lz mm Sz. exact (Fin' _ _ _ _ (or_intror eq_refl) Bl Sz). }
      intros L1 m1 a s Sub Bn S2 Oa. assert (Ia : In (a, s) (L ++ [(a, s)])) by (apply in_or_app; right; left; reflexivity).
      assert (HL : lsub [(PR._str, vs); (PR._n, vn)] L1) by wsub.
      unfold kq. refine (wp_weak _ _ _ _ _ _ _ HL _). clear HL Sub L1 S1. pose proof (chunk_in _ _ _ _ _ _ S2 Ia) as Rg.
      assert (Ns : forall b z, ~ Mem.valid_block mi b -> b <> pb -> ~ SR b z).
      { intros b z V Q [ (E & _) | [ G | G ] ]; [ exact (Q E) | | ]; apply V; refine (Vg _ _ _ G); [ right; left | right; right; left ]; reflexivity. }
      cu Oa ltac:(fun _ => first [ exact (Ns _ _ Vz Q1) | exact (Ns _ _ Vw Q2) | exact (Ns _ _ Vl Q3) | exact (Ns _ _ Vi Q4) ]). clear Ns.
      apply wp_seq. lab E0 S2 Bn.
      eapply st_f; [ reflexivity | exact FX | reflexivity | lia | ]. intros v1 m2 W1. pose proof (st_lab _ _ _ _ _ _ _ _ _ _ S2 Ia W1 ltac:(lia) ltac:(cbn [size_chunk]; lia)) as S1. carry W1. clm m1. clear S2 W1 Oa m1.
      apply wp_seq. lab E0 S1 Bn.
      eapply st_f; [ reflexivity | exact FY | reflexivity | lia | ]. intros v2 m1 W1. pose proof (st_lab _ _ _ _ _ _ _ _ _ _ S1 Ia W1 ltac:(lia) ltac:(cbn [size_chunk]; lia)) as S2. carry W1. clm m2. clear S1 W1 m2.
      assert (NP : (forall b o, vs <> Vptr b o) \/ exists b, vs = Vptr b (Ptrofs.repr 0) /\ exists g, In g STRF /\ Genv.find_symbol ge g = Some b).
      { destruct vs as [ | | | | | b o ]; try (left; intros ? ?; discriminate). right. destruct (Hs _ _ eq_refl) as (-> & G). exists b. split; [ reflexivity | exact G ]. }
      clear Hs. pose proof (Mem.unchanged_on_refl VP m1) as U. unfold Swhile.
      destruct NP as [ NP | (b & -> & g & G & Sg) ].
      { go. destruct vs; try (destruct (NP _ _ eq_refl)); evs; intros w Ew; exact (nptr _ _ _ _ NP Ew _). }
      destruct (strf_lit _ G) as (l & ((i & w) & z) & Il & Pl). pose proof (in_map fst _ _ Il) as Io. cbn [fst] in Io.
      assert (Og : In g own) by (right; right; right; exact Io). pose proof (Vg _ _ Og Sg) as Vb.
      assert (R1 : b <> bz) by (intros ->; exact (Vz Vb)). assert (R2 : b <> bw) by (intros ->; exact (Vw Vb)). assert (R3 : b <> bl) by (intros ->; exact (Vl Vb)).
      assert (R4 : b <> bi) by (intros ->; exact (Vi Vb)). assert (R5 : b <> pb) by (intros ->; exact (Np _ Og Sg)).
      assert (By : bytes m1 b l) by (intros k c Nt; exact (c_lit _ _ _ _ _ _ _ _ (proj1 S2) _ _ _ _ _ Il Sg (map_nth_error _ _ _ Nt))).
      clear Il Io Og Sg G g.
      assert (Fw : 0 <= w <= 2) by (destruct Pl as [ E | [ E | [ E | [] ] ] ]; injection E as _ _ <- _; lia).
      pose proof Pl as Pl'. destruct Pl as [ E | [ E | [ E | [] ] ] ]; injection E as <- <- <- <-;
        pose proof (By 0%nat _ eq_refl) as B0; pose proof (By 1%nat _ eq_refl) as B1; pose proof (By 2%nat _ eq_refl) as B2; try pose proof (By 3%nat _ eq_refl) as B3; try pose proof (By 4%nat _ eq_refl) as B4;
        cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in B0, B1, B2; try (cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in B3); try (cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in B4); clear By.
      all: go.
      all: sync S2.
      all: (apply (wp_call ge Hcs); [ apply E0; inbd | ]); repeat (evs; unfold vK); evs.
      all: intros vr m2 (b0 & fd & t0 & F1 & F2 & Ev); rewrite (body_of _ _ _ _ ltac:(right; right; left; reflexivity) F1 F2) in Ev; clear F1 F2 fd b0; change (Ptrofs.repr 0) with Ptrofs.zero in Ev;
        match type of Ev with eval_funcall _ _ ?mm _ _ _ _ _ => rename mm into mp end.
      all: (eapply (parse_ok ge Hcs _ _ _ _ _ _ _ _ _ _ _ _ Pl') in Ev; [ | bys | first [ assumption | congruence ] .. ]); clear Pl'; destruct Ev as (Up & Pi & Pw & Pz).
      all: cu Up ltac:(fun K => pose proof (ldp _ _ _ _ _ K); unfold P3; repeat split; [ assumption | congruence .. ]); clm mp.
      all: (apply (st_new _ _ _ _ _ _ S2) in Up; [ | intros b0 z0 V0; unfold P3; repeat split; [ exact (Plt_Ple_trans _ _ _ V0 (Mem.unchanged_on_nextblock _ _ _ (proj2 S2))) | intros ->; contradiction .. ] ]).
      all: clear S2; rename Up into S2; clear mp; pose proof (Mem.unchanged_on_refl VP m2) as U.
      all: go.
      all: sync S2.
      (* format_integer *)
      all: lab E0 S2 Bn.
      all: go.
      all: (apply wp_callx; [ apply E0; inbd | ]); intros le vargs vr2 m3 A El (b0 & fd & t3 & F1 & F2 & Ev); rewrite (body_of _ _ _ _ ltac:(right; right; right; left; reflexivity) F1 F2) in Ev; clear F1 F2 fd b0;
        match type of Ev with eval_funcall _ _ ?mm _ _ _ _ _ => rename mm into mp end.
      all: repeat match goal with X : eval_exprlist _ _ _ _ _ _ _ |- _ => inv X end; repeat match goal with X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ev_tmp in X; agt end.
      all: match goal with X : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => eapply ev_adr in X; [ | eapply lvs_loc; reflexivity ]; subst end.
      all: match goal with X : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => eapply buf_ev in X; [ | exact A | reflexivity | reflexivity | lia ]; subst end.
      all: clear A le; repeat match goal with
        | C : sem_cast (Vint ?i) _ tint _ = Some ?v |- _ => assert (v = Vint i) by (cbn in C; injection C as <-; reflexivity); clear C; subst v
        | C : sem_cast (Vint _) _ _ _ = Some _ |- _ => cbn in C; injection C as <- | C : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn in C; injection C as <- end.
      all: match type of Ev with eval_funcall _ _ _ _ (?w :: _) _ _ _ => destruct (fmt_int ge Hcs _ _ _ _ _ _ Ev eq_refl) as (nn & ->) end; revert Ev; nrm; intros Ev.
      all: apply (fmt_ok ge Hcs (fun b0 fd => body_of _ _ b0 fd ltac:(do 4 right; left; reflexivity))) in Ev; [ | lia | lia ].
      all: cu Ev ltac:(fun K => split; [ congruence | intros (? & _); congruence ]); clm mp.
      all: (apply (st_in _ _ _ _ _ _ _ _ S2 Ia) in Ev; [ | intros b0 z0 V0 No; split; [ intros ->; contradiction | intros (? & ?); apply No; split; [ assumption | lia ] ] ]);
        clear S2; rename Ev into S2; repeat match goal with C : sem_cast _ _ _ _ = _ |- _ => clear C end; clear mp; pose proof (Mem.unchanged_on_refl VP m3) as U.
      all: go.
      all: sync S2.
      (* the length and the count *)
      all: lab E0 S2 Bn.
      all: apply wp_seq; apply wp_set_any; intros vlen.
      all: (eapply st_f; [ reflexivity | exact FL | reflexivity | lia | ]); intros v5 m5 W5; pose proof (st_lab _ _ _ _ _ _ _ _ _ _ S2 Ia W5 ltac:(lia) ltac:(cbn [size_chunk]; lia)) as S5; unfold kq.
      all: apply (cnt_st _ E0 _ _ _ _ _ _ _ S5 ltac:(lia)); intros Lz mz Sz;
        assert (Ln : Z.of_nat (length (L ++ [(a, s)])) = Z.of_nat (length L) + 1) by (rewrite app_length; cbn [length]; lia);
        (apply (Fin' _ _ _ (L ++ [(a, s)]) (or_introl eq_refl)); rewrite Ln; [ lia | exact Sz ]).
    Qed.
  End CALL.
End TXT.

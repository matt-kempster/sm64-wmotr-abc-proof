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
Lemma s_add : forall ge b j m v ty, ty = tshort \/ ty = tint -> 0 <= j < 52 ->
  sem_binary_operation ge Oadd (Vptr b (Ptrofs.repr 0)) (tarray (tptr TL) 52) (Vint (Int.repr j)) ty m = Some v -> v = Vptr b (Ptrofs.repr (4 * j)).
Proof.
  intros ge b j m v ty T Hj H. destruct T as [ -> | -> ]; cbn in H; injection H as <-; f_equal; rewrite Ptrofs.add_zero_l; unfold Ptrofs.mul, Ptrofs.of_ints; rewrite Int.signed_repr by num;
    rewrite (Ptrofs.unsigned_repr j) by num; reflexivity.
Qed.

Definition BD : list (ident * Clight.function) := [(memory._mem_pool_alloc, memory.f_mem_pool_alloc); (memory._mem_pool_free, memory.f_mem_pool_free);
  (PR._parse_width_field, PR.f_parse_width_field); (PR._format_integer, PR.f_format_integer); (PR._int_pow, PR.f_int_pow)].
Definition GN : list ident := own ++ map fst BD.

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
  End CALL.
End TXT.

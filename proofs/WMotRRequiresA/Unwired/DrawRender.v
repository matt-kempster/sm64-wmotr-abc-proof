(* ======================================================================= *)
(* DrawRender.v (unwired: waits for the drawing calls in the frame,          *)
(* docs/drawing-plan.md) -- render_text_labels keeps the drawing walk's       *)
(* invariant with JX, the labels' state.  The loop over the labels is by      *)
(* hand: at label k the chunks of labels k .. are still handed out; what it   *)
(* does between the frees is DrawWalk.run_ok's.                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool Permutation.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require hud print memory.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs Require MtxfBody.
From SM64.Proofs.WMotRRequiresA Require FootWalk.
From SM64.Proofs.WMotRRequiresA Require Import WpKit DrawPool DrawFmt DrawWalk DrawHud DrawLabels DrawText.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.

(* the temps a statement sets; no return in it; it ends normally *)
Fixpoint stp_ (s : statement) : list ident :=
  match s with Sset x _ | Scall (Some x) _ _ | Sbuiltin (Some x) _ _ _ => [x] | Ssequence a b | Sloop a b | Sifthenelse _ a b => stp_ a ++ stp_ b
  | Sswitch _ ls => sls_ ls | Slabel _ a => stp_ a | _ => [] end
with sls_ (ls : labeled_statements) : list ident := match ls with LSnil => [] | LScons _ s r => stp_ s ++ sls_ r end.
Fixpoint nrt (s : statement) : bool :=
  match s with Sreturn _ | Sswitch _ _ | Slabel _ _ | Sgoto _ => false | Ssequence a b | Sloop a b | Sifthenelse _ a b => nrt a && nrt b | _ => true end.
Fixpoint nb (s : statement) : bool :=
  match s with Sskip | Sassign _ _ | Sset _ _ | Scall _ _ _ => true | Ssequence a b | Sifthenelse _ a b => nb a && nb b | Sloop a b => nrt a && nrt b | _ => false end.
Lemma out_ok : forall ge e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out ->
  (nrt s = true -> forall v, out <> Out_return v) /\ (nb s = true -> out = Out_normal).
Proof.
  induction 1; cbn [nrt nb]; split; intros Hs; try discriminate Hs; try (intros; discriminate); try reflexivity;
    try (apply andb_prop in Hs as (A & B)); repeat match goal with H : _ /\ _ |- _ => destruct H end; auto.
  all: try solve [ destruct b; auto ].
  all: try solve [ exfalso; match goal with K : nb ?s = true -> ?o = Out_normal, A : nb ?s = true |- _ => specialize (K A) end; congruence ].
  all: try match goal with O : out_break_or_return _ _ |- _ => inv O end; try discriminate; try reflexivity.
  all: try solve [ intros w E; injection E as ->; match goal with K : nrt ?s = true -> _, A : nrt ?s = true |- _ => exact (K A _ eq_refl) end ].
  all: try solve [ exfalso; match goal with K : nrt ?s = true -> _, A : nrt ?s = true |- _ => exact (K A _ eq_refl) end ].
  all: match goal with K : nrt (Sloop _ _) = true -> _, K2 : nb (Sloop _ _) = true -> _ |- _ => cbn [nrt nb] in K, K2; rewrite A, B in K, K2; auto end.
Qed.
Lemma tmp_ok : forall ge e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> forall x, ~ In x (stp_ s) -> le' ! x = le ! x.
Proof.
  assert (Sq : forall ls, stp_ (seq_of_labeled_statement ls) = sls_ ls) by (induction ls as [ | c s r IH ]; [ reflexivity | cbn; rewrite IH; reflexivity ]).
  assert (Sd : forall ls x, In x (sls_ (select_switch_default ls)) -> In x (sls_ ls)).
  { induction ls as [ | c s r IH ]; intros x H; [ exact H | ]. destruct c; [ cbn in *; apply in_or_app; right; exact (IH _ H) | exact H ]. }
  assert (Sc : forall n ls r x, select_switch_case n ls = Some r -> In x (sls_ r) -> In x (sls_ ls)).
  { induction ls as [ | c s q IH ]; intros r x E H; [ discriminate E | ]. cbn in E. destruct c as [ c | ]; [ destruct (zeq c n); [ injection E as <-; exact H | ] | ]; cbn; apply in_or_app; right; exact (IH _ _ E H). }
  induction 1; intros x N; cbn [stp_] in N; try reflexivity; try (rewrite in_app_iff in N).
  - apply PTree.gso. intros ->. apply N. left. reflexivity.
  - destruct optid; [ | reflexivity ]. apply PTree.gso. intros ->. apply N. left. reflexivity.
  - destruct optid; [ | reflexivity ]. apply PTree.gso. intros ->. apply N. left. reflexivity.
  - rewrite IHexec_stmt2, IHexec_stmt1 by tauto. reflexivity.
  - apply IHexec_stmt. tauto.
  - apply IHexec_stmt. destruct b; tauto.
  - apply IHexec_stmt. tauto.
  - rewrite IHexec_stmt2, IHexec_stmt1 by tauto. reflexivity.
  - rewrite IHexec_stmt3, IHexec_stmt2, IHexec_stmt1 by (cbn [stp_]; rewrite ?in_app_iff; tauto). reflexivity.
  - apply IHexec_stmt. rewrite Sq. intros I. apply N. unfold select_switch in I. destruct (select_switch_case n sl) eqn:E; [ exact (Sc _ _ _ _ E I) | exact (Sd _ _ I) ].
Qed.

Fixpoint tl8 (n : nat) (s : statement) : statement := match n, s with S k, Ssequence _ b => tl8 k b | _, _ => s end.
Definition hd8 (s : statement) : statement := match s with Ssequence a _ => a | _ => s end.
Definition part (n : nat) : statement := hd8 (tl8 n (fn_body PR.f_render_text_labels)).
Definition FOR : statement := Eval cbv [part hd8 tl8 fn_body PR.f_render_text_labels] in part 7.
Definition JL : statement := Eval cbv [FOR] in match FOR with Ssequence _ (Sloop (Ssequence _ (Ssequence j _)) _) => j | _ => Sskip end.
Definition T1 : tab := filter (fun p => mem_id (fst p) [PR._char_to_glyph_index; PR._add_glyph_texture; PR._render_textrect; PR._clip_to_bounds; PR._alloc_display_list; PR._segmented_to_virtual]) T.
Lemma T1_len : length T1 = 6%nat. Proof. vm_compute. reflexivity. Qed.
Definition SP1 : list (ident * list acls) := [(PR._guOrtho, [Good; Any; Any; Any; Any; Any; Any; Any])].
Lemma T1_chk : tab_chk WG PG NG [] T1 = true. Proof. vm_compute. reflexivity. Qed.
Lemma T1_chk1 : tab_chk WG PG NG SP1 T1 = true. Proof. vm_compute. reflexivity. Qed.
Definition ALLT : list ident := map fst (fn_temps PR.f_render_text_labels).
Lemma JL_chk : forall X, chk WG PG NG [] T1 [] (ALLT ++ X) [] [] false JL = true. Proof. intros X. vm_compute. reflexivity. Qed.
Definition RR : row := r0 PR.f_render_text_labels.
Definition FLr : list ident := fl_of WG PG T1 RR.
Definition SLr : list ident := sl_of PG RR.
Definition FL4 : list ident := filter (fun x => negb (Pos.eqb x PR.__g__3 || Pos.eqb x PR._t'6)) ALLT.

Section REN.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Hypothesis Hcs : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Hypothesis Hcm : forall id co, (prog_comp_env memory.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Hypothesis Hcp : forall id co, (prog_comp_env PR.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Hypothesis Hbd : forall g f, In (g, f) BD -> exists b, Genv.find_symbol ge g = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f).
  Hypothesis Hex : forall g, In g own -> exists b, Genv.find_symbol ge g = Some b.
  Variables (pb : block) (pa N : Z).
  Hypothesis Hr : 0 <= pa /\ 0 <= N /\ pa + 16 + N <= 4294967295.
  Hypothesis Npa : forall g, In g (own ++ WG ++ PG ++ NG) -> Genv.find_symbol ge g <> Some pb.
  Variable m0 : mem.
  Hypothesis Hglob : forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m0 b.
  Hypothesis Vp : Mem.valid_block m0 pb.
  Hypothesis HresT : forall i q, In (i, q) T -> exists bi, Genv.find_symbol ge i = Some bi /\ Genv.find_funct ge (Vptr bi Ptrofs.zero) = Some (Internal (r_f q)).
  Notation ptr z := (Vptr pb (Ptrofs.repr z)).
  Notation JC := (JC lp pb pa N).
  Notation SR := (SR lp pb pa N).
  Notation KP := (KP lp pb pa N).
  Notation IV J := (Inv lp WP PG NG m0 J).
  Notation RL J := (Rel lp WP WG PG NG m0 SR J).
  Lemma Np : forall g, In g own -> Genv.find_symbol ge g <> Some pb.
  Proof. intros g I. apply Npa. apply in_or_app. left. exact I. Qed.
  Lemma vm : forall J m b, IV J m -> Mem.valid_block m0 b -> Mem.valid_block m b.
  Proof. intros J m b I V. exact (Plt_Ple_trans _ _ _ V (i_nb _ _ _ _ _ _ _ I)). Qed.
  Lemma own_ng : disj own (WG ++ PG ++ NG) = true. Proof. vm_compute. reflexivity. Qed.
  Lemma nSR : forall g b z, In g (WG ++ PG ++ NG) -> Genv.find_symbol ge g = Some b -> ~ SR b z.
  Proof.
    intros g b z G S [ (-> & _) | [ Q | Q ] ]; [ exact (Npa g (in_or_app _ _ _ (or_intror G)) S) | | ];
      [ exact (disj_ne lp own _ _ _ _ own_ng ltac:(right; left; reflexivity) G Q S) | exact (disj_ne lp own _ _ _ _ own_ng ltac:(right; right; left; reflexivity) G Q S) ].
  Qed.
  (* a change of the labels' bytes only *)
  Lemma sr_rel : forall (J J' : mem -> Prop) m m', IV J m -> J' m' -> Mem.unchanged_on (KP m) m m' -> RL J' m m'.
  Proof.
    intros J J' m m' I Hj U. split.
    - constructor; [ exact (Ple_trans _ _ _ (i_nb _ _ _ _ _ _ _ I) (Mem.unchanged_on_nextblock _ _ _ U)) | | | exact Hj ].
      + intros g b G S. destruct (i_pg _ _ _ _ _ _ _ I g b G S) as (v & L & Sv). exists v. split; [ | exact Sv ].
        apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact L ]. intros i _. split; [ exact (vm _ _ _ I (Hglob _ _ S)) | ].
        exact (nSR g b i (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl G)))) S).
      + intros g b v G S L. apply (i_ng _ _ _ _ _ _ _ I g b v G S). rewrite <- L. symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ exact (vm _ _ _ I (Hglob _ _ S)) | ].
        intros i _. split; [ exact (vm _ _ _ I (Hglob _ _ S)) | ]. exact (nSR g b i (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror G)))) S).
    - eapply Mem.unchanged_on_implies; [ exact U | ]. intros b z (V & _ & Ns) _. split; [ exact (vm _ _ _ I V) | exact Ns ].
  Qed.
  Lemma rl_tr : forall J J' a b c, RL J a b -> RL J' b c -> RL J' a c.
  Proof. intros J J' a b c (_ & U1) (I & U2). split; [ exact I | exact (Mem.unchanged_on_trans _ _ _ _ U1 U2) ]. Qed.
  Lemma iv_j : forall (J J' : mem -> Prop) m, IV J m -> J' m -> IV J' m.
  Proof. intros J J' m [ A B C _ ] H. constructor; assumption. Qed.
  Lemma JC_nil : forall m live L n, JC m live L n -> JC m [] [] n.
  Proof.
    intros m live L n [ J1 (free & F & W & H) J3 J4 J5 J6 J7 ]. constructor; try assumption.
    - exists free. split; [ exact F | split; [ exact (proj2 (wfc_app _ _ _ _ W)) | constructor ] ].
    - constructor.
    - intros b i p _ X. destruct i; discriminate X.
  Qed.
  (* sTextLabelsCount = 0 *)
  Definition Z0S : statement := Sassign (Evar PR._sTextLabelsCount tshort) (Econst_int (Int.repr 0) tint).
  Lemma cnt0 : forall J m live L n le t le' m' out, IV J m -> JC m live L n -> exec_stmt function_entry2 ge empty_env le m Z0S t le' m' out ->
    out = Out_normal /\ RL (JX lp pb pa N) m m'.
  Proof.
    intros J m live L n le t le' m' out I Jc X. destruct (Hex PR._sTextLabelsCount ltac:(right; right; left; reflexivity)) as (bc & Sc).
    assert (W : wp ge empty_env Z0S (fun o _ m1 => o = Out_normal /\ Mem.store Mint16signed m bc 0 (Vint (Int.repr 0)) = Some m1) [] m).
    { unfold Z0S. eapply (wp_assign ge Hcs); [ reflexivity | ]. evs. intros b Sb. rewrite Sc in Sb. injection Sb as <-. split; [ reflexivity | ]. nrm. intros m1 W. split; [ reflexivity | exact W ]. }
    destruct (W le t le' m' out ltac:(intros ? ? F; discriminate F) X) as (_ & _ & -> & St0). split; [ reflexivity | ].
    destruct (st_cnt lp pb pa N Hr Np m m m' live L n 0 bc (conj Jc (Mem.unchanged_on_refl _ _)) Sc St0 ltac:(lia)) as (J' & U').
    apply (sr_rel J _ _ _ I); [ | exact U' ]. exists []. split; [ cbn; lia | exact (JC_nil _ _ _ _ J') ].
  Qed.

  (* what DrawWalk gives for a piece of the body *)
  Lemma Hw1 : forallb (fun g => mem_id g WG) WP = true /\ disj PG WG = true /\ disj NG WG = true /\ disj NG PG = true.
  Proof. vm_compute. auto. Qed.
  Lemma Hres1 : forall i q, In (i, q) T1 -> exists bi, Genv.find_symbol ge i = Some bi /\ Genv.find_funct ge (Vptr bi Ptrofs.zero) = Some (Internal (r_f q)).
  Proof. intros i q I. apply filter_In in I as (I & _). exact (HresT _ _ I). Qed.
  Definition Pt0 := Pt lp WP WG m0.
  Lemma env0 : FW.Env lp WG m0 [] empty_env.
  Proof. split; [ | split ]; [ intros x b ty H; rewrite PTree.gempty in H; discriminate H | intros x _; apply PTree.gempty | intros x H; discriminate H ]. Qed.
  Lemma piece : forall SPx (J : mem -> Prop) fl nl sl s le m t le' m' out,
    (forall m m', Mem.unchanged_on (R lp WG PG m0) m m' -> J m -> J m') -> tab_chk WG PG NG SPx T1 = true ->
    (forall fid cs b fd m vs t m' v, In (fid, cs) SPx -> Genv.find_symbol ge fid = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> IV J m -> Forall2 (acl lp WG m0) cs vs ->
       eval_funcall function_entry2 ge m fd vs t m' v -> RL J m m') ->
    chk WG PG NG SPx T1 [] fl nl sl false s = true -> Pt0 fl nl sl le -> IV J m -> exec_stmt function_entry2 ge empty_env le m s t le' m' out ->
    RL J m m' /\ Pt0 fl nl sl le'.
  Proof.
    intros SPx J fl nl sl s le m t le' m' out Hj Tc Hsp C P I X. destruct Hw1 as (W1 & W2 & W3 & W4).
    destruct (proj1 (run_ok lp WP WG PG NG SPx T1 m0 SR J Hglob W1 W2 W3 W4 Hj Tc Hres1 Hsp) _ _ _ _ _ _ _ _ X [] fl nl sl false env0 P C I) as (A & B & _). split; assumption.
  Qed.
  Lemma jc_r : forall live L n m m', Mem.unchanged_on (R lp WG PG m0) m m' -> JC m live L n -> JC m' live L n.
  Proof.
    intros live L n m m' U. apply (JC_walk lp pb pa N Hr m0 _ _ _ _ _ Hglob Vp); [ | exact U ]. intros g G. apply Npa. apply in_or_app. right. rewrite app_assoc. apply in_or_app. left. exact G.
  Qed.
  Lemma jx_r : forall m m', Mem.unchanged_on (R lp WG PG m0) m m' -> JX lp pb pa N m -> JX lp pb pa N m'.
  Proof. intros m m' U (L & B & J). exists L. split; [ exact B | exact (jc_r _ _ _ _ _ U J) ]. Qed.

  (* drawing one label *)
  Lemma jl_ok : forall live L n k m, IV (fun m => JC m live L n) m ->
    wp ge empty_env JL (fun o L1 m1 => o = Out_normal /\ RL (fun m => JC m live L n) m m1 /\ lsub [(PR._i, k)] L1) [(PR._i, k)] m.
  Proof.
    intros live L n k m I le t le' m' out A X. exists [(PR._i, k)]. split.
    - intros x v F. cbn [fnd] in F. destruct (Pos.eqb_spec x PR._i) as [ -> | _ ]; [ | discriminate F ]. rewrite (tmp_ok _ _ _ _ _ _ _ _ _ X) by (apply forallb_not_in; vm_compute; reflexivity). apply A. exact F.
    - split; [ exact (proj2 (out_ok _ _ _ _ _ _ _ _ _ X) ltac:(vm_compute; reflexivity)) | ]. split; [ | intros x v F; exact F ].
      refine (proj1 (piece [] (fun m => JC m live L n) (ALLT ++ map fst (PTree.elements le)) [] [] JL le m t le' m' out (jc_r live L n) T1_chk _ (JL_chk _) _ I X)); [ intros ? ? ? ? ? ? ? ? ? [] | ].
      split; [ | split; intros x v F; discriminate F ]. intros x v F. split; [ | intros Y; discriminate Y ]. intros Y. exfalso.
      apply PTree.elements_correct in F. apply (in_map fst) in F. apply (MtxfBody.mem_id_notin _ _ Y). apply in_or_app. right. exact F.
  Qed.
  Lemma skipn_nth : forall (A : Type) k (l : list A) x, nth_error l k = Some x -> skipn k l = x :: skipn (S k) l.
  Proof. induction k as [ | k IH ]; intros [ | y l ] x H; try discriminate H; [ injection H as ->; reflexivity | exact (IH l x H) ]. Qed.
  Definition HD (L : list (Z * Z)) (k : nat) : mem -> Prop := fun m => JC m (skipn k L) L (Z.of_nat (length L)).
  Lemma for_ok : forall L m, Z.of_nat (length L) <= 52 -> IV (HD L 0) m -> wp ge empty_env FOR (fun o _ m1 => o = Out_normal /\ RL (HD L (length L)) m m1) [] m.
  Proof.
    intros L m Bl I0. destruct (Hex PR._sTextLabelsCount ltac:(right; right; left; reflexivity)) as (bc & Sc). destruct (Hex PR._sTextLabels ltac:(right; left; reflexivity)) as (bt & Sl).
    destruct (Hex PR._gEffectsMemoryPool ltac:(left; reflexivity)) as (bp & Sp).
    assert (E0 : forall g, In g GN -> empty_env ! g = None) by (intros g _; apply PTree.gempty).
    unfold FOR. stp. stp.
    apply (wp_loop _ _ (fun Lx m1 => exists k, (k <= length L)%nat /\ lsub [(PR._i, Vint (Int.repr (Z.of_nat k)))] Lx /\ RL (HD L k) m m1)).
    { exists 0%nat. split; [ lia | split; [ known | split; [ exact I0 | apply Mem.unchanged_on_refl ] ] ]. }
    intros Lx m1 (k & Bk & HL & R1). refine (wp_weak _ _ _ _ _ _ _ HL _). clear HL Lx. pose proof (i_jx _ _ _ _ _ _ _ (proj1 R1)) as J1. unfold HD in J1.
    do 3 stp. intros b Sb. rewrite Sc in Sb. injection Sb as <-. intros v E. change (Ptrofs.unsigned (Ptrofs.repr 0)) with 0 in E. rewrite (c_cnt _ _ _ _ _ _ _ _ J1 _ Sc) in E. injection E as <-. evs.
    stp. rewrite lt_repr by lia. destruct (Z.ltb_spec (Z.of_nat k) (Z.of_nat (length L))) as [ C | C ]; evs.
    2: { stp. split; [ reflexivity | ]. replace (length L) with k by lia. exact R1. }
    stp. apply (wp_weak _ _ _ _ _ [(PR._i, Vint (Int.repr (Z.of_nat k)))]); [ known | ].
    apply (wp_mid ge empty_env JL _ _ _ _ _ (jl_ok _ _ _ _ _ (proj1 R1))). intros o Lx m2 (-> & R2 & HL). refine (wp_weak _ _ _ _ _ _ _ HL _). clear HL Lx.
    pose proof (i_jx _ _ _ _ _ _ _ (proj1 R2)) as J2. cbv beta in J2.
    stp. stp. intros b Sb. rewrite Sp in Sb. injection Sb as <-. intros v E. change Mptr with Mint32 in E. change (Ptrofs.unsigned (Ptrofs.repr 0)) with 0 in E. rewrite (c_pool _ _ _ _ _ _ _ _ J2 _ Sp) in E. injection E as <-. evs.
    destruct (nth_error L k) as [ (a, s) | ] eqn:Nk; [ | apply nth_error_None in Nk; lia ].
    apply wp_seq. apply (wp_ld ge empty_env _ _ Mint32 bt (4 * Z.of_nat k)); [ | reflexivity | reflexivity | lia | ].
    { intros le A. refine (lvs_slot lp empty_env E0 _ _ m2 _ _ _ _ A (or_intror eq_refl) _ _ Sl); [ reflexivity | lia ]. }
    intros v E. rewrite (c_lab _ _ _ _ _ _ _ _ J2 _ _ _ Sl Nk) in E. injection E as <-. evs. cbn [fst].
    apply (wp_call ge Hcs); [ reflexivity | ]. evs. intros vr m3 (b & fd & t0 & F1 & F2 & Ev). rewrite (body_of lp Hbd _ _ _ _ ltac:(right; left; reflexivity) F1 F2) in Ev. clear F1 F2 fd b.
    assert (Bs : skipn k L = (a, s) :: skipn (S k) L) by exact (skipn_nth _ _ _ _ Nk). destruct (c_pst _ _ _ _ _ _ _ _ J2) as (free & Fr). rewrite Bs in Fr.
    destruct (free_ok ge Hcs Hcm pb pa N Hr _ _ _ _ _ _ _ _ Fr Ev) as (O & Fr').
    assert (R3 : RL (HD L (S k)) m2 m3).
    { apply (sr_rel _ _ _ _ (proj1 R2)).
      - refine (JC_re lp pb pa N _ _ _ _ _ _ _ O _ Fr' _ J2); [ intros g b z G Sg (-> & _); exact (Np _ G Sg) | ]. pose proof (c_len _ _ _ _ _ _ _ _ J2) as Ln. rewrite Bs in Ln. inv Ln. assumption.
      - eapply Mem.unchanged_on_implies; [ exact O | ]. intros b z (_ & Ns) _ X. apply Ns. left. exact X. }
    stp. exists (S k). split; [ lia | split; [ rewrite add_repr; replace (Z.of_nat k + 1) with (Z.of_nat (S k)) by lia; known | ] ].
    exact (rl_tr _ _ _ _ _ (rl_tr _ _ _ _ _ R1 R2) R3).
  Qed.

  Hypothesis HgO : forall b fd m vs t m' v, Genv.find_symbol ge PR._guOrtho = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> IV (JX lp pb pa N) m ->
    Forall2 (acl lp WG m0) [Good; Any; Any; Any; Any; Any; Any; Any] vs -> eval_funcall function_entry2 ge m fd vs t m' v -> RL (JX lp pb pa N) m m'.
  Lemma seqi : forall e le m a b t le' m' out, exec_stmt function_entry2 ge e le m (Ssequence a b) t le' m' out ->
    (exists t1 le1 m1 t2, exec_stmt function_entry2 ge e le m a t1 le1 m1 Out_normal /\ exec_stmt function_entry2 ge e le1 m1 b t2 le' m' out)
    \/ (exec_stmt function_entry2 ge e le m a t le' m' out /\ out <> Out_normal).
  Proof. intros e le m a b t le' m' out X. inv X; [ left; do 4 eexists; split; eassumption | right; split; assumption ]. Qed.
  Lemma pc1 : forall s le m1 t1 le1 m2 o, chk WG PG NG SP1 T1 [] FLr [] SLr false s = true -> Pt0 FLr [] SLr le -> IV (JX lp pb pa N) m1 -> exec_stmt function_entry2 ge empty_env le m1 s t1 le1 m2 o ->
    RL (JX lp pb pa N) m1 m2 /\ Pt0 FLr [] SLr le1.
  Proof.
    intros s le m1 t1 le1 m2 o C P I E. refine (piece SP1 _ _ _ _ s le m1 t1 le1 m2 o jx_r T1_chk1 _ C P I E).
    intros fid cs b fd m3 vs t3 m4 w Is. vm_compute in Is. destruct Is as [ Q | [] ]. injection Q as <- <-. apply HgO.
  Qed.
  Theorem render_ok : forall m t m' v, IV (JX lp pb pa N) m -> eval_funcall function_entry2 ge m (Internal PR.f_render_text_labels) [] t m' v -> RL (JX lp pb pa N) m m'.
  Proof.
    intros m t m' v I0 H. inv H. match goal with Y : function_entry2 _ _ _ _ _ _ _ |- _ => inv Y end.
    match goal with Y : alloc_variables _ _ _ _ _ _ |- _ => inv Y end.
    match goal with Y : bind_parameter_temps _ _ ?a = Some ?b |- _ => assert (E : create_undef_temps (fn_temps PR.f_render_text_labels) = b) by (injection Y; auto); clear Y; rewrite <- E in *; clear E end.
    match goal with Y : Mem.free_list _ _ = Some _ |- _ => cbn in Y; injection Y as -> end. match goal with Y : outcome_result_value _ _ _ _ |- _ => clear Y end.
    match goal with Y : exec_stmt _ _ _ _ ?ma _ _ _ _ _ |- _ => rename Y into X; rename ma into ms end.
    assert (P0 : Pt0 FLr [] SLr (create_undef_temps (fn_temps PR.f_render_text_labels))).
    { split; [ apply FW.undef_Pt | ]. split; intros t0 w _ Ht; apply MtxfBody.create_undef_temps_get in Ht; left; exact Ht. }
    revert X P0. generalize (create_undef_temps (fn_temps PR.f_render_text_labels)) as le0. intros le0 X P0.
    assert (R0 : RL (JX lp pb pa N) ms ms) by (split; [ exact I0 | apply Mem.unchanged_on_refl ]).
    change (fn_body PR.f_render_text_labels) with (Ssequence (part 0) (Ssequence (part 1) (Ssequence (part 2) (Ssequence (part 3) (Ssequence (part 4) (Ssequence (part 5) (Ssequence (part 6)
      (Ssequence (part 7) (Ssequence (part 8) Z0S))))))))) in X.
    Ltac pc X P0 R0 := apply seqi in X as [ (? & ? & ? & ? & Xa & X) | (Xa & _) ];
      (eapply pc1 in Xa; [ | vm_compute; reflexivity | exact P0 | exact (proj1 R0) ]); destruct Xa as (Ra & Pa); apply (rl_tr _ _ _ _ _ R0) in Ra; [ clear R0 P0; rename Ra into R0; rename Pa into P0 | exact Ra ].
    pc X P0 R0. pc X P0 R0.
    (* no display list left: the count is dropped, the chunks leak *)
    destruct (i_jx _ _ _ _ _ _ _ (proj1 R0)) as (L0 & B0 & J0).
    apply seqi in X as [ (t2 & le2' & m2 & t3 & Xa & X) | (Xa & No) ].
    2: { change (part 2) with (Sifthenelse (Ebinop Oeq (Etempvar PR._mtx (tptr (Tunion PR.__228 noattr))) (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint) (Ssequence Z0S (Sreturn None)) Sskip) in Xa.
      inversion Xa; subst; clear Xa. match goal with Y : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b end.
      2: { match goal with Y : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Y end. contradiction No; reflexivity. }
      match goal with Y : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => apply seqi in Y as [ (t2 & le2' & m2 & t3 & Xa & Xb) | (Xa & _) ] end;
        apply (cnt0 _ _ _ _ _ _ _ _ _ _ (proj1 R0) J0) in Xa; destruct Xa as (_ & Ra); apply (rl_tr _ _ _ _ _ R0) in Ra; [ inv Xb; exact Ra | exact Ra ]. }
    change (part 2) with (Sifthenelse (Ebinop Oeq (Etempvar PR._mtx (tptr (Tunion PR.__228 noattr))) (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint) (Ssequence Z0S (Sreturn None)) Sskip) in Xa.
    inversion Xa; subst; clear Xa. match goal with Y : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b end.
    { match goal with Y : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => apply seqi in Y as [ (? & ? & ? & ? & _ & Xb) | (_ & No) ] end; [ inv Xb | contradiction No; reflexivity ]. }
    match goal with Y : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Y end. clear L0 B0 J0.
    pc X P0 R0. pc X P0 R0. pc X P0 R0. pc X P0 R0.
    destruct (i_jx _ _ _ _ _ _ _ (proj1 R0)) as (L & Bl & J).
    assert (A0 : forall le : temp_env, agree [] le) by (intros ? ? ? F; discriminate F).
    assert (F0 : forall le mx t1 le1 m1 o, le = le -> RL (JX lp pb pa N) ms mx -> JC mx L L (Z.of_nat (length L)) -> exec_stmt function_entry2 ge empty_env le mx (part 7) t1 le1 m1 o ->
      o = Out_normal /\ RL (HD L (length L)) ms m1).
    { intros lx mx tx lx1 mx1 ox _ Rx Jx E. change (part 7) with FOR in E. destruct (for_ok L mx Bl (iv_j _ _ _ (proj1 Rx) Jx) _ _ _ _ _ (A0 lx) E) as (_ & _ & -> & R1). split; [ reflexivity | exact (rl_tr _ _ _ _ _ Rx R1) ]. }
    apply seqi in X as [ (t7 & le7 & m7 & t8 & Xa & X) | (Xa & No) ]; [ | destruct (F0 _ _ _ _ _ _ eq_refl R0 J Xa) as (-> & _); contradiction No; reflexivity ].
    destruct (F0 _ _ _ _ _ _ eq_refl R0 J Xa) as (_ & R7).
    assert (P7 : Pt0 FL4 [] [PR._t'6] le7).
    { pose proof (tmp_ok _ _ _ _ _ _ _ _ _ Xa) as Tm. change (part 7) with FOR in Tm. destruct P0 as (Pa & _ & Pc).
      assert (Ck : forallb (fun x => mem_id x FL4) (stp_ FOR ++ FLr) = true) by (vm_compute; reflexivity). rewrite forallb_forall in Ck.
      split; [ | split; [ intros ? ? F; discriminate F | ] ].
      - intros y w F. split; [ | intros Y; discriminate Y ]. intros Nx.
        assert (Nt : ~ In y (stp_ FOR ++ FLr)) by (intros I; rewrite (Ck _ I) in Nx; discriminate Nx). rewrite in_app_iff in Nt.
        rewrite Tm in F by tauto. apply (proj1 (Pa y w F)). destruct (mem_id y FLr) eqn:M; [ | reflexivity ]. exfalso. apply Nt. right. apply existsb_exists in M as (q & I & E). apply Pos.eqb_eq in E. subst q. exact I.
      - intros y w M F. cbn [mem_id existsb] in M. destruct (Pos.eqb_spec y PR._t'6) as [ -> | ]; [ | discriminate M ].
        rewrite Tm in F by (apply forallb_not_in; vm_compute; reflexivity). refine (Pc _ _ _ F); vm_compute; reflexivity. }
    assert (P8 : forall t1 le1 m1 o, exec_stmt function_entry2 ge empty_env le7 m7 (part 8) t1 le1 m1 o -> RL (HD L (length L)) ms m1).
    { intros tx lx1 mx1 ox E. refine (rl_tr _ _ _ _ _ R7 (proj1 (piece [] (HD L (length L)) FL4 [] [PR._t'6] (part 8) le7 m7 tx lx1 mx1 ox (jc_r _ L _) T1_chk _ _ P7 (proj1 R7) E))); [ intros ? ? ? ? ? ? ? ? ? [] | vm_compute; reflexivity ]. }
    apply seqi in X as [ (t9 & le9 & m9 & t10 & Xb & X) | (Xb & No) ].
    - apply P8 in Xb. destruct (cnt0 _ _ _ _ _ _ _ _ _ _ (proj1 Xb) (i_jx _ _ _ _ _ _ _ (proj1 Xb)) X) as (_ & R9). exact (rl_tr _ _ _ _ _ Xb R9).
    - contradiction No. exact (proj2 (out_ok _ _ _ _ _ _ _ _ _ Xb) ltac:(vm_compute; reflexivity)).
  Qed.
End REN.

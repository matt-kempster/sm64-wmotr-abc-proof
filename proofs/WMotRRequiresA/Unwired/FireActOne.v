(* Copy of DryActOne.v with the bit of PARTICLE_FIRE added to the mask (4448 -> 6496); delete it when DryActOne.v's own mask has the bit. *)
(* FireActOne.v -- a checked run with at most one step (perform_air_step / perform_ground_step) that ends with a good floorHeight keeps Iv. *)
(* A step may store any floorHeight, and the sound word can be the water sound only if it is low.  After the step nothing stores floorHeight, *)
(* so a good one at the end was good right after the step: nothing is needed about find_floor or the surfaces. *)
(* Modes of Iv: A (all bits of WAT clear, KA), T (no bits, no K), X x (no bits, floorHeight's cell reads x). *)
From Coq Require Import ZArith Lia List Bool String Reals.
From Flocq Require Import Binary.
From compcert Require Import Coqlib Maps Integers Floats Values AST Events Ctypes Cop Clight ClightBigstep Memory Globalenvs Linking.
From SM64.Generated Require level_update mario interaction.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import FireActCk FireActSound.
From SM64.Proofs.WMotRRequiresA.Unwired Require FirePf.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Definition snd_ok (v : val) : Prop := exists i, v = Vint i /\ Int.shl i (Int.repr 16) <> FirePf.WSND.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation ge := (lp_ge lp).
Variables bm gb ab tb rb : block.
Variable yx : xblk.
Variable SafeB : block -> Prop.
Hypothesis Sbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
Hypothesis Sgb : Genv.find_symbol ge mario._gMarioState = Some gb.
Hypothesis Sab : Genv.find_symbol ge mario._gMarioAnimsBuf = Some ab.
Hypothesis Stb : Genv.find_symbol ge interaction._gGlobalTimer = Some tb.
Hypothesis Srb : Genv.find_symbol ge mario._sTerrainSounds = Some rb.
Hypothesis Hrb : Xok ge SafeB rb yx.
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis HQ : forall b, SafeB b -> ~ QB lp b.
Notation evf := (eval_funcall function_entry2 ge).
Notation exs := (exec_stmt function_entry2 ge).
Notation Ld m ch z := (Mem.load ch m bm z).

Definition TBL (m : mem) : Prop := forall z v, Mem.load Mint8signed m rb z = Some v -> snd_ok v.
Definition KB (m : mem) : Prop := Ld m Mint16signed 118 = Some (Vint (Int.repr (-11000))) /\ TBL m.
Definition KA (m : mem) : Prop := (exists i, Ld m Mint32 20 = Some (Vint i) /\ i <> FirePf.WSND) /\ KB m.
Definition KX (x : option val) (m : mem) : Prop := Ld m Mfloat32 112 = x.
Definition Good (m : mem) : Prop := exists fh, Ld m Mfloat32 112 = Some (Vsingle fh) /\ Binary.is_finite 24 128 fh = true /\ (-11000 <= Binary.B2R 24 128 fh)%R.
Definition Kst (W : list (Z * Z)) (K : mem -> Prop) : Prop :=
  forall m m', (forall ch z, In (ch, z) (CELLS W) -> Mem.load ch m' bm z = Mem.load ch m bm z) -> (forall ch z, Mem.load ch m' rb z = Mem.load ch m rb z) -> K m -> K m'.
Lemma tbl_st : forall m m', (forall ch z, Mem.load ch m' rb z = Mem.load ch m rb z) -> TBL m -> TBL m'.
Proof. intros m m' E T z v L. rewrite E in L. exact (T z v L). Qed.
Lemma kb1 : Kst W1 KB.
Proof. intros m m' E E2 (A & B). split; [ rewrite (E Mint16signed 118 ltac:(cbn; auto)); exact A | exact (tbl_st _ _ E2 B) ]. Qed.
Lemma ka0 : Kst W0 KA.
Proof.
  intros m m' E E2 ((i & L & D) & A & B). split; [ exists i; rewrite (E Mint32 20 ltac:(cbn; auto)); auto | ].
  split; [ rewrite (E Mint16signed 118 ltac:(cbn; auto)); exact A | exact (tbl_st _ _ E2 B) ].
Qed.
Lemma kx0 : forall x, Kst W0 (KX x).
Proof. intros x m m' E _ A. unfold KX in *. rewrite (E Mfloat32 112 ltac:(cbn; auto)). exact A. Qed.
Lemma kt0 : Kst W0 (fun _ => True).
Proof. intros m m' _ _ _. exact I. Qed.

Notation Iv := (FireActSound.Iv lp bm gb ab tb rb yx SafeB).
Notation vc := (FireActSound.vc lp bm gb ab tb rb yx SafeB).
Notation TT := (FireActSound.TT lp bm gb ab tb rb yx SafeB).
Notation EE := (FireActSound.EE lp bm gb ab tb rb SafeB).
Notation RO := (FireActSound.RO lp bm gb ab tb rb yx SafeB).
Notation FG := (FireActSound.FG lp bm gb ab tb rb yx SafeB).
Notation IvA := (Iv 6496 KA).
Notation IvT := (Iv 0 (fun _ => True)).
Notation IvX x := (Iv 0 (KX x)).
Lemma dp0 : forall v, DPm 6496 v -> DPm 0 v.
Proof. intros v (p & E & _). exists p. split; [ exact E | apply Int.and_zero ]. Qed.
Lemma vc0 : forall a v, vc 6496 a v -> vc 0 a v.
Proof. intros a v (A & B). split; [ exact A | intros E; destruct (B E) as [Q | Q]; [ left; exact Q | right; exact (dp0 v Q) ] ]. Qed.
Lemma f2_0 : forall l vs, Forall2 (vc 6496) l vs -> Forall2 (vc 0) l vs.
Proof. induction 1; constructor; [ apply vc0; assumption | assumption ]. Qed.
Lemma tt0 : forall T le, TT 6496 T le -> TT 0 T le.
Proof. intros T le H x v E. exact (vc0 _ _ (H x v E)). Qed.
Lemma iv0 : forall mk K K' m, mk = 6496 \/ mk = 0 -> K' m -> Iv mk K m -> Iv 0 K' m.
Proof. intros mk K K' m Hm A (V & P & (v & L & D) & _ & Au). refine (conj V (conj P (conj (ex_intro _ v (conj L _)) (conj A Au)))). destruct Hm as [-> | ->]; [ exact (dp0 v D) | exact D ]. Qed.
Lemma ivk : forall mk (K K' : mem -> Prop) m, K' m -> Iv mk K m -> Iv mk K' m.
Proof. intros mk K K' m A (V & P & D & _ & Au). exact (conj V (conj P (conj D (conj A Au)))). Qed.
Lemma good_eq : forall m m', Ld m' Mfloat32 112 = Ld m Mfloat32 112 -> Good m' -> Good m.
Proof. intros m m' E (f & L & R). exists f. rewrite <- E. auto. Qed.
(* what a run that may contain the step leaves *)
Definition Res (Q0 Q1 : Prop) (m : mem) : Prop := (IvT m /\ Q0) /\ (Good m -> IvA m /\ Q1).

Variable RT : ident -> list av -> av.
Variable ok : ident * list av -> Prop.   (* the calls allowed *)
Variable ONE : list ident.
Definition ok0 (c : ident * list av) : Prop := ok c /\ memi (fst c) ONE = false.
Definition Hoks (mk : Z) (K : mem -> Prop) : Prop := forall f l, ok0 (f, l) -> forall fd, resolves lp f fd ->
  (exists fn, fd = Internal fn /\ pb (ckf W0 RT fn l (RT f l)) = [] /\ forall c, In c (cl (ckf W0 RT fn l (RT f l))) -> ok0 c) \/ FG mk K RT f l fd.
Hypothesis HokA : Hoks 6496 KA.
Hypothesis HokX : forall x, Hoks 0 (KX x).
Hypothesis Hind : forall t, forallb (fun g => negb (memi g ONE)) (IND t) = true.
Definition FG1 (f : ident) (l : list av) (fd : Clight.fundef) : Prop := forall vs m t m' vr, evf m fd vs t m' vr -> Forall2 (vc 6496) l vs -> IvA m ->
  Res (vc 0 (rcl (rty fd) (RT f l)) vr) (vc 6496 (rcl (rty fd) (RT f l)) vr) m'.
Hypothesis Hok1 : forall f l, ok (f, l) -> memi f ONE = true -> forall fd, resolves lp f fd ->
  (exists fn, fd = Internal fn /\ pb (ckf W0 RT fn l (RT f l)) = [] /\ (cnt ONE (fn_body fn) <= 1)%nat /\ forall c, In c (cl (ckf W0 RT fn l (RT f l))) -> ok c) \/ FG1 f l fd.

Definition runA := run_ok lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms 6496 (or_introl eq_refl) W0 (or_introl eq_refl) KA ka0 HQ RT ok0 HokA.
Definition runX x := run_ok lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms 0 (or_intror eq_refl) W0 (or_introl eq_refl) (KX x) (kx0 x) HQ RT ok0 (HokX x).

(* a statement without the step calls nothing of ONE *)
Lemma cnt0_cl : forall L T r s, cnt ONE s = O -> CR ok (ck W0 RT r L T s) -> CR ok0 (ck W0 RT r L T s).
Proof using Hind.
  intros L T r. fix F 1. 
  assert (FL : forall l, cntl ONE l = O -> CR ok (ckl W0 RT r L T l) -> CR ok0 (ckl W0 RT r L T l)).
  { fix FL 1. intros [ | c s l ] N H; [ split; [ reflexivity | intros ? [ ] ] | ]. change (cnt ONE s + cntl ONE l = 0)%nat in N. apply Nat.eq_add_0 in N as (N1 & N2). cbn [ckl] in *. apply cr_app in H as (A & B). exact (app_cr _ _ _ (F s N1 A) (FL l N2 B)). }
  intros s N H. destruct s; cbn [cnt] in N; cbn [ck] in *;
    try (destruct H as (H & _); split; [ exact H | intros ? [ ] ]; fail).
  - destruct H as (H & Q). destruct e; try (split; [ exact H | ]; intros c I0; split; [ exact (Q c I0) | ]; cbn [cl] in I0; apply in_map_iff in I0 as (g & <- & I0); cbn [fst];
      match goal with I0 : In g (IND ?t) |- _ => pose proof (Hind t) as Y; rewrite forallb_forall in Y; apply negb_true_iff; exact (Y g I0) end).
    split; [ exact H | ]. intros c I0. split; [ exact (Q c I0) | ]. destruct I0 as [<- | [ ]]. cbn [fst]. destruct (memi i ONE); [ discriminate N | reflexivity ].
  - destruct (psd L T s1 s2); [ split; [ reflexivity | intros ? [ ] ] | ]. apply cr_app in H as (A & B). apply app_cr; apply F; first [ lia | assumption ].
  - apply cr_app in H as (A & B). apply app_cr; apply F; first [ lia | assumption ].
  - apply cr_app in H as (A & B). apply app_cr; apply F; first [ assumption | destruct (cnt ONE s1), (cnt ONE s2); cbn in N; first [ reflexivity | discriminate N ] ].
  - destruct o; destruct H as (H & _); (split; [ exact H | intros ? [ ] ]).
  - exact (FL l N H).
  - exact (F s N H).
Qed.
Definition freeM mk Hmk K (HK : Kst W0 K) := iv_free_list lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms mk Hmk W0 (or_introl eq_refl) K HK HQ.
Lemma res_A : forall (Q0 Q1 : Prop) m, IvA m -> Q1 -> (Q1 -> Q0) -> Res Q0 Q1 m.
Proof. intros Q0 Q1 m I0 H F. split; [ split; [ exact (iv0 6496 _ _ _ (or_introl eq_refl) I I0) | exact (F H) ] | intros _; auto ]. Qed.
Lemma ro0 : forall r out, RO 6496 r out -> RO 0 r out.
Proof. intros r out H v ty E. exact (vc0 _ _ (H v ty E)). Qed.
Lemma zero : forall e le m s t le' m' out L T r, exs e le m s t le' m' out -> cnt ONE s = O -> EE L e -> TT 6496 T le -> IvA m -> CR ok (ck W0 RT r L T s) ->
  IvA m' /\ TT 6496 T le' /\ RO 6496 r out.
Proof using All. intros e le m s t le' m' out L T r X N HE HT I0 C. exact (proj1 runA _ _ _ _ _ _ _ _ X L T r HE HT I0 (cnt0_cl L T r s N C)). Qed.
Lemma tail : forall e le m s t le' m' out L T r, exs e le m s t le' m' out -> cnt ONE s = O -> EE L e -> TT 0 T le -> IvT m -> CR ok (ck W0 RT r L T s) ->
  IvT m' /\ TT 0 T le' /\ RO 0 r out /\ Ld m' Mfloat32 112 = Ld m Mfloat32 112.
Proof using All.
  intros e le m s t le' m' out L T r X N HE HT I0 C.
  destruct (proj1 (runX (Ld m Mfloat32 112)) _ _ _ _ _ _ _ _ X L T r HE HT (ivk 0 _ _ _ eq_refl I0) (cnt0_cl L T r s N C)) as (I1 & T1 & R1).
  split; [ exact (ivk 0 _ _ _ I I1) | split; [ exact T1 | split; [ exact R1 | ] ] ]. destruct I1 as (_ & _ & _ & K1 & _). exact K1.
Qed.
Lemma rv : forall mk f l fn out vr m, RO mk (RT f l) out -> outcome_result_value out (fn_return fn) vr m -> vc mk (rcl (rty (Internal fn)) (RT f l)) vr.
Proof.
  intros mk f l fn out vr m RR Or. unfold rty. cbn [type_of_fundef]. unfold type_of_function. unfold outcome_result_value in Or. destruct out as [ | | | [[v0 ty] | ] ]; try contradiction.
  - destruct (fn_return fn); try contradiction. rewrite Or. apply undef_vc'.
  - destruct Or as (_ & Or). pose proof (asty_ok lp bm gb ab tb rb yx SafeB mk _ _ _ _ _ _ Or (RR v0 ty eq_refl)) as V. unfold rcl, asty in *. destruct (small (fn_return fn)); [ exact V | ]. unfold weak. destruct (RT f l); exact V.
  - destruct (fn_return fn); try contradiction. rewrite Or. apply undef_vc'.
Qed.
Definition PS1 (e : env) (le : temp_env) (m : mem) (s : statement) (t : trace) (le' : temp_env) (m' : mem) (out : outcome) : Prop :=
  forall L T r, EE L e -> TT 6496 T le -> IvA m -> CR ok (ck W0 RT r L T s) -> (cnt ONE s <= 1)%nat -> Res (TT 0 T le' /\ RO 0 r out) (TT 6496 T le' /\ RO 6496 r out) m'.
Definition PF1 (m : mem) (fd : Clight.fundef) (vs : list val) (t : trace) (m' : mem) (vr : val) : Prop :=
  forall f l, ok (f, l) -> memi f ONE = true -> resolves lp f fd -> Forall2 (vc 6496) l vs -> IvA m -> Res (vc 0 (rcl (rty fd) (RT f l)) vr) (vc 6496 (rcl (rty fd) (RT f l)) vr) m'.
Lemma z_ps : forall e le m s t le' m' out, exs e le m s t le' m' out -> cnt ONE s = O -> PS1 e le m s t le' m' out.
Proof using All. intros e le m s t le' m' out X N L T r HE HT I0 C _. destruct (zero _ _ _ _ _ _ _ _ L T r X N HE HT I0 C) as (A & B & D). exact (res_A _ _ _ A (conj B D) (fun Q => conj (tt0 _ _ (proj1 Q)) (ro0 _ _ (proj2 Q)))). Qed.
Lemma res_ro : forall (r : av) (P0 P1 : Prop) o o' m, (RO 0 r o -> RO 0 r o') -> (RO 6496 r o -> RO 6496 r o') -> Res (P0 /\ RO 0 r o) (P1 /\ RO 6496 r o) m -> Res (P0 /\ RO 0 r o') (P1 /\ RO 6496 r o') m.
Proof. intros r P0 P1 o o' m A B ((I0 & X & Y) & G). split; [ auto | intros Gm; destruct (G Gm) as (I1 & X1 & Y1); auto ]. Qed.
Lemma cntl_seq : forall l, cnt ONE (seq_of_labeled_statement l) = cntl ONE l.
Proof. induction l as [ | c s l IH ]; [ reflexivity | ]. cbn [seq_of_labeled_statement cnt]. rewrite IH. reflexivity. Qed.
Lemma cntl_sel : forall n l, (cntl ONE (select_switch n l) <= cntl ONE l)%nat.
Proof.
  intros n l. unfold select_switch.
  assert (D : (cntl ONE (select_switch_default l) <= cntl ONE l)%nat) by (induction l as [ | [c | ] s l IH ]; cbn [select_switch_default]; [ lia | change (cntl ONE (LScons (Some c) s l)) with (cnt ONE s + cntl ONE l)%nat; lia | lia ]).
  assert (C : forall l', select_switch_case n l = Some l' -> (cntl ONE l' <= cntl ONE l)%nat).
  { clear D. induction l as [ | [c | ] s l IH ]; intros l' E; cbn [select_switch_case] in E; [ discriminate E | | specialize (IH l' E); change (cntl ONE (LScons None s l)) with (cnt ONE s + cntl ONE l)%nat; lia ].
    destruct (zeq c n); [ injection E as <-; lia | specialize (IH l' E); change (cntl ONE (LScons (Some c) s l)) with (cnt ONE s + cntl ONE l)%nat; lia ]. }
  destruct (select_switch_case n l) as [ l' | ]; [ exact (C l' eq_refl) | exact D ].
Qed.
Ltac z0 := repeat match goal with |- forall _, _ => intro end; apply z_ps; [ econstructor; eassumption | reflexivity ].
Ltac lpz := let L := fresh "L" in let T := fresh "T" in let r := fresh "r" in intros L T r HE HT I0 C N; refine (z_ps _ _ _ _ _ _ _ _ _ _ L T r HE HT I0 C N);
  [ first [ eapply exec_Sloop_stop1; eassumption | eapply exec_Sloop_stop2; eassumption | eapply exec_Sloop_loop; eassumption ] | cbn [cnt] in *; destruct (cnt ONE _ + cnt ONE _)%nat; [ reflexivity | lia ] ].
Theorem run1 : (forall e le m s t le' m' out, exs e le m s t le' m' out -> PS1 e le m s t le' m' out) /\ (forall m fd vs t m' vr, evf m fd vs t m' vr -> PF1 m fd vs t m' vr).
Proof using All.
  apply (exec_stmt_funcall_ind function_entry2 ge PS1 PF1).
  - z0. - z0. - z0.
  - (* call *)
    intros e le m o a al tyargs tyres cc vf vargs fd t m' vr Cf E1 E2 Ff Ty Ev IH. destruct (cnt ONE (Scall o a al)) eqn:N0; [ apply z_ps; [ econstructor; eassumption | exact N0 ] | ].
    intros L T r HE HT I0 (C & Q) _. destruct a as [ | | | | g tg | | | | | | | | | ]; cbn [cnt] in N0; try discriminate N0. destruct (memi g ONE) eqn:MO; [ clear N0 | discriminate N0 ].
    cbn [ck pb cl] in C, Q. apply chk_nil in C. apply andb_prop in C as (C & Cx). apply andb_prop in C as (C1 & C2). apply negb_true_iff in C1. cbn [typeof] in *. destruct tg as [ | | | | | | ts tr cc' | | ]; try discriminate C2. cbn in Cf. injection Cf as -> -> ->.
    assert (R : resolves lp g fd).
    { pose proof (HE g) as X. change (D.memi g L = false) in C1. rewrite C1 in X. inv E1. match goal with X1 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X1; [ congruence | ] end.
      match goal with X1 : deref_loc _ _ _ _ _ _ |- _ => inv X1; try (match goal with X2 : access_mode _ = _ |- _ => discriminate X2 end) end. eexists; split; eassumption. }
    pose proof (args_ok lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms 6496 (or_introl eq_refl) W0 (or_introl eq_refl) KA ka0 HQ RT ok0 HokA e L T le m HE HT I0 al tyargs vargs E2) as AV.
    pose proof (IH g (args L T (Evar g (Tfunction tyargs tyres cc)) al) (Q _ (or_introl eq_refl)) MO R AV I0) as Z.
    assert (B : forall mk, TT mk T le -> vc mk (rcl (rty fd) (RT g (args L T (Evar g (Tfunction tyargs tyres cc)) al))) vr -> TT mk T (set_opttemp o vr le) /\ RO mk r Out_normal).
    { intros mk H1 V. split; [ | discriminate ]. destruct o as [ x | ]; [ | exact H1 ]. cbn [set_opttemp]. apply tt_set; [ exact H1 | ].
      refine (le_ok lp bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Hrb Hsyms mk HQ _ _ _ Cx _). unfold rty in V. rewrite Ty in V. exact V. }
    destruct Z as ((I1 & V) & G). split; [ split; [ exact I1 | exact (B 0 (tt0 _ _ HT) V) ] | intros Gm; destruct (G Gm) as (I2 & V2); split; [ exact I2 | exact (B 6496 HT V2) ] ].
  - intros. intros L T r HE HT I0 (C & _). discriminate C.
  - (* sequence *)
    intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out X1 IH1 X2 IH2. destruct (cnt ONE (Ssequence s1 s2)) eqn:N0; [ apply z_ps; [ eapply exec_Sseq_1; eassumption | exact N0 ] | ].
    intros L T r HE HT I0 C N. cbn [cnt] in N, N0. cbn [ck] in C. destruct (psd L T s1 s2) eqn:PD.
    { destruct (psd_run lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms 6496 (or_introl eq_refl) W0 (or_introl eq_refl) KA ka0 HQ e L T le m s1 s2 t1 le1 m1 _ t2 le2 m2 out PD HE HT I0 X1) as (_ & Z1).
      destruct (Z1 X2) as (Z2 & Z3 & ->). apply res_A; [ exact Z2 | split; [ exact Z3 | discriminate ] | intros (A & B); split; [ exact (tt0 _ _ A) | discriminate ] ]. }
    apply cr_app in C as (C1 & C2). destruct (cnt ONE s1) as [ | k ] eqn:N1.
    + destruct (zero _ _ _ _ _ _ _ _ L T r X1 N1 HE HT I0 C1) as (I1 & T1 & _). exact (IH2 L T r HE T1 I1 C2 N).
    + assert (N2 : cnt ONE s2 = O) by lia. destruct (IH1 L T r HE HT I0 C1 ltac:(lia)) as ((I1 & T1 & _) & G).
      destruct (tail _ _ _ _ _ _ _ _ L T r X2 N2 HE T1 I1 C2) as (I2 & T2 & R2 & E). split; [ auto | ]. intros Gm. destruct (G (good_eq _ _ E Gm)) as (J1 & U1 & _).
      destruct (zero _ _ _ _ _ _ _ _ L T r X2 N2 HE U1 J1 C2) as (J2 & U2 & V2). auto.
  - intros e le m s1 s2 t1 le1 m1 out X1 IH1 N1. intros L T r HE HT I0 C N. cbn [cnt] in N. cbn [ck] in C. destruct (psd L T s1 s2) eqn:PD.
    { destruct (psd_run lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms 6496 (or_introl eq_refl) W0 (or_introl eq_refl) KA ka0 HQ e L T le m s1 s2 t1 le1 m1 _ t1 le1 m1 out PD HE HT I0 X1) as (Z1 & _). destruct (N1 Z1). }
    apply cr_app in C as (C1 & C2). exact (IH1 L T r HE HT I0 C1 ltac:(lia)).
  - intros e le m a s1 s2 v1 b t le' m' out _ _ _ IH L T r HE HT I0 C N. cbn [cnt] in N. cbn [ck] in C. apply cr_app in C as (C1 & C2). destruct b; [ exact (IH L T r HE HT I0 C1 ltac:(lia)) | exact (IH L T r HE HT I0 C2 ltac:(lia)) ].
  - z0. - z0. - z0. - z0.
  - intros e le m s1 s2 t le' m' out' out X1 _ O. lpz.
  - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out X1 _ O1 X2 _ O. lpz.
  - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out X1 _ O1 X2 _ X3 _. lpz.
  - intros e le m a t v n sl le1 m1 out _ _ _ IH L T r HE HT I0 C N. cbn [ck] in C. change (cntl ONE sl <= 1)%nat in N. pose proof (cntl_sel n sl) as N2.
    refine (res_ro _ _ _ out _ _ _ _ (IH L T r HE HT I0 (ck_seq _ _ _ _ _ _ _ (ck_sel _ _ _ _ _ _ n _ C)) ltac:(rewrite cntl_seq; lia)));
      intros R v0 ty E; destruct out; cbn in E; try discriminate E; exact (R v0 ty E).
  - (* a function *)
    intros m fn vargs t e le1 le2 m1 m2 out vres m3 En Ex IH Or Fr f l O MO R F I0. pose proof (eval_funcall_internal _ _ _ _ _ _ _ _ _ _ _ _ _ _ En Ex Or Fr) as Ev.
    destruct (Hok1 f l O MO _ R) as [(fn' & E & P & N & Q) | G]; [ | exact (G vargs m t m3 vres Ev F I0) ].
    injection E as <-. unfold ckf in P, Q. cbn [pb cl] in P, Q. apply app_eq_nil in P as (P1 & P2). apply chk_nil in P1.
    set (T := infer RT fn l) in *. clearbody T. inv En.
    match goal with A : alloc_variables _ _ _ _ _ _ |- _ => destruct (iv_vars lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms 6496 (or_introl eq_refl) W0 (or_introl eq_refl) KA ka0 HQ _ _ _ _ _ A I0 (fun x b t H => ltac:(rewrite PTree.gempty in H; discriminate H))) as (I1 & O1 & X1) end.
    assert (HE : EE (map fst (fn_vars fn)) e).
    { intros x. specialize (X1 x). destruct (D.memi x (map fst (fn_vars fn))) eqn:M.
      - destruct (proj1 X1 (or_introl eq_refl)) as ([b t0] & E). exists b, t0. split; [ exact E | exact (O1 x b t0 E) ].
      - destruct (e ! x) as [p | ] eqn:E; [ | reflexivity ]. destruct (proj2 X1 (ex_intro _ p eq_refl)) as [Z1 | (p' & Z1)]; [ discriminate Z1 | rewrite PTree.gempty in Z1; discriminate Z1 ]. }
    match goal with B : bind_parameter_temps _ _ _ = Some _ |- _ =>
      pose proof (bind_ok lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms 6496 (or_introl eq_refl) W0 (or_introl eq_refl) KA ka0 HQ RT ok0 HokA T _ _ _ _ _ P1 F B (undef_ok lp bm gb ab tb rb yx SafeB 6496 T _)) as T1 end.
    destruct (IH _ T (RT f l) HE T1 I1 (conj P2 Q) N) as ((I2 & _ & RR) & G).
    assert (FB : forall b lo hi, In (b, lo, hi) (blocks_of_env ge e) -> b <> bm /\ b <> rb).
    { intros b lo hi X. unfold blocks_of_env in X. apply in_map_iff in X as ([x [b0 t0]] & E & X). unfold block_of_binding in E. injection E as -> _ _.
      apply PTree.elements_complete in X. destruct (proj1 (proj1 (O1 x b t0 X))) as (Y1 & _ & _ & _ & Y2). exact (conj Y1 Y2). }
    split; [ split; [ exact (freeM 0 (or_intror eq_refl) _ kt0 _ _ _ Fr FB I2) | exact (rv 0 f l fn _ _ _ RR Or) ] | ].
    intros Gm. destruct (freeM 0 (or_intror eq_refl) _ (kx0 (Ld m2 Mfloat32 112)) _ _ _ Fr FB (ivk 0 _ _ _ eq_refl I2)) as (_ & _ & _ & K3 & _).
    destruct (G (good_eq _ _ K3 Gm)) as (I4 & _ & R4). split; [ exact (freeM 6496 (or_introl eq_refl) _ ka0 _ _ _ Fr FB I4) | exact (rv 6496 f l fn _ _ _ R4 Or) ].
  - intros m ef targs tres cc vargs t vres m' Ec f l O MO R F I0. destruct (Hok1 f l O MO _ R) as [(fn' & E & _) | G]; [ discriminate E | ]. exact (G vargs m t m' vres ltac:(econstructor; exact Ec) F I0).
Qed.
End S.

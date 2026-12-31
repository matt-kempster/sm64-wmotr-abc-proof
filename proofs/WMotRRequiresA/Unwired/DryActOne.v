(* DryActOne.v -- a checked run with at most one step (perform_air_step / perform_ground_step) that ends with a good floorHeight keeps Iv. *)
(* A step may store any floorHeight, and the sound word can be the water sound only if it is low.  After the step nothing stores floorHeight, *)
(* so a good one at the end was good right after the step: nothing is needed about find_floor or the surfaces. *)
(* Modes of Iv: A (all bits of WAT clear, KA), T (no bits, no K), X x (no bits, floorHeight's cell reads x). *)
From Coq Require Import ZArith Lia List Bool String Reals.
From Flocq Require Import Binary.
From compcert Require Import Coqlib Maps Integers Floats Values AST Events Ctypes Cop Clight ClightBigstep Memory Globalenvs Linking.
From SM64.Generated Require level_update mario interaction.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.DryActCk Unwired.DryActSound.
From SM64.Proofs.WMotRRequiresA Require Unwired.PfDry.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Definition snd_ok (v : val) : Prop := exists i, v = Vint i /\ Int.shl i (Int.repr 16) <> PfDry.WSND.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation ge := (lp_ge lp).
Variables bm gb ab tb rb : block.
Variable SafeB : block -> Prop.
Hypothesis Sbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
Hypothesis Sgb : Genv.find_symbol ge mario._gMarioState = Some gb.
Hypothesis Sab : Genv.find_symbol ge mario._gMarioAnimsBuf = Some ab.
Hypothesis Stb : Genv.find_symbol ge interaction._gGlobalTimer = Some tb.
Hypothesis Srb : Genv.find_symbol ge mario._sTerrainSounds = Some rb.
Hypothesis Hrb : forall b, SafeB b -> b <> rb.
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis HQ : forall b, SafeB b -> ~ QB lp b.
Notation evf := (eval_funcall function_entry2 ge).
Notation exs := (exec_stmt function_entry2 ge).
Notation Ld m ch z := (Mem.load ch m bm z).

Definition TBL (m : mem) : Prop := forall z v, Mem.load Mint8signed m rb z = Some v -> snd_ok v.
Definition KB (m : mem) : Prop := Ld m Mint16signed 118 = Some (Vint (Int.repr (-11000))) /\ TBL m.
Definition KA (m : mem) : Prop := (exists i, Ld m Mint32 20 = Some (Vint i) /\ i <> PfDry.WSND) /\ KB m.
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

Notation Iv := (DryActSound.Iv lp bm gb ab tb rb SafeB).
Notation vc := (DryActSound.vc lp bm gb ab tb rb SafeB).
Notation TT := (DryActSound.TT lp bm gb ab tb rb SafeB).
Notation EE := (DryActSound.EE lp bm gb ab tb rb SafeB).
Notation RO := (DryActSound.RO lp bm gb ab tb rb SafeB).
Notation FG := (DryActSound.FG lp bm gb ab tb rb SafeB).
Notation IvA := (Iv 4448 KA).
Notation IvT := (Iv 0 (fun _ => True)).
Notation IvX x := (Iv 0 (KX x)).
Lemma dp0 : forall v, DPm 4448 v -> DPm 0 v.
Proof. intros v (p & E & _). exists p. split; [ exact E | apply Int.and_zero ]. Qed.
Lemma vc0 : forall a v, vc 4448 a v -> vc 0 a v.
Proof. intros a v (A & B). split; [ exact A | intros E; destruct (B E) as [Q | Q]; [ left; exact Q | right; exact (dp0 v Q) ] ]. Qed.
Lemma f2_0 : forall l vs, Forall2 (vc 4448) l vs -> Forall2 (vc 0) l vs.
Proof. induction 1; constructor; [ apply vc0; assumption | assumption ]. Qed.
Lemma tt0 : forall T le, TT 4448 T le -> TT 0 T le.
Proof. intros T le H x v E. exact (vc0 _ _ (H x v E)). Qed.
Lemma iv0 : forall mk K K' m, mk = 4448 \/ mk = 0 -> K' m -> Iv mk K m -> Iv 0 K' m.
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
Hypothesis HokA : Hoks 4448 KA.
Hypothesis HokX : forall x, Hoks 0 (KX x).
Hypothesis Hind : forall t, forallb (fun g => negb (memi g ONE)) (IND t) = true.
Definition FG1 (f : ident) (l : list av) (fd : Clight.fundef) : Prop := forall vs m t m' vr, evf m fd vs t m' vr -> Forall2 (vc 4448) l vs -> IvA m ->
  Res (vc 0 (rcl (rty fd) (RT f l)) vr) (vc 4448 (rcl (rty fd) (RT f l)) vr) m'.
Hypothesis Hok1 : forall f l, ok (f, l) -> memi f ONE = true -> forall fd, resolves lp f fd ->
  (exists fn, fd = Internal fn /\ pb (ckf W0 RT fn l (RT f l)) = [] /\ (cnt ONE (fn_body fn) <= 1)%nat /\ forall c, In c (cl (ckf W0 RT fn l (RT f l))) -> ok c) \/ FG1 f l fd.

Definition runA := run_ok lp H12 bm gb ab tb rb SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms 4448 (or_introl eq_refl) W0 (or_introl eq_refl) KA ka0 HQ RT ok0 HokA.
Definition runX x := run_ok lp H12 bm gb ab tb rb SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms 0 (or_intror eq_refl) W0 (or_introl eq_refl) (KX x) (kx0 x) HQ RT ok0 (HokX x).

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
Goal True.
exact I.
Qed.
End S.

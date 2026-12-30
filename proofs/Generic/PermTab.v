(* PermTab.v -- a Clight call keeps every permission of an old block, for a call graph closed by a table of names.  *)
(* PermWalk.pk_body does one body at a time and has no switch; here one check of the whole table does all bodies         *)
(* (s_chk on each, by vm_compute) and the proof is one induction over the run, so recursion is no problem either.        *)
(* No builtin and no call through a pointer: a caller of a pointer needs a fact about the memory (CouPerm.v).            *)
From Coq Require Import ZArith List Bool.
From compcert Require Import Coqlib Maps AST Integers Values Memory Events
  Globalenvs Ctypes Cop Clight ClightBigstep.
From SM64.Proofs Require Import Generic.PermWalk.
Import ListNotations.
Local Open Scope Z_scope.

Definition KP (m m' : mem) : Prop :=
  Ple (Mem.nextblock m) (Mem.nextblock m')
  /\ forall b o k p, Plt b (Mem.nextblock m) -> (Mem.perm m b o k p <-> Mem.perm m' b o k p).

Lemma KP_refl : forall m, KP m m.
Proof. intros m. split; [ apply Ple_refl | tauto ]. Qed.
Lemma KP_trans : forall m1 m2 m3, KP m1 m2 -> KP m2 m3 -> KP m1 m3.
Proof.
  intros m1 m2 m3 (N1 & P1) (N2 & P2). split; [ exact (Ple_trans _ _ _ N1 N2) | ].
  intros b o k p V. rewrite (P1 b o k p V). exact (P2 b o k p (Plt_Ple_trans _ _ _ V N1)).
Qed.
Lemma KP_PK : forall m m', PK m m' -> KP m m'.
Proof. intros m m' (N & P & _). split; [ exact N | ]. exact P. Qed.
Lemma KP_store : forall ch m b z v m', Mem.store ch m b z v = Some m' -> KP m m'.
Proof. intros ch m b z v m' S. exact (KP_PK _ _ (PK_store _ _ _ _ _ _ S)). Qed.
Lemma KP_alloc : forall m lo hi m' b, Mem.alloc m lo hi = (m', b) -> KP m m'.
Proof.
  intros m lo hi m' b A. split; [ rewrite (Mem.nextblock_alloc _ _ _ _ _ A); apply Ple_succ | ].
  intros b' o k p V. split; [ exact (Mem.perm_alloc_1 _ _ _ _ _ A _ _ _ _) | ]. intros H. apply (Mem.perm_alloc_4 _ _ _ _ _ A _ _ _ _ H).
  intros ->. exact (Mem.fresh_block_alloc _ _ _ _ _ A V).
Qed.
Lemma KP_free : forall m0 l m m', KP m0 m -> Mem.free_list m l = Some m' -> (forall b lo hi, In (b, lo, hi) l -> ~ Plt b (Mem.nextblock m0)) -> KP m0 m'.
Proof.
  intros m0 l m m' (N & P) F H. split; [ rewrite (fl_next _ _ _ F); exact N | ].
  intros b o k p V. rewrite (P b o k p V). split; [ | exact (fl_back _ _ _ _ _ _ _ F) ].
  apply (fl_keep _ _ _ _ _ _ _ F). intros lo hi I. destruct (H b lo hi I V).
Qed.

Fixpoint s_chk (ids lv : list ident) (s : statement) : bool :=
  match s with
  | Sskip | Sassign _ _ | Sset _ _ | Sbreak | Scontinue | Sreturn _ | Sgoto _ => true
  | Scall _ (Evar fid (Tfunction _ _ _)) _ => negb (inl_id fid lv) && inl_id fid ids
  | Scall _ _ _ | Sbuiltin _ _ _ _ => false
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => s_chk ids lv a && s_chk ids lv b
  | Sswitch _ sl => l_chk ids lv sl
  | Slabel _ a => s_chk ids lv a
  end
with l_chk (ids lv : list ident) (sl : labeled_statements) : bool :=
  match sl with LSnil => true | LScons _ s r => s_chk ids lv s && l_chk ids lv r end.

Lemma l_seq : forall ids lv sl, l_chk ids lv sl = true -> s_chk ids lv (seq_of_labeled_statement sl) = true.
Proof. intros ids lv. induction sl as [ | c s r IH ]; cbn; intros H; [ reflexivity | ]. apply andb_prop in H as (A & B). rewrite A, (IH B). reflexivity. Qed.
Lemma l_sel : forall ids lv n sl, l_chk ids lv sl = true -> l_chk ids lv (select_switch n sl) = true.
Proof.
  intros ids lv n sl H. unfold select_switch.
  assert (D : l_chk ids lv (select_switch_default sl) = true).
  { revert H. induction sl as [ | c s r IH ]; cbn; intros H; [ reflexivity | ]. destruct c; [ | exact H ]. apply andb_prop in H as (_ & B). exact (IH B). }
  assert (C : forall sl', select_switch_case n sl = Some sl' -> l_chk ids lv sl' = true).
  { clear D. revert H. induction sl as [ | c s r IH ]; cbn; intros H sl' E; [ discriminate E | ]. pose proof H as H0. apply andb_prop in H as (_ & B).
    destruct c as [ c | ]; [ destruct (zeq c n); [ injection E as <-; exact H0 | ] | ]; exact (IH B _ E). }
  destruct (select_switch_case n sl); [ exact (C _ eq_refl) | exact D ].
Qed.

Section RUN.
Variable ge : genv.
Variable ids : list ident.
Variable OK : fundef -> Prop.
Hypothesis Hin : forall f, OK (Internal f) -> s_chk ids (var_names (fn_vars f)) (fn_body f) = true.
Hypothesis Hex : forall ef ta tr cc, OK (External ef ta tr cc) -> forall vs m t v m', external_call ef ge vs m t v m' -> KP m m'.
Hypothesis Hsy : forall id b fd, inl_id id ids = true -> Genv.find_symbol ge id = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> OK fd.

Theorem run_kp :
  (forall e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out ->
     forall lv, (forall x, inl_id x lv = false -> e ! x = None) -> s_chk ids lv s = true -> KP m m') /\
  (forall m fd vs t m' v, eval_funcall function_entry2 ge m fd vs t m' v -> OK fd -> KP m m').
Proof.
  apply exec_stmt_funcall_ind; intros;
    repeat match goal with H : s_chk _ _ _ = true |- _ => progress cbn [s_chk] in H end;
    repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as (? & ?) end;
    try apply KP_refl; try discriminate; eauto using KP_trans.
  - match goal with H : assign_loc _ _ _ _ _ _ _ _ |- _ => exact (KP_PK _ _ (PK_assign _ _ _ _ _ _ _ _ H)) end.
  - (* call *)
    match goal with K : _ = true |- _ => rename K into Hc end.
    destruct a as [ | | | | fid fty | | | | | | | | | ]; try discriminate Hc.
    destruct fty as [ | | | | | | targs trs tcc | | ]; try discriminate Hc.
    apply andb_prop in Hc as (Hnl & Hi). apply negb_true_iff in Hnl.
    match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hev end.
    match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl end.
    + match goal with He : e ! fid = Some _, L : forall x, inl_id x _ = false -> _ |- _ => rewrite (L fid Hnl) in He; discriminate He end.
    + match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
        try (match goal with Ha : access_mode _ = _ |- _ => cbn in Ha; discriminate Ha end).
      match goal with IH : OK _ -> KP _ _ |- _ => apply IH end. eapply Hsy; eassumption.
  - (* if *) match goal with IH : forall lv, _ -> _ -> KP _ _ |- _ => apply (IH lv); [ assumption | ] end. destruct b; assumption.
  - (* loop *) match goal with IH1 : forall lv, _ -> _ -> KP m m1, IH2 : forall lv, _ -> _ -> KP m1 m2, IH3 : forall lv, _ -> _ -> KP m2 _ |- _ =>
      apply (KP_trans _ _ _ (IH1 lv ltac:(assumption) ltac:(assumption))); apply (KP_trans _ _ _ (IH2 lv ltac:(assumption) ltac:(assumption)));
      apply (IH3 lv ltac:(assumption)) end. cbn [s_chk]. apply andb_true_intro. split; assumption.
  - (* switch *) match goal with IH : forall lv, _ -> _ -> KP _ _ |- _ => apply (IH lv); [ assumption | ] end. apply l_seq, l_sel. assumption.
  - (* internal *)
    match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Hav : alloc_variables _ _ _ _ _ _ |- _ => rename Hav into Av end.
    match goal with Hf : Mem.free_list _ _ = Some _ |- _ => rename Hf into Hfr end.
    destruct (av_old ge _ _ _ _ _ Av) as (N1 & P1).
    assert (K1 : KP m m1) by (split; [ exact N1 | exact P1 ]).
    apply (KP_free _ _ _ _ (KP_trans _ _ _ K1 ltac:(eapply H1; [ | apply Hin; assumption ]; intros x Hx; rewrite (av_unbound ge _ _ _ _ _ Av x (inl_id_notin _ _ Hx)); apply PTree.gempty)) Hfr).
    intros b lo hi I V. destruct (boe_inv ge _ _ _ _ I) as (id & ty & He).
    destruct (av_fresh ge _ _ _ _ _ Av id b ty He) as [E0 | Nv]; [ rewrite PTree.gempty in E0; discriminate E0 | exact (Nv V) ].
Qed.
End RUN.

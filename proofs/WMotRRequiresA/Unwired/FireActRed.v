(* Copy of DryActRed.v with the bit of PARTICLE_FIRE added to the mask (4448 -> 6496); delete it when DryActRed.v's own mask has the bit. *)
(* FireActRed.v -- a dispatcher's body with its switch cut to one action's arm (red), and that the cut body runs the same when the switch meets that action. *)
(* cDS: the calls the cut bodies make, for the actions of R_noA. *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Maps Integers Values AST Events Ctypes Ctypesdefs Cop Clight ClightBigstep Memory Globalenvs.
From SM64.Generated Require mario.
From SM64.Proofs Require Import HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require NoAActions FrameSplit.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import FireActCk.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
(* never ends normally *)
Fixpoint stops (s : statement) : bool := match s with Sbreak | Scontinue | Sreturn _ => true | Ssequence a b => stops a || stops b | Sifthenelse _ a b => stops a && stops b | _ => false end.
Fixpoint trunc (s : statement) : statement := match s with Ssequence a b => if stops a then trunc a else Ssequence (trunc a) (trunc b) | _ => s end.
Definition arm (n : Z) (ls : labeled_statements) : statement := trunc (seq_of_labeled_statement (select_switch n ls)).
Definition swn (n : Z) (ls : labeled_statements) : statement := Sswitch (Econst_int (Int.repr n) tint) (LScons None (arm n ls) LSnil).
Definition isact (a : expr) : bool := match a with Efield (Ederef (Etempvar p _) (Tstruct s _)) f (Tint I32 Unsigned _) => Pos.eqb p mario._m && Pos.eqb s mario._MarioState && Pos.eqb f mario._action | _ => false end.
(* `switch (m->action)' *)
Definition sws (s : statement) : option (ident * expr * expr * labeled_statements) := match s with
  | Ssequence (Sset x a) (Sswitch (Etempvar y (Tint sz sg at')) ls) => if Pos.eqb x y && isact a then Some (x, a, Etempvar y (Tint sz sg at'), ls) else None | _ => None end.
Fixpoint red (n : Z) (s : statement) : statement := match s with
  | Ssequence a b => match sws a with Some (x, e, _, ls) => Ssequence (Ssequence (Sset x e) (swn n ls)) b | None => Ssequence a (red n b) end | _ => s end.
Definition DISP5 : list ident := [mario._mario_execute_stationary_action; mario._mario_execute_moving_action; mario._mario_execute_airborne_action; mario._mario_execute_cutscene_action; mario._mario_execute_automatic_action; mario._mario_execute_object_action].
Definition ckD (d : ident) (n : Z) : res := match fbody d with Some f => ck W0 RET AN [] (infer RET f [AP 0]) (red n (fn_body f)) | None => R [] [] end.
Definition cDS : list (ident * list av) := flat_map (fun d => flat_map (fun n => cl (ckD d n)) NoAActions.R_noA_list) DISP5.

Section S.
Variable ge : genv.
Notation xs e := (exec_stmt function_entry2 ge e).
Lemma stops_ok : forall e s le m t le' m' out, xs e le m s t le' m' out -> stops s = true -> out <> Out_normal.
Proof.
  intros e. induction s; intros le m t le' m' out X S; cbn [stops] in S; try discriminate S; inv X; try discriminate; try assumption.
  - apply orb_prop in S as [S | S]; [ match goal with W : xs _ _ _ s1 _ _ _ Out_normal |- _ => destruct (IHs1 _ _ _ _ _ _ W S eq_refl) end | eapply IHs2; eassumption ].
  - apply andb_prop in S as (A & B). destruct b; [ eapply IHs1 | eapply IHs2 ]; eassumption.
Qed.
Lemma trunc_ok : forall e s le m t le' m' out, xs e le m s t le' m' out -> xs e le m (trunc s) t le' m' out.
Proof.
  intros e. induction s; intros le m t0 le' m' out X; cbn [trunc]; try exact X. destruct (stops s1) eqn:S.
  - inv X; [ | auto ]. match goal with W : xs _ _ _ s1 _ _ _ Out_normal |- _ => destruct (stops_ok _ _ _ _ _ _ _ _ W S eq_refl) end.
  - inv X; [ eapply exec_Sseq_1; eauto | eapply exec_Sseq_2; eauto ].
Qed.
(* what the prologue must give at the switch: the value the switch meets is in R_noA *)
Fixpoint PR (P : temp_env -> mem -> Prop) (s : statement) : Prop := match s with
  | Ssequence a b => match sws a with
      | Some (_, e, _, _) => forall le m v, P le m -> eval_expr ge empty_env le m e (Vint v) -> In (Int.unsigned v) NoAActions.R_noA_list
      | None => exists Q, (forall le m t le' m', P le m -> xs empty_env le m a t le' m' Out_normal -> Q le' m') /\ PR Q b end
  | _ => False end.
Lemma red_ok : forall s P le m t le' m' out, PR P s -> P le m -> xs empty_env le m s t le' m' out -> exists n, In n NoAActions.R_noA_list /\ xs empty_env le m (red n s) t le' m' out.
Proof.
  assert (N0 : exists n0, In n0 NoAActions.R_noA_list) by (eexists; left; reflexivity).
  induction s; intros P le m t0 le' m' out H HP X; cbn [PR] in H; try contradiction. cbn [red].
  destruct (sws s1) as [[[[x e] y] ls] | ] eqn:SW.
  - clear IHs1 IHs2. destruct s1; try discriminate SW. destruct s1_1; try discriminate SW. destruct s1_2; try discriminate SW. cbn [sws] in SW. destruct e1; try discriminate SW. destruct t; try discriminate SW.
    destruct (Pos.eqb i i0 && isact e0) eqn:Q; [ | discriminate SW ]. apply andb_prop in Q as (Q1 & _). apply Pos.eqb_eq in Q1. subst i0. injection SW as -> -> <- ->.
    assert (K : forall sz sg at' t1 le1 m1 out1, xs empty_env le m (Ssequence (Sset x e) (Sswitch (Etempvar x (Tint sz sg at')) ls)) t1 le1 m1 out1 ->
      exists n, In n NoAActions.R_noA_list /\ xs empty_env le m (Ssequence (Sset x e) (swn n ls)) t1 le1 m1 out1).
    { intros sz sg at' t1 le1 m1 out1 Y. inv Y; [ | match goal with W : xs _ _ _ (Sset _ _) _ _ _ _ |- _ => inv W end; congruence ].
      match goal with W : xs _ _ _ (Sset _ _) _ _ _ _ |- _ => inv W end. match goal with W : xs _ _ _ (Sswitch _ _) _ _ _ _ |- _ => inv W end.
      match goal with W : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv W; [ | match goal with L : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv L end ] end.
      match goal with W : (PTree.set _ _ _) ! _ = Some _ |- _ => rewrite PTree.gss in W; injection W as <- end.
      match goal with W : sem_switch_arg ?w _ = Some n, E : eval_expr _ _ _ _ e ?w |- _ => rename W into Sw; rename E into Ee; destruct w; try discriminate Sw end.
      cbn in Sw. injection Sw as <-. pose proof (H _ _ _ HP Ee) as I0. exists (Int.unsigned i). split; [ exact I0 | ].
      eapply exec_Sseq_1; [ econstructor; exact Ee | ]. unfold swn. eapply exec_Sswitch; [ constructor | reflexivity | ].
      match goal with |- xs _ _ _ (seq_of_labeled_statement (select_switch ?k ?l)) _ _ _ _ => change (select_switch k l) with (LScons None (arm (Int.unsigned i) ls) LSnil) end.
      cbn [seq_of_labeled_statement]. match goal with W : xs _ _ _ (seq_of_labeled_statement _) _ _ _ ?o |- _ => apply trunc_ok in W; destruct o eqn:Eo end;
        try (eapply exec_Sseq_2; [ eassumption | discriminate ]).
      match goal with W : xs _ _ _ (trunc _) ?tr _ _ _ |- _ => rewrite <- (E0_right tr); eapply exec_Sseq_1; [ exact W | constructor ] end. }
    inv X.
    + destruct (K _ _ _ _ _ _ _ ltac:(eassumption)) as (n & I0 & Y). exists n. split; [ exact I0 | eapply exec_Sseq_1; eassumption ].
    + destruct (K _ _ _ _ _ _ _ ltac:(eassumption)) as (n & I0 & Y). exists n. split; [ exact I0 | eapply exec_Sseq_2; eassumption ].
  - destruct H as (Q & A & B). inv X.
    + match goal with W1 : xs _ _ _ s1 _ _ _ _, W2 : xs _ _ _ s2 _ _ _ _ |- _ => destruct (IHs2 _ _ _ _ _ _ _ B (A _ _ _ _ _ HP W1) W2) as (n & I0 & Y) end. exists n. split; [ exact I0 | eapply exec_Sseq_1; eassumption ].
    + destruct N0 as (n0 & I0). exists n0. split; [ exact I0 | eapply exec_Sseq_2; eassumption ].
Qed.
End S.

(* ======================================================================= *)
(* MarioTurn.v -- the real bhv_mario_update, in the order it runs:           *)
(*   1. execute_mario_action (gCurrentObject)      hole Hema                *)
(*   2. gCurrentObject->rawData[27] = its result   hole Hraw, one store      *)
(*   3. copy_mario_state_to_object()               hole Hcopy (CopyHold)    *)
(*   4. for each row of sParticleTypes whose bit is in that result:         *)
(*      spawn_particle (the row's flag, model, script)   hole Hpart         *)
(* mario_upd: P0 before gives P3 after, for any stages P0..P3 the four holes *)
(* are proved at.  Hpart may use that the arguments come from a row (ROW).   *)
(* NOT here: f_cur_obj_update around it (bhvMario's own words, the tail).    *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith List.
From compcert Require Import Coqlib Integers Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs Events.
From SM64.Generated Require object_list_processor.
From SM64.Proofs.WMotRRequiresA Require ObjPhase RenderAnim.
Import ListNotations.
Module OLP := object_list_processor.
Module OP := ObjPhase.
Module RA := RenderAnim.

(* the pieces of the body, cut out of the generated AST *)
Definition s1 (s : statement) : statement := match s with Ssequence a _ => a | _ => Sskip end.
Definition s2 (s : statement) : statement := match s with Ssequence _ b => b | _ => Sskip end.
Definition BODY : statement := fn_body OLP.f_bhv_mario_update.
Definition EMA : statement := s1 (s2 BODY).
Definition RAW : statement := s1 (s2 (s2 BODY)).
Definition COPY : statement := s1 (s2 (s2 (s2 BODY))).
Definition LOOP : statement := s2 (s2 (s2 (s2 (s2 BODY)))).
Definition LB : statement := match LOOP with Sloop a _ => a | _ => Sskip end.
Definition TEST : statement := s1 LB.
Definition ROWS : statement := s1 (s2 LB).
Definition SPAWN : statement := match s2 ROWS with Sifthenelse _ a _ => a | _ => Sskip end.
Definition STEP : statement := s2 (s2 LB).
Definition COND : expr := match s2 ROWS with Sifthenelse c _ _ => c | _ => Econst_int Int.zero tint end.
Definition rhs (s : statement) : expr := match s with Sset _ a => a | _ => Econst_int Int.zero tint end.
Definition E3 : expr := rhs (s1 SPAWN).
Definition E4 : expr := rhs (s1 (s2 SPAWN)).
Definition E5 : expr := rhs (s1 (s2 (s2 SPAWN))).
Definition CALL : statement := s2 (s2 (s2 SPAWN)).
Definition ARGS : list expr := match CALL with Scall _ _ al => al | _ => [] end.
Definition ATYS : list type := match CALL with Scall _ (Evar _ (Tfunction l _ _)) _ => l | _ => [] end.
Definition AF : expr := match CALL with Scall _ f _ => f | _ => Econst_int Int.zero tint end.

Lemma body_shape : BODY = Ssequence (s1 BODY) (Ssequence EMA (Ssequence RAW (Ssequence COPY (Ssequence (s1 (s2 (s2 (s2 (s2 BODY))))) (Sloop LB Sskip))))).
Proof. reflexivity. Qed.
Lemma lb_shape : LB = Ssequence TEST (Ssequence (Ssequence (s1 ROWS) (Sifthenelse COND SPAWN Sskip)) STEP).
Proof. reflexivity. Qed.
Lemma spawn_shape : SPAWN = Ssequence (Sset OLP._t'3 E3) (Ssequence (Sset OLP._t'4 E4) (Ssequence (Sset OLP._t'5 E5) (Scall None AF ARGS))).
Proof. reflexivity. Qed.
Lemma af_shape : AF = Evar OLP._spawn_particle (Tfunction ATYS tvoid cc_default).
Proof. reflexivity. Qed.

Section TURN.
Variable ge : genv.
Notation xs := (exec_stmt function_entry2 ge empty_env).
(* the arguments of a particle spawn: flag, model and script of row i *)
Definition ROW (m : mem) (vs : list val) : Prop := exists le i v3 v4 v5, le ! OLP._i = Some (Vint i)
  /\ eval_expr ge empty_env le m E3 v3 /\ eval_expr ge empty_env (PTree.set OLP._t'3 v3 le) m E4 v4
  /\ eval_expr ge empty_env (PTree.set OLP._t'4 v4 (PTree.set OLP._t'3 v3 le)) m E5 v5
  /\ eval_exprlist ge empty_env (PTree.set OLP._t'5 v5 (PTree.set OLP._t'4 v4 (PTree.set OLP._t'3 v3 le))) m ARGS ATYS vs.
Variables P0 P1 P2 P3 : mem -> Prop.
Hypothesis Hema : OP.call_rel ge P0 P1 OLP._execute_mario_action.
Hypothesis Hraw : forall le m t le' m' out, P1 m -> xs le m RAW t le' m' out -> P2 m'.
Hypothesis Hcopy : OP.call_rel ge P2 P3 OLP._copy_mario_state_to_object.
Hypothesis Hpart : forall bf fd m vs t m' vr, Genv.find_symbol ge OLP._spawn_particle = Some bf -> Genv.find_funct ge (Vptr bf Ptrofs.zero) = Some fd ->
  P3 m -> ROW m vs -> eval_funcall function_entry2 ge m fd vs t m' vr -> P3 m'.

Lemma fn_ptr : forall f l r c le m v, eval_expr ge empty_env le m (Evar f (Tfunction l r c)) v -> exists b, Genv.find_symbol ge f = Some b /\ v = Vptr b Ptrofs.zero.
Proof.
  intros f l r c le m v H. inv H. match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end.
  - match goal with E : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in E; discriminate E end.
  - match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D end; match goal with A : access_mode _ = _ |- _ => cbn in A; try discriminate A end. eauto.
Qed.
Lemma ema_out : forall le m t le' m' out, P0 m -> xs le m EMA t le' m' out -> P1 m' /\ out = Out_normal.
Proof.
  intros le m t le' m' out H X. unfold EMA in X. cbn in X.
  apply RA.seq_inv in X as [(? & ? & ? & ? & X & Y) | (X & N)].
  - apply RA.set_inv in Y as (? & _ & _ & -> & ->). split; [ | reflexivity ].
    apply RA.seq_inv in X as [(? & ? & ? & ? & X & Y) | (X & N)]; [ | apply RA.set_inv in X as (? & _ & _ & _ & EQ); destruct (N EQ) ].
    apply RA.set_inv in X as (? & _ & _ & -> & _). apply RA.call_inv in Y as (? & ? & ? & ? & ? & ? & ? & _ & V & _ & F & _ & Ev & _).
    destruct (fn_ptr _ _ _ _ _ _ _ V) as (b & S & ->). exact (Hema _ _ _ _ _ _ _ S F H Ev).
  - exfalso. apply RA.seq_inv in X as [(? & ? & ? & ? & X & Y) | (X & N')].
    + apply RA.call_inv in Y as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & ->). exact (N eq_refl).
    + apply RA.set_inv in X as (? & _ & _ & _ & ->). exact (N' eq_refl).
Qed.
Lemma raw_out : forall le m t le' m' out, xs le m RAW t le' m' out -> out = Out_normal.
Proof.
  intros le m t le' m' out X. unfold RAW in X. cbn in X. apply RA.seq_inv in X as [(? & ? & ? & ? & _ & Y) | (X & N)].
  - apply RA.assign_inv in Y as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & E). exact E.
  - apply RA.set_inv in X as (? & _ & _ & _ & E). exact E.
Qed.
Lemma copy_out : forall le m t le' m' out, P2 m -> xs le m COPY t le' m' out -> P3 m' /\ out = Out_normal.
Proof.
  intros le m t le' m' out H X. unfold COPY in X. cbn in X. apply RA.call_inv in X as (? & ? & ? & ? & ? & ? & ? & _ & V & _ & F & _ & Ev & _ & ->).
  destruct (fn_ptr _ _ _ _ _ _ _ V) as (b & S & ->). exact (conj (Hcopy _ _ _ _ _ _ _ S F H Ev) eq_refl).
Qed.
Notation IV le := (exists i, le ! OLP._i = Some (Vint i)).
Lemma spawn_out : forall le m t le' m' out, P3 m -> IV le -> xs le m SPAWN t le' m' out -> P3 m' /\ IV le' /\ out = Out_normal.
Proof.
  intros le m t le' m' out H (i & I) X. rewrite spawn_shape in X.
  apply RA.seq_inv in X as [(? & ? & ? & ? & X & Y) | (X & N)]; [ | apply RA.set_inv in X as (? & _ & _ & _ & EQ); destruct (N EQ) ].
  apply RA.set_inv in X as (v3 & A3 & -> & -> & _).
  apply RA.seq_inv in Y as [(? & ? & ? & ? & X & Y) | (X & N)]; [ | apply RA.set_inv in X as (? & _ & _ & _ & EQ); destruct (N EQ) ].
  apply RA.set_inv in X as (v4 & A4 & -> & -> & _).
  apply RA.seq_inv in Y as [(? & ? & ? & ? & X & Y) | (X & N)]; [ | apply RA.set_inv in X as (? & _ & _ & _ & EQ); destruct (N EQ) ].
  apply RA.set_inv in X as (v5 & A5 & -> & -> & _).
  apply RA.call_inv in Y as (ta & tr & cc & vf & vs & fd & vr & Cf & V & Al & F & _ & Ev & -> & ->).
  rewrite af_shape in Cf, V. cbn [typeof classify_fun] in Cf. injection Cf as <- <- <-. destruct (fn_ptr _ _ _ _ _ _ _ V) as (b & S & ->).
  split; [ | split; [ exists i | reflexivity ] ].
  - refine (Hpart b fd _ vs _ _ vr S F H _ Ev). exists le, i, v3, v4, v5. auto.
  - cbn [set_opttemp]. rewrite !PTree.gso by RA.neq. exact I.
Qed.
Lemma lb_out : forall le m t le' m' out, P3 m -> IV le -> xs le m LB t le' m' out -> P3 m' /\ (out = Out_normal /\ IV le' \/ out = Out_break).
Proof.
  intros le m t le' m' out H (i & I) X. rewrite lb_shape in X.
  assert (T : forall le m t le' m' out, le ! OLP._i = Some (Vint i) -> xs le m TEST t le' m' out -> m' = m /\ le' ! OLP._i = Some (Vint i) /\ (out = Out_normal \/ out = Out_break)).
  { clear. intros le m t le' m' out I X. unfold TEST in X. cbn in X. apply RA.seq_inv in X as [(? & ? & ? & ? & X & Y) | (X & N)]; [ | apply RA.set_inv in X as (? & _ & _ & _ & EQ); destruct (N EQ) ].
    apply RA.set_inv in X as (? & _ & -> & -> & _). apply RA.if_inv in Y as (? & b & _ & _ & Y). destruct b; inv Y; rewrite PTree.gso by RA.neq; auto. }
  apply RA.seq_inv in X as [(? & le1 & m1 & ? & X & Y) | (X & N)].
  2:{ destruct (T _ _ _ _ _ _ I X) as (-> & _ & [-> | ->]); [ destruct (N eq_refl) | auto ]. }
  destruct (T _ _ _ _ _ _ I X) as (-> & I1 & _). clear T X.
  assert (R : forall t le' m' out, xs le1 m (Ssequence (s1 ROWS) (Sifthenelse COND SPAWN Sskip)) t le' m' out -> P3 m' /\ IV le' /\ out = Out_normal).
  { intros tr lr mr o X. apply RA.seq_inv in X as [(? & ? & ? & ? & X & Z) | (X & N)]; [ | apply RA.set_inv in X as (? & _ & _ & _ & EQ); destruct (N EQ) ].
    apply RA.set_inv in X as (w2 & _ & -> & -> & _). apply RA.if_inv in Z as (? & b & _ & _ & Z).
    assert (I2 : IV (PTree.set OLP._t'2 w2 le1)) by (exists i; rewrite PTree.gso by RA.neq; exact I1).
    destruct b; [ exact (spawn_out _ _ _ _ _ _ H I2 Z) | apply RA.skip_inv in Z as (-> & -> & ->); auto ]. }
  apply RA.seq_inv in Y as [(? & le2 & m2 & ? & X & Y) | (X & N)]; [ | destruct (R _ _ _ _ X) as (_ & _ & ->); destruct (N eq_refl) ].
  destruct (R _ _ _ _ X) as (H2 & (j & J) & _). unfold STEP in Y. cbn in Y. apply RA.set_inv in Y as (v & Ev & -> & -> & ->).
  split; [ exact H2 | left; split; [ reflexivity | ] ]. rewrite PTree.gss.
  apply RA.ev_binop in Ev as (v1 & v2 & A & B & C). apply RA.ev_temp in A. rewrite J in A. injection A as <-. apply RA.ev_const in B as ->.
  cbn in C. injection C as <-. eexists. reflexivity.
Qed.
Lemma loop_out : forall le m t le' m' out, P3 m -> IV le -> xs le m (Sloop LB Sskip) t le' m' out -> P3 m'.
Proof.
  intros le m t le' m' out H I X. remember (Sloop LB Sskip) as s eqn:Es. remember empty_env as e eqn:Ee. clear Hema Hraw Hcopy. revert H I.
  induction X; try discriminate Es; injection Es as -> ->; subst e; intros HP IP.
  - destruct (lb_out _ _ _ _ _ _ HP IP X) as (H' & _). exact H'.
  - destruct (lb_out _ _ _ _ _ _ HP IP X1) as (H' & _). apply RA.skip_inv in X2 as (-> & _). exact H'.
  - destruct (lb_out _ _ _ _ _ _ HP IP X1) as (H' & [(_ & I') | E]).
    + apply RA.skip_inv in X2 as (-> & -> & _). exact (IHX3 eq_refl eq_refl H' I').
    + subst. match goal with Q : out_normal_or_continue Out_break |- _ => inv Q end.
Qed.

Theorem mario_upd : forall m t m' vr, P0 m -> eval_funcall function_entry2 ge m (Internal OLP.f_bhv_mario_update) [] t m' vr -> P3 m'.
Proof.
  intros m t m' vr H Ev. inv Ev. match goal with Q : function_entry2 _ _ _ _ _ _ _ |- _ => inv Q end.
  match goal with Q : alloc_variables _ _ _ _ _ _ |- _ => cbn in Q; inv Q end.
  match goal with Q : Mem.free_list _ _ = Some _ |- _ => cbn in Q; injection Q as <- end.
  match goal with Q : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rename Q into X end.
  change (fn_body OLP.f_bhv_mario_update) with BODY in X. rewrite body_shape in X.
  apply RA.seq_inv in X as [(? & ? & ? & ? & X & Y) | (X & N)]; [ | apply RA.set_inv in X as (? & _ & _ & _ & EQ); destruct (N EQ) ].
  apply RA.set_inv in X as (? & _ & _ & -> & _).
  apply RA.seq_inv in Y as [(? & ? & ? & ? & X & Y) | (X & N)]; [ | destruct (N (proj2 (ema_out _ _ _ _ _ _ H X))) ].
  pose proof (proj1 (ema_out _ _ _ _ _ _ H X)) as HQ1. clear X.
  apply RA.seq_inv in Y as [(? & ? & ? & ? & X & Y) | (X & N)]; [ | destruct (N (raw_out _ _ _ _ _ _ X)) ].
  pose proof (Hraw _ _ _ _ _ _ HQ1 X) as HQ2. clear X.
  apply RA.seq_inv in Y as [(? & ? & ? & ? & X & Y) | (X & N)]; [ | destruct (N (proj2 (copy_out _ _ _ _ _ _ HQ2 X))) ].
  pose proof (proj1 (copy_out _ _ _ _ _ _ HQ2 X)) as HQ3. clear X.
  apply RA.seq_inv in Y as [(? & ? & ? & ? & X & Y) | (X & N)]; [ | apply RA.set_inv in X as (? & _ & _ & _ & EQ); destruct (N EQ) ].
  apply RA.set_inv in X as (v & Ev & -> & -> & _). apply RA.ev_const in Ev as ->.
  refine (loop_out _ _ _ _ _ _ HQ3 _ Y). eexists. apply PTree.gss.
Qed.
End TURN.

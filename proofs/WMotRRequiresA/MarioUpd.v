(* MarioUpd.v -- bhv_mario_update with the value of `particleFlags' (execute_mario_action's result p) kept: MarioTurn.mario_upd does not name it. *)
(*   upd_p   the body, stage by stage; a row that spawns has a bit of p *)
(*   row_p   the arguments of such a spawn, and its row in ParticleBits.TAB *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Integers Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs Events.
From SM64.Generated Require object_list_processor.
From SM64.Proofs Require MWFReal.
From SM64.Proofs.WMotRRequiresA Require Import TabDef.
From SM64.Proofs.WMotRRequiresA Require ObjPhase RenderAnim MarioTurn MarioRow Tabs ParticleBits ObjLists.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Set Default Timeout 120.
Notation NI := MarioTurn.NI.
Notation PF := object_list_processor._particleFlags.
Definition E2 : expr := MarioTurn.rhs (MarioTurn.s1 MarioTurn.ROWS).

(* row i's flag and script, by computation *)
Definition frow_b (i : nat) : bool :=
  match nth_error ParticleBits.TAB i with
  | Some (f, s) => existsb (fun c => (fst c =? 16 * Z.of_nat i) && match snd c with Init_int32 g => Int.eq g (Int.repr f) | _ => false end) (Tabs.cells 0 (gvar_init object_list_processor.v_sParticleTypes))
      && existsb (fun c => (fst c =? 16 * Z.of_nat i + 12) && match snd c with Init_addrof s' o' => Pos.eqb s s' && Ptrofs.eq o' Ptrofs.zero | _ => false end) (Tabs.cells 0 (gvar_init object_list_processor.v_sParticleTypes))
  | None => false end.
Lemma frows_b : forallb frow_b (seq 0 18) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma frow_cell : forall i, 0 <= i < 18 -> exists f s, In (f, s) ParticleBits.TAB /\ In (16 * i + 0, Init_int32 (Int.repr f)) (Tabs.cells 0 (tini object_list_processor._sParticleTypes))
  /\ In (16 * i + 12, Init_addrof s Ptrofs.zero) (Tabs.cells 0 (tini object_list_processor._sParticleTypes)).
Proof.
  intros i Hi. rewrite (proj2 MarioRow.pt_in). pose proof (proj1 (forallb_forall _ _) frows_b (Z.to_nat i) ltac:(apply in_seq; lia)) as Q. unfold frow_b in Q.
  destruct (nth_error ParticleBits.TAB (Z.to_nat i)) as [(f, s) |] eqn:N; [ | discriminate Q ]. exists f, s. split; [ exact (nth_error_In _ _ N) | ]. clear N.
  apply andb_prop in Q as (Q & R). rewrite Z2Nat.id in Q, R by lia. split.
  - apply existsb_exists in Q as ((k & d) & I & Q). cbn [fst snd] in Q. apply andb_prop in Q as (Q1 & Q2). apply Z.eqb_eq in Q1. destruct d; try discriminate Q2.
    pose proof (Int.eq_spec i0 (Int.repr f)) as E. rewrite Q2 in E. subst. rewrite Z.add_0_r. exact I.
  - apply existsb_exists in R as ((k & d) & I & R). cbn [fst snd] in R. apply andb_prop in R as (R1 & R2). apply Z.eqb_eq in R1. destruct d; try discriminate R2.
    apply andb_prop in R2 as (R2 & R3). apply Pos.eqb_eq in R2. pose proof (Ptrofs.eq_spec i1 Ptrofs.zero) as E. rewrite R3 in E. subst. exact I.
Qed.

Section TURN.
Variable ge : genv.
Notation xs := (exec_stmt function_entry2 ge empty_env).
Definition ROWp (p : int) (m : mem) (vs : list val) : Prop := exists le i v2 v3 v4 v5, 0 <= i < NI /\ le ! object_list_processor._i = Some (Vint (Int.repr i))
  /\ (exists le0, le0 ! object_list_processor._i = Some (Vint (Int.repr i)) /\ eval_expr ge empty_env le0 m E2 v2) /\ (exists w, sem_and (Vint p) tuint v2 tuint m = Some w /\ bool_val w tuint m = Some true)
  /\ eval_expr ge empty_env le m MarioTurn.E3 v3 /\ eval_expr ge empty_env (PTree.set object_list_processor._t'3 v3 le) m MarioTurn.E4 v4
  /\ eval_expr ge empty_env (PTree.set object_list_processor._t'4 v4 (PTree.set object_list_processor._t'3 v3 le)) m MarioTurn.E5 v5
  /\ eval_exprlist ge empty_env (PTree.set object_list_processor._t'5 v5 (PTree.set object_list_processor._t'4 v4 (PTree.set object_list_processor._t'3 v3 le))) m MarioTurn.ARGS MarioTurn.ATYS vs.
Lemma rowp_row : forall p m vs, ROWp p m vs -> MarioTurn.ROW ge m vs.
Proof. intros p m vs (le & i & v2 & v3 & v4 & v5 & A & B & _ & _ & C). exists le, i, v3, v4, v5. exact (conj A (conj B C)). Qed.
Theorem row_p : (forall id co, (prog_comp_env object_list_processor.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co) -> forall p m vs, TABS ge m -> ROWp p m vs ->
  exists a mdl f s bs, vs = [a; Vint mdl; Vptr bs Ptrofs.zero] /\ In (f, s) ParticleBits.TAB /\ Genv.find_symbol ge s = Some bs /\ Int.and p (Int.repr f) <> Int.zero.
Proof.
  intros Hcm p m vs T (le & i & v2 & v3 & v4 & v5 & Hi & I & (le0 & I0 & Ef) & (w & An & Bw) & _ & Em & E5 & Ea). unfold MarioTurn.NI in Hi. rewrite MarioRow.e5 in E5.
  change E2 with (MarioRow.fldE object_list_processor._particleFlag tuint) in Ef. change MarioTurn.E4 with (MarioRow.fldE object_list_processor._model tuchar) in Em.
  apply (MarioRow.fld_ev ge Hcm _ m i _ _ v5 Mint32 12) in E5 as (b & Sb & L); [ | intros ms ->; reflexivity | reflexivity | lia | lia | rewrite !PTree.gso by RenderAnim.neq; exact I ].
  apply (MarioRow.fld_ev ge Hcm _ m i _ _ v2 Mint32 0) in Ef as (b0 & Sb0 & Lf); [ | intros ms ->; reflexivity | reflexivity | lia | lia | exact I0 ]. rewrite Sb in Sb0. injection Sb0 as <-.
  apply (MarioRow.fld_ev ge Hcm _ m i _ _ v4 Mint8unsigned 8) in Em as (b0 & _ & Lm); [ | intros ms ->; reflexivity | reflexivity | lia | lia | rewrite !PTree.gso by RenderAnim.neq; exact I ].
  destruct (frow_cell i Hi) as (f & s & Is & Ic & Id).
  destruct (Tabs.tabs_cell ge m _ b _ _ T (proj1 MarioRow.pt_in) Sb Id) as (x & Lx & Vx). unfold MWFReal.idata_val in Vx. destruct Vx as (bs & Ss & ->). rewrite Lx in L. injection L as <-.
  destruct (Tabs.tabs_cell ge m _ b _ _ T (proj1 MarioRow.pt_in) Sb Ic) as (y & Ly & Vy). unfold MWFReal.idata_val in Vy. rewrite Ly in Lf. injection Lf as <-. subst y.
  unfold MarioTurn.ARGS, MarioTurn.ATYS in Ea. cbn in Ea. inv Ea. match goal with Q : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Q end. match goal with Q : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Q end. match goal with Q : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Q end.
  match goal with Q : eval_expr _ _ _ _ (Etempvar object_list_processor._t'5 _) _ |- _ => apply RenderAnim.ev_temp in Q; rewrite PTree.gss in Q; injection Q as <- end.
  match goal with Q : eval_expr _ _ _ _ (Etempvar object_list_processor._t'4 _) _ |- _ => apply RenderAnim.ev_temp in Q; rewrite PTree.gso, PTree.gss in Q by RenderAnim.neq; injection Q as <- end.
  match goal with Q : sem_cast (Vptr bs _) _ _ _ = Some _ |- _ => cbn in Q; injection Q as <- end.
  match goal with Q : sem_cast v4 _ _ _ = Some ?z |- _ => assert (X : exists mdl, z = Vint mdl) by (destruct v4; cbn in Q; try discriminate Q; try (injection Q as <-; eauto);
    exfalso; pose proof (Mem.load_type _ _ _ _ _ Lm) as Ty; cbn in Ty; exact Ty) end.
  destruct X as (mdl & ->). do 2 eexists. exists f, s, bs. split; [ reflexivity | split; [ exact Is | split; [ exact Ss | ] ] ].
  intros E. change (sem_and (Vint p) tuint (Vint (Int.repr f)) tuint m) with (Some (Vint (Int.and p (Int.repr f)))) in An. injection An as <-. rewrite E in Bw. discriminate Bw.
Qed.

Variables P0 P4 : mem -> Prop.
Variables P1 P3 : int -> mem -> Prop.
Hypothesis Hema : forall bf fd m vs t m' vr, Genv.find_symbol ge object_list_processor._execute_mario_action = Some bf -> Genv.find_funct ge (Vptr bf Ptrofs.zero) = Some fd ->
  P0 m -> eval_funcall function_entry2 ge m fd vs t m' vr -> exists p, vr = Vint p /\ P1 p m'.
Hypothesis Hcopy : forall p le m t le' m2 out bf fd vs t2 m3 vr, P1 p m -> le ! PF = Some (Vint p) -> xs le m MarioTurn.RAW t le' m2 out ->
  Genv.find_symbol ge object_list_processor._copy_mario_state_to_object = Some bf -> Genv.find_funct ge (Vptr bf Ptrofs.zero) = Some fd -> eval_funcall function_entry2 ge m2 fd vs t2 m3 vr -> P3 p m3.
Hypothesis Hflag : forall p le m i v, P3 p m -> (0 <= i <= NI)%Z -> le ! object_list_processor._i = Some (Vint (Int.repr i)) -> MarioTurn.FLG ge le m v -> v <> Vint Int.zero -> (i < NI)%Z.
Hypothesis Hpart : forall p bf fd m vs t m' vr, Genv.find_symbol ge object_list_processor._spawn_particle = Some bf -> Genv.find_funct ge (Vptr bf Ptrofs.zero) = Some fd ->
  P3 p m -> ROWp p m vs -> eval_funcall function_entry2 ge m fd vs t m' vr -> P3 p m'.
Notation IVp i p le := (le ! object_list_processor._i = Some (Vint (Int.repr i)) /\ le ! PF = Some (Vint p)).
Tactic Notation "nx" ident(X) ident(Y) := let N := fresh "N" in apply RenderAnim.seq_inv in X as [(? & ? & ? & ? & X & Y) | (X & N)].

Lemma ema_p : forall le m t le' m' out, P0 m -> xs le m MarioTurn.EMA t le' m' out -> out = Out_normal /\ exists p, P1 p m' /\ le' ! PF = Some (Vint p).
Proof.
  intros le m t le' m' out H X. unfold MarioTurn.EMA in X. cbn in X. nx X Y.
  - apply RenderAnim.set_inv in Y as (v & A & -> & -> & ->). split; [ reflexivity | ].
    nx X Y; [ | apply RenderAnim.set_inv in X as (? & _ & _ & _ & EQ); destruct (N EQ) ].
    apply RenderAnim.set_inv in X as (? & _ & _ & -> & _). apply RenderAnim.call_inv in Y as (? & ? & ? & ? & ? & ? & ? & _ & V & _ & F & _ & Ev & -> & _).
    destruct (MarioTurn.fn_ptr ge _ _ _ _ _ _ _ V) as (b & S & ->). destruct (Hema _ _ _ _ _ _ _ S F H Ev) as (p & -> & HP). exists p. split; [ exact HP | ].
    rewrite PTree.gss. cbn [set_opttemp] in A.
    first [ apply RenderAnim.ev_temp in A; rewrite PTree.gss in A; injection A as <-; reflexivity
          | inv A; [ match goal with Q : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply RenderAnim.ev_temp in Q; rewrite PTree.gss in Q; injection Q as <- end;
                match goal with Q : sem_cast _ _ _ _ = Some _ |- _ => cbn in Q; injection Q as <- end; reflexivity | match goal with Q : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Q end ] ].
  - exfalso. nx X Y.
    + apply RenderAnim.call_inv in Y as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & ->). exact (N eq_refl).
    + apply RenderAnim.set_inv in X as (? & _ & _ & _ & ->). exact (N0 eq_refl).
Qed.
Lemma raw_le : forall le m t le' m' out x, xs le m MarioTurn.RAW t le' m' out -> x <> object_list_processor._t'7 -> le' ! x = le ! x.
Proof.
  intros le m t le' m' out x X Nx. unfold MarioTurn.RAW in X. cbn in X. nx X Y.
  - apply RenderAnim.set_inv in X as (? & _ & -> & _ & _). apply RenderAnim.assign_inv in Y as (? & ? & ? & ? & ? & _ & _ & _ & _ & -> & _). apply PTree.gso. exact Nx.
  - apply RenderAnim.set_inv in X as (? & _ & -> & _ & _). apply PTree.gso. exact Nx.
Qed.
Lemma lb_p : forall i p le m t le' m' out, P3 p m -> 0 <= i <= NI -> IVp i p le -> xs le m MarioTurn.LB t le' m' out ->
  P3 p m' /\ (out = Out_normal /\ (exists j, 0 <= j <= NI /\ IVp j p le') \/ out = Out_break).
Proof.
  intros i p le m t le' m' out H Hi (I & J) X. rewrite MarioTurn.lb_shape in X.
  assert (T : forall t le1 m1 out1, xs le m MarioTurn.TEST t le1 m1 out1 -> m1 = m /\ IVp i p le1 /\ (out1 = Out_normal /\ (i < NI)%Z \/ out1 = Out_break)).
  { clear X. intros t0 le1 m1 out1 X. unfold MarioTurn.TEST in X. cbn in X. nx X Y; [ | apply RenderAnim.set_inv in X as (? & _ & _ & _ & EQ); destruct (N EQ) ].
    apply RenderAnim.set_inv in X as (v6 & E & -> & -> & _). apply RenderAnim.if_inv in Y as (vb & b & Ev & Bv & Y). destruct b; inv Y; rewrite !PTree.gso by RenderAnim.neq; [ | auto ].
    split; [ reflexivity | split; [ exact (conj I J) | left; split; [ reflexivity | ] ] ]. apply (Hflag p le m1 i v6 H Hi I E). intros ->.
    apply RenderAnim.ev_binop in Ev as (v1 & v2 & A & B & C). apply RenderAnim.ev_temp in A. rewrite PTree.gss in A. injection A as <-. apply RenderAnim.ev_const in B as ->.
    cbn in C. injection C as <-. cbn in Bv. discriminate Bv. }
  nx X Y.
  2:{ destruct (T _ _ _ _ X) as (-> & _ & [(-> & _) | ->]); [ destruct (N eq_refl) | auto ]. }
  destruct (T _ _ _ _ X) as (-> & (I1 & J1) & [(_ & Lt) | E0]); [ | discriminate E0 ]. clear T X.
  assert (R : forall t le' m' out, xs x0 m (Ssequence (MarioTurn.s1 MarioTurn.ROWS) (Sifthenelse MarioTurn.COND MarioTurn.SPAWN Sskip)) t le' m' out -> P3 p m' /\ IVp i p le' /\ out = Out_normal).
  { intros tr lr mr o X. nx X Z; [ | apply RenderAnim.set_inv in X as (? & _ & _ & _ & EQ); destruct (N EQ) ].
    apply RenderAnim.set_inv in X as (w2 & A2 & -> & -> & _). change (eval_expr ge empty_env x0 m E2 w2) in A2.
    apply RenderAnim.if_inv in Z as (vb & b & Cv & Bv & Z). destruct b; [ | apply RenderAnim.skip_inv in Z as (-> & -> & ->); rewrite !PTree.gso by RenderAnim.neq; auto ].
    rewrite MarioTurn.spawn_shape in Z.
    nx Z Y1; [ | apply RenderAnim.set_inv in Z as (? & _ & _ & _ & EQ); destruct (N EQ) ]. apply RenderAnim.set_inv in Z as (v3 & A3 & -> & -> & _).
    nx Y1 Z; [ | apply RenderAnim.set_inv in Y1 as (? & _ & _ & _ & EQ); destruct (N EQ) ]. apply RenderAnim.set_inv in Y1 as (v4 & A4 & -> & -> & _).
    nx Z Y1; [ | apply RenderAnim.set_inv in Z as (? & _ & _ & _ & EQ); destruct (N EQ) ]. apply RenderAnim.set_inv in Z as (v5 & A5 & -> & -> & _).
    apply RenderAnim.call_inv in Y1 as (ta & tr1 & cc & vf & vs & fd & vr & Cf & V & Al & F & _ & Ev & -> & ->).
    rewrite MarioTurn.af_shape in Cf, V. cbn [typeof classify_fun] in Cf. injection Cf as <- <- <-. destruct (MarioTurn.fn_ptr ge _ _ _ _ _ _ _ V) as (b & S & ->).
    split; [ | split; [ | reflexivity ] ].
    - refine (Hpart p b fd _ vs _ _ vr S F H _ Ev). exists (PTree.set object_list_processor._t'2 w2 x0), i, w2, v3, v4, v5. split; [ unfold NI in *; lia | split; [ rewrite PTree.gso by RenderAnim.neq; exact I1 | ] ].
      split; [ exists x0; exact (conj I1 A2) | split; [ | auto ] ].
      change MarioTurn.COND with (Ebinop Oand (Etempvar PF tuint) (Etempvar object_list_processor._t'2 tuint) tuint) in Cv, Bv. apply RenderAnim.ev_binop in Cv as (u1 & u2 & B1 & B2 & B3).
      apply RenderAnim.ev_temp in B1, B2. rewrite PTree.gso in B1 by RenderAnim.neq. rewrite J1 in B1. injection B1 as <-. rewrite PTree.gss in B2. injection B2 as <-. exists vb. exact (conj B3 Bv).
    - cbn [set_opttemp]. rewrite !PTree.gso by RenderAnim.neq. exact (conj I1 J1). }
  nx Y X; [ | destruct (R _ _ _ _ Y) as (_ & _ & ->); destruct (N eq_refl) ].
  destruct (R _ _ _ _ Y) as (H2 & (I2 & J2) & _). unfold MarioTurn.STEP in X. cbn in X. apply RenderAnim.set_inv in X as (v & Ev & -> & -> & ->).
  split; [ exact H2 | left; split; [ reflexivity | ] ].
  apply RenderAnim.ev_binop in Ev as (v1 & v2 & A & B & C). apply RenderAnim.ev_temp in A. rewrite I2 in A. injection A as <-. apply RenderAnim.ev_const in B as ->.
  assert (E : v = Vint (Int.add (Int.repr i) (Int.repr 1))) by (assert (Q : Some v = Some (Vint (Int.add (Int.repr i) (Int.repr 1)))) by (rewrite <- C; reflexivity); injection Q; auto).
  clear C. subst v. exists (i + 1)%Z. split; [ lia | ]. rewrite PTree.gss, PTree.gso by RenderAnim.neq. split; [ | exact J2 ].
  unfold Int.add. do 2 f_equal. unfold NI in *. rewrite !Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). reflexivity.
Qed.
Lemma loop_p : forall p le m t le' m' out, P3 p m -> (exists i, 0 <= i <= NI /\ IVp i p le) -> xs le m (Sloop MarioTurn.LB Sskip) t le' m' out -> P3 p m'.
Proof.
  intros p le m t le' m' out H I X. remember (Sloop MarioTurn.LB Sskip) as s eqn:Es. remember empty_env as e eqn:Ee. clear Hema Hcopy. revert H I.
  induction X; try discriminate Es; injection Es as -> ->; subst e; intros HP (i & Hi & IP).
  - exact (proj1 (lb_p i p _ _ _ _ _ _ HP Hi IP X)).
  - destruct (lb_p i p _ _ _ _ _ _ HP Hi IP X1) as (H' & _). apply RenderAnim.skip_inv in X2 as (-> & _). exact H'.
  - destruct (lb_p i p _ _ _ _ _ _ HP Hi IP X1) as (H' & [(_ & I') | E]).
    + apply RenderAnim.skip_inv in X2 as (-> & -> & _). exact (IHX3 eq_refl eq_refl H' I').
    + subst. match goal with Q : out_normal_or_continue Out_break |- _ => inv Q end.
Qed.
Theorem upd_p : forall m t m' vr, P0 m -> eval_funcall function_entry2 ge m (Internal object_list_processor.f_bhv_mario_update) [] t m' vr -> exists p, P3 p m'.
Proof.
  intros m t m' vr H Ev. inv Ev. match goal with Q : function_entry2 _ _ _ _ _ _ _ |- _ => inv Q end.
  match goal with Q : alloc_variables _ _ _ _ _ _ |- _ => cbn in Q; inv Q end.
  match goal with Q : Mem.free_list _ _ = Some _ |- _ => cbn in Q; injection Q as <- end.
  match goal with Q : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rename Q into X end.
  change (fn_body object_list_processor.f_bhv_mario_update) with MarioTurn.BODY in X. rewrite MarioTurn.body_shape in X.
  nx X Y; [ | apply RenderAnim.set_inv in X as (? & _ & _ & _ & EQ); destruct (N EQ) ]. apply RenderAnim.set_inv in X as (? & _ & _ & -> & _).
  nx Y X; [ | destruct (N (proj1 (ema_p _ _ _ _ _ _ H Y))) ]. destruct (ema_p _ _ _ _ _ _ H Y) as (_ & p & H1 & Lp). clear Y.
  nx X Y; [ | destruct (N (MarioTurn.raw_out ge _ _ _ _ _ _ X)) ]. pose proof (raw_le _ _ _ _ _ _ PF X ltac:(RenderAnim.neq)) as Lr. rename X into Xr.
  assert (Cp : forall le m t le' m' out, xs le m MarioTurn.COPY t le' m' out -> out = Out_normal /\ le' = le /\ exists bf fd vs vr, Genv.find_symbol ge object_list_processor._copy_mario_state_to_object = Some bf
    /\ Genv.find_funct ge (Vptr bf Ptrofs.zero) = Some fd /\ eval_funcall function_entry2 ge m fd vs t m' vr).
  { intros l a t0 l' a' o X. unfold MarioTurn.COPY in X. cbn in X. apply RenderAnim.call_inv in X as (? & ? & ? & ? & ? & ? & ? & _ & V & _ & F & _ & Ev & -> & ->).
    destruct (MarioTurn.fn_ptr ge _ _ _ _ _ _ _ V) as (b & S & ->). split; [ reflexivity | split; [ reflexivity | eauto 8 ] ]. }
  nx Y X; [ | destruct (N (proj1 (Cp _ _ _ _ _ _ Y))) ]. destruct (Cp _ _ _ _ _ _ Y) as (_ & -> & bf & fd & vs & vc & S & F & Ec). clear Y.
  pose proof (Hcopy p _ _ _ _ _ _ bf fd vs _ _ vc H1 Lp Xr S F Ec) as HP3.
  nx X Y; [ | apply RenderAnim.set_inv in X as (? & _ & _ & _ & EQ); destruct (N EQ) ]. apply RenderAnim.set_inv in X as (v & Ev & -> & -> & _). apply RenderAnim.ev_const in Ev as ->.
  exists p. refine (loop_p p _ _ _ _ _ _ HP3 _ Y). exists 0. split; [ unfold MarioTurn.NI; lia | ]. rewrite PTree.gss, PTree.gso by RenderAnim.neq. split; [ reflexivity | rewrite Lr; exact Lp ].
Qed.
End TURN.

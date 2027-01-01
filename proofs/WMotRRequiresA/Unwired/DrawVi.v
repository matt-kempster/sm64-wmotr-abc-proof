(* ======================================================================= *)
(* DrawVi.v (unwired: waits for the drawing calls in the frame,              *)
(* docs/drawing-plan.md) -- osViSwapBuffer writes only sViContexts.           *)
(*   vi_ok  __osViNext points into sViContexts.  Its initializer says so, and *)
(*          __osViInit sets the same pointer at boot.  The only other writer  *)
(*          is __osViSwapContext, which the VI manager thread runs at vblank: *)
(*          it swaps __osViNext with __osViCurr, the other of the two.        *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require libultra_osViSwapBuffer.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk DrawHud.
Import ListNotations.
Local Open Scope Z_scope.
Module VB := libultra_osViSwapBuffer.
Set Default Timeout 60.

Definition _sViContexts : ident := Eval vm_compute in ident_of_string "sViContexts".
Lemma vi_wg : In _sViContexts WG.
Proof. apply DrawWalk.mem_in. vm_compute. reflexivity. Qed.
Lemma vn_nwg : disj [VB.___osViNext] (WG ++ PG) = true.
Proof. vm_compute. reflexivity. Qed.

Section VI.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Variable m0 : mem.
  Variable SR : block -> Z -> Prop.
  Variable JX : mem -> Prop.
  Notation IV := (Inv lp WP PG NG m0 JX).
  Notation RL := (Rel lp WP WG PG NG m0 SR JX).
  Hypothesis Hglob : forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m0 b.
  Hypothesis Hjx : forall m m', Mem.unchanged_on (R lp WG PG m0) m m' -> JX m -> JX m'.
  Hypothesis Nsr : forall b z, Genv.find_symbol ge VB.___osViNext = Some b -> ~ SR b z.

  Definition vi_ok (m : mem) : Prop := exists bn bs o, Genv.find_symbol ge VB.___osViNext = Some bn /\
    Genv.find_symbol ge _sViContexts = Some bs /\ Mem.load Mint32 m bn 0 = Some (Vptr bs o).

  Lemma vi_keep : forall m m', Mem.unchanged_on (Q lp WG PG m0 SR) m m' -> vi_ok m -> vi_ok m'.
  Proof.
    intros m m' U (bn & bs & o & Sn & Ss & L). exists bn, bs, o. split; [ exact Sn | split; [ exact Ss | ] ].
    apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact L ]. intros i _. split; [ exact (Hglob _ _ Sn) | split; [ | exact (Nsr _ _ Sn) ] ].
    assert (K : forall g, In g (WG ++ PG) -> Genv.find_symbol ge g <> Some bn) by (intros g G S; exact (disj_ne lp _ _ _ _ _ vn_nwg (or_introl eq_refl) G Sn S)).
    split.
    - intros [ (g & G & S) | F ]; [ exact (K g (in_or_app _ _ _ (or_introl G)) S) | exact (F (Hglob _ _ Sn)) ].
    - intros (g & G & S). exact (K g (in_or_app _ _ _ (or_intror G)) S).
  Qed.

  (* the two interrupt calls: assembly, they set a CPU register *)
  Definition IP : list (ident * list acls) := [(VB.___osDisableInt, []); (VB.___osRestoreInt, [Any])].
  Hypothesis Hip : forall fid cs b fd m vs t m' v, In (fid, cs) IP -> Genv.find_symbol ge fid = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    IV m -> Forall2 (acl lp WG m0) cs vs -> eval_funcall function_entry2 ge m fd vs t m' v -> RL m m'.

  Lemma next_ev : forall le m ty v, access_mode ty = By_value Mint32 -> vi_ok m -> eval_expr ge empty_env le m (Evar VB.___osViNext ty) v ->
    exists bs o, Genv.find_symbol ge _sViContexts = Some bs /\ v = Vptr bs o.
  Proof.
    intros le m ty v A (bn & bs & o & Sn & Ss & L) E. inv E.
    match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end.
    { match goal with H : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in H; discriminate H end. }
    match goal with H : Genv.find_symbol _ _ = Some ?l |- _ => tryif constr_eq l bn then fail else tryif constr_eq l bs then fail else (rewrite Sn in H; injection H as <-) end.
    cbn [typeof] in *. match goal with H : deref_loc _ _ _ _ _ _ |- _ => inv H end; try congruence.
    match goal with H : access_mode _ = By_value _ |- _ => rewrite A in H; injection H as <- end.
    match goal with H : Mem.loadv _ _ _ = Some _ |- _ => unfold Mem.loadv in H; change (Ptrofs.unsigned Ptrofs.zero) with 0 in H; rewrite L in H; injection H as <- end.
    exists bs, o. split; [ exact Ss | reflexivity ].
  Qed.
  (* a store to a field of *t *)
  Lemma fld_store : forall (le : temp_env) m t sty f ty a t' le' m' out, IV m -> (exists bs o, Genv.find_symbol ge _sViContexts = Some bs /\ le ! t = Some (Vptr bs o)) ->
    exec_stmt function_entry2 ge empty_env le m (Sassign (Efield (Ederef (Etempvar t (Tpointer sty noattr)) sty) f ty) a) t' le' m' out ->
    RL m m' /\ le' = le /\ out = Out_normal.
  Proof.
    intros le m t sty f ty a t' le' m' out I (bs & o & Ss & T) E. inv E. split; [ | split; reflexivity ].
    assert (K : forall ty1 b2 o2, eval_expr ge empty_env le' m (Ederef (Etempvar t (Tpointer sty noattr)) ty1) (Vptr b2 o2) -> access_mode ty1 = By_copy \/ access_mode ty1 = By_reference -> b2 = bs).
    { intros ty1 b2 o2 X A. inv X. match goal with H : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv H end.
      match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv H; [ | match goal with H : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv H end ] end.
      match goal with H : deref_loc _ _ _ _ _ _ |- _ => inv H end; cbn [typeof] in *; destruct A; congruence. }
    refine (hb_store lp WP WG PG NG m0 SR JX Hglob eq_refl eq_refl Hjx _ _ _ _ _ _ _ I _ ltac:(eassumption)).
    match goal with H : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv H end;
      (left; exists _sViContexts; split; [ exact vi_wg | ]; rewrite Ss; f_equal; symmetry; eapply K; [ eassumption | ]; cbn [typeof] in *; subst; cbn; auto).
  Qed.
  Lemma vi_call : forall fid tys o al le m t le' m' out, IV m -> (fid = VB.___osDisableInt /\ al = [] \/ fid = VB.___osRestoreInt /\ length al = 1%nat) ->
    exec_stmt function_entry2 ge empty_env le m (Scall o (Evar fid (Tfunction tys tint cc_default)) al) t le' m' out \/
    exec_stmt function_entry2 ge empty_env le m (Scall o (Evar fid (Tfunction tys tvoid cc_default)) al) t le' m' out -> RL m m' /\ out = Out_normal.
  Proof.
    intros fid tys o al le m t le' m' out I C E.
    assert (X : exists b fd vs v, Genv.find_symbol ge fid = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd /\ length vs = length al /\ eval_funcall function_entry2 ge m fd vs t m' v /\ out = Out_normal).
    { assert (Ln : forall tyl vs, eval_exprlist ge empty_env le m al tyl vs -> length vs = length al) by (intros tyl vs X; clear - X; induction X; cbn; congruence).
      destruct E as [ E | E ]; inv E;
        match goal with H : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv H end;
        match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end;
        try (match goal with H : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in H; discriminate H end);
        match goal with H : deref_loc _ _ _ _ _ _ |- _ => inv H end; cbn [typeof access_mode] in *; try discriminate;
        do 4 eexists; repeat (split; [ eassumption || eauto | ]); reflexivity. }
    destruct X as (b & fd & vs & v & S & F & L & E' & ->). split; [ | reflexivity ].
    destruct C as [ (-> & ->) | (-> & La) ].
    - destruct vs; [ | discriminate L ]. exact (Hip _ _ _ _ _ _ _ _ _ (or_introl eq_refl) S F I (Forall2_nil _) E').
    - rewrite La in L. destruct vs as [ | w [ | ] ]; try discriminate L.
      refine (Hip _ _ _ _ _ _ _ _ _ (or_intror (or_introl eq_refl)) S F I _ E'). repeat constructor.
  Qed.

  Lemma swap_body : forall le m t le' m' out, IV m -> vi_ok m -> exec_stmt function_entry2 ge empty_env le m (fn_body VB.f_osViSwapBuffer) t le' m' out -> RL m m'.
  Proof.
    intros le m t le' m' out I V. cbn [fn_body VB.f_osViSwapBuffer].
    assert (SQ1 : forall le m a b t le' m' out, exec_stmt function_entry2 ge empty_env le m (Ssequence a b) t le' m' out ->
      (exists t1 le1 m1 t2, exec_stmt function_entry2 ge empty_env le m a t1 le1 m1 Out_normal /\ exec_stmt function_entry2 ge empty_env le1 m1 b t2 le' m' out)
      \/ (exec_stmt function_entry2 ge empty_env le m a t le' m' out /\ out <> Out_normal)).
    { clear. intros le0 m2 a b t0 le' m3 out0 X. inv X; [ left; do 4 eexists; split; eassumption | right; split; assumption ]. }
    assert (ST : forall le m x a t le' m' out, exec_stmt function_entry2 ge empty_env le m (Sset x a) t le' m' out ->
      exists v, eval_expr ge empty_env le m a v /\ le' = PTree.set x v le /\ m' = m /\ out = Out_normal).
    { clear. intros le0 m2 x a t0 le' m3 out0 X. inv X. eexists. repeat split. assumption. }
    intros X. apply SQ1 in X as [ (t1 & le1x & m2x & t2 & A & X) | (A & N) ].
    2: { apply SQ1 in A as [ (? & ? & ? & ? & _ & A) | (A & _) ]; [ apply ST in A as (? & _ & _ & _ & ->); destruct (N eq_refl) | ].
      destruct (vi_call _ _ _ _ _ _ _ _ _ _ I (or_introl (conj eq_refl eq_refl)) (or_introl A)) as (_ & ->). destruct (N eq_refl). }
    assert (R1 : RL m m2x).
    { apply SQ1 in A as [ (? & ? & ? & ? & A & B) | (_ & N) ]; [ | destruct (N eq_refl) ]. apply ST in B as (? & _ & _ & -> & _).
      exact (proj1 (vi_call _ _ _ _ _ _ _ _ _ _ I (or_introl (conj eq_refl eq_refl)) (or_introl A))). }
    pose proof (vi_keep _ _ (proj2 R1) V) as V1. pose proof (proj1 R1) as I1. refine (Rel_trans _ _ _ _ _ _ _ _ _ _ _ R1 _). clear A.
    apply SQ1 in X as [ (t3 & le3x & m3x & t4 & A & X) | (A & N) ].
    2: { apply SQ1 in A as [ (? & ? & ? & ? & A & B) | (A & _) ]; apply ST in A as (w & Ev & -> & -> & Eo); [ | destruct (N Eo) ].
      apply fld_store in B; [ destruct B as (_ & _ & E1); destruct (N E1) | exact I1 | ]. destruct (next_ev _ _ (tptr (Tstruct VB.__396 noattr)) _ eq_refl V1 Ev) as (bs & o & Ss & ->). exists bs, o. split; [ exact Ss | apply PTree.gss ]. }
    assert (R2 : RL m2x m3x).
    { apply SQ1 in A as [ (? & ? & ? & ? & A & B) | (_ & N) ]; [ | destruct (N eq_refl) ]. apply ST in A as (w & Ev & -> & -> & _).
      apply fld_store in B; [ exact (proj1 B) | exact I1 | ]. destruct (next_ev _ _ (tptr (Tstruct VB.__396 noattr)) _ eq_refl V1 Ev) as (bs & o & Ss & ->). exists bs, o. split; [ exact Ss | apply PTree.gss ]. }
    pose proof (vi_keep _ _ (proj2 R2) V1) as V2. pose proof (proj1 R2) as I2. refine (Rel_trans _ _ _ _ _ _ _ _ _ _ _ R2 _). clear A.
    assert (K : forall le1x m1x t1 le2x m2x' o, IV m1x -> vi_ok m1x ->
      exec_stmt function_entry2 ge empty_env le1x m1x (match fn_body VB.f_osViSwapBuffer with Ssequence _ (Ssequence _ (Ssequence s _)) => s | _ => Sskip end) t1 le2x m2x' o -> RL m1x m2x' /\ o = Out_normal).
    { intros le4 m4 t5 le5x m5x o4 I4 V4 B. cbn [fn_body VB.f_osViSwapBuffer] in B.
      apply SQ1 in B as [ (? & ? & ? & ? & A & B) | (A & N) ]; apply ST in A as (w & Ev & -> & -> & Eo); [ clear Eo | destruct (N Eo) ].
      destruct (next_ev _ _ (tptr (Tstruct VB.__396 noattr)) _ eq_refl V4 Ev) as (bs & o & Ss & ->).
      apply SQ1 in B as [ (? & ? & ? & ? & A & B) | (A & N) ]; apply ST in A as (w3 & _ & -> & -> & Eo); [ clear Eo | destruct (N Eo) ].
      apply SQ1 in B as [ (? & ? & ? & ? & A & B) | (A & N) ]; apply ST in A as (w4 & _ & -> & -> & Eo); [ clear Eo | destruct (N Eo) ].
      apply fld_store in B; [ destruct B as (B1 & _ & B2); split; assumption | exact I4 | ].
      exists bs, o. split; [ exact Ss | ]. rewrite !PTree.gso by discriminate. apply PTree.gss. }
    apply SQ1 in X as [ (t5 & le5x & m5x & t6 & A & X) | (A & N) ]; [ | destruct (K _ _ _ _ _ _ I2 V2 A) as (_ & Eo); destruct (N Eo) ].
    destruct (K _ _ _ _ _ _ I2 V2 A) as (R3 & _). refine (Rel_trans _ _ _ _ _ _ _ _ _ _ _ R3 _).
    exact (proj1 (vi_call _ _ _ [Etempvar VB._int_disabled tuint] _ _ _ _ _ _ (proj1 R3) (or_intror (conj eq_refl eq_refl)) (or_intror X))).
  Qed.
  Theorem swap_ok : forall m vs t m' v, IV m -> vi_ok m -> eval_funcall function_entry2 ge m (Internal VB.f_osViSwapBuffer) vs t m' v -> RL m m'.
  Proof.
    intros m vs t m' v I V H. inv H. match goal with Y : function_entry2 _ _ _ _ _ _ _ |- _ => inv Y end.
    match goal with Y : alloc_variables _ _ _ _ _ _ |- _ => inv Y end.
    match goal with Y : Mem.free_list _ _ = Some _ |- _ => cbn in Y; injection Y as -> end.
    eapply swap_body; eassumption.
  Qed.
End VI.

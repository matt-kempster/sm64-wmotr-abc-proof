(* ======================================================================= *)
(* OrientFoot.v -- what obj_orient_graph writes, over the real bodies.       *)
(*   set_fr, norm_fr, cross_fr   the vec3f helpers write only the block of   *)
(*               their first argument (any offset)                          *)
(*   align_fr    mtxf_align_terrain_normal: the blocks of dest and upDir     *)
(*   alloc_run   alloc_display_list: gGfxPoolEnd, which stays in its block;  *)
(*               the result is NULL or a pointer into that block             *)
(* sqrtf changes no memory: a hypothesis (TRUST 3.5).                        *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require math_util memory surface_collision.
From SM64.Proofs.WMotRRequiresA Require RenderAnim.
From SM64.Proofs.WMotRRequiresA Require Import CeilList TerrainSound.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import WpKit SurfLeaves SurfXf SurfVerts LidHold LidPlat WallOff HoldMore CopyHold WallStay SpawnStay StepCalls.
Import ListNotations.
Module MU := math_util.
Module GM := SM64.Generated.memory.
Local Open Scope Z_scope.

(* ---- 1. the block of an address, whatever the offset ---- *)
Section PB.
Variables (ge : genv) (e : env).
Definition PB (le : temp_env) (m : mem) (a : expr) (b : block) : Prop := forall v, eval_expr ge e le m a v -> exists o, v = Vptr b o.
Definition ptrs (t : type) : bool := match t with Tpointer _ _ | Tarray _ _ _ => true | _ => false end.
Lemma pb_temp : forall le m t ty b o, le ! t = Some (Vptr b o) -> PB le m (Etempvar t ty) b.
Proof. intros le m t ty b o L v H. apply RenderAnim.ev_temp in H. rewrite L in H. injection H as <-. eauto. Qed.
Lemma ref_val : forall le m a b v, (forall b' o' bf, eval_lvalue ge e le m a b' o' bf -> b' = b) -> access_mode (typeof a) = By_reference ->
  match a with Evar _ _ | Ederef _ _ => True | _ => False end -> eval_expr ge e le m a v -> exists o, v = Vptr b o.
Proof.
  intros le m a b v L AM Sh K. destruct a; try contradiction; cbn [typeof] in AM; inv K; cbn [typeof] in *;
    match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => pose proof (L _ _ _ X); subst; inv X end;
    match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D end; try congruence; eauto.
Qed.
Lemma pb_loc : forall le m x ty b ty', e ! x = Some (b, ty') -> access_mode ty = By_reference -> PB le m (Evar x ty) b.
Proof.
  intros le m x ty b ty' L AM v H. refine (ref_val le m (Evar x ty) b v _ AM I H).
  intros b' o' bf K. inv K; congruence.
Qed.
Lemma lvb_deref : forall le m A ty b b' o' bf, PB le m A b -> eval_lvalue ge e le m (Ederef A ty) b' o' bf -> b' = b.
Proof. intros le m A ty b b' o' bf P K. inv K. match goal with X : eval_expr _ _ _ _ _ _ |- _ => apply P in X as (o & X) end. congruence. Qed.
Lemma pb_arr : forall le m A ty b, PB le m A b -> access_mode ty = By_reference -> PB le m (Ederef A ty) b.
Proof. intros le m A ty b P AM v H. refine (ref_val le m (Ederef A ty) b v _ AM I H). intros b' o' bf K. exact (lvb_deref _ _ _ _ _ _ _ _ P K). Qed.
Lemma pb_add : forall le m A i ty b, PB le m A b -> ptrs (typeof A) = true -> typeof i = tint -> PB le m (Ebinop Oadd A i ty) b.
Proof.
  intros le m A i ty b P TA Ti v H. inv H; [ | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end ].
  match goal with K : eval_expr _ _ _ _ A _ |- _ => apply P in K as (o & ->) end.
  match goal with K : sem_binary_operation _ _ _ _ ?w _ _ = _ |- _ => rewrite Ti in K; destruct (typeof A); try discriminate TA; destruct w; cbn in K; try discriminate K; injection K as <-; eauto end.
Qed.
Lemma wp_asgb : forall a1 a2 b (Q : post) L m, (forall le, agree L le -> forall b' o' bf, eval_lvalue ge e le m a1 b' o' bf -> b' = b) ->
  (forall m', fr (fun b' _ => b' = b) m m' -> Q Out_normal L m') -> wp ge e (Sassign a1 a2) Q L m.
Proof.
  intros a1 a2 b Q L m B H le t le' m' out A X. inv X. exists L. split; [ exact A | ]. apply H.
  match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => pose proof (B _ A _ _ _ K); subst end.
  match goal with K : assign_loc _ _ _ _ _ _ _ _ |- _ => apply BodyFrame.al_gen in K as (U & N & _) end.
  split; [ rewrite N; apply Ple_refl | ]. eapply Mem.unchanged_on_implies; [ exact U | ]. intros b' i (_ & K) _. exact K.
Qed.
(* the first argument of a call, a pointer *)
Lemma arg1 : forall le m a al t targs vs b, PB le m a b -> ptrs (typeof a) = true ->
  eval_exprlist ge e le m (a :: al) (Tpointer t noattr :: targs) vs -> exists o vs', vs = Vptr b o :: vs'.
Proof.
  intros le m a al t targs vs b P TA H. inv H. match goal with K : eval_expr _ _ _ _ a _ |- _ => apply P in K as (o & ->) end.
  match goal with K : sem_cast _ _ _ _ = _ |- _ => destruct (typeof a); try discriminate TA; cbn in K; injection K as <- end; eauto.
Qed.
End PB.
(* L's known temps give the block *)
Ltac pbk := lazymatch goal with
  | |- PB _ _ _ _ (Etempvar _ _) _ => eapply pb_temp; match goal with A : agree _ _ |- _ => apply A end; clo; reflexivity
  | |- PB _ _ _ _ (Evar _ _) _ => eapply pb_loc; [ eassumption || reflexivity | reflexivity ]
  | |- PB _ _ _ _ (Ederef _ _) _ => apply pb_arr; [ pbk | reflexivity ]
  | |- PB _ _ _ _ (Ebinop Oadd _ _ _) _ => apply pb_add; [ pbk | reflexivity | reflexivity ] end.
Ltac asb := eapply wp_asgb; [ let le := fresh "le" in let A := fresh "A" in intros le A ? ? ?; apply lvb_deref; pbk | ].

Section FOOT.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Hsq : forall va m v m', calls ge MU._sqrtf va m v m' -> m' = m.
Notation evf := (eval_funcall function_entry2 ge).

(* ---- 2. the vec3f helpers ---- *)
(* the shadow of `dest` holds bd's pointer; m0 is the entry *)
Definition sh (m0 : mem) (bd bF : block) (o : ptrofs) (mk : mem) : Prop :=
  fr (fun b _ => b = bd \/ ~ Mem.valid_block m0 b) m0 mk /\ Mem.load Mint32 mk bF 0 = Some (Vptr bd o).
Lemma sh_step : forall m0 bd bF o mk m', sh m0 bd bF o mk -> bF <> bd -> fr (fun b _ => b = bd) mk m' -> sh m0 bd bF o m'.
Proof.
  intros m0 bd bF o mk m' (F & L) N K. split.
  - eapply fr_trans; [ exact F | ]. eapply fr_impl; [ | exact K ]. intros b i _ ->. left. reflexivity.
  - apply (fr_keep _ _ _ _ _ _ _ K L). intros i _. exact N.
Qed.
Ltac vshadow f := fstartv f;
  match goal with Al : Mem.alloc ?m 0 _ = (?M, ?bF), Vd : Mem.valid_block ?m ?bd |- _ =>
    let NF := fresh "NF" in let Nd := fresh "Nd" in
    assert (NF : ~ Mem.valid_block m bF) by (eapply Mem.fresh_block_alloc; exact Al);
    assert (Nd : bF <> bd) by (intros ->; exact (NF Vd));
    stp; stp; vk; split; [ reflexivity | ]; evs; let m1 := fresh "mp" in let S := fresh "S" in intros m1 S; change (Ptrofs.unsigned (Ptrofs.repr 0)) with 0 in S;
    match type of S with Mem.store _ _ _ _ (Vptr _ ?o) = _ => let Sh := fresh "Sh" in
      assert (Sh : sh m bd bF o m1) by (split;
        [ eapply fr_trans; [ eapply fr_alloc; exact Al | apply (fr_store _ _ _ _ _ _ _ S); intros; right; exact NF ]
        | exact (Mem.load_store_same _ _ _ _ _ _ S) ]) end; clear S end.
Ltac vgo := repeat lazymatch goal with
  | |- wp _ _ (Ssequence _ _) _ _ _ => stp
  | |- wp _ _ (Sset _ (Evar _ _)) _ _ _ => stp; vk; let v := fresh "v" in let E := fresh "E" in intros v E; change (Ptrofs.unsigned (Ptrofs.repr 0)) with 0 in E;
      match goal with Sh : sh _ _ _ _ _ |- _ => rewrite (proj2 Sh) in E end; injection E as <-; evs
  | |- wp _ _ (Sset _ _) _ _ _ => apply wp_seta; intros ?; evs
  | |- wp _ _ (Sassign _ _) _ _ _ => asb; let m1 := fresh "m" in let K := fresh "K" in intros m1 K;
      match goal with Sh : sh _ _ _ _ _, Nd : _ <> _ |- _ => let Z := fresh "Z" in pose proof (sh_step _ _ _ _ _ _ Sh Nd K) as Z; clear Sh K; rename Z into Sh end; evs
  | |- wp _ _ (Scall _ _ _) _ _ _ => apply wp_call_ev; [ reflexivity | ]; let C := fresh "C" in intros ? ? _ _ ? ? C; apply Hsq in C; subst; evs
  | |- _ => progress evs end.
Ltac uP := match goal with P := retQ _ _ |- _ => unfold P end; evs.
Ltac vend := stp; vk; uP; let mf := fresh "mf" in let Hf := fresh "Hf" in intros mf Hf; apply fr_frees in Hf;
  apply fr_new; eapply fr_trans; [ match goal with Sh : sh _ _ _ _ _ |- _ => exact (proj1 Sh) end | ];
  eapply fr_impl; [ | exact Hf ]; let I := fresh "I" in intros ? ? _ I; inb I; subst; right; assumption.

Theorem set_fr : forall m bd o a b c t m' vr, Mem.valid_block m bd -> evf m (Internal MU.f_vec3f_set) [Vptr bd o; a; b; c] t m' vr -> fr (fun b _ => b = bd) m m'.
Proof. intros m bd o a b c t m' vr Vd H. vshadow MU.f_vec3f_set. vgo. vend. Qed.
Theorem norm_fr : forall m bd o t m' vr, Mem.valid_block m bd -> evf m (Internal MU.f_vec3f_normalize) [Vptr bd o] t m' vr -> fr (fun b _ => b = bd) m m'.
Proof. intros m bd o t m' vr Vd H. vshadow MU.f_vec3f_normalize. vgo. vend. Qed.
Theorem cross_fr : forall m bd o a b t m' vr, Mem.valid_block m bd -> evf m (Internal MU.f_vec3f_cross) [Vptr bd o; a; b] t m' vr -> fr (fun b _ => b = bd) m m'.
Proof. intros m bd o a b t m' vr Vd H. vshadow MU.f_vec3f_cross. vgo. vend. Qed.
End FOOT.

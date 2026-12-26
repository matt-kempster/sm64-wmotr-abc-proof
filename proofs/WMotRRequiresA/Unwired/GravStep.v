(* ======================================================================= *)
(* GravStep.v -- apply_gravity and apply_vertical_wind in ACT_SPAWN_NO_SPIN_ *)
(* AIRBORNE write only vel[1] of Mario's state (and, with a wing cap, the    *)
(* body state's block).                                                     *)
(*   grav_fr, wind_fr                                                       *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require mario mario_step.
From SM64.Proofs Require Import MarioModel.MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import TerrainSound.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfVerts.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import CopyHold SpawnStay StepCalls.
Import ListNotations.
Module MS := mario_step.
Local Open Scope Z_scope.

(* a store through a pointer temp to a struct: it stays in that block *)
Lemma put_blk : forall ge e x ty0 sn at_ f ty a2 (Q : post) L m bb o, fnd L x = Some (Vptr bb o) ->
  (forall m', fr (fun b _ => b = bb) m m' -> Q Out_normal L m') ->
  wp ge e (Sassign (Efield (Ederef (Etempvar x ty0) (Tstruct sn at_)) f ty) a2) Q L m.
Proof.
  intros ge e x ty0 sn at_ f ty a2 Q L m bb o T H le t le' m' out A X. inv X. exists L. split; [ exact A | ]. apply H.
  assert (B : loc = bb).
  { match goal with K : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv K end;
      (match goal with K : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv K end;
       match goal with K : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv K end;
       match goal with K : deref_loc _ _ _ _ _ _ |- _ => inv K end; try match goal with K : access_mode _ = _ |- _ => discriminate K end;
       match goal with K : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv K end;
       [ match goal with K : le' ! x = Some _ |- _ => rewrite (A _ _ T) in K; injection K as <- _; reflexivity end
       | match goal with K : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv K end ]). }
  subst loc. match goal with K : assign_loc _ _ _ _ _ _ _ _ |- _ => apply BodyFrame.al_gen in K as (U & N & _) end.
  split; [ rewrite N; apply Ple_refl | ]. eapply Mem.unchanged_on_implies; [ exact U | ]. intros b i (_ & K) _. exact K.
Qed.

Section G.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Hcm : forall id co, (prog_comp_env mario.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (bm bb : block) (ob : ptrofs).
Hypothesis Nbb : bb <> bm.
Notation evf := (eval_funcall function_entry2 ge).
Definition FG : reg := fun b i => b = bm /\ 76 <= i < 80 \/ b = bb.

Ltac gt d := fgt ge Hcm bm MS._m d.
Ltac pte d0 i := fpte ge Hcenv Hcm bm MS._m d0 i.

Lemma ssg_nc : nc_chk (fn_body MS.f_should_strengthen_gravity_for_jump_ascent) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ssg_same : forall m vargs t m' vr, evf m (Internal MS.f_should_strengthen_gravity_for_jump_ascent) vargs t m' vr -> m' = m.
Proof using.
  intros m vargs t m' vr H. inv H.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [MS.f_should_strengthen_gravity_for_jump_ascent fn_vars] in Ha; inv Ha end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => pose proof (nc_walk _ _ _ _ _ _ _ _ _ Hx ssg_nc) as -> end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; injection Hf as <- end. reflexivity.
Qed.
Hypothesis Rss : resolves_to ge MS._should_strengthen_gravity_for_jump_ascent MS.f_should_strengthen_gravity_for_jump_ascent.
Lemma Rss' : forall b fd, Genv.find_symbol ge MS._should_strengthen_gravity_for_jump_ascent = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
  fd = Internal MS.f_should_strengthen_gravity_for_jump_ascent.
Proof using Rss. intros b fd S F. rewrite Genv.find_funct_find_funct_ptr in F. exact (Rss _ _ S F). Qed.

Variable m : mem.
Hypothesis La : Mem.load Mint32 m bm 12 = Some (Vint (Int.repr 6450)).
Hypothesis Lb : Mem.load Mint32 m bm 152 = Some (Vptr bb ob).

Ltac g1 := lazymatch goal with
  | |- wp _ _ (Sset _ (Efield _ MS._action _)) _ _ _ => gt 12; gkn
  | |- wp _ _ (Sset _ (Efield _ MS._marioBodyState _)) _ _ _ => gt 152; gkn
  | |- wp _ _ (Sset _ (Efield _ _ _)) _ _ _ => apply wp_seta; intros ?; evs
  | |- wp _ _ (Sset _ (Ederef _ _)) _ _ _ => apply wp_seta; intros ?; evs
  | |- wp _ _ (Sassign (Efield _ MS._wingFlutter _) _) _ _ _ => eapply put_blk; [ reflexivity | ]; let mw := fresh "mw" in let Fw := fresh "Fw" in intros mw Fw
  | |- wp _ _ (Sassign _ _) _ _ _ => pte 72 1; evs
  | |- wp _ _ (Scall _ _ _) _ _ _ => fail
  | |- wp _ _ _ _ _ _ => stp; ck
  | |- _ => any1
  end.
Ltac frg := repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end;
  repeat (eapply fr_trans; [ first [ eapply fr_store; [ eassumption | cbn [size_chunk]; intros ? ? ]
     | match goal with K : fr _ _ _ |- _ => eapply fr_impl; [ | exact K ]; intros ? ? _ -> end ] | ]);
  [ .. | apply fr_refl ]; first [ right; reflexivity | left; split; [ reflexivity | cbn [size_chunk] in *; lia ] ].

Theorem wind_fr : forall t m' vr, evf m (Internal MS.f_apply_vertical_wind) [Vptr bm (Ptrofs.repr 0)] t m' vr -> fr FG m m'.
Proof using All.
  intros t m' vr H. fstart MS.f_apply_vertical_wind. repeat g1; unfold Post; evs; frg.
Qed.
Theorem grav_fr : forall t m' vr, evf m (Internal MS.f_apply_gravity) [Vptr bm (Ptrofs.repr 0)] t m' vr -> fr FG m m'.
Proof using All.
  intros t m' vr H. fstart MS.f_apply_gravity. repeat g1.
  stp. callee Rss' m1 EV. apply ssg_same in EV. subst m1.
  repeat g1; unfold Post; evs; frg.
Qed.
End G.

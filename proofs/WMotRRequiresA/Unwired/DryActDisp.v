(* DryActDisp.v -- one run of a dispatcher mario_execute_*_action keeps PfDry.dry (disp_keeps): DryTop.kcall's facts, st2 at the call and a good floorHeight at the end. *)
(* The prologue keeps the frame world, so the switch meets an action of R_noA (pro_*); then DryAct.disp_dry, for the body cut to that arm. *)
(* The submerged dispatcher is not entered: no action of R_noA is in its group. *)
From Coq Require Import ZArith Lia List Bool Relations.
From compcert Require Import Coqlib Maps Integers Floats Values AST Events Ctypes Ctypesdefs Cop Clight ClightBigstep Memory Globalenvs Linking.
From SM64.Generated Require level_update mario interaction mario_step mario_actions_airborne mario_actions_moving mario_actions_stationary mario_actions_cutscene mario_actions_automatic mario_actions_object.
From SM64.Proofs Require Import ActionValue ActionValueFrame RealFrameValue RealFrameLinked AGates SymbolicLinking LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked.
From SM64.Proofs Require OsDmaFloor.
From SM64.Proofs Require Import AirborneSurface MovingSurface StationarySurface CutsceneSurface AutomaticSurface ObjectSurface.
From SM64.Proofs.WMotRRequiresA Require Import HeightInvariant HeightMoveCatalog WMotRWorld NoAActions FrameCalls FrameSplit AirSplit AutoSplit FfWorld.
From SM64.Proofs.WMotRRequiresA Require AudioInv FpuFloor ExtInert MarioFoot FrameRun ProRows NaSplit MovSplit StatSplit MovLeaves StatLeaves MvCan StCan StaCan.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.DryActCk Unwired.DryActSound Unwired.DryActOne Unwired.DryActRed.
From SM64.Proofs.WMotRRequiresA Require Unwired.PfDry Unwired.DryInt Unwired.DryAct Unwired.DryActIn Unwired.DryActLeaf Unwired.DryActSpawn.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Notation G := (lp_ge lp).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Sbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Hypothesis Hls : AudioInv.ls_frame_ai lp.
Hypothesis Hdma : OsDmaFloor.os_dma_floor.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsqf : ExtInert.sqrtf_float.
Notation MWF := (MWF_real lp bm bc oc0 SafeB).
Notation evf := (eval_funcall function_entry2 G).
Notation xs := (exec_stmt function_entry2 G empty_env).
Notation FSc := (FS lp bm MWF).
Notation VM := (Vptr bm Ptrofs.zero).
Lemma Hnoa : forall m, MWF m -> NoA_real bm m.
Proof. intros m HM. exact (mwf_real_ctl lp bm bc oc0 SafeB m HM). Qed.

(* at each point of the prologue *)
Definition J (c0 : MarioFoot.start) (le : temp_env) (m : mem) : Prop := FSc c0 m /\ fresh bm m /\ le ! mario._m = Some VM.
Lemma marg : marg_ok bm [VM].
Proof. split; reflexivity. Qed.
Lemma call1 : forall (pre : mem -> Prop) f c0 le m rt cc o t le' m' out, budget_ok (MarioFoot.st_c c0) -> J c0 le m -> pre m ->
  call_pres lp bm (NoA_real bm) MWF f -> (forall fd, resolves lp f fd -> seg_okR lp bm MWF fd [VM] pre (fun m' _ => fresh bm m')) -> o <> Some mario._m ->
  xs le m (Scall o (Evar f (Tfunction [tyMSp] rt cc)) [Etempvar mario._m tyMSp]) t le' m' out -> J c0 le' m'.
Proof using All.
  intros pre f c0 le m rt cc o t le' m' out Hb ((Hok & Hw & c1 & Hrc & Hmc & K0) & Fr & Hle) P Cp Row No H. inv H.
  match goal with Hc : classify_fun _ = _ |- _ => cbn in Hc; injection Hc as <- <- <- end.
  match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => destruct (eval_Evar_fun _ _ _ _ _ _ _ _ He) as (b & Hs & ->) end.
  match goal with Hl : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hl end. match goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
  match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply eval_expr_Etempvar_val in He; rewrite Hle in He; injection He as <- end.
  match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => unfold tyMSp, tptr, sem_cast in Hc; cbn in Hc; injection Hc as <- end.
  match goal with Hf : eval_funcall _ _ _ ?fd _ _ _ _, Hff : Genv.find_funct _ _ = Some ?fd |- _ => rename Hf into Hev; pose proof (ex_intro _ b (conj Hs Hff) : resolves lp f fd) as R end.
  destruct Hok as (Hv & Hnt & HM). destruct (Cp _ _ _ _ _ _ Hev R marg (Hnoa m HM) HM Hv Hnt) as (Hv' & Hnt' & HM' & _).
  pose proof (chain_keeps_budget wmotr_floor wmotr_gap_proved wmotr_pole wmotr_poles_proved wmotr_cannon wmotr_cannons_proved _ c1 Hb Hmc) as Hb1.
  destruct (Row _ R m _ _ _ c1 (conj Hv (conj Hnt HM)) Hw P (conj Hv' (conj Hnt' HM')) Hrc Hb1 Hev) as (K & Hw' & (c2 & Hrc2 & Hmc2) & Fr').
  split; [ | split; [ exact Fr' | destruct o as [ x | ]; [ cbn [set_opttemp]; rewrite PTree.gso by congruence; exact Hle | exact Hle ] ] ].
  refine (conj (conj Hv' (conj Hnt' HM')) (conj Hw' (ex_intro _ c2 (conj Hrc2 (conj _ (MarioFoot.MF_trans _ _ _ _ _ K0 (MarioFoot.mf_mono _ _ _ _ _ _ (False_ind _) K))))))).
  exact (rt_trans _ _ _ _ _ Hmc Hmc2).
Qed.
(* `if (t) return 1;' falls through *)
Lemma ret1 : forall le m x ty e t le' m', xs le m (Sifthenelse (Etempvar x ty) (Sreturn e) Sskip) t le' m' Out_normal -> le' = le /\ m' = m.
Proof. intros le m x ty e t le' m' X. inv X. destruct b; match goal with W : xs _ _ _ _ _ _ _ |- _ => inv W end. auto. Qed.
Lemma seqn : forall le m a b t le' m', xs le m (Ssequence a b) t le' m' Out_normal -> exists t1 le1 m1 t2, xs le m a t1 le1 m1 Out_normal /\ xs le1 m1 b t2 le' m' Out_normal.
Proof. intros le m a b t le' m' X. inv X; [ | congruence ]. do 4 eexists. eauto. Qed.
(* what the switch reads *)
Lemma act_in : forall le m v, le ! mario._m = Some VM -> action_sat R_noA m bm ->
  eval_expr G empty_env le m (Efield (Ederef (Etempvar mario._m tyMSp) (Tstruct mario._MarioState noattr)) mario._action tuint) (Vint v) -> In (Int.unsigned v) R_noA_list.
Proof using H12. intros le m v Hle A E. exact (A v (proj2 (air_action_load lp (linked12_LO_mario lp H12) bm le m VM _ Hle marg E))). Qed.
Lemma act_J : forall c0 le m v, J c0 le m -> eval_expr G empty_env le m (Efield (Ederef (Etempvar mario._m tyMSp) (Tstruct mario._MarioState noattr)) mario._action tuint) (Vint v) -> In (Int.unsigned v) R_noA_list.
Proof using H12. intros c0 le m v ((_ & (A & _) & _) & _ & L) E. exact (act_in le m v L A E). Qed.
End S.

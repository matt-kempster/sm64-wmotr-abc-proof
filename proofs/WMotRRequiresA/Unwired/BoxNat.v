(* ======================================================================= *)
(* BoxNat.v -- the exclamation box's loop native gives what BoxHold asks     *)
(* (NP), from its actions' runs.                                             *)
(*   nosto      a body of reads leaves the memory as it was                  *)
(*   act0_run, act5_run   actions 0 and 5: two cells, and the next action    *)
(*   RR         what a stretch of the native keeps (transitive); wn_rr: any  *)
(*              frame inside the slot and the surface lists                  *)
(*   nat_ok     BoxHold's Nat; actions 1 and 4 (the spawns) are premises     *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_helpers camera behavior_actions save_file.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjRing ObjAlloc ObjCreate ObjMake.
From SM64.Proofs.WMotRRequiresA Require RenderAnim UnloadObj LsContract ObjLoop BhvStep FpuFloor FpuValue Tabs TabDef SndXc WMotRLevel.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLeaves Unwired.SurfFloat Unwired.SurfXf Unwired.SurfVerts Unwired.SurfTov Unwired.SurfRead Unwired.SurfObj Unwired.SurfLocm.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidStep LidReal LidView OtherKeep SlotUpd BoxUpd BoxAct2 BoxLoad BoxLoop BoxHold.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidPlace LidUpd LidMove LidSurf.
Import ListNotations.
Local Open Scope Z_scope.

(* ---- 1. bodies of reads ---- *)
Fixpoint rdo (s : statement) : bool := match s with
  | Sskip | Sset _ _ | Sreturn _ => true
  | Ssequence a b | Sifthenelse _ a b => rdo a && rdo b
  | _ => false end.
Lemma rdo_st : forall ge e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> rdo s = true -> m' = m.
Proof.
  intros ge e le m s t le' m' out H. induction H; intros R; cbn [rdo] in R; try discriminate R; try reflexivity.
  - apply andb_prop in R as (R1 & R2). rewrite (IHexec_stmt2 R2). exact (IHexec_stmt1 R1).
  - apply andb_prop in R as (R1 & _). exact (IHexec_stmt R1).
  - apply andb_prop in R as (R1 & R2). apply IHexec_stmt. destruct b; assumption.
Qed.
Lemma nosto : forall ge f m t m' vr, fn_params f = [] -> fn_vars f = [] -> rdo (fn_body f) = true ->
  eval_funcall function_entry2 ge m (Internal f) [] t m' vr -> m' = m.
Proof.
  intros ge f m t m' vr P V R H. destruct (ObjAlloc.fcall_inv0 ge f m _ t m' vr V H) as (le & le' & out & _ & X & _). exact (rdo_st _ _ _ _ _ _ _ _ _ X R).
Qed.

(* ---- 2. actions 0 and 5 ---- *)
Notation P05 := (fun d : Z => 240 <= d < 244 \/ 332 <= d < 336).
(* g2, and both sides of a known condition *)
Ltac ifs := match goal with |- if ?c then _ else _ => destruct c end.
Ltac g4 := repeat (g2; try ifs).
Section B.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob bco : block) (oo : Z).
Hypothesis Sco : Genv.find_symbol ge OH._gCurrentObject = Some bco.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis Nco : bco <> Ob.
Hypothesis Fsf : is_fn ge BA._save_file_get_flags save_file.f_save_file_get_flags.
Notation RG := (Rg Ob oo).
Lemma sfg_run : forall m t m' vr, eval_funcall function_entry2 ge m (Internal save_file.f_save_file_get_flags) [] t m' vr -> m' = m.
Proof. intros m t m' vr H. exact (nosto ge save_file.f_save_file_get_flags _ _ _ _ eq_refl eq_refl eq_refl H). Qed.
Theorem act5_run : forall m t0 t m' vr, at_lid Ob bco oo m 5 t -> eval_funcall function_entry2 ge m (Internal BA.f_exclamation_box_act_5) [] t0 m' vr ->
  fr (RG P05) m m' /\ exists a', (a' = 5 \/ a' = 2) /\ Mem.load Mint32 m' Ob (oo + 332) = Some (Vint (Int.repr a')).
Proof.
  intros m t0 t m' vr (Lc & La & Lt) H. pose proof (fr_refl (RG P05) m) as F. assert (Sco' : Genv.find_symbol ge BA._gCurrentObject = Some bco) by exact Sco.
  fstart BA.f_exclamation_box_act_5. g4.
  all: match goal with |- wp _ _ _ _ _ _ => fail 1 | |- ?g => idtac end.
  all: unfold Post; evs; (split; [ assumption | ]); first [ exists 2; split; [ right; reflexivity | kept ] | exists 5; split; [ left; reflexivity | kept ] ].
Qed.
Theorem act0_run : forall m t0 t m' vr, at_lid Ob bco oo m 0 t -> eval_funcall function_entry2 ge m (Internal BA.f_exclamation_box_act_0) [] t0 m' vr ->
  fr (RG P05) m m' /\ exists a', (a' = 1 \/ a' = 2) /\ Mem.load Mint32 m' Ob (oo + 332) = Some (Vint (Int.repr a')).
Proof.
  intros m t0 t m' vr (Lc & La & Lt) H. pose proof (fr_refl (RG P05) m) as F. assert (Sco' : Genv.find_symbol ge BA._gCurrentObject = Some bco) by exact Sco.
  fstart BA.f_exclamation_box_act_0. g4.
  all: try (callee Fsf mx EVx; apply sfg_run in EVx; subst mx; evs; g4).
  all: match goal with |- wp _ _ _ _ _ _ => fail 1 | |- ?g => idtac end.
  all: unfold Post; evs; (split; [ assumption | ]); first [ exists 2; split; [ right; reflexivity | kept ] | exists 1; split; [ left; reflexivity | kept ] ].
Qed.
End B.

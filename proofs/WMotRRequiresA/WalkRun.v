(* WalkRun.v -- the walking 1-Up's natives (mushroom_1up.inc.c), run over any W that keeps the slot current and is kept by their stores. *)
From Coq Require Import ZArith Reals Lra Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors math_util.
From SM64.Proofs Require Import MarioModel.MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorHeight FpuValue HeightFloatSteps.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfVerts.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlat WallOff HoldMore CopyHold WallStay SpawnStay StepCalls BuddyRange BuddyFeet.
From SM64.Proofs.WMotRRequiresA Require MoveStep BuddyCalls.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Module OB := SM64.Generated.obj_behaviors.
Local Notation F32 := (Binary.is_finite 24 128).
Section RUN.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Notation evf := (eval_funcall function_entry2 ge).
Variables (pool bco : block) (oo : Z).
Hypothesis Hco : Genv.find_symbol ge OB._gCurrentObject = Some bco.
Hypothesis O1 : 0 <= oo.
Hypothesis O2 : oo + 608 <= 4294967295.
Variable W : mem -> Prop.
Hypothesis Wcu : forall m, W m -> Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo)).
(* the integer cells: oIntangibleTimer, oMoveAnglePitch, oAngleVelPitch, oAction *)
Hypothesis Wi : forall m a i m', W m -> In a [156; 196; 276; 332] -> Mem.store Mint32 m pool (oo + a) (Vint i) = Some m' -> W m'.
(* the finite cells: oVelY, oForwardVel, oGravity, oFriction, oBuoyancy *)
Hypothesis Wf : forall m a f m', W m -> In a [176; 184; 228; 368; 372] -> F32 f = true -> Mem.store Mfloat32 m pool (oo + a) (Vsingle f) = Some m' -> W m'.
Ltac sq := repeat (apply wp_seq; evs).
(* read gCurrentObject; store a computed value in one of its cells *)
Ltac cu H := let Lc := fresh "Lc" in pose proof (Wcu _ H) as Lc; sq; stp; vk; gl; evs; ldk; evs; clear Lc; sq.
Ltac put := stp; cpos; ofsg; stm.
Ltac val1 := let v := fresh "v" in let E := fresh "E" in intros v E; cbn in E; injection E as <-; evs.
Ltac at_ a S := match type of S with Mem.store _ _ _ ?z _ = _ => replace z with (oo + a) in S by lia end.

Theorem ini_run : forall m t m' vr, W m -> evf m (Internal OB.f_bhv_1up_common_init) [] t m' vr -> W m'.
Proof using All.
  intros m t m' vr H0 H. fstart OB.f_bhv_1up_common_init.
  cu H0. put. val1. intros m1 S. at_ 196 S. apply Wi in S; [ | exact H0 | cbn [In]; auto ]. rename S into H1. evs.
  cu H1. put. val1. intros m2 S. at_ 228 S. apply Wf in S; [ | exact H1 | cbn [In]; auto | reflexivity ]. rename S into H2. evs.
  cu H2. put. val1. intros m3 S. at_ 368 S. apply Wf in S; [ | exact H2 | cbn [In]; auto | reflexivity ]. rename S into H3. evs.
  cu H3. put. val1. intros m4 S. at_ 372 S. apply Wf in S; [ | exact H3 | cbn [In]; auto 6 | reflexivity ]. unfold Post. evs. exact S.
Qed.
End RUN.

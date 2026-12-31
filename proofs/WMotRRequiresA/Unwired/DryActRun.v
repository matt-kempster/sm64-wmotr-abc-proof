(* DryActRun.v -- one run of a handler of R_noA keeps PfDry.dry, from the frame's facts at its call; no hypothesis of DryAct is left. *)
From Coq Require Import ZArith List Bool.
From compcert Require Import Coqlib Integers Values AST Events Ctypes Clight ClightBigstep Memory Globalenvs.
From SM64.Generated Require level_update mario interaction.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal.
From SM64.Proofs Require OsDmaFloor.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FrameSplit FfWorld.
From SM64.Proofs.WMotRRequiresA Require AudioInv FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.DryActCk Unwired.DryActSound Unwired.DryActOne.
From SM64.Proofs.WMotRRequiresA Require Unwired.PfDry Unwired.DryInt Unwired.DryAct Unwired.DryActIn Unwired.DryActLeaf Unwired.DryActSpawn.
Local Open Scope Z_scope.
Set Default Timeout 120.
Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Notation G := (lp_ge lp).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Sbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hls : AudioInv.ls_frame_ai lp.
Hypothesis Hdma : OsDmaFloor.os_dma_floor.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Theorem handler_keeps : forall h, In h DryProbe.HS -> forall fd m t m' vr, resolves lp h fd -> eval_funcall function_entry2 G m fd (Vptr bm Ptrofs.zero :: nil) t m' vr ->
  MWF_real lp bm bc oc0 SafeB m -> fworld lp bm m -> DryActIn.st2 lp bm m -> inputs_ok bm m -> DryActOne.Good bm m' -> PfDry.dry bm m -> PfDry.dry bm m'.
Proof using All.
  intros h Hh fd m t m' vr R Ev HM FW ST IN Gm D.
  destruct (DryInt.sym_ex lp H12 _ DryInt.sy1) as (gb & Sgb). destruct (DryInt.sym_ex lp H12 _ DryInt.sy2) as (ab & Sab).
  destruct (DryInt.sym_ex lp H12 _ DryInt.sy3) as (tb & Stb). destruct (DryInt.sym_ex lp H12 _ DryActIn.sy_rb) as (rb & Srb).
  assert (HQ : forall b, SafeB b -> ~ QB lp b) by (intros b; exact (mwf_real_aud_safe lp bm bc oc0 SafeB m b HM)).
  assert (X : exists yx, Xok G SafeB rb yx /\ Iv lp bm gb ab tb rb yx SafeB 4448 (KA bm rb) m) by (eapply DryActIn.iv_start; eassumption). destruct X as (yx & Xo & I0).
  assert (I1 : Iv lp bm gb ab tb rb yx SafeB 4448 (KA bm rb) m').
  { refine (DryAct.handler_dry lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Xo Hsyms HQ _ _ h Hh fd _ m t m' vr R Ev eq_refl I0 Gm).
    - exact (DryActLeaf.leaves_ok lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Xo Hsyms HQ Hls Hsq Hdma).
    - exact (DryActSpawn.spawn_fg lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Xo Hsyms HQ). }
  destruct I1 as (_ & _ & (v & L & p & -> & Z0) & ((i & Li & Ni) & _) & _). split; [ exists p; exact (conj L Z0) | exists i; exact (conj Li Ni) ].
Qed.
End S.

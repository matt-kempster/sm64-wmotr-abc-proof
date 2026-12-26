(* NodeTyStart (GOAL 2, toward ObjStep.ter_ctr_row; Unwired): node24, "the    *)
(* graph node type of every pool slot is 24 (GRAPH_NODE_TYPE_OBJECT)", holds   *)
(* at the real start state and after the one real frame run from it           *)
(* (CollPinStart's states).  Approved clause for the coming rebuild:           *)
(* clear_objects sets it, no walked store reaches bytes 0-1.                  *)
From Coq Require Import String List ZArith Lia Bool.
From compcert Require Import Coqlib Maps Integers Floats Values AST Memory Globalenvs
  Ctypes Clight ClightBigstep.
From SM64.Proofs Require Import Interp.ClightInterp Interp.LinkGenv Interp.MemBuild
  Interp.InitMemC Interp.InterpFrame.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorExec WMotREntry EntryWarp TerrainRun StartTerrain AudioBoot.
From SM64.Proofs.NoAImpliesNoFly Require BootRun.
From SM64.Generated Require object_list_processor.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.TabsStart Unwired.NodeTy Unwired.CollPinStart.
Import ListNotations.
Local Open Scope Z_scope.

Definition node_chk : option genv -> option (AST.program (Ctypes.fundef function) type) -> bool :=
  coll_run false (fun ge pool m m4 => node24_b pool m && node24_b pool m4).

Local Opaque FUEL.
Lemma node_start_of : node_chk ge12 ast12 = true -> forall lp, linked12 lp -> forall m0, Genv.init_mem lp = Some m0 ->
  exists pool m m4, Genv.find_symbol (lp_ge lp) object_list_processor._gObjectPool = Some pool
    /\ aud_wit (lp_ge lp) m0 = Some m /\ (BootRun.world_ok (lp_ge lp) -> frame_to (lp_ge lp) m m4)
    /\ node24 pool m /\ node24 pool m4.
Proof.
  intros W lp H12 m0 Hinit. change (lp_ge lp) with (globalenv lp). unfold node_chk, coll_run in W.
  rewrite (ge12_ok lp H12), (ast12_ok lp H12) in W. rewrite (init_mem_c _ _ Hinit) in W.
  destruct (Genv.find_symbol _ object_list_processor._gObjectPool) as [pool|] eqn:Ep; [ | discriminate W ].
  destruct (aud_wit (globalenv lp) m0) as [m|] eqn:Ew; [ | discriminate W ].
  destruct (frame_end _ _ m) as [m4|] eqn:Ef; [ | discriminate W ].
  apply andb_prop in W as [W1 W2].
  exists pool, m, m4. split; [ reflexivity | ]. split; [ reflexivity | ].
  split; [ exact (proj2 (frame_end_real (globalenv lp) m m4 Ef)) | ].
  split; [ exact (node24_b_sound _ _ W1) | exact (node24_b_sound _ _ W2) ].
Qed.

Local Transparent FUEL.
Lemma node_chk_true : node_chk ge12 ast12 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Theorem node_start : forall lp, linked12 lp -> forall m0, Genv.init_mem lp = Some m0 ->
  exists pool m m4, Genv.find_symbol (lp_ge lp) object_list_processor._gObjectPool = Some pool
    /\ aud_wit (lp_ge lp) m0 = Some m /\ (BootRun.world_ok (lp_ge lp) -> frame_to (lp_ge lp) m m4)
    /\ node24 pool m /\ node24 pool m4.
Proof. exact (node_start_of node_chk_true). Qed.

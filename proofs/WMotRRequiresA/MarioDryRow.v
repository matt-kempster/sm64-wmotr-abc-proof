(* MarioDryRow.v -- the statement about Mario's own update that MarioTurnW needs (a theorem: DryRow.mario_dry_ok): *)
(*   mario_dry     the number execute_mario_action returns, called in his own update, asks for no water particle: none of the bits 32, 64, 256, 4096 *)
(* MarioTurnW.turns_nt_of proves TurnRow.turns_nt from it: the other non-terrain turn scripts (done_turns) have theorems. *)
From Coq Require Import ZArith List.
From compcert Require Import Coqlib Integers Values AST Ctypes Clight ClightBigstep Memory Globalenvs.
From SM64.Generated Require object_list_processor behavior_script behavior_data surface_load mario.
From SM64.Proofs Require Import RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ClearKeep NonTerWalk ObjLists TurnTab TurnRow EmaTurn MarioEnd.
Import ListNotations.
Local Open Scope Z_scope.

(* bhvBubbleParticleSpawner, bhvWaterSplash, bhvShallowWaterWave, bhvShallowWaterSplash: the rows of sParticleTypes whose script is no NativeSpawn.kidc *)
Definition WAT : Z := 32 + 64 + 256 + 4096.
(* the turn scripts whose whole update MarioTurnW.turns_nt_of takes from a theorem *)
Definition done_turns : list ident := [ behavior_data._bhvMario; ObjWorld.WSPL; ObjWorld.TEXTS; ObjWorld.H1SP; behavior_data._bhv1UpWalking; behavior_data._bhvHidden1UpInPole; behavior_data._bhvWingCap ].
Section S.
Variable lp : Clight.program.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Notation G := (lp_ge lp).
Definition PFB (pool la fl gol gmo bco bcc bnp : block) : Prop := forall PB no so k0 rs m0 m vs t m' vr,
  MarioEnd.CALL lp bm bc oc0 SafeB pool la fl gol gmo bco bcc bnp (EmaTurn.part_bd G) PB no so k0 rs m0 m ->
  eval_funcall function_entry2 G m (Internal mario.f_execute_mario_action) vs t m' vr ->
  exists p, vr = Vint p /\ Int.and p (Int.repr WAT) = Int.zero.
Definition mario_dry : Prop := forall pool la fl gol gmo bco bcc bnp,
  Genv.find_symbol G object_list_processor._gObjectPool = Some pool -> Genv.find_symbol G object_list_processor._gObjectListArray = Some la -> Genv.find_symbol G object_list_processor._gFreeObjectList = Some fl ->
  Genv.find_symbol G object_list_processor._gObjectLists = Some gol -> Genv.find_symbol G object_list_processor._gMarioObject = Some gmo -> Genv.find_symbol G object_list_processor._gCurrentObject = Some bco ->
  Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc -> Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp ->
  PFB pool la fl gol gmo bco bcc bnp.
End S.

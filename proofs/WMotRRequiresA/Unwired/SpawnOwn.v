(* SpawnOwn.v (unwired: SlotGfx.SG through the natives that spawn) -- the running slot's children, sharedChild and prevObj through *)
(* LinkWalk's table of spawning natives: SpawnWalk's walk at W = WD.                                                              *)
(*   dtab      the bodies of ltab that pass; dtab_lost: the others                                                                *)
(*   own_kept  what a call of one leaves alone: those cells of the running slot, and children and sharedChild of a tracked slot   *)
(* Not here: the fresh slot (SpawnShc.origin_shc), a slot of list 12 that is neither, and Mario's prevObj (SpawnWalk.Dq leaves it *)
(* out of a tracked slot's cells, for the flame's native).                                                                        *)
From Coq Require Import ZArith List Lia Bool String.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory Globalenvs Ctypes Ctypesdefs Clight ClightBigstep.
From SM64.Generated Require object_list_processor area.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjWalk ObjSelf ObjFrame ObjSpawn TabDef LinkWalk SpawnWalk SpawnHold.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 300.
Definition WD : list (Z * Z) := [(16, 24); (108, 112)].
Lemma WD_ok : forallb (fun r => ((16 <=? fst r) && (snd r <=? 96)) || ((104 <=? fst r) && (snd r <=? 608))) WD = true. Proof. reflexivity. Qed.
Fixpoint shr (n : nat) (T : list (ident * nat * list ak)) : list (ident * nat * list ak) := match n with O => T | S n => shr n (filter (w_ent_ok WD (tof T)) T) end.
Definition dtab : list (ident * nat * list ak) := Eval vm_compute in shr 12 ltab.
Lemma dtab_ok : forallb (w_ent_ok WD (tof dtab)) dtab = true. Proof. vm_compute. reflexivity. Qed.
Eval vm_compute in (List.length ltab, List.length dtab, map string_of_ident (filter (fun f => negb (existsb (Pos.eqb f) (map (fun c => fst (fst c)) dtab))) (map (fun c => fst (fst c)) ltab))).

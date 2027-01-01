(* SlotGfx.v (unwired) *)
From Coq Require Import ZArith List Lia Bool String.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory Globalenvs Ctypes Ctypesdefs Clight ClightBigstep.
From SM64.Generated Require object_helpers obj_behaviors behavior_script.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjWalk ObjSelf ObjFrame.
From SM64.Proofs.WMotRRequiresA Require BehaviorScripts.
Import ListNotations.
Local Open Scope Z_scope.
(* XBn, and children [16,20) (already in it), sharedChild [20,24), prevObj [108,112) *)
Definition XBd : list (Z * Z) := (20, 24) :: (108, 112) :: XBn.
Definition tab_d : list s_cand := Eval vm_compute in s_rounds (Some allow_n) XBd 40 (filter (fun c => let '(f, _, _) := c in negb (mem_i f no_vals)) s_start).
Lemma tab_d_ok : forallb (s_ent_ok (Some allow_n) XBd (s_tab_of tab_d)) tab_d = true.
Proof. vm_compute. reflexivity. Qed.
Definition nmc (c : s_cand) : ident := let '(f, _, _) := c in f.
Eval vm_compute in (List.length tab_d, map Ctypesdefs.string_of_ident (filter (fun f => negb (existsb (Pos.eqb f) (map nmc tab_d))) (map nmc self_tab_n))).
Eval vm_compute in ("LIVE"%string, List.length BehaviorScripts.wmotr_live_natives, map Ctypesdefs.string_of_ident (filter (fun f => negb (existsb (Pos.eqb f) (map nmc tab_d))) BehaviorScripts.wmotr_live_natives)).

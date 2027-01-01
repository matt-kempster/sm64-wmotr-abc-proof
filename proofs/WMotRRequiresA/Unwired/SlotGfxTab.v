(* SlotGfxTab.v (unwired) -- SlotGfx's table: ObjFrame.self_tab_n walked with a slot's sharedChild and prevObj protected too. *)
From Coq Require Import ZArith List Bool String.
From compcert Require Import Coqlib Maps AST Integers Ctypes Ctypesdefs Clight.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjWalk ObjSelf ObjFrame.
Import ListNotations.
Local Open Scope Z_scope.
(* XBn, and children [16,20) (already in it), sharedChild [20,24), prevObj [108,112) *)
Definition XBd : list (Z * Z) := (20, 24) :: (108, 112) :: XBn.
Definition tab_d : list s_cand := Eval vm_compute in s_rounds (Some allow_n) XBd 40 (filter (fun c => let '(f, _, _) := c in negb (mem_i f no_vals)) s_start).
Lemma tab_d_ok : forallb (s_ent_ok (Some allow_n) XBd (s_tab_of tab_d)) tab_d = true.
Proof. vm_compute. reflexivity. Qed.
Definition nmc (c : s_cand) : ident := let '(f, _, _) := c in f.
Lemma tab_d_lost : (List.length tab_d, map Ctypesdefs.string_of_ident (filter (fun f => negb (existsb (Pos.eqb f) (map nmc tab_d))) (map nmc self_tab_n))) =
  (154%nat, ["cur_obj_set_model"; "bhv_celebration_star_init"; "bhv_spawned_star_init"]%string).
Proof. vm_compute. reflexivity. Qed.


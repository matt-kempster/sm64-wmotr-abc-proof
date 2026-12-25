(* ====================================================================== *)
(* SpWk (GOAL 2): the KbRun walk of act_spawn_no_spin_airborne's first    *)
(* statement, launch_mario_until_land(m, SPAWN_NO_SPIN_LANDING,           *)
(* GENERAL_FALL, 0), on the link.  spA is the generated handler with what *)
(* follows that call, the water test and `return 0`, cut down to the      *)
(* `return 0`; SpRow proves the test false.                               *)
(* vm_cast_no_check: the kernel computes the walk once, at Qed.           *)
(* ====================================================================== *)

From Coq Require Import List.
From compcert Require Import Coqlib AST Integers Ctypes Clight.
From SM64.Generated Require mario_actions_cutscene.
From SM64.Proofs.WMotRRequiresA Require Import KbRun.

Definition spA : function :=
  let f := mario_actions_cutscene.f_act_spawn_no_spin_airborne in
  mkfunction (fn_return f) (fn_callconv f) (fn_params f) (fn_vars f) (fn_temps f)
    (match fn_body f with
     | Ssequence a (Ssequence _ r) => Ssequence a r
     | s => s end).

Lemma spcheck12 : kb_walk 6450 spA = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

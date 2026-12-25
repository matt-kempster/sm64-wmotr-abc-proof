(* ====================================================================== *)
(* MvTa (GOAL 2): the MvRun walk of the real act_turning_around,          *)
(* on the link (perform_ground_step inlined; joins: MvJoin.mergeS).       *)
(* vm_cast_no_check: the kernel computes the walk once, at Qed.           *)
(* ====================================================================== *)

From compcert Require Import Coqlib.
From SM64.Generated Require mario_actions_moving.
From SM64.Proofs.WMotRRequiresA Require Import MvRun MvJoin.

Definition TAN : Z := 1091.   (* ACT_TURNING_AROUND, 0x00000443 *)

Lemma tacheck12 : mv_walk mergeS TAN mario_actions_moving.f_act_turning_around = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

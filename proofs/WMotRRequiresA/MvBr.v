(* ====================================================================== *)
(* MvBr (GOAL 2): the MvRun walk of the real act_braking,                 *)
(* on the link (perform_ground_step inlined; joins: MvJoin.mergeS).       *)
(* vm_cast_no_check: the kernel computes the walk once, at Qed.           *)
(* ====================================================================== *)

From compcert Require Import Coqlib.
From SM64.Generated Require mario_actions_moving.
From SM64.Proofs.WMotRRequiresA Require Import MvRun MvJoin.

Definition BRN : Z := 67109957.   (* ACT_BRAKING, 0x04000445 *)

Lemma brcheck12 : mv_walk mergeS BRN mario_actions_moving.f_act_braking = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

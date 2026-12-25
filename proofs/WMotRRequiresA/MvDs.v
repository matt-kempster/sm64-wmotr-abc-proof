(* ====================================================================== *)
(* MvDs (GOAL 2): the MvRun walk of the real act_dive_slide,              *)
(* on the link (perform_ground_step inlined; joins: MvJoin.mergeS).       *)
(* Its rollouts (B, off a slide floor), its freefall and its stop are all *)
(* reached.                                                               *)
(* vm_cast_no_check: the kernel computes the walk once, at Qed.           *)
(* ====================================================================== *)

From compcert Require Import Coqlib.
From SM64.Generated Require mario_actions_moving.
From SM64.Proofs.WMotRRequiresA Require Import MvRun MvJoin.

Definition DSN : Z := 8914006.   (* ACT_DIVE_SLIDE, 0x00880456 *)

Lemma dscheck12 : mv_walk mergeS DSN mario_actions_moving.f_act_dive_slide = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

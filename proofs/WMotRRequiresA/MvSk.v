(* ====================================================================== *)
(* MvSk (GOAL 2): the MvRun walk of the real act_slide_kick_slide, on the *)
(* link (perform_ground_step inlined).  vm_cast_no_check: the kernel      *)
(* computes the walk once, at Qed.                                        *)
(* ====================================================================== *)

From compcert Require Import Coqlib.
From SM64.Generated Require mario_actions_moving.
From SM64.Proofs.WMotRRequiresA Require Import MvRun.

Definition SKSN : Z := 8389722.   (* ACT_SLIDE_KICK_SLIDE, 0x0080045A *)

Lemma skscheck12 : mv_walk mergeM SKSN mario_actions_moving.f_act_slide_kick_slide = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

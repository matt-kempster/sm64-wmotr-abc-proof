(* ====================================================================== *)
(* MvFl (GOAL 2): the walk of act_freefall_land, its table read            *)
(* (LandTab.fl_fn), on the link (MvQs.mq_walk).                            *)
(* vm_cast_no_check: the kernel computes the walk once, at Qed.            *)
(* ====================================================================== *)

From SM64.Proofs.WMotRRequiresA Require Import MvQs LandTab.
From Coq Require Import ZArith.

Lemma fl_check12 : mq_walk 67110001 fl_fn = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

(* ====================================================================== *)
(* MvFl (GOAL 2): the MvRun walk of act_freefall_land, its table read      *)
(* (LandTab.fl_fn), on the link, joined after each statement.               *)
(* vm_cast_no_check: the kernel computes the walk once, at Qed.            *)
(* ====================================================================== *)

From Coq Require Import List.
From compcert Require Import Coqlib.
From SM64.Generated Require mario_actions_moving.
From SM64.Proofs.WMotRRequiresA Require Import MvRun MvJoin LandTab.
Import ListNotations.

Definition mvfl_list : list wk := [(Some [], mergeS, 67110001, fl_fn)].

Lemma mvfl_check12 : mv_walks mvfl_list = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

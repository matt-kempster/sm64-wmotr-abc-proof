(* ====================================================================== *)
(* MvWk (GOAL 2): the MvRun walks of act_walking                            *)
(* on the link, joined after each statement (SymJoin, MvRun.mv_run true). *)
(* vm_cast_no_check: the kernel computes the walks once, at Qed.          *)
(* ====================================================================== *)

From Coq Require Import List.
From compcert Require Import Coqlib.
From SM64.Generated Require mario_actions_moving.
From SM64.Proofs.WMotRRequiresA Require Import MvRun MvJoin.
Import ListNotations.

Definition mvwk_list : list wk :=
  [(true, mergeS, 67109952, MOV.f_act_walking)].

Lemma mvwk_check12 : mv_walks mvwk_list = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

(* ====================================================================== *)
(* MvKa (GOAL 2): the MvRun walks of the two hard ground knockbacks,       *)
(* on the link, joined after each statement (SymJoin, MvRun.mv_run). *)
(* vm_cast_no_check: the kernel computes the walks once, at Qed.          *)
(* ====================================================================== *)

From Coq Require Import List.
From compcert Require Import Coqlib.
From SM64.Generated Require mario_actions_moving.
From SM64.Proofs.WMotRRequiresA Require Import MvRun MvJoin.
Import ListNotations.

Definition mvka_list : list wk :=
  [(Some mvkbH, mergeS, 132192, MOV.f_act_hard_backward_ground_kb);
   (Some mvkbH, mergeS, 132193, MOV.f_act_hard_forward_ground_kb)].

Lemma mvka_check12 : mv_walks mvka_list = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

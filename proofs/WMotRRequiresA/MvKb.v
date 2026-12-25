(* ====================================================================== *)
(* MvKb (GOAL 2): the MvRun walks of the other knockbacks and ground bonk, *)
(* on the link, joined after each statement (SymJoin, MvRun.mv_run). *)
(* vm_cast_no_check: the kernel computes the walks once, at Qed.          *)
(* ====================================================================== *)

From Coq Require Import List.
From compcert Require Import Coqlib.
From SM64.Generated Require mario_actions_moving.
From SM64.Proofs.WMotRRequiresA Require Import MvRun MvJoin.
Import ListNotations.

Definition mvkb_list : list wk :=
  [(Some mvkbH, mergeS, 132194, MOV.f_act_backward_ground_kb);
   (Some mvkbH, mergeS, 132195, MOV.f_act_forward_ground_kb);
   (Some mvkbH, mergeS, 132198, MOV.f_act_ground_bonk)].

Lemma mvkb_check12 : mv_walks mvkb_list = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

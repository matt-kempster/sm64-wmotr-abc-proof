(* ====================================================================== *)
(* MvSl (GOAL 2): the MvRun walks of the slides and slow moves,             *)
(* on the link, joined after each statement (SymJoin, MvRun.mv_run). *)
(* vm_cast_no_check: the kernel computes the walks once, at Qed.          *)
(* ====================================================================== *)

From Coq Require Import List.
From compcert Require Import Coqlib.
From SM64.Generated Require mario_actions_moving.
From SM64.Proofs.WMotRRequiresA Require Import MvRun MvJoin.
Import ListNotations.

Definition mvsl_list : list wk :=
  [(Some [], mergeS, 1092, MOV.f_act_finish_turning_around);
   (Some [], mergeS, 8389719, MOV.f_act_move_punching);
   (Some [], mergeS, 67109962, MOV.f_act_decelerating);
   (Some [], mergeS, 67142728, MOV.f_act_crawling);
   (Some [], mergeS, 8651858, MOV.f_act_butt_slide);
   (Some [], mergeS, 75531353, MOV.f_act_crouch_slide);
   (Some [], mergeS, 9176147, MOV.f_act_stomach_slide)].

Lemma mvsl_check12 : mv_walks mvsl_list = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

(* ====================================================================== *)
(* MvSl (GOAL 2): the MvRun walks of the slides and slow moves,             *)
(* on the link, joined after each statement (SymJoin, MvRun.mv_run true). *)
(* vm_cast_no_check: the kernel computes the walks once, at Qed.          *)
(* ====================================================================== *)

From Coq Require Import List.
From compcert Require Import Coqlib.
From SM64.Generated Require mario_actions_moving.
From SM64.Proofs.WMotRRequiresA Require Import MvRun MvJoin.
Import ListNotations.

Definition mvsl_list : list wk :=
  [(true, mergeS, 1092, MOV.f_act_finish_turning_around);
   (true, mergeS, 8389719, MOV.f_act_move_punching);
   (true, mergeS, 67109962, MOV.f_act_decelerating);
   (true, mergeS, 67142728, MOV.f_act_crawling);
   (true, mergeS, 8651858, MOV.f_act_butt_slide);
   (true, mergeS, 75531353, MOV.f_act_crouch_slide);
   (true, mergeS, 9176147, MOV.f_act_stomach_slide)].

Lemma mvsl_check12 : mv_walks mvsl_list = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

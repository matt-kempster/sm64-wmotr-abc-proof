(* ====================================================================== *)
(* StWk (GOAL 2): the MvRun walks of the grounded standing, object and    *)
(* cutscene handlers, on the link, joined after each statement of the     *)
(* handler and of the shared helpers stH (MvRun.jhelp).                   *)
(* vm_cast_no_check: the kernel computes the walks once, at Qed.          *)
(* ====================================================================== *)

From Coq Require Import List.
From compcert Require Import Coqlib Maps AST Globalenvs Ctypes Clight Linking.
From SM64.Generated Require mario_step mario_actions_stationary mario_actions_object mario_actions_cutscene.
From SM64.Proofs Require Import MarioModel.LinkedTwelve Interp.LinkGenv.
From SM64.Proofs.WMotRRequiresA Require Import AirXc FfRun MvRun MvJoin.
Import ListNotations.

Module STA := mario_actions_stationary.
Module OBJ := mario_actions_object.
Module CUT := mario_actions_cutscene.

Definition stH : jhelp :=
  [(mario_step._stationary_ground_step, mario_step.f_stationary_ground_step);
   (STA._check_common_idle_cancels, STA.f_check_common_idle_cancels);
   (STA._stopping_step, STA.f_stopping_step);
   (STA._landing_step, STA.f_landing_step);
   (STA._check_common_landing_cancels, STA.f_check_common_landing_cancels);
   (CUT._stuck_in_ground_handler, CUT.f_stuck_in_ground_handler)].
Lemma dmh_stationary_ground_step : (prog_defmap mario_step.prog) ! mario_step._stationary_ground_step = Some (Gfun (Internal mario_step.f_stationary_ground_step)).
Proof. vm_compute. reflexivity. Qed.
Lemma dmh_check_common_idle_cancels : (prog_defmap STA.prog) ! STA._check_common_idle_cancels = Some (Gfun (Internal STA.f_check_common_idle_cancels)).
Proof. vm_compute. reflexivity. Qed.
Lemma dmh_stopping_step : (prog_defmap STA.prog) ! STA._stopping_step = Some (Gfun (Internal STA.f_stopping_step)).
Proof. vm_compute. reflexivity. Qed.
Lemma dmh_landing_step : (prog_defmap STA.prog) ! STA._landing_step = Some (Gfun (Internal STA.f_landing_step)).
Proof. vm_compute. reflexivity. Qed.
Lemma dmh_check_common_landing_cancels : (prog_defmap STA.prog) ! STA._check_common_landing_cancels = Some (Gfun (Internal STA.f_check_common_landing_cancels)).
Proof. vm_compute. reflexivity. Qed.
Lemma dmh_stuck_in_ground_handler : (prog_defmap CUT.prog) ! CUT._stuck_in_ground_handler = Some (Gfun (Internal CUT.f_stuck_in_ground_handler)).
Proof. vm_compute. reflexivity. Qed.
Lemma stH_ok : jhelp_ok stH.
Proof.
  intros id f I lp H12 fd Hl.
  destruct I as [E | [E | [E | [E | [E | [E | []]]]]]]; injection E as <- <-.
  - exact (sfun_res _ _ _ _ (res_link lp _ _ _ (linked12_LO_stp lp H12) dmh_stationary_ground_step) Hl).
  - exact (sfun_res _ _ _ _ (res_link lp _ _ _ (linked12_LO_sta lp H12) dmh_check_common_idle_cancels) Hl).
  - exact (sfun_res _ _ _ _ (res_link lp _ _ _ (linked12_LO_sta lp H12) dmh_stopping_step) Hl).
  - exact (sfun_res _ _ _ _ (res_link lp _ _ _ (linked12_LO_sta lp H12) dmh_landing_step) Hl).
  - exact (sfun_res _ _ _ _ (res_link lp _ _ _ (linked12_LO_sta lp H12) dmh_check_common_landing_cancels) Hl).
  - exact (sfun_res _ _ _ _ (res_link lp _ _ _ (linked12_LO_cut lp H12) dmh_stuck_in_ground_handler) Hl).
Qed.

Definition stwk_list : list wk :=
  [(Some stH, mergeS, 205521413, STA.f_act_panting);
   (Some stH, mergeS, 205521417, STA.f_act_standing_against_wall);
   (Some stH, mergeS, 205521419, STA.f_act_shivering);
   (Some stH, mergeS, 201359904, STA.f_act_crouching);
   (Some stH, mergeS, 201359905, STA.f_act_start_crouching);
   (Some stH, mergeS, 201359906, STA.f_act_stop_crouching);
   (Some stH, mergeS, 201359907, STA.f_act_start_crawling);
   (Some stH, mergeS, 201359908, STA.f_act_stop_crawling);
   (Some stH, mergeS, 134218277, STA.f_act_slide_kick_slide_stop);
   (Some stH, mergeS, 201327154, STA.f_act_freefall_land_stop);
   (Some stH, mergeS, 8389180, STA.f_act_ground_pound_land);
   (Some stH, mergeS, 201327165, STA.f_act_braking_stop);
   (Some stH, mergeS, 201327166, STA.f_act_butt_slide_stop);
   (Some stH, mergeS, 902, OBJ.f_act_stomach_slide_stop);
   (Some stH, mergeS, 131898, CUT.f_act_head_stuck_in_ground);
   (Some stH, mergeS, 131899, CUT.f_act_butt_stuck_in_ground);
   (Some stH, mergeS, 131900, CUT.f_act_feet_stuck_in_ground);
   (Some stH, mergeS, 4874, CUT.f_act_waiting_for_dialog)].

Lemma stwk_check12 : mv_walks stwk_list = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

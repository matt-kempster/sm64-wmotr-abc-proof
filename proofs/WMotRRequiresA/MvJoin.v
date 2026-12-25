(* ====================================================================== *)
(* MvJoin (GOAL 2): mergeS, the wider join set for the MvRun walks: also  *)
(* the helpers that branch on sounds, animation and speed only, so their  *)
(* outcomes are joined and the walk stays small.  A join only weakens     *)
(* what the walk knows, so any set is sound.                              *)
(* mvkbH: the knockbacks' shared body, walked joined too (MvRun.jhelp).   *)
(* ====================================================================== *)

From Coq Require Import List Bool.
From compcert Require Import Coqlib Maps AST Globalenvs Ctypes Clight Linking.
From SM64.Generated Require mario mario_step mario_actions_moving.
From SM64.Proofs Require Import MarioModel.LinkedTwelve Interp.LinkGenv.
From SM64.Proofs.WMotRRequiresA Require Import AirXc FfRun MvRun.
Import ListNotations.

Definition mvS : list ident :=
  [mario._play_mario_landing_sound_once; mario._play_mario_landing_sound;
   mario._play_mario_heavy_landing_sound_once; mario._play_mario_heavy_landing_sound;
   mario._play_mario_action_sound; mario._play_sound_and_spawn_particles; mario._play_sound_if_no_flag;
   mario._adjust_sound_for_speed; mario._mario_set_forward_vel; mario._is_anim_at_end;
   mario._mario_floor_is_slippery; mario._set_mario_action; mario_step._mario_bonk_reflection;
   mario_actions_moving._apply_landing_accel; mario_actions_moving._apply_slope_accel;
   mario_actions_moving._apply_slope_decel].
Definition mergeS (id : ident) : bool := mergeM id || existsb (Pos.eqb id) mvS.

Definition mvkbH : jhelp :=
  [(MOV._common_ground_knockback_action, MOV.f_common_ground_knockback_action)].
Lemma dm_cgkb : (prog_defmap MOV.prog) ! MOV._common_ground_knockback_action
  = Some (Gfun (Internal MOV.f_common_ground_knockback_action)).
Proof. vm_compute. reflexivity. Qed.
Lemma mvkbH_ok : jhelp_ok mvkbH.
Proof.
  intros id f [E | []] lp H12 fd Hl. injection E as <- <-.
  exact (sfun_res _ _ _ _ (res_link lp _ _ _ (linked12_LO_mov lp H12) dm_cgkb) Hl).
Qed.
Lemma mvnil_ok : jhelp_ok nil.
Proof. intros id f []. Qed.

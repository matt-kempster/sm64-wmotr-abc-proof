(* ====================================================================== *)
(* MvJoin (GOAL 2): mergeS, the wider join set for the MvRun walks: also  *)
(* the helpers that branch on sounds, animation and speed only, so their  *)
(* outcomes are joined and the walk stays small.  A join only weakens     *)
(* what the walk knows, so any set is sound.                              *)
(* ====================================================================== *)

From Coq Require Import List Bool.
From compcert Require Import Coqlib AST.
From SM64.Generated Require mario mario_step mario_actions_moving.
From SM64.Proofs.WMotRRequiresA Require Import MvRun.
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

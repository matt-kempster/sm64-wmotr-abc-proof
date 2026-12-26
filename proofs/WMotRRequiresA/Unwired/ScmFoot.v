(* ====================================================================== *)
(* ScmFoot (GOAL 2, 2026-12-25): where the REAL set_camera_mode writes.   *)
(*                                                                        *)
(* CamFootTable's signatures bound update_camera's whole tree: its FP has *)
(* gMarioStates, the save buffer and sObjectCutscene.  set_camera_mode's  *)
(* own tree (its 17 sModeTransitions targets, all of them, and their      *)
(* callees) is 59 bodies, and it writes far less:                         *)
(*   - scm_FP, camera.c's own state, find_floor's counters and the sound  *)
(*     request queue;                                                     *)
(*   - the first 48 bytes of the Camera (not c->cutscene, at 48).         *)
(* One pin: update_boss_fight_camera stores 0 through                     *)
(* sMarioCamState->cameraEvent.  The other 58 bodies pass with no pin     *)
(* once the read-only parameters are any value (scm_walk loosens          *)
(* CamFootTable's signatures by computation; scm_walk_ok checks the       *)
(* result).                                                               *)
(*                                                                        *)
(* OPEN.  Not stated on the link yet.  CamFootSound's theorem lets a pin's *)
(* cell change to another value of its class (fF: ANY footprint block),   *)
(* too weak for FfWorld.cam_pins, which wants gPlayerCameraState's.  No   *)
(* body of the tree writes the pin: CamFootKit.fp_store needs a read-only *)
(* pin (its Evar case false, no PCell in the footprint).                  *)
(*   Then the world across the call: HoleX with a Camera byte range        *)
(* (PoolFrame.pool_off_cam gives the lists), AND a fact pool_data lacks:   *)
(* m->floor, when a pointer, is a surface-pool slot.  ffw_facts says only *)
(* that it is past the globals and off the regions (ff_Spl, ff_Wf), so    *)
(* the Camera's bytes may still be its type.                              *)
(* ====================================================================== *)
From Coq Require Import String List ZArith Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clight ClightBigstep Linking Clightdefs.
From SM64.Generated Require camera math_util.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 Generic.PermWalk.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit CamFootSound CamFootTable CamFootInst ObjTable.
From SM64.Proofs.WMotRRequiresA Require StHole.
From SM64.Proofs Require CameraModeBody MtxfBody FpuFloor.
Import ListNotations.
Import Clightdefs.ClightNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope clight_scope.

Definition scm_SZ : Z := 48.

Definition scm_FP : list ident := [
  $"sCButtonsPressed"; $"sModeInfo"; $"gCameraMovementFlags"; $"sMarioGeometry"; $"gNumCalls";
  $"sCUpCameraPitch"; $"sCastleEntranceOffset"; $"gCameraZoomDist"; $"sPanDistance"; $"sSoundRequestCount";
  $"sLakituPitch"; $"sSoundRequests"; $"sCameraSoundFlags"; $"sLakituDist"; $"sModeOffsetYaw"; $"sZeroZoomDist";
  $"sSpiralStairsYawOffset"; $"sAreaYaw"; $"gLakituState"; $"sSelectionFlags"; $"gNumFindFloorMisses";
  $"s8DirModeYawOffset"; $"sCSideButtonYaw"; $"gFindFloorIncludeSurfaceIntangible"; $"sStatusFlags";
  $"s8DirModeBaseYaw"; $"sBehindMarioSoundTimer"; $"sFixedModeBasePosition"; $"sZoomAmount"; $"sCameraStoreCUp";
  $"sParTrackTransOff"; $"gCheckingSurfaceCollisionsForCamera"; $"sParTrackPath"; $"sCannonYOffset";
  $"sParTrackIndex"; $"sAreaYawChange"; $"gPlayerCameraState"].
Definition scm_pins : list (ident * fcls) := [($"sMarioCamState", fF)].

Definition scm_ids : list ident := [
  $"find_ceil_from_list"; $"calc_abs_dist"; $"camera_approach_f32_symmetric_bool"; $"rotate_in_xz"; $"vec3f_sub";
  $"find_in_bounds_yaw_wdw_bob_thi"; $"find_floor_from_list"; $"atan2_lookup"; $"clamp_positions_and_find_yaw";
  $"calculate_pitch"; $"update_slide_or_0f_camera"; $"nop_update_water_camera"; $"unused_update_mode_5_camera";
  $"update_mario_camera"; $"update_behind_mario_camera"; $"camera_approach_s16_symmetric_bool"; $"atan2s";
  $"set_camera_yaw_shake"; $"set_camera_pitch_shake"; $"set_camera_roll_shake"; $"update_spiral_stairs_camera";
  $"update_8_directions_camera"; $"update_fixed_camera"; $"update_parallel_tracking_camera"; $"update_in_cannon";
  $"update_c_up"; $"update_outward_radial_camera"; $"update_radial_camera"; $"vec3f_get_dist_and_angle";
  $"approach_f32_asymptotic_bool"; $"offset_rotated"; $"object_pos_to_vec3f"; $"update_boss_fight_camera";
  $"play_sound_cbutton_down"; $"set_mode_c_up"; $"approach_s16_asymptotic_bool"; $"focus_on_mario"; $"lakitu_zoom";
  $"vec3f_set_dist_and_angle"; $"set_environmental_camera_shake"; $"calculate_angles"; $"rotate_in_yz";
  $"play_camera_buzz_if_cdown"; $"play_camera_buzz_if_c_sideways"; $"look_down_slopes"; $"calc_y_to_curr_floor";
  $"calculate_yaw"; $"find_water_level"; $"find_ceil"; $"store_lakitu_cam_info_for_c_up"; $"handle_c_button_movement";
  $"play_sound_cbutton_up"; $"approach_f32"; $"set_camera_mode"; $"play_sound_cbutton_side"; $"pan_ahead_of_player";
  $"play_sound"; $"find_floor"; $"play_sound_button_change_blocked"].

Definition scm_leaf : ftab :=
  [($"sqrtf", ([fA], fA));
   ($"vec3f_copy", ([fFC 12; fA], fFC 12));
   ($"vec3f_set", ([fFC 12; fA; fA; fA], fFC 12));
   ($"vec3f_add", ([fFC 12; fA], fFC 12))].

(* n bytes left of 108 -> bytes left of 48 *)
Definition cut60 (n : Z) : Z := if Z.leb 61 n then n - 60 else n.
Definition ccut (c : fcls) : fcls := match c with fC n => fC (cut60 n) | fFC n => fFC (cut60 n) | _ => c end.
Definition went : Type := (ident * nat * fsig)%type.
Definition wtab (w : list went) : ftab := (map (fun e : went => let '(f, _, s) := e in (f, s)) w ++ scm_leaf)%list.
Definition scm_it : fitab := [(CameraModeBody.trans_ty, ([fC scm_SZ; fFC 44; fFC 32], fN))].
Definition scm_ent_ok (t : ftab) (e : went) : bool :=
  let '(fid, i, s) := e in
  match nth_error lprogs i with
  | Some p =>
      match (prog_defmap p) ! fid with
      | Some (Gfun (Internal f)) => fchk (prog_comp_env p) scm_FP scm_pins t scm_it s f
      | _ => false
      end
  | None => false
  end.
(* loosen each parameter to fA where the body still passes *)
Fixpoint loose (t : ftab) (f : ident) (i : nat) (r : fcls) (done todo : list fcls) : list fcls :=
  match todo with
  | [] => done
  | c :: l => let c' := if scm_ent_ok ((f, ((done ++ fA :: l)%list, r)) :: t) (f, i, ((done ++ fA :: l)%list, r)) then fA else c in
              loose t f i r (done ++ [c'])%list l
  end.
Definition sweep (w : list went) : list went :=
  let t := wtab w in map (fun e : went => let '(f, i, (pcs, r)) := e in (f, i, (loose t f i r [] pcs, r))) w.
Definition scm_walk0 : list went :=
  map (fun e : went => let '(f, i, (pcs, r)) := e in (f, i, (map ccut pcs, ccut r)))
    (filter (fun e : went => mem_idf (fst (fst e)) scm_ids) cf_walk).
Definition scm_walk : list went := Eval vm_compute in Nat.iter 8 sweep scm_walk0.
Definition scm_tab : ftab := wtab scm_walk.

(* THE WALK: all 59 bodies *)
Lemma scm_walk_ok : List.length scm_walk = 59%nat /\ forallb (scm_ent_ok scm_tab) scm_walk = true.
Proof. split; vm_compute; reflexivity. Qed.

(* every sModeTransitions target is walked, at the indirect call's class *)
Lemma scm_trans_fit : forallb (fun id => match ft_find id scm_tab with
    | Some se => ffits se ([fC scm_SZ; fFC 44; fFC 32], fN) | None => false end) CameraModeBody.trans_ids = true.
Proof. vm_compute. reflexivity. Qed.

(* the entry: set_camera_mode(the Camera, any mode, any frames) *)
Lemma scm_entry_sig : match ft_find camera._set_camera_mode scm_tab with
    | Some se => ffits se ([fC scm_SZ; fN; fN], fN) | None => false end = true.
Proof. vm_compute. reflexivity. Qed.

(* its globals may all be a hole's: no world fact reads them *)
Lemma scm_hole_ids : StHole.hole_ids_ok scm_FP = true.
Proof. vm_compute. reflexivity. Qed.

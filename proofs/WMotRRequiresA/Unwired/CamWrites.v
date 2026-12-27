(* ======================================================================= *)
(* CamWrites.v -- which functions reachable from update_camera store into    *)
(* the six cells the camera shares with clause H (LidHold): Camera.cutscene, *)
(* gCutsceneTimer, sCutsceneShot, gRecentCutscene, sObjectCutscene and       *)
(* gTimeStopState.  From the generated link; a census, not a proof.          *)
(* Without the cutscene arrays and the trigger table (cl_out), with the two  *)
(* live cutscenes' arrays (cl_two), with every array WMotR can play (cl_all).*)
(* Not used by a capstone yet: the worklist for CamStep's hypothesis Hcam.   *)
(* ======================================================================= *)
From Coq Require Import ZArith List Bool String.
From compcert Require Import Coqlib AST Integers Ctypes Clight.
From SM64.Generated Require save_file mario_actions_cutscene camera object_list_processor object_helpers.
From SM64.Proofs.WMotRRequiresA Require CamCutCensus CamIdxCensus RoCensus ActWriterCensus ObjTable.
Import ListNotations.
Module CA := camera. Module OLP := object_list_processor.
Definition string_of_ident := Ctypesdefs.string_of_ident.
Definition is_var (x : ident) (e : expr) : bool := match e with Evar y _ => Pos.eqb x y | _ => false end.
(* ---- 0. the census: who stores into the six cells ---- *)
Module CC := CamCutCensus.
Definition wrs (g : expr -> bool) : list ident :=
  map (fun '(_, h, _) => h) (filter (fun '(_, h, f) => match CamIdxCensus.roots g h (fn_body f) with nil => false | _ => true end) RoCensus.all_fns).
Definition cut_arr : list ident := CC.EXALL.
(* outside the shots; the shots of the two live cutscenes; every shot WMotR can play *)
Definition cl_out : list ident := CC.uc_cl cut_arr.
Definition cl_two : list ident := CC.uc_cl (filter (fun x => negb (RoCensus.memi x [CA._sCutscenePrepareCannon; CA._sCutsceneDialog])) cut_arr).
Definition cl_all : list ident := CC.uc_cl CC.EX.
Definition cell_wr (cl : list ident) : list (list String.string) :=
  map (fun g => map string_of_ident (filter (fun h => RoCensus.memi h cl) (wrs g)))
    [CC.cut0; is_var CA._gCutsceneTimer; is_var CA._sCutsceneShot; is_var CA._gRecentCutscene; is_var CA._sObjectCutscene; is_var OLP._gTimeStopState].
Open Scope string_scope.

(* the mode functions and the rest of update_camera, no shot run *)
Lemma cam_out : cell_wr cl_out =
  [["init_camera"; "start_cutscene"]; ["play_cutscene"]; ["play_cutscene"]; ["update_camera"; "play_cutscene"];
   ["get_cutscene_from_mario_status"]; []].
Proof. vm_compute. reflexivity. Qed.
(* with the shots of CUTSCENE_PREPARE_CANNON and CUTSCENE_DIALOG *)
Lemma cam_two : cell_wr cl_two =
  [["init_camera"; "start_cutscene"; "cutscene_prepare_cannon_end"; "cutscene_dialog_end"];
   ["cutscene_prepare_cannon_end"; "cutscene_dialog"; "play_cutscene"]; ["play_cutscene"]; ["update_camera"; "play_cutscene"];
   ["get_cutscene_from_mario_status"]; ["set_time_stop_flags"; "clear_time_stop_flags"]].
Proof. vm_compute. reflexivity. Qed.
(* with every shot WMotR can play: the shot index and gRecentCutscene gain no
   writer, and nothing reaches set_mario_npc_dialog (Mario's action);
   save_file_do_save is reached by later shots only *)
Lemma cam_all : skipn 2 (cell_wr cl_all) =
  [["play_cutscene"]; ["update_camera"; "play_cutscene"]; ["get_cutscene_from_mario_status"]; ["set_time_stop_flags"; "clear_time_stop_flags"]]
  /\ map (fun x => (RoCensus.memi x cl_out, RoCensus.memi x cl_two, RoCensus.memi x cl_all))
       [save_file._save_file_do_save; mario_actions_cutscene._set_mario_npc_dialog] = [(false, false, true); (false, false, false)].
Proof. split; vm_compute; reflexivity. Qed.

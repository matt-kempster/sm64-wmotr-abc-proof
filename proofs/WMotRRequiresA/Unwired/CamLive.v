(* ======================================================================= *)
(* CamLive.v -- which bodies CamHoleTab's walk rejects (ch_bad) can run in   *)
(* WMotR (CamCutCensus's closure uc_cl EX): the worklist for CamStep.Hcam.   *)
(* A census, not a proof.                                                   *)
(* ======================================================================= *)
From Coq Require Import ZArith List Bool String.
From compcert Require Import Coqlib AST Ctypes Clight.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import CamWrites CamHoleTab.
From SM64.Proofs.WMotRRequiresA Require CamFootKit RoCensus.
Import ListNotations.
Local Open Scope string_scope.
Definition live (cl : list ident) : list string := map string_of_ident (filter (fun x => RoCensus.memi x cl) ch_bad).
(* with the shots of CUTSCENE_PREPARE_CANNON and CUTSCENE_DIALOG only *)
Lemma live_two : live cl_two =
  ["clear_time_stop_flags"; "set_time_stop_flags"; "cutscene_event"; "cutscene_prepare_cannon_end"; "cutscene_dialog_end"; "cutscene_dialog";
   "start_cutscene"; "get_cutscene_from_mario_status"; "play_cutscene"; "camera_course_processing"; "init_camera"; "update_camera";
   "cutscene_prepare_cannon"; "cutscene_dialog_start"].
Proof. vm_compute. reflexivity. Qed.
(* with every shot the closure keeps: 71 of the 84, and all but one of the
   writers of Camera.cutscene (the level cut removes only the bowser arena's
   end), so the other cutscenes need one walk for all of them, not a lemma each *)
Lemma live_all : List.length (live cl_all) = 71%nat
  /\ filter (fun s => negb (existsb (String.eqb s) (map string_of_ident cl_all))) hole_bad = ["cutscene_bowser_arena_end"].
Proof. split; vm_compute; reflexivity. Qed.

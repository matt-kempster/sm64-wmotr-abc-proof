(* ======================================================================= *)
(* LidCensus.v -- the constants and the owner claim of LidHold's clause H,   *)
(* read off generated/ (syntactic: calls through Evar and tables, with       *)
(* AngleVelCensus's limits).  Not used by a capstone yet.                   *)
(*   stop_live    of all live scripts only Mario's code can request a time   *)
(*                stop, and only by enable_time_stop                         *)
(*   stop_acts    the actions whose function does so are LidHold.STOPA       *)
(*   stop_cuts    the cutscenes whose shots do so are LidHold.STOPC          *)
(*   acts_value, buddy_value, prep_value   the other constants               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool String.
From compcert Require Import Coqlib Integers AST Ctypes Cop Clight Maps Ctypesdefs.
From SM64.Generated Require behavior_data behavior_script obj_behaviors camera object_helpers save_file mario_actions_cutscene.
From SM64.Proofs.WMotRRequiresA Require Import BehaviorScripts AngleVelCensus CollisionCensus.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidHold.
Import ListNotations.
Local Open Scope Z_scope.

Definition nm (l : list ident) : list string := map string_of_ident l.
Definition all_fns : list ident := map fst (PTree.elements fns2).
Definition close (l : list ident) : list ident := map fst (PTree.elements (close2 1000000 l (PTree.empty _))).
Definition memi (x : ident) (l : list ident) : bool := existsb (Pos.eqb x) l.

(* ---- 1. who requests a time stop ---- *)
(* every function that assigns gTimeStopState; clear, disable, update and
   unload only clear the request bit or set other bits (by reading) *)
Definition REQ : list ident :=
  [object_helpers._enable_time_stop; object_helpers._set_time_stop_flags; object_helpers._enable_time_stop_including_mario;
   object_helpers._cur_obj_update_dialog; object_helpers._cur_obj_update_dialog_with_cutscene].
Lemma time_writers :
  nm (filter (writes object_helpers._gTimeStopState) all_fns)
  = ["cur_obj_update_dialog_with_cutscene"; "cur_obj_update_dialog"; "clear_objects"; "clear_time_stop_flags";
     "set_time_stop_flags"; "spawn_objects_from_info"; "enable_time_stop_including_mario"; "enable_time_stop";
     "update_objects"; "unload_deactivated_objects"; "play_door_open_noise"; "disable_time_stop_including_mario";
     "disable_time_stop"]%string.
Proof. vm_compute. reflexivity. Qed.
Lemma stop_live :
  flat_map (fun b => flat_map (fun f => let c := close [f] in
     match filter (fun r => memi r c) REQ with [] => [] | l => [(string_of_ident b, string_of_ident f, nm l)] end) (natives b))
    ObjWorld.live_bhvs
  = [("bhvMario", "bhv_mario_update", ["enable_time_stop"])]%string.
Proof. vm_compute. reflexivity. Qed.
Definition fcallers (x : ident) : list ident := filter (fun f => memi x (refs2 f)) all_fns.
Lemma unlock_callers :
  nm (fcallers save_file._save_file_set_cannon_unlocked) = ["bobomb_buddy_cannon_dialog"]%string.
Proof. vm_compute. reflexivity. Qed.

(* ---- 2. switch cases that reach a function ---- *)
Fixpoint cases (s : statement) : list (Z * list ident) :=
  match s with
  | Ssequence a b | Sloop a b | Sifthenelse _ a b => cases a ++ cases b
  | Slabel _ a => cases a
  | Sswitch _ ls => cases_ls ls
  | _ => []
  end
with cases_ls (l : labeled_statements) : list (Z * list ident) :=
  match l with
  | LSnil => []
  | LScons (Some z) a r => (z, svars a) :: cases_ls r
  | LScons None _ r => cases_ls r
  end.
Definition cases_to (f : ident) (targets : list ident) : list Z :=
  flat_map (fun s => flat_map (fun p => if existsb (fun t => memi t (close (snd p))) targets then [fst p] else []) (cases s))
    (body_of f).
Definition cases_at (f : ident) (t : ident) : list Z :=
  flat_map (fun s => flat_map (fun p => if memi t (snd p) then [fst p] else []) (cases s)) (body_of f).
Module MC := mario_actions_cutscene.
Definition same (a b : list Z) : bool :=
  forallb (fun x => existsb (Z.eqb x) b) a && forallb (fun x => existsb (Z.eqb x) a) b.
(* the request's callers are five functions, all of the cutscene group *)
Lemma stop_callers :
  nm (fcallers object_helpers._enable_time_stop)
  = ["general_star_dance_handler"; "act_exit_land_save_dialog"; "act_putting_on_cap"; "act_reading_sign";
     "act_reading_automatic_dialog"]%string.
Proof. vm_compute. reflexivity. Qed.
Lemma stop_acts :
  same (cases_to MC._mario_execute_cutscene_action (fcallers object_helpers._enable_time_stop)) LidHold.STOPA = true.
Proof. vm_compute. reflexivity. Qed.
Lemma stop_cuts :
  same (cases_to camera._play_cutscene [object_helpers._set_time_stop_flags; object_helpers._enable_time_stop]) LidHold.STOPC = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- 3. the other constants ---- *)
Lemma acts_value :
  (cases_at MC._mario_execute_cutscene_action MC._act_waiting_for_dialog,
   cases_at MC._mario_execute_cutscene_action MC._act_reading_npc_dialog,
   cases_at camera._play_cutscene camera._sCutscenePrepareCannon)
  = ([LidHold.A_WAIT], [LidHold.A_READ], [LidHold.PREP]).
Proof. vm_compute. reflexivity. Qed.

(* (raw index, constant) of the constant stores to raw data *)
Fixpoint rst (s : statement) : list (Z * Z) :=
  match s with
  | Sassign a (Econst_int n _) => match raw_lhs a with Some (_, SConst k) => [(k, Int.signed n)] | _ => [] end
  | Ssequence a b | Sloop a b | Sifthenelse _ a b => rst a ++ rst b
  | Slabel _ a => rst a
  | Sswitch _ ls => rst_ls ls
  | _ => []
  end
with rst_ls (l : labeled_statements) : list (Z * Z) :=
  match l with LSnil => [] | LScons _ a r => rst a ++ rst_ls r end.
(* 28 is oBobombBuddyHasTalkedToMario; 29 (the role) is only read *)
Lemma buddy_value :
  map (fun f => (string_of_ident f, flat_map rst (body_of f)))
    [obj_behaviors._bobomb_buddy_act_idle; obj_behaviors._bobomb_buddy_act_turn_to_talk; obj_behaviors._bobomb_buddy_act_talk;
     obj_behaviors._bobomb_buddy_cannon_dialog; obj_behaviors._bhv_bobomb_buddy_loop;
     obj_behaviors._bhv_cannon_closed_init; obj_behaviors._bhv_cannon_closed_loop]
  = [("bobomb_buddy_act_idle", [(49, 2)]); ("bobomb_buddy_act_turn_to_talk", [(49, 3)]);
     ("bobomb_buddy_act_talk", [(28, 2); (43, 0); (49, 0)]);
     ("bobomb_buddy_cannon_dialog", [(30, 1); (30, 3); (30, 2); (30, 3); (28, 2); (43, 0); (49, 0); (30, 2)]);
     ("bhv_bobomb_buddy_loop", [(43, 0)]);
     ("bhv_cannon_closed_init", [(49, 3)]); ("bhv_cannon_closed_loop", [(49, 1); (49, 2)])]%string.
Proof. vm_compute. reflexivity. Qed.

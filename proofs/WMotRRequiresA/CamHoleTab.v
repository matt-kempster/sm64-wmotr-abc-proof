(* ======================================================================= *)
(* CamHoleTab.v -- CamFlag's walk of the camera's bodies, with the cells *)
(* the camera shares with clause H taken OUT of its footprint: the globals  *)
(* gCutsceneTimer, sCutsceneShot, gRecentCutscene, sObjectCutscene,         *)
(* gTimeStopState and gMarioStates leave FP, and every store into the       *)
(* Camera must stay off its byte 48 (cutscene).  ch_bad is the list of      *)
(* bodies that fail: the writers and their callers.                         *)
(* gCameraMovementFlags: named stores only, bit 11 never turned on.        *)
(* gSaveBuffer too (2026-12-27): save_file_do_save is no leaf here, and its *)
(* one way in is the cap switch's shot (SavePin.cut_no).                    *)
(* Soundness: CamHole.v.                                                    *)
(* ======================================================================= *)
From Coq Require Import ZArith List Bool String.
From compcert Require Import Coqlib Maps AST Integers Ctypes Clight Clightdefs Errors.
From SM64.Generated Require camera object_list_processor level_update save_file.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit CamFootTable CamFootInst ObjTable.
From SM64.Proofs.WMotRRequiresA Require Import CamFlag.
From SM64.Proofs Require UcTable CameraModeBody.
Import ListNotations.
Local Open Scope Z_scope.

Definition ch_cells : list ident :=
  [camera._gCutsceneTimer; camera._sCutsceneShot; camera._gRecentCutscene; camera._sObjectCutscene; object_list_processor._gTimeStopState;
   level_update._gMarioStates; save_file._gSaveBuffer].
(* the movement flags leave FP too; they are written by name only (ch_spc) *)
Definition FLGID : ident := camera._gCameraMovementFlags.
Definition ch_spc (x : ident) : bool := Pos.eqb x FLGID.
(* gCamera, a pin: no body of the walk stores it (reset_camera and
   update_camera are the only ones that do, and both are in ch_bad) *)
Definition GCID : ident := camera._gCamera.
(* the cells GK keeps: gCamera, and the two player-camera-state pointers *)
Definition GCS : list ident := [GCID; camera._sMarioCamState; camera._sLuigiCamState].
Definition is_gc (l : expr) : bool := match l with Evar x _ => mem_idf x GCS | _ => false end.
Definition ch_FP : list ident := filter (fun x => negb (mem_idf x (FLGID :: ch_cells))) cf_FP.
(* bit 11 (CAM_MOVE_INIT_CAMERA) is never turned on: every store of the flags
   is `t = flags; flags = t & e` or `t | k`, k a constant without the bit *)
Fixpoint kval (a : expr) : option int :=
  match a with
  | Econst_int n ty => if type_eq ty tint then Some n else None
  | Ebinop Cop.Oor x y ty => if type_eq ty tint then match kval x, kval y with Some i, Some j => Some (Int.or i j) | _, _ => None end else None
  | Ebinop Cop.Oshl x y ty => if type_eq ty tint then match kval x, kval y with
      | Some i, Some j => if Int.ltu j Int.iwordsize then Some (Int.shl i j) else None | _, _ => None end else None
  | _ => None end.
Definition fl_rhs (t : ident) (r : expr) : bool :=
  match r with
  | Ebinop op (Etempvar u ut) k ty => Pos.eqb u t && proj_sumbool (type_eq ut tshort) && proj_sumbool (type_eq ty tint) &&
      match op with
      | Cop.Oand => proj_sumbool (type_eq (typeof k) tint) || proj_sumbool (type_eq (typeof k) tushort)
      | Cop.Oor => match kval k with Some n => negb (Int.testbit n 11) | None => false end
      | _ => false end
  | _ => false end%bool.
Definition is_flg (l : expr) : bool := match l with Evar x _ => ch_spc x | _ => false end.
Definition fl_pair (lv : list ident) (a b : statement) : bool :=
  match a, b with
  | Sset t (Evar x xt), Sassign (Evar y yt) r => ch_spc x && ch_spc y && proj_sumbool (type_eq xt tshort) && proj_sumbool (type_eq yt tshort)
      && negb (mem_idf FLGID lv) && fl_rhs t r
  | _, _ => false end%bool.
Fixpoint fl_stm (lv : list ident) (s : statement) : bool :=
  match s with
  | Sassign l _ => negb (is_flg l) && negb (is_gc l)
  | Ssequence a b => fl_pair lv a b || (fl_stm lv a && fl_stm lv b)
  | Sifthenelse _ a b | Sloop a b => fl_stm lv a && fl_stm lv b
  | Sswitch _ l => fl_ls lv l
  | Slabel _ a => fl_stm lv a
  | _ => true end%bool
with fl_ls (lv : list ident) (l : labeled_statements) : bool := match l with LSnil => true | LScons _ s r => fl_stm lv s && fl_ls lv r end%bool.
Import Clightdefs.ClightNotations.
Local Open Scope string_scope.
Local Open Scope clight_scope.
(* 2026-12-27: gMarioState is no pin here: then the store test refuses an
   assignment to it, and the walk gives its cell back unchanged (HoldExF) *)
Definition ch_pins : list (ident * fcls) :=
  [($"gCamera", fC cf_SZ); ($"sMarioCamState", fF); ($"sLuigiCamState", fF); ($"gSecondCameraFocus", fN)].
(* the vec leaves write 12 bytes from their first argument: below byte 48
   when 72 bytes of the Camera are left *)
Definition ch_leaf : ftab :=
  map (fun e => let '(fid, (pcs, rc)) := e in (fid, (match pcs with fFC _ :: r => fFC 72 :: r | _ => pcs end, rc)))
    (filter (fun e => negb (Pos.eqb (fst e) ($"set_mario_npc_dialog")) && negb (Pos.eqb (fst e) ($"save_file_do_save"))) cf_leaf).
Definition ch_it : fitab := [(CameraModeBody.trans_ty, ([fC cf_SZ; fFC 104; fFC 92], fN))].

Local Close Scope string_scope.
(* ---- the store test ---- *)
Section HOLE.
Variables (ce : composite_env) (FP : list ident) (pins : list (ident * fcls)) (lv : list ident) (tc : ident -> fcls).
Notation flv := (flv ce FP pins lv tc).
Definition ch_off (sty : type) (f : ident) : Z :=
  match sty with
  | Tstruct id _ => match ce ! id with
      | Some co => match field_offset ce f (co_members co) with OK (d, Full) => d | _ => 0 end | None => 0 end
  | _ => 0 end.
Definition ch_whole (a : expr) : bool := match flv a with fC m | fFC m => Z.eqb m cf_SZ | _ => false end.
Definition ch_store (l : expr) : bool :=
  match flv l with
  | fC n | fFC n => Z.leb (60 + chunk_size_of (typeof l)) n
      || match l with Efield a f _ => ch_whole a && Z.leb 49 (ch_off (typeof a) f) | _ => false end
  | _ => true end%bool.
Fixpoint ch_stm (s : statement) : bool :=
  match s with
  | Sassign l _ => ch_store l
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => ch_stm a && ch_stm b
  | Sswitch _ l => ch_ls l
  | Slabel _ a => ch_stm a
  | _ => true end%bool
with ch_ls (l : labeled_statements) : bool := match l with LSnil => true | LScons _ s r => ch_stm s && ch_ls r end%bool.
End HOLE.
Definition ch_body (ce : composite_env) (tab : ftab) (it : fitab) (s : fsig) (f : Clight.function) : bool :=
  ch_stm ce ch_FP ch_pins (map fst (fn_vars f)) (ftc_of ce ch_FP ch_pins tab it (fst s) f) (fn_body f) && fl_stm (map fst (fn_vars f)) (fn_body f).
Definition ch_ent (tab : ftab) (e : ident * nat * fsig) : bool :=
  let '(fid, i, s) := e in
  match nth_error lprogs i with
  | Some p => match (prog_defmap p) ! fid with
      | Some (Gfun (Internal f)) => fchkF ch_spc (prog_comp_env p) ch_FP ch_pins tab ch_it s f && ch_body (prog_comp_env p) tab ch_it s f
      | _ => false end
  | None => false end.
Definition ch_tabof (w : list (ident * nat * fsig)) : ftab := (map (fun e => let '(fid, _, s) := e in (fid, s)) w ++ ch_leaf)%list.
Local Open Scope string_scope.
Local Open Scope clight_scope.
(* the bodies that fail (writers, bodies that run a shot or an event through
   a pointer) and their callers *)
Definition ch_bad : list ident :=
  [ $"start_object_cutscene_without_focus"; $"clear_time_stop_flags"; $"set_time_stop_flags"; $"cutscene_common_set_dialog_state";
   $"cutscene_event"; $"stop_cutscene_and_retrieve_stored_info"; $"reset_camera"; $"cutscene_star_spawn_end";
   $"cutscene_star_spawn"; $"cutscene_red_coin_star_end"; $"cutscene_red_coin_star"; $"cutscene_read_message_end";
   $"cutscene_read_message"; $"cutscene_prepare_cannon_end"; $"cutscene_non_painting_end"; $"cutscene_mario_dialog";
   $"cutscene_intro_peach_start_to_pipe_spline"; $"cutscene_intro_peach_letter"; $"cutscene_intro_peach_dialog"; $"cutscene_exit_to_castle_grounds_end";
   $"cutscene_exit_painting_end"; $"cutscene_enter_painting"; $"cutscene_enter_cannon_end"; $"cutscene_ending_stop";
   $"cutscene_double_doors_end"; $"cutscene_door_mode"; $"cutscene_door_loop"; $"cutscene_door_end";
   $"cutscene_dialog_end"; $"cutscene_dialog"; $"cutscene_dance_default_rotate"; $"cutscene_bowser_arena_end";
   $"cutscene_bowser_arena_dialog"; $"start_cutscene"; $"get_cutscene_from_mario_status"; $"play_cutscene";
   $"camera_course_processing"; $"init_camera"; $"update_camera"; $"cutscene_unlock_key_door";
   $"cutscene_suffocation"; $"cutscene_stop_dialog"; $"cutscene_star_spawn_back"; $"cutscene_sliding_doors_open";
   $"cutscene_quicksand_death"; $"cutscene_pyramid_top_explode_end"; $"cutscene_pyramid_top_explode"; $"cutscene_prepare_cannon";
   $"cutscene_non_painting_death"; $"cutscene_key_dance"; $"cutscene_intro_peach_mario_appears"; $"cutscene_intro_peach_fly_to_pipe";
   $"cutscene_grand_star_fly"; $"cutscene_grand_star"; $"cutscene_exit_waterfall"; $"cutscene_exit_painting";
   $"cutscene_exit_non_painting_succ"; $"cutscene_exit_fall_to_castle_grounds"; $"cutscene_exit_bowser_succ"; $"cutscene_exit_bowser_death";
   $"cutscene_enter_pyramid_top"; $"cutscene_enter_pool"; $"cutscene_enter_cannon_raise"; $"cutscene_ending_stars_free_peach";
   $"cutscene_ending_peach_wakeup"; $"cutscene_ending_peach_descends"; $"cutscene_ending_peach_appears"; $"cutscene_ending_mario_to_peach";
   $"cutscene_ending_mario_fall"; $"cutscene_ending_kiss"; $"cutscene_ending_cake_for_mario"; $"cutscene_end_waving";
   $"cutscene_dialog_start"; $"cutscene_death_stomach"; $"cutscene_death_standing"; $"cutscene_dance_fly_away";
   $"cutscene_dance_closeup"; $"cutscene_credits"; $"cutscene_cap_switch_press"; $"cutscene_bowser_arena_mario_dialog";
   $"cutscene_bowser_arena"; $"cutscene_bbh_death"; $"cam_ssl_enter_pyramid_top"; $"cam_castle_hmc_start_pool_cutscene"; $"cap_switch_save" ].
Definition ch_walk : list (ident * nat * fsig) := filter (fun e => negb (mem_idf (fst (fst e)) ch_bad)) cf_walk.
Definition ch_tab : ftab := ch_tabof ch_walk.
Lemma ch_walk_ok : forallb (ch_ent ch_tab) ch_walk = true /\ List.length ch_walk = 411%nat.
Proof. split; vm_compute; reflexivity. Qed.
(* each bad one fails for itself *)
Lemma ch_bad_real : forallb (fun e => negb (ch_ent ch_tab e)) (filter (fun e => mem_idf (fst (fst e)) ch_bad) cf_walk) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ch_trans_fit : forallb (fun id => match ft_find id ch_tab with Some se => ffits se ([fC cf_SZ; fFC 104; fFC 92], fN) | None => false end) CameraModeBody.trans_ids = true.
Proof. vm_compute. reflexivity. Qed.

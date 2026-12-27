(* ======================================================================= *)
(* CamWrites.v -- which functions reachable from update_camera store into    *)
(* the six cells the camera shares with clause H (LidHold): Camera.cutscene, *)
(* gCutsceneTimer, sCutsceneShot, gRecentCutscene, sObjectCutscene and       *)
(* gTimeStopState.  From the generated link; a census, not a proof.          *)
(* Without the cutscene arrays and the trigger table (cl_out), with the two  *)
(* live cutscenes' arrays (cl_two), with every array WMotR can play (cl_all).*)
(* The worklist for CamStep's hypothesis Hcam.                               *)
(* ======================================================================= *)
From Coq Require Import ZArith List Bool String.
From compcert Require Import Coqlib AST Integers Ctypes Clight.
From SM64.Generated Require save_file mario_actions_cutscene camera object_list_processor object_helpers.
From SM64.Proofs.WMotRRequiresA Require CamFootKit CamFootTable CamFootInst.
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

(* ---- 1. CAM_MOVE_INIT_CAMERA (0x0800), update_camera's one way to zero a
   running cutscene without its timer and shot (init_camera).  Over the
   whole link, every store into gCameraMovementFlags: the function and the
   bits it can turn on (-1: a value that is not `x & y`, `x | constant` or a
   constant).  Only reset_camera turns it on, and no level frame of WMotR
   calls it (entry and instant warps do) ---- *)
Definition FLG : ident := CA._gCameraMovementFlags.
Fixpoint cst (a : expr) : Z :=
  match a with
  | Econst_int n _ => Int.unsigned n
  | Ebinop Cop.Oor x y _ => if (Z.eqb (cst x) (-1) || Z.eqb (cst y) (-1))%bool then (-1)%Z else Z.lor (cst x) (cst y)
  | _ => (-1)%Z end.
Definition ons (a : expr) : Z :=
  match a with
  | Econst_int n _ => Int.unsigned n
  | Ebinop Cop.Oand _ _ _ => 0
  | Ebinop Cop.Oor _ y _ => cst y
  | _ => (-1)%Z end.
Fixpoint fstores (s : statement) : list Z :=
  match s with
  | Sassign l r => if is_var FLG l then [ons r] else []
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => fstores a ++ fstores b
  | Sswitch _ l => fstores_ls l
  | Slabel _ a => fstores a
  | _ => [] end
with fstores_ls (l : labeled_statements) : list Z :=
  match l with LSnil => [] | LScons _ s r => fstores s ++ fstores_ls r end.
Definition flag_wr : list (String.string * list Z) :=
  map (fun '(_, h, f) => (string_of_ident h, filter (fun z => negb (Z.eqb z 0)) (fstores (fn_body f))))
    (filter (fun '(_, _, f) => match fstores (fn_body f) with nil => false | _ => true end) RoCensus.all_fns).
Lemma flag_init : map fst (filter (fun '(_, l) => existsb (fun z => Z.eqb z (-1) || Z.testbit z 11) l) flag_wr) = ["reset_camera"]
  /\ List.length flag_wr = 27%nat.
Proof. split; vm_compute; reflexivity. Qed.

(* ---- 2. the Camera's byte 48 (cutscene) against CamFootInst's walk, with
   its own table.  A store of s bytes through a pointer of class fC n stays
   below byte 48 when 60 + s <= n; a field past it is exact when its base is
   the whole Camera (108).  Every walked body passes but the real writers of
   c->cutscene: so CamFootSound's walk with a hole there needs no new table,
   only this test at each store (and dst >= 72 at the vec leaves: checked) ---- *)
Module K := CamFootKit. Module T := CamFootTable.
Section HOLE.
Variables (ce : composite_env) (lv : list ident) (tc : ident -> K.fcls).
Notation flv := (K.flv ce T.cf_FP T.cf_pins lv tc).
Definition foff (sty : type) (f : ident) : Z :=
  match sty with
  | Tstruct id _ => match Maps.PTree.get id ce with
      | Some co => match field_offset ce f (co_members co) with Errors.OK (d, Full) => d | _ => 0%Z end | None => 0%Z end
  | _ => 0%Z end.
Definition whole (a : expr) : bool := match flv a with K.fC m | K.fFC m => Z.eqb m 108 | _ => false end.
Definition hole_ok (l : expr) : bool :=
  match flv l with
  | K.fC n | K.fFC n => Z.leb (60 + K.chunk_size_of (typeof l)) n
      || match l with Efield a f _ => whole a && Z.leb 49 (foff (typeof a) f) | _ => false end
  | _ => true end%bool.
Definition leaf (a : expr) : bool :=
  match CameraModeBody.direct_fid a with Some g => match K.ft_find g T.cf_leaf with Some _ => true | None => false end | None => false end.
Fixpoint hole (s : statement) : bool :=
  match s with
  | Sassign l _ => match l with Evar _ _ => true | _ => hole_ok l end
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => hole a && hole b
  | Sswitch _ l => hole_ls l
  | Slabel _ a => hole a
  | Scall _ f (d :: _) => negb (leaf f) || match K.fx ce T.cf_FP T.cf_pins lv tc d with K.fC n | K.fFC n => Z.leb 72 n | _ => true end
  | _ => true end%bool
with hole_ls (l : labeled_statements) : bool := match l with LSnil => true | LScons _ s r => hole s && hole_ls r end%bool.
End HOLE.
Definition hole_bad : list String.string :=
  flat_map (fun e => let '(fid, i, sg) := e in
    match nth_error ObjTable.lprogs i with
    | Some p => match Maps.PTree.get fid (prog_defmap p) with
        | Some (Gfun (Internal f)) => let ce := prog_comp_env p in
            if hole ce (map fst (fn_vars f)) (K.ftc_of ce T.cf_FP T.cf_pins T.cf_tab CamFootInst.cf_it (fst sg) f) (fn_body f) then [] else [string_of_ident fid]
        | _ => [string_of_ident fid] end
    | None => [string_of_ident fid] end) T.cf_walk.
Lemma cam_hole : hole_bad =
  ["stop_cutscene_and_retrieve_stored_info"; "cutscene_star_spawn_end"; "cutscene_red_coin_star_end"; "cutscene_read_message_end";
   "cutscene_prepare_cannon_end"; "cutscene_non_painting_end"; "cutscene_intro_peach_dialog"; "cutscene_exit_to_castle_grounds_end";
   "cutscene_exit_painting_end"; "cutscene_enter_painting"; "cutscene_enter_cannon_end"; "cutscene_ending_stop";
   "cutscene_double_doors_end"; "cutscene_door_mode"; "cutscene_door_loop"; "cutscene_door_end";
   "cutscene_dialog_end"; "cutscene_dance_default_rotate"; "cutscene_bowser_arena_end"; "start_cutscene";
   "init_camera"].
Proof. vm_compute. reflexivity. Qed.

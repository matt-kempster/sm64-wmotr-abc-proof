(* ======================================================================= *)
(*  OpGlobalCourseAndFileBounds.v                                          *)
(*                                                                         *)
(*  Exhaustive 70-TU `vm_compute` Global Write-Set & Bounds Audit          *)
(*  (Board `#370` item 4, Gate 6b Choke Points #2 & #4):                   *)
(*                                                                         *)
(*  Covers ALL 70 unique lifted `-DVERSION_JP=1` SM64 TUs                  *)
(*  (`32` core + `38` non-gameplay, zero omitted functions):               *)
(*    - `_gCurrSaveFileNum`                                                *)
(*    - `_gCurrCourseNum`                                                  *)
(*    - `_gCurrLevelNum`                                                   *)
(*    - `_gMarioState`                                                     *)
(*    - `_gCheckingSurfaceCollisionsForCamera`                             *)
(*    - `MarioState._controller` (struct-typed field writes)               *)
(*                                                                         *)
(*  Machine-checked results (100% `vm_compute` inside Coq, zero Python):   *)
(*    1. **`gcb_70_tus_count_exact`**: 70 unique SM64 TUs.                 *)
(*    2. **`gcb_5_globals_zero_addrof_70_tus`**: ZERO `Init_addrof` and    *)
(*       ZERO `Eaddrof` for all 5 global variables across all 70 TUs.      *)
(*    3. **`gcb_gCurrSaveFileNum_writers_exact`**: exact 3 writers.        *)
(*    4. **`gcb_gCurrCourseNum_writers_exact`**: exact 3 writers.          *)
(*    5. **`gcb_gCurrLevelNum_writers_exact`**: exact 6 writers.           *)
(*    6. **`gcb_gMarioState_immutable_70_tus`**: 0 writers across all 70   *)
(*       TUs; initialized to `&gMarioStates[0]` in `level_update.v`.       *)
(*    7. **`gcb_camera_coll_flag_writers_exact`**: exact 4 writers         *)
(*       (`object_list_processor.update_objects` + 3 fns in `camera.c`);   *)
(*       0 writers anywhere else across all 70 TUs.                        *)
(*    8. **`gcb_mario_controller_writers_exact`**: exact 1 writer          *)
(*       (`mario.f_init_mario_from_save_file`) across all 70 TUs.          *)
(*    9. **`gcb_level_to_course_table_exact`**: all 38 entries of          *)
(*       `save_file.v_gLevelToCourseNumTable` satisfy `0 <= c <= 25`,      *)
(*       and `c = 3 <-> levelNum = 12 (LEVEL_JRB)`!                        *)
(*   10. **`gcb_power_on_initializers_exact`**: power-on values in         *)
(*       `area.v` & `level_update.v` satisfy `1 <= file <= 4`,             *)
(*       `0 <= course <= 25`, `gMarioState = &gMarioStates[0]`.            *)
(*                                                                         *)
(*  Note: `level_script.f_level_cmd_get_or_set_var` & `title_screen.       *)
(*  f_intro_level_select` write register/debug values — honestly pinned in *)
(*  the exact writer lists; `OpOtherLevelScripts{A,B}` + `OpROM/MainLevel  *)
(*  Scripts` govern which `get_or_set_var` commands exist in ROM scripts.  *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs.
From compcert.cfrontend Require Import Ctypes Clight.

From SM64.Generated Require
  mario jrb_level_data behavior_data shadow jrb_script save_file buffers
  object_collision interaction mario_step
  mario_actions_stationary mario_actions_moving mario_actions_airborne
  mario_actions_submerged mario_actions_cutscene mario_actions_automatic
  mario_actions_object surface_collision surface_load platform_displacement
  object_list_processor spawn_object obj_behaviors obj_behaviors_2
  behavior_actions level_update camera ingame_menu game_init area math_util
  object_helpers behavior_script level_script macro_special_objects memory
  rendering_graph_node graph_node graph_node_manager geo_layout geo_misc
  level_geo envfx_bubbles envfx_snow moving_texture skybox screen_transition
  hud print audio_data audio_external audio_effects audio_heap audio_load
  audio_playback audio_seqplayer audio_synthesis sound_init spawn_sound
  main debug debug_course profiler rumble_init paintings intro_geo
  title_screen star_select file_select mario_misc.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Exact 70 Unique SM64 TUs (32 Core + 38 Non-Gameplay)                 *)
(* ----------------------------------------------------------------------- *)

Definition gcb_70_tus : list (string * Clight.program) :=
  [ (* 32 core TUs (note: camera, ingame_menu, game_init, shadow shared) *)
    ("mario"%string,                    mario.prog);
    ("jrb_level_data"%string,           jrb_level_data.prog);
    ("behavior_data"%string,            behavior_data.prog);
    ("shadow"%string,                   shadow.prog);
    ("jrb_script"%string,               jrb_script.prog);
    ("save_file"%string,                save_file.prog);
    ("buffers"%string,                  buffers.prog);
    ("object_collision"%string,         object_collision.prog);
    ("interaction"%string,              interaction.prog);
    ("mario_step"%string,               mario_step.prog);
    ("mario_actions_stationary"%string, mario_actions_stationary.prog);
    ("mario_actions_moving"%string,     mario_actions_moving.prog);
    ("mario_actions_airborne"%string,   mario_actions_airborne.prog);
    ("mario_actions_submerged"%string,  mario_actions_submerged.prog);
    ("mario_actions_cutscene"%string,   mario_actions_cutscene.prog);
    ("mario_actions_automatic"%string,  mario_actions_automatic.prog);
    ("mario_actions_object"%string,     mario_actions_object.prog);
    ("surface_collision"%string,        surface_collision.prog);
    ("surface_load"%string,             surface_load.prog);
    ("platform_displacement"%string,    platform_displacement.prog);
    ("object_list_processor"%string,    object_list_processor.prog);
    ("spawn_object"%string,             spawn_object.prog);
    ("obj_behaviors"%string,            obj_behaviors.prog);
    ("obj_behaviors_2"%string,          obj_behaviors_2.prog);
    ("behavior_actions"%string,         behavior_actions.prog);
    ("level_update"%string,             level_update.prog);
    ("camera"%string,                   camera.prog);
    ("ingame_menu"%string,              ingame_menu.prog);
    ("game_init"%string,                game_init.prog);
    ("area"%string,                     area.prog);
    ("math_util"%string,                math_util.prog);
    ("object_helpers"%string,           object_helpers.prog);
    (* 38 additional non-gameplay TUs *)
    ("behavior_script"%string,          behavior_script.prog);
    ("level_script"%string,             level_script.prog);
    ("macro_special_objects"%string,    macro_special_objects.prog);
    ("memory"%string,                   memory.prog);
    ("rendering_graph_node"%string,     rendering_graph_node.prog);
    ("graph_node"%string,               graph_node.prog);
    ("graph_node_manager"%string,       graph_node_manager.prog);
    ("geo_layout"%string,               geo_layout.prog);
    ("geo_misc"%string,                 geo_misc.prog);
    ("level_geo"%string,                level_geo.prog);
    ("envfx_bubbles"%string,            envfx_bubbles.prog);
    ("envfx_snow"%string,               envfx_snow.prog);
    ("moving_texture"%string,           moving_texture.prog);
    ("skybox"%string,                   skybox.prog);
    ("screen_transition"%string,        screen_transition.prog);
    ("hud"%string,                      hud.prog);
    ("print"%string,                    print.prog);
    ("audio_data"%string,               audio_data.prog);
    ("audio_external"%string,           audio_external.prog);
    ("audio_effects"%string,            audio_effects.prog);
    ("audio_heap"%string,               audio_heap.prog);
    ("audio_load"%string,               audio_load.prog);
    ("audio_playback"%string,           audio_playback.prog);
    ("audio_seqplayer"%string,          audio_seqplayer.prog);
    ("audio_synthesis"%string,          audio_synthesis.prog);
    ("sound_init"%string,               sound_init.prog);
    ("spawn_sound"%string,              spawn_sound.prog);
    ("main"%string,                     main.prog);
    ("debug"%string,                    debug.prog);
    ("debug_course"%string,             debug_course.prog);
    ("profiler"%string,                 profiler.prog);
    ("rumble_init"%string,              rumble_init.prog);
    ("paintings"%string,                paintings.prog);
    ("intro_geo"%string,                intro_geo.prog);
    ("title_screen"%string,             title_screen.prog);
    ("star_select"%string,              star_select.prog);
    ("file_select"%string,              file_select.prog);
    ("mario_misc"%string,               mario_misc.prog) ].

Definition gcb_5_globals : list ident :=
  [ area._gCurrSaveFileNum;
    area._gCurrCourseNum;
    area._gCurrLevelNum;
    level_update._gMarioState;
    object_list_processor._gCheckingSurfaceCollisionsForCamera ].

(* ----------------------------------------------------------------------- *)
(* 2. Syntactic Write / Address-Taken Scanners                             *)
(* ----------------------------------------------------------------------- *)

Definition prog_internal_fns_gcb (p : Clight.program) : list (ident * function) :=
  flat_map (fun '(id, gd) =>
    match gd with Gfun (Internal f) => [(id, f)] | _ => [] end) (prog_defs p).

Definition tu_no_init_addrof_gcb (id0 : ident) (p : Clight.program) : bool :=
  forallb (fun '(_, gd) =>
    match gd with
    | Gfun _ => true
    | Gvar gv => forallb (fun d => match d with Init_addrof s _ => negb (Pos.eqb s id0) | _ => true end)
                         (gvar_init gv)
    end) (prog_defs p).

Fixpoint expr_has_addrof (id0 : ident) (e : expr) : bool :=
  match e with
  | Eaddrof (Evar id _) _ => Pos.eqb id id0
  | Eaddrof a _ => expr_has_addrof id0 a
  | Eunop _ e1 _ | Ecast e1 _ | Ederef e1 _ | Efield e1 _ _ => expr_has_addrof id0 e1
  | Ebinop _ e1 e2 _ => expr_has_addrof id0 e1 || expr_has_addrof id0 e2
  | _ => false
  end.

Fixpoint exprlist_has_addrof (id0 : ident) (es : list expr) : bool :=
  match es with [] => false | e :: r => expr_has_addrof id0 e || exprlist_has_addrof id0 r end.

Fixpoint stmt_has_addrof (id0 : ident) (s : statement) : bool :=
  match s with
  | Sassign a b => expr_has_addrof id0 a || expr_has_addrof id0 b
  | Sset _ a | Sreturn (Some a) => expr_has_addrof id0 a
  | Scall _ a al => expr_has_addrof id0 a || exprlist_has_addrof id0 al
  | Sbuiltin _ _ _ al => exprlist_has_addrof id0 al
  | Ssequence a b | Sloop a b => stmt_has_addrof id0 a || stmt_has_addrof id0 b
  | Sifthenelse e a b => expr_has_addrof id0 e || stmt_has_addrof id0 a || stmt_has_addrof id0 b
  | Slabel _ a => stmt_has_addrof id0 a
  | Sswitch e ls => expr_has_addrof id0 e || ls_has_addrof id0 ls
  | _ => false
  end
with ls_has_addrof (id0 : ident) (ls : labeled_statements) : bool :=
  match ls with LSnil => false | LScons _ a r => stmt_has_addrof id0 a || ls_has_addrof id0 r end.

Fixpoint stmt_assigns_var (id0 : ident) (s : statement) : bool :=
  match s with
  | Sassign (Evar id _) _ => Pos.eqb id id0
  | Ssequence a b | Sloop a b => stmt_assigns_var id0 a || stmt_assigns_var id0 b
  | Sifthenelse _ a b => stmt_assigns_var id0 a || stmt_assigns_var id0 b
  | Slabel _ a => stmt_assigns_var id0 a
  | Sswitch _ ls => ls_assigns_var id0 ls
  | _ => false
  end
with ls_assigns_var (id0 : ident) (ls : labeled_statements) : bool :=
  match ls with LSnil => false | LScons _ a r => stmt_assigns_var id0 a || ls_assigns_var id0 r end.

Definition is_struct_id (sid : ident) (ty : type) : bool :=
  match ty with Tstruct id _ => Pos.eqb id sid | _ => false end.

Fixpoint stmt_assigns_struct_field (sid fid : ident) (s : statement) : bool :=
  match s with
  | Sassign (Efield base f _) _ => is_struct_id sid (typeof base) && Pos.eqb f fid
  | Ssequence a b | Sloop a b => stmt_assigns_struct_field sid fid a || stmt_assigns_struct_field sid fid b
  | Sifthenelse _ a b => stmt_assigns_struct_field sid fid a || stmt_assigns_struct_field sid fid b
  | Slabel _ a => stmt_assigns_struct_field sid fid a
  | Sswitch _ ls => ls_assigns_struct_field sid fid ls
  | _ => false
  end
with ls_assigns_struct_field (sid fid : ident) (ls : labeled_statements) : bool :=
  match ls with LSnil => false | LScons _ a r => stmt_assigns_struct_field sid fid a || ls_assigns_struct_field sid fid r end.

Definition var_writers_70 (id0 : ident) : list (string * ident) :=
  flat_map (fun np =>
    map (fun nf => (fst np, fst nf))
        (filter (fun nf => stmt_assigns_var id0 (fn_body (snd nf)))
                (prog_internal_fns_gcb (snd np))))
    gcb_70_tus.

Definition struct_field_writers_70 (sid fid : ident) : list (string * ident) :=
  flat_map (fun np =>
    map (fun nf => (fst np, fst nf))
        (filter (fun nf => stmt_assigns_struct_field sid fid (fn_body (snd nf)))
                (prog_internal_fns_gcb (snd np))))
    gcb_70_tus.

(* ----------------------------------------------------------------------- *)
(* 3. Exhaustive 70-TU `vm_compute` Theorems                               *)
(* ----------------------------------------------------------------------- *)

Theorem gcb_70_tus_count_exact :
  List.length gcb_70_tus = 70%nat.
Proof. vm_compute; reflexivity. Qed.

Theorem gcb_5_globals_zero_addrof_70_tus :
  forallb (fun np =>
    forallb (fun id0 =>
      tu_no_init_addrof_gcb id0 (snd np) &&
      forallb (fun nf => negb (stmt_has_addrof id0 (fn_body (snd nf))))
              (prog_internal_fns_gcb (snd np)))
      gcb_5_globals)
    gcb_70_tus = true.
Proof. vm_compute; reflexivity. Qed.

Theorem gcb_gCurrSaveFileNum_writers_exact :
  var_writers_70 area._gCurrSaveFileNum =
  [ ("level_script"%string, level_script._level_cmd_get_or_set_var);
    ("title_screen"%string, title_screen._run_level_id_or_demo);
    ("title_screen"%string, title_screen._intro_level_select) ].
Proof. vm_compute; reflexivity. Qed.

Theorem gcb_gCurrCourseNum_writers_exact :
  var_writers_70 area._gCurrCourseNum =
  [ ("level_update"%string, level_update._lvl_init_from_save_file);
    ("level_update"%string, level_update._lvl_set_current_level);
    ("level_script"%string, level_script._level_cmd_get_or_set_var) ].
Proof. vm_compute; reflexivity. Qed.

Theorem gcb_gCurrLevelNum_writers_exact :
  var_writers_70 area._gCurrLevelNum =
  [ ("level_update"%string, level_update._warp_level);
    ("level_update"%string, level_update._warp_credits);
    ("level_update"%string, level_update._lvl_init_from_save_file);
    ("level_update"%string, level_update._lvl_set_current_level);
    ("level_script"%string, level_script._level_cmd_get_or_set_var);
    ("title_screen"%string, title_screen._intro_level_select) ].
Proof. vm_compute; reflexivity. Qed.

Theorem gcb_gMarioState_immutable_70_tus :
  var_writers_70 level_update._gMarioState = [].
Proof. vm_compute; reflexivity. Qed.

Theorem gcb_camera_coll_flag_writers_exact :
  var_writers_70 object_list_processor._gCheckingSurfaceCollisionsForCamera =
  [ ("object_list_processor"%string, object_list_processor._update_objects);
    ("camera"%string,                camera._update_lakitu);
    ("camera"%string,                camera._update_camera);
    ("camera"%string,                camera._find_mario_floor_and_ceil) ].
Proof. vm_compute; reflexivity. Qed.

Theorem gcb_mario_controller_writers_exact :
  struct_field_writers_70 mario._MarioState mario._controller =
  [ ("mario"%string, mario._init_mario_from_save_file) ].
Proof. vm_compute; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 4. `gLevelToCourseNumTable` & Power-On Initializer Exact Proofs         *)
(* ----------------------------------------------------------------------- *)

Definition init_int8_vals (ds : list init_data) : option (list Z) :=
  (fix go l :=
     match l with
     | [] => Some []
     | Init_int8 i :: r =>
         match go r with Some xs => Some (Int.unsigned i :: xs) | None => None end
     | _ => None
     end) ds.

Fixpoint check_level_to_course_entries (lvl : Z) (xs : list Z) : bool :=
  match xs with
  | [] => true
  | c :: r =>
      (0 <=? c) && (c <=? 25) &&
      Bool.eqb (Z.eqb c 3) (Z.eqb lvl 12) &&
      check_level_to_course_entries (lvl + 1) r
  end.

(** Exact proof over all 38 entries of `save_file.v_gLevelToCourseNumTable`:
    - `0 <= gLevelToCourseNumTable[levelNum - 1] <= 25` for ALL `levelNum in [1..38]`.
    - `gLevelToCourseNumTable[levelNum - 1] = 3 <-> levelNum = 12 (LEVEL_JRB)`! *)
Theorem gcb_level_to_course_table_exact :
  match init_int8_vals (gvar_init save_file.v_gLevelToCourseNumTable) with
  | Some xs => (List.length xs =? 38)%nat && check_level_to_course_entries 1 xs
  | None => false
  end = true.
Proof. vm_compute; reflexivity. Qed.

Theorem gcb_power_on_initializers_exact :
  gvar_init area.v_gCurrSaveFileNum = [Init_int16 (Int.repr 1)] /\
  gvar_init area.v_gCurrCourseNum = [Init_space 2] /\
  gvar_init area.v_gCurrLevelNum = [Init_int16 (Int.repr 1)] /\
  gvar_init level_update.v_gMarioState = [Init_addrof object_list_processor._gMarioStates (Ptrofs.repr 0)].
Proof. repeat split; vm_compute; reflexivity. Qed.

Record OpGlobalCourseAndFileBoundsCertificate : Prop := {
  gcb_len          : List.length gcb_70_tus = 70%nat;
  gcb_no_addrof    : forallb (fun np =>
    forallb (fun id0 =>
      tu_no_init_addrof_gcb id0 (snd np) &&
      forallb (fun nf => negb (stmt_has_addrof id0 (fn_body (snd nf))))
              (prog_internal_fns_gcb (snd np)))
      gcb_5_globals) gcb_70_tus = true;
  gcb_file_wr      : var_writers_70 area._gCurrSaveFileNum =
    [ ("level_script"%string, level_script._level_cmd_get_or_set_var);
      ("title_screen"%string, title_screen._run_level_id_or_demo);
      ("title_screen"%string, title_screen._intro_level_select) ];
  gcb_course_wr    : var_writers_70 area._gCurrCourseNum =
    [ ("level_update"%string, level_update._lvl_init_from_save_file);
      ("level_update"%string, level_update._lvl_set_current_level);
      ("level_script"%string, level_script._level_cmd_get_or_set_var) ];
  gcb_level_wr     : var_writers_70 area._gCurrLevelNum =
    [ ("level_update"%string, level_update._warp_level);
      ("level_update"%string, level_update._warp_credits);
      ("level_update"%string, level_update._lvl_init_from_save_file);
      ("level_update"%string, level_update._lvl_set_current_level);
      ("level_script"%string, level_script._level_cmd_get_or_set_var);
      ("title_screen"%string, title_screen._intro_level_select) ];
  gcb_gmario_imm   : var_writers_70 level_update._gMarioState = [];
  gcb_camflag_wr   : var_writers_70 object_list_processor._gCheckingSurfaceCollisionsForCamera =
    [ ("object_list_processor"%string, object_list_processor._update_objects);
      ("camera"%string,                camera._update_lakitu);
      ("camera"%string,                camera._update_camera);
      ("camera"%string,                camera._find_mario_floor_and_ceil) ];
  gcb_ctrl_wr      : struct_field_writers_70 mario._MarioState mario._controller =
    [ ("mario"%string, mario._init_mario_from_save_file) ];
  gcb_tbl_ok       : match init_int8_vals (gvar_init save_file.v_gLevelToCourseNumTable) with
    | Some xs => (List.length xs =? 38)%nat && check_level_to_course_entries 1 xs
    | None => false
    end = true
}.

Theorem op_global_course_and_file_bounds_certified : OpGlobalCourseAndFileBoundsCertificate.
Proof.
  exact {|
    gcb_len        := gcb_70_tus_count_exact;
    gcb_no_addrof  := gcb_5_globals_zero_addrof_70_tus;
    gcb_file_wr    := gcb_gCurrSaveFileNum_writers_exact;
    gcb_course_wr  := gcb_gCurrCourseNum_writers_exact;
    gcb_level_wr   := gcb_gCurrLevelNum_writers_exact;
    gcb_gmario_imm := gcb_gMarioState_immutable_70_tus;
    gcb_camflag_wr := gcb_camera_coll_flag_writers_exact;
    gcb_ctrl_wr    := gcb_mario_controller_writers_exact;
    gcb_tbl_ok     := gcb_level_to_course_table_exact
  |}.
Qed.

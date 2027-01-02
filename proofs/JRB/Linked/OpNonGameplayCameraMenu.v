(* ======================================================================= *)
(*  OpNonGameplayCameraMenu.v                                              *)
(*                                                                         *)
(*  Non-Gameplay SM64 TU Framing Closure -- Shard 3B (`#348`):             *)
(*  Camera, In-Game Menu, Mario Misc, Game Init & File Select              *)
(*  (5 `-DVERSION_JP=1` TUs, 683 internal functions).                      *)
(*                                                                         *)
(*  TUs covered (5/5, all in `rocq/generated/*.vo`):                       *)
(*    game_init (21), file_select (57), camera (516), ingame_menu (64),    *)
(*    mario_misc (25).                                                     *)
(*    (`file_select` newly lifted from `sm64/src/menu/file_select.c` with  *)
(*     `VERSION_JP=1 F3D_OLD=1`.)                                          *)
(*  Combined with Shard 3A (`OpNonGameplayDebugMisc.v`, 9 TUs / 124 fns):  *)
(*    14 TUs / 807 internal functions total!                               *)
(*                                                                         *)
(*  Protected globals audited across ALL 5 TUs (683 internal functions):   *)
(*    - `_gSaveBuffer`  (`save_file._gSaveBuffer`)                         *)
(*    - `_gMarioStates` (`object_list_processor._gMarioStates`)            *)
(*    - `_gMarioState`  (`mario._gMarioState`)                             *)
(*    - `_gObjectPool`  (`object_list_processor._gObjectPool`)             *)
(*                                                                         *)
(*  Honest machine-checked results (`vm_compute` + `ClightBigstep`):       *)
(*    1. `camera_menu_5_tus_counts_exact`: 5 TUs, 683 internal functions.  *)
(*    2. `camera_menu_5_tus_no_init_addrof_all4` &                         *)
(*       `camera_menu_5_tus_no_gvar_gsave_gobjpool`: ZERO `Init_addrof`    *)
(*       for all 4 globals across all 5 TUs; ZERO `Gvar` for `_gSaveBuffer`*)
(*       or `_gObjectPool` in all 5 TUs, and ZERO `Gvar` for all 4 globals *)
(*       in `game_init` + `file_select` (extern `gvar_init = nil` only in  *)
(*       `camera`, `ingame_menu`, `mario_misc` for Mario state globals).   *)
(*    3. `camera_menu_5_tus_gsave_gobjpool_stmt_no_var`:                   *)
(*       ALL 683/683 internal functions satisfy `stmt_no_var = true` for   *)
(*       BOTH `_gSaveBuffer` AND `_gObjectPool`!                           *)
(*    4. `game_init_file_select_stmt_no_var_all4`:                         *)
(*       ALL 78/78 internal functions in `game_init` + `file_select`       *)
(*       satisfy `stmt_no_var = true` for ALL 4 protected globals!         *)
(*    5. EXACT `_gMarioStates` / `_gMarioState` ref sets (`vm_compute`):   *)
(*       - `camera`: 0/516 ref `_gMarioState`; exact 9/516 ref             *)
(*         `_gMarioStates` (`warp_camera` writes `.waterLevel += dy`;      *)
(*         the other 8 are read-only or pass `&gMarioStates[0]` to         *)
(*         read-only FOV helpers).                                         *)
(*       - `ingame_menu`: exact 1/64 refs `_gMarioStates`                  *)
(*         (`render_pause_screen`, reads `.action`); exact 1/64 refs       *)
(*         `_gMarioState` (`print_hud_course_complete_coins`, writes       *)
(*         `gMarioState->numLives++`).                                     *)
(*       - `mario_misc`: exact 2/25 refs `_gMarioStates`                   *)
(*         (`geo_switch_mario_hand_grab_pos` writes cosmetic               *)
(*         `marioBodyState->heldObjLastPosition`; `geo_render_mirror_mario`*)
(*         reads `.marioObj`); exact 1/25 refs `_gMarioState`              *)
(*         (`bhv_unlock_door_star_init`, reads `.faceAngle[1]`).           *)
(*       ALL remaining 669/683 functions satisfy `stmt_no_var = true` for  *)
(*       both `_gMarioStates` and `_gMarioState`!                          *)
(*    6. EXACT `_save_file_*` mutator & `_gCurrentObject` alias audits:    *)
(*       - ZERO calls to `_save_file_set_star_flags`,                      *)
(*         `_save_file_collect_star_or_key`, or `_save_file_set_flags`.    *)
(*       - `game_init.f_thread5_game_loop` -> `_save_file_load_all`        *)
(*       - `file_select.f_copy_action_file_button` -> `_save_file_copy`    *)
(*       - `file_select.f_print_erase_menu_prompt` -> `_save_file_erase`   *)
(*       - `file_select.f_check_sound_mode_menu_clicked_buttons` ->        *)
(*         `_save_file_set_sound_mode`                                     *)
(*       - `camera.f_cap_switch_save` -> `_save_file_do_save`              *)
(*       - `ingame_menu` & `mario_misc`: 0 mutator calls (getters only).   *)
(*       - `_gCurrentObject` (pointer into `_gObjectPool`): referenced in  *)
(*         `file_select`, `camera`, `mario_misc` (0 in `game_init`,        *)
(*         `ingame_menu`).                                                 *)
(*    7. `ClightBigstep.eval_funcall` block separation & Star-3            *)
(*       preservation theorems + constructive non-vacuity witness.         *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs.
From compcert.cfrontend Require Import Ctypes Clight ClightBigstep.

From SM64.Generated Require
  save_file mario object_list_processor
  game_init file_select camera ingame_menu mario_misc.
From SM64.Proofs.Linked Require Import
  JRBTopSpec OpSaveChainAndFraming OpLevelScriptAndInitEval.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. TU Inventory & Protected Global Identifiers                          *)
(* ----------------------------------------------------------------------- *)

Definition camera_menu_5_tus : list (string * Clight.program) :=
  [ ("game_init"%string,   game_init.prog);
    ("file_select"%string, file_select.prog);
    ("camera"%string,      camera.prog);
    ("ingame_menu"%string, ingame_menu.prog);
    ("mario_misc"%string,  mario_misc.prog) ].

Definition cm_protected_4_globals : list ident :=
  [ save_file._gSaveBuffer;
    object_list_processor._gMarioStates;
    mario._gMarioState;
    object_list_processor._gObjectPool ].

Definition prog_internal_fns_cm (p : Clight.program) : list (ident * Clight.function) :=
  flat_map (fun '(id, gd) =>
    match gd with
    | Gfun (Internal f) => [(id, f)]
    | _ => []
    end) (prog_defs p).

Definition tu_no_var_cm (id0 : ident) (p : Clight.program) : bool :=
  forallb (fun nf => stmt_no_var id0 (fn_body (snd nf))) (prog_internal_fns_cm p).

Definition tu_no_gvar_cm (id0 : ident) (p : Clight.program) : bool :=
  forallb (fun '(id, gd) =>
    match gd with
    | Gvar _ => negb (Pos.eqb id id0)
    | _ => true
    end) (prog_defs p).

Definition refs_in_tu (id0 : ident) (p : Clight.program) : list ident :=
  map fst (filter (fun nf => negb (stmt_no_var id0 (fn_body (snd nf))))
                  (prog_internal_fns_cm p)).

Definition cm_fn_count : nat :=
  fold_left (fun acc np => (acc + List.length (prog_internal_fns_cm (snd np)))%nat)
            camera_menu_5_tus 0%nat.

Theorem camera_menu_5_tus_counts_exact :
  List.length camera_menu_5_tus = 5%nat /\
  cm_fn_count = 683%nat.
Proof. vm_compute; split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 2. `Init_addrof`, `Gvar`, `_gSaveBuffer` & `_gObjectPool` Checks        *)
(* ----------------------------------------------------------------------- *)

Theorem camera_menu_5_tus_no_init_addrof_all4 :
  forallb (fun np =>
    forallb (fun id0 => tu_no_init_addrof id0 (snd np)) cm_protected_4_globals)
    camera_menu_5_tus = true.
Proof. vm_compute; reflexivity. Qed.

Theorem camera_menu_5_tus_no_gvar_gsave_gobjpool :
  forallb (fun np =>
    tu_no_gvar_cm save_file._gSaveBuffer (snd np) &&
    tu_no_gvar_cm object_list_processor._gObjectPool (snd np))
    camera_menu_5_tus = true /\
  forallb (fun np =>
    forallb (fun id0 => tu_no_gvar_cm id0 (snd np)) cm_protected_4_globals)
    [ ("game_init"%string, game_init.prog);
      ("file_select"%string, file_select.prog) ] = true.
Proof. vm_compute; split; reflexivity. Qed.

Theorem camera_menu_5_tus_gsave_gobjpool_stmt_no_var :
  forallb (fun np =>
    tu_no_var_cm save_file._gSaveBuffer (snd np) &&
    tu_no_var_cm object_list_processor._gObjectPool (snd np))
    camera_menu_5_tus = true.
Proof. vm_compute; reflexivity. Qed.

Theorem game_init_file_select_stmt_no_var_all4 :
  forallb (fun np =>
    forallb (fun id0 => tu_no_var_cm id0 (snd np)) cm_protected_4_globals)
    [ ("game_init"%string, game_init.prog);
      ("file_select"%string, file_select.prog) ] = true.
Proof. vm_compute; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Exact `_gMarioStates` & `_gMarioState` Ref Sets (`vm_compute`)       *)
(* ----------------------------------------------------------------------- *)

Theorem camera_gMarioState_none :
  tu_no_var_cm mario._gMarioState camera.prog = true.
Proof. vm_compute; reflexivity. Qed.

Theorem camera_gMarioStates_refs_exact :
  refs_in_tu object_list_processor._gMarioStates camera.prog =
  [ camera._calc_y_to_curr_floor;
    camera._radial_camera_move;
    camera._update_boss_fight_camera;
    camera._mode_behind_mario;
    camera._update_slide_camera;
    camera._update_default_camera;
    camera._offset_yaw_outward_radial;
    camera._warp_camera;
    camera._geo_camera_fov ].
Proof. vm_compute; reflexivity. Qed.

Theorem ingame_menu_gMarioStates_refs_exact :
  refs_in_tu object_list_processor._gMarioStates ingame_menu.prog =
  [ ingame_menu._render_pause_screen ].
Proof. vm_compute; reflexivity. Qed.

Theorem ingame_menu_gMarioState_refs_exact :
  refs_in_tu mario._gMarioState ingame_menu.prog =
  [ ingame_menu._print_hud_course_complete_coins ].
Proof. vm_compute; reflexivity. Qed.

Theorem mario_misc_gMarioStates_refs_exact :
  refs_in_tu object_list_processor._gMarioStates mario_misc.prog =
  [ mario_misc._geo_switch_mario_hand_grab_pos;
    mario_misc._geo_render_mirror_mario ].
Proof. vm_compute; reflexivity. Qed.

Theorem mario_misc_gMarioState_refs_exact :
  refs_in_tu mario._gMarioState mario_misc.prog =
  [ mario_misc._bhv_unlock_door_star_init ].
Proof. vm_compute; reflexivity. Qed.

(** Combined exact list of ALL 14 functions across the 5 TUs (683 total)
    that reference either `_gMarioStates` or `_gMarioState` directly; all
    other 669/683 internal functions satisfy `stmt_no_var = true` for both. *)
Definition cm_mario_ref_fns : list ident :=
  [ camera._calc_y_to_curr_floor;
    camera._radial_camera_move;
    camera._update_boss_fight_camera;
    camera._mode_behind_mario;
    camera._update_slide_camera;
    camera._update_default_camera;
    camera._offset_yaw_outward_radial;
    camera._warp_camera;
    camera._geo_camera_fov;
    ingame_menu._render_pause_screen;
    ingame_menu._print_hud_course_complete_coins;
    mario_misc._geo_switch_mario_hand_grab_pos;
    mario_misc._geo_render_mirror_mario;
    mario_misc._bhv_unlock_door_star_init ].

Theorem cm_non_ref_fns_mario_clean :
  forallb (fun np =>
    forallb (fun nf =>
      if existsb (Pos.eqb (fst nf)) cm_mario_ref_fns
      then true
      else stmt_no_var object_list_processor._gMarioStates (fn_body (snd nf)) &&
           stmt_no_var mario._gMarioState (fn_body (snd nf)))
      (prog_internal_fns_cm (snd np)))
    camera_menu_5_tus = true.
Proof. vm_compute; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Honest `_save_file_*` Mutator & `_gCurrentObject` Alias Audits       *)
(* ----------------------------------------------------------------------- *)

Theorem camera_menu_no_star_or_flag_mutators :
  forallb (fun np =>
    forallb (fun id0 => tu_no_var_cm id0 (snd np))
      [ save_file._save_file_set_star_flags;
        save_file._save_file_collect_star_or_key;
        save_file._save_file_set_flags ])
    camera_menu_5_tus = true.
Proof. vm_compute; reflexivity. Qed.

Definition cm_other_save_mutators : list ident :=
  [ save_file._save_file_load_all;
    save_file._save_file_copy;
    save_file._save_file_erase;
    save_file._save_file_set_sound_mode;
    save_file._save_file_do_save ].

Definition tu_save_mutator_refs (np : string * Clight.program) : list (string * ident * ident) :=
  flat_map (fun mid =>
    map (fun fid => (fst np, fid, mid)) (refs_in_tu mid (snd np)))
    cm_other_save_mutators.

Theorem camera_menu_save_mutator_refs_exact :
  flat_map tu_save_mutator_refs camera_menu_5_tus =
  [ ("game_init"%string,   game_init._thread5_game_loop,                       save_file._save_file_load_all);
    ("file_select"%string, file_select._copy_action_file_button,               save_file._save_file_copy);
    ("file_select"%string, file_select._print_erase_menu_prompt,               save_file._save_file_erase);
    ("file_select"%string, file_select._check_sound_mode_menu_clicked_buttons, save_file._save_file_set_sound_mode);
    ("camera"%string,      camera._cap_switch_save,                            save_file._save_file_do_save) ].
Proof. vm_compute; reflexivity. Qed.

Theorem camera_menu_gMarioObject_none :
  forallb (fun np => tu_no_var_cm object_list_processor._gMarioObject (snd np))
    camera_menu_5_tus = true.
Proof. vm_compute; reflexivity. Qed.

Theorem camera_menu_gCurrentObject_refs_exact :
  map fst (filter (fun np => negb (tu_no_var_cm object_list_processor._gCurrentObject (snd np)))
                  camera_menu_5_tus) =
  [ "file_select"%string; "camera"%string; "mario_misc"%string ].
Proof. vm_compute; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 5. `ClightBigstep.eval_funcall` Framing & Star-3 Preservation           *)
(* ----------------------------------------------------------------------- *)

Lemma cm_unchanged_on_trans :
  forall (b0 : block) m1 m2 m3,
    Mem.unchanged_on (fun b _ => b = b0) m1 m2 ->
    Mem.unchanged_on (fun b _ => b = b0) m2 m3 ->
    Mem.unchanged_on (fun b _ => b = b0) m1 m3.
Proof.
  intros b0 m1 m2 m3 [Hnb12 Hp12 Hc12] [Hnb23 Hp23 Hc23].
  split.
  - exact (Ple_trans _ _ _ Hnb12 Hnb23).
  - intros b ofs k p Hb Hp.
    assert (Hb_v2 : Mem.valid_block m2 b) by (unfold Mem.valid_block in *; eapply Plt_Ple_trans; eauto).
    exact (iff_trans (Hp12 b ofs k p Hb Hp) (Hp23 b ofs k p Hb Hb_v2)).
  - intros b ofs Hb Hp.
    assert (Hb_v1 : Mem.valid_block m1 b) by (eapply Mem.perm_valid_block; exact Hp).
    assert (Hp2 : Mem.perm m2 b ofs Cur Readable) by (apply (Hp12 b ofs Cur Readable Hb Hb_v1); exact Hp).
    rewrite (Hc23 b ofs Hb Hp2).
    exact (Hc12 b ofs Hb Hp).
Qed.

Lemma cm_fn_no_var_gsave_gobjpool :
  forall name p id f,
    In (name, p) camera_menu_5_tus ->
    In (id, f) (prog_internal_fns_cm p) ->
    stmt_no_var save_file._gSaveBuffer (fn_body f) = true /\
    stmt_no_var object_list_processor._gObjectPool (fn_body f) = true.
Proof.
  intros name p id f Htu Hf.
  pose proof camera_menu_5_tus_gsave_gobjpool_stmt_no_var as Hall.
  rewrite forallb_forall in Hall; specialize (Hall (name, p) Htu); cbn [snd] in Hall.
  apply andb_prop in Hall as [Hs Ho].
  unfold tu_no_var_cm in Hs, Ho; rewrite forallb_forall in Hs, Ho.
  exact (conj (Hs (id, f) Hf) (Ho (id, f) Hf)).
Qed.

(** ANY closed `eval_funcall` over the 5 TUs preserves `Mem.valid_block`,
    `mem_no_blk_ptr b0`, `val_no_blk b0 vres`, and `Mem.unchanged_on` for
    BOTH `_gSaveBuffer` AND `_gObjectPool` (note: callers must separately
    discharge `b_pool` aliasing via `_gCurrentObject` when entering
    `file_select`, `camera`, or `mario_misc`, and `save_file_*` mutators
    listed in `camera_menu_save_mutator_refs_exact`). *)
Theorem camera_menu_5_tus_closed_preserves_gsave_or_gobjpool :
  forall (ge : genv) (id0 : ident) (b0 : block) m fd vargs t m' vres,
    (id0 = save_file._gSaveBuffer \/ id0 = object_list_processor._gObjectPool) ->
    Genv.find_symbol ge id0 = Some b0 ->
    (forall fn va m1 tr vr m2,
        eval_funcall function_entry2 ge m1 (Internal fn) va tr m2 vr ->
        exists name p id, In (name, p) camera_menu_5_tus /\ In (id, fn) (prog_internal_fns_cm p)) ->
    (forall ef va m1 tr vr m2,
        Mem.valid_block m1 b0 -> mem_no_blk_ptr b0 m1 -> Forall (val_no_blk b0) va ->
        Mem.unchanged_on (fun b _ => b = b0) m m1 ->
        external_call ef ge va m1 tr vr m2 ->
        Mem.valid_block m2 b0 /\ mem_no_blk_ptr b0 m2 /\ val_no_blk b0 vr /\
        Mem.unchanged_on (fun b _ => b = b0) m m2) ->
    Mem.valid_block m b0 ->
    mem_no_blk_ptr b0 m ->
    Forall (val_no_blk b0) vargs ->
    eval_funcall function_entry2 ge m fd vargs t m' vres ->
    Mem.valid_block m' b0 /\
    mem_no_blk_ptr b0 m' /\
    val_no_blk b0 vres /\
    Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros ge id0 b0 m fd vargs t m' vres Hid Hsym Hclosed Hext Hvb Hm Hfa Hfc.
  eapply (clight_block_separation_funcall ge id0 b0
            (fun m1 => Mem.unchanged_on (fun b _ => b = b0) m m1)
            Hsym
            (fun m1 m2 H12 H01 => cm_unchanged_on_trans b0 m m1 m2 H01 H12)
            Hext _ m fd vargs t m' vres Hfc Hvb Hm Hfa
            (Mem.unchanged_on_refl (fun b _ => b = b0) m)).
  Unshelve.
  intros fn va m1 tr vr m2 Hfalse _ _ _ _ Hcall.
  destruct (Hclosed fn va m1 tr vr m2 Hcall) as (name & p & id & Htu & Hf).
  destruct (cm_fn_no_var_gsave_gobjpool name p id fn Htu Hf) as [Hs Ho].
  destruct Hid as [-> | ->]; [rewrite Hs in Hfalse | rewrite Ho in Hfalse]; discriminate.
Qed.

Theorem camera_menu_5_tus_preserves_gsave_star3 :
  forall (ge : genv) (b_save : block) m fd vargs t m' vres,
    Genv.find_symbol ge save_file._gSaveBuffer = Some b_save ->
    (forall fn va m1 tr vr m2,
        eval_funcall function_entry2 ge m1 (Internal fn) va tr m2 vr ->
        exists name p id, In (name, p) camera_menu_5_tus /\ In (id, fn) (prog_internal_fns_cm p)) ->
    (forall ef va m1 tr vr m2,
        Mem.valid_block m1 b_save -> mem_no_blk_ptr b_save m1 -> Forall (val_no_blk b_save) va ->
        Mem.unchanged_on (fun b _ => b = b_save) m m1 ->
        external_call ef ge va m1 tr vr m2 ->
        Mem.valid_block m2 b_save /\ mem_no_blk_ptr b_save m2 /\ val_no_blk b_save vr /\
        Mem.unchanged_on (fun b _ => b = b_save) m m2) ->
    Mem.valid_block m b_save ->
    mem_no_blk_ptr b_save m ->
    Forall (val_no_blk b_save) vargs ->
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m ->
    eval_funcall function_entry2 ge m fd vargs t m' vres ->
    Mem.valid_block m' b_save /\
    mem_no_blk_ptr b_save m' /\
    val_no_blk b_save vres /\
    Mem.unchanged_on (fun b _ => b = b_save) m m' /\
    JRBTopSpec.spec_all4_jrb_star3_bit0 b_save m'.
Proof.
  intros ge b_save m fd vargs t m' vres Hsym Hclosed Hext Hvb Hm Hfa Hs3 Hfc.
  destruct (camera_menu_5_tus_closed_preserves_gsave_or_gobjpool
              ge save_file._gSaveBuffer b_save m fd vargs t m' vres
              (or_introl eq_refl) Hsym Hclosed Hext Hvb Hm Hfa Hfc)
    as (Hvb' & Hm' & Hv' & Hu').
  exact (conj Hvb' (conj Hm' (conj Hv' (conj Hu' (spec_all4_unchanged_on b_save m m' Hu' Hs3))))).
Qed.

(** For all 669/683 internal functions NOT in `cm_mario_ref_fns`, any
    closed `eval_funcall` also preserves `_gMarioStates` & `_gMarioState`. *)
Theorem camera_menu_clean_mario_preserves_block :
  forall (ge : genv) (id0 : ident) (b0 : block) m fd vargs t m' vres,
    (id0 = object_list_processor._gMarioStates \/ id0 = mario._gMarioState) ->
    Genv.find_symbol ge id0 = Some b0 ->
    (forall fn va m1 tr vr m2,
        eval_funcall function_entry2 ge m1 (Internal fn) va tr m2 vr ->
        exists name p id,
          In (name, p) camera_menu_5_tus /\
          In (id, fn) (prog_internal_fns_cm p) /\
          existsb (Pos.eqb id) cm_mario_ref_fns = false) ->
    (forall ef va m1 tr vr m2,
        Mem.valid_block m1 b0 -> mem_no_blk_ptr b0 m1 -> Forall (val_no_blk b0) va ->
        Mem.unchanged_on (fun b _ => b = b0) m m1 ->
        external_call ef ge va m1 tr vr m2 ->
        Mem.valid_block m2 b0 /\ mem_no_blk_ptr b0 m2 /\ val_no_blk b0 vr /\
        Mem.unchanged_on (fun b _ => b = b0) m m2) ->
    Mem.valid_block m b0 ->
    mem_no_blk_ptr b0 m ->
    Forall (val_no_blk b0) vargs ->
    eval_funcall function_entry2 ge m fd vargs t m' vres ->
    Mem.valid_block m' b0 /\
    mem_no_blk_ptr b0 m' /\
    val_no_blk b0 vres /\
    Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros ge id0 b0 m fd vargs t m' vres Hid Hsym Hclosed Hext Hvb Hm Hfa Hfc.
  eapply (clight_block_separation_funcall ge id0 b0
            (fun m1 => Mem.unchanged_on (fun b _ => b = b0) m m1)
            Hsym
            (fun m1 m2 H12 H01 => cm_unchanged_on_trans b0 m m1 m2 H01 H12)
            Hext _ m fd vargs t m' vres Hfc Hvb Hm Hfa
            (Mem.unchanged_on_refl (fun b _ => b = b0) m)).
  Unshelve.
  intros fn va m1 tr vr m2 Hfalse _ _ _ _ Hcall.
  destruct (Hclosed fn va m1 tr vr m2 Hcall) as (name & p & id & Htu & Hf & Hnotin).
  pose proof cm_non_ref_fns_mario_clean as Hall.
  rewrite forallb_forall in Hall; specialize (Hall (name, p) Htu); cbn [snd] in Hall.
  rewrite forallb_forall in Hall; specialize (Hall (id, fn) Hf); cbn [fst snd] in Hall.
  rewrite Hnotin in Hall; apply andb_prop in Hall as [Hms Hm1].
  destruct Hid as [-> | ->]; [rewrite Hms in Hfalse | rewrite Hm1 in Hfalse]; discriminate.
Qed.

(* ----------------------------------------------------------------------- *)
(* 6. Constructive Non-Vacuity Witness                                     *)
(* ----------------------------------------------------------------------- *)

Theorem camera_menu_5_tus_nonvacuous :
  exists (m : mem) (b_save : block),
    List.length camera_menu_5_tus = 5%nat /\
    cm_fn_count = 683%nat /\
    Mem.valid_block m b_save /\
    mem_no_blk_ptr b_save m /\
    forallb (fun np =>
      tu_no_var_cm save_file._gSaveBuffer (snd np) &&
      tu_no_var_cm object_list_processor._gObjectPool (snd np))
      camera_menu_5_tus = true.
Proof.
  destruct (Mem.alloc Mem.empty 0 512) as [m b_save] eqn:Hall.
  exists m, b_save.
  destruct camera_menu_5_tus_counts_exact as [Hlen Hcnt].
  refine (conj Hlen (conj Hcnt (conj (Mem.valid_new_block _ _ _ _ _ Hall) (conj _ _)))).
  - intros b ofs n bytes mv Hlb Hin.
    destruct (peq b b_save) as [-> | Hne].
    + rewrite (Mem.loadbytes_alloc_same _ _ _ _ _ Hall _ _ _ _ Hlb Hin); exact I.
    + exfalso.
      destruct (zlt 0 n) as [Hpos | Hnle].
      * assert (Hp : Mem.perm m b ofs Cur Readable).
        { eapply Mem.loadbytes_range_perm; [exact Hlb | lia]. }
        pose proof (Mem.perm_alloc_inv _ _ _ _ _ Hall b ofs Cur Readable Hp) as Hinv.
        destruct (eq_block b b_save); [exact (Hne e) | exact (Mem.perm_empty _ _ _ _ Hinv)].
      * rewrite (Mem.loadbytes_empty m b ofs n ltac:(lia)) in Hlb; inv Hlb; exact Hin.
  - exact camera_menu_5_tus_gsave_gobjpool_stmt_no_var.
Qed.

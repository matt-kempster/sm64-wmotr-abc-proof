(* ======================================================================= *)
(* DrawHud.v (unwired: waits for the drawing calls in the frame,             *)
(* docs/drawing-plan.md) -- DrawWalk's table for the HUD, the text glyphs    *)
(* and the frame ends.                                                       *)
(* ======================================================================= *)
From Coq Require Import String ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require hud print ingame_menu game_init memory.
From SM64.Generated Require libultra_guMtxF2L libultra_guNormalize libultra_guOrthoF libultra_guRotateF libultra_guScaleF libultra_guTranslateF
  libultra_sinf libultra_cosf.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

(* written by the SP callees that have no C here: exec_display_list, the two profiler calls, osViSwapBuffer (through __osViNext) *)
Definition XG : list ident := Eval vm_compute in map ident_of_string ["sCurrentDisplaySPTask"; "sNextDisplaySPTask"; "gIntrMesgQueue"; "gIntrMesgBuf"; "gProfilerFrameData"; "gCurrentFrameIndex1"; "gProfilerMode"; "sViContexts"]%string.
Definition WP : list ident := [game_init._gGfxPools].
Definition WG : list ident := [
  game_init._gGfxPools; hud._sPowerMeterHUD; hud._sPowerMeterStoredHealth; hud._sPowerMeterVisibleTimer;
  game_init._sRenderedFramebuffer; game_init._sRenderingFramebuffer; game_init._gGlobalTimer;
  game_init._gMainReceivedMesg; game_init._gGameVblankQueue; game_init._gGfxVblankQueue] ++ XG.
Definition PG : list ident := [game_init._gDisplayListHead; game_init._gGfxPoolEnd; game_init._gGfxPool; game_init._gGfxSPTask].
Definition NG : list ident := [game_init._gGoddardVblankCallback].
Definition STR : list ident := [hud.___stringlit_1; hud.___stringlit_2; hud.___stringlit_3; hud.___stringlit_4; hud.___stringlit_5;
  hud.___stringlit_6; hud.___stringlit_7; hud.___stringlit_8; hud.___stringlit_9].
(* what the HUD passes to print_text_fmt_int *)
Definition STRF : list ident := [hud.___stringlit_3; hud.___stringlit_8; hud.___stringlit_9].
(* walked by hand (DrawText) *)
Definition HP : list (ident * list acls) := [
  (print._print_text, [Any; Any; At STR]); (print._print_text_fmt_int, [Any; Any; At STRF; Any])].
(* no body in generated/; sqrtf is one machine instruction *)
Definition SQ : list (ident * list acls) := [(libultra_guNormalize._sqrtf, [Any])].
Definition SP : list (ident * list acls) := [
  (game_init._osRecvMesg, [At [game_init._gGameVblankQueue; game_init._gGfxVblankQueue]; At [game_init._gMainReceivedMesg]; Any]);
  (game_init._exec_display_list, [Good]); (game_init._osViSwapBuffer, [Any]); (game_init._profiler_log_thread5_time, [Any]);
  (game_init._draw_profiler, [])] ++ SQ.
Definition r0 (f : Clight.function) : row := {| r_f := f; r_gp := []; r_rg := false; r_nl := [] |}.
Definition rp (f : Clight.function) (gp : list ident) (rg : bool) (nl : list ident) : row := {| r_f := f; r_gp := gp; r_rg := rg; r_nl := nl |}.
(* the matrix calls: each writes the matrix it is given and its own locals *)
Definition Tg : tab := [
  (libultra_guMtxF2L._guMtxF2L, rp libultra_guMtxF2L.f_guMtxF2L [libultra_guMtxF2L._mf; libultra_guMtxF2L._m] false []);
  (libultra_guMtxF2L._guMtxIdentF, rp libultra_guMtxF2L.f_guMtxIdentF [libultra_guMtxF2L._mf] false []);
  (libultra_guNormalize._guNormalize, rp libultra_guNormalize.f_guNormalize [libultra_guNormalize._x; libultra_guNormalize._y; libultra_guNormalize._z] false []);
  (libultra_guOrthoF._guOrthoF, rp libultra_guOrthoF.f_guOrthoF [libultra_guOrthoF._m] false []);
  (libultra_guOrthoF._guOrtho, rp libultra_guOrthoF.f_guOrtho [libultra_guOrthoF._m] false []);
  (libultra_guRotateF._guRotateF, rp libultra_guRotateF.f_guRotateF [libultra_guRotateF._m] false []);
  (libultra_guRotateF._guRotate, rp libultra_guRotateF.f_guRotate [libultra_guRotateF._m] false []);
  (libultra_guScaleF._guScaleF, rp libultra_guScaleF.f_guScaleF [libultra_guScaleF._mf] false []);
  (libultra_guScaleF._guScale, rp libultra_guScaleF.f_guScale [libultra_guScaleF._m] false []);
  (libultra_guTranslateF._guTranslateF, rp libultra_guTranslateF.f_guTranslateF [libultra_guTranslateF._m] false []);
  (libultra_guTranslateF._guTranslate, rp libultra_guTranslateF.f_guTranslate [libultra_guTranslateF._m] false []);
  (libultra_sinf._sinf, r0 libultra_sinf.f_sinf); (libultra_cosf._cosf, r0 libultra_cosf.f_cosf)].
Definition T : tab := [
  (hud._animate_power_meter_deemphasizing, r0 hud.f_animate_power_meter_deemphasizing);
  (hud._animate_power_meter_emphasized, r0 hud.f_animate_power_meter_emphasized);
  (hud._animate_power_meter_hiding, r0 hud.f_animate_power_meter_hiding);
  (hud._handle_power_meter_actions, r0 hud.f_handle_power_meter_actions);
  (hud._render_dl_power_meter, r0 hud.f_render_dl_power_meter);
  (hud._render_hud, r0 hud.f_render_hud);
  (hud._render_hud_camera_status, r0 hud.f_render_hud_camera_status);
  (hud._render_hud_coins, r0 hud.f_render_hud_coins);
  (hud._render_hud_keys, r0 hud.f_render_hud_keys);
  (hud._render_hud_mario_lives, r0 hud.f_render_hud_mario_lives);
  (hud._render_hud_power_meter, r0 hud.f_render_hud_power_meter);
  (hud._render_hud_small_tex_lut, r0 hud.f_render_hud_small_tex_lut);
  (hud._render_hud_stars, r0 hud.f_render_hud_stars);
  (hud._render_hud_tex_lut, r0 hud.f_render_hud_tex_lut);
  (hud._render_hud_timer, r0 hud.f_render_hud_timer);
  (hud._render_power_meter_health_segment, r0 hud.f_render_power_meter_health_segment);
  (print._add_glyph_texture, r0 print.f_add_glyph_texture);
  (print._char_to_glyph_index, r0 print.f_char_to_glyph_index);
  (print._clip_to_bounds, rp print.f_clip_to_bounds [print._x; print._y] false []);
  (print._int_pow, r0 print.f_int_pow);
  (print._render_textrect, r0 print.f_render_textrect);
  (print._parse_width_field, rp print.f_parse_width_field [print._srcIndex; print._width; print._zeroPad] false []);
  (game_init._create_gfx_task_structure, r0 game_init.f_create_gfx_task_structure);
  (game_init._display_and_vsync, rp game_init.f_display_and_vsync [] false [game_init._t'9]);
  (game_init._draw_screen_borders, r0 game_init.f_draw_screen_borders);
  (game_init._end_master_display_list, r0 game_init.f_end_master_display_list);
  (game_init._init_rcp, r0 game_init.f_init_rcp);
  (game_init._init_rdp, r0 game_init.f_init_rdp);
  (game_init._init_rsp, r0 game_init.f_init_rsp);
  (game_init._init_z_buffer, r0 game_init.f_init_z_buffer);
  (game_init._select_framebuffer, r0 game_init.f_select_framebuffer);
  (memory._alloc_display_list, rp memory.f_alloc_display_list [] true []);
  (memory._move_segment_table_to_dmem, r0 memory.f_move_segment_table_to_dmem);
  (memory._segmented_to_virtual, r0 memory.f_segmented_to_virtual);
  (ingame_menu._create_dl_identity_matrix, r0 ingame_menu.f_create_dl_identity_matrix);
  (ingame_menu._create_dl_ortho_matrix, r0 ingame_menu.f_create_dl_ortho_matrix);
  (ingame_menu._create_dl_rotation_matrix, r0 ingame_menu.f_create_dl_rotation_matrix);
  (ingame_menu._create_dl_translation_matrix, r0 ingame_menu.f_create_dl_translation_matrix);
  (ingame_menu._render_hud_cannon_reticle, r0 ingame_menu.f_render_hud_cannon_reticle)] ++ Tg.
Lemma T_bad : tab_bad WG PG NG (HP ++ SP) T = [].
Proof. vm_compute. reflexivity. Qed.
Lemma T_chk : tab_chk WG PG NG (HP ++ SP) T = true.
Proof. vm_compute. reflexivity. Qed.

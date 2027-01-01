(* ======================================================================= *)
(* DrawHud.v (unwired: waits for the drawing calls in the frame,             *)
(* docs/drawing-plan.md) -- DrawWalk's table for the HUD, the text glyphs,   *)
(* the frame ends, the matrix calls (Tg), the shadows (Tsh) and the screen transitions (Ttr). *)
(* ======================================================================= *)
From Coq Require Import String ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require hud print ingame_menu game_init memory.
From SM64.Generated Require libultra_guMtxF2L libultra_guNormalize libultra_guOrthoF libultra_guRotateF libultra_guScaleF libultra_guTranslateF
  libultra_sinf libultra_cosf libultra_osViSwapBuffer.
From SM64.Generated Require shadow surface_collision math_util geo_misc screen_transition.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

(* written by the SP callees that have no C here: exec_display_list, the two profiler calls; sViContexts by osViSwapBuffer (DrawVi) *)
Definition XG : list ident := Eval vm_compute in map ident_of_string ["sCurrentDisplaySPTask"; "sNextDisplaySPTask"; "gIntrMesgQueue"; "gIntrMesgBuf"; "gProfilerFrameData"; "gCurrentFrameIndex1"; "gProfilerMode"; "sViContexts"]%string.
Definition WP : list ident := [game_init._gGfxPools].
Definition WG : list ident := [
  game_init._gGfxPools; hud._sPowerMeterHUD; hud._sPowerMeterStoredHealth; hud._sPowerMeterVisibleTimer;
  game_init._sRenderedFramebuffer; game_init._sRenderingFramebuffer; game_init._gGlobalTimer;
  game_init._gMainReceivedMesg; game_init._gGameVblankQueue; game_init._gGfxVblankQueue;
  shadow._gShadowAboveWaterOrLava; shadow._gMarioOnIceOrCarpet; shadow._sMarioOnFlyingCarpet; shadow._sSurfaceTypeBelowShadow;
  surface_collision._gNumCalls; surface_collision._gNumFindFloorMisses; surface_collision._gFindFloorIncludeSurfaceIntangible;
  surface_collision._sFloorGeo; screen_transition._sTransitionColorFadeCount; screen_transition._sTransitionTextureFadeCount] ++ XG.
Definition PG : list ident := [game_init._gDisplayListHead; game_init._gGfxPoolEnd; game_init._gGfxPool; game_init._gGfxSPTask].
Definition NG : list ident := [game_init._gGoddardVblankCallback].
Definition STR : list ident := [hud.___stringlit_1; hud.___stringlit_2; hud.___stringlit_3; hud.___stringlit_4; hud.___stringlit_5;
  hud.___stringlit_6; hud.___stringlit_7; hud.___stringlit_8; hud.___stringlit_9].
(* what the HUD passes to print_text_fmt_int *)
Definition STRF : list ident := [hud.___stringlit_3; hud.___stringlit_8; hud.___stringlit_9].
(* walked by hand (DrawText, DrawVi) *)
Definition HP : list (ident * list acls) := [
  (print._print_text, [Any; Any; At STR]); (print._print_text_fmt_int, [Any; Any; At STRF; Any]);
  (game_init._osViSwapBuffer, [Any])].
(* no body in generated/; sqrtf is one machine instruction, the two interrupt calls set a CPU register *)
Definition SQ : list (ident * list acls) := [(libultra_guNormalize._sqrtf, [Any])].
Definition SP : list (ident * list acls) := [
  (game_init._osRecvMesg, [At [game_init._gGameVblankQueue; game_init._gGfxVblankQueue]; At [game_init._gMainReceivedMesg]; Any]);
  (game_init._exec_display_list, [Good]); (game_init._profiler_log_thread5_time, [Any]);
  (game_init._draw_profiler, []);
  (libultra_osViSwapBuffer.___osDisableInt, []); (libultra_osViSwapBuffer.___osRestoreInt, [Any])] ++ SQ.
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
(* the shadows: entry create_shadow_below_xyz *)
Definition Tsh : tab := [
  (shadow._rotate_rectangle, rp shadow.f_rotate_rectangle [shadow._newZ; shadow._newX] false []);
  (shadow._atan2_deg, r0 shadow.f_atan2_deg);
  (shadow._scale_shadow_with_distance, r0 shadow.f_scale_shadow_with_distance);
  (shadow._disable_shadow_with_distance, r0 shadow.f_disable_shadow_with_distance);
  (shadow._dim_shadow_with_distance, r0 shadow.f_dim_shadow_with_distance);
  (shadow._get_water_level_below_shadow, rp shadow.f_get_water_level_below_shadow [shadow._s] false []);
  (shadow._init_shadow, rp shadow.f_init_shadow [shadow._s] false []);
  (shadow._get_texture_coords_9_vertices, rp shadow.f_get_texture_coords_9_vertices [shadow._textureX; shadow._textureY] false []);
  (shadow._get_texture_coords_4_vertices, rp shadow.f_get_texture_coords_4_vertices [shadow._textureX; shadow._textureY] false []);
  (shadow._make_shadow_vertex_at_xyz, rp shadow.f_make_shadow_vertex_at_xyz [shadow._vertices] false []);
  (shadow._extrapolate_vertex_y_position, r0 shadow.f_extrapolate_vertex_y_position);
  (shadow._get_vertex_coords, rp shadow.f_get_vertex_coords [shadow._xCoord; shadow._zCoord] false []);
  (shadow._calculate_vertex_xyz, rp shadow.f_calculate_vertex_xyz [shadow._xPosVtx; shadow._yPosVtx; shadow._zPosVtx] false []);
  (shadow._floor_local_tilt, r0 shadow.f_floor_local_tilt);
  (shadow._make_shadow_vertex, rp shadow.f_make_shadow_vertex [shadow._vertices] false []);
  (shadow._add_shadow_to_display_list, rp shadow.f_add_shadow_to_display_list [shadow._displayListHead] false []);
  (shadow._linearly_interpolate_solidity_positive, rp shadow.f_linearly_interpolate_solidity_positive [shadow._s] false []);
  (shadow._linearly_interpolate_solidity_negative, rp shadow.f_linearly_interpolate_solidity_negative [shadow._s] false []);
  (shadow._correct_shadow_solidity_for_animations, rp shadow.f_correct_shadow_solidity_for_animations [shadow._shadow] false []);
  (shadow._correct_lava_shadow_height, rp shadow.f_correct_lava_shadow_height [shadow._s] false []);
  (shadow._create_shadow_player, r0 shadow.f_create_shadow_player);
  (shadow._create_shadow_circle_9_verts, r0 shadow.f_create_shadow_circle_9_verts);
  (shadow._create_shadow_circle_4_verts, r0 shadow.f_create_shadow_circle_4_verts);
  (shadow._create_shadow_circle_assuming_flat_ground, r0 shadow.f_create_shadow_circle_assuming_flat_ground);
  (shadow._create_shadow_rectangle, r0 shadow.f_create_shadow_rectangle);
  (shadow._get_shadow_height_solidity, rp shadow.f_get_shadow_height_solidity [shadow._shadowHeight; shadow._solidity] false []);
  (shadow._create_shadow_square, r0 shadow.f_create_shadow_square);
  (shadow._create_shadow_hardcoded_rectangle, r0 shadow.f_create_shadow_hardcoded_rectangle);
  (shadow._create_shadow_below_xyz, r0 shadow.f_create_shadow_below_xyz);
  (surface_collision._find_floor, rp surface_collision.f_find_floor [surface_collision._pfloor] false []);
  (surface_collision._find_floor_from_list, rp surface_collision.f_find_floor_from_list [surface_collision._pheight] false []);
  (surface_collision._find_floor_height_and_data, rp surface_collision.f_find_floor_height_and_data [surface_collision._floorGeo] false []);
  (surface_collision._find_water_level, r0 surface_collision.f_find_water_level);
  (math_util._atan2s, r0 math_util.f_atan2s);
  (math_util._atan2_lookup, r0 math_util.f_atan2_lookup);
  (geo_misc._make_vertex, rp geo_misc.f_make_vertex [geo_misc._vtx] false []);
  (geo_misc._round_float, r0 geo_misc.f_round_float)].
(* the screen transitions: entry render_screen_transition *)
Definition Ttr : tab := [
  (screen_transition._set_and_reset_transition_fade_timer, r0 screen_transition.f_set_and_reset_transition_fade_timer);
  (screen_transition._set_transition_color_fade_alpha, r0 screen_transition.f_set_transition_color_fade_alpha);
  (screen_transition._vertex_transition_color, rp screen_transition.f_vertex_transition_color [] true []);
  (screen_transition._dl_transition_color, r0 screen_transition.f_dl_transition_color);
  (screen_transition._render_fade_transition_from_color, r0 screen_transition.f_render_fade_transition_from_color);
  (screen_transition._render_fade_transition_into_color, r0 screen_transition.f_render_fade_transition_into_color);
  (screen_transition._calc_tex_transition_radius, r0 screen_transition.f_calc_tex_transition_radius);
  (screen_transition._calc_tex_transition_time, r0 screen_transition.f_calc_tex_transition_time);
  (screen_transition._convert_tex_transition_angle_to_pos, r0 screen_transition.f_convert_tex_transition_angle_to_pos);
  (screen_transition._center_tex_transition_x, r0 screen_transition.f_center_tex_transition_x);
  (screen_transition._center_tex_transition_y, r0 screen_transition.f_center_tex_transition_y);
  (screen_transition._make_tex_transition_vertex, rp screen_transition.f_make_tex_transition_vertex [screen_transition._verts] false []);
  (screen_transition._load_tex_transition_vertex, rp screen_transition.f_load_tex_transition_vertex [screen_transition._verts] false []);
  (screen_transition._render_textured_transition, r0 screen_transition.f_render_textured_transition);
  (screen_transition._render_screen_transition, r0 screen_transition.f_render_screen_transition)].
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
  (ingame_menu._render_hud_cannon_reticle, r0 ingame_menu.f_render_hud_cannon_reticle)] ++ Tg ++ Tsh ++ Ttr.
Lemma T_bad : tab_bad WG PG NG (HP ++ SP) T = [].
Proof. vm_compute. reflexivity. Qed.
Lemma T_chk : tab_chk WG PG NG (HP ++ SP) T = true.
Proof. vm_compute. reflexivity. Qed.
Lemma Tg_chk : tab_chk WG PG NG SQ Tg = true.
Proof. vm_compute. reflexivity. Qed.

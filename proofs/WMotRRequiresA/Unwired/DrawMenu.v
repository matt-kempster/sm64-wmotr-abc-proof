(* ======================================================================= *)
(* DrawMenu.v (unwired: waits for the drawing calls in the frame,            *)
(* docs/drawing-plan.md) -- DrawWalk's table for the pause menu, the course- *)
(* complete screen, the dialogs, the cutscene messages and the credits.       *)
(* By contract: the matrix calls (libultra), the sound calls, and two camera  *)
(* calls: set_cam_angle writes one bit of gCameraMovementFlags, and           *)
(* trigger_cutscene_dialog writes sObjectCutscene unless its argument is 2;   *)
(* and print_hud_course_complete_coins, which writes gMarioState->numLives.   *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require ingame_menu game_init memory camera level_update save_file audio_external mario_actions_cutscene.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk DrawHud.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

Definition WGm : list ident := [
  game_init._gGfxPools; camera._sCameraSoundFlags; camera._sSelectionFlags; ingame_menu._gCourseCompleteCoins;
  ingame_menu._gCourseCompleteCoinsEqual; ingame_menu._gCourseCompleteScreenTimer; ingame_menu._gCutsceneMsgFade;
  ingame_menu._gCutsceneMsgIndex; ingame_menu._gCutsceneMsgTimer; ingame_menu._gDialogBoxAngle; ingame_menu._gDialogBoxScale;
  ingame_menu._gDialogCameraAngleIndex; ingame_menu._gDialogID; ingame_menu._gDialogPageStartStrIndex;
  ingame_menu._gDialogResponse; ingame_menu._gDialogScrollOffsetY; ingame_menu._gDialogWithChoice; ingame_menu._gHudFlash;
  ingame_menu._gLastDialogLineNum; ingame_menu._gMenuHoldKeyIndex; ingame_menu._gMenuHoldKeyTimer; ingame_menu._gMenuLineNum;
  ingame_menu._gMenuMode; ingame_menu._gMenuState; ingame_menu._gMenuTextAlpha; ingame_menu._gMenuTextColorTransTimer;
  ingame_menu._gNextDialogPageStartStrIndex; level_update._sTransitionTimer; level_update._sTransitionUpdate;
  mario_actions_cutscene._sDispCreditsEntry].
Definition PGm : list ident := [game_init._gDisplayListHead; game_init._gGfxPoolEnd].
Definition AUD : list (ident * list acls) := [
  (audio_external._play_dialog_sound, [Any]); (audio_external._play_music, [Any; Any; Any]);
  (audio_external._play_race_fanfare, []); (audio_external._play_sound, [Any; At [ingame_menu._gGlobalSoundSource]]);
  (audio_external._play_star_fanfare, []); (audio_external._seq_player_fade_out, [Any; Any]);
  (audio_external._seq_player_unlower_volume, [Any; Any])].
Definition SP0 : list (ident * list acls) := [
  (ingame_menu._guOrtho, [Good; Any; Any; Any; Any; Any; Any; Any]); (ingame_menu._guTranslate, [Good; Any; Any; Any]);
  (ingame_menu._guScale, [Good; Any; Any; Any]); (ingame_menu._guRotate, [Good; Any; Any; Any; Any])] ++ AUD.
Definition SPm : list (ident * list acls) := [
  (camera._set_cam_angle, [Any]); (camera._trigger_cutscene_dialog, [Is (Int.repr 2)]);
  (ingame_menu._print_hud_course_complete_coins, [Any; Any])] ++ SP0.
Definition Tm : tab := [
  (camera._cam_select_alt_mode, r0 camera.f_cam_select_alt_mode);
  (ingame_menu._ascii_to_credits_char, r0 ingame_menu.f_ascii_to_credits_char);
  (ingame_menu._change_and_flash_dialog_text_color_lines, r0 ingame_menu.f_change_and_flash_dialog_text_color_lines);
  (ingame_menu._change_dialog_camera_angle, r0 ingame_menu.f_change_dialog_camera_angle);
  (ingame_menu._create_dl_identity_matrix, r0 ingame_menu.f_create_dl_identity_matrix);
  (ingame_menu._create_dl_ortho_matrix, r0 ingame_menu.f_create_dl_ortho_matrix);
  (ingame_menu._create_dl_rotation_matrix, r0 ingame_menu.f_create_dl_rotation_matrix);
  (ingame_menu._create_dl_scale_matrix, r0 ingame_menu.f_create_dl_scale_matrix);
  (ingame_menu._create_dl_translation_matrix, r0 ingame_menu.f_create_dl_translation_matrix);
  (ingame_menu._dl_rgba16_begin_cutscene_msg_fade, r0 ingame_menu.f_dl_rgba16_begin_cutscene_msg_fade);
  (ingame_menu._dl_rgba16_stop_cutscene_msg_fade, r0 ingame_menu.f_dl_rgba16_stop_cutscene_msg_fade);
  (ingame_menu._do_cutscene_handler, r0 ingame_menu.f_do_cutscene_handler);
  (ingame_menu._ensure_nonnegative, r0 ingame_menu.f_ensure_nonnegative);
  (ingame_menu._get_str_x_pos_from_center, r0 ingame_menu.f_get_str_x_pos_from_center);
  (ingame_menu._get_string_width, r0 ingame_menu.f_get_string_width);
  (ingame_menu._handle_dialog_scroll_page_state, rp ingame_menu.f_handle_dialog_scroll_page_state [ingame_menu._pageState; ingame_menu._xMatrix; ingame_menu._linePos] false []);
  (ingame_menu._handle_dialog_text_and_pages, r0 ingame_menu.f_handle_dialog_text_and_pages);
  (ingame_menu._handle_menu_scrolling, rp ingame_menu.f_handle_menu_scrolling [ingame_menu._currentIndex] false []);
  (ingame_menu._handle_special_dialog_text, r0 ingame_menu.f_handle_special_dialog_text);
  (ingame_menu._highlight_last_course_complete_stars, r0 ingame_menu.f_highlight_last_course_complete_stars);
  (ingame_menu._int_to_str, rp ingame_menu.f_int_to_str [ingame_menu._dst] false []);
  (ingame_menu._play_star_fanfare_and_flash_hud, r0 ingame_menu.f_play_star_fanfare_and_flash_hud);
  (ingame_menu._print_animated_red_coin, r0 ingame_menu.f_print_animated_red_coin);
  (ingame_menu._print_credits_str_ascii, r0 ingame_menu.f_print_credits_str_ascii);
  (ingame_menu._print_credits_string, r0 ingame_menu.f_print_credits_string);
  (ingame_menu._print_generic_string, r0 ingame_menu.f_print_generic_string);
  (ingame_menu._print_hud_course_complete_string, r0 ingame_menu.f_print_hud_course_complete_string);
  (ingame_menu._print_hud_lut_string, r0 ingame_menu.f_print_hud_lut_string);
  (ingame_menu._print_hud_my_score_coins, r0 ingame_menu.f_print_hud_my_score_coins);
  (ingame_menu._print_hud_my_score_stars, r0 ingame_menu.f_print_hud_my_score_stars);
  (ingame_menu._print_hud_pause_colorful_str, r0 ingame_menu.f_print_hud_pause_colorful_str);
  (ingame_menu._print_peach_letter_message, r0 ingame_menu.f_print_peach_letter_message);
  (ingame_menu._render_course_complete_lvl_info_and_hud_str, r0 ingame_menu.f_render_course_complete_lvl_info_and_hud_str);
  (ingame_menu._render_course_complete_screen, r0 ingame_menu.f_render_course_complete_screen);
  (ingame_menu._render_dialog_box_type, r0 ingame_menu.f_render_dialog_box_type);
  (ingame_menu._render_dialog_entries, r0 ingame_menu.f_render_dialog_entries);
  (ingame_menu._render_dialog_triangle_choice, r0 ingame_menu.f_render_dialog_triangle_choice);
  (ingame_menu._render_dialog_triangle_next, r0 ingame_menu.f_render_dialog_triangle_next);
  (ingame_menu._render_generic_char, r0 ingame_menu.f_render_generic_char);
  (ingame_menu._render_menus_and_dialogs, r0 ingame_menu.f_render_menus_and_dialogs);
  (ingame_menu._render_multi_text_string, r0 ingame_menu.f_render_multi_text_string);
  (ingame_menu._render_multi_text_string_lines, rp ingame_menu.f_render_multi_text_string_lines [ingame_menu._linePos; ingame_menu._xMatrix] false []);
  (ingame_menu._render_pause_camera_options, rp ingame_menu.f_render_pause_camera_options [ingame_menu._index] false []);
  (ingame_menu._render_pause_castle_course_stars, r0 ingame_menu.f_render_pause_castle_course_stars);
  (ingame_menu._render_pause_castle_main_strings, r0 ingame_menu.f_render_pause_castle_main_strings);
  (ingame_menu._render_pause_castle_menu_box, r0 ingame_menu.f_render_pause_castle_menu_box);
  (ingame_menu._render_pause_course_options, rp ingame_menu.f_render_pause_course_options [ingame_menu._index] false []);
  (ingame_menu._render_pause_my_score_coins, r0 ingame_menu.f_render_pause_my_score_coins);
  (ingame_menu._render_pause_red_coins, r0 ingame_menu.f_render_pause_red_coins);
  (ingame_menu._render_pause_screen, r0 ingame_menu.f_render_pause_screen);
  (ingame_menu._render_save_confirmation, rp ingame_menu.f_render_save_confirmation [ingame_menu._index] false []);
  (ingame_menu._render_star_count_dialog_text, rp ingame_menu.f_render_star_count_dialog_text [ingame_menu._xMatrix; ingame_menu._linePos] false []);
  (ingame_menu._shade_screen, r0 ingame_menu.f_shade_screen);
  (level_update._level_set_transition, r0 level_update.f_level_set_transition);
  (mario_actions_cutscene._get_credits_str_width, r0 mario_actions_cutscene.f_get_credits_str_width);
  (mario_actions_cutscene._print_displaying_credits_entry, r0 mario_actions_cutscene.f_print_displaying_credits_entry);
  (memory._alloc_display_list, rp memory.f_alloc_display_list [] true []);
  (memory._segmented_to_virtual, r0 memory.f_segmented_to_virtual);
  (save_file._get_coin_score_age, r0 save_file.f_get_coin_score_age);
  (save_file._save_file_get_course_coin_score, r0 save_file.f_save_file_get_course_coin_score);
  (save_file._save_file_get_course_star_count, r0 save_file.f_save_file_get_course_star_count);
  (save_file._save_file_get_max_coin_score, r0 save_file.f_save_file_get_max_coin_score);
  (save_file._save_file_get_star_flags, r0 save_file.f_save_file_get_star_flags);
  (save_file._save_file_get_total_star_count, r0 save_file.f_save_file_get_total_star_count)].
Lemma Tm_bad : tab_bad WGm PGm [] SPm Tm = [].
Proof. vm_compute. reflexivity. Qed.
Lemma Tm_chk : tab_chk WGm PGm [] SPm Tm = true.
Proof. vm_compute. reflexivity. Qed.
(* what print_hud_course_complete_coins calls *)
Definition T1 : tab := [
  (ingame_menu._print_hud_lut_string, r0 ingame_menu.f_print_hud_lut_string);
  (ingame_menu._print_hud_course_complete_string, r0 ingame_menu.f_print_hud_course_complete_string);
  (ingame_menu._int_to_str, rp ingame_menu.f_int_to_str [ingame_menu._dst] false []);
  (memory._segmented_to_virtual, r0 memory.f_segmented_to_virtual)].
Lemma T1_chk : tab_chk WGm PGm [] SP0 T1 = true.
Proof. vm_compute. reflexivity. Qed.

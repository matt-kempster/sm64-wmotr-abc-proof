(* OpTopScriptFull70K.v -- 70-TU ClightBigstep audit & closure for `area.f_render_game`.
   - `k70_static_audits`: exact `vm_compute` audit of ALL 7 non-leaf callees + `f_render_game`
     against `protected` (`sStack`, `priv9`, `bounds5`, `gMarioStates`, `gObjectPool`,
     `gControllers`, ROM scripts) AND `gSaveBuffer`.
   - `op_full70_set_warp_transition_rgb_writes_only`: 4th zero-call leaf (0 ABI/noblk hyps).
   - `k70_closed_preserves_blk`: generic closed-call-graph `mem_no_blk_ptr` + `unchanged_on`
     engine with optional indirect-call callback contract.
   - `op_full70_render_game_direct6_preserve`: discharges ALL 6 non-indirect callees
     (`print_displaying_credits_entry`, `render_text_labels`, `do_cutscene_handler`,
     `render_screen_transition`, `render_hud`, `render_menus_and_dialogs`) unconditionally.
   - `op_full70_render_game_preserves`: discharges `area.f_render_game` modulo ONLY the
     6 indirect `GraphNode` callback functions (7 call sites) inside `geo_process_root`.
   ZERO `Admitted`, ZERO custom axioms. *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  area level_script game_init profiler surface_collision object_list_processor save_file
  rendering_graph_node hud ingame_menu mario_actions_cutscene print screen_transition.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpSaveBufferExclusivity OpSaveChainAndFraming OpSaveFileRestA OpFull70TuCallCollapse OpLevelScriptExecLoop OpTopLevelScriptStepA OpTopLevelScriptStepB OpTopFull70Engine OpTopROTables70 OpTopScriptFull70A OpTopScriptFull70B OpTopScriptFull70H OpTopScriptFull70J.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Opaque jrb_linked_full_70 ids_to_ptree.

(* 1. Protected Globals, Closed Call-Graph Sets & Static Read-Only Checker *)
Definition k70_id (s : string) : ident := ident_of_string s.
Definition k70_prot_ids : list ident :=
  level_script._sStack :: ls70_priv9_ids ++ ls70_bounds5_ids ++
  [object_list_processor._gMarioStates; object_list_processor._gObjectPool; game_init._gControllers] ++
  ls70_linked_rom_script_ids.
Definition k70_prot_save_ids : list ident := save_file._gSaveBuffer :: k70_prot_ids.
Definition k70_pt_prot_save : PTree.t unit := ids_to_ptree k70_prot_save_ids.
Definition k70_direct6_roots : list ident :=
  [mario_actions_cutscene._print_displaying_credits_entry; print._render_text_labels;
   ingame_menu._do_cutscene_handler; screen_transition._render_screen_transition;
   hud._render_hud; ingame_menu._render_menus_and_dialogs].
Definition k70_rg_leaves : list ident :=
  [game_init._clear_framebuffer; game_init._clear_viewport;
   game_init._make_viewport_clip_rect; area._set_warp_transition_rgb].
Definition k70_ext6_ids : list ident :=
  map k70_id ["guOrtho"; "guRotate"; "guScale"; "guTranslate"; "osCreateMesgQueue"; "osInvalDCache"; "osPiStartDma"; "osRecvMesg"; "sqrtf"].
Definition k70_ext_geo_ids : list ident :=
  map k70_id ["cosf"; "guMtxF2L"; "guOrtho"; "guPerspective"; "sinf"; "sqrtf"].
Definition k70_geo_indirect_ids : list ident :=
  map k70_id ["geo_process_perspective"; "geo_process_switch"; "geo_process_camera";
              "geo_process_generated_list"; "geo_process_background"; "geo_process_held_object"].
Definition k70_direct6_ids : list ident := map k70_id
  ["add_glyph_texture"; "adjust_pos_and_print_period_char"; "alloc_bank_or_seq"; "alloc_display_list"; "alloc_ia8_text_from_i1"; "animate_power_meter_deemphasizing"; "animate_power_meter_emphasized"; "animate_power_meter_hiding"; "ascii_to_credits_char"; "atan2_lookup"; "atan2s"; "audio_dma_copy_async";
   "audio_dma_copy_immediate"; "audio_dma_partial_copy_async"; "audio_list_push_back"; "audio_list_push_front"; "audio_list_remove"; "bank_load_async"; "bank_load_immediate"; "begin_background_music_fade"; "calc_tex_transition_radius"; "calc_tex_transition_time"; "cam_select_alt_mode"; "center_tex_transition_x";
   "center_tex_transition_y"; "change_and_flash_dialog_text_color_lines"; "change_dialog_camera_angle"; "char_to_glyph_index"; "clip_to_bounds"; "convert_tex_transition_angle_to_pos"; "create_dl_identity_matrix"; "create_dl_ortho_matrix"; "create_dl_rotation_matrix"; "create_dl_scale_matrix"; "create_dl_translation_matrix"; "discard_bank";
   "discard_sequence"; "dl_rgba16_begin_cutscene_msg_fade"; "dl_rgba16_stop_cutscene_msg_fade"; "dl_transition_color"; "do_cutscene_handler"; "ensure_nonnegative"; "format_integer"; "func_8031D690"; "get_bank_or_seq"; "get_coin_score_age"; "get_credits_str_width"; "get_missing_bank";
   "get_str_x_pos_from_center_scale"; "handle_dialog_scroll_page_state"; "handle_dialog_text_and_pages"; "handle_menu_scrolling"; "handle_power_meter_actions"; "handle_special_dialog_text"; "highlight_last_course_complete_stars"; "init_sequence_player"; "int_pow"; "int_to_str"; "level_set_transition"; "load_banks_immediate";
   "load_sequence"; "load_sequence_internal"; "load_tex_transition_vertex"; "make_tex_transition_vertex"; "make_vertex"; "mem_pool_alloc"; "mem_pool_free"; "note_disable"; "note_pool_clear"; "note_set_vel_pan_reverb"; "parse_width_field"; "patch_audio_bank";
   "play_dialog_sound"; "play_music"; "play_race_fanfare"; "play_sound"; "play_star_fanfare"; "play_star_fanfare_and_flash_hud"; "print_animated_red_coin"; "print_credits_str_ascii"; "print_credits_string"; "print_displaying_credits_entry"; "print_generic_string"; "print_hud_course_complete_coins";
   "print_hud_course_complete_string"; "print_hud_lut_string"; "print_hud_my_score_coins"; "print_hud_my_score_stars"; "print_hud_pause_colorful_str"; "print_peach_letter_message"; "print_text"; "print_text_fmt_int"; "render_course_complete_lvl_info_and_hud_str"; "render_course_complete_screen"; "render_dialog_box_type"; "render_dialog_entries";
   "render_dialog_triangle_choice"; "render_dialog_triangle_next"; "render_dl_power_meter"; "render_fade_transition_from_color"; "render_fade_transition_into_color"; "render_generic_char"; "render_hud"; "render_hud_camera_status"; "render_hud_cannon_reticle"; "render_hud_coins"; "render_hud_keys"; "render_hud_mario_lives";
   "render_hud_power_meter"; "render_hud_small_tex_lut"; "render_hud_stars"; "render_hud_tex_lut"; "render_hud_timer"; "render_menus_and_dialogs"; "render_pause_camera_options"; "render_pause_castle_course_stars"; "render_pause_castle_main_strings"; "render_pause_castle_menu_box"; "render_pause_course_options"; "render_pause_my_score_coins";
   "render_pause_red_coins"; "render_pause_screen"; "render_power_meter_health_segment"; "render_save_confirmation"; "render_screen_transition"; "render_star_count_dialog_text"; "render_text_labels"; "render_textrect"; "render_textured_transition"; "round_float"; "save_file_get_course_coin_score"; "save_file_get_course_star_count";
   "save_file_get_max_coin_score"; "save_file_get_star_flags"; "save_file_get_total_star_count"; "segmented_to_virtual"; "seq_channel_layer_decay_release_internal"; "seq_channel_layer_disable"; "seq_channel_layer_free"; "seq_channel_layer_note_decay"; "seq_player_fade_out"; "seq_player_fade_to_normal_volume"; "seq_player_fade_to_target_volume"; "seq_player_fade_to_zero_volume";
   "seq_player_play_sequence"; "seq_player_unlower_volume"; "sequence_channel_disable"; "sequence_dma_async"; "sequence_dma_immediate"; "sequence_player_disable"; "sequence_player_disable_channels"; "set_and_reset_transition_fade_timer"; "set_cam_angle"; "set_transition_color_fade_alpha"; "shade_screen"; "soundAlloc";
   "start_object_cutscene_without_focus"; "stop_background_music"; "trigger_cutscene_dialog"; "vertex_transition_color"].
Definition k70_geo_extra_ids : list ident := map k70_id
  ["add_shadow_to_display_list"; "alloc_only_pool_alloc"; "alloc_only_pool_init"; "atan2_deg"; "calculate_vertex_xyz"; "clear_framebuffer"; "correct_lava_shadow_height"; "correct_shadow_solidity_for_animations"; "create_shadow_below_xyz"; "create_shadow_circle_4_verts"; "create_shadow_circle_9_verts"; "create_shadow_circle_assuming_flat_ground";
   "create_shadow_hardcoded_rectangle"; "create_shadow_player"; "create_shadow_rectangle"; "create_shadow_square"; "dim_shadow_with_distance"; "disable_shadow_with_distance"; "extrapolate_vertex_y_position"; "find_floor"; "find_floor_from_list"; "find_floor_height_and_data"; "find_water_level"; "floor_local_tilt";
   "geo_append_display_list"; "geo_process_animated_part"; "geo_process_background"; "geo_process_billboard"; "geo_process_camera"; "geo_process_display_list"; "geo_process_generated_list"; "geo_process_held_object"; "geo_process_level_of_detail"; "geo_process_master_list"; "geo_process_master_list_sub"; "geo_process_node_and_siblings";
   "geo_process_object"; "geo_process_object_parent"; "geo_process_ortho_projection"; "geo_process_perspective"; "geo_process_root"; "geo_process_rotation"; "geo_process_scale"; "geo_process_shadow"; "geo_process_switch"; "geo_process_translation"; "geo_process_translation_rotation"; "geo_set_animation_globals";
   "geo_try_process_children"; "geo_update_animation_frame"; "get_pos_from_transform_mtx"; "get_shadow_height_solidity"; "get_texture_coords_4_vertices"; "get_texture_coords_9_vertices"; "get_vertex_coords"; "get_water_level_below_shadow"; "init_shadow"; "linearly_interpolate_solidity_negative"; "linearly_interpolate_solidity_positive"; "main_pool_alloc";
   "main_pool_available"; "main_pool_free"; "make_shadow_vertex"; "make_shadow_vertex_at_xyz"; "make_viewport_clip_rect"; "mtxf_billboard"; "mtxf_copy"; "mtxf_identity"; "mtxf_lookat"; "mtxf_mul"; "mtxf_rotate_xy"; "mtxf_rotate_xyz_and_translate";
   "mtxf_rotate_zxy_and_translate"; "mtxf_scale_vec3f"; "mtxf_to_mtx"; "mtxf_translate"; "obj_is_in_view"; "retrieve_animation_index"; "rotate_rectangle"; "scale_shadow_with_distance"; "vec3f_copy"; "vec3f_set"; "vec3s_copy"; "vec3s_set"; "vec3s_to_vec3f"].

Definition k70_mem (pt : PTree.t unit) (id : ident) : bool := match pt ! id with Some _ => true | None => false end.
Fixpoint k70_expr_ro (pt : PTree.t unit) (e : expr) : bool :=
  match e with
  | Evar id ty => if is_by_value_ty ty then true else negb (k70_mem pt id)
  | Ederef x ty | Efield x _ ty => if is_by_value_ty ty then true else k70_expr_ro pt x
  | Eaddrof a _ => k70_lval_no pt a | Eunop _ x _ | Ecast x _ => k70_expr_ro pt x
  | Ebinop _ x y _ => k70_expr_ro pt x && k70_expr_ro pt y | _ => true end
with k70_lval_no (pt : PTree.t unit) (a : expr) : bool :=
  match a with Evar id _ => negb (k70_mem pt id) | Ederef x _ | Efield x _ _ => k70_expr_ro pt x | _ => false end.
Fixpoint k70_stmt_ro (pt pt_c : PTree.t unit) (ai : bool) (s : statement) : bool :=
  match s with
  | Sreturn (Some e) | Sset _ e => k70_expr_ro pt e
  | Sassign l r => k70_lval_no pt l && k70_expr_ro pt r
  | Scall _ (Evar fid (Tfunction _ _ _)) al => k70_mem pt_c fid && forallb (k70_expr_ro pt) al
  | Scall _ f al => ai && k70_expr_ro pt f && forallb (k70_expr_ro pt) al
  | Sbuiltin _ _ _ al => forallb (k70_expr_ro pt) al
  | Ssequence a b | Sloop a b => k70_stmt_ro pt pt_c ai a && k70_stmt_ro pt pt_c ai b
  | Sifthenelse c a b => k70_expr_ro pt c && k70_stmt_ro pt pt_c ai a && k70_stmt_ro pt pt_c ai b
  | Slabel _ a => k70_stmt_ro pt pt_c ai a | Sswitch e ls => k70_expr_ro pt e && k70_ls_ro pt pt_c ai ls | _ => true end
with k70_ls_ro (pt pt_c : PTree.t unit) (ai : bool) (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => k70_stmt_ro pt pt_c ai a && k70_ls_ro pt pt_c ai r end.
Definition k70_fn_ro (pt pt_c : PTree.t unit) (ai : bool) (f : function) : bool :=
  forallb (fun p => negb (k70_mem pt_c (fst p))) (fn_vars f) && k70_stmt_ro pt pt_c ai (fn_body f).
Definition k70_tu_audit (pt_f pt_ext pt_ind pt_c : PTree.t unit) : bool :=
  forallb (fun q => forallb (fun p => match snd p with
    | Gfun (Internal f) => negb (k70_mem pt_ext (fst p)) && (if k70_mem pt_f (fst p) then k70_fn_ro k70_pt_prot_save pt_c (k70_mem pt_ind (fst p)) f else true)
    | _ => true end) (prog_defs q)) jrb_full_tus.

Definition k70_pt_d6 : PTree.t unit := ids_to_ptree k70_direct6_ids.
Definition k70_pt_d6_c : PTree.t unit := ids_to_ptree (k70_direct6_ids ++ k70_ext6_ids).
Definition k70_pt_rg_all : PTree.t unit := ids_to_ptree (area._render_game :: k70_rg_leaves ++ k70_direct6_ids ++ k70_geo_extra_ids).
Definition k70_pt_rg_c : PTree.t unit := ids_to_ptree (area._render_game :: k70_rg_leaves ++ k70_direct6_ids ++ k70_geo_extra_ids ++ k70_ext6_ids ++ k70_ext_geo_ids).
Definition k70_pt_ind : PTree.t unit := ids_to_ptree k70_geo_indirect_ids.

Theorem k70_static_audits :
  k70_tu_audit k70_pt_d6 (ids_to_ptree k70_ext6_ids) (PTree.empty unit) k70_pt_d6_c = true /\
  k70_tu_audit k70_pt_rg_all (ids_to_ptree (k70_ext6_ids ++ k70_ext_geo_ids)) k70_pt_ind k70_pt_rg_c = true /\
  forallb (k70_mem k70_pt_d6) k70_direct6_roots = true /\
  forallb (fun s => existsb (String.eqb s) (modeled_abi_extcalls ++ spec_n64_os_hw_extcalls))
    ["cosf"; "guMtxF2L"; "guOrtho"; "guPerspective"; "guRotate"; "guScale"; "guTranslate";
     "osCreateMesgQueue"; "osInvalDCache"; "osPiStartDma"; "osRecvMesg"; "sinf"; "sqrtf"] = true /\
  (prog_defmap area.prog) ! area._render_game = Some (Gfun (Internal area.f_render_game)) /\
  (prog_defmap area.prog) ! area._set_warp_transition_rgb = Some (Gfun (Internal area.f_set_warp_transition_rgb)) /\
  (prog_defmap rendering_graph_node.prog) ! rendering_graph_node._geo_process_root = Some (Gfun (Internal rendering_graph_node.f_geo_process_root)) /\
  (prog_defmap mario_actions_cutscene.prog) ! mario_actions_cutscene._print_displaying_credits_entry = Some (Gfun (Internal mario_actions_cutscene.f_print_displaying_credits_entry)) /\
  (prog_defmap print.prog) ! print._render_text_labels = Some (Gfun (Internal print.f_render_text_labels)) /\
  (prog_defmap ingame_menu.prog) ! ingame_menu._do_cutscene_handler = Some (Gfun (Internal ingame_menu.f_do_cutscene_handler)) /\
  (prog_defmap screen_transition.prog) ! screen_transition._render_screen_transition = Some (Gfun (Internal screen_transition.f_render_screen_transition)) /\
  (prog_defmap hud.prog) ! hud._render_hud = Some (Gfun (Internal hud.f_render_hud)) /\
  (prog_defmap ingame_menu.prog) ! ingame_menu._render_menus_and_dialogs = Some (Gfun (Internal ingame_menu.f_render_menus_and_dialogs)).
Proof. repeat split; vm_cast_no_check (eq_refl _). Qed.

(* 2. 4th Zero-Call Leaf: `area.f_set_warp_transition_rgb` (0 ABI / 0 noblk hyps!) *)
Lemma op_full70_set_warp_transition_rgb_writes_only :
  forall lp b_fc b_r b_g b_b vargs m t m' vres,
    jrb_linked_full_70 lp ->
    Genv.find_symbol (globalenv lp) area._gWarpTransFBSetColor = Some b_fc ->
    Genv.find_symbol (globalenv lp) area._gWarpTransRed = Some b_r ->
    Genv.find_symbol (globalenv lp) area._gWarpTransGreen = Some b_g ->
    Genv.find_symbol (globalenv lp) area._gWarpTransBlue = Some b_b ->
    eval_funcall function_entry2 (globalenv lp) m (Internal area.f_set_warp_transition_rgb) vargs t m' vres ->
    t = E0 /\ Mem.unchanged_on (fun b _ => b <> b_fc /\ b <> b_r /\ b <> b_g /\ b <> b_b) m m'.
Proof.
  intros lp b_fc b_r b_g b_b vargs m t m' vres _ Sfc Sr Sg Sb Hfc.
  unfold area.f_set_warp_transition_rgb in Hfc.
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *;
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end;
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end;
  lazymatch goal with H : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hx; inv Hx; reflexivity]; destruct H as (? & ? & ? & ? & Hs1 & H & ->); inv Hs1;
    eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hx; eapply ls_exec_global_assign in Hx; [destruct Hx as (? & ? & _ & _ & _ & _ & _ & Ho); exact Ho | exact Sfc | reflexivity]];
    destruct H as (? & ? & ? & ? & Ha1 & H & ->); eapply ls_exec_global_assign in Ha1; [destruct Ha1 as (? & ? & _ & _ & Hst1 & -> & -> & _) | exact Sfc | reflexivity];
    eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hx; eapply ls_exec_global_assign in Hx; [destruct Hx as (? & ? & _ & _ & _ & _ & _ & Ho); exact Ho | exact Sr | reflexivity]];
    destruct H as (? & ? & ? & ? & Ha2 & H & ->); eapply ls_exec_global_assign in Ha2; [destruct Ha2 as (? & ? & _ & _ & Hst2 & -> & -> & _) | exact Sr | reflexivity];
    eapply ls_exec_seq_norm in H; [| intros ? ? ? ? Hx; eapply ls_exec_global_assign in Hx; [destruct Hx as (? & ? & _ & _ & _ & _ & _ & Ho); exact Ho | exact Sg | reflexivity]];
    destruct H as (? & ? & ? & ? & Ha3 & Ha4 & ->); eapply ls_exec_global_assign in Ha3; [destruct Ha3 as (? & ? & _ & _ & Hst3 & -> & -> & _) | exact Sg | reflexivity];
    eapply ls_exec_global_assign in Ha4; [destruct Ha4 as (? & ? & _ & _ & Hst4 & -> & -> & _) | exact Sb | reflexivity] end.
  repeat (rewrite E0_left || rewrite E0_right); split; [reflexivity |].
  eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst1 | intros ? _ (HH1 & _); exact (HH1 eq_refl)] |];
  eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst2 | intros ? _ (_ & HH2 & _); exact (HH2 eq_refl)] |];
  eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst3 | intros ? _ (_ & _ & HH3 & _); exact (HH3 eq_refl)] |];
  eapply Mem.store_unchanged_on; [exact Hst4 | intros ? _ (_ & _ & _ & HH4); exact (HH4 eq_refl)].
Qed.

(* 3. Generic Closed-Call-Graph Preservation Engine (RO reads of `pt` allowed!) *)
Local Lemma k70_in_pt : forall l x, In x l -> (ids_to_ptree l) ! x = Some tt.
Proof. intros l x H; destruct ((ids_to_ptree l) ! x) as [[]|] eqn:E; [reflexivity | exfalso; exact (ids_to_ptree_in _ _ E H)]. Qed.
Local Lemma k70_pt_in : forall l x, (ids_to_ptree l) ! x = Some tt -> In x l.
Proof.
  Local Transparent ids_to_ptree.
  intros l x H; destruct (in_dec peq x l) as [Hy | Hn]; [exact Hy | exfalso];
  assert (Haux : forall l0 t, t ! x = None -> ~ In x l0 -> (fold_left (fun acc y => PTree.set y tt acc) l0 t) ! x = None)
    by (induction l0 as [| a r IH]; intros t0 Ht0 Hni; cbn; [exact Ht0 | apply IH; [rewrite PTree.gso by (intro E; apply Hni; left; symmetry; exact E); exact Ht0 | intro Hr; apply Hni; right; exact Hr]]);
  unfold ids_to_ptree in H; rewrite (Haux l (PTree.empty unit) (PTree.gempty _ x) Hn) in H; discriminate.
Qed.
Local Opaque ids_to_ptree.
Local Lemma k70_sym_fn_origin_in_69 : forall lp id b fn,
  jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) id = Some b ->
  Genv.find_funct_ptr (globalenv lp) b = Some (Internal fn) ->
  exists q, In q jrb_full_tus /\ In (id, Gfun (Internal fn)) (prog_defs q).
Proof.
  intros lp id b fn H70 Hs Hf.
  pose proof (proj2 (Genv.find_def_symbol (program_of_program lp) id (Gfun (Internal fn))) (ex_intro _ b (conj Hs (proj1 (Genv.find_funct_ptr_iff (globalenv lp) b (Internal fn)) Hf)))) as Hdm.
  destruct (link_chain_internal_origin _ _ _ _ _ H70 Hdm) as [Hm | (q & Hq & Hqdm)];
  [exists mario.prog; split; [left; reflexivity | exact (in_prog_defmap _ _ Hm)] |].
  apply in_app_or in Hq as [Hc | Ht]; [exists q; split; [right; apply in_or_app; left; exact Hc | exact (in_prog_defmap _ _ Hqdm)] |].
  apply in_app_or in Ht as [Hng | [<- | []]]; [exists q; split; [right; apply in_or_app; right; exact Hng | exact (in_prog_defmap _ _ Hqdm)] |].
  assert (Hno_ls : forallb (fun p => match snd p with Gfun (Internal _) => false | _ => true end) (prog_defs level_main_scripts.prog) = true) by (vm_cast_no_check (eq_refl true)).
  pose proof (proj1 (forallb_forall _ _) Hno_ls (id, Gfun (Internal fn)) (in_prog_defmap _ _ Hqdm)) as Hbad; discriminate Hbad.
Qed.
Local Lemma k70_eval_ro_sound : forall (ge : genv) pt id0 b0 e le m,
  Genv.find_symbol ge id0 = Some b0 -> pt ! id0 = Some tt ->
  env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
  (forall a v, eval_expr ge e le m a v -> k70_expr_ro pt a = true -> val_no_blk b0 v) /\
  (forall a loc ofs bf, eval_lvalue ge e le m a loc ofs bf -> k70_lval_no pt a = true -> loc <> b0).
Proof.
  intros ge pt id0 b0 e le m Hsym Hpt He Hle Hm.
  assert (Hderef : forall ty loc ofs bf v, is_by_value_ty ty = true -> deref_loc ty m loc ofs bf v -> val_no_blk b0 v)
    by (intros ty loc ofs bf v Hbv Hd; inv Hd; [eapply osr_mem_load_no_blk; [exact Hm | eassumption] | unfold is_by_value_ty in Hbv; rewrite H in Hbv; discriminate | unfold is_by_value_ty in Hbv; rewrite H in Hbv; discriminate | lazymatch goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; exact I end]).
  assert (Hu : forall op v1 t1 v, val_no_blk b0 v1 -> sem_unary_operation op v1 t1 m = Some v -> val_no_blk b0 v)
    by (intros op v1 t1 v Hv H; destruct op; unfold sem_unary_operation, sem_notbool, sem_notint, sem_neg, sem_absfloat in H;
        repeat match goal with H0 : Some _ = Some _ |- _ => inv H0 | H0 : None = Some _ |- _ => discriminate H0 | H0 : option_map _ ?x = Some _ |- _ => destruct x; cbn in H0 | H0 : match ?x with _ => _ end = Some _ |- _ => destruct x | H0 : (if ?c then _ else _) = Some _ |- _ => destruct c end;
        unfold Val.of_bool; repeat match goal with |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact Hv).
  assert (Hb : forall op v1 t1 v2 t2 v, val_no_blk b0 v1 -> val_no_blk b0 v2 -> sem_binary_operation ge op v1 t1 v2 t2 m = Some v -> val_no_blk b0 v)
    by (intros op v1 t1 v2 t2 v H1 H2 H; destruct op; unfold sem_binary_operation, sem_add, sem_sub, sem_mul, sem_div, sem_mod, sem_and, sem_or, sem_xor, sem_shl, sem_shr, sem_cmp, sem_binarith, sem_shift, sem_add_ptr_int, sem_add_ptr_long, cmp_ptr in H;
        repeat match goal with H0 : Some _ = Some _ |- _ => inv H0 | H0 : None = Some _ |- _ => discriminate H0 | H0 : option_map _ ?x = Some _ |- _ => destruct x; cbn in H0 | H0 : match ?x with _ => _ end = Some _ |- _ => destruct x | H0 : (if ?c then _ else _) = Some _ |- _ => destruct c end;
        unfold Val.of_bool, Val.of_optbool; repeat match goal with |- val_no_blk _ (match ?x with _ => _ end) => destruct x | |- val_no_blk _ (if ?c then _ else _) => destruct c end; cbn in *; try exact I; try exact H1; try exact H2).
  apply (eval_expr_lvalue_ind ge e le m (fun a v => k70_expr_ro pt a = true -> val_no_blk b0 v) (fun a loc ofs bf => k70_lval_no pt a = true -> loc <> b0));
    intros; cbn in *; try exact I; try (eapply Hle; eassumption); try (apply H0; exact H1); try (eapply Hu; [apply H0; exact H2 | exact H1]);
    try (apply andb_prop in H4 as [A B]; eapply Hb; [apply H0; exact A | apply H2; exact B | exact H3]);
    try (eapply osr_sem_cast_no_blk; [apply H0; exact H2 | exact H1]); try (eapply He; eassumption);
    try (match goal with IH : _ -> ?x <> b0, Hx : k70_expr_ro _ _ = true |- ?x <> b0 => exact (IH Hx) end); try discriminate.
  - inv H1; try (eapply osr_mem_load_no_blk; [exact Hm | eassumption]); try (lazymatch goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf; exact I end);
    (destruct a; try (inv H; fail); cbn [k70_expr_ro k70_lval_no typeof] in *;
     [ destruct (is_by_value_ty t) eqn:Ebv; [unfold is_by_value_ty in Ebv; lazymatch goal with Ham : access_mode _ = _ |- _ => rewrite Ham in Ebv; discriminate end | inv H; [exact (He _ _ _ ltac:(eassumption)) | destruct (peq i id0) as [-> | Hne]; [unfold k70_mem in H2; rewrite Hpt in H2; discriminate | eapply Genv.global_addresses_distinct; [exact Hne | eassumption | exact Hsym]]]]
     | destruct (is_by_value_ty t) eqn:Ebv; [unfold is_by_value_ty in Ebv; lazymatch goal with Ham : access_mode _ = _ |- _ => rewrite Ham in Ebv; discriminate end | exact (H0 H2)]
     | destruct (is_by_value_ty t) eqn:Ebv; [unfold is_by_value_ty in Ebv; lazymatch goal with Ham : access_mode _ = _ |- _ => rewrite Ham in Ebv; discriminate end | exact (H0 H2)] ]).
  - destruct (peq id id0) as [-> | Hne]; [unfold k70_mem in H1; rewrite Hpt in H1; discriminate | eapply Genv.global_addresses_distinct; [exact Hne | eassumption | exact Hsym]].
Qed.

Theorem k70_closed_preserves_blk :
  forall lp b_save bm b_pool id0 b0 pt_f pt_ext pt_ind pt_c (aig : bool),
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    k70_pt_prot_save ! id0 = Some tt -> Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    k70_tu_audit pt_f pt_ext pt_ind pt_c = true ->
    (forall id, pt_c ! id = Some tt -> pt_f ! id = Some tt \/ pt_ext ! id = Some tt) ->
    (forall id, pt_ind ! id = Some tt -> aig = true) ->
    (aig = true -> forall id f, pt_ind ! id = Some tt -> (exists q, In q jrb_full_tus /\ In (id, Gfun (Internal f)) (prog_defs q)) ->
       forall e le m a al ta vf vargs fd t m' vres,
         eval_expr (globalenv lp) e le m a vf -> eval_exprlist (globalenv lp) e le m al ta vargs ->
         Genv.find_funct (globalenv lp) vf = Some fd -> eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
         Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
         Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres /\ Mem.unchanged_on (fun b _ => b = b0) m m') ->
    forall id_r f_r m vargs t m' vres,
      pt_f ! id_r = Some tt -> (exists q, In q jrb_full_tus /\ In (id_r, Gfun (Internal f_r)) (prog_defs q)) ->
      eval_funcall function_entry2 (globalenv lp) m (Internal f_r) vargs t m' vres ->
      Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
      Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres /\ Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros lp b_save bm b_pool id0 b0 pt_f pt_ext pt_ind pt_c aig H70 Habi Hpt0 Hsym Haud Hcsub Hind_en Hind.
  set (ge := globalenv lp) in *; pose proof (proj2 (proj2 (proj2 full70_static_checks_ok))) as Hnobe.
  assert (Hau : forall ty m loc ofs bf v m', loc <> b0 -> assign_loc (genv_cenv ge) ty m loc ofs bf v m' -> Mem.unchanged_on (fun b _ => b = b0) m m')
    by (intros ty m loc ofs bf v m' Hne Ha; inv Ha;
        [cbn in *; unfold Mem.storev in *; eapply Mem.store_unchanged_on; [eassumption | intros ? _ E; subst; exact (Hne eq_refl)]
        | eapply Mem.storebytes_unchanged_on; [eassumption | intros ? _ E; subst; exact (Hne eq_refl)]
        | lazymatch goal with Hb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hb end; cbn in *; unfold Mem.storev in *; eapply Mem.store_unchanged_on; [eassumption | intros ? _ E; subst; exact (Hne eq_refl)]]).
  assert (Hal_u : forall l e0 m0 e1 m1, Mem.valid_block m0 b0 -> alloc_variables ge e0 m0 l e1 m1 -> Mem.unchanged_on (fun b _ => b = b0) m0 m1)
    by (intros l e0 m0 e1 m1 Hv Ha; induction Ha; [apply Mem.unchanged_on_refl | eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; eassumption | exact (IHHa (Mem.valid_block_alloc _ _ _ _ _ H _ Hv))]]).
  assert (Hfr_u : forall l m0 m1, (forall b lo hi, In (b, lo, hi) l -> b <> b0) -> Mem.free_list m0 l = Some m1 -> Mem.unchanged_on (fun b _ => b = b0) m0 m1)
    by (induction l as [| [[b lo] hi] r IH]; intros m0 m1 Hbl Hf; cbn in Hf; [inv Hf; apply Mem.unchanged_on_refl | destruct (Mem.free m0 b lo hi) as [m'|] eqn:Ef; [| discriminate]; eapply Mem.unchanged_on_trans; [eapply Mem.free_unchanged_on; [exact Ef | intros ? _ E; subst; exact (Hbl _ _ _ (or_introl eq_refl) eq_refl)] | exact (IH _ _ (fun b' lo' hi' Hin => Hbl b' lo' hi' (or_intror Hin)) Hf)]]).
  assert (Haud_fn : forall id f, pt_f ! id = Some tt -> (exists q, In q jrb_full_tus /\ In (id, Gfun (Internal f)) (prog_defs q)) ->
    k70_fn_ro k70_pt_prot_save pt_c (k70_mem pt_ind id) f = true /\ stmt_no_bi_ext (fn_body f) = true)
    by (intros id f Hmf (q & Hq & Hf); split;
        [pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Haud q Hq) (id, Gfun (Internal f)) Hf) as Hx; cbn in Hx; apply andb_prop in Hx as [_ Hx]; unfold k70_mem in Hx; rewrite Hmf in Hx; exact Hx
        | exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Hnobe q Hq) f ltac:(apply in_flat_map; exists (id, Gfun (Internal f)); split; [exact Hf | left; reflexivity]))]).
  assert (Hno_ext : forall id f, pt_ext ! id = Some tt -> ~ (exists q, In q jrb_full_tus /\ In (id, Gfun (Internal f)) (prog_defs q)))
    by (intros id f Hme (q & Hq & Hf); pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Haud q Hq) (id, Gfun (Internal f)) Hf) as Hx; cbn in Hx; apply andb_prop in Hx as [Hne _]; unfold k70_mem in Hne; rewrite Hme in Hne; discriminate).
  assert (Hel : forall e le m al tys va, env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
            eval_exprlist ge e le m al tys va -> Forall (fun x => k70_expr_ro k70_pt_prot_save x = true) al -> Forall (val_no_blk b0) va)
    by (intros e le m al tys va He Hle Hm Hex; induction Hex; intro Hfa; [constructor | inversion Hfa as [| ? ? A B]; subst; constructor; [eapply osr_sem_cast_no_blk; [exact (proj1 (k70_eval_ro_sound ge _ id0 b0 e le m Hsym Hpt0 He Hle Hm) _ _ H A) | exact H0] | exact (IHHex B)]]).
  assert (Hfa_ok : forall al, forallb (k70_expr_ro k70_pt_prot_save) al = true -> Forall (fun x => k70_expr_ro k70_pt_prot_save x = true) al)
    by (intros al H; apply Forall_forall; intros x Hx; exact (proj1 (forallb_forall _ _) H x Hx)).
  set (P_st := fun e le m s (_ : trace) le' m' out => forall (ai : bool),
    stmt_no_bi_ext s = true -> k70_stmt_ro k70_pt_prot_save pt_c ai s = true -> (forall id, pt_c ! id = Some tt -> e ! id = None) ->
    (ai = true -> aig = true /\ exists id_cb f_cb, pt_ind ! id_cb = Some tt /\ exists q, In q jrb_full_tus /\ In (id_cb, Gfun (Internal f_cb)) (prog_defs q)) ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> env_no_blk b0 e -> tenv_no_blk b0 le ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ tenv_no_blk b0 le' /\
    match out with Out_return (Some (v, _)) => val_no_blk b0 v | _ => True end /\ Mem.unchanged_on (fun b _ => b = b0) m m').
  set (P_fc := fun m fd va (_ : trace) m' vr =>
    ((exists id f, fd = Internal f /\ pt_f ! id = Some tt /\ exists q, In q jrb_full_tus /\ In (id, Gfun (Internal f)) (prog_defs q)) \/
     (exists ef ta tr cc, fd = External ef ta tr cc /\ exists bf, Genv.find_funct_ptr ge bf = Some fd)) ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) va ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vr /\ Mem.unchanged_on (fun b _ => b = b0) m m').
  assert (Hmut : forall m fd va t m' vr, eval_funcall function_entry2 ge m fd va t m' vr -> P_fc m fd va t m' vr).
  { apply (eval_funcall_ind2 function_entry2 ge P_st P_fc); subst P_st P_fc; cbn beta.
    - intros; split; [assumption | split; [assumption | split; [assumption | split; [exact I | apply Mem.unchanged_on_refl]]]].
    - intros e le m a1 a2 loc ofs bf v2 v m' Hl Hex Hca Ha ai _ Hok _ _ Hvb Hm He Hle; cbn in Hok; apply andb_prop in Hok as [H1 H2];
      destruct (f70_assign_loc_no_blk _ _ _ _ _ _ _ _ _ Hvb Hm (osr_sem_cast_no_blk _ _ _ _ _ _ (proj1 (k70_eval_ro_sound ge _ id0 b0 e le m Hsym Hpt0 He Hle Hm) _ _ Hex H2) Hca) Ha) as [Hv' Hm'];
      exact (conj Hv' (conj Hm' (conj Hle (conj I (Hau _ _ _ _ _ _ _ (proj2 (k70_eval_ro_sound ge _ id0 b0 e le m Hsym Hpt0 He Hle Hm) _ _ _ _ Hl H1) Ha))))).
    - intros e le m id a v Hex ai _ Hok _ _ Hvb Hm He Hle; pose proof (proj1 (k70_eval_ro_sound ge _ id0 b0 e le m Hsym Hpt0 He Hle Hm) _ _ Hex Hok) as Hv;
      refine (conj Hvb (conj Hm (conj _ (conj I (Mem.unchanged_on_refl _ _))))); intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hv | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m oid a al ta tr cc vf va fd t m' vr _ He Hal Hff _ Hfc IH ai _ Hok Hno_sh Hai Hvb Hm Hev Hle.
      assert (Hres : Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vr /\ Mem.unchanged_on (fun b _ => b = b0) m m').
      { assert (Hdo_ind : (ai && k70_expr_ro k70_pt_prot_save a && forallb (k70_expr_ro k70_pt_prot_save) al) = true ->
                  Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vr /\ Mem.unchanged_on (fun b _ => b = b0) m m')
          by (intro Hk; apply andb_prop in Hk as [H1 Hfa]; apply andb_prop in H1 as [Hai0 _];
              destruct (Hai Hai0) as (Haig & idc & fc & Hic & Hqc);
              exact (Hind Haig idc fc Hic Hqc e le m a al _ vf va fd t m' vr He Hal Hff Hfc Hvb Hm (Hel _ _ _ _ _ _ Hev Hle Hm Hal (Hfa_ok _ Hfa)))).
        cbn [k70_stmt_ro] in Hok; destruct a; try exact (Hdo_ind Hok).
        destruct t0; try exact (Hdo_ind Hok).
        apply andb_prop in Hok as [Hm_c Hfa]; unfold k70_mem in Hm_c; destruct (pt_c ! i) as [[]|] eqn:Emc; [| discriminate].
        inv He; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [rewrite (Hno_sh i Emc) in *; discriminate |] end;
        match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; lazymatch goal with Ha : access_mode _ = _ |- _ => cbn [access_mode] in Ha; try discriminate Ha end end;
        try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; cbn [Genv.find_funct] in Hff; discriminate Hff end);
        unfold Genv.find_funct in Hff; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| contradiction];
        destruct fd as [fi | ef ta0 tr0 cc0];
        [ destruct (Hcsub i Emc) as [Hfi | Hei];
          [exact (IH (or_introl (ex_intro _ i (ex_intro _ fi (conj eq_refl (conj Hfi (k70_sym_fn_origin_in_69 lp i _ fi H70 ltac:(eassumption) Hff)))))) Hvb Hm (Hel _ _ _ _ _ _ Hev Hle Hm Hal (Hfa_ok _ Hfa)))
          | exfalso; exact (Hno_ext i fi Hei (k70_sym_fn_origin_in_69 lp i _ fi H70 ltac:(eassumption) Hff))]
        | exact (IH (or_intror (ex_intro _ ef (ex_intro _ ta0 (ex_intro _ tr0 (ex_intro _ cc0 (conj eq_refl (ex_intro _ _ Hff))))))) Hvb Hm (Hel _ _ _ _ _ _ Hev Hle Hm Hal (Hfa_ok _ Hfa))) ]. }
      destruct Hres as (Hv' & Hm' & Hvr & Hu); refine (conj Hv' (conj Hm' (conj _ (conj I Hu))));
      destruct oid as [id|]; cbn [set_opttemp]; [| exact Hle]; intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m oid ef al ta va t m' vr Hal Hec ai Hnb Hok _ _ Hvb Hm Hev Hle;
      destruct (spec_abi_extcall_preserves_any_noblk_unch ge b_save bm b_pool b0 ef va m t vr m' Habi ltac:(destruct ef; try exact I; discriminate Hnb) Hec Hvb Hm (Hel _ _ _ _ _ _ Hev Hle Hm Hal (Hfa_ok _ Hok))) as (Hv' & Hm' & Hvr & Hu);
      refine (conj Hv' (conj Hm' (conj _ (conj I Hu)))); destruct oid as [id|]; cbn [set_opttemp]; [| exact Hle]; intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m s1 s2 t1 l1 m1 t2 l2 m2 out _ IH1 _ IH2 ai Hnb Hok Hns Hai Hvb Hm He Hle; cbn in Hnb, Hok; apply andb_prop in Hnb as [N1 N2]; apply andb_prop in Hok as [O1 O2];
      destruct (IH1 ai N1 O1 Hns Hai Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _ & Hu1); destruct (IH2 ai N2 O2 Hns Hai Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & Ho2 & Hu2); exact (conj Hv2 (conj Hm2 (conj Hle2 (conj Ho2 (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2))))).
    - intros e le m s1 s2 t1 l1 m1 out _ IH _ ai Hnb Hok Hns Hai Hvb Hm He Hle; cbn in Hnb, Hok; exact (IH ai (proj1 (andb_prop _ _ Hnb)) (proj1 (andb_prop _ _ Hok)) Hns Hai Hvb Hm He Hle).
    - intros e le m a s1 s2 v1 b t l1 m1 out _ _ _ IH ai Hnb Hok Hns Hai Hvb Hm He Hle; cbn in Hnb, Hok; apply andb_prop in Hnb as [N1 N2]; apply andb_prop in Hok as [O1 O2]; apply andb_prop in O1 as [_ O1]; destruct b; [exact (IH ai N1 O1 Hns Hai Hvb Hm He Hle) | exact (IH ai N2 O2 Hns Hai Hvb Hm He Hle)].
    - intros; split; [assumption | split; [assumption | split; [assumption | split; [exact I | apply Mem.unchanged_on_refl]]]].
    - intros e le m a v Hex ai _ Hok _ _ Hvb Hm He Hle; exact (conj Hvb (conj Hm (conj Hle (conj (proj1 (k70_eval_ro_sound ge _ id0 b0 e le m Hsym Hpt0 He Hle Hm) _ _ Hex Hok) (Mem.unchanged_on_refl _ _))))).
    - intros; split; [assumption | split; [assumption | split; [assumption | split; [exact I | apply Mem.unchanged_on_refl]]]].
    - intros; split; [assumption | split; [assumption | split; [assumption | split; [exact I | apply Mem.unchanged_on_refl]]]].
    - intros e le m s1 s2 t l1 m1 o1 out _ IH Hst ai Hnb Hok Hns Hai Hvb Hm He Hle; cbn in Hnb, Hok; destruct (IH ai (proj1 (andb_prop _ _ Hnb)) (proj1 (andb_prop _ _ Hok)) Hns Hai Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Ho1 & Hu1); split; [exact Hv1 | split; [exact Hm1 | split; [exact Hle1 | split; [inv Hst; exact Ho1 | exact Hu1]]]].
    - intros e le m s1 s2 t1 l1 m1 o1 t2 l2 m2 o2 out _ IH1 _ _ IH2 Hst ai Hnb Hok Hns Hai Hvb Hm He Hle; cbn in Hnb, Hok; apply andb_prop in Hnb as [N1 N2]; apply andb_prop in Hok as [O1 O2];
      destruct (IH1 ai N1 O1 Hns Hai Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _ & Hu1); destruct (IH2 ai N2 O2 Hns Hai Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & Ho2 & Hu2); split; [exact Hv2 | split; [exact Hm2 | split; [exact Hle2 | split; [inv Hst; exact Ho2 | exact (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2)]]]].
    - intros e le m s1 s2 t1 l1 m1 o1 t2 l2 m2 t3 l3 m3 out _ IH1 _ _ IH2 _ IH3 ai Hnb Hok Hns Hai Hvb Hm He Hle; pose proof (andb_prop _ _ Hnb) as [N1 N2]; pose proof (andb_prop _ _ Hok) as [O1 O2];
      destruct (IH1 ai N1 O1 Hns Hai Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _ & Hu1); destruct (IH2 ai N2 O2 Hns Hai Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & _ & Hu2); destruct (IH3 ai Hnb Hok Hns Hai Hv2 Hm2 He Hle2) as (Hv3 & Hm3 & Hle3 & Ho3 & Hu3);
      exact (conj Hv3 (conj Hm3 (conj Hle3 (conj Ho3 (Mem.unchanged_on_trans _ _ _ _ Hu1 (Mem.unchanged_on_trans _ _ _ _ Hu2 Hu3)))))).
    - intros e le m a t v n sl l1 m1 out _ _ _ IH ai Hnb Hok Hns Hai Hvb Hm He Hle; cbn in Hnb, Hok; apply andb_prop in Hok as [_ Hok];
      assert (Hsel : forall (sk : statement -> bool) (lk : labeled_statements -> bool), (forall l, lk l = true -> sk (seq_of_labeled_statement l) = true) ->
        (forall l, lk l = true -> lk (select_switch_default l) = true /\ match select_switch_case n l with Some l' => lk l' = true | None => True end) -> lk sl = true -> sk (seq_of_labeled_statement (select_switch n sl)) = true)
        by (intros sk lk Hsq Hc Hl; apply Hsq; unfold select_switch; destruct (Hc sl Hl); destruct (select_switch_case n sl); assumption);
      assert (Hnb' : stmt_no_bi_ext (seq_of_labeled_statement (select_switch n sl)) = true) by (eapply Hsel with (lk := ls_no_bi_ext); [induction l; cbn; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity | induction l as [| [z|] s r IHr]; cbn; auto; intro H; apply andb_prop in H as [A B]; destruct (IHr B); split; auto; try (cbn; rewrite A, B; reflexivity); destruct (zeq z n); [cbn; rewrite A, B; reflexivity | assumption] | exact Hnb]);
      assert (Hok' : k70_stmt_ro k70_pt_prot_save pt_c ai (seq_of_labeled_statement (select_switch n sl)) = true) by (eapply Hsel with (lk := k70_ls_ro k70_pt_prot_save pt_c ai); [induction l; cbn; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity | induction l as [| [z|] s r IHr]; cbn; auto; intro H; apply andb_prop in H as [A B]; destruct (IHr B); split; auto; try (cbn; rewrite A, B; reflexivity); destruct (zeq z n); [cbn; rewrite A, B; reflexivity | assumption] | exact Hok]);
      destruct (IH ai Hnb' Hok' Hns Hai Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Ho1 & Hu1); split; [exact Hv1 | split; [exact Hm1 | split; [exact Hle1 | split; [destruct out; cbn; exact Ho1 | exact Hu1]]]].
    - intros m f va t e l1 l2 m1 m2 out vr m3 Hfe _ IH Horv Hfr [(id & fi & Efi & Hmf & Hq) | (? & ? & ? & ? & E & _)] Hvb Hm Hfa; [| discriminate E]; inv Efi;
      destruct (Haud_fn id fi Hmf Hq) as [Hfo Hnb]; unfold k70_fn_ro in Hfo; apply andb_prop in Hfo as [Hnv Hsb];
      inv Hfe; lazymatch goal with Hal : alloc_variables _ empty_env m (fn_vars fi) e m1, Hbp : bind_parameter_temps _ _ _ = Some l1 |- _ =>
        destruct (f70_alloc_vars_no_blk ge b0 empty_env m (fn_vars fi) e m1 Hvb Hm (fun _ _ _ Eg => ltac:(unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate)) Hal) as (Hv1 & Hm1 & He1);
        assert (Hns : forall x, pt_c ! x = Some tt -> e ! x = None)
          by (assert (Hav : forall l e0 m0 e1 m1', alloc_variables ge e0 m0 l e1 m1' -> forall x, e0 ! x = None -> forallb (fun p => negb (k70_mem pt_c (fst p))) l = true -> pt_c ! x = Some tt -> e1 ! x = None)
                by (induction 1; intros x Hx Hf' Hm'; [exact Hx | cbn in Hf'; apply andb_prop in Hf' as [A B]; apply IHalloc_variables; [destruct (peq x id1) as [-> | Hn]; [unfold k70_mem in A; rewrite Hm' in A; discriminate | rewrite PTree.gso by exact Hn; exact Hx] | exact B | exact Hm']]);
              intros x Hx; exact (Hav _ _ _ _ _ Hal x (PTree.gempty _ x) Hnv Hx));
        assert (Haind : k70_mem pt_ind id = true -> aig = true /\ exists id_cb f_cb, pt_ind ! id_cb = Some tt /\ exists q, In q jrb_full_tus /\ In (id_cb, Gfun (Internal f_cb)) (prog_defs q))
          by (intro Hmi; unfold k70_mem in Hmi; destruct (pt_ind ! id) as [[]|] eqn:Ei; [| discriminate]; exact (conj (Hind_en id Ei) (ex_intro _ id (ex_intro _ fi (conj Ei Hq)))));
        pose proof (f70_bind_params_no_blk b0 _ _ _ _ (f70_create_undef_no_blk b0 (fn_temps fi)) Hfa Hbp) as Hle1;
        destruct (IH (k70_mem pt_ind id) Hnb Hsb Hns Haind Hv1 Hm1 He1 Hle1) as (Hv2 & Hm2 & _ & Ho2 & Hu2);
        assert (Hbl : forall b lo hi, In (b, lo, hi) (blocks_of_env ge e) -> b <> b0) by (intros b lo hi Hinb; apply in_map_iff in Hinb as ([id1 [b1 ty1]] & E0 & HinE); inv E0; exact (He1 _ _ _ (PTree.elements_complete _ _ _ HinE)));
        destruct (f70_free_list_no_blk b0 _ m2 m3 Hv2 Hm2 Hbl Hfr) as [Hv3 Hm3];
        refine (conj Hv3 (conj Hm3 (conj _ (Mem.unchanged_on_trans _ _ _ _ (Hal_u _ _ _ _ _ Hvb Hal) (Mem.unchanged_on_trans _ _ _ _ Hu2 (Hfr_u _ _ _ Hbl Hfr))))));
        destruct out as [| | | [[v0 ty0]|]]; cbn in Horv; try contradiction;
        [destruct (fn_return fi); cbn in Horv; try contradiction; subst vr; exact I | destruct Horv as [_ Hcast]; eapply osr_sem_cast_no_blk; [exact Ho2 | exact Hcast] | destruct (fn_return fi); cbn in Horv; try contradiction; subst vr; exact I] end.
    - intros m ef ta tr cc va t vr m' Hec [(? & ? & E & _) | (_ & _ & _ & _ & _ & bf & Hff)] Hvb Hm Hfa; [discriminate E |];
      exact (spec_abi_extcall_preserves_any_noblk_unch ge b_save bm b_pool b0 ef va m t vr m' Habi (jrb_full70_ext_ef_in_whitelist lp bf ef ta tr cc H70 Hff) Hec Hvb Hm Hfa). }
  intros id_r f_r m va t m' vr Hmf Hq Hfc Hvb Hm Hfa; exact (Hmut _ _ _ _ _ _ Hfc (or_introl (ex_intro _ id_r (ex_intro _ f_r (conj eq_refl (conj Hmf Hq))))) Hvb Hm Hfa).
Qed.

(* 4. Discharging ALL 6 Non-Indirect Callees + `area.f_render_game` *)
Theorem op_full70_render_game_direct6_preserve :
  forall lp b_save bm b_pool id0 b0 id_f f m t m' vres,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    In id0 k70_prot_save_ids -> Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    In id_f k70_direct6_roots ->
    (exists q, In q jrb_full_tus /\ In (id_f, Gfun (Internal f)) (prog_defs q)) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal f) nil t m' vres ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros lp b_save bm b_pool id0 b0 id_f f m t m' vres H70 Habi Hid0 Hs0 Hif Hq Hfc Hvb Hm.
  destruct k70_static_audits as (Haud6 & _ & Hroots & _).
  assert (Hmf : k70_pt_d6 ! id_f = Some tt) by (pose proof (proj1 (forallb_forall _ _) Hroots id_f Hif) as Hx; unfold k70_mem in Hx; destruct (k70_pt_d6 ! id_f) as [[]|]; [reflexivity | discriminate]).
  destruct (k70_closed_preserves_blk lp b_save bm b_pool id0 b0 k70_pt_d6 (ids_to_ptree k70_ext6_ids) (PTree.empty unit) k70_pt_d6_c false
    H70 Habi (k70_in_pt _ _ Hid0) Hs0 Haud6
    (fun id H => match in_app_or _ _ _ (k70_pt_in _ _ H) with or_introl h => or_introl (k70_in_pt _ _ h) | or_intror h => or_intror (k70_in_pt _ _ h) end)
    (fun id H => ltac:(rewrite PTree.gempty in H; discriminate))
    (fun E => ltac:(discriminate E))
    id_f f m nil t m' vres Hmf Hq Hfc Hvb Hm (Forall_nil _)) as (Hv' & Hm' & _ & Hu);
  exact (conj Hv' (conj Hm' Hu)).
Qed.

Theorem op_full70_render_game_preserves :
  forall lp b_save bm b_pool id0 b0 m t m' vres,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    In id0 k70_prot_save_ids -> Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    (forall id f, In id k70_geo_indirect_ids ->
       (exists q, In q jrb_full_tus /\ In (id, Gfun (Internal f)) (prog_defs q)) ->
       forall e le m0 a al ta vf vargs fd t0 m1 vres0,
         eval_expr (globalenv lp) e le m0 a vf -> eval_exprlist (globalenv lp) e le m0 al ta vargs ->
         Genv.find_funct (globalenv lp) vf = Some fd -> eval_funcall function_entry2 (globalenv lp) m0 fd vargs t0 m1 vres0 ->
         Mem.valid_block m0 b0 -> mem_no_blk_ptr b0 m0 -> Forall (val_no_blk b0) vargs ->
         Mem.valid_block m1 b0 /\ mem_no_blk_ptr b0 m1 /\ val_no_blk b0 vres0 /\ Mem.unchanged_on (fun b _ => b = b0) m0 m1) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal area.f_render_game) nil t m' vres ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros lp b_save bm b_pool id0 b0 m t m' vres H70 Habi Hid0 Hs0 Hcb Hfc Hvb Hm.
  destruct k70_static_audits as (_ & Haud_rg & _ & _ & Drg & _).
  assert (Harea : In area.prog jrb_full_tus) by (unfold jrb_full_tus, jrb_core_tus, jrb_core_rest; apply in_or_app; left; cbn [app]; repeat (first [left; reflexivity | right])).
  destruct (k70_closed_preserves_blk lp b_save bm b_pool id0 b0 k70_pt_rg_all (ids_to_ptree (k70_ext6_ids ++ k70_ext_geo_ids)) k70_pt_ind k70_pt_rg_c true
    H70 Habi (k70_in_pt _ _ Hid0) Hs0 Haud_rg
    (fun id H => ltac:(apply k70_pt_in in H; destruct H as [H | H];
      [left; apply k70_in_pt; left; exact H |
       apply in_app_or in H as [H1 | H];
       [left; apply k70_in_pt; right; apply in_or_app; left; exact H1 |
        apply in_app_or in H as [H2 | H];
        [left; apply k70_in_pt; right; apply in_or_app; right; apply in_or_app; left; exact H2 |
         apply in_app_or in H as [H3 | H];
         [left; apply k70_in_pt; right; apply in_or_app; right; apply in_or_app; right; exact H3 |
          right; apply k70_in_pt; exact H]]]]))
    (fun _ _ => eq_refl)
    (fun _ id f Hmi Hq => Hcb id f (k70_pt_in _ _ Hmi) Hq)
    area._render_game area.f_render_game m nil t m' vres
    (k70_in_pt (area._render_game :: k70_rg_leaves ++ k70_direct6_ids ++ k70_geo_extra_ids) area._render_game (or_introl eq_refl))
    (ex_intro _ area.prog (conj Harea (in_prog_defmap _ _ Drg)))
    Hfc Hvb Hm (Forall_nil _)) as (Hv' & Hm' & _ & Hu);
  exact (conj Hv' (conj Hm' Hu)).
Qed.

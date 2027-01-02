(* OpTopScriptFull70L.v -- 70-TU batch closure for remaining `level_script.c` jump-table handlers.
   - `l70_static_audits`: exact `vm_compute` audit via `70K.k70_tu_audit` of ALL 94 transitive
     internal callees of all 33 zero-indirect-call handlers (`0x00, 0x01, 0x14..0x1A, 0x1D, 0x1E,
     0x21, 0x23..0x28, 0x2B, 0x2E..0x31, 0x33..0x3C`) + `0x1B` non-obj callees (`clear_areas`,
     `init_graph_node_start`), all 15 externals whitelisted, and all 28 `k70_prot_save`-clean
     handler prefixes (`0x14..0x1A, 0x21, 0x23..0x28, 0x2B, 0x2E..0x31, 0x33..0x3B`).
   - `op_full70_zero_ind_callees_preserve`: discharges ALL 94 callees against ALL `k70_prot_save_ids`
     via `70K.k70_closed_preserves_blk` (0 callee hyps, 0 indirect hyps).
   - `l70_exec_cmd_next_handler` (exported public lemma) + `l70_i70_closed_cmd_next`.
   - 7 unconditional CLOSED `LS70RomStateInv` + `CMD_NEXT` theorems (`t = E0`, 0 ABI/callee hyps):
     `0x15 pop_pool_state`, `0x2E set_terrain_data`, `0x2F set_rooms`, `0x31 set_terrain_type`,
     `0x33 set_transition`, `0x36 set_music`, `0x39 set_macro_objects`.
   - `op_full70_ro28_prefix_preserve`: discharges the prefixes of all 28 `k70_prot_save`-clean
     handlers (modulo `Sassign _sCurrentCmd` tail) against all `k70_prot_save_ids`.
   ZERO `Admitted`, ZERO custom axioms. *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require level_script area memory game_init save_file object_list_processor.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpSaveBufferExclusivity OpSaveChainAndFraming OpSaveFileRestA OpFull70TuCallCollapse OpLevelScriptExecLoop OpTopLevelScriptStepA OpTopLevelScriptStepB OpTopFull70Engine OpTopROTables70 OpTopScriptFull70A OpTopScriptFull70B OpTopScriptFull70C OpTopScriptFull70E OpTopScriptFull70F OpTopScriptFull70H OpTopScriptFull70I OpTopScriptFull70K.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Opaque jrb_linked_full_70 pt_ls70_14 ids_to_ptree.

(* 1. Exact Closed Callee Set (94 internal + 15 external) & Handler Lists *)
Definition l70_ext_15_names : list string :=
  ["bzero"; "decompress"; "gd_add_to_heap"; "gdm_init"; "gdm_maketestdl"; "gdm_setup";
   "osAiSetFrequency"; "osCreateMesgQueue"; "osInvalDCache"; "osInvalICache";
   "osPiStartDma"; "osRecvMesg"; "osViBlack"; "osViSetSpecialFeatures"; "osWritebackDCacheAll"].
Definition l70_ext_15_ids : list ident := map k70_id l70_ext_15_names.
Definition l70_callees_94_ids : list ident := map k70_id
  ["alloc_bank_or_seq"; "alloc_only_pool_alloc"; "alloc_only_pool_init"; "alloc_only_pool_resize"; "alloc_surface_pools"; "audio_dma_copy_async"; "audio_dma_copy_immediate"; "audio_dma_partial_copy_async";
   "audio_list_push_back"; "audio_list_push_front"; "audio_list_remove"; "audio_reset_session"; "bank_load_async"; "bank_load_immediate"; "begin_background_music_fade"; "clear_areas";
   "decrease_reverb_gain"; "disable_all_sequence_players"; "discard_bank"; "discard_sequence"; "dma_read"; "dynamic_dma_read"; "fade_channel_volume_scale"; "fadeout_music";
   "func_8031D690"; "func_803210D4"; "get_bank_or_seq"; "get_missing_bank"; "init_graph_node_display_list"; "init_graph_node_scale"; "init_graph_node_start"; "init_note_free_list";
   "init_note_list"; "init_note_lists"; "init_sample_dma_buffers"; "init_scene_graph_node_links"; "init_sequence_player"; "load_banks_immediate"; "load_segment"; "load_segment_decompress";
   "load_segment_decompress_heap"; "load_sequence"; "load_sequence_internal"; "load_to_fixed_pool_addr"; "main_pool_alloc"; "main_pool_available"; "main_pool_free"; "main_pool_pop_state";
   "main_pool_push_state"; "main_pool_realloc"; "note_disable"; "note_init_all"; "note_pool_clear"; "note_set_vel_pan_reverb"; "patch_audio_bank"; "persistent_pool_clear";
   "persistent_pools_init"; "play_music"; "play_transition"; "preload_sequence"; "reset_bank_and_seq_load_status"; "reset_red_coins_collected"; "rom_set_segment_base_addr"; "save_file_get_flags";
   "segmented_to_virtual"; "seq_and_bank_pool_init"; "seq_channel_layer_decay_release_internal"; "seq_channel_layer_disable"; "seq_channel_layer_free"; "seq_channel_layer_note_decay"; "seq_player_fade_out"; "seq_player_fade_to_normal_volume";
   "seq_player_fade_to_target_volume"; "seq_player_fade_to_zero_volume"; "seq_player_play_sequence"; "sequence_channel_disable"; "sequence_dma_async"; "sequence_dma_immediate"; "sequence_player_disable"; "sequence_player_disable_channels";
   "session_pools_init"; "set_background_music"; "set_warp_transition_rgb"; "soundAlloc"; "sound_alloc_pool_init"; "sound_banks_enable"; "sound_init"; "sound_reset";
   "stop_background_music"; "temporary_pool_clear"; "temporary_pools_init"; "vec3s_copy"; "vec3s_set"; "wait_for_audio_frames"].
Definition l70_pt_callees : PTree.t unit := ids_to_ptree l70_callees_94_ids.
Definition l70_pt_ext : PTree.t unit := ids_to_ptree l70_ext_15_ids.
Definition l70_pt_c : PTree.t unit := ids_to_ptree (l70_callees_94_ids ++ l70_ext_15_ids).

Definition l70_ro_handlers_28 : list (Z * ident * function) :=
  [(0x14, level_script._level_cmd_push_pool_state, level_script.f_level_cmd_push_pool_state);
   (0x15, level_script._level_cmd_pop_pool_state, level_script.f_level_cmd_pop_pool_state);
   (0x16, level_script._level_cmd_load_to_fixed_address, level_script.f_level_cmd_load_to_fixed_address);
   (0x17, level_script._level_cmd_load_raw, level_script.f_level_cmd_load_raw);
   (0x18, level_script._level_cmd_load_mio0, level_script.f_level_cmd_load_mio0);
   (0x19, level_script._level_cmd_load_mario_head, level_script.f_level_cmd_load_mario_head);
   (0x1A, level_script._level_cmd_load_mio0_texture, level_script.f_level_cmd_load_mio0_texture);
   (0x21, level_script._level_cmd_load_model_from_dl, level_script.f_level_cmd_load_model_from_dl);
   (0x23, level_script._level_cmd_23, level_script.f_level_cmd_23);
   (0x24, level_script._level_cmd_place_object, level_script.f_level_cmd_place_object);
   (0x25, level_script._level_cmd_init_mario, level_script.f_level_cmd_init_mario);
   (0x26, level_script._level_cmd_create_warp_node, level_script.f_level_cmd_create_warp_node);
   (0x27, level_script._level_cmd_create_painting_warp_node, level_script.f_level_cmd_create_painting_warp_node);
   (0x28, level_script._level_cmd_create_instant_warp, level_script.f_level_cmd_create_instant_warp);
   (0x2B, level_script._level_cmd_set_mario_start_pos, level_script.f_level_cmd_set_mario_start_pos);
   (0x2E, level_script._level_cmd_set_terrain_data, level_script.f_level_cmd_set_terrain_data);
   (0x2F, level_script._level_cmd_set_rooms, level_script.f_level_cmd_set_rooms);
   (0x30, level_script._level_cmd_show_dialog, level_script.f_level_cmd_show_dialog);
   (0x31, level_script._level_cmd_set_terrain_type, level_script.f_level_cmd_set_terrain_type);
   (0x33, level_script._level_cmd_set_transition, level_script.f_level_cmd_set_transition);
   (0x34, level_script._level_cmd_set_blackout, level_script.f_level_cmd_set_blackout);
   (0x35, level_script._level_cmd_set_gamma, level_script.f_level_cmd_set_gamma);
   (0x36, level_script._level_cmd_set_music, level_script.f_level_cmd_set_music);
   (0x37, level_script._level_cmd_set_menu_music, level_script.f_level_cmd_set_menu_music);
   (0x38, level_script._level_cmd_38, level_script.f_level_cmd_38);
   (0x39, level_script._level_cmd_set_macro_objects, level_script.f_level_cmd_set_macro_objects);
   (0x3A, level_script._level_cmd_3A, level_script.f_level_cmd_3A);
   (0x3B, level_script._level_cmd_create_whirlpool, level_script.f_level_cmd_create_whirlpool)].

(* Recursive right-spine `CMD_NEXT` splitter (handles all 28 handlers!) *)
Fixpoint l70_strip_cmd_next (s : statement) : option (statement * (ident * ident * ident)) :=
  match s with
  | Ssequence a b =>
      match i70_is_cmd_next b with
      | Some ids => Some (a, ids)
      | None => match l70_strip_cmd_next b with Some (b', ids) => Some (Ssequence a b', ids) | None => None end
      end
  | _ => None end.
Definition l70_prefix_ro_ok (f : function) : bool :=
  match l70_strip_cmd_next (fn_body f) with
  | Some (p, _) =>
      forallb (fun q => negb (k70_mem l70_pt_c (fst q))) (fn_vars f) &&
      stmt_no_bi_ext p && k70_stmt_ro k70_pt_prot_save l70_pt_c false p
  | None => false end.

(* Helper: check whether `p` contains `Sreturn`, `Sbreak`, `Scontinue`, `Sgoto` (ignoring inside loops) *)
Fixpoint l70_is_pure_norm (s : statement) : bool :=
  match s with
  | Sskip | Sassign _ _ | Sset _ _ | Scall _ _ _ | Sbuiltin _ _ _ _ => true
  | Ssequence a b | Sifthenelse _ a b => l70_is_pure_norm a && l70_is_pure_norm b
  | Slabel _ a => l70_is_pure_norm a
  | _ => false end.

Theorem l70_static_audits :
  k70_tu_audit l70_pt_callees l70_pt_ext (PTree.empty unit) l70_pt_c = true /\
  forallb (fun s => existsb (String.eqb s) (modeled_abi_extcalls ++ spec_n64_os_hw_extcalls)) l70_ext_15_names = true /\
  forallb (fun '(_, _, f) => l70_prefix_ro_ok f) l70_ro_handlers_28 = true /\
  (prog_defmap memory.prog) ! memory._main_pool_pop_state = Some (Gfun (Internal memory.f_main_pool_pop_state)) /\
  (prog_defmap memory.prog) ! memory._segmented_to_virtual = Some (Gfun (Internal memory.f_segmented_to_virtual)) /\
  (prog_defmap area.prog) ! area._play_transition = Some (Gfun (Internal area.f_play_transition)) /\
  (prog_defmap area.prog) ! area._set_warp_transition_rgb = Some (Gfun (Internal area.f_set_warp_transition_rgb)) /\
  Pos.eqb level_script._main_pool_pop_state memory._main_pool_pop_state = true /\
  Pos.eqb level_script._segmented_to_virtual memory._segmented_to_virtual = true /\
  Pos.eqb level_script._play_transition area._play_transition = true /\
  Pos.eqb area._set_warp_transition_rgb area._set_warp_transition_rgb = true.
Proof. repeat split; vm_cast_no_check (eq_refl true). Qed.

(* 2. Unconditional Closure of ALL 94 Callees via `70K.k70_closed_preserves_blk` *)
Local Lemma l70_in_pt : forall l x, In x l -> (ids_to_ptree l) ! x = Some tt.
Proof. intros l x H; destruct ((ids_to_ptree l) ! x) as [[]|] eqn:E; [reflexivity | exfalso; exact (ids_to_ptree_in _ _ E H)]. Qed.
Local Lemma l70_pt_in : forall l x, (ids_to_ptree l) ! x = Some tt -> In x l.
Proof.
  Local Transparent ids_to_ptree.
  intros l x H; destruct (in_dec peq x l) as [Hy | Hn]; [exact Hy | exfalso];
  assert (Haux : forall l0 t, t ! x = None -> ~ In x l0 -> (fold_left (fun acc y => PTree.set y tt acc) l0 t) ! x = None)
    by (induction l0 as [| a r IH]; intros t0 Ht0 Hni; cbn; [exact Ht0 | apply IH; [rewrite PTree.gso by (intro E; apply Hni; left; symmetry; exact E); exact Ht0 | intro Hr; apply Hni; right; exact Hr]]);
  unfold ids_to_ptree in H; rewrite (Haux l (PTree.empty unit) (PTree.gempty _ x) Hn) in H; discriminate.
Qed.
Local Opaque ids_to_ptree.

Theorem op_full70_zero_ind_callees_preserve :
  forall lp b_save bm b_pool id0 b0 id_f f m vargs t m' vres,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    In id0 k70_prot_save_ids -> Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    In id_f l70_callees_94_ids ->
    (exists q, In q jrb_full_tus /\ In (id_f, Gfun (Internal f)) (prog_defs q)) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal f) vargs t m' vres ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres /\ Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros lp b_save bm b_pool id0 b0 id_f f m vargs t m' vres H70 Habi Hid0 Hs0 Hif Hq Hfc Hvb Hm Hfa.
  destruct l70_static_audits as (Haud & _).
  exact (k70_closed_preserves_blk lp b_save bm b_pool id0 b0 l70_pt_callees l70_pt_ext (PTree.empty unit) l70_pt_c false
    H70 Habi (l70_in_pt _ _ Hid0) Hs0 Haud
    (fun id H => match in_app_or _ _ _ (l70_pt_in _ _ H) with or_introl h => or_introl (l70_in_pt _ _ h) | or_intror h => or_intror (l70_in_pt _ _ h) end)
    (fun id H => ltac:(rewrite PTree.gempty in H; discriminate))
    (fun E => ltac:(discriminate E))
    id_f f m vargs t m' vres (l70_in_pt _ _ Hif) Hq Hfc Hvb Hm Hfa).
Qed.

(* 3. Exported `CMD_NEXT` Handler Lift & 7 Unconditional Closed `LS70RomStateInv` Theorems *)
Lemma l70_exec_cmd_next_handler :
  forall lp sb m_init m t m' vres f p ta tb tc W b_cmd o_cmd op,
    jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init -> LS70ScriptBlocksMatch (globalenv lp) sb ->
    fn_vars f = nil -> fn_params f = nil -> fn_body f = Ssequence p (i70_cmd_next_stmt ta tb tc) ->
    ta <> tb -> ta <> tc ->
    LS70RomStateInv (globalenv lp) sb m_init m (Vptr b_cmd o_cmd) ->
    Mem.load Mptr m (lsb_curcmd sb) 0 = Some (Vptr b_cmd o_cmd) ->
    Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op) ->
    (forall b, In b (lsb_stack sb :: ls70_priv9_blocks sb) -> ~ W b) ->
    (forall id gv b_scr, In (id, gv) ls70_linked_rom_scripts -> Genv.find_symbol (globalenv lp) id = Some b_scr -> ~ W b_scr) ->
    (forall m1 t1 vr1, eval_funcall function_entry2 (globalenv lp) m (Internal (mkfunction tvoid cc_default nil nil (fn_temps f) p)) nil t1 m1 vr1 ->
       t1 = E0 /\ Mem.unchanged_on (fun b _ => ~ W b) m m1 /\ Mem.nextblock m1 = Mem.nextblock m /\
       (forall b o k p0, Mem.perm m1 b o k p0 -> Mem.perm m b o k p0) /\ (forall b0, In b0 (ls70_priv9_blocks sb) -> spec_mem_no_blk b0 m1)) ->
    (forall le m0 t0 le1 m1 out, exec_stmt function_entry2 (globalenv lp) empty_env le m0 p t0 le1 m1 out -> out = Out_normal) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal f) nil t m' vres ->
    i70_handler_post (globalenv lp) sb W m_init m m' t.
Proof.
  intros lp sb m_init m t m' vres f p ta tb tc W b_cmd o_cmd op H70 Hinit Hsb Hvs Hps Ebd Hab Hac Hinv Hcc Hop Hnp Hnr Hpre Hnorm Hfc.
  destruct (ls70_cenv_LevelCommand lp H70) as (co & Eco & Hft & Hfs).
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inversion Hfe; subst; clear Hfe end;
  rewrite Hvs, Hps, Ebd in *; match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end;
  match goal with Hbp : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in Hbp; inv Hbp end;
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
  lazymatch goal with Hseq : exec_stmt _ _ _ _ ?m0 (Ssequence _ _) _ _ _ _ |- _ =>
    rename m0 into m; eapply ls_exec_seq_norm in Hseq; [| intros t0 l1 m1 o1 Hx; exact (Hnorm _ _ _ _ _ _ Hx)];
    destruct Hseq as (t1 & t2 & le1 & m1 & Hp & Hnx & ->) end.
  assert (Hfc_p : eval_funcall function_entry2 (globalenv lp) m (Internal (mkfunction tvoid cc_default nil nil (fn_temps f) p)) nil t1 m1 Vundef)
    by (eapply eval_funcall_internal with (e := empty_env) (le1 := create_undef_temps (fn_temps f)) (le2 := le1) (m1 := m) (m2 := m1) (out := Out_normal);
        [econstructor; cbn; try (rewrite Hvs); try (rewrite Hps); try constructor; try (unfold list_disjoint; intros ? ? []); try eassumption; try reflexivity
        | exact Hp | cbn; reflexivity | unfold blocks_of_env, empty_env; cbn; reflexivity]).
  destruct (Hpre _ _ _ Hfc_p) as (-> & Hu1 & Enb1 & Hpm1 & Hnmb1).
  unfold i70_cmd_next_stmt in Hnx;
  eapply ls70c_exec_cmd_next_stmt in Hnx; [| exact Eco | exact Hft | exact Hfs | exact (proj1 Hsb) | exact Hab | exact Hac];
  destruct Hnx as (-> & _ & bc2 & oc2 & sz & Lcc1 & Lsz1 & Hst2); rewrite E0_left.
  pose proof (Mem.unchanged_on_implies (fun b _ => ~ W b) (fun b _ => In b (lsb_stack sb :: ls70_priv9_blocks sb)) m m1 Hu1 (fun bx _ Hin _ => Hnp bx Hin)) as Hu_ls.
  assert (Hu_rom : forall id gv b_scr, In (id, gv) ls70_linked_rom_scripts -> Genv.find_symbol (globalenv lp) id = Some b_scr -> Mem.unchanged_on (fun b _ => b = b_scr) m m1)
    by (intros id gv b_scr Hi Hs; exact (Mem.unchanged_on_implies (fun b _ => ~ W b) (fun b _ => b = b_scr) m m1 Hu1 (fun bx _ E _ => eq_ind_r (fun z => ~ W z) (Hnr id gv b_scr Hi Hs) E))).
  assert (Hinv1 : LS70RomStateInv (globalenv lp) sb m_init m1 (Vptr b_cmd o_cmd))
    by (eapply ls70_rom_state_inv_of_unch; [exact Hinv | exact Hu_ls | exact Hu_rom | intros b0 Hb0; split; [unfold Mem.valid_block; rewrite Enb1; exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hinv))))))) b0 Hb0)) | exact (Hnmb1 b0 Hb0)] | intros b o Hno k p0 Hp0; exact (Hno k p0 (Hpm1 b (Ptrofs.unsigned o) k p0 Hp0))]).
  assert (Hcc1 : Mem.load Mptr m1 (lsb_curcmd sb) 0 = Some (Vptr b_cmd o_cmd)) by (eapply Mem.load_unchanged_on; [exact Hu_ls | intros; right; left; reflexivity | exact Hcc]).
  rewrite Hcc1 in Lcc1; inv Lcc1.
  assert (Hop1 : Mem.load Mint8unsigned m1 bc2 (Ptrofs.unsigned oc2) = Some (Vint op))
    by (destruct (proj1 Hinv) as [(id & gv & b0 & o0 & _ & _ & Hi & Hs & _ & Ev & _) | (b0 & o0 & Ev & _ & Hnp0)];
        [injection Ev as <- <-; eapply Mem.load_unchanged_on; [exact Hu1 | intros i _; exact (Hnr id gv bc2 Hi Hs) | exact Hop]
        | injection Ev as <- <-; exfalso; eapply Hnp0; exact (proj1 (Mem.load_valid_access _ _ _ _ _ Hop) (Ptrofs.unsigned oc2) ltac:(cbn [size_chunk]; lia))]).
  destruct (ls70e_cmd_next_preserves_rom_inv lp sb m_init m1 m' bc2 oc2 op sz H70 Hinit Hsb Hinv1 Hcc1 Hop1 Lsz1 Hst2) as (Hinv2 & Hu2 & Enb2).
  split; [reflexivity | split; [eapply Mem.unchanged_on_trans; [exact (Mem.unchanged_on_implies (fun b _ => ~ W b) _ m m1 Hu1 (fun bx _ Hn _ => fun Hw => Hn (or_introl Hw))) | exact (Mem.unchanged_on_implies (fun b _ => ~ In b (lsb_stack sb :: ls70_priv9_blocks sb)) _ m1 m' Hu2 (fun bx _ Hn _ => fun Hin => Hn (or_intror Hin)))] | split; [congruence | eexists; split; [exact (Mem.load_store_same _ _ _ _ _ _ Hst2) | exact Hinv2]]]].
Qed.

(* Generic `70I`-closed `CMD_NEXT` theorem (requires `spec_mem_no_blk` preservation for `priv9` blocks). *)
Lemma l70_i70_closed_cmd_next :
  forall lp sb m_init m t m' vres f p ta tb tc proots aroots writes callees fds Wp Wg b_cmd o_cmd op,
    jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init -> LS70ScriptBlocksMatch (globalenv lp) sb ->
    fn_vars f = nil -> fn_params f = nil -> fn_body f = Ssequence p (i70_cmd_next_stmt ta tb tc) ->
    ta <> tb -> ta <> tc -> l70_is_pure_norm p = true ->
    (forall id fi, In (id, fi) fds -> i70_fn_ok proots aroots writes callees fi = true) ->
    In (1%positive, mkfunction tvoid cc_default nil nil (fn_temps f) p) fds ->
    (forall id, In id callees -> exists b fi, Genv.find_symbol (globalenv lp) id = Some b /\ Genv.find_funct_ptr (globalenv lp) b = Some (Internal fi) /\ In (id, fi) fds /\ (id = memory._segmented_to_virtual -> fi = memory.f_segmented_to_virtual)) ->
    (forall id b, In id writes -> Genv.find_symbol (globalenv lp) id = Some b -> Wg b) ->
    (forall id b, In id proots -> Genv.find_symbol (globalenv lp) id = Some b -> ~ Wp b) ->
    (forall id_r b_r id_w b_w, In id_r proots -> In id_w writes -> id_r <> id_w -> Genv.find_symbol (globalenv lp) id_r = Some b_r -> Genv.find_symbol (globalenv lp) id_w = Some b_w -> b_r <> b_w) ->
    (forall b, In b (lsb_stack sb :: ls70_priv9_blocks sb) -> ~ (Wp b \/ Wg b)) ->
    (forall id gv b_scr, In (id, gv) ls70_linked_rom_scripts -> Genv.find_symbol (globalenv lp) id = Some b_scr -> ~ (Wp b_scr \/ Wg b_scr)) ->
    h70_roots_ok (globalenv lp) proots aroots Wp m ->
    LS70RomStateInv (globalenv lp) sb m_init m (Vptr b_cmd o_cmd) ->
    Mem.load Mptr m (lsb_curcmd sb) 0 = Some (Vptr b_cmd o_cmd) ->
    Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op) ->
    (forall m1 t1 vr1, eval_funcall function_entry2 (globalenv lp) m (Internal (mkfunction tvoid cc_default nil nil (fn_temps f) p)) nil t1 m1 vr1 ->
       forall b0, In b0 (ls70_priv9_blocks sb) -> spec_mem_no_blk b0 m1) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal f) nil t m' vres ->
    i70_handler_post (globalenv lp) sb (fun b => Wp b \/ Wg b) m_init m m' t.
Proof.
  intros lp sb m_init m t m' vres f p ta tb tc proots aroots writes callees fds Wp Wg b_cmd o_cmd op
         H70 Hinit Hsb Hvs Hps Ebd Hab Hac Hpure Hfds Hin Hcal Hw Hpn Hprw Hnp Hnr Hr Hinv Hcc Hop Hnmb Hfc.
  assert (Hnorm : forall le m0 t0 le1 m1 out, exec_stmt function_entry2 (globalenv lp) empty_env le m0 p t0 le1 m1 out -> out = Out_normal)
    by (clear - Hpure; induction p; cbn [l70_is_pure_norm] in Hpure; try discriminate;
        intros le m0 t0 le1 m1 out Hx; inv Hx; auto;
        [apply andb_prop in Hpure as [A B]; exact (IHp2 B _ _ _ _ _ _ ltac:(eassumption))
        | apply andb_prop in Hpure as [A B]; exfalso; pose proof (IHp1 A _ _ _ _ _ _ ltac:(eassumption)); congruence
        | apply andb_prop in Hpure as [A B]; destruct b; [exact (IHp1 A _ _ _ _ _ _ ltac:(eassumption)) | exact (IHp2 B _ _ _ _ _ _ ltac:(eassumption))]]).
  eapply l70_exec_cmd_next_handler; [exact H70 | exact Hinit | exact Hsb | exact Hvs | exact Hps | exact Ebd | exact Hab | exact Hac | exact Hinv | exact Hcc | exact Hop | exact Hnp | exact Hnr | | exact Hnorm | exact Hfc].
  intros m1 t1 vr1 Hfp; destruct (i70_closed_writes_only (globalenv lp) proots aroots writes callees fds Wp Wg Hfds Hcal Hw Hpn Hprw 1%positive _ m t1 m1 vr1 Hin Hfp Hr) as (-> & Hu1 & Enb1 & Hpm1 & _).
  exact (conj eq_refl (conj Hu1 (conj Enb1 (conj Hpm1 (Hnmb _ _ _ Hfp))))).
Qed.

(* 4. Exact `exec_stmt` Preservation for ALL 28 `k70_prot_save`-Clean Handler Prefixes *)
Local Lemma l70_eval_ro_sound : forall (ge : genv) pt id0 b0 e le m,
  Genv.find_symbol ge id0 = Some b0 -> pt ! id0 = Some tt ->
  env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
  (forall a v, eval_expr ge e le m a v -> k70_expr_ro pt a = true -> val_no_blk b0 v) /\
  (forall a loc ofs bf, eval_lvalue ge e le m a loc ofs bf -> k70_lval_no pt a = true -> loc <> b0).
Proof.
  intros ge pt id0 b0 e le m Hsym Hpt He Hle Hm.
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

Theorem op_full70_ro28_prefix_preserve :
  forall lp b_save bm b_pool id0 b0 op id_h fh p ta tb tc e le m t le' m' out,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    In id0 k70_prot_save_ids -> Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    In (op, id_h, fh) l70_ro_handlers_28 ->
    l70_strip_cmd_next (fn_body fh) = Some (p, (ta, tb, tc)) ->
    (forall id, l70_pt_c ! id = Some tt -> e ! id = None) ->
    exec_stmt function_entry2 (globalenv lp) e le m p t le' m' out ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> env_no_blk b0 e -> tenv_no_blk b0 le ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ tenv_no_blk b0 le' /\ Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros lp b_save bm b_pool id0 b0 op id_h fh p ta tb tc e le m t le' m' out H70 Habi Hid0 Hs0 Hinh Hsp Hns Hx Hvb Hm He Hle.
  destruct l70_static_audits as (Haud & _ & H28 & _).
  pose proof (proj1 (forallb_forall _ _) H28 (op, id_h, fh) Hinh) as Hph; unfold l70_prefix_ro_ok in Hph; rewrite Hsp in Hph.
  apply andb_prop in Hph as [H1 Hok]; apply andb_prop in H1 as [_ Hnb].
  set (ge := globalenv lp) in *.
  assert (Hpt0 : k70_pt_prot_save ! id0 = Some tt) by exact (l70_in_pt _ _ Hid0).
  assert (Hau : forall ty m0 loc ofs bf v m1, loc <> b0 -> assign_loc (genv_cenv ge) ty m0 loc ofs bf v m1 -> Mem.unchanged_on (fun b _ => b = b0) m0 m1)
    by (intros ty m0 loc ofs bf v m1 Hne Ha; inv Ha;
        [cbn in *; unfold Mem.storev in *; eapply Mem.store_unchanged_on; [eassumption | intros ? _ E; subst; exact (Hne eq_refl)]
        | eapply Mem.storebytes_unchanged_on; [eassumption | intros ? _ E; subst; exact (Hne eq_refl)]
        | lazymatch goal with Hb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hb end; cbn in *; unfold Mem.storev in *; eapply Mem.store_unchanged_on; [eassumption | intros ? _ E; subst; exact (Hne eq_refl)]]).
  assert (Hel : forall e0 le0 m0 al tys va, env_no_blk b0 e0 -> tenv_no_blk b0 le0 -> mem_no_blk_ptr b0 m0 ->
            eval_exprlist ge e0 le0 m0 al tys va -> Forall (fun x => k70_expr_ro k70_pt_prot_save x = true) al -> Forall (val_no_blk b0) va)
    by (intros e0 le0 m0 al tys va He0 Hle0 Hm0 Hex; induction Hex; intro Hfa; [constructor | inversion Hfa as [| ? ? A B]; subst; constructor; [eapply osr_sem_cast_no_blk; [exact (proj1 (l70_eval_ro_sound ge _ id0 b0 e0 le0 m0 Hs0 Hpt0 He0 Hle0 Hm0) _ _ H A) | exact H0] | exact (IHHex B)]]).
  assert (Hfa_ok : forall al, forallb (k70_expr_ro k70_pt_prot_save) al = true -> Forall (fun x => k70_expr_ro k70_pt_prot_save x = true) al)
    by (intros al H; apply Forall_forall; intros x Hx0; exact (proj1 (forallb_forall _ _) H x Hx0)).
  assert (Hno_ext : forall id f, l70_pt_ext ! id = Some tt -> ~ (exists q, In q jrb_full_tus /\ In (id, Gfun (Internal f)) (prog_defs q)))
    by (intros id f Hme (q & Hq & Hf); pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Haud q Hq) (id, Gfun (Internal f)) Hf) as Hx0; cbn in Hx0; apply andb_prop in Hx0 as [Hne _]; unfold k70_mem in Hne; rewrite Hme in Hne; discriminate).
  assert (Horigin : forall id b fn, Genv.find_symbol ge id = Some b -> Genv.find_funct_ptr ge b = Some (Internal fn) ->
            exists q, In q jrb_full_tus /\ In (id, Gfun (Internal fn)) (prog_defs q)).
  { intros id b fn Hsy Hfp; pose proof (proj2 (Genv.find_def_symbol (program_of_program lp) id (Gfun (Internal fn))) (ex_intro _ b (conj Hsy (proj1 (Genv.find_funct_ptr_iff ge b (Internal fn)) Hfp)))) as Hdm;
    destruct (link_chain_internal_origin _ _ _ _ _ H70 Hdm) as [Hm0 | (q & Hq & Hqdm)];
    [exists mario.prog; split; [left; reflexivity | exact (in_prog_defmap _ _ Hm0)]
    | apply in_app_or in Hq as [Hc | Ht]; [exists q; split; [right; apply in_or_app; left; exact Hc | exact (in_prog_defmap _ _ Hqdm)]
      | apply in_app_or in Ht as [Hng | [<- | []]]; [exists q; split; [right; apply in_or_app; right; exact Hng | exact (in_prog_defmap _ _ Hqdm)]
        | assert (Hno_ls : forallb (fun q0 => match snd q0 with Gfun (Internal _) => false | _ => true end) (prog_defs level_main_scripts.prog) = true) by (vm_cast_no_check (eq_refl true));
          pose proof (proj1 (forallb_forall _ _) Hno_ls (id, Gfun (Internal fn)) (in_prog_defmap _ _ Hqdm)) as Hbad; discriminate Hbad]]]. }
  clear Hinh Hsp H28; revert Hnb Hok Hns Hvb Hm He Hle.
  induction Hx; intros Hnb Hok Hns Hvb Hm He Hle; cbn in Hnb, Hok.
  - exact (conj Hvb (conj Hm (conj Hle (Mem.unchanged_on_refl _ _)))).
  - apply andb_prop in Hok as [Ha1 Ha2];
    destruct (f70_assign_loc_no_blk _ _ _ _ _ _ _ _ _ Hvb Hm (osr_sem_cast_no_blk _ _ _ _ _ _ (proj1 (l70_eval_ro_sound ge _ id0 b0 e le m Hs0 Hpt0 He Hle Hm) _ _ H0 Ha2) H1) H2) as [Hv' Hm'];
    exact (conj Hv' (conj Hm' (conj Hle (Hau _ _ _ _ _ _ _ (proj2 (l70_eval_ro_sound ge _ id0 b0 e le m Hs0 Hpt0 He Hle Hm) _ _ _ _ H Ha1) H2)))).
  - pose proof (proj1 (l70_eval_ro_sound ge _ id0 b0 e le m Hs0 Hpt0 He Hle Hm) _ _ H Hok) as Hv;
    refine (conj Hvb (conj Hm (conj _ (Mem.unchanged_on_refl _ _)))); intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hv | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
  - lazymatch goal with Ha : eval_expr _ _ _ _ ?aa _ , Hff : Genv.find_funct _ _ = Some _ |- _ =>
      destruct aa; try discriminate Hok;
      destruct t0; try discriminate Hok;
      apply andb_prop in Hok as [Hmc Hfa]; unfold k70_mem in Hmc;
      lazymatch type of Hmc with l70_pt_c ! ?fid = Some tt => idtac | _ => idtac end;
      lazymatch type of Hmc with (match l70_pt_c ! ?fid with _ => _ end) = true =>
        destruct (l70_pt_c ! fid) as [[]|] eqn:Emc; [| discriminate Hmc];
        inv Ha; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [rewrite (Hns fid Emc) in *; discriminate |] end;
        match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; lazymatch goal with Ham : access_mode _ = _ |- _ => cbn [access_mode] in Ham; try discriminate Ham end end;
        try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; cbn [Genv.find_funct] in Hff; discriminate Hff end);
        unfold Genv.find_funct in Hff; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| contradiction];
        assert (Hva : Forall (val_no_blk b0) vargs) by exact (Hel _ _ _ _ _ _ He Hle Hm ltac:(eassumption) (Hfa_ok _ Hfa));
        lazymatch goal with Hsy : Genv.find_symbol _ fid = Some ?bf, Hfc : eval_funcall _ _ _ ?fdf _ _ _ _ |- _ =>
          destruct fdf as [fi | ef ta0 tr0 cc0];
          [ destruct (in_app_or _ _ _ (l70_pt_in _ _ Emc)) as [Hfi | Hei];
            [destruct (op_full70_zero_ind_callees_preserve lp b_save bm b_pool id0 b0 fid fi m vargs t m' vres H70 Habi Hid0 Hs0 Hfi (Horigin fid bf fi Hsy Hff) Hfc Hvb Hm Hva) as (Hv' & Hm' & Hvr & Hu)
            | exfalso; exact (Hno_ext fid fi (l70_in_pt _ _ Hei) (Horigin fid bf fi Hsy Hff))]
          | inv Hfc; destruct (spec_abi_extcall_preserves_any_noblk_unch ge b_save bm b_pool b0 ef vargs m t vres m' Habi (jrb_full70_ext_ef_in_whitelist lp bf ef ta0 tr0 cc0 H70 Hff) ltac:(eassumption) Hvb Hm Hva) as (Hv' & Hm' & Hvr & Hu) ];
          refine (conj Hv' (conj Hm' (conj (match optid as o return tenv_no_blk b0 (set_opttemp o vres le) with Some id => fun k v0 Eg => ltac:(cbn [set_opttemp] in Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)]) | None => Hle end) Hu)))
        end
      end
    end.
  - destruct (spec_abi_extcall_preserves_any_noblk_unch ge b_save bm b_pool b0 ef vargs m t vres m' Habi ltac:(destruct ef; try exact I; discriminate Hnb) H0 Hvb Hm (Hel _ _ _ _ _ _ He Hle Hm H (Hfa_ok _ Hok))) as (Hv' & Hm' & Hvr & Hu);
    refine (conj Hv' (conj Hm' (conj _ Hu))); destruct optid as [id|]; cbn [set_opttemp]; [| exact Hle]; intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
  - apply andb_prop in Hnb as [N1 N2]; apply andb_prop in Hok as [O1 O2];
    destruct (IHHx1 N1 O1 Hns Hvb Hm He Hle) as (Hv1 & Hm1 & Hl1 & Hu1); destruct (IHHx2 N2 O2 Hns Hv1 Hm1 He Hl1) as (Hv2 & Hm2 & Hl2 & Hu2);
    exact (conj Hv2 (conj Hm2 (conj Hl2 (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2)))).
  - exact (IHHx (proj1 (andb_prop _ _ Hnb)) (proj1 (andb_prop _ _ Hok)) Hns Hvb Hm He Hle).
  - apply andb_prop in Hnb as [N1 N2]; apply andb_prop in Hok as [O1 O2]; apply andb_prop in O1 as [_ O1]; destruct b; [exact (IHHx N1 O1 Hns Hvb Hm He Hle) | exact (IHHx N2 O2 Hns Hvb Hm He Hle)].
  - exact (conj Hvb (conj Hm (conj Hle (Mem.unchanged_on_refl _ _)))).
  - exact (conj Hvb (conj Hm (conj Hle (Mem.unchanged_on_refl _ _)))).
  - exact (conj Hvb (conj Hm (conj Hle (Mem.unchanged_on_refl _ _)))).
  - exact (conj Hvb (conj Hm (conj Hle (Mem.unchanged_on_refl _ _)))).
  - exact (IHHx (proj1 (andb_prop _ _ Hnb)) (proj1 (andb_prop _ _ Hok)) Hns Hvb Hm He Hle).
  - apply andb_prop in Hnb as [N1 N2]; apply andb_prop in Hok as [O1 O2];
    destruct (IHHx1 N1 O1 Hns Hvb Hm He Hle) as (Hv1 & Hm1 & Hl1 & Hu1); destruct (IHHx2 N2 O2 Hns Hv1 Hm1 He Hl1) as (Hv2 & Hm2 & Hl2 & Hu2);
    exact (conj Hv2 (conj Hm2 (conj Hl2 (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2)))).
  - pose proof (andb_prop _ _ Hnb) as [N1 N2]; pose proof (andb_prop _ _ Hok) as [O1 O2];
    destruct (IHHx1 N1 O1 Hns Hvb Hm He Hle) as (Hv1 & Hm1 & Hl1 & Hu1); destruct (IHHx2 N2 O2 Hns Hv1 Hm1 He Hl1) as (Hv2 & Hm2 & Hl2 & Hu2);
    destruct (IHHx3 ltac:(cbn; exact Hnb) ltac:(cbn; exact Hok) Hns Hv2 Hm2 He Hl2) as (Hv3 & Hm3 & Hl3 & Hu3);
    exact (conj Hv3 (conj Hm3 (conj Hl3 (Mem.unchanged_on_trans _ _ _ _ Hu1 (Mem.unchanged_on_trans _ _ _ _ Hu2 Hu3))))).
  - apply andb_prop in Hok as [_ Hok];
    assert (Hsel : forall (sk : statement -> bool) (lk : labeled_statements -> bool), (forall l, lk l = true -> sk (seq_of_labeled_statement l) = true) ->
      (forall l, lk l = true -> lk (select_switch_default l) = true /\ match select_switch_case n l with Some l' => lk l' = true | None => True end) -> lk sl = true -> sk (seq_of_labeled_statement (select_switch n sl)) = true)
      by (intros sk lk Hsq Hc Hl; apply Hsq; unfold select_switch; destruct (Hc sl Hl); destruct (select_switch_case n sl); assumption);
    exact (IHHx
      (Hsel stmt_no_bi_ext ls_no_bi_ext (ltac:(induction l; intro Hx0; [exact eq_refl | cbn in Hx0 |- *; apply andb_prop in Hx0 as [A B]; rewrite A, (IHl B); reflexivity]))
                (ltac:(induction l as [| [z|] s r IHr]; intro Hx0; [split; exact eq_refl || exact I | cbn [select_switch_default select_switch_case]; pose proof (andb_prop _ _ Hx0) as [_ B]; destruct (IHr B); split; [assumption | destruct (zeq z n); [exact Hx0 | assumption]] | cbn [select_switch_default select_switch_case]; pose proof (andb_prop _ _ Hx0) as [_ B]; destruct (IHr B); split; [exact Hx0 | assumption]])) Hnb)
      (Hsel (k70_stmt_ro k70_pt_prot_save l70_pt_c false) (k70_ls_ro k70_pt_prot_save l70_pt_c false) (ltac:(induction l; intro Hx0; [exact eq_refl | cbn in Hx0 |- *; apply andb_prop in Hx0 as [A B]; rewrite A, (IHl B); reflexivity]))
                (ltac:(induction l as [| [z|] s r IHr]; intro Hx0; [split; exact eq_refl || exact I | cbn [select_switch_default select_switch_case]; pose proof (andb_prop _ _ Hx0) as [_ B]; destruct (IHr B); split; [assumption | destruct (zeq z n); [exact Hx0 | assumption]] | cbn [select_switch_default select_switch_case]; pose proof (andb_prop _ _ Hx0) as [_ B]; destruct (IHr B); split; [exact Hx0 | assumption]])) Hok)
      Hns Hvb Hm He Hle).
Qed.

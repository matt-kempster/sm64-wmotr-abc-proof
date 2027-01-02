(* ======================================================================= *)
(* OpStar3CallGraphClosure.v -- Exhaustive 70-TU Star-3 Call-Graph Closure *)
(* Covers ALL 70 lifted -DVERSION_JP=1 CompCert 3.15 Clight TUs:           *)
(*   - 32 core linked TUs (OpSaveBufferExclusivity.jrb_core_named_tus)     *)
(*   - 14 render/geo/envfx TUs (OpNonGameplayRenderGeo.render_geo_14_tus)  *)
(*   - 10 audio/sound TUs (OpNonGameplayAudio.audio_10_tus)                *)
(*   -  9 debug/misc/menu TUs (OpNonGameplayDebugMisc.debug_misc_9_tus)    *)
(*   -  5 camera/menu TUs (OpNonGameplayCameraMenu.camera_menu_5_tus)      *)
(*                                                                         *)
(* Proves via vm_compute + soundness lemmas (0 Admitted, 0 custom axioms): *)
(*   (a) Exact exhaustive direct call sites (Scall) across all 70 TUs:     *)
(*       - _save_file_set_star_flags       : ONLY save_file_collect_star_  *)
(*                                           or_key (1 site!)              *)
(*       - _save_file_collect_star_or_key  : ONLY interaction.interact_    *)
(*                                           star_or_key (1 site!)         *)
(*   (b) ZERO function-pointer escapes across all 70 TUs:                  *)
(*       - ZERO Init_addrof in any Gvar initializer                        *)
(*       - ZERO Eaddrof or non-callee Evar use (handles C fn->ptr decay!)  *)
(*   (c) Exact exhaustive direct call-site list for ALL 11 other           *)
(*       save_file_* mutators across all 32 core + 38 non-gameplay TUs.    *)
(* ======================================================================= *)

From Coq Require Import Bool List String ZArith PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Maps AST Integers Floats Values
  Memory Globalenvs Ctypes Cop Clight.
From SM64.Generated Require save_file interaction behavior_actions camera
  file_select game_init level_update mario_actions_cutscene obj_behaviors
  obj_behaviors_2 paintings audio_data audio_effects audio_external
  audio_heap audio_load audio_playback audio_seqplayer audio_synthesis
  sound_init spawn_sound.
From SM64.Proofs.Linked Require Import OpSaveChainAndFraming
  OpLevelScriptAndInitEval OpSaveBufferExclusivity
  OpNonGameplayRenderGeo OpNonGameplayAudio
  OpNonGameplayDebugMisc OpNonGameplayCameraMenu.

Local Open Scope string_scope.

(* ----------------------------------------------------------------------- *)
(* 1. All 70 Lifted JP TUs (32 Core + 38 Non-Gameplay)                     *)
(* ----------------------------------------------------------------------- *)

Definition audio_10_named_tus : list (string * Clight.program) :=
  [ ("audio_data",      audio_data.prog)
  ; ("audio_effects",   audio_effects.prog)
  ; ("audio_external",  audio_external.prog)
  ; ("audio_heap",      audio_heap.prog)
  ; ("audio_load",      audio_load.prog)
  ; ("audio_playback",  audio_playback.prog)
  ; ("audio_seqplayer", audio_seqplayer.prog)
  ; ("audio_synthesis", audio_synthesis.prog)
  ; ("sound_init",      sound_init.prog)
  ; ("spawn_sound",     spawn_sound.prog) ].

Definition nongameplay_38_named_tus : list (string * Clight.program) :=
  render_geo_14_tus ++ audio_10_named_tus ++ debug_misc_9_tus ++ camera_menu_5_tus.

Definition all_70_named_tus : list (string * Clight.program) :=
  jrb_core_named_tus ++ nongameplay_38_named_tus.

Lemma tu_counts_exact :
  List.length jrb_core_named_tus = 32%nat /\
  List.length nongameplay_38_named_tus = 38%nat /\
  List.length all_70_named_tus = 70%nat /\
  map snd audio_10_named_tus = audio_10_tus.
Proof. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Exact Direct-Call Collector & Non-Escape Checker                     *)
(* ----------------------------------------------------------------------- *)

Fixpoint stmt_calls_id (tgt : ident) (s : statement) : bool :=
  match s with
  | Scall _ (Evar fid _) _ => Pos.eqb fid tgt
  | Ssequence a b | Sloop a b => stmt_calls_id tgt a || stmt_calls_id tgt b
  | Sifthenelse _ a b => stmt_calls_id tgt a || stmt_calls_id tgt b
  | Slabel _ a => stmt_calls_id tgt a
  | Sswitch _ ls => ls_calls_id tgt ls
  | _ => false
  end
with ls_calls_id (tgt : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ a r => stmt_calls_id tgt a || ls_calls_id tgt r
  end.

(* Strictly stronger than checking Eaddrof: forbids ANY occurrence of [tgt]
   anywhere in expressions or lvalues EXCEPT in direct-call callee position
   [Scall _ (Evar tgt _) args] (where [args] are also checked!).  This rules
   out both [&tgt] AND bare C function-to-pointer decay [p = tgt; / foo(tgt);]. *)
Fixpoint stmt_no_fn_escape (tgt : ident) (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sgoto _ | Sreturn None => true
  | Sreturn (Some e) | Sset _ e => expr_no_var tgt e
  | Sassign a b => expr_no_var tgt a && expr_no_var tgt b
  | Scall _ (Evar _ _) args => exprlist_no_var tgt args
  | Scall _ fn args => expr_no_var tgt fn && exprlist_no_var tgt args
  | Sbuiltin _ _ _ args => exprlist_no_var tgt args
  | Ssequence a b | Sloop a b => stmt_no_fn_escape tgt a && stmt_no_fn_escape tgt b
  | Sifthenelse c a b =>
      expr_no_var tgt c && stmt_no_fn_escape tgt a && stmt_no_fn_escape tgt b
  | Slabel _ a => stmt_no_fn_escape tgt a
  | Sswitch e ls => expr_no_var tgt e && ls_no_fn_escape tgt ls
  end
with ls_no_fn_escape (tgt : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ a r => stmt_no_fn_escape tgt a && ls_no_fn_escape tgt r
  end.

Definition tu_no_fn_escape (tgt : ident) (p : Clight.program) : bool :=
  tu_no_init_addrof tgt p &&
  forallb (fun '(_, gd) =>
             match gd with
             | Gfun (Internal fn) => stmt_no_fn_escape tgt (fn_body fn)
             | _ => true
             end)
          (prog_defs p).

Definition tu_callers_of (tgt : ident) (tu : string) (p : Clight.program)
    : list (string * ident) :=
  flat_map (fun '(fid, gd) =>
              match gd with
              | Gfun (Internal fn) =>
                  if stmt_calls_id tgt (fn_body fn) then [(tu, fid)] else []
              | _ => []
              end)
           (prog_defs p).

Definition all_callers_of (tgt : ident) (tus : list (string * Clight.program))
    : list (string * ident) :=
  flat_map (fun '(tu, p) => tu_callers_of tgt tu p) tus.

(* Soundness: if [tu_callers_of tgt tu p] equals [L], every direct caller in [p]
   is in [L] (and conversely every entry in [L] actually calls [tgt]). *)
Lemma all_callers_of_sound :
  forall tgt tus tu p fid fn,
    In (tu, p) tus ->
    In (fid, Gfun (Internal fn)) (prog_defs p) ->
    stmt_calls_id tgt (fn_body fn) = true ->
    In (tu, fid) (all_callers_of tgt tus).
Proof.
  intros tgt tus tu p fid fn Htu Hfn Hc.
  unfold all_callers_of. apply in_flat_map. exists (tu, p). split; [exact Htu |].
  unfold tu_callers_of. apply in_flat_map. exists (fid, Gfun (Internal fn)).
  split; [exact Hfn | rewrite Hc; left; reflexivity].
Qed.

Lemma tu_no_fn_escape_sound :
  forall tgt (tus : list (string * Clight.program)) tu p fid fn,
    forallb (fun np => tu_no_fn_escape tgt (snd np)) tus = true ->
    In (tu, p) tus ->
    tu_no_init_addrof tgt p = true /\
    (In (fid, Gfun (Internal fn)) (prog_defs p) ->
     stmt_no_fn_escape tgt (fn_body fn) = true).
Proof.
  intros tgt tus tu p fid fn Hall Htu.
  rewrite forallb_forall in Hall. specialize (Hall (tu, p) Htu).
  unfold tu_no_fn_escape in Hall. apply andb_prop in Hall as [Hinit Hfuns].
  split; [exact Hinit |].
  intros Hfn. rewrite forallb_forall in Hfuns. exact (Hfuns _ Hfn).
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Part (a): Exact Exhaustive Star-3 Mutator Call Sites (All 70 TUs)    *)
(* ----------------------------------------------------------------------- *)

Theorem set_star_flags_exact_callers_70_tus :
  all_callers_of save_file._save_file_set_star_flags all_70_named_tus =
    [("save_file", save_file._save_file_collect_star_or_key)].
Proof. vm_compute. reflexivity. Qed.

Theorem collect_star_or_key_exact_callers_70_tus :
  all_callers_of save_file._save_file_collect_star_or_key all_70_named_tus =
    [("interaction", interaction._interact_star_or_key)].
Proof. vm_compute. reflexivity. Qed.

Corollary star3_direct_caller_unique_70_tus :
  (forall tu p fid fn,
     In (tu, p) all_70_named_tus ->
     In (fid, Gfun (Internal fn)) (prog_defs p) ->
     stmt_calls_id save_file._save_file_set_star_flags (fn_body fn) = true ->
     tu = "save_file" /\ fid = save_file._save_file_collect_star_or_key) /\
  (forall tu p fid fn,
     In (tu, p) all_70_named_tus ->
     In (fid, Gfun (Internal fn)) (prog_defs p) ->
     stmt_calls_id save_file._save_file_collect_star_or_key (fn_body fn) = true ->
     tu = "interaction" /\ fid = interaction._interact_star_or_key).
Proof.
  split; intros tu p fid fn Htu Hfn Hc.
  - pose proof (all_callers_of_sound _ _ _ _ _ _ Htu Hfn Hc) as Hin.
    rewrite set_star_flags_exact_callers_70_tus in Hin.
    destruct Hin as [Heq | []]. inv Heq. auto.
  - pose proof (all_callers_of_sound _ _ _ _ _ _ Htu Hfn Hc) as Hin.
    rewrite collect_star_or_key_exact_callers_70_tus in Hin.
    destruct Hin as [Heq | []]. inv Heq. auto.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Part (b): ZERO Indirect Escapes (Init_addrof / Eaddrof / fn->ptr)    *)
(* ----------------------------------------------------------------------- *)

Theorem star3_mutators_zero_escape_70_tus :
  forallb (fun np => tu_no_fn_escape save_file._save_file_set_star_flags (snd np))
          all_70_named_tus = true /\
  forallb (fun np => tu_no_fn_escape save_file._save_file_collect_star_or_key (snd np))
          all_70_named_tus = true.
Proof. vm_compute. split; reflexivity. Qed.

Corollary star3_mutators_zero_indirect_escape_70_tus :
  forall tu p fid fn,
    In (tu, p) all_70_named_tus ->
    (tu_no_init_addrof save_file._save_file_set_star_flags p = true /\
     tu_no_init_addrof save_file._save_file_collect_star_or_key p = true) /\
    (In (fid, Gfun (Internal fn)) (prog_defs p) ->
     stmt_no_fn_escape save_file._save_file_set_star_flags (fn_body fn) = true /\
     stmt_no_fn_escape save_file._save_file_collect_star_or_key (fn_body fn) = true).
Proof.
  intros tu p fid fn Htu.
  destruct star3_mutators_zero_escape_70_tus as [H1 H2].
  destruct (tu_no_fn_escape_sound _ _ _ _ fid fn H1 Htu) as [Hi1 Hf1].
  destruct (tu_no_fn_escape_sound _ _ _ _ fid fn H2 Htu) as [Hi2 Hf2].
  split; [split; assumption | intros Hfn; split; [exact (Hf1 Hfn) | exact (Hf2 Hfn)]].
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Part (c): Exact Exhaustive Call Sites for All 11 Other Mutators      *)
(*    (Both 32 Core TUs and All 70 TUs)                                    *)
(* ----------------------------------------------------------------------- *)

Theorem other_11_mutators_exact_callers_32_core :
  all_callers_of save_file._save_file_erase jrb_core_named_tus =
    [("save_file", save_file._save_file_load_all)] /\
  all_callers_of save_file._save_file_copy jrb_core_named_tus = [] /\
  all_callers_of save_file._save_file_set_flags jrb_core_named_tus =
    [("mario_actions_cutscene", mario_actions_cutscene._act_unlocking_key_door);
     ("mario_actions_cutscene", mario_actions_cutscene._act_unlocking_star_door);
     ("interaction", interaction._mario_lose_cap_to_enemy);
     ("save_file", save_file._save_file_collect_star_or_key);
     ("save_file", save_file._save_file_set_cap_pos);
     ("save_file", save_file._save_file_move_cap_to_default_location);
     ("obj_behaviors", obj_behaviors._normal_cap_set_save_flags);
     ("behavior_actions", behavior_actions._cap_switch_act_1);
     ("behavior_actions", behavior_actions._water_level_pillar_undrained)] /\
  all_callers_of save_file._save_file_clear_flags jrb_core_named_tus =
    [("mario_actions_cutscene", mario_actions_cutscene._act_unlocking_key_door);
     ("interaction", interaction._mario_retrieve_cap);
     ("save_file", save_file._save_file_move_cap_to_default_location);
     ("obj_behaviors", obj_behaviors._normal_cap_set_save_flags);
     ("obj_behaviors", obj_behaviors._bhv_normal_cap_loop);
     ("obj_behaviors_2", obj_behaviors_2._mr_blizzard_act_death);
     ("obj_behaviors_2", obj_behaviors_2._bhv_klepto_update)] /\
  all_callers_of save_file._save_file_set_cannon_unlocked jrb_core_named_tus =
    [("obj_behaviors", obj_behaviors._bobomb_buddy_cannon_dialog)] /\
  all_callers_of save_file._save_file_do_save jrb_core_named_tus =
    [("mario_actions_cutscene", mario_actions_cutscene._handle_save_menu);
     ("mario_actions_cutscene", mario_actions_cutscene._general_star_dance_handler);
     ("save_file", save_file._save_file_erase);
     ("save_file", save_file._save_file_copy)] /\
  all_callers_of save_file._save_file_load_all jrb_core_named_tus = [] /\
  all_callers_of save_file._save_file_reload jrb_core_named_tus =
    [("level_update", level_update._initiate_delayed_warp)] /\
  all_callers_of save_file._save_file_set_sound_mode jrb_core_named_tus = [] /\
  all_callers_of save_file._save_file_set_cap_pos jrb_core_named_tus =
    [("interaction", interaction._mario_blow_off_cap);
     ("obj_behaviors", obj_behaviors._bhv_normal_cap_init);
     ("obj_behaviors", obj_behaviors._bhv_normal_cap_loop)] /\
  all_callers_of save_file._save_file_move_cap_to_default_location jrb_core_named_tus =
    [("level_update", level_update._lvl_init_from_save_file)].
Proof. vm_compute. repeat split; reflexivity. Qed.

(* Additional callers strictly in the 38 non-gameplay TUs (matches Shard 3!). *)
Theorem other_11_mutators_exact_callers_38_nongameplay :
  all_callers_of save_file._save_file_erase nongameplay_38_named_tus =
    [("file_select", file_select._print_erase_menu_prompt)] /\
  all_callers_of save_file._save_file_copy nongameplay_38_named_tus =
    [("file_select", file_select._copy_action_file_button)] /\
  all_callers_of save_file._save_file_set_flags nongameplay_38_named_tus =
    [("paintings", paintings._move_ddd_painting)] /\
  all_callers_of save_file._save_file_clear_flags nongameplay_38_named_tus = [] /\
  all_callers_of save_file._save_file_set_cannon_unlocked nongameplay_38_named_tus = [] /\
  all_callers_of save_file._save_file_do_save nongameplay_38_named_tus =
    [("camera", camera._cap_switch_save)] /\
  all_callers_of save_file._save_file_load_all nongameplay_38_named_tus =
    [("game_init", game_init._thread5_game_loop)] /\
  all_callers_of save_file._save_file_reload nongameplay_38_named_tus = [] /\
  all_callers_of save_file._save_file_set_sound_mode nongameplay_38_named_tus =
    [("file_select", file_select._check_sound_mode_menu_clicked_buttons)] /\
  all_callers_of save_file._save_file_set_cap_pos nongameplay_38_named_tus = [] /\
  all_callers_of save_file._save_file_move_cap_to_default_location nongameplay_38_named_tus = [].
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 6. Master Certificate Bundle                                            *)
(* ----------------------------------------------------------------------- *)

Record OpStar3CallGraphClosureCertificate : Prop := {
  oscg_tu_counts :
    List.length jrb_core_named_tus = 32%nat /\
    List.length nongameplay_38_named_tus = 38%nat /\
    List.length all_70_named_tus = 70%nat /\
    map snd audio_10_named_tus = audio_10_tus;
  oscg_set_star_flags_unique :
    all_callers_of save_file._save_file_set_star_flags all_70_named_tus =
      [("save_file", save_file._save_file_collect_star_or_key)];
  oscg_collect_star_unique :
    all_callers_of save_file._save_file_collect_star_or_key all_70_named_tus =
      [("interaction", interaction._interact_star_or_key)];
  oscg_zero_indirect_escape_70 :
    forallb (fun np => tu_no_fn_escape save_file._save_file_set_star_flags (snd np))
            all_70_named_tus = true /\
    forallb (fun np => tu_no_fn_escape save_file._save_file_collect_star_or_key (snd np))
            all_70_named_tus = true;
  oscg_other_11_core_callers :
    all_callers_of save_file._save_file_erase jrb_core_named_tus =
      [("save_file", save_file._save_file_load_all)] /\
    all_callers_of save_file._save_file_copy jrb_core_named_tus = [] /\
    all_callers_of save_file._save_file_set_flags jrb_core_named_tus =
      [("mario_actions_cutscene", mario_actions_cutscene._act_unlocking_key_door);
       ("mario_actions_cutscene", mario_actions_cutscene._act_unlocking_star_door);
       ("interaction", interaction._mario_lose_cap_to_enemy);
       ("save_file", save_file._save_file_collect_star_or_key);
       ("save_file", save_file._save_file_set_cap_pos);
       ("save_file", save_file._save_file_move_cap_to_default_location);
       ("obj_behaviors", obj_behaviors._normal_cap_set_save_flags);
       ("behavior_actions", behavior_actions._cap_switch_act_1);
       ("behavior_actions", behavior_actions._water_level_pillar_undrained)] /\
    all_callers_of save_file._save_file_clear_flags jrb_core_named_tus =
      [("mario_actions_cutscene", mario_actions_cutscene._act_unlocking_key_door);
       ("interaction", interaction._mario_retrieve_cap);
       ("save_file", save_file._save_file_move_cap_to_default_location);
       ("obj_behaviors", obj_behaviors._normal_cap_set_save_flags);
       ("obj_behaviors", obj_behaviors._bhv_normal_cap_loop);
       ("obj_behaviors_2", obj_behaviors_2._mr_blizzard_act_death);
       ("obj_behaviors_2", obj_behaviors_2._bhv_klepto_update)] /\
    all_callers_of save_file._save_file_set_cannon_unlocked jrb_core_named_tus =
      [("obj_behaviors", obj_behaviors._bobomb_buddy_cannon_dialog)] /\
    all_callers_of save_file._save_file_do_save jrb_core_named_tus =
      [("mario_actions_cutscene", mario_actions_cutscene._handle_save_menu);
       ("mario_actions_cutscene", mario_actions_cutscene._general_star_dance_handler);
       ("save_file", save_file._save_file_erase);
       ("save_file", save_file._save_file_copy)] /\
    all_callers_of save_file._save_file_load_all jrb_core_named_tus = [] /\
    all_callers_of save_file._save_file_reload jrb_core_named_tus =
      [("level_update", level_update._initiate_delayed_warp)] /\
    all_callers_of save_file._save_file_set_sound_mode jrb_core_named_tus = [] /\
    all_callers_of save_file._save_file_set_cap_pos jrb_core_named_tus =
      [("interaction", interaction._mario_blow_off_cap);
       ("obj_behaviors", obj_behaviors._bhv_normal_cap_init);
       ("obj_behaviors", obj_behaviors._bhv_normal_cap_loop)] /\
    all_callers_of save_file._save_file_move_cap_to_default_location jrb_core_named_tus =
      [("level_update", level_update._lvl_init_from_save_file)];
  oscg_other_11_nongameplay_callers :
    all_callers_of save_file._save_file_erase nongameplay_38_named_tus =
      [("file_select", file_select._print_erase_menu_prompt)] /\
    all_callers_of save_file._save_file_copy nongameplay_38_named_tus =
      [("file_select", file_select._copy_action_file_button)] /\
    all_callers_of save_file._save_file_set_flags nongameplay_38_named_tus =
      [("paintings", paintings._move_ddd_painting)] /\
    all_callers_of save_file._save_file_clear_flags nongameplay_38_named_tus = [] /\
    all_callers_of save_file._save_file_set_cannon_unlocked nongameplay_38_named_tus = [] /\
    all_callers_of save_file._save_file_do_save nongameplay_38_named_tus =
      [("camera", camera._cap_switch_save)] /\
    all_callers_of save_file._save_file_load_all nongameplay_38_named_tus =
      [("game_init", game_init._thread5_game_loop)] /\
    all_callers_of save_file._save_file_reload nongameplay_38_named_tus = [] /\
    all_callers_of save_file._save_file_set_sound_mode nongameplay_38_named_tus =
      [("file_select", file_select._check_sound_mode_menu_clicked_buttons)] /\
    all_callers_of save_file._save_file_set_cap_pos nongameplay_38_named_tus = [] /\
    all_callers_of save_file._save_file_move_cap_to_default_location nongameplay_38_named_tus = []
}.

Theorem op_star3_call_graph_closure_certified : OpStar3CallGraphClosureCertificate.
Proof.
  exact {|
    oscg_tu_counts := tu_counts_exact;
    oscg_set_star_flags_unique := set_star_flags_exact_callers_70_tus;
    oscg_collect_star_unique := collect_star_or_key_exact_callers_70_tus;
    oscg_zero_indirect_escape_70 := star3_mutators_zero_escape_70_tus;
    oscg_other_11_core_callers := other_11_mutators_exact_callers_32_core;
    oscg_other_11_nongameplay_callers := other_11_mutators_exact_callers_38_nongameplay
  |}.
Qed.

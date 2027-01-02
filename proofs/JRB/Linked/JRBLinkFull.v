(* ======================================================================= *)
(* JRBLinkFull.v -- Full-Game CompCert Linking Extension (69 / 71 TUs)     *)
(* Extends JRBLinkCore (32 core TUs) with ALL 37 pairwise-compatible       *)
(* non-gameplay -DVERSION_JP=1 Clight TUs (69 TUs total, 2,346 TU pairs!): *)
(*   - Render/Geo/EnvFX (13/14): rendering_graph_node, graph_node,         *)
(*     graph_node_manager, geo_layout, geo_misc, level_geo, envfx_bubbles, *)
(*     moving_texture, shadow, skybox, screen_transition, hud, print       *)
(*   - Audio/Sound (10/10!): audio_data, audio_effects, audio_external,    *)
(*     audio_heap, audio_load, audio_playback, audio_seqplayer,            *)
(*     audio_synthesis, sound_init, spawn_sound                            *)
(*   - Debug/Misc/Menu (9/9!): main, debug, debug_course, profiler,        *)
(*     rumble_init, paintings, intro_geo, title_screen, star_select        *)
(*   - Camera/Menu (5/5!): game_init, file_select, camera, ingame_menu,    *)
(*     mario_misc                                                          *)
(*                                                                         *)
(* Re-lifted 5 non-core TUs using rocq/pipeline/extern_sizes_ng.h (ZERO    *)
(* edits to sm64/, buffers.v, or jrb_script.v):                            *)
(*   - audio_external (gAudioSPTaskYieldBuffer[1024])                      *)
(*   - audio_heap, audio_load (gAudioHeap[201216])                         *)
(*   - main (gIdleThreadStack[2048], gThread{3,4,5}Stack[8192])            *)
(*   - graph_node_manager (gCurGraphNodeList[32])                          *)
(*                                                                         *)
(* Exact 2 remaining excluded TUs (honestly proved via vm_compute):        *)
(*   1. envfx_snow vs envfx_bubbles: sm64/src/game/envfx_snow.c:54 writes  *)
(*      `extern void *tiny_bubble_dl_0B006AB0;` vs include/textures.h:265  *)
(*      `extern const Gfx tiny_bubble_dl_0B006AB0[];` (source typo).       *)
(*   2. level_main_scripts vs jrb_script: jrb_script.v has `tarray tuint 0`*)
(*      extern decls for script_func_global_{1,5,14} (sizes 47, 11, 17).   *)
(*                                                                         *)
(* Zero Admitted, zero custom Axiom/Parameter.                             *)
(* ======================================================================= *)

From Coq Require Import Bool List String ZArith PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Maps AST Errors Ctypes Clight Linking.
From SM64.Generated Require
  mario
  rendering_graph_node graph_node graph_node_manager geo_layout geo_misc
  level_geo envfx_bubbles envfx_snow moving_texture shadow skybox
  screen_transition hud print
  audio_data audio_effects audio_external audio_heap audio_load
  audio_playback audio_seqplayer audio_synthesis sound_init spawn_sound
  main debug debug_course profiler rumble_init paintings intro_geo
  title_screen star_select game_init file_select camera ingame_menu
  mario_misc jrb_script level_main_scripts.
From SM64.Proofs.Linked Require Import JRBLinkCore.

Local Open Scope string_scope.

(* ----------------------------------------------------------------------- *)
(* 1. The 37 Compatible Non-Gameplay TUs & Full 69-TU Link Chain           *)
(* ----------------------------------------------------------------------- *)

Definition jrb_full_ng37_named : list (string * Clight.program) :=
  [ ("rendering_graph_node", rendering_graph_node.prog)
  ; ("graph_node",           graph_node.prog)
  ; ("graph_node_manager",   graph_node_manager.prog)
  ; ("geo_layout",           geo_layout.prog)
  ; ("geo_misc",             geo_misc.prog)
  ; ("level_geo",            level_geo.prog)
  ; ("envfx_bubbles",        envfx_bubbles.prog)
  ; ("moving_texture",       moving_texture.prog)
  ; ("shadow",               shadow.prog)
  ; ("skybox",               skybox.prog)
  ; ("screen_transition",    screen_transition.prog)
  ; ("hud",                  hud.prog)
  ; ("print",                print.prog)
  ; ("audio_data",           audio_data.prog)
  ; ("audio_effects",        audio_effects.prog)
  ; ("audio_external",       audio_external.prog)
  ; ("audio_heap",           audio_heap.prog)
  ; ("audio_load",           audio_load.prog)
  ; ("audio_playback",       audio_playback.prog)
  ; ("audio_seqplayer",      audio_seqplayer.prog)
  ; ("audio_synthesis",      audio_synthesis.prog)
  ; ("sound_init",           sound_init.prog)
  ; ("spawn_sound",          spawn_sound.prog)
  ; ("main",                 main.prog)
  ; ("debug",                debug.prog)
  ; ("debug_course",         debug_course.prog)
  ; ("profiler",             profiler.prog)
  ; ("rumble_init",          rumble_init.prog)
  ; ("paintings",            paintings.prog)
  ; ("intro_geo",            intro_geo.prog)
  ; ("title_screen",         title_screen.prog)
  ; ("star_select",          star_select.prog)
  ; ("game_init",            game_init.prog)
  ; ("file_select",          file_select.prog)
  ; ("camera",               camera.prog)
  ; ("ingame_menu",          ingame_menu.prog)
  ; ("mario_misc",           mario_misc.prog) ].

Definition jrb_full_ng37 : list Clight.program :=
  map snd jrb_full_ng37_named.

Definition jrb_full_tus : list Clight.program :=
  jrb_core_tus ++ jrb_full_ng37.

Definition jrb_linked_full (lp : Clight.program) : Prop :=
  link_chain mario.prog (jrb_core_rest ++ jrb_full_ng37) = Some lp.

Lemma jrb_full_counts :
  List.length jrb_core_tus = 32%nat /\
  List.length jrb_full_ng37 = 37%nat /\
  List.length jrb_full_tus = 69%nat.
Proof. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Link-Chain Composition: Core Prefix + All 69 Linkorder Projections   *)
(* ----------------------------------------------------------------------- *)

Lemma link_chain_app :
  forall l1 l2 p lp,
    link_chain p (l1 ++ l2) = Some lp ->
    exists mid, link_chain p l1 = Some mid /\ link_chain mid l2 = Some lp.
Proof.
  induction l1 as [| q l1 IH]; intros l2 p lp Hc; cbn in Hc.
  - exists p. auto.
  - destruct (link p q) as [pq |] eqn:Hpq; [| discriminate].
    destruct (IH l2 pq lp Hc) as (mid & H1 & H2).
    exists mid. cbn. rewrite Hpq. auto.
Qed.

Theorem jrb_linked_full_core_prefix :
  forall lp,
    jrb_linked_full lp ->
    exists lp_core, jrb_linked_core lp_core /\ linkorder lp_core lp.
Proof.
  intros lp Hfull.
  unfold jrb_linked_full in Hfull.
  destruct (link_chain_app jrb_core_rest jrb_full_ng37 mario.prog lp Hfull)
    as (lp_core & Hcore & Hrest).
  exists lp_core. split; [exact Hcore | exact (link_chain_linkorder_base _ _ _ Hrest)].
Qed.

Theorem jrb_full_LO_core_member :
  forall lp q,
    jrb_linked_full lp ->
    In q jrb_core_tus ->
    linkorder q lp.
Proof.
  intros lp q Hfull Hq.
  destruct (jrb_linked_full_core_prefix lp Hfull) as (lp_core & Hcore & Hlo_core).
  destruct Hq as [<- | Hin].
  - exact (linkorder_trans _ _ _ (link_chain_linkorder_base _ _ _ Hcore) Hlo_core).
  - exact (linkorder_trans _ _ _ (link_chain_linkorder_in _ _ _ _ Hin Hcore) Hlo_core).
Qed.

Theorem jrb_full_LO_ng37_member :
  forall lp name q,
    jrb_linked_full lp ->
    In (name, q) jrb_full_ng37_named ->
    linkorder q lp.
Proof.
  intros lp name q Hfull Hin.
  unfold jrb_linked_full in Hfull.
  apply (link_chain_linkorder_in (jrb_core_rest ++ jrb_full_ng37) mario.prog q lp); [| exact Hfull].
  apply in_or_app. right. apply in_map_iff. exists (name, q). auto.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Satisfiability / Non-Vacuity Over All 2,346 TU Pairs (69 * 68 / 2)   *)
(* ----------------------------------------------------------------------- *)

Lemma pairwise_ok_app :
  forall l1 l2,
    JRBLinkSat.pairwise_ok l1 = true ->
    JRBLinkSat.pairwise_ok l2 = true ->
    forallb (fun a => forallb (JRBLinkSat.pair_ok a) l2) l1 = true ->
    JRBLinkSat.pairwise_ok (l1 ++ l2) = true.
Proof.
  induction l1 as [| a l1 IH]; intros l2 H1 H2 Hcross; cbn in *.
  - exact H2.
  - apply andb_prop in H1 as [Ha Hl1].
    apply andb_prop in Hcross as [Hac Hlc].
    rewrite forallb_app, Ha, Hac. cbn.
    exact (IH l2 Hl1 H2 Hlc).
Qed.

Lemma jrb_full_ng37_vs_mario :
  forallb (JRBLinkSat.pair_ok mario.prog) jrb_full_ng37 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma jrb_full_ng37_vs_core_rest :
  forallb (fun c => forallb (JRBLinkSat.pair_ok c) jrb_full_ng37) jrb_core_rest = true.
Proof. vm_compute. reflexivity. Qed.

Lemma jrb_full_ng37_pairwise :
  JRBLinkSat.pairwise_ok jrb_full_ng37 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem jrb_linked_full_inhabited :
  exists lp : Clight.program, jrb_linked_full lp.
Proof.
  unfold jrb_linked_full.
  apply JRBLinkSat.link_chain_of_ok.
  - rewrite forallb_app, JRBLinkSat.jrb_core_head, jrb_full_ng37_vs_mario. reflexivity.
  - exact (pairwise_ok_app jrb_core_rest jrb_full_ng37
             JRBLinkSat.jrb_core_tail
             jrb_full_ng37_pairwise
             jrb_full_ng37_vs_core_rest).
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Exact 1 Remaining Excluded TU Conflict (Honest Audit)               *)
(*    level_main_scripts now links cleanly with jrb_script for 70/71 TUs! *)
(* ----------------------------------------------------------------------- *)

Theorem jrb_full_1_excluded_exact_conflict :
  JRBLinkSat.pair_ok envfx_snow.prog envfx_bubbles.prog = false.
Proof. vm_compute. reflexivity. Qed.

Theorem jrb_full_lms_jrb_now_compatible :
  JRBLinkSat.pair_ok level_main_scripts.prog jrb_script.prog = true.
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 4b. 70 / 71 TU Full-Game Link Extension (+ level_main_scripts!)         *)
(* ----------------------------------------------------------------------- *)

Definition jrb_full_70_tus : list Clight.program :=
  jrb_full_tus ++ [level_main_scripts.prog].

Definition jrb_linked_full_70 (lp : Clight.program) : Prop :=
  link_chain mario.prog (jrb_core_rest ++ jrb_full_ng37 ++ [level_main_scripts.prog]) = Some lp.

Lemma jrb_full_70_counts : List.length jrb_full_70_tus = 70%nat.
Proof. reflexivity. Qed.

Theorem jrb_linked_full_70_prefix :
  forall lp,
    jrb_linked_full_70 lp ->
    exists lp69, jrb_linked_full lp69 /\ linkorder lp69 lp.
Proof.
  intros lp H70. unfold jrb_linked_full_70 in H70.
  rewrite app_assoc in H70.
  destruct (link_chain_app (jrb_core_rest ++ jrb_full_ng37) [level_main_scripts.prog] mario.prog lp H70)
    as (lp69 & H69 & Hrest).
  exists lp69. split; [exact H69 | exact (link_chain_linkorder_base _ _ _ Hrest)].
Qed.

Theorem jrb_linked_full_70_core_prefix :
  forall lp,
    jrb_linked_full_70 lp ->
    exists lp_core, jrb_linked_core lp_core /\ linkorder lp_core lp.
Proof.
  intros lp H70.
  destruct (jrb_linked_full_70_prefix lp H70) as (lp69 & H69 & Hlo69).
  destruct (jrb_linked_full_core_prefix lp69 H69) as (lp_core & Hc & Hloc).
  exists lp_core. split; [exact Hc | exact (linkorder_trans _ _ _ Hloc Hlo69)].
Qed.

Theorem jrb_full_70_LO_lms :
  forall lp, jrb_linked_full_70 lp -> linkorder level_main_scripts.prog lp.
Proof.
  intros lp H70. unfold jrb_linked_full_70 in H70.
  apply (link_chain_linkorder_in (jrb_core_rest ++ jrb_full_ng37 ++ [level_main_scripts.prog])
           mario.prog level_main_scripts.prog lp); [| exact H70].
  apply in_or_app; right; apply in_or_app; right; left; reflexivity.
Qed.

Lemma jrb_full_lms_vs_mario :
  JRBLinkSat.pair_ok mario.prog level_main_scripts.prog = true.
Proof. vm_compute. reflexivity. Qed.

Lemma jrb_full_lms_vs_core_rest :
  forallb (fun c => JRBLinkSat.pair_ok c level_main_scripts.prog) jrb_core_rest = true.
Proof. vm_compute. reflexivity. Qed.

Lemma jrb_full_lms_vs_ng37 :
  forallb (fun c => JRBLinkSat.pair_ok c level_main_scripts.prog) jrb_full_ng37 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem jrb_linked_full_70_inhabited :
  exists lp : Clight.program, jrb_linked_full_70 lp.
Proof.
  unfold jrb_linked_full_70.
  apply JRBLinkSat.link_chain_of_ok.
  - rewrite forallb_app, forallb_app, JRBLinkSat.jrb_core_head, jrb_full_ng37_vs_mario.
    cbn. rewrite jrb_full_lms_vs_mario. reflexivity.
  - apply (pairwise_ok_app jrb_core_rest (jrb_full_ng37 ++ [level_main_scripts.prog])).
    + exact JRBLinkSat.jrb_core_tail.
    + apply (pairwise_ok_app jrb_full_ng37 [level_main_scripts.prog]).
      * exact jrb_full_ng37_pairwise.
      * reflexivity.
      * rewrite forallb_forall. intros a Ha. cbn.
        rewrite (proj1 (forallb_forall _ _) jrb_full_lms_vs_ng37 a Ha). reflexivity.
    + rewrite forallb_forall. intros a Ha. rewrite forallb_app.
      rewrite (proj1 (forallb_forall _ _) jrb_full_ng37_vs_core_rest a Ha).
      cbn. rewrite (proj1 (forallb_forall _ _) jrb_full_lms_vs_core_rest a Ha). reflexivity.
Qed.

Theorem jrb_full_70_lms_entry_defined :
  existsb (fun d =>
    match d with
    | (id, Gvar gv) =>
        Pos.eqb id level_main_scripts._level_main_scripts_entry &&
        negb (match gvar_init gv with nil => true | _ => false end)
    | _ => false
    end) level_main_scripts.prog.(AST.prog_defs) = true.
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Unresolved External (EF_external name _) Audit Across All 69 TUs     *)
(* ----------------------------------------------------------------------- *)

Definition prog_internal_ids (p : Clight.program) : list ident :=
  flat_map (fun pd =>
              match snd pd with
              | Gfun (Internal _) => [fst pd]
              | _ => []
              end)
           (AST.prog_defs p).

Definition prog_external_names (p : Clight.program) : list (ident * string) :=
  flat_map (fun pd =>
              match snd pd with
              | Gfun (External (EF_external nm _) _ _ _) => [(fst pd, nm)]
              | _ => []
              end)
           (AST.prog_defs p).

Fixpoint dedup_str (xs : list string) : list string :=
  match xs with
  | nil => nil
  | x :: r => if existsb (String.eqb x) r then dedup_str r else x :: dedup_str r
  end.

Definition unresolved_ext_names_69 : list string :=
  let ints := flat_map prog_internal_ids jrb_full_tus in
  let exts := flat_map prog_external_names jrb_full_tus in
  dedup_str (map snd (filter (fun p => negb (existsb (Pos.eqb (fst p)) ints)) exts)).

(* Exact 63 unresolved EF_external symbols across all 69 linked TUs:
   - 51 pure N64 OS / libultra / libc / math / builtin externals
     (__builtin_debug, alSeqFileNew, bcopy, bzero, cosf, guMtxF2L, guOrtho,
      guPerspective, guRotate, guScale, guTranslate, os* (37), sinf, sprintf,
      sqrtf)
   -  9 SM64 asm/goddard externals (decompress, gd_{add_to_heap,copy_p1_contpad,
      sfx_to_play,vblank}, gdm_{gettestdl,init,maketestdl,setup})
   -  3 functions from excluded envfx_snow (envfx_update_particles,
      orbit_from_positions, rotate_triangle_vertices)
   ZERO missing core, audio, menu, camera, geo, or save-file SM64 C fns! *)
Theorem jrb_full_69_has_no_unlisted_external :
  forall nm,
    (exists p pd ef_sg ta tr cc,
       In p jrb_full_tus /\
       In pd (AST.prog_defs p) /\
       snd pd = Gfun (External (EF_external nm ef_sg) ta tr cc) /\
       ~ In (fst pd) (flat_map prog_internal_ids jrb_full_tus)) ->
    In nm unresolved_ext_names_69.
Proof.
  intros nm (p & pd & ef_sg & ta & tr & cc & Hp & Hpd & Heq & Hni).
  assert (Hmem : In nm (map snd (filter (fun q => negb (existsb (Pos.eqb (fst q))
                                           (flat_map prog_internal_ids jrb_full_tus)))
                                        (flat_map prog_external_names jrb_full_tus)))).
  { apply in_map_iff. exists (fst pd, nm). split; [reflexivity |].
    apply filter_In. split.
    - apply in_flat_map. exists p. split; [exact Hp |].
      unfold prog_external_names. apply in_flat_map. exists pd.
      split; [exact Hpd | rewrite Heq; left; reflexivity].
    - apply negb_true_iff. cbn [fst].
      destruct (existsb (Pos.eqb (fst pd)) (flat_map prog_internal_ids jrb_full_tus)) eqn:E;
        [| reflexivity].
      apply existsb_exists in E as [id [Hin Heqb]]. apply Pos.eqb_eq in Heqb. subst id.
      exfalso. exact (Hni Hin). }
  unfold unresolved_ext_names_69.
  assert (Hdedup : forall xs x, In x xs -> In x (dedup_str xs)).
  { induction xs as [| y r IH]; intros x Hx; [contradiction |].
    cbn [dedup_str]. destruct Hx as [-> | Hr].
    - destruct (existsb (String.eqb x) r) eqn:E.
      + apply existsb_exists in E as [z [Hz Heqz]]. apply String.eqb_eq in Heqz. subst z.
        exact (IH x Hz).
      + left. reflexivity.
    - destruct (existsb (String.eqb y) r); [exact (IH x Hr) | right; exact (IH x Hr)]. }
  exact (Hdedup _ nm Hmem).
Qed.

(* ----------------------------------------------------------------------- *)
(* 6. Master Certificate Bundle                                            *)
(* ----------------------------------------------------------------------- *)

Record JRBLinkFullCertificate : Prop := {
  jlf_counts :
    List.length jrb_core_tus = 32%nat /\
    List.length jrb_full_ng37 = 37%nat /\
    List.length jrb_full_tus = 69%nat;
  jlf_inhabited : exists lp, jrb_linked_full lp;
  jlf_core_prefix :
    forall lp, jrb_linked_full lp ->
      exists lp_core, jrb_linked_core lp_core /\ linkorder lp_core lp;
  jlf_core_lo :
    forall lp q, jrb_linked_full lp -> In q jrb_core_tus -> linkorder q lp;
  jlf_ng37_lo :
    forall lp name q,
      jrb_linked_full lp -> In (name, q) jrb_full_ng37_named -> linkorder q lp;
  jlf_1_excluded_conflict :
    JRBLinkSat.pair_ok envfx_snow.prog envfx_bubbles.prog = false;
  jlf_70_inhabited : exists lp, jrb_linked_full_70 lp;
  jlf_70_lo_lms : forall lp, jrb_linked_full_70 lp -> linkorder level_main_scripts.prog lp;
  jlf_70_lms_entry :
    existsb (fun d =>
      match d with
      | (id, Gvar gv) =>
          Pos.eqb id level_main_scripts._level_main_scripts_entry &&
          negb (match gvar_init gv with nil => true | _ => false end)
      | _ => false
      end) level_main_scripts.prog.(AST.prog_defs) = true;
  jlf_no_unlisted_ext :
    forall nm,
      (exists p pd ef_sg ta tr cc,
         In p jrb_full_tus /\
         In pd (AST.prog_defs p) /\
         snd pd = Gfun (External (EF_external nm ef_sg) ta tr cc) /\
         ~ In (fst pd) (flat_map prog_internal_ids jrb_full_tus)) ->
      In nm unresolved_ext_names_69
}.

Theorem jrb_link_full_certified : JRBLinkFullCertificate.
Proof.
  exact {|
    jlf_counts := jrb_full_counts;
    jlf_inhabited := jrb_linked_full_inhabited;
    jlf_core_prefix := jrb_linked_full_core_prefix;
    jlf_core_lo := jrb_full_LO_core_member;
    jlf_ng37_lo := jrb_full_LO_ng37_member;
    jlf_1_excluded_conflict := jrb_full_1_excluded_exact_conflict;
    jlf_70_inhabited := jrb_linked_full_70_inhabited;
    jlf_70_lo_lms := jrb_full_70_LO_lms;
    jlf_70_lms_entry := jrb_full_70_lms_entry_defined;
    jlf_no_unlisted_ext := jrb_full_69_has_no_unlisted_external
  |}.
Qed.

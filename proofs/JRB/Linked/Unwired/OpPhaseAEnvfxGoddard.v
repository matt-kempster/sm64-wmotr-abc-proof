(* ======================================================================= *)
(*  OpPhaseAEnvfxGoddard.v                                                 *)
(*                                                                         *)
(*  Phase A Prep — envfx_snow_wrap + 14/15 lifted sm64/src/goddard/*.c TUs *)
(*  (standalone <= 400L; zero edits to JRBTopSpec/JRBLinkFull/sm64).       *)
(*                                                                         *)
(*  NOTE (honest audit):                                                   *)
(*   - `envfx_snow_wrap.v` is lifted from `rocq/pipeline/tu/envfx_snow_wrap.c` *)
(*     fixing ONLY the `extern void *tiny_bubble_dl_0B006{AB0,A50,CD8};`    *)
(*     mismatch against `include/textures.h:264-266` (`const Gfx []`).     *)
(*     The existing `rocq/generated/envfx_snow.v` was NOT overwritten.     *)
(*   - 14/15 `sm64/src/goddard/*.c` TUs are lifted cleanly (using CompCert *)
(*     `stdarg.h` for `debug_utils.c` and `objects.c`).                    *)
(*   - `sm64/src/goddard/renderer.c` (15th file) is NOT lifted because it  *)
(*     `#include`s 25 missing ROM-extracted `textures/intro_raw/*.inc.c`   *)
(*     pixel arrays (not present in `sm64/`). All 8 `gd_*`/`gdm_*`         *)
(*     entrypoints in `JRBTopSpec.spec_n64_os_hw_extcalls` are defined in  *)
(*     `renderer.c`, so they honestly remain unresolved until those raw    *)
(*     textures are supplied or modeled separately.                        *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms.                                         *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.

From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Events Memory Globalenvs Linking.
From compcert.cfrontend Require Import Ctypes Clight ClightBigstep.

From SM64.Generated Require
  save_file object_list_processor mario math_util level_update
  interaction level_script
  envfx_snow_wrap envfx_bubbles
  gd_debug_utils gd_draw_objects gd_dynlist_proc gd_main gd_math gd_memory
  gd_joints gd_objects gd_old_menu gd_particles gd_sfx gd_shape_helper
  gd_skin gd_skin_movement.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec
  OpSaveChainAndFraming OpLevelScriptAndInitEval OpGSineTableReadOnly.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. TU Inventory & 11 Protected Identifiers                              *)
(* ----------------------------------------------------------------------- *)

Definition phaseA_gd_14_named : list (string * Clight.program) :=
  [ ("gd_debug_utils"%string,   gd_debug_utils.prog);
    ("gd_draw_objects"%string,  gd_draw_objects.prog);
    ("gd_dynlist_proc"%string,  gd_dynlist_proc.prog);
    ("gd_main"%string,          gd_main.prog);
    ("gd_math"%string,          gd_math.prog);
    ("gd_memory"%string,        gd_memory.prog);
    ("gd_joints"%string,        gd_joints.prog);
    ("gd_objects"%string,       gd_objects.prog);
    ("gd_old_menu"%string,      gd_old_menu.prog);
    ("gd_particles"%string,     gd_particles.prog);
    ("gd_sfx"%string,           gd_sfx.prog);
    ("gd_shape_helper"%string,  gd_shape_helper.prog);
    ("gd_skin"%string,          gd_skin.prog);
    ("gd_skin_movement"%string, gd_skin_movement.prog) ].

Definition phaseA_gd_14 : list Clight.program := map snd phaseA_gd_14_named.

Definition phaseA_envfx_gd_15_named : list (string * Clight.program) :=
  ("envfx_snow_wrap"%string, envfx_snow_wrap.prog) :: phaseA_gd_14_named.

Definition phaseA_envfx_gd_15 : list Clight.program :=
  map snd phaseA_envfx_gd_15_named.

Definition protected_11_ids : list ident :=
  [ save_file._gSaveBuffer;
    object_list_processor._gMarioStates;
    object_list_processor._gObjectPool;
    save_file._osEepromLongWrite;
    save_file._save_file_collect_star_or_key;
    save_file._save_file_set_star_flags;
    math_util._gSineTable;
    mario._gMarioState;
    save_file._gLevelToCourseNumTable;
    interaction._sInteractionHandlers;
    level_script._LevelScriptJumpTable ].

Definition protected_10_no_gsine_ids : list ident :=
  [ save_file._gSaveBuffer;
    object_list_processor._gMarioStates;
    object_list_processor._gObjectPool;
    save_file._osEepromLongWrite;
    save_file._save_file_collect_star_or_key;
    save_file._save_file_set_star_flags;
    mario._gMarioState;
    save_file._gLevelToCourseNumTable;
    interaction._sInteractionHandlers;
    level_script._LevelScriptJumpTable ].

Definition prog_internal_fns_pa (p : Clight.program) : list (ident * Clight.function) :=
  flat_map (fun '(id, gd) =>
    match gd with
    | Gfun (Internal f) => [(id, f)]
    | _ => []
    end) (prog_defs p).

Definition tu_no_var_pa (id0 : ident) (p : Clight.program) : bool :=
  forallb (fun nf => stmt_no_var id0 (fn_body (snd nf))) (prog_internal_fns_pa p).

Definition tu_no_gvar_pa (id0 : ident) (p : Clight.program) : bool :=
  forallb (fun '(id, gd) =>
    match gd with
    | Gvar _ => negb (Pos.eqb id id0)
    | _ => true
    end) (prog_defs p).

Definition tu_ro_gsine_pa (p : Clight.program) : bool :=
  forallb (fun nf => stmt_gsine_ro math_util._gSineTable (fn_body (snd nf)))
          (prog_internal_fns_pa p).

Lemma phaseA_envfx_gd_counts :
  List.length phaseA_gd_14 = 14%nat /\
  List.length phaseA_envfx_gd_15 = 15%nat /\
  List.length protected_11_ids = 11%nat.
Proof. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Exhaustive `vm_compute` Framing Audits                               *)
(* ----------------------------------------------------------------------- *)

(** Zero `Init_addrof` references to ALL 11 protected symbols across
    `envfx_snow_wrap` and all 14 lifted Goddard TUs. *)
Theorem phaseA_envfx_gd_15_no_init_addrof_all11 :
  forallb (fun np =>
    forallb (fun id0 => tu_no_init_addrof id0 (snd np)) protected_11_ids)
    phaseA_envfx_gd_15_named = true.
Proof. vm_compute; reflexivity. Qed.

(** None of the 15 TUs define a `Gvar` for any of the 11 protected symbols
    (for `gSineTable`, `envfx_snow_wrap` has only an `extern` decl: `gvar_init = nil`). *)
Theorem phaseA_envfx_gd_15_no_gvar_all10 :
  forallb (fun np =>
    forallb (fun id0 => tu_no_gvar_pa id0 (snd np)) protected_10_no_gsine_ids)
    phaseA_envfx_gd_15_named = true.
Proof. vm_compute; reflexivity. Qed.

Theorem phaseA_gd_14_no_gvar_all11 :
  forallb (fun np =>
    forallb (fun id0 => tu_no_gvar_pa id0 (snd np)) protected_11_ids)
    phaseA_gd_14_named = true.
Proof. vm_compute; reflexivity. Qed.

(** Zero `stmt_no_var` violations for ALL 11 protected symbols across all 14
    lifted Goddard TUs. *)
Theorem phaseA_gd_14_stmt_no_var_all11 :
  forallb (fun np =>
    forallb (fun id0 => tu_no_var_pa id0 (snd np)) protected_11_ids)
    phaseA_gd_14_named = true.
Proof. vm_compute; reflexivity. Qed.

(** Zero `stmt_no_var` violations for all 10 non-`gSineTable` protected
    symbols in `envfx_snow_wrap`. *)
Theorem phaseA_envfx_snow_wrap_stmt_no_var_all10 :
  forallb (fun id0 => tu_no_var_pa id0 envfx_snow_wrap.prog)
    protected_10_no_gsine_ids = true.
Proof. vm_compute; reflexivity. Qed.

(** Honest `gSineTable` audit on `envfx_snow_wrap`: it ONLY performs
    read-only `Tfloat F32` loads from `_gSineTable` (`stmt_gsine_ro`). *)
Theorem phaseA_envfx_snow_wrap_gsine_ro :
  tu_ro_gsine_pa envfx_snow_wrap.prog = true.
Proof. vm_compute; reflexivity. Qed.

Theorem phaseA_envfx_snow_wrap_gsine_extern_only :
  forallb (fun '(id, gd) =>
    if Pos.eqb id math_util._gSineTable then
      match gd with
      | Gvar gv => match gvar_init gv with nil => true | _ => false end
      | _ => false
      end
    else true) (prog_defs envfx_snow_wrap.prog) = true.
Proof. vm_compute; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 3. CompCert `Linking.link` Compatibility With `JRBLinkFull` (70 TUs)    *)
(* ----------------------------------------------------------------------- *)

(** Key win: `envfx_snow_wrap.prog` resolves the sole conflict between
    `envfx_snow.prog` and `envfx_bubbles.prog`! *)
Theorem envfx_snow_wrap_compat_envfx_bubbles :
  JRBLinkSat.pair_ok envfx_snow_wrap.prog envfx_bubbles.prog = true.
Proof. vm_compute; reflexivity. Qed.

(** `envfx_snow_wrap.prog` is pairwise compatible with ALL 70 TUs in
    `JRBLinkFull.jrb_full_70_tus`! (Checked in the exact order needed by
    `JRBLinkSat.link_chain_of_ok` so zero pairs are computed twice.) *)
Definition jrb_linked_full_71 (lp : Clight.program) : Prop :=
  link_chain mario.prog
    (jrb_core_rest ++ jrb_full_ng37 ++ [level_main_scripts.prog; envfx_snow_wrap.prog])
    = Some lp.

Lemma phaseA_envfx_wrap_vs_core_rest :
  forallb (fun c => JRBLinkSat.pair_ok c envfx_snow_wrap.prog) jrb_core_rest = true.
Proof. vm_compute; reflexivity. Qed.

Lemma phaseA_envfx_wrap_vs_ng37 :
  forallb (fun c => JRBLinkSat.pair_ok c envfx_snow_wrap.prog) jrb_full_ng37 = true.
Proof. vm_compute; reflexivity. Qed.

Lemma phaseA_envfx_wrap_vs_lms :
  JRBLinkSat.pair_ok level_main_scripts.prog envfx_snow_wrap.prog = true.
Proof. vm_compute; reflexivity. Qed.

Lemma phaseA_envfx_wrap_vs_mario :
  JRBLinkSat.pair_ok mario.prog envfx_snow_wrap.prog = true.
Proof. vm_compute; reflexivity. Qed.

Theorem jrb_linked_full_71_inhabited :
  exists lp : Clight.program, jrb_linked_full_71 lp.
Proof.
  unfold jrb_linked_full_71.
  apply JRBLinkSat.link_chain_of_ok.
  - rewrite forallb_app, forallb_app, JRBLinkSat.jrb_core_head, jrb_full_ng37_vs_mario.
    cbn. rewrite jrb_full_lms_vs_mario, phaseA_envfx_wrap_vs_mario. reflexivity.
  - apply (pairwise_ok_app jrb_core_rest
             (jrb_full_ng37 ++ [level_main_scripts.prog; envfx_snow_wrap.prog])).
    + exact JRBLinkSat.jrb_core_tail.
    + apply (pairwise_ok_app jrb_full_ng37 [level_main_scripts.prog; envfx_snow_wrap.prog]).
      * exact jrb_full_ng37_pairwise.
      * cbn. rewrite phaseA_envfx_wrap_vs_lms. reflexivity.
      * rewrite forallb_forall. intros a Ha. cbn.
        rewrite (proj1 (forallb_forall _ _) jrb_full_lms_vs_ng37 a Ha).
        rewrite (proj1 (forallb_forall _ _) phaseA_envfx_wrap_vs_ng37 a Ha).
        reflexivity.
    + rewrite forallb_forall. intros a Ha. rewrite forallb_app.
      rewrite (proj1 (forallb_forall _ _) jrb_full_ng37_vs_core_rest a Ha).
      cbn.
      rewrite (proj1 (forallb_forall _ _) jrb_full_lms_vs_core_rest a Ha).
      rewrite (proj1 (forallb_forall _ _) phaseA_envfx_wrap_vs_core_rest a Ha).
      reflexivity.
Qed.

(** Pairwise compatibility of the 14 lifted Goddard TUs with each other,
    with `envfx_snow_wrap`, and with all 70 TUs of `jrb_full_70_tus`
    (each pair checked ONCE, in exact `link_chain_of_ok` order). *)
Lemma phaseA_gd_14_vs_mario :
  forallb (JRBLinkSat.pair_ok mario.prog) phaseA_gd_14 = true.
Proof. vm_compute; reflexivity. Qed.

Lemma phaseA_gd_14_vs_core_rest :
  forallb (fun c => forallb (JRBLinkSat.pair_ok c) phaseA_gd_14) jrb_core_rest = true.
Proof. vm_compute; reflexivity. Qed.

Lemma phaseA_gd_14_vs_ng37 :
  forallb (fun c => forallb (JRBLinkSat.pair_ok c) phaseA_gd_14) jrb_full_ng37 = true.
Proof. vm_compute; reflexivity. Qed.

Lemma phaseA_gd_14_vs_lms :
  forallb (JRBLinkSat.pair_ok level_main_scripts.prog) phaseA_gd_14 = true.
Proof. vm_compute; reflexivity. Qed.

Theorem phaseA_gd_14_compat_pairwise_ok :
  JRBLinkSat.pairwise_ok phaseA_gd_14 = true.
Proof. vm_compute; reflexivity. Qed.

Theorem phaseA_gd_14_compat_envfx_wrap_ok :
  forallb (JRBLinkSat.pair_ok envfx_snow_wrap.prog) phaseA_gd_14 = true.
Proof. vm_compute; reflexivity. Qed.

Theorem phaseA_gd_14_compat_full_70_ok :
  forallb (fun c => forallb (JRBLinkSat.pair_ok c) phaseA_gd_14) jrb_full_70_tus = true.
Proof.
  apply forallb_forall. intros c Hc.
  unfold jrb_full_70_tus, jrb_full_tus, jrb_core_tus in Hc.
  apply in_app_or in Hc; destruct Hc as [Hc | [<- | []]].
  - apply in_app_or in Hc; destruct Hc as [[<- | Hc] | Hc].
    + exact phaseA_gd_14_vs_mario.
    + exact (proj1 (forallb_forall _ _) phaseA_gd_14_vs_core_rest c Hc).
    + exact (proj1 (forallb_forall _ _) phaseA_gd_14_vs_ng37 c Hc).
  - exact phaseA_gd_14_vs_lms.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Resolved Externals From `envfx_snow_wrap`                            *)
(* ----------------------------------------------------------------------- *)

Definition envfx_snow_wrap_resolved_3 : list (string * ident) :=
  [("envfx_update_particles"%string,   envfx_snow_wrap._envfx_update_particles);
   ("orbit_from_positions"%string,     envfx_snow_wrap._orbit_from_positions);
   ("rotate_triangle_vertices"%string, envfx_snow_wrap._rotate_triangle_vertices)].

Theorem envfx_snow_wrap_defines_all_3 :
  forallb (fun ni =>
    existsb (fun pd =>
      match snd pd with
      | Gfun (Internal _) => Pos.eqb (fst pd) (snd ni)
      | _ => false
      end) (prog_defs envfx_snow_wrap.prog))
    envfx_snow_wrap_resolved_3 = true.
Proof. vm_compute; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Block-Separation Operational Theorem (Reusing OpSaveChainAndFraming) *)
(* ----------------------------------------------------------------------- *)

Lemma phaseA_gd_14_fn_no_var :
  forall name p id f id0,
    In (name, p) phaseA_gd_14_named ->
    In (id, f) (prog_internal_fns_pa p) ->
    In id0 protected_11_ids ->
    stmt_no_var id0 (fn_body f) = true.
Proof.
  intros name p id f id0 Hin_tu Hin_f Hin_id.
  pose proof phaseA_gd_14_stmt_no_var_all11 as Hall.
  rewrite forallb_forall in Hall.
  specialize (Hall (name, p) Hin_tu); cbn [snd] in Hall.
  rewrite forallb_forall in Hall.
  specialize (Hall id0 Hin_id); unfold tu_no_var_pa in Hall.
  rewrite forallb_forall in Hall.
  exact (Hall (id, f) Hin_f).
Qed.

Theorem phaseA_envfx_gd_preserves_block :
  forall (ge : genv) (id0 : ident) (b0 : block) m fd vargs t m' vres,
    In id0 protected_10_no_gsine_ids ->
    Genv.find_symbol ge id0 = Some b0 ->
    (forall ef va m1 tr vr m2,
        Mem.valid_block m1 b0 -> mem_no_blk_ptr b0 m1 -> Forall (val_no_blk b0) va ->
        Mem.unchanged_on (fun b _ => b = b0) m m1 ->
        external_call ef ge va m1 tr vr m2 ->
        Mem.valid_block m2 b0 /\ mem_no_blk_ptr b0 m2 /\ val_no_blk b0 vr /\
        Mem.unchanged_on (fun b _ => b = b0) m m2) ->
    (forall fn va m1 tr vr m2,
        stmt_no_var id0 (fn_body fn) = false ->
        Mem.valid_block m1 b0 -> mem_no_blk_ptr b0 m1 -> Forall (val_no_blk b0) va ->
        Mem.unchanged_on (fun b _ => b = b0) m m1 ->
        eval_funcall function_entry2 ge m1 (Internal fn) va tr m2 vr ->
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
  intros ge id0 b0 m fd vargs t m' vres _ Hsym Hext Href Hvb Hm Hfa Hfc.
  eapply (clight_block_separation_funcall ge id0 b0
            (fun m1 => Mem.unchanged_on (fun b _ => b = b0) m m1)
            Hsym
            (fun m1 m2 H12 H01 => Mem.unchanged_on_trans _ _ _ _ H01 H12)
            Hext Href m fd vargs t m' vres Hfc Hvb Hm Hfa
            (Mem.unchanged_on_refl (fun b _ => b = b0) m)).
Qed.

Theorem phaseA_envfx_gd_closed_preserves_block :
  forall (ge : genv) (id0 : ident) (b0 : block) m fd vargs t m' vres,
    In id0 protected_10_no_gsine_ids ->
    Genv.find_symbol ge id0 = Some b0 ->
    (forall fn va m1 tr vr m2,
        eval_funcall function_entry2 ge m1 (Internal fn) va tr m2 vr ->
        exists name p id,
          In (name, p) phaseA_envfx_gd_15_named /\
          In (id, fn) (prog_internal_fns_pa p)) ->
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
  intros ge id0 b0 m fd vargs t m' vres Hin_id Hsym Hclosed Hext Hvb Hm Hfa Hfc.
  eapply phaseA_envfx_gd_preserves_block; try eassumption.
  intros fn va m1 tr vr m2 Hfalse _ _ _ _ Hcall.
  destruct (Hclosed fn va m1 tr vr m2 Hcall) as (name & p & id & Hin_tu & Hin_f).
  simpl in Hin_tu.
  destruct Hin_tu as [Heq | Hin_gd].
  - inversion Heq; subst name p.
    pose proof phaseA_envfx_snow_wrap_stmt_no_var_all10 as Hsw.
    rewrite forallb_forall in Hsw.
    specialize (Hsw id0 Hin_id); unfold tu_no_var_pa in Hsw.
    rewrite forallb_forall in Hsw.
    specialize (Hsw (id, fn) Hin_f); change (stmt_no_var id0 (fn_body fn) = true) in Hsw.
    congruence.
  - assert (Hin11 : In id0 protected_11_ids).
    { unfold protected_10_no_gsine_ids in Hin_id; unfold protected_11_ids.
      cbn [In] in Hin_id |- *.
      decompose [or] Hin_id; subst; auto 15. }
    pose proof (phaseA_gd_14_fn_no_var name p id fn id0 Hin_gd Hin_f Hin11) as Hnv.
    congruence.
Qed.

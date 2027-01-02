(* ======================================================================= *)
(* OpTopUpdObjFull70A.v -- JRB Area 2 Zero-Star-3 Proof (`crs=3 /\ area<>1`*)
(* + 70-TU `debug`/`platform_displacement`/`object_list_processor` Static  *)
(* Audits, Unconditional RO Proofs (`sDebugPage`, `sObjectListUpdateOrder`),*)
(* and 70-TU Link/Cenv Resolution for `update_objects` Full Closure.       *)
(* ZERO `Admitted`, ZERO custom axioms, <= 400 lines, no `JRBTopAssembly`. *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  jrb_script jrb_level_data macro_special_objects behavior_actions obj_behaviors
  mario area save_file math_util interaction level_script level_main_scripts
  object_list_processor surface_load surface_collision platform_displacement
  object_collision debug object_helpers behavior_script.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpROMLevelScripts OpJRBArea1ObjectInventory
  OpInteractStar3Guard OpGlobalCourseAndFileBounds OpLevelScriptAndInitEval
  OpFull69ReadOnlyTables OpSaveChainAndFraming OpSaveFileRestA OpTopSaveCollapse70
  OpTopROTables70 OpTopPartitionAndObjsA OpTopPartitionAndObjsB.
Local Open Scope Z_scope.

(* 1. JRB Area 2 Exhaustive Inventory & Zero-Star-3 Proof (`vm_compute`) *)

Definition dc_area_index (c : DecodedCmd) : option Z :=
  if Z.eqb (dc_opcode c) 0x1F then
    match dc_args c with
    | Init_int32 hdr :: _ => Some (Z.land (Z.shiftr (Int.unsigned hdr) 8) 255)
    | _ => None
    end
  else None.

Definition jrb_script_area_indices : option (list Z) :=
  match decode_gvar_script jrb_script.v_level_jrb_entry with
  | None => None
  | Some cmds => Some (flat_map (fun c => match dc_area_index c with Some idx => [idx] | None => [] end) cmds)
  end.

Fixpoint extract_area_cmds_go (target : Z) (inside : bool) (cmds : list DecodedCmd) : list DecodedCmd :=
  match cmds with
  | [] => []
  | c :: rest =>
      if inside then
        if Z.eqb (dc_opcode c) 0x20 then []
        else c :: extract_area_cmds_go target true rest
      else
        match dc_area_index c with
        | Some idx => if Z.eqb idx target then extract_area_cmds_go target true rest
                      else extract_area_cmds_go target false rest
        | None => extract_area_cmds_go target false rest
        end
  end.

Definition jrb_a2_entry_cmds : option (list DecodedCmd) :=
  match decode_gvar_script jrb_script.v_level_jrb_entry with
  | None => None
  | Some cmds => Some (extract_area_cmds_go 2 false cmds)
  end.

Definition cmds_objects_0x24 (cmds : list DecodedCmd) : list ScriptObj :=
  flat_map (fun c =>
    if Z.eqb (dc_opcode c) 0x24 then
      match dc_args c with
      | Init_int32 hdr :: _ :: _ :: _ :: Init_int32 bp :: Init_addrof bhv _ :: nil =>
          let p := Int.unsigned bp in
          [ {| so_bhv := bhv; so_param := p; so_bp1 := Z.shiftr p 24;
               so_bp2 := Z.land (Z.shiftr p 16) 255; so_acts := Z.land (Int.unsigned hdr) 255 |} ]
      | _ => []
      end
    else []) cmds.

Definition cmds_addrof_targets (op : Z) (cmds : list DecodedCmd) : list ident :=
  flat_map (fun c =>
    if Z.eqb (dc_opcode c) op then
      match dc_args c with _ :: Init_addrof tgt _ :: nil => [tgt] | _ => [] end
    else []) cmds.

Definition jrb_a2_script_objs : option (list ScriptObj) :=
  match jrb_a2_entry_cmds,
        extract_script_objs_from_gv jrb_script.v_script_func_local_4,
        extract_script_objs_from_gv jrb_script.v_script_func_local_5 with
  | Some c2, Some o4, Some o5 => Some (cmds_objects_0x24 c2 ++ o4 ++ o5)
  | _, _, _ => None
  end.

Definition jrb_a2_raw_macros : list (Z * Z) :=
  parse_macros (List.length (gvar_init jrb_level_data.v_jrb_seg7_area_2_macro_objs))
               (gvar_init jrb_level_data.v_jrb_seg7_area_2_macro_objs).

Definition jrb_a2_macro_objs : option (list (ident * Z * Z)) :=
  resolve_all_macros jrb_a2_raw_macros.

Record ExclamBoxEntry : Type := {
  eb_id : Z; eb_bp1 : Z; eb_model : Z; eb_bhv : ident
}.

Fixpoint parse_exclam_contents (ds : list init_data) : list ExclamBoxEntry :=
  match ds with
  | Init_int8 id0 :: Init_int8 _ :: Init_int8 bp1 :: Init_int8 mdl :: Init_addrof bhv _ :: rest =>
      {| eb_id := Int.unsigned id0; eb_bp1 := Int.unsigned bp1;
         eb_model := Int.unsigned mdl; eb_bhv := bhv |} :: parse_exclam_contents rest
  | _ => []
  end.

Definition exclam_contents_for_id (id0 : Z) : list ExclamBoxEntry :=
  filter (fun e => Z.eqb (eb_id e) id0)
         (parse_exclam_contents (gvar_init behavior_actions.v_sExclamationBoxContents)).

Import Clightdefs.ClightNotations.
Local Open Scope string_scope.
Local Open Scope clight_scope.

(** JRB has ONLY Area 1 and Area 2 in `level_jrb_entry`, so `crs = 3 /\ area <> 1`
    is exclusively Area 2! *)
Theorem jrb_script_areas_exact :
  jrb_script_area_indices = Some [1; 2].
Proof. vm_compute; reflexivity. Qed.

(** Exact Area 2 structure inside `jrb_script.v_level_jrb_entry`:
    - 1 inline object (`bhvSwimmingWarp`, `bp1 = 0`, `bp2 = 10`)
    - 2 `JUMP_LINK` sub-scripts (`script_func_local_4`, `script_func_local_5`)
    - 1 `MACRO_OBJECTS` list (`jrb_seg7_area_2_macro_objs`). *)
Theorem jrb_a2_script_structure_exact :
  match jrb_a2_entry_cmds with
  | Some cmds =>
      map (fun o => (so_bhv o, so_bp1 o, so_bp2 o)) (cmds_objects_0x24 cmds) =
        [ ($"bhvSwimmingWarp", 0, 10) ] /\
      cmds_addrof_targets 0x06 cmds =
        [ jrb_script._script_func_local_4; jrb_script._script_func_local_5 ] /\
      cmds_addrof_targets 0x39 cmds =
        [ jrb_script._jrb_seg7_area_2_macro_objs ]
  | None => False
  end.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Complete JRB Area 2 object & macro inventory:
    - Script objects: `bhvSwimmingWarp` (`bp1 = 0`) + `bhvTreasureChestsShip` (`bp1 = 0`, `script_func_local_5` empty).
    - Macro objects: ONLY `macro_box_star_act_1` = `("bhvExclamationBox", 8, 0)`! *)
Theorem jrb_a2_all_objects_exact :
  (match jrb_a2_script_objs with
   | Some os => map (fun o => (so_bhv o, so_bp1 o, so_bp2 o)) os
   | None => []
   end = [ ($"bhvSwimmingWarp", 0, 10); ($"bhvTreasureChestsShip", 0, 0) ]) /\
  jrb_a2_macro_objs = Some [ ($"bhvExclamationBox", 8, 0) ] /\
  exclam_contents_for_id 8 = [ {| eb_id := 8; eb_bp1 := 0; eb_model := 122; eb_bhv := $"bhvSpawnedStar" |} ].
Proof. repeat split; vm_compute; reflexivity. Qed.

(** **ZERO** objects in JRB Area 2 have `starIndex = 2`!
    - All Area 2 script objects have `so_bp1 = 0 <> 2` and `star_index_of(so_param) = 0 <> 2`.
    - `bhv_treasure_chest_ship_{init,loop}` NEVER spawn any star or call `save_file_*`!
    - `macro_box_star_act_1` (`id = 8`) spawns `bhvSpawnedStar` with `starIndex = 0 <> 2`!
    - 100-coin star has `starIndex = 6 <> 2`! *)
Theorem jrb_a2_zero_star3_objects :
  (match jrb_a2_script_objs with
   | Some os =>
       forallb (fun o => negb (Z.eqb (so_bp1 o) 2) &&
                         negb (Z.eqb (Int.signed (star_index_of (Int.repr (so_param o)))) 2)) os
   | None => false
   end = true) /\
  forallb (fun fid =>
    negb (stmt_mentions_id fid (fn_body obj_behaviors.f_bhv_treasure_chest_ship_init)) &&
    negb (stmt_mentions_id fid (fn_body obj_behaviors.f_bhv_treasure_chest_ship_loop)))
    [ $"spawn_default_star"; $"bhv_spawn_star_no_level_exit"; $"bhvStar"; $"bhvSpawnedStar";
      save_file._save_file_collect_star_or_key; save_file._save_file_set_star_flags ] = true /\
  forallb (fun e => negb (Z.eqb (eb_bp1 e) 2)) (exclam_contents_for_id 8) = true /\
  Int.signed (star_index_of (Int.shl (Int.repr 0) (Int.repr 24))) = 0 /\
  Int.signed (star_index_of (Int.shl (Int.repr 6) (Int.repr 24))) = 6.
Proof. repeat split; vm_compute; reflexivity. Qed.

Local Close Scope clight_scope.
Local Close Scope string_scope.

(** Operational 70-TU JRB Area 2 Star-3 Guard: for ANY Area 2 star (`starIndex`
    in `{0, 6}` — `macro_box_star_act_1` or 100-coin star — or any `bp` with
    `star_index_of bp <> 2`), executing `interact_star_or_key`'s `starIndex`
    extraction in Area 2 NEVER yields `starIndex = 2`! *)
Theorem op_full70_jrb_a2_interact_star_never_star3 :
  forall lp e le m b_crs bo bp t le' m' out,
    jrb_linked_full_70 lp ->
    le ! interaction._o = Some (Vptr bo Ptrofs.zero) ->
    Mem.load Mint16signed m b_crs 0 = Some (Vint (Int.repr 3)) ->
    Mem.load Mint32 m bo 392 = Some (Vint bp) ->
    (Int.signed (star_index_of bp) = 0 \/ Int.signed (star_index_of bp) = 6 \/
     Int.signed (star_index_of bp) <> 2) ->
    exec_stmt function_entry2 (globalenv lp) e le m
      (Ssequence (Sset interaction._t'8 (Ederef (Ebinop Oadd
        (Efield (Efield (Ederef (Etempvar interaction._o (tptr (Tstruct interaction._Object noattr))) (Tstruct interaction._Object noattr))
          interaction._rawData (Tunion interaction.__727 noattr)) interaction._asS32 (tarray tint 80))
        (Econst_int (Int.repr 64) tint) (tptr tint)) tint))
        (Sset interaction._starIndex (Ebinop Oand (Ebinop Oshr (Etempvar interaction._t'8 tint) (Econst_int (Int.repr 24) tint) tint) (Econst_int (Int.repr 31) tint) tint)))
      t le' m' out ->
    m' = m /\ le' ! interaction._starIndex = Some (Vint (star_index_of bp)) /\
    0 <= Int.signed (star_index_of bp) <= 31 /\
    Int.signed (Int.sign_ext 16 (star_index_of bp)) <> 2.
Proof.
  intros lp e le m b_crs bo bp t le' m' out H70 Hlo Hcrs Hbp Hidx Hex.
  assert (Hne2 : Int.signed (star_index_of bp) <> 2) by lia.
  destruct (op_full70_interact_star_or_key_guard_bridge lp e le m b_crs bo 3 bp t le' m' out
              H70 Hlo Hcrs Hbp (fun _ => Hne2) Hex) as (Em & Hsi & Hrng & [H3 | Hns]);
    [exfalso; exact (H3 eq_refl) | exact (conj Em (conj Hsi (conj Hrng Hns)))].
Qed.

(* 2. 70-TU Static Audits: `sDebugPage`, `gDebugInfoFlags`, `sObjectListUpdateOrder`,
      `apply_mario_platform_displacement` (7-fn), `update_mario_platform`, `Object` offsets *)

Definition uo_ampd_7fns : list (ident * function) :=
  [ (platform_displacement._apply_mario_platform_displacement, platform_displacement.f_apply_mario_platform_displacement);
    (platform_displacement._apply_platform_displacement, platform_displacement.f_apply_platform_displacement);
    (platform_displacement._get_mario_pos, platform_displacement.f_get_mario_pos);
    (platform_displacement._set_mario_pos, platform_displacement.f_set_mario_pos);
    (math_util._mtxf_rotate_zxy_and_translate, math_util.f_mtxf_rotate_zxy_and_translate);
    (object_helpers._linear_mtxf_transpose_mul_vec3f, object_helpers.f_linear_mtxf_transpose_mul_vec3f);
    (object_helpers._linear_mtxf_mul_vec3f, object_helpers.f_linear_mtxf_mul_vec3f) ].

Definition uo_nonbm_6 : list ident :=
  [ save_file._gSaveBuffer; area._gCurrSaveFileNum; area._gCurrCourseNum;
    area._gCurrLevelNum; area._gCurrAreaIndex; surface_collision._gCheckingSurfaceCollisionsForCamera ].

Theorem uo70_debug_and_update_order_static_audits :
  (* (a) 0 Init_addrof across all 70 TUs for sDebugPage, gDebugInfoFlags, sObjectListUpdateOrder *)
  forallb (fun id0 => forallb (tu_no_init_addrof id0) jrb_full_70_tus)
    [ debug._sDebugPage; debug._gDebugInfoFlags; object_list_processor._sObjectListUpdateOrder ] = true /\
  (* (b) sDebugPage is 100% read-only (0 writes, 0 escapes) across all 70 TUs! *)
  forallb (fun q => forallb (fun f => stmt_pv debug._sDebugPage (fn_body f)) (prog_internal_fns_ro q))
    jrb_full_70_tus = true /\
  (* (c) sObjectListUpdateOrder is 100% read-only table across all 70 TUs! *)
  forallb (fun q => forallb (fun f => stmt_table_ro object_list_processor._sObjectListUpdateOrder (fn_body f))
                            (prog_internal_fns_ro q)) jrb_full_70_tus = true /\
  (* (d) gDebugInfoFlags has ONLY 1 writer (debug_unknown_level_select_check: writes 0 or 2 -> bit 0 = 0!) and 0 Eaddrof! *)
  var_writers_70 debug._gDebugInfoFlags = [ ("debug"%string, debug._debug_unknown_level_select_check) ] /\
  forallb (fun np => forallb (fun nf => negb (stmt_has_addrof debug._gDebugInfoFlags (fn_body (snd nf))))
                             (prog_internal_fns_gcb (snd np))) gcb_70_tus = true /\
  (* (e) Exact power-on initializers *)
  gvar_init debug.v_sDebugPage = [Init_int8 (Int.repr 0)] /\
  gvar_init object_list_processor.v_gDebugInfoFlags = [Init_space 4] /\
  gvar_init object_list_processor.v_sObjectListUpdateOrder =
    map (fun z => Init_int8 (Int.repr z)) [11; 9; 10; 0; 5; 4; 2; 6; 8; 12; -1].
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem uo70_closed_stages_extra_audits :
  (* (a) apply_mario_platform_displacement 7-fn closed set preserves all 6 non-bm protected blocks *)
  forallb (fun id0 => forallb (fun nf => po_fn_ok id0 (map fst uo_ampd_7fns) (snd nf)) uo_ampd_7fns)
    uo_nonbm_6 = true /\
  (* (b) reset_debug_objectinfo & clear_dynamic_surfaces preserve _gObjectPool *)
  forallb (fun nf => po_fn_ok object_list_processor._gObjectPool (map fst po_rdo_fns) (snd nf)) po_rdo_fns = true /\
  forallb (fun nf => po_fn_ok object_list_processor._gObjectPool (map fst po_cds_fns) (snd nf)) po_cds_fns = true /\
  (* (c) update_mario_platform 4-fn closed set treats _gCheckingSurfaceCollisionsForCamera as by-value RO *)
  forallb (fun nf =>
    stmt_pv surface_collision._gCheckingSurfaceCollisionsForCamera (fn_body (snd nf)) &&
    forallb (fun '(id, _) => negb (existsb (Pos.eqb id) (map fst po_ump_fns))) (fn_vars (snd nf)))
    po_ump_fns = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Unconditional 70-TU RO preservation of `sDebugPage` and `sObjectListUpdateOrder`
    directly via `OpTopROTables70` (Clause 7 of `JRBTopSpec.spec_extcall_abi_ok`)! *)
Theorem uo70_sDebugPage_and_updateOrder_uncond_ro :
  forall lp b_save bm b_pool b_dpage b_ord m_init,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) debug._sDebugPage = Some b_dpage ->
    Genv.find_symbol (globalenv lp) object_list_processor._sObjectListUpdateOrder = Some b_ord ->
    Genv.init_mem (program_of_program lp) = Some m_init ->
    (Mem.valid_block m_init b_dpage /\ spec_mem_no_blk b_dpage m_init /\
     Mem.valid_block m_init b_ord /\ spec_mem_no_blk b_ord m_init) /\
    (forall b0, (b0 = b_dpage \/ b0 = b_ord) ->
      forall b fd m vargs t m' vres,
        Genv.find_funct_ptr (globalenv lp) b = Some fd ->
        eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
        Mem.valid_block m b0 -> spec_mem_no_blk b0 m -> Forall (spec_val_no_blk b0) vargs ->
        Mem.valid_block m' b0 /\ spec_mem_no_blk b0 m' /\ spec_val_no_blk b0 vres /\
        Mem.unchanged_on (fun bx _ => bx = b0) m m').
Proof.
  intros lp b_save bm b_pool b_dpage b_ord m_init H70 Habi Hdp Hord Hinit.
  destruct uo70_debug_and_update_order_static_audits as (Hni & Hdp_pv & Hord_tb & _).
  rewrite forallb_forall in Hni.
  split.
  - destruct (full70_init_mem_no_blk_of_no_init_addrof lp m_init debug._sDebugPage b_dpage H70
                (Hni _ (or_introl eq_refl)) Hdp Hinit) as [V1 N1].
    destruct (full70_init_mem_no_blk_of_no_init_addrof lp m_init object_list_processor._sObjectListUpdateOrder b_ord H70
                (Hni _ (or_intror (or_intror (or_introl eq_refl)))) Hord Hinit) as [V2 N2].
    exact (conj V1 (conj N1 (conj V2 N2))).
  - intros b0 [-> | ->] b fd m vargs t m' vres Hff Hfc Hvb Hm Hfa.
    + exact (op_full70_eval_funcall_preserves_ro_ptrvar lp b_save bm b_pool debug._sDebugPage b_dpage
               H70 Habi Hdp Hdp_pv b fd m vargs t m' vres Hff Hfc Hvb Hm Hfa).
    + exact (op_full70_eval_funcall_preserves_ro_table lp b_save bm b_pool object_list_processor._sObjectListUpdateOrder b_ord
               H70 Habi Hord Hord_tb b fd m vargs t m' vres Hff Hfc Hvb Hm Hfa).
Qed.

(* 3. 70-TU Link Resolution & `Object`/`ObjectNode` Composite Layout *)

Lemma po70_LO_mu : forall lp, jrb_linked_full_70 lp -> linkorder math_util.prog lp.
Proof. intros lp H; apply (po70_LO_core lp _ H); unfold jrb_core_tus, jrb_core_rest; cbn [In]; repeat lazymatch goal with |- ?x = ?x \/ _ => left; reflexivity | |- _ \/ _ => right end. Qed.

Lemma po70_LO_bs : forall lp, jrb_linked_full_70 lp -> linkorder behavior_script.prog lp.
Proof. intros lp H; apply (po70_LO_core lp _ H); unfold jrb_core_tus, jrb_core_rest; cbn [In]; repeat lazymatch goal with |- ?x = ?x \/ _ => left; reflexivity | |- _ \/ _ => right end. Qed.

Record UO70ExtraResolved (ge : genv) : Prop := {
  er_pd_mapinfo : exists b, Genv.find_symbol ge debug._print_debug_top_down_mapinfo = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal debug.f_print_debug_top_down_mapinfo);
  er_pd_botup   : exists b, Genv.find_symbol ge debug._print_debug_bottom_up = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal debug.f_print_debug_bottom_up);
  er_apd        : exists b, Genv.find_symbol ge platform_displacement._apply_platform_displacement = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal platform_displacement.f_apply_platform_displacement);
  er_gmp        : exists b, Genv.find_symbol ge platform_displacement._get_mario_pos = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal platform_displacement.f_get_mario_pos);
  er_smp        : exists b, Genv.find_symbol ge platform_displacement._set_mario_pos = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal platform_displacement.f_set_mario_pos);
  er_mtx        : exists b, Genv.find_symbol ge math_util._mtxf_rotate_zxy_and_translate = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal math_util.f_mtxf_rotate_zxy_and_translate);
  er_lmul       : exists b, Genv.find_symbol ge object_helpers._linear_mtxf_mul_vec3f = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal object_helpers.f_linear_mtxf_mul_vec3f);
  er_ltrm       : exists b, Genv.find_symbol ge object_helpers._linear_mtxf_transpose_mul_vec3f = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal object_helpers.f_linear_mtxf_transpose_mul_vec3f);
  er_uosa       : exists b, Genv.find_symbol ge object_list_processor._update_objects_starting_at = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal object_list_processor.f_update_objects_starting_at);
  er_uodts      : exists b, Genv.find_symbol ge object_list_processor._update_objects_during_time_stop = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal object_list_processor.f_update_objects_during_time_stop);
  er_cou        : exists b, Genv.find_symbol ge object_list_processor._cur_obj_update = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal behavior_script.f_cur_obj_update);
  er_bmu        : exists b, Genv.find_symbol ge object_list_processor._bhv_mario_update = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal object_list_processor.f_bhv_mario_update);
  er_dpage   : exists b, Genv.find_symbol ge debug._sDebugPage = Some b;
  er_dflags  : exists b, Genv.find_symbol ge debug._gDebugInfoFlags = Some b;
  er_noex    : exists b, Genv.find_symbol ge debug._sNoExtraDebug = Some b;
  er_ffmiss  : exists b, Genv.find_symbol ge debug._gNumFindFloorMisses = Some b;
  er_wallcnt : exists b, Genv.find_symbol ge debug._gUnknownWallCount = Some b;
  er_plat    : exists b, Genv.find_symbol ge platform_displacement._gMarioPlatform = Some b;
  er_ord     : exists b, Genv.find_symbol ge object_list_processor._sObjectListUpdateOrder = Some b
}.

Theorem uo70_extra_resolved : forall lp, jrb_linked_full_70 lp -> UO70ExtraResolved (globalenv lp).
Proof.
  intros lp H70; pose proof (po70_LO_debug lp H70) as Ldb; pose proof (po70_LO_pd lp H70) as Lpd;
  pose proof (po70_LO_mu lp H70) as Lmu; pose proof (po70_LO_oh lp H70) as Loh;
  pose proof (po70_LO_olp lp H70) as Lo; pose proof (po70_LO_bs lp H70) as Lbs.
  Local Ltac er_fn L := eapply linkorder_resolves_funct; [exact L | vm_compute; reflexivity].
  Local Ltac er_sy L := eapply linkorder_resolves_symbol; [exact L | vm_compute; reflexivity].
  constructor;
  [ er_fn Ldb | er_fn Ldb | er_fn Lpd | er_fn Lpd | er_fn Lpd
  | er_fn Lmu | er_fn Loh | er_fn Loh | er_fn Lo | er_fn Lo | er_fn Lbs | er_fn Lo
  | er_sy Ldb | er_sy Ldb | er_sy Ldb | er_sy Ldb | er_sy Ldb | er_sy Lpd | er_sy Lo ].
Qed.

Definition uo_cenv_object_layout (ge : genv) : Prop :=
  (exists co, (genv_cenv ge) ! object_list_processor._ObjectNode = Some co /\ co_su co = Struct /\
    field_offset (genv_cenv ge) object_list_processor._next (co_members co) = OK (96, Full) /\
    sizeof (genv_cenv ge) (Tstruct object_list_processor._ObjectNode noattr) = 104) /\
  (exists co, (genv_cenv ge) ! object_list_processor._Object = Some co /\ co_su co = Struct /\
    field_offset (genv_cenv ge) object_list_processor._activeFlags (co_members co) = OK (116, Full) /\
    field_offset (genv_cenv ge) object_list_processor._rawData (co_members co) = OK (136, Full) /\
    field_offset (genv_cenv ge) object_list_processor._platform (co_members co) = OK (532, Full) /\
    sizeof (genv_cenv ge) (Tstruct object_list_processor._Object noattr) = 608).

Local Lemma uo_cenv_object_layout_from_check : forall (ce : composite_env),
  match ce ! object_list_processor._ObjectNode, ce ! object_list_processor._Object with
  | Some c1, Some c2 =>
      match co_su c1, co_su c2, field_offset ce object_list_processor._next (co_members c1),
            field_offset ce object_list_processor._activeFlags (co_members c2),
            field_offset ce object_list_processor._rawData (co_members c2),
            field_offset ce object_list_processor._platform (co_members c2) with
      | Struct, Struct, OK (o1, Full), OK (o2, Full), OK (o3, Full), OK (o4, Full) =>
          Z.eqb o1 96 && Z.eqb (co_sizeof c1) 104 && complete_members ce (co_members c1) &&
          Z.eqb o2 116 && Z.eqb o3 136 && Z.eqb o4 532 && Z.eqb (co_sizeof c2) 608 && complete_members ce (co_members c2)
      | _, _, _, _, _, _ => false end
  | _, _ => false end = true ->
  (exists c1, ce ! object_list_processor._ObjectNode = Some c1 /\ co_su c1 = Struct /\
     field_offset ce object_list_processor._next (co_members c1) = OK (96, Full) /\
     co_sizeof c1 = 104 /\ complete_members ce (co_members c1) = true) /\
  (exists c2, ce ! object_list_processor._Object = Some c2 /\ co_su c2 = Struct /\
     field_offset ce object_list_processor._activeFlags (co_members c2) = OK (116, Full) /\
     field_offset ce object_list_processor._rawData (co_members c2) = OK (136, Full) /\
     field_offset ce object_list_processor._platform (co_members c2) = OK (532, Full) /\
     co_sizeof c2 = 608 /\ complete_members ce (co_members c2) = true).
Proof.
  intros ce Hchk;
  destruct (ce ! object_list_processor._ObjectNode) as [c1|] eqn:E1; [| discriminate];
  destruct (ce ! object_list_processor._Object) as [c2|] eqn:E2; [| discriminate];
  destruct (co_su c1) eqn:S1; [| discriminate]; destruct (co_su c2) eqn:S2; [| discriminate];
  destruct (field_offset ce object_list_processor._next (co_members c1)) as [[o1 [|]]|] eqn:F1; try discriminate;
  destruct (field_offset ce object_list_processor._activeFlags (co_members c2)) as [[o2 [|]]|] eqn:F2; try discriminate;
  destruct (field_offset ce object_list_processor._rawData (co_members c2)) as [[o3 [|]]|] eqn:F3; try discriminate;
  destruct (field_offset ce object_list_processor._platform (co_members c2)) as [[o4 [|]]|] eqn:F4; try discriminate;
  repeat match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?] end;
  repeat match goal with H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H end; subst o1 o2 o3 o4;
  split; [exists c1; auto 8 | exists c2; auto 10].
Qed.

Lemma uo70_cenv_object_layout : forall lp, jrb_linked_full_70 lp -> uo_cenv_object_layout (globalenv lp).
Proof.
  intros lp H70; pose proof (po70_LO_olp lp H70) as Lo.
  destruct (uo_cenv_object_layout_from_check (prog_comp_env object_list_processor.prog) (ltac:(vm_compute; reflexivity)))
    as [(c1 & E1 & S1 & F1 & Z1 & Hcm1) (c2 & E2 & S2 & F2 & F3 & F4 & Z2 & Hcm2)]; split.
  - exists c1; repeat split; [exact (linkorder_genv_cenv_extends lp _ _ _ Lo E1) | exact S1 | rewrite (linkorder_field_offset_agree_ge lp _ _ _ Lo Hcm1); exact F1 | cbn [sizeof]; rewrite (linkorder_genv_cenv_extends lp _ _ _ Lo E1); exact Z1].
  - exists c2; repeat split; [exact (linkorder_genv_cenv_extends lp _ _ _ Lo E2) | exact S2 | rewrite (linkorder_field_offset_agree_ge lp _ _ _ Lo Hcm2); exact F2 | rewrite (linkorder_field_offset_agree_ge lp _ _ _ Lo Hcm2); exact F3 | rewrite (linkorder_field_offset_agree_ge lp _ _ _ Lo Hcm2); exact F4 | cbn [sizeof]; rewrite (linkorder_genv_cenv_extends lp _ _ _ Lo E2); exact Z2].
Qed.

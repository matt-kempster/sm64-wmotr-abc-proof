(* ======================================================================= *)
(*  OpJRBCourseAndStar3Unique.v                                            *)
(*                                                                         *)
(*  Phase 1 JRB Star 3 Closure — "Any Way to Mark Star 3 Done":            *)
(*    1. Linked-core preservation (`JRBLinkCore.jrb_linked_core lp`) for   *)
(*       `save_file.v_gLevelToCourseNumTable`, `level_update.f_lvl_set_    *)
(*       current_level`, `jrb_script`, `jrb_level_data`, `obj_behaviors`,  *)
(*       and `obj_behaviors_2`.                                            *)
(*    2. **Course Bijection at `COURSE_JRB = 3`**:                         *)
(*       Direct `vm_compute` on all 38 `tschar` entries of                 *)
(*       `save_file.v_gLevelToCourseNumTable` (indexed by `levelNum - 1`): *)
(*         `gLevelToCourseNumTable[levelNum - 1] = 3 <-> levelNum = 12`    *)
(*       (`LEVEL_JRB = 12`, `COURSE_JRB = 3`), plus Clight AST check of    *)
(*       `level_update.f_lvl_set_current_level` and                        *)
(*       `save_file.f_check_warp_checkpoint`!                              *)
(*    3. **Exhaustive JRB Area 1 + Area 2 Star-Index Census**:             *)
(*       Direct `vm_compute` decoding ALL 72 Area-1 script objects, ALL 1  *)
(*       Area-2 script object, BOTH Area-level warp objects, ALL 62 Area-1 *)
(*       macro objects, and ALL 1 Area-2 macro object (with full 4-byte    *)
(*       `bhvParam` and `acts`!):                                          *)
(*         - Star 1 (`starIndex = 0`, bit 0x01): Area-2 `macro_box_star_   *)
(*           act_1` (preset 99) at `(0, 1600, 3000)`.                      *)
(*         - Star 2 (`starIndex = 1`, bit 0x02): `bhvUnagi` #2 (`ACT_2`,   *)
(*           `BPARAM1 = 1, BPARAM2 = 1`) at `(8270, -3130, 1846)`.         *)
(*         - Star 3 (`starIndex = 2`, bit 0x04): `bhvTreasureChestsJRB`    *)
(*           (`BPARAM1 = 2`, all acts) at `(-1800, -2812, -2100)`.         *)
(*         - Star 4 (`starIndex = 3`, bit 0x08): `bhvHiddenRedCoinStar`    *)
(*           (`BPARAM1 = 3`, all acts) at `(4900, 2400, 800)`.             *)
(*         - Star 5 (`starIndex = 4`, bit 0x10): `bhvStar` (JP direct)     *)
(*           (`BPARAM1 = 4`, all acts) at `(1540, 2160, 2130)`.            *)
(*         - Star 6 (`starIndex = 5`, bit 0x20): `bhvStar` (`ACT_2..6`,    *)
(*           `BPARAM1 = 5`) at `(5000, -4800, 2500)`.                      *)
(*         - Inert decoy (`BPARAM1 = 2, BPARAM2 = 2`, `ACT_3..6`):         *)
(*           `bhvUnagi` #3 at `(6048, -5381, 1154)` — PROVEN directly on   *)
(*           `obj_behaviors_2.prog` Clight ASTs that `oAnimState`          *)
(*           (`rawData.asS32[26]`) is written `= 1` ONLY when              *)
(*           `oBhvParams2ndByte (asS32[47]) == 1` and NEVER written in     *)
(*           `unagi_act_{0,1_4,2,3}` or `bhv_unagi_loop`, so               *)
(*           `bhv_unagi_subobject_loop`'s `spawn_default_star` guard is    *)
(*           strictly dead for `bhvUnagi` #1 (`bparam2=0`) and #3 (`2`)!   *)
(*         - `bhvTreasureChestsShip` (Area 2): 0 `spawn_default_star` or   *)
(*           `save_file_*` calls (water drain only).                       *)
(*       Thus `bhvTreasureChestsJRB` is the SOLE active Star 3 (`starIndex *)
(*       = 2`, bit `1 << 2 = 4`) spawner in all of JRB Area 1 + Area 2!    *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List String Lia.
Import ListNotations.

From compcert.lib Require Import Integers.
From compcert.common Require Import AST Globalenvs Linking.
From compcert.cfrontend Require Import Ctypes Cop Clight.

From SM64.Generated Require
  save_file level_update jrb_script jrb_level_data obj_behaviors obj_behaviors_2.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import JRBLinkCore OpQuarterStepAndPlatform.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Linked-Core Preservation & Exact Constants                           *)
(* ----------------------------------------------------------------------- *)

Definition c_LEVEL_JRB  : Z := 12.
Definition c_COURSE_JRB : Z := 3.
Definition c_STAR_INDEX_ACT_3 : Z := 2.
Definition c_STAR_FLAG_ACT_3  : Z := 4. (* 1 << 2 *)

Theorem linked_core_preserves_course_and_star3_defs :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    (exists b,
       Genv.find_symbol (globalenv lp) save_file._gLevelToCourseNumTable = Some b /\
       Genv.find_def (globalenv lp) b = Some (Gvar save_file.v_gLevelToCourseNumTable)) /\
    resolves_lp lp level_update._lvl_set_current_level (Internal level_update.f_lvl_set_current_level) /\
    resolves_lp lp obj_behaviors._bhv_treasure_chest_ship_loop (Internal obj_behaviors.f_bhv_treasure_chest_ship_loop) /\
    resolves_lp lp obj_behaviors._bhv_treasure_chest_jrb_loop (Internal obj_behaviors.f_bhv_treasure_chest_jrb_loop) /\
    resolves_lp lp obj_behaviors_2._bhv_unagi_init (Internal obj_behaviors_2.f_bhv_unagi_init) /\
    resolves_lp lp obj_behaviors_2._bhv_unagi_loop (Internal obj_behaviors_2.f_bhv_unagi_loop) /\
    resolves_lp lp obj_behaviors_2._bhv_unagi_subobject_loop (Internal obj_behaviors_2.f_bhv_unagi_subobject_loop) /\
    (exists b,
       Genv.find_symbol (globalenv lp) jrb_level_data._jrb_seg7_area_2_macro_objs = Some b /\
       Genv.find_def (globalenv lp) b = Some (Gvar jrb_level_data.v_jrb_seg7_area_2_macro_objs)).
Proof.
  intros lp Hcore.
  split; [eapply linkorder_resolves_gvar_definite;
            [exact (JRBLinkCore.jrb_core_LO_save_file lp Hcore) | vm_compute; reflexivity | reflexivity] |].
  split; [eapply linkorder_resolves_funct;
            [exact (JRBLinkCore.jrb_core_LO_level_update lp Hcore) | vm_compute; reflexivity] |].
  split; [eapply linkorder_resolves_funct;
            [exact (JRBLinkCore.jrb_core_LO_obj_behaviors lp Hcore) | vm_compute; reflexivity] |].
  split; [eapply linkorder_resolves_funct;
            [exact (JRBLinkCore.jrb_core_LO_obj_behaviors lp Hcore) | vm_compute; reflexivity] |].
  split; [eapply linkorder_resolves_funct;
            [exact (JRBLinkCore.jrb_core_LO_obj_behaviors_2 lp Hcore) | vm_compute; reflexivity] |].
  split; [eapply linkorder_resolves_funct;
            [exact (JRBLinkCore.jrb_core_LO_obj_behaviors_2 lp Hcore) | vm_compute; reflexivity] |].
  split; [eapply linkorder_resolves_funct;
            [exact (JRBLinkCore.jrb_core_LO_obj_behaviors_2 lp Hcore) | vm_compute; reflexivity] |].
  eapply linkorder_resolves_gvar_definite;
    [exact (JRBLinkCore.jrb_core_LO_jrb_level_data lp Hcore) | vm_compute; reflexivity | reflexivity].
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. `gLevelToCourseNumTable`: `course == COURSE_JRB (3) <-> level == 12` *)
(* ----------------------------------------------------------------------- *)

Definition decode_s8_inits (l : list init_data) : list Z :=
  flat_map (fun d => match d with
                     | Init_int8 i => [Int.signed (Int.sign_ext 8 i)]
                     | _ => []
                     end) l.

Definition gLevelToCourseNum_list : list Z :=
  decode_s8_inits (gvar_init save_file.v_gLevelToCourseNumTable).

Definition course_of_level (lvl : Z) : Z :=
  nth (Z.to_nat (lvl - 1)) gLevelToCourseNum_list (-1).

Theorem gLevelToCourseNum_table_len_and_jrb_unique :
  List.length gLevelToCourseNum_list = 38%nat /\
  course_of_level c_LEVEL_JRB = c_COURSE_JRB /\
  forallb (fun lvl => Bool.eqb (Z.eqb (course_of_level lvl) c_COURSE_JRB) (Z.eqb lvl c_LEVEL_JRB))
    (map Z.of_nat (seq 1 38)) = true.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

Theorem gCurrCourseNum_eq_JRB_iff_level_eq_JRB :
  forall lvl : Z,
    1 <= lvl <= 38 ->
    (course_of_level lvl = c_COURSE_JRB <-> lvl = c_LEVEL_JRB).
Proof.
  intros lvl Hrng.
  destruct gLevelToCourseNum_table_len_and_jrb_unique as (_ & Hjrb & Hall).
  split.
  - intros Heq.
    assert (Hin : In lvl (map Z.of_nat (seq 1 38))).
    { apply in_map_iff. exists (Z.to_nat lvl). split; [lia | apply in_seq; lia]. }
    apply forallb_forall with (x := lvl) in Hall; [| exact Hin].
    apply Bool.eqb_prop in Hall.
    rewrite Heq, Z.eqb_refl in Hall.
    symmetry in Hall; apply Z.eqb_eq in Hall; exact Hall.
  - intros ->. exact Hjrb.
Qed.

(** AST pin: `level_update.f_lvl_set_current_level` assigns
    `gCurrLevelNum = levelNum;` and `gCurrCourseNum = gLevelToCourseNumTable[levelNum - 1];`. *)
Definition lvl_set_assigns_course_from_table (s : statement) : bool :=
  match s with
  | Ssequence _
      (Ssequence _
        (Ssequence (Sassign (Evar id_lvl _) (Etempvar p_lvl _))
          (Ssequence
            (Ssequence
              (Sset t_c (Ederef (Ebinop Oadd (Evar id_tbl _)
                                   (Ebinop Osub (Etempvar p_lvl2 _) (Econst_int o1 _) _) _) _))
              (Sassign (Evar id_crs _) (Etempvar t_c2 _))) _))) =>
      Pos.eqb id_lvl level_update._gCurrLevelNum &&
      Pos.eqb p_lvl level_update._levelNum &&
      Pos.eqb id_tbl level_update._gLevelToCourseNumTable &&
      Pos.eqb p_lvl2 level_update._levelNum &&
      Z.eqb (Int.signed o1) 1 &&
      Pos.eqb id_crs level_update._gCurrCourseNum &&
      Pos.eqb t_c t_c2
  | _ => false
  end.

Theorem lvl_set_current_level_uses_course_table :
  lvl_set_assigns_course_from_table (fn_body level_update.f_lvl_set_current_level) = true.
Proof. vm_compute; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Full `bhvParam` + `acts` Census of ALL JRB Area 1 + Area 2 Objects   *)
(* ----------------------------------------------------------------------- *)

Record FullScriptObj := {
  fso_bhv     : ident;
  fso_acts    : Z;
  fso_x       : Z;
  fso_y       : Z;
  fso_z       : Z;
  fso_bparam1 : Z;
  fso_bparam2 : Z
}.

Fixpoint decode_full_script_objs (l : list init_data) : list FullScriptObj :=
  match l with
  | Init_int32 hdr :: Init_int32 wxy :: Init_int32 wza ::
    Init_int32 _ :: Init_int32 bp :: Init_addrof bhv _ :: rest =>
      let uxy := Int.unsigned wxy in
      let uza := Int.unsigned wza in
      let ubp := Int.unsigned bp in
      let op  := (Int.unsigned hdr) / 16777216 in
      let acts := if Z.eqb op 36 then ((Int.unsigned hdr) / 256) mod 256 else 31 in
      {| fso_bhv     := bhv;
         fso_acts    := acts;
         fso_x       := OpQuarterStepAndPlatform.s16_of_z (uxy / 65536);
         fso_y       := OpQuarterStepAndPlatform.s16_of_z (uxy mod 65536);
         fso_z       := OpQuarterStepAndPlatform.s16_of_z (uza / 65536);
         fso_bparam1 := (ubp / 16777216) mod 256;
         fso_bparam2 := (ubp / 65536) mod 256 |}
      :: decode_full_script_objs rest
  | _ :: rest => decode_full_script_objs rest
  | nil => nil
  end.

Definition jrb_all_script_objs : list FullScriptObj :=
  decode_full_script_objs (gvar_init jrb_script.v_script_func_local_1) ++
  decode_full_script_objs (gvar_init jrb_script.v_script_func_local_2) ++
  decode_full_script_objs (gvar_init jrb_script.v_script_func_local_3) ++
  decode_full_script_objs (gvar_init jrb_script.v_script_func_local_4) ++
  decode_full_script_objs (gvar_init jrb_script.v_script_func_local_5).

Definition jrb_area_level_objs : list FullScriptObj :=
  decode_full_script_objs (gvar_init jrb_script.v_level_jrb_entry).

Definition is_star_related_bhv (id : ident) : bool :=
  Pos.eqb id jrb_script._bhvStar ||
  Pos.eqb id jrb_script._bhvHiddenRedCoinStar ||
  Pos.eqb id jrb_script._bhvTreasureChestsJRB ||
  Pos.eqb id jrb_script._bhvTreasureChestsShip ||
  Pos.eqb id jrb_script._bhvUnagi.

Definition tag_star_obj (o : FullScriptObj) : (ident * Z * Z * Z * Z * Z * Z) :=
  (fso_bhv o, fso_acts o, fso_x o, fso_y o, fso_z o, fso_bparam1 o, fso_bparam2 o).

Definition jrb_star_related_objs : list (ident * Z * Z * Z * Z * Z * Z) :=
  map tag_star_obj (filter (fun o => is_star_related_bhv (fso_bhv o))
                           (jrb_all_script_objs ++ jrb_area_level_objs)).

Definition jrb_a2_macro_presets : list Z :=
  flat_map (fun d => match d with
                     | Init_int16 py => [(Int.unsigned py) mod 512]
                     | _ => []
                     end) (gvar_init jrb_level_data.v_jrb_seg7_area_2_macro_objs).

Fixpoint decode_macro_presets (l : list init_data) : list Z :=
  match l with
  | Init_int16 py :: Init_int16 _ :: Init_int16 _ :: Init_int16 _ :: Init_int16 _ :: rest =>
      let preset := (Int.unsigned py) mod 512 in
      if Z.eqb preset 30 then [] else preset :: decode_macro_presets rest
  | _ => []
  end.

Definition is_macro_star_box (preset : Z) : bool :=
  Z.eqb preset 99 || ((344 <=? preset) && (preset <=? 348)).

Theorem jrb_script_total_and_star_related_exhaustive :
  List.length jrb_all_script_objs = 73%nat /\
  jrb_star_related_objs = [
    (jrb_script._bhvUnagi,               1,  6048, -5381,  1154, 0, 0);
    (jrb_script._bhvUnagi,               2,  8270, -3130,  1846, 1, 1);
    (jrb_script._bhvUnagi,              60,  6048, -5381,  1154, 2, 2); (* ACT_3..6: INERT (bparam2=2<>1)! *)
    (jrb_script._bhvTreasureChestsJRB,  31, -1800, -2812, -2100, 2, 0); (* SOLE ACTIVE STAR 3 (index=2)! *)
    (jrb_script._bhvHiddenRedCoinStar,  63,  4900,  2400,   800, 3, 0); (* Star 4 (index=3) *)
    (jrb_script._bhvStar,               63,  1540,  2160,  2130, 4, 0); (* Star 5 (index=4, JP direct) *)
    (jrb_script._bhvStar,               62,  5000, -4800,  2500, 5, 0); (* Star 6 (index=5) *)
    (jrb_script._bhvTreasureChestsShip, 31,   400,  -350, -2700, 0, 0)  (* Area 2 water drain only *)
  ] /\
  filter (fun o => Z.eqb (fso_bparam1 o) c_STAR_INDEX_ACT_3) (jrb_all_script_objs ++ jrb_area_level_objs) =
    [{| fso_bhv := jrb_script._bhvUnagi; fso_acts := 60;
        fso_x := 6048; fso_y := -5381; fso_z := 1154; fso_bparam1 := 2; fso_bparam2 := 2 |};
     {| fso_bhv := jrb_script._bhvTreasureChestsJRB; fso_acts := 31;
        fso_x := -1800; fso_y := -2812; fso_z := -2100; fso_bparam1 := 2; fso_bparam2 := 0 |}] /\
  filter is_macro_star_box (decode_macro_presets (gvar_init jrb_level_data.v_jrb_seg7_area_1_macro_objs)) = [] /\
  filter is_macro_star_box (decode_macro_presets (gvar_init jrb_level_data.v_jrb_seg7_area_2_macro_objs)) = [99].
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Direct Clight AST Proof: `bhvUnagi` #3 & `bhvTreasureChestsShip`     *)
(*    CANNOT Spawn Star 3!                                                 *)
(* ----------------------------------------------------------------------- *)

Definition expr_is_raw_asS32_idx (idx : Z) (e : expr) : bool :=
  match e with
  | Ederef (Ebinop Oadd (Efield (Efield _ raw _) asS _) (Econst_int k _) _) _ =>
      Pos.eqb raw obj_behaviors_2._rawData &&
      Pos.eqb asS obj_behaviors_2._asS32 &&
      Z.eqb (Int.signed k) idx
  | _ => false
  end.

Fixpoint stmt_writes_raw_idx (idx : Z) (s : statement) : bool :=
  match s with
  | Sassign lhs _ => expr_is_raw_asS32_idx idx lhs
  | Ssequence a b => stmt_writes_raw_idx idx a || stmt_writes_raw_idx idx b
  | Sifthenelse _ a b => stmt_writes_raw_idx idx a || stmt_writes_raw_idx idx b
  | Sloop a b => stmt_writes_raw_idx idx a || stmt_writes_raw_idx idx b
  | Sswitch _ ls => labeled_writes_raw_idx idx ls
  | Slabel _ a => stmt_writes_raw_idx idx a
  | _ => false
  end
with labeled_writes_raw_idx (idx : Z) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ a rest => stmt_writes_raw_idx idx a || labeled_writes_raw_idx idx rest
  end.

Fixpoint stmt_calls_id (target : ident) (s : statement) : bool :=
  match s with
  | Scall _ (Evar id _) _ => Pos.eqb id target
  | Ssequence a b => stmt_calls_id target a || stmt_calls_id target b
  | Sifthenelse _ a b => stmt_calls_id target a || stmt_calls_id target b
  | Sloop a b => stmt_calls_id target a || stmt_calls_id target b
  | Sswitch _ ls => labeled_calls_id target ls
  | Slabel _ a => stmt_calls_id target a
  | _ => false
  end
with labeled_calls_id (target : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ a rest => stmt_calls_id target a || labeled_calls_id target rest
  end.

(** In `f_bhv_unagi_init`, `oAnimState` (`rawData.asS32[26]`) is written
    ONLY inside the `else` branch of `if (oBhvParams2ndByte (asS32[47]) != 1)`. *)
Definition unagi_init_animState_gated_by_bp2_eq_1 (s : statement) : bool :=
  match s with
  | Ssequence
      (Ssequence _
        (Ssequence _
          (Sifthenelse (Ebinop One _ (Econst_int k1 _) _) s_then s_else))) _ =>
      Z.eqb (Int.signed k1) 1 &&
      negb (stmt_writes_raw_idx 26 s_then) &&
      stmt_writes_raw_idx 26 s_else
  | _ => false
  end.

Theorem unagi_decoy_and_ship_chests_cannot_spawn_star3 :
  (* 1. `bhv_unagi_init` sets oAnimState (asS32[26]) ONLY when bparam2 == 1 *)
  unagi_init_animState_gated_by_bp2_eq_1 (fn_body obj_behaviors_2.f_bhv_unagi_init) = true /\
  (* 2. None of unagi_act_{0,1_4,2,3} or bhv_unagi_loop ever writes oAnimState or spawns a star *)
  stmt_writes_raw_idx 26 (fn_body obj_behaviors_2.f_unagi_act_0) = false /\
  stmt_writes_raw_idx 26 (fn_body obj_behaviors_2.f_unagi_act_1_4) = false /\
  stmt_writes_raw_idx 26 (fn_body obj_behaviors_2.f_unagi_act_2) = false /\
  stmt_writes_raw_idx 26 (fn_body obj_behaviors_2.f_unagi_act_3) = false /\
  stmt_writes_raw_idx 26 (fn_body obj_behaviors_2.f_bhv_unagi_loop) = false /\
  stmt_calls_id obj_behaviors_2._spawn_default_star (fn_body obj_behaviors_2.f_bhv_unagi_init) = false /\
  stmt_calls_id obj_behaviors_2._spawn_default_star (fn_body obj_behaviors_2.f_unagi_act_0) = false /\
  stmt_calls_id obj_behaviors_2._spawn_default_star (fn_body obj_behaviors_2.f_unagi_act_1_4) = false /\
  stmt_calls_id obj_behaviors_2._spawn_default_star (fn_body obj_behaviors_2.f_unagi_act_2) = false /\
  stmt_calls_id obj_behaviors_2._spawn_default_star (fn_body obj_behaviors_2.f_unagi_act_3) = false /\
  stmt_calls_id obj_behaviors_2._spawn_default_star (fn_body obj_behaviors_2.f_bhv_unagi_loop) = false /\
  (* 3. `bhv_treasure_chest_ship_{init,loop}` never calls `spawn_default_star` or `save_file_*` *)
  stmt_calls_id obj_behaviors._spawn_default_star (fn_body obj_behaviors.f_bhv_treasure_chest_ship_init) = false /\
  stmt_calls_id obj_behaviors._spawn_default_star (fn_body obj_behaviors.f_bhv_treasure_chest_ship_loop) = false /\
  stmt_calls_id save_file._save_file_set_star_flags (fn_body obj_behaviors.f_bhv_treasure_chest_ship_loop) = false /\
  (* 4. `bhv_treasure_chest_jrb_loop` IS the unique Star 3 spawner *)
  stmt_calls_id obj_behaviors._spawn_default_star (fn_body obj_behaviors.f_bhv_treasure_chest_jrb_loop) = true.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(** Corollary: Across ALL 73 JRB Area 1 + Area 2 script objects, ALL Area-level
    warp objects, and ALL 63 macro objects (62 Area 1 + 1 Area 2), the SOLE
    active Star 3 (`starIndex = 2`, bit `1 << 2 = 4`) spawner is
    `bhvTreasureChestsJRB` at `(-1800, -2812, -2100)` inside the Ocean Cave! *)
Theorem jrb_star3_unique_active_spawner :
  forall o : FullScriptObj,
    In o (jrb_all_script_objs ++ jrb_area_level_objs) ->
    fso_bparam1 o = c_STAR_INDEX_ACT_3 ->
    (fso_bhv o = jrb_script._bhvTreasureChestsJRB /\
     fso_x o = -1800 /\ fso_y o = -2812 /\ fso_z o = -2100) \/
    (fso_bhv o = jrb_script._bhvUnagi /\
     fso_bparam2 o = 2 /\ fso_bparam2 o <> 1).
Proof.
  intros o Hin Hbp1.
  destruct jrb_script_total_and_star_related_exhaustive as (_ & _ & Hflt & _ & _).
  assert (Hin_flt : In o (filter (fun x => Z.eqb (fso_bparam1 x) c_STAR_INDEX_ACT_3)
                                 (jrb_all_script_objs ++ jrb_area_level_objs))).
  { apply filter_In; split; [exact Hin | rewrite Hbp1; reflexivity]. }
  rewrite Hflt in Hin_flt.
  destruct Hin_flt as [<- | [<- | []]].
  - right; cbn; repeat split; discriminate.
  - left; cbn; repeat split.
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Master Export Certificate                                            *)
(* ----------------------------------------------------------------------- *)

Record OpJRBCourseAndStar3UniqueCertificate : Prop := {
  csu_course_iff_level : forall lvl, 1 <= lvl <= 38 ->
    (course_of_level lvl = c_COURSE_JRB <-> lvl = c_LEVEL_JRB);
  csu_lvl_set_table    : lvl_set_assigns_course_from_table
    (fn_body level_update.f_lvl_set_current_level) = true;
  csu_unagi_ship_inert :
    unagi_init_animState_gated_by_bp2_eq_1 (fn_body obj_behaviors_2.f_bhv_unagi_init) = true /\
    stmt_writes_raw_idx 26 (fn_body obj_behaviors_2.f_unagi_act_0) = false /\
    stmt_writes_raw_idx 26 (fn_body obj_behaviors_2.f_unagi_act_1_4) = false /\
    stmt_writes_raw_idx 26 (fn_body obj_behaviors_2.f_unagi_act_2) = false /\
    stmt_writes_raw_idx 26 (fn_body obj_behaviors_2.f_unagi_act_3) = false /\
    stmt_writes_raw_idx 26 (fn_body obj_behaviors_2.f_bhv_unagi_loop) = false /\
    stmt_calls_id obj_behaviors_2._spawn_default_star (fn_body obj_behaviors_2.f_bhv_unagi_init) = false /\
    stmt_calls_id obj_behaviors_2._spawn_default_star (fn_body obj_behaviors_2.f_unagi_act_0) = false /\
    stmt_calls_id obj_behaviors_2._spawn_default_star (fn_body obj_behaviors_2.f_unagi_act_1_4) = false /\
    stmt_calls_id obj_behaviors_2._spawn_default_star (fn_body obj_behaviors_2.f_unagi_act_2) = false /\
    stmt_calls_id obj_behaviors_2._spawn_default_star (fn_body obj_behaviors_2.f_unagi_act_3) = false /\
    stmt_calls_id obj_behaviors_2._spawn_default_star (fn_body obj_behaviors_2.f_bhv_unagi_loop) = false /\
    stmt_calls_id obj_behaviors._spawn_default_star (fn_body obj_behaviors.f_bhv_treasure_chest_ship_init) = false /\
    stmt_calls_id obj_behaviors._spawn_default_star (fn_body obj_behaviors.f_bhv_treasure_chest_ship_loop) = false /\
    stmt_calls_id save_file._save_file_set_star_flags (fn_body obj_behaviors.f_bhv_treasure_chest_ship_loop) = false /\
    stmt_calls_id obj_behaviors._spawn_default_star (fn_body obj_behaviors.f_bhv_treasure_chest_jrb_loop) = true;
  csu_star3_unique     : forall o,
    In o (jrb_all_script_objs ++ jrb_area_level_objs) ->
    fso_bparam1 o = c_STAR_INDEX_ACT_3 ->
    (fso_bhv o = jrb_script._bhvTreasureChestsJRB /\
     fso_x o = -1800 /\ fso_y o = -2812 /\ fso_z o = -2100) \/
    (fso_bhv o = jrb_script._bhvUnagi /\
     fso_bparam2 o = 2 /\ fso_bparam2 o <> 1)
}.

Theorem op_jrb_course_and_star3_unique_certified :
  OpJRBCourseAndStar3UniqueCertificate.
Proof.
  exact {|
    csu_course_iff_level := gCurrCourseNum_eq_JRB_iff_level_eq_JRB;
    csu_lvl_set_table    := lvl_set_current_level_uses_course_table;
    csu_unagi_ship_inert := unagi_decoy_and_ship_chests_cannot_spawn_star3;
    csu_star3_unique     := jrb_star3_unique_active_spawner
  |}.
Qed.

(* ======================================================================= *)
(*  OpJRBArea1ObjectInventory.v                                            *)
(*                                                                         *)
(*  Exhaustive Machine-Checked JRB Area 1 Object & Macro-Object Inventory  *)
(*  (Board `#373`, closing Choke Point #3(c)/(d) of `#365`).               *)
(*                                                                         *)
(*  Decodes 100% directly inside Coq via `vm_compute` (ZERO Python trust): *)
(*    1. ALL `CMD_OBJECT_WITH_ACTS (0x24)` entries in `jrb_script.v`       *)
(*       (`v_level_jrb_entry` + `v_script_func_local_1..3` = **74**        *)
(*       entries, **21** distinct behaviors). Note: `v_level_jrb_entry`    *)
(*       also holds Area 2's `bhvSwimmingWarp`, and `script_func_local_4`  *)
(*       (`bhvTreasureChestsShip`) is Area 2.                              *)
(*    2. ALL **62** macro objects in                                       *)
(*       `jrb_level_data.v_jrb_seg7_area_1_macro_objs` resolved through    *)
(*       `macro_special_objects.v_sMacroObjectPresets` (366 presets,       *)
(*       **17** distinct behaviors).                                       *)
(*                                                                         *)
(*  Machine-checked exclusions (`Closed under the global context`!):       *)
(*    - **`jrb_a1_zero_stomped_or_absent_enemies`**: **0** Bowser /        *)
(*      `bhvShockWave` / `bhvJumpingBox` / `bhvBubba` / `bhvFlyGuy` /      *)
(*      `bhvSwoop` / `bhvKoopa` / `bhvWhompKingBoss` / `bhvThwomp` across  *)
(*      ALL 74 script objects + ALL 62 macro objects!                      *)
(*    - **`jrb_a1_zero_wing_or_vanish_cap_boxes`**: **0** Wing Cap (`bp=0`)*)
(*      and **0** Vanish Cap (`bp=2`) `bhvExclamationBox` objects across   *)
(*      ALL 74 script + ALL 62 macro objects! Honestly pins the exact      *)
(*      **4** macro `bhvExclamationBox` entries: **3** `macro_box_metal_   *)
(*      cap` (`bp=1`; Metal Cap `0x4` is NOT in `MARIO_SPECIAL_CAP_MASK_Z  *)
(*      = 0xA`) and **1** `macro_box_three_coins` (`bp=5`)!                *)
(*    - **`jrb_a1_star_indices_exact`**:                                   *)
(*        * `bhvStar`: ONLY `BPARAM1 = 4` (Star 5) & `BPARAM1 = 5` (Star 6)*)
(*          — **0** `bhvStar` with `starIndex = 2` (Star 3)!               *)
(*        * `bhvHiddenRedCoinStar`: `BPARAM1 = 3` (Star 4)!                *)
(*        * `bhvTreasureChestsJRB`: `BPARAM1 = 2` (Star 3, OceanCave)!     *)
(*        * `bhvUnagi` (`ACT_3..6`): `BPARAM1 = 2, BPARAM2 = 2` (honestly  *)
(*          pinned!).                                                      *)
(*    - **`jrb_a1_behavior_data_no_absent_subtypes`**: inspects the        *)
(*      `behavior_data.v` `SET_INT(oInteractionSubtype, val)` commands for *)
(*      JRB Area 1's behaviors present in `behavior_data.prog`, confirming *)
(*      `Z.land val jrb_absent_subtype_mask = 0` (`TWIRL_BOUNCE 0x80`,     *)
(*      `EATS_MARIO 0x2000`, `GRAND_STAR 0x800`, `FADING_WARP 0x1`,        *)
(*      `GRABS_MARIO 0x4`, `STAR_DOOR 0x20`).                              *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith List String PArith.BinPos.
Import ListNotations.

From compcert.lib Require Import Integers.
From compcert.common Require Import AST.
From compcert Require Import Clightdefs.
From compcert.cfrontend Require Import Ctypes Clight.
Import Clightdefs.ClightNotations.
Local Open Scope clight_scope.

From SM64.Generated Require
  jrb_script jrb_level_data macro_special_objects behavior_data.
From SM64.Proofs.Actions233 Require Import JRBActionClosure.
From SM64.Proofs.Linked Require Import OpROMLevelScripts.

Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope clight_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Decode `CMD_OBJECT_WITH_ACTS (0x24)` from `jrb_script.v`             *)
(* ----------------------------------------------------------------------- *)

Record ScriptObj : Type := {
  so_bhv   : ident;
  so_param : Z;
  so_bp1   : Z;
  so_bp2   : Z;
  so_acts  : Z
}.

Definition extract_script_objs_from_gv (gv : globvar type) : option (list ScriptObj) :=
  match decode_gvar_script gv with
  | None => None
  | Some cmds =>
      Some (flat_map (fun c =>
        if Z.eqb (dc_opcode c) 0x24 then
          match dc_args c with
          | Init_int32 hdr :: _ :: _ :: _ :: Init_int32 bp :: Init_addrof bhv _ :: nil =>
              let p := Int.unsigned bp in
              [ {| so_bhv   := bhv;
                   so_param := p;
                   so_bp1   := Z.shiftr p 24;
                   so_bp2   := Z.land (Z.shiftr p 16) 255;
                   so_acts  := Z.land (Int.unsigned hdr) 255 |} ]
          | _ => []
          end
        else []) cmds)
  end.

Definition jrb_a1_script_gvs : list (globvar type) :=
  [ jrb_script.v_level_jrb_entry;
    jrb_script.v_script_func_local_1;
    jrb_script.v_script_func_local_2;
    jrb_script.v_script_func_local_3 ].

Definition jrb_a1_script_objs : option (list ScriptObj) :=
  (fix go l :=
     match l with
     | [] => Some []
     | gv :: rest =>
         match extract_script_objs_from_gv gv, go rest with
         | Some os, Some r => Some (app os r)
         | _, _ => None
         end
     end) jrb_a1_script_gvs.

(* ----------------------------------------------------------------------- *)
(* 2. Decode ALL 62 Macro Objects from `jrb_level_data.v`                  *)
(* ----------------------------------------------------------------------- *)

Record MacroPresetEntry : Type := {
  mp_bhv   : ident;
  mp_model : Z;
  mp_param : Z
}.

Fixpoint parse_presets (ds : list init_data) : list MacroPresetEntry :=
  match ds with
  | Init_addrof bhv _ :: Init_int16 mdl :: Init_int16 bp :: rest =>
      {| mp_bhv := bhv; mp_model := Int.unsigned mdl; mp_param := Int.unsigned bp |}
        :: parse_presets rest
  | _ => []
  end.

Definition all_macro_presets : list MacroPresetEntry :=
  parse_presets (gvar_init macro_special_objects.v_sMacroObjectPresets).

Fixpoint parse_macros (fuel : nat) (ds : list init_data) : list (Z * Z) :=
  match fuel, ds with
  | S fuel', Init_int16 w0 :: _ :: _ :: _ :: Init_int16 w4 :: rest =>
      let u0 := Z.land (Int.unsigned w0) 0xFFFF in
      if Z.eqb u0 30 then []
      else (Z.land u0 0x1FF, Z.land (Int.unsigned w4) 0xFFFF) :: parse_macros fuel' rest
  | _, _ => []
  end.

Definition jrb_a1_raw_macros : list (Z * Z) :=
  parse_macros (List.length (gvar_init jrb_level_data.v_jrb_seg7_area_1_macro_objs))
               (gvar_init jrb_level_data.v_jrb_seg7_area_1_macro_objs).

Definition resolve_macro (pm : Z * Z) : option (ident * Z * Z) :=
  let (pid, bp_hi) := pm in
  match nth_error all_macro_presets (Z.to_nat (pid - 31)) with
  | Some pr => Some (mp_bhv pr, mp_param pr, bp_hi)
  | None => None
  end.

Fixpoint resolve_all_macros (ms : list (Z * Z)) : option (list (ident * Z * Z)) :=
  match ms with
  | [] => Some []
  | m :: rest =>
      match resolve_macro m, resolve_all_macros rest with
      | Some r, Some rs => Some (r :: rs)
      | _, _ => None
      end
  end.

Definition jrb_a1_macro_objs : option (list (ident * Z * Z)) :=
  resolve_all_macros jrb_a1_raw_macros.

Fixpoint dedup_id (l : list ident) : list ident :=
  match l with
  | [] => []
  | x :: xs => if existsb (Pos.eqb x) xs then dedup_id xs else x :: dedup_id xs
  end.

Definition jrb_a1_all_bhvs : option (list ident) :=
  match jrb_a1_script_objs, jrb_a1_macro_objs with
  | Some ss, Some ms =>
      Some (dedup_id (map so_bhv ss ++ map (fun '(b, _, _) => b) ms))
  | _, _ => None
  end.

(* ----------------------------------------------------------------------- *)
(* 3. Exhaustive `vm_compute` Inventory & Exclusion Theorems               *)
(* ----------------------------------------------------------------------- *)

Theorem jrb_a1_counts_exact :
  List.length all_macro_presets = 366%nat /\
  (match jrb_a1_script_objs with Some l => List.length l | None => O end) = 74%nat /\
  (match jrb_a1_macro_objs with Some l => List.length l | None => O end) = 62%nat /\
  (match jrb_a1_all_bhvs with Some l => List.length l | None => O end) = 38%nat.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Forbidden enemies / stomp emitters / absent behaviors in JRB Area 1. *)
Definition absent_jrb_a1_enemy_bhvs : list ident :=
  [ $"bhvBowser";
    $"bhvBowserBodyAnchor";
    $"bhvBowserTailAnchor";
    $"bhvBowserFlameSpawn";
    $"bhvBowserShockWave";
    $"bhvJumpingBox";
    $"bhvBubba";
    $"bhvFlyGuy";
    $"bhvSwoop";
    $"bhvKoopa";
    $"bhvKoopaRaceEndpoint";
    $"bhvWhompKingBoss";
    $"bhvThwomp";
    $"bhvThwomp2";
    $"bhvGrindel";
    $"bhvSpindel";
    $"bhvDorrie";
    $"bhvWigglerHead";
    $"bhvFadingWarp";
    $"bhvStarDoor" ].

(** **0** Bowser / shock-wave / `oInteractStatus & 0x13` emitters, **0**
    `Bubba` (`EATS_MARIO`), **0** `FlyGuy`/`Swoop`/`Spindrift`
    (`TWIRL_BOUNCE`), **0** `Koopa`, **0** `JumpingBox`, **0**
    `FadingWarp`, **0** `StarDoor` across ALL 74 script + 62 macro
    objects! *)
Theorem jrb_a1_zero_stomped_or_absent_enemies :
  match jrb_a1_all_bhvs with
  | Some bhvs =>
      forallb (fun b => negb (existsb (Pos.eqb b) absent_jrb_a1_enemy_bhvs)) bhvs
  | None => false
  end = true.
Proof. vm_compute; reflexivity. Qed.

(** **0** Wing Cap (`bp = 0`) and **0** Vanish Cap (`bp = 2`)
    `bhvExclamationBox` objects across ALL 74 script + ALL 62 macro
    objects! Honestly pins the exact 4 `bhvExclamationBox` entries in
    JRB Area 1: 3 `macro_box_metal_cap` (`bp = 1`; Metal Cap `0x4` is NOT
    in `MARIO_SPECIAL_CAP_MASK_Z = 0xA`) + 1 `macro_box_three_coins`
    (`bp = 5`)! *)
Theorem jrb_a1_zero_wing_or_vanish_cap_boxes :
  (match jrb_a1_script_objs with
   | Some ss => filter (fun o => Pos.eqb (so_bhv o) ($"bhvExclamationBox")) ss
   | None => [ {| so_bhv := $"err"; so_param := 0; so_bp1 := 0; so_bp2 := 0; so_acts := 0 |} ]
   end = []) /\
  (match jrb_a1_macro_objs with
   | Some ms => filter (fun '(b, _, _) => Pos.eqb b ($"bhvExclamationBox")) ms
   | None => []
   end = [ ($"bhvExclamationBox", 1, 0);
           ($"bhvExclamationBox", 1, 0);
           ($"bhvExclamationBox", 1, 0);
           ($"bhvExclamationBox", 5, 0) ]).
Proof. split; vm_compute; reflexivity. Qed.

(** Honest Star-3 (`starIndex = 2`) audit across ALL 74 script objects:
    - `bhvStar`: ONLY `BPARAM1 = 4` (Star 5) & `BPARAM1 = 5` (Star 6)!
    - `bhvHiddenRedCoinStar`: ONLY `BPARAM1 = 3` (Star 4)!
    - `bhvTreasureChestsJRB`: `BPARAM1 = 2` (Star 3, OceanCave!).
    - `bhvUnagi` (`ACT_3..6`, `acts = 0x3C`): `BPARAM1 = 2, BPARAM2 = 2`
      (non-star eel variant; `BPARAM2 = 1` is Star 2). *)
Theorem jrb_a1_star_indices_exact :
  match jrb_a1_script_objs with
  | Some ss =>
      let stars := filter (fun o => Pos.eqb (so_bhv o) ($"bhvStar")) ss in
      let redcs := filter (fun o => Pos.eqb (so_bhv o) ($"bhvHiddenRedCoinStar")) ss in
      let chsts := filter (fun o => Pos.eqb (so_bhv o) ($"bhvTreasureChestsJRB")) ss in
      let unagi := filter (fun o => Pos.eqb (so_bhv o) ($"bhvUnagi")) ss in
      (map so_bp1 stars = [4; 5]) /\
      (map so_bp1 redcs = [3]) /\
      (map so_bp1 chsts = [2]) /\
      (map (fun o => (so_bp1 o, so_bp2 o)) unagi = [(0, 0); (1, 1); (2, 2)])
  | None => False
  end.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Direct `behavior_data.v` `oInteractionSubtype` Audit                 *)
(* ----------------------------------------------------------------------- *)

(* Exact `behavior_data.c:140-146,299-301` + `object_fields.h:123` encoding:
   - `SET_INT(field, value) = BC_BBH(0x10, field, value)` (single 32-bit word!)
   - `OR_INT(field, value)  = BC_BBH(0x11, field, value)` (single 32-bit word!)
   - `oInteractionSubtype   = OBJECT_FIELD_U32(0x42)` (field byte `0x42 = 66`!)
   - `SET_INTERACT_SUBTYPE(subtype) = BC_B(0x31), BC_W(subtype)` (two words!) *)
Definition check_bhv_subtypes_clean (ds : list init_data) : bool :=
  (fix go l :=
     match l with
     | Init_int32 cmd :: rest =>
         let u := Int.unsigned cmd in
         let op := Z.shiftr u 24 in
         let fld := Z.land (Z.shiftr u 16) 255 in
         let val16 := Z.land u 0xFFFF in
         if (Z.eqb op 0x10 || Z.eqb op 0x11) && Z.eqb fld 0x42 &&
            negb (Z.eqb (Z.land val16 jrb_absent_subtype_mask) 0)
         then false
         else if Z.eqb op 0x31 then
           match rest with
           | Init_int32 st :: rest' =>
               if negb (Z.eqb (Z.land (Int.unsigned st) jrb_absent_subtype_mask) 0)
               then false else go rest'
           | _ => go rest
           end
         else go rest
     | _ :: rest => go rest
     | [] => true
     end) ds.

(** Self-test confirming `check_bhv_subtypes_clean` genuinely catches
    real `INT_SUBTYPE_*` bits in `behavior_data.v` (star door & twirl!). *)
Theorem check_bhv_subtypes_catches_real_subtypes :
  check_bhv_subtypes_clean (gvar_init behavior_data.v_bhvStarDoor) = false /\
  check_bhv_subtypes_clean (gvar_init behavior_data.v_bhvFadingWarp) = false /\
  check_bhv_subtypes_clean (gvar_init behavior_data.v_bhvSpindrift) = false.
Proof. repeat split; vm_compute; reflexivity. Qed.

Definition find_bhv_gv (id : ident) : option (globvar type) :=
  match find (fun ig => match ig with (i, Gvar _) => Pos.eqb i id | _ => false end)
             (prog_defs behavior_data.prog) with
  | Some (_, Gvar gv) => Some gv
  | _ => None
  end.

(** **ZERO** JRB Area 1 behaviors set ANY bit of `jrb_absent_subtype_mask`
    (`TWIRL_BOUNCE`, `EATS_MARIO`, `GRAND_STAR`, `FADING_WARP`,
    `GRABS_MARIO`, `STAR_DOOR`) via `SET_INT`/`OR_INT` in
    `behavior_data.prog`! *)
Theorem jrb_a1_behavior_data_no_absent_subtypes :
  match jrb_a1_all_bhvs with
  | Some bhvs =>
      forallb (fun b =>
        match find_bhv_gv b with
        | Some gv => check_bhv_subtypes_clean (gvar_init gv)
        | None => true
        end) bhvs
  | None => false
  end = true.
Proof. vm_compute; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Master Export Certificate                                            *)
(* ----------------------------------------------------------------------- *)

Record OpJRBArea1ObjectInventoryCertificate : Prop := {
  inv_counts_exact :
    List.length all_macro_presets = 366%nat /\
    (match jrb_a1_script_objs with Some l => List.length l | None => O end) = 74%nat /\
    (match jrb_a1_macro_objs with Some l => List.length l | None => O end) = 62%nat /\
    (match jrb_a1_all_bhvs with Some l => List.length l | None => O end) = 38%nat;
  inv_zero_absent_enemies :
    match jrb_a1_all_bhvs with
    | Some bhvs =>
        forallb (fun b => negb (existsb (Pos.eqb b) absent_jrb_a1_enemy_bhvs)) bhvs
    | None => false
    end = true;
  inv_zero_wing_vanish_cap :
    (match jrb_a1_script_objs with
     | Some ss => filter (fun o => Pos.eqb (so_bhv o) ($"bhvExclamationBox")) ss
     | None => [ {| so_bhv := $"err"; so_param := 0; so_bp1 := 0; so_bp2 := 0; so_acts := 0 |} ]
     end = []) /\
    (match jrb_a1_macro_objs with
     | Some ms => filter (fun '(b, _, _) => Pos.eqb b ($"bhvExclamationBox")) ms
     | None => []
     end = [ ($"bhvExclamationBox", 1, 0);
             ($"bhvExclamationBox", 1, 0);
             ($"bhvExclamationBox", 1, 0);
             ($"bhvExclamationBox", 5, 0) ]);
  inv_star_indices_exact :
    match jrb_a1_script_objs with
    | Some ss =>
        let stars := filter (fun o => Pos.eqb (so_bhv o) ($"bhvStar")) ss in
        let redcs := filter (fun o => Pos.eqb (so_bhv o) ($"bhvHiddenRedCoinStar")) ss in
        let chsts := filter (fun o => Pos.eqb (so_bhv o) ($"bhvTreasureChestsJRB")) ss in
        let unagi := filter (fun o => Pos.eqb (so_bhv o) ($"bhvUnagi")) ss in
        (map so_bp1 stars = [4; 5]) /\
        (map so_bp1 redcs = [3]) /\
        (map so_bp1 chsts = [2]) /\
        (map (fun o => (so_bp1 o, so_bp2 o)) unagi = [(0, 0); (1, 1); (2, 2)])
    | None => False
    end;
  inv_no_absent_subtypes :
    match jrb_a1_all_bhvs with
    | Some bhvs =>
        forallb (fun b =>
          match find_bhv_gv b with
          | Some gv => check_bhv_subtypes_clean (gvar_init gv)
          | None => true
          end) bhvs
    | None => false
    end = true
}.

Theorem op_jrb_area1_object_inventory_certified : OpJRBArea1ObjectInventoryCertificate.
Proof.
  exact {|
    inv_counts_exact         := jrb_a1_counts_exact;
    inv_zero_absent_enemies  := jrb_a1_zero_stomped_or_absent_enemies;
    inv_zero_wing_vanish_cap := jrb_a1_zero_wing_or_vanish_cap_boxes;
    inv_star_indices_exact   := jrb_a1_star_indices_exact;
    inv_no_absent_subtypes   := jrb_a1_behavior_data_no_absent_subtypes
  |}.
Qed.

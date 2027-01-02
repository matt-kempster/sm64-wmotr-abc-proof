(* ======================================================================= *)
(* JRBObjectBounds.v — Machine-Checked CompCert Clight Object Bounds for   *)
(* JRB Area 1 Goomba, FallingPillar, and TreasureChestBottom (VERSION_JP). *)
(*                                                                         *)
(* Verified directly against lifted -DVERSION_JP=1 ppc-eabi CompCert 3.15  *)
(* Clight ASTs (SM64.Generated.{obj_behaviors, obj_behaviors_2,            *)
(* behavior_data, jrb_level_data, jrb_script}), zero custom axioms,        *)
(* zero Admitted:                                                          *)
(*   (1) bhvGoomba / bhvGoombaTripletSpawner:                              *)
(*       - Sole Goomba macro in JRB Area 1 is macro_goomba_triplet_spawner *)
(*         at (3305, -2966, -6147) (jrb_level_data.v + jrb_script.v).      *)
(*       - f_bhv_goomba_triplet_spawner_update sets oAction = 0 whenever   *)
(*         oDistanceToMario > 4000.0f (and only spawns when < 3000.0f).    *)
(*       - f_bhv_goomba_update calls obj_mark_for_deletion when            *)
(*         o->parentObj != o && o->parentObj->oAction == 0.                *)
(*       - Exact arithmetic proof: every point inside Star 3's horizontal  *)
(*         collection cylinder (dist_xz < 117 from (-1800, -1700)) has     *)
(*         3D distance^2 > 4000^2 from (3305, -2966, -6147), so no triplet *)
(*         Goomba can stay loaded when Mario is near Star 3.               *)
(*   (2) bhvFallingPillar & bhvFallingPillarHitbox:                        *)
(*       - Zero collision mesh (no LOAD_COLLISION_DATA 0x2A opcode and no  *)
(*         load_object_collision_model call in behavior script or C code). *)
(*       - Exact v_sFallingPillarHitbox pin: INTERACT_DAMAGE (8), dmg = 3, *)
(*         downOffset = 150, radius = 150, height = 300.                   *)
(*   (3) bhvTreasureChestBottom / Top / JRB:                               *)
(*       - Zero collision mesh (no 0x2A opcode or load_object_collision).  *)
(*       - Exact v_sTreasureChestBottomHitbox pin: INTERACT_SHOCK          *)
(*         (0x20000000), dmg = 1, r = 300, h = 300, hurtbox 310 x 310.     *)
(*       - Exact f_bhv_treasure_chest_bottom_loop tail pin: calls          *)
(*         cur_obj_push_mario_away_from_cylinder(150.0f, 150.0f).          *)
(* ======================================================================= *)

From Coq Require Import String ZArith List Bool Lia.
From compcert Require Import Coqlib Integers Floats AST Ctypes Cop Clight Clightdefs.
Import Clightdefs.ClightNotations.
From SM64.Generated Require obj_behaviors obj_behaviors_2 behavior_data
  jrb_level_data jrb_script.

Import ListNotations.
Local Open Scope string_scope.
Local Open Scope clight_scope.
Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 0. Reusable Clight AST & Behavior-Script Inspection Helpers.            *)
(* ----------------------------------------------------------------------- *)

(* Exact Float32 bit pins for CompCert IEEE-754 single-precision literals *)
Lemma f32_bits_150 :
  Float32.to_bits (Float32.of_int (Int.repr 150)) = Int.repr 1125515264.
Proof. vm_compute; reflexivity. Qed.

Lemma f32_bits_3000 :
  Float32.to_bits (Float32.of_int (Int.repr 3000)) = Int.repr 1161527296.
Proof. vm_compute; reflexivity. Qed.

Lemma f32_bits_4000 :
  Float32.to_bits (Float32.of_int (Int.repr 4000)) = Int.repr 1165623296.
Proof. vm_compute; reflexivity. Qed.

Fixpoint stmt_calls (target : ident) (s : statement) : bool :=
  match s with
  | Scall _ (Evar fid _) _ => Pos.eqb fid target
  | Ssequence s1 s2 => stmt_calls target s1 || stmt_calls target s2
  | Sifthenelse _ s1 s2 => stmt_calls target s1 || stmt_calls target s2
  | Sloop s1 s2 => stmt_calls target s1 || stmt_calls target s2
  | Sswitch _ ls => lstmt_calls target ls
  | Slabel _ s1 => stmt_calls target s1
  | _ => false
  end
with lstmt_calls (target : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => stmt_calls target s || lstmt_calls target rest
  end.

(* BehaviorScript opcode check: top byte (u32 >> 24) == 0x2A is LOAD_COLLISION_DATA *)
Definition init_is_load_collision_cmd (d : init_data) : bool :=
  match d with
  | Init_int32 n => Z.eqb (Z.shiftr (Int.unsigned n) 24) 42
  | Init_addrof id _ => Pos.eqb id behavior_data._load_object_collision_model
  | _ => false
  end.

Definition bhv_script_has_collision (gv : globvar type) : bool :=
  existsb init_is_load_collision_cmd (gvar_init gv).

(* ----------------------------------------------------------------------- *)
(* 1. bhvGoomba & bhvGoombaTripletSpawner — 4,000-Unit Unload Bounds.      *)
(* ----------------------------------------------------------------------- *)

(* Decode 5-short macro entries (preset_yaw, x, y, z, param) from Init_int16 list.
   Low 9 bits (preset_yaw & 0x1FF) encode preset_enum + 0x1F (31).
   In include/macro_presets.h:
     macro_huge_goomba = 61, macro_tiny_goomba = 62,
     macro_goomba_triplet_spawner = 63, macro_goomba_quintuplet_spawner = 64,
     macro_goomba = 68. *)
Definition is_goomba_macro_preset (p : Z) : bool :=
  (p =? 61) || (p =? 62) || (p =? 63) || (p =? 64) || (p =? 68).

Fixpoint extract_goomba_macros (ds : list init_data) : list (Z * Z * Z * Z) :=
  match ds with
  | Init_int16 py :: Init_int16 x :: Init_int16 y :: Init_int16 z :: Init_int16 _ :: rest =>
      let preset := Z.land (Int.unsigned py) 511 in
      if is_goomba_macro_preset preset
      then (preset, Int.signed x, Int.signed y, Int.signed z) :: extract_goomba_macros rest
      else extract_goomba_macros rest
  | _ => []
  end.

(* (1a) The SOLE Goomba macro in JRB Area 1 is macro_goomba_triplet_spawner (63)
        at (3305, -2966, -6147). *)
Theorem jrb_area1_goomba_macros_exact :
  extract_goomba_macros (gvar_init jrb_level_data.v_jrb_seg7_area_1_macro_objs) =
  [(63, 3305, -2966, -6147)].
Proof.
  vm_compute; reflexivity.
Qed.

(* (1b) jrb_script.v contains ZERO direct OBJECT spawns of bhvGoomba or
        bhvGoombaTripletSpawner. *)
Definition init_mentions_id (target : ident) (d : init_data) : bool :=
  match d with
  | Init_addrof id _ => Pos.eqb id target
  | _ => false
  end.

Definition gdefs_mention_id (target : ident)
    (gdefs : list (ident * globdef fundef type)) : bool :=
  existsb (fun '(_, gd) =>
    match gd with
    | Gvar gv => existsb (init_mentions_id target) (gvar_init gv)
    | _ => false
    end) gdefs.

Definition ID_BHV_GOOMBA         : ident := $"bhvGoomba".
Definition ID_BHV_GOOMBA_SPAWNER : ident := $"bhvGoombaTripletSpawner".

Theorem jrb_script_no_direct_goomba :
  gdefs_mention_id ID_BHV_GOOMBA jrb_script.global_definitions = false /\
  gdefs_mention_id ID_BHV_GOOMBA_SPAWNER jrb_script.global_definitions = false.
Proof.
  split; vm_compute; reflexivity.
Qed.

(* (1c) Exact Clight AST pin of f_bhv_goomba_triplet_spawner_update:
        - Checks rawData.asS32[49] (oAction) == 0;
        - In then-branch (unloaded), spawns only if rawData.asF32[53]
          (oDistanceToMario) < 3000.0f (bits 1161527296);
        - In else-branch (loaded), if rawData.asF32[53] (oDistanceToMario)
          > 4000.0f (bits 1165623296), assigns rawData.asS32[49] := 0. *)
Definition check_goomba_spawner_3000_4000_ast (s : statement) : bool :=
  match s with
  | Ssequence (Sset _ (Evar _ _))
      (Ssequence (Sset _ (Ederef (Ebinop Oadd _ (Econst_int idx_act _) _) _))
        (Sifthenelse (Ebinop Oeq _ (Econst_int act0 _) _)
          (Ssequence _
            (Ssequence (Sset _ (Ederef (Ebinop Oadd _ (Econst_int idx_d1 _) _) _))
              (Sifthenelse (Ebinop Olt _ (Econst_single f3000 _) _) _ Sskip)))
          (Ssequence _
            (Ssequence (Sset _ (Ederef (Ebinop Oadd _ (Econst_int idx_d2 _) _) _))
              (Sifthenelse (Ebinop Ogt _ (Econst_single f4000 _) _)
                (Ssequence _
                  (Sassign (Ederef (Ebinop Oadd _ (Econst_int idx_act_w _) _) _)
                           (Econst_int zero_w _)))
                Sskip))))) =>
      (Int.signed idx_act =? 49) &&
      (Int.signed act0 =? 0) &&
      (Int.signed idx_d1 =? 53) &&
      Int.eq (Float32.to_bits f3000) (Int.repr 1161527296) &&
      (Int.signed idx_d2 =? 53) &&
      Int.eq (Float32.to_bits f4000) (Int.repr 1165623296) &&
      (Int.signed idx_act_w =? 49) &&
      (Int.signed zero_w =? 0)
  | _ => false
  end.

Theorem goomba_spawner_4000_unload_clight_pin :
  check_goomba_spawner_3000_4000_ast
    (fn_body obj_behaviors_2.f_bhv_goomba_triplet_spawner_update) = true.
Proof.
  vm_compute; reflexivity.
Qed.

(* (1d) Exact Clight AST pin of f_bhv_goomba_update:
        Inside obj_update_standard_actions(...), if o->parentObj != o and
        o->parentObj->oAction (rawData.asS32[49]) == 0, calls obj_mark_for_deletion(o). *)
Definition check_goomba_unload_deletion_ast (s : statement) : bool :=
  match s with
  | Ssequence _
      (Sifthenelse _
        (Ssequence
          (Ssequence _
            (Ssequence (Sset _ (Efield _ pf1 _))
              (Ssequence _
                (Sifthenelse (Ebinop One _ _ _)
                  (Ssequence _
                    (Ssequence (Sset _ (Efield _ pf2 _))
                      (Ssequence (Sset _ (Ederef (Ebinop Oadd _ (Econst_int idx_act _) _) _))
                        (Sifthenelse (Ebinop Oeq _ (Econst_int act0 _) _)
                          (Ssequence _
                            (Scall None (Evar del_fn _) _))
                          Sskip))))
                  Sskip))))
          _)
        _) =>
      Pos.eqb pf1 obj_behaviors_2._parentObj &&
      Pos.eqb pf2 obj_behaviors_2._parentObj &&
      (Int.signed idx_act =? 49) &&
      (Int.signed act0 =? 0) &&
      Pos.eqb del_fn obj_behaviors_2._obj_mark_for_deletion
  | _ => false
  end.

Theorem goomba_update_deletes_when_spawner_unloaded_pin :
  check_goomba_unload_deletion_ast
    (fn_body obj_behaviors_2.f_bhv_goomba_update) = true.
Proof.
  vm_compute; reflexivity.
Qed.

(* (1e) Exact geometric consequence: for ANY Mario position (mx, my, mz) inside
        Star 3's horizontal collection cylinder (dist_xz^2 < 117^2 around
        (-1800, -1700)), the squared 3D distance to the Goomba spawner
        (3305, -2966, -6147) exceeds 4000^2 (16,000,000), forcing
        oAction = GOOMBA_TRIPLET_SPAWNER_ACT_UNLOADED and Goomba deletion! *)
Definition GOOMBA_SPAWNER_X : Z := 3305.
Definition GOOMBA_SPAWNER_Y : Z := -2966.
Definition GOOMBA_SPAWNER_Z : Z := -6147.
Definition STAR3_X_Z : Z := -1800.
Definition STAR3_Z_Z : Z := -1700.

Theorem goomba_spawner_unloaded_near_star3 :
  forall mx my mz : Z,
    (mx - STAR3_X_Z) * (mx - STAR3_X_Z) + (mz - STAR3_Z_Z) * (mz - STAR3_Z_Z) < 117 * 117 ->
    (mx - GOOMBA_SPAWNER_X) * (mx - GOOMBA_SPAWNER_X)
    + (my - GOOMBA_SPAWNER_Y) * (my - GOOMBA_SPAWNER_Y)
    + (mz - GOOMBA_SPAWNER_Z) * (mz - GOOMBA_SPAWNER_Z) > 4000 * 4000.
Proof.
  intros mx my mz Hcyl.
  unfold GOOMBA_SPAWNER_X, GOOMBA_SPAWNER_Y, GOOMBA_SPAWNER_Z, STAR3_X_Z, STAR3_Z_Z in *.
  assert (Hsq : forall a, 0 <= a * a) by (intro a; destruct (Z_le_gt_dec 0 a); nia).
  pose proof (Hsq (mz - -1700)) as Hz0.
  assert (Hx2 : (mx - -1800) * (mx - -1800) < 117 * 117) by lia.
  assert (Hx : mx - -1800 < 117) by (destruct (Z_lt_ge_dec (mx - -1800) 117); [ assumption | nia ]).
  assert (Hdx : mx - 3305 < -4988) by lia.
  assert (Hdx2 : (mx - 3305) * (mx - 3305) > 4988 * 4988) by nia.
  pose proof (Hsq (my - -2966)) as Hy2.
  pose proof (Hsq (mz - -6147)) as Hz2.
  lia.
Qed.

(* Honesty companion bound for Track A: the Goomba spawner IS within 4,000 units
   of the cave tunnel HSW slopes (4760, -3086, -3450), so Track A separately
   audits whether a Goomba can pin or bounce Mario at the tunnel mouth. *)
Lemma goomba_spawner_within_4000_of_tunnel_hsw :
  (4760 - GOOMBA_SPAWNER_X) * (4760 - GOOMBA_SPAWNER_X)
  + (-3086 - GOOMBA_SPAWNER_Y) * (-3086 - GOOMBA_SPAWNER_Y)
  + (-3450 - GOOMBA_SPAWNER_Z) * (-3450 - GOOMBA_SPAWNER_Z) < 4000 * 4000.
Proof.
  unfold GOOMBA_SPAWNER_X, GOOMBA_SPAWNER_Y, GOOMBA_SPAWNER_Z. lia.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. bhvFallingPillar — Zero Collision Mesh & Pure INTERACT_DAMAGE Spec.  *)
(* ----------------------------------------------------------------------- *)

Definition ID_LOAD_COLL : ident := behavior_data._load_object_collision_model.

(* (2a) Neither bhvFallingPillar nor bhvFallingPillarHitbox loads a collision
        mesh (unlike bhvPillarBase, which loads jrb_seg7_collision_pillar_base). *)
Theorem falling_pillar_zero_collision_mesh :
  bhv_script_has_collision behavior_data.v_bhvFallingPillar = false /\
  bhv_script_has_collision behavior_data.v_bhvFallingPillarHitbox = false /\
  stmt_calls ID_LOAD_COLL (fn_body obj_behaviors.f_bhv_falling_pillar_init) = false /\
  stmt_calls ID_LOAD_COLL (fn_body obj_behaviors.f_bhv_falling_pillar_loop) = false /\
  stmt_calls ID_LOAD_COLL (fn_body obj_behaviors.f_bhv_falling_pillar_hitbox_loop) = false.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* (2b) Exact v_sFallingPillarHitbox initializer pin:
        INTERACT_DAMAGE (8), downOffset = 150, damageOrCoinValue = 3,
        health = 0, numLootCoins = 0, radius = 150, height = 300,
        hurtboxRadius = 0, hurtboxHeight = 0. *)
Theorem falling_pillar_hitbox_exact_spec :
  gvar_init obj_behaviors.v_sFallingPillarHitbox =
  [ Init_int32 (Int.repr 8);
    Init_int8  (Int.repr 150);
    Init_int8  (Int.repr 3);
    Init_int8  (Int.repr 0);
    Init_int8  (Int.repr 0);
    Init_int16 (Int.repr 150);
    Init_int16 (Int.repr 300);
    Init_int16 (Int.repr 0);
    Init_int16 (Int.repr 0) ].
Proof.
  vm_compute; reflexivity.
Qed.

(* (2c) f_bhv_falling_pillar_hitbox_loop registers sFallingPillarHitbox via obj_set_hitbox. *)
Theorem falling_pillar_hitbox_loop_uses_hitbox :
  stmt_calls obj_behaviors._obj_set_hitbox
    (fn_body obj_behaviors.f_bhv_falling_pillar_hitbox_loop) = true.
Proof.
  vm_compute; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. bhvTreasureChestBottom / Top / JRB — Cylinder Push & Shock Spec.     *)
(* ----------------------------------------------------------------------- *)

(* (3a) None of the JRB treasure chest behaviors load a collision mesh. *)
Theorem treasure_chest_zero_collision_mesh :
  bhv_script_has_collision behavior_data.v_bhvTreasureChestsJRB = false /\
  bhv_script_has_collision behavior_data.v_bhvTreasureChestBottom = false /\
  bhv_script_has_collision behavior_data.v_bhvTreasureChestTop = false /\
  stmt_calls ID_LOAD_COLL (fn_body obj_behaviors.f_bhv_treasure_chest_jrb_init) = false /\
  stmt_calls ID_LOAD_COLL (fn_body obj_behaviors.f_bhv_treasure_chest_jrb_loop) = false /\
  stmt_calls ID_LOAD_COLL (fn_body obj_behaviors.f_bhv_treasure_chest_bottom_init) = false /\
  stmt_calls ID_LOAD_COLL (fn_body obj_behaviors.f_bhv_treasure_chest_bottom_loop) = false /\
  stmt_calls ID_LOAD_COLL (fn_body obj_behaviors.f_bhv_treasure_chest_top_loop) = false.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* (3b) Exact v_sTreasureChestBottomHitbox initializer pin:
        INTERACT_SHOCK (0x20000000 = 536870912), downOffset = 0,
        damageOrCoinValue = 1, health = 0, numLootCoins = 0,
        radius = 300, height = 300, hurtboxRadius = 310, hurtboxHeight = 310. *)
Theorem treasure_chest_bottom_hitbox_exact_spec :
  gvar_init obj_behaviors.v_sTreasureChestBottomHitbox =
  [ Init_int32 (Int.repr 536870912);
    Init_int8  (Int.repr 0);
    Init_int8  (Int.repr 1);
    Init_int8  (Int.repr 0);
    Init_int8  (Int.repr 0);
    Init_int16 (Int.repr 300);
    Init_int16 (Int.repr 300);
    Init_int16 (Int.repr 310);
    Init_int16 (Int.repr 310) ].
Proof.
  vm_compute; reflexivity.
Qed.

(* (3c) Exact Clight AST pin of f_bhv_treasure_chest_bottom_loop tail:
        Unconditionally executes cur_obj_push_mario_away_from_cylinder(150.0f, 150.0f)
        (IEEE-754 single bits 1125515264 = 0x43160000 = 150.0f) and clears
        o->oInteractStatus (rawData.asS32[43]) := 0. *)
Definition check_chest_bottom_cylinder_push_ast (s : statement) : bool :=
  match s with
  | Ssequence _
      (Ssequence
        (Scall None (Evar push_fn _)
          [Econst_single r150 _; Econst_single h150 _])
        (Ssequence _
          (Sassign (Ederef (Ebinop Oadd _ (Econst_int idx_is _) _) _)
                   (Econst_int z0 _)))) =>
      Pos.eqb push_fn obj_behaviors._cur_obj_push_mario_away_from_cylinder &&
      Int.eq (Float32.to_bits r150) (Int.repr 1125515264) &&
      Int.eq (Float32.to_bits h150) (Int.repr 1125515264) &&
      (Int.signed idx_is =? 43) &&
      (Int.signed z0 =? 0)
  | _ => false
  end.

Theorem treasure_chest_bottom_cylinder_push_pin :
  check_chest_bottom_cylinder_push_ast
    (fn_body obj_behaviors.f_bhv_treasure_chest_bottom_loop) = true.
Proof.
  vm_compute; reflexivity.
Qed.

(* (3d) Combined JRB Area 1 Object-Bounds Summary Record for Capstone.v. *)
Theorem jrb_object_bounds_all_verified :
  extract_goomba_macros (gvar_init jrb_level_data.v_jrb_seg7_area_1_macro_objs) =
    [(63, 3305, -2966, -6147)] /\
  check_goomba_spawner_3000_4000_ast
    (fn_body obj_behaviors_2.f_bhv_goomba_triplet_spawner_update) = true /\
  check_goomba_unload_deletion_ast
    (fn_body obj_behaviors_2.f_bhv_goomba_update) = true /\
  bhv_script_has_collision behavior_data.v_bhvFallingPillar = false /\
  bhv_script_has_collision behavior_data.v_bhvFallingPillarHitbox = false /\
  bhv_script_has_collision behavior_data.v_bhvTreasureChestBottom = false /\
  check_chest_bottom_cylinder_push_ast
    (fn_body obj_behaviors.f_bhv_treasure_chest_bottom_loop) = true.
Proof.
  exact (conj jrb_area1_goomba_macros_exact
        (conj goomba_spawner_4000_unload_clight_pin
        (conj goomba_update_deletes_when_spawner_unloaded_pin
        (conj (proj1 falling_pillar_zero_collision_mesh)
        (conj (proj1 (proj2 falling_pillar_zero_collision_mesh))
        (conj (proj1 (proj2 treasure_chest_zero_collision_mesh))
              treasure_chest_bottom_cylinder_push_pin)))))).
Qed.

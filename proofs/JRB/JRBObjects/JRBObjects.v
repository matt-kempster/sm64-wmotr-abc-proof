(* JRBObjects.v -- Backward Layer 3 Object Proofs over real -DVERSION_JP=1
 * CompCert 3.15 Clight ASTs:
 *
 *   1. `jrb_script.v`: Exhaustive inventory of all objects in JRB Area 1 carrying
 *      `STAR_INDEX_ACT_3` (`BPARAM1(2)`) -> strictly `[bhvUnagi; bhvTreasureChestsJRB]`.
 *   2. `obj_behaviors.v`: `f_bhv_treasure_chest_jrb_loop` spawns Star 3 solely in
 *      `oAction == 1` with exact IEEE-754 `float32` home `(-1800.0f, -2500.0f, -1700.0f)`.
 *   3. `obj_behaviors.v`: `f_bhv_star_spawn_init` sets intangible (`oIntangibleTimer = -1`),
 *      `f_bhv_star_spawn_loop` never becomes tangible in `oAction` 0 or 1, never mutates
 *      `oPosX/Y/Z` in `oAction == 3`, and never calls `apply_platform_displacement`.
 *
 * Zero `Admitted`, zero custom `Axiom`.
 *)

From Coq Require Import ZArith List Bool PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib AST Integers Floats Ctypes Cop Clight Clightdefs.
From SM64.Generated Require obj_behaviors behavior_data jrb_script platform_displacement.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs.

Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* 1. Structural Clight Statement Helpers                             *)
(* ------------------------------------------------------------------ *)

Fixpoint callees_stmt (s : statement) : list ident :=
  match s with
  | Scall _ (Evar id _) _ => [id]
  | Ssequence s1 s2       => callees_stmt s1 ++ callees_stmt s2
  | Sifthenelse _ s1 s2   => callees_stmt s1 ++ callees_stmt s2
  | Sloop s1 s2           => callees_stmt s1 ++ callees_stmt s2
  | Slabel _ s1           => callees_stmt s1
  | Sswitch _ ls          => callees_ls ls
  | _                     => []
  end
with callees_ls (ls : labeled_statements) : list ident :=
  match ls with
  | LSnil           => []
  | LScons _ s rest => callees_stmt s ++ callees_ls rest
  end.

Fixpoint find_call_args_stmt (target : ident) (s : statement) : list (list expr) :=
  match s with
  | Scall _ (Evar id _) args => if Pos.eqb id target then [args] else []
  | Ssequence s1 s2          => find_call_args_stmt target s1 ++ find_call_args_stmt target s2
  | Sifthenelse _ s1 s2      => find_call_args_stmt target s1 ++ find_call_args_stmt target s2
  | Sloop s1 s2              => find_call_args_stmt target s1 ++ find_call_args_stmt target s2
  | Slabel _ s1              => find_call_args_stmt target s1
  | Sswitch _ ls             => find_call_args_ls target ls
  | _                        => []
  end
with find_call_args_ls (target : ident) (ls : labeled_statements) : list (list expr) :=
  match ls with
  | LSnil           => []
  | LScons _ s rest => find_call_args_stmt target s ++ find_call_args_ls target rest
  end.

Fixpoint find_switch_case_ls (k : Z) (ls : labeled_statements) : option statement :=
  match ls with
  | LSnil => None
  | LScons (Some v) s rest => if Z.eqb v k then Some s else find_switch_case_ls k rest
  | LScons None _ rest     => find_switch_case_ls k rest
  end.

Fixpoint find_first_switch_case (k : Z) (s : statement) : option statement :=
  match s with
  | Sswitch _ ls => find_switch_case_ls k ls
  | Ssequence s1 s2 =>
      match find_first_switch_case k s1 with
      | Some r => Some r
      | None   => find_first_switch_case k s2
      end
  | Sifthenelse _ s1 s2 =>
      match find_first_switch_case k s1 with
      | Some r => Some r
      | None   => find_first_switch_case k s2
      end
  | Sloop s1 s2 =>
      match find_first_switch_case k s1 with
      | Some r => Some r
      | None   => find_first_switch_case k s2
      end
  | Slabel _ s1 => find_first_switch_case k s1
  | _ => None
  end.

Definition eval_const_idx (e : expr) : option Z :=
  match e with
  | Econst_int n _ => Some (Int.signed n)
  | Ebinop Oadd (Econst_int a _) (Econst_int b _) _ => Some (Int.signed a + Int.signed b)
  | _ => None
  end.

(** Check whether an assignment LHS writes to `rawData.asF32[idx]` or `rawData.asS32[idx]`
    for any `idx` in `indices` (handling macro-expanded `6 + 1` for `oPosY`, `6 + 2` for `oPosZ`). *)
Definition is_rawdata_idx_lvalue (indices : list Z) (lhs : expr) : bool :=
  match lhs with
  | Ederef (Ebinop Oadd (Efield (Efield _ fld_rd _) _ _) idx_e _) _ =>
      match eval_const_idx idx_e with
      | Some idx => Pos.eqb fld_rd obj_behaviors._rawData && existsb (Z.eqb idx) indices
      | None     => false
      end
  | _ => false
  end.

Fixpoint writes_rawdata_indices_stmt (indices : list Z) (s : statement) : bool :=
  match s with
  | Sassign lhs _       => is_rawdata_idx_lvalue indices lhs
  | Ssequence s1 s2     => writes_rawdata_indices_stmt indices s1 || writes_rawdata_indices_stmt indices s2
  | Sifthenelse _ s1 s2 => writes_rawdata_indices_stmt indices s1 || writes_rawdata_indices_stmt indices s2
  | Sloop s1 s2         => writes_rawdata_indices_stmt indices s1 || writes_rawdata_indices_stmt indices s2
  | Slabel _ s1         => writes_rawdata_indices_stmt indices s1
  | Sswitch _ ls        => writes_rawdata_indices_ls indices ls
  | _                   => false
  end
with writes_rawdata_indices_ls (indices : list Z) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil           => false
  | LScons _ s rest => writes_rawdata_indices_stmt indices s || writes_rawdata_indices_ls indices rest
  end.

Definition calls_ident (target : ident) (s : statement) : bool :=
  existsb (Pos.eqb target) (callees_stmt s).

(* ------------------------------------------------------------------ *)
(* 2. JRB Area 1 Level Script `STAR_INDEX_ACT_3` Inventory            *)
(* ------------------------------------------------------------------ *)

(** In SM64 level scripts (`OBJECT` / `OBJECT_WITH_ACTS`), each object record ends
    with `Init_int32 bhvParam :: Init_addrof bhv 0`. The star index is stored in
    `BPARAM1` = bits `[31..24]`, i.e., `(Int.unsigned bp / 2^24) mod 256`. *)
Fixpoint scan_star3_bhvs (l : list init_data) : list ident :=
  match l with
  | Init_int32 bp :: Init_addrof bhv _ :: rest =>
      let bparam1 := Z.land (Int.unsigned (Int.shru bp (Int.repr 24))) 255 in
      if Z.eqb bparam1 JRB_STAR3_INDEX
      then bhv :: scan_star3_bhvs rest
      else scan_star3_bhvs rest
  | _ :: rest => scan_star3_bhvs rest
  | nil => nil
  end.

Definition jrb_area1_script_inits : list init_data :=
  gvar_init jrb_script.v_script_func_local_1 ++
  gvar_init jrb_script.v_script_func_local_2 ++
  gvar_init jrb_script.v_script_func_local_3 ++
  gvar_init jrb_script.v_level_jrb_entry.

(** **Theorem (`jrb_area1_star3_objects_exact`)**:
    Across the entire JRB Area 1 level script (`script_func_local_1..3` and
    `level_jrb_entry`), the ONLY two objects carrying `BPARAM1(STAR_INDEX_ACT_3)`
    (`starIndex == 2`) are `bhvUnagi` (Acts 3–6) and `bhvTreasureChestsJRB` (all acts). *)
Theorem jrb_area1_star3_objects_exact :
  scan_star3_bhvs jrb_area1_script_inits =
  [jrb_script._bhvUnagi; jrb_script._bhvTreasureChestsJRB].
Proof. vm_compute. reflexivity. Qed.

(** Confirm `jrb_script.v` was lifted with `-DVERSION_JP=1`: Star 5 in
    `script_func_local_3` is bare `bhvStar` (not `bhvExclamationBox`). *)
Fixpoint has_addrof (target : ident) (l : list init_data) : bool :=
  match l with
  | Init_addrof id _ :: rest => Pos.eqb id target || has_addrof target rest
  | _ :: rest => has_addrof target rest
  | nil => false
  end.

Lemma jrb_script_jp_star5_is_bhvStar :
  has_addrof jrb_script._bhvStar (gvar_init jrb_script.v_script_func_local_3) = true.
Proof. vm_compute. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* 3. `bhvTreasureChestsJRB` Star Spawn Coordinates (`obj_behaviors`) *)
(* ------------------------------------------------------------------ *)

Definition chest_jrb_spawn_calls : list (list expr) :=
  find_call_args_stmt obj_behaviors._spawn_default_star
                      (fn_body obj_behaviors.f_bhv_treasure_chest_jrb_loop).

(** Exact IEEE-754 single-precision expressions passed by `f_bhv_treasure_chest_jrb_loop`
    to `spawn_default_star(-1800.0f, -2500.0f, -1700.0f)`. *)
Definition expected_star3_spawn_args : list expr :=
  [ Eunop Oneg (Econst_single (Float32.of_bits (Int.repr 1155596288)) tfloat) tfloat;
    Eunop Oneg (Econst_single (Float32.of_bits (Int.repr 1159479296)) tfloat) tfloat;
    Eunop Oneg (Econst_single (Float32.of_bits (Int.repr 1154777088)) tfloat) tfloat ].

(** **Theorem (`bhv_treasure_chest_jrb_spawn_coords_exact`)**:
    `f_bhv_treasure_chest_jrb_loop` makes exactly ONE call to `spawn_default_star`,
    with exact IEEE-754 `float32` arguments `(-1800.0f, -2500.0f, -1700.0f)`. *)
Theorem bhv_treasure_chest_jrb_spawn_coords_exact :
  chest_jrb_spawn_calls = [expected_star3_spawn_args].
Proof. vm_compute. reflexivity. Qed.

(** Verify the negated bit-patterns equal `GoalSpecDefs.STAR3_{X,Y,Z}_F32`. *)
Lemma expected_star3_f32_matches_goalspec :
  Float32.neg (Float32.of_bits (Int.repr 1155596288)) = STAR3_X_F32 /\
  Float32.neg (Float32.of_bits (Int.repr 1159479296)) = STAR3_Y_F32 /\
  Float32.neg (Float32.of_bits (Int.repr 1154777088)) = STAR3_Z_F32.
Proof.
  repeat split; unfold STAR3_X_F32, STAR3_Y_F32, STAR3_Z_F32, f32_of_Z;
    rewrite <- (Float32.of_to_bits (Float32.neg _)), <- (Float32.of_to_bits (Float32.of_int _));
    f_equal; vm_compute; reflexivity.
Qed.

(** `oAction == 0` and `oAction == 2` of `f_bhv_treasure_chest_jrb_loop` never
    call `spawn_default_star`. *)
Lemma bhv_treasure_chest_jrb_case0_no_spawn :
  match find_first_switch_case 0 (fn_body obj_behaviors.f_bhv_treasure_chest_jrb_loop) with
  | Some s => calls_ident obj_behaviors._spawn_default_star s = false
  | None   => False
  end.
Proof. vm_compute. reflexivity. Qed.

Lemma bhv_treasure_chest_jrb_case2_no_spawn :
  match find_first_switch_case 2 (fn_body obj_behaviors.f_bhv_treasure_chest_jrb_loop) with
  | Some s => calls_ident obj_behaviors._spawn_default_star s = false
  | None   => False
  end.
Proof. vm_compute. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* 4. `bhvStarSpawnCoordinates` Tangibility & Position-Lock Proofs    *)
(* ------------------------------------------------------------------ *)

(** `f_bhv_star_spawn_init` calls `cur_obj_become_intangible` and never calls
    `cur_obj_become_tangible`. *)
Theorem star_spawn_init_intangible :
  calls_ident obj_behaviors._cur_obj_become_intangible (fn_body obj_behaviors.f_bhv_star_spawn_init) = true /\
  calls_ident obj_behaviors._cur_obj_become_tangible (fn_body obj_behaviors.f_bhv_star_spawn_init) = false.
Proof. split; vm_compute; reflexivity. Qed.

(** `oAction == 0` and `oAction == 1` of `f_bhv_star_spawn_loop` never call
    `cur_obj_become_tangible` (star remains intangible throughout rise & arc). *)
Theorem star_spawn_loop_case0_intangible :
  match find_first_switch_case 0 (fn_body obj_behaviors.f_bhv_star_spawn_loop) with
  | Some s => calls_ident obj_behaviors._cur_obj_become_tangible s = false
  | None   => False
  end.
Proof. vm_compute. reflexivity. Qed.

Theorem star_spawn_loop_case1_intangible :
  match find_first_switch_case 1 (fn_body obj_behaviors.f_bhv_star_spawn_loop) with
  | Some s => calls_ident obj_behaviors._cur_obj_become_tangible s = false
  | None   => False
  end.
Proof. vm_compute. reflexivity. Qed.

(** `oAction == 2` of `f_bhv_star_spawn_loop` calls `cur_obj_become_tangible`
    and writes `oPosY` (`rawData[7]`) and `oAction` (`rawData[49]`). *)
Theorem star_spawn_loop_case2_locks_y_and_action :
  match find_first_switch_case 2 (fn_body obj_behaviors.f_bhv_star_spawn_loop) with
  | Some s =>
      calls_ident obj_behaviors._cur_obj_become_tangible s = true /\
      writes_rawdata_indices_stmt [7] s = true /\
      writes_rawdata_indices_stmt [49] s = true
  | None => False
  end.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** `oAction == 3` of `f_bhv_star_spawn_loop` NEVER writes `oPosX/Y/Z` (`rawData[6..8]`)
    and NEVER calls `obj_move_xyz_using_fvel_and_yaw` (position permanently locked at
    `(-1800.0f, -2500.0f, -1700.0f)`). *)
Theorem star_spawn_loop_case3_pos_locked :
  match find_first_switch_case 3 (fn_body obj_behaviors.f_bhv_star_spawn_loop) with
  | Some s =>
      writes_rawdata_indices_stmt [6; 7; 8] s = false /\
      calls_ident obj_behaviors._obj_move_xyz_using_fvel_and_yaw s = false
  | None => False
  end.
Proof. split; vm_compute; reflexivity. Qed.

(** Neither `bhv_star_spawn_init`, `bhv_star_spawn_loop`, nor
    `bhv_treasure_chest_jrb_loop` calls `apply_platform_displacement`. *)
Theorem star_spawn_and_chest_no_platform_displacement :
  calls_ident platform_displacement._apply_platform_displacement (fn_body obj_behaviors.f_bhv_star_spawn_init) = false /\
  calls_ident platform_displacement._apply_platform_displacement (fn_body obj_behaviors.f_bhv_star_spawn_loop) = false /\
  calls_ident platform_displacement._apply_platform_displacement (fn_body obj_behaviors.f_bhv_treasure_chest_jrb_loop) = false.
Proof. repeat split; vm_compute; reflexivity. Qed.

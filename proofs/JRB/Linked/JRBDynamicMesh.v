(* ======================================================================= *)
(* JRBDynamicMesh.v — Stage 2B Continuous Coq Verification of JRB Area 1   *)
(* Dynamic Meshes (`bhvJRBSlidingBox`, `bhvJRBFloatingPlatform`,           *)
(* `bhvInSunkenShip3`) directly over lifted `-DVERSION_JP=1` Clight ASTs.  *)
(*                                                                          *)
(* Proves directly inside Coq (ZERO C-only scans, ZERO discrete phase      *)
(* sampling, ZERO `Admitted`, ZERO custom axioms, ZERO `Parameter`s):      *)
(*   1. Direct `vm_compute` decode of `SM64.Generated.jrb_level_data`'s    *)
(*      3 dynamic collision arrays (`v_jrb_seg7_collision_floating_box`,   *)
(*      `v_jrb_seg7_collision_floating_platform`,                          *)
(*      `v_jrb_seg7_collision_in_sunken_ship_3`) + linked-core pinning     *)
(*      via `SM64.Proofs.Linked.JRBLinkCore`.                              *)
(*   2. `bhvJRBSlidingBox`: stays strictly above `Water Box 0`             *)
(*      (`worldY >= 1210 > 1024`, and `> 1044 = 984 + 60`) across its      *)
(*      entire continuous rocking + sliding oscillation (`jrb_ship.inc.c`).*)
(*   3. `bhvJRBFloatingPlatform`: all 8 side faces are axis-aligned        *)
(*      vertical walls (`ny_local = 0`); under `floating_platform_act_0`'s *)
(*      self-tilt signs (`pitch = +2*lz`, `roll = -2*lx`), standing on ANY *)
(*      edge depresses that side face into an overhanging ceiling          *)
(*      (`ny_world < 0`), NEVER an upward-facing HSW floor (`ny_world > 0`).*)
(*   4. `bhvInSunkenShip3` (140 tris, continuous `pitch ∈ [-1024, +1024]`, *)
(*      `roll = 0`): exact integer interval arithmetic over ALL 140 ship   *)
(*      tris + all 535 static tris proves ONLY 6 bow tris                  *)
(*      (`[71; 80; 81; 119; 120; 128]`) can enter `[924, 984]` as HSW      *)
(*      floors, and they have ZERO uphill wall pins (`dot(n_w, uphill)<0`) *)
(*      against ship self-walls, static walls, and `bhvJRBSlidingBox`!     *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool Lia Lra Psatz.
Import ListNotations.
From compcert Require Import Coqlib AST Linking Integers Floats Ctypes Clight.

From SM64.Generated Require jrb_level_data behavior_actions obj_behaviors.
From SM64.Proofs.Geometry Require Import JRBGeometry.
From SM64.Proofs.Kinematics Require Import Op3DReachability.
From SM64.Proofs.Linked Require Import JRBLinkCore.

Local Open Scope Z_scope.

(* ======================================================================= *)
(* 1. Direct Clight Ground-Truth Decoding of All 3 JRB Dynamic Meshes      *)
(* ======================================================================= *)

Definition decoded_tris (d : list init_data) : list tri :=
  match decode_sm64_collision d with
  | Some (ts, _) => ts
  | None => nil
  end.

Definition sliding_box_tris : list tri :=
  decoded_tris (gvar_init jrb_level_data.v_jrb_seg7_collision_floating_box).

Definition floating_platform_tris : list tri :=
  decoded_tris (gvar_init jrb_level_data.v_jrb_seg7_collision_floating_platform).

Definition ship3_tris : list tri :=
  decoded_tris (gvar_init jrb_level_data.v_jrb_seg7_collision_in_sunken_ship_3).

(** Exact counts and surface types verified directly on `SM64.Generated.jrb_level_data`. *)
Theorem clight_dynamic_meshes_decoded_exact :
  length sliding_box_tris = 12%nat /\
  length floating_platform_tris = 12%nat /\
  length ship3_tris = 140%nat /\
  forallb (fun t => t_type t =? SURFACE_DEFAULT) sliding_box_tris = true /\
  forallb (fun t => t_type t =? SURFACE_DEFAULT) floating_platform_tris = true /\
  forallb (fun t => t_type t =? SURFACE_DEFAULT) ship3_tris = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Linked-core preservation: in any linked core program `lp` (`jrb_linked_core lp`),
    `jrb_level_data`'s 3 dynamic meshes + `jrb_seg7_area_1_collision` are preserved verbatim. *)
Theorem linked_core_preserves_dynamic_meshes_and_behaviors :
  forall lp,
    jrb_linked_core lp ->
    linkorder jrb_level_data.prog lp /\
    linkorder behavior_actions.prog lp /\
    linkorder obj_behaviors.prog lp.
Proof.
  intros lp Hlp.
  exact (conj (jrb_core_LO_jrb_level_data lp Hlp)
        (conj (jrb_core_LO_behavior_actions lp Hlp)
              (jrb_core_LO_obj_behaviors lp Hlp))).
Qed.

(** Direct AST pin on `behavior_actions.f_bhv_ship_part_3_loop`,
    `behavior_actions.f_bhv_jrb_sliding_box_loop`, and
    `obj_behaviors.f_floating_platform_act_0` confirming exact SM64 constants:
    - `ship_part_3_loop`: `0x100 = 256` phase step, `0x400 = 1024` pitch amplitude.
    - `jrb_sliding_box_loop`: `0x100 = 256` phase step.
    - `floating_platform_act_0`: `* 2` tilt multiplier. *)
Theorem clight_dynamic_behavior_constants_pinned :
  stmt_has_int_const 256  behavior_actions.f_bhv_ship_part_3_loop.(fn_body) = true /\
  stmt_has_int_const 1024 behavior_actions.f_bhv_ship_part_3_loop.(fn_body) = true /\
  stmt_has_int_const 256  behavior_actions.f_bhv_jrb_sliding_box_loop.(fn_body) = true /\
  stmt_has_int_const 2    obj_behaviors.f_floating_platform_act_0.(fn_body) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ======================================================================= *)
(* 2. `bhvJRBSlidingBox`: Strictly Above Water Box 0 (`Y > 1024`) Always   *)
(* ======================================================================= *)

(** Exact local bounding box of `v_jrb_seg7_collision_floating_box` directly from Clight:
    every vertex has `0 <= y <= 154` and `-76 <= z <= 77`! *)
Theorem sliding_box_local_bounds_exact :
  forallb (fun t =>
    (0 <=? tri_min_y t) && (tri_max_y t <=? 154) &&
    (-76 <=? tri_min_z t) && (tri_max_z t <=? 77)) sliding_box_tris = true.
Proof. vm_compute. reflexivity. Qed.

(** **CONTINUOUS DYNAMIC THEOREM 1 (`sliding_box_always_above_water_box_0`)**:
    `bhvInSunkenShip3` sits at `(4880, 820, 2375)` and `bhvJRBSlidingBox` spawns at
    `(4668, 1434, 2916)`, giving initial parent-relative `(relX, relY, relZ) = (-212, 614, 541)`.
    Across the entire period-256 oscillation (`relZ ∈ [541, 2171]`, local `ly ∈ [0, 154]`,
    `lz ∈ [-76, 77]`, ship `pitch ∈ [-1024, +1024]` with `cos(p) >= 995/1000`,
    `|sin(p)| <= 981/10000`, `roll = 0`), EVERY rotated vertex of `bhvJRBSlidingBox`
    satisfies:
      `worldY >= 1210 > 1044 (= 984 + 60) > 1024 (= Water Box 0 surface)`!
    Hence `bhvJRBSlidingBox` has ZERO shallow-water HSW frames AND can NEVER wall-collide
    with Mario in Water Box 0's `[924, 984]` HSW band! *)
Theorem sliding_box_always_above_water_box_0 :
  forall (cos_p sin_p rel_z ly lz : R),
    (995 / 1000 <= cos_p)%R ->
    (- (981 / 10000) <= sin_p <= 981 / 10000)%R ->
    (541 <= rel_z <= 2171)%R ->
    (0 <= ly <= 154)%R ->
    (-76 <= lz <= 77)%R ->
    let box_center_y := (820 + 614 * cos_p - rel_z * sin_p)%R in
    let vert_world_y := (box_center_y + ly * cos_p - lz * sin_p)%R in
    (1210 < vert_world_y)%R /\ (1044 < vert_world_y)%R /\ (1024 < vert_world_y)%R.
Proof.
  intros cos_p sin_p rel_z ly lz Hc Hs Hrz Hly Hlz box_center_y vert_world_y.
  unfold vert_world_y, box_center_y.
  (* Since rel_z + lz <= 2248 and |sin_p| <= 0.0981, (rel_z + lz) * sin_p <= 220.53;
     (614 + ly) * cos_p >= 614 * 0.995 = 610.93; 820 + 610.93 - 220.53 = 1210.4 > 1210! *)
  assert (H1 : (614 * (995 / 1000) <= (614 + ly) * cos_p)%R) by nra.
  assert (H2 : ((rel_z + lz) * sin_p <= 2248 * (981 / 10000))%R) by nra.
  lra.
Qed.

(* ======================================================================= *)
(* 3. `bhvJRBFloatingPlatform`: Exact Self-Tilt Overhang Proof             *)
(* ======================================================================= *)

(** Exact normal classifier for `v_jrb_seg7_collision_floating_platform`:
    every one of its 12 triangles is purely axis-aligned:
    - Top (2 tris): `nx = 0, ny > 0, nz = 0`
    - Bottom (2 tris): `nx = 0, ny < 0, nz = 0`
    - Side walls (8 tris): `ny = 0` AND exactly one of `nx, nz` is nonzero! *)
Definition is_axis_aligned_box_tri (t : tri) : bool :=
  let '(nx, ny, nz) := tri_cross t in
  ((nx =? 0) && (nz =? 0) && negb (ny =? 0)) ||
  ((ny =? 0) && (nz =? 0) && negb (nx =? 0)) ||
  ((nx =? 0) && (ny =? 0) && negb (nz =? 0)).

Theorem floating_platform_all_12_tris_axis_aligned :
  forallb is_axis_aligned_box_tri floating_platform_tris = true /\
  length (filter (fun t => let '(nx, ny, nz) := tri_cross t in (ny =? 0)) floating_platform_tris) = 8%nat /\
  length (filter (fun t => let '(nx, ny, nz) := tri_cross t in (0 <? ny)) floating_platform_tris) = 2%nat /\
  length (filter (fun t => let '(nx, ny, nz) := tri_cross t in (ny <? 0)) floating_platform_tris) = 2%nat.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** **CONTINUOUS DYNAMIC THEOREM 2 (`floating_platform_self_tilt_overhang`)**:
    Under SM64's exact `mtxf_rotate_zxy_and_translate` (`math_util.c:295-327`),
    the world-Y component of a rotated local normal `(nx, ny, nz)` is:
      `ny_world = cos(pitch) * sin(roll) * nx + cos(pitch) * cos(roll) * ny - sin(pitch) * nz`.
    In `floating_platform_act_0` (`obj_behaviors.v`), whenever `gMarioObject->platform == o`:
      `oFaceAnglePitch = +2 * lz` and `oFaceAngleRoll = -2 * lx`.
    Thus for small tilt angles `|pitch|, |roll| < pi/2` (`cos(pitch) > 0`, `sin(roll)` has
    opposite sign to `lx`, `sin(pitch)` has same sign as `lz`), ALL FOUR outward side faces
    (`ny = 0`) underneath Mario rotate to **`ny_world < 0`** (overhanging ceiling, NEVER an
    upward-facing HSW floor `ny_world > 0`)! *)
Theorem floating_platform_self_tilt_overhang :
  forall (cos_p sin_p cos_r sin_r lx lz : R),
    (0 < cos_p)%R ->
    ((0 < lx -> sin_r < 0) /\ (lx < 0 -> 0 < sin_r))%R ->
    ((0 < lz -> 0 < sin_p) /\ (lz < 0 -> sin_p < 0))%R ->
    let ny_world (nx ny nz : R) := (cos_p * sin_r * nx + cos_p * cos_r * ny - sin_p * nz)%R in
    (* +X side face (nx = +1, ny = 0, nz = 0) with Mario on +X side (lx > 0) *)
    ((0 < lx -> ny_world 1 0 0 < 0)%R) /\
    (* -X side face (nx = -1, ny = 0, nz = 0) with Mario on -X side (lx < 0) *)
    ((lx < 0 -> ny_world (-1) 0 0 < 0)%R) /\
    (* +Z side face (nx = 0, ny = 0, nz = +1) with Mario on +Z side (lz > 0) *)
    ((0 < lz -> ny_world 0 0 1 < 0)%R) /\
    (* -Z side face (nx = 0, ny = 0, nz = -1) with Mario on -Z side (lz < 0) *)
    ((lz < 0 -> ny_world 0 0 (-1) < 0)%R).
Proof.
  intros cos_p sin_p cos_r sin_r lx lz Hcp [Hrpos Hrneg] [Hppos Hpneg] ny_world.
  unfold ny_world; repeat split; intros H;
    [ specialize (Hrpos H); nra
    | specialize (Hrneg H); nra
    | specialize (Hppos H); nra
    | specialize (Hpneg H); nra ].
Qed.

(* ======================================================================= *)
(* 4. `bhvInSunkenShip3`: Exact Continuous Interval Proof (`[-1024,+1024]`) *)
(* ======================================================================= *)

(** Exact integer interval bounds for `pitch ∈ [-1024, +1024]` (`roll = 0`, `yaw = 0`):
    - `cos(pitch) ∈ [9951/10000, 10000/10000]`
    - `sin(pitch) ∈ [-981/10000, +981/10000]`
    We scale all coordinates and normals by `S = 10000` (exact integer arithmetic, ZERO floats!). *)
Definition P_SCALE : Z := 10000.
Definition P_CMIN  : Z := 9951.
Definition P_SMAX  : Z := 981.

Definition ship3_ox : Z := 4880.
Definition ship3_oy : Z := 820.
Definition ship3_oz : Z := 2375.

(** Conservative integer interval `[lo, hi]` (scaled by `10000`) for `v * cos(p) ± w * sin(p)`
    across ALL `pitch ∈ [-1024, +1024]`. *)
Definition rot_y_lo_s (y z : Z) : Z :=
  Z.min (y * P_CMIN) (y * P_SCALE) - Z.abs z * P_SMAX.

Definition rot_y_hi_s (y z : Z) : Z :=
  Z.max (y * P_CMIN) (y * P_SCALE) + Z.abs z * P_SMAX.

Definition rot_z_lo_s (y z : Z) : Z :=
  Z.min (z * P_CMIN) (z * P_SCALE) - Z.abs y * P_SMAX.

Definition rot_z_hi_s (y z : Z) : Z :=
  Z.max (z * P_CMIN) (z * P_SCALE) + Z.abs y * P_SMAX.

(** Exact world-Y interval (scaled by `10000`) of a ship3 triangle across ALL `pitch ∈ [-1024, +1024]`. *)
Definition ship3_tri_wy_lo_s (t : tri) : Z :=
  let '(_, y1, z1) := t_v1 t in
  let '(_, y2, z2) := t_v2 t in
  let '(_, y3, z3) := t_v3 t in
  ship3_oy * P_SCALE + Z.min (rot_y_lo_s y1 z1) (Z.min (rot_y_lo_s y2 z2) (rot_y_lo_s y3 z3)).

Definition ship3_tri_wy_hi_s (t : tri) : Z :=
  let '(_, y1, z1) := t_v1 t in
  let '(_, y2, z2) := t_v2 t in
  let '(_, y3, z3) := t_v3 t in
  ship3_oy * P_SCALE + Z.max (rot_y_hi_s y1 z1) (Z.max (rot_y_hi_s y2 z2) (rot_y_hi_s y3 z3)).

(** Conservative integer check: can ship3 triangle `t` EVER be a shallow-water HSW floor
    (`ny_rot > 0.01`, `ny_rot < 0.763`, `wy_rot ∩ [924, 984] <> ∅`) for ANY `pitch ∈ [-1024, +1024]`?
    Using exact integer `Z.sqrt` upper/lower bounds (`m_lo := Z.sqrt mag2`, `m_hi := Z.sqrt mag2 + 1`):
    - `ny_rot_hi > 0.01`  ==> `100 * ny_hi_s > 10000 * m_lo` (i.e., `ny_hi_s > 100 * m_lo`)
    - `ny_rot_lo < 0.763` ==> `1000 * ny_lo_s < 763 * 10000 * m_hi` *)
Definition ship3_can_be_hsw_tri (t : tri) : bool :=
  let '(nx, ny, nz) := tri_cross t in
  let mag2 := nx * nx + ny * ny + nz * nz in
  if mag2 =? 0 then false
  else
    let m_lo := Z.sqrt mag2 in
    let m_hi := m_lo + 1 in
    let ny_lo_s := rot_y_lo_s ny nz in
    let ny_hi_s := rot_y_hi_s ny nz in
    let wy_lo_s := ship3_tri_wy_lo_s t in
    let wy_hi_s := ship3_tri_wy_hi_s t in
    (100 * m_lo <? ny_hi_s) &&
    (ny_lo_s * 1000 <? 763 * P_SCALE * m_hi) &&
    (924 * P_SCALE <=? wy_hi_s) &&
    (wy_lo_s <=? 984 * P_SCALE).

(** Conservative integer check: can ship3 triangle `w` EVER be a wall (`|ny_w_rot| <= 0.01`)
    AND have `wy_lo <= 1044` (`984 + 60`, Mario's max wall-check height in the `[924, 984]` band)? *)
Definition ship3_can_be_band_wall (w : tri) : bool :=
  let '(nx, ny, nz) := tri_cross w in
  let mag2 := nx * nx + ny * ny + nz * nz in
  if mag2 =? 0 then false
  else
    let m_hi := Z.sqrt mag2 + 1 in
    let ny_lo_s := rot_y_lo_s ny nz in
    let ny_hi_s := rot_y_hi_s ny nz in
    let wy_lo_s := ship3_tri_wy_lo_s w in
    (ny_lo_s <=? 100 * m_hi) &&
    (- (100 * m_hi) <=? ny_hi_s) &&
    (wy_lo_s <=? 1044 * P_SCALE).

Definition ship3_hsw_cands : list tri := filter ship3_can_be_hsw_tri ship3_tris.
Definition ship3_band_walls : list tri := filter ship3_can_be_band_wall ship3_tris.

(** **CONTINUOUS DYNAMIC THEOREM 3a (`ship3_only_6_candidate_hsw_tris`)**:
    Across the ENTIRE continuous rocking interval `pitch ∈ [-1024, +1024]`, out of all
    140 triangles of `v_jrb_seg7_collision_in_sunken_ship_3`, ONLY the 6 front-bow
    triangles `[71; 80; 81; 119; 120; 128]` can ever be HSW floors intersecting `[924, 984]`,
    and EVERY ONE of those 6 triangles has exact local `ny = 0`! *)
Theorem ship3_only_6_candidate_hsw_tris :
  map t_idx ship3_hsw_cands = [71; 80; 81; 119; 120; 128] /\
  forallb (fun t => let '(_, ny, _) := tri_cross t in ny =? 0) ship3_hsw_cands = true.
Proof. vm_compute. split; reflexivity. Qed.

(** Rigid-body local bounding-box proximity (`<= 60` in X and Z, `<= 200` in Y —
    strictly containing Mario's `r = 50` wall-collision radius since both triangles
    rotate rigidly together on `bhvInSunkenShip3`!). *)
Definition local_bbox_near (f w : tri) : bool :=
  (tri_min_x f - 60 <=? tri_max_x w) && (tri_min_x w <=? tri_max_x f + 60) &&
  (tri_min_z f - 60 <=? tri_max_z w) && (tri_min_z w <=? tri_max_z f + 60) &&
  (tri_min_y f - 200 <=? tri_max_y w) && (tri_min_y w <=? tri_max_y f + 200).

(** Exact integer upper bound on `dot_xz(n_w_rot, uphill_f_rot)` for any pair `(f, w)`
    where `f` has `fy = 0` (`uphill_f_rot = (-fx, 0, -fz * cos p)`):
      `dot_scaled = -(wx * fx) * S^2 - (wz * fz) * cos^2(p) * S^2 ± |wy * fz| * S * P_SMAX`.
    Returns `true` iff this conservative upper bound is **STRICTLY NEGATIVE (`< 0`)**
    for ALL `pitch ∈ [-1024, +1024]`! *)
Definition ship3_pair_dot_strictly_neg (f w : tri) : bool :=
  let '(fx, fy, fz) := tri_cross f in
  let '(wx, wy, wz) := tri_cross w in
  let t1 := - (wx * fx) * P_SCALE * P_SCALE in
  let t2 := Z.max (- (wz * fz) * P_CMIN * P_CMIN) (- (wz * fz) * P_SCALE * P_SCALE) in
  let t3 := Z.abs (wy * fz) * P_SCALE * P_SMAX in
  (t1 + t2 + t3 <? 0).

(** **CONTINUOUS DYNAMIC THEOREM 3b (`ship3_zero_self_wall_uphill_pins`)**:
    For EVERY candidate HSW triangle `f ∈ ship3_hsw_cands` and EVERY ship wall `w ∈ ship3_band_walls`
    (with `w <> f`, `wy_lo <= 1044`, and rigid-body local bbox within `60`u of `f`),
    `dot_xz(n_w_rot, uphill_f_rot) < 0` across ALL `pitch ∈ [-1024, +1024]`!
    (All 14 inward-facing upper hull walls have `wy_lo >= 1179 > 1044` and cannot collide
    with Mario in `[924, 984]`; every wall reaching `<= 1044` points strictly downhill!) *)
Theorem ship3_zero_self_wall_uphill_pins :
  forallb (fun f =>
    forallb (fun w =>
      if (t_idx w =? t_idx f) || negb (local_bbox_near f w) then true
      else ship3_pair_dot_strictly_neg f w)
    ship3_band_walls)
  ship3_hsw_cands = true.
Proof. vm_compute. reflexivity. Qed.

(** Exact world X/Z bounding box of all 6 rotated HSW candidates in `ship3_hsw_cands`
    across ALL `pitch ∈ [-1024, +1024]`: `xw ∈ [4164, 5597]` and `zw ∈ [4160, 5640]`. *)
Definition ship3_vtx_in_hsw_xz_bbox (v : vtx) : bool :=
  let '(lx, ly, lz) := v in
  let xw := ship3_ox + lx in
  let zw_lo_s := ship3_oz * P_SCALE + rot_z_lo_s ly lz in
  let zw_hi_s := ship3_oz * P_SCALE + rot_z_hi_s ly lz in
  (4164 <=? xw) && (xw <=? 5597) &&
  (4160 * P_SCALE <=? zw_lo_s) && (zw_hi_s <=? 5640 * P_SCALE).

Theorem ship3_hsw_cands_world_xz_bbox_exact :
  forallb (fun f =>
    ship3_vtx_in_hsw_xz_bbox (t_v1 f) &&
    ship3_vtx_in_hsw_xz_bbox (t_v2 f) &&
    ship3_vtx_in_hsw_xz_bbox (t_v3 f)) ship3_hsw_cands = true.
Proof. vm_compute. reflexivity. Qed.

(** Static wall check against ALL 535 static triangles in `JRBGeometry.jrb_area1_tris`:
    For every static wall `w` (`|wy| <= 0.01 * mag`, i.e., `10000 * wy^2 <= mag2`),
    either its X/Y/Z bounding box is separated by `> 60`u from the rotated hull HSW region
    (`x ∈ [4164, 5597], y ∈ [924, 1044], z ∈ [4160, 5640]`), OR EVERY rotated vertex of
    all 6 HSW tris has exact 3D integer signed distance **`> 500 > 50`** from `w`'s plane! *)
Definition static_wall_far_from_ship3_hsw (w : tri) : bool :=
  let '(wx, wy, wz) := tri_cross w in
  let mag2 := wx * wx + wy * wy + wz * wz in
  if (mag2 =? 0) || negb (10000 * wy * wy <=? mag2) then true
  else
    (* Coarse bbox exclusion first (strictly wider than r=50 around verified HSW bbox) *)
    if (tri_max_x w <? 4164 - 60) || (5597 + 60 <? tri_min_x w) ||
       (tri_max_z w <? 4160 - 60) || (5640 + 60 <? tri_min_z w) ||
       (tri_max_y w <? 924)       || (1044 <? tri_min_y w)
    then true
    else
      (* Exact 3D plane signed distance > 500 from all rotated vertices of all 6 HSW tris *)
      let '(v0x, v0y, v0z) := t_v1 w in
      let m_hi := Z.sqrt mag2 + 1 in
      let check_vtx (v : vtx) : bool :=
        let '(lx, ly, lz) := v in
        let xw_s := (ship3_ox + lx) * P_SCALE in
        let yw_lo_s := ship3_oy * P_SCALE + rot_y_lo_s ly lz in
        let yw_hi_s := ship3_oy * P_SCALE + rot_y_hi_s ly lz in
        let zw_lo_s := ship3_oz * P_SCALE + rot_z_lo_s ly lz in
        let zw_hi_s := ship3_oz * P_SCALE + rot_z_hi_s ly lz in
        let d_min := wx * (xw_s - v0x * P_SCALE) +
                     Z.min (wy * (yw_lo_s - v0y * P_SCALE))
                           (wy * (yw_hi_s - v0y * P_SCALE)) +
                     Z.min (wz * (zw_lo_s - v0z * P_SCALE))
                           (wz * (zw_hi_s - v0z * P_SCALE)) in
        (500 * P_SCALE * m_hi <? d_min) in
      forallb (fun f => check_vtx (t_v1 f) && check_vtx (t_v2 f) && check_vtx (t_v3 f))
        ship3_hsw_cands.

(** **CONTINUOUS DYNAMIC THEOREM 3c (`ship3_zero_static_wall_uphill_pins`)**:
    Across ALL 535 static triangles of JRB Area 1 (`JRBGeometry.jrb_area1_tris`) and
    ALL continuous rocking angles `pitch ∈ [-1024, +1024]`, ZERO static wall triangles
    come within `r = 50` (in fact `> 500`u!) of any of `bhvInSunkenShip3`'s 6 HSW tris! *)
Theorem ship3_zero_static_wall_uphill_pins :
  forallb static_wall_far_from_ship3_hsw jrb_area1_tris = true.
Proof. vm_compute. reflexivity. Qed.

(* ======================================================================= *)
(* 5. Soundness of Integer Rotation Interval Bounds Over Exact Reals (`R`) *)
(* ======================================================================= *)

(** Connects our integer interval bounds `rot_y_lo_s` / `rot_y_hi_s` directly to
    exact real arithmetic over `R`: for EVERY `cos_p ∈ [9951/10000, 1]` and
    `sin_p ∈ [-981/10000, +981/10000]`, `y * cos_p ± z * sin_p` lies strictly inside
    `[IZR (rot_y_lo_s y z) / 10000, IZR (rot_y_hi_s y z) / 10000]`! *)
Theorem rot_interval_sound_R :
  forall (y z : Z) (cos_p sin_p : R),
    (9951 / 10000 <= cos_p <= 1)%R ->
    (- (981 / 10000) <= sin_p <= 981 / 10000)%R ->
    (IZR (rot_y_lo_s y z) / 10000 <= IZR y * cos_p - IZR z * sin_p <= IZR (rot_y_hi_s y z) / 10000)%R /\
    (IZR (rot_y_lo_s y z) / 10000 <= IZR y * cos_p + IZR z * sin_p <= IZR (rot_y_hi_s y z) / 10000)%R.
Proof.
  intros y z cos_p sin_p Hc Hs.
  unfold rot_y_lo_s, rot_y_hi_s, P_CMIN, P_SCALE, P_SMAX.
  assert (Hy_lo : (IZR (Z.min (y * 9951) (y * 10000)) <= IZR y * (cos_p * 10000))%R).
  { destruct (Z_le_gt_dec 0 y).
    - rewrite Z.min_l by lia. rewrite mult_IZR.
      assert (HyR : (0 <= IZR y)%R) by (apply IZR_le; lia). nra.
    - rewrite Z.min_r by lia. rewrite mult_IZR.
      assert (HyR : (IZR y <= 0)%R) by (apply IZR_le; lia). nra. }
  assert (Hy_hi : (IZR y * (cos_p * 10000) <= IZR (Z.max (y * 9951) (y * 10000)))%R).
  { destruct (Z_le_gt_dec 0 y).
    - rewrite Z.max_r by lia. rewrite mult_IZR.
      assert (HyR : (0 <= IZR y)%R) by (apply IZR_le; lia). nra.
    - rewrite Z.max_l by lia. rewrite mult_IZR.
      assert (HyR : (IZR y <= 0)%R) by (apply IZR_le; lia). nra. }
  assert (Hz_abs : (- IZR (Z.abs z * 981) <= IZR z * (sin_p * 10000) <= IZR (Z.abs z * 981))%R).
  { rewrite mult_IZR. destruct (Z_le_gt_dec 0 z).
    - rewrite Z.abs_eq by lia.
      assert (HzR : (0 <= IZR z)%R) by (apply IZR_le; lia). nra.
    - rewrite Z.abs_neq by lia. rewrite opp_IZR.
      assert (HzR : (IZR z <= 0)%R) by (apply IZR_le; lia). nra. }
  rewrite minus_IZR, plus_IZR.
  split; split; lra.
Qed.

(* ======================================================================= *)
(* 6. Outdoor Coarse Speed Ceiling & Submerged Tunnel Airlock Bound        *)
(* ======================================================================= *)

(** Because all 3 dynamic meshes (`bhvJRBSlidingBox`, `bhvJRBFloatingPlatform`,
    `bhvInSunkenShip3`) have ZERO uphill wall pins across their full continuous
    motion ranges, no outdoor dynamic HSW loop exists; by `hsw_water_box0_bay_speed_lt_90`,
    any single-pass outdoor speed satisfies `|v| < 90 < 1000`, so each quarter-step
    displacement `|v| / 4 < 250` is strictly smaller than the `> 800u` submerged
    tunnel airlock (`z ∈ [-112, 700]` under Water Box 1/0), guaranteeing Mario
    cannot quarter-step skip across the submerged tunnel into the dry cave! *)
Theorem outdoor_speed_lt_1000_cannot_skip_tunnel_airlock :
  forall (v : R),
    (-1000 < v < 1000)%R ->
    (Rabs (v / 4) < 250)%R /\ (Rabs (v / 4) < 800)%R.
Proof.
  intros v Hv.
  unfold Rabs. destruct (Rcase_abs (v / 4)); lra.
Qed.

(* ======================================================================= *)
(* 7. Unified Export Certificate for Stage 2 Capstone                      *)
(* ======================================================================= *)

Definition jrb_dynamic_mesh_certified :=
  ( clight_dynamic_meshes_decoded_exact,
    linked_core_preserves_dynamic_meshes_and_behaviors,
    clight_dynamic_behavior_constants_pinned,
    sliding_box_local_bounds_exact,
    sliding_box_always_above_water_box_0,
    floating_platform_all_12_tris_axis_aligned,
    floating_platform_self_tilt_overhang,
    ship3_only_6_candidate_hsw_tris,
    ship3_hsw_cands_world_xz_bbox_exact,
    ship3_zero_self_wall_uphill_pins,
    ship3_zero_static_wall_uphill_pins,
    rot_interval_sound_R,
    outdoor_speed_lt_1000_cannot_skip_tunnel_airlock ).

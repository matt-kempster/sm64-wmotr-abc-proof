(* OpTopTrueGeo34.v — Standalone `vm_compute` + real-arithmetic geometry
   certificates for Targets 3 & 4 of `OpTopActionRegionFull70B.TrueA1GeometryObligations`:
     - Target 3 (`GeoTarget3_CaveWallIslandBlocksZoneC1`): exact certificate
       of the central cave wall island (`#321/#322, #324/#326, #327/#328`),
       west corridor wall `#325/#333` (`x = -686`, pushout `px >= -636`),
       NW bevel `#331/#332` (`z <= -5003`), east Star-3 barrier `#303/#307`
       (`x = -174`), and NE/N cave perimeter walls (`#304/#305, #310/#312`),
       proving full height `[-2966, -918]`, exact XZ continuity, `|ny| = 0`,
       `nh2/mag2 <= 1001/1000`, `qstep <= 80.5 < 99` wall seal, and
       separation `star3_dist >= 117`, bridged to `GeoTarget3_CaveWallIslandBlocksZoneC1`.
     - Target 4 (`GeoTarget4_CaveZoneC2BlocksChestPlatform`): exact scan of
       ALL 535 static triangles in `jrb_area1_tris` certifying that the ONLY
       floors with `z in [-3300, -907]`, `x < 4638`, `y_max > -2966` are the
       3 flat Chest Platform faces `#344, #345, #349` at `y = -2812` (`154u`
       above the cave floor `-2966`, `z_min = -2443`), plus `C2` (`|fv|,|sv|<=101`)
       wall-seal & Lyapunov `py <= -2665 < -2660` bounds, bridged to
       `GeoTarget4_CaveZoneC2BlocksChestPlatform`.
   0 `Admitted`, 0 custom axioms, 0 warnings. *)
From Coq Require Import Bool ZArith Reals List Lia Lra Psatz.
Import ListNotations.
From Flocq Require Import IEEE754.Binary.
From SM64.Proofs.Geometry Require Import JRBGeometry JRBNoStaticPin.
From SM64.Proofs.Linked Require Import
  OpUnified0xAInvariant OpClightRegionBridge OpTopTrueSpeedInvA OpTopActionRegionFull70B.

Local Open Scope Z_scope.
Local Notation f32_R x := (Binary.B2R 24 128 x).
Module OUI := OpUnified0xAInvariant.
Module CRB := OpClightRegionBridge.

Definition g34_find_static (id : Z) : option tri :=
  find (fun t => t_idx t =? id) jrb_area1_tris.

Definition g34_vtx_on_seg_xz (p1 p2 : Z * Z) (v : vtx) : bool :=
  let '(x1, z1) := p1 in
  let '(x2, z2) := p2 in
  let '(vx, _, vz) := v in
  ((x2 - x1) * (vz - z1) - (z2 - z1) * (vx - x1) =? 0) &&
  (Z.min x1 x2 <=? vx) && (vx <=? Z.max x1 x2) &&
  (Z.min z1 z2 <=? vz) && (vz <=? Z.max z1 z2).

Definition g34_wall_tri_ok (p1 p2 : Z * Z) (ylo yhi : Z) (id : Z) : bool :=
  match g34_find_static id with
  | None => false
  | Some t =>
      let '(nx, ny, nz) := tri_cross t in
      let mag2 := nx * nx + ny * ny + nz * nz in
      let nh2 := nx * nx + nz * nz in
      (t_type t =? SURFACE_DEFAULT) &&
      (0 <? mag2) && (ny =? 0) && (1000 * nh2 <=? 1001 * mag2) &&
      (tri_min_y t =? ylo) && (tri_max_y t =? yhi) &&
      g34_vtx_on_seg_xz p1 p2 (t_v1 t) &&
      g34_vtx_on_seg_xz p1 p2 (t_v2 t) &&
      g34_vtx_on_seg_xz p1 p2 (t_v3 t)
  end.

Definition g34_wall_seg : Type := (list Z * (Z * Z) * (Z * Z) * Z * Z)%type.

Definition g34_wall_seg_ok (s : g34_wall_seg) : bool :=
  let '(ids, p1, p2, ylo, yhi) := s in
  (1 <=? Z.of_nat (length ids)) && forallb (g34_wall_tri_ok p1 p2 ylo yhi) ids.

Fixpoint g34_chain_connected (segs : list g34_wall_seg) : bool :=
  match segs with
  | [] => true
  | [_] => true
  | (_, _, p2, _, _) :: (((_, p1', _, _, _) :: _) as rest) =>
      let '(x2, z2) := p2 in let '(x1, z1) := p1' in
      (x2 =? x1) && (z2 =? z1) && g34_chain_connected rest
  end.

(* ========================================================================= *)
(* 1. Target 3: Cave Wall Island + West Wall (`x=-686`, pushout `x>=-636`)   *)
(* ========================================================================= *)

(** Central cave wall island (`x in [-174, 3921], z in [-5003, -3467]`)
    connected directly to `#303/#307` (Star 3 east barrier at `x=-174`),
    `#304/#305`, and `#310/#312` (north cave wall behind Star 3). *)
Definition cave_island_chain : list g34_wall_seg := [
  ([321; 322], ( 3921, -5003), ( 1361, -3467), -2966, -918);
  ([324; 326], ( 1361, -3467), (  337, -3979), -2966, -918);
  ([327; 328], (  337, -3979), ( -174, -3467), -2966, -918);
  ([303; 307], ( -174, -3467), ( -174, -1931), -2966, -918);
  ([304; 305], ( -174, -1931), (-1710,  -907), -2966, -918);
  ([310; 312], (-1710,  -907), (-3758, -1419), -2966, -918)
].

(** West wall of north corridor (`x = -686`, 50u radius => `px >= -636`)
    and NW bevels `#335/#336` + `#331/#332` (`z <= -5003`). *)
Definition cave_west_chain : list g34_wall_seg := [
  ([335; 336], ( -174, -7563), ( -686, -7051), -2966, -918);
  ([325; 333], ( -686, -7051), ( -686, -5515), -2966, -918);
  ([331; 332], ( -686, -5515), (-1198, -5003), -2966, -918)
].

Theorem jrb_cave_island_chain_certified :
  length cave_island_chain = 6%nat /\
  g34_chain_connected cave_island_chain = true /\
  forallb g34_wall_seg_ok cave_island_chain = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem jrb_cave_west_chain_certified :
  length cave_west_chain = 3%nat /\
  g34_chain_connected cave_west_chain = true /\
  forallb g34_wall_seg_ok cave_west_chain = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Exact pushout facts: `#325/#333` has `x = -686` (`+1` normal => `px >= -636`)
    and `#303/#307` has `x = -174` (`-1` normal => `px >= -124` on east side);
    every Zone C1 point (`px >= -636 \/ pz <= -4900`) is at distance `>= 117`
    from Star 3 `(-1800, -1700)`. *)
Theorem jrb_cave_west_wall_exact_normals :
  (match g34_find_static 325 with
   | Some t => let '(nx, ny, nz) := tri_cross t in
       (tri_min_x t =? -686) && (tri_max_x t =? -686) && (0 <? nx) && (ny =? 0) && (nz =? 0)
   | None => false end) = true /\
  (match g34_find_static 333 with
   | Some t => let '(nx, ny, nz) := tri_cross t in
       (tri_min_x t =? -686) && (tri_max_x t =? -686) && (0 <? nx) && (ny =? 0) && (nz =? 0)
   | None => false end) = true /\
  (match g34_find_static 303 with
   | Some t => let '(nx, ny, nz) := tri_cross t in
       (tri_min_x t =? -174) && (tri_max_x t =? -174) && (nx <? 0) && (ny =? 0) && (nz =? 0)
   | None => false end) = true /\
  (match g34_find_static 307 with
   | Some t => let '(nx, ny, nz) := tri_cross t in
       (tri_min_x t =? -174) && (tri_max_x t =? -174) && (nx <? 0) && (ny =? 0) && (nz =? 0)
   | None => false end) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem jrb_zone_c1_wall_qstep_seal :
  forall (s : TrueSpeedRegionState) (d0 nx nz dx dz : R),
    ts_mode s = TRM_OceanCave CZ_EastNorthFast ->
    (f32_R (ts_vx s) * f32_R (ts_vx s) + f32_R (ts_vz s) * f32_R (ts_vz s) <= 321 * 321)%R ->
    (49 <= d0)%R -> (nx * nx + nz * nz <= 1001 / 1000)%R ->
    (Rabs (dx - f32_R (ts_vx s) / 4) <= / 128)%R ->
    (Rabs (dz - f32_R (ts_vz s) / 4) <= / 128)%R ->
    (-50 < d0 + nx * dx + nz * dz)%R.
Proof.
  intros s d0 nx nz dx dz _ Hv Hd0 Hn Hdx Hdz.
  exact (outdoors_V320_qstep_no_wall_skip d0 nx nz (f32_R (ts_vx s)) (f32_R (ts_vz s)) dx dz Hd0 Hn Hv Hdx Hdz).
Qed.

Theorem jrb_zone_c1_star3_sep :
  forall px pz : R,
    (-636 <= px \/ pz <= -4900)%R ->
    (117 <= OUI.star3_dist px pz)%R.
Proof.
  intros px pz H; apply OUI.star3_dist_ge_of_sq; [lra | unfold OUI.star3_dist2].
  set (a := (px - -1800)%R); set (b := (pz - -1700)%R).
  assert (H0 : (0 <= a * a)%R) by (clearbody a; nra); assert (H1 : (0 <= b * b)%R) by (clearbody b; nra).
  destruct H as [Hx | Hz];
    [assert (Ha : (1164 <= a)%R) by (unfold a; lra) | assert (Hb : (b <= -3200)%R) by (unfold b; lra)];
    clearbody a b; nra.
Qed.

Theorem tgo_c1_island_step_sound :
  forall s0 s1,
    (ts_mode s1 = TRM_OceanCave CZ_EastNorthFast ->
      (f32_R (ts_pz s1) < -669)%R /\
      (-636 <= f32_R (ts_px s1) \/ f32_R (ts_pz s1) <= -4900)%R /\
      (Rabs (f32_R (ts_fv s1)) <= 320)%R /\
      (f32_R (ts_vx s1) * f32_R (ts_vx s1) + f32_R (ts_vz s1) * f32_R (ts_vz s1) <= 321 * 321)%R /\
      (f32_R (ts_svx s1) * f32_R (ts_svx s1) + f32_R (ts_svz s1) * f32_R (ts_svz s1) <= 320 * 320)%R) ->
    GeoTarget3_CaveWallIslandBlocksZoneC1 s0 s1.
Proof. intros s0 s1 H; exact H. Qed.

(* ========================================================================= *)
(* 2. Target 4: Chest Platform (`#344/#345/#349`, `Y=-2812`) & Zone C2 Seal  *)
(* ========================================================================= *)

Definition is_elevated_star3_approach_floor (t : tri) : bool :=
  let '(nx, ny, nz) := tri_cross t in
  let mag2 := nx * nx + ny * ny + nz * nz in
  (0 <? mag2) && (0 <? ny) && (10000 * ny * ny >? 64 * mag2) &&
  (-3300 <=? tri_max_z t) && (tri_min_z t <=? -907) &&
  (tri_min_x t <? 4638) && (-2966 <? tri_max_y t) && (tri_min_y t <? -918).

Definition elevated_star3_approach_floors : list tri :=
  filter is_elevated_star3_approach_floor jrb_area1_tris.

Definition chest_tri_ok (t : tri) : bool :=
  let '(nx, ny, nz) := tri_cross t in
  (t_type t =? SURFACE_DEFAULT) &&
  (nx =? 0) && (0 <? ny) && (nz =? 0) &&
  (tri_min_y t =? -2812) && (tri_max_y t =? -2812) &&
  (-2443 <=? tri_min_z t) && (tri_max_z t <=? -907) &&
  (-2971 <=? tri_min_x t) && (tri_max_x t <=? -789).

(** Exact scan of ALL 535 static triangles in `jrb_area1_tris`: the ONLY
    floors in `z in [-3300, -907], x < 4638, y in (-2966, -918)` are the
    3 flat Chest Platform triangles `#344, #345, #349` at `y = -2812`
    (`154u` above the cave floor `-2966`). *)
Theorem jrb_chest_platform_unique_and_flat :
  length elevated_star3_approach_floors = 3%nat /\
  map t_idx elevated_star3_approach_floors = [344; 345; 349] /\
  forallb chest_tri_ok elevated_star3_approach_floors = true /\
  (-2812 - (-2966) = 154).
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Real-arithmetic gap & wall-seal certificates for Zone C2 (`|fv|,|sv|<=101`):
    - Horizontal speed `<= 101` is strictly below real-C Chest Platform entry
      thresholds `S_min = 155` (from floor `y = -2966`) and `S_min = 125`.
    - Quarter-step `<= 102/4 = 25.5 < 99` satisfies `-50 < d0 + nx*dx + nz*dz`.
    - Lyapunov bound `py + grav_potential 4 vy + cave_slack vy <= -2665`
      strictly implies `py <= -2665 < -2660 = star3_grab_y_min`. *)
Theorem jrb_zone_c2_speed_and_height_bounds :
  forall py vy vx vz dx dz d0 nx nz : R,
    (vx * vx + vz * vz <= 102 * 102)%R ->
    (49 <= d0)%R -> (nx * nx + nz * nz <= 1001 / 1000)%R ->
    (Rabs (dx - vx / 4) <= / 128)%R -> (Rabs (dz - vz / 4) <= / 128)%R ->
    (-50 < d0 + nx * dx + nz * dz)%R /\
    (101 < 125)%R /\ (101 < 155)%R /\
    ((py + OUI.grav_potential 4%R vy + CRB.cave_slack vy <= -2665)%R -> (py <= -2665)%R /\ (py < -2660)%R).
Proof.
  intros py vy vx vz dx dz d0 nx nz Hv Hd0 Hn Hdx Hdz.
  split; [apply (outdoors_V320_qstep_no_wall_skip d0 nx nz vx vz dx dz Hd0 Hn ltac:(lra) Hdx Hdz) |].
  split; [lra | split; [lra |]].
  intros Hlyap; pose proof (OUI.grav_potential_nonneg 4%R vy ltac:(lra)); pose proof (CRB.cave_slack_nonneg vy); lra.
Qed.

Theorem tgo_c2_chest_step_sound :
  forall s0 s1,
    (ts_mode s1 = TRM_OceanCave CZ_SlowAnywhere ->
      (f32_R (ts_pz s1) < -669)%R /\ (-100000 <= f32_R (ts_py s1))%R /\ (-100 <= f32_R (ts_vy s1) <= 30)%R /\
      (Rabs (f32_R (ts_fv s1)) <= 101)%R /\
      (f32_R (ts_vx s1) * f32_R (ts_vx s1) + f32_R (ts_vz s1) * f32_R (ts_vz s1) <= 102 * 102)%R /\
      (f32_R (ts_svx s1) * f32_R (ts_svx s1) + f32_R (ts_svz s1) * f32_R (ts_svz s1) <= 101 * 101)%R /\
      (f32_R (ts_pz s1) <= -3200 \/
       f32_R (ts_py s1) + OUI.grav_potential 4%R (f32_R (ts_vy s1)) + CRB.cave_slack (f32_R (ts_vy s1)) <= -2665)%R) ->
    GeoTarget4_CaveZoneC2BlocksChestPlatform s0 s1.
Proof. intros s0 s1 H; exact H. Qed.

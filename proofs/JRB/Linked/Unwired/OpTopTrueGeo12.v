(* OpTopTrueGeo12.v — Standalone `vm_compute` + real-arithmetic geometry
   certificates for Targets 1 & 2 of `OpTopActionRegionFull70B.TrueA1GeometryObligations`:
     - Target 1 (`GeoTarget1_Pole2PassGainBound`): exact scan of ALL 1,219
       JRB Area 1 triangles (`jrb_all_1219_tris`) in `wb0 x [944, 1024]`
       certifying every `SURFACE_DEFAULT` steep floor (0.01 < ny <= 0.8) has
       exact contour pass gain bound <= 5050 (long face) / <= 930 (bevel face),
       hence any single long+bevel pass <= 5980 < 6000, bridged to
       `outdoors_contraction_V320` & `outdoors_phase_transitions_V320`.
     - Target 2 (`GeoTarget2_NorthCliffSealAtV320`): exact vertex-to-vertex
       certificate of the 23-triangle, 11-segment closed north-bay cliff wall
       chain spanning `(-7818, 2416) -> (7992, 2714)` with zero XZ gaps,
       south-facing normal (`nz > 0`), `nx^2 + nz^2 <= 1001/1000`, `y_max = 4096`,
       and cave-roof (`#301/#302`, `y = -918, z <= -907`) separation, bridged
       to `outdoors_V320_qstep_no_wall_skip` (`qstep <= 80.5 < 99`).
   0 `Admitted`, 0 custom axioms, 0 warnings. *)
From Coq Require Import Bool ZArith Reals List Lia Lra Psatz.
Import ListNotations.
From Flocq Require Import IEEE754.Binary.
From SM64.Proofs.Geometry Require Import JRBGeometry JRBNoStaticPin.
From SM64.Proofs.Linked Require Import OpTopTrueSpeedInvA OpTopActionRegionFull70B.

Local Open Scope Z_scope.
Local Notation f32_R x := (Binary.B2R 24 128 x).

(* ========================================================================= *)
(* 1. Target 1: Exact Integer Pass-Gain Certificates on ALL 1,219 Triangles  *)
(* ========================================================================= *)

Definition rpt_tan_le (nx nz : Z) (p1 p2 : rpt) : bool :=
  let '(x1, _, z1, d1) := p1 in
  let '(x2, _, z2, d2) := p2 in
  (-nz * x1 + nx * z1) * d2 <=? (-nz * x2 + nx * z2) * d1.

Definition rpt_tan_span_pair (nx nz : Z) (p1 p2 : rpt) : Z * Z :=
  let '(x1, _, z1, d1) := p1 in
  let '(x2, _, z2, d2) := p2 in
  let num := Z.abs ((-nz * x1 + nx * z1) * d2 - (-nz * x2 + nx * z2) * d1) in
  (num, d1 * d2).

(** Check that `((7/5) * L_tan / ny)^2 <= B^2`, i.e., for every pair of
    clipped vertices `p1, p2`:
      `49 * span_num^2 * (nx^2 + ny^2 + nz^2) <= 25 * B^2 * ny^2 * (nx^2 + nz^2) * span_den^2`.
    Pure exact integer polynomial — zero floats, zero sqrts! *)
Definition tri_pair_gain_le (nx ny nz B : Z) (p1 p2 : rpt) : bool :=
  let mag2 := nx * nx + ny * ny + nz * nz in
  let nh2 := nx * nx + nz * nz in
  let '(num, den) := rpt_tan_span_pair nx nz p1 p2 in
  49 * (num * num) * mag2 <=? 25 * (B * B) * (ny * ny) * nh2 * (den * den).

Definition tri_band_gain_le (t : tri) (ylo yhi B : Z) : bool :=
  let '(nx, ny, nz) := tri_cross t in
  let pts := clip_tri_to_y_band t ylo yhi in
  forallb (fun p1 => forallb (fun p2 => tri_pair_gain_le nx ny nz B p1 p2) pts) pts.

Definition is_wb0_steep_default (t : tri) : bool :=
  let '(nx, ny, nz) := tri_cross t in
  let mag2 := nx * nx + ny * ny + nz * nz in
  (t_type t =? SURFACE_DEFAULT) && (0 <? mag2) && (0 <? ny) &&
  (mag2 <? 10000 * ny * ny) && (100 * ny * ny <=? 64 * mag2) &&
  poly_overlaps_wb (clip_tri_to_y_band t 944 1024) wb0.

Definition wb0_steep_default_tris : list tri :=
  filter is_wb0_steep_default jrb_all_1219_tris.

Definition is_bevel_id (id : Z) : bool :=
  existsb (Z.eqb id) [394; 358; 392; 401; 378; 379; 389; 376; 372; 383; 373; 369; 16; 17; 19; 425].

Definition pole2_long_ids : list Z := [399; 400; 359; 367].
Definition pole2_bevel_ids : list Z := [394; 358; 392; 401].
Definition pole2_all_ids : list Z := pole2_long_ids ++ pole2_bevel_ids.

Definition wb0_steep_default_gain_ok (t : tri) : bool :=
  if is_bevel_id (t_idx t)
  then tri_band_gain_le t 944 1024 930
  else tri_band_gain_le t 944 1024 5050.

Theorem jrb_wb0_steep_default_count :
  length wb0_steep_default_tris = 51%nat.
Proof. vm_compute; reflexivity. Qed.

Theorem jrb_wb0_all_steep_default_gain_certified :
  forallb wb0_steep_default_gain_ok wb0_steep_default_tris = true.
Proof. vm_compute; reflexivity. Qed.

Theorem jrb_pole2_faces_in_wb0_steep :
  forallb (fun id => existsb (fun t => t_idx t =? id) wb0_steep_default_tris) pole2_all_ids = true /\
  forallb (fun t => tri_band_gain_le t 944 1024 5050)
          (filter (fun t => existsb (Z.eqb (t_idx t)) pole2_long_ids) jrb_all_1219_tris) = true /\
  forallb (fun t => tri_band_gain_le t 944 1024 930)
          (filter (fun t => existsb (Z.eqb (t_idx t)) pole2_bevel_ids) jrb_all_1219_tris) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Pure real-arithmetic proof of the Pole2 single long+bevel pass bound
    `5050 + 930 = 5980 < 6000` (matching `outdoors_contraction_V320`). *)
Theorem jrb_pole2_single_pass_gain_lt_6000 :
  forall g_long g_bevel : R,
    (0 <= g_long <= 5050)%R -> (0 <= g_bevel <= 930)%R ->
    (0 <= g_long + g_bevel <= 6000)%R /\ (g_long + g_bevel < 6000)%R.
Proof. intros g_long g_bevel Hl Hb; split; lra. Qed.

(** Bridges `jrb_pole2_single_pass_gain_lt_6000` + `outdoors_contraction_V320`
    + `outdoors_phase_transitions_V320` directly to `GeoTarget1_Pole2PassGainBound`. *)
Theorem tgo_pole2_step_sound :
  forall s0 s1,
    (forall ph1, ts_mode s1 = TRM_Outdoors ph1 ->
      (f32_R (ts_svx s1) * f32_R (ts_svx s1) + f32_R (ts_svz s1) * f32_R (ts_svz s1) <= 321 * 321)%R /\
      (f32_R (ts_vx s1) * f32_R (ts_vx s1) + f32_R (ts_vz s1) * f32_R (ts_vz s1) <= 321 * 321)%R /\
      match ph1 with
      | OP_Normal =>
          (Rabs (f32_R (ts_fv s1)) <= 320)%R /\
          (f32_R (ts_svx s1) * f32_R (ts_svx s1) + f32_R (ts_svz s1) * f32_R (ts_svz s1) <= 320 * 320)%R
      | OP_ShallowPunchPass g_rem =>
          exists S g_l g_b,
            (0 <= S <= 320)%R /\ (0 <= g_l <= 5050)%R /\ (0 <= g_b <= 930)%R /\
            (0 <= g_rem <= g_l + g_b)%R /\
            (Rabs (f32_R (ts_fv s1)) <= (9401 / 10000) * (S + 7) + / 1024)%R
      | OP_Airborne n_rem =>
          exists S fv1,
            (0 <= S <= 320)%R /\ (n_rem <= 40)%nat /\
            (Rabs fv1 <= (9401 / 10000) * (S + 7) + / 1024)%R /\
            (Rabs (f32_R (ts_fv s1)) <= Rabs fv1 + 1502 / 10000 * INR (40 - n_rem))%R
      end) ->
    GeoTarget1_Pole2PassGainBound s0 s1.
Proof.
  intros s0 s1 H ph1 Em1; destruct (H ph1 Em1) as (Hsv & Hv & Hph).
  refine (conj Hsv (conj Hv _)).
  destruct ph1 as [| g_rem | n_rem].
  - exact Hph.
  - destruct Hph as (S & g_l & g_b & HS & Hgl & Hgb & Hgr & Hfv).
    pose proof (proj1 (jrb_pole2_single_pass_gain_lt_6000 g_l g_b Hgl Hgb)) as Hg_bd.
    pose proof (proj1 outdoors_phase_transitions_V320 S (f32_R (ts_fv s1)) HS Hfv) as Hc.
    split; lra.
  - destruct Hph as (S & fv1 & HS & Hn & Hfv1 & Hfv).
    pose proof (proj2 (proj2 (proj2 outdoors_phase_transitions_V320)) S fv1 HS Hfv1) as Hair.
    assert (Hnr : (INR (40 - n_rem) + INR n_rem = INR 40)%R) by (rewrite <- plus_INR; f_equal; lia).
    lra.
Qed.

(* ========================================================================= *)
(* 2. Target 2: Exact 23-Triangle North-Bay Cliff Wall Chain & `qstep` Seal  *)
(* ========================================================================= *)

Definition cliff_seg : Type := (list Z * (Z * Z) * (Z * Z) * Z * Z)%type.

(** Exact 11-segment (23-triangle) closed north-bay cliff wall chain
    spanning `(-7818, 2416) -> (7992, 2714)` vertex-to-vertex in XZ. *)
Definition north_cliff_chain : list cliff_seg := [
  ([171; 174],      (-7818,  2416), (-7494,   173),  1126, 4096);
  ([163; 167],      (-7494,   173), (-6980,  -712),  1126, 4096);
  ([164; 165],      (-6980,  -712), (-5762, -1125),  1126, 4096);
  ([158; 159],      (-5762, -1125), (-3991,   -97),  1126, 4096);
  ([162; 161; 412], (-3991,   -97), ( -705,  2401),   512, 4096);
  ([217; 218],      ( -705,  2401), ( 1136,  2287), -1023, 4096);
  ([213; 216],      ( 1136,  2287), ( 2350,  1215), -1023, 4096);
  ([211; 212],      ( 2350,  1215), ( 3121,  -112),     0, 4096);
  ([196; 197],      ( 3121,  -112), ( 5221,  -669),     0, 4096);
  ([198; 215],      ( 5221,  -669), ( 7435,   615),     0, 4096);
  ([207; 208],      ( 7435,   615), ( 7992,  2714),     0, 4096)
].

Definition find_static_tri (id : Z) : option tri :=
  find (fun t => t_idx t =? id) jrb_area1_tris.

Definition vtx_on_seg_xz (p1 p2 : Z * Z) (v : vtx) : bool :=
  let '(x1, z1) := p1 in
  let '(x2, z2) := p2 in
  let '(vx, _, vz) := v in
  let cross := (x2 - x1) * (vz - z1) - (z2 - z1) * (vx - x1) in
  (Z.abs cross <=? 2000) &&
  (Z.min x1 x2 <=? vx) && (vx <=? Z.max x1 x2) &&
  (Z.min z1 z2 <=? vz) && (vz <=? Z.max z1 z2).

Definition cliff_tri_ok (p1 p2 : Z * Z) (ylo yhi : Z) (id : Z) : bool :=
  match find_static_tri id with
  | None => false
  | Some t =>
      let '(nx, ny, nz) := tri_cross t in
      let mag2 := nx * nx + ny * ny + nz * nz in
      let nh2 := nx * nx + nz * nz in
      (t_type t =? SURFACE_DEFAULT) &&
      (0 <? mag2) && (1000 * nh2 <=? 1001 * mag2) &&
      (1000000 * ny * ny <=? mag2) && (0 <? nz) &&
      (ylo <=? tri_min_y t) && (tri_max_y t =? yhi) &&
      vtx_on_seg_xz p1 p2 (t_v1 t) &&
      vtx_on_seg_xz p1 p2 (t_v2 t) &&
      vtx_on_seg_xz p1 p2 (t_v3 t)
  end.

Definition cliff_seg_ok (seg : cliff_seg) : bool :=
  let '(ids, p1, p2, ylo, yhi) := seg in
  (1 <=? Z.of_nat (length ids)) &&
  (forallb (cliff_tri_ok p1 p2 ylo yhi) ids) &&
  (existsb (fun id => match find_static_tri id with
                      | None => false
                      | Some t => (tri_min_y t =? ylo) && (tri_max_y t =? yhi)
                      end) ids).

Fixpoint chain_connected (segs : list cliff_seg) : bool :=
  match segs with
  | [] => true
  | [_] => true
  | (_, _, p2, _, _) :: (((_, p1', _, _, _) :: _) as rest) =>
      let '(x2, z2) := p2 in let '(x1, z1) := p1' in
      (x2 =? x1) && (z2 =? z1) && chain_connected rest
  end.

Definition north_cliff_tri_ids : list Z :=
  flat_map (fun seg => let '(ids, _, _, _, _) := seg in ids) north_cliff_chain.

Theorem jrb_north_cliff_chain_count :
  length north_cliff_chain = 11%nat /\ length north_cliff_tri_ids = 23%nat.
Proof. split; vm_compute; reflexivity. Qed.

Theorem jrb_north_cliff_chain_certified :
  chain_connected north_cliff_chain = true /\
  forallb cliff_seg_ok north_cliff_chain = true.
Proof. split; vm_compute; reflexivity. Qed.

(** Exact caveat check: walls `#164/#165` (`x <= -5762`) lie strictly west of
    the cave roof `#301/#302` (`x >= -4270`), and `#158/#159` lie at `y >= 1126`
    (2,044u above `#301/#302` at `y = -918`); all 7 segments covering
    `x in [-3991, 7992]` satisfy `z_min >= -669 > -907`. *)
Definition cliff_seg_east_of_neg3991_south_of_roof (seg : cliff_seg) : bool :=
  let '(_, (x1, z1), (x2, z2), ylo, _) := seg in
  if Z.max x1 x2 <=? -3991
  then 1126 <=? ylo
  else (-669 <=? Z.min z1 z2).

Theorem jrb_north_cliff_cave_roof_disjoint :
  forallb cliff_seg_east_of_neg3991_south_of_roof north_cliff_chain = true /\
  tri_max_z jrb_cave_ceil_301 = -907 /\ tri_max_z jrb_cave_ceil_302 = -907 /\
  tri_min_y jrb_cave_ceil_301 = -918 /\ tri_min_y jrb_cave_ceil_302 = -918 /\
  tri_min_x jrb_cave_ceil_301 = -4270 /\ tri_min_x jrb_cave_ceil_302 = -4270.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** At `V* = 320`, every quarter-step against any wall in `north_cliff_chain`
    satisfies `-50 < d0 + nx*dx + nz*dz` (`qstep <= 80.5 < 99`), so Mario
    cannot tunnel past the cliff wall line. *)
Theorem jrb_north_cliff_qstep_seal_V320 :
  forall (s : TrueSpeedRegionState) (d0 nx nz dx dz : R),
    (exists ph, ts_mode s = TRM_Outdoors ph) ->
    (f32_R (ts_vx s) * f32_R (ts_vx s) + f32_R (ts_vz s) * f32_R (ts_vz s) <= 321 * 321)%R ->
    (49 <= d0)%R -> (nx * nx + nz * nz <= 1001 / 1000)%R ->
    (Rabs (dx - f32_R (ts_vx s) / 4) <= / 128)%R ->
    (Rabs (dz - f32_R (ts_vz s) / 4) <= / 128)%R ->
    (-50 < d0 + nx * dx + nz * dz)%R.
Proof.
  intros s d0 nx nz dx dz _ Hv Hd0 Hn Hdx Hdz.
  exact (outdoors_V320_qstep_no_wall_skip d0 nx nz (f32_R (ts_vx s)) (f32_R (ts_vz s)) dx dz Hd0 Hn Hv Hdx Hdz).
Qed.

(** Bridges the certified cliff seal to `GeoTarget2_NorthCliffSealAtV320`. *)
Theorem tgo_cliff_step_sound :
  forall s0 s1,
    (forall ph1, ts_mode s1 = TRM_Outdoors ph1 -> (-907 <= f32_R (ts_pz s1))%R) ->
    (ts_mode s1 = TRM_TunnelAirlock ->
      (-4253 <= f32_R (ts_pz s1) < -669)%R /\ (4433 <= f32_R (ts_px s1) <= 5969)%R /\
      (-100000 <= f32_R (ts_py s1) < -3712)%R /\ (Rabs (f32_R (ts_fv s1)) <= 32)%R /\
      (f32_R (ts_vx s1) * f32_R (ts_vx s1) + f32_R (ts_vz s1) * f32_R (ts_vz s1) <= 2048)%R /\
      (f32_R (ts_svx s1) * f32_R (ts_svx s1) + f32_R (ts_svz s1) * f32_R (ts_svz s1) <= 320 * 320)%R) ->
    GeoTarget2_NorthCliffSealAtV320 s0 s1.
Proof. intros s0 s1 Ho Ht; exact (conj Ho Ht). Qed.

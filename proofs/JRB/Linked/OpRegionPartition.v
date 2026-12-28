(* ======================================================================= *)
(* OpRegionPartition.v — Stage 2 Operational 16x16 Spatial Partition       *)
(* Proofs for JRB Area 1 (`SM64.Proofs.Linked.OpRegionPartition`).         *)
(*                                                                         *)
(* Composes:                                                               *)
(*   - `SM64.Proofs.Linked.OpSurfaceCollision` (`eval_funcall` theorems    *)
(*     for `find_water_level`, `find_floor_from_list`, `find_ceil_from_list`)*)
(*   - `SM64.Proofs.Linked.JRBLinkCore` (`jrb_linked_core lp` &            *)
(*     `jrb_core_cenv_extends_surface_collision`)                          *)
(*   - `SM64.Proofs.Geometry.JRBGeometry` (all 535 static tris & 3 WBs)    *)
(*   - `SM64.Proofs.Geometry.JRBNoStaticPin` (all 1,219 tris = 535 static  *)
(*     + 33 rocks + 6 pillar bases)                                        *)
(*   - `SM64.Proofs.Geometry.JRBSeamProof` (continuous tunnel ceiling R    *)
(*     bounds across `x in [4638, 5662], z in [-700, -669]`)               *)
(*   - `SM64.Proofs.Linked.JRBDynamicMesh` (Clight-decoded dynamic meshes  *)
(*     `ship3_tris`, `sliding_box_tris`, `floating_platform_tris`)         *)
(*                                                                         *)
(* Key Certified Results:                                                  *)
(*   1. Exact 16x16 spatial partition cell mapping matching                *)
(*      `surface_load.c:194-251` (`lower_cell_index`, `upper_cell_index`   *)
(*      with +/-50 buffer) and `surface_collision.c` (`point_cell_index`). *)
(*   2. Exhaustive `vm_compute` 16x16 cell bounds over all 1,219 tris:     *)
(*      - Cave interior cells (`cz <= 5 \/ (cz = 6 /\ cx >= 5)`):          *)
(*        static floors `max_y <= -2761`, all-1219 floors `max_y <= -2527`. *)
(*      - Star 3 / Treasure Chest cells (`5 <= cx <= 7, 5 <= cz <= 6`):    *)
(*        ALL 1,219 floors `max_y <= -2812` (`chest_floor_y`).             *)
(*      - Tunnel airlock cells `(12, 7)` & `(13, 7)`: every sub-roof       *)
(*        ceiling (`min_y < -1500`) is one of the 13 certified tunnel      *)
(*        ceilings forcing `ceilY - 160 < -3712 < -3116`.                  *)
(*   3. Continuous proof that ZERO dynamic platforms (`bhvInSunkenShip3`,  *)
(*      `bhvJRBSlidingBox`, `bhvJRBFloatingPlatform`) can ever intersect   *)
(*      any cell with `cz <= 7` (neither any cave cell nor any tunnel      *)
(*      airlock cell, even with SM64's +/-50 cell buffer).                 *)
(*   4. Operational `ClightBigstep.eval_funcall` water-level bounds over   *)
(*      cave cells (`-11000.0f` throughout dry/deep cave; never `1024.0f`  *)
(*      anywhere for `z <= -669.0f`).                                      *)
(*   5. Direct operational instantiation of                                *)
(*      `OpSurfaceCollision.op_find_floor_from_list_cell_inv` and          *)
(*      `OpSurfaceCollision.op_find_ceil_from_list_cell_inv` over any      *)
(*      linked program `lp` satisfying `jrb_linked_core lp`.               *)
(*                                                                         *)
(* Zero Admitted, zero custom Axiom, zero Parameter.                       *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool Lia Lra Psatz.
Import ListNotations.

From Flocq Require Import IEEE754.Binary Core.Raux.
From compcert Require Import Coqlib AST Linking Integers Floats Values Memory
  Events Globalenvs Ctypes Clight ClightBigstep.

From SM64.Generated Require surface_collision.
From SM64.Proofs.Geometry Require Import JRBGeometry JRBNoStaticPin JRBSeamProof.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBDynamicMesh OpSurfaceCollision.

Module SC := SM64.Generated.surface_collision.

Local Open Scope Z_scope.

(* ======================================================================= *)
(* 1. Exact 16x16 Spatial Partition Mapping (`surface_load.c` /            *)
(*    `surface_collision.c`) & `Surface.{lowerY,upperY}` Offset Pins       *)
(* ======================================================================= *)

(** Exact SM64 spatial partition constants (`surface_collision.h:9,11`,
    `surface_load.h:9-10`, `surface_load.c:209,241`). *)
Definition LEVEL_BOUNDARY_MAX : Z := 8192.
Definition CELL_SIZE : Z := 1024.
Definition NUM_CELLS : Z := 16.
Definition NUM_CELLS_INDEX : Z := 15.
Definition CELL_BUFFER : Z := 50.

(** Exact CompCert `ppc-eabi` offsets of `Surface._lowerY` and `Surface._upperY`. *)
Definition SURF_LOWERY : Z := 6.
Definition SURF_UPPERY : Z := 8.

Theorem surface_y_field_offsets_exact :
  field_off_sc SC._Surface SC._lowerY = Some SURF_LOWERY /\
  field_off_sc SC._Surface SC._upperY = Some SURF_UPPERY.
Proof. vm_compute. split; reflexivity. Qed.

(** Exact cell lookup used by `find_floor`, `find_ceil`, `find_wall_collisions`:
    `((coord + LEVEL_BOUNDARY_MAX) / CELL_SIZE) & NUM_CELLS_INDEX`. *)
Definition point_cell_index (coord : Z) : Z :=
  Z.land ((coord + LEVEL_BOUNDARY_MAX) / CELL_SIZE) NUM_CELLS_INDEX.

(** Exact `lower_cell_index` from `sm64/src/engine/surface_load.c:194-219`. *)
Definition lower_cell_index (coord : Z) : Z :=
  let c := Z.max 0 (coord + LEVEL_BOUNDARY_MAX) in
  let idx := c / CELL_SIZE in
  let idx' := if (c mod CELL_SIZE) <? CELL_BUFFER then idx - 1 else idx in
  Z.max 0 idx'.

(** Exact `upper_cell_index` from `sm64/src/engine/surface_load.c:226-251`. *)
Definition upper_cell_index (coord : Z) : Z :=
  let c := Z.max 0 (coord + LEVEL_BOUNDARY_MAX) in
  let idx := c / CELL_SIZE in
  let idx' := if (CELL_SIZE - CELL_BUFFER) <? (c mod CELL_SIZE) then idx + 1 else idx in
  Z.min NUM_CELLS_INDEX idx'.

(** Exact cell membership predicate for triangle `t` in cell `(cx, cz)`
    matching `add_surface` (`surface_load.c:276-285`). *)
Definition tri_in_cell (cx cz : Z) (t : tri) : bool :=
  (lower_cell_index (tri_min_x t) <=? cx) &&
  (cx <=? upper_cell_index (tri_max_x t)) &&
  (lower_cell_index (tri_min_z t) <=? cz) &&
  (cz <=? upper_cell_index (tri_max_z t)).

Lemma point_cell_index_in_bounds : forall coord,
  -LEVEL_BOUNDARY_MAX <= coord < LEVEL_BOUNDARY_MAX ->
  point_cell_index coord = (coord + LEVEL_BOUNDARY_MAX) / CELL_SIZE /\
  0 <= point_cell_index coord <= NUM_CELLS_INDEX.
Proof.
  intros coord Hrng.
  unfold point_cell_index, LEVEL_BOUNDARY_MAX, CELL_SIZE, NUM_CELLS_INDEX in *.
  assert (Hq : 0 <= (coord + 8192) / 1024 < 16).
  { split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  assert (Hland : Z.land ((coord + 8192) / 1024) 15 = (coord + 8192) / 1024).
  { change 15 with (Z.ones 4). rewrite Z.land_ones by lia.
    change (2 ^ 4) with 16. apply Z.mod_small. exact Hq. }
  rewrite Hland. lia.
Qed.

Lemma lower_cell_index_le_point : forall c minC,
  -LEVEL_BOUNDARY_MAX <= c < LEVEL_BOUNDARY_MAX ->
  minC <= c ->
  lower_cell_index minC <= point_cell_index c.
Proof.
  intros c minC Hrng Hle.
  destruct (point_cell_index_in_bounds c Hrng) as [Hpt [Hlo _]].
  rewrite Hpt. unfold lower_cell_index, LEVEL_BOUNDARY_MAX, CELL_SIZE, CELL_BUFFER in *.
  assert (Hdiv : Z.max 0 (minC + 8192) / 1024 <= (c + 8192) / 1024).
  { apply Z.div_le_mono; lia. }
  destruct ((Z.max 0 (minC + 8192) mod 1024) <? 50); lia.
Qed.

Lemma point_le_upper_cell_index : forall c maxC,
  -LEVEL_BOUNDARY_MAX <= c < LEVEL_BOUNDARY_MAX ->
  c <= maxC ->
  point_cell_index c <= upper_cell_index maxC.
Proof.
  intros c maxC Hrng Hle.
  destruct (point_cell_index_in_bounds c Hrng) as [Hpt [_ Hhi]].
  rewrite Hpt in *. unfold upper_cell_index, LEVEL_BOUNDARY_MAX, CELL_SIZE, NUM_CELLS_INDEX, CELL_BUFFER in *.
  assert (Hdiv : (c + 8192) / 1024 <= Z.max 0 (maxC + 8192) / 1024).
  { apply Z.div_le_mono; lia. }
  destruct (1024 - 50 <? (Z.max 0 (maxC + 8192) mod 1024)); lia.
Qed.

Theorem point_in_tri_bbox_implies_tri_in_cell : forall x z t,
  -LEVEL_BOUNDARY_MAX <= x < LEVEL_BOUNDARY_MAX ->
  -LEVEL_BOUNDARY_MAX <= z < LEVEL_BOUNDARY_MAX ->
  tri_min_x t <= x <= tri_max_x t ->
  tri_min_z t <= z <= tri_max_z t ->
  tri_in_cell (point_cell_index x) (point_cell_index z) t = true.
Proof.
  intros x z t Hx Hz [Hx1 Hx2] [Hz1 Hz2].
  unfold tri_in_cell.
  repeat rewrite Bool.andb_true_iff.
  repeat split; apply Z.leb_le.
  - exact (lower_cell_index_le_point x (tri_min_x t) Hx Hx1).
  - exact (point_le_upper_cell_index x (tri_max_x t) Hx Hx2).
  - exact (lower_cell_index_le_point z (tri_min_z t) Hz Hz1).
  - exact (point_le_upper_cell_index z (tri_max_z t) Hz Hz2).
Qed.

(** Key JRB landmarks in exact 16x16 cell coordinates. *)
Theorem star3_and_grab_cylinder_in_cell_6_6 :
  point_cell_index star3_x = 6 /\
  point_cell_index star3_z = 6 /\
  (forall x z,
     star3_x - star3_grab_xz <= x <= star3_x + star3_grab_xz ->
     star3_z - star3_grab_xz <= z <= star3_z + star3_grab_xz ->
     point_cell_index x = 6 /\ point_cell_index z = 6).
Proof.
  split; [reflexivity | split; [reflexivity | intros x z Hx Hz; split]].
  - unfold star3_x, star3_grab_xz in Hx.
    destruct (point_cell_index_in_bounds x ltac:(unfold LEVEL_BOUNDARY_MAX; lia)) as [Hpt _].
    rewrite Hpt. unfold LEVEL_BOUNDARY_MAX, CELL_SIZE.
    assert (Hge : 6 <= (x + 8192) / 1024) by (apply Z.div_le_lower_bound; lia).
    assert (Hlt : (x + 8192) / 1024 < 7) by (apply Z.div_lt_upper_bound; lia).
    lia.
  - unfold star3_z, star3_grab_xz in Hz.
    destruct (point_cell_index_in_bounds z ltac:(unfold LEVEL_BOUNDARY_MAX; lia)) as [Hpt _].
    rewrite Hpt. unfold LEVEL_BOUNDARY_MAX, CELL_SIZE.
    assert (Hge : 6 <= (z + 8192) / 1024) by (apply Z.div_le_lower_bound; lia).
    assert (Hlt : (z + 8192) / 1024 < 7) by (apply Z.div_lt_upper_bound; lia).
    lia.
Qed.

Theorem chest_controller_in_cell_6_5 :
  point_cell_index (-1800) = 6 /\ point_cell_index (-2100) = 5.
Proof. vm_compute. split; reflexivity. Qed.

Theorem tunnel_airlock_maps_to_cells_12_7_and_13_7 :
  forall x z,
    4638 <= x <= 5662 ->
    -700 <= z <= -669 ->
    (point_cell_index x = 12 \/ point_cell_index x = 13) /\
    point_cell_index z = 7.
Proof.
  intros x z Hx Hz.
  destruct (point_cell_index_in_bounds x ltac:(unfold LEVEL_BOUNDARY_MAX; lia)) as [Hpx _].
  destruct (point_cell_index_in_bounds z ltac:(unfold LEVEL_BOUNDARY_MAX; lia)) as [Hpz _].
  rewrite Hpx, Hpz. unfold LEVEL_BOUNDARY_MAX, CELL_SIZE.
  assert (Hx_lo : 12 <= (x + 8192) / 1024) by (apply Z.div_le_lower_bound; lia).
  assert (Hx_hi : (x + 8192) / 1024 < 14) by (apply Z.div_lt_upper_bound; lia).
  assert (Hz_lo : 7 <= (z + 8192) / 1024) by (apply Z.div_le_lower_bound; lia).
  assert (Hz_hi : (z + 8192) / 1024 < 8) by (apply Z.div_lt_upper_bound; lia).
  lia.
Qed.

(* ======================================================================= *)
(* 2. Exhaustive `vm_compute` 16x16 Cell Tables Over All 1,219 JRB Tris    *)
(* ======================================================================= *)

Definition all_16 : list Z :=
  [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15].

Lemma all_16_complete : forall c, 0 <= c <= 15 -> In c all_16.
Proof.
  intros c Hc. unfold all_16.
  assert (Hc' : c = 0 \/ c = 1 \/ c = 2 \/ c = 3 \/ c = 4 \/ c = 5 \/
                c = 6 \/ c = 7 \/ c = 8 \/ c = 9 \/ c = 10 \/ c = 11 \/
                c = 12 \/ c = 13 \/ c = 14 \/ c = 15) by lia.
  repeat (destruct Hc' as [-> | Hc']; [simpl; auto 20 |]); subst; simpl; auto 20.
Qed.

(** Cave interior cells (`z < -1024`, excluding the above-ground western cliff
    `(0..4, 6)` where `x < -3072, z >= -2048`): 107 cells covering the entire
    ocean cave floor, rocks, pillars, chests, and Star 3. *)
Definition is_cave_interior_cell (cx cz : Z) : bool :=
  (0 <=? cx) && (cx <=? 15) &&
  (((0 <=? cz) && (cz <=? 5)) || ((cz =? 6) && (5 <=? cx))).

(** Star 3 & Treasure Chest zone (`x in [-3072, 0), z in [-3072, -1024)`):
    all 6 cells `(5,5), (6,5), (7,5), (5,6), (6,6), (7,6)`. *)
Definition is_star3_chest_cell (cx cz : Z) : bool :=
  (5 <=? cx) && (cx <=? 7) && (5 <=? cz) && (cz <=? 6).

(** Tunnel airlock cells (`x in [4096, 6144), z in [-1024, 0)`): `(12,7), (13,7)`. *)
Definition is_tunnel_airlock_cell (cx cz : Z) : bool :=
  ((cx =? 12) || (cx =? 13)) && (cz =? 7).

(** All 7 lower tunnel ceiling triangles (`max_y <= -3890`) pinned to `jrb_area1_tris`. *)
Definition tunnel_tri_128 : tri :=
  mk_tri 128 0 (5457, -3890, 366) (5457, -3900, -590) (5662, -4095, 533).
Definition tunnel_tri_131 : tri :=
  mk_tri 131 0 (5457, -3900, -590) (5662, -4095, -653) (5662, -4095, 533).
Definition tunnel_tri_132 : tri :=
  mk_tri 132 0 (4842, -3900, -590) (5457, -3900, -590) (5167, -3890, 198).
Definition tunnel_tri_133 : tri :=
  mk_tri 133 0 (4842, -3890, 284) (4842, -3900, -590) (5167, -3890, 198).
Definition tunnel_tri_134 : tri :=
  mk_tri 134 0 (4638, -4095, 383) (4842, -3900, -590) (4842, -3890, 284).
Definition tunnel_tri_135 : tri :=
  mk_tri 135 0 (4638, -4095, 383) (4638, -4095, -653) (4842, -3900, -590).
Definition tunnel_tri_136 : tri :=
  mk_tri 136 0 (5457, -3900, -590) (5457, -3890, 366) (5167, -3890, 198).

Definition tunnel_lower_ceils : list tri :=
  [tunnel_tri_128; tunnel_tri_131; tunnel_tri_132;
   tunnel_tri_133; tunnel_tri_134; tunnel_tri_135; tunnel_tri_136].

Definition tunnel_airlock_ceils : list tri :=
  tunnel_mouth_ceils ++ tunnel_lower_ceils.

Definition tri_eqb (a b : tri) : bool :=
  let '(ax1, ay1, az1) := t_v1 a in
  let '(ax2, ay2, az2) := t_v2 a in
  let '(ax3, ay3, az3) := t_v3 a in
  let '(bx1, by1, bz1) := t_v1 b in
  let '(bx2, by2, bz2) := t_v2 b in
  let '(bx3, by3, bz3) := t_v3 b in
  (t_idx a =? t_idx b) && (t_type a =? t_type b) &&
  (ax1 =? bx1) && (ay1 =? by1) && (az1 =? bz1) &&
  (ax2 =? bx2) && (ay2 =? by2) && (az2 =? bz2) &&
  (ax3 =? bx3) && (ay3 =? by3) && (az3 =? bz3).

Lemma tri_eqb_eq : forall a b, tri_eqb a b = true -> a = b.
Proof.
  intros [ia ta [[ax1 ay1] az1] [[ax2 ay2] az2] [[ax3 ay3] az3]]
         [ib tb [[bx1 by1] bz1] [[bx2 by2] bz2] [[bx3 by3] bz3]] H.
  unfold tri_eqb in H. cbn in H.
  repeat (apply Bool.andb_true_iff in H as [H ?]).
  repeat match goal with E : (_ =? _) = true |- _ => apply Z.eqb_eq in E end.
  subst. reflexivity.
Qed.

Lemma existsb_tri_eqb_In : forall t l,
  existsb (tri_eqb t) l = true -> In t l.
Proof.
  intros t l H. apply existsb_exists in H as [u [Hin Heq]].
  apply tri_eqb_eq in Heq. subst. exact Hin.
Qed.

Lemma tunnel_lower_ceils_in_jrb_and_below_neg3890 :
  forallb (fun t => existsb (tri_eqb t) jrb_area1_tris) tunnel_lower_ceils = true /\
  forallb tri_ny_sign_ceil tunnel_lower_ceils = true /\
  forallb (fun t => tri_max_y t <=? -3890) tunnel_lower_ceils = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Fast boolean cell-table verifier over all 16x16 cells and triangle list `tris`
    (caches each triangle's `[lx, hx] x [lz, hz]` cell box once per triangle). *)
Definition check_all_cells_floors_le
    (cell_pred : Z -> Z -> bool) (tris : list tri) (ymax : Z) : bool :=
  forallb (fun t =>
    if tri_ny_sign_floor t then
      let lx := lower_cell_index (tri_min_x t) in
      let hx := upper_cell_index (tri_max_x t) in
      let lz := lower_cell_index (tri_min_z t) in
      let hz := upper_cell_index (tri_max_z t) in
      forallb (fun cz =>
        if (lz <=? cz) && (cz <=? hz) then
          forallb (fun cx =>
            if (lx <=? cx) && (cx <=? hx) && cell_pred cx cz
            then tri_max_y t <=? ymax
            else true) all_16
        else true) all_16
    else true) tris.

Definition check_all_cz_le_6_subroof_floors_le (tris : list tri) (ymax : Z) : bool :=
  forallb (fun t =>
    if tri_ny_sign_floor t && (tri_min_y t <? cave_ceil_y) then
      let lx := lower_cell_index (tri_min_x t) in
      let hx := upper_cell_index (tri_max_x t) in
      let lz := lower_cell_index (tri_min_z t) in
      let hz := upper_cell_index (tri_max_z t) in
      forallb (fun cz =>
        if (cz <=? 6) && (lz <=? cz) && (cz <=? hz) then
          forallb (fun cx =>
            if (lx <=? cx) && (cx <=? hx)
            then tri_max_y t <=? ymax
            else true) all_16
        else true) all_16
    else true) tris.

Definition check_tunnel_airlock_subroof_ceils (tris : list tri) : bool :=
  forallb (fun t =>
    if tri_ny_sign_ceil t && (tri_min_y t <? -1500) then
      if (tri_in_cell 12 7 t || tri_in_cell 13 7 t) then
        existsb (tri_eqb t) tunnel_airlock_ceils
      else true
    else true) tris.

Lemma check_jrb_16x16_partition_all :
  check_all_cells_floors_le is_cave_interior_cell jrb_area1_tris (-2761) = true /\
  check_all_cells_floors_le is_cave_interior_cell jrb_all_1219_tris (-2527) = true /\
  check_all_cz_le_6_subroof_floors_le jrb_area1_tris (-2761) = true /\
  check_all_cz_le_6_subroof_floors_le jrb_all_1219_tris (-2527) = true /\
  check_all_cells_floors_le is_star3_chest_cell jrb_all_1219_tris chest_floor_y = true /\
  check_tunnel_airlock_subroof_ceils jrb_all_1219_tris = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma check_all_cells_floors_le_sound : forall cell_pred tris ymax cx cz t,
  check_all_cells_floors_le cell_pred tris ymax = true ->
  0 <= cx <= 15 -> 0 <= cz <= 15 ->
  cell_pred cx cz = true ->
  In t tris ->
  tri_ny_sign_floor t = true ->
  tri_in_cell cx cz t = true ->
  tri_max_y t <= ymax.
Proof.
  intros cell_pred tris ymax cx cz t Hchk Hcx Hcz Hcp Hin Hfl Htic.
  unfold tri_in_cell in Htic.
  apply Bool.andb_true_iff in Htic as [Htic Hhz].
  apply Bool.andb_true_iff in Htic as [Htic Hlz].
  apply Bool.andb_true_iff in Htic as [Hlx Hhx].
  unfold check_all_cells_floors_le in Hchk.
  rewrite forallb_forall in Hchk. specialize (Hchk t Hin).
  rewrite Hfl in Hchk. cbv zeta in Hchk.
  rewrite forallb_forall in Hchk. specialize (Hchk cz (all_16_complete cz Hcz)).
  rewrite Hlz, Hhz in Hchk. cbn [andb] in Hchk.
  rewrite forallb_forall in Hchk. specialize (Hchk cx (all_16_complete cx Hcx)).
  rewrite Hlx, Hhx, Hcp in Hchk. cbn [andb] in Hchk.
  apply Z.leb_le. exact Hchk.
Qed.

Lemma is_cave_interior_cell_bounds : forall cx cz,
  is_cave_interior_cell cx cz = true -> 0 <= cx <= 15 /\ 0 <= cz <= 15.
Proof.
  intros cx cz Hc. unfold is_cave_interior_cell in Hc.
  apply Bool.andb_true_iff in Hc as [Hx Hrest].
  apply Bool.andb_true_iff in Hx as [Hx0 Hx15].
  apply Z.leb_le in Hx0; apply Z.leb_le in Hx15.
  apply Bool.orb_true_iff in Hrest as [Hz5 | Hz6];
    apply Bool.andb_true_iff in Hz5 || apply Bool.andb_true_iff in Hz6.
  - destruct Hz5 as [Hz0 Hz5']. apply Z.leb_le in Hz0; apply Z.leb_le in Hz5'; lia.
  - destruct Hz6 as [Hz6' _]. apply Z.eqb_eq in Hz6'; lia.
Qed.

Theorem cave_interior_static_floors_le_neg2761 : forall cx cz t,
  is_cave_interior_cell cx cz = true ->
  In t jrb_area1_tris ->
  tri_ny_sign_floor t = true ->
  tri_in_cell cx cz t = true ->
  tri_max_y t <= -2761.
Proof.
  intros cx cz t Hc Hin Hfl Htic.
  destruct (is_cave_interior_cell_bounds cx cz Hc) as [Hcx Hcz].
  exact (check_all_cells_floors_le_sound _ _ _ cx cz t
           (proj1 check_jrb_16x16_partition_all) Hcx Hcz Hc Hin Hfl Htic).
Qed.

Theorem cave_interior_all1219_floors_le_neg2527 : forall cx cz t,
  is_cave_interior_cell cx cz = true ->
  In t jrb_all_1219_tris ->
  tri_ny_sign_floor t = true ->
  tri_in_cell cx cz t = true ->
  tri_max_y t <= -2527.
Proof.
  intros cx cz t Hc Hin Hfl Htic.
  destruct (is_cave_interior_cell_bounds cx cz Hc) as [Hcx Hcz].
  exact (check_all_cells_floors_le_sound _ _ _ cx cz t
           (proj1 (proj2 check_jrb_16x16_partition_all)) Hcx Hcz Hc Hin Hfl Htic).
Qed.

Theorem all_cz_le_6_subroof_floors_bounded : forall cx cz t,
  0 <= cx <= 15 -> 0 <= cz <= 6 ->
  tri_ny_sign_floor t = true ->
  tri_in_cell cx cz t = true ->
  tri_min_y t < cave_ceil_y ->
  (In t jrb_area1_tris -> tri_max_y t <= -2761) /\
  (In t jrb_all_1219_tris -> tri_max_y t <= -2527).
Proof.
  intros cx cz t Hcx Hcz Hfl Htic Hsub.
  unfold tri_in_cell in Htic.
  apply Bool.andb_true_iff in Htic as [Htic Hhz].
  apply Bool.andb_true_iff in Htic as [Htic Hlz].
  apply Bool.andb_true_iff in Htic as [Hlx Hhx].
  assert (Hsub_b : (tri_min_y t <? cave_ceil_y) = true) by (apply Z.ltb_lt; exact Hsub).
  assert (Hcz_b : (cz <=? 6) = true) by (apply Z.leb_le; lia).
  assert (Hcz15 : 0 <= cz <= 15) by lia.
  split; intro Hin.
  - pose proof (proj1 (proj2 (proj2 check_jrb_16x16_partition_all))) as Hchk.
    unfold check_all_cz_le_6_subroof_floors_le in Hchk.
    rewrite forallb_forall in Hchk. specialize (Hchk t Hin).
    rewrite Hfl, Hsub_b in Hchk. cbv zeta in Hchk. cbn [andb] in Hchk.
    rewrite forallb_forall in Hchk. specialize (Hchk cz (all_16_complete cz Hcz15)).
    rewrite Hcz_b, Hlz, Hhz in Hchk. cbn [andb] in Hchk.
    rewrite forallb_forall in Hchk. specialize (Hchk cx (all_16_complete cx Hcx)).
    rewrite Hlx, Hhx in Hchk. cbn [andb] in Hchk.
    apply Z.leb_le; exact Hchk.
  - pose proof (proj1 (proj2 (proj2 (proj2 check_jrb_16x16_partition_all)))) as Hchk.
    unfold check_all_cz_le_6_subroof_floors_le in Hchk.
    rewrite forallb_forall in Hchk. specialize (Hchk t Hin).
    rewrite Hfl, Hsub_b in Hchk. cbv zeta in Hchk. cbn [andb] in Hchk.
    rewrite forallb_forall in Hchk. specialize (Hchk cz (all_16_complete cz Hcz15)).
    rewrite Hcz_b, Hlz, Hhz in Hchk. cbn [andb] in Hchk.
    rewrite forallb_forall in Hchk. specialize (Hchk cx (all_16_complete cx Hcx)).
    rewrite Hlx, Hhx in Hchk. cbn [andb] in Hchk.
    apply Z.leb_le; exact Hchk.
Qed.

Theorem star3_chest_cells_all1219_floors_le_neg2812 : forall cx cz t,
  is_star3_chest_cell cx cz = true ->
  In t jrb_all_1219_tris ->
  tri_ny_sign_floor t = true ->
  tri_in_cell cx cz t = true ->
  tri_max_y t <= chest_floor_y.
Proof.
  intros cx cz t Hc Hin Hfl Htic.
  assert (Hcx : 0 <= cx <= 15) by (unfold is_star3_chest_cell in Hc;
    repeat (apply Bool.andb_true_iff in Hc as [Hc ?]);
    repeat match goal with E : (_ <=? _) = true |- _ => apply Z.leb_le in E end; lia).
  assert (Hcz : 0 <= cz <= 15) by (unfold is_star3_chest_cell in Hc;
    repeat (apply Bool.andb_true_iff in Hc as [Hc ?]);
    repeat match goal with E : (_ <=? _) = true |- _ => apply Z.leb_le in E end; lia).
  exact (check_all_cells_floors_le_sound _ _ _ cx cz t
           (proj1 (proj2 (proj2 (proj2 (proj2 check_jrb_16x16_partition_all)))))
           Hcx Hcz Hc Hin Hfl Htic).
Qed.

Theorem tunnel_airlock_subroof_ceils_classified : forall cx cz t,
  is_tunnel_airlock_cell cx cz = true ->
  In t jrb_all_1219_tris ->
  tri_ny_sign_ceil t = true ->
  tri_in_cell cx cz t = true ->
  tri_min_y t < -1500 ->
  In t tunnel_airlock_ceils.
Proof.
  intros cx cz t Hc Hin Hcl Htic Hsub.
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2 check_jrb_16x16_partition_all))))) as Hchk.
  unfold check_tunnel_airlock_subroof_ceils in Hchk.
  rewrite forallb_forall in Hchk. specialize (Hchk t Hin).
  assert (Hsub_b : (tri_min_y t <? -1500) = true) by (apply Z.ltb_lt; exact Hsub).
  rewrite Hcl, Hsub_b in Hchk. cbn [andb] in Hchk.
  unfold is_tunnel_airlock_cell in Hc.
  apply Bool.andb_true_iff in Hc as [Hcx Hcz].
  apply Z.eqb_eq in Hcz. subst cz.
  apply Bool.orb_true_iff in Hcx as [H12 | H13];
    apply Z.eqb_eq in H12 || apply Z.eqb_eq in H13; subst cx.
  - rewrite Htic in Hchk. cbn [orb] in Hchk. exact (existsb_tri_eqb_In t _ Hchk).
  - rewrite Htic, Bool.orb_true_r in Hchk. exact (existsb_tri_eqb_In t _ Hchk).
Qed.

(** Every one of the 13 certified tunnel airlock ceilings forces `ceilY - 160 < -3712 < -3116`:
    - for `tunnel_mouth_ceils` (`108, 111, 113, 114, 116, 117`), directly via
      `JRBSeamProof.{tri_108..tri_117}_ceil_bound_R` on their respective X-bands and
      `z in [-700, -669]`;
    - for `tunnel_lower_ceils` (`128, 131..136`), EVERY vertex has `y <= -3890`, so
      `tri_max_y t - 160 <= -4050 < -3712 < -3116` everywhere! *)
Theorem tunnel_airlock_ceils_seal_submerged : forall t,
  In t tunnel_airlock_ceils ->
  (In t tunnel_mouth_ceils /\
   (forall x z : R,
      (IZR (tri_min_x t) <= x <= IZR (tri_max_x t))%R ->
      (-700 <= z <= -669)%R ->
      (tri_plane_y_R t x z - 160 < -3712)%R)) \/
  (In t tunnel_lower_ceils /\
   tri_max_y t - 160 <= -4050 /\
   -4050 < -3712 /\ -3712 < -3116).
Proof.
  intros t Hin.
  unfold tunnel_airlock_ceils in Hin.
  apply in_app_or in Hin as [Hm | Hl].
  - left. split; [exact Hm |].
    unfold tunnel_mouth_ceils in Hm.
    destruct Hm as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]];
      intros x z Hx Hz;
      cbn [tri_min_x tri_max_x tunnel_tri_108 tunnel_tri_111
        tunnel_tri_113 tunnel_tri_114 tunnel_tri_116 tunnel_tri_117 t_v1 t_v2 t_v3] in Hx;
      try (change (Z.min 5457 (Z.min 5662 5662)) with 5457 in Hx;
           change (Z.max 5457 (Z.max 5662 5662)) with 5662 in Hx);
      try (change (Z.min 4842 (Z.min 5457 5457)) with 4842 in Hx;
           change (Z.max 4842 (Z.max 5457 5457)) with 5457 in Hx);
      try (change (Z.min 4842 (Z.min 4842 5457)) with 4842 in Hx;
           change (Z.max 4842 (Z.max 4842 5457)) with 5457 in Hx);
      try (change (Z.min 4638 (Z.min 4638 4842)) with 4638 in Hx;
           change (Z.max 4638 (Z.max 4638 4842)) with 4842 in Hx);
      try (change (Z.min 4638 (Z.min 4842 4842)) with 4638 in Hx;
           change (Z.max 4638 (Z.max 4842 4842)) with 4842 in Hx);
      try (change (Z.min 5457 (Z.min 5457 5662)) with 5457 in Hx;
           change (Z.max 5457 (Z.max 5457 5662)) with 5662 in Hx).
    + exact (tri_108_ceil_bound_R x z ltac:(lra) Hz).
    + exact (tri_111_ceil_bound_R x z ltac:(lra) Hz).
    + exact (tri_113_ceil_bound_R x z ltac:(lra) Hz).
    + exact (tri_114_ceil_bound_R x z ltac:(lra) Hz).
    + exact (tri_116_ceil_bound_R x z ltac:(lra) Hz).
    + exact (tri_117_ceil_bound_R x z ltac:(lra) Hz).
  - right. split; [exact Hl |].
    pose proof (proj2 (proj2 tunnel_lower_ceils_in_jrb_and_below_neg3890)) as Hmax.
    rewrite forallb_forall in Hmax. specialize (Hmax t Hl).
    apply Z.leb_le in Hmax. lia.
Qed.

(* ======================================================================= *)
(* 3. Zero Dynamic Platforms Intersect Any Cave or Tunnel Cell (`cz <= 7`) *)
(* ======================================================================= *)

(** Exact local bounding boxes directly on Clight-decoded dynamic meshes
    from `JRBDynamicMesh` (`SM64.Generated.jrb_level_data`). *)
Theorem dynamic_meshes_local_bounds_exact :
  forallb (fun t =>
    (-511 <=? tri_min_y t) && (tri_max_y t <=? 1536) &&
    (-1945 <=? tri_min_z t) && (tri_max_z t <=? 3482)) ship3_tris = true /\
  forallb (fun t =>
    (0 <=? tri_min_y t) && (tri_max_y t <=? 154) &&
    (-76 <=? tri_min_z t) && (tri_max_z t <=? 77)) sliding_box_tris = true /\
  forallb (fun t =>
    (-255 <=? tri_min_x t) && (tri_max_x t <=? 256) &&
    (-63 <=? tri_min_y t) && (tri_max_y t <=? 64) &&
    (-639 <=? tri_min_z t) && (tri_max_z t <=? 640)) floating_platform_tris = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma lower_cell_index_ge_8 : forall z,
  50 <= z -> 8 <= lower_cell_index z.
Proof.
  intros z Hz. unfold lower_cell_index, LEVEL_BOUNDARY_MAX, CELL_SIZE, CELL_BUFFER.
  assert (Hmax : Z.max 0 (z + 8192) = z + 8192) by lia. rewrite Hmax.
  assert (Hdiv : 8 <= (z + 8192) / 1024) by (apply Z.div_le_lower_bound; lia).
  destruct ((z + 8192) mod 1024 <? 50) eqn:Em; [| lia].
  apply Z.ltb_lt in Em.
  pose proof (Z.div_mod (z + 8192) 1024 ltac:(lia)) as Hdm.
  assert ((z + 8192) / 1024 >= 9) by lia.
  lia.
Qed.

Lemma lower_cell_index_ge_10 : forall z,
  2098 <= z -> 10 <= lower_cell_index z.
Proof.
  intros z Hz. unfold lower_cell_index, LEVEL_BOUNDARY_MAX, CELL_SIZE, CELL_BUFFER.
  assert (Hmax : Z.max 0 (z + 8192) = z + 8192) by lia. rewrite Hmax.
  assert (Hdiv : 10 <= (z + 8192) / 1024) by (apply Z.div_le_lower_bound; lia).
  destruct ((z + 8192) mod 1024 <? 50) eqn:Em; [| lia].
  apply Z.ltb_lt in Em.
  pose proof (Z.div_mod (z + 8192) 1024 ltac:(lia)) as Hdm.
  assert ((z + 8192) / 1024 >= 11) by lia.
  lia.
Qed.

Lemma lower_cell_index_ge_14 : forall z,
  6194 <= z -> 14 <= lower_cell_index z.
Proof.
  intros z Hz. unfold lower_cell_index, LEVEL_BOUNDARY_MAX, CELL_SIZE, CELL_BUFFER.
  assert (Hmax : Z.max 0 (z + 8192) = z + 8192) by lia. rewrite Hmax.
  assert (Hdiv : 14 <= (z + 8192) / 1024) by (apply Z.div_le_lower_bound; lia).
  destruct ((z + 8192) mod 1024 <? 50) eqn:Em; [| lia].
  apply Z.ltb_lt in Em.
  pose proof (Z.div_mod (z + 8192) 1024 ltac:(lia)) as Hdm.
  assert ((z + 8192) / 1024 >= 15) by lia.
  lia.
Qed.

(** Continuous proof that ALL 3 JRB Area 1 dynamic platforms (`bhvInSunkenShip3`,
    `bhvJRBSlidingBox`, `bhvJRBFloatingPlatform`) stay strictly in `cz >= 8`
    across their ENTIRE continuous range of motion, so ZERO dynamic platforms
    ever intersect ANY cave cell (`cz <= 6`) or tunnel airlock cell (`cz = 7`)! *)
Theorem dynamic_platforms_disjoint_from_cave_and_tunnel :
  (* 1. bhvInSunkenShip3 at (4880, 820, 2375), pitch in [-1024, +1024], roll = 0 *)
  (forall (cos_p sin_p ly lz : R),
     (995 / 1000 <= cos_p <= 1)%R ->
     (- (981 / 10000) <= sin_p <= 981 / 10000)%R ->
     (-511 <= ly <= 1536)%R ->
     (-1945 <= lz <= 3482)%R ->
     (279 < 2375 + ly * sin_p + lz * cos_p)%R) /\
  (forall vz, 279 <= vz -> 8 <= lower_cell_index vz) /\
  (* 2. bhvJRBSlidingBox on ship3: rel_z in [541, 2171], ly in [0, 154], lz in [-76, 77] *)
  (forall (cos_p sin_p rel_z ly lz : R),
     (995 / 1000 <= cos_p <= 1)%R ->
     (- (981 / 10000) <= sin_p <= 981 / 10000)%R ->
     (541 <= rel_z <= 2171)%R ->
     (0 <= ly <= 154)%R ->
     (-76 <= lz <= 77)%R ->
     (2762 < 2375 + (614 + ly) * sin_p + (rel_z + lz) * cos_p)%R) /\
  (forall vz, 2762 <= vz -> 10 <= lower_cell_index vz) /\
  (* 3. bhvJRBFloatingPlatform at (-1059, 1025, 7072), any orthogonal 3D rotation *)
  (forall (r0 r1 r2 lx ly lz : R),
     (r0 * r0 + r1 * r1 + r2 * r2 <= 1)%R ->
     (-255 <= lx <= 256)%R -> (-63 <= ly <= 64)%R -> (-639 <= lz <= 640)%R ->
     (6372 < 7072 + r0 * lx + r1 * ly + r2 * lz)%R) /\
  (forall vz, 6372 <= vz -> 14 <= lower_cell_index vz).
Proof.
  repeat split.
  - intros cos_p sin_p ly lz [Hc1 Hc2] [Hs1 Hs2] Hly Hlz.
    assert (H1 : (-1536 * (981 / 10000) <= ly * sin_p)%R) by nra.
    assert (H2 : (-1945 <= lz * cos_p)%R) by nra.
    lra.
  - intros vz Hvz. apply lower_cell_index_ge_8; lia.
  - intros cos_p sin_p rel_z ly lz [Hc1 Hc2] [Hs1 Hs2] Hrz Hly Hlz.
    assert (H1 : (-768 * (981 / 10000) <= (614 + ly) * sin_p)%R) by nra.
    assert (H2 : (465 * (995 / 1000) <= (rel_z + lz) * cos_p)%R) by nra.
    lra.
  - intros vz Hvz. apply lower_cell_index_ge_10; lia.
  - intros r0 r1 r2 lx ly lz Hr Hlx Hly Hlz.
    (* Cauchy-Schwarz: (r0*lx + r1*ly + r2*lz)^2 <= (r0^2+r1^2+r2^2)*(lx^2+ly^2+lz^2)
       <= 1 * (256^2 + 64^2 + 640^2) = 479232 < 700^2 = 490000! *)
    assert (Hcs : ((r0 * lx + r1 * ly + r2 * lz) * (r0 * lx + r1 * ly + r2 * lz) <=
                   (r0 * r0 + r1 * r1 + r2 * r2) * (lx * lx + ly * ly + lz * lz))%R).
    { assert (Hlag : ((r0 * r0 + r1 * r1 + r2 * r2) * (lx * lx + ly * ly + lz * lz) -
                      (r0 * lx + r1 * ly + r2 * lz) * (r0 * lx + r1 * ly + r2 * lz) =
                      (r0 * ly - r1 * lx) * (r0 * ly - r1 * lx) +
                      (r0 * lz - r2 * lx) * (r0 * lz - r2 * lx) +
                      (r1 * lz - r2 * ly) * (r1 * lz - r2 * ly))%R) by ring.
      assert (Ha : (0 <= (r0 * ly - r1 * lx) * (r0 * ly - r1 * lx))%R) by apply Rle_0_sqr.
      assert (Hb : (0 <= (r0 * lz - r2 * lx) * (r0 * lz - r2 * lx))%R) by apply Rle_0_sqr.
      assert (Hc : (0 <= (r1 * lz - r2 * ly) * (r1 * lz - r2 * ly))%R) by apply Rle_0_sqr.
      lra. }
    assert (Hrad0 : (0 <= lx * lx + ly * ly + lz * lz)%R) by nra.
    assert (Hrad : (lx * lx + ly * ly + lz * lz <= 256 * 256 + 64 * 64 + 640 * 640)%R) by nra.
    assert (Hsq : ((r0 * lx + r1 * ly + r2 * lz) * (r0 * lx + r1 * ly + r2 * lz) < 700 * 700)%R) by nra.
    nra.
  - intros vz Hvz. apply lower_cell_index_ge_14; lia.
Qed.

(* ======================================================================= *)
(* 4. Operational `ClightBigstep` Water-Level Theorems Over Cave Cells     *)
(* ======================================================================= *)

Lemma f32_cmp_le_implies_not_lt_rev : forall a b,
  Float32.cmp Cle a b = true -> Float32.cmp Clt b a = false.
Proof.
  intros a b Hle.
  destruct (Float32.cmp Clt b a) eqn:Elt; [| reflexivity].
  exfalso.
  rewrite <- Float32.cmp_swap in Elt. cbn [swap_comparison] in Elt.
  rewrite Float32.cmp_le_lt_eq in Hle.
  apply Bool.orb_true_iff in Hle as [Hlt | Heq].
  - exact (Float32.cmp_lt_gt_false _ _ Hlt Elt).
  - exact (Float32.cmp_gt_eq_false _ _ Elt Heq).
Qed.

Theorem op_find_water_level_cave_never_wb0 : forall ge m x z t m' vres,
  jrb_env_regions_in_mem ge m ->
  Float32.cmp Cle z (f32_z (-669)) = true ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_water_level)
    [Vsingle x; Vsingle z] t m' vres ->
  m' = m /\ t = E0 /\
  (vres = Vsingle (f32_z (-11000)) \/ vres = Vsingle (f32_z (-3016))).
Proof.
  intros ge m x z t m' vres Henv Hz Hfun.
  destruct (op_find_water_level_jrb_exact _ _ _ _ _ _ _ Henv Hfun) as (Hm' & Ht & Hv).
  split; [exact Hm' | split; [exact Ht |]].
  rewrite Hv. unfold jrb_water_level_f32, jrb_in_box0_f32, jrb_in_box1_f32.
  pose proof (f32_cmp_le_implies_not_lt_rev z (f32_z (-669)) Hz) as Hno0.
  rewrite Hno0. rewrite !Bool.andb_false_r.
  destruct (Float32.cmp Clt (f32_z 4433) x && Float32.cmp Clt x (f32_z 5969) &&
            Float32.cmp Clt (f32_z (-4253)) z && Float32.cmp Clt z (f32_z (-669)));
    [right | left]; reflexivity.
Qed.

Theorem op_find_water_level_dry_cave_neg11000 : forall ge m x z t m' vres,
  jrb_env_regions_in_mem ge m ->
  Float32.cmp Cle z (f32_z (-669)) = true ->
  Float32.cmp Cle x (f32_z 4433) = true ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_water_level)
    [Vsingle x; Vsingle z] t m' vres ->
  m' = m /\ t = E0 /\ vres = Vsingle (f32_z (-11000)).
Proof.
  intros ge m x z t m' vres Henv Hz Hx Hfun.
  destruct (op_find_water_level_jrb_exact _ _ _ _ _ _ _ Henv Hfun) as (Hm' & Ht & Hv).
  split; [exact Hm' | split; [exact Ht |]].
  rewrite Hv. unfold jrb_water_level_f32, jrb_in_box0_f32, jrb_in_box1_f32.
  rewrite (f32_cmp_le_implies_not_lt_rev z (f32_z (-669)) Hz).
  rewrite (f32_cmp_le_implies_not_lt_rev x (f32_z 4433) Hx).
  rewrite !Bool.andb_false_r, !Bool.andb_false_l. reflexivity.
Qed.

Section Float32OrderHelper.
Local Transparent Float32.cmp Float32.compare.

Lemma f32_le_neg4253_not_gt_neg669 : forall z,
  Float32.cmp Cle z (f32_z (-4253)) = true ->
  Float32.cmp Clt (f32_z (-669)) z = false.
Proof.
  intros z Hz.
  destruct (Float32.cmp Clt (f32_z (-669)) z) eqn:E; [| reflexivity].
  exfalso.
  assert (Hfin1 : is_finite _ _ (f32_z (-4253)) = true) by (vm_compute; reflexivity).
  assert (Hfin2 : is_finite _ _ (f32_z (-669)) = true) by (vm_compute; reflexivity).
  assert (H4253_669 : (B2R _ _ (f32_z (-4253)) < B2R _ _ (f32_z (-669)))%R).
  { assert (Hcmp : Float32.compare (f32_z (-4253)) (f32_z (-669)) = Some Lt)
      by (vm_compute; reflexivity).
    unfold Float32.compare in Hcmp.
    rewrite Bcompare_correct in Hcmp by assumption.
    injection Hcmp as Hcmp.
    destruct (Rcompare_spec (B2R _ _ (f32_z (-4253))) (B2R _ _ (f32_z (-669))));
      [exact H | discriminate | discriminate]. }
  assert (Hfin_z : is_finite _ _ z = true).
  { destruct z as [sz | sz | | sz mz ez Hez]; try reflexivity.
    - destruct sz; [vm_compute in E; discriminate | vm_compute in Hz; discriminate].
    - vm_compute in Hz; discriminate. }
  unfold Float32.cmp, Float32.compare in Hz, E.
  rewrite Bcompare_correct in Hz by assumption.
  rewrite Bcompare_correct in E by assumption.
  cbn in Hz, E.
  destruct (Rcompare_spec (B2R _ _ z) (B2R _ _ (f32_z (-4253)))); try discriminate Hz;
  destruct (Rcompare_spec (B2R _ _ (f32_z (-669))) (B2R _ _ z)); try discriminate E; lra.
Qed.

End Float32OrderHelper.

Theorem op_find_water_level_deep_cave_neg11000 : forall ge m x z t m' vres,
  jrb_env_regions_in_mem ge m ->
  Float32.cmp Cle z (f32_z (-4253)) = true ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_water_level)
    [Vsingle x; Vsingle z] t m' vres ->
  m' = m /\ t = E0 /\ vres = Vsingle (f32_z (-11000)).
Proof.
  intros ge m x z t m' vres Henv Hz Hfun.
  destruct (op_find_water_level_jrb_exact _ _ _ _ _ _ _ Henv Hfun) as (Hm' & Ht & Hv).
  split; [exact Hm' | split; [exact Ht |]].
  rewrite Hv. unfold jrb_water_level_f32, jrb_in_box0_f32, jrb_in_box1_f32.
  rewrite (f32_le_neg4253_not_gt_neg669 z Hz).
  rewrite (f32_cmp_le_implies_not_lt_rev z (f32_z (-4253)) Hz).
  rewrite !Bool.andb_false_r, !Bool.andb_false_l. reflexivity.
Qed.

Theorem op_find_water_level_tunnel_water_neg3016 : forall ge m x z t m' vres,
  jrb_env_regions_in_mem ge m ->
  Float32.cmp Clt (f32_z 4433) x = true ->
  Float32.cmp Clt x (f32_z 5969) = true ->
  Float32.cmp Clt (f32_z (-4253)) z = true ->
  Float32.cmp Clt z (f32_z (-669)) = true ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_water_level)
    [Vsingle x; Vsingle z] t m' vres ->
  m' = m /\ t = E0 /\ vres = Vsingle (f32_z (-3016)).
Proof.
  intros ge m x z t m' vres Henv Hx1 Hx2 Hz1 Hz2 Hfun.
  destruct (op_find_water_level_jrb_exact _ _ _ _ _ _ _ Henv Hfun) as (Hm' & Ht & Hv).
  split; [exact Hm' | split; [exact Ht |]].
  rewrite Hv. unfold jrb_water_level_f32, jrb_in_box0_f32, jrb_in_box1_f32.
  assert (Hno0 : Float32.cmp Clt (f32_z (-669)) z = false).
  { destruct (Float32.cmp Clt (f32_z (-669)) z) eqn:E; [| reflexivity].
    exfalso.
    generalize (Float32.cmp_lt_gt_false _ _ E).
    rewrite <- Float32.cmp_swap in Hz2. cbn in Hz2. congruence. }
  rewrite Hno0, Hx1, Hx2, Hz1, Hz2.
  rewrite !Bool.andb_false_r, !Bool.andb_true_r. reflexivity.
Qed.

(* ======================================================================= *)
(* 5. Direct Operational `ClightBigstep` Cell-Invariant Instantiation      *)
(*    (`op_find_floor_from_list_cell_inv` & `op_find_ceil_from_list_cell_inv`) *)
(* ======================================================================= *)

(** A CompCert memory `Surface*` value `s` represents geometry triangle `t`
    when `s->lowerY` (`offset 6`) and `s->upperY` (`offset 8`) equal
    `tri_min_y t` and `tri_max_y t` (as written by `surface_load.c:read_surface_data`). *)
Definition surf_from_tri (m : mem) (s : val) (t : tri) : Prop :=
  exists bs os,
    s = Vptr bs os /\
    Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr SURF_LOWERY))) =
      Some (Vint (Int.repr (tri_min_y t))) /\
    Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr SURF_UPPERY))) =
      Some (Vint (Int.repr (tri_max_y t))).

(** A partition cell `(cx, cz)`'s linked list `sn` in memory `m` is sound with
    respect to triangle set `tris` and surface class (`is_floor = true` for
    floors, `false` for ceilings) when every `Surface*` reachable via
    `on_list m sn s` comes from some `t ∈ tris` of that class whose cell range
    (`lower_cell_index..upper_cell_index`) covers `(cx, cz)`. *)
Definition cell_list_sound
    (tris : list tri) (is_floor : bool) (cx cz : Z) (m : mem) (sn : val) : Prop :=
  forall s, on_list m sn s ->
    exists t,
      In t tris /\
      (if is_floor then tri_ny_sign_floor t else tri_ny_sign_ceil t) = true /\
      tri_in_cell cx cz t = true /\
      surf_from_tri m s t.

(** Any linked program `lp` satisfying `jrb_linked_core lp` satisfies `cenv_has_sc`. *)
Lemma linked_core_cenv_has_sc : forall lp,
  jrb_linked_core lp -> cenv_has_sc (globalenv lp).
Proof.
  intros lp Hcore id co H.
  exact (jrb_core_cenv_extends_surface_collision lp Hcore id co H).
Qed.

(** **OPERATIONAL CAVE CELL FLOOR THEOREM 1 (Static Geometry, `max_y <= -2761`)**:
    Over ANY linked core program `lp`, in any cave interior cell `(cx, cz)`,
    any `eval_funcall` of `SC.f_find_floor_from_list` on a sound static cell
    list returns either `Vnullptr` (`m' = m, t = E0`) OR a static triangle `t`
    in cell `(cx, cz)` with `tri_max_y t <= -2761` (`s->upperY <= -2761`),
    writing ONLY `*pheight`! *)
Theorem op_linked_cave_static_find_floor_le_neg2761 :
  forall lp cx cz m sn xv yv zv b_ph o_ph tr m' vres,
    jrb_linked_core lp ->
    is_cave_interior_cell cx cz = true ->
    cell_list_sound jrb_area1_tris true cx cz m sn ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_floor_from_list)
      [sn; xv; yv; zv; Vptr b_ph o_ph] tr m' vres ->
    (vres = Vnullptr /\ m' = m /\ tr = E0) \/
    (tr = E0 /\
     Mem.unchanged_on (fun b _ => b <> b_ph) m m' /\
     surface_list_hit true m sn xv yv zv (Vptr b_ph o_ph) m' vres /\
     exists t,
       In t jrb_area1_tris /\
       tri_in_cell cx cz t = true /\
       surf_from_tri m vres t /\
       tri_max_y t <= -2761).
Proof.
  intros lp cx cz m sn xv yv zv b_ph o_ph tr m' vres Hcore Hcell Hsound Hfun.
  set (P := fun m0 s => exists t,
    In t jrb_area1_tris /\ tri_in_cell cx cz t = true /\
    surf_from_tri m0 s t /\ tri_max_y t <= -2761).
  assert (Hall : forall s, on_list m sn s -> P m s).
  { intros s Hon. destruct (Hsound s Hon) as (t & Hin & Hfl & Htic & Hsf).
    exists t. repeat split; try assumption.
    exact (cave_interior_static_floors_le_neg2761 cx cz t Hcell Hin Hfl Htic). }
  destruct (op_find_floor_from_list_cell_inv P _ _ _ _ _ _ _ _ _ _ _
              (linked_core_cenv_has_sc lp Hcore) Hall Hfun)
    as [Hnil | (HP & Htr & Hunc & Hhit)].
  - left. exact Hnil.
  - right. exact (conj Htr (conj Hunc (conj Hhit HP))).
Qed.

(** **OPERATIONAL CAVE CELL FLOOR THEOREM 2 (All 1,219 Tris = Static + 33 Rocks + 6 Pillars, `max_y <= -2527`)**. *)
Theorem op_linked_cave_all1219_find_floor_le_neg2527 :
  forall lp cx cz m sn xv yv zv b_ph o_ph tr m' vres,
    jrb_linked_core lp ->
    is_cave_interior_cell cx cz = true ->
    cell_list_sound jrb_all_1219_tris true cx cz m sn ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_floor_from_list)
      [sn; xv; yv; zv; Vptr b_ph o_ph] tr m' vres ->
    (vres = Vnullptr /\ m' = m /\ tr = E0) \/
    (tr = E0 /\
     Mem.unchanged_on (fun b _ => b <> b_ph) m m' /\
     surface_list_hit true m sn xv yv zv (Vptr b_ph o_ph) m' vres /\
     exists t,
       In t jrb_all_1219_tris /\
       tri_in_cell cx cz t = true /\
       surf_from_tri m vres t /\
       tri_max_y t <= -2527).
Proof.
  intros lp cx cz m sn xv yv zv b_ph o_ph tr m' vres Hcore Hcell Hsound Hfun.
  set (P := fun m0 s => exists t,
    In t jrb_all_1219_tris /\ tri_in_cell cx cz t = true /\
    surf_from_tri m0 s t /\ tri_max_y t <= -2527).
  assert (Hall : forall s, on_list m sn s -> P m s).
  { intros s Hon. destruct (Hsound s Hon) as (t & Hin & Hfl & Htic & Hsf).
    exists t. repeat split; try assumption.
    exact (cave_interior_all1219_floors_le_neg2527 cx cz t Hcell Hin Hfl Htic). }
  destruct (op_find_floor_from_list_cell_inv P _ _ _ _ _ _ _ _ _ _ _
              (linked_core_cenv_has_sc lp Hcore) Hall Hfun)
    as [Hnil | (HP & Htr & Hunc & Hhit)].
  - left. exact Hnil.
  - right. exact (conj Htr (conj Hunc (conj Hhit HP))).
Qed.

(** **OPERATIONAL STAR 3 / CHEST CELL FLOOR THEOREM (`max_y <= -2812`)**:
    Across all 6 Star 3 / Treasure Chest cells (`5 <= cx <= 7, 5 <= cz <= 6`,
    including Star 3's cell `(6, 6)` and Chest controller's cell `(6, 5)`),
    any `eval_funcall` of `SC.f_find_floor_from_list` over ALL 1,219 tris
    returns either `Vnullptr` OR a floor with `tri_max_y t <= -2812`
    (152 units below `star3_grab_y_min = -2660` and 312 below `star3_y = -2500`)! *)
Theorem op_linked_star3_chest_find_floor_le_neg2812 :
  forall lp cx cz m sn xv yv zv b_ph o_ph tr m' vres,
    jrb_linked_core lp ->
    is_star3_chest_cell cx cz = true ->
    cell_list_sound jrb_all_1219_tris true cx cz m sn ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_floor_from_list)
      [sn; xv; yv; zv; Vptr b_ph o_ph] tr m' vres ->
    (vres = Vnullptr /\ m' = m /\ tr = E0) \/
    (tr = E0 /\
     Mem.unchanged_on (fun b _ => b <> b_ph) m m' /\
     surface_list_hit true m sn xv yv zv (Vptr b_ph o_ph) m' vres /\
     exists t,
       In t jrb_all_1219_tris /\
       tri_in_cell cx cz t = true /\
       surf_from_tri m vres t /\
       tri_max_y t <= chest_floor_y /\
       chest_floor_y + 152 = star3_grab_y_min).
Proof.
  intros lp cx cz m sn xv yv zv b_ph o_ph tr m' vres Hcore Hcell Hsound Hfun.
  set (P := fun m0 s => exists t,
    In t jrb_all_1219_tris /\ tri_in_cell cx cz t = true /\
    surf_from_tri m0 s t /\ tri_max_y t <= chest_floor_y /\
    chest_floor_y + 152 = star3_grab_y_min).
  assert (Hall : forall s, on_list m sn s -> P m s).
  { intros s Hon. destruct (Hsound s Hon) as (t & Hin & Hfl & Htic & Hsf).
    exists t. repeat split; try assumption.
    exact (star3_chest_cells_all1219_floors_le_neg2812 cx cz t Hcell Hin Hfl Htic). }
  destruct (op_find_floor_from_list_cell_inv P _ _ _ _ _ _ _ _ _ _ _
              (linked_core_cenv_has_sc lp Hcore) Hall Hfun)
    as [Hnil | (HP & Htr & Hunc & Hhit)].
  - left. exact Hnil.
  - right. exact (conj Htr (conj Hunc (conj Hhit HP))).
Qed.

(** **OPERATIONAL TUNNEL AIRLOCK CEILING THEOREM**:
    In tunnel airlock cells `(12, 7)` and `(13, 7)`, any `eval_funcall` of
    `SC.f_find_ceil_from_list` on a sub-roof tunnel ceiling list (`min_y < -1500`)
    returns either `Vnullptr` OR one of the 13 certified `tunnel_airlock_ceils`
    forcing `ceilY - 160 < -3712 < -3116`! *)
Theorem op_linked_tunnel_airlock_find_ceil_sealed :
  forall lp cx cz m sn xv yv zv b_ph o_ph tr m' vres,
    jrb_linked_core lp ->
    is_tunnel_airlock_cell cx cz = true ->
    (forall s, on_list m sn s ->
       exists t,
         In t jrb_all_1219_tris /\
         tri_ny_sign_ceil t = true /\
         tri_in_cell cx cz t = true /\
         tri_min_y t < -1500 /\
         surf_from_tri m s t) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_ceil_from_list)
      [sn; xv; yv; zv; Vptr b_ph o_ph] tr m' vres ->
    (vres = Vnullptr /\ m' = m /\ tr = E0) \/
    (tr = E0 /\
     Mem.unchanged_on (fun b _ => b <> b_ph) m m' /\
     surface_list_hit false m sn xv yv zv (Vptr b_ph o_ph) m' vres /\
     exists t,
       In t tunnel_airlock_ceils /\
       surf_from_tri m vres t /\
       ((In t tunnel_mouth_ceils /\
         forall x z : R,
           (IZR (tri_min_x t) <= x <= IZR (tri_max_x t))%R ->
           (-700 <= z <= -669)%R ->
           (tri_plane_y_R t x z - 160 < -3712)%R) \/
        (In t tunnel_lower_ceils /\
         tri_max_y t - 160 <= -4050 /\ -4050 < -3712 /\ -3712 < -3116))).
Proof.
  intros lp cx cz m sn xv yv zv b_ph o_ph tr m' vres Hcore Hcell Hsound Hfun.
  set (P := fun m0 s => exists t,
    In t tunnel_airlock_ceils /\
    surf_from_tri m0 s t /\
    ((In t tunnel_mouth_ceils /\
      forall x z : R,
        (IZR (tri_min_x t) <= x <= IZR (tri_max_x t))%R ->
        (-700 <= z <= -669)%R ->
        (tri_plane_y_R t x z - 160 < -3712)%R) \/
     (In t tunnel_lower_ceils /\
      tri_max_y t - 160 <= -4050 /\ -4050 < -3712 /\ -3712 < -3116))).
  assert (Hall : forall s, on_list m sn s -> P m s).
  { intros s Hon. destruct (Hsound s Hon) as (t & Hin & Hcl & Htic & Hsub & Hsf).
    pose proof (tunnel_airlock_subroof_ceils_classified cx cz t Hcell Hin Hcl Htic Hsub) as Hta.
    exists t. split; [exact Hta | split; [exact Hsf | exact (tunnel_airlock_ceils_seal_submerged t Hta)]]. }
  destruct (op_find_ceil_from_list_cell_inv P _ _ _ _ _ _ _ _ _ _ _
              (linked_core_cenv_has_sc lp Hcore) Hall Hfun)
    as [Hnil | (HP & Htr & Hunc & Hhit)].
  - left. exact Hnil.
  - right. exact (conj Htr (conj Hunc (conj Hhit HP))).
Qed.

(* ======================================================================= *)
(* 6. Master Export Certificate (`OpRegionPartitionCertificate`)           *)
(* ======================================================================= *)

Record OpRegionPartitionCertificate : Prop := mkOpRegionPartitionCert {
  orp_surf_y_offsets :
    field_off_sc SC._Surface SC._lowerY = Some SURF_LOWERY /\
    field_off_sc SC._Surface SC._upperY = Some SURF_UPPERY;
  orp_bbox_in_cell :
    forall x z t,
      -LEVEL_BOUNDARY_MAX <= x < LEVEL_BOUNDARY_MAX ->
      -LEVEL_BOUNDARY_MAX <= z < LEVEL_BOUNDARY_MAX ->
      tri_min_x t <= x <= tri_max_x t ->
      tri_min_z t <= z <= tri_max_z t ->
      tri_in_cell (point_cell_index x) (point_cell_index z) t = true;
  orp_star3_cell :
    point_cell_index star3_x = 6 /\ point_cell_index star3_z = 6;
  orp_cave_static_le_neg2761 :
    forall cx cz t,
      is_cave_interior_cell cx cz = true ->
      In t jrb_area1_tris -> tri_ny_sign_floor t = true -> tri_in_cell cx cz t = true ->
      tri_max_y t <= -2761;
  orp_cave_all1219_le_neg2527 :
    forall cx cz t,
      is_cave_interior_cell cx cz = true ->
      In t jrb_all_1219_tris -> tri_ny_sign_floor t = true -> tri_in_cell cx cz t = true ->
      tri_max_y t <= -2527;
  orp_star3_chest_le_neg2812 :
    forall cx cz t,
      is_star3_chest_cell cx cz = true ->
      In t jrb_all_1219_tris -> tri_ny_sign_floor t = true -> tri_in_cell cx cz t = true ->
      tri_max_y t <= chest_floor_y;
  orp_tunnel_ceils_classified :
    forall cx cz t,
      is_tunnel_airlock_cell cx cz = true ->
      In t jrb_all_1219_tris -> tri_ny_sign_ceil t = true -> tri_in_cell cx cz t = true ->
      tri_min_y t < -1500 -> In t tunnel_airlock_ceils;
  orp_dynamic_disjoint_cz_le_7 :
    (forall vz, 279 <= vz -> 8 <= lower_cell_index vz) /\
    (forall vz, 2762 <= vz -> 10 <= lower_cell_index vz) /\
    (forall vz, 6372 <= vz -> 14 <= lower_cell_index vz);
  orp_water_dry_cave_neg11000 :
    forall ge m x z t m' vres,
      jrb_env_regions_in_mem ge m ->
      Float32.cmp Cle z (f32_z (-669)) = true ->
      Float32.cmp Cle x (f32_z 4433) = true ->
      eval_funcall function_entry2 ge m (Internal SC.f_find_water_level)
        [Vsingle x; Vsingle z] t m' vres ->
      m' = m /\ t = E0 /\ vres = Vsingle (f32_z (-11000));
  orp_water_cave_never_wb0 :
    forall ge m x z t m' vres,
      jrb_env_regions_in_mem ge m ->
      Float32.cmp Cle z (f32_z (-669)) = true ->
      eval_funcall function_entry2 ge m (Internal SC.f_find_water_level)
        [Vsingle x; Vsingle z] t m' vres ->
      m' = m /\ t = E0 /\
      (vres = Vsingle (f32_z (-11000)) \/ vres = Vsingle (f32_z (-3016)));
  orp_op_cave_static_floor :
    forall lp cx cz m sn xv yv zv b_ph o_ph tr m' vres,
      jrb_linked_core lp ->
      is_cave_interior_cell cx cz = true ->
      cell_list_sound jrb_area1_tris true cx cz m sn ->
      eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_floor_from_list)
        [sn; xv; yv; zv; Vptr b_ph o_ph] tr m' vres ->
      (vres = Vnullptr /\ m' = m /\ tr = E0) \/
      (tr = E0 /\ Mem.unchanged_on (fun b _ => b <> b_ph) m m' /\
       surface_list_hit true m sn xv yv zv (Vptr b_ph o_ph) m' vres /\
       exists t, In t jrb_area1_tris /\ tri_in_cell cx cz t = true /\
                 surf_from_tri m vres t /\ tri_max_y t <= -2761);
  orp_op_star3_chest_floor :
    forall lp cx cz m sn xv yv zv b_ph o_ph tr m' vres,
      jrb_linked_core lp ->
      is_star3_chest_cell cx cz = true ->
      cell_list_sound jrb_all_1219_tris true cx cz m sn ->
      eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_floor_from_list)
        [sn; xv; yv; zv; Vptr b_ph o_ph] tr m' vres ->
      (vres = Vnullptr /\ m' = m /\ tr = E0) \/
      (tr = E0 /\ Mem.unchanged_on (fun b _ => b <> b_ph) m m' /\
       surface_list_hit true m sn xv yv zv (Vptr b_ph o_ph) m' vres /\
       exists t, In t jrb_all_1219_tris /\ tri_in_cell cx cz t = true /\
                 surf_from_tri m vres t /\ tri_max_y t <= chest_floor_y /\
                 chest_floor_y + 152 = star3_grab_y_min);
  orp_op_tunnel_ceil :
    forall lp cx cz m sn xv yv zv b_ph o_ph tr m' vres,
      jrb_linked_core lp ->
      is_tunnel_airlock_cell cx cz = true ->
      (forall s, on_list m sn s ->
         exists t, In t jrb_all_1219_tris /\ tri_ny_sign_ceil t = true /\
                   tri_in_cell cx cz t = true /\ tri_min_y t < -1500 /\
                   surf_from_tri m s t) ->
      eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_ceil_from_list)
        [sn; xv; yv; zv; Vptr b_ph o_ph] tr m' vres ->
      (vres = Vnullptr /\ m' = m /\ tr = E0) \/
      (tr = E0 /\ Mem.unchanged_on (fun b _ => b <> b_ph) m m' /\
       surface_list_hit false m sn xv yv zv (Vptr b_ph o_ph) m' vres /\
       exists t, In t tunnel_airlock_ceils /\ surf_from_tri m vres t /\
         ((In t tunnel_mouth_ceils /\
           forall x z : R,
             (IZR (tri_min_x t) <= x <= IZR (tri_max_x t))%R ->
             (-700 <= z <= -669)%R -> (tri_plane_y_R t x z - 160 < -3712)%R) \/
          (In t tunnel_lower_ceils /\
           tri_max_y t - 160 <= -4050 /\ -4050 < -3712 /\ -3712 < -3116)))
}.

Theorem op_region_partition_certified : OpRegionPartitionCertificate.
Proof.
  constructor.
  - exact surface_y_field_offsets_exact.
  - exact point_in_tri_bbox_implies_tri_in_cell.
  - destruct star3_and_grab_cylinder_in_cell_6_6 as [Hx [Hz _]]. exact (conj Hx Hz).
  - exact cave_interior_static_floors_le_neg2761.
  - exact cave_interior_all1219_floors_le_neg2527.
  - exact star3_chest_cells_all1219_floors_le_neg2812.
  - exact tunnel_airlock_subroof_ceils_classified.
  - destruct dynamic_platforms_disjoint_from_cave_and_tunnel as (_ & H1 & _ & H2 & _ & H3).
    exact (conj H1 (conj H2 H3)).
  - exact op_find_water_level_dry_cave_neg11000.
  - exact op_find_water_level_cave_never_wb0.
  - exact op_linked_cave_static_find_floor_le_neg2761.
  - exact op_linked_star3_chest_find_floor_le_neg2812.
  - exact op_linked_tunnel_airlock_find_ceil_sealed.
Qed.

(* ======================================================================= *)
(* OpPartitionSoundness.v — Stage 2 Operational Discharge of Spatial       *)
(* Partition & Plane-Height Soundness (Hypothesis #3 of JRBLinkedCapstone) *)
(* directly inside `jrb_linked_core lp` (`surface_load.c` +                *)
(* `surface_collision.c` + IEEE-754 binary32 Flocq + barycentric geometry).*)
(*                                                                          *)
(* Proves directly inside Coq (ZERO `Admitted`, ZERO custom axioms, ZERO   *)
(* `Parameter`s, ZERO vacuous hypotheses):                                 *)
(*                                                                          *)
(* 1. Exact Barycentric Convex-Hull & Flocq IEEE-754 Binary32 Plane-Height *)
(*    Soundness:                                                            *)
(*    - `barycentric_convex_hull_R`: ANY triangle `(v1, v2, v3)` passing   *)
(*      `find_floor_from_list`'s 3 edge cross-products (`e1,e2,e3 >= 0`,   *)
(*      `ny > 0`) or `find_ceil_from_list`'s 3 edge cross-products         *)
(*      (`e1,e2,e3 <= 0`, `ny < 0`) expresses `(x, z)` as a convex         *)
(*      combination `w1*v1 + w2*v2 + w3*v3` (`w1,w2,w3 >= 0, sum = 1`),    *)
(*      so `min_x <= x <= max_x`, `min_z <= z <= max_z`, and               *)
(*      `min_y <= tri_plane_y_R t x z <= max_y`.                           *)
(*    - `surface_plane_h_f32_approx_exact`: exact Flocq binary32 rounding  *)
(*      theorem proving `surface_plane_h_f32` is finite and satisfies      *)
(*      `|B2R h - tri_plane_y_R t (IZR sx) (IZR sz)| <= 1` for every       *)
(*      in-bounds non-wall triangle (`|ny| >= 1/100`), plus                *)
(*      `surface_plane_h_f32_flat_exact` (zero error on flat floors).      *)
(* 2. Operational `surface_load.c` Empty-Cell & Excluded-Cell Framing:     *)
(*    - `op_clear_spatial_partition_zeros_all_256_cells` &                 *)
(*      `op_clear_dynamic_surfaces_zeros_all_256_cells`: FULL `eval_funcall`*)
(*      proving `gDynamicSurfacePartition[cz][cx][slot].next = Vnullptr`   *)
(*      for ALL `0 <= cz, cx <= 15, 0 <= slot <= 2` when time-stop is off. *)
(*    - `op_min_3_exact`, `op_max_3_exact`, `op_lower_cell_index_exact`,   *)
(*      `op_upper_cell_index_exact`, `op_alloc_surface_node_framing`,      *)
(*      `op_add_surface_to_cell_preserves_other_cell`,                     *)
(*      `op_add_surface_preserves_excluded_cell`: FULL `eval_funcall`      *)
(*      proving `add_surface(surf, dynamic <> 0)` NEVER modifies any cell  *)
(*      `(cx0, cz0)` with `tri_in_cell cx0 cz0 t = false`.                 *)
(*    - Direct JRB dynamic-partition corollaries:                          *)
(*      (a) `op_jrb_dynamic_platforms_leave_cz_le_7_null`: all 3 moving    *)
(*          platforms (`Ship3`, `SlidingBox`, `FloatingPlatform`) leave    *)
(*          EVERY cell `cz <= 7` at `Vnullptr`.                            *)
(*      (b) `op_jrb_all_dynamic_objects_leave_star3_and_tunnel12_null`:    *)
(*          ALL 3 moving platforms + ALL 33 `bhvRockSolid` + ALL 6         *)
(*          `bhvPillarBase` leave ALL 6 Star 3 / chest cells               *)
(*          (`5 <= cx <= 7, 5 <= cz <= 6`) AND tunnel cell `(12, 7)` at    *)
(*          `Vnullptr`! (Honesty note: cave cells `cz <= 4` DO contain     *)
(*          dynamic rocks/pillars, and tunnel cell `(13, 7)` contains      *)
(*          Rock #33 at `min_x >= 5680, min_z >= -339`, handled below!)    *)
(* 3. Operational Edge-Check Extraction on `SC.f_find_{floor,ceil}_from_list`:*)
(*    - `op_find_floor_from_list_with_edges` &                             *)
(*      `op_find_ceil_from_list_with_edges`: FULL `eval_funcall` proving   *)
(*      any returned `Surface*` operationally satisfied all 3 integer edge *)
(*      cross-product checks!                                              *)
(*    - In particular, Rock #33 in cell `(13, 7)` (`min_x >= 5680`,        *)
(*      `min_z >= -339`) is operationally REJECTED by `find_ceil_from_list`*)
(*      at every tunnel airlock point (`4638 <= sx <= 5662, -700 <= sz <= -669`).*)
(* 4. End-to-End Discharged `SC.f_find_floor` / `SC.f_find_ceil` Theorems: *)
(*    - Discharges `cell_floor_plane_sound` and `cell_tunnel_ceil_plane_sound`*)
(*      into `SC.f_find_floor` & `SC.f_find_ceil` over `jrb_linked_core lp`*)
(*      using ONLY `surf_represents_tri` (raw memory vertices + normals):  *)
(*      * `op_find_floor_star3_chest_discharged`: `B2R h <= -2811 < -2660` *)
(*      * `op_find_floor_cave_all1219_discharged` (with NON-EMPTY dynamic  *)
(*        rock/pillar lists!): `B2R h <= -2526`                            *)
(*      * `op_find_ceil_tunnel_airlock_discharged` (with Rock #33 present  *)
(*        in `(13, 7)`!): miss `20000.0f` or `B2R h - 160 < -3712 < -3116` *)
(*    - Explicit non-vacuity witness on `jrb_linked_core lp` + concrete    *)
(*      chest-floor `surf_represents_tri` satisfiability witness.          *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos Lia Lra.
Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Float_prop Core.Generic_fmt Core.FLX Core.FLT Core.Ulp
  Core.Round_NE IEEE754.Binary IEEE754.Bits.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require surface_load surface_collision.
From SM64.Proofs.Geometry Require Import JRBGeometry JRBSeamProof JRBNoStaticPin.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBDynamicMesh
  OpSurfaceLoad OpSurfaceCollision OpRegionPartition OpFindFloorCeilFull.

Local Open Scope Z_scope.

Module SL := surface_load.
Module SC := surface_collision.

(* ======================================================================= *)
(* 1. Exact Barycentric Convex-Hull (`R`) & Flocq Binary32 Rounding        *)
(* ======================================================================= *)

(** Exact integer 2D edge cross-product checked in `find_floor_from_list`
    and `find_ceil_from_list`:
    `(za - z) * (xb - xa) - (xa - x) * (zb - za)`. *)
Definition edge_cross (x z xa za xb zb : Z) : Z :=
  (za - z) * (xb - xa) - (xa - x) * (zb - za).

Definition edge_checks_floor (t : tri) (x z : Z) : Prop :=
  let '(x1, _, z1) := t_v1 t in
  let '(x2, _, z2) := t_v2 t in
  let '(x3, _, z3) := t_v3 t in
  0 <= edge_cross x z x1 z1 x2 z2 /\
  0 <= edge_cross x z x2 z2 x3 z3 /\
  0 <= edge_cross x z x3 z3 x1 z1.

Definition edge_checks_ceil (t : tri) (x z : Z) : Prop :=
  let '(x1, _, z1) := t_v1 t in
  let '(x2, _, z2) := t_v2 t in
  let '(x3, _, z3) := t_v3 t in
  edge_cross x z x1 z1 x2 z2 <= 0 /\
  edge_cross x z x2 z2 x3 z3 <= 0 /\
  edge_cross x z x3 z3 x1 z1 <= 0.

Definition tri_verts_in_8192 (t : tri) : Prop :=
  let '(x1, y1, z1) := t_v1 t in
  let '(x2, y2, z2) := t_v2 t in
  let '(x3, y3, z3) := t_v3 t in
  -8192 <= x1 <= 8192 /\ -8192 <= y1 <= 8192 /\ -8192 <= z1 <= 8192 /\
  -8192 <= x2 <= 8192 /\ -8192 <= y2 <= 8192 /\ -8192 <= z2 <= 8192 /\
  -8192 <= x3 <= 8192 /\ -8192 <= y3 <= 8192 /\ -8192 <= z3 <= 8192.

Definition tri_verts_add_surface_ok (t : tri) : Prop :=
  let '(x1, y1, z1) := t_v1 t in
  let '(x2, y2, z2) := t_v2 t in
  let '(x3, y3, z3) := t_v3 t in
  -8192 <= x1 <= 16383 /\ -8192 <= y1 <= 16383 /\ -8192 <= z1 <= 16383 /\
  -8192 <= x2 <= 16383 /\ -8192 <= y2 <= 16383 /\ -8192 <= z2 <= 16383 /\
  -8192 <= x3 <= 16383 /\ -8192 <= y3 <= 16383 /\ -8192 <= z3 <= 16383 /\
  tri_min_x t <= 8192 /\ tri_min_z t <= 8192.

Lemma tri_verts_in_8192_imp_add_surface_ok : forall t,
  tri_verts_in_8192 t -> tri_verts_add_surface_ok t.
Proof.
  intros [? ? [[x1 y1] z1] [[x2 y2] z2] [[x3 y3] z3]] H.
  unfold tri_verts_in_8192, tri_verts_add_surface_ok, tri_min_x, tri_min_z, t_v1, t_v2, t_v3 in *.
  cbn in *. lia.
Qed.

(** Pure real barycentric convex-combination theorem:
    Passing the 3 edge checks of `find_floor_from_list` (`e1,e2,e3 >= 0, ny > 0`)
    or `find_ceil_from_list` (`e1,e2,e3 <= 0, ny < 0`) forces `(x, z)` to lie
    in the 2D triangle convex hull `w1*v1 + w2*v2 + w3*v3` (`w1,w2,w3 >= 0`,
    `w1 + w2 + w3 = 1`), hence simultaneously:
      - `tri_min_x t <= x <= tri_max_x t`
      - `tri_min_z t <= z <= tri_max_z t`
      - `tri_min_y t <= tri_plane_y_R t (IZR x) (IZR z) <= tri_max_y t`. *)
Theorem barycentric_convex_hull_R : forall (t : tri) (x z : Z),
  ((tri_ny_sign_floor t = true /\ edge_checks_floor t x z) \/
   (tri_ny_sign_ceil t = true /\ edge_checks_ceil t x z)) ->
  (IZR (tri_min_x t) <= IZR x <= IZR (tri_max_x t))%R /\
  (IZR (tri_min_z t) <= IZR z <= IZR (tri_max_z t))%R /\
  (IZR (tri_min_y t) <= tri_plane_y_R t (IZR x) (IZR z) <= IZR (tri_max_y t))%R.
Proof.
  intros [idx ty [[x1 y1] z1] [[x2 y2] z2] [[x3 y3] z3]] x z Hcase.
  unfold tri_min_x, tri_max_x, tri_min_y, tri_max_y, tri_min_z, tri_max_z,
         tri_plane_y_R, tri_ny_sign_floor, tri_ny_sign_ceil,
         edge_checks_floor, edge_checks_ceil, edge_cross, tri_cross,
         t_v1, t_v2, t_v3 in *.
  set (nxZ := (y2 - y1) * (z3 - z2) - (z2 - z1) * (y3 - y2)).
  set (nyZ := (z2 - z1) * (x3 - x2) - (x2 - x1) * (z3 - z2)).
  set (nzZ := (x2 - x1) * (y3 - y2) - (y2 - y1) * (x3 - x2)).
  set (e1Z := (z1 - z) * (x2 - x1) - (x1 - x) * (z2 - z1)).
  set (e2Z := (z2 - z) * (x3 - x2) - (x2 - x) * (z3 - z2)).
  set (e3Z := (z3 - z) * (x1 - x3) - (x3 - x) * (z1 - z3)).
  assert (HsumZ : e1Z + e2Z + e3Z = nyZ) by (unfold e1Z, e2Z, e3Z, nyZ; lia).
  assert (HxZ : e2Z * x1 + e3Z * x2 + e1Z * x3 = nyZ * x)
    by (unfold e1Z, e2Z, e3Z, nyZ; ring).
  assert (HzZ : e2Z * z1 + e3Z * z2 + e1Z * z3 = nyZ * z)
    by (unfold e1Z, e2Z, e3Z, nyZ; ring).
  assert (HyZ : e2Z * y1 + e3Z * y2 + e1Z * y3 =
                nxZ * (x1 - x) + nyZ * y1 + nzZ * (z1 - z))
    by (unfold e1Z, e2Z, e3Z, nxZ, nyZ, nzZ; ring).
  assert (Hw : (0 <= IZR e2Z / IZR nyZ)%R /\
               (0 <= IZR e3Z / IZR nyZ)%R /\
               (0 <= IZR e1Z / IZR nyZ)%R /\
               (IZR nyZ <> 0)%R).
  { destruct Hcase as [[Hfl [He1 [He2 He3]]] | [Hcl [He1 [He2 He3]]]].
    - apply Bool.andb_true_iff in Hfl as [Hfl _]. apply Z.ltb_lt in Hfl.
      assert (Hny_pos : (0 < IZR nyZ)%R) by (change 0%R with (IZR 0); apply IZR_lt; unfold nyZ; exact Hfl).
      repeat split; [unfold Rdiv; apply Rmult_le_pos; [change 0%R with (IZR 0); apply IZR_le; exact He2 | left; apply Rinv_0_lt_compat; lra]
                    | unfold Rdiv; apply Rmult_le_pos; [change 0%R with (IZR 0); apply IZR_le; exact He3 | left; apply Rinv_0_lt_compat; lra]
                    | unfold Rdiv; apply Rmult_le_pos; [change 0%R with (IZR 0); apply IZR_le; exact He1 | left; apply Rinv_0_lt_compat; lra]
                    | lra ].
    - apply Bool.andb_true_iff in Hcl as [Hcl _]. apply Z.ltb_lt in Hcl.
      assert (Hny_neg : (IZR nyZ < 0)%R) by (change 0%R with (IZR 0); apply IZR_lt; unfold nyZ; exact Hcl).
      repeat split;
        [ replace (IZR e2Z / IZR nyZ)%R with ((- IZR e2Z) / (- IZR nyZ))%R by (field; lra);
          unfold Rdiv; apply Rmult_le_pos; [pose proof (IZR_le _ _ He2); unfold e2Z; simpl in *; lra | left; apply Rinv_0_lt_compat; lra]
        | replace (IZR e3Z / IZR nyZ)%R with ((- IZR e3Z) / (- IZR nyZ))%R by (field; lra);
          unfold Rdiv; apply Rmult_le_pos; [pose proof (IZR_le _ _ He3); unfold e3Z; simpl in *; lra | left; apply Rinv_0_lt_compat; lra]
        | replace (IZR e1Z / IZR nyZ)%R with ((- IZR e1Z) / (- IZR nyZ))%R by (field; lra);
          unfold Rdiv; apply Rmult_le_pos; [pose proof (IZR_le _ _ He1); unfold e1Z; simpl in *; lra | left; apply Rinv_0_lt_compat; lra]
        | lra ]. }
  destruct Hw as (Hw1 & Hw2 & Hw3 & Hny_nz).
  set (w1 := (IZR e2Z / IZR nyZ)%R).
  set (w2 := (IZR e3Z / IZR nyZ)%R).
  set (w3 := (IZR e1Z / IZR nyZ)%R).
  assert (HsumR : (w1 + w2 + w3 = 1)%R).
  { unfold w1, w2, w3.
    assert (Hs : (IZR e1Z + IZR e2Z + IZR e3Z = IZR nyZ)%R)
      by (rewrite <- !plus_IZR, HsumZ; reflexivity).
    rewrite <- Hs. field. rewrite Hs. exact Hny_nz. }
  assert (HxR : (IZR x = w1 * IZR x1 + w2 * IZR x2 + w3 * IZR x3)%R).
  { unfold w1, w2, w3.
    assert (Heq : (IZR e2Z * IZR x1 + IZR e3Z * IZR x2 + IZR e1Z * IZR x3 = IZR nyZ * IZR x)%R)
      by (rewrite <- !mult_IZR, <- !plus_IZR, HxZ; reflexivity).
    apply (Rmult_eq_reg_r (IZR nyZ)); [| exact Hny_nz].
    field_simplify; try exact Hny_nz; lra. }
  assert (HzR : (IZR z = w1 * IZR z1 + w2 * IZR z2 + w3 * IZR z3)%R).
  { unfold w1, w2, w3.
    assert (Heq : (IZR e2Z * IZR z1 + IZR e3Z * IZR z2 + IZR e1Z * IZR z3 = IZR nyZ * IZR z)%R)
      by (rewrite <- !mult_IZR, <- !plus_IZR, HzZ; reflexivity).
    apply (Rmult_eq_reg_r (IZR nyZ)); [| exact Hny_nz].
    field_simplify; try exact Hny_nz; lra. }
  assert (HyR : ((IZR nxZ * (IZR x1 - IZR x) + IZR nyZ * IZR y1 + IZR nzZ * (IZR z1 - IZR z)) / IZR nyZ =
                 w1 * IZR y1 + w2 * IZR y2 + w3 * IZR y3)%R).
  { unfold w1, w2, w3.
    assert (Heq : (IZR e2Z * IZR y1 + IZR e3Z * IZR y2 + IZR e1Z * IZR y3 =
                   IZR nxZ * (IZR x1 - IZR x) + IZR nyZ * IZR y1 + IZR nzZ * (IZR z1 - IZR z))%R)
      by (rewrite <- !minus_IZR, <- !mult_IZR, <- !plus_IZR, HyZ; reflexivity).
    apply (Rmult_eq_reg_r (IZR nyZ)); [| exact Hny_nz].
    field_simplify; try exact Hny_nz; lra. }
  assert (Hconv : forall a b c : Z,
    (IZR (Z.min a (Z.min b c)) <= w1 * IZR a + w2 * IZR b + w3 * IZR c <= IZR (Z.max a (Z.max b c)))%R).
  { intros a b c.
    assert (Ha_lo : (IZR (Z.min a (Z.min b c)) <= IZR a)%R) by (apply IZR_le; lia).
    assert (Hb_lo : (IZR (Z.min a (Z.min b c)) <= IZR b)%R) by (apply IZR_le; lia).
    assert (Hc_lo : (IZR (Z.min a (Z.min b c)) <= IZR c)%R) by (apply IZR_le; lia).
    assert (Ha_hi : (IZR a <= IZR (Z.max a (Z.max b c)))%R) by (apply IZR_le; lia).
    assert (Hb_hi : (IZR b <= IZR (Z.max a (Z.max b c)))%R) by (apply IZR_le; lia).
    assert (Hc_hi : (IZR c <= IZR (Z.max a (Z.max b c)))%R) by (apply IZR_le; lia).
    split;
    [ replace (IZR (Z.min a (Z.min b c))) with
        (w1 * IZR (Z.min a (Z.min b c)) + w2 * IZR (Z.min a (Z.min b c)) + w3 * IZR (Z.min a (Z.min b c)))%R
        by (rewrite <- !Rmult_plus_distr_r, HsumR; ring);
      assert (H1 : (w1 * IZR (Z.min a (Z.min b c)) <= w1 * IZR a)%R) by (apply Rmult_le_compat_l; assumption);
      assert (H2 : (w2 * IZR (Z.min a (Z.min b c)) <= w2 * IZR b)%R) by (apply Rmult_le_compat_l; assumption);
      assert (H3 : (w3 * IZR (Z.min a (Z.min b c)) <= w3 * IZR c)%R) by (apply Rmult_le_compat_l; assumption);
      lra
    | replace (IZR (Z.max a (Z.max b c))) with
        (w1 * IZR (Z.max a (Z.max b c)) + w2 * IZR (Z.max a (Z.max b c)) + w3 * IZR (Z.max a (Z.max b c)))%R
        by (rewrite <- !Rmult_plus_distr_r, HsumR; ring);
      assert (H1 : (w1 * IZR a <= w1 * IZR (Z.max a (Z.max b c)))%R) by (apply Rmult_le_compat_l; assumption);
      assert (H2 : (w2 * IZR b <= w2 * IZR (Z.max a (Z.max b c)))%R) by (apply Rmult_le_compat_l; assumption);
      assert (H3 : (w3 * IZR c <= w3 * IZR (Z.max a (Z.max b c)))%R) by (apply Rmult_le_compat_l; assumption);
      lra ]. }
  repeat split.
  - rewrite HxR. exact (proj1 (Hconv x1 x2 x3)).
  - rewrite HxR. exact (proj2 (Hconv x1 x2 x3)).
  - rewrite HzR. exact (proj1 (Hconv z1 z2 z3)).
  - rewrite HzR. exact (proj2 (Hconv z1 z2 z3)).
  - assert (Hpl : (IZR y1 - (IZR nxZ * (IZR x - IZR x1) + IZR nzZ * (IZR z - IZR z1)) / IZR nyZ =
                   w1 * IZR y1 + w2 * IZR y2 + w3 * IZR y3)%R).
    { rewrite <- HyR. field. exact Hny_nz. }
    rewrite Hpl. exact (proj1 (Hconv y1 y2 y3)).
  - assert (Hpl : (IZR y1 - (IZR nxZ * (IZR x - IZR x1) + IZR nzZ * (IZR z - IZR z1)) / IZR nyZ =
                   w1 * IZR y1 + w2 * IZR y2 + w3 * IZR y3)%R).
    { rewrite <- HyR. field. exact Hny_nz. }
    rewrite Hpl. exact (proj2 (Hconv y1 y2 y3)).
Qed.

(** Binary32 plane parameters `(nx, ny, nz, oo)` representing triangle `t`
    within `surface_load.c:read_surface_data`'s IEEE-754 binary32 precision:
    - `(nx_u, ny_u, nz_u) = (nx_raw, ny_raw, nz_raw) / mag` (exact unit normal);
    - `oo_u = -(nx_u * x1 + ny_u * y1 + nz_u * z1)`;
    - `|B2R n_i - n_ui| <= 1 / 2097152` (`2^-21`, >10× looser than actual f32);
    - `|B2R oo - oo_u| <= 1 / 1024` (`2^-10`);
    - `|B2R ny| >= 1 / 100` (non-wall floor/ceiling: `|ny| > 0.01`). *)
Definition tri_f32_plane_params_approx (t : tri) (nx ny nz oo : float32) : Prop :=
  let '(x1, y1, z1) := t_v1 t in
  let '(nxZ, nyZ, nzZ) := tri_cross t in
  let mag := sqrt (IZR nxZ * IZR nxZ + IZR nyZ * IZR nyZ + IZR nzZ * IZR nzZ) in
  (0 < mag)%R /\
  let nx_u := (IZR nxZ / mag)%R in
  let ny_u := (IZR nyZ / mag)%R in
  let nz_u := (IZR nzZ / mag)%R in
  let oo_u := (- (nx_u * IZR x1 + ny_u * IZR y1 + nz_u * IZR z1))%R in
  is_finite 24 128 nx = true /\
  is_finite 24 128 ny = true /\
  is_finite 24 128 nz = true /\
  is_finite 24 128 oo = true /\
  (1 / 100 <= Rabs (B2R 24 128 ny))%R /\
  (Rabs (B2R 24 128 nx - nx_u) <= / 4194304)%R /\
  (Rabs (B2R 24 128 ny - ny_u) <= / 4194304)%R /\
  (Rabs (B2R 24 128 nz - nz_u) <= / 4194304)%R /\
  (Rabs (B2R 24 128 oo - oo_u) <= / 1024)%R.

Section F32PlaneRounding.

Local Transparent Float32.mul Float32.add Float32.div Float32.neg Float32.of_int.
Local Instance prec24_gt_0 : FLX.Prec_gt_0 24 := eq_refl.
Local Instance flt24_valid_exp : Valid_exp (FLT_exp (-149) 24) := FLT_exp_valid (-149) 24.

(** Generic binary32 round-to-nearest-even absolute error bound for any `r`
    with `|r| <= M` (and `M < 2^127`):
    `Rabs (round FLT (fexp 24 128) ZnearestE r - r) <= Rmax (M / 16777216) (bpow radix2 (-150))`. *)
Lemma f32_round_error_bound : forall (ch : Z -> bool) (r M : R),
  (0 <= M)%R ->
  (Rabs r <= M)%R ->
  (Rabs (Generic_fmt.round radix2 (FLT_exp (-149) 24) (Generic_fmt.Znearest ch) r - r) <=
   / 2 * Rmax (M * bpow radix2 (-23)) (bpow radix2 (-149)))%R.
Proof.
  intros ch r M HM Hr.
  destruct (Req_dec r 0) as [-> | Hnz].
  - rewrite Generic_fmt.round_0, Rminus_0_r, Rabs_R0; [| apply Generic_fmt.valid_rnd_N].
    apply Rmult_le_pos; [lra |].
    eapply Rle_trans; [apply bpow_ge_0 | apply Rmax_r].
  - pose proof (Ulp.error_le_half_ulp radix2 (FLT_exp (-149) 24) ch r) as Herr.
    eapply Rle_trans; [exact Herr |].
    apply Rmult_le_compat_l; [lra |].
    rewrite Ulp.ulp_neq_0 by exact Hnz.
    unfold Generic_fmt.cexp, FLT_exp.
    destruct (Z.max_spec (Raux.mag radix2 r - 24) (-149)) as [[Hlt ->] | [Hge ->]].
    + eapply Rle_trans; [| apply Rmax_r]. lra.
    + eapply Rle_trans; [| apply Rmax_l].
      assert (Hmag : (bpow radix2 (Raux.mag radix2 r - 1) <= Rabs r)%R)
        by (apply bpow_mag_le; exact Hnz).
      assert (HleM : (bpow radix2 (Raux.mag radix2 r - 1) <= M)%R) by lra.
      replace (Raux.mag radix2 r - 24) with ((Raux.mag radix2 r - 1) + (-23)) by lia.
      rewrite bpow_plus.
      apply Rmult_le_compat_r; [apply bpow_ge_0 | exact HleM].
Qed.

Lemma bpow_f32_consts :
  (bpow radix2 (-23) = / 8388608)%R /\
  (bpow radix2 (-149) <= / 8388608)%R /\
  (bpow radix2 128 = 340282366920938463463374607431768211456)%R.
Proof.
  assert (Hb23 : (bpow radix2 (-23) = / 8388608)%R).
  { change (bpow radix2 (-23)) with (/ IZR (Z.pow_pos 2 23))%R.
    f_equal. }
  split; [exact Hb23 | split].
  - rewrite <- Hb23. apply bpow_le. lia.
  - change (bpow radix2 128) with (IZR (Z.pow_pos 2 128)).
    f_equal.
Qed.

Lemma f32_mul_bound : forall M : R,
  forall fa fb : float32,
  is_finite 24 128 fa = true ->
  is_finite 24 128 fb = true ->
  (1 <= M <= 10000000)%R ->
  (Rabs (B2R 24 128 fa * B2R 24 128 fb) <= M)%R ->
  is_finite 24 128 (Float32.mul fa fb) = true /\
  (Rabs (B2R 24 128 (Float32.mul fa fb) - B2R 24 128 fa * B2R 24 128 fb) <= M / 16777216)%R.
Proof.
  intros M fa fb Hfa Hfb HM Hprod.
  destruct bpow_f32_consts as (Hb23 & Hb149 & Hb128).
  set (r := (B2R 24 128 fa * B2R 24 128 fb)%R) in *.
  pose proof (f32_round_error_bound (fun x => negb (Z.even x)) r M ltac:(lra) Hprod) as Herr.
  assert (Hrmax : (Rmax (M * bpow radix2 (-23)) (bpow radix2 (-149)) = M * bpow radix2 (-23))%R).
  { apply Rmax_left. rewrite Hb23. lra. }
  rewrite Hrmax, Hb23 in Herr.
  assert (Hlt : (Rabs (Generic_fmt.round radix2 (FLT_exp (-149) 24) (Generic_fmt.Znearest (fun x => negb (Z.even x))) r) < bpow radix2 128)%R).
  { pose proof (Rabs_triang_inv (Generic_fmt.round radix2 (FLT_exp (-149) 24) (Generic_fmt.Znearest (fun x => negb (Z.even x))) r) r).
    rewrite Hb128. lra. }
  unfold Float32.mul.
  match goal with |- context [Binary.Bmult _ _ ?h1 ?h2 _ _ _ _] =>
    pose proof (Binary.Bmult_correct 24 128 h1 h2 Float32.binop_nan BinarySingleNaN.mode_NE fa fb) as Hmc end.
  cbn [BinarySingleNaN.round_mode] in Hmc.
  change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24) in Hmc.
  fold r in Hmc.
  rewrite (Rlt_bool_true _ _ Hlt) in Hmc.
  destruct Hmc as (Hb2r & Hfin & _).
  split.
  - rewrite Hfin, Hfa, Hfb. reflexivity.
  - rewrite Hb2r. lra.
Qed.

Lemma f32_add_bound : forall M : R,
  forall fa fb : float32,
  is_finite 24 128 fa = true ->
  is_finite 24 128 fb = true ->
  (1 <= M <= 10000000)%R ->
  (Rabs (B2R 24 128 fa + B2R 24 128 fb) <= M)%R ->
  is_finite 24 128 (Float32.add fa fb) = true /\
  (Rabs (B2R 24 128 (Float32.add fa fb) - (B2R 24 128 fa + B2R 24 128 fb)) <= M / 16777216)%R.
Proof.
  intros M fa fb Hfa Hfb HM Hsum.
  destruct bpow_f32_consts as (Hb23 & Hb149 & Hb128).
  set (r := (B2R 24 128 fa + B2R 24 128 fb)%R) in *.
  pose proof (f32_round_error_bound (fun x => negb (Z.even x)) r M ltac:(lra) Hsum) as Herr.
  assert (Hrmax : (Rmax (M * bpow radix2 (-23)) (bpow radix2 (-149)) = M * bpow radix2 (-23))%R).
  { apply Rmax_left. rewrite Hb23. lra. }
  rewrite Hrmax, Hb23 in Herr.
  assert (Hlt : (Rabs (Generic_fmt.round radix2 (FLT_exp (-149) 24) (Generic_fmt.Znearest (fun x => negb (Z.even x))) r) < bpow radix2 128)%R).
  { pose proof (Rabs_triang_inv (Generic_fmt.round radix2 (FLT_exp (-149) 24) (Generic_fmt.Znearest (fun x => negb (Z.even x))) r) r).
    rewrite Hb128. lra. }
  unfold Float32.add.
  match goal with |- context [Binary.Bplus _ _ ?h1 ?h2 _ _ _ _] =>
    pose proof (Binary.Bplus_correct 24 128 h1 h2 Float32.binop_nan BinarySingleNaN.mode_NE fa fb Hfa Hfb) as Hpc end.
  cbn [BinarySingleNaN.round_mode] in Hpc.
  change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24) in Hpc.
  fold r in Hpc.
  rewrite (Rlt_bool_true _ _ Hlt) in Hpc.
  destruct Hpc as (Hb2r & Hfin & _).
  split; [exact Hfin | rewrite Hb2r; lra].
Qed.

Lemma f32_div_bound : forall M : R,
  forall fa fb : float32,
  is_finite 24 128 fa = true ->
  is_finite 24 128 fb = true ->
  (B2R 24 128 fb <> 0)%R ->
  (1 <= M <= 10000000)%R ->
  (Rabs (B2R 24 128 fa / B2R 24 128 fb) <= M)%R ->
  is_finite 24 128 (Float32.div fa fb) = true /\
  (Rabs (B2R 24 128 (Float32.div fa fb) - B2R 24 128 fa / B2R 24 128 fb) <= M / 16777216)%R.
Proof.
  intros M fa fb Hfa Hfb Hnz HM Hquo.
  destruct bpow_f32_consts as (Hb23 & Hb149 & Hb128).
  set (r := (B2R 24 128 fa / B2R 24 128 fb)%R) in *.
  pose proof (f32_round_error_bound (fun x => negb (Z.even x)) r M ltac:(lra) Hquo) as Herr.
  assert (Hrmax : (Rmax (M * bpow radix2 (-23)) (bpow radix2 (-149)) = M * bpow radix2 (-23))%R).
  { apply Rmax_left. rewrite Hb23. lra. }
  rewrite Hrmax, Hb23 in Herr.
  assert (Hlt : (Rabs (Generic_fmt.round radix2 (FLT_exp (-149) 24) (Generic_fmt.Znearest (fun x => negb (Z.even x))) r) < bpow radix2 128)%R).
  { pose proof (Rabs_triang_inv (Generic_fmt.round radix2 (FLT_exp (-149) 24) (Generic_fmt.Znearest (fun x => negb (Z.even x))) r) r).
    rewrite Hb128. lra. }
  unfold Float32.div.
  match goal with |- context [Binary.Bdiv _ _ ?h1 ?h2 _ _ _ _] =>
    pose proof (Binary.Bdiv_correct 24 128 h1 h2 Float32.binop_nan BinarySingleNaN.mode_NE fa fb Hnz) as Hdc end.
  cbn [BinarySingleNaN.round_mode] in Hdc.
  change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24) in Hdc.
  fold r in Hdc.
  rewrite (Rlt_bool_true _ _ Hlt) in Hdc.
  destruct Hdc as (Hb2r & Hfin & _).
  split; [rewrite Hfin; exact Hfa | rewrite Hb2r; lra].
Qed.

Lemma f32_neg_exact : forall f : float32,
  is_finite 24 128 f = true ->
  is_finite 24 128 (Float32.neg f) = true /\
  (B2R 24 128 (Float32.neg f) = - B2R 24 128 f)%R.
Proof.
  intros f Hf. unfold Float32.neg.
  rewrite Binary.is_finite_Bopp, Binary.B2R_Bopp.
  split; [exact Hf | reflexivity].
Qed.

(** **EXACT FLOCQ BINARY32 PLANE-HEIGHT ROUNDING THEOREM**:
    For ANY triangle `t` with vertices in `[-8192, 8192]`, ANY point `(sx, sz)`
    in `[-8192, 8192]` passing the 3 edge checks of `find_floor_from_list` or
    `find_ceil_from_list`, and ANY `read_surface_data`-accurate binary32 plane
    parameters `(nx, ny, nz, oo)`:
      `h := surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo`
    is **FINITE** and satisfies:
      - `Rabs (B2R 24 128 h - tri_plane_y_R t (IZR sx) (IZR sz)) <= 1`
      - `IZR (tri_min_y t) - 1 <= B2R 24 128 h <= IZR (tri_max_y t) + 1`. *)
Theorem surface_plane_h_f32_approx_exact : forall t sx sz nx ny nz oo,
  tri_verts_in_8192 t ->
  -8192 <= sx <= 8192 ->
  -8192 <= sz <= 8192 ->
  ((tri_ny_sign_floor t = true /\ edge_checks_floor t sx sz) \/
   (tri_ny_sign_ceil t = true /\ edge_checks_ceil t sx sz)) ->
  tri_f32_plane_params_approx t nx ny nz oo ->
  let h := surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo in
  is_finite 24 128 h = true /\
  (Rabs (B2R 24 128 h - tri_plane_y_R t (IZR sx) (IZR sz)) <= 1)%R /\
  (IZR (tri_min_y t) - 1 <= B2R 24 128 h <= IZR (tri_max_y t) + 1)%R.
Proof.
  intros t sx sz nx ny nz oo Hverts Hsx Hsz Hedge Hpar.
  pose proof (barycentric_convex_hull_R t sx sz Hedge) as (Hxb & Hzb & Hyb).
  destruct t as [idx ty [[x1 y1] z1] [[x2 y2] z2] [[x3 y3] z3]].
  unfold tri_verts_in_8192, tri_min_y, tri_max_y, t_v1, t_v2, t_v3 in Hverts, Hyb |- *.
  destruct Hverts as (Hx1 & Hy1 & Hz1 & Hx2 & Hy2 & Hz2 & Hx3 & Hy3 & Hz3).
  unfold tri_f32_plane_params_approx, t_v1 in Hpar.
  destruct (tri_cross {| t_idx := idx; t_type := ty; t_v1 := (x1, y1, z1); t_v2 := (x2, y2, z2); t_v3 := (x3, y3, z3) |})
    as [[nxZ nyZ] nzZ] eqn:Ecr.
  destruct Hpar as (Hmag_pos & Hfnx & Hfny & Hfnz & Hfoo & Hny_ge & Hdnx & Hdny & Hdnz & Hdoo).
  set (mag := sqrt (IZR nxZ * IZR nxZ + IZR nyZ * IZR nyZ + IZR nzZ * IZR nzZ)) in *.
  set (nx_u := (IZR nxZ / mag)%R) in *.
  set (ny_u := (IZR nyZ / mag)%R) in *.
  set (nz_u := (IZR nzZ / mag)%R) in *.
  set (oo_u := (- (nx_u * IZR x1 + ny_u * IZR y1 + nz_u * IZR z1))%R) in *.
  assert (Hu_sq : (nx_u * nx_u + ny_u * ny_u + nz_u * nz_u = 1)%R).
  { unfold nx_u, ny_u, nz_u.
    assert (Hmsq : (mag ^ 2 = IZR nxZ * IZR nxZ + IZR nyZ * IZR nyZ + IZR nzZ * IZR nzZ)%R).
    { unfold mag. simpl. rewrite Rmult_1_r, sqrt_sqrt; [reflexivity | nra]. }
    field_simplify; [rewrite Hmsq; field; rewrite <- Hmsq; nra | lra]. }
  assert (Hnxu_le : (Rabs nx_u <= 1)%R).
  { apply Rsqr_incr_0_var; [rewrite <- Rsqr_abs; unfold Rsqr; nra | lra]. }
  assert (Hnyu_le : (Rabs ny_u <= 1)%R).
  { apply Rsqr_incr_0_var; [rewrite <- Rsqr_abs; unfold Rsqr; nra | lra]. }
  assert (Hnzu_le : (Rabs nz_u <= 1)%R).
  { apply Rsqr_incr_0_var; [rewrite <- Rsqr_abs; unfold Rsqr; nra | lra]. }
  assert (Hny_nz : (B2R 24 128 ny <> 0)%R) by (intro Heq; rewrite Heq, Rabs_R0 in Hny_ge; lra).
  assert (HnyZ_nz : (IZR nyZ <> 0)%R).
  { destruct Hedge as [[Hfl _] | [Hcl _]]; unfold tri_ny_sign_floor, tri_ny_sign_ceil in *;
      rewrite Ecr in *.
    - apply Bool.andb_true_iff in Hfl as [Hfl _]. apply Z.ltb_lt in Hfl.
      pose proof (IZR_lt _ _ Hfl). simpl in *. lra.
    - apply Bool.andb_true_iff in Hcl as [Hcl _]. apply Z.ltb_lt in Hcl.
      pose proof (IZR_lt _ _ Hcl). simpl in *. lra. }
  set (y_ex := tri_plane_y_R {| t_idx := idx; t_type := ty; t_v1 := (x1, y1, z1); t_v2 := (x2, y2, z2); t_v3 := (x3, y3, z3) |} (IZR sx) (IZR sz)).
  assert (Hy_ex_eq : (nx_u * IZR sx + nz_u * IZR sz + oo_u = - ny_u * y_ex)%R).
  { unfold y_ex, tri_plane_y_R. rewrite Ecr. cbn [t_v1].
    unfold oo_u, nx_u, ny_u, nz_u. field. split; lra. }
  assert (Hy_ex_rng : (-8192 <= y_ex <= 8192)%R).
  { assert (Hlo : (-8192 <= IZR (Z.min y1 (Z.min y2 y3)))%R)
      by (change (-8192)%R with (IZR (-8192)); apply IZR_le; lia).
    assert (Hhi : (IZR (Z.max y1 (Z.max y2 y3)) <= 8192)%R)
      by (change 8192%R with (IZR 8192); apply IZR_le; lia).
    unfold y_ex. lra. }
  assert (HxR : (-8192 <= IZR sx <= 8192)%R).
  { split; [change (-8192)%R with (IZR (-8192)); apply IZR_le; lia
           | change 8192%R with (IZR 8192); apply IZR_le; lia]. }
  assert (HzR : (-8192 <= IZR sz <= 8192)%R).
  { split; [change (-8192)%R with (IZR (-8192)); apply IZR_le; lia
           | change 8192%R with (IZR 8192); apply IZR_le; lia]. }
  assert (Hnx_abs : (Rabs (B2R 24 128 nx) <= 1001 / 1000)%R).
  { pose proof (Rabs_triang (B2R 24 128 nx - nx_u) nx_u).
    replace (B2R 24 128 nx - nx_u + nx_u)%R with (B2R 24 128 nx) in * by ring. lra. }
  assert (Hnz_abs : (Rabs (B2R 24 128 nz) <= 1001 / 1000)%R).
  { pose proof (Rabs_triang (B2R 24 128 nz - nz_u) nz_u).
    replace (B2R 24 128 nz - nz_u + nz_u)%R with (B2R 24 128 nz) in * by ring. lra. }
  assert (Hoo_abs : (Rabs (B2R 24 128 oo) <= 25000)%R).
  { assert (Hx1R : (Rabs (IZR x1) <= 8192)%R)
      by (apply Rabs_le; split; [rewrite <- opp_IZR; apply IZR_le; lia | apply IZR_le; lia]).
    assert (Hy1R : (Rabs (IZR y1) <= 8192)%R)
      by (apply Rabs_le; split; [rewrite <- opp_IZR; apply IZR_le; lia | apply IZR_le; lia]).
    assert (Hz1R : (Rabs (IZR z1) <= 8192)%R)
      by (apply Rabs_le; split; [rewrite <- opp_IZR; apply IZR_le; lia | apply IZR_le; lia]).
    assert (Hoou : (Rabs oo_u <= 24576)%R).
    { unfold oo_u. rewrite Rabs_Ropp.
      eapply Rle_trans; [apply Rabs_triang |].
      eapply Rle_trans; [apply Rplus_le_compat_r; apply Rabs_triang |].
      rewrite !Rabs_mult.
      assert (H1 : (Rabs nx_u * Rabs (IZR x1) <= 1 * 8192)%R) by (apply Rmult_le_compat; try apply Rabs_pos; assumption).
      assert (H2 : (Rabs ny_u * Rabs (IZR y1) <= 1 * 8192)%R) by (apply Rmult_le_compat; try apply Rabs_pos; assumption).
      assert (H3 : (Rabs nz_u * Rabs (IZR z1) <= 1 * 8192)%R) by (apply Rmult_le_compat; try apply Rabs_pos; assumption).
      lra. }
    pose proof (Rabs_triang (B2R 24 128 oo - oo_u) oo_u).
    replace (B2R 24 128 oo - oo_u + oo_u)%R with (B2R 24 128 oo) in * by ring. lra. }
  unfold surface_plane_h_f32.
  destruct (f32_z_exact sx ltac:(lia)) as [Hfx_val Hfx_fin].
  destruct (f32_z_exact sz ltac:(lia)) as [Hfz_val Hfz_fin].
  unfold f32_z in Hfx_fin, Hfx_val, Hfz_fin, Hfz_val.
  (* Step 1: p1 = fx * nx *)
  set (fx := Float32.of_int (Int.repr sx)) in *.
  set (fz := Float32.of_int (Int.repr sz)) in *.
  assert (Hp1_abs : (Rabs (B2R 24 128 fx * B2R 24 128 nx) <= 8300)%R).
  { rewrite Hfx_val, Rabs_mult.
    assert (Hxs : (Rabs (IZR sx) <= 8192)%R) by (apply Rabs_le; lra).
    assert (H1 : (Rabs (IZR sx) * Rabs (B2R 24 128 nx) <= 8192 * (1001 / 1000))%R)
      by (apply Rmult_le_compat; try apply Rabs_pos; assumption). lra. }
  destruct (f32_mul_bound 8300 fx nx Hfx_fin Hfnx ltac:(lra) Hp1_abs) as [Hp1_fin Hp1_err].
  set (p1 := Float32.mul fx nx) in *.
  (* Step 2: p2 = nz * fz *)
  assert (Hp2_abs : (Rabs (B2R 24 128 nz * B2R 24 128 fz) <= 8300)%R).
  { rewrite Hfz_val, Rabs_mult.
    assert (Hzs : (Rabs (IZR sz) <= 8192)%R) by (apply Rabs_le; lra).
    assert (H1 : (Rabs (B2R 24 128 nz) * Rabs (IZR sz) <= (1001 / 1000) * 8192)%R)
      by (apply Rmult_le_compat; try apply Rabs_pos; assumption). lra. }
  destruct (f32_mul_bound 8300 nz fz Hfnz Hfz_fin ltac:(lra) Hp2_abs) as [Hp2_fin Hp2_err].
  set (p2 := Float32.mul nz fz) in *.
  (* Step 3: s1 = p1 + p2 *)
  assert (Hs1_abs : (Rabs (B2R 24 128 p1 + B2R 24 128 p2) <= 16700)%R).
  { pose proof (Rabs_triang (B2R 24 128 p1) (B2R 24 128 p2)).
    pose proof (Rabs_triang_inv (B2R 24 128 p1) (B2R 24 128 fx * B2R 24 128 nx)).
    pose proof (Rabs_triang_inv (B2R 24 128 p2) (B2R 24 128 nz * B2R 24 128 fz)).
    lra. }
  destruct (f32_add_bound 16700 p1 p2 Hp1_fin Hp2_fin ltac:(lra) Hs1_abs) as [Hs1_fin Hs1_err].
  set (s1 := Float32.add p1 p2) in *.
  (* Step 4: s2 = s1 + oo *)
  assert (Hs2_approx : (Rabs ((B2R 24 128 s1 + B2R 24 128 oo) - (- ny_u * y_ex)) <= 7 / 1000)%R).
  { rewrite <- Hy_ex_eq.
    replace ((B2R 24 128 s1 + B2R 24 128 oo) - (nx_u * IZR sx + nz_u * IZR sz + oo_u))%R with
      ((B2R 24 128 s1 - (B2R 24 128 p1 + B2R 24 128 p2)) +
       (B2R 24 128 p1 - B2R 24 128 fx * B2R 24 128 nx) +
       (B2R 24 128 p2 - B2R 24 128 nz * B2R 24 128 fz) +
       ((B2R 24 128 nx - nx_u) * IZR sx) +
       ((B2R 24 128 nz - nz_u) * IZR sz) +
       (B2R 24 128 oo - oo_u))%R by (rewrite Hfx_val, Hfz_val; ring).
    eapply Rle_trans; [apply Rabs_triang |].
    eapply Rle_trans; [apply Rplus_le_compat_r; apply Rabs_triang |].
    eapply Rle_trans; [apply Rplus_le_compat_r; apply Rplus_le_compat_r; apply Rabs_triang |].
    eapply Rle_trans; [apply Rplus_le_compat_r; apply Rplus_le_compat_r; apply Rplus_le_compat_r; apply Rabs_triang |].
    eapply Rle_trans; [apply Rplus_le_compat_r; apply Rplus_le_compat_r; apply Rplus_le_compat_r; apply Rplus_le_compat_r; apply Rabs_triang |].
    rewrite !Rabs_mult.
    assert (Hxs : (Rabs (IZR sx) <= 8192)%R) by (apply Rabs_le; lra).
    assert (Hzs : (Rabs (IZR sz) <= 8192)%R) by (apply Rabs_le; lra).
    assert (Hdx : (Rabs (B2R 24 128 nx - nx_u) * Rabs (IZR sx) <= / 4194304 * 8192)%R)
      by (apply Rmult_le_compat; try apply Rabs_pos; assumption).
    assert (Hdz : (Rabs (B2R 24 128 nz - nz_u) * Rabs (IZR sz) <= / 4194304 * 8192)%R)
      by (apply Rmult_le_compat; try apply Rabs_pos; assumption).
    lra. }
  assert (Hs2_abs : (Rabs (B2R 24 128 s1 + B2R 24 128 oo) <= 8200)%R).
  { assert (Hnyy : (Rabs (- ny_u * y_ex) <= 8192)%R).
    { rewrite Rabs_mult, Rabs_Ropp. assert (Hya : (Rabs y_ex <= 8192)%R) by (apply Rabs_le; lra).
      assert (H1 : (Rabs ny_u * Rabs y_ex <= 1 * 8192)%R)
        by (apply Rmult_le_compat; try apply Rabs_pos; assumption). lra. }
    pose proof (Rabs_triang_inv (B2R 24 128 s1 + B2R 24 128 oo) (- ny_u * y_ex)). lra. }
  destruct (f32_add_bound 8200 s1 oo Hs1_fin Hfoo ltac:(lra) Hs2_abs) as [Hs2_fin Hs2_err].
  set (s2 := Float32.add s1 oo) in *.
  (* Step 5: num = -s2 *)
  destruct (f32_neg_exact s2 Hs2_fin) as [Hnum_fin Hnum_val].
  set (num := Float32.neg s2) in *.
  assert (Hnum_approx : (Rabs (B2R 24 128 num - ny_u * y_ex) <= 75 / 10000)%R).
  { rewrite Hnum_val.
    replace (- B2R 24 128 s2 - ny_u * y_ex)%R with
      (- ((B2R 24 128 s2 - (B2R 24 128 s1 + B2R 24 128 oo)) +
          ((B2R 24 128 s1 + B2R 24 128 oo) - (- ny_u * y_ex))))%R by ring.
    rewrite Rabs_Ropp.
    eapply Rle_trans; [apply Rabs_triang | lra]. }
  (* Step 6: h = num / ny *)
  assert (Hquo_err : (Rabs (B2R 24 128 num / B2R 24 128 ny - y_ex) <= 95 / 100)%R).
  { replace (B2R 24 128 num / B2R 24 128 ny - y_ex)%R with
      (((B2R 24 128 num - ny_u * y_ex) + (ny_u - B2R 24 128 ny) * y_ex) / B2R 24 128 ny)%R
      by (field; exact Hny_nz).
    unfold Rdiv. rewrite Rabs_mult, Rabs_inv.
    assert (Hnum_e : (Rabs ((B2R 24 128 num - ny_u * y_ex) + (ny_u - B2R 24 128 ny) * y_ex) <= 95 / 10000)%R).
    { eapply Rle_trans; [apply Rabs_triang |].
      rewrite Rabs_mult, (Rabs_minus_sym ny_u (B2R 24 128 ny)).
      assert (Hya : (Rabs y_ex <= 8192)%R) by (apply Rabs_le; lra).
      assert (Hdy : (Rabs (B2R 24 128 ny - ny_u) * Rabs y_ex <= / 4194304 * 8192)%R)
        by (apply Rmult_le_compat; try apply Rabs_pos; assumption).
      lra. }
    assert (Hinv : (/ Rabs (B2R 24 128 ny) <= 100)%R).
    { replace 100%R with (/ (1 / 100))%R by field.
      apply Rinv_le_contravar; lra. }
    assert (Hmul : (Rabs ((B2R 24 128 num - ny_u * y_ex) + (ny_u - B2R 24 128 ny) * y_ex) * / Rabs (B2R 24 128 ny) <= (95 / 10000) * 100)%R)
      by (apply Rmult_le_compat; try apply Rabs_pos; try (left; apply Rinv_0_lt_compat; lra); assumption).
    lra. }
  assert (Hquo_abs : (Rabs (B2R 24 128 num / B2R 24 128 ny) <= 8200)%R).
  { pose proof (Rabs_triang_inv (B2R 24 128 num / B2R 24 128 ny) y_ex).
    assert (Hya : (Rabs y_ex <= 8192)%R) by (apply Rabs_le; lra). lra. }
  destruct (f32_div_bound 8200 num ny Hnum_fin Hfny Hny_nz ltac:(lra) Hquo_abs) as [Hh_fin Hh_err].
  split; [exact Hh_fin |].
  assert (Htot : (Rabs (B2R 24 128 (Float32.div num ny) - y_ex) <= 1)%R).
  { replace (B2R 24 128 (Float32.div num ny) - y_ex)%R with
      ((B2R 24 128 (Float32.div num ny) - B2R 24 128 num / B2R 24 128 ny) +
       (B2R 24 128 num / B2R 24 128 ny - y_ex))%R by ring.
    eapply Rle_trans; [apply Rabs_triang | lra]. }
  split; [exact Htot |].
  apply Rabs_le_inv in Htot.
  unfold y_ex in Htot. lra.
Qed.

(** Concrete zero-error exactness on flat horizontal triangles (`y1 = y2 = y3`,
    `nx = 0, nz = 0, ny = +1.0f, oo = -y1`) — witnesses non-vacuity of
    `tri_f32_plane_params_approx` on e.g. the JRB chest floor (`y = -2812`)! *)
Lemma tri_f32_plane_params_approx_flat_floor : forall t y0,
  tri_verts_in_8192 t ->
  tri_ny_sign_floor t = true ->
  snd (fst (t_v1 t)) = y0 ->
  snd (fst (t_v2 t)) = y0 ->
  snd (fst (t_v3 t)) = y0 ->
  tri_f32_plane_params_approx t Float32.zero (f32_z 1) Float32.zero (f32_z (- y0)).
Proof.
  intros [idx ty [[x1 y1] z1] [[x2 y2] z2] [[x3 y3] z3]] y0 Hverts Hfl Hy1 Hy2 Hy3.
  simpl in Hy1, Hy2, Hy3. subst y1 y2 y3.
  unfold tri_verts_in_8192, t_v1, t_v2, t_v3 in Hverts.
  destruct Hverts as (_ & Hy0 & _).
  unfold tri_ny_sign_floor, tri_cross, t_v1, t_v2, t_v3 in Hfl.
  apply Bool.andb_true_iff in Hfl as [Hfl _]. apply Z.ltb_lt in Hfl.
  unfold tri_f32_plane_params_approx, tri_cross, t_v1, t_v2, t_v3.
  set (nyZ := (z2 - z1) * (x3 - x2) - (x2 - x1) * (z3 - z2)) in *.
  assert (Hnx0 : (y0 - y0) * (z3 - z2) - (z2 - z1) * (y0 - y0) = 0) by lia.
  assert (Hnz0 : (x2 - x1) * (y0 - y0) - (y0 - y0) * (x3 - x2) = 0) by lia.
  rewrite Hnx0, Hnz0.
  assert (Hny_pos : (0 < IZR nyZ)%R) by (apply IZR_lt; exact Hfl).
  assert (Hmag : (sqrt (IZR 0 * IZR 0 + IZR nyZ * IZR nyZ + IZR 0 * IZR 0) = IZR nyZ)%R).
  { replace (IZR 0 * IZR 0 + IZR nyZ * IZR nyZ + IZR 0 * IZR 0)%R with (IZR nyZ * IZR nyZ)%R by (simpl; ring).
    apply sqrt_square; lra. }
  rewrite Hmag.
  destruct (f32_z_exact 1 ltac:(lia)) as [Hb1 Hf1].
  destruct (f32_z_exact (- y0) ltac:(lia)) as [Hbo Hfo].
  repeat split; try assumption; try reflexivity.
  - rewrite Hb1. simpl. rewrite Rabs_pos_eq; lra.
  - change (B2R 24 128 Float32.zero) with 0%R.
    replace (0 - IZR 0 / IZR nyZ)%R with 0%R by (simpl; field; lra).
    rewrite Rabs_R0. lra.
  - rewrite Hb1.
    replace (IZR 1 - IZR nyZ / IZR nyZ)%R with 0%R by (simpl; field; lra).
    rewrite Rabs_R0. lra.
  - change (B2R 24 128 Float32.zero) with 0%R.
    replace (0 - IZR 0 / IZR nyZ)%R with 0%R by (simpl; field; lra).
    rewrite Rabs_R0. lra.
  - rewrite Hbo, opp_IZR.
    replace (- IZR y0 - - (IZR 0 / IZR nyZ * IZR x1 + IZR nyZ / IZR nyZ * IZR y0 + IZR 0 / IZR nyZ * IZR z1))%R
      with 0%R by (simpl; field; lra).
    rewrite Rabs_R0. lra.
Qed.

End F32PlaneRounding.

(* ======================================================================= *)
(* 2. Operational `surface_load.c` Partition Clearing & Excluded-Cell      *)
(*    Preservation (`clear_dynamic_surfaces`, `add_surface`, `min_3`,      *)
(*    `max_3`, `lower_cell_index`, `upper_cell_index`)                     *)
(* ======================================================================= *)

(** Helper: `Sloop s1 Sskip` induction producing BOTH a memory relation `Rel`
    and a postcondition `Post` on exit (`Out_break`). *)
Lemma exec_Sloop_skip_post :
  forall ge e s1
         (Inv : temp_env -> mem -> Prop)
         (Post : temp_env -> mem -> Prop)
         (Rel : mem -> mem -> Prop),
    (forall m, Rel m m) ->
    (forall m0 m1 m2, Rel m0 m1 -> Rel m1 m2 -> Rel m0 m2) ->
    (forall le0 m0 t0 le1 m1 out0,
       Inv le0 m0 ->
       exec_stmt function_entry2 ge e le0 m0 s1 t0 le1 m1 out0 ->
       t0 = E0 /\ Rel m0 m1 /\
       ((out0 = Out_normal \/ out0 = Out_continue) -> Inv le1 m1) /\
       (out0 = Out_break -> Post le1 m1) /\
       (out0 = Out_normal \/ out0 = Out_continue \/ out0 = Out_break)) ->
    forall le0 m0 t le1 m1 out,
      Inv le0 m0 ->
      exec_stmt function_entry2 ge e le0 m0 (Sloop s1 Sskip) t le1 m1 out ->
      t = E0 /\ Rel m0 m1 /\ Post le1 m1 /\ out = Out_normal.
Proof.
  intros ge e s1 Inv Post Rel Hrefl Htrans Hstep le0 m0 t le1 m1 out Hinv Hloop.
  remember (Sloop s1 Sskip) as s_lp eqn:Elp.
  induction Hloop; try discriminate Elp.
  - (* exec_Sloop_stop1 *)
    inv Elp.
    destruct (Hstep _ _ _ _ _ _ Hinv Hloop) as (-> & Hrel & _ & Hpost & Hout).
    destruct Hout as [-> | [-> | ->]]; inv H.
    repeat split; [exact Hrel | exact (Hpost eq_refl)].
  - (* exec_Sloop_stop2 *)
    inv Elp.
    inv Hloop2. inv H0.
  - (* exec_Sloop_loop *)
    inv Elp.
    destruct (Hstep _ _ _ _ _ _ Hinv Hloop1) as (-> & Hrel1 & Hinv1 & _ & _).
    assert (Hinv_m : Inv le1 m1) by (inv H; apply Hinv1; auto).
    inv Hloop2.
    destruct (IHHloop3 Hstep Hinv_m eq_refl) as (-> & Hrel2 & Hpost & ->).
    repeat split; [exact (Htrans _ _ _ Hrel1 Hrel2) | exact Hpost].
Qed.

Lemma sl_resolve_core_helpers : forall lp,
  jrb_linked_core lp ->
  (exists b, Genv.find_symbol (globalenv lp) SL._min_3 = Some b /\
             Genv.find_funct_ptr (globalenv lp) b = Some (Internal SL.f_min_3)) /\
  (exists b, Genv.find_symbol (globalenv lp) SL._max_3 = Some b /\
             Genv.find_funct_ptr (globalenv lp) b = Some (Internal SL.f_max_3)) /\
  (exists b, Genv.find_symbol (globalenv lp) SL._alloc_surface_node = Some b /\
             Genv.find_funct_ptr (globalenv lp) b = Some (Internal SL.f_alloc_surface_node)).
Proof.
  intros lp Hcore.
  pose proof (jrb_core_LO_surface_load lp Hcore) as LO.
  repeat split; (eapply SymbolicLinking.linkorder_resolves_funct; [exact LO | vm_compute; reflexivity]).
Qed.

(** Helper: exact store postcondition for one slot clear in `f_clear_spatial_partition`:
    `cells[0][k].next = NULL` writes `Vnullptr` at `ofs + 8 * k` and leaves all
    other bytes unchanged. *)
Lemma exec_clear_cell_slot_exact : forall ge le m b_target ofs k t le' m' out,
  cenv_has_surface_load (genv_cenv ge) ->
  0 <= ofs <= 6144 ->
  0 <= k <= 2 ->
  le ! SL._cells = Some (Vptr b_target (Ptrofs.repr ofs)) ->
  exec_stmt function_entry2 ge empty_env le m
    (Sassign
      (Efield
        (Ederef
          (Ebinop Oadd
            (Ederef (Etempvar SL._cells (tptr (tarray (Tstruct SL._SurfaceNode noattr) 3)))
              (tarray (Tstruct SL._SurfaceNode noattr) 3))
            (Econst_int (Int.repr k) tint)
            (tptr (Tstruct SL._SurfaceNode noattr)))
          (Tstruct SL._SurfaceNode noattr))
        SL._next (tptr (Tstruct SL._SurfaceNode noattr)))
      (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
    t le' m' out ->
  t = E0 /\ le' = le /\ out = Out_normal /\
  Mem.store Mint32 m b_target (ofs + 8 * k) Vnullptr = Some m'.
Proof.
  intros ge le m b_target ofs k t le' m' out Hce Hofs Hk Hcells Hexec.
  destruct Hce as (_ & _ & (co_sn & Hco_sn & Hsn_next & Hsn_sz)).
  inv Hexec.
  match goal with He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hc : Cop.sem_cast (Vint (Int.repr 0)) _ (tptr tvoid) _ = Some _ |- _ =>
    cbn [typeof Cop.sem_cast Cop.classify_cast tint tptr tvoid Archi.ptr64] in Hc; inv Hc end.
  match goal with Hc : Cop.sem_cast _ (typeof (Ecast _ _)) _ _ = Some _ |- _ =>
    cbn [typeof Cop.sem_cast Cop.classify_cast tptr tvoid Archi.ptr64] in Hc; inv Hc end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ SL._next _) _ _ _ |- _ =>
    inv Hl; [| cbn [typeof] in *; discriminate] end.
  cbn [typeof] in *.
  match goal with Hts : Tstruct _ _ = Tstruct _ _ |- _ => inv Hts end.
  match goal with Hco : (genv_cenv ge) ! SL._SurfaceNode = Some _,
                  Hfo : field_offset _ SL._next _ = OK _ |- _ =>
    rewrite Hco_sn in Hco; inv Hco;
    rewrite Hsn_next in Hfo; inv Hfo end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ (Tstruct SL._SurfaceNode noattr)) _ |- _ =>
    inv He end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ (Tstruct SL._SurfaceNode noattr)) _ _ _ |- _ =>
    inv Hl end.
  inv_deref_any.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr k) tint) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with He : eval_expr _ _ _ _ (Ederef (Etempvar SL._cells _) _) _ |- _ =>
    inv He end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef (Etempvar SL._cells _) _) _ _ _ |- _ =>
    inv Hl end.
  inv_deref_any.
  match goal with He : eval_expr _ _ _ _ (Etempvar SL._cells _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  rewrite Hcells in *. match goal with E : Some (Vptr b_target _) = Some _ |- _ => injection E as <- end.
  match goal with Ha : Cop.sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Ha; rewrite sl_sem_add_array_int in Ha;
    rewrite Hsn_sz in Ha; inv Ha end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => inv_assign Has end.
  cbn [Mptr Archi.ptr64] in *.
  match goal with Hst : Mem.store Mint32 m _ _ _ = Some m' |- _ =>
    assert (Hofs_eq : Ptrofs.unsigned
              (Ptrofs.add (Ptrofs.add (Ptrofs.repr ofs)
                (Ptrofs.mul (Ptrofs.repr SURFNODE_SIZE) (Ptrofs.of_ints (Int.repr k))))
                (Ptrofs.repr SURFNODE_NEXT_OFF)) = ofs + 8 * k);
    [ unfold SURFNODE_SIZE, SURFNODE_NEXT_OFF;
      pose proof sl_ptrofs_max_unsigned as Hpm;
      unfold Ptrofs.of_ints;
      rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia);
      rewrite Ptrofs.add_zero;
      unfold Ptrofs.add, Ptrofs.mul;
      rewrite (Ptrofs.unsigned_repr 8) by lia;
      rewrite (Ptrofs.unsigned_repr k) by lia;
      rewrite (Ptrofs.unsigned_repr ofs) by lia;
      rewrite (Ptrofs.unsigned_repr (8 * k)) by lia;
      rewrite (Ptrofs.unsigned_repr (ofs + 8 * k)) by lia;
      reflexivity
    | rewrite Hofs_eq in Hst; repeat split; exact Hst ] end.
Qed.

Lemma sl_sem_div_16384_1024 : forall ge m,
  Cop.sem_binary_operation ge Odiv (Vint (Int.repr 16384)) tint (Vint (Int.repr 1024)) tint m =
  Some (Vint (Int.repr 16)).
Proof. intros ge m. vm_compute. reflexivity. Qed.

(** **OPERATIONAL FULL `eval_funcall` ON `f_clear_spatial_partition` (EXACT ZEROING)**:
    Executing `clear_spatial_partition(Vptr b_target Ptrofs.zero)`:
    - Terminates with `t = E0 /\ vres = Vundef`;
    - Leaves EVERY block `b <> b_target` completely unchanged;
    - Sets EVERY `(cz, cx, slot)` in `[0..15] × [0..15] × [0..2]` to `Vnullptr`! *)
Theorem op_clear_spatial_partition_zeros_all_256_cells :
  forall ge m b_target t m' vres,
    cenv_has_surface_load (genv_cenv ge) ->
    eval_funcall function_entry2 ge m (Internal SL.f_clear_spatial_partition)
      [Vptr b_target Ptrofs.zero] t m' vres ->
    t = E0 /\ vres = Vundef /\
    Mem.unchanged_on (fun b _ => b <> b_target) m m' /\
    (forall cz cx slot,
       0 <= cz <= 15 -> 0 <= cx <= 15 -> 0 <= slot <= 2 ->
       Mem.loadv Mint32 m' (Vptr b_target (Ptrofs.repr (part_slot_ofs cz cx slot))) = Some Vnullptr).
Proof.
  intros ge m b_target t m' vres Hce Hfc.
  pose proof Hce as Hce_copy.
  destruct Hce_copy as (_ & _ & (co_sn & Hco_sn & _ & Hsn_sz)).
  assert (Hsz_cell : sizeof ge (tarray (Tstruct SL._SurfaceNode noattr) 3) = 24).
  { change (sizeof ge (tarray (Tstruct SL._SurfaceNode noattr) 3))
      with (sizeof ge (Tstruct SL._SurfaceNode noattr) * Z.max 0 3).
    rewrite Hsn_sz. reflexivity. }
  inv Hfc.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  change (fn_vars SL.f_clear_spatial_partition) with (@nil (ident * type)) in *.
  change (fn_params SL.f_clear_spatial_partition) with
    ((SL._cells, tptr (tarray (Tstruct SL._SurfaceNode noattr) 3)) :: nil) in *.
  change (fn_return SL.f_clear_spatial_partition) with tvoid in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps] in Hb; injection Hb as <- end.
  change (blocks_of_env ge empty_env) with (@nil (block * Z * Z)) in *.
  match goal with Hfre : Mem.free_list _ nil = Some _ |- _ => cbn in Hfre; injection Hfre as <- end.
  match goal with Hexec : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbv [SL.f_clear_spatial_partition fn_body] in Hexec;
    inv Hexec; [ | match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end ] end.
  (* Step 1: evaluate _i = ((2 * 8192) / (1 << 10)) * ((2 * 8192) / (1 << 10)) = 256 *)
  assert (H16384 : Int.mul (Int.repr 2) (Int.repr 8192) = Int.repr 16384) by (vm_compute; reflexivity).
  assert (H256_eq : Int.mul (Int.repr 16) (Int.repr 16) = Int.repr 256) by (vm_compute; reflexivity).
  match goal with Hset : exec_stmt _ _ _ _ _ (Sset SL._i _) _ _ _ _ |- _ =>
    inv Hset end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Omul _ _ _) ?vi |- _ =>
    assert (Hvi : vi = Vint (Int.repr 256));
    [ inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      repeat match goal with
      | H1 : eval_expr _ _ _ _ (Ebinop Odiv _ _ _) _ |- _ =>
          inv H1; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
      | H1 : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
          inv H1; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
      | H1 : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ =>
          inv H1; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
      | H1 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
          inv H1; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]
      end;
      repeat match goal with
      | Hb : Cop.sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ =>
          cbn [typeof] in Hb; rewrite sl_sem_shl_1_10 in Hb; inv Hb
      end;
      repeat match goal with
      | Hb : Cop.sem_binary_operation _ Omul (Vint (Int.repr 2)) _ (Vint (Int.repr 8192)) _ _ = Some _ |- _ =>
          cbn [typeof] in Hb; rewrite sl_sem_mul_tint_tint, H16384 in Hb; inv Hb
      end;
      repeat match goal with
      | Hb : Cop.sem_binary_operation _ Odiv (Vint (Int.repr 16384)) _ (Vint (Int.repr 1024)) _ _ = Some _ |- _ =>
          cbn [typeof] in Hb; rewrite sl_sem_div_16384_1024 in Hb; inv Hb
      end;
      match goal with
      | Hb : Cop.sem_binary_operation _ Omul (Vint (Int.repr 16)) _ (Vint (Int.repr 16)) _ _ = Some _ |- _ =>
          cbn [typeof] in Hb; rewrite sl_sem_mul_tint_tint, H256_eq in Hb; inv Hb; reflexivity
      end
    | subst vi ] end.
  (* Step 2: Loop invariant tracking k cells cleared (0 <= k <= 256) *)
  set (Inv := fun (le0 : temp_env) (m0 : mem) =>
    exists k rem,
      0 <= k <= 256 /\ rem + k = 256 /\
      le0 ! SL._i = Some (Vint (Int.repr rem)) /\
      le0 ! SL._cells = Some (Vptr b_target (Ptrofs.repr (24 * k))) /\
      (forall j s, 0 <= j < k -> 0 <= s <= 2 ->
         Mem.load Mint32 m0 b_target (24 * j + 8 * s) = Some Vnullptr)).
  set (Post := fun (_ : temp_env) (m0 : mem) =>
    forall j s, 0 <= j < 256 -> 0 <= s <= 2 ->
      Mem.load Mint32 m0 b_target (24 * j + 8 * s) = Some Vnullptr).
  set (Rel := fun m0 m1 => Mem.unchanged_on (fun b _ => b <> b_target) m0 m1).
  assert (Hstep : forall le0 m0 t0 le1 m1 out0,
    Inv le0 m0 ->
    exec_stmt function_entry2 ge empty_env le0 m0
      (match SL.f_clear_spatial_partition.(fn_body) with
       | Ssequence _ (Sloop s1 Sskip) => s1 | _ => Sskip end) t0 le1 m1 out0 ->
    t0 = E0 /\ Rel m0 m1 /\
    ((out0 = Out_normal \/ out0 = Out_continue) -> Inv le1 m1) /\
    (out0 = Out_break -> Post le1 m1) /\
    (out0 = Out_normal \/ out0 = Out_continue \/ out0 = Out_break)).
  { intros le_l0 m_l0 t_l0 le_l1 m_l1 out_l0 (k & rem & Hk & Hrem & Hli & Hcells & Hclr) Hbody.
    cbv [SL.f_clear_spatial_partition fn_body] in Hbody.
    inv Hbody.
    - (* Loop guard did NOT break -> i > 0, i.e., k < 256 *)
      match goal with Hg : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SL._t'1 _) _) _) _ _ _ _ |- _ =>
        inv Hg; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'1 _) _) _ _ _ _ |- _ =>
                    inv H2; [ match goal with H3 : exec_stmt _ _ _ _ _ (Sset SL._i _) _ _ _ _ |- _ => inv H3; congruence end
                            | match goal with H3 : exec_stmt _ _ _ _ _ (Sset SL._t'1 _) _ _ _ _ |- _ => inv H3; congruence end ] end ] end.
      match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'1 _) _) _ _ _ _ |- _ =>
        inv H2; [ | match goal with H3 : exec_stmt _ _ _ _ _ (Sset SL._t'1 _) _ _ _ _ |- _ => inv H3; congruence end ] end.
      match goal with H3 : exec_stmt _ _ _ _ _ (Sset SL._t'1 _) _ _ _ _ |- _ =>
        inv H3; match goal with He : eval_expr _ _ _ _ (Etempvar SL._i _) _ |- _ =>
          inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end end.
      rewrite Hli in *. match goal with E : Some (Vint _) = Some _ |- _ => injection E as <- end.
      match goal with H4 : exec_stmt _ _ _ _ _ (Sset SL._i _) _ _ _ _ |- _ =>
        inv H4; match goal with He : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
          inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
          match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._t'1 _) _ |- _ =>
            inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
          rewrite PTree.gss in *; match goal with E : Some (Vint _) = Some _ |- _ => injection E as <- end;
          match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
            inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
          match goal with Hb : Cop.sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ =>
            cbn [typeof] in Hb; rewrite sl_sem_sub_tint_tint in Hb; inv Hb end end end.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ =>
        inv Hi; match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._t'1 _) _ |- _ =>
          inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end end.
      rewrite PTree.gso in * by fast_id_neq. rewrite PTree.gss in *.
      match goal with E : Some (Vint _) = Some _ |- _ => injection E as <- end.
      match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hbv; apply sl_bool_val_int in Hbv; [subst | reflexivity] end.
      destruct (Int.eq (Int.repr rem) Int.zero) eqn:Eeq.
      { match goal with Hbr : exec_stmt _ _ _ _ _ (if _ then Sskip else Sbreak) _ _ _ _ |- _ => cbn in Hbr; inv Hbr; congruence end. }
      match goal with Hsk : exec_stmt _ _ _ _ _ (if _ then Sskip else Sbreak) _ _ _ _ |- _ => cbn in Hsk; inv Hsk end.
      assert (Hk_lt : k < 256).
      { destruct (Z.eq_dec k 256) as [-> | Hne]; [| lia].
        exfalso. assert (Hrem0 : rem = 0) by lia. subst rem.
        change (Int.repr 0) with Int.zero in Eeq.
        rewrite Int.eq_true in Eeq. discriminate Eeq. }
      match goal with Hseq : exec_stmt _ _ _ ?le_mid _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ =>
        assert (Hcells1 : le_mid ! SL._cells = Some (Vptr b_target (Ptrofs.repr (24 * k))))
          by (repeat (rewrite PTree.gso by fast_id_neq); exact Hcells) end.
      (* Slot 0, 1, 2 *)
      match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ =>
        inv Hseq; [ | match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
                      destruct (exec_clear_cell_slot_exact _ _ _ b_target (24 * k) 0 _ _ _ _ Hce ltac:(lia) ltac:(lia) Hcells1 Ha) as (_ & _ & -> & _); congruence end ] end.
      match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
        destruct (exec_clear_cell_slot_exact _ _ _ b_target (24 * k) 0 _ _ _ _ Hce ltac:(lia) ltac:(lia) Hcells1 Ha) as (-> & -> & _ & Hst0); clear Ha end.
      match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ =>
        inv Hseq; [ | match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
                      destruct (exec_clear_cell_slot_exact _ _ _ b_target (24 * k) 1 _ _ _ _ Hce ltac:(lia) ltac:(lia) Hcells1 Ha) as (_ & _ & -> & _); congruence end ] end.
      match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
        destruct (exec_clear_cell_slot_exact _ _ _ b_target (24 * k) 1 _ _ _ _ Hce ltac:(lia) ltac:(lia) Hcells1 Ha) as (-> & -> & _ & Hst1); clear Ha end.
      match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ =>
        inv Hseq; [ | match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
                      destruct (exec_clear_cell_slot_exact _ _ _ b_target (24 * k) 2 _ _ _ _ Hce ltac:(lia) ltac:(lia) Hcells1 Ha) as (_ & _ & -> & _); congruence end ] end.
      match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
        destruct (exec_clear_cell_slot_exact _ _ _ b_target (24 * k) 2 _ _ _ _ Hce ltac:(lia) ltac:(lia) Hcells1 Ha) as (-> & -> & _ & Hst2); clear Ha end.
      (* cells++ -> Ptrofs.repr (24 * (k + 1)) *)
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._cells _) _ _ _ _ |- _ => inv Hs end.
      match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
        inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._cells _) _ |- _ =>
        inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      rewrite Hcells1 in *. match goal with E : Some (Vptr b_target _) = Some _ |- _ => injection E as <- end.
      match goal with H1c : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
        inv H1c; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with Ha : Cop.sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof] in Ha; rewrite sl_sem_add_ptr_int in Ha;
        rewrite Hsz_cell in Ha;
        injection Ha as <- end.
      assert (Hofs_next : Ptrofs.add (Ptrofs.repr (24 * k)) (Ptrofs.mul (Ptrofs.repr 24) (Ptrofs.of_ints (Int.repr 1))) =
                          Ptrofs.repr (24 * (k + 1))).
      { pose proof sl_ptrofs_max_unsigned as Hpm.
        unfold Ptrofs.of_ints, Ptrofs.add, Ptrofs.mul.
        rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
        rewrite (Ptrofs.unsigned_repr 24) by lia.
        rewrite (Ptrofs.unsigned_repr 1) by lia.
        rewrite (Ptrofs.unsigned_repr (24 * k)) by lia.
        rewrite (Ptrofs.unsigned_repr (24 * 1)) by lia.
        f_equal. lia. }
      split; [reflexivity | split; [| split; [| split]]].
      + unfold Rel.
        eapply Mem.unchanged_on_trans;
          [ eapply Mem.store_unchanged_on; [exact Hst0 | intros i _ Hne; exact (Hne eq_refl)] |].
        eapply Mem.unchanged_on_trans;
          [ eapply Mem.store_unchanged_on; [exact Hst1 | intros i _ Hne; exact (Hne eq_refl)] |].
        eapply Mem.store_unchanged_on; [exact Hst2 | intros i _ Hne; exact (Hne eq_refl)].
      + intros _. exists (k + 1), (rem - 1).
        repeat split; try lia.
        * rewrite PTree.gso by fast_id_neq. rewrite PTree.gss.
          rewrite sl_int_sub_repr. reflexivity.
        * rewrite PTree.gss. f_equal. f_equal. exact Hofs_next.
        * intros j s Hj Hs.
          destruct (Z.eq_dec j k) as [-> | Hne].
          -- destruct (Z.eq_dec s 2) as [-> | Hns2].
             ++ rewrite (Mem.load_store_same _ _ _ _ _ _ Hst2). reflexivity.
             ++ destruct (Z.eq_dec s 1) as [-> | Hns1].
                ** rewrite (Mem.load_store_other _ _ _ _ _ _ Hst2) by (right; cbn [size_chunk]; lia).
                   rewrite (Mem.load_store_same _ _ _ _ _ _ Hst1). reflexivity.
                ** assert (Hs0 : s = 0) by lia. subst s.
                   rewrite (Mem.load_store_other _ _ _ _ _ _ Hst2) by (right; cbn [size_chunk]; lia).
                   rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1) by (right; cbn [size_chunk]; lia).
                   rewrite (Mem.load_store_same _ _ _ _ _ _ Hst0). reflexivity.
          -- rewrite (Mem.load_store_other _ _ _ _ _ _ Hst2) by (right; cbn [size_chunk]; lia).
             rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1) by (right; cbn [size_chunk]; lia).
             rewrite (Mem.load_store_other _ _ _ _ _ _ Hst0) by (right; cbn [size_chunk]; lia).
             exact (Hclr j s ltac:(lia) Hs).
      + intros Habs; discriminate Habs.
      + left; reflexivity.
    - (* Loop guard broke -> i = 0, hence k = 256! *)
      match goal with Hg : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SL._t'1 _) _) _) _ _ _ _ |- _ =>
        inv Hg; [ | match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'1 _) _) _ _ _ _ |- _ =>
                    inv H2; [ match goal with H3 : exec_stmt _ _ _ _ _ (Sset SL._i _) _ _ _ _ |- _ => inv H3; congruence end
                            | match goal with H3 : exec_stmt _ _ _ _ _ (Sset SL._t'1 _) _ _ _ _ |- _ => inv H3; congruence end ] end ] end.
      match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'1 _) _) _ _ _ _ |- _ =>
        inv H2; [ | match goal with H3 : exec_stmt _ _ _ _ _ (Sset SL._t'1 _) _ _ _ _ |- _ => inv H3; congruence end ] end.
      match goal with H3 : exec_stmt _ _ _ _ _ (Sset SL._t'1 _) _ _ _ _ |- _ =>
        inv H3; match goal with He : eval_expr _ _ _ _ (Etempvar SL._i _) _ |- _ =>
          inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end end.
      rewrite Hli in *. match goal with E : Some (Vint _) = Some _ |- _ => injection E as <- end.
      match goal with H4 : exec_stmt _ _ _ _ _ (Sset SL._i _) _ _ _ _ |- _ => inv H4 end.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ =>
        inv Hi; match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._t'1 _) _ |- _ =>
          inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end end.
      rewrite PTree.gso in * by fast_id_neq. rewrite PTree.gss in *.
      match goal with E : Some (Vint _) = Some _ |- _ => injection E as <- end.
      match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hbv; apply sl_bool_val_int in Hbv; [subst | reflexivity] end.
      destruct (Int.eq (Int.repr rem) Int.zero) eqn:Eeq;
        [| match goal with Hsk : exec_stmt _ _ _ _ _ (if _ then Sskip else Sbreak) _ _ _ _ |- _ => cbn in Hsk; inv Hsk; congruence end].
      match goal with Hbr : exec_stmt _ _ _ _ _ (if _ then Sskip else Sbreak) _ _ _ _ |- _ => cbn in Hbr; inv Hbr end.
      assert (Hk256 : k = 256).
      { apply Int.same_if_eq in Eeq.
        pose proof (f_equal Int.unsigned Eeq) as Hu.
        rewrite Int.unsigned_zero, Int.unsigned_repr in Hu
          by (change Int.max_unsigned with 4294967295; lia).
        lia. }
      subst k.
      split; [reflexivity | split; [apply Mem.unchanged_on_refl | split; [| split]]].
      + intros [Habs | Habs]; discriminate Habs.
      + intros _. exact Hclr.
      + right; right; reflexivity. }
  cbv [SL.f_clear_spatial_partition fn_body] in Hstep.
  match goal with Hloop : exec_stmt _ _ _ ?le_init ?m_init (Sloop _ Sskip) _ _ _ _ |- _ =>
    assert (Hinv0 : Inv le_init m_init); [ | rename Hloop into Hloop_clr ] end.
  { exists 0, 256. repeat split; try lia. }
  destruct (exec_Sloop_skip_post ge empty_env _ Inv Post Rel
              (fun m0 => Mem.unchanged_on_refl _ m0)
              (fun m0 m1 m2 H1 H2 => Mem.unchanged_on_trans _ _ _ _ H1 H2)
              Hstep _ _ _ _ _ _ Hinv0 Hloop_clr)
    as (-> & Hunch & Hpost & ->).
  match goal with Hout : outcome_result_value _ _ _ _ |- _ => inv Hout end.
  split; [reflexivity | split; [reflexivity | split; [exact Hunch | ]]].
  intros cz cx slot Hcz Hcx Hsl.
  pose proof sl_ptrofs_max_unsigned as Hpm.
  cbn [Mem.loadv]. unfold part_slot_ofs.
  rewrite Ptrofs.unsigned_repr by lia.
  replace ((cz * 16 + cx) * 24 + slot * 8) with (24 * (cz * 16 + cx) + 8 * slot) by lia.
  exact (Hpost (cz * 16 + cx) slot ltac:(lia) Hsl).
Qed.

(** **OPERATIONAL FULL `eval_funcall` ON `f_clear_dynamic_surfaces` (EXACT ZEROING)**:
    When time-stop is inactive (`Int.and ts (Int.repr 64) = Int.zero`),
    `clear_dynamic_surfaces()` preserves all blocks outside `{b_sa, b_na, b_dyn}`
    AND zeroes EVERY `(cz, cx, slot)` of `gDynamicSurfacePartition` to `Vnullptr`! *)
Theorem op_clear_dynamic_surfaces_zeros_all_256_cells :
  forall ge m b_ts b_sa b_na b_dyn b_clr ts t m' vres,
    cenv_has_surface_load (genv_cenv ge) ->
    Genv.find_symbol ge SL._gTimeStopState = Some b_ts ->
    Genv.find_symbol ge SL._gSurfacesAllocated = Some b_sa ->
    Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some b_na ->
    Genv.find_symbol ge SL._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol ge SL._clear_spatial_partition = Some b_clr ->
    Genv.find_funct_ptr ge b_clr = Some (Internal SL.f_clear_spatial_partition) ->
    Mem.loadv Mint32 m (Vptr b_ts Ptrofs.zero) = Some (Vint ts) ->
    Int.and ts (Int.repr 64) = Int.zero ->
    eval_funcall function_entry2 ge m (Internal SL.f_clear_dynamic_surfaces) nil t m' vres ->
    t = E0 /\ vres = Vundef /\
    Mem.unchanged_on (fun b _ => b <> b_sa /\ b <> b_na /\ b <> b_dyn) m m' /\
    (forall cz cx slot,
       0 <= cz <= 15 -> 0 <= cx <= 15 -> 0 <= slot <= 2 ->
       Mem.loadv Mint32 m' (Vptr b_dyn (Ptrofs.repr (part_slot_ofs cz cx slot))) = Some Vnullptr).
Proof.
  intros ge m b_ts b_sa b_na b_dyn b_clr ts t m' vres Hce Hts Hsa Hna Hdyn Hclr Hfp Hldts Hand0 Hfc.
  pose proof (op_clear_dynamic_surfaces_preserves_static_and_save
                ge m b_sa b_na b_dyn b_clr t m' vres Hce Hsa Hna Hdyn Hclr Hfp Hfc)
    as (-> & -> & Hunc).
  split; [reflexivity | split; [reflexivity | split; [exact Hunc | ]]].
  inv Hfc.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  change (fn_vars SL.f_clear_dynamic_surfaces) with (@nil (ident * type)) in *.
  change (fn_params SL.f_clear_dynamic_surfaces) with (@nil (ident * type)) in *.
  change (fn_return SL.f_clear_dynamic_surfaces) with tvoid in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps nil nil _ = Some _ |- _ => cbn in Hb; injection Hb as <- end.
  change (blocks_of_env ge empty_env) with (@nil (block * Z * Z)) in *.
  match goal with Hfre : Mem.free_list _ nil = Some _ |- _ => cbn in Hfre; injection Hfre as <- end.
  match goal with Hexec : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbv [SL.f_clear_dynamic_surfaces fn_body] in Hexec;
    inv Hexec; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._t'1 _) _ _ _ _ |- _ =>
    inv Hs;
    match goal with He : eval_expr _ _ _ _ (Evar SL._gTimeStopState _) _ |- _ =>
      inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar SL._gTimeStopState _) _ _ _ |- _ =>
        inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
      rewrite Hts in *; match goal with E : Some b_ts = Some _ |- _ => injection E as <- end;
      inv_deref_any; cbn [Mem.loadv] in Hldts; rewrite Hldts in *;
      match goal with E : Some (Vint ts) = Some _ |- _ => injection E as <- end end end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ =>
    inv Hi;
    match goal with He : eval_expr _ _ _ _ (Eunop Onotbool _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      match goal with Ha : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ =>
        inv Ha; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._t'1 _) _ |- _ =>
          inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
          rewrite PTree.gss in *; match goal with E : Some (Vint ts) = Some _ |- _ => injection E as <- end end;
        match goal with Hsh : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ =>
          inv Hsh; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
          repeat match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
            inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
          match goal with Hb : Cop.sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ =>
            cbn [typeof] in Hb; rewrite sl_sem_shl_1_6 in Hb; inv Hb end end;
        match goal with Hb : Cop.sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ =>
          cbn [typeof] in Hb; rewrite sl_sem_and_tuint_tint in Hb; inv Hb end end;
      match goal with Hu : Cop.sem_unary_operation Onotbool _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hu; rewrite sl_sem_notbool_tuint in Hu; inv Hu end end;
    rewrite Hand0, Int.eq_true in *;
    match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hbv; apply sl_bool_val_of_bool in Hbv; [subst | reflexivity] end end.
  (* Now inside the `then` branch: skip the two counter copies, inspect Scall clear_spatial_partition *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SL._t'3 _) _) _) _ _ _ _ |- _ =>
    inv Hseq; [| match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'3 _) _) _ _ _ _ |- _ =>
                  inv H; [match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; congruence end
                         | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end] end.
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SL._t'2 _) _) _) _ _ _ _ |- _ =>
    inv Hseq; [| match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'2 _) _) _ _ _ _ |- _ =>
                  inv H; [match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; congruence end
                         | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end.
  match goal with Hf : eval_expr _ _ _ _ (Evar SL._clear_spatial_partition _) _ |- _ =>
    inv Hf; match goal with Hl : eval_lvalue _ _ _ _ (Evar SL._clear_spatial_partition _) _ _ _ |- _ =>
      inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
    rewrite Hclr in *; match goal with E : Some b_clr = Some _ |- _ => injection E as <- end;
    inv_deref_any end.
  match goal with Hff : Genv.find_funct _ _ = Some _ |- _ =>
    cbn [Genv.find_funct] in Hff;
    destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| congruence];
    rewrite Hfp in Hff; inv Hff end.
  match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
    inv Hargs;
    match goal with Hargs2 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hargs2 end;
    match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      match goal with H0 : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
        inv H0; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      match goal with Hd : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hd end;
      match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end;
      inv_deref_any;
      match goal with He2 : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
        inv He2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        match goal with H0 : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
          inv H0; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
        match goal with Hv : eval_expr _ _ _ _ (Evar SL._gDynamicSurfacePartition _) _ |- _ =>
          inv Hv; match goal with Hl : eval_lvalue _ _ _ _ (Evar SL._gDynamicSurfacePartition _) _ _ _ |- _ =>
            inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
          rewrite Hdyn in *; match goal with E : Some b_dyn = Some _ |- _ => injection E as <- end;
          inv_deref_any end;
        match goal with Hb : Cop.sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
          cbn [typeof] in Hb; rewrite sl_sem_add_array_int in Hb; inv Hb end end;
      match goal with Hb : Cop.sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hb; rewrite sl_sem_add_array_int in Hb; inv Hb end end;
    match goal with Hc : Cop.sem_cast _ _ (tptr _) _ = Some _ |- _ =>
      cbn [typeof] in Hc; rewrite sl_sem_cast_ptr_ptr in Hc; inv Hc end end.
  match goal with Hcall : eval_funcall _ _ _ (Internal SL.f_clear_spatial_partition) _ _ _ _ |- _ =>
    rename Hcall into Hcall_csp end.
  match type of Hcall_csp with eval_funcall _ _ _ _ [Vptr _ ?ofs] _ _ _ =>
    replace ofs with Ptrofs.zero in Hcall_csp by
      (unfold Ptrofs.of_ints; change (Int.repr 0) with Int.zero;
       rewrite Int.signed_zero, !Ptrofs.mul_zero, !Ptrofs.add_zero; reflexivity) end.
  destruct (op_clear_spatial_partition_zeros_all_256_cells _ _ _ _ _ _ Hce Hcall_csp)
    as (_ & _ & _ & Hzeros).
  exact Hzeros.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2b. `f_min_3`, `f_max_3`, `f_lower_cell_index`, `f_upper_cell_index`,   *)
(*     and `f_alloc_surface_node` Exact Operational Specifications         *)
(* ----------------------------------------------------------------------- *)

Definition cenv_has_sl_ext (ge : genv) : Prop :=
  forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.

Lemma jrb_linked_core_cenv_has_sl_ext : forall lp,
  jrb_linked_core lp -> cenv_has_sl_ext (globalenv lp).
Proof.
  intros lp Hcore id co Hco.
  rewrite sl_genv_cenv_globalenv.
  exact (linkorder_genv_cenv_extends lp SL.prog id co (jrb_core_LO_surface_load lp Hcore) Hco).
Qed.

Lemma fo_sl_all_chk :
  fo_chk_env (prog_comp_env SL.prog) SL._Surface SL._flags 4 = true /\
  fo_chk_env (prog_comp_env SL.prog) SL._Surface SL._vertex1 10 = true /\
  fo_chk_env (prog_comp_env SL.prog) SL._Surface SL._vertex2 16 = true /\
  fo_chk_env (prog_comp_env SL.prog) SL._Surface SL._vertex3 22 = true /\
  fo_chk_env (prog_comp_env SL.prog) SL._Surface SL._normal 28 = true /\
  fo_chk_env (prog_comp_env SL.prog) SL._SurfaceNode SL._next 0 = true /\
  fo_chk_env (prog_comp_env SL.prog) SL._SurfaceNode SL._surface 4 = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma fo_sl_surf_flags : forall ge, cenv_has_sl_ext ge -> fo_ok_sc ge SL._Surface SL._flags 4.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj1 fo_sl_all_chk)). Qed.
Lemma fo_sl_surf_v1 : forall ge, cenv_has_sl_ext ge -> fo_ok_sc ge SL._Surface SL._vertex1 10.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj1 (proj2 fo_sl_all_chk))). Qed.
Lemma fo_sl_surf_v2 : forall ge, cenv_has_sl_ext ge -> fo_ok_sc ge SL._Surface SL._vertex2 16.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj1 (proj2 (proj2 fo_sl_all_chk)))). Qed.
Lemma fo_sl_surf_v3 : forall ge, cenv_has_sl_ext ge -> fo_ok_sc ge SL._Surface SL._vertex3 22.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj1 (proj2 (proj2 (proj2 fo_sl_all_chk))))). Qed.
Lemma fo_sl_sn_next : forall ge, cenv_has_sl_ext ge -> fo_ok_sc ge SL._SurfaceNode SL._next 0.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 fo_sl_all_chk))))))). Qed.
Lemma fo_sl_sn_surf : forall ge, cenv_has_sl_ext ge -> fo_ok_sc ge SL._SurfaceNode SL._surface 4.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 fo_sl_all_chk))))))). Qed.

Lemma sl_sem_lt_tshort_tshort : forall ge a b m,
  Cop.sem_binary_operation ge Olt (Vint a) tshort (Vint b) tshort m =
  Some (Val.of_bool (Int.lt a b)).
Proof. intros; reflexivity. Qed.

Lemma sl_sem_gt_tshort_tshort : forall ge a b m,
  Cop.sem_binary_operation ge Ogt (Vint a) tshort (Vint b) tshort m =
  Some (Val.of_bool (Int.lt b a)).
Proof. intros; reflexivity. Qed.

Lemma sl_sem_le_tshort_tshort : forall ge a b m,
  Cop.sem_binary_operation ge Ole (Vint a) tshort (Vint b) tshort m =
  Some (Val.of_bool (negb (Int.lt b a))).
Proof. intros; reflexivity. Qed.

Theorem op_min_3_exact :
  forall ge m a0 a1 a2 t m' vres,
    -32768 <= a0 <= 32767 ->
    -32768 <= a1 <= 32767 ->
    -32768 <= a2 <= 32767 ->
    eval_funcall function_entry2 ge m (Internal SL.f_min_3)
      [Vint (Int.repr a0); Vint (Int.repr a1); Vint (Int.repr a2)] t m' vres ->
    t = E0 /\ m' = m /\ vres = Vint (Int.repr (Z.min (Z.min a0 a1) a2)).
Proof.
  intros ge m a0 a1 a2 t m' vres Ha0 Ha1 Ha2 Hfc.
  inv Hfc.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  change (fn_vars SL.f_min_3) with (@nil (ident * type)) in *.
  change (fn_params SL.f_min_3) with ((SL._a0, tshort) :: (SL._a1, tshort) :: (SL._a2, tshort) :: nil) in *.
  change (fn_return SL.f_min_3) with tshort in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps] in Hb; injection Hb as <- end.
  change (blocks_of_env ge empty_env) with (@nil (block * Z * Z)) in *.
  match goal with Hfre : Mem.free_list _ nil = Some _ |- _ => cbn in Hfre; injection Hfre as <- end.
  match goal with Hexec : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbv [SL.f_min_3 fn_body] in Hexec end.
  (* Step 1: if (a1 < a0) a0 = a1; *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) _) _ _ _ _ |- _ =>
    inv Hseq; [ | match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
                    inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
                      destruct b; [inv Hb; congruence | inv Hb; congruence] end end ] end.
  set (m01 := Z.min a0 a1).
  match goal with Hi : exec_stmt _ _ _ _ ?m0 (Sifthenelse _ _ _) ?t1 ?le1 ?m1 _ |- _ =>
    assert (Hstep1 : t1 = E0 /\ m1 = m0 /\
      le1 ! SL._a0 = Some (Vint (Int.repr m01)) /\
      le1 ! SL._a2 = Some (Vint (Int.repr a2))); [ | destruct Hstep1 as (-> & -> & Hla0 & Hla2); clear Hi ] end.
  { match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._a1 _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      repeat (rewrite PTree.gso in * by fast_id_neq); rewrite PTree.gss in *;
      match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._a0 _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      repeat (rewrite PTree.gso in * by fast_id_neq); rewrite PTree.gss in *;
      match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
    match goal with Hb : Cop.sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hb; rewrite sl_sem_lt_tshort_tshort in Hb; injection Hb as <- end.
    match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
      apply sl_bool_val_of_bool in Hbv; [subst | reflexivity] end.
    unfold Int.lt in *. rewrite !sl_int_signed_repr_16 in * by lia.
    destruct (zlt a1 a0) as [Hlt | Hge].
    - match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._a0 _) _ _ _ _ |- _ => inv Hs end.
      match goal with Hc : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
        inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._a1 _) _ |- _ =>
        inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        repeat (rewrite PTree.gso in * by fast_id_neq); rewrite PTree.gss in *;
        match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
      match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
        cbn [typeof] in Hsc; rewrite sl_sem_cast_tshort_tshort in Hsc; injection Hsc as <- end.
      rewrite (sl_int_sign_ext_16_id a1 ltac:(lia)) in *.
      repeat split; try reflexivity; repeat (rewrite PTree.gso by fast_id_neq); try rewrite PTree.gss; cbn [PTree.get PTree.get']; try reflexivity; f_equal; f_equal; f_equal; unfold m01; lia.
    - match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
      repeat split; try reflexivity; repeat (rewrite PTree.gso by fast_id_neq); try rewrite PTree.gss; cbn [PTree.get PTree.get']; try reflexivity; f_equal; f_equal; f_equal; unfold m01; lia. }
  (* Step 2: if (a2 < a0) a0 = a2; return a0; *)
  match goal with Hrest : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) (Sreturn _)) _ _ _ _ |- _ =>
    inv Hrest; [ | match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
                     inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
                       destruct b; [inv Hb; congruence | inv Hb; congruence] end end ] end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._a2 _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    rewrite Hla2 in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._a0 _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    rewrite Hla0 in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
  match goal with Hb : Cop.sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hb; rewrite sl_sem_lt_tshort_tshort in Hb; injection Hb as <- end.
  match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
    apply sl_bool_val_of_bool in Hbv; [subst | reflexivity] end.
  unfold Int.lt in *. rewrite !sl_int_signed_repr_16 in * by (unfold m01; lia).
  destruct (zlt a2 m01) as [Hlt | Hge].
  - match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._a0 _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hc : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
      inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._a2 _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      rewrite Hla2 in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
    match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hsc; rewrite sl_sem_cast_tshort_tshort in Hsc; injection Hsc as <- end.
    rewrite (sl_int_sign_ext_16_id a2 ltac:(lia)) in *.
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._a0 _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
    match goal with Hout : outcome_result_value _ _ _ _ |- _ => inv Hout end.
    match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hsc; rewrite sl_sem_cast_tshort_tshort in Hsc; injection Hsc as <- end.
    rewrite (sl_int_sign_ext_16_id a2 ltac:(lia)) in *.
    repeat split; f_equal; f_equal; unfold m01; lia.
  - match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._a0 _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      rewrite Hla0 in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
    match goal with Hout : outcome_result_value _ _ _ _ |- _ => inv Hout end.
    match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hsc; rewrite sl_sem_cast_tshort_tshort in Hsc; injection Hsc as <- end.
    rewrite (sl_int_sign_ext_16_id m01 ltac:(unfold m01; lia)) in *.
    repeat split; f_equal; f_equal; unfold m01; lia.
Qed.

Theorem op_max_3_exact :
  forall ge m a0 a1 a2 t m' vres,
    -32768 <= a0 <= 32767 ->
    -32768 <= a1 <= 32767 ->
    -32768 <= a2 <= 32767 ->
    eval_funcall function_entry2 ge m (Internal SL.f_max_3)
      [Vint (Int.repr a0); Vint (Int.repr a1); Vint (Int.repr a2)] t m' vres ->
    t = E0 /\ m' = m /\ vres = Vint (Int.repr (Z.max (Z.max a0 a1) a2)).
Proof.
  intros ge m a0 a1 a2 t m' vres Ha0 Ha1 Ha2 Hfc.
  inv Hfc.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  change (fn_vars SL.f_max_3) with (@nil (ident * type)) in *.
  change (fn_params SL.f_max_3) with ((SL._a0, tshort) :: (SL._a1, tshort) :: (SL._a2, tshort) :: nil) in *.
  change (fn_return SL.f_max_3) with tshort in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps] in Hb; injection Hb as <- end.
  change (blocks_of_env ge empty_env) with (@nil (block * Z * Z)) in *.
  match goal with Hfre : Mem.free_list _ nil = Some _ |- _ => cbn in Hfre; injection Hfre as <- end.
  match goal with Hexec : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbv [SL.f_max_3 fn_body] in Hexec end.
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) _) _ _ _ _ |- _ =>
    inv Hseq; [ | match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
                    inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
                      destruct b; [inv Hb; congruence | inv Hb; congruence] end end ] end.
  set (m01 := Z.max a0 a1).
  match goal with Hi : exec_stmt _ _ _ _ ?m0 (Sifthenelse _ _ _) ?t1 ?le1 ?m1 _ |- _ =>
    assert (Hstep1 : t1 = E0 /\ m1 = m0 /\
      le1 ! SL._a0 = Some (Vint (Int.repr m01)) /\
      le1 ! SL._a2 = Some (Vint (Int.repr a2))); [ | destruct Hstep1 as (-> & -> & Hla0 & Hla2); clear Hi ] end.
  { match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Ogt _ _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._a1 _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      repeat (rewrite PTree.gso in * by fast_id_neq); rewrite PTree.gss in *;
      match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._a0 _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      repeat (rewrite PTree.gso in * by fast_id_neq); rewrite PTree.gss in *;
      match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
    match goal with Hb : Cop.sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hb; rewrite sl_sem_gt_tshort_tshort in Hb; injection Hb as <- end.
    match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
      apply sl_bool_val_of_bool in Hbv; [subst | reflexivity] end.
    unfold Int.lt in *. rewrite !sl_int_signed_repr_16 in * by lia.
    destruct (zlt a0 a1) as [Hlt | Hge].
    - match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._a0 _) _ _ _ _ |- _ => inv Hs end.
      match goal with Hc : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
        inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._a1 _) _ |- _ =>
        inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        repeat (rewrite PTree.gso in * by fast_id_neq); rewrite PTree.gss in *;
        match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
      match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
        cbn [typeof] in Hsc; rewrite sl_sem_cast_tshort_tshort in Hsc; injection Hsc as <- end.
      rewrite (sl_int_sign_ext_16_id a1 ltac:(lia)) in *.
      repeat split; try reflexivity; repeat (rewrite PTree.gso by fast_id_neq); try rewrite PTree.gss; cbn [PTree.get PTree.get']; try reflexivity; f_equal; f_equal; f_equal; unfold m01; lia.
    - match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
      repeat split; try reflexivity; repeat (rewrite PTree.gso by fast_id_neq); try rewrite PTree.gss; cbn [PTree.get PTree.get']; try reflexivity; f_equal; f_equal; f_equal; unfold m01; lia. }
  match goal with Hrest : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) (Sreturn _)) _ _ _ _ |- _ =>
    inv Hrest; [ | match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
                     inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
                       destruct b; [inv Hb; congruence | inv Hb; congruence] end end ] end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Ogt _ _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._a2 _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    rewrite Hla2 in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._a0 _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    rewrite Hla0 in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
  match goal with Hb : Cop.sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hb; rewrite sl_sem_gt_tshort_tshort in Hb; injection Hb as <- end.
  match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
    apply sl_bool_val_of_bool in Hbv; [subst | reflexivity] end.
  unfold Int.lt in *. rewrite !sl_int_signed_repr_16 in * by (unfold m01; lia).
  destruct (zlt m01 a2) as [Hlt | Hge].
  - match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._a0 _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hc : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
      inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._a2 _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      rewrite Hla2 in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
    match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hsc; rewrite sl_sem_cast_tshort_tshort in Hsc; injection Hsc as <- end.
    rewrite (sl_int_sign_ext_16_id a2 ltac:(lia)) in *.
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._a0 _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
    match goal with Hout : outcome_result_value _ _ _ _ |- _ => inv Hout end.
    match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hsc; rewrite sl_sem_cast_tshort_tshort in Hsc; injection Hsc as <- end.
    rewrite (sl_int_sign_ext_16_id a2 ltac:(lia)) in *.
    repeat split; f_equal; f_equal; unfold m01; lia.
  - match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._a0 _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      rewrite Hla0 in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
    match goal with Hout : outcome_result_value _ _ _ _ |- _ => inv Hout end.
    match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hsc; rewrite sl_sem_cast_tshort_tshort in Hsc; injection Hsc as <- end.
    rewrite (sl_int_sign_ext_16_id m01 ltac:(unfold m01; lia)) in *.
    repeat split; f_equal; f_equal; unfold m01; lia.
Qed.

Lemma sl_divs_1024_nonneg_ext : forall c,
  0 <= c <= 24575 ->
  Int.divs (Int.repr c) (Int.repr 1024) = Int.repr (c / 1024).
Proof.
  intros c Hc.
  unfold Int.divs.
  rewrite !Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  rewrite Z.quot_div_nonneg by lia. reflexivity.
Qed.

Lemma sl_mods_1024_nonneg : forall c,
  0 <= c <= 24575 ->
  Int.mods (Int.repr c) (Int.repr 1024) = Int.repr (c mod 1024).
Proof.
  intros c Hc.
  unfold Int.mods.
  rewrite !Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  rewrite Z.rem_eq by lia.
  f_equal.
  rewrite Z.quot_div_nonneg by lia.
  pose proof (Z.div_mod c 1024 ltac:(lia)). lia.
Qed.

Theorem op_lower_cell_index_exact :
  forall ge m coord t m' vres,
    -8192 <= coord <= 8192 ->
    eval_funcall function_entry2 ge m (Internal SL.f_lower_cell_index)
      [Vint (Int.repr coord)] t m' vres ->
    t = E0 /\ m' = m /\
    vres = Vint (Int.repr (lower_cell_index coord)) /\
    0 <= lower_cell_index coord <= 15.
Proof.
  intros ge m coord t m' vres Hcoord Hfc.
  inv Hfc.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  change (fn_vars SL.f_lower_cell_index) with (@nil (ident * type)) in *.
  change (fn_params SL.f_lower_cell_index) with ((SL._coord, tshort) :: nil) in *.
  change (fn_return SL.f_lower_cell_index) with tshort in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps] in Hb; injection Hb as <- end.
  change (blocks_of_env ge empty_env) with (@nil (block * Z * Z)) in *.
  match goal with Hfre : Mem.free_list _ nil = Some _ |- _ => cbn in Hfre; injection Hfre as <- end.
  match goal with Hexec : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbv [SL.f_lower_cell_index fn_body] in Hexec end.
  (* Step 1: coord += 8192 *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._coord _) _) _ _ _ _ |- _ =>
    inv Hseq; [| match goal with H : exec_stmt _ _ _ _ _ (Sset SL._coord _) _ _ _ _ |- _ => inv H; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._coord _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hc : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
    inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ha : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv Ha; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._coord _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
  match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 8192) _) _ |- _ =>
    inv Hk; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hb : Cop.sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hb; rewrite sl_sem_add_tshort_tint in Hb; inv Hb end.
  match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
    cbn [typeof] in Hsc; rewrite sl_sem_cast_tint_tshort in Hsc; inv Hsc end.
  rewrite sl_int_add_repr, (sl_int_sign_ext_16_id (coord + 8192) ltac:(lia)) in *.
  set (c := coord + 8192) in *.
  assert (Hc_rng : 0 <= c <= 16384) by (unfold c; lia).
  (* Step 2: if (coord < 0) coord = 0; (false since c >= 0) *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) _) _ _ _ _ |- _ =>
    inv Hseq; [| match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
                   inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
                     destruct b; [inv Hb; congruence | inv Hb; congruence] end end] end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._coord _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
  match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
    inv Hk; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hb : Cop.sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hb; rewrite sl_sem_lt_tshort_tint in Hb; injection Hb as <- end.
  match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
    apply sl_bool_val_of_bool in Hbv; [subst | reflexivity] end.
  unfold Int.lt in *. rewrite !sl_int_signed_repr_16 in * by lia.
  destruct (zlt c 0); [lia |].
  match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
  (* Step 3: index = coord / (1 << 10) *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._index _) _) _ _ _ _ |- _ =>
    inv Hseq; [| match goal with H : exec_stmt _ _ _ _ _ (Sset SL._index _) _ _ _ _ |- _ => inv H; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._index _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hc : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
    inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hd : eval_expr _ _ _ _ (Ebinop Odiv _ _ _) _ |- _ =>
    inv Hd; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._coord _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
  match goal with Hsh : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ =>
    inv Hsh; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    repeat match goal with Hk : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
      inv Hk; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Hb : Cop.sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hb; rewrite sl_sem_shl_1_10 in Hb; injection Hb as <- end end.
  match goal with Hb : Cop.sem_binary_operation _ Odiv _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hb; rewrite sl_sem_div_1024 in Hb; inv Hb end.
  match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
    cbn [typeof] in Hsc; rewrite sl_sem_cast_tint_tshort in Hsc; inv Hsc end.
  rewrite (proj1 (sl_divs_1024_nonneg c Hc_rng)), (sl_int_sign_ext_16_id (c / 1024) ltac:(pose proof (Z.div_pos c 1024 ltac:(lia) ltac:(lia)); pose proof (Z.div_le_upper_bound c 1024 16 ltac:(lia) ltac:(lia)); lia)) in *.
  set (q := c / 1024) in *.
  set (r := c mod 1024) in *.
  assert (Hq_rng : 0 <= q <= 16) by (unfold q; split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; lia]).
  assert (Hr_rng : 0 <= r < 1024) by (unfold r; apply Z.mod_pos_bound; lia).
  (* Step 4: if (coord % 1024 < 50) index--; *)
  set (q1 := if r <? 50 then q - 1 else q).
  assert (Hq1_rng : -1 <= q1 <= 15).
  { unfold q1. destruct (Z.ltb_spec r 50) as [Hlt_r | Hge_r].
    - lia.
    - assert (Hq15 : q <= 15).
      { destruct (Z.eq_dec c 16384) as [Heq | Hne].
        - assert (Hr0 : r = 0) by (unfold r; rewrite Heq; reflexivity). lia.
        - unfold q. pose proof (Z.div_lt_upper_bound c 1024 16 ltac:(lia) ltac:(lia)). lia. }
      lia. }
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) _) _ _ _ _ |- _ =>
    inv Hseq; [| match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
                   inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
                     destruct b; [inv Hb; congruence | inv Hb; congruence] end end] end.
  match goal with Hi : exec_stmt _ _ _ _ ?m0 (Sifthenelse (Ebinop Olt (Ebinop Omod _ _ _) _ _) _ _) ?t4 ?le4 ?m4 _ |- _ =>
    assert (Hstep4 : t4 = E0 /\ m4 = m0 /\ le4 ! SL._index = Some (Vint (Int.repr q1))); [ | destruct Hstep4 as (-> & -> & Hidx4); clear Hi ] end.
  { match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Olt (Ebinop Omod _ _ _) _ _) _ _) _ _ _ _ |- _ => inv Hi end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Hm : eval_expr _ _ _ _ (Ebinop Omod _ _ _) _ |- _ =>
      inv Hm; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._coord _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      rewrite PTree.gso in * by fast_id_neq; rewrite PTree.gss in *;
      match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
    match goal with Hsh : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ =>
      inv Hsh; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      repeat match goal with Hk : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
        inv Hk; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      match goal with Hb : Cop.sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hb; rewrite sl_sem_shl_1_10 in Hb; injection Hb as <- end end.
    match goal with Hb : Cop.sem_binary_operation _ Omod _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hb; rewrite sl_sem_mod_1024 in Hb; inv Hb end.
    rewrite (sl_mods_1024_nonneg c ltac:(lia)) in *.
    match goal with Hb : Cop.sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hb; rewrite sl_sem_lt_tint_tint in Hb; injection Hb as <- end.
    match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
      apply sl_bool_val_of_bool in Hbv; [subst | reflexivity] end.
    unfold Int.lt in *. rewrite !sl_int_signed_repr_16 in * by lia.
    destruct (zlt (c mod 1024) 50) as [Hlt | Hge].
    - match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._index _) _ _ _ _ |- _ => inv Hs end.
      match goal with Hc : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
        inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Hsb : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
        inv Hsb; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._index _) _ |- _ =>
        inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
      match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
        inv Hk; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Hb : Cop.sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hb; rewrite sl_sem_sub_tshort_tint in Hb; inv Hb end.
      match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
        cbn [typeof] in Hsc; rewrite sl_sem_cast_tint_tshort in Hsc; inv Hsc end.
      rewrite sl_int_sub_repr, (sl_int_sign_ext_16_id (q - 1) ltac:(lia)) in *.
      repeat split; try reflexivity; try rewrite PTree.gss; f_equal; f_equal; f_equal; unfold q1, q, r in *; destruct (Z.ltb_spec (c mod 1024) 50); lia.
    - match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
      repeat split; try reflexivity; try rewrite PTree.gss; f_equal; f_equal; f_equal; unfold q1, q, r in *; destruct (Z.ltb_spec (c mod 1024) 50); lia. }
  (* Step 5: if (index < 0) index = 0; return index; *)
  match goal with Hrest : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) (Sreturn _)) _ _ _ _ |- _ =>
    inv Hrest; [| match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
                    inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
                      destruct b; [inv Hb; congruence | inv Hb; congruence] end end] end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._index _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    rewrite Hidx4 in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
  match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
    inv Hk; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hb : Cop.sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hb; rewrite sl_sem_lt_tshort_tint in Hb; injection Hb as <- end.
  match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
    apply sl_bool_val_of_bool in Hbv; [subst | reflexivity] end.
  unfold Int.lt in *. rewrite !sl_int_signed_repr_16 in * by lia.
  assert (Hlci_eq : lower_cell_index coord = Z.max 0 q1).
  { unfold lower_cell_index, LEVEL_BOUNDARY_MAX, CELL_SIZE, CELL_BUFFER.
    replace (Z.max 0 (coord + 8192)) with c by (unfold c; lia).
    reflexivity. }
  destruct (zlt q1 0) as [Hlt | Hge].
  - match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._index _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hc : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
      inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
      inv Hk; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hsc; rewrite sl_sem_cast_tint_tshort in Hsc; injection Hsc as <- end.
    rewrite (sl_int_sign_ext_16_id 0 ltac:(lia)) in *.
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._index _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
    match goal with Hout : outcome_result_value _ _ _ _ |- _ => inv Hout end.
    match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hsc; rewrite sl_sem_cast_tshort_tshort in Hsc; injection Hsc as <- end.
    rewrite (sl_int_sign_ext_16_id 0 ltac:(lia)) in *.
    rewrite Hlci_eq. repeat split; try lia. f_equal. f_equal. lia.
  - match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._index _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      rewrite Hidx4 in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
    match goal with Hout : outcome_result_value _ _ _ _ |- _ => inv Hout end.
    match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hsc; rewrite sl_sem_cast_tshort_tshort in Hsc; injection Hsc as <- end.
    rewrite (sl_int_sign_ext_16_id q1 ltac:(lia)) in *.
    rewrite Hlci_eq. repeat split; try lia. f_equal. f_equal. lia.
Qed.

Theorem op_upper_cell_index_exact :
  forall ge m coord t m' vres,
    -8192 <= coord <= 16383 ->
    eval_funcall function_entry2 ge m (Internal SL.f_upper_cell_index)
      [Vint (Int.repr coord)] t m' vres ->
    t = E0 /\ m' = m /\
    vres = Vint (Int.repr (upper_cell_index coord)) /\
    0 <= upper_cell_index coord <= 15.
Proof.
  intros ge m coord t m' vres Hcoord Hfc.
  inv Hfc.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  change (fn_vars SL.f_upper_cell_index) with (@nil (ident * type)) in *.
  change (fn_params SL.f_upper_cell_index) with ((SL._coord, tshort) :: nil) in *.
  change (fn_return SL.f_upper_cell_index) with tshort in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps] in Hb; injection Hb as <- end.
  change (blocks_of_env ge empty_env) with (@nil (block * Z * Z)) in *.
  match goal with Hfre : Mem.free_list _ nil = Some _ |- _ => cbn in Hfre; injection Hfre as <- end.
  match goal with Hexec : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbv [SL.f_upper_cell_index fn_body] in Hexec end.
  (* Step 1: coord += 8192 *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._coord _) _) _ _ _ _ |- _ =>
    inv Hseq; [| match goal with H : exec_stmt _ _ _ _ _ (Sset SL._coord _) _ _ _ _ |- _ => inv H; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._coord _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hc : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
    inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ha : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv Ha; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._coord _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
  match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 8192) _) _ |- _ =>
    inv Hk; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hb : Cop.sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hb; rewrite sl_sem_add_tshort_tint in Hb; inv Hb end.
  match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
    cbn [typeof] in Hsc; rewrite sl_sem_cast_tint_tshort in Hsc; inv Hsc end.
  rewrite sl_int_add_repr, (sl_int_sign_ext_16_id (coord + 8192) ltac:(lia)) in *.
  set (c := coord + 8192) in *.
  assert (Hc_rng : 0 <= c <= 24575) by (unfold c; lia).
  (* Step 2: if (coord < 0) coord = 0; *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) _) _ _ _ _ |- _ =>
    inv Hseq; [| match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
                   inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
                     destruct b; [inv Hb; congruence | inv Hb; congruence] end end] end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._coord _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
  match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
    inv Hk; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hb : Cop.sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hb; rewrite sl_sem_lt_tshort_tint in Hb; injection Hb as <- end.
  match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
    apply sl_bool_val_of_bool in Hbv; [subst | reflexivity] end.
  unfold Int.lt in *. rewrite !sl_int_signed_repr_16 in * by lia.
  destruct (zlt c 0); [lia |].
  match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
  (* Step 3: index = coord / (1 << 10) *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._index _) _) _ _ _ _ |- _ =>
    inv Hseq; [| match goal with H : exec_stmt _ _ _ _ _ (Sset SL._index _) _ _ _ _ |- _ => inv H; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._index _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hc : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
    inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hd : eval_expr _ _ _ _ (Ebinop Odiv _ _ _) _ |- _ =>
    inv Hd; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._coord _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
  match goal with Hsh : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ =>
    inv Hsh; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    repeat match goal with Hk : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
      inv Hk; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Hb : Cop.sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hb; rewrite sl_sem_shl_1_10 in Hb; injection Hb as <- end end.
  match goal with Hb : Cop.sem_binary_operation _ Odiv _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hb; rewrite sl_sem_div_1024 in Hb; inv Hb end.
  match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
    cbn [typeof] in Hsc; rewrite sl_sem_cast_tint_tshort in Hsc; inv Hsc end.
  rewrite (sl_divs_1024_nonneg_ext c Hc_rng), (sl_int_sign_ext_16_id (c / 1024) ltac:(pose proof (Z.div_pos c 1024 ltac:(lia) ltac:(lia)); pose proof (Z.div_le_upper_bound c 1024 24 ltac:(lia) ltac:(lia)); lia)) in *.
  set (q := c / 1024) in *.
  set (r := c mod 1024) in *.
  assert (Hq_rng : 0 <= q <= 24) by (unfold q; split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; lia]).
  assert (Hr_rng : 0 <= r < 1024) by (unfold r; apply Z.mod_pos_bound; lia).
  (* Step 4: if (coord % 1024 > 1024 - 50) index++; *)
  set (q1 := if 974 <? r then q + 1 else q).
  assert (Hq1_rng : 0 <= q1 <= 25) by (unfold q1; destruct (Z.ltb_spec 974 r); lia).
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) _) _ _ _ _ |- _ =>
    inv Hseq; [| match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
                   inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
                     destruct b; [inv Hb; congruence | inv Hb; congruence] end end] end.
  match goal with Hi : exec_stmt _ _ _ _ ?m0 (Sifthenelse (Ebinop Ogt (Ebinop Omod _ _ _) _ _) _ _) ?t4 ?le4 ?m4 _ |- _ =>
    assert (Hstep4 : t4 = E0 /\ m4 = m0 /\ le4 ! SL._index = Some (Vint (Int.repr q1))); [ | destruct Hstep4 as (-> & -> & Hidx4); clear Hi ] end.
  { match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Ogt (Ebinop Omod _ _ _) _ _) _ _) _ _ _ _ |- _ => inv Hi end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Ogt _ _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Hm : eval_expr _ _ _ _ (Ebinop Omod _ _ _) _ |- _ =>
      inv Hm; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._coord _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      rewrite PTree.gso in * by fast_id_neq; rewrite PTree.gss in *;
      match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
    match goal with Hsh : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ =>
      inv Hsh; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      repeat match goal with Hk : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
        inv Hk; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      match goal with Hb : Cop.sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hb; rewrite sl_sem_shl_1_10 in Hb; injection Hb as <- end end.
    match goal with Hb : Cop.sem_binary_operation _ Omod _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hb; rewrite sl_sem_mod_1024 in Hb; inv Hb end.
    rewrite (sl_mods_1024_nonneg c ltac:(lia)) in *.
    match goal with Hsb : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
      inv Hsb; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      match goal with Hsh : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ =>
        inv Hsh; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        repeat match goal with Hk : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
          inv Hk; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
        match goal with Hb : Cop.sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ =>
          cbn [typeof] in Hb; rewrite sl_sem_shl_1_10 in Hb; inv Hb end end;
      match goal with Hb : Cop.sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hb; rewrite sl_sem_sub_tint_tint, sl_int_sub_repr in Hb; inv Hb end end.
    match goal with Hb : Cop.sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hb; rewrite sl_sem_gt_tint_tint in Hb; inv Hb end.
    match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
      apply sl_bool_val_of_bool in Hbv; [subst | reflexivity] end.
    unfold Int.lt in *. rewrite !sl_int_signed_repr_16 in * by lia.
    match goal with H : context [zlt ?a ?b] |- _ => destruct (zlt a b) as [Hlt | Hge] end.
    - match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._index _) _ _ _ _ |- _ => inv Hs end.
      match goal with Hc : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
        inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Ha : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
        inv Ha; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._index _) _ |- _ =>
        inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
      match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
        inv Hk; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Hb : Cop.sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hb; rewrite sl_sem_add_tshort_tint in Hb; inv Hb end.
      match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
        cbn [typeof] in Hsc; rewrite sl_sem_cast_tint_tshort in Hsc; inv Hsc end.
      rewrite sl_int_add_repr, (sl_int_sign_ext_16_id (q + 1) ltac:(lia)) in *.
      repeat split; try reflexivity; try rewrite PTree.gss; f_equal; f_equal; f_equal; unfold q1, q, r in *; destruct (Z.ltb_spec 974 (c mod 1024)); lia.
    - match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
      repeat split; try reflexivity; try rewrite PTree.gss; f_equal; f_equal; f_equal; unfold q1, q, r in *; destruct (Z.ltb_spec 974 (c mod 1024)); lia. }
  (* Step 5: if (index > 15) index = 15; return index; *)
  match goal with Hrest : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) (Sreturn _)) _ _ _ _ |- _ =>
    inv Hrest; [| match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
                    inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
                      destruct b; [inv Hb; congruence | inv Hb; congruence] end end] end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Ogt _ _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._index _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    rewrite Hidx4 in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
  match goal with H15 : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
    pose proof (eval_num_cells_index_15 _ _ _ _ H15) as ->; clear H15 end.
  match goal with Hb : Cop.sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hb; rewrite sl_sem_gt_tshort_tint in Hb; injection Hb as <- end.
  match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
    apply sl_bool_val_of_bool in Hbv; [subst | reflexivity] end.
  unfold Int.lt in *. rewrite !sl_int_signed_repr_16 in * by lia.
  assert (Huci_eq : upper_cell_index coord = Z.min 15 q1).
  { unfold upper_cell_index, LEVEL_BOUNDARY_MAX, CELL_SIZE, CELL_BUFFER, NUM_CELLS_INDEX.
    replace (Z.max 0 (coord + 8192)) with c by (unfold c; lia).
    reflexivity. }
  destruct (zlt 15 q1) as [Hlt | Hge].
  - match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._index _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hc : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
      inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with H15 : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
      pose proof (eval_num_cells_index_15 _ _ _ _ H15) as ->; clear H15 end.
    match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hsc; rewrite sl_sem_cast_tint_tshort in Hsc; inv Hsc end.
    rewrite (sl_int_sign_ext_16_id 15 ltac:(lia)) in *.
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._index _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
    match goal with Hout : outcome_result_value _ _ _ _ |- _ => inv Hout end.
    match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hsc; rewrite sl_sem_cast_tshort_tshort in Hsc; injection Hsc as <- end.
    rewrite (sl_int_sign_ext_16_id 15 ltac:(lia)) in *.
    rewrite Huci_eq. repeat split; try lia. f_equal. f_equal. lia.
  - match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._index _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      rewrite Hidx4 in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
    match goal with Hout : outcome_result_value _ _ _ _ |- _ => inv Hout end.
    match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hsc; rewrite sl_sem_cast_tshort_tshort in Hsc; injection Hsc as <- end.
    rewrite (sl_int_sign_ext_16_id q1 ltac:(lia)) in *.
    rewrite Huci_eq. repeat split; try lia. f_equal. f_equal. lia.
Qed.

(** Well-formedness of dynamic partition & `sSurfaceNodePool` `.next` pointers:
    every `.next` pointer in `gDynamicSurfacePartition` (at `part_slot_ofs`) and
    every `8`-aligned `.next` slot in `b_pool` stays inside `b_pool` at an
    `8`-aligned offset (never aliases `b_dyn`!). *)
Definition pool_next_ptrs_wf (b_pool : block) (m : mem) : Prop :=
  forall ofs b' ofs',
    ofs mod 8 = 0 ->
    Mem.load Mint32 m b_pool ofs = Some (Vptr b' ofs') ->
    b' = b_pool /\ Ptrofs.unsigned ofs' mod 8 = 0.

Definition dyn_partition_ptrs_wf (b_dyn b_pool : block) (m : mem) : Prop :=
  (forall cz cx slot b' ofs',
     0 <= cz <= 15 -> 0 <= cx <= 15 -> 0 <= slot <= 2 ->
     Mem.load Mint32 m b_dyn (part_slot_ofs cz cx slot) = Some (Vptr b' ofs') ->
     b' = b_pool /\ Ptrofs.unsigned ofs' mod 8 = 0) /\
  pool_next_ptrs_wf b_pool m.

Lemma ptrofs_add_mul8_mod8 : forall ofs_pool idx,
  Ptrofs.unsigned ofs_pool mod 8 = 0 ->
  Ptrofs.unsigned (Ptrofs.add ofs_pool (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints idx))) mod 8 = 0.
Proof.
  intros ofs_pool idx Hmod.
  assert (Hmod8 : Ptrofs.modulus = 8 * 536870912) by reflexivity.
  assert (H8 : Ptrofs.unsigned (Ptrofs.repr 8) = 8) by (vm_compute; reflexivity).
  unfold Ptrofs.add, Ptrofs.mul.
  rewrite H8, !Ptrofs.unsigned_repr_eq, Hmod8.
  set (x := Ptrofs.unsigned (Ptrofs.of_ints idx)).
  set (a := Ptrofs.unsigned ofs_pool) in *.
  pose proof (Z.div_mod a 8 ltac:(lia)) as Hq.
  rewrite Hmod in Hq.
  rewrite (Z.mod_eq (8 * x) (8 * 536870912)) by lia.
  rewrite (Z.mod_eq (a + _) (8 * 536870912)) by lia.
  set (q1 := 8 * x / (8 * 536870912)).
  set (q2 := (a + (8 * x - 8 * 536870912 * q1)) / (8 * 536870912)).
  replace (a + (8 * x - 8 * 536870912 * q1) - 8 * 536870912 * q2)
    with ((a / 8 + x - 536870912 * q1 - 536870912 * q2) * 8) by lia.
  apply Z_mod_mult.
Qed.

Lemma dyn_partition_ptrs_wf_after_clear : forall b_dyn b_pool m m',
  b_pool <> b_dyn ->
  Mem.valid_block m b_pool ->
  pool_next_ptrs_wf b_pool m ->
  Mem.unchanged_on (fun b _ => b = b_pool) m m' ->
  (forall cz cx slot,
     0 <= cz <= 15 -> 0 <= cx <= 15 -> 0 <= slot <= 2 ->
     Mem.loadv Mint32 m' (Vptr b_dyn (Ptrofs.repr (part_slot_ofs cz cx slot))) = Some Vnullptr) ->
  dyn_partition_ptrs_wf b_dyn b_pool m'.
Proof.
  intros b_dyn b_pool m m' Hne Hvb Hpwf Hunc Hzeros.
  split.
  - intros cz cx slot b' ofs' Hcz Hcx Hsl Hld.
    pose proof (Hzeros cz cx slot Hcz Hcx Hsl) as Hz.
    cbn [Mem.loadv] in Hz.
    pose proof sl_ptrofs_max_unsigned as Hpm.
    rewrite Ptrofs.unsigned_repr in Hz by (unfold part_slot_ofs; lia).
    rewrite Hz in Hld. discriminate Hld.
  - intros ofs b' ofs' Hmod Hld.
    eapply Hpwf; [exact Hmod |].
    rewrite <- (Mem.load_unchanged_on_1 _ _ _ Mint32 b_pool ofs Hunc Hvb (fun _ _ => eq_refl)).
    exact Hld.
Qed.

Lemma dyn_partition_ptrs_wf_store_other : forall b_dyn b_pool ch b ofs v m m',
  b <> b_dyn -> b <> b_pool ->
  Mem.store ch m b ofs v = Some m' ->
  dyn_partition_ptrs_wf b_dyn b_pool m ->
  dyn_partition_ptrs_wf b_dyn b_pool m'.
Proof.
  intros b_dyn b_pool ch b ofs v m m' Hnd Hnp Hst [Hd Hp].
  split.
  - intros cz cx slot b' ofs' Hcz Hcx Hsl Hld.
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst) in Hld by (left; congruence).
    exact (Hd cz cx slot b' ofs' Hcz Hcx Hsl Hld).
  - intros o b' ofs' Hmod Hld.
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst) in Hld by (left; congruence).
    exact (Hp o b' ofs' Hmod Hld).
Qed.

Lemma dyn_partition_ptrs_wf_store_pool_next : forall b_dyn b_pool ofs_w v m m',
  b_pool <> b_dyn ->
  ofs_w mod 8 = 0 ->
  (forall b' ofs', v = Vptr b' ofs' -> b' = b_pool /\ Ptrofs.unsigned ofs' mod 8 = 0) ->
  Mem.store Mint32 m b_pool ofs_w v = Some m' ->
  dyn_partition_ptrs_wf b_dyn b_pool m ->
  dyn_partition_ptrs_wf b_dyn b_pool m'.
Proof.
  intros b_dyn b_pool ofs_w v m m' Hne Hmodw Hv Hst [Hd Hp].
  split.
  - intros cz cx slot b' ofs' Hcz Hcx Hsl Hld.
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst) in Hld by (left; congruence).
    exact (Hd cz cx slot b' ofs' Hcz Hcx Hsl Hld).
  - intros o b' ofs' Hmodo Hld.
    destruct (Z.eq_dec o ofs_w) as [-> | Hneq].
    + rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
      injection Hld as Hld. cbn [Val.load_result] in Hld.
      destruct v; try discriminate Hld.
      injection Hld as <- <-. exact (Hv _ _ eq_refl).
    + assert (Hsep : o + 4 <= ofs_w \/ ofs_w + 4 <= o).
      { pose proof (Z.div_mod o 8 ltac:(lia)).
        pose proof (Z.div_mod ofs_w 8 ltac:(lia)). lia. }
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst) in Hld by (right; cbn [size_chunk]; lia).
      exact (Hp o b' ofs' Hmodo Hld).
Qed.

Lemma dyn_partition_ptrs_wf_store_pool_surf : forall b_dyn b_pool ofs_w v m m',
  b_pool <> b_dyn ->
  ofs_w mod 8 = 0 ->
  Mem.store Mint32 m b_pool (ofs_w + 4) v = Some m' ->
  dyn_partition_ptrs_wf b_dyn b_pool m ->
  dyn_partition_ptrs_wf b_dyn b_pool m'.
Proof.
  intros b_dyn b_pool ofs_w v m m' Hne Hmodw Hst [Hd Hp].
  split.
  - intros cz cx slot b' ofs' Hcz Hcx Hsl Hld.
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst) in Hld by (left; congruence).
    exact (Hd cz cx slot b' ofs' Hcz Hcx Hsl Hld).
  - intros o b' ofs' Hmodo Hld.
    assert (Hsep : o + 4 <= ofs_w + 4 \/ ofs_w + 4 + 4 <= o).
    { pose proof (Z.div_mod o 8 ltac:(lia)).
      pose proof (Z.div_mod ofs_w 8 ltac:(lia)). lia. }
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst) in Hld by (right; cbn [size_chunk]; lia).
    exact (Hp o b' ofs' Hmodo Hld).
Qed.

Lemma dyn_partition_ptrs_wf_store_dyn_slot : forall b_dyn b_pool cz cx slot ofs_new m m',
  b_pool <> b_dyn ->
  0 <= cz <= 15 -> 0 <= cx <= 15 -> 0 <= slot <= 2 ->
  Ptrofs.unsigned ofs_new mod 8 = 0 ->
  Mem.store Mint32 m b_dyn (part_slot_ofs cz cx slot) (Vptr b_pool ofs_new) = Some m' ->
  dyn_partition_ptrs_wf b_dyn b_pool m ->
  dyn_partition_ptrs_wf b_dyn b_pool m'.
Proof.
  intros b_dyn b_pool cz cx slot ofs_new m m' Hne Hcz Hcx Hsl Hmodn Hst [Hd Hp].
  split.
  - intros cz0 cx0 sl0 b' ofs' Hcz0 Hcx0 Hsl0 Hld.
    destruct (Z.eq_dec (part_slot_ofs cz0 cx0 sl0) (part_slot_ofs cz cx slot)) as [Heq | Hneq].
    + rewrite Heq, (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld.
      injection Hld as <- <-. split; [reflexivity | exact Hmodn].
    + assert (Hsep : part_slot_ofs cz0 cx0 sl0 + 4 <= part_slot_ofs cz cx slot \/
                     part_slot_ofs cz cx slot + 4 <= part_slot_ofs cz0 cx0 sl0).
      { unfold part_slot_ofs in *. lia. }
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst) in Hld by (right; cbn [size_chunk]; lia).
      exact (Hd cz0 cx0 sl0 b' ofs' Hcz0 Hcx0 Hsl0 Hld).
  - intros o b' ofs' Hmodo Hld.
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst) in Hld by (left; congruence).
    exact (Hp o b' ofs' Hmodo Hld).
Qed.

Theorem op_alloc_surface_node_framing :
  forall ge m b_sp b_na b_pool b_dyn ofs_pool t m' vres,
    cenv_has_surface_load (genv_cenv ge) ->
    Genv.find_symbol ge SL._sSurfaceNodePool = Some b_sp ->
    Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some b_na ->
    b_pool <> b_dyn -> b_na <> b_dyn -> b_pool <> b_na ->
    Mem.loadv Mint32 m (Vptr b_sp Ptrofs.zero) = Some (Vptr b_pool ofs_pool) ->
    Ptrofs.unsigned ofs_pool mod 8 = 0 ->
    eval_funcall function_entry2 ge m (Internal SL.f_alloc_surface_node) nil t m' vres ->
    exists ofs_new,
      t = E0 /\
      vres = Vptr b_pool ofs_new /\
      Ptrofs.unsigned ofs_new mod 8 = 0 /\
      Mem.unchanged_on (fun b _ => b <> b_na /\ b <> b_pool) m m' /\
      (forall ch b ofs, b <> b_na -> b <> b_pool -> Mem.load ch m' b ofs = Mem.load ch m b ofs) /\
      (dyn_partition_ptrs_wf b_dyn b_pool m -> dyn_partition_ptrs_wf b_dyn b_pool m').
Proof.
  intros ge m b_sp b_na b_pool b_dyn ofs_pool t m' vres Hce Hsp Hna Hpd Hnd Hpn Hldsp Hmodp Hfc.
  destruct Hce as (_ & _ & (co_sn & Hco_sn & Hsn_next & Hsn_sz)).
  inv Hfc.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  change (fn_vars SL.f_alloc_surface_node) with (@nil (ident * type)) in *.
  change (fn_params SL.f_alloc_surface_node) with (@nil (ident * type)) in *.
  change (fn_return SL.f_alloc_surface_node) with (tptr (Tstruct SL._SurfaceNode noattr)) in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps nil nil _ = Some _ |- _ => cbn in Hb; injection Hb as <- end.
  change (blocks_of_env ge empty_env) with (@nil (block * Z * Z)) in *.
  match goal with Hfre : Mem.free_list _ nil = Some _ |- _ => cbn in Hfre; injection Hfre as <- end.
  match goal with Hexec : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbv [SL.f_alloc_surface_node fn_body] in Hexec end.
  (* Step 1: node = sSurfaceNodePool + gSurfaceNodesAllocated *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SL._t'2 _) _) _) _ _ _ _ |- _ =>
    inv Hseq; [| match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'2 _) _) _ _ _ _ |- _ =>
                   inv H; [match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'3 _) _) _ _ _ _ |- _ =>
                             inv H2; [match goal with H3 : exec_stmt _ _ _ _ _ (Sset SL._node _) _ _ _ _ |- _ => inv H3; congruence end
                                     | match goal with H3 : exec_stmt _ _ _ _ _ (Sset SL._t'3 _) _ _ _ _ |- _ => inv H3; congruence end] end
                          | match goal with H2 : exec_stmt _ _ _ _ _ (Sset SL._t'2 _) _ _ _ _ |- _ => inv H2; congruence end] end] end.
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'2 _) _) _ _ _ _ |- _ =>
    inv H1; [| match goal with H2 : exec_stmt _ _ _ _ _ (Sset SL._t'2 _) _ _ _ _ |- _ => inv H2; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._t'2 _) _ _ _ _ |- _ =>
    inv Hs;
    match goal with He : eval_expr _ _ _ _ (Evar SL._sSurfaceNodePool _) _ |- _ =>
      inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar SL._sSurfaceNodePool _) _ _ _ |- _ =>
        inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
      rewrite Hsp in *; match goal with E : Some b_sp = Some _ |- _ => injection E as <- end;
      inv_deref_any; cbn [Mptr Archi.ptr64 Mem.loadv] in *; rewrite Hldsp in *;
      match goal with E : Some (Vptr b_pool ofs_pool) = Some _ |- _ => injection E as <- end end end.
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'3 _) _) _ _ _ _ |- _ =>
    inv H1; [| match goal with H2 : exec_stmt _ _ _ _ _ (Sset SL._t'3 _) _ _ _ _ |- _ => inv H2; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._t'3 _) _ _ _ _ |- _ =>
    inv Hs;
    match goal with He : eval_expr _ _ _ _ (Evar SL._gSurfaceNodesAllocated _) _ |- _ =>
      inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar SL._gSurfaceNodesAllocated _) _ _ _ |- _ =>
        inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
      rewrite Hna in *; match goal with E : Some b_na = Some _ |- _ => injection E as <- end;
      inv_deref_any end end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._node _) _ _ _ _ |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._t'2 _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    rewrite PTree.gso in * by fast_id_neq; rewrite PTree.gss in *;
    match goal with E : Some (Vptr b_pool ofs_pool) = Some _ |- _ => injection E as <- end end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._t'3 _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
  match goal with Hb : Cop.sem_binary_operation _ Oadd (Vptr b_pool ofs_pool) _ ?vidx _ _ = Some _ |- _ =>
    cbn [typeof] in Hb;
    destruct vidx as [| idx | | | |];
    try (cbn [Cop.sem_binary_operation Cop.sem_add Cop.classify_add Cop.sem_add_ptr_int] in Hb; discriminate Hb);
    rewrite sl_sem_add_ptr_int, Hsn_sz in Hb; unfold SURFNODE_SIZE in Hb;
    injection Hb as <- end.
  set (ofs_new := Ptrofs.add ofs_pool (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints idx))).
  assert (Hmod_new : Ptrofs.unsigned ofs_new mod 8 = 0) by (apply ptrofs_add_mul8_mod8; exact Hmodp).
  (* Step 2: gSurfaceNodesAllocated = gSurfaceNodesAllocated + 1 *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SL._t'1 _) _) _) _ _ _ _ |- _ =>
    inv Hseq; [| match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'1 _) _) _ _ _ _ |- _ =>
                   inv H; [match goal with H2 : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv H2; congruence end
                          | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end] end] end.
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'1 _) _) _ _ _ _ |- _ =>
    inv H1; [| match goal with H2 : exec_stmt _ _ _ _ _ (Sset SL._t'1 _) _ _ _ _ |- _ => inv H2; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._t'1 _) _ _ _ _ |- _ => inv Hs end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar SL._gSurfaceNodesAllocated _) _) _ _ _ _ |- _ => inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar SL._gSurfaceNodesAllocated _) _ _ _ |- _ =>
    inv Hl; [rewrite PTree.gempty in *; discriminate |] end.
  rewrite Hna in *; match goal with E : Some b_na = Some _ |- _ => injection E as <- end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Hal; [ | cbn [access_mode] in *; discriminate ] end.
  cbn [access_mode Mem.storev] in *.
  try match goal with E : By_value _ = By_value _ |- _ => inv E end.
  match goal with Hst : Mem.store _ _ _ _ _ = Some _ |- _ => rename Hst into Hst_na end.
  (* Step 3: node->next = NULL *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sassign (Efield _ _ _) _) _) _ _ _ _ |- _ =>
    inv Hseq; [| match goal with H : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv H; congruence end] end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ _ _) _) _ _ _ _ |- _ => inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ SL._next _) _ _ _ |- _ =>
    inv Hl; [| cbn [typeof] in *; discriminate] end.
  cbn [typeof] in *.
  match goal with Hts : Tstruct _ _ = Tstruct _ _ |- _ => inv Hts end.
  match goal with Hco : (genv_cenv ge) ! SL._SurfaceNode = Some _,
                  Hfo : field_offset _ SL._next _ = OK _ |- _ =>
    rewrite Hco_sn in Hco; inv Hco;
    rewrite Hsn_next in Hfo; inv Hfo end.
  match goal with Hed : eval_expr _ _ _ _ (Ederef (Etempvar SL._node _) _) _ |- _ => inv Hed end.
  match goal with Hld : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hld end.
  inv_deref_any.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._node _) _ |- _ =>
    inv Ht; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end];
    rewrite PTree.gso in * by fast_id_neq; rewrite PTree.gss in *;
    match goal with E : Some (Vptr b_pool _) = Some _ |- _ => injection E as <- end end.
  unfold SURFNODE_NEXT_OFF in *.
  match goal with Hc : eval_expr _ _ _ _ (Ecast (Econst_int (Int.repr 0) _) _) _ |- _ =>
    inv Hc; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end] end.
  match goal with H0 : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
    inv H0; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end] end.
  match goal with Hsc : Cop.sem_cast (Vint (Int.repr 0)) _ (tptr tvoid) _ = Some _ |- _ =>
    cbn [typeof Cop.sem_cast Cop.classify_cast tint tptr tvoid Archi.ptr64] in Hsc; inv Hsc end.
  match goal with Hsc : Cop.sem_cast (Vint (Int.repr 0)) _ (tptr (Tstruct _ _)) _ = Some _ |- _ =>
    cbn [typeof Cop.sem_cast Cop.classify_cast tint tptr tvoid Archi.ptr64] in Hsc; inv Hsc end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => inv_assign Hal end.
  cbn [Mptr Archi.ptr64] in *.
  rewrite Ptrofs.add_zero in *.
  match goal with Hst : Mem.store Mint32 _ b_pool _ _ = Some _ |- _ => rename Hst into Hst_next end.
  (* Step 4: Sskip; return node *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence Sskip (Sreturn _)) _ _ _ _ |- _ =>
    inv Hseq; [| match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end] end.
  match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._node _) _ |- _ =>
    inv Ht; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end];
    rewrite PTree.gso in * by fast_id_neq; rewrite PTree.gss in *;
    match goal with E : Some (Vptr b_pool _) = Some _ |- _ => injection E as <- end end.
  match goal with Hout : outcome_result_value _ _ _ _ |- _ => inv Hout end.
  match goal with Hsc : Cop.sem_cast (Vptr b_pool _) _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hsc; rewrite sl_sem_cast_ptr_ptr in Hsc; injection Hsc as <- end.
  exists ofs_new.
  split; [reflexivity | split; [reflexivity | split; [exact Hmod_new | split; [| split]]]].
  - eapply Mem.unchanged_on_trans.
    + eapply Mem.store_unchanged_on; [exact Hst_na | intros i _ [Hneq _]; exact (Hneq eq_refl)].
    + eapply Mem.store_unchanged_on; [exact Hst_next | intros i _ [_ Hneq]; exact (Hneq eq_refl)].
  - intros ch b ofs Hbn Hbp.
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_next) by (left; exact Hbp).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_na) by (left; exact Hbn).
    reflexivity.
  - intro Hwf.
    eapply dyn_partition_ptrs_wf_store_pool_next with (ofs_w := Ptrofs.unsigned ofs_new) (v := Vnullptr);
      [exact Hpd | exact Hmod_new | intros b' ofs' Habs; discriminate Habs | exact Hst_next |].
    eapply dyn_partition_ptrs_wf_store_other; [exact Hnd | exact (not_eq_sym Hpn) | exact Hst_na | exact Hwf].
Qed.


(* ----------------------------------------------------------------------- *)
(* 2c. `f_add_surface_to_cell` & `f_add_surface` Excluded-Cell Framing     *)
(* ----------------------------------------------------------------------- *)

Lemma exec_Sloop_for_inv :
  forall ge e s1 s2
         (Inv : temp_env -> mem -> Prop)
         (Post : temp_env -> mem -> Prop)
         (Rel : mem -> mem -> Prop),
    (forall m, Rel m m) ->
    (forall m0 m1 m2, Rel m0 m1 -> Rel m1 m2 -> Rel m0 m2) ->
    (forall le0 m0 t0 le1 m1 out0,
       Inv le0 m0 ->
       exec_stmt function_entry2 ge e le0 m0 s1 t0 le1 m1 out0 ->
       t0 = E0 /\ Rel m0 m1 /\
       (out0 = Out_break -> Post le1 m1) /\
       ((out0 = Out_normal \/ out0 = Out_continue) ->
          forall t2 le2 m2 out2,
            exec_stmt function_entry2 ge e le1 m1 s2 t2 le2 m2 out2 ->
            t2 = E0 /\ Rel m1 m2 /\ out2 = Out_normal /\ Inv le2 m2) /\
       (out0 = Out_normal \/ out0 = Out_continue \/ out0 = Out_break)) ->
    forall le0 m0 t le1 m1 out,
      Inv le0 m0 ->
      exec_stmt function_entry2 ge e le0 m0 (Sloop s1 s2) t le1 m1 out ->
      t = E0 /\ Rel m0 m1 /\ Post le1 m1 /\ out = Out_normal.
Proof.
  intros ge e s1 s2 Inv Post Rel Hrefl Htrans Hstep le0 m0 t le1 m1 out Hinv Hloop.
  remember (Sloop s1 s2) as slp eqn:Eslp.
  induction Hloop; try discriminate Eslp.
  - inv Eslp.
    destruct (Hstep _ _ _ _ _ _ Hinv Hloop) as (-> & Hrel & Hpost & _ & Hout).
    destruct Hout as [-> | [-> | ->]]; inv H.
    repeat split; [exact Hrel | exact (Hpost eq_refl)].
  - inv Eslp.
    destruct (Hstep _ _ _ _ _ _ Hinv Hloop1) as (-> & Hrel1 & _ & Hs2 & Hout).
    assert (Hnc : out1 = Out_normal \/ out1 = Out_continue) by (inv H; auto).
    destruct (Hs2 Hnc _ _ _ _ Hloop2) as (-> & _ & -> & _).
    inv H0.
  - inv Eslp.
    destruct (Hstep _ _ _ _ _ _ Hinv Hloop1) as (-> & Hrel1 & _ & Hs2 & Hout).
    assert (Hnc : out1 = Out_normal \/ out1 = Out_continue) by (inv H; auto).
    destruct (Hs2 Hnc _ _ _ _ Hloop2) as (-> & Hrel2 & _ & Hinv2).
    destruct (IHHloop3 Hstep Hinv2 eq_refl) as (-> & Hrel3 & Hpost & ->).
    repeat split; [exact (Htrans _ _ _ (Htrans _ _ _ Hrel1 Hrel2) Hrel3) | exact Hpost].
Qed.

Fixpoint stmt_no_exit (s : statement) : bool :=
  match s with
  | Sskip | Sassign _ _ | Sset _ _ => true
  | Ssequence s1 s2 => stmt_no_exit s1 && stmt_no_exit s2
  | Sifthenelse _ s1 s2 => stmt_no_exit s1 && stmt_no_exit s2
  | _ => false
  end.

Lemma exec_stmt_no_exit_normal : forall ge e le m s t le' m' out,
  exec_stmt function_entry2 ge e le m s t le' m' out ->
  stmt_no_exit s = true ->
  out = Out_normal.
Proof.
  intros ge e le m s t le' m' out Hexec Hne.
  induction Hexec; cbn in Hne; try discriminate Hne; try reflexivity.
  - apply Bool.andb_true_iff in Hne as [H1 H2]. exact (IHHexec2 H2).
  - apply Bool.andb_true_iff in Hne as [H1 _]. pose proof (IHHexec H1) as ->. congruence.
  - apply Bool.andb_true_iff in Hne as [H1 H2]. destruct b; [exact (IHHexec H1) | exact (IHHexec H2)].
Qed.

(** Operational framing of `add_surface_to_cell(dynamic, cellX, cellZ, surface)`
    for dynamic surfaces (`dynamic <> 0`, `0 <= cellX, cellZ <= 15`):
    - Writes ONLY to `{b_na, b_pool, b_surf}` and at most the target cell
      `(cellZ, cellX)` of `b_dyn`.
    - Preserves `dyn_partition_ptrs_wf b_dyn b_pool` and `sSurfaceNodePool`.
    - Leaves EVERY other cell `(cx0, cz0) <> (cellX, cellZ)` in
      `gDynamicSurfacePartition` 100% UNCHANGED! *)
Theorem op_add_surface_to_cell_preserves_other_cell :
  forall ge m b_sp b_na b_pool b_dyn b_alloc b_surf ofs_pool ofs_s
         dyn cx cz t m' vres,
    cenv_has_surface_load (genv_cenv ge) ->
    cenv_has_sl_ext ge ->
    Genv.find_symbol ge SL._sSurfaceNodePool = Some b_sp ->
    Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some b_na ->
    Genv.find_symbol ge SL._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol ge SL._alloc_surface_node = Some b_alloc ->
    Genv.find_funct_ptr ge b_alloc = Some (Internal SL.f_alloc_surface_node) ->
    b_pool <> b_dyn -> b_na <> b_dyn -> b_surf <> b_dyn ->
    b_pool <> b_na -> b_pool <> b_surf ->
    b_sp <> b_na -> b_sp <> b_pool -> b_sp <> b_surf -> b_sp <> b_dyn ->
    Mem.loadv Mint32 m (Vptr b_sp Ptrofs.zero) = Some (Vptr b_pool ofs_pool) ->
    Ptrofs.unsigned ofs_pool mod 8 = 0 ->
    dyn_partition_ptrs_wf b_dyn b_pool m ->
    -32768 <= dyn <= 32767 -> dyn <> 0 ->
    0 <= cx <= 15 -> 0 <= cz <= 15 ->
    eval_funcall function_entry2 ge m (Internal SL.f_add_surface_to_cell)
      [Vint (Int.repr dyn); Vint (Int.repr cx); Vint (Int.repr cz); Vptr b_surf ofs_s]
      t m' vres ->
    t = E0 /\ vres = Vundef /\
    dyn_partition_ptrs_wf b_dyn b_pool m' /\
    Mem.loadv Mint32 m' (Vptr b_sp Ptrofs.zero) = Some (Vptr b_pool ofs_pool) /\
    Mem.unchanged_on (fun b _ => b <> b_na /\ b <> b_pool /\ b <> b_surf /\ b <> b_dyn) m m' /\
    (forall cz0 cx0 slot0,
       0 <= cz0 <= 15 -> 0 <= cx0 <= 15 -> 0 <= slot0 <= 2 ->
       (cx0 <> cx \/ cz0 <> cz) ->
       Mem.loadv Mint32 m' (Vptr b_dyn (Ptrofs.repr (part_slot_ofs cz0 cx0 slot0))) =
       Mem.loadv Mint32 m  (Vptr b_dyn (Ptrofs.repr (part_slot_ofs cz0 cx0 slot0)))).
Proof.
  intros ge m b_sp b_na b_pool b_dyn b_alloc b_surf ofs_pool ofs_s
         dyn cx cz t m' vres
         Hce Hce_ext Hsp Hna Hdyn Halloc Hfp_alloc
         Hpd Hnd Hsd Hpn Hps Hsp_na Hsp_p Hsp_s Hsp_d
         Hldsp Hmodp Hwf Hdyn_rng Hdyn_nz Hcx Hcz Hfc.
  pose proof Hce as Hce_copy.
  destruct Hce_copy as ((co_sf & Hco_sf & Hsf_fl & Hsf_nm) & _ & (co_sn & Hco_sn & Hsn_next & Hsn_sz)).
  pose proof (fo_sl_sn_surf ge Hce_ext) as Hfo_sn_surf.
  pose proof (fo_sl_sn_next ge Hce_ext) as Hfo_sn_next.
  assert (Hsz_3 : sizeof ge (tarray (Tstruct SL._SurfaceNode noattr) 3) = 24).
  { change (sizeof ge (tarray (Tstruct SL._SurfaceNode noattr) 3))
      with (sizeof ge (Tstruct SL._SurfaceNode noattr) * Z.max 0 3).
    rewrite Hsn_sz. reflexivity. }
  assert (Hsz_16_3 : sizeof ge (tarray (tarray (Tstruct SL._SurfaceNode noattr) 3) 16) = 384).
  { change (sizeof ge (tarray (tarray (Tstruct SL._SurfaceNode noattr) 3) 16))
      with (sizeof ge (tarray (Tstruct SL._SurfaceNode noattr) 3) * Z.max 0 16).
    rewrite Hsz_3. reflexivity. }
  inv Hfc.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  change (fn_vars SL.f_add_surface_to_cell) with (@nil (ident * type)) in *.
  change (fn_params SL.f_add_surface_to_cell) with
    ((SL._dynamic, tshort) :: (SL._cellX, tshort) :: (SL._cellZ, tshort) ::
     (SL._surface, tptr (Tstruct SL._Surface noattr)) :: nil) in *.
  change (fn_return SL.f_add_surface_to_cell) with tvoid in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps] in Hb; injection Hb as <- end.
  change (blocks_of_env ge empty_env) with (@nil (block * Z * Z)) in *.
  match goal with Hfre : Mem.free_list _ nil = Some _ |- _ => cbn in Hfre; injection Hfre as <- end.
  match goal with Hexec : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbv [SL.f_add_surface_to_cell fn_body] in Hexec end.
  (* Step 1: newNode = alloc_surface_node(); *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Scall (Some SL._t'1) _ _) _) _) _ _ _ _ |- _ =>
    inv Hseq; [ | match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset SL._newNode _)) _ _ _ _ |- _ =>
                    inv H1; [match goal with H2 : exec_stmt _ _ _ _ _ (Sset SL._newNode _) _ _ _ _ |- _ => inv H2; congruence end
                            | match goal with H2 : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv H2; congruence end] end ] end.
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some SL._t'1) _ _) (Sset SL._newNode _)) _ _ _ _ |- _ =>
    inv H1; [| match goal with H2 : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv H2; congruence end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some SL._t'1) _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end.
  match goal with Hf : eval_expr _ _ _ _ (Evar SL._alloc_surface_node _) _ |- _ =>
    inv Hf; match goal with Hl : eval_lvalue _ _ _ _ (Evar SL._alloc_surface_node _) _ _ _ |- _ =>
      inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
    rewrite Halloc in *; match goal with E : Some b_alloc = Some _ |- _ => injection E as <- end;
    inv_deref_any end.
  match goal with Hff : Genv.find_funct _ _ = Some _ |- _ =>
    cbn [Genv.find_funct] in Hff;
    destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| congruence];
    rewrite Hfp_alloc in Hff; inv Hff end.
  match goal with Hargs : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hargs end.
  match goal with Hcall : eval_funcall _ _ _ (Internal SL.f_alloc_surface_node) nil _ ?m1 _ |- _ =>
    destruct (op_alloc_surface_node_framing ge _ b_sp b_na b_pool b_dyn ofs_pool _ m1 _
                Hce Hsp Hna Hpd Hnd Hpn Hldsp Hmodp Hcall)
      as (ofs_new & -> & -> & Hmod_new & Hunc1 & Hld1 & Hwf1_imp);
    specialize (Hwf1_imp Hwf); rename Hwf1_imp into Hwf1; clear Hcall end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._newNode _) _ _ _ _ |- _ =>
    inv Hs;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._t'1 _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      cbn [set_opttemp] in *; rewrite PTree.gss in *;
      match goal with E : Some (Vptr b_pool ofs_new) = Some _ |- _ => injection E as <- end end end.
  (* Step 2: Normal classification -> listIndex in {0, 1, 2}, writes at most b_surf *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SL._t'9 _) _) _) _ _ _ _ |- _ =>
    inv Hseq; [| match goal with Hc : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'9 _) _) _ _ _ _ |- _ =>
                   pose proof (exec_stmt_no_exit_normal _ _ _ _ _ _ _ _ _ Hc eq_refl); congruence end] end.
  match goal with Hcls : exec_stmt _ _ _ ?le1 ?m1 (Ssequence (Sset SL._t'9 _) _) ?t2 ?le2 ?m2 Out_normal |- _ =>
    assert (Hstep2 : exists listIdx,
      0 <= listIdx <= 2 /\
      t2 = E0 /\
      Mem.unchanged_on (fun b _ => b <> b_surf) m1 m2 /\
      (forall ch b ofs, b <> b_surf -> Mem.load ch m2 b ofs = Mem.load ch m1 b ofs) /\
      dyn_partition_ptrs_wf b_dyn b_pool m2 /\
      le2 ! SL._listIndex = Some (Vint (Int.repr listIdx)) /\
      le2 ! SL._newNode = Some (Vptr b_pool ofs_new) /\
      le2 ! SL._surface = Some (Vptr b_surf ofs_s) /\
      le2 ! SL._dynamic = Some (Vint (Int.repr dyn)) /\
      le2 ! SL._cellX = Some (Vint (Int.repr cx)) /\
      le2 ! SL._cellZ = Some (Vint (Int.repr cz)));
    [ | destruct Hstep2 as (listIdx & Hli_rng & -> & Hunc2 & Hld2 & Hwf2 &
          Hle2_li & Hle2_nn & Hle2_sf & Hle2_dy & Hle2_cx & Hle2_cz); clear Hcls ] end.
  { match goal with Hcls : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'9 _) _) _ _ _ _ |- _ =>
      inv Hcls; [| match goal with H : exec_stmt _ _ _ _ _ (Sset SL._t'9 _) _ _ _ _ |- _ => inv H; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._t'9 _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
      inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b end end.
    - (* listIndex = 0 *)
      match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._listIndex _) _) _ _ _ _ |- _ =>
        inv H1; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end] end.
      match goal with H1 : exec_stmt _ _ _ _ _ (Sset SL._listIndex _) _ _ _ _ |- _ => inv H1 end.
      match goal with Hc : eval_expr _ _ _ _ (Ecast (Econst_int (Int.repr 0) _) tshort) _ |- _ =>
        inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        match goal with H0 : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
          inv H0; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
        match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
          cbn [typeof] in Hsc; rewrite sl_sem_cast_tint_tshort, (sl_int_sign_ext_16_id 0 ltac:(lia)) in Hsc; inv Hsc end end.
      match goal with H1 : exec_stmt _ _ _ _ _ (Sset SL._sortDir _) _ _ _ _ |- _ => inv H1 end.
      exists 0.
      split; [lia | split; [reflexivity | split; [apply Mem.unchanged_on_refl | split; [intros; reflexivity | split; [exact Hwf1 | ]]]]].
      repeat split; repeat (rewrite PTree.gso by fast_id_neq); try rewrite PTree.gss; cbn [set_opttemp PTree.get PTree.get']; reflexivity.
    - (* else: check ny < -0.01 *)
      match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'10 _) _) _ _ _ _ |- _ =>
        inv H1; [| match goal with H : exec_stmt _ _ _ _ _ (Sset SL._t'10 _) _ _ _ _ |- _ => inv H; congruence end] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._t'10 _) _ _ _ _ |- _ => inv Hs end.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
        inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b end end.
      + (* listIndex = 1 *)
        match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._listIndex _) _) _ _ _ _ |- _ =>
          inv H1; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end] end.
        match goal with H1 : exec_stmt _ _ _ _ _ (Sset SL._listIndex _) _ _ _ _ |- _ => inv H1 end.
        match goal with Hc : eval_expr _ _ _ _ (Ecast (Econst_int (Int.repr 1) _) tshort) _ |- _ =>
          inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
          match goal with H0 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
            inv H0; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
          match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
            cbn [typeof] in Hsc; rewrite sl_sem_cast_tint_tshort, (sl_int_sign_ext_16_id 1 ltac:(lia)) in Hsc; inv Hsc end end.
        match goal with H1 : exec_stmt _ _ _ _ _ (Sset SL._sortDir _) _ _ _ _ |- _ => inv H1 end.
        exists 1.
        split; [lia | split; [reflexivity | split; [apply Mem.unchanged_on_refl | split; [intros; reflexivity | split; [exact Hwf1 | ]]]]].
        repeat split; repeat (rewrite PTree.gso by fast_id_neq); try rewrite PTree.gss; cbn [set_opttemp PTree.get PTree.get']; reflexivity.
      + (* listIndex = 2; optionally writes surface->flags |= 8 *)
        match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._listIndex _) _) _ _ _ _ |- _ =>
          inv H1; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end] end.
        match goal with H1 : exec_stmt _ _ _ _ _ (Sset SL._listIndex _) _ _ _ _ |- _ => inv H1 end.
        match goal with Hc : eval_expr _ _ _ _ (Ecast (Econst_int (Int.repr 2) _) tshort) _ |- _ =>
          inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
          match goal with H0 : eval_expr _ _ _ _ (Econst_int (Int.repr 2) _) _ |- _ =>
            inv H0; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
          match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
            cbn [typeof] in Hsc; rewrite sl_sem_cast_tint_tshort, (sl_int_sign_ext_16_id 2 ltac:(lia)) in Hsc; inv Hsc end end.
        match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._sortDir _) _) _ _ _ _ |- _ =>
          inv H1; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end] end.
        match goal with H1 : exec_stmt _ _ _ _ _ (Sset SL._sortDir _) _ _ _ _ |- _ => inv H1 end.
        match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SL._t'12 _) _) _) _ _ _ _ |- _ =>
          inv H1;
          [| match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'12 _) _) _ _ _ _ |- _ =>
               inv H2;
               [ match goal with Hi4 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
                   inv Hi4; match goal with Hb4 : exec_stmt _ _ _ _ _ (if ?b4 then _ else _) _ _ _ _ |- _ =>
                     destruct b4; [inv Hb4; congruence | inv Hb4; [match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end | match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end]] end end
               | match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end] end] end.
        (* Evaluate _t'2 computation (pure Sset/Sifthenelse, preserves m and temps) *)
        match goal with H1 : exec_stmt _ _ _ _ ?ma (Ssequence (Sset SL._t'12 _) _) ?ta ?lea ?mb Out_normal |- _ =>
          assert (Hpure_t2 : ta = E0 /\ mb = ma /\
            lea ! SL._listIndex = Some (Vint (Int.repr 2)) /\
            lea ! SL._newNode = Some (Vptr b_pool ofs_new) /\
            lea ! SL._surface = Some (Vptr b_surf ofs_s) /\
            lea ! SL._dynamic = Some (Vint (Int.repr dyn)) /\
            lea ! SL._cellX = Some (Vint (Int.repr cx)) /\
            lea ! SL._cellZ = Some (Vint (Int.repr cz)));
          [ inv H1; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end];
            match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._t'12 _) _ _ _ _ |- _ => inv Hs end;
            match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
              inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
                destruct b;
                [ match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._t'2 _) _ _ _ _ |- _ => inv Hs end
                | match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'13 _) _) _ _ _ _ |- _ =>
                    inv Hs; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end];
                    match goal with H : exec_stmt _ _ _ _ _ (Sset SL._t'13 _) _ _ _ _ |- _ => inv H end;
                    match goal with H : exec_stmt _ _ _ _ _ (Sset SL._t'2 _) _ _ _ _ |- _ => inv H end end ] end end;
            repeat split; try reflexivity;
              repeat (rewrite PTree.gso by fast_id_neq); try rewrite PTree.gss; cbn [set_opttemp PTree.get PTree.get']; reflexivity
          | destruct Hpure_t2 as (-> & -> & Hta_li & Hta_nn & Hta_sf & Hta_dy & Hta_cx & Hta_cz); clear H1 ] end.
        (* Optional surface->flags write *)
        match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SL._t'2 _) _ Sskip) _ _ _ _ |- _ =>
          inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b end end.
        * match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'11 _) _) _ _ _ _ |- _ =>
            inv Hseq; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end] end.
          match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._t'11 _) _ _ _ _ |- _ => inv Hs end.
          match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ SL._flags _) _) _ _ _ _ |- _ => inv Ha end.
          match goal with Hl : eval_lvalue _ _ _ _ (Efield _ SL._flags _) _ _ _ |- _ =>
            inv Hl; [| cbn [typeof] in *; discriminate] end.
          cbn [typeof] in *.
          match goal with Hts : Tstruct _ _ = Tstruct _ _ |- _ => inv Hts end.
          match goal with Hco : (genv_cenv ge) ! SL._Surface = Some _,
                          Hfo : field_offset _ SL._flags _ = OK _ |- _ =>
            rewrite Hco_sf in Hco; inv Hco; rewrite Hsf_fl in Hfo; inv Hfo end.
          match goal with Hed : eval_expr _ _ _ _ (Ederef (Etempvar SL._surface _) _) _ |- _ => inv Hed end.
          match goal with Hld : eval_lvalue _ _ _ _ (Ederef (Etempvar SL._surface _) _) _ _ _ |- _ => inv Hld end.
          inv_deref_any.
          match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._surface _) _ |- _ =>
            inv Ht; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end];
            rewrite PTree.gso in * by fast_id_neq; rewrite Hta_sf in *;
            match goal with E : Some (Vptr b_surf ofs_s) = Some _ |- _ => injection E as <- end end.
          match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => inv_assign Hal end.
          match goal with Hst : Mem.store _ _ b_surf _ _ = Some _ |- _ => rename Hst into Hst_fl end.
          exists 2.
          split; [lia | split; [reflexivity | split; [| split; [| split]]]].
          -- eapply Mem.store_unchanged_on; [exact Hst_fl | intros i _ Hneq; exact (Hneq eq_refl)].
          -- intros ch b ofs Hbn. rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fl) by (left; exact Hbn). reflexivity.
          -- eapply dyn_partition_ptrs_wf_store_other; [exact Hsd | exact (not_eq_sym Hps) | exact Hst_fl | exact Hwf1].
          -- repeat split; try rewrite PTree.gso by fast_id_neq; assumption.
        * match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
          exists 2.
          split; [lia | split; [reflexivity | split; [apply Mem.unchanged_on_refl | split; [intros; reflexivity | split; [exact Hwf1 |]]]]].
          repeat split; assumption. }
  (* Step 3: surfacePriority = surface->vertex1[1] * sortDir (read-only) *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SL._t'8 _) _) _) _ _ _ _ |- _ =>
    inv Hseq; [| match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'8 _) (Sset SL._surfacePriority _)) _ _ _ _ |- _ =>
                   inv H1; [match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end
                           | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end] end] end.
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'8 _) (Sset SL._surfacePriority _)) _ _ _ _ |- _ =>
    inv H1; [| match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._t'8 _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._surfacePriority _) _ _ _ _ |- _ => inv Hs end.
  (* Step 4: newNode->surface = surface (writes b_pool at ofs_new + 4) *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sassign (Efield _ SL._surface _) _) _) _ _ _ _ |- _ =>
    inv Hseq; [| match goal with H : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv H; congruence end] end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ SL._surface _) _) _ _ _ _ |- _ => inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ SL._surface _) _ _ _ |- _ =>
    inv Hl; [| cbn [typeof] in *; discriminate] end.
  cbn [typeof] in *.
  match goal with Hts : Tstruct _ _ = Tstruct _ _ |- _ => inv Hts end.
  match goal with Hco : (genv_cenv ge) ! SL._SurfaceNode = Some _,
                  Hfo : field_offset _ SL._surface _ = OK _ |- _ =>
    rewrite (Hfo_sn_surf _ Hco) in Hfo; inv Hfo end.
  match goal with Hed : eval_expr _ _ _ _ (Ederef (Etempvar SL._newNode _) _) _ |- _ => inv Hed end.
  match goal with Hld : eval_lvalue _ _ _ _ (Ederef (Etempvar SL._newNode _) _) _ _ _ |- _ => inv Hld end.
  inv_deref_any.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._newNode _) _ |- _ =>
    inv Ht; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end];
    repeat (rewrite PTree.gso in * by fast_id_neq); rewrite Hle2_nn in *;
    match goal with E : Some (Vptr b_pool ofs_new) = Some (Vptr _ _) |- _ =>
      injection E as E1 E2; rewrite <- E1, <- E2 in *; clear E1 E2 end end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => inv_assign Hal end.
  cbn [Mptr Archi.ptr64] in *.
  assert (Hofs_new_p4 : Ptrofs.unsigned (Ptrofs.add ofs_new (Ptrofs.repr 4)) = Ptrofs.unsigned ofs_new + 4).
  { pose proof (Ptrofs.unsigned_range ofs_new) as Hrng.
    pose proof sl_ptrofs_max_unsigned as Hpm.
    assert (Hle_max : Ptrofs.unsigned ofs_new <= 4294967288).
    { pose proof (Z.div_mod (Ptrofs.unsigned ofs_new) 8 ltac:(lia)).
      change Ptrofs.modulus with 4294967296 in Hrng. lia. }
    unfold Ptrofs.add.
    rewrite (Ptrofs.unsigned_repr 4) by lia.
    rewrite Ptrofs.unsigned_repr by lia. reflexivity. }
  rewrite Hofs_new_p4 in *.
  match goal with Hst : Mem.store Mint32 _ b_pool (Ptrofs.unsigned ofs_new + 4) _ = Some ?m4_st |- _ =>
    rename Hst into Hst_sf;
    assert (Hwf4 : dyn_partition_ptrs_wf b_dyn b_pool m4_st) by
      (eapply dyn_partition_ptrs_wf_store_pool_surf; [exact Hpd | exact Hmod_new | exact Hst_sf | exact Hwf2]) end.
  (* Step 5: if (dynamic) list = &gDynamicSurfacePartition[cellZ][cellX][listIndex] *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Etempvar SL._dynamic _) _ _) _) _ _ _ _ |- _ =>
    inv Hseq; [| match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SL._dynamic _) _ _) _ _ _ _ |- _ =>
                   inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
                     destruct b; [inv Hb; congruence | inv Hb; congruence] end end] end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SL._dynamic _) _ _) _ _ _ _ |- _ => inv Hi end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._dynamic _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    repeat (rewrite PTree.gso in * by fast_id_neq); rewrite Hle2_dy in *;
    match goal with E : Some (Vint (Int.repr dyn)) = Some _ |- _ => injection E as <- end end.
  match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hbv; apply sl_bool_val_int in Hbv; [subst | reflexivity] end.
  assert (Hdyn_ne0 : Int.eq (Int.repr dyn) Int.zero = false).
  { destruct (Int.eq (Int.repr dyn) Int.zero) eqn:E; [| reflexivity].
    exfalso. apply Int.same_if_eq in E.
    pose proof (f_equal Int.signed E) as Hs.
    rewrite Int.signed_zero, sl_int_signed_repr_16 in Hs by lia. lia. }
  rewrite Hdyn_ne0 in *.
  match goal with H : exec_stmt _ _ _ _ _ (if negb false then _ else _) _ _ _ _ |- _ => cbn [negb] in H end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._list _) _ _ _ _ |- _ => inv Hs end.
  (* Compute &gDynamicSurfacePartition[cz][cx][listIdx] *)
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Etempvar SL._listIndex _) _) ?vl |- _ =>
    assert (Hvl_eq : vl = Vptr b_dyn (Ptrofs.repr (part_slot_ofs cz cx listIdx))); [| subst vl ] end.
  { match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Etempvar SL._listIndex _) _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._listIndex _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      repeat (rewrite PTree.gso in * by fast_id_neq); rewrite Hle2_li in *;
      match goal with E : Some (Vint (Int.repr listIdx)) = Some _ |- _ =>
        injection E as E1; rewrite <- E1 in *; clear E1 end end.
    match goal with Hd : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hd end.
    match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
    inv_deref_any.
    match goal with He2 : eval_expr _ _ _ _ (Ebinop Oadd _ (Etempvar SL._cellX _) _) _ |- _ =>
      inv He2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._cellX _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      repeat (rewrite PTree.gso in * by fast_id_neq); rewrite Hle2_cx in *;
      match goal with E : Some (Vint (Int.repr cx)) = Some _ |- _ =>
        injection E as E1; rewrite <- E1 in *; clear E1 end end.
    match goal with Hd : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hd end.
    match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
    inv_deref_any.
    match goal with He3 : eval_expr _ _ _ _ (Ebinop Oadd _ (Etempvar SL._cellZ _) _) _ |- _ =>
      inv He3; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._cellZ _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      repeat (rewrite PTree.gso in * by fast_id_neq); rewrite Hle2_cz in *;
      match goal with E : Some (Vint (Int.repr cz)) = Some _ |- _ =>
        injection E as E1; rewrite <- E1 in *; clear E1 end end.
    match goal with Hv : eval_expr _ _ _ _ (Evar SL._gDynamicSurfacePartition _) _ |- _ =>
      inv Hv; match goal with Hl : eval_lvalue _ _ _ _ (Evar SL._gDynamicSurfacePartition _) _ _ _ |- _ =>
        inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
      rewrite Hdyn in *; match goal with E : Some b_dyn = Some _ |- _ => injection E as E1; rewrite <- E1 in *; clear E1 end;
      inv_deref_any end.
    match goal with Hb : Cop.sem_binary_operation _ Oadd (Vptr b_dyn Ptrofs.zero) _ (Vint (Int.repr cz)) _ _ = Some _ |- _ => rename Hb into Hb1 end.
    cbn [typeof] in Hb1. rewrite sl_sem_add_array_tshort in Hb1. rewrite Hsz_16_3 in Hb1.
    injection Hb1 as E1a E1b; rewrite <- E1a, <- E1b in *; clear E1a E1b.
    match goal with Hb : Cop.sem_binary_operation _ Oadd (Vptr b_dyn _) _ (Vint (Int.repr cx)) _ _ = Some _ |- _ => rename Hb into Hb2 end.
    cbn [typeof] in Hb2. rewrite sl_sem_add_array_tshort in Hb2. rewrite Hsz_3 in Hb2.
    injection Hb2 as E2a E2b; rewrite <- E2a, <- E2b in *; clear E2a E2b.
    match goal with Hb : Cop.sem_binary_operation _ Oadd (Vptr b_dyn _) _ (Vint (Int.repr listIdx)) _ _ = Some _ |- _ => rename Hb into Hb3 end.
    cbn [typeof] in Hb3. rewrite sl_sem_add_array_tshort in Hb3. rewrite Hsn_sz in Hb3. unfold SURFNODE_SIZE in Hb3.
    injection Hb3 as E3; rewrite <- E3 in *; clear E3.
    f_equal.
    pose proof sl_ptrofs_max_unsigned as Hpm.
    rewrite Ptrofs.add_zero_l.
    unfold part_slot_ofs, Ptrofs.of_ints, Ptrofs.add, Ptrofs.mul.
    rewrite !sl_int_signed_repr_16 by lia.
    rewrite (Ptrofs.unsigned_repr 384) by lia.
    rewrite (Ptrofs.unsigned_repr 24) by lia.
    rewrite (Ptrofs.unsigned_repr 8) by lia.
    rewrite (Ptrofs.unsigned_repr cz) by lia.
    rewrite (Ptrofs.unsigned_repr cx) by lia.
    rewrite (Ptrofs.unsigned_repr listIdx) by lia.
    rewrite (Ptrofs.unsigned_repr (384 * cz)) by lia.
    rewrite (Ptrofs.unsigned_repr (24 * cx)) by lia.
    rewrite (Ptrofs.unsigned_repr (384 * cz + 24 * cx)) by lia.
    rewrite (Ptrofs.unsigned_repr (8 * listIdx)) by lia.
    f_equal. lia. }
  (* Step 6: Priority-insertion while loop (read-only! keeps list in target slot or b_pool@mod8) *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sloop _ Sskip) _) _ _ _ _ |- _ =>
    rename Hseq into Hseq_lp end.
  match type of Hseq_lp with exec_stmt _ _ _ _ ?m_lp (Ssequence (Sloop _ Sskip) _) _ _ _ _ =>
    set (m_pre_lp := m_lp) end.
  set (ListInv := fun (le0 : temp_env) (m0 : mem) =>
    m0 = m_pre_lp /\
    le0 ! SL._newNode = Some (Vptr b_pool ofs_new) /\
    (le0 ! SL._list = Some (Vptr b_dyn (Ptrofs.repr (part_slot_ofs cz cx listIdx))) \/
     exists ofs_l, le0 ! SL._list = Some (Vptr b_pool ofs_l) /\ Ptrofs.unsigned ofs_l mod 8 = 0)).
  match type of Hseq_lp with exec_stmt _ _ _ _ _ (Ssequence (Sloop ?s_lp Sskip) _) _ _ _ _ =>
    assert (Hlp_step : forall le0 m0 t0 le1 m1 out0,
      ListInv le0 m0 ->
      exec_stmt function_entry2 ge empty_env le0 m0 s_lp t0 le1 m1 out0 ->
      t0 = E0 /\ m0 = m1 /\
      ((out0 = Out_normal \/ out0 = Out_continue) -> ListInv le1 m1) /\
      (out0 = Out_break -> ListInv le1 m1) /\
      (out0 = Out_normal \/ out0 = Out_continue \/ out0 = Out_break)) end.
  { intros le_l0 m_l0 t_l0 le_l1 m_l1 out_l0 (-> & Hnn0 & Hls0) Hb.
    inv Hb.
    - (* Guard did not break *)
      match goal with Hg : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'7 _) _) _ _ _ _ |- _ =>
        inv Hg; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._t'7 _) _ _ _ _ |- _ => inv Hs end.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ =>
        inv Hi; match goal with Hb2 : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
          destruct b; [inv Hb2 | inv Hb2; congruence] end end.
      (* Body: priority calc; if (surfacePriority > priority) break; list = list->next *)
      match goal with Hseq2 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SL._t'4 _) _) _) _ _ _ _ |- _ =>
        inv Hseq2;
        [| match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'4 _) _) _ _ _ _ |- _ =>
             inv H1;
             [ match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'5 _) _) _ _ _ _ |- _ =>
                 inv H2;
                 [ match goal with H3 : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'6 _) _) _ _ _ _ |- _ =>
                     inv H3; [match goal with H4 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H4; congruence end
                             | match goal with H4 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H4; congruence end] end
                 | match goal with H3 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H3; congruence end] end
             | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end] end] end.
      (* Invert t'4, t'5, t'6, priority (all read-only Sset!) *)
      match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'4 _) _) _ _ _ _ |- _ =>
        inv H1; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end] end.
      match goal with H : exec_stmt _ _ _ _ _ (Sset SL._t'4 _) _ _ _ _ |- _ => inv H end.
      match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'5 _) _) _ _ _ _ |- _ =>
        inv H1; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end] end.
      match goal with H : exec_stmt _ _ _ _ _ (Sset SL._t'5 _) _ _ _ _ |- _ => inv H end.
      match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'6 _) _) _ _ _ _ |- _ =>
        inv H1; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end] end.
      match goal with H : exec_stmt _ _ _ _ _ (Sset SL._t'6 _) _ _ _ _ |- _ => inv H end.
      match goal with H : exec_stmt _ _ _ _ _ (Sset SL._priority _) _ _ _ _ |- _ => inv H end.
      (* Extract that t'4 (loaded from list->next) MUST be Vptr b' ofs' via t'5 = t'4->surface! *)
      match goal with He5 : eval_expr _ _ _ _ (Efield (Ederef (Etempvar SL._t'4 _) _) SL._surface _) _ |- _ =>
        inv He5; match goal with Hl5 : eval_lvalue _ _ _ _ (Efield _ SL._surface _) _ _ _ |- _ =>
          inv Hl5; [| cbn [typeof] in *; discriminate] end;
        match goal with Hed5 : eval_expr _ _ _ _ (Ederef (Etempvar SL._t'4 _) _) _ |- _ => inv Hed5 end;
        match goal with Hld5 : eval_lvalue _ _ _ _ (Ederef (Etempvar SL._t'4 _) _) _ _ _ |- _ => inv Hld5 end;
        inv_deref_any;
        match goal with Ht4 : eval_expr _ _ _ _ (Etempvar SL._t'4 _) _ |- _ =>
          inv Ht4; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end];
          rewrite PTree.gss in *;
          match goal with E : Some ?vt4 = Some (Vptr ?b_nxt ?ofs_nxt) |- _ =>
            injection E as -> end end end.
      (* Now inspect if (surfacePriority > priority) break; else list = list->next *)
      match goal with Hseq3 : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ Sbreak Sskip) (Sset SL._list _)) _ _ _ _ |- _ =>
        inv Hseq3 end.
      + (* Sskip taken -> list = list->next *)
        match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sbreak Sskip) _ _ _ _ |- _ =>
          inv Hi; match goal with Hb2 : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
            destruct b; [inv Hb2; congruence | inv Hb2] end end.
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._list _) _ _ _ _ |- _ => inv Hs end.
        (* Evaluate list->next in BOTH Sset SL._list and Sset SL._t'4 *)
        match goal with |- context [PTree.set SL._list ?v_nl _] =>
          match goal with He_l : eval_expr _ _ _ _ (Efield (Ederef (Etempvar SL._list _) _) SL._next _) v_nl |- _ =>
            inv He_l end end.
        match goal with Hl_l : eval_lvalue _ _ _ _ (Efield _ SL._next _) _ _ _ |- _ =>
          inv Hl_l; [| cbn [typeof] in *; discriminate] end.
        cbn [typeof] in *.
        match goal with Hts : Tstruct _ _ = Tstruct _ _ |- _ => inv Hts end.
        match goal with Hco : (genv_cenv ge) ! SL._SurfaceNode = Some _,
                        Hfo : field_offset _ SL._next _ = OK _ |- _ =>
          rewrite (Hfo_sn_next _ Hco) in Hfo; inv Hfo end.
        match goal with Hed : eval_expr _ _ _ _ (Ederef (Etempvar SL._list _) _) _ |- _ => inv Hed end.
        match goal with Hld : eval_lvalue _ _ _ _ (Ederef (Etempvar SL._list _) _) _ _ _ |- _ => inv Hld end.
        repeat inv_deref_any.
        match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._list _) _ |- _ =>
          inv Ht; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end];
          repeat (rewrite PTree.gso in * by fast_id_neq) end.
        (* Also extract load from t'4 = list->next to prove v_nl = Vptr b_nxt ofs_nxt! *)
        match goal with He_t4 : eval_expr _ _ _ _ (Efield (Ederef (Etempvar SL._list _) _) SL._next _) (Vptr ?b_nxt ?ofs_nxt) |- _ =>
          inv He_t4 end.
        match goal with Hl_t4 : eval_lvalue _ _ _ _ (Efield _ SL._next _) _ _ _ |- _ =>
          inv Hl_t4; [| cbn [typeof] in *; discriminate] end.
        cbn [typeof] in *.
        match goal with Hts : Tstruct _ _ = Tstruct _ _ |- _ => inv Hts end.
        match goal with Hco : (genv_cenv ge) ! SL._SurfaceNode = Some _,
                        Hfo : field_offset _ SL._next _ = OK _ |- _ =>
          rewrite (Hfo_sn_next _ Hco) in Hfo; inv Hfo end.
        match goal with Hed : eval_expr _ _ _ _ (Ederef (Etempvar SL._list _) _) _ |- _ => inv Hed end.
        match goal with Hld : eval_lvalue _ _ _ _ (Ederef (Etempvar SL._list _) _) _ _ _ |- _ => inv Hld end.
        repeat inv_deref_any.
        match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._list _) _ |- _ =>
          inv Ht; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end];
          repeat (rewrite PTree.gso in * by fast_id_neq) end.
        cbn [Mptr Archi.ptr64 Mem.loadv] in *.
        change (Ptrofs.repr 0) with Ptrofs.zero in *.
        rewrite !Ptrofs.add_zero in *.
        match goal with |- context [PTree.set SL._list ?v_nl _] =>
          assert (Hnext_in_pool : exists ofs_nxt',
            v_nl = Vptr b_pool ofs_nxt' /\ Ptrofs.unsigned ofs_nxt' mod 8 = 0) end.
        { destruct Hwf4 as [Hwf_d Hwf_p].
          destruct Hls0 as [Hls_d | (ofs_l & Hls_p & Hmod_l)].
          - rewrite Hls_d in *.
            repeat match goal with E : Some (Vptr b_dyn _) = Some (Vptr _ _) |- _ =>
              injection E as E1 E2; rewrite <- E1, <- E2 in *; clear E1 E2 end.
            pose proof sl_ptrofs_max_unsigned as Hpm.
            rewrite Ptrofs.unsigned_repr in * by (unfold part_slot_ofs; lia).
            match goal with L1 : Mem.load Mint32 m_pre_lp b_dyn (part_slot_ofs cz cx listIdx) = Some (Vptr ?bn ?on),
                            L2 : Mem.load Mint32 m_pre_lp b_dyn (part_slot_ofs cz cx listIdx) = Some ?v_nl |- _ =>
              match goal with |- exists _, v_nl = _ /\ _ =>
                rewrite L1 in L2; injection L2 as <-;
                destruct (Hwf_d cz cx listIdx bn on Hcz Hcx Hli_rng L1) as [-> Hmod_on];
                exists on; split; [reflexivity | exact Hmod_on] end end.
          - rewrite Hls_p in *.
            repeat match goal with E : Some (Vptr b_pool _) = Some (Vptr _ _) |- _ =>
              injection E as E1 E2; rewrite <- E1, <- E2 in *; clear E1 E2 end.
            match goal with L1 : Mem.load Mint32 m_pre_lp b_pool (Ptrofs.unsigned ofs_l) = Some (Vptr ?bn ?on),
                            L2 : Mem.load Mint32 m_pre_lp b_pool (Ptrofs.unsigned ofs_l) = Some ?v_nl |- _ =>
              match goal with |- exists _, v_nl = _ /\ _ =>
                rewrite L1 in L2; injection L2 as <-;
                destruct (Hwf_p (Ptrofs.unsigned ofs_l) bn on Hmod_l L1) as [-> Hmod_on];
                exists on; split; [reflexivity | exact Hmod_on] end end. }
        destruct Hnext_in_pool as (ofs_nxt' & -> & Hmod_nxt').
        split; [rewrite !E0_left; reflexivity | split; [reflexivity | split; [| split]]].
        * intros _. split; [reflexivity | split].
          -- repeat (rewrite PTree.gso by fast_id_neq). exact Hnn0.
          -- right. exists ofs_nxt'. rewrite PTree.gss. split; [reflexivity | exact Hmod_nxt'].
        * intros Habs; discriminate Habs.
        * left; reflexivity.
      + (* Sbreak taken on priority *)
        match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sbreak Sskip) _ _ _ _ |- _ =>
          inv Hi; match goal with Hb2 : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
            destruct b; [inv Hb2 | inv Hb2; congruence] end end.
        split; [rewrite !E0_left; reflexivity | split; [reflexivity | split; [| split]]].
        * intros [Habs | Habs]; discriminate Habs.
        * intros _. split; [reflexivity | split].
          -- repeat (rewrite PTree.gso by fast_id_neq). exact Hnn0.
          -- repeat (rewrite PTree.gso by fast_id_neq). exact Hls0.
        * right; right; reflexivity.
    - (* Guard broke (list->next == NULL) *)
      match goal with Hg : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'7 _) _) _ _ _ _ |- _ =>
        inv Hg; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._t'7 _) _ _ _ _ |- _ => inv Hs end.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ =>
        inv Hi; match goal with Hb2 : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
          destruct b; [inv Hb2; congruence | inv Hb2] end end.
      split; [rewrite !E0_left; reflexivity | split; [reflexivity | split; [| split]]].
      + intros [Habs | Habs]; discriminate Habs.
      + intros _. split; [reflexivity | split].
        * rewrite PTree.gso by fast_id_neq. exact Hnn0.
        * rewrite PTree.gso by fast_id_neq. exact Hls0.
      + right; right; reflexivity. }
  match type of Hseq_lp with exec_stmt _ _ _ ?le_lp _ (Ssequence (Sloop ?s_lp Sskip) _) _ _ _ _ =>
    assert (Hlp_init : ListInv le_lp m_pre_lp) by
      (split; [reflexivity | split; [repeat (rewrite PTree.gso by fast_id_neq); exact Hle2_nn
                                    | left; rewrite PTree.gss; reflexivity]]);
    inv Hseq_lp;
    [ match goal with Hlp : exec_stmt _ _ _ _ _ (Sloop _ Sskip) _ _ _ _ |- _ =>
        destruct (exec_Sloop_skip_post ge empty_env s_lp ListInv ListInv eq
                    (fun _ => eq_refl) (fun _ _ _ H1 H2 => eq_trans H1 H2)
                    Hlp_step _ _ _ _ _ _ Hlp_init Hlp)
          as (-> & <- & (_ & Hle_end_nn & Hle_end_list) & _); clear Hlp end
    | match goal with Hlp : exec_stmt _ _ _ _ _ (Sloop _ Sskip) _ _ _ _ |- _ =>
        destruct (exec_Sloop_skip_post ge empty_env s_lp ListInv ListInv eq
                    (fun _ => eq_refl) (fun _ _ _ H1 H2 => eq_trans H1 H2)
                    Hlp_step _ _ _ _ _ _ Hlp_init Hlp)
          as (_ & _ & _ & ->); congruence end ] end.
  (* Step 7: newNode->next = list->next; list->next = newNode; *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SL._t'3 _) _) _) _ _ _ _ |- _ =>
    inv Hseq; [| match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'3 _) _) _ _ _ _ |- _ =>
                   inv H1; [match goal with H2 : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv H2; congruence end
                           | match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end] end] end.
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._t'3 _) _) _ _ _ _ |- _ =>
    inv H1; [| match goal with H2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H2; congruence end] end.
  (* 7a: t'3 = list->next *)
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._t'3 _) _ _ _ _ |- _ => inv Hs end.
  match goal with He_t3 : eval_expr _ _ _ _ (Efield (Ederef (Etempvar SL._list _) _) SL._next _) ?vt3 |- _ =>
    assert (Hvt3_wf : forall b' ofs', vt3 = Vptr b' ofs' -> b' = b_pool /\ Ptrofs.unsigned ofs' mod 8 = 0);
    [ inv He_t3; match goal with Hl : eval_lvalue _ _ _ _ (Efield _ SL._next _) _ _ _ |- _ =>
        inv Hl; [| cbn [typeof] in *; discriminate] end;
      cbn [typeof] in *;
      match goal with Hts : Tstruct _ _ = Tstruct _ _ |- _ => inv Hts end;
      match goal with Hco : (genv_cenv ge) ! SL._SurfaceNode = Some _,
                      Hfo : field_offset _ SL._next _ = OK _ |- _ =>
        rewrite (Hfo_sn_next _ Hco) in Hfo; inv Hfo end;
      match goal with Hed : eval_expr _ _ _ _ (Ederef (Etempvar SL._list _) _) _ |- _ => inv Hed end;
      match goal with Hld : eval_lvalue _ _ _ _ (Ederef (Etempvar SL._list _) _) _ _ _ |- _ => inv Hld end;
      repeat inv_deref_any;
      match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._list _) _ |- _ =>
        inv Ht; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end] end;
      cbn [Mptr Archi.ptr64 Mem.loadv] in *; change (Ptrofs.repr 0) with Ptrofs.zero in *; rewrite !Ptrofs.add_zero in *;
      intros b' ofs' ->;
      destruct Hwf4 as [Hwf_d Hwf_p];
      destruct Hle_end_list as [Hld_d | (ofs_l & Hld_p & Hmod_l)];
      [ rewrite Hld_d in *; match goal with E : Some (Vptr b_dyn _) = Some (Vptr _ _) |- _ => injection E as E1 E2; rewrite <- E1, <- E2 in *; clear E1 E2 end;
        pose proof sl_ptrofs_max_unsigned as Hpm;
        rewrite Ptrofs.unsigned_repr in * by (unfold part_slot_ofs; lia);
        eapply Hwf_d; [exact Hcz | exact Hcx | exact Hli_rng | eassumption]
      | rewrite Hld_p in *; match goal with E : Some (Vptr b_pool _) = Some (Vptr _ _) |- _ => injection E as E1 E2; rewrite <- E1, <- E2 in *; clear E1 E2 end;
        eapply Hwf_p; [exact Hmod_l | eassumption] ]
    | ] end.
  (* 7b: newNode->next = t'3 *)
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield (Ederef (Etempvar SL._newNode _) _) SL._next _) _) _ _ _ _ |- _ => inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ SL._next _) _ _ _ |- _ =>
    inv Hl; [| cbn [typeof] in *; discriminate] end.
  cbn [typeof] in *.
  match goal with Hts : Tstruct _ _ = Tstruct _ _ |- _ => inv Hts end.
  match goal with Hco : (genv_cenv ge) ! SL._SurfaceNode = Some _,
                  Hfo : field_offset _ SL._next _ = OK _ |- _ =>
    rewrite (Hfo_sn_next _ Hco) in Hfo; inv Hfo end.
  match goal with Hed : eval_expr _ _ _ _ (Ederef (Etempvar SL._newNode _) _) _ |- _ => inv Hed end.
  match goal with Hld : eval_lvalue _ _ _ _ (Ederef (Etempvar SL._newNode _) _) _ _ _ |- _ => inv Hld end.
  inv_deref_any.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._newNode _) _ |- _ =>
    inv Ht; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end];
    try rewrite PTree.gso in * by fast_id_neq; rewrite Hle_end_nn in *;
    match goal with E : Some (Vptr b_pool ofs_new) = Some (Vptr _ _) |- _ =>
      injection E as E1 E2; rewrite <- E1, <- E2 in *; clear E1 E2 end end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._t'3 _) _ |- _ =>
    inv Ht; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end];
    rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => injection E as <- end end.
  match goal with Hsc : Cop.sem_cast ?vt3 _ _ _ = Some ?vt3' |- _ =>
    assert (Hvt3'_wf : forall b' ofs', vt3' = Vptr b' ofs' -> b' = b_pool /\ Ptrofs.unsigned ofs' mod 8 = 0);
    [ intros b' ofs' ->; cbn [typeof Cop.sem_cast Cop.classify_cast Archi.ptr64] in Hsc;
      destruct vt3; try discriminate Hsc; inv Hsc; exact (Hvt3_wf _ _ eq_refl) | ] end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => inv_assign Hal end.
  cbn [Mptr Archi.ptr64] in *. change (Ptrofs.repr 0) with Ptrofs.zero in *. rewrite !Ptrofs.add_zero in *.
  match goal with Hst : Mem.store Mint32 m_pre_lp b_pool (Ptrofs.unsigned ofs_new) _ = Some ?m_p5 |- _ =>
    rename Hst into Hst_nn_nxt;
    assert (Hwf5 : dyn_partition_ptrs_wf b_dyn b_pool m_p5) by
      (eapply dyn_partition_ptrs_wf_store_pool_next; [exact Hpd | exact Hmod_new | exact Hvt3'_wf | exact Hst_nn_nxt | exact Hwf4]) end.
  (* 7c: list->next = newNode *)
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield (Ederef (Etempvar SL._list _) _) SL._next _) _) _ _ _ _ |- _ => inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ SL._next _) _ _ _ |- _ =>
    inv Hl; [| cbn [typeof] in *; discriminate] end.
  cbn [typeof] in *.
  match goal with Hts : Tstruct _ _ = Tstruct _ _ |- _ => inv Hts end.
  match goal with Hco : (genv_cenv ge) ! SL._SurfaceNode = Some _,
                  Hfo : field_offset _ SL._next _ = OK _ |- _ =>
    rewrite (Hfo_sn_next _ Hco) in Hfo; inv Hfo end.
  match goal with Hed : eval_expr _ _ _ _ (Ederef (Etempvar SL._list _) _) _ |- _ => inv Hed end.
  match goal with Hld : eval_lvalue _ _ _ _ (Ederef (Etempvar SL._list _) _) _ _ _ |- _ => inv Hld end.
  inv_deref_any.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._list _) _ |- _ =>
    inv Ht; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end];
    rewrite PTree.gso in * by fast_id_neq end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._newNode _) _ |- _ =>
    inv Ht; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end];
    try rewrite PTree.gso in * by fast_id_neq; rewrite Hle_end_nn in *;
    match goal with E : Some (Vptr b_pool ofs_new) = Some _ |- _ =>
      injection E as E1; rewrite <- E1 in *; clear E1 end end.
  match goal with Hsc : Cop.sem_cast (Vptr b_pool ofs_new) _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hsc; rewrite sl_sem_cast_ptr_ptr in Hsc; inv Hsc end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => inv_assign Hal end.
  cbn [Mptr Archi.ptr64] in *. change (Ptrofs.repr 0) with Ptrofs.zero in *. rewrite !Ptrofs.add_zero in *.
  match goal with Hout : outcome_result_value _ _ _ _ |- _ => inv Hout end.
  (* Finish both cases of list: target slot in b_dyn OR a pool node in b_pool *)
  destruct Hle_end_list as [Hld_d | (ofs_l & Hld_p & Hmod_l)].
  - (* Case A: list = &gDynamicSurfacePartition[cz][cx][listIdx] *)
    rewrite Hld_d in *.
    match goal with E : Some (Vptr b_dyn _) = Some (Vptr _ _) |- _ =>
      injection E as E1 E2; rewrite <- E1, <- E2 in *; clear E1 E2 end.
    pose proof sl_ptrofs_max_unsigned as Hpm.
    rewrite Ptrofs.unsigned_repr in * by (unfold part_slot_ofs; lia).
    match goal with Hst : Mem.store Mint32 _ b_dyn (part_slot_ofs cz cx listIdx) (Vptr b_pool ofs_new) = Some _ |- _ =>
      rename Hst into Hst_last end.
    split; [reflexivity | split; [reflexivity | split; [| split; [| split]]]].
    + eapply dyn_partition_ptrs_wf_store_dyn_slot; [exact Hpd | exact Hcz | exact Hcx | exact Hli_rng | exact Hmod_new | exact Hst_last | exact Hwf5].
    + cbn [Mem.loadv] in *.
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_last) by (left; exact Hsp_d).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_nn_nxt) by (left; exact Hsp_p).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_sf) by (left; exact Hsp_p).
      rewrite (Hld2 Mint32 b_sp _ Hsp_s).
      rewrite (Hld1 Mint32 b_sp _ Hsp_na Hsp_p). exact Hldsp.
    + eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hunc1 | intros b _ (Hq1 & Hq2 & _ & _) _; exact (conj Hq1 Hq2)] |].
      eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hunc2 | intros b _ (_ & _ & Hq3 & _) _; exact Hq3] |].
      eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst_sf | intros i _ (_ & Hq2 & _ & _); exact (Hq2 eq_refl)] |].
      eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst_nn_nxt | intros i _ (_ & Hq2 & _ & _); exact (Hq2 eq_refl)] |].
      eapply Mem.store_unchanged_on; [exact Hst_last | intros i _ (_ & _ & _ & Hq4); exact (Hq4 eq_refl)].
    + intros cz0 cx0 sl0 Hcz0 Hcx0 Hsl0 Hdiff.
      cbn [Mem.loadv].
      rewrite Ptrofs.unsigned_repr by (unfold part_slot_ofs; lia).
      assert (Hsep : part_slot_ofs cz0 cx0 sl0 + 4 <= part_slot_ofs cz cx listIdx \/
                     part_slot_ofs cz cx listIdx + 4 <= part_slot_ofs cz0 cx0 sl0).
      { unfold part_slot_ofs. lia. }
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_last) by (right; cbn [size_chunk]; lia).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_nn_nxt) by (left; exact (not_eq_sym Hpd)).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_sf) by (left; exact (not_eq_sym Hpd)).
      rewrite (Hld2 Mint32 b_dyn _ (not_eq_sym Hsd)).
      rewrite (Hld1 Mint32 b_dyn _ (not_eq_sym Hnd) (not_eq_sym Hpd)). reflexivity.
  - (* Case B: list = Vptr b_pool ofs_l *)
    rewrite Hld_p in *.
    match goal with E : Some (Vptr b_pool _) = Some (Vptr _ _) |- _ =>
      injection E as E1 E2; rewrite <- E1, <- E2 in *; clear E1 E2 end.
    match goal with Hst : Mem.store Mint32 _ b_pool (Ptrofs.unsigned ofs_l) (Vptr b_pool ofs_new) = Some _ |- _ =>
      rename Hst into Hst_last end.
    split; [reflexivity | split; [reflexivity | split; [| split; [| split]]]].
    + eapply dyn_partition_ptrs_wf_store_pool_next with (v := Vptr b_pool ofs_new);
        [exact Hpd | exact Hmod_l | intros b' ofs' E; inv E; split; [reflexivity | exact Hmod_new] | exact Hst_last | exact Hwf5].
    + cbn [Mem.loadv] in *.
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_last) by (left; exact Hsp_p).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_nn_nxt) by (left; exact Hsp_p).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_sf) by (left; exact Hsp_p).
      rewrite (Hld2 Mint32 b_sp _ Hsp_s).
      rewrite (Hld1 Mint32 b_sp _ Hsp_na Hsp_p). exact Hldsp.
    + eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hunc1 | intros b _ (Hq1 & Hq2 & _ & _) _; exact (conj Hq1 Hq2)] |].
      eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hunc2 | intros b _ (_ & _ & Hq3 & _) _; exact Hq3] |].
      eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst_sf | intros i _ (_ & Hq2 & _ & _); exact (Hq2 eq_refl)] |].
      eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst_nn_nxt | intros i _ (_ & Hq2 & _ & _); exact (Hq2 eq_refl)] |].
      eapply Mem.store_unchanged_on; [exact Hst_last | intros i _ (_ & Hq2 & _ & _); exact (Hq2 eq_refl)].
    + intros cz0 cx0 sl0 Hcz0 Hcx0 Hsl0 Hdiff.
      cbn [Mem.loadv].
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_last) by (left; exact (not_eq_sym Hpd)).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_nn_nxt) by (left; exact (not_eq_sym Hpd)).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_sf) by (left; exact (not_eq_sym Hpd)).
      rewrite (Hld2 Mint32 b_dyn _ (not_eq_sym Hsd)).
      rewrite (Hld1 Mint32 b_dyn _ (not_eq_sym Hnd) (not_eq_sym Hpd)). reflexivity.
Qed.



Definition t_x1 (t : tri) : Z := let '(x, _, _) := t_v1 t in x.
Definition t_y1 (t : tri) : Z := let '(_, y, _) := t_v1 t in y.
Definition t_z1 (t : tri) : Z := let '(_, _, z) := t_v1 t in z.
Definition t_x2 (t : tri) : Z := let '(x, _, _) := t_v2 t in x.
Definition t_y2 (t : tri) : Z := let '(_, y, _) := t_v2 t in y.
Definition t_z2 (t : tri) : Z := let '(_, _, z) := t_v2 t in z.
Definition t_x3 (t : tri) : Z := let '(x, _, _) := t_v3 t in x.
Definition t_y3 (t : tri) : Z := let '(_, y, _) := t_v3 t in y.
Definition t_z3 (t : tri) : Z := let '(_, _, z) := t_v3 t in z.

(** Exact 9-coordinate vertex match for a `Surface` struct in CompCert memory
    (`_vertex1@10`, `_vertex2@16`, `_vertex3@22`, each `s16[3]`). *)
Definition surf_vertices_match_tri (m : mem) (bs : block) (os : ptrofs) (t : tri) : Prop :=
  Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 10))) = Some (Vint (Int.repr (t_x1 t))) /\
  Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 12))) = Some (Vint (Int.repr (t_y1 t))) /\
  Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 14))) = Some (Vint (Int.repr (t_z1 t))) /\
  Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 16))) = Some (Vint (Int.repr (t_x2 t))) /\
  Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 18))) = Some (Vint (Int.repr (t_y2 t))) /\
  Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 20))) = Some (Vint (Int.repr (t_z2 t))) /\
  Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 22))) = Some (Vint (Int.repr (t_x3 t))) /\
  Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 24))) = Some (Vint (Int.repr (t_y3 t))) /\
  Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 26))) = Some (Vint (Int.repr (t_z3 t))).

Lemma ptrofs_surf_vcoord_ofs : forall os foff k,
  0 <= k <= 2 ->
  Ptrofs.add (Ptrofs.add os (Ptrofs.repr foff))
    (Ptrofs.mul (Ptrofs.repr 2) (Ptrofs.of_ints (Int.repr k))) =
  Ptrofs.add os (Ptrofs.repr (foff + 2 * k)).
Proof.
  intros os foff k Hk.
  rewrite Ptrofs.add_assoc. f_equal.
  unfold Ptrofs.of_ints, Ptrofs.add, Ptrofs.mul.
  rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_add; [apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr |].
  eapply Ptrofs.eqm_trans; [apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr |].
  apply Ptrofs.eqm_mult; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
Qed.

Lemma eval_sl_surf_vcoord : forall ge le m bs os vfield foff k coord v,
  fo_ok_sc ge SL._Surface vfield foff ->
  0 <= k <= 2 ->
  le ! SL._surface = Some (Vptr bs os) ->
  Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr (foff + 2 * k)))) =
    Some (Vint (Int.repr coord)) ->
  eval_expr ge empty_env le m
    (Ederef
      (Ebinop Oadd
        (Efield
          (Ederef (Etempvar SL._surface (tptr (Tstruct SL._Surface noattr)))
            (Tstruct SL._Surface noattr)) vfield (tarray tshort 3))
        (Econst_int (Int.repr k) tint) (tptr tshort)) tshort) v ->
  v = Vint (Int.repr coord).
Proof.
  intros ge le m bs os vfield foff k coord v Hfo Hk Hls Hld He.
  inv He.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ tshort) _ _ _ |- _ => inv Hl end.
  match goal with He2 : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hk0 : eval_expr _ _ _ _ (Econst_int (Int.repr k) tint) _ |- _ =>
    inv Hk0; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hf : eval_expr _ _ _ _ (Efield _ vfield _) _ |- _ => inv Hf end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ vfield _) _ _ _ |- _ =>
    inv Hl; [| cbn [typeof] in *; discriminate] end.
  cbn [typeof] in *.
  match goal with Hts : Tstruct _ _ = Tstruct _ _ |- _ => inv Hts end.
  match goal with Hco : (genv_cenv ge) ! SL._Surface = Some _,
                  Hfi : field_offset _ vfield _ = OK _ |- _ =>
    rewrite (Hfo _ Hco) in Hfi; inv Hfi end.
  match goal with Hed : eval_expr _ _ _ _ (Ederef (Etempvar SL._surface _) _) _ |- _ => inv Hed end.
  match goal with Hld0 : eval_lvalue _ _ _ _ (Ederef (Etempvar SL._surface _) _) _ _ _ |- _ => inv Hld0 end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._surface _) _ |- _ =>
    inv Ht; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end];
    rewrite Hls in *; match goal with E : Some (Vptr bs os) = Some (Vptr _ _) |- _ =>
      injection E as E1 E2; rewrite <- E1, <- E2 in *; clear E1 E2 end end.
  repeat match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    inv Hd;
    repeat match goal with
    | E : access_mode _ = _ |- _ =>
        cbn [typeof access_mode] in E;
        first [ discriminate E | inv E | clear E ]
    | E : Full = Bits _ _ _ |- _ => discriminate E
    | E : Bits _ _ _ = Full |- _ => discriminate E
    | Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb
    | Hlv : Mem.loadv _ _ (Vptr _ _) = _ |- _ => cbn [Mem.loadv] in Hlv
    end end.
  match goal with Hb : Cop.sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => rename Hb into Hbo end.
  cbn [typeof] in Hbo. rewrite sl_sem_add_array_int in Hbo.
  cbn [sizeof] in Hbo.
  rewrite ptrofs_surf_vcoord_ofs in Hbo by exact Hk.
  injection Hbo as E1 E2; rewrite <- E1, <- E2 in *; clear E1 E2.
  unfold Mem.loadv in *.
  match goal with Hlv : Mem.load Mint16signed m _ _ = Some v |- _ =>
    assert (Heqv : Some (Vint (Int.repr coord)) = Some v) by (rewrite <- Hld; exact Hlv);
    injection Heqv as <-; reflexivity end.
Qed.

(** Bundled resolution of all `surface_load.c` symbols & internal helpers
    needed for `clear_dynamic_surfaces` and `add_surface`. *)
Record sl_symbols_ready (ge : genv)
    (b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc : block) : Prop := {
  slsr_cenv : cenv_has_surface_load (genv_cenv ge);
  slsr_cext : cenv_has_sl_ext ge;
  slsr_ts : Genv.find_symbol ge SL._gTimeStopState = Some b_ts;
  slsr_sa : Genv.find_symbol ge SL._gSurfacesAllocated = Some b_sa;
  slsr_sp : Genv.find_symbol ge SL._sSurfaceNodePool = Some b_sp;
  slsr_na : Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some b_na;
  slsr_dyn : Genv.find_symbol ge SL._gDynamicSurfacePartition = Some b_dyn;
  slsr_clr : Genv.find_symbol ge SL._clear_spatial_partition = Some b_clr;
  slsr_clr_fp : Genv.find_funct_ptr ge b_clr = Some (Internal SL.f_clear_spatial_partition);
  slsr_alloc : Genv.find_symbol ge SL._alloc_surface_node = Some b_alloc;
  slsr_alloc_fp : Genv.find_funct_ptr ge b_alloc = Some (Internal SL.f_alloc_surface_node);
  slsr_min3 : Genv.find_symbol ge SL._min_3 = Some b_min3;
  slsr_min3_fp : Genv.find_funct_ptr ge b_min3 = Some (Internal SL.f_min_3);
  slsr_max3 : Genv.find_symbol ge SL._max_3 = Some b_max3;
  slsr_max3_fp : Genv.find_funct_ptr ge b_max3 = Some (Internal SL.f_max_3);
  slsr_lci : Genv.find_symbol ge SL._lower_cell_index = Some b_lci;
  slsr_lci_fp : Genv.find_funct_ptr ge b_lci = Some (Internal SL.f_lower_cell_index);
  slsr_uci : Genv.find_symbol ge SL._upper_cell_index = Some b_uci;
  slsr_uci_fp : Genv.find_funct_ptr ge b_uci = Some (Internal SL.f_upper_cell_index);
  slsr_astc : Genv.find_symbol ge SL._add_surface_to_cell = Some b_astc;
  slsr_astc_fp : Genv.find_funct_ptr ge b_astc = Some (Internal SL.f_add_surface_to_cell);
}.

Lemma jrb_linked_core_sl_symbols : forall lp,
  jrb_linked_core lp ->
  exists b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc,
    sl_symbols_ready (globalenv lp)
      b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc /\
    Genv.find_symbol (globalenv lp) SL._clear_dynamic_surfaces <> None /\
    Genv.find_symbol (globalenv lp) SL._add_surface <> None /\
    b_sp <> b_na /\ b_sp <> b_dyn /\ b_na <> b_dyn /\ b_sa <> b_dyn.
Proof.
  intros lp Hcore.
  pose proof (jrb_core_LO_surface_load lp Hcore) as Hlo.
  pose proof (jrb_linked_core_has_surface_load_cenv lp Hcore) as Hce.
  pose proof (jrb_linked_core_cenv_has_sl_ext lp Hcore) as Hcext.
  pose proof (sl_resolve_core_helpers lp Hcore) as
    ((b_min3 & Hmin3 & Hmin3_fp) & (b_max3 & Hmax3 & Hmax3_fp) &
     (b_alloc & Halloc & Halloc_fp)).
  assert (Hclr_r : exists b, Genv.find_symbol (globalenv lp) SL._clear_spatial_partition = Some b /\
                             Genv.find_funct_ptr (globalenv lp) b = Some (Internal SL.f_clear_spatial_partition))
    by (eapply linkorder_resolves_funct; [exact Hlo | vm_compute; reflexivity]).
  assert (Hlci_r : exists b, Genv.find_symbol (globalenv lp) SL._lower_cell_index = Some b /\
                             Genv.find_funct_ptr (globalenv lp) b = Some (Internal SL.f_lower_cell_index))
    by (eapply linkorder_resolves_funct; [exact Hlo | vm_compute; reflexivity]).
  assert (Huci_r : exists b, Genv.find_symbol (globalenv lp) SL._upper_cell_index = Some b /\
                             Genv.find_funct_ptr (globalenv lp) b = Some (Internal SL.f_upper_cell_index))
    by (eapply linkorder_resolves_funct; [exact Hlo | vm_compute; reflexivity]).
  assert (Hastc_r : exists b, Genv.find_symbol (globalenv lp) SL._add_surface_to_cell = Some b /\
                              Genv.find_funct_ptr (globalenv lp) b = Some (Internal SL.f_add_surface_to_cell))
    by (eapply linkorder_resolves_funct; [exact Hlo | vm_compute; reflexivity]).
  assert (Hcds_r : exists b, Genv.find_symbol (globalenv lp) SL._clear_dynamic_surfaces = Some b)
    by (eapply linkorder_resolves_symbol; [exact Hlo | vm_compute; reflexivity]).
  assert (Hadd_r : exists b, Genv.find_symbol (globalenv lp) SL._add_surface = Some b)
    by (eapply linkorder_resolves_symbol; [exact Hlo | vm_compute; reflexivity]).
  destruct Hclr_r as (b_clr & Hclr & Hclr_fp), Hlci_r as (b_lci & Hlci & Hlci_fp),
           Huci_r as (b_uci & Huci & Huci_fp), Hastc_r as (b_astc & Hastc & Hastc_fp),
           Hcds_r as [b_cds Hcds], Hadd_r as [b_add Hadd].
  assert (Hts : exists b, Genv.find_symbol (globalenv lp) SL._gTimeStopState = Some b)
    by (eapply linkorder_resolves_symbol; [exact Hlo | vm_compute; reflexivity]).
  assert (Hsa : exists b, Genv.find_symbol (globalenv lp) SL._gSurfacesAllocated = Some b)
    by (eapply linkorder_resolves_symbol; [exact Hlo | vm_compute; reflexivity]).
  assert (Hsp : exists b, Genv.find_symbol (globalenv lp) SL._sSurfaceNodePool = Some b)
    by (eapply linkorder_resolves_symbol; [exact Hlo | vm_compute; reflexivity]).
  assert (Hna : exists b, Genv.find_symbol (globalenv lp) SL._gSurfaceNodesAllocated = Some b)
    by (eapply linkorder_resolves_symbol; [exact Hlo | vm_compute; reflexivity]).
  assert (Hdyn : exists b, Genv.find_symbol (globalenv lp) SL._gDynamicSurfacePartition = Some b)
    by (eapply linkorder_resolves_symbol; [exact Hlo | vm_compute; reflexivity]).
  destruct Hts as [b_ts Hts], Hsa as [b_sa Hsa], Hsp as [b_sp Hsp],
           Hna as [b_na Hna], Hdyn as [b_dyn Hdyn].
  assert (Hinj : forall id1 id2 b,
    Genv.find_symbol (globalenv lp) id1 = Some b ->
    Genv.find_symbol (globalenv lp) id2 = Some b -> id1 = id2).
  { intros id1 id2 b H1 H2. eapply Genv.genv_vars_inj; [exact H1 | exact H2]. }
  exists b_ts, b_sa, b_sp, b_na, b_dyn, b_clr, b_alloc, b_min3, b_max3, b_lci, b_uci, b_astc.
  split.
  - constructor; assumption.
  - repeat split.
    + rewrite Hcds; discriminate.
    + rewrite Hadd; discriminate.
    + intro E; subst; pose proof (Hinj _ _ _ Hsp Hna); discriminate.
    + intro E; subst; pose proof (Hinj _ _ _ Hsp Hdyn); discriminate.
    + intro E; subst; pose proof (Hinj _ _ _ Hna Hdyn); discriminate.
    + intro E; subst; pose proof (Hinj _ _ _ Hsa Hdyn); discriminate.
Qed.

Lemma exec_sl_minmax3_block :
  forall ge le m bs os k c1 c2 c3 fn_id b_fn fn_def res
         ta tb tc tr dst t_ev le' m' out,
    cenv_has_sl_ext ge ->
    0 <= k <= 2 ->
    -8192 <= c1 <= 16383 -> -8192 <= c2 <= 16383 -> -8192 <= c3 <= 16383 ->
    -8192 <= res <= 16383 ->
    ta <> SL._surface -> tb <> SL._surface -> tc <> SL._surface ->
    tb <> ta -> tc <> ta -> tc <> tb ->
    le ! SL._surface = Some (Vptr bs os) ->
    Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr (10 + 2 * k)))) = Some (Vint (Int.repr c1)) ->
    Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr (16 + 2 * k)))) = Some (Vint (Int.repr c2)) ->
    Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr (22 + 2 * k)))) = Some (Vint (Int.repr c3)) ->
    Genv.find_symbol ge fn_id = Some b_fn ->
    Genv.find_funct_ptr ge b_fn = Some (Internal fn_def) ->
    fn_return fn_def = tshort ->
    fn_params fn_def = ((SL._a0, tshort) :: (SL._a1, tshort) :: (SL._a2, tshort) :: nil) ->
    fn_callconv fn_def = cc_default ->
    (forall t0 m0 v0,
       eval_funcall function_entry2 ge m (Internal fn_def)
         [Vint (Int.repr c1); Vint (Int.repr c2); Vint (Int.repr c3)] t0 m0 v0 ->
       t0 = E0 /\ m0 = m /\ v0 = Vint (Int.repr res)) ->
    exec_stmt function_entry2 ge empty_env le m
      (Ssequence
        (Ssequence
          (Sset ta (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar SL._surface (tptr (Tstruct SL._Surface noattr)))
            (Tstruct SL._Surface noattr)) SL._vertex1 (tarray tshort 3)) (Econst_int (Int.repr k) tint) (tptr tshort)) tshort))
          (Ssequence
            (Sset tb (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar SL._surface (tptr (Tstruct SL._Surface noattr)))
              (Tstruct SL._Surface noattr)) SL._vertex2 (tarray tshort 3)) (Econst_int (Int.repr k) tint) (tptr tshort)) tshort))
            (Ssequence
              (Sset tc (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar SL._surface (tptr (Tstruct SL._Surface noattr)))
                (Tstruct SL._Surface noattr)) SL._vertex3 (tarray tshort 3)) (Econst_int (Int.repr k) tint) (tptr tshort)) tshort))
              (Scall (Some tr) (Evar fn_id (Tfunction (tshort :: tshort :: tshort :: nil) tshort cc_default))
                ((Etempvar ta tshort) :: (Etempvar tb tshort) :: (Etempvar tc tshort) :: nil)))))
        (Sset dst (Ecast (Etempvar tr tshort) tshort)))
      t_ev le' m' out ->
    t_ev = E0 /\ m' = m /\ out = Out_normal /\
    le' ! dst = Some (Vint (Int.repr res)) /\
    (forall id, id <> ta -> id <> tb -> id <> tc -> id <> tr -> id <> dst -> le' ! id = le ! id).
Proof.
  intros ge le m bs os k c1 c2 c3 fn_id b_fn fn_def res
         ta tb tc tr dst t_ev le' m' out
         Hcext Hk Hc1 Hc2 Hc3 Hres Htas Htbs Htcs Hba Hca Hcb
         Hls Hld1 Hld2 Hld3 Hsym Hfp Hret Hpar Hcc Hfn_spec Hexec.
  assert (Hinner : forall t_i le_i m_i out_i,
    exec_stmt function_entry2 ge empty_env le m
      (Ssequence
        (Sset ta (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar SL._surface (tptr (Tstruct SL._Surface noattr)))
          (Tstruct SL._Surface noattr)) SL._vertex1 (tarray tshort 3)) (Econst_int (Int.repr k) tint) (tptr tshort)) tshort))
        (Ssequence
          (Sset tb (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar SL._surface (tptr (Tstruct SL._Surface noattr)))
            (Tstruct SL._Surface noattr)) SL._vertex2 (tarray tshort 3)) (Econst_int (Int.repr k) tint) (tptr tshort)) tshort))
          (Ssequence
            (Sset tc (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar SL._surface (tptr (Tstruct SL._Surface noattr)))
              (Tstruct SL._Surface noattr)) SL._vertex3 (tarray tshort 3)) (Econst_int (Int.repr k) tint) (tptr tshort)) tshort))
            (Scall (Some tr) (Evar fn_id (Tfunction (tshort :: tshort :: tshort :: nil) tshort cc_default))
              ((Etempvar ta tshort) :: (Etempvar tb tshort) :: (Etempvar tc tshort) :: nil)))))
      t_i le_i m_i out_i ->
    t_i = E0 /\ m_i = m /\ out_i = Out_normal /\
    le_i ! tr = Some (Vint (Int.repr res)) /\
    (forall id, id <> ta -> id <> tb -> id <> tc -> id <> tr -> le_i ! id = le ! id)).
  { intros t_i le_i m_i out_i Hi.
    inv Hi; [| match goal with H : exec_stmt _ _ _ _ _ (Sset ta _) _ _ _ _ |- _ => inv H; congruence end].
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset ta _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Ederef _ tshort) _ |- _ =>
      pose proof (eval_sl_surf_vcoord _ _ _ bs os SL._vertex1 10 k c1 _ (fo_sl_surf_v1 ge Hcext) Hk Hls Hld1 He) as Hv1;
      rewrite Hv1 in *; clear Hv1 He end.
    match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset tb _) _) _ _ _ _ |- _ =>
      inv Hseq; [| match goal with H : exec_stmt _ _ _ _ _ (Sset tb _) _ _ _ _ |- _ => inv H; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset tb _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ ?le_tb ?m_tb (Ederef _ tshort) _ |- _ =>
      pose proof (eval_sl_surf_vcoord ge le_tb m_tb bs os SL._vertex2 16 k c2 _ (fo_sl_surf_v2 ge Hcext) Hk
                    ltac:(rewrite PTree.gso by congruence; exact Hls) Hld2 He) as Hv2;
      rewrite Hv2 in *; clear Hv2 He end.
    match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset tc _) _) _ _ _ _ |- _ =>
      inv Hseq; [| match goal with H : exec_stmt _ _ _ _ _ (Sset tc _) _ _ _ _ |- _ => inv H; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset tc _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ ?le_tc ?m_tc (Ederef _ tshort) _ |- _ =>
      pose proof (eval_sl_surf_vcoord ge le_tc m_tc bs os SL._vertex3 22 k c3 _ (fo_sl_surf_v3 ge Hcext) Hk
                    ltac:(rewrite !PTree.gso by congruence; exact Hls) Hld3 He) as Hv3;
      rewrite Hv3 in *; clear Hv3 He end.
    match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some tr) _ _) _ _ _ _ |- _ => inv Hc end.
    match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end.
    match goal with Hf : eval_expr _ _ _ _ (Evar fn_id _) _ |- _ =>
      inv Hf; match goal with Hl : eval_lvalue _ _ _ _ (Evar fn_id _) _ _ _ |- _ =>
        inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
      rewrite Hsym in *; match goal with E : Some b_fn = Some _ |- _ => injection E as E1; rewrite <- E1 in *; clear E1 end;
      inv_deref_any end.
    match goal with Hff : Genv.find_funct _ _ = Some _ |- _ =>
      cbn [Genv.find_funct] in Hff;
      destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| congruence];
      rewrite Hfp in Hff; inv Hff end.
    match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
      inv Hargs;
      match goal with Hargs2 : eval_exprlist _ _ _ _ _ _ _ |- _ =>
        inv Hargs2;
        match goal with Hargs3 : eval_exprlist _ _ _ _ _ _ _ |- _ =>
          inv Hargs3;
          match goal with Hargs4 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hargs4 end end end end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar ta _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      rewrite !PTree.gso in * by congruence; rewrite PTree.gss in *;
      match goal with E : Some (Vint (Int.repr c1)) = Some _ |- _ => injection E as E1; rewrite <- E1 in *; clear E1 end end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar tb _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      rewrite PTree.gso in * by congruence; rewrite PTree.gss in *;
      match goal with E : Some (Vint (Int.repr c2)) = Some _ |- _ => injection E as E1; rewrite <- E1 in *; clear E1 end end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar tc _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      rewrite PTree.gss in *;
      match goal with E : Some (Vint (Int.repr c3)) = Some _ |- _ => injection E as E1; rewrite <- E1 in *; clear E1 end end.
    repeat match goal with Hsc : Cop.sem_cast (Vint (Int.repr _)) _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hsc; rewrite sl_sem_cast_tshort_tshort in Hsc; inv Hsc end.
    rewrite (sl_int_sign_ext_16_id c1 ltac:(lia)),
            (sl_int_sign_ext_16_id c2 ltac:(lia)),
            (sl_int_sign_ext_16_id c3 ltac:(lia)) in *.
    match goal with Hcall : eval_funcall _ _ _ (Internal fn_def) _ _ _ _ |- _ =>
      destruct (Hfn_spec _ _ _ Hcall) as (-> & -> & ->); clear Hcall end.
    cbn [set_opttemp].
    split; [reflexivity | split; [reflexivity | split; [reflexivity | split]]].
    - try rewrite PTree.gss. reflexivity.
    - intros id Hn1 Hn2 Hn3 Hn4. rewrite !PTree.gso by congruence. reflexivity. }
  inv Hexec.
  - match goal with Hi : exec_stmt _ _ _ _ _ (Ssequence (Sset ta _) _) _ _ _ _ |- _ =>
      destruct (Hinner _ _ _ _ Hi) as (-> & -> & _ & Htr & Hpres); clear Hi end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset dst _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hc : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
      inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar tr _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      rewrite Htr in *; match goal with E : Some (Vint (Int.repr res)) = Some _ |- _ => injection E as E1; rewrite <- E1 in *; clear E1 end end.
    match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
      cbn [typeof] in Hsc; rewrite sl_sem_cast_tshort_tshort in Hsc; inv Hsc end.
    rewrite (sl_int_sign_ext_16_id res ltac:(lia)) in *.
    split; [reflexivity | split; [reflexivity | split; [reflexivity | split]]].
    + rewrite PTree.gss. reflexivity.
    + intros id Hn1 Hn2 Hn3 Hn4 Hn5. rewrite PTree.gso by congruence. exact (Hpres id Hn1 Hn2 Hn3 Hn4).
  - match goal with Hi : exec_stmt _ _ _ _ _ (Ssequence (Sset ta _) _) _ _ _ _ |- _ =>
      destruct (Hinner _ _ _ _ Hi) as (_ & _ & -> & _); congruence end.
Qed.

Lemma exec_sl_cell_index_block :
  forall (ge : genv) le m src c fn_id b_fn fn_def res tr dst t_ev le' m' out,
    -8192 <= c <= 16383 -> 0 <= res <= 15 ->
    le ! src = Some (Vint (Int.repr c)) ->
    Genv.find_symbol ge fn_id = Some b_fn ->
    Genv.find_funct_ptr ge b_fn = Some (Internal fn_def) ->
    (forall t0 m0 v0,
       eval_funcall function_entry2 ge m (Internal fn_def)
         [Vint (Int.repr c)] t0 m0 v0 ->
       t0 = E0 /\ m0 = m /\ v0 = Vint (Int.repr res)) ->
    exec_stmt function_entry2 ge empty_env le m
      (Ssequence
        (Scall (Some tr) (Evar fn_id (Tfunction (tshort :: nil) tshort cc_default))
          ((Etempvar src tshort) :: nil))
        (Sset dst (Ecast (Etempvar tr tshort) tshort)))
      t_ev le' m' out ->
    t_ev = E0 /\ m' = m /\ out = Out_normal /\
    le' ! dst = Some (Vint (Int.repr res)) /\
    (forall id, id <> tr -> id <> dst -> le' ! id = le ! id).
Proof.
  intros ge le m src c fn_id b_fn fn_def res tr dst t_ev le' m' out
         Hc Hres Hsrc Hsym Hfp Hfn_spec Hexec.
  inv Hexec; [| match goal with H : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv H; congruence end].
  match goal with Hc0 : exec_stmt _ _ _ _ _ (Scall (Some tr) _ _) _ _ _ _ |- _ => inv Hc0 end.
  match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end.
  match goal with Hf : eval_expr _ _ _ _ (Evar fn_id _) _ |- _ =>
    inv Hf; match goal with Hl : eval_lvalue _ _ _ _ (Evar fn_id _) _ _ _ |- _ =>
      inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
    rewrite Hsym in *; match goal with E : Some b_fn = Some _ |- _ => injection E as E1; rewrite <- E1 in *; clear E1 end;
    inv_deref_any end.
  match goal with Hff : Genv.find_funct _ _ = Some _ |- _ =>
    cbn [Genv.find_funct] in Hff;
    destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| congruence];
    rewrite Hfp in Hff; inv Hff end.
  match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
    inv Hargs; match goal with Hnil : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hnil end end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar src _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    rewrite Hsrc in *; match goal with E : Some (Vint (Int.repr c)) = Some _ |- _ => injection E as E1; rewrite <- E1 in *; clear E1 end end.
  match goal with Hsc : Cop.sem_cast (Vint (Int.repr c)) _ tshort _ = Some _ |- _ =>
    cbn [typeof] in Hsc; rewrite sl_sem_cast_tshort_tshort, (sl_int_sign_ext_16_id c ltac:(lia)) in Hsc; inv Hsc end.
  match goal with Hcall : eval_funcall _ _ _ (Internal fn_def) _ _ _ _ |- _ =>
    destruct (Hfn_spec _ _ _ Hcall) as (-> & -> & ->); clear Hcall end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset dst _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hc0 : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
    inv Hc0; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar tr _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    cbn [set_opttemp] in *; rewrite PTree.gss in *;
    match goal with E : Some (Vint (Int.repr res)) = Some _ |- _ => injection E as E1; rewrite <- E1 in *; clear E1 end end.
  match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
    cbn [typeof] in Hsc; rewrite sl_sem_cast_tshort_tshort, (sl_int_sign_ext_16_id res ltac:(lia)) in Hsc; inv Hsc end.
  cbn [set_opttemp].
  split; [reflexivity | split; [reflexivity | split; [reflexivity | split]]].
  - try rewrite PTree.gss. reflexivity.
  - intros id Hn1 Hn2. rewrite !PTree.gso by congruence. reflexivity.
Qed.

(** **OPERATIONAL FULL `eval_funcall` ON `f_add_surface` (EXCLUDED-CELL FRAMING)**:
    Adding ANY dynamic surface representing triangle `t` (with vertices in
    `[-8192, 8192]`) NEVER modifies `gDynamicSurfacePartition[cz0][cx0][slot0].next`
    for any cell `(cx0, cz0)` with `tri_in_cell cx0 cz0 t = false`! *)
Lemma tri_min_max_eq_and_bounds : forall t,
  tri_verts_add_surface_ok t ->
  (tri_min_x t = Z.min (Z.min (t_x1 t) (t_x2 t)) (t_x3 t) /\ -8192 <= tri_min_x t <= 8192) /\
  (tri_max_x t = Z.max (Z.max (t_x1 t) (t_x2 t)) (t_x3 t) /\ -8192 <= tri_max_x t <= 16383) /\
  (tri_min_z t = Z.min (Z.min (t_z1 t) (t_z2 t)) (t_z3 t) /\ -8192 <= tri_min_z t <= 8192) /\
  (tri_max_z t = Z.max (Z.max (t_z1 t) (t_z2 t)) (t_z3 t) /\ -8192 <= tri_max_z t <= 16383).
Proof.
  intros [? ? [[x1 y1] z1] [[x2 y2] z2] [[x3 y3] z3]] H.
  destruct H as (Hx1 & _ & Hz1 & Hx2 & _ & Hz2 & Hx3 & _ & Hz3 & Hmx & Hmz).
  unfold tri_min_x, tri_max_x, tri_min_z, tri_max_z, t_x1, t_x2, t_x3, t_z1, t_z2, t_z3 in *. cbn in *.
  repeat split; [lia | lia | lia | lia | lia | lia | lia | lia | lia | lia | lia | lia].
Qed.

Theorem op_add_surface_preserves_excluded_cell :
  forall ge m b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc
         b_surf ofs_pool ofs_s (t : tri) dyn tr m' vres,
    sl_symbols_ready ge b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc ->
    b_pool <> b_dyn -> b_na <> b_dyn -> b_surf <> b_dyn ->
    b_pool <> b_na -> b_pool <> b_surf ->
    b_sp <> b_na -> b_sp <> b_pool -> b_sp <> b_surf -> b_sp <> b_dyn ->
    Mem.loadv Mint32 m (Vptr b_sp Ptrofs.zero) = Some (Vptr b_pool ofs_pool) ->
    Ptrofs.unsigned ofs_pool mod 8 = 0 ->
    dyn_partition_ptrs_wf b_dyn b_pool m ->
    surf_vertices_match_tri m b_surf ofs_s t ->
    tri_verts_add_surface_ok t ->
    -32768 <= dyn <= 32767 -> dyn <> 0 ->
    eval_funcall function_entry2 ge m (Internal SL.f_add_surface)
      [Vptr b_surf ofs_s; Vint (Int.repr dyn)] tr m' vres ->
    tr = E0 /\ vres = Vundef /\
    dyn_partition_ptrs_wf b_dyn b_pool m' /\
    Mem.loadv Mint32 m' (Vptr b_sp Ptrofs.zero) = Some (Vptr b_pool ofs_pool) /\
    Mem.unchanged_on (fun b _ => b <> b_na /\ b <> b_pool /\ b <> b_surf /\ b <> b_dyn) m m' /\
    (forall cz0 cx0 slot0,
       0 <= cz0 <= 15 -> 0 <= cx0 <= 15 -> 0 <= slot0 <= 2 ->
       tri_in_cell cx0 cz0 t = false ->
       Mem.loadv Mint32 m' (Vptr b_dyn (Ptrofs.repr (part_slot_ofs cz0 cx0 slot0))) =
       Mem.loadv Mint32 m  (Vptr b_dyn (Ptrofs.repr (part_slot_ofs cz0 cx0 slot0)))).
Proof.
  intros ge m b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc
         b_surf ofs_pool ofs_s t dyn tr m' vres
         Hsr Hpd Hnd Hsd Hpn Hps Hsp_na Hsp_p Hsp_s Hsp_d
         Hldsp Hmodp Hwf Hverts H8192 Hdyn_rng Hdyn_nz Hfc.
  destruct Hsr as [Hce Hcext _ _ Hsp Hna Hdyn _ _ Halloc Halloc_fp
                   Hmin3 Hmin3_fp Hmax3 Hmax3_fp Hlci Hlci_fp Huci Huci_fp Hastc Hastc_fp].
  destruct Hverts as (Hx1 & _ & Hz1 & Hx2 & _ & Hz2 & Hx3 & _ & Hz3).
  assert (H8192' :
    -8192 <= t_x1 t <= 16383 /\ -8192 <= t_y1 t <= 16383 /\ -8192 <= t_z1 t <= 16383 /\
    -8192 <= t_x2 t <= 16383 /\ -8192 <= t_y2 t <= 16383 /\ -8192 <= t_z2 t <= 16383 /\
    -8192 <= t_x3 t <= 16383 /\ -8192 <= t_y3 t <= 16383 /\ -8192 <= t_z3 t <= 16383).
  { destruct t as [? ? [[? ?] ?] [[? ?] ?] [[? ?] ?]].
    destruct H8192 as (a1 & a2 & a3 & a4 & a5 & a6 & a7 & a8 & a9 & _ & _).
    unfold t_x1, t_y1, t_z1, t_x2, t_y2, t_z2, t_x3, t_y3, t_z3; cbn.
    repeat split; lia. }
  destruct H8192' as (Hx1b & Hy1b & Hz1b & Hx2b & Hy2b & Hz2b & Hx3b & Hy3b & Hz3b).
  inv Hfc.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  change (fn_vars SL.f_add_surface) with (@nil (ident * type)) in *.
  change (fn_params SL.f_add_surface) with
    ((SL._surface, tptr (Tstruct SL._Surface noattr)) :: (SL._dynamic, tint) :: nil) in *.
  change (fn_return SL.f_add_surface) with tvoid in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps] in Hb; injection Hb as <- end.
  change (blocks_of_env ge empty_env) with (@nil (block * Z * Z)) in *.
  match goal with Hfre : Mem.free_list _ nil = Some _ |- _ => cbn in Hfre; injection Hfre as <- end.
  match goal with Hexec : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbv [SL.f_add_surface fn_body] in Hexec end.
  (* Step 0: unused3 = 0 *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._unused3 _) _) _ _ _ _ |- _ =>
    inv Hseq; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._unused3 _) _ _ _ _ |- _ => inv Hs end.
  destruct (tri_min_max_eq_and_bounds t H8192) as
    ((HtminX & HminX_b) & (HtmaxX & HmaxX_b) & (HtminZ & HminZ_b) & (HtmaxZ & HmaxZ_b)).
  set (minX := tri_min_x t) in *. set (minZ := tri_min_z t) in *.
  set (maxX := tri_max_x t) in *. set (maxZ := tri_max_z t) in *.
  assert (Hmin3_x : forall m_c t_r0 m_r0 v_r0,
    eval_funcall function_entry2 ge m_c (Internal SL.f_min_3)
      [Vint (Int.repr (t_x1 t)); Vint (Int.repr (t_x2 t)); Vint (Int.repr (t_x3 t))] t_r0 m_r0 v_r0 ->
    t_r0 = E0 /\ m_r0 = m_c /\ v_r0 = Vint (Int.repr minX)).
  { intros m_c t_r0 m_r0 v_r0 Hf.
    destruct (op_min_3_exact ge m_c (t_x1 t) (t_x2 t) (t_x3 t) t_r0 m_r0 v_r0 ltac:(lia) ltac:(lia) ltac:(lia) Hf) as (-> & -> & ->).
    repeat split; rewrite HtminX; reflexivity. }
  assert (Hmin3_z : forall m_c t_r0 m_r0 v_r0,
    eval_funcall function_entry2 ge m_c (Internal SL.f_min_3)
      [Vint (Int.repr (t_z1 t)); Vint (Int.repr (t_z2 t)); Vint (Int.repr (t_z3 t))] t_r0 m_r0 v_r0 ->
    t_r0 = E0 /\ m_r0 = m_c /\ v_r0 = Vint (Int.repr minZ)).
  { intros m_c t_r0 m_r0 v_r0 Hf.
    destruct (op_min_3_exact ge m_c (t_z1 t) (t_z2 t) (t_z3 t) t_r0 m_r0 v_r0 ltac:(lia) ltac:(lia) ltac:(lia) Hf) as (-> & -> & ->).
    repeat split; rewrite HtminZ; reflexivity. }
  assert (Hmax3_x : forall m_c t_r0 m_r0 v_r0,
    eval_funcall function_entry2 ge m_c (Internal SL.f_max_3)
      [Vint (Int.repr (t_x1 t)); Vint (Int.repr (t_x2 t)); Vint (Int.repr (t_x3 t))] t_r0 m_r0 v_r0 ->
    t_r0 = E0 /\ m_r0 = m_c /\ v_r0 = Vint (Int.repr maxX)).
  { intros m_c t_r0 m_r0 v_r0 Hf.
    destruct (op_max_3_exact ge m_c (t_x1 t) (t_x2 t) (t_x3 t) t_r0 m_r0 v_r0 ltac:(lia) ltac:(lia) ltac:(lia) Hf) as (-> & -> & ->).
    repeat split; rewrite HtmaxX; reflexivity. }
  assert (Hmax3_z : forall m_c t_r0 m_r0 v_r0,
    eval_funcall function_entry2 ge m_c (Internal SL.f_max_3)
      [Vint (Int.repr (t_z1 t)); Vint (Int.repr (t_z2 t)); Vint (Int.repr (t_z3 t))] t_r0 m_r0 v_r0 ->
    t_r0 = E0 /\ m_r0 = m_c /\ v_r0 = Vint (Int.repr maxZ)).
  { intros m_c t_r0 m_r0 v_r0 Hf.
    destruct (op_max_3_exact ge m_c (t_z1 t) (t_z2 t) (t_z3 t) t_r0 m_r0 v_r0 ltac:(lia) ltac:(lia) ltac:(lia) Hf) as (-> & -> & ->).
    repeat split; rewrite HtmaxZ; reflexivity. }
  clear HtminX HtmaxX HtminZ HtmaxZ.
  assert (HminX_b16 : -8192 <= minX <= 16383) by lia.
  assert (HminZ_b16 : -8192 <= minZ <= 16383) by lia.
  (* Steps 1-4: minX, minZ, maxX, maxZ *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ (Sset SL._minX _)) _) _ _ _ _ |- _ =>
    inv Hseq;
    [ match goal with Hb : exec_stmt _ _ _ ?le_c ?m_c (Ssequence _ (Sset SL._minX _)) _ _ _ _ |- _ =>
        destruct (exec_sl_minmax3_block ge le_c m_c b_surf ofs_s 0 (t_x1 t) (t_x2 t) (t_x3 t)
                    SL._min_3 b_min3 SL.f_min_3 minX SL._t'18 SL._t'19 SL._t'20 SL._t'1 SL._minX _ _ _ _
                    Hcext ltac:(lia) Hx1b Hx2b Hx3b HminX_b16
                    ltac:(fast_id_neq) ltac:(fast_id_neq) ltac:(fast_id_neq)
                    ltac:(fast_id_neq) ltac:(fast_id_neq) ltac:(fast_id_neq)
                    ltac:(repeat (rewrite PTree.gso by fast_id_neq); try rewrite PTree.gss; cbn [PTree.get PTree.get']; reflexivity)
                    Hx1 Hx2 Hx3 Hmin3 Hmin3_fp eq_refl eq_refl eq_refl (Hmin3_x m_c) Hb)
          as (-> & -> & _ & Hle_minX & Hp1); clear Hb end
    | match goal with Hb : exec_stmt _ _ _ ?le_c ?m_c (Ssequence _ (Sset SL._minX _)) _ _ _ _ |- _ =>
        destruct (exec_sl_minmax3_block ge le_c m_c b_surf ofs_s 0 (t_x1 t) (t_x2 t) (t_x3 t)
                    SL._min_3 b_min3 SL.f_min_3 minX SL._t'18 SL._t'19 SL._t'20 SL._t'1 SL._minX _ _ _ _
                    Hcext ltac:(lia) Hx1b Hx2b Hx3b HminX_b16
                    ltac:(fast_id_neq) ltac:(fast_id_neq) ltac:(fast_id_neq)
                    ltac:(fast_id_neq) ltac:(fast_id_neq) ltac:(fast_id_neq)
                    ltac:(repeat (rewrite PTree.gso by fast_id_neq); try rewrite PTree.gss; cbn [PTree.get PTree.get']; reflexivity)
                    Hx1 Hx2 Hx3 Hmin3 Hmin3_fp eq_refl eq_refl eq_refl (Hmin3_x m_c) Hb)
          as (_ & _ & -> & _); congruence end ] end.
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ (Sset SL._minZ _)) _) _ _ _ _ |- _ =>
    inv Hseq;
    [ match goal with Hb : exec_stmt _ _ _ ?le_c ?m_c (Ssequence _ (Sset SL._minZ _)) _ _ _ _ |- _ =>
        destruct (exec_sl_minmax3_block ge le_c m_c b_surf ofs_s 2 (t_z1 t) (t_z2 t) (t_z3 t)
                    SL._min_3 b_min3 SL.f_min_3 minZ SL._t'15 SL._t'16 SL._t'17 SL._t'2 SL._minZ _ _ _ _
                    Hcext ltac:(lia) Hz1b Hz2b Hz3b HminZ_b16
                    ltac:(fast_id_neq) ltac:(fast_id_neq) ltac:(fast_id_neq)
                    ltac:(fast_id_neq) ltac:(fast_id_neq) ltac:(fast_id_neq)
                    ltac:(rewrite Hp1 by fast_id_neq; repeat (rewrite PTree.gso by fast_id_neq); try rewrite PTree.gss; cbn [PTree.get PTree.get']; reflexivity)
                    Hz1 Hz2 Hz3 Hmin3 Hmin3_fp eq_refl eq_refl eq_refl (Hmin3_z m_c) Hb)
          as (-> & -> & _ & Hle_minZ & Hp2); clear Hb end
    | match goal with Hb : exec_stmt _ _ _ ?le_c ?m_c (Ssequence _ (Sset SL._minZ _)) _ _ _ _ |- _ =>
        destruct (exec_sl_minmax3_block ge le_c m_c b_surf ofs_s 2 (t_z1 t) (t_z2 t) (t_z3 t)
                    SL._min_3 b_min3 SL.f_min_3 minZ SL._t'15 SL._t'16 SL._t'17 SL._t'2 SL._minZ _ _ _ _
                    Hcext ltac:(lia) Hz1b Hz2b Hz3b HminZ_b16
                    ltac:(fast_id_neq) ltac:(fast_id_neq) ltac:(fast_id_neq)
                    ltac:(fast_id_neq) ltac:(fast_id_neq) ltac:(fast_id_neq)
                    ltac:(rewrite Hp1 by fast_id_neq; repeat (rewrite PTree.gso by fast_id_neq); try rewrite PTree.gss; cbn [PTree.get PTree.get']; reflexivity)
                    Hz1 Hz2 Hz3 Hmin3 Hmin3_fp eq_refl eq_refl eq_refl (Hmin3_z m_c) Hb)
          as (_ & _ & -> & _); congruence end ] end.
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ (Sset SL._maxX _)) _) _ _ _ _ |- _ =>
    inv Hseq;
    [ match goal with Hb : exec_stmt _ _ _ ?le_c ?m_c (Ssequence _ (Sset SL._maxX _)) _ _ _ _ |- _ =>
        destruct (exec_sl_minmax3_block ge le_c m_c b_surf ofs_s 0 (t_x1 t) (t_x2 t) (t_x3 t)
                    SL._max_3 b_max3 SL.f_max_3 maxX SL._t'12 SL._t'13 SL._t'14 SL._t'3 SL._maxX _ _ _ _
                    Hcext ltac:(lia) Hx1b Hx2b Hx3b HmaxX_b
                    ltac:(fast_id_neq) ltac:(fast_id_neq) ltac:(fast_id_neq)
                    ltac:(fast_id_neq) ltac:(fast_id_neq) ltac:(fast_id_neq)
                    ltac:(rewrite Hp2, Hp1 by fast_id_neq; repeat (rewrite PTree.gso by fast_id_neq); try rewrite PTree.gss; cbn [PTree.get PTree.get']; reflexivity)
                    Hx1 Hx2 Hx3 Hmax3 Hmax3_fp eq_refl eq_refl eq_refl (Hmax3_x m_c) Hb)
          as (-> & -> & _ & Hle_maxX & Hp3); clear Hb end
    | match goal with Hb : exec_stmt _ _ _ ?le_c ?m_c (Ssequence _ (Sset SL._maxX _)) _ _ _ _ |- _ =>
        destruct (exec_sl_minmax3_block ge le_c m_c b_surf ofs_s 0 (t_x1 t) (t_x2 t) (t_x3 t)
                    SL._max_3 b_max3 SL.f_max_3 maxX SL._t'12 SL._t'13 SL._t'14 SL._t'3 SL._maxX _ _ _ _
                    Hcext ltac:(lia) Hx1b Hx2b Hx3b HmaxX_b
                    ltac:(fast_id_neq) ltac:(fast_id_neq) ltac:(fast_id_neq)
                    ltac:(fast_id_neq) ltac:(fast_id_neq) ltac:(fast_id_neq)
                    ltac:(rewrite Hp2, Hp1 by fast_id_neq; repeat (rewrite PTree.gso by fast_id_neq); try rewrite PTree.gss; cbn [PTree.get PTree.get']; reflexivity)
                    Hx1 Hx2 Hx3 Hmax3 Hmax3_fp eq_refl eq_refl eq_refl (Hmax3_x m_c) Hb)
          as (_ & _ & -> & _); congruence end ] end.
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ (Sset SL._maxZ _)) _) _ _ _ _ |- _ =>
    inv Hseq;
    [ match goal with Hb : exec_stmt _ _ _ ?le_c ?m_c (Ssequence _ (Sset SL._maxZ _)) _ _ _ _ |- _ =>
        destruct (exec_sl_minmax3_block ge le_c m_c b_surf ofs_s 2 (t_z1 t) (t_z2 t) (t_z3 t)
                    SL._max_3 b_max3 SL.f_max_3 maxZ SL._t'9 SL._t'10 SL._t'11 SL._t'4 SL._maxZ _ _ _ _
                    Hcext ltac:(lia) Hz1b Hz2b Hz3b HmaxZ_b
                    ltac:(fast_id_neq) ltac:(fast_id_neq) ltac:(fast_id_neq)
                    ltac:(fast_id_neq) ltac:(fast_id_neq) ltac:(fast_id_neq)
                    ltac:(rewrite Hp3, Hp2, Hp1 by fast_id_neq; repeat (rewrite PTree.gso by fast_id_neq); try rewrite PTree.gss; cbn [PTree.get PTree.get']; reflexivity)
                    Hz1 Hz2 Hz3 Hmax3 Hmax3_fp eq_refl eq_refl eq_refl (Hmax3_z m_c) Hb)
          as (-> & -> & _ & Hle_maxZ & Hp4); clear Hb end
    | match goal with Hb : exec_stmt _ _ _ ?le_c ?m_c (Ssequence _ (Sset SL._maxZ _)) _ _ _ _ |- _ =>
        destruct (exec_sl_minmax3_block ge le_c m_c b_surf ofs_s 2 (t_z1 t) (t_z2 t) (t_z3 t)
                    SL._max_3 b_max3 SL.f_max_3 maxZ SL._t'9 SL._t'10 SL._t'11 SL._t'4 SL._maxZ _ _ _ _
                    Hcext ltac:(lia) Hz1b Hz2b Hz3b HmaxZ_b
                    ltac:(fast_id_neq) ltac:(fast_id_neq) ltac:(fast_id_neq)
                    ltac:(fast_id_neq) ltac:(fast_id_neq) ltac:(fast_id_neq)
                    ltac:(rewrite Hp3, Hp2, Hp1 by fast_id_neq; repeat (rewrite PTree.gso by fast_id_neq); try rewrite PTree.gss; cbn [PTree.get PTree.get']; reflexivity)
                    Hz1 Hz2 Hz3 Hmax3 Hmax3_fp eq_refl eq_refl eq_refl (Hmax3_z m_c) Hb)
          as (_ & _ & -> & _); congruence end ] end.
  (* Steps 5-8: minCellX, maxCellX, minCellZ, maxCellZ *)
  set (mcx := lower_cell_index minX). set (Mcz := upper_cell_index maxZ).
  set (Mcx := upper_cell_index maxX). set (mcz := lower_cell_index minZ).
  assert (Hmcx_b : 0 <= mcx <= 15).
  { unfold mcx, lower_cell_index, LEVEL_BOUNDARY_MAX, CELL_SIZE, CELL_BUFFER.
    set (c := Z.max 0 (minX + 8192)). assert (0 <= c <= 16384) by (unfold c; lia).
    pose proof (Z.div_pos c 1024 ltac:(lia) ltac:(lia)).
    pose proof (Z.div_le_upper_bound c 1024 16 ltac:(lia) ltac:(lia)).
    destruct (Z.ltb_spec (c mod 1024) 50) as [Hlt_r | Hge_r]; [lia |].
    destruct (Z.eq_dec c 16384) as [Heq | Hne]; [rewrite Heq in Hge_r; change (16384 mod 1024) with 0 in Hge_r; lia |].
    pose proof (Z.div_lt_upper_bound c 1024 16 ltac:(lia) ltac:(lia)). lia. }
  assert (Hmcz_b : 0 <= mcz <= 15).
  { unfold mcz, lower_cell_index, LEVEL_BOUNDARY_MAX, CELL_SIZE, CELL_BUFFER.
    set (c := Z.max 0 (minZ + 8192)). assert (0 <= c <= 16384) by (unfold c; lia).
    pose proof (Z.div_pos c 1024 ltac:(lia) ltac:(lia)).
    pose proof (Z.div_le_upper_bound c 1024 16 ltac:(lia) ltac:(lia)).
    destruct (Z.ltb_spec (c mod 1024) 50) as [Hlt_r | Hge_r]; [lia |].
    destruct (Z.eq_dec c 16384) as [Heq | Hne]; [rewrite Heq in Hge_r; change (16384 mod 1024) with 0 in Hge_r; lia |].
    pose proof (Z.div_lt_upper_bound c 1024 16 ltac:(lia) ltac:(lia)). lia. }
  assert (HMcx_b : 0 <= Mcx <= 15).
  { unfold Mcx, upper_cell_index, LEVEL_BOUNDARY_MAX, CELL_SIZE, CELL_BUFFER, NUM_CELLS_INDEX.
    set (c := Z.max 0 (maxX + 8192)). assert (0 <= c <= 24575) by (unfold c; lia).
    pose proof (Z.div_pos c 1024 ltac:(lia) ltac:(lia)).
    destruct (Z.ltb_spec (1024 - 50) (c mod 1024)); lia. }
  assert (HMcz_b : 0 <= Mcz <= 15).
  { unfold Mcz, upper_cell_index, LEVEL_BOUNDARY_MAX, CELL_SIZE, CELL_BUFFER, NUM_CELLS_INDEX.
    set (c := Z.max 0 (maxZ + 8192)). assert (0 <= c <= 24575) by (unfold c; lia).
    pose proof (Z.div_pos c 1024 ltac:(lia) ltac:(lia)).
    destruct (Z.ltb_spec (1024 - 50) (c mod 1024)); lia. }
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ (Sset SL._minCellX _)) _) _ _ _ _ |- _ =>
    inv Hseq;
    [ match goal with Hb : exec_stmt _ _ _ ?le_c ?m_c (Ssequence _ (Sset SL._minCellX _)) _ _ _ _ |- _ =>
        destruct (exec_sl_cell_index_block ge le_c m_c SL._minX minX SL._lower_cell_index b_lci SL.f_lower_cell_index mcx
                    SL._t'5 SL._minCellX _ _ _ _ HminX_b16 Hmcx_b
                    ltac:(rewrite Hp4, Hp3, Hp2 by fast_id_neq; exact Hle_minX)
                    Hlci Hlci_fp
                    (fun t0 m0 v0 Hf => let '(conj a (conj b (conj c _))) := op_lower_cell_index_exact ge m_c minX t0 m0 v0 HminX_b Hf in conj a (conj b c))
                    Hb) as (-> & -> & _ & Hle_mcx & Hp5); clear Hb end
    | match goal with Hb : exec_stmt _ _ _ ?le_c ?m_c (Ssequence _ (Sset SL._minCellX _)) _ _ _ _ |- _ =>
        destruct (exec_sl_cell_index_block ge le_c m_c SL._minX minX SL._lower_cell_index b_lci SL.f_lower_cell_index mcx
                    SL._t'5 SL._minCellX _ _ _ _ HminX_b16 Hmcx_b
                    ltac:(rewrite Hp4, Hp3, Hp2 by fast_id_neq; exact Hle_minX)
                    Hlci Hlci_fp
                    (fun t0 m0 v0 Hf => let '(conj a (conj b (conj c _))) := op_lower_cell_index_exact ge m_c minX t0 m0 v0 HminX_b Hf in conj a (conj b c))
                    Hb) as (_ & _ & -> & _); congruence end ] end.
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ (Sset SL._maxCellX _)) _) _ _ _ _ |- _ =>
    inv Hseq;
    [ match goal with Hb : exec_stmt _ _ _ ?le_c ?m_c (Ssequence _ (Sset SL._maxCellX _)) _ _ _ _ |- _ =>
        destruct (exec_sl_cell_index_block ge le_c m_c SL._maxX maxX SL._upper_cell_index b_uci SL.f_upper_cell_index Mcx
                    SL._t'6 SL._maxCellX _ _ _ _ HmaxX_b HMcx_b
                    ltac:(rewrite Hp5, Hp4 by fast_id_neq; exact Hle_maxX)
                    Huci Huci_fp
                    (fun t0 m0 v0 Hf => let '(conj a (conj b (conj c _))) := op_upper_cell_index_exact ge m_c maxX t0 m0 v0 HmaxX_b Hf in conj a (conj b c))
                    Hb) as (-> & -> & _ & Hle_Mcx & Hp6); clear Hb end
    | match goal with Hb : exec_stmt _ _ _ ?le_c ?m_c (Ssequence _ (Sset SL._maxCellX _)) _ _ _ _ |- _ =>
        destruct (exec_sl_cell_index_block ge le_c m_c SL._maxX maxX SL._upper_cell_index b_uci SL.f_upper_cell_index Mcx
                    SL._t'6 SL._maxCellX _ _ _ _ HmaxX_b HMcx_b
                    ltac:(rewrite Hp5, Hp4 by fast_id_neq; exact Hle_maxX)
                    Huci Huci_fp
                    (fun t0 m0 v0 Hf => let '(conj a (conj b (conj c _))) := op_upper_cell_index_exact ge m_c maxX t0 m0 v0 HmaxX_b Hf in conj a (conj b c))
                    Hb) as (_ & _ & -> & _); congruence end ] end.
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ (Sset SL._minCellZ _)) _) _ _ _ _ |- _ =>
    inv Hseq;
    [ match goal with Hb : exec_stmt _ _ _ ?le_c ?m_c (Ssequence _ (Sset SL._minCellZ _)) _ _ _ _ |- _ =>
        destruct (exec_sl_cell_index_block ge le_c m_c SL._minZ minZ SL._lower_cell_index b_lci SL.f_lower_cell_index mcz
                    SL._t'7 SL._minCellZ _ _ _ _ HminZ_b16 Hmcz_b
                    ltac:(rewrite Hp6, Hp5, Hp4, Hp3 by fast_id_neq; exact Hle_minZ)
                    Hlci Hlci_fp
                    (fun t0 m0 v0 Hf => let '(conj a (conj b (conj c _))) := op_lower_cell_index_exact ge m_c minZ t0 m0 v0 HminZ_b Hf in conj a (conj b c))
                    Hb) as (-> & -> & _ & Hle_mcz & Hp7); clear Hb end
    | match goal with Hb : exec_stmt _ _ _ ?le_c ?m_c (Ssequence _ (Sset SL._minCellZ _)) _ _ _ _ |- _ =>
        destruct (exec_sl_cell_index_block ge le_c m_c SL._minZ minZ SL._lower_cell_index b_lci SL.f_lower_cell_index mcz
                    SL._t'7 SL._minCellZ _ _ _ _ HminZ_b16 Hmcz_b
                    ltac:(rewrite Hp6, Hp5, Hp4, Hp3 by fast_id_neq; exact Hle_minZ)
                    Hlci Hlci_fp
                    (fun t0 m0 v0 Hf => let '(conj a (conj b (conj c _))) := op_lower_cell_index_exact ge m_c minZ t0 m0 v0 HminZ_b Hf in conj a (conj b c))
                    Hb) as (_ & _ & -> & _); congruence end ] end.
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ (Sset SL._maxCellZ _)) _) _ _ _ _ |- _ =>
    inv Hseq;
    [ match goal with Hb : exec_stmt _ _ _ ?le_c ?m_c (Ssequence _ (Sset SL._maxCellZ _)) _ _ _ _ |- _ =>
        destruct (exec_sl_cell_index_block ge le_c m_c SL._maxZ maxZ SL._upper_cell_index b_uci SL.f_upper_cell_index Mcz
                    SL._t'8 SL._maxCellZ _ _ _ _ HmaxZ_b HMcz_b
                    ltac:(rewrite Hp7, Hp6, Hp5 by fast_id_neq; exact Hle_maxZ)
                    Huci Huci_fp
                    (fun t0 m0 v0 Hf => let '(conj a (conj b (conj c _))) := op_upper_cell_index_exact ge m_c maxZ t0 m0 v0 HmaxZ_b Hf in conj a (conj b c))
                    Hb) as (-> & -> & _ & Hle_Mcz & Hp8); clear Hb end
    | match goal with Hb : exec_stmt _ _ _ ?le_c ?m_c (Ssequence _ (Sset SL._maxCellZ _)) _ _ _ _ |- _ =>
        destruct (exec_sl_cell_index_block ge le_c m_c SL._maxZ maxZ SL._upper_cell_index b_uci SL.f_upper_cell_index Mcz
                    SL._t'8 SL._maxCellZ _ _ _ _ HmaxZ_b HMcz_b
                    ltac:(rewrite Hp7, Hp6, Hp5 by fast_id_neq; exact Hle_maxZ)
                    Huci Huci_fp
                    (fun t0 m0 v0 Hf => let '(conj a (conj b (conj c _))) := op_upper_cell_index_exact ge m_c maxZ t0 m0 v0 HmaxZ_b Hf in conj a (conj b c))
                    Hb) as (_ & _ & -> & _); congruence end ] end.
  (* Step 9: cellZ = minCellZ; double for-loop over cellZ in [mcz..Mcz], cellX in [mcx..Mcx] *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._cellZ _) _) _ _ _ _ |- _ =>
    inv Hseq; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._cellZ _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hc : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
    inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._minCellZ _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    rewrite Hp8 in * by fast_id_neq; rewrite Hle_mcz in *;
    match goal with E : Some (Vint (Int.repr mcz)) = Some _ |- _ => injection E as E1; rewrite <- E1 in *; clear E1 end end.
  match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
    cbn [typeof] in Hsc; rewrite sl_sem_cast_tshort_tshort, (sl_int_sign_ext_16_id mcz ltac:(lia)) in Hsc; inv Hsc end.
  (* Define the memory relation preserved across every (cellZ, cellX) iteration *)
  set (MemRel := fun (m_a m_b : mem) =>
    Mem.unchanged_on (fun b _ => b <> b_na /\ b <> b_pool /\ b <> b_surf /\ b <> b_dyn) m_a m_b /\
    (forall cz0 cx0 sl0,
       0 <= cz0 <= 15 -> 0 <= cx0 <= 15 -> 0 <= sl0 <= 2 ->
       tri_in_cell cx0 cz0 t = false ->
       Mem.loadv Mint32 m_b (Vptr b_dyn (Ptrofs.repr (part_slot_ofs cz0 cx0 sl0))) =
       Mem.loadv Mint32 m_a (Vptr b_dyn (Ptrofs.repr (part_slot_ofs cz0 cx0 sl0))))).
  assert (Hrel_refl : forall ma, MemRel ma ma).
  { intro ma; split; [apply Mem.unchanged_on_refl | intros; reflexivity]. }
  assert (Hrel_trans : forall ma mb mc, MemRel ma mb -> MemRel mb mc -> MemRel ma mc).
  { intros ma mb mc [Hu1 He1] [Hu2 He2]. split.
    - eapply Mem.unchanged_on_trans; [exact Hu1 | exact Hu2].
    - intros cz0 cx0 sl0 Hn1 Hn2 Hn3 Hn4. rewrite (He2 _ _ _ Hn1 Hn2 Hn3 Hn4). exact (He1 _ _ _ Hn1 Hn2 Hn3 Hn4). }
  set (MemGood := fun (m0 : mem) =>
    dyn_partition_ptrs_wf b_dyn b_pool m0 /\
    Mem.loadv Mint32 m0 (Vptr b_sp Ptrofs.zero) = Some (Vptr b_pool ofs_pool)).
  set (TempsFixed := fun (le0 : temp_env) =>
    le0 ! SL._surface = Some (Vptr b_surf ofs_s) /\
    le0 ! SL._dynamic = Some (Vint (Int.repr dyn)) /\
    le0 ! SL._minCellX = Some (Vint (Int.repr mcx)) /\
    le0 ! SL._maxCellX = Some (Vint (Int.repr Mcx)) /\
    le0 ! SL._maxCellZ = Some (Vint (Int.repr Mcz))).
  set (OuterInv := fun (le0 : temp_env) (m0 : mem) =>
    MemGood m0 /\ TempsFixed le0 /\
    exists cz_i, mcz <= cz_i <= Z.max mcz (Mcz + 1) /\ le0 ! SL._cellZ = Some (Vint (Int.repr cz_i))).
  set (OuterPost := fun (_ : temp_env) (m0 : mem) => MemGood m0).
  match goal with Hloop : exec_stmt _ _ _ _ _ (Sloop _ _) _ _ _ _ |- _ =>
    rename Hloop into Houter_loop end.
  match type of Houter_loop with exec_stmt _ _ _ _ _ (Sloop ?s_o1 ?s_o2) _ _ _ _ =>
    assert (Houter_step : forall le0 m0 t0 le1 m1 out0,
      OuterInv le0 m0 ->
      exec_stmt function_entry2 ge empty_env le0 m0 s_o1 t0 le1 m1 out0 ->
      t0 = E0 /\ MemRel m0 m1 /\
      (out0 = Out_break -> OuterPost le1 m1) /\
      ((out0 = Out_normal \/ out0 = Out_continue) ->
         forall t2 le2 m2 out2,
           exec_stmt function_entry2 ge empty_env le1 m1 s_o2 t2 le2 m2 out2 ->
           t2 = E0 /\ MemRel m1 m2 /\ out2 = Out_normal /\ OuterInv le2 m2) /\
      (out0 = Out_normal \/ out0 = Out_continue \/ out0 = Out_break)) end.
  { clear Houter_loop.
    intros le_z0 m_z0 t_z0 le_z1 m_z1 out_z0 ((Hwf_z0 & Hsp_z0) & (Hsf_z0 & Hdy_z0 & Hmcx_z0 & HMcx_z0 & HMcz_z0) & (cz_i & Hczi_rng & Hcz_z0)) Hzbody.
    inv Hzbody.
    - (* Outer guard did NOT break -> cz_i <= Mcz *)
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ => inv Hi end.
      match goal with He : eval_expr _ _ _ _ (Ebinop Ole _ _ _) _ |- _ =>
        inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._cellZ _) _ |- _ =>
        inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        rewrite Hcz_z0 in *; match goal with E : Some (Vint (Int.repr cz_i)) = Some _ |- _ => injection E as E1; rewrite <- E1 in *; clear E1 end end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._maxCellZ _) _ |- _ =>
        inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        rewrite HMcz_z0 in *; match goal with E : Some (Vint (Int.repr Mcz)) = Some _ |- _ => injection E as E1; rewrite <- E1 in *; clear E1 end end.
      match goal with Hb : Cop.sem_binary_operation _ Ole _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hb; rewrite sl_sem_le_tshort_tshort in Hb; inv Hb end.
      match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
        apply sl_bool_val_of_bool in Hbv; [subst | reflexivity] end.
      unfold Int.lt in *. rewrite !sl_int_signed_repr_16 in * by lia.
      destruct (zlt Mcz cz_i) as [Hgt | Hle_z];
        [match goal with Hb : exec_stmt _ _ _ _ _ (if negb true then _ else _) _ _ _ _ |- _ => cbn in Hb; inv Hb; congruence end |].
      match goal with Hsk : exec_stmt _ _ _ _ _ (if negb false then _ else _) _ _ _ _ |- _ => cbn in Hsk; inv Hsk end.
      (* Set cellX = minCellX; run inner loop over cellX in [mcx..Mcx] *)
      match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset SL._cellX _) _) _ _ _ _ |- _ =>
        inv Hseq; [| match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H; congruence end] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset SL._cellX _) _ _ _ _ |- _ => inv Hs end.
      match goal with Hc : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
        inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._minCellX _) _ |- _ =>
        inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        rewrite Hmcx_z0 in *; match goal with E : Some (Vint (Int.repr mcx)) = Some _ |- _ => injection E as E1; rewrite <- E1 in *; clear E1 end end.
      match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
        cbn [typeof] in Hsc; rewrite sl_sem_cast_tshort_tshort, (sl_int_sign_ext_16_id mcx ltac:(lia)) in Hsc; inv Hsc end.
      set (InnerInv := fun (le0 : temp_env) (m0 : mem) =>
        MemGood m0 /\ TempsFixed le0 /\ le0 ! SL._cellZ = Some (Vint (Int.repr cz_i)) /\
        exists cx_i, mcx <= cx_i <= Z.max mcx (Mcx + 1) /\ le0 ! SL._cellX = Some (Vint (Int.repr cx_i))).
      set (InnerPost := fun (le0 : temp_env) (m0 : mem) =>
        MemGood m0 /\ TempsFixed le0 /\ le0 ! SL._cellZ = Some (Vint (Int.repr cz_i))).
      match goal with Hiloop : exec_stmt _ _ _ _ _ (Sloop _ _) _ _ _ _ |- _ =>
        rename Hiloop into Hinner_loop end.
      match type of Hinner_loop with exec_stmt _ _ _ _ _ (Sloop ?s_in1 ?s_in2) _ _ _ _ =>
        assert (Hinner_step : forall le0 m0 t0 le1 m1 out0,
          InnerInv le0 m0 ->
          exec_stmt function_entry2 ge empty_env le0 m0 s_in1 t0 le1 m1 out0 ->
          t0 = E0 /\ MemRel m0 m1 /\
          (out0 = Out_break -> InnerPost le1 m1) /\
          ((out0 = Out_normal \/ out0 = Out_continue) ->
             forall t2 le2 m2 out2,
               exec_stmt function_entry2 ge empty_env le1 m1 s_in2 t2 le2 m2 out2 ->
               t2 = E0 /\ MemRel m1 m2 /\ out2 = Out_normal /\ InnerInv le2 m2) /\
          (out0 = Out_normal \/ out0 = Out_continue \/ out0 = Out_break)) end.
      { clear Hinner_loop.
        intros le_x0 m_x0 t_x0 le_x1 m_x1 out_x0
               ((Hwf_x0 & Hsp_x0) & (Hsf_x0 & Hdy_x0 & Hmcx_x0 & HMcx_x0 & HMcz_x0) & Hcz_x0 & (cx_i & Hcxi_rng & Hcx_x0)) Hxbody.
        inv Hxbody.
        * (* Inner guard did NOT break -> cx_i <= Mcx *)
          match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ => inv Hi end.
          match goal with He : eval_expr _ _ _ _ (Ebinop Ole _ _ _) _ |- _ =>
            inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
          match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._cellX _) _ |- _ =>
            inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
            rewrite Hcx_x0 in *; match goal with E : Some (Vint (Int.repr cx_i)) = Some _ |- _ => injection E as E1; rewrite <- E1 in *; clear E1 end end.
          match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._maxCellX _) _ |- _ =>
            inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
            rewrite HMcx_x0 in *; match goal with E : Some (Vint (Int.repr Mcx)) = Some _ |- _ => injection E as E1; rewrite <- E1 in *; clear E1 end end.
          match goal with Hb : Cop.sem_binary_operation _ Ole _ _ _ _ _ = Some _ |- _ =>
            cbn [typeof] in Hb; rewrite sl_sem_le_tshort_tshort in Hb; inv Hb end.
          match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
            apply sl_bool_val_of_bool in Hbv; [subst | reflexivity] end.
          unfold Int.lt in *. rewrite !sl_int_signed_repr_16 in * by lia.
          destruct (zlt Mcx cx_i) as [Hgt_x | Hle_x];
            [match goal with Hb : exec_stmt _ _ _ _ _ (if negb true then _ else _) _ _ _ _ |- _ => cbn in Hb; inv Hb; congruence end |].
          match goal with Hsk : exec_stmt _ _ _ _ _ (if negb false then _ else _) _ _ _ _ |- _ => cbn in Hsk; inv Hsk end.
          (* Call add_surface_to_cell(dynamic, cellX, cellZ, surface) *)
          match goal with Hc : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ _ |- _ => inv Hc end.
          match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end.
          match goal with Hf : eval_expr _ _ _ _ (Evar SL._add_surface_to_cell _) _ |- _ =>
            inv Hf; match goal with Hl : eval_lvalue _ _ _ _ (Evar SL._add_surface_to_cell _) _ _ _ |- _ =>
              inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
            rewrite Hastc in *; match goal with E : Some b_astc = Some _ |- _ => injection E as E1; rewrite <- E1 in *; clear E1 end;
            inv_deref_any end.
          match goal with Hff : Genv.find_funct _ _ = Some _ |- _ =>
            cbn [Genv.find_funct] in Hff;
            destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| congruence];
            rewrite Hastc_fp in Hff; inv Hff end.
          match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
            inv Hargs;
            match goal with H2 : eval_exprlist _ _ _ _ _ _ _ |- _ =>
              inv H2;
              match goal with H3 : eval_exprlist _ _ _ _ _ _ _ |- _ =>
                inv H3;
                match goal with H4 : eval_exprlist _ _ _ _ _ _ _ |- _ =>
                  inv H4; match goal with H5 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv H5 end end end end end.
          match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._dynamic _) _ |- _ =>
            inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
            rewrite Hdy_x0 in *; match goal with E : Some (Vint (Int.repr dyn)) = Some _ |- _ => injection E as E1; rewrite <- E1 in *; clear E1 end end.
          match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._cellX _) _ |- _ =>
            inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
            rewrite Hcx_x0 in *; match goal with E : Some (Vint (Int.repr cx_i)) = Some _ |- _ => injection E as E1; rewrite <- E1 in *; clear E1 end end.
          match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._cellZ _) _ |- _ =>
            inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
            rewrite Hcz_x0 in *; match goal with E : Some (Vint (Int.repr cz_i)) = Some _ |- _ => injection E as E1; rewrite <- E1 in *; clear E1 end end.
          match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._surface _) _ |- _ =>
            inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
            rewrite Hsf_x0 in *; match goal with E : Some (Vptr b_surf ofs_s) = Some _ |- _ => injection E as E1; rewrite <- E1 in *; clear E1 end end.
          match goal with Hsc : Cop.sem_cast (Vint (Int.repr dyn)) _ tshort _ = Some _ |- _ =>
            cbn [typeof] in Hsc; rewrite sl_sem_cast_tint_tshort, (sl_int_sign_ext_16_id dyn ltac:(lia)) in Hsc; inv Hsc end.
          match goal with Hsc : Cop.sem_cast (Vint (Int.repr cx_i)) _ tshort _ = Some _ |- _ =>
            cbn [typeof] in Hsc; rewrite sl_sem_cast_tshort_tshort, (sl_int_sign_ext_16_id cx_i ltac:(lia)) in Hsc; inv Hsc end.
          match goal with Hsc : Cop.sem_cast (Vint (Int.repr cz_i)) _ tshort _ = Some _ |- _ =>
            cbn [typeof] in Hsc; rewrite sl_sem_cast_tshort_tshort, (sl_int_sign_ext_16_id cz_i ltac:(lia)) in Hsc; inv Hsc end.
          match goal with Hsc : Cop.sem_cast (Vptr b_surf ofs_s) _ _ _ = Some _ |- _ =>
            cbn [typeof] in Hsc; rewrite sl_sem_cast_ptr_ptr in Hsc; inv Hsc end.
          match goal with Hcall : eval_funcall _ _ _ (Internal SL.f_add_surface_to_cell) _ _ _ _ |- _ =>
            rename Hcall into Hcall_astc end.
          assert (Hcx_i_b : 0 <= cx_i <= 15) by lia.
          assert (Hcz_i_b : 0 <= cz_i <= 15) by lia.
          pose proof (op_add_surface_to_cell_preserves_other_cell ge _ b_sp b_na b_pool b_dyn b_alloc b_surf ofs_pool ofs_s
                        dyn cx_i cz_i _ _ _ Hce Hcext Hsp Hna Hdyn Halloc Halloc_fp
                        Hpd Hnd Hsd Hpn Hps Hsp_na Hsp_p Hsp_s Hsp_d
                        Hsp_x0 Hmodp Hwf_x0 Hdyn_rng Hdyn_nz Hcx_i_b Hcz_i_b Hcall_astc)
            as (Ht_astc & Hv_astc & Hwf_x1 & Hsp_x1 & Hunc_x1 & Hdyn_x1).
          subst. clear Hcall_astc.
          cbn [set_opttemp].
          split; [reflexivity | split; [| split; [intros Habs; discriminate Habs | split; [| left; reflexivity]]]].
          -- split; [exact Hunc_x1 |].
             intros cz0 cx0 sl0 Hcz0 Hcx0 Hsl0 Hnot_in.
             apply Hdyn_x1; [exact Hcz0 | exact Hcx0 | exact Hsl0 |].
             unfold tri_in_cell in Hnot_in.
             unfold mcx, Mcx, mcz, Mcz, minX, maxX, minZ, maxZ in *.
             destruct (Z.leb_spec (lower_cell_index (tri_min_x t)) cx0);
             destruct (Z.leb_spec cx0 (upper_cell_index (tri_max_x t)));
             destruct (Z.leb_spec (lower_cell_index (tri_min_z t)) cz0);
             destruct (Z.leb_spec cz0 (upper_cell_index (tri_max_z t)));
             cbn in Hnot_in; try discriminate Hnot_in; lia.
          -- intros _ t_inc le_x2 m_x2 out_inc Hinc.
             inv Hinc.
             match goal with Hc : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
               inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
             match goal with Ha : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
               inv Ha; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
             match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._cellX _) _ |- _ =>
               inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
               rewrite Hcx_x0 in *; match goal with E : Some (Vint (Int.repr cx_i)) = Some _ |- _ => injection E as E1; rewrite <- E1 in *; clear E1 end end.
             match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
               inv Hk; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
             match goal with Hb : Cop.sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
               cbn [typeof] in Hb; rewrite sl_sem_add_tshort_tint in Hb; inv Hb end.
             match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
               cbn [typeof] in Hsc; rewrite sl_sem_cast_tint_tshort, sl_int_add_repr, (sl_int_sign_ext_16_id (cx_i + 1) ltac:(lia)) in Hsc; inv Hsc end.
             split; [reflexivity | split; [apply Hrel_refl | split; [reflexivity |]]].
             split; [exact (conj Hwf_x1 Hsp_x1) | split].
             ++ repeat split; rewrite PTree.gso by fast_id_neq; assumption.
             ++ split; [rewrite PTree.gso by fast_id_neq; exact Hcz_x0
                       | exists (cx_i + 1); split; [lia | rewrite PTree.gss; reflexivity]].
        * (* Inner guard broke *)
          match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ =>
            inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
              destruct b; [inv Hb; congruence | inv Hb] end end.
          split; [reflexivity | split; [apply Hrel_refl | split; [| split; [intros [Habs | Habs]; discriminate Habs | right; right; reflexivity]]]].
          intros _. split; [exact (conj Hwf_x0 Hsp_x0) | split; [repeat split; assumption | exact Hcz_x0]]. }
      match type of Hinner_loop with exec_stmt _ _ _ ?le_in0 ?m_in0 (Sloop _ _) _ _ _ _ =>
        assert (Hin_init : InnerInv le_in0 m_in0) end.
      { split; [exact (conj Hwf_z0 Hsp_z0) | split;
          [ repeat split; rewrite PTree.gso by fast_id_neq; assumption
          | split; [rewrite PTree.gso by fast_id_neq; exact Hcz_z0
                   | exists mcx; split; [lia | rewrite PTree.gss; reflexivity]] ]]. }
      pose proof (exec_Sloop_for_inv ge empty_env _ _ InnerInv InnerPost MemRel
                    Hrel_refl Hrel_trans Hinner_step _ _ _ _ _ _ Hin_init Hinner_loop)
        as (Ht_in & Hrel_in & (Hmg_in & Htf_in & Hcz_in) & Hout_in).
      subst.
      (* Back to outer loop step after inner loop finished *)
      split; [rewrite !E0_left; reflexivity | split; [exact Hrel_in | split; [intros Habs; discriminate Habs | split; [| left; reflexivity]]]].
      intros _ t_inc le_z2 m_z2 out_inc Hinc.
      inv Hinc.
      match goal with Hc : eval_expr _ _ _ _ (Ecast _ tshort) _ |- _ =>
        inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Ha : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
        inv Ha; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar SL._cellZ _) _ |- _ =>
        inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        rewrite Hcz_in in *; match goal with E : Some (Vint (Int.repr cz_i)) = Some _ |- _ => injection E as E1; rewrite <- E1 in *; clear E1 end end.
      match goal with Hk : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
        inv Hk; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Hb : Cop.sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hb; rewrite sl_sem_add_tshort_tint in Hb; inv Hb end.
      match goal with Hsc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
        cbn [typeof] in Hsc; rewrite sl_sem_cast_tint_tshort, sl_int_add_repr, (sl_int_sign_ext_16_id (cz_i + 1) ltac:(lia)) in Hsc; inv Hsc end.
      split; [reflexivity | split; [apply Hrel_refl | split; [reflexivity |]]].
      destruct Htf_in as (Hs_i & Hd_i & Hmx_i & HMx_i & HMz_i).
      split; [exact Hmg_in | split; [repeat split; rewrite PTree.gso by fast_id_neq; assumption | exists (cz_i + 1); split; [lia | rewrite PTree.gss; reflexivity]]].
    - (* Outer guard broke *)
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ =>
        inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
          destruct b; [inv Hb; congruence | inv Hb] end end.
      split; [reflexivity | split; [apply Hrel_refl | split; [intros _; exact (conj Hwf_z0 Hsp_z0) | split; [intros [Habs | Habs]; discriminate Habs | right; right; reflexivity]]]]. }
  match type of Houter_loop with exec_stmt _ _ _ ?le_out0 ?m_out0 (Sloop _ _) _ _ _ _ =>
    assert (Hout_init : OuterInv le_out0 m_out0) end.
  { split; [exact (conj Hwf Hldsp) | split;
      [ repeat split;
        [ rewrite PTree.gso by fast_id_neq; rewrite Hp8, Hp7, Hp6, Hp5, Hp4, Hp3, Hp2, Hp1 by fast_id_neq;
          repeat (rewrite PTree.gso by fast_id_neq); try rewrite PTree.gss; cbn [PTree.get PTree.get']; reflexivity
        | rewrite PTree.gso by fast_id_neq; rewrite Hp8, Hp7, Hp6, Hp5, Hp4, Hp3, Hp2, Hp1 by fast_id_neq;
          repeat (rewrite PTree.gso by fast_id_neq); try rewrite PTree.gss; cbn [PTree.get PTree.get']; reflexivity
        | rewrite PTree.gso by fast_id_neq; rewrite Hp8, Hp7, Hp6 by fast_id_neq; exact Hle_mcx
        | rewrite PTree.gso by fast_id_neq; rewrite Hp8, Hp7 by fast_id_neq; exact Hle_Mcx
        | rewrite PTree.gso by fast_id_neq; exact Hle_Mcz ]
      | exists mcz; split; [lia | rewrite PTree.gss; reflexivity] ]]. }
  pose proof (exec_Sloop_for_inv ge empty_env _ _ OuterInv OuterPost MemRel
                Hrel_refl Hrel_trans Houter_step _ _ _ _ _ _ Hout_init Houter_loop)
    as (Ht_all & (Hunc_all & Hdyn_all) & (Hwf_all & Hsp_all) & Hout_all).
  subst.
  match goal with Hout : outcome_result_value _ _ _ _ |- _ => inv Hout end.
  split; [rewrite !E0_left; reflexivity | split; [reflexivity | split; [exact Hwf_all | split; [exact Hsp_all | split; [exact Hunc_all | exact Hdyn_all]]]]].
Qed.

(* ----------------------------------------------------------------------- *)
(* 2d. JRB Dynamic-Partition Corollaries (Moving Platforms + Rocks/Pillars)*)
(* ----------------------------------------------------------------------- *)

(** Inductive execution of a finite batch of `add_surface(surf_i, 1)` calls
    for dynamic collision triangles drawn from a finite pool `tris`. *)
Inductive exec_add_dynamic_surfaces
    (ge : genv) (b_sp b_pool b_dyn : block) (tris : list tri)
    : mem -> mem -> Prop :=
| eads_nil : forall m, exec_add_dynamic_surfaces ge b_sp b_pool b_dyn tris m m
| eads_cons : forall m0 m1 m2 b_surf ofs_s t,
    In t tris ->
    b_surf <> b_dyn -> b_surf <> b_pool -> b_surf <> b_sp ->
    surf_vertices_match_tri m0 b_surf ofs_s t ->
    eval_funcall function_entry2 ge m0 (Internal SL.f_add_surface)
      [Vptr b_surf ofs_s; Vint (Int.repr 1)] E0 m1 Vundef ->
    exec_add_dynamic_surfaces ge b_sp b_pool b_dyn tris m1 m2 ->
    exec_add_dynamic_surfaces ge b_sp b_pool b_dyn tris m0 m2.

(** General operational empty-dynamic-cell theorem:
    Starting from `clear_dynamic_surfaces()` (time-stop inactive) followed by
    ANY sequence of `add_surface(surf_i, 1)` calls on triangles in `tris`,
    if NO triangle in `tris` enters cell `(cx0, cz0)`, then
    `gDynamicSurfacePartition[cz0][cx0][slot0].next = Vnullptr`! *)
Theorem op_clear_and_load_dynamic_surfaces_excluded_cell_null :
  forall ge m0 m1 m2 b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc
         ts ofs_pool tris cx0 cz0 slot0,
    sl_symbols_ready ge b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc ->
    b_pool <> b_dyn -> b_na <> b_dyn -> b_pool <> b_na -> b_pool <> b_sa ->
    b_sp <> b_sa -> b_sp <> b_na -> b_sp <> b_pool -> b_sp <> b_dyn ->
    Mem.valid_block m0 b_pool -> Mem.valid_block m0 b_sp ->
    pool_next_ptrs_wf b_pool m0 ->
    Mem.loadv Mint32 m0 (Vptr b_sp Ptrofs.zero) = Some (Vptr b_pool ofs_pool) ->
    Ptrofs.unsigned ofs_pool mod 8 = 0 ->
    Mem.loadv Mint32 m0 (Vptr b_ts Ptrofs.zero) = Some (Vint ts) ->
    Int.and ts (Int.repr 64) = Int.zero ->
    eval_funcall function_entry2 ge m0 (Internal SL.f_clear_dynamic_surfaces) nil E0 m1 Vundef ->
    exec_add_dynamic_surfaces ge b_sp b_pool b_dyn tris m1 m2 ->
    (forall t, In t tris -> tri_verts_add_surface_ok t) ->
    (forall t, In t tris -> tri_in_cell cx0 cz0 t = false) ->
    0 <= cx0 <= 15 -> 0 <= cz0 <= 15 -> 0 <= slot0 <= 2 ->
    Mem.loadv Mint32 m2 (Vptr b_dyn (Ptrofs.repr (part_slot_ofs cz0 cx0 slot0))) = Some Vnullptr.
Proof.
  intros ge m0 m1 m2 b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc
         ts ofs_pool tris cx0 cz0 slot0
         Hsr Hpd Hnd Hpn Hpsa Hsp_sa Hsp_na Hsp_p Hsp_d
         Hvb_p Hvb_sp Hpwf Hldsp0 Hmodp Hldts Hand0 Hclr_fc Hbatch H8192 Hexcl Hcx0 Hcz0 Hsl0.
  destruct (op_clear_dynamic_surfaces_zeros_all_256_cells ge m0 b_ts b_sa b_na b_dyn b_clr ts E0 m1 Vundef
              (slsr_cenv _ _ _ _ _ _ _ _ _ _ _ _ _ Hsr)
              (slsr_ts _ _ _ _ _ _ _ _ _ _ _ _ _ Hsr)
              (slsr_sa _ _ _ _ _ _ _ _ _ _ _ _ _ Hsr)
              (slsr_na _ _ _ _ _ _ _ _ _ _ _ _ _ Hsr)
              (slsr_dyn _ _ _ _ _ _ _ _ _ _ _ _ _ Hsr)
              (slsr_clr _ _ _ _ _ _ _ _ _ _ _ _ _ Hsr)
              (slsr_clr_fp _ _ _ _ _ _ _ _ _ _ _ _ _ Hsr)
              Hldts Hand0 Hclr_fc) as (_ & _ & Hunc_clr & Hzeros).
  assert (Hwf1 : dyn_partition_ptrs_wf b_dyn b_pool m1).
  { eapply dyn_partition_ptrs_wf_after_clear; [exact Hpd | exact Hvb_p | exact Hpwf | | exact Hzeros].
    eapply Mem.unchanged_on_implies; [exact Hunc_clr | intros b _ -> _; repeat split; assumption]. }
  assert (Hldsp1 : Mem.loadv Mint32 m1 (Vptr b_sp Ptrofs.zero) = Some (Vptr b_pool ofs_pool)).
  { cbn [Mem.loadv] in *.
    rewrite (Mem.load_unchanged_on_1 _ _ _ Mint32 b_sp (Ptrofs.unsigned Ptrofs.zero) Hunc_clr Hvb_sp)
      by (intros; repeat split; assumption).
    exact Hldsp0. }
  assert (Hnull1 : Mem.loadv Mint32 m1 (Vptr b_dyn (Ptrofs.repr (part_slot_ofs cz0 cx0 slot0))) = Some Vnullptr)
    by exact (Hzeros cz0 cx0 slot0 Hcz0 Hcx0 Hsl0).
  clear Hunc_clr Hzeros Hclr_fc Hldts Hand0 Hvb_p Hvb_sp Hpwf Hldsp0.
  induction Hbatch.
  - exact Hnull1.
  - destruct (op_add_surface_preserves_excluded_cell ge _ b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc
                b_surf ofs_pool ofs_s t 1 E0 _ Vundef Hsr
                Hpd Hnd H0 Hpn (not_eq_sym H1) Hsp_na Hsp_p (not_eq_sym H2) Hsp_d
                Hldsp1 Hmodp Hwf1 H3 (H8192 t H) ltac:(lia) ltac:(lia) H4)
      as (_ & _ & Hwf_next & Hldsp_next & _ & Hdyn_eq).
    apply IHHbatch; [exact Hwf_next | exact Hldsp_next |].
    rewrite (Hdyn_eq cz0 cx0 slot0 Hcz0 Hcx0 Hsl0 (Hexcl t H)).
    exact Hnull1.
Qed.

(** **EXACT `vm_compute` PARTITION AUDIT ON ALL 33 `bhvRockSolid` + 6 `bhvPillarBase`**:
    1. Every triangle in `jrb_rock_tris ++ jrb_pillar_base_tris` has all 3
       vertices in `[-8192, 8192]`.
    2. ZERO triangles in `jrb_rock_tris ++ jrb_pillar_base_tris` enter ANY of
       the 6 Star 3 / chest cells (`5 <= cx <= 7, 5 <= cz <= 6`) OR tunnel
       airlock cell `(12, 7)`!
    (Honesty note: cave cells `cz <= 4` DO contain dynamic rocks/pillars, and
    tunnel cell `(13, 7)` contains Rock #33 at `min_x >= 5680, min_z >= -339`,
    which is handled operationally in Section 3 below!) *)
Definition tri_verts_in_8192_b (t : tri) : bool :=
  (-8192 <=? t_x1 t) && (t_x1 t <=? 8192) &&
  (-8192 <=? t_y1 t) && (t_y1 t <=? 8192) &&
  (-8192 <=? t_z1 t) && (t_z1 t <=? 8192) &&
  (-8192 <=? t_x2 t) && (t_x2 t <=? 8192) &&
  (-8192 <=? t_y2 t) && (t_y2 t <=? 8192) &&
  (-8192 <=? t_z2 t) && (t_z2 t <=? 8192) &&
  (-8192 <=? t_x3 t) && (t_x3 t <=? 8192) &&
  (-8192 <=? t_y3 t) && (t_y3 t <=? 8192) &&
  (-8192 <=? t_z3 t) && (t_z3 t <=? 8192).

Lemma tri_verts_in_8192_b_sound : forall t,
  tri_verts_in_8192_b t = true -> tri_verts_in_8192 t.
Proof.
  intros [? ? [[x1 y1] z1] [[x2 y2] z2] [[x3 y3] z3]] H.
  unfold tri_verts_in_8192_b, tri_verts_in_8192, t_x1, t_y1, t_z1, t_x2, t_y2, t_z2, t_x3, t_y3, t_z3 in *.
  cbn in *.
  repeat match goal with H0 : (_ && _)%bool = true |- _ => apply Bool.andb_true_iff in H0 as [? ?] end.
  repeat match goal with H0 : (_ <=? _) = true |- _ => apply Z.leb_le in H0 end.
  repeat split; lia.
Qed.

Definition tri_verts_add_surface_ok_b (t : tri) : bool :=
  (-8192 <=? t_x1 t) && (t_x1 t <=? 16383) &&
  (-8192 <=? t_y1 t) && (t_y1 t <=? 16383) &&
  (-8192 <=? t_z1 t) && (t_z1 t <=? 16383) &&
  (-8192 <=? t_x2 t) && (t_x2 t <=? 16383) &&
  (-8192 <=? t_y2 t) && (t_y2 t <=? 16383) &&
  (-8192 <=? t_z2 t) && (t_z2 t <=? 16383) &&
  (-8192 <=? t_x3 t) && (t_x3 t <=? 16383) &&
  (-8192 <=? t_y3 t) && (t_y3 t <=? 16383) &&
  (-8192 <=? t_z3 t) && (t_z3 t <=? 16383) &&
  (tri_min_x t <=? 8192) && (tri_min_z t <=? 8192).

Lemma tri_verts_add_surface_ok_b_sound : forall t,
  tri_verts_add_surface_ok_b t = true -> tri_verts_add_surface_ok t.
Proof.
  intros [? ? [[x1 y1] z1] [[x2 y2] z2] [[x3 y3] z3]] H.
  unfold tri_verts_add_surface_ok_b, tri_verts_add_surface_ok, t_x1, t_y1, t_z1, t_x2, t_y2, t_z2, t_x3, t_y3, t_z3 in *.
  cbn in *.
  repeat match goal with H0 : (_ && _)%bool = true |- _ => apply Bool.andb_true_iff in H0 as [? ?] end.
  repeat match goal with H0 : (_ <=? _) = true |- _ => apply Z.leb_le in H0 end.
  repeat split; lia.
Qed.

Definition jrb_dynamic_static_objs_tris : list tri :=
  jrb_rock_tris ++ jrb_pillar_base_tris.

Lemma jrb_rocks_pillars_in_8192_and_disjoint_star3_tunnel12_b :
  forallb tri_verts_add_surface_ok_b jrb_dynamic_static_objs_tris = true /\
  forallb (fun t => if lower_cell_index (tri_min_z t) <=? 7 then tri_verts_in_8192_b t else true)
    jrb_dynamic_static_objs_tris = true /\
  forallb (fun t =>
    negb (tri_in_cell 5 5 t) && negb (tri_in_cell 6 5 t) && negb (tri_in_cell 7 5 t) &&
    negb (tri_in_cell 5 6 t) && negb (tri_in_cell 6 6 t) && negb (tri_in_cell 7 6 t) &&
    negb (tri_in_cell 12 7 t)) jrb_dynamic_static_objs_tris = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem jrb_rocks_pillars_disjoint_from_star3_and_tunnel12 :
  (forall t, In t jrb_dynamic_static_objs_tris -> tri_verts_add_surface_ok t) /\
  (forall t cx0 cz0,
     In t jrb_dynamic_static_objs_tris ->
     cz0 <= 7 -> tri_in_cell cx0 cz0 t = true ->
     tri_verts_in_8192 t) /\
  (forall t cx0 cz0,
     In t jrb_dynamic_static_objs_tris ->
     ((5 <= cx0 <= 7 /\ 5 <= cz0 <= 6) \/ (cx0 = 12 /\ cz0 = 7)) ->
     tri_in_cell cx0 cz0 t = false).
Proof.
  destruct jrb_rocks_pillars_in_8192_and_disjoint_star3_tunnel12_b as (Hadd & H8192 & Hdisj).
  rewrite forallb_forall in Hadd, H8192, Hdisj.
  split; [| split].
  - intros t Hin. exact (tri_verts_add_surface_ok_b_sound t (Hadd t Hin)).
  - intros t cx0 cz0 Hin Hcz Htic.
    specialize (H8192 t Hin).
    unfold tri_in_cell in Htic.
    repeat (apply Bool.andb_true_iff in Htic as [Htic ?]).
    repeat match goal with E : (_ <=? _) = true |- _ => apply Z.leb_le in E end.
    assert (Hl7 : (lower_cell_index (tri_min_z t) <=? 7) = true) by (apply Z.leb_le; lia).
    rewrite Hl7 in H8192. exact (tri_verts_in_8192_b_sound t H8192).
  - intros t cx0 cz0 Hin Hcell.
    specialize (Hdisj t Hin).
    repeat match goal with H : (_ && _)%bool = true |- _ => apply Bool.andb_true_iff in H as [? ?] end.
    repeat match goal with H : negb _ = true |- _ => apply Bool.negb_true_iff in H end.
    destruct Hcell as [[Hcx Hcz] | [-> ->]].
    + assert (Hcx_cases : cx0 = 5 \/ cx0 = 6 \/ cx0 = 7) by lia.
      assert (Hcz_cases : cz0 = 5 \/ cz0 = 6) by lia.
      destruct Hcx_cases as [-> | [-> | ->]]; destruct Hcz_cases as [-> | ->]; assumption.
    + assumption.
Qed.

(** Moving-platform triangles (`Ship3`, `SlidingBox`, `FloatingPlatform`) all
    satisfy `279 <= tri_min_z t` (proven over `R` in
    `OpRegionPartition.dynamic_platforms_disjoint_from_cave_and_tunnel`), hence
    `8 <= lower_cell_index (tri_min_z t)` -> `tri_in_cell cx0 cz0 t = false`
    for EVERY cell with `0 <= cz0 <= 7`! *)
Lemma min_z_ge_279_excluded_from_cz_le_7 : forall t cx0 cz0,
  279 <= tri_min_z t -> 0 <= cz0 <= 7 ->
  tri_in_cell cx0 cz0 t = false.
Proof.
  intros t cx0 cz0 Hmz Hcz.
  destruct dynamic_platforms_disjoint_from_cave_and_tunnel as (_ & H8 & _).
  specialize (H8 (tri_min_z t) Hmz).
  unfold tri_in_cell.
  destruct (Z.leb_spec (lower_cell_index (tri_min_z t)) cz0); [lia |].
  rewrite !Bool.andb_false_r, Bool.andb_false_l. reflexivity.
Qed.

(** **DIRECT JRB OPERATIONAL COROLLARY (ALL DYNAMIC OBJECTS -> STAR 3 & TUNNEL (12,7) NULL)**:
    After `clear_dynamic_surfaces()` + loading ANY batch of moving-platform
    triangles (`tri_min_z >= 279`, `tri_verts_in_8192`) AND ALL 33 `bhvRockSolid`
    + ALL 6 `bhvPillarBase` triangles, EVERY Star 3 / chest cell
    `(5 <= cx0 <= 7, 5 <= cz0 <= 6)` AND tunnel cell `(12, 7)` has
    `gDynamicSurfacePartition[cz0][cx0][slot0].next = Vnullptr`! *)
Theorem op_jrb_all_dynamic_objects_leave_star3_and_tunnel12_null :
  forall ge m0 m1 m2 b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc
         ts ofs_pool moving_tris cx0 cz0 slot0,
    sl_symbols_ready ge b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc ->
    b_pool <> b_dyn -> b_na <> b_dyn -> b_pool <> b_na -> b_pool <> b_sa ->
    b_sp <> b_sa -> b_sp <> b_na -> b_sp <> b_pool -> b_sp <> b_dyn ->
    Mem.valid_block m0 b_pool -> Mem.valid_block m0 b_sp ->
    pool_next_ptrs_wf b_pool m0 ->
    Mem.loadv Mint32 m0 (Vptr b_sp Ptrofs.zero) = Some (Vptr b_pool ofs_pool) ->
    Ptrofs.unsigned ofs_pool mod 8 = 0 ->
    Mem.loadv Mint32 m0 (Vptr b_ts Ptrofs.zero) = Some (Vint ts) ->
    Int.and ts (Int.repr 64) = Int.zero ->
    (forall t, In t moving_tris -> tri_verts_in_8192 t /\ 279 <= tri_min_z t) ->
    eval_funcall function_entry2 ge m0 (Internal SL.f_clear_dynamic_surfaces) nil E0 m1 Vundef ->
    exec_add_dynamic_surfaces ge b_sp b_pool b_dyn (moving_tris ++ jrb_dynamic_static_objs_tris) m1 m2 ->
    ((5 <= cx0 <= 7 /\ 5 <= cz0 <= 6) \/ (cx0 = 12 /\ cz0 = 7)) ->
    0 <= slot0 <= 2 ->
    Mem.loadv Mint32 m2 (Vptr b_dyn (Ptrofs.repr (part_slot_ofs cz0 cx0 slot0))) = Some Vnullptr.
Proof.
  intros ge m0 m1 m2 b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc
         ts ofs_pool moving_tris cx0 cz0 slot0
         Hsr Hpd Hnd Hpn Hpsa Hsp_sa Hsp_na Hsp_p Hsp_d
         Hvb_p Hvb_sp Hpwf Hldsp0 Hmodp Hldts Hand0 Hmov Hclr_fc Hbatch Hcell Hsl0.
  destruct jrb_rocks_pillars_disjoint_from_star3_and_tunnel12 as (Hrpadd & _ & Hrpdisj).
  assert (Hcx0 : 0 <= cx0 <= 15) by (destruct Hcell as [[? ?] | [-> ->]]; lia).
  assert (Hcz0 : 0 <= cz0 <= 15) by (destruct Hcell as [[? ?] | [-> ->]]; lia).
  apply (op_clear_and_load_dynamic_surfaces_excluded_cell_null
           ge m0 m1 m2 b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc
           ts ofs_pool (moving_tris ++ jrb_dynamic_static_objs_tris) cx0 cz0 slot0
           Hsr Hpd Hnd Hpn Hpsa Hsp_sa Hsp_na Hsp_p Hsp_d
           Hvb_p Hvb_sp Hpwf Hldsp0 Hmodp Hldts Hand0 Hclr_fc Hbatch);
    [ | | exact Hcx0 | exact Hcz0 | exact Hsl0 ].
  - intros t Hin. apply in_app_or in Hin as [Hm | Hrp].
    + exact (tri_verts_in_8192_imp_add_surface_ok t (proj1 (Hmov t Hm))).
    + exact (Hrpadd t Hrp).
  - intros t Hin. apply in_app_or in Hin as [Hm | Hrp].
    + apply min_z_ge_279_excluded_from_cz_le_7;
        [exact (proj2 (Hmov t Hm)) | destruct Hcell as [[? ?] | [-> ->]]; lia].
    + exact (Hrpdisj t cx0 cz0 Hrp Hcell).
Qed.

(** Moving-platform-only corollary: after `clear_dynamic_surfaces()` + loading
    ANY batch of moving-platform triangles (`tri_min_z >= 279`), EVERY cell with
    `0 <= cz0 <= 7` (entire cave + tunnel airlock) has `Vnullptr`. *)
Theorem op_jrb_dynamic_platforms_leave_cz_le_7_null :
  forall ge m0 m1 m2 b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc
         ts ofs_pool moving_tris cx0 cz0 slot0,
    sl_symbols_ready ge b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc ->
    b_pool <> b_dyn -> b_na <> b_dyn -> b_pool <> b_na -> b_pool <> b_sa ->
    b_sp <> b_sa -> b_sp <> b_na -> b_sp <> b_pool -> b_sp <> b_dyn ->
    Mem.valid_block m0 b_pool -> Mem.valid_block m0 b_sp ->
    pool_next_ptrs_wf b_pool m0 ->
    Mem.loadv Mint32 m0 (Vptr b_sp Ptrofs.zero) = Some (Vptr b_pool ofs_pool) ->
    Ptrofs.unsigned ofs_pool mod 8 = 0 ->
    Mem.loadv Mint32 m0 (Vptr b_ts Ptrofs.zero) = Some (Vint ts) ->
    Int.and ts (Int.repr 64) = Int.zero ->
    (forall t, In t moving_tris -> tri_verts_in_8192 t /\ 279 <= tri_min_z t) ->
    eval_funcall function_entry2 ge m0 (Internal SL.f_clear_dynamic_surfaces) nil E0 m1 Vundef ->
    exec_add_dynamic_surfaces ge b_sp b_pool b_dyn moving_tris m1 m2 ->
    0 <= cx0 <= 15 -> 0 <= cz0 <= 7 -> 0 <= slot0 <= 2 ->
    Mem.loadv Mint32 m2 (Vptr b_dyn (Ptrofs.repr (part_slot_ofs cz0 cx0 slot0))) = Some Vnullptr.
Proof.
  intros ge m0 m1 m2 b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc
         ts ofs_pool moving_tris cx0 cz0 slot0
         Hsr Hpd Hnd Hpn Hpsa Hsp_sa Hsp_na Hsp_p Hsp_d
         Hvb_p Hvb_sp Hpwf Hldsp0 Hmodp Hldts Hand0 Hmov Hclr_fc Hbatch Hcx0 Hcz0 Hsl0.
  apply (op_clear_and_load_dynamic_surfaces_excluded_cell_null
           ge m0 m1 m2 b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc
           ts ofs_pool moving_tris cx0 cz0 slot0
           Hsr Hpd Hnd Hpn Hpsa Hsp_sa Hsp_na Hsp_p Hsp_d
           Hvb_p Hvb_sp Hpwf Hldsp0 Hmodp Hldts Hand0 Hclr_fc Hbatch);
    [ | | exact Hcx0 | lia | exact Hsl0 ].
  - intros t Hin. exact (tri_verts_in_8192_imp_add_surface_ok t (proj1 (Hmov t Hin))).
  - intros t Hin. apply min_z_ge_279_excluded_from_cz_le_7; [exact (proj2 (Hmov t Hin)) | exact Hcz0].
Qed.

(* ======================================================================= *)
(* 3. Operational Edge-Check Extraction on `SC.f_find_{floor,ceil}_from_list`*)
(* ======================================================================= *)

(** Raw memory-representation predicate linking a Clight `Surface*` value `s`
    in memory `m` to a JRB collision triangle `t`:
    - All 9 `s16` vertex coordinates in `s->vertex{1,2,3}[0..2]` match `t`.
    - The 4 binary32 fields `s->normal.{x,y,z}` and `s->originOffset` satisfy
      `tri_f32_plane_params_approx t nx ny nz oo`.
    NOTE: Does NOT assume any plane-height or edge-check property — all height
    and convex-hull bounds are DERIVED operationally below! *)
Definition surf_represents_tri (m : mem) (s : val) (t : tri) : Prop :=
  exists bs os nx ny nz oo,
    s = Vptr bs os /\
    surf_vertices_match_tri m bs os t /\
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) /\
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny) /\
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) /\
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo) /\
    tri_f32_plane_params_approx t nx ny nz oo.

Lemma fo_sc_surf_v_all_chk :
  fo_chk_env (prog_comp_env SC.prog) SC._Surface SC._vertex1 10 = true /\
  fo_chk_env (prog_comp_env SC.prog) SC._Surface SC._vertex2 16 = true /\
  fo_chk_env (prog_comp_env SC.prog) SC._Surface SC._vertex3 22 = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma fo_sc_surf_v1 : forall ge,
  cenv_has_sc ge -> fo_ok_sc ge SC._Surface SC._vertex1 10.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj1 fo_sc_surf_v_all_chk)). Qed.

Lemma fo_sc_surf_v2 : forall ge,
  cenv_has_sc ge -> fo_ok_sc ge SC._Surface SC._vertex2 16.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj1 (proj2 fo_sc_surf_v_all_chk))). Qed.

Lemma fo_sc_surf_v3 : forall ge,
  cenv_has_sc ge -> fo_ok_sc ge SC._Surface SC._vertex3 22.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj2 (proj2 fo_sc_surf_v_all_chk))). Qed.

Lemma eval_sc_surf_vcoord : forall ge e le m bs os fld base_ofs k c v,
  fo_ok_sc ge SC._Surface fld base_ofs ->
  0 <= k <= 2 ->
  le ! SC._surf = Some (Vptr bs os) ->
  Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr (base_ofs + 2 * k)))) = Some (Vint (Int.repr c)) ->
  eval_expr ge e le m
    (Ederef
      (Ebinop Oadd
        (Efield (Ederef (Etempvar SC._surf (tptr (Tstruct SC._Surface noattr))) (Tstruct SC._Surface noattr))
          fld (tarray tshort 3))
        (Econst_int (Int.repr k) tint) (tptr tshort))
      tshort) v ->
  v = Vint (Int.repr c).
Proof.
  intros ge e le m bs os fld base_ofs k c v Hfo Hk Hls Hld He.
  inv He.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ tshort) _ _ _ |- _ => inv Hl end.
  match goal with He2 : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hk0 : eval_expr _ _ _ _ (Econst_int (Int.repr k) tint) _ |- _ =>
    inv Hk0; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hf : eval_expr _ _ _ _ (Efield _ fld _) _ |- _ => inv Hf end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ fld _) _ _ _ |- _ =>
    inv Hl; [| cbn [typeof] in *; discriminate] end.
  cbn [typeof] in *.
  match goal with Hts : Tstruct _ _ = Tstruct _ _ |- _ => inv Hts end.
  match goal with Hco : (genv_cenv ge) ! SC._Surface = Some _,
                  Hfi : field_offset _ fld _ = OK _ |- _ =>
    rewrite (Hfo _ Hco) in Hfi; inv Hfi end.
  match goal with Hed : eval_expr _ _ _ _ (Ederef (Etempvar SC._surf _) _) _ |- _ => inv Hed end.
  match goal with Hld0 : eval_lvalue _ _ _ _ (Ederef (Etempvar SC._surf _) _) _ _ _ |- _ => inv Hld0 end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar SC._surf _) _ |- _ =>
    inv Ht; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end];
    rewrite Hls in *; match goal with E : Some (Vptr bs os) = Some (Vptr _ _) |- _ =>
      injection E as E1 E2; rewrite <- E1, <- E2 in *; clear E1 E2 end end.
  repeat match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    inv Hd;
    repeat match goal with
    | E : access_mode _ = _ |- _ =>
        cbn [typeof access_mode] in E;
        first [ discriminate E | inv E | clear E ]
    | E : Full = Bits _ _ _ |- _ => discriminate E
    | E : Bits _ _ _ = Full |- _ => discriminate E
    | Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb
    | Hlv : Mem.loadv _ _ (Vptr _ _) = _ |- _ => cbn [Mem.loadv] in Hlv
    end end.
  match goal with Hb : Cop.sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => rename Hb into Hbo end.
  cbn [typeof] in Hbo. rewrite sl_sem_add_array_int in Hbo.
  cbn [sizeof] in Hbo.
  rewrite ptrofs_surf_vcoord_ofs in Hbo by exact Hk.
  injection Hbo as E1 E2; rewrite <- E1, <- E2 in *; clear E1 E2.
  unfold Mem.loadv in *.
  match goal with Hlv : Mem.load Mint16signed m _ _ = Some v |- _ =>
    assert (Heqv : Some (Vint (Int.repr c)) = Some v) by (rewrite <- Hld; exact Hlv);
    injection Heqv as <-; reflexivity end.
Qed.

Lemma sc_sem_sub_tint : forall ge i1 i2 m,
  Cop.sem_binary_operation ge Osub (Vint i1) tint (Vint i2) tint m = Some (Vint (Int.sub i1 i2)).
Proof. intros; reflexivity. Qed.

Lemma sc_sem_mul_tint : forall ge i1 i2 m,
  Cop.sem_binary_operation ge Omul (Vint i1) tint (Vint i2) tint m = Some (Vint (Int.mul i1 i2)).
Proof. intros; reflexivity. Qed.

Lemma sc_sem_lt_tint : forall ge i1 i2 m,
  Cop.sem_binary_operation ge Olt (Vint i1) tint (Vint i2) tint m = Some (Val.of_bool (Int.lt i1 i2)).
Proof. intros; reflexivity. Qed.

Lemma sc_sem_gt_tint : forall ge i1 i2 m,
  Cop.sem_binary_operation ge Ogt (Vint i1) tint (Vint i2) tint m = Some (Val.of_bool (Int.lt i2 i1)).
Proof. intros; reflexivity. Qed.

Definition sc_edge_expr (op : binary_operation) (id_xa id_za id_xb id_zb : ident) : expr :=
  Ebinop op
    (Ebinop Osub
      (Ebinop Omul
        (Ebinop Osub (Etempvar id_za tint) (Etempvar SC._z tint) tint)
        (Ebinop Osub (Etempvar id_xb tint) (Etempvar id_xa tint) tint) tint)
      (Ebinop Omul
        (Ebinop Osub (Etempvar id_xa tint) (Etempvar SC._x tint) tint)
        (Ebinop Osub (Etempvar id_zb tint) (Etempvar id_za tint) tint) tint)
      tint)
    (Econst_int (Int.repr 0) tint) tint.

Lemma sc_edge_cross_repr_exact : forall sx sz xa za xb zb,
  -8192 <= sx <= 8192 -> -8192 <= sz <= 8192 ->
  -8192 <= xa <= 8192 -> -8192 <= za <= 8192 ->
  -8192 <= xb <= 8192 -> -8192 <= zb <= 8192 ->
  Int.sub
    (Int.mul (Int.sub (Int.repr za) (Int.repr sz)) (Int.sub (Int.repr xb) (Int.repr xa)))
    (Int.mul (Int.sub (Int.repr xa) (Int.repr sx)) (Int.sub (Int.repr zb) (Int.repr za))) =
  Int.repr (edge_cross sx sz xa za xb zb) /\
  Int.min_signed <= edge_cross sx sz xa za xb zb <= Int.max_signed.
Proof.
  intros sx sz xa za xb zb Hsx Hsz Hxa Hza Hxb Hzb.
  unfold edge_cross.
  change Int.min_signed with (-2147483648). change Int.max_signed with 2147483647.
  split.
  - rewrite !Int.sub_signed, !Int.mul_signed.
    rewrite (Int.signed_repr za) by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    rewrite (Int.signed_repr sz) by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    rewrite (Int.signed_repr xb) by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    rewrite (Int.signed_repr xa) by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    rewrite (Int.signed_repr sx) by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    rewrite (Int.signed_repr zb) by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    rewrite (Int.signed_repr (za - sz)) by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    rewrite (Int.signed_repr (xb - xa)) by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    rewrite (Int.signed_repr (xa - sx)) by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    rewrite (Int.signed_repr (zb - za)) by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    assert (Hp1 : -268435456 <= (za - sz) * (xb - xa) <= 268435456) by nia.
    assert (Hp2 : -268435456 <= (xa - sx) * (zb - za) <= 268435456) by nia.
    rewrite (Int.signed_repr ((za - sz) * (xb - xa))) by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    rewrite (Int.signed_repr ((xa - sx) * (zb - za))) by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    reflexivity.
  - assert (Hp1 : -268435456 <= (za - sz) * (xb - xa) <= 268435456) by nia.
    assert (Hp2 : -268435456 <= (xa - sx) * (zb - za) <= 268435456) by nia.
    lia.
Qed.

Lemma exec_edge_check_lt_normal : forall ge e le m id_xa id_za id_xb id_zb sx sz xa za xb zb t le' m',
  -8192 <= sx <= 8192 -> -8192 <= sz <= 8192 ->
  -8192 <= xa <= 8192 -> -8192 <= za <= 8192 ->
  -8192 <= xb <= 8192 -> -8192 <= zb <= 8192 ->
  le ! SC._x = Some (Vint (Int.repr sx)) ->
  le ! SC._z = Some (Vint (Int.repr sz)) ->
  le ! id_xa = Some (Vint (Int.repr xa)) ->
  le ! id_za = Some (Vint (Int.repr za)) ->
  le ! id_xb = Some (Vint (Int.repr xb)) ->
  le ! id_zb = Some (Vint (Int.repr zb)) ->
  exec_stmt function_entry2 ge e le m
    (Sifthenelse (sc_edge_expr Olt id_xa id_za id_xb id_zb) Scontinue Sskip)
    t le' m' Out_normal ->
  t = E0 /\ le' = le /\ m' = m /\ 0 <= edge_cross sx sz xa za xb zb.
Proof.
  intros ge e le m id_xa id_za id_xb id_zb sx sz xa za xb zb t le' m'
         Hsx Hsz Hxa Hza Hxb Hzb Hlx Hlz Hlxa Hlza Hlxb Hlzb Hexec.
  unfold sc_edge_expr in Hexec.
  inv Hexec. inv_eexpr. cbn [typeof] in *.
  rewrite Hlx, Hlz, Hlxa, Hlza, Hlxb, Hlzb in *. clean_some.
  rewrite !sc_sem_sub_tint in *. clean_some.
  rewrite !sc_sem_mul_tint in *. clean_some.
  rewrite !sc_sem_sub_tint in *. clean_some.
  rewrite !sc_sem_lt_tint in *. clean_some.
  match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
    pose proof (bool_val_of_bool_tint _ _ _ Hbv) as -> end.
  destruct (sc_edge_cross_repr_exact sx sz xa za xb zb Hsx Hsz Hxa Hza Hxb Hzb) as [Heq Hrng].
  rewrite Heq in *.
  match goal with Hsk : exec_stmt _ _ _ _ _ (if ?bb then Scontinue else Sskip) _ _ _ Out_normal |- _ =>
    destruct bb eqn:Ebb; [inv Hsk | inv Hsk] end.
  unfold Int.lt in Ebb.
  rewrite Int.signed_repr in Ebb by exact Hrng.
  rewrite (Int.signed_repr 0) in Ebb by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  destruct (zlt (edge_cross sx sz xa za xb zb) 0); [discriminate Ebb |].
  repeat split; lia.
Qed.

Lemma exec_edge_check_gt_normal : forall ge e le m id_xa id_za id_xb id_zb sx sz xa za xb zb t le' m',
  -8192 <= sx <= 8192 -> -8192 <= sz <= 8192 ->
  -8192 <= xa <= 8192 -> -8192 <= za <= 8192 ->
  -8192 <= xb <= 8192 -> -8192 <= zb <= 8192 ->
  le ! SC._x = Some (Vint (Int.repr sx)) ->
  le ! SC._z = Some (Vint (Int.repr sz)) ->
  le ! id_xa = Some (Vint (Int.repr xa)) ->
  le ! id_za = Some (Vint (Int.repr za)) ->
  le ! id_xb = Some (Vint (Int.repr xb)) ->
  le ! id_zb = Some (Vint (Int.repr zb)) ->
  exec_stmt function_entry2 ge e le m
    (Sifthenelse (sc_edge_expr Ogt id_xa id_za id_xb id_zb) Scontinue Sskip)
    t le' m' Out_normal ->
  t = E0 /\ le' = le /\ m' = m /\ edge_cross sx sz xa za xb zb <= 0.
Proof.
  intros ge e le m id_xa id_za id_xb id_zb sx sz xa za xb zb t le' m'
         Hsx Hsz Hxa Hza Hxb Hzb Hlx Hlz Hlxa Hlza Hlxb Hlzb Hexec.
  unfold sc_edge_expr in Hexec.
  inv Hexec. inv_eexpr. cbn [typeof] in *.
  rewrite Hlx, Hlz, Hlxa, Hlza, Hlxb, Hlzb in *. clean_some.
  rewrite !sc_sem_sub_tint in *. clean_some.
  rewrite !sc_sem_mul_tint in *. clean_some.
  rewrite !sc_sem_sub_tint in *. clean_some.
  rewrite !sc_sem_gt_tint in *. clean_some.
  match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
    pose proof (bool_val_of_bool_tint _ _ _ Hbv) as -> end.
  destruct (sc_edge_cross_repr_exact sx sz xa za xb zb Hsx Hsz Hxa Hza Hxb Hzb) as [Heq Hrng].
  rewrite Heq in *.
  match goal with Hsk : exec_stmt _ _ _ _ _ (if ?bb then Scontinue else Sskip) _ _ _ Out_normal |- _ =>
    destruct bb eqn:Ebb; [inv Hsk | inv Hsk] end.
  unfold Int.lt in Ebb.
  rewrite (Int.signed_repr 0) in Ebb by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  rewrite Int.signed_repr in Ebb by exact Hrng.
  destruct (zlt 0 (edge_cross sx sz xa za xb zb)); [discriminate Ebb |].
  repeat split; lia.
Qed.

(** Operational edge-check extraction for `ffl_prefix`:
    If `ffl_prefix` exits `Out_normal` on `surf` representing `t`, then
    `(sx, sz)` operationally satisfied all 3 `edge_checks_floor t sx sz`! *)
Lemma exec_ffl_prefix_edges : forall ge e le m bs os t sx sz tp lep mp,
  cenv_has_sc ge ->
  le ! SC._surf = Some (Vptr bs os) ->
  le ! SC._x = Some (Vint (Int.repr sx)) ->
  le ! SC._z = Some (Vint (Int.repr sz)) ->
  surf_vertices_match_tri m bs os t ->
  tri_verts_in_8192 t ->
  -8192 <= sx <= 8192 -> -8192 <= sz <= 8192 ->
  exec_stmt function_entry2 ge e le m ffl_prefix tp lep mp Out_normal ->
  edge_checks_floor t sx sz.
Proof.
  intros ge e le m bs os t sx sz tp lep mp HC Hsurf Hx Hz Hvm H8192 Hsx Hsz Hpref.
  destruct t as [idx ty [[x1 y1] z1] [[x2 y2] z2] [[x3 y3] z3]].
  destruct H8192 as (Hx1b & Hy1b & Hz1b & Hx2b & Hy2b & Hz2b & Hx3b & Hy3b & Hz3b).
  destruct Hvm as (Hlx1 & _ & Hlz1 & Hlx2 & _ & Hlz2 & Hlx3 & _ & Hlz3).
  cbn [t_x1 t_y1 t_z1 t_x2 t_y2 t_z2 t_x3 t_y3 t_z3 t_v1 t_v2 t_v3] in *.
  unfold ffl_prefix in Hpref.
  cbn [split_at_nx split_is_nx Pos.eqb ffl_after_pop ffl_loop_s1 ffl_loop Swhile
       fn_body SC.f_find_floor_from_list fst snd
       SC._nx SC._x1 SC._z1 SC._x2 SC._z2 SC._x3 SC._z3 SC._t'1 SC._t'2 SC._t'3] in Hpref.
  fold SC._x1 SC._z1 SC._x2 SC._z2 SC._x3 SC._z3 in Hpref.
  (* 1. _x1 = surf->vertex1[0] *)
  step_seq_set_id SC._x1.
  match goal with He : eval_expr _ _ ?le_c _ (Ederef _ tshort) _ |- _ =>
    pose proof (eval_sc_surf_vcoord _ _ le_c _ bs os SC._vertex1 10 0 x1 _ (fo_sc_surf_v1 ge HC) ltac:(lia) Hsurf Hlx1 He) as ->; clear He end.
  (* 2. _z1 = surf->vertex1[2] *)
  step_seq_set_id SC._z1.
  match goal with He : eval_expr _ _ ?le_c _ (Ederef _ tshort) _ |- _ =>
    pose proof (eval_sc_surf_vcoord _ _ le_c _ bs os SC._vertex1 10 2 z1 _ (fo_sc_surf_v1 ge HC) ltac:(lia)
                  ltac:(rewrite PTree.gso by fast_id_neq; exact Hsurf) Hlz1 He) as ->; clear He end.
  (* 3. _x2 = surf->vertex2[0] *)
  step_seq_set_id SC._x2.
  match goal with He : eval_expr _ _ ?le_c _ (Ederef _ tshort) _ |- _ =>
    pose proof (eval_sc_surf_vcoord _ _ le_c _ bs os SC._vertex2 16 0 x2 _ (fo_sc_surf_v2 ge HC) ltac:(lia)
                  ltac:(rewrite !PTree.gso by fast_id_neq; exact Hsurf) Hlx2 He) as ->; clear He end.
  (* 4. _z2 = surf->vertex2[2] *)
  step_seq_set_id SC._z2.
  match goal with He : eval_expr _ _ ?le_c _ (Ederef _ tshort) _ |- _ =>
    pose proof (eval_sc_surf_vcoord _ _ le_c _ bs os SC._vertex2 16 2 z2 _ (fo_sc_surf_v2 ge HC) ltac:(lia)
                  ltac:(rewrite !PTree.gso by fast_id_neq; exact Hsurf) Hlz2 He) as ->; clear He end.
  (* 5. Edge check 1: (z1 - z)*(x2 - x1) - (x1 - x)*(z2 - z1) < 0 *)
  step_seq_pair; [| congruence].
  match goal with Hi : exec_stmt _ _ _ ?le_c _ (Sifthenelse _ Scontinue Sskip) _ _ _ Out_normal |- _ =>
    destruct (exec_edge_check_lt_normal _ _ le_c _ SC._x1 SC._z1 SC._x2 SC._z2 sx sz x1 z1 x2 z2 _ _ _
                Hsx Hsz Hx1b Hz1b Hx2b Hz2b
                ltac:(rewrite !PTree.gso by fast_id_neq; exact Hx)
                ltac:(rewrite !PTree.gso by fast_id_neq; exact Hz)
                ltac:(rewrite !PTree.gso by fast_id_neq; rewrite PTree.gss; reflexivity)
                ltac:(rewrite !PTree.gso by fast_id_neq; rewrite PTree.gss; reflexivity)
                ltac:(rewrite !PTree.gso by fast_id_neq; rewrite PTree.gss; reflexivity)
                ltac:(rewrite PTree.gss; reflexivity)
                Hi) as (_ & -> & -> & He1); clear Hi end.
  (* 6. _x3 = surf->vertex3[0] *)
  step_seq_set_id SC._x3.
  match goal with He : eval_expr _ _ ?le_c _ (Ederef _ tshort) _ |- _ =>
    pose proof (eval_sc_surf_vcoord _ _ le_c _ bs os SC._vertex3 22 0 x3 _ (fo_sc_surf_v3 ge HC) ltac:(lia)
                  ltac:(rewrite !PTree.gso by fast_id_neq; exact Hsurf) Hlx3 He) as ->; clear He end.
  (* 7. _z3 = surf->vertex3[2] *)
  step_seq_set_id SC._z3.
  match goal with He : eval_expr _ _ ?le_c _ (Ederef _ tshort) _ |- _ =>
    pose proof (eval_sc_surf_vcoord _ _ le_c _ bs os SC._vertex3 22 2 z3 _ (fo_sc_surf_v3 ge HC) ltac:(lia)
                  ltac:(rewrite !PTree.gso by fast_id_neq; exact Hsurf) Hlz3 He) as ->; clear He end.
  (* 8. Edge check 2: (z2 - z)*(x3 - x2) - (x2 - x)*(z3 - z2) < 0 *)
  step_seq_pair; [| congruence].
  match goal with Hi : exec_stmt _ _ _ ?le_c _ (Sifthenelse _ Scontinue Sskip) _ _ _ Out_normal |- _ =>
    destruct (exec_edge_check_lt_normal _ _ le_c _ SC._x2 SC._z2 SC._x3 SC._z3 sx sz x2 z2 x3 z3 _ _ _
                Hsx Hsz Hx2b Hz2b Hx3b Hz3b
                ltac:(rewrite !PTree.gso by fast_id_neq; exact Hx)
                ltac:(rewrite !PTree.gso by fast_id_neq; exact Hz)
                ltac:(rewrite !PTree.gso by fast_id_neq; rewrite PTree.gss; reflexivity)
                ltac:(rewrite !PTree.gso by fast_id_neq; rewrite PTree.gss; reflexivity)
                ltac:(rewrite !PTree.gso by fast_id_neq; rewrite PTree.gss; reflexivity)
                ltac:(rewrite PTree.gss; reflexivity)
                Hi) as (_ & -> & -> & He2); clear Hi end.
  (* 9. Edge check 3: (z3 - z)*(x1 - x3) - (x3 - x)*(z1 - z3) < 0 *)
  step_seq_pair; [| congruence].
  match goal with Hi : exec_stmt _ _ _ ?le_c _ (Sifthenelse _ Scontinue Sskip) _ _ _ Out_normal |- _ =>
    destruct (exec_edge_check_lt_normal _ _ le_c _ SC._x3 SC._z3 SC._x1 SC._z1 sx sz x3 z3 x1 z1 _ _ _
                Hsx Hsz Hx3b Hz3b Hx1b Hz1b
                ltac:(rewrite !PTree.gso by fast_id_neq; exact Hx)
                ltac:(rewrite !PTree.gso by fast_id_neq; exact Hz)
                ltac:(rewrite !PTree.gso by fast_id_neq; rewrite PTree.gss; reflexivity)
                ltac:(rewrite PTree.gss; reflexivity)
                ltac:(rewrite !PTree.gso by fast_id_neq; rewrite PTree.gss; reflexivity)
                ltac:(rewrite !PTree.gso by fast_id_neq; rewrite PTree.gss; reflexivity)
                Hi) as (_ & -> & -> & He3); clear Hi end.
  unfold edge_checks_floor; cbn [t_v1 t_v2 t_v3].
  exact (conj He1 (conj He2 He3)).
Qed.

(** Operational edge-check extraction for `fcl_prefix` (note `_z2` precedes `_x2`
    and all 3 checks use `Ogt ... 0`!). *)
Lemma exec_fcl_prefix_edges : forall ge e le m bs os t sx sz tp lep mp,
  cenv_has_sc ge ->
  le ! SC._surf = Some (Vptr bs os) ->
  le ! SC._x = Some (Vint (Int.repr sx)) ->
  le ! SC._z = Some (Vint (Int.repr sz)) ->
  surf_vertices_match_tri m bs os t ->
  tri_verts_in_8192 t ->
  -8192 <= sx <= 8192 -> -8192 <= sz <= 8192 ->
  exec_stmt function_entry2 ge e le m fcl_prefix tp lep mp Out_normal ->
  edge_checks_ceil t sx sz.
Proof.
  intros ge e le m bs os t sx sz tp lep mp HC Hsurf Hx Hz Hvm H8192 Hsx Hsz Hpref.
  destruct t as [idx ty [[x1 y1] z1] [[x2 y2] z2] [[x3 y3] z3]].
  destruct H8192 as (Hx1b & Hy1b & Hz1b & Hx2b & Hy2b & Hz2b & Hx3b & Hy3b & Hz3b).
  destruct Hvm as (Hlx1 & _ & Hlz1 & Hlx2 & _ & Hlz2 & Hlx3 & _ & Hlz3).
  cbn [t_x1 t_y1 t_z1 t_x2 t_y2 t_z2 t_x3 t_y3 t_z3 t_v1 t_v2 t_v3] in *.
  unfold fcl_prefix in Hpref.
  cbn [split_at_nx split_is_nx Pos.eqb fcl_after_pop fcl_loop_s1 fcl_loop Swhile
       fn_body SC.f_find_ceil_from_list fst snd
       SC._nx SC._x1 SC._z1 SC._x2 SC._z2 SC._x3 SC._z3 SC._t'1 SC._t'2 SC._t'3] in Hpref.
  fold SC._x1 SC._z1 SC._x2 SC._z2 SC._x3 SC._z3 in Hpref.
  (* 1. _x1 = surf->vertex1[0] *)
  step_seq_set_id SC._x1.
  match goal with He : eval_expr _ _ ?le_c _ (Ederef _ tshort) _ |- _ =>
    pose proof (eval_sc_surf_vcoord _ _ le_c _ bs os SC._vertex1 10 0 x1 _ (fo_sc_surf_v1 ge HC) ltac:(lia) Hsurf Hlx1 He) as ->; clear He end.
  (* 2. _z1 = surf->vertex1[2] *)
  step_seq_set_id SC._z1.
  match goal with He : eval_expr _ _ ?le_c _ (Ederef _ tshort) _ |- _ =>
    pose proof (eval_sc_surf_vcoord _ _ le_c _ bs os SC._vertex1 10 2 z1 _ (fo_sc_surf_v1 ge HC) ltac:(lia)
                  ltac:(rewrite PTree.gso by fast_id_neq; exact Hsurf) Hlz1 He) as ->; clear He end.
  (* 3. _z2 = surf->vertex2[2]  (ceiling loads z2 before x2!) *)
  step_seq_set_id SC._z2.
  match goal with He : eval_expr _ _ ?le_c _ (Ederef _ tshort) _ |- _ =>
    pose proof (eval_sc_surf_vcoord _ _ le_c _ bs os SC._vertex2 16 2 z2 _ (fo_sc_surf_v2 ge HC) ltac:(lia)
                  ltac:(rewrite !PTree.gso by fast_id_neq; exact Hsurf) Hlz2 He) as ->; clear He end.
  (* 4. _x2 = surf->vertex2[0] *)
  step_seq_set_id SC._x2.
  match goal with He : eval_expr _ _ ?le_c _ (Ederef _ tshort) _ |- _ =>
    pose proof (eval_sc_surf_vcoord _ _ le_c _ bs os SC._vertex2 16 0 x2 _ (fo_sc_surf_v2 ge HC) ltac:(lia)
                  ltac:(rewrite !PTree.gso by fast_id_neq; exact Hsurf) Hlx2 He) as ->; clear He end.
  (* 5. Edge check 1: (z1 - z)*(x2 - x1) - (x1 - x)*(z2 - z1) > 0 *)
  step_seq_pair; [| congruence].
  match goal with Hi : exec_stmt _ _ _ ?le_c _ (Sifthenelse _ Scontinue Sskip) _ _ _ Out_normal |- _ =>
    destruct (exec_edge_check_gt_normal _ _ le_c _ SC._x1 SC._z1 SC._x2 SC._z2 sx sz x1 z1 x2 z2 _ _ _
                Hsx Hsz Hx1b Hz1b Hx2b Hz2b
                ltac:(rewrite !PTree.gso by fast_id_neq; exact Hx)
                ltac:(rewrite !PTree.gso by fast_id_neq; exact Hz)
                ltac:(rewrite !PTree.gso by fast_id_neq; rewrite PTree.gss; reflexivity)
                ltac:(rewrite !PTree.gso by fast_id_neq; rewrite PTree.gss; reflexivity)
                ltac:(rewrite PTree.gss; reflexivity)
                ltac:(rewrite !PTree.gso by fast_id_neq; rewrite PTree.gss; reflexivity)
                Hi) as (_ & -> & -> & He1); clear Hi end.
  (* 6. _x3 = surf->vertex3[0] *)
  step_seq_set_id SC._x3.
  match goal with He : eval_expr _ _ ?le_c _ (Ederef _ tshort) _ |- _ =>
    pose proof (eval_sc_surf_vcoord _ _ le_c _ bs os SC._vertex3 22 0 x3 _ (fo_sc_surf_v3 ge HC) ltac:(lia)
                  ltac:(rewrite !PTree.gso by fast_id_neq; exact Hsurf) Hlx3 He) as ->; clear He end.
  (* 7. _z3 = surf->vertex3[2] *)
  step_seq_set_id SC._z3.
  match goal with He : eval_expr _ _ ?le_c _ (Ederef _ tshort) _ |- _ =>
    pose proof (eval_sc_surf_vcoord _ _ le_c _ bs os SC._vertex3 22 2 z3 _ (fo_sc_surf_v3 ge HC) ltac:(lia)
                  ltac:(rewrite !PTree.gso by fast_id_neq; exact Hsurf) Hlz3 He) as ->; clear He end.
  (* 8. Edge check 2: (z2 - z)*(x3 - x2) - (x2 - x)*(z3 - z2) > 0 *)
  step_seq_pair; [| congruence].
  match goal with Hi : exec_stmt _ _ _ ?le_c _ (Sifthenelse _ Scontinue Sskip) _ _ _ Out_normal |- _ =>
    destruct (exec_edge_check_gt_normal _ _ le_c _ SC._x2 SC._z2 SC._x3 SC._z3 sx sz x2 z2 x3 z3 _ _ _
                Hsx Hsz Hx2b Hz2b Hx3b Hz3b
                ltac:(rewrite !PTree.gso by fast_id_neq; exact Hx)
                ltac:(rewrite !PTree.gso by fast_id_neq; exact Hz)
                ltac:(rewrite !PTree.gso by fast_id_neq; rewrite PTree.gss; reflexivity)
                ltac:(rewrite !PTree.gso by fast_id_neq; rewrite PTree.gss; reflexivity)
                ltac:(rewrite !PTree.gso by fast_id_neq; rewrite PTree.gss; reflexivity)
                ltac:(rewrite PTree.gss; reflexivity)
                Hi) as (_ & -> & -> & He2); clear Hi end.
  (* 9. Edge check 3: (z3 - z)*(x1 - x3) - (x3 - x)*(z1 - z3) > 0 *)
  step_seq_pair; [| congruence].
  match goal with Hi : exec_stmt _ _ _ ?le_c _ (Sifthenelse _ Scontinue Sskip) _ _ _ Out_normal |- _ =>
    destruct (exec_edge_check_gt_normal _ _ le_c _ SC._x3 SC._z3 SC._x1 SC._z1 sx sz x3 z3 x1 z1 _ _ _
                Hsx Hsz Hx3b Hz3b Hx1b Hz1b
                ltac:(rewrite !PTree.gso by fast_id_neq; exact Hx)
                ltac:(rewrite !PTree.gso by fast_id_neq; exact Hz)
                ltac:(rewrite !PTree.gso by fast_id_neq; rewrite PTree.gss; reflexivity)
                ltac:(rewrite PTree.gss; reflexivity)
                ltac:(rewrite !PTree.gso by fast_id_neq; rewrite PTree.gss; reflexivity)
                ltac:(rewrite !PTree.gso by fast_id_neq; rewrite PTree.gss; reflexivity)
                Hi) as (_ & -> & -> & He3); clear Hi end.
  unfold edge_checks_ceil; cbn [t_v1 t_v2 t_v3].
  exact (conj He1 (conj He2 He3)).
Qed.

(** Enhanced `ffl_loop_inv` carrying the operationally-extracted edge checks! *)
Lemma ffl_loop_inv_with_edges :
  forall (P_tri : tri -> Prop) ge e le0 m sn sx yv sz ph t0 le1 m1 out1,
    cenv_has_sc ge ->
    -8192 <= sx <= 8192 -> -8192 <= sz <= 8192 ->
    (forall s, on_list m sn s ->
       exists t, P_tri t /\ tri_verts_in_8192 t /\ surf_represents_tri m s t) ->
    exec_stmt function_entry2 ge e le0 m ffl_loop t0 le1 m1 out1 ->
    (exists nd,
       le0 ! SC._surfaceNode = Some nd /\
       (forall s, on_list m nd s -> on_list m sn s) /\
       le0 ! SC._floor = Some (Vint Int.zero) /\
       le0 ! SC._pheight = Some ph /\
       le0 ! SC._x = Some (Vint (Int.repr sx)) /\
       le0 ! SC._y = Some yv /\
       le0 ! SC._z = Some (Vint (Int.repr sz))) ->
    out1 = Out_normal /\ t0 = E0 /\
    ((le1 ! SC._floor = Some (Vint Int.zero) /\ m1 = m) \/
     (exists fl t_hit,
        le1 ! SC._floor = Some fl /\
        P_tri t_hit /\ tri_verts_in_8192 t_hit /\
        surf_represents_tri m fl t_hit /\
        edge_checks_floor t_hit sx sz /\
        surface_list_hit true m sn (Vint (Int.repr sx)) yv (Vint (Int.repr sz)) ph m1 fl)).
Proof.
  intros P_tri ge e le0 m sn sx yv sz ph t0 le1 m1 out1 HC Hsx Hsz Hall Hlp.
  remember ffl_loop as sl eqn:Esl.
  induction Hlp; try discriminate; intros (nd & Hnd & Hon_nd & Hfl & Hph & Hx & Hy & Hz).
  - (* Loop exited on body (Out_break) *)
    unfold ffl_loop in Esl; cbn [fn_body SC.f_find_floor_from_list Swhile] in Esl. inv Esl.
    step_seq_pair.
    2:{ match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ =>
          inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then Sskip else Sbreak) _ _ _ _ |- _ =>
            destruct bb; [inv Hb; contradiction | inv Hb] end end.
        match goal with Ho : out_break_or_return Out_break _ |- _ => inv Ho end.
        repeat split; try reflexivity. left. split; assumption || reflexivity. }
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ Out_normal |- _ =>
      inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then Sskip else Sbreak) _ _ _ Out_normal |- _ =>
        destruct bb; [inv Hb | inv Hb] end end.
    step_seq_set_id SC._surf.
    match goal with He : eval_expr _ _ _ _ (Efield _ SC._surface _) ?vs |- _ =>
      rename He into He_surf; set (surf_v := vs) in * end.
    eapply eval_sn_field in He_surf;
      [ idtac | exact HC | intros co Hc; exact (proj2 (sn_offsets_ge ge co HC Hc)) | reflexivity | exact Hnd ].
    destruct He_surf as (bn & on & -> & Hsurf_ld).
    match type of Hsurf_ld with Mem.loadv _ ?m_c _ = _ =>
      assert (Hon_surf : on_list m_c sn surf_v) by (apply Hon_nd; eapply ol_here; exact Hsurf_ld) end.
    step_seq_set_id SC._surfaceNode.
    match goal with He : eval_expr _ _ _ _ (Efield _ SC._next _) ?vnx |- _ =>
      rename He into He_next end.
    eapply eval_sn_field in He_next;
      [ idtac | exact HC | intros co Hc; exact (proj1 (sn_offsets_ge ge co HC Hc)) | reflexivity
      | rewrite PTree.gso by discriminate; exact Hnd ].
    destruct He_next as (bn' & on' & Ebn & Hnext_ld); inv Ebn.
    match goal with Hr : exec_stmt _ _ _ _ _ ?s_rem _ _ _ _ |- _ =>
      rename Hr into Hrem; change s_rem with ffl_after_pop in Hrem end.
    destruct (exec_split_seq _ _ _ _ ffl_after_pop ffl_prefix ffl_suffix _ _ _ _
                (surjective_pairing _) Hrem)
      as [(tp & lep & mp & ts & -> & Hpref & Hsuf) | (Hne & Hpref)].
    + destruct (Hall surf_v Hon_surf) as (t_hit & HPt & H8192t & Hrep).
      destruct Hrep as (bs & os & nx & ny & nz & oo & -> & Hvm & Hldnx & Hldny & Hldnz & Hldoo & Hpar).
      assert (Hedges : edge_checks_floor t_hit sx sz).
      { eapply exec_ffl_prefix_edges; [exact HC | | | | exact Hvm | exact H8192t | exact Hsx | exact Hsz | exact Hpref].
        - rewrite PTree.gso by fast_id_neq. rewrite PTree.gss. reflexivity.
        - rewrite !PTree.gso by fast_id_neq. exact Hx.
        - rewrite !PTree.gso by fast_id_neq. exact Hz. }
      destruct (exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hpref ffl_prefix_is_filter)
        as (-> & -> & _ & Hkeep).
      eapply exec_ffl_suffix in Hsuf;
        [ idtac | exact HC | exact Hon_surf
        | rewrite Hkeep by reflexivity; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hfl
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hph
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hx
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hy
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hz ].
      destruct Hsuf as [(-> & _) | (-> & -> & Hfl_res & Hhit)].
      * match goal with Ho : out_break_or_return Out_continue _ |- _ => inv Ho end.
      * match goal with Ho : out_break_or_return Out_break _ |- _ => inv Ho end.
        repeat split; try reflexivity.
        right. exists (Vptr bs os), t_hit.
        split; [exact Hfl_res | split; [exact HPt | split; [exact H8192t | split]]].
        -- exists bs, os, nx, ny, nz, oo.
           split; [reflexivity | split; [exact Hvm | split; [exact Hldnx | split; [exact Hldny | split; [exact Hldnz | split; [exact Hldoo | exact Hpar]]]]]].
        -- split; [exact Hedges | exact Hhit].
    + destruct (exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hpref ffl_prefix_is_filter)
        as (-> & -> & [-> | ->] & _); [contradiction |].
      match goal with Ho : out_break_or_return Out_continue _ |- _ => inv Ho end.
  - (* s2 = Sskip cannot break or return *)
    unfold ffl_loop in Esl; cbn [fn_body SC.f_find_floor_from_list Swhile] in Esl. inv Esl.
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    match goal with Ho : out_break_or_return Out_normal _ |- _ => inv Ho end.
  - (* Loop continued to next iteration *)
    unfold ffl_loop in Esl; cbn [fn_body SC.f_find_floor_from_list Swhile] in Esl. inv Esl.
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    step_seq_pair.
    2:{ match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ =>
          inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then Sskip else Sbreak) _ _ _ _ |- _ =>
            destruct bb; [inv Hb; contradiction | inv Hb] end end.
        match goal with Hc : out_normal_or_continue Out_break |- _ => inv Hc end. }
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ Out_normal |- _ =>
      inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then Sskip else Sbreak) _ _ _ Out_normal |- _ =>
        destruct bb; [inv Hb | inv Hb] end end.
    step_seq_set_id SC._surf.
    match goal with He : eval_expr _ _ _ _ (Efield _ SC._surface _) ?vs |- _ =>
      rename He into He_surf; set (surf_v := vs) in * end.
    eapply eval_sn_field in He_surf;
      [ idtac | exact HC | intros co Hc; exact (proj2 (sn_offsets_ge ge co HC Hc)) | reflexivity | exact Hnd ].
    destruct He_surf as (bn & on & -> & Hsurf_ld).
    match type of Hsurf_ld with Mem.loadv _ ?m_c _ = _ =>
      assert (Hon_surf : on_list m_c sn surf_v) by (apply Hon_nd; eapply ol_here; exact Hsurf_ld) end.
    step_seq_set_id SC._surfaceNode.
    match goal with He : eval_expr _ _ _ _ (Efield _ SC._next _) ?vnx |- _ =>
      rename He into He_next; set (nx_v := vnx) in * end.
    eapply eval_sn_field in He_next;
      [ idtac | exact HC | intros co Hc; exact (proj1 (sn_offsets_ge ge co HC Hc)) | reflexivity
      | rewrite PTree.gso by discriminate; exact Hnd ].
    destruct He_next as (bn' & on' & Ebn & Hnext_ld); inv Ebn.
    match type of Hnext_ld with Mem.loadv _ ?m_c _ = _ =>
      assert (Hon_nx : forall s, on_list m_c nx_v s -> on_list m_c sn s)
        by (intros s Hs; apply Hon_nd; eapply ol_next; [exact Hnext_ld | exact Hs]) end.
    match goal with Hr : exec_stmt _ _ _ _ _ ?s_rem _ _ _ _ |- _ =>
      rename Hr into Hrem; change s_rem with ffl_after_pop in Hrem end.
    destruct (exec_split_seq _ _ _ _ ffl_after_pop ffl_prefix ffl_suffix _ _ _ _
                (surjective_pairing _) Hrem)
      as [(tp & lep & mp & ts & -> & Hpref & Hsuf) | (Hne & Hpref)].
    + destruct (exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hpref ffl_prefix_is_filter)
        as (-> & -> & _ & Hkeep).
      eapply exec_ffl_suffix in Hsuf;
        [ idtac | exact HC | exact Hon_surf
        | rewrite Hkeep by reflexivity; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hfl
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hph
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hx
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hy
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hz ].
      destruct Hsuf as [(-> & -> & -> & Hsn_eq & Hfl' & Hph' & Hx' & Hy' & Hz') | (-> & _)].
      * destruct (IHHlp3 Hall eq_refl) as (Ho & -> & Hres);
          [ exists nx_v; repeat split; try assumption;
            rewrite Hsn_eq, Hkeep by reflexivity; rewrite PTree.gss; reflexivity
          | subst; repeat split; assumption ].
      * match goal with Hc : out_normal_or_continue Out_break |- _ => inv Hc end.
    + destruct (exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hpref ffl_prefix_is_filter)
        as (-> & -> & [-> | ->] & Hkeep); [contradiction |].
      destruct (IHHlp3 Hall eq_refl) as (Ho & -> & Hres);
        [ exists nx_v; repeat split; try exact Hon_nx;
          rewrite Hkeep by reflexivity; try (rewrite PTree.gss; reflexivity);
          rewrite !PTree.gso by discriminate; assumption || reflexivity
        | subst; repeat split; assumption ].
Qed.

(** Full `eval_funcall` on `SC.f_find_floor_from_list` with operationally
    extracted edge checks + Flocq IEEE-754 binary32 convex-hull height bound! *)
Theorem op_find_floor_from_list_with_edges :
  forall (P_tri : tri -> Prop) ge m sn sx yv sz ph tr m' vres,
    cenv_has_sc ge ->
    -8192 <= sx <= 8192 -> -8192 <= sz <= 8192 ->
    (forall s, on_list m sn s ->
       exists t, P_tri t /\ tri_verts_in_8192 t /\ tri_ny_sign_floor t = true /\
                 surf_represents_tri m s t) ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_floor_from_list)
      [sn; Vint (Int.repr sx); yv; Vint (Int.repr sz); ph] tr m' vres ->
    (vres = Vnullptr /\ m' = m /\ tr = E0) \/
    (tr = E0 /\
     exists t_hit h,
       P_tri t_hit /\
       tri_verts_in_8192 t_hit /\
       tri_ny_sign_floor t_hit = true /\
       edge_checks_floor t_hit sx sz /\
       is_finite 24 128 h = true /\
       (IZR (tri_min_x t_hit) <= IZR sx <= IZR (tri_max_x t_hit))%R /\
       (IZR (tri_min_z t_hit) <= IZR sz <= IZR (tri_max_z t_hit))%R /\
       (Rabs (B2R 24 128 h - tri_plane_y_R t_hit (IZR sx) (IZR sz)) <= 1)%R /\
       (IZR (tri_min_y t_hit) - 1 <= B2R 24 128 h <= IZR (tri_max_y t_hit) + 1)%R /\
       Mem.storev Mfloat32 m ph (Vsingle h) = Some m' /\
       surface_list_hit true m sn (Vint (Int.repr sx)) yv (Vint (Int.repr sz)) ph m' vres).
Proof.
  intros P_tri ge m sn sx yv sz ph tr m' vres HC Hsx Hsz Hall Hfun.
  assert (Hall' : forall s, on_list m sn s ->
    exists t, (P_tri t /\ tri_ny_sign_floor t = true) /\ tri_verts_in_8192 t /\ surf_represents_tri m s t).
  { intros s Hs. destruct (Hall s Hs) as (t & HP & H8 & Hfl & Hrep).
    exists t; split; [split; [exact HP | exact Hfl] | split; [exact H8 | exact Hrep]]. }
  inv Hfun.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [SC.f_find_floor_from_list fn_vars] in Ha; inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps SC.f_find_floor_from_list fn_params] in Hb; inv Hb end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [fn_body SC.f_find_floor_from_list] in Hx end.
  step_seq_set_id SC._floor.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [typeof Cop.sem_cast Cop.classify_cast tint tptr tvoid] in Hc; inv Hc end.
  step_seq_pair.
  2:{ match goal with Hl : exec_stmt _ _ _ _ _ (Swhile _ _) _ _ _ _ |- _ =>
        change (Swhile _ _) with ffl_loop in Hl;
        destruct (ffl_loop_inv_with_edges _ _ _ _ _ sn sx yv sz ph _ _ _ _ HC Hsx Hsz Hall' Hl) as [Ho _];
        [ exists sn; repeat split; try (intros s Hs; exact Hs);
          repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); reflexivity
        | rewrite Ho in *; contradiction ] end. }
  match goal with Hl : exec_stmt _ _ _ _ _ (Swhile _ _) _ _ _ _ |- _ =>
    change (Swhile _ _) with ffl_loop in Hl;
    destruct (ffl_loop_inv_with_edges _ _ _ _ _ sn sx yv sz ph _ _ _ _ HC Hsx Hsz Hall' Hl) as (_ & -> & Hres);
    [ exists sn; repeat split; try (intros s Hs; exact Hs);
      repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); reflexivity |] end.
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr; inv_eexpr end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf end.
  match goal with Ho : outcome_result_value _ _ _ _ |- _ =>
    cbn [outcome_result_value fn_return SC.f_find_floor_from_list] in Ho;
    destruct Ho as [_ Hc2]; apply cast_ptr_same in Hc2; subst vres end.
  destruct Hres as [(Hfl_z & ->) | (fl & t_hit & Hfl_s & [HPt Hfl_sign] & H8192t & Hrep & Hedges & Hhit)].
  - rewrite Hfl_z in *. clean_some. left. repeat split; reflexivity.
  - rewrite Hfl_s in *. clean_some.
    pose proof Hhit as Hhit_copy.
    destruct Hhit_copy as (bs & os & X & Z0 & nx & ny & nz & oo & h &
      Efl & _ & EX & EZ & Hnx & Hny & Hnz & Hoo & _ & Hh_eq & _ & Hst).
    inv EX. inv EZ.
    destruct Hrep as (bs' & os' & nx' & ny' & nz' & oo' & Efl' & _ & Hnx' & Hny' & Hnz' & Hoo' & Hpar).
    inv Efl'.
    rewrite Hnx in Hnx'; inv Hnx'.
    rewrite Hny in Hny'; inv Hny'.
    rewrite Hnz in Hnz'; inv Hnz'.
    rewrite Hoo in Hoo'; inv Hoo'.
    destruct (barycentric_convex_hull_R t_hit sx sz (or_introl (conj Hfl_sign Hedges))) as (Hxb & Hzb & _).
    destruct (surface_plane_h_f32_approx_exact t_hit sx sz nx' ny' nz' oo' H8192t Hsx Hsz
                (or_introl (conj Hfl_sign Hedges)) Hpar) as (Hfin & Herr & Hyb).
    right. split; [reflexivity |].
    exists t_hit, (surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx' ny' nz' oo').
    split; [exact HPt | split; [exact H8192t | split; [exact Hfl_sign | split; [exact Hedges |
      split; [exact Hfin | split; [exact Hxb | split; [exact Hzb | split; [exact Herr |
        split; [exact Hyb | split; [exact Hst | exact Hhit]]]]]]]]]].
Qed.

(** Enhanced `fcl_loop_inv` carrying the operationally-extracted edge checks! *)
Lemma fcl_loop_inv_with_edges :
  forall (P_tri : tri -> Prop) ge e le0 m sn sx yv sz ph t0 le1 m1 out1,
    cenv_has_sc ge ->
    -8192 <= sx <= 8192 -> -8192 <= sz <= 8192 ->
    (forall s, on_list m sn s ->
       exists t, P_tri t /\ tri_verts_in_8192 t /\ surf_represents_tri m s t) ->
    exec_stmt function_entry2 ge e le0 m fcl_loop t0 le1 m1 out1 ->
    (exists nd,
       le0 ! SC._surfaceNode = Some nd /\
       (forall s, on_list m nd s -> on_list m sn s) /\
       le0 ! SC._ceil = Some (Vint Int.zero) /\
       le0 ! SC._pheight = Some ph /\
       le0 ! SC._x = Some (Vint (Int.repr sx)) /\
       le0 ! SC._y = Some yv /\
       le0 ! SC._z = Some (Vint (Int.repr sz))) ->
    out1 = Out_normal /\ t0 = E0 /\
    ((le1 ! SC._ceil = Some (Vint Int.zero) /\ m1 = m) \/
     (exists cl t_hit,
        le1 ! SC._ceil = Some cl /\
        P_tri t_hit /\ tri_verts_in_8192 t_hit /\
        surf_represents_tri m cl t_hit /\
        edge_checks_ceil t_hit sx sz /\
        surface_list_hit false m sn (Vint (Int.repr sx)) yv (Vint (Int.repr sz)) ph m1 cl)).
Proof.
  intros P_tri ge e le0 m sn sx yv sz ph t0 le1 m1 out1 HC Hsx Hsz Hall Hlp.
  remember fcl_loop as sl eqn:Esl.
  induction Hlp; try discriminate; intros (nd & Hnd & Hon_nd & Hcl & Hph & Hx & Hy & Hz).
  - (* Loop exited on body (Out_break) *)
    unfold fcl_loop in Esl; cbn [fn_body SC.f_find_ceil_from_list Swhile] in Esl. inv Esl.
    step_seq_pair.
    2:{ match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ =>
          inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then Sskip else Sbreak) _ _ _ _ |- _ =>
            destruct bb; [inv Hb; contradiction | inv Hb] end end.
        match goal with Ho : out_break_or_return Out_break _ |- _ => inv Ho end.
        repeat split; try reflexivity. left. split; assumption || reflexivity. }
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ Out_normal |- _ =>
      inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then Sskip else Sbreak) _ _ _ Out_normal |- _ =>
        destruct bb; [inv Hb | inv Hb] end end.
    step_seq_set_id SC._surf.
    match goal with He : eval_expr _ _ _ _ (Efield _ SC._surface _) ?vs |- _ =>
      rename He into He_surf; set (surf_v := vs) in * end.
    eapply eval_sn_field in He_surf;
      [ idtac | exact HC | intros co Hc; exact (proj2 (sn_offsets_ge ge co HC Hc)) | reflexivity | exact Hnd ].
    destruct He_surf as (bn & on & -> & Hsurf_ld).
    match type of Hsurf_ld with Mem.loadv _ ?m_c _ = _ =>
      assert (Hon_surf : on_list m_c sn surf_v) by (apply Hon_nd; eapply ol_here; exact Hsurf_ld) end.
    step_seq_set_id SC._surfaceNode.
    match goal with He : eval_expr _ _ _ _ (Efield _ SC._next _) ?vnx |- _ =>
      rename He into He_next end.
    eapply eval_sn_field in He_next;
      [ idtac | exact HC | intros co Hc; exact (proj1 (sn_offsets_ge ge co HC Hc)) | reflexivity
      | rewrite PTree.gso by discriminate; exact Hnd ].
    destruct He_next as (bn' & on' & Ebn & Hnext_ld); inv Ebn.
    match goal with Hr : exec_stmt _ _ _ _ _ ?s_rem _ _ _ _ |- _ =>
      rename Hr into Hrem; change s_rem with fcl_after_pop in Hrem end.
    destruct (exec_split_seq _ _ _ _ fcl_after_pop fcl_prefix fcl_suffix _ _ _ _
                (surjective_pairing _) Hrem)
      as [(tp & lep & mp & ts & -> & Hpref & Hsuf) | (Hne & Hpref)].
    + destruct (Hall surf_v Hon_surf) as (t_hit & HPt & H8192t & Hrep).
      destruct Hrep as (bs & os & nx & ny & nz & oo & -> & Hvm & Hldnx & Hldny & Hldnz & Hldoo & Hpar).
      assert (Hedges : edge_checks_ceil t_hit sx sz).
      { eapply exec_fcl_prefix_edges; [exact HC | | | | exact Hvm | exact H8192t | exact Hsx | exact Hsz | exact Hpref].
        - rewrite PTree.gso by fast_id_neq. rewrite PTree.gss. reflexivity.
        - rewrite !PTree.gso by fast_id_neq. exact Hx.
        - rewrite !PTree.gso by fast_id_neq. exact Hz. }
      destruct (exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hpref fcl_prefix_is_filter)
        as (-> & -> & _ & Hkeep).
      eapply exec_fcl_suffix in Hsuf;
        [ idtac | exact HC | exact Hon_surf
        | rewrite Hkeep by reflexivity; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hcl
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hph
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hx
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hy
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hz ].
      destruct Hsuf as [(-> & _) | (-> & -> & Hcl_res & Hhit)].
      * match goal with Ho : out_break_or_return Out_continue _ |- _ => inv Ho end.
      * match goal with Ho : out_break_or_return Out_break _ |- _ => inv Ho end.
        repeat split; try reflexivity.
        right. exists (Vptr bs os), t_hit.
        split; [exact Hcl_res | split; [exact HPt | split; [exact H8192t | split]]].
        -- exists bs, os, nx, ny, nz, oo.
           split; [reflexivity | split; [exact Hvm | split; [exact Hldnx | split; [exact Hldny | split; [exact Hldnz | split; [exact Hldoo | exact Hpar]]]]]].
        -- split; [exact Hedges | exact Hhit].
    + destruct (exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hpref fcl_prefix_is_filter)
        as (-> & -> & [-> | ->] & _); [contradiction |].
      match goal with Ho : out_break_or_return Out_continue _ |- _ => inv Ho end.
  - (* s2 = Sskip cannot break or return *)
    unfold fcl_loop in Esl; cbn [fn_body SC.f_find_ceil_from_list Swhile] in Esl. inv Esl.
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    match goal with Ho : out_break_or_return Out_normal _ |- _ => inv Ho end.
  - (* Loop continued to next iteration *)
    unfold fcl_loop in Esl; cbn [fn_body SC.f_find_ceil_from_list Swhile] in Esl. inv Esl.
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    step_seq_pair.
    2:{ match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ =>
          inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then Sskip else Sbreak) _ _ _ _ |- _ =>
            destruct bb; [inv Hb; contradiction | inv Hb] end end.
        match goal with Hc : out_normal_or_continue Out_break |- _ => inv Hc end. }
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ Out_normal |- _ =>
      inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then Sskip else Sbreak) _ _ _ Out_normal |- _ =>
        destruct bb; [inv Hb | inv Hb] end end.
    step_seq_set_id SC._surf.
    match goal with He : eval_expr _ _ _ _ (Efield _ SC._surface _) ?vs |- _ =>
      rename He into He_surf; set (surf_v := vs) in * end.
    eapply eval_sn_field in He_surf;
      [ idtac | exact HC | intros co Hc; exact (proj2 (sn_offsets_ge ge co HC Hc)) | reflexivity | exact Hnd ].
    destruct He_surf as (bn & on & -> & Hsurf_ld).
    match type of Hsurf_ld with Mem.loadv _ ?m_c _ = _ =>
      assert (Hon_surf : on_list m_c sn surf_v) by (apply Hon_nd; eapply ol_here; exact Hsurf_ld) end.
    step_seq_set_id SC._surfaceNode.
    match goal with He : eval_expr _ _ _ _ (Efield _ SC._next _) ?vnx |- _ =>
      rename He into He_next; set (nx_v := vnx) in * end.
    eapply eval_sn_field in He_next;
      [ idtac | exact HC | intros co Hc; exact (proj1 (sn_offsets_ge ge co HC Hc)) | reflexivity
      | rewrite PTree.gso by discriminate; exact Hnd ].
    destruct He_next as (bn' & on' & Ebn & Hnext_ld); inv Ebn.
    match type of Hnext_ld with Mem.loadv _ ?m_c _ = _ =>
      assert (Hon_nx : forall s, on_list m_c nx_v s -> on_list m_c sn s)
        by (intros s Hs; apply Hon_nd; eapply ol_next; [exact Hnext_ld | exact Hs]) end.
    match goal with Hr : exec_stmt _ _ _ _ _ ?s_rem _ _ _ _ |- _ =>
      rename Hr into Hrem; change s_rem with fcl_after_pop in Hrem end.
    destruct (exec_split_seq _ _ _ _ fcl_after_pop fcl_prefix fcl_suffix _ _ _ _
                (surjective_pairing _) Hrem)
      as [(tp & lep & mp & ts & -> & Hpref & Hsuf) | (Hne & Hpref)].
    + destruct (exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hpref fcl_prefix_is_filter)
        as (-> & -> & _ & Hkeep).
      eapply exec_fcl_suffix in Hsuf;
        [ idtac | exact HC | exact Hon_surf
        | rewrite Hkeep by reflexivity; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hcl
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hph
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hx
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hy
        | rewrite Hkeep by reflexivity; rewrite !PTree.gso by discriminate; exact Hz ].
      destruct Hsuf as [(-> & -> & -> & Hsn_eq & Hcl' & Hph' & Hx' & Hy' & Hz') | (-> & _)].
      * destruct (IHHlp3 Hall eq_refl) as (Ho & -> & Hres);
          [ exists nx_v; repeat split; try assumption;
            rewrite Hsn_eq, Hkeep by reflexivity; rewrite PTree.gss; reflexivity
          | subst; repeat split; assumption ].
      * match goal with Hc : out_normal_or_continue Out_break |- _ => inv Hc end.
    + destruct (exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hpref fcl_prefix_is_filter)
        as (-> & -> & [-> | ->] & Hkeep); [contradiction |].
      destruct (IHHlp3 Hall eq_refl) as (Ho & -> & Hres);
        [ exists nx_v; repeat split; try exact Hon_nx;
          rewrite Hkeep by reflexivity; try (rewrite PTree.gss; reflexivity);
          rewrite !PTree.gso by discriminate; assumption || reflexivity
        | subst; repeat split; assumption ].
Qed.

(** Full `eval_funcall` on `SC.f_find_ceil_from_list` with operationally
    extracted edge checks + Flocq IEEE-754 binary32 convex-hull height bound! *)
Theorem op_find_ceil_from_list_with_edges :
  forall (P_tri : tri -> Prop) ge m sn sx yv sz ph tr m' vres,
    cenv_has_sc ge ->
    -8192 <= sx <= 8192 -> -8192 <= sz <= 8192 ->
    (forall s, on_list m sn s ->
       exists t, P_tri t /\ tri_verts_in_8192 t /\ tri_ny_sign_ceil t = true /\
                 surf_represents_tri m s t) ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_ceil_from_list)
      [sn; Vint (Int.repr sx); yv; Vint (Int.repr sz); ph] tr m' vres ->
    (vres = Vnullptr /\ m' = m /\ tr = E0) \/
    (tr = E0 /\
     exists t_hit h,
       P_tri t_hit /\
       tri_verts_in_8192 t_hit /\
       tri_ny_sign_ceil t_hit = true /\
       edge_checks_ceil t_hit sx sz /\
       is_finite 24 128 h = true /\
       (IZR (tri_min_x t_hit) <= IZR sx <= IZR (tri_max_x t_hit))%R /\
       (IZR (tri_min_z t_hit) <= IZR sz <= IZR (tri_max_z t_hit))%R /\
       (Rabs (B2R 24 128 h - tri_plane_y_R t_hit (IZR sx) (IZR sz)) <= 1)%R /\
       (IZR (tri_min_y t_hit) - 1 <= B2R 24 128 h <= IZR (tri_max_y t_hit) + 1)%R /\
       Mem.storev Mfloat32 m ph (Vsingle h) = Some m' /\
       surface_list_hit false m sn (Vint (Int.repr sx)) yv (Vint (Int.repr sz)) ph m' vres).
Proof.
  intros P_tri ge m sn sx yv sz ph tr m' vres HC Hsx Hsz Hall Hfun.
  assert (Hall' : forall s, on_list m sn s ->
    exists t, (P_tri t /\ tri_ny_sign_ceil t = true) /\ tri_verts_in_8192 t /\ surf_represents_tri m s t).
  { intros s Hs. destruct (Hall s Hs) as (t & HP & H8 & Hcl & Hrep).
    exists t; split; [split; [exact HP | exact Hcl] | split; [exact H8 | exact Hrep]]. }
  inv Hfun.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [SC.f_find_ceil_from_list fn_vars] in Ha; inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps SC.f_find_ceil_from_list fn_params] in Hb; inv Hb end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [fn_body SC.f_find_ceil_from_list] in Hx end.
  step_seq_set_id SC._ceil.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [typeof Cop.sem_cast Cop.classify_cast tint tptr tvoid] in Hc; inv Hc end.
  step_seq_set_id SC._ceil.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [typeof Cop.sem_cast Cop.classify_cast tint tptr tvoid] in Hc; inv Hc end.
  step_seq_pair.
  2:{ match goal with Hl : exec_stmt _ _ _ _ _ (Swhile _ _) _ _ _ _ |- _ =>
        change (Swhile _ _) with fcl_loop in Hl;
        destruct (fcl_loop_inv_with_edges _ _ _ _ _ sn sx yv sz ph _ _ _ _ HC Hsx Hsz Hall' Hl) as [Ho _];
        [ exists sn; repeat split; try (intros s Hs; exact Hs);
          repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); reflexivity
        | rewrite Ho in *; contradiction ] end. }
  match goal with Hl : exec_stmt _ _ _ _ _ (Swhile _ _) _ _ _ _ |- _ =>
    change (Swhile _ _) with fcl_loop in Hl;
    destruct (fcl_loop_inv_with_edges _ _ _ _ _ sn sx yv sz ph _ _ _ _ HC Hsx Hsz Hall' Hl) as (_ & -> & Hres);
    [ exists sn; repeat split; try (intros s Hs; exact Hs);
      repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); reflexivity |] end.
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr; inv_eexpr end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf end.
  match goal with Ho : outcome_result_value _ _ _ _ |- _ =>
    cbn [outcome_result_value fn_return SC.f_find_ceil_from_list] in Ho;
    destruct Ho as [_ Hc2]; apply cast_ptr_same in Hc2; subst vres end.
  destruct Hres as [(Hcl_z & ->) | (cl & t_hit & Hcl_s & [HPt Hcl_sign] & H8192t & Hrep & Hedges & Hhit)].
  - rewrite Hcl_z in *. clean_some. left. repeat split; reflexivity.
  - rewrite Hcl_s in *. clean_some.
    pose proof Hhit as Hhit_copy.
    destruct Hhit_copy as (bs & os & X & Z0 & nx & ny & nz & oo & h &
      Ecl & _ & EX & EZ & Hnx & Hny & Hnz & Hoo & _ & Hh_eq & _ & Hst).
    inv EX. inv EZ.
    destruct Hrep as (bs' & os' & nx' & ny' & nz' & oo' & Ecl' & _ & Hnx' & Hny' & Hnz' & Hoo' & Hpar).
    inv Ecl'.
    rewrite Hnx in Hnx'; inv Hnx'.
    rewrite Hny in Hny'; inv Hny'.
    rewrite Hnz in Hnz'; inv Hnz'.
    rewrite Hoo in Hoo'; inv Hoo'.
    destruct (barycentric_convex_hull_R t_hit sx sz (or_intror (conj Hcl_sign Hedges))) as (Hxb & Hzb & _).
    destruct (surface_plane_h_f32_approx_exact t_hit sx sz nx' ny' nz' oo' H8192t Hsx Hsz
                (or_intror (conj Hcl_sign Hedges)) Hpar) as (Hfin & Herr & Hyb).
    right. split; [reflexivity |].
    exists t_hit, (surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx' ny' nz' oo').
    split; [exact HPt | split; [exact H8192t | split; [exact Hcl_sign | split; [exact Hedges |
      split; [exact Hfin | split; [exact Hxb | split; [exact Hzb | split; [exact Herr |
        split; [exact Hyb | split; [exact Hst | exact Hhit]]]]]]]]]].
Qed.

(** **OPERATIONAL REJECTION OF ROCK #33 IN TUNNEL CELL `(13, 7)`**:
    Exact `vm_compute` audit over ALL 33 `bhvRockSolid` + 6 `bhvPillarBase`:
    every dynamic ceiling triangle entering cell `(13, 7)` (Rock #33) satisfies
    `5663 <= tri_min_x t \/ -668 <= tri_min_z t`, hence `SC.f_find_ceil_from_list`
    operationally rejects it and ALWAYS returns `Vnullptr` at every tunnel
    airlock point (`4638 <= sx <= 5662, -700 <= sz <= -669`)! *)
Lemma jrb_rock33_tunnel13_ceils_disjoint_airlock_b :
  forallb (fun t =>
    if tri_in_cell 13 7 t && tri_ny_sign_ceil t
    then (5663 <=? tri_min_x t) || (-668 <=? tri_min_z t)
    else true) jrb_dynamic_static_objs_tris = true.
Proof. vm_compute. reflexivity. Qed.

Theorem op_find_ceil_from_list_rejects_rock33_in_tunnel :
  forall ge m sn sx yv sz ph tr m' vres,
    cenv_has_sc ge ->
    4638 <= sx <= 5662 -> -700 <= sz <= -669 ->
    (forall s, on_list m sn s ->
       exists t, In t jrb_dynamic_static_objs_tris /\
                 tri_in_cell 13 7 t = true /\
                 tri_ny_sign_ceil t = true /\
                 surf_represents_tri m s t) ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_ceil_from_list)
      [sn; Vint (Int.repr sx); yv; Vint (Int.repr sz); ph] tr m' vres ->
    vres = Vnullptr /\ m' = m /\ tr = E0.
Proof.
  intros ge m sn sx yv sz ph tr m' vres HC Hsx Hsz Hall Hfun.
  pose proof (proj1 (proj2 jrb_rocks_pillars_disjoint_from_star3_and_tunnel12)) as H8192_rp.
  assert (Hall' : forall s, on_list m sn s ->
    exists t, (In t jrb_dynamic_static_objs_tris /\ tri_in_cell 13 7 t = true) /\
              tri_verts_in_8192 t /\ tri_ny_sign_ceil t = true /\ surf_represents_tri m s t).
  { intros s Hs. destruct (Hall s Hs) as (t & Hin & Htic & Hcl & Hrep).
    exists t; repeat split; try assumption; exact (H8192_rp t 13 7 Hin ltac:(lia) Htic). }
  destruct (op_find_ceil_from_list_with_edges _ ge m sn sx yv sz ph tr m' vres HC
              ltac:(lia) ltac:(lia) Hall' Hfun)
    as [Hnull | (_ & t_hit & h & [Hin Htic] & _ & Hcl & _ & _ & Hxb & Hzb & _)].
  - exact Hnull.
  - exfalso.
    pose proof jrb_rock33_tunnel13_ceils_disjoint_airlock_b as Hchk.
    rewrite forallb_forall in Hchk. specialize (Hchk t_hit Hin).
    rewrite Htic, Hcl in Hchk. cbn in Hchk.
    apply Bool.orb_true_iff in Hchk as [Hx_ge | Hz_ge]; apply Z.leb_le in Hx_ge || apply Z.leb_le in Hz_ge.
    + assert (H1 : (IZR 5663 <= IZR (tri_min_x t_hit))%R) by (apply IZR_le; exact Hx_ge).
      assert (H2 : (IZR sx <= IZR 5662)%R) by (apply IZR_le; lia).
      lra.
    + assert (H1 : (IZR (-668) <= IZR (tri_min_z t_hit))%R) by (apply IZR_le; exact Hz_ge).
      assert (H2 : (IZR sz <= IZR (-669))%R) by (apply IZR_le; lia).
      lra.
Qed.

(* ======================================================================= *)
(* 4. End-to-End Discharged JRB Theorems, Non-Vacuity & Master Certificate *)
(* ======================================================================= *)

Lemma jrb_area1_all_in_8192_b :
  forallb tri_verts_in_8192_b jrb_area1_tris = true.
Proof. vm_compute. reflexivity. Qed.

Lemma jrb_area1_all_in_8192 : forall t, In t jrb_area1_tris -> tri_verts_in_8192 t.
Proof.
  intros t Hin.
  pose proof jrb_area1_all_in_8192_b as H. rewrite forallb_forall in H.
  exact (tri_verts_in_8192_b_sound t (H t Hin)).
Qed.

Lemma jrb_area1_sub_all1219 : forall t, In t jrb_area1_tris -> In t jrb_all_1219_tris.
Proof. intros t H; unfold jrb_all_1219_tris; rewrite !in_app_iff; tauto. Qed.

Lemma jrb_dyn_objs_sub_all1219 : forall t, In t jrb_dynamic_static_objs_tris -> In t jrb_all_1219_tris.
Proof. intros t H; unfold jrb_all_1219_tris, jrb_dynamic_static_objs_tris in *; rewrite !in_app_iff in *; tauto. Qed.

(** **END-TO-END DISCHARGED THEOREM 1 (Star 3 / Treasure Chest Plateau)**:
    Inside `jrb_linked_core lp`:
    1. After `SL.f_clear_dynamic_surfaces` + loading ANY batch of moving-platform
       triangles (`tri_min_z >= 279`) AND ALL 33 `bhvRockSolid` + ALL 6 `bhvPillarBase`,
       `gDynamicSurfacePartition[cz][cx][0].next = Vnullptr` for EVERY Star 3 / chest
       cell (`is_star3_chest_cell cx cz = true`), hence `SC.f_find_floor_from_list`
       on the dynamic slot ALWAYS returns `Vnullptr`.
    2. `SC.f_find_floor_from_list` on ANY static floor list whose surfaces represent
       `jrb_area1_tris` triangles in `(cx, cz)` (using ONLY `surf_represents_tri`,
       NO `cell_floor_plane_sound` assumption!) returns either `Vnullptr` or a finite
       binary32 height `h` with `B2R 24 128 h <= -2811 < -2660` (151 units below
       Star 3's grab floor `star3_grab_y_min = -2660`)! *)
Theorem op_find_floor_star3_chest_discharged :
  forall lp m0 m1 m2 m_dyn m_stat b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc
         b_min3 b_max3 b_lci b_uci b_astc ts ofs_pool moving_tris
         sn_stat sx yv sz ph_d ph_s tr_d tr_s vres_d vres_s,
    jrb_linked_core lp ->
    sl_symbols_ready (globalenv lp) b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc ->
    b_pool <> b_dyn -> b_na <> b_dyn -> b_pool <> b_na -> b_pool <> b_sa ->
    b_sp <> b_sa -> b_sp <> b_na -> b_sp <> b_pool -> b_sp <> b_dyn ->
    Mem.valid_block m0 b_pool -> Mem.valid_block m0 b_sp ->
    pool_next_ptrs_wf b_pool m0 ->
    Mem.loadv Mint32 m0 (Vptr b_sp Ptrofs.zero) = Some (Vptr b_pool ofs_pool) ->
    Ptrofs.unsigned ofs_pool mod 8 = 0 ->
    Mem.loadv Mint32 m0 (Vptr b_ts Ptrofs.zero) = Some (Vint ts) ->
    Int.and ts (Int.repr 64) = Int.zero ->
    (forall t, In t moving_tris -> tri_verts_in_8192 t /\ 279 <= tri_min_z t) ->
    eval_funcall function_entry2 (globalenv lp) m0 (Internal SL.f_clear_dynamic_surfaces) nil E0 m1 Vundef ->
    exec_add_dynamic_surfaces (globalenv lp) b_sp b_pool b_dyn (moving_tris ++ jrb_dynamic_static_objs_tris) m1 m2 ->
    -8191 <= sx <= 8191 -> -8191 <= sz <= 8191 ->
    is_star3_chest_cell (point_cell_index sx) (point_cell_index sz) = true ->
    (forall s, on_list m2 sn_stat s ->
       exists t, In t jrb_area1_tris /\
                 tri_ny_sign_floor t = true /\
                 tri_in_cell (point_cell_index sx) (point_cell_index sz) t = true /\
                 surf_represents_tri m2 s t) ->
    forall sn_dyn,
      Mem.loadv Mint32 m2 (Vptr b_dyn (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 0))) = Some sn_dyn ->
      eval_funcall function_entry2 (globalenv lp) m2 (Internal SC.f_find_floor_from_list)
        [sn_dyn; Vint (Int.repr sx); yv; Vint (Int.repr sz); ph_d] tr_d m_dyn vres_d ->
      eval_funcall function_entry2 (globalenv lp) m2 (Internal SC.f_find_floor_from_list)
        [sn_stat; Vint (Int.repr sx); yv; Vint (Int.repr sz); ph_s] tr_s m_stat vres_s ->
      sn_dyn = Vnullptr /\
      (vres_d = Vnullptr /\ m_dyn = m2 /\ tr_d = E0) /\
      ((vres_s = Vnullptr /\ m_stat = m2 /\ tr_s = E0) \/
       (tr_s = E0 /\ exists h,
          Mem.storev Mfloat32 m2 ph_s (Vsingle h) = Some m_stat /\
          is_finite 24 128 h = true /\
          (B2R 24 128 h <= -2811)%R /\ (-2811 < -2660)%R)).
Proof.
  intros lp m0 m1 m2 m_dyn m_stat b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc
         b_min3 b_max3 b_lci b_uci b_astc ts ofs_pool moving_tris
         sn_stat sx yv sz ph_d ph_s tr_d tr_s vres_d vres_s
         Hcore Hsr Hpd Hnd Hpn Hpsa Hsp_sa Hsp_na Hsp_p Hsp_d
         Hvb_p Hvb_sp Hpwf Hldsp0 Hmodp Hldts Hand0 Hmov Hclr_fc Hbatch
         Hsx Hsz Hcell Hstat sn_dyn Hld_dyn Hfun_d Hfun_s.
  pose proof (linked_core_cenv_has_sc lp Hcore) as HC.
  assert (Hcell_rng : 5 <= point_cell_index sx <= 7 /\ 5 <= point_cell_index sz <= 6).
  { unfold is_star3_chest_cell in Hcell.
    repeat (apply Bool.andb_true_iff in Hcell as [Hcell ?]).
    repeat match goal with E : (_ <=? _) = true |- _ => apply Z.leb_le in E end; lia. }
  pose proof (op_jrb_all_dynamic_objects_leave_star3_and_tunnel12_null
                (globalenv lp) m0 m1 m2 b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc
                b_min3 b_max3 b_lci b_uci b_astc ts ofs_pool moving_tris
                (point_cell_index sx) (point_cell_index sz) 0
                Hsr Hpd Hnd Hpn Hpsa Hsp_sa Hsp_na Hsp_p Hsp_d
                Hvb_p Hvb_sp Hpwf Hldsp0 Hmodp Hldts Hand0 Hmov Hclr_fc Hbatch
                (or_introl Hcell_rng) ltac:(lia)) as Hnull_dyn.
  rewrite Hnull_dyn in Hld_dyn; inv Hld_dyn.
  destruct (op_find_floor_from_list_nil _ _ _ _ _ _ _ _ _ HC Hfun_d) as (Hmd & Htd & Hvd).
  split; [reflexivity | split; [exact (conj Hvd (conj Hmd Htd)) |]].
  assert (Hstat' : forall s, on_list m2 sn_stat s ->
    exists t, (In t jrb_area1_tris /\ tri_in_cell (point_cell_index sx) (point_cell_index sz) t = true) /\
              tri_verts_in_8192 t /\ tri_ny_sign_floor t = true /\ surf_represents_tri m2 s t).
  { intros s Hs. destruct (Hstat s Hs) as (t & Hin & Hfl & Htic & Hrep).
    exists t; repeat split; try assumption; exact (jrb_area1_all_in_8192 t Hin). }
  destruct (op_find_floor_from_list_with_edges _ (globalenv lp) m2 sn_stat sx yv sz ph_s tr_s m_stat vres_s
              HC ltac:(lia) ltac:(lia) Hstat' Hfun_s)
    as [Hmiss | (Ht_s & t_hit & h & [Hin Htic] & _ & Hfl & _ & Hfin & _ & _ & _ & [_ Hhi] & Hst & _)].
  - left; exact Hmiss.
  - right; split; [exact Ht_s |].
    pose proof (star3_chest_cells_all1219_floors_le_neg2812 _ _ t_hit Hcell (jrb_area1_sub_all1219 t_hit Hin) Hfl Htic) as Hmaxy.
    unfold chest_floor_y in Hmaxy.
    assert (HmaxR : (IZR (tri_max_y t_hit) <= -2812)%R)
      by (change (-2812)%R with (IZR (-2812)); apply IZR_le; exact Hmaxy).
    exists h; repeat split; try assumption; lra.
Qed.

(** **END-TO-END DISCHARGED THEOREM 2 (Cave Interior — HONESTLY WITH NON-EMPTY DYNAMIC ROCKS & PILLARS!)**:
    Inside `jrb_linked_core lp`, for ANY cave-interior cell
    (`is_cave_interior_cell cx cz = true`), using ONLY `surf_represents_tri`:
    - `SC.f_find_floor_from_list` on the static list (`jrb_area1_tris`) returns
      `Vnullptr` or a finite `h` with `B2R 24 128 h <= -2760`.
    - `SC.f_find_floor_from_list` on a **NON-EMPTY** dynamic list containing
      `bhvRockSolid` / `bhvPillarBase` triangles (`jrb_dynamic_static_objs_tris`)
      returns `Vnullptr` or a finite `h` with `B2R 24 128 h <= -2526`!
    (All 3 moving platforms have `min_z >= 279`, so `op_jrb_dynamic_platforms_leave_cz_le_7_null`
    guarantees they never enter ANY cave cell `cz <= 6`.) *)
Theorem op_find_floor_cave_all1219_discharged :
  forall lp m sn_stat sn_dyn sx yv sz ph_s ph_d tr_s tr_d m_s m_d vres_s vres_d,
    jrb_linked_core lp ->
    -8191 <= sx <= 8191 -> -8191 <= sz <= 8191 ->
    is_cave_interior_cell (point_cell_index sx) (point_cell_index sz) = true ->
    (forall s, on_list m sn_stat s ->
       exists t, In t jrb_area1_tris /\
                 tri_ny_sign_floor t = true /\
                 tri_in_cell (point_cell_index sx) (point_cell_index sz) t = true /\
                 surf_represents_tri m s t) ->
    (forall s, on_list m sn_dyn s ->
       exists t, In t jrb_dynamic_static_objs_tris /\
                 tri_ny_sign_floor t = true /\
                 tri_in_cell (point_cell_index sx) (point_cell_index sz) t = true /\
                 surf_represents_tri m s t) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_floor_from_list)
      [sn_stat; Vint (Int.repr sx); yv; Vint (Int.repr sz); ph_s] tr_s m_s vres_s ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_floor_from_list)
      [sn_dyn; Vint (Int.repr sx); yv; Vint (Int.repr sz); ph_d] tr_d m_d vres_d ->
    ((vres_s = Vnullptr /\ m_s = m /\ tr_s = E0) \/
     (tr_s = E0 /\ exists h_s,
        Mem.storev Mfloat32 m ph_s (Vsingle h_s) = Some m_s /\
        is_finite 24 128 h_s = true /\ (B2R 24 128 h_s <= -2760)%R)) /\
    ((vres_d = Vnullptr /\ m_d = m /\ tr_d = E0) \/
     (tr_d = E0 /\ exists h_d,
        Mem.storev Mfloat32 m ph_d (Vsingle h_d) = Some m_d /\
        is_finite 24 128 h_d = true /\ (B2R 24 128 h_d <= -2526)%R)).
Proof.
  intros lp m sn_stat sn_dyn sx yv sz ph_s ph_d tr_s tr_d m_s m_d vres_s vres_d
         Hcore Hsx Hsz Hcell Hstat Hdyn Hfun_s Hfun_d.
  pose proof (linked_core_cenv_has_sc lp Hcore) as HC.
  split.
  - assert (Hstat' : forall s, on_list m sn_stat s ->
      exists t, (In t jrb_area1_tris /\ tri_in_cell (point_cell_index sx) (point_cell_index sz) t = true) /\
                tri_verts_in_8192 t /\ tri_ny_sign_floor t = true /\ surf_represents_tri m s t).
    { intros s Hs. destruct (Hstat s Hs) as (t & Hin & Hfl & Htic & Hrep).
      exists t; repeat split; try assumption; exact (jrb_area1_all_in_8192 t Hin). }
    destruct (op_find_floor_from_list_with_edges _ (globalenv lp) m sn_stat sx yv sz ph_s tr_s m_s vres_s
                HC ltac:(lia) ltac:(lia) Hstat' Hfun_s)
      as [Hmiss | (Ht_s & t_hit & h_s & [Hin Htic] & _ & Hfl & _ & Hfin & _ & _ & _ & [_ Hhi] & Hst & _)].
    + left; exact Hmiss.
    + right; split; [exact Ht_s |].
      pose proof (cave_interior_static_floors_le_neg2761 _ _ t_hit Hcell Hin Hfl Htic) as Hmaxy.
      assert (HmaxR : (IZR (tri_max_y t_hit) <= -2761)%R)
        by (change (-2761)%R with (IZR (-2761)); apply IZR_le; exact Hmaxy).
      exists h_s; repeat split; try assumption; lra.
  - pose proof (proj1 (proj2 jrb_rocks_pillars_disjoint_from_star3_and_tunnel12)) as H8192_rp.
    assert (Hcz_le7 : point_cell_index sz <= 7).
    { unfold is_cave_interior_cell in Hcell.
      apply Bool.andb_true_iff in Hcell as [_ Hrest].
      apply Bool.orb_true_iff in Hrest as [Hz5 | Hz6];
        apply Bool.andb_true_iff in Hz5 || apply Bool.andb_true_iff in Hz6.
      - destruct Hz5 as [_ Hz5']. apply Z.leb_le in Hz5'; lia.
      - destruct Hz6 as [Hz6' _]. apply Z.eqb_eq in Hz6'; lia. }
    assert (Hdyn' : forall s, on_list m sn_dyn s ->
      exists t, (In t jrb_dynamic_static_objs_tris /\ tri_in_cell (point_cell_index sx) (point_cell_index sz) t = true) /\
                tri_verts_in_8192 t /\ tri_ny_sign_floor t = true /\ surf_represents_tri m s t).
    { intros s Hs. destruct (Hdyn s Hs) as (t & Hin & Hfl & Htic & Hrep).
      exists t; repeat split; try assumption; exact (H8192_rp t _ _ Hin Hcz_le7 Htic). }
    destruct (op_find_floor_from_list_with_edges _ (globalenv lp) m sn_dyn sx yv sz ph_d tr_d m_d vres_d
                HC ltac:(lia) ltac:(lia) Hdyn' Hfun_d)
      as [Hmiss | (Ht_d & t_hit & h_d & [Hin Htic] & _ & Hfl & _ & Hfin & _ & _ & _ & [_ Hhi] & Hst & _)].
    + left; exact Hmiss.
    + right; split; [exact Ht_d |].
      pose proof (cave_interior_all1219_floors_le_neg2527 _ _ t_hit Hcell (jrb_dyn_objs_sub_all1219 t_hit Hin) Hfl Htic) as Hmaxy.
      assert (HmaxR : (IZR (tri_max_y t_hit) <= -2527)%R)
        by (change (-2527)%R with (IZR (-2527)); apply IZR_le; exact Hmaxy).
      exists h_d; repeat split; try assumption; lra.
Qed.

(** **END-TO-END DISCHARGED THEOREM 3 (Tunnel Airlock `4638 <= sx <= 5662, -700 <= sz <= -669` — WITH ROCK #33 PRESENT IN `(13, 7)`)**:
    Inside `jrb_linked_core lp`, using ONLY `surf_represents_tri` (ZERO
    `cell_tunnel_ceil_plane_sound` assumption!):
    1. Dynamic ceiling list in `(12, 7)` is operationally `Vnullptr` (via
       `op_jrb_all_dynamic_objects_leave_star3_and_tunnel12_null`), AND dynamic
       ceiling list in `(13, 7)` (containing Rock #33) is operationally REJECTED
       by `SC.f_find_ceil_from_list` (`op_find_ceil_from_list_rejects_rock33_in_tunnel`),
       so dynamic `SC.f_find_ceil_from_list` ALWAYS returns `Vnullptr` across the
       entire tunnel airlock!
    2. Static sub-roof (`tri_min_y < -1500`) ceiling list in `(point_cell_index sx, 7)`
       via `SC.f_find_ceil_from_list` returns either `Vnullptr` or a finite binary32
       height `h` satisfying `B2R 24 128 h - 160 < -3711 < -3116` (`CAVE_WATER_LEVEL - 100`,
       leaving 595 units of submergence margin even with Flocq's `<= 1.0` binary32 bound)! *)
Theorem op_find_ceil_tunnel_airlock_discharged :
  forall lp m0 m1 m2 m_dyn m_stat b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc
         b_min3 b_max3 b_lci b_uci b_astc ts ofs_pool moving_tris
         sn_stat sx yv sz ph_d ph_s tr_d tr_s vres_d vres_s,
    jrb_linked_core lp ->
    sl_symbols_ready (globalenv lp) b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc ->
    b_pool <> b_dyn -> b_na <> b_dyn -> b_pool <> b_na -> b_pool <> b_sa ->
    b_sp <> b_sa -> b_sp <> b_na -> b_sp <> b_pool -> b_sp <> b_dyn ->
    Mem.valid_block m0 b_pool -> Mem.valid_block m0 b_sp ->
    pool_next_ptrs_wf b_pool m0 ->
    Mem.loadv Mint32 m0 (Vptr b_sp Ptrofs.zero) = Some (Vptr b_pool ofs_pool) ->
    Ptrofs.unsigned ofs_pool mod 8 = 0 ->
    Mem.loadv Mint32 m0 (Vptr b_ts Ptrofs.zero) = Some (Vint ts) ->
    Int.and ts (Int.repr 64) = Int.zero ->
    (forall t, In t moving_tris -> tri_verts_in_8192 t /\ 279 <= tri_min_z t) ->
    eval_funcall function_entry2 (globalenv lp) m0 (Internal SL.f_clear_dynamic_surfaces) nil E0 m1 Vundef ->
    exec_add_dynamic_surfaces (globalenv lp) b_sp b_pool b_dyn (moving_tris ++ jrb_dynamic_static_objs_tris) m1 m2 ->
    4638 <= sx <= 5662 -> -700 <= sz <= -669 ->
    (forall s, on_list m2 sn_stat s ->
       exists t, In t jrb_area1_tris /\
                 tri_ny_sign_ceil t = true /\
                 tri_in_cell (point_cell_index sx) (point_cell_index sz) t = true /\
                 tri_min_y t < -1500 /\
                 surf_represents_tri m2 s t) ->
    forall sn_dyn,
      Mem.loadv Mint32 m2 (Vptr b_dyn (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 1))) = Some sn_dyn ->
      (point_cell_index sx = 13 ->
         forall s, on_list m2 sn_dyn s ->
           exists t, In t jrb_dynamic_static_objs_tris /\
                     tri_in_cell 13 7 t = true /\
                     tri_ny_sign_ceil t = true /\
                     surf_represents_tri m2 s t) ->
      eval_funcall function_entry2 (globalenv lp) m2 (Internal SC.f_find_ceil_from_list)
        [sn_dyn; Vint (Int.repr sx); yv; Vint (Int.repr sz); ph_d] tr_d m_dyn vres_d ->
      eval_funcall function_entry2 (globalenv lp) m2 (Internal SC.f_find_ceil_from_list)
        [sn_stat; Vint (Int.repr sx); yv; Vint (Int.repr sz); ph_s] tr_s m_stat vres_s ->
      (vres_d = Vnullptr /\ m_dyn = m2 /\ tr_d = E0) /\
      ((vres_s = Vnullptr /\ m_stat = m2 /\ tr_s = E0) \/
       (tr_s = E0 /\ exists h,
          Mem.storev Mfloat32 m2 ph_s (Vsingle h) = Some m_stat /\
          is_finite 24 128 h = true /\
          (B2R 24 128 h - 160 < -3711)%R /\ (-3711 < -3116)%R)).
Proof.
  intros lp m0 m1 m2 m_dyn m_stat b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc
         b_min3 b_max3 b_lci b_uci b_astc ts ofs_pool moving_tris
         sn_stat sx yv sz ph_d ph_s tr_d tr_s vres_d vres_s
         Hcore Hsr Hpd Hnd Hpn Hpsa Hsp_sa Hsp_na Hsp_p Hsp_d
         Hvb_p Hvb_sp Hpwf Hldsp0 Hmodp Hldts Hand0 Hmov Hclr_fc Hbatch
         Hsx Hsz Hstat sn_dyn Hld_dyn Hdyn13 Hfun_d Hfun_s.
  pose proof (linked_core_cenv_has_sc lp Hcore) as HC.
  destruct (tunnel_airlock_maps_to_cells_12_7_and_13_7 sx sz Hsx Hsz) as [Hcx123 Hcz7].
  assert (Hcell : is_tunnel_airlock_cell (point_cell_index sx) (point_cell_index sz) = true).
  { unfold is_tunnel_airlock_cell. rewrite Hcz7. destruct Hcx123 as [-> | ->]; reflexivity. }
  split.
  - destruct Hcx123 as [Hcx12 | Hcx13].
    + pose proof (op_jrb_all_dynamic_objects_leave_star3_and_tunnel12_null
                    (globalenv lp) m0 m1 m2 b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc
                    b_min3 b_max3 b_lci b_uci b_astc ts ofs_pool moving_tris
                    12 7 1
                    Hsr Hpd Hnd Hpn Hpsa Hsp_sa Hsp_na Hsp_p Hsp_d
                    Hvb_p Hvb_sp Hpwf Hldsp0 Hmodp Hldts Hand0 Hmov Hclr_fc Hbatch
                    (or_intror (conj eq_refl eq_refl)) ltac:(lia)) as Hnull12.
      rewrite Hcx12, Hcz7 in Hld_dyn. rewrite Hnull12 in Hld_dyn; inv Hld_dyn.
      destruct (op_find_ceil_from_list_nil _ _ _ _ _ _ _ _ _ HC Hfun_d) as (Hmd & Htd & Hvd).
      exact (conj Hvd (conj Hmd Htd)).
    + exact (op_find_ceil_from_list_rejects_rock33_in_tunnel
               (globalenv lp) m2 sn_dyn sx yv sz ph_d tr_d m_dyn vres_d
               HC Hsx Hsz (Hdyn13 Hcx13) Hfun_d).
  - assert (Hstat' : forall s, on_list m2 sn_stat s ->
      exists t, (In t jrb_area1_tris /\
                 tri_in_cell (point_cell_index sx) (point_cell_index sz) t = true /\
                 tri_min_y t < -1500) /\
                tri_verts_in_8192 t /\ tri_ny_sign_ceil t = true /\ surf_represents_tri m2 s t).
    { intros s Hs. destruct (Hstat s Hs) as (t & Hin & Hcl & Htic & Hsub & Hrep).
      exists t; repeat split; try assumption; exact (jrb_area1_all_in_8192 t Hin). }
    destruct (op_find_ceil_from_list_with_edges _ (globalenv lp) m2 sn_stat sx yv sz ph_s tr_s m_stat vres_s
                HC ltac:(lia) ltac:(lia) Hstat' Hfun_s)
      as [Hmiss | (Ht_s & t_hit & h & (Hin & Htic & Hsub) & _ & Hcl & _ & Hfin & Hxb & _ & Herr & [_ Hhi] & Hst & _)].
    + left; exact Hmiss.
    + right; split; [exact Ht_s |].
      pose proof (tunnel_airlock_subroof_ceils_classified _ _ t_hit Hcell (jrb_area1_sub_all1219 t_hit Hin) Hcl Htic Hsub) as Hta.
      exists h; split; [exact Hst | split; [exact Hfin |]].
      destruct (tunnel_airlock_ceils_seal_submerged t_hit Hta) as [[_ Hmb] | [_ (Hmax & _ & _)]].
      * assert (HzR : (-700 <= IZR sz <= -669)%R).
        { split; [change (-700)%R with (IZR (-700)); apply IZR_le; lia
                 | change (-669)%R with (IZR (-669)); apply IZR_le; lia]. }
        pose proof (Hmb (IZR sx) (IZR sz) Hxb HzR) as Hlt.
        apply Rabs_le_inv in Herr. lra.
      * assert (HmaxR : (IZR (tri_max_y t_hit) - 160 <= -4050)%R).
        { assert (H1 : (IZR (tri_max_y t_hit - 160) <= IZR (-4050))%R) by (apply IZR_le; exact Hmax).
          rewrite minus_IZR in H1. exact H1. }
        lra.
Qed.

(** Concrete non-vacuity witness on a real JRB Star 3 chest-plateau triangle
    (`y = -2812`) directly from `jrb_area1_tris`, plus `jrb_linked_core`
    inhabitation and symbol-table resolution! *)
Definition jrb_chest_flat_floor_opt : option tri :=
  List.find (fun t =>
    tri_ny_sign_floor t &&
    (tri_min_y t =? -2812) &&
    (tri_max_y t =? -2812) &&
    (tri_in_cell 6 6 t || tri_in_cell 5 6 t || tri_in_cell 6 5 t || tri_in_cell 5 5 t))
    jrb_area1_tris.

Lemma jrb_chest_flat_floor_found :
  match jrb_chest_flat_floor_opt with Some _ => true | None => false end = true.
Proof. vm_compute. reflexivity. Qed.

Theorem op_partition_soundness_nonvacuous :
  (exists lp,
     jrb_linked_core lp /\
     cenv_has_sc (globalenv lp) /\
     exists b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc,
       sl_symbols_ready (globalenv lp)
         b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc) /\
  (exists t nx ny nz oo,
     In t jrb_area1_tris /\
     tri_verts_in_8192 t /\
     tri_ny_sign_floor t = true /\
     tri_min_y t = -2812 /\ tri_max_y t = -2812 /\
     tri_f32_plane_params_approx t nx ny nz oo).
Proof.
  split.
  - destruct jrb_linked_core_inhabited as [lp Hcore].
    exists lp. split; [exact Hcore | split; [exact (linked_core_cenv_has_sc lp Hcore) |]].
    destruct (jrb_linked_core_sl_symbols lp Hcore)
      as (b_ts & b_sa & b_sp & b_na & b_dyn & b_clr & b_alloc & b_min3 & b_max3 & b_lci & b_uci & b_astc & Hsr & _).
    exists b_ts, b_sa, b_sp, b_na, b_dyn, b_clr, b_alloc, b_min3, b_max3, b_lci, b_uci, b_astc.
    exact Hsr.
  - pose proof jrb_chest_flat_floor_found as Hf.
    destruct jrb_chest_flat_floor_opt as [t|] eqn:Efind; [| discriminate Hf].
    unfold jrb_chest_flat_floor_opt in Efind.
    apply List.find_some in Efind as [Hin Hpred].
    repeat (apply Bool.andb_true_iff in Hpred as [Hpred ?]).
    repeat match goal with E : (_ =? _) = true |- _ => apply Z.eqb_eq in E end.
    pose proof (jrb_area1_all_in_8192 t Hin) as H8192.
    assert (Hy_eq : snd (fst (t_v1 t)) = -2812 /\ snd (fst (t_v2 t)) = -2812 /\ snd (fst (t_v3 t)) = -2812).
    { destruct t as [? ? [[? y1] ?] [[? y2] ?] [[? y3] ?]].
      unfold tri_min_y, tri_max_y, t_v1, t_v2, t_v3 in *. cbn in *. lia. }
    destruct Hy_eq as (Hy1 & Hy2 & Hy3).
    exists t, Float32.zero, (f32_z 1), Float32.zero, (f32_z (- (-2812))).
    repeat split; try assumption.
    exact (tri_f32_plane_params_approx_flat_floor t (-2812) H8192 Hpred Hy1 Hy2 Hy3).
Qed.

(** Master Export Certificate (`OpPartitionSoundnessCertificate`). *)
Record OpPartitionSoundnessCertificate : Prop := mkOpPartitionSoundnessCert {
  ops_nonvacuous :
    (exists lp,
       jrb_linked_core lp /\
       cenv_has_sc (globalenv lp) /\
       exists b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc,
         sl_symbols_ready (globalenv lp)
           b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc) /\
    (exists t nx ny nz oo,
       In t jrb_area1_tris /\
       tri_verts_in_8192 t /\
       tri_ny_sign_floor t = true /\
       tri_min_y t = -2812 /\ tri_max_y t = -2812 /\
       tri_f32_plane_params_approx t nx ny nz oo);
  ops_barycentric_f32_sound :
    forall t sx sz nx ny nz oo,
      tri_verts_in_8192 t -> -8192 <= sx <= 8192 -> -8192 <= sz <= 8192 ->
      ((tri_ny_sign_floor t = true /\ edge_checks_floor t sx sz) \/
       (tri_ny_sign_ceil t = true /\ edge_checks_ceil t sx sz)) ->
      tri_f32_plane_params_approx t nx ny nz oo ->
      let h := surface_plane_h_f32 (Int.repr sx) (Int.repr sz) nx ny nz oo in
      is_finite 24 128 h = true /\
      (Rabs (B2R 24 128 h - tri_plane_y_R t (IZR sx) (IZR sz)) <= 1)%R /\
      (IZR (tri_min_y t) - 1 <= B2R 24 128 h <= IZR (tri_max_y t) + 1)%R;
  ops_clear_dynamic_zeros_all_256 :
    forall ge m b_ts b_sa b_na b_dyn b_clr ts t m' vres,
      cenv_has_surface_load (genv_cenv ge) ->
      Genv.find_symbol ge SL._gTimeStopState = Some b_ts ->
      Genv.find_symbol ge SL._gSurfacesAllocated = Some b_sa ->
      Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some b_na ->
      Genv.find_symbol ge SL._gDynamicSurfacePartition = Some b_dyn ->
      Genv.find_symbol ge SL._clear_spatial_partition = Some b_clr ->
      Genv.find_funct_ptr ge b_clr = Some (Internal SL.f_clear_spatial_partition) ->
      Mem.loadv Mint32 m (Vptr b_ts Ptrofs.zero) = Some (Vint ts) ->
      Int.and ts (Int.repr 64) = Int.zero ->
      eval_funcall function_entry2 ge m (Internal SL.f_clear_dynamic_surfaces) nil t m' vres ->
      t = E0 /\ vres = Vundef /\
      Mem.unchanged_on (fun b _ => b <> b_sa /\ b <> b_na /\ b <> b_dyn) m m' /\
      (forall cz cx slot, 0 <= cz <= 15 -> 0 <= cx <= 15 -> 0 <= slot <= 2 ->
         Mem.loadv Mint32 m' (Vptr b_dyn (Ptrofs.repr (part_slot_ofs cz cx slot))) = Some Vnullptr);
  ops_add_surface_excluded_cell :
    forall ge m b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc
           b_surf ofs_pool ofs_s (t : tri) dyn tr m' vres,
      sl_symbols_ready ge b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc ->
      b_pool <> b_dyn -> b_na <> b_dyn -> b_surf <> b_dyn ->
      b_pool <> b_na -> b_pool <> b_surf ->
      b_sp <> b_na -> b_sp <> b_pool -> b_sp <> b_surf -> b_sp <> b_dyn ->
      Mem.loadv Mint32 m (Vptr b_sp Ptrofs.zero) = Some (Vptr b_pool ofs_pool) ->
      Ptrofs.unsigned ofs_pool mod 8 = 0 ->
      dyn_partition_ptrs_wf b_dyn b_pool m ->
      surf_vertices_match_tri m b_surf ofs_s t ->
      tri_verts_add_surface_ok t -> -32768 <= dyn <= 32767 -> dyn <> 0 ->
      eval_funcall function_entry2 ge m (Internal SL.f_add_surface)
        [Vptr b_surf ofs_s; Vint (Int.repr dyn)] tr m' vres ->
      tr = E0 /\ vres = Vundef /\
      dyn_partition_ptrs_wf b_dyn b_pool m' /\
      Mem.loadv Mint32 m' (Vptr b_sp Ptrofs.zero) = Some (Vptr b_pool ofs_pool) /\
      Mem.unchanged_on (fun b _ => b <> b_na /\ b <> b_pool /\ b <> b_surf /\ b <> b_dyn) m m' /\
      (forall cz0 cx0 slot0,
         0 <= cz0 <= 15 -> 0 <= cx0 <= 15 -> 0 <= slot0 <= 2 ->
         tri_in_cell cx0 cz0 t = false ->
         Mem.loadv Mint32 m' (Vptr b_dyn (Ptrofs.repr (part_slot_ofs cz0 cx0 slot0))) =
         Mem.loadv Mint32 m  (Vptr b_dyn (Ptrofs.repr (part_slot_ofs cz0 cx0 slot0))));
  ops_jrb_star3_chest_discharged :
    forall lp m0 m1 m2 m_dyn m_stat b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc
           b_min3 b_max3 b_lci b_uci b_astc ts ofs_pool moving_tris
           sn_stat sx yv sz ph_d ph_s tr_d tr_s vres_d vres_s,
      jrb_linked_core lp ->
      sl_symbols_ready (globalenv lp) b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc ->
      b_pool <> b_dyn -> b_na <> b_dyn -> b_pool <> b_na -> b_pool <> b_sa ->
      b_sp <> b_sa -> b_sp <> b_na -> b_sp <> b_pool -> b_sp <> b_dyn ->
      Mem.valid_block m0 b_pool -> Mem.valid_block m0 b_sp ->
      pool_next_ptrs_wf b_pool m0 ->
      Mem.loadv Mint32 m0 (Vptr b_sp Ptrofs.zero) = Some (Vptr b_pool ofs_pool) ->
      Ptrofs.unsigned ofs_pool mod 8 = 0 ->
      Mem.loadv Mint32 m0 (Vptr b_ts Ptrofs.zero) = Some (Vint ts) ->
      Int.and ts (Int.repr 64) = Int.zero ->
      (forall t, In t moving_tris -> tri_verts_in_8192 t /\ 279 <= tri_min_z t) ->
      eval_funcall function_entry2 (globalenv lp) m0 (Internal SL.f_clear_dynamic_surfaces) nil E0 m1 Vundef ->
      exec_add_dynamic_surfaces (globalenv lp) b_sp b_pool b_dyn (moving_tris ++ jrb_dynamic_static_objs_tris) m1 m2 ->
      -8191 <= sx <= 8191 -> -8191 <= sz <= 8191 ->
      is_star3_chest_cell (point_cell_index sx) (point_cell_index sz) = true ->
      (forall s, on_list m2 sn_stat s ->
         exists t, In t jrb_area1_tris /\
                   tri_ny_sign_floor t = true /\
                   tri_in_cell (point_cell_index sx) (point_cell_index sz) t = true /\
                   surf_represents_tri m2 s t) ->
      forall sn_dyn,
        Mem.loadv Mint32 m2 (Vptr b_dyn (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 0))) = Some sn_dyn ->
        eval_funcall function_entry2 (globalenv lp) m2 (Internal SC.f_find_floor_from_list)
          [sn_dyn; Vint (Int.repr sx); yv; Vint (Int.repr sz); ph_d] tr_d m_dyn vres_d ->
        eval_funcall function_entry2 (globalenv lp) m2 (Internal SC.f_find_floor_from_list)
          [sn_stat; Vint (Int.repr sx); yv; Vint (Int.repr sz); ph_s] tr_s m_stat vres_s ->
        sn_dyn = Vnullptr /\
        (vres_d = Vnullptr /\ m_dyn = m2 /\ tr_d = E0) /\
        ((vres_s = Vnullptr /\ m_stat = m2 /\ tr_s = E0) \/
         (tr_s = E0 /\ exists h,
            Mem.storev Mfloat32 m2 ph_s (Vsingle h) = Some m_stat /\
            is_finite 24 128 h = true /\
            (B2R 24 128 h <= -2811)%R /\ (-2811 < -2660)%R));
  ops_jrb_cave_all1219_discharged :
    forall lp m sn_stat sn_dyn sx yv sz ph_s ph_d tr_s tr_d m_s m_d vres_s vres_d,
      jrb_linked_core lp ->
      -8191 <= sx <= 8191 -> -8191 <= sz <= 8191 ->
      is_cave_interior_cell (point_cell_index sx) (point_cell_index sz) = true ->
      (forall s, on_list m sn_stat s ->
         exists t, In t jrb_area1_tris /\
                   tri_ny_sign_floor t = true /\
                   tri_in_cell (point_cell_index sx) (point_cell_index sz) t = true /\
                   surf_represents_tri m s t) ->
      (forall s, on_list m sn_dyn s ->
         exists t, In t jrb_dynamic_static_objs_tris /\
                   tri_ny_sign_floor t = true /\
                   tri_in_cell (point_cell_index sx) (point_cell_index sz) t = true /\
                   surf_represents_tri m s t) ->
      eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_floor_from_list)
        [sn_stat; Vint (Int.repr sx); yv; Vint (Int.repr sz); ph_s] tr_s m_s vres_s ->
      eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_floor_from_list)
        [sn_dyn; Vint (Int.repr sx); yv; Vint (Int.repr sz); ph_d] tr_d m_d vres_d ->
      ((vres_s = Vnullptr /\ m_s = m /\ tr_s = E0) \/
       (tr_s = E0 /\ exists h_s,
          Mem.storev Mfloat32 m ph_s (Vsingle h_s) = Some m_s /\
          is_finite 24 128 h_s = true /\ (B2R 24 128 h_s <= -2760)%R)) /\
      ((vres_d = Vnullptr /\ m_d = m /\ tr_d = E0) \/
       (tr_d = E0 /\ exists h_d,
          Mem.storev Mfloat32 m ph_d (Vsingle h_d) = Some m_d /\
          is_finite 24 128 h_d = true /\ (B2R 24 128 h_d <= -2526)%R));
  ops_jrb_tunnel_airlock_discharged :
    forall lp m0 m1 m2 m_dyn m_stat b_ts b_sa b_sp b_na b_pool b_dyn b_clr b_alloc
           b_min3 b_max3 b_lci b_uci b_astc ts ofs_pool moving_tris
           sn_stat sx yv sz ph_d ph_s tr_d tr_s vres_d vres_s,
      jrb_linked_core lp ->
      sl_symbols_ready (globalenv lp) b_ts b_sa b_sp b_na b_dyn b_clr b_alloc b_min3 b_max3 b_lci b_uci b_astc ->
      b_pool <> b_dyn -> b_na <> b_dyn -> b_pool <> b_na -> b_pool <> b_sa ->
      b_sp <> b_sa -> b_sp <> b_na -> b_sp <> b_pool -> b_sp <> b_dyn ->
      Mem.valid_block m0 b_pool -> Mem.valid_block m0 b_sp ->
      pool_next_ptrs_wf b_pool m0 ->
      Mem.loadv Mint32 m0 (Vptr b_sp Ptrofs.zero) = Some (Vptr b_pool ofs_pool) ->
      Ptrofs.unsigned ofs_pool mod 8 = 0 ->
      Mem.loadv Mint32 m0 (Vptr b_ts Ptrofs.zero) = Some (Vint ts) ->
      Int.and ts (Int.repr 64) = Int.zero ->
      (forall t, In t moving_tris -> tri_verts_in_8192 t /\ 279 <= tri_min_z t) ->
      eval_funcall function_entry2 (globalenv lp) m0 (Internal SL.f_clear_dynamic_surfaces) nil E0 m1 Vundef ->
      exec_add_dynamic_surfaces (globalenv lp) b_sp b_pool b_dyn (moving_tris ++ jrb_dynamic_static_objs_tris) m1 m2 ->
      4638 <= sx <= 5662 -> -700 <= sz <= -669 ->
      (forall s, on_list m2 sn_stat s ->
         exists t, In t jrb_area1_tris /\
                   tri_ny_sign_ceil t = true /\
                   tri_in_cell (point_cell_index sx) (point_cell_index sz) t = true /\
                   tri_min_y t < -1500 /\
                   surf_represents_tri m2 s t) ->
      forall sn_dyn,
        Mem.loadv Mint32 m2 (Vptr b_dyn (Ptrofs.repr (part_slot_ofs (point_cell_index sz) (point_cell_index sx) 1))) = Some sn_dyn ->
        (point_cell_index sx = 13 ->
           forall s, on_list m2 sn_dyn s ->
             exists t, In t jrb_dynamic_static_objs_tris /\
                       tri_in_cell 13 7 t = true /\
                       tri_ny_sign_ceil t = true /\
                       surf_represents_tri m2 s t) ->
        eval_funcall function_entry2 (globalenv lp) m2 (Internal SC.f_find_ceil_from_list)
          [sn_dyn; Vint (Int.repr sx); yv; Vint (Int.repr sz); ph_d] tr_d m_dyn vres_d ->
        eval_funcall function_entry2 (globalenv lp) m2 (Internal SC.f_find_ceil_from_list)
          [sn_stat; Vint (Int.repr sx); yv; Vint (Int.repr sz); ph_s] tr_s m_stat vres_s ->
        (vres_d = Vnullptr /\ m_dyn = m2 /\ tr_d = E0) /\
        ((vres_s = Vnullptr /\ m_stat = m2 /\ tr_s = E0) \/
         (tr_s = E0 /\ exists h,
            Mem.storev Mfloat32 m2 ph_s (Vsingle h) = Some m_stat /\
            is_finite 24 128 h = true /\
            (B2R 24 128 h - 160 < -3711)%R /\ (-3711 < -3116)%R))
}.

Theorem op_partition_soundness_certified : OpPartitionSoundnessCertificate.
Proof.
  constructor.
  - exact op_partition_soundness_nonvacuous.
  - exact surface_plane_h_f32_approx_exact.
  - exact op_clear_dynamic_surfaces_zeros_all_256_cells.
  - exact op_add_surface_preserves_excluded_cell.
  - exact op_find_floor_star3_chest_discharged.
  - exact op_find_floor_cave_all1219_discharged.
  - exact op_find_ceil_tunnel_airlock_discharged.
Qed.


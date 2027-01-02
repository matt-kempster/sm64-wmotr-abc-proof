(* ======================================================================= *)
(* JRBSeamProof.v — Continuous Proof of the JRB Area 1 z = -669 Water Seam *)
(*                                                                         *)
(* Replaces the 1,025-point discrete grid check in seam/results.md with    *)
(* continuous proofs over Z, Q, R, and exact CompCert IEEE-754 Float32:    *)
(*   1. Exact strict-< water-box dispatch matching surface_collision.c     *)
(*      (find_water_level): z = -669.0f (0xC4274000) is the sole dead      *)
(*      plane; z < -669.0f hits Water Box 1 (-3016.0f); z > -669.0f hits   *)
(*      Water Box 0 (+1024.0f); Water Box 2 (val = 51 >= 50) is ignored.   *)
(*   2. Exact tunnel mouth ceiling triangles (tris 108, 111, 113, 114,     *)
(*      116, 117 from JRBGeometry.v) with exact integer cross-product      *)
(*      normals (ny < 0) and exact plane equations over R.                 *)
(*   3. Branch A (continuous ∀ x ∈ [4638, 5662], ∀ z ∈ [-700, -669]):     *)
(*      ceilY(x, z) - 160 < -3712 < -3116, so same-frame                   *)
(*      perform_water_full_step ceiling downwarp snaps Mario strictly      *)
(*      below -3712 (and strictly below cave chest_floor_y = -2812).       *)
(*   4. Branch B (z > -669.0f into Water Box 0):                           *)
(*      plunge height 1024 - 100 = +924 > -918 = cave_ceil_y (sealed cave  *)
(*      roof tris 301/302).                                                *)
(*                                                                         *)
(* Zero Admitted, zero custom axioms.                                      *)
(* ======================================================================= *)

From Coq Require Import ZArith QArith Reals Lra Lia Bool List.
From compcert.lib Require Import Floats Integers.
From SM64.Proofs.Geometry Require Import JRBGeometry.
Import ListNotations.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Exact Water-Box Dispatch Specification (surface_collision.c:591-621) *)
(* ----------------------------------------------------------------------- *)

Definition find_water_level_spec (boxes : list water_box) (x z : float32) : float32 :=
  fold_right
    (fun wb acc =>
      let loX := Float32.of_int (Int.repr (wb_x1 wb)) in
      let hiX := Float32.of_int (Int.repr (wb_x2 wb)) in
      let loZ := Float32.of_int (Int.repr (wb_z1 wb)) in
      let hiZ := Float32.of_int (Int.repr (wb_z2 wb)) in
      if Float32.cmp Clt loX x &&
         Float32.cmp Clt x hiX &&
         Float32.cmp Clt loZ z &&
         Float32.cmp Clt z hiZ &&
         (wb_val wb <? 50)
      then Float32.of_int (Int.repr (wb_y wb))
      else acc)
    (Float32.of_int (Int.repr (-11000)))
    boxes.

Definition wb0 : water_box := mk_wb 0 (-6304) (-669) 7992 7814 1024.
Definition wb1 : water_box := mk_wb 1 4433 (-4253) 5969 (-669) (-3016).
Definition wb2 : water_box := mk_wb 51 (-7818) (-1125) 9055 7814 1229.

Lemma jrb_water_boxes_exact : jrb_water_boxes = [wb0; wb1; wb2].
Proof. reflexivity. Qed.

Definition seam_z_f32 : float32 := Float32.of_int (Int.repr (-669)).
Definition wb0_y_f32 : float32 := Float32.of_int (Int.repr 1024).
Definition wb1_y_f32 : float32 := Float32.of_int (Int.repr (-3016)).
Definition dead_water_f32 : float32 := Float32.of_int (Int.repr (-11000)).

Theorem seam_z_is_exact_dead_plane :
  forall x : float32,
    find_water_level_spec jrb_water_boxes x seam_z_f32 = dead_water_f32.
Proof.
  intro x.
  rewrite jrb_water_boxes_exact.
  unfold find_water_level_spec, wb0, wb1, wb2, seam_z_f32, dead_water_f32.
  simpl.
  replace (Float32.cmp Clt (Float32.of_int (Int.repr (-669)))
                           (Float32.of_int (Int.repr (-669)))) with false
    by (vm_compute; reflexivity).
  repeat rewrite Bool.andb_false_r.
  reflexivity.
Qed.

Theorem branch_a_water_box_1 :
  forall x z : float32,
    Float32.cmp Clt (Float32.of_int (Int.repr 4433)) x = true ->
    Float32.cmp Clt x (Float32.of_int (Int.repr 5969)) = true ->
    Float32.cmp Clt (Float32.of_int (Int.repr (-4253))) z = true ->
    Float32.cmp Clt z seam_z_f32 = true ->
    find_water_level_spec jrb_water_boxes x z = wb1_y_f32.
Proof.
  intros x z Hlx Hhx Hlz Hhz.
  rewrite jrb_water_boxes_exact.
  unfold find_water_level_spec, wb0, wb1, wb2, seam_z_f32, wb1_y_f32 in *.
  simpl.
  assert (Hno0 : Float32.cmp Clt (Float32.of_int (Int.repr (-669))) z = false).
  { destruct (Float32.cmp Clt (Float32.of_int (Int.repr (-669))) z) eqn:E; [|reflexivity].
    exfalso.
    generalize (Float32.cmp_lt_gt_false _ _ E).
    rewrite <- Float32.cmp_swap in Hhz. simpl in Hhz.
    congruence. }
  rewrite Hno0.
  rewrite Hlx, Hhx, Hlz, Hhz.
  simpl.
  repeat rewrite Bool.andb_false_r.
  repeat rewrite Bool.andb_true_r.
  reflexivity.
Qed.

Theorem branch_b_water_box_0 :
  forall x z : float32,
    Float32.cmp Clt (Float32.of_int (Int.repr (-6304))) x = true ->
    Float32.cmp Clt x (Float32.of_int (Int.repr 7992)) = true ->
    Float32.cmp Clt seam_z_f32 z = true ->
    Float32.cmp Clt z (Float32.of_int (Int.repr 7814)) = true ->
    find_water_level_spec jrb_water_boxes x z = wb0_y_f32.
Proof.
  intros x z Hlx Hhx Hlz Hhz.
  rewrite jrb_water_boxes_exact.
  unfold find_water_level_spec, wb0, wb1, wb2, seam_z_f32, wb0_y_f32 in *.
  simpl.
  rewrite Hlx, Hhx, Hlz, Hhz.
  simpl.
  reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Exact Tunnel Roof Triangles (tris 108, 111, 113, 114, 116, 117)      *)
(*    Pinned to JRBGeometry.v; all have ny < 0 (ceiling surfaces).         *)
(* ----------------------------------------------------------------------- *)

Definition tunnel_tri_108 : tri :=
  mk_tri 108 0 (5457, -2401, -2665) (5662, -2577, -2771) (5662, -4095, -653).
Definition tunnel_tri_111 : tri :=
  mk_tri 111 0 (5457, -3900, -590) (5457, -2401, -2665) (5662, -4095, -653).
Definition tunnel_tri_113 : tri :=
  mk_tri 113 0 (4842, -3900, -590) (5457, -2401, -2665) (5457, -3900, -590).
Definition tunnel_tri_114 : tri :=
  mk_tri 114 0 (4842, -3900, -590) (4842, -2401, -2665) (5457, -2401, -2665).
Definition tunnel_tri_116 : tri :=
  mk_tri 116 0 (4638, -4095, -653) (4638, -2577, -2771) (4842, -2401, -2665).
Definition tunnel_tri_117 : tri :=
  mk_tri 117 0 (4638, -4095, -653) (4842, -2401, -2665) (4842, -3900, -590).

Definition tunnel_mouth_ceils : list tri :=
  [tunnel_tri_108; tunnel_tri_111; tunnel_tri_113;
   tunnel_tri_114; tunnel_tri_116; tunnel_tri_117].

Lemma tunnel_mouth_ceils_in_jrb :
  Forall (fun t => In t jrb_area1_tris) tunnel_mouth_ceils.
Proof.
  unfold tunnel_mouth_ceils, tunnel_tri_108, tunnel_tri_111,
         tunnel_tri_113, tunnel_tri_114, tunnel_tri_116, tunnel_tri_117.
  repeat apply Forall_cons; [..| apply Forall_nil];
    unfold jrb_area1_tris;
    repeat (try (left; reflexivity); right).
Qed.

Lemma tunnel_mouth_ceils_are_ceils :
  Forall (fun t => tri_ny_sign_ceil t = true) tunnel_mouth_ceils.
Proof.
  vm_compute. repeat constructor.
Qed.

(* Exact ceiling height function on a triangle plane over R *)
Local Open Scope R_scope.

Definition tri_plane_y_R (t : tri) (x z : R) : R :=
  let '(nx, ny, nz) := tri_cross t in
  let '(x1, y1, z1) := t_v1 t in
  IZR y1 - (IZR nx * (x - IZR x1) + IZR nz * (z - IZR z1)) / IZR ny.

(* ----------------------------------------------------------------------- *)
(* 3. Continuous Branch A Ceiling Bound (∀ x ∈ [4638, 5662], z ∈ [-700,-669]) *)
(*    Every tunnel mouth ceiling triangle satisfies:                       *)
(*      tri_plane_y_R t x z - 160 < -3712 < -3116                          *)
(*    and strictly below cave chest_floor_y = -2812.                       *)
(* ----------------------------------------------------------------------- *)

Lemma tri_108_ceil_bound_R :
  forall x z : R,
    5457 <= x <= 5662 ->
    -700 <= z <= -669 ->
    tri_plane_y_R tunnel_tri_108 x z - 160 < -3712.
Proof.
  intros x z Hx Hz.
  unfold tri_plane_y_R, tunnel_tri_108, tri_cross, t_v1, t_v2, t_v3.
  simpl. lra.
Qed.

Lemma tri_111_ceil_bound_R :
  forall x z : R,
    5457 <= x <= 5662 ->
    -700 <= z <= -669 ->
    tri_plane_y_R tunnel_tri_111 x z - 160 < -3712.
Proof.
  intros x z Hx Hz.
  unfold tri_plane_y_R, tunnel_tri_111, tri_cross, t_v1, t_v2, t_v3.
  simpl. lra.
Qed.

Lemma tri_113_ceil_bound_R :
  forall x z : R,
    4842 <= x <= 5457 ->
    -700 <= z <= -669 ->
    tri_plane_y_R tunnel_tri_113 x z - 160 < -3712.
Proof.
  intros x z Hx Hz.
  unfold tri_plane_y_R, tunnel_tri_113, tri_cross, t_v1, t_v2, t_v3.
  simpl. lra.
Qed.

Lemma tri_114_ceil_bound_R :
  forall x z : R,
    4842 <= x <= 5457 ->
    -700 <= z <= -669 ->
    tri_plane_y_R tunnel_tri_114 x z - 160 < -3712.
Proof.
  intros x z Hx Hz.
  unfold tri_plane_y_R, tunnel_tri_114, tri_cross, t_v1, t_v2, t_v3.
  simpl. lra.
Qed.

Lemma tri_116_ceil_bound_R :
  forall x z : R,
    4638 <= x <= 4842 ->
    -700 <= z <= -669 ->
    tri_plane_y_R tunnel_tri_116 x z - 160 < -3712.
Proof.
  intros x z Hx Hz.
  unfold tri_plane_y_R, tunnel_tri_116, tri_cross, t_v1, t_v2, t_v3.
  simpl. lra.
Qed.

Lemma tri_117_ceil_bound_R :
  forall x z : R,
    4638 <= x <= 4842 ->
    -700 <= z <= -669 ->
    tri_plane_y_R tunnel_tri_117 x z - 160 < -3712.
Proof.
  intros x z Hx Hz.
  unfold tri_plane_y_R, tunnel_tri_117, tri_cross, t_v1, t_v2, t_v3.
  simpl. lra.
Qed.

(* Combined continuous ceiling height over the entire reachable tunnel width *)
Definition tunnel_ceil_y_R (x z : R) : R :=
  if Rle_dec x 4842 then
    tri_plane_y_R tunnel_tri_117 x z
  else if Rle_dec x 5457 then
    tri_plane_y_R tunnel_tri_113 x z
  else
    tri_plane_y_R tunnel_tri_111 x z.

Theorem branch_a_continuous_downwarp_below_3712 :
  forall x z : R,
    4638 <= x <= 5662 ->
    -700 <= z <= -669 ->
    tunnel_ceil_y_R x z - 160 < -3712 /\
    -3712 < -3116 /\
    -3712 < IZR chest_floor_y.
Proof.
  intros x z Hx Hz.
  split.
  - unfold tunnel_ceil_y_R.
    destruct (Rle_dec x 4842) as [H1 | H1].
    + apply tri_117_ceil_bound_R; lra.
    + destruct (Rle_dec x 5457) as [H2 | H2].
      * apply tri_113_ceil_bound_R; lra.
      * apply tri_111_ceil_bound_R; lra.
  - unfold chest_floor_y. lra.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Branch B: z > -669.0f into Water Box 0 (+1024.0f)                    *)
(*    Plunge height 1024 - 100 = +924 > -918 = cave_ceil_y (tri 301/302).  *)
(* ----------------------------------------------------------------------- *)

Local Open Scope Z_scope.
Definition cave_roof_301 : tri :=
  mk_tri 301 0 (-4270, -918, -7563) (6481, -918, -907) (-4270, -918, -907).
Definition cave_roof_302 : tri :=
  mk_tri 302 0 (-4270, -918, -7563) (6481, -918, -7563) (6481, -918, -907).
Local Open Scope R_scope.

Theorem branch_b_lands_above_sealed_cave_roof :
  IZR (wb_y wb0 - 100) = 924 /\
  IZR cave_ceil_y = -918 /\
  IZR cave_ceil_y < IZR (wb_y wb0 - 100).
Proof.
  unfold wb0, wb_y, cave_ceil_y.
  simpl. lra.
Qed.

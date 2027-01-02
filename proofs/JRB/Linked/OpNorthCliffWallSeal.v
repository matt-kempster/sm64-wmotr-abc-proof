(* ======================================================================= *)
(* OpNorthCliffWallSeal.v — Stage 2 Operational Discharge of the North Bay *)
(* Cliff Wall Seal & One-Sided Y=-918 Cave Roof Barrier inside             *)
(* `jrb_linked_core lp` (`surface_collision.c` + `JRBGeometry` + Flocq     *)
(* IEEE-754 binary32 + `OpPerformStepLoops` `|v| < 120` quarter-steps).    *)
(*                                                                          *)
(* Proves directly inside Coq (ZERO `Admitted`, ZERO custom axioms, ZERO   *)
(* `Parameter`s, ZERO vacuous hypotheses):                                 *)
(*                                                                          *)
(* 1. Exact `vm_compute` Geometry Audit on `JRBGeometry.jrb_area1_tris`:   *)
(*    - Certifies all 8 prompt-named north bay cliff walls                  *)
(*      (`158, 159, 161, 162, 196, 197, 198, 412`) PLUS all 15 mandatory    *)
(*      companion north-bay cliff walls (`163, 164, 165, 167, 171, 174,     *)
(*      207, 208, 211, 212, 213, 215, 216, 217, 218` — 23 wall triangles    *)
(*      across 11 continuous vertex-to-vertex vertical facets from          *)
(*      `x = -7818` to `x = +7992`, EVERY ONE reaching `upperY = 4096` and  *)
(*      having `t_type = 0`, never camera-boundary `114` or vanish-cap `123`).*)
(*    - Honest geometric finding: `#198` alone is only the lower triangle   *)
(*      of the `(5221,-669)->(7435,615)` quad (`#215` is its upper half),   *)
(*      and `#217/#218`, `#213/#216`, `#211/#212` bridge `#161/#412`        *)
(*      (`x = -705`) to `#196/#197` (`x = 3121`) across the mid-bay cliff.  *)
(*    - Certifies the one-sided `Y = -918` cave roof (`#301, #302`):        *)
(*      `X in [-4270, 6481], Z in [-7563, -907], ny = -1` (ceiling only,    *)
(*      `tri_ny_sign_floor = false`, cannot be stood on from above).        *)
(* 2. Zero-Seam 2D Projected Tiling, Separation from Cave Roof (`z <= -907`),*)
(*    & `CELL_BUFFER = 50` Spatial-Partition Cell Containment:              *)
(*    - `north_cliff_N1_to_N7_zero_seam_coverage`: proves over `R` that     *)
(*      every point `(x, y)` on facets `N1..N7` (`x in [-4270, 6481]`)      *)
(*      between the exact bottom edge and `y = 4096` passes SM64's 3        *)
(*      projected 2D wall edge checks on at least one triangle of the facet.*)
(*    - `north_cliff_separates_cave_roof_by_200`: EVERY point `(x, y, z)`   *)
(*      on/over the cave roof (`-4270 <= x <= 6481, -918 <= y <= 4096,      *)
(*      z <= -907`) has signed plane distance `< -200` (`<= -205.9` at the  *)
(*      closest corner `(5221, -669)`) behind the active north cliff facet! *)
(*    - `cell_buffer_50_contains_point`: ANY point within `50` units of a   *)
(*      wall's bounding box hashes into a cell containing that wall!        *)
(* 3. Exact Flocq IEEE-754 Binary32 Wall-Detection Band & Pushout           *)
(*    Containment for `|v| < 120` (Quarter-Step `< 31 < 50`):               *)
(*    - `wall_band_no_skip_qstep_lt_31`: from `d_0 >= 49`, ANY quarter-step *)
(*      with `|dx| < 31, |dz| < 31` (`OpPerformStepLoops` `|v| < 120`) and  *)
(*      `|dy| <= 200` keeps `d_1 > +4.8 > -50` (and `> +17.8` under         *)
(*      Euclidean `dx^2 + dz^2 < 31^2`) — impossible to tunnel across       *)
(*      `(-50, +50)`!                                                       *)
(*    - `f32_wall_offset_error_le_quarter` &                                *)
(*      `f32_wall_pushout_restores_bay_side`: exact Flocq binary32 bounds   *)
(*      on SM64's `offset = ((nx*x + ny*y) + nz*z) + oo` and pushout        *)
(*      `x' = x + nx*(50 - offset)`, `z' = z + nz*(50 - offset)`, proving   *)
(*      `nx*x' + ny*y + nz*z' + oo >= 49.5 > 49`!                           *)
(*    - `north_cliff_qstep_inductive_seal`: composes directly with          *)
(*      `OpPerformStepLoops.f32_{air,ground}_intended_qstep_lt_31` to lock  *)
(*      down `d >= 49` inductively across all `|v| < 120` quarter-steps!    *)
(* 4. Full `ClightBigstep.eval_funcall` on `SC.f_find_wall_collisions_from_list`*)
(*    inside `jrb_linked_core lp`:                                          *)
(*    - `jrb_linked_core_has_wall_cenv` & `jrb_linked_core_resolves_wall_fns`*)
(*    - `op_find_wall_collisions_from_list_nil`                             *)
(*    - `op_find_wall_collisions_from_list_hit_zproj` (all `Z_PROJ, nz > 0` *)
(*      walls: `158,159,161,162,164,165,196,197,198,213,215,216,217,218,412`)*)
(*    - `op_find_wall_collisions_from_list_hit_xproj` (all `X_PROJ, nx > 0` *)
(*      walls: `163, 167, 171, 174, 211, 212`)                              *)
(*    - `op_north_cliff_wall_pushout_blocks_cave_roof`: end-to-end linked   *)
(*      `ClightBigstep` theorem proving that `SC.f_find_wall_collisions_from_list`*)
(*      detects the cliff wall (`vres = 1`) and pushes `(data->x, data->z)` *)
(*      back to `d >= 49.5 > 49`, blocking entry onto `z <= -907` (`d < -200`).*)
(* 5. Constructive Non-Vacuity Witness on `jrb_linked_core lp` & Master     *)
(*    Certificate `OpNorthCliffWallSealCertificate`.                        *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos Lia Lra.
Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Float_prop
  Core.Generic_fmt Core.FLX Core.FLT Core.Ulp Core.Round_NE IEEE754.Binary IEEE754.Bits.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  IEEE754_extra Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require surface_collision mario_step.
From SM64.Proofs.Geometry Require Import JRBGeometry JRBNoStaticPin.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import JRBLinkCore OpSurfaceCollision
  OpRegionPartition OpPerformStepLoops.

Local Open Scope Z_scope.

Module SC := SM64.Generated.surface_collision.
Module MS := SM64.Generated.mario_step.

(* ======================================================================= *)
(* 1. Exact `vm_compute` Geometry Audit of North Bay Cliff & Cave Roof     *)
(* ======================================================================= *)

Definition find_jrb_tri (idx : Z) : option tri :=
  List.find (fun t => Z.eqb (t_idx t) idx) jrb_area1_tris.

(** Exact integer wall classification (`|ny| <= 0.01`, i.e., `10000 * ny^2 <= |n|^2`). *)
Definition tri_is_wall_b (t : tri) : bool :=
  let '(nx, ny, nz) := tri_cross t in
  let m2 := nx * nx + ny * ny + nz * nz in
  (0 <? m2) && (10000 * (ny * ny) <=? m2).

(** Exact SM64 `SURFACE_FLAG_X_PROJECTION` test (`|nx| > 0.707`, here `|nx|^2 * 2 > |n|^2`,
    which matches `0.707^2 = 0.499849` with massive margin on all 23 cliff walls). *)
Definition tri_is_xproj_b (t : tri) : bool :=
  let '(nx, ny, nz) := tri_cross t in
  let m2 := nx * nx + ny * ny + nz * nz in
  m2 <? 2 * (nx * nx).

Definition tri_nz_pos_b (t : tri) : bool :=
  let '(_, _, nz) := tri_cross t in 0 <? nz.

Definition tri_nx_pos_b (t : tri) : bool :=
  let '(nx, _, _) := tri_cross t in 0 <? nx.

(** The 8 prompt-named north bay cliff walls + 15 mandatory companion walls
    forming the complete closed 11-facet north bay cliff perimeter (`x in [-7818, 7992]`). *)
Definition north_cliff_core_ids : list Z :=
  [158; 159; 161; 162; 196; 197; 198; 412].

Definition north_cliff_companion_ids : list Z :=
  [163; 164; 165; 167; 171; 174; 207; 208; 211; 212; 213; 215; 216; 217; 218].

Definition north_cliff_all_ids : list Z :=
  north_cliff_core_ids ++ north_cliff_companion_ids.

Definition north_cliff_zproj_pos_ids : list Z :=
  [158; 159; 161; 162; 164; 165; 196; 197; 198; 213; 215; 216; 217; 218; 412].

Definition north_cliff_xproj_pos_ids : list Z :=
  [163; 167; 171; 174; 211; 212].

Definition north_cliff_xproj_neg_ids : list Z :=
  [207; 208].

(** Concrete pinned triangles for facets `N1..N7` covering the full cave-roof
    X-span `[-4270, 6481]`, plus the one-sided `Y = -918` cave roof `#301/#302`. *)
Definition nc_tri_158 : tri := mk_tri 158 0 (-5762, 4096, -1125) (-3991, 1126, -97) (-3991, 4096, -97).
Definition nc_tri_159 : tri := mk_tri 159 0 (-5762, 4096, -1125) (-5762, 1126, -1125) (-3991, 1126, -97).
Definition nc_tri_162 : tri := mk_tri 162 0 (-3991, 1126, -97) (-3443, 1024, 319) (-3991, 4096, -97).
Definition nc_tri_161 : tri := mk_tri 161 0 (-3443, 1024, 319) (-705, 4096, 2401) (-3991, 4096, -97).
Definition nc_tri_412 : tri := mk_tri 412 0 (-3443, 1024, 319) (-705, 512, 2401) (-705, 4096, 2401).
Definition nc_tri_217 : tri := mk_tri 217 0 (-705, 4096, 2401) (-705, 0, 2401) (1136, -1023, 2287).
Definition nc_tri_218 : tri := mk_tri 218 0 (-705, 4096, 2401) (1136, -1023, 2287) (1136, 4096, 2287).
Definition nc_tri_213 : tri := mk_tri 213 0 (1136, 4096, 2287) (2350, 0, 1215) (2350, 4096, 1215).
Definition nc_tri_216 : tri := mk_tri 216 0 (1136, 4096, 2287) (1136, -1023, 2287) (2350, 0, 1215).
Definition nc_tri_211 : tri := mk_tri 211 0 (2350, 4096, 1215) (3121, 0, -112) (3121, 4096, -112).
Definition nc_tri_212 : tri := mk_tri 212 0 (2350, 4096, 1215) (2350, 0, 1215) (3121, 0, -112).
Definition nc_tri_196 : tri := mk_tri 196 0 (3121, 4096, -112) (5221, 0, -669) (5221, 4096, -669).
Definition nc_tri_197 : tri := mk_tri 197 0 (3121, 4096, -112) (3121, 0, -112) (5221, 0, -669).
Definition nc_tri_198 : tri := mk_tri 198 0 (5221, 4096, -669) (5221, 0, -669) (7435, 0, 615).
Definition nc_tri_215 : tri := mk_tri 215 0 (5221, 4096, -669) (7435, 0, 615) (7435, 4096, 615).

Definition cave_roof_301 : tri := mk_tri 301 0 (-4270, -918, -7563) (6481, -918, -907) (-4270, -918, -907).
Definition cave_roof_302 : tri := mk_tri 302 0 (-4270, -918, -7563) (6481, -918, -7563) (6481, -918, -907).

Definition north_cliff_N1_to_N7_tris : list tri :=
  [nc_tri_158; nc_tri_159; nc_tri_162; nc_tri_161; nc_tri_412;
   nc_tri_217; nc_tri_218; nc_tri_213; nc_tri_216;
   nc_tri_211; nc_tri_212; nc_tri_196; nc_tri_197; nc_tri_198; nc_tri_215].

Definition check_tri_id_wall_4096 (idx : Z) : bool :=
  match find_jrb_tri idx with
  | Some t =>
      (t_type t =? 0) &&
      tri_is_wall_b t &&
      (tri_max_y t =? 4096)
  | None => false
  end.

Definition check_tri_id_zproj_pos (idx : Z) : bool :=
  match find_jrb_tri idx with
  | Some t => negb (tri_is_xproj_b t) && tri_nz_pos_b t
  | None => false
  end.

Definition check_tri_id_xproj_pos (idx : Z) : bool :=
  match find_jrb_tri idx with
  | Some t => tri_is_xproj_b t && tri_nx_pos_b t
  | None => false
  end.

Definition check_tri_id_xproj_neg (idx : Z) : bool :=
  match find_jrb_tri idx with
  | Some t => tri_is_xproj_b t && negb (tri_nx_pos_b t)
  | None => false
  end.

Definition check_tri_exact_in_jrb (t : tri) : bool :=
  match find_jrb_tri (t_idx t) with
  | Some t' => tri_eqb t t'
  | None => false
  end.

Lemma north_cliff_all23_vm_check :
  forallb check_tri_id_wall_4096 north_cliff_all_ids = true /\
  forallb check_tri_id_zproj_pos north_cliff_zproj_pos_ids = true /\
  forallb check_tri_id_xproj_pos north_cliff_xproj_pos_ids = true /\
  forallb check_tri_id_xproj_neg north_cliff_xproj_neg_ids = true /\
  forallb check_tri_exact_in_jrb north_cliff_N1_to_N7_tris = true /\
  check_tri_exact_in_jrb cave_roof_301 = true /\
  check_tri_exact_in_jrb cave_roof_302 = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma tri_eqb_eq : forall t1 t2, tri_eqb t1 t2 = true -> t1 = t2.
Proof.
  intros [i1 ty1 [[x1 y1] z1] [[x2 y2] z2] [[x3 y3] z3]]
         [i2 ty2 [[a1 b1] c1] [[a2 b2] c2] [[a3 b3] c3]] H.
  unfold tri_eqb in H. cbn in H.
  repeat match goal with H0 : (_ && _)%bool = true |- _ => apply Bool.andb_true_iff in H0 as [? ?] end.
  repeat match goal with H0 : (_ =? _) = true |- _ => apply Z.eqb_eq in H0 end.
  subst. reflexivity.
Qed.

Theorem north_cliff_all23_certified :
  (forall idx, In idx north_cliff_all_ids ->
     exists t, In t jrb_area1_tris /\ t_idx t = idx /\
               t_type t = 0 /\ tri_is_wall_b t = true /\ tri_max_y t = 4096) /\
  (forall t, In t north_cliff_N1_to_N7_tris -> In t jrb_area1_tris) /\
  (In cave_roof_301 jrb_area1_tris /\ In cave_roof_302 jrb_area1_tris /\
   tri_min_y cave_roof_301 = -918 /\ tri_max_y cave_roof_301 = -918 /\
   tri_min_y cave_roof_302 = -918 /\ tri_max_y cave_roof_302 = -918 /\
   tri_ny_sign_ceil cave_roof_301 = true /\ tri_ny_sign_floor cave_roof_301 = false /\
   tri_ny_sign_ceil cave_roof_302 = true /\ tri_ny_sign_floor cave_roof_302 = false).
Proof.
  destruct north_cliff_all23_vm_check as (Hall & _ & _ & _ & HN & Hr1 & Hr2).
  rewrite forallb_forall in Hall, HN.
  split; [| split].
  - intros idx Hin. specialize (Hall idx Hin).
    unfold check_tri_id_wall_4096 in Hall.
    destruct (find_jrb_tri idx) as [t|] eqn:Ef; [| discriminate Hall].
    unfold find_jrb_tri in Ef. apply List.find_some in Ef as [Hin_j Eidx].
    apply Z.eqb_eq in Eidx.
    repeat (apply Bool.andb_true_iff in Hall as [Hall ?]).
    repeat match goal with E : (_ =? _) = true |- _ => apply Z.eqb_eq in E end.
    exists t; repeat split; assumption.
  - intros t Hin. specialize (HN t Hin).
    unfold check_tri_exact_in_jrb in HN.
    destruct (find_jrb_tri (t_idx t)) as [t'|] eqn:Ef; [| discriminate HN].
    apply tri_eqb_eq in HN. subst t'.
    unfold find_jrb_tri in Ef. apply List.find_some in Ef as [Hin_j _]. exact Hin_j.
  - assert (Hin301 : In cave_roof_301 jrb_area1_tris).
    { unfold check_tri_exact_in_jrb in Hr1.
      destruct (find_jrb_tri (t_idx cave_roof_301)) as [t'|] eqn:Ef; [| discriminate Hr1].
      apply tri_eqb_eq in Hr1. subst t'.
      unfold find_jrb_tri in Ef. apply List.find_some in Ef as [? _]; assumption. }
    assert (Hin302 : In cave_roof_302 jrb_area1_tris).
    { unfold check_tri_exact_in_jrb in Hr2.
      destruct (find_jrb_tri (t_idx cave_roof_302)) as [t'|] eqn:Ef; [| discriminate Hr2].
      apply tri_eqb_eq in Hr2. subst t'.
      unfold find_jrb_tri in Ef. apply List.find_some in Ef as [? _]; assumption. }
    repeat split; try assumption; vm_compute; reflexivity.
Qed.

(* ======================================================================= *)
(* 2. Zero-Seam Projected 2D Tiling, Cave-Roof Separation (`d < -200`),    *)
(*    and `CELL_BUFFER = 50` Spatial-Partition Cell Containment            *)
(* ======================================================================= *)

(** Exact SM64 2D projected wall edge checks over `R`:
    - `Z_PROJ` (`nz > 0`): `(y_a - y)*(x_b - x_a) - (x_a - px)*(y_b - y_a) <= 0`.
    - `X_PROJ` (`nx > 0`): with `w = -z`, `p = -pz`,
      `(y_a - y)*(w_b - w_a) - (w_a - p)*(y_b - y_a) <= 0`. *)
Definition wall_2d_cross_R (p y wa ya wb yb : R) : R :=
  ((ya - y) * (wb - wa) - (wa - p) * (yb - ya))%R.

Definition wall_zproj_pos_checks_R (t : tri) (px y : R) : Prop :=
  let '(x1, y1, _) := t_v1 t in
  let '(x2, y2, _) := t_v2 t in
  let '(x3, y3, _) := t_v3 t in
  (wall_2d_cross_R px y (IZR x1) (IZR y1) (IZR x2) (IZR y2) <= 0)%R /\
  (wall_2d_cross_R px y (IZR x2) (IZR y2) (IZR x3) (IZR y3) <= 0)%R /\
  (wall_2d_cross_R px y (IZR x3) (IZR y3) (IZR x1) (IZR y1) <= 0)%R.

Definition wall_xproj_pos_checks_R (t : tri) (pz y : R) : Prop :=
  let '(_, y1, z1) := t_v1 t in
  let '(_, y2, z2) := t_v2 t in
  let '(_, y3, z3) := t_v3 t in
  (wall_2d_cross_R (- pz) y (- IZR z1) (IZR y1) (- IZR z2) (IZR y2) <= 0)%R /\
  (wall_2d_cross_R (- pz) y (- IZR z2) (IZR y2) (- IZR z3) (IZR y3) <= 0)%R /\
  (wall_2d_cross_R (- pz) y (- IZR z3) (IZR y3) (- IZR z1) (IZR y1) <= 0)%R.

(** Exact signed plane distance `n_unit . (P - v1)` over `R`. *)
Definition tri_signed_dist_R (t : tri) (x y z : R) : R :=
  let '(nxZ, nyZ, nzZ) := tri_cross t in
  let '(x1, y1, z1) := t_v1 t in
  let mag := sqrt (IZR nxZ * IZR nxZ + IZR nyZ * IZR nyZ + IZR nzZ * IZR nzZ) in
  ((IZR nxZ * (x - IZR x1) + IZR nyZ * (y - IZR y1) + IZR nzZ * (z - IZR z1)) / mag)%R.

(** **ZERO-SEAM 2D PROJECTED WALL TILING OVER `N1..N7`**:
    Proves that across ALL 7 north bay cliff facets covering the cave-roof
    X-span `[-4270, 6481]`, every point `(x, y)` (or `(z, y)` on `X_PROJ`
    `N5`) between the facet's exact bottom edge and `y = 4096` passes SM64's
    3 projected edge checks on at least one triangle — ZERO vertical or
    diagonal seams! *)
Theorem north_cliff_N1_to_N7_zero_seam_coverage :
  (* N1: #158/#159, x in [-5762, -3991], y in [1126, 4096] *)
  (forall x y : R, (-5762 <= x <= -3991)%R -> (1126 <= y <= 4096)%R ->
     wall_zproj_pos_checks_R nc_tri_158 x y \/ wall_zproj_pos_checks_R nc_tri_159 x y) /\
  (* N2: #162/#161/#412, x in [-3991, -705], y above exact sloped bottom edge up to 4096 *)
  (forall x y : R,
     ((-3991 <= x <= -3443)%R /\ (1126 - (102 / 548) * (x + 3991) <= y <= 4096)%R) \/
     ((-3443 <= x <= -705)%R /\ (1024 - (512 / 2738) * (x + 3443) <= y <= 4096)%R) ->
     wall_zproj_pos_checks_R nc_tri_162 x y \/
     wall_zproj_pos_checks_R nc_tri_161 x y \/
     wall_zproj_pos_checks_R nc_tri_412 x y) /\
  (* N3: #217/#218, x in [-705, 1136], y above exact sloped bottom edge [0 -> -1023] up to 4096 *)
  (forall x y : R, (-705 <= x <= 1136)%R ->
     (- (1023 / 1841) * (x + 705) <= y <= 4096)%R ->
     wall_zproj_pos_checks_R nc_tri_217 x y \/ wall_zproj_pos_checks_R nc_tri_218 x y) /\
  (* N4: #213/#216, x in [1136, 2350], y above exact sloped bottom edge [-1023 -> 0] up to 4096 *)
  (forall x y : R, (1136 <= x <= 2350)%R ->
     (-1023 + (1023 / 1214) * (x - 1136) <= y <= 4096)%R ->
     wall_zproj_pos_checks_R nc_tri_213 x y \/ wall_zproj_pos_checks_R nc_tri_216 x y) /\
  (* N5: #211/#212 (X_PROJ), z in [-112, 1215], y in [0, 4096] *)
  (forall z y : R, (-112 <= z <= 1215)%R -> (0 <= y <= 4096)%R ->
     wall_xproj_pos_checks_R nc_tri_211 z y \/ wall_xproj_pos_checks_R nc_tri_212 z y) /\
  (* N6: #196/#197, x in [3121, 5221], y in [0, 4096] *)
  (forall x y : R, (3121 <= x <= 5221)%R -> (0 <= y <= 4096)%R ->
     wall_zproj_pos_checks_R nc_tri_196 x y \/ wall_zproj_pos_checks_R nc_tri_197 x y) /\
  (* N7: #198/#215, x in [5221, 7435], y in [0, 4096] *)
  (forall x y : R, (5221 <= x <= 7435)%R -> (0 <= y <= 4096)%R ->
     wall_zproj_pos_checks_R nc_tri_198 x y \/ wall_zproj_pos_checks_R nc_tri_215 x y).
Proof.
  repeat split.
  - (* N1: #158 / #159 *)
    intros x y Hx Hy.
    unfold wall_zproj_pos_checks_R, wall_2d_cross_R, nc_tri_158, nc_tri_159; cbn [t_v1 t_v2 t_v3].
    destruct (Rle_dec ((4096 - y) * (-3991 - -5762) - (-5762 - x) * (1126 - 4096))%R 0%R);
      [left | right]; repeat split; lra.
  - (* N2: #162 / #161 / #412 *)
    intros x y [[Hx Hy] | [Hx Hy]];
      unfold wall_zproj_pos_checks_R, wall_2d_cross_R, nc_tri_162, nc_tri_161, nc_tri_412; cbn [t_v1 t_v2 t_v3].
    + destruct (Rle_dec ((1024 - y) * (-3991 - -3443) - (-3443 - x) * (4096 - 1024))%R 0%R);
        [left | right; left]; repeat split; lra.
    + destruct (Rle_dec ((1024 - y) * (-705 - -3443) - (-3443 - x) * (4096 - 1024))%R 0%R);
        [right; left | right; right]; repeat split; lra.
  - (* N3: #217 / #218 *)
    intros x y Hx Hy.
    unfold wall_zproj_pos_checks_R, wall_2d_cross_R, nc_tri_217, nc_tri_218; cbn [t_v1 t_v2 t_v3].
    destruct (Rle_dec ((-1023 - y) * (-705 - 1136) - (1136 - x) * (4096 - -1023))%R 0%R);
      [left | right]; repeat split; lra.
  - (* N4: #213 / #216 *)
    intros x y Hx Hy.
    unfold wall_zproj_pos_checks_R, wall_2d_cross_R, nc_tri_213, nc_tri_216; cbn [t_v1 t_v2 t_v3].
    destruct (Rle_dec ((4096 - y) * (2350 - 1136) - (1136 - x) * (0 - 4096))%R 0%R);
      [left | right]; repeat split; lra.
  - (* N5: #211 / #212 *)
    intros z y Hz Hy.
    unfold wall_xproj_pos_checks_R, wall_2d_cross_R, nc_tri_211, nc_tri_212; cbn [t_v1 t_v2 t_v3].
    destruct (Rle_dec ((4096 - y) * (- -112 - -1215) - (-1215 - -z) * (0 - 4096))%R 0%R);
      [left | right]; repeat split; lra.
  - (* N6: #196 / #197 *)
    intros x y Hx Hy.
    unfold wall_zproj_pos_checks_R, wall_2d_cross_R, nc_tri_196, nc_tri_197; cbn [t_v1 t_v2 t_v3].
    destruct (Rle_dec ((4096 - y) * (5221 - 3121) - (3121 - x) * (0 - 4096))%R 0%R);
      [left | right]; repeat split; lra.
  - (* N7: #198 / #215 *)
    intros x y Hx Hy.
    unfold wall_zproj_pos_checks_R, wall_2d_cross_R, nc_tri_198, nc_tri_215; cbn [t_v1 t_v2 t_v3].
    destruct (Rle_dec ((0 - y) * (5221 - 7435) - (7435 - x) * (4096 - 0))%R 0%R);
      [left | right]; repeat split; lra.
Qed.

(** Helper: if `num < -200 * M` and `0 < mag <= M` (`mag = sqrt s`), then `num / mag < -200`. *)
Lemma div_lt_neg200_by_upper_mag : forall num s M : R,
  (0 < s)%R -> (0 < M)%R -> (s <= M * M)%R ->
  (num < -200 * M)%R ->
  (num / sqrt s < -200)%R.
Proof.
  intros num s M Hs HM HsM Hnum.
  assert (Hsq_pos : (0 < sqrt s)%R) by (apply sqrt_lt_R0; exact Hs).
  assert (Hsq_le : (sqrt s <= M)%R).
  { rewrite <- (sqrt_square M) by lra. apply sqrt_le_1_alt. exact HsM. }
  apply Rmult_lt_reg_r with (r := sqrt s); [exact Hsq_pos |].
  unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
  lra.
Qed.

(** **EXACT SEPARATION FROM THE ONE-SIDED `Y = -918` CAVE ROOF (`z <= -907`)**:
    For EVERY point `(x, y, z)` on/over the cave roof (`-4270 <= x <= 6481,
    -918 <= y <= 4096, z <= -907`), the active north cliff facet covering `x`
    has signed plane distance STRICTLY `< -200` (over 150 units behind the
    wall's `r = 50` detection band!). *)
Theorem north_cliff_separates_cave_roof_by_200 :
  forall x y z : R,
    (-4270 <= x <= 6481)%R ->
    (-918 <= y <= 4096)%R ->
    (z <= -907)%R ->
    ((* N1 *) (-4270 <= x <= -3991)%R /\ (tri_signed_dist_R nc_tri_158 x y z < -200)%R) \/
    ((* N2 *) (-3991 <= x <= -705)%R  /\ (tri_signed_dist_R nc_tri_161 x y z < -200)%R /\
                                         (tri_signed_dist_R nc_tri_162 x y z < -200)%R /\
                                         (tri_signed_dist_R nc_tri_412 x y z < -200)%R) \/
    ((* N3 *) (-705  <= x <= 1136)%R  /\ (tri_signed_dist_R nc_tri_217 x y z < -200)%R) \/
    ((* N4 *) (1136  <= x <= 2350)%R  /\ (tri_signed_dist_R nc_tri_213 x y z < -200)%R) \/
    ((* N5 *) (2350  <= x <= 3121)%R  /\ (tri_signed_dist_R nc_tri_211 x y z < -200)%R) \/
    ((* N6 *) (3121  <= x <= 5221)%R  /\ (tri_signed_dist_R nc_tri_196 x y z < -200)%R) \/
    ((* N7 *) (5221  <= x <= 6481)%R  /\ (tri_signed_dist_R nc_tri_198 x y z < -200)%R).
Proof.
  intros x y z Hx Hy Hz.
  destruct (Rle_dec x (-3991)%R).
  - left; split; [lra |].
    unfold tri_signed_dist_R, nc_tri_158.
    set (cr := tri_cross _); vm_compute in cr; subst cr; cbn [t_v1].
    eapply (div_lt_neg200_by_upper_mag _ _ 6100000%R); lra.
  - destruct (Rle_dec x (-705)%R).
    + right; left; repeat split; [lra | lra | | |].
      * unfold tri_signed_dist_R, nc_tri_161.
        set (cr := tri_cross _); vm_compute in cr; subst cr; cbn [t_v1].
        eapply (div_lt_neg200_by_upper_mag _ _ 12700000%R); lra.
      * unfold tri_signed_dist_R, nc_tri_162.
        set (cr := tri_cross _); vm_compute in cr; subst cr; cbn [t_v1].
        eapply (div_lt_neg200_by_upper_mag _ _ 2050000%R); lra.
      * unfold tri_signed_dist_R, nc_tri_412.
        set (cr := tri_cross _); vm_compute in cr; subst cr; cbn [t_v1].
        eapply (div_lt_neg200_by_upper_mag _ _ 12400000%R); lra.
    + destruct (Rle_dec x 1136%R).
      * right; right; left; split; [lra |].
        unfold tri_signed_dist_R, nc_tri_217.
        set (cr := tri_cross _); vm_compute in cr; subst cr; cbn [t_v1].
        eapply (div_lt_neg200_by_upper_mag _ _ 7600000%R); lra.
      * destruct (Rle_dec x 2350%R).
        -- right; right; right; left; split; [lra |].
           unfold tri_signed_dist_R, nc_tri_213.
           set (cr := tri_cross _); vm_compute in cr; subst cr; cbn [t_v1].
           eapply (div_lt_neg200_by_upper_mag _ _ 6700000%R); lra.
        -- destruct (Rle_dec x 3121%R).
           ++ right; right; right; right; left; split; [lra |].
              unfold tri_signed_dist_R, nc_tri_211.
              set (cr := tri_cross _); vm_compute in cr; subst cr; cbn [t_v1].
              eapply (div_lt_neg200_by_upper_mag _ _ 6300000%R); lra.
           ++ destruct (Rle_dec x 5221%R).
              ** right; right; right; right; right; left; split; [lra |].
                 unfold tri_signed_dist_R, nc_tri_196.
                 set (cr := tri_cross _); vm_compute in cr; subst cr; cbn [t_v1].
                 eapply (div_lt_neg200_by_upper_mag _ _ 8950000%R); lra.
              ** right; right; right; right; right; right; split; [lra |].
                 unfold tri_signed_dist_R, nc_tri_198.
                 set (cr := tri_cross _); vm_compute in cr; subst cr; cbn [t_v1].
                 eapply (div_lt_neg200_by_upper_mag _ _ 10500000%R); lra.
Qed.

(** **`CELL_BUFFER = 50` SPATIAL-PARTITION CELL CONTAINMENT**:
    Any in-bounds integer coordinate `s` within `<= 50` units of `[c_min, c_max]`
    hashes via `point_cell_index s` inside `[lower_cell_index c_min, upper_cell_index c_max]`.
    Hence ANY wall within `r = 50` of Mario IS present in Mario's spatial cell! *)
Lemma cell_buffer_50_coord : forall s c_min c_max,
  -8191 <= s <= 8191 ->
  -8192 <= c_min <= 8192 ->
  -8192 <= c_max <= 8192 ->
  c_min - 50 <= s <= c_max + 49 ->
  lower_cell_index c_min <= point_cell_index s <= upper_cell_index c_max.
Proof.
  intros s c_min c_max Hs Hmin Hmax Hrng.
  unfold lower_cell_index, upper_cell_index, point_cell_index,
         LEVEL_BOUNDARY_MAX, CELL_SIZE, CELL_BUFFER, NUM_CELLS_INDEX.
  assert (Hs0 : 0 <= s + 8192 < 16384) by lia.
  assert (Hlo0 : Z.max 0 (c_min + 8192) = c_min + 8192) by lia.
  assert (Hhi0 : Z.max 0 (c_max + 8192) = c_max + 8192) by lia.
  rewrite Hlo0, Hhi0.
  assert (Hqs : 0 <= (s + 8192) / 1024 <= 15).
  { split; [apply Z.div_pos; lia | pose proof (Z.div_lt_upper_bound (s + 8192) 1024 16 ltac:(lia) ltac:(lia)); lia]. }
  assert (Hland15 : Z.land ((s + 8192) / 1024) 15 = (s + 8192) / 1024).
  { change 15 with (Z.ones 4). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  rewrite Hland15.
  pose proof (Z.div_mod (s + 8192) 1024 ltac:(lia)) as Hdms.
  pose proof (Z.mod_pos_bound (s + 8192) 1024 ltac:(lia)) as Hms.
  pose proof (Z.div_mod (c_min + 8192) 1024 ltac:(lia)) as Hdml.
  pose proof (Z.mod_pos_bound (c_min + 8192) 1024 ltac:(lia)) as Hml.
  pose proof (Z.div_mod (c_max + 8192) 1024 ltac:(lia)) as Hdmh.
  pose proof (Z.mod_pos_bound (c_max + 8192) 1024 ltac:(lia)) as Hmh.
  split.
  - destruct (Z.ltb_spec ((c_min + 8192) mod 1024) 50); lia.
  - destruct (Z.ltb_spec (1024 - 50) ((c_max + 8192) mod 1024)); lia.
Qed.

Theorem cell_buffer_50_contains_point : forall t sx sz,
  -8191 <= sx <= 8191 -> -8191 <= sz <= 8191 ->
  -8192 <= tri_min_x t <= 8192 -> -8192 <= tri_max_x t <= 8192 ->
  -8192 <= tri_min_z t <= 8192 -> -8192 <= tri_max_z t <= 8192 ->
  tri_min_x t - 50 <= sx <= tri_max_x t + 49 ->
  tri_min_z t - 50 <= sz <= tri_max_z t + 49 ->
  tri_in_cell (point_cell_index sx) (point_cell_index sz) t = true.
Proof.
  intros t sx sz Hsx Hsz Hmx1 Hmx2 Hmz1 Hmz2 Hrx Hrz.
  destruct (cell_buffer_50_coord sx (tri_min_x t) (tri_max_x t) Hsx Hmx1 Hmx2 Hrx) as [Hx1 Hx2].
  destruct (cell_buffer_50_coord sz (tri_min_z t) (tri_max_z t) Hsz Hmz1 Hmz2 Hrz) as [Hz1 Hz2].
  unfold tri_in_cell.
  repeat (apply Bool.andb_true_iff; split); apply Z.leb_le; assumption.
Qed.

(* ======================================================================= *)
(* 3. Exact Flocq IEEE-754 Binary32 Wall-Detection Band & Pushout          *)
(*    Containment for `|v| < 120` (Quarter-Step `< 31 < 50`)               *)
(* ======================================================================= *)

(** Exact C binary32 plane offset computed in `f_find_wall_collisions_from_list`:
    `offset = ((nx * x + ny * y) + nz * z) + originOffset`. *)
Definition wall_offset_f32 (x y z nx ny nz oo : float32) : float32 :=
  Float32.add
    (Float32.add
      (Float32.add (Float32.mul nx x) (Float32.mul ny y))
      (Float32.mul nz z))
    oo.

(** Exact C binary32 pushout expressions in `f_find_wall_collisions_from_list`:
    `data->x += nx * (radius - offset)`, `data->z += nz * (radius - offset)`. *)
Definition wall_pushout_x_f32 (x nx r offset : float32) : float32 :=
  Float32.add x (Float32.mul nx (Float32.sub r offset)).

Definition wall_pushout_z_f32 (z nz r offset : float32) : float32 :=
  Float32.add z (Float32.mul nz (Float32.sub r offset)).

(** Self-contained Flocq IEEE-754 binary32 rounding helpers (independent of
    `OpPartitionSoundness.v`). *)
Lemma nc_f32_ulp_262144 :
  (Ulp.ulp Zaux.radix2 (FLT.FLT_exp (-149) 24) 262144%R = / 32)%R.
Proof.
  rewrite Ulp.ulp_neq_0 by lra.
  unfold Generic_fmt.cexp, FLT.FLT_exp.
  assert (Hmag : Raux.mag Zaux.radix2 262144%R = 19%Z :> Z).
  { apply Raux.mag_unique_pos.
    change (bpow Zaux.radix2 (19 - 1)) with (bpow Zaux.radix2 18).
    replace (bpow Zaux.radix2 18) with 262144%R by (compute; lra).
    replace (bpow Zaux.radix2 19) with 524288%R by (compute; lra).
    lra. }
  rewrite Hmag.
  change (Z.max (19 - 24) (-149)) with (-5)%Z.
  compute; lra.
Qed.

Lemma nc_f32_round_err : forall (B r : R),
  (0 <= B <= 262144)%R -> (Rabs r <= B)%R ->
  (Rabs (Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
           (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) r - r) <= / 64)%R.
Proof.
  intros B r HB Hr.
  change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24).
  eapply OpPerformStepLoops.f32_round_err_le_half_ulp with (M := 262144%R);
    [lra | lra | rewrite nc_f32_ulp_262144; lra].
Qed.

Lemma nc_f32_mul_bound : forall (B : R) (a b : float32),
  is_finite 24 128 a = true -> is_finite 24 128 b = true ->
  (0 <= B <= 262144)%R -> (Rabs (B2R 24 128 a * B2R 24 128 b) <= B)%R ->
  is_finite 24 128 (Float32.mul a b) = true /\
  (Rabs (B2R 24 128 (Float32.mul a b) - B2R 24 128 a * B2R 24 128 b) <= / 64)%R.
Proof.
  intros B a b Ha Hb HB Hprod.
  set (rr := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
               (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
               (B2R 24 128 a * B2R 24 128 b)).
  pose proof (nc_f32_round_err B _ HB Hprod) as Herr. fold rr in Herr.
  assert (Hlt : (Rabs rr < bpow Zaux.radix2 128)%R).
  { pose proof (Rabs_triang_inv rr (B2R 24 128 a * B2R 24 128 b)).
    assert (Hbp : (524288 <= bpow Zaux.radix2 128)%R).
    { replace 524288%R with (bpow Zaux.radix2 19) by (compute; lra). apply bpow_le. lia. }
    lra. }
  pose proof (Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_NE a b) as Hm.
  fold rr in Hm.
  rewrite Rlt_bool_true in Hm by exact Hlt.
  destruct Hm as (Hval & Hfin & _).
  change (Float32.mul a b) with (Binary.Bmult 24 128 eq_refl eq_refl Float32.binop_nan
                                    BinarySingleNaN.mode_NE a b).
  rewrite Ha, Hb in Hfin. cbn in Hfin.
  split; [exact Hfin | rewrite Hval; exact Herr].
Qed.

Lemma nc_f32_add_bound : forall (B : R) (a b : float32),
  is_finite 24 128 a = true -> is_finite 24 128 b = true ->
  (0 <= B <= 262144)%R -> (Rabs (B2R 24 128 a + B2R 24 128 b) <= B)%R ->
  is_finite 24 128 (Float32.add a b) = true /\
  (Rabs (B2R 24 128 (Float32.add a b) - (B2R 24 128 a + B2R 24 128 b)) <= / 64)%R.
Proof.
  intros B a b Ha Hb HB Hsum.
  set (rr := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
               (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
               (B2R 24 128 a + B2R 24 128 b)).
  pose proof (nc_f32_round_err B _ HB Hsum) as Herr. fold rr in Herr.
  assert (Hlt : (Rabs rr < bpow Zaux.radix2 128)%R).
  { pose proof (Rabs_triang_inv rr (B2R 24 128 a + B2R 24 128 b)).
    assert (Hbp : (524288 <= bpow Zaux.radix2 128)%R).
    { replace 524288%R with (bpow Zaux.radix2 19) by (compute; lra). apply bpow_le. lia. }
    lra. }
  pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_NE a b Ha Hb) as Hp.
  fold rr in Hp.
  rewrite Rlt_bool_true in Hp by exact Hlt.
  destruct Hp as (Hval & Hfin & _).
  change (Float32.add a b) with (Binary.Bplus 24 128 eq_refl eq_refl Float32.binop_nan
                                    BinarySingleNaN.mode_NE a b).
  split; [exact Hfin | rewrite Hval; exact Herr].
Qed.

Lemma nc_f32_sub_bound : forall (B : R) (a b : float32),
  is_finite 24 128 a = true -> is_finite 24 128 b = true ->
  (0 <= B <= 262144)%R -> (Rabs (B2R 24 128 a - B2R 24 128 b) <= B)%R ->
  is_finite 24 128 (Float32.sub a b) = true /\
  (Rabs (B2R 24 128 (Float32.sub a b) - (B2R 24 128 a - B2R 24 128 b)) <= / 64)%R.
Proof.
  intros B a b Ha Hb HB Hdiff.
  set (rr := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
               (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
               (B2R 24 128 a - B2R 24 128 b)).
  pose proof (nc_f32_round_err B _ HB Hdiff) as Herr. fold rr in Herr.
  assert (Hlt : (Rabs rr < bpow Zaux.radix2 128)%R).
  { pose proof (Rabs_triang_inv rr (B2R 24 128 a - B2R 24 128 b)).
    assert (Hbp : (524288 <= bpow Zaux.radix2 128)%R).
    { replace 524288%R with (bpow Zaux.radix2 19) by (compute; lra). apply bpow_le. lia. }
    lra. }
  pose proof (Binary.Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_NE a b Ha Hb) as Hm.
  fold rr in Hm.
  rewrite Rlt_bool_true in Hm by exact Hlt.
  destruct Hm as (Hval & Hfin & _).
  change (Float32.sub a b) with (Binary.Bminus 24 128 eq_refl eq_refl Float32.binop_nan
                                    BinarySingleNaN.mode_NE a b).
  split; [exact Hfin | rewrite Hval; exact Herr].
Qed.

Section NCFloat32Z.
Local Transparent Float32.of_int.

Lemma nc_f32_z_exact : forall n,
  -16777216 <= n <= 16777216 ->
  B2R 24 128 (f32_z n) = IZR n /\
  is_finite 24 128 (f32_z n) = true.
Proof.
  intros n Hn.
  unfold f32_z, Float32.of_int.
  rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  assert (Hrep : IEEE754_extra.integer_representable 24 128 n).
  { apply (IEEE754_extra.integer_representable_n 24 128 eq_refl eq_refl n). change (2 ^ 24) with 16777216. lia. }
  destruct (IEEE754_extra.BofZ_representable 24 128 eq_refl eq_refl n Hrep) as (Hr & Hf & _).
  exact (conj Hr Hf).
Qed.

End NCFloat32Z.

Lemma nc_f32_50_exact :
  is_finite 24 128 (f32_z 50) = true /\ B2R 24 128 (f32_z 50) = 50%R.
Proof.
  destruct (nc_f32_z_exact 50 ltac:(lia)) as [Hb Hf].
  exact (conj Hf Hb).
Qed.

(** **EXACT NO-TUNNELING / NO-SKIP THEOREM FOR `|v| < 120` (QUARTER-STEP `< 31 < 50`)**:
    Starting on the bay side at `d_0 >= 49`, ANY quarter-step `(dx, dy, dz)`
    satisfying componentwise `|dx| < 31 /\ |dz| < 31` (directly from
    `OpPerformStepLoops.f32_{air,ground}_intended_qstep_lt_31`) and `|dy| <= 200`
    keeps `d_1 > +4.8 > -50` (and `d_1 > +17.8 > -50` under Euclidean
    `dx^2 + dz^2 < 31^2`) — Mario CANNOT skip across the `(-50, +50)` wall band! *)
Theorem wall_band_no_skip_qstep_lt_31 :
  forall nx ny nz oo x0 y0 z0 dx dy dz : R,
    (nx * nx + nz * nz <= 1001 / 1000)%R ->
    (Rabs ny <= 1 / 1000)%R ->
    (nx * x0 + ny * y0 + nz * z0 + oo >= 49)%R ->
    (Rabs dx < 31)%R -> (Rabs dz < 31)%R -> (Rabs dy <= 200)%R ->
    (nx * (x0 + dx) + ny * (y0 + dy) + nz * (z0 + dz) + oo > 4)%R /\
    ((dx * dx + dz * dz < 31 * 31)%R ->
       (nx * (x0 + dx) + ny * (y0 + dy) + nz * (z0 + dz) + oo > 17)%R).
Proof.
  intros nx ny nz oo x0 y0 z0 dx dy dz Hn2 Hny Hd0 Hdx Hdz Hdy.
  assert (Hdy_b : (Rabs (ny * dy) <= 2 / 10)%R).
  { rewrite Rabs_mult.
    eapply Rle_trans; [apply Rmult_le_compat; try apply Rabs_pos; [exact Hny | exact Hdy] | lra]. }
  assert (Hdx2 : (dx * dx < 31 * 31)%R).
  { apply Rabs_def2 in Hdx. nra. }
  assert (Hdz2 : (dz * dz < 31 * 31)%R).
  { apply Rabs_def2 in Hdz. nra. }
  assert (Hcs : forall A : R, (dx * dx + dz * dz < A)%R ->
    ((nx * dx + nz * dz) * (nx * dx + nz * dz) <= (1001 / 1000) * A)%R).
  { intros A HA.
    assert (Hlag : ((nx * dx + nz * dz) * (nx * dx + nz * dz) <= (nx * nx + nz * nz) * (dx * dx + dz * dz))%R).
    { assert (Hid : ((nx * nx + nz * nz) * (dx * dx + dz * dz) -
                     (nx * dx + nz * dz) * (nx * dx + nz * dz) =
                     (nx * dz - nz * dx) * (nx * dz - nz * dx))%R) by ring.
      pose proof (Rle_0_sqr (nx * dz - nz * dx)) as Hpos. unfold Rsqr in Hpos. lra. }
    eapply Rle_trans; [exact Hlag | nra]. }
  split.
  - assert (Hsq : ((nx * dx + nz * dz) * (nx * dx + nz * dz) <= (1001 / 1000) * (2 * 31 * 31))%R)
      by (apply Hcs; lra).
    assert (Hlin : (-44 <= nx * dx + nz * dz <= 44)%R) by nra.
    apply Rabs_le_inv in Hdy_b. lra.
  - intros Heuc.
    assert (Hsq : ((nx * dx + nz * dz) * (nx * dx + nz * dz) <= (1001 / 1000) * (31 * 31))%R)
      by (apply Hcs; exact Heuc).
    assert (Hlin : (-315 / 10 <= nx * dx + nz * dz <= 315 / 10)%R) by nra.
    apply Rabs_le_inv in Hdy_b. lra.
Qed.

(** **EXACT FLOCQ BINARY32 PLANE-OFFSET BOUND**:
    `wall_offset_f32 x y z nx ny nz oo` is finite and agrees with exact real
    `nx*x + ny*y + nz*z + oo` to within `1/4` (`<= 6/64 = 3/32 < 1/4`). *)
Theorem f32_wall_offset_error_le_quarter :
  forall x y z nx ny nz oo : float32,
    is_finite 24 128 x = true -> is_finite 24 128 y = true -> is_finite 24 128 z = true ->
    is_finite 24 128 nx = true -> is_finite 24 128 ny = true -> is_finite 24 128 nz = true ->
    is_finite 24 128 oo = true ->
    (Rabs (B2R 24 128 x) <= 8200)%R -> (Rabs (B2R 24 128 y) <= 8200)%R -> (Rabs (B2R 24 128 z) <= 8200)%R ->
    (Rabs (B2R 24 128 nx) <= 1001 / 1000)%R -> (Rabs (B2R 24 128 ny) <= 1 / 1000)%R ->
    (Rabs (B2R 24 128 nz) <= 1001 / 1000)%R -> (Rabs (B2R 24 128 oo) <= 25000)%R ->
    let off := wall_offset_f32 x y z nx ny nz oo in
    is_finite 24 128 off = true /\
    (Rabs (B2R 24 128 off -
      (B2R 24 128 nx * B2R 24 128 x + B2R 24 128 ny * B2R 24 128 y +
       B2R 24 128 nz * B2R 24 128 z + B2R 24 128 oo)) <= / 4)%R.
Proof.
  intros x y z nx ny nz oo Hfx Hfy Hfz Hfnx Hfny Hfnz Hfoo Hx Hy Hz Hnx Hny Hnz Hoo.
  assert (Hmx : (Rabs (B2R 24 128 nx * B2R 24 128 x) <= 9000)%R)
    by (rewrite Rabs_mult; eapply Rle_trans; [apply Rmult_le_compat; try apply Rabs_pos; eassumption | lra]).
  assert (Hmy : (Rabs (B2R 24 128 ny * B2R 24 128 y) <= 9000)%R)
    by (rewrite Rabs_mult; eapply Rle_trans; [apply Rmult_le_compat; try apply Rabs_pos; eassumption | lra]).
  assert (Hmz : (Rabs (B2R 24 128 nz * B2R 24 128 z) <= 9000)%R)
    by (rewrite Rabs_mult; eapply Rle_trans; [apply Rmult_le_compat; try apply Rabs_pos; eassumption | lra]).
  destruct (nc_f32_mul_bound 9000 nx x Hfnx Hfx ltac:(lra) Hmx) as [Hf1 He1].
  destruct (nc_f32_mul_bound 9000 ny y Hfny Hfy ltac:(lra) Hmy) as [Hf2 He2].
  destruct (nc_f32_mul_bound 9000 nz z Hfnz Hfz ltac:(lra) Hmz) as [Hf3 He3].
  set (p1 := Float32.mul nx x) in *.
  set (p2 := Float32.mul ny y) in *.
  set (p3 := Float32.mul nz z) in *.
  assert (Hp1 : (Rabs (B2R 24 128 p1) <= 9001)%R)
    by (pose proof (Rabs_triang_inv (B2R 24 128 p1) (B2R 24 128 nx * B2R 24 128 x)); lra).
  assert (Hp2 : (Rabs (B2R 24 128 p2) <= 9001)%R)
    by (pose proof (Rabs_triang_inv (B2R 24 128 p2) (B2R 24 128 ny * B2R 24 128 y)); lra).
  assert (Hp3 : (Rabs (B2R 24 128 p3) <= 9001)%R)
    by (pose proof (Rabs_triang_inv (B2R 24 128 p3) (B2R 24 128 nz * B2R 24 128 z)); lra).
  assert (Hs1 : (Rabs (B2R 24 128 p1 + B2R 24 128 p2) <= 20000)%R)
    by (eapply Rle_trans; [apply Rabs_triang | lra]).
  destruct (nc_f32_add_bound 20000 p1 p2 Hf1 Hf2 ltac:(lra) Hs1) as [Hfs1 Hes1].
  set (s1 := Float32.add p1 p2) in *.
  assert (Hs1b : (Rabs (B2R 24 128 s1) <= 20001)%R)
    by (pose proof (Rabs_triang_inv (B2R 24 128 s1) (B2R 24 128 p1 + B2R 24 128 p2)); lra).
  assert (Hs2 : (Rabs (B2R 24 128 s1 + B2R 24 128 p3) <= 30000)%R)
    by (eapply Rle_trans; [apply Rabs_triang | lra]).
  destruct (nc_f32_add_bound 30000 s1 p3 Hfs1 Hf3 ltac:(lra) Hs2) as [Hfs2 Hes2].
  set (s2 := Float32.add s1 p3) in *.
  assert (Hs2b : (Rabs (B2R 24 128 s2) <= 30001)%R)
    by (pose proof (Rabs_triang_inv (B2R 24 128 s2) (B2R 24 128 s1 + B2R 24 128 p3)); lra).
  assert (Hs3 : (Rabs (B2R 24 128 s2 + B2R 24 128 oo) <= 60000)%R)
    by (eapply Rle_trans; [apply Rabs_triang | lra]).
  destruct (nc_f32_add_bound 60000 s2 oo Hfs2 Hfoo ltac:(lra) Hs3) as [Hfs3 Hes3].
  unfold wall_offset_f32. fold p1 p2 p3 s1 s2.
  split; [exact Hfs3 |].
  apply Rabs_le_inv in He1, He2, He3, Hes1, Hes2, Hes3.
  apply Rabs_le; lra.
Qed.

(** **EXACT FLOCQ IEEE-754 BINARY32 PUSHOUT THEOREM**:
    When `SC.f_find_wall_collisions_from_list` executes the pushout
    `x' = x + nx * (50 - offset)`, `z' = z + nz * (50 - offset)` for any point
    in the detection band `-50 <= B2R offset <= 50`, BOTH `x'` and `z'` are
    finite AND the pushed-out position satisfies `nx*x' + ny*y + nz*z' + oo >= 49.5 > 49`! *)
Theorem f32_wall_pushout_restores_bay_side :
  forall x y z nx ny nz oo : float32,
    is_finite 24 128 x = true -> is_finite 24 128 y = true -> is_finite 24 128 z = true ->
    is_finite 24 128 nx = true -> is_finite 24 128 ny = true -> is_finite 24 128 nz = true ->
    is_finite 24 128 oo = true ->
    (Rabs (B2R 24 128 x) <= 8200)%R -> (Rabs (B2R 24 128 y) <= 8200)%R -> (Rabs (B2R 24 128 z) <= 8200)%R ->
    (Rabs (B2R 24 128 nx) <= 1001 / 1000)%R -> (Rabs (B2R 24 128 ny) <= 1 / 1000)%R ->
    (Rabs (B2R 24 128 nz) <= 1001 / 1000)%R -> (Rabs (B2R 24 128 oo) <= 25000)%R ->
    (999 / 1000 <= B2R 24 128 nx * B2R 24 128 nx + B2R 24 128 nz * B2R 24 128 nz <= 1001 / 1000)%R ->
    let off := wall_offset_f32 x y z nx ny nz oo in
    (-50 <= B2R 24 128 off <= 50)%R ->
    let x' := wall_pushout_x_f32 x nx (f32_z 50) off in
    let z' := wall_pushout_z_f32 z nz (f32_z 50) off in
    is_finite 24 128 x' = true /\
    is_finite 24 128 z' = true /\
    (B2R 24 128 nx * B2R 24 128 x' + B2R 24 128 ny * B2R 24 128 y +
     B2R 24 128 nz * B2R 24 128 z' + B2R 24 128 oo >= 495 / 10)%R.
Proof.
  intros x y z nx ny nz oo Hfx Hfy Hfz Hfnx Hfny Hfnz Hfoo Hx Hy Hz Hnx Hny Hnz Hoo Hn2 off Hoff x' z'.
  destruct (f32_wall_offset_error_le_quarter x y z nx ny nz oo
              Hfx Hfy Hfz Hfnx Hfny Hfnz Hfoo Hx Hy Hz Hnx Hny Hnz Hoo) as [Hfoff Heoff].
  fold off in Hfoff, Heoff.
  destruct nc_f32_50_exact as [Hf50 Hb50].
  assert (Hd_abs : (Rabs (B2R 24 128 (f32_z 50) - B2R 24 128 off) <= 100)%R)
    by (rewrite Hb50; apply Rabs_le; lra).
  destruct (nc_f32_sub_bound 100 (f32_z 50) off Hf50 Hfoff ltac:(lra) Hd_abs) as [Hf_d He_d].
  set (d := Float32.sub (f32_z 50) off) in *.
  assert (Hd_rng : (-1 <= B2R 24 128 d <= 101)%R)
    by (rewrite Hb50 in He_d; apply Rabs_le_inv in He_d; lra).
  assert (Hmd_x : (Rabs (B2R 24 128 nx * B2R 24 128 d) <= 200)%R).
  { rewrite Rabs_mult. assert (Rabs (B2R 24 128 d) <= 101)%R by (apply Rabs_le; lra).
    eapply Rle_trans; [apply Rmult_le_compat; try apply Rabs_pos; eassumption | lra]. }
  assert (Hmd_z : (Rabs (B2R 24 128 nz * B2R 24 128 d) <= 200)%R).
  { rewrite Rabs_mult. assert (Rabs (B2R 24 128 d) <= 101)%R by (apply Rabs_le; lra).
    eapply Rle_trans; [apply Rmult_le_compat; try apply Rabs_pos; eassumption | lra]. }
  destruct (nc_f32_mul_bound 200 nx d Hfnx Hf_d ltac:(lra) Hmd_x) as [Hfx_m Hex_m].
  destruct (nc_f32_mul_bound 200 nz d Hfnz Hf_d ltac:(lra) Hmd_z) as [Hfz_m Hez_m].
  set (mx := Float32.mul nx d) in *.
  set (mz := Float32.mul nz d) in *.
  assert (Hsum_x : (Rabs (B2R 24 128 x + B2R 24 128 mx) <= 9000)%R).
  { pose proof (Rabs_triang_inv (B2R 24 128 mx) (B2R 24 128 nx * B2R 24 128 d)).
    eapply Rle_trans; [apply Rabs_triang | lra]. }
  assert (Hsum_z : (Rabs (B2R 24 128 z + B2R 24 128 mz) <= 9000)%R).
  { pose proof (Rabs_triang_inv (B2R 24 128 mz) (B2R 24 128 nz * B2R 24 128 d)).
    eapply Rle_trans; [apply Rabs_triang | lra]. }
  destruct (nc_f32_add_bound 9000 x mx Hfx Hfx_m ltac:(lra) Hsum_x) as [Hfx' Hex'].
  destruct (nc_f32_add_bound 9000 z mz Hfz Hfz_m ltac:(lra) Hsum_z) as [Hfz' Hez'].
  unfold x', z', wall_pushout_x_f32, wall_pushout_z_f32. fold d mx mz.
  split; [exact Hfx' | split; [exact Hfz' |]].
  set (rx := B2R 24 128 x) in *. set (ry := B2R 24 128 y) in *. set (rz := B2R 24 128 z) in *.
  set (rnx := B2R 24 128 nx) in *. set (rny := B2R 24 128 ny) in *. set (rnz := B2R 24 128 nz) in *.
  set (roo := B2R 24 128 oo) in *. set (roff := B2R 24 128 off) in *.
  set (rd := B2R 24 128 d) in *.
  set (rx' := B2R 24 128 (Float32.add x mx)) in *.
  set (rz' := B2R 24 128 (Float32.add z mz)) in *.
  rewrite Hb50 in He_d.
  apply Rabs_le_inv in Heoff, He_d, Hex_m, Hez_m, Hex', Hez', Hnx, Hnz.
  (* Error on x' - (x + nx*(50 - off)) is at most 1/64 + 1/64 + 1.001/64 < 0.05 *)
  assert (Hdx_err : (Rabs (rx' - (rx + rnx * (50 - roff))) <= 1 / 20)%R).
  { apply Rabs_le.
    assert (H1 : (Rabs (rnx * (rd - (50 - roff))) <= (1001 / 1000) * (/ 64))%R).
    { rewrite Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos; [apply Rabs_le; exact Hnx | apply Rabs_le; exact He_d]. }
    apply Rabs_le_inv in H1. lra. }
  assert (Hdz_err : (Rabs (rz' - (rz + rnz * (50 - roff))) <= 1 / 20)%R).
  { apply Rabs_le.
    assert (H1 : (Rabs (rnz * (rd - (50 - roff))) <= (1001 / 1000) * (/ 64))%R).
    { rewrite Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos; [apply Rabs_le; exact Hnz | apply Rabs_le; exact He_d]. }
    apply Rabs_le_inv in H1. lra. }
  assert (Hnx_e : (Rabs (rnx * (rx' - (rx + rnx * (50 - roff)))) <= 6 / 100)%R).
  { rewrite Rabs_mult.
    eapply Rle_trans; [apply Rmult_le_compat; try apply Rabs_pos; [apply Rabs_le; exact Hnx | exact Hdx_err] | lra]. }
  assert (Hnz_e : (Rabs (rnz * (rz' - (rz + rnz * (50 - roff)))) <= 6 / 100)%R).
  { rewrite Rabs_mult.
    eapply Rle_trans; [apply Rmult_le_compat; try apply Rabs_pos; [apply Rabs_le; exact Hnz | exact Hdz_err] | lra]. }
  apply Rabs_le_inv in Hnx_e, Hnz_e.
  (* Exact algebraic expansion:
     rnx * rx' + rny * ry + rnz * rz' + roo
     = (rnx*rx + rny*ry + rnz*rz + roo) + (rnx^2 + rnz^2)*(50 - roff) + rnx*(...) + rnz*(...)
     >= (roff - 1/4) + (999/1000)*(50 - roff) - 12/100
     = 50 - 1/1000*(50 - roff) - 37/100 >= 50 - 100/1000 - 37/100 = 49.53 > 49.5! *)
  assert (Hmain : (rnx * rx' + rny * ry + rnz * rz' + roo =
    (rnx * rx + rny * ry + rnz * rz + roo) +
    (rnx * rnx + rnz * rnz) * (50 - roff) +
    rnx * (rx' - (rx + rnx * (50 - roff))) +
    rnz * (rz' - (rz + rnz * (50 - roff))))%R) by ring.
  rewrite Hmain.
  assert (Hpos : (0 <= 50 - roff <= 100)%R) by lra.
  assert (Hmul_ge : ((999 / 1000) * (50 - roff) <= (rnx * rnx + rnz * rnz) * (50 - roff))%R)
    by (apply Rmult_le_compat_r; lra).
  lra.
Qed.

(** **END-TO-END QUARTER-STEP INDUCTIVE CONTAINMENT FOR `|v| < 120`**
    Directly consumes `OpPerformStepLoops.f32_{air,ground}_intended_qstep_lt_31`! *)
Theorem north_cliff_qstep_inductive_seal :
  forall x0 y0 z0 vx vz ny_fl y1 nx ny nz oo : float32,
    is_finite 24 128 x0 = true -> is_finite 24 128 y0 = true -> is_finite 24 128 z0 = true ->
    is_finite 24 128 vx = true -> is_finite 24 128 vz = true ->
    is_finite 24 128 ny_fl = true -> is_finite 24 128 y1 = true ->
    is_finite 24 128 nx = true -> is_finite 24 128 ny = true -> is_finite 24 128 nz = true ->
    is_finite 24 128 oo = true ->
    (Rabs (B2R 24 128 x0) <= 8160)%R -> (Rabs (B2R 24 128 y0) <= 8000)%R ->
    (Rabs (B2R 24 128 z0) <= 8160)%R ->
    (Rabs (B2R 24 128 vx) < 120)%R -> (Rabs (B2R 24 128 vz) < 120)%R ->
    (Rabs (B2R 24 128 ny_fl) <= 1)%R ->
    (Rabs (B2R 24 128 y1 - B2R 24 128 y0) <= 200)%R ->
    (Rabs (B2R 24 128 nx) <= 1001 / 1000)%R -> (Rabs (B2R 24 128 ny) <= 1 / 1000)%R ->
    (Rabs (B2R 24 128 nz) <= 1001 / 1000)%R -> (Rabs (B2R 24 128 oo) <= 25000)%R ->
    (999 / 1000 <= B2R 24 128 nx * B2R 24 128 nx + B2R 24 128 nz * B2R 24 128 nz <= 1001 / 1000)%R ->
    (B2R 24 128 nx * B2R 24 128 x0 + B2R 24 128 ny * B2R 24 128 y0 +
     B2R 24 128 nz * B2R 24 128 z0 + B2R 24 128 oo >= 49)%R ->
    forall is_ground : bool,
      let x1 := if is_ground then OpMarioStep.f32_ground_intended x0 ny_fl vx else OpMarioStep.f32_air_intended x0 vx in
      let z1 := if is_ground then OpMarioStep.f32_ground_intended z0 ny_fl vz else OpMarioStep.f32_air_intended z0 vz in
      let off := wall_offset_f32 x1 y1 z1 nx ny nz oo in
      (* 1. Intended quarter-step position NEVER tunnels below offset -50! *)
      is_finite 24 128 x1 = true /\
      is_finite 24 128 z1 = true /\
      is_finite 24 128 off = true /\
      (B2R 24 128 off > 3)%R /\
      (* 2. Either still > 50 (hence d >= 49), OR in (-50, 50] and pushout restores d >= 49.5 >= 49! *)
      ((B2R 24 128 off > 50 /\
        B2R 24 128 nx * B2R 24 128 x1 + B2R 24 128 ny * B2R 24 128 y1 +
        B2R 24 128 nz * B2R 24 128 z1 + B2R 24 128 oo >= 49)%R \/
       ((-50 <= B2R 24 128 off <= 50)%R /\
        let x' := wall_pushout_x_f32 x1 nx (f32_z 50) off in
        let z' := wall_pushout_z_f32 z1 nz (f32_z 50) off in
        is_finite 24 128 x' = true /\ is_finite 24 128 z' = true /\
        (B2R 24 128 nx * B2R 24 128 x' + B2R 24 128 ny * B2R 24 128 y1 +
         B2R 24 128 nz * B2R 24 128 z' + B2R 24 128 oo >= 495 / 10)%R)).
Proof.
  intros x0 y0 z0 vx vz ny_fl y1 nx ny nz oo
         Hfx0 Hfy0 Hfz0 Hfvx Hfvz Hfnyf Hfy1 Hfnx Hfny Hfnz Hfoo
         Hx0 Hy0 Hz0 Hvx Hvz Hnyf Hdy Hnx Hny Hnz Hoo Hn2 Hd0 is_ground x1 z1 off.
  assert (Hq : is_finite 24 128 x1 = true /\ (Rabs (B2R 24 128 x1 - B2R 24 128 x0) < 31)%R /\
               is_finite 24 128 z1 = true /\ (Rabs (B2R 24 128 z1 - B2R 24 128 z0) < 31)%R).
  { destruct is_ground.
    - destruct (f32_ground_intended_qstep_lt_31 x0 ny_fl vx Hfx0 Hfnyf Hfvx ltac:(lra) Hnyf Hvx) as (H1 & H2 & _).
      destruct (f32_ground_intended_qstep_lt_31 z0 ny_fl vz Hfz0 Hfnyf Hfvz ltac:(lra) Hnyf Hvz) as (H3 & H4 & _).
      exact (conj H1 (conj H2 (conj H3 H4))).
    - destruct (f32_air_intended_qstep_lt_31 x0 vx Hfx0 Hfvx ltac:(lra) Hvx) as (H1 & H2 & _).
      destruct (f32_air_intended_qstep_lt_31 z0 vz Hfz0 Hfvz ltac:(lra) Hvz) as (H3 & H4 & _).
      exact (conj H1 (conj H2 (conj H3 H4))). }
  destruct Hq as (Hfx1 & Hdx & Hfz1 & Hdz).
  assert (Hx1 : (Rabs (B2R 24 128 x1) <= 8200)%R)
    by (pose proof (Rabs_triang_inv (B2R 24 128 x1) (B2R 24 128 x0)); lra).
  assert (Hy1 : (Rabs (B2R 24 128 y1) <= 8200)%R)
    by (pose proof (Rabs_triang_inv (B2R 24 128 y1) (B2R 24 128 y0)); lra).
  assert (Hz1 : (Rabs (B2R 24 128 z1) <= 8200)%R)
    by (pose proof (Rabs_triang_inv (B2R 24 128 z1) (B2R 24 128 z0)); lra).
  destruct (f32_wall_offset_error_le_quarter x1 y1 z1 nx ny nz oo
              Hfx1 Hfy1 Hfz1 Hfnx Hfny Hfnz Hfoo Hx1 Hy1 Hz1 Hnx Hny Hnz Hoo) as [Hfoff Heoff].
  fold off in Hfoff, Heoff.
  destruct (wall_band_no_skip_qstep_lt_31
              (B2R 24 128 nx) (B2R 24 128 ny) (B2R 24 128 nz) (B2R 24 128 oo)
              (B2R 24 128 x0) (B2R 24 128 y0) (B2R 24 128 z0)
              (B2R 24 128 x1 - B2R 24 128 x0)
              (B2R 24 128 y1 - B2R 24 128 y0)
              (B2R 24 128 z1 - B2R 24 128 z0)
              (proj2 Hn2) Hny Hd0 Hdx Hdz Hdy) as [Hd1_gt _].
  replace (B2R 24 128 x0 + (B2R 24 128 x1 - B2R 24 128 x0))%R with (B2R 24 128 x1) in Hd1_gt by ring.
  replace (B2R 24 128 y0 + (B2R 24 128 y1 - B2R 24 128 y0))%R with (B2R 24 128 y1) in Hd1_gt by ring.
  replace (B2R 24 128 z0 + (B2R 24 128 z1 - B2R 24 128 z0))%R with (B2R 24 128 z1) in Hd1_gt by ring.
  apply Rabs_le_inv in Heoff.
  split; [exact Hfx1 | split; [exact Hfz1 | split; [exact Hfoff | split; [lra |]]]].
  destruct (Rle_dec (B2R 24 128 off) 50%R) as [Hle50 | Hgt50].
  - right. split; [lra |].
    exact (f32_wall_pushout_restores_bay_side x1 y1 z1 nx ny nz oo
             Hfx1 Hfy1 Hfz1 Hfnx Hfny Hfnz Hfoo Hx1 Hy1 Hz1 Hnx Hny Hnz Hoo Hn2 ltac:(fold off; lra)).
  - left. lra.
Qed.

(* ======================================================================= *)
(* 4. Full `ClightBigstep` Operational Semantics of                        *)
(*    `SC.f_find_wall_collisions_from_list` inside `jrb_linked_core lp`    *)
(* ======================================================================= *)

Lemma fo_wall_all_chk :
  fo_chk_env (prog_comp_env SC.prog) SC._WallCollisionData SC._x 0 = true /\
  fo_chk_env (prog_comp_env SC.prog) SC._WallCollisionData SC._y 4 = true /\
  fo_chk_env (prog_comp_env SC.prog) SC._WallCollisionData SC._z 8 = true /\
  fo_chk_env (prog_comp_env SC.prog) SC._WallCollisionData SC._offsetY 12 = true /\
  fo_chk_env (prog_comp_env SC.prog) SC._WallCollisionData SC._radius 16 = true /\
  fo_chk_env (prog_comp_env SC.prog) SC._WallCollisionData SC._numWalls 22 = true /\
  fo_chk_env (prog_comp_env SC.prog) SC._WallCollisionData SC._walls 24 = true /\
  fo_chk_env (prog_comp_env SC.prog) SC._Surface SC._type 0 = true /\
  fo_chk_env (prog_comp_env SC.prog) SC._Surface SC._flags 4 = true /\
  fo_chk_env (prog_comp_env SC.prog) SC._Surface SC._lowerY 6 = true /\
  fo_chk_env (prog_comp_env SC.prog) SC._Surface SC._upperY 8 = true /\
  fo_chk_env (prog_comp_env SC.prog) SC._Surface SC._vertex1 10 = true /\
  fo_chk_env (prog_comp_env SC.prog) SC._Surface SC._vertex2 16 = true /\
  fo_chk_env (prog_comp_env SC.prog) SC._Surface SC._vertex3 22 = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma fo_wcd_x : forall ge, cenv_has_sc ge -> fo_ok_sc ge SC._WallCollisionData SC._x 0.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj1 fo_wall_all_chk)). Qed.
Lemma fo_wcd_y : forall ge, cenv_has_sc ge -> fo_ok_sc ge SC._WallCollisionData SC._y 4.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj1 (proj2 fo_wall_all_chk))). Qed.
Lemma fo_wcd_z : forall ge, cenv_has_sc ge -> fo_ok_sc ge SC._WallCollisionData SC._z 8.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj1 (proj2 (proj2 fo_wall_all_chk)))). Qed.
Lemma fo_wcd_offsetY : forall ge, cenv_has_sc ge -> fo_ok_sc ge SC._WallCollisionData SC._offsetY 12.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj1 (proj2 (proj2 (proj2 fo_wall_all_chk))))). Qed.
Lemma fo_wcd_radius : forall ge, cenv_has_sc ge -> fo_ok_sc ge SC._WallCollisionData SC._radius 16.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj1 (proj2 (proj2 (proj2 (proj2 fo_wall_all_chk)))))). Qed.
Lemma fo_wcd_numWalls : forall ge, cenv_has_sc ge -> fo_ok_sc ge SC._WallCollisionData SC._numWalls 22.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 fo_wall_all_chk))))))). Qed.
Lemma fo_wcd_walls : forall ge, cenv_has_sc ge -> fo_ok_sc ge SC._WallCollisionData SC._walls 24.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 fo_wall_all_chk)))))))). Qed.
Lemma fo_sf_type : forall ge, cenv_has_sc ge -> fo_ok_sc ge SC._Surface SC._type 0.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 fo_wall_all_chk))))))))). Qed.
Lemma fo_sf_flags : forall ge, cenv_has_sc ge -> fo_ok_sc ge SC._Surface SC._flags 4.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 fo_wall_all_chk)))))))))). Qed.
Lemma fo_sf_lowerY : forall ge, cenv_has_sc ge -> fo_ok_sc ge SC._Surface SC._lowerY 6.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 fo_wall_all_chk))))))))))). Qed.
Lemma fo_sf_upperY : forall ge, cenv_has_sc ge -> fo_ok_sc ge SC._Surface SC._upperY 8.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 fo_wall_all_chk)))))))))))). Qed.
Lemma fo_sf_v1 : forall ge, cenv_has_sc ge -> fo_ok_sc ge SC._Surface SC._vertex1 10.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 fo_wall_all_chk))))))))))))). Qed.
Lemma fo_sf_v2 : forall ge, cenv_has_sc ge -> fo_ok_sc ge SC._Surface SC._vertex2 16.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 fo_wall_all_chk)))))))))))))). Qed.
Lemma fo_sf_v3 : forall ge, cenv_has_sc ge -> fo_ok_sc ge SC._Surface SC._vertex3 22.
Proof. intros ge HC. exact (fo_chk_env_ge _ ge _ _ _ HC (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 fo_wall_all_chk)))))))))))))). Qed.

Theorem jrb_linked_core_resolves_wall_fns : forall lp,
  jrb_linked_core lp ->
  cenv_has_sc (globalenv lp) /\
  (exists b, Genv.find_symbol (globalenv lp) SC._find_wall_collisions_from_list = Some b /\
             Genv.find_funct_ptr (globalenv lp) b = Some (Internal SC.f_find_wall_collisions_from_list)) /\
  (exists b, Genv.find_symbol (globalenv lp) SC._find_wall_collisions = Some b /\
             Genv.find_funct_ptr (globalenv lp) b = Some (Internal SC.f_find_wall_collisions)) /\
  (exists b, Genv.find_symbol (globalenv lp) SC._gCheckingSurfaceCollisionsForCamera = Some b).
Proof.
  intros lp Hcore.
  pose proof (jrb_core_LO_surface_collision lp Hcore) as Hlo.
  split; [exact (linked_core_cenv_has_sc lp Hcore) | split; [| split]].
  - eapply linkorder_resolves_funct; [exact Hlo | vm_compute; reflexivity].
  - eapply linkorder_resolves_funct; [exact Hlo | vm_compute; reflexivity].
  - eapply linkorder_resolves_symbol; [exact Hlo | vm_compute; reflexivity].
Qed.

(** Generic field-load helper for `WallCollisionData` and `Surface`. *)
Lemma eval_struct_field_load : forall ge e le m id sid fld ty ch bd od d v,
  fo_ok_sc ge sid fld d ->
  access_mode ty = By_value ch ->
  le ! id = Some (Vptr bd od) ->
  eval_expr ge e le m
    (Efield (Ederef (Etempvar id (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fld ty) v ->
  Mem.loadv ch m (Vptr bd (Ptrofs.add od (Ptrofs.repr d))) = Some v.
Proof.
  intros ge e le m id sid fld ty ch bd od d v Hfo Ham Hle He.
  inv He.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; [| cbn in *; discriminate] end.
  match goal with Hed : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hed end.
  match goal with Hld : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hld end.
  cbn [typeof] in *.
  match goal with E : Tstruct _ _ = Tstruct _ _ |- _ => inv E end.
  match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv Hd; cbn [access_mode] in *; try discriminate end.
  inv_eexpr. rewrite Hle in *. clean_some.
  match goal with Hco : (genv_cenv ge) ! _ = Some _, Hf : field_offset _ fld _ = OK _ |- _ =>
    rewrite (Hfo _ Hco) in Hf; inv Hf end.
  match goal with Hd : deref_loc ty _ _ _ _ _ |- _ =>
    inv Hd; try congruence; rewrite Ham in *; clean_some; assumption end.
Qed.

Lemma eval_struct_field_lvalue : forall ge e le m id sid fld ty bd od d b ofs bf,
  fo_ok_sc ge sid fld d ->
  le ! id = Some (Vptr bd od) ->
  eval_lvalue ge e le m
    (Efield (Ederef (Etempvar id (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fld ty) b ofs bf ->
  b = bd /\ ofs = Ptrofs.add od (Ptrofs.repr d) /\ bf = Full.
Proof.
  intros ge e le m id sid fld ty bd od d b ofs bf Hfo Hle Hl.
  inv Hl; [| cbn [typeof] in *; discriminate].
  match goal with Hed : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hed end.
  match goal with Hld : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hld end.
  cbn [typeof] in *.
  match goal with E : Tstruct _ _ = Tstruct _ _ |- _ => inv E end.
  match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ =>
    inv Hd; cbn [access_mode] in *; try discriminate end.
  inv_eexpr. rewrite Hle in *.
  match goal with E : Some (Vptr bd od) = Some (Vptr _ _) |- _ =>
    injection E as <- <- end.
  match goal with Hco : (genv_cenv ge) ! _ = Some _, Hf : field_offset _ fld _ = OK _ |- _ =>
    rewrite (Hfo _ Hco) in Hf; inv Hf end.
  repeat split; reflexivity.
Qed.

Lemma nc_sem_add_array_int : forall cenv t n b ofs i m,
  Cop.sem_binary_operation cenv Oadd (Vptr b ofs) (tarray t n) (Vint i) tint m =
  Some (Vptr b (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr (sizeof cenv t)) (Ptrofs.of_ints i)))).
Proof.
  intros. unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_add_ptr_int.
  cbn [Cop.classify_add Archi.ptr64]. reflexivity.
Qed.

Lemma nc_ptrofs_vcoord_ofs : forall os base_ofs k,
  0 <= k <= 2 ->
  Ptrofs.add (Ptrofs.add os (Ptrofs.repr base_ofs))
    (Ptrofs.mul (Ptrofs.repr 2) (Ptrofs.of_ints (Int.repr k))) =
  Ptrofs.add os (Ptrofs.repr (base_ofs + 2 * k)).
Proof.
  intros os base_ofs k Hk.
  rewrite Ptrofs.add_assoc. f_equal.
  unfold Ptrofs.of_ints, Ptrofs.add, Ptrofs.mul.
  rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_add; [apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr |].
  eapply Ptrofs.eqm_trans; [apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr |].
  apply Ptrofs.eqm_mult; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
Qed.

Lemma eval_sc_vcoord : forall ge e le m bs os fld base_ofs k c v,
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
  match goal with E : Tstruct _ _ = Tstruct _ _ |- _ => inv E end.
  match goal with Hco : (genv_cenv ge) ! SC._Surface = Some _, Hf : field_offset _ fld _ = OK _ |- _ =>
    rewrite (Hfo _ Hco) in Hf; inv Hf end.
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
        cbn [typeof access_mode] in E; first [ discriminate E | inv E | clear E ]
    | E : Full = Bits _ _ _ |- _ => discriminate E
    | E : Bits _ _ _ = Full |- _ => discriminate E
    | Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb
    | Hlv : Mem.loadv _ _ (Vptr _ _) = _ |- _ => cbn [Mem.loadv] in Hlv
    end end.
  match goal with Hb : Cop.sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hb; rewrite nc_sem_add_array_int in Hb; cbn [sizeof] in Hb;
    rewrite nc_ptrofs_vcoord_ofs in Hb by exact Hk;
    injection Hb as E1 E2; rewrite <- E1, <- E2 in *; clear E1 E2 end.
  unfold Mem.loadv in *.
  match goal with Hlv : Mem.load Mint16signed m _ _ = Some v |- _ =>
    assert (Heqv : Some (Vint (Int.repr c)) = Some v) by (rewrite <- Hld; exact Hlv);
    injection Heqv as <-; reflexivity end.
Qed.

(** Binary32 edge-check expression matching `f_find_wall_collisions_from_list`
    for `Z_PROJ, nz > 0` (`(ya - y)*(wb - wa) - (wa - px)*(yb - ya) <= 0.0f`)
    and `X_PROJ, nx > 0` (`(ya - y)*(wb - wa) - (wa - (-pz))*(yb - ya) <= 0.0f`). *)
Definition wall_edge_f32 (p y wa ya wb yb : float32) : float32 :=
  Float32.sub
    (Float32.mul (Float32.sub ya y) (Float32.sub wb wa))
    (Float32.mul (Float32.sub wa p) (Float32.sub yb ya)).

Definition wall_zproj_pos_edges_f32 (px y : float32) (t : tri) : Prop :=
  let '(x1, y1, _) := t_v1 t in
  let '(x2, y2, _) := t_v2 t in
  let '(x3, y3, _) := t_v3 t in
  Float32.cmp Cgt (wall_edge_f32 px y (Float32.of_int (Int.repr x1)) (Float32.of_int (Int.repr y1))
                                      (Float32.of_int (Int.repr x2)) (Float32.of_int (Int.repr y2))) Float32.zero = false /\
  Float32.cmp Cgt (wall_edge_f32 px y (Float32.of_int (Int.repr x2)) (Float32.of_int (Int.repr y2))
                                      (Float32.of_int (Int.repr x3)) (Float32.of_int (Int.repr y3))) Float32.zero = false /\
  Float32.cmp Cgt (wall_edge_f32 px y (Float32.of_int (Int.repr x3)) (Float32.of_int (Int.repr y3))
                                      (Float32.of_int (Int.repr x1)) (Float32.of_int (Int.repr y1))) Float32.zero = false.

Definition wall_xproj_pos_edges_f32 (pz y : float32) (t : tri) : Prop :=
  let '(_, y1, z1) := t_v1 t in
  let '(_, y2, z2) := t_v2 t in
  let '(_, y3, z3) := t_v3 t in
  let npz := Float32.neg pz in
  Float32.cmp Cgt (wall_edge_f32 npz y (Float32.of_int (Int.neg (Int.repr z1))) (Float32.of_int (Int.repr y1))
                                       (Float32.of_int (Int.neg (Int.repr z2))) (Float32.of_int (Int.repr y2))) Float32.zero = false /\
  Float32.cmp Cgt (wall_edge_f32 npz y (Float32.of_int (Int.neg (Int.repr z2))) (Float32.of_int (Int.repr y2))
                                       (Float32.of_int (Int.neg (Int.repr z3))) (Float32.of_int (Int.repr y3))) Float32.zero = false /\
  Float32.cmp Cgt (wall_edge_f32 npz y (Float32.of_int (Int.neg (Int.repr z3))) (Float32.of_int (Int.repr y3))
                                       (Float32.of_int (Int.neg (Int.repr z1))) (Float32.of_int (Int.repr y1))) Float32.zero = false.

Lemma nc_sem_mul_f32 : forall ge a b w m,
  Cop.sem_binary_operation ge Omul a tfloat b tfloat m = Some w ->
  exists f1 f2, a = Vsingle f1 /\ b = Vsingle f2 /\ w = Vsingle (Float32.mul f1 f2).
Proof.
  intros ge a b w m H.
  destruct a; destruct b; try (cbn in H; first [discriminate | destruct Archi.ptr64; discriminate]).
  exists f, f0. repeat split.
  change (Cop.sem_binary_operation ge Omul (Vsingle f) tfloat (Vsingle f0) tfloat m)
    with (Some (Vsingle (Float32.mul f f0))) in H. inv H. reflexivity.
Qed.

Lemma nc_sem_cmp_f32_tshort : forall ge op c a b w m,
  (op = Olt /\ c = Clt \/ op = Ogt /\ c = Cgt) ->
  Cop.sem_binary_operation ge op a tfloat b tshort m = Some w ->
  exists f i, a = Vsingle f /\ b = Vint i /\ w = Val.of_bool (Float32.cmp c f (Float32.of_int i)).
Proof.
  intros ge op c a b w m [[-> ->] | [-> ->]] H;
    destruct a; destruct b; try (cbn in H; first [discriminate | destruct Archi.ptr64; discriminate]);
    exists f, i; repeat split;
    [ change (Cop.sem_binary_operation ge Olt (Vsingle f) tfloat (Vint i) tshort m)
        with (Some (Val.of_bool (Float32.cmp Clt f (Float32.of_int i)))) in H
    | change (Cop.sem_binary_operation ge Ogt (Vsingle f) tfloat (Vint i) tshort m)
        with (Some (Val.of_bool (Float32.cmp Cgt f (Float32.of_int i)))) in H ];
    inv H; reflexivity.
Qed.

Lemma nc_sem_cast_tshort_tfloat : forall i m,
  Cop.sem_cast (Vint i) tshort tfloat m = Some (Vsingle (Float32.of_int i)).
Proof. intros; reflexivity. Qed.

Lemma nc_sem_cast_tint_tfloat : forall i m,
  Cop.sem_cast (Vint i) tint tfloat m = Some (Vsingle (Float32.of_int i)).
Proof. intros; reflexivity. Qed.

Lemma nc_sem_cast_tfloat_tfloat : forall f m,
  Cop.sem_cast (Vsingle f) tfloat tfloat m = Some (Vsingle f).
Proof. intros; reflexivity. Qed.

Lemma nc_f32_50_le_200 :
  Float32.cmp Cgt (f32_z 50) (Float32.of_bits (Int.repr 1128792064)) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma nc_ptrofs_walls_ofs : forall od nw,
  0 <= nw < 4 ->
  Ptrofs.add (Ptrofs.add od (Ptrofs.repr 24))
    (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr nw))) =
  Ptrofs.add od (Ptrofs.repr (24 + 4 * nw)).
Proof.
  intros od nw Hnw.
  rewrite Ptrofs.add_assoc. f_equal.
  unfold Ptrofs.of_ints, Ptrofs.add, Ptrofs.mul.
  rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_add; [apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr |].
  eapply Ptrofs.eqm_trans; [apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr |].
  apply Ptrofs.eqm_mult; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
Qed.

(** Raw memory layout of a wall `Surface` struct in `m` matching triangle `t`. *)
Definition wall_surf_in_mem (m : mem) (bs : block) (os : ptrofs) (t : tri)
    (flags : Z) (nx ny nz oo : float32) : Prop :=
  let '(x1, y1, z1) := t_v1 t in
  let '(x2, y2, z2) := t_v2 t in
  let '(x3, y3, z3) := t_v3 t in
  Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 0))) = Some (Vint (Int.repr (t_type t))) /\
  Mem.loadv Mint8signed  m (Vptr bs (Ptrofs.add os (Ptrofs.repr 4))) = Some (Vint (Int.repr flags)) /\
  Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 6))) = Some (Vint (Int.repr (tri_min_y t))) /\
  Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 8))) = Some (Vint (Int.repr (tri_max_y t))) /\
  Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 10))) = Some (Vint (Int.repr x1)) /\
  Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 12))) = Some (Vint (Int.repr y1)) /\
  Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 14))) = Some (Vint (Int.repr z1)) /\
  Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 16))) = Some (Vint (Int.repr x2)) /\
  Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 18))) = Some (Vint (Int.repr y2)) /\
  Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 20))) = Some (Vint (Int.repr z2)) /\
  Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 22))) = Some (Vint (Int.repr x3)) /\
  Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 24))) = Some (Vint (Int.repr y3)) /\
  Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 26))) = Some (Vint (Int.repr z3)) /\
  Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) /\
  Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny) /\
  Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) /\
  Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo).

Lemma exec_wall_while_null : forall ge e le m body t le' m' out,
  le ! SC._surfaceNode = Some Vnullptr ->
  exec_stmt function_entry2 ge e le m
    (Swhile
      (Ebinop One
        (Etempvar SC._surfaceNode (tptr (Tstruct SC._SurfaceNode noattr)))
        (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
      body)
    t le' m' out ->
  t = E0 /\ le' = le /\ m' = m /\ out = Out_normal.
Proof.
  intros ge e le m body t le' m' out Hsn Hw.
  assert (Hcond : forall t0 le0 m0 out0,
    exec_stmt function_entry2 ge e le m
      (Sifthenelse
        (Ebinop One
          (Etempvar SC._surfaceNode (tptr (Tstruct SC._SurfaceNode noattr)))
          (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
        Sskip Sbreak)
      t0 le0 m0 out0 ->
    t0 = E0 /\ le0 = le /\ m0 = m /\ out0 = Out_break).
  { intros t0 le0 m0 out0 Hi.
    inv Hi. inv_eexpr. rewrite Hsn in *. clean_some. cbn [typeof] in *.
    match goal with Hc : Cop.sem_cast _ tint (tptr tvoid) _ = Some _ |- _ =>
      cbn [Cop.sem_cast Cop.classify_cast tint tptr tvoid Archi.ptr64] in Hc; inv Hc end.
    match goal with Hb : Cop.sem_binary_operation _ One _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof Cop.sem_binary_operation Cop.sem_cmp Cop.classify_cmp
           Val.cmpu_bool Int.eq Archi.ptr64 Vnullptr] in Hb; inv Hb end.
    match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
      pose proof (bool_val_of_bool_tint false _ _ Hbv) as -> end.
    match goal with Hbr : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hbr end.
    repeat split; reflexivity. }
  unfold Swhile in Hw. inv Hw.
  - (* exec_Sloop_stop1 *)
    match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence _ body) _ _ _ _ |- _ => inv Hs end.
    + match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ Out_normal |- _ =>
        destruct (Hcond _ _ _ _ Hi) as (_ & _ & _ & Hbad); discriminate end.
    + match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ =>
        destruct (Hcond _ _ _ _ Hi) as (-> & -> & -> & ->) end.
      match goal with Ho : out_break_or_return Out_break _ |- _ => inv Ho end.
      repeat split; reflexivity.
  - (* exec_Sloop_stop2 *)
    match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence _ body) _ _ _ _ |- _ => inv Hs end.
    + match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ Out_normal |- _ =>
        destruct (Hcond _ _ _ _ Hi) as (_ & _ & _ & Hbad); discriminate end.
    + match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ =>
        destruct (Hcond _ _ _ _ Hi) as (_ & _ & _ & ->) end.
      match goal with Ho : out_normal_or_continue Out_break |- _ => inv Ho end.
  - (* exec_Sloop_loop *)
    match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence _ body) _ _ _ _ |- _ => inv Hs end.
    + match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ Out_normal |- _ =>
        destruct (Hcond _ _ _ _ Hi) as (_ & _ & _ & Hbad); discriminate end.
    + match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ =>
        destruct (Hcond _ _ _ _ Hi) as (_ & _ & _ & ->) end.
      match goal with Ho : out_normal_or_continue Out_break |- _ => inv Ho end.
Qed.

(** Empty-list operational theorem for `SC.f_find_wall_collisions_from_list`. *)
Theorem op_find_wall_collisions_from_list_nil :
  forall ge m b_data o_data x y z offY rad tr m' vres,
    cenv_has_sc ge ->
    Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 0)))  = Some (Vsingle x) ->
    Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 4)))  = Some (Vsingle y) ->
    Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 8)))  = Some (Vsingle z) ->
    Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 12))) = Some (Vsingle offY) ->
    Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 16))) = Some (Vsingle rad) ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_wall_collisions_from_list)
      [Vnullptr; Vptr b_data o_data] tr m' vres ->
    tr = E0 /\ m' = m /\ vres = Vint Int.zero.
Proof.
  intros ge m b_data o_data x y z offY rad tr m' vres HC Hlx Hly Hlz Hlo Hlr Hfun.
  inv Hfun.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [SC.f_find_wall_collisions_from_list fn_vars] in Ha; inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps SC.f_find_wall_collisions_from_list fn_params] in Hb; inv Hb end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [fn_body SC.f_find_wall_collisions_from_list] in Hx end.
  (* radius, x, y + offsetY, z, numCols = 0, if (radius > 200) *)
  step_seq_set_id SC._radius.
  step_seq_set_id SC._x.
  step_seq_pair; [| kill_non_normal_set].
  step_seq_set_id SC._t'45.
  step_seq_set_id SC._t'46.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._y _) _ _ _ _ |- _ => inv Hs end.
  step_seq_set_id SC._z.
  step_seq_set_id SC._numCols.
  step_seq_pair; [| match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ =>
    inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else Sskip) _ _ _ _ |- _ =>
      destruct b; [inv Hb; contradiction | inv Hb; contradiction] end end].
  assert (Htail : forall le1 m0 body t0 le0 m0' out0,
    le1 ! SC._surfaceNode = Some Vnullptr ->
    le1 ! SC._numCols = Some (Vint (Int.repr 0)) ->
    exec_stmt function_entry2 ge empty_env le1 m0
      (Ssequence
        (Swhile
          (Ebinop One
            (Etempvar SC._surfaceNode (tptr (Tstruct SC._SurfaceNode noattr)))
            (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
          body)
        (Sreturn (Some (Etempvar SC._numCols tint))))
      t0 le0 m0' out0 ->
    t0 = E0 /\ m0' = m0 /\ out0 = Out_return (Some (Vint Int.zero, tint))).
  { intros le_w m_w body_w t_w le_w' m_w' out_w Hsn1 Hnc1 Hseq.
    inv Hseq.
    - match goal with Hw : exec_stmt _ _ _ _ _ (Swhile _ _) _ _ _ Out_normal |- _ =>
        destruct (exec_wall_while_null _ _ _ _ _ _ _ _ _ Hsn1 Hw) as (-> & -> & -> & _) end.
      match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr; inv_eexpr end.
      rewrite Hnc1 in *; clean_some.
      repeat split; reflexivity.
    - match goal with Hw : exec_stmt _ _ _ _ _ (Swhile _ _) _ _ _ _ |- _ =>
        destruct (exec_wall_while_null _ _ _ _ _ _ _ _ _ Hsn1 Hw) as (_ & _ & _ & Hbad); contradiction end. }
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ Out_normal |- _ =>
    inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else Sskip) _ _ _ Out_normal |- _ =>
      destruct b; inv Hb end end.
  - match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Swhile _ _) (Sreturn _)) _ _ _ _ |- _ =>
      apply Htail in Hs;
      [ destruct Hs as (-> & -> & ->)
      | repeat (rewrite PTree.gso by discriminate); apply PTree.gss
      | repeat (rewrite PTree.gso by discriminate); apply PTree.gss ] end.
    match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf end.
    match goal with Ho : outcome_result_value _ _ _ _ |- _ =>
      cbn [outcome_result_value fn_return SC.f_find_wall_collisions_from_list] in Ho;
      destruct Ho as [_ Hc]; cbn [Cop.sem_cast Cop.classify_cast tint] in Hc; inv Hc end.
    repeat split; reflexivity.
  - match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Swhile _ _) (Sreturn _)) _ _ _ _ |- _ =>
      apply Htail in Hs;
      [ destruct Hs as (-> & -> & ->)
      | repeat (rewrite PTree.gso by discriminate); apply PTree.gss
      | repeat (rewrite PTree.gso by discriminate); apply PTree.gss ] end.
    match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf end.
    match goal with Ho : outcome_result_value _ _ _ _ |- _ =>
      cbn [outcome_result_value fn_return SC.f_find_wall_collisions_from_list] in Ho;
      destruct Ho as [_ Hc]; cbn [Cop.sem_cast Cop.classify_cast tint] in Hc; inv Hc end.
    repeat split; reflexivity.
Qed.

(** Helper: prove `Sifthenelse (edge_expr > 0.0f) Scontinue Sskip` exits `Out_normal`
    without changing `le` or `m`, when `Float32.cmp Cgt (wall_edge_f32 ...) Float32.zero = false`.
    Handles BOTH `Z_PROJ` (`Etempvar SC._px tfloat`) and `X_PROJ` (`Eunop Oneg (Etempvar SC._pz tfloat) tfloat`). *)
Lemma exec_wall_edge_gt_pass : forall ge e le m (is_xproj : bool) p y wa ya wb yb id_ya id_wa id_yb id_wb t le' m' out,
  (if is_xproj then le ! SC._pz = Some (Vsingle p) else le ! SC._px = Some (Vsingle p)) ->
  le ! SC._y = Some (Vsingle y) ->
  le ! id_ya = Some (Vsingle ya) ->
  le ! id_wa = Some (Vsingle wa) ->
  le ! id_yb = Some (Vsingle yb) ->
  le ! id_wb = Some (Vsingle wb) ->
  Float32.cmp Cgt (wall_edge_f32 (if is_xproj then Float32.neg p else p) y wa ya wb yb) Float32.zero = false ->
  exec_stmt function_entry2 ge e le m
    (Sifthenelse
      (Ebinop Ogt
        (Ebinop Osub
          (Ebinop Omul
            (Ebinop Osub (Etempvar id_ya tfloat) (Etempvar SC._y tfloat) tfloat)
            (Ebinop Osub (Etempvar id_wb tfloat) (Etempvar id_wa tfloat) tfloat) tfloat)
          (Ebinop Omul
            (Ebinop Osub (Etempvar id_wa tfloat)
              (if is_xproj then Eunop Oneg (Etempvar SC._pz tfloat) tfloat else Etempvar SC._px tfloat) tfloat)
            (Ebinop Osub (Etempvar id_yb tfloat) (Etempvar id_ya tfloat) tfloat) tfloat)
          tfloat)
        (Econst_single (Float32.of_bits (Int.repr 0)) tfloat) tint)
      Scontinue Sskip)
    t le' m' out ->
  t = E0 /\ le' = le /\ m' = m /\ out = Out_normal.
Proof.
  intros ge e le m is_xproj p y wa ya wb yb id_ya id_wa id_yb id_wb t le' m' out
         Hp Hy Hya Hwa Hyb Hwb Hcmp Hexec.
  destruct is_xproj;
  inv Hexec; inv_eexpr;
  rewrite Hp, Hy, Hya, Hwa, Hyb, Hwb in *; clean_some; cbn [typeof] in *;
  repeat match goal with
  | H : Cop.sem_unary_operation Oneg _ tfloat _ = Some _ |- _ =>
      destruct (sem_neg_f32 _ _ _ H) as (? & ? & ?); clear H; subst
  | H : Cop.sem_binary_operation _ Osub _ tfloat _ tfloat _ = Some _ |- _ =>
      destruct (sem_sub_f32 _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
  | H : Cop.sem_binary_operation _ Omul _ tfloat _ tfloat _ = Some _ |- _ =>
      destruct (nc_sem_mul_f32 _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
  | H : Cop.sem_binary_operation _ Ogt _ tfloat _ tfloat _ = Some _ |- _ =>
      destruct (sem_cmp_f32 _ Ogt Cgt _ _ _ _ (or_intror (or_intror (conj eq_refl eq_refl))) H)
        as (? & ? & ? & ? & ?); clear H; subst
  | H : Vsingle _ = Vsingle _ |- _ => inv H
  end;
  unfold wall_edge_f32 in Hcmp;
  change (Float32.of_bits (Int.repr 0)) with Float32.zero in *;
  rewrite Hcmp in *;
  match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
    pose proof (bool_val_of_bool_tint false _ _ Hbv) as -> end;
  match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end;
  repeat split.
Qed.

Ltac kill_non_normal_wall :=
  match goal with
  | H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ ?o, Hne : ?o <> Out_normal |- _ =>
      inv H; contradiction
  | H : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ ?o, Hne : ?o <> Out_normal |- _ =>
      inv H; contradiction
  | H : exec_stmt _ _ _ _ _ Sskip _ _ _ ?o, Hne : ?o <> Out_normal |- _ =>
      inv H; contradiction
  | H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ ?o, Hne : ?o <> Out_normal |- _ =>
      inv H; kill_non_normal_wall
  | H : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ ?o, Hne : ?o <> Out_normal |- _ =>
      inv H;
      match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
        destruct b; kill_non_normal_wall end
  end.

Lemma nc_sem_lt_short_int : forall cenv a b m v,
  Cop.sem_binary_operation cenv Olt (Vint a) tshort (Vint b) tint m = Some v ->
  v = Val.of_bool (Int.lt a b).
Proof.
  intros cenv a b m v H.
  unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.sem_binarith, Cop.sem_cast,
         Cop.classify_cmp, Cop.classify_binarith, Cop.binarith_type, Cop.classify_cast,
         Cop.cast_int_int, typeconv, tshort, tint in H.
  destruct Archi.ptr64; cbn in H; inv H; reflexivity.
Qed.

Lemma nc_sem_add_int_int : forall cenv a b m v,
  Cop.sem_binary_operation cenv Oadd (Vint a) tint (Vint b) tint m = Some v ->
  v = Vint (Int.add a b).
Proof.
  intros cenv a b m v H.
  unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_binarith, Cop.sem_cast,
         Cop.classify_add, Cop.classify_binarith, Cop.binarith_type, Cop.classify_cast,
         Cop.cast_int_int, typeconv, tint in H.
  destruct Archi.ptr64; cbn in H; inv H; reflexivity.
Qed.

Lemma nc_sem_add_short_int : forall cenv a b m v,
  Cop.sem_binary_operation cenv Oadd (Vint a) tshort (Vint b) tint m = Some v ->
  v = Vint (Int.add a b).
Proof.
  intros cenv a b m v H.
  unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_binarith, Cop.sem_cast,
         Cop.classify_add, Cop.classify_binarith, Cop.binarith_type, Cop.classify_cast,
         Cop.cast_int_int, typeconv, tshort, tint in H.
  destruct Archi.ptr64; cbn in H; inv H; reflexivity.
Qed.

Lemma nc_sem_add_array_short : forall cenv t n b ofs i m,
  Cop.sem_binary_operation cenv Oadd (Vptr b ofs) (tarray t n) (Vint i) tshort m =
  Some (Vptr b (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr (sizeof cenv t)) (Ptrofs.of_ints i)))).
Proof.
  intros. unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_add_ptr_int.
  cbn [Cop.classify_add Archi.ptr64 tshort]. reflexivity.
Qed.

Lemma nc_bool_val_short_zero : forall m b,
  Cop.bool_val (Vint Int.zero) tshort m = Some b -> b = false.
Proof.
  intros m b H. unfold Cop.bool_val in H. cbn [Cop.classify_bool tshort] in H.
  rewrite Int.eq_true in H. inv H. reflexivity.
Qed.

Lemma nc_sem_cast_false_tbool : forall m v,
  Cop.sem_cast (Val.of_bool false) tint tbool m = Some v ->
  v = Vint Int.zero.
Proof.
  intros m v H.
  unfold Cop.sem_cast, Cop.classify_cast, tint, tbool, Val.of_bool, Vfalse in H.
  cbn in H. rewrite Int.eq_true in H. inv H. reflexivity.
Qed.

Lemma nc_sem_shl_int : forall cenv a b m v,
  Cop.sem_binary_operation cenv Oshl (Vint a) tint (Vint b) tint m = Some v ->
  Int.ltu b Int.iwordsize = true ->
  v = Vint (Int.shl a b).
Proof.
  intros cenv a b m v H Hlt.
  unfold Cop.sem_binary_operation, Cop.sem_shl, Cop.sem_shift, Cop.classify_shift, tint in H.
  cbn in H. rewrite Hlt in H. inv H. reflexivity.
Qed.

Lemma nc_sem_and_schar_int : forall cenv a b m v,
  Cop.sem_binary_operation cenv Oand (Vint a) tschar (Vint b) tint m = Some v ->
  v = Vint (Int.and a b).
Proof.
  intros cenv a b m v H.
  unfold Cop.sem_binary_operation, Cop.sem_and, Cop.sem_binarith, Cop.sem_cast,
         Cop.classify_binarith, Cop.binarith_type, Cop.classify_cast,
         Cop.cast_int_int, typeconv, tschar, tint in H.
  destruct Archi.ptr64; cbn in H; inv H; reflexivity.
Qed.

Lemma nc_sem_neg_tshort : forall a m v,
  Cop.sem_unary_operation Oneg (Vint a) tshort m = Some v ->
  v = Vint (Int.neg a).
Proof.
  intros a m v H.
  unfold Cop.sem_unary_operation, Cop.sem_neg, Cop.classify_neg, tshort in H.
  cbn in H. inv H. reflexivity.
Qed.

Lemma nc_sem_ne_ptr_null : forall cenv b o t1 m v,
  Cop.sem_binary_operation cenv One (Vptr b o) (tptr t1) (Vint (Int.repr 0)) (tptr tvoid) m = Some v ->
  v = Val.of_bool true.
Proof.
  intros cenv b o t1 m v H.
  unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.cmp_ptr, Val.cmpu_bool,
         Cop.classify_cmp, typeconv, tptr, tvoid in H.
  cbn [Archi.ptr64 Val.cmpu_bool Int.eq] in H.
  change (Int.eq (Int.repr 0) Int.zero) with true in H.
  cbn in H.
  destruct (Mem.valid_pointer m b (Ptrofs.unsigned o) || Mem.valid_pointer m b (Ptrofs.unsigned o - 1));
    cbn in H; inv H; reflexivity.
Qed.

Lemma nc_sem_eq_short_int : forall cenv a b m v,
  Cop.sem_binary_operation cenv Oeq (Vint a) tshort (Vint b) tint m = Some v ->
  v = Val.of_bool (Int.eq a b).
Proof.
  intros cenv a b m v H.
  unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.sem_binarith, Cop.sem_cast,
         Cop.classify_cmp, Cop.classify_binarith, Cop.binarith_type, Cop.classify_cast,
         Cop.cast_int_int, typeconv, tshort, tint in H.
  destruct Archi.ptr64; cbn in H; inv H; reflexivity.
Qed.

(** Helper: `t'12 = gCheckingSurfaceCollisionsForCamera; if (t'12) ... else ...`
    when `gCheckingSurfaceCollisionsForCamera = 0` and `surf->type = 0` (`<> 114, <> 123`),
    exits `Out_normal` with `m' = m` and preserves all non-temp variables! *)
Lemma exec_wall_cam_and_type_pass : forall ge m b_cam bs os le t le' m' out,
  cenv_has_sc ge ->
  Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
  Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
  le ! SC._surf = Some (Vptr bs os) ->
  Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 0))) = Some (Vint Int.zero) ->
  exec_stmt function_entry2 ge empty_env le m
    (match fn_body SC.f_find_wall_collisions_from_list with
     | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _
         (Ssequence (Sloop (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _
           (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence s_cam _)))))))))) _) _)))))) => s_cam
     | _ => Sskip end)
    t le' m' out ->
  t = E0 /\ m' = m /\ out = Out_normal /\
  (forall id, id <> SC._t'12 -> id <> SC._t'22 -> id <> SC._t'13 -> le' ! id = le ! id).
Proof.
  intros ge m b_cam bs os le t le' m' out HC Hcam Hcam0 Hsurf Hty0 Hexec.
  cbn [fn_body SC.f_find_wall_collisions_from_list Swhile] in Hexec.
  step_seq_set_id SC._t'12.
  inv_global_ptr. rewrite Hcam in *. clean_some.
  cbn [Mem.loadv] in Hcam0. rewrite Hcam0 in *. clean_some.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'12 _) _ _) _ _ _ _ |- _ =>
    inv Hi end.
  inv_eexpr. rewrite PTree.gss in *. clean_some.
  match goal with Hbv : Cop.bool_val (Vint Int.zero) _ _ = Some _ |- _ =>
    cbn [typeof] in Hbv; apply nc_bool_val_short_zero in Hbv; subst end.
  (* else branch: type != 114, type != 123 *)
  assert (Hty114_step : forall le0 m0 t0 le0' m0' out0,
    le0 ! SC._surf = Some (Vptr bs os) ->
    Mem.loadv Mint16signed m0 (Vptr bs (Ptrofs.add os (Ptrofs.repr 0))) = Some (Vint Int.zero) ->
    exec_stmt function_entry2 ge empty_env le0 m0
      (Ssequence
        (Sset SC._t'22
          (Efield
            (Ederef (Etempvar SC._surf (tptr (Tstruct SC._Surface noattr)))
              (Tstruct SC._Surface noattr)) SC._type tshort))
        (Sifthenelse
          (Ebinop Oeq (Etempvar SC._t'22 tshort) (Econst_int (Int.repr 114) tint) tint)
          Scontinue Sskip))
      t0 le0' m0' out0 ->
    t0 = E0 /\ le0' = PTree.set SC._t'22 (Vint Int.zero) le0 /\ m0' = m0 /\ out0 = Out_normal).
  { intros le0 m0 t0 le0' m0' out0 Hsf0 Hty_m0 Hs0.
    step_seq_set_id SC._t'22.
    match goal with He : eval_expr _ _ _ _ (Efield _ SC._type tshort) _ |- _ =>
      pose proof (eval_struct_field_load _ _ _ _ SC._surf SC._Surface SC._type tshort Mint16signed bs os 0 _
                    (fo_sf_type ge HC) eq_refl Hsf0 He) as Hld;
      rewrite Hty_m0 in Hld; inv Hld end.
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ _ |- _ =>
      inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some; cbn [typeof] in *;
      match goal with Hb : Cop.sem_binary_operation _ Oeq _ tshort _ tint _ = Some _ |- _ =>
        apply nc_sem_eq_short_int in Hb; subst end;
      match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
        pose proof (bool_val_of_bool_tint false _ _ Hbv) as -> end;
      match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end.
    repeat split; reflexivity. }
  step_seq_pair.
  - match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'22 _) _) _ _ _ Out_normal |- _ =>
      eapply Hty114_step in Hs;
      [ destruct Hs as (Ht1 & Hle1 & Hm1 & _); subst
      | rewrite PTree.gso by discriminate; exact Hsurf
      | exact Hty0 ] end.
    step_seq_set_id SC._t'13.
    match goal with He : eval_expr _ _ _ _ (Efield _ SC._type tshort) _ |- _ =>
      eapply eval_struct_field_load in He;
      [ cbn [Mem.loadv] in He; rewrite Hty0 in He; inv He
      | exact (fo_sf_type ge HC)
      | exact eq_refl
      | repeat (rewrite PTree.gso by discriminate); exact Hsurf ] end.
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ =>
      inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some; cbn [typeof] in *;
      match goal with Hb : Cop.sem_binary_operation _ Oeq _ tshort _ tint _ = Some _ |- _ =>
        apply nc_sem_eq_short_int in Hb; subst end;
      match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
        pose proof (bool_val_of_bool_tint false _ _ Hbv) as -> end;
      match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end.
    split; [reflexivity | split; [reflexivity | split; [reflexivity |]]].
    intros id Hn1 Hn2 Hn3. repeat (rewrite PTree.gso by congruence). reflexivity.
  - match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'22 _) _) _ _ _ _ |- _ =>
      eapply Hty114_step in Hs;
      [ destruct Hs as (_ & _ & _ & Hbad); contradiction
      | rewrite PTree.gso by discriminate; exact Hsurf
      | exact Hty0 ] end.
Qed.

Lemma nc_ptrofs_add_small : forall od k,
  Ptrofs.unsigned od + 40 <= Ptrofs.max_unsigned -> 0 <= k <= 40 ->
  Ptrofs.unsigned (Ptrofs.add od (Ptrofs.repr k)) = Ptrofs.unsigned od + k.
Proof.
  intros od k Hmax Hk.
  pose proof (Ptrofs.unsigned_range od) as Hrng.
  unfold Ptrofs.add.
  rewrite (Ptrofs.unsigned_repr k) by (change Ptrofs.max_unsigned with 4294967295; lia).
  rewrite Ptrofs.unsigned_repr by lia. reflexivity.
Qed.

(** Helper: exact `ClightBigstep` pushout + `walls[numWalls++] = surf` + `numCols++`
    suffix of `SC.f_find_wall_collisions_from_list`! *)
Lemma exec_wall_pushout_suffix :
  forall ge m b_data o_data bs os x z rad off nx nz nw nc le t le' m' out,
    cenv_has_sc ge ->
    b_data <> bs ->
    Ptrofs.unsigned o_data + 40 <= Ptrofs.max_unsigned ->
    0 <= nw < 4 ->
    le ! SC._data = Some (Vptr b_data o_data) ->
    le ! SC._surf = Some (Vptr bs os) ->
    le ! SC._radius = Some (Vsingle rad) ->
    le ! SC._offset = Some (Vsingle off) ->
    le ! SC._numCols = Some (Vint (Int.repr nc)) ->
    Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 0))) = Some (Vsingle x) ->
    Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 8))) = Some (Vsingle z) ->
    Mem.loadv Mint16signed m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 22))) = Some (Vint (Int.repr nw)) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) ->
    Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) ->
    exec_stmt function_entry2 ge empty_env le m
      (match fn_body SC.f_find_wall_collisions_from_list with
       | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _
           (Ssequence (Sloop (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _
             (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ s_push)))))))))) _) _)))))) => s_push
       | _ => Sskip end)
      t le' m' out ->
    t = E0 /\ out = Out_normal /\
    le' ! SC._numCols = Some (Vint (Int.add (Int.repr nc) (Int.repr 1))) /\
    le' ! SC._surfaceNode = le ! SC._surfaceNode /\
    Mem.unchanged_on (fun b _ => b <> b_data) m m' /\
    Mem.loadv Mfloat32 m' (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 0))) = Some (Vsingle (wall_pushout_x_f32 x nx rad off)) /\
    Mem.loadv Mfloat32 m' (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 8))) = Some (Vsingle (wall_pushout_z_f32 z nz rad off)) /\
    Mem.loadv Mint16signed m' (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 22))) = Some (Vint (Int.repr (nw + 1))) /\
    Mem.loadv Mint32 m' (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr (24 + 4 * nw)))) = Some (Vptr bs os).
Proof.
  intros ge m b_data o_data bs os x z rad off nx nz nw nc le t le' m' out
         HC Hne_ds Hod_max Hnw Hdata Hsurf Hrad Hoff Hnc Hlx Hlz Hlnw Hnx Hnz Hexec.
  cbn [fn_body SC.f_find_wall_collisions_from_list Swhile] in Hexec.
  (* 1. data->x += surf->normal.x * (radius - offset) *)
  step_seq_pair; [| kill_non_normal_wall].
  step_seq_set_id SC._t'10.
  match goal with He : eval_expr _ _ _ _ (Efield _ SC._x tfloat) _ |- _ =>
    eapply eval_struct_field_load in He;
    [| exact (fo_wcd_x ge HC) | exact eq_refl | exact Hdata ];
    rewrite Hlx in He; inv He end.
  step_seq_set_id SC._t'11.
  match goal with He : eval_expr _ _ _ _ (Efield (Efield _ SC._normal _) SC._x tfloat) _ |- _ =>
    eapply eval_surf_normal_comp in He;
    [| exact HC | exact (fo_vec3f_x ge HC) | rewrite PTree.gso by discriminate; exact Hsurf ];
    destruct He as (bs1 & os1 & E1 & Hld1); injection E1 as E1a E1b;
    rewrite <- E1a, <- E1b in Hld1; clear E1a E1b; change (28 + 0) with 28 in Hld1; rewrite Hnx in Hld1; inv Hld1 end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ SC._x tfloat) _) _ _ _ Out_normal |- _ =>
    inv Ha; inv_eexpr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ SC._x tfloat) _ _ _ |- _ =>
    eapply eval_struct_field_lvalue in Hl;
    [| exact (fo_wcd_x ge HC) | repeat (rewrite PTree.gso by discriminate); exact Hdata ];
    destruct Hl as (-> & -> & ->) end.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by discriminate)).
  rewrite Hrad, Hoff in *. clean_some. cbn [typeof] in *.
  repeat match goal with
  | H : Cop.sem_binary_operation _ Osub _ tfloat _ tfloat _ = Some _ |- _ =>
      destruct (sem_sub_f32 _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
  | H : Cop.sem_binary_operation _ Omul _ tfloat _ tfloat _ = Some _ |- _ =>
      destruct (nc_sem_mul_f32 _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
  | H : Cop.sem_binary_operation _ Oadd _ tfloat _ tfloat _ = Some _ |- _ =>
      destruct (sem_add_f32 _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
  | H : Vsingle _ = Vsingle _ |- _ => inv H
  end.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => rewrite nc_sem_cast_tfloat_tfloat in Hc; inv Hc end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Has end;
    cbn [typeof tfloat access_mode] in *; try discriminate.
  match goal with E : By_value _ = By_value _ |- _ => inv E end.
  match goal with Hst : Mem.storev Mfloat32 ?m0 _ _ = Some ?m1 |- _ =>
    rename Hst into Hst_x; rename m0 into m0_in; rename m1 into m1_x end.
  cbn [Mem.storev] in Hst_x.
  assert (Hunc_x : Mem.unchanged_on (fun b _ => b <> b_data) m0_in m1_x)
    by (eapply Mem.store_unchanged_on; [exact Hst_x | intros i _ Hne; exact (Hne eq_refl)]).
  assert (Hlz1 : Mem.loadv Mfloat32 m1_x (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 8))) = Some (Vsingle z)).
  { cbn [Mem.loadv] in *.
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_x); [exact Hlz |].
    right; cbn [size_chunk]; rewrite !nc_ptrofs_add_small by lia; lia. }
  assert (Hnz1 : Mem.loadv Mfloat32 m1_x (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz)).
  { cbn [Mem.loadv] in *. rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_x); [exact Hnz | left; congruence]. }
  assert (Hlnw1 : Mem.loadv Mint16signed m1_x (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 22))) = Some (Vint (Int.repr nw))).
  { cbn [Mem.loadv] in *.
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_x); [exact Hlnw |].
    right; cbn [size_chunk]; rewrite !nc_ptrofs_add_small by lia; lia. }
  (* 2. data->z += surf->normal.z * (radius - offset) *)
  step_seq_pair; [| kill_non_normal_wall].
  step_seq_set_id SC._t'8.
  match goal with He : eval_expr _ _ _ _ (Efield _ SC._z tfloat) _ |- _ =>
    eapply eval_struct_field_load in He;
    [| exact (fo_wcd_z ge HC) | exact eq_refl | repeat (rewrite PTree.gso by discriminate); exact Hdata ];
    rewrite Hlz1 in He; inv He end.
  step_seq_set_id SC._t'9.
  match goal with He : eval_expr _ _ _ _ (Efield (Efield _ SC._normal _) SC._z tfloat) _ |- _ =>
    rename He into He_nz end.
  eapply eval_surf_normal_comp in He_nz;
    [| exact HC | exact (fo_vec3f_z ge HC) | repeat (rewrite PTree.gso by discriminate); exact Hsurf ].
  destruct He_nz as (bs2 & os2 & E2 & Hld2); injection E2 as E2a E2b;
    rewrite <- E2a, <- E2b in Hld2; clear E2a E2b; change (28 + 8) with 36 in Hld2; rewrite Hnz1 in Hld2; inv Hld2.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ SC._z tfloat) _) _ _ _ Out_normal |- _ =>
    inv Ha; inv_eexpr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ SC._z tfloat) _ _ _ |- _ =>
    eapply eval_struct_field_lvalue in Hl;
    [| exact (fo_wcd_z ge HC) | repeat (rewrite PTree.gso by discriminate); exact Hdata ];
    destruct Hl as (-> & -> & ->) end.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by discriminate)).
  rewrite Hrad, Hoff in *. clean_some. cbn [typeof] in *.
  repeat match goal with
  | H : Cop.sem_binary_operation _ Osub _ tfloat _ tfloat _ = Some _ |- _ =>
      destruct (sem_sub_f32 _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
  | H : Cop.sem_binary_operation _ Omul _ tfloat _ tfloat _ = Some _ |- _ =>
      destruct (nc_sem_mul_f32 _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
  | H : Cop.sem_binary_operation _ Oadd _ tfloat _ tfloat _ = Some _ |- _ =>
      destruct (sem_add_f32 _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
  | H : Vsingle _ = Vsingle _ |- _ => inv H
  end.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => rewrite nc_sem_cast_tfloat_tfloat in Hc; inv Hc end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Has end;
    cbn [typeof tfloat access_mode] in *; try discriminate.
  match goal with E : By_value _ = By_value _ |- _ => inv E end.
  match goal with Hst : Mem.storev Mfloat32 ?ma _ _ = Some ?mb |- _ =>
    rename Hst into Hst_z; rename ma into m1_z_in; rename mb into m2_z end.
  cbn [Mem.storev] in Hst_z.
  assert (Hunc_z : Mem.unchanged_on (fun b _ => b <> b_data) m1_z_in m2_z)
    by (eapply Mem.store_unchanged_on; [exact Hst_z | intros i _ Hne; exact (Hne eq_refl)]).
  assert (Hlnw2 : Mem.loadv Mint16signed m2_z (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 22))) = Some (Vint (Int.repr nw))).
  { cbn [Mem.loadv] in *.
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_z); [exact Hlnw1 |].
    right; cbn [size_chunk]; rewrite !nc_ptrofs_add_small by lia; lia. }
  (* 3. if (data->numWalls < 4) data->walls[data->numWalls++] = surf; *)
  step_seq_pair; [| kill_non_normal_wall].
  step_seq_set_id SC._t'7.
  match goal with He : eval_expr _ _ _ _ (Efield _ SC._numWalls tshort) _ |- _ =>
    eapply eval_struct_field_load in He;
    [| exact (fo_wcd_numWalls ge HC) | exact eq_refl | repeat (rewrite PTree.gso by discriminate); exact Hdata ];
    rewrite Hlnw2 in He; inv He end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Olt _ _ _) _ Sskip) _ _ _ Out_normal |- _ =>
    inv Hi; inv_eexpr end.
  rewrite PTree.gss in *. clean_some. cbn [typeof] in *.
  match goal with Hc : Cop.sem_binary_operation _ Olt _ tshort _ tint _ = Some _ |- _ =>
    apply nc_sem_lt_short_int in Hc; subst end.
  assert (Hnw_lt4 : Int.lt (Int.repr nw) (Int.repr 4) = true).
  { unfold Int.lt.
    rewrite (Int.signed_repr nw), (Int.signed_repr 4) by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    destruct (zlt nw 4); [reflexivity | lia]. }
  rewrite Hnw_lt4 in *.
  match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
    pose proof (bool_val_of_bool_tint true _ _ Hbv) as -> end.
  (* Inside then-branch: t'6 = data->numWalls; data->numWalls = t'6 + 1; data->walls[t'6] = surf *)
  step_seq_pair; [| kill_non_normal_wall].
  step_seq_set_id SC._t'6.
  match goal with He : eval_expr _ _ _ _ (Efield _ SC._numWalls tshort) _ |- _ =>
    eapply eval_struct_field_load in He;
    [| exact (fo_wcd_numWalls ge HC) | exact eq_refl | repeat (rewrite PTree.gso by discriminate); exact Hdata ];
    rewrite Hlnw2 in He; inv He end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ SC._numWalls tshort) _) _ _ _ Out_normal |- _ =>
    inv Ha; inv_eexpr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ SC._numWalls tshort) _ _ _ |- _ =>
    eapply eval_struct_field_lvalue in Hl;
    [| exact (fo_wcd_numWalls ge HC) | repeat (rewrite PTree.gso by discriminate); exact Hdata ];
    destruct Hl as (-> & -> & ->) end.
  rewrite PTree.gss in *. clean_some. cbn [typeof] in *.
  match goal with Hb : Cop.sem_binary_operation _ Oadd _ tshort _ tint _ = Some _ |- _ =>
    apply nc_sem_add_short_int in Hb; subst end.
  match goal with Hc : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
    cbn [typeof Cop.sem_cast Cop.classify_cast tint tshort] in Hc; inv Hc end.
  assert (Hnw1_eq : Int.sign_ext 16 (Int.add (Int.repr nw) (Int.repr 1)) = Int.repr (nw + 1)).
  { rewrite Int.add_signed.
    rewrite (Int.signed_repr nw), (Int.signed_repr 1) by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    apply sign_ext_16_small. lia. }
  rewrite Hnw1_eq in *.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Has end;
    cbn [typeof tshort access_mode] in *; try discriminate.
  match goal with E : By_value _ = By_value _ |- _ => inv E end.
  match goal with Hst : Mem.storev Mint16signed ?ma _ _ = Some ?mb |- _ =>
    rename Hst into Hst_nw; rename ma into m2_nw_in; rename mb into m3_nw end.
  cbn [Mem.storev] in Hst_nw.
  assert (Hunc_nw : Mem.unchanged_on (fun b _ => b <> b_data) m2_nw_in m3_nw)
    by (eapply Mem.store_unchanged_on; [exact Hst_nw | intros i _ Hne; exact (Hne eq_refl)]).
  (* data->walls[t'6] = surf *)
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef _ _) _) _ _ _ Out_normal |- _ =>
    inv Ha; inv_eexpr end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv Hb; [| inv H] end.
  match goal with Hf : eval_expr _ _ _ _ (Efield _ SC._walls _) _ |- _ =>
    inv Hf;
    match goal with Hlf : eval_lvalue _ _ _ _ (Efield _ SC._walls _) _ _ _ |- _ =>
      eapply eval_struct_field_lvalue in Hlf;
      [| exact (fo_wcd_walls ge HC) | repeat (rewrite PTree.gso by discriminate); exact Hdata ];
      destruct Hlf as (-> & -> & ->) end;
    repeat match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate end end.
  inv_eexpr.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by discriminate)).
  rewrite Hsurf in *. clean_some.
  match goal with Hsb : Cop.sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hsb; rewrite nc_sem_add_array_short in Hsb; cbn [sizeof tptr Archi.ptr64] in Hsb;
    injection Hsb as Hsb1 Hsb2; rewrite <- Hsb1, <- Hsb2 in *; clear Hsb1 Hsb2 end.
  rewrite nc_ptrofs_walls_ofs in * by exact Hnw.
  match goal with Hc : Cop.sem_cast (Vptr bs os) _ _ _ = Some _ |- _ =>
    apply cast_ptr_same in Hc; subst end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Has end;
    cbn [typeof tptr access_mode Mptr Archi.ptr64] in *; try discriminate.
  match goal with E : By_value _ = By_value _ |- _ => inv E end.
  match goal with Hst : Mem.storev Mint32 ?ma _ _ = Some ?mb |- _ =>
    rename Hst into Hst_w; rename ma into m3_w_in; rename mb into m4_w end.
  cbn [Mem.storev] in Hst_w.
  assert (Hunc_w : Mem.unchanged_on (fun b _ => b <> b_data) m3_w_in m4_w)
    by (eapply Mem.store_unchanged_on; [exact Hst_w | intros i _ Hne; exact (Hne eq_refl)]).
  (* 4. numCols = numCols + 1 *)
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._numCols _) _ _ _ _ |- _ => inv Hs; inv_eexpr end.
  repeat (rewrite PTree.gso in * by discriminate); rewrite Hnc in *; clean_some.
  match goal with Hb : Cop.sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hb; apply nc_sem_add_int_int in Hb; subst end.
  split; [reflexivity | split; [reflexivity | split; [rewrite PTree.gss; reflexivity | split]]].
  - repeat (rewrite PTree.gso by discriminate). reflexivity.
  - split; [| split; [| split; [| split]]].
    + eapply Mem.unchanged_on_trans; [exact Hunc_x |].
      eapply Mem.unchanged_on_trans; [exact Hunc_z |].
      eapply Mem.unchanged_on_trans; [exact Hunc_nw | exact Hunc_w].
    + cbn [Mem.loadv].
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_w) by (right; cbn [size_chunk]; rewrite !nc_ptrofs_add_small by lia; lia).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_nw) by (right; cbn [size_chunk]; rewrite !nc_ptrofs_add_small by lia; lia).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_z) by (right; cbn [size_chunk]; rewrite !nc_ptrofs_add_small by lia; lia).
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_x). unfold wall_pushout_x_f32. reflexivity.
    + cbn [Mem.loadv].
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_w) by (right; cbn [size_chunk]; rewrite !nc_ptrofs_add_small by lia; lia).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_nw) by (right; cbn [size_chunk]; rewrite !nc_ptrofs_add_small by lia; lia).
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_z). unfold wall_pushout_z_f32. reflexivity.
    + cbn [Mem.loadv].
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_w) by (right; cbn [size_chunk]; rewrite !nc_ptrofs_add_small by lia; lia).
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_nw).
      cbn [Val.load_result]. f_equal. f_equal.
      apply sign_ext_16_small. lia.
    + cbn [Mem.loadv]. rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_w). reflexivity.
Qed.

(** **FULL `ClightBigstep.eval_funcall` ON `SC.f_find_wall_collisions_from_list`**:
    Proves that for ANY wall triangle `t` (`t_type t = 0`, either `Z_PROJ` with
    `flags = 0, nz > 0` or `X_PROJ` with `flags = 8, nx > 0`) on a singleton
    wall list `sn = Vptr b_nd o_nd` with `radius = 50.0f`, `lowerY <= y_eff <= upperY`,
    `-50.0f <= offset <= 50.0f`, and all 3 binary32 edge checks passing:
    `SC.f_find_wall_collisions_from_list` MUST detect the wall (`vres = Vint Int.one`),
    write `data->x = wall_pushout_x_f32 x nx (f32_z 50) offset`,
    `data->z = wall_pushout_z_f32 z nz (f32_z 50) offset`, increment `numWalls`,
    record `surf` in `data->walls[nw]`, and leave all blocks `<> b_data` unchanged! *)
Theorem op_find_wall_collisions_from_list_singleton_hit :
  forall ge m b_cam b_nd o_nd b_sf o_sf b_data o_data
         (is_xproj : bool) (t : tri) x y z offY nx ny nz oo nw tr m' vres,
    cenv_has_sc ge ->
    b_data <> b_sf ->
    Ptrofs.unsigned o_data + 40 <= Ptrofs.max_unsigned ->
    0 <= nw < 4 ->
    t_type t = 0 ->
    Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
    Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
    Mem.loadv Mint32 m (Vptr b_nd (Ptrofs.add o_nd (Ptrofs.repr 0))) = Some Vnullptr ->
    Mem.loadv Mint32 m (Vptr b_nd (Ptrofs.add o_nd (Ptrofs.repr 4))) = Some (Vptr b_sf o_sf) ->
    wall_surf_in_mem m b_sf o_sf t (if is_xproj then 8 else 0) nx ny nz oo ->
    Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 0)))  = Some (Vsingle x) ->
    Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 4)))  = Some (Vsingle y) ->
    Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 8)))  = Some (Vsingle z) ->
    Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 12))) = Some (Vsingle offY) ->
    Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 16))) = Some (Vsingle (f32_z 50)) ->
    Mem.loadv Mint16signed m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 22))) = Some (Vint (Int.repr nw)) ->
    let y_eff := Float32.add y offY in
    let off := wall_offset_f32 x y_eff z nx ny nz oo in
    Float32.cmp Clt y_eff (Float32.of_int (Int.repr (tri_min_y t))) = false ->
    Float32.cmp Cgt y_eff (Float32.of_int (Int.repr (tri_max_y t))) = false ->
    Float32.cmp Clt off (Float32.neg (f32_z 50)) = false ->
    Float32.cmp Cgt off (f32_z 50) = false ->
    (if is_xproj
     then Float32.cmp Cgt nx Float32.zero = true /\ wall_xproj_pos_edges_f32 z y_eff t
     else Float32.cmp Cgt nz Float32.zero = true /\ wall_zproj_pos_edges_f32 x y_eff t) ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_wall_collisions_from_list)
      [Vptr b_nd o_nd; Vptr b_data o_data] tr m' vres ->
    tr = E0 /\ vres = Vint Int.one /\
    Mem.unchanged_on (fun b _ => b <> b_data) m m' /\
    Mem.loadv Mfloat32 m' (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 0))) =
      Some (Vsingle (wall_pushout_x_f32 x nx (f32_z 50) off)) /\
    Mem.loadv Mfloat32 m' (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 8))) =
      Some (Vsingle (wall_pushout_z_f32 z nz (f32_z 50) off)) /\
    Mem.loadv Mint16signed m' (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 22))) =
      Some (Vint (Int.repr (nw + 1))) /\
    Mem.loadv Mint32 m' (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr (24 + 4 * nw)))) =
      Some (Vptr b_sf o_sf).
Proof.
  intros ge m b_cam b_nd o_nd b_sf o_sf b_data o_data
         is_xproj t x y z offY nx ny nz oo nw tr m' vres
         HC Hne_ds Hod_max Hnw Hty0 Hcam Hcam0 Hnd_nx Hnd_sf Hsf
         Hlx Hly Hlz Hlo Hlr Hlnw y_eff off Hy_lo Hy_hi Hoff_lo Hoff_hi Hproj Hfun.
  destruct t as [idx ty [[x1 y1] z1] [[x2 y2] z2] [[x3 y3] z3]].
  cbn [t_type t_v1 t_v2 t_v3] in *. subst ty.
  destruct Hsf as (Hsf_ty & Hsf_fl & Hsf_lo & Hsf_hi &
    Hsf_x1 & Hsf_y1 & Hsf_z1 & Hsf_x2 & Hsf_y2 & Hsf_z2 & Hsf_x3 & Hsf_y3 & Hsf_z3 &
    Hsf_nx & Hsf_ny & Hsf_nz & Hsf_oo).
  inv Hfun.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [SC.f_find_wall_collisions_from_list fn_vars] in Ha; inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps SC.f_find_wall_collisions_from_list fn_params] in Hb; inv Hb end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [fn_body SC.f_find_wall_collisions_from_list] in Hx end.
  (* Preamble: radius = 50.0f, x, y = data->y + offsetY, z, numCols = 0, radius <= 200 *)
  step_seq_set_id SC._radius.
  match goal with He : eval_expr _ _ _ _ (Efield _ SC._radius tfloat) _ |- _ =>
    eapply eval_struct_field_load in He;
    [| exact (fo_wcd_radius ge HC) | exact eq_refl | rewrite PTree.gss; reflexivity ];
    rewrite Hlr in He; inv He end.
  step_seq_set_id SC._x.
  match goal with He : eval_expr _ _ _ _ (Efield _ SC._x tfloat) _ |- _ =>
    eapply eval_struct_field_load in He;
    [| exact (fo_wcd_x ge HC) | exact eq_refl | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity ];
    rewrite Hlx in He; inv He end.
  step_seq_pair; [| kill_non_normal_wall].
  step_seq_set_id SC._t'45.
  match goal with He : eval_expr _ _ _ _ (Efield _ SC._y tfloat) _ |- _ =>
    eapply eval_struct_field_load in He;
    [| exact (fo_wcd_y ge HC) | exact eq_refl | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity ];
    rewrite Hly in He; inv He end.
  step_seq_set_id SC._t'46.
  match goal with He : eval_expr _ _ _ _ (Efield _ SC._offsetY tfloat) _ |- _ =>
    eapply eval_struct_field_load in He;
    [| exact (fo_wcd_offsetY ge HC) | exact eq_refl | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity ];
    rewrite Hlo in He; inv He end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._y _) _ _ _ _ |- _ => inv Hs; inv_eexpr end.
  rewrite PTree.gss in *. rewrite PTree.gso in * by discriminate. rewrite PTree.gss in *. clean_some.
  match goal with Hb : Cop.sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hb; destruct (sem_add_f32 _ _ _ _ _ Hb) as (? & ? & E1 & E2 & ->); inv E1; inv E2; clear Hb end.
  fold y_eff.
  step_seq_set_id SC._z.
  match goal with He : eval_expr _ _ _ _ (Efield _ SC._z tfloat) _ |- _ =>
    eapply eval_struct_field_load in He;
    [| exact (fo_wcd_z ge HC) | exact eq_refl | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity ];
    rewrite Hlz in He; inv He end.
  step_seq_set_id SC._numCols.
  step_seq_pair; [| kill_non_normal_wall].
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Ogt _ _ _) _ Sskip) _ _ _ Out_normal |- _ =>
    inv Hi; inv_eexpr end.
  repeat (rewrite PTree.gso in * by discriminate); rewrite PTree.gss in *; clean_some.
  match goal with Hc : Cop.sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hc; destruct (sem_cmp_f32 _ Ogt Cgt _ _ _ _ (or_intror (or_intror (conj eq_refl eq_refl))) Hc)
      as (? & ? & E1 & E2 & ->); inv E1; inv E2; clear Hc end.
  rewrite nc_f32_50_le_200 in *.
  match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
    pose proof (bool_val_of_bool_tint false _ _ Hbv) as -> end.
  match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
  (* Factor out the 1-iteration body execution on singleton node b_nd -> Out_normal *)
  match goal with Hseq : exec_stmt _ _ _ ?le0 ?m0 (Ssequence (Swhile ?cond ?body) (Sreturn _)) _ _ _ _ |- _ =>
    assert (Hiter1 : forall t_b le_b m_b out_b,
      exec_stmt function_entry2 ge empty_env le0 m0
        (Ssequence (Sifthenelse cond Sskip Sbreak) body) t_b le_b m_b out_b ->
      t_b = E0 /\ out_b = Out_normal /\
      le_b ! SC._numCols = Some (Vint (Int.add (Int.repr 0) (Int.repr 1))) /\
      le_b ! SC._surfaceNode = Some Vnullptr /\
      Mem.unchanged_on (fun b _ => b <> b_data) m0 m_b /\
      Mem.loadv Mfloat32 m_b (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 0))) =
        Some (Vsingle (wall_pushout_x_f32 x nx (f32_z 50) off)) /\
      Mem.loadv Mfloat32 m_b (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 8))) =
        Some (Vsingle (wall_pushout_z_f32 z nz (f32_z 50) off)) /\
      Mem.loadv Mint16signed m_b (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 22))) =
        Some (Vint (Int.repr (nw + 1))) /\
      Mem.loadv Mint32 m_b (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr (24 + 4 * nw)))) =
        Some (Vptr b_sf o_sf)) end.
  { intros t_b le_b m_b out_b Hbody.
    match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Swhile _ _) (Sreturn _)) _ _ _ _ |- _ =>
      clear Hseq end.
    inv Hbody.
    - (* Loop guard passed: surfaceNode = Vptr b_nd o_nd <> NULL *)
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ Out_normal |- _ =>
        inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then Sskip else Sbreak) _ _ _ Out_normal |- _ =>
          destruct bb; [inv Hb | inv Hb] end end.
      (* Pop surf = node->surface, node = node->next (= Vnullptr) *)
      step_seq_set_id SC._surf.
      match goal with He : eval_expr _ _ _ _ (Efield _ SC._surface _) _ |- _ =>
        rename He into He_nd_sf end.
      eapply eval_sn_field in He_nd_sf;
        [| exact HC | intros co Hc; exact (proj2 (sn_offsets_ge ge co HC Hc)) | reflexivity
        | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity ].
      destruct He_nd_sf as (bn & on & Ebn & Hld); injection Ebn as Ebn1 Ebn2;
        rewrite <- Ebn1, <- Ebn2 in Hld; clear Ebn1 Ebn2; unfold SN_SURF in Hld; rewrite Hnd_sf in Hld; inv Hld.
      step_seq_set_id SC._surfaceNode.
      match goal with He : eval_expr _ _ _ _ (Efield _ SC._next _) _ |- _ =>
        eapply eval_sn_field in He;
        [| exact HC | intros co Hc; exact (proj1 (sn_offsets_ge ge co HC Hc)) | reflexivity
        | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity ];
        destruct He as (bn2 & on2 & Ebn2 & Hld2); injection Ebn2 as Ebn2a Ebn2b;
        rewrite <- Ebn2a, <- Ebn2b in Hld2; clear Ebn2a Ebn2b; unfold SN_NEXT in Hld2; rewrite Hnd_nx in Hld2; inv Hld2 end.
      (* Check 1: lowerY <= y_eff <= upperY -> does NOT continue! *)
      assert (Hchk_y : forall le_c m_c s_y_chk t1 le1 m1 out1,
        le_c ! SC._surf = Some (Vptr b_sf o_sf) ->
        le_c ! SC._y = Some (Vsingle y_eff) ->
        Mem.loadv Mint16signed m_c (Vptr b_sf (Ptrofs.add o_sf (Ptrofs.repr 6))) =
          Some (Vint (Int.repr (tri_min_y (mk_tri idx 0 (x1, y1, z1) (x2, y2, z2) (x3, y3, z3))))) ->
        Mem.loadv Mint16signed m_c (Vptr b_sf (Ptrofs.add o_sf (Ptrofs.repr 8))) =
          Some (Vint (Int.repr (tri_max_y (mk_tri idx 0 (x1, y1, z1) (x2, y2, z2) (x3, y3, z3))))) ->
        s_y_chk = Ssequence
          (Ssequence
            (Sset SC._t'43 (Efield (Ederef (Etempvar SC._surf (tptr (Tstruct SC._Surface noattr))) (Tstruct SC._Surface noattr)) SC._lowerY tshort))
            (Sifthenelse (Ebinop Olt (Etempvar SC._y tfloat) (Etempvar SC._t'43 tshort) tint)
              (Sset SC._t'1 (Econst_int (Int.repr 1) tint))
              (Ssequence
                (Sset SC._t'44 (Efield (Ederef (Etempvar SC._surf (tptr (Tstruct SC._Surface noattr))) (Tstruct SC._Surface noattr)) SC._upperY tshort))
                (Sset SC._t'1 (Ecast (Ebinop Ogt (Etempvar SC._y tfloat) (Etempvar SC._t'44 tshort) tint) tbool)))))
          (Sifthenelse (Etempvar SC._t'1 tint) Scontinue Sskip) ->
        exec_stmt function_entry2 ge empty_env le_c m_c s_y_chk t1 le1 m1 out1 ->
        t1 = E0 /\ m1 = m_c /\ out1 = Out_normal /\
        (forall id, id <> SC._t'43 -> id <> SC._t'44 -> id <> SC._t'1 -> le1 ! id = le_c ! id)).
      { intros le_c m_c s_y_chk t1 le1 m1 out1 Hsc Hyc Hlo_c Hhi_c -> Hsy.
        step_seq_pair; [| kill_non_normal_wall].
        step_seq_set_id SC._t'43.
        match goal with He : eval_expr _ _ _ _ (Efield _ SC._lowerY tshort) _ |- _ =>
          eapply eval_struct_field_load in He;
          [| exact (fo_sf_lowerY ge HC) | exact eq_refl | exact Hsc ];
          rewrite Hlo_c in He; inv He end.
        match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Olt _ _ _) _ _) _ _ _ Out_normal |- _ =>
          inv Hi; inv_eexpr end.
        rewrite PTree.gss in *. rewrite PTree.gso in * by discriminate. rewrite Hyc in *. clean_some.
        match goal with Hc : Cop.sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ =>
          cbn [typeof] in Hc; destruct (nc_sem_cmp_f32_tshort _ Olt Clt _ _ _ _ (or_introl (conj eq_refl eq_refl)) Hc)
            as (? & ? & E1 & E2 & ->); inv E1; inv E2; clear Hc end.
        rewrite Hy_lo in *.
        match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
          pose proof (bool_val_of_bool_tint false _ _ Hbv) as -> end.
        step_seq_set_id SC._t'44.
        match goal with He : eval_expr _ _ _ _ (Efield _ SC._upperY tshort) _ |- _ =>
          eapply eval_struct_field_load in He;
          [| exact (fo_sf_upperY ge HC) | exact eq_refl | rewrite PTree.gso by discriminate; exact Hsc ];
          rewrite Hhi_c in He; inv He end.
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'1 _) _ _ _ Out_normal |- _ => inv Hs; inv_eexpr end.
        rewrite PTree.gss in *. repeat (rewrite PTree.gso in * by discriminate). rewrite Hyc in *. clean_some.
        match goal with Hc : Cop.sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ =>
          cbn [typeof] in Hc; destruct (nc_sem_cmp_f32_tshort _ Ogt Cgt _ _ _ _ (or_intror (conj eq_refl eq_refl)) Hc)
            as (? & ? & E1 & E2 & ->); inv E1; inv E2; clear Hc end.
        rewrite Hy_hi in *.
        match goal with Hc : Cop.sem_cast _ _ tbool _ = Some _ |- _ =>
          cbn [typeof] in Hc; apply nc_sem_cast_false_tbool in Hc; subst end.
        match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'1 tint) Scontinue Sskip) _ _ _ _ |- _ =>
          inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
          match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
            pose proof (bool_val_of_bool_tint false _ _ Hbv) as -> end;
          match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end.
        split; [reflexivity | split; [reflexivity | split; [reflexivity |]]].
        intros id Hn1 Hn2 Hn3. repeat (rewrite PTree.gso by congruence). reflexivity. }
      step_seq_pair;
      [ match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SC._t'43 _) _) _) _ _ _ Out_normal |- _ =>
          eapply Hchk_y in Hs;
          [| rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
          | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
          | exact Hsf_lo | exact Hsf_hi | reflexivity ];
          destruct Hs as (-> & -> & _ & Hky) end
      | match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SC._t'43 _) _) _) _ _ _ _ |- _ =>
          eapply Hchk_y in Hs;
          [| rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
          | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
          | exact Hsf_lo | exact Hsf_hi | reflexivity ];
          destruct Hs as (_ & _ & -> & _); contradiction end ].
      (* Check 2: offset = ((nx*x + ny*y) + nz*z) + oo, -50 <= offset <= 50 *)
      step_seq_pair; [| kill_non_normal_wall].
      step_seq_set_id SC._t'39.
      match goal with He : eval_expr _ _ _ _ (Efield (Efield _ SC._normal _) SC._x tfloat) _ |- _ =>
        eapply eval_surf_normal_comp in He;
        [| exact HC | exact (fo_vec3f_x ge HC) | rewrite Hky by discriminate; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity ];
        destruct He as (bx & ox & Ex & Hldx); injection Ex as Exa Exb; rewrite <- Exa, <- Exb in Hldx; clear Exa Exb; change (28 + 0) with 28 in Hldx; rewrite Hsf_nx in Hldx; inv Hldx end.
      step_seq_set_id SC._t'40.
      match goal with He : eval_expr _ _ _ _ (Efield (Efield _ SC._normal _) SC._y tfloat) _ |- _ =>
        eapply eval_surf_normal_comp in He;
        [| exact HC | exact (fo_vec3f_y ge HC) | rewrite PTree.gso by discriminate; rewrite Hky by discriminate; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity ];
        destruct He as (by0 & oy0 & Ey0 & Hldy); injection Ey0 as Eya Eyb; rewrite <- Eya, <- Eyb in Hldy; clear Eya Eyb; change (28 + 4) with 32 in Hldy; rewrite Hsf_ny in Hldy; inv Hldy end.
      step_seq_set_id SC._t'41.
      match goal with He : eval_expr _ _ _ _ (Efield (Efield _ SC._normal _) SC._z tfloat) _ |- _ =>
        eapply eval_surf_normal_comp in He;
        [| exact HC | exact (fo_vec3f_z ge HC) | repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity ];
        destruct He as (bz0 & oz0 & Ez0 & Hldz); injection Ez0 as Eza Ezb; rewrite <- Eza, <- Ezb in Hldz; clear Eza Ezb; change (28 + 8) with 36 in Hldz; rewrite Hsf_nz in Hldz; inv Hldz end.
      step_seq_set_id SC._t'42.
      match goal with He : eval_expr _ _ _ _ (Efield _ SC._originOffset tfloat) _ |- _ =>
        eapply eval_surf_oo in He;
        [| exact HC | repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity ];
        destruct He as (boo & ooo & Eoo & Hldo); injection Eoo as Eoa Eob; rewrite <- Eoa, <- Eob in Hldo; clear Eoa Eob; rewrite Hsf_oo in Hldo; inv Hldo end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._offset _) _ _ _ Out_normal |- _ => inv Hs; inv_eexpr end.
      repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by discriminate)).
      repeat (rewrite Hky in * by discriminate).
      repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by discriminate)).
      clean_some. cbn [typeof] in *.
      repeat match goal with
      | H : Cop.sem_binary_operation _ Omul _ tfloat _ tfloat _ = Some _ |- _ =>
          destruct (nc_sem_mul_f32 _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
      | H : Cop.sem_binary_operation _ Oadd _ tfloat _ tfloat _ = Some _ |- _ =>
          destruct (sem_add_f32 _ _ _ _ _ H) as (? & ? & ? & ? & ?); clear H; subst
      | H : Vsingle _ = Vsingle _ |- _ => inv H
      end.
      fold off.
      (* Check -50 <= offset <= 50 *)
      assert (Hchk_off : forall le_c m_c s_o_chk t1 le1 m1 out1,
        le_c ! SC._offset = Some (Vsingle off) ->
        le_c ! SC._radius = Some (Vsingle (f32_z 50)) ->
        s_o_chk = Ssequence
          (Sifthenelse (Ebinop Olt (Etempvar SC._offset tfloat) (Eunop Oneg (Etempvar SC._radius tfloat) tfloat) tint)
            (Sset SC._t'2 (Econst_int (Int.repr 1) tint))
            (Sset SC._t'2 (Ecast (Ebinop Ogt (Etempvar SC._offset tfloat) (Etempvar SC._radius tfloat) tint) tbool)))
          (Sifthenelse (Etempvar SC._t'2 tint) Scontinue Sskip) ->
        exec_stmt function_entry2 ge empty_env le_c m_c s_o_chk t1 le1 m1 out1 ->
        t1 = E0 /\ m1 = m_c /\ out1 = Out_normal /\
        (forall id, id <> SC._t'2 -> le1 ! id = le_c ! id)).
      { intros le_c m_c s_o_chk t_o le_o m_o out_o Hoc Hrc -> Hso.
        step_seq_pair; [| kill_non_normal_wall].
        match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Olt _ _ _) _ _) _ _ _ Out_normal |- _ =>
          inv Hi; inv_eexpr end.
        rewrite Hoc, Hrc in *. clean_some. cbn [typeof] in *.
        match goal with Hn : Cop.sem_unary_operation Oneg _ tfloat _ = Some _ |- _ =>
          destruct (sem_neg_f32 _ _ _ Hn) as (? & E1 & ->); inv E1; clear Hn end.
        match goal with Hc : Cop.sem_binary_operation _ Olt _ tfloat _ tfloat _ = Some _ |- _ =>
          destruct (sem_cmp_f32 _ Olt Clt _ _ _ _ (or_intror (or_introl (conj eq_refl eq_refl))) Hc)
            as (? & ? & E1 & E2 & ->); inv E1; inv E2; clear Hc end.
        rewrite Hoff_lo in *.
        match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
          pose proof (bool_val_of_bool_tint false _ _ Hbv) as -> end.
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'2 _) _ _ _ Out_normal |- _ => inv Hs; inv_eexpr end.
        rewrite Hoc, Hrc in *. clean_some. cbn [typeof] in *.
        match goal with Hc : Cop.sem_binary_operation _ Ogt _ tfloat _ tfloat _ = Some _ |- _ =>
          destruct (sem_cmp_f32 _ Ogt Cgt _ _ _ _ (or_intror (or_intror (conj eq_refl eq_refl))) Hc)
            as (? & ? & E1 & E2 & ->); inv E1; inv E2; clear Hc end.
        rewrite Hoff_hi in *.
        match goal with Hc : Cop.sem_cast _ _ tbool _ = Some _ |- _ =>
          cbn [typeof] in Hc; apply nc_sem_cast_false_tbool in Hc; subst end.
        match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'2 tint) Scontinue Sskip) _ _ _ _ |- _ =>
          inv Hi; inv_eexpr; rewrite PTree.gss in *; clean_some;
          match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
            pose proof (bool_val_of_bool_tint false _ _ Hbv) as -> end;
          match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end.
        split; [reflexivity | split; [reflexivity | split; [reflexivity |]]].
        intros id Hn1. rewrite PTree.gso by congruence. reflexivity. }
      step_seq_pair.
      { match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Ebinop Olt _ _ _) _ _) _) _ _ _ Out_normal |- _ =>
          rename Hs into Hs_off end.
        eapply Hchk_off in Hs_off;
          [| rewrite PTree.gss; reflexivity
          | repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
          | reflexivity ].
        destruct Hs_off as (Hto & Hmo & _ & Hko); subst.
        (* px = x; pz = z; *)
      step_seq_set_id SC._px.
      rewrite Hko in * by discriminate.
      repeat (rewrite PTree.gso in * by discriminate). rewrite Hky in * by discriminate.
      repeat (rewrite PTree.gso in * by discriminate). rewrite PTree.gss in *. clean_some.
      step_seq_set_id SC._pz.
      rewrite PTree.gso in * by discriminate. rewrite Hko in * by discriminate.
      repeat (rewrite PTree.gso in * by discriminate). rewrite Hky in * by discriminate.
      repeat (rewrite PTree.gso in * by discriminate). rewrite PTree.gss in *. clean_some.
      (* Check 3: X_PROJ vs Z_PROJ branch *)
      match goal with Hseq : exec_stmt _ _ _ ?le_p ?m_p (Ssequence ?s_proj _) _ _ _ _ |- _ =>
        assert (Hchk_proj : forall t1 le1 m1 out1,
          exec_stmt function_entry2 ge empty_env le_p m_p s_proj t1 le1 m1 out1 ->
          t1 = E0 /\ m1 = m_p /\ out1 = Out_normal /\
          le1 ! SC._data = le_p ! SC._data /\
          le1 ! SC._surf = le_p ! SC._surf /\
          le1 ! SC._radius = le_p ! SC._radius /\
          le1 ! SC._offset = le_p ! SC._offset /\
          le1 ! SC._numCols = le_p ! SC._numCols /\
          le1 ! SC._surfaceNode = le_p ! SC._surfaceNode) end.
      { intros t_p le_p' m_p' out_p Hsp.
        step_seq_set_id SC._t'24.
        match goal with He : eval_expr _ _ _ _ (Efield _ SC._flags tschar) _ |- _ =>
          eapply eval_struct_field_load in He;
          [| exact (fo_sf_flags ge HC) | exact eq_refl
          | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity ];
          rewrite Hsf_fl in He; inv He end.
        match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oand _ _ _) _ _) _ _ _ _ |- _ =>
          inv Hi; inv_eexpr end.
        rewrite PTree.gss in *. clean_some. cbn [typeof] in *.
        match goal with Hsh : Cop.sem_binary_operation _ Oshl _ tint _ tint _ = Some _ |- _ =>
          apply nc_sem_shl_int in Hsh; [subst | vm_compute; reflexivity] end.
        match goal with Han : Cop.sem_binary_operation _ Oand _ tschar _ tint _ = Some _ |- _ =>
          apply nc_sem_and_schar_int in Han; subst end.
        destruct is_xproj.
        - (* X_PROJ branch: flags = 8, 8 & (1 << 3) = 8 <> 0 *)
          change (Int.and (Int.repr 8) (Int.shl (Int.repr 1) (Int.repr 3))) with (Int.repr 8) in *.
          match goal with Hbv : Cop.bool_val (Vint (Int.repr 8)) tint _ = Some _ |- _ =>
            unfold Cop.bool_val in Hbv; cbn [Cop.classify_bool tint] in Hbv;
            change (Int.eq (Int.repr 8) Int.zero) with false in Hbv; cbn in Hbv; inv Hbv end.
          destruct Hproj as (Hnx_pos & (He1 & He2 & He3)).
          (* Load w1=-z1, w2=-z2, w3=-z3, y1, y2, y3 *)
          step_seq_pair; [| kill_non_normal_wall].
          step_seq_set_id SC._t'38.
          match goal with He : eval_expr _ _ _ _ (Ederef _ tshort) _ |- _ =>
            eapply eval_sc_vcoord in He;
            [ subst | exact (fo_sf_v1 ge HC) | lia
            | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
            | exact Hsf_z1 ] end.
          match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._w1 _) _ _ _ Out_normal |- _ => inv Hs; inv_eexpr end.
          rewrite PTree.gss in *; clean_some; cbn [typeof] in *.
          match goal with Hn : Cop.sem_unary_operation Oneg _ tshort _ = Some _ |- _ =>
            apply nc_sem_neg_tshort in Hn; subst end.
          match goal with Hc : Cop.sem_cast _ _ tfloat _ = Some _ |- _ => rewrite nc_sem_cast_tint_tfloat in Hc; inv Hc end.
          step_seq_pair; [| kill_non_normal_wall].
          step_seq_set_id SC._t'37.
          match goal with He : eval_expr _ _ _ _ (Ederef _ tshort) _ |- _ =>
            eapply eval_sc_vcoord in He;
            [ subst | exact (fo_sf_v2 ge HC) | lia
            | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
            | exact Hsf_z2 ] end.
          match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._w2 _) _ _ _ Out_normal |- _ => inv Hs; inv_eexpr end.
          rewrite PTree.gss in *; clean_some; cbn [typeof] in *.
          match goal with Hn : Cop.sem_unary_operation Oneg _ tshort _ = Some _ |- _ =>
            apply nc_sem_neg_tshort in Hn; subst end.
          match goal with Hc : Cop.sem_cast _ _ tfloat _ = Some _ |- _ => rewrite nc_sem_cast_tint_tfloat in Hc; inv Hc end.
          step_seq_pair; [| kill_non_normal_wall].
          step_seq_set_id SC._t'36.
          match goal with He : eval_expr _ _ _ _ (Ederef _ tshort) _ |- _ =>
            eapply eval_sc_vcoord in He;
            [ subst | exact (fo_sf_v3 ge HC) | lia
            | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
            | exact Hsf_z3 ] end.
          match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._w3 _) _ _ _ Out_normal |- _ => inv Hs; inv_eexpr end.
          rewrite PTree.gss in *; clean_some; cbn [typeof] in *.
          match goal with Hn : Cop.sem_unary_operation Oneg _ tshort _ = Some _ |- _ =>
            apply nc_sem_neg_tshort in Hn; subst end.
          match goal with Hc : Cop.sem_cast _ _ tfloat _ = Some _ |- _ => rewrite nc_sem_cast_tint_tfloat in Hc; inv Hc end.
          step_seq_pair; [| kill_non_normal_wall].
          step_seq_set_id SC._t'35.
          match goal with He : eval_expr _ _ _ _ (Ederef _ tshort) _ |- _ =>
            eapply eval_sc_vcoord in He;
            [ subst | exact (fo_sf_v1 ge HC) | lia
            | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
            | exact Hsf_y1 ] end.
          match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._y1 _) _ _ _ Out_normal |- _ => inv Hs; inv_eexpr end.
          rewrite PTree.gss in *; clean_some; cbn [typeof] in *; rewrite nc_sem_cast_tshort_tfloat in *; clean_some.
          step_seq_pair; [| kill_non_normal_wall].
          step_seq_set_id SC._t'34.
          match goal with He : eval_expr _ _ _ _ (Ederef _ tshort) _ |- _ =>
            eapply eval_sc_vcoord in He;
            [ subst | exact (fo_sf_v2 ge HC) | lia
            | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
            | exact Hsf_y2 ] end.
          match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._y2 _) _ _ _ Out_normal |- _ => inv Hs; inv_eexpr end.
          rewrite PTree.gss in *; clean_some; cbn [typeof] in *; rewrite nc_sem_cast_tshort_tfloat in *; clean_some.
          step_seq_pair; [| kill_non_normal_wall].
          step_seq_set_id SC._t'33.
          match goal with He : eval_expr _ _ _ _ (Ederef _ tshort) _ |- _ =>
            eapply eval_sc_vcoord in He;
            [ subst | exact (fo_sf_v3 ge HC) | lia
            | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
            | exact Hsf_y3 ] end.
          match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._y3 _) _ _ _ Out_normal |- _ => inv Hs; inv_eexpr end.
          rewrite PTree.gss in *; clean_some; cbn [typeof] in *; rewrite nc_sem_cast_tshort_tfloat in *; clean_some.
          step_seq_set_id SC._t'32.
          match goal with He : eval_expr _ _ _ _ (Efield (Efield _ SC._normal _) SC._x tfloat) _ |- _ =>
            eapply eval_surf_normal_comp in He;
            [| exact HC | exact (fo_vec3f_x ge HC) | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity ];
            destruct He as (bpx & opx & Epx & Hldpx); injection Epx as Epxa Epxb; rewrite <- Epxa, <- Epxb in Hldpx; clear Epxa Epxb; change (28 + 0) with 28 in Hldpx; rewrite Hsf_nx in Hldpx; inv Hldpx end.
          match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Ogt _ _ _) _ _) _ _ _ _ |- _ =>
            inv Hi; inv_eexpr end.
          rewrite PTree.gss in *; clean_some; cbn [typeof] in *.
          match goal with Hc : Cop.sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ =>
            destruct (sem_cmp_f32 _ Ogt Cgt _ _ _ _ (or_intror (or_intror (conj eq_refl eq_refl))) Hc)
              as (? & ? & E1 & E2 & ->); inv E1; inv E2; clear Hc end.
          change (Float32.of_bits (Int.repr 0)) with Float32.zero in *. rewrite Hnx_pos in *.
          match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
            pose proof (bool_val_of_bool_tint true _ _ Hbv) as -> end.
          (* 3 edge checks (true = X_PROJ, nx > 0) *)
          step_seq_pair;
          [ match goal with Hs : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ Out_normal |- _ =>
              eapply (exec_wall_edge_gt_pass _ _ _ _ true) in Hs;
              [| repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | exact He1 ];
              destruct Hs as (-> & -> & -> & _) end
          | match goal with Hs : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ _ |- _ =>
              eapply (exec_wall_edge_gt_pass _ _ _ _ true) in Hs;
              [| repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | exact He1 ];
              destruct Hs as (_ & _ & _ & ->); contradiction end ].
          step_seq_pair;
          [ match goal with Hs : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ Out_normal |- _ =>
              eapply (exec_wall_edge_gt_pass _ _ _ _ true) in Hs;
              [| repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | exact He2 ];
              destruct Hs as (-> & -> & -> & _) end
          | match goal with Hs : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ _ |- _ =>
              eapply (exec_wall_edge_gt_pass _ _ _ _ true) in Hs;
              [| repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | exact He2 ];
              destruct Hs as (_ & _ & _ & ->); contradiction end ].
          match goal with Hs : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ _ |- _ =>
            eapply (exec_wall_edge_gt_pass _ _ _ _ true) in Hs;
            [| repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
            | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
            | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
            | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
            | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
            | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
            | exact He3 ];
            destruct Hs as (-> & -> & -> & ->) end.
          repeat split; repeat (rewrite PTree.gso by discriminate); reflexivity.
        - (* Z_PROJ branch: flags = 0, 0 & (1 << 3) = 0 *)
          change (Int.and (Int.repr 0) (Int.shl (Int.repr 1) (Int.repr 3))) with Int.zero in *.
          match goal with Hbv : Cop.bool_val (Vint Int.zero) tint _ = Some _ |- _ =>
            unfold Cop.bool_val in Hbv; cbn [Cop.classify_bool tint] in Hbv;
            rewrite Int.eq_true in Hbv; cbn in Hbv; inv Hbv end.
          destruct Hproj as (Hnz_pos & (He1 & He2 & He3)).
          (* Load w1=x1, w2=x2, w3=x3, y1, y2, y3 *)
          step_seq_pair; [| kill_non_normal_wall].
          step_seq_set_id SC._t'31.
          match goal with He : eval_expr _ _ _ _ (Ederef _ tshort) _ |- _ =>
            eapply eval_sc_vcoord in He;
            [ subst | exact (fo_sf_v1 ge HC) | lia
            | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
            | exact Hsf_x1 ] end.
          match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._w1 _) _ _ _ Out_normal |- _ => inv Hs; inv_eexpr end.
          rewrite PTree.gss in *; clean_some; cbn [typeof] in *; rewrite nc_sem_cast_tshort_tfloat in *; clean_some.
          step_seq_pair; [| kill_non_normal_wall].
          step_seq_set_id SC._t'30.
          match goal with He : eval_expr _ _ _ _ (Ederef _ tshort) _ |- _ =>
            eapply eval_sc_vcoord in He;
            [ subst | exact (fo_sf_v2 ge HC) | lia
            | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
            | exact Hsf_x2 ] end.
          match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._w2 _) _ _ _ Out_normal |- _ => inv Hs; inv_eexpr end.
          rewrite PTree.gss in *; clean_some; cbn [typeof] in *; rewrite nc_sem_cast_tshort_tfloat in *; clean_some.
          step_seq_pair; [| kill_non_normal_wall].
          step_seq_set_id SC._t'29.
          match goal with He : eval_expr _ _ _ _ (Ederef _ tshort) _ |- _ =>
            eapply eval_sc_vcoord in He;
            [ subst | exact (fo_sf_v3 ge HC) | lia
            | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
            | exact Hsf_x3 ] end.
          match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._w3 _) _ _ _ Out_normal |- _ => inv Hs; inv_eexpr end.
          rewrite PTree.gss in *; clean_some; cbn [typeof] in *; rewrite nc_sem_cast_tshort_tfloat in *; clean_some.
          step_seq_pair; [| kill_non_normal_wall].
          step_seq_set_id SC._t'28.
          match goal with He : eval_expr _ _ _ _ (Ederef _ tshort) _ |- _ =>
            eapply eval_sc_vcoord in He;
            [ subst | exact (fo_sf_v1 ge HC) | lia
            | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
            | exact Hsf_y1 ] end.
          match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._y1 _) _ _ _ Out_normal |- _ => inv Hs; inv_eexpr end.
          rewrite PTree.gss in *; clean_some; cbn [typeof] in *; rewrite nc_sem_cast_tshort_tfloat in *; clean_some.
          step_seq_pair; [| kill_non_normal_wall].
          step_seq_set_id SC._t'27.
          match goal with He : eval_expr _ _ _ _ (Ederef _ tshort) _ |- _ =>
            eapply eval_sc_vcoord in He;
            [ subst | exact (fo_sf_v2 ge HC) | lia
            | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
            | exact Hsf_y2 ] end.
          match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._y2 _) _ _ _ Out_normal |- _ => inv Hs; inv_eexpr end.
          rewrite PTree.gss in *; clean_some; cbn [typeof] in *; rewrite nc_sem_cast_tshort_tfloat in *; clean_some.
          step_seq_pair; [| kill_non_normal_wall].
          step_seq_set_id SC._t'26.
          match goal with He : eval_expr _ _ _ _ (Ederef _ tshort) _ |- _ =>
            eapply eval_sc_vcoord in He;
            [ subst | exact (fo_sf_v3 ge HC) | lia
            | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
            | exact Hsf_y3 ] end.
          match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._y3 _) _ _ _ Out_normal |- _ => inv Hs; inv_eexpr end.
          rewrite PTree.gss in *; clean_some; cbn [typeof] in *; rewrite nc_sem_cast_tshort_tfloat in *; clean_some.
          step_seq_set_id SC._t'25.
          match goal with He : eval_expr _ _ _ _ (Efield (Efield _ SC._normal _) SC._z tfloat) _ |- _ =>
            eapply eval_surf_normal_comp in He;
            [| exact HC | exact (fo_vec3f_z ge HC) | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity ];
            destruct He as (bpz & opz & Epz & Hldpz); injection Epz as Epza Epzb; rewrite <- Epza, <- Epzb in Hldpz; clear Epza Epzb; change (28 + 8) with 36 in Hldpz; rewrite Hsf_nz in Hldpz; inv Hldpz end.
          match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Ogt _ _ _) _ _) _ _ _ _ |- _ =>
            inv Hi; inv_eexpr end.
          rewrite PTree.gss in *; clean_some; cbn [typeof] in *.
          match goal with Hc : Cop.sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ =>
            destruct (sem_cmp_f32 _ Ogt Cgt _ _ _ _ (or_intror (or_intror (conj eq_refl eq_refl))) Hc)
              as (? & ? & E1 & E2 & ->); inv E1; inv E2; clear Hc end.
          change (Float32.of_bits (Int.repr 0)) with Float32.zero in *. rewrite Hnz_pos in *.
          match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
            pose proof (bool_val_of_bool_tint true _ _ Hbv) as -> end.
          (* 3 edge checks (false = Z_PROJ, nz > 0) *)
          step_seq_pair;
          [ match goal with Hs : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ Out_normal |- _ =>
              eapply (exec_wall_edge_gt_pass _ _ _ _ false) in Hs;
              [| repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | exact He1 ];
              destruct Hs as (-> & -> & -> & _) end
          | match goal with Hs : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ _ |- _ =>
              eapply (exec_wall_edge_gt_pass _ _ _ _ false) in Hs;
              [| repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | exact He1 ];
              destruct Hs as (_ & _ & _ & ->); contradiction end ].
          step_seq_pair;
          [ match goal with Hs : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ Out_normal |- _ =>
              eapply (exec_wall_edge_gt_pass _ _ _ _ false) in Hs;
              [| repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | exact He2 ];
              destruct Hs as (-> & -> & -> & _) end
          | match goal with Hs : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ _ |- _ =>
              eapply (exec_wall_edge_gt_pass _ _ _ _ false) in Hs;
              [| repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
              | exact He2 ];
              destruct Hs as (_ & _ & _ & ->); contradiction end ].
          match goal with Hs : exec_stmt _ _ _ _ _ (Sifthenelse _ Scontinue Sskip) _ _ _ _ |- _ =>
            eapply (exec_wall_edge_gt_pass _ _ _ _ false) in Hs;
            [| repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
            | repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
            | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
            | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
            | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
            | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
            | exact He3 ];
            destruct Hs as (-> & -> & -> & ->) end.
          repeat split; repeat (rewrite PTree.gso by discriminate); reflexivity. }
      step_seq_pair;
      [ match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'24 _) _) _ _ _ Out_normal |- _ =>
          destruct (Hchk_proj _ _ _ _ Hs) as (-> & -> & _ & Hkp_d & Hkp_s & Hkp_r & Hkp_o & Hkp_nc & Hkp_sn); clear Hs end
      | match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'24 _) _) _ _ _ _ |- _ =>
          destruct (Hchk_proj _ _ _ _ Hs) as (_ & _ & -> & _); contradiction end ].
      (* Check 4: camera flag = 0 & surf->type = 0 *)
      step_seq_pair.
      { match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'12 _) _) _ _ _ Out_normal |- _ =>
          rename Hs into Hs_cam end.
        eapply (exec_wall_cam_and_type_pass ge _ b_cam b_sf o_sf) in Hs_cam;
          [| exact HC | exact Hcam | exact Hcam0
          | rewrite Hkp_s; repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
          | exact Hsf_ty ].
        destruct Hs_cam as (Htc & Hmc & _ & Hkcam); subst.
        (* Check 5: pushout + walls[nw++] = surf + numCols++ *)
        match goal with Hp : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
          rename Hp into Hp_push end.
        eapply (exec_wall_pushout_suffix ge _ b_data o_data b_sf o_sf _ _ _ _ _ _ _ 0) in Hp_push;
          [| exact HC | exact Hne_ds | exact Hod_max | exact Hnw
          | rewrite Hkcam by discriminate; rewrite Hkp_d; repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
          | rewrite Hkcam by discriminate; rewrite Hkp_s; repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
          | rewrite Hkcam by discriminate; rewrite Hkp_r; repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
          | rewrite Hkcam by discriminate; rewrite Hkp_o; repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; rewrite PTree.gss; reflexivity
          | rewrite Hkcam by discriminate; rewrite Hkp_nc; repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
          | exact Hlx | exact Hlz | exact Hlnw | exact Hsf_nx | exact Hsf_nz ].
        destruct Hp_push as (Htp & Houtp & Hnc' & Hsn' & Hunc' & Hlx' & Hlz' & Hlnw' & Hlw'); subst.
        rewrite Hkcam in Hsn' by discriminate.
        rewrite Hkp_sn in Hsn'.
        repeat (rewrite PTree.gso in Hsn' by discriminate); rewrite Hko in Hsn' by discriminate;
        repeat (rewrite PTree.gso in Hsn' by discriminate); rewrite Hky in Hsn' by discriminate;
        rewrite PTree.gss in Hsn'.
        split; [reflexivity | split; [reflexivity | split; [exact Hnc' | split; [exact Hsn' |
          split; [exact Hunc' | split; [exact Hlx' | split; [exact Hlz' | split; [exact Hlnw' | exact Hlw']]]]]]]]. }
      { match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'12 _) _) _ _ _ _ |- _ =>
          rename Hs into Hs_cam end.
        eapply (exec_wall_cam_and_type_pass ge _ b_cam b_sf o_sf) in Hs_cam;
          [| exact HC | exact Hcam | exact Hcam0
          | rewrite Hkp_s; repeat (rewrite PTree.gso by discriminate); rewrite Hko by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
          | exact Hsf_ty ].
        destruct Hs_cam as (_ & _ & Houtc & _); subst; contradiction. } }
      { match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Ebinop Olt _ _ _) _ _) _) _ _ _ _ |- _ =>
          eapply Hchk_off in Hs;
          [| rewrite PTree.gss; reflexivity
          | repeat (rewrite PTree.gso by discriminate); rewrite Hky by discriminate; repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
          | reflexivity ];
          destruct Hs as (_ & _ & -> & _); contradiction end. }
    - (* Loop guard broke on non-null pointer Vptr b_nd o_nd — impossible! *)
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ Sskip Sbreak) _ _ _ _ |- _ =>
        inv Hi; inv_eexpr end.
      repeat (rewrite PTree.gso in * by discriminate); rewrite PTree.gss in *; clean_some; cbn [typeof] in *.
      match goal with Hc : Cop.sem_cast _ tint (tptr tvoid) _ = Some _ |- _ =>
        cbn [Cop.sem_cast Cop.classify_cast tint tptr tvoid Archi.ptr64] in Hc; inv Hc end.
      match goal with Hb : Cop.sem_binary_operation _ One _ _ _ _ _ = Some _ |- _ =>
        apply nc_sem_ne_ptr_null in Hb; subst end.
      match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
        pose proof (bool_val_of_bool_tint true _ _ Hbv) as -> end.
      match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; contradiction end. }
  (* Unroll the while loop: iter 1 hits & sets surfaceNode = Vnullptr; iter 2 breaks via exec_wall_while_null! *)
  match goal with Hseq : exec_stmt _ _ _ ?le0 ?m0 (Ssequence (Swhile ?cond ?body) (Sreturn _)) _ _ _ _ |- _ =>
    assert (Hwhile_hit : forall t_w le_w m_w out_w,
      exec_stmt function_entry2 ge empty_env le0 m0 (Swhile cond body) t_w le_w m_w out_w ->
      t_w = E0 /\ out_w = Out_normal /\
      le_w ! SC._numCols = Some (Vint (Int.add (Int.repr 0) (Int.repr 1))) /\
      Mem.unchanged_on (fun b _ => b <> b_data) m0 m_w /\
      Mem.loadv Mfloat32 m_w (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 0))) =
        Some (Vsingle (wall_pushout_x_f32 x nx (f32_z 50) off)) /\
      Mem.loadv Mfloat32 m_w (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 8))) =
        Some (Vsingle (wall_pushout_z_f32 z nz (f32_z 50) off)) /\
      Mem.loadv Mint16signed m_w (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 22))) =
        Some (Vint (Int.repr (nw + 1))) /\
      Mem.loadv Mint32 m_w (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr (24 + 4 * nw)))) =
        Some (Vptr b_sf o_sf)) end.
  { intros t_w le_w m_w out_w Hw.
    unfold Swhile in Hw. inv Hw.
    - match goal with Hb : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ Sskip Sbreak) _) _ _ _ _ |- _ =>
        destruct (Hiter1 _ _ _ _ Hb) as (_ & -> & _) end.
      match goal with Ho : out_break_or_return Out_normal _ |- _ => inv Ho end.
    - match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
      match goal with Ho : out_break_or_return Out_normal _ |- _ => inv Ho end.
    - match goal with Hb : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ Sskip Sbreak) _) _ _ _ _ |- _ =>
        destruct (Hiter1 _ _ _ _ Hb) as (-> & _ & Hnc1 & Hsn1 & Hunc1 & Hlx1 & Hlz1 & Hlnw1 & Hlw1) end.
      match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
      match goal with Hl2 : exec_stmt _ _ _ _ _ (Sloop _ Sskip) _ _ _ _ |- _ =>
        destruct (exec_wall_while_null _ _ _ _ _ _ _ _ _ Hsn1 Hl2) as (-> & -> & -> & ->) end.
      split; [rewrite !E0_left; reflexivity | split; [reflexivity |
        split; [exact Hnc1 | split; [exact Hunc1 | split; [exact Hlx1 | split; [exact Hlz1 | split; [exact Hlnw1 | exact Hlw1]]]]]]]. }
  step_seq_pair.
  - match goal with Hw : exec_stmt _ _ _ _ _ (Swhile _ _) _ _ _ Out_normal |- _ =>
      destruct (Hwhile_hit _ _ _ _ Hw) as (-> & _ & Hnc1 & Hunc1 & Hlx1 & Hlz1 & Hlnw1 & Hlw1) end.
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr; inv_eexpr end.
    rewrite Hnc1 in *; clean_some.
    match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; inv Hf end.
    match goal with Ho : outcome_result_value _ _ _ _ |- _ =>
      cbn [outcome_result_value fn_return SC.f_find_wall_collisions_from_list] in Ho;
      destruct Ho as [_ Hc]; cbn [Cop.sem_cast Cop.classify_cast tint] in Hc; inv Hc end.
    change (Int.add (Int.repr 0) (Int.repr 1)) with Int.one.
    split; [rewrite !E0_left; reflexivity | split; [reflexivity |
      split; [exact Hunc1 | split; [exact Hlx1 | split; [exact Hlz1 | split; [exact Hlnw1 | exact Hlw1]]]]]].
  - match goal with Hw : exec_stmt _ _ _ _ _ (Swhile _ _) _ _ _ _ |- _ =>
      destruct (Hwhile_hit _ _ _ _ Hw) as (_ & -> & _); contradiction end.
Qed.

(** **END-TO-END LINKED `ClightBigstep` NORTH CLIFF WALL PUSHOUT THEOREM**:
    Inside `jrb_linked_core lp`, whenever Mario takes a `|v| < 120` quarter-step
    (`OpPerformStepLoops`) into the detection band `[-50, 50]` of ANY north bay
    cliff wall (`Z_PROJ, nz > 0` or `X_PROJ, nx > 0`), `SC.f_find_wall_collisions_from_list`
    returns `vres = 1` AND writes pushed-out coordinates `(x', z')` to `data->x, data->z`
    satisfying **`B2R nx * B2R x' + B2R ny * B2R y_eff + B2R nz * B2R z' + B2R oo >= 49.5 > 49`**,
    strictly keeping Mario on the bay side and blocking entry to the `Y = -918`
    cave roof (`z <= -907`, where `d < -200`)! *)
Theorem op_north_cliff_wall_pushout_blocks_cave_roof :
  forall lp m b_cam b_nd o_nd b_sf o_sf b_data o_data
         (is_xproj : bool) (t : tri) x y z offY nx ny nz oo nw tr m' vres,
    jrb_linked_core lp ->
    b_data <> b_sf ->
    Ptrofs.unsigned o_data + 40 <= Ptrofs.max_unsigned ->
    0 <= nw < 4 ->
    t_type t = 0 ->
    Genv.find_symbol (globalenv lp) SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
    Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
    Mem.loadv Mint32 m (Vptr b_nd (Ptrofs.add o_nd (Ptrofs.repr 0))) = Some Vnullptr ->
    Mem.loadv Mint32 m (Vptr b_nd (Ptrofs.add o_nd (Ptrofs.repr 4))) = Some (Vptr b_sf o_sf) ->
    wall_surf_in_mem m b_sf o_sf t (if is_xproj then 8 else 0) nx ny nz oo ->
    Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 0)))  = Some (Vsingle x) ->
    Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 4)))  = Some (Vsingle y) ->
    Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 8)))  = Some (Vsingle z) ->
    Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 12))) = Some (Vsingle offY) ->
    Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 16))) = Some (Vsingle (f32_z 50)) ->
    Mem.loadv Mint16signed m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 22))) = Some (Vint (Int.repr nw)) ->
    let y_eff := Float32.add y offY in
    let off := wall_offset_f32 x y_eff z nx ny nz oo in
    is_finite 24 128 x = true -> is_finite 24 128 y_eff = true -> is_finite 24 128 z = true ->
    is_finite 24 128 nx = true -> is_finite 24 128 ny = true -> is_finite 24 128 nz = true ->
    is_finite 24 128 oo = true ->
    (Rabs (B2R 24 128 x) <= 8200)%R -> (Rabs (B2R 24 128 y_eff) <= 8200)%R -> (Rabs (B2R 24 128 z) <= 8200)%R ->
    (Rabs (B2R 24 128 nx) <= 1001 / 1000)%R -> (Rabs (B2R 24 128 ny) <= 1 / 1000)%R ->
    (Rabs (B2R 24 128 nz) <= 1001 / 1000)%R -> (Rabs (B2R 24 128 oo) <= 25000)%R ->
    (999 / 1000 <= B2R 24 128 nx * B2R 24 128 nx + B2R 24 128 nz * B2R 24 128 nz <= 1001 / 1000)%R ->
    (-50 <= B2R 24 128 off <= 50)%R ->
    Float32.cmp Clt y_eff (Float32.of_int (Int.repr (tri_min_y t))) = false ->
    Float32.cmp Cgt y_eff (Float32.of_int (Int.repr (tri_max_y t))) = false ->
    Float32.cmp Clt off (Float32.neg (f32_z 50)) = false ->
    Float32.cmp Cgt off (f32_z 50) = false ->
    (if is_xproj
     then Float32.cmp Cgt nx Float32.zero = true /\ wall_xproj_pos_edges_f32 z y_eff t
     else Float32.cmp Cgt nz Float32.zero = true /\ wall_zproj_pos_edges_f32 x y_eff t) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_wall_collisions_from_list)
      [Vptr b_nd o_nd; Vptr b_data o_data] tr m' vres ->
    tr = E0 /\ vres = Vint Int.one /\
    Mem.unchanged_on (fun b _ => b <> b_data) m m' /\
    exists x' z',
      Mem.loadv Mfloat32 m' (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 0))) = Some (Vsingle x') /\
      Mem.loadv Mfloat32 m' (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 8))) = Some (Vsingle z') /\
      is_finite 24 128 x' = true /\ is_finite 24 128 z' = true /\
      (B2R 24 128 nx * B2R 24 128 x' + B2R 24 128 ny * B2R 24 128 y_eff +
       B2R 24 128 nz * B2R 24 128 z' + B2R 24 128 oo >= 495 / 10)%R.
Proof.
  intros lp m b_cam b_nd o_nd b_sf o_sf b_data o_data
         is_xproj t x y z offY nx ny nz oo nw tr m' vres
         Hcore Hne_ds Hod_max Hnw Hty0 Hcam Hcam0 Hnd_nx Hnd_sf Hsf
         Hlx Hly Hlz Hlo Hlr Hlnw y_eff off
         Hfx Hfy Hfz Hfnx Hfny Hfnz Hfoo Hx Hy Hz Hnx Hny Hnz Hoo Hn2 Hoff_rng
         Hy_lo Hy_hi Hoff_lo Hoff_hi Hproj Hfun.
  pose proof (linked_core_cenv_has_sc lp Hcore) as HC.
  destruct (op_find_wall_collisions_from_list_singleton_hit
              (globalenv lp) m b_cam b_nd o_nd b_sf o_sf b_data o_data
              is_xproj t x y z offY nx ny nz oo nw tr m' vres
              HC Hne_ds Hod_max Hnw Hty0 Hcam Hcam0 Hnd_nx Hnd_sf Hsf
              Hlx Hly Hlz Hlo Hlr Hlnw Hy_lo Hy_hi Hoff_lo Hoff_hi Hproj Hfun)
    as (Htr & Hvres & Hunc & Hlx' & Hlz' & _ & _).
  destruct (f32_wall_pushout_restores_bay_side x y_eff z nx ny nz oo
              Hfx Hfy Hfz Hfnx Hfny Hfnz Hfoo Hx Hy Hz Hnx Hny Hnz Hoo Hn2 Hoff_rng)
    as (Hfx' & Hfz' & Hbay).
  split; [exact Htr | split; [exact Hvres | split; [exact Hunc |]]].
  exists (wall_pushout_x_f32 x nx (f32_z 50) off), (wall_pushout_z_f32 z nz (f32_z 50) off).
  repeat split; assumption.
Qed.

(* ======================================================================= *)
(* 5. Constructive Non-Vacuity Witness & Master Export Certificate         *)
(* ======================================================================= *)

Theorem op_north_cliff_wall_seal_nonvacuous :
  (exists lp,
     jrb_linked_core lp /\
     cenv_has_sc (globalenv lp) /\
     (exists b, Genv.find_symbol (globalenv lp) SC._find_wall_collisions_from_list = Some b /\
                Genv.find_funct_ptr (globalenv lp) b = Some (Internal SC.f_find_wall_collisions_from_list)) /\
     (exists b, Genv.find_symbol (globalenv lp) SC._find_wall_collisions = Some b /\
                Genv.find_funct_ptr (globalenv lp) b = Some (Internal SC.f_find_wall_collisions))) /\
  (* Concrete midpoint witnesses on core north cliff walls #159 and #196 *)
  wall_zproj_pos_checks_R nc_tri_159 (-4800)%R 2000%R /\
  wall_zproj_pos_checks_R nc_tri_196 4200%R 2000%R /\
  (* Concrete cave-roof point directly above Star 3 (-1800, -918, -1700) has d < -200 *)
  (tri_signed_dist_R nc_tri_412 (-1800)%R (-918)%R (-1700)%R < -200)%R.
Proof.
  split; [| split; [| split]].
  - destruct jrb_linked_core_inhabited as [lp Hcore].
    destruct (jrb_linked_core_resolves_wall_fns lp Hcore) as (HC & Hfwl & Hfw & _).
    exists lp. repeat split; assumption.
  - unfold wall_zproj_pos_checks_R, wall_2d_cross_R, nc_tri_159; cbn [t_v1 t_v2 t_v3]; repeat split; lra.
  - unfold wall_zproj_pos_checks_R, wall_2d_cross_R, nc_tri_196; cbn [t_v1 t_v2 t_v3]; repeat split; lra.
  - destruct (north_cliff_separates_cave_roof_by_200 (-1800)%R (-918)%R (-1700)%R ltac:(lra) ltac:(lra) ltac:(lra))
      as [[H _] | [[_ (_ & _ & H412)] | [[H _] | [[H _] | [[H _] | [[H _] | [H _]]]]]]]; try lra; exact H412.
Qed.

Record OpNorthCliffWallSealCertificate : Prop := mkOpNorthCliffWallSealCert {
  oncws_nonvacuous :
    (exists lp,
       jrb_linked_core lp /\
       cenv_has_sc (globalenv lp) /\
       (exists b, Genv.find_symbol (globalenv lp) SC._find_wall_collisions_from_list = Some b /\
                  Genv.find_funct_ptr (globalenv lp) b = Some (Internal SC.f_find_wall_collisions_from_list)) /\
       (exists b, Genv.find_symbol (globalenv lp) SC._find_wall_collisions = Some b /\
                  Genv.find_funct_ptr (globalenv lp) b = Some (Internal SC.f_find_wall_collisions))) /\
    wall_zproj_pos_checks_R nc_tri_159 (-4800)%R 2000%R /\
    wall_zproj_pos_checks_R nc_tri_196 4200%R 2000%R /\
    (tri_signed_dist_R nc_tri_412 (-1800)%R (-918)%R (-1700)%R < -200)%R;
  oncws_all23_certified :
    (forall idx, In idx north_cliff_all_ids ->
       exists t, In t jrb_area1_tris /\ t_idx t = idx /\
                 t_type t = 0 /\ tri_is_wall_b t = true /\ tri_max_y t = 4096) /\
    (forall t, In t north_cliff_N1_to_N7_tris -> In t jrb_area1_tris) /\
    (In cave_roof_301 jrb_area1_tris /\ In cave_roof_302 jrb_area1_tris /\
     tri_min_y cave_roof_301 = -918 /\ tri_max_y cave_roof_301 = -918 /\
     tri_min_y cave_roof_302 = -918 /\ tri_max_y cave_roof_302 = -918 /\
     tri_ny_sign_ceil cave_roof_301 = true /\ tri_ny_sign_floor cave_roof_301 = false /\
     tri_ny_sign_ceil cave_roof_302 = true /\ tri_ny_sign_floor cave_roof_302 = false);
  oncws_zero_seam_coverage :
    (forall x y : R, (-5762 <= x <= -3991)%R -> (1126 <= y <= 4096)%R ->
       wall_zproj_pos_checks_R nc_tri_158 x y \/ wall_zproj_pos_checks_R nc_tri_159 x y) /\
    (forall x y : R,
       ((-3991 <= x <= -3443)%R /\ (1126 - (102 / 548) * (x + 3991) <= y <= 4096)%R) \/
       ((-3443 <= x <= -705)%R /\ (1024 - (512 / 2738) * (x + 3443) <= y <= 4096)%R) ->
       wall_zproj_pos_checks_R nc_tri_162 x y \/
       wall_zproj_pos_checks_R nc_tri_161 x y \/
       wall_zproj_pos_checks_R nc_tri_412 x y) /\
    (forall x y : R, (-705 <= x <= 1136)%R ->
       (- (1023 / 1841) * (x + 705) <= y <= 4096)%R ->
       wall_zproj_pos_checks_R nc_tri_217 x y \/ wall_zproj_pos_checks_R nc_tri_218 x y) /\
    (forall x y : R, (1136 <= x <= 2350)%R ->
       (-1023 + (1023 / 1214) * (x - 1136) <= y <= 4096)%R ->
       wall_zproj_pos_checks_R nc_tri_213 x y \/ wall_zproj_pos_checks_R nc_tri_216 x y) /\
    (forall z y : R, (-112 <= z <= 1215)%R -> (0 <= y <= 4096)%R ->
       wall_xproj_pos_checks_R nc_tri_211 z y \/ wall_xproj_pos_checks_R nc_tri_212 z y) /\
    (forall x y : R, (3121 <= x <= 5221)%R -> (0 <= y <= 4096)%R ->
       wall_zproj_pos_checks_R nc_tri_196 x y \/ wall_zproj_pos_checks_R nc_tri_197 x y) /\
    (forall x y : R, (5221 <= x <= 7435)%R -> (0 <= y <= 4096)%R ->
       wall_zproj_pos_checks_R nc_tri_198 x y \/ wall_zproj_pos_checks_R nc_tri_215 x y);
  oncws_separates_cave_roof :
    forall x y z : R,
      (-4270 <= x <= 6481)%R -> (-918 <= y <= 4096)%R -> (z <= -907)%R ->
      ((-4270 <= x <= -3991)%R /\ (tri_signed_dist_R nc_tri_158 x y z < -200)%R) \/
      ((-3991 <= x <= -705)%R  /\ (tri_signed_dist_R nc_tri_161 x y z < -200)%R /\
                                  (tri_signed_dist_R nc_tri_162 x y z < -200)%R /\
                                  (tri_signed_dist_R nc_tri_412 x y z < -200)%R) \/
      ((-705  <= x <= 1136)%R  /\ (tri_signed_dist_R nc_tri_217 x y z < -200)%R) \/
      ((1136  <= x <= 2350)%R  /\ (tri_signed_dist_R nc_tri_213 x y z < -200)%R) \/
      ((2350  <= x <= 3121)%R  /\ (tri_signed_dist_R nc_tri_211 x y z < -200)%R) \/
      ((3121  <= x <= 5221)%R  /\ (tri_signed_dist_R nc_tri_196 x y z < -200)%R) \/
      ((5221  <= x <= 6481)%R  /\ (tri_signed_dist_R nc_tri_198 x y z < -200)%R);
  oncws_cell_buffer_50 :
    forall t sx sz,
      -8191 <= sx <= 8191 -> -8191 <= sz <= 8191 ->
      -8192 <= tri_min_x t <= 8192 -> -8192 <= tri_max_x t <= 8192 ->
      -8192 <= tri_min_z t <= 8192 -> -8192 <= tri_max_z t <= 8192 ->
      tri_min_x t - 50 <= sx <= tri_max_x t + 49 ->
      tri_min_z t - 50 <= sz <= tri_max_z t + 49 ->
      tri_in_cell (point_cell_index sx) (point_cell_index sz) t = true;
  oncws_qstep_inductive_seal :
    forall x0 y0 z0 vx vz ny_fl y1 nx ny nz oo : float32,
      is_finite 24 128 x0 = true -> is_finite 24 128 y0 = true -> is_finite 24 128 z0 = true ->
      is_finite 24 128 vx = true -> is_finite 24 128 vz = true ->
      is_finite 24 128 ny_fl = true -> is_finite 24 128 y1 = true ->
      is_finite 24 128 nx = true -> is_finite 24 128 ny = true -> is_finite 24 128 nz = true ->
      is_finite 24 128 oo = true ->
      (Rabs (B2R 24 128 x0) <= 8160)%R -> (Rabs (B2R 24 128 y0) <= 8000)%R ->
      (Rabs (B2R 24 128 z0) <= 8160)%R ->
      (Rabs (B2R 24 128 vx) < 120)%R -> (Rabs (B2R 24 128 vz) < 120)%R ->
      (Rabs (B2R 24 128 ny_fl) <= 1)%R ->
      (Rabs (B2R 24 128 y1 - B2R 24 128 y0) <= 200)%R ->
      (Rabs (B2R 24 128 nx) <= 1001 / 1000)%R -> (Rabs (B2R 24 128 ny) <= 1 / 1000)%R ->
      (Rabs (B2R 24 128 nz) <= 1001 / 1000)%R -> (Rabs (B2R 24 128 oo) <= 25000)%R ->
      (999 / 1000 <= B2R 24 128 nx * B2R 24 128 nx + B2R 24 128 nz * B2R 24 128 nz <= 1001 / 1000)%R ->
      (B2R 24 128 nx * B2R 24 128 x0 + B2R 24 128 ny * B2R 24 128 y0 +
       B2R 24 128 nz * B2R 24 128 z0 + B2R 24 128 oo >= 49)%R ->
      forall is_ground : bool,
        let x1 := if is_ground then OpMarioStep.f32_ground_intended x0 ny_fl vx else OpMarioStep.f32_air_intended x0 vx in
        let z1 := if is_ground then OpMarioStep.f32_ground_intended z0 ny_fl vz else OpMarioStep.f32_air_intended z0 vz in
        let off := wall_offset_f32 x1 y1 z1 nx ny nz oo in
        is_finite 24 128 x1 = true /\ is_finite 24 128 z1 = true /\
        is_finite 24 128 off = true /\ (B2R 24 128 off > 3)%R /\
        ((B2R 24 128 off > 50 /\
          B2R 24 128 nx * B2R 24 128 x1 + B2R 24 128 ny * B2R 24 128 y1 +
          B2R 24 128 nz * B2R 24 128 z1 + B2R 24 128 oo >= 49)%R \/
         ((-50 <= B2R 24 128 off <= 50)%R /\
          let x' := wall_pushout_x_f32 x1 nx (f32_z 50) off in
          let z' := wall_pushout_z_f32 z1 nz (f32_z 50) off in
          is_finite 24 128 x' = true /\ is_finite 24 128 z' = true /\
          (B2R 24 128 nx * B2R 24 128 x' + B2R 24 128 ny * B2R 24 128 y1 +
           B2R 24 128 nz * B2R 24 128 z' + B2R 24 128 oo >= 495 / 10)%R));
  oncws_op_clight_pushout :
    forall lp m b_cam b_nd o_nd b_sf o_sf b_data o_data
           (is_xproj : bool) (t : tri) x y z offY nx ny nz oo nw tr m' vres,
      jrb_linked_core lp ->
      b_data <> b_sf ->
      Ptrofs.unsigned o_data + 40 <= Ptrofs.max_unsigned ->
      0 <= nw < 4 -> t_type t = 0 ->
      Genv.find_symbol (globalenv lp) SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
      Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
      Mem.loadv Mint32 m (Vptr b_nd (Ptrofs.add o_nd (Ptrofs.repr 0))) = Some Vnullptr ->
      Mem.loadv Mint32 m (Vptr b_nd (Ptrofs.add o_nd (Ptrofs.repr 4))) = Some (Vptr b_sf o_sf) ->
      wall_surf_in_mem m b_sf o_sf t (if is_xproj then 8 else 0) nx ny nz oo ->
      Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 0)))  = Some (Vsingle x) ->
      Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 4)))  = Some (Vsingle y) ->
      Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 8)))  = Some (Vsingle z) ->
      Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 12))) = Some (Vsingle offY) ->
      Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 16))) = Some (Vsingle (f32_z 50)) ->
      Mem.loadv Mint16signed m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 22))) = Some (Vint (Int.repr nw)) ->
      let y_eff := Float32.add y offY in
      let off := wall_offset_f32 x y_eff z nx ny nz oo in
      is_finite 24 128 x = true -> is_finite 24 128 y_eff = true -> is_finite 24 128 z = true ->
      is_finite 24 128 nx = true -> is_finite 24 128 ny = true -> is_finite 24 128 nz = true ->
      is_finite 24 128 oo = true ->
      (Rabs (B2R 24 128 x) <= 8200)%R -> (Rabs (B2R 24 128 y_eff) <= 8200)%R -> (Rabs (B2R 24 128 z) <= 8200)%R ->
      (Rabs (B2R 24 128 nx) <= 1001 / 1000)%R -> (Rabs (B2R 24 128 ny) <= 1 / 1000)%R ->
      (Rabs (B2R 24 128 nz) <= 1001 / 1000)%R -> (Rabs (B2R 24 128 oo) <= 25000)%R ->
      (999 / 1000 <= B2R 24 128 nx * B2R 24 128 nx + B2R 24 128 nz * B2R 24 128 nz <= 1001 / 1000)%R ->
      (-50 <= B2R 24 128 off <= 50)%R ->
      Float32.cmp Clt y_eff (Float32.of_int (Int.repr (tri_min_y t))) = false ->
      Float32.cmp Cgt y_eff (Float32.of_int (Int.repr (tri_max_y t))) = false ->
      Float32.cmp Clt off (Float32.neg (f32_z 50)) = false ->
      Float32.cmp Cgt off (f32_z 50) = false ->
      (if is_xproj
       then Float32.cmp Cgt nx Float32.zero = true /\ wall_xproj_pos_edges_f32 z y_eff t
       else Float32.cmp Cgt nz Float32.zero = true /\ wall_zproj_pos_edges_f32 x y_eff t) ->
      eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_wall_collisions_from_list)
        [Vptr b_nd o_nd; Vptr b_data o_data] tr m' vres ->
      tr = E0 /\ vres = Vint Int.one /\
      Mem.unchanged_on (fun b _ => b <> b_data) m m' /\
      exists x' z',
        Mem.loadv Mfloat32 m' (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 0))) = Some (Vsingle x') /\
        Mem.loadv Mfloat32 m' (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 8))) = Some (Vsingle z') /\
        is_finite 24 128 x' = true /\ is_finite 24 128 z' = true /\
        (B2R 24 128 nx * B2R 24 128 x' + B2R 24 128 ny * B2R 24 128 y_eff +
         B2R 24 128 nz * B2R 24 128 z' + B2R 24 128 oo >= 495 / 10)%R
}.

Theorem op_north_cliff_wall_seal_certified : OpNorthCliffWallSealCertificate.
Proof.
  constructor.
  - exact op_north_cliff_wall_seal_nonvacuous.
  - exact north_cliff_all23_certified.
  - exact north_cliff_N1_to_N7_zero_seam_coverage.
  - exact north_cliff_separates_cave_roof_by_200.
  - exact cell_buffer_50_contains_point.
  - exact north_cliff_qstep_inductive_seal.
  - exact op_north_cliff_wall_pushout_blocks_cave_roof.
Qed.

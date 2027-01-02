(* ======================================================================= *)
(* OpMultiWallCornerSeal.v                                                 *)
(*                                                                         *)
(* Compact companion to `OpWallCollisionPushout` & `OpNorthCliffWallSeal`  *)
(* closing the MULTI-WALL / CORNER post-pushout geometric invariant over   *)
(* all 23 north bay cliff walls (`north_cliff_all_ids`) and all 535 JRB    *)
(* Area 1 static triangles (`jrb_area1_tris`):                             *)
(*                                                                         *)
(* 1. Exact `vm_compute` Pairwise Normal & Spatial-Cell Audit:             *)
(*    - `north_cliff_same_cell_hdot_gt_half`: across all 23x23 pairs of    *)
(*      north bay cliff walls sharing ANY spatial cell (or overlapping in  *)
(*      XZ+50), the exact horizontal normal dot product satisfies          *)
(*      `n_i ._{xz} n_j > 1/2 > 0` (actual min `+0.6578` on `(#158,#164)`).*)
(*    - `north_cliff_cz678_above_ground_walls_pure`: across ALL 535        *)
(*      triangles of `jrb_area1_tris`, every static wall sharing a cell    *)
(*      with any north cliff wall in `cz in {6,7,8}` is EITHER one of the  *)
(*      23 north cliff walls OR strictly underground (`tri_max_y <= -918`).*)
(*    - `north_cliff_xyz50_all_jrb_walls_hdot_gt_2_5`: across ALL 535 JRB  *)
(*      triangles, every static wall overlapping any north cliff wall in   *)
(*      `XYZ+50` has `n_nc ._{xz} n_other > 2/5 > 0` (actual min `+0.445`).*)
(*    - `north_cliff_cell_wall_count_bounds`: at most 4 above-ground walls *)
(*      in any `cz in {6,7,8}` north-cliff cell, and at most 16 walls in   *)
(*      any north-cliff cell across all `cz in [0,15]`.                    *)
(* 2. Flocq IEEE-754 Binary32 Multi-Wall Pushout Monotonicity (`NE` & `ZR`):*)
(*    - `f32_wall_push_coord_err_15000`: exact `<= 1/256` coordinate error *)
(*      up to `|c| <= 15000` (so iterating up to 32 walls from `|c|<=8192` *)
(*      never overflows `2^14 = 16384`).                                   *)
(*    - `f32_pushout_preserves_ref_dist`: any hitting wall `k` aligned     *)
(*      with reference wall `r` (`nx_r * nx_k + nz_r * nz_k >= 0`) keeps   *)
(*      `d_r(x', y, z') >= d_r(x, y, z) - 1/64` (and `w_ref` itself adds   *)
(*      `>= (999/1000) * (50 - off_r) - 1/64`).                            *)
(* 3. Full `ClightBigstep` Multi-Wall Corner Pushout Seal:                 *)
(*    - `exec_fwcfl_while_multi_aligned`: induction over arbitrary acyclic *)
(*      wall list `nodes` (`length nodes <= 32`) on `SC.f_find_wall_       *)
(*      collisions_from_list`'s `while` loop (`fwcfl_while`) in ANY order. *)
(*    - `op_fwcfl_multi_corner_seal` & `op_rwr_multi_corner_seal`: full    *)
(*      `ClightBigstep.eval_funcall` on `M.f_resolve_and_return_wall_      *)
(*      collisions` over `JRBLinkCore.jrb_linked_core lp`, proving that    *)
(*      even with multiple hitting walls in a corner (`|v| < 120`),        *)
(*      `pos[0], pos[2]` are written with `d_ref > 49 > 0 > -200` (never   *)
(*      pushed behind the cliff onto the `Y = -918` cave roof `z <= -907`).*)
(* 4. Constructive 2-Wall Corner Witness (`#196/#198` at `(5221, -669)`)   *)
(*    & Master Certificate `OpMultiWallCornerSealCertificate`.             *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool Lia Lra.
Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Float_prop
  IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require surface_collision mario mario_step.
From SM64.Proofs.Geometry Require Import JRBGeometry.
From SM64.Proofs.Linked Require Import JRBLinkCore OpSurfaceCollision
  OpMarioStep OpOutdoorsAndAirlockBridge OpNorthCliffWallSeal
  OpWallCollisionPushout.

Local Open Scope Z_scope.

Module SC := SM64.Generated.surface_collision.
Module M  := SM64.Generated.mario.
Module MS := SM64.Generated.mario_step.

(* ======================================================================= *)
(* 1. Exact `vm_compute` Pairwise Normal & Spatial-Cell Audit              *)
(* ======================================================================= *)

Definition sm64_clamp_cell (c : Z) : Z :=
  Z.max 0 (Z.min 15 c).

Definition tri_cell_min_x (t : tri) : Z :=
  sm64_clamp_cell ((tri_min_x t - 50 + 8192) / 1024).

Definition tri_cell_max_x (t : tri) : Z :=
  sm64_clamp_cell ((tri_max_x t + 50 + 8192) / 1024).

Definition tri_cell_min_z (t : tri) : Z :=
  sm64_clamp_cell ((tri_min_z t - 50 + 8192) / 1024).

Definition tri_cell_max_z (t : tri) : Z :=
  sm64_clamp_cell ((tri_max_z t + 50 + 8192) / 1024).

Definition tri_in_cell_b (t : tri) (cx cz : Z) : bool :=
  (tri_cell_min_x t <=? cx) && (cx <=? tri_cell_max_x t) &&
  (tri_cell_min_z t <=? cz) && (cz <=? tri_cell_max_z t).

Definition tri_shares_cell_b (t1 t2 : tri) : bool :=
  (Z.max (tri_cell_min_x t1) (tri_cell_min_x t2) <=? Z.min (tri_cell_max_x t1) (tri_cell_max_x t2)) &&
  (Z.max (tri_cell_min_z t1) (tri_cell_min_z t2) <=? Z.min (tri_cell_max_z t1) (tri_cell_max_z t2)).

Definition tri_overlaps_xyz50_b (t1 t2 : tri) : bool :=
  (tri_min_x t1 - 50 <=? tri_max_x t2 + 50) && (tri_min_x t2 - 50 <=? tri_max_x t1 + 50) &&
  (tri_min_z t1 - 50 <=? tri_max_z t2 + 50) && (tri_min_z t2 - 50 <=? tri_max_z t1 + 50) &&
  (tri_min_y t1 <=? tri_max_y t2) && (tri_min_y t2 <=? tri_max_y t1).

(** Exact integer certification that `(nx1*nx2 + nz1*nz2) / (|n1|*|n2|) > p/q`
    (`dot > 0 /\ q^2 * dot^2 > p^2 * m1^2 * m2^2`). *)
Definition tri_hdot_gt_ratio_b (p q : Z) (t1 t2 : tri) : bool :=
  let '(nx1, ny1, nz1) := tri_cross t1 in
  let '(nx2, ny2, nz2) := tri_cross t2 in
  let m1 := nx1 * nx1 + ny1 * ny1 + nz1 * nz1 in
  let m2 := nx2 * nx2 + ny2 * ny2 + nz2 * nz2 in
  let dot := nx1 * nx2 + nz1 * nz2 in
  (0 <? m1) && (0 <? m2) && (0 <? dot) && (p * p * m1 * m2 <? q * q * dot * dot).

Definition is_nc_id_b (id : Z) : bool :=
  existsb (Z.eqb id) north_cliff_all_ids.

Definition north_cliff_tris : list tri :=
  filter (fun t => is_nc_id_b (t_idx t)) jrb_area1_tris.

Definition jrb_static_walls : list tri :=
  filter tri_is_wall_b jrb_area1_tris.

Definition all_16_coords : list Z :=
  [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15].

Definition cz_678_coords : list Z := [6; 7; 8].

(** **AUDIT 1**: Across ALL `23 x 23` pairs of north bay cliff walls sharing
    ANY spatial cell `(cx, cz)`, `n_i ._{xz} n_j > 1/2 > 0`! *)
Lemma north_cliff_same_cell_hdot_gt_half_b :
  (Z.of_nat (length north_cliff_tris) =? 23) &&
  forallb (fun t1 =>
    forallb (fun t2 =>
      negb (tri_shares_cell_b t1 t2) || tri_hdot_gt_ratio_b 1 2 t1 t2)
      north_cliff_tris)
    north_cliff_tris = true.
Proof. vm_compute. reflexivity. Qed.

(** **AUDIT 2**: Across ALL 535 JRB Area 1 triangles, EVERY static wall
    sharing a cell `(cx, cz)` with ANY north cliff wall in `cz in {6, 7, 8}`
    is EITHER one of the 23 north cliff walls OR strictly underground
    (`tri_max_y <= -918`). *)
Lemma north_cliff_cz678_above_ground_walls_pure_b :
  forallb (fun cx =>
    forallb (fun cz =>
      negb (existsb (fun t => tri_in_cell_b t cx cz) north_cliff_tris) ||
      forallb (fun w =>
        negb (tri_in_cell_b w cx cz) ||
        is_nc_id_b (t_idx w) ||
        (tri_max_y w <=? -918))
        jrb_static_walls)
      cz_678_coords)
    all_16_coords = true.
Proof. vm_compute. reflexivity. Qed.

(** **AUDIT 3**: Across ALL 535 JRB Area 1 triangles (including `cz in {9,10}`),
    EVERY static wall overlapping ANY of the 23 north cliff walls in `XYZ+50`
    has strictly positive horizontal normal dot product `n_nc ._{xz} n_other > 2/5`! *)
Lemma north_cliff_xyz50_all_jrb_walls_hdot_gt_2_5_b :
  forallb (fun tnc =>
    forallb (fun w =>
      negb (tri_overlaps_xyz50_b tnc w) || tri_hdot_gt_ratio_b 2 5 tnc w)
      jrb_static_walls)
    north_cliff_tris = true.
Proof. vm_compute. reflexivity. Qed.

(** **AUDIT 4**: Spatial-cell wall-count upper bounds across ALL north-cliff cells:
    at most 4 above-ground walls in any `cz in {6,7,8}` north-cliff cell,
    and at most 16 static walls total in any north-cliff cell `(cx, cz)`. *)
Lemma north_cliff_cell_wall_count_bounds_b :
  forallb (fun cx =>
    forallb (fun cz =>
      negb (existsb (fun t => tri_in_cell_b t cx cz) north_cliff_tris) ||
      (Z.of_nat (length (filter (fun w => tri_in_cell_b w cx cz && negb (tri_max_y w <=? -918)) jrb_static_walls)) <=? 4))
      cz_678_coords)
    all_16_coords &&
  forallb (fun cx =>
    forallb (fun cz =>
      negb (existsb (fun t => tri_in_cell_b t cx cz) north_cliff_tris) ||
      (Z.of_nat (length (filter (fun w => tri_in_cell_b w cx cz) jrb_static_walls)) <=? 16))
      all_16_coords)
    all_16_coords = true.
Proof. vm_compute. reflexivity. Qed.

(** Soundness bridge from `tri_hdot_gt_ratio_b p q t1 t2 = true` to real-valued
    unit-normal dot product `(nx1*nx2 + nz1*nz2) / (|n1|*|n2|) > p / q > 0`. *)
Lemma tri_hdot_gt_ratio_sound : forall p q t1 t2,
  0 < p -> 0 < q ->
  tri_hdot_gt_ratio_b p q t1 t2 = true ->
  let '(nx1, ny1, nz1) := tri_cross t1 in
  let '(nx2, ny2, nz2) := tri_cross t2 in
  let mag1 := sqrt (IZR (nx1 * nx1 + ny1 * ny1 + nz1 * nz1)) in
  let mag2 := sqrt (IZR (nx2 * nx2 + ny2 * ny2 + nz2 * nz2)) in
  (0 < mag1)%R /\ (0 < mag2)%R /\
  (IZR p / IZR q < (IZR nx1 / mag1) * (IZR nx2 / mag2) + (IZR nz1 / mag1) * (IZR nz2 / mag2))%R.
Proof.
  intros p q t1 t2 Hp Hq Hb.
  unfold tri_hdot_gt_ratio_b in Hb.
  destruct (tri_cross t1) as [[nx1 ny1] nz1].
  destruct (tri_cross t2) as [[nx2 ny2] nz2].
  repeat rewrite Bool.andb_true_iff in Hb.
  destruct Hb as (((Hm1 & Hm2) & Hdot) & Hsq).
  apply Z.ltb_lt in Hm1. apply Z.ltb_lt in Hm2.
  apply Z.ltb_lt in Hdot. apply Z.ltb_lt in Hsq.
  set (m1 := nx1 * nx1 + ny1 * ny1 + nz1 * nz1) in *.
  set (m2 := nx2 * nx2 + ny2 * ny2 + nz2 * nz2) in *.
  set (dot := nx1 * nx2 + nz1 * nz2) in *.
  assert (Hrm1 : (0 < IZR m1)%R) by (apply IZR_lt; lia).
  assert (Hrm2 : (0 < IZR m2)%R) by (apply IZR_lt; lia).
  assert (Hsm1 : (0 < sqrt (IZR m1))%R) by (apply sqrt_lt_R0; exact Hrm1).
  assert (Hsm2 : (0 < sqrt (IZR m2))%R) by (apply sqrt_lt_R0; exact Hrm2).
  split; [exact Hsm1 |]. split; [exact Hsm2 |].
  assert (Hrp : (0 < IZR p)%R) by (apply IZR_lt; lia).
  assert (Hrq : (0 < IZR q)%R) by (apply IZR_lt; lia).
  assert (Hrd : (0 < IZR dot)%R) by (apply IZR_lt; lia).
  assert (HsqR : (IZR p * IZR p * IZR m1 * IZR m2 < IZR q * IZR q * IZR dot * IZR dot)%R).
  { apply IZR_lt in Hsq. rewrite !mult_IZR in Hsq. exact Hsq. }
  assert (Hms1 : (sqrt (IZR m1) * sqrt (IZR m1) = IZR m1)%R) by (apply sqrt_sqrt; lra).
  assert (Hms2 : (sqrt (IZR m2) * sqrt (IZR m2) = IZR m2)%R) by (apply sqrt_sqrt; lra).
  assert (Hsm12 : (0 < sqrt (IZR m1) * sqrt (IZR m2))%R) by nra.
  assert (Hprod : (IZR p * (sqrt (IZR m1) * sqrt (IZR m2)) < IZR q * IZR dot)%R).
  { assert (Hlhs_pos : (0 <= IZR p * (sqrt (IZR m1) * sqrt (IZR m2)))%R) by nra.
    assert (Hrhs_pos : (0 <= IZR q * IZR dot)%R) by nra.
    assert (Hsq_lt : ((IZR p * (sqrt (IZR m1) * sqrt (IZR m2))) *
                      (IZR p * (sqrt (IZR m1) * sqrt (IZR m2))) <
                      (IZR q * IZR dot) * (IZR q * IZR dot))%R).
    { replace ((IZR p * (sqrt (IZR m1) * sqrt (IZR m2))) *
               (IZR p * (sqrt (IZR m1) * sqrt (IZR m2))))%R
        with (IZR p * IZR p * (sqrt (IZR m1) * sqrt (IZR m1)) * (sqrt (IZR m2) * sqrt (IZR m2)))%R by ring.
      replace ((IZR q * IZR dot) * (IZR q * IZR dot))%R
        with (IZR q * IZR q * IZR dot * IZR dot)%R by ring.
      rewrite Hms1, Hms2. exact HsqR. }
    nra. }
  assert (Hdot_eq : (IZR dot = IZR nx1 * IZR nx2 + IZR nz1 * IZR nz2)%R)
    by (unfold dot; rewrite plus_IZR, !mult_IZR; reflexivity).
  replace ((IZR nx1 / sqrt (IZR m1)) * (IZR nx2 / sqrt (IZR m2)) +
           (IZR nz1 / sqrt (IZR m1)) * (IZR nz2 / sqrt (IZR m2)))%R
    with (IZR dot / (sqrt (IZR m1) * sqrt (IZR m2)))%R
    by (rewrite Hdot_eq; field; split; lra).
  unfold Rdiv.
  apply Rmult_lt_reg_r with (r := (IZR q * (sqrt (IZR m1) * sqrt (IZR m2)))%R); [nra |].
  replace (IZR p * / IZR q * (IZR q * (sqrt (IZR m1) * sqrt (IZR m2))))%R
    with (IZR p * (sqrt (IZR m1) * sqrt (IZR m2)))%R by (field; lra).
  replace (IZR dot * / (sqrt (IZR m1) * sqrt (IZR m2)) * (IZR q * (sqrt (IZR m1) * sqrt (IZR m2))))%R
    with (IZR q * IZR dot)%R by (field; split; lra).
  exact Hprod.
Qed.

Theorem north_cliff_same_cell_hdot_gt_half :
  forall t1 t2,
    In t1 north_cliff_tris ->
    In t2 north_cliff_tris ->
    tri_shares_cell_b t1 t2 = true ->
    let '(nx1, ny1, nz1) := tri_cross t1 in
    let '(nx2, ny2, nz2) := tri_cross t2 in
    let mag1 := sqrt (IZR (nx1 * nx1 + ny1 * ny1 + nz1 * nz1)) in
    let mag2 := sqrt (IZR (nx2 * nx2 + ny2 * ny2 + nz2 * nz2)) in
    (1 / 2 < (IZR nx1 / mag1) * (IZR nx2 / mag2) + (IZR nz1 / mag1) * (IZR nz2 / mag2))%R.
Proof.
  intros t1 t2 H1 H2 Hsh.
  pose proof north_cliff_same_cell_hdot_gt_half_b as Hchk.
  apply Bool.andb_true_iff in Hchk. destruct Hchk as [_ Hall].
  rewrite forallb_forall in Hall. specialize (Hall t1 H1).
  rewrite forallb_forall in Hall. specialize (Hall t2 H2).
  rewrite Hsh in Hall. cbn [negb orb] in Hall.
  pose proof (tri_hdot_gt_ratio_sound 1 2 t1 t2 ltac:(lia) ltac:(lia) Hall) as Hs.
  destruct (tri_cross t1) as [[nx1 ny1] nz1].
  destruct (tri_cross t2) as [[nx2 ny2] nz2].
  exact (proj2 (proj2 Hs)).
Qed.

Theorem north_cliff_xyz50_all_jrb_walls_hdot_gt_2_5 :
  forall tnc w,
    In tnc north_cliff_tris ->
    In w jrb_static_walls ->
    tri_overlaps_xyz50_b tnc w = true ->
    let '(nx1, ny1, nz1) := tri_cross tnc in
    let '(nx2, ny2, nz2) := tri_cross w in
    let mag1 := sqrt (IZR (nx1 * nx1 + ny1 * ny1 + nz1 * nz1)) in
    let mag2 := sqrt (IZR (nx2 * nx2 + ny2 * ny2 + nz2 * nz2)) in
    (2 / 5 < (IZR nx1 / mag1) * (IZR nx2 / mag2) + (IZR nz1 / mag1) * (IZR nz2 / mag2))%R.
Proof.
  intros tnc w H1 H2 Hov.
  pose proof north_cliff_xyz50_all_jrb_walls_hdot_gt_2_5_b as Hall.
  rewrite forallb_forall in Hall. specialize (Hall tnc H1).
  rewrite forallb_forall in Hall. specialize (Hall w H2).
  rewrite Hov in Hall. cbn [negb orb] in Hall.
  pose proof (tri_hdot_gt_ratio_sound 2 5 tnc w ltac:(lia) ltac:(lia) Hall) as Hs.
  destruct (tri_cross tnc) as [[nx1 ny1] nz1].
  destruct (tri_cross w) as [[nx2 ny2] nz2].
  exact (proj2 (proj2 Hs)).
Qed.

(* ======================================================================= *)
(* 2. Flocq IEEE-754 Binary32 Multi-Wall Pushout Monotonicity (NE & ZR)    *)
(* ======================================================================= *)

Local Open Scope R_scope.

Local Notation f32_R x := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

(** Extended coordinate error bound (`<= 1/256` up to `|c| <= 15000 < 2^14 - 403`)
    so iterating up to 32 aligned wall pushouts from `|c0| <= 8192` stays
    strictly inside `2^14 = 16384` without extra range hypotheses. *)
Lemma f32_wall_push_coord_err_15000 :
  forall rm c nc rad off,
    f32_fin c -> f32_fin nc -> f32_fin rad -> f32_fin off ->
    Rabs (f32_R c)   <= 15000 ->
    Rabs (f32_R nc)  <= 1001 / 1000 ->
    Rabs (f32_R rad) <= 200 ->
    Rabs (f32_R off) <= 200 ->
    let c' := f32_wall_push_coord rm c nc rad off in
    f32_fin c' /\
    Rabs (f32_R c' - (f32_R c + f32_R nc * (f32_R rad - f32_R off))) <= 1 / 256.
Proof.
  intros rm c nc rad off Hfc Hfnc Hfrad Hfoff Hc Hnc Hrad Hoff c'.
  destruct wcp_bpow_vals as (H9 & H14 & _ & _ & Hm14 & Hm9 & _ & _).
  assert (Hsub_b : Rabs (f32_R rad - f32_R off) <= Raux.bpow Zaux.radix2 9).
  { rewrite H9. apply Rabs_le_inv in Hrad. apply Rabs_le_inv in Hoff. apply Rabs_le; lra. }
  destruct (f32_sub_rm_err rm 9 rad off ltac:(lia) Hfrad Hfoff Hsub_b) as [Hfsub Hesub].
  set (df := f32_sub_rm rm rad off) in *.
  change (9 - 23)%Z with (-14)%Z in Hesub. rewrite Hm14 in Hesub.
  assert (Hdf_b : Rabs (f32_R df) <= 401)
    by (apply Rabs_le_inv in Hesub; apply Rabs_le_inv in Hrad; apply Rabs_le_inv in Hoff; apply Rabs_le; lra).
  assert (Hmul_b : Rabs (f32_R nc * f32_R df) <= Raux.bpow Zaux.radix2 9)
    by (rewrite Rabs_mult, H9; pose proof (Rabs_pos (f32_R nc)); pose proof (Rabs_pos (f32_R df)); nra).
  destruct (f32_mul_rm_err rm 9 nc df ltac:(lia) Hfnc Hfsub Hmul_b) as [Hfmul Hemul].
  set (pr := f32_mul_rm rm nc df) in *.
  change (9 - 23)%Z with (-14)%Z in Hemul. rewrite Hm14 in Hemul.
  assert (Hpr_b : Rabs (f32_R pr) <= 403).
  { apply Rabs_le_inv in Hemul.
    assert (H1 : Rabs (f32_R nc * f32_R df) <= 402)
      by (rewrite Rabs_mult; pose proof (Rabs_pos (f32_R nc)); pose proof (Rabs_pos (f32_R df)); nra).
    apply Rabs_le_inv in H1. apply Rabs_le; lra. }
  assert (Hadd_b : Rabs (f32_R c + f32_R pr) <= Raux.bpow Zaux.radix2 14)
    by (rewrite H14; eapply Rle_trans; [apply Rabs_triang | lra]).
  destruct (f32_add_rm_err rm 14 c pr ltac:(lia) Hfc Hfmul Hadd_b) as [Hfadd Headd].
  change (14 - 23)%Z with (-9)%Z in Headd. rewrite Hm9 in Headd.
  split; [exact Hfadd |].
  assert (Hnc_esub : Rabs (f32_R nc * (f32_R df - (f32_R rad - f32_R off))) <= (1001 / 1000) * (1 / 16384))
    by (rewrite Rabs_mult; pose proof (Rabs_pos (f32_R nc)); pose proof (Rabs_pos (f32_R df - (f32_R rad - f32_R off))); nra).
  apply Rabs_le_inv in Headd. apply Rabs_le_inv in Hemul. apply Rabs_le_inv in Hnc_esub.
  apply Rabs_le.
  unfold c', f32_wall_push_coord. fold df pr.
  assert (Heq : f32_R (f32_add_rm rm c pr) - (f32_R c + f32_R nc * (f32_R rad - f32_R off)) =
                (f32_R (f32_add_rm rm c pr) - (f32_R c + f32_R pr)) +
                (f32_R pr - f32_R nc * f32_R df) +
                f32_R nc * (f32_R df - (f32_R rad - f32_R off))) by ring.
  rewrite Heq. lra.
Qed.

(** Single-wall pushout monotonicity with respect to a reference north-cliff
    plane `(nx_r, ny_r, nz_r, oo_r)` under BOTH `mode_NE` and `mode_ZR`:
    any hitting wall `(nx_k, nz_k)` with `nx_r * nx_k + nz_r * nz_k >= 0`
    changes each coordinate by `<= 101` and preserves `d_ref` up to at most
    `1/64` binary32 rounding (`d_ref' >= d_ref + dot * (50 - off_k) - 1/64`). *)
Theorem f32_pushout_preserves_ref_dist :
  forall rm nx_r ny_r nz_r oo_r y_r nx_k nz_k rad off_k dx dz,
    f32_fin dx -> f32_fin dz -> f32_fin nx_k -> f32_fin nz_k ->
    f32_fin rad -> f32_fin off_k ->
    Rabs nx_r <= 1001 / 1000 ->
    Rabs nz_r <= 1001 / 1000 ->
    Rabs (f32_R dx) <= 15000 ->
    Rabs (f32_R dz) <= 15000 ->
    Rabs (f32_R nx_k) <= 1001 / 1000 ->
    Rabs (f32_R nz_k) <= 1001 / 1000 ->
    f32_R rad = 50 ->
    -50 <= f32_R off_k <= 50 ->
    let dx' := f32_wall_push_coord rm dx nx_k rad off_k in
    let dz' := f32_wall_push_coord rm dz nz_k rad off_k in
    let d0  := nx_r * f32_R dx  + ny_r * y_r + nz_r * f32_R dz  + oo_r in
    let d1  := nx_r * f32_R dx' + ny_r * y_r + nz_r * f32_R dz' + oo_r in
    f32_fin dx' /\ f32_fin dz' /\
    Rabs (f32_R dx' - f32_R dx) <= 101 /\
    Rabs (f32_R dz' - f32_R dz) <= 101 /\
    d0 + (nx_r * f32_R nx_k + nz_r * f32_R nz_k) * (50 - f32_R off_k) - 1 / 64 <= d1.
Proof.
  intros rm nx_r ny_r nz_r oo_r y_r nx_k nz_k rad off_k dx dz
    Hfdx Hfdz Hfnx Hfnz Hfrad Hfoff Hnxr Hnzr Hdx Hdz Hnxk Hnzk Hrad Hoff dx' dz' d0 d1.
  assert (Hrad_b : Rabs (f32_R rad) <= 200) by (rewrite Hrad, Rabs_pos_eq; lra).
  assert (Hoff_b : Rabs (f32_R off_k) <= 200) by (apply Rabs_le; lra).
  destruct (f32_wall_push_coord_err_15000 rm dx nx_k rad off_k Hfdx Hfnx Hfrad Hfoff Hdx Hnxk Hrad_b Hoff_b)
    as [Hfdx' Hex].
  destruct (f32_wall_push_coord_err_15000 rm dz nz_k rad off_k Hfdz Hfnz Hfrad Hfoff Hdz Hnzk Hrad_b Hoff_b)
    as [Hfdz' Hez].
  fold dx' in Hfdx', Hex. fold dz' in Hfdz', Hez.
  rewrite Hrad in Hex, Hez.
  apply Rabs_le_inv in Hex. apply Rabs_le_inv in Hez.
  apply Rabs_le_inv in Hnxk. apply Rabs_le_inv in Hnzk.
  apply Rabs_le_inv in Hnxr. apply Rabs_le_inv in Hnzr.
  split; [exact Hfdx' |]. split; [exact Hfdz' |].
  split; [apply Rabs_le; nra |].
  split; [apply Rabs_le; nra |].
  assert (Hdiff : d1 - d0 =
                    (nx_r * f32_R nx_k + nz_r * f32_R nz_k) * (50 - f32_R off_k) +
                    nx_r * (f32_R dx' - (f32_R dx + f32_R nx_k * (50 - f32_R off_k))) +
                    nz_r * (f32_R dz' - (f32_R dz + f32_R nz_k * (50 - f32_R off_k))))
    by (unfold d0, d1; ring).
  nra.
Qed.

Local Transparent Float32.cmp Float32.compare.

Lemma wcp_cmp_false_to_range_50 : forall off,
  f32_fin off ->
  Float32.cmp Clt off (Float32.neg WCP_F32_50) = false ->
  Float32.cmp Cgt off WCP_F32_50 = false ->
  -50 <= f32_R off <= 50.
Proof.
  intros off Hfin Hlt Hgt.
  assert (Hfin_p : f32_fin WCP_F32_50) by (vm_compute; reflexivity).
  assert (Hfin_n : f32_fin (Float32.neg WCP_F32_50)) by (vm_compute; reflexivity).
  assert (Hr_p : f32_R WCP_F32_50 = 50) by (unfold WCP_F32_50; vm_compute; lra).
  assert (Hr_n : f32_R (Float32.neg WCP_F32_50) = -50) by (unfold WCP_F32_50; vm_compute; lra).
  unfold Float32.cmp, Float32.compare in Hlt, Hgt.
  rewrite (Binary.Bcompare_correct 24 128 off (Float32.neg WCP_F32_50) Hfin Hfin_n), Hr_n in Hlt.
  rewrite (Binary.Bcompare_correct 24 128 off WCP_F32_50 Hfin Hfin_p), Hr_p in Hgt.
  cbn [cmp_of_comparison] in Hlt, Hgt.
  split.
  - destruct (Rcompare_spec (f32_R off) (-50)); [discriminate | lra | lra].
  - destruct (Rcompare_spec (f32_R off) 50); [lra | lra | discriminate].
Qed.

(* ======================================================================= *)
(* 3. Full `ClightBigstep` Multi-Wall Corner Seal                          *)
(* ======================================================================= *)

(** Wall alignment predicate: every wall `ws` in `nodes` is finite/unit-bounded
    and horizontally aligned (`nx_r * nx_ws + nz_r * nz_ws >= 0`) with the
    reference north-cliff wall `w_ref`. By `north_cliff_same_cell_hdot_gt_half`
    and `north_cliff_cz678_above_ground_walls_pure_b`, ALL above-ground walls
    in cells `cz in {6, 7, 8}` sharing a cell with any of the 23 north cliff
    walls satisfy `dot > 1/2 > 0` (and ALL JRB walls overlapping in `XYZ+50`
    satisfy `dot > 2/5 > 0`). *)
Definition wall_aligned_with_ref (w_ref ws : WallSurfaceData) : Prop :=
  f32_fin (ws_nx ws) /\ f32_fin (ws_ny ws) /\ f32_fin (ws_nz ws) /\ f32_fin (ws_oo ws) /\
  Rabs (f32_R (ws_nx ws)) <= 1001 / 1000 /\
  Rabs (f32_R (ws_ny ws)) <= 1001 / 1000 /\
  Rabs (f32_R (ws_nz ws)) <= 1001 / 1000 /\
  Rabs (f32_R (ws_oo ws)) <= 25000 /\
  0 <= f32_R (ws_nx w_ref) * f32_R (ws_nx ws) + f32_R (ws_nz w_ref) * f32_R (ws_nz ws).

(** Core `ClightBigstep` induction over `fwcfl_while` on an ARBITRARY acyclic
    multi-wall list `nodes` (`length nodes <= 32`) in ANY order:
    - Tracks exact accumulated `(dx', dz')` and `d_ref(dx', y, dz')`;
    - Every aligned wall preserves `d_ref` up to at most `1/64` binary32 rounding;
    - Whenever `w_ref` appears anywhere in `nodes` and hits at `(x, y, z)`,
      `d_ref` is boosted by `>= (999/1000) * (50 - off_ref) - (length nodes)/64`! *)
Lemma exec_fwcfl_while_multi_aligned :
  forall ge nodes v_sn le m b_cd o_cd b_cam w_ref x y z dx0 dy0 dz0 nw0 nc t le' m' out,
    OpSurfaceCollision.cenv_has_sc ge ->
    (Ptrofs.unsigned o_cd + 40 <= Ptrofs.modulus)%Z ->
    b_cam <> b_cd ->
    Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
    Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
    wall_node_list_in_mem m b_cd v_sn nodes ->
    (length nodes <= 32)%nat ->
    f32_fin x -> f32_fin y -> f32_fin z ->
    f32_fin dx0 -> f32_fin dz0 ->
    Rabs (f32_R x) <= 8192 -> Rabs (f32_R y) <= 8192 -> Rabs (f32_R z) <= 8192 ->
    Rabs (f32_R dx0) <= 15000 - 101 * INR (length nodes) ->
    Rabs (f32_R dz0) <= 15000 - 101 * INR (length nodes) ->
    Rabs (f32_R (ws_nx w_ref)) <= 1001 / 1000 ->
    Rabs (f32_R (ws_nz w_ref)) <= 1001 / 1000 ->
    999 / 1000 <= f32_R (ws_nx w_ref) * f32_R (ws_nx w_ref) +
                  f32_R (ws_nz w_ref) * f32_R (ws_nz w_ref) ->
    (forall b_sn b_s ws, In (b_sn, b_s, ws) nodes -> wall_aligned_with_ref w_ref ws) ->
    le ! SC._surfaceNode = Some v_sn ->
    le ! SC._data = Some (Vptr b_cd o_cd) ->
    le ! SC._x = Some (Vsingle x) ->
    le ! SC._y = Some (Vsingle y) ->
    le ! SC._z = Some (Vsingle z) ->
    le ! SC._radius = Some (Vsingle WCP_F32_50) ->
    le ! SC._numCols = Some (Vint nc) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz0) ->
    (0 <= nw0 <= 4)%Z ->
    Mem.loadv Mint16signed m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr nw0)) ->
    exec_stmt function_entry2 ge empty_env le m fwcfl_while t le' m' out ->
    let d_ref (px pz : R) :=
      f32_R (ws_nx w_ref) * px + f32_R (ws_ny w_ref) * f32_R y +
      f32_R (ws_nz w_ref) * pz + f32_R (ws_oo w_ref) in
    let off_ref := f32_wall_offset BinarySingleNaN.mode_NE
                     (ws_nx w_ref) (ws_ny w_ref) (ws_nz w_ref) (ws_oo w_ref) x y z in
    t = E0 /\ out = Out_normal /\
    Mem.unchanged_on (fun b _ => b <> b_cd) m m' /\
    exists (nhits : Z) (dx' dz' : float32),
      (0 <= nhits <= Z.of_nat (length nodes))%Z /\
      le' ! SC._numCols = Some (Vint (Int.add nc (Int.repr nhits))) /\
      let nw' := Z.min 4 (nw0 + nhits) in
      Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx') /\
      Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
      Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz') /\
      Mem.loadv Mint16signed m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr nw')) /\
      (nw' > nw0 ->
        exists b_hit,
          In b_hit (map (fun p => snd (fst p)) nodes) /\
          Mem.loadv Mptr m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * (nw' - 1))))) =
            Some (Vptr b_hit Ptrofs.zero))%Z /\
      (forall k, (0 <= k < nw0)%Z ->
        Mem.loadv Mptr m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * k)))) =
        Mem.loadv Mptr m  (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * k))))) /\
      f32_fin dx' /\ f32_fin dz' /\
      Rabs (f32_R dx' - f32_R dx0) <= 101 * INR (length nodes) /\
      Rabs (f32_R dz' - f32_R dz0) <= 101 * INR (length nodes) /\
      d_ref (f32_R dx0) (f32_R dz0) - (1 / 64) * INR (length nodes) <= d_ref (f32_R dx') (f32_R dz') /\
      ((exists b_sn_r b_s_r, In (b_sn_r, b_s_r, w_ref) nodes) ->
       wall_surf_hits_f32 w_ref x y z WCP_F32_50 ->
       (nhits >= 1)%Z /\
       d_ref (f32_R dx0) (f32_R dz0) + (999 / 1000) * (50 - f32_R off_ref) - (1 / 64) * INR (length nodes)
         <= d_ref (f32_R dx') (f32_R dz')).
Proof.
  intros ge nodes. induction nodes as [| [[b_sn b_s] ws] rest IH].
  - intros v_sn le m b_cd o_cd b_cam w_ref x y z dx0 dy0 dz0 nw0 nc t le' m' out
      Hc Ho Hcam_neq Hsym_cam Lcam Hlst Hlen Hfx Hfy Hfz Hfdx0 Hfdz0 Hx Hy Hz Hdx0 Hdz0
      Hnxr Hnzr Hunit Hall Hsn Hdata Hlx Hly Hlz Hlr Hlnc Ldx Ldy Ldz Hnw0 Lnw Hexec d_ref off_ref.
    inversion Hlst; subst.
    destruct (exec_fwcfl_while_nil _ _ _ _ _ _ _ Hsn Hexec) as (-> & -> & -> & ->).
    split; [reflexivity |]. split; [reflexivity |]. split; [apply Mem.unchanged_on_refl |].
    exists 0%Z, dx0, dz0.
    split; [cbn [length]; lia |].
    split; [change (Int.repr 0) with Int.zero; rewrite Int.add_zero; exact Hlnc |].
    cbv zeta. assert (Hmin : Z.min 4 (nw0 + 0) = nw0) by lia. rewrite Hmin.
    split; [exact Ldx |]. split; [exact Ldy |]. split; [exact Ldz |]. split; [exact Lnw |].
    split; [intros Hgt; lia |]. split; [intros; reflexivity |].
    split; [exact Hfdx0 |]. split; [exact Hfdz0 |].
    cbn [length INR].
    split; [replace (f32_R dx0 - f32_R dx0) with 0 by ring; rewrite Rabs_R0; lra |].
    split; [replace (f32_R dz0 - f32_R dz0) with 0 by ring; rewrite Rabs_R0; lra |].
    split; [lra |].
    intros (? & ? & Hin) _; destruct Hin.
  - intros v_sn le m b_cd o_cd b_cam w_ref x y z dx0 dy0 dz0 nw0 nc t le' m' out
      Hc Ho Hcam_neq Hsym_cam Lcam Hlst Hlen Hfx Hfy Hfz Hfdx0 Hfdz0 Hx Hy Hz Hdx0 Hdz0
      Hnxr Hnzr Hunit Hall Hsn Hdata Hlx Hly Hlz Hlr Hlnc Ldx Ldy Ldz Hnw0 Lnw Hexec d_ref off_ref.
    inversion Hlst as [| b_sn' b_s' ws' v_next' rest' Hsn_cd Hs_cd Lnext Lsurf Hws Hrest]; subst.
    assert (Hlen_r : (length rest <= 32)%nat) by (cbn [length] in Hlen; lia).
    assert (Hlen_S : INR (length ((b_sn, b_s, ws) :: rest)) = 1 + INR (length rest))
      by (cbn [length]; rewrite S_INR; lra).
    destruct (exec_fwcfl_while_step_ptr _ _ _ _ _ _ _ _ Hsn Hexec)
      as (t1 & t2 & le1 & m1 & out1 & -> & Hbody & Hcont).
    destruct (exec_fwcfl_body_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                Hc Ho Hsn_cd Hs_cd Hsn Hdata Hlx Hly Hlz Hlr Hlnc
                Lnext Lsurf Hws Ldx Ldy Ldz Hnw0 Lnw Hbody)
      as (Ht1 & Hsn1 & Hdata1 & Hlx1 & Hly1 & Hlz1 & Hlr1 & Hunch1 & Hbranch & Hforce).
    rewrite Ht1, E0_left in *.
    assert (Hloop : exec_stmt function_entry2 ge empty_env le1 m1 fwcfl_while t2 le' m' out).
    { destruct Hcont as [[_ Hl] | (Hnn & Hnc' & _)].
      - exact Hl.
      - destruct Hbranch as [[Hoc _] | [Hon _]]; [exfalso; exact (Hnc' Hoc) | exfalso; exact (Hnn Hon)]. }
    assert (Lcam1 : Mem.loadv Mint16signed m1 (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero))
      by (cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hunch1 | intros; exact Hcam_neq | exact Lcam]).
    assert (Hrest1 : wall_node_list_in_mem m1 b_cd v_next' rest)
      by (eapply wall_node_list_unchanged; [exact Hunch1 | exact Hrest]).
    assert (Hall_r : forall b_sn0 b_s0 ws0, In (b_sn0, b_s0, ws0) rest -> wall_aligned_with_ref w_ref ws0)
      by (intros a b c Hin; apply (Hall a b c); right; exact Hin).
    destruct (Hall b_sn b_s ws (or_introl eq_refl))
      as (Hfnx_w & Hfny_w & Hfnz_w & Hfoo_w & Hnx_w & Hny_w & Hnz_w & Hoo_w & Hdot_w).
    destruct wcp_f32_constants_exact as (_ & _ & Hf50 & Hr50 & _ & _).
    destruct Hbranch as [(Hoc & -> & Hlnc1) | (Hon & Hclt & Hcgt & Hlnc1 & Ldx1 & Ldy1 & Ldz1 & Lnw1 & Lw_new & Lw_old)].
    + (* Head wall skipped: (dx0, dz0) unchanged *)
      assert (Hdx0_r : Rabs (f32_R dx0) <= 15000 - 101 * INR (length rest)) by (rewrite Hlen_S in Hdx0; lra).
      assert (Hdz0_r : Rabs (f32_R dz0) <= 15000 - 101 * INR (length rest)) by (rewrite Hlen_S in Hdz0; lra).
      destruct (IH v_next' le1 m b_cd o_cd b_cam w_ref x y z dx0 dy0 dz0 nw0 nc t2 le' m' out
                  Hc Ho Hcam_neq Hsym_cam Lcam1 Hrest1 Hlen_r Hfx Hfy Hfz Hfdx0 Hfdz0 Hx Hy Hz Hdx0_r Hdz0_r
                  Hnxr Hnzr Hunit Hall_r Hsn1 Hdata1 Hlx1 Hly1 Hlz1 Hlr1 Hlnc1 Ldx Ldy Ldz Hnw0 Lnw Hloop)
        as (-> & -> & Hunch2 & nh_r & dx' & dz' & Hnh_r & Hnc_f & Ldx' & Ldy' & Ldz' & Lnw' & Lw' & Lw_pres &
            Hfdx' & Hfdz' & Hmx' & Hmz' & Hd_gen & Hd_ref).
      split; [reflexivity |]. split; [reflexivity |]. split; [exact Hunch2 |].
      exists nh_r, dx', dz'.
      split; [cbn [length]; lia |]. split; [exact Hnc_f |].
      split; [exact Ldx' |]. split; [exact Ldy' |]. split; [exact Ldz' |]. split; [exact Lnw' |].
      split; [intro Hgt; destruct (Lw' Hgt) as (bh & Hin & Lbh); exists bh; split; [right; exact Hin | exact Lbh] |].
      split; [exact Lw_pres |].
      split; [exact Hfdx' |]. split; [exact Hfdz' |].
      rewrite Hlen_S.
      split; [lra |]. split; [lra |]. split; [unfold d_ref in *; lra |].
      intros (bsnr & bsr & Hin) Hhit_r.
      destruct Hin as [Heq | Hin_r].
      * injection Heq as <- <- <-.
        pose proof (Hforce b_cam Hsym_cam Lcam Hhit_r) as Hcontra. congruence.
      * destruct (Hd_ref (ex_intro _ bsnr (ex_intro _ bsr Hin_r)) Hhit_r) as [Hnh1 Hd1].
        split; [exact Hnh1 | unfold d_ref, off_ref in *; lra].
    + (* Head wall HIT: pushout applied with off_ws in [-50, 50] *)
      set (off_ws := f32_wall_offset BinarySingleNaN.mode_NE (ws_nx ws) (ws_ny ws) (ws_nz ws) (ws_oo ws) x y z) in *.
      set (dx1 := f32_wall_push_coord BinarySingleNaN.mode_NE dx0 (ws_nx ws) WCP_F32_50 off_ws) in *.
      set (dz1 := f32_wall_push_coord BinarySingleNaN.mode_NE dz0 (ws_nz ws) WCP_F32_50 off_ws) in *.
      set (nw1 := if Z_lt_dec nw0 4 then (nw0 + 1)%Z else nw0) in *.
      destruct (f32_wall_offset_error_bound BinarySingleNaN.mode_NE
                  (ws_nx ws) (ws_ny ws) (ws_nz ws) (ws_oo ws) x y z
                  Hfnx_w Hfny_w Hfnz_w Hfoo_w Hfx Hfy Hfz Hnx_w Hny_w Hnz_w Hx Hy Hz Hoo_w)
        as [Hf_off _].
      fold off_ws in Hf_off.
      pose proof (wcp_cmp_false_to_range_50 off_ws Hf_off Hclt Hcgt) as Hoff_rng.
      assert (Hdx0_15 : Rabs (f32_R dx0) <= 15000) by (pose proof (pos_INR (length ((b_sn, b_s, ws) :: rest))); lra).
      assert (Hdz0_15 : Rabs (f32_R dz0) <= 15000) by (pose proof (pos_INR (length ((b_sn, b_s, ws) :: rest))); lra).
      destruct (f32_pushout_preserves_ref_dist BinarySingleNaN.mode_NE
                  (f32_R (ws_nx w_ref)) (f32_R (ws_ny w_ref)) (f32_R (ws_nz w_ref)) (f32_R (ws_oo w_ref))
                  (f32_R y) (ws_nx ws) (ws_nz ws) WCP_F32_50 off_ws dx0 dz0
                  Hfdx0 Hfdz0 Hfnx_w Hfnz_w Hf50 Hf_off Hnxr Hnzr Hdx0_15 Hdz0_15 Hnx_w Hnz_w Hr50 Hoff_rng)
        as (Hfdx1 & Hfdz1 & Hstep_x & Hstep_z & Hd_step).
      fold dx1 dz1 in Hfdx1, Hfdz1, Hstep_x, Hstep_z, Hd_step.
      assert (Hdx1_r : Rabs (f32_R dx1) <= 15000 - 101 * INR (length rest)).
      { apply Rabs_le_inv in Hdx0. apply Rabs_le_inv in Hstep_x. rewrite Hlen_S in Hdx0. apply Rabs_le; lra. }
      assert (Hdz1_r : Rabs (f32_R dz1) <= 15000 - 101 * INR (length rest)).
      { apply Rabs_le_inv in Hdz0. apply Rabs_le_inv in Hstep_z. rewrite Hlen_S in Hdz0. apply Rabs_le; lra. }
      assert (Hnw1_rng : (0 <= nw1 <= 4)%Z) by (unfold nw1; destruct (Z_lt_dec nw0 4); lia).
      destruct (IH v_next' le1 m1 b_cd o_cd b_cam w_ref x y z dx1 dy0 dz1 nw1 (Int.add nc Int.one) t2 le' m' out
                  Hc Ho Hcam_neq Hsym_cam Lcam1 Hrest1 Hlen_r Hfx Hfy Hfz Hfdx1 Hfdz1 Hx Hy Hz Hdx1_r Hdz1_r
                  Hnxr Hnzr Hunit Hall_r Hsn1 Hdata1 Hlx1 Hly1 Hlz1 Hlr1 Hlnc1 Ldx1 Ldy1 Ldz1 Hnw1_rng Lnw1 Hloop)
        as (-> & -> & Hunch2 & nh_r & dx' & dz' & Hnh_r & Hnc_f & Ldx' & Ldy' & Ldz' & Lnw' & Lw' & Lw_pres &
            Hfdx' & Hfdz' & Hmx' & Hmz' & Hd_gen & Hd_ref).
      assert (Hmin_eq : Z.min 4 (nw1 + nh_r) = Z.min 4 (nw0 + (1 + nh_r)))
        by (unfold nw1; destruct (Z_lt_dec nw0 4); lia).
      split; [reflexivity |]. split; [reflexivity |].
      split; [eapply Mem.unchanged_on_trans; [exact Hunch1 | exact Hunch2] |].
      exists (1 + nh_r)%Z, dx', dz'.
      split; [cbn [length]; lia |].
      split; [rewrite Hnc_f, Int.add_assoc; f_equal; f_equal; f_equal;
              change Int.one with (Int.repr 1); unfold Int.add;
              rewrite !Int.unsigned_repr by (change Int.max_unsigned with 4294967295%Z; lia); reflexivity |].
      rewrite <- Hmin_eq.
      split; [exact Ldx' |]. split; [exact Ldy' |]. split; [exact Ldz' |]. split; [exact Lnw' |].
      split.
      * intro Hgt.
        destruct (Z_gt_dec (Z.min 4 (nw1 + nh_r)) nw1) as [Hgt1 | Hle1].
        -- destruct (Lw' Hgt1) as (bh & Hin & Lbh).
           exists bh; split; [right; exact Hin | exact Lbh].
        -- assert (Hnw0_lt : (0 <= nw0 < 4)%Z) by (unfold nw1 in *; destruct (Z_lt_dec nw0 4); lia).
           assert (Hnw_eq : Z.min 4 (nw1 + nh_r) = nw1) by lia.
           assert (Hnw1_eq : nw1 = (nw0 + 1)%Z) by (unfold nw1; destruct (Z_lt_dec nw0 4); lia).
           exists b_s; split; [left; reflexivity |].
           rewrite Hnw_eq, Hnw1_eq. replace (nw0 + 1 - 1)%Z with nw0 by lia.
           rewrite (Lw_pres nw0 ltac:(lia)). exact (Lw_new Hnw0_lt).
      * split.
        { intros k Hk. rewrite (Lw_pres k ltac:(unfold nw1; destruct (Z_lt_dec nw0 4); lia)).
          apply Lw_old; lia. }
        split; [exact Hfdx' |]. split; [exact Hfdz' |].
        rewrite Hlen_S.
        split; [apply Rabs_le_inv in Hmx'; apply Rabs_le_inv in Hstep_x; apply Rabs_le; lra |].
        split; [apply Rabs_le_inv in Hmz'; apply Rabs_le_inv in Hstep_z; apply Rabs_le; lra |].
        assert (Hmul_dot : 0 <= (f32_R (ws_nx w_ref) * f32_R (ws_nx ws) + f32_R (ws_nz w_ref) * f32_R (ws_nz ws)) * (50 - f32_R off_ws)) by nra.
        split; [unfold d_ref in *; lra |].
        intros (bsnr & bsr & Hin) Hhit_r.
        split; [lia |].
        destruct Hin as [Heq | Hin_r].
        -- injection Heq as -> -> ->.
           unfold d_ref, off_ws, off_ref in *.
           assert (Hmul_u : (999 / 1000) * (50 - f32_R (f32_wall_offset BinarySingleNaN.mode_NE (ws_nx w_ref) (ws_ny w_ref) (ws_nz w_ref) (ws_oo w_ref) x y z)) <=
                            (f32_R (ws_nx w_ref) * f32_R (ws_nx w_ref) + f32_R (ws_nz w_ref) * f32_R (ws_nz w_ref)) *
                            (50 - f32_R (f32_wall_offset BinarySingleNaN.mode_NE (ws_nx w_ref) (ws_ny w_ref) (ws_nz w_ref) (ws_oo w_ref) x y z))) by nra.
           lra.
        -- destruct (Hd_ref (ex_intro _ bsnr (ex_intro _ bsr Hin_r)) Hhit_r) as [_ Hd1].
           unfold d_ref, off_ref in *. lra.
Qed.

(** Full `ClightBigstep.eval_funcall` multi-wall corner theorem on
    `SC.f_find_wall_collisions_from_list` with `rad = 50.0f`. *)
Theorem op_fwcfl_multi_corner_seal :
  forall ge m v_sn nodes b_cd o_cd b_cam w_ref dx0 dy0 dz0 offY nw0 t m' vres,
    OpSurfaceCollision.cenv_has_sc ge ->
    (Ptrofs.unsigned o_cd + 40 <= Ptrofs.modulus)%Z ->
    b_cam <> b_cd ->
    Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
    Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
    wall_node_list_in_mem m b_cd v_sn nodes ->
    (length nodes <= 32)%nat ->
    let y_eff := Float32.add dy0 offY in
    f32_fin dx0 -> f32_fin y_eff -> f32_fin dz0 ->
    Rabs (f32_R dx0) <= 8192 -> Rabs (f32_R y_eff) <= 8192 -> Rabs (f32_R dz0) <= 8192 ->
    Rabs (f32_R (ws_nx w_ref)) <= 1001 / 1000 ->
    Rabs (f32_R (ws_nz w_ref)) <= 1001 / 1000 ->
    999 / 1000 <= f32_R (ws_nx w_ref) * f32_R (ws_nx w_ref) +
                  f32_R (ws_nz w_ref) * f32_R (ws_nz w_ref) ->
    (forall b_sn b_s ws, In (b_sn, b_s, ws) nodes -> wall_aligned_with_ref w_ref ws) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 12))) = Some (Vsingle offY) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 16))) = Some (Vsingle WCP_F32_50) ->
    (0 <= nw0 <= 4)%Z ->
    Mem.loadv Mint16signed m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr nw0)) ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_wall_collisions_from_list)
      [v_sn; Vptr b_cd o_cd] t m' vres ->
    let d_ref (px pz : R) :=
      f32_R (ws_nx w_ref) * px + f32_R (ws_ny w_ref) * f32_R y_eff +
      f32_R (ws_nz w_ref) * pz + f32_R (ws_oo w_ref) in
    let off_ref := f32_wall_offset BinarySingleNaN.mode_NE
                     (ws_nx w_ref) (ws_ny w_ref) (ws_nz w_ref) (ws_oo w_ref) dx0 y_eff dz0 in
    t = E0 /\ Mem.unchanged_on (fun b _ => b <> b_cd) m m' /\
    exists (nhits : Z) (dx' dz' : float32),
      (0 <= nhits <= Z.of_nat (length nodes))%Z /\
      vres = Vint (Int.repr nhits) /\
      let nw' := Z.min 4 (nw0 + nhits) in
      Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx') /\
      Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
      Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz') /\
      Mem.loadv Mint16signed m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr nw')) /\
      (nw' > nw0 ->
        exists b_hit,
          In b_hit (map (fun p => snd (fst p)) nodes) /\
          Mem.loadv Mptr m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * (nw' - 1))))) =
            Some (Vptr b_hit Ptrofs.zero))%Z /\
      f32_fin dx' /\ f32_fin dz' /\
      d_ref (f32_R dx0) (f32_R dz0) - (1 / 64) * INR (length nodes) <= d_ref (f32_R dx') (f32_R dz') /\
      ((exists b_sn_r b_s_r, In (b_sn_r, b_s_r, w_ref) nodes) ->
       wall_surf_hits_f32 w_ref dx0 y_eff dz0 WCP_F32_50 ->
       (nhits >= 1)%Z /\
       d_ref (f32_R dx0) (f32_R dz0) + (999 / 1000) * (50 - f32_R off_ref) - (1 / 64) * INR (length nodes)
         <= d_ref (f32_R dx') (f32_R dz')).
Proof.
  intros ge m v_sn nodes b_cd o_cd b_cam w_ref dx0 dy0 dz0 offY nw0 t m' vres
    Hc Ho Hcam_neq Hsym_cam Lcam Hlst Hlen y_eff Hfdx0 Hfye Hfdz0 Hx Hy Hz Hnxr Hnzr Hunit Hall
    Ldx Ldy Ldz Loff Lrad Hnw0 Lnw Hfun d_ref off_ref.
  destruct (exec_fwcfl_prelude _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Ho Ldx Ldy Ldz Loff Lrad Hfun)
    as (le0 & le1 & out_w & Hsn & Hdata & Hlx & Hly & Hlz & Hlr & Hlnc & Hwhile & Hret).
  assert (Hrad50 : (if Float32.cmp Cgt WCP_F32_50 WCP_F32_200 then WCP_F32_200 else WCP_F32_50) = WCP_F32_50)
    by (vm_compute; reflexivity).
  rewrite Hrad50 in Hlr.
  assert (HlenR : INR (length nodes) <= 32) by (replace 32 with (INR 32) by (cbn; lra); apply le_INR; exact Hlen).
  assert (Hdx0_15 : Rabs (f32_R dx0) <= 15000 - 101 * INR (length nodes)) by lra.
  assert (Hdz0_15 : Rabs (f32_R dz0) <= 15000 - 101 * INR (length nodes)) by lra.
  destruct (exec_fwcfl_while_multi_aligned _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              Hc Ho Hcam_neq Hsym_cam Lcam Hlst Hlen Hfdx0 Hfye Hfdz0 Hfdx0 Hfdz0 Hx Hy Hz
              Hdx0_15 Hdz0_15 Hnxr Hnzr Hunit Hall Hsn Hdata Hlx Hly Hlz Hlr Hlnc Ldx Ldy Ldz Hnw0 Lnw Hwhile)
    as (-> & -> & Hunch & nhits & dx' & dz' & Hnh & Hnc_f & Ldx' & Ldy' & Ldz' & Lnw' & Lw' & _ &
        Hfdx' & Hfdz' & _ & _ & Hd_gen & Hd_ref).
  destruct Hret as [(_ & v_ret & Hvr & Hcs) | [Hcontra _]]; [| exfalso; exact (Hcontra eq_refl)].
  rewrite Hnc_f in Hvr. injection Hvr as <-. rewrite Int.add_zero_l in Hcs.
  change (Cop.sem_cast (Vint (Int.repr nhits)) tint tint m') with (Some (Vint (Int.repr nhits))) in Hcs.
  injection Hcs as <-.
  split; [reflexivity |]. split; [exact Hunch |].
  exists nhits, dx', dz'.
  split; [exact Hnh |]. split; [reflexivity |].
  split; [exact Ldx' |]. split; [exact Ldy' |]. split; [exact Ldz' |]. split; [exact Lnw' |].
  split; [exact Lw' |]. split; [exact Hfdx' |]. split; [exact Hfdz' |].
  split; [exact Hd_gen | exact Hd_ref].
Qed.

(** **END-TO-END LINKED MULTI-WALL CORNER SEAL THEOREM** over `JRBLinkCore.jrb_linked_core lp`:
    Starting on the bay side `d_ref >= 0` of any north bay cliff wall `w_ref`,
    after taking ANY airborne quarter-step `(x1, z1) = (f32_air_intended px vx, f32_air_intended pz vz)`
    with `|v| < 120` into ANY spatial cell `(cx, cz)` containing an arbitrary acyclic
    multi-wall list `nodes` (`length nodes <= 32`) of horizontally aligned walls
    (`n_ref ._{xz} n_k >= 0`, certified `> 1/2` across all 23 north cliff walls sharing a cell):
    - If `50 < f32_R off_ref`, Mario is already strictly bay-side (`49 < d_in`);
    - Otherwise (`-50 <= f32_R off_ref <= 50`), when `w_ref` is in `nodes` and Mario lies
      within `w_ref`'s Y/projection bounds, running `M.f_resolve_and_return_wall_collisions`
      on `[pos, offY, 50.0f]` across ALL walls in `nodes` (in ANY list order!):
      1. returns non-null `Vptr b_hit Ptrofs.zero` with `b_hit` in `nodes`,
      2. writes pushed `(dx', dy0, dz')` back to `pos[0..2]`,
      3. satisfies **`49 < d_ref(dx', y_eff, dz')`** (specifically `>= 49.15 > 49 > 0 > -200`!),
      4. NEVER pushes Mario behind the north cliff onto the `Y = -918` cave roof (`z <= -907`)! *)
Theorem op_rwr_multi_corner_seal :
  forall lp m b_pos o_pos b_dyn b_stat b_nc b_cam v_stat nodes w_ref
         px y0 pz vx vz dy0 offY sx sz t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    let ge := globalenv lp in
    let x1 := OpMarioStep.f32_air_intended px vx in
    let z1 := OpMarioStep.f32_air_intended pz vz in
    let y_eff := Float32.add dy0 offY in
    let d_ref (px_r pz_r : R) :=
      f32_R (ws_nx w_ref) * px_r + f32_R (ws_ny w_ref) * f32_R y_eff +
      f32_R (ws_nz w_ref) * pz_r + f32_R (ws_oo w_ref) in
    let off_ref := f32_wall_offset BinarySingleNaN.mode_NE
                     (ws_nx w_ref) (ws_ny w_ref) (ws_nz w_ref) (ws_oo w_ref) x1 y_eff z1 in
    (Ptrofs.unsigned o_pos + 12 <= Ptrofs.modulus)%Z ->
    b_nc <> b_pos ->
    Mem.valid_block m b_nc ->
    (length nodes <= 16)%nat ->
    Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol ge SC._gStaticSurfacePartition = Some b_stat ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
    Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
    Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle x1) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle z1) ->
    OpSurfaceCollision.f32_to_s16_Z x1 = Some sx ->
    OpSurfaceCollision.f32_to_s16_Z z1 = Some sz ->
    (-8192 < sx < 8192)%Z -> (-8192 < sz < 8192)%Z ->
    let cx := ((sx + 8192) / 1024)%Z in
    let cz := ((sz + 8192) / 1024)%Z in
    Mem.loadv Mptr m (Vptr b_dyn (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some Vnullptr ->
    Mem.loadv Mptr m (Vptr b_stat (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some v_stat ->
    (forall b_cd, ~ Mem.valid_block m b_cd -> wall_node_list_in_mem m b_cd v_stat nodes) ->
    (forall b_sn b_s ws, In (b_sn, b_s, ws) nodes -> wall_aligned_with_ref w_ref ws) ->
    (exists b_sn_r b_s_r, In (b_sn_r, b_s_r, w_ref) nodes) ->
    f32_fin px -> f32_fin pz -> f32_fin vx -> f32_fin vz -> f32_fin y_eff ->
    f32_fin (ws_nx w_ref) -> f32_fin (ws_ny w_ref) -> f32_fin (ws_nz w_ref) -> f32_fin (ws_oo w_ref) ->
    Rabs (f32_R px) <= 8192 -> Rabs (f32_R pz) <= 8192 ->
    f32_R vx * f32_R vx + f32_R vz * f32_R vz < 120 * 120 ->
    Rabs (f32_R x1) <= 8192 -> Rabs (f32_R y_eff) <= 8192 -> Rabs (f32_R z1) <= 8192 ->
    Rabs (f32_R (ws_nx w_ref)) <= 1001 / 1000 ->
    Rabs (f32_R (ws_ny w_ref)) <= 1001 / 1000 ->
    Rabs (f32_R (ws_nz w_ref)) <= 1001 / 1000 ->
    999 / 1000 <= f32_R (ws_nx w_ref) * f32_R (ws_nx w_ref) +
                  f32_R (ws_nz w_ref) * f32_R (ws_nz w_ref) <= 1001 / 1000 ->
    Rabs (f32_R (ws_oo w_ref)) <= 25000 ->
    0 <= f32_R (ws_nx w_ref) * f32_R px + f32_R (ws_ny w_ref) * y0 +
         f32_R (ws_nz w_ref) * f32_R pz + f32_R (ws_oo w_ref) ->
    Rabs (f32_R (ws_ny w_ref) * (f32_R y_eff - y0)) <= 15 ->
    ws_type w_ref <> WCP_SURFACE_CAMERA_BOUNDARY ->
    ws_type w_ref <> WCP_SURFACE_VANISH_CAP_WALLS ->
    Float32.cmp Clt y_eff (Float32.of_int (Int.repr (ws_lowerY w_ref))) = false ->
    Float32.cmp Cgt y_eff (Float32.of_int (Int.repr (ws_upperY w_ref))) = false ->
    wall_proj_passes_f32 w_ref x1 y_eff z1 ->
    eval_funcall function_entry2 ge m (Internal M.f_resolve_and_return_wall_collisions)
      [Vptr b_pos o_pos; Vsingle offY; Vsingle WCP_F32_50] t m' vres ->
    (50 < f32_R off_ref /\ 49 < d_ref (f32_R x1) (f32_R z1)) \/
    (t = E0 /\
     Mem.unchanged_on (fun b _ => b <> b_pos /\ b <> b_nc) m m' /\
     exists (dx' dz' : float32) (b_hit : block),
       vres = Vptr b_hit Ptrofs.zero /\
       In b_hit (map (fun p => snd (fst p)) nodes) /\
       Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx') /\
       Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
       Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz') /\
       f32_fin dx' /\ f32_fin dz' /\
       49 < d_ref (f32_R dx') (f32_R dz')).
Proof.
  intros lp m b_pos o_pos b_dyn b_stat b_nc b_cam v_stat nodes w_ref
    px y0 pz vx vz dy0 offY sx sz t m' vres Hcore ge x1 z1 y_eff d_ref off_ref
    Ho Hnc_pos Hvb_nc Hlen Hsym_dyn Hsym_stat Hsym_nc Hsym_cam Lcam Lp0 Lp1 Lp2
    Hsx Hsz Hsxb Hszb cx cz Ldyn Lstat Hlst_all Hall Href_in
    Hfpx Hfpz Hfvx Hfvz Hfye Hfnx Hfny Hfnz Hfoo
    Hpx_b Hpz_b Hv_sq Hx1_b Hye_b Hz1_b Hnx Hny Hnz Hunit Hoo Hd0 Hdy
    Hnt1 Hnt2 Hyl Hyu Hproj Hfun.
  set (le_x := PTree.set MS._t'17 (Vsingle vx) (PTree.set MS._t'16 (Vsingle px) (PTree.empty val))).
  set (le_z := PTree.set MS._t'17 (Vsingle vz) (PTree.set MS._t'16 (Vsingle pz) (PTree.empty val))).
  destruct (OpOutdoorsAndAirlockBridge.op_air_intended_qstep_disp_bound
              ge empty_env le_x le_z Mem.empty px pz vx vz
              Hfpx Hfpz Hfvx Hfvz Hpx_b Hpz_b Hv_sq
              ltac:(unfold le_x; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity)
              ltac:(unfold le_x; rewrite PTree.gss; reflexivity)
              ltac:(unfold le_z; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity)
              ltac:(unfold le_z; rewrite PTree.gss; reflexivity))
    as (_ & _ & Hfx1 & Hfz1 & _ & _ & Hqstep30).
  fold x1 z1 in Hfx1, Hfz1, Hqstep30.
  assert (Hqstep31 : (f32_R x1 - f32_R px) * (f32_R x1 - f32_R px) +
                     (f32_R z1 - f32_R pz) * (f32_R z1 - f32_R pz) < 31 * 31) by lra.
  destruct wcp_f32_constants_exact as (_ & _ & Hf50 & Hr50 & _ & _).
  destruct (generic_wall_no_tunneling_lt_120 BinarySingleNaN.mode_NE
              (ws_nx w_ref) (ws_ny w_ref) (ws_nz w_ref) (ws_oo w_ref)
              (f32_R px) y0 (f32_R pz) x1 y_eff z1 WCP_F32_50
              Hfnx Hfny Hfnz Hfoo Hfx1 Hfye Hfz1 Hf50
              Hnx Hny Hnz Hunit Hoo Hx1_b Hye_b Hz1_b Hr50 Hd0 Hqstep31 Hdy)
    as (Hfoff & _ & _ & [Hfar | (Hrng & _)]).
  - left. exact Hfar.
  - right.
    destruct (wcp_f32_cmp_range_50 off_ref Hfoff Hrng) as [Hclt Hcgt].
    assert (Hhit_r : wall_surf_hits_f32 w_ref x1 y_eff z1 WCP_F32_50)
      by (unfold wall_surf_hits_f32; repeat split; assumption).
    destruct (f32_wall_offset_error_bound BinarySingleNaN.mode_NE
                (ws_nx w_ref) (ws_ny w_ref) (ws_nz w_ref) (ws_oo w_ref) x1 y_eff z1
                Hfnx Hfny Hfnz Hfoo Hfx1 Hfye Hfz1 Hnx Hny Hnz Hx1_b Hye_b Hz1_b Hoo)
      as [_ Hoff_err].
    fold off_ref in Hoff_err. apply Rabs_le_inv in Hoff_err.
    assert (HlenR : INR (length nodes) <= 16) by (replace 16 with (INR 16) by (cbn; lra); apply le_INR; exact Hlen).
    assert (Hlen32 : (length nodes <= 32)%nat) by lia.
    pose proof (jrb_core_has_sc_cenv lp Hcore) as Hc.
    pose proof (JRBLinkCore.jrb_core_resolves_find_wall_collisions lp Hcore) as Hfwc_res.
    pose proof (JRBLinkCore.jrb_core_resolves_find_wall_collisions_from_list lp Hcore) as Hfl_res.
    destruct (exec_rwr_with_fwc_spec ge m b_pos o_pos x1 dy0 z1 offY WCP_F32_50 b_nc t m' vres
                (fun _ _ _ dx' dz' bh _ =>
                  In bh (map (fun p => snd (fst p)) nodes) /\
                  f32_fin dx' /\ f32_fin dz' /\ 49 < d_ref (f32_R dx') (f32_R dz'))
                Hc Ho Hnc_pos Hfwc_res Lp0 Lp1 Lp2)
      as (-> & Hunch & _ & _ & _ & dx' & dz' & b_hit & Hres & Lp0' & Lp1' & Lp2' & (Hin_b & Hfdx' & Hfdz' & Hd49)).
    + intros b_cd m_pre t_c m_post v_c Hfresh Hunch_pre Lx Ly Lz Lo Lr Hfc.
      assert (Hdyn_neq : b_dyn <> b_cd) by (intros ->; exact (Hfresh (wcp_load_valid_block _ _ _ _ _ Ldyn))).
      assert (Hstat_neq : b_stat <> b_cd) by (intros ->; exact (Hfresh (wcp_load_valid_block _ _ _ _ _ Lstat))).
      assert (Hcam_neq : b_cam <> b_cd) by (intros ->; exact (Hfresh (wcp_load_valid_block _ _ _ _ _ Lcam))).
      assert (Hnc_neq : b_nc <> b_cd) by (intros ->; exact (Hfresh Hvb_nc)).
      assert (Lcam_p : Mem.loadv Mint16signed m_pre (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero))
        by (cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hunch_pre | intros; exact Hcam_neq | exact Lcam]).
      assert (Ldyn_p : Mem.loadv Mptr m_pre (Vptr b_dyn (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some Vnullptr)
        by (cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hunch_pre | intros; exact Hdyn_neq | exact Ldyn]).
      assert (Lstat_p : Mem.loadv Mptr m_pre (Vptr b_stat (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some v_stat)
        by (cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hunch_pre | intros; exact Hstat_neq | exact Lstat]).
      assert (Hlst_p : wall_node_list_in_mem m_pre b_cd v_stat nodes)
        by (eapply wall_node_list_unchanged; [exact Hunch_pre | exact (Hlst_all b_cd Hfresh)]).
      assert (Ho0 : (Ptrofs.unsigned Ptrofs.zero + 40 <= Ptrofs.modulus)%Z)
        by (rewrite Ptrofs.unsigned_zero; change Ptrofs.modulus with 4294967296%Z; lia).
      rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 0)) in Lx.
      rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 4)) in Ly.
      rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 8)) in Lz.
      rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 12)) in Lo.
      rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 16)) in Lr.
      destruct (exec_fwc_inbounds_to_static_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  Hc Ho0 Hdyn_neq Hstat_neq Hnc_neq Hsym_dyn Hsym_stat Hsym_nc Hfl_res
                  Lx Ly Lz Lo Lr Hsx Hsz Hsxb Hszb Ldyn_p Lstat_p Hfc)
        as (m1 & m3 & ist & _ & Hunch1 & Ldx1 & Ldy1 & Ldz1 & Loff1 & Lrad1 & Lnw1 & Hfc_s & -> & Hunch3).
      assert (Lcam1 : Mem.loadv Mint16signed m1 (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero))
        by (cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hunch1 | intros; exact Hcam_neq | exact Lcam_p]).
      assert (Hlst1 : wall_node_list_in_mem m1 b_cd v_stat nodes)
        by (eapply wall_node_list_unchanged; [exact Hunch1 | exact Hlst_p]).
      assert (H04 : (0 <= 0 <= 4)%Z) by lia.
      destruct (op_fwcfl_multi_corner_seal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  Hc Ho0 Hcam_neq Hsym_cam Lcam1 Hlst1 Hlen32 Hfx1 Hfye Hfz1 Hx1_b Hye_b Hz1_b
                  Hnx Hnz (proj1 Hunit) Hall Ldx1 Ldy1 Ldz1 Loff1 Lrad1 H04 Lnw1 Hfc_s)
        as (-> & Hunch2 & nhits & dx1 & dz1 & Hnh & Hres_s & Ldx3 & Ldy3 & Ldz3 & Lnw3 & Lw3 &
            Hfdx1 & Hfdz1 & _ & Hboost).
      destruct (Hboost Href_in Hhit_r) as [Hnh1 Hd_post].
      assert (Hnw_gt : (Z.min 4 (0 + nhits) > 0)%Z) by lia.
      destruct (Lw3 Hnw_gt) as (b_hit & Hin_hit & Lbh3).
      injection Hres_s as ->.
      assert (Hunch_all : Mem.unchanged_on (fun b _ => b <> b_cd /\ b <> b_nc) m_pre m_post).
      { eapply Mem.unchanged_on_trans.
        - eapply Mem.unchanged_on_implies; [exact Hunch1 | intros b _ [H1 _] _; exact H1].
        - eapply Mem.unchanged_on_trans.
          + eapply Mem.unchanged_on_implies; [exact Hunch2 | intros b _ [H1 _] _; exact H1].
          + eapply Mem.unchanged_on_implies; [exact Hunch3 | intros b _ [_ H2] _; exact H2]. }
      assert (Hcd_neq_nc : b_cd <> b_nc) by (exact (not_eq_sym Hnc_neq)).
      rewrite !Ptrofs.add_zero_l in Ldx3, Ldy3, Ldz3, Lnw3, Lbh3.
      split; [reflexivity |]. split; [exact Hunch_all |].
      exists nhits, (Z.min 4 (0 + nhits)), dx1, dz1, b_hit.
      split; [change Int.modulus with 4294967296%Z; lia |].
      split; [reflexivity |]. split; [lia |].
      split; [cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hunch3 | intros; exact Hcd_neq_nc | exact Ldx3] |].
      split; [cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hunch3 | intros; exact Hcd_neq_nc | exact Ldy3] |].
      split; [cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hunch3 | intros; exact Hcd_neq_nc | exact Ldz3] |].
      split; [cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hunch3 | intros; exact Hcd_neq_nc | exact Lnw3] |].
      split; [cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hunch3 | intros; exact Hcd_neq_nc | exact Lbh3] |].
      repeat split; try assumption.
      unfold d_ref, off_ref, y_eff in *. lra.
    + exact Hfun.
    + split; [reflexivity |]. split; [exact Hunch |].
      exists dx', dz', b_hit. repeat split; assumption.
Qed.

(* ======================================================================= *)
(* 4. Constructive 2-Wall Corner Witness & Master Export Certificate       *)
(* ======================================================================= *)

(** Concrete 2-wall corner witness on real JRB north-cliff corner `(#196, #198)`
    meeting at `(5221, -669)` in spatial cell `(13, 7)` — closest corner to the
    `Y = -918` cave roof (`z <= -907`)! *)
Theorem op_multi_wall_corner_nonvacuous_witness :
  (exists lp, JRBLinkCore.jrb_linked_core lp) /\
  In nc_tri_196 north_cliff_tris /\
  In nc_tri_198 north_cliff_tris /\
  tri_shares_cell_b nc_tri_196 nc_tri_198 = true /\
  tri_hdot_gt_ratio_b 7 10 nc_tri_196 nc_tri_198 = true /\
  (forall x y z,
    (x <= 6481 /\ -4270 <= x /\ z <= -907 /\ -7563 <= z) ->
    tri_signed_dist_R nc_tri_196 x y z < -200 \/
    tri_signed_dist_R nc_tri_198 x y z < -200).
Proof.
  split; [exact JRBLinkCore.jrb_linked_core_inhabited |].
  split; [vm_compute; repeat first [left; reflexivity | right] |].
  split; [vm_compute; repeat first [left; reflexivity | right] |].
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |].
  intros x y z (Hxu & Hxl & Hzu & Hzl).
  destruct (Rle_lt_dec x 5221) as [Hle | Hgt].
  - left.
    unfold tri_signed_dist_R.
    change (tri_cross nc_tri_196) with (2281472%Z, 0%Z, 8601600%Z).
    change (t_v1 nc_tri_196) with (3121%Z, 4096%Z, (-112)%Z).
    eapply div_lt_neg200_by_upper_mag with (M := 9000000); lra.
  - right.
    unfold tri_signed_dist_R.
    change (tri_cross nc_tri_198) with ((-5259264)%Z, 0%Z, 9068544%Z).
    change (t_v1 nc_tri_198) with (5221%Z, 4096%Z, (-669)%Z).
    eapply div_lt_neg200_by_upper_mag with (M := 10500000); lra.
Qed.

Record OpMultiWallCornerSealCertificate : Prop := mkOpMultiWallCornerSealCert {
  mwcs_same_cell_hdot_gt_half :
    forall t1 t2,
      In t1 north_cliff_tris -> In t2 north_cliff_tris ->
      tri_shares_cell_b t1 t2 = true ->
      let '(nx1, ny1, nz1) := tri_cross t1 in
      let '(nx2, ny2, nz2) := tri_cross t2 in
      let mag1 := sqrt (IZR (nx1 * nx1 + ny1 * ny1 + nz1 * nz1)) in
      let mag2 := sqrt (IZR (nx2 * nx2 + ny2 * ny2 + nz2 * nz2)) in
      1 / 2 < (IZR nx1 / mag1) * (IZR nx2 / mag2) + (IZR nz1 / mag1) * (IZR nz2 / mag2);
  mwcs_cz678_pure :
    forallb (fun cx =>
      forallb (fun cz =>
        negb (existsb (fun t => tri_in_cell_b t cx cz) north_cliff_tris) ||
        forallb (fun w =>
          negb (tri_in_cell_b w cx cz) || is_nc_id_b (t_idx w) || (tri_max_y w <=? -918)%Z)
          jrb_static_walls)
        cz_678_coords)
      all_16_coords = true;
  mwcs_xyz50_all_walls_hdot_gt_2_5 :
    forall tnc w,
      In tnc north_cliff_tris -> In w jrb_static_walls ->
      tri_overlaps_xyz50_b tnc w = true ->
      let '(nx1, ny1, nz1) := tri_cross tnc in
      let '(nx2, ny2, nz2) := tri_cross w in
      let mag1 := sqrt (IZR (nx1 * nx1 + ny1 * ny1 + nz1 * nz1)) in
      let mag2 := sqrt (IZR (nx2 * nx2 + ny2 * ny2 + nz2 * nz2)) in
      2 / 5 < (IZR nx1 / mag1) * (IZR nx2 / mag2) + (IZR nz1 / mag1) * (IZR nz2 / mag2);
  mwcs_cell_wall_counts :
    forallb (fun cx =>
      forallb (fun cz =>
        negb (existsb (fun t => tri_in_cell_b t cx cz) north_cliff_tris) ||
        (Z.of_nat (length (filter (fun w => tri_in_cell_b w cx cz && negb (tri_max_y w <=? -918)%Z) jrb_static_walls)) <=? 4)%Z)
        cz_678_coords)
      all_16_coords &&
    forallb (fun cx =>
      forallb (fun cz =>
        negb (existsb (fun t => tri_in_cell_b t cx cz) north_cliff_tris) ||
        (Z.of_nat (length (filter (fun w => tri_in_cell_b w cx cz) jrb_static_walls)) <=? 16)%Z)
        all_16_coords)
      all_16_coords = true;
  mwcs_f32_pushout_monotone :
    forall rm nx_r ny_r nz_r oo_r y_r nx_k nz_k rad off_k dx dz,
      f32_fin dx -> f32_fin dz -> f32_fin nx_k -> f32_fin nz_k ->
      f32_fin rad -> f32_fin off_k ->
      Rabs nx_r <= 1001 / 1000 -> Rabs nz_r <= 1001 / 1000 ->
      Rabs (f32_R dx) <= 15000 -> Rabs (f32_R dz) <= 15000 ->
      Rabs (f32_R nx_k) <= 1001 / 1000 -> Rabs (f32_R nz_k) <= 1001 / 1000 ->
      f32_R rad = 50 -> -50 <= f32_R off_k <= 50 ->
      let dx' := f32_wall_push_coord rm dx nx_k rad off_k in
      let dz' := f32_wall_push_coord rm dz nz_k rad off_k in
      let d0  := nx_r * f32_R dx  + ny_r * y_r + nz_r * f32_R dz  + oo_r in
      let d1  := nx_r * f32_R dx' + ny_r * y_r + nz_r * f32_R dz' + oo_r in
      f32_fin dx' /\ f32_fin dz' /\
      Rabs (f32_R dx' - f32_R dx) <= 101 /\
      Rabs (f32_R dz' - f32_R dz) <= 101 /\
      d0 + (nx_r * f32_R nx_k + nz_r * f32_R nz_k) * (50 - f32_R off_k) - 1 / 64 <= d1;
  mwcs_op_rwr_multi_corner :
    forall lp m b_pos o_pos b_dyn b_stat b_nc b_cam v_stat nodes w_ref
           px y0 pz vx vz dy0 offY sx sz t m' vres,
      JRBLinkCore.jrb_linked_core lp ->
      let ge := globalenv lp in
      let x1 := OpMarioStep.f32_air_intended px vx in
      let z1 := OpMarioStep.f32_air_intended pz vz in
      let y_eff := Float32.add dy0 offY in
      let d_ref (px_r pz_r : R) :=
        f32_R (ws_nx w_ref) * px_r + f32_R (ws_ny w_ref) * f32_R y_eff +
        f32_R (ws_nz w_ref) * pz_r + f32_R (ws_oo w_ref) in
      let off_ref := f32_wall_offset BinarySingleNaN.mode_NE
                       (ws_nx w_ref) (ws_ny w_ref) (ws_nz w_ref) (ws_oo w_ref) x1 y_eff z1 in
      (Ptrofs.unsigned o_pos + 12 <= Ptrofs.modulus)%Z ->
      b_nc <> b_pos -> Mem.valid_block m b_nc -> (length nodes <= 16)%nat ->
      Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b_dyn ->
      Genv.find_symbol ge SC._gStaticSurfacePartition = Some b_stat ->
      Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
      Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
      Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
      Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle x1) ->
      Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
      Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle z1) ->
      OpSurfaceCollision.f32_to_s16_Z x1 = Some sx ->
      OpSurfaceCollision.f32_to_s16_Z z1 = Some sz ->
      (-8192 < sx < 8192)%Z -> (-8192 < sz < 8192)%Z ->
      let cx := ((sx + 8192) / 1024)%Z in
      let cz := ((sz + 8192) / 1024)%Z in
      Mem.loadv Mptr m (Vptr b_dyn (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some Vnullptr ->
      Mem.loadv Mptr m (Vptr b_stat (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some v_stat ->
      (forall b_cd, ~ Mem.valid_block m b_cd -> wall_node_list_in_mem m b_cd v_stat nodes) ->
      (forall b_sn b_s ws, In (b_sn, b_s, ws) nodes -> wall_aligned_with_ref w_ref ws) ->
      (exists b_sn_r b_s_r, In (b_sn_r, b_s_r, w_ref) nodes) ->
      f32_fin px -> f32_fin pz -> f32_fin vx -> f32_fin vz -> f32_fin y_eff ->
      f32_fin (ws_nx w_ref) -> f32_fin (ws_ny w_ref) -> f32_fin (ws_nz w_ref) -> f32_fin (ws_oo w_ref) ->
      Rabs (f32_R px) <= 8192 -> Rabs (f32_R pz) <= 8192 ->
      f32_R vx * f32_R vx + f32_R vz * f32_R vz < 120 * 120 ->
      Rabs (f32_R x1) <= 8192 -> Rabs (f32_R y_eff) <= 8192 -> Rabs (f32_R z1) <= 8192 ->
      Rabs (f32_R (ws_nx w_ref)) <= 1001 / 1000 ->
      Rabs (f32_R (ws_ny w_ref)) <= 1001 / 1000 ->
      Rabs (f32_R (ws_nz w_ref)) <= 1001 / 1000 ->
      999 / 1000 <= f32_R (ws_nx w_ref) * f32_R (ws_nx w_ref) +
                    f32_R (ws_nz w_ref) * f32_R (ws_nz w_ref) <= 1001 / 1000 ->
      Rabs (f32_R (ws_oo w_ref)) <= 25000 ->
      0 <= f32_R (ws_nx w_ref) * f32_R px + f32_R (ws_ny w_ref) * y0 +
           f32_R (ws_nz w_ref) * f32_R pz + f32_R (ws_oo w_ref) ->
      Rabs (f32_R (ws_ny w_ref) * (f32_R y_eff - y0)) <= 15 ->
      ws_type w_ref <> WCP_SURFACE_CAMERA_BOUNDARY ->
      ws_type w_ref <> WCP_SURFACE_VANISH_CAP_WALLS ->
      Float32.cmp Clt y_eff (Float32.of_int (Int.repr (ws_lowerY w_ref))) = false ->
      Float32.cmp Cgt y_eff (Float32.of_int (Int.repr (ws_upperY w_ref))) = false ->
      wall_proj_passes_f32 w_ref x1 y_eff z1 ->
      eval_funcall function_entry2 ge m (Internal M.f_resolve_and_return_wall_collisions)
        [Vptr b_pos o_pos; Vsingle offY; Vsingle WCP_F32_50] t m' vres ->
      (50 < f32_R off_ref /\ 49 < d_ref (f32_R x1) (f32_R z1)) \/
      (t = E0 /\
       Mem.unchanged_on (fun b _ => b <> b_pos /\ b <> b_nc) m m' /\
       exists (dx' dz' : float32) (b_hit : block),
         vres = Vptr b_hit Ptrofs.zero /\
         In b_hit (map (fun p => snd (fst p)) nodes) /\
         Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx') /\
         Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
         Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz') /\
         f32_fin dx' /\ f32_fin dz' /\
         49 < d_ref (f32_R dx') (f32_R dz'));
  mwcs_nonvacuous :
    (exists lp, JRBLinkCore.jrb_linked_core lp) /\
    In nc_tri_196 north_cliff_tris /\
    In nc_tri_198 north_cliff_tris /\
    tri_shares_cell_b nc_tri_196 nc_tri_198 = true /\
    tri_hdot_gt_ratio_b 7 10 nc_tri_196 nc_tri_198 = true /\
    (forall x y z,
      (x <= 6481 /\ -4270 <= x /\ z <= -907 /\ -7563 <= z) ->
      tri_signed_dist_R nc_tri_196 x y z < -200 \/
      tri_signed_dist_R nc_tri_198 x y z < -200)
}.

Theorem op_multi_wall_corner_seal_certified : OpMultiWallCornerSealCertificate.
Proof.
  exact (mkOpMultiWallCornerSealCert
           north_cliff_same_cell_hdot_gt_half
           north_cliff_cz678_above_ground_walls_pure_b
           north_cliff_xyz50_all_jrb_walls_hdot_gt_2_5
           north_cliff_cell_wall_count_bounds_b
           f32_pushout_preserves_ref_dist
           op_rwr_multi_corner_seal
           op_multi_wall_corner_nonvacuous_witness).
Qed.


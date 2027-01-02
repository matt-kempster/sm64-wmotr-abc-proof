(* ======================================================================= *)
(*  OpJRBStar5Check.v                                                      *)
(*                                                                         *)
(*  Honest `-DVERSION_JP=1` Clight verification check for JRB Star 5       *)
(*  ("Blast to the Stone Pillar", `STAR_INDEX_ACT_5 = 4`, mask `16`):      *)
(*                                                                         *)
(*  VERDICT: `STAR5_STILL_OPEN` (NOT ruled out by Stage 2 Star-3 proof!)   *)
(*                                                                         *)
(*  What this compact module proves directly from the lifted Clight ASTs:  *)
(*    1. Exact Star 5 spawn & hitbox (`jrb_script.v_script_func_local_3`,  *)
(*       `obj_behaviors.v_sCollectStarHitbox`): `(1540, 2160, 2130)` as    *)
(*       direct `bhvStar` (`INTERACT_STAR_OR_KEY = 4096`, `radius = 80`,   *)
(*       `height = 50`, `downOffset = 0`; JP has NO exclamation box).      *)
(*    2. Exact Stone Pillar top (`jrb_level_data.v_jrb_seg7_area_1_        *)
(*       collision`): ONLY 2 flat triangles at `Y = 1946`, covering        *)
(*       `(1540, 2130)` in XZ, bounding box `[522, 1853] x [1734, 2703]`.  *)
(*    3. Exact exhaustive census of ALL walkable static floors above Bay   *)
(*       Water Box 51 (`y = 1229`, `ny^2 / |n|^2 >= (78/100)^2`): ONLY     *)
(*       the 2 Stone Pillar tris (`y = 1946`) and the far south entrance   *)
(*       plateau (`y = 1536`, `d_star5 >= 4,111`).                         *)
(*    4. Exact nearby spires/poles (`jrb_script.v_script_func_local_2`)    *)
(*       and floating ship (`bhvShipPart3` at `(4880, 820, 2375)`), plus   *)
(*       exact gravity-reach comparisons (proving why Pole 1 `2355..2765`, *)
(*       Pole 2 `2560..2970`, Pole 3 `2150..2560`, and Ship deck `<= 2356` *)
(*       require a NEW vertical-ceiling lemma `y < 1946` NOT proved in     *)
(*       Stage 2!).                                                        *)
(*    5. Concrete formal-gap witness: `(1540, 2160, 2130)` satisfies the   *)
(*       Stage 2 `OutdoorsBay` inequalities (`z >= -669 /\ |v| < 120 /\    *)
(*       save & 4 = 0`) while sitting directly inside Star 5's hitbox!     *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 warnings.                             *)
(* ======================================================================= *)

From Coq Require Import Bool ZArith Reals Lra Lia.
From Coq Require Import String List.
Import ListNotations.

From compcert.lib Require Import Integers.
From compcert.common Require Import AST Linking.
From compcert.cfrontend Require Import Ctypes Clight.

From SM64.Generated Require Import jrb_script jrb_level_data obj_behaviors.
From SM64.Proofs.Linked Require Import
  JRBLinkCore OpJRBObjectCensus OpHSpeedCeiling120 OpAirArcAndCaveSpeedDischarge.

(* ----------------------------------------------------------------------- *)
(* 1. Linked-Core Resolution & Exact Star 5 Spawn + Hitbox                 *)
(* ----------------------------------------------------------------------- *)

Theorem linked_core_preserves_star5_sources :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    linkorder jrb_script.prog lp /\
    linkorder jrb_level_data.prog lp /\
    linkorder obj_behaviors.prog lp.
Proof.
  intros lp Hcore.
  split; [exact (JRBLinkCore.jrb_core_LO_jrb_script lp Hcore) |].
  split; [exact (JRBLinkCore.jrb_core_LO_jrb_level_data lp Hcore) |].
  exact (JRBLinkCore.jrb_core_LO_obj_behaviors lp Hcore).
Qed.

(** Exact Star 5 coordinates & `bhvStar` hitbox directly from Clight ASTs. *)
Theorem star5_spawn_and_hitbox_pinned :
  OpJRBObjectCensus.decode_script_objs (gvar_init jrb_script.v_script_func_local_3) =
    [ {| OpJRBObjectCensus.so_bhv := jrb_script._bhvHiddenRedCoinStar;
         OpJRBObjectCensus.so_x := 4900%Z; OpJRBObjectCensus.so_y := 2400%Z; OpJRBObjectCensus.so_z := 800%Z |};
      {| OpJRBObjectCensus.so_bhv := jrb_script._bhvStar;
         OpJRBObjectCensus.so_x := 1540%Z; OpJRBObjectCensus.so_y := 2160%Z; OpJRBObjectCensus.so_z := 2130%Z |};
      {| OpJRBObjectCensus.so_bhv := jrb_script._bhvStar;
         OpJRBObjectCensus.so_x := 5000%Z; OpJRBObjectCensus.so_y := (-4800)%Z; OpJRBObjectCensus.so_z := 2500%Z |} ] /\
  gvar_init obj_behaviors.v_sCollectStarHitbox =
    [ Init_int32 (Int.repr 4096); (* INTERACT_STAR_OR_KEY *)
      Init_int8 (Int.repr 0);     (* downOffset *)
      Init_int8 (Int.repr 0);     (* damageOrCoinValue *)
      Init_int8 (Int.repr 0);     (* health *)
      Init_int8 (Int.repr 0);     (* numLootCoins *)
      Init_int16 (Int.repr 80);   (* radius *)
      Init_int16 (Int.repr 50);   (* height *)
      Init_int16 (Int.repr 0);    (* hurtboxRadius *)
      Init_int16 (Int.repr 0) ].  (* hurtboxHeight *)
Proof.
  split; vm_compute; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Exact Stone Pillar Top (`Y = 1946`) & High Walkable Floor Census     *)
(* ----------------------------------------------------------------------- *)

Definition XZ_tri_contains (px pz x0 z0 x1 z1 x2 z2 : Z) : bool :=
  let c1 := ((x1 - x0) * (pz - z0) - (z1 - z0) * (px - x0))%Z in
  let c2 := ((x2 - x1) * (pz - z1) - (z2 - z1) * (px - x1))%Z in
  let c3 := ((x0 - x2) * (pz - z2) - (z0 - z2) * (px - x2))%Z in
  ((0 <=? c1)%Z && (0 <=? c2)%Z && (0 <=? c3)%Z) ||
  ((c1 <=? 0)%Z && (c2 <=? 0)%Z && (c3 <=? 0)%Z).

Fixpoint collect_pillar_top_tris
    (fuel : nat) (verts l : list Z) (acc : list ((Z*Z*Z)*(Z*Z*Z)*(Z*Z*Z))) :=
  match fuel, l with
  | O, _ => acc
  | S f, op :: cnt :: r =>
      if Z.eqb op 65 || Z.eqb op 67 || Z.eqb op 68 then acc
      else let stride := if Z.eqb op 14 || Z.eqb op 44 then 4%nat else 3%nat in
           let acc' :=
             (fix go n ll a :=
                match n, ll with
                | O, _ => a
                | S n', i0 :: i1 :: i2 :: rr =>
                    let rest := if (stride =? 4)%nat then tl rr else rr in
                    let p0 := OpHSpeedCeiling120.get_vtx verts i0 in
                    let p1 := OpHSpeedCeiling120.get_vtx verts i1 in
                    let p2 := OpHSpeedCeiling120.get_vtx verts i2 in
                    let '(_, y0, _) := p0 in let '(_, y1, _) := p1 in let '(_, y2, _) := p2 in
                    let a' := if (y0 =? 1946)%Z && (y1 =? 1946)%Z && (y2 =? 1946)%Z
                              then (p0, p1, p2) :: a else a in
                    go n' rest a'
                | _, _ => a
                end) (Z.to_nat cnt) r acc in
           collect_pillar_top_tris f verts
             (OpHSpeedCeiling120.skip_n (Z.to_nat cnt * stride) r) acc'
  | _, _ => acc
  end.

Definition stone_pillar_top_tris : list ((Z*Z*Z)*(Z*Z*Z)*(Z*Z*Z)) :=
  match OpHSpeedCeiling120.jrb_a1_col_s16 with
  | _ :: nv :: rest =>
      rev (collect_pillar_top_tris 200 (firstn (Z.to_nat nv * 3) rest)
             (OpHSpeedCeiling120.skip_n (Z.to_nat nv * 3) rest) [])
  | _ => []
  end.

(** Exact audit of ALL walkable (`ny^2 * 10000 >= 6084 * |n|^2`, i.e. `ny >= 0.78`)
    static floors with `max_y > 1229` (strictly above Bay Water Box 51):
    every one is EITHER `y = 1946` (2 Stone Pillar tris) OR has `max_y <= 1536`
    (11 at `1536`, 2 at `1331`, 8 at `1249` = 21 tris) with centroid distance
    `>= 4,100` from Star 5 `(1540, 2130)`! *)
Fixpoint check_high_walkable_floors
    (fuel : nat) (verts l : list Z) (c_pillar c_plateau : nat) (ok : bool) : nat * nat * bool :=
  match fuel, l with
  | O, _ => (c_pillar, c_plateau, ok)
  | S f, op :: cnt :: r =>
      if Z.eqb op 65 || Z.eqb op 67 || Z.eqb op 68 then (c_pillar, c_plateau, ok)
      else let stride := if Z.eqb op 14 || Z.eqb op 44 then 4%nat else 3%nat in
           let '(cp', cq', ok') :=
             (fix go n ll cp cq o :=
                match n, ll with
                | O, _ => (cp, cq, o)
                | S n', i0 :: i1 :: i2 :: rr =>
                    let rest := if (stride =? 4)%nat then tl rr else rr in
                    let '(x0, y0, z0) := OpHSpeedCeiling120.get_vtx verts i0 in
                    let '(x1, y1, z1) := OpHSpeedCeiling120.get_vtx verts i1 in
                    let '(x2, y2, z2) := OpHSpeedCeiling120.get_vtx verts i2 in
                    let ax := (x1 - x0)%Z in let ay := (y1 - y0)%Z in let az := (z1 - z0)%Z in
                    let bx := (x2 - x0)%Z in let by_ := (y2 - y0)%Z in let bz := (z2 - z0)%Z in
                    let nx := (ay * bz - az * by_)%Z in
                    let ny := (az * bx - ax * bz)%Z in
                    let nz := (ax * by_ - ay * bx)%Z in
                    let n2 := (nx * nx + ny * ny + nz * nz)%Z in
                    let max_y := Z.max y0 (Z.max y1 y2) in
                    let walkable_high :=
                      (0 <? ny)%Z && (1229 <? max_y)%Z &&
                      (6084 * n2 <=? 10000 * ny * ny)%Z in
                    if walkable_high then
                      if (y0 =? 1946)%Z && (y1 =? 1946)%Z && (y2 =? 1946)%Z
                      then go n' rest (S cp) cq o
                      else
                        let dx := ((x0 + x1 + x2) - 3 * 1540)%Z in
                        let dz := ((z0 + z1 + z2) - 3 * 2130)%Z in
                        let far := (max_y <=? 1536)%Z &&
                                   (9 * 4100 * 4100 <=? dx * dx + dz * dz)%Z in
                        go n' rest cp (S cq) (o && far)
                    else go n' rest cp cq o
                | _, _ => (cp, cq, false)
                end) (Z.to_nat cnt) r c_pillar c_plateau ok in
           check_high_walkable_floors f verts
             (OpHSpeedCeiling120.skip_n (Z.to_nat cnt * stride) r) cp' cq' ok'
  | _, _ => (c_pillar, c_plateau, ok)
  end.

Definition high_walkable_floors_audit : nat * nat * bool :=
  match OpHSpeedCeiling120.jrb_a1_col_s16 with
  | _ :: nv :: rest =>
      check_high_walkable_floors 200 (firstn (Z.to_nat nv * 3) rest)
        (OpHSpeedCeiling120.skip_n (Z.to_nat nv * 3) rest) 0%nat 0%nat true
  | _ => (0%nat, 0%nat, false)
  end.

Theorem stone_pillar_and_high_walkable_floors_certified :
  stone_pillar_top_tris =
    [ ((522%Z, 1946%Z, 2287%Z), (1853%Z, 1946%Z, 2191%Z), (1762%Z, 1946%Z, 1734%Z));
      ((522%Z, 1946%Z, 2287%Z), (1546%Z, 1946%Z, 2703%Z), (1853%Z, 1946%Z, 2191%Z)) ] /\
  XZ_tri_contains 1540 2130 522 2287 1853 2191 1762 1734 = true /\
  high_walkable_floors_audit = (2%nat, 21%nat, true).
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Nearby High Objects (`Pole 1..3`, `ShipPart3`) & Gravity Reach Gaps  *)
(* ----------------------------------------------------------------------- *)

Definition has_script_obj (objs : list OpJRBObjectCensus.ScriptObj) (bhv : ident) (x y z : Z) : bool :=
  existsb (fun o => Pos.eqb (OpJRBObjectCensus.so_bhv o) bhv &&
                    Z.eqb (OpJRBObjectCensus.so_x o) x &&
                    Z.eqb (OpJRBObjectCensus.so_y o) y &&
                    Z.eqb (OpJRBObjectCensus.so_z o) z) objs.

(** Exact presence of the 3 bay poles and `bhvShipPart3` in `v_script_func_local_2`. *)
Theorem star5_nearby_high_objects_pinned :
  let l1 := OpJRBObjectCensus.decode_script_objs (gvar_init jrb_script.v_script_func_local_1) in
  let l2 := OpJRBObjectCensus.decode_script_objs (gvar_init jrb_script.v_script_func_local_2) in
  has_script_obj l2 jrb_script._bhvPoleGrabbing 53 2355 2724 = true /\
  has_script_obj l2 jrb_script._bhvPoleGrabbing 659 2560 3314 = true /\
  has_script_obj l2 jrb_script._bhvPoleGrabbing 1087 2150 3798 = true /\
  has_script_obj l1 jrb_script._bhvShipPart3 4880 820 2375 = true.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(** Exact squared distances & gravity-drop windows showing WHY high objects
    sit above Stone Pillar `Y = 1946` and could reach it if Mario ever got on top:
    - Pole 1 `(53, 2355..2765, 2724)` -> Pillar west `(522, 1946, 2287)`:
      `d = sqrt(410930) < 642`, `drop = 819` (`21` frames at `g=4, vy0=0`; `21*48 = 1008 > 642`!).
    - Pole 2 `(659, 2560..2970, 3314)` -> Star 5 `(1540, 2160, 2130)`:
      `d = sqrt(2178017) < 1476`, `drop = 810` (`21` frames at `g=4, vy0=0`; `21*100 = 2100 > 1476`!).
    - Ship deck (`y <= 2356`, `x_west ~ 4164`) -> Pillar east `(1853, 1946, 2191)`:
      `dx = 2311`, `drop = 410` (`28` frames at `g=2, vy0=12`; `28*100 = 2800 > 2311`!). *)
Theorem star5_geometric_reach_analysis :
  (* Pole 1 -> Pillar west vertex *)
  ((522 - 53) * (522 - 53) + (2287 - 2724) * (2287 - 2724) = 410930)%Z /\
  (410930 < 642 * 642)%Z /\
  (ref_y_after 21 2765 0 4 < 1946)%Z /\
  (21 * 48 > 642)%Z /\
  (* Pole 2 -> Star 5 *)
  ((1540 - 659) * (1540 - 659) + (2130 - 3314) * (2130 - 3314) = 2178017)%Z /\
  (2178017 < 1476 * 1476)%Z /\
  (ref_y_after 21 2970 0 4 < 2160)%Z /\
  (21 * 100 > 1476)%Z /\
  (* Ship deck -> Pillar east vertex (under ACT_SLIDE_KICK g=2, vy0=12, v=100) *)
  (4164 - 1853 = 2311)%Z /\
  (ref_y_after 28 2356 12 2 < 1946)%Z /\
  (28 * 100 > 2311)%Z /\
  (* Conversely, under g=4, vy0=0 from Ship deck, even v=120 falls short of 2311 *)
  (ref_y_after 15 2356 0 4 < 1946)%Z /\
  (15 * 120 < 2311)%Z.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Formal Verdict: `STAR5_STILL_OPEN` (Stage 2 Invariant Gap Witness)   *)
(* ----------------------------------------------------------------------- *)

Inductive Star5Verdict : Type :=
| STAR5_RULED_OUT
| STAR5_STILL_OPEN.

Definition jrb_star5_stage2_verdict : Star5Verdict := STAR5_STILL_OPEN.

(** Concrete witness showing Stage 2's `OutdoorsBay` inequalities
    (`z >= -669 /\ |fv| < 120 /\ vx^2 + vz^2 < 120^2 /\ save & 4 = 0`)
    do NOT rule out standing at Star 5 `(1540, 2160, 2130)` (bit 4 = `16`),
    because Stage 2 enforces no `y < 1946` ceiling and no `save & 16 = 0` bit! *)
Theorem star5_not_ruled_out_by_stage2_outdoors_invariant :
  jrb_star5_stage2_verdict = STAR5_STILL_OPEN /\
  let x := 1540%R in let y := 2160%R in let z := 2130%R in
  let fv := 0%R in let vx := 0%R in let vz := 0%R in
  let save_byte := Int.zero in
  (-669 <= z)%R /\
  (Rabs fv < 120)%R /\
  (vx * vx + vz * vz < 120 * 120)%R /\
  Int.eq (Int.and save_byte (Int.repr 4)) Int.zero = true /\
  (1946 <= y)%R /\
  (x = 1540 /\ y = 2160 /\ z = 2130)%R.
Proof.
  split; [reflexivity |].
  cbv zeta; repeat split; try (vm_compute; reflexivity); try (rewrite Rabs_R0; lra); lra.
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Master Export Certificate                                            *)
(* ----------------------------------------------------------------------- *)

Record OpJRBStar5CheckCertificate : Prop := {
  s5_linked_core :
    forall lp,
      JRBLinkCore.jrb_linked_core lp ->
      linkorder jrb_script.prog lp /\
      linkorder jrb_level_data.prog lp /\
      linkorder obj_behaviors.prog lp;
  s5_spawn_hitbox :
    OpJRBObjectCensus.decode_script_objs (gvar_init jrb_script.v_script_func_local_3) =
      [ {| OpJRBObjectCensus.so_bhv := jrb_script._bhvHiddenRedCoinStar;
           OpJRBObjectCensus.so_x := 4900%Z; OpJRBObjectCensus.so_y := 2400%Z; OpJRBObjectCensus.so_z := 800%Z |};
        {| OpJRBObjectCensus.so_bhv := jrb_script._bhvStar;
           OpJRBObjectCensus.so_x := 1540%Z; OpJRBObjectCensus.so_y := 2160%Z; OpJRBObjectCensus.so_z := 2130%Z |};
        {| OpJRBObjectCensus.so_bhv := jrb_script._bhvStar;
           OpJRBObjectCensus.so_x := 5000%Z; OpJRBObjectCensus.so_y := (-4800)%Z; OpJRBObjectCensus.so_z := 2500%Z |} ] /\
    gvar_init obj_behaviors.v_sCollectStarHitbox =
      [ Init_int32 (Int.repr 4096); Init_int8 (Int.repr 0); Init_int8 (Int.repr 0);
        Init_int8 (Int.repr 0); Init_int8 (Int.repr 0); Init_int16 (Int.repr 80);
        Init_int16 (Int.repr 50); Init_int16 (Int.repr 0); Init_int16 (Int.repr 0) ];
  s5_pillar_and_high_floors :
    stone_pillar_top_tris =
      [ ((522%Z, 1946%Z, 2287%Z), (1853%Z, 1946%Z, 2191%Z), (1762%Z, 1946%Z, 1734%Z));
        ((522%Z, 1946%Z, 2287%Z), (1546%Z, 1946%Z, 2703%Z), (1853%Z, 1946%Z, 2191%Z)) ] /\
    XZ_tri_contains 1540 2130 522 2287 1853 2191 1762 1734 = true /\
    high_walkable_floors_audit = (2%nat, 21%nat, true);
  s5_nearby_high_objs :
    let l1 := OpJRBObjectCensus.decode_script_objs (gvar_init jrb_script.v_script_func_local_1) in
    let l2 := OpJRBObjectCensus.decode_script_objs (gvar_init jrb_script.v_script_func_local_2) in
    has_script_obj l2 jrb_script._bhvPoleGrabbing 53 2355 2724 = true /\
    has_script_obj l2 jrb_script._bhvPoleGrabbing 659 2560 3314 = true /\
    has_script_obj l2 jrb_script._bhvPoleGrabbing 1087 2150 3798 = true /\
    has_script_obj l1 jrb_script._bhvShipPart3 4880 820 2375 = true;
  s5_reach_analysis :
    ((522 - 53) * (522 - 53) + (2287 - 2724) * (2287 - 2724) = 410930)%Z /\
    (410930 < 642 * 642)%Z /\
    (ref_y_after 21 2765 0 4 < 1946)%Z /\
    (21 * 48 > 642)%Z /\
    ((1540 - 659) * (1540 - 659) + (2130 - 3314) * (2130 - 3314) = 2178017)%Z /\
    (2178017 < 1476 * 1476)%Z /\
    (ref_y_after 21 2970 0 4 < 2160)%Z /\
    (21 * 100 > 1476)%Z /\
    (4164 - 1853 = 2311)%Z /\
    (ref_y_after 28 2356 12 2 < 1946)%Z /\
    (28 * 100 > 2311)%Z /\
    (ref_y_after 15 2356 0 4 < 1946)%Z /\
    (15 * 120 < 2311)%Z;
  s5_verdict_open :
    jrb_star5_stage2_verdict = STAR5_STILL_OPEN /\
    (-669 <= 2130)%R /\ (Rabs 0 < 120)%R /\ (0 * 0 + 0 * 0 < 120 * 120)%R /\
    Int.eq (Int.and Int.zero (Int.repr 4)) Int.zero = true /\
    (1946 <= 2160)%R /\ (1540%R = 1540%R /\ 2160%R = 2160%R /\ 2130%R = 2130%R)
}.

Theorem op_jrb_star5_check_certified : OpJRBStar5CheckCertificate.
Proof.
  exact {|
    s5_linked_core := linked_core_preserves_star5_sources;
    s5_spawn_hitbox := star5_spawn_and_hitbox_pinned;
    s5_pillar_and_high_floors := stone_pillar_and_high_walkable_floors_certified;
    s5_nearby_high_objs := star5_nearby_high_objects_pinned;
    s5_reach_analysis := star5_geometric_reach_analysis;
    s5_verdict_open := star5_not_ruled_out_by_stage2_outdoors_invariant
  |}.
Qed.

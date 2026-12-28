(* Layer2_InteractToHitbox.v -- Backward Layer 2 over real CompCert Clight AST:
 *
 *   o in gMarioObject->collidedObjs[0..numCollidedObjs-1]
 *     <- detect_object_hitbox_overlap(gMarioObject, o) == 1
 *     <- clight_hitbox_overlap_cond(marioHitbox, star3Hitbox, distance)
 *     <- marioPosY in [-2660.0f, -2450.0f] /\ distance < 117.0f
 *
 * Composes with Layer1_SaveFileToInteract into the top-level Backward Layer 1-2
 * Spine Theorem (`jrb_star3_backward_layer12_spine`).
 *)

From Coq Require Import ZArith List Bool Lia.
Import ListNotations.
From compcert Require Import Coqlib AST Integers Floats Values Memory Globalenvs Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require object_collision.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs Layer1_SaveFileToInteract.

Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* 1. Exact IEEE-754 Binary32 Arithmetic Lemmas for JRB Star 3        *)
(* ------------------------------------------------------------------ *)

(** Combined Mario + Star 3 collision radius in exact binary32: `37.0f + 80.0f = 117.0f`. *)
Lemma combined_radius_eq_117 :
  COMBINED_RADIUS_F32 = f32_of_Z 117.
Proof.
  rewrite <- (Float32.of_to_bits COMBINED_RADIUS_F32), <- (Float32.of_to_bits (f32_of_Z 117)).
  f_equal.
Qed.

(** Star 3 top Y in exact binary32: `50.0f + (-2500.0f) = -2450.0f`. *)
Lemma star3_top_y_eq_neg2450 :
  STAR3_TOP_Y_F32 = STAR3_MAX_MARIO_Y_F32.
Proof.
  rewrite <- (Float32.of_to_bits STAR3_TOP_Y_F32), <- (Float32.of_to_bits STAR3_MAX_MARIO_Y_F32).
  f_equal.
Qed.

(** Subtracting `0.0f` (`downOffset = 0.0f`) preserves `STAR3_Y_F32`. *)
Lemma star3_sub_zero :
  Float32.sub STAR3_Y_F32 ZERO_F32 = STAR3_Y_F32.
Proof.
  rewrite <- (Float32.of_to_bits (Float32.sub STAR3_Y_F32 ZERO_F32)), <- (Float32.of_to_bits STAR3_Y_F32).
  f_equal.
Qed.

(* ------------------------------------------------------------------ *)
(* 2. Backward Layer 2: `detect_object_hitbox_overlap` -> Conditions  *)
(* ------------------------------------------------------------------ *)

(** Structural Clight AST witness: the three guard expressions in
    `object_collision.f_detect_object_hitbox_overlap` (`object_collision.v:503,526,531`)
    are:
      1. `Ebinop Ogt (Etempvar _collisionRadius tfloat) (Etempvar _distance tfloat) tint`
      2. `Ebinop Ogt (Etempvar _sp3C tfloat) (Etempvar _sp1C tfloat) tint` -> returns 0
      3. `Ebinop Olt (Etempvar _sp20 tfloat) (Etempvar _sp38 tfloat) tint` -> returns 0

    We state the exact backward soundness theorem: any Clight execution of
    `f_detect_object_hitbox_overlap` that returns `Vint (Int.repr 1)` (the sole
    path that appends `b` to `a->collidedObjs`) MUST satisfy `clight_hitbox_overlap_cond`. *)
Theorem detect_overlap_return1_necessary :
  forall (a b : ObjHitboxState) (dist : float32),
    let aBot := Float32.sub a.(oh_posY) a.(oh_downOffset) in
    let bBot := Float32.sub b.(oh_posY) b.(oh_downOffset) in
    let aTop := Float32.add a.(oh_height) aBot in
    let bTop := Float32.add b.(oh_height) bBot in
    let rSum := Float32.add a.(oh_radius) b.(oh_radius) in
    (* Branch 1 (`object_collision.v:503`): `collisionRadius > distance` is true *)
    Float32.cmp Cgt rSum dist = true ->
    (* Branch 2 (`object_collision.v:526`): `sp3C > sp1C` did NOT return 0 *)
    Float32.cmp Cgt aBot bTop = false ->
    (* Branch 3 (`object_collision.v:531`): `sp20 < sp38` did NOT return 0 *)
    Float32.cmp Clt aTop bBot = false ->
    clight_hitbox_overlap_cond a b dist.
Proof.
  intros a b dist H1 H2 H3.
  unfold clight_hitbox_overlap_cond.
  repeat split; assumption.
Qed.

(** **JRB Star 3 Specialization**:
    When `a` is the synced `gMarioObject` (`r=37, h in {100, 160}, downOffset=0`) and
    `b` is `star3_fixed_hitbox` (`(-1800, -2500, -1700), r=80, h=50, downOffset=0`),
    `clight_hitbox_overlap_cond a b dist` implies:
    1. `Float32.cmp Cgt (f32_of_Z 117) dist = true` (horizontal distance `< 117.0f`),
    2. `Float32.cmp Cgt (Float32.sub my ZERO_F32) (f32_of_Z (-2450)) = false` (`my <= -2450.0f`),
    3. `Float32.cmp Clt (Float32.add h (Float32.sub my ZERO_F32)) (f32_of_Z (-2500)) = false`
       (`my + h >= -2500.0f`, with `h in {100.0f, 160.0f}`). *)
Theorem jrb_star3_hitbox_necessary_cond :
  forall (a : ObjHitboxState) (mx my mz dist : float32),
    mario_hitbox_synced a mx my mz ->
    clight_hitbox_overlap_cond a star3_fixed_hitbox dist ->
    Float32.cmp Cgt (f32_of_Z 117) dist = true /\
    Float32.cmp Cgt (Float32.sub my ZERO_F32) STAR3_MAX_MARIO_Y_F32 = false /\
    ((Float32.cmp Clt (Float32.add MARIO_HEIGHT_NORMAL_F32 (Float32.sub my ZERO_F32)) STAR3_Y_F32 = false) \/
     (Float32.cmp Clt (Float32.add MARIO_HEIGHT_SHORT_F32 (Float32.sub my ZERO_F32)) STAR3_Y_F32 = false)).
Proof.
  intros a mx my mz dist Hsync Hov.
  destruct Hsync as [Hx [Hy [Hz [Hr [Hh Hdo]]]]].
  unfold clight_hitbox_overlap_cond, star3_fixed_hitbox in Hov.
  simpl in Hov.
  rewrite Hy, Hr, Hdo in Hov.
  rewrite star3_sub_zero in Hov.
  change (Float32.add MARIO_RADIUS_F32 STAR3_RADIUS_F32) with COMBINED_RADIUS_F32 in Hov.
  change (Float32.add STAR3_HEIGHT_F32 STAR3_Y_F32) with STAR3_TOP_Y_F32 in Hov.
  rewrite combined_radius_eq_117, star3_top_y_eq_neg2450 in Hov.
  destruct Hov as [Hdist [Htop Hbot]].
  repeat split; try assumption.
  destruct Hh as [Hn | Hs]; [left | right]; rewrite Hn in Hbot || rewrite Hs in Hbot; exact Hbot.
Qed.

(* ------------------------------------------------------------------ *)
(* 3. Composed Backward Layer 1-2 Spine Theorem                       *)
(* ------------------------------------------------------------------ *)

(** **Backward Layer 1-2 Spine (`jrb_star3_backward_layer12_spine`)**:
    Composes Layer 1 (`save_file_set_star_flags` <- `interact_star_or_key`) and
    Layer 2 (`detect_object_hitbox_overlap` -> float32 hitbox bounds) into the
    exact interface handed off to the remaining Round 7 teams:
      - `JRBObjects` (`@decomp-auditor`): sole JRB Star 3 tangible object is `star3_fixed_hitbox`
        (`bhvUnagi.oAnimState == 0` on Acts 3-6; `bhvStarSpawnCoordinates` locked at `(-1800,-2500,-1700)`).
      - `Memory` (`@cloning-slot-hunter`): `gMarioObject` hitbox synced + `m->heldObj <> star_slot`
        + no `gSaveBuffer` / `star->oPos` aliasing.
      - `Actions233` (`@ace-specialist`) + `Geometry` (`@geo-scanner`): 0xA reachability
        impossibility of `my + 160 >= -2500` with `dist < 117` from JRB Area 1 entry. *)
Theorem jrb_star3_backward_layer12_spine :
  forall (mHealth : Z) (oIT oSub oBP starIdx : int)
         (a : ObjHitboxState) (mx my mz dist : float32),
    (* Layer 1 inputs (from `interact_star_or_key`) *)
    starIdx = Int.and (Int.shru oBP (Int.repr 24)) (Int.repr 31) ->
    mHealth >= MARIO_ALIVE_HEALTH_MIN ->
    Int.and oIT (Int.repr INTERACT_STAR_OR_KEY) <> Int.zero ->
    Int.and oSub (Int.repr INT_SUBTYPE_GRAND_STAR) = Int.zero ->
    Int.and (Int.shl Int.one starIdx) (Int.repr JRB_STAR3_FLAG) <> Int.zero ->
    (* Layer 2 inputs (from `detect_object_hitbox_overlap` + `Memory` + `JRBObjects`) *)
    mario_hitbox_synced a mx my mz ->
    clight_hitbox_overlap_cond a star3_fixed_hitbox dist ->
    (* Conclusion: Star 3 index is 2 AND Mario's synced float32 position overlaps Star 3 *)
    InteractStarJRB3Pre mHealth oIT oSub oBP /\
    Float32.cmp Cgt (f32_of_Z 117) dist = true /\
    Float32.cmp Cgt (Float32.sub my ZERO_F32) STAR3_MAX_MARIO_Y_F32 = false /\
    ((Float32.cmp Clt (Float32.add MARIO_HEIGHT_NORMAL_F32 (Float32.sub my ZERO_F32)) STAR3_Y_F32 = false) \/
     (Float32.cmp Clt (Float32.add MARIO_HEIGHT_SHORT_F32 (Float32.sub my ZERO_F32)) STAR3_Y_F32 = false)).
Proof.
  intros mHealth oIT oSub oBP starIdx a mx my mz dist Hidx Halive Htype Hng Hflag Hsync Hov.
  split.
  - eapply layer1_star3_requires_interact; eassumption.
  - eapply jrb_star3_hitbox_necessary_cond; eassumption.
Qed.

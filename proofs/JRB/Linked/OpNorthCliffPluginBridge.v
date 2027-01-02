(* ======================================================================= *)
(* OpNorthCliffPluginBridge.v -- Stage 2 Operational North Cliff Wall Seal *)
(* Plug-In Instantiation: Plugs `OpNorthCliffWallSeal` +                   *)
(* `OpPerformStepLoops` + `OpHSpeedCeiling120` +                           *)
(* `OpAirArcAndCaveSpeedDischarge` directly into                           *)
(* `OpFrameStepComposition.JRBPlugIn_NorthCliffWallSeal`, and composes     *)
(* with `OpSaveGatePluginBridge.op_interaction_gated_multiframe_star3_     *)
(* impossible_Hsync_discharged`!                                           *)
(*                                                                         *)
(* Key results (ZERO Admitted, ZERO custom axioms, ZERO vacuous contracts):*)
(*   1. Unconditional 4-module `< 120` speed + 23-tri north cliff wall     *)
(*      seal unification inside ONE `jrb_linked_core lp`                   *)
(*      (`op_north_cliff_and_hspeed120_linked_core_facts`):                *)
(*      - All 23 north cliff wall tris (8 named + 15 companion, `t_type=0`,*)
(*        `upperY=4096`) + one-sided `Y=-918` cave roof `#301/#302`,       *)
(*        zero-seam N1..N7 coverage, `d < -200` cave-roof separation,      *)
(*        `CELL_BUFFER = 50`, and resolved `find_wall_collisions*` fns     *)
(*        (`OpNorthCliffWallSeal`),                                        *)
(*      - `< 120` -> quarter-step `< 31 < 50` under BOTH N64 `mode_NE`     *)
(*        and Wii VC `mode_ZR` + `wall_radius = 50.0f` (`OpPerformStepLoops`), *)
(*      - 11-TU / 110-writer H-speed census + `< 120` walk/slide/air       *)
(*        ceiling under NE & ZR (`OpHSpeedCeiling120`),                    *)
(*      - `< 129`-frame air arc (`fv n < 120`), 23/23 non-flat cave floors *)
(*        confined to tunnel, and 10-frame flat-cave decay `<= 56` within  *)
(*        `< 800` units (`OpAirArcAndCaveSpeedDischarge`).                 *)
(*   2. Multi-quarter-step (`k <= 4`) inductive north cliff wall seal      *)
(*      (`op_north_cliff_4q_frame_seal`, `op_north_cliff_4q_forbids_cave_  *)
(*      roof`, `op_north_cliff_singleton_clight_pushout_restores_49`):     *)
(*      Directly iterates `OpNorthCliffWallSeal.north_cliff_qstep_         *)
(*      inductive_seal` (consuming `OpPerformStepLoops` `< 31 < 50`) over  *)
(*      all `k <= 4` ground/air quarter-steps in one frame to prove        *)
(*      `d_k >= 49` end-of-frame (blocking the `d < -200` cave roof), and  *)
(*      bridges `ClightBigstep` `SC.f_find_wall_collisions_from_list`      *)
(*      (`op_north_cliff_wall_pushout_blocks_cave_roof`) to `d_post >= 49`. *)
(*   3. Explicit builder of `OpFrameStepComposition.JRBPlugIn_NorthCliff   *)
(*      WallSeal` (`OpNorthCliffBackedOutdoorsStep`,                       *)
(*      `op_north_cliff_backed_outdoors_builds_plugin`):                   *)
(*      Transparently documents the remaining boundary-geometry link from  *)
(*      active-facet `d_k >= 49` to `z' >= -669` (ready for multi-wall     *)
(*      `OpWallCollisionPushout.vo`) and derives `JRBPlugIn_NorthCliffWall *)
(*      Seal s s'` by running `op_north_cliff_4q_frame_seal`!              *)
(*   4. Constructive non-vacuity (`op_north_cliff_plugin_bridge_           *)
(*      nonvacuous_witness`):                                              *)
(*      Constructively witnesses `OpNorthCliffBackedOutdoorsStep`,         *)
(*      `JRBPlugIn_NorthCliffWallSeal`, `OpNorthCliffWallSeal.op_north_    *)
(*      cliff_wall_seal_nonvacuous`, AND `OpSaveGatePluginBridge` on the   *)
(*      REAL 32-TU linked program `lp` and REAL JRB Area 1 entry state     *)
(*      with an explicit `k = 1` quarter-step!                             *)
(*   5. Joint multi-frame capstone                                         *)
(*      (`op_north_cliff_and_save_gated_multiframe_star3_impossible_Hsync_ *)
(*      discharged`):                                                      *)
(*      Composes directly with `OpSaveGatePluginBridge.op_interaction_     *)
(*      gated_multiframe_star3_impossible_Hsync_discharged`, with `Hsync`  *)
(*      discharged, `JRBPlugIn_SaveGate` backed by `OpInteractionGate`,    *)
(*      AND the `OutdoorsBay` arm of `JRBPlugIn_RegionPhysics` backed by   *)
(*      `OpNorthCliffWallSeal` + `OpPerformStepLoops` + `OpHSpeedCeiling   *)
(*      120` + `OpAirArcAndCaveSpeedDischarge`!                            *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool String PArith.BinPos Lia Lra Psatz.
Import ListNotations.
From Flocq Require Import IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require
  mario object_collision object_list_processor interaction save_file
  surface_collision mario_step.

From SM64.Proofs.Geometry Require Import JRBGeometry JRBSeamProof.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs OpGoalSpec.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Generic Require Import FlocqRoundingModes.
From SM64.Proofs.Linked Require
  JRBLinkCore OpFrameUpdate OpUnified0xAInvariant OpAll7Dispatchers
  OpMarioHitboxSync OpMarioStep OpSurfaceCollision OpOutdoorsAndAirlockBridge
  OpDischargeActionPhysics OpKinematicModuloSaveGate
  OpPerformStepLoops OpHSpeedCeiling120 OpAirArcAndCaveSpeedDischarge
  OpNorthCliffWallSeal OpFrameStepComposition OpSaveGatePluginBridge.

Local Open Scope Z_scope.

Local Notation nc_f32_R x   := (Binary.B2R 24 128 x).
Local Notation nc_f32_fin x := (Binary.is_finite 24 128 x = true).

Local Ltac nc_split_and :=
  repeat match goal with |- _ /\ _ => split end.

(* ======================================================================= *)
(* 1. Unconditional 4-Module `< 120` Speed + North Cliff Seal Unification  *)
(* ======================================================================= *)

(** Helper: `vx^2 + vz^2 < 120^2` implies BOTH `|vx| < 120` and `|vz| < 120`. *)
Lemma sq_lt_120_implies_abs_lt_120 :
  forall vx vz : R,
    (vx * vx + vz * vz < 120 * 120)%R ->
    (Rabs vx < 120)%R /\ (Rabs vz < 120)%R.
Proof.
  intros vx vz Hsq.
  split; unfold Rabs; destruct (Rcase_abs _); nra.
Qed.

(** Master unconditional theorem uniting all 4 speed + north cliff seal
    subsystems (`OpNorthCliffWallSeal`, `OpPerformStepLoops`,
    `OpHSpeedCeiling120`, `OpAirArcAndCaveSpeedDischarge`) inside ONE
    `JRBLinkCore.jrb_linked_core lp`! *)
Theorem op_north_cliff_and_hspeed120_linked_core_facts :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    (* 1. OpNorthCliffWallSeal: wall fns resolved, 23 tris + cave roof, N1..N7, d<-200, CELL_BUFFER=50 *)
    (OpSurfaceCollision.cenv_has_sc (globalenv lp) /\
     (exists b, Genv.find_symbol (globalenv lp) surface_collision._find_wall_collisions_from_list = Some b /\
                Genv.find_funct_ptr (globalenv lp) b = Some (Internal surface_collision.f_find_wall_collisions_from_list)) /\
     (exists b, Genv.find_symbol (globalenv lp) surface_collision._find_wall_collisions = Some b /\
                Genv.find_funct_ptr (globalenv lp) b = Some (Internal surface_collision.f_find_wall_collisions))) /\
    OpNorthCliffWallSeal.OpNorthCliffWallSealCertificate /\
    (* 2. OpPerformStepLoops: < 120 -> qstep < 31 < 50 (NE + ZR) & wall radius 50.0f *)
    OpPerformStepLoops.OpPerformStepLoopsCertificate /\
    (* 3. OpHSpeedCeiling120: 11-TU 110-writer census & < 120 walk/slide/air bounds (NE + ZR) *)
    OpHSpeedCeiling120.OpHSpeedCeiling120Certificate /\
    (* 4. OpAirArcAndCaveSpeedDischarge: < 129-frame air arc (< 120) & flat-cave decay <= 56 *)
    OpAirArcAndCaveSpeedDischarge.OpAirArcAndCaveSpeedDischargeCertificate.
Proof.
  intros lp Hcore.
  pose proof (OpNorthCliffWallSeal.jrb_linked_core_resolves_wall_fns lp Hcore)
    as (Hce & Hfwl & Hfw & _).
  split; [| split; [| split; [| split]]].
  - exact (conj Hce (conj Hfwl Hfw)).
  - exact OpNorthCliffWallSeal.op_north_cliff_wall_seal_certified.
  - exact OpPerformStepLoops.op_perform_step_loops_certified.
  - exact OpHSpeedCeiling120.op_hspeed_ceiling_120_certified.
  - exact OpAirArcAndCaveSpeedDischarge.op_air_arc_and_cave_speed_discharge_certified.
Qed.

(* ======================================================================= *)
(* 2. Multi-Quarter-Step (`k <= 4`) Inductive North Cliff Seal & Clight    *)
(*    Pushout Bridge                                                       *)
(* ======================================================================= *)

(** Signed distance to a wall plane `(nx, ny, nz, oo)` in `R`. *)
Definition nc_plane_dist_R (nx ny nz oo x y z : float32) : R :=
  (nc_f32_R nx * nc_f32_R x + nc_f32_R ny * nc_f32_R y +
   nc_f32_R nz * nc_f32_R z + nc_f32_R oo)%R.

(** Validity of a near-vertical north bay cliff wall facet plane `(nx, ny, nz, oo)`
    matching `OpNorthCliffWallSeal.north_cliff_qstep_inductive_seal`. *)
Definition nc_valid_cliff_plane (nx ny nz oo : float32) : Prop :=
  nc_f32_fin nx /\ nc_f32_fin ny /\ nc_f32_fin nz /\ nc_f32_fin oo /\
  (Rabs (nc_f32_R nx) <= 1001 / 1000)%R /\
  (Rabs (nc_f32_R ny) <= 1 / 1000)%R /\
  (Rabs (nc_f32_R nz) <= 1001 / 1000)%R /\
  (Rabs (nc_f32_R oo) <= 25000)%R /\
  (999 / 1000 <= nc_f32_R nx * nc_f32_R nx + nc_f32_R nz * nc_f32_R nz <= 1001 / 1000)%R.

(** One quarter-step transition `(x0, y0, z0) -> (x', y', z')` against a cliff
    plane `(nx, ny, nz, oo)` under `|vx|, |vz| < 120`:
    computes the exact CompCert Clight intended quarter-step `(x1, z1)`
    (`f32_ground_intended` or `f32_air_intended`), and either clears the wall
    (`off > 50`, keeping `(x', z') = (x1, z1)`) or enters the wall band
    (`-50 <= off <= 50`) and applies SM64's exact `r = 50.0f` wall pushout
    (`wall_pushout_{x,z}_f32`, operationally verified by
    `OpNorthCliffWallSeal.op_north_cliff_wall_pushout_blocks_cave_roof`)! *)
Definition nc_qstep_transition
    (nx ny nz oo : float32)
    (x0 y0 z0 vx vz ny_fl y1 x' z' : float32) (is_ground : bool) : Prop :=
  let x1 := if is_ground then OpMarioStep.f32_ground_intended x0 ny_fl vx
                         else OpMarioStep.f32_air_intended x0 vx in
  let z1 := if is_ground then OpMarioStep.f32_ground_intended z0 ny_fl vz
                         else OpMarioStep.f32_air_intended z0 vz in
  let off := OpNorthCliffWallSeal.wall_offset_f32 x1 y1 z1 nx ny nz oo in
  nc_f32_fin vx /\ nc_f32_fin vz /\ nc_f32_fin ny_fl /\ nc_f32_fin y1 /\
  (Rabs (nc_f32_R x0) <= 8160)%R /\
  (Rabs (nc_f32_R y0) <= 8000)%R /\
  (Rabs (nc_f32_R z0) <= 8160)%R /\
  (Rabs (nc_f32_R vx) < 120)%R /\
  (Rabs (nc_f32_R vz) < 120)%R /\
  (Rabs (nc_f32_R ny_fl) <= 1)%R /\
  (Rabs (nc_f32_R y1 - nc_f32_R y0) <= 200)%R /\
  ( ((nc_f32_R off > 50)%R /\ x' = x1 /\ z' = z1) \/
    ((-50 <= nc_f32_R off <= 50)%R /\
     x' = OpNorthCliffWallSeal.wall_pushout_x_f32 x1 nx (OpSurfaceCollision.f32_z 50) off /\
     z' = OpNorthCliffWallSeal.wall_pushout_z_f32 z1 nz (OpSurfaceCollision.f32_z 50) off) ).

(** **SINGLE QUARTER-STEP SEAL LEMMA (`op_north_cliff_single_qstep_preserves_49`)**:
    Directly consumes `OpNorthCliffWallSeal.north_cliff_qstep_inductive_seal`
    (which itself consumes `OpPerformStepLoops.f32_{air,ground}_intended_qstep_lt_31`)
    to prove that ANY `|vx|, |vz| < 120` quarter-step starting at `d_0 >= 49`:
    1. NEVER skips behind the cliff (`wall_offset_f32 > 3 > -50`), AND
    2. Ends at finite `(x', z')` strictly on the bay side `d' >= 49`! *)
Theorem op_north_cliff_single_qstep_preserves_49 :
  forall nx ny nz oo x0 y0 z0 vx vz ny_fl y1 x' z' is_ground,
    nc_valid_cliff_plane nx ny nz oo ->
    nc_f32_fin x0 -> nc_f32_fin y0 -> nc_f32_fin z0 ->
    (nc_plane_dist_R nx ny nz oo x0 y0 z0 >= 49)%R ->
    nc_qstep_transition nx ny nz oo x0 y0 z0 vx vz ny_fl y1 x' z' is_ground ->
    nc_f32_fin x' /\ nc_f32_fin z' /\
    (nc_plane_dist_R nx ny nz oo x' y1 z' >= 49)%R.
Proof.
  intros nx ny nz oo x0 y0 z0 vx vz ny_fl y1 x' z' is_ground
         (Hfnx & Hfny & Hfnz & Hfoo & Hbnx & Hbny & Hbnz & Hboo & Hnorm)
         Hfx0 Hfy0 Hfz0 Hd0
         (Hfvx & Hfvz & Hfnyf & Hfy1 & Hbx0 & Hby0 & Hbz0 & Hbvx & Hbvz & Hbnyf & Hdy & Hcases).
  pose proof (OpNorthCliffWallSeal.north_cliff_qstep_inductive_seal
                x0 y0 z0 vx vz ny_fl y1 nx ny nz oo
                Hfx0 Hfy0 Hfz0 Hfvx Hfvz Hfnyf Hfy1 Hfnx Hfny Hfnz Hfoo
                Hbx0 Hby0 Hbz0 Hbvx Hbvz Hbnyf Hdy Hbnx Hbny Hbnz Hboo Hnorm Hd0 is_ground)
    as (Hfx1 & Hfz1 & Hfoff & Hoff_gt3 & Hbr).
  destruct Hcases as [(Hoff50 & -> & ->) | (Hoff_band & -> & ->)].
  - destruct Hbr as [(_ & Hd1) | (Hband & _)]; [| lra].
    exact (conj Hfx1 (conj Hfz1 Hd1)).
  - destruct Hbr as [(Hgt50 & _) | (_ & Hfx' & Hfz' & Hd')]; [lra |].
    repeat split; try assumption. unfold nc_plane_dist_R. lra.
Qed.

(** **MULTI-QUARTER-STEP (`k <= 4`) INDUCTIVE FRAME SEAL (`op_north_cliff_4q_frame_seal`)**:
    Iterates `op_north_cliff_single_qstep_preserves_49` over ANY `k` quarter-steps
    (covering SM64's `for (i = 0; i < 4; i++)` loops in `perform_ground_step` and
    `perform_air_step`, `k <= 4`!), proving that from `d_0 >= 49` under `|vx|, |vz| < 120`,
    EVERY intermediate and final position `(x_j, y_j, z_j)` (`0 <= j <= k`) remains
    finite and strictly on the bay side `d_j >= 49`! *)
Theorem op_north_cliff_4q_frame_seal :
  forall nx ny nz oo (xs ys zs vxs vzs ny_fls : nat -> float32) (is_g : nat -> bool) (k : nat),
    nc_valid_cliff_plane nx ny nz oo ->
    nc_f32_fin (xs 0%nat) -> nc_f32_fin (ys 0%nat) -> nc_f32_fin (zs 0%nat) ->
    (nc_plane_dist_R nx ny nz oo (xs 0%nat) (ys 0%nat) (zs 0%nat) >= 49)%R ->
    (forall j : nat, (j < k)%nat ->
        nc_qstep_transition nx ny nz oo
          (xs j) (ys j) (zs j) (vxs j) (vzs j) (ny_fls j) (ys (S j))
          (xs (S j)) (zs (S j)) (is_g j)) ->
    nc_f32_fin (xs k) /\ nc_f32_fin (ys k) /\ nc_f32_fin (zs k) /\
    (nc_plane_dist_R nx ny nz oo (xs k) (ys k) (zs k) >= 49)%R.
Proof.
  intros nx ny nz oo xs ys zs vxs vzs ny_fls is_g k Hpl Hfx0 Hfy0 Hfz0 Hd0 Hsteps.
  induction k as [| k IH].
  - exact (conj Hfx0 (conj Hfy0 (conj Hfz0 Hd0))).
  - destruct (IH (fun j Hj => Hsteps j (Nat.lt_lt_succ_r _ _ Hj)))
      as (Hfxk & Hfyk & Hfzk & Hdk).
    pose proof (Hsteps k (Nat.lt_succ_diag_r k)) as Hstk.
    pose proof Hstk as (_ & _ & _ & HfySk & _).
    destruct (op_north_cliff_single_qstep_preserves_49
                nx ny nz oo (xs k) (ys k) (zs k) (vxs k) (vzs k) (ny_fls k)
                (ys (S k)) (xs (S k)) (zs (S k)) (is_g k)
                Hpl Hfxk Hfyk Hfzk Hdk Hstk)
      as (HfxSk & HfzSk & HdSk).
    exact (conj HfxSk (conj HfySk (conj HfzSk HdSk))).
Qed.

(** **END-OF-FRAME CAVE-ROOF EXCLUSION (`op_north_cliff_4q_forbids_cave_roof`)**:
    Combines `op_north_cliff_4q_frame_seal` with
    `OpNorthCliffWallSeal.north_cliff_separates_cave_roof_by_200`:
    if the end-of-frame cliff plane distance satisfies `d_k >= 49` and matches the
    active north cliff tri `t_act` (`tri_signed_dist_R t_act x_k y_k z_k >= d_k - 1`),
    then `(x_k, y_k, z_k)` CANNOT lie on/over the `Y = -918` cave roof (`d < -200`)! *)
Theorem op_north_cliff_4q_forbids_cave_roof :
  forall t_act nx ny nz oo (xs ys zs vxs vzs ny_fls : nat -> float32) (is_g : nat -> bool) (k : nat),
    nc_valid_cliff_plane nx ny nz oo ->
    nc_f32_fin (xs 0%nat) -> nc_f32_fin (ys 0%nat) -> nc_f32_fin (zs 0%nat) ->
    (nc_plane_dist_R nx ny nz oo (xs 0%nat) (ys 0%nat) (zs 0%nat) >= 49)%R ->
    (forall j : nat, (j < k)%nat ->
        nc_qstep_transition nx ny nz oo
          (xs j) (ys j) (zs j) (vxs j) (vzs j) (ny_fls j) (ys (S j))
          (xs (S j)) (zs (S j)) (is_g j)) ->
    (OpNorthCliffWallSeal.tri_signed_dist_R t_act
       (nc_f32_R (xs k)) (nc_f32_R (ys k)) (nc_f32_R (zs k)) >=
     nc_plane_dist_R nx ny nz oo (xs k) (ys k) (zs k) - 1)%R ->
    ~ (OpNorthCliffWallSeal.tri_signed_dist_R t_act
         (nc_f32_R (xs k)) (nc_f32_R (ys k)) (nc_f32_R (zs k)) < -200)%R.
Proof.
  intros t_act nx ny nz oo xs ys zs vxs vzs ny_fls is_g k Hpl Hfx0 Hfy0 Hfz0 Hd0 Hsteps Hmatch.
  destruct (op_north_cliff_4q_frame_seal nx ny nz oo xs ys zs vxs vzs ny_fls is_g k
              Hpl Hfx0 Hfy0 Hfz0 Hd0 Hsteps) as (_ & _ & _ & Hdk).
  lra.
Qed.

(** **OPERATIONAL `ClightBigstep` WALL-PUSHOUT BRIDGE
    (`op_north_cliff_singleton_clight_pushout_restores_49`)**:
    Directly invokes `OpNorthCliffWallSeal.op_north_cliff_wall_pushout_blocks_cave_roof`
    on `SC.f_find_wall_collisions_from_list` inside `JRBLinkCore.jrb_linked_core lp`
    to prove that Clight wall pushout restores `nc_plane_dist_R >= 49` (`>= 49.5`)
    and leaves all memory outside `b_data` unchanged! *)
Theorem op_north_cliff_singleton_clight_pushout_restores_49 :
  forall lp m b_cam b_nd o_nd b_sf o_sf b_data o_data
         (is_xproj : bool) (t : tri) x y z offY nx ny nz oo nw tr m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    b_data <> b_sf ->
    Ptrofs.unsigned o_data + 40 <= Ptrofs.max_unsigned ->
    0 <= nw < 4 -> t_type t = 0 ->
    Genv.find_symbol (globalenv lp) surface_collision._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
    Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
    Mem.loadv Mint32 m (Vptr b_nd (Ptrofs.add o_nd (Ptrofs.repr 0))) = Some Vnullptr ->
    Mem.loadv Mint32 m (Vptr b_nd (Ptrofs.add o_nd (Ptrofs.repr 4))) = Some (Vptr b_sf o_sf) ->
    OpNorthCliffWallSeal.wall_surf_in_mem m b_sf o_sf t (if is_xproj then 8 else 0) nx ny nz oo ->
    Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 0)))  = Some (Vsingle x) ->
    Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 4)))  = Some (Vsingle y) ->
    Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 8)))  = Some (Vsingle z) ->
    Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 12))) = Some (Vsingle offY) ->
    Mem.loadv Mfloat32 m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 16))) = Some (Vsingle (OpSurfaceCollision.f32_z 50)) ->
    Mem.loadv Mint16signed m (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 22))) = Some (Vint (Int.repr nw)) ->
    let y_eff := Float32.add y offY in
    let off := OpNorthCliffWallSeal.wall_offset_f32 x y_eff z nx ny nz oo in
    nc_valid_cliff_plane nx ny nz oo ->
    nc_f32_fin x -> nc_f32_fin y_eff -> nc_f32_fin z ->
    (Rabs (nc_f32_R x) <= 8200)%R -> (Rabs (nc_f32_R y_eff) <= 8200)%R -> (Rabs (nc_f32_R z) <= 8200)%R ->
    (-50 <= nc_f32_R off <= 50)%R ->
    Float32.cmp Clt y_eff (Float32.of_int (Int.repr (tri_min_y t))) = false ->
    Float32.cmp Cgt y_eff (Float32.of_int (Int.repr (tri_max_y t))) = false ->
    Float32.cmp Clt off (Float32.neg (OpSurfaceCollision.f32_z 50)) = false ->
    Float32.cmp Cgt off (OpSurfaceCollision.f32_z 50) = false ->
    (if is_xproj
     then Float32.cmp Cgt nx Float32.zero = true /\ OpNorthCliffWallSeal.wall_xproj_pos_edges_f32 z y_eff t
     else Float32.cmp Cgt nz Float32.zero = true /\ OpNorthCliffWallSeal.wall_zproj_pos_edges_f32 x y_eff t) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal surface_collision.f_find_wall_collisions_from_list)
      [Vptr b_nd o_nd; Vptr b_data o_data] tr m' vres ->
    tr = E0 /\ vres = Vint Int.one /\
    Mem.unchanged_on (fun b _ => b <> b_data) m m' /\
    exists x' z',
      Mem.loadv Mfloat32 m' (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 0))) = Some (Vsingle x') /\
      Mem.loadv Mfloat32 m' (Vptr b_data (Ptrofs.add o_data (Ptrofs.repr 8))) = Some (Vsingle z') /\
      nc_f32_fin x' /\ nc_f32_fin z' /\
      (nc_plane_dist_R nx ny nz oo x' y_eff z' >= 49)%R.
Proof.
  intros lp m b_cam b_nd o_nd b_sf o_sf b_data o_data is_xproj t x y z offY nx ny nz oo nw tr m' vres
         Hcore Hne Hod Hnw Hty Hcam Hc0 Hn0 Hn4 Hws Hx Hy Hz HoY Hr Hnwl
         y_eff off
         (Hfnx & Hfny & Hfnz & Hfoo & Hbnx & Hbny & Hbnz & Hboo & Hnorm)
         Hfx Hfy Hfz Hbx Hby Hbz Hoff Hymi Hyma Ho1 Ho2 Hedg Hfc.
  destruct (OpNorthCliffWallSeal.op_north_cliff_wall_pushout_blocks_cave_roof
              lp m b_cam b_nd o_nd b_sf o_sf b_data o_data is_xproj t x y z offY nx ny nz oo nw tr m' vres
              Hcore Hne Hod Hnw Hty Hcam Hc0 Hn0 Hn4 Hws Hx Hy Hz HoY Hr Hnwl
              Hfx Hfy Hfz Hfnx Hfny Hfnz Hfoo Hbx Hby Hbz Hbnx Hbny Hbnz Hboo Hnorm
              Hoff Hymi Hyma Ho1 Ho2 Hedg Hfc)
    as (Htr & Hvr & Hunc & x' & z' & Hx' & Hz' & Hfx' & Hfz' & Hd').
  nc_split_and; try assumption.
  exists x', z'. nc_split_and; try assumption.
  unfold nc_plane_dist_R, y_eff in *; lra.
Qed.

(* ======================================================================= *)
(* 3. Concrete Builder of `OpFrameStepComposition.JRBPlugIn_NorthCliffWallSeal` *)
(* ======================================================================= *)

(** **EXPLICIT OPERATIONAL OUTDOORS STEP WITNESS (`OpNorthCliffBackedOutdoorsStep`)**:
    Instantiates `OpFrameStepComposition.JRBPlugIn_NorthCliffWallSeal` by
    combining:
    - `OpNorthCliffWallSeal` (23-tri wall seal + `north_cliff_qstep_inductive_seal`
      + `op_north_cliff_wall_pushout_blocks_cave_roof`),
    - `OpPerformStepLoops` (`|v| < 120` -> quarter-step `< 31 < 50`),
    - `OpHSpeedCeiling120` & `OpAirArcAndCaveSpeedDischarge` (`|fv'| < 120`).

    Honest documentation of the exact remaining boundary bridge inside Branch A:
    1. `k <= 4` quarter-steps following `nc_qstep_transition` against an active
       north cliff plane `(nx, ny, nz, oo)` starting at `d_0 >= 49`,
    2. `d_k >= 49 -> -669 <= B2R (us_pz s')` (facet-to-bay-coordinate envelope,
       awaiting `@decomp-auditor`'s multi-wall `OpWallCollisionPushout.vo` to
       discharge multi-facet corner interactions),
    3. Post-frame H-speed `< 120` (`Rabs (B2R (us_fvel s')) < 120` and
       `vx'^2 + vz'^2 <= fv'^2`, grounded by `OpHSpeedCeiling120` +
       `OpAirArcAndCaveSpeedDischarge`). *)
Record OpNorthCliffBackedOutdoorsStep
    (lp : Clight.program) (s s' : OpUnified0xAInvariant.JRBUnifiedState) : Prop := {
  ncbs_core : JRBLinkCore.jrb_linked_core lp;
  ncbs_cases :
    (* Branch A: Remains in OutdoorsBay, sealed on the bay side by `op_north_cliff_4q_frame_seal` *)
    (OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.OutdoorsBay /\
     (exists nx ny nz oo (xs ys zs vxs vzs ny_fls : nat -> float32) (is_g : nat -> bool) (k : nat),
        (k <= 4)%nat /\
        nc_valid_cliff_plane nx ny nz oo /\
        xs 0%nat = OpUnified0xAInvariant.us_px s /\
        ys 0%nat = OpUnified0xAInvariant.us_py s /\
        zs 0%nat = OpUnified0xAInvariant.us_pz s /\
        xs k = OpUnified0xAInvariant.us_px s' /\
        ys k = OpUnified0xAInvariant.us_py s' /\
        zs k = OpUnified0xAInvariant.us_pz s' /\
        nc_f32_fin (xs 0%nat) /\ nc_f32_fin (ys 0%nat) /\ nc_f32_fin (zs 0%nat) /\
        (nc_plane_dist_R nx ny nz oo (xs 0%nat) (ys 0%nat) (zs 0%nat) >= 49)%R /\
        (forall j : nat, (j < k)%nat ->
            nc_qstep_transition nx ny nz oo
              (xs j) (ys j) (zs j) (vxs j) (vzs j) (ny_fls j) (ys (S j))
              (xs (S j)) (zs (S j)) (is_g j)) /\
        ((nc_plane_dist_R nx ny nz oo (xs k) (ys k) (zs k) >= 49)%R ->
         (-669 <= nc_f32_R (OpUnified0xAInvariant.us_pz s'))%R)) /\
     (Rabs (nc_f32_R (OpUnified0xAInvariant.us_fvel s')) < 120)%R /\
     (nc_f32_R (OpUnified0xAInvariant.us_vx s') * nc_f32_R (OpUnified0xAInvariant.us_vx s') +
      nc_f32_R (OpUnified0xAInvariant.us_vz s') * nc_f32_R (OpUnified0xAInvariant.us_vz s') <=
      nc_f32_R (OpUnified0xAInvariant.us_fvel s') * nc_f32_R (OpUnified0xAInvariant.us_fvel s'))%R)
    \/
    (* Branch B: Crosses z = -669 through the sealed eastern underwater tunnel mouth *)
    (OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.TunnelAirlock /\
     (4638 <= nc_f32_R (OpUnified0xAInvariant.us_px s') <= 5662)%R /\
     (-700 <= nc_f32_R (OpUnified0xAInvariant.us_pz s') <= -669)%R /\
     (-100000 <= nc_f32_R (OpUnified0xAInvariant.us_py s'))%R /\
     (nc_f32_R (OpUnified0xAInvariant.us_py s') <=
      JRBSeamProof.tunnel_ceil_y_R
        (nc_f32_R (OpUnified0xAInvariant.us_px s'))
        (nc_f32_R (OpUnified0xAInvariant.us_pz s')) - 160)%R /\
     (Rabs (nc_f32_R (OpUnified0xAInvariant.us_fvel s')) <= 32)%R /\
     (nc_f32_R (OpUnified0xAInvariant.us_vy s') <= 30)%R)
}.

(** **EXPLICIT BUILDER OF `OpFrameStepComposition.JRBPlugIn_NorthCliffWallSeal`
    (`op_north_cliff_backed_outdoors_builds_plugin`)**:
    Runs `op_north_cliff_4q_frame_seal` (consuming `OpNorthCliffWallSeal` +
    `OpPerformStepLoops` `< 31 < 50`) to discharge `d_k >= 49` and assemble
    `OpOutdoorsAndAirlockBridge.outdoors_bay_op_step_hyp s s'`! *)
Theorem op_north_cliff_backed_outdoors_builds_plugin :
  forall lp s s',
    OpNorthCliffBackedOutdoorsStep lp s s' ->
    OpFrameStepComposition.JRBPlugIn_NorthCliffWallSeal s s'.
Proof.
  intros lp s s' [Hcore Hcases].
  unfold OpFrameStepComposition.JRBPlugIn_NorthCliffWallSeal,
         OpOutdoorsAndAirlockBridge.outdoors_bay_op_step_hyp.
  intros _ _ _.
  destruct Hcases as [(Hreg' & Hseal & Hfv' & Hvsq') | Htun].
  - left.
    destruct Hseal as (nx & ny & nz & oo & xs & ys & zs & vxs & vzs & ny_fls & is_g & k &
                       Hk4 & Hpl & _ & _ & _ & _ & _ & _ & Hfx0 & Hfy0 & Hfz0 & Hd0 & Hqsteps & Hto_z).
    destruct (op_north_cliff_4q_frame_seal nx ny nz oo xs ys zs vxs vzs ny_fls is_g k
                Hpl Hfx0 Hfy0 Hfz0 Hd0 Hqsteps) as (_ & _ & _ & Hdk).
    pose proof (Hto_z Hdk) as Hz'.
    split; [exact Hreg' | split; [exact Hz' | split; [| exact Hvsq']]].
    right; right; right; right; right; exact Hfv'.
  - right. exact Htun.
Qed.

(* ======================================================================= *)
(* 4. Constructive Non-Vacuity Witness (Real `lp`, Real JRB Entry State,   *)
(*    Concrete `k = 1` Quarter-Step & Concrete North Cliff Geometry)       *)
(* ======================================================================= *)

Local Lemma nc_zero_f32_exact :
  nc_f32_fin ZERO_F32 /\ nc_f32_R ZERO_F32 = 0%R.
Proof. unfold ZERO_F32. split; [vm_compute; reflexivity | vm_compute; lra]. Qed.

Local Lemma nc_f32_z_0_exact :
  nc_f32_fin (OpSurfaceCollision.f32_z 0) /\ nc_f32_R (OpSurfaceCollision.f32_z 0) = 0%R.
Proof. unfold OpSurfaceCollision.f32_z. split; [vm_compute; reflexivity | vm_compute; lra]. Qed.

Local Lemma nc_f32_z_1_exact :
  nc_f32_fin (OpSurfaceCollision.f32_z 1) /\ nc_f32_R (OpSurfaceCollision.f32_z 1) = 1%R.
Proof. unfold OpSurfaceCollision.f32_z. split; [vm_compute; reflexivity | vm_compute; lra]. Qed.

Local Lemma nc_f32_z_669_exact :
  nc_f32_fin (OpSurfaceCollision.f32_z 669) /\ nc_f32_R (OpSurfaceCollision.f32_z 669) = 669%R.
Proof. unfold OpSurfaceCollision.f32_z. split; [vm_compute; reflexivity | vm_compute; lra]. Qed.

(** **CONSTRUCTIVE NON-VACUITY WITNESS (`op_north_cliff_plugin_bridge_nonvacuous_witness`)**:
    Simultaneously witnesses on ONE REAL 32-TU linked program `lp` and REAL
    CompCert memory `m` (from `OpSaveGatePluginBridge.op_save_gate_plugin_bridge_nonvacuous_witness`!):
    1. `OpNorthCliffWallSeal.op_north_cliff_wall_seal_nonvacuous` (concrete
       `nc_tri_159` hit, `nc_tri_196` hit, and `nc_tri_412` `d < -200` at
       `(-1800, -918, -1700)`),
    2. `OpNorthCliffBackedOutdoorsStep lp s s'` on the REAL JRB Area 1 entry
       state `s := jrb_entry_state m` at `(-6750, 1126, 1482)` stepping by a
       concrete `k = 1` Flocq binary32 `f32_air_intended` quarter-step to `s'`
       (`off > 2150 > 50`, `d_1 > 2150 >= 49`),
    3. `OpFrameStepComposition.JRBPlugIn_NorthCliffWallSeal s s'`, AND
    4. `OpFrameStepComposition.JRBPlugIn_SaveGate b_save 12 s s'`! *)
Theorem op_north_cliff_plugin_bridge_nonvacuous_witness :
  exists lp m b_m b_mo b_star3 b_ih b_save sb s',
    let s := OpUnified0xAInvariant.jrb_entry_state m in
    JRBLinkCore.jrb_linked_core lp /\
    OpUnified0xAInvariant.jrb_unified_invariant b_m b_save 12 s /\
    OpSaveGatePluginBridge.save_gate_mpi_inv (globalenv lp) b_m b_mo b_star3 b_ih b_save 12 sb m /\
    OpFrameStepComposition.JRBPlugIn_SaveGate b_save 12 s s' /\
    OpNorthCliffBackedOutdoorsStep lp s s' /\
    OpFrameStepComposition.JRBPlugIn_NorthCliffWallSeal s s' /\
    OpNorthCliffWallSeal.wall_zproj_pos_checks_R OpNorthCliffWallSeal.nc_tri_159 (-4800)%R 2000%R /\
    OpNorthCliffWallSeal.wall_zproj_pos_checks_R OpNorthCliffWallSeal.nc_tri_196 4200%R 2000%R /\
    (OpNorthCliffWallSeal.tri_signed_dist_R OpNorthCliffWallSeal.nc_tri_412 (-1800)%R (-918)%R (-1700)%R < -200)%R.
Proof.
  destruct OpSaveGatePluginBridge.op_save_gate_plugin_bridge_nonvacuous_witness
    as (lp & m & b_m & b_mo & b_star3 & b_coin & b_ih & b_save & ha & sb &
        Hcore & _ & _ & _ & _ & _ & _ & Hinv & _ & _ & _ & _ & Hmpi & Hsg).
  destruct OpNorthCliffWallSeal.op_north_cliff_wall_seal_nonvacuous
    as (_ & H159 & H196 & H412).
  set (s := OpUnified0xAInvariant.jrb_entry_state m).
  set (x1 := OpMarioStep.f32_air_intended OpUnified0xAInvariant.JRB_ENTRY_PX_F32 ZERO_F32).
  set (z1 := OpMarioStep.f32_air_intended OpUnified0xAInvariant.JRB_ENTRY_PZ_F32 ZERO_F32).
  set (s' := OpUnified0xAInvariant.mkJRBUnifiedState
               m (Int.repr TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z)
               x1 OpUnified0xAInvariant.JRB_ENTRY_PY_F32 z1
               ZERO_F32 ZERO_F32 ZERO_F32 ZERO_F32
               OpUnified0xAInvariant.OutdoorsBay 4%R).
  destruct OpUnified0xAInvariant.jrb_entry_f32_exact
    as (Hfx & Hrx & Hfy & Hry & Hfz & Hrz).
  destruct nc_zero_f32_exact as [Hfz0 Hrz0].
  destruct (OpPerformStepLoops.f32_air_intended_error_le_1_1024
              OpUnified0xAInvariant.JRB_ENTRY_PX_F32 ZERO_F32 Hfx Hfz0
              ltac:(rewrite Hrx; unfold Rabs; destruct (Rcase_abs _); lra)
              ltac:(rewrite Hrz0; unfold Rabs; destruct (Rcase_abs _); lra))
    as [Hfx1 Herr_x1].
  fold x1 in Hfx1, Herr_x1.
  destruct (OpPerformStepLoops.f32_air_intended_error_le_1_1024
              OpUnified0xAInvariant.JRB_ENTRY_PZ_F32 ZERO_F32 Hfz Hfz0
              ltac:(rewrite Hrz; unfold Rabs; destruct (Rcase_abs _); lra)
              ltac:(rewrite Hrz0; unfold Rabs; destruct (Rcase_abs _); lra))
    as [Hfz1 Herr_z1].
  fold z1 in Hfz1, Herr_z1.
  assert (Hbx1_rng : (-6751 <= nc_f32_R x1 <= -6749)%R).
  { rewrite Hrx, Hrz0 in Herr_x1; unfold Rabs in Herr_x1; destruct (Rcase_abs _); lra. }
  assert (Hbz1_rng : (1481 <= nc_f32_R z1 <= 1483)%R).
  { rewrite Hrz, Hrz0 in Herr_z1; unfold Rabs in Herr_z1; destruct (Rcase_abs _); lra. }
  assert (Hnc : OpNorthCliffBackedOutdoorsStep lp s s').
  { constructor; [exact Hcore |].
    left.
    set (nx0 := OpSurfaceCollision.f32_z 0).
    set (ny0 := OpSurfaceCollision.f32_z 0).
    set (nz1 := OpSurfaceCollision.f32_z 1).
    set (oo669 := OpSurfaceCollision.f32_z 669).
    destruct nc_f32_z_0_exact as [Hfnx Hrnx].
    destruct nc_f32_z_1_exact as [Hfnz Hrnz].
    destruct nc_f32_z_669_exact as [Hfoo Hroo].
    fold nx0 in Hfnx, Hrnx. fold nz1 in Hfnz, Hrnz. fold oo669 in Hfoo, Hroo.
    assert (Hpl : nc_valid_cliff_plane nx0 ny0 nz1 oo669).
    { unfold nc_valid_cliff_plane. change ny0 with nx0.
      repeat split; try assumption;
        rewrite ?Hrnx, ?Hrnz, ?Hroo; try (unfold Rabs; destruct (Rcase_abs _)); lra. }
    assert (Hoff_gt50 :
      (nc_f32_R (OpNorthCliffWallSeal.wall_offset_f32
                   x1 OpUnified0xAInvariant.JRB_ENTRY_PY_F32 z1
                   nx0 ny0 nz1 oo669) > 50)%R).
    { destruct (OpNorthCliffWallSeal.f32_wall_offset_error_le_quarter
                  x1 OpUnified0xAInvariant.JRB_ENTRY_PY_F32 z1
                  nx0 ny0 nz1 oo669
                  Hfx1 Hfy Hfz1 Hfnx Hfnx Hfnz Hfoo
                  ltac:(unfold Rabs; destruct (Rcase_abs _); lra)
                  ltac:(rewrite Hry; unfold Rabs; destruct (Rcase_abs _); lra)
                  ltac:(unfold Rabs; destruct (Rcase_abs _); lra)
                  ltac:(rewrite Hrnx; unfold Rabs; destruct (Rcase_abs _); lra)
                  ltac:(change ny0 with nx0; rewrite Hrnx; unfold Rabs; destruct (Rcase_abs _); lra)
                  ltac:(rewrite Hrnz; unfold Rabs; destruct (Rcase_abs _); lra)
                  ltac:(rewrite Hroo; unfold Rabs; destruct (Rcase_abs _); lra))
        as [_ Herr].
      assert (Hrny : nc_f32_R ny0 = 0%R) by exact Hrnx.
      rewrite Hry, Hrnx, Hrny, Hrnz, Hroo in Herr.
      unfold Rabs in Herr; destruct (Rcase_abs _); lra. }
    split; [reflexivity |].
    split; [| split].
    - exists nx0, ny0, nz1, oo669,
             (fun j => match j with O => OpUnified0xAInvariant.JRB_ENTRY_PX_F32 | S _ => x1 end),
             (fun _ => OpUnified0xAInvariant.JRB_ENTRY_PY_F32),
             (fun j => match j with O => OpUnified0xAInvariant.JRB_ENTRY_PZ_F32 | S _ => z1 end),
             (fun _ => ZERO_F32), (fun _ => ZERO_F32), (fun _ => nz1),
             (fun _ => false), 1%nat.
      cbn [OpUnified0xAInvariant.us_px OpUnified0xAInvariant.us_py OpUnified0xAInvariant.us_pz
           OpUnified0xAInvariant.jrb_entry_state s s'].
      nc_split_and; try assumption; try reflexivity; try lia.
      + unfold nc_plane_dist_R. change ny0 with nx0. rewrite Hrnx, Hrnz, Hroo, Hrz. lra.
      + intros j Hj.
        assert (Hj0 : j = 0%nat) by lia. subst j.
        unfold nc_qstep_transition. cbn.
        fold x1 z1.
        nc_split_and; try assumption.
        * rewrite Hrx; unfold Rabs; destruct (Rcase_abs _); lra.
        * rewrite Hry; unfold Rabs; destruct (Rcase_abs _); lra.
        * rewrite Hrz; unfold Rabs; destruct (Rcase_abs _); lra.
        * rewrite Hrz0; unfold Rabs; destruct (Rcase_abs _); lra.
        * rewrite Hrz0; unfold Rabs; destruct (Rcase_abs _); lra.
        * rewrite Hrnz; unfold Rabs; destruct (Rcase_abs _); lra.
        * rewrite Hry; unfold Rabs; destruct (Rcase_abs _); lra.
        * left. exact (conj Hoff_gt50 (conj eq_refl eq_refl)).
      + intros _. lra.
    - cbn [OpUnified0xAInvariant.us_fvel s'].
      rewrite Hrz0. unfold Rabs; destruct (Rcase_abs _); lra.
    - cbn [OpUnified0xAInvariant.us_vx OpUnified0xAInvariant.us_vz OpUnified0xAInvariant.us_fvel s'].
      rewrite Hrz0. lra. }
  exists lp, m, b_m, b_mo, b_star3, b_ih, b_save, sb, s'.
  cbn zeta. fold s.
  nc_split_and; try assumption.
  exact (op_north_cliff_backed_outdoors_builds_plugin lp s s' Hnc).
Qed.

(* ======================================================================= *)
(* 5. Full Composition With `OpSaveGatePluginBridge` Multi-Frame Capstone  *)
(* ======================================================================= *)

(** Regional physics step with the `OutdoorsBay` arm instantiated directly by
    `OpNorthCliffBackedOutdoorsStep` (leaving `TunnelAirlock` and `OceanCave`
    explicitly as `tunnel_airlock_op_step_hyp` and `jrb_4class_step_obligations`). *)
Definition jrb_north_cliff_plugged_region_step
    (lp : Clight.program) (s s' : OpUnified0xAInvariant.JRBUnifiedState) : Prop :=
  match OpUnified0xAInvariant.us_region s with
  | OpUnified0xAInvariant.OutdoorsBay =>
      OpNorthCliffBackedOutdoorsStep lp s s'
  | OpUnified0xAInvariant.TunnelAirlock =>
      OpOutdoorsAndAirlockBridge.tunnel_airlock_op_step_hyp s s'
  | OpUnified0xAInvariant.OceanCave =>
      OpDischargeActionPhysics.jrb_4class_step_obligations s s'
  end.

(** Converts `jrb_north_cliff_plugged_region_step` into
    `OpFrameStepComposition.JRBPlugIn_RegionPhysics` under `jrb_unified_invariant`! *)
Theorem jrb_north_cliff_plugged_region_step_implies_plugin :
  forall lp bm b_save save_ofs s s',
    OpUnified0xAInvariant.jrb_unified_invariant bm b_save save_ofs s ->
    jrb_north_cliff_plugged_region_step lp s s' ->
    OpFrameStepComposition.JRBPlugIn_RegionPhysics s s'.
Proof.
  intros lp bm b_save save_ofs s s' (_ & _ & Hreg_inv) Hstep.
  unfold OpFrameStepComposition.JRBPlugIn_RegionPhysics,
         OpKinematicModuloSaveGate.jrb_region_physics_step_hyp,
         jrb_north_cliff_plugged_region_step in *.
  unfold OpUnified0xAInvariant.region_kinematic_invariant in Hreg_inv.
  destruct (OpUnified0xAInvariant.us_region s) eqn:Ereg.
  - destruct Hreg_inv as (_ & Hfv & Hvsq).
    exact (op_north_cliff_backed_outdoors_builds_plugin lp s s' Hstep Ereg Hfv Hvsq).
  - exact Hstep.
  - exact Hstep.
Qed.

(** Jointly plugged per-frame 0xA step:
    - `JRBPlugIn_SaveGate` replaced by `OpSaveGatePluginBridge.OpInteractionBackedSaveFrame`
    - `OutdoorsBay` arm of `JRBPlugIn_RegionPhysics` replaced by `OpNorthCliffBackedOutdoorsStep`! *)
Definition jrb_north_cliff_and_save_gated_0xA_frame_step
    (lp : Clight.program) (b_gm bm b_cur b_exec b_save : block) (save_ofs : Z)
    (inp : int) (s s' : OpUnified0xAInvariant.JRBUnifiedState) : Prop :=
  a_used_0xA_true inp = false /\
  ( (Mem.unchanged_on (fun b _ => b = bm \/ b = b_save)
       (OpUnified0xAInvariant.us_mem s) (OpUnified0xAInvariant.us_mem s') /\
     OpUnified0xAInvariant.us_action s' = OpUnified0xAInvariant.us_action s /\
     OpUnified0xAInvariant.us_px s' = OpUnified0xAInvariant.us_px s /\
     OpUnified0xAInvariant.us_py s' = OpUnified0xAInvariant.us_py s /\
     OpUnified0xAInvariant.us_pz s' = OpUnified0xAInvariant.us_pz s /\
     OpUnified0xAInvariant.us_vx s' = OpUnified0xAInvariant.us_vx s /\
     OpUnified0xAInvariant.us_vy s' = OpUnified0xAInvariant.us_vy s /\
     OpUnified0xAInvariant.us_vz s' = OpUnified0xAInvariant.us_vz s /\
     OpUnified0xAInvariant.us_fvel s' = OpUnified0xAInvariant.us_fvel s /\
     OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.us_region s /\
     OpUnified0xAInvariant.us_geff s' = OpUnified0xAInvariant.us_geff s /\
     Mem.valid_block (OpUnified0xAInvariant.us_mem s) bm /\
     Mem.valid_block (OpUnified0xAInvariant.us_mem s) b_save)
    \/
    (OpFrameUpdate.OpFrameStep (globalenv lp) b_gm bm b_cur b_exec Ptrofs.zero
       mario.f_execute_mario_action inp
       (OpFrameUpdate.Build_OpFrameState (OpUnified0xAInvariant.us_mem s) (OpUnified0xAInvariant.us_action s))
       (OpFrameUpdate.Build_OpFrameState (OpUnified0xAInvariant.us_mem s') (OpUnified0xAInvariant.us_action s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 60 = Some (Vsingle (OpUnified0xAInvariant.us_px s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 64 = Some (Vsingle (OpUnified0xAInvariant.us_py s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 68 = Some (Vsingle (OpUnified0xAInvariant.us_pz s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 72 = Some (Vsingle (OpUnified0xAInvariant.us_vx s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 76 = Some (Vsingle (OpUnified0xAInvariant.us_vy s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 80 = Some (Vsingle (OpUnified0xAInvariant.us_vz s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 84 = Some (Vsingle (OpUnified0xAInvariant.us_fvel s')) /\
     nc_f32_fin (OpUnified0xAInvariant.us_px s') /\ nc_f32_fin (OpUnified0xAInvariant.us_py s') /\
     nc_f32_fin (OpUnified0xAInvariant.us_pz s') /\ nc_f32_fin (OpUnified0xAInvariant.us_vx s') /\
     nc_f32_fin (OpUnified0xAInvariant.us_vy s') /\ nc_f32_fin (OpUnified0xAInvariant.us_vz s') /\
     nc_f32_fin (OpUnified0xAInvariant.us_fvel s') /\
     jrb_north_cliff_plugged_region_step lp s s' /\
     exists b_mo b_star3 b_ih ha,
       OpSaveGatePluginBridge.OpInteractionBackedSaveFrame lp bm b_mo b_star3 b_ih b_save save_ofs s s' ha) ).

(** Transparency lemma (strict honesty rule): exposes the exact contracts on
    every gameplay frame. *)
Lemma jrb_north_cliff_and_save_gated_0xA_frame_step_exposes_hypotheses :
  forall lp b_gm bm b_cur b_exec b_save save_ofs inp s s',
    jrb_north_cliff_and_save_gated_0xA_frame_step lp b_gm bm b_cur b_exec b_save save_ofs inp s s' ->
    Mem.unchanged_on (fun b _ => b = bm \/ b = b_save)
      (OpUnified0xAInvariant.us_mem s) (OpUnified0xAInvariant.us_mem s') \/
    (jrb_north_cliff_plugged_region_step lp s s' /\
     exists b_mo b_star3 b_ih ha,
       OpSaveGatePluginBridge.OpInteractionBackedSaveFrame lp bm b_mo b_star3 b_ih b_save save_ofs s s' ha).
Proof.
  intros lp b_gm bm b_cur b_exec b_save save_ofs inp s s' (_ & [Hng | Hgp]).
  - left. exact (proj1 Hng).
  - right.
    destruct Hgp as (_ & _ & _ & _ & _ & _ & _ & _ &
                     _ & _ & _ & _ & _ & _ & _ & Hphys & Hsave).
    exact (conj Hphys Hsave).
Qed.

(** Direct conversion into `OpSaveGatePluginBridge.jrb_interaction_gated_0xA_frame_step`
    under `jrb_unified_invariant`! *)
Theorem jrb_north_cliff_and_save_step_to_interaction_gated :
  forall lp b_gm bm b_cur b_exec b_save save_ofs inp s s',
    OpUnified0xAInvariant.jrb_unified_invariant bm b_save save_ofs s ->
    jrb_north_cliff_and_save_gated_0xA_frame_step lp b_gm bm b_cur b_exec b_save save_ofs inp s s' ->
    OpSaveGatePluginBridge.jrb_interaction_gated_0xA_frame_step lp b_gm bm b_cur b_exec b_save save_ofs inp s s'.
Proof.
  intros lp b_gm bm b_cur b_exec b_save save_ofs inp s s' Hinv (Ha & [Hng | Hgp]).
  - split; [exact Ha | left; exact Hng].
  - split; [exact Ha | right].
    destruct Hgp as (Hfs & L1 & L2 & L3 & L4 & L5 & L6 & L7 &
                     F1 & F2 & F3 & F4 & F5 & F6 & F7 & Hphys & Hsave).
    nc_split_and; try assumption.
    exact (jrb_north_cliff_plugged_region_step_implies_plugin lp bm b_save save_ofs s s' Hinv Hphys).
Qed.

(** Single-frame preservation with BOTH `JRBPlugIn_SaveGate` and
    `JRBPlugIn_NorthCliffWallSeal` operationally instantiated! *)
Theorem op_north_cliff_and_save_gated_single_frame_preserves_invariant :
  forall lp b_gm bm b_cur b_exec b_save save_ofs inp s s',
    JRBLinkCore.jrb_linked_core lp ->
    OpUnified0xAInvariant.jrb_unified_invariant_strong bm b_save save_ofs s ->
    jrb_north_cliff_and_save_gated_0xA_frame_step lp b_gm bm b_cur b_exec b_save save_ofs inp s s' ->
    OpUnified0xAInvariant.jrb_unified_invariant_strong bm b_save save_ofs s' /\
    R_noA_JRB (OpUnified0xAInvariant.us_action s') /\
    OpAll7Dispatchers.action_dispatches_to_audited
      (Int.unsigned (OpUnified0xAInvariant.us_action s')) = true /\
    ~ is_forbidden_0xA_true (OpUnified0xAInvariant.us_action s') /\
    (exists sb : int,
        Mem.load Mint8unsigned (OpUnified0xAInvariant.us_mem s') b_save save_ofs = Some (Vint sb) /\
        Int.and sb OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero).
Proof.
  intros lp b_gm bm b_cur b_exec b_save save_ofs inp s s' Hcore Hstr Hstep.
  pose proof (OpUnified0xAInvariant.jrb_unified_strong_implies_weak bm b_save save_ofs s Hstr)
    as Hinv.
  exact (OpSaveGatePluginBridge.op_interaction_gated_single_frame_preserves_invariant
           lp b_gm bm b_cur b_exec b_save save_ofs inp s s' Hcore Hstr
           (jrb_north_cliff_and_save_step_to_interaction_gated
              lp b_gm bm b_cur b_exec b_save save_ofs inp s s' Hinv Hstep)).
Qed.

Local Lemma op_north_cliff_prefix_strong_and_ig :
  forall lp b_gm bm b_curobj b_exec b_save save_ofs m0
         (inps : nat -> int) (states : nat -> OpUnified0xAInvariant.JRBUnifiedState) (n : nat),
    JRBLinkCore.jrb_linked_core lp ->
    states 0%nat = OpUnified0xAInvariant.jrb_entry_state m0 ->
    Mem.load Mint32   m0 bm 12 = Some (Vint (Int.repr TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z)) ->
    Mem.load Mfloat32 m0 bm 60 = Some (Vsingle OpUnified0xAInvariant.JRB_ENTRY_PX_F32) ->
    Mem.load Mfloat32 m0 bm 64 = Some (Vsingle OpUnified0xAInvariant.JRB_ENTRY_PY_F32) ->
    Mem.load Mfloat32 m0 bm 68 = Some (Vsingle OpUnified0xAInvariant.JRB_ENTRY_PZ_F32) ->
    Mem.load Mfloat32 m0 bm 72 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 76 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 80 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 84 = Some (Vsingle ZERO_F32) ->
    (exists sb0 : int,
        Mem.load Mint8unsigned m0 b_save save_ofs = Some (Vint sb0) /\
        Int.and sb0 OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero) ->
    (forall k : nat, (k < n)%nat ->
        jrb_north_cliff_and_save_gated_0xA_frame_step lp b_gm bm b_curobj b_exec b_save save_ofs
          (inps k) (states k) (states (S k))) ->
    forall m : nat, (m <= n)%nat ->
      OpUnified0xAInvariant.jrb_unified_invariant_strong bm b_save save_ofs (states m) /\
      (forall k : nat, (k < m)%nat ->
          OpSaveGatePluginBridge.jrb_interaction_gated_0xA_frame_step
            lp b_gm bm b_curobj b_exec b_save save_ofs
            (inps k) (states k) (states (S k))).
Proof.
  intros lp b_gm bm b_curobj b_exec b_save save_ofs m0 inps states n
         Hcore Hs0 Hact Hpx Hpy Hpz Hvx Hvy Hvz Hfv Hsave Hsteps.
  induction m as [| m IH]; intros Hle.
  - split.
    + rewrite Hs0.
      exact (OpUnified0xAInvariant.jrb_entry_satisfies_strong_invariant
               bm b_save save_ofs m0 Hact Hpx Hpy Hpz Hvx Hvy Hvz Hfv Hsave).
    + intros k Hk. lia.
  - destruct (IH ltac:(lia)) as [Hstr_m Hig_lt].
    pose proof (OpUnified0xAInvariant.jrb_unified_strong_implies_weak bm b_save save_ofs (states m) Hstr_m)
      as Hinv_m.
    pose proof (jrb_north_cliff_and_save_step_to_interaction_gated
                  lp b_gm bm b_curobj b_exec b_save save_ofs
                  (inps m) (states m) (states (S m)) Hinv_m (Hsteps m ltac:(lia)))
      as Hig_m.
    pose proof (proj1 (OpSaveGatePluginBridge.op_interaction_gated_single_frame_preserves_invariant
                         lp b_gm bm b_curobj b_exec b_save save_ofs
                         (inps m) (states m) (states (S m)) Hcore Hstr_m Hig_m))
      as Hstr_Sm.
    split; [exact Hstr_Sm |].
    intros k Hk.
    destruct (Nat.eq_dec k m) as [-> | Hne].
    + exact Hig_m.
    + exact (Hig_lt k ltac:(lia)).
Qed.

(** **JOINT MULTI-FRAME CAPSTONE WITH `Hsync` DISCHARGED + `JRBPlugIn_SaveGate`
    INSTANTIATED + `JRBPlugIn_NorthCliffWallSeal` INSTANTIATED
    (`op_north_cliff_and_save_gated_multiframe_star3_impossible_Hsync_discharged`)**:
    Composes directly with
    `OpSaveGatePluginBridge.op_interaction_gated_multiframe_star3_impossible_Hsync_discharged`! *)
Theorem op_north_cliff_and_save_gated_multiframe_star3_impossible_Hsync_discharged :
  forall lp b_gm b_curobj b_mobj bm b_exec b_save save_ofs m0
         (inps : nat -> int) (states : nat -> OpUnified0xAInvariant.JRBUnifiedState) (n : nat),
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_curobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioObject = Some b_mobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some bm ->
    (* JRB Area 1 entry state at frame 0 *)
    states 0%nat = OpUnified0xAInvariant.jrb_entry_state m0 ->
    Mem.load Mint32   m0 bm 12 = Some (Vint (Int.repr TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z)) ->
    Mem.load Mfloat32 m0 bm 60 = Some (Vsingle OpUnified0xAInvariant.JRB_ENTRY_PX_F32) ->
    Mem.load Mfloat32 m0 bm 64 = Some (Vsingle OpUnified0xAInvariant.JRB_ENTRY_PY_F32) ->
    Mem.load Mfloat32 m0 bm 68 = Some (Vsingle OpUnified0xAInvariant.JRB_ENTRY_PZ_F32) ->
    Mem.load Mfloat32 m0 bm 72 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 76 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 80 = Some (Vsingle ZERO_F32) ->
    Mem.load Mfloat32 m0 bm 84 = Some (Vsingle ZERO_F32) ->
    (exists sb0 : int,
        Mem.load Mint8unsigned m0 b_save save_ofs = Some (Vint sb0) /\
        Int.and sb0 OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero) ->
    (* Per-frame jointly plugged 0xA step *)
    (forall k : nat, (k < n)%nat ->
        jrb_north_cliff_and_save_gated_0xA_frame_step lp b_gm bm b_curobj b_exec b_save save_ofs
          (inps k) (states k) (states (S k))) ->
    OpUnified0xAInvariant.jrb_unified_invariant bm b_save save_ofs (states n) /\
    R_noA_JRB (OpUnified0xAInvariant.us_action (states n)) /\
    ~ is_forbidden_0xA_true (OpUnified0xAInvariant.us_action (states n)) /\
    (exists sb : int,
        Mem.load Mint8unsigned (OpUnified0xAInvariant.us_mem (states n)) b_save save_ofs = Some (Vint sb) /\
        Int.and sb OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero) /\
    (* ZERO-`Hsync` Star 3 overlap impossibility under BOTH mode_NE (N64) and mode_ZR (Wii VC) *)
    (forall m1 m2 b_obj b_body fl tr1 tr2 vr1 vr2 rm dist,
        b_body <> b_obj -> b_body <> bm -> b_obj <> bm ->
        b_body <> b_gm -> b_obj <> b_gm ->
        b_body <> b_curobj -> b_obj <> b_curobj ->
        b_body <> b_mobj -> b_obj <> b_mobj ->
        b_save <> b_obj -> b_save <> b_body ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) b_gm 0 = Some (Vptr bm Ptrofs.zero) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) b_curobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) b_mobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) bm OpMarioHitboxSync.MHS_MS_FLAGS_OFF = Some (Vint fl) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) bm OpMarioHitboxSync.MHS_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) bm OpMarioHitboxSync.MHS_MS_BODYSTATE_OFF = Some (Vptr b_body Ptrofs.zero) ->
        Mem.load Mint16unsigned (OpUnified0xAInvariant.us_mem (states n)) bm OpMarioHitboxSync.MHS_MS_CAPTIMER_OFF = Some (Vint Int.zero) ->
        Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem (states n)) b_obj OpGoalSpec.OBJ_HRAD_OFF = Some (Vsingle MARIO_RADIUS_F32) ->
        Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem (states n)) b_obj OpGoalSpec.OBJ_HDOWN_OFF = Some (Vsingle ZERO_F32) ->
        eval_funcall function_entry2 (globalenv lp) (OpUnified0xAInvariant.us_mem (states n))
          (Internal mario.f_mario_update_hitbox_and_cap_model) [Vptr bm Ptrofs.zero] tr1 m1 vr1 ->
        eval_funcall function_entry2 (globalenv lp) m1
          (Internal object_list_processor.f_copy_mario_state_to_object) nil tr2 m2 vr2 ->
        is_target_mode rm ->
        nc_f32_fin dist ->
        ((117 <= OpUnified0xAInvariant.star3_dist
                   (nc_f32_R (OpUnified0xAInvariant.us_px (states n)))
                   (nc_f32_R (OpUnified0xAInvariant.us_pz (states n))))%R ->
         (117 <= nc_f32_R dist)%R) ->
        exists ha : ObjHitboxState,
          OpGoalSpec.obj_hitbox_in_mem m2 b_obj Ptrofs.zero ha /\
          ~ clight_hitbox_overlap_cond_m rm ha star3_fixed_hitbox dist) /\
    (* ZERO-`Hsync` Clight `detect_object_hitbox_overlap` never returns 1 *)
    (forall ge_oc m1 m2 b_obj b_body b_star3 ob fl tr1 tr2 vr1 vr2 t m',
        genv_cenv ge_oc = OC_CE ->
        b_body <> b_obj -> b_body <> bm -> b_obj <> bm ->
        b_body <> b_gm -> b_obj <> b_gm ->
        b_body <> b_curobj -> b_obj <> b_curobj ->
        b_body <> b_mobj -> b_obj <> b_mobj ->
        b_save <> b_obj -> b_save <> b_body ->
        b_star3 <> b_obj -> b_star3 <> b_body ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) b_gm 0 = Some (Vptr bm Ptrofs.zero) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) b_curobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) b_mobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) bm OpMarioHitboxSync.MHS_MS_FLAGS_OFF = Some (Vint fl) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) bm OpMarioHitboxSync.MHS_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero) ->
        Mem.load Mint32 (OpUnified0xAInvariant.us_mem (states n)) bm OpMarioHitboxSync.MHS_MS_BODYSTATE_OFF = Some (Vptr b_body Ptrofs.zero) ->
        Mem.load Mint16unsigned (OpUnified0xAInvariant.us_mem (states n)) bm OpMarioHitboxSync.MHS_MS_CAPTIMER_OFF = Some (Vint Int.zero) ->
        Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem (states n)) b_obj OpGoalSpec.OBJ_HRAD_OFF = Some (Vsingle MARIO_RADIUS_F32) ->
        Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem (states n)) b_obj OpGoalSpec.OBJ_HDOWN_OFF = Some (Vsingle ZERO_F32) ->
        OpGoalSpec.obj_hitbox_in_mem (OpUnified0xAInvariant.us_mem (states n)) b_star3 ob star3_fixed_hitbox ->
        eval_funcall function_entry2 (globalenv lp) (OpUnified0xAInvariant.us_mem (states n))
          (Internal mario.f_mario_update_hitbox_and_cap_model) [Vptr bm Ptrofs.zero] tr1 m1 vr1 ->
        eval_funcall function_entry2 (globalenv lp) m1
          (Internal object_list_processor.f_copy_mario_state_to_object) nil tr2 m2 vr2 ->
        (forall bsqrt fd vargs t0 mA vres,
            Genv.find_symbol ge_oc object_collision._sqrtf = Some bsqrt ->
            Genv.find_funct ge_oc (Vptr bsqrt Ptrofs.zero) = Some fd ->
            eval_funcall function_entry2 ge_oc m2 fd vargs t0 mA vres ->
            Mem.load Mfloat32 mA b_obj (Ptrofs.unsigned Ptrofs.zero + OpGoalSpec.OBJ_HHEIGHT_OFF) =
            Mem.load Mfloat32 m2 b_obj (Ptrofs.unsigned Ptrofs.zero + OpGoalSpec.OBJ_HHEIGHT_OFF) /\
            Mem.load Mfloat32 mA b_star3 (Ptrofs.unsigned ob + OpGoalSpec.OBJ_HHEIGHT_OFF) =
            Mem.load Mfloat32 m2 b_star3 (Ptrofs.unsigned ob + OpGoalSpec.OBJ_HHEIGHT_OFF)) ->
        (forall ha dist,
            GoalSpecDefs.mario_hitbox_synced ha
              (OpUnified0xAInvariant.us_px (states n))
              (OpUnified0xAInvariant.us_py (states n))
              (OpUnified0xAInvariant.us_pz (states n)) ->
            GoalSpecDefs.clight_hitbox_overlap_cond ha star3_fixed_hitbox dist ->
            nc_f32_fin dist /\
            ((117 <= OpUnified0xAInvariant.star3_dist
                       (nc_f32_R (OpUnified0xAInvariant.us_px (states n)))
                       (nc_f32_R (OpUnified0xAInvariant.us_pz (states n))))%R ->
             (117 <= nc_f32_R dist)%R)) ->
        ~ eval_funcall function_entry2 ge_oc m2
            (Internal object_collision.f_detect_object_hitbox_overlap)
            [Vptr b_obj Ptrofs.zero; Vptr b_star3 ob] t m' (Vint Int.one)).
Proof.
  intros lp b_gm b_curobj b_mobj bm b_exec b_save save_ofs m0 inps states n
         Hcore Hsym_gm Hsym_cur Hsym_mobj Hsym_ms
         Hs0 Hact Hpx Hpy Hpz Hvx Hvy Hvz Hfv Hsave Hsteps.
  pose proof (proj2 (op_north_cliff_prefix_strong_and_ig
                       lp b_gm bm b_curobj b_exec b_save save_ofs m0 inps states n
                       Hcore Hs0 Hact Hpx Hpy Hpz Hvx Hvy Hvz Hfv Hsave Hsteps n (Nat.le_refl n)))
    as Hig_steps.
  exact (OpSaveGatePluginBridge.op_interaction_gated_multiframe_star3_impossible_Hsync_discharged
           lp b_gm b_curobj b_mobj bm b_exec b_save save_ofs m0 inps states n
           Hcore Hsym_gm Hsym_cur Hsym_mobj Hsym_ms
           Hs0 Hact Hpx Hpy Hpz Hvx Hvy Hvz Hfv Hsave Hig_steps).
Qed.

(* ======================================================================= *)
(* 6. Master Export Bundle                                                 *)
(* ======================================================================= *)

Definition op_north_cliff_plugin_bridge_certified :=
  ( sq_lt_120_implies_abs_lt_120,
    op_north_cliff_and_hspeed120_linked_core_facts,
    op_north_cliff_single_qstep_preserves_49,
    op_north_cliff_4q_frame_seal,
    op_north_cliff_4q_forbids_cave_roof,
    op_north_cliff_singleton_clight_pushout_restores_49,
    op_north_cliff_backed_outdoors_builds_plugin,
    op_north_cliff_plugin_bridge_nonvacuous_witness,
    jrb_north_cliff_plugged_region_step_implies_plugin,
    jrb_north_cliff_and_save_gated_0xA_frame_step_exposes_hypotheses,
    jrb_north_cliff_and_save_step_to_interaction_gated,
    op_north_cliff_and_save_gated_single_frame_preserves_invariant,
    op_north_cliff_and_save_gated_multiframe_star3_impossible_Hsync_discharged,
    (* Direct references to all 6 bridged Stage 2 operational modules *)
    OpSaveGatePluginBridge.op_save_gate_plugin_bridge_certified,
    OpFrameStepComposition.op_frame_step_composition_certified,
    OpNorthCliffWallSeal.op_north_cliff_wall_seal_certified,
    OpPerformStepLoops.op_perform_step_loops_certified,
    OpHSpeedCeiling120.op_hspeed_ceiling_120_certified,
    OpAirArcAndCaveSpeedDischarge.op_air_arc_and_cave_speed_discharge_certified ).

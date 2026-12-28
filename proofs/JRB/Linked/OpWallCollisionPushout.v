(* ======================================================================= *)
(* OpWallCollisionPushout.v -- Stage 2 Operational `ClightBigstep` Proof   *)
(* of Wall Collision Pushout & Generic No-Tunneling over `jrb_linked_core` *)
(*                                                                         *)
(* Composes directly over `JRBLinkCore.jrb_linked_core lp`,                *)
(* `OpSurfaceCollision`, `OpPerformStepLoops`, `OpOutdoorsAndAirlockBridge`*)
(* (`|v| < 120`, quarter-step `< 31 < 50` wall collision radius):          *)
(*                                                                         *)
(*   1. Linked-core struct layouts (`Surface`, `SurfaceNode`,              *)
(*      `WallCollisionData`, `NumTimesCalled`, `__732`), `Internal`        *)
(*      resolution of `SC.f_find_wall_collisions_from_list`,               *)
(*      `SC.f_find_wall_collisions`, and                                   *)
(*      `mario.f_resolve_and_return_wall_collisions`, plus exact `50.0f`   *)
(*      wall-radius pinning (`OpPerformStepLoops.quarter_step_wall_radius_ *)
(*      50_pinned`).                                                       *)
(*   2. Exact Flocq IEEE-754 binary32 wall-offset, wall-pushout, and       *)
(*      generic no-tunneling arithmetic under BOTH `mode_NE` (N64) and     *)
(*      `mode_ZR` (Wii VC): starting on the front/bay side `d_0 >= 0`,     *)
(*      any `< 31`-unit quarter-step (`|v| < 120`) satisfies               *)
(*      `d_intended > -33 > -50`, so it CANNOT skip `(-50, +50)` —         *)
(*      `find_wall_collisions` MUST trigger and push Mario back to         *)
(*      `d_post > 49 > 0` (strictly on the front/bay side!).               *)
(*   3. Full `ClightBigstep.eval_funcall` / `exec_stmt` operational proof  *)
(*      on `SC.f_find_wall_collisions_from_list` (in-bounds wall pushout   *)
(*      on both singleton lists and general acyclic wall lists, handling   *)
(*      BOTH `SURFACE_FLAG_X_PROJECTION` and Z-projection, plus camera/    *)
(*      vanish-cap guards and exact memory framing outside `colData`).     *)
(*   4. Full `ClightBigstep.eval_funcall` operational proof on             *)
(*      `SC.f_find_wall_collisions` (in-bounds cell lookup + dynamic/      *)
(*      static wall lists + `gNumCalls.wall` update) and                   *)
(*      `mario.f_resolve_and_return_wall_collisions` (stack `WallCollision *)
(*      Data`, `find_wall_collisions` call, `pos[0..2]` writeback, and     *)
(*      non-null wall pointer return).                                     *)
(*   5. End-to-end linked no-tunneling composition (`|v| < 120` ->         *)
(*      `d_post > 49 > 0`), constructive non-vacuity witness over          *)
(*      `JRBLinkCore.jrb_linked_core_inhabited`, and master certificate    *)
(*      `op_wall_collision_pushout_certified`.                             *)
(*                                                                         *)
(* Zero Admitted, zero custom Axiom/Parameter, zero unpinned constants.    *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool Lia Lra Psatz.
Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Generic_fmt
  Core.FLT Core.Ulp IEEE754.Binary IEEE754.BinarySingleNaN IEEE754.Bits.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require surface_collision mario mario_step.
From SM64.Proofs.Generic Require SymbolicLinking.
From SM64.Proofs.Linked Require
  JRBLinkCore OpSurfaceCollision OpMarioStep OpPerformStepLoops
  OpOutdoorsAndAirlockBridge.

Module SC := SM64.Generated.surface_collision.
Module M  := SM64.Generated.mario.
Module MS := SM64.Generated.mario_step.

Local Notation f32_R x   := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

(* ======================================================================= *)
(* 1. Linked-Core Grounding, Struct Layouts & Exact SM64 Wall Constants    *)
(* ======================================================================= *)

(** Exact unmodified SM64 `-DVERSION_JP=1` wall-collision constants (all
    pinned against `sm64/include/surface_terrains.h` & `surface_collision.h`). *)
Definition WCP_SURFACE_FLAG_X_PROJECTION : Z := 8.    (* 1 << 3 *)
Definition WCP_SURFACE_CAMERA_BOUNDARY   : Z := 114.  (* 0x0072 *)
Definition WCP_SURFACE_VANISH_CAP_WALLS  : Z := 123.  (* 0x007B *)
Definition WCP_SPATIAL_PARTITION_WALLS   : Z := 2.
Definition WCP_LEVEL_BOUNDARY_MAX        : Z := 8192.
Definition WCP_CELL_SIZE                 : Z := 1024.
Definition WCP_NUM_CELLS_INDEX           : Z := 15.

(** Exact `ppc-eabi` offsets in `struct Surface` (sizeof 48) and
    `struct NumTimesCalled` (sizeof 6), extending `OpSurfaceCollision`. *)
Definition WCP_SURF_TYPE_OFF   : Z := 0.
Definition WCP_SURF_FLAGS_OFF  : Z := 4.
Definition WCP_SURF_LOWERY_OFF : Z := 6.
Definition WCP_SURF_UPPERY_OFF : Z := 8.
Definition WCP_SURF_V1_OFF     : Z := 10.
Definition WCP_SURF_V2_OFF     : Z := 16.
Definition WCP_SURF_V3_OFF     : Z := 22.
Definition WCP_SURF_NORMAL_OFF : Z := 28.
Definition WCP_SURF_OO_OFF     : Z := 40.
Definition WCP_NTC_WALL_OFF    : Z := 4.

(** Exact IEEE-754 single-precision bit patterns pinned in `surface_collision.c`
    and `mario_step.c`. *)
Definition WCP_F32_ZERO : float32 := Float32.of_bits (Int.repr 0).
Definition WCP_F32_50   : float32 := Float32.of_bits (Int.repr 1112014848). (* 50.0f  = 0x42480000 *)
Definition WCP_F32_200  : float32 := Float32.of_bits (Int.repr 1128792064). (* 200.0f = 0x43480000 *)

Lemma wcp_f32_constants_exact :
  f32_fin WCP_F32_ZERO /\ f32_R WCP_F32_ZERO = 0%R /\
  f32_fin WCP_F32_50   /\ f32_R WCP_F32_50   = 50%R /\
  f32_fin WCP_F32_200  /\ f32_R WCP_F32_200  = 200%R.
Proof.
  unfold WCP_F32_ZERO, WCP_F32_50, WCP_F32_200.
  repeat split; try (vm_compute; reflexivity); vm_compute; lra.
Qed.

(** Ident equalities between `mario.v` and `surface_collision.v` (identical
    string identifiers under CompCert's `$"..."` interning). *)
Lemma wcp_ident_eqs :
  M._find_wall_collisions = SC._find_wall_collisions /\
  M._WallCollisionData    = SC._WallCollisionData /\
  M._Surface              = SC._Surface /\
  M._x                    = SC._x /\
  M._y                    = SC._y /\
  M._z                    = SC._z /\
  M._offsetY              = SC._offsetY /\
  M._radius               = SC._radius /\
  M._numWalls             = SC._numWalls /\
  M._walls                = SC._walls.
Proof. repeat split; reflexivity. Qed.

(** Extended `Surface` / `NumTimesCalled` layout check on `SC.prog`'s `cenv`. *)
Lemma wcp_sc_extra_layouts_exact :
  OpSurfaceCollision.field_off_sc SC._Surface SC._type         = Some 0%Z /\
  OpSurfaceCollision.field_off_sc SC._Surface SC._flags        = Some 4%Z /\
  OpSurfaceCollision.field_off_sc SC._Surface SC._lowerY       = Some 6%Z /\
  OpSurfaceCollision.field_off_sc SC._Surface SC._upperY       = Some 8%Z /\
  OpSurfaceCollision.field_off_sc SC._Surface SC._vertex1      = Some 10%Z /\
  OpSurfaceCollision.field_off_sc SC._Surface SC._vertex2      = Some 16%Z /\
  OpSurfaceCollision.field_off_sc SC._Surface SC._vertex3      = Some 22%Z /\
  OpSurfaceCollision.field_off_sc SC._Surface SC._normal       = Some 28%Z /\
  OpSurfaceCollision.field_off_sc SC._Surface SC._originOffset = Some 40%Z /\
  OpSurfaceCollision.field_off_sc SC._NumTimesCalled SC._wall  = Some 4%Z /\
  OpSurfaceCollision.sizeof_sc SC._WallCollisionData           = Some 40%Z /\
  OpSurfaceCollision.sizeof_sc SC._Surface                     = Some 48%Z /\
  OpSurfaceCollision.sizeof_sc SC._SurfaceNode                 = Some 8%Z.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma wcp_fo_all_chk :
  OpSurfaceCollision.fo_chk_env (prog_comp_env SC.prog) SC._Surface SC._type 0 = true /\
  OpSurfaceCollision.fo_chk_env (prog_comp_env SC.prog) SC._Surface SC._flags 4 = true /\
  OpSurfaceCollision.fo_chk_env (prog_comp_env SC.prog) SC._Surface SC._lowerY 6 = true /\
  OpSurfaceCollision.fo_chk_env (prog_comp_env SC.prog) SC._Surface SC._upperY 8 = true /\
  OpSurfaceCollision.fo_chk_env (prog_comp_env SC.prog) SC._Surface SC._vertex1 10 = true /\
  OpSurfaceCollision.fo_chk_env (prog_comp_env SC.prog) SC._Surface SC._vertex2 16 = true /\
  OpSurfaceCollision.fo_chk_env (prog_comp_env SC.prog) SC._Surface SC._vertex3 22 = true /\
  OpSurfaceCollision.fo_chk_env (prog_comp_env SC.prog) SC._NumTimesCalled SC._wall 4 = true /\
  OpSurfaceCollision.fo_chk_env (prog_comp_env SC.prog) SC._WallCollisionData SC._x 0 = true /\
  OpSurfaceCollision.fo_chk_env (prog_comp_env SC.prog) SC._WallCollisionData SC._y 4 = true /\
  OpSurfaceCollision.fo_chk_env (prog_comp_env SC.prog) SC._WallCollisionData SC._z 8 = true /\
  OpSurfaceCollision.fo_chk_env (prog_comp_env SC.prog) SC._WallCollisionData SC._offsetY 12 = true /\
  OpSurfaceCollision.fo_chk_env (prog_comp_env SC.prog) SC._WallCollisionData SC._radius 16 = true /\
  OpSurfaceCollision.fo_chk_env (prog_comp_env SC.prog) SC._WallCollisionData SC._numWalls 22 = true /\
  OpSurfaceCollision.fo_chk_env (prog_comp_env SC.prog) SC._WallCollisionData SC._walls 24 = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma wcp_fo_surf_type   : forall ge, OpSurfaceCollision.cenv_has_sc ge -> OpSurfaceCollision.fo_ok_sc ge SC._Surface SC._type 0.
Proof. intros ge H co Hco. eapply OpSurfaceCollision.fo_chk_env_ge; [exact H | exact (proj1 wcp_fo_all_chk) | exact Hco]. Qed.
Lemma wcp_fo_surf_flags  : forall ge, OpSurfaceCollision.cenv_has_sc ge -> OpSurfaceCollision.fo_ok_sc ge SC._Surface SC._flags 4.
Proof. intros ge H co Hco. eapply OpSurfaceCollision.fo_chk_env_ge; [exact H | exact (proj1 (proj2 wcp_fo_all_chk)) | exact Hco]. Qed.
Lemma wcp_fo_surf_lowerY : forall ge, OpSurfaceCollision.cenv_has_sc ge -> OpSurfaceCollision.fo_ok_sc ge SC._Surface SC._lowerY 6.
Proof. intros ge H co Hco. eapply OpSurfaceCollision.fo_chk_env_ge; [exact H | exact (proj1 (proj2 (proj2 wcp_fo_all_chk))) | exact Hco]. Qed.
Lemma wcp_fo_surf_upperY : forall ge, OpSurfaceCollision.cenv_has_sc ge -> OpSurfaceCollision.fo_ok_sc ge SC._Surface SC._upperY 8.
Proof. intros ge H co Hco. eapply OpSurfaceCollision.fo_chk_env_ge; [exact H | exact (proj1 (proj2 (proj2 (proj2 wcp_fo_all_chk)))) | exact Hco]. Qed.
Lemma wcp_fo_surf_v1     : forall ge, OpSurfaceCollision.cenv_has_sc ge -> OpSurfaceCollision.fo_ok_sc ge SC._Surface SC._vertex1 10.
Proof. intros ge H co Hco. eapply OpSurfaceCollision.fo_chk_env_ge; [exact H | exact (proj1 (proj2 (proj2 (proj2 (proj2 wcp_fo_all_chk))))) | exact Hco]. Qed.
Lemma wcp_fo_surf_v2     : forall ge, OpSurfaceCollision.cenv_has_sc ge -> OpSurfaceCollision.fo_ok_sc ge SC._Surface SC._vertex2 16.
Proof. intros ge H co Hco. eapply OpSurfaceCollision.fo_chk_env_ge; [exact H | exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 wcp_fo_all_chk)))))) | exact Hco]. Qed.
Lemma wcp_fo_surf_v3     : forall ge, OpSurfaceCollision.cenv_has_sc ge -> OpSurfaceCollision.fo_ok_sc ge SC._Surface SC._vertex3 22.
Proof. intros ge H co Hco. eapply OpSurfaceCollision.fo_chk_env_ge; [exact H | exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 wcp_fo_all_chk))))))) | exact Hco]. Qed.
Lemma wcp_fo_ntc_wall    : forall ge, OpSurfaceCollision.cenv_has_sc ge -> OpSurfaceCollision.fo_ok_sc ge SC._NumTimesCalled SC._wall 4.
Proof. intros ge H co Hco. eapply OpSurfaceCollision.fo_chk_env_ge; [exact H | exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 wcp_fo_all_chk)))))))) | exact Hco]. Qed.
Lemma wcp_fo_wcd_x       : forall ge, OpSurfaceCollision.cenv_has_sc ge -> OpSurfaceCollision.fo_ok_sc ge SC._WallCollisionData SC._x 0.
Proof. intros ge H co Hco. eapply OpSurfaceCollision.fo_chk_env_ge; [exact H | exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 wcp_fo_all_chk))))))))) | exact Hco]. Qed.
Lemma wcp_fo_wcd_y       : forall ge, OpSurfaceCollision.cenv_has_sc ge -> OpSurfaceCollision.fo_ok_sc ge SC._WallCollisionData SC._y 4.
Proof. intros ge H co Hco. eapply OpSurfaceCollision.fo_chk_env_ge; [exact H | exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 wcp_fo_all_chk)))))))))) | exact Hco]. Qed.
Lemma wcp_fo_wcd_z       : forall ge, OpSurfaceCollision.cenv_has_sc ge -> OpSurfaceCollision.fo_ok_sc ge SC._WallCollisionData SC._z 8.
Proof. intros ge H co Hco. eapply OpSurfaceCollision.fo_chk_env_ge; [exact H | exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 wcp_fo_all_chk))))))))))) | exact Hco]. Qed.
Lemma wcp_fo_wcd_offsetY : forall ge, OpSurfaceCollision.cenv_has_sc ge -> OpSurfaceCollision.fo_ok_sc ge SC._WallCollisionData SC._offsetY 12.
Proof. intros ge H co Hco. eapply OpSurfaceCollision.fo_chk_env_ge; [exact H | exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 wcp_fo_all_chk)))))))))))) | exact Hco]. Qed.
Lemma wcp_fo_wcd_radius  : forall ge, OpSurfaceCollision.cenv_has_sc ge -> OpSurfaceCollision.fo_ok_sc ge SC._WallCollisionData SC._radius 16.
Proof. intros ge H co Hco. eapply OpSurfaceCollision.fo_chk_env_ge; [exact H | exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 wcp_fo_all_chk))))))))))))) | exact Hco]. Qed.
Lemma wcp_fo_wcd_numWalls : forall ge, OpSurfaceCollision.cenv_has_sc ge -> OpSurfaceCollision.fo_ok_sc ge SC._WallCollisionData SC._numWalls 22.
Proof. intros ge H co Hco. eapply OpSurfaceCollision.fo_chk_env_ge; [exact H | exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 wcp_fo_all_chk)))))))))))))) | exact Hco]. Qed.
Lemma wcp_fo_wcd_walls   : forall ge, OpSurfaceCollision.cenv_has_sc ge -> OpSurfaceCollision.fo_ok_sc ge SC._WallCollisionData SC._walls 24.
Proof. intros ge H co Hco. eapply OpSurfaceCollision.fo_chk_env_ge; [exact H | exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 wcp_fo_all_chk)))))))))))))) | exact Hco]. Qed.

Definition sizeof_chk_env (env : composite_env) (sid : ident) (sz : Z) : bool :=
  match env ! sid with
  | Some co => Z.eqb (co_sizeof co) sz
  | None => false
  end.

Lemma sizeof_chk_env_ge : forall (env : composite_env) (ge : genv) sid sz,
    (forall id co, env ! id = Some co -> (genv_cenv ge) ! id = Some co) ->
    sizeof_chk_env env sid sz = true ->
    sizeof (genv_cenv ge) (Tstruct sid noattr) = sz.
Proof.
  intros env ge sid sz Hc Hchk.
  unfold sizeof_chk_env in Hchk.
  destruct (env ! sid) as [co|] eqn:E; [| discriminate].
  apply Z.eqb_eq in Hchk.
  pose proof (Hc sid co E) as Hge.
  simpl. rewrite Hge. exact Hchk.
Qed.

Lemma wcp_sizeof_chk :
  sizeof_chk_env (prog_comp_env SC.prog) SC._WallCollisionData 40 = true /\
  sizeof_chk_env (prog_comp_env SC.prog) SC._SurfaceNode 8 = true /\
  sizeof_chk_env (prog_comp_env SC.prog) SC._Surface 48 = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma wcp_sizeof_wcd_ge : forall ge,
    OpSurfaceCollision.cenv_has_sc ge ->
    sizeof (genv_cenv ge) (Tstruct SC._WallCollisionData noattr) = 40%Z.
Proof. intros ge Hc. exact (sizeof_chk_env_ge _ ge SC._WallCollisionData 40 Hc (proj1 wcp_sizeof_chk)). Qed.

Lemma wcp_sizeof_sn_ge : forall ge,
    OpSurfaceCollision.cenv_has_sc ge ->
    sizeof (genv_cenv ge) (Tstruct SC._SurfaceNode noattr) = 8%Z.
Proof. intros ge Hc. exact (sizeof_chk_env_ge _ ge SC._SurfaceNode 8 Hc (proj1 (proj2 wcp_sizeof_chk))). Qed.

(** Resolve `mario.f_resolve_and_return_wall_collisions` in `JRBLinkCore.jrb_linked_core lp`. *)
Lemma jrb_core_resolves_resolve_and_return_wall_collisions :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    JRBLinkCore.resolves_lp lp M._resolve_and_return_wall_collisions
      (Internal M.f_resolve_and_return_wall_collisions).
Proof.
  intros lp Hcore.
  eapply SymbolicLinking.linkorder_resolves_funct;
    [exact (JRBLinkCore.jrb_core_LO_mario lp Hcore) | vm_compute; reflexivity].
Qed.

Lemma jrb_core_has_sc_cenv :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    OpSurfaceCollision.cenv_has_sc (globalenv lp).
Proof.
  intros lp Hcore id co.
  exact (JRBLinkCore.linkorder_genv_cenv_extends lp surface_collision.prog id co
           (JRBLinkCore.jrb_core_LO_surface_collision lp Hcore)).
Qed.

(** **LINKED-CORE WALL PUSHOUT GROUNDING (`jrb_linked_core_wall_pushout_grounded`)**:
    In ANY linked program `lp` satisfying `JRBLinkCore.jrb_linked_core lp`:
    - `OpSurfaceCollision.cenv_has_sc (globalenv lp)` holds (all `Surface`,
      `SurfaceNode`, `WallCollisionData`, `NumTimesCalled`, `__732` layouts);
    - `find_wall_collisions_from_list`, `find_wall_collisions`, and
      `resolve_and_return_wall_collisions` ALL resolve as `Internal`;
    - `OpPerformStepLoops.quarter_step_wall_radius_50_pinned` pins the exact
      `50.0f` wall-radius calls in `perform_{ground,air}_quarter_step`. *)
Theorem jrb_linked_core_wall_pushout_grounded :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    OpSurfaceCollision.cenv_has_sc (globalenv lp) /\
    JRBLinkCore.resolves_lp lp SC._find_wall_collisions_from_list
      (Internal SC.f_find_wall_collisions_from_list) /\
    JRBLinkCore.resolves_lp lp SC._find_wall_collisions
      (Internal SC.f_find_wall_collisions) /\
    JRBLinkCore.resolves_lp lp M._resolve_and_return_wall_collisions
      (Internal M.f_resolve_and_return_wall_collisions) /\
    (OpPerformStepLoops.find_wall_call_args MS._resolve_and_return_wall_collisions
       (fn_body MS.f_perform_ground_quarter_step) =
       [(Some OpPerformStepLoops.F32_BITS_30, Some OpPerformStepLoops.F32_BITS_24);
        (Some OpPerformStepLoops.F32_BITS_60, Some OpPerformStepLoops.F32_BITS_50)] /\
     OpPerformStepLoops.find_wall_call_args MS._resolve_and_return_wall_collisions
       (fn_body MS.f_perform_air_quarter_step) =
       [(Some OpPerformStepLoops.F32_BITS_150, Some OpPerformStepLoops.F32_BITS_50);
        (Some OpPerformStepLoops.F32_BITS_30, Some OpPerformStepLoops.F32_BITS_50)]).
Proof.
  intros lp Hcore.
  destruct OpPerformStepLoops.quarter_step_wall_radius_50_pinned as (Hg & Ha & _).
  split; [exact (jrb_core_has_sc_cenv lp Hcore) |].
  split; [exact (JRBLinkCore.jrb_core_resolves_find_wall_collisions_from_list lp Hcore) |].
  split; [exact (JRBLinkCore.jrb_core_resolves_find_wall_collisions lp Hcore) |].
  split; [exact (jrb_core_resolves_resolve_and_return_wall_collisions lp Hcore) |].
  split; [exact Hg | exact Ha].
Qed.

(* ======================================================================= *)
(* 2. Exact IEEE-754 Binary32 Wall Offset, Pushout & Generic No-Tunneling  *)
(*    Under BOTH `mode_NE` (N64) and `mode_ZR` (Wii VC)                    *)
(* ======================================================================= *)

Local Open Scope R_scope.

Definition f32_add_rm (rm : BinarySingleNaN.mode) (a b : float32) : float32 :=
  Binary.Bplus 24 128 eq_refl eq_refl Float32.binop_nan rm a b.

Definition f32_sub_rm (rm : BinarySingleNaN.mode) (a b : float32) : float32 :=
  Binary.Bminus 24 128 eq_refl eq_refl Float32.binop_nan rm a b.

Definition f32_mul_rm (rm : BinarySingleNaN.mode) (a b : float32) : float32 :=
  Binary.Bmult 24 128 eq_refl eq_refl Float32.binop_nan rm a b.

(** Exact C formula from `surface_collision.c:47`:
    `offset = surf->normal.x * x + surf->normal.y * y + surf->normal.z * z + surf->originOffset;` *)
Definition f32_wall_offset (rm : BinarySingleNaN.mode)
    (nx ny nz oo x y z : float32) : float32 :=
  f32_add_rm rm
    (f32_add_rm rm
      (f32_add_rm rm (f32_mul_rm rm nx x) (f32_mul_rm rm ny y))
      (f32_mul_rm rm nz z))
    oo.

(** Exact C pushout formula from `surface_collision.c:140-141`:
    `data->c += surf->normal.c * (radius - offset);` *)
Definition f32_wall_push_coord (rm : BinarySingleNaN.mode)
    (c nc rad off : float32) : float32 :=
  f32_add_rm rm c (f32_mul_rm rm nc (f32_sub_rm rm rad off)).

Lemma f32_wall_ops_NE_eq :
  forall a b,
    f32_add_rm BinarySingleNaN.mode_NE a b = Float32.add a b /\
    f32_sub_rm BinarySingleNaN.mode_NE a b = Float32.sub a b /\
    f32_mul_rm BinarySingleNaN.mode_NE a b = Float32.mul a b.
Proof. intros a b. repeat split; reflexivity. Qed.

Lemma wcp_flt_exp_valid : Generic_fmt.Valid_exp (FLT.FLT_exp (-149) 24).
Proof. apply FLT.FLT_exp_valid. red; lia. Qed.

Lemma wcp_flt_exp_monotone : Generic_fmt.Monotone_exp (FLT.FLT_exp (-149) 24).
Proof. apply FLT.FLT_exp_monotone. Qed.

Lemma wcp_round_err_le_bpow :
  forall rm (E : Z) (r : R),
    (-125 <= E <= 100)%Z ->
    Rabs r <= Raux.bpow Zaux.radix2 E ->
    Rabs (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
            (BinarySingleNaN.round_mode rm) r - r) <= Raux.bpow Zaux.radix2 (E - 23) /\
    Rabs (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
            (BinarySingleNaN.round_mode rm) r) < Raux.bpow Zaux.radix2 128.
Proof.
  intros rm E r HE Hr.
  assert (Hvrnd : Generic_fmt.Valid_rnd (BinarySingleNaN.round_mode rm))
    by apply BinarySingleNaN.valid_rnd_round_mode.
  assert (Herr : Rabs (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
                         (BinarySingleNaN.round_mode rm) r - r) <=
                 Raux.bpow Zaux.radix2 (E - 23)).
  { eapply Rle_trans; [apply Ulp.error_le_ulp; [exact wcp_flt_exp_valid | exact Hvrnd] |].
    eapply Rle_trans.
    - apply (@Ulp.ulp_le Zaux.radix2 (FLT.FLT_exp (-149) 24)
               wcp_flt_exp_valid wcp_flt_exp_monotone r (Raux.bpow Zaux.radix2 E)).
      rewrite (Rabs_pos_eq (Raux.bpow Zaux.radix2 E)) by (apply Raux.bpow_ge_0). exact Hr.
    - rewrite Ulp.ulp_bpow. unfold FLT.FLT_exp.
      replace (Z.max (E + 1 - 24) (-149))%Z with (E - 23)%Z by lia. lra. }
  split; [exact Herr |].
  assert (Htr : Rabs (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
                        (BinarySingleNaN.round_mode rm) r) <=
                Rabs (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
                        (BinarySingleNaN.round_mode rm) r - r) + Rabs r).
  { replace (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
               (BinarySingleNaN.round_mode rm) r)
      with ((Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
               (BinarySingleNaN.round_mode rm) r - r) + r) at 1 by ring.
    apply Rabs_triang. }
  assert (Hle1 : Raux.bpow Zaux.radix2 (E - 23) <= Raux.bpow Zaux.radix2 E)
    by (apply Raux.bpow_le; lia).
  assert (Hle2 : Raux.bpow Zaux.radix2 E <= Raux.bpow Zaux.radix2 100)
    by (apply Raux.bpow_le; lia).
  assert (Hlt128 : 2 * Raux.bpow Zaux.radix2 100 < Raux.bpow Zaux.radix2 128).
  { replace (2 * Raux.bpow Zaux.radix2 100) with (Raux.bpow Zaux.radix2 101).
    - apply Raux.bpow_lt; lia.
    - replace 101%Z with (1 + 100)%Z by lia. rewrite Raux.bpow_plus.
      assert (H1 : Raux.bpow Zaux.radix2 1 = 2) by (compute; lra). rewrite H1. ring. }
  lra.
Qed.

Lemma f32_mul_rm_err :
  forall rm (E : Z) a b,
    (-125 <= E <= 100)%Z ->
    f32_fin a -> f32_fin b ->
    Rabs (f32_R a * f32_R b) <= Raux.bpow Zaux.radix2 E ->
    let p := f32_mul_rm rm a b in
    f32_fin p /\ Rabs (f32_R p - f32_R a * f32_R b) <= Raux.bpow Zaux.radix2 (E - 23).
Proof.
  intros rm E a b HE Ha Hb Hbd p.
  destruct (wcp_round_err_le_bpow rm E (f32_R a * f32_R b) HE Hbd) as [Herr Hovf].
  pose proof (Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan rm a b) as Hbm.
  change (3 - 128 - 24)%Z with (-149)%Z in Hbm.
  rewrite Raux.Rlt_bool_true in Hbm by exact Hovf.
  destruct Hbm as [HR [Hfin _]].
  unfold p, f32_mul_rm. rewrite HR, Hfin, Ha, Hb. split; [reflexivity | exact Herr].
Qed.

Lemma f32_add_rm_err :
  forall rm (E : Z) a b,
    (-125 <= E <= 100)%Z ->
    f32_fin a -> f32_fin b ->
    Rabs (f32_R a + f32_R b) <= Raux.bpow Zaux.radix2 E ->
    let s := f32_add_rm rm a b in
    f32_fin s /\ Rabs (f32_R s - (f32_R a + f32_R b)) <= Raux.bpow Zaux.radix2 (E - 23).
Proof.
  intros rm E a b HE Ha Hb Hbd s.
  destruct (wcp_round_err_le_bpow rm E (f32_R a + f32_R b) HE Hbd) as [Herr Hovf].
  pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan rm a b Ha Hb) as Hbp.
  change (3 - 128 - 24)%Z with (-149)%Z in Hbp.
  rewrite Raux.Rlt_bool_true in Hbp by exact Hovf.
  destruct Hbp as [HR [Hfin _]].
  unfold s, f32_add_rm. rewrite HR. split; [exact Hfin | exact Herr].
Qed.

Lemma f32_sub_rm_err :
  forall rm (E : Z) a b,
    (-125 <= E <= 100)%Z ->
    f32_fin a -> f32_fin b ->
    Rabs (f32_R a - f32_R b) <= Raux.bpow Zaux.radix2 E ->
    let d := f32_sub_rm rm a b in
    f32_fin d /\ Rabs (f32_R d - (f32_R a - f32_R b)) <= Raux.bpow Zaux.radix2 (E - 23).
Proof.
  intros rm E a b HE Ha Hb Hbd d.
  destruct (wcp_round_err_le_bpow rm E (f32_R a - f32_R b) HE Hbd) as [Herr Hovf].
  pose proof (Binary.Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan rm a b Ha Hb) as Hbm.
  change (3 - 128 - 24)%Z with (-149)%Z in Hbm.
  rewrite Raux.Rlt_bool_true in Hbm by exact Hovf.
  destruct Hbm as [HR [Hfin _]].
  unfold d, f32_sub_rm. rewrite HR. split; [exact Hfin | exact Herr].
Qed.

Lemma wcp_bpow_vals :
  Raux.bpow Zaux.radix2 9     = 512 /\
  Raux.bpow Zaux.radix2 14    = 16384 /\
  Raux.bpow Zaux.radix2 15    = 32768 /\
  Raux.bpow Zaux.radix2 16    = 65536 /\
  Raux.bpow Zaux.radix2 (-14) = 1 / 16384 /\
  Raux.bpow Zaux.radix2 (-9)  = 1 / 512 /\
  Raux.bpow Zaux.radix2 (-8)  = 1 / 256 /\
  Raux.bpow Zaux.radix2 (-7)  = 1 / 128.
Proof. repeat split; compute; lra. Qed.

(** **EXACT BINARY32 WALL-OFFSET ERROR BOUND (`f32_wall_offset_error_bound`)**:
    Under ANY rounding mode `rm` (both N64 `mode_NE` and Wii VC `mode_ZR`),
    the C expression `nx*x + ny*y + nz*z + oo` is finite and agrees with the
    exact real signed plane distance within `<= 11 / 512 < 1 / 32`! *)
Theorem f32_wall_offset_error_bound :
  forall rm nx ny nz oo x y z,
    f32_fin nx -> f32_fin ny -> f32_fin nz -> f32_fin oo ->
    f32_fin x  -> f32_fin y  -> f32_fin z  ->
    Rabs (f32_R nx) <= 1001 / 1000 ->
    Rabs (f32_R ny) <= 1001 / 1000 ->
    Rabs (f32_R nz) <= 1001 / 1000 ->
    Rabs (f32_R x)  <= 8192 ->
    Rabs (f32_R y)  <= 8192 ->
    Rabs (f32_R z)  <= 8192 ->
    Rabs (f32_R oo) <= 25000 ->
    let off := f32_wall_offset rm nx ny nz oo x y z in
    f32_fin off /\
    Rabs (f32_R off - (f32_R nx * f32_R x + f32_R ny * f32_R y +
                       f32_R nz * f32_R z + f32_R oo)) <= 11 / 512.
Proof.
  intros rm nx ny nz oo x y z Hfnx Hfny Hfnz Hfoo Hfx Hfy Hfz
         Hnx Hny Hnz Hx Hy Hz Hoo off.
  destruct wcp_bpow_vals as (_ & H14 & H15 & H16 & _ & Hm9 & Hm8 & Hm7).
  assert (Hmx : Rabs (f32_R nx * f32_R x) <= Raux.bpow Zaux.radix2 14).
  { rewrite Rabs_mult, H14. pose proof (Rabs_pos (f32_R nx)). pose proof (Rabs_pos (f32_R x)). nra. }
  assert (Hmy : Rabs (f32_R ny * f32_R y) <= Raux.bpow Zaux.radix2 14).
  { rewrite Rabs_mult, H14. pose proof (Rabs_pos (f32_R ny)). pose proof (Rabs_pos (f32_R y)). nra. }
  assert (Hmz : Rabs (f32_R nz * f32_R z) <= Raux.bpow Zaux.radix2 14).
  { rewrite Rabs_mult, H14. pose proof (Rabs_pos (f32_R nz)). pose proof (Rabs_pos (f32_R z)). nra. }
  destruct (f32_mul_rm_err rm 14 nx x ltac:(lia) Hfnx Hfx Hmx) as [Hfp1 Hep1].
  destruct (f32_mul_rm_err rm 14 ny y ltac:(lia) Hfny Hfy Hmy) as [Hfp2 Hep2].
  destruct (f32_mul_rm_err rm 14 nz z ltac:(lia) Hfnz Hfz Hmz) as [Hfp3 Hep3].
  set (p1 := f32_mul_rm rm nx x) in *.
  set (p2 := f32_mul_rm rm ny y) in *.
  set (p3 := f32_mul_rm rm nz z) in *.
  change (14 - 23)%Z with (-9)%Z in Hep1, Hep2, Hep3.
  rewrite Hm9 in Hep1, Hep2, Hep3.
  assert (Hp1_b : Rabs (f32_R p1) <= 8201).
  { apply Rabs_le_inv in Hep1. rewrite Rabs_mult in Hmx.
    assert (H1 : Rabs (f32_R nx * f32_R x) <= 8200.2)
      by (rewrite Rabs_mult; pose proof (Rabs_pos (f32_R nx)); pose proof (Rabs_pos (f32_R x)); nra).
    apply Rabs_le_inv in H1. apply Rabs_le; lra. }
  assert (Hp2_b : Rabs (f32_R p2) <= 8201).
  { apply Rabs_le_inv in Hep2.
    assert (H1 : Rabs (f32_R ny * f32_R y) <= 8200.2)
      by (rewrite Rabs_mult; pose proof (Rabs_pos (f32_R ny)); pose proof (Rabs_pos (f32_R y)); nra).
    apply Rabs_le_inv in H1. apply Rabs_le; lra. }
  assert (Hp3_b : Rabs (f32_R p3) <= 8201).
  { apply Rabs_le_inv in Hep3.
    assert (H1 : Rabs (f32_R nz * f32_R z) <= 8200.2)
      by (rewrite Rabs_mult; pose proof (Rabs_pos (f32_R nz)); pose proof (Rabs_pos (f32_R z)); nra).
    apply Rabs_le_inv in H1. apply Rabs_le; lra. }
  assert (Hs1_b : Rabs (f32_R p1 + f32_R p2) <= Raux.bpow Zaux.radix2 15).
  { rewrite H15. eapply Rle_trans; [apply Rabs_triang | lra]. }
  destruct (f32_add_rm_err rm 15 p1 p2 ltac:(lia) Hfp1 Hfp2 Hs1_b) as [Hfs1 Hes1].
  set (s1 := f32_add_rm rm p1 p2) in *.
  change (15 - 23)%Z with (-8)%Z in Hes1. rewrite Hm8 in Hes1.
  assert (Hs1_val : Rabs (f32_R s1) <= 16403).
  { apply Rabs_le_inv in Hes1. apply Rabs_le_inv in Hp1_b. apply Rabs_le_inv in Hp2_b.
    apply Rabs_le; lra. }
  assert (Hs2_b : Rabs (f32_R s1 + f32_R p3) <= Raux.bpow Zaux.radix2 15).
  { rewrite H15. eapply Rle_trans; [apply Rabs_triang | lra]. }
  destruct (f32_add_rm_err rm 15 s1 p3 ltac:(lia) Hfs1 Hfp3 Hs2_b) as [Hfs2 Hes2].
  set (s2 := f32_add_rm rm s1 p3) in *.
  change (15 - 23)%Z with (-8)%Z in Hes2. rewrite Hm8 in Hes2.
  assert (Hs2_val : Rabs (f32_R s2) <= 24605).
  { apply Rabs_le_inv in Hes2. apply Rabs_le_inv in Hs1_val. apply Rabs_le_inv in Hp3_b.
    apply Rabs_le; lra. }
  assert (Hs3_b : Rabs (f32_R s2 + f32_R oo) <= Raux.bpow Zaux.radix2 16).
  { rewrite H16. eapply Rle_trans; [apply Rabs_triang | lra]. }
  destruct (f32_add_rm_err rm 16 s2 oo ltac:(lia) Hfs2 Hfoo Hs3_b) as [Hfs3 Hes3].
  change (16 - 23)%Z with (-7)%Z in Hes3. rewrite Hm7 in Hes3.
  split; [exact Hfs3 |].
  apply Rabs_le_inv in Hep1. apply Rabs_le_inv in Hep2. apply Rabs_le_inv in Hep3.
  apply Rabs_le_inv in Hes1. apply Rabs_le_inv in Hes2. apply Rabs_le_inv in Hes3.
  apply Rabs_le. unfold off, f32_wall_offset. fold p1 p2 p3 s1 s2. lra.
Qed.

(** **EXACT BINARY32 WALL PUSHOUT COORDINATE & SIGNED-DISTANCE THEOREM
    (`f32_wall_pushout_signed_dist_bound`)**:
    Under BOTH `mode_NE` (N64) and `mode_ZR` (Wii VC):
    1. Each coordinate update `c' := c + nc * (rad - off)` is finite and agrees
       with exact `c + nc * (rad - off)` within `<= 1 / 256`;
    2. For a near-vertical SM64 wall (`999 / 1000 <= nx^2 + nz^2 <= 1001 / 1000`,
       holding for every wall with `|ny| <= 0.01`), `rad = 50`, and
       `-50 <= off <= 50` with `|d - off| <= 11 / 512`, the pushed-out exact
       signed distance `d' = nx * x' + ny * y + nz * z' + oo` satisfies:
         **`49 < d' < 51`** (in particular **`d' > +49 > 0`**, strictly on
         the front/bay side of the wall!). *)
Lemma f32_wall_push_coord_err :
  forall rm c nc rad off,
    f32_fin c -> f32_fin nc -> f32_fin rad -> f32_fin off ->
    Rabs (f32_R c)   <= 8192 ->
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
  assert (Hdf_b : Rabs (f32_R df) <= 401).
  { apply Rabs_le_inv in Hesub. apply Rabs_le_inv in Hrad. apply Rabs_le_inv in Hoff.
    apply Rabs_le; lra. }
  assert (Hmul_b : Rabs (f32_R nc * f32_R df) <= Raux.bpow Zaux.radix2 9).
  { rewrite Rabs_mult, H9. pose proof (Rabs_pos (f32_R nc)). pose proof (Rabs_pos (f32_R df)). nra. }
  destruct (f32_mul_rm_err rm 9 nc df ltac:(lia) Hfnc Hfsub Hmul_b) as [Hfmul Hemul].
  set (pr := f32_mul_rm rm nc df) in *.
  change (9 - 23)%Z with (-14)%Z in Hemul. rewrite Hm14 in Hemul.
  assert (Hpr_b : Rabs (f32_R pr) <= 403).
  { apply Rabs_le_inv in Hemul.
    assert (H1 : Rabs (f32_R nc * f32_R df) <= 402)
      by (rewrite Rabs_mult; pose proof (Rabs_pos (f32_R nc)); pose proof (Rabs_pos (f32_R df)); nra).
    apply Rabs_le_inv in H1. apply Rabs_le; lra. }
  assert (Hadd_b : Rabs (f32_R c + f32_R pr) <= Raux.bpow Zaux.radix2 14).
  { rewrite H14. eapply Rle_trans; [apply Rabs_triang | lra]. }
  destruct (f32_add_rm_err rm 14 c pr ltac:(lia) Hfc Hfmul Hadd_b) as [Hfadd Headd].
  change (14 - 23)%Z with (-9)%Z in Headd. rewrite Hm9 in Headd.
  split; [exact Hfadd |].
  assert (Hnc_esub : Rabs (f32_R nc * (f32_R df - (f32_R rad - f32_R off))) <= (1001 / 1000) * (1 / 16384)).
  { rewrite Rabs_mult. pose proof (Rabs_pos (f32_R nc)). pose proof (Rabs_pos (f32_R df - (f32_R rad - f32_R off))). nra. }
  apply Rabs_le_inv in Headd. apply Rabs_le_inv in Hemul. apply Rabs_le_inv in Hnc_esub.
  apply Rabs_le.
  unfold c', f32_wall_push_coord. fold df pr.
  assert (Heq : f32_R (f32_add_rm rm c pr) - (f32_R c + f32_R nc * (f32_R rad - f32_R off)) =
                (f32_R (f32_add_rm rm c pr) - (f32_R c + f32_R pr)) +
                (f32_R pr - f32_R nc * f32_R df) +
                f32_R nc * (f32_R df - (f32_R rad - f32_R off))) by ring.
  rewrite Heq. lra.
Qed.

Theorem f32_wall_pushout_signed_dist_bound :
  forall rm nx ny nz oo x y z rad off,
    f32_fin nx -> f32_fin ny -> f32_fin nz -> f32_fin oo ->
    f32_fin x  -> f32_fin y  -> f32_fin z  -> f32_fin rad -> f32_fin off ->
    Rabs (f32_R nx) <= 1001 / 1000 ->
    Rabs (f32_R nz) <= 1001 / 1000 ->
    999 / 1000 <= f32_R nx * f32_R nx + f32_R nz * f32_R nz <= 1001 / 1000 ->
    Rabs (f32_R x) <= 8192 ->
    Rabs (f32_R z) <= 8192 ->
    f32_R rad = 50 ->
    -50 <= f32_R off <= 50 ->
    let d_in := f32_R nx * f32_R x + f32_R ny * f32_R y + f32_R nz * f32_R z + f32_R oo in
    Rabs (f32_R off - d_in) <= 11 / 512 ->
    let x' := f32_wall_push_coord rm x nx rad off in
    let z' := f32_wall_push_coord rm z nz rad off in
    let d_post := f32_R nx * f32_R x' + f32_R ny * f32_R y + f32_R nz * f32_R z' + f32_R oo in
    f32_fin x' /\ f32_fin z' /\
    Rabs (f32_R x' - (f32_R x + f32_R nx * (50 - f32_R off))) <= 1 / 256 /\
    Rabs (f32_R z' - (f32_R z + f32_R nz * (50 - f32_R off))) <= 1 / 256 /\
    49 < d_post /\ d_post < 51.
Proof.
  intros rm nx ny nz oo x y z rad off
         Hfnx Hfny Hfnz Hfoo Hfx Hfy Hfz Hfrad Hfoff
         Hnx Hnz Hunit Hx Hz Hrad Hoff d_in Hdoff x' z' d_post.
  assert (Hrad_b : Rabs (f32_R rad) <= 200) by (rewrite Hrad; apply Rabs_le; lra).
  assert (Hoff_b : Rabs (f32_R off) <= 200) by (apply Rabs_le; lra).
  destruct (f32_wall_push_coord_err rm x nx rad off Hfx Hfnx Hfrad Hfoff Hx Hnx Hrad_b Hoff_b)
    as [Hfx' Hex].
  destruct (f32_wall_push_coord_err rm z nz rad off Hfz Hfnz Hfrad Hfoff Hz Hnz Hrad_b Hoff_b)
    as [Hfz' Hez].
  fold x' in Hfx', Hex. fold z' in Hfz', Hez.
  rewrite Hrad in Hex, Hez.
  repeat split; [exact Hfx' | exact Hfz' | exact Hex | exact Hez | | ].
  - set (ex := f32_R x' - (f32_R x + f32_R nx * (50 - f32_R off))) in *.
    set (ez := f32_R z' - (f32_R z + f32_R nz * (50 - f32_R off))) in *.
    assert (Hd_eq : d_post = f32_R off + (d_in - f32_R off) +
                             (f32_R nx * f32_R nx + f32_R nz * f32_R nz) * (50 - f32_R off) +
                             f32_R nx * ex + f32_R nz * ez).
    { unfold d_post, d_in, ex, ez. ring. }
    assert (Hnx_ex : Rabs (f32_R nx * ex) <= (1001 / 1000) * (1 / 256))
      by (rewrite Rabs_mult; pose proof (Rabs_pos (f32_R nx)); pose proof (Rabs_pos ex); nra).
    assert (Hnz_ez : Rabs (f32_R nz * ez) <= (1001 / 1000) * (1 / 256))
      by (rewrite Rabs_mult; pose proof (Rabs_pos (f32_R nz)); pose proof (Rabs_pos ez); nra).
    apply Rabs_le_inv in Hnx_ex. apply Rabs_le_inv in Hnz_ez. apply Rabs_le_inv in Hdoff.
    rewrite Hd_eq. nra.
  - set (ex := f32_R x' - (f32_R x + f32_R nx * (50 - f32_R off))) in *.
    set (ez := f32_R z' - (f32_R z + f32_R nz * (50 - f32_R off))) in *.
    assert (Hd_eq : d_post = f32_R off + (d_in - f32_R off) +
                             (f32_R nx * f32_R nx + f32_R nz * f32_R nz) * (50 - f32_R off) +
                             f32_R nx * ex + f32_R nz * ez).
    { unfold d_post, d_in, ex, ez. ring. }
    assert (Hnx_ex : Rabs (f32_R nx * ex) <= (1001 / 1000) * (1 / 256))
      by (rewrite Rabs_mult; pose proof (Rabs_pos (f32_R nx)); pose proof (Rabs_pos ex); nra).
    assert (Hnz_ez : Rabs (f32_R nz * ez) <= (1001 / 1000) * (1 / 256))
      by (rewrite Rabs_mult; pose proof (Rabs_pos (f32_R nz)); pose proof (Rabs_pos ez); nra).
    apply Rabs_le_inv in Hnx_ex. apply Rabs_le_inv in Hnz_ez. apply Rabs_le_inv in Hdoff.
    rewrite Hd_eq. nra.
Qed.

(** **GENERIC NO-TUNNELING THEOREM (`generic_wall_no_tunneling_lt_120`)**
    (BOTH `mode_NE` and `mode_ZR`!):
    For ANY near-vertical SM64 wall plane `(nx, ny, nz, oo)` (`|nx|, |ny|, |nz| <= 1.001`,
    `999/1000 <= nx^2 + nz^2 <= 1001/1000`, `|oo| <= 25000`) with `radius = 50.0f`:
    If Mario starts on the bay/front side (`d_0 := nx*x0 + ny*y0 + nz*z0 + oo >= 0`)
    and executes ANY `< 31`-unit quarter-step (`(x1 - x0)^2 + (z1 - z0)^2 < 31^2`,
    guaranteed by `|v| < 120` in `OpOutdoorsAndAirlockBridge` & `OpPerformStepLoops`)
    with `|ny * (y1 - y0)| <= 15` (trivial since SM64 walls satisfy `|ny| <= 0.01`
    and quarter-step `|dy| <= 20`, so `|ny * dy| <= 0.2 << 15`), then:
      1. `d_intended > -47 > -50` and its binary32 evaluation `off := f32_wall_offset rm ...`
         satisfies **`-50 < f32_R off`** (CANNOT skip past `-radius = -50.0f`!);
      2. Therefore EITHER `50 < f32_R off` (already strictly on the bay side with
         `d_intended > 49 > 0`), OR **`-50 <= f32_R off <= 50`** — in which case
         wall pushout triggers and forces **`d_post > 49 > 0`** (strictly on the bay side!). *)
Theorem generic_wall_no_tunneling_lt_120 :
  forall rm nx ny nz oo x0 y0 z0 x1 y1 z1 rad,
    f32_fin nx -> f32_fin ny -> f32_fin nz -> f32_fin oo ->
    f32_fin x1 -> f32_fin y1 -> f32_fin z1 -> f32_fin rad ->
    Rabs (f32_R nx) <= 1001 / 1000 ->
    Rabs (f32_R ny) <= 1001 / 1000 ->
    Rabs (f32_R nz) <= 1001 / 1000 ->
    999 / 1000 <= f32_R nx * f32_R nx + f32_R nz * f32_R nz <= 1001 / 1000 ->
    Rabs (f32_R oo) <= 25000 ->
    Rabs (f32_R x1) <= 8192 ->
    Rabs (f32_R y1) <= 8192 ->
    Rabs (f32_R z1) <= 8192 ->
    f32_R rad = 50 ->
    (* Starts on the front/bay side of the wall *)
    0 <= f32_R nx * x0 + f32_R ny * y0 + f32_R nz * z0 + f32_R oo ->
    (* Quarter-step displacement < 31u (from |v| < 120) + bounded vertical normal drift *)
    (f32_R x1 - x0) * (f32_R x1 - x0) + (f32_R z1 - z0) * (f32_R z1 - z0) < 31 * 31 ->
    Rabs (f32_R ny * (f32_R y1 - y0)) <= 15 ->
    let off := f32_wall_offset rm nx ny nz oo x1 y1 z1 in
    let d_in := f32_R nx * f32_R x1 + f32_R ny * f32_R y1 + f32_R nz * f32_R z1 + f32_R oo in
    f32_fin off /\
    -47 < d_in /\
    -50 < f32_R off /\
    ((50 < f32_R off /\ 49 < d_in) \/
     (-50 <= f32_R off <= 50 /\
      let x' := f32_wall_push_coord rm x1 nx rad off in
      let z' := f32_wall_push_coord rm z1 nz rad off in
      let d_post := f32_R nx * f32_R x' + f32_R ny * f32_R y1 + f32_R nz * f32_R z' + f32_R oo in
      f32_fin x' /\ f32_fin z' /\ 49 < d_post /\ d_post < 51)).
Proof.
  intros rm nx ny nz oo x0 y0 z0 x1 y1 z1 rad
         Hfnx Hfny Hfnz Hfoo Hfx1 Hfy1 Hfz1 Hfrad
         Hnx Hny Hnz Hunit Hoo Hx1 Hy1 Hz1 Hrad Hd0 Hqstep Hdy off d_in.
  destruct (f32_wall_offset_error_bound rm nx ny nz oo x1 y1 z1
              Hfnx Hfny Hfnz Hfoo Hfx1 Hfy1 Hfz1 Hnx Hny Hnz Hx1 Hy1 Hz1 Hoo)
    as [Hfoff Hdoff].
  fold off in Hfoff, Hdoff. fold d_in in Hdoff.
  (* Cauchy-Schwarz: (nx*dx + nz*dz)^2 <= (nx^2 + nz^2) * (dx^2 + dz^2) < (1001/1000) * 31^2 < 31.1^2 *)
  set (dx := f32_R x1 - x0) in *.
  set (dz := f32_R z1 - z0) in *.
  assert (Hcs : (f32_R nx * dx + f32_R nz * dz) * (f32_R nx * dx + f32_R nz * dz) <=
                (f32_R nx * f32_R nx + f32_R nz * f32_R nz) * (dx * dx + dz * dz)).
  { pose proof (Rle_0_sqr (f32_R nx * dz - f32_R nz * dx)) as Hsq. unfold Rsqr in Hsq.
    assert (Hid : (f32_R nx * f32_R nx + f32_R nz * f32_R nz) * (dx * dx + dz * dz) -
                  (f32_R nx * dx + f32_R nz * dz) * (f32_R nx * dx + f32_R nz * dz) =
                  (f32_R nx * dz - f32_R nz * dx) * (f32_R nx * dz - f32_R nz * dx)) by ring.
    lra. }
  assert (Hdot_sq : (f32_R nx * dx + f32_R nz * dz) * (f32_R nx * dx + f32_R nz * dz) < 31.5 * 31.5) by nra.
  assert (Hdot_lb : -31.5 < f32_R nx * dx + f32_R nz * dz) by nra.
  assert (Hd_diff : d_in = (f32_R nx * x0 + f32_R ny * y0 + f32_R nz * z0 + f32_R oo) +
                           (f32_R nx * dx + f32_R nz * dz) +
                           f32_R ny * (f32_R y1 - y0)).
  { unfold d_in, dx, dz. ring. }
  apply Rabs_le_inv in Hdy.
  assert (Hdin_gt : -47 < d_in) by lra.
  assert (Hoff_gt : -50 < f32_R off) by (apply Rabs_le_inv in Hdoff; lra).
  repeat split; [exact Hfoff | exact Hdin_gt | exact Hoff_gt |].
  destruct (Rlt_le_dec 50 (f32_R off)) as [Hgt50 | Hle50].
  - left. split; [exact Hgt50 | apply Rabs_le_inv in Hdoff; lra].
  - right.
    assert (Hrng : -50 <= f32_R off <= 50) by lra.
    split; [exact Hrng |].
    destruct (f32_wall_pushout_signed_dist_bound rm nx ny nz oo x1 y1 z1 rad off
                Hfnx Hfny Hfnz Hfoo Hfx1 Hfy1 Hfz1 Hfrad Hfoff
                Hnx Hnz Hunit Hx1 Hz1 Hrad Hrng Hdoff)
      as (Hfx' & Hfz' & _ & _ & Hd49 & Hd51).
    repeat split; assumption.
Qed.

Close Scope R_scope.

(* ======================================================================= *)
(* 3. Full `ClightBigstep` Operational Proof on                            *)
(*    `SC.f_find_wall_collisions_from_list` (In-Bounds Wall Pushout!)      *)
(* ======================================================================= *)

Local Open Scope Z_scope.

(** Exact `WallSurfaceData` record representing a `struct Surface` in memory. *)
Record WallSurfaceData : Type := mkWallSurfaceData {
  ws_type   : Z;
  ws_flags  : Z;
  ws_lowerY : Z;
  ws_upperY : Z;
  ws_v1x : Z; ws_v1y : Z; ws_v1z : Z;
  ws_v2x : Z; ws_v2y : Z; ws_v2z : Z;
  ws_v3x : Z; ws_v3y : Z; ws_v3z : Z;
  ws_nx  : float32;
  ws_ny  : float32;
  ws_nz  : float32;
  ws_oo  : float32
}.

(** Exact memory representation of `struct Surface` at `(b_s, Ptrofs.zero)`
    matching every field load in `SC.f_find_wall_collisions_from_list`. *)
Definition wall_surface_in_mem (m : mem) (b_s : block) (ws : WallSurfaceData) : Prop :=
  -32768 <= ws_type ws <= 32767 /\
  -128 <= ws_flags ws <= 127 /\
  -32768 <= ws_lowerY ws <= 32767 /\
  -32768 <= ws_upperY ws <= 32767 /\
  -32768 <= ws_v1x ws <= 32767 /\ -32768 <= ws_v1y ws <= 32767 /\ -32768 <= ws_v1z ws <= 32767 /\
  -32768 <= ws_v2x ws <= 32767 /\ -32768 <= ws_v2y ws <= 32767 /\ -32768 <= ws_v2z ws <= 32767 /\
  -32768 <= ws_v3x ws <= 32767 /\ -32768 <= ws_v3y ws <= 32767 /\ -32768 <= ws_v3z ws <= 32767 /\
  Mem.loadv Mint16signed m (Vptr b_s (Ptrofs.repr 0))  = Some (Vint (Int.repr (ws_type ws))) /\
  Mem.loadv Mint8signed  m (Vptr b_s (Ptrofs.repr 4))  = Some (Vint (Int.repr (ws_flags ws))) /\
  Mem.loadv Mint16signed m (Vptr b_s (Ptrofs.repr 6))  = Some (Vint (Int.repr (ws_lowerY ws))) /\
  Mem.loadv Mint16signed m (Vptr b_s (Ptrofs.repr 8))  = Some (Vint (Int.repr (ws_upperY ws))) /\
  Mem.loadv Mint16signed m (Vptr b_s (Ptrofs.repr 10)) = Some (Vint (Int.repr (ws_v1x ws))) /\
  Mem.loadv Mint16signed m (Vptr b_s (Ptrofs.repr 12)) = Some (Vint (Int.repr (ws_v1y ws))) /\
  Mem.loadv Mint16signed m (Vptr b_s (Ptrofs.repr 14)) = Some (Vint (Int.repr (ws_v1z ws))) /\
  Mem.loadv Mint16signed m (Vptr b_s (Ptrofs.repr 16)) = Some (Vint (Int.repr (ws_v2x ws))) /\
  Mem.loadv Mint16signed m (Vptr b_s (Ptrofs.repr 18)) = Some (Vint (Int.repr (ws_v2y ws))) /\
  Mem.loadv Mint16signed m (Vptr b_s (Ptrofs.repr 20)) = Some (Vint (Int.repr (ws_v2z ws))) /\
  Mem.loadv Mint16signed m (Vptr b_s (Ptrofs.repr 22)) = Some (Vint (Int.repr (ws_v3x ws))) /\
  Mem.loadv Mint16signed m (Vptr b_s (Ptrofs.repr 24)) = Some (Vint (Int.repr (ws_v3y ws))) /\
  Mem.loadv Mint16signed m (Vptr b_s (Ptrofs.repr 26)) = Some (Vint (Int.repr (ws_v3z ws))) /\
  Mem.loadv Mfloat32 m (Vptr b_s (Ptrofs.repr 28)) = Some (Vsingle (ws_nx ws)) /\
  Mem.loadv Mfloat32 m (Vptr b_s (Ptrofs.repr 32)) = Some (Vsingle (ws_ny ws)) /\
  Mem.loadv Mfloat32 m (Vptr b_s (Ptrofs.repr 36)) = Some (Vsingle (ws_nz ws)) /\
  Mem.loadv Mfloat32 m (Vptr b_s (Ptrofs.repr 40)) = Some (Vsingle (ws_oo ws)).

Lemma wall_surface_in_mem_unchanged :
  forall m m' b_s ws (P : block -> Z -> Prop),
    (forall ofs, P b_s ofs) ->
    Mem.unchanged_on P m m' ->
    wall_surface_in_mem m b_s ws ->
    wall_surface_in_mem m' b_s ws.
Proof.
  intros m m' b_s ws P HP Hunch Hws.
  destruct Hws as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 &
                   L0 & L4 & L6 & L8 & L10 & L12 & L14 & L16 & L18 & L20 & L22 & L24 & L26 &
                   L28 & L32 & L36 & L40).
  repeat (split; [assumption |]).
  repeat match goal with
  | |- Mem.loadv _ m' _ = _ /\ _ =>
      split; [unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch | intros; apply HP | eassumption] |]
  | |- Mem.loadv _ m' _ = _ =>
      unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch | intros; apply HP | eassumption]
  end.
Qed.

(** Exact 2D edge cross-product in `surface_collision.c:64-108` (`Float32` `mode_NE`). *)
Definition f32_wall_edge_cross (ya yb wa wb yp wp : float32) : float32 :=
  Float32.sub
    (Float32.mul (Float32.sub ya yp) (Float32.sub wb wa))
    (Float32.mul (Float32.sub wa wp) (Float32.sub yb ya)).

(** Exact Clight projection-bounds test from `surface_collision.c:59-109`.
    When `wall_proj_passes_f32 ws x y z` holds, the projection check falls
    through (`Out_normal`) without executing `Scontinue`! *)
Definition wall_proj_passes_f32 (ws : WallSurfaceData) (x y z : float32) : Prop :=
  let y1 := Float32.of_int (Int.repr (ws_v1y ws)) in
  let y2 := Float32.of_int (Int.repr (ws_v2y ws)) in
  let y3 := Float32.of_int (Int.repr (ws_v3y ws)) in
  if negb (Int.eq (Int.and (Int.repr (ws_flags ws)) (Int.repr 8)) Int.zero) then
    (* SURFACE_FLAG_X_PROJECTION set: project onto (-z, y) *)
    let w1 := Float32.of_int (Int.neg (Int.repr (ws_v1z ws))) in
    let w2 := Float32.of_int (Int.neg (Int.repr (ws_v2z ws))) in
    let w3 := Float32.of_int (Int.neg (Int.repr (ws_v3z ws))) in
    let wp := Float32.neg z in
    if Float32.cmp Cgt (ws_nx ws) WCP_F32_ZERO then
      Float32.cmp Cgt (f32_wall_edge_cross y1 y2 w1 w2 y wp) WCP_F32_ZERO = false /\
      Float32.cmp Cgt (f32_wall_edge_cross y2 y3 w2 w3 y wp) WCP_F32_ZERO = false /\
      Float32.cmp Cgt (f32_wall_edge_cross y3 y1 w3 w1 y wp) WCP_F32_ZERO = false
    else
      Float32.cmp Clt (f32_wall_edge_cross y1 y2 w1 w2 y wp) WCP_F32_ZERO = false /\
      Float32.cmp Clt (f32_wall_edge_cross y2 y3 w2 w3 y wp) WCP_F32_ZERO = false /\
      Float32.cmp Clt (f32_wall_edge_cross y3 y1 w3 w1 y wp) WCP_F32_ZERO = false
  else
    (* Z-projection: project onto (x, y) *)
    let w1 := Float32.of_int (Int.repr (ws_v1x ws)) in
    let w2 := Float32.of_int (Int.repr (ws_v2x ws)) in
    let w3 := Float32.of_int (Int.repr (ws_v3x ws)) in
    if Float32.cmp Cgt (ws_nz ws) WCP_F32_ZERO then
      Float32.cmp Cgt (f32_wall_edge_cross y1 y2 w1 w2 y x) WCP_F32_ZERO = false /\
      Float32.cmp Cgt (f32_wall_edge_cross y2 y3 w2 w3 y x) WCP_F32_ZERO = false /\
      Float32.cmp Cgt (f32_wall_edge_cross y3 y1 w3 w1 y x) WCP_F32_ZERO = false
    else
      Float32.cmp Clt (f32_wall_edge_cross y1 y2 w1 w2 y x) WCP_F32_ZERO = false /\
      Float32.cmp Clt (f32_wall_edge_cross y2 y3 w2 w3 y x) WCP_F32_ZERO = false /\
      Float32.cmp Clt (f32_wall_edge_cross y3 y1 w3 w1 y x) WCP_F32_ZERO = false.

(** Exact hit condition for wall `ws` at query point `(x, y, z)` and radius `rad`. *)
Definition wall_surf_hits_f32 (ws : WallSurfaceData) (x y z rad : float32) : Prop :=
  ws_type ws <> WCP_SURFACE_CAMERA_BOUNDARY /\
  ws_type ws <> WCP_SURFACE_VANISH_CAP_WALLS /\
  Float32.cmp Clt y (Float32.of_int (Int.repr (ws_lowerY ws))) = false /\
  Float32.cmp Cgt y (Float32.of_int (Int.repr (ws_upperY ws))) = false /\
  let off := f32_wall_offset BinarySingleNaN.mode_NE
               (ws_nx ws) (ws_ny ws) (ws_nz ws) (ws_oo ws) x y z in
  Float32.cmp Clt off (Float32.neg rad) = false /\
  Float32.cmp Cgt off rad = false /\
  wall_proj_passes_f32 ws x y z.

(** Acyclic linked list of `SurfaceNode`s in memory (`b_sn -> ... -> Vnullptr`),
    each pointing to a `WallSurfaceData` block distinct from `b_cd`. *)
Inductive wall_node_list_in_mem (m : mem) (b_cd : block) :
    val -> list (block * block * WallSurfaceData) -> Prop :=
| wnl_nil :
    wall_node_list_in_mem m b_cd Vnullptr []
| wnl_cons : forall b_sn b_s ws v_next rest,
    b_sn <> b_cd ->
    b_s <> b_cd ->
    Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 0)) = Some v_next ->
    Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 4)) = Some (Vptr b_s Ptrofs.zero) ->
    wall_surface_in_mem m b_s ws ->
    wall_node_list_in_mem m b_cd v_next rest ->
    wall_node_list_in_mem m b_cd (Vptr b_sn Ptrofs.zero) ((b_sn, b_s, ws) :: rest).

Lemma wall_node_list_unchanged :
  forall m m' b_cd v nodes,
    Mem.unchanged_on (fun b _ => b <> b_cd) m m' ->
    wall_node_list_in_mem m b_cd v nodes ->
    wall_node_list_in_mem m' b_cd v nodes.
Proof.
  intros m m' b_cd v nodes Hunch Hlst.
  induction Hlst.
  - constructor.
  - econstructor; try assumption.
    + unfold Mem.loadv in *. eapply Mem.load_unchanged_on; [exact Hunch | intros; exact H | exact H1].
    + unfold Mem.loadv in *. eapply Mem.load_unchanged_on; [exact Hunch | intros; exact H | exact H2].
    + eapply wall_surface_in_mem_unchanged with (P := fun b _ => b <> b_cd); [intros; exact H0 | exact Hunch | exact H3].
    + exact IHHlst.
Qed.

(** Low-level Clight expression & `sign_ext` helpers (matching `OpSurfaceCollision`). *)
Lemma wcp_sign_ext_8_small : forall v,
  -128 <= v <= 127 -> Int.sign_ext 8 (Int.repr v) = Int.repr v.
Proof.
  intros v Hv.
  pose proof (Int.eqmod_sign_ext 8 (Int.repr v)
    ltac:(change Int.zwordsize with 32; lia)) as [k Hk].
  pose proof (Int.sign_ext_range 8 (Int.repr v)
    ltac:(change Int.zwordsize with 32; lia)) as Hrng.
  change (Zpower.two_p 8) with 256 in Hk.
  change (Zpower.two_p (8 - 1)) with 128 in Hrng.
  rewrite Int.unsigned_repr_eq in Hk.
  change Int.modulus with 4294967296 in Hk.
  assert (Hs : Int.signed (Int.sign_ext 8 (Int.repr v)) = v).
  { destruct (Z_le_gt_dec 0 v).
    - rewrite Z.mod_small in Hk by lia. lia.
    - replace (v mod 4294967296) with (v + 4294967296) in Hk.
      + lia.
      + apply (Z.mod_unique v 4294967296 (-1) (v + 4294967296)); lia. }
  rewrite <- (Int.repr_signed (Int.sign_ext 8 (Int.repr v))), Hs.
  reflexivity.
Qed.

Lemma sem_mul_f32 : forall ge a b w m,
  Cop.sem_binary_operation ge Omul a tfloat b tfloat m = Some w ->
  exists i j, a = Vsingle i /\ b = Vsingle j /\ w = Vsingle (Float32.mul i j).
Proof.
  intros ge a b w m H.
  destruct a; destruct b; try (cbn in H; first [discriminate | destruct Archi.ptr64; discriminate]).
  exists f, f0. repeat split.
  change (Cop.sem_binary_operation ge Omul (Vsingle f) tfloat (Vsingle f0) tfloat m)
    with (Some (Vsingle (Float32.mul f f0))) in H.
  inv H. reflexivity.
Qed.

Lemma sem_cmp_f32_s16 : forall ge op c a b w m,
  (op = Olt /\ c = Clt \/ op = Ogt /\ c = Cgt) ->
  Cop.sem_binary_operation ge op a tfloat b tshort m = Some w ->
  exists f i, a = Vsingle f /\ b = Vint i /\ w = Val.of_bool (Float32.cmp c f (Float32.of_int i)).
Proof.
  intros ge op c a b w m Hop H.
  destruct Hop as [[-> ->] | [-> ->]];
    destruct a; destruct b; try (cbn in H; first [discriminate | destruct Archi.ptr64; discriminate]);
    exists f, i; repeat split;
    [ change (Cop.sem_binary_operation ge Olt (Vsingle f) tfloat (Vint i) tshort m)
        with (Some (Val.of_bool (Float32.cmp Clt f (Float32.of_int i)))) in H
    | change (Cop.sem_binary_operation ge Ogt (Vsingle f) tfloat (Vint i) tshort m)
        with (Some (Val.of_bool (Float32.cmp Cgt f (Float32.of_int i)))) in H ];
    inv H; reflexivity.
Qed.

Local Ltac wcp_clean_some :=
  repeat match goal with
  | H : Some ?a = Some ?b |- _ =>
      injection H as H; first [is_var b; subst b | is_var a; subst a | idtac]
  | H : Vsingle ?a = Vsingle ?b |- _ =>
      injection H as H; first [is_var b; subst b | is_var a; subst a | idtac]
  | H : Vint ?a = Vint ?b |- _ =>
      injection H as H; first [is_var b; subst b | is_var a; subst a | idtac]
  end.

Local Ltac wcp_inv_eexpr :=
  repeat match goal with
  | H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_single _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Eunop _ _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Eunop _ _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end]
  end.

(** Generic lvalue evaluation for `Efield (Ederef (Etempvar p (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fld fty`. *)
Lemma eval_lvalue_ptr_field :
  forall ge e le m p sid fld fty d b ofs b' ofs' bf,
    OpSurfaceCollision.fo_ok_sc ge sid fld d ->
    le ! p = Some (Vptr b ofs) ->
    eval_lvalue ge e le m
      (Efield (Ederef (Etempvar p (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fld fty)
      b' ofs' bf ->
    b' = b /\ ofs' = Ptrofs.add ofs (Ptrofs.repr d) /\ bf = Full.
Proof.
  intros ge e le m p sid fld fty d b ofs b' ofs' bf Hfo Hp Hlv.
  inv Hlv; [| cbn [typeof] in *; discriminate].
  match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  wcp_inv_eexpr. rewrite Hp in *. wcp_clean_some.
  cbn [typeof] in *.
  match goal with Ht : Tstruct _ _ = Tstruct _ _ |- _ => injection Ht as <- _; clear Ht end.
  match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv Hd; try discriminate end.
  match goal with
  | Hco : (genv_cenv ge) ! sid = Some ?co,
    Hfo2 : field_offset (genv_cenv ge) fld (co_members ?co) = OK (_, _) |- _ =>
      pose proof (Hfo co Hco) as Hfo1; rewrite Hfo1 in Hfo2; inv Hfo2
  end.
  repeat split; reflexivity.
Qed.

(** Generic field read on `Efield (Ederef (Etempvar p (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fld fty`. *)
Lemma eval_ptr_struct_field :
  forall ge e le m p sid fld fty ch d b ofs v,
    OpSurfaceCollision.fo_ok_sc ge sid fld d ->
    access_mode fty = By_value ch ->
    le ! p = Some (Vptr b ofs) ->
    eval_expr ge e le m
      (Efield (Ederef (Etempvar p (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fld fty) v ->
    Mem.loadv ch m (Vptr b (Ptrofs.add ofs (Ptrofs.repr d))) = Some v.
Proof.
  intros ge e le m p sid fld fty ch d b ofs v Hfo Hch Hp Hev.
  inv Hev.
  destruct (eval_lvalue_ptr_field _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfo Hp H) as (-> & -> & ->).
  cbn [typeof] in *.
  match goal with Hdv : deref_loc _ _ _ _ _ _ |- _ => inv Hdv; rewrite Hch in *; try discriminate; inv H1 end.
  exact H2.
Qed.

Lemma ptrofs_add_mul_small : forall a b c,
    0 <= a <= 40 -> 0 <= b <= 8 -> 0 <= c <= 4 ->
    Ptrofs.add (Ptrofs.repr a) (Ptrofs.mul (Ptrofs.repr b) (Ptrofs.of_ints (Int.repr c))) =
    Ptrofs.repr (a + b * c).
Proof.
  intros a b c Ha Hb Hc.
  unfold Ptrofs.of_ints.
  rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  unfold Ptrofs.mul, Ptrofs.add.
  assert (Hbc : 0 <= b * c <= 32) by nia.
  assert (Hmax : Ptrofs.max_unsigned = 4294967295) by (vm_compute; reflexivity).
  rewrite (Ptrofs.unsigned_repr a) by lia.
  rewrite (Ptrofs.unsigned_repr b) by lia.
  rewrite (Ptrofs.unsigned_repr c) by lia.
  rewrite (Ptrofs.unsigned_repr (b * c)) by lia.
  reflexivity.
Qed.

(** Read `surf->vertexK[idx]` (`Mint16signed` at `voff + 2 * idx`). *)
Lemma eval_surf_vtx_short :
  forall ge e le m b_s vfld voff idx val v,
    OpSurfaceCollision.fo_ok_sc ge SC._Surface vfld voff ->
    le ! SC._surf = Some (Vptr b_s Ptrofs.zero) ->
    0 <= voff <= 40 ->
    0 <= idx <= 2 ->
    Mem.loadv Mint16signed m (Vptr b_s (Ptrofs.repr (voff + 2 * idx))) = Some (Vint (Int.repr val)) ->
    eval_expr ge e le m
      (Ederef (Ebinop Oadd
        (Efield (Ederef (Etempvar SC._surf (tptr (Tstruct SC._Surface noattr)))
                        (Tstruct SC._Surface noattr)) vfld (tarray tshort 3))
        (Econst_int (Int.repr idx) tint) (tptr tshort)) tshort) v ->
    v = Vint (Int.repr val).
Proof.
  intros ge e le m b_s vfld voff idx val v Hfo Hsurf Hvoff Hidx Hld Hev.
  inv Hev.
  match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv end.
  wcp_inv_eexpr.
  match goal with Hev2 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
    inv Hev2;
    destruct (eval_lvalue_ptr_field _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfo Hsurf H) as (-> & -> & ->);
    cbn [typeof] in *;
    match goal with Hdv1 : deref_loc (tarray tshort 3) _ _ _ _ _ |- _ => inv Hdv1; try discriminate end end.
  match goal with Hadd : Cop.sem_binary_operation _ Oadd (Vptr _ _) _ (Vint _) _ _ = Some _ |- _ =>
    cbn [typeof Cop.sem_binary_operation Cop.classify_add Cop.sem_add Cop.sem_add_ptr_int
         Archi.ptr64 sizeof tshort] in Hadd;
    rewrite Ptrofs.add_zero_l in Hadd; inv Hadd end.
  cbn [typeof] in *.
  match goal with Hdv2 : deref_loc tshort _ _ _ _ _ |- _ => inv Hdv2; try discriminate end.
  cbn [access_mode tshort] in *.
  match goal with Hc : By_value Mint16signed = By_value _ |- _ => inv Hc end.
  rewrite (ptrofs_add_mul_small voff 2 idx Hvoff ltac:(lia) ltac:(lia)) in *.
  rewrite Hld in *. wcp_clean_some. reflexivity.
Qed.

(** Generic edge-guard helper for `surface_collision.c:64-108` (all 12 edge tests!). *)
Lemma exec_wall_edge_guard_pass :
  forall ge e le m op cmp yA_id yB_id wA_id wB_id wp_expr yA yB wA wB yp wp t le' m' out,
    (op = Ogt /\ cmp = Cgt \/ op = Olt /\ cmp = Clt) ->
    le ! yA_id = Some (Vsingle yA) ->
    le ! yB_id = Some (Vsingle yB) ->
    le ! wA_id = Some (Vsingle wA) ->
    le ! wB_id = Some (Vsingle wB) ->
    le ! SC._y = Some (Vsingle yp) ->
    (forall v, eval_expr ge e le m wp_expr v -> v = Vsingle wp) ->
    typeof wp_expr = tfloat ->
    Float32.cmp cmp (f32_wall_edge_cross yA yB wA wB yp wp) WCP_F32_ZERO = false ->
    exec_stmt function_entry2 ge e le m
      (Sifthenelse
        (Ebinop op
          (Ebinop Osub
            (Ebinop Omul (Ebinop Osub (Etempvar yA_id tfloat) (Etempvar SC._y tfloat) tfloat)
                         (Ebinop Osub (Etempvar wB_id tfloat) (Etempvar wA_id tfloat) tfloat) tfloat)
            (Ebinop Omul (Ebinop Osub (Etempvar wA_id tfloat) wp_expr tfloat)
                         (Ebinop Osub (Etempvar yB_id tfloat) (Etempvar yA_id tfloat) tfloat) tfloat) tfloat)
          (Econst_single WCP_F32_ZERO tfloat) tint)
        Scontinue Sskip) t le' m' out ->
    t = E0 /\ le' = le /\ m' = m /\ out = Out_normal.
Proof.
  intros ge e le m op cmp yA_id yB_id wA_id wB_id wp_expr yA yB wA wB yp wp t le' m' out
         Hop HyA HyB HwA HwB Hyp Hwp Hwpty Hfalse Hexec.
  inv Hexec.
  match goal with He : eval_expr _ _ _ _ (Ebinop op _ _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with He2 : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ =>
    inv He2; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_single _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with He1 : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
    inv He1; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
  repeat match goal with
  | He : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  | He : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  | He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end]
  end.
  match goal with Hw : eval_expr _ _ _ _ wp_expr _ |- _ =>
    pose proof (Hwp _ Hw) as -> end.
  rewrite HyA, HyB, HwA, HwB, Hyp in *. wcp_clean_some.
  cbn [typeof] in *. rewrite Hwpty in *.
  repeat match goal with
  | Hs : Cop.sem_binary_operation _ Osub (Vsingle _) tfloat (Vsingle _) tfloat _ = Some _ |- _ =>
      destruct (OpSurfaceCollision.sem_sub_f32 _ _ _ _ _ Hs) as (? & ? & ? & ? & ?); clear Hs; wcp_clean_some; subst
  | Hs : Cop.sem_binary_operation _ Omul (Vsingle _) tfloat (Vsingle _) tfloat _ = Some _ |- _ =>
      destruct (sem_mul_f32 _ _ _ _ _ Hs) as (? & ? & ? & ? & ?); clear Hs; wcp_clean_some; subst
  end.
  lazymatch goal with
  | Hcmp : Cop.sem_binary_operation _ op _ _ _ _ _ = Some ?vcmp,
    Hbv : Cop.bool_val ?vcmp _ _ = Some ?bb |- _ =>
      assert (Hop' : (op = Oeq /\ cmp = Ceq \/ op = Olt /\ cmp = Clt \/ op = Ogt /\ cmp = Cgt))
        by (destruct Hop as [[? ?] | [? ?]]; [right; right | right; left]; split; assumption);
      destruct (OpSurfaceCollision.sem_cmp_f32 _ _ _ _ _ _ _ Hop' Hcmp) as (? & ? & ? & ? & ->);
      wcp_clean_some;
      unfold f32_wall_edge_cross in Hfalse;
      rewrite Hfalse in Hbv;
      pose proof (OpSurfaceCollision.bool_val_of_bool_tint _ _ _ Hbv) as Hbb; try (is_var bb; subst bb)
  end.
  match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
  repeat split; reflexivity.
Qed.

(** Extract the exact `while` loop body `fwcfl_body` and pushout suffix `fwcfl_pushout_stmt`
    from `SC.f_find_wall_collisions_from_list.(fn_body)`. *)
Definition fwcfl_get_while (s : statement) : statement :=
  match s with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _
      (Ssequence w _)))))) => w
  | _ => Sskip
  end.

Definition fwcfl_while : statement := fwcfl_get_while (fn_body SC.f_find_wall_collisions_from_list).

Definition fwcfl_body : statement :=
  match fwcfl_while with
  | Sloop (Ssequence _ body) Sskip => body
  | _ => Sskip
  end.

(** Exact decomposition of `fwcfl_body` into its 11 sequential stages. *)
Definition fwcfl_stage (n : nat) (s : statement) : statement :=
  let fix go k st :=
    match k, st with
    | O, Ssequence a _ => a
    | S k', Ssequence _ b => go k' b
    | _, _ => st
    end in
  go n s.

Definition fwcfl_tail (n : nat) (s : statement) : statement :=
  let fix go k st :=
    match k, st with
    | O, st' => st'
    | S k', Ssequence _ b => go k' b
    | _, _ => Sskip
    end in
  go n s.

Definition fwcfl_s_pop_surf   : statement := fwcfl_stage 0 fwcfl_body.
Definition fwcfl_s_pop_next   : statement := fwcfl_stage 1 fwcfl_body.
Definition fwcfl_s_y_guard    : statement := fwcfl_stage 2 fwcfl_body.
Definition fwcfl_s_offset     : statement := fwcfl_stage 3 fwcfl_body.
Definition fwcfl_s_off_guard  : statement := fwcfl_stage 4 fwcfl_body.
Definition fwcfl_s_px         : statement := fwcfl_stage 5 fwcfl_body.
Definition fwcfl_s_pz         : statement := fwcfl_stage 6 fwcfl_body.
Definition fwcfl_s_proj       : statement := fwcfl_stage 7 fwcfl_body.
Definition fwcfl_s_cam_type   : statement := fwcfl_stage 8 fwcfl_body.
Definition fwcfl_s_push_tail  : statement := fwcfl_tail  9 fwcfl_body.

Lemma fwcfl_body_eq_stages :
  fwcfl_body =
    Ssequence fwcfl_s_pop_surf
     (Ssequence fwcfl_s_pop_next
       (Ssequence fwcfl_s_y_guard
         (Ssequence fwcfl_s_offset
           (Ssequence fwcfl_s_off_guard
             (Ssequence fwcfl_s_px
               (Ssequence fwcfl_s_pz
                 (Ssequence fwcfl_s_proj
                   (Ssequence fwcfl_s_cam_type fwcfl_s_push_tail)))))))).
Proof. reflexivity. Qed.

(** Key temp-preservation predicate for filter stages in `fwcfl_body`. *)
Definition keep_fwcfl_temps (id : ident) : bool :=
  Pos.eqb id SC._surfaceNode || Pos.eqb id SC._data ||
  Pos.eqb id SC._radius      || Pos.eqb id SC._x ||
  Pos.eqb id SC._y           || Pos.eqb id SC._z ||
  Pos.eqb id SC._numCols     || Pos.eqb id SC._surf ||
  Pos.eqb id SC._offset.

Lemma fwcfl_filter_stages_pure :
  OpSurfaceCollision.stmt_filter_prefix keep_fwcfl_temps fwcfl_s_y_guard = true /\
  OpSurfaceCollision.stmt_filter_prefix keep_fwcfl_temps fwcfl_s_off_guard = true /\
  OpSurfaceCollision.stmt_filter_prefix keep_fwcfl_temps
    (Ssequence fwcfl_s_px (Ssequence fwcfl_s_pz (Ssequence fwcfl_s_proj fwcfl_s_cam_type))) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Stage (S4): Exact ClightBigstep evaluation of `offset = nx*x + ny*y + nz*z + oo`. *)
Lemma exec_fwcfl_s_offset :
  forall ge e le m b_s ws x y z t le' m' out,
    OpSurfaceCollision.cenv_has_sc ge ->
    le ! SC._surf = Some (Vptr b_s Ptrofs.zero) ->
    le ! SC._x = Some (Vsingle x) ->
    le ! SC._y = Some (Vsingle y) ->
    le ! SC._z = Some (Vsingle z) ->
    wall_surface_in_mem m b_s ws ->
    exec_stmt function_entry2 ge e le m fwcfl_s_offset t le' m' out ->
    t = E0 /\ m' = m /\ out = Out_normal /\
    le' ! SC._offset = Some (Vsingle (f32_wall_offset BinarySingleNaN.mode_NE
                                        (ws_nx ws) (ws_ny ws) (ws_nz ws) (ws_oo ws) x y z)) /\
    (forall id, keep_fwcfl_temps id = true -> id <> SC._offset -> le' ! id = le ! id).
Proof.
  intros ge e le m b_s ws x y z t le' m' out Hc Hsurf Hx Hy Hz Hws Hexec.
  destruct Hws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                   _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                   Lnx & Lny & Lnz & Loo).
  cbn [fwcfl_s_offset fwcfl_stage fwcfl_body fwcfl_while fwcfl_get_while Swhile
       fn_body SC.f_find_wall_collisions_from_list] in Hexec.
  (* 4 sequential Sset reads of nx, ny, nz, oo, then Sset _offset *)
  inv Hexec; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'39 _) _ _ _ _ |- _ =>
    inv Hs;
    match goal with Hev : eval_expr _ _ _ _ (Efield _ SC._x _) _ |- _ =>
      destruct (OpSurfaceCollision.eval_surf_normal_comp _ _ _ _ _ _ _ _ Hc
                  (OpSurfaceCollision.fo_vec3f_x _ Hc) Hsurf Hev) as (? & ? & Hptr & Hldx);
      injection Hptr as <- <-; rewrite Ptrofs.add_zero_l in Hldx; change (28 + 0) with 28 in Hldx; rewrite Lnx in Hldx; wcp_clean_some end end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'40 _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'40 _) _ _ _ _ |- _ =>
    inv Hs;
    assert (Hsurf1 : (PTree.set SC._t'39 (Vsingle (ws_nx ws)) le) ! SC._surf = Some (Vptr b_s Ptrofs.zero))
      by (rewrite PTree.gso by discriminate; exact Hsurf);
    match goal with Hev : eval_expr _ _ _ _ (Efield _ SC._y _) _ |- _ =>
      destruct (OpSurfaceCollision.eval_surf_normal_comp _ _ _ _ _ _ _ _ Hc
                  (OpSurfaceCollision.fo_vec3f_y _ Hc) Hsurf1 Hev) as (? & ? & Hptr & Hldy);
      injection Hptr as <- <-; rewrite Ptrofs.add_zero_l in Hldy; change (28 + 4) with 32 in Hldy; rewrite Lny in Hldy; wcp_clean_some end end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'41 _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'41 _) _ _ _ _ |- _ =>
    inv Hs;
    assert (Hsurf2 : (PTree.set SC._t'40 (Vsingle (ws_ny ws)) (PTree.set SC._t'39 (Vsingle (ws_nx ws)) le)) ! SC._surf = Some (Vptr b_s Ptrofs.zero))
      by (repeat (rewrite PTree.gso by discriminate); exact Hsurf);
    match goal with Hev : eval_expr _ _ _ _ (Efield _ SC._z _) _ |- _ =>
      destruct (OpSurfaceCollision.eval_surf_normal_comp _ _ _ _ _ _ _ _ Hc
                  (OpSurfaceCollision.fo_vec3f_z _ Hc) Hsurf2 Hev) as (? & ? & Hptr & Hldz);
      injection Hptr as <- <-; rewrite Ptrofs.add_zero_l in Hldz; change (28 + 8) with 36 in Hldz; rewrite Lnz in Hldz; wcp_clean_some end end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'42 _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'42 _) _ _ _ _ |- _ =>
    inv Hs;
    assert (Hsurf3 : (PTree.set SC._t'41 (Vsingle (ws_nz ws)) (PTree.set SC._t'40 (Vsingle (ws_ny ws)) (PTree.set SC._t'39 (Vsingle (ws_nx ws)) le))) ! SC._surf = Some (Vptr b_s Ptrofs.zero))
      by (repeat (rewrite PTree.gso by discriminate); exact Hsurf);
    match goal with Hev : eval_expr _ _ _ _ (Efield _ SC._originOffset _) _ |- _ =>
      destruct (OpSurfaceCollision.eval_surf_oo _ _ _ _ _ _ Hc Hsurf3 Hev) as (? & ? & Hptr & Hldo);
      injection Hptr as <- <-; rewrite Ptrofs.add_zero_l in Hldo; rewrite Loo in Hldo; wcp_clean_some end end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._offset _) _ _ _ _ |- _ => inv Hs end.
  wcp_inv_eexpr.
  repeat match goal with
  | H : (PTree.set _ _ _) ! _ = Some _ |- _ =>
      first [rewrite PTree.gss in H | rewrite PTree.gso in H by discriminate]
  end.
  rewrite Hx, Hy, Hz in *. wcp_clean_some.
  cbn [typeof] in *.
  repeat match goal with
  | Hs : Cop.sem_binary_operation _ Omul (Vsingle _) tfloat (Vsingle _) tfloat _ = Some _ |- _ =>
      destruct (sem_mul_f32 _ _ _ _ _ Hs) as (? & ? & ? & ? & ?); clear Hs; wcp_clean_some; subst
  | Hs : Cop.sem_binary_operation _ Oadd (Vsingle _) tfloat (Vsingle _) tfloat _ = Some _ |- _ =>
      destruct (OpSurfaceCollision.sem_add_f32 _ _ _ _ _ Hs) as (? & ? & ? & ? & ?); clear Hs; wcp_clean_some; subst
  end.
  repeat split.
  - rewrite PTree.gss. reflexivity.
  - intros id Hk Hneq.
    rewrite PTree.gso by exact Hneq.
    destruct (Pos.eq_dec id SC._t'42); [subst; vm_compute in Hk; discriminate |].
    destruct (Pos.eq_dec id SC._t'41); [subst; vm_compute in Hk; discriminate |].
    destruct (Pos.eq_dec id SC._t'40); [subst; vm_compute in Hk; discriminate |].
    destruct (Pos.eq_dec id SC._t'39); [subst; vm_compute in Hk; discriminate |].
    repeat (rewrite PTree.gso by assumption). reflexivity.
Qed.

Lemma sem_cmp_Olt_s16_int : forall ge a b w m,
  Cop.sem_binary_operation ge Olt (Vint a) tshort (Vint b) tint m = Some w ->
  w = Val.of_bool (Int.lt a b).
Proof.
  intros ge a b w m H.
  change (Cop.sem_binary_operation ge Olt (Vint a) tshort (Vint b) tint m)
    with (Some (Val.of_bool (Int.lt a b))) in H.
  inv H. reflexivity.
Qed.

Lemma sem_add_s16_int : forall ge a b w m,
  Cop.sem_binary_operation ge Oadd (Vint a) tshort (Vint b) tint m = Some w ->
  w = Vint (Int.add a b).
Proof.
  intros ge a b w m H.
  change (Cop.sem_binary_operation ge Oadd (Vint a) tshort (Vint b) tint m)
    with (Some (Vint (Int.add a b))) in H.
  inv H. reflexivity.
Qed.

Lemma sem_add_int_int : forall ge a b w m,
  Cop.sem_binary_operation ge Oadd (Vint a) tint (Vint b) tint m = Some w ->
  w = Vint (Int.add a b).
Proof.
  intros ge a b w m H.
  change (Cop.sem_binary_operation ge Oadd (Vint a) tint (Vint b) tint m)
    with (Some (Vint (Int.add a b))) in H.
  inv H. reflexivity.
Qed.

Lemma sem_cast_int_s16 : forall a w m,
  Cop.sem_cast (Vint a) tint tshort m = Some w ->
  w = Vint (Int.sign_ext 16 a).
Proof.
  intros a w m H.
  change (Cop.sem_cast (Vint a) tint tshort m)
    with (Some (Vint (Int.sign_ext 16 a))) in H.
  inv H. reflexivity.
Qed.

Local Ltac wcp_kill_non_normal :=
  repeat match goal with
  | H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ ?o |- _ => inv H; try contradiction
  | H : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ ?o |- _ => inv H; try contradiction
  | H : exec_stmt _ _ _ _ _ Sskip _ _ _ ?o |- _ => inv H; try contradiction
  | H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ ?o |- _ => inv H
  end; try contradiction.

(** Stage (S10)-(S11): Exact ClightBigstep wall pushout + `walls[]` / `numWalls` / `numCols` update! *)
Lemma exec_fwcfl_push_tail :
  forall ge e le m b_cd o_cd b_s ws dx0 dy0 dz0 nw0 rad off nc t le' m' out,
    OpSurfaceCollision.cenv_has_sc ge ->
    Ptrofs.unsigned o_cd + 40 <= Ptrofs.modulus ->
    b_s <> b_cd ->
    le ! SC._data = Some (Vptr b_cd o_cd) ->
    le ! SC._surf = Some (Vptr b_s Ptrofs.zero) ->
    le ! SC._radius = Some (Vsingle rad) ->
    le ! SC._offset = Some (Vsingle off) ->
    le ! SC._numCols = Some (Vint nc) ->
    wall_surface_in_mem m b_s ws ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz0) ->
    0 <= nw0 <= 4 ->
    Mem.loadv Mint16signed m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr nw0)) ->
    exec_stmt function_entry2 ge e le m fwcfl_s_push_tail t le' m' out ->
    let dx1 := f32_wall_push_coord BinarySingleNaN.mode_NE dx0 (ws_nx ws) rad off in
    let dz1 := f32_wall_push_coord BinarySingleNaN.mode_NE dz0 (ws_nz ws) rad off in
    let nw1 := if Z_lt_dec nw0 4 then nw0 + 1 else nw0 in
    t = E0 /\ out = Out_normal /\
    le' ! SC._numCols = Some (Vint (Int.add nc Int.one)) /\
    (forall id, keep_fwcfl_temps id = true -> id <> SC._numCols -> le' ! id = le ! id) /\
    Mem.unchanged_on (fun b _ => b <> b_cd) m m' /\
    Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx1) /\
    Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
    Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz1) /\
    Mem.loadv Mint16signed m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr nw1)) /\
    (0 <= nw0 < 4 ->
      Mem.loadv Mptr m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * nw0)))) = Some (Vptr b_s Ptrofs.zero)) /\
    (forall k, 0 <= k < 4 -> k <> nw0 ->
      Mem.loadv Mptr m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * k)))) =
      Mem.loadv Mptr m  (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * k))))).
Proof.
  intros ge e le m b_cd o_cd b_s ws dx0 dy0 dz0 nw0 rad off nc t le' m' out
         Hc Ho Hneq Hdata Hsurf Hrad Hoff Hnc Hws Ldx Ldy Ldz Hnw_rng Lnw Hexec dx1 dz1 nw1.
  destruct Hws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                   _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                   Lnx & _ & Lnz & _).
  assert (Hmptr : Mptr = Mint32) by (vm_compute; reflexivity).
  assert (Hadd_u : forall d, 0 <= d < 40 -> Ptrofs.unsigned (Ptrofs.add o_cd (Ptrofs.repr d)) = Ptrofs.unsigned o_cd + d).
  { intros d Hd.
    pose proof (Ptrofs.unsigned_range o_cd).
    assert (Hmax : Ptrofs.max_unsigned = 4294967295) by (vm_compute; reflexivity).
    assert (Hmod : Ptrofs.modulus = 4294967296) by (vm_compute; reflexivity).
    unfold Ptrofs.add.
    rewrite (Ptrofs.unsigned_repr d) by lia.
    rewrite Ptrofs.unsigned_repr by lia. reflexivity. }
  cbn [fwcfl_s_push_tail fwcfl_tail fwcfl_body fwcfl_while fwcfl_get_while Swhile
       fn_body SC.f_find_wall_collisions_from_list] in Hexec.
  (* 1. data->x = data->x + surf->normal.x * (radius - offset) *)
  inv Hexec; [| wcp_kill_non_normal].
  lazymatch goal with Hx_seq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'10 _) _) _ _ _ Out_normal |- _ =>
    inv Hx_seq; [| wcp_kill_non_normal];
    lazymatch goal with Hs10 : exec_stmt _ _ _ _ _ (Sset SC._t'10 _) _ _ _ _ |- _ =>
      inv Hs10;
      lazymatch goal with Hev : eval_expr _ _ _ _ (Efield _ SC._x _) _ |- _ =>
        pose proof (eval_ptr_struct_field _ _ _ _ _ _ _ tfloat Mfloat32 _ _ _ _ (wcp_fo_wcd_x _ Hc) eq_refl Hdata Hev) as Hld;
        rewrite Ldx in Hld; wcp_clean_some end end;
    lazymatch goal with Hsq11 : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'11 _) _) _ _ _ _ |- _ =>
      inv Hsq11; [| wcp_kill_non_normal] end;
    lazymatch goal with Hs11 : exec_stmt _ _ _ _ _ (Sset SC._t'11 _) _ _ _ _ |- _ =>
      inv Hs11;
      assert (Hsurf1 : (PTree.set SC._t'10 (Vsingle dx0) le) ! SC._surf = Some (Vptr b_s Ptrofs.zero))
        by (rewrite PTree.gso by discriminate; exact Hsurf);
      lazymatch goal with Hev : eval_expr _ _ _ _ (Efield (Efield _ SC._normal _) SC._x _) _ |- _ =>
        destruct (OpSurfaceCollision.eval_surf_normal_comp _ _ _ _ _ _ _ _ Hc
                    (OpSurfaceCollision.fo_vec3f_x _ Hc) Hsurf1 Hev) as (? & ? & Hptr & Hldnx);
        injection Hptr as <- <-; rewrite Ptrofs.add_zero_l in Hldnx; change (28 + 0) with 28 in Hldnx; rewrite Lnx in Hldnx; wcp_clean_some end end;
    lazymatch goal with Hasx : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
      inv Hasx;
      lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Efield _ SC._x _) _ _ _ |- _ =>
        assert (Hd_x : (PTree.set SC._t'11 (Vsingle (ws_nx ws)) (PTree.set SC._t'10 (Vsingle dx0) le)) ! SC._data = Some (Vptr b_cd o_cd))
          by (repeat (rewrite PTree.gso by discriminate); exact Hdata);
        destruct (eval_lvalue_ptr_field _ _ _ _ _ _ _ _ _ _ _ _ _ _ (wcp_fo_wcd_x _ Hc) Hd_x Hlv) as (-> & -> & ->) end;
      wcp_inv_eexpr;
      repeat match goal with H : (PTree.set _ _ _) ! _ = Some _ |- _ =>
        first [rewrite PTree.gss in H | rewrite PTree.gso in H by discriminate] end;
      rewrite Hrad, Hoff in *; wcp_clean_some; cbn [typeof] in *;
      lazymatch goal with Hs : Cop.sem_binary_operation _ Osub _ tfloat _ tfloat _ = Some _ |- _ =>
        destruct (OpSurfaceCollision.sem_sub_f32 _ _ _ _ _ Hs) as (? & ? & ? & ? & ->); clear Hs; wcp_clean_some end;
      lazymatch goal with Hs : Cop.sem_binary_operation _ Omul _ tfloat _ tfloat _ = Some _ |- _ =>
        destruct (sem_mul_f32 _ _ _ _ _ Hs) as (? & ? & ? & ? & ->); clear Hs; wcp_clean_some end;
      lazymatch goal with Hs : Cop.sem_binary_operation _ Oadd _ tfloat _ tfloat _ = Some _ |- _ =>
        destruct (OpSurfaceCollision.sem_add_f32 _ _ _ _ _ Hs) as (? & ? & ? & ? & ->); clear Hs; wcp_clean_some end;
      lazymatch goal with Hc1 : Cop.sem_cast (Vsingle _) tfloat tfloat _ = Some _ |- _ =>
        cbn [Cop.sem_cast Cop.classify_cast tfloat] in Hc1; inv Hc1 end;
      lazymatch goal with Hal : assign_loc _ tfloat _ _ _ _ _ _ |- _ =>
        inv Hal; try discriminate;
        cbn [access_mode tfloat] in *; lazymatch goal with Hch : By_value Mfloat32 = By_value _ |- _ => inv Hch end end end end.
  lazymatch goal with Hst : Mem.storev Mfloat32 ?m0 _ _ = Some ?mx |- _ =>
    rename m0 into m_init; rename mx into m_x; rename Hst into Hst_x end.
  fold dx1 in Hst_x.
  assert (Hunch_x : Mem.unchanged_on (fun b _ => b <> b_cd) m_init m_x).
  { eapply Mem.store_unchanged_on; [exact Hst_x | intros i _ Hc0; exact (Hc0 eq_refl)]. }
  assert (Ldx_x : Mem.loadv Mfloat32 m_x (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx1)).
  { unfold Mem.loadv, Mem.storev in *. rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_x). reflexivity. }
  assert (Ldy_x : Mem.loadv Mfloat32 m_x (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0)).
  { unfold Mem.loadv, Mem.storev in *. rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_x); [exact Ldy | right; rewrite !Hadd_u by lia; simpl; lia]. }
  assert (Ldz_x : Mem.loadv Mfloat32 m_x (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz0)).
  { unfold Mem.loadv, Mem.storev in *. rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_x); [exact Ldz | right; rewrite !Hadd_u by lia; simpl; lia]. }
  assert (Lnw_x : Mem.loadv Mint16signed m_x (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr nw0))).
  { unfold Mem.loadv, Mem.storev in *. rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_x); [exact Lnw | right; rewrite !Hadd_u by lia; simpl; lia]. }
  assert (Lnz_x : Mem.loadv Mfloat32 m_x (Vptr b_s (Ptrofs.repr 36)) = Some (Vsingle (ws_nz ws))).
  { unfold Mem.loadv in *. eapply Mem.load_unchanged_on; [exact Hunch_x | intros; exact Hneq | exact Lnz]. }
  assert (Lw_x : forall k, 0 <= k < 4 ->
    Mem.loadv Mptr m_x    (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * k)))) =
    Mem.loadv Mptr m_init (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * k))))).
  { intros k Hk. unfold Mem.loadv, Mem.storev in *.
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_x); [reflexivity | right; rewrite !Hadd_u by lia; try rewrite !Hmptr; cbn [size_chunk]; lia]. }
  clear Hst_x.
  (* 2. data->z = data->z + surf->normal.z * (radius - offset) *)
  lazymatch goal with Hrem : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SC._t'8 _) _) _) _ _ _ _ |- _ =>
    inv Hrem; [| wcp_kill_non_normal] end.
  lazymatch goal with Hz_seq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'8 _) _) _ _ _ Out_normal |- _ =>
    inv Hz_seq; [| wcp_kill_non_normal];
    lazymatch goal with Hs8 : exec_stmt _ _ _ _ _ (Sset SC._t'8 _) _ _ _ _ |- _ =>
      inv Hs8;
      assert (Hdata1 : (PTree.set SC._t'11 (Vsingle (ws_nx ws)) (PTree.set SC._t'10 (Vsingle dx0) le)) ! SC._data = Some (Vptr b_cd o_cd))
        by (repeat (rewrite PTree.gso by discriminate); exact Hdata);
      lazymatch goal with Hev : eval_expr _ _ _ _ (Efield _ SC._z _) _ |- _ =>
        pose proof (eval_ptr_struct_field _ _ _ _ _ _ _ tfloat Mfloat32 _ _ _ _ (wcp_fo_wcd_z _ Hc) eq_refl Hdata1 Hev) as Hld;
        rewrite Ldz_x in Hld; wcp_clean_some end end;
    lazymatch goal with Hsq9 : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'9 _) _) _ _ _ _ |- _ =>
      inv Hsq9; [| wcp_kill_non_normal] end;
    lazymatch goal with Hs9 : exec_stmt _ _ _ _ _ (Sset SC._t'9 _) _ _ _ _ |- _ =>
      inv Hs9;
      assert (Hsurf2 : (PTree.set SC._t'8 (Vsingle dz0) (PTree.set SC._t'11 (Vsingle (ws_nx ws)) (PTree.set SC._t'10 (Vsingle dx0) le))) ! SC._surf = Some (Vptr b_s Ptrofs.zero))
        by (repeat (rewrite PTree.gso by discriminate); exact Hsurf);
      lazymatch goal with Hev : eval_expr _ _ _ _ (Efield (Efield _ SC._normal _) SC._z _) _ |- _ =>
        destruct (OpSurfaceCollision.eval_surf_normal_comp _ _ _ _ _ _ _ _ Hc
                    (OpSurfaceCollision.fo_vec3f_z _ Hc) Hsurf2 Hev) as (? & ? & Hptr & Hldnz);
        injection Hptr as <- <-; rewrite Ptrofs.add_zero_l in Hldnz; change (28 + 8) with 36 in Hldnz; rewrite Lnz_x in Hldnz; wcp_clean_some end end;
    lazymatch goal with Hasz : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
      inv Hasz;
      lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Efield _ SC._z _) _ _ _ |- _ =>
        assert (Hd_z : (PTree.set SC._t'9 (Vsingle (ws_nz ws)) (PTree.set SC._t'8 (Vsingle dz0) (PTree.set SC._t'11 (Vsingle (ws_nx ws)) (PTree.set SC._t'10 (Vsingle dx0) le)))) ! SC._data = Some (Vptr b_cd o_cd))
          by (repeat (rewrite PTree.gso by discriminate); exact Hdata);
        destruct (eval_lvalue_ptr_field _ _ _ _ _ _ _ _ _ _ _ _ _ _ (wcp_fo_wcd_z _ Hc) Hd_z Hlv) as (-> & -> & ->) end;
      wcp_inv_eexpr;
      repeat match goal with H : (PTree.set _ _ _) ! _ = Some _ |- _ =>
        first [rewrite PTree.gss in H | rewrite PTree.gso in H by discriminate] end;
      rewrite Hrad, Hoff in *; wcp_clean_some; cbn [typeof] in *;
      lazymatch goal with Hs : Cop.sem_binary_operation _ Osub _ tfloat _ tfloat _ = Some _ |- _ =>
        destruct (OpSurfaceCollision.sem_sub_f32 _ _ _ _ _ Hs) as (? & ? & ? & ? & ->); clear Hs; wcp_clean_some end;
      lazymatch goal with Hs : Cop.sem_binary_operation _ Omul _ tfloat _ tfloat _ = Some _ |- _ =>
        destruct (sem_mul_f32 _ _ _ _ _ Hs) as (? & ? & ? & ? & ->); clear Hs; wcp_clean_some end;
      lazymatch goal with Hs : Cop.sem_binary_operation _ Oadd _ tfloat _ tfloat _ = Some _ |- _ =>
        destruct (OpSurfaceCollision.sem_add_f32 _ _ _ _ _ Hs) as (? & ? & ? & ? & ->); clear Hs; wcp_clean_some end;
      lazymatch goal with Hc1 : Cop.sem_cast (Vsingle _) tfloat tfloat _ = Some _ |- _ =>
        cbn [Cop.sem_cast Cop.classify_cast tfloat] in Hc1; inv Hc1 end;
      lazymatch goal with Hal : assign_loc _ tfloat _ _ _ _ _ _ |- _ =>
        inv Hal; try discriminate;
        cbn [access_mode tfloat] in *; lazymatch goal with Hch : By_value Mfloat32 = By_value _ |- _ => inv Hch end end end end.
  lazymatch goal with Hst : Mem.storev Mfloat32 _ _ _ = Some ?mz |- _ => rename mz into m_z; rename Hst into Hst_z end.
  fold dz1 in Hst_z.
  assert (Hunch_z : Mem.unchanged_on (fun b _ => b <> b_cd) m_init m_z).
  { eapply Mem.unchanged_on_trans; [exact Hunch_x | eapply Mem.store_unchanged_on; [exact Hst_z | intros i _ Hc0; exact (Hc0 eq_refl)]]. }
  assert (Ldx_z : Mem.loadv Mfloat32 m_z (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx1)).
  { unfold Mem.loadv, Mem.storev in *. rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_z); [exact Ldx_x | right; rewrite !Hadd_u by lia; simpl; lia]. }
  assert (Ldy_z : Mem.loadv Mfloat32 m_z (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0)).
  { unfold Mem.loadv, Mem.storev in *. rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_z); [exact Ldy_x | right; rewrite !Hadd_u by lia; simpl; lia]. }
  assert (Ldz_z : Mem.loadv Mfloat32 m_z (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz1)).
  { unfold Mem.loadv, Mem.storev in *. rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_z). reflexivity. }
  assert (Lnw_z : Mem.loadv Mint16signed m_z (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr nw0))).
  { unfold Mem.loadv, Mem.storev in *. rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_z); [exact Lnw_x | right; rewrite !Hadd_u by lia; simpl; lia]. }
  assert (Lw_z : forall k, 0 <= k < 4 ->
    Mem.loadv Mptr m_z    (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * k)))) =
    Mem.loadv Mptr m_init (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * k))))).
  { intros k Hk. unfold Mem.loadv, Mem.storev in *.
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_z); [exact (Lw_x k Hk) | right; rewrite !Hadd_u by lia; try rewrite !Hmptr; cbn [size_chunk]; lia]. }
  (* 3. if (data->numWalls < 4) { t'6 = data->numWalls; data->numWalls = t'6+1; data->walls[t'6] = surf; } *)
  set (le_z := PTree.set SC._t'9 (Vsingle (ws_nz ws))
                (PTree.set SC._t'8 (Vsingle dz0)
                  (PTree.set SC._t'11 (Vsingle (ws_nx ws))
                    (PTree.set SC._t'10 (Vsingle dx0) le)))) in *.
  assert (Hle_z_keep : forall id, keep_fwcfl_temps id = true -> le_z ! id = le ! id).
  { intros id Hk. unfold le_z.
    destruct (Pos.eq_dec id SC._t'9); [subst; vm_compute in Hk; discriminate |].
    destruct (Pos.eq_dec id SC._t'8); [subst; vm_compute in Hk; discriminate |].
    destruct (Pos.eq_dec id SC._t'11); [subst; vm_compute in Hk; discriminate |].
    destruct (Pos.eq_dec id SC._t'10); [subst; vm_compute in Hk; discriminate |].
    repeat (rewrite PTree.gso by assumption). reflexivity. }
  assert (Hnw_block : forall tB leB mB outB,
    exec_stmt function_entry2 ge e le_z m_z
      (Ssequence
        (Sset SC._t'7 (Efield (Ederef (Etempvar SC._data (tptr (Tstruct SC._WallCollisionData noattr)))
                                      (Tstruct SC._WallCollisionData noattr)) SC._numWalls tshort))
        (Sifthenelse (Ebinop Olt (Etempvar SC._t'7 tshort) (Econst_int (Int.repr 4) tint) tint)
          (Ssequence
            (Ssequence
              (Sset SC._t'6 (Efield (Ederef (Etempvar SC._data (tptr (Tstruct SC._WallCollisionData noattr)))
                                            (Tstruct SC._WallCollisionData noattr)) SC._numWalls tshort))
              (Sassign (Efield (Ederef (Etempvar SC._data (tptr (Tstruct SC._WallCollisionData noattr)))
                                       (Tstruct SC._WallCollisionData noattr)) SC._numWalls tshort)
                       (Ebinop Oadd (Etempvar SC._t'6 tshort) (Econst_int (Int.repr 1) tint) tint)))
            (Sassign (Ederef (Ebinop Oadd
                               (Efield (Ederef (Etempvar SC._data (tptr (Tstruct SC._WallCollisionData noattr)))
                                               (Tstruct SC._WallCollisionData noattr)) SC._walls
                                       (tarray (tptr (Tstruct SC._Surface noattr)) 4))
                               (Etempvar SC._t'6 tshort) (tptr (tptr (Tstruct SC._Surface noattr))))
                             (tptr (Tstruct SC._Surface noattr)))
                     (Etempvar SC._surf (tptr (Tstruct SC._Surface noattr)))))
          Sskip)) tB leB mB outB ->
    tB = E0 /\ outB = Out_normal /\
    (forall id, keep_fwcfl_temps id = true -> leB ! id = le ! id) /\
    Mem.unchanged_on (fun b _ => b <> b_cd) m_z mB /\
    Mem.loadv Mfloat32 mB (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx1) /\
    Mem.loadv Mfloat32 mB (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
    Mem.loadv Mfloat32 mB (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz1) /\
    Mem.loadv Mint16signed mB (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr nw1)) /\
    (0 <= nw0 < 4 ->
      Mem.loadv Mptr mB (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * nw0)))) = Some (Vptr b_s Ptrofs.zero)) /\
    (forall k, 0 <= k < 4 -> k <> nw0 ->
      Mem.loadv Mptr mB (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * k)))) =
      Mem.loadv Mptr m_z (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * k)))))).
  { intros tB leB mB outB Hnb.
    inv Hnb; [| wcp_kill_non_normal].
    lazymatch goal with Hs7 : exec_stmt _ _ _ _ _ (Sset SC._t'7 _) _ _ _ _ |- _ =>
      inv Hs7;
      assert (Hdz : le_z ! SC._data = Some (Vptr b_cd o_cd)) by (rewrite Hle_z_keep by reflexivity; exact Hdata);
      lazymatch goal with Hev : eval_expr _ _ _ _ (Efield _ SC._numWalls _) _ |- _ =>
        pose proof (eval_ptr_struct_field _ _ _ _ _ _ _ tshort Mint16signed _ _ _ _ (wcp_fo_wcd_numWalls _ Hc) eq_refl Hdz Hev) as Hld;
        rewrite Lnw_z in Hld; wcp_clean_some end end.
    lazymatch goal with Hite : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hite end.
    wcp_inv_eexpr. rewrite PTree.gss in *. wcp_clean_some.
    lazymatch goal with Hcmp : Cop.sem_binary_operation _ Olt _ _ _ _ _ = Some _,
                        Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ =>
      cbn [typeof] in Hcmp, Hbv;
      pose proof (sem_cmp_Olt_s16_int _ _ _ _ _ Hcmp) as ->;
      pose proof (OpSurfaceCollision.bool_val_of_bool_tint _ _ _ Hbv) as Hbb;
      unfold Int.lt in Hbb;
      rewrite !Int.signed_repr in Hbb by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia);
      subst bb end.
    unfold nw1. destruct (zlt nw0 4) as [Hlt4 | Hge4]; destruct (Z_lt_dec nw0 4); try lia;
      try try match goal with Hbr : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => cbv iota in Hbr end.
    - (* nw0 < 4: increment numWalls and store surf into walls[nw0] *)
      lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SC._t'6 _) _) _) _ _ _ _ |- _ =>
        inv Hsq; [| wcp_kill_non_normal] end.
      lazymatch goal with Hsq2 : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'6 _) _) _ _ _ Out_normal |- _ =>
        inv Hsq2; [| wcp_kill_non_normal];
        lazymatch goal with Hs6 : exec_stmt _ _ _ _ _ (Sset SC._t'6 _) _ _ _ _ |- _ =>
          inv Hs6;
          assert (Hd7 : (PTree.set SC._t'7 (Vint (Int.repr nw0)) le_z) ! SC._data = Some (Vptr b_cd o_cd))
            by (rewrite PTree.gso by discriminate; rewrite Hle_z_keep by reflexivity; exact Hdata);
          lazymatch goal with Hev : eval_expr _ _ _ _ (Efield _ SC._numWalls _) _ |- _ =>
            pose proof (eval_ptr_struct_field _ _ _ _ _ _ _ tshort Mint16signed _ _ _ _ (wcp_fo_wcd_numWalls _ Hc) eq_refl Hd7 Hev) as Hld;
            rewrite Lnw_z in Hld; wcp_clean_some end end;
        lazymatch goal with Hasn : exec_stmt _ _ _ _ _ (Sassign (Efield _ SC._numWalls _) _) _ _ _ _ |- _ =>
          inv Hasn; cbn [typeof] in *;
          lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Efield _ SC._numWalls _) _ _ _ |- _ =>
            assert (Hd6 : (PTree.set SC._t'6 (Vint (Int.repr nw0)) (PTree.set SC._t'7 (Vint (Int.repr nw0)) le_z)) ! SC._data = Some (Vptr b_cd o_cd))
              by (repeat (rewrite PTree.gso by discriminate); rewrite Hle_z_keep by reflexivity; exact Hdata);
            destruct (eval_lvalue_ptr_field _ _ _ _ _ _ _ _ _ _ _ _ _ _ (wcp_fo_wcd_numWalls _ Hc) Hd6 Hlv) as (-> & -> & ->) end;
          wcp_inv_eexpr; rewrite PTree.gss in *; wcp_clean_some;
          lazymatch goal with Hadd : Cop.sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
            cbn [typeof] in Hadd; pose proof (sem_add_s16_int _ _ _ _ _ Hadd) as -> end;
          lazymatch goal with Hc1 : Cop.sem_cast _ _ tshort _ = Some _ |- _ =>
            cbn [typeof] in Hc1; pose proof (sem_cast_int_s16 _ _ _ Hc1) as -> end;
          lazymatch goal with Hal : assign_loc _ tshort _ _ _ _ _ _ |- _ =>
            inv Hal; try discriminate;
            cbn [access_mode tshort] in *; lazymatch goal with Hch : By_value Mint16signed = By_value _ |- _ => inv Hch end end end end.
      lazymatch goal with Hst : Mem.storev Mint16signed _ _ _ = Some ?mnw |- _ => rename mnw into m_nw; rename Hst into Hst_nw end.
      replace (Int.sign_ext 16 (Int.add (Int.repr nw0) (Int.repr 1))) with (Int.repr (nw0 + 1)) in Hst_nw
        by (rewrite Int.add_signed, !Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia);
            symmetry; apply OpSurfaceCollision.sign_ext_16_small; lia).
      lazymatch goal with Hasw : exec_stmt _ _ _ _ _ (Sassign (Ederef _ _) _) _ _ _ _ |- _ =>
        inv Hasw; cbn [typeof] in *;
        lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv end;
        wcp_inv_eexpr;
        lazymatch goal with Hev2 : eval_expr _ _ _ _ (Efield _ SC._walls _) _ |- _ =>
          inv Hev2;
          assert (Hd6' : (PTree.set SC._t'6 (Vint (Int.repr nw0)) (PTree.set SC._t'7 (Vint (Int.repr nw0)) le_z)) ! SC._data = Some (Vptr b_cd o_cd))
            by (repeat (rewrite PTree.gso by discriminate); rewrite Hle_z_keep by reflexivity; exact Hdata);
          lazymatch goal with Hlv2 : eval_lvalue _ _ _ _ (Efield _ SC._walls _) _ _ _ |- _ =>
            destruct (eval_lvalue_ptr_field _ _ _ _ _ _ _ _ _ _ _ _ _ _ (wcp_fo_wcd_walls _ Hc) Hd6' Hlv2) as (-> & -> & ->) end;
          cbn [typeof] in *;
          lazymatch goal with Hdv1 : deref_loc (tarray _ 4) _ _ _ _ _ |- _ => inv Hdv1; try discriminate end end;
        rewrite PTree.gss in *; repeat (rewrite PTree.gso in * by discriminate);
        rewrite Hle_z_keep in * by reflexivity; rewrite Hsurf in *; wcp_clean_some;
        lazymatch goal with Hadd : Cop.sem_binary_operation _ Oadd (Vptr _ _) _ (Vint _) _ _ = Some _ |- _ =>
          cbn [typeof Cop.sem_binary_operation Cop.classify_add Cop.sem_add Cop.sem_add_ptr_int] in Hadd;
          replace Archi.ptr64 with false in Hadd by reflexivity;
          replace (if Archi.ptr64 then 8 else 4) with 4 in Hadd by (vm_compute; reflexivity);
          injection Hadd as Hadd;
          try (match type of Hadd with Vptr _ _ = Vptr _ _ => let H1 := fresh in let H2 := fresh in injection Hadd as H1 H2; rewrite <- H1, <- H2 in * end) end;
        lazymatch goal with Hc1 : Cop.sem_cast (Vptr _ _) _ _ _ = Some _ |- _ =>
          cbn [Cop.sem_cast Cop.classify_cast tptr] in Hc1; inv Hc1 end;
        lazymatch goal with Hal : assign_loc _ (tptr _) _ _ _ _ _ _ |- _ =>
          inv Hal; try discriminate;
          cbn [access_mode tptr] in *; lazymatch goal with Hch : By_value Mptr = By_value _ |- _ => inv Hch end end end.
      lazymatch goal with Hst : Mem.storev Mptr _ _ _ = Some mB |- _ => rename Hst into Hst_w end.
      assert (Hw_ofs : Ptrofs.add (Ptrofs.add o_cd (Ptrofs.repr 24))
                         (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr nw0))) =
                       Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * nw0))).
      { rewrite Ptrofs.add_assoc. f_equal. apply ptrofs_add_mul_small; lia. }
      replace (if Archi.ptr64 then 8 else 4) with 4 in Hst_w by (vm_compute; reflexivity).
      rewrite Hw_ofs in Hst_w.
      match goal with |- _ /\ _ /\ _ /\ Mem.unchanged_on ?P ?mz mB /\ _ =>
        assert (Hunch_b : Mem.unchanged_on P mz mB) end.
      { eapply Mem.unchanged_on_trans.
        - eapply Mem.store_unchanged_on; [exact Hst_nw | intros i _ Hc0; exact (Hc0 eq_refl)].
        - eapply Mem.store_unchanged_on; [exact Hst_w  | intros i _ Hc0; exact (Hc0 eq_refl)]. }
      split; [reflexivity |]. split; [reflexivity |].
      split.
      + intros id Hk.
        destruct (Pos.eq_dec id SC._t'6); [subst; vm_compute in Hk; discriminate |].
        destruct (Pos.eq_dec id SC._t'7); [subst; vm_compute in Hk; discriminate |].
        repeat (rewrite PTree.gso by assumption). exact (Hle_z_keep id Hk).
      + split; [exact Hunch_b |].
        split.
        * unfold Mem.loadv, Mem.storev in *.
          rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_w) by (right; rewrite !Hadd_u by lia; try rewrite !Hmptr; cbn [size_chunk]; lia).
          rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_nw) by (right; rewrite !Hadd_u by lia; try rewrite !Hmptr; cbn [size_chunk]; lia).
          exact Ldx_z.
        * split.
          -- unfold Mem.loadv, Mem.storev in *.
             rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_w) by (right; rewrite !Hadd_u by lia; try rewrite !Hmptr; cbn [size_chunk]; lia).
             rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_nw) by (right; rewrite !Hadd_u by lia; try rewrite !Hmptr; cbn [size_chunk]; lia).
             exact Ldy_z.
          -- split.
             ++ unfold Mem.loadv, Mem.storev in *.
                rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_w) by (right; rewrite !Hadd_u by lia; try rewrite !Hmptr; cbn [size_chunk]; lia).
                rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_nw) by (right; rewrite !Hadd_u by lia; try rewrite !Hmptr; cbn [size_chunk]; lia).
                exact Ldz_z.
             ++ split.
                ** unfold Mem.loadv, Mem.storev in *.
                   rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_w) by (right; rewrite !Hadd_u by lia; try rewrite !Hmptr; cbn [size_chunk]; lia).
                   rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_nw).
                   simpl. rewrite OpSurfaceCollision.sign_ext_16_small by lia. reflexivity.
                ** split.
                   --- intros _. unfold Mem.loadv, Mem.storev in *.
                       rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_w). reflexivity.
                   --- intros k Hk Hknw. unfold Mem.loadv, Mem.storev in *.
                       rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_w) by (right; rewrite !Hadd_u by lia; try rewrite !Hmptr; cbn [size_chunk]; lia).
                       rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_nw) by (right; rewrite !Hadd_u by lia; try rewrite !Hmptr; cbn [size_chunk]; lia).
                       reflexivity.
    - (* nw0 >= 4: Sskip *)
      lazymatch goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
      split; [reflexivity |]. split; [reflexivity |].
      split.
      + intros id Hk.
        destruct (Pos.eq_dec id SC._t'7); [subst; vm_compute in Hk; discriminate |].
        rewrite PTree.gso by assumption. exact (Hle_z_keep id Hk).
      + split; [apply Mem.unchanged_on_refl |].
        split; [exact Ldx_z |]. split; [exact Ldy_z |]. split; [exact Ldz_z |].
        split; [exact Lnw_z |]. split; [intros Hbad; lia | intros k Hk _; reflexivity]. }
  (* 4. Combine Hnw_block with numCols = numCols + 1 *)
  lazymatch goal with Htail : exec_stmt _ _ _ _ _ (Ssequence _ (Sset SC._numCols _)) _ _ _ _ |- _ =>
    inv Htail;
    [ | lazymatch goal with Hbad : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'7 _) _) _ _ _ _ |- _ =>
          destruct (Hnw_block _ _ _ _ Hbad) as (_ & HoutB & _); subst; contradiction end ] end.
  lazymatch goal with Hok : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'7 _) _) _ _ _ _ |- _ =>
    destruct (Hnw_block _ _ _ _ Hok)
      as (-> & _ & Hle_B & Hunch_B & Ldx_B & Ldy_B & Ldz_B & Lnw_B & Lw_hit & Lw_oth) end.
  lazymatch goal with Hinc : exec_stmt _ _ _ _ _ (Sset SC._numCols _) _ _ _ _ |- _ => inv Hinc end.
  wcp_inv_eexpr. rewrite Hle_B in * by reflexivity. rewrite Hnc in *. wcp_clean_some.
  lazymatch goal with Hadd : Cop.sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hadd; pose proof (sem_add_int_int _ _ _ _ _ Hadd) as -> end.
  split; [reflexivity |]. split; [reflexivity |].
  split; [rewrite PTree.gss; reflexivity |].
  split; [intros id Hk Hneq_nc; rewrite PTree.gso by exact Hneq_nc; exact (Hle_B id Hk) |].
  split; [eapply Mem.unchanged_on_trans; [exact Hunch_z | exact Hunch_B] |].
  split; [exact Ldx_B |]. split; [exact Ldy_B |]. split; [exact Ldz_B |].
  split; [exact Lnw_B |]. split; [exact Lw_hit |].
  intros k Hk Hknw. rewrite (Lw_oth k Hk Hknw). exact (Lw_z k Hk).
Qed.


(** Helper: `Ebinop Oand (Etempvar _ tschar) (Ebinop Oshl 1 3 tint) tint` evaluation. *)
Lemma sem_and_s8_shl13 : forall ge a w m,
  Cop.sem_binary_operation ge Oand (Vint a) tschar
    (Vint (Int.shl (Int.repr 1) (Int.repr 3))) tint m = Some w ->
  w = Vint (Int.and a (Int.repr 8)).
Proof.
  intros ge a w m H.
  change (Int.shl (Int.repr 1) (Int.repr 3)) with (Int.repr 8) in H.
  change (Cop.sem_binary_operation ge Oand (Vint a) tschar (Vint (Int.repr 8)) tint m)
    with (Some (Vint (Int.and a (Int.repr 8)))) in H.
  inv H. reflexivity.
Qed.

Lemma sem_eq_s16_int : forall ge a b w m,
  Cop.sem_binary_operation ge Oeq (Vint a) tshort (Vint b) tint m = Some w ->
  w = Val.of_bool (Int.eq a b).
Proof.
  intros ge a b w m H.
  change (Cop.sem_binary_operation ge Oeq (Vint a) tshort (Vint b) tint m)
    with (Some (Val.of_bool (Int.eq a b))) in H.
  inv H. reflexivity.
Qed.

Lemma sem_cast_s16_f32 : forall a w m,
  Cop.sem_cast (Vint a) tshort tfloat m = Some w ->
  w = Vsingle (Float32.of_int a).
Proof.
  intros a w m H.
  change (Cop.sem_cast (Vint a) tshort tfloat m)
    with (Some (Vsingle (Float32.of_int a))) in H.
  inv H. reflexivity.
Qed.

Lemma sem_cast_int_f32 : forall a w m,
  Cop.sem_cast (Vint a) tint tfloat m = Some w ->
  w = Vsingle (Float32.of_int a).
Proof.
  intros a w m H.
  change (Cop.sem_cast (Vint a) tint tfloat m)
    with (Some (Vsingle (Float32.of_int a))) in H.
  inv H. reflexivity.
Qed.

Lemma sem_neg_s16 : forall a w m,
  Cop.sem_unary_operation Oneg (Vint a) tshort m = Some w ->
  w = Vint (Int.neg a).
Proof.
  intros a w m H.
  change (Cop.sem_unary_operation Oneg (Vint a) tshort m)
    with (Some (Vint (Int.neg a))) in H.
  inv H. reflexivity.
Qed.

(** Stage (S3): `if (y < surf->lowerY || y > surf->upperY) continue;` passes when `y ∈ [lowerY, upperY]`. *)
Lemma exec_fwcfl_s_y_guard_pass :
  forall ge e le m b_s ws y t le' m' out,
    OpSurfaceCollision.cenv_has_sc ge ->
    le ! SC._surf = Some (Vptr b_s Ptrofs.zero) ->
    le ! SC._y = Some (Vsingle y) ->
    wall_surface_in_mem m b_s ws ->
    Float32.cmp Clt y (Float32.of_int (Int.repr (ws_lowerY ws))) = false ->
    Float32.cmp Cgt y (Float32.of_int (Int.repr (ws_upperY ws))) = false ->
    exec_stmt function_entry2 ge e le m fwcfl_s_y_guard t le' m' out ->
    t = E0 /\ m' = m /\ out = Out_normal /\
    (forall id, keep_fwcfl_temps id = true -> le' ! id = le ! id).
Proof.
  intros ge e le m b_s ws y t le' m' out Hc Hsurf Hy Hws Hlo Hhi Hexec.
  destruct Hws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                   _ & _ & Llo & Lhi & _).
  pose proof (OpSurfaceCollision.exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hexec
                (proj1 fwcfl_filter_stages_pure)) as (Hm & Ht & _ & Hkeep).
  cbn [fwcfl_s_y_guard fwcfl_stage fwcfl_body fwcfl_while fwcfl_get_while Swhile
       fn_body SC.f_find_wall_collisions_from_list] in Hexec.
  inv Hexec.
  2:{ lazymatch goal with Hbad : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'43 _) _) _ _ _ _ |- _ =>
        inv Hbad; [| wcp_kill_non_normal];
        lazymatch goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
          inv Hi; lazymatch goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
            destruct bb; [inv Hb; contradiction | wcp_kill_non_normal] end end end. }
  lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'43 _) _) _ _ _ Out_normal |- _ =>
    inv H1; [| wcp_kill_non_normal];
    lazymatch goal with Hs43 : exec_stmt _ _ _ _ _ (Sset SC._t'43 _) _ _ _ _ |- _ =>
      inv Hs43;
      lazymatch goal with Hev : eval_expr _ _ _ _ (Efield _ SC._lowerY _) _ |- _ =>
        pose proof (eval_ptr_struct_field _ _ _ _ _ _ _ tshort Mint16signed _ _ _ _ (wcp_fo_surf_lowerY _ Hc) eq_refl Hsurf Hev) as Hld;
        rewrite Ptrofs.add_zero_l in Hld; rewrite Llo in Hld; wcp_clean_some end end;
    lazymatch goal with Hite : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._t'1 _) _) _ _ _ _ |- _ =>
      inv Hite; wcp_inv_eexpr;
      rewrite PTree.gss in *; rewrite PTree.gso in * by discriminate; rewrite Hy in *; wcp_clean_some;
      cbn [typeof] in *;
      lazymatch goal with Hcmp : Cop.sem_binary_operation _ Olt _ tfloat _ tshort _ = Some _,
                          Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ =>
        destruct (sem_cmp_f32_s16 _ _ Clt _ _ _ _ (or_introl (conj eq_refl eq_refl)) Hcmp) as (? & ? & ? & ? & ->);
        wcp_clean_some; rewrite Hlo in Hbv;
        pose proof (OpSurfaceCollision.bool_val_of_bool_tint _ _ _ Hbv) as Hbb; clear Hbv; try (is_var bb; subst bb) end;
      lazymatch goal with Helse : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'44 _) _) _ _ _ _ |- _ =>
        inv Helse; [| wcp_kill_non_normal];
        lazymatch goal with Hs44 : exec_stmt _ _ _ _ _ (Sset SC._t'44 _) _ _ _ _ |- _ =>
          inv Hs44;
          assert (Hs1 : (PTree.set SC._t'43 (Vint (Int.repr (ws_lowerY ws))) le) ! SC._surf = Some (Vptr b_s Ptrofs.zero))
            by (rewrite PTree.gso by discriminate; exact Hsurf);
          lazymatch goal with Hev : eval_expr _ _ _ _ (Efield _ SC._upperY _) _ |- _ =>
            pose proof (eval_ptr_struct_field _ _ _ _ _ _ _ tshort Mint16signed _ _ _ _ (wcp_fo_surf_upperY _ Hc) eq_refl Hs1 Hev) as Hld;
            rewrite Ptrofs.add_zero_l in Hld; rewrite Lhi in Hld; wcp_clean_some end end;
        lazymatch goal with Hs1 : exec_stmt _ _ _ _ _ (Sset SC._t'1 _) _ _ _ _ |- _ =>
          inv Hs1; wcp_inv_eexpr;
          rewrite PTree.gss in *; repeat (rewrite PTree.gso in * by discriminate); rewrite Hy in *; wcp_clean_some;
          cbn [typeof] in *;
          lazymatch goal with Hcmp : Cop.sem_binary_operation _ Ogt _ tfloat _ tshort _ = Some _,
                              Hca : Cop.sem_cast _ tint tbool _ = Some ?vc |- _ =>
            destruct (sem_cmp_f32_s16 _ _ Cgt _ _ _ _ (or_intror (conj eq_refl eq_refl)) Hcmp) as (? & ? & ? & ? & ->);
            wcp_clean_some; rewrite Hhi in Hca;
            pose proof (OpSurfaceCollision.sem_cast_of_bool_tbool _ _ _ Hca) as Hvc; try (is_var vc; subst vc) end end end end end.
  lazymatch goal with Hite2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'1 _) Scontinue Sskip) _ _ _ _ |- _ =>
    inv Hite2; wcp_inv_eexpr; rewrite PTree.gss in *; wcp_clean_some;
    cbn [typeof] in *;
    lazymatch goal with Hbv : Cop.bool_val _ tint _ = Some ?bb |- _ =>
      try change Vfalse with (Val.of_bool false) in Hbv;
      try change (Vint Int.zero) with (Val.of_bool false) in Hbv;
      pose proof (OpSurfaceCollision.bool_val_of_bool_tint _ _ _ Hbv) as Hbb2; clear Hbv; try (is_var bb; subst bb) end;
    lazymatch goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end.
  repeat split; assumption.
Qed.

(** Stage (S5): `if (offset < -radius || offset > radius) continue;`
    - Always produces `Out_continue` (skip) OR `Out_normal` with `offset ∈ [-radius, +radius]`;
    - When `offset ∈ [-radius, +radius]`, forces `Out_normal`! *)
Lemma exec_fwcfl_s_off_guard :
  forall ge e le m off rad t le' m' out,
    le ! SC._offset = Some (Vsingle off) ->
    le ! SC._radius = Some (Vsingle rad) ->
    exec_stmt function_entry2 ge e le m fwcfl_s_off_guard t le' m' out ->
    t = E0 /\ m' = m /\
    (forall id, keep_fwcfl_temps id = true -> le' ! id = le ! id) /\
    ((out = Out_continue) \/
     (out = Out_normal /\
      Float32.cmp Clt off (Float32.neg rad) = false /\
      Float32.cmp Cgt off rad = false)) /\
    (Float32.cmp Clt off (Float32.neg rad) = false ->
     Float32.cmp Cgt off rad = false ->
     out = Out_normal).
Proof.
  intros ge e le m off rad t le' m' out Hoff Hrad Hexec.
  pose proof (OpSurfaceCollision.exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hexec
                (proj1 (proj2 fwcfl_filter_stages_pure))) as (Hm & Ht & _ & Hkeep).
  cbn [fwcfl_s_off_guard fwcfl_stage fwcfl_body fwcfl_while fwcfl_get_while Swhile
       fn_body SC.f_find_wall_collisions_from_list] in Hexec.
  inv Hexec.
  2:{ lazymatch goal with Hbad : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._t'2 _) _) _ _ _ _ |- _ =>
        inv Hbad; lazymatch goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
          destruct bb; inv Hb; contradiction end end. }
  lazymatch goal with Hite1 : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._t'2 _) _) _ _ _ Out_normal |- _ =>
    inv Hite1; wcp_inv_eexpr; rewrite Hoff, Hrad in *; wcp_clean_some; cbn [typeof] in *;
    lazymatch goal with Hneg : Cop.sem_unary_operation Oneg _ tfloat _ = Some _ |- _ =>
      destruct (OpSurfaceCollision.sem_neg_f32 _ _ _ Hneg) as (? & ? & ->); wcp_clean_some end;
    lazymatch goal with Hcmp : Cop.sem_binary_operation _ Olt _ tfloat _ tfloat _ = Some _,
                        Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ =>
      destruct (OpSurfaceCollision.sem_cmp_f32 _ _ Clt _ _ _ _ (or_intror (or_introl (conj eq_refl eq_refl))) Hcmp) as (? & ? & ? & ? & ->);
      wcp_clean_some;
      pose proof (OpSurfaceCollision.bool_val_of_bool_tint _ _ _ Hbv) as Hbb; clear Hbv; try (is_var bb; subst bb) end end.
  destruct (Float32.cmp Clt off (Float32.neg rad)) eqn:Hlt.
  - (* offset < -radius -> t'2 = 1 -> Scontinue *)
    lazymatch goal with Hs2 : exec_stmt _ _ _ _ _ (Sset SC._t'2 _) _ _ _ _ |- _ => inv Hs2 end.
    wcp_inv_eexpr.
    lazymatch goal with Hite2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'2 _) Scontinue Sskip) _ _ _ _ |- _ =>
      inv Hite2; wcp_inv_eexpr; rewrite PTree.gss in *; wcp_clean_some; cbn [typeof] in *;
      lazymatch goal with Hbv : Cop.bool_val _ tint _ = Some ?bb |- _ =>
        try change Vtrue with (Val.of_bool true) in Hbv;
        try change (Vint (Int.repr 1)) with (Val.of_bool true) in Hbv;
        pose proof (OpSurfaceCollision.bool_val_of_bool_tint _ _ _ Hbv) as Hbb2; clear Hbv; try (is_var bb; subst bb) end;
      lazymatch goal with Hc0 : exec_stmt _ _ _ _ _ Scontinue _ _ _ _ |- _ => inv Hc0 end end.
    repeat split; try assumption; [left; reflexivity | intros Hbad _; discriminate].
  - (* offset >= -radius -> t'2 = (offset > radius) *)
    lazymatch goal with Hs2 : exec_stmt _ _ _ _ _ (Sset SC._t'2 _) _ _ _ _ |- _ => inv Hs2 end.
    wcp_inv_eexpr. rewrite Hoff, Hrad in *; wcp_clean_some; cbn [typeof] in *.
    lazymatch goal with Hcmp : Cop.sem_binary_operation _ Ogt _ tfloat _ tfloat _ = Some _,
                        Hca : Cop.sem_cast _ tint tbool _ = Some ?vc |- _ =>
      destruct (OpSurfaceCollision.sem_cmp_f32 _ _ Cgt _ _ _ _ (or_intror (or_intror (conj eq_refl eq_refl))) Hcmp) as (? & ? & ? & ? & ->);
      wcp_clean_some;
      pose proof (OpSurfaceCollision.sem_cast_of_bool_tbool _ _ _ Hca) as Hvc; try (is_var vc; subst vc) end.
    destruct (Float32.cmp Cgt off rad) eqn:Hgt.
    + lazymatch goal with Hite2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'2 _) Scontinue Sskip) _ _ _ _ |- _ =>
        inv Hite2; wcp_inv_eexpr; rewrite PTree.gss in *; wcp_clean_some; cbn [typeof] in *;
        lazymatch goal with Hbv : Cop.bool_val _ tint _ = Some ?bb |- _ =>
          try change Vtrue with (Val.of_bool true) in Hbv;
          try change (Vint Int.one) with (Val.of_bool true) in Hbv;
          pose proof (OpSurfaceCollision.bool_val_of_bool_tint _ _ _ Hbv) as Hbb2; clear Hbv; try (is_var bb; subst bb) end;
        lazymatch goal with Hc0 : exec_stmt _ _ _ _ _ Scontinue _ _ _ _ |- _ => inv Hc0 end end.
      repeat split; try assumption; [left; reflexivity | intros _ Hbad; discriminate].
    + lazymatch goal with Hite2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'2 _) Scontinue Sskip) _ _ _ _ |- _ =>
        inv Hite2; wcp_inv_eexpr; rewrite PTree.gss in *; wcp_clean_some; cbn [typeof] in *;
        lazymatch goal with Hbv : Cop.bool_val _ tint _ = Some ?bb |- _ =>
          try change Vfalse with (Val.of_bool false) in Hbv;
      try change (Vint Int.zero) with (Val.of_bool false) in Hbv;
          pose proof (OpSurfaceCollision.bool_val_of_bool_tint _ _ _ Hbv) as Hbb2; clear Hbv; try (is_var bb; subst bb) end;
        lazymatch goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end.
      split; [reflexivity |]. split; [reflexivity |]. split; [exact Hkeep |].
      split; [right; repeat split; reflexivity | intros _ _; reflexivity].
Qed.

(** Helper: sequential execution of the 3 edge guards when all 3 pass. *)
Lemma exec_wall_3_edge_guards_pass :
  forall ge e le m op cmp wp_expr y1 y2 y3 w1 w2 w3 yp wp t le' m' out,
    (op = Ogt /\ cmp = Cgt \/ op = Olt /\ cmp = Clt) ->
    le ! SC._y1 = Some (Vsingle y1) ->
    le ! SC._y2 = Some (Vsingle y2) ->
    le ! SC._y3 = Some (Vsingle y3) ->
    le ! SC._w1 = Some (Vsingle w1) ->
    le ! SC._w2 = Some (Vsingle w2) ->
    le ! SC._w3 = Some (Vsingle w3) ->
    le ! SC._y  = Some (Vsingle yp) ->
    (forall v, eval_expr ge e le m wp_expr v -> v = Vsingle wp) ->
    typeof wp_expr = tfloat ->
    Float32.cmp cmp (f32_wall_edge_cross y1 y2 w1 w2 yp wp) WCP_F32_ZERO = false ->
    Float32.cmp cmp (f32_wall_edge_cross y2 y3 w2 w3 yp wp) WCP_F32_ZERO = false ->
    Float32.cmp cmp (f32_wall_edge_cross y3 y1 w3 w1 yp wp) WCP_F32_ZERO = false ->
    exec_stmt function_entry2 ge e le m
      (Ssequence
        (Sifthenelse (Ebinop op (Ebinop Osub (Ebinop Omul (Ebinop Osub (Etempvar SC._y1 tfloat) (Etempvar SC._y tfloat) tfloat) (Ebinop Osub (Etempvar SC._w2 tfloat) (Etempvar SC._w1 tfloat) tfloat) tfloat) (Ebinop Omul (Ebinop Osub (Etempvar SC._w1 tfloat) wp_expr tfloat) (Ebinop Osub (Etempvar SC._y2 tfloat) (Etempvar SC._y1 tfloat) tfloat) tfloat) tfloat) (Econst_single WCP_F32_ZERO tfloat) tint) Scontinue Sskip)
        (Ssequence
          (Sifthenelse (Ebinop op (Ebinop Osub (Ebinop Omul (Ebinop Osub (Etempvar SC._y2 tfloat) (Etempvar SC._y tfloat) tfloat) (Ebinop Osub (Etempvar SC._w3 tfloat) (Etempvar SC._w2 tfloat) tfloat) tfloat) (Ebinop Omul (Ebinop Osub (Etempvar SC._w2 tfloat) wp_expr tfloat) (Ebinop Osub (Etempvar SC._y3 tfloat) (Etempvar SC._y2 tfloat) tfloat) tfloat) tfloat) (Econst_single WCP_F32_ZERO tfloat) tint) Scontinue Sskip)
          (Sifthenelse (Ebinop op (Ebinop Osub (Ebinop Omul (Ebinop Osub (Etempvar SC._y3 tfloat) (Etempvar SC._y tfloat) tfloat) (Ebinop Osub (Etempvar SC._w1 tfloat) (Etempvar SC._w3 tfloat) tfloat) tfloat) (Ebinop Omul (Ebinop Osub (Etempvar SC._w3 tfloat) wp_expr tfloat) (Ebinop Osub (Etempvar SC._y1 tfloat) (Etempvar SC._y3 tfloat) tfloat) tfloat) tfloat) (Econst_single WCP_F32_ZERO tfloat) tint) Scontinue Sskip)))
      t le' m' out ->
    t = E0 /\ le' = le /\ m' = m /\ out = Out_normal.
Proof.
  intros ge e le m op cmp wp_expr y1 y2 y3 w1 w2 w3 yp wp t le' m' out
         Hop Hy1 Hy2 Hy3 Hw1 Hw2 Hw3 Hyp Hwp Hty Hf1 Hf2 Hf3 Hexec.
  inv Hexec.
  2:{ lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
        destruct (exec_wall_edge_guard_pass _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    Hop Hy1 Hy2 Hw1 Hw2 Hyp Hwp Hty Hf1 Hs) as (_ & _ & _ & Ho); subst; contradiction end. }
  lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ Out_normal |- _ =>
    destruct (exec_wall_edge_guard_pass _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                Hop Hy1 Hy2 Hw1 Hw2 Hyp Hwp Hty Hf1 Hs) as (-> & -> & -> & _) end.
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hsq end.
  2:{ lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ ?o |- _ =>
        match o with Out_normal => fail | _ =>
          destruct (exec_wall_edge_guard_pass _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                      Hop Hy2 Hy3 Hw2 Hw3 Hyp Hwp Hty Hf2 Hs) as (_ & _ & _ & Ho); subst; contradiction end end. }
  lazymatch goal with Hs1 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ Out_normal,
                      Hs2 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ out |- _ =>
    destruct (exec_wall_edge_guard_pass _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                Hop Hy2 Hy3 Hw2 Hw3 Hyp Hwp Hty Hf2 Hs1) as (-> & -> & -> & _);
    destruct (exec_wall_edge_guard_pass _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                Hop Hy3 Hy1 Hw3 Hw1 Hyp Hwp Hty Hf3 Hs2) as (-> & -> & -> & ->) end.
  repeat split; reflexivity.
Qed.

(** Stage (S8): Exact ClightBigstep proof that `wall_proj_passes_f32 ws x y z`
    forces the projection test (`SURFACE_FLAG_X_PROJECTION` and Z-projection)
    to fall through (`Out_normal`, `m' = m`, `t = E0`)! *)
Lemma exec_fwcfl_s_proj_pass :
  forall ge e le m b_s ws x y z t le' m' out,
    OpSurfaceCollision.cenv_has_sc ge ->
    le ! SC._surf = Some (Vptr b_s Ptrofs.zero) ->
    le ! SC._px = Some (Vsingle x) ->
    le ! SC._y  = Some (Vsingle y) ->
    le ! SC._pz = Some (Vsingle z) ->
    wall_surface_in_mem m b_s ws ->
    wall_proj_passes_f32 ws x y z ->
    exec_stmt function_entry2 ge e le m fwcfl_s_proj t le' m' out ->
    t = E0 /\ m' = m /\ out = Out_normal /\
    (forall id, keep_fwcfl_temps id = true -> le' ! id = le ! id).
Proof.
  intros ge e le m b_s ws x y z t le' m' out Hc Hsurf Hpx Hy Hpz Hws Hproj Hexec.
  assert (Hfp_proj : OpSurfaceCollision.stmt_filter_prefix keep_fwcfl_temps fwcfl_s_proj = true)
    by (vm_compute; reflexivity).
  pose proof (OpSurfaceCollision.exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hexec Hfp_proj)
    as (Hm & Ht & _ & Hkeep).
  destruct Hws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                   _ & Lfl & _ & _ & Lv1x & Lv1y & Lv1z & Lv2x & Lv2y & Lv2z & Lv3x & Lv3y & Lv3z &
                   Lnx & _ & Lnz & _).
  cbn [fwcfl_s_proj fwcfl_stage fwcfl_body fwcfl_while fwcfl_get_while Swhile
       fn_body SC.f_find_wall_collisions_from_list] in Hexec.
  inv Hexec; [| wcp_kill_non_normal].
  lazymatch goal with Hs24 : exec_stmt _ _ _ _ _ (Sset SC._t'24 _) _ _ _ _ |- _ =>
    inv Hs24;
    lazymatch goal with Hev : eval_expr _ _ _ _ (Efield _ SC._flags _) _ |- _ =>
      pose proof (eval_ptr_struct_field _ _ _ _ _ _ _ tschar Mint8signed _ _ _ _ (wcp_fo_surf_flags _ Hc) eq_refl Hsurf Hev) as Hld;
      rewrite Ptrofs.add_zero_l in Hld; rewrite Lfl in Hld; wcp_clean_some end end.
  lazymatch goal with Hite : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oand _ _ _) _ _) _ _ _ _ |- _ =>
    inv Hite end.
  wcp_inv_eexpr. rewrite PTree.gss in *. wcp_clean_some.
  cbn [typeof] in *.
  lazymatch goal with Hshl : Cop.sem_binary_operation _ Oshl _ _ _ _ ?mm = Some _ |- _ =>
    change (Cop.sem_binary_operation ge Oshl (Vint (Int.repr 1)) tint (Vint (Int.repr 3)) tint mm)
      with (Some (Vint (Int.shl (Int.repr 1) (Int.repr 3)))) in Hshl; inv Hshl end.
  lazymatch goal with Hand : Cop.sem_binary_operation _ Oand _ _ _ _ _ = Some _,
                      Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ =>
    pose proof (sem_and_s8_shl13 _ _ _ _ Hand) as ->;
    cbn [Cop.bool_val Cop.classify_bool tint] in Hbv; inv Hbv end.
  unfold wall_proj_passes_f32 in Hproj.
  destruct (negb (Int.eq (Int.and (Int.repr (ws_flags ws)) (Int.repr 8)) Int.zero)) eqn:Hxproj;
    try match goal with Hbr : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => cbv iota in Hbr end.
  - (* Branch 1: SURFACE_FLAG_X_PROJECTION set *)
    Ltac step_vtx_neg Hc Hsurf Hfo voff idx Lfield :=
      lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ _) (Sset _ _)) _) _ _ _ _ |- _ =>
        inv Hsq; [| wcp_kill_non_normal];
        lazymatch goal with Hsq2 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sset _ _)) _ _ _ Out_normal |- _ =>
          inv Hsq2; [| wcp_kill_non_normal];
          lazymatch goal with HsA : exec_stmt _ _ _ _ _ (Sset _ (Ederef _ _)) _ _ _ _ |- _ =>
            inv HsA;
            lazymatch goal with Hev : eval_expr _ _ ?leA _ (Ederef _ _) _ |- _ =>
              pose proof (eval_surf_vtx_short _ _ leA _ _ _ voff idx _ _ (Hfo _ Hc)
                            ltac:(repeat (rewrite PTree.gso by discriminate); exact Hsurf)
                            ltac:(lia) ltac:(lia) Lfield Hev) as -> end end;
          lazymatch goal with HsB : exec_stmt _ _ _ _ _ (Sset _ (Ecast (Eunop Oneg _ _) tfloat)) _ _ _ _ |- _ =>
            inv HsB; wcp_inv_eexpr; rewrite PTree.gss in *; wcp_clean_some; cbn [typeof] in *;
            lazymatch goal with Hn : Cop.sem_unary_operation Oneg _ tshort _ = Some _ |- _ =>
              pose proof (sem_neg_s16 _ _ _ Hn) as -> end;
            lazymatch goal with Hca : Cop.sem_cast _ tint tfloat _ = Some _ |- _ =>
              pose proof (sem_cast_int_f32 _ _ _ Hca) as -> end end end end.
    Ltac step_vtx_pos Hc Hsurf Hfo voff idx Lfield :=
      lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ _) (Sset _ _)) _) _ _ _ _ |- _ =>
        inv Hsq; [| wcp_kill_non_normal];
        lazymatch goal with Hsq2 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sset _ _)) _ _ _ Out_normal |- _ =>
          inv Hsq2; [| wcp_kill_non_normal];
          lazymatch goal with HsA : exec_stmt _ _ _ _ _ (Sset _ (Ederef _ _)) _ _ _ _ |- _ =>
            inv HsA;
            lazymatch goal with Hev : eval_expr _ _ ?leA _ (Ederef _ _) _ |- _ =>
              pose proof (eval_surf_vtx_short _ _ leA _ _ _ voff idx _ _ (Hfo _ Hc)
                            ltac:(repeat (rewrite PTree.gso by discriminate); exact Hsurf)
                            ltac:(lia) ltac:(lia) Lfield Hev) as -> end end;
          lazymatch goal with HsB : exec_stmt _ _ _ _ _ (Sset _ (Ecast _ tfloat)) _ _ _ _ |- _ =>
            inv HsB; wcp_inv_eexpr; rewrite PTree.gss in *; wcp_clean_some; cbn [typeof] in *;
            lazymatch goal with Hca : Cop.sem_cast _ tshort tfloat _ = Some _ |- _ =>
              pose proof (sem_cast_s16_f32 _ _ _ Hca) as -> end end end end.
    step_vtx_neg Hc Hsurf wcp_fo_surf_v1 10 2 Lv1z.
    step_vtx_neg Hc Hsurf wcp_fo_surf_v2 16 2 Lv2z.
    step_vtx_neg Hc Hsurf wcp_fo_surf_v3 22 2 Lv3z.
    step_vtx_pos Hc Hsurf wcp_fo_surf_v1 10 1 Lv1y.
    step_vtx_pos Hc Hsurf wcp_fo_surf_v2 16 1 Lv2y.
    step_vtx_pos Hc Hsurf wcp_fo_surf_v3 22 1 Lv3y.
    lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'32 _) _) _ _ _ _ |- _ =>
      inv Hsq; [| wcp_kill_non_normal] end.
    lazymatch goal with Hs32 : exec_stmt _ _ _ _ _ (Sset SC._t'32 _) _ _ _ _ |- _ =>
      inv Hs32;
      lazymatch goal with Hev : eval_expr _ _ ?leN _ (Efield _ SC._x _) _ |- _ =>
        destruct (OpSurfaceCollision.eval_surf_normal_comp _ _ leN _ _ _ _ _ Hc
                    (OpSurfaceCollision.fo_vec3f_x _ Hc)
                    ltac:(repeat (rewrite PTree.gso by discriminate); exact Hsurf) Hev) as (? & ? & Hptr & Hldx);
        injection Hptr as <- <-; rewrite Ptrofs.add_zero_l in Hldx; change (28 + 0) with 28 in Hldx; rewrite Lnx in Hldx; wcp_clean_some end end.
    lazymatch goal with Hite2 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Ogt (Etempvar SC._t'32 _) _ _) _ _) _ _ _ _ |- _ =>
      inv Hite2 end.
    wcp_inv_eexpr. rewrite PTree.gss in *. wcp_clean_some. cbn [typeof] in *.
    lazymatch goal with Hcmp : Cop.sem_binary_operation _ Ogt _ tfloat _ tfloat _ = Some _,
                        Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ =>
      destruct (OpSurfaceCollision.sem_cmp_f32 _ _ Cgt _ _ _ _ (or_intror (or_intror (conj eq_refl eq_refl))) Hcmp) as (? & ? & ? & ? & ->);
      wcp_clean_some;
      pose proof (OpSurfaceCollision.bool_val_of_bool_tint _ _ _ Hbv) as Hbb; try (is_var bb; subst bb) end.
    assert (Hwp_ev : forall leX mm v, leX ! SC._pz = Some (Vsingle z) ->
              eval_expr ge e leX mm (Eunop Oneg (Etempvar SC._pz tfloat) tfloat) v ->
              v = Vsingle (Float32.neg z)).
    { intros leX mm v HpzX Hev. wcp_inv_eexpr. rewrite HpzX in *. wcp_clean_some. cbn [typeof] in *.
      lazymatch goal with Hn : Cop.sem_unary_operation Oneg _ tfloat _ = Some _ |- _ =>
        destruct (OpSurfaceCollision.sem_neg_f32 _ _ _ Hn) as (? & ? & ->); wcp_clean_some; reflexivity end. }
    unfold WCP_F32_ZERO in Hproj.
    destruct (Float32.cmp Cgt (ws_nx ws) (Float32.of_bits (Int.repr 0))) eqn:Hnx0;
      try match goal with Hbr : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => cbv iota in Hbr end;
      fold WCP_F32_ZERO in Hproj;
      destruct Hproj as (Hp1 & Hp2 & Hp3);
      [ lazymatch goal with H3e : exec_stmt _ _ _ ?leE ?mE _ _ _ _ _ |- _ =>
          destruct (exec_wall_3_edge_guards_pass ge e leE mE Ogt Cgt (Eunop Oneg (Etempvar SC._pz tfloat) tfloat)
                      _ _ _ _ _ _ y (Float32.neg z) _ _ _ _ (or_introl (conj eq_refl eq_refl))
                      ltac:(repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate); reflexivity)
                      ltac:(repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate); reflexivity)
                      ltac:(repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate); reflexivity)
                      ltac:(repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate); reflexivity)
                      ltac:(repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate); reflexivity)
                      ltac:(repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate); reflexivity)
                      ltac:(repeat (rewrite PTree.gso by discriminate); exact Hy)
                      (fun v Hv => Hwp_ev leE mE v ltac:(repeat (rewrite PTree.gso by discriminate); exact Hpz) Hv)
                      eq_refl Hp1 Hp2 Hp3 H3e) as (_ & _ & _ & ->) end
      | lazymatch goal with H3e : exec_stmt _ _ _ ?leE ?mE _ _ _ _ _ |- _ =>
          destruct (exec_wall_3_edge_guards_pass ge e leE mE Olt Clt (Eunop Oneg (Etempvar SC._pz tfloat) tfloat)
                      _ _ _ _ _ _ y (Float32.neg z) _ _ _ _ (or_intror (conj eq_refl eq_refl))
                      ltac:(repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate); reflexivity)
                      ltac:(repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate); reflexivity)
                      ltac:(repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate); reflexivity)
                      ltac:(repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate); reflexivity)
                      ltac:(repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate); reflexivity)
                      ltac:(repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate); reflexivity)
                      ltac:(repeat (rewrite PTree.gso by discriminate); exact Hy)
                      (fun v Hv => Hwp_ev leE mE v ltac:(repeat (rewrite PTree.gso by discriminate); exact Hpz) Hv)
                      eq_refl Hp1 Hp2 Hp3 H3e) as (_ & _ & _ & ->) end ];
      repeat split; assumption.
  - (* Branch 2: Z-projection *)
    step_vtx_pos Hc Hsurf wcp_fo_surf_v1 10 0 Lv1x.
    step_vtx_pos Hc Hsurf wcp_fo_surf_v2 16 0 Lv2x.
    step_vtx_pos Hc Hsurf wcp_fo_surf_v3 22 0 Lv3x.
    step_vtx_pos Hc Hsurf wcp_fo_surf_v1 10 1 Lv1y.
    step_vtx_pos Hc Hsurf wcp_fo_surf_v2 16 1 Lv2y.
    step_vtx_pos Hc Hsurf wcp_fo_surf_v3 22 1 Lv3y.
    lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'25 _) _) _ _ _ _ |- _ =>
      inv Hsq; [| wcp_kill_non_normal] end.
    lazymatch goal with Hs25 : exec_stmt _ _ _ _ _ (Sset SC._t'25 _) _ _ _ _ |- _ =>
      inv Hs25;
      lazymatch goal with Hev : eval_expr _ _ ?leN _ (Efield _ SC._z _) _ |- _ =>
        destruct (OpSurfaceCollision.eval_surf_normal_comp _ _ leN _ _ _ _ _ Hc
                    (OpSurfaceCollision.fo_vec3f_z _ Hc)
                    ltac:(repeat (rewrite PTree.gso by discriminate); exact Hsurf) Hev) as (? & ? & Hptr & Hldz);
        injection Hptr as <- <-; rewrite Ptrofs.add_zero_l in Hldz; change (28 + 8) with 36 in Hldz; rewrite Lnz in Hldz; wcp_clean_some end end.
    lazymatch goal with Hite2 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Ogt (Etempvar SC._t'25 _) _ _) _ _) _ _ _ _ |- _ =>
      inv Hite2 end.
    wcp_inv_eexpr. rewrite PTree.gss in *. wcp_clean_some. cbn [typeof] in *.
    lazymatch goal with Hcmp : Cop.sem_binary_operation _ Ogt _ tfloat _ tfloat _ = Some _,
                        Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ =>
      destruct (OpSurfaceCollision.sem_cmp_f32 _ _ Cgt _ _ _ _ (or_intror (or_intror (conj eq_refl eq_refl))) Hcmp) as (? & ? & ? & ? & ->);
      wcp_clean_some;
      pose proof (OpSurfaceCollision.bool_val_of_bool_tint _ _ _ Hbv) as Hbb; try (is_var bb; subst bb) end.
    assert (Hwp_ev : forall leX mm v, leX ! SC._px = Some (Vsingle x) ->
              eval_expr ge e leX mm (Etempvar SC._px tfloat) v ->
              v = Vsingle x).
    { intros leX mm v HpxX Hev. wcp_inv_eexpr. rewrite HpxX in *. wcp_clean_some. reflexivity. }
    unfold WCP_F32_ZERO in Hproj.
    destruct (Float32.cmp Cgt (ws_nz ws) (Float32.of_bits (Int.repr 0))) eqn:Hnz0;
      try match goal with Hbr : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => cbv iota in Hbr end;
      fold WCP_F32_ZERO in Hproj;
      destruct Hproj as (Hp1 & Hp2 & Hp3);
      [ lazymatch goal with H3e : exec_stmt _ _ _ ?leE ?mE _ _ _ _ _ |- _ =>
          destruct (exec_wall_3_edge_guards_pass ge e leE mE Ogt Cgt (Etempvar SC._px tfloat)
                      _ _ _ _ _ _ y x _ _ _ _ (or_introl (conj eq_refl eq_refl))
                      ltac:(repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate); reflexivity)
                      ltac:(repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate); reflexivity)
                      ltac:(repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate); reflexivity)
                      ltac:(repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate); reflexivity)
                      ltac:(repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate); reflexivity)
                      ltac:(repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate); reflexivity)
                      ltac:(repeat (rewrite PTree.gso by discriminate); exact Hy)
                      (fun v Hv => Hwp_ev leE mE v ltac:(repeat (rewrite PTree.gso by discriminate); exact Hpx) Hv)
                      eq_refl Hp1 Hp2 Hp3 H3e) as (_ & _ & _ & ->) end
      | lazymatch goal with H3e : exec_stmt _ _ _ ?leE ?mE _ _ _ _ _ |- _ =>
          destruct (exec_wall_3_edge_guards_pass ge e leE mE Olt Clt (Etempvar SC._px tfloat)
                      _ _ _ _ _ _ y x _ _ _ _ (or_intror (conj eq_refl eq_refl))
                      ltac:(repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate); reflexivity)
                      ltac:(repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate); reflexivity)
                      ltac:(repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate); reflexivity)
                      ltac:(repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate); reflexivity)
                      ltac:(repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate); reflexivity)
                      ltac:(repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate); reflexivity)
                      ltac:(repeat (rewrite PTree.gso by discriminate); exact Hy)
                      (fun v Hv => Hwp_ev leE mE v ltac:(repeat (rewrite PTree.gso by discriminate); exact Hpx) Hv)
                      eq_refl Hp1 Hp2 Hp3 H3e) as (_ & _ & _ & ->) end ];
      repeat split; assumption.
Qed.

(** Stage (S9): Camera & surface-type guard passes when
    `gCheckingSurfaceCollisionsForCamera = 0`, `ws_type <> 114`, `ws_type <> 123`. *)
Lemma exec_fwcfl_s_cam_type_pass :
  forall ge le m b_cam b_s ws t le' m' out,
    OpSurfaceCollision.cenv_has_sc ge ->
    Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
    Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
    le ! SC._surf = Some (Vptr b_s Ptrofs.zero) ->
    wall_surface_in_mem m b_s ws ->
    ws_type ws <> WCP_SURFACE_CAMERA_BOUNDARY ->
    ws_type ws <> WCP_SURFACE_VANISH_CAP_WALLS ->
    exec_stmt function_entry2 ge empty_env le m fwcfl_s_cam_type t le' m' out ->
    t = E0 /\ m' = m /\ out = Out_normal /\
    (forall id, keep_fwcfl_temps id = true -> le' ! id = le ! id).
Proof.
  intros ge le m b_cam b_s ws t le' m' out Hc Hsym Hcam Hsurf Hws Hncam Hnvan Hexec.
  assert (Hfp_cam : OpSurfaceCollision.stmt_filter_prefix keep_fwcfl_temps fwcfl_s_cam_type = true)
    by (vm_compute; reflexivity).
  pose proof (OpSurfaceCollision.exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hexec Hfp_cam)
    as (Hm & Ht & _ & Hkeep).
  destruct Hws as (Hty_rng & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Lty & _).
  cbn [fwcfl_s_cam_type fwcfl_stage fwcfl_body fwcfl_while fwcfl_get_while Swhile
       fn_body SC.f_find_wall_collisions_from_list] in Hexec.
  inv Hexec; [| wcp_kill_non_normal].
  lazymatch goal with Hs12 : exec_stmt _ _ _ _ _ (Sset SC._t'12 _) _ _ _ _ |- _ =>
    inv Hs12;
    lazymatch goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
      inv Hev; lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
        inv Hlv; [rewrite PTree.gempty in *; discriminate |];
        rewrite Hsym in *; wcp_clean_some end;
      cbn [typeof] in *;
      lazymatch goal with Hdv : deref_loc tshort _ _ _ _ _ |- _ =>
        inv Hdv; try discriminate; cbn [access_mode tshort] in *;
        lazymatch goal with Hch : By_value Mint16signed = By_value _ |- _ => inv Hch end end;
      rewrite Hcam in *; wcp_clean_some end end.
  lazymatch goal with Hite : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'12 _) _ _) _ _ _ _ |- _ =>
    inv Hite end.
  wcp_inv_eexpr. rewrite PTree.gss in *. wcp_clean_some. cbn [typeof] in *.
  lazymatch goal with Hbv : Cop.bool_val (Vint Int.zero) tshort ?mm = Some ?bb |- _ =>
    change (Cop.bool_val (Vint Int.zero) tshort mm) with (Some false) in Hbv; inv Hbv end.
  (* else branch: check type == 114 and type == 123 *)
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SC._t'22 _) _) _) _ _ _ _ |- _ =>
    inv Hsq end.
  2:{ lazymatch goal with Hbad : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'22 _) _) _ _ _ _ |- _ =>
        inv Hbad; [| wcp_kill_non_normal];
        lazymatch goal with Hs22 : exec_stmt _ _ _ _ _ (Sset SC._t'22 _) _ _ _ _ |- _ =>
          inv Hs22;
          assert (Hs1 : (PTree.set SC._t'12 (Vint Int.zero) le) ! SC._surf = Some (Vptr b_s Ptrofs.zero))
            by (rewrite PTree.gso by discriminate; exact Hsurf);
          lazymatch goal with Hev : eval_expr _ _ _ _ (Efield _ SC._type _) _ |- _ =>
            pose proof (eval_ptr_struct_field _ _ _ _ _ _ _ tshort Mint16signed _ _ _ _ (wcp_fo_surf_type _ Hc) eq_refl Hs1 Hev) as Hld;
            rewrite Ptrofs.add_zero_l in Hld; rewrite Lty in Hld; wcp_clean_some end end;
        lazymatch goal with Hi2 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oeq _ _ _) Scontinue Sskip) _ _ _ _ |- _ =>
          inv Hi2; wcp_inv_eexpr; rewrite PTree.gss in *; wcp_clean_some; cbn [typeof] in *;
          lazymatch goal with Hcmp : Cop.sem_binary_operation _ Oeq _ tshort _ tint _ = Some _,
                              Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ =>
            pose proof (sem_eq_s16_int _ _ _ _ _ Hcmp) as ->;
            pose proof (OpSurfaceCollision.bool_val_of_bool_tint _ _ _ Hbv) as Hbb;
            replace (Int.eq (Int.repr (ws_type ws)) (Int.repr 114)) with false in Hbb
              by (symmetry; unfold Int.eq; rewrite !Int.unsigned_repr_eq;
                  unfold WCP_SURFACE_CAMERA_BOUNDARY in Hncam;
                  change Int.modulus with 4294967296;
                  destruct (Z_le_gt_dec 0 (ws_type ws));
                  [rewrite !Z.mod_small by lia; destruct (zeq _ _); [lia | reflexivity]
                  | replace (ws_type ws mod 4294967296) with (ws_type ws + 4294967296)
                      by (apply (Z.mod_unique _ 4294967296 (-1) (ws_type ws + 4294967296)); lia);
                    rewrite Z.mod_small by lia; destruct (zeq _ _); [lia | reflexivity]]);
            subst bb end;
          lazymatch goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; contradiction end end end. }
  lazymatch goal with H114 : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'22 _) _) _ _ _ Out_normal |- _ =>
    inv H114; [| wcp_kill_non_normal];
    lazymatch goal with Hs22 : exec_stmt _ _ _ _ _ (Sset SC._t'22 _) _ _ _ _ |- _ =>
      inv Hs22;
      assert (Hs1 : (PTree.set SC._t'12 (Vint Int.zero) le) ! SC._surf = Some (Vptr b_s Ptrofs.zero))
        by (rewrite PTree.gso by discriminate; exact Hsurf);
      lazymatch goal with Hev : eval_expr _ _ _ _ (Efield _ SC._type _) _ |- _ =>
        pose proof (eval_ptr_struct_field _ _ _ _ _ _ _ tshort Mint16signed _ _ _ _ (wcp_fo_surf_type _ Hc) eq_refl Hs1 Hev) as Hld;
        rewrite Ptrofs.add_zero_l in Hld; rewrite Lty in Hld; wcp_clean_some end end;
    lazymatch goal with Hi2 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oeq _ _ _) Scontinue Sskip) _ _ _ _ |- _ =>
      inv Hi2; wcp_inv_eexpr; rewrite PTree.gss in *; wcp_clean_some; cbn [typeof] in *;
      lazymatch goal with Hcmp : Cop.sem_binary_operation _ Oeq _ tshort _ tint _ = Some _,
                          Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ =>
        pose proof (sem_eq_s16_int _ _ _ _ _ Hcmp) as ->;
        pose proof (OpSurfaceCollision.bool_val_of_bool_tint _ _ _ Hbv) as Hbb;
        replace (Int.eq (Int.repr (ws_type ws)) (Int.repr 114)) with false in Hbb
          by (symmetry; unfold Int.eq; rewrite !Int.unsigned_repr_eq;
              unfold WCP_SURFACE_CAMERA_BOUNDARY in Hncam;
              change Int.modulus with 4294967296;
              destruct (Z_le_gt_dec 0 (ws_type ws));
              [rewrite !Z.mod_small by lia; destruct (zeq _ _); [lia | reflexivity]
              | replace (ws_type ws mod 4294967296) with (ws_type ws + 4294967296)
                  by (apply (Z.mod_unique _ 4294967296 (-1) (ws_type ws + 4294967296)); lia);
                rewrite Z.mod_small by lia; destruct (zeq _ _); [lia | reflexivity]]);
        subst bb end;
      lazymatch goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end end.
  lazymatch goal with H123 : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'13 _) _) _ _ _ _ |- _ =>
    inv H123; [| wcp_kill_non_normal];
    lazymatch goal with Hs13 : exec_stmt _ _ _ _ _ (Sset SC._t'13 _) _ _ _ _ |- _ =>
      inv Hs13;
      assert (Hs2 : (PTree.set SC._t'22 (Vint (Int.repr (ws_type ws))) (PTree.set SC._t'12 (Vint Int.zero) le)) ! SC._surf = Some (Vptr b_s Ptrofs.zero))
        by (repeat (rewrite PTree.gso by discriminate); exact Hsurf);
      lazymatch goal with Hev : eval_expr _ _ _ _ (Efield _ SC._type _) _ |- _ =>
        pose proof (eval_ptr_struct_field _ _ _ _ _ _ _ tshort Mint16signed _ _ _ _ (wcp_fo_surf_type _ Hc) eq_refl Hs2 Hev) as Hld;
        rewrite Ptrofs.add_zero_l in Hld; rewrite Lty in Hld; wcp_clean_some end end;
    lazymatch goal with Hi3 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oeq _ _ _) _ Sskip) _ _ _ _ |- _ =>
      inv Hi3; wcp_inv_eexpr; rewrite PTree.gss in *; wcp_clean_some; cbn [typeof] in *;
      lazymatch goal with Hcmp : Cop.sem_binary_operation _ Oeq _ tshort _ tint _ = Some _,
                          Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ =>
        pose proof (sem_eq_s16_int _ _ _ _ _ Hcmp) as ->;
        pose proof (OpSurfaceCollision.bool_val_of_bool_tint _ _ _ Hbv) as Hbb;
        replace (Int.eq (Int.repr (ws_type ws)) (Int.repr 123)) with false in Hbb
          by (symmetry; unfold Int.eq; rewrite !Int.unsigned_repr_eq;
              unfold WCP_SURFACE_VANISH_CAP_WALLS in Hnvan;
              change Int.modulus with 4294967296;
              destruct (Z_le_gt_dec 0 (ws_type ws));
              [rewrite !Z.mod_small by lia; destruct (zeq _ _); [lia | reflexivity]
              | replace (ws_type ws mod 4294967296) with (ws_type ws + 4294967296)
                  by (apply (Z.mod_unique _ 4294967296 (-1) (ws_type ws + 4294967296)); lia);
                rewrite Z.mod_small by lia; destruct (zeq _ _); [lia | reflexivity]]);
        subst bb end;
      lazymatch goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end end.
  repeat split; assumption.
Qed.

Lemma wcp_fo_sn_next : forall ge, OpSurfaceCollision.cenv_has_sc ge -> OpSurfaceCollision.fo_ok_sc ge SC._SurfaceNode SC._next 0.
Proof. intros ge H co Hco. exact (proj1 (OpSurfaceCollision.sn_offsets_ge ge co H Hco)). Qed.

Lemma wcp_fo_sn_surface : forall ge, OpSurfaceCollision.cenv_has_sc ge -> OpSurfaceCollision.fo_ok_sc ge SC._SurfaceNode SC._surface 4.
Proof. intros ge H co Hco. exact (proj2 (OpSurfaceCollision.sn_offsets_ge ge co H Hco)). Qed.

(** **SINGLE-ITERATION GENERAL `ClightBigstep` LEMMA (`exec_fwcfl_body_step`)**:
    For ANY wall node `(b_sn -> b_s -> ws -> v_next)` in `fwcfl_body`:
    - Always terminates with `t = E0`, `out = Out_continue \/ out = Out_normal`,
      advancing `surfaceNode` to `v_next`, preserving `(_data, _x, _y, _z, _radius)`,
      preserving `data->y`, and `Mem.unchanged_on (fun b _ => b <> b_cd) m m'`;
    - Either `out = Out_continue /\ m' = m /\ numCols' = numCols` (skipped),
      OR `out = Out_normal` (pushed by `+ ws_nx*(rad - off)`, `+ ws_nz*(rad - off)`
      with `off ∈ [-rad, +rad]`, `numCols' = numCols + 1`, `numWalls` / `walls` updated);
    - AND whenever `wall_surf_hits_f32 ws x y z rad` holds (with `gCheckingSurfaceCollisionsForCamera = 0`),
      **the pushout branch (`out = Out_normal`) is FORCED**! *)
Lemma exec_fwcfl_body_step :
  forall ge le m b_cd o_cd b_sn b_s ws v_next x y z rad dx0 dy0 dz0 nw0 nc t le' m' out,
    OpSurfaceCollision.cenv_has_sc ge ->
    Ptrofs.unsigned o_cd + 40 <= Ptrofs.modulus ->
    b_sn <> b_cd ->
    b_s <> b_cd ->
    le ! SC._surfaceNode = Some (Vptr b_sn Ptrofs.zero) ->
    le ! SC._data = Some (Vptr b_cd o_cd) ->
    le ! SC._x = Some (Vsingle x) ->
    le ! SC._y = Some (Vsingle y) ->
    le ! SC._z = Some (Vsingle z) ->
    le ! SC._radius = Some (Vsingle rad) ->
    le ! SC._numCols = Some (Vint nc) ->
    Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 0)) = Some v_next ->
    Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 4)) = Some (Vptr b_s Ptrofs.zero) ->
    wall_surface_in_mem m b_s ws ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz0) ->
    0 <= nw0 <= 4 ->
    Mem.loadv Mint16signed m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr nw0)) ->
    exec_stmt function_entry2 ge empty_env le m fwcfl_body t le' m' out ->
    let off := f32_wall_offset BinarySingleNaN.mode_NE
                 (ws_nx ws) (ws_ny ws) (ws_nz ws) (ws_oo ws) x y z in
    let dx1 := f32_wall_push_coord BinarySingleNaN.mode_NE dx0 (ws_nx ws) rad off in
    let dz1 := f32_wall_push_coord BinarySingleNaN.mode_NE dz0 (ws_nz ws) rad off in
    let nw1 := if Z_lt_dec nw0 4 then nw0 + 1 else nw0 in
    t = E0 /\
    le' ! SC._surfaceNode = Some v_next /\
    le' ! SC._data = Some (Vptr b_cd o_cd) /\
    le' ! SC._x = Some (Vsingle x) /\
    le' ! SC._y = Some (Vsingle y) /\
    le' ! SC._z = Some (Vsingle z) /\
    le' ! SC._radius = Some (Vsingle rad) /\
    Mem.unchanged_on (fun b _ => b <> b_cd) m m' /\
    ((out = Out_continue /\ m' = m /\ le' ! SC._numCols = Some (Vint nc))
     \/
     (out = Out_normal /\
      Float32.cmp Clt off (Float32.neg rad) = false /\
      Float32.cmp Cgt off rad = false /\
      le' ! SC._numCols = Some (Vint (Int.add nc Int.one)) /\
      Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx1) /\
      Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
      Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz1) /\
      Mem.loadv Mint16signed m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr nw1)) /\
      (0 <= nw0 < 4 ->
        Mem.loadv Mptr m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * nw0)))) = Some (Vptr b_s Ptrofs.zero)) /\
      (forall k, 0 <= k < 4 -> k <> nw0 ->
        Mem.loadv Mptr m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * k)))) =
        Mem.loadv Mptr m  (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * k))))))) /\
    (forall b_cam,
      Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
      Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
      wall_surf_hits_f32 ws x y z rad ->
      out = Out_normal).
Proof.
  intros ge le m b_cd o_cd b_sn b_s ws v_next x y z rad dx0 dy0 dz0 nw0 nc t le' m' out
         Hc Ho Hsn_neq Hs_neq Hsn Hdata Hx Hy Hz Hrad Hnc Lnext Lsurf Hws Ldx Ldy Ldz Hnw Lnw Hexec
         off dx1 dz1 nw1.
  rewrite fwcfl_body_eq_stages in Hexec.
  (* Pop surf = surfaceNode->surface *)
  inv Hexec; [| cbn [fwcfl_s_pop_surf fwcfl_stage fwcfl_body fwcfl_while fwcfl_get_while Swhile fn_body SC.f_find_wall_collisions_from_list] in *; wcp_kill_non_normal].
  lazymatch goal with Hs : exec_stmt _ _ _ _ _ fwcfl_s_pop_surf _ _ _ Out_normal |- _ =>
    cbn [fwcfl_s_pop_surf fwcfl_stage fwcfl_body fwcfl_while fwcfl_get_while Swhile fn_body SC.f_find_wall_collisions_from_list] in Hs;
    inv Hs;
    lazymatch goal with Hev : eval_expr _ _ _ _ (Efield _ SC._surface _) _ |- _ =>
      pose proof (eval_ptr_struct_field _ _ _ _ _ _ _ (tptr (Tstruct SC._Surface noattr)) Mptr _ _ _ _
                    (wcp_fo_sn_surface _ Hc) eq_refl Hsn Hev) as Hld;
      rewrite Ptrofs.add_zero_l in Hld; rewrite Lsurf in Hld; wcp_clean_some end end.
  (* Pop surfaceNode = surfaceNode->next *)
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence fwcfl_s_pop_next _) _ _ _ _ |- _ =>
    inv Hsq; [| cbn [fwcfl_s_pop_next fwcfl_stage fwcfl_body fwcfl_while fwcfl_get_while Swhile fn_body SC.f_find_wall_collisions_from_list] in *; wcp_kill_non_normal] end.
  lazymatch goal with Hs : exec_stmt _ _ _ _ _ fwcfl_s_pop_next _ _ _ Out_normal |- _ =>
    cbn [fwcfl_s_pop_next fwcfl_stage fwcfl_body fwcfl_while fwcfl_get_while Swhile fn_body SC.f_find_wall_collisions_from_list] in Hs;
    inv Hs;
    assert (Hsn1 : (PTree.set SC._surf (Vptr b_s Ptrofs.zero) le) ! SC._surfaceNode = Some (Vptr b_sn Ptrofs.zero))
      by (rewrite PTree.gso by discriminate; exact Hsn);
    lazymatch goal with Hev : eval_expr _ _ _ _ (Efield _ SC._next _) _ |- _ =>
      pose proof (eval_ptr_struct_field _ _ _ _ _ _ _ (tptr (Tstruct SC._SurfaceNode noattr)) Mptr _ _ _ _
                    (wcp_fo_sn_next _ Hc) eq_refl Hsn1 Hev) as Hld;
      rewrite Ptrofs.add_zero_l in Hld; rewrite Lnext in Hld; wcp_clean_some end end.
  set (le2 := PTree.set SC._surfaceNode v_next (PTree.set SC._surf (Vptr b_s Ptrofs.zero) le)) in *.
  assert (Hle2_sn : le2 ! SC._surfaceNode = Some v_next) by (unfold le2; rewrite PTree.gss; reflexivity).
  assert (Hle2_surf : le2 ! SC._surf = Some (Vptr b_s Ptrofs.zero)) by (unfold le2; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity).
  assert (Hle2_data : le2 ! SC._data = Some (Vptr b_cd o_cd)) by (unfold le2; repeat (rewrite PTree.gso by discriminate); exact Hdata).
  assert (Hle2_x : le2 ! SC._x = Some (Vsingle x)) by (unfold le2; repeat (rewrite PTree.gso by discriminate); exact Hx).
  assert (Hle2_y : le2 ! SC._y = Some (Vsingle y)) by (unfold le2; repeat (rewrite PTree.gso by discriminate); exact Hy).
  assert (Hle2_z : le2 ! SC._z = Some (Vsingle z)) by (unfold le2; repeat (rewrite PTree.gso by discriminate); exact Hz).
  assert (Hle2_rad : le2 ! SC._radius = Some (Vsingle rad)) by (unfold le2; repeat (rewrite PTree.gso by discriminate); exact Hrad).
  assert (Hle2_nc : le2 ! SC._numCols = Some (Vint nc)) by (unfold le2; repeat (rewrite PTree.gso by discriminate); exact Hnc).
  (* Stage (S3): y guard *)
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence fwcfl_s_y_guard _) _ _ _ _ |- _ => inv Hsq end.
  2:{ (* S3 exited non-normally -> Out_continue *)
      lazymatch goal with Hyg : exec_stmt _ _ _ _ _ fwcfl_s_y_guard _ _ _ _ |- _ =>
        destruct (OpSurfaceCollision.exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hyg
                    (proj1 fwcfl_filter_stages_pure)) as (-> & -> & [Hbad | ->] & Hk3);
        [contradiction |];
        split; [reflexivity |];
        split; [rewrite Hk3 by reflexivity; exact Hle2_sn |];
        split; [rewrite Hk3 by reflexivity; exact Hle2_data |];
        split; [rewrite Hk3 by reflexivity; exact Hle2_x |];
        split; [rewrite Hk3 by reflexivity; exact Hle2_y |];
        split; [rewrite Hk3 by reflexivity; exact Hle2_z |];
        split; [rewrite Hk3 by reflexivity; exact Hle2_rad |];
        split; [apply Mem.unchanged_on_refl |];
        split; [left; repeat split; rewrite Hk3 by reflexivity; exact Hle2_nc |];
        intros b_cam _ _ (_ & _ & Hlo & Hhi & _);
        destruct (exec_fwcfl_s_y_guard_pass _ _ _ _ _ _ _ _ _ _ _ Hc Hle2_surf Hle2_y Hws Hlo Hhi Hyg)
          as (_ & _ & Hcont & _); discriminate Hcont end. }
  lazymatch goal with Hyg : exec_stmt _ _ _ _ _ fwcfl_s_y_guard _ _ _ Out_normal |- _ =>
    destruct (OpSurfaceCollision.exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hyg
                (proj1 fwcfl_filter_stages_pure)) as (-> & -> & _ & Hk3) end.
  (* Stage (S4): offset *)
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence fwcfl_s_offset _) _ _ _ _ |- _ => inv Hsq end.
  2:{ lazymatch goal with Hof : exec_stmt _ _ _ _ _ fwcfl_s_offset _ _ _ _ |- _ =>
        destruct (exec_fwcfl_s_offset _ _ _ _ _ _ _ _ _ _ _ _ _ Hc
                    ltac:(rewrite Hk3 by reflexivity; exact Hle2_surf)
                    ltac:(rewrite Hk3 by reflexivity; exact Hle2_x)
                    ltac:(rewrite Hk3 by reflexivity; exact Hle2_y)
                    ltac:(rewrite Hk3 by reflexivity; exact Hle2_z) Hws Hof)
          as (_ & _ & Hn & _); subst; contradiction end. }
  lazymatch goal with Hof : exec_stmt _ _ _ _ _ fwcfl_s_offset _ _ _ Out_normal |- _ =>
    destruct (exec_fwcfl_s_offset _ _ _ _ _ _ _ _ _ _ _ _ _ Hc
                ltac:(rewrite Hk3 by reflexivity; exact Hle2_surf)
                ltac:(rewrite Hk3 by reflexivity; exact Hle2_x)
                ltac:(rewrite Hk3 by reflexivity; exact Hle2_y)
                ltac:(rewrite Hk3 by reflexivity; exact Hle2_z) Hws Hof)
      as (-> & -> & _ & Hle4_off & Hk4); fold off in Hle4_off end.
  (* Stage (S5): off_guard *)
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence fwcfl_s_off_guard _) _ _ _ _ |- _ => inv Hsq end.
  2:{ lazymatch goal with Hog : exec_stmt _ _ _ _ _ fwcfl_s_off_guard _ _ _ _ |- _ =>
        destruct (exec_fwcfl_s_off_guard _ _ _ _ _ _ _ _ _ _ Hle4_off
                    ltac:(rewrite Hk4 by (reflexivity || discriminate); rewrite Hk3 by reflexivity; exact Hle2_rad) Hog)
          as (-> & -> & Hk5 & [-> | [Hbad _]] & Hoff_ok); [| contradiction];
        split; [reflexivity |];
        split; [rewrite Hk5, Hk4, Hk3 by (reflexivity || discriminate); exact Hle2_sn |];
        split; [rewrite Hk5, Hk4, Hk3 by (reflexivity || discriminate); exact Hle2_data |];
        split; [rewrite Hk5, Hk4, Hk3 by (reflexivity || discriminate); exact Hle2_x |];
        split; [rewrite Hk5, Hk4, Hk3 by (reflexivity || discriminate); exact Hle2_y |];
        split; [rewrite Hk5, Hk4, Hk3 by (reflexivity || discriminate); exact Hle2_z |];
        split; [rewrite Hk5, Hk4, Hk3 by (reflexivity || discriminate); exact Hle2_rad |];
        split; [apply Mem.unchanged_on_refl |];
        split; [left; repeat split; rewrite Hk5, Hk4, Hk3 by (reflexivity || discriminate); exact Hle2_nc |];
        intros b_cam _ _ (_ & _ & _ & _ & Ho1 & Ho2 & _);
        fold off in Ho1, Ho2; pose proof (Hoff_ok Ho1 Ho2) as Hbad; discriminate Hbad end. }
  lazymatch goal with Hog : exec_stmt _ _ _ _ _ fwcfl_s_off_guard _ _ _ Out_normal |- _ =>
    destruct (exec_fwcfl_s_off_guard _ _ _ _ _ _ _ _ _ _ Hle4_off
                ltac:(rewrite Hk4 by (reflexivity || discriminate); rewrite Hk3 by reflexivity; exact Hle2_rad) Hog)
      as (-> & -> & Hk5 & [Hbad | (_ & Ho_lt & Ho_gt)] & _); [discriminate Hbad |] end.
  (* Stages (S6)-(S9): px; pz; proj; cam_type *)
  (* Note: Hrem is Ssequence px (Ssequence pz (Ssequence proj (Ssequence cam_type push_tail))) *)
  assert (Hfilt_69 : forall le5 m_cur t69 le9 m9 out9,
    wall_surface_in_mem m_cur b_s ws ->
    (forall id, keep_fwcfl_temps id = true -> le5 ! id = (if Pos.eqb id SC._offset then Some (Vsingle off) else le2 ! id)) ->
    exec_stmt function_entry2 ge empty_env le5 m_cur
      (Ssequence fwcfl_s_px (Ssequence fwcfl_s_pz (Ssequence fwcfl_s_proj (Ssequence fwcfl_s_cam_type fwcfl_s_push_tail))))
      t69 le9 m9 out9 ->
    (out9 = Out_continue /\ t69 = E0 /\ m9 = m_cur /\
     (forall id, keep_fwcfl_temps id = true -> le9 ! id = le5 ! id) /\
     (forall b_cam,
       Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
       Mem.loadv Mint16signed m_cur (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
       wall_surf_hits_f32 ws x y z rad -> False))
    \/
    (exists le8,
      (forall id, keep_fwcfl_temps id = true -> le8 ! id = le5 ! id) /\
      exec_stmt function_entry2 ge empty_env le8 m_cur fwcfl_s_push_tail t69 le9 m9 out9)).
  { intros le5 m_cur t69 le9 m9 out9 Hws_c Hle5 H69.
    (* S6: px = x *)
    inv H69; [| cbn [fwcfl_s_px fwcfl_stage fwcfl_body fwcfl_while fwcfl_get_while Swhile fn_body SC.f_find_wall_collisions_from_list] in *; wcp_kill_non_normal].
    lazymatch goal with Hpxs : exec_stmt _ _ _ _ _ fwcfl_s_px _ _ _ Out_normal |- _ =>
      cbn [fwcfl_s_px fwcfl_stage fwcfl_body fwcfl_while fwcfl_get_while Swhile fn_body SC.f_find_wall_collisions_from_list] in Hpxs;
      inv Hpxs; wcp_inv_eexpr; rewrite Hle5 in * by reflexivity;
      change (Pos.eqb SC._x SC._offset) with false in *; rewrite Hle2_x in *; wcp_clean_some end.
    (* S7: pz = z *)
    lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence fwcfl_s_pz _) _ _ _ _ |- _ =>
      inv Hsq; [| cbn [fwcfl_s_pz fwcfl_stage fwcfl_body fwcfl_while fwcfl_get_while Swhile fn_body SC.f_find_wall_collisions_from_list] in *; wcp_kill_non_normal] end.
    lazymatch goal with Hpzs : exec_stmt _ _ _ _ _ fwcfl_s_pz _ _ _ Out_normal |- _ =>
      cbn [fwcfl_s_pz fwcfl_stage fwcfl_body fwcfl_while fwcfl_get_while Swhile fn_body SC.f_find_wall_collisions_from_list] in Hpzs;
      inv Hpzs; wcp_inv_eexpr; rewrite PTree.gso in * by discriminate;
      rewrite Hle5 in * by reflexivity;
      change (Pos.eqb SC._z SC._offset) with false in *; rewrite Hle2_z in *; wcp_clean_some end.
    set (le7 := PTree.set SC._pz (Vsingle z) (PTree.set SC._px (Vsingle x) le5)) in *.
    assert (Hle7_k : forall id, keep_fwcfl_temps id = true -> le7 ! id = le5 ! id).
    { intros id Hk. unfold le7.
      destruct (Pos.eq_dec id SC._pz); [subst; vm_compute in Hk; discriminate |].
      destruct (Pos.eq_dec id SC._px); [subst; vm_compute in Hk; discriminate |].
      repeat (rewrite PTree.gso by assumption). reflexivity. }
    assert (Hfp_proj : OpSurfaceCollision.stmt_filter_prefix keep_fwcfl_temps fwcfl_s_proj = true)
      by (vm_compute; reflexivity).
    assert (Hfp_cam : OpSurfaceCollision.stmt_filter_prefix keep_fwcfl_temps fwcfl_s_cam_type = true)
      by (vm_compute; reflexivity).
    (* S8: proj *)
    lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence fwcfl_s_proj _) _ _ _ _ |- _ => inv Hsq end.
    2:{ lazymatch goal with Hpr : exec_stmt _ _ _ _ _ fwcfl_s_proj _ _ _ _ |- _ =>
          destruct (OpSurfaceCollision.exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hpr Hfp_proj)
            as (-> & -> & [Hbad | ->] & Hkp); [contradiction |];
          left; repeat split; try reflexivity;
          [intros id Hk; rewrite Hkp by exact Hk; exact (Hle7_k id Hk)
          | intros b_cam _ _ (_ & _ & _ & _ & _ & _ & Hproj);
            destruct (exec_fwcfl_s_proj_pass _ _ _ _ _ _ _ _ _ _ _ _ _ Hc
                        ltac:(rewrite Hle7_k, Hle5 by reflexivity; change (Pos.eqb SC._surf SC._offset) with false; exact Hle2_surf)
                        ltac:(unfold le7; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity)
                        ltac:(rewrite Hle7_k, Hle5 by reflexivity; change (Pos.eqb SC._y SC._offset) with false; exact Hle2_y)
                        ltac:(unfold le7; rewrite PTree.gss; reflexivity)
                        Hws_c Hproj Hpr) as (_ & _ & Hbad & _); discriminate Hbad ] end. }
    lazymatch goal with Hpr : exec_stmt _ _ _ _ _ fwcfl_s_proj _ _ _ Out_normal |- _ =>
      destruct (OpSurfaceCollision.exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hpr Hfp_proj)
        as (-> & -> & _ & Hkp) end.
    (* S9: cam_type *)
    lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence fwcfl_s_cam_type _) _ _ _ _ |- _ => inv Hsq end.
    2:{ lazymatch goal with Hct : exec_stmt _ _ _ _ _ fwcfl_s_cam_type _ _ _ _ |- _ =>
          destruct (OpSurfaceCollision.exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hct Hfp_cam)
            as (-> & -> & [Hbad | ->] & Hkc); [contradiction |];
          left; repeat split; try reflexivity;
          [intros id Hk; rewrite Hkc, Hkp by exact Hk; exact (Hle7_k id Hk)
          | intros b_cam Hsym Hcam (Hnt1 & Hnt2 & _);
            destruct (exec_fwcfl_s_cam_type_pass _ _ _ _ _ _ _ _ _ _ Hc Hsym Hcam
                        ltac:(rewrite Hkp, Hle7_k, Hle5 by reflexivity; change (Pos.eqb SC._surf SC._offset) with false; exact Hle2_surf)
                        Hws_c Hnt1 Hnt2 Hct) as (_ & _ & Hbad & _); discriminate Hbad ] end. }
    lazymatch goal with Hct : exec_stmt _ _ _ _ _ fwcfl_s_cam_type _ _ _ Out_normal |- _ =>
      destruct (OpSurfaceCollision.exec_stmt_filter_prefix _ _ _ _ _ _ _ _ _ _ Hct Hfp_cam)
        as (-> & -> & _ & Hkc) end.
    right. eexists. split.
    - intros id Hk. rewrite Hkc, Hkp by exact Hk. exact (Hle7_k id Hk).
    - eassumption. }
  lazymatch goal with H69 : exec_stmt _ _ _ ?le5 ?m_cur (Ssequence fwcfl_s_px _) _ _ _ _ |- _ =>
    assert (Hle5_spec : forall id, keep_fwcfl_temps id = true ->
              le5 ! id = (if Pos.eqb id SC._offset then Some (Vsingle off) else le2 ! id))
      by (intros id Hk; rewrite Hk5 by exact Hk; destruct (Pos.eq_dec id SC._offset) as [-> | Hneq];
          [rewrite Pos.eqb_refl; exact Hle4_off
          | replace (Pos.eqb id SC._offset) with false by (symmetry; apply Pos.eqb_neq; exact Hneq);
            rewrite Hk4 by assumption; rewrite Hk3 by exact Hk; reflexivity]);
    destruct (Hfilt_69 le5 m_cur _ _ _ _ Hws Hle5_spec H69)
      as [(-> & -> & -> & Hk9 & Hnohit) | (le8 & Hk8 & Hpush)] end.
  - (* Skipped in S8 or S9 -> Out_continue *)
    split; [reflexivity |].
    split; [rewrite Hk9, Hle5_spec by reflexivity; exact Hle2_sn |].
    split; [rewrite Hk9, Hle5_spec by reflexivity; exact Hle2_data |].
    split; [rewrite Hk9, Hle5_spec by reflexivity; exact Hle2_x |].
    split; [rewrite Hk9, Hle5_spec by reflexivity; exact Hle2_y |].
    split; [rewrite Hk9, Hle5_spec by reflexivity; exact Hle2_z |].
    split; [rewrite Hk9, Hle5_spec by reflexivity; exact Hle2_rad |].
    split; [apply Mem.unchanged_on_refl |].
    split; [left; repeat split; rewrite Hk9, Hle5_spec by reflexivity; exact Hle2_nc |].
    intros b_cam Hsym Hcam Hhit. exfalso. exact (Hnohit b_cam Hsym Hcam Hhit).
  - (* Reached push_tail! *)
    destruct (exec_fwcfl_push_tail ge empty_env le8 _ b_cd o_cd b_s ws dx0 dy0 dz0 nw0 rad off nc _ le' m' out
                Hc Ho Hs_neq
                ltac:(rewrite Hk8, Hle5_spec by reflexivity; change (Pos.eqb SC._data SC._offset) with false; exact Hle2_data)
                ltac:(rewrite Hk8, Hle5_spec by reflexivity; change (Pos.eqb SC._surf SC._offset) with false; exact Hle2_surf)
                ltac:(rewrite Hk8, Hle5_spec by reflexivity; change (Pos.eqb SC._radius SC._offset) with false; exact Hle2_rad)
                ltac:(rewrite Hk8, Hle5_spec by reflexivity; rewrite Pos.eqb_refl; reflexivity)
                ltac:(rewrite Hk8, Hle5_spec by reflexivity; change (Pos.eqb SC._numCols SC._offset) with false; exact Hle2_nc)
                Hws Ldx Ldy Ldz Hnw Lnw Hpush)
      as (-> & -> & Hnc' & Hk10 & Hunch & Ldx' & Ldy' & Ldz' & Lnw' & Lw_hit & Lw_oth).
    split; [reflexivity |].
    split; [rewrite Hk10, Hk8, Hle5_spec by (reflexivity || discriminate); exact Hle2_sn |].
    split; [rewrite Hk10, Hk8, Hle5_spec by (reflexivity || discriminate); exact Hle2_data |].
    split; [rewrite Hk10, Hk8, Hle5_spec by (reflexivity || discriminate); exact Hle2_x |].
    split; [rewrite Hk10, Hk8, Hle5_spec by (reflexivity || discriminate); exact Hle2_y |].
    split; [rewrite Hk10, Hk8, Hle5_spec by (reflexivity || discriminate); exact Hle2_z |].
    split; [rewrite Hk10, Hk8, Hle5_spec by (reflexivity || discriminate); exact Hle2_rad |].
    split; [exact Hunch |].
    split; [right; split; [reflexivity | split; [exact Ho_lt | split; [exact Ho_gt |
            split; [exact Hnc' | split; [exact Ldx' | split; [exact Ldy' | split; [exact Ldz' |
            split; [exact Lnw' | split; [exact Lw_hit | exact Lw_oth]]]]]]]]] |].
    intros _ _ _ _. reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3c. Full `while`-Loop Induction & Operational `eval_funcall` Theorems   *)
(*     for `SC.f_find_wall_collisions_from_list`                           *)
(* ----------------------------------------------------------------------- *)

Lemma fwcfl_while_unfold :
  fwcfl_while =
    Sloop
      (Ssequence
        (Sifthenelse
          (Ebinop One
            (Etempvar SC._surfaceNode (tptr (Tstruct SC._SurfaceNode noattr)))
            (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
          Sskip
          Sbreak)
        fwcfl_body)
      Sskip.
Proof. reflexivity. Qed.

Lemma exec_fwcfl_while_nil :
  forall ge le m t le' m' out,
    le ! SC._surfaceNode = Some Vnullptr ->
    exec_stmt function_entry2 ge empty_env le m fwcfl_while t le' m' out ->
    t = E0 /\ le' = le /\ m' = m /\ out = Out_normal.
Proof.
  intros ge le m t le' m' out Hsn Hexec.
  assert (Hguard : forall t0 le0 m0 out0,
    exec_stmt function_entry2 ge empty_env le m
      (Sifthenelse
        (Ebinop One
          (Etempvar SC._surfaceNode (tptr (Tstruct SC._SurfaceNode noattr)))
          (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
        Sskip Sbreak) t0 le0 m0 out0 ->
    t0 = E0 /\ le0 = le /\ m0 = m /\ out0 = Out_break).
  { intros t0 le0 m0 out0 Hi. inv Hi.
    wcp_inv_eexpr. rewrite Hsn in *. wcp_clean_some. cbn [typeof] in *.
    match goal with Hc : Cop.sem_cast (Vint (Int.repr 0)) tint (tptr tvoid) _ = Some _ |- _ =>
      change (Cop.sem_cast (Vint (Int.repr 0)) tint (tptr tvoid) m) with (Some (Vint (Int.repr 0))) in Hc; inv Hc end.
    match goal with Hcmp : Cop.sem_binary_operation _ One _ _ _ _ _ = Some _,
                    Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ =>
      pose proof (OpSurfaceCollision.nullptr_ne_null_false _ _ _ _ _ Hcmp Hbv) as Hbf;
      try (is_var bb; subst bb) end.
    match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb end.
    repeat split; reflexivity. }
  rewrite fwcfl_while_unfold in Hexec.
  inv Hexec.
  - match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) _) _ _ _ _ |- _ => inv Hsq end.
    + match goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ Out_normal |- _ =>
        destruct (Hguard _ _ _ _ Hg) as (_ & _ & _ & Hbad); discriminate Hbad end.
    + match goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
        destruct (Hguard _ _ _ _ Hg) as (-> & -> & -> & ->) end.
      match goal with Ho : out_break_or_return Out_break _ |- _ => inv Ho end.
      repeat split; reflexivity.
  - match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) _) _ _ _ _ |- _ => inv Hsq end.
    + match goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ Out_normal |- _ =>
        destruct (Hguard _ _ _ _ Hg) as (_ & _ & _ & Hbad); discriminate Hbad end.
    + match goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
        destruct (Hguard _ _ _ _ Hg) as (-> & -> & -> & ->) end.
      match goal with Ho : out_normal_or_continue Out_break |- _ => inv Ho end.
  - match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) _) _ _ _ _ |- _ => inv Hsq end.
    + match goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ Out_normal |- _ =>
        destruct (Hguard _ _ _ _ Hg) as (_ & _ & _ & Hbad); discriminate Hbad end.
    + match goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
        destruct (Hguard _ _ _ _ Hg) as (-> & -> & -> & ->) end.
      match goal with Ho : out_normal_or_continue Out_break |- _ => inv Ho end.
Qed.

Lemma wcp_ptr_ne_null_true : forall ge m ty b ofs v bv,
  Cop.sem_binary_operation ge One (Vptr b ofs) (tptr ty) (Vint (Int.repr 0)) (tptr tvoid) m = Some v ->
  Cop.bool_val v tint m = Some bv ->
  bv = true.
Proof.
  intros ge m ty b ofs v bv Hcmp Hbv.
  unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.classify_cmp,
    Cop.cmp_ptr, Val.cmpu, Val.cmpu_bool in Hcmp.
  cbn [Archi.ptr64] in Hcmp.
  destruct (Int.eq (Int.repr 0) Int.zero &&
            (Mem.valid_pointer m b (Ptrofs.unsigned ofs)
             || Mem.valid_pointer m b (Ptrofs.unsigned ofs - 1))); [| discriminate].
  cbn [option_map Val.of_optbool] in Hcmp. inv Hcmp.
  exact (OpSurfaceCollision.bool_val_of_bool_tint true m bv Hbv).
Qed.

Lemma exec_fwcfl_while_step_ptr :
  forall ge le m b_sn t le' m' out,
    le ! SC._surfaceNode = Some (Vptr b_sn Ptrofs.zero) ->
    exec_stmt function_entry2 ge empty_env le m fwcfl_while t le' m' out ->
    exists t1 t2 le1 m1 out1,
      t = t1 ** t2 /\
      exec_stmt function_entry2 ge empty_env le m fwcfl_body t1 le1 m1 out1 /\
      ((out1 = Out_normal \/ out1 = Out_continue) /\
       exec_stmt function_entry2 ge empty_env le1 m1 fwcfl_while t2 le' m' out \/
       (out1 <> Out_normal /\ out1 <> Out_continue /\ t2 = E0 /\ le' = le1 /\ m' = m1 /\ out_break_or_return out1 out)).
Proof.
  intros ge le m b_sn t le' m' out Hsn Hexec.
  assert (Hguard : forall t0 le0 m0 out0,
    exec_stmt function_entry2 ge empty_env le m
      (Sifthenelse
        (Ebinop One
          (Etempvar SC._surfaceNode (tptr (Tstruct SC._SurfaceNode noattr)))
          (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
        Sskip Sbreak) t0 le0 m0 out0 ->
    t0 = E0 /\ le0 = le /\ m0 = m /\ out0 = Out_normal).
  { intros t0 le0 m0 out0 Hi. inv Hi.
    wcp_inv_eexpr. rewrite Hsn in *. wcp_clean_some. cbn [typeof] in *.
    match goal with Hc : Cop.sem_cast (Vint (Int.repr 0)) tint (tptr tvoid) _ = Some _ |- _ =>
      change (Cop.sem_cast (Vint (Int.repr 0)) tint (tptr tvoid) m) with (Some (Vint (Int.repr 0))) in Hc; inv Hc end.
    match goal with Hcmp : Cop.sem_binary_operation _ One _ _ _ _ _ = Some _,
                    Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ =>
      pose proof (wcp_ptr_ne_null_true _ _ _ _ _ _ _ Hcmp Hbv) as Hbt;
      try (is_var bb; subst bb) end.
    match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
    repeat split; reflexivity. }
  rewrite fwcfl_while_unfold in Hexec.
  inv Hexec.
  - (* Sloop stop1 *)
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) _) _ _ _ _ |- _ => inv Hsq end.
    + lazymatch goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ Out_normal,
                          Hb : exec_stmt _ _ _ _ _ fwcfl_body ?tb ?leb ?mb ?ob,
                          Hbr : out_break_or_return ?ob out |- _ =>
        destruct (Hguard _ _ _ _ Hg) as (-> & -> & -> & _);
        exists tb, E0, leb, mb, ob; rewrite E0_left, E0_right; split; [reflexivity |];
        split; [exact Hb | right; repeat split; try reflexivity; try exact Hbr;
                [intros ->; inv Hbr | intros ->; inv Hbr]] end.
    + lazymatch goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
        destruct (Hguard _ _ _ _ Hg) as (_ & _ & _ & Hn); contradiction end.
  - (* Sloop stop2: impossible since s2 = Sskip always gives Out_normal *)
    match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _,
                    Hbr : out_break_or_return _ out |- _ =>
      inv Hs; inv Hbr end.
  - (* Sloop step *)
    match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) _) _ _ _ _ |- _ => inv Hsq end.
    + lazymatch goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ Out_normal,
                          Hb : exec_stmt _ _ _ _ _ fwcfl_body ?tb ?leb ?mb ?ob,
                          Honc : out_normal_or_continue ?ob,
                          Hl : exec_stmt _ _ _ _ _ (Sloop _ Sskip) ?tl _ _ _ |- _ =>
        destruct (Hguard _ _ _ _ Hg) as (-> & -> & -> & _);
        exists tb, tl, leb, mb, ob; split; [rewrite E0_left, E0_left; reflexivity |];
        split; [exact Hb | left; split; [inv Honc; [left | right]; reflexivity | rewrite fwcfl_while_unfold; exact Hl]] end.
    + lazymatch goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
        destruct (Hguard _ _ _ _ Hg) as (_ & _ & _ & Hn); contradiction end.
Qed.

(** General acyclic-list `while`-loop theorem for `fwcfl_while`. *)
Lemma exec_fwcfl_while_list :
  forall nodes ge le m b_cd o_cd v_sn x y z rad dx0 dy0 dz0 nw0 nc t le' m' out,
    OpSurfaceCollision.cenv_has_sc ge ->
    Ptrofs.unsigned o_cd + 40 <= Ptrofs.modulus ->
    le ! SC._surfaceNode = Some v_sn ->
    le ! SC._data = Some (Vptr b_cd o_cd) ->
    le ! SC._x = Some (Vsingle x) ->
    le ! SC._y = Some (Vsingle y) ->
    le ! SC._z = Some (Vsingle z) ->
    le ! SC._radius = Some (Vsingle rad) ->
    le ! SC._numCols = Some (Vint nc) ->
    wall_node_list_in_mem m b_cd v_sn nodes ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz0) ->
    0 <= nw0 <= 4 ->
    Mem.loadv Mint16signed m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr nw0)) ->
    exec_stmt function_entry2 ge empty_env le m fwcfl_while t le' m' out ->
    t = E0 /\
    out = Out_normal /\
    Mem.unchanged_on (fun b _ => b <> b_cd) m m' /\
    exists (nhits : Z) (dx' dz' : float32),
      0 <= nhits <= Z.of_nat (length nodes) /\
      let nw' := Z.min 4 (nw0 + nhits) in
      le' ! SC._numCols = Some (Vint (Int.add nc (Int.repr nhits))) /\
      Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx') /\
      Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
      Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz') /\
      Mem.loadv Mint16signed m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr nw')) /\
      (forall k, 0 <= k < nw0 ->
        Mem.loadv Mptr m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * k)))) =
        Mem.loadv Mptr m  (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * k))))) /\
      (nw' > nw0 ->
        exists b_hit,
          In b_hit (map (fun p => snd (fst p)) nodes) /\
          Mem.loadv Mptr m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * (nw' - 1))))) =
            Some (Vptr b_hit Ptrofs.zero)) /\
      (forall b_cam,
        b_cam <> b_cd ->
        Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
        Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
        (exists b_sn b_s ws, In (b_sn, b_s, ws) nodes /\ wall_surf_hits_f32 ws x y z rad) ->
        nhits >= 1).
Proof.
  induction nodes as [| [[b_sn b_s] ws] rest IH];
    intros ge le m b_cd o_cd v_sn x y z rad dx0 dy0 dz0 nw0 nc t le' m' out
      Hc Ho Hsn Hdata Hx Hy Hz Hrad Hnc Hlst Ldx Ldy Ldz Hnw Lnw Hexec.
  - inv Hlst.
    destruct (exec_fwcfl_while_nil _ _ _ _ _ _ _ Hsn Hexec) as (-> & -> & -> & ->).
    split; [reflexivity |]. split; [reflexivity |]. split; [apply Mem.unchanged_on_refl |].
    exists 0, dx0, dz0.
    assert (Hmin0 : Z.min 4 (nw0 + 0) = nw0) by lia.
    rewrite Hmin0.
    split; [simpl; lia |].
    split; [rewrite Int.add_zero; exact Hnc |].
    split; [exact Ldx |]. split; [exact Ldy |]. split; [exact Ldz |]. split; [exact Lnw |].
    split; [intros k _; reflexivity |].
    split; [intros Hgt; lia |].
    intros _ _ _ _ (? & ? & ? & Hin & _). inversion Hin.
  - inversion Hlst as [| ? ? ? v_next ? Hsn_neq Hs_neq Lnext Lsurf Hws Hrest]; subst.
    destruct (exec_fwcfl_while_step_ptr _ _ _ _ _ _ _ _ Hsn Hexec)
      as (t1 & t2 & le1 & m1 & out1 & -> & Hbody & Hcont).
    destruct (exec_fwcfl_body_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                Hc Ho Hsn_neq Hs_neq Hsn Hdata Hx Hy Hz Hrad Hnc Lnext Lsurf Hws Ldx Ldy Ldz Hnw Lnw Hbody)
      as (-> & Hsn1 & Hdata1 & Hx1 & Hy1 & Hz1 & Hrad1 & Hunch1 & Hstep & Hmust).
    destruct Hcont as [(_ & Htail) | (Hn1 & Hc1 & _)].
    2:{ exfalso. destruct Hstep as [(-> & _) | (-> & _)]; [exact (Hc1 eq_refl) | exact (Hn1 eq_refl)]. }
    assert (Hlst1 : wall_node_list_in_mem m1 b_cd v_next rest)
      by (eapply wall_node_list_unchanged; [exact Hunch1 | exact Hrest]).
    destruct Hstep as [(Hout1 & -> & Hnc1) | (Hout1 & _ & _ & Hnc1 & Ldx1 & Ldy1 & Ldz1 & Lnw1 & Lw_hit1 & Lw_oth1)].
    + (* Head node skipped *)
      destruct (IH ge le1 m b_cd o_cd v_next x y z rad dx0 dy0 dz0 nw0 nc t2 le' m' out
                  Hc Ho Hsn1 Hdata1 Hx1 Hy1 Hz1 Hrad1 Hnc1 Hlst1 Ldx Ldy Ldz Hnw Lnw Htail)
        as (-> & -> & Hunch2 & nhits & dx' & dz' & Hnh & Hnc' & Ldx' & Ldy' & Ldz' & Lnw' & Hprev' & Hw' & Hhit').
      split; [reflexivity |]. split; [reflexivity |].
      split; [exact Hunch2 |].
      exists nhits, dx', dz'.
      split; [cbn [length]; rewrite Nat2Z.inj_succ; lia |].
      split; [exact Hnc' |]. split; [exact Ldx' |]. split; [exact Ldy' |]. split; [exact Ldz' |].
      split; [exact Lnw' |].
      split; [exact Hprev' |].
      split.
      * intros Hgt. destruct (Hw' Hgt) as (bh & Hin & Lbh).
        exists bh. split; [right; exact Hin | exact Lbh].
      * intros b_cam Hbc Hsym Hcam (b1 & b2 & ws2 & [Heq | Hin] & Hws2).
        -- injection Heq as <- <- <-.
           pose proof (Hmust b_cam Hsym Hcam Hws2) as Hbad.
           rewrite Hout1 in Hbad. discriminate Hbad.
        -- exact (Hhit' b_cam Hbc Hsym Hcam (ex_intro _ b1 (ex_intro _ b2 (ex_intro _ ws2 (conj Hin Hws2))))).
    + (* Head node hit and pushed! *)
      set (off := f32_wall_offset BinarySingleNaN.mode_NE (ws_nx ws) (ws_ny ws) (ws_nz ws) (ws_oo ws) x y z) in *.
      set (dx1 := f32_wall_push_coord BinarySingleNaN.mode_NE dx0 (ws_nx ws) rad off) in *.
      set (dz1 := f32_wall_push_coord BinarySingleNaN.mode_NE dz0 (ws_nz ws) rad off) in *.
      set (nw1 := if Z_lt_dec nw0 4 then nw0 + 1 else nw0) in *.
      assert (Hnw1_rng : 0 <= nw1 <= 4) by (unfold nw1; destruct (Z_lt_dec nw0 4); lia).
      destruct (IH ge le1 m1 b_cd o_cd v_next x y z rad dx1 dy0 dz1 nw1 (Int.add nc Int.one) t2 le' m' out
                  Hc Ho Hsn1 Hdata1 Hx1 Hy1 Hz1 Hrad1 Hnc1 Hlst1 Ldx1 Ldy1 Ldz1 Hnw1_rng Lnw1 Htail)
        as (-> & -> & Hunch2 & nhits & dx' & dz' & Hnh & Hnc' & Ldx' & Ldy' & Ldz' & Lnw' & Hprev' & Hw' & Hhit').
      split; [reflexivity |]. split; [reflexivity |].
      split; [eapply Mem.unchanged_on_trans; [exact Hunch1 | exact Hunch2] |].
      exists (1 + nhits), dx', dz'.
      assert (Hmin_eq : Z.min 4 (nw1 + nhits) = Z.min 4 (nw0 + (1 + nhits)))
        by (unfold nw1; destruct (Z_lt_dec nw0 4); lia).
      assert (Hadd_nc : Int.add (Int.add nc Int.one) (Int.repr nhits) = Int.add nc (Int.repr (1 + nhits))).
      { rewrite Int.add_assoc. f_equal. change Int.one with (Int.repr 1).
        unfold Int.add. apply Int.eqm_samerepr.
        apply Int.eqm_add; apply Int.eqm_unsigned_repr_l; apply Int.eqm_refl. }
      split; [cbn [length]; rewrite Nat2Z.inj_succ; lia |].
      split; [rewrite <- Hadd_nc; exact Hnc' |].
      split; [exact Ldx' |]. split; [exact Ldy' |]. split; [exact Ldz' |].
      split; [rewrite <- Hmin_eq; exact Lnw' |].
      split.
      * intros k Hk.
        rewrite Hprev' by (unfold nw1; destruct (Z_lt_dec nw0 4); lia).
        apply Lw_oth1; lia.
      * split.
        -- intros Hgt.
           destruct (Z_gt_dec (Z.min 4 (nw1 + nhits)) nw1) as [Hgt1 | Hle1].
           ++ destruct (Hw' Hgt1) as (bh & Hin & Lbh).
              exists bh. split; [right; exact Hin | rewrite <- Hmin_eq; exact Lbh].
           ++ assert (Hnw_lt4 : 0 <= nw0 < 4) by (unfold nw1 in *; destruct (Z_lt_dec nw0 4); lia).
              assert (Hnw1_eq : nw1 = nw0 + 1) by (unfold nw1; destruct (Z_lt_dec nw0 4); lia).
              assert (Heq_nw : Z.min 4 (nw0 + (1 + nhits)) = nw0 + 1) by lia.
              rewrite Heq_nw. replace (nw0 + 1 - 1) with nw0 by lia.
              exists b_s. split; [left; reflexivity |].
              rewrite Hprev' by lia. exact (Lw_hit1 Hnw_lt4).
        -- intros _ _ _ _. lia.
Qed.

(** Singleton hitting wall `while`-loop lemma giving the EXACT pushed `(dx1, dz1)`. *)
Lemma exec_fwcfl_while_singleton_hit :
  forall ge le m b_cd o_cd b_sn b_s b_cam ws x y z rad dx0 dy0 dz0 nw0 nc t le' m' out,
    OpSurfaceCollision.cenv_has_sc ge ->
    Ptrofs.unsigned o_cd + 40 <= Ptrofs.modulus ->
    b_sn <> b_cd ->
    b_s <> b_cd ->
    Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
    Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
    le ! SC._surfaceNode = Some (Vptr b_sn Ptrofs.zero) ->
    le ! SC._data = Some (Vptr b_cd o_cd) ->
    le ! SC._x = Some (Vsingle x) ->
    le ! SC._y = Some (Vsingle y) ->
    le ! SC._z = Some (Vsingle z) ->
    le ! SC._radius = Some (Vsingle rad) ->
    le ! SC._numCols = Some (Vint nc) ->
    Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 0)) = Some Vnullptr ->
    Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 4)) = Some (Vptr b_s Ptrofs.zero) ->
    wall_surface_in_mem m b_s ws ->
    wall_surf_hits_f32 ws x y z rad ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz0) ->
    0 <= nw0 < 4 ->
    Mem.loadv Mint16signed m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr nw0)) ->
    exec_stmt function_entry2 ge empty_env le m fwcfl_while t le' m' out ->
    let off := f32_wall_offset BinarySingleNaN.mode_NE
                 (ws_nx ws) (ws_ny ws) (ws_nz ws) (ws_oo ws) x y z in
    let dx1 := f32_wall_push_coord BinarySingleNaN.mode_NE dx0 (ws_nx ws) rad off in
    let dz1 := f32_wall_push_coord BinarySingleNaN.mode_NE dz0 (ws_nz ws) rad off in
    t = E0 /\
    out = Out_normal /\
    le' ! SC._numCols = Some (Vint (Int.add nc Int.one)) /\
    Mem.unchanged_on (fun b _ => b <> b_cd) m m' /\
    Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx1) /\
    Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
    Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz1) /\
    Mem.loadv Mint16signed m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr (nw0 + 1))) /\
    Mem.loadv Mptr m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * nw0)))) = Some (Vptr b_s Ptrofs.zero).
Proof.
  intros ge le m b_cd o_cd b_sn b_s b_cam ws x y z rad dx0 dy0 dz0 nw0 nc t le' m' out
    Hc Ho Hsn_neq Hs_neq Hsym Hcam Hsn Hdata Hx Hy Hz Hrad Hnc Lnext Lsurf Hws Hhit Ldx Ldy Ldz Hnw Lnw Hexec.
  destruct (exec_fwcfl_while_step_ptr _ _ _ _ _ _ _ _ Hsn Hexec)
    as (t1 & t2 & le1 & m1 & out1 & -> & Hbody & Hcont).
  assert (Hnw_le : 0 <= nw0 <= 4) by lia.
  destruct (exec_fwcfl_body_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              Hc Ho Hsn_neq Hs_neq Hsn Hdata Hx Hy Hz Hrad Hnc Lnext Lsurf Hws Ldx Ldy Ldz
              Hnw_le Lnw Hbody)
    as (-> & Hsn1 & _ & _ & _ & _ & _ & Hunch1 & Hstep & Hmust).
  pose proof (Hmust b_cam Hsym Hcam Hhit) as Hnorm.
  destruct Hstep as [(Hbad & _) | (_ & _ & _ & Hnc1 & Ldx1 & Ldy1 & Ldz1 & Lnw1 & Lw_hit1 & _)];
    [rewrite Hnorm in Hbad; discriminate |].
  destruct Hcont as [(_ & Htail) | (Hbad & _)]; [| exfalso; exact (Hbad Hnorm)].
  destruct (exec_fwcfl_while_nil _ _ _ _ _ _ _ Hsn1 Htail) as (-> & -> & -> & ->).
  destruct (Z_lt_dec nw0 4) as [_|Hbad]; [| lia].
  split; [reflexivity |]. split; [reflexivity |].
  split; [exact Hnc1 |]. split; [exact Hunch1 |].
  split; [exact Ldx1 |]. split; [exact Ldy1 |]. split; [exact Ldz1 |].
  split; [exact Lnw1 |]. exact (Lw_hit1 Hnw).
Qed.

(** Prelude of `f_find_wall_collisions_from_list` up to `fwcfl_while`. *)
Lemma exec_fwcfl_prelude :
  forall ge m v_sn b_cd o_cd dx0 dy0 dz0 offY rad t m' vres,
    OpSurfaceCollision.cenv_has_sc ge ->
    Ptrofs.unsigned o_cd + 40 <= Ptrofs.modulus ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 12))) = Some (Vsingle offY) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 16))) = Some (Vsingle rad) ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_wall_collisions_from_list)
      [v_sn; Vptr b_cd o_cd] t m' vres ->
    let rad_eff := if Float32.cmp Cgt rad WCP_F32_200 then WCP_F32_200 else rad in
    exists le0 le1 out_w,
      le0 ! SC._surfaceNode = Some v_sn /\
      le0 ! SC._data = Some (Vptr b_cd o_cd) /\
      le0 ! SC._x = Some (Vsingle dx0) /\
      le0 ! SC._y = Some (Vsingle (Float32.add dy0 offY)) /\
      le0 ! SC._z = Some (Vsingle dz0) /\
      le0 ! SC._radius = Some (Vsingle rad_eff) /\
      le0 ! SC._numCols = Some (Vint Int.zero) /\
      exec_stmt function_entry2 ge empty_env le0 m fwcfl_while t le1 m' out_w /\
      ((out_w = Out_normal /\ exists v_ret, le1 ! SC._numCols = Some v_ret /\ Cop.sem_cast v_ret tint tint m' = Some vres) \/
       (out_w <> Out_normal /\ outcome_result_value out_w tint vres m')).
Proof.
  intros ge m v_sn b_cd o_cd dx0 dy0 dz0 offY rad t m' vres
    Hc Ho Ldx Ldy Ldz Loff Lrad Hfun.
  inv Hfun.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [SC.f_find_wall_collisions_from_list fn_vars] in Ha; inv Ha end.
  match goal with Hfl : Mem.free_list _ (blocks_of_env ge empty_env) = Some _ |- _ =>
    cbn [blocks_of_env PTree.elements empty_env PTree.empty PTree.xelements List.map Mem.free_list] in Hfl; inv Hfl end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps SC.f_find_wall_collisions_from_list fn_params] in Hb; inv Hb end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [fn_body SC.f_find_wall_collisions_from_list] in Hx end.
  cbn [fn_return SC.f_find_wall_collisions_from_list] in *.
  assert (Hfo_r : OpSurfaceCollision.fo_ok_sc ge SC._WallCollisionData SC._radius 16) by (apply wcp_fo_wcd_radius; exact Hc).
  assert (Hfo_x : OpSurfaceCollision.fo_ok_sc ge SC._WallCollisionData SC._x 0) by (apply wcp_fo_wcd_x; exact Hc).
  assert (Hfo_y : OpSurfaceCollision.fo_ok_sc ge SC._WallCollisionData SC._y 4) by (apply wcp_fo_wcd_y; exact Hc).
  assert (Hfo_o : OpSurfaceCollision.fo_ok_sc ge SC._WallCollisionData SC._offsetY 12) by (apply wcp_fo_wcd_offsetY; exact Hc).
  assert (Hfo_z : OpSurfaceCollision.fo_ok_sc ge SC._WallCollisionData SC._z 8) by (apply wcp_fo_wcd_z; exact Hc).
  (* S1: _radius = _data->radius *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._radius _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._radius _) _ _ _ _ |- _ =>
    inv Hs;
    match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply eval_ptr_struct_field in He; [| exact Hfo_r | reflexivity | rewrite PTree.gss; reflexivity];
      rewrite Lrad in He; wcp_clean_some; clear He end end.
  (* S2: _x = _data->x *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._x _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._x _) _ _ _ _ |- _ =>
    inv Hs;
    match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply eval_ptr_struct_field in He; [| exact Hfo_x | reflexivity | rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity];
      rewrite Ldx in He; wcp_clean_some; clear He end end.
  (* S3: _t'45 = _data->y; _t'46 = _data->offsetY; _y = _t'45 + _t'46 *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SC._t'45 _) _) _) _ _ _ _ |- _ =>
    inv Hsq;
    [| match goal with Hsq' : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'45 _) _) _ _ _ _ |- _ =>
         inv Hsq'; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
         match goal with Hsq'' : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'46 _) _) _ _ _ _ |- _ =>
           inv Hsq''; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
           match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._y _) _ _ _ _ |- _ => inv Hs; contradiction end end end] end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'45 _) _) _ _ _ Out_normal |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'45 _) _ _ _ _ |- _ =>
    inv Hs;
    match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply eval_ptr_struct_field in He; [| exact Hfo_y | reflexivity | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity];
      rewrite Ldy in He; wcp_clean_some; clear He end end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'46 _) _) _ _ _ Out_normal |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'46 _) _ _ _ _ |- _ =>
    inv Hs;
    match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply eval_ptr_struct_field in He; [| exact Hfo_o | reflexivity | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity];
      rewrite Loff in He; wcp_clean_some; clear He end end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._y _) _ _ _ _ |- _ =>
    inv Hs; wcp_inv_eexpr;
    repeat match goal with H : (PTree.set _ _ _) ! _ = Some _ |- _ =>
      first [rewrite PTree.gss in H | rewrite PTree.gso in H by discriminate] end;
    wcp_clean_some; cbn [typeof] in *;
    match goal with Hbin : Cop.sem_binary_operation _ Oadd (Vsingle _) tfloat (Vsingle _) tfloat _ = Some _ |- _ =>
      destruct (OpSurfaceCollision.sem_add_f32 _ _ _ _ _ Hbin) as (? & ? & ? & ? & ->); clear Hbin; wcp_clean_some end end.
  (* S4: _z = _data->z *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._z _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._z _) _ _ _ _ |- _ =>
    inv Hs;
    match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply eval_ptr_struct_field in He; [| exact Hfo_z | reflexivity | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity];
      rewrite Ldz in He; wcp_clean_some; clear He end end.
  (* S5: _numCols = 0 *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._numCols _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._numCols _) _ _ _ _ |- _ =>
    inv Hs; wcp_inv_eexpr; wcp_clean_some end.
  (* S6: if (_radius > 200.0f) _radius = 200.0f *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ (Sset SC._radius _) Sskip) _) _ _ _ _ |- _ =>
    inv Hsq;
    [| match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._radius _) Sskip) _ _ _ _ |- _ =>
         inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
           destruct bb; inv Hb; contradiction end end] end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset SC._radius _) Sskip) _ _ _ Out_normal |- _ =>
    inv Hi; wcp_inv_eexpr;
    repeat match goal with H : (PTree.set _ _ _) ! _ = Some _ |- _ =>
      first [rewrite PTree.gss in H | rewrite PTree.gso in H by discriminate] end;
    wcp_clean_some; cbn [typeof] in *;
    lazymatch goal with Hcmp : Cop.sem_binary_operation _ Ogt (Vsingle _) tfloat (Vsingle _) tfloat _ = Some ?vcmp,
                        Hbv : Cop.bool_val ?vcmp _ _ = Some ?bb |- _ =>
      destruct (OpSurfaceCollision.sem_cmp_f32 _ _ _ _ _ _ _ (or_intror (or_intror (conj eq_refl eq_refl))) Hcmp)
        as (? & ? & ? & ? & ->); wcp_clean_some;
      pose proof (OpSurfaceCollision.bool_val_of_bool_tint _ _ _ Hbv) as Hbb; try (is_var bb; subst bb) end end.
  unfold WCP_F32_200.
  assert (Hfinish : forall le0,
    le0 ! SC._surfaceNode = Some v_sn ->
    le0 ! SC._data = Some (Vptr b_cd o_cd) ->
    le0 ! SC._x = Some (Vsingle dx0) ->
    le0 ! SC._y = Some (Vsingle (Float32.add dy0 offY)) ->
    le0 ! SC._z = Some (Vsingle dz0) ->
    le0 ! SC._radius = Some (Vsingle (if Float32.cmp Cgt rad (Float32.of_bits (Int.repr 1128792064)) then Float32.of_bits (Int.repr 1128792064) else rad)) ->
    le0 ! SC._numCols = Some (Vint Int.zero) ->
    forall m_cur t_w le_end m_end out_end,
      exec_stmt function_entry2 ge empty_env le0 m_cur (Ssequence fwcfl_while (Sreturn (Some (Etempvar SC._numCols tint)))) t_w le_end m_end out_end ->
      outcome_result_value out_end tint vres m_end ->
      exists le0' le1 out_w,
        le0' ! SC._surfaceNode = Some v_sn /\
        le0' ! SC._data = Some (Vptr b_cd o_cd) /\
        le0' ! SC._x = Some (Vsingle dx0) /\
        le0' ! SC._y = Some (Vsingle (Float32.add dy0 offY)) /\
        le0' ! SC._z = Some (Vsingle dz0) /\
        le0' ! SC._radius = Some (Vsingle (if Float32.cmp Cgt rad (Float32.of_bits (Int.repr 1128792064)) then Float32.of_bits (Int.repr 1128792064) else rad)) /\
        le0' ! SC._numCols = Some (Vint Int.zero) /\
        exec_stmt function_entry2 ge empty_env le0' m_cur fwcfl_while t_w le1 m_end out_w /\
        ((out_w = Out_normal /\ exists v_ret, le1 ! SC._numCols = Some v_ret /\ Cop.sem_cast v_ret tint tint m_end = Some vres) \/
         (out_w <> Out_normal /\ outcome_result_value out_w tint vres m_end))).
  { intros le0 Hsn0 Hd0 Hx0 Hy0 Hz0 Hr0 Hnc0 m_cur t_w le_end m_end out_end Hseq Horv.
    inv Hseq.
    - match goal with Hret : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hret end.
      wcp_inv_eexpr. inv Horv. rewrite !E0_right in *.
      eexists le0, _, Out_normal. repeat split; try eassumption.
      left. split; [reflexivity | eexists; split; eassumption].
    - eexists le0, _, _. repeat split; try eassumption.
      right. split; assumption. }
  destruct (Float32.cmp Cgt rad (Float32.of_bits (Int.repr 1128792064))) eqn:Hgt.
  - match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._radius _) _ _ _ _ |- _ =>
      inv Hs; wcp_inv_eexpr; wcp_clean_some end.
    rewrite !E0_left in *.
    lazymatch goal with Htl : exec_stmt _ _ _ ?le_now _ (Ssequence ?sw (Sreturn _)) _ _ _ _,
                        Horv : outcome_result_value _ tint vres _ |- _ =>
      change sw with fwcfl_while in Htl;
      eapply (Hfinish le_now); [.. | exact Htl | exact Horv];
      try (repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity);
      rewrite PTree.gss; reflexivity end.
  - match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
    rewrite !E0_left in *.
    lazymatch goal with Htl : exec_stmt _ _ _ ?le_now _ (Ssequence ?sw (Sreturn _)) _ _ _ _,
                        Horv : outcome_result_value _ tint vres _ |- _ =>
      change sw with fwcfl_while in Htl;
      eapply (Hfinish le_now); [.. | exact Htl | exact Horv];
      try (repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity);
      rewrite PTree.gss; reflexivity end.
Qed.

(** **FULL OPERATIONAL `eval_funcall` THEOREM (General Acyclic Wall List)**:
    `SC.f_find_wall_collisions_from_list` on ANY acyclic wall list `nodes`!
    If `gCheckingSurfaceCollisionsForCamera = 0` and ANY wall `ws` in `nodes`
    satisfies `wall_surf_hits_f32 ws dx0 (dy0 + offY) dz0 rad_eff`, then:
    - `t = E0`, `vres = Vint (Int.repr nhits)` with **`1 <= nhits <= length nodes`**,
    - `data->numWalls = min(4, nw0 + nhits)`,
    - `data->walls[nw' - 1]` is a valid non-null wall surface pointer from `nodes`,
    - `data->y` is preserved, and `Mem.unchanged_on (fun b _ => b <> b_cd) m m'`. *)
Theorem op_find_wall_collisions_from_list_list_hit :
  forall ge m v_sn nodes b_cd o_cd dx0 dy0 dz0 offY rad nw0 t m' vres,
    OpSurfaceCollision.cenv_has_sc ge ->
    Ptrofs.unsigned o_cd + 40 <= Ptrofs.modulus ->
    wall_node_list_in_mem m b_cd v_sn nodes ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 12))) = Some (Vsingle offY) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 16))) = Some (Vsingle rad) ->
    0 <= nw0 <= 4 ->
    Mem.loadv Mint16signed m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr nw0)) ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_wall_collisions_from_list)
      [v_sn; Vptr b_cd o_cd] t m' vres ->
    let rad_eff := if Float32.cmp Cgt rad WCP_F32_200 then WCP_F32_200 else rad in
    t = E0 /\
    Mem.unchanged_on (fun b _ => b <> b_cd) m m' /\
    exists (nhits : Z) (dx' dz' : float32),
      0 <= nhits <= Z.of_nat (length nodes) /\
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
            Some (Vptr b_hit Ptrofs.zero)) /\
      (forall b_cam,
        b_cam <> b_cd ->
        Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
        Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
        (exists b_sn b_s ws, In (b_sn, b_s, ws) nodes /\
                             wall_surf_hits_f32 ws dx0 (Float32.add dy0 offY) dz0 rad_eff) ->
        nhits >= 1).
Proof.
  intros ge m v_sn nodes b_cd o_cd dx0 dy0 dz0 offY rad nw0 t m' vres
    Hc Ho Hlst Ldx Ldy Ldz Loff Lrad Hnw Lnw Hfun.
  destruct (exec_fwcfl_prelude _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Ho Ldx Ldy Ldz Loff Lrad Hfun)
    as (le0 & le1 & out_w & Hsn0 & Hd0 & Hx0 & Hy0 & Hz0 & Hr0 & Hnc0 & Hw & Hret).
  destruct (exec_fwcfl_while_list _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              Hc Ho Hsn0 Hd0 Hx0 Hy0 Hz0 Hr0 Hnc0 Hlst Ldx Ldy Ldz Hnw Lnw Hw)
    as (-> & -> & Hunch & nhits & dx' & dz' & Hnh & Hnc' & Ldx' & Ldy' & Ldz' & Lnw' & _ & Hw' & Hhit').
  destruct Hret as [(_ & v_ret & Hres & Hcast) | (Hbad & _)]; [| exfalso; exact (Hbad eq_refl)].
  rewrite Hnc' in Hres. rewrite Int.add_zero_l in Hres. injection Hres as <-.
  change (Cop.sem_cast (Vint (Int.repr nhits)) tint tint m') with (Some (Vint (Int.repr nhits))) in Hcast. inv Hcast.
  split; [reflexivity |]. split; [exact Hunch |].
  exists nhits, dx', dz'.
  split; [exact Hnh |]. repeat split; try assumption; reflexivity.
Qed.

(** **FULL OPERATIONAL `eval_funcall` THEOREM (Singleton Hitting Wall, Exact Pushout)**:
    `SC.f_find_wall_collisions_from_list` on a singleton hitting wall `(b_sn -> b_s -> ws -> Vnullptr)`
    with `rad <= 200.0f` (`Float32.cmp Cgt rad WCP_F32_200 = false`) and `0 <= nw0 < 4`:
    returns `vres = Vint Int.one`, writes the **EXACT** IEEE-754 binary32 pushed
    coordinates `(dx1, dz1)` to `data->{x, z}`, preserves `data->y`, sets `data->numWalls = nw0 + 1`
    and `data->walls[nw0] = Vptr b_s Ptrofs.zero`, and preserves `Mem.unchanged_on (fun b _ => b <> b_cd) m m'`. *)
Theorem op_find_wall_collisions_from_list_singleton_hit :
  forall ge m b_sn b_s b_cam ws b_cd o_cd dx0 dy0 dz0 offY rad nw0 t m' vres,
    OpSurfaceCollision.cenv_has_sc ge ->
    Ptrofs.unsigned o_cd + 40 <= Ptrofs.modulus ->
    b_sn <> b_cd ->
    b_s <> b_cd ->
    Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
    Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
    Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 0)) = Some Vnullptr ->
    Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 4)) = Some (Vptr b_s Ptrofs.zero) ->
    wall_surface_in_mem m b_s ws ->
    Float32.cmp Cgt rad WCP_F32_200 = false ->
    wall_surf_hits_f32 ws dx0 (Float32.add dy0 offY) dz0 rad ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 12))) = Some (Vsingle offY) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 16))) = Some (Vsingle rad) ->
    0 <= nw0 < 4 ->
    Mem.loadv Mint16signed m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr nw0)) ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_wall_collisions_from_list)
      [Vptr b_sn Ptrofs.zero; Vptr b_cd o_cd] t m' vres ->
    let off := f32_wall_offset BinarySingleNaN.mode_NE
                 (ws_nx ws) (ws_ny ws) (ws_nz ws) (ws_oo ws) dx0 (Float32.add dy0 offY) dz0 in
    let dx1 := f32_wall_push_coord BinarySingleNaN.mode_NE dx0 (ws_nx ws) rad off in
    let dz1 := f32_wall_push_coord BinarySingleNaN.mode_NE dz0 (ws_nz ws) rad off in
    t = E0 /\
    vres = Vint Int.one /\
    Mem.unchanged_on (fun b _ => b <> b_cd) m m' /\
    Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx1) /\
    Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
    Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz1) /\
    Mem.loadv Mint16signed m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr (nw0 + 1))) /\
    Mem.loadv Mptr m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * nw0)))) = Some (Vptr b_s Ptrofs.zero).
Proof.
  intros ge m b_sn b_s b_cam ws b_cd o_cd dx0 dy0 dz0 offY rad nw0 t m' vres
    Hc Ho Hsn_neq Hs_neq Hsym Hcam Lnext Lsurf Hws Hrad200 Hhit Ldx Ldy Ldz Loff Lrad Hnw Lnw Hfun.
  destruct (exec_fwcfl_prelude _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Ho Ldx Ldy Ldz Loff Lrad Hfun)
    as (le0 & le1 & out_w & Hsn0 & Hd0 & Hx0 & Hy0 & Hz0 & Hr0 & Hnc0 & Hw & Hret).
  rewrite Hrad200 in Hr0.
  destruct (exec_fwcfl_while_singleton_hit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              Hc Ho Hsn_neq Hs_neq Hsym Hcam Hsn0 Hd0 Hx0 Hy0 Hz0 Hr0 Hnc0 Lnext Lsurf Hws Hhit
              Ldx Ldy Ldz Hnw Lnw Hw)
    as (-> & -> & Hnc' & Hunch & Ldx' & Ldy' & Ldz' & Lnw' & Lw').
  destruct Hret as [(_ & v_ret & Hres & Hcast) | (Hbad & _)]; [| exfalso; exact (Hbad eq_refl)].
  rewrite Hnc' in Hres. rewrite Int.add_zero_l in Hres. injection Hres as <-.
  change (Cop.sem_cast (Vint Int.one) tint tint m') with (Some (Vint Int.one)) in Hcast. inv Hcast.
  split; [reflexivity |]. split; [reflexivity |]. split; [exact Hunch |].
  split; [exact Ldx' |]. split; [exact Ldy' |]. split; [exact Ldz' |].
  split; [exact Lnw' |]. exact Lw'.
Qed.


(* ======================================================================= *)
(* 4. Operational `ClightBigstep` Theorems for `SC.f_find_wall_collisions` *)
(*    and `M.f_resolve_and_return_wall_collisions`                         *)
(* ======================================================================= *)

Lemma sem_div_small_1024 : forall ge a w m,
  0 <= a < 16384 ->
  Cop.sem_binary_operation ge Odiv (Vint (Int.repr a)) tint (Vint (Int.repr 1024)) tint m = Some w ->
  w = Vint (Int.repr (a / 1024)).
Proof.
  intros ge a w m Ha H.
  change (Cop.sem_binary_operation ge Odiv (Vint (Int.repr a)) tint (Vint (Int.repr 1024)) tint m)
    with (if false || (Int.eq (Int.repr a) (Int.repr Int.min_signed) && false)
          then None else Some (Vint (Int.divs (Int.repr a) (Int.repr 1024)))) in H.
  rewrite andb_false_r in H. cbn [orb] in H.
  inv H. f_equal.
  unfold Int.divs.
  rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  rewrite Z.quot_div_nonneg by lia. reflexivity.
Qed.

Lemma sem_and_cell_15 : forall ge c w m,
  0 <= c < 16 ->
  Cop.sem_binary_operation ge Oand (Vint (Int.repr c)) tint (Vint (Int.repr 15)) tint m = Some w ->
  w = Vint (Int.repr c).
Proof.
  intros ge c w m Hc H.
  change (Cop.sem_binary_operation ge Oand (Vint (Int.repr c)) tint (Vint (Int.repr 15)) tint m)
    with (Some (Vint (Int.and (Int.repr c) (Int.repr 15)))) in H.
  inv H. f_equal.
  assert (Hcases : c = 0 \/ c = 1 \/ c = 2 \/ c = 3 \/ c = 4 \/ c = 5 \/ c = 6 \/ c = 7 \/
                   c = 8 \/ c = 9 \/ c = 10 \/ c = 11 \/ c = 12 \/ c = 13 \/ c = 14 \/ c = 15) by lia.
  decompose [or] Hcases; subst c; vm_compute; reflexivity.
Qed.

Lemma eval_cell_coord : forall ge e le m id s v,
  le ! id = Some (Vint (Int.repr s)) ->
  -8192 < s < 8192 ->
  eval_expr ge e le m
    (Ecast
      (Ebinop Oand
        (Ebinop Odiv
          (Ebinop Oadd (Etempvar id tshort) (Econst_int (Int.repr 8192) tint) tint)
          (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 10) tint) tint) tint)
        (Ebinop Osub
          (Ebinop Odiv
            (Ebinop Omul (Econst_int (Int.repr 2) tint) (Econst_int (Int.repr 8192) tint) tint)
            (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 10) tint) tint) tint)
          (Econst_int (Int.repr 1) tint) tint) tint) tshort) v ->
  v = Vint (Int.repr ((s + 8192) / 1024)).
Proof.
  intros ge e le m id s v Hid Hs Hev.
  wcp_inv_eexpr. rewrite Hid in *. wcp_clean_some. cbn [typeof] in *.
  repeat match goal with
  | H : Cop.sem_binary_operation _ Oshl (Vint (Int.repr 1)) tint (Vint (Int.repr 10)) tint _ = Some _ |- _ =>
      change (Cop.sem_binary_operation ge Oshl (Vint (Int.repr 1)) tint (Vint (Int.repr 10)) tint m)
        with (Some (Vint (Int.repr 1024))) in H; inv H
  | H : Cop.sem_binary_operation _ Omul (Vint (Int.repr 2)) tint (Vint (Int.repr 8192)) tint _ = Some _ |- _ =>
      change (Cop.sem_binary_operation ge Omul (Vint (Int.repr 2)) tint (Vint (Int.repr 8192)) tint m)
        with (Some (Vint (Int.repr 16384))) in H; inv H
  | H : Cop.sem_binary_operation _ Odiv (Vint (Int.repr 16384)) tint (Vint (Int.repr 1024)) tint _ = Some _ |- _ =>
      change (Cop.sem_binary_operation ge Odiv (Vint (Int.repr 16384)) tint (Vint (Int.repr 1024)) tint m)
        with (Some (Vint (Int.repr 16))) in H; inv H
  end.
  match goal with
  | H : Cop.sem_binary_operation _ Osub (Vint (Int.repr 16)) tint (Vint (Int.repr 1)) tint _ = Some _ |- _ =>
      change (Cop.sem_binary_operation ge Osub (Vint (Int.repr 16)) tint (Vint (Int.repr 1)) tint m)
        with (Some (Vint (Int.repr 15))) in H; inv H
  end.
  match goal with
  | H : Cop.sem_binary_operation _ Oadd (Vint (Int.repr s)) tshort (Vint (Int.repr 8192)) tint _ = Some _ |- _ =>
      pose proof (sem_add_s16_int _ _ _ _ _ H) as ->; clear H
  end.
  assert (Hadd_eq : Int.add (Int.repr s) (Int.repr 8192) = Int.repr (s + 8192)).
  { rewrite Int.add_signed. rewrite Int.signed_repr, Int.signed_repr
      by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    reflexivity. }
  rewrite Hadd_eq in *.
  match goal with
  | H : Cop.sem_binary_operation _ Odiv (Vint (Int.repr (s + 8192))) tint (Vint (Int.repr 1024)) tint _ = Some _ |- _ =>
      pose proof (sem_div_small_1024 _ (s + 8192) _ _ ltac:(lia) H) as ->; clear H
  end.
  assert (Hcell_rng : 0 <= (s + 8192) / 1024 < 16)
    by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  match goal with
  | H : Cop.sem_binary_operation _ Oand (Vint (Int.repr ((s + 8192) / 1024))) tint (Vint (Int.repr 15)) tint _ = Some _ |- _ =>
      pose proof (sem_and_cell_15 _ _ _ _ Hcell_rng H) as ->; clear H
  end.
  match goal with
  | H : Cop.sem_cast (Vint (Int.repr _)) tint tshort _ = Some _ |- _ =>
      pose proof (sem_cast_int_s16 _ _ _ H) as ->; clear H
  end.
  rewrite OpSurfaceCollision.sign_ext_16_small by lia. reflexivity.
Qed.

Lemma wcp_ptr_add_small : forall a b c,
  0 <= a <= 6500 -> 0 <= b <= 384 -> 0 <= c < 16 ->
  Ptrofs.add (Ptrofs.repr a) (Ptrofs.mul (Ptrofs.repr b) (Ptrofs.of_ints (Int.repr c))) =
  Ptrofs.repr (a + b * c).
Proof.
  intros a b c Ha Hb Hc.
  unfold Ptrofs.of_ints.
  rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  unfold Ptrofs.mul, Ptrofs.add.
  assert (Hbc : 0 <= b * c <= 6144) by nia.
  assert (Hmax : Ptrofs.max_unsigned = 4294967295) by (vm_compute; reflexivity).
  rewrite (Ptrofs.unsigned_repr a) by lia.
  rewrite (Ptrofs.unsigned_repr b) by lia.
  rewrite (Ptrofs.unsigned_repr c) by lia.
  rewrite (Ptrofs.unsigned_repr (b * c)) by lia.
  reflexivity.
Qed.

Lemma sem_add_ptr_arr : forall (ge : genv) b ofs ty sz n k ty_k m w,
  sizeof ge ty = sz ->
  (ty_k = tshort \/ ty_k = tint) ->
  Cop.sem_binary_operation ge Oadd (Vptr b ofs) (tarray ty n) (Vint k) ty_k m = Some w ->
  w = Vptr b (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr sz) (Ptrofs.of_ints k))).
Proof.
  intros ge b ofs ty sz n k ty_k m w Hsz [-> | ->] H;
    [ change (Cop.sem_binary_operation ge Oadd (Vptr b ofs) (tarray ty n) (Vint k) tshort m)
        with (Some (Vptr b (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr (sizeof ge ty)) (Ptrofs.of_ints k))))) in H
    | change (Cop.sem_binary_operation ge Oadd (Vptr b ofs) (tarray ty n) (Vint k) tint m)
        with (Some (Vptr b (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr (sizeof ge ty)) (Ptrofs.of_ints k))))) in H ];
    rewrite Hsz in H; inv H; reflexivity.
Qed.

Lemma wcp_part_ofs_eq : forall cz cx,
  0 <= cz < 16 -> 0 <= cx < 16 ->
  Ptrofs.add
    (Ptrofs.add
      (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 384) (Ptrofs.of_ints (Int.repr cz))))
      (Ptrofs.mul (Ptrofs.repr 24) (Ptrofs.of_ints (Int.repr cx))))
    (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints (Int.repr 2))) =
  Ptrofs.repr (384 * cz + 24 * cx + 16).
Proof.
  intros cz cx Hcz Hcx.
  change Ptrofs.zero with (Ptrofs.repr 0).
  rewrite (wcp_ptr_add_small 0 384 cz ltac:(lia) ltac:(lia) Hcz).
  rewrite (wcp_ptr_add_small (0 + 384 * cz) 24 cx ltac:(lia) ltac:(lia) Hcx).
  rewrite (wcp_ptr_add_small (0 + 384 * cz + 24 * cx) 8 2 ltac:(lia) ltac:(lia) ltac:(lia)).
  f_equal.
Qed.

Lemma wcp_ptrofs_add_unsigned : forall o d,
  0 <= d < 40 ->
  Ptrofs.unsigned o + 40 <= Ptrofs.modulus ->
  Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d)) = Ptrofs.unsigned o + d.
Proof.
  intros o d Hd Ho.
  pose proof (Ptrofs.unsigned_range o) as Hr.
  change Ptrofs.modulus with 4294967296 in Ho, Hr.
  unfold Ptrofs.add.
  rewrite (Ptrofs.unsigned_repr d) by (change Ptrofs.max_unsigned with 4294967295; lia).
  rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia).
  reflexivity.
Qed.

Lemma eval_partition_wall_next :
  forall ge le m sym b_part cz cx v,
    OpSurfaceCollision.cenv_has_sc ge ->
    Genv.find_symbol ge sym = Some b_part ->
    0 <= cz < 16 ->
    0 <= cx < 16 ->
    le ! SC._cellZ = Some (Vint (Int.repr cz)) ->
    le ! SC._cellX = Some (Vint (Int.repr cx)) ->
    eval_expr ge empty_env le m
      (Efield
        (Ederef
          (Ebinop Oadd
            (Ederef
              (Ebinop Oadd
                (Ederef
                  (Ebinop Oadd
                    (Evar sym (tarray (tarray (tarray (Tstruct SC._SurfaceNode noattr) 3) 16) 16))
                    (Etempvar SC._cellZ tshort)
                    (tptr (tarray (tarray (Tstruct SC._SurfaceNode noattr) 3) 16)))
                  (tarray (tarray (Tstruct SC._SurfaceNode noattr) 3) 16))
                (Etempvar SC._cellX tshort)
                (tptr (tarray (Tstruct SC._SurfaceNode noattr) 3)))
              (tarray (Tstruct SC._SurfaceNode noattr) 3))
            (Econst_int (Int.repr 2) tint)
            (tptr (Tstruct SC._SurfaceNode noattr)))
          (Tstruct SC._SurfaceNode noattr)) SC._next
        (tptr (Tstruct SC._SurfaceNode noattr))) v ->
    Mem.loadv Mptr m (Vptr b_part (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some v.
Proof.
  intros ge le m sym b_part cz cx v Hc Hsym Hcz Hcx Hlz Hlx Hev.
  pose proof (wcp_sizeof_sn_ge ge Hc) as Hsz_sn.
  assert (Hsz3 : sizeof ge (tarray (Tstruct SC._SurfaceNode noattr) 3) = 24)
    by (change (sizeof ge (tarray (Tstruct SC._SurfaceNode noattr) 3))
          with (sizeof ge (Tstruct SC._SurfaceNode noattr) * Z.max 0 3); rewrite Hsz_sn; reflexivity).
  assert (Hsz16 : sizeof ge (tarray (tarray (Tstruct SC._SurfaceNode noattr) 3) 16) = 384)
    by (change (sizeof ge (tarray (tarray (Tstruct SC._SurfaceNode noattr) 3) 16))
          with (sizeof ge (tarray (Tstruct SC._SurfaceNode noattr) 3) * Z.max 0 16); rewrite Hsz3; reflexivity).
  inv Hev. cbn [typeof] in *.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ SC._next _) _ _ _ |- _ => inv Hl; [| cbn in *; discriminate] end.
  match goal with Ha : eval_expr _ _ _ _ (Ederef _ (Tstruct SC._SurfaceNode noattr)) _ |- _ => inv Ha end.
  cbn [typeof] in *.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ (Tstruct SC._SurfaceNode noattr)) _ _ _ |- _ => inv Hl end.
  match goal with Hd : deref_loc (Tstruct SC._SurfaceNode noattr) _ _ _ _ _ |- _ =>
    inv Hd; cbn [access_mode] in *; try discriminate end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int (Int.repr 2) tint) _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr 2) tint) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ (tarray (Tstruct SC._SurfaceNode noattr) 3)) _ |- _ => inv He end.
  cbn [typeof] in *.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ (tarray (Tstruct SC._SurfaceNode noattr) 3)) _ _ _ |- _ => inv Hl end.
  match goal with Hd : deref_loc (tarray (Tstruct SC._SurfaceNode noattr) 3) _ _ _ _ _ |- _ =>
    inv Hd; cbn [access_mode] in *; try discriminate end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Etempvar SC._cellX tshort) _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with He : eval_expr _ _ _ _ (Etempvar SC._cellX tshort) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ (tarray (tarray (Tstruct SC._SurfaceNode noattr) 3) 16)) _ |- _ => inv He end.
  cbn [typeof] in *.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ (tarray (tarray (Tstruct SC._SurfaceNode noattr) 3) 16)) _ _ _ |- _ => inv Hl end.
  match goal with Hd : deref_loc (tarray (tarray (Tstruct SC._SurfaceNode noattr) 3) 16) _ _ _ _ _ |- _ =>
    inv Hd; cbn [access_mode] in *; try discriminate end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Etempvar SC._cellZ tshort) _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with He : eval_expr _ _ _ _ (Etempvar SC._cellZ tshort) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with He : eval_expr _ _ _ _ (Evar sym _) _ |- _ => inv He end.
  cbn [typeof] in *.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar sym _) _ _ _ |- _ =>
    inv Hl; [rewrite PTree.gempty in *; discriminate |] end.
  match goal with Hd : deref_loc (tarray (tarray (tarray _ 3) 16) 16) _ _ _ _ _ |- _ =>
    inv Hd; cbn [access_mode] in *; try discriminate end.
  rewrite Hsym, Hlz, Hlx in *. wcp_clean_some.
  cbn [typeof] in *.
  (* Resolve the 3 pointer additions *)
  lazymatch goal with Hbin : Cop.sem_binary_operation _ Oadd (Vptr b_part Ptrofs.zero) (tarray _ 16) (Vint (Int.repr cz)) tshort _ = Some _ |- _ =>
    pose proof (sem_add_ptr_arr _ _ _ _ _ _ _ _ _ _ Hsz16 (or_introl eq_refl) Hbin) as Hpt; clear Hbin;
    injection Hpt as Hloc Hofs; rewrite Hloc, Hofs in *; clear Hloc Hofs end.
  lazymatch goal with Hbin : Cop.sem_binary_operation _ Oadd (Vptr b_part _) (tarray _ 16) (Vint (Int.repr cx)) tshort _ = Some _ |- _ =>
    pose proof (sem_add_ptr_arr _ _ _ _ _ _ _ _ _ _ Hsz3 (or_introl eq_refl) Hbin) as Hpt; clear Hbin;
    injection Hpt as Hloc Hofs; rewrite Hloc, Hofs in *; clear Hloc Hofs end.
  lazymatch goal with Hbin : Cop.sem_binary_operation _ Oadd (Vptr b_part _) (tarray _ 3) (Vint (Int.repr 2)) tint _ = Some _ |- _ =>
    pose proof (sem_add_ptr_arr _ _ _ _ _ _ _ _ _ _ Hsz_sn (or_intror eq_refl) Hbin) as Hpt; clear Hbin;
    injection Hpt as Hloc Hofs; rewrite Hloc, Hofs in *; clear Hloc Hofs end.
  rewrite (wcp_part_ofs_eq cz cx Hcz Hcx) in *.
  (* Field offset _next = 0 *)
  match goal with Ht : Tstruct SC._SurfaceNode noattr = Tstruct _ _ |- _ => inv Ht end.
  match goal with Hco : (genv_cenv ge) ! SC._SurfaceNode = Some ?co,
                  Hfo : field_offset (genv_cenv ge) SC._next (co_members ?co) = OK (_, _) |- _ =>
    pose proof (wcp_fo_sn_next ge Hc co Hco) as Hfo0; rewrite Hfo0 in Hfo; inv Hfo end.
  rewrite Ptrofs.add_zero in *.
  match goal with Hd : deref_loc (tptr _) _ _ _ _ _ |- _ =>
    inv Hd; cbn [access_mode tptr] in *; try discriminate;
    match goal with Hbv : By_value _ = By_value _ |- _ => inv Hbv end end.
  eassumption.
Qed.

(** Core in-bounds prefix/suffix decomposition for `SC.f_find_wall_collisions`
    when `gDynamicSurfacePartition[cz][cx][2].next = Vnullptr`. *)
Lemma exec_fwc_inbounds_to_static_call :
  forall ge m b_cd o_cd b_dyn b_stat b_nc dx0 dy0 dz0 offY rad sx sz v_stat t m' vres,
    OpSurfaceCollision.cenv_has_sc ge ->
    Ptrofs.unsigned o_cd + 40 <= Ptrofs.modulus ->
    b_dyn <> b_cd ->
    b_stat <> b_cd ->
    b_nc <> b_cd ->
    Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol ge SC._gStaticSurfacePartition = Some b_stat ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
    (exists b_fl,
      Genv.find_symbol ge SC._find_wall_collisions_from_list = Some b_fl /\
      Genv.find_funct_ptr ge b_fl = Some (Internal SC.f_find_wall_collisions_from_list)) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 12))) = Some (Vsingle offY) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 16))) = Some (Vsingle rad) ->
    OpSurfaceCollision.f32_to_s16_Z dx0 = Some sx ->
    OpSurfaceCollision.f32_to_s16_Z dz0 = Some sz ->
    -8192 < sx < 8192 ->
    -8192 < sz < 8192 ->
    let cx := (sx + 8192) / 1024 in
    let cz := (sz + 8192) / 1024 in
    Mem.loadv Mptr m (Vptr b_dyn (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some Vnullptr ->
    Mem.loadv Mptr m (Vptr b_stat (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some v_stat ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_wall_collisions)
      [Vptr b_cd o_cd] t m' vres ->
    exists m1 m3 v_stat_res,
      Mem.storev Mint16signed m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) (Vint (Int.repr 0)) = Some m1 /\
      Mem.unchanged_on (fun b _ => b <> b_cd) m m1 /\
      Mem.loadv Mfloat32 m1 (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx0) /\
      Mem.loadv Mfloat32 m1 (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
      Mem.loadv Mfloat32 m1 (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz0) /\
      Mem.loadv Mfloat32 m1 (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 12))) = Some (Vsingle offY) /\
      Mem.loadv Mfloat32 m1 (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 16))) = Some (Vsingle rad) /\
      Mem.loadv Mint16signed m1 (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr 0)) /\
      eval_funcall function_entry2 ge m1 (Internal SC.f_find_wall_collisions_from_list)
        [v_stat; Vptr b_cd o_cd] t m3 (Vint v_stat_res) /\
      vres = Vint v_stat_res /\
      Mem.unchanged_on (fun b _ => b <> b_nc) m3 m'.
Proof.
  intros ge m b_cd o_cd b_dyn b_stat b_nc dx0 dy0 dz0 offY rad sx sz v_stat t m' vres
    Hc Ho Hdyn_neq Hstat_neq Hnc_neq Hsym_dyn Hsym_stat Hsym_nc (b_fl & Hsym_fl & Hfp_fl)
    Ldx Ldy Ldz Loff Lrad Hsx Hsz Hsxb Hszb cx cz Ldyn Lstat Hfun.
  pose proof (OpSurfaceCollision.f32_to_s16_range _ _ Hsx) as Hrx.
  pose proof (OpSurfaceCollision.f32_to_s16_range _ _ Hsz) as Hrz.
  assert (Hcx : 0 <= cx < 16) by (unfold cx; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  assert (Hcz : 0 <= cz < 16) by (unfold cz; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  inv Hfun.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [SC.f_find_wall_collisions fn_vars] in Ha; inv Ha end.
  match goal with Hfl : Mem.free_list _ (blocks_of_env ge empty_env) = Some _ |- _ =>
    cbn [blocks_of_env PTree.elements empty_env PTree.empty PTree.xelements List.map Mem.free_list] in Hfl; inv Hfl end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps SC.f_find_wall_collisions fn_params] in Hb; inv Hb end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [fn_body SC.f_find_wall_collisions] in Hx end.
  cbn [fn_return SC.f_find_wall_collisions] in *.
  (* 1. _numCollisions = 0 *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._numCollisions _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._numCollisions _) _ _ _ _ |- _ =>
    inv Hs; wcp_inv_eexpr; wcp_clean_some end.
  (* 2. _t'7 = colData->x; _x = (s16)_t'7 *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SC._t'7 _) _) _) _ _ _ _ |- _ =>
    inv Hsq;
    [| match goal with Hsq' : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'7 _) _) _ _ _ _ |- _ =>
         inv Hsq'; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
         match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._x _) _ _ _ _ |- _ => inv Hs; contradiction end end] end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'7 _) _) _ _ _ Out_normal |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'7 _) _ _ _ _ |- _ =>
    inv Hs;
    match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply eval_ptr_struct_field in He; [| exact (wcp_fo_wcd_x _ Hc) | reflexivity | rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity];
      rewrite Ldx in He; wcp_clean_some; clear He end end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._x _) _ _ _ _ |- _ =>
    inv Hs; wcp_inv_eexpr; rewrite PTree.gss in *; wcp_clean_some; cbn [typeof] in *;
    match goal with Hc' : Cop.sem_cast (Vsingle dx0) tfloat tshort _ = Some _ |- _ =>
      pose proof (OpSurfaceCollision.sem_cast_f32_to_s16 _ _ _ _ Hsx Hc') as -> end end.
  (* 3. _t'6 = colData->z; _z = (s16)_t'6 *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SC._t'6 _) _) _) _ _ _ _ |- _ =>
    inv Hsq;
    [| match goal with Hsq' : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'6 _) _) _ _ _ _ |- _ =>
         inv Hsq'; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
         match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._z _) _ _ _ _ |- _ => inv Hs; contradiction end end] end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'6 _) _) _ _ _ Out_normal |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'6 _) _ _ _ _ |- _ =>
    inv Hs;
    match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply eval_ptr_struct_field in He; [| exact (wcp_fo_wcd_z _ Hc) | reflexivity | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity];
      rewrite Ldz in He; wcp_clean_some; clear He end end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._z _) _ _ _ _ |- _ =>
    inv Hs; wcp_inv_eexpr; rewrite PTree.gss in *; wcp_clean_some; cbn [typeof] in *;
    match goal with Hc' : Cop.sem_cast (Vsingle dz0) tfloat tshort _ = Some _ |- _ =>
      pose proof (OpSurfaceCollision.sem_cast_f32_to_s16 _ _ _ _ Hsz Hc') as -> end end.
  (* 4. colData->numWalls = 0 *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end] end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
    inv Ha; wcp_inv_eexpr; cbn [typeof] in *;
    match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ SC._numWalls _) _ _ _ |- _ =>
      eapply eval_lvalue_ptr_field in Hlv;
        [| exact (wcp_fo_wcd_numWalls _ Hc) | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity];
      destruct Hlv as (-> & -> & ->) end;
    match goal with Hcs : Cop.sem_cast (Vint (Int.repr 0)) tint tshort _ = Some _ |- _ =>
      pose proof (OpSurfaceCollision.sem_cast_0_s16 _ _ Hcs) as -> end;
    match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      inv Has; cbn [access_mode tshort tfloat tptr] in *; try discriminate;
      match goal with Hbv : By_value _ = By_value _ |- _ => inv Hbv end end end.
  match goal with Hst : Mem.storev Mint16signed ?m_orig (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) (Vint (Int.repr 0)) = Some ?m1 |- _ =>
    rename m1 into m1_nw; rename Hst into Hst_nw;
    assert (Hunch1 : Mem.unchanged_on (fun b _ => b <> b_cd) m_orig m1_nw)
      by (eapply Mem.store_unchanged_on; [exact Hst_nw | intros i _ Hneq; exact (Hneq eq_refl)]) end.
  assert (Ldx1 : Mem.loadv Mfloat32 m1_nw (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx0)).
  { unfold Mem.loadv, Mem.storev in *.
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_nw); [exact Ldx |].
    right. rewrite !wcp_ptrofs_add_unsigned by lia. cbn [size_chunk]. lia. }
  assert (Ldy1 : Mem.loadv Mfloat32 m1_nw (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0)).
  { unfold Mem.loadv, Mem.storev in *.
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_nw); [exact Ldy |].
    right. rewrite !wcp_ptrofs_add_unsigned by lia. cbn [size_chunk]. lia. }
  assert (Ldz1 : Mem.loadv Mfloat32 m1_nw (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz0)).
  { unfold Mem.loadv, Mem.storev in *.
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_nw); [exact Ldz |].
    right. rewrite !wcp_ptrofs_add_unsigned by lia. cbn [size_chunk]. lia. }
  assert (Loff1 : Mem.loadv Mfloat32 m1_nw (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 12))) = Some (Vsingle offY)).
  { unfold Mem.loadv, Mem.storev in *.
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_nw); [exact Loff |].
    right. rewrite !wcp_ptrofs_add_unsigned by lia. cbn [size_chunk]. lia. }
  assert (Lrad1 : Mem.loadv Mfloat32 m1_nw (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 16))) = Some (Vsingle rad)).
  { unfold Mem.loadv, Mem.storev in *.
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_nw); [exact Lrad |].
    right. rewrite !wcp_ptrofs_add_unsigned by lia. cbn [size_chunk]. lia. }
  assert (Lnw1 : Mem.loadv Mint16signed m1_nw (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr 0))).
  { unfold Mem.loadv, Mem.storev in *.
    rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_nw). reflexivity. }
  assert (Ldyn1 : Mem.loadv Mptr m1_nw (Vptr b_dyn (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some Vnullptr)
    by (unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch1 | intros; exact Hdyn_neq | exact Ldyn]).
  assert (Lstat1 : Mem.loadv Mptr m1_nw (Vptr b_stat (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some v_stat)
    by (unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch1 | intros; exact Hstat_neq | exact Lstat]).
  (* 5. OOB guard on _x -> false (in-bounds!) *)
  assert (Hoob_x_f : ((sx <=? -8192) || (8192 <=? sx))%bool = false)
    by (destruct (Z.leb_spec sx (-8192)); [lia |]; destruct (Z.leb_spec 8192 sx); [lia | reflexivity]).
  assert (Hoob_z_f : ((sz <=? -8192) || (8192 <=? sz))%bool = false)
    by (destruct (Z.leb_spec sz (-8192)); [lia |]; destruct (Z.leb_spec 8192 sz); [lia | reflexivity]).
  assert (Hstep_oob : forall le_in id tid vv rest t0 le_o m_o out_o,
    le_in ! id = Some (Vint (Int.repr vv)) ->
    -8192 < vv < 8192 ->
    exec_stmt function_entry2 ge empty_env le_in m1_nw
      (Ssequence
        (Ssequence
          (Sifthenelse (Ebinop Ole (Etempvar id tshort) (Eunop Oneg (Econst_int (Int.repr 8192) tint) tint) tint)
            (Sset tid (Econst_int (Int.repr 1) tint))
            (Sset tid (Ecast (Ebinop Oge (Etempvar id tshort) (Econst_int (Int.repr 8192) tint) tint) tbool)))
          (Sifthenelse (Etempvar tid tint) (Sreturn (Some (Etempvar SC._numCollisions tint))) Sskip))
        rest) t0 le_o m_o out_o ->
    exec_stmt function_entry2 ge empty_env (PTree.set tid (Val.of_bool false) le_in) m1_nw rest t0 le_o m_o out_o).
  { intros le_in id tid vv rest t_ob le_o m_o out_o Hid Hvv Hsq.
    assert (Hbf : ((vv <=? -8192) || (8192 <=? vv))%bool = false)
      by (destruct (Z.leb_spec vv (-8192)); [lia |]; destruct (Z.leb_spec 8192 vv); [lia | reflexivity]).
    assert (Hblk : forall t_ob1 le_ob1 m_ob1 out_ob1,
      exec_stmt function_entry2 ge empty_env le_in m1_nw
        (Ssequence
          (Sifthenelse (Ebinop Ole (Etempvar id tshort) (Eunop Oneg (Econst_int (Int.repr 8192) tint) tint) tint)
            (Sset tid (Econst_int (Int.repr 1) tint))
            (Sset tid (Ecast (Ebinop Oge (Etempvar id tshort) (Econst_int (Int.repr 8192) tint) tint) tbool)))
          (Sifthenelse (Etempvar tid tint) (Sreturn (Some (Etempvar SC._numCollisions tint))) Sskip))
        t_ob1 le_ob1 m_ob1 out_ob1 ->
      t_ob1 = E0 /\ le_ob1 = PTree.set tid (Val.of_bool false) le_in /\ m_ob1 = m1_nw /\ out_ob1 = Out_normal).
    { intros t_ob1 le_ob1 m_ob1 out_ob1 Hinner. inv Hinner.
      - match goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Ole _ _ _) _ _) _ _ _ _ |- _ =>
          destruct (OpSurfaceCollision.exec_oob_guard_s16 _ _ _ _ _ _ _ _ _ _ _ Hid ltac:(lia) Hg)
            as (_ & -> & -> & ->) end.
        rewrite Hbf in *.
        match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar tid tint) _ Sskip) _ _ _ _ |- _ =>
          inv Hi; wcp_inv_eexpr; rewrite PTree.gss in *; wcp_clean_some;
          cbn [typeof] in *;
          match goal with Hbv : Cop.bool_val _ tint _ = Some ?bb |- _ =>
            pose proof (OpSurfaceCollision.bool_val_of_bool_tint false _ _ Hbv) as Hbb; try (is_var bb; subst bb) end;
          match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end end.
        repeat split; reflexivity.
      - match goal with Hg : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Ole _ _ _) _ _) _ _ _ _ |- _ =>
          destruct (OpSurfaceCollision.exec_oob_guard_s16 _ _ _ _ _ _ _ _ _ _ _ Hid ltac:(lia) Hg)
            as (Hn & _) end. contradiction. }
    inv Hsq.
    - match goal with Hb1 : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) _) _ _ _ _,
                      Hb2 : exec_stmt _ _ _ _ _ rest _ _ _ _ |- _ =>
        destruct (Hblk _ _ _ _ Hb1) as (-> & -> & -> & _); rewrite E0_left; exact Hb2 end.
    - match goal with Hb1 : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) _) _ _ _ _ |- _ =>
        destruct (Hblk _ _ _ _ Hb1) as (_ & _ & _ & Hn); contradiction end. }
  match goal with Hx : exec_stmt _ _ _ _ m1_nw _ _ _ _ _ |- _ =>
    eapply (Hstep_oob _ SC._x SC._t'1 sx) in Hx;
      [| repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity | exact Hsxb];
    eapply (Hstep_oob _ SC._z SC._t'2 sz) in Hx;
      [| repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity | exact Hszb] end.
  (* 6. _cellX and _cellZ *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._cellX _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._cellX _) _ _ _ _ |- _ =>
    inv Hs;
    match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply eval_cell_coord in He;
        [| repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity | exact Hsxb];
      rewrite He in *; clear He end end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._cellZ _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._cellZ _) _ _ _ _ |- _ =>
    inv Hs;
    match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply eval_cell_coord in He;
        [| repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity | exact Hszb];
      rewrite He in *; clear He end end.
  (* 7. _node = gDynamicSurfacePartition[cellZ][cellX][2].next -> Vnullptr *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._node _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._node _) _ _ _ _ |- _ =>
    inv Hs;
    match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply eval_partition_wall_next in He;
        [| exact Hc | exact Hsym_dyn | exact Hcz | exact Hcx
         | rewrite PTree.gss; reflexivity
         | rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity];
      rewrite Ldyn1 in He; wcp_clean_some; clear He end end.
  (* 8. _t'3 = find_wall_collisions_from_list(NULL, colData); _numCollisions += _t'3 *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Scall (Some SC._t'3) _ _) _) _) _ _ _ _ |- _ =>
    inv Hsq;
    [| match goal with Hsq' : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some SC._t'3) _ _) _) _ _ _ _ |- _ =>
         inv Hsq'; [| match goal with Hc' : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc'; contradiction end];
         match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._numCollisions _) _ _ _ _ |- _ => inv Hs; contradiction end end] end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some SC._t'3) _ _) _) _ _ _ Out_normal |- _ =>
    inv Hsq; [| match goal with Hc' : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc'; contradiction end] end.
  lazymatch goal with Hcl : exec_stmt _ _ _ _ _ (Scall (Some SC._t'3) _ _) _ _ _ _ |- _ =>
    inv Hcl;
    lazymatch goal with Hef : eval_expr _ _ _ _ (Evar SC._find_wall_collisions_from_list _) _ |- _ =>
      inv Hef; cbn [typeof] in *;
      lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
        inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
      lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [access_mode] in *; try discriminate end;
      rewrite Hsym_fl in *; wcp_clean_some end;
    lazymatch goal with Hel : eval_exprlist _ _ _ _ _ _ _ |- _ =>
      inv Hel; wcp_inv_eexpr;
      lazymatch goal with Hel2 : eval_exprlist _ _ _ _ _ _ _ |- _ =>
        inv Hel2; wcp_inv_eexpr;
        lazymatch goal with Hel3 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hel3 end end end;
    repeat match goal with H : (PTree.set _ _ _) ! _ = Some _ |- _ =>
      first [rewrite PTree.gss in H | rewrite PTree.gso in H by discriminate] end;
    wcp_clean_some; cbn [typeof] in *;
    lazymatch goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [Cop.classify_fun] in Hcf; inv Hcf end;
    repeat match goal with Hc' : Cop.sem_cast _ (tptr _) (tptr _) _ = Some _ |- _ =>
      pose proof (OpSurfaceCollision.cast_ptr_same _ _ _ _ _ Hc') as Hcp; clear Hc';
      rewrite Hcp in *; clear Hcp end;
    lazymatch goal with Hff : Genv.find_funct _ _ = Some _ |- _ =>
      unfold Genv.find_funct in Hff; destruct (Ptrofs.eq_dec _ _); [| congruence]; rewrite Hfp_fl in Hff; inv Hff end;
    lazymatch goal with Hfc : eval_funcall _ _ _ (Internal SC.f_find_wall_collisions_from_list) _ _ _ _ |- _ =>
      destruct (OpSurfaceCollision.op_find_wall_collisions_from_list_nil _ _ _ _ _ _ Hfc) as (Hm_nil & Ht_nil & Hv_nil);
      clear Hfc; rewrite Hm_nil, Ht_nil, Hv_nil in *; clear Hm_nil Ht_nil Hv_nil end end.
  cbn [set_opttemp] in *.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._numCollisions _) _ _ _ _ |- _ =>
    inv Hs; wcp_inv_eexpr;
    repeat match goal with H : (PTree.set _ _ _) ! _ = Some _ |- _ =>
      first [rewrite PTree.gss in H | rewrite PTree.gso in H by discriminate] end;
    wcp_clean_some; cbn [typeof] in *;
    match goal with Hbin : Cop.sem_binary_operation _ Oadd (Vint _) tint (Vint _) tint _ = Some _ |- _ =>
      pose proof (sem_add_int_int _ _ _ _ _ Hbin) as Hadd; clear Hbin; rewrite Hadd in *; clear Hadd end end.
  rewrite Int.add_zero in *.
  (* 9. _node = gStaticSurfacePartition[cellZ][cellX][2].next -> v_stat *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._node _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._node _) _ _ _ _ |- _ =>
    inv Hs;
    match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply eval_partition_wall_next in He;
        [| exact Hc | exact Hsym_stat | exact Hcz | exact Hcx
         | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity
         | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity];
      rewrite Lstat1 in He; wcp_clean_some; clear He end end.
  (* 10. _t'4 = find_wall_collisions_from_list(v_stat, colData); _numCollisions += _t'4 *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Scall (Some SC._t'4) _ _) _) _) _ _ _ _ |- _ =>
    inv Hsq;
    [| match goal with Hsq' : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some SC._t'4) _ _) _) _ _ _ _ |- _ =>
         inv Hsq'; [| match goal with Hc' : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc'; contradiction end];
         match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._numCollisions _) _ _ _ _ |- _ => inv Hs; contradiction end end] end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some SC._t'4) _ _) _) _ _ _ Out_normal |- _ =>
    inv Hsq; [| match goal with Hc' : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc'; contradiction end] end.
  match goal with Hcl : exec_stmt _ _ _ _ _ (Scall (Some SC._t'4) _ _) _ _ _ _ |- _ =>
    inv Hcl;
    match goal with Hef : eval_expr _ _ _ _ (Evar SC._find_wall_collisions_from_list _) _ |- _ =>
      inv Hef; cbn [typeof] in *;
      match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
        inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [access_mode] in *; try discriminate end;
      rewrite Hsym_fl in *; wcp_clean_some end;
    match goal with Hel : eval_exprlist _ _ _ _ _ _ _ |- _ =>
      inv Hel; wcp_inv_eexpr;
      match goal with Hel2 : eval_exprlist _ _ _ _ _ _ _ |- _ =>
        inv Hel2; wcp_inv_eexpr;
        match goal with Hel3 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hel3 end end end;
    repeat match goal with H : (PTree.set _ _ _) ! _ = Some _ |- _ =>
      first [rewrite PTree.gss in H | rewrite PTree.gso in H by discriminate] end;
    wcp_clean_some; cbn [typeof] in *;
    lazymatch goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [Cop.classify_fun] in Hcf; inv Hcf end;
    repeat match goal with Hc' : Cop.sem_cast _ (tptr _) (tptr _) _ = Some _ |- _ =>
      pose proof (OpSurfaceCollision.cast_ptr_same _ _ _ _ _ Hc') as Hcp; clear Hc';
      rewrite Hcp in *; clear Hcp end;
    match goal with Hff : Genv.find_funct _ _ = Some _ |- _ =>
      unfold Genv.find_funct in Hff; destruct (Ptrofs.eq_dec _ _); [| congruence]; rewrite Hfp_fl in Hff; inv Hff end end.
  lazymatch goal with Hfc : eval_funcall _ _ ?m_s (Internal SC.f_find_wall_collisions_from_list) _ ?ts ?m3 ?vs |- _ =>
    rename ts into t_stat; rename m3 into m3_stat; rename vs into v_st; rename Hfc into Hfc_stat end.
  cbn [set_opttemp] in *.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._numCollisions _) _ _ _ _ |- _ =>
    inv Hs; wcp_inv_eexpr;
    repeat match goal with H : (PTree.set _ _ _) ! _ = Some _ |- _ =>
      first [rewrite PTree.gss in H | rewrite PTree.gso in H by discriminate] end;
    wcp_clean_some; cbn [typeof] in * end.
  destruct v_st as [| i_st | | | |];
    try (match goal with Hbin : Cop.sem_binary_operation _ Oadd (Vint _) tint _ tint _ = Some _ |- _ =>
           cbn in Hbin; discriminate end).
  match goal with Hbin : Cop.sem_binary_operation _ Oadd (Vint (Int.repr 0)) tint (Vint i_st) tint _ = Some _ |- _ =>
    pose proof (sem_add_int_int _ _ _ _ _ Hbin) as Hadd; clear Hbin; rewrite Hadd in *; clear Hadd end.
  rewrite Int.add_zero_l in *.
  (* 11. gNumCalls.wall++ *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SC._t'5 _) _) _) _ _ _ _ |- _ =>
    inv Hsq;
    [| match goal with Hsq' : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'5 _) _) _ _ _ _ |- _ =>
         inv Hsq'; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
         match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end end] end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'5 _) _) _ _ _ Out_normal |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'5 _) _ _ _ _ |- _ => inv Hs end.
  lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield (Evar SC._gNumCalls _) SC._wall tshort) _) _ _ _ _ |- _ =>
    inv Ha; cbn [typeof] in *;
    lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Efield (Evar SC._gNumCalls _) SC._wall _) _ _ _ |- _ =>
      inv Hlv; [| cbn in *; discriminate];
      lazymatch goal with Hev : eval_expr _ _ _ _ (Evar SC._gNumCalls _) _ |- _ =>
        inv Hev; cbn [typeof] in *;
        lazymatch goal with Hlv2 : eval_lvalue _ _ _ _ (Evar SC._gNumCalls _) _ _ _ |- _ =>
          inv Hlv2; [rewrite PTree.gempty in *; discriminate |] end;
        lazymatch goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ =>
          inv Hd; cbn [access_mode] in *; try discriminate end end;
      rewrite Hsym_nc in *; wcp_clean_some;
      lazymatch goal with Ht : Tstruct SC._NumTimesCalled noattr = Tstruct _ _ |- _ => inv Ht end;
      lazymatch goal with Hco : (genv_cenv ge) ! SC._NumTimesCalled = Some ?co,
                          Hfo : field_offset (genv_cenv ge) SC._wall (co_members ?co) = OK (_, _) |- _ =>
        rewrite (wcp_fo_ntc_wall ge Hc co Hco) in Hfo; inv Hfo end end;
    lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      inv Has; cbn [access_mode tshort tfloat tptr] in *; try discriminate;
      lazymatch goal with Hbv : By_value _ = By_value _ |- _ => inv Hbv end end end.
  lazymatch goal with Hst : Mem.storev Mint16signed ?m3_s (Vptr b_nc _) _ = Some ?m4 |- _ =>
    assert (Hunch_nc : Mem.unchanged_on (fun b _ => b <> b_nc) m3_s m4)
      by (eapply Mem.store_unchanged_on; [exact Hst | intros i _ Hneq; exact (Hneq eq_refl)]) end.
  (* 12. return _numCollisions *)
  match goal with Hret : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hret end.
  wcp_inv_eexpr.
  repeat match goal with H : (PTree.set _ _ _) ! _ = Some _ |- _ =>
    first [rewrite PTree.gss in H | rewrite PTree.gso in H by discriminate] end.
  wcp_clean_some.
  match goal with Horv : outcome_result_value (Out_return _) _ _ _ |- _ => inv Horv end.
  cbn [typeof] in *.
  lazymatch goal with Hcs : Cop.sem_cast (Vint i_st) tint tint ?mm = Some vres |- _ =>
    change (Cop.sem_cast (Vint i_st) tint tint mm) with (Some (Vint i_st)) in Hcs; inv Hcs end.
  repeat rewrite E0_left in *; repeat rewrite E0_right in *.
  eexists _, _, i_st.
  split; [exact Hst_nw |]. split; [exact Hunch1 |].
  split; [exact Ldx1 |]. split; [exact Ldy1 |]. split; [exact Ldz1 |].
  split; [exact Loff1 |]. split; [exact Lrad1 |]. split; [exact Lnw1 |].
  split; [exact Hfc_stat |]. split; [reflexivity | exact Hunch_nc].
Qed.

(** **FULL OPERATIONAL `eval_funcall` THEOREM FOR `SC.f_find_wall_collisions` (Singleton Hitting Wall)**:
    In-bounds `(sx, sz) ∈ (-8192, 8192)^2`, empty dynamic wall bucket, singleton hitting
    static wall `(b_sn -> b_s -> ws -> Vnullptr)` in spatial cell `(cx, cz)`, `rad <= 200.0f`:
    - `t = E0`, `vres = Vint Int.one`,
    - exact IEEE-754 pushout `(dx1, dz1)` written to `colData->{x, z}`, `colData->y` preserved,
    - `colData->numWalls = 1`, `colData->walls[0] = Vptr b_s Ptrofs.zero`,
    - `Mem.unchanged_on (fun b _ => b <> b_cd /\ b <> b_nc) m m'`. *)
Theorem op_find_wall_collisions_inbounds_singleton :
  forall ge m b_cd o_cd b_dyn b_stat b_nc b_cam b_sn b_s ws dx0 dy0 dz0 offY rad sx sz t m' vres,
    OpSurfaceCollision.cenv_has_sc ge ->
    Ptrofs.unsigned o_cd + 40 <= Ptrofs.modulus ->
    b_dyn <> b_cd ->
    b_stat <> b_cd ->
    b_nc <> b_cd ->
    b_cam <> b_cd ->
    b_sn <> b_cd ->
    b_s <> b_cd ->
    Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol ge SC._gStaticSurfacePartition = Some b_stat ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
    Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
    (exists b_fl,
      Genv.find_symbol ge SC._find_wall_collisions_from_list = Some b_fl /\
      Genv.find_funct_ptr ge b_fl = Some (Internal SC.f_find_wall_collisions_from_list)) ->
    Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 12))) = Some (Vsingle offY) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 16))) = Some (Vsingle rad) ->
    OpSurfaceCollision.f32_to_s16_Z dx0 = Some sx ->
    OpSurfaceCollision.f32_to_s16_Z dz0 = Some sz ->
    -8192 < sx < 8192 ->
    -8192 < sz < 8192 ->
    let cx := (sx + 8192) / 1024 in
    let cz := (sz + 8192) / 1024 in
    Mem.loadv Mptr m (Vptr b_dyn (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some Vnullptr ->
    Mem.loadv Mptr m (Vptr b_stat (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some (Vptr b_sn Ptrofs.zero) ->
    Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 0)) = Some Vnullptr ->
    Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 4)) = Some (Vptr b_s Ptrofs.zero) ->
    wall_surface_in_mem m b_s ws ->
    Float32.cmp Cgt rad WCP_F32_200 = false ->
    wall_surf_hits_f32 ws dx0 (Float32.add dy0 offY) dz0 rad ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_wall_collisions)
      [Vptr b_cd o_cd] t m' vres ->
    let off := f32_wall_offset BinarySingleNaN.mode_NE
                 (ws_nx ws) (ws_ny ws) (ws_nz ws) (ws_oo ws) dx0 (Float32.add dy0 offY) dz0 in
    let dx1 := f32_wall_push_coord BinarySingleNaN.mode_NE dx0 (ws_nx ws) rad off in
    let dz1 := f32_wall_push_coord BinarySingleNaN.mode_NE dz0 (ws_nz ws) rad off in
    t = E0 /\
    vres = Vint Int.one /\
    Mem.unchanged_on (fun b _ => b <> b_cd /\ b <> b_nc) m m' /\
    Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx1) /\
    Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
    Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz1) /\
    Mem.loadv Mint16signed m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr 1)) /\
    Mem.loadv Mptr m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 24))) = Some (Vptr b_s Ptrofs.zero).
Proof.
  intros ge m b_cd o_cd b_dyn b_stat b_nc b_cam b_sn b_s ws dx0 dy0 dz0 offY rad sx sz t m' vres
    Hc Ho Hdyn_neq Hstat_neq Hnc_neq Hcam_neq Hsn_neq Hs_neq
    Hsym_dyn Hsym_stat Hsym_nc Hsym_cam Hfl Lcam Ldx Ldy Ldz Loff Lrad
    Hsx Hsz Hsxb Hszb cx cz Ldyn Lstat Lnext Lsurf Hws Hrad200 Hhit Hfun.
  destruct (exec_fwc_inbounds_to_static_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              Hc Ho Hdyn_neq Hstat_neq Hnc_neq Hsym_dyn Hsym_stat Hsym_nc Hfl
              Ldx Ldy Ldz Loff Lrad Hsx Hsz Hsxb Hszb Ldyn Lstat Hfun)
    as (m1 & m3 & ist & _ & Hunch1 & Ldx1 & Ldy1 & Ldz1 & Loff1 & Lrad1 & Lnw1 & Hfc_s & -> & Hunch3).
  assert (Lcam1 : Mem.loadv Mint16signed m1 (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero))
    by (unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch1 | intros; exact Hcam_neq | exact Lcam]).
  assert (Lnext1 : Mem.loadv Mptr m1 (Vptr b_sn (Ptrofs.repr 0)) = Some Vnullptr)
    by (unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch1 | intros; exact Hsn_neq | exact Lnext]).
  assert (Lsurf1 : Mem.loadv Mptr m1 (Vptr b_sn (Ptrofs.repr 4)) = Some (Vptr b_s Ptrofs.zero))
    by (unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch1 | intros; exact Hsn_neq | exact Lsurf]).
  assert (Hws1 : wall_surface_in_mem m1 b_s ws)
    by (eapply wall_surface_in_mem_unchanged with (P := fun b _ => b <> b_cd); [intros; exact Hs_neq | exact Hunch1 | exact Hws]).
  assert (H04_lt : 0 <= 0 < 4) by lia.
  destruct (op_find_wall_collisions_from_list_singleton_hit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              Hc Ho Hsn_neq Hs_neq Hsym_cam Lcam1 Lnext1 Lsurf1 Hws1 Hrad200 Hhit
              Ldx1 Ldy1 Ldz1 Loff1 Lrad1 H04_lt Lnw1 Hfc_s)
    as (-> & Hres & Hunch2 & Ldx3 & Ldy3 & Ldz3 & Lnw3 & Lw3).
  injection Hres as ->.
  assert (Hunch_all : Mem.unchanged_on (fun b _ => b <> b_cd /\ b <> b_nc) m m').
  { eapply Mem.unchanged_on_trans.
    - eapply Mem.unchanged_on_implies; [exact Hunch1 | intros b _ [H1 _] _; exact H1].
    - eapply Mem.unchanged_on_trans.
      + eapply Mem.unchanged_on_implies; [exact Hunch2 | intros b _ [H1 _] _; exact H1].
      + eapply Mem.unchanged_on_implies; [exact Hunch3 | intros b _ [_ H2] _; exact H2]. }
  assert (Hcd_neq_nc : b_cd <> b_nc) by auto.
  split; [reflexivity |]. split; [reflexivity |]. split; [exact Hunch_all |].
  split; [unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch3 | intros; exact Hcd_neq_nc | exact Ldx3] |].
  split; [unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch3 | intros; exact Hcd_neq_nc | exact Ldy3] |].
  split; [unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch3 | intros; exact Hcd_neq_nc | exact Ldz3] |].
  split; [unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch3 | intros; exact Hcd_neq_nc | exact Lnw3] |].
  change (24 + 4 * 0) with 24 in Lw3.
  unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch3 | intros; exact Hcd_neq_nc | exact Lw3].
Qed.

(** **FULL OPERATIONAL `eval_funcall` THEOREM FOR `SC.f_find_wall_collisions` (General Acyclic Wall List)**:
    For ANY acyclic static wall list `nodes` in spatial cell `(cx, cz)` containing a hitting wall:
    returns `Vint (Int.repr nhits)` with `1 <= nhits <= length nodes`, `1 <= numWalls <= 4`,
    `colData->walls[numWalls - 1] = Vptr b_hit Ptrofs.zero` for some `b_hit` in `nodes`,
    preserves `colData->y`, and `Mem.unchanged_on (fun b _ => b <> b_cd /\ b <> b_nc) m m'`. *)
Theorem op_find_wall_collisions_inbounds_list :
  forall ge m b_cd o_cd b_dyn b_stat b_nc b_cam v_stat nodes dx0 dy0 dz0 offY rad sx sz t m' vres,
    OpSurfaceCollision.cenv_has_sc ge ->
    Ptrofs.unsigned o_cd + 40 <= Ptrofs.modulus ->
    b_dyn <> b_cd ->
    b_stat <> b_cd ->
    b_nc <> b_cd ->
    b_cam <> b_cd ->
    Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol ge SC._gStaticSurfacePartition = Some b_stat ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
    Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
    (exists b_fl,
      Genv.find_symbol ge SC._find_wall_collisions_from_list = Some b_fl /\
      Genv.find_funct_ptr ge b_fl = Some (Internal SC.f_find_wall_collisions_from_list)) ->
    Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz0) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 12))) = Some (Vsingle offY) ->
    Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 16))) = Some (Vsingle rad) ->
    OpSurfaceCollision.f32_to_s16_Z dx0 = Some sx ->
    OpSurfaceCollision.f32_to_s16_Z dz0 = Some sz ->
    -8192 < sx < 8192 ->
    -8192 < sz < 8192 ->
    let cx := (sx + 8192) / 1024 in
    let cz := (sz + 8192) / 1024 in
    Mem.loadv Mptr m (Vptr b_dyn (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some Vnullptr ->
    Mem.loadv Mptr m (Vptr b_stat (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some v_stat ->
    wall_node_list_in_mem m b_cd v_stat nodes ->
    Float32.cmp Cgt rad WCP_F32_200 = false ->
    (exists b_sn b_s ws, In (b_sn, b_s, ws) nodes /\
                         wall_surf_hits_f32 ws dx0 (Float32.add dy0 offY) dz0 rad) ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_wall_collisions)
      [Vptr b_cd o_cd] t m' vres ->
    t = E0 /\
    Mem.unchanged_on (fun b _ => b <> b_cd /\ b <> b_nc) m m' /\
    exists (nhits : Z) (dx' dz' : float32) (b_hit : block),
      1 <= nhits <= Z.of_nat (length nodes) /\
      vres = Vint (Int.repr nhits) /\
      let nw' := Z.min 4 nhits in
      1 <= nw' <= 4 /\
      In b_hit (map (fun p => snd (fst p)) nodes) /\
      Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx') /\
      Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
      Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz') /\
      Mem.loadv Mint16signed m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr nw')) /\
      Mem.loadv Mptr m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * (nw' - 1))))) =
        Some (Vptr b_hit Ptrofs.zero).
Proof.
  intros ge m b_cd o_cd b_dyn b_stat b_nc b_cam v_stat nodes dx0 dy0 dz0 offY rad sx sz t m' vres
    Hc Ho Hdyn_neq Hstat_neq Hnc_neq Hcam_neq
    Hsym_dyn Hsym_stat Hsym_nc Hsym_cam Hfl Lcam Ldx Ldy Ldz Loff Lrad
    Hsx Hsz Hsxb Hszb cx cz Ldyn Lstat Hlst Hrad200 Hany_hit Hfun.
  destruct (exec_fwc_inbounds_to_static_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              Hc Ho Hdyn_neq Hstat_neq Hnc_neq Hsym_dyn Hsym_stat Hsym_nc Hfl
              Ldx Ldy Ldz Loff Lrad Hsx Hsz Hsxb Hszb Ldyn Lstat Hfun)
    as (m1 & m3 & ist & _ & Hunch1 & Ldx1 & Ldy1 & Ldz1 & Loff1 & Lrad1 & Lnw1 & Hfc_s & -> & Hunch3).
  assert (Lcam1 : Mem.loadv Mint16signed m1 (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero))
    by (unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch1 | intros; exact Hcam_neq | exact Lcam]).
  assert (Hlst1 : wall_node_list_in_mem m1 b_cd v_stat nodes)
    by (eapply wall_node_list_unchanged; [exact Hunch1 | exact Hlst]).
  assert (H04_le : 0 <= 0 <= 4) by lia.
  destruct (op_find_wall_collisions_from_list_list_hit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              Hc Ho Hlst1 Ldx1 Ldy1 Ldz1 Loff1 Lrad1 H04_le Lnw1 Hfc_s)
    as (-> & Hunch2 & nhits & dx' & dz' & Hnh & Hres & Ldx3 & Ldy3 & Ldz3 & Lnw3 & Hw3 & Hmust3).
  rewrite Hrad200 in Hmust3.
  pose proof (Hmust3 b_cam Hcam_neq Hsym_cam Lcam1 Hany_hit) as Hge1.
  injection Hres as ->.
  assert (Hmin_pos : Z.min 4 (0 + nhits) > 0) by lia.
  destruct (Hw3 Hmin_pos) as (b_hit & Hin_hit & Lb_hit).
  replace (0 + nhits) with nhits in Lnw3, Lb_hit by lia.
  assert (Hunch_all : Mem.unchanged_on (fun b _ => b <> b_cd /\ b <> b_nc) m m').
  { eapply Mem.unchanged_on_trans.
    - eapply Mem.unchanged_on_implies; [exact Hunch1 | intros b _ [H1 _] _; exact H1].
    - eapply Mem.unchanged_on_trans.
      + eapply Mem.unchanged_on_implies; [exact Hunch2 | intros b _ [H1 _] _; exact H1].
      + eapply Mem.unchanged_on_implies; [exact Hunch3 | intros b _ [_ H2] _; exact H2]. }
  assert (Hcd_neq_nc : b_cd <> b_nc) by auto.
  split; [reflexivity |]. split; [exact Hunch_all |].
  exists nhits, dx', dz', b_hit.
  split; [lia |]. split; [reflexivity |]. split; [lia |]. split; [exact Hin_hit |].
  split; [unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch3 | intros; exact Hcd_neq_nc | exact Ldx3] |].
  split; [unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch3 | intros; exact Hcd_neq_nc | exact Ldy3] |].
  split; [unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch3 | intros; exact Hcd_neq_nc | exact Ldz3] |].
  split; [unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch3 | intros; exact Hcd_neq_nc | exact Lnw3] |].
  unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch3 | intros; exact Hcd_neq_nc | exact Lb_hit].
Qed.

(* ----------------------------------------------------------------------- *)
(* 4b. Operational `eval_funcall` for `M.f_resolve_and_return_wall_collisions` *)
(* ----------------------------------------------------------------------- *)

Lemma eval_lvalue_f32_arr_idx :
  forall ge e le m p k b_pos o_pos b' ofs' bf,
    0 <= k <= 2 ->
    le ! p = Some (Vptr b_pos o_pos) ->
    eval_lvalue ge e le m
      (Ederef (Ebinop Oadd (Etempvar p (tptr tfloat)) (Econst_int (Int.repr k) tint) (tptr tfloat)) tfloat)
      b' ofs' bf ->
    b' = b_pos /\ ofs' = Ptrofs.add o_pos (Ptrofs.repr (4 * k)) /\ bf = Full.
Proof.
  intros ge e le m p k b_pos o_pos b' ofs' bf Hk Hp Hlv.
  inv Hlv.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
  wcp_inv_eexpr. rewrite Hp in *. wcp_clean_some. cbn [typeof] in *.
  match goal with Hbin : Cop.sem_binary_operation _ Oadd (Vptr b_pos o_pos) (tptr tfloat) (Vint (Int.repr k)) tint _ = Some _ |- _ =>
    change (Cop.sem_binary_operation ge Oadd (Vptr b_pos o_pos) (tptr tfloat) (Vint (Int.repr k)) tint m)
      with (Some (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr k)))))) in Hbin;
    inv Hbin end.
  unfold Ptrofs.of_ints.
  rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  unfold Ptrofs.mul.
  rewrite (Ptrofs.unsigned_repr 4) by (change Ptrofs.max_unsigned with 4294967295; lia).
  rewrite (Ptrofs.unsigned_repr k) by (change Ptrofs.max_unsigned with 4294967295; lia).
  repeat split; reflexivity.
Qed.

Lemma eval_f32_arr_idx :
  forall ge e le m p k b_pos o_pos v,
    0 <= k <= 2 ->
    le ! p = Some (Vptr b_pos o_pos) ->
    eval_expr ge e le m
      (Ederef (Ebinop Oadd (Etempvar p (tptr tfloat)) (Econst_int (Int.repr k) tint) (tptr tfloat)) tfloat) v ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr (4 * k)))) = Some v.
Proof.
  intros ge e le m p k b_pos o_pos v Hk Hp Hev.
  inv Hev.
  destruct (eval_lvalue_f32_arr_idx _ _ _ _ _ _ _ _ _ _ _ Hk Hp H) as (-> & -> & ->).
  cbn [typeof] in *.
  match goal with Hd : deref_loc tfloat _ _ _ _ _ |- _ =>
    inv Hd; cbn [access_mode tfloat] in *; try discriminate;
    match goal with Hbv : By_value _ = By_value _ |- _ => inv Hbv end end.
  eassumption.
Qed.

Lemma eval_lvalue_local_wcd_field :
  forall ge e le m fld fty d b_cd b' ofs' bf,
    OpSurfaceCollision.fo_ok_sc ge SC._WallCollisionData fld d ->
    e ! M._collisionData = Some (b_cd, Tstruct M._WallCollisionData noattr) ->
    eval_lvalue ge e le m
      (Efield (Evar M._collisionData (Tstruct M._WallCollisionData noattr)) fld fty) b' ofs' bf ->
    b' = b_cd /\ ofs' = Ptrofs.repr d /\ bf = Full.
Proof.
  intros ge e le m fld fty d b_cd b' ofs' bf Hfo He Hlv.
  inv Hlv; [| cbn in *; discriminate].
  match goal with Hev : eval_expr _ _ _ _ (Evar M._collisionData _) _ |- _ =>
    inv Hev; cbn [typeof] in *;
    match goal with Hl : eval_lvalue _ _ _ _ (Evar M._collisionData _) _ _ _ |- _ =>
      inv Hl; [| rewrite He in *; discriminate] end;
    match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ =>
      inv Hd; cbn [access_mode] in *; try discriminate end end.
  rewrite He in *. wcp_clean_some.
  cbn [typeof] in *.
  match goal with Ht : Tstruct M._WallCollisionData noattr = Tstruct _ _ |- _ => inv Ht end.
  match goal with Hco : (genv_cenv ge) ! _ = Some ?co,
                  Hfo2 : field_offset (genv_cenv ge) fld (co_members ?co) = OK (_, _) |- _ =>
    change M._WallCollisionData with SC._WallCollisionData in Hco;
    rewrite (Hfo co Hco) in Hfo2; inv Hfo2 end.
  rewrite Ptrofs.add_zero_l. repeat split; reflexivity.
Qed.

Lemma eval_local_wcd_field :
  forall ge e le m fld fty ch d b_cd v,
    OpSurfaceCollision.fo_ok_sc ge SC._WallCollisionData fld d ->
    access_mode fty = By_value ch ->
    e ! M._collisionData = Some (b_cd, Tstruct M._WallCollisionData noattr) ->
    eval_expr ge e le m
      (Efield (Evar M._collisionData (Tstruct M._WallCollisionData noattr)) fld fty) v ->
    Mem.loadv ch m (Vptr b_cd (Ptrofs.repr d)) = Some v.
Proof.
  intros ge e le m fld fty ch d b_cd v Hfo Hch He Hev.
  inv Hev.
  destruct (eval_lvalue_local_wcd_field _ _ _ _ _ _ _ _ _ _ _ Hfo He H) as (-> & -> & ->).
  cbn [typeof] in *.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    inv Hd; rewrite Hch in *; cbn [type_is_volatile] in *; try discriminate;
    match goal with Hbv : By_value _ = By_value _ |- _ => inv Hbv end end.
  eassumption.
Qed.

Lemma wcp_load_valid_block : forall ch m b ofs v,
  Mem.loadv ch m (Vptr b ofs) = Some v -> Mem.valid_block m b.
Proof.
  intros ch m b ofs v H.
  eapply Mem.valid_access_valid_block.
  eapply Mem.valid_access_implies; [eapply Mem.load_valid_access; exact H | constructor].
Qed.

Lemma wcp_free_fresh_unchanged :
  forall m m0 m1 m2 b_cd sz (P : block -> Z -> Prop),
    Mem.alloc m 0 sz = (m0, b_cd) ->
    Mem.unchanged_on (fun b ofs => b <> b_cd /\ P b ofs) m0 m1 ->
    Mem.free m1 b_cd 0 sz = Some m2 ->
    Mem.unchanged_on P m m2.
Proof.
  intros m m0 m1 m2 b_cd sz P Hall Hmid Hfree.
  assert (Hfresh : ~ Mem.valid_block m b_cd) by (eapply Mem.fresh_block_alloc; exact Hall).
  assert (H1 : Mem.unchanged_on (fun b ofs => b <> b_cd /\ P b ofs) m m0)
    by (eapply Mem.alloc_unchanged_on; exact Hall).
  assert (H2 : Mem.unchanged_on (fun b ofs => b <> b_cd /\ P b ofs) m1 m2)
    by (eapply Mem.free_unchanged_on; [exact Hfree | intros i _ [Hneq _]; exact (Hneq eq_refl)]).
  assert (Hall_u : Mem.unchanged_on (fun b ofs => b <> b_cd /\ P b ofs) m m2)
    by (eapply Mem.unchanged_on_trans; [exact H1 | eapply Mem.unchanged_on_trans; [exact Hmid | exact H2]]).
  eapply Mem.unchanged_on_implies;
    [exact Hall_u | intros b ofs HP Hvb; split; [intros ->; exact (Hfresh Hvb) | exact HP]].
Qed.

(** Core bridge for `M.f_resolve_and_return_wall_collisions` on `[pos, offset, radius]`:
    allocates stack `collisionData` (`b_cd`, fresh!), copies `pos[0..2]/radius/offset`,
    delegates to `SC.f_find_wall_collisions`, and given ANY post-call specification
    `(res_i <> 0, numWalls = nw' ∈ [1,4], walls[nw'-1] = Vptr b_hit 0, x=dx', y=dy0, z=dz')`,
    writes `(dx', dy0, dz')` back to `pos[0..2]`, frees `b_cd`, and returns `Vptr b_hit Ptrofs.zero`! *)
Lemma exec_rwr_with_fwc_spec :
  forall ge m b_pos o_pos dx0 dy0 dz0 offY rad b_nc t m' vres
         (Spec : block -> mem -> Z -> float32 -> float32 -> block -> mem -> Prop),
    OpSurfaceCollision.cenv_has_sc ge ->
    Ptrofs.unsigned o_pos + 12 <= Ptrofs.modulus ->
    b_nc <> b_pos ->
    (exists b_fwc,
      Genv.find_symbol ge M._find_wall_collisions = Some b_fwc /\
      Genv.find_funct_ptr ge b_fwc = Some (Internal SC.f_find_wall_collisions)) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx0) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz0) ->
    (forall b_cd m_pre t_c m_post v_c,
      ~ Mem.valid_block m b_cd ->
      Mem.unchanged_on (fun b _ => b <> b_cd) m m_pre ->
      Mem.loadv Mfloat32 m_pre (Vptr b_cd (Ptrofs.repr 0)) = Some (Vsingle dx0) ->
      Mem.loadv Mfloat32 m_pre (Vptr b_cd (Ptrofs.repr 4)) = Some (Vsingle dy0) ->
      Mem.loadv Mfloat32 m_pre (Vptr b_cd (Ptrofs.repr 8)) = Some (Vsingle dz0) ->
      Mem.loadv Mfloat32 m_pre (Vptr b_cd (Ptrofs.repr 12)) = Some (Vsingle offY) ->
      Mem.loadv Mfloat32 m_pre (Vptr b_cd (Ptrofs.repr 16)) = Some (Vsingle rad) ->
      eval_funcall function_entry2 ge m_pre (Internal SC.f_find_wall_collisions)
        [Vptr b_cd Ptrofs.zero] t_c m_post v_c ->
      t_c = E0 /\
      Mem.unchanged_on (fun b _ => b <> b_cd /\ b <> b_nc) m_pre m_post /\
      exists (nh : Z) (nw' : Z) (dx' dz' : float32) (b_hit : block),
        1 <= nh < Int.modulus /\
        v_c = Vint (Int.repr nh) /\
        1 <= nw' <= 4 /\
        Mem.loadv Mfloat32 m_post (Vptr b_cd (Ptrofs.repr 0)) = Some (Vsingle dx') /\
        Mem.loadv Mfloat32 m_post (Vptr b_cd (Ptrofs.repr 4)) = Some (Vsingle dy0) /\
        Mem.loadv Mfloat32 m_post (Vptr b_cd (Ptrofs.repr 8)) = Some (Vsingle dz') /\
        Mem.loadv Mint16signed m_post (Vptr b_cd (Ptrofs.repr 22)) = Some (Vint (Int.repr nw')) /\
        Mem.loadv Mptr m_post (Vptr b_cd (Ptrofs.repr (24 + 4 * (nw' - 1)))) = Some (Vptr b_hit Ptrofs.zero) /\
        Spec b_cd m_post nw' dx' dz' b_hit m_post) ->
    eval_funcall function_entry2 ge m (Internal M.f_resolve_and_return_wall_collisions)
      [Vptr b_pos o_pos; Vsingle offY; Vsingle rad] t m' vres ->
    t = E0 /\
    Mem.unchanged_on (fun b _ => b <> b_pos /\ b <> b_nc) m m' /\
    exists (b_cd : block) (m_post : mem) (nw' : Z) (dx' dz' : float32) (b_hit : block),
      vres = Vptr b_hit Ptrofs.zero /\
      Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx') /\
      Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
      Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz') /\
      Spec b_cd m_post nw' dx' dz' b_hit m_post.
Proof.
  intros ge m b_pos o_pos dx0 dy0 dz0 offY rad b_nc t m' vres Spec
    Hc Ho Hnc_pos (b_fwc & Hsym_fwc & Hfp_fwc) Lp0 Lp1 Lp2 Hfwc_spec Hfun.
  pose proof (wcp_sizeof_wcd_ge ge Hc) as Hsz_wcd.
  inv Hfun.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [M.f_resolve_and_return_wall_collisions fn_vars] in Ha;
    inv Ha;
    match goal with Ha2 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha2 end end.
  lazymatch goal with Hall : Mem.alloc m 0 _ = (?m0, ?b0) |- _ =>
    change M._WallCollisionData with SC._WallCollisionData in Hall;
    rewrite Hsz_wcd in Hall;
    rename b0 into b_cd; rename Hall into Hall_cd end.
  assert (Hfresh_cd : ~ Mem.valid_block m b_cd) by (eapply Mem.fresh_block_alloc; exact Hall_cd).
  assert (Hpos_neq_cd : b_pos <> b_cd).
  { intros ->. exact (Hfresh_cd (wcp_load_valid_block _ _ _ _ _ Lp0)). }
  pose proof (Mem.alloc_unchanged_on (fun _ _ => True) _ _ _ _ _ Hall_cd) as Hunch_alloc.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps M.f_resolve_and_return_wall_collisions fn_params] in Hb; inv Hb end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [fn_body M.f_resolve_and_return_wall_collisions] in Hx end.
  cbn [fn_return M.f_resolve_and_return_wall_collisions] in *.
  set (e_cd := PTree.set M._collisionData (b_cd, Tstruct M._WallCollisionData noattr) empty_env) in *.
  assert (He_cd : e_cd ! M._collisionData = Some (b_cd, Tstruct M._WallCollisionData noattr))
    by (unfold e_cd; rewrite PTree.gss; reflexivity).
  (* Step 1: _wall = NULL *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset M._wall _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset M._wall _) _ _ _ _ |- _ => inv Hs; wcp_inv_eexpr; wcp_clean_some end.
  (* Step 2: collisionData.x = pos[0] *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset M._t'8 _) _) _) _ _ _ _ |- _ =>
    inv Hsq;
    [| match goal with Hsq' : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'8 _) _) _ _ _ _ |- _ =>
         inv Hsq'; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
         match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end end] end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'8 _) _) _ _ _ Out_normal |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset M._t'8 _) _ _ _ _ |- _ =>
    inv Hs;
    lazymatch goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply eval_f32_arr_idx in He; [| lia | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity];
      change (4 * 0) with 0 in He;
      pose proof Lp0 as Lp0_0; unfold Mem.loadv in Lp0_0, He;
      eapply Mem.load_unchanged_on in Lp0_0; [| exact Hunch_alloc | intros; exact I];
      rewrite Lp0_0 in He; wcp_clean_some; try clear He end end.
  lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
    inv Ha; wcp_inv_eexpr; rewrite PTree.gss in *; wcp_clean_some; cbn [typeof] in *;
    lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Efield _ M._x _) _ _ _ |- _ =>
      destruct (eval_lvalue_local_wcd_field _ _ _ _ _ _ _ _ _ _ _ (wcp_fo_wcd_x _ Hc) He_cd Hlv) as (-> & -> & ->) end;
    lazymatch goal with Hcs : Cop.sem_cast (Vsingle dx0) tfloat tfloat ?mc = Some _ |- _ =>
      change (Cop.sem_cast (Vsingle dx0) tfloat tfloat mc) with (Some (Vsingle dx0)) in Hcs; inv Hcs end;
    lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      inv Has; cbn [access_mode tshort tfloat tptr] in *; try discriminate;
      lazymatch goal with Hbv : By_value _ = By_value _ |- _ => inv Hbv end end end.
  lazymatch goal with Hst : Mem.storev Mfloat32 _ (Vptr b_cd (Ptrofs.repr 0)) (Vsingle dx0) = Some _ |- _ =>
    rename Hst into Hst_x end.
  pose proof (Mem.store_unchanged_on (fun b _ => b <> b_cd) _ _ _ _ _ _ Hst_x (fun _ _ Hneq => Hneq eq_refl)) as Hunch_01.
  (* Step 3: collisionData.y = pos[1] *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset M._t'7 _) _) _) _ _ _ _ |- _ =>
    inv Hsq;
    [| match goal with Hsq' : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'7 _) _) _ _ _ _ |- _ =>
         inv Hsq'; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
         match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end end] end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'7 _) _) _ _ _ Out_normal |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset M._t'7 _) _ _ _ _ |- _ =>
    inv Hs;
    lazymatch goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply eval_f32_arr_idx in He; [| lia | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity];
      change (4 * 1) with 4 in He;
      pose proof Lp1 as Lp1_1; unfold Mem.loadv in Lp1_1;
      eapply Mem.load_unchanged_on in Lp1_1; [| exact Hunch_alloc | intros; exact I];
      eapply Mem.load_unchanged_on in Lp1_1; [| exact Hunch_01 | intros; exact Hpos_neq_cd];
      unfold Mem.loadv in He; rewrite Lp1_1 in He; wcp_clean_some; try clear He end end.
  lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
    inv Ha; wcp_inv_eexpr; rewrite PTree.gss in *; wcp_clean_some; cbn [typeof] in *;
    lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Efield _ M._y _) _ _ _ |- _ =>
      destruct (eval_lvalue_local_wcd_field _ _ _ _ _ _ _ _ _ _ _ (wcp_fo_wcd_y _ Hc) He_cd Hlv) as (-> & -> & ->) end;
    lazymatch goal with Hcs : Cop.sem_cast (Vsingle dy0) tfloat tfloat ?mc = Some _ |- _ =>
      change (Cop.sem_cast (Vsingle dy0) tfloat tfloat mc) with (Some (Vsingle dy0)) in Hcs; inv Hcs end;
    lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      inv Has; cbn [access_mode tshort tfloat tptr] in *; try discriminate;
      lazymatch goal with Hbv : By_value _ = By_value _ |- _ => inv Hbv end end end.
  lazymatch goal with Hst : Mem.storev Mfloat32 _ (Vptr b_cd (Ptrofs.repr 4)) (Vsingle dy0) = Some _ |- _ =>
    rename Hst into Hst_y end.
  pose proof (Mem.store_unchanged_on (fun b _ => b <> b_cd) _ _ _ _ _ _ Hst_y (fun _ _ Hneq => Hneq eq_refl)) as Hunch_12.
  (* Step 4: collisionData.z = pos[2] *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset M._t'6 _) _) _) _ _ _ _ |- _ =>
    inv Hsq;
    [| match goal with Hsq' : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'6 _) _) _ _ _ _ |- _ =>
         inv Hsq'; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
         match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end end] end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'6 _) _) _ _ _ Out_normal |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset M._t'6 _) _ _ _ _ |- _ =>
    inv Hs;
    lazymatch goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply eval_f32_arr_idx in He; [| lia | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity];
      change (4 * 2) with 8 in He;
      pose proof Lp2 as Lp2_2; unfold Mem.loadv in Lp2_2;
      eapply Mem.load_unchanged_on in Lp2_2; [| exact Hunch_alloc | intros; exact I];
      eapply Mem.load_unchanged_on in Lp2_2; [| exact Hunch_01 | intros; exact Hpos_neq_cd];
      eapply Mem.load_unchanged_on in Lp2_2; [| exact Hunch_12 | intros; exact Hpos_neq_cd];
      unfold Mem.loadv in He; rewrite Lp2_2 in He; wcp_clean_some; try clear He end end.
  lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
    inv Ha; wcp_inv_eexpr; rewrite PTree.gss in *; wcp_clean_some; cbn [typeof] in *;
    lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Efield _ M._z _) _ _ _ |- _ =>
      destruct (eval_lvalue_local_wcd_field _ _ _ _ _ _ _ _ _ _ _ (wcp_fo_wcd_z _ Hc) He_cd Hlv) as (-> & -> & ->) end;
    lazymatch goal with Hcs : Cop.sem_cast (Vsingle dz0) tfloat tfloat ?mc = Some _ |- _ =>
      change (Cop.sem_cast (Vsingle dz0) tfloat tfloat mc) with (Some (Vsingle dz0)) in Hcs; inv Hcs end;
    lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      inv Has; cbn [access_mode tshort tfloat tptr] in *; try discriminate;
      lazymatch goal with Hbv : By_value _ = By_value _ |- _ => inv Hbv end end end.
  lazymatch goal with Hst : Mem.storev Mfloat32 _ (Vptr b_cd (Ptrofs.repr 8)) (Vsingle dz0) = Some _ |- _ =>
    rename Hst into Hst_z end.
  pose proof (Mem.store_unchanged_on (fun b _ => b <> b_cd) _ _ _ _ _ _ Hst_z (fun _ _ Hneq => Hneq eq_refl)) as Hunch_23.
  (* Step 5: collisionData.radius = radius *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end] end.
  lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
    inv Ha; wcp_inv_eexpr;
    repeat match goal with H : (PTree.set _ _ _) ! _ = Some _ |- _ =>
      first [rewrite PTree.gss in H | rewrite PTree.gso in H by discriminate] end;
    wcp_clean_some; cbn [typeof] in *;
    lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Efield _ M._radius _) _ _ _ |- _ =>
      destruct (eval_lvalue_local_wcd_field _ _ _ _ _ _ _ _ _ _ _ (wcp_fo_wcd_radius _ Hc) He_cd Hlv) as (-> & -> & ->) end;
    lazymatch goal with Hcs : Cop.sem_cast (Vsingle rad) tfloat tfloat ?mc = Some _ |- _ =>
      change (Cop.sem_cast (Vsingle rad) tfloat tfloat mc) with (Some (Vsingle rad)) in Hcs; inv Hcs end;
    lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      inv Has; cbn [access_mode tshort tfloat tptr] in *; try discriminate;
      lazymatch goal with Hbv : By_value _ = By_value _ |- _ => inv Hbv end end end.
  lazymatch goal with Hst : Mem.storev Mfloat32 _ (Vptr b_cd (Ptrofs.repr 16)) (Vsingle rad) = Some _ |- _ =>
    rename Hst into Hst_r end.
  pose proof (Mem.store_unchanged_on (fun b _ => b <> b_cd) _ _ _ _ _ _ Hst_r (fun _ _ Hneq => Hneq eq_refl)) as Hunch_34.
  (* Step 6: collisionData.offsetY = offset *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end] end.
  lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
    inv Ha; wcp_inv_eexpr;
    repeat match goal with H : (PTree.set _ _ _) ! _ = Some _ |- _ =>
      first [rewrite PTree.gss in H | rewrite PTree.gso in H by discriminate] end;
    wcp_clean_some; cbn [typeof] in *;
    lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Efield _ M._offsetY _) _ _ _ |- _ =>
      destruct (eval_lvalue_local_wcd_field _ _ _ _ _ _ _ _ _ _ _ (wcp_fo_wcd_offsetY _ Hc) He_cd Hlv) as (-> & -> & ->) end;
    lazymatch goal with Hcs : Cop.sem_cast (Vsingle offY) tfloat tfloat ?mc = Some _ |- _ =>
      change (Cop.sem_cast (Vsingle offY) tfloat tfloat mc) with (Some (Vsingle offY)) in Hcs; inv Hcs end;
    lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      inv Has; cbn [access_mode tshort tfloat tptr] in *; try discriminate;
      lazymatch goal with Hbv : By_value _ = By_value _ |- _ => inv Hbv end end end.
  lazymatch goal with Hst : Mem.storev Mfloat32 _ (Vptr b_cd (Ptrofs.repr 12)) (Vsingle offY) = Some ?m5 |- _ =>
    rename Hst into Hst_o;
    pose proof (Mem.store_unchanged_on (fun b _ => b <> b_cd) _ _ _ _ _ _ Hst_o (fun _ _ Hneq => Hneq eq_refl)) as Hunch_45;
    pose proof (Mem.unchanged_on_trans _ _ _ _ Hunch_01
                  (Mem.unchanged_on_trans _ _ _ _ Hunch_12
                    (Mem.unchanged_on_trans _ _ _ _ Hunch_23
                      (Mem.unchanged_on_trans _ _ _ _ Hunch_34 Hunch_45)))) as Hunch_05;
    pose proof (Mem.unchanged_on_trans _ _ _ _
                  (Mem.unchanged_on_implies (fun _ _ => True) (fun b _ => b <> b_cd) _ _ Hunch_alloc (fun _ _ _ _ => I))
                  Hunch_05) as Hunch_m5;
    assert (L5_o : Mem.loadv Mfloat32 m5 (Vptr b_cd (Ptrofs.repr 12)) = Some (Vsingle offY))
      by (unfold Mem.loadv, Mem.storev in *; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_o); reflexivity);
    assert (L5_r : Mem.loadv Mfloat32 m5 (Vptr b_cd (Ptrofs.repr 16)) = Some (Vsingle rad))
      by (unfold Mem.loadv, Mem.storev in *;
          rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_o);
            [rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_r); reflexivity
            | right; rewrite !Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); cbn [size_chunk]; lia]);
    assert (L5_z : Mem.loadv Mfloat32 m5 (Vptr b_cd (Ptrofs.repr 8)) = Some (Vsingle dz0))
      by (unfold Mem.loadv, Mem.storev in *;
          rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_o), (Mem.load_store_other _ _ _ _ _ _ Hst_r);
            try (right; rewrite !Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); cbn [size_chunk]; lia);
          rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_z); reflexivity);
    assert (L5_y : Mem.loadv Mfloat32 m5 (Vptr b_cd (Ptrofs.repr 4)) = Some (Vsingle dy0))
      by (unfold Mem.loadv, Mem.storev in *;
          rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_o), (Mem.load_store_other _ _ _ _ _ _ Hst_r),
                  (Mem.load_store_other _ _ _ _ _ _ Hst_z);
            try (right; rewrite !Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); cbn [size_chunk]; lia);
          rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_y); reflexivity);
    assert (L5_x : Mem.loadv Mfloat32 m5 (Vptr b_cd (Ptrofs.repr 0)) = Some (Vsingle dx0))
      by (unfold Mem.loadv, Mem.storev in *;
          rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_o), (Mem.load_store_other _ _ _ _ _ _ Hst_r),
                  (Mem.load_store_other _ _ _ _ _ _ Hst_z), (Mem.load_store_other _ _ _ _ _ _ Hst_y);
            try (right; rewrite !Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); cbn [size_chunk]; lia);
          rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_x); reflexivity) end.
  (* Step 7: _t'1 = find_wall_collisions(&collisionData); if (_t'1) { wall = collisionData.walls[numWalls - 1]; } *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Scall (Some M._t'1) _ _) _) _) _ _ _ _ |- _ =>
    inv Hsq;
    [| match goal with Hsq' : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some M._t'1) _ _) _) _ _ _ _ |- _ =>
         inv Hsq'; [| match goal with Hc' : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc'; contradiction end];
         match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ =>
           inv Hi;
           match goal with Hb : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
             destruct bb;
             [match goal with Hsq'' : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'5 _) (Sset M._wall _)) _ _ _ _ |- _ =>
                inv Hsq''; [match goal with Hs : exec_stmt _ _ _ _ _ (Sset M._wall _) _ _ _ _ |- _ => inv Hs; contradiction end
                           | match goal with Hs : exec_stmt _ _ _ _ _ (Sset M._t'5 _) _ _ _ _ |- _ => inv Hs; contradiction end] end
             | inv Hb; contradiction] end end end] end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some M._t'1) _ _) _) _ _ _ Out_normal |- _ =>
    inv Hsq; [| match goal with Hc' : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc'; contradiction end] end.
  lazymatch goal with Hcl : exec_stmt _ _ _ _ _ (Scall (Some M._t'1) _ _) _ _ _ _ |- _ =>
    inv Hcl;
    lazymatch goal with Hef : eval_expr _ _ _ _ (Evar M._find_wall_collisions _) _ |- _ =>
      inv Hef; cbn [typeof] in *;
      lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
        inv Hl; [unfold e_cd in *; rewrite PTree.gso in * by discriminate; rewrite PTree.gempty in *; discriminate |] end;
      lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [access_mode] in *; try discriminate end;
      rewrite Hsym_fwc in *; wcp_clean_some end;
    lazymatch goal with Hel : eval_exprlist _ _ _ _ _ _ _ |- _ =>
      inv Hel;
      lazymatch goal with Hea : eval_expr _ _ _ _ (Eaddrof (Evar M._collisionData _) _) _ |- _ =>
        inv Hea; [| match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end];
        lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar M._collisionData _) _ _ _ |- _ =>
          inv Hl; [| rewrite He_cd in *; discriminate] end;
        rewrite He_cd in *;
        lazymatch goal with H : Some (b_cd, _) = Some (_, _) |- _ =>
          injection H as Hloc; rewrite <- Hloc in *; clear H Hloc end end;
      lazymatch goal with Hel2 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hel2 end end;
    cbn [typeof] in *;
    lazymatch goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [Cop.classify_fun] in Hcf; inv Hcf end;
    lazymatch goal with Hcs : Cop.sem_cast (Vptr b_cd Ptrofs.zero) (tptr _) (tptr _) _ = Some _ |- _ =>
      pose proof (OpSurfaceCollision.cast_ptr_same _ _ _ _ _ Hcs) as Hcp; clear Hcs;
      rewrite Hcp in *; clear Hcp end;
    lazymatch goal with Hff : Genv.find_funct _ _ = Some _ |- _ =>
      unfold Genv.find_funct in Hff; destruct (Ptrofs.eq_dec _ _); [| congruence]; rewrite Hfp_fwc in Hff; inv Hff end end.
  lazymatch goal with Hfc : eval_funcall _ _ ?m5 (Internal SC.f_find_wall_collisions) _ ?tc ?mp ?vc |- _ =>
    destruct (Hfwc_spec b_cd m5 tc mp vc Hfresh_cd Hunch_m5 L5_x L5_y L5_z L5_o L5_r Hfc)
      as (Htc_eq & Hunch_56 & nh & nw' & dx' & dz' & b_hit & Hnh & Hvc_eq & Hnw' &
          Lp6_x & Lp6_y & Lp6_z & Lp6_nw & Lp6_w & Hspec_ok);
    rewrite Htc_eq, Hvc_eq in *; clear Htc_eq Hvc_eq end.
  cbn [set_opttemp] in *.
  (* if (_t'1) is TRUE because 1 <= nh < Int.modulus *)
  lazymatch goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar M._t'1 tint) _ Sskip) _ _ _ _ |- _ =>
    inv Hi; wcp_inv_eexpr; rewrite PTree.gss in *; wcp_clean_some; cbn [typeof] in *;
    lazymatch goal with Hbv : Cop.bool_val (Vint (Int.repr nh)) tint ?mc = Some ?bb |- _ =>
      change (Cop.bool_val (Vint (Int.repr nh)) tint mc)
        with (Some (negb (Int.eq (Int.repr nh) Int.zero))) in Hbv;
      assert (Hnz : Int.eq (Int.repr nh) Int.zero = false)
        by (apply Int.eq_false; intro Heq; apply (f_equal Int.unsigned) in Heq;
            change Int.modulus with 4294967296 in Hnh;
            rewrite Int.unsigned_repr, Int.unsigned_zero in Heq by (change Int.max_unsigned with 4294967295; lia); lia);
      rewrite Hnz in Hbv; cbn [negb] in Hbv; inv Hbv end end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'5 _) (Sset M._wall _)) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset M._t'5 _) _ _ _ _ |- _ =>
    inv Hs;
    lazymatch goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      pose proof (eval_local_wcd_field _ _ _ _ _ tshort Mint16signed _ _ _ (wcp_fo_wcd_numWalls _ Hc) eq_refl He_cd He) as Hld; clear He;
      rewrite Lp6_nw in Hld; wcp_clean_some end end.
  lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset M._wall _) _ _ _ _ |- _ =>
    inv Hs;
    lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
      inv He;
      lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv end;
      lazymatch goal with Heb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
        inv Heb; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end;
      lazymatch goal with Hef : eval_expr _ _ _ _ (Efield _ M._walls _) _ |- _ =>
        inv Hef; cbn [typeof] in *;
        lazymatch goal with Hlv2 : eval_lvalue _ _ _ _ (Efield _ M._walls _) _ _ _ |- _ =>
          destruct (eval_lvalue_local_wcd_field _ _ _ _ _ _ _ _ _ _ _ (wcp_fo_wcd_walls _ Hc) He_cd Hlv2) as (-> & -> & ->) end;
        lazymatch goal with Hd : deref_loc (tarray _ 4) _ _ _ _ _ |- _ => inv Hd; cbn [access_mode] in *; try discriminate end end;
      wcp_inv_eexpr; rewrite PTree.gss in *; wcp_clean_some; cbn [typeof] in *;
      lazymatch goal with Hsub : Cop.sem_binary_operation _ Osub (Vint (Int.repr nw')) tshort (Vint (Int.repr 1)) tint ?mc = Some _ |- _ =>
        change (Cop.sem_binary_operation ge Osub (Vint (Int.repr nw')) tshort (Vint (Int.repr 1)) tint mc)
          with (Some (Vint (Int.sub (Int.repr nw') (Int.repr 1)))) in Hsub; inv Hsub end;
      assert (Hsub_eq : Int.sub (Int.repr nw') (Int.repr 1) = Int.repr (nw' - 1))
        by (rewrite Int.sub_signed, !Int.signed_repr
              by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia); reflexivity);
      rewrite Hsub_eq in *;
      lazymatch goal with Hadd : Cop.sem_binary_operation _ Oadd (Vptr b_cd (Ptrofs.repr 24)) (tarray _ 4) (Vint (Int.repr (nw' - 1))) tint _ = Some _ |- _ =>
        pose proof (sem_add_ptr_arr ge _ _ (tptr (Tstruct M._Surface noattr)) 4 4 _ _ _ _ eq_refl (or_intror eq_refl) Hadd) as Hpt; clear Hadd;
        injection Hpt as Hloc Hofs; rewrite Hloc, Hofs in *; clear Hloc Hofs end;
      rewrite (ptrofs_add_mul_small 24 4 (nw' - 1) ltac:(lia) ltac:(lia) ltac:(lia)) in *;
      lazymatch goal with Hd : deref_loc (tptr _) _ _ _ _ _ |- _ =>
        inv Hd; cbn [access_mode tptr] in *; try discriminate;
        lazymatch goal with Hbv : By_value _ = By_value _ |- _ => inv Hbv end end;
      rewrite Lp6_w in *; wcp_clean_some end end.
  (* Step 8: pos[0] = collisionData.x *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset M._t'4 _) _) _) _ _ _ _ |- _ =>
    inv Hsq;
    [| match goal with Hsq' : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'4 _) _) _ _ _ _ |- _ =>
         inv Hsq'; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
         match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end end] end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'4 _) _) _ _ _ Out_normal |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset M._t'4 _) _ _ _ _ |- _ =>
    inv Hs;
    lazymatch goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      pose proof (eval_local_wcd_field _ _ _ _ _ tfloat Mfloat32 _ _ _ (wcp_fo_wcd_x _ Hc) eq_refl He_cd He) as Hld; clear He;
      rewrite Lp6_x in Hld; wcp_clean_some end end.
  lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
    inv Ha; wcp_inv_eexpr; rewrite PTree.gss in *; wcp_clean_some; cbn [typeof] in *;
    lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ tfloat) _ _ _ |- _ =>
      eapply eval_lvalue_f32_arr_idx in Hlv;
        [| lia | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity];
      destruct Hlv as (-> & -> & ->) end;
    change (4 * 0) with 0 in *;
    lazymatch goal with Hcs : Cop.sem_cast (Vsingle dx') tfloat tfloat ?mc = Some _ |- _ =>
      change (Cop.sem_cast (Vsingle dx') tfloat tfloat mc) with (Some (Vsingle dx')) in Hcs; inv Hcs end;
    lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      inv Has; cbn [access_mode tshort tfloat tptr] in *; try discriminate;
      lazymatch goal with Hbv : By_value _ = By_value _ |- _ => inv Hbv end end end.
  lazymatch goal with Hst : Mem.storev Mfloat32 _ (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) (Vsingle dx') = Some _ |- _ =>
    rename Hst into Hst_p0 end.
  pose proof (Mem.store_unchanged_on (fun b _ => b <> b_pos) _ _ _ _ _ _ Hst_p0 (fun _ _ Hneq => Hneq eq_refl)) as Hunch_67.
  (* Step 9: pos[1] = collisionData.y *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset M._t'3 _) _) _) _ _ _ _ |- _ =>
    inv Hsq;
    [| match goal with Hsq' : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'3 _) _) _ _ _ _ |- _ =>
         inv Hsq'; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
         match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end end] end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'3 _) _) _ _ _ Out_normal |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset M._t'3 _) _ _ _ _ |- _ =>
    inv Hs;
    lazymatch goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      pose proof (eval_local_wcd_field _ _ _ _ _ tfloat Mfloat32 _ _ _ (wcp_fo_wcd_y _ Hc) eq_refl He_cd He) as Hld; clear He;
      pose proof Lp6_y as Lp7_y; cbn [Mem.loadv] in Lp7_y, Hld;
      eapply Mem.load_unchanged_on in Lp7_y; [| exact Hunch_67 | intros; exact (not_eq_sym Hpos_neq_cd)];
      pose proof (eq_trans (eq_sym Lp7_y) Hld) as Hld_eq; clear Hld Lp7_y; wcp_clean_some end end.
  lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
    inv Ha; wcp_inv_eexpr; rewrite PTree.gss in *; wcp_clean_some; cbn [typeof] in *;
    lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ tfloat) _ _ _ |- _ =>
      eapply eval_lvalue_f32_arr_idx in Hlv;
        [| lia | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity];
      destruct Hlv as (-> & -> & ->) end;
    change (4 * 1) with 4 in *;
    lazymatch goal with Hcs : Cop.sem_cast (Vsingle dy0) tfloat tfloat ?mc = Some _ |- _ =>
      change (Cop.sem_cast (Vsingle dy0) tfloat tfloat mc) with (Some (Vsingle dy0)) in Hcs; inv Hcs end;
    lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      inv Has; cbn [access_mode tshort tfloat tptr] in *; try discriminate;
      lazymatch goal with Hbv : By_value _ = By_value _ |- _ => inv Hbv end end end.
  lazymatch goal with Hst : Mem.storev Mfloat32 _ (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) (Vsingle dy0) = Some _ |- _ =>
    rename Hst into Hst_p1 end.
  pose proof (Mem.store_unchanged_on (fun b _ => b <> b_pos) _ _ _ _ _ _ Hst_p1 (fun _ _ Hneq => Hneq eq_refl)) as Hunch_78.
  (* Step 10: pos[2] = collisionData.z *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset M._t'2 _) _) _) _ _ _ _ |- _ =>
    inv Hsq;
    [| match goal with Hsq' : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'2 _) _) _ _ _ _ |- _ =>
         inv Hsq'; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end];
         match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end end] end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset M._t'2 _) _) _ _ _ Out_normal |- _ =>
    inv Hsq; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; contradiction end] end.
  lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset M._t'2 _) _ _ _ _ |- _ =>
    inv Hs;
    lazymatch goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      pose proof (eval_local_wcd_field _ _ _ _ _ tfloat Mfloat32 _ _ _ (wcp_fo_wcd_z _ Hc) eq_refl He_cd He) as Hld; clear He;
      pose proof Lp6_z as Lp8_z; cbn [Mem.loadv] in Lp8_z, Hld;
      eapply Mem.load_unchanged_on in Lp8_z; [| exact Hunch_67 | intros; exact (not_eq_sym Hpos_neq_cd)];
      eapply Mem.load_unchanged_on in Lp8_z; [| exact Hunch_78 | intros; exact (not_eq_sym Hpos_neq_cd)];
      pose proof (eq_trans (eq_sym Lp8_z) Hld) as Hld_eq; clear Hld Lp8_z; wcp_clean_some end end.
  lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
    inv Ha; wcp_inv_eexpr; rewrite PTree.gss in *; wcp_clean_some; cbn [typeof] in *;
    lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ tfloat) _ _ _ |- _ =>
      eapply eval_lvalue_f32_arr_idx in Hlv;
        [| lia | repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity];
      destruct Hlv as (-> & -> & ->) end;
    change (4 * 2) with 8 in *;
    lazymatch goal with Hcs : Cop.sem_cast (Vsingle dz') tfloat tfloat ?mc = Some _ |- _ =>
      change (Cop.sem_cast (Vsingle dz') tfloat tfloat mc) with (Some (Vsingle dz')) in Hcs; inv Hcs end;
    lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      inv Has; cbn [access_mode tshort tfloat tptr] in *; try discriminate;
      lazymatch goal with Hbv : By_value _ = By_value _ |- _ => inv Hbv end end end.
  lazymatch goal with Hst : Mem.storev Mfloat32 _ (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) (Vsingle dz') = Some _ |- _ =>
    rename Hst into Hst_p2 end.
  pose proof (Mem.store_unchanged_on (fun b _ => b <> b_pos) _ _ _ _ _ _ Hst_p2 (fun _ _ Hneq => Hneq eq_refl)) as Hunch_89.
  (* Step 11: return _wall, and free stack collisionData *)
  match goal with Hret : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hret end.
  wcp_inv_eexpr.
  repeat match goal with H : (PTree.set _ _ _) ! _ = Some _ |- _ =>
    first [rewrite PTree.gss in H | rewrite PTree.gso in H by discriminate] end.
  wcp_clean_some.
  cbn [typeof fn_return M.f_resolve_and_return_wall_collisions] in *.
  match goal with Horv : outcome_result_value (Out_return _) _ _ _ |- _ => inv Horv end.
  repeat match goal with Hcs : Cop.sem_cast (Vptr b_hit Ptrofs.zero) (tptr _) (tptr _) _ = Some _ |- _ =>
    pose proof (OpSurfaceCollision.cast_ptr_same _ _ _ _ _ Hcs) as Hcp; clear Hcs;
    rewrite Hcp in *; clear Hcp end.
  lazymatch goal with Hfl : Mem.free_list ?m9 (blocks_of_env ge e_cd) = Some m' |- _ =>
    unfold blocks_of_env, e_cd in Hfl;
    assert (Hel_cd : PTree.elements (PTree.set M._collisionData (b_cd, Tstruct M._WallCollisionData noattr) empty_env) =
                     [(M._collisionData, (b_cd, Tstruct M._WallCollisionData noattr))])
      by (generalize (b_cd, Tstruct M._WallCollisionData noattr); intro p_cd;
          unfold M._collisionData, empty_env; reflexivity);
    rewrite Hel_cd in Hfl; cbn [List.map block_of_binding Mem.free_list] in Hfl;
    change M._WallCollisionData with SC._WallCollisionData in Hfl;
    rewrite Hsz_wcd in Hfl;
    destruct (Mem.free m9 b_cd 0 40) as [m_fr|] eqn:Hfree_cd; [| discriminate];
    inv Hfl;
    pose proof (Ptrofs.unsigned_range o_pos) as Hop_rng;
    change Ptrofs.modulus with 4294967296 in Ho, Hop_rng;
    assert (L9_p2 : Mem.loadv Mfloat32 m9 (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz'))
      by (unfold Mem.loadv, Mem.storev in *; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_p2); reflexivity);
    assert (L9_p1 : Mem.loadv Mfloat32 m9 (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0))
      by (unfold Mem.loadv, Mem.storev in *;
          rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_p2);
            [rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_p1); reflexivity
            | right; rewrite !Ptrofs.add_unsigned, (Ptrofs.unsigned_repr 4), (Ptrofs.unsigned_repr 8) by (change Ptrofs.max_unsigned with 4294967295; lia);
              rewrite !Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); cbn [size_chunk]; lia]);
    assert (L9_p0 : Mem.loadv Mfloat32 m9 (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx'))
      by (unfold Mem.loadv, Mem.storev in *;
          rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_p2), (Mem.load_store_other _ _ _ _ _ _ Hst_p1);
            try (right; rewrite !Ptrofs.add_unsigned;
                 repeat (rewrite (Ptrofs.unsigned_repr 0) by (change Ptrofs.max_unsigned with 4294967295; lia));
                 repeat (rewrite (Ptrofs.unsigned_repr 4) by (change Ptrofs.max_unsigned with 4294967295; lia));
                 repeat (rewrite (Ptrofs.unsigned_repr 8) by (change Ptrofs.max_unsigned with 4294967295; lia));
                 rewrite !Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); cbn [size_chunk]; lia);
          rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_p0); reflexivity);
    lazymatch type of Hall_cd with Mem.alloc m 0 40 = (?m0, b_cd) =>
      assert (Hunch_09 : Mem.unchanged_on (fun b _ => b <> b_cd /\ (b <> b_pos /\ b <> b_nc)) m0 m9)
        by (eapply Mem.unchanged_on_trans;
              [eapply Mem.unchanged_on_implies; [exact Hunch_05 | intros bb_u ofs_u Hhp_u Hvb_u; exact (proj1 Hhp_u)]
              | eapply Mem.unchanged_on_trans;
                  [eapply Mem.unchanged_on_implies; [exact Hunch_56 | intros bb_u ofs_u Hhp_u Hvb_u; exact (conj (proj1 Hhp_u) (proj2 (proj2 Hhp_u)))]
                  | eapply Mem.unchanged_on_trans;
                      [eapply Mem.unchanged_on_implies; [exact Hunch_67 | intros bb_u ofs_u Hhp_u Hvb_u; exact (proj1 (proj2 Hhp_u))]
                      | eapply Mem.unchanged_on_trans;
                          [eapply Mem.unchanged_on_implies; [exact Hunch_78 | intros bb_u ofs_u Hhp_u Hvb_u; exact (proj1 (proj2 Hhp_u))]
                          | eapply Mem.unchanged_on_implies; [exact Hunch_89 | intros bb_u ofs_u Hhp_u Hvb_u; exact (proj1 (proj2 Hhp_u))]]]]]) end;
    assert (Hunch_fr : Mem.unchanged_on (fun b _ => b <> b_cd) m9 m')
      by (eapply Mem.free_unchanged_on; [exact Hfree_cd | intros i_fr Hrng_fr Hneq_fr; exact (Hneq_fr eq_refl)]) end.
  assert (Hunch_all : Mem.unchanged_on (fun b _ => b <> b_pos /\ b <> b_nc) m m')
    by (eapply wcp_free_fresh_unchanged; [exact Hall_cd | exact Hunch_09 | exact Hfree_cd]).
  repeat rewrite E0_left in *; repeat rewrite E0_right in *.
  split; [reflexivity |]. split; [exact Hunch_all |].
  eexists b_cd, _, nw', dx', dz', b_hit.
  split; [reflexivity |].
  split; [unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch_fr | intros; exact Hpos_neq_cd | exact L9_p0] |].
  split; [unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch_fr | intros; exact Hpos_neq_cd | exact L9_p1] |].
  split; [unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch_fr | intros; exact Hpos_neq_cd | exact L9_p2] |].
  exact Hspec_ok.
Qed.

(** **FULL OPERATIONAL `eval_funcall` THEOREM FOR `M.f_resolve_and_return_wall_collisions`
    (Singleton Hitting Wall, Exact IEEE-754 Pushout)**:
    Over `JRBLinkCore.jrb_linked_core lp`, calling `resolve_and_return_wall_collisions(pos, offY, rad)`
    on an in-bounds position hitting singleton static wall `ws` in cell `(cx, cz)` (empty dynamic bucket,
    `rad <= 200.0f`, e.g., `rad = 50.0f` from `OpPerformStepLoops.quarter_step_wall_radius_50_pinned`):
    - executes with `t = E0` and returns non-null **`Vptr b_s Ptrofs.zero`**,
    - writes the **EXACT** IEEE-754 binary32 pushed `(dx1, dz1)` back to `pos[0], pos[2]`
      and preserves `pos[1] = dy0`,
    - preserves `Mem.unchanged_on (fun b _ => b <> b_pos /\ b <> b_nc) m m'`. *)
Theorem op_resolve_and_return_wall_collisions_singleton_pushout :
  forall lp m b_pos o_pos b_dyn b_stat b_nc b_cam b_sn b_s ws dx0 dy0 dz0 offY rad sx sz t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    let ge := globalenv lp in
    Ptrofs.unsigned o_pos + 12 <= Ptrofs.modulus ->
    b_nc <> b_pos ->
    Mem.valid_block m b_nc ->
    Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol ge SC._gStaticSurfacePartition = Some b_stat ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
    Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
    Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx0) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz0) ->
    OpSurfaceCollision.f32_to_s16_Z dx0 = Some sx ->
    OpSurfaceCollision.f32_to_s16_Z dz0 = Some sz ->
    -8192 < sx < 8192 ->
    -8192 < sz < 8192 ->
    let cx := (sx + 8192) / 1024 in
    let cz := (sz + 8192) / 1024 in
    Mem.loadv Mptr m (Vptr b_dyn (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some Vnullptr ->
    Mem.loadv Mptr m (Vptr b_stat (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some (Vptr b_sn Ptrofs.zero) ->
    Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 0)) = Some Vnullptr ->
    Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 4)) = Some (Vptr b_s Ptrofs.zero) ->
    wall_surface_in_mem m b_s ws ->
    Float32.cmp Cgt rad WCP_F32_200 = false ->
    wall_surf_hits_f32 ws dx0 (Float32.add dy0 offY) dz0 rad ->
    eval_funcall function_entry2 ge m (Internal M.f_resolve_and_return_wall_collisions)
      [Vptr b_pos o_pos; Vsingle offY; Vsingle rad] t m' vres ->
    let off := f32_wall_offset BinarySingleNaN.mode_NE
                 (ws_nx ws) (ws_ny ws) (ws_nz ws) (ws_oo ws) dx0 (Float32.add dy0 offY) dz0 in
    let dx1 := f32_wall_push_coord BinarySingleNaN.mode_NE dx0 (ws_nx ws) rad off in
    let dz1 := f32_wall_push_coord BinarySingleNaN.mode_NE dz0 (ws_nz ws) rad off in
    t = E0 /\
    vres = Vptr b_s Ptrofs.zero /\
    Mem.unchanged_on (fun b _ => b <> b_pos /\ b <> b_nc) m m' /\
    Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx1) /\
    Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
    Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz1).
Proof.
  intros lp m b_pos o_pos b_dyn b_stat b_nc b_cam b_sn b_s ws dx0 dy0 dz0 offY rad sx sz t m' vres
    Hcore ge Ho Hnc_pos Hvb_nc Hsym_dyn Hsym_stat Hsym_nc Hsym_cam Lcam Lp0 Lp1 Lp2
    Hsx Hsz Hsxb Hszb cx cz Ldyn Lstat Lnext Lsurf Hws Hrad200 Hhit Hfun.
  pose proof (jrb_core_has_sc_cenv lp Hcore) as Hc.
  pose proof (JRBLinkCore.jrb_core_resolves_find_wall_collisions lp Hcore) as Hfwc_res.
  pose proof (JRBLinkCore.jrb_core_resolves_find_wall_collisions_from_list lp Hcore) as Hfl_res.
  set (off := f32_wall_offset BinarySingleNaN.mode_NE
                (ws_nx ws) (ws_ny ws) (ws_nz ws) (ws_oo ws) dx0 (Float32.add dy0 offY) dz0).
  set (dx1 := f32_wall_push_coord BinarySingleNaN.mode_NE dx0 (ws_nx ws) rad off).
  set (dz1 := f32_wall_push_coord BinarySingleNaN.mode_NE dz0 (ws_nz ws) rad off).
  destruct (exec_rwr_with_fwc_spec ge m b_pos o_pos dx0 dy0 dz0 offY rad b_nc t m' vres
              (fun _ _ nw' dx' dz' bh _ => nw' = 1 /\ dx' = dx1 /\ dz' = dz1 /\ bh = b_s)
              Hc Ho Hnc_pos Hfwc_res Lp0 Lp1 Lp2)
    as (-> & Hunch & _ & _ & _ & dx' & dz' & b_hit & Hres & Lp0' & Lp1' & Lp2' & (_ & -> & -> & ->)).
  - intros b_cd m_pre t_c m_post v_c Hfresh Hunch_pre Lx Ly Lz Lo Lr Hfc.
    assert (Hdyn_neq : b_dyn <> b_cd) by (intros ->; exact (Hfresh (wcp_load_valid_block _ _ _ _ _ Ldyn))).
    assert (Hstat_neq : b_stat <> b_cd) by (intros ->; exact (Hfresh (wcp_load_valid_block _ _ _ _ _ Lstat))).
    assert (Hcam_neq : b_cam <> b_cd) by (intros ->; exact (Hfresh (wcp_load_valid_block _ _ _ _ _ Lcam))).
    assert (Hsn_neq : b_sn <> b_cd) by (intros ->; exact (Hfresh (wcp_load_valid_block _ _ _ _ _ Lnext))).
    assert (Hs_neq : b_s <> b_cd).
    { intros ->. destruct Hws as (_&_&_&_&_&_&_&_&_&_&_&_&_& Ltype & _).
      exact (Hfresh (wcp_load_valid_block _ _ _ _ _ Ltype)). }
    assert (Hnc_neq : b_nc <> b_cd) by (intros ->; exact (Hfresh Hvb_nc)).
    assert (Lcam_p : Mem.loadv Mint16signed m_pre (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero))
      by (unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch_pre | intros; exact Hcam_neq | exact Lcam]).
    assert (Ldyn_p : Mem.loadv Mptr m_pre (Vptr b_dyn (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some Vnullptr)
      by (unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch_pre | intros; exact Hdyn_neq | exact Ldyn]).
    assert (Lstat_p : Mem.loadv Mptr m_pre (Vptr b_stat (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some (Vptr b_sn Ptrofs.zero))
      by (unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch_pre | intros; exact Hstat_neq | exact Lstat]).
    assert (Lnext_p : Mem.loadv Mptr m_pre (Vptr b_sn (Ptrofs.repr 0)) = Some Vnullptr)
      by (unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch_pre | intros; exact Hsn_neq | exact Lnext]).
    assert (Lsurf_p : Mem.loadv Mptr m_pre (Vptr b_sn (Ptrofs.repr 4)) = Some (Vptr b_s Ptrofs.zero))
      by (unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch_pre | intros; exact Hsn_neq | exact Lsurf]).
    assert (Hws_p : wall_surface_in_mem m_pre b_s ws)
      by (eapply wall_surface_in_mem_unchanged with (P := fun b _ => b <> b_cd); [intros; exact Hs_neq | exact Hunch_pre | exact Hws]).
    assert (Ho0 : Ptrofs.unsigned Ptrofs.zero + 40 <= Ptrofs.modulus)
      by (rewrite Ptrofs.unsigned_zero; change Ptrofs.modulus with 4294967296; lia).
    rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 0)) in Lx.
    rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 4)) in Ly.
    rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 8)) in Lz.
    rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 12)) in Lo.
    rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 16)) in Lr.
    destruct (op_find_wall_collisions_inbounds_singleton _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                Hc Ho0 Hdyn_neq Hstat_neq Hnc_neq Hcam_neq Hsn_neq Hs_neq
                Hsym_dyn Hsym_stat Hsym_nc Hsym_cam Hfl_res Lcam_p Lx Ly Lz Lo Lr
                Hsx Hsz Hsxb Hszb Ldyn_p Lstat_p Lnext_p Lsurf_p Hws_p Hrad200 Hhit Hfc)
      as (-> & -> & Hunch_post & Lx' & Ly' & Lz' & Lnw' & Lw').
    rewrite !Ptrofs.add_zero_l in Lx', Ly', Lz', Lnw', Lw'.
    split; [reflexivity |]. split; [exact Hunch_post |].
    exists 1, 1, dx1, dz1, b_s.
    split; [change Int.modulus with 4294967296; lia |].
    split; [reflexivity |]. split; [lia |].
    split; [exact Lx' |]. split; [exact Ly' |]. split; [exact Lz' |].
    split; [exact Lnw' |]. change (24 + 4 * (1 - 1)) with 24.
    split; [exact Lw' |]. repeat split; reflexivity.
  - exact Hfun.
  - split; [reflexivity |]. split; [exact Hres |]. split; [exact Hunch |].
    split; [exact Lp0' |]. split; [exact Lp1' |]. exact Lp2'.
Qed.

(** **FULL OPERATIONAL `eval_funcall` THEOREM FOR `M.f_resolve_and_return_wall_collisions`
    (General Acyclic Static Wall List)**:
    Over `JRBLinkCore.jrb_linked_core lp`, for ANY acyclic static wall list `nodes`
    in spatial cell `(cx, cz)` (`length nodes < Int.modulus`) containing a hitting wall:
    returns non-null `Vptr b_hit Ptrofs.zero` with `b_hit` in `nodes`, preserves `pos[1] = dy0`,
    and preserves `Mem.unchanged_on (fun b _ => b <> b_pos /\ b <> b_nc) m m'`. *)
Theorem op_resolve_and_return_wall_collisions_list_hit :
  forall lp m b_pos o_pos b_dyn b_stat b_nc b_cam v_stat nodes dx0 dy0 dz0 offY rad sx sz t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    let ge := globalenv lp in
    Ptrofs.unsigned o_pos + 12 <= Ptrofs.modulus ->
    b_nc <> b_pos ->
    Mem.valid_block m b_nc ->
    Z.of_nat (length nodes) < Int.modulus ->
    Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol ge SC._gStaticSurfacePartition = Some b_stat ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
    Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
    Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx0) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz0) ->
    OpSurfaceCollision.f32_to_s16_Z dx0 = Some sx ->
    OpSurfaceCollision.f32_to_s16_Z dz0 = Some sz ->
    -8192 < sx < 8192 ->
    -8192 < sz < 8192 ->
    let cx := (sx + 8192) / 1024 in
    let cz := (sz + 8192) / 1024 in
    Mem.loadv Mptr m (Vptr b_dyn (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some Vnullptr ->
    Mem.loadv Mptr m (Vptr b_stat (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some v_stat ->
    (forall b_cd, ~ Mem.valid_block m b_cd -> wall_node_list_in_mem m b_cd v_stat nodes) ->
    Float32.cmp Cgt rad WCP_F32_200 = false ->
    (exists b_sn b_s ws, In (b_sn, b_s, ws) nodes /\
                         wall_surf_hits_f32 ws dx0 (Float32.add dy0 offY) dz0 rad) ->
    eval_funcall function_entry2 ge m (Internal M.f_resolve_and_return_wall_collisions)
      [Vptr b_pos o_pos; Vsingle offY; Vsingle rad] t m' vres ->
    t = E0 /\
    Mem.unchanged_on (fun b _ => b <> b_pos /\ b <> b_nc) m m' /\
    exists (dx' dz' : float32) (b_hit : block),
      vres = Vptr b_hit Ptrofs.zero /\
      In b_hit (map (fun p => snd (fst p)) nodes) /\
      Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx') /\
      Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
      Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz').
Proof.
  intros lp m b_pos o_pos b_dyn b_stat b_nc b_cam v_stat nodes dx0 dy0 dz0 offY rad sx sz t m' vres
    Hcore ge Ho Hnc_pos Hvb_nc Hlen Hsym_dyn Hsym_stat Hsym_nc Hsym_cam Lcam Lp0 Lp1 Lp2
    Hsx Hsz Hsxb Hszb cx cz Ldyn Lstat Hlst_all Hrad200 Hany_hit Hfun.
  pose proof (jrb_core_has_sc_cenv lp Hcore) as Hc.
  pose proof (JRBLinkCore.jrb_core_resolves_find_wall_collisions lp Hcore) as Hfwc_res.
  pose proof (JRBLinkCore.jrb_core_resolves_find_wall_collisions_from_list lp Hcore) as Hfl_res.
  destruct (exec_rwr_with_fwc_spec ge m b_pos o_pos dx0 dy0 dz0 offY rad b_nc t m' vres
              (fun _ _ _ _ _ bh _ => In bh (map (fun p => snd (fst p)) nodes))
              Hc Ho Hnc_pos Hfwc_res Lp0 Lp1 Lp2)
    as (-> & Hunch & _ & _ & _ & dx' & dz' & b_hit & Hres & Lp0' & Lp1' & Lp2' & Hin_hit).
  - intros b_cd m_pre t_c m_post v_c Hfresh Hunch_pre Lx Ly Lz Lo Lr Hfc.
    assert (Hdyn_neq : b_dyn <> b_cd) by (intros ->; exact (Hfresh (wcp_load_valid_block _ _ _ _ _ Ldyn))).
    assert (Hstat_neq : b_stat <> b_cd) by (intros ->; exact (Hfresh (wcp_load_valid_block _ _ _ _ _ Lstat))).
    assert (Hcam_neq : b_cam <> b_cd) by (intros ->; exact (Hfresh (wcp_load_valid_block _ _ _ _ _ Lcam))).
    assert (Hnc_neq : b_nc <> b_cd) by (intros ->; exact (Hfresh Hvb_nc)).
    assert (Lcam_p : Mem.loadv Mint16signed m_pre (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero))
      by (unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch_pre | intros; exact Hcam_neq | exact Lcam]).
    assert (Ldyn_p : Mem.loadv Mptr m_pre (Vptr b_dyn (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some Vnullptr)
      by (unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch_pre | intros; exact Hdyn_neq | exact Ldyn]).
    assert (Lstat_p : Mem.loadv Mptr m_pre (Vptr b_stat (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some v_stat)
      by (unfold Mem.loadv in *; eapply Mem.load_unchanged_on; [exact Hunch_pre | intros; exact Hstat_neq | exact Lstat]).
    assert (Hlst_p : wall_node_list_in_mem m_pre b_cd v_stat nodes)
      by (eapply wall_node_list_unchanged; [exact Hunch_pre | exact (Hlst_all b_cd Hfresh)]).
    assert (Ho0 : Ptrofs.unsigned Ptrofs.zero + 40 <= Ptrofs.modulus)
      by (rewrite Ptrofs.unsigned_zero; change Ptrofs.modulus with 4294967296; lia).
    rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 0)) in Lx.
    rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 4)) in Ly.
    rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 8)) in Lz.
    rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 12)) in Lo.
    rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 16)) in Lr.
    destruct (op_find_wall_collisions_inbounds_list _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                Hc Ho0 Hdyn_neq Hstat_neq Hnc_neq Hcam_neq
                Hsym_dyn Hsym_stat Hsym_nc Hsym_cam Hfl_res Lcam_p Lx Ly Lz Lo Lr
                Hsx Hsz Hsxb Hszb Ldyn_p Lstat_p Hlst_p Hrad200 Hany_hit Hfc)
      as (-> & Hunch_post & nhits & dx' & dz' & b_hit & Hnh & -> & Hnw' & Hin & Lx' & Ly' & Lz' & Lnw' & Lw').
    rewrite !Ptrofs.add_zero_l in Lx', Ly', Lz', Lnw', Lw'.
    split; [reflexivity |]. split; [exact Hunch_post |].
    exists nhits, (Z.min 4 nhits), dx', dz', b_hit.
    split; [lia |]. split; [reflexivity |]. split; [exact Hnw' |].
    split; [exact Lx' |]. split; [exact Ly' |]. split; [exact Lz' |].
    split; [exact Lnw' |]. split; [exact Lw' |]. exact Hin.
  - exact Hfun.
  - split; [reflexivity |]. split; [exact Hunch |].
    exists dx', dz', b_hit. repeat split; assumption.
Qed.


(* ======================================================================= *)
(* 5. End-to-End Linked No-Tunneling Composition & Constructive Witness    *)
(* ======================================================================= *)

Theorem jrb_core_resolves_wall_globals :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    (exists b, Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) SC._gNumCalls = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) SC._gCheckingSurfaceCollisionsForCamera = Some b).
Proof.
  intros lp Hcore.
  pose proof (JRBLinkCore.jrb_core_LO_surface_collision lp Hcore) as Hlo.
  repeat split;
    (eapply SymbolicLinking.linkorder_resolves_symbol; [exact Hlo | vm_compute; reflexivity]).
Qed.

Local Transparent Float32.cmp Float32.compare Float32.to_int Float32.of_int Float32.add Float32.sub Float32.mul Float32.neg.

Lemma wcp_f32_cmp_range_50 : forall off,
  f32_fin off ->
  (-50 <= f32_R off <= 50)%R ->
  Float32.cmp Clt off (Float32.neg WCP_F32_50) = false /\
  Float32.cmp Cgt off WCP_F32_50 = false.
Proof.
  intros off Hfin Hrng.
  assert (Hfin_p : f32_fin WCP_F32_50) by (vm_compute; reflexivity).
  assert (Hfin_n : f32_fin (Float32.neg WCP_F32_50)) by (vm_compute; reflexivity).
  assert (Hr_p : f32_R WCP_F32_50 = 50%R) by (unfold WCP_F32_50; vm_compute; lra).
  assert (Hr_n : f32_R (Float32.neg WCP_F32_50) = (-50)%R) by (unfold WCP_F32_50; vm_compute; lra).
  unfold Float32.cmp, Float32.compare.
  split.
  - rewrite (Binary.Bcompare_correct 24 128 off (Float32.neg WCP_F32_50) Hfin Hfin_n), Hr_n.
    cbn [cmp_of_comparison].
    destruct (Rcompare_spec (f32_R off) (-50)%R); [lra | reflexivity | reflexivity].
  - rewrite (Binary.Bcompare_correct 24 128 off WCP_F32_50 Hfin Hfin_p), Hr_p.
    cbn [cmp_of_comparison].
    destruct (Rcompare_spec (f32_R off) 50%R); [reflexivity | reflexivity | lra].
Qed.

(** **END-TO-END LINKED NO-TUNNELING THEOREM (`|v| < 120` -> `d_post > 49 > 0`)**:
    Over `JRBLinkCore.jrb_linked_core lp`, combining:
    - `OpOutdoorsAndAirlockBridge.op_air_intended_qstep_disp_bound` (`|v| < 120` ->
      quarter-step `< 30 + 1/256 < 31 < 50`),
    - `OpPerformStepLoops.quarter_step_wall_radius_50_pinned` (`radius = 50.0f`),
    - `generic_wall_no_tunneling_lt_120 BinarySingleNaN.mode_NE`, and
    - `op_resolve_and_return_wall_collisions_singleton_pushout`:
    Starting on the front/bay side `d_0 >= 0` of any near-vertical SM64 wall `ws`,
    after taking an airborne quarter-step `(x1, z1) = (f32_air_intended px vx, f32_air_intended pz vz)`:
    1. `-47 < d_in` and `-50 < f32_R off` (Mario CANNOT skip past `-50.0f`!);
    2. EITHER `50 < f32_R off /\ 49 < d_in` (already strictly on the bay side `> 49 > 0`),
       OR `-50 <= f32_R off <= 50` AND running `M.f_resolve_and_return_wall_collisions`
       on `[pos, offY, 50.0f]` (when `(x1, y_eff, z1)` lies within the triangle's Y/projection
       bounds in cell `(cx, cz)`) **MUST hit**, returning non-null `Vptr b_s Ptrofs.zero`
       and writing pushed `(dx1, dz1)` to `pos[0], pos[2]` with **`49 < d_post < 51`**! *)
Theorem op_linked_wall_no_tunneling_lt_120 :
  forall lp px y0 pz vx vz dy0 offY ws,
    JRBLinkCore.jrb_linked_core lp ->
    let x1 := OpMarioStep.f32_air_intended px vx in
    let z1 := OpMarioStep.f32_air_intended pz vz in
    let y_eff := Float32.add dy0 offY in
    let off := f32_wall_offset BinarySingleNaN.mode_NE
                 (ws_nx ws) (ws_ny ws) (ws_nz ws) (ws_oo ws) x1 y_eff z1 in
    let d_in := (f32_R (ws_nx ws) * f32_R x1 + f32_R (ws_ny ws) * f32_R y_eff +
                 f32_R (ws_nz ws) * f32_R z1 + f32_R (ws_oo ws))%R in
    f32_fin px -> f32_fin pz -> f32_fin vx -> f32_fin vz ->
    f32_fin y_eff ->
    f32_fin (ws_nx ws) -> f32_fin (ws_ny ws) -> f32_fin (ws_nz ws) -> f32_fin (ws_oo ws) ->
    (Rabs (f32_R px) <= 8192)%R ->
    (Rabs (f32_R pz) <= 8192)%R ->
    (f32_R vx * f32_R vx + f32_R vz * f32_R vz < 120 * 120)%R ->
    (Rabs (f32_R x1) <= 8192)%R ->
    (Rabs (f32_R y_eff) <= 8192)%R ->
    (Rabs (f32_R z1) <= 8192)%R ->
    (Rabs (f32_R (ws_nx ws)) <= 1001 / 1000)%R ->
    (Rabs (f32_R (ws_ny ws)) <= 1001 / 1000)%R ->
    (Rabs (f32_R (ws_nz ws)) <= 1001 / 1000)%R ->
    (999 / 1000 <= f32_R (ws_nx ws) * f32_R (ws_nx ws) +
                   f32_R (ws_nz ws) * f32_R (ws_nz ws) <= 1001 / 1000)%R ->
    (Rabs (f32_R (ws_oo ws)) <= 25000)%R ->
    (0 <= f32_R (ws_nx ws) * f32_R px + f32_R (ws_ny ws) * y0 +
          f32_R (ws_nz ws) * f32_R pz + f32_R (ws_oo ws))%R ->
    (Rabs (f32_R (ws_ny ws) * (f32_R y_eff - y0)) <= 15)%R ->
    f32_fin off /\
    (-47 < d_in)%R /\
    (-50 < f32_R off)%R /\
    (((50 < f32_R off)%R /\ (49 < d_in)%R) \/
     ((-50 <= f32_R off <= 50)%R /\
      let dx1 := f32_wall_push_coord BinarySingleNaN.mode_NE x1 (ws_nx ws) WCP_F32_50 off in
      let dz1 := f32_wall_push_coord BinarySingleNaN.mode_NE z1 (ws_nz ws) WCP_F32_50 off in
      let d_post := (f32_R (ws_nx ws) * f32_R dx1 + f32_R (ws_ny ws) * f32_R y_eff +
                     f32_R (ws_nz ws) * f32_R dz1 + f32_R (ws_oo ws))%R in
      f32_fin dx1 /\ f32_fin dz1 /\ (49 < d_post)%R /\ (d_post < 51)%R /\
      (forall m b_pos o_pos b_dyn b_stat b_nc b_cam b_sn b_s sx sz t m' vres,
        let ge := globalenv lp in
        Ptrofs.unsigned o_pos + 12 <= Ptrofs.modulus ->
        b_nc <> b_pos ->
        Mem.valid_block m b_nc ->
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
        -8192 < sx < 8192 ->
        -8192 < sz < 8192 ->
        let cx := (sx + 8192) / 1024 in
        let cz := (sz + 8192) / 1024 in
        Mem.loadv Mptr m (Vptr b_dyn (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some Vnullptr ->
        Mem.loadv Mptr m (Vptr b_stat (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some (Vptr b_sn Ptrofs.zero) ->
        Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 0)) = Some Vnullptr ->
        Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 4)) = Some (Vptr b_s Ptrofs.zero) ->
        wall_surface_in_mem m b_s ws ->
        ws_type ws <> WCP_SURFACE_CAMERA_BOUNDARY ->
        ws_type ws <> WCP_SURFACE_VANISH_CAP_WALLS ->
        Float32.cmp Clt y_eff (Float32.of_int (Int.repr (ws_lowerY ws))) = false ->
        Float32.cmp Cgt y_eff (Float32.of_int (Int.repr (ws_upperY ws))) = false ->
        wall_proj_passes_f32 ws x1 y_eff z1 ->
        eval_funcall function_entry2 ge m (Internal M.f_resolve_and_return_wall_collisions)
          [Vptr b_pos o_pos; Vsingle offY; Vsingle WCP_F32_50] t m' vres ->
        t = E0 /\
        vres = Vptr b_s Ptrofs.zero /\
        Mem.unchanged_on (fun b _ => b <> b_pos /\ b <> b_nc) m m' /\
        Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx1) /\
        Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
        Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz1)))).
Proof.
  intros lp px y0 pz vx vz dy0 offY ws Hcore x1 z1 y_eff off d_in
    Hfpx Hfpz Hfvx Hfvz Hfye Hfnx Hfny Hfnz Hfoo
    Hpx_b Hpz_b Hv_sq Hx1_b Hye_b Hz1_b Hnx Hny Hnz Hunit Hoo Hd0 Hdy.
  (* Derive quarter-step displacement < 30 + 1/256 < 31 from OpOutdoorsAndAirlockBridge *)
  set (le_x := PTree.set MS._t'17 (Vsingle vx) (PTree.set MS._t'16 (Vsingle px) (PTree.empty val))).
  set (le_z := PTree.set MS._t'17 (Vsingle vz) (PTree.set MS._t'16 (Vsingle pz) (PTree.empty val))).
  destruct (OpOutdoorsAndAirlockBridge.op_air_intended_qstep_disp_bound
              (globalenv lp) empty_env le_x le_z Mem.empty px pz vx vz
              Hfpx Hfpz Hfvx Hfvz Hpx_b Hpz_b Hv_sq
              ltac:(unfold le_x; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity)
              ltac:(unfold le_x; rewrite PTree.gss; reflexivity)
              ltac:(unfold le_z; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity)
              ltac:(unfold le_z; rewrite PTree.gss; reflexivity))
    as (_ & _ & Hfx1 & Hfz1 & _ & _ & Hqstep30).
  fold x1 z1 in Hfx1, Hfz1, Hqstep30.
  assert (Hqstep31 : ((f32_R x1 - f32_R px) * (f32_R x1 - f32_R px) +
                      (f32_R z1 - f32_R pz) * (f32_R z1 - f32_R pz) < 31 * 31)%R) by lra.
  destruct wcp_f32_constants_exact as (_ & _ & Hf50 & Hr50 & _ & _).
  destruct (generic_wall_no_tunneling_lt_120 BinarySingleNaN.mode_NE
              (ws_nx ws) (ws_ny ws) (ws_nz ws) (ws_oo ws)
              (f32_R px) y0 (f32_R pz) x1 y_eff z1 WCP_F32_50
              Hfnx Hfny Hfnz Hfoo Hfx1 Hfye Hfz1 Hf50
              Hnx Hny Hnz Hunit Hoo Hx1_b Hye_b Hz1_b Hr50 Hd0 Hqstep31 Hdy)
    as (Hfoff & Hdin & Hoff_gt & [Hfar | (Hrng & Hfdx1 & Hfdz1 & Hd49 & Hd51)]).
  - split; [exact Hfoff |]. split; [exact Hdin |]. split; [exact Hoff_gt |]. left. exact Hfar.
  - split; [exact Hfoff |]. split; [exact Hdin |]. split; [exact Hoff_gt |]. right.
    split; [exact Hrng |]. split; [exact Hfdx1 |]. split; [exact Hfdz1 |].
    split; [exact Hd49 |]. split; [exact Hd51 |].
    intros m b_pos o_pos b_dyn b_stat b_nc b_cam b_sn b_s sx sz t m' vres ge
      Ho Hnc_pos Hvb_nc Hsym_dyn Hsym_stat Hsym_nc Hsym_cam Lcam Lp0 Lp1 Lp2
      Hsx Hsz Hsxb Hszb cx cz Ldyn Lstat Lnext Lsurf Hws Hnt1 Hnt2 Hyl Hyu Hproj Hfun.
    destruct (wcp_f32_cmp_range_50 off Hfoff Hrng) as [Hclt Hcgt].
    assert (Hrad200 : Float32.cmp Cgt WCP_F32_50 WCP_F32_200 = false) by (vm_compute; reflexivity).
    assert (Hhit : wall_surf_hits_f32 ws x1 y_eff z1 WCP_F32_50).
    { unfold wall_surf_hits_f32. repeat split; assumption. }
    exact (op_resolve_and_return_wall_collisions_singleton_pushout
             lp m b_pos o_pos b_dyn b_stat b_nc b_cam b_sn b_s ws x1 dy0 z1 offY WCP_F32_50 sx sz t m' vres
             Hcore Ho Hnc_pos Hvb_nc Hsym_dyn Hsym_stat Hsym_nc Hsym_cam Lcam Lp0 Lp1 Lp2
             Hsx Hsz Hsxb Hszb Ldyn Lstat Lnext Lsurf Hws Hrad200 Hhit Hfun).
Qed.

(** Concrete vertical north-facing wall at `z = -669` (`nx=0, ny=0, nz=1, oo=669`),
    Z-projected (`flags = 0`), covering `x ∈ [-1000, 1000], y ∈ [-4000, 4000]`. *)
Definition wcp_demo_wall : WallSurfaceData := {|
  ws_type   := 0;
  ws_flags  := 0;
  ws_lowerY := -4000;
  ws_upperY := 4000;
  ws_v1x := -1000; ws_v1y := -4000; ws_v1z := -669;
  ws_v2x :=  1000; ws_v2y := -4000; ws_v2z := -669;
  ws_v3x :=     0; ws_v3y :=  4000; ws_v3z := -669;
  ws_nx  := Float32.of_int (Int.repr 0);
  ws_ny  := Float32.of_int (Int.repr 0);
  ws_nz  := Float32.of_int (Int.repr 1);
  ws_oo  := Float32.of_int (Int.repr 669)
|}.

Local Ltac wcp_do_store Hva m_cur ch b ofs v m_next Hst :=
  let Hva_cur := fresh "Hva_cur" in
  assert (Hva_cur : Mem.valid_access m_cur ch b ofs Writable) by
    (repeat (eapply Mem.store_valid_access_1; [eassumption |]);
     apply Hva; [lia | cbn [size_chunk Mptr Archi.ptr64]; lia | exists (ofs / align_chunk ch); vm_compute; reflexivity]);
  destruct (Mem.valid_access_store m_cur ch b ofs v Hva_cur) as [m_next Hst];
  clear Hva_cur.

Lemma wcp_demo_wall_mem_inhabited :
  exists m b_cd b_sn b_s,
    wall_node_list_in_mem m b_cd (Vptr b_sn Ptrofs.zero) [(b_sn, b_s, wcp_demo_wall)].
Proof.
  destruct (Mem.alloc Mem.empty 0 40) as [m1 b_cd] eqn:Ha1.
  destruct (Mem.alloc m1 0 48) as [m2 b_s] eqn:Ha2.
  destruct (Mem.alloc m2 0 8)  as [m3 b_sn] eqn:Ha3.
  assert (Hb_cd_s  : b_s <> b_cd).
  { intro Heq; subst. eapply Mem.fresh_block_alloc; [exact Ha2 |].
    eapply Mem.valid_new_block; exact Ha1. }
  assert (Hb_sn_cd : b_sn <> b_cd).
  { intro Heq; subst. eapply Mem.fresh_block_alloc; [exact Ha3 |].
    eapply Mem.valid_block_alloc; [exact Ha2 | eapply Mem.valid_new_block; exact Ha1]. }
  assert (Hb_sn_s  : b_sn <> b_s).
  { intro Heq; subst. eapply Mem.fresh_block_alloc; [exact Ha3 |].
    eapply Mem.valid_new_block; exact Ha2. }
  assert (Hva_s : forall ch ofs, 0 <= ofs -> ofs + size_chunk ch <= 48 -> (align_chunk ch | ofs) ->
                    Mem.valid_access m3 ch b_s ofs Writable).
  { intros ch ofs H0 H48 Hal.
    eapply Mem.valid_access_alloc_other; [exact Ha3 |].
    split; [intros i Hi; eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact Ha2 | lia] | constructor] | exact Hal]. }
  assert (Hva_sn : forall ch ofs, 0 <= ofs -> ofs + size_chunk ch <= 8 -> (align_chunk ch | ofs) ->
                     Mem.valid_access m3 ch b_sn ofs Writable).
  { intros ch ofs H0 H8 Hal.
    split; [intros i Hi; eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact Ha3 | lia] | constructor] | exact Hal]. }
  wcp_do_store Hva_s m3  Mint16signed b_s  0  (Vint (Int.repr 0))     ms0  Hst0.
  wcp_do_store Hva_s ms0 Mint8signed  b_s  4  (Vint (Int.repr 0))     ms1  Hst1.
  wcp_do_store Hva_s ms1 Mint16signed b_s  6  (Vint (Int.repr (-4000))) ms2 Hst2.
  wcp_do_store Hva_s ms2 Mint16signed b_s  8  (Vint (Int.repr 4000))  ms3  Hst3.
  wcp_do_store Hva_s ms3 Mint16signed b_s 10  (Vint (Int.repr (-1000))) ms4 Hst4.
  wcp_do_store Hva_s ms4 Mint16signed b_s 12  (Vint (Int.repr (-4000))) ms5 Hst5.
  wcp_do_store Hva_s ms5 Mint16signed b_s 14  (Vint (Int.repr (-669)))  ms6 Hst6.
  wcp_do_store Hva_s ms6 Mint16signed b_s 16  (Vint (Int.repr 1000))  ms7  Hst7.
  wcp_do_store Hva_s ms7 Mint16signed b_s 18  (Vint (Int.repr (-4000))) ms8 Hst8.
  wcp_do_store Hva_s ms8 Mint16signed b_s 20  (Vint (Int.repr (-669)))  ms9 Hst9.
  wcp_do_store Hva_s ms9 Mint16signed b_s 22  (Vint (Int.repr 0))     ms10 Hst10.
  wcp_do_store Hva_s ms10 Mint16signed b_s 24 (Vint (Int.repr 4000))  ms11 Hst11.
  wcp_do_store Hva_s ms11 Mint16signed b_s 26 (Vint (Int.repr (-669))) ms12 Hst12.
  wcp_do_store Hva_s ms12 Mfloat32    b_s 28  (Vsingle (ws_nx wcp_demo_wall)) ms13 Hst13.
  wcp_do_store Hva_s ms13 Mfloat32    b_s 32  (Vsingle (ws_ny wcp_demo_wall)) ms14 Hst14.
  wcp_do_store Hva_s ms14 Mfloat32    b_s 36  (Vsingle (ws_nz wcp_demo_wall)) ms15 Hst15.
  wcp_do_store Hva_s ms15 Mfloat32    b_s 40  (Vsingle (ws_oo wcp_demo_wall)) ms16 Hst16.
  wcp_do_store Hva_sn ms16 Mptr        b_sn 0  Vnullptr                ms17 Hst17.
  wcp_do_store Hva_sn ms17 Mptr        b_sn 4  (Vptr b_s Ptrofs.zero)  ms18 Hst18.
  exists ms18, b_cd, b_sn, b_s.
  econstructor; try assumption; [| | | constructor].
  - cbn [Mem.loadv]. rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst18) by (right; cbn [size_chunk Mptr Archi.ptr64]; lia).
    rewrite (Mem.load_store_same _ _ _ _ _ _ Hst17). cbn [Val.load_result Mptr Archi.ptr64 Vnullptr]; reflexivity.
  - cbn [Mem.loadv]. rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia).
    rewrite (Mem.load_store_same _ _ _ _ _ _ Hst18). cbn [Val.load_result Mptr Archi.ptr64]; reflexivity.
  - unfold wall_surface_in_mem, wcp_demo_wall;
    cbn [ws_type ws_flags ws_lowerY ws_upperY ws_v1x ws_v1y ws_v1z
         ws_v2x ws_v2y ws_v2z ws_v3x ws_v3y ws_v3z ws_nx ws_ny ws_nz ws_oo].
    repeat split; try lia;
      cbn [Mem.loadv]; rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia);
      repeat match goal with
      | H : Mem.store _ _ b_sn _ _ = Some ?m |- Mem.load _ ?m b_s _ = _ =>
          rewrite (Mem.load_store_other _ _ _ _ _ _ H) by (left; exact (not_eq_sym Hb_sn_s))
      | H : Mem.store _ _ b_s ?o _ = Some ?m |- Mem.load _ ?m b_s ?o = _ =>
          rewrite (Mem.load_store_same _ _ _ _ _ _ H);
          cbn [Val.load_result]; try reflexivity; vm_compute; reflexivity
      | H : Mem.store _ _ b_s _ _ = Some ?m |- Mem.load _ ?m b_s _ = _ =>
          rewrite (Mem.load_store_other _ _ _ _ _ _ H) by (right; cbn [size_chunk]; lia)
      end.
Qed.

(** **CONSTRUCTIVE NON-VACUITY WITNESS** over `JRBLinkCore.jrb_linked_core_inhabited`:
    Simultaneously witnesses:
    1. A real 32-TU `lp` satisfying `JRBLinkCore.jrb_linked_core lp`, resolving all 3 wall
       functions (`f_find_wall_collisions_from_list`, `f_find_wall_collisions`,
       `f_resolve_and_return_wall_collisions`), all 4 global symbols (`gDynamicSurfacePartition`,
       `gStaticSurfacePartition`, `gNumCalls`, `gCheckingSurfaceCollisionsForCamera`),
       `cenv_has_sc (globalenv lp)`, and `OpPerformStepLoops.quarter_step_wall_radius_50_pinned`;
    2. A concrete CompCert memory `m` inhabiting `wall_node_list_in_mem m b_cd (Vptr b_sn 0) [(b_sn, b_s, wcp_demo_wall)]`;
    3. Concrete quarter-step (`px = 0, pz = -664, vz = -84` -> `|v| = 84 < 120`, `z1 = -685`,
       `cx = 8, cz = 7`, `off = -16 ∈ [-50, 50]`, `wall_surf_hits_f32` TRUE) pushed to
       `z' = -619` with **`d_post = 50 > 49 > 0`**! *)
Theorem op_wall_collision_pushout_nonvacuous_witness :
  (exists lp,
    JRBLinkCore.jrb_linked_core lp /\
    OpSurfaceCollision.cenv_has_sc (globalenv lp) /\
    (exists b, Genv.find_symbol (globalenv lp) SC._find_wall_collisions_from_list = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (Internal SC.f_find_wall_collisions_from_list)) /\
    (exists b, Genv.find_symbol (globalenv lp) SC._find_wall_collisions = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (Internal SC.f_find_wall_collisions)) /\
    (exists b, Genv.find_symbol (globalenv lp) M._resolve_and_return_wall_collisions = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (Internal M.f_resolve_and_return_wall_collisions)) /\
    (exists b, Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) SC._gNumCalls = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) SC._gCheckingSurfaceCollisionsForCamera = Some b)) /\
  (exists m b_cd b_sn b_s,
    wall_node_list_in_mem m b_cd (Vptr b_sn Ptrofs.zero) [(b_sn, b_s, wcp_demo_wall)]) /\
  let x1 := Float32.of_int (Int.repr 0) in
  let y1 := Float32.of_int (Int.repr 0) in
  let offY := Float32.of_int (Int.repr 60) in
  let z1 := Float32.of_int (Int.repr (-685)) in
  let y_eff := Float32.add y1 offY in
  let off := f32_wall_offset BinarySingleNaN.mode_NE
               (ws_nx wcp_demo_wall) (ws_ny wcp_demo_wall) (ws_nz wcp_demo_wall) (ws_oo wcp_demo_wall) x1 y_eff z1 in
  let z' := f32_wall_push_coord BinarySingleNaN.mode_NE z1 (ws_nz wcp_demo_wall) WCP_F32_50 off in
  wall_surf_hits_f32 wcp_demo_wall x1 y_eff z1 WCP_F32_50 /\
  OpSurfaceCollision.f32_to_s16_Z x1 = Some 0 /\
  OpSurfaceCollision.f32_to_s16_Z z1 = Some (-685) /\
  f32_R off = (-16)%R /\
  f32_R z' = (-619)%R /\
  (49 < f32_R (ws_nz wcp_demo_wall) * f32_R z' + f32_R (ws_oo wcp_demo_wall))%R.
Proof.
  split; [| split].
  - destruct JRBLinkCore.jrb_linked_core_inhabited as [lp Hcore].
    destruct (jrb_linked_core_wall_pushout_grounded lp Hcore) as (Hc & Hfl & Hfw & Hrwr & _).
    destruct (jrb_core_resolves_wall_globals lp Hcore) as (Hdyn & Hstat & Hnc & Hcam).
    exists lp. repeat split; assumption.
  - exact wcp_demo_wall_mem_inhabited.
  - intros x1 y1 offY z1 y_eff off z'.
    split; [| split; [| split; [| split; [| split]]]].
    + unfold x1, y1, offY, z1, y_eff, wall_surf_hits_f32, wall_proj_passes_f32,
             wcp_demo_wall, WCP_SURFACE_CAMERA_BOUNDARY, WCP_SURFACE_VANISH_CAP_WALLS;
      cbn [ws_type ws_flags ws_lowerY ws_upperY ws_v1x ws_v1y ws_v1z
           ws_v2x ws_v2y ws_v2z ws_v3x ws_v3y ws_v3z ws_nx ws_ny ws_nz ws_oo];
      repeat split; try discriminate; try (vm_compute; reflexivity);
      change (negb (Int.eq (Int.and (Int.repr 0) (Int.repr 8)) Int.zero)) with false;
      change (Float32.cmp Cgt (Float32.of_int (Int.repr 1)) WCP_F32_ZERO) with true;
      repeat split; vm_compute; reflexivity.
    + unfold x1, OpSurfaceCollision.f32_to_s16_Z; vm_compute; reflexivity.
    + unfold z1, OpSurfaceCollision.f32_to_s16_Z; vm_compute; reflexivity.
    + unfold off, x1, y1, offY, z1, y_eff, f32_wall_offset, wcp_demo_wall; vm_compute; lra.
    + unfold z', off, x1, y1, offY, z1, y_eff, f32_wall_push_coord, f32_wall_offset, wcp_demo_wall, WCP_F32_50; vm_compute; lra.
    + unfold z', off, x1, y1, offY, z1, y_eff, f32_wall_push_coord, f32_wall_offset, wcp_demo_wall, WCP_F32_50; vm_compute; lra.
Qed.

(* ======================================================================= *)
(* 6. Master Export Certificate                                            *)
(* ======================================================================= *)

Record OpWallCollisionPushoutCertificate : Prop := mkOpWallCollisionPushoutCert {
  wcp_cert_grounded :
    forall lp, JRBLinkCore.jrb_linked_core lp ->
      OpSurfaceCollision.cenv_has_sc (globalenv lp) /\
      JRBLinkCore.resolves_lp lp SC._find_wall_collisions_from_list
        (Internal SC.f_find_wall_collisions_from_list) /\
      JRBLinkCore.resolves_lp lp SC._find_wall_collisions
        (Internal SC.f_find_wall_collisions) /\
      JRBLinkCore.resolves_lp lp M._resolve_and_return_wall_collisions
        (Internal M.f_resolve_and_return_wall_collisions) /\
      (OpPerformStepLoops.find_wall_call_args MS._resolve_and_return_wall_collisions
         (fn_body MS.f_perform_ground_quarter_step) =
         [(Some OpPerformStepLoops.F32_BITS_30, Some OpPerformStepLoops.F32_BITS_24);
          (Some OpPerformStepLoops.F32_BITS_60, Some OpPerformStepLoops.F32_BITS_50)] /\
       OpPerformStepLoops.find_wall_call_args MS._resolve_and_return_wall_collisions
         (fn_body MS.f_perform_air_quarter_step) =
         [(Some OpPerformStepLoops.F32_BITS_150, Some OpPerformStepLoops.F32_BITS_50);
          (Some OpPerformStepLoops.F32_BITS_30, Some OpPerformStepLoops.F32_BITS_50)]);
  wcp_cert_globals :
    forall lp, JRBLinkCore.jrb_linked_core lp ->
      (exists b, Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b) /\
      (exists b, Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b) /\
      (exists b, Genv.find_symbol (globalenv lp) SC._gNumCalls = Some b) /\
      (exists b, Genv.find_symbol (globalenv lp) SC._gCheckingSurfaceCollisionsForCamera = Some b);
  wcp_cert_generic_no_tunneling_NE_ZR :
    forall rm nx ny nz oo x0 y0 z0 x1 y1 z1 rad,
      f32_fin nx -> f32_fin ny -> f32_fin nz -> f32_fin oo ->
      f32_fin x1 -> f32_fin y1 -> f32_fin z1 -> f32_fin rad ->
      (Rabs (f32_R nx) <= 1001 / 1000)%R ->
      (Rabs (f32_R ny) <= 1001 / 1000)%R ->
      (Rabs (f32_R nz) <= 1001 / 1000)%R ->
      (999 / 1000 <= f32_R nx * f32_R nx + f32_R nz * f32_R nz <= 1001 / 1000)%R ->
      (Rabs (f32_R oo) <= 25000)%R ->
      (Rabs (f32_R x1) <= 8192)%R ->
      (Rabs (f32_R y1) <= 8192)%R ->
      (Rabs (f32_R z1) <= 8192)%R ->
      f32_R rad = 50%R ->
      (0 <= f32_R nx * x0 + f32_R ny * y0 + f32_R nz * z0 + f32_R oo)%R ->
      ((f32_R x1 - x0) * (f32_R x1 - x0) + (f32_R z1 - z0) * (f32_R z1 - z0) < 31 * 31)%R ->
      (Rabs (f32_R ny * (f32_R y1 - y0)) <= 15)%R ->
      let off := f32_wall_offset rm nx ny nz oo x1 y1 z1 in
      let d_in := (f32_R nx * f32_R x1 + f32_R ny * f32_R y1 + f32_R nz * f32_R z1 + f32_R oo)%R in
      f32_fin off /\
      (-47 < d_in)%R /\
      (-50 < f32_R off)%R /\
      (((50 < f32_R off)%R /\ (49 < d_in)%R) \/
       ((-50 <= f32_R off <= 50)%R /\
        let x' := f32_wall_push_coord rm x1 nx rad off in
        let z' := f32_wall_push_coord rm z1 nz rad off in
        let d_post := (f32_R nx * f32_R x' + f32_R ny * f32_R y1 + f32_R nz * f32_R z' + f32_R oo)%R in
        f32_fin x' /\ f32_fin z' /\ (49 < d_post)%R /\ (d_post < 51)%R));
  wcp_cert_fwcfl_singleton :
    forall ge m b_sn b_s b_cam ws b_cd o_cd dx0 dy0 dz0 offY rad nw0 t m' vres,
      OpSurfaceCollision.cenv_has_sc ge ->
      Ptrofs.unsigned o_cd + 40 <= Ptrofs.modulus ->
      b_sn <> b_cd -> b_s <> b_cd ->
      Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
      Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
      Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 0)) = Some Vnullptr ->
      Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 4)) = Some (Vptr b_s Ptrofs.zero) ->
      wall_surface_in_mem m b_s ws ->
      Float32.cmp Cgt rad WCP_F32_200 = false ->
      wall_surf_hits_f32 ws dx0 (Float32.add dy0 offY) dz0 rad ->
      Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx0) ->
      Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
      Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz0) ->
      Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 12))) = Some (Vsingle offY) ->
      Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 16))) = Some (Vsingle rad) ->
      0 <= nw0 < 4 ->
      Mem.loadv Mint16signed m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr nw0)) ->
      eval_funcall function_entry2 ge m (Internal SC.f_find_wall_collisions_from_list)
        [Vptr b_sn Ptrofs.zero; Vptr b_cd o_cd] t m' vres ->
      let off := f32_wall_offset BinarySingleNaN.mode_NE
                   (ws_nx ws) (ws_ny ws) (ws_nz ws) (ws_oo ws) dx0 (Float32.add dy0 offY) dz0 in
      let dx1 := f32_wall_push_coord BinarySingleNaN.mode_NE dx0 (ws_nx ws) rad off in
      let dz1 := f32_wall_push_coord BinarySingleNaN.mode_NE dz0 (ws_nz ws) rad off in
      t = E0 /\ vres = Vint Int.one /\
      Mem.unchanged_on (fun b _ => b <> b_cd) m m' /\
      Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx1) /\
      Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
      Mem.loadv Mfloat32 m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz1) /\
      Mem.loadv Mint16signed m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr (nw0 + 1))) /\
      Mem.loadv Mptr m' (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr (24 + 4 * nw0)))) = Some (Vptr b_s Ptrofs.zero);
  wcp_cert_fwcfl_list :
    forall ge m v_sn nodes b_cd o_cd dx0 dy0 dz0 offY rad nw0 t m' vres,
      OpSurfaceCollision.cenv_has_sc ge ->
      Ptrofs.unsigned o_cd + 40 <= Ptrofs.modulus ->
      wall_node_list_in_mem m b_cd v_sn nodes ->
      Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 0))) = Some (Vsingle dx0) ->
      Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
      Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 8))) = Some (Vsingle dz0) ->
      Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 12))) = Some (Vsingle offY) ->
      Mem.loadv Mfloat32 m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 16))) = Some (Vsingle rad) ->
      0 <= nw0 <= 4 ->
      Mem.loadv Mint16signed m (Vptr b_cd (Ptrofs.add o_cd (Ptrofs.repr 22))) = Some (Vint (Int.repr nw0)) ->
      eval_funcall function_entry2 ge m (Internal SC.f_find_wall_collisions_from_list)
        [v_sn; Vptr b_cd o_cd] t m' vres ->
      let rad_eff := if Float32.cmp Cgt rad WCP_F32_200 then WCP_F32_200 else rad in
      t = E0 /\ Mem.unchanged_on (fun b _ => b <> b_cd) m m' /\
      exists (nhits : Z) (dx' dz' : float32),
        0 <= nhits <= Z.of_nat (length nodes) /\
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
              Some (Vptr b_hit Ptrofs.zero)) /\
        (forall b_cam,
          b_cam <> b_cd ->
          Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
          Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
          (exists b_sn b_s ws, In (b_sn, b_s, ws) nodes /\
                               wall_surf_hits_f32 ws dx0 (Float32.add dy0 offY) dz0 rad_eff) ->
          nhits >= 1);
  wcp_cert_rwr_singleton :
    forall lp m b_pos o_pos b_dyn b_stat b_nc b_cam b_sn b_s ws dx0 dy0 dz0 offY rad sx sz t m' vres,
      JRBLinkCore.jrb_linked_core lp ->
      let ge := globalenv lp in
      Ptrofs.unsigned o_pos + 12 <= Ptrofs.modulus ->
      b_nc <> b_pos -> Mem.valid_block m b_nc ->
      Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b_dyn ->
      Genv.find_symbol ge SC._gStaticSurfacePartition = Some b_stat ->
      Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
      Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
      Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
      Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx0) ->
      Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
      Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz0) ->
      OpSurfaceCollision.f32_to_s16_Z dx0 = Some sx ->
      OpSurfaceCollision.f32_to_s16_Z dz0 = Some sz ->
      -8192 < sx < 8192 -> -8192 < sz < 8192 ->
      let cx := (sx + 8192) / 1024 in
      let cz := (sz + 8192) / 1024 in
      Mem.loadv Mptr m (Vptr b_dyn (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some Vnullptr ->
      Mem.loadv Mptr m (Vptr b_stat (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some (Vptr b_sn Ptrofs.zero) ->
      Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 0)) = Some Vnullptr ->
      Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 4)) = Some (Vptr b_s Ptrofs.zero) ->
      wall_surface_in_mem m b_s ws ->
      Float32.cmp Cgt rad WCP_F32_200 = false ->
      wall_surf_hits_f32 ws dx0 (Float32.add dy0 offY) dz0 rad ->
      eval_funcall function_entry2 ge m (Internal M.f_resolve_and_return_wall_collisions)
        [Vptr b_pos o_pos; Vsingle offY; Vsingle rad] t m' vres ->
      let off := f32_wall_offset BinarySingleNaN.mode_NE
                   (ws_nx ws) (ws_ny ws) (ws_nz ws) (ws_oo ws) dx0 (Float32.add dy0 offY) dz0 in
      let dx1 := f32_wall_push_coord BinarySingleNaN.mode_NE dx0 (ws_nx ws) rad off in
      let dz1 := f32_wall_push_coord BinarySingleNaN.mode_NE dz0 (ws_nz ws) rad off in
      t = E0 /\ vres = Vptr b_s Ptrofs.zero /\
      Mem.unchanged_on (fun b _ => b <> b_pos /\ b <> b_nc) m m' /\
      Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx1) /\
      Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
      Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz1);
  wcp_cert_rwr_list :
    forall lp m b_pos o_pos b_dyn b_stat b_nc b_cam v_stat nodes dx0 dy0 dz0 offY rad sx sz t m' vres,
      JRBLinkCore.jrb_linked_core lp ->
      let ge := globalenv lp in
      Ptrofs.unsigned o_pos + 12 <= Ptrofs.modulus ->
      b_nc <> b_pos -> Mem.valid_block m b_nc ->
      Z.of_nat (length nodes) < Int.modulus ->
      Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b_dyn ->
      Genv.find_symbol ge SC._gStaticSurfacePartition = Some b_stat ->
      Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
      Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
      Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
      Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx0) ->
      Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
      Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz0) ->
      OpSurfaceCollision.f32_to_s16_Z dx0 = Some sx ->
      OpSurfaceCollision.f32_to_s16_Z dz0 = Some sz ->
      -8192 < sx < 8192 -> -8192 < sz < 8192 ->
      let cx := (sx + 8192) / 1024 in
      let cz := (sz + 8192) / 1024 in
      Mem.loadv Mptr m (Vptr b_dyn (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some Vnullptr ->
      Mem.loadv Mptr m (Vptr b_stat (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some v_stat ->
      (forall b_cd, ~ Mem.valid_block m b_cd -> wall_node_list_in_mem m b_cd v_stat nodes) ->
      Float32.cmp Cgt rad WCP_F32_200 = false ->
      (exists b_sn b_s ws, In (b_sn, b_s, ws) nodes /\
                           wall_surf_hits_f32 ws dx0 (Float32.add dy0 offY) dz0 rad) ->
      eval_funcall function_entry2 ge m (Internal M.f_resolve_and_return_wall_collisions)
        [Vptr b_pos o_pos; Vsingle offY; Vsingle rad] t m' vres ->
      t = E0 /\ Mem.unchanged_on (fun b _ => b <> b_pos /\ b <> b_nc) m m' /\
      exists (dx' dz' : float32) (b_hit : block),
        vres = Vptr b_hit Ptrofs.zero /\
        In b_hit (map (fun p => snd (fst p)) nodes) /\
        Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx') /\
        Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
        Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz');
  wcp_cert_linked_no_tunneling :
    forall lp px y0 pz vx vz dy0 offY ws,
      JRBLinkCore.jrb_linked_core lp ->
      let x1 := OpMarioStep.f32_air_intended px vx in
      let z1 := OpMarioStep.f32_air_intended pz vz in
      let y_eff := Float32.add dy0 offY in
      let off := f32_wall_offset BinarySingleNaN.mode_NE
                   (ws_nx ws) (ws_ny ws) (ws_nz ws) (ws_oo ws) x1 y_eff z1 in
      let d_in := (f32_R (ws_nx ws) * f32_R x1 + f32_R (ws_ny ws) * f32_R y_eff +
                   f32_R (ws_nz ws) * f32_R z1 + f32_R (ws_oo ws))%R in
      f32_fin px -> f32_fin pz -> f32_fin vx -> f32_fin vz -> f32_fin y_eff ->
      f32_fin (ws_nx ws) -> f32_fin (ws_ny ws) -> f32_fin (ws_nz ws) -> f32_fin (ws_oo ws) ->
      (Rabs (f32_R px) <= 8192)%R -> (Rabs (f32_R pz) <= 8192)%R ->
      (f32_R vx * f32_R vx + f32_R vz * f32_R vz < 120 * 120)%R ->
      (Rabs (f32_R x1) <= 8192)%R -> (Rabs (f32_R y_eff) <= 8192)%R -> (Rabs (f32_R z1) <= 8192)%R ->
      (Rabs (f32_R (ws_nx ws)) <= 1001 / 1000)%R ->
      (Rabs (f32_R (ws_ny ws)) <= 1001 / 1000)%R ->
      (Rabs (f32_R (ws_nz ws)) <= 1001 / 1000)%R ->
      (999 / 1000 <= f32_R (ws_nx ws) * f32_R (ws_nx ws) +
                     f32_R (ws_nz ws) * f32_R (ws_nz ws) <= 1001 / 1000)%R ->
      (Rabs (f32_R (ws_oo ws)) <= 25000)%R ->
      (0 <= f32_R (ws_nx ws) * f32_R px + f32_R (ws_ny ws) * y0 +
            f32_R (ws_nz ws) * f32_R pz + f32_R (ws_oo ws))%R ->
      (Rabs (f32_R (ws_ny ws) * (f32_R y_eff - y0)) <= 15)%R ->
      f32_fin off /\ (-47 < d_in)%R /\ (-50 < f32_R off)%R /\
      (((50 < f32_R off)%R /\ (49 < d_in)%R) \/
       ((-50 <= f32_R off <= 50)%R /\
        let dx1 := f32_wall_push_coord BinarySingleNaN.mode_NE x1 (ws_nx ws) WCP_F32_50 off in
        let dz1 := f32_wall_push_coord BinarySingleNaN.mode_NE z1 (ws_nz ws) WCP_F32_50 off in
        let d_post := (f32_R (ws_nx ws) * f32_R dx1 + f32_R (ws_ny ws) * f32_R y_eff +
                       f32_R (ws_nz ws) * f32_R dz1 + f32_R (ws_oo ws))%R in
        f32_fin dx1 /\ f32_fin dz1 /\ (49 < d_post)%R /\ (d_post < 51)%R /\
        (forall m b_pos o_pos b_dyn b_stat b_nc b_cam b_sn b_s sx sz t m' vres,
          let ge := globalenv lp in
          Ptrofs.unsigned o_pos + 12 <= Ptrofs.modulus ->
          b_nc <> b_pos -> Mem.valid_block m b_nc ->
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
          -8192 < sx < 8192 -> -8192 < sz < 8192 ->
          let cx := (sx + 8192) / 1024 in
          let cz := (sz + 8192) / 1024 in
          Mem.loadv Mptr m (Vptr b_dyn (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some Vnullptr ->
          Mem.loadv Mptr m (Vptr b_stat (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some (Vptr b_sn Ptrofs.zero) ->
          Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 0)) = Some Vnullptr ->
          Mem.loadv Mptr m (Vptr b_sn (Ptrofs.repr 4)) = Some (Vptr b_s Ptrofs.zero) ->
          wall_surface_in_mem m b_s ws ->
          ws_type ws <> WCP_SURFACE_CAMERA_BOUNDARY ->
          ws_type ws <> WCP_SURFACE_VANISH_CAP_WALLS ->
          Float32.cmp Clt y_eff (Float32.of_int (Int.repr (ws_lowerY ws))) = false ->
          Float32.cmp Cgt y_eff (Float32.of_int (Int.repr (ws_upperY ws))) = false ->
          wall_proj_passes_f32 ws x1 y_eff z1 ->
          eval_funcall function_entry2 ge m (Internal M.f_resolve_and_return_wall_collisions)
            [Vptr b_pos o_pos; Vsingle offY; Vsingle WCP_F32_50] t m' vres ->
          t = E0 /\ vres = Vptr b_s Ptrofs.zero /\
          Mem.unchanged_on (fun b _ => b <> b_pos /\ b <> b_nc) m m' /\
          Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx1) /\
          Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
          Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz1))));
  wcp_cert_nonvacuous :
    (exists lp,
      JRBLinkCore.jrb_linked_core lp /\
      OpSurfaceCollision.cenv_has_sc (globalenv lp) /\
      (exists b, Genv.find_symbol (globalenv lp) SC._find_wall_collisions_from_list = Some b /\
                 Genv.find_funct_ptr (globalenv lp) b = Some (Internal SC.f_find_wall_collisions_from_list)) /\
      (exists b, Genv.find_symbol (globalenv lp) SC._find_wall_collisions = Some b /\
                 Genv.find_funct_ptr (globalenv lp) b = Some (Internal SC.f_find_wall_collisions)) /\
      (exists b, Genv.find_symbol (globalenv lp) M._resolve_and_return_wall_collisions = Some b /\
                 Genv.find_funct_ptr (globalenv lp) b = Some (Internal M.f_resolve_and_return_wall_collisions)) /\
      (exists b, Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b) /\
      (exists b, Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b) /\
      (exists b, Genv.find_symbol (globalenv lp) SC._gNumCalls = Some b) /\
      (exists b, Genv.find_symbol (globalenv lp) SC._gCheckingSurfaceCollisionsForCamera = Some b)) /\
    (exists m b_cd b_sn b_s,
      wall_node_list_in_mem m b_cd (Vptr b_sn Ptrofs.zero) [(b_sn, b_s, wcp_demo_wall)]) /\
    let x1 := Float32.of_int (Int.repr 0) in
    let y1 := Float32.of_int (Int.repr 0) in
    let offY := Float32.of_int (Int.repr 60) in
    let z1 := Float32.of_int (Int.repr (-685)) in
    let y_eff := Float32.add y1 offY in
    let off := f32_wall_offset BinarySingleNaN.mode_NE
                 (ws_nx wcp_demo_wall) (ws_ny wcp_demo_wall) (ws_nz wcp_demo_wall) (ws_oo wcp_demo_wall) x1 y_eff z1 in
    let z' := f32_wall_push_coord BinarySingleNaN.mode_NE z1 (ws_nz wcp_demo_wall) WCP_F32_50 off in
    wall_surf_hits_f32 wcp_demo_wall x1 y_eff z1 WCP_F32_50 /\
    OpSurfaceCollision.f32_to_s16_Z x1 = Some 0 /\
    OpSurfaceCollision.f32_to_s16_Z z1 = Some (-685) /\
    f32_R off = (-16)%R /\
    f32_R z' = (-619)%R /\
    (49 < f32_R (ws_nz wcp_demo_wall) * f32_R z' + f32_R (ws_oo wcp_demo_wall))%R
}.

Theorem op_wall_collision_pushout_certified : OpWallCollisionPushoutCertificate.
Proof.
  exact (mkOpWallCollisionPushoutCert
           jrb_linked_core_wall_pushout_grounded
           jrb_core_resolves_wall_globals
           generic_wall_no_tunneling_lt_120
           op_find_wall_collisions_from_list_singleton_hit
           op_find_wall_collisions_from_list_list_hit
           op_resolve_and_return_wall_collisions_singleton_pushout
           op_resolve_and_return_wall_collisions_list_hit
           op_linked_wall_no_tunneling_lt_120
           op_wall_collision_pushout_nonvacuous_witness).
Qed.

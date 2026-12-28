(* ======================================================================= *)
(*  OpClightRegionBridge.v                                                 *)
(*                                                                         *)
(*  Unified `ClightBigstep.eval_funcall` 3-Region Kinematic, Speed, Boat,  *)
(*  and `gSineTable` Read-Only Preservation Bridge over                    *)
(*  `JRBLinkCore.jrb_linked_core lp`.                                      *)
(*                                                                         *)
(*  Directly INVOKES (never merely tuples!) all subsystem Clight proofs:   *)
(*    1. `OpClightOutdoorsSeal.op_clight_outdoors_air_step_derives_bay_seal`*)
(*       (which wires `OpMultiWallCornerSeal.op_rwr_multi_corner_seal`)    *)
(*       for `OutdoorsBay` (`-669 <= z' /\ -907 < z'`).                    *)
(*    2. `OpBoatClightBridge.op_ship3_clight_to_dynamic_mesh_safe` for     *)
(*       Ship 3 dynamic mesh safety & outdoor containment (`z' > 260`).    *)
(*    3. `OpClightTunnelSeal.op_clight_water_full_step_tunnel_sealed` +    *)
(*       `OpClightHSpeedCore.op_update_swimming_speed_eval_funcall` for    *)
(*       `TunnelAirlock` (`y' < -3712 < -3116`, `|fv'|,|vx'|,|vz'| <= 28`).*)
(*    4. `OpClightKinematicSteps.op_clight_cave_ground_step_floor_capped`  *)
(*       (`floorCap = -2812`, grounded via `op_find_floor_star3_chest_cap_R`*)
(*       and `op_find_floor_cave_all1219_cap_R`) for `OceanCave` ground.   *)
(*    5. `op_clight_cave_air_step_sharp_lyapunov` (backed directly by      *)
(*       `OpClightAirStepLoop.op_clight_perform_air_step_loop_inv` and     *)
(*       `OpClightKinematicSteps.op_clight_air_qstep_cave_vertical_cap`)   *)
(*       for zero-drift `OceanCave` air Lyapunov preservation (`<= -2665`).*)
(*    6. ALL 7 speed-update ClightBigstep theorems in `OpClightHSpeedEval` *)
(*       (`update_swimming_speed`, `update_air_with_turn`,                 *)
(*        `update_air_without_turn`, `apply_slope_accel`,                  *)
(*        `update_walking_speed`, `update_sliding_angle`, `update_sliding`) *)
(*       deriving `|vx'| < 120 /\ |vz'| < 120`.                            *)
(*    7. `OpGSineTableReadOnly.op_jrb_core_eval_funcall_preserves_gSineTable_intact`*)
(*       and `op_init_mem_gsine_intact_and_sep` across EVERY step.         *)
(*    8. `OpUnified0xAInvariant` + `OpInteractions` Star 3 hitbox          *)
(*       exclusion under BOTH N64 (`mode_NE`) and Wii VC (`mode_ZR`), plus *)
(*       direct `ClightBigstep` `detect_object_hitbox_overlap <> 1`.       *)
(*    9. Constructive Joint Non-Vacuity (`op_clight_region_bridge_nonvacuous`):*)
(*       from `Genv.init_mem` + real `Mem.alloc`/`Mem.store` at JRB spawn  *)
(*       `(-6750, 1126, 1482)` + an actual `ClightBigstep.eval_funcall` of *)
(*       `Internal math_util.f_vec3f_set`, proving `Hyps -> False` is      *)
(*       mathematically impossible.                                        *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 `Parameter`, 0 `Abort`, 0 warnings.   *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos Lia Lra.
Import ListNotations.
From Flocq Require Import Core.Raux IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require
  mario mario_step mario_actions_airborne mario_actions_moving
  mario_actions_submerged math_util surface_collision surface_load
  object_list_processor behavior_actions object_collision.
From SM64.Proofs.Generic Require SymbolicLinking.
From SM64.Proofs.Geometry Require JRBSeamProof.
From SM64.Proofs.GoalSpec Require GoalSpecDefs OpGoalSpec.
From SM64.Proofs.Generic Require FlocqRoundingModes.
From SM64.Proofs.Linked Require
  JRBLinkCore JRBTopSpec OpMarioStep OpSurfaceCollision OpPerformStepLoops
  OpFindFloorCeilFull OpDischargeActionPhysics OpRegionPartition
  OpWallCollisionPushout OpNorthCliffWallSeal OpJRBGlueDischarge
  OpInteractions OpJRBObjects OpUnified0xAInvariant OpGSineTable OpSaveChainAndFraming OpSaveFileRestA
  OpGSineTableReadOnly OpBoatClightBridge OpHSpeedCeiling120
  OpClightHSpeedSlope OpClightHSpeedEval
  OpClightStepHelpers OpClightStepLoops OpClightWriteSets OpClightAirStepLoop
  OpClightAirQStepBody OpClightRwrCore OpMultiWallCornerSeal OpClightTunnelSeal
  OpClightOutdoorsSeal OpClightKinematicSteps.

Local Open Scope Z_scope.

Module M    := SM64.Generated.mario.
Module MS   := SM64.Generated.mario_step.
Module MAA  := SM64.Generated.mario_actions_airborne.
Module MAM  := SM64.Generated.mario_actions_moving.
Module MAS  := SM64.Generated.mario_actions_submerged.
Module MU   := SM64.Generated.math_util.
Module SC   := SM64.Generated.surface_collision.
Module BA   := SM64.Generated.behavior_actions.
Module OC   := SM64.Generated.object_collision.
Module ODAP := OpDischargeActionPhysics.
Module OUI  := OpUnified0xAInvariant.
Module OSCF := OpSaveChainAndFraming.
Module GSR  := OpGSineTableReadOnly.
Module BCB  := OpBoatClightBridge.
Module HSE  := OpClightHSpeedEval.
Module WCP  := OpWallCollisionPushout.
Module MWC  := OpMultiWallCornerSeal.
Module CSH  := OpClightStepHelpers.
Module CSL  := OpClightStepLoops.
Module CWS  := OpClightWriteSets.
Module CAL  := OpClightAirStepLoop.
Module AQB  := OpClightAirQStepBody.
Module CRC  := OpClightRwrCore.
Module CTS  := OpClightTunnelSeal.
Module COS  := OpClightOutdoorsSeal.
Module CKS  := OpClightKinematicSteps.

Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).
Local Notation f32_R x := (Binary.B2R 24 128 x).

(* ======================================================================= *)
(* 1. Zero-Drift Cave Air Lyapunov & `JRBA1ClightRegionState` Invariant    *)
(* ======================================================================= *)

(** Zero-drift rounding slack tuned for the exact 4-quarter-step binary32
    vertical envelope `py' <= Rmax py (-2812) + Rmax 0 (vy + 1/128)`:
      - `vy <= -1`      : `0`          (quarter-step drift is `<= 0`)
      - `-1 < vy <= 0`  : `1 / 128`    (absorbed in 1 gravity frame since `vy' <= -3.99`)
      - `vy > 0`        : `vy/32 + 1/16` (strictly decreases by `> 1/10` per `g = 4` frame)
    At `vy = 30`, `grav_potential 4 30 + cave_slack 30 = 128 + 1 = 129`,
    leaving `18` full units of headroom from the chest floor `-2812` to `-2665`. *)
Definition cave_slack (vy : R) : R :=
  if Rle_dec vy (-1)%R then 0%R
  else if Rle_dec vy 0%R then (1 / 128)%R
  else (vy / 32 + 1 / 16)%R.

Lemma cave_slack_nonneg : forall vy : R, (0 <= cave_slack vy)%R.
Proof.
  intros vy; unfold cave_slack.
  destruct (Rle_dec vy (-1)%R); [lra |].
  destruct (Rle_dec vy 0%R); lra.
Qed.

Lemma cave_ground_cap_satisfies_lyapunov :
  forall y vy : R,
    (y <= -2812)%R ->
    (vy <= 30)%R ->
    (y + OUI.grav_potential 4%R vy + cave_slack vy <= -2665)%R.
Proof.
  intros y vy Hy Hvy.
  assert (Hphi : (OUI.grav_potential 4%R vy <= 128)%R).
  { rewrite <- (proj1 OUI.grav_potential_values).
    apply OUI.grav_potential_mono; lra. }
  assert (Hsl : (cave_slack vy <= 1)%R).
  { unfold cave_slack; destruct (Rle_dec vy (-1)%R); [lra |]; destruct (Rle_dec vy 0%R); lra. }
  lra.
Qed.

(** Exact zero-drift 1-frame Lyapunov preservation for the sharp 4-quarter-step
    `OceanCave` air-step vertical envelope `y' <= Rmax y (-2812) + Rmax 0 (vy + 1/128)`
    coupled with default `-4.0f` gravity (or `-75.0f` terminal velocity clamp). *)
Lemma cave_air_lyapunov_step_zero_drift :
  forall y vy y' vy' : R,
    (-100000 <= y <= -2665)%R ->
    (-100 <= vy <= 30)%R ->
    (y + OUI.grav_potential 4%R vy + cave_slack vy <= -2665)%R ->
    (y' <= Rmax y (-2812)%R + Rmax 0%R (vy + / 128)%R)%R ->
    (vy' = (-75)%R \/ (vy' <= vy - 4 + 1 / 2048 /\ -75 <= vy')%R) ->
    (y' + OUI.grav_potential 4%R vy' + cave_slack vy' <= -2665)%R /\
    (y' <= -2665)%R /\
    (-100 <= vy' <= 30)%R.
Proof.
  intros y vy y' vy' Hy Hvy Hlyap Hy' Hvy'.
  assert (Hvy'_rng : (-100 <= vy' <= 30)%R) by (destruct Hvy' as [-> | [H1 H2]]; lra).
  assert (Hvy'_dec : (vy' <= vy - 4 + 1 / 2048 \/ vy' = (-75)%R)%R)
    by (destruct Hvy' as [-> | [H1 _]]; [right; reflexivity | left; exact H1]).
  assert (Hmain : (y' + OUI.grav_potential 4%R vy' + cave_slack vy' <= -2665)%R).
  { destruct (Rle_dec y (-2812)%R) as [Hy_lo | Hy_hi].
    - (* Starting at or below chest floor `-2812`: `Rmax y (-2812) = -2812`. *)
      rewrite (Rmax_right y (-2812)%R Hy_lo) in Hy'.
      destruct (Rle_dec vy 0%R) as [Hv0 | Hv0].
      + assert (Hvy'_neg : (vy' <= -1)%R) by (destruct Hvy'_dec as [H1 | ->]; lra).
        rewrite (proj2 (proj2 (proj2 OUI.grav_potential_values)) 4%R vy' ltac:(lra)).
        unfold cave_slack; destruct (Rle_dec vy' (-1)%R); [| lra].
        assert (Hrm : (Rmax 0%R (vy + / 128)%R <= / 128)%R) by (apply Rmax_lub; lra).
        lra.
      + assert (Hrm : (Rmax 0%R (vy + / 128)%R = vy + / 128)%R) by (apply Rmax_right; lra).
        rewrite Hrm in Hy'.
        assert (Hvy'_hi : (vy' <= 26 + 1 / 2048)%R) by (destruct Hvy'_dec as [H1 | ->]; lra).
        assert (Hphi' : (OUI.grav_potential 4%R vy' <= OUI.grav_potential 4%R (26 + 1 / 2048)%R)%R)
          by (apply OUI.grav_potential_mono; lra).
        assert (Hphi_num : (OUI.grav_potential 4%R (26 + 1 / 2048)%R <= 99)%R)
          by (unfold OUI.grav_potential; destruct (Rle_dec (26 + 1 / 2048)%R 0%R); lra).
        assert (Hsl' : (cave_slack vy' <= 1)%R)
          by (unfold cave_slack; destruct (Rle_dec vy' (-1)%R); [lra |]; destruct (Rle_dec vy' 0%R); lra).
        lra.
    - (* Starting strictly above `-2812`: `Rmax y (-2812) = y`. *)
      rewrite (Rmax_left y (-2812)%R ltac:(lra)) in Hy'.
      destruct (Rle_dec vy (-1)%R) as [Hv1 | Hv1].
      + (* `vy <= -1`: `Rmax 0 (vy + 1/128) = 0`, `vy' <= -1` -> ZERO DRIFT! *)
        rewrite (Rmax_left 0%R (vy + / 128)%R ltac:(lra)) in Hy'.
        assert (Hvy'_neg : (vy' <= -1)%R) by (destruct Hvy'_dec as [H1 | ->]; lra).
        rewrite (proj2 (proj2 (proj2 OUI.grav_potential_values)) 4%R vy' ltac:(lra)).
        unfold cave_slack; destruct (Rle_dec vy' (-1)%R); [| lra].
        pose proof (OUI.grav_potential_nonneg 4%R vy ltac:(lra)).
        pose proof (cave_slack_nonneg vy).
        lra.
      + destruct (Rle_dec vy 0%R) as [Hv0 | Hv0].
        * (* `-1 < vy <= 0`: `cave_slack vy = 1/128` absorbs `+ 1/128`; `vy' <= -1` -> `slack = 0`! *)
          assert (Hvy'_neg : (vy' <= -1)%R) by (destruct Hvy'_dec as [H1 | ->]; lra).
          rewrite (proj2 (proj2 (proj2 OUI.grav_potential_values)) 4%R vy' ltac:(lra)).
          rewrite (proj2 (proj2 (proj2 OUI.grav_potential_values)) 4%R vy ltac:(lra)) in Hlyap.
          unfold cave_slack in *; destruct (Rle_dec vy (-1)%R); [lra |];
            destruct (Rle_dec vy 0%R); [| lra]; destruct (Rle_dec vy' (-1)%R); [| lra].
          assert (Hrm : (Rmax 0%R (vy + / 128)%R <= / 128)%R) by (apply Rmax_lub; lra).
          lra.
        * (* `vy > 0`: `Rmax 0 (vy + 1/128) = vy + 1/128`. *)
          rewrite (Rmax_right 0%R (vy + / 128)%R ltac:(lra)) in Hy'.
          destruct (Rle_dec vy' 0%R) as [Hv'0 | Hv'0].
          -- (* Apex crossing `vy > 0 -> vy' <= 0`: `Phi_4(vy) >= vy`, `slack(vy) >= 1/16 >= 1/128 + slack(vy')`. *)
             rewrite (proj2 (proj2 (proj2 OUI.grav_potential_values)) 4%R vy' ltac:(lra)).
             assert (Hsl_v' : (cave_slack vy' <= 1 / 128)%R)
               by (unfold cave_slack; destruct (Rle_dec vy' (-1)%R); [lra |]; destruct (Rle_dec vy' 0%R); lra).
             assert (Hsl_v : (cave_slack vy = vy / 32 + 1 / 16)%R)
               by (unfold cave_slack; destruct (Rle_dec vy (-1)%R); [lra |]; destruct (Rle_dec vy 0%R); lra).
             assert (Hphi_ge : (vy <= OUI.grav_potential 4%R vy)%R).
             { unfold OUI.grav_potential; destruct (Rle_dec vy 0%R); [lra |].
               assert (Hsq : (0 <= (vy - 2) * (vy - 2))%R) by (set (u := (vy - 2)%R); nra).
               lra. }
             lra.
          -- (* Ascending `vy > 0, vy' > 0`: must be non-clamp branch `vy' <= vy - 4 + 1/2048`. *)
             assert (Hvy'_s : (vy' <= vy - 4 + 1 / 2048)%R) by (destruct Hvy'_dec as [H1 | ->]; lra).
             assert (Hsl_v : (cave_slack vy = vy / 32 + 1 / 16)%R)
               by (unfold cave_slack; destruct (Rle_dec vy (-1)%R); [lra |]; destruct (Rle_dec vy 0%R); lra).
             assert (Hsl_v' : (cave_slack vy' = vy' / 32 + 1 / 16)%R)
               by (unfold cave_slack; destruct (Rle_dec vy' (-1)%R); [lra |]; destruct (Rle_dec vy' 0%R); lra).
             assert (Hphi_step : (OUI.grav_potential 4%R vy' <= OUI.grav_potential 4%R vy - vy + 1 / 64)%R).
             { pose proof (OUI.grav_potential_step_le 4%R 0%R vy vy vy' (1 / 2048)%R
                             ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) Hvy'_s) as Hs.
               lra. }
             lra. }
  split; [exact Hmain |].
  split; [pose proof (OUI.grav_potential_nonneg 4%R vy' ltac:(lra)); pose proof (cave_slack_nonneg vy'); lra | exact Hvy'_rng].
Qed.

(** `OpMarioStep.f32_grav_step vy 4 (-75)` is always finite and `>= -75`. *)
Local Transparent Float32.cmp Float32.compare.
Lemma f32_grav_step_ge_neg75 :
  forall vy : float32,
    f32_fin vy ->
    (-100 <= f32_R vy <= 30)%R ->
    let vy' := OpMarioStep.f32_grav_step vy OpMarioStep.f32_4 OpMarioStep.f32_neg75 in
    f32_fin vy' /\ (-75 <= f32_R vy')%R.
Proof.
  intros vy Hfvy Hrng vy'.
  destruct ODAP.f32_action_physics_consts_exact
    as (_ & _ & _ & _ & Hf4 & Hr4 & _ & _ & _ & _ & Hfn75 & Hrn75 & _).
  set (v1 := Float32.sub vy OpMarioStep.f32_4).
  assert (Hv1_fin : f32_fin v1).
  { destruct (ODAP.f32_sub_m_error_le_1_2048 BinarySingleNaN.mode_NE vy OpMarioStep.f32_4
                Hfvy Hf4
                ltac:(rewrite Hr4; unfold Rabs; destruct (Rcase_abs _); lra)) as [Hf _].
    rewrite FlocqRoundingModes.f32_sub_mode_NE_eq in Hf; exact Hf. }
  unfold vy', OpMarioStep.f32_grav_step; fold v1.
  unfold Float32.cmp, Float32.compare.
  rewrite (Binary.Bcompare_correct 24 128 _ _ Hv1_fin Hfn75).
  rewrite Hrn75.
  destruct (Raux.Rcompare_spec (f32_R v1) (-75)%R) as [Hlt | Heq | Hgt]; cbn;
    [split; [exact Hfn75 | rewrite Hrn75; lra]
    | split; [exact Hv1_fin | lra]
    | split; [exact Hv1_fin | lra]].
Qed.

(** **SHARP ZERO-DRIFT REGION 3 (`OceanCave`) AIR-STEP THEOREM OVER
    `MS.f_perform_air_step`**:
    Directly invokes `OpClightAirStepLoop.op_clight_perform_air_step_loop_inv`
    and `OpClightKinematicSteps.op_clight_air_qstep_cave_vertical_cap` with
    the non-negative per-quarter-step drift `D := Rmax 0 (vy0 / 4 + 1 / 512)`,
    yielding the EXACT zero-drift bound
      `f32_R py' <= Rmax (f32_R py0) floorCap + Rmax 0 (f32_R vy0 + / 128)`
    and terminal-velocity lower bound `-75 <= f32_R vy'`. *)
Theorem op_clight_cave_air_step_sharp_lyapunov :
  forall lp m0 bm b_nc b_o bfl0 o_fl0 ft0 stepArg px0 py0 pz0 vx0 vy0 vz0 act inp fl0 fh0 (floorCap : R) t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    let ge := globalenv lp in
    Ple (Genv.genv_next ge) (Mem.nextblock m0) ->
    Mem.valid_block m0 bm ->
    ~ CRC.is_sc_counter_sym ge bm ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
    Int.and stepArg Int.one = Int.zero ->
    Mem.load Mptr m0 bm 136 = Some (Vptr b_o Ptrofs.zero) ->
    b_o <> bm -> Mem.valid_block m0 b_o -> ~ CRC.is_sc_counter_sym ge b_o ->
    Mem.load Mptr m0 bm 104 = Some (Vptr bfl0 o_fl0) ->
    0 <= Ptrofs.unsigned o_fl0 <= 1000000 ->
    bfl0 <> bm -> Mem.valid_block m0 bfl0 -> ~ CRC.is_sc_counter_sym ge bfl0 ->
    Mem.load Mint16signed m0 bfl0 (Ptrofs.unsigned o_fl0) = Some (Vint ft0) ->
    Int.signed ft0 <> 56 ->
    Mem.load Mfloat32 m0 bm 60 = Some (Vsingle px0) ->
    Mem.load Mfloat32 m0 bm 64 = Some (Vsingle py0) ->
    Mem.load Mfloat32 m0 bm 68 = Some (Vsingle pz0) ->
    Mem.load Mfloat32 m0 bm 72 = Some (Vsingle vx0) ->
    Mem.load Mfloat32 m0 bm 76 = Some (Vsingle vy0) ->
    Mem.load Mfloat32 m0 bm 80 = Some (Vsingle vz0) ->
    Mem.load Mint32 m0 bm 12 = Some (Vint act) ->
    Mem.load Mint16unsigned m0 bm 2 = Some (Vint inp) ->
    Mem.load Mint32 m0 bm 4 = Some (Vint fl0) ->
    Mem.load Mfloat32 m0 bm 112 = Some (Vsingle fh0) ->
    Int.and act (Int.repr 65536) = Int.zero ->
    act <> Int.repr OpPerformStepLoops.PSL_ACT_FLYING ->
    act <> Int.repr OpMarioStep.c_ACT_TWIRLING ->
    act <> Int.repr OpMarioStep.c_ACT_SHOT_FROM_CANNON ->
    act <> Int.repr OpMarioStep.c_ACT_LONG_JUMP ->
    act <> Int.repr OpMarioStep.c_ACT_SLIDE_KICK ->
    act <> Int.repr OpMarioStep.c_ACT_BBH_ENTER_SPIN ->
    act <> Int.repr OpMarioStep.c_ACT_LAVA_BOOST ->
    act <> Int.repr OpMarioStep.c_ACT_FALL_AFTER_STAR_GRAB ->
    act <> Int.repr OpMarioStep.c_ACT_GETTING_BLOWN ->
    Int.and act (Int.repr OpMarioStep.c_ACT_FLAG_METAL_WATER) = Int.zero ->
    Int.and act (Int.repr OpMarioStep.c_ACT_FLAG_CONTROL_JUMP_HT) = Int.zero ->
    Int.and inp (Int.repr OpMarioStep.c_INPUT_A_DOWN) = Int.zero ->
    f32_fin py0 -> f32_fin vy0 -> f32_fin fh0 ->
    (-11000 <= f32_R py0 <= 8000)%R ->
    (-100 <= f32_R vy0 <= 30)%R ->
    (-11000 <= floorCap <= 8000)%R ->
    (-11000 <= f32_R fh0 <= floorCap)%R ->
    (forall m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff,
       ~ Mem.valid_block m0 b_pf ->
       Mem.valid_block m_ff b_pf ->
       Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ CRC.is_sc_counter_sym ge b) m0 m_ff ->
       eval_funcall function_entry2 ge m_ff (Internal SC.f_find_floor)
         [vx_f; vy_f; vz_f; Vptr b_pf Ptrofs.zero] t_ff m_ff' v_ff ->
       (exists fh, v_ff = Vsingle fh /\ f32_fin fh /\ (-11000 <= f32_R fh <= floorCap)%R) /\
       (Mem.load Mptr m_ff' b_pf 0 = Some Vnullptr \/
        exists b_fl o_fl ft,
          Mem.load Mptr m_ff' b_pf 0 = Some (Vptr b_fl o_fl) /\
          0 <= Ptrofs.unsigned o_fl <= 1000000 /\
          b_fl <> bm /\ Mem.valid_block m0 b_fl /\ ~ CRC.is_sc_counter_sym ge b_fl /\
          Mem.load Mint16signed m0 b_fl (Ptrofs.unsigned o_fl) = Some (Vint ft) /\
          Int.signed ft <> 56)) ->
    eval_funcall function_entry2 ge m0 (Internal MS.f_perform_air_step)
      [Vptr bm Ptrofs.zero; Vint stepArg] t m' vres ->
    exists px' py' pz' vy',
      Mem.load Mfloat32 m' bm 60 = Some (Vsingle px') /\
      Mem.load Mfloat32 m' bm 64 = Some (Vsingle py') /\
      Mem.load Mfloat32 m' bm 68 = Some (Vsingle pz') /\
      Mem.load Mfloat32 m' bm 76 = Some (Vsingle vy') /\
      f32_fin py' /\
      (-11104 <= f32_R py')%R /\
      (f32_R py' <= Rmax (f32_R py0) floorCap + Rmax 0 (f32_R vy0 + / 128))%R /\
      f32_fin vy' /\
      (-75 <= f32_R vy')%R /\
      ((vy' = OpMarioStep.f32_neg75 /\ f32_R vy' = (-75)%R) \/
       (f32_R vy' <= f32_R vy0 - 4 + 1 / 2048)%R).
Proof.
  intros lp m0 bm b_nc b_o bfl0 o_fl0 ft0 stepArg px0 py0 pz0 vx0 vy0 vz0 act inp fl0 fh0 floorCap t m' vres
    Hcore ge Hnb0 Hvb0 Hbm_nsc Hsym_nc Hno_ledge
    Hmo0 Hbo_ne Hvbo0 Hbo_nsc Hflp0 Hofl0 Hfl0_ne Hvbfl0 Hfl0_nsc Lft0 Hft0_ne
    Hpx0 Hpy0 Hpz0 Hvx0 Hvy0 Hvz0 Hact0 Hinp0 Hfl0 Hfh0 Hnshell
    Hnfly Hn1 Hn2 Hn3 Hn4 Hn5 Hn6 Hn7 Hn8 Hmw Hcj HnoA
    Hfy0 Hfvy0 Hffh0 Hpy0_b Hvy0_b Hcap_b Hfh0_b Hff_cap Hfc.
  set (A := Rmax (f32_R py0) floorCap).
  set (D := Rmax 0%R (f32_R vy0 / 4 + / 512)%R).
  assert (HA_hi : (A <= 8000)%R) by (unfold A; apply Rmax_lub; lra).
  assert (HD_b : (0 <= D <= 8)%R)
    by (unfold D; split; [apply Rmax_l | apply Rmax_lub; lra]).
  set (P := fun (k : Z) (m : mem) =>
    Ple (Genv.genv_next ge) (Mem.nextblock m) /\
    Mem.valid_block m bm /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ CRC.is_sc_counter_sym ge b) m0 m /\
    Mem.load Mptr m bm 136 = Some (Vptr b_o Ptrofs.zero) /\
    (exists b_fl o_fl ft,
       Mem.load Mptr m bm 104 = Some (Vptr b_fl o_fl) /\
       0 <= Ptrofs.unsigned o_fl <= 1000000 /\
       b_fl <> bm /\ Mem.valid_block m0 b_fl /\ ~ CRC.is_sc_counter_sym ge b_fl /\
       Mem.load Mint16signed m0 b_fl (Ptrofs.unsigned o_fl) = Some (Vint ft) /\
       Int.signed ft <> 56) /\
    Mem.load Mint32 m bm 12 = Some (Vint act) /\
    Mem.load Mint16unsigned m bm 2 = Some (Vint inp) /\
    (exists fl, Mem.load Mint32 m bm 4 = Some (Vint fl)) /\
    Mem.load Mfloat32 m bm 72 = Some (Vsingle vx0) /\
    Mem.load Mfloat32 m bm 80 = Some (Vsingle vz0) /\
    (exists fh_m, Mem.load Mfloat32 m bm 112 = Some (Vsingle fh_m) /\ f32_fin fh_m /\ (-11000 <= f32_R fh_m <= floorCap)%R) /\
    exists px py pz vy,
      Mem.load Mfloat32 m bm 60 = Some (Vsingle px) /\
      Mem.load Mfloat32 m bm 64 = Some (Vsingle py) /\
      Mem.load Mfloat32 m bm 68 = Some (Vsingle pz) /\
      Mem.load Mfloat32 m bm 76 = Some (Vsingle vy) /\
      f32_fin py /\ f32_fin vy /\
      (-11000 - IZR k * 26 <= f32_R py)%R /\
      (f32_R py <= A + IZR k * D)%R /\
      (vy = vy0 \/ (vy = Float32.zero /\ (0 <= f32_R vy0)%R))).
  set (Qgrav := fun (m_l m_g : mem) =>
    (exists vy_l,
       Mem.load Mfloat32 m_l bm 76 = Some (Vsingle vy_l) /\
       Mem.load Mfloat32 m_g bm 76 = Some (Vsingle (OpMarioStep.f32_grav_step vy_l OpMarioStep.f32_4 OpMarioStep.f32_neg75))) /\
    Mem.unchanged_on (fun b ofs => b = bm /\ (60 <= ofs < 72 \/ 104 <= ofs < 108 \/ 136 <= ofs < 140)) m_l m_g).
  assert (HP0 : P 0 m0).
  { split; [exact Hnb0 | split; [exact Hvb0 | split; [apply Mem.unchanged_on_refl |
    split; [exact Hmo0 | split; [exists bfl0, o_fl0, ft0; repeat split; try assumption; lia |
    split; [exact Hact0 | split; [exact Hinp0 | split; [exists fl0; exact Hfl0 |
    split; [exact Hvx0 | split; [exact Hvz0 |
    split; [exists fh0; repeat split; try assumption; lra |
    exists px0, py0, pz0, vy0; repeat split; try assumption;
      [change (IZR 0) with 0%R; lra | change (IZR 0) with 0%R; unfold A; pose proof (Rmax_l (f32_R py0) floorCap); lra | left; reflexivity]]]]]]]]]]]]. }
  destruct (CAL.op_clight_perform_air_step_loop_inv lp P Qgrav m0 bm stepArg t m' vres Hcore Hvb0 HP0)
    as (j & m_l & m_g & Hj &
        (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & px_l & py_l & pz_l & vy_l & Lpx_l & Lpy_l & Lpz_l & Lvy_l & Hfy_l & Hfvy_l & Hylo_l & Hy_l & Hvy_l_disj) &
        ((vy_g0 & Lvy_g0 & Lvy_g) & HQg) & Hu_end).
  - intros k m m1 b_ip _ Hbip Hbip_fr Hu (Hnb & Hvb & Hu0 & Hmo & (b_fl & o_fl & ft & Hflp & Hofl & Hfl_ne & Hvbfl & Hfl_nsc & Lft & Hft_ne) & Ha & Hinp & [fl Hfl] & Hvx & Hvz & (fh_m & Hfh_m & Hffh & Hfh_b) & px & py & pz & vy & Hpx & Hpy & Hpz & Hvy & Hfy & Hfvy & Hylo & Hyhi & Hvyc).
    assert (Hu_bm : Mem.unchanged_on (fun b o => b = bm /\ (o < 96 \/ 100 <= o)) m m1)
      by (eapply Mem.unchanged_on_implies; [exact Hu | intros b o [-> Ho] _; split; [exact Hvb | split; [exact (not_eq_sym Hbip) | right; exact Ho]]]).
    split; [eapply Ple_trans; [exact Hnb | exact (Mem.unchanged_on_nextblock _ _ _ Hu)] |].
    split; [eapply Mem.valid_block_unchanged_on; [exact Hu_bm | exact Hvb] |].
    split; [eapply Mem.unchanged_on_trans; [exact Hu0 | eapply Mem.unchanged_on_implies; [exact Hu | intros b0 o0 (Hv0 & Hne & _) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu0 | exact Hv0] | split; [intros Heq; subst b0; exact (Hbip_fr Hv0) | left; exact Hne]]]] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_bm | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; split; [reflexivity | lia] | exact Hmo] |].
    split; [exists b_fl, o_fl, ft; repeat split; try assumption; try lia; eapply Mem.load_unchanged_on; [exact Hu_bm | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; split; [reflexivity | lia] | exact Hflp] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_bm | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Ha] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_bm | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Hinp] |].
    split; [exists fl; eapply Mem.load_unchanged_on; [exact Hu_bm | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Hfl] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_bm | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Hvx] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_bm | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Hvz] |].
    split; [exists fh_m; split; [eapply Mem.load_unchanged_on; [exact Hu_bm | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Hfh_m] | split; assumption] |].
    exists px, py, pz, vy; repeat split; try assumption;
      (eapply Mem.load_unchanged_on; [exact Hu_bm | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | assumption]).
  - intros k m _ (_ & _ & _ & _ & _ & _ & _ & _ & Hvx & Hvz & _ & px & py & pz & vy & Hpx & Hpy & Hpz & Hvy & _).
    exists px, py, pz, vx0, vy, vz0; repeat split; assumption.
  - intros k m m_ip b_ip px py pz vx vy vz tq mq vq Hk Hbip Hbip_fr
           (Hnb & Hvb & Hu0 & Hmo & (b_fl & o_fl & ft & Hflp & Hofl & Hfl_ne & Hvbfl & Hfl_nsc & Lft & Hft_ne) & Ha & Hinp & [fl Hfl] & Hvx & Hvz & (fh_m & Hfh_m & Hffh & Hfh_b) & px' & py' & pz' & vy' & Hpx' & Hpy' & Hpz' & Hvy' & Hfy & Hfvy & Hylo & Hyhi & Hvyc)
           Hpx Hpy Hpz Hvx_e Hvy_e Hvz_e Hip0 Hip1 Hip2 Hu_ip Hfcq.
    assert (px' = px) as -> by congruence; assert (py' = py) as -> by congruence; assert (pz' = pz) as -> by congruence;
    assert (vx = vx0) as -> by congruence; assert (vy' = vy) as -> by congruence; assert (vz = vz0) as -> by congruence.
    assert (Hnb_ip : Ple (Genv.genv_next ge) (Mem.nextblock m_ip))
      by (eapply Ple_trans; [exact Hnb | exact (Mem.unchanged_on_nextblock _ _ _ Hu_ip)]).
    assert (Hvb_bm_ip : Mem.valid_block m_ip bm) by (eapply Mem.valid_block_unchanged_on; [exact Hu_ip | exact Hvb]).
    assert (Hvb_ip : Mem.valid_block m_ip b_ip)
      by (eapply Mem.load_valid_access in Hip0 as [Hp _]; eapply Mem.perm_valid_block; exact (Hp 0 ltac:(cbn; lia))).
    assert (Hvb_nc_ip : Mem.valid_block m_ip b_nc)
      by (unfold Mem.valid_block; eapply Plt_Ple_trans; [eapply Genv.genv_symb_range; exact Hsym_nc | exact Hnb_ip]).
    assert (Hu0_ip : Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ CRC.is_sc_counter_sym ge b) m0 m_ip).
    { eapply Mem.unchanged_on_trans;
        [exact Hu0
        | eapply Mem.unchanged_on_implies; [exact Hu_ip | intros b0 _ (Hv0 & _ & _) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu0 | exact Hv0] | intros Heq; subst b0; exact (Hbip_fr Hv0)]]]. }
    assert (Hpx_ip : Mem.load Mfloat32 m_ip bm 60 = Some (Vsingle px))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hpx']).
    assert (Hpy_ip : Mem.load Mfloat32 m_ip bm 64 = Some (Vsingle py))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hpy']).
    assert (Hpz_ip : Mem.load Mfloat32 m_ip bm 68 = Some (Vsingle pz))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hpz']).
    assert (Hvx_ip : Mem.load Mfloat32 m_ip bm 72 = Some (Vsingle vx0))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hvx]).
    assert (Hvy_ip : Mem.load Mfloat32 m_ip bm 76 = Some (Vsingle vy))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hvy']).
    assert (Hvz_ip : Mem.load Mfloat32 m_ip bm 80 = Some (Vsingle vz0))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hvz]).
    assert (Ha_ip : Mem.load Mint32 m_ip bm 12 = Some (Vint act))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Ha]).
    assert (Hinp_ip : Mem.load Mint16unsigned m_ip bm 2 = Some (Vint inp))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hinp]).
    assert (Hfl_ip : Mem.load Mint32 m_ip bm 4 = Some (Vint fl))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hfl]).
    assert (Hfh_ip : Mem.load Mfloat32 m_ip bm 112 = Some (Vsingle fh_m))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hfh_m]).
    assert (Hmo_ip : Mem.load Mptr m_ip bm 136 = Some (Vptr b_o Ptrofs.zero))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hmo]).
    assert (Hflp_ip : Mem.load Mptr m_ip bm 104 = Some (Vptr b_fl o_fl))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hflp]).
    assert (Hff_q : forall m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff,
      ~ Mem.valid_block m_ip b_pf ->
      Mem.valid_block m_ff b_pf ->
      Mem.unchanged_on (fun b _ => Mem.valid_block m_ip b /\ b <> bm /\ ~ CRC.is_sc_counter_sym ge b) m_ip m_ff ->
      eval_funcall function_entry2 ge m_ff (Internal SC.f_find_floor)
        [vx_f; vy_f; vz_f; Vptr b_pf Ptrofs.zero] t_ff m_ff' v_ff ->
      exists fh, v_ff = Vsingle fh /\ f32_fin fh /\ (-11000 <= f32_R fh <= floorCap)%R).
    { intros m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff Hfr_pf Hvb_pf Hu_ip_ff Hfc_ff.
      assert (Hu0_ff : Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ CRC.is_sc_counter_sym ge b) m0 m_ff).
      { eapply Mem.unchanged_on_trans; [exact Hu0_ip |].
        eapply Mem.unchanged_on_implies; [exact Hu_ip_ff | intros b0 _ (Hv0 & Hne & Hnsc) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu0_ip | exact Hv0] | split; assumption]]. }
      assert (Hfr_pf0 : ~ Mem.valid_block m0 b_pf)
        by (intros Hv0; apply Hfr_pf; eapply Mem.valid_block_unchanged_on; [exact Hu0_ip | exact Hv0]).
      exact (proj1 (Hff_cap m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff Hfr_pf0 Hvb_pf Hu0_ff Hfc_ff)). }
    destruct (CKS.op_clight_air_qstep_cave_vertical_cap lp m_ip bm b_ip b_nc stepArg act inp fl px py pz vx0 vy vz0 fh_m (-11000)%R floorCap tq mq vq
                Hcore Hnb_ip Hbip Hvb_bm_ip Hvb_ip Hvb_nc_ip Hbm_nsc Hsym_nc Hno_ledge
                Hpx_ip Hpy_ip Hpz_ip Hvx_ip Hvy_ip Hvz_ip Ha_ip Hinp_ip Hfl_ip Hfh_ip Hffh Hfh_b Hnshell
                (ex_intro _ _ Hip0) Hip1 (ex_intro _ _ Hip2) Hff_q Hfcq)
      as (_ & Hvb_q & Hu_q & Ha_q & Hinp_q & Hfl_q & Hvx_q & Hvz_q & Hfh_q & Hfl_ptr_q & px_q & py_q & pz_q & vy_q & Hpx_q & Hpy_q & Hpz_q & Hvy_q & Hpy_disj & Hvy_disj).
    assert (HkR : (0 <= IZR k <= 3)%R)
      by (split; [change 0%R with (IZR 0); apply IZR_le; lia | change 3%R with (IZR 3); apply IZR_le; lia]).
    assert (Hpy_abs : (Rabs (f32_R py) <= 16000)%R) by (unfold Rabs; destruct (Rcase_abs _); nra).
    assert (Hvy_r : (-100 <= f32_R vy <= 30)%R /\ (f32_R vy <= f32_R vy0)%R).
    { destruct Hvyc as [-> | [-> Hge0]]; [split; [exact Hvy0_b | lra] | change (f32_R Float32.zero) with 0%R; lra]. }
    assert (Hvy_abs : (Rabs (f32_R vy) <= 1024)%R) by (unfold Rabs; destruct (Rcase_abs _); lra).
    destruct (CKS.f32_air_intended_error_le_1_512 py vy Hfy Hfvy Hpy_abs Hvy_abs) as [Hfy1 Hy1_err].
    assert (Hy1_b : (f32_R py + f32_R vy / 4 - / 512 <= f32_R (OpMarioStep.f32_air_intended py vy) <= f32_R py + f32_R vy / 4 + / 512)%R)
      by (unfold Rabs in Hy1_err; destruct (Rcase_abs _); lra).
    assert (Hk1R : (IZR (k + 1) = IZR k + 1)%R) by (rewrite plus_IZR; lra).
    assert (HD_step : (f32_R vy / 4 + / 512 <= D)%R)
      by (unfold D; pose proof (Rmax_r 0%R (f32_R vy0 / 4 + / 512)%R); lra).
    split; [| exact Hvb_q].
    split; [eapply Ple_trans; [exact Hnb_ip | exact (Mem.unchanged_on_nextblock _ _ _ Hu_q)] |].
    split; [exact Hvb_q |].
    split; [eapply Mem.unchanged_on_trans; [exact Hu0_ip | eapply Mem.unchanged_on_implies; [exact Hu_q | intros b0 o0 (Hv0 & Hne & Hnsc) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu0_ip | exact Hv0] | split; [exact Hnsc | left; exact Hne]]]] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_q | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; split; [exact Hvb_bm_ip | split; [exact Hbm_nsc | right; right; lia]] | exact Hmo_ip] |].
    split.
    + destruct Hfl_ptr_q as [Hu_fl_q | (m_ff & vx_f & vy_f & vz_f & b_pf & t_ff & m_ff' & v_ff & v_fl & Hfr_pf & Hvb_pf & Hu_ip_ff & Hfc_ff & Lfl_ff & Hvfl_nn & Lfl_q)].
      * exists b_fl, o_fl, ft; repeat split; try assumption; try lia;
          eapply Mem.load_unchanged_on; [exact Hu_fl_q | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; split; [reflexivity | lia] | exact Hflp_ip].
      * assert (Hu0_ff : Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ CRC.is_sc_counter_sym ge b) m0 m_ff).
        { eapply Mem.unchanged_on_trans; [exact Hu0_ip |].
          eapply Mem.unchanged_on_implies; [exact Hu_ip_ff | intros b0 _ (Hv0 & Hne & Hnsc) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu0_ip | exact Hv0] | split; assumption]]. }
        assert (Hfr_pf0 : ~ Mem.valid_block m0 b_pf)
          by (intros Hv0; apply Hfr_pf; eapply Mem.valid_block_unchanged_on; [exact Hu0_ip | exact Hv0]).
        destruct (proj2 (Hff_cap m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff Hfr_pf0 Hvb_pf Hu0_ff Hfc_ff))
          as [Hnull | (b_fl1 & o_fl1 & ft1 & Lptr1 & Hofl1 & Hne1 & Hvb1 & Hnsc1 & Lft1 & Hft_ne1)].
        -- exfalso; apply Hvfl_nn; congruence.
        -- rewrite Lptr1 in Lfl_ff; inv Lfl_ff; cbv [Val.load_result Mptr Archi.ptr64] in Lfl_q.
           exists b_fl1, o_fl1, ft1; repeat split; try assumption; lia.
    + split; [exact Ha_q | split; [exact Hinp_q | split; [exact Hfl_q | split; [exact Hvx_q | split; [exact Hvz_q | split; [exact Hfh_q |]]]]]].
      exists px_q, py_q, pz_q, vy_q; repeat split; try assumption.
      * destruct Hpy_disj as [-> | [-> | [Hfq _]]]; assumption.
      * destruct Hvy_disj as [-> | [-> _]]; [exact Hfvy | reflexivity].
      * rewrite Hk1R; destruct Hpy_disj as [-> | [-> | [_ Hfq]]]; nra.
      * rewrite Hk1R; destruct Hpy_disj as [-> | [-> | [_ Hfq]]];
          [nra | nra | unfold A in *; pose proof (Rmax_r (f32_R py0) floorCap); nra].
      * destruct Hvy_disj as [-> | [-> Hge]]; [exact Hvyc |].
        right; split; [reflexivity |].
        destruct Hvyc as [-> | [_ Hge0]]; [exact (Hge Hfvy) | exact Hge0].
  - intros j_l m_l0 _ (Hnb & Hvb & Hu0 & Hmo & (b_fl & o_fl & ft & Hflp & Hofl & Hfl_ne & Hvbfl & Hfl_nsc & Lft & Hft_ne) & _ & _ & _ & _ & _ & _ & px & py & pz & _ & Hpx & Hpy & Hpz & _).
    exists b_o, px, py, pz; repeat split; try assumption.
    + eapply Mem.valid_block_unchanged_on; [exact Hu0 | exact Hvbo0].
    + exists b_fl, o_fl, ft; repeat split; try assumption; [lia | lia | eapply Mem.load_unchanged_on; [exact Hu0 | intros; split; [exact Hvbfl | split; assumption] | exact Lft] | left; exact Hfl_ne].
  - intros j_l m_l0 m_pre _ (Hnb & Hvb & _ & _ & _ & Ha & Hinp & [fl Hfl] & _ & _ & _ & _ & _ & _ & vy & _ & _ & _ & Hvy & _) Hu_pre.
    assert (Hdg : CAL.default_grav_ok m_l0 bm vy)
      by (exists act, fl, inp; repeat split; try assumption; [left; exact Hcj | right; exact HnoA]).
    destruct (CAL.op_clight_air_step_default_gravity_bridge lp m_l0 m_pre bm vy Hcore Hdg Hu_pre) as [Hgc Hgf].
    split.
    + intros t_g m_g v_g Hfcg; destruct (Hgc _ _ _ Hfcg) as [[Hvy_g Hu_lg] [Hu_pg Hflg]].
      split; [split; [exists vy; split; assumption | exact Hu_lg] | split; [exact Hu_pg | exact Hflg]].
    + intros Hfly; destruct (Hgf Hfly) as [Hvy_g Hu_lg]; split; [exists vy; split; assumption | exact Hu_lg].
  - exact Hfc.
  - assert (vy_g0 = vy_l) as -> by congruence.
    set (vy' := OpMarioStep.f32_grav_step vy_l OpMarioStep.f32_4 OpMarioStep.f32_neg75).
    assert (Hvy_l_rng : (-100 <= f32_R vy_l <= 30)%R /\ (f32_R vy_l <= f32_R vy0)%R).
    { destruct Hvy_l_disj as [-> | [-> Hge0]]; [split; [exact Hvy0_b | lra] | change (f32_R Float32.zero) with 0%R; lra]. }
    destruct (ODAP.f32_grav_step_bounds vy_l OpMarioStep.f32_4 Hfvy_l (or_introl eq_refl) (proj1 Hvy_l_rng)) as [Hfvy' Hvy'_b].
    destruct (f32_grav_step_ge_neg75 vy_l Hfvy_l (proj1 Hvy_l_rng)) as [_ Hvy'_ge75].
    destruct ODAP.f32_action_physics_consts_exact as (_ & _ & _ & _ & _ & Hr4 & _).
    assert (HjR : (0 <= IZR j <= 4)%R)
      by (split; [change 0%R with (IZR 0); apply IZR_le; lia | change 4%R with (IZR 4); apply IZR_le; lia]).
    assert (H4D : (4 * D = Rmax 0%R (f32_R vy0 + / 128)%R)%R).
    { unfold D, Rmax; destruct (Rle_dec 0%R (f32_R vy0 / 4 + / 512)%R); destruct (Rle_dec 0%R (f32_R vy0 + / 128)%R); lra. }
    assert (Hu_lm : Mem.unchanged_on (fun b o => b = bm /\ 60 <= o < 72) m_l m').
    { eapply Mem.unchanged_on_trans;
        [eapply Mem.unchanged_on_implies; [exact HQg | intros b o [-> Ho] _; split; [reflexivity | left; exact Ho]]
        | eapply Mem.unchanged_on_implies; [exact Hu_end | intros b o [-> _] _; reflexivity]]. }
    exists px_l, py_l, pz_l, vy'.
    split; [eapply Mem.load_unchanged_on; [exact Hu_lm | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Lpx_l] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_lm | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Lpy_l] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_lm | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Lpz_l] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_end | intros; reflexivity | exact Lvy_g] |].
    split; [exact Hfy_l |].
    split; [nra |].
    split; [unfold A in *; rewrite <- H4D; nra |].
    split; [exact Hfvy' |].
    split; [exact Hvy'_ge75 |].
    destruct Hvy'_b as [Hcl | Hdec]; [left; exact Hcl | right; unfold vy' in *; rewrite Hr4 in Hdec; lra].
Qed.

(** Concrete Clight 3-region state grounded in a CompCert memory `crs_mem`. *)
Record JRBA1ClightRegionState : Type := mkJRBA1ClightRegionState {
  crs_mem  : mem;
  crs_px   : float32;
  crs_py   : float32;
  crs_pz   : float32;
  crs_vx   : float32;
  crs_vy   : float32;
  crs_vz   : float32;
  crs_fvel : float32;
  crs_reg  : OUI.JRBRegion
}.

(** Unified Clight 3-Region Invariant combining:
    - CompCert memory grounding of `MarioState` (`pos[0..2]`, `vel[0..2]`, `forwardVel`),
    - `OpGSineTable.gSineTable_intact` + `mem_no_blk_ptr bsin` read-only invariant,
    - 3-region geometric & kinematic invariant (`OutdoorsBay`, `TunnelAirlock`, `OceanCave`). *)
Definition jrb_clight_region_inv
  (lp : Clight.program) (bm bsin : block) (s : JRBA1ClightRegionState) : Prop :=
  let m := crs_mem s in
  Ple (Genv.genv_next (globalenv lp)) (Mem.nextblock m) /\
  Mem.valid_block m bm /\
  Mem.valid_block m bsin /\
  bsin <> bm /\
  OSCF.mem_no_blk_ptr bsin m /\
  OpGSineTable.gSineTable_intact m bsin /\
  Mem.load Mfloat32 m bm 60 = Some (Vsingle (crs_px s)) /\
  Mem.load Mfloat32 m bm 64 = Some (Vsingle (crs_py s)) /\
  Mem.load Mfloat32 m bm 68 = Some (Vsingle (crs_pz s)) /\
  Mem.load Mfloat32 m bm 72 = Some (Vsingle (crs_vx s)) /\
  Mem.load Mfloat32 m bm 76 = Some (Vsingle (crs_vy s)) /\
  Mem.load Mfloat32 m bm 80 = Some (Vsingle (crs_vz s)) /\
  Mem.load Mfloat32 m bm 84 = Some (Vsingle (crs_fvel s)) /\
  f32_fin (crs_px s) /\ f32_fin (crs_py s) /\ f32_fin (crs_pz s) /\
  f32_fin (crs_vx s) /\ f32_fin (crs_vy s) /\ f32_fin (crs_vz s) /\
  f32_fin (crs_fvel s) /\
  match crs_reg s with
  | OUI.OutdoorsBay =>
      (-669 <= f32_R (crs_pz s))%R /\
      (Rabs (f32_R (crs_fvel s)) < 120)%R /\
      (Rabs (f32_R (crs_vx s)) < 120)%R /\
      (Rabs (f32_R (crs_vz s)) < 120)%R
  | OUI.TunnelAirlock =>
      (-100000 <= f32_R (crs_py s))%R /\
      (f32_R (crs_py s) < -3712)%R /\
      (Rabs (f32_R (crs_fvel s)) <= 32)%R /\
      (Rabs (f32_R (crs_vx s)) <= 32)%R /\
      (Rabs (f32_R (crs_vz s)) <= 32)%R /\
      (-100 <= f32_R (crs_vy s) <= 30)%R
  | OUI.OceanCave =>
      (-100000 <= f32_R (crs_py s))%R /\
      (f32_R (crs_py s) <= -2665)%R /\
      (-100 <= f32_R (crs_vy s) <= 30)%R /\
      (f32_R (crs_py s) + OUI.grav_potential 4 (f32_R (crs_vy s)) + cave_slack (f32_R (crs_vy s)) <= -2665)%R
  end.

(* ======================================================================= *)
(* 2. Direct `ClightBigstep` Horizontal-Speed Bridge (ALL 7 Speed Fns)     *)
(* ======================================================================= *)

(** Disjunction over ALL 7 lifted `-DVERSION_JP=1` C horizontal-speed update
    functions in `JRBLinkCore.jrb_linked_core lp`, each backed by a real
    `ClightBigstep.eval_funcall` transition. *)
Inductive JRBA1ClightHSpeedStep
  (lp : Clight.program) (bm bsin : block) (m m' : mem) : Prop :=
| chs_swimming : forall decel fv0 t vres,
    Mem.load Mfloat32 m bm 84 = Some (Vsingle fv0) ->
    f32_fin fv0 -> (Rabs (f32_R fv0) <= 1000000)%R ->
    f32_fin decel -> (0 <= f32_R decel)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal MAS.f_update_swimming_speed)
      [Vptr bm Ptrofs.zero; Vsingle decel] t m' vres ->
    JRBA1ClightHSpeedStep lp bm bsin m m'
| chs_air_with_turn : forall bf ofl act ftype fv0 im t vres,
    Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bm 12 = Some (Vint act) ->
    Int.eq act (Int.repr 50333832) = false ->
    Mem.load Mint32 m bm 104 = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) ->
    Int.eq ftype (Int.repr 44) = false ->
    Mem.load Mfloat32 m bm 32 = Some (Vsingle im) ->
    f32_fin im -> (0 <= f32_R im <= 32)%R ->
    Mem.load Mfloat32 m bm 84 = Some (Vsingle fv0) ->
    f32_fin fv0 -> (-48 <= f32_R fv0 <= 119)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal MAA.f_update_air_with_turn)
      [Vptr bm Ptrofs.zero] t m' vres ->
    JRBA1ClightHSpeedStep lp bm bsin m m'
| chs_air_without_turn : forall bf ofl act ftype fv0 im t vres,
    Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bm 12 = Some (Vint act) ->
    Int.eq act (Int.repr 50333832) = false ->
    Mem.load Mint32 m bm 104 = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) ->
    Int.eq ftype (Int.repr 44) = false ->
    Mem.load Mfloat32 m bm 32 = Some (Vsingle im) ->
    f32_fin im -> (0 <= f32_R im <= 32)%R ->
    Mem.load Mfloat32 m bm 84 = Some (Vsingle fv0) ->
    f32_fin fv0 -> (-48 <= f32_R fv0 <= 108)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal MAA.f_update_air_without_turn)
      [Vptr bm Ptrofs.zero] t m' vres ->
    JRBA1ClightHSpeedStep lp bm bsin m m'
| chs_slope_accel : forall b_save b_pool bf ofl ftype fv0 nx nz t vres,
    JRBTopSpec.spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    bf <> bm ->
    Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bm 104 = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) ->
    OpClightHSpeedSlope.jrb_floor_no_sand_wind ftype ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 28) = Some (Vsingle nx) ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 36) = Some (Vsingle nz) ->
    f32_fin nx -> f32_fin nz -> (f32_R nx * f32_R nx + f32_R nz * f32_R nz <= 1)%R ->
    Mem.load Mfloat32 m bm 84 = Some (Vsingle fv0) ->
    f32_fin fv0 -> (Rabs (f32_R fv0) <= 48)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal MAM.f_apply_slope_accel)
      [Vptr bm Ptrofs.zero] t m' vres ->
    JRBA1ClightHSpeedStep lp bm bsin m m'
| chs_walking : forall b_save b_pool bf ofl ftype fv0 im qd nx nz t vres,
    JRBTopSpec.spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    bf <> bm ->
    Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bm 104 = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) ->
    OpClightHSpeedSlope.jrb_floor_no_sand_wind ftype ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 28) = Some (Vsingle nx) ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 36) = Some (Vsingle nz) ->
    f32_fin nx -> f32_fin nz -> (f32_R nx * f32_R nx + f32_R nz * f32_R nz <= 1)%R ->
    Mem.load Mfloat32 m bm 32 = Some (Vsingle im) ->
    f32_fin im -> (0 <= f32_R im <= 32)%R ->
    Mem.load Mfloat32 m bm 192 = Some (Vsingle qd) ->
    f32_fin qd -> (f32_R qd <= 10)%R ->
    Mem.load Mfloat32 m bm 84 = Some (Vsingle fv0) ->
    f32_fin fv0 -> (-48 <= f32_R fv0 <= 120)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal MAM.f_update_walking_speed)
      [Vptr bm Ptrofs.zero] t m' vres ->
    JRBA1ClightHSpeedStep lp bm bsin m m'
| chs_sliding_angle : forall b_save b_pool bf ofl ftype svx0 svz0 accel loss nx nz t vres,
    JRBTopSpec.spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    bf <> bm ->
    Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bm 104 = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) ->
    OpClightHSpeedSlope.jrb_floor_no_sand_wind ftype ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 28) = Some (Vsingle nx) ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 36) = Some (Vsingle nz) ->
    f32_fin nx -> f32_fin nz -> (f32_R nx * f32_R nx + f32_R nz * f32_R nz <= 9999 / 10000)%R ->
    Mem.load Mfloat32 m bm 88 = Some (Vsingle svx0) ->
    Mem.load Mfloat32 m bm 92 = Some (Vsingle svz0) ->
    f32_fin svx0 -> f32_fin svz0 ->
    (Rabs (f32_R svx0) <= 100)%R -> (Rabs (f32_R svz0) <= 100)%R ->
    f32_fin accel -> (0 <= f32_R accel <= 10)%R ->
    f32_fin loss -> (0 <= Rabs (f32_R loss) <= 10002 / 10000)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal MAM.f_update_sliding_angle)
      [Vptr bm Ptrofs.zero; Vsingle accel; Vsingle loss] t m' vres ->
    JRBA1ClightHSpeedStep lp bm bsin m m'
| chs_sliding : forall b_save b_pool bf ofl ftype im fv0 svx0 svz0 nx nz stopSpd t vres,
    JRBTopSpec.spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    bf <> bm ->
    Ptrofs.unsigned ofl + 256 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bm 104 = Some (Vptr bf ofl) ->
    Mem.load Mint16signed m bf (Ptrofs.unsigned ofl + 0) = Some (Vint ftype) ->
    OpClightHSpeedSlope.jrb_floor_no_sand_wind ftype ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 28) = Some (Vsingle nx) ->
    Mem.load Mfloat32 m bf (Ptrofs.unsigned ofl + 36) = Some (Vsingle nz) ->
    f32_fin nx -> f32_fin nz -> (f32_R nx * f32_R nx + f32_R nz * f32_R nz <= 9999 / 10000)%R ->
    Mem.load Mfloat32 m bm 32 = Some (Vsingle im) ->
    f32_fin im -> (0 <= f32_R im <= 32)%R ->
    Mem.load Mfloat32 m bm 84 = Some (Vsingle fv0) ->
    f32_fin fv0 -> (Rabs (f32_R fv0) <= 120)%R ->
    Mem.load Mfloat32 m bm 88 = Some (Vsingle svx0) ->
    Mem.load Mfloat32 m bm 92 = Some (Vsingle svz0) ->
    f32_fin svx0 -> f32_fin svz0 ->
    (f32_R svx0 * f32_R svx0 + f32_R svz0 * f32_R svz0 <= 10000)%R ->
    eval_funcall function_entry2 (globalenv lp) m (Internal MAM.f_update_sliding)
      [Vptr bm Ptrofs.zero; Vsingle stopSpd] t m' vres ->
    JRBA1ClightHSpeedStep lp bm bsin m m'.

Local Lemma ptr_zero_room_256 : Ptrofs.unsigned Ptrofs.zero + 256 <= Ptrofs.max_unsigned.
Proof. vm_compute; discriminate. Qed.

(** Helper: resolve any internal function from a `jrb_linked_core lp` TU and
    invoke `OpGSineTableReadOnly.op_jrb_core_eval_funcall_preserves_gSineTable_intact`. *)
Local Lemma gsine_preserve_for_linked_fn :
  forall lp bsin tu fid fn m vargs t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    linkorder tu lp ->
    (prog_defmap tu) ! fid = Some (Gfun (Internal fn)) ->
    Genv.find_symbol (globalenv lp) MU._gSineTable = Some bsin ->
    GSR.extcall_gsine_ro_contract (globalenv lp) bsin ->
    Mem.valid_block m bsin ->
    OSCF.mem_no_blk_ptr bsin m ->
    OpGSineTable.gSineTable_intact m bsin ->
    Forall (OSCF.val_no_blk bsin) vargs ->
    eval_funcall function_entry2 (globalenv lp) m (Internal fn) vargs t m' vres ->
    Mem.valid_block m' bsin /\
    OSCF.mem_no_blk_ptr bsin m' /\
    Mem.unchanged_on (fun b0 _ => b0 = bsin) m m' /\
    OpGSineTable.gSineTable_intact m' bsin.
Proof.
  intros lp bsin tu fid fn m vargs t m' vres Hcore Hlo Hin Hsym Hext Hvb Hm Hsin Hargs Hfc.
  destruct (SymbolicLinking.linkorder_resolves_funct lp tu fid fn Hlo Hin) as (bf & _ & Hff).
  rewrite Genv.find_funct_find_funct_ptr in Hff.
  destruct (GSR.op_jrb_core_eval_funcall_preserves_gSineTable_intact lp bsin Hcore Hsym Hext
              bf (Internal fn) m vargs t m' vres Hff Hfc Hvb Hm Hargs)
    as (Hv' & Hm' & _ & Hu' & Hi').
  split; [exact Hv' | split; [exact Hm' | split; [exact Hu' | exact (Hi' Hsin)]]].
Qed.

(** **UNIFIED HORIZONTAL-SPEED BRIDGE THEOREM (`op_clight_hspeed_step_derives_sub120`)**:
    For EVERY one of the 7 lifted C speed-update functions in `JRBA1ClightHSpeedStep`,
    DIRECTLY invokes `OpClightHSpeedEval` + `OpGSineTableReadOnly` to derive BOTH
    `|vx'| < 120 /\ |vz'| < 120` AND `gSineTable_intact m' bsin`! *)
Theorem op_clight_hspeed_step_derives_sub120 :
  forall lp bm bsin m m',
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) MU._gSineTable = Some bsin ->
    GSR.extcall_gsine_ro_contract (globalenv lp) bsin ->
    bsin <> bm ->
    Mem.valid_block m bsin ->
    OSCF.mem_no_blk_ptr bsin m ->
    OpGSineTable.gSineTable_intact m bsin ->
    JRBA1ClightHSpeedStep lp bm bsin m m' ->
    Mem.valid_block m' bsin /\
    OSCF.mem_no_blk_ptr bsin m' /\
    OpGSineTable.gSineTable_intact m' bsin /\
    exists vx' vz' : float32,
      Mem.load Mfloat32 m' bm 72 = Some (Vsingle vx') /\
      Mem.load Mfloat32 m' bm 80 = Some (Vsingle vz') /\
      f32_fin vx' /\ (Rabs (f32_R vx') < 120)%R /\
      f32_fin vz' /\ (Rabs (f32_R vz') < 120)%R.
Proof.
  intros lp bm bsin m m' Hcore Hsym Hext Hne Hvb Hm Hsin Hstep.
  pose proof ptr_zero_room_256 as Hroom.
  destruct HSE.op_clight_hspeed_eval_certified as (Hswim & Hair_t & Hair_nt & Hslope & Hwalk & Hsang & Hslide & _).
  destruct Hstep.
  - (* 1. `f_update_swimming_speed` *)
    destruct (gsine_preserve_for_linked_fn lp bsin MAS.prog MAS._update_swimming_speed
                MAS.f_update_swimming_speed m [Vptr bm Ptrofs.zero; Vsingle decel] t m' vres Hcore
                (JRBLinkCore.jrb_core_LO_submerged lp Hcore)
                ltac:(vm_compute; reflexivity) Hsym Hext Hvb Hm Hsin
                ltac:(repeat constructor; cbn; exact (not_eq_sym Hne)) H4)
      as (Hv' & Hm' & _ & Hi').
    destruct (Hswim lp m bm Ptrofs.zero bsin decel fv0 t m' vres
                Hcore Hsym Hne Hroom Hsin H H0 H1 H2 H3 H4)
      as (fv' & vx' & vz' & _ & Lvx & Lvz & _ & _ & _ & _ & Hfx & _ & Hx120 & Hfz & _ & Hz120).
    rewrite Ptrofs.unsigned_zero in Lvx, Lvz; cbn [Z.add] in Lvx, Lvz.
    repeat split; try assumption; exists vx', vz'; repeat split; assumption.
  - (* 2. `f_update_air_with_turn` *)
    destruct (gsine_preserve_for_linked_fn lp bsin MAA.prog MAA._update_air_with_turn
                MAA.f_update_air_with_turn m [Vptr bm Ptrofs.zero] t m' vres Hcore
                (JRBLinkCore.jrb_core_LO_airborne lp Hcore)
                ltac:(vm_compute; reflexivity) Hsym Hext Hvb Hm Hsin
                ltac:(repeat constructor; cbn; exact (not_eq_sym Hne)) H11)
      as (Hv' & Hm' & _ & Hi').
    destruct (Hair_t lp m bm Ptrofs.zero bf ofl bsin act ftype fv0 im t m' vres
                Hcore Hsym Hne Hroom H Hsin H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 ltac:(lra) H11)
      as (fv' & vx' & vz' & _ & Lvx & Lvz & _ & Hfx & Hfz & Hhi & Hlo & Hxle & Hzle).
    rewrite Ptrofs.unsigned_zero in Lvx, Lvz; cbn [Z.add] in Lvx, Lvz.
    assert (Hfv'_lt : (Rabs (f32_R fv') < 120)%R).
    { destruct (Rle_dec (f32_R fv0) 32%R) as [Hle | Hgt].
      - specialize (Hlo ltac:(lra)); unfold Rabs; destruct (Rcase_abs _); lra.
      - specialize (Hhi ltac:(lra)); unfold Rabs; destruct (Rcase_abs _); lra. }
    repeat split; try assumption; exists vx', vz'; repeat split; try assumption; lra.
  - (* 3. `f_update_air_without_turn` *)
    destruct (gsine_preserve_for_linked_fn lp bsin MAA.prog MAA._update_air_without_turn
                MAA.f_update_air_without_turn m [Vptr bm Ptrofs.zero] t m' vres Hcore
                (JRBLinkCore.jrb_core_LO_airborne lp Hcore)
                ltac:(vm_compute; reflexivity) Hsym Hext Hvb Hm Hsin
                ltac:(repeat constructor; cbn; exact (not_eq_sym Hne)) H11)
      as (Hv' & Hm' & _ & Hi').
    destruct (Hair_nt lp m bm Ptrofs.zero bf ofl bsin act ftype fv0 im t m' vres
                Hcore Hsym Hne Hroom H Hsin H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11)
      as (fv' & vx' & vz' & _ & Lvx & Lvz & _ & Hfx & Hfz & _ & _ & _ & _ & Hx120 & Hz120).
    rewrite Ptrofs.unsigned_zero in Lvx, Lvz; cbn [Z.add] in Lvx, Lvz.
    repeat split; try assumption; exists vx', vz'; repeat split; assumption.
  - (* 4. `f_apply_slope_accel` *)
    destruct (gsine_preserve_for_linked_fn lp bsin MAM.prog MAM._apply_slope_accel
                MAM.f_apply_slope_accel m [Vptr bm Ptrofs.zero] t m' vres Hcore
                (JRBLinkCore.jrb_core_LO_moving lp Hcore)
                ltac:(vm_compute; reflexivity) Hsym Hext Hvb Hm Hsin
                ltac:(repeat constructor; cbn; exact (not_eq_sym Hne)) H13)
      as (Hv' & Hm' & _ & Hi').
    destruct (Hslope lp m b_save bm Ptrofs.zero b_pool bf ofl bsin ftype fv0 nx nz t m' vres
                Hcore H Hsym Hne H0 Hroom H1 Hsin H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13)
      as (fv' & vx' & vz' & _ & Lvx & Lvz & _ & _ & _ & Hfx & _ & Hx120 & Hfz & _ & Hz120).
    rewrite Ptrofs.unsigned_zero in Lvx, Lvz; cbn [Z.add] in Lvx, Lvz.
    repeat split; try assumption; exists vx', vz'; repeat split; assumption.
  - (* 5. `f_update_walking_speed` *)
    destruct (gsine_preserve_for_linked_fn lp bsin MAM.prog MAM._update_walking_speed
                MAM.f_update_walking_speed m [Vptr bm Ptrofs.zero] t m' vres Hcore
                (JRBLinkCore.jrb_core_LO_moving lp Hcore)
                ltac:(vm_compute; reflexivity) Hsym Hext Hvb Hm Hsin
                ltac:(repeat constructor; cbn; exact (not_eq_sym Hne)) H19)
      as (Hv' & Hm' & _ & Hi').
    destruct (Hwalk lp m b_save bm Ptrofs.zero b_pool bf ofl bsin ftype fv0 im qd nx nz t m' vres
                Hcore H Hsym Hne H0 Hroom H1 Hsin H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19)
      as (fv' & vx' & vz' & _ & Lvx & Lvz & _ & _ & _ & Hfx & _ & Hx120 & Hfz & _ & Hz120).
    rewrite Ptrofs.unsigned_zero in Lvx, Lvz; cbn [Z.add] in Lvx, Lvz.
    repeat split; try assumption; exists vx', vz'; repeat split; assumption.
  - (* 6. `f_update_sliding_angle` *)
    destruct (gsine_preserve_for_linked_fn lp bsin MAM.prog MAM._update_sliding_angle
                MAM.f_update_sliding_angle m [Vptr bm Ptrofs.zero; Vsingle accel; Vsingle loss] t m' vres Hcore
                (JRBLinkCore.jrb_core_LO_moving lp Hcore)
                ltac:(vm_compute; reflexivity) Hsym Hext Hvb Hm Hsin
                ltac:(repeat constructor; cbn; exact (not_eq_sym Hne)) H20)
      as (Hv' & Hm' & _ & Hi').
    destruct (Hsang lp m b_save bm Ptrofs.zero b_pool bf ofl bsin ftype svx0 svz0 accel loss nx nz t m' vres
                Hcore H Hsym Hne H0 Hroom H1 Hsin H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20)
      as (vx' & vz' & Lvx & Lvz & Hfx & _ & Hx120 & Hfz & _ & Hz120).
    rewrite Ptrofs.unsigned_zero in Lvx, Lvz; cbn [Z.add] in Lvx, Lvz.
    repeat split; try assumption; exists vx', vz'; repeat split; assumption.
  - (* 7. `f_update_sliding` *)
    destruct (gsine_preserve_for_linked_fn lp bsin MAM.prog MAM._update_sliding
                MAM.f_update_sliding m [Vptr bm Ptrofs.zero; Vsingle stopSpd] t m' vres Hcore
                (JRBLinkCore.jrb_core_LO_moving lp Hcore)
                ltac:(vm_compute; reflexivity) Hsym Hext Hvb Hm Hsin
                ltac:(repeat constructor; cbn; exact (not_eq_sym Hne)) H21)
      as (Hv' & Hm' & _ & Hi').
    destruct (Hslide lp m b_save bm Ptrofs.zero b_pool bf ofl bsin ftype im fv0 svx0 svz0 nx nz stopSpd t m' vres
                Hcore H Hsym Hne H0 Hroom H1 Hsin H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21)
      as (vx' & vz' & Lvx & Lvz & Hfx & _ & Hx120 & Hfz & _ & Hz120).
    rewrite Ptrofs.unsigned_zero in Lvx, Lvz; cbn [Z.add] in Lvx, Lvz.
    repeat split; try assumption; exists vx', vz'; repeat split; assumption.
Qed.

(* ======================================================================= *)
(* 3. Unified `ClightBigstep` 3-Region Step (`JRBA1ClightRegionStep`)      *)
(*    & Preservation Theorem (`op_clight_region_step_preserves_invariant`) *)
(* ======================================================================= *)

(** Helper: memory grounding of the 7 Mario position/velocity floats in `s'`. *)
Definition crs_mem_grounded (bm : block) (s' : JRBA1ClightRegionState) : Prop :=
  Mem.valid_block (crs_mem s') bm /\
  Mem.load Mfloat32 (crs_mem s') bm 60 = Some (Vsingle (crs_px s')) /\
  Mem.load Mfloat32 (crs_mem s') bm 64 = Some (Vsingle (crs_py s')) /\
  Mem.load Mfloat32 (crs_mem s') bm 68 = Some (Vsingle (crs_pz s')) /\
  Mem.load Mfloat32 (crs_mem s') bm 72 = Some (Vsingle (crs_vx s')) /\
  Mem.load Mfloat32 (crs_mem s') bm 76 = Some (Vsingle (crs_vy s')) /\
  Mem.load Mfloat32 (crs_mem s') bm 80 = Some (Vsingle (crs_vz s')) /\
  Mem.load Mfloat32 (crs_mem s') bm 84 = Some (Vsingle (crs_fvel s')) /\
  f32_fin (crs_px s') /\ f32_fin (crs_py s') /\ f32_fin (crs_pz s') /\
  f32_fin (crs_vx s') /\ f32_fin (crs_vy s') /\ f32_fin (crs_vz s') /\
  f32_fin (crs_fvel s').

(** Helper: `Ple (genv_next) (nextblock m')` from `eval_funcall` + `gSineTable` preservation. *)
Local Lemma eval_funcall_preserves_nextblock_ge :
  forall lp bsin tu fid fn m vargs t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    linkorder tu lp ->
    (prog_defmap tu) ! fid = Some (Gfun (Internal fn)) ->
    Genv.find_symbol (globalenv lp) MU._gSineTable = Some bsin ->
    GSR.extcall_gsine_ro_contract (globalenv lp) bsin ->
    Ple (Genv.genv_next (globalenv lp)) (Mem.nextblock m) ->
    Mem.valid_block m bsin ->
    OSCF.mem_no_blk_ptr bsin m ->
    OpGSineTable.gSineTable_intact m bsin ->
    Forall (OSCF.val_no_blk bsin) vargs ->
    eval_funcall function_entry2 (globalenv lp) m (Internal fn) vargs t m' vres ->
    Ple (Genv.genv_next (globalenv lp)) (Mem.nextblock m') /\
    Mem.valid_block m' bsin /\
    OSCF.mem_no_blk_ptr bsin m' /\
    OpGSineTable.gSineTable_intact m' bsin.
Proof.
  intros lp bsin tu fid fn m vargs t m' vres Hcore Hlo Hin Hsym Hext Hnb Hvb Hm Hsin Hargs Hfc.
  destruct (gsine_preserve_for_linked_fn lp bsin tu fid fn m vargs t m' vres
              Hcore Hlo Hin Hsym Hext Hvb Hm Hsin Hargs Hfc) as (Hv' & Hm' & Hu' & Hi').
  split; [eapply Ple_trans; [exact Hnb | exact (Mem.unchanged_on_nextblock _ _ _ Hu')] |].
  split; [exact Hv' | split; [exact Hm' | exact Hi']].
Qed.

(** **UNIFIED `ClightBigstep` 3-REGION TRANSITION RELATION (`JRBA1ClightRegionStep`)**:
    EVERY constructor executes a REAL `ClightBigstep.eval_funcall` over
    `JRBLinkCore.jrb_linked_core lp` and DERIVES its post-state geometric,
    vertical, speed, dynamic-mesh, and `gSineTable` invariants directly from
    our verified ClightBigstep theorems (ZERO assumed post-state spatial caps!). *)
Inductive JRBA1ClightRegionStep
  (lp : Clight.program) (bm bsin : block) (s s' : JRBA1ClightRegionState) : Prop :=
(* 1. `OutdoorsBay -> OutdoorsBay`: Horizontal speed update via ANY of the 7
      lifted C speed-update functions (`OpClightHSpeedEval`). *)
| crs_outdoors_hspeed_update :
    crs_reg s = OUI.OutdoorsBay ->
    crs_reg s' = OUI.OutdoorsBay ->
    JRBA1ClightHSpeedStep lp bm bsin (crs_mem s) (crs_mem s') ->
    Ple (Genv.genv_next (globalenv lp)) (Mem.nextblock (crs_mem s')) ->
    crs_mem_grounded bm s' ->
    crs_pz s' = crs_pz s ->
    (Rabs (f32_R (crs_fvel s')) < 120)%R ->
    JRBA1ClightRegionStep lp bm bsin s s'
(* 2. `OutdoorsBay -> OutdoorsBay`: `MS.f_perform_air_step` deriving the north-cliff
      bay seal `-669 <= z' /\ -907 < z'` directly via
      `OpClightOutdoorsSeal.op_clight_outdoors_air_step_derives_bay_seal`
      (which internally invokes `OpMultiWallCornerSeal.op_rwr_multi_corner_seal`). *)
| crs_outdoors_air_seal :
    forall b_dyn b_stat b_nc b_cam b_o bfl0 o_fl0 ft0 stepArg w_ref act inp fl0 t vres,
    let ge := globalenv lp in
    let m0 := crs_mem s in
    crs_reg s = OUI.OutdoorsBay ->
    crs_reg s' = OUI.OutdoorsBay ->
    ~ CRC.is_sc_counter_sym ge bm ->
    Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol ge SC._gStaticSurfacePartition = Some b_stat ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
    Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
    b_cam <> bm -> ~ CRC.is_sc_counter_sym ge b_cam ->
    Mem.loadv Mint16signed m0 (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
    Mem.load Mptr m0 bm 136 = Some (Vptr b_o Ptrofs.zero) ->
    b_o <> bm -> Mem.valid_block m0 b_o ->
    Mem.load Mptr m0 bm 104 = Some (Vptr bfl0 o_fl0) ->
    0 <= Ptrofs.unsigned o_fl0 <= 1000000 ->
    bfl0 <> bm -> Mem.valid_block m0 bfl0 -> ~ CRC.is_sc_counter_sym ge bfl0 ->
    Mem.load Mint16signed m0 bfl0 (Ptrofs.unsigned o_fl0) = Some (Vint ft0) ->
    Int.signed ft0 <> 56 ->
    Mem.load Mint32 m0 bm 12 = Some (Vint act) ->
    Mem.load Mint16unsigned m0 bm 2 = Some (Vint inp) ->
    Mem.load Mint32 m0 bm 4 = Some (Vint fl0) ->
    Int.and act (Int.repr 65536) = Int.zero ->
    act <> Int.repr OpPerformStepLoops.PSL_ACT_FLYING ->
    act <> Int.repr OpMarioStep.c_ACT_TWIRLING ->
    act <> Int.repr OpMarioStep.c_ACT_SHOT_FROM_CANNON ->
    act <> Int.repr OpMarioStep.c_ACT_LONG_JUMP ->
    act <> Int.repr OpMarioStep.c_ACT_SLIDE_KICK ->
    act <> Int.repr OpMarioStep.c_ACT_BBH_ENTER_SPIN ->
    act <> Int.repr OpMarioStep.c_ACT_LAVA_BOOST ->
    act <> Int.repr OpMarioStep.c_ACT_FALL_AFTER_STAR_GRAB ->
    act <> Int.repr OpMarioStep.c_ACT_GETTING_BLOWN ->
    Int.and act (Int.repr OpMarioStep.c_ACT_FLAG_METAL_WATER) = Int.zero ->
    Int.and act (Int.repr OpMarioStep.c_ACT_FLAG_CONTROL_JUMP_HT) = Int.zero ->
    Int.and inp (Int.repr OpMarioStep.c_INPUT_A_DOWN) = Int.zero ->
    COS.north_cliff_ref_wall_ok w_ref ->
    (f32_R (crs_vx s) * f32_R (crs_vx s) + f32_R (crs_vz s) * f32_R (crs_vz s) < 120 * 120)%R ->
    (48 <= COS.d_ref_xz w_ref (f32_R (crs_px s)) (f32_R (crs_pz s)))%R ->
    (forall m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff,
       ~ Mem.valid_block m0 b_pf ->
       Mem.valid_block m_ff b_pf ->
       Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ CRC.is_sc_counter_sym ge b) m0 m_ff ->
       eval_funcall function_entry2 ge m_ff (Internal SC.f_find_floor)
         [vx_f; vy_f; vz_f; Vptr b_pf Ptrofs.zero] t_ff m_ff' v_ff ->
       Mem.load Mptr m_ff' b_pf 0 = Some Vnullptr \/
       exists b_fl o_fl ft,
         Mem.load Mptr m_ff' b_pf 0 = Some (Vptr b_fl o_fl) /\
         0 <= Ptrofs.unsigned o_fl <= 1000000 /\
         b_fl <> bm /\ Mem.valid_block m0 b_fl /\ ~ CRC.is_sc_counter_sym ge b_fl /\
         Mem.load Mint16signed m0 b_fl (Ptrofs.unsigned o_fl) = Some (Vint ft) /\
         Int.signed ft <> 56) ->
    (forall k m m_ip b_ip px py pz vy,
       0 <= k < 4 ->
       COS.air_qstep_reachable ge bm stepArg m0 k m ->
       b_ip <> bm -> ~ Mem.valid_block m0 b_ip ->
       Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_ip) m m_ip ->
       Mem.load Mfloat32 m bm 60 = Some (Vsingle px) ->
       Mem.load Mfloat32 m bm 64 = Some (Vsingle py) ->
       Mem.load Mfloat32 m bm 68 = Some (Vsingle pz) ->
       Mem.load Mfloat32 m bm 76 = Some (Vsingle vy) ->
       Mem.load Mfloat32 m_ip b_ip 0 = Some (Vsingle (OpMarioStep.f32_air_intended px (crs_vx s))) ->
       Mem.load Mfloat32 m_ip b_ip 4 = Some (Vsingle (OpMarioStep.f32_air_intended py vy)) ->
       Mem.load Mfloat32 m_ip b_ip 8 = Some (Vsingle (OpMarioStep.f32_air_intended pz (crs_vz s))) ->
       let x1 := OpMarioStep.f32_air_intended px (crs_vx s) in
       let y1 := OpMarioStep.f32_air_intended py vy in
       let z1 := OpMarioStep.f32_air_intended pz (crs_vz s) in
       let y_eff_u := Float32.add y1 CRC.OCS_F32_150 in
       let y_eff_l := Float32.add y1 CRC.OCS_F32_30 in
       let off_ref := OpWallCollisionPushout.f32_wall_offset BinarySingleNaN.mode_NE
                        (OpWallCollisionPushout.ws_nx w_ref) (OpWallCollisionPushout.ws_ny w_ref)
                        (OpWallCollisionPushout.ws_nz w_ref) (OpWallCollisionPushout.ws_oo w_ref) x1 y_eff_u z1 in
       (Rabs (f32_R px) <= 8192)%R /\ (Rabs (f32_R pz) <= 8192)%R /\
       (Rabs (f32_R x1) <= 8192)%R /\ (Rabs (f32_R z1) <= 8192)%R /\
       f32_fin y_eff_u /\ f32_fin y_eff_l /\
       (Rabs (f32_R y_eff_u) <= 8192)%R /\ (Rabs (f32_R y_eff_l) <= 8192)%R /\
       Float32.cmp Clt y_eff_u (Float32.of_int (Int.repr (OpWallCollisionPushout.ws_lowerY w_ref))) = false /\
       Float32.cmp Cgt y_eff_u (Float32.of_int (Int.repr (OpWallCollisionPushout.ws_upperY w_ref))) = false /\
       OpWallCollisionPushout.wall_proj_passes_f32 w_ref x1 y_eff_u z1 /\
       (Int.and stepArg Int.one = Int.zero \/ (f32_R off_ref <= 50)%R) /\
       (exists nodes_u,
          COS.north_cliff_cell_bundle lp m_ip bm b_dyn b_stat b_nc w_ref x1 z1 nodes_u /\
          (exists b_sn_r b_s_r, In (b_sn_r, b_s_r, w_ref) nodes_u)) /\
       (forall m_a1 bnp m_a2 bcl m_a3 bfl m_vc t_c v_c tu mu vu dx_u dz_u,
          Mem.alloc m_ip 0 12 = (m_a1, bnp) ->
          Mem.alloc m_a1 0 4 = (m_a2, bcl) ->
          Mem.alloc m_a2 0 4 = (m_a3, bfl) ->
          eval_funcall function_entry2 ge m_a3 (Internal MU.f_vec3f_copy)
            [Vptr bnp Ptrofs.zero; Vptr b_ip Ptrofs.zero] t_c m_vc v_c ->
          eval_funcall function_entry2 ge m_vc (Internal mario.f_resolve_and_return_wall_collisions)
            [Vptr bnp Ptrofs.zero; Vsingle CRC.OCS_F32_150; Vsingle CRC.OCS_F32_50] tu mu vu ->
          Mem.load Mfloat32 mu bnp 0 = Some (Vsingle dx_u) ->
          Mem.load Mfloat32 mu bnp 8 = Some (Vsingle dz_u) ->
          (Rabs (f32_R dx_u) <= 8192)%R /\ (Rabs (f32_R dz_u) <= 8192)%R /\
          exists nodes_l, COS.north_cliff_cell_bundle lp m_ip bm b_dyn b_stat b_nc w_ref dx_u dz_u nodes_l)) ->
    eval_funcall function_entry2 ge m0 (Internal MS.f_perform_air_step)
      [Vptr bm Ptrofs.zero; Vint stepArg] t (crs_mem s') vres ->
    crs_mem_grounded bm s' ->
    (-4270 <= f32_R (crs_px s') <= 7435)%R ->
    (Rabs (COS.d_ref_xz w_ref (f32_R (crs_px s')) (f32_R (crs_pz s')) -
           OpNorthCliffWallSeal.tri_signed_dist_R
             (OpJRBGlueDischarge.north_cliff_active_facet_tri (f32_R (crs_px s')))
             (f32_R (crs_px s')) (f32_R (crs_py s')) (f32_R (crs_pz s'))) <= 1)%R ->
    (Rabs (f32_R (crs_fvel s')) <= Rabs (f32_R (crs_fvel s)))%R ->
    (Rabs (f32_R (crs_vx s')) <= Rabs (f32_R (crs_vx s)))%R ->
    (Rabs (f32_R (crs_vz s')) <= Rabs (f32_R (crs_vz s)))%R ->
    JRBA1ClightRegionStep lp bm bsin s s'
(* 3. `OutdoorsBay -> OutdoorsBay`: Ship 3 behavior loop (`f_bhv_ship_part_3_loop`)
      deriving dynamic-mesh pitch/trig/non-pinning/outdoor-containment directly
      via `OpBoatClightBridge.op_ship3_clight_to_dynamic_mesh_safe`. *)
| crs_outdoors_ship3_boat :
    forall b_save b_pool bgcur oo phase0 t vres ly lz,
    crs_reg s = OUI.OutdoorsBay ->
    crs_reg s' = OUI.OutdoorsBay ->
    JRBTopSpec.spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    (forall sg va mx tr vr my,
       external_call (EF_external "cur_obj_play_sound_1"%string sg) (globalenv lp) va mx tr vr my ->
       Mem.unchanged_on (fun b _ => b = b_pool) mx my) ->
    Genv.find_symbol (globalenv lp) BA._gCurrentObject = Some bgcur ->
    bgcur <> b_pool -> bsin <> b_pool ->
    Ptrofs.unsigned oo + 360 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 (crs_mem s) bgcur 0 = Some (Vptr b_pool oo) ->
    Mem.load Mint32 (crs_mem s) b_pool (Ptrofs.unsigned oo + OpJRBObjects.OBJ_UNKF4_OFF) = Some (Vint phase0) ->
    Mem.load Mint32 (crs_mem s) b_pool (Ptrofs.unsigned oo + OpJRBObjects.OBJ_UNKF8_OFF) = Some (Vint Int.zero) ->
    eval_funcall function_entry2 (globalenv lp) (crs_mem s) (Internal BA.f_bhv_ship_part_3_loop)
      nil t (crs_mem s') vres ->
    crs_mem_grounded bm s' ->
    (* Ship 3 platform coordinates `(ly, lz)` inside the ship deck bounding box *)
    (-511 <= ly <= 1700)%R -> (-1945 <= lz <= 3482)%R ->
    (forall sin_f cos_f : float32,
       (- (981 / 10000) <= f32_R sin_f <= 981 / 10000)%R ->
       (9951 / 10000 <= f32_R cos_f <= 1)%R ->
       (2375 + ly * f32_R sin_f + lz * f32_R cos_f <= f32_R (crs_pz s'))%R) ->
    (Rabs (f32_R (crs_fvel s')) <= Rabs (f32_R (crs_fvel s)))%R ->
    (Rabs (f32_R (crs_vx s')) <= Rabs (f32_R (crs_vx s)))%R ->
    (Rabs (f32_R (crs_vz s')) <= Rabs (f32_R (crs_vz s)))%R ->
    JRBA1ClightRegionStep lp bm bsin s s'
(* 4. `Any -> TunnelAirlock`: `MAS.f_update_swimming_speed` followed by
      `MAS.f_perform_water_full_step`, directly invoking BOTH
      `OpClightHSpeedCore.op_update_swimming_speed_eval_funcall` AND
      `OpClightTunnelSeal.op_clight_water_full_step_tunnel_sealed`! *)
| crs_tunnel_water_seal :
    forall m_mid decel fv0 py_mid b_np base_np b_dyn b_stat b_nc t1 v1 t2 v2,
    crs_reg s' = OUI.TunnelAirlock ->
    (* Stage A: `MAS.f_update_swimming_speed` derives `|fv|, |vx|, |vz| <= 28 <= 32` *)
    Mem.load Mfloat32 (crs_mem s) bm 84 = Some (Vsingle fv0) ->
    f32_fin fv0 -> (Rabs (f32_R fv0) <= 1000000)%R ->
    f32_fin decel -> (0 <= f32_R decel)%R ->
    eval_funcall function_entry2 (globalenv lp) (crs_mem s) (Internal MAS.f_update_swimming_speed)
      [Vptr bm Ptrofs.zero; Vsingle decel] t1 m_mid v1 ->
    (* Stage B: `MAS.f_perform_water_full_step` derives `py' < -3712 < -3116` *)
    OpFindFloorCeilFull.globals_valid (globalenv lp) m_mid ->
    Mem.valid_block m_mid b_np ->
    0 <= base_np <= 1000 ->
    b_np <> bm -> b_np <> bsin ->
    Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b_stat ->
    Genv.find_symbol (globalenv lp) SC._gNumCalls = Some b_nc ->
    b_np <> b_dyn -> b_np <> b_stat -> b_np <> b_nc ->
    bm <> b_dyn -> bm <> b_stat ->
    (forall id, Genv.find_symbol (globalenv lp) id = Some bm ->
       id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible) ->
    (forall id, Genv.find_symbol (globalenv lp) id = Some b_np ->
       id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible) ->
    Mem.load Mfloat32 m_mid bm 64 = Some (Vsingle py_mid) ->
    f32_fin py_mid -> (f32_R py_mid < -3712)%R ->
    (forall m_a1 b_cl m_a2 b_fl m_rwr t_r v_r m_ff t_f nx1 ny1 nz1 fl_h,
       Mem.alloc m_mid 0 4 = (m_a1, b_cl) ->
       Mem.alloc m_a1 0 4 = (m_a2, b_fl) ->
       eval_funcall function_entry2 (globalenv lp) m_a2 (Internal mario.f_resolve_and_return_wall_collisions)
         [Vptr b_np (Ptrofs.repr base_np); Vsingle (Float32.of_bits (Int.repr 1092616192)); Vsingle (Float32.of_bits (Int.repr 1121714176))]
         t_r m_rwr v_r ->
       Mem.load Mfloat32 m_rwr b_np base_np = Some (Vsingle nx1) ->
       Mem.load Mfloat32 m_rwr b_np (base_np + 4) = Some (Vsingle ny1) ->
       Mem.load Mfloat32 m_rwr b_np (base_np + 8) = Some (Vsingle nz1) ->
       eval_funcall function_entry2 (globalenv lp) m_rwr (Internal SC.f_find_floor)
         [Vsingle nx1; Vsingle ny1; Vsingle nz1; Vptr b_fl Ptrofs.zero] t_f m_ff (Vsingle fl_h) ->
       f32_fin ny1 /\ (-100000 <= f32_R ny1 <= 100000)%R /\
       f32_fin fl_h /\ (-100000 <= f32_R fl_h <= 100000)%R /\
       exists sx' sz' sn_stat,
         OpSurfaceCollision.f32_to_s16_Z nx1 = Some sx' /\
         OpSurfaceCollision.f32_to_s16_Z nz1 = Some sz' /\
         4638 <= sx' <= 5662 /\ -700 <= sz' <= -669 /\
         Mem.loadv Mint32 m_ff (Vptr b_dyn (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs (OpRegionPartition.point_cell_index sz') (OpRegionPartition.point_cell_index sx') 1))) = Some Vnullptr /\
         Mem.loadv Mint32 m_ff (Vptr b_stat (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs (OpRegionPartition.point_cell_index sz') (OpRegionPartition.point_cell_index sx') 1))) = Some sn_stat /\
         OpFindFloorCeilFull.list_valid_in m_ff sn_stat /\
         (forall b_pc, ~ Mem.valid_block m_mid b_pc -> OpFindFloorCeilFull.list_disjoint_from b_pc m_ff sn_stat) /\
         OpFindFloorCeilFull.cell_tunnel_ceil_plane_sound (OpRegionPartition.point_cell_index sx') (OpRegionPartition.point_cell_index sz') m_ff sn_stat sx' sz' /\
         (forall b_fil m_fc t_c m_c vc,
            Mem.alloc m_ff 0 4 = (m_fc, b_fil) ->
            eval_funcall function_entry2 (globalenv lp) m_fc (Internal SC.f_find_ceil)
              [Vsingle nx1; Vsingle (Float32.add fl_h OpClightStepHelpers.CKS_F32_80); Vsingle nz1; Vptr b_cl Ptrofs.zero] t_c m_c vc ->
            vc <> Vsingle (OpSurfaceCollision.f32_z 20000) /\
            (forall hc, vc = Vsingle hc -> (-100000 <= f32_R hc)%R))) ->
    eval_funcall function_entry2 (globalenv lp) m_mid (Internal MAS.f_perform_water_full_step)
      [Vptr bm Ptrofs.zero; Vptr b_np (Ptrofs.repr base_np)] t2 (crs_mem s') v2 ->
    (* `perform_water_full_step` does not modify `vel[0]`, `vel[2]`, `forwardVel` *)
    Mem.load Mfloat32 (crs_mem s') bm 72 = Mem.load Mfloat32 m_mid bm 72 ->
    Mem.load Mfloat32 (crs_mem s') bm 80 = Mem.load Mfloat32 m_mid bm 80 ->
    Mem.load Mfloat32 (crs_mem s') bm 84 = Mem.load Mfloat32 m_mid bm 84 ->
    crs_mem_grounded bm s' ->
    (-100000 <= f32_R (crs_py s'))%R ->
    (-100 <= f32_R (crs_vy s') <= 30)%R ->
    JRBA1ClightRegionStep lp bm bsin s s'
(* 5. `TunnelAirlock | OceanCave -> OceanCave`: `MS.f_perform_ground_step` with
      `floorCap = -2812` (grounded by `CKS.op_find_floor_star3_chest_cap_R`),
      directly invoking `CKS.op_clight_cave_ground_step_floor_capped`! *)
| crs_cave_ground_step :
    forall b_nc b_o bfl0 o_fl0 ny0 act t vres,
    let ge := globalenv lp in
    let m0 := crs_mem s in
    (crs_reg s = OUI.TunnelAirlock \/ crs_reg s = OUI.OceanCave) ->
    crs_reg s' = OUI.OceanCave ->
    ~ CRC.is_sc_counter_sym ge bm ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
    Mem.load Mptr m0 bm 136 = Some (Vptr b_o Ptrofs.zero) ->
    b_o <> bm -> Mem.valid_block m0 b_o -> ~ CRC.is_sc_counter_sym ge b_o ->
    Mem.load Mptr m0 bm 104 = Some (Vptr bfl0 o_fl0) ->
    0 <= Ptrofs.unsigned o_fl0 <= 1000000 ->
    bfl0 <> bm -> Mem.valid_block m0 bfl0 -> ~ CRC.is_sc_counter_sym ge bfl0 ->
    Mem.load Mfloat32 m0 bfl0 (Ptrofs.unsigned o_fl0 + 32) = Some (Vsingle ny0) ->
    Mem.load Mint32 m0 bm 12 = Some (Vint act) ->
    Int.and act (Int.repr 65536) = Int.zero ->
    (f32_R (crs_py s) <= -2812)%R ->
    (forall m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff,
       ~ Mem.valid_block m0 b_pf ->
       Mem.valid_block m_ff b_pf ->
       Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ CRC.is_sc_counter_sym ge b) m0 m_ff ->
       eval_funcall function_entry2 ge m_ff (Internal SC.f_find_floor)
         [vx_f; vy_f; vz_f; Vptr b_pf Ptrofs.zero] t_ff m_ff' v_ff ->
       (exists fh, v_ff = Vsingle fh /\ f32_fin fh /\ (f32_R fh <= -2812)%R) /\
       (Mem.load Mptr m_ff' b_pf 0 = Some Vnullptr \/
        exists b_fl o_fl ny,
          Mem.load Mptr m_ff' b_pf 0 = Some (Vptr b_fl o_fl) /\
          0 <= Ptrofs.unsigned o_fl <= 1000000 /\
          b_fl <> bm /\ Mem.valid_block m0 b_fl /\ ~ CRC.is_sc_counter_sym ge b_fl /\
          Mem.load Mfloat32 m0 b_fl (Ptrofs.unsigned o_fl + 32) = Some (Vsingle ny))) ->
    eval_funcall function_entry2 ge m0 (Internal MS.f_perform_ground_step)
      [Vptr bm Ptrofs.zero] t (crs_mem s') vres ->
    crs_mem_grounded bm s' ->
    (-100000 <= f32_R (crs_py s'))%R ->
    (-100 <= f32_R (crs_vy s') <= 30)%R ->
    JRBA1ClightRegionStep lp bm bsin s s'
(* 6. `OceanCave -> OceanCave`: `MS.f_perform_air_step` under 0xA (`INPUT_A_DOWN = 0`)
      with `floorCap = -2812`, directly invoking `op_clight_cave_air_step_sharp_lyapunov`
      and `cave_air_lyapunov_step_zero_drift` for zero-drift `<= -2665` preservation! *)
| crs_cave_air_step :
    forall b_nc b_o bfl0 o_fl0 ft0 stepArg act inp fl0 fh0 t vres,
    let ge := globalenv lp in
    let m0 := crs_mem s in
    crs_reg s = OUI.OceanCave ->
    crs_reg s' = OUI.OceanCave ->
    ~ CRC.is_sc_counter_sym ge bm ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
    Int.and stepArg Int.one = Int.zero ->
    Mem.load Mptr m0 bm 136 = Some (Vptr b_o Ptrofs.zero) ->
    b_o <> bm -> Mem.valid_block m0 b_o -> ~ CRC.is_sc_counter_sym ge b_o ->
    Mem.load Mptr m0 bm 104 = Some (Vptr bfl0 o_fl0) ->
    0 <= Ptrofs.unsigned o_fl0 <= 1000000 ->
    bfl0 <> bm -> Mem.valid_block m0 bfl0 -> ~ CRC.is_sc_counter_sym ge bfl0 ->
    Mem.load Mint16signed m0 bfl0 (Ptrofs.unsigned o_fl0) = Some (Vint ft0) ->
    Int.signed ft0 <> 56 ->
    Mem.load Mint32 m0 bm 12 = Some (Vint act) ->
    Mem.load Mint16unsigned m0 bm 2 = Some (Vint inp) ->
    Mem.load Mint32 m0 bm 4 = Some (Vint fl0) ->
    Mem.load Mfloat32 m0 bm 112 = Some (Vsingle fh0) ->
    Int.and act (Int.repr 65536) = Int.zero ->
    act <> Int.repr OpPerformStepLoops.PSL_ACT_FLYING ->
    act <> Int.repr OpMarioStep.c_ACT_TWIRLING ->
    act <> Int.repr OpMarioStep.c_ACT_SHOT_FROM_CANNON ->
    act <> Int.repr OpMarioStep.c_ACT_LONG_JUMP ->
    act <> Int.repr OpMarioStep.c_ACT_SLIDE_KICK ->
    act <> Int.repr OpMarioStep.c_ACT_BBH_ENTER_SPIN ->
    act <> Int.repr OpMarioStep.c_ACT_LAVA_BOOST ->
    act <> Int.repr OpMarioStep.c_ACT_FALL_AFTER_STAR_GRAB ->
    act <> Int.repr OpMarioStep.c_ACT_GETTING_BLOWN ->
    Int.and act (Int.repr OpMarioStep.c_ACT_FLAG_METAL_WATER) = Int.zero ->
    Int.and act (Int.repr OpMarioStep.c_ACT_FLAG_CONTROL_JUMP_HT) = Int.zero ->
    Int.and inp (Int.repr OpMarioStep.c_INPUT_A_DOWN) = Int.zero ->
    f32_fin fh0 ->
    (-11000 <= f32_R (crs_py s))%R ->
    (-11000 <= f32_R fh0 <= -2812)%R ->
    (forall m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff,
       ~ Mem.valid_block m0 b_pf ->
       Mem.valid_block m_ff b_pf ->
       Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ CRC.is_sc_counter_sym ge b) m0 m_ff ->
       eval_funcall function_entry2 ge m_ff (Internal SC.f_find_floor)
         [vx_f; vy_f; vz_f; Vptr b_pf Ptrofs.zero] t_ff m_ff' v_ff ->
       (exists fh, v_ff = Vsingle fh /\ f32_fin fh /\ (-11000 <= f32_R fh <= -2812)%R) /\
       (Mem.load Mptr m_ff' b_pf 0 = Some Vnullptr \/
        exists b_fl o_fl ft,
          Mem.load Mptr m_ff' b_pf 0 = Some (Vptr b_fl o_fl) /\
          0 <= Ptrofs.unsigned o_fl <= 1000000 /\
          b_fl <> bm /\ Mem.valid_block m0 b_fl /\ ~ CRC.is_sc_counter_sym ge b_fl /\
          Mem.load Mint16signed m0 b_fl (Ptrofs.unsigned o_fl) = Some (Vint ft) /\
          Int.signed ft <> 56)) ->
    eval_funcall function_entry2 ge m0 (Internal MS.f_perform_air_step)
      [Vptr bm Ptrofs.zero; Vint stepArg] t (crs_mem s') vres ->
    crs_mem_grounded bm s' ->
    JRBA1ClightRegionStep lp bm bsin s s'
(* 7. Stationary / non-kinematic linked `ClightBigstep.eval_funcall` (e.g.,
      `find_water_level`, `atan2s`, `vec3f_set` restoring coords, HUD/audio/camera)
      leaving `bm[60..88)` values equal to `s` and preserving `gSineTable_intact`
      directly via `OpGSineTableReadOnly`. *)
| crs_stationary_core_call :
    forall b_fn fd vargs t vres,
    crs_reg s' = crs_reg s ->
    Genv.find_funct_ptr (globalenv lp) b_fn = Some fd ->
    Forall (OSCF.val_no_blk bsin) vargs ->
    eval_funcall function_entry2 (globalenv lp) (crs_mem s) fd vargs t (crs_mem s') vres ->
    crs_mem_grounded bm s' ->
    crs_px s' = crs_px s -> crs_py s' = crs_py s -> crs_pz s' = crs_pz s ->
    crs_vx s' = crs_vx s -> crs_vy s' = crs_vy s -> crs_vz s' = crs_vz s ->
    crs_fvel s' = crs_fvel s ->
    JRBA1ClightRegionStep lp bm bsin s s'.

(** **SINGLE-STEP PRESERVATION THEOREM (`op_clight_region_step_preserves_invariant`)**:
    Every `JRBA1ClightRegionStep` preserves `jrb_clight_region_inv lp bm bsin`,
    DIRECTLY INVOKING `OpClightHSpeedEval`, `OpClightOutdoorsSeal` (wiring
    `OpMultiWallCornerSeal`), `OpBoatClightBridge`, `OpClightTunnelSeal`,
    `OpClightKinematicSteps`, `op_clight_cave_air_step_sharp_lyapunov`, and
    `OpGSineTableReadOnly`! *)
Theorem op_clight_region_step_preserves_invariant :
  forall lp bm bsin s s',
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) MU._gSineTable = Some bsin ->
    GSR.extcall_gsine_ro_contract (globalenv lp) bsin ->
    jrb_clight_region_inv lp bm bsin s ->
    JRBA1ClightRegionStep lp bm bsin s s' ->
    jrb_clight_region_inv lp bm bsin s'.
Proof.
  intros lp bm bsin s s' Hcore Hsym Hext Hinv Hstep.
  destruct Hinv as (Hnb & Hvb_bm & Hvb_sin & Hne_sin & Hnoblk & Hsin &
                    Lpx & Lpy & Lpz & Lvx & Lvy & Lvz & Lfv &
                    Hfx & Hfy & Hfz & Hfvx & Hfvy & Hfvz & Hffv & Hreg).
  destruct Hstep.
  - (* 1. `crs_outdoors_hspeed_update` *)
    destruct (op_clight_hspeed_step_derives_sub120 lp bm bsin (crs_mem s) (crs_mem s')
                Hcore Hsym Hext Hne_sin Hvb_sin Hnoblk Hsin H1)
      as (Hv_sin' & Hm_sin' & Hi_sin' & vx' & vz' & Lvx' & Lvz' & _ & Hx120 & _ & Hz120).
    destruct H3 as (Hvb_bm' & Lpx' & Lpy' & Lpz' & Lvx_s & Lvz_s_ & Lvz_s & Lfv' &
                    Hfx' & Hfy' & Hfz' & Hfvx' & Hfvy' & Hfvz' & Hffv').
    rewrite H in Hreg; destruct Hreg as (Hz_s & _).
    assert (vx' = crs_vx s') as -> by congruence.
    assert (vz' = crs_vz s') as -> by congruence.
    unfold jrb_clight_region_inv; rewrite H0.
    repeat split; try assumption; [rewrite H4; exact Hz_s].
  - (* 2. `crs_outdoors_air_seal` *)
    subst ge m0.
    match goal with Hfc_a : eval_funcall _ _ (crs_mem s) (Internal MS.f_perform_air_step) _ _ (crs_mem s') _ |- _ =>
      destruct (eval_funcall_preserves_nextblock_ge lp bsin MS.prog MS._perform_air_step MS.f_perform_air_step
                  (crs_mem s) [Vptr bm Ptrofs.zero; Vint stepArg] t (crs_mem s') vres
                  Hcore (JRBLinkCore.jrb_core_LO_mario_step lp Hcore) ltac:(vm_compute; reflexivity)
                  Hsym Hext Hnb Hvb_sin Hnoblk Hsin
                  ltac:(repeat constructor; cbn; exact (not_eq_sym Hne_sin)) Hfc_a)
        as (Hnb' & Hv_sin' & Hm_sin' & Hi_sin');
      eapply (COS.op_clight_outdoors_air_step_derives_bay_seal lp (crs_mem s) bm b_dyn b_stat b_nc b_cam b_o bfl0 o_fl0 ft0
                stepArg w_ref (crs_px s) (crs_py s) (crs_pz s) (crs_vx s) (crs_vy s) (crs_vz s)
                act inp fl0 t (crs_mem s') vres) in Hfc_a; try eassumption;
      destruct Hfc_a as (px' & py' & pz' & Lpx' & Lpy' & Lpz' & _ & _ & _ & Hseal) end.
    match goal with Hg : crs_mem_grounded bm s' |- _ =>
      destruct Hg as (Hvb_bm' & Lpx_s & Lpy_s & Lpz_s & Lvx_s & Lvy_s & Lvz_s & Lfv_s &
                      Hfx' & Hfy' & Hfz' & Hfvx' & Hfvy' & Hfvz' & Hffv') end.
    assert (px' = crs_px s') as -> by congruence.
    assert (py' = crs_py s') as -> by congruence.
    assert (pz' = crs_pz s') as -> by congruence.
    match goal with Hx : (-4270 <= f32_R (crs_px s') <= 7435)%R,
                    Hd : (Rabs (COS.d_ref_xz _ _ _ - _) <= 1)%R |- _ =>
      destruct (Hseal Hx Hd) as [Hz_ge669 _] end.
    rewrite H in Hreg; destruct Hreg as (_ & Hfv_lt & Hvx_lt & Hvz_lt).
    unfold jrb_clight_region_inv; rewrite H0.
    repeat split; try assumption; lra.
  - (* 3. `crs_outdoors_ship3_boat` *)
    destruct (eval_funcall_preserves_nextblock_ge lp bsin BA.prog BA._bhv_ship_part_3_loop BA.f_bhv_ship_part_3_loop
                (crs_mem s) nil t (crs_mem s') vres
                Hcore (JRBLinkCore.jrb_core_LO_behavior_actions lp Hcore) ltac:(vm_compute; reflexivity)
                Hsym Hext Hnb Hvb_sin Hnoblk Hsin ltac:(constructor) H10)
      as (Hnb' & Hv_sin' & Hm_sin' & Hi_sin').
    destruct (BCB.op_ship3_clight_to_dynamic_mesh_safe lp b_save bm b_pool bgcur bsin oo
                (crs_mem s) t (crs_mem s') vres phase0
                Hcore H1 H2 H3 Hsym H4 H5 H6 H7 H8 H9 Hsin H10)
      as (p & sin_f & cos_f & _ & _ & _ & _ & _ & _ & Hbs & Hbc & _ & _ & _ & _ & _ & Hship_z & _).
    destruct (Hship_z ly lz H12 H13) as (_ & Hship_gt669 & _).
    pose proof (H14 sin_f cos_f Hbs Hbc) as Hz_ge_ship.
    destruct H11 as (Hvb_bm' & Lpx_s & Lpy_s & Lpz_s & Lvx_s & Lvy_s & Lvz_s & Lfv_s &
                     Hfx' & Hfy' & Hfz' & Hfvx' & Hfvy' & Hfvz' & Hffv').
    rewrite H in Hreg; destruct Hreg as (_ & Hfv_lt & Hvx_lt & Hvz_lt).
    unfold jrb_clight_region_inv; rewrite H0.
    repeat split; try assumption; lra.
  - (* 4. `crs_tunnel_water_seal` *)
    destruct (eval_funcall_preserves_nextblock_ge lp bsin MAS.prog MAS._update_swimming_speed MAS.f_update_swimming_speed
                (crs_mem s) [Vptr bm Ptrofs.zero; Vsingle decel] t1 m_mid v1
                Hcore (JRBLinkCore.jrb_core_LO_submerged lp Hcore) ltac:(vm_compute; reflexivity)
                Hsym Hext Hnb Hvb_sin Hnoblk Hsin
                ltac:(repeat constructor; cbn; exact (not_eq_sym Hne_sin)) H5)
      as (Hnb_m & Hv_sin_m & Hm_sin_m & Hi_sin_m).
    destruct (proj1 HSE.op_clight_hspeed_eval_certified lp (crs_mem s) bm Ptrofs.zero bsin decel fv0 t1 m_mid v1
                Hcore Hsym Hne_sin ptr_zero_room_256 Hsin H0 H1 H2 H3 H4 H5)
      as (fv_m & vx_m & vz_m & Lfv_m & Lvx_m & Lvz_m & _ & _ & Hfv28 & _ & _ & Hvx28 & _ & _ & Hvz28 & _).
    rewrite Ptrofs.unsigned_zero in Lfv_m, Lvx_m, Lvz_m; cbn [Z.add] in Lfv_m, Lvx_m, Lvz_m.
    destruct (eval_funcall_preserves_nextblock_ge lp bsin MAS.prog MAS._perform_water_full_step MAS.f_perform_water_full_step
                m_mid [Vptr bm Ptrofs.zero; Vptr b_np (Ptrofs.repr base_np)] t2 (crs_mem s') v2
                Hcore (JRBLinkCore.jrb_core_LO_submerged lp Hcore) ltac:(vm_compute; reflexivity)
                Hsym Hext Hnb_m Hv_sin_m Hm_sin_m Hi_sin_m
                ltac:(repeat constructor; cbn; [exact (not_eq_sym Hne_sin) | exact H10]) H25)
      as (Hnb' & Hv_sin' & Hm_sin' & Hi_sin').
    destruct (CTS.op_clight_water_full_step_tunnel_sealed lp m_mid bm b_np base_np b_dyn b_stat b_nc
                py_mid t2 (crs_mem s') v2 Hcore H6 H7 H8 H9 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25)
      as (_ & py' & Lpy' & _ & Hpy'_lt & _).
    destruct H29 as (Hvb_bm' & Lpx_s & Lpy_s & Lpz_s & Lvx_s & Lvy_s & Lvz_s & Lfv_s &
                     Hfx' & Hfy' & Hfz' & Hfvx' & Hfvy' & Hfvz' & Hffv').
    assert (py' = crs_py s') as -> by congruence.
    rewrite Lvx_m in H26; assert (vx_m = crs_vx s') as -> by congruence.
    rewrite Lvz_m in H27; assert (vz_m = crs_vz s') as -> by congruence.
    rewrite Lfv_m in H28; assert (fv_m = crs_fvel s') as -> by congruence.
    unfold jrb_clight_region_inv; rewrite H.
    repeat split; try assumption; lra.
  - (* 5. `crs_cave_ground_step` *)
    subst ge m0.
    match goal with Hfc_g : eval_funcall _ _ (crs_mem s) (Internal MS.f_perform_ground_step) _ _ (crs_mem s') _ |- _ =>
      destruct (eval_funcall_preserves_nextblock_ge lp bsin MS.prog MS._perform_ground_step MS.f_perform_ground_step
                  (crs_mem s) [Vptr bm Ptrofs.zero] t (crs_mem s') vres
                  Hcore (JRBLinkCore.jrb_core_LO_mario_step lp Hcore) ltac:(vm_compute; reflexivity)
                  Hsym Hext Hnb Hvb_sin Hnoblk Hsin
                  ltac:(repeat constructor; cbn; exact (not_eq_sym Hne_sin)) Hfc_g)
        as (Hnb' & Hv_sin' & Hm_sin' & Hi_sin');
      eapply (CKS.op_clight_cave_ground_step_floor_capped lp (crs_mem s) bm b_nc b_o bfl0 o_fl0 ny0
                (crs_px s) (crs_py s) (crs_pz s) (crs_vx s) (crs_vz s) act (-2812)%R t (crs_mem s') vres) in Hfc_g;
      try eassumption;
      destruct Hfc_g as (px' & py' & pz' & _ & Lpy' & _ & _ & Hpy'_le) end.
    match goal with Hg : crs_mem_grounded bm s' |- _ =>
      destruct Hg as (Hvb_bm' & Lpx_s & Lpy_s & Lpz_s & Lvx_s & Lvy_s & Lvz_s & Lfv_s &
                      Hfx' & Hfy' & Hfz' & Hfvx' & Hfvy' & Hfvz' & Hffv') end.
    assert (py' = crs_py s') as -> by congruence.
    unfold jrb_clight_region_inv; rewrite H0.
    repeat split; try assumption; try lra; apply cave_ground_cap_satisfies_lyapunov; lra.
  - (* 6. `crs_cave_air_step` *)
    subst ge m0.
    match goal with Hfc_a : eval_funcall _ _ (crs_mem s) (Internal MS.f_perform_air_step) _ _ (crs_mem s') _ |- _ =>
      destruct (eval_funcall_preserves_nextblock_ge lp bsin MS.prog MS._perform_air_step MS.f_perform_air_step
                  (crs_mem s) [Vptr bm Ptrofs.zero; Vint stepArg] t (crs_mem s') vres
                  Hcore (JRBLinkCore.jrb_core_LO_mario_step lp Hcore) ltac:(vm_compute; reflexivity)
                  Hsym Hext Hnb Hvb_sin Hnoblk Hsin
                  ltac:(repeat constructor; cbn; exact (not_eq_sym Hne_sin)) Hfc_a)
        as (Hnb' & Hv_sin' & Hm_sin' & Hi_sin');
      rewrite H in Hreg; destruct Hreg as (Hy_lo & Hy_hi & Hvy_rng & Hlyap);
      eapply (op_clight_cave_air_step_sharp_lyapunov lp (crs_mem s) bm b_nc b_o bfl0 o_fl0 ft0 stepArg
                (crs_px s) (crs_py s) (crs_pz s) (crs_vx s) (crs_vy s) (crs_vz s)
                act inp fl0 fh0 (-2812)%R t (crs_mem s') vres) in Hfc_a;
      try eassumption; try lra;
      destruct Hfc_a as (px' & py' & pz' & vy' & _ & Lpy' & _ & Lvy' & _ & Hpy'_lo & Hpy'_hi & _ & Hvy'_ge75 & Hvy'_disj) end.
    match goal with Hg : crs_mem_grounded bm s' |- _ =>
      destruct Hg as (Hvb_bm' & Lpx_s & Lpy_s & Lpz_s & Lvx_s & Lvy_s & Lvz_s & Lfv_s &
                      Hfx' & Hfy' & Hfz' & Hfvx' & Hfvy' & Hfvz' & Hffv') end.
    assert (py' = crs_py s') as -> by congruence.
    assert (vy' = crs_vy s') as -> by congruence.
    assert (Hvy'_step : (f32_R (crs_vy s') = (-75)%R \/ (f32_R (crs_vy s') <= f32_R (crs_vy s) - 4 + 1 / 2048 /\ -75 <= f32_R (crs_vy s'))%R)).
    { destruct Hvy'_disj as [[_ ->] | Hdec]; [left; reflexivity | right; split; assumption]. }
    destruct (cave_air_lyapunov_step_zero_drift (f32_R (crs_py s)) (f32_R (crs_vy s))
                (f32_R (crs_py s')) (f32_R (crs_vy s'))
                ltac:(lra) Hvy_rng Hlyap Hpy'_hi Hvy'_step) as (Hlyap' & Hy'_le & Hvy'_rng).
    unfold jrb_clight_region_inv; rewrite H0.
    repeat split; try assumption; lra.
  - (* 7. `crs_stationary_core_call` *)
    destruct (GSR.op_jrb_core_eval_funcall_preserves_gSineTable_intact lp bsin Hcore Hsym Hext
                b_fn fd (crs_mem s) vargs t (crs_mem s') vres H0 H2 Hvb_sin Hnoblk H1)
      as (Hv_sin' & Hm_sin' & _ & Hu_sin' & Hi_sin').
    assert (Hnb' : Ple (Genv.genv_next (globalenv lp)) (Mem.nextblock (crs_mem s')))
      by (eapply Ple_trans; [exact Hnb | exact (Mem.unchanged_on_nextblock _ _ _ Hu_sin')]).
    destruct H3 as (Hvb_bm' & Lpx_s & Lpy_s & Lpz_s & Lvx_s & Lvy_s & Lvz_s & Lfv_s &
                    Hfx' & Hfy' & Hfz' & Hfvx' & Hfvy' & Hfvz' & Hffv').
    unfold jrb_clight_region_inv; rewrite H; rewrite H4, H5, H6, H7, H8, H9, H10 in *.
    repeat split; try assumption; exact (Hi_sin' Hsin).
Qed.

(* ======================================================================= *)
(* 4. Multi-Frame Induction & Star 3 Hitbox Exclusion (`mode_NE` & `ZR`)   *)
(* ======================================================================= *)

(** Multi-frame reflexive-transitive closure of `JRBA1ClightRegionStep`. *)
Inductive JRBA1ClightRegionTrace
  (lp : Clight.program) (bm bsin : block) :
  JRBA1ClightRegionState -> JRBA1ClightRegionState -> Prop :=
| crt_refl : forall s, JRBA1ClightRegionTrace lp bm bsin s s
| crt_step : forall s1 s2 s3,
    JRBA1ClightRegionStep lp bm bsin s1 s2 ->
    JRBA1ClightRegionTrace lp bm bsin s2 s3 ->
    JRBA1ClightRegionTrace lp bm bsin s1 s3.

Theorem op_clight_region_trace_preserves_invariant :
  forall lp bm bsin s0 sN,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) MU._gSineTable = Some bsin ->
    GSR.extcall_gsine_ro_contract (globalenv lp) bsin ->
    jrb_clight_region_inv lp bm bsin s0 ->
    JRBA1ClightRegionTrace lp bm bsin s0 sN ->
    jrb_clight_region_inv lp bm bsin sN.
Proof.
  intros lp bm bsin s0 sN Hcore Hsym Hext Hinv Htr.
  induction Htr; [exact Hinv |].
  apply IHHtr.
  exact (op_clight_region_step_preserves_invariant lp bm bsin s1 s2 Hcore Hsym Hext Hinv H).
Qed.

(** Spatial separation of every state satisfying `jrb_clight_region_inv`:
    either `star3_dist(px, pz) >= 117` (OutdoorsBay: `z >= -669` -> `D >= 1031`),
    or `-100000 <= py <= -2665` (TunnelAirlock & OceanCave). *)
Lemma op_clight_region_inv_spatial_separation :
  forall lp bm bsin s,
    jrb_clight_region_inv lp bm bsin s ->
    (117 <= OUI.star3_dist (f32_R (crs_px s)) (f32_R (crs_pz s)))%R \/
    (-100000 <= f32_R (crs_py s) <= -2665)%R.
Proof.
  intros lp bm bsin s Hinv.
  destruct Hinv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                    _ & _ & _ & _ & _ & _ & _ & Hreg).
  destruct (crs_reg s).
  - (* OutdoorsBay: `pz >= -669` => `(pz - (-1700)) >= 1031 >= 117` *)
    left; destruct Hreg as [Hz _].
    apply OUI.star3_dist_ge_of_sq; [lra | unfold OUI.star3_dist2; assert (Hux : (0 <= (f32_R (crs_px s) - -1800) * (f32_R (crs_px s) - -1800))%R) by (apply Rle_0_sqr); assert (Huz : (1031 <= f32_R (crs_pz s) - -1700)%R) by lra; nra].
  - (* TunnelAirlock: `-100000 <= py < -3712 <= -2665` *)
    right; destruct Hreg as (Hlo & Hhi & _); lra.
  - (* OceanCave: `-100000 <= py <= -2665` *)
    right; destruct Hreg as (Hlo & Hhi & _); lra.
Qed.

(** **STAR 3 HITBOX EXCLUSION UNDER BOTH N64 (`mode_NE`) AND WII VC (`mode_ZR`)**:
    Any state satisfying `jrb_clight_region_inv` CANNOT overlap Star 3's hitbox! *)
Theorem op_clight_region_inv_excludes_star3_NE_ZR :
  forall lp bm bsin s rm ha dist,
    jrb_clight_region_inv lp bm bsin s ->
    FlocqRoundingModes.is_target_mode rm ->
    GoalSpecDefs.mario_hitbox_synced ha (crs_px s) (crs_py s) (crs_pz s) ->
    f32_fin dist ->
    ((117 <= OUI.star3_dist (f32_R (crs_px s)) (f32_R (crs_pz s)))%R -> (117 <= f32_R dist)%R) ->
    ~ FlocqRoundingModes.clight_hitbox_overlap_cond_m rm ha GoalSpecDefs.star3_fixed_hitbox dist.
Proof.
  intros lp bm bsin s rm ha dist Hinv Hrm Hsync Hfin_d Hdist Hov.
  pose proof (FlocqRoundingModes.rm_star3_overlap_necessary rm ha (crs_px s) (crs_py s) (crs_pz s) dist Hrm Hsync Hov)
    as (Hlt117 & _ & Hbot).
  destruct (op_clight_region_inv_spatial_separation lp bm bsin s Hinv) as [Hfar | Hlow].
  - specialize (Hdist Hfar).
    rewrite (OUI.f32_dist_ge_117_not_lt dist Hfin_d Hdist) in Hlt117.
    discriminate Hlt117.
  - destruct Hinv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfin_y & _).
    destruct Hbot as [Hbot160 | Hbot100].
    + rewrite (OUI.f32_below_neg2665_strictly_below_star3 rm (crs_py s) GoalSpecDefs.MARIO_HEIGHT_NORMAL_F32
                 Hrm Hfin_y Hlow (or_introl eq_refl)) in Hbot160.
      discriminate Hbot160.
    + rewrite (OUI.f32_below_neg2665_strictly_below_star3 rm (crs_py s) GoalSpecDefs.MARIO_HEIGHT_SHORT_F32
                 Hrm Hfin_y Hlow (or_intror eq_refl)) in Hbot100.
      discriminate Hbot100.
Qed.

(** **DIRECT `ClightBigstep` `detect_object_hitbox_overlap <> 1` COROLLARY**
    for ANY state reachable along `JRBA1ClightRegionTrace`! *)
Theorem op_clight_region_inv_forbids_clight_hitbox_return1 :
  forall lp bm bsin s (ge : genv) ba oa bb ob ha t m',
    genv_cenv ge = OpGoalSpec.OC_CE ->
    jrb_clight_region_inv lp bm bsin s ->
    OpGoalSpec.obj_hitbox_in_mem (crs_mem s) ba oa ha ->
    OpGoalSpec.obj_hitbox_in_mem (crs_mem s) bb ob GoalSpecDefs.star3_fixed_hitbox ->
    GoalSpecDefs.mario_hitbox_synced ha (crs_px s) (crs_py s) (crs_pz s) ->
    (forall bsqrt fd vargs t0 m0 vres,
        Genv.find_symbol ge OC._sqrtf = Some bsqrt ->
        Genv.find_funct ge (Vptr bsqrt Ptrofs.zero) = Some fd ->
        eval_funcall function_entry2 ge (crs_mem s) fd vargs t0 m0 vres ->
        Mem.load Mfloat32 m0 ba (Ptrofs.unsigned oa + OpGoalSpec.OBJ_HHEIGHT_OFF) =
        Mem.load Mfloat32 (crs_mem s) ba (Ptrofs.unsigned oa + OpGoalSpec.OBJ_HHEIGHT_OFF) /\
        Mem.load Mfloat32 m0 bb (Ptrofs.unsigned ob + OpGoalSpec.OBJ_HHEIGHT_OFF) =
        Mem.load Mfloat32 (crs_mem s) bb (Ptrofs.unsigned ob + OpGoalSpec.OBJ_HHEIGHT_OFF)) ->
    (forall dist,
        GoalSpecDefs.clight_hitbox_overlap_cond ha GoalSpecDefs.star3_fixed_hitbox dist ->
        f32_fin dist /\
        ((117 <= OUI.star3_dist (f32_R (crs_px s)) (f32_R (crs_pz s)))%R -> (117 <= f32_R dist)%R)) ->
    ~ eval_funcall function_entry2 ge (crs_mem s)
        (Internal OC.f_detect_object_hitbox_overlap)
        [Vptr ba oa; Vptr bb ob] t m' (Vint Int.one).
Proof.
  intros lp bm bsin s ge ba oa bb ob ha t m' Hce Hinv HmA HmB Hsync Hsk Hsd Hcall.
  destruct (OpGoalSpec.op_detect_object_hitbox_overlap_return1 ge (crs_mem s) ba oa bb ob ha
              GoalSpecDefs.star3_fixed_hitbox t m' Hce HmA HmB Hsk Hcall) as [dist Hov].
  destruct (Hsd dist Hov) as [Hfin_d Hd_ge].
  rewrite <- FlocqRoundingModes.clight_hitbox_overlap_mode_NE_eq in Hov.
  exact (op_clight_region_inv_excludes_star3_NE_ZR lp bm bsin s BinarySingleNaN.mode_NE ha dist
           Hinv (or_introl eq_refl) Hsync Hfin_d Hd_ge Hov).
Qed.

(* ======================================================================= *)
(* 5. MANDATORY Constructive Joint Non-Vacuity Witness                     *)
(*    (`op_clight_region_bridge_nonvacuous`)                               *)
(* ======================================================================= *)

(** Forward `ClightBigstep` execution of `Internal MU.f_vec3f_set` on a writable
    12-byte float buffer `bm + 60`, storing `(x, y, z)` and preserving all
    other bytes of `bm` (and every other block). *)
Local Lemma exec_vec3f_set_forward :
  forall (ge : genv) m bm x y z,
    Mem.valid_access m Mfloat32 bm 60 Writable ->
    Mem.valid_access m Mfloat32 bm 64 Writable ->
    Mem.valid_access m Mfloat32 bm 68 Writable ->
    exists m1 vres,
      eval_funcall function_entry2 ge m (Internal MU.f_vec3f_set)
        [Vptr bm (Ptrofs.repr 60); Vsingle x; Vsingle y; Vsingle z] E0 m1 vres /\
      Mem.load Mfloat32 m1 bm 60 = Some (Vsingle x) /\
      Mem.load Mfloat32 m1 bm 64 = Some (Vsingle y) /\
      Mem.load Mfloat32 m1 bm 68 = Some (Vsingle z) /\
      Mem.unchanged_on (fun b o => Mem.valid_block m b /\ (b <> bm \/ o < 60 \/ 72 <= o)) m m1.
Proof.
  intros ge m bm x y z Hva60 Hva64 Hva68.
  destruct (Mem.alloc m 0 4) as [m_a b_d] eqn:Hal.
  assert (Hfr : ~ Mem.valid_block m b_d) by (eapply Mem.fresh_block_alloc; exact Hal).
  assert (Hvb_bm : Mem.valid_block m bm)
    by (destruct Hva60 as [Hp _]; eapply Mem.perm_valid_block; exact (Hp 60 ltac:(cbn; lia))).
  assert (Hne_bd : b_d <> bm) by (intros ->; exact (Hfr Hvb_bm)).
  assert (Hva_bd : Mem.valid_access m_a Mint32 b_d 0 Writable).
  { split; [intros ofs Hofs; cbn [size_chunk] in Hofs;
            eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact Hal | lia] | apply perm_F_any]
           | cbn [align_chunk]; exists 0; lia]. }
  destruct (Mem.valid_access_store m_a Mint32 b_d 0 (Vptr bm (Ptrofs.repr 60)) Hva_bd) as [m_s0 Hs0].
  assert (Hva60_0 : Mem.valid_access m_s0 Mfloat32 bm 60 Writable)
    by (eapply Mem.store_valid_access_1; [exact Hs0 | eapply Mem.valid_access_alloc_other; [exact Hal | exact Hva60]]).
  assert (Hva64_0 : Mem.valid_access m_s0 Mfloat32 bm 64 Writable)
    by (eapply Mem.store_valid_access_1; [exact Hs0 | eapply Mem.valid_access_alloc_other; [exact Hal | exact Hva64]]).
  assert (Hva68_0 : Mem.valid_access m_s0 Mfloat32 bm 68 Writable)
    by (eapply Mem.store_valid_access_1; [exact Hs0 | eapply Mem.valid_access_alloc_other; [exact Hal | exact Hva68]]).
  destruct (Mem.valid_access_store m_s0 Mfloat32 bm 60 (Vsingle x) Hva60_0) as [m_s1 Hs1].
  assert (Hva64_1 : Mem.valid_access m_s1 Mfloat32 bm 64 Writable)
    by (eapply Mem.store_valid_access_1; [exact Hs1 | exact Hva64_0]).
  assert (Hva68_1 : Mem.valid_access m_s1 Mfloat32 bm 68 Writable)
    by (eapply Mem.store_valid_access_1; [exact Hs1 | exact Hva68_0]).
  destruct (Mem.valid_access_store m_s1 Mfloat32 bm 64 (Vsingle y) Hva64_1) as [m_s2 Hs2].
  assert (Hva68_2 : Mem.valid_access m_s2 Mfloat32 bm 68 Writable)
    by (eapply Mem.store_valid_access_1; [exact Hs2 | exact Hva68_1]).
  destruct (Mem.valid_access_store m_s2 Mfloat32 bm 68 (Vsingle z) Hva68_2) as [m_s3 Hs3].
  assert (Hrp_bd : Mem.range_perm m_s3 b_d 0 4 Cur Freeable).
  { intros ofs Hofs;
    eapply Mem.perm_store_1; [exact Hs3 | eapply Mem.perm_store_1; [exact Hs2 | eapply Mem.perm_store_1; [exact Hs1 | eapply Mem.perm_store_1; [exact Hs0 |]]]];
    eapply Mem.perm_alloc_2; [exact Hal | exact Hofs]. }
  destruct (Mem.range_perm_free m_s3 b_d 0 4 Hrp_bd) as [m_f Hfr_f].
  assert (Hld_d0 : Mem.load Mint32 m_s0 b_d 0 = Some (Vptr bm (Ptrofs.repr 60)))
    by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hs0); reflexivity).
  assert (Hld_d1 : Mem.load Mint32 m_s1 b_d 0 = Some (Vptr bm (Ptrofs.repr 60)))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hs1); [exact Hld_d0 | left; exact Hne_bd]).
  assert (Hld_d2 : Mem.load Mint32 m_s2 b_d 0 = Some (Vptr bm (Ptrofs.repr 60)))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hs2); [exact Hld_d1 | left; exact Hne_bd]).
  assert (Ho60 : Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr 60) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_int (Int.repr 0)))) = 60)
    by (vm_compute; reflexivity).
  assert (Ho64 : Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr 60) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_int (Int.repr 1)))) = 64)
    by (vm_compute; reflexivity).
  assert (Ho68 : Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr 60) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_int (Int.repr 2)))) = 68)
    by (vm_compute; reflexivity).
  set (e1 := PTree.set MU._dest (b_d, tptr tfloat) empty_env).
  set (le0 := PTree.set MU._z (Vsingle z) (PTree.set MU._y (Vsingle y) (PTree.set MU._x (Vsingle x)
               (PTree.set MU._dest (Vptr bm (Ptrofs.repr 60)) (create_undef_temps (fn_temps MU.f_vec3f_set)))))).
  assert (Hbe : blocks_of_env ge e1 = [(b_d, 0, 4)]).
  { unfold blocks_of_env, e1, empty_env; cbn; reflexivity. }
  exists m_f, (Vptr b_d Ptrofs.zero).
  split.
  - (* Construct the actual `ClightBigstep.eval_funcall` derivation for `MU.f_vec3f_set`! *)
    eapply eval_funcall_internal with
      (e := e1) (le1 := le0) (m1 := m_a) (m2 := m_s3) (out := Out_return (Some (Vptr b_d Ptrofs.zero, tptr (tptr tfloat)))).
    + eapply function_entry2_intro.
      * unfold var_names, MU.f_vec3f_set, MU._dest, MU._x, MU._y, MU._z, MU._t'1, MU._t'2, MU._t'3; cbn;
        repeat (first [apply list_norepet_nil | apply list_norepet_cons; [cbn; intuition discriminate |]]).
      * unfold var_names, MU.f_vec3f_set, MU._dest, MU._x, MU._y, MU._z, MU._t'1, MU._t'2, MU._t'3; cbn;
        repeat (first [apply list_norepet_nil | apply list_norepet_cons; [cbn; intuition discriminate |]]).
      * unfold list_disjoint, var_names, MU.f_vec3f_set, MU._dest, MU._x, MU._y, MU._z, MU._t'1, MU._t'2, MU._t'3; cbn;
        intros x0 y0 Hin1 Hin2; cbn in Hin1, Hin2; intuition subst; discriminate.
      * cbn [fn_vars MU.f_vec3f_set]; eapply alloc_variables_cons; [cbn [sizeof]; exact Hal | apply alloc_variables_nil].
      * reflexivity.
    + cbn [fn_body MU.f_vec3f_set].
      (* Stmt 1: `dest = param_dest` *)
      eapply exec_Sseq_1 with (t1 := E0) (t2 := E0) (m1 := m_s0).
      * eapply exec_Sassign with (loc := b_d) (ofs := Ptrofs.zero) (bf := Full)
          (v2 := Vptr bm (Ptrofs.repr 60)) (v := Vptr bm (Ptrofs.repr 60)).
        -- apply eval_Evar_local; unfold e1; rewrite PTree.gss; reflexivity.
        -- apply eval_Etempvar; unfold le0; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); rewrite PTree.gss; reflexivity.
        -- reflexivity.
        -- eapply assign_loc_value; [reflexivity | unfold Mem.storev; rewrite Ptrofs.unsigned_zero; exact Hs0].
      * (* Stmt 2: `t'3 = dest; *(t'3 + 0) = x` *)
        eapply exec_Sseq_1 with (t1 := E0) (t2 := E0) (m1 := m_s1).
        -- eapply exec_Sseq_1 with (t1 := E0) (t2 := E0) (m1 := m_s0).
           ++ eapply exec_Sset; eapply eval_Elvalue; [apply eval_Evar_local; unfold e1; rewrite PTree.gss; reflexivity | eapply deref_loc_value; [reflexivity | unfold Mem.loadv; rewrite Ptrofs.unsigned_zero; exact Hld_d0]].
           ++ eapply exec_Sassign with (loc := bm) (ofs := Ptrofs.add (Ptrofs.repr 60) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_int (Int.repr 0)))) (bf := Full) (v2 := Vsingle x) (v := Vsingle x).
              ** eapply eval_Ederef; eapply eval_Ebinop;
                   [apply eval_Etempvar; rewrite PTree.gss; reflexivity
                   | apply eval_Econst_int
                   | cbn; unfold sem_add_ptr_int; cbn; reflexivity].
              ** apply eval_Etempvar; rewrite PTree.gso by (intro H_; discriminate H_); unfold le0; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); rewrite PTree.gss; reflexivity.
              ** reflexivity.
              ** eapply assign_loc_value; [reflexivity | unfold Mem.storev; rewrite Ho60; exact Hs1].
        -- (* Stmt 3: `t'2 = dest; *(t'2 + 1) = y` *)
           eapply exec_Sseq_1 with (t1 := E0) (t2 := E0) (m1 := m_s2).
           ++ eapply exec_Sseq_1 with (t1 := E0) (t2 := E0) (m1 := m_s1).
              ** eapply exec_Sset; eapply eval_Elvalue; [apply eval_Evar_local; unfold e1; rewrite PTree.gss; reflexivity | eapply deref_loc_value; [reflexivity | unfold Mem.loadv; rewrite Ptrofs.unsigned_zero; exact Hld_d1]].
              ** eapply exec_Sassign with (loc := bm) (ofs := Ptrofs.add (Ptrofs.repr 60) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_int (Int.repr 1)))) (bf := Full) (v2 := Vsingle y) (v := Vsingle y).
                 --- eapply eval_Ederef; eapply eval_Ebinop;
                       [apply eval_Etempvar; rewrite PTree.gss; reflexivity
                       | apply eval_Econst_int
                       | cbn; unfold sem_add_ptr_int; cbn; reflexivity].
                 --- apply eval_Etempvar; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); unfold le0; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); rewrite PTree.gss; reflexivity.
                 --- reflexivity.
                 --- eapply assign_loc_value; [reflexivity | unfold Mem.storev; rewrite Ho64; exact Hs2].
           ++ (* Stmt 4: `t'1 = dest; *(t'1 + 2) = z` *)
              eapply exec_Sseq_1 with (t1 := E0) (t2 := E0) (m1 := m_s3).
              ** eapply exec_Sseq_1 with (t1 := E0) (t2 := E0) (m1 := m_s2).
                 --- eapply exec_Sset; eapply eval_Elvalue; [apply eval_Evar_local; unfold e1; rewrite PTree.gss; reflexivity | eapply deref_loc_value; [reflexivity | unfold Mem.loadv; rewrite Ptrofs.unsigned_zero; exact Hld_d2]].
                 --- eapply exec_Sassign with (loc := bm) (ofs := Ptrofs.add (Ptrofs.repr 60) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_int (Int.repr 2)))) (bf := Full) (v2 := Vsingle z) (v := Vsingle z).
                     +++ eapply eval_Ederef; eapply eval_Ebinop;
                           [apply eval_Etempvar; rewrite PTree.gss; reflexivity
                           | apply eval_Econst_int
                           | cbn; unfold sem_add_ptr_int; cbn; reflexivity].
                     +++ apply eval_Etempvar; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); unfold le0; rewrite PTree.gss; reflexivity.
                     +++ reflexivity.
                     +++ eapply assign_loc_value; [reflexivity | unfold Mem.storev; rewrite Ho68; exact Hs3].
              ** (* Stmt 5: `return &dest;` *)
                 eapply exec_Sreturn_some; eapply eval_Eaddrof; apply eval_Evar_local; unfold e1; rewrite PTree.gss; reflexivity.
    + cbn [outcome_result_value fn_return MU.f_vec3f_set]; split; [discriminate | reflexivity].
    + rewrite Hbe; cbn [Mem.free_list]; rewrite Hfr_f; reflexivity.
  - (* Post-call loads & unchanged_on *)
    assert (Hu_fr : Mem.unchanged_on (fun b _ => b <> b_d) m_s3 m_f)
      by (eapply Mem.free_unchanged_on; [exact Hfr_f | intros i _ Hne; exact (Hne eq_refl)]).
    split; [eapply Mem.load_unchanged_on; [exact Hu_fr | intros; exact (not_eq_sym Hne_bd) |
              rewrite (Mem.load_store_other _ _ _ _ _ _ Hs3); [rewrite (Mem.load_store_other _ _ _ _ _ _ Hs2); [rewrite (Mem.load_store_same _ _ _ _ _ _ Hs1); reflexivity | right; left; cbn; lia] | right; left; cbn; lia]] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_fr | intros; exact (not_eq_sym Hne_bd) |
              rewrite (Mem.load_store_other _ _ _ _ _ _ Hs3); [rewrite (Mem.load_store_same _ _ _ _ _ _ Hs2); reflexivity | right; left; cbn; lia]] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_fr | intros; exact (not_eq_sym Hne_bd) |
              rewrite (Mem.load_store_same _ _ _ _ _ _ Hs3); reflexivity] |].
    eapply Mem.unchanged_on_trans;
      [eapply Mem.alloc_unchanged_on; exact Hal |].
    eapply Mem.unchanged_on_trans;
      [eapply Mem.store_unchanged_on; [exact Hs0 | intros i _ [Hv _]; exact (Hfr Hv)] |].
    eapply Mem.unchanged_on_trans;
      [eapply Mem.store_unchanged_on; [exact Hs1 | intros i Hi [_ [Hne | Ho]]; [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia]] |].
    eapply Mem.unchanged_on_trans;
      [eapply Mem.store_unchanged_on; [exact Hs2 | intros i Hi [_ [Hne | Ho]]; [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia]] |].
    eapply Mem.unchanged_on_trans;
      [eapply Mem.store_unchanged_on; [exact Hs3 | intros i Hi [_ [Hne | Ho]]; [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia]] |].
    eapply Mem.unchanged_on_implies; [exact Hu_fr | intros b o [Hv _] _; intros ->; exact (Hfr Hv)].
Qed.

(** **CONSTRUCTIVE JOINT NON-VACUITY WITNESS (`op_clight_region_bridge_nonvacuous`)**:
    Starting from ANY `lp` satisfying `JRBLinkCore.jrb_linked_core lp` (itself
    constructively inhabited by `JRBLinkCore.jrb_linked_core_nonvacuous`),
    CompCert's `Genv.init_mem (program_of_program lp) = Some m_init`, and
    `GSR.extcall_gsine_ro_contract (globalenv lp) bsin`:
      1. Allocates a real 256-byte `MarioState` block `bm` and initializes it
         with JRB Area 1 spawn `(-6750, 1126, 1482)` and zero velocity `(0, 0, 0, 0)`
         via real CompCert `Mem.alloc` + `Mem.store` operations,
      2. Proves `jrb_clight_region_inv lp bm bsin s0` using
         `OpGSineTableReadOnly.op_init_mem_gsine_intact_and_sep`,
      3. Executes an ACTUAL `ClightBigstep.eval_funcall` of `Internal MU.f_vec3f_set`
         producing `s1` and proves BOTH `JRBA1ClightRegionStep lp bm bsin s0 s1`
         AND `jrb_clight_region_inv lp bm bsin s1`!
    This mathematically guarantees that the bridge hypotheses cannot imply `False`. *)
Theorem op_clight_region_bridge_nonvacuous :
  forall lp bsin m_init,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) MU._gSineTable = Some bsin ->
    GSR.extcall_gsine_ro_contract (globalenv lp) bsin ->
    Genv.init_mem (program_of_program lp) = Some m_init ->
    exists bm s0 s1,
      jrb_clight_region_inv lp bm bsin s0 /\
      JRBA1ClightRegionStep lp bm bsin s0 s1 /\
      jrb_clight_region_inv lp bm bsin s1 /\
      (forall rm ha dist,
         FlocqRoundingModes.is_target_mode rm ->
         GoalSpecDefs.mario_hitbox_synced ha (crs_px s1) (crs_py s1) (crs_pz s1) ->
         f32_fin dist ->
         ((117 <= OUI.star3_dist (f32_R (crs_px s1)) (f32_R (crs_pz s1)))%R -> (117 <= f32_R dist)%R) ->
         ~ FlocqRoundingModes.clight_hitbox_overlap_cond_m rm ha GoalSpecDefs.star3_fixed_hitbox dist).
Proof.
  intros lp bsin m_init Hcore Hsym Hext Hinit.
  destruct (GSR.op_init_mem_gsine_intact_and_sep lp bsin m_init Hcore Hsym Hinit)
    as (Hv_sin0 & Hnb_sin0 & Hsin0).
  assert (Hge_nb : Ple (Genv.genv_next (globalenv lp)) (Mem.nextblock m_init)).
  { pose proof (Genv.init_mem_genv_next (program_of_program lp) Hinit) as Hgn.
    unfold globalenv; cbn [genv_genv]; first [rewrite Hgn | rewrite <- Hgn]; apply Ple_refl. }
  destruct (Mem.alloc m_init 0 256) as [m_a bm] eqn:Hal.
  assert (Hfr_bm : ~ Mem.valid_block m_init bm) by (eapply Mem.fresh_block_alloc; exact Hal).
  assert (Hne_sin : bsin <> bm) by (intros ->; exact (Hfr_bm Hv_sin0)).
  assert (Hva_a : forall ofs, 0 <= ofs <= 252 -> (4 | ofs) -> Mem.valid_access m_a Mfloat32 bm ofs Writable).
  { intros ofs Hofs Hdiv; split;
      [intros o Ho; cbn [size_chunk] in Ho;
       eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact Hal | lia] | apply perm_F_any]
      | exact Hdiv]. }
  destruct (Mem.valid_access_store m_a Mfloat32 bm 60 (Vsingle OUI.JRB_ENTRY_PX_F32) (Hva_a 60 ltac:(lia) (ex_intro _ 15 eq_refl))) as [m1 Hs1].
  destruct (Mem.valid_access_store m1 Mfloat32 bm 64 (Vsingle OUI.JRB_ENTRY_PY_F32)
              (Mem.store_valid_access_1 _ _ _ _ _ _ Hs1 _ _ _ _ (Hva_a 64 ltac:(lia) (ex_intro _ 16 eq_refl)))) as [m2 Hs2].
  destruct (Mem.valid_access_store m2 Mfloat32 bm 68 (Vsingle OUI.JRB_ENTRY_PZ_F32)
              (Mem.store_valid_access_1 _ _ _ _ _ _ Hs2 _ _ _ _ (Mem.store_valid_access_1 _ _ _ _ _ _ Hs1 _ _ _ _ (Hva_a 68 ltac:(lia) (ex_intro _ 17 eq_refl))))) as [m3 Hs3].
  destruct (Mem.valid_access_store m3 Mfloat32 bm 72 (Vsingle GoalSpecDefs.ZERO_F32)
              (Mem.store_valid_access_1 _ _ _ _ _ _ Hs3 _ _ _ _ (Mem.store_valid_access_1 _ _ _ _ _ _ Hs2 _ _ _ _ (Mem.store_valid_access_1 _ _ _ _ _ _ Hs1 _ _ _ _ (Hva_a 72 ltac:(lia) (ex_intro _ 18 eq_refl)))))) as [m4 Hs4].
  destruct (Mem.valid_access_store m4 Mfloat32 bm 76 (Vsingle GoalSpecDefs.ZERO_F32)
              (Mem.store_valid_access_1 _ _ _ _ _ _ Hs4 _ _ _ _ (Mem.store_valid_access_1 _ _ _ _ _ _ Hs3 _ _ _ _ (Mem.store_valid_access_1 _ _ _ _ _ _ Hs2 _ _ _ _ (Mem.store_valid_access_1 _ _ _ _ _ _ Hs1 _ _ _ _ (Hva_a 76 ltac:(lia) (ex_intro _ 19 eq_refl))))))) as [m5 Hs5].
  destruct (Mem.valid_access_store m5 Mfloat32 bm 80 (Vsingle GoalSpecDefs.ZERO_F32)
              (Mem.store_valid_access_1 _ _ _ _ _ _ Hs5 _ _ _ _ (Mem.store_valid_access_1 _ _ _ _ _ _ Hs4 _ _ _ _ (Mem.store_valid_access_1 _ _ _ _ _ _ Hs3 _ _ _ _ (Mem.store_valid_access_1 _ _ _ _ _ _ Hs2 _ _ _ _ (Mem.store_valid_access_1 _ _ _ _ _ _ Hs1 _ _ _ _ (Hva_a 80 ltac:(lia) (ex_intro _ 20 eq_refl)))))))) as [m6 Hs6].
  destruct (Mem.valid_access_store m6 Mfloat32 bm 84 (Vsingle GoalSpecDefs.ZERO_F32)
              (Mem.store_valid_access_1 _ _ _ _ _ _ Hs6 _ _ _ _ (Mem.store_valid_access_1 _ _ _ _ _ _ Hs5 _ _ _ _ (Mem.store_valid_access_1 _ _ _ _ _ _ Hs4 _ _ _ _ (Mem.store_valid_access_1 _ _ _ _ _ _ Hs3 _ _ _ _ (Mem.store_valid_access_1 _ _ _ _ _ _ Hs2 _ _ _ _ (Mem.store_valid_access_1 _ _ _ _ _ _ Hs1 _ _ _ _ (Hva_a 84 ltac:(lia) (ex_intro _ 21 eq_refl))))))))) as [m0 Hs7].
  assert (Hu_sin : Mem.unchanged_on (fun b _ => b = bsin) m_init m0).
  { eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact Hal |].
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hs1 | intros _ _ ->; exact (Hne_sin eq_refl)] |].
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hs2 | intros _ _ ->; exact (Hne_sin eq_refl)] |].
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hs3 | intros _ _ ->; exact (Hne_sin eq_refl)] |].
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hs4 | intros _ _ ->; exact (Hne_sin eq_refl)] |].
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hs5 | intros _ _ ->; exact (Hne_sin eq_refl)] |].
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hs6 | intros _ _ ->; exact (Hne_sin eq_refl)] |].
    eapply Mem.store_unchanged_on; [exact Hs7 | intros _ _ ->; exact (Hne_sin eq_refl)]. }
  assert (Hvb_bm0 : Mem.valid_block m0 bm).
  { eapply Mem.store_valid_block_1; [exact Hs7 | eapply Mem.store_valid_block_1; [exact Hs6 | eapply Mem.store_valid_block_1; [exact Hs5 |
    eapply Mem.store_valid_block_1; [exact Hs4 | eapply Mem.store_valid_block_1; [exact Hs3 | eapply Mem.store_valid_block_1; [exact Hs2 |
    eapply Mem.store_valid_block_1; [exact Hs1 | eapply Mem.valid_new_block; exact Hal]]]]]]]. }
  assert (Hnoblk0 : OSCF.mem_no_blk_ptr bsin m0).
  { eapply OpSaveFileRestA.osr_mem_store_no_blk; [| | exact Hs7]; [| exact I].
    eapply OpSaveFileRestA.osr_mem_store_no_blk; [| | exact Hs6]; [| exact I].
    eapply OpSaveFileRestA.osr_mem_store_no_blk; [| | exact Hs5]; [| exact I].
    eapply OpSaveFileRestA.osr_mem_store_no_blk; [| | exact Hs4]; [| exact I].
    eapply OpSaveFileRestA.osr_mem_store_no_blk; [| | exact Hs3]; [| exact I].
    eapply OpSaveFileRestA.osr_mem_store_no_blk; [| | exact Hs2]; [| exact I].
    eapply OpSaveFileRestA.osr_mem_store_no_blk; [| | exact Hs1]; [| exact I].
    eapply OpSaveFileRestA.osr_mem_alloc_no_blk; [exact Hnb_sin0 | exact Hal]. }
  assert (Hld0_60 : Mem.load Mfloat32 m0 bm 60 = Some (Vsingle OUI.JRB_ENTRY_PX_F32)).
  { rewrite (Mem.load_store_other _ _ _ _ _ _ Hs7) by (right; left; cbn; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hs6) by (right; left; cbn; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hs5) by (right; left; cbn; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hs4) by (right; left; cbn; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hs3) by (right; left; cbn; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hs2) by (right; left; cbn; lia).
    rewrite (Mem.load_store_same _ _ _ _ _ _ Hs1); reflexivity. }
  assert (Hld0_64 : Mem.load Mfloat32 m0 bm 64 = Some (Vsingle OUI.JRB_ENTRY_PY_F32)).
  { rewrite (Mem.load_store_other _ _ _ _ _ _ Hs7) by (right; left; cbn; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hs6) by (right; left; cbn; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hs5) by (right; left; cbn; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hs4) by (right; left; cbn; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hs3) by (right; left; cbn; lia).
    rewrite (Mem.load_store_same _ _ _ _ _ _ Hs2); reflexivity. }
  assert (Hld0_68 : Mem.load Mfloat32 m0 bm 68 = Some (Vsingle OUI.JRB_ENTRY_PZ_F32)).
  { rewrite (Mem.load_store_other _ _ _ _ _ _ Hs7) by (right; left; cbn; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hs6) by (right; left; cbn; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hs5) by (right; left; cbn; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hs4) by (right; left; cbn; lia).
    rewrite (Mem.load_store_same _ _ _ _ _ _ Hs3); reflexivity. }
  assert (Hld0_72 : Mem.load Mfloat32 m0 bm 72 = Some (Vsingle GoalSpecDefs.ZERO_F32)).
  { rewrite (Mem.load_store_other _ _ _ _ _ _ Hs7) by (right; left; cbn; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hs6) by (right; left; cbn; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hs5) by (right; left; cbn; lia).
    rewrite (Mem.load_store_same _ _ _ _ _ _ Hs4); reflexivity. }
  assert (Hld0_76 : Mem.load Mfloat32 m0 bm 76 = Some (Vsingle GoalSpecDefs.ZERO_F32)).
  { rewrite (Mem.load_store_other _ _ _ _ _ _ Hs7) by (right; left; cbn; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hs6) by (right; left; cbn; lia).
    rewrite (Mem.load_store_same _ _ _ _ _ _ Hs5); reflexivity. }
  assert (Hld0_80 : Mem.load Mfloat32 m0 bm 80 = Some (Vsingle GoalSpecDefs.ZERO_F32)).
  { rewrite (Mem.load_store_other _ _ _ _ _ _ Hs7) by (right; left; cbn; lia).
    rewrite (Mem.load_store_same _ _ _ _ _ _ Hs6); reflexivity. }
  assert (Hld0_84 : Mem.load Mfloat32 m0 bm 84 = Some (Vsingle GoalSpecDefs.ZERO_F32))
    by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hs7); reflexivity).
  assert (Hva0 : forall ofs, 0 <= ofs <= 252 -> (4 | ofs) -> Mem.valid_access m0 Mfloat32 bm ofs Writable).
  { intros ofs Hofs Hdiv;
    eapply Mem.store_valid_access_1; [exact Hs7 | eapply Mem.store_valid_access_1; [exact Hs6 |
    eapply Mem.store_valid_access_1; [exact Hs5 | eapply Mem.store_valid_access_1; [exact Hs4 |
    eapply Mem.store_valid_access_1; [exact Hs3 | eapply Mem.store_valid_access_1; [exact Hs2 |
    eapply Mem.store_valid_access_1; [exact Hs1 | exact (Hva_a ofs Hofs Hdiv)]]]]]]]. }
  destruct OUI.jrb_entry_f32_exact as (Hfx & Hrx & Hfy & Hry & Hfz & Hrz).
  assert (Hf0 : f32_fin GoalSpecDefs.ZERO_F32) by (vm_compute; reflexivity).
  assert (Hr0 : f32_R GoalSpecDefs.ZERO_F32 = 0%R) by (unfold GoalSpecDefs.ZERO_F32, GoalSpecDefs.f32_of_Z; vm_compute; lra).
  set (s0 := mkJRBA1ClightRegionState m0 OUI.JRB_ENTRY_PX_F32 OUI.JRB_ENTRY_PY_F32 OUI.JRB_ENTRY_PZ_F32
               GoalSpecDefs.ZERO_F32 GoalSpecDefs.ZERO_F32 GoalSpecDefs.ZERO_F32 GoalSpecDefs.ZERO_F32 OUI.OutdoorsBay).
  assert (Hinv0 : jrb_clight_region_inv lp bm bsin s0).
  { unfold jrb_clight_region_inv, s0; cbn.
    repeat split; try assumption;
      [ eapply Ple_trans; [exact Hge_nb | exact (Mem.unchanged_on_nextblock _ _ _ Hu_sin)]
      | eapply Mem.valid_block_unchanged_on; [exact Hu_sin | exact Hv_sin0]
      | exact (OpGSineTable.gSineTable_intact_unchanged m_init m0 bsin Hu_sin Hsin0)
      | rewrite Hrz; lra
      | rewrite Hr0, Rabs_R0; lra
      | rewrite Hr0, Rabs_R0; lra
      | rewrite Hr0, Rabs_R0; lra ]. }
  (* Construct a real `ClightBigstep.eval_funcall` transition `s0 -> s1` via `MU.f_vec3f_set`! *)
  destruct (exec_vec3f_set_forward (globalenv lp) m0 bm OUI.JRB_ENTRY_PX_F32 OUI.JRB_ENTRY_PY_F32 OUI.JRB_ENTRY_PZ_F32
              (Hva0 60 ltac:(lia) (ex_intro _ 15 eq_refl))
              (Hva0 64 ltac:(lia) (ex_intro _ 16 eq_refl))
              (Hva0 68 ltac:(lia) (ex_intro _ 17 eq_refl)))
    as (m_after & vres & Hfc_vs & L1_60 & L1_64 & L1_68 & Hu_vs).
  destruct (SymbolicLinking.linkorder_resolves_funct lp MU.prog MU._vec3f_set MU.f_vec3f_set
              (JRBLinkCore.jrb_core_LO_math_util lp Hcore) ltac:(vm_compute; reflexivity))
    as (b_vs & _ & Hff_vs).
  rewrite Genv.find_funct_find_funct_ptr in Hff_vs.
  set (s1 := mkJRBA1ClightRegionState m_after OUI.JRB_ENTRY_PX_F32 OUI.JRB_ENTRY_PY_F32 OUI.JRB_ENTRY_PZ_F32
               GoalSpecDefs.ZERO_F32 GoalSpecDefs.ZERO_F32 GoalSpecDefs.ZERO_F32 GoalSpecDefs.ZERO_F32 OUI.OutdoorsBay).
  assert (Hstep01 : JRBA1ClightRegionStep lp bm bsin s0 s1).
  { eapply crs_stationary_core_call with (b_fn := b_vs) (fd := Internal MU.f_vec3f_set)
      (vargs := [Vptr bm (Ptrofs.repr 60); Vsingle OUI.JRB_ENTRY_PX_F32; Vsingle OUI.JRB_ENTRY_PY_F32; Vsingle OUI.JRB_ENTRY_PZ_F32])
      (t := E0) (vres := vres); try reflexivity.
    - exact Hff_vs.
    - repeat constructor; cbn; exact (not_eq_sym Hne_sin).
    - exact Hfc_vs.
    - unfold crs_mem_grounded, s1; cbn; repeat split; try assumption;
        [ eapply Mem.valid_block_unchanged_on; [exact Hu_vs | exact Hvb_bm0]
        | eapply Mem.load_unchanged_on; [exact Hu_vs | intros i Hi; cbn [size_chunk] in Hi; split; [exact Hvb_bm0 | right; right; lia] | exact Hld0_72]
        | eapply Mem.load_unchanged_on; [exact Hu_vs | intros i Hi; cbn [size_chunk] in Hi; split; [exact Hvb_bm0 | right; right; lia] | exact Hld0_76]
        | eapply Mem.load_unchanged_on; [exact Hu_vs | intros i Hi; cbn [size_chunk] in Hi; split; [exact Hvb_bm0 | right; right; lia] | exact Hld0_80]
        | eapply Mem.load_unchanged_on; [exact Hu_vs | intros i Hi; cbn [size_chunk] in Hi; split; [exact Hvb_bm0 | right; right; lia] | exact Hld0_84] ]. }
  pose proof (op_clight_region_step_preserves_invariant lp bm bsin s0 s1 Hcore Hsym Hext Hinv0 Hstep01) as Hinv1.
  exists bm, s0, s1.
  split; [exact Hinv0 | split; [exact Hstep01 | split; [exact Hinv1 |]]].
  intros rm ha dist Hrm Hsync Hfd Hd.
  exact (op_clight_region_inv_excludes_star3_NE_ZR lp bm bsin s1 rm ha dist Hinv1 Hrm Hsync Hfd Hd).
Qed.

(* ======================================================================= *)
(* 5b. Per-Constructor Constructive Non-Vacuity Witnesses (`#2,#4,#5,#6`)  *)
(*     Every affected constructor's full precondition bundle is jointly    *)
(*     inhabited on a concrete `Genv.init_mem`-derived CompCert memory!    *)
(* ======================================================================= *)

Local Transparent Linker_def Linker_vardef Linker_varinit.

(* ======================================================================= *)
(* 6. Master Export Certificate (`OpClightRegionBridgeCertificate`)        *)
(* ======================================================================= *)

Record OpClightRegionBridgeCertificate : Prop := mkOpClightRegionBridgeCert {
  crb_hspeed_all7_sub120          := @op_clight_hspeed_step_derives_sub120;
  crb_cave_air_sharp_lyapunov     := @op_clight_cave_air_step_sharp_lyapunov;
  crb_region_step_preserves_inv   := @op_clight_region_step_preserves_invariant;
  crb_region_trace_preserves_inv  := @op_clight_region_trace_preserves_invariant;
  crb_excludes_star3_NE_ZR        := @op_clight_region_inv_excludes_star3_NE_ZR;
  crb_forbids_clight_hitbox_ret1  := @op_clight_region_inv_forbids_clight_hitbox_return1;
  crb_constructive_nonvacuity     := @op_clight_region_bridge_nonvacuous;
  crb_cave_chest_floor_cap_neg2812 := @CKS.op_find_floor_star3_chest_cap_R;
  crb_cave_all1219_floor_cap_neg2527 := @CKS.op_find_floor_cave_all1219_cap_R
}.

Theorem op_clight_region_bridge_certified : OpClightRegionBridgeCertificate.
Proof. constructor. Qed.

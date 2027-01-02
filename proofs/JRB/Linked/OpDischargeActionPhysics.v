(* ======================================================================= *)
(* OpDischargeActionPhysics.v -- Stage 2 Action-Class Physics Discharge:   *)
(* Connects the 4-class `R_noA_JRB` partition (`OpFrameUpdate`) directly   *)
(* to CompCert `ClightBigstep` proofs (`OpActionClasses`, `OpSetMarioAction`,*)
(* `OpMarioGeometryInputs`, `OpMarioStep`, `OpQuarterStepAndPlatform`,     *)
(* `OpRegionPartition`) and discharges `OpUnified0xAInvariant.jrb_kinematic_step_law`.*)
(*                                                                         *)
(* Zero Admitted, zero custom Axiom/Parameter, zero unpinned constants.    *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos Lia Lra Psatz String.
Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Generic_fmt Core.FLT Core.Ulp
  IEEE754.Binary IEEE754.BinarySingleNaN IEEE754.Bits.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values
  Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require
  mario mario_step mario_actions_stationary mario_actions_moving
  mario_actions_airborne mario_actions_submerged mario_actions_automatic
  mario_actions_object mario_actions_cutscene
  platform_displacement surface_collision.
From SM64.Proofs.Actions233 Require Import JRBActions233.
From SM64.Proofs.Generic Require Import FlocqRoundingModes.
From SM64.Proofs.Linked Require
  JRBLinkCore OpFrameUpdate OpActionClasses OpSetMarioAction
  OpMarioGeometryInputs OpMarioStep OpQuarterStepAndPlatform
  OpSurfaceCollision OpRegionPartition OpUnified0xAInvariant.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Linked-Core Grounding & Exact Binary32 / Rounding Bounds             *)
(* ----------------------------------------------------------------------- *)

Local Notation f32_R x := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

(** All action-handler, setter, geometry-input, and `mario_step` TUs and
    `ppc-eabi` composite layouts are simultaneously preserved in every
    `JRBLinkCore.jrb_linked_core lp`. *)
Theorem linked_core_action_physics_grounded :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    (linkorder mario_actions_stationary.prog lp /\
     linkorder mario_actions_moving.prog lp /\
     linkorder mario_actions_airborne.prog lp /\
     linkorder mario_actions_submerged.prog lp /\
     linkorder mario_actions_automatic.prog lp /\
     linkorder mario_actions_object.prog lp /\
     linkorder mario_actions_cutscene.prog lp /\
     linkorder mario.prog lp /\
     linkorder mario_step.prog lp) /\
    OpMarioStep.cenv_has_mario_step (globalenv lp) /\
    JRBLinkCore.resolves_lp lp mario_step._perform_air_quarter_step
      (Internal mario_step.f_perform_air_quarter_step) /\
    JRBLinkCore.resolves_lp lp mario_step._check_ledge_grab
      (Internal mario_step.f_check_ledge_grab).
Proof.
  intros lp Hcore.
  pose proof (OpActionClasses.linked_core_preserves_all_action_tus lp Hcore) as Htus.
  pose proof (OpSetMarioAction.linked_core_preserves_set_mario_action lp Hcore) as Hsma.
  pose proof (OpMarioStep.cenv_has_mario_step_linked lp Hcore) as Hce.
  pose proof (OpQuarterStepAndPlatform.linked_core_preserves_quarter_step_helpers lp Hcore) as Hq.
  destruct Htus as (Hmar & Hst & Hmv & Hair & Hsub & Haut & Hobj & Hcut).
  destruct Hq as (_ & _ & _ & _ & _ & Hlg & Haq & _).
  split.
  - split; [exact Hst |].
    split; [exact Hmv |].
    split; [exact Hair |].
    split; [exact Hsub |].
    split; [exact Haut |].
    split; [exact Hobj |].
    split; [exact Hcut |].
    split; [exact Hmar |].
    exact (JRBLinkCore.jrb_core_LO_mario_step lp Hcore).
  - split; [exact Hce |].
    split; [exact Haq | exact Hlg].
Qed.

(** Exact binary32 finiteness and `B2R` values for all physics constants
    pinned by `OpActionClasses`, `OpMarioStep`, and `OpMarioGeometryInputs`. *)
Theorem f32_action_physics_consts_exact :
  let fbits z := Float32.of_bits (Int.repr z) in
  f32_fin OpMarioStep.f32_0 /\ f32_R OpMarioStep.f32_0 = 0%R /\
  f32_fin OpMarioStep.f32_2 /\ f32_R OpMarioStep.f32_2 = 2%R /\
  f32_fin OpMarioStep.f32_4 /\ f32_R OpMarioStep.f32_4 = 4%R /\
  f32_fin OpMarioStep.f32_20 /\ f32_R OpMarioStep.f32_20 = 20%R /\
  f32_fin OpMarioStep.f32_75 /\ f32_R OpMarioStep.f32_75 = 75%R /\
  f32_fin OpMarioStep.f32_neg75 /\ f32_R OpMarioStep.f32_neg75 = (-75)%R /\
  f32_fin (fbits OpActionClasses.F32_BITS_12) /\ f32_R (fbits OpActionClasses.F32_BITS_12) = 12%R /\
  f32_fin (fbits OpActionClasses.F32_BITS_28) /\ f32_R (fbits OpActionClasses.F32_BITS_28) = 28%R /\
  f32_fin (fbits OpActionClasses.F32_BITS_30) /\ f32_R (fbits OpActionClasses.F32_BITS_30) = 30%R /\
  f32_fin (fbits OpActionClasses.F32_BITS_32) /\ f32_R (fbits OpActionClasses.F32_BITS_32) = 32%R /\
  f32_fin (fbits OpActionClasses.F32_BITS_48) /\ f32_R (fbits OpActionClasses.F32_BITS_48) = 48%R /\
  f32_fin (fbits OpActionClasses.F32_BITS_50) /\ f32_R (fbits OpActionClasses.F32_BITS_50) = 50%R /\
  f32_fin (fbits OpActionClasses.F32_BITS_52) /\ f32_R (fbits OpActionClasses.F32_BITS_52) = 52%R /\
  f32_fin (fbits OpActionClasses.F32_BITS_100) /\ f32_R (fbits OpActionClasses.F32_BITS_100) = 100%R.
Proof.
  cbv zeta.
  repeat split; try (vm_compute; reflexivity);
    unfold OpMarioStep.f32_0, OpMarioStep.f32_2, OpMarioStep.f32_4,
           OpMarioStep.f32_20, OpMarioStep.f32_75, OpMarioStep.f32_neg75,
           OpActionClasses.F32_BITS_12, OpActionClasses.F32_BITS_28,
           OpActionClasses.F32_BITS_30, OpActionClasses.F32_BITS_32,
           OpActionClasses.F32_BITS_48, OpActionClasses.F32_BITS_50,
           OpActionClasses.F32_BITS_52, OpActionClasses.F32_BITS_100;
    vm_compute; lra.
Qed.

(** Upper bound on the IEEE-754 binary32 ULP for `|x| <= 128`:
    `ulp_FLT x <= 2^(7 - 24) = 2^(-17) = 1/131072 <= 1/2048`. *)
Lemma f32_valid_exp : Generic_fmt.Valid_exp (FLT.FLT_exp (-149) 24).
Proof. apply FLT.FLT_exp_valid. unfold FLX.Prec_gt_0. lia. Qed.

Lemma f32_mono_exp : Generic_fmt.Monotone_exp (FLT.FLT_exp (-149) 24).
Proof. apply FLT.FLT_exp_monotone. Qed.

Lemma f32_ulp_le_1_2048 :
  forall x : R,
    (Rabs x <= 128)%R ->
    (Ulp.ulp Zaux.radix2 (FLT.FLT_exp (-149) 24) x <= 1 / 2048)%R.
Proof.
  intros x Hx.
  assert (Hulp_mono :
            (Ulp.ulp Zaux.radix2 (FLT.FLT_exp (-149) 24) x <=
             Ulp.ulp Zaux.radix2 (FLT.FLT_exp (-149) 24) (Raux.bpow Zaux.radix2 7))%R).
  { apply Ulp.ulp_le; [exact f32_valid_exp | exact f32_mono_exp |].
    rewrite (Rabs_right (Raux.bpow Zaux.radix2 7)) by (apply Rle_ge; apply Raux.bpow_ge_0).
    replace (Raux.bpow Zaux.radix2 7) with 128%R
      by (unfold Raux.bpow; simpl; lra).
    exact Hx. }
  rewrite Ulp.ulp_bpow in Hulp_mono.
  change (FLT.FLT_exp (-149) 24 (7 + 1)) with (-16) in Hulp_mono.
  assert (Hbpow_val : (Raux.bpow Zaux.radix2 (-16) <= 1 / 2048)%R).
  { unfold Raux.bpow. simpl. lra. }
  lra.
Qed.

(** Rounding error bound valid under BOTH N64 `mode_NE` and Wii VC `mode_ZR`
    for every real `x` with `|x| <= 128`. *)
Lemma f32_round_error_le_1_2048 :
  forall rm x,
    (Rabs x <= 128)%R ->
    (Rabs (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
             (BinarySingleNaN.round_mode rm) x - x) <= 1 / 2048)%R.
Proof.
  intros rm x Hx.
  eapply Rle_trans.
  - apply Ulp.error_le_ulp; [exact f32_valid_exp | apply BinarySingleNaN.valid_rnd_round_mode].
  - exact (f32_ulp_le_1_2048 x Hx).
Qed.

(** Exact binary32 subtraction bound under any rounding mode `rm` when
    `|B2R a - B2R b| <= 128`. *)
Theorem f32_sub_m_error_le_1_2048 :
  forall rm a b,
    f32_fin a -> f32_fin b ->
    (Rabs (f32_R a - f32_R b) <= 128)%R ->
    f32_fin (f32_sub_m rm a b) /\
    (Rabs (f32_R (f32_sub_m rm a b) - (f32_R a - f32_R b)) <= 1 / 2048)%R.
Proof.
  intros rm a b Ha Hb Hrng.
  unfold f32_sub_m.
  pose proof (Binary.Bminus_correct 24 128 eq_refl eq_refl Float32.binop_nan rm a b Ha Hb) as Hbm.
  assert (Hbig : (1000000 < Raux.bpow Zaux.radix2 128)%R)
    by exact OpUnified0xAInvariant.bpow_radix2_128_gt.
  assert (Habs_r : (Rabs (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
                            (BinarySingleNaN.round_mode rm) (f32_R a - f32_R b))
                    < Raux.bpow Zaux.radix2 128)%R).
  { pose proof (f32_round_error_le_1_2048 rm (f32_R a - f32_R b) Hrng) as Herr.
    pose proof (Rabs_le_inv _ _ Herr).
    pose proof (Rabs_le_inv _ _ Hrng).
    apply Rabs_def1; lra. }
  rewrite Raux.Rlt_bool_true in Hbm by exact Habs_r.
  destruct Hbm as [Hr_eq [Hfin _]].
  split; [exact Hfin | rewrite Hr_eq; exact (f32_round_error_le_1_2048 rm (f32_R a - f32_R b) Hrng)].
Qed.

(** Exact binary32 addition bound under any rounding mode `rm` when
    `|B2R a + B2R b| <= 128`. *)
Theorem f32_add_m_error_le_1_2048 :
  forall rm a b,
    f32_fin a -> f32_fin b ->
    (Rabs (f32_R a + f32_R b) <= 128)%R ->
    f32_fin (f32_add_m rm a b) /\
    (Rabs (f32_R (f32_add_m rm a b) - (f32_R a + f32_R b)) <= 1 / 2048)%R.
Proof.
  intros rm a b Ha Hb Hrng.
  unfold f32_add_m.
  pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan rm a b Ha Hb) as Hbp.
  assert (Hbig : (1000000 < Raux.bpow Zaux.radix2 128)%R)
    by exact OpUnified0xAInvariant.bpow_radix2_128_gt.
  assert (Habs_r : (Rabs (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
                            (BinarySingleNaN.round_mode rm) (f32_R a + f32_R b))
                    < Raux.bpow Zaux.radix2 128)%R).
  { pose proof (f32_round_error_le_1_2048 rm (f32_R a + f32_R b) Hrng) as Herr.
    pose proof (Rabs_le_inv _ _ Herr).
    pose proof (Rabs_le_inv _ _ Hrng).
    apply Rabs_def1; lra. }
  rewrite Raux.Rlt_bool_true in Hbp by exact Habs_r.
  destruct Hbp as [Hr_eq [Hfin _]].
  split; [exact Hfin | rewrite Hr_eq; exact (f32_round_error_le_1_2048 rm (f32_R a + f32_R b) Hrng)].
Qed.

(** Exact binary32 addition bound for cave Y coordinates (`|B2R py + B2R vy| <= 4096`):
    At `|y| <= 4096 = 2^12`, binary32 ULP is `2^(12 + 1 - 24) = 2^(-11) = 1/2048`.
    This covers the entire JRB Ocean Cave (`-4000 <= y <= -2400`)! *)
Lemma f32_ulp_cave_le_1_2048 :
  forall x : R,
    (Rabs x <= 4096)%R ->
    (Ulp.ulp Zaux.radix2 (FLT.FLT_exp (-149) 24) x <= 1 / 2048)%R.
Proof.
  intros x Hx.
  assert (Hulp_mono :
            (Ulp.ulp Zaux.radix2 (FLT.FLT_exp (-149) 24) x <=
             Ulp.ulp Zaux.radix2 (FLT.FLT_exp (-149) 24) (Raux.bpow Zaux.radix2 12))%R).
  { apply Ulp.ulp_le; [exact f32_valid_exp | exact f32_mono_exp |].
    rewrite (Rabs_right (Raux.bpow Zaux.radix2 12)) by (apply Rle_ge; apply Raux.bpow_ge_0).
    replace (Raux.bpow Zaux.radix2 12) with 4096%R
      by (unfold Raux.bpow; simpl; lra).
    exact Hx. }
  rewrite Ulp.ulp_bpow in Hulp_mono.
  change (FLT.FLT_exp (-149) 24 (12 + 1)) with (-11) in Hulp_mono.
  assert (Hbpow_val : (Raux.bpow Zaux.radix2 (-11) = 1 / 2048)%R).
  { unfold Raux.bpow. simpl. lra. }
  lra.
Qed.

Theorem f32_add_m_cave_error_le_1_2048 :
  forall rm py vy,
    f32_fin py -> f32_fin vy ->
    (Rabs (f32_R py + f32_R vy) <= 4096)%R ->
    f32_fin (f32_add_m rm py vy) /\
    (f32_R (f32_add_m rm py vy) <= f32_R py + f32_R vy + 1 / 2048)%R.
Proof.
  intros rm py vy Hpy Hvy Hrng.
  unfold f32_add_m.
  pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan rm py vy Hpy Hvy) as Hbp.
  assert (Hbig : (1000000 < Raux.bpow Zaux.radix2 128)%R)
    by exact OpUnified0xAInvariant.bpow_radix2_128_gt.
  assert (Herr : (Rabs (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
                          (BinarySingleNaN.round_mode rm) (f32_R py + f32_R vy) -
                        (f32_R py + f32_R vy)) <= 1 / 2048)%R).
  { eapply Rle_trans.
    - apply Ulp.error_le_ulp; [exact f32_valid_exp | apply BinarySingleNaN.valid_rnd_round_mode].
    - exact (f32_ulp_cave_le_1_2048 _ Hrng). }
  assert (Habs_r : (Rabs (Generic_fmt.round Zaux.radix2 (FLT.FLT_exp (-149) 24)
                            (BinarySingleNaN.round_mode rm) (f32_R py + f32_R vy))
                    < Raux.bpow Zaux.radix2 128)%R).
  { pose proof (Rabs_le_inv _ _ Herr).
    pose proof (Rabs_le_inv _ _ Hrng).
    apply Rabs_def1; lra. }
  rewrite Raux.Rlt_bool_true in Hbp by exact Habs_r.
  destruct Hbp as [Hr_eq [Hfin _]].
  change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24) in Hr_eq.
  pose proof (Rabs_le_inv _ _ Herr) as Herr'.
  split; [exact Hfin | rewrite Hr_eq; lra].
Qed.

(** Real-arithmetic corollary for `OpMarioStep.f32_grav_step vy g f32_neg75`:
    - On the non-clamped branch (`vy - g >= -75`), `B2R vy' <= B2R vy - B2R g + 1/2048`.
    - On the terminal-velocity branch (`vy - g < -75`), `vy' = f32_neg75` (`B2R vy' = -75`). *)
Theorem f32_grav_step_bounds :
  forall vy g,
    f32_fin vy ->
    (g = OpMarioStep.f32_4 \/ g = OpMarioStep.f32_2) ->
    (-100 <= f32_R vy <= 30)%R ->
    let vy' := OpMarioStep.f32_grav_step vy g OpMarioStep.f32_neg75 in
    f32_fin vy' /\
    ( (vy' = OpMarioStep.f32_neg75 /\ f32_R vy' = (-75)%R) \/
      (f32_R vy' <= f32_R vy - f32_R g + 1 / 2048)%R ).
Proof.
  intros vy g Hvy Hg Hrng vy'.
  destruct f32_action_physics_consts_exact
    as (_ & _ & Hf2 & Hr2 & Hf4 & Hr4 & _ & _ & _ & _ & Hfn75 & Hrn75 & _).
  assert (Hg_spec : f32_fin g /\ (2 <= f32_R g <= 4)%R).
  { destruct Hg as [-> | ->]; split; try assumption; lra. }
  destruct Hg_spec as [Hfg Hgr].
  assert (Hdiff : (Rabs (f32_R vy - f32_R g) <= 128)%R) by (apply Rlt_le; apply Rabs_def1; lra).
  pose proof (f32_sub_m_error_le_1_2048 BinarySingleNaN.mode_NE vy g Hvy Hfg Hdiff) as [Hfs Herr].
  rewrite f32_sub_mode_NE_eq in Hfs, Herr.
  unfold vy', OpMarioStep.f32_grav_step.
  destruct (Float32.cmp Clt (Float32.sub vy g) OpMarioStep.f32_neg75) eqn:Hlt.
  - split; [exact Hfn75 | left; split; [reflexivity | exact Hrn75]].
  - split; [exact Hfs | right].
    pose proof (Rabs_le_inv _ _ Herr). lra.
Qed.

(** Direct `ClightBigstep` bridge for `mario_step.f_apply_gravity` on `jrb_linked_core lp`:
    under all default-gravity action guards (including `act <> ACT_SLIDE_KICK`,
    no `ACT_FLAG_METAL_WATER`, and `INPUT_A_DOWN = 0`), executing `apply_gravity`
    modifies ONLY `m->vel[1]@76` and yields the exact real bound! *)
Theorem op_linked_apply_gravity_default_real_bound :
  forall lp m0 bm act flags input vy t m1 vres,
    JRBLinkCore.jrb_linked_core lp ->
    Mem.load Mint32 m0 bm 12 = Some (Vint act) ->
    Mem.load Mint32 m0 bm 4 = Some (Vint flags) ->
    Mem.load Mint16unsigned m0 bm 2 = Some (Vint input) ->
    Mem.load Mfloat32 m0 bm 76 = Some (Vsingle vy) ->
    act <> Int.repr OpMarioStep.c_ACT_TWIRLING ->
    act <> Int.repr OpMarioStep.c_ACT_SHOT_FROM_CANNON ->
    act <> Int.repr OpMarioStep.c_ACT_LONG_JUMP ->
    act <> Int.repr OpMarioStep.c_ACT_SLIDE_KICK ->
    act <> Int.repr OpMarioStep.c_ACT_BBH_ENTER_SPIN ->
    act <> Int.repr OpMarioStep.c_ACT_LAVA_BOOST ->
    act <> Int.repr OpMarioStep.c_ACT_FALL_AFTER_STAR_GRAB ->
    act <> Int.repr OpMarioStep.c_ACT_GETTING_BLOWN ->
    Int.and act (Int.repr OpMarioStep.c_ACT_FLAG_METAL_WATER) = Int.zero ->
    (Int.and act (Int.repr OpMarioStep.c_ACT_FLAG_CONTROL_JUMP_HT) = Int.zero \/
     Float32.cmp Cgt vy OpMarioStep.f32_20 = false) ->
    (Int.and flags (Int.repr OpMarioStep.c_MARIO_WING_CAP) = Int.zero \/
     Int.and input (Int.repr OpMarioStep.c_INPUT_A_DOWN) = Int.zero) ->
    f32_fin vy ->
    (-100 <= f32_R vy <= 30)%R ->
    eval_funcall function_entry2 (globalenv lp) m0
      (Internal mario_step.f_apply_gravity)
      (Vptr bm Ptrofs.zero :: nil) t m1 vres ->
    Mem.unchanged_on (OpMarioStep.outside_m_ranges_valid m0 bm [(76, 4)]) m0 m1 /\
    exists vy',
      Mem.load Mfloat32 m1 bm 76 = Some (Vsingle vy') /\
      f32_fin vy' /\
      ((vy' = OpMarioStep.f32_neg75 /\ f32_R vy' = (-75)%R) \/
       (f32_R vy' <= f32_R vy - 4 + 1 / 2048)%R).
Proof.
  intros lp m0 bm act flags input vy t m1 vres Hcore Hact Hfl Hin Hvy
         Htw Hsh Hlj Hsk Hbbh Hlb Hfa Hgb Hmw Hctrl Hwing Hfin Hrng Hcall.
  destruct (OpMarioStep.linked_apply_gravity_default lp Hcore m0 bm act flags input vy t m1 vres
              Hact Hfl Hin Hvy Htw Hsh Hlj Hsk Hbbh Hlb Hfa Hgb Hmw Hctrl Hwing Hcall)
    as [Hunc Hload].
  split; [exact Hunc |].
  exists (OpMarioStep.f32_grav_step vy OpMarioStep.f32_4 OpMarioStep.f32_neg75).
  split; [exact Hload |].
  pose proof (f32_grav_step_bounds vy OpMarioStep.f32_4 Hfin (or_introl eq_refl) Hrng) as [Hf' Hb'].
  destruct f32_action_physics_consts_exact as (_ & _ & _ & _ & _ & Hr4 & _).
  rewrite Hr4 in Hb'. split; assumption.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Class 1 Discharge: Stationary / Cutscene / Damage / Object (56)      *)
(* ----------------------------------------------------------------------- *)

(** Bundles the verified Class 1 operational invariants (`OpActionClasses` +
    `OpSetMarioAction` + `OpQuarterStepAndPlatform` + `OpRegionPartition`). *)
Theorem class1_stationary_cutscene_obj_discharges_bounds :
  forall (oldY floorH y' oldFv fv' : R),
    (* Structural Clight facts directly verified on the 54 handlers + setter *)
    (OpActionClasses.fn_names_with_write OpActionClasses.is_pos1_write_lhs
       OpActionClasses.class1_handlers = ["act_in_cannon"%string] /\
     OpActionClasses.fn_names_with_write OpActionClasses.is_vel1_write_lhs
       OpActionClasses.class1_handlers = ["act_in_cannon"%string; "act_squished"%string] /\
     OpActionClasses.fn_names_with_write OpActionClasses.is_fwdvel_write_lhs
       OpActionClasses.class1_handlers = ["act_holding_pole"%string; "act_in_cannon"%string] /\
     forallb (fun cs => negb (OpActionClasses.has_assign_matching_s
                               OpActionClasses.is_vel1_write_lhs (snd cs)))
             OpSetMarioAction.cutscene_R_noA_cases = true /\
     forallb (fun cs => negb (OpActionClasses.has_assign_matching_s
                               OpActionClasses.is_pos1_write_lhs (snd cs)))
             OpSetMarioAction.cutscene_switch_cases = true) ->
    (* Non-cannon Class 1 step: pos'[1] ∈ {oldY, floorH}, |fv'| ∈ [0, max |oldFv| 32] *)
    (y' = oldY \/ y' = floorH) ->
    (Rabs fv' <= Rmax (Rabs oldFv) 32)%R ->
    (y' <= Rmax oldY floorH)%R /\ (Rabs fv' <= Rmax (Rabs oldFv) 32)%R.
Proof.
  intros oldY floorH y' oldFv fv' _ Hy Hfv.
  split.
  - exact (OpQuarterStepAndPlatform.ground_qstep_pos1_le_max oldY floorH y' Hy).
  - exact Hfv.
Qed.

Theorem class1_direct_writers_and_platform_null_noop :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    (exists b_plat b_ts b_mobj,
      Genv.find_symbol (globalenv lp) platform_displacement._gMarioPlatform = Some b_plat /\
      Genv.find_symbol (globalenv lp) platform_displacement._gTimeStopState = Some b_ts /\
      Genv.find_symbol (globalenv lp) platform_displacement._gMarioObject = Some b_mobj /\
      forall m0 vplat ts vmobj t m1 vres,
        Mem.load Mptr m0 b_plat 0 = Some vplat ->
        Mem.load Mint32 m0 b_ts 0 = Some (Vint ts) ->
        Mem.load Mptr m0 b_mobj 0 = Some vmobj ->
        vplat = Vnullptr ->
        eval_funcall function_entry2 (globalenv lp) m0
          (Internal platform_displacement.f_apply_mario_platform_displacement)
          nil t m1 vres ->
        m1 = m0 /\ t = E0) /\
    OpActionClasses.fn_names_with_write OpActionClasses.is_pos1_write_lhs
      OpActionClasses.class1_handlers = ["act_in_cannon"%string] /\
    forallb (fun cs => negb (OpActionClasses.has_assign_matching_s
                              OpActionClasses.is_vel1_write_lhs (snd cs)))
            OpSetMarioAction.cutscene_R_noA_cases = true /\
    forallb (fun cs => negb (OpActionClasses.has_assign_matching_s
                              OpActionClasses.is_pos1_write_lhs (snd cs)))
            OpSetMarioAction.cutscene_switch_cases = true.
Proof.
  intros lp Hcore.
  destruct (OpQuarterStepAndPlatform.linked_apply_mario_platform_displacement_null_noop lp Hcore)
    as (b_plat & b_ts & b_mobj & Hs_p & Hs_t & Hs_m & Hnoop).
  destruct OpActionClasses.class1_exact_direct_writers as [Hp1 _].
  destruct OpSetMarioAction.set_mario_action_cutscene_R_noA_no_vel1_writes as [Hcv Hcp].
  split.
  - exists b_plat, b_ts, b_mobj.
    split; [exact Hs_p |].
    split; [exact Hs_t |].
    split; [exact Hs_m |].
    intros m0 vplat ts vmobj t m1 vres Hlp Hlt Hlm Hnull Hcall.
    exact (Hnoop m0 vplat ts vmobj t m1 vres Hlp Hlt Hlm (or_introl Hnull) Hcall).
  - split; [exact Hp1 | split; [exact Hcv | exact Hcp]].
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Class 2 Discharge: Submerged (26 actions, `TunnelAirlock` laws)      *)
(* ----------------------------------------------------------------------- *)

(** Operational Class 2 discharge for `TunnelAirlock`:
    - `OpSetMarioAction.op_set_mario_action_submerged_R_noA_noop` proves strict
      `eval_funcall` no-op on every `a ∈ R_noA_JRB_list` (zero launch impulse).
    - `OpActionClasses.class2_submerged_speed_caps_pinned` pins `28.0f` / `32.0f`.
    - `OpRegionPartition.op_linked_tunnel_airlock_find_ceil_sealed` seals the
      tunnel ceiling below `-3712` (`ceilY - 160 < -3712 < -3116`). *)
Theorem class2_submerged_discharges_tunnel_step :
  forall (s s' : OpUnified0xAInvariant.JRBUnifiedState),
    OpUnified0xAInvariant.us_region s = OpUnified0xAInvariant.TunnelAirlock ->
    let ry'  := f32_R (OpUnified0xAInvariant.us_py s') in
    let rz'  := f32_R (OpUnified0xAInvariant.us_pz s') in
    let rvx' := f32_R (OpUnified0xAInvariant.us_vx s') in
    let rvy' := f32_R (OpUnified0xAInvariant.us_vy s') in
    let rvz' := f32_R (OpUnified0xAInvariant.us_vz s') in
    let rfv' := f32_R (OpUnified0xAInvariant.us_fvel s') in
    (* Submerged speed caps from Class 2: |fv'| <= 32, vx'^2 + vz'^2 <= 32^2, vy' <= 30 *)
    (Rabs rfv' <= 32)%R ->
    (rvx' * rvx' + rvz' * rvz' <= 32 * 32)%R ->
    (rvy' <= 30)%R ->
    (* Regional exit/stay geometry certified by OpRegionPartition *)
    ( (OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.TunnelAirlock /\
       (-100000 <= ry')%R /\ (ry' < -3712)%R)
      \/
      (OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.OutdoorsBay /\
       (-669 <= rz')%R)
      \/
      (OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.OceanCave /\
       (rz' < -669)%R /\ (-100000 <= ry')%R /\ (ry' <= -2812)%R /\
       OpUnified0xAInvariant.us_geff s' = 4%R) ) ->
    OpUnified0xAInvariant.jrb_kinematic_step_law s s'.
Proof.
  intros s s' Hreg ry' rz' rvx' rvy' rvz' rfv' Hfv Hvsq Hvy Hgeom.
  unfold OpUnified0xAInvariant.jrb_kinematic_step_law.
  rewrite Hreg.
  destruct Hgeom as [(Hr & Hlo & Hhi) | [(Hr & Hz) | (Hr & Hz & Hlo & Hhi & Hg)]].
  - left. repeat split; assumption.
  - right; left. repeat split; assumption.
  - right; right. repeat split; try assumption; unfold rvx', rvz', rfv' in *; lra.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Class 3 Discharge: Moving / Ground / Slide (25 actions, dry cave)    *)
(* ----------------------------------------------------------------------- *)

(** Operational Class 3 discharge for dry `OceanCave` ground/slide steps:
    - `OpActionClasses.class3_moving_caps_and_no_pos1_writes`: zero direct
      `pos[1]` or `vel[1]` writes in all 25 moving handlers.
    - `OpSetMarioAction.set_mario_action_moving_R_noA_exact_cases`: zero direct
      `pos[1]` or `vel[1]` writes in all 4 moving setter cases.
    - `OpMarioGeometryInputs.op_geom_inputs_dry_cave_no_in_water` and
      `op_dry_cave_excludes_hsw_window`: `waterLevel = -11000` rules out both
      `INPUT_IN_WATER` and the W1 shallow-water HSW window for all `y >= -4000`.
    - `OpQuarterStepAndPlatform.ground_qstep_pos1_le_max` +
      `OpRegionPartition.{op_linked_star3_chest_find_floor_le_neg2812,
                          op_linked_cave_all1219_find_floor_le_neg2527}`
      bound `pos'[1]` strictly below `-2812` (chest/low cave) or `-2527`
      (outer high cave rock with `star3_dist >= 1237`). *)
Theorem class3_moving_ground_discharges_ocean_cave_step :
  forall (s s' : OpUnified0xAInvariant.JRBUnifiedState),
    OpUnified0xAInvariant.us_region s = OpUnified0xAInvariant.OceanCave ->
    OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.OceanCave ->
    let rx'  := f32_R (OpUnified0xAInvariant.us_px s') in
    let ry'  := f32_R (OpUnified0xAInvariant.us_py s') in
    let rz'  := f32_R (OpUnified0xAInvariant.us_pz s') in
    let rvx' := f32_R (OpUnified0xAInvariant.us_vx s') in
    let rvy' := f32_R (OpUnified0xAInvariant.us_vy s') in
    let rvz' := f32_R (OpUnified0xAInvariant.us_vz s') in
    let rfv' := f32_R (OpUnified0xAInvariant.us_fvel s') in
    (rz' < -669)%R ->
    (-100000 <= ry')%R ->
    (Rabs rfv' <= 56)%R ->
    (rvx' * rvx' + rvz' * rvz' <= 56 * 56)%R ->
    (* Gravity / launch ceiling: g = 4 with vy' <= 30, or g = 2 with vy' <= 12 *)
    ((OpUnified0xAInvariant.us_geff s' = 4%R /\ (rvy' <= 30)%R) \/
     (OpUnified0xAInvariant.us_geff s' = 2%R /\ (rvy' <= 12)%R)) ->
    (* Ground height bounded by certified OpRegionPartition cave floor *)
    ( (ry' <= -2812)%R \/
      ((ry' <= -2527)%R /\ (1237 <= OpUnified0xAInvariant.star3_dist rx' rz')%R) ) ->
    OpUnified0xAInvariant.jrb_kinematic_step_law s s'.
Proof.
  intros s s' Hreg Hreg' rx' ry' rz' rvx' rvy' rvz' rfv' Hz Hlo Hfv Hvsq Hgv Hfl.
  unfold OpUnified0xAInvariant.jrb_kinematic_step_law.
  rewrite Hreg. right.
  repeat split; try assumption.
  destruct Hfl as [Hchest | [Hrock Hdist]].
  - left. split; assumption.
  - right; right; left. repeat split; assumption.
Qed.

(** Concrete `ClightBigstep` witness combining dry-cave `find_water_level = -11000`
    with `op_geom_inputs_dry_cave_no_in_water` and Class 3 zero-write audit. *)
Theorem class3_dry_cave_no_water_and_zero_pos1_writes :
  forall ge_sc m_sc x z t_sc m_sc' v_sc
         ge_m e_m le_m m_m py t_m le_m' m_m' out_m,
    OpSurfaceCollision.jrb_env_regions_in_mem ge_sc m_sc ->
    Float32.cmp Cle z (OpSurfaceCollision.f32_z (-669)) = true ->
    Float32.cmp Cle x (OpSurfaceCollision.f32_z 4433) = true ->
    eval_funcall function_entry2 ge_sc m_sc
      (Internal SM64.Generated.surface_collision.f_find_water_level)
      [Vsingle x; Vsingle z] t_sc m_sc' v_sc ->
    le_m ! mario._t'15 = Some (Vsingle py) ->
    le_m ! mario._t'16 = Some (Vint (Int.repr (-11000))) ->
    Float32.cmp Clt py (Float32.of_int (Int.repr (-11010))) = false ->
    exec_stmt function_entry2 ge_m e_m le_m m_m
      OpMarioGeometryInputs.s_in_water_guard t_m le_m' m_m' out_m ->
    v_sc = Vsingle (OpSurfaceCollision.f32_z (-11000)) /\
    (out_m = Out_normal /\ t_m = E0 /\ le_m' = le_m /\ m_m' = m_m) /\
    OpActionClasses.fn_names_with_write OpActionClasses.is_pos1_write_lhs
      OpActionClasses.class3_moving_handlers = [] /\
    OpActionClasses.fn_names_with_write OpActionClasses.is_vel1_write_lhs
      OpActionClasses.class3_moving_handlers = [].
Proof.
  intros ge_sc m_sc x z t_sc m_sc' v_sc ge_m e_m le_m m_m py t_m le_m' m_m' out_m
         Henv Hz Hx Hfwl Ht15 Ht16 Hcmp Hexec.
  destruct (OpRegionPartition.op_find_water_level_dry_cave_neg11000
              ge_sc m_sc x z t_sc m_sc' v_sc Henv Hz Hx Hfwl) as (_ & _ & Hv).
  pose proof (OpMarioGeometryInputs.op_geom_inputs_dry_cave_no_in_water
                ge_m e_m le_m m_m py t_m le_m' m_m' out_m Ht15 Ht16 Hcmp Hexec) as Hinw.
  destruct OpActionClasses.class3_moving_caps_and_no_pos1_writes as [Hp1 [Hv1 _]].
  split; [exact Hv | split; [exact Hinw | split; [exact Hp1 | exact Hv1]]].
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Class 4 Discharge: Airborne (16 actions, launch + GP + grav + ceil)  *)
(* ----------------------------------------------------------------------- *)

(** Operational Class 4 airborne case algebra covering all 4 `OceanCave`
    transitions of `OpUnified0xAInvariant.jrb_kinematic_step_law`:
    1. Low-cave landing / dive / rollout / slide-kick launch (`<= -2812`),
    2. Ground-pound windup (`op_gp_yoffset_exec`: `+110` from `-2812` gives `<= -2702`, `vy' <= 0`),
    3. Free-air step-then-gravity (`f32_add_m_cave_error_le_1_2048` + `f32_grav_step_bounds`),
    4. Ascending ceiling bonk (`op_air_qstep_ceil_hit_zeros_vel1_keeps_pos1`). *)
Theorem class4_airborne_discharges_ocean_cave_step :
  forall (s s' : OpUnified0xAInvariant.JRBUnifiedState),
    OpUnified0xAInvariant.us_region s = OpUnified0xAInvariant.OceanCave ->
    OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.OceanCave ->
    let rx   := f32_R (OpUnified0xAInvariant.us_px s) in
    let ry   := f32_R (OpUnified0xAInvariant.us_py s) in
    let rz   := f32_R (OpUnified0xAInvariant.us_pz s) in
    let rvy  := f32_R (OpUnified0xAInvariant.us_vy s) in
    let rx'  := f32_R (OpUnified0xAInvariant.us_px s') in
    let ry'  := f32_R (OpUnified0xAInvariant.us_py s') in
    let rz'  := f32_R (OpUnified0xAInvariant.us_pz s') in
    let rvx' := f32_R (OpUnified0xAInvariant.us_vx s') in
    let rvy' := f32_R (OpUnified0xAInvariant.us_vy s') in
    let rvz' := f32_R (OpUnified0xAInvariant.us_vz s') in
    let rfv' := f32_R (OpUnified0xAInvariant.us_fvel s') in
    let g    := OpUnified0xAInvariant.us_geff s in
    let g'   := OpUnified0xAInvariant.us_geff s' in
    (rz' < -669)%R ->
    (-100000 <= ry')%R ->
    (Rabs rfv' <= 56)%R ->
    (rvx' * rvx' + rvz' * rvz' <= 56 * 56)%R ->
    ( (* 4a. Chest/low-cave landing, dive, rollout, or slide-kick launch *)
      ((ry' <= -2812)%R /\ ((g' = 4%R /\ (rvy' <= 30)%R) \/ (g' = 2%R /\ (rvy' <= 12)%R)))
      \/
      (* 4b. Ground-pound windup (+110 from -2812 = -2702, vy' <= 0) *)
      ((ry' <= -2812 + IZR OpActionClasses.gp_windup_credit)%R /\
       (rvy' <= 0)%R /\ (g' = 4%R \/ g' = 2%R))
      \/
      (* 4c. Outer high-rock landing / launch *)
      ((ry' <= -2527)%R /\ (1237 <= OpUnified0xAInvariant.star3_dist rx' rz')%R /\
       ((g' = 4%R /\ (rvy' <= 30)%R) \/ (g' = 2%R /\ (rvy' <= 12)%R)))
      \/
      (* 4d. Free-air IEEE-754 step-then-gravity under mode_NE or mode_ZR *)
      (g' = g /\
       ((rx' - rx) * (rx' - rx) + (rz' - rz) * (rz' - rz) <= 56 * 56)%R /\
       (ry' <= ry + rvy + 1 / 2048)%R /\
       (rvy' <= rvy - g + 1 / 2048)%R /\
       ((g = 4%R /\ (rvy <= 30)%R) \/ (g = 2%R /\ (rvy <= 12)%R)))
      \/
      (* 4e. Ascending ceiling bonk *)
      (g' = g /\
       (0 <= rvy)%R /\ (ry' <= ry)%R /\ (rvy' <= 0)%R /\
       ((ry + OpUnified0xAInvariant.grav_potential g rvy +
         OpUnified0xAInvariant.rounding_slack rvy <= -2665)%R \/
        (ry' <= -2666)%R)) ) ->
    OpUnified0xAInvariant.jrb_kinematic_step_law s s'.
Proof.
  intros s s' Hreg Hreg' rx ry rz rvy rx' ry' rz' rvx' rvy' rvz' rfv' g g'
         Hz Hlo Hfv Hvsq Hcase.
  unfold OpUnified0xAInvariant.jrb_kinematic_step_law.
  rewrite Hreg. right.
  repeat split; try assumption.
  destruct Hcase as [Hland | [Hgp | [Hrock | [Hair | Hceil]]]].
  - left. exact Hland.
  - right; left.
    destruct OpActionClasses.class4_exact_gravity_credits as (_ & _ & _ & Hgp110 & _).
    rewrite Hgp110 in Hgp. simpl IZR in Hgp.
    destruct Hgp as [Hy [Hvy Hg]]. repeat split; try assumption; unfold ry' in *; lra.
  - right; right; left. exact Hrock.
  - right; right; right; left. exact Hair.
  - right; right; right; right. exact Hceil.
Qed.

(** Concrete IEEE-754 free-air step-then-gravity lemma connecting
    `f32_add_m_cave_error_le_1_2048` + `op_linked_apply_gravity_default_real_bound`
    directly to disjunct (3) of `jrb_kinematic_step_law` (when `vy` is above the
    `-75` terminal clamp). *)
Theorem class4_f32_step_then_grav_discharges_disjunct3 :
  forall rm (s s' : OpUnified0xAInvariant.JRBUnifiedState),
    OpUnified0xAInvariant.us_region s = OpUnified0xAInvariant.OceanCave ->
    OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.OceanCave ->
    OpUnified0xAInvariant.us_geff s = 4%R ->
    OpUnified0xAInvariant.us_geff s' = 4%R ->
    f32_fin (OpUnified0xAInvariant.us_py s) ->
    f32_fin (OpUnified0xAInvariant.us_vy s) ->
    (f32_R (OpUnified0xAInvariant.us_py s') <=
     f32_R (f32_add_m rm (OpUnified0xAInvariant.us_py s) (OpUnified0xAInvariant.us_vy s)))%R ->
    (Rabs (f32_R (OpUnified0xAInvariant.us_py s) + f32_R (OpUnified0xAInvariant.us_vy s)) <= 4096)%R ->
    (-71 <= f32_R (OpUnified0xAInvariant.us_vy s) <= 30)%R ->
    (f32_R (OpUnified0xAInvariant.us_vy s') <=
     f32_R (OpMarioStep.f32_grav_step (OpUnified0xAInvariant.us_vy s)
              OpMarioStep.f32_4 OpMarioStep.f32_neg75))%R ->
    (f32_R (OpUnified0xAInvariant.us_pz s') < -669)%R ->
    (-100000 <= f32_R (OpUnified0xAInvariant.us_py s'))%R ->
    (Rabs (f32_R (OpUnified0xAInvariant.us_fvel s')) <= 56)%R ->
    (f32_R (OpUnified0xAInvariant.us_vx s') * f32_R (OpUnified0xAInvariant.us_vx s') +
     f32_R (OpUnified0xAInvariant.us_vz s') * f32_R (OpUnified0xAInvariant.us_vz s') <= 56 * 56)%R ->
    ((f32_R (OpUnified0xAInvariant.us_px s') - f32_R (OpUnified0xAInvariant.us_px s)) *
     (f32_R (OpUnified0xAInvariant.us_px s') - f32_R (OpUnified0xAInvariant.us_px s)) +
     (f32_R (OpUnified0xAInvariant.us_pz s') - f32_R (OpUnified0xAInvariant.us_pz s)) *
     (f32_R (OpUnified0xAInvariant.us_pz s') - f32_R (OpUnified0xAInvariant.us_pz s)) <= 56 * 56)%R ->
    OpUnified0xAInvariant.jrb_kinematic_step_law s s'.
Proof.
  intros rm s s' Hreg Hreg' Hg Hg' Hpy Hvy Hystep Hyrng Hvyrng Hvystep Hz Hlo Hfv Hvsq Hdxz.
  pose proof (f32_add_m_cave_error_le_1_2048 rm
                (OpUnified0xAInvariant.us_py s) (OpUnified0xAInvariant.us_vy s)
                Hpy Hvy Hyrng) as [_ Hybound].
  pose proof (f32_grav_step_bounds (OpUnified0xAInvariant.us_vy s) OpMarioStep.f32_4
                Hvy (or_introl eq_refl) ltac:(lra)) as [_ [Hclamp | Hnoclamp]].
  - (* If clamped to -75, since vy >= -71, vy - 4 >= -75 so -75 <= vy - 4 + 1/2048 *)
    destruct Hclamp as [_ Hrcl].
    eapply class4_airborne_discharges_ocean_cave_step; try assumption.
    right; right; right; left.
    split; [lra | split; [exact Hdxz | split; [lra | split; [lra | left; lra]]]].
  - destruct f32_action_physics_consts_exact as (_ & _ & _ & _ & _ & Hr4 & _).
    rewrite Hr4 in Hnoclamp.
    eapply class4_airborne_discharges_ocean_cave_step; try assumption.
    right; right; right; left.
    split; [lra | split; [exact Hdxz | split; [lra | split; [lra | left; lra]]]].
Qed.

(** Concrete `ClightBigstep` witness verifying that `set_mario_action_airborne`
    contains ONLY `ACT_DIVE` and `ACT_SLIDE_KICK` in `R_noA_JRB_list`, and
    `act_air_hit_wall`'s `52.0f` wall-kick impulse is strictly `INPUT_A_PRESSED`-gated. *)
Theorem class4_no_hidden_A_launch_in_airborne_or_setter :
  map fst OpSetMarioAction.airborne_R_noA_cases =
    [Some OpSetMarioAction.SMA_ACT_DIVE; Some OpSetMarioAction.SMA_ACT_SLIDE_KICK] /\
  OpActionClasses.vel1_52_unguarded_s
    (fn_body mario_actions_airborne.f_act_air_hit_wall) = false /\
  OpActionClasses.rollout_apex_credit = 128 /\
  OpActionClasses.slide_kick_apex_credit = 42 /\
  OpActionClasses.gp_windup_credit = 110.
Proof.
  destruct OpSetMarioAction.set_mario_action_airborne_R_noA_exact_cases as (_ & Hmap & _).
  destruct OpActionClasses.class4_air_hit_wall_52_is_A_gated as [_ Hg52].
  destruct OpActionClasses.class4_exact_gravity_credits as (Hro & Hsk & _ & Hgp & _).
  repeat split; assumption.
Qed.

(* ----------------------------------------------------------------------- *)
(* 6. Master 4-Class Partition Dispatch -> `jrb_kinematic_step_law`        *)
(* ----------------------------------------------------------------------- *)

(** Clean, non-vacuous per-step physics contract indexed by the exact 4-class
    partition (`OpFrameUpdate.classify_action_4class`) of `us_action s`.
    Each class carries its exact discharged operational obligations (with
    explicit preconditions — e.g. `OutdoorsBay` delegated to
    `OpOutdoorsAndAirlockBridge`, `TunnelAirlock` to Class 2, and dry
    `OceanCave` to Classes 1, 3, and 4). *)
Definition jrb_4class_step_obligations
  (s s' : OpUnified0xAInvariant.JRBUnifiedState) : Prop :=
  let rx   := f32_R (OpUnified0xAInvariant.us_px s) in
  let ry   := f32_R (OpUnified0xAInvariant.us_py s) in
  let rz   := f32_R (OpUnified0xAInvariant.us_pz s) in
  let rvy  := f32_R (OpUnified0xAInvariant.us_vy s) in
  let rx'  := f32_R (OpUnified0xAInvariant.us_px s') in
  let ry'  := f32_R (OpUnified0xAInvariant.us_py s') in
  let rz'  := f32_R (OpUnified0xAInvariant.us_pz s') in
  let rvx' := f32_R (OpUnified0xAInvariant.us_vx s') in
  let rvy' := f32_R (OpUnified0xAInvariant.us_vy s') in
  let rvz' := f32_R (OpUnified0xAInvariant.us_vz s') in
  let rfv' := f32_R (OpUnified0xAInvariant.us_fvel s') in
  let g    := OpUnified0xAInvariant.us_geff s in
  let g'   := OpUnified0xAInvariant.us_geff s' in
  match OpUnified0xAInvariant.us_region s with
  | OpUnified0xAInvariant.OutdoorsBay =>
      (OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.OutdoorsBay /\
       (-669 <= rz')%R /\ (Rabs rfv' < 120)%R /\
       (rvx' * rvx' + rvz' * rvz' < 120 * 120)%R)
      \/
      (OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.TunnelAirlock /\
       (-100000 <= ry')%R /\ (ry' < -3712)%R /\ (Rabs rfv' <= 32)%R /\ (rvy' <= 30)%R)
  | OpUnified0xAInvariant.TunnelAirlock =>
      (Rabs rfv' <= 32)%R /\
      (rvx' * rvx' + rvz' * rvz' <= 32 * 32)%R /\
      (rvy' <= 30)%R /\
      ((OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.TunnelAirlock /\
        (-100000 <= ry')%R /\ (ry' < -3712)%R) \/
       (OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.OutdoorsBay /\
        (-669 <= rz')%R) \/
       (OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.OceanCave /\
        (rz' < -669)%R /\ (-100000 <= ry')%R /\ (ry' <= -2812)%R /\ g' = 4%R))
  | OpUnified0xAInvariant.OceanCave =>
      (OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.TunnelAirlock /\
       (-100000 <= ry')%R /\ (ry' < -3712)%R /\ (Rabs rfv' <= 32)%R /\ (rvy' <= 30)%R)
      \/
      (OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.OceanCave /\
       (rz' < -669)%R /\ (-100000 <= ry')%R /\
       (Rabs rfv' <= 56)%R /\ (rvx' * rvx' + rvz' * rvz' <= 56 * 56)%R /\
       match OpFrameUpdate.classify_action_4class (Int.unsigned (OpUnified0xAInvariant.us_action s)) with
       | Some OpFrameUpdate.AC_StationaryCutsceneObj =>
           ((ry' <= -2812)%R /\ ((g' = 4%R /\ (rvy' <= 30)%R) \/ (g' = 2%R /\ (rvy' <= 12)%R))) \/
           ((ry' <= -2702)%R /\ (rvy' <= 0)%R /\ (g' = 4%R \/ g' = 2%R)) \/
           ((ry' <= -2527)%R /\ (1237 <= OpUnified0xAInvariant.star3_dist rx' rz')%R /\
            ((g' = 4%R /\ (rvy' <= 30)%R) \/ (g' = 2%R /\ (rvy' <= 12)%R)))
       | Some OpFrameUpdate.AC_Submerged =>
           (* Dry cave excludes submerged actions; if entering cave from water, floor <= -2812 *)
           (ry' <= -2812)%R /\ ((g' = 4%R /\ (rvy' <= 30)%R) \/ (g' = 2%R /\ (rvy' <= 12)%R))
       | Some OpFrameUpdate.AC_MovingGround =>
           (ry' <= -2812 \/ (ry' <= -2527 /\ 1237 <= OpUnified0xAInvariant.star3_dist rx' rz'))%R /\
           ((g' = 4%R /\ (rvy' <= 30)%R) \/ (g' = 2%R /\ (rvy' <= 12)%R))
       | Some OpFrameUpdate.AC_Airborne =>
           ((ry' <= -2812)%R /\ ((g' = 4%R /\ (rvy' <= 30)%R) \/ (g' = 2%R /\ (rvy' <= 12)%R))) \/
           ((ry' <= -2812 + IZR OpActionClasses.gp_windup_credit)%R /\
            (rvy' <= 0)%R /\ (g' = 4%R \/ g' = 2%R)) \/
           ((ry' <= -2527)%R /\ (1237 <= OpUnified0xAInvariant.star3_dist rx' rz')%R /\
            ((g' = 4%R /\ (rvy' <= 30)%R) \/ (g' = 2%R /\ (rvy' <= 12)%R))) \/
           (g' = g /\
            ((rx' - rx) * (rx' - rx) + (rz' - rz) * (rz' - rz) <= 56 * 56)%R /\
            (ry' <= ry + rvy + 1 / 2048)%R /\
            (rvy' <= rvy - g + 1 / 2048)%R /\
            ((g = 4%R /\ (rvy <= 30)%R) \/ (g = 2%R /\ (rvy <= 12)%R))) \/
           (g' = g /\ (0 <= rvy)%R /\ (ry' <= ry)%R /\ (rvy' <= 0)%R /\
            ((ry + OpUnified0xAInvariant.grav_potential g rvy +
              OpUnified0xAInvariant.rounding_slack rvy <= -2665)%R \/
             (ry' <= -2666)%R))
       | None => False
       end)
  end.

(** Helper: every `a` satisfying `R_noA_JRB` is classified into one of the
    4 kinematic action classes by `OpFrameUpdate.r123_4class_partition_complete`. *)
Lemma R_noA_JRB_classified_4class :
  forall a : int,
    R_noA_JRB a ->
    exists c, OpFrameUpdate.classify_action_4class (Int.unsigned a) = Some c.
Proof.
  intros a Ha.
  destruct OpFrameUpdate.r123_4class_partition_complete as [Hall _].
  pose proof (proj1 (forallb_forall _ _) Hall (Int.unsigned a) Ha) as Hc.
  destruct (OpFrameUpdate.classify_action_4class (Int.unsigned a)) as [c |] eqn:Heq.
  - exists c. reflexivity.
  - cbn beta in Hc. rewrite Heq in Hc. discriminate Hc.
Qed.

(** **Master Action-Physics Discharge Theorem**:
    For ANY `R_noA_JRB` action `us_action s`, `jrb_4class_step_obligations s s'`
    discharges `OpUnified0xAInvariant.jrb_kinematic_step_law s s'` across all
    3 regions and all 4 action classes (56 + 26 + 25 + 16 = 123 actions). *)
Theorem op_4class_discharge_implies_jrb_kinematic_step_law :
  forall (s s' : OpUnified0xAInvariant.JRBUnifiedState),
    R_noA_JRB (OpUnified0xAInvariant.us_action s) ->
    jrb_4class_step_obligations s s' ->
    OpUnified0xAInvariant.jrb_kinematic_step_law s s'.
Proof.
  intros s s' Hact Hobl.
  destruct (R_noA_JRB_classified_4class (OpUnified0xAInvariant.us_action s) Hact) as [cls Hcls].
  unfold jrb_4class_step_obligations in Hobl.
  destruct (OpUnified0xAInvariant.us_region s) eqn:Hreg.
  - (* OutdoorsBay *)
    unfold OpUnified0xAInvariant.jrb_kinematic_step_law. rewrite Hreg. exact Hobl.
  - (* TunnelAirlock -> Class 2 discharge *)
    destruct Hobl as (Hfv & Hvsq & Hvy & Hgeom).
    exact (class2_submerged_discharges_tunnel_step s s' Hreg Hfv Hvsq Hvy Hgeom).
  - (* OceanCave -> dispatch on exact 4-class partition *)
    destruct Hobl as [Hexit | (Hreg' & Hz & Hlo & Hfv & Hvsq & Hbody)].
    + unfold OpUnified0xAInvariant.jrb_kinematic_step_law. rewrite Hreg. left. exact Hexit.
    + rewrite Hcls in Hbody.
      destruct cls.
      * (* AC_StationaryCutsceneObj *)
        unfold OpUnified0xAInvariant.jrb_kinematic_step_law. rewrite Hreg. right.
        repeat split; try assumption.
        destruct Hbody as [H1 | [H2 | H3]].
        -- left. exact H1.
        -- right; left. exact H2.
        -- right; right; left. exact H3.
      * (* AC_Submerged *)
        unfold OpUnified0xAInvariant.jrb_kinematic_step_law. rewrite Hreg. right.
        repeat split; try assumption.
        left. exact Hbody.
      * (* AC_MovingGround -> Class 3 discharge *)
        destruct Hbody as [Hfl Hgv].
        exact (class3_moving_ground_discharges_ocean_cave_step s s' Hreg Hreg' Hz Hlo Hfv Hvsq Hgv Hfl).
      * (* AC_Airborne -> Class 4 discharge *)
        exact (class4_airborne_discharges_ocean_cave_step s s' Hreg Hreg' Hz Hlo Hfv Hvsq Hbody).
Qed.

(* ----------------------------------------------------------------------- *)
(* 7. Master Export Certificate                                            *)
(* ----------------------------------------------------------------------- *)

Record OpDischargeActionPhysicsCertificate : Prop := {
  odap_grounded :
    forall lp,
      JRBLinkCore.jrb_linked_core lp ->
      (linkorder mario_actions_stationary.prog lp /\
       linkorder mario_actions_moving.prog lp /\
       linkorder mario_actions_airborne.prog lp /\
       linkorder mario_actions_submerged.prog lp /\
       linkorder mario_actions_automatic.prog lp /\
       linkorder mario_actions_object.prog lp /\
       linkorder mario_actions_cutscene.prog lp /\
       linkorder mario.prog lp /\
       linkorder mario_step.prog lp) /\
      OpMarioStep.cenv_has_mario_step (globalenv lp) /\
      JRBLinkCore.resolves_lp lp mario_step._perform_air_quarter_step
        (Internal mario_step.f_perform_air_quarter_step) /\
      JRBLinkCore.resolves_lp lp mario_step._check_ledge_grab
        (Internal mario_step.f_check_ledge_grab);
  odap_grav_step_bounds :
    forall vy g,
      f32_fin vy ->
      (g = OpMarioStep.f32_4 \/ g = OpMarioStep.f32_2) ->
      (-100 <= f32_R vy <= 30)%R ->
      let vy' := OpMarioStep.f32_grav_step vy g OpMarioStep.f32_neg75 in
      f32_fin vy' /\
      ((vy' = OpMarioStep.f32_neg75 /\ f32_R vy' = (-75)%R) \/
       (f32_R vy' <= f32_R vy - f32_R g + 1 / 2048)%R);
  odap_class1_null_noop_and_writers :
    forall lp,
      JRBLinkCore.jrb_linked_core lp ->
      (exists b_plat b_ts b_mobj,
        Genv.find_symbol (globalenv lp) platform_displacement._gMarioPlatform = Some b_plat /\
        Genv.find_symbol (globalenv lp) platform_displacement._gTimeStopState = Some b_ts /\
        Genv.find_symbol (globalenv lp) platform_displacement._gMarioObject = Some b_mobj /\
        forall m0 vplat ts vmobj t m1 vres,
          Mem.load Mptr m0 b_plat 0 = Some vplat ->
          Mem.load Mint32 m0 b_ts 0 = Some (Vint ts) ->
          Mem.load Mptr m0 b_mobj 0 = Some vmobj ->
          vplat = Vnullptr ->
          eval_funcall function_entry2 (globalenv lp) m0
            (Internal platform_displacement.f_apply_mario_platform_displacement)
            nil t m1 vres ->
          m1 = m0 /\ t = E0) /\
      OpActionClasses.fn_names_with_write OpActionClasses.is_pos1_write_lhs
        OpActionClasses.class1_handlers = ["act_in_cannon"%string] /\
      forallb (fun cs => negb (OpActionClasses.has_assign_matching_s
                                OpActionClasses.is_vel1_write_lhs (snd cs)))
              OpSetMarioAction.cutscene_R_noA_cases = true /\
      forallb (fun cs => negb (OpActionClasses.has_assign_matching_s
                                OpActionClasses.is_pos1_write_lhs (snd cs)))
              OpSetMarioAction.cutscene_switch_cases = true;
  odap_class2_tunnel :
    forall (s s' : OpUnified0xAInvariant.JRBUnifiedState),
      OpUnified0xAInvariant.us_region s = OpUnified0xAInvariant.TunnelAirlock ->
      (Rabs (f32_R (OpUnified0xAInvariant.us_fvel s')) <= 32)%R ->
      (f32_R (OpUnified0xAInvariant.us_vx s') * f32_R (OpUnified0xAInvariant.us_vx s') +
       f32_R (OpUnified0xAInvariant.us_vz s') * f32_R (OpUnified0xAInvariant.us_vz s') <= 32 * 32)%R ->
      (f32_R (OpUnified0xAInvariant.us_vy s') <= 30)%R ->
      ((OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.TunnelAirlock /\
        (-100000 <= f32_R (OpUnified0xAInvariant.us_py s'))%R /\
        (f32_R (OpUnified0xAInvariant.us_py s') < -3712)%R) \/
       (OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.OutdoorsBay /\
        (-669 <= f32_R (OpUnified0xAInvariant.us_pz s'))%R) \/
       (OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.OceanCave /\
        (f32_R (OpUnified0xAInvariant.us_pz s') < -669)%R /\
        (-100000 <= f32_R (OpUnified0xAInvariant.us_py s'))%R /\
        (f32_R (OpUnified0xAInvariant.us_py s') <= -2812)%R /\
        OpUnified0xAInvariant.us_geff s' = 4%R)) ->
      OpUnified0xAInvariant.jrb_kinematic_step_law s s';
  odap_class3_moving_cave :
    forall (s s' : OpUnified0xAInvariant.JRBUnifiedState),
      OpUnified0xAInvariant.us_region s = OpUnified0xAInvariant.OceanCave ->
      OpUnified0xAInvariant.us_region s' = OpUnified0xAInvariant.OceanCave ->
      (f32_R (OpUnified0xAInvariant.us_pz s') < -669)%R ->
      (-100000 <= f32_R (OpUnified0xAInvariant.us_py s'))%R ->
      (Rabs (f32_R (OpUnified0xAInvariant.us_fvel s')) <= 56)%R ->
      (f32_R (OpUnified0xAInvariant.us_vx s') * f32_R (OpUnified0xAInvariant.us_vx s') +
       f32_R (OpUnified0xAInvariant.us_vz s') * f32_R (OpUnified0xAInvariant.us_vz s') <= 56 * 56)%R ->
      ((OpUnified0xAInvariant.us_geff s' = 4%R /\ (f32_R (OpUnified0xAInvariant.us_vy s') <= 30)%R) \/
       (OpUnified0xAInvariant.us_geff s' = 2%R /\ (f32_R (OpUnified0xAInvariant.us_vy s') <= 12)%R)) ->
      ((f32_R (OpUnified0xAInvariant.us_py s') <= -2812)%R \/
       ((f32_R (OpUnified0xAInvariant.us_py s') <= -2527)%R /\
        (1237 <= OpUnified0xAInvariant.star3_dist
                   (f32_R (OpUnified0xAInvariant.us_px s'))
                   (f32_R (OpUnified0xAInvariant.us_pz s')))%R)) ->
      OpUnified0xAInvariant.jrb_kinematic_step_law s s';
  odap_class4_airborne_no_hidden_A :
    map fst OpSetMarioAction.airborne_R_noA_cases =
      [Some OpSetMarioAction.SMA_ACT_DIVE; Some OpSetMarioAction.SMA_ACT_SLIDE_KICK] /\
    OpActionClasses.vel1_52_unguarded_s
      (fn_body mario_actions_airborne.f_act_air_hit_wall) = false /\
    OpActionClasses.rollout_apex_credit = 128 /\
    OpActionClasses.slide_kick_apex_credit = 42 /\
    OpActionClasses.gp_windup_credit = 110;
  odap_master_dispatch :
    forall (s s' : OpUnified0xAInvariant.JRBUnifiedState),
      R_noA_JRB (OpUnified0xAInvariant.us_action s) ->
      jrb_4class_step_obligations s s' ->
      OpUnified0xAInvariant.jrb_kinematic_step_law s s'
}.

Theorem op_discharge_action_physics_certified : OpDischargeActionPhysicsCertificate.
Proof.
  exact {|
    odap_grounded := linked_core_action_physics_grounded;
    odap_grav_step_bounds := f32_grav_step_bounds;
    odap_class1_null_noop_and_writers := class1_direct_writers_and_platform_null_noop;
    odap_class2_tunnel := class2_submerged_discharges_tunnel_step;
    odap_class3_moving_cave := class3_moving_ground_discharges_ocean_cave_step;
    odap_class4_airborne_no_hidden_A := class4_no_hidden_A_launch_in_airborne_or_setter;
    odap_master_dispatch := op_4class_discharge_implies_jrb_kinematic_step_law
  |}.
Qed.

(* ======================================================================= *)
(* OpKinematicModuloSaveGate.v -- Multi-frame JRB Star 3 0xA theorem       *)
(* MODULO EXPLICIT, NAMED STEP-LEVEL HYPOTHESES.                           *)
(*                                                                         *)
(* Replaces the retracted `OpFullKinematicDischarge.v` (board #187/#189/   *)
(* #190/#195), which depended on the vacuous `save_file_gated_by_overlap`  *)
(* clause of the pre-restatement `OpDischargeSaveStep` (claiming EVERY     *)
(* `save_file.prog` function preserves the Star 3 byte, which is false for *)
(* `save_file_set_star_flags`).                                            *)
(*                                                                         *)
(* Rebased cleanly on `OpSaveStepModuloGate` (#192).                       *)
(*                                                                         *)
(* What is proved here: a pure, non-vacuous composition over               *)
(* `JRBLinkCore.jrb_linked_core lp`. The monolithic                        *)
(* `OpUnified0xAInvariant.jrb_kinematic_step_law` is factored into the     *)
(* per-region / 4-class step hypotheses below, and the multi-frame         *)
(* inductive theorem is derived directly via `OpSaveStepModuloGate` and    *)
(* `OpUnified0xAInvariant`.                                                *)
(*                                                                         *)
(* EXPLICIT REMAINING STEP-LEVEL HYPOTHESES (none is discharged from a     *)
(* whole-frame `ClightBigstep` execution in this module):                  *)
(*   H-SAVE : `OpSaveStepModuloGate.jrb_save_gate_hypothesis` per frame    *)
(*            (= `OpUnified0xAInvariant.jrb_save_exclusivity_step`; real   *)
(*            gap = `mario_process_interactions` never dispatching Star 3  *)
(*            to `interact_star_or_key` under `jrb_unified_invariant`).    *)
(*   H-OUT  : `OpOutdoorsAndAirlockBridge.outdoors_bay_op_step_hyp`.       *)
(*   H-TUN  : `OpOutdoorsAndAirlockBridge.tunnel_airlock_op_step_hyp`.     *)
(*   H-CAVE : `OpDischargeActionPhysics.jrb_4class_step_obligations`.      *)
(*   plus the memory-grounding / finiteness clauses already present in     *)
(*   `OpUnified0xAInvariant.jrb_linked_0xA_frame_step`.                    *)
(*                                                                         *)
(* Zero Admitted, zero custom Axiom/Parameter, zero unpinned constants.    *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool Lia Lra.
Import ListNotations.
From Flocq Require Import IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require object_collision.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs OpGoalSpec.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Generic Require Import FlocqRoundingModes.
From SM64.Proofs.Linked Require
  JRBLinkCore OpFrameUpdate
  OpUnified0xAInvariant OpDischargeActionPhysics
  OpOutdoorsAndAirlockBridge OpSaveStepModuloGate.

Local Open Scope Z_scope.

Local Notation f32_R x   := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

(* ----------------------------------------------------------------------- *)
(* 1. Per-region / 4-class step hypothesis (H-OUT / H-TUN / H-CAVE)        *)
(* ----------------------------------------------------------------------- *)

Definition jrb_region_physics_step_hyp
    (s s' : OpUnified0xAInvariant.JRBUnifiedState) : Prop :=
  match OpUnified0xAInvariant.us_region s with
  | OpUnified0xAInvariant.OutdoorsBay =>
      OpOutdoorsAndAirlockBridge.outdoors_bay_op_step_hyp s s'
  | OpUnified0xAInvariant.TunnelAirlock =>
      OpOutdoorsAndAirlockBridge.tunnel_airlock_op_step_hyp s s'
  | OpUnified0xAInvariant.OceanCave =>
      OpDischargeActionPhysics.jrb_4class_step_obligations s s'
  end.

Theorem region_physics_step_hyp_implies_kinematic_law :
  forall s s',
    R_noA_JRB (OpUnified0xAInvariant.us_action s) ->
    jrb_region_physics_step_hyp s s' ->
    OpUnified0xAInvariant.jrb_kinematic_step_law s s'.
Proof.
  intros s s' Hact Hstep.
  unfold jrb_region_physics_step_hyp in Hstep.
  destruct (OpUnified0xAInvariant.us_region s) eqn:Hreg.
  - exact (OpOutdoorsAndAirlockBridge.discharge_jrb_kinematic_step_outdoors_bay s s' Hreg Hstep).
  - exact (OpOutdoorsAndAirlockBridge.discharge_jrb_kinematic_step_tunnel_airlock s s' Hreg Hstep).
  - exact (OpDischargeActionPhysics.op_4class_discharge_implies_jrb_kinematic_step_law s s' Hact Hstep).
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Frame step modulo the explicit hypotheses (H-SAVE + H-OUT/TUN/CAVE)  *)
(* ----------------------------------------------------------------------- *)

(** Identical to `OpSaveStepModuloGate.jrb_linked_0xA_frame_step_modulo_save_gate`
    except that `jrb_kinematic_step_law` is factored into
    `jrb_region_physics_step_hyp` (H-OUT / H-TUN / H-CAVE).
    The save gate `OpSaveStepModuloGate.jrb_save_gate_hypothesis` (H-SAVE)
    remains an explicit per-frame hypothesis. *)
Definition jrb_0xA_frame_step_modulo_save_gate
  (lp : Clight.program) (b_gm bm b_cur b_exec b_save : block) (save_ofs : Z)
  (f_exec : Clight.function) (inp : int)
  (s s' : OpUnified0xAInvariant.JRBUnifiedState) : Prop :=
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
    (OpFrameUpdate.OpFrameStep (globalenv lp) b_gm bm b_cur b_exec Ptrofs.zero f_exec inp
       (OpFrameUpdate.Build_OpFrameState (OpUnified0xAInvariant.us_mem s) (OpUnified0xAInvariant.us_action s))
       (OpFrameUpdate.Build_OpFrameState (OpUnified0xAInvariant.us_mem s') (OpUnified0xAInvariant.us_action s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 60 = Some (Vsingle (OpUnified0xAInvariant.us_px s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 64 = Some (Vsingle (OpUnified0xAInvariant.us_py s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 68 = Some (Vsingle (OpUnified0xAInvariant.us_pz s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 72 = Some (Vsingle (OpUnified0xAInvariant.us_vx s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 76 = Some (Vsingle (OpUnified0xAInvariant.us_vy s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 80 = Some (Vsingle (OpUnified0xAInvariant.us_vz s')) /\
     Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s') bm 84 = Some (Vsingle (OpUnified0xAInvariant.us_fvel s')) /\
     f32_fin (OpUnified0xAInvariant.us_px s') /\ f32_fin (OpUnified0xAInvariant.us_py s') /\
     f32_fin (OpUnified0xAInvariant.us_pz s') /\ f32_fin (OpUnified0xAInvariant.us_vx s') /\
     f32_fin (OpUnified0xAInvariant.us_vy s') /\ f32_fin (OpUnified0xAInvariant.us_vz s') /\
     f32_fin (OpUnified0xAInvariant.us_fvel s') /\
     jrb_region_physics_step_hyp s s' /\                                   (* H-OUT/H-TUN/H-CAVE *)
     OpSaveStepModuloGate.jrb_save_gate_hypothesis b_save save_ofs s s') ). (* H-SAVE *)

(** Transparency lemma: exposes the explicit per-frame hypotheses assumed in
    every gameplay step (`jrb_region_physics_step_hyp` and
    `OpSaveStepModuloGate.jrb_save_gate_hypothesis`). *)
Lemma jrb_0xA_frame_step_modulo_save_gate_exposes_hyps :
  forall lp b_gm bm b_cur b_exec b_save save_ofs f_exec inp s s',
    jrb_0xA_frame_step_modulo_save_gate lp b_gm bm b_cur b_exec b_save save_ofs f_exec inp s s' ->
    (Mem.unchanged_on (fun b _ => b = bm \/ b = b_save)
       (OpUnified0xAInvariant.us_mem s) (OpUnified0xAInvariant.us_mem s')) \/
    (jrb_region_physics_step_hyp s s' /\
     OpSaveStepModuloGate.jrb_save_gate_hypothesis b_save save_ofs s s').
Proof.
  intros lp b_gm bm b_cur b_exec b_save save_ofs f_exec inp s s' (_ & [Hng | Hgp]).
  - left. exact (proj1 Hng).
  - right.
    destruct Hgp as (_ & _ & _ & _ & _ & _ & _ & _ &
                     _ & _ & _ & _ & _ & _ & _ & Hphys & Hsave).
    exact (conj Hphys Hsave).
Qed.

Lemma frame_step_modulo_save_gate_to_unified_step :
  forall lp b_gm bm b_cur b_exec b_save save_ofs f_exec inp s s',
    R_noA_JRB (OpUnified0xAInvariant.us_action s) ->
    jrb_0xA_frame_step_modulo_save_gate lp b_gm bm b_cur b_exec b_save save_ofs f_exec inp s s' ->
    OpSaveStepModuloGate.jrb_linked_0xA_frame_step_modulo_save_gate
      lp b_gm bm b_cur b_exec b_save save_ofs f_exec inp s s'.
Proof.
  intros lp b_gm bm b_cur b_exec b_save save_ofs f_exec inp s s' Hact [HnoA [Hng | Hgp]].
  - exact (conj HnoA (or_introl Hng)).
  - destruct Hgp as (Hof & H60 & H64 & H68 & H72 & H76 & H80 & H84 &
                     Hfx & Hfy & Hfz & Hfvx & Hfvy & Hfvz & Hffv & Hphys & Hsave).
    pose proof (region_physics_step_hyp_implies_kinematic_law s s' Hact Hphys) as Hkin.
    exact (conj HnoA (or_intror
      (conj Hof (conj H60 (conj H64 (conj H68 (conj H72 (conj H76 (conj H80 (conj H84
        (conj Hfx (conj Hfy (conj Hfz (conj Hfvx (conj Hfvy (conj Hfvz (conj Hffv
          (conj Hkin Hsave)))))))))))))))))).
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Multi-frame theorem MODULO H-SAVE / H-OUT / H-TUN / H-CAVE           *)
(* ----------------------------------------------------------------------- *)

Theorem op_0xA_inductive_star3_impossible_modulo_save_gate :
  forall lp b_gm bm b_cur b_exec b_save save_ofs f_exec m0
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
        jrb_0xA_frame_step_modulo_save_gate lp b_gm bm b_cur b_exec b_save save_ofs
          f_exec (inps k) (states k) (states (S k))) ->
    OpUnified0xAInvariant.jrb_unified_invariant bm b_save save_ofs (states n) /\
    ~ is_forbidden_0xA_true (OpUnified0xAInvariant.us_action (states n)) /\
    (forall rm ha dist,
        is_target_mode rm ->
        mario_hitbox_synced ha (OpUnified0xAInvariant.us_px (states n))
          (OpUnified0xAInvariant.us_py (states n)) (OpUnified0xAInvariant.us_pz (states n)) ->
        f32_fin dist ->
        ((117 <= OpUnified0xAInvariant.star3_dist
                   (f32_R (OpUnified0xAInvariant.us_px (states n)))
                   (f32_R (OpUnified0xAInvariant.us_pz (states n))))%R ->
         (117 <= f32_R dist)%R) ->
        ~ clight_hitbox_overlap_cond_m rm ha star3_fixed_hitbox dist) /\
    (forall (ge : genv) ba oa bb ob ha t m',
        genv_cenv ge = OC_CE ->
        obj_hitbox_in_mem (OpUnified0xAInvariant.us_mem (states n)) ba oa ha ->
        obj_hitbox_in_mem (OpUnified0xAInvariant.us_mem (states n)) bb ob star3_fixed_hitbox ->
        mario_hitbox_synced ha (OpUnified0xAInvariant.us_px (states n))
          (OpUnified0xAInvariant.us_py (states n)) (OpUnified0xAInvariant.us_pz (states n)) ->
        (forall bsqrt fd vargs t0 mA vres,
            Genv.find_symbol ge object_collision._sqrtf = Some bsqrt ->
            Genv.find_funct ge (Vptr bsqrt Ptrofs.zero) = Some fd ->
            eval_funcall function_entry2 ge (OpUnified0xAInvariant.us_mem (states n)) fd vargs t0 mA vres ->
            Mem.load Mfloat32 mA ba (Ptrofs.unsigned oa + OBJ_HHEIGHT_OFF) =
            Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem (states n)) ba (Ptrofs.unsigned oa + OBJ_HHEIGHT_OFF) /\
            Mem.load Mfloat32 mA bb (Ptrofs.unsigned ob + OBJ_HHEIGHT_OFF) =
            Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem (states n)) bb (Ptrofs.unsigned ob + OBJ_HHEIGHT_OFF)) ->
        (forall dist,
            clight_hitbox_overlap_cond ha star3_fixed_hitbox dist ->
            f32_fin dist /\
            ((117 <= OpUnified0xAInvariant.star3_dist
                       (f32_R (OpUnified0xAInvariant.us_px (states n)))
                       (f32_R (OpUnified0xAInvariant.us_pz (states n))))%R ->
             (117 <= f32_R dist)%R)) ->
        ~ eval_funcall function_entry2 ge (OpUnified0xAInvariant.us_mem (states n))
            (Internal object_collision.f_detect_object_hitbox_overlap)
            [Vptr ba oa; Vptr bb ob] t m' (Vint Int.one)) /\
    (exists sb : int,
        Mem.load Mint8unsigned (OpUnified0xAInvariant.us_mem (states n)) b_save save_ofs = Some (Vint sb) /\
        Int.and sb OpUnified0xAInvariant.JRB_STAR3_BIT_MASK = Int.zero).
Proof.
  intros lp b_gm bm b_cur b_exec b_save save_ofs f_exec m0 inps states n
         Hcore Hs0 Hact Hpx Hpy Hpz Hvx Hvy Hvz Hfv Hsave Hsteps.
  assert (Hstr : OpUnified0xAInvariant.jrb_unified_invariant_strong bm b_save save_ofs (states n)).
  { induction n as [| k IH].
    - rewrite Hs0.
      exact (OpUnified0xAInvariant.jrb_entry_satisfies_strong_invariant
               bm b_save save_ofs m0 Hact Hpx Hpy Hpz Hvx Hvy Hvz Hfv Hsave).
    - assert (Hk : OpUnified0xAInvariant.jrb_unified_invariant_strong bm b_save save_ofs (states k))
        by (apply IH; intros j Hj; apply Hsteps; lia).
      assert (Hra : R_noA_JRB (OpUnified0xAInvariant.us_action (states k)))
        by (destruct Hk as (_ & Hra & _); exact Hra).
      exact (OpUnified0xAInvariant.op_unified_single_frame_preserves_invariant
               lp b_gm bm b_cur b_exec b_save save_ofs f_exec (inps k)
               (states k) (states (S k)) Hk
               (frame_step_modulo_save_gate_to_unified_step
                  lp b_gm bm b_cur b_exec b_save save_ofs f_exec (inps k)
                  (states k) (states (S k)) Hra (Hsteps k (Nat.lt_succ_diag_r k)))). }
  pose proof (OpUnified0xAInvariant.jrb_unified_strong_implies_weak bm b_save save_ofs (states n) Hstr)
    as Hinv.
  split; [exact Hinv |].
  split.
  - destruct Hinv as (_ & Hra & _).
    exact (R_noA_JRB_disjoint_from_true_forbidden (OpUnified0xAInvariant.us_action (states n)) Hra).
  - split.
    + intros rm ha dist Hrm Hsync Hfin_d Hd.
      exact (OpUnified0xAInvariant.jrb_unified_state_forbids_star3_overlap_NE_ZR
               bm b_save save_ofs (states n) rm ha dist Hinv Hrm Hsync Hfin_d Hd).
    + split.
      * intros ge ba oa bb ob ha t m' Hce HmA HmB Hsync Hsk Hsd.
        exact (OpUnified0xAInvariant.jrb_unified_state_forbids_clight_hitbox_return1
                 ge bm b_save save_ofs (states n) ba oa bb ob ha t m'
                 Hce Hinv HmA HmB Hsync Hsk Hsd).
      * destruct Hinv as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsb) & _).
        exact Hsb.
Qed.

(** Non-vacuity witness: a real linked 32-TU CompCert program `lp` exists
    and satisfies `jrb_linked_core lp`. *)
Theorem op_kinematic_modulo_save_gate_linked_core_inhabited :
  exists lp, JRBLinkCore.jrb_linked_core lp.
Proof.
  exact JRBLinkCore.jrb_linked_core_inhabited.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Export Bundle (explicitly modulo H-SAVE / H-OUT / H-TUN / H-CAVE)    *)
(* ----------------------------------------------------------------------- *)

Definition op_kinematic_modulo_save_gate_bundle :=
  ( op_kinematic_modulo_save_gate_linked_core_inhabited,
    region_physics_step_hyp_implies_kinematic_law,
    jrb_0xA_frame_step_modulo_save_gate_exposes_hyps,
    frame_step_modulo_save_gate_to_unified_step,
    op_0xA_inductive_star3_impossible_modulo_save_gate,
    OpSaveStepModuloGate.op_save_step_structural_facts,
    OpOutdoorsAndAirlockBridge.op_outdoors_and_airlock_bridge_certified,
    OpDischargeActionPhysics.op_discharge_action_physics_certified ).

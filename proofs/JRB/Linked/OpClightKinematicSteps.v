(* ======================================================================= *)
(*  OpClightKinematicSteps.v                                               *)
(*                                                                         *)
(*  Master `ClightBigstep` Kinematic Step Proofs for ALL 3 Regions of JRB  *)
(*  Star 3 ("Treasure of the Ocean Cave") over `JRBLinkCore.jrb_linked_core`*)
(*    - Region 1 (`OutdoorsBay`, `MS.f_perform_air_step`): re-exported     *)
(*      from `OpClightOutdoorsSeal` (DIRECTLY wiring                       *)
(*      `OpMultiWallCornerSeal.op_rwr_multi_corner_seal` inside            *)
(*      `MS.f_perform_air_quarter_step`).                                  *)
(*    - Region 2 (`TunnelAirlock`, `MS.f_perform_water_full_step`):        *)
(*      re-exported from `OpClightTunnelSeal`.                             *)
(*    - Region 3 (`OceanCave`, `MS.f_perform_ground_step` &                *)
(*      `MS.f_perform_air_step`): proved directly below via full           *)
(*      `ClightBigstep.eval_funcall` wiring unconditional                  *)
(*      `OpClightRwrCore.op_rwr_preserves_y`, `OpClightAirQStepBody.       *)
(*      exec_air_qstep_body_cases`, `OpClightStepLoops`,                   *)
(*      `OpClightAirStepLoop`, `OpPerformStepLoops`,                       *)
(*      `OpDischargeActionPhysics.f32_grav_step_bounds`, and               *)
(*      `OpFindFloorCeilFull` (`-2812` Star 3 chest & `-2527` cave).       *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 circular assumptions, 0 warnings.     *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool Lia Lra Psatz.
Import ListNotations.
From Flocq Require Import IEEE754.Binary IEEE754.BinarySingleNaN Core.Raux.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require mario mario_step math_util surface_collision.
From SM64.Proofs.Generic Require SymbolicLinking.
From SM64.Proofs.Geometry Require JRBNoStaticPin.
From SM64.Proofs.Linked Require
  JRBLinkCore OpMarioStep OpQuarterStepAndPlatform OpSurfaceCollision
  OpPerformStepLoops OpFindFloorCeilFull OpDischargeActionPhysics
  OpRegionPartition JRBDynamicMesh OpWallCollisionPushout
  OpNorthCliffWallSeal OpJRBGlueDischarge
  OpClightStepHelpers OpClightStepLoops OpClightAirStepLoop OpClightWriteSets
  OpClightTunnelSeal OpClightRwrCore OpClightAirQStepBody OpClightOutdoorsSeal.

Local Open Scope Z_scope.

Module MS   := SM64.Generated.mario_step.
Module M    := SM64.Generated.mario.
Module MU   := SM64.Generated.math_util.
Module SC   := SM64.Generated.surface_collision.
Module CSH  := OpClightStepHelpers.
Module CSL  := OpClightStepLoops.
Module CAL  := OpClightAirStepLoop.
Module CWS  := OpClightWriteSets.
Module FFC  := OpFindFloorCeilFull.
Module ODAP := OpDischargeActionPhysics.
Import OpClightRwrCore.
Import OpClightAirQStepBody.
Import OpClightOutdoorsSeal.

Local Notation f32_R x   := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

(* ======================================================================= *)
(* 0. Shared Range-Preserving `vec3f_set` & `Float32.cmp Cle` Helpers      *)
(* ======================================================================= *)

Local Ltac cks_set_r idx b_d base_d Hloc :=
  OpMarioStep.step_seq_na; OpMarioStep.step_seq_set;
  match goal with He : eval_expr _ _ _ _ (Evar MU._dest _) _ |- _ =>
    pose proof (OpQuarterStepAndPlatform.eval_expr_local_ptr_var _ _ _ _ _ _ _ _ (PTree.gss _ _ _) Hloc He) as ->; clear He end;
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef _ _) _) _ _ _ _ |- _ => inv Ha end;
  match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ =>
    eapply (OpQuarterStepAndPlatform.eval_lvalue_ptr_idx _ _ _ _ _ b_d base_d idx) in Hlv;
      [destruct Hlv as (-> & -> & ->) | OpMarioStep.lookup_m | lia | lia] end;
  OpMarioStep.step_eval;
  lazymatch goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal; apply OpQuarterStepAndPlatform.assign_float32_store in Hal; [| lia];
    try (replace (base_d + 4 * 0) with base_d in Hal by lia);
    try (replace (base_d + 4 * 1) with (base_d + 4) in Hal by lia);
    try (replace (base_d + 4 * 2) with (base_d + 8) in Hal by lia) end.

Lemma ocs_vec3f_set_range :
  forall ge m b_d base_d x y z t m' vres,
    Mem.valid_block m b_d -> 0 <= base_d <= 1000 ->
    eval_funcall function_entry2 ge m (Internal MU.f_vec3f_set)
      [Vptr b_d (Ptrofs.repr base_d); Vsingle x; Vsingle y; Vsingle z] t m' vres ->
    t = E0 /\
    Mem.unchanged_on (fun b o => Mem.valid_block m b /\ (b <> b_d \/ o < base_d \/ base_d + 12 <= o)) m m' /\
    Mem.load Mfloat32 m' b_d base_d = Some (Vsingle x) /\
    Mem.load Mfloat32 m' b_d (base_d + 4) = Some (Vsingle y) /\
    Mem.load Mfloat32 m' b_d (base_d + 8) = Some (Vsingle z).
Proof.
  intros ge m b_d base_d x y z t m' vres Hvb_d Hbd Hfc; inv Hfc.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  cbn [fn_vars fn_params fn_temps fn_body MU.f_vec3f_set] in *.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    inv Ha; match goal with Ha2 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha2 end end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in Hb; inv Hb end.
  rename b1 into b_loc.
  assert (Hne_ld : b_loc <> b_d) by (intros ->; eapply Mem.fresh_block_alloc; eassumption).
  set (P := fun b o => Mem.valid_block m b /\ (b <> b_d \/ o < base_d \/ base_d + 12 <= o) /\ b <> b_loc).
  match goal with Halc : Mem.alloc m _ _ = (?mA, b_loc) |- _ =>
    pose proof (Mem.alloc_unchanged_on P _ _ _ _ _ Halc) as Hu_al end.
  OpMarioStep.step_seq_na.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar MU._dest _) _) _ _ _ _ |- _ => inv Ha end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Evar MU._dest _) _ _ _ |- _ =>
    inv Hlv; [rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => symmetry in E; inv E end
             | rewrite PTree.gss in *; discriminate] end.
  match goal with He : eval_expr _ _ _ _ (Etempvar MU._dest _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He;
    match type of He with ?lhs = Some _ =>
      assert (Hlk : lhs = Some (Vptr b_d (Ptrofs.repr base_d))) by OpMarioStep.lookup_m;
      rewrite Hlk in He; inv He; clear Hlk end end.
  OpMarioStep.step_eval.
  match goal with Hc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ =>
    cbn [typeof sem_cast classify_cast] in Hc; try (change Archi.ptr64 with false in Hc); cbn in Hc; inv Hc end.
  lazymatch goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal; inv Hal;
    try (match goal with Ham : access_mode _ = _ |- _ => cbn [access_mode] in Ham; discriminate Ham end);
    match goal with Ham : access_mode _ = By_value _ |- _ => cbn [access_mode] in Ham; inv Ham end;
    match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
      cbn [Mem.storev] in Hst; rewrite Ptrofs.unsigned_zero in Hst;
      pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hloc0;
      cbn [Mptr Archi.ptr64 Val.load_result] in Hloc0; change Mint32 with Mptr in Hloc0;
      pose proof (Mem.unchanged_on_trans _ _ _ _ Hu_al
                    (Mem.store_unchanged_on P _ _ _ _ _ _ Hst ltac:(intros i _ (_ & _ & Hnl); exact (Hnl eq_refl)))) as Hu0; clear Hst end end.
  cks_set_r 0 b_d base_d Hloc0.
  lazymatch goal with Hst : Mem.store Mfloat32 _ b_d base_d (Vsingle x) = Some _ |- _ =>
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hdx1; cbn [Val.load_result] in Hdx1;
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst Mptr b_loc 0 (or_introl Hne_ld)) as Hloc1; rewrite Hloc0 in Hloc1;
    pose proof (Mem.unchanged_on_trans _ _ _ _ Hu0
                  (Mem.store_unchanged_on P _ _ _ _ _ _ Hst ltac:(intros i Hi (_ & [Hne | [Hlo | Hhi]] & _); [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]))) as Hu1; clear Hst end.
  cks_set_r 1 b_d base_d Hloc1.
  lazymatch goal with Hst : Mem.store Mfloat32 _ b_d (base_d + 4) (Vsingle y) = Some _ |- _ =>
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hdy2; cbn [Val.load_result] in Hdy2;
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst Mfloat32 b_d base_d ltac:(right; cbn [size_chunk]; lia)) as Hdx2; rewrite Hdx1 in Hdx2;
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst Mptr b_loc 0 (or_introl Hne_ld)) as Hloc2; rewrite Hloc1 in Hloc2;
    pose proof (Mem.unchanged_on_trans _ _ _ _ Hu1
                  (Mem.store_unchanged_on P _ _ _ _ _ _ Hst ltac:(intros i Hi (_ & [Hne | [Hlo | Hhi]] & _); [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]))) as Hu2; clear Hst end.
  cks_set_r 2 b_d base_d Hloc2.
  lazymatch goal with Hst : Mem.store Mfloat32 _ b_d (base_d + 8) (Vsingle z) = Some _ |- _ =>
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hdz3; cbn [Val.load_result] in Hdz3;
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst Mfloat32 b_d base_d ltac:(right; cbn [size_chunk]; lia)) as Hdx3; rewrite Hdx2 in Hdx3;
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst Mfloat32 b_d (base_d + 4) ltac:(right; cbn [size_chunk]; lia)) as Hdy3; rewrite Hdy2 in Hdy3;
    pose proof (Mem.unchanged_on_trans _ _ _ _ Hu2
                  (Mem.store_unchanged_on P _ _ _ _ _ _ Hst ltac:(intros i Hi (_ & [Hne | [Hlo | Hhi]] & _); [exact (Hne eq_refl) | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]))) as Hu3; clear Hst end.
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
  lazymatch goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some m' |- _ =>
    pose proof (CSH.cks_free_single_env_unch P _ _ _ _ _ _ Hfr ltac:(intros o (_ & _ & Hnl); exact (Hnl eq_refl))) as Huf1;
    pose proof (CSH.cks_free_single_env_unch (fun b _ => b = b_d) _ _ _ _ _ _ Hfr ltac:(intros o Heq; exact (Hne_ld Heq))) as Hufd end.
  split; [reflexivity |].
  split; [eapply Mem.unchanged_on_implies; [eapply Mem.unchanged_on_trans; [exact Hu3 | exact Huf1] | intros b o [Hv Hrng] _; split; [exact Hv | split; [exact Hrng | intros ->; eapply Mem.fresh_block_alloc; eassumption]]] |].
  repeat split; (eapply Mem.load_unchanged_on; [exact Hufd | intros; reflexivity | assumption]).
Qed.

Local Transparent Float32.cmp Float32.compare.
Lemma op_find_floor_cle_z_to_R :
  forall h cap,
    -16777216 <= cap <= 16777216 ->
    f32_fin h ->
    Float32.cmp Cle h (OpSurfaceCollision.f32_z cap) = true ->
    (f32_R h <= IZR cap)%R.
Proof.
  intros h cap Hcap Hfin Hcmp.
  destruct (FFC.f32_z_exact cap Hcap) as [Hrc Hfc].
  unfold Float32.cmp, Float32.compare in Hcmp.
  rewrite Binary.Bcompare_correct in Hcmp by assumption.
  rewrite Hrc in Hcmp. cbn [cmp_of_comparison] in Hcmp.
  destruct (Rcompare_spec (f32_R h) (IZR cap)); try discriminate Hcmp; lra.
Qed.
Local Opaque Float32.cmp Float32.compare.

Lemma op_find_floor_star3_chest_cap_R :
  forall lp m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat sn_stat tr m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    FFC.globals_valid (globalenv lp) m -> Mem.valid_block m b_pf ->
    OpSurfaceCollision.f32_to_s16_Z xPos = Some sx ->
    OpSurfaceCollision.f32_to_s16_Z zPos = Some sz ->
    -8191 <= sx <= 8191 -> -8191 <= sz <= 8191 ->
    OpRegionPartition.is_star3_chest_cell (OpRegionPartition.point_cell_index sx) (OpRegionPartition.point_cell_index sz) = true ->
    Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b_stat ->
    b_pf <> b_dyn -> b_pf <> b_stat ->
    Mem.loadv Mint32 m (Vptr b_dyn (Ptrofs.repr (FFC.part_slot_ofs (OpRegionPartition.point_cell_index sz) (OpRegionPartition.point_cell_index sx) 0))) = Some Vnullptr ->
    Mem.loadv Mint32 m (Vptr b_stat (Ptrofs.repr (FFC.part_slot_ofs (OpRegionPartition.point_cell_index sz) (OpRegionPartition.point_cell_index sx) 0))) = Some sn_stat ->
    FFC.list_valid_in m sn_stat -> FFC.list_disjoint_from b_pf m sn_stat ->
    FFC.cell_floor_plane_sound JRBNoStaticPin.jrb_all_1219_tris
      (OpRegionPartition.point_cell_index sx) (OpRegionPartition.point_cell_index sz)
      m sn_stat (Int.repr sx) (Int.repr sz) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_floor)
      [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pf o_pf] tr m' vres ->
    tr = E0 /\ exists fh, vres = Vsingle fh /\ (f32_fin fh -> (f32_R fh <= -2812)%R).
Proof.
  intros lp m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat sn_stat tr m' vres
    Hcore Hgv Hvb Hsx Hsz Hrx Hrz Hcell Hsd Hss Hnd Hns Hld Hls Hlv Hldj Hps Hfc.
  destruct (FFC.op_find_floor_star3_chest_le_neg2812 lp m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat sn_stat tr m' vres
              Hcore Hgv Hvb Hsx Hsz Hrx Hrz Hcell Hsd Hss Hnd Hns Hld Hls Hlv Hldj Hps Hfc) as [-> (fh & -> & Hcmp)].
  split; [reflexivity | exists fh; split; [reflexivity | intro Hfin]].
  exact (op_find_floor_cle_z_to_R fh (-2812) ltac:(lia) Hfin Hcmp).
Qed.

Lemma op_find_floor_cave_all1219_cap_R :
  forall lp m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat sn_stat tr m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    FFC.globals_valid (globalenv lp) m -> Mem.valid_block m b_pf ->
    OpSurfaceCollision.f32_to_s16_Z xPos = Some sx ->
    OpSurfaceCollision.f32_to_s16_Z zPos = Some sz ->
    -8191 <= sx <= 8191 -> -8191 <= sz <= 8191 ->
    OpRegionPartition.is_cave_interior_cell (OpRegionPartition.point_cell_index sx) (OpRegionPartition.point_cell_index sz) = true ->
    Genv.find_symbol (globalenv lp) SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol (globalenv lp) SC._gStaticSurfacePartition = Some b_stat ->
    b_pf <> b_dyn -> b_pf <> b_stat ->
    Mem.loadv Mint32 m (Vptr b_dyn (Ptrofs.repr (FFC.part_slot_ofs (OpRegionPartition.point_cell_index sz) (OpRegionPartition.point_cell_index sx) 0))) = Some Vnullptr ->
    Mem.loadv Mint32 m (Vptr b_stat (Ptrofs.repr (FFC.part_slot_ofs (OpRegionPartition.point_cell_index sz) (OpRegionPartition.point_cell_index sx) 0))) = Some sn_stat ->
    FFC.list_valid_in m sn_stat -> FFC.list_disjoint_from b_pf m sn_stat ->
    FFC.cell_floor_plane_sound JRBNoStaticPin.jrb_all_1219_tris
      (OpRegionPartition.point_cell_index sx) (OpRegionPartition.point_cell_index sz)
      m sn_stat (Int.repr sx) (Int.repr sz) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal SC.f_find_floor)
      [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pf o_pf] tr m' vres ->
    tr = E0 /\ exists fh, vres = Vsingle fh /\ (f32_fin fh -> (f32_R fh <= -2527)%R).
Proof.
  intros lp m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat sn_stat tr m' vres
    Hcore Hgv Hvb Hsx Hsz Hrx Hrz Hcell Hsd Hss Hnd Hns Hld Hls Hlv Hldj Hps Hfc.
  destruct (FFC.op_find_floor_cave_all1219_le_neg2527 lp m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat sn_stat tr m' vres
              Hcore Hgv Hvb Hsx Hsz Hrx Hrz Hcell Hsd Hss Hnd Hns Hld Hls Hlv Hldj Hps Hfc) as [-> (fh & -> & Hcmp)].
  split; [reflexivity | exists fh; split; [reflexivity | intro Hfin]].
  exact (op_find_floor_cle_z_to_R fh (-2527) ltac:(lia) Hfin Hcmp).
Qed.

Local Ltac cks_clean_cast :=
  repeat match goal with Hcs : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ =>
    cbn [typeof sem_cast classify_cast] in Hcs;
    try (change Archi.ptr64 with false in Hcs); cbn in Hcs; inv Hcs
  | Hcs : sem_cast (Vsingle _) _ tfloat _ = Some _ |- _ =>
    cbn [typeof sem_cast classify_cast] in Hcs; inv Hcs end.

Local Ltac cks_eval_nextpos :=
  match goal with He : eval_expr _ _ _ _ (Evar MS._nextPos _) _ |- _ =>
    inv He;
    match goal with Hl : eval_lvalue _ _ _ _ (Evar MS._nextPos _) _ _ _ |- _ =>
      inv Hl;
      [ repeat (rewrite PTree.gso in * by (let H_ := fresh in intro H_; discriminate H_)); rewrite PTree.gss in *;
        match goal with E : Some (?b1, _) = Some (?b2, _) |- _ => assert (b2 = b1) as -> by congruence; clear E end
      | repeat (rewrite PTree.gso in * by (let H_ := fresh in intro H_; discriminate H_)); rewrite PTree.gss in *; discriminate] end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
      cbn [typeof] in Hd; inv Hd;
      try (match goal with Ham : access_mode _ = _ |- _ => cbn [access_mode] in Ham; discriminate Ham end) end end.

(* ======================================================================= *)
(* 1. Region 3 (`OceanCave`): Full `ClightBigstep` Ground Quarter Step &   *)
(*    `MS.f_perform_ground_step` Floor Cap (`-2812` / `-2527`)             *)
(* ======================================================================= *)

Lemma ocs_eval_ptr_idx_load :
  forall ge e le m tid b_p idx v,
    le ! tid = Some (Vptr b_p Ptrofs.zero) ->
    0 <= idx < 3 ->
    eval_expr ge e le m
      (Ederef (Ebinop Oadd (Etempvar tid (tptr tfloat)) (Econst_int (Int.repr idx) tint) (tptr tfloat)) tfloat) v ->
    Mem.load Mfloat32 m b_p (4 * idx) = Some v.
Proof.
  intros ge e le m tid b_p idx v Hlt Hidx He.
  inv He.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  match goal with He2 : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He2; [| match goal with Hl2 : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl2 end] end.
  ocs_inv_eexpr; rewrite Hlt in *; ocs_clean_some.
  match goal with Hsb : sem_binary_operation _ Oadd (Vptr _ _) _ (Vint _) _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation sem_add sem_add_ptr_int] in Hsb;
    change Archi.ptr64 with false in Hsb; cbn in Hsb; inv Hsb end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hd; inv Hd;
    try (match goal with Ham : access_mode _ = _ |- _ => cbn [access_mode] in Ham; discriminate Ham end);
    try (match goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end);
    match goal with Ham : access_mode tfloat = By_value _ |- _ => cbn [access_mode] in Ham; inv Ham end;
    match goal with Hlv : Mem.loadv Mfloat32 m _ = Some _ |- _ =>
      cbn [Mem.loadv] in Hlv;
      replace (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr idx)))))
        with (4 * idx) in Hlv
        by (unfold Ptrofs.of_ints, Ptrofs.mul, Ptrofs.add;
            rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia);
            rewrite Ptrofs.unsigned_zero, !(Ptrofs.unsigned_repr 4), !(Ptrofs.unsigned_repr idx) by (change Ptrofs.max_unsigned with 4294967295; lia);
            rewrite (Ptrofs.unsigned_repr (4 * idx)) by (change Ptrofs.max_unsigned with 4294967295; lia);
            rewrite (Ptrofs.unsigned_repr (0 + 4 * idx)) by (change Ptrofs.max_unsigned with 4294967295; lia); lia);
      exact Hlv end end.
Qed.

Theorem op_clight_ground_qstep_floor_cap :
  forall lp m bm b_ip b_nc act px py pz vx vz (floorCap : R) t mq vq,
    JRBLinkCore.jrb_linked_core lp ->
    let ge := globalenv lp in
    Ple (Genv.genv_next ge) (Mem.nextblock m) ->
    b_ip <> bm ->
    Mem.valid_block m bm -> Mem.valid_block m b_ip -> Mem.valid_block m b_nc ->
    ~ is_sc_counter_sym ge bm -> ~ is_sc_counter_sym ge b_ip ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
    Mem.load Mfloat32 m bm 60 = Some (Vsingle px) ->
    Mem.load Mfloat32 m bm 64 = Some (Vsingle py) ->
    Mem.load Mfloat32 m bm 68 = Some (Vsingle pz) ->
    Mem.load Mfloat32 m bm 72 = Some (Vsingle vx) ->
    Mem.load Mfloat32 m bm 80 = Some (Vsingle vz) ->
    Mem.load Mint32 m bm 12 = Some (Vint act) ->
    Int.and act (Int.repr 65536) = Int.zero ->
    (exists x_ip, Mem.load Mfloat32 m b_ip 0 = Some (Vsingle x_ip)) ->
    Mem.load Mfloat32 m b_ip 4 = Some (Vsingle py) ->
    (exists z_ip, Mem.load Mfloat32 m b_ip 8 = Some (Vsingle z_ip)) ->
    (forall m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff,
       ~ Mem.valid_block m b_pf ->
       Mem.valid_block m_ff b_pf ->
       Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> bm /\ b <> b_ip /\ ~ is_sc_counter_sym ge b) m m_ff ->
       eval_funcall function_entry2 ge m_ff (Internal SC.f_find_floor)
         [vx_f; vy_f; vz_f; Vptr b_pf Ptrofs.zero] t_ff m_ff' v_ff ->
       exists fh, v_ff = Vsingle fh /\ f32_fin fh /\ (f32_R fh <= floorCap)%R) ->
    eval_funcall function_entry2 ge m (Internal MS.f_perform_ground_quarter_step)
      [Vptr bm Ptrofs.zero; Vptr b_ip Ptrofs.zero] t mq vq ->
    t = E0 /\ Mem.valid_block mq bm /\
    Mem.unchanged_on (fun b o => Mem.valid_block m b /\ b <> b_ip /\ ~ is_sc_counter_sym ge b /\
      (b <> bm \/ o < 4 \/ (8 <= o < 60) \/ (72 <= o < 96) \/ (100 <= o < 104) \/ (108 <= o < 112) \/ 116 <= o)) m mq /\
    Mem.load Mint32 mq bm 12 = Some (Vint act) /\
    Mem.load Mfloat32 mq bm 72 = Some (Vsingle vx) /\
    Mem.load Mfloat32 mq bm 80 = Some (Vsingle vz) /\
    (Mem.unchanged_on (fun b o => b = bm /\ 104 <= o < 108) m mq \/
     exists m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff v_fl,
       ~ Mem.valid_block m b_pf /\
       Mem.valid_block m_ff b_pf /\
       Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> bm /\ b <> b_ip /\ ~ is_sc_counter_sym ge b) m m_ff /\
       eval_funcall function_entry2 ge m_ff (Internal SC.f_find_floor)
         [vx_f; vy_f; vz_f; Vptr b_pf Ptrofs.zero] t_ff m_ff' v_ff /\
       Mem.load Mptr m_ff' b_pf 0 = Some v_fl /\
       v_fl <> Vnullptr /\
       Mem.load Mptr mq bm 104 = Some (Val.load_result Mptr v_fl)) /\
    exists px' py' pz',
      Mem.load Mfloat32 mq bm 60 = Some (Vsingle px') /\
      Mem.load Mfloat32 mq bm 64 = Some (Vsingle py') /\
      Mem.load Mfloat32 mq bm 68 = Some (Vsingle pz') /\
      (py' = py \/ (f32_fin py' /\ (f32_R py' <= floorCap)%R)) /\
      (f32_fin py -> f32_fin py' /\ (f32_R py' <= Rmax (f32_R py) floorCap)%R).
Proof.
  intros lp m bm b_ip b_nc act px py pz vx vz floorCap t mq vq
    Hcore ge Hnb_ge Hip_bm Hvb_bm Hvb_ip Hvb_nc Hbm_nsc Hip_nsc Hsym_nc
    Hpx Hpy Hpz Hvx Hvz Hact Hnshell [x0 Hip0] Hip1 [z0 Hip2] Hff_cap Hfc.
  pose proof (OpPerformStepLoops.linked_core_preserves_perform_step_loops lp Hcore) as (_ & Hce & _).
  destruct ocs_ident_eq as (Hid_rwr & Hid_ff & Hid_vfc & Hid_fwl & Hid_vc & Hid_vs & _).
  destruct (ocs_core_resolves lp Hcore) as ((b_rwr & Hsym_rwr & Hfd_rwr) & (b_vc & Hsym_vc & Hfd_vc) & (b_vs & Hsym_vs & Hfd_vs) & _).
  destruct (JRBLinkCore.jrb_core_resolves_find_floor lp Hcore) as (b_ff & Hsym_ff & Hfd_ff).
  destruct (JRBLinkCore.jrb_core_resolves_vec3f_find_ceil lp Hcore) as (b_vfc & Hsym_vfc & Hfd_vfc).
  destruct (JRBLinkCore.jrb_core_resolves_find_water_level lp Hcore) as (b_fwl & Hsym_fwl & Hfd_fwl).
  rewrite Genv.find_funct_find_funct_ptr in Hfd_ff, Hfd_vfc, Hfd_fwl.
  fold ge in Hsym_rwr, Hfd_rwr, Hsym_vc, Hfd_vc, Hsym_vs, Hfd_vs, Hsym_ff, Hfd_ff, Hsym_vfc, Hfd_vfc, Hsym_fwl, Hfd_fwl.
  assert (Hip_nc : b_nc <> b_ip) by (intros ->; exact (Hip_nsc (ex_intro _ SC._gNumCalls (conj Hsym_nc (or_introl eq_refl))))).
  assert (Ho_zero12 : Ptrofs.unsigned Ptrofs.zero + 12 <= Ptrofs.modulus)
    by (rewrite Ptrofs.unsigned_zero; change Ptrofs.modulus with 4294967296; lia).
  inv Hfc; match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [fn_params fn_temps MS.f_perform_ground_quarter_step create_undef_temps bind_parameter_temps] in Hb; inv Hb end.
  match goal with Ha : alloc_variables _ _ _ _ ?e1 ?m1 |- _ =>
    assert (Hal_copy : alloc_variables ge empty_env m (fn_vars MS.f_perform_ground_quarter_step) e1 m1) by exact Ha;
    cbn [fn_vars MS.f_perform_ground_quarter_step] in Ha;
    inv Ha; match goal with Ha2 : alloc_variables _ _ _ _ _ _ |- _ => inv Ha2;
      match goal with Ha3 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha3 end end end.
  lazymatch goal with
  | Ha1 : Mem.alloc m _ _ = (?m1, ?b_cl),
    Ha2 : Mem.alloc ?m1 _ _ = (?m2, ?b_fl) |- _ =>
    assert (Hfr_cl : ~ Mem.valid_block m b_cl) by (eapply Mem.fresh_block_alloc; exact Ha1);
    assert (Hfr_fl : ~ Mem.valid_block m b_fl) by (intros Hv; eapply Mem.fresh_block_alloc; [exact Ha2 | eapply Mem.valid_block_alloc; [exact Ha1 | exact Hv]]);
    assert (Hvb_nc2 : Mem.valid_block m2 b_nc)
      by (eapply Mem.valid_block_alloc; [exact Ha2 | eapply Mem.valid_block_alloc; [exact Ha1 | exact Hvb_nc]]);
    assert (Hvb_ip2 : Mem.valid_block m2 b_ip)
      by (eapply Mem.valid_block_alloc; [exact Ha2 | eapply Mem.valid_block_alloc; [exact Ha1 | exact Hvb_ip]]);
    assert (Hvb_fl2 : Mem.valid_block m2 b_fl) by (eapply Mem.valid_new_block; exact Ha2);
    assert (Hfl_cl : b_fl <> b_cl)
      by (intros ->; eapply Mem.fresh_block_alloc; [exact Ha2 | eapply Mem.valid_new_block; exact Ha1]);
    pose proof (Mem.unchanged_on_trans _ _ _ _
                  (Mem.alloc_unchanged_on (fun _ _ => True) _ _ _ _ _ Ha1)
                  (Mem.alloc_unchanged_on (fun _ _ => True) _ _ _ _ _ Ha2)) as Hu_al;
    rename b_cl into bcl; rename b_fl into bfl; rename m2 into m_al end.
  assert (Hfl_ip : bfl <> b_ip) by (intros ->; exact (Hfr_fl Hvb_ip)).
  assert (Hfl_bm : bfl <> bm) by (intros ->; exact (Hfr_fl Hvb_bm)).
  assert (Hcl_ip : bcl <> b_ip) by (intros ->; exact (Hfr_cl Hvb_ip)).
  assert (Hfl_gl : forall id, Genv.find_symbol ge id = Some bfl -> id <> SC._gNumCalls)
    by (intros id Hs; exfalso; apply Hfr_fl; unfold Mem.valid_block; eapply Plt_Ple_trans; [eapply Genv.genv_symb_range; exact Hs | exact Hnb_ge]).
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body MS.f_perform_ground_quarter_step) _ _ _ _ |- _ =>
    cbn [fn_body MS.f_perform_ground_quarter_step] in Hx end.
  (* 1. lowerWall = resolve_and_return_wall_collisions(nextPos, 30.0f, 24.0f) *)
  OpMarioStep.step_seq_na.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MS._t'1) _ _) (Sset MS._lowerWall _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'1) _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with He : eval_expr _ _ _ _ (Evar MS._resolve_and_return_wall_collisions _) _ |- _ => rewrite Hid_rwr in He end.
  aqb_resolve_call M._resolve_and_return_wall_collisions Hsym_rwr Hfd_rwr.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  match goal with He : eval_expr _ _ _ _ (Etempvar MS._nextPos _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He; repeat (rewrite PTree.gso in He by (intro H_; discriminate H_)); rewrite PTree.gss in He; inv He end.
  ocs_inv_eexpr; cks_clean_cast.
  assert (Lip0_a : Mem.loadv Mfloat32 m_al (Vptr b_ip (Ptrofs.add Ptrofs.zero (Ptrofs.repr 0))) = Some (Vsingle x0))
    by (cbn [Mem.loadv]; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); eapply Mem.load_unchanged_on; [exact Hu_al | intros; exact I | exact Hip0]).
  assert (Lip1_a : Mem.loadv Mfloat32 m_al (Vptr b_ip (Ptrofs.add Ptrofs.zero (Ptrofs.repr 4))) = Some (Vsingle py))
    by (cbn [Mem.loadv]; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); eapply Mem.load_unchanged_on; [exact Hu_al | intros; exact I | exact Hip1]).
  assert (Lip2_a : Mem.loadv Mfloat32 m_al (Vptr b_ip (Ptrofs.add Ptrofs.zero (Ptrofs.repr 8))) = Some (Vsingle z0))
    by (cbn [Mem.loadv]; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); eapply Mem.load_unchanged_on; [exact Hu_al | intros; exact I | exact Hip2]).
  match goal with Hfc_l : eval_funcall _ _ m_al (Internal M.f_resolve_and_return_wall_collisions) _ _ ?ml _ |- _ =>
    destruct (op_rwr_preserves_y lp m_al b_ip Ptrofs.zero x0 py z0 _ _ b_nc _ ml _
                Hcore Ho_zero12 Hip_nc Hvb_nc2 Hsym_nc Lip0_a Lip1_a Lip2_a Hfc_l)
      as (-> & Hu_l & x_l & z_l & Ll0 & Ll1 & Ll2); rename ml into m_l end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._lowerWall _) _ _ _ _ |- _ => inv Hs end.
  match type of Hu_l with Mem.unchanged_on _ m_al ?ml_c => rename ml_c into m_l end.
  (* 2. upperWall = resolve_and_return_wall_collisions(nextPos, 60.0f, 50.0f) *)
  OpMarioStep.step_seq_na.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MS._t'2) _ _) (Sset MS._upperWall _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'2) _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with He : eval_expr _ _ _ _ (Evar MS._resolve_and_return_wall_collisions _) _ |- _ => rewrite Hid_rwr in He end.
  aqb_resolve_call M._resolve_and_return_wall_collisions Hsym_rwr Hfd_rwr.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  match goal with He : eval_expr _ _ _ _ (Etempvar MS._nextPos _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He; cbn [set_opttemp] in He; repeat (rewrite PTree.gso in He by (intro H_; discriminate H_)); rewrite PTree.gss in He; inv He end.
  ocs_inv_eexpr; cks_clean_cast.
  assert (Hvb_nc_l : Mem.valid_block m_l b_nc) by (eapply Mem.valid_block_unchanged_on; [exact Hu_l | exact Hvb_nc2]).
  match goal with Hfc_u : eval_funcall _ _ m_l (Internal M.f_resolve_and_return_wall_collisions) _ _ ?mu _ |- _ =>
    destruct (op_rwr_preserves_y lp m_l b_ip Ptrofs.zero x_l py z_l _ _ b_nc _ mu _
                Hcore Ho_zero12 Hip_nc Hvb_nc_l Hsym_nc Ll0 Ll1 Ll2 Hfc_u)
      as (-> & Hu_u & x_u & z_u & Lu0 & Lu1 & Lu2); rename mu into m_u end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._upperWall _) _ _ _ _ |- _ => inv Hs end.
  (* 3. find_floor + cap *)
  OpMarioStep.step_seq_na.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'24 _) _) (Sset MS._floorHeight _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'24 _) _) _ _ _ _ |- _ =>
      inv H1; [match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'25 _) _) _ _ _ _ |- _ =>
        inv H2; [match goal with H3 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'26 _) _) _ _ _ _ |- _ =>
          inv H3; [match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end
                  | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end
                | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end
              | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end] end.
  repeat (match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end).
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'3) _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with He : eval_expr _ _ _ _ (Evar MS._find_floor _) _ |- _ => rewrite Hid_ff in He end.
  aqb_resolve_call SC._find_floor Hsym_ff Hfd_ff.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  match goal with He : eval_expr _ _ _ _ (Eaddrof (Evar MS._floor _) _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end];
    match goal with Hl : eval_lvalue _ _ _ _ (Evar MS._floor _) _ _ _ |- _ =>
      inv Hl; [rewrite PTree.gss in *; match goal with E : Some (?b1, _) = Some (?b2, _) |- _ => assert (b2 = b1) as -> by congruence; clear E end
              | rewrite PTree.gss in *; discriminate] end end.
  cks_clean_cast.
  match goal with Hfc_ff : eval_funcall _ _ ?mu_c (Internal SC.f_find_floor) _ _ ?mff ?vff |- _ =>
    rename mu_c into m_u;
    assert (Hu_m_u : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> bm /\ b <> b_ip /\ ~ is_sc_counter_sym ge b) m m_u);
    [ eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_al | intros; exact I] |];
      eapply Mem.unchanged_on_trans;
        [eapply Mem.unchanged_on_implies; [exact Hu_l | intros b0 _ (_ & _ & Hne & Hnsc) _; split; [exact Hne | intros ->; exact (Hnsc (ex_intro _ SC._gNumCalls (conj Hsym_nc (or_introl eq_refl))))]]
        | eapply Mem.unchanged_on_implies; [exact Hu_u | intros b0 _ (_ & _ & Hne & Hnsc) _; split; [exact Hne | intros ->; exact (Hnsc (ex_intro _ SC._gNumCalls (conj Hsym_nc (or_introl eq_refl))))]]]
    | ];
    assert (Hvb_fl_u : Mem.valid_block m_u bfl)
      by (eapply Mem.valid_block_unchanged_on; [exact Hu_u | eapply Mem.valid_block_unchanged_on; [exact Hu_l | exact Hvb_fl2]]);
    destruct (Hff_cap m_u _ _ _ bfl _ mff vff Hfr_fl Hvb_fl_u Hu_m_u Hfc_ff) as (fh & -> & Hfh_fin & Hfh_cap);
    destruct (CWS.op_find_floor_writes_only lp m_u _ _ _ bfl Ptrofs.zero _ mff _ Hcore Hfc_ff) as (-> & Hu_ff);
    rename mff into m_ff end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._floorHeight _) _ _ _ _ |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Etempvar MS._t'3 _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He; cbn [set_opttemp] in He; rewrite PTree.gss in He; inv He end.
  match type of Hu_ff with Mem.unchanged_on _ m_u ?mff_c => rename mff_c into m_ff end.
  (* 4. vec3f_find_ceil *)
  OpMarioStep.step_seq_na.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MS._t'4) _ _) (Sset MS._ceilHeight _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'4) _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with He : eval_expr _ _ _ _ (Evar MS._vec3f_find_ceil _) _ |- _ => rewrite Hid_vfc in He end.
  aqb_resolve_call M._vec3f_find_ceil Hsym_vfc Hfd_vfc.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  match goal with He : eval_expr _ _ _ _ (Etempvar MS._nextPos _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He; cbn [set_opttemp] in He; repeat (rewrite PTree.gso in He by (intro H_; discriminate H_)); rewrite PTree.gss in He; inv He end.
  match goal with He : eval_expr _ _ _ _ (Etempvar MS._floorHeight _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He; rewrite PTree.gss in He; inv He end.
  match goal with He : eval_expr _ _ _ _ (Eaddrof (Evar MS._ceil _) _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end];
    match goal with Hl : eval_lvalue _ _ _ _ (Evar MS._ceil _) _ _ _ |- _ =>
      inv Hl; [rewrite PTree.gso in * by (intro H_; discriminate H_); rewrite PTree.gss in *;
               match goal with E : Some (?b1, _) = Some (?b2, _) |- _ => assert (b2 = b1) as -> by congruence; clear E end
              | rewrite PTree.gso in * by (intro H_; discriminate H_); rewrite PTree.gss in *; discriminate] end end.
  cks_clean_cast.
  assert (Hvb_ip_u : Mem.valid_block m_u b_ip)
    by (eapply Mem.valid_block_unchanged_on; [exact Hu_u | eapply Mem.valid_block_unchanged_on; [exact Hu_l | exact Hvb_ip2]]).
  assert (Hvb_ip_ff : Mem.valid_block m_ff b_ip) by (eapply Mem.valid_block_unchanged_on; [exact Hu_ff | exact Hvb_ip_u]).
  assert (Hip_gl : forall sym, Genv.find_symbol ge sym = Some b_ip ->
            sym <> SC._gNumCalls /\ sym <> SC._gNumFindFloorMisses /\ sym <> SC._gFindFloorIncludeSurfaceIntangible)
    by (intros sym Hs; split; [intros ->; apply Hip_nsc; exists SC._gNumCalls; split; [exact Hs | left; reflexivity]
                             | split; [intros ->; apply Hip_nsc; exists SC._gNumFindFloorMisses; split; [exact Hs | right; left; reflexivity]
                                      | intros ->; apply Hip_nsc; exists SC._gFindFloorIncludeSurfaceIntangible; split; [exact Hs | right; right; reflexivity]]]).
  assert (Lip0_ff : Mem.load Mfloat32 m_ff b_ip 0 = Some (Vsingle x_u))
    by (eapply Mem.load_unchanged_on; [exact Hu_ff | intros; split; [exact Hvb_ip_u | split; [exact (not_eq_sym Hfl_ip) | exact Hip_gl]] | cbn [Mem.loadv] in Lu0; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Lu0 by (change Ptrofs.max_unsigned with 4294967295; lia); exact Lu0]).
  assert (Lip1_ff : Mem.load Mfloat32 m_ff b_ip 4 = Some (Vsingle py))
    by (eapply Mem.load_unchanged_on; [exact Hu_ff | intros; split; [exact Hvb_ip_u | split; [exact (not_eq_sym Hfl_ip) | exact Hip_gl]] | cbn [Mem.loadv] in Lu1; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Lu1 by (change Ptrofs.max_unsigned with 4294967295; lia); exact Lu1]).
  assert (Lip2_ff : Mem.load Mfloat32 m_ff b_ip 8 = Some (Vsingle z_u))
    by (eapply Mem.load_unchanged_on; [exact Hu_ff | intros; split; [exact Hvb_ip_u | split; [exact (not_eq_sym Hfl_ip) | exact Hip_gl]] | cbn [Mem.loadv] in Lu2; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Lu2 by (change Ptrofs.max_unsigned with 4294967295; lia); exact Lu2]).
  match goal with Hfc_v : eval_funcall _ _ m_ff (Internal M.f_vec3f_find_ceil) _ _ ?mv _ |- _ =>
    destruct (CSH.op_vec3f_find_ceil_to_find_ceil lp m_ff b_ip 0 fh bcl Ptrofs.zero x_u z_u _ mv _ Hcore ltac:(lia) Lip0_ff Lip2_ff Hfc_v)
      as (m_al_f & m_fc & b_fil & Hal_f & Hfr_f & Hfc_c); rename mv into m_vfc end.
  destruct (CWS.op_find_ceil_writes_only lp m_al_f _ _ _ bcl Ptrofs.zero _ m_fc _ Hcore Hfc_c) as (-> & Hu_fc).
  assert (Hu_vfc : Mem.unchanged_on (fun b _ => Mem.valid_block m_ff b /\ b <> bcl /\
            (forall id, Genv.find_symbol ge id = Some b -> id <> SC._gNumCalls)) m_ff m_vfc).
  { eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact Hal_f |].
    eapply Mem.unchanged_on_trans;
      [eapply Mem.unchanged_on_implies; [exact Hu_fc | intros b _ (Hvb & Hne & Hgl) _; split; [eapply Mem.valid_block_alloc; [exact Hal_f | exact Hvb] | split; [exact Hne | exact Hgl]]] |].
    eapply CSH.cks_free_single_env_unch; [exact Hfr_f | intros _ (Hvb & _); eapply Mem.fresh_block_alloc; [exact Hal_f | exact Hvb]]. }
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._ceilHeight _) _ _ _ _ |- _ => inv Hs end.
  (* 5. find_water_level *)
  OpMarioStep.step_seq_na.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'22 _) _) (Sset MS._waterLevel _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'22 _) _) _ _ _ _ |- _ =>
      inv H1; [match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'23 _) _) _ _ _ _ |- _ =>
        inv H2; [match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end
                | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end
              | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end] end.
  repeat (match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end).
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'5) _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with He : eval_expr _ _ _ _ (Evar MS._find_water_level _) _ |- _ => rewrite Hid_fwl in He end.
  aqb_resolve_call SC._find_water_level Hsym_fwl Hfd_fwl.
  match goal with Hfc_w : eval_funcall _ _ ?mv_c (Internal SC.f_find_water_level) _ _ _ _ |- _ =>
    destruct (CWS.op_find_water_level_pure ge mv_c _ _ _ _ Hfc_w) as [-> ->] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._waterLevel _) _ _ _ _ |- _ => inv Hs end.
  match type of Hu_vfc with Mem.unchanged_on _ m_ff ?mv_c => rename mv_c into m_vfc end.
  assert (Hu_al_vfc : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_ip /\ ~ is_sc_counter_sym ge b) m_al m_vfc).
  { eapply Mem.unchanged_on_trans;
      [eapply Mem.unchanged_on_implies; [exact Hu_l | intros b o (Hvb & Hne & Hnsc) _; split; [exact Hne | intros ->; exact (Hnsc (ex_intro _ SC._gNumCalls (conj Hsym_nc (or_introl eq_refl))))]] |].
    eapply Mem.unchanged_on_trans;
      [eapply Mem.unchanged_on_implies; [exact Hu_u | intros b o (Hvb & Hne & Hnsc) _; split; [exact Hne | intros ->; exact (Hnsc (ex_intro _ SC._gNumCalls (conj Hsym_nc (or_introl eq_refl))))]] |].
    eapply Mem.unchanged_on_trans;
      [eapply Mem.unchanged_on_implies; [exact Hu_ff | intros b o (Hvb & Hne & Hnsc) Hvb_u; split;
        [exact Hvb_u
        | split; [intros ->; exact (Hfr_fl Hvb)
        | intros sym Hs; split; [intros ->; apply Hnsc; exists SC._gNumCalls; split; [exact Hs | left; reflexivity]
                               | split; [intros ->; apply Hnsc; exists SC._gNumFindFloorMisses; split; [exact Hs | right; left; reflexivity]
                                        | intros ->; apply Hnsc; exists SC._gFindFloorIncludeSurfaceIntangible; split; [exact Hs | right; right; reflexivity]]]]]] |].
    eapply Mem.unchanged_on_implies; [exact Hu_vfc | intros b o (Hvb & Hne & Hnsc) Hvb_ff; split;
      [exact Hvb_ff
      | split; [intros ->; exact (Hfr_cl Hvb)
      | intros sym Hs ->; apply Hnsc; exists SC._gNumCalls; split; [exact Hs | left; reflexivity]]]]. }
  assert (Hu_m_vfc : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_ip /\ ~ is_sc_counter_sym ge b) m m_vfc)
    by (eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_al | intros; exact I] | exact Hu_al_vfc]).
  assert (Lip0_5 : Mem.load Mfloat32 m_vfc b_ip 0 = Some (Vsingle x_u))
    by (eapply Mem.load_unchanged_on; [exact Hu_vfc | intros; split; [exact Hvb_ip_ff | split; [exact (not_eq_sym Hcl_ip) | intros sym Hs; exact (proj1 (Hip_gl sym Hs))]] | exact Lip0_ff]).
  assert (Lip1_5 : Mem.load Mfloat32 m_vfc b_ip 4 = Some (Vsingle py))
    by (eapply Mem.load_unchanged_on; [exact Hu_vfc | intros; split; [exact Hvb_ip_ff | split; [exact (not_eq_sym Hcl_ip) | intros sym Hs; exact (proj1 (Hip_gl sym Hs))]] | exact Lip1_ff]).
  assert (Lip2_5 : Mem.load Mfloat32 m_vfc b_ip 8 = Some (Vsingle z_u))
    by (eapply Mem.load_unchanged_on; [exact Hu_vfc | intros; split; [exact Hvb_ip_ff | split; [exact (not_eq_sym Hcl_ip) | intros sym Hs; exact (proj1 (Hip_gl sym Hs))]] | exact Lip2_ff]).
  (* 6. m->wall = upperWall *)
  OpMarioStep.step_seq_na.
  match goal with Has : exec_stmt _ _ _ _ _ (Sassign (Efield _ MS._wall _) _) _ _ _ _ |- _ =>
    destruct OpMarioStep.ms_offsets_exact as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hwo & _);
    eapply (ocs_m_field_assign_unch _ _ _ _ bm MS._wall _ Mptr 96) in Has;
      [destruct Has as (-> & _ & -> & Hu_w)
      | exact Hce | cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss | exact Hwo | reflexivity | lia] end.
  match type of Hu_w with Mem.unchanged_on _ m_vfc ?mw_c => rename mw_c into m_w end.
  assert (Hvb_bm_w : Mem.valid_block m_w bm)
    by (eapply Mem.valid_block_unchanged_on; [exact Hu_w | eapply Mem.valid_block_unchanged_on; [exact Hu_m_vfc | exact Hvb_bm]]).
  assert (Hpx_w : Mem.load Mfloat32 m_w bm 60 = Some (Vsingle px))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_m_vfc | intros; split; [exact Hvb_bm | split; [exact (not_eq_sym Hip_bm) | exact Hbm_nsc]] | exact Hpx]]).
  assert (Hpy_w : Mem.load Mfloat32 m_w bm 64 = Some (Vsingle py))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_m_vfc | intros; split; [exact Hvb_bm | split; [exact (not_eq_sym Hip_bm) | exact Hbm_nsc]] | exact Hpy]]).
  assert (Hpz_w : Mem.load Mfloat32 m_w bm 68 = Some (Vsingle pz))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_m_vfc | intros; split; [exact Hvb_bm | split; [exact (not_eq_sym Hip_bm) | exact Hbm_nsc]] | exact Hpz]]).
  assert (Hvx_w : Mem.load Mfloat32 m_w bm 72 = Some (Vsingle vx))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_m_vfc | intros; split; [exact Hvb_bm | split; [exact (not_eq_sym Hip_bm) | exact Hbm_nsc]] | exact Hvx]]).
  assert (Hvz_w : Mem.load Mfloat32 m_w bm 80 = Some (Vsingle vz))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_m_vfc | intros; split; [exact Hvb_bm | split; [exact (not_eq_sym Hip_bm) | exact Hbm_nsc]] | exact Hvz]]).
  assert (Hact_w : Mem.load Mint32 m_w bm 12 = Some (Vint act))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_m_vfc | intros; split; [exact Hvb_bm | split; [exact (not_eq_sym Hip_bm) | exact Hbm_nsc]] | exact Hact]]).
  assert (Lip0_w : Mem.load Mfloat32 m_w b_ip 0 = Some (Vsingle x_u))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros; left; exact Hip_bm | exact Lip0_5]).
  assert (Lip1_w : Mem.load Mfloat32 m_w b_ip 4 = Some (Vsingle py))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros; left; exact Hip_bm | exact Lip1_5]).
  assert (Lip2_w : Mem.load Mfloat32 m_w b_ip 8 = Some (Vsingle z_u))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros; left; exact Hip_bm | exact Lip2_5]).
  assert (Hvb_fl_ff : Mem.valid_block m_ff bfl)
    by (eapply Mem.valid_block_unchanged_on; [exact Hu_ff | eapply Mem.valid_block_unchanged_on; [exact Hu_u | eapply Mem.valid_block_unchanged_on; [exact Hu_l | exact Hvb_fl2]]]).
  assert (Hu_ff_w_bfl : Mem.unchanged_on (fun b _ => b = bfl) m_ff m_w).
  { eapply Mem.unchanged_on_trans;
      [eapply Mem.unchanged_on_implies; [exact Hu_vfc | intros b0 _ -> _; split; [exact Hvb_fl_ff | split; [exact Hfl_cl | exact Hfl_gl]]]
      | eapply Mem.unchanged_on_implies; [exact Hu_w | intros b0 o0 -> _; left; exact Hfl_bm]]. }
  set (P_out := fun b o => b <> b_ip /\ ~ is_sc_counter_sym ge b /\
         (b <> bm \/ o < 4 \/ (8 <= o < 60) \/ (72 <= o < 96) \/ (100 <= o < 104) \/ (108 <= o < 112) \/ 116 <= o)).
  lazymatch goal with Hfr_main : Mem.free_list ?m_end_var (blocks_of_env ge ?e_fr) = Some mq |- _ =>
    assert (Hfin : forall m_e px' py' pz',
      Mem.unchanged_on (fun b o => Mem.valid_block m b /\ P_out b o) m_w m_e ->
      Mem.free_list m_e (blocks_of_env ge e_fr) = Some mq ->
      Mem.load Mfloat32 m_e bm 60 = Some (Vsingle px') ->
      Mem.load Mfloat32 m_e bm 64 = Some (Vsingle py') ->
      Mem.load Mfloat32 m_e bm 68 = Some (Vsingle pz') ->
      (py' = py \/ py' = fh) ->
      (Mem.unchanged_on (fun b o => b = bm /\ 104 <= o < 108) m_w m_e \/
       exists v_fl, Mem.load Mptr m_w bfl 0 = Some v_fl /\ v_fl <> Vnullptr /\
         Mem.load Mptr m_e bm 104 = Some (Val.load_result Mptr v_fl)) ->
      E0 = E0 /\ Mem.valid_block mq bm /\
      Mem.unchanged_on (fun b o => Mem.valid_block m b /\ P_out b o) m mq /\
      Mem.load Mint32 mq bm 12 = Some (Vint act) /\
      Mem.load Mfloat32 mq bm 72 = Some (Vsingle vx) /\
      Mem.load Mfloat32 mq bm 80 = Some (Vsingle vz) /\
      (Mem.unchanged_on (fun b o => b = bm /\ 104 <= o < 108) m mq \/
       exists m_ff0 vx_f vy_f vz_f b_pf t_ff m_ff' v_ff v_fl,
         ~ Mem.valid_block m b_pf /\
         Mem.valid_block m_ff0 b_pf /\
         Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> bm /\ b <> b_ip /\ ~ is_sc_counter_sym ge b) m m_ff0 /\
         eval_funcall function_entry2 ge m_ff0 (Internal SC.f_find_floor)
           [vx_f; vy_f; vz_f; Vptr b_pf Ptrofs.zero] t_ff m_ff' v_ff /\
         Mem.load Mptr m_ff' b_pf 0 = Some v_fl /\
         v_fl <> Vnullptr /\
         Mem.load Mptr mq bm 104 = Some (Val.load_result Mptr v_fl)) /\
      exists px'' py'' pz'',
        Mem.load Mfloat32 mq bm 60 = Some (Vsingle px'') /\
        Mem.load Mfloat32 mq bm 64 = Some (Vsingle py'') /\
        Mem.load Mfloat32 mq bm 68 = Some (Vsingle pz'') /\
        (py'' = py \/ (f32_fin py'' /\ (f32_R py'' <= floorCap)%R)) /\
        (f32_fin py -> f32_fin py'' /\ (f32_R py'' <= Rmax (f32_R py) floorCap)%R)) end.
  { intros m_e px' py' pz' Hu_e Hfr_e Lpx_e Lpy_e Lpz_e Hpy_case Hfl_case.
    assert (Hu_all : Mem.unchanged_on (fun b o => Mem.valid_block m b /\ P_out b o) m mq).
    { eapply CWS.alloc_free_fresh_unchanged_list with (e_in := empty_env) (m := m) (m_al := m_al) (vars := fn_vars MS.f_perform_ground_quarter_step);
        [intros id b0 ty0 Hg; rewrite PTree.gempty in Hg; discriminate Hg | exact Hal_copy | | exact Hfr_e].
      eapply Mem.unchanged_on_trans;
        [eapply Mem.unchanged_on_implies; [exact Hu_al_vfc | intros b o (Hvb & Hne & Hnsc & _) _; split; [exact Hvb | split; [exact Hne | exact Hnsc]]] |].
      eapply Mem.unchanged_on_trans;
        [eapply Mem.unchanged_on_implies; [exact Hu_w | intros b o (_ & _ & _ & Hrng) _; cbv [size_chunk Mptr Archi.ptr64]; destruct Hrng as [Hne | Hrng]; [left; exact Hne | right; lia]] | exact Hu_e]. }
    assert (Hu_fr_bm : Mem.unchanged_on (fun b _ => b = bm) m_e mq).
    { eapply free_list_unchanged_P; [| exact Hfr_e].
      intros b0 lo hi Hin _ ->.
      unfold blocks_of_env in Hin; apply list_in_map_inv in Hin as [[id [b1 ty1]] [Heq Hin_e]]; inv Heq.
      apply PTree.elements_complete in Hin_e.
      repeat (rewrite PTree.gsspec in Hin_e; destruct (peq _ _); [inv Hin_e; first [exact (Hfr_fl Hvb_bm) | exact (Hfr_cl Hvb_bm)] |]).
      rewrite PTree.gempty in Hin_e; discriminate Hin_e. }
    split; [reflexivity | split; [eapply Mem.valid_block_unchanged_on; [exact Hu_fr_bm | eapply Mem.valid_block_unchanged_on; [exact Hu_e | exact Hvb_bm_w]] |]].
    split; [exact Hu_all |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_all | intros i Hi; cbn [size_chunk] in Hi; split; [exact Hvb_bm | unfold P_out; split; [exact (not_eq_sym Hip_bm) | split; [exact Hbm_nsc | right; lia]]] | exact Hact] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_all | intros i Hi; cbn [size_chunk] in Hi; split; [exact Hvb_bm | unfold P_out; split; [exact (not_eq_sym Hip_bm) | split; [exact Hbm_nsc | right; lia]]] | exact Hvx] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_all | intros i Hi; cbn [size_chunk] in Hi; split; [exact Hvb_bm | unfold P_out; split; [exact (not_eq_sym Hip_bm) | split; [exact Hbm_nsc | right; lia]]] | exact Hvz] |].
    split.
    { destruct Hfl_case as [Hu_fl_w | (v_fl & Lfl_w & Hvfl_nn & Lfl_e)].
      - left.
        eapply Mem.unchanged_on_trans;
          [eapply Mem.unchanged_on_implies; [exact Hu_m_vfc | intros b0 o0 [-> Ho] _; split; [exact Hvb_bm | split; [exact (not_eq_sym Hip_bm) | exact Hbm_nsc]]] |].
        eapply Mem.unchanged_on_trans;
          [eapply Mem.unchanged_on_implies; [exact Hu_w | intros b0 o0 [-> Ho] _; cbv [size_chunk Mptr Archi.ptr64]; right; lia] |].
        eapply Mem.unchanged_on_trans; [exact Hu_fl_w |].
        eapply Mem.unchanged_on_implies; [exact Hu_fr_bm | intros b0 o0 [-> _] _; reflexivity].
      - right.
        match goal with Hfc_ff : eval_funcall _ _ m_u (Internal SC.f_find_floor) [?vx_f; ?vy_f; ?vz_f; Vptr bfl Ptrofs.zero] _ m_ff _ |- _ =>
          exists m_u, vx_f, vy_f, vz_f, bfl, E0, m_ff, (Vsingle fh), v_fl;
          split; [exact Hfr_fl | split; [exact Hvb_fl_u | split; [exact Hu_m_u | split; [exact Hfc_ff |]]]] end.
        split.
        { destruct (Mem.load Mptr m_ff bfl 0) as [v0_ff|] eqn:L0.
          - pose proof (Mem.load_unchanged_on _ _ _ _ _ _ _ Hu_ff_w_bfl ltac:(intros; reflexivity) L0) as L0w.
            congruence.
          - exfalso.
            assert (Hva_w : Mem.valid_access m_w Mptr bfl 0 Readable) by (eapply Mem.load_valid_access; exact Lfl_w).
            assert (Hva_ff : Mem.valid_access m_ff Mptr bfl 0 Readable).
            { destruct Hva_w as [Hp Hal_p]; split; [intros o Ho; eapply (proj2 (Mem.unchanged_on_perm _ _ _ Hu_ff_w_bfl bfl o Cur Readable eq_refl Hvb_fl_ff)); exact (Hp o Ho) | exact Hal_p]. }
            destruct (Mem.valid_access_load m_ff Mptr bfl 0 Hva_ff) as [v0_ff Lv0]; congruence. }
        split; [exact Hvfl_nn |].
        eapply Mem.load_unchanged_on; [exact Hu_fr_bm | intros; reflexivity | exact Lfl_e]. }
    exists px', py', pz'; split; [eapply Mem.load_unchanged_on; [exact Hu_fr_bm | intros; reflexivity | exact Lpx_e] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_fr_bm | intros; reflexivity | exact Lpy_e] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_fr_bm | intros; reflexivity | exact Lpz_e] |].
    destruct Hpy_case as [-> | ->]; split.
    - left; reflexivity.
    - intro Hfy; split; [exact Hfy | apply Rmax_l].
    - right; split; assumption.
    - intros _; split; [exact Hfh_fin | eapply Rle_trans; [exact Hfh_cap | apply Rmax_r]]. }
  (* 7. Exit 1: if (floor == NULL) return 2; *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'21 _) (Sifthenelse _ _ Sskip)) _) _ _ _ _ |- _ =>
    inv Hsq end.
  - match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'21 _) (Sifthenelse _ _ Sskip)) _ _ _ Out_normal |- _ =>
      inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'21 _) _ _ _ _ |- _ => inv Hs end.
    lazymatch goal with Hev : eval_expr _ _ _ ?mw (Evar MS._floor _) ?vfl |- _ =>
      pose proof (ocs_eval_local_ptr_load _ _ _ _ MS._floor bfl _ vfl ltac:(apply PTree.gss) Hev) as Hld_fl_w;
      rename vfl into v_fl end.
    lazymatch goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) Sskip) _ _ _ Out_normal |- _ =>
      inv Hif; destruct b;
      [ match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end
      | assert (Hvfl_nn : v_fl <> Vnullptr);
        [ intros ->; ocs_inv_eexpr;
          match goal with Hlk : (PTree.set MS._t'21 _ _) ! MS._t'21 = Some _ |- _ => rewrite PTree.gss in Hlk; inv Hlk end;
          try (match goal with Hcs : sem_cast _ _ _ _ = Some _ |- _ =>
                 cbn [typeof] in Hcs; unfold sem_cast, classify_cast in Hcs; cbn in Hcs; change Archi.ptr64 with false in Hcs; cbn in Hcs; inv Hcs end);
          lazymatch goal with Hsb : sem_binary_operation _ Oeq _ _ _ _ _ = Some ?vv, Hb : bool_val ?vv _ _ = Some false |- _ =>
            cbn [typeof] in Hsb, Hb; unfold Vnullptr, sem_binary_operation, sem_cmp, classify_cmp, cmp_ptr, sem_cast, classify_cast, Val.of_optbool, Val.of_bool in Hsb;
            cbn in Hsb; change Archi.ptr64 with false in Hsb; cbn in Hsb;
            replace (Int.eq Int.zero (Int.repr 0)) with true in Hsb by (vm_compute; reflexivity); cbn in Hsb; inv Hsb;
            unfold bool_val, classify_bool in Hb; cbn in Hb;
            replace (Int.eq Int.one Int.zero) with false in Hb by (vm_compute; reflexivity); cbn in Hb; discriminate Hb end
        | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end ] ] end.
    (* 8. ACT_FLAG_RIDING_SHELL -> FALSE *)
    OpMarioStep.step_seq_na.
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'20 _) (Sifthenelse _ _ _)) (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ =>
      inv Hsq; [| exfalso; match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'20 _) _) _ _ _ _ |- _ =>
        inv H1; [match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset MS._t'6 _) (Sset MS._t'6 _)) _ _ _ _ |- _ =>
                   inv Hif; destruct b; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end end
                | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end] end.
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'20 _) _) _ _ _ _ |- _ =>
      inv H1; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'20 _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Efield _ MS._action _) _ |- _ =>
      eapply OpMarioStep.eval_expr_action_load in He; [| exact Hce | cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss];
      rewrite Hact_w in He; inv He end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oand _ _ _) _ _) _ _ _ _ |- _ => inv Hif end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Oand (Etempvar MS._t'20 _) _ _) ?vv, Hb : bool_val ?vv _ _ = Some _ |- _ =>
      cbn [typeof] in Hb; eapply ocs_non_shell_false in He; [rewrite He in Hb; inv Hb | apply PTree.gss | exact Hnshell] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'6 _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr 0) tint) _ |- _ =>
      apply OpMarioStep.eval_expr_Econst_int_inv in He; subst end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar MS._t'6 _) _ Sskip) _ _ _ _ |- _ =>
      inv Hif;
      match goal with He : eval_expr _ _ _ _ (Etempvar MS._t'6 _) ?vv, Hb : bool_val ?vv _ _ = Some _ |- _ =>
        apply OpMarioStep.eval_expr_Etempvar_inv in He; rewrite PTree.gss in He; inv He;
        cbn [typeof] in Hb; unfold bool_val, classify_bool in Hb; cbn in Hb;
        replace (Int.eq (Int.repr 0) Int.zero) with true in Hb by (vm_compute; reflexivity); cbn in Hb; inv Hb end;
      match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end.
    (* 9. if (nextPos[1] > floorHeight + 100.0f) *)
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'16 _) (Sifthenelse _ _ Sskip)) _) _ _ _ _ |- _ =>
      inv Hsq end.
    + match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'16 _) (Sifthenelse _ _ Sskip)) _ _ _ Out_normal |- _ =>
        inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'16 _) _ _ _ _ |- _ => inv Hs end.
      match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ Out_normal |- _ =>
        inv Hif; destruct b;
        [ exfalso;
          match goal with Hb1 : exec_stmt _ _ _ _ _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Sreturn _))))) _ _ _ Out_normal |- _ =>
            inv Hb1; [| congruence];
            match goal with Hb2 : exec_stmt _ _ _ _ _ (Ssequence _ (Ssequence _ (Ssequence _ (Sreturn _)))) _ _ _ Out_normal |- _ =>
              inv Hb2; [| congruence];
              match goal with Hb3 : exec_stmt _ _ _ _ _ (Ssequence _ (Ssequence _ (Sreturn _))) _ _ _ Out_normal |- _ =>
                inv Hb3; [| congruence];
                match goal with Hb4 : exec_stmt _ _ _ _ _ (Ssequence _ (Sreturn _)) _ _ _ Out_normal |- _ =>
                  inv Hb4; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end | congruence] end end end end
        | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end ] end.
      (* 10. if (floorHeight + 160.0f >= ceilHeight) return 2; *)
      match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Ebinop Oge _ _ _) (Sreturn _) Sskip) _) _ _ _ _ |- _ =>
        inv Hsq end.
      * match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) Sskip) _ _ _ Out_normal |- _ =>
          inv Hif; destruct b; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end
                               | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end] end.
        (* 11. vec3f_set(m->pos, nextPos[0], floorHeight, nextPos[2]) *)
        OpMarioStep.step_seq_na.
        repeat (match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
          inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
          match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end).
        match type of Hu_w with Mem.unchanged_on _ m_vfc ?mw_c => rename mw_c into m_w end.
        match goal with He : eval_expr _ _ _ m_w (Ederef (Ebinop Oadd (Etempvar MS._nextPos _) (Econst_int (Int.repr 0) _) _) _) _ |- _ =>
          eapply (ocs_eval_ptr_idx_load _ _ _ _ MS._nextPos b_ip 0) in He;
            [cbn [Z.mul Pos.mul] in He; rewrite Lip0_w in He; inv He
            | cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss | lia] end.
        match goal with He : eval_expr _ _ _ m_w (Ederef (Ebinop Oadd (Etempvar MS._nextPos _) (Econst_int (Int.repr 2) _) _) _) _ |- _ =>
          eapply (ocs_eval_ptr_idx_load _ _ _ _ MS._nextPos b_ip 2) in He;
            [cbn [Z.mul Pos.mul] in He; rewrite Lip2_w in He; inv He
            | cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss | lia] end.
        match goal with Hc : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ _ |- _ => inv Hc end.
        match goal with He : eval_expr _ _ _ _ (Evar MS._vec3f_set _) _ |- _ => rewrite Hid_vs in He end.
        aqb_resolve_call MU._vec3f_set Hsym_vs Hfd_vs.
        repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
        match goal with He : eval_expr _ _ _ _ (Efield _ MS._pos _) _ |- _ =>
          eapply (CSL.sl_eval_m_pos_ptr _ _ _ _ bm) in He; [subst | exact Hce | cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss] end.
        match goal with He : eval_expr _ _ _ _ (Etempvar MS._t'14 _) _ |- _ =>
          apply OpMarioStep.eval_expr_Etempvar_inv in He; rewrite PTree.gso in He by (intro H_; discriminate H_); rewrite PTree.gss in He; inv He end.
        match goal with He : eval_expr _ _ _ _ (Etempvar MS._floorHeight _) _ |- _ =>
          apply OpMarioStep.eval_expr_Etempvar_inv in He; cbn [set_opttemp] in He; repeat (rewrite PTree.gso in He by (intro H_; discriminate H_)); rewrite PTree.gss in He; inv He end.
        match goal with He : eval_expr _ _ _ _ (Etempvar MS._t'15 _) _ |- _ =>
          apply OpMarioStep.eval_expr_Etempvar_inv in He; rewrite PTree.gss in He; inv He end.
        cks_clean_cast.
        match goal with Hfc_vs : eval_funcall _ _ m_w (Internal MU.f_vec3f_set) _ _ ?mvs _ |- _ =>
          destruct (ocs_vec3f_set_range _ m_w bm 60 x_u fh z_u _ mvs _ Hvb_bm_w ltac:(lia) Hfc_vs)
            as (-> & Hu_vs & Lpx_vs & Lpy_vs & Lpz_vs); cbn [Z.add] in Lpx_vs, Lpy_vs, Lpz_vs; rename mvs into m_vs end.
        OpMarioStep.step_seq_na.
        match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'13 _) (Sassign _ _)) _ _ _ _ |- _ =>
          inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'13 _) _ _ _ _ |- _ => inv Hs end.
        lazymatch goal with Hev : eval_expr _ _ _ ?mvs (Evar MS._floor _) ?v13 |- _ =>
          pose proof (ocs_eval_local_ptr_load _ _ _ _ MS._floor bfl _ v13 ltac:(apply PTree.gss) Hev) as Hld_fl_vs;
          pose proof (Mem.load_unchanged_on _ _ _ _ _ _ _ Hu_vs ltac:(intros; split; [eapply Mem.valid_block_unchanged_on; [exact Hu_ff_w_bfl | exact Hvb_fl_ff] | left; exact Hfl_bm]) Hld_fl_w) as Hld_fl_vs';
          assert (v13 = v_fl) as -> by congruence; clear Hld_fl_vs Hld_fl_vs' end.
        match goal with Has : exec_stmt _ _ _ _ _ (Sassign (Efield _ MS._floor _) _) _ _ _ _ |- _ =>
          destruct OpMarioStep.ms_offsets_exact as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hof_fl & _);
          eapply (ocs_m_ptr_field_assign_temp _ _ _ _ bm MS._floor _ 104 MS._t'13 v_fl) in Has;
            [destruct Has as (-> & _ & -> & Lfl_11 & Hu_fl)
            | exact Hce | cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss | apply PTree.gss | exact Hof_fl | exact I | lia] end.
        OpMarioStep.step_seq_na.
        match goal with Has : exec_stmt _ _ _ _ _ (Sassign (Efield _ MS._floorHeight _) _) _ _ _ _ |- _ =>
          destruct OpQuarterStepAndPlatform.ms_offsets_quarter_exact as (Hof_fh & _);
          eapply (ocs_m_f32_field_assign_temp _ _ _ _ bm MS._floorHeight 112 MS._floorHeight fh) in Has;
            [destruct Has as (-> & _ & -> & Lfh_vs & Hu_fh)
            | exact Hce
            | cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss
            | cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss
            | exact Hof_fh | lia] end.
        match goal with Htl : exec_stmt _ _ _ _ ?m_pre_t (Ssequence (Sifthenelse (Ebinop One (Etempvar MS._upperWall _) _ _) _ Sskip) (Sreturn _)) _ _ _ _ |- _ =>
          eapply (exec_air_qstep_wall_tail_preserves lp _ _ m_pre_t _ _ _ _ _ bm) in Htl;
            [destruct Htl as (-> & _ & Hu_tl & _)
            | exact Hcore
            | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gempty
            | cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss
            | vm_compute; reflexivity] end.
        repeat (rewrite E0_left in * || rewrite E0_right in *).
        match type of Hu_tl with Mem.unchanged_on _ _ ?m_end_11 =>
          assert (Hu_tail_11 : Mem.unchanged_on (fun b o => Mem.valid_block m b /\ P_out b o) m_w m_end_11) end.
        { eapply Mem.unchanged_on_trans;
            [eapply Mem.unchanged_on_implies; [exact Hu_vs | intros b o (Hvb & _ & _ & Hrng) Hvb_w; split; [exact Hvb_w | destruct Hrng as [Hne | Hrng]; [left; exact Hne | right; lia]]] |].
          eapply Mem.unchanged_on_trans;
            [eapply Mem.unchanged_on_implies; [exact Hu_fl | intros b o (_ & _ & _ & Hrng) _; cbv [size_chunk Mptr Archi.ptr64]; destruct Hrng as [Hne | Hrng]; [left; exact Hne | right; lia]] |].
          eapply Mem.unchanged_on_trans;
            [eapply Mem.unchanged_on_implies; [exact Hu_fh | intros b o (_ & _ & _ & Hrng) _; destruct Hrng as [Hne | Hrng]; [left; exact Hne | right; lia]] |].
          eapply Mem.unchanged_on_implies; [exact Hu_tl | intros b o (_ & _ & _ & Hrng) _; destruct Hrng as [Hne | Hrng]; [left; exact Hne | right; lia]]. }
        match type of Hu_vs with Mem.unchanged_on _ _ ?m_vs_c =>
        match type of Hu_tl with Mem.unchanged_on _ _ ?m_end_11 =>
          assert (Hu_pos_11 : Mem.unchanged_on (fun b o => b = bm /\ 60 <= o < 72) m_vs_c m_end_11) end end.
        { eapply Mem.unchanged_on_trans;
            [eapply Mem.unchanged_on_implies; [exact Hu_fl | intros b o [-> Ho] _; cbv [size_chunk Mptr Archi.ptr64]; right; lia] |].
          eapply Mem.unchanged_on_trans;
            [eapply Mem.unchanged_on_implies; [exact Hu_fh | intros b o [-> Ho] _; right; lia] |].
          eapply Mem.unchanged_on_implies; [exact Hu_tl | intros b o [-> Ho] _; right; lia]. }
        eapply Hfin with (px' := x_u) (py' := fh) (pz' := z_u); try eassumption;
          try (eapply Mem.load_unchanged_on; [exact Hu_pos_11 | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | assumption]);
          [right; reflexivity
          | right; exists v_fl; split; [exact Hld_fl_w | split; [exact Hvfl_nn |
              eapply Mem.load_unchanged_on; [exact Hu_tl | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; right; lia |
                eapply Mem.load_unchanged_on; [exact Hu_fh | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; right; lia | exact Lfl_11]]]]].
      * match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) Sskip) _ _ _ _ |- _ =>
          inv Hif; destruct b; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end
                               | exfalso; match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end] end.
        repeat (rewrite E0_left in * || rewrite E0_right in *).
        eapply Hfin with (px' := px) (py' := py) (pz' := pz); try eassumption; [apply Mem.unchanged_on_refl | left; reflexivity | left; apply Mem.unchanged_on_refl].
    + match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'16 _) (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ =>
        inv H1; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'16 _) _ _ _ _ |- _ => inv Hs end.
      match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ =>
        inv Hif; destruct b; [| exfalso; match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end] end.
      match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'18 _) (Sifthenelse _ _ Sskip)) _) _ _ _ _ |- _ =>
        inv Hsq end.
      * match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'18 _) (Sifthenelse _ _ Sskip)) _ _ _ Out_normal |- _ =>
          inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'18 _) _ _ _ _ |- _ => inv Hs end.
        match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) Sskip) _ _ _ Out_normal |- _ =>
          inv Hif; destruct b; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end
                               | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end] end.
        OpMarioStep.step_seq_na.
        match goal with Hc : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ _ |- _ => inv Hc end.
        match goal with He : eval_expr _ _ _ _ (Evar MS._vec3f_copy _) _ |- _ => rewrite Hid_vc in He end.
        aqb_resolve_call MU._vec3f_copy Hsym_vc Hfd_vc.
        repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
        match goal with He : eval_expr _ _ _ _ (Efield _ MS._pos _) _ |- _ =>
          eapply (CSL.sl_eval_m_pos_ptr _ _ _ _ bm) in He; [subst | exact Hce | cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss] end.
        match goal with He : eval_expr _ _ _ _ (Etempvar MS._nextPos _) _ |- _ =>
          apply OpMarioStep.eval_expr_Etempvar_inv in He; cbn [set_opttemp] in He; repeat (rewrite PTree.gso in He by (intro H_; discriminate H_)); rewrite PTree.gss in He; inv He end.
        cks_clean_cast.
        match type of Hu_w with Mem.unchanged_on _ m_vfc ?mw_c => rename mw_c into m_w end.
        match goal with Hfc_vc : eval_funcall _ _ m_w (Internal MU.f_vec3f_copy) _ _ ?mvc _ |- _ =>
          destruct (ocs_vec3f_copy_range _ m_w bm 60 b_ip 0 x_u py z_u _ mvc _ (not_eq_sym Hip_bm) Hvb_bm_w ltac:(lia) ltac:(lia) Lip0_w Lip1_w Lip2_w Hfc_vc)
            as (-> & Hu_vc & Lpx_vc & Lpy_vc & Lpz_vc); cbn [Z.add] in Lpx_vc, Lpy_vc, Lpz_vc; rename mvc into m_vc end.
        OpMarioStep.step_seq_na.
        match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'17 _) (Sassign _ _)) _ _ _ _ |- _ =>
          inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'17 _) _ _ _ _ |- _ => inv Hs end.
        lazymatch goal with Hev : eval_expr _ _ _ ?mvc (Evar MS._floor _) ?v17 |- _ =>
          pose proof (ocs_eval_local_ptr_load _ _ _ _ MS._floor bfl _ v17 ltac:(apply PTree.gss) Hev) as Hld_fl_vc;
          pose proof (Mem.load_unchanged_on _ _ _ _ _ _ _ Hu_vc ltac:(intros; split; [eapply Mem.valid_block_unchanged_on; [exact Hu_ff_w_bfl | exact Hvb_fl_ff] | left; exact Hfl_bm]) Hld_fl_w) as Hld_fl_vc';
          assert (v17 = v_fl) as -> by congruence; clear Hld_fl_vc Hld_fl_vc' end.
        match goal with Has : exec_stmt _ _ _ _ _ (Sassign (Efield _ MS._floor _) _) _ _ _ _ |- _ =>
          destruct OpMarioStep.ms_offsets_exact as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hof_fl & _);
          eapply (ocs_m_ptr_field_assign_temp _ _ _ _ bm MS._floor _ 104 MS._t'17 v_fl) in Has;
            [destruct Has as (-> & _ & -> & Lfl_3 & Hu_fl)
            | exact Hce | cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss | apply PTree.gss | exact Hof_fl | exact I | lia] end.
        OpMarioStep.step_seq_na.
        match goal with Has : exec_stmt _ _ _ _ _ (Sassign (Efield _ MS._floorHeight _) _) _ _ _ _ |- _ =>
          destruct OpQuarterStepAndPlatform.ms_offsets_quarter_exact as (Hof_fh & _);
          eapply (ocs_m_f32_field_assign_temp _ _ _ _ bm MS._floorHeight 112 MS._floorHeight fh) in Has;
            [destruct Has as (-> & _ & -> & Lfh_vc & Hu_fh)
            | exact Hce
            | cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss
            | cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss
            | exact Hof_fh | lia] end.
        match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
        repeat (rewrite E0_left in * || rewrite E0_right in *).
        match type of Hu_fh with Mem.unchanged_on _ _ ?m_end_3 =>
          assert (Hu_3 : Mem.unchanged_on (fun b o => Mem.valid_block m b /\ P_out b o) m_w m_end_3) end.
        { eapply Mem.unchanged_on_trans;
            [eapply Mem.unchanged_on_implies; [exact Hu_vc | intros b o (Hvb & _ & _ & Hrng) Hvb_w; split; [exact Hvb_w | destruct Hrng as [Hne | Hrng]; [left; exact Hne | right; lia]]] |].
          eapply Mem.unchanged_on_trans;
            [eapply Mem.unchanged_on_implies; [exact Hu_fl | intros b o (_ & _ & _ & Hrng) _; cbv [size_chunk Mptr Archi.ptr64]; destruct Hrng as [Hne | Hrng]; [left; exact Hne | right; lia]] |].
          eapply Mem.unchanged_on_implies; [exact Hu_fh | intros b o (_ & _ & _ & Hrng) _; destruct Hrng as [Hne | Hrng]; [left; exact Hne | right; lia]]. }
        match type of Hu_vc with Mem.unchanged_on _ _ ?m_vc_c =>
        match type of Hu_fh with Mem.unchanged_on _ _ ?m_end_3 =>
          assert (Hu_pos_3 : Mem.unchanged_on (fun b o => b = bm /\ 60 <= o < 72) m_vc_c m_end_3) end end.
        { eapply Mem.unchanged_on_trans;
            [eapply Mem.unchanged_on_implies; [exact Hu_fl | intros b o [-> Ho] _; cbv [size_chunk Mptr Archi.ptr64]; right; lia]
            | eapply Mem.unchanged_on_implies; [exact Hu_fh | intros b o [-> Ho] _; right; lia]]. }
        eapply Hfin with (px' := x_u) (py' := py) (pz' := z_u); try eassumption;
          try (eapply Mem.load_unchanged_on; [exact Hu_pos_3 | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | assumption]);
          [left; reflexivity
          | right; exists v_fl; split; [exact Hld_fl_w | split; [exact Hvfl_nn |
              eapply Mem.load_unchanged_on; [exact Hu_fh | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; right; lia | exact Lfl_3]]]].
      * match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'18 _) (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ =>
          inv H1; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'18 _) _ _ _ _ |- _ => inv Hs end.
        match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) Sskip) _ _ _ _ |- _ =>
          inv Hif; destruct b; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end
                               | exfalso; match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end] end.
        repeat (rewrite E0_left in * || rewrite E0_right in *).
        eapply Hfin with (px' := px) (py' := py) (pz' := pz); try eassumption; [apply Mem.unchanged_on_refl | left; reflexivity | left; apply Mem.unchanged_on_refl].
  - match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'21 _) (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ =>
      inv H1; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'21 _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) Sskip) _ _ _ _ |- _ =>
      inv Hif; destruct b; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end
                           | exfalso; match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end] end.
    repeat (rewrite E0_left in * || rewrite E0_right in *).
    eapply Hfin with (px' := px) (py' := py) (pz' := pz); try eassumption; [apply Mem.unchanged_on_refl | left; reflexivity | left; apply Mem.unchanged_on_refl].
Qed.

Theorem op_clight_cave_ground_step_floor_capped :
  forall lp m0 bm b_nc b_o bfl0 o_fl0 ny0 px0 py0 pz0 vx0 vz0 act (floorCap : R) t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    let ge := globalenv lp in
    Ple (Genv.genv_next ge) (Mem.nextblock m0) ->
    Mem.valid_block m0 bm ->
    ~ is_sc_counter_sym ge bm ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
    Mem.load Mptr m0 bm 136 = Some (Vptr b_o Ptrofs.zero) ->
    b_o <> bm -> Mem.valid_block m0 b_o -> ~ is_sc_counter_sym ge b_o ->
    Mem.load Mptr m0 bm 104 = Some (Vptr bfl0 o_fl0) ->
    0 <= Ptrofs.unsigned o_fl0 <= 1000000 ->
    bfl0 <> bm -> Mem.valid_block m0 bfl0 -> ~ is_sc_counter_sym ge bfl0 ->
    Mem.load Mfloat32 m0 bfl0 (Ptrofs.unsigned o_fl0 + 32) = Some (Vsingle ny0) ->
    Mem.load Mfloat32 m0 bm 60 = Some (Vsingle px0) ->
    Mem.load Mfloat32 m0 bm 64 = Some (Vsingle py0) ->
    Mem.load Mfloat32 m0 bm 68 = Some (Vsingle pz0) ->
    Mem.load Mfloat32 m0 bm 72 = Some (Vsingle vx0) ->
    Mem.load Mfloat32 m0 bm 80 = Some (Vsingle vz0) ->
    Mem.load Mint32 m0 bm 12 = Some (Vint act) ->
    Int.and act (Int.repr 65536) = Int.zero ->
    f32_fin py0 -> (f32_R py0 <= floorCap)%R ->
    (forall m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff,
       ~ Mem.valid_block m0 b_pf ->
       Mem.valid_block m_ff b_pf ->
       Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ is_sc_counter_sym ge b) m0 m_ff ->
       eval_funcall function_entry2 ge m_ff (Internal SC.f_find_floor)
         [vx_f; vy_f; vz_f; Vptr b_pf Ptrofs.zero] t_ff m_ff' v_ff ->
       (exists fh, v_ff = Vsingle fh /\ f32_fin fh /\ (f32_R fh <= floorCap)%R) /\
       (Mem.load Mptr m_ff' b_pf 0 = Some Vnullptr \/
        exists b_fl o_fl ny,
          Mem.load Mptr m_ff' b_pf 0 = Some (Vptr b_fl o_fl) /\
          0 <= Ptrofs.unsigned o_fl <= 1000000 /\
          b_fl <> bm /\ Mem.valid_block m0 b_fl /\ ~ is_sc_counter_sym ge b_fl /\
          Mem.load Mfloat32 m0 b_fl (Ptrofs.unsigned o_fl + 32) = Some (Vsingle ny))) ->
    eval_funcall function_entry2 ge m0 (Internal MS.f_perform_ground_step)
      [Vptr bm Ptrofs.zero] t m' vres ->
    exists px' py' pz',
      Mem.load Mfloat32 m' bm 60 = Some (Vsingle px') /\
      Mem.load Mfloat32 m' bm 64 = Some (Vsingle py') /\
      Mem.load Mfloat32 m' bm 68 = Some (Vsingle pz') /\
      f32_fin py' /\ (f32_R py' <= floorCap)%R.
Proof.
  intros lp m0 bm b_nc b_o bfl0 o_fl0 ny0 px0 py0 pz0 vx0 vz0 act floorCap t m' vres
    Hcore ge Hnb0 Hvb0 Hbm_nsc Hsym_nc Hmo0 Hbo_ne Hvbo0 Hbo_nsc
    Hfl0 Hofl0 Hfl0_ne Hvbfl0 Hfl0_nsc Lny0 Hpx0 Hpy0 Hpz0 Hvx0 Hvz0 Hact0 Hnshell Hfy0 Hy0 Hff_cap Hfc.
  set (P := fun (_ : Z) (m : mem) =>
    Ple (Genv.genv_next ge) (Mem.nextblock m) /\
    Mem.valid_block m bm /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ is_sc_counter_sym ge b) m0 m /\
    Mem.load Mptr m bm 136 = Some (Vptr b_o Ptrofs.zero) /\
    (exists b_fl o_fl ny,
       Mem.load Mptr m bm 104 = Some (Vptr b_fl o_fl) /\
       0 <= Ptrofs.unsigned o_fl <= 1000000 /\
       b_fl <> bm /\ Mem.valid_block m0 b_fl /\ ~ is_sc_counter_sym ge b_fl /\
       Mem.load Mfloat32 m0 b_fl (Ptrofs.unsigned o_fl + 32) = Some (Vsingle ny)) /\
    Mem.load Mint32 m bm 12 = Some (Vint act) /\
    Mem.load Mfloat32 m bm 72 = Some (Vsingle vx0) /\
    Mem.load Mfloat32 m bm 80 = Some (Vsingle vz0) /\
    exists px py pz,
      Mem.load Mfloat32 m bm 60 = Some (Vsingle px) /\
      Mem.load Mfloat32 m bm 64 = Some (Vsingle py) /\
      Mem.load Mfloat32 m bm 68 = Some (Vsingle pz) /\
      f32_fin py /\ (f32_R py <= floorCap)%R).
  assert (HP0 : P 0 m0).
  { split; [exact Hnb0 | split; [exact Hvb0 | split; [apply Mem.unchanged_on_refl |
    split; [exact Hmo0 | split; [exists bfl0, o_fl0, ny0; repeat split; try assumption; lia |
    split; [exact Hact0 | split; [exact Hvx0 | split; [exact Hvz0 |
    exists px0, py0, pz0; repeat split; assumption]]]]]]]]. }
  destruct (CSL.op_clight_perform_ground_step_loop_inv lp P m0 bm t m' vres Hcore Hvb0 HP0)
    as (j & m_l & _ & (_ & _ & _ & _ & _ & _ & _ & _ & px_l & py_l & pz_l & Lpx_l & Lpy_l & Lpz_l & Hfy_l & Hy_l) & Hu_end).
  - intros k m m1 b_ip _ Hbip Hbip_fr Hu (Hnb & Hvb & Hu0 & Hmo & (b_fl & o_fl & ny & Hflp & Hofl & Hfl_ne & Hvbfl & Hfl_nsc & Lny) & Ha & Hvx & Hvz & px & py & pz & Hpx & Hpy & Hpz & Hfy & Hy).
    split; [eapply Ple_trans; [exact Hnb | exact (Mem.unchanged_on_nextblock _ _ _ Hu)] |].
    split; [eapply Mem.valid_block_unchanged_on; [exact Hu | exact Hvb] |].
    split; [eapply Mem.unchanged_on_trans; [exact Hu0 | eapply Mem.unchanged_on_implies; [exact Hu | intros b0 _ (Hv0 & _ & _) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu0 | exact Hv0] | intros Heq; subst b0; exact (Hbip_fr Hv0)]]] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hmo] |].
    split; [exists b_fl, o_fl, ny; repeat split; try assumption; try lia; eapply Mem.load_unchanged_on; [exact Hu | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hflp] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Ha] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hvx] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hvz] |].
    exists px, py, pz; repeat split; try assumption;
      (eapply Mem.load_unchanged_on; [exact Hu | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | assumption]).
  - intros k m _ (Hnb & Hvb & Hu0 & _ & (b_fl & o_fl & ny & Hflp & Hofl & Hfl_ne & Hvbfl & Hfl_nsc & Lny) & _ & Hvx & Hvz & px & py & pz & Hpx & Hpy & Hpz & _).
    exists px, py, pz, vx0, vz0, b_fl, o_fl, ny; repeat split; try assumption; [lia | lia |].
    eapply Mem.load_unchanged_on; [exact Hu0 | intros; split; [exact Hvbfl | split; assumption] | exact Lny].
  - intros k m m_ip b_ip px py pz vx vz bfl o_fl ny tq mq vq _ Hbip Hbip_fr
           (Hnb & Hvb & Hu0 & Hmo & (b_fl & o_fl0' & ny' & Hflp & Hofl & Hfl_ne & Hvbfl & Hfl_nsc & Lny) & Ha & Hvx & Hvz & px' & py' & pz' & Hpx' & Hpy' & Hpz' & Hfy & Hy)
           Hpx Hpy Hpz Hvx_e Hvz_e _ _ Hip0 Hip1 Hip2 Hu_ip Hfcq.
    assert (px' = px) as -> by congruence; assert (py' = py) as -> by congruence; assert (pz' = pz) as -> by congruence;
    assert (vx = vx0) as -> by congruence; assert (vz = vz0) as -> by congruence.
    assert (Hnb_ip : Ple (Genv.genv_next ge) (Mem.nextblock m_ip))
      by (eapply Ple_trans; [exact Hnb | exact (Mem.unchanged_on_nextblock _ _ _ Hu_ip)]).
    assert (Hvb_bm_ip : Mem.valid_block m_ip bm) by (eapply Mem.valid_block_unchanged_on; [exact Hu_ip | exact Hvb]).
    assert (Hvb_ip : Mem.valid_block m_ip b_ip)
      by (eapply Mem.load_valid_access in Hip0 as [Hp _]; eapply Mem.perm_valid_block; exact (Hp 0 ltac:(cbn; lia))).
    assert (Hvb_nc_ip : Mem.valid_block m_ip b_nc)
      by (unfold Mem.valid_block; eapply Plt_Ple_trans; [eapply Genv.genv_symb_range; exact Hsym_nc | exact Hnb_ip]).
    assert (Hip_nsc : ~ is_sc_counter_sym ge b_ip)
      by (intros (sym & Hsym & _); apply Hbip_fr; unfold Mem.valid_block; eapply Plt_Ple_trans; [eapply Genv.genv_symb_range; exact Hsym | exact Hnb0]).
    assert (Hu0_ip : Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ is_sc_counter_sym ge b) m0 m_ip).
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
    assert (Hvz_ip : Mem.load Mfloat32 m_ip bm 80 = Some (Vsingle vz0))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hvz]).
    assert (Ha_ip : Mem.load Mint32 m_ip bm 12 = Some (Vint act))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Ha]).
    assert (Hmo_ip : Mem.load Mptr m_ip bm 136 = Some (Vptr b_o Ptrofs.zero))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hmo]).
    assert (Hflp_ip : Mem.load Mptr m_ip bm 104 = Some (Vptr b_fl o_fl0'))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hflp]).
    assert (Hff_q : forall m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff,
      ~ Mem.valid_block m_ip b_pf ->
      Mem.valid_block m_ff b_pf ->
      Mem.unchanged_on (fun b _ => Mem.valid_block m_ip b /\ b <> bm /\ b <> b_ip /\ ~ is_sc_counter_sym ge b) m_ip m_ff ->
      eval_funcall function_entry2 ge m_ff (Internal SC.f_find_floor)
        [vx_f; vy_f; vz_f; Vptr b_pf Ptrofs.zero] t_ff m_ff' v_ff ->
      exists fh, v_ff = Vsingle fh /\ f32_fin fh /\ (f32_R fh <= floorCap)%R).
    { intros m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff Hfr_pf Hvb_pf Hu_ip_ff Hfc_ff.
      assert (Hu0_ff : Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ is_sc_counter_sym ge b) m0 m_ff).
      { eapply Mem.unchanged_on_trans; [exact Hu0_ip |].
        eapply Mem.unchanged_on_implies; [exact Hu_ip_ff | intros b0 _ (Hv0 & Hne & Hnsc) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu0_ip | exact Hv0] | split; [exact Hne | split; [intros Heq; subst b0; exact (Hbip_fr Hv0) | exact Hnsc]]]]. }
      assert (Hfr_pf0 : ~ Mem.valid_block m0 b_pf)
        by (intros Hv0; apply Hfr_pf; eapply Mem.valid_block_unchanged_on; [exact Hu0_ip | exact Hv0]).
      exact (proj1 (Hff_cap m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff Hfr_pf0 Hvb_pf Hu0_ff Hfc_ff)). }
    destruct (op_clight_ground_qstep_floor_cap lp m_ip bm b_ip b_nc act px py pz vx0 vz0 floorCap tq mq vq
                Hcore Hnb_ip Hbip Hvb_bm_ip Hvb_ip Hvb_nc_ip Hbm_nsc Hip_nsc Hsym_nc
                Hpx_ip Hpy_ip Hpz_ip Hvx_ip Hvz_ip Ha_ip Hnshell
                (ex_intro _ _ Hip0) Hip1 (ex_intro _ _ Hip2) Hff_q Hfcq)
      as (_ & Hvb_q & Hu_q & Ha_q & Hvx_q & Hvz_q & Hfl_ptr_q & px_q & py_q & pz_q & Hpx_q & Hpy_q & Hpz_q & _ & Hpy_bnd).
    destruct (Hpy_bnd Hfy) as [Hfy_q Hy_q].
    split; [| exact Hvb_q].
    split; [eapply Ple_trans; [exact Hnb_ip | exact (Mem.unchanged_on_nextblock _ _ _ Hu_q)] |].
    split; [exact Hvb_q |].
    split; [eapply Mem.unchanged_on_trans; [exact Hu0_ip | eapply Mem.unchanged_on_implies; [exact Hu_q | intros b0 o0 (Hv0 & Hne & Hnsc) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu0_ip | exact Hv0] | split; [intros Heq; subst b0; exact (Hbip_fr Hv0) | split; [exact Hnsc | left; exact Hne]]]]] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_q | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; split; [exact Hvb_bm_ip | split; [exact (not_eq_sym Hbip) | split; [exact Hbm_nsc | right; lia]]] | exact Hmo_ip] |].
    split.
    + destruct Hfl_ptr_q as [Hu_fl_q | (m_ff & vx_f & vy_f & vz_f & b_pf & t_ff & m_ff' & v_ff & v_fl & Hfr_pf & Hvb_pf & Hu_ip_ff & Hfc_ff & Lfl_ff & Hvfl_nn & Lfl_q)].
      * exists b_fl, o_fl0', ny'; repeat split; try assumption; try lia;
          eapply Mem.load_unchanged_on; [exact Hu_fl_q | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; split; [reflexivity | lia] | exact Hflp_ip].
      * assert (Hu0_ff : Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ is_sc_counter_sym ge b) m0 m_ff).
        { eapply Mem.unchanged_on_trans; [exact Hu0_ip |].
          eapply Mem.unchanged_on_implies; [exact Hu_ip_ff | intros b0 _ (Hv0 & Hne & Hnsc) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu0_ip | exact Hv0] | split; [exact Hne | split; [intros Heq; subst b0; exact (Hbip_fr Hv0) | exact Hnsc]]]]. }
        assert (Hfr_pf0 : ~ Mem.valid_block m0 b_pf)
          by (intros Hv0; apply Hfr_pf; eapply Mem.valid_block_unchanged_on; [exact Hu0_ip | exact Hv0]).
        destruct (proj2 (Hff_cap m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff Hfr_pf0 Hvb_pf Hu0_ff Hfc_ff))
          as [Hnull | (b_fl1 & o_fl1 & ny1 & Lptr1 & Hofl1 & Hne1 & Hvb1 & Hnsc1 & Lny1)].
        -- exfalso; apply Hvfl_nn; congruence.
        -- rewrite Lptr1 in Lfl_ff; inv Lfl_ff; cbv [Val.load_result Mptr Archi.ptr64] in Lfl_q.
           exists b_fl1, o_fl1, ny1; repeat split; try assumption; lia.
    + split; [exact Ha_q | split; [exact Hvx_q | split; [exact Hvz_q |]]].
      exists px_q, py_q, pz_q; repeat split; try assumption.
      eapply Rle_trans; [exact Hy_q | apply Rmax_lub; [exact Hy | lra]].
  - intros j m_l _ (Hnb & Hvb & Hu0 & Hmo & _ & _ & _ & _ & px & py & pz & Hpx & Hpy & Hpz & _).
    exists b_o, px, py, pz; repeat split; try assumption; eapply Mem.valid_block_unchanged_on; [exact Hu0 | exact Hvbo0].
  - exact Hfc.
  - exists px_l, py_l, pz_l.
    split; [eapply Mem.load_unchanged_on; [exact Hu_end | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Lpx_l] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_end | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Lpy_l] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_end | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Lpz_l] |].
    split; assumption.
Qed.

(** Binary32 `f32_air_intended` rounding error bound extended to `|p| <= 16000`
    (covering `FLOOR_LOWER_LIMIT = -11000` with full quarter-step margin). *)
Local Transparent Float32.add Float32.div.
Lemma f32_air_intended_error_le_1_512 :
  forall p v : float32,
    f32_fin p ->
    f32_fin v ->
    (Rabs (f32_R p) <= 16000)%R ->
    (Rabs (f32_R v) <= 1024)%R ->
    f32_fin (OpMarioStep.f32_air_intended p v) /\
    (Rabs (f32_R (OpMarioStep.f32_air_intended p v) - (f32_R p + f32_R v / 4)) <= / 512)%R.
Proof.
  intros p v Hfp Hfv Hp Hv.
  destruct (OpPerformStepLoops.f32_div_4_bounds v Hfv Hv) as (Hf_q & He_q).
  set (q := Float32.div v OpMarioStep.f32_4).
  fold q in Hf_q, He_q.
  assert (Hq_abs : (Rabs (f32_R q) <= 257)%R).
  { assert (Htri : (Rabs (f32_R q) <= Rabs (f32_R q - f32_R v / 4) + Rabs (f32_R v / 4))%R)
      by (replace (f32_R q) with ((f32_R q - f32_R v / 4) + f32_R v / 4)%R at 1 by ring; apply Rabs_triang).
    unfold Rdiv in Htri; rewrite Rabs_mult, (Rabs_pos_eq (/ 4)%R) in Htri by lra; fold q in He_q; lra. }
  unfold OpMarioStep.f32_air_intended; fold q.
  pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE p q Hfp Hf_q) as Hbc.
  set (r_s := Generic_fmt.round Zaux.radix2 (SpecFloat.fexp 24 128)
                (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (f32_R p + f32_R q)%R) in Hbc.
  assert (Hsum_abs : (Rabs (f32_R p + f32_R q) <= 16384)%R) by (pose proof (Rabs_triang (f32_R p) (f32_R q)); lra).
  assert (He_s : (Rabs (r_s - (f32_R p + f32_R q)) <= / 1024)%R).
  { unfold r_s; change (SpecFloat.fexp 24 128) with (FLT.FLT_exp (-149) 24);
    eapply OpPerformStepLoops.f32_round_err_le_half_ulp with (M := 16384%R); [lra | exact Hsum_abs | rewrite OpPerformStepLoops.f32_ulp_16384; lra]. }
  assert (Htot : (Rabs (r_s - (f32_R p + f32_R v / 4)) <= / 512)%R).
  { assert (Htri : (Rabs (r_s - (f32_R p + f32_R v / 4)) <= Rabs (r_s - (f32_R p + f32_R q)) + Rabs (f32_R q - f32_R v / 4))%R)
      by (replace (r_s - (f32_R p + f32_R v / 4))%R with ((r_s - (f32_R p + f32_R q)) + (f32_R q - f32_R v / 4))%R by ring; apply Rabs_triang).
    lra. }
  assert (Hbound : (Rabs r_s < Raux.bpow Zaux.radix2 128)%R).
  { apply OpPerformStepLoops.bpow_2_128_gt.
    assert (Htri : (Rabs r_s <= Rabs (r_s - (f32_R p + f32_R q)) + Rabs (f32_R p + f32_R q))%R)
      by (replace r_s with ((r_s - (f32_R p + f32_R q)) + (f32_R p + f32_R q))%R at 1 by ring; apply Rabs_triang).
    pose proof (Rabs_triang (f32_R p) (f32_R q)); lra. }
  destruct (Raux.Rlt_bool (Rabs r_s) (Raux.bpow Zaux.radix2 128)) eqn:Hlt.
  - destruct Hbc as (Hr_eq & Hfin & _); split; [exact Hfin | exact (eq_ind_r (fun t => (Rabs (t - (f32_R p + f32_R v / 4)) <= / 512)%R) Htot Hr_eq)].
  - rewrite (Raux.Rlt_bool_true _ _ Hbound) in Hlt; discriminate.
Qed.
Local Opaque Float32.add Float32.div.

(* ======================================================================= *)
(* 2. Region 3 (`OceanCave`): Full `ClightBigstep` Air Quarter Step &      *)
(*    `MS.f_perform_air_step` Gravity Lyapunov + Vertical Cap              *)
(* ======================================================================= *)

Theorem op_clight_air_qstep_cave_vertical_cap :
  forall lp m bm b_ip b_nc stepArg act inp fl0 px py pz vx vy vz fh_old (floorLo floorCap : R) t mq vq,
    JRBLinkCore.jrb_linked_core lp ->
    let ge := globalenv lp in
    let y1 := OpMarioStep.f32_air_intended py vy in
    Ple (Genv.genv_next ge) (Mem.nextblock m) ->
    b_ip <> bm ->
    Mem.valid_block m bm -> Mem.valid_block m b_ip -> Mem.valid_block m b_nc ->
    ~ is_sc_counter_sym ge bm ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
    Int.and stepArg Int.one = Int.zero ->
    Mem.load Mfloat32 m bm 60 = Some (Vsingle px) ->
    Mem.load Mfloat32 m bm 64 = Some (Vsingle py) ->
    Mem.load Mfloat32 m bm 68 = Some (Vsingle pz) ->
    Mem.load Mfloat32 m bm 72 = Some (Vsingle vx) ->
    Mem.load Mfloat32 m bm 76 = Some (Vsingle vy) ->
    Mem.load Mfloat32 m bm 80 = Some (Vsingle vz) ->
    Mem.load Mint32 m bm 12 = Some (Vint act) ->
    Mem.load Mint16unsigned m bm 2 = Some (Vint inp) ->
    Mem.load Mint32 m bm 4 = Some (Vint fl0) ->
    Mem.load Mfloat32 m bm 112 = Some (Vsingle fh_old) ->
    f32_fin fh_old -> (floorLo <= f32_R fh_old <= floorCap)%R ->
    Int.and act (Int.repr 65536) = Int.zero ->
    (exists x_ip, Mem.load Mfloat32 m b_ip 0 = Some (Vsingle x_ip)) ->
    Mem.load Mfloat32 m b_ip 4 = Some (Vsingle y1) ->
    (exists z_ip, Mem.load Mfloat32 m b_ip 8 = Some (Vsingle z_ip)) ->
    (forall m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff,
       ~ Mem.valid_block m b_pf ->
       Mem.valid_block m_ff b_pf ->
       Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> bm /\ ~ is_sc_counter_sym ge b) m m_ff ->
       eval_funcall function_entry2 ge m_ff (Internal SC.f_find_floor)
         [vx_f; vy_f; vz_f; Vptr b_pf Ptrofs.zero] t_ff m_ff' v_ff ->
       exists fh, v_ff = Vsingle fh /\ f32_fin fh /\ (floorLo <= f32_R fh <= floorCap)%R) ->
    eval_funcall function_entry2 ge m (Internal MS.f_perform_air_quarter_step)
      [Vptr bm Ptrofs.zero; Vptr b_ip Ptrofs.zero; Vint stepArg] t mq vq ->
    t = E0 /\ Mem.valid_block mq bm /\
    Mem.unchanged_on (fun b o => Mem.valid_block m b /\ ~ is_sc_counter_sym ge b /\ (b <> bm \/ o < 4 \/ 116 <= o)) m mq /\
    Mem.load Mint32 mq bm 12 = Some (Vint act) /\
    Mem.load Mint16unsigned mq bm 2 = Some (Vint inp) /\
    (exists fl', Mem.load Mint32 mq bm 4 = Some (Vint fl')) /\
    Mem.load Mfloat32 mq bm 72 = Some (Vsingle vx) /\
    Mem.load Mfloat32 mq bm 80 = Some (Vsingle vz) /\
    (exists fh_new, Mem.load Mfloat32 mq bm 112 = Some (Vsingle fh_new) /\ f32_fin fh_new /\ (floorLo <= f32_R fh_new <= floorCap)%R) /\
    (Mem.unchanged_on (fun b o => b = bm /\ 104 <= o < 108) m mq \/
     exists m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff v_fl,
       ~ Mem.valid_block m b_pf /\
       Mem.valid_block m_ff b_pf /\
       Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> bm /\ ~ is_sc_counter_sym ge b) m m_ff /\
       eval_funcall function_entry2 ge m_ff (Internal SC.f_find_floor)
         [vx_f; vy_f; vz_f; Vptr b_pf Ptrofs.zero] t_ff m_ff' v_ff /\
       Mem.load Mptr m_ff' b_pf 0 = Some v_fl /\
       v_fl <> Vnullptr /\
       Mem.load Mptr mq bm 104 = Some (Val.load_result Mptr v_fl)) /\
    exists px' py' pz' vy',
      Mem.load Mfloat32 mq bm 60 = Some (Vsingle px') /\
      Mem.load Mfloat32 mq bm 64 = Some (Vsingle py') /\
      Mem.load Mfloat32 mq bm 68 = Some (Vsingle pz') /\
      Mem.load Mfloat32 mq bm 76 = Some (Vsingle vy') /\
      (py' = py \/ py' = y1 \/ (f32_fin py' /\ (floorLo <= f32_R py' <= floorCap)%R)) /\
      (vy' = vy \/ (vy' = Float32.zero /\ (f32_fin vy -> (0 <= f32_R vy)%R))).
Proof.
  intros lp m bm b_ip b_nc stepArg act inp fl0 px py pz vx vy vz fh_old floorLo floorCap t mq vq
    Hcore ge y1 Hnb_ge Hip_bm Hvb_bm Hvb_ip Hvb_nc Hbm_nsc Hsym_nc Hno_ledge
    Hpx Hpy Hpz Hvx Hvy Hvz Hact Hinp Hfl0 Hfh_old Hffh_old Hfh_old_cap Hnshell [x0 Hip0] Hip1 [z0 Hip2] Hff_cap Hfc.
  pose proof (OpPerformStepLoops.linked_core_preserves_perform_step_loops lp Hcore) as (_ & Hce & _).
  destruct ocs_ident_eq as (Hid_rwr & Hid_ff & Hid_vfc & Hid_fwl & Hid_vc & _ & _).
  destruct (ocs_core_resolves lp Hcore) as ((b_rwr & Hsym_rwr & Hfd_rwr) & (b_vc & Hsym_vc & Hfd_vc) & _).
  destruct (JRBLinkCore.jrb_core_resolves_find_floor lp Hcore) as (b_ff & Hsym_ff & Hfd_ff).
  destruct (JRBLinkCore.jrb_core_resolves_vec3f_find_ceil lp Hcore) as (b_vfc & Hsym_vfc & Hfd_vfc).
  destruct (JRBLinkCore.jrb_core_resolves_find_water_level lp Hcore) as (b_fwl & Hsym_fwl & Hfd_fwl).
  rewrite Genv.find_funct_find_funct_ptr in Hfd_ff, Hfd_vfc, Hfd_fwl.
  fold ge in Hsym_rwr, Hfd_rwr, Hsym_vc, Hfd_vc, Hsym_ff, Hfd_ff, Hsym_vfc, Hfd_vfc, Hsym_fwl, Hfd_fwl.
  assert (Ho_zero12 : Ptrofs.unsigned Ptrofs.zero + 12 <= Ptrofs.modulus)
    by (rewrite Ptrofs.unsigned_zero; change Ptrofs.modulus with 4294967296; lia).
  inv Hfc; match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [fn_params fn_temps MS.f_perform_air_quarter_step create_undef_temps bind_parameter_temps] in Hb; inv Hb end.
  match goal with Ha : alloc_variables _ _ _ _ ?e1 ?m1 |- _ =>
    assert (Hal_copy : alloc_variables ge empty_env m (fn_vars MS.f_perform_air_quarter_step) e1 m1) by exact Ha;
    cbn [fn_vars MS.f_perform_air_quarter_step] in Ha;
    inv Ha; match goal with Ha2 : alloc_variables _ _ _ _ _ _ |- _ => inv Ha2;
      match goal with Ha3 : alloc_variables _ _ _ _ _ _ |- _ => inv Ha3;
        match goal with Ha4 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha4 end end end end.
  lazymatch goal with
  | Ha1 : Mem.alloc m _ _ = (?m1, ?b_np),
    Ha2 : Mem.alloc ?m1 _ _ = (?m2, ?b_cl),
    Ha3 : Mem.alloc ?m2 _ _ = (?m3, ?b_fl) |- _ =>
    assert (Hfr_np : ~ Mem.valid_block m b_np) by (eapply Mem.fresh_block_alloc; exact Ha1);
    assert (Hfr_cl : ~ Mem.valid_block m b_cl) by (intros Hv; eapply Mem.fresh_block_alloc; [exact Ha2 | eapply Mem.valid_block_alloc; [exact Ha1 | exact Hv]]);
    assert (Hfr_fl : ~ Mem.valid_block m b_fl) by (intros Hv; eapply Mem.fresh_block_alloc; [exact Ha3 | eapply Mem.valid_block_alloc; [exact Ha2 | eapply Mem.valid_block_alloc; [exact Ha1 | exact Hv]]]);
    assert (Hvb_np3 : Mem.valid_block m3 b_np)
      by (eapply Mem.valid_block_alloc; [exact Ha3 | eapply Mem.valid_block_alloc; [exact Ha2 | eapply Mem.valid_new_block; exact Ha1]]);
    assert (Hvb_nc3 : Mem.valid_block m3 b_nc)
      by (eapply Mem.valid_block_alloc; [exact Ha3 | eapply Mem.valid_block_alloc; [exact Ha2 | eapply Mem.valid_block_alloc; [exact Ha1 | exact Hvb_nc]]]);
    assert (Hvb_fl3 : Mem.valid_block m3 b_fl) by (eapply Mem.valid_new_block; exact Ha3);
    assert (Hfl_cl : b_fl <> b_cl)
      by (intros ->; eapply Mem.fresh_block_alloc; [exact Ha3 | eapply Mem.valid_new_block; exact Ha2]);
    pose proof (Mem.unchanged_on_trans _ _ _ _
                  (Mem.alloc_unchanged_on (fun _ _ => True) _ _ _ _ _ Ha1)
                  (Mem.unchanged_on_trans _ _ _ _
                     (Mem.alloc_unchanged_on (fun _ _ => True) _ _ _ _ _ Ha2)
                     (Mem.alloc_unchanged_on (fun _ _ => True) _ _ _ _ _ Ha3))) as Hu_al;
    rename b_np into bnp; rename b_cl into bcl; rename b_fl into bfl; rename m3 into m_al end.
  assert (Hnp_bm : bnp <> bm) by (intros ->; exact (Hfr_np Hvb_bm)).
  assert (Hfl_bm : bfl <> bm) by (intros ->; exact (Hfr_fl Hvb_bm)).
  assert (Hfl_gl : forall id, Genv.find_symbol ge id = Some bfl -> id <> SC._gNumCalls)
    by (intros id Hs; exfalso; apply Hfr_fl; unfold Mem.valid_block; eapply Plt_Ple_trans; [eapply Genv.genv_symb_range; exact Hs | exact Hnb_ge]).
  assert (Hnp_ip : bnp <> b_ip) by (intros ->; exact (Hfr_np Hvb_ip)).
  assert (Hnp_nc : b_nc <> bnp) by (intros ->; exact (Hfr_np Hvb_nc)).
  assert (Hfl_np : bfl <> bnp).
  { lazymatch goal with Ha1 : Mem.alloc m _ _ = (_, bnp), Ha2 : Mem.alloc _ _ _ = (_, bcl), Ha3 : Mem.alloc _ _ _ = (_, bfl) |- _ =>
      intros ->; eapply Mem.fresh_block_alloc; [exact Ha3 | eapply Mem.valid_block_alloc; [exact Ha2 | eapply Mem.valid_new_block; exact Ha1]] end. }
  assert (Hcl_np : bcl <> bnp).
  { lazymatch goal with Ha1 : Mem.alloc m _ _ = (_, bnp), Ha2 : Mem.alloc _ _ _ = (_, bcl) |- _ =>
      intros ->; eapply Mem.fresh_block_alloc; [exact Ha2 | eapply Mem.valid_new_block; exact Ha1] end. }
  assert (Hnp_gl : forall id, Genv.find_symbol ge id = Some bnp ->
            id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible)
    by (intros id Hs; exfalso; apply Hfr_np; unfold Mem.valid_block; eapply Plt_Ple_trans; [eapply Genv.genv_symb_range; exact Hs | exact Hnb_ge]).
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body MS.f_perform_air_quarter_step) _ _ _ _ |- _ =>
    cbn [fn_body MS.f_perform_air_quarter_step] in Hx end.
  (* 1. vec3f_copy(nextPos, intendedPos) *)
  OpMarioStep.step_seq_na.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with He : eval_expr _ _ _ _ (Evar MS._vec3f_copy _) _ |- _ => rewrite Hid_vc in He end.
  aqb_resolve_call MU._vec3f_copy Hsym_vc Hfd_vc.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  cks_eval_nextpos.
  match goal with He : eval_expr _ _ _ _ (Etempvar MS._intendedPos _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He; repeat (rewrite PTree.gso in He by (intro H_; discriminate H_)); rewrite PTree.gss in He; inv He end.
  cks_clean_cast.
  assert (Lip0 : Mem.load Mfloat32 m_al b_ip 0 = Some (Vsingle x0)) by (eapply Mem.load_unchanged_on; [exact Hu_al | intros; exact I | exact Hip0]).
  assert (Lip1 : Mem.load Mfloat32 m_al b_ip 4 = Some (Vsingle y1)) by (eapply Mem.load_unchanged_on; [exact Hu_al | intros; exact I | exact Hip1]).
  assert (Lip2 : Mem.load Mfloat32 m_al b_ip 8 = Some (Vsingle z0)) by (eapply Mem.load_unchanged_on; [exact Hu_al | intros; exact I | exact Hip2]).
  match goal with Hfc_c : eval_funcall _ _ m_al (Internal MU.f_vec3f_copy) _ _ ?mc _ |- _ =>
    destruct (CSH.op_vec3f_copy_exact _ m_al bnp 0 b_ip 0 x0 y1 z0 _ mc _ Hnp_ip Hvb_np3 ltac:(lia) ltac:(lia) Lip0 Lip1 Lip2 Hfc_c)
      as (-> & Hu_vc & Lnp0_1 & Lnp1_1 & Lnp2_1); cbn [Z.add] in Lnp0_1, Lnp1_1, Lnp2_1; rename mc into m_vc end.
  assert (Hu_m_vc : Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m_vc).
  { eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_al | intros; exact I] |].
    eapply Mem.unchanged_on_implies; [exact Hu_vc | intros b o Hvb Hvb_al; split; [exact Hvb_al | intros ->; exact (Hfr_np Hvb)]]. }
  assert (Hvb_nc_vc : Mem.valid_block m_vc b_nc) by (eapply Mem.valid_block_unchanged_on; [exact Hu_m_vc | exact Hvb_nc]).
  assert (Lnp0_v : Mem.loadv Mfloat32 m_vc (Vptr bnp (Ptrofs.add Ptrofs.zero (Ptrofs.repr 0))) = Some (Vsingle x0))
    by (cbn [Mem.loadv]; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); exact Lnp0_1).
  assert (Lnp1_v : Mem.loadv Mfloat32 m_vc (Vptr bnp (Ptrofs.add Ptrofs.zero (Ptrofs.repr 4))) = Some (Vsingle y1))
    by (cbn [Mem.loadv]; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); exact Lnp1_1).
  assert (Lnp2_v : Mem.loadv Mfloat32 m_vc (Vptr bnp (Ptrofs.add Ptrofs.zero (Ptrofs.repr 8))) = Some (Vsingle z0))
    by (cbn [Mem.loadv]; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); exact Lnp2_1).
  (* 2. upperWall = resolve_and_return_wall_collisions(nextPos, 150.0f, 50.0f) -> unconditional op_rwr_preserves_y! *)
  OpMarioStep.step_seq_na.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MS._t'1) _ _) (Sset MS._upperWall _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'1) _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with He : eval_expr _ _ _ _ (Evar MS._resolve_and_return_wall_collisions _) _ |- _ => rewrite Hid_rwr in He end.
  aqb_resolve_call M._resolve_and_return_wall_collisions Hsym_rwr Hfd_rwr.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  cks_eval_nextpos; ocs_inv_eexpr; cks_clean_cast.
  match goal with Hfc_u : eval_funcall _ _ m_vc (Internal M.f_resolve_and_return_wall_collisions) _ _ ?mu _ |- _ =>
    destruct (op_rwr_preserves_y lp m_vc bnp Ptrofs.zero x0 y1 z0 _ _ b_nc _ mu _
                Hcore Ho_zero12 Hnp_nc Hvb_nc_vc Hsym_nc Lnp0_v Lnp1_v Lnp2_v Hfc_u)
      as (-> & Hu_u & x_u & z_u & Lu0 & Lu1 & Lu2); rename mu into m_u end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._upperWall _) _ _ _ _ |- _ => inv Hs end.
  match type of Hu_u with Mem.unchanged_on _ m_vc ?mu_c => rename mu_c into m_u end.
  (* 3. lowerWall = resolve_and_return_wall_collisions(nextPos, 30.0f, 50.0f) -> unconditional op_rwr_preserves_y! *)
  OpMarioStep.step_seq_na.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MS._t'2) _ _) (Sset MS._lowerWall _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'2) _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with He : eval_expr _ _ _ _ (Evar MS._resolve_and_return_wall_collisions _) _ |- _ => rewrite Hid_rwr in He end.
  aqb_resolve_call M._resolve_and_return_wall_collisions Hsym_rwr Hfd_rwr.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  cks_eval_nextpos; ocs_inv_eexpr; cks_clean_cast.
  assert (Hvb_nc_u : Mem.valid_block m_u b_nc) by (eapply Mem.valid_block_unchanged_on; [exact Hu_u | exact Hvb_nc_vc]).
  match goal with Hfc_l : eval_funcall _ _ m_u (Internal M.f_resolve_and_return_wall_collisions) _ _ ?ml _ |- _ =>
    destruct (op_rwr_preserves_y lp m_u bnp Ptrofs.zero x_u y1 z_u _ _ b_nc _ ml _
                Hcore Ho_zero12 Hnp_nc Hvb_nc_u Hsym_nc Lu0 Lu1 Lu2 Hfc_l)
      as (-> & Hu_l & dx_l & dz_l & Ll0 & Ll1 & Ll2); rename ml into m_l end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._lowerWall _) _ _ _ _ |- _ => inv Hs end.
  (* 4. find_floor + cap *)
  OpMarioStep.step_seq_na.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'48 _) _) (Sset MS._floorHeight _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'48 _) _) _ _ _ _ |- _ =>
      inv H1; [match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'49 _) _) _ _ _ _ |- _ =>
        inv H2; [match goal with H3 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'50 _) _) _ _ _ _ |- _ =>
          inv H3; [match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end
                  | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end
                | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end
              | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end] end.
  repeat (match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end).
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'3) _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with He : eval_expr _ _ _ _ (Evar MS._find_floor _) _ |- _ => rewrite Hid_ff in He end.
  aqb_resolve_call SC._find_floor Hsym_ff Hfd_ff.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  match goal with He : eval_expr _ _ _ _ (Eaddrof (Evar MS._floor _) _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end];
    match goal with Hl : eval_lvalue _ _ _ _ (Evar MS._floor _) _ _ _ |- _ =>
      inv Hl; [rewrite PTree.gss in *; match goal with E : Some (?b1, _) = Some (?b2, _) |- _ => assert (b2 = b1) as -> by congruence; clear E end
              | rewrite PTree.gss in *; discriminate] end end.
  cks_clean_cast.
  match goal with Hfc_ff : eval_funcall _ _ ?ml_c (Internal SC.f_find_floor) _ _ ?mff ?vff |- _ =>
    rename ml_c into m_l;
    assert (Hu_m_l : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> bm /\ ~ is_sc_counter_sym ge b) m m_l);
    [ eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_m_vc | intros b0 _ (Hv0 & _ & _) _; exact Hv0] |];
      eapply Mem.unchanged_on_trans;
        [eapply Mem.unchanged_on_implies; [exact Hu_u | intros b0 _ (Hv0 & _ & Hnsc) _; split; [intros ->; exact (Hfr_np Hv0) | intros ->; exact (Hnsc (ex_intro _ SC._gNumCalls (conj Hsym_nc (or_introl eq_refl))))]]
        | eapply Mem.unchanged_on_implies; [exact Hu_l | intros b0 _ (Hv0 & _ & Hnsc) _; split; [intros ->; exact (Hfr_np Hv0) | intros ->; exact (Hnsc (ex_intro _ SC._gNumCalls (conj Hsym_nc (or_introl eq_refl))))]]]
    | ];
    assert (Hvb_fl_l : Mem.valid_block m_l bfl)
      by (eapply Mem.valid_block_unchanged_on; [exact Hu_l | eapply Mem.valid_block_unchanged_on; [exact Hu_u | eapply Mem.valid_block_unchanged_on; [exact Hu_vc | exact Hvb_fl3]]]);
    destruct (Hff_cap m_l _ _ _ bfl _ mff vff Hfr_fl Hvb_fl_l Hu_m_l Hfc_ff) as (fh & -> & Hfh_fin & Hfh_cap);
    destruct (CWS.op_find_floor_writes_only lp m_l _ _ _ bfl Ptrofs.zero _ mff _ Hcore Hfc_ff) as (-> & Hu_ff);
    rename mff into m_ff end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._floorHeight _) _ _ _ _ |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Etempvar MS._t'3 _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He; cbn [set_opttemp] in He; rewrite PTree.gss in He; inv He end.
  match type of Hu_ff with Mem.unchanged_on _ m_l ?mff_c => rename mff_c into m_ff end.
  (* 5. vec3f_find_ceil *)
  OpMarioStep.step_seq_na.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MS._t'4) _ _) (Sset MS._ceilHeight _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'4) _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with He : eval_expr _ _ _ _ (Evar MS._vec3f_find_ceil _) _ |- _ => rewrite Hid_vfc in He end.
  aqb_resolve_call M._vec3f_find_ceil Hsym_vfc Hfd_vfc.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  cks_eval_nextpos.
  match goal with He : eval_expr _ _ _ _ (Etempvar MS._floorHeight _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He; rewrite PTree.gss in He; inv He end.
  match goal with He : eval_expr _ _ _ _ (Eaddrof (Evar MS._ceil _) _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end];
    match goal with Hl : eval_lvalue _ _ _ _ (Evar MS._ceil _) _ _ _ |- _ =>
      inv Hl; [rewrite PTree.gso in * by (intro H_; discriminate H_); rewrite PTree.gss in *;
               match goal with E : Some (?b1, _) = Some (?b2, _) |- _ => assert (b2 = b1) as -> by congruence; clear E end
              | rewrite PTree.gso in * by (intro H_; discriminate H_); rewrite PTree.gss in *; discriminate] end end.
  cks_clean_cast.
  assert (Hvb_np_l : Mem.valid_block m_l bnp)
    by (eapply Mem.valid_block_unchanged_on; [exact Hu_l | eapply Mem.valid_block_unchanged_on; [exact Hu_u | eapply Mem.valid_block_unchanged_on; [exact Hu_vc | exact Hvb_np3]]]).
  assert (Hvb_np_ff : Mem.valid_block m_ff bnp) by (eapply Mem.valid_block_unchanged_on; [exact Hu_ff | exact Hvb_np_l]).
  assert (Lnp0_ff : Mem.load Mfloat32 m_ff bnp 0 = Some (Vsingle dx_l))
    by (eapply Mem.load_unchanged_on; [exact Hu_ff | intros; split; [exact Hvb_np_l | split; [exact (not_eq_sym Hfl_np) | exact Hnp_gl]] | cbn [Mem.loadv] in Ll0; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Ll0 by (change Ptrofs.max_unsigned with 4294967295; lia); exact Ll0]).
  assert (Lnp1_ff : Mem.load Mfloat32 m_ff bnp 4 = Some (Vsingle y1))
    by (eapply Mem.load_unchanged_on; [exact Hu_ff | intros; split; [exact Hvb_np_l | split; [exact (not_eq_sym Hfl_np) | exact Hnp_gl]] | cbn [Mem.loadv] in Ll1; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Ll1 by (change Ptrofs.max_unsigned with 4294967295; lia); exact Ll1]).
  assert (Lnp2_ff : Mem.load Mfloat32 m_ff bnp 8 = Some (Vsingle dz_l))
    by (eapply Mem.load_unchanged_on; [exact Hu_ff | intros; split; [exact Hvb_np_l | split; [exact (not_eq_sym Hfl_np) | exact Hnp_gl]] | cbn [Mem.loadv] in Ll2; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Ll2 by (change Ptrofs.max_unsigned with 4294967295; lia); exact Ll2]).
  match goal with Hfc_v : eval_funcall _ _ m_ff (Internal M.f_vec3f_find_ceil) _ _ ?mv _ |- _ =>
    destruct (CSH.op_vec3f_find_ceil_to_find_ceil lp m_ff bnp 0 fh bcl Ptrofs.zero dx_l dz_l _ mv _ Hcore ltac:(lia) Lnp0_ff Lnp2_ff Hfc_v)
      as (m_al_f & m_fc & b_fil & Hal_f & Hfr_f & Hfc_c); rename mv into m_vfc end.
  destruct (CWS.op_find_ceil_writes_only lp m_al_f _ _ _ bcl Ptrofs.zero _ m_fc _ Hcore Hfc_c) as (-> & Hu_fc).
  assert (Hu_vfc : Mem.unchanged_on (fun b _ => Mem.valid_block m_ff b /\ b <> bcl /\
            (forall id, Genv.find_symbol ge id = Some b -> id <> SC._gNumCalls)) m_ff m_vfc).
  { eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact Hal_f |].
    eapply Mem.unchanged_on_trans;
      [eapply Mem.unchanged_on_implies; [exact Hu_fc | intros b _ (Hvb & Hne & Hgl) _; split; [eapply Mem.valid_block_alloc; [exact Hal_f | exact Hvb] | split; [exact Hne | exact Hgl]]] |].
    eapply CSH.cks_free_single_env_unch; [exact Hfr_f | intros _ (Hvb & _); eapply Mem.fresh_block_alloc; [exact Hal_f | exact Hvb]]. }
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._ceilHeight _) _ _ _ _ |- _ => inv Hs end.
  (* 6. find_water_level *)
  OpMarioStep.step_seq_na.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'46 _) _) (Sset MS._waterLevel _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'46 _) _) _ _ _ _ |- _ =>
      inv H1; [match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'47 _) _) _ _ _ _ |- _ =>
        inv H2; [match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end
                | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end
              | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end] end.
  repeat (match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end).
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'5) _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with He : eval_expr _ _ _ _ (Evar MS._find_water_level _) _ |- _ => rewrite Hid_fwl in He end.
  aqb_resolve_call SC._find_water_level Hsym_fwl Hfd_fwl.
  match goal with Hfc_w : eval_funcall _ _ ?mv_c (Internal SC.f_find_water_level) _ _ _ _ |- _ =>
    destruct (CWS.op_find_water_level_pure ge mv_c _ _ _ _ Hfc_w) as [-> ->] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._waterLevel _) _ _ _ _ |- _ => inv Hs end.
  match type of Hu_vfc with Mem.unchanged_on _ m_ff ?mv_c => rename mv_c into m_vfc end.
  assert (Hu_al_vfc : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ ~ is_sc_counter_sym ge b) m_al m_vfc).
  { eapply Mem.unchanged_on_trans;
      [eapply Mem.unchanged_on_implies; [exact Hu_vc | intros b o (Hvb & _) Hvb_al; split; [exact Hvb_al | intros ->; exact (Hfr_np Hvb)]] |].
    eapply Mem.unchanged_on_trans;
      [eapply Mem.unchanged_on_implies; [exact Hu_u | intros b o (Hvb & Hnsc) _; split; [intros ->; exact (Hfr_np Hvb) | intros ->; exact (Hnsc (ex_intro _ SC._gNumCalls (conj Hsym_nc (or_introl eq_refl))))]] |].
    eapply Mem.unchanged_on_trans;
      [eapply Mem.unchanged_on_implies; [exact Hu_l | intros b o (Hvb & Hnsc) _; split; [intros ->; exact (Hfr_np Hvb) | intros ->; exact (Hnsc (ex_intro _ SC._gNumCalls (conj Hsym_nc (or_introl eq_refl))))]] |].
    eapply Mem.unchanged_on_trans;
      [eapply Mem.unchanged_on_implies; [exact Hu_ff | intros b o (Hvb & Hnsc) Hvb_l; split;
        [exact Hvb_l
        | split; [intros ->; exact (Hfr_fl Hvb)
        | intros sym Hs; split; [intros ->; apply Hnsc; exists SC._gNumCalls; split; [exact Hs | left; reflexivity]
                               | split; [intros ->; apply Hnsc; exists SC._gNumFindFloorMisses; split; [exact Hs | right; left; reflexivity]
                                        | intros ->; apply Hnsc; exists SC._gFindFloorIncludeSurfaceIntangible; split; [exact Hs | right; right; reflexivity]]]]]] |].
    eapply Mem.unchanged_on_implies; [exact Hu_vfc | intros b o (Hvb & Hnsc) Hvb_ff; split;
      [exact Hvb_ff
      | split; [intros ->; exact (Hfr_cl Hvb)
      | intros sym Hs ->; apply Hnsc; exists SC._gNumCalls; split; [exact Hs | left; reflexivity]]]]. }
  assert (Hu_m_vfc : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ ~ is_sc_counter_sym ge b) m m_vfc)
    by (eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_al | intros; exact I] | exact Hu_al_vfc]).
  assert (Lnp0_5 : Mem.load Mfloat32 m_vfc bnp 0 = Some (Vsingle dx_l))
    by (eapply Mem.load_unchanged_on; [exact Hu_vfc | intros; split; [exact Hvb_np_ff | split; [exact (not_eq_sym Hcl_np) | intros sym Hs; exact (proj1 (Hnp_gl sym Hs))]] | exact Lnp0_ff]).
  assert (Lnp1_5 : Mem.load Mfloat32 m_vfc bnp 4 = Some (Vsingle y1))
    by (eapply Mem.load_unchanged_on; [exact Hu_vfc | intros; split; [exact Hvb_np_ff | split; [exact (not_eq_sym Hcl_np) | intros sym Hs; exact (proj1 (Hnp_gl sym Hs))]] | exact Lnp1_ff]).
  assert (Lnp2_5 : Mem.load Mfloat32 m_vfc bnp 8 = Some (Vsingle dz_l))
    by (eapply Mem.load_unchanged_on; [exact Hu_vfc | intros; split; [exact Hvb_np_ff | split; [exact (not_eq_sym Hcl_np) | intros sym Hs; exact (proj1 (Hnp_gl sym Hs))]] | exact Lnp2_ff]).
  (* 7. m->wall = NULL *)
  OpMarioStep.step_seq_na.
  match goal with Has : exec_stmt _ _ _ _ _ (Sassign (Efield _ MS._wall _) _) _ _ _ _ |- _ =>
    destruct OpMarioStep.ms_offsets_exact as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hwo & _);
    eapply (CSL.sl_exec_m_field_assign _ _ _ _ bm MS._wall (tptr (Tstruct MS._Surface noattr)) Mptr 96) in Has;
      [destruct Has as (-> & -> & _ & v_w & Hst_w)
      | exact Hce | cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss | exact Hwo | reflexivity | lia] end.
  pose proof (Mem.store_unchanged_on (fun b o => b <> bm \/ o < 96 \/ 100 <= o) _ _ _ _ _ _ Hst_w
                ltac:(intros i Hi [Hne | [Hlo | Hhi]]; [congruence | cbv [size_chunk Mptr Archi.ptr64] in Hi; lia | cbv [size_chunk Mptr Archi.ptr64] in Hi; lia])) as Hu_w.
  match type of Hu_w with Mem.unchanged_on _ m_vfc ?mw_c => rename mw_c into m_w end.
  assert (Hvb_bm_w : Mem.valid_block m_w bm)
    by (eapply Mem.valid_block_unchanged_on; [exact Hu_w | eapply Mem.valid_block_unchanged_on; [exact Hu_m_vfc | exact Hvb_bm]]).
  assert (Hpx_w : Mem.load Mfloat32 m_w bm 60 = Some (Vsingle px))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros i Hi; cbn in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_m_vfc | intros; split; assumption | exact Hpx]]).
  assert (Hpy_w : Mem.load Mfloat32 m_w bm 64 = Some (Vsingle py))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros i Hi; cbn in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_m_vfc | intros; split; assumption | exact Hpy]]).
  assert (Hpz_w : Mem.load Mfloat32 m_w bm 68 = Some (Vsingle pz))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros i Hi; cbn in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_m_vfc | intros; split; assumption | exact Hpz]]).
  assert (Hvx_w : Mem.load Mfloat32 m_w bm 72 = Some (Vsingle vx))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros i Hi; cbn in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_m_vfc | intros; split; assumption | exact Hvx]]).
  assert (Hvy_w : Mem.load Mfloat32 m_w bm 76 = Some (Vsingle vy))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros i Hi; cbn in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_m_vfc | intros; split; assumption | exact Hvy]]).
  assert (Hvz_w : Mem.load Mfloat32 m_w bm 80 = Some (Vsingle vz))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros i Hi; cbn in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_m_vfc | intros; split; assumption | exact Hvz]]).
  assert (Hact_w : Mem.load Mint32 m_w bm 12 = Some (Vint act))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros i Hi; cbn in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_m_vfc | intros; split; assumption | exact Hact]]).
  assert (Hinp_w : Mem.load Mint16unsigned m_w bm 2 = Some (Vint inp))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros i Hi; cbn in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_m_vfc | intros; split; assumption | exact Hinp]]).
  assert (Hfl0_w : Mem.load Mint32 m_w bm 4 = Some (Vint fl0))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros i Hi; cbn in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_m_vfc | intros; split; assumption | exact Hfl0]]).
  assert (Hfh_old_w : Mem.load Mfloat32 m_w bm 112 = Some (Vsingle fh_old))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros i Hi; cbn in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_m_vfc | intros; split; assumption | exact Hfh_old]]).
  assert (Lnp0_w : Mem.load Mfloat32 m_w bnp 0 = Some (Vsingle dx_l))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros; left; exact Hnp_bm | exact Lnp0_5]).
  assert (Lnp1_w : Mem.load Mfloat32 m_w bnp 4 = Some (Vsingle y1))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros; left; exact Hnp_bm | exact Lnp1_5]).
  assert (Lnp2_w : Mem.load Mfloat32 m_w bnp 8 = Some (Vsingle dz_l))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros; left; exact Hnp_bm | exact Lnp2_5]).
  assert (Hvb_fl_ff : Mem.valid_block m_ff bfl)
    by (eapply Mem.valid_block_unchanged_on; [exact Hu_ff | eapply Mem.valid_block_unchanged_on; [exact Hu_l | eapply Mem.valid_block_unchanged_on; [exact Hu_u | eapply Mem.valid_block_unchanged_on; [exact Hu_vc | exact Hvb_fl3]]]]).
  assert (Hu_ff_w_bfl : Mem.unchanged_on (fun b _ => b = bfl) m_ff m_w).
  { eapply Mem.unchanged_on_trans;
      [eapply Mem.unchanged_on_implies; [exact Hu_vfc | intros b0 _ -> _; split; [exact Hvb_fl_ff | split; [exact Hfl_cl | exact Hfl_gl]]]
      | eapply Mem.unchanged_on_implies; [exact Hu_w | intros b0 o0 -> _; left; exact Hfl_bm]]. }
  (* 8. Delegate ALL 5 exit paths to `exec_air_qstep_body_cases`! *)
  match goal with Hrem : exec_stmt _ _ ?e_q ?le_q m_w ?s_rem ?tr _ ?m_end _ |- _ =>
    change s_rem with air_qstep_after_wall_null in Hrem;
    eapply (exec_air_qstep_body_cases lp e_q le_q m_w bm bnp bfl stepArg act px py pz vx vy vz dx_l y1 dz_l fh) in Hrem;
      [ destruct Hrem as (-> & Hu_body & Hfh_case & Hfl_ptr_case & Hfl_pres & px' & py' & pz' & vy' & Lpx' & Lpy' & Lpz' & Lvy' & _ & Hpy_cases & Hvy_cases)
      | exact Hcore
      | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss
      | apply PTree.gss
      | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gempty
      | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gempty
      | exact Hnp_bm | exact Hfl_bm | exact Hvb_bm_w
      | cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss
      | cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss
      | cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss
      | left; exact Hno_ledge
      | exact Hpx_w | exact Hpy_w | exact Hpz_w | exact Hvx_w | exact Hvy_w | exact Hvz_w | exact Hact_w | exact Hnshell
      | exact Lnp0_w | exact Lnp1_w | exact Lnp2_w ];
    rename m_end into m_e end.
  repeat (rewrite E0_left in * || rewrite E0_right in *).
  (* 9. Free locals & assemble *)
  lazymatch goal with Hfr_e : Mem.free_list m_e (blocks_of_env ge ?e_fr) = Some mq |- _ =>
    assert (Hu_fr_m : Mem.unchanged_on (fun b o => Mem.valid_block m b /\ ~ is_sc_counter_sym ge b /\ (b <> bm \/ o < 4 \/ 116 <= o)) m mq);
    [ eapply CWS.alloc_free_fresh_unchanged_list with (e_in := empty_env) (m := m) (m_al := m_al) (vars := fn_vars MS.f_perform_air_quarter_step);
        [ intros id b0 ty0 Hg; rewrite PTree.gempty in Hg; discriminate Hg
        | exact Hal_copy
        | eapply Mem.unchanged_on_trans;
            [eapply Mem.unchanged_on_implies; [exact Hu_al_vfc | intros b o (Hvb & Hnsc & _) _; split; [exact Hvb | exact Hnsc]] |]
        | exact Hfr_e ];
      eapply Mem.unchanged_on_trans;
        [eapply Mem.unchanged_on_implies; [exact Hu_w | intros b o (_ & _ & Hrng) _; destruct Hrng as [Hne | [Hlo | Hhi]]; [left; exact Hne | right; left; lia | right; right; lia]]
        | eapply Mem.unchanged_on_implies; [exact Hu_body | intros b o (_ & _ & Hrng) Hvb_w; split; [exact Hvb_w | unfold air_qstep_body_unch_pred; destruct Hrng as [Hne | [Hlo | Hhi]]; [left; exact Hne | right; lia | right; lia]]]]
    | assert (Hu_fr_only : Mem.unchanged_on (fun b _ => b = bm) m_e mq);
      [ eapply free_list_unchanged_P; [| exact Hfr_e];
        intros b0 lo hi Hin _ ->;
        unfold blocks_of_env in Hin; apply list_in_map_inv in Hin as [[id [b1 ty1]] [Heq Hin_e]]; inv Heq;
        apply PTree.elements_complete in Hin_e;
        repeat (rewrite PTree.gsspec in Hin_e; destruct (peq _ _);
          [inv Hin_e; first [exact (Hfr_fl Hvb_bm) | exact (Hfr_cl Hvb_bm) | exact (Hfr_np Hvb_bm)] |]);
        rewrite PTree.gempty in Hin_e; discriminate Hin_e
      | ] ] end.
  split; [reflexivity | split; [eapply Mem.valid_block_unchanged_on; [exact Hu_fr_only | eapply Mem.valid_block_unchanged_on; [exact Hu_body | exact Hvb_bm_w]] |]].
  split; [exact Hu_fr_m |].
  split; [eapply Mem.load_unchanged_on; [exact Hu_fr_only | intros; reflexivity | eapply Mem.load_unchanged_on; [exact Hu_body | intros i Hi; cbn [size_chunk] in Hi; split; [exact Hvb_bm_w | unfold air_qstep_body_unch_pred; right; lia] | exact Hact_w]] |].
  split; [eapply Mem.load_unchanged_on; [exact Hu_fr_only | intros; reflexivity | eapply Mem.load_unchanged_on; [exact Hu_body | intros i Hi; cbn [size_chunk] in Hi; split; [exact Hvb_bm_w | unfold air_qstep_body_unch_pred; right; lia] | exact Hinp_w]] |].
  split; [destruct (Hfl_pres fl0 Hfl0_w) as [fl' Hfl']; exists fl'; eapply Mem.load_unchanged_on; [exact Hu_fr_only | intros; reflexivity | exact Hfl'] |].
  split; [eapply Mem.load_unchanged_on; [exact Hu_fr_only | intros; reflexivity | eapply Mem.load_unchanged_on; [exact Hu_body | intros i Hi; cbn [size_chunk] in Hi; split; [exact Hvb_bm_w | unfold air_qstep_body_unch_pred; right; lia] | exact Hvx_w]] |].
  split; [eapply Mem.load_unchanged_on; [exact Hu_fr_only | intros; reflexivity | eapply Mem.load_unchanged_on; [exact Hu_body | intros i Hi; cbn [size_chunk] in Hi; split; [exact Hvb_bm_w | unfold air_qstep_body_unch_pred; right; lia] | exact Hvz_w]] |].
  split.
  - destruct Hfh_case as [Hu_fh | Lfh_new].
    + exists fh_old; split; [eapply Mem.load_unchanged_on; [exact Hu_fr_only | intros; reflexivity | eapply Mem.load_unchanged_on; [exact Hu_fh | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Hfh_old_w]] | split; assumption].
    + exists fh; split; [eapply Mem.load_unchanged_on; [exact Hu_fr_only | intros; reflexivity | exact Lfh_new] | split; assumption].
  - split.
    + destruct Hfl_ptr_case as [Hu_fl_b | (v_fl & Lfl_w & Hvfl_nn & Lfl_e)].
      * left.
        eapply Mem.unchanged_on_trans;
          [eapply Mem.unchanged_on_implies; [exact Hu_m_vfc | intros b0 o0 [-> Ho] _; split; [exact Hvb_bm | exact Hbm_nsc]] |].
        eapply Mem.unchanged_on_trans;
          [eapply Mem.unchanged_on_implies; [exact Hu_w | intros b0 o0 [-> Ho] _; right; right; lia] |].
        eapply Mem.unchanged_on_trans; [exact Hu_fl_b |].
        eapply Mem.unchanged_on_implies; [exact Hu_fr_only | intros b0 o0 [-> _] _; reflexivity].
      * right.
        match goal with Hfc_ff : eval_funcall _ _ m_l (Internal SC.f_find_floor) [?vx_f; ?vy_f; ?vz_f; Vptr bfl Ptrofs.zero] _ m_ff _ |- _ =>
          exists m_l, vx_f, vy_f, vz_f, bfl, E0, m_ff, (Vsingle fh), v_fl;
          split; [exact Hfr_fl | split; [exact Hvb_fl_l | split; [exact Hu_m_l | split; [exact Hfc_ff |]]]] end.
        split.
        { destruct (Mem.load Mptr m_ff bfl 0) as [v0_ff|] eqn:L0.
          - pose proof (Mem.load_unchanged_on _ _ _ _ _ _ _ Hu_ff_w_bfl ltac:(intros; reflexivity) L0) as L0w.
            congruence.
          - exfalso.
            assert (Hva_w : Mem.valid_access m_w Mptr bfl 0 Readable) by (eapply Mem.load_valid_access; exact Lfl_w).
            assert (Hva_ff : Mem.valid_access m_ff Mptr bfl 0 Readable).
            { destruct Hva_w as [Hp Hal_p]; split; [intros o Ho; eapply (proj2 (Mem.unchanged_on_perm _ _ _ Hu_ff_w_bfl bfl o Cur Readable eq_refl Hvb_fl_ff)); exact (Hp o Ho) | exact Hal_p]. }
            destruct (Mem.valid_access_load m_ff Mptr bfl 0 Hva_ff) as [v0_ff Lv0]; congruence. }
        split; [exact Hvfl_nn |].
        eapply Mem.load_unchanged_on; [exact Hu_fr_only | intros; reflexivity | exact Lfl_e].
    + exists px', py', pz', vy'.
      split; [eapply Mem.load_unchanged_on; [exact Hu_fr_only | intros; reflexivity | exact Lpx'] |].
      split; [eapply Mem.load_unchanged_on; [exact Hu_fr_only | intros; reflexivity | exact Lpy'] |].
      split; [eapply Mem.load_unchanged_on; [exact Hu_fr_only | intros; reflexivity | exact Lpz'] |].
      split; [eapply Mem.load_unchanged_on; [exact Hu_fr_only | intros; reflexivity | exact Lvy'] |].
      split; [| exact Hvy_cases].
      destruct Hpy_cases as [-> | [-> | [-> | Hld_old]]];
        [left; reflexivity | right; left; reflexivity | right; right; split; assumption |].
      rewrite Hfh_old_w in Hld_old; inv Hld_old; right; right; split; assumption.
Qed.

(** **END-TO-END REGION 3 (`OceanCave`) AIR STEP DERIVATION OVER
    `MS.f_perform_air_step`**:
    Executes the FULL 4-quarter-step `MS.f_perform_air_step` + `apply_gravity`
    over `jrb_linked_core lp` and derives BOTH:
    1. Exact 4-quarter-step vertical envelope:
       `f32_fin py' /\ (f32_R py' <= Rmax (f32_R py0) floorCap + Rmax 0 (f32_R vy0) + / 128)%R`
    2. Exact IEEE-754 Binary32 default gravity decrease (`apply_gravity`):
       `f32_fin vy' /\ ((vy' = OpMarioStep.f32_neg75 /\ f32_R vy' = (-75)%R) \/ (f32_R vy' <= f32_R vy0 - 4 + 1 / 2048)%R)`. *)
Theorem op_clight_cave_air_step_gravity_lyapunov :
  forall lp m0 bm b_nc b_o bfl0 o_fl0 ft0 stepArg px0 py0 pz0 vx0 vy0 vz0 act inp fl0 fh0 (floorCap : R) t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    let ge := globalenv lp in
    Ple (Genv.genv_next ge) (Mem.nextblock m0) ->
    Mem.valid_block m0 bm ->
    ~ is_sc_counter_sym ge bm ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
    Int.and stepArg Int.one = Int.zero ->
    Mem.load Mptr m0 bm 136 = Some (Vptr b_o Ptrofs.zero) ->
    b_o <> bm -> Mem.valid_block m0 b_o -> ~ is_sc_counter_sym ge b_o ->
    Mem.load Mptr m0 bm 104 = Some (Vptr bfl0 o_fl0) ->
    0 <= Ptrofs.unsigned o_fl0 <= 1000000 ->
    bfl0 <> bm -> Mem.valid_block m0 bfl0 -> ~ is_sc_counter_sym ge bfl0 ->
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
    (* Non-special airborne action + 0xA (INPUT_A_DOWN = 0) -> default gravity -4.0f *)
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
    (* Cave floor cap & non-wind floor validity scoped to `m0`-unchanged memories *)
    (forall m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff,
       ~ Mem.valid_block m0 b_pf ->
       Mem.valid_block m_ff b_pf ->
       Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ is_sc_counter_sym ge b) m0 m_ff ->
       eval_funcall function_entry2 ge m_ff (Internal SC.f_find_floor)
         [vx_f; vy_f; vz_f; Vptr b_pf Ptrofs.zero] t_ff m_ff' v_ff ->
       (exists fh, v_ff = Vsingle fh /\ f32_fin fh /\ (-11000 <= f32_R fh <= floorCap)%R) /\
       (Mem.load Mptr m_ff' b_pf 0 = Some Vnullptr \/
        exists b_fl o_fl ft,
          Mem.load Mptr m_ff' b_pf 0 = Some (Vptr b_fl o_fl) /\
          0 <= Ptrofs.unsigned o_fl <= 1000000 /\
          b_fl <> bm /\ Mem.valid_block m0 b_fl /\ ~ is_sc_counter_sym ge b_fl /\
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
      (f32_R py' <= Rmax (f32_R py0) floorCap + Rmax 0 (f32_R vy0) + / 128)%R /\
      f32_fin vy' /\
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
  set (D := (Rmax 0 (f32_R vy0) / 4 + / 512)%R).
  assert (HA_hi : (A <= 8000)%R) by (unfold A; apply Rmax_lub; lra).
  assert (HD_b : (0 <= D <= 8)%R) by (unfold D; pose proof (Rmax_l 0 (f32_R vy0)); pose proof (Rmax_r 0 (f32_R vy0)); assert (Rmax 0 (f32_R vy0) <= 30)%R by (apply Rmax_lub; lra); lra).
  set (P := fun (k : Z) (m : mem) =>
    Ple (Genv.genv_next ge) (Mem.nextblock m) /\
    Mem.valid_block m bm /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ is_sc_counter_sym ge b) m0 m /\
    Mem.load Mptr m bm 136 = Some (Vptr b_o Ptrofs.zero) /\
    (exists b_fl o_fl ft,
       Mem.load Mptr m bm 104 = Some (Vptr b_fl o_fl) /\
       0 <= Ptrofs.unsigned o_fl <= 1000000 /\
       b_fl <> bm /\ Mem.valid_block m0 b_fl /\ ~ is_sc_counter_sym ge b_fl /\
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
        (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & px_l & py_l & pz_l & vy_l & Lpx_l & Lpy_l & Lpz_l & Lvy_l & Hfy_l & Hfvy_l & _ & Hy_l & Hvy_l_disj) &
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
    assert (Hu0_ip : Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ is_sc_counter_sym ge b) m0 m_ip).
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
      Mem.unchanged_on (fun b _ => Mem.valid_block m_ip b /\ b <> bm /\ ~ is_sc_counter_sym ge b) m_ip m_ff ->
      eval_funcall function_entry2 ge m_ff (Internal SC.f_find_floor)
        [vx_f; vy_f; vz_f; Vptr b_pf Ptrofs.zero] t_ff m_ff' v_ff ->
      exists fh, v_ff = Vsingle fh /\ f32_fin fh /\ (-11000 <= f32_R fh <= floorCap)%R).
    { intros m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff Hfr_pf Hvb_pf Hu_ip_ff Hfc_ff.
      assert (Hu0_ff : Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ is_sc_counter_sym ge b) m0 m_ff).
      { eapply Mem.unchanged_on_trans; [exact Hu0_ip |].
        eapply Mem.unchanged_on_implies; [exact Hu_ip_ff | intros b0 _ (Hv0 & Hne & Hnsc) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu0_ip | exact Hv0] | split; assumption]]. }
      assert (Hfr_pf0 : ~ Mem.valid_block m0 b_pf)
        by (intros Hv0; apply Hfr_pf; eapply Mem.valid_block_unchanged_on; [exact Hu0_ip | exact Hv0]).
      exact (proj1 (Hff_cap m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff Hfr_pf0 Hvb_pf Hu0_ff Hfc_ff)). }
    destruct (op_clight_air_qstep_cave_vertical_cap lp m_ip bm b_ip b_nc stepArg act inp fl px py pz vx0 vy vz0 fh_m (-11000)%R floorCap tq mq vq
                Hcore Hnb_ip Hbip Hvb_bm_ip Hvb_ip Hvb_nc_ip Hbm_nsc Hsym_nc Hno_ledge
                Hpx_ip Hpy_ip Hpz_ip Hvx_ip Hvy_ip Hvz_ip Ha_ip Hinp_ip Hfl_ip Hfh_ip Hffh Hfh_b Hnshell
                (ex_intro _ _ Hip0) Hip1 (ex_intro _ _ Hip2) Hff_q Hfcq)
      as (_ & Hvb_q & Hu_q & Ha_q & Hinp_q & Hfl_q & Hvx_q & Hvz_q & Hfh_q & Hfl_ptr_q & px_q & py_q & pz_q & vy_q & Hpx_q & Hpy_q & Hpz_q & Hvy_q & Hpy_disj & Hvy_disj).
    assert (HkR : (0 <= IZR k <= 3)%R).
    { split; [change 0%R with (IZR 0); apply IZR_le; lia | change 3%R with (IZR 3); apply IZR_le; lia]. }
    assert (Hpy_abs : (Rabs (f32_R py) <= 16000)%R).
    { unfold Rabs; destruct (Rcase_abs _); nra. }
    assert (Hvy_r : (-100 <= f32_R vy <= 30)%R /\ (f32_R vy <= Rmax 0 (f32_R vy0))%R).
    { destruct Hvyc as [-> | [-> Hge0]].
      - split; [exact Hvy0_b | apply Rmax_r].
      - change (f32_R Float32.zero) with 0%R; split; [lra | apply Rmax_l]. }
    assert (Hvy_abs : (Rabs (f32_R vy) <= 1024)%R) by (unfold Rabs; destruct (Rcase_abs _); lra).
    destruct (f32_air_intended_error_le_1_512 py vy Hfy Hfvy Hpy_abs Hvy_abs) as [Hfy1 Hy1_err].
    assert (Hy1_b : (f32_R py + f32_R vy / 4 - / 512 <= f32_R (OpMarioStep.f32_air_intended py vy) <= f32_R py + f32_R vy / 4 + / 512)%R)
      by (unfold Rabs in Hy1_err; destruct (Rcase_abs _); lra).
    assert (Hk1R : (IZR (k + 1) = IZR k + 1)%R) by (rewrite plus_IZR; lra).
    split; [| exact Hvb_q].
    split; [eapply Ple_trans; [exact Hnb_ip | exact (Mem.unchanged_on_nextblock _ _ _ Hu_q)] |].
    split; [exact Hvb_q |].
    split; [eapply Mem.unchanged_on_trans; [exact Hu0_ip | eapply Mem.unchanged_on_implies; [exact Hu_q | intros b0 o0 (Hv0 & Hne & Hnsc) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu0_ip | exact Hv0] | split; [exact Hnsc | left; exact Hne]]]] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_q | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; split; [exact Hvb_bm_ip | split; [exact Hbm_nsc | right; right; lia]] | exact Hmo_ip] |].
    split.
    + destruct Hfl_ptr_q as [Hu_fl_q | (m_ff & vx_f & vy_f & vz_f & b_pf & t_ff & m_ff' & v_ff & v_fl & Hfr_pf & Hvb_pf & Hu_ip_ff & Hfc_ff & Lfl_ff & Hvfl_nn & Lfl_q)].
      * exists b_fl, o_fl, ft; repeat split; try assumption; try lia;
          eapply Mem.load_unchanged_on; [exact Hu_fl_q | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; split; [reflexivity | lia] | exact Hflp_ip].
      * assert (Hu0_ff : Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ is_sc_counter_sym ge b) m0 m_ff).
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
          [nra | unfold D in *; nra | unfold A in *; pose proof (Rmax_r (f32_R py0) floorCap); nra].
      * destruct Hvy_disj as [-> | [-> Hge]]; [exact Hvyc |].
        right; split; [reflexivity |].
        destruct Hvyc as [-> | [_ Hge0]]; [exact (Hge Hfvy) | exact Hge0].
  - intros j_l m_l0 _ (Hnb & Hvb & Hu0 & Hmo & (b_fl & o_fl & ft & Hflp & Hofl & Hfl_ne & Hvbfl & Hfl_nsc & Lft & Hft_ne) & _ & _ & _ & _ & _ & _ & px & py & pz & _ & Hpx & Hpy & Hpz & _).
    exists b_o, px, py, pz; repeat split; try assumption.
    + eapply Mem.valid_block_unchanged_on; [exact Hu0 | exact Hvbo0].
    + exists b_fl, o_fl, ft; repeat split; try assumption; [lia | lia | eapply Mem.load_unchanged_on; [exact Hu0 | intros; split; [exact Hvbfl | split; assumption] | exact Lft] | left; exact Hfl_ne].
  - intros j_l m_l0 m_pre _ (Hnb & Hvb & _ & _ & _ & Ha & Hinp & [fl Hfl] & _ & _ & _ & _ & _ & _ & vy & _ & _ & _ & Hvy & _) Hu_pre.
    assert (Hdg : CAL.default_grav_ok m_l0 bm vy).
    { exists act, fl, inp; repeat split; try assumption; [left; exact Hcj | right; exact HnoA]. }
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
    destruct ODAP.f32_action_physics_consts_exact as (_ & _ & _ & _ & _ & Hr4 & _).
    assert (HjR : (0 <= IZR j <= 4)%R) by (split; [change 0%R with (IZR 0); apply IZR_le; lia | change 4%R with (IZR 4); apply IZR_le; lia]).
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
    split; [unfold A, D in *; nra |].
    split; [exact Hfvy' |].
    destruct Hvy'_b as [Hcl | Hdec]; [left; exact Hcl | right; unfold vy' in *; rewrite Hr4 in Hdec; lra].
Qed.

(* ======================================================================= *)
(* 3. Master Export Certificate (`OpClightKinematicStepsCertificate`)      *)
(*    Bundling ALL 3 Regions (`OutdoorsBay`, `TunnelAirlock`, `OceanCave`) *)
(*    + Direct `OpMultiWallCornerSeal` Wiring + `OpFindFloorCeilFull`      *)
(* ======================================================================= *)

Record OpClightKinematicStepsCertificate : Prop := mkOpClightKinematicStepsCert {
  cks_region1_air_qstep_wires_multi_corner_seal :=
    @OpClightOutdoorsSeal.op_clight_air_qstep_wires_multi_corner_seal;
  cks_region1_outdoors_bay_seal :=
    @OpClightOutdoorsSeal.op_clight_outdoors_air_step_derives_bay_seal;
  cks_region2_tunnel_airlock_water_seal :=
    @OpClightTunnelSeal.op_clight_water_full_step_tunnel_sealed;
  cks_region3_cave_ground_step :=
    @op_clight_cave_ground_step_floor_capped;
  cks_region3_cave_air_step :=
    @op_clight_cave_air_step_gravity_lyapunov;
  cks_region3_star3_chest_floor_cap_neg2812 :=
    @op_find_floor_star3_chest_cap_R;
  cks_region3_cave_all1219_floor_cap_neg2527 :=
    @op_find_floor_cave_all1219_cap_R
}.

Theorem op_clight_kinematic_steps_certified : OpClightKinematicStepsCertificate.
Proof. constructor. Qed.

(* Per-constructor constructive non-vacuity witnesses #5 (cave_ground) & #6 (cave_air) *)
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
From SM64.Proofs.Generic Require FlocqRoundingModes.
From SM64.Proofs.Linked Require
  JRBLinkCore OpMarioStep OpSurfaceCollision OpPerformStepLoops
  OpFindFloorCeilFull OpDischargeActionPhysics OpRegionPartition
  OpWallCollisionPushout OpMultiWallCornerSeal
  OpUnified0xAInvariant OpGSineTable OpSaveChainAndFraming OpSaveFileRestA
  OpGSineTableReadOnly
  OpClightStepHelpers OpClightStepLoops OpClightWriteSets OpClightAirStepLoop
  OpClightAirQStepBody OpClightRwrCore OpClightTunnelSeal
  OpClightOutdoorsSeal OpClightKinematicSteps OpClightRegionBridge.

Local Open Scope Z_scope.

Module M    := SM64.Generated.mario.
Module MS   := SM64.Generated.mario_step.
Module MAS  := SM64.Generated.mario_actions_submerged.
Module MU   := SM64.Generated.math_util.
Module SC   := SM64.Generated.surface_collision.
Module OUI  := OpUnified0xAInvariant.
Module OSCF := OpSaveChainAndFraming.
Module GSR  := OpGSineTableReadOnly.
Module WCP  := OpWallCollisionPushout.
Module MWC  := OpMultiWallCornerSeal.
Module CSH  := OpClightStepHelpers.
Module CSL  := OpClightStepLoops.
Module CWS  := OpClightWriteSets.
Module AQB  := OpClightAirQStepBody.
Module CRC  := OpClightRwrCore.
Module CTS  := OpClightTunnelSeal.
Module COS  := OpClightOutdoorsSeal.
Module CKS  := OpClightKinematicSteps.
Module CRB  := OpClightRegionBridge.

Local Notation f32_R x   := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).
From SM64.Proofs.Linked Require Import OpClightRegionWitnessSC OpClightRegionWitnessFloor.

Theorem op_clight_region_bridge_cave_ground_precond_inhabited :
  forall lp bsin m_init,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) MU._gSineTable = Some bsin ->
    Genv.init_mem (Ctypes.program_of_program lp) = Some m_init ->
    let ge := globalenv lp in
    exists bm s0 b_nc b_o bfl0 o_fl0 ny0 act,
      let m0 := CRB.crs_mem s0 in
      CRB.jrb_clight_region_inv lp bm bsin s0 /\
      CRB.crs_reg s0 = OUI.OceanCave /\
      ~ CRC.is_sc_counter_sym ge bm /\
      Genv.find_symbol ge SC._gNumCalls = Some b_nc /\
      Mem.load Mptr m0 bm 136 = Some (Vptr b_o Ptrofs.zero) /\
      b_o <> bm /\ Mem.valid_block m0 b_o /\ ~ CRC.is_sc_counter_sym ge b_o /\
      Mem.load Mptr m0 bm 104 = Some (Vptr bfl0 o_fl0) /\
      0 <= Ptrofs.unsigned o_fl0 <= 1000000 /\
      bfl0 <> bm /\ Mem.valid_block m0 bfl0 /\ ~ CRC.is_sc_counter_sym ge bfl0 /\
      Mem.load Mfloat32 m0 bfl0 (Ptrofs.unsigned o_fl0 + 32) = Some (Vsingle ny0) /\
      Mem.load Mint32 m0 bm 12 = Some (Vint act) /\
      Int.and act (Int.repr 65536) = Int.zero /\
      (f32_R (CRB.crs_py s0) <= -2812)%R /\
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
            Mem.load Mfloat32 m0 b_fl (Ptrofs.unsigned o_fl + 32) = Some (Vsingle ny))).
Proof.
  intros lp bsin m_init Hcore Hsym Hinit ge.
  destruct (init_mem_sc_globals_zero lp bsin m_init Hcore Hsym Hinit)
    as (m_sc & b_dyn & b_stat & b_nc & b_cam & Hge_nb & Hgv0 & Hv_sin0 & Hnb_sin0 & Hsin0 &
        Hsdyn & Hsstat & Hsnc & Hscam & _ & _ & _ & _ & Hdyn_nsc & Hstat_nsc & _ & _ & Hnull_sc & _).
  fold ge in Hge_nb, Hgv0, Hsdyn, Hsstat, Hsnc, Hscam, Hdyn_nsc, Hstat_nsc.
  destruct (Mem.alloc m_sc 0 256) as [m_a1 bm] eqn:Hal1.
  destruct (Mem.alloc m_a1 0 4) as [m_a2 b_o] eqn:Hal2.
  destruct (Mem.alloc m_a2 0 48) as [m_a3 bfl0] eqn:Hal3.
  assert (Hfr_bm : ~ Mem.valid_block m_sc bm) by (eapply Mem.fresh_block_alloc; exact Hal1).
  assert (Hfr_bo : ~ Mem.valid_block m_sc b_o) by (intros Hv; eapply Mem.fresh_block_alloc; [exact Hal2 | eapply Mem.valid_block_alloc; [exact Hal1 | exact Hv]]).
  assert (Hfr_fl : ~ Mem.valid_block m_sc bfl0) by (intros Hv; eapply Mem.fresh_block_alloc; [exact Hal3 | eapply Mem.valid_block_alloc; [exact Hal2 | eapply Mem.valid_block_alloc; [exact Hal1 | exact Hv]]]).
  assert (Hbo_ne : b_o <> bm) by (intros ->; eapply Mem.fresh_block_alloc; [exact Hal2 | eapply Mem.valid_new_block; exact Hal1]).
  assert (Hfl_ne : bfl0 <> bm) by (intros ->; eapply Mem.fresh_block_alloc; [exact Hal3 | eapply Mem.valid_block_alloc; [exact Hal2 | eapply Mem.valid_new_block; exact Hal1]]).
  assert (Hne_sin : bsin <> bm) by (intros ->; exact (Hfr_bm Hv_sin0)).
  assert (Hne_sin_bo : bsin <> b_o) by (intros ->; exact (Hfr_bo Hv_sin0)).
  assert (Hne_sin_fl : bsin <> bfl0) by (intros ->; exact (Hfr_fl Hv_sin0)).
  assert (Hbm_nsc : ~ CRC.is_sc_counter_sym ge bm) by (intros (id & Hs & _); exact (Hfr_bm (Hgv0 id bm Hs))).
  assert (Hbo_nsc : ~ CRC.is_sc_counter_sym ge b_o) by (intros (id & Hs & _); exact (Hfr_bo (Hgv0 id b_o Hs))).
  assert (Hfl_nsc : ~ CRC.is_sc_counter_sym ge bfl0) by (intros (id & Hs & _); exact (Hfr_fl (Hgv0 id bfl0 Hs))).
  assert (Hdyn_ne : b_dyn <> bm) by (intros ->; exact (Hfr_bm (Hgv0 _ _ Hsdyn))).
  assert (Hstat_ne : b_stat <> bm) by (intros ->; exact (Hfr_bm (Hgv0 _ _ Hsstat))).
  assert (Hva_bm : forall ch ofs, 0 <= ofs -> ofs + size_chunk ch <= 256 -> (align_chunk ch | ofs) -> Mem.valid_access m_a3 ch bm ofs Writable).
  { intros ch ofs Ho1 Ho2 Hal; split; [intros o Ho; eapply Mem.perm_implies; [eapply Mem.perm_alloc_1; [exact Hal3 | eapply Mem.perm_alloc_1; [exact Hal2 | eapply Mem.perm_alloc_2; [exact Hal1 | lia]]] | apply perm_F_any] | exact Hal]. }
  assert (Hva_fl32 : Mem.valid_access m_a3 Mfloat32 bfl0 32 Writable).
  { split; [intros o Ho; cbn [size_chunk] in Ho; eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact Hal3 | lia] | apply perm_F_any] | cbn [align_chunk]; exists 8; lia]. }
  set (px0 := OpSurfaceCollision.f32_z (-1800)).
  set (py0 := OpSurfaceCollision.f32_z (-2966)).
  set (pz0 := OpSurfaceCollision.f32_z (-1700)).
  set (z0  := OpSurfaceCollision.f32_z 0).
  set (one := OpSurfaceCollision.f32_z 1).
  destruct (Mem.valid_access_store m_a3 Mfloat32 bm 60 (Vsingle px0) (Hva_bm Mfloat32 60 ltac:(lia) ltac:(cbn; lia) (ex_intro _ 15 eq_refl))) as [m1 Hs1].
  destruct (Mem.valid_access_store m1 Mfloat32 bm 64 (Vsingle py0) ltac:(eapply Mem.store_valid_access_1; [exact Hs1 | apply Hva_bm; [lia | cbn; lia | cbn [align_chunk]; exists 16; lia]])) as [m2 Hs2].
  destruct (Mem.valid_access_store m2 Mfloat32 bm 68 (Vsingle pz0) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [lia | cbn; lia | cbn [align_chunk]; exists 17; lia])) as [m3 Hs3].
  destruct (Mem.valid_access_store m3 Mfloat32 bm 72 (Vsingle z0) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [lia | cbn; lia | cbn [align_chunk]; exists 18; lia])) as [m4 Hs4].
  destruct (Mem.valid_access_store m4 Mfloat32 bm 76 (Vsingle z0) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [lia | cbn; lia | cbn [align_chunk]; exists 19; lia])) as [m5 Hs5].
  destruct (Mem.valid_access_store m5 Mfloat32 bm 80 (Vsingle z0) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [lia | cbn; lia | cbn [align_chunk]; exists 20; lia])) as [m6 Hs6].
  destruct (Mem.valid_access_store m6 Mfloat32 bm 84 (Vsingle z0) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [lia | cbn; lia | cbn [align_chunk]; exists 21; lia])) as [m7 Hs7].
  destruct (Mem.valid_access_store m7 Mint32 bm 12 (Vint Int.zero) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [lia | cbn; lia | cbn [align_chunk]; exists 3; lia])) as [m8 Hs8].
  destruct (Mem.valid_access_store m8 Mptr bm 136 (Vptr b_o Ptrofs.zero) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [lia | cbv [size_chunk Mptr Archi.ptr64]; lia | cbv [align_chunk Mptr Archi.ptr64]; exists 34; lia])) as [m9 Hs9].
  destruct (Mem.valid_access_store m9 Mptr bm 104 (Vptr bfl0 Ptrofs.zero) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [lia | cbv [size_chunk Mptr Archi.ptr64]; lia | cbv [align_chunk Mptr Archi.ptr64]; exists 26; lia])) as [m10 Hs10].
  destruct (Mem.valid_access_store m10 Mfloat32 bfl0 32 (Vsingle one) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); exact Hva_fl32)) as [m0 Hs11].
  assert (Hu_init : Mem.unchanged_on (fun b _ => Mem.valid_block m_sc b) m_sc m0).
  { eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact Hal1 |].
    eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact Hal2 |].
    eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact Hal3 |].
    repeat (match goal with Hst : Mem.store _ ?mA _ _ _ = Some _ |- Mem.unchanged_on _ ?mA _ =>
      first [ eapply Mem.store_unchanged_on; [exact Hst | intros _ _ Hv; first [exact (Hfr_bm Hv) | exact (Hfr_fl Hv)]]
            | eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst | intros _ _ Hv; first [exact (Hfr_bm Hv) | exact (Hfr_fl Hv)]] |] ] end). }
  assert (Hu_sin : Mem.unchanged_on (fun b _ => b = bsin) m_sc m0)
    by (eapply Mem.unchanged_on_implies; [exact Hu_init | intros b _ -> _; exact Hv_sin0]).
  assert (Hvb_bm0 : Mem.valid_block m0 bm)
    by (repeat (eapply Mem.store_valid_block_1; [eassumption |]); eapply Mem.valid_block_alloc; [exact Hal3 | eapply Mem.valid_block_alloc; [exact Hal2 | eapply Mem.valid_new_block; exact Hal1]]).
  assert (Hvb_bo0 : Mem.valid_block m0 b_o)
    by (repeat (eapply Mem.store_valid_block_1; [eassumption |]); eapply Mem.valid_block_alloc; [exact Hal3 | eapply Mem.valid_new_block; exact Hal2]).
  assert (Hvb_fl0 : Mem.valid_block m0 bfl0)
    by (repeat (eapply Mem.store_valid_block_1; [eassumption |]); eapply Mem.valid_new_block; exact Hal3).
  assert (Hnoblk0 : OSCF.mem_no_blk_ptr bsin m0).
  { repeat (first [ eapply OpSaveFileRestA.osr_mem_store_no_blk; [| | eassumption]; [| cbn; first [exact I | exact (not_eq_sym Hne_sin_bo) | exact (not_eq_sym Hne_sin_fl)]]
                  | eapply OpSaveFileRestA.osr_mem_alloc_no_blk; [| eassumption] ]); exact Hnb_sin0. }
  assert (Hfx0 : f32_fin px0) by (vm_compute; reflexivity).
  assert (Hfy0 : f32_fin py0 /\ f32_R py0 = (-2966)%R) by (destruct (OpFindFloorCeilFull.f32_z_exact (-2966) ltac:(lia)) as [Hr Hf]; unfold py0; split; [exact Hf | rewrite Hr; lra]).
  assert (Hfz0 : f32_fin pz0) by (vm_compute; reflexivity).
  assert (Hf0 : f32_fin z0 /\ f32_R z0 = 0%R) by (destruct (OpFindFloorCeilFull.f32_z_exact 0 ltac:(lia)) as [Hr Hf]; unfold z0; split; [exact Hf | rewrite Hr; lra]).
  assert (Hnb_m0 : Ple (Genv.genv_next ge) (Mem.nextblock m0))
    by (eapply Ple_trans; [exact Hge_nb | exact (Mem.unchanged_on_nextblock _ _ _ Hu_init)]).
  set (s0 := CRB.mkJRBA1ClightRegionState m0 px0 py0 pz0 z0 z0 z0 z0 OUI.OceanCave).
  exists bm, s0, b_nc, b_o, bfl0, Ptrofs.zero, one, Int.zero.
  unfold CRB.jrb_clight_region_inv, s0; cbn [CRB.crs_mem CRB.crs_px CRB.crs_py CRB.crs_pz CRB.crs_vx CRB.crs_vy CRB.crs_vz CRB.crs_fvel CRB.crs_reg].
  repeat (match goal with |- _ /\ _ => split end);
    try assumption; try reflexivity;
    try (eapply Mem.valid_block_unchanged_on; [exact Hu_sin | exact Hv_sin0]);
    try (exact (OpGSineTable.gSineTable_intact_unchanged m_sc m0 bsin Hu_sin Hsin0));
    try (destruct Hfy0 as [Hfy1 Hry1]; destruct Hf0 as [Hf01 Hr01]; assumption);
    try cnv_load;
    try (rewrite Ptrofs.unsigned_zero; lia);
    try (rewrite Ptrofs.unsigned_zero; cbn [Z.add]; rewrite (Mem.load_store_same _ _ _ _ _ _ Hs11); reflexivity);
    try (match goal with |- Int.and _ _ = Int.zero => vm_compute; reflexivity end);
    try (destruct Hfy0 as [_ Hry1]; rewrite Hry1; lra);
    try (destruct Hf0 as [_ Hr01]; rewrite Hr01; lra);
    try (destruct Hfy0 as [_ Hry1]; destruct Hf0 as [_ Hr01];
         rewrite Hry1, Hr01;
         rewrite (proj2 (proj2 (proj2 OUI.grav_potential_values)) 4%R 0%R ltac:(lra));
         unfold CRB.cave_slack; destruct (Rle_dec 0%R (-1)%R); [lra |]; destruct (Rle_dec 0%R 0%R); lra).
  - (* `Hff_cap`: discharged by `op_find_floor_empty_partitions`! *)
    intros m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff Hfr_pf Hvb_pf Hu_m0 Hfc_ff.
    assert (Hnull0 : forall cz cx, 0 <= cz < 16 -> 0 <= cx < 16 ->
      Mem.loadv Mint32 m0 (Vptr b_dyn (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs cz cx 0))) = Some Vnullptr /\
      Mem.loadv Mint32 m0 (Vptr b_stat (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs cz cx 0))) = Some Vnullptr).
    { intros cz cx Hcz Hcx; split;
        [ eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu_init | intros; exact (Hgv0 _ _ Hsdyn) | exact (proj1 (Hnull_sc cz cx 0 Hcz Hcx ltac:(lia)))]
        | eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu_init | intros; exact (Hgv0 _ _ Hsstat) | exact (proj2 (Hnull_sc cz cx 0 Hcz Hcx ltac:(lia)))] ]. }
    destruct (op_find_floor_empty_partitions lp m0 bm b_dyn b_stat m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff
                Hcore Hnb_m0 Hsdyn Hsstat Hdyn_ne Hstat_ne Hdyn_nsc Hstat_nsc Hnull0 Hfr_pf Hvb_pf Hu_m0 Hfc_ff)
      as [-> Lpf].
    pose proof (OpFindFloorCeilFull.f32_z_exact (-11000) ltac:(lia)) as [Hr_n11 Hf_n11].
    split; [exists (OpSurfaceCollision.f32_z (-11000)); split; [reflexivity | split; [exact Hf_n11 | rewrite Hr_n11; lra]] | left; exact Lpf].
Qed.

(** **PER-CONSTRUCTOR CONSTRUCTIVE NON-VACUITY WITNESS `#6` (`crs_cave_air_step`)**:
    From `Genv.init_mem (program_of_program lp) = Some m_init`, allocates real
    CompCert blocks `bm`, `b_o`, `bfl0` with `pos = (-1800, -2966, -1700)`,
    `vel = (0,0,0,0)`, `act = 0`, `inp = 0` (0xA!), `fl0 = 0`, `fh0 = -2966`,
    `m->marioObj = b_o`, `m->floor = bfl0` (`type = 0 <> 56`), and jointly
    satisfies `CRB.jrb_clight_region_inv` (`OceanCave`) AND EVERY precondition of
    `crs_cave_air_step` (including ALL 12 default-gravity action/input guards
    AND `Hff_cap`, discharged directly by `op_find_floor_empty_partitions`)! *)
Theorem op_clight_region_bridge_cave_air_precond_inhabited :
  forall lp bsin m_init,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) MU._gSineTable = Some bsin ->
    Genv.init_mem (Ctypes.program_of_program lp) = Some m_init ->
    let ge := globalenv lp in
    exists bm s0 b_nc b_o bfl0 o_fl0 ft0 stepArg act inp fl0 fh0,
      let m0 := CRB.crs_mem s0 in
      CRB.jrb_clight_region_inv lp bm bsin s0 /\
      CRB.crs_reg s0 = OUI.OceanCave /\
      ~ CRC.is_sc_counter_sym ge bm /\
      Genv.find_symbol ge SC._gNumCalls = Some b_nc /\
      Int.and stepArg Int.one = Int.zero /\
      Mem.load Mptr m0 bm 136 = Some (Vptr b_o Ptrofs.zero) /\
      b_o <> bm /\ Mem.valid_block m0 b_o /\ ~ CRC.is_sc_counter_sym ge b_o /\
      Mem.load Mptr m0 bm 104 = Some (Vptr bfl0 o_fl0) /\
      0 <= Ptrofs.unsigned o_fl0 <= 1000000 /\
      bfl0 <> bm /\ Mem.valid_block m0 bfl0 /\ ~ CRC.is_sc_counter_sym ge bfl0 /\
      Mem.load Mint16signed m0 bfl0 (Ptrofs.unsigned o_fl0) = Some (Vint ft0) /\
      Int.signed ft0 <> 56 /\
      Mem.load Mint32 m0 bm 12 = Some (Vint act) /\
      Mem.load Mint16unsigned m0 bm 2 = Some (Vint inp) /\
      Mem.load Mint32 m0 bm 4 = Some (Vint fl0) /\
      Mem.load Mfloat32 m0 bm 112 = Some (Vsingle fh0) /\
      Int.and act (Int.repr 65536) = Int.zero /\
      act <> Int.repr OpPerformStepLoops.PSL_ACT_FLYING /\
      act <> Int.repr OpMarioStep.c_ACT_TWIRLING /\
      act <> Int.repr OpMarioStep.c_ACT_SHOT_FROM_CANNON /\
      act <> Int.repr OpMarioStep.c_ACT_LONG_JUMP /\
      act <> Int.repr OpMarioStep.c_ACT_SLIDE_KICK /\
      act <> Int.repr OpMarioStep.c_ACT_BBH_ENTER_SPIN /\
      act <> Int.repr OpMarioStep.c_ACT_LAVA_BOOST /\
      act <> Int.repr OpMarioStep.c_ACT_FALL_AFTER_STAR_GRAB /\
      act <> Int.repr OpMarioStep.c_ACT_GETTING_BLOWN /\
      Int.and act (Int.repr OpMarioStep.c_ACT_FLAG_METAL_WATER) = Int.zero /\
      Int.and act (Int.repr OpMarioStep.c_ACT_FLAG_CONTROL_JUMP_HT) = Int.zero /\
      Int.and inp (Int.repr OpMarioStep.c_INPUT_A_DOWN) = Int.zero /\
      f32_fin fh0 /\
      (-11000 <= f32_R (CRB.crs_py s0))%R /\
      (-11000 <= f32_R fh0 <= -2812)%R /\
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
            Int.signed ft <> 56)).
Proof.
  intros lp bsin m_init Hcore Hsym Hinit ge.
  destruct (init_mem_sc_globals_zero lp bsin m_init Hcore Hsym Hinit)
    as (m_sc & b_dyn & b_stat & b_nc & b_cam & Hge_nb & Hgv0 & Hv_sin0 & Hnb_sin0 & Hsin0 &
        Hsdyn & Hsstat & Hsnc & Hscam & _ & _ & _ & _ & Hdyn_nsc & Hstat_nsc & _ & _ & Hnull_sc & _).
  fold ge in Hge_nb, Hgv0, Hsdyn, Hsstat, Hsnc, Hscam, Hdyn_nsc, Hstat_nsc.
  destruct (Mem.alloc m_sc 0 256) as [m_a1 bm] eqn:Hal1.
  destruct (Mem.alloc m_a1 0 4) as [m_a2 b_o] eqn:Hal2.
  destruct (Mem.alloc m_a2 0 48) as [m_a3 bfl0] eqn:Hal3.
  assert (Hfr_bm : ~ Mem.valid_block m_sc bm) by (eapply Mem.fresh_block_alloc; exact Hal1).
  assert (Hfr_bo : ~ Mem.valid_block m_sc b_o) by (intros Hv; eapply Mem.fresh_block_alloc; [exact Hal2 | eapply Mem.valid_block_alloc; [exact Hal1 | exact Hv]]).
  assert (Hfr_fl : ~ Mem.valid_block m_sc bfl0) by (intros Hv; eapply Mem.fresh_block_alloc; [exact Hal3 | eapply Mem.valid_block_alloc; [exact Hal2 | eapply Mem.valid_block_alloc; [exact Hal1 | exact Hv]]]).
  assert (Hbo_ne : b_o <> bm) by (intros ->; eapply Mem.fresh_block_alloc; [exact Hal2 | eapply Mem.valid_new_block; exact Hal1]).
  assert (Hfl_ne : bfl0 <> bm) by (intros ->; eapply Mem.fresh_block_alloc; [exact Hal3 | eapply Mem.valid_block_alloc; [exact Hal2 | eapply Mem.valid_new_block; exact Hal1]]).
  assert (Hne_sin : bsin <> bm) by (intros ->; exact (Hfr_bm Hv_sin0)).
  assert (Hne_sin_bo : bsin <> b_o) by (intros ->; exact (Hfr_bo Hv_sin0)).
  assert (Hne_sin_fl : bsin <> bfl0) by (intros ->; exact (Hfr_fl Hv_sin0)).
  assert (Hbm_nsc : ~ CRC.is_sc_counter_sym ge bm) by (intros (id & Hs & _); exact (Hfr_bm (Hgv0 id bm Hs))).
  assert (Hbo_nsc : ~ CRC.is_sc_counter_sym ge b_o) by (intros (id & Hs & _); exact (Hfr_bo (Hgv0 id b_o Hs))).
  assert (Hfl_nsc : ~ CRC.is_sc_counter_sym ge bfl0) by (intros (id & Hs & _); exact (Hfr_fl (Hgv0 id bfl0 Hs))).
  assert (Hdyn_ne : b_dyn <> bm) by (intros ->; exact (Hfr_bm (Hgv0 _ _ Hsdyn))).
  assert (Hstat_ne : b_stat <> bm) by (intros ->; exact (Hfr_bm (Hgv0 _ _ Hsstat))).
  assert (Hva_bm : forall ch ofs, 0 <= ofs -> ofs + size_chunk ch <= 256 -> (align_chunk ch | ofs) -> Mem.valid_access m_a3 ch bm ofs Writable).
  { intros ch ofs Ho1 Ho2 Hal; split; [intros o Ho; eapply Mem.perm_implies; [eapply Mem.perm_alloc_1; [exact Hal3 | eapply Mem.perm_alloc_1; [exact Hal2 | eapply Mem.perm_alloc_2; [exact Hal1 | lia]]] | apply perm_F_any] | exact Hal]. }
  assert (Hva_fl0 : Mem.valid_access m_a3 Mint16signed bfl0 0 Writable).
  { split; [intros o Ho; cbn [size_chunk] in Ho; eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact Hal3 | lia] | apply perm_F_any] | cbn [align_chunk]; exists 0; lia]. }
  set (px0 := OpSurfaceCollision.f32_z (-1800)).
  set (py0 := OpSurfaceCollision.f32_z (-2966)).
  set (pz0 := OpSurfaceCollision.f32_z (-1700)).
  set (z0  := OpSurfaceCollision.f32_z 0).
  destruct (Mem.valid_access_store m_a3 Mfloat32 bm 60 (Vsingle px0) (Hva_bm Mfloat32 60 ltac:(lia) ltac:(cbn; lia) (ex_intro _ 15 eq_refl))) as [m1 Hs1].
  destruct (Mem.valid_access_store m1 Mfloat32 bm 64 (Vsingle py0) ltac:(eapply Mem.store_valid_access_1; [exact Hs1 | apply Hva_bm; [lia | cbn; lia | cbn [align_chunk]; exists 16; lia]])) as [m2 Hs2].
  destruct (Mem.valid_access_store m2 Mfloat32 bm 68 (Vsingle pz0) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [lia | cbn; lia | cbn [align_chunk]; exists 17; lia])) as [m3 Hs3].
  destruct (Mem.valid_access_store m3 Mfloat32 bm 72 (Vsingle z0) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [lia | cbn; lia | cbn [align_chunk]; exists 18; lia])) as [m4 Hs4].
  destruct (Mem.valid_access_store m4 Mfloat32 bm 76 (Vsingle z0) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [lia | cbn; lia | cbn [align_chunk]; exists 19; lia])) as [m5 Hs5].
  destruct (Mem.valid_access_store m5 Mfloat32 bm 80 (Vsingle z0) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [lia | cbn; lia | cbn [align_chunk]; exists 20; lia])) as [m6 Hs6].
  destruct (Mem.valid_access_store m6 Mfloat32 bm 84 (Vsingle z0) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [lia | cbn; lia | cbn [align_chunk]; exists 21; lia])) as [m7 Hs7].
  destruct (Mem.valid_access_store m7 Mint32 bm 12 (Vint Int.zero) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [lia | cbn; lia | cbn [align_chunk]; exists 3; lia])) as [m8 Hs8].
  destruct (Mem.valid_access_store m8 Mint16unsigned bm 2 (Vint Int.zero) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [lia | cbn; lia | cbn [align_chunk]; exists 1; lia])) as [m9 Hs9].
  destruct (Mem.valid_access_store m9 Mint32 bm 4 (Vint Int.zero) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [lia | cbn; lia | cbn [align_chunk]; exists 1; lia])) as [m10 Hs10].
  destruct (Mem.valid_access_store m10 Mfloat32 bm 112 (Vsingle py0) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [lia | cbn; lia | cbn [align_chunk]; exists 28; lia])) as [m11 Hs11].
  destruct (Mem.valid_access_store m11 Mptr bm 136 (Vptr b_o Ptrofs.zero) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [lia | cbv [size_chunk Mptr Archi.ptr64]; lia | cbv [align_chunk Mptr Archi.ptr64]; exists 34; lia])) as [m12 Hs12].
  destruct (Mem.valid_access_store m12 Mptr bm 104 (Vptr bfl0 Ptrofs.zero) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [lia | cbv [size_chunk Mptr Archi.ptr64]; lia | cbv [align_chunk Mptr Archi.ptr64]; exists 26; lia])) as [m13 Hs13].
  destruct (Mem.valid_access_store m13 Mint16signed bfl0 0 (Vint Int.zero) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); exact Hva_fl0)) as [m0 Hs14].
  assert (Hu_init : Mem.unchanged_on (fun b _ => Mem.valid_block m_sc b) m_sc m0).
  { eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact Hal1 |].
    eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact Hal2 |].
    eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact Hal3 |].
    repeat (match goal with Hst : Mem.store _ ?mA _ _ _ = Some _ |- Mem.unchanged_on _ ?mA _ =>
      first [ eapply Mem.store_unchanged_on; [exact Hst | intros _ _ Hv; first [exact (Hfr_bm Hv) | exact (Hfr_fl Hv)]]
            | eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst | intros _ _ Hv; first [exact (Hfr_bm Hv) | exact (Hfr_fl Hv)]] |] ] end). }
  assert (Hu_sin : Mem.unchanged_on (fun b _ => b = bsin) m_sc m0)
    by (eapply Mem.unchanged_on_implies; [exact Hu_init | intros b _ -> _; exact Hv_sin0]).
  assert (Hvb_bm0 : Mem.valid_block m0 bm)
    by (repeat (eapply Mem.store_valid_block_1; [eassumption |]); eapply Mem.valid_block_alloc; [exact Hal3 | eapply Mem.valid_block_alloc; [exact Hal2 | eapply Mem.valid_new_block; exact Hal1]]).
  assert (Hvb_bo0 : Mem.valid_block m0 b_o)
    by (repeat (eapply Mem.store_valid_block_1; [eassumption |]); eapply Mem.valid_block_alloc; [exact Hal3 | eapply Mem.valid_new_block; exact Hal2]).
  assert (Hvb_fl0 : Mem.valid_block m0 bfl0)
    by (repeat (eapply Mem.store_valid_block_1; [eassumption |]); eapply Mem.valid_new_block; exact Hal3).
  assert (Hnoblk0 : OSCF.mem_no_blk_ptr bsin m0).
  { repeat (first [ eapply OpSaveFileRestA.osr_mem_store_no_blk; [| | eassumption]; [| cbn; first [exact I | exact (not_eq_sym Hne_sin_bo) | exact (not_eq_sym Hne_sin_fl)]]
                  | eapply OpSaveFileRestA.osr_mem_alloc_no_blk; [| eassumption] ]); exact Hnb_sin0. }
  assert (Hfx0 : f32_fin px0) by (vm_compute; reflexivity).
  assert (Hfy0 : f32_fin py0 /\ f32_R py0 = (-2966)%R) by (destruct (OpFindFloorCeilFull.f32_z_exact (-2966) ltac:(lia)) as [Hr Hf]; unfold py0; split; [exact Hf | rewrite Hr; lra]).
  assert (Hfz0 : f32_fin pz0) by (vm_compute; reflexivity).
  assert (Hf0 : f32_fin z0 /\ f32_R z0 = 0%R) by (destruct (OpFindFloorCeilFull.f32_z_exact 0 ltac:(lia)) as [Hr Hf]; unfold z0; split; [exact Hf | rewrite Hr; lra]).
  assert (Hnb_m0 : Ple (Genv.genv_next ge) (Mem.nextblock m0))
    by (eapply Ple_trans; [exact Hge_nb | exact (Mem.unchanged_on_nextblock _ _ _ Hu_init)]).
  set (s0 := CRB.mkJRBA1ClightRegionState m0 px0 py0 pz0 z0 z0 z0 z0 OUI.OceanCave).
  exists bm, s0, b_nc, b_o, bfl0, Ptrofs.zero, Int.zero, Int.zero, Int.zero, Int.zero, Int.zero, py0.
  unfold CRB.jrb_clight_region_inv, s0; cbn [CRB.crs_mem CRB.crs_px CRB.crs_py CRB.crs_pz CRB.crs_vx CRB.crs_vy CRB.crs_vz CRB.crs_fvel CRB.crs_reg].
  repeat (match goal with |- _ /\ _ => split end);
    try assumption; try reflexivity;
    try (eapply Mem.valid_block_unchanged_on; [exact Hu_sin | exact Hv_sin0]);
    try (exact (OpGSineTable.gSineTable_intact_unchanged m_sc m0 bsin Hu_sin Hsin0));
    try (destruct Hfy0 as [Hfy1 Hry1]; destruct Hf0 as [Hf01 Hr01]; assumption);
    try cnv_load;
    try (rewrite Ptrofs.unsigned_zero; lia);
    try (rewrite Ptrofs.unsigned_zero; rewrite (Mem.load_store_same _ _ _ _ _ _ Hs14); reflexivity);
    try (match goal with |- Int.and _ _ = Int.zero => vm_compute; reflexivity end);
    try (match goal with
         | |- Int.zero <> Int.repr _ => intro Hc; apply (f_equal Int.unsigned) in Hc; vm_compute in Hc; discriminate Hc
         | |- Int.signed Int.zero <> 56 => rewrite Int.signed_zero; lia end);
    try (destruct Hfy0 as [_ Hry1]; rewrite Hry1; lra);
    try (destruct Hf0 as [_ Hr01]; rewrite Hr01; lra);
    try (destruct Hfy0 as [_ Hry1]; destruct Hf0 as [_ Hr01];
         rewrite Hry1, Hr01;
         rewrite (proj2 (proj2 (proj2 OUI.grav_potential_values)) 4%R 0%R ltac:(lra));
         unfold CRB.cave_slack; destruct (Rle_dec 0%R (-1)%R); [lra |]; destruct (Rle_dec 0%R 0%R); lra).
  - (* `Hff_cap`: discharged by `op_find_floor_empty_partitions`! *)
    intros m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff Hfr_pf Hvb_pf Hu_m0 Hfc_ff.
    assert (Hnull0 : forall cz cx, 0 <= cz < 16 -> 0 <= cx < 16 ->
      Mem.loadv Mint32 m0 (Vptr b_dyn (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs cz cx 0))) = Some Vnullptr /\
      Mem.loadv Mint32 m0 (Vptr b_stat (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs cz cx 0))) = Some Vnullptr).
    { intros cz cx Hcz Hcx; split;
        [ eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu_init | intros; exact (Hgv0 _ _ Hsdyn) | exact (proj1 (Hnull_sc cz cx 0 Hcz Hcx ltac:(lia)))]
        | eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu_init | intros; exact (Hgv0 _ _ Hsstat) | exact (proj2 (Hnull_sc cz cx 0 Hcz Hcx ltac:(lia)))] ]. }
    destruct (op_find_floor_empty_partitions lp m0 bm b_dyn b_stat m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff
                Hcore Hnb_m0 Hsdyn Hsstat Hdyn_ne Hstat_ne Hdyn_nsc Hstat_nsc Hnull0 Hfr_pf Hvb_pf Hu_m0 Hfc_ff)
      as [-> Lpf].
    pose proof (OpFindFloorCeilFull.f32_z_exact (-11000) ltac:(lia)) as [Hr_n11 Hf_n11].
    split; [exists (OpSurfaceCollision.f32_z (-11000)); split; [reflexivity | split; [exact Hf_n11 | rewrite Hr_n11; lra]] | left; exact Lpf].
Qed.

(** Helper: `resolve_and_return_wall_collisions` leaves `pos` untouched (`dx' = dx0`,
    `dz' = dz0`) and leaves all non-`b_pos`, non-`b_nc` blocks untouched whenever the
    cell's dynamic wall list is `Vnullptr` and the static wall list is either `Vnullptr`
    (used in Witness `#4`) OR a 1-node wall `ws` with `off > rad_eff` (used in Witness `#2`)! *)

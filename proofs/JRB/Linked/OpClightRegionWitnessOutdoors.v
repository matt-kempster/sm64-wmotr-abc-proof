(* Per-constructor constructive non-vacuity witness #2 (outdoors_air_seal) *)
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
From SM64.Proofs.Linked Require Import OpClightRegionWitnessSC OpClightRegionWitnessFloor OpClightRegionWitnessOutdoorsHelper.

Theorem op_clight_region_bridge_outdoors_air_precond_inhabited :
  forall lp bsin m_init,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) MU._gSineTable = Some bsin ->
    Genv.init_mem (Ctypes.program_of_program lp) = Some m_init ->
    let ge := globalenv lp in
    exists bm s0 b_dyn b_stat b_nc b_cam b_o bfl0 o_fl0 ft0 stepArg w_ref act inp fl0,
      let m0 := CRB.crs_mem s0 in
      CRB.jrb_clight_region_inv lp bm bsin s0 /\
      CRB.crs_reg s0 = OUI.OutdoorsBay /\
      ~ CRC.is_sc_counter_sym ge bm /\
      Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b_dyn /\
      Genv.find_symbol ge SC._gStaticSurfacePartition = Some b_stat /\
      Genv.find_symbol ge SC._gNumCalls = Some b_nc /\
      Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam /\
      b_cam <> bm /\ ~ CRC.is_sc_counter_sym ge b_cam /\
      Mem.loadv Mint16signed m0 (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) /\
      Mem.load Mptr m0 bm 136 = Some (Vptr b_o Ptrofs.zero) /\
      b_o <> bm /\ Mem.valid_block m0 b_o /\
      Mem.load Mptr m0 bm 104 = Some (Vptr bfl0 o_fl0) /\
      0 <= Ptrofs.unsigned o_fl0 <= 1000000 /\
      bfl0 <> bm /\ Mem.valid_block m0 bfl0 /\ ~ CRC.is_sc_counter_sym ge bfl0 /\
      Mem.load Mint16signed m0 bfl0 (Ptrofs.unsigned o_fl0) = Some (Vint ft0) /\
      Int.signed ft0 <> 56 /\
      Mem.load Mint32 m0 bm 12 = Some (Vint act) /\
      Mem.load Mint16unsigned m0 bm 2 = Some (Vint inp) /\
      Mem.load Mint32 m0 bm 4 = Some (Vint fl0) /\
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
      COS.north_cliff_ref_wall_ok w_ref /\
      (f32_R (CRB.crs_vx s0) * f32_R (CRB.crs_vx s0) + f32_R (CRB.crs_vz s0) * f32_R (CRB.crs_vz s0) < 120 * 120)%R /\
      (48 <= COS.d_ref_xz w_ref (f32_R (CRB.crs_px s0)) (f32_R (CRB.crs_pz s0)))%R /\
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
           Int.signed ft <> 56) /\
      (forall k m m_ip b_ip px py pz vy,
         0 <= k < 4 ->
         COS.air_qstep_reachable ge bm stepArg m0 k m ->
         b_ip <> bm -> ~ Mem.valid_block m0 b_ip ->
         Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_ip) m m_ip ->
         Mem.load Mfloat32 m bm 60 = Some (Vsingle px) ->
         Mem.load Mfloat32 m bm 64 = Some (Vsingle py) ->
         Mem.load Mfloat32 m bm 68 = Some (Vsingle pz) ->
         Mem.load Mfloat32 m bm 76 = Some (Vsingle vy) ->
         Mem.load Mfloat32 m_ip b_ip 0 = Some (Vsingle (OpMarioStep.f32_air_intended px (CRB.crs_vx s0))) ->
         Mem.load Mfloat32 m_ip b_ip 4 = Some (Vsingle (OpMarioStep.f32_air_intended py vy)) ->
         Mem.load Mfloat32 m_ip b_ip 8 = Some (Vsingle (OpMarioStep.f32_air_intended pz (CRB.crs_vz s0))) ->
         let x1 := OpMarioStep.f32_air_intended px (CRB.crs_vx s0) in
         let y1 := OpMarioStep.f32_air_intended py vy in
         let z1 := OpMarioStep.f32_air_intended pz (CRB.crs_vz s0) in
         let y_eff_u := Float32.add y1 CRC.OCS_F32_150 in
         let y_eff_l := Float32.add y1 CRC.OCS_F32_30 in
         let off_ref := WCP.f32_wall_offset BinarySingleNaN.mode_NE
                          (WCP.ws_nx w_ref) (WCP.ws_ny w_ref) (WCP.ws_nz w_ref) (WCP.ws_oo w_ref) x1 y_eff_u z1 in
         (Rabs (f32_R px) <= 8192)%R /\ (Rabs (f32_R pz) <= 8192)%R /\
         (Rabs (f32_R x1) <= 8192)%R /\ (Rabs (f32_R z1) <= 8192)%R /\
         f32_fin y_eff_u /\ f32_fin y_eff_l /\
         (Rabs (f32_R y_eff_u) <= 8192)%R /\ (Rabs (f32_R y_eff_l) <= 8192)%R /\
         Float32.cmp Clt y_eff_u (Float32.of_int (Int.repr (WCP.ws_lowerY w_ref))) = false /\
         Float32.cmp Cgt y_eff_u (Float32.of_int (Int.repr (WCP.ws_upperY w_ref))) = false /\
         WCP.wall_proj_passes_f32 w_ref x1 y_eff_u z1 /\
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
            eval_funcall function_entry2 ge m_vc (Internal M.f_resolve_and_return_wall_collisions)
              [Vptr bnp Ptrofs.zero; Vsingle CRC.OCS_F32_150; Vsingle CRC.OCS_F32_50] tu mu vu ->
            Mem.load Mfloat32 mu bnp 0 = Some (Vsingle dx_u) ->
            Mem.load Mfloat32 mu bnp 8 = Some (Vsingle dz_u) ->
            (Rabs (f32_R dx_u) <= 8192)%R /\ (Rabs (f32_R dz_u) <= 8192)%R /\
            exists nodes_l, COS.north_cliff_cell_bundle lp m_ip bm b_dyn b_stat b_nc w_ref dx_u dz_u nodes_l)).
Proof.
  intros lp bsin m_init Hcore Hsym Hinit ge.
  destruct (init_mem_sc_globals_zero lp bsin m_init Hcore Hsym Hinit)
    as (m_sc & b_dyn & b_stat & b_nc & b_cam & Hge_nb & Hgv0 & Hv_sin0 & Hnb_sin0 & Hsin0 &
        Hsdyn & Hsstat & Hsnc & Hscam & Hdyn_stat & Hdyn_sin & Hstat_sin & Hcam_sin &
        Hdyn_nsc & Hstat_nsc & Hcam_nsc & Hrp_stat & Hnull_sc & Lcam_sc).
  fold ge in Hge_nb, Hgv0, Hsdyn, Hsstat, Hsnc, Hscam, Hdyn_nsc, Hstat_nsc, Hcam_nsc.
  assert (Hstat_cam : b_stat <> b_cam)
    by (eapply Genv.global_addresses_distinct; [| exact Hsstat | exact Hscam]; cnv_id_neq).
  destruct (Mem.alloc m_sc 0 256) as [m_a1 bm] eqn:Hal1.
  destruct (Mem.alloc m_a1 0 4) as [m_a2 b_o] eqn:Hal2.
  destruct (Mem.alloc m_a2 0 48) as [m_a3 bfl0] eqn:Hal3.
  destruct (Mem.alloc m_a3 0 48) as [m_a4 b_s_r] eqn:Hal4.
  destruct (Mem.alloc m_a4 0 8) as [m_a5 b_sn_r] eqn:Hal5.
  assert (Hfr_bm : ~ Mem.valid_block m_sc bm) by (eapply Mem.fresh_block_alloc; exact Hal1).
  assert (Hfr_bo : ~ Mem.valid_block m_sc b_o) by (intros Hv; eapply Mem.fresh_block_alloc; [exact Hal2 | eapply Mem.valid_block_alloc; [exact Hal1 | exact Hv]]).
  assert (Hfr_fl : ~ Mem.valid_block m_sc bfl0) by (intros Hv; eapply Mem.fresh_block_alloc; [exact Hal3 | eapply Mem.valid_block_alloc; [exact Hal2 | eapply Mem.valid_block_alloc; [exact Hal1 | exact Hv]]]).
  assert (Hfr_sr : ~ Mem.valid_block m_sc b_s_r) by (intros Hv; eapply Mem.fresh_block_alloc; [exact Hal4 | eapply Mem.valid_block_alloc; [exact Hal3 | eapply Mem.valid_block_alloc; [exact Hal2 | eapply Mem.valid_block_alloc; [exact Hal1 | exact Hv]]]]).
  assert (Hfr_snr : ~ Mem.valid_block m_sc b_sn_r) by (intros Hv; eapply Mem.fresh_block_alloc; [exact Hal5 | eapply Mem.valid_block_alloc; [exact Hal4 | eapply Mem.valid_block_alloc; [exact Hal3 | eapply Mem.valid_block_alloc; [exact Hal2 | eapply Mem.valid_block_alloc; [exact Hal1 | exact Hv]]]]]).
  assert (Hbo_ne : b_o <> bm) by (intros ->; eapply Mem.fresh_block_alloc; [exact Hal2 | eapply Mem.valid_new_block; exact Hal1]).
  assert (Hfl_ne : bfl0 <> bm) by (intros ->; eapply Mem.fresh_block_alloc; [exact Hal3 | eapply Mem.valid_block_alloc; [exact Hal2 | eapply Mem.valid_new_block; exact Hal1]]).
  assert (Hsr_ne : b_s_r <> bm) by (intros ->; eapply Mem.fresh_block_alloc; [exact Hal4 | eapply Mem.valid_block_alloc; [exact Hal3 | eapply Mem.valid_block_alloc; [exact Hal2 | eapply Mem.valid_new_block; exact Hal1]]]).
  assert (Hsnr_ne : b_sn_r <> bm) by (intros ->; eapply Mem.fresh_block_alloc; [exact Hal5 | eapply Mem.valid_block_alloc; [exact Hal4 | eapply Mem.valid_block_alloc; [exact Hal3 | eapply Mem.valid_block_alloc; [exact Hal2 | eapply Mem.valid_new_block; exact Hal1]]]]).
  assert (Hsnr_sr : b_sn_r <> b_s_r) by (intros ->; eapply Mem.fresh_block_alloc; [exact Hal5 | eapply Mem.valid_new_block; exact Hal4]).
  assert (Hsr_fl : b_s_r <> bfl0) by (intros ->; eapply Mem.fresh_block_alloc; [exact Hal4 | eapply Mem.valid_new_block; exact Hal3]).
  assert (Hsnr_fl : b_sn_r <> bfl0) by (intros ->; eapply Mem.fresh_block_alloc; [exact Hal5 | eapply Mem.valid_block_alloc; [exact Hal4 | eapply Mem.valid_new_block; exact Hal3]]).
  assert (Hne_sin : bsin <> bm) by (intros ->; exact (Hfr_bm Hv_sin0)).
  assert (Hne_sin_bo : bsin <> b_o) by (intros ->; exact (Hfr_bo Hv_sin0)).
  assert (Hne_sin_fl : bsin <> bfl0) by (intros ->; exact (Hfr_fl Hv_sin0)).
  assert (Hne_sin_sr : bsin <> b_s_r) by (intros ->; exact (Hfr_sr Hv_sin0)).
  assert (Hne_sin_snr : bsin <> b_sn_r) by (intros ->; exact (Hfr_snr Hv_sin0)).
  assert (Hcam_ne : b_cam <> bm) by (intros ->; exact (Hfr_bm (Hgv0 _ _ Hscam))).
  assert (Hdyn_ne : b_dyn <> bm) by (intros ->; exact (Hfr_bm (Hgv0 _ _ Hsdyn))).
  assert (Hstat_ne : b_stat <> bm) by (intros ->; exact (Hfr_bm (Hgv0 _ _ Hsstat))).
  assert (Hstat_fl : b_stat <> bfl0) by (intros ->; exact (Hfr_fl (Hgv0 _ _ Hsstat))).
  assert (Hstat_sr : b_stat <> b_s_r) by (intros ->; exact (Hfr_sr (Hgv0 _ _ Hsstat))).
  assert (Hstat_snr : b_stat <> b_sn_r) by (intros ->; exact (Hfr_snr (Hgv0 _ _ Hsstat))).
  assert (Hsr_nc : b_s_r <> b_nc) by (intros ->; exact (Hfr_sr (Hgv0 _ _ Hsnc))).
  assert (Hsnr_nc : b_sn_r <> b_nc) by (intros ->; exact (Hfr_snr (Hgv0 _ _ Hsnc))).
  assert (Hbm_nsc : ~ CRC.is_sc_counter_sym ge bm) by (intros (id & Hs & _); exact (Hfr_bm (Hgv0 id bm Hs))).
  assert (Hfl_nsc : ~ CRC.is_sc_counter_sym ge bfl0) by (intros (id & Hs & _); exact (Hfr_fl (Hgv0 id bfl0 Hs))).
  assert (Hsr_nsc : ~ CRC.is_sc_counter_sym ge b_s_r) by (intros (id & Hs & _); exact (Hfr_sr (Hgv0 id b_s_r Hs))).
  assert (Hsnr_nsc : ~ CRC.is_sc_counter_sym ge b_sn_r) by (intros (id & Hs & _); exact (Hfr_snr (Hgv0 id b_sn_r Hs))).
  assert (Hva_bm : forall ch ofs, 0 <= ofs -> ofs + size_chunk ch <= 256 -> (align_chunk ch | ofs) -> Mem.valid_access m_a5 ch bm ofs Writable).
  { intros ch ofs Ho1 Ho2 Hal; split; [intros o Ho; eapply Mem.perm_implies; [eapply Mem.perm_alloc_1; [exact Hal5 | eapply Mem.perm_alloc_1; [exact Hal4 | eapply Mem.perm_alloc_1; [exact Hal3 | eapply Mem.perm_alloc_1; [exact Hal2 | eapply Mem.perm_alloc_2; [exact Hal1 | clear - Ho1 Ho2 Ho; lia]]]]] | apply perm_F_any] | exact Hal]. }
  assert (Hva_fl0 : Mem.valid_access m_a5 Mint16signed bfl0 0 Writable).
  { split; [intros o Ho; cbn [size_chunk] in Ho; eapply Mem.perm_implies; [eapply Mem.perm_alloc_1; [exact Hal5 | eapply Mem.perm_alloc_1; [exact Hal4 | eapply Mem.perm_alloc_2; [exact Hal3 | clear - Ho; lia]]] | apply perm_F_any] | cbn [align_chunk]; exists 0; clear; lia]. }
  assert (Hva_sr : forall ch ofs, 0 <= ofs -> ofs + size_chunk ch <= 48 -> (align_chunk ch | ofs) -> Mem.valid_access m_a5 ch b_s_r ofs Writable).
  { intros ch ofs Ho1 Ho2 Hal; split; [intros o Ho; eapply Mem.perm_implies; [eapply Mem.perm_alloc_1; [exact Hal5 | eapply Mem.perm_alloc_2; [exact Hal4 | clear - Ho1 Ho2 Ho; lia]] | apply perm_F_any] | exact Hal]. }
  assert (Hva_snr : forall ch ofs, 0 <= ofs -> ofs + size_chunk ch <= 8 -> (align_chunk ch | ofs) -> Mem.valid_access m_a5 ch b_sn_r ofs Writable).
  { intros ch ofs Ho1 Ho2 Hal; split; [intros o Ho; eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact Hal5 | clear - Ho1 Ho2 Ho; lia] | apply perm_F_any] | exact Hal]. }
  assert (Hva_stat : Mem.valid_access m_a5 Mptr b_stat 3280 Writable).
  { split; [intros o Ho; cbv [size_chunk Mptr Archi.ptr64] in Ho; eapply Mem.perm_alloc_1; [exact Hal5 | eapply Mem.perm_alloc_1; [exact Hal4 | eapply Mem.perm_alloc_1; [exact Hal3 | eapply Mem.perm_alloc_1; [exact Hal2 | eapply Mem.perm_alloc_1; [exact Hal1 | apply Hrp_stat; clear - Ho; lia]]]]] | cbv [align_chunk Mptr Archi.ptr64]; exists 820; clear; lia]. }
  set (px0 := OpSurfaceCollision.f32_z 100).
  set (z0  := OpSurfaceCollision.f32_z 0).
  Ltac cnv_do_store Hva m_cur ch b ofs v m_next Hst :=
    let Hva_cur := fresh "Hva_cur" in
    assert (Hva_cur : Mem.valid_access m_cur ch b ofs Writable) by
      (repeat match goal with H : Mem.store _ _ _ _ _ = Some ?m |- Mem.valid_access ?m _ _ _ _ =>
         eapply Mem.store_valid_access_1; [exact H |] end;
       apply Hva; [clear; lia | clear; cbv [size_chunk Mptr Archi.ptr64]; lia | cbv [align_chunk Mptr Archi.ptr64]; exists (ofs / align_chunk ch); vm_compute; reflexivity]);
    destruct (Mem.valid_access_store m_cur ch b ofs v Hva_cur) as [m_next Hst];
    clear Hva_cur.
  (* Store `MarioState` fields on `bm` *)
  cnv_do_store Hva_bm m_a5 Mfloat32 bm 60 (Vsingle px0) m1 Hs1.
  cnv_do_store Hva_bm m1 Mfloat32 bm 64 (Vsingle z0) m2 Hs2.
  cnv_do_store Hva_bm m2 Mfloat32 bm 68 (Vsingle px0) m3 Hs3.
  cnv_do_store Hva_bm m3 Mfloat32 bm 72 (Vsingle z0) m4 Hs4.
  cnv_do_store Hva_bm m4 Mfloat32 bm 76 (Vsingle z0) m5 Hs5.
  cnv_do_store Hva_bm m5 Mfloat32 bm 80 (Vsingle z0) m6 Hs6.
  cnv_do_store Hva_bm m6 Mfloat32 bm 84 (Vsingle z0) m7 Hs7.
  cnv_do_store Hva_bm m7 Mint32 bm 12 (Vint Int.zero) m8 Hs8.
  cnv_do_store Hva_bm m8 Mint16unsigned bm 2 (Vint Int.zero) m9 Hs9.
  cnv_do_store Hva_bm m9 Mint32 bm 4 (Vint Int.zero) m10 Hs10.
  cnv_do_store Hva_bm m10 Mfloat32 bm 112 (Vsingle z0) m11 Hs11.
  cnv_do_store Hva_bm m11 Mptr bm 136 (Vptr b_o Ptrofs.zero) m12 Hs12.
  cnv_do_store Hva_bm m12 Mptr bm 104 (Vptr bfl0 Ptrofs.zero) m13 Hs13.
  (* Store `bfl0@0 = 0` *)
  destruct (Mem.valid_access_store m13 Mint16signed bfl0 0 (Vint Int.zero) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); exact Hva_fl0)) as [m14 Hs14].
  (* Store `WCP.wcp_demo_wall` on `b_s_r` *)
  cnv_do_store Hva_sr m14 Mint16signed b_s_r 0  (Vint (Int.repr 0))     m15 Hs15.
  cnv_do_store Hva_sr m15 Mint8signed  b_s_r 4  (Vint (Int.repr 0))     m16 Hs16.
  cnv_do_store Hva_sr m16 Mint16signed b_s_r 6  (Vint (Int.repr (-4000))) m17 Hs17.
  cnv_do_store Hva_sr m17 Mint16signed b_s_r 8  (Vint (Int.repr 4000))  m18 Hs18.
  cnv_do_store Hva_sr m18 Mint16signed b_s_r 10 (Vint (Int.repr (-1000))) m19 Hs19.
  cnv_do_store Hva_sr m19 Mint16signed b_s_r 12 (Vint (Int.repr (-4000))) m20 Hs20.
  cnv_do_store Hva_sr m20 Mint16signed b_s_r 14 (Vint (Int.repr (-669))) m21 Hs21.
  cnv_do_store Hva_sr m21 Mint16signed b_s_r 16 (Vint (Int.repr 1000))  m22 Hs22.
  cnv_do_store Hva_sr m22 Mint16signed b_s_r 18 (Vint (Int.repr (-4000))) m23 Hs23.
  cnv_do_store Hva_sr m23 Mint16signed b_s_r 20 (Vint (Int.repr (-669))) m24 Hs24.
  cnv_do_store Hva_sr m24 Mint16signed b_s_r 22 (Vint (Int.repr 0))     m25 Hs25.
  cnv_do_store Hva_sr m25 Mint16signed b_s_r 24 (Vint (Int.repr 4000))  m26 Hs26.
  cnv_do_store Hva_sr m26 Mint16signed b_s_r 26 (Vint (Int.repr (-669))) m27 Hs27.
  cnv_do_store Hva_sr m27 Mfloat32     b_s_r 28 (Vsingle (WCP.ws_nx WCP.wcp_demo_wall)) m28 Hs28.
  cnv_do_store Hva_sr m28 Mfloat32     b_s_r 32 (Vsingle (WCP.ws_ny WCP.wcp_demo_wall)) m29 Hs29.
  cnv_do_store Hva_sr m29 Mfloat32     b_s_r 36 (Vsingle (WCP.ws_nz WCP.wcp_demo_wall)) m30 Hs30.
  cnv_do_store Hva_sr m30 Mfloat32     b_s_r 40 (Vsingle (WCP.ws_oo WCP.wcp_demo_wall)) m31 Hs31.
  (* Store `SurfaceNode` on `b_sn_r` and install into `b_stat[8][8][2]` (offset 3280) *)
  cnv_do_store Hva_snr m31 Mptr b_sn_r 0 Vnullptr m32 Hs32.
  cnv_do_store Hva_snr m32 Mptr b_sn_r 4 (Vptr b_s_r Ptrofs.zero) m33 Hs33.
  destruct (Mem.valid_access_store m33 Mptr b_stat 3280 (Vptr b_sn_r Ptrofs.zero)
              ltac:(repeat match goal with H : Mem.store _ _ _ _ _ = Some ?m |- Mem.valid_access ?m _ _ _ _ =>
                      eapply Mem.store_valid_access_1; [exact H |] end; exact Hva_stat)) as [m0 Hs34].
  assert (Hu_sc_m33 : Mem.unchanged_on (fun b _ => Mem.valid_block m_sc b) m_sc m33).
  { repeat (match goal with Ha : Mem.alloc ?mA _ _ = (?mB, _) |- Mem.unchanged_on _ ?mA _ =>
      eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact Ha |] end).
    repeat (match goal with Hst : Mem.store _ ?mA _ _ _ = Some _ |- Mem.unchanged_on _ ?mA _ =>
      first [ eapply Mem.store_unchanged_on; [exact Hst | intros _ _ Hv; first [exact (Hfr_bm Hv) | exact (Hfr_fl Hv) | exact (Hfr_sr Hv) | exact (Hfr_snr Hv)]]
            | eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst | intros _ _ Hv; first [exact (Hfr_bm Hv) | exact (Hfr_fl Hv) | exact (Hfr_sr Hv) | exact (Hfr_snr Hv)]] |] ] end). }
  assert (Hu_sc_m0 : Mem.unchanged_on (fun b o => Mem.valid_block m_sc b /\ (b <> b_stat \/ o < 3280 \/ 3284 <= o)) m_sc m0).
  { eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_sc_m33 | intros ? ? [Hv _] _; exact Hv] |].
    eapply Mem.store_unchanged_on; [exact Hs34 | intros i Hi [_ [Hne | [Hlo | Hhi]]]; [exact (Hne eq_refl) | cbv [size_chunk Mptr Archi.ptr64] in Hi; clear - Hi Hlo; lia | cbv [size_chunk Mptr Archi.ptr64] in Hi; clear - Hi Hhi; lia]]. }
  assert (Hu_sin : Mem.unchanged_on (fun b _ => b = bsin) m_sc m0)
    by (eapply Mem.unchanged_on_implies; [exact Hu_sc_m0 | intros b o -> _; split; [exact Hv_sin0 | left; exact (not_eq_sym Hstat_sin)]]).
  assert (Hvb_bm0 : Mem.valid_block m0 bm)
    by (repeat match goal with H : Mem.store _ _ _ _ _ = Some ?m |- Mem.valid_block ?m _ => eapply Mem.store_valid_block_1; [exact H |] end;
        eapply Mem.valid_block_alloc; [exact Hal5 | eapply Mem.valid_block_alloc; [exact Hal4 | eapply Mem.valid_block_alloc; [exact Hal3 | eapply Mem.valid_block_alloc; [exact Hal2 | eapply Mem.valid_new_block; exact Hal1]]]]).
  assert (Hvb_bo0 : Mem.valid_block m0 b_o)
    by (repeat match goal with H : Mem.store _ _ _ _ _ = Some ?m |- Mem.valid_block ?m _ => eapply Mem.store_valid_block_1; [exact H |] end;
        eapply Mem.valid_block_alloc; [exact Hal5 | eapply Mem.valid_block_alloc; [exact Hal4 | eapply Mem.valid_block_alloc; [exact Hal3 | eapply Mem.valid_new_block; exact Hal2]]]).
  assert (Hvb_fl0 : Mem.valid_block m0 bfl0)
    by (repeat match goal with H : Mem.store _ _ _ _ _ = Some ?m |- Mem.valid_block ?m _ => eapply Mem.store_valid_block_1; [exact H |] end;
        eapply Mem.valid_block_alloc; [exact Hal5 | eapply Mem.valid_block_alloc; [exact Hal4 | eapply Mem.valid_new_block; exact Hal3]]).
  assert (Hvb_sr0 : Mem.valid_block m0 b_s_r)
    by (repeat match goal with H : Mem.store _ _ _ _ _ = Some ?m |- Mem.valid_block ?m _ => eapply Mem.store_valid_block_1; [exact H |] end;
        eapply Mem.valid_block_alloc; [exact Hal5 | eapply Mem.valid_new_block; exact Hal4]).
  assert (Hvb_snr0 : Mem.valid_block m0 b_sn_r)
    by (repeat match goal with H : Mem.store _ _ _ _ _ = Some ?m |- Mem.valid_block ?m _ => eapply Mem.store_valid_block_1; [exact H |] end;
        eapply Mem.valid_new_block; exact Hal5).
  assert (Hnoblk0 : OSCF.mem_no_blk_ptr bsin m0).
  { repeat match goal with
    | H : Mem.store _ _ _ _ _ = Some ?m |- OSCF.mem_no_blk_ptr bsin ?m =>
        eapply OpSaveFileRestA.osr_mem_store_no_blk; [| | exact H];
        [| cbv [OSCF.val_no_blk Vnullptr Archi.ptr64]; first [exact I | exact (not_eq_sym Hne_sin_bo) | exact (not_eq_sym Hne_sin_fl) | exact (not_eq_sym Hne_sin_sr) | exact (not_eq_sym Hne_sin_snr)]]
    | H : Mem.alloc _ _ _ = (?m, _) |- OSCF.mem_no_blk_ptr bsin ?m =>
        eapply OpSaveFileRestA.osr_mem_alloc_no_blk; [| exact H]
    end; exact Hnb_sin0. }
  assert (Hnb_m0 : Ple (Genv.genv_next ge) (Mem.nextblock m0))
    by (eapply Ple_trans; [exact Hge_nb | exact (Mem.unchanged_on_nextblock _ _ _ Hu_sc_m0)]).
  assert (Hf100 : f32_fin px0 /\ f32_R px0 = 100%R)
    by (destruct (OpFindFloorCeilFull.f32_z_exact 100 ltac:(clear; lia)) as [Hr Hf]; unfold px0; split; [exact Hf | rewrite Hr; lra]).
  assert (Hf0 : f32_fin z0 /\ f32_R z0 = 0%R)
    by (destruct (OpFindFloorCeilFull.f32_z_exact 0 ltac:(clear; lia)) as [Hr Hf]; unfold z0; split; [exact Hf | rewrite Hr; lra]).
  assert (Hnull0 : forall cz cx, 0 <= cz < 16 -> 0 <= cx < 16 ->
    Mem.loadv Mint32 m0 (Vptr b_dyn (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs cz cx 0))) = Some Vnullptr /\
    Mem.loadv Mint32 m0 (Vptr b_stat (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs cz cx 0))) = Some Vnullptr).
  { intros cz cx Hcz Hcx; split.
    - eapply OpFindFloorCeilFull.unchanged_on_loadv;
        [exact Hu_sc_m0 | intros; split; [exact (Hgv0 _ _ Hsdyn) | left; exact Hdyn_stat] | exact (proj1 (Hnull_sc cz cx 0 Hcz Hcx ltac:(clear; lia)))].
    - eapply OpFindFloorCeilFull.unchanged_on_loadv;
        [exact Hu_sc_m0 | intros i Hi; unfold OpFindFloorCeilFull.part_slot_ofs in Hi;
         rewrite Ptrofs.unsigned_repr in Hi by (change Ptrofs.max_unsigned with 4294967295; clear - Hcz Hcx; lia);
         cbn [size_chunk] in Hi; split; [exact (Hgv0 _ _ Hsstat) | right; clear - Hi Hcz Hcx; lia]
        | exact (proj2 (Hnull_sc cz cx 0 Hcz Hcx ltac:(clear; lia)))]. }
  assert (Ldyn_w0 : Mem.loadv Mptr m0 (Vptr b_dyn (Ptrofs.repr 3280)) = Some Vnullptr).
  { eapply OpFindFloorCeilFull.unchanged_on_loadv;
      [exact Hu_sc_m0 | intros; split; [exact (Hgv0 _ _ Hsdyn) | left; exact Hdyn_stat] |].
    change Mptr with Mint32; change 3280 with (OpFindFloorCeilFull.part_slot_ofs 8 8 2);
      exact (proj1 (Hnull_sc 8 8 2 ltac:(clear; lia) ltac:(clear; lia) ltac:(clear; lia))). }
  assert (Lstat_w0 : Mem.loadv Mptr m0 (Vptr b_stat (Ptrofs.repr 3280)) = Some (Vptr b_sn_r Ptrofs.zero)).
  { cbn [Mem.loadv]; rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; clear; lia).
    rewrite (Mem.load_store_same _ _ _ _ _ _ Hs34); cbv [Val.load_result Mptr Archi.ptr64]; reflexivity. }
  assert (Lnx0 : Mem.loadv Mptr m0 (Vptr b_sn_r (Ptrofs.repr 0)) = Some Vnullptr).
  { cbn [Mem.loadv]; rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; clear; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hs34) by (left; exact (not_eq_sym Hstat_snr)).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hs33) by (right; left; clear; cbv [size_chunk Mptr Archi.ptr64]; lia).
    rewrite (Mem.load_store_same _ _ _ _ _ _ Hs32); cbv [Val.load_result Mptr Archi.ptr64 Vnullptr]; reflexivity. }
  assert (Lsf0 : Mem.loadv Mptr m0 (Vptr b_sn_r (Ptrofs.repr 4)) = Some (Vptr b_s_r Ptrofs.zero)).
  { cbn [Mem.loadv]; rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; clear; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hs34) by (left; exact (not_eq_sym Hstat_snr)).
    rewrite (Mem.load_store_same _ _ _ _ _ _ Hs33); cbv [Val.load_result Mptr Archi.ptr64]; reflexivity. }
  assert (Hws0 : WCP.wall_surface_in_mem m0 b_s_r WCP.wcp_demo_wall).
  { unfold WCP.wall_surface_in_mem, WCP.wcp_demo_wall;
      cbn [WCP.ws_type WCP.ws_flags WCP.ws_lowerY WCP.ws_upperY WCP.ws_v1x WCP.ws_v1y WCP.ws_v1z
           WCP.ws_v2x WCP.ws_v2y WCP.ws_v2z WCP.ws_v3x WCP.ws_v3y WCP.ws_v3z WCP.ws_nx WCP.ws_ny WCP.ws_nz WCP.ws_oo].
    repeat split; try (clear; lia);
      cbn [Mem.loadv]; rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; clear; lia);
      repeat match goal with
      | H : Mem.store _ _ b_stat _ _ = Some ?m |- Mem.load _ ?m b_s_r _ = _ =>
          rewrite (Mem.load_store_other _ _ _ _ _ _ H) by (left; exact (not_eq_sym Hstat_sr))
      | H : Mem.store _ _ b_sn_r _ _ = Some ?m |- Mem.load _ ?m b_s_r _ = _ =>
          rewrite (Mem.load_store_other _ _ _ _ _ _ H) by (left; exact (not_eq_sym Hsnr_sr))
      | H : Mem.store _ _ b_s_r ?o _ = Some ?m |- Mem.load _ ?m b_s_r ?o = _ =>
          rewrite (Mem.load_store_same _ _ _ _ _ _ H); cbn [Val.load_result]; try reflexivity; vm_compute; reflexivity
      | H : Mem.store _ _ b_s_r _ _ = Some ?m |- Mem.load _ ?m b_s_r _ = _ =>
          rewrite (Mem.load_store_other _ _ _ _ _ _ H) by (right; clear; cbn [size_chunk]; lia)
      end. }
  assert (Lcam0 : Mem.loadv Mint16signed m0 (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero))
    by (eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu_sc_m0 | intros; split; [exact (Hgv0 _ _ Hscam) | left; exact (not_eq_sym Hstat_cam)] | exact Lcam_sc]).
  assert (Hbm_loads :
    Mem.load Mfloat32 m0 bm 60 = Some (Vsingle px0) /\
    Mem.load Mfloat32 m0 bm 64 = Some (Vsingle z0) /\
    Mem.load Mfloat32 m0 bm 68 = Some (Vsingle px0) /\
    Mem.load Mfloat32 m0 bm 72 = Some (Vsingle z0) /\
    Mem.load Mfloat32 m0 bm 76 = Some (Vsingle z0) /\
    Mem.load Mfloat32 m0 bm 80 = Some (Vsingle z0) /\
    Mem.load Mfloat32 m0 bm 84 = Some (Vsingle z0) /\
    Mem.load Mint32 m0 bm 12 = Some (Vint Int.zero) /\
    Mem.load Mint16unsigned m0 bm 2 = Some (Vint Int.zero) /\
    Mem.load Mint32 m0 bm 4 = Some (Vint Int.zero) /\
    Mem.load Mfloat32 m0 bm 112 = Some (Vsingle z0) /\
    Mem.load Mptr m0 bm 136 = Some (Vptr b_o Ptrofs.zero) /\
    Mem.load Mptr m0 bm 104 = Some (Vptr bfl0 Ptrofs.zero)).
  { repeat split; cnv_load. }
  destruct Hbm_loads as (L60 & L64 & L68 & L72 & L76 & L80 & L84 & L12 & L2 & L4 & L112 & L136 & L104).
  assert (Lfl0_0 : Mem.load Mint16signed m0 bfl0 0 = Some (Vint Int.zero)) by cnv_load.
  assert (Hrw_ok : COS.north_cliff_ref_wall_ok WCP.wcp_demo_wall).
  { unfold COS.north_cliff_ref_wall_ok, WCP.wcp_demo_wall;
      cbn [WCP.ws_nx WCP.ws_ny WCP.ws_nz WCP.ws_oo WCP.ws_type].
    pose proof (OpFindFloorCeilFull.f32_z_exact 0 ltac:(clear; lia)) as [Hr0 Hf0_w].
    pose proof (OpFindFloorCeilFull.f32_z_exact 1 ltac:(clear; lia)) as [Hr1 Hf1_w].
    pose proof (OpFindFloorCeilFull.f32_z_exact 669 ltac:(clear; lia)) as [Hr669 Hf669_w].
    unfold OpSurfaceCollision.f32_z in *.
    repeat split; try assumption; try (unfold WCP.WCP_SURFACE_CAMERA_BOUNDARY, WCP.WCP_SURFACE_VANISH_CAP_WALLS; clear; lia);
      rewrite ?Hr0, ?Hr1, ?Hr669; rewrite ?Rabs_R0, ?Rabs_pos_eq by lra; lra. }
  set (s0 := CRB.mkJRBA1ClightRegionState m0 px0 z0 px0 z0 z0 z0 z0 OUI.OutdoorsBay).
  exists bm, s0, b_dyn, b_stat, b_nc, b_cam, b_o, bfl0, Ptrofs.zero, Int.zero, Int.zero, WCP.wcp_demo_wall, Int.zero, Int.zero, Int.zero.
  unfold CRB.jrb_clight_region_inv, s0; cbn [CRB.crs_mem CRB.crs_px CRB.crs_py CRB.crs_pz CRB.crs_vx CRB.crs_vy CRB.crs_vz CRB.crs_fvel CRB.crs_reg].
  repeat (match goal with |- _ /\ _ => split end);
    try assumption; try reflexivity;
    try (match goal with
         | |- Mem.valid_block m0 bsin => eapply Mem.valid_block_unchanged_on; [exact Hu_sin | exact Hv_sin0]
         | |- OpGSineTable.gSineTable_intact m0 bsin => exact (OpGSineTable.gSineTable_intact_unchanged m_sc m0 bsin Hu_sin Hsin0)
         | |- f32_fin px0 => exact (proj1 Hf100)
         | |- f32_fin z0 => exact (proj1 Hf0)
         | |- 0 <= Ptrofs.unsigned Ptrofs.zero => rewrite Ptrofs.unsigned_zero; clear; lia
         | |- Ptrofs.unsigned Ptrofs.zero <= 1000000 => rewrite Ptrofs.unsigned_zero; clear; lia
         | |- Mem.load Mint16signed m0 bfl0 (Ptrofs.unsigned Ptrofs.zero) = Some (Vint Int.zero) => rewrite Ptrofs.unsigned_zero; exact Lfl0_0
         | |- Int.and _ _ = Int.zero => vm_compute; reflexivity
         | |- Int.zero <> Int.repr _ => intro Hc; apply (f_equal Int.unsigned) in Hc; vm_compute in Hc; discriminate Hc
         | |- Int.signed Int.zero <> 56 => rewrite Int.signed_zero; clear; lia
         | |- (48 <= COS.d_ref_xz _ _ _)%R =>
              unfold COS.d_ref_xz, WCP.wcp_demo_wall; cbn [WCP.ws_nx WCP.ws_nz WCP.ws_oo];
              pose proof (OpFindFloorCeilFull.f32_z_exact 0 ltac:(clear; lia)) as [Hr0 _];
              pose proof (OpFindFloorCeilFull.f32_z_exact 1 ltac:(clear; lia)) as [Hr1 _];
              pose proof (OpFindFloorCeilFull.f32_z_exact 669 ltac:(clear; lia)) as [Hr669 _];
              unfold OpSurfaceCollision.f32_z in Hr0, Hr1, Hr669;
              rewrite Hr0, Hr1, Hr669, (proj2 Hf100); lra
         | |- (_ <= _ <= _)%R => rewrite ?(proj2 Hf100), ?(proj2 Hf0); lra
         | |- (_ <= _)%R => rewrite ?(proj2 Hf100), ?(proj2 Hf0), ?Rabs_R0; lra
         | |- (_ < _)%R => rewrite ?(proj2 Hf100), ?(proj2 Hf0), ?Rabs_R0; lra
         end).
  - (* `Hff_valid`: discharged directly by `op_find_floor_empty_partitions`! *)
    intros m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff Hfr_pf Hvb_pf Hu_ff Hfc_ff.
    left; exact (proj2 (op_find_floor_empty_partitions lp m0 bm b_dyn b_stat m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff
                          Hcore Hnb_m0 Hsdyn Hsstat Hdyn_ne Hstat_ne Hdyn_nsc Hstat_nsc Hnull0 Hfr_pf Hvb_pf Hu_ff Hfc_ff)).
  - (* `Hcell_step`: induction on `COS.air_qstep_reachable` proves `pos = (100,0,100), vel = (0,0,0)`! *)
    assert (Hreach_inv : forall k m,
      COS.air_qstep_reachable ge bm Int.zero m0 k m ->
      Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ CRC.is_sc_counter_sym ge b) m0 m /\
      Mem.load Mfloat32 m bm 60 = Some (Vsingle px0) /\
      Mem.load Mfloat32 m bm 64 = Some (Vsingle z0) /\
      Mem.load Mfloat32 m bm 68 = Some (Vsingle px0) /\
      Mem.load Mfloat32 m bm 72 = Some (Vsingle z0) /\
      Mem.load Mfloat32 m bm 76 = Some (Vsingle z0) /\
      Mem.load Mfloat32 m bm 80 = Some (Vsingle z0) /\
      Mem.load Mfloat32 m bm 112 = Some (Vsingle z0)).
    { intros k_r m_r Hreach; induction Hreach as
        [
        | k_p m_p m1_p b_ip Hk_p Hreach_p IH_p Hip_bm_p Hfr_ip_p Hu_p
        | k_s m_s m1_s b_ip px_s py_s pz_s vx_s vy_s vz_s tq mq vq Hk_s Hreach_s IH_s Hip_bm_s Hfr_ip_s
          L60_s L64_s L68_s L72_s L76_s L80_s Lip0_s Lip1_s Lip2_s Hu_s Hfc_s ].
      - repeat (match goal with |- _ /\ _ => split end); [apply Mem.unchanged_on_refl | exact L60 | exact L64 | exact L68 | exact L72 | exact L76 | exact L80 | exact L112].
      - destruct IH_p as (Hu_r & L60r & L64r & L68r & L72r & L76r & L80r & L112r).
        assert (Hu_m0_m1 : Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ CRC.is_sc_counter_sym ge b) m0 m1_p).
        { eapply Mem.unchanged_on_trans; [exact Hu_r |].
          eapply Mem.unchanged_on_implies; [exact Hu_p | intros b o (Hv0 & Hne & _) _; repeat split;
            [unfold Mem.valid_block in *; eapply Plt_Ple_trans; [exact Hv0 | exact (Mem.unchanged_on_nextblock _ _ _ Hu_r)]
            | intros ->; exact (Hfr_ip_p Hv0) | left; exact Hne]]. }
        assert (Hvb_bm_r : Mem.valid_block m_p bm)
          by (unfold Mem.valid_block in *; eapply Plt_Ple_trans; [exact Hvb_bm0 | exact (Mem.unchanged_on_nextblock _ _ _ Hu_r)]).
        repeat (match goal with |- _ /\ _ => split end); [exact Hu_m0_m1 |..];
          (eapply Mem.load_unchanged_on; [exact Hu_p | intros i Hi; cbn in Hi; repeat split; [exact Hvb_bm_r | exact (not_eq_sym Hip_bm_p) | right; clear - Hi; lia] | assumption]).
      - destruct IH_s as (Hu_r & L60r & L64r & L68r & L72r & L76r & L80r & L112r).
        rewrite L60r in L60_s; inv L60_s; rewrite L64r in L64_s; inv L64_s; rewrite L68r in L68_s; inv L68_s;
        rewrite L72r in L72_s; inv L72_s; rewrite L76r in L76_s; inv L76_s; rewrite L80r in L80_s; inv L80_s.
        replace (OpMarioStep.f32_air_intended px0 z0) with px0 in Lip0_s, Lip2_s by (unfold px0, z0; vm_compute; reflexivity).
        replace (OpMarioStep.f32_air_intended z0 z0) with z0 in Lip1_s by (unfold z0; vm_compute; reflexivity).
        assert (Hu_m0_m1 : Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ CRC.is_sc_counter_sym ge b) m0 m1_s).
        { eapply Mem.unchanged_on_trans; [exact Hu_r |].
          eapply Mem.unchanged_on_implies; [exact Hu_s | intros b _ (Hv0 & _ & _) _; split;
            [unfold Mem.valid_block in *; eapply Plt_Ple_trans; [exact Hv0 | exact (Mem.unchanged_on_nextblock _ _ _ Hu_r)]
            | intros ->; exact (Hfr_ip_s Hv0)]]. }
        assert (Hvb_bm_r : Mem.valid_block m_s bm)
          by (unfold Mem.valid_block in *; eapply Plt_Ple_trans; [exact Hvb_bm0 | exact (Mem.unchanged_on_nextblock _ _ _ Hu_r)]).
        assert (Hvb_ip1 : Mem.valid_block m1_s b_ip) by (eapply WCP.wcp_load_valid_block; cbn [Mem.loadv]; rewrite Ptrofs.unsigned_zero; exact Lip0_s).
        eapply (op_air_qstep_demo_wall_null_floor_fixed lp m0 m1_s bm b_ip b_dyn b_stat b_nc b_sn_r b_s_r tq mq vq
                  Hcore Hnb_m0 Hvb_bm0 Hvb_ip1 Hip_bm_s Hbm_nsc Hsdyn Hsstat Hsnc Hdyn_ne Hstat_ne Hdyn_nsc Hstat_nsc
                  Hvb_snr0 Hvb_sr0 Hsnr_ne Hsr_ne Hsnr_nsc Hsr_nsc Hnull0 Ldyn_w0 Lstat_w0 Lnx0 Lsf0 Hws0 Hu_m0_m1);
          try assumption;
          (eapply Mem.load_unchanged_on; [exact Hu_s | intros; split; [exact Hvb_bm_r | exact (not_eq_sym Hip_bm_s)] | assumption]). }
    intros k m m_ip b_ip px py pz vy Hk Hreach Hip_bm Hfr_ip0 Hu_ip Lpx Lpy Lpz Lvy Lip0 Lip1 Lip2.
    destruct (Hreach_inv k m Hreach) as (Hu_m0_m & L60r & L64r & L68r & _ & L76r & _ & _).
    rewrite L60r in Lpx; inv Lpx; rewrite L64r in Lpy; inv Lpy; rewrite L68r in Lpz; inv Lpz; rewrite L76r in Lvy; inv Lvy.
    assert (Hu_m0_ip : Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ CRC.is_sc_counter_sym ge b) m0 m_ip).
    { eapply Mem.unchanged_on_trans; [exact Hu_m0_m |].
      eapply Mem.unchanged_on_implies; [exact Hu_ip | intros b _ (Hv0 & _ & _) _; split;
        [unfold Mem.valid_block in *; eapply Plt_Ple_trans; [exact Hv0 | exact (Mem.unchanged_on_nextblock _ _ _ Hu_m0_m)]
        | intros ->; exact (Hfr_ip0 Hv0)]]. }
    assert (Hxi : OpMarioStep.f32_air_intended px0 z0 = px0) by (unfold px0, z0; vm_compute; reflexivity).
    assert (Hyi : OpMarioStep.f32_air_intended z0 z0 = z0) by (unfold z0; vm_compute; reflexivity).
    assert (Hyu : Float32.add z0 CRC.OCS_F32_150 = OpSurfaceCollision.f32_z 150)
      by (rewrite <- (Float32.of_to_bits (Float32.add z0 CRC.OCS_F32_150)), <- (Float32.of_to_bits (OpSurfaceCollision.f32_z 150)); f_equal; unfold z0; vm_compute; reflexivity).
    assert (Hyl : Float32.add z0 CRC.OCS_F32_30 = OpSurfaceCollision.f32_z 30)
      by (rewrite <- (Float32.of_to_bits (Float32.add z0 CRC.OCS_F32_30)), <- (Float32.of_to_bits (OpSurfaceCollision.f32_z 30)); f_equal; unfold z0; vm_compute; reflexivity).
    rewrite Hxi, Hyi in *; rewrite Hyu, Hyl.
    assert (Hbundle_ip : COS.north_cliff_cell_bundle lp m_ip bm b_dyn b_stat b_nc WCP.wcp_demo_wall px0 px0 [(b_sn_r, b_s_r, WCP.wcp_demo_wall)]).
    { exists 100, 100, (Vptr b_sn_r Ptrofs.zero);
      repeat (cbv zeta; match goal with |- _ /\ _ => split end);
        try (match goal with
             | |- (Datatypes.length _ <= 16)%nat => cbn; clear; lia
             | |- -8192 < 100 => clear; lia
             | |- 100 < 8192 => clear; lia
             | |- OpSurfaceCollision.f32_to_s16_Z px0 = Some 100 => unfold px0; vm_compute; reflexivity
             end).
      - change (384 * ((100 + 8192) / 1024) + 24 * ((100 + 8192) / 1024) + 16) with 3280.
        eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu_m0_ip | intros; repeat split; [exact (Mem.valid_block_unchanged_on _ _ _ _ Hu_sc_m0 (Hgv0 _ _ Hsdyn)) | exact Hdyn_ne | exact Hdyn_nsc] | exact Ldyn_w0].
      - change (384 * ((100 + 8192) / 1024) + 24 * ((100 + 8192) / 1024) + 16) with 3280.
        eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu_m0_ip | intros; repeat split; [exact (Mem.valid_block_unchanged_on _ _ _ _ Hu_sc_m0 (Hgv0 _ _ Hsstat)) | exact Hstat_ne | exact Hstat_nsc] | exact Lstat_w0].
      - intros b_cd Hfr_cd.
        assert (Hnb_ip : Ple (Mem.nextblock m0) (Mem.nextblock m_ip)) by exact (Mem.unchanged_on_nextblock _ _ _ Hu_m0_ip).
        assert (Hsn_cd : b_sn_r <> b_cd) by (intros ->; apply Hfr_cd; unfold Mem.valid_block in *; eapply Plt_Ple_trans; [exact Hvb_snr0 | exact Hnb_ip]).
        assert (Hs_cd : b_s_r <> b_cd) by (intros ->; apply Hfr_cd; unfold Mem.valid_block in *; eapply Plt_Ple_trans; [exact Hvb_sr0 | exact Hnb_ip]).
        econstructor; try assumption; [| | | constructor].
        + eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu_m0_ip | intros; repeat split; assumption | exact Lnx0].
        + eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu_m0_ip | intros; repeat split; assumption | exact Lsf0].
        + eapply wall_surface_in_mem_unch; [exact Hu_m0_ip | intros; repeat split; assumption | exact Hws0].
      - intros b_sn b_s ws [Heq | []]; inv Heq.
        assert (Hnb_ip : Ple (Mem.nextblock m0) (Mem.nextblock m_ip)) by exact (Mem.unchanged_on_nextblock _ _ _ Hu_m0_ip).
        repeat (match goal with |- _ /\ _ => split end);
          try assumption;
          try (unfold Mem.valid_block in *; eapply Plt_Ple_trans; [exact Hvb_snr0 | exact Hnb_ip]);
          try (unfold Mem.valid_block in *; eapply Plt_Ple_trans; [exact Hvb_sr0 | exact Hnb_ip]).
        unfold MWC.wall_aligned_with_ref, WCP.wcp_demo_wall; cbn [WCP.ws_nx WCP.ws_ny WCP.ws_nz WCP.ws_oo];
          pose proof (OpFindFloorCeilFull.f32_z_exact 0 ltac:(clear; lia)) as [Hr0 Hf0_w];
          pose proof (OpFindFloorCeilFull.f32_z_exact 1 ltac:(clear; lia)) as [Hr1 Hf1_w];
          pose proof (OpFindFloorCeilFull.f32_z_exact 669 ltac:(clear; lia)) as [Hr669 Hf669_w];
          unfold OpSurfaceCollision.f32_z in *;
          repeat split; try assumption; rewrite ?Hr0, ?Hr1, ?Hr669; rewrite ?Rabs_R0, ?Rabs_pos_eq by lra; lra. }
    pose proof (OpFindFloorCeilFull.f32_z_exact 150 ltac:(clear; lia)) as [Hr150 Hf150].
    pose proof (OpFindFloorCeilFull.f32_z_exact 30 ltac:(clear; lia)) as [Hr30 Hf30].
    repeat (cbv zeta; match goal with |- _ /\ _ => split end);
      try assumption;
      try (match goal with
           | |- (Rabs (f32_R px0) <= 8192)%R => rewrite (proj2 Hf100), Rabs_pos_eq by lra; lra
           | |- (Rabs (f32_R (OpSurfaceCollision.f32_z 150)) <= 8192)%R => rewrite Hr150, Rabs_pos_eq by lra; lra
           | |- (Rabs (f32_R (OpSurfaceCollision.f32_z 30)) <= 8192)%R => rewrite Hr30, Rabs_pos_eq by lra; lra
           | |- Float32.cmp _ _ _ = false => unfold WCP.wcp_demo_wall, px0; vm_compute; reflexivity
           | |- WCP.wall_proj_passes_f32 _ _ _ _ => unfold WCP.wcp_demo_wall, WCP.wall_proj_passes_f32, px0; vm_compute; split; [reflexivity | split; reflexivity]
           | |- Int.and Int.zero Int.one = Int.zero \/ _ => left; vm_compute; reflexivity
           end).
    + exists [(b_sn_r, b_s_r, WCP.wcp_demo_wall)]; split; [exact Hbundle_ip | exists b_sn_r, b_s_r; left; reflexivity].
    + (* `Hcell_l`: upper `rwr` misses `wcp_demo_wall` -> `dx_u = 100.0f, dz_u = 100.0f`! *)
      intros m_a1' bnp m_a2' bcl m_a3' bfl m_vc t_c v_c tu mu vu dx_u dz_u Hal1' Hal2' Hal3' Hfc_c Hfc_u Lu0 Lu2.
      assert (Hvb_ip_ip : Mem.valid_block m_ip b_ip)
        by (eapply WCP.wcp_load_valid_block; cbn [Mem.loadv]; rewrite Ptrofs.unsigned_zero; exact Lip0).
      assert (Hfr_np' : ~ Mem.valid_block m_ip bnp) by (eapply Mem.fresh_block_alloc; exact Hal1').
      assert (Hnp_ip' : bnp <> b_ip) by (intros ->; exact (Hfr_np' Hvb_ip_ip)).
      assert (Hvb_np3' : Mem.valid_block m_a3' bnp)
        by (eapply Mem.valid_block_alloc; [exact Hal3' | eapply Mem.valid_block_alloc; [exact Hal2' | eapply Mem.valid_new_block; exact Hal1']]).
      pose proof (Mem.unchanged_on_trans _ _ _ _ (Mem.alloc_unchanged_on (fun _ _ => True) _ _ _ _ _ Hal1')
                    (Mem.unchanged_on_trans _ _ _ _ (Mem.alloc_unchanged_on (fun _ _ => True) _ _ _ _ _ Hal2')
                       (Mem.alloc_unchanged_on (fun _ _ => True) _ _ _ _ _ Hal3'))) as Hu_al'.
      assert (Lip0_3 : Mem.load Mfloat32 m_a3' b_ip 0 = Some (Vsingle px0)) by (eapply Mem.load_unchanged_on; [exact Hu_al' | intros; exact I | exact Lip0]).
      assert (Lip1_3 : Mem.load Mfloat32 m_a3' b_ip 4 = Some (Vsingle z0)) by (eapply Mem.load_unchanged_on; [exact Hu_al' | intros; exact I | exact Lip1]).
      assert (Lip2_3 : Mem.load Mfloat32 m_a3' b_ip 8 = Some (Vsingle px0)) by (eapply Mem.load_unchanged_on; [exact Hu_al' | intros; exact I | exact Lip2]).
      destruct (CSH.op_vec3f_copy_exact _ _ bnp 0 b_ip 0 px0 z0 px0 _ _ _ Hnp_ip' Hvb_np3' ltac:(clear; lia) ltac:(clear; lia) Lip0_3 Lip1_3 Lip2_3 Hfc_c)
        as (_ & Hu_vc' & Lnp0' & Lnp1' & Lnp2'); cbn [Z.add] in Lnp0', Lnp1', Lnp2'.
      assert (Hu_ip_vc : Mem.unchanged_on (fun b _ => Mem.valid_block m_ip b) m_ip m_vc).
      { eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_al' | intros; exact I] |].
        eapply Mem.unchanged_on_implies; [exact Hu_vc' | intros b o Hv Hv_al; split; [exact Hv_al | intros ->; exact (Hfr_np' Hv)]]. }
      assert (Hu_m0_vc' : Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ CRC.is_sc_counter_sym ge b) m0 m_vc).
      { eapply Mem.unchanged_on_trans; [exact Hu_m0_ip | eapply Mem.unchanged_on_implies; [exact Hu_ip_vc | intros b _ (Hv0 & _) _; unfold Mem.valid_block in *; eapply Plt_Ple_trans; [exact Hv0 | exact (Mem.unchanged_on_nextblock _ _ _ Hu_m0_ip)]]]. }
      assert (Hnb_vc' : Ple (Mem.nextblock m0) (Mem.nextblock m_vc)) by exact (Mem.unchanged_on_nextblock _ _ _ Hu_m0_vc').
      assert (Hvb_nc_ip : Mem.valid_block m_ip b_nc)
        by (unfold Mem.valid_block in *; eapply Plt_Ple_trans; [eapply Plt_Ple_trans; [eapply Genv.genv_symb_range; exact Hsnc | exact Hnb_m0] | exact (Mem.unchanged_on_nextblock _ _ _ Hu_m0_ip)]).
      assert (Hnc_np' : b_nc <> bnp) by (intros ->; exact (Hfr_np' Hvb_nc_ip)).
      assert (Hws_vc' : WCP.wall_surface_in_mem m_vc b_s_r WCP.wcp_demo_wall)
        by (eapply wall_surface_in_mem_unch; [exact Hu_m0_vc' | intros; repeat split; assumption | exact Hws0]).
      assert (Hvb_snr_vc' : Mem.valid_block m_vc b_sn_r)
        by (unfold Mem.valid_block in *; eapply Plt_Ple_trans; [exact Hvb_snr0 | exact Hnb_vc']).
      assert (Hvb_sr_vc' : Mem.valid_block m_vc b_s_r)
        by (unfold Mem.valid_block in *; eapply Plt_Ple_trans; [exact Hvb_sr0 | exact Hnb_vc']).
      assert (Lnx_vc' : Mem.loadv Mptr m_vc (Vptr b_sn_r (Ptrofs.repr 0)) = Some Vnullptr)
        by (eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu_m0_vc' | intros; repeat split; assumption | exact Lnx0]).
      assert (Lsf_vc' : Mem.loadv Mptr m_vc (Vptr b_sn_r (Ptrofs.repr 4)) = Some (Vptr b_s_r Ptrofs.zero))
        by (eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu_m0_vc' | intros; repeat split; assumption | exact Lsf0]).
      assert (Hmiss_vc' :
        let rad_eff := if Float32.cmp Cgt CRC.OCS_F32_50 WCP.WCP_F32_200 then WCP.WCP_F32_200 else CRC.OCS_F32_50 in
        let off := WCP.f32_wall_offset BinarySingleNaN.mode_NE
                     (WCP.ws_nx WCP.wcp_demo_wall) (WCP.ws_ny WCP.wcp_demo_wall)
                     (WCP.ws_nz WCP.wcp_demo_wall) (WCP.ws_oo WCP.wcp_demo_wall)
                     px0 (Float32.add z0 CRC.OCS_F32_150) px0 in
        Float32.cmp Cgt off rad_eff = true) by (unfold px0, z0; vm_compute; reflexivity).
      destruct (op_rwr_no_hit_preserves_pos lp m_vc bnp Ptrofs.zero b_dyn b_stat b_nc px0 z0 px0 CRC.OCS_F32_150 CRC.OCS_F32_50 100 100 (Vptr b_sn_r Ptrofs.zero) tu mu vu
                  Hcore ltac:(rewrite Ptrofs.unsigned_zero; change Ptrofs.modulus with 4294967296; clear; lia) Hnc_np'
                  ltac:(unfold Mem.valid_block in *; eapply Plt_Ple_trans; [eapply Plt_Ple_trans; [eapply Genv.genv_symb_range; exact Hsdyn | exact Hnb_m0] | exact Hnb_vc'])
                  ltac:(unfold Mem.valid_block in *; eapply Plt_Ple_trans; [eapply Plt_Ple_trans; [eapply Genv.genv_symb_range; exact Hsstat | exact Hnb_m0] | exact Hnb_vc'])
                  ltac:(unfold Mem.valid_block in *; eapply Plt_Ple_trans; [eapply Plt_Ple_trans; [eapply Genv.genv_symb_range; exact Hsnc | exact Hnb_m0] | exact Hnb_vc'])
                  Hsdyn Hsstat Hsnc
                  ltac:(cbn [Mem.loadv]; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; clear; lia); exact Lnp0')
                  ltac:(cbn [Mem.loadv]; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; clear; lia); exact Lnp1')
                  ltac:(cbn [Mem.loadv]; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; clear; lia); exact Lnp2')
                  ltac:(unfold px0; vm_compute; reflexivity) ltac:(unfold px0; vm_compute; reflexivity) ltac:(clear; lia) ltac:(clear; lia)
                  ltac:(change (384 * ((100 + 8192) / 1024) + 24 * ((100 + 8192) / 1024) + 16) with 3280;
                        eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu_m0_vc' | intros; repeat split; [exact (Mem.valid_block_unchanged_on _ _ _ _ Hu_sc_m0 (Hgv0 _ _ Hsdyn)) | exact Hdyn_ne | exact Hdyn_nsc] | exact Ldyn_w0])
                  ltac:(change (384 * ((100 + 8192) / 1024) + 24 * ((100 + 8192) / 1024) + 16) with 3280;
                        eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu_m0_vc' | intros; repeat split; [exact (Mem.valid_block_unchanged_on _ _ _ _ Hu_sc_m0 (Hgv0 _ _ Hsstat)) | exact Hstat_ne | exact Hstat_nsc] | exact Lstat_w0])
                  (or_intror (ex_intro _ b_sn_r (ex_intro _ b_s_r (ex_intro _ WCP.wcp_demo_wall
                    (conj eq_refl (conj Hvb_snr_vc' (conj Hvb_sr_vc' (conj Lnx_vc' (conj Lsf_vc' (conj Hws_vc' Hmiss_vc'))))))))))
                  Hfc_u)
        as (_ & _ & Lu0' & _ & Lu2').
      cbn [Mem.loadv] in Lu0', Lu2'; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Lu0', Lu2' by (change Ptrofs.max_unsigned with 4294967295; clear; lia).
      rewrite Lu0 in Lu0'; inv Lu0'; rewrite Lu2 in Lu2'; inv Lu2'.
      split; [destruct Hf100 as [_ Hr100']; rewrite Hr100', Rabs_pos_eq by lra; lra |].
      split; [destruct Hf100 as [_ Hr100']; rewrite Hr100', Rabs_pos_eq by lra; lra |].
      exists [(b_sn_r, b_s_r, WCP.wcp_demo_wall)]; exact Hbundle_ip.
Qed.



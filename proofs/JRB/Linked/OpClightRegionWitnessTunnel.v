(* ======================================================================= *)
(* OpClightRegionWitnessTunnel.v — Per-Constructor Constructive            *)
(* Non-Vacuity Witness #4 (`crs_tunnel_water_seal`) + Aggregate            *)
(* `OpClightRegionWitnessesCertificate` bundling ALL FOUR constructive     *)
(* per-constructor witnesses (#2, #4, #5, #6) on concrete `Genv.init_mem`  *)
(* CompCert memories.                                                      *)
(*                                                                         *)
(* 0 `Admitted`, 0 custom axioms, 0 `Parameter`, 0 `Abort`, 0 warnings.    *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos Lia Lra.
Import ListNotations.
From Flocq Require Import Core.Raux IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require
  mario mario_step mario_actions_submerged math_util surface_collision.
From SM64.Proofs.Geometry Require JRBGeometry JRBNoStaticPin JRBSeamProof.
From SM64.Proofs.Linked Require
  JRBLinkCore OpMarioStep OpSurfaceCollision OpPerformStepLoops
  OpFindFloorCeilFull OpRegionPartition OpWallCollisionPushout OpMultiWallCornerSeal
  OpUnified0xAInvariant OpGSineTable OpSaveChainAndFraming OpSaveFileRestA
  OpGSineTableReadOnly
  OpClightStepHelpers OpClightWriteSets OpClightRwrCore OpClightTunnelSeal
  OpClightOutdoorsSeal OpClightRegionBridge
  OpClightRegionWitnessSC OpClightRegionWitnessFloor
  OpClightRegionWitnessCeil OpClightRegionWitnessCave
  OpClightRegionWitnessOutdoors.

Import OpClightRegionWitnessSC OpClightRegionWitnessFloor OpClightRegionWitnessCeil.

Local Open Scope Z_scope.

Module M    := SM64.Generated.mario.
Module MAS  := SM64.Generated.mario_actions_submerged.
Module MU   := SM64.Generated.math_util.
Module SC   := SM64.Generated.surface_collision.
Module OSC  := OpSurfaceCollision.
Module OFC  := OpFindFloorCeilFull.
Module ORP  := OpRegionPartition.
Module OUI  := OpUnified0xAInvariant.
Module OSCF := OpSaveChainAndFraming.
Module CSH  := OpClightStepHelpers.
Module CWS  := OpClightWriteSets.
Module CRC  := OpClightRwrCore.
Module WCP  := OpWallCollisionPushout.
Module COS  := OpClightOutdoorsSeal.
Module CRB  := OpClightRegionBridge.

Local Notation f32_R x   := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

(** Helper: `tunnel_tri_113` belongs to `jrb_all_1219_tris` and NOT to `tunnel_lower_ceils`. *)
Local Lemma tunnel113_in_all1219 :
  In JRBSeamProof.tunnel_tri_113 JRBNoStaticPin.jrb_all_1219_tris.
Proof.
  unfold JRBNoStaticPin.jrb_all_1219_tris.
  apply in_or_app; left.
  pose proof JRBSeamProof.tunnel_mouth_ceils_in_jrb as Hin.
  rewrite Forall_forall in Hin; apply Hin.
  unfold JRBSeamProof.tunnel_mouth_ceils; right; right; left; reflexivity.
Qed.

Local Lemma tunnel113_not_in_lower_ceils :
  ~ In JRBSeamProof.tunnel_tri_113 ORP.tunnel_lower_ceils.
Proof.
  unfold ORP.tunnel_lower_ceils, JRBSeamProof.tunnel_tri_113,
         ORP.tunnel_tri_128, ORP.tunnel_tri_131, ORP.tunnel_tri_132,
         ORP.tunnel_tri_133, ORP.tunnel_tri_134, ORP.tunnel_tri_135, ORP.tunnel_tri_136.
  intro H; repeat (destruct H as [H | H]; [discriminate H |]); exact H.
Qed.

Local Lemma tunnel113_plane_bound_5400_n685 :
  (IZR (JRBGeometry.tri_min_x JRBSeamProof.tunnel_tri_113) <= IZR 5400 <= IZR (JRBGeometry.tri_max_x JRBSeamProof.tunnel_tri_113))%R /\
  (f32_R (OSC.f32_z (-3900)) <= JRBSeamProof.tri_plane_y_R JRBSeamProof.tunnel_tri_113 (IZR 5400) (IZR (-685)))%R.
Proof.
  destruct (OFC.f32_z_exact (-3900) ltac:(clear; lia)) as [Hr _].
  rewrite Hr.
  unfold JRBSeamProof.tri_plane_y_R, JRBGeometry.tri_min_x, JRBGeometry.tri_max_x,
         JRBSeamProof.tunnel_tri_113, JRBGeometry.tri_cross,
         JRBGeometry.t_v1, JRBGeometry.t_v2, JRBGeometry.t_v3.
  change (Z.min 4842 (Z.min 5457 5457)) with 4842;
  change (Z.max 4842 (Z.max 5457 5457)) with 5457;
  simpl; lra.
Qed.

Local Lemma tunnel113_plane_h_eq :
  OSC.surface_plane_h_f32 (Int.repr 5400) (Int.repr (-685))
    (OSC.f32_z 0) (OSC.f32_z (-1)) (OSC.f32_z 0) (OSC.f32_z (-3900)) = OSC.f32_z (-3900).
Proof.
  rewrite <- (Float32.of_to_bits (OSC.surface_plane_h_f32 _ _ _ _ _ _)),
          <- (Float32.of_to_bits (OSC.f32_z (-3900))).
  f_equal; vm_compute; reflexivity.
Qed.

(** **PER-CONSTRUCTOR CONSTRUCTIVE NON-VACUITY WITNESS `#4` (`crs_tunnel_water_seal`)**:
    From `Genv.init_mem (program_of_program lp) = Some m_init`, allocates real
    CompCert blocks `bm`, `b_np`, `b_sn_c`, `b_s_c` at tunnel airlock position
    `(5400, -4000, -685)` with `tunnel113_surf_in_mem` installed in static
    ceiling slot `(13, 7)` (offset `3008`), proving `jrb_clight_region_inv`
    (`TunnelAirlock`), ALL Stage A (`f_update_swimming_speed`) preconditions,
    AND ALL Stage B (`f_perform_water_full_step`) preconditions including the
    full nested `f_resolve_and_return_wall_collisions` -> `f_find_floor` ->
    `cell_tunnel_ceil_plane_sound` -> `f_find_ceil` non-miss obligation! *)
Theorem op_clight_region_bridge_tunnel_water_precond_inhabited :
  forall lp bsin m_init,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) MU._gSineTable = Some bsin ->
    Genv.init_mem (Ctypes.program_of_program lp) = Some m_init ->
    let ge := globalenv lp in
    exists bm s0 decel fv0 py_mid b_np base_np b_dyn b_stat b_nc,
      let m_mid := CRB.crs_mem s0 in
      CRB.jrb_clight_region_inv lp bm bsin s0 /\
      CRB.crs_reg s0 = OUI.TunnelAirlock /\
      (* Stage A preconditions *)
      Mem.load Mfloat32 m_mid bm 84 = Some (Vsingle fv0) /\
      f32_fin fv0 /\ (Rabs (f32_R fv0) <= 1000000)%R /\
      f32_fin decel /\ (0 <= f32_R decel)%R /\
      (* Stage B preconditions *)
      OFC.globals_valid ge m_mid /\
      Mem.valid_block m_mid b_np /\
      0 <= base_np <= 1000 /\
      b_np <> bm /\ b_np <> bsin /\
      Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b_dyn /\
      Genv.find_symbol ge SC._gStaticSurfacePartition = Some b_stat /\
      Genv.find_symbol ge SC._gNumCalls = Some b_nc /\
      b_np <> b_dyn /\ b_np <> b_stat /\ b_np <> b_nc /\
      bm <> b_dyn /\ bm <> b_stat /\
      (forall id, Genv.find_symbol ge id = Some bm ->
         id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible) /\
      (forall id, Genv.find_symbol ge id = Some b_np ->
         id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible) /\
      Mem.load Mfloat32 m_mid bm 64 = Some (Vsingle py_mid) /\
      f32_fin py_mid /\ (f32_R py_mid < -3712)%R /\
      (forall m_a1 b_cl m_a2 b_fl m_rwr t_r v_r m_ff t_f nx1 ny1 nz1 fl_h,
         Mem.alloc m_mid 0 4 = (m_a1, b_cl) ->
         Mem.alloc m_a1 0 4 = (m_a2, b_fl) ->
         eval_funcall function_entry2 ge m_a2 (Internal M.f_resolve_and_return_wall_collisions)
           [Vptr b_np (Ptrofs.repr base_np); Vsingle (Float32.of_bits (Int.repr 1092616192)); Vsingle (Float32.of_bits (Int.repr 1121714176))]
           t_r m_rwr v_r ->
         Mem.load Mfloat32 m_rwr b_np base_np = Some (Vsingle nx1) ->
         Mem.load Mfloat32 m_rwr b_np (base_np + 4) = Some (Vsingle ny1) ->
         Mem.load Mfloat32 m_rwr b_np (base_np + 8) = Some (Vsingle nz1) ->
         eval_funcall function_entry2 ge m_rwr (Internal SC.f_find_floor)
           [Vsingle nx1; Vsingle ny1; Vsingle nz1; Vptr b_fl Ptrofs.zero] t_f m_ff (Vsingle fl_h) ->
         f32_fin ny1 /\ (-100000 <= f32_R ny1 <= 100000)%R /\
         f32_fin fl_h /\ (-100000 <= f32_R fl_h <= 100000)%R /\
         exists sx' sz' sn_stat,
           OSC.f32_to_s16_Z nx1 = Some sx' /\
           OSC.f32_to_s16_Z nz1 = Some sz' /\
           4638 <= sx' <= 5662 /\ -700 <= sz' <= -669 /\
           Mem.loadv Mint32 m_ff (Vptr b_dyn (Ptrofs.repr (OFC.part_slot_ofs (ORP.point_cell_index sz') (ORP.point_cell_index sx') 1))) = Some Vnullptr /\
           Mem.loadv Mint32 m_ff (Vptr b_stat (Ptrofs.repr (OFC.part_slot_ofs (ORP.point_cell_index sz') (ORP.point_cell_index sx') 1))) = Some sn_stat /\
           OFC.list_valid_in m_ff sn_stat /\
           (forall b_pc, ~ Mem.valid_block m_mid b_pc -> OFC.list_disjoint_from b_pc m_ff sn_stat) /\
           OFC.cell_tunnel_ceil_plane_sound (ORP.point_cell_index sx') (ORP.point_cell_index sz') m_ff sn_stat sx' sz' /\
           (forall b_fil m_fc t_c m_c vc,
              Mem.alloc m_ff 0 4 = (m_fc, b_fil) ->
              eval_funcall function_entry2 ge m_fc (Internal SC.f_find_ceil)
                [Vsingle nx1; Vsingle (Float32.add fl_h CSH.CKS_F32_80); Vsingle nz1; Vptr b_cl Ptrofs.zero] t_c m_c vc ->
              vc <> Vsingle (OSC.f32_z 20000) /\
              (forall hc, vc = Vsingle hc -> (-100000 <= f32_R hc)%R))).
Proof.
  intros lp bsin m_init Hcore Hsym Hinit ge.
  destruct (init_mem_sc_globals_zero lp bsin m_init Hcore Hsym Hinit)
    as (m_sc & b_dyn & b_stat & b_nc & b_cam & Hge_nb & Hgv0 & Hv_sin0 & Hnb_sin0 & Hsin0 &
        Hsdyn & Hsstat & Hsnc & Hscam & Hdyn_stat & Hdyn_sin & Hstat_sin & Hcam_sin &
        Hdyn_nsc & Hstat_nsc & Hcam_nsc & Hrp_stat & Hnull_sc & Hcam_zero).
  fold ge in Hge_nb, Hgv0, Hsdyn, Hsstat, Hsnc, Hscam, Hdyn_nsc, Hstat_nsc, Hcam_nsc.
  assert (Hstat_cam : b_stat <> b_cam) by (eapply Genv.global_addresses_distinct; [| exact Hsstat | exact Hscam]; cnv_id_neq).
  destruct (Mem.alloc m_sc 0 256) as [m_a1 bm] eqn:Hal1.
  destruct (Mem.alloc m_a1 0 12) as [m_a2 b_np] eqn:Hal2.
  destruct (Mem.alloc m_a2 0 8) as [m_a3 b_sn_c] eqn:Hal3.
  destruct (Mem.alloc m_a3 0 48) as [m_a4 b_s_c] eqn:Hal4.
  assert (Hfr_bm : ~ Mem.valid_block m_sc bm) by (eapply Mem.fresh_block_alloc; exact Hal1).
  assert (Hfr_np : ~ Mem.valid_block m_sc b_np) by (intros Hv; eapply Mem.fresh_block_alloc; [exact Hal2 | eapply Mem.valid_block_alloc; [exact Hal1 | exact Hv]]).
  assert (Hfr_sn : ~ Mem.valid_block m_sc b_sn_c) by (intros Hv; eapply Mem.fresh_block_alloc; [exact Hal3 | eapply Mem.valid_block_alloc; [exact Hal2 | eapply Mem.valid_block_alloc; [exact Hal1 | exact Hv]]]).
  assert (Hfr_sf : ~ Mem.valid_block m_sc b_s_c) by (intros Hv; eapply Mem.fresh_block_alloc; [exact Hal4 | eapply Mem.valid_block_alloc; [exact Hal3 | eapply Mem.valid_block_alloc; [exact Hal2 | eapply Mem.valid_block_alloc; [exact Hal1 | exact Hv]]]]).
  assert (Hnp_bm : b_np <> bm) by (intros ->; eapply Mem.fresh_block_alloc; [exact Hal2 | eapply Mem.valid_new_block; exact Hal1]).
  assert (Hsn_bm : b_sn_c <> bm) by (intros ->; eapply Mem.fresh_block_alloc; [exact Hal3 | eapply Mem.valid_block_alloc; [exact Hal2 | eapply Mem.valid_new_block; exact Hal1]]).
  assert (Hsn_np : b_sn_c <> b_np) by (intros ->; eapply Mem.fresh_block_alloc; [exact Hal3 | eapply Mem.valid_new_block; exact Hal2]).
  assert (Hsf_bm : b_s_c <> bm) by (intros ->; eapply Mem.fresh_block_alloc; [exact Hal4 | eapply Mem.valid_block_alloc; [exact Hal3 | eapply Mem.valid_block_alloc; [exact Hal2 | eapply Mem.valid_new_block; exact Hal1]]]).
  assert (Hsf_np : b_s_c <> b_np) by (intros ->; eapply Mem.fresh_block_alloc; [exact Hal4 | eapply Mem.valid_block_alloc; [exact Hal3 | eapply Mem.valid_new_block; exact Hal2]]).
  assert (Hsf_sn : b_s_c <> b_sn_c) by (intros ->; eapply Mem.fresh_block_alloc; [exact Hal4 | eapply Mem.valid_new_block; exact Hal3]).
  assert (Hne_sin_bm : bsin <> bm) by (intros ->; exact (Hfr_bm Hv_sin0)).
  assert (Hne_sin_np : bsin <> b_np) by (intros ->; exact (Hfr_np Hv_sin0)).
  assert (Hne_sin_sn : bsin <> b_sn_c) by (intros ->; exact (Hfr_sn Hv_sin0)).
  assert (Hne_sin_sf : bsin <> b_s_c) by (intros ->; exact (Hfr_sf Hv_sin0)).
  assert (Hbm_nsc : ~ CRC.is_sc_counter_sym ge bm) by (intros (id & Hs & _); exact (Hfr_bm (Hgv0 id bm Hs))).
  assert (Hnp_nsc : ~ CRC.is_sc_counter_sym ge b_np) by (intros (id & Hs & _); exact (Hfr_np (Hgv0 id b_np Hs))).
  assert (Hsn_nsc : ~ CRC.is_sc_counter_sym ge b_sn_c) by (intros (id & Hs & _); exact (Hfr_sn (Hgv0 id b_sn_c Hs))).
  assert (Hsf_nsc : ~ CRC.is_sc_counter_sym ge b_s_c) by (intros (id & Hs & _); exact (Hfr_sf (Hgv0 id b_s_c Hs))).
  assert (Hnp_dyn : b_np <> b_dyn) by (intros ->; exact (Hfr_np (Hgv0 _ _ Hsdyn))).
  assert (Hnp_stat : b_np <> b_stat) by (intros ->; exact (Hfr_np (Hgv0 _ _ Hsstat))).
  assert (Hnp_nc : b_np <> b_nc) by (intros ->; exact (Hfr_np (Hgv0 _ _ Hsnc))).
  assert (Hbm_dyn : bm <> b_dyn) by (intros ->; exact (Hfr_bm (Hgv0 _ _ Hsdyn))).
  assert (Hbm_stat : bm <> b_stat) by (intros ->; exact (Hfr_bm (Hgv0 _ _ Hsstat))).
  assert (Hsn_dyn : b_sn_c <> b_dyn) by (intros ->; exact (Hfr_sn (Hgv0 _ _ Hsdyn))).
  assert (Hsn_stat : b_sn_c <> b_stat) by (intros ->; exact (Hfr_sn (Hgv0 _ _ Hsstat))).
  assert (Hsf_dyn : b_s_c <> b_dyn) by (intros ->; exact (Hfr_sf (Hgv0 _ _ Hsdyn))).
  assert (Hsf_stat : b_s_c <> b_stat) by (intros ->; exact (Hfr_sf (Hgv0 _ _ Hsstat))).
  assert (Hbm_cam : bm <> b_cam) by (intros ->; exact (Hfr_bm (Hgv0 _ _ Hscam))).
  assert (Hnp_cam : b_np <> b_cam) by (intros ->; exact (Hfr_np (Hgv0 _ _ Hscam))).
  assert (Hsn_cam : b_sn_c <> b_cam) by (intros ->; exact (Hfr_sn (Hgv0 _ _ Hscam))).
  assert (Hsf_cam : b_s_c <> b_cam) by (intros ->; exact (Hfr_sf (Hgv0 _ _ Hscam))).
  (* Valid-access helpers for the 5 written blocks *)
  assert (Hva_bm : forall ch ofs, 0 <= ofs -> ofs + size_chunk ch <= 256 -> (align_chunk ch | ofs) -> Mem.valid_access m_a4 ch bm ofs Writable).
  { intros ch ofs Ho1 Ho2 Hal; split; [intros o Ho; eapply Mem.perm_implies;
      [eapply Mem.perm_alloc_1; [exact Hal4 | eapply Mem.perm_alloc_1; [exact Hal3 | eapply Mem.perm_alloc_1; [exact Hal2 | eapply Mem.perm_alloc_2; [exact Hal1 | clear - Ho Ho1 Ho2; lia]]]]
      | apply perm_F_any] | exact Hal]. }
  assert (Hva_np : forall ofs, 0 <= ofs -> ofs + 4 <= 12 -> (4 | ofs) -> Mem.valid_access m_a4 Mfloat32 b_np ofs Writable).
  { intros ofs Ho1 Ho2 Hal; split; [intros o Ho; cbn [size_chunk] in Ho; eapply Mem.perm_implies;
      [eapply Mem.perm_alloc_1; [exact Hal4 | eapply Mem.perm_alloc_1; [exact Hal3 | eapply Mem.perm_alloc_2; [exact Hal2 | clear - Ho Ho1 Ho2; lia]]]
      | apply perm_F_any] | exact Hal]. }
  assert (Hva_sn : forall ofs, 0 <= ofs -> ofs + 4 <= 8 -> (4 | ofs) -> Mem.valid_access m_a4 Mptr b_sn_c ofs Writable).
  { intros ofs Ho1 Ho2 Hal; split; [intros o Ho; cbv [size_chunk Mptr Archi.ptr64] in Ho; eapply Mem.perm_implies;
      [eapply Mem.perm_alloc_1; [exact Hal4 | eapply Mem.perm_alloc_2; [exact Hal3 | clear - Ho Ho1 Ho2; lia]]
      | apply perm_F_any] | cbv [align_chunk Mptr Archi.ptr64]; exact Hal]. }
  assert (Hva_sf : forall ch ofs, 0 <= ofs -> ofs + size_chunk ch <= 48 -> (align_chunk ch | ofs) -> Mem.valid_access m_a4 ch b_s_c ofs Writable).
  { intros ch ofs Ho1 Ho2 Hal; split; [intros o Ho; eapply Mem.perm_implies;
      [eapply Mem.perm_alloc_2; [exact Hal4 | clear - Ho Ho1 Ho2; lia] | apply perm_F_any] | exact Hal]. }
  assert (Hva_stat3008 : Mem.valid_access m_a4 Mint32 b_stat 3008 Writable).
  { split; [intros o Ho; cbn [size_chunk] in Ho;
      eapply Mem.perm_alloc_1; [exact Hal4 | eapply Mem.perm_alloc_1; [exact Hal3 | eapply Mem.perm_alloc_1; [exact Hal2 | eapply Mem.perm_alloc_1; [exact Hal1 | apply Hrp_stat; clear - Ho; lia]]]]
     | cbn [align_chunk]; exists 752; clear; lia]. }
  set (px0 := OSC.f32_z 5400).
  set (py0 := OSC.f32_z (-4000)).
  set (pz0 := OSC.f32_z (-685)).
  set (z0  := OSC.f32_z 0).
  set (m1f := OSC.f32_z (-1)).
  set (c39 := OSC.f32_z (-3900)).
  (* Store bm[60..88) *)
  destruct (Mem.valid_access_store m_a4 Mfloat32 bm 60 (Vsingle px0) (Hva_bm Mfloat32 60 ltac:(clear; lia) ltac:(cbn; clear; lia) (ex_intro _ 15 eq_refl))) as [m1 Hs1].
  destruct (Mem.valid_access_store m1 Mfloat32 bm 64 (Vsingle py0) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [clear; lia | cbn; clear; lia | cbn [align_chunk]; exists 16; clear; lia])) as [m2 Hs2].
  destruct (Mem.valid_access_store m2 Mfloat32 bm 68 (Vsingle pz0) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [clear; lia | cbn; clear; lia | cbn [align_chunk]; exists 17; clear; lia])) as [m3 Hs3].
  destruct (Mem.valid_access_store m3 Mfloat32 bm 72 (Vsingle z0) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [clear; lia | cbn; clear; lia | cbn [align_chunk]; exists 18; clear; lia])) as [m4 Hs4].
  destruct (Mem.valid_access_store m4 Mfloat32 bm 76 (Vsingle z0) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [clear; lia | cbn; clear; lia | cbn [align_chunk]; exists 19; clear; lia])) as [m5 Hs5].
  destruct (Mem.valid_access_store m5 Mfloat32 bm 80 (Vsingle z0) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [clear; lia | cbn; clear; lia | cbn [align_chunk]; exists 20; clear; lia])) as [m6 Hs6].
  destruct (Mem.valid_access_store m6 Mfloat32 bm 84 (Vsingle z0) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_bm; [clear; lia | cbn; clear; lia | cbn [align_chunk]; exists 21; clear; lia])) as [m7 Hs7].
  (* Store b_np[0..12) = (5400, -4000, -685) *)
  destruct (Mem.valid_access_store m7 Mfloat32 b_np 0 (Vsingle px0) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_np; [clear; lia | clear; lia | exists 0; clear; lia])) as [m8 Hs8].
  destruct (Mem.valid_access_store m8 Mfloat32 b_np 4 (Vsingle py0) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_np; [clear; lia | clear; lia | exists 1; clear; lia])) as [m9 Hs9].
  destruct (Mem.valid_access_store m9 Mfloat32 b_np 8 (Vsingle pz0) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_np; [clear; lia | clear; lia | exists 2; clear; lia])) as [m10 Hs10].
  (* Store b_sn_c: next=NULL, surface=b_s_c *)
  destruct (Mem.valid_access_store m10 Mptr b_sn_c 0 Vnullptr ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_sn; [clear; lia | clear; lia | exists 0; clear; lia])) as [m11 Hs11].
  destruct (Mem.valid_access_store m11 Mptr b_sn_c 4 (Vptr b_s_c Ptrofs.zero) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_sn; [clear; lia | clear; lia | exists 1; clear; lia])) as [m12 Hs12].
  (* Store b_s_c: tunnel113_surf_in_mem *)
  destruct (Mem.valid_access_store m12 Mint16signed b_s_c 0 (Vint (Int.repr 0)) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_sf; [clear; lia | cbn; clear; lia | cbn; exists 0; clear; lia])) as [m13 Hs13].
  destruct (Mem.valid_access_store m13 Mint16signed b_s_c 6 (Vint (Int.repr (-3900))) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_sf; [clear; lia | cbn; clear; lia | cbn; exists 3; clear; lia])) as [m14 Hs14].
  destruct (Mem.valid_access_store m14 Mint16signed b_s_c 8 (Vint (Int.repr (-2401))) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_sf; [clear; lia | cbn; clear; lia | cbn; exists 4; clear; lia])) as [m15 Hs15].
  destruct (Mem.valid_access_store m15 Mint16signed b_s_c 10 (Vint (Int.repr 4842)) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_sf; [clear; lia | cbn; clear; lia | cbn; exists 5; clear; lia])) as [m16 Hs16].
  destruct (Mem.valid_access_store m16 Mint16signed b_s_c 14 (Vint (Int.repr (-590))) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_sf; [clear; lia | cbn; clear; lia | cbn; exists 7; clear; lia])) as [m17 Hs17].
  destruct (Mem.valid_access_store m17 Mint16signed b_s_c 16 (Vint (Int.repr 5457)) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_sf; [clear; lia | cbn; clear; lia | cbn; exists 8; clear; lia])) as [m18 Hs18].
  destruct (Mem.valid_access_store m18 Mint16signed b_s_c 20 (Vint (Int.repr (-2665))) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_sf; [clear; lia | cbn; clear; lia | cbn; exists 10; clear; lia])) as [m19 Hs19].
  destruct (Mem.valid_access_store m19 Mint16signed b_s_c 22 (Vint (Int.repr 5457)) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_sf; [clear; lia | cbn; clear; lia | cbn; exists 11; clear; lia])) as [m20 Hs20].
  destruct (Mem.valid_access_store m20 Mint16signed b_s_c 26 (Vint (Int.repr (-590))) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_sf; [clear; lia | cbn; clear; lia | cbn; exists 13; clear; lia])) as [m21 Hs21].
  destruct (Mem.valid_access_store m21 Mfloat32 b_s_c 28 (Vsingle z0) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_sf; [clear; lia | cbn; clear; lia | cbn; exists 7; clear; lia])) as [m22 Hs22].
  destruct (Mem.valid_access_store m22 Mfloat32 b_s_c 32 (Vsingle m1f) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_sf; [clear; lia | cbn; clear; lia | cbn; exists 8; clear; lia])) as [m23 Hs23].
  destruct (Mem.valid_access_store m23 Mfloat32 b_s_c 36 (Vsingle z0) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_sf; [clear; lia | cbn; clear; lia | cbn; exists 9; clear; lia])) as [m24 Hs24].
  destruct (Mem.valid_access_store m24 Mfloat32 b_s_c 40 (Vsingle c39) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); apply Hva_sf; [clear; lia | cbn; clear; lia | cbn; exists 10; clear; lia])) as [m25 Hs25].
  (* Install ceiling node `b_sn_c` into `b_stat` at slot `(cz=7, cx=13, slot=1)` -> offset 3008 *)
  destruct (Mem.valid_access_store m25 Mint32 b_stat 3008 (Vptr b_sn_c Ptrofs.zero) ltac:(repeat (eapply Mem.store_valid_access_1; [eassumption |]); exact Hva_stat3008)) as [m0 Hs26].
  assert (Hu_sc_m25 : Mem.unchanged_on (fun b _ => Mem.valid_block m_sc b) m_sc m25).
  { eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact Hal1 |].
    eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact Hal2 |].
    eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact Hal3 |].
    eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact Hal4 |].
    repeat (match goal with Hst : Mem.store _ ?mA _ _ _ = Some _ |- Mem.unchanged_on _ ?mA _ =>
      first [ eapply Mem.store_unchanged_on; [exact Hst | intros _ _ Hv; first [exact (Hfr_bm Hv) | exact (Hfr_np Hv) | exact (Hfr_sn Hv) | exact (Hfr_sf Hv)]]
            | eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst | intros _ _ Hv; first [exact (Hfr_bm Hv) | exact (Hfr_np Hv) | exact (Hfr_sn Hv) | exact (Hfr_sf Hv)]] |] ] end). }
  assert (Hu_sc_m0 : Mem.unchanged_on (fun b o => Mem.valid_block m_sc b /\ (b <> b_stat \/ o < 3008 \/ 3012 <= o)) m_sc m0).
  { eapply Mem.unchanged_on_trans;
      [eapply Mem.unchanged_on_implies; [exact Hu_sc_m25 | intros ? ? [Hv _] _; exact Hv]
      | eapply Mem.store_unchanged_on; [exact Hs26 | intros o Ho [_ [Hne | [Hlt | Hge]]]; [exact (Hne eq_refl) | cbn [size_chunk] in Ho; clear - Ho Hlt; lia | cbn [size_chunk] in Ho; clear - Ho Hge; lia]]]. }
  assert (Hu_sin : Mem.unchanged_on (fun b _ => b = bsin) m_sc m0)
    by (eapply Mem.unchanged_on_implies; [exact Hu_sc_m0 | intros ? ? -> _; split; [exact Hv_sin0 | left; exact (not_eq_sym Hstat_sin)]]).
  assert (Hnb_m0 : Ple (Genv.genv_next ge) (Mem.nextblock m0))
    by (eapply Ple_trans; [exact Hge_nb | exact (Mem.unchanged_on_nextblock _ _ _ Hu_sin)]).
  assert (Hgv_m0 : OFC.globals_valid ge m0)
    by (intros id b Hs; unfold Mem.valid_block; eapply Plt_Ple_trans; [eapply Genv.genv_symb_range; exact Hs | exact Hnb_m0]).
  assert (Hvb_bm0 : Mem.valid_block m0 bm)
    by (repeat (eapply Mem.store_valid_block_1; [eassumption |]); eapply Mem.valid_block_alloc; [exact Hal4 | eapply Mem.valid_block_alloc; [exact Hal3 | eapply Mem.valid_block_alloc; [exact Hal2 | eapply Mem.valid_new_block; exact Hal1]]]).
  assert (Hvb_np0 : Mem.valid_block m0 b_np)
    by (repeat (eapply Mem.store_valid_block_1; [eassumption |]); eapply Mem.valid_block_alloc; [exact Hal4 | eapply Mem.valid_block_alloc; [exact Hal3 | eapply Mem.valid_new_block; exact Hal2]]).
  assert (Hvb_sn0 : Mem.valid_block m0 b_sn_c)
    by (repeat (eapply Mem.store_valid_block_1; [eassumption |]); eapply Mem.valid_block_alloc; [exact Hal4 | eapply Mem.valid_new_block; exact Hal3]).
  assert (Hvb_sf0 : Mem.valid_block m0 b_s_c)
    by (repeat (eapply Mem.store_valid_block_1; [eassumption |]); eapply Mem.valid_new_block; exact Hal4).
  assert (Hnoblk0 : OSCF.mem_no_blk_ptr bsin m0).
  { repeat (first [ eapply OpSaveFileRestA.osr_mem_store_no_blk; [| | eassumption];
                      [| cbn; first [exact I | exact (not_eq_sym Hne_sin_sn) | exact (not_eq_sym Hne_sin_sf)]]
                  | eapply OpSaveFileRestA.osr_mem_alloc_no_blk; [| eassumption] ]); exact Hnb_sin0. }
  assert (Hfx0 : f32_fin px0) by (vm_compute; reflexivity).
  assert (Hfy0 : f32_fin py0 /\ f32_R py0 = (-4000)%R) by (destruct (OFC.f32_z_exact (-4000) ltac:(clear; lia)) as [Hr Hf]; unfold py0; split; [exact Hf | rewrite Hr; lra]).
  assert (Hfz0 : f32_fin pz0) by (vm_compute; reflexivity).
  assert (Hf0  : f32_fin z0 /\ f32_R z0 = 0%R) by (destruct (OFC.f32_z_exact 0 ltac:(clear; lia)) as [Hr Hf]; unfold z0; split; [exact Hf | rewrite Hr; lra]).
  assert (Hsurf0 : tunnel113_surf_in_mem m0 b_s_c).
  { unfold tunnel113_surf_in_mem; repeat (match goal with |- _ /\ _ => split end);
      cbn [Mem.loadv]; rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; clear; lia); cnv_load. }
  assert (Lsn_nx0 : Mem.loadv Mptr m0 (Vptr b_sn_c (Ptrofs.repr 0)) = Some Vnullptr)
    by (cbn [Mem.loadv]; rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; clear; lia); cnv_load).
  assert (Lsn_sf0 : Mem.loadv Mptr m0 (Vptr b_sn_c (Ptrofs.repr 4)) = Some (Vptr b_s_c Ptrofs.zero))
    by (cbn [Mem.loadv]; rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; clear; lia); cnv_load).
  assert (Lstat_3008 : Mem.loadv Mint32 m0 (Vptr b_stat (Ptrofs.repr 3008)) = Some (Vptr b_sn_c Ptrofs.zero))
    by (cbn [Mem.loadv]; rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; clear; lia); rewrite (Mem.load_store_same _ _ _ _ _ _ Hs26); reflexivity).
  assert (Lcam0 : Mem.loadv Mint16signed m0 (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero))
    by (eapply OFC.unchanged_on_loadv; [exact Hu_sc_m0 | intros i _; split; [exact (Hgv0 _ _ Hscam) | left; exact (not_eq_sym Hstat_cam)] | exact Hcam_zero]).
  assert (Ldyn_3008 : Mem.loadv Mint32 m0 (Vptr b_dyn (Ptrofs.repr 3008)) = Some Vnullptr).
  { eapply OFC.unchanged_on_loadv; [exact Hu_sc_m0 | intros i _; split; [exact (Hgv0 _ _ Hsdyn) | left; exact Hdyn_stat] |].
    exact (proj1 (Hnull_sc 7 13 1 ltac:(clear; lia) ltac:(clear; lia) ltac:(clear; lia))). }
  assert (Hnull_fl0 : forall cz cx, 0 <= cz < 16 -> 0 <= cx < 16 ->
      Mem.loadv Mint32 m0 (Vptr b_dyn (Ptrofs.repr (OFC.part_slot_ofs cz cx 0))) = Some Vnullptr /\
      Mem.loadv Mint32 m0 (Vptr b_stat (Ptrofs.repr (OFC.part_slot_ofs cz cx 0))) = Some Vnullptr).
  { intros cz cx Hcz Hcx; destruct (Hnull_sc cz cx 0 Hcz Hcx ltac:(clear; lia)) as [Hd Hs]; split.
    - eapply OFC.unchanged_on_loadv; [exact Hu_sc_m0 | intros i _; split; [exact (Hgv0 _ _ Hsdyn) | left; exact Hdyn_stat] | exact Hd].
    - eapply OFC.unchanged_on_loadv; [exact Hu_sc_m0 | intros i Hi; split; [exact (Hgv0 _ _ Hsstat) |] | exact Hs].
      unfold OFC.part_slot_ofs in Hi; cbn [size_chunk] in Hi;
        rewrite Ptrofs.unsigned_repr in Hi by (change Ptrofs.max_unsigned with 4294967295; clear - Hcz Hcx; lia).
      right; clear - Hi Hcz Hcx; lia. }
  assert (Lnp0 : Mem.loadv Mfloat32 m0 (Vptr b_np (Ptrofs.add (Ptrofs.repr 0) (Ptrofs.repr 0))) = Some (Vsingle px0))
    by (cbn [Mem.loadv]; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; clear; lia); cnv_load).
  assert (Lnp4 : Mem.loadv Mfloat32 m0 (Vptr b_np (Ptrofs.add (Ptrofs.repr 0) (Ptrofs.repr 4))) = Some (Vsingle py0))
    by (cbn [Mem.loadv]; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; clear; lia); cnv_load).
  assert (Lnp8 : Mem.loadv Mfloat32 m0 (Vptr b_np (Ptrofs.add (Ptrofs.repr 0) (Ptrofs.repr 8))) = Some (Vsingle pz0))
    by (cbn [Mem.loadv]; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; clear; lia); cnv_load).
  set (s0 := CRB.mkJRBA1ClightRegionState m0 px0 py0 pz0 z0 z0 z0 z0 OUI.TunnelAirlock).
  exists bm, s0, z0, z0, py0, b_np, 0, b_dyn, b_stat, b_nc.
  unfold CRB.jrb_clight_region_inv, s0; cbn [CRB.crs_mem CRB.crs_px CRB.crs_py CRB.crs_pz CRB.crs_vx CRB.crs_vy CRB.crs_vz CRB.crs_fvel CRB.crs_reg].
  repeat (cbv zeta; match goal with |- _ /\ _ => split end);
    try assumption; try (apply not_eq_sym; assumption); try reflexivity;
    try (eapply Mem.valid_block_unchanged_on; [exact Hu_sin | exact Hv_sin0]);
    try (exact (OpGSineTable.gSineTable_intact_unchanged m_sc m0 bsin Hu_sin Hsin0));
    try (destruct Hfy0 as [Hfy1 Hry1]; destruct Hf0 as [Hf01 Hr01]; assumption);
    try cnv_load;
    try (clear; lia);
    try (destruct Hfy0 as [_ Hry1]; destruct Hf0 as [_ Hr01]; rewrite ?Hry1, ?Hr01, ?Rabs_R0; lra).
  - intros id Hs; exfalso; exact (Hfr_bm (Hgv0 id bm Hs)).
  - intros id Hs; exfalso; exact (Hfr_np (Hgv0 id b_np Hs)).
  - (* Full nested `rwr` -> `find_floor` -> `cell_tunnel_ceil_plane_sound` -> `find_ceil`! *)
    intros m_a1' b_cl m_a2' b_fl m_rwr t_r v_r m_ff t_f nx1 ny1 nz1 fl_h
      HA_cl HA_fl Hfc_rwr Lnx1 Lny1 Lnz1 Hfc_ff.
    assert (Hu_0_a2 : Mem.unchanged_on (fun b _ => Mem.valid_block m0 b) m0 m_a2')
      by (eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact HA_cl | eapply Mem.alloc_unchanged_on; exact HA_fl]).
    assert (Hfr_cl : ~ Mem.valid_block m0 b_cl) by (eapply Mem.fresh_block_alloc; exact HA_cl).
    assert (Hfr_fl : ~ Mem.valid_block m0 b_fl) by (intros Hv; eapply Mem.fresh_block_alloc; [exact HA_fl | eapply Mem.valid_block_alloc; [exact HA_cl | exact Hv]]).
    assert (Hvb_cl_a2 : Mem.valid_block m_a2' b_cl) by (eapply Mem.valid_block_alloc; [exact HA_fl | eapply Mem.valid_new_block; exact HA_cl]).
    assert (Hvb_fl_a2 : Mem.valid_block m_a2' b_fl) by (eapply Mem.valid_new_block; exact HA_fl).
    assert (Hcl_fl : b_cl <> b_fl) by (intros ->; eapply Mem.fresh_block_alloc; [exact HA_fl | eapply Mem.valid_new_block; exact HA_cl]).
    assert (Hcl_np : b_cl <> b_np) by (intros ->; exact (Hfr_cl Hvb_np0)).
    assert (Hcl_nc : b_cl <> b_nc) by (intros ->; exact (Hfr_cl (Hgv_m0 _ _ Hsnc))).
    assert (Hfl_np : b_fl <> b_np) by (intros ->; exact (Hfr_fl Hvb_np0)).
    assert (Hfl_nc : b_fl <> b_nc) by (intros ->; exact (Hfr_fl (Hgv_m0 _ _ Hsnc))).
    assert (Ldyn_w : Mem.loadv Mptr m_a2' (Vptr b_dyn (Ptrofs.repr (384 * ((-685 + 8192) / 1024) + 24 * ((5400 + 8192) / 1024) + 16))) = Some Vnullptr).
    { replace (384 * ((-685 + 8192) / 1024) + 24 * ((5400 + 8192) / 1024) + 16) with (OFC.part_slot_ofs 7 13 2) by (vm_compute; reflexivity).
      change Mptr with Mint32.
      eapply OFC.unchanged_on_loadv; [exact Hu_0_a2 | intros; exact (Hgv_m0 _ _ Hsdyn) |].
      eapply OFC.unchanged_on_loadv; [exact Hu_sc_m0 | intros; split; [exact (Hgv0 _ _ Hsdyn) | left; exact Hdyn_stat] |].
      exact (proj1 (Hnull_sc 7 13 2 ltac:(clear; lia) ltac:(clear; lia) ltac:(clear; lia))). }
    assert (Lstat_w : Mem.loadv Mptr m_a2' (Vptr b_stat (Ptrofs.repr (384 * ((-685 + 8192) / 1024) + 24 * ((5400 + 8192) / 1024) + 16))) = Some Vnullptr).
    { replace (384 * ((-685 + 8192) / 1024) + 24 * ((5400 + 8192) / 1024) + 16) with (OFC.part_slot_ofs 7 13 2) by (vm_compute; reflexivity).
      change Mptr with Mint32.
      eapply OFC.unchanged_on_loadv; [exact Hu_0_a2 | intros; exact (Hgv_m0 _ _ Hsstat) |].
      eapply OFC.unchanged_on_loadv; [exact Hu_sc_m0 | intros i Hi; split; [exact (Hgv0 _ _ Hsstat) | right; cbn [size_chunk] in Hi; unfold OFC.part_slot_ofs in Hi; rewrite Ptrofs.unsigned_repr in Hi by (change Ptrofs.max_unsigned with 4294967295; clear; lia); clear - Hi; lia] |].
      exact (proj2 (Hnull_sc 7 13 2 ltac:(clear; lia) ltac:(clear; lia) ltac:(clear; lia))). }
    destruct (op_rwr_no_hit_preserves_pos lp m_a2' b_np (Ptrofs.repr 0) b_dyn b_stat b_nc
                px0 py0 pz0 (Float32.of_bits (Int.repr 1092616192)) (Float32.of_bits (Int.repr 1121714176))
                5400 (-685) Vnullptr t_r m_rwr v_r
                Hcore ltac:(change Ptrofs.modulus with 4294967296; rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; clear; lia); clear; lia)
                (not_eq_sym Hnp_nc)
                (Mem.valid_block_unchanged_on _ _ _ _ Hu_0_a2 (Hgv_m0 _ _ Hsdyn))
                (Mem.valid_block_unchanged_on _ _ _ _ Hu_0_a2 (Hgv_m0 _ _ Hsstat))
                (Mem.valid_block_unchanged_on _ _ _ _ Hu_0_a2 (Hgv_m0 _ _ Hsnc))
                Hsdyn Hsstat Hsnc
                (OFC.unchanged_on_loadv _ _ _ _ _ _ _ Hu_0_a2 (fun _ _ => Hvb_np0) Lnp0)
                (OFC.unchanged_on_loadv _ _ _ _ _ _ _ Hu_0_a2 (fun _ _ => Hvb_np0) Lnp4)
                (OFC.unchanged_on_loadv _ _ _ _ _ _ _ Hu_0_a2 (fun _ _ => Hvb_np0) Lnp8)
                ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
                ltac:(clear; lia) ltac:(clear; lia)
                ltac:(exact Ldyn_w) Lstat_w (or_introl eq_refl) Hfc_rwr)
      as (_ & Hu_a2_rwr & Lr0 & Lr4 & Lr8).
    cbn [Mem.loadv] in Lr0, Lr4, Lr8; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Lr0, Lr4, Lr8 by (change Ptrofs.max_unsigned with 4294967295; clear; lia).
    cbn [Z.add] in Lnx1, Lny1, Lnz1.
    rewrite Lr0 in Lnx1; inv Lnx1; rewrite Lr4 in Lny1; inv Lny1; rewrite Lr8 in Lnz1; inv Lnz1.
    assert (Hu_0_rwr : Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> b_np /\ ~ CRC.is_sc_counter_sym ge b) m0 m_rwr).
    { eapply Mem.unchanged_on_trans;
        [eapply Mem.unchanged_on_implies; [exact Hu_0_a2 | intros ? ? [Hv _] _; exact Hv]
        | eapply Mem.unchanged_on_implies; [exact Hu_a2_rwr | intros b _ [_ [Hne Hnsc]] _; split; [exact Hne | intros ->; exact (Hnsc (ex_intro _ SC._gNumCalls (conj Hsnc (or_introl eq_refl))))]]]. }
    destruct (op_find_floor_empty_partitions lp m0 b_np b_dyn b_stat m_rwr
                (Vsingle px0) (Vsingle py0) (Vsingle pz0) b_fl t_f m_ff (Vsingle fl_h)
                Hcore Hnb_m0 Hsdyn Hsstat (not_eq_sym Hnp_dyn) (not_eq_sym Hnp_stat)
                Hdyn_nsc Hstat_nsc Hnull_fl0 Hfr_fl
                (Mem.valid_block_unchanged_on _ _ _ _ Hu_a2_rwr Hvb_fl_a2)
                Hu_0_rwr Hfc_ff) as [Efl _].
    inv Efl.
    destruct (CWS.op_find_floor_writes_only lp m_rwr (Vsingle px0) (Vsingle py0) (Vsingle pz0) b_fl Ptrofs.zero t_f m_ff (Vsingle (OSC.f32_z (-11000))) Hcore Hfc_ff)
      as (_ & Hu_rwr_ff).
    assert (Hu_0_ff : Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> b_np /\ ~ CRC.is_sc_counter_sym ge b) m0 m_ff).
    { eapply Mem.unchanged_on_trans; [exact Hu_0_rwr |].
      eapply Mem.unchanged_on_implies; [exact Hu_rwr_ff | intros b _ (Hv0 & Hne & Hnsc) _].
      split; [exact (Mem.valid_block_unchanged_on _ _ _ _ Hu_0_rwr Hv0) |].
      split; [intros ->; exact (Hfr_fl Hv0) |].
      intros sym Hs;
        split; [intros ->; apply Hnsc; exists SC._gNumCalls; split; [exact Hs | left; reflexivity]
        | split; [intros ->; apply Hnsc; exists SC._gNumFindFloorMisses; split; [exact Hs | right; left; reflexivity]
        | intros ->; apply Hnsc; exists SC._gFindFloorIncludeSurfaceIntangible; split; [exact Hs | right; right; reflexivity]]]. }
    assert (Hfl_ex : f32_fin (OSC.f32_z (-11000)) /\ f32_R (OSC.f32_z (-11000)) = (-11000)%R)
      by (destruct (OFC.f32_z_exact (-11000) ltac:(clear; lia)) as [Hr Hf]; split; [exact Hf | rewrite Hr; lra]).
    repeat (match goal with |- _ /\ _ => split end);
      [ exact (proj1 Hfy0) | rewrite (proj2 Hfy0); lra | rewrite (proj2 Hfy0); lra
      | exact (proj1 Hfl_ex) | rewrite (proj2 Hfl_ex); lra | rewrite (proj2 Hfl_ex); lra | ].
    exists 5400, (-685), (Vptr b_sn_c Ptrofs.zero).
    assert (Ldyn_ff : Mem.loadv Mint32 m_ff (Vptr b_dyn (Ptrofs.repr 3008)) = Some Vnullptr)
      by (eapply OFC.unchanged_on_loadv; [exact Hu_0_ff | intros; repeat split; [exact (Hgv_m0 _ _ Hsdyn) | exact (not_eq_sym Hnp_dyn) | exact Hdyn_nsc] | exact Ldyn_3008]).
    assert (Lstat_ff : Mem.loadv Mint32 m_ff (Vptr b_stat (Ptrofs.repr 3008)) = Some (Vptr b_sn_c Ptrofs.zero))
      by (eapply OFC.unchanged_on_loadv; [exact Hu_0_ff | intros; repeat split; [exact (Hgv_m0 _ _ Hsstat) | exact (not_eq_sym Hnp_stat) | exact Hstat_nsc] | exact Lstat_3008]).
    assert (Lsn_nx_ff : Mem.loadv Mptr m_ff (Vptr b_sn_c (Ptrofs.repr 0)) = Some Vnullptr)
      by (eapply OFC.unchanged_on_loadv; [exact Hu_0_ff | intros; repeat split; [exact Hvb_sn0 | exact Hsn_np | exact Hsn_nsc] | exact Lsn_nx0]).
    assert (Lsn_sf_ff : Mem.loadv Mptr m_ff (Vptr b_sn_c (Ptrofs.repr 4)) = Some (Vptr b_s_c Ptrofs.zero))
      by (eapply OFC.unchanged_on_loadv; [exact Hu_0_ff | intros; repeat split; [exact Hvb_sn0 | exact Hsn_np | exact Hsn_nsc] | exact Lsn_sf0]).
    assert (Lcam_ff : Mem.loadv Mint16signed m_ff (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero))
      by (eapply OFC.unchanged_on_loadv; [exact Hu_0_ff | intros; repeat split; [exact (Hgv_m0 _ _ Hscam) | exact (not_eq_sym Hnp_cam) | exact Hcam_nsc] | exact Lcam0]).
    assert (Hsurf_ff : tunnel113_surf_in_mem m_ff b_s_c)
      by (eapply tunnel113_surf_in_mem_unch; [exact Hu_0_ff | intros; repeat split; [exact Hvb_sf0 | exact Hsf_np | exact Hsf_nsc] | exact Hsurf0]).
    assert (Hvb_sn_ff : Mem.valid_block m_ff b_sn_c) by (eapply Mem.valid_block_unchanged_on; [exact Hu_0_ff | exact Hvb_sn0]).
    assert (Hvb_sf_ff : Mem.valid_block m_ff b_s_c) by (eapply Mem.valid_block_unchanged_on; [exact Hu_0_ff | exact Hvb_sf0]).
    assert (Hvb_cl_ff : Mem.valid_block m_ff b_cl).
    { eapply Mem.valid_block_unchanged_on; [exact Hu_rwr_ff |].
      eapply Mem.valid_block_unchanged_on; [exact Hu_a2_rwr | exact Hvb_cl_a2]. }
    repeat (match goal with |- _ /\ _ => split end);
      [ vm_compute; reflexivity
      | vm_compute; reflexivity
      | clear; lia
      | clear; lia
      | clear; lia
      | clear; lia
      | replace (OFC.part_slot_ofs (ORP.point_cell_index (-685)) (ORP.point_cell_index 5400) 1) with 3008 by (vm_compute; reflexivity); exact Ldyn_ff
      | replace (OFC.part_slot_ofs (ORP.point_cell_index (-685)) (ORP.point_cell_index 5400) 1) with 3008 by (vm_compute; reflexivity); exact Lstat_ff
      | eapply OFC.lvi_cons; [exact Hvb_sn_ff | unfold OSC.SN_NEXT; rewrite Ptrofs.add_zero_l; exact Lsn_nx_ff | unfold OSC.SN_SURF; rewrite Ptrofs.add_zero_l; exact Lsn_sf_ff | intros bs os E; inv E; exact Hvb_sf_ff | apply OFC.lvi_nil]
      | intros b_pc Hnv_pc; eapply OFC.ldf_cons;
          [ intros ->; exact (Hnv_pc Hvb_sn0)
          | unfold OSC.SN_NEXT; rewrite Ptrofs.add_zero_l; exact Lsn_nx_ff
          | unfold OSC.SN_SURF; rewrite Ptrofs.add_zero_l; exact Lsn_sf_ff
          | intros bs os E ->; inv E; exact (Hnv_pc Hvb_sf0)
          | apply OFC.ldf_nil ]
      | (* `cell_tunnel_ceil_plane_sound` on `tunnel_tri_113` *)
        intros s Hon; inv Hon;
        [ unfold OSC.SN_SURF in *; rewrite Ptrofs.add_zero_l in *; change Mptr with Mint32 in Lsn_sf_ff;
          match goal with Hld : Mem.loadv Mint32 m_ff (Vptr b_sn_c (Ptrofs.repr 4)) = Some s |- _ => rewrite Lsn_sf_ff in Hld; inv Hld end;
          exists JRBSeamProof.tunnel_tri_113;
          destruct Hsurf_ff as (_ & Lly & Luy & _ & _ & _ & _ & _ & _ & Lnx_s & Lny_s & Lnz_s & Loo_s);
          repeat (match goal with |- _ /\ _ => split end);
          [ exact tunnel113_in_all1219
          | vm_compute; reflexivity
          | vm_compute; reflexivity
          | vm_compute; reflexivity
          | exists b_s_c, Ptrofs.zero; unfold ORP.SURF_LOWERY, ORP.SURF_UPPERY; rewrite Ptrofs.add_zero_l;
            replace (JRBGeometry.tri_min_y JRBSeamProof.tunnel_tri_113) with (-3900) by (vm_compute; reflexivity);
            replace (JRBGeometry.tri_max_y JRBSeamProof.tunnel_tri_113) with (-2401) by (vm_compute; reflexivity);
            repeat split; assumption
          | intros bs os nx ny nz oo E Hnx Hny Hnz Hoo _; inv E; rewrite Ptrofs.add_zero_l in Hnx, Hny, Hnz, Hoo;
            rewrite Lnx_s in Hnx; inv Hnx; rewrite Lny_s in Hny; inv Hny; rewrite Lnz_s in Hnz; inv Hnz; rewrite Loo_s in Hoo; inv Hoo;
            cbv zeta; rewrite tunnel113_plane_h_eq; repeat (match goal with |- _ /\ _ => split end);
            [ vm_compute; reflexivity
            | intros _; exact tunnel113_plane_bound_5400_n685
            | intros Hin; exfalso; exact (tunnel113_not_in_lower_ceils Hin) ] ]
        | unfold OSC.SN_NEXT in *; rewrite Ptrofs.add_zero_l in *; change Mptr with Mint32 in Lsn_nx_ff;
          match goal with Hld : Mem.loadv Mint32 m_ff (Vptr b_sn_c (Ptrofs.repr 0)) = Some _ |- _ => rewrite Lsn_nx_ff in Hld; inv Hld end;
          exfalso; eapply OSC.not_on_list_null; eassumption ]
      | ].
    (* `f_find_ceil` on `m_fc` hits `tunnel_tri_113` -> returns `f32_z (-3900)`! *)
    intros b_fil m_fc t_c m_c vc HA_fc Hfc_c.
    assert (Hu_ff_fc : Mem.unchanged_on (fun _ _ => True) m_ff m_fc) by (eapply Mem.alloc_unchanged_on; exact HA_fc).
    assert (Hgv_fc : OFC.globals_valid ge m_fc).
    { intros sym b Hs; eapply Mem.valid_block_alloc; [exact HA_fc | eapply Mem.valid_block_unchanged_on; [exact Hu_0_ff | exact (Hgv_m0 sym b Hs)]]. }
    destruct (op_find_ceil_single_tunnel113_hits lp m_fc b_cl b_dyn b_stat b_cam b_sn_c b_s_c t_c m_c vc
                Hcore Hgv_fc (Mem.valid_block_alloc _ _ _ _ _ HA_fc _ Hvb_cl_ff)
                Hsdyn Hsstat Hscam
                (fun E => Hfr_cl (eq_rect_r (fun b => Mem.valid_block m0 b) (Hgv_m0 _ _ Hsdyn) E))
                (fun E => Hfr_cl (eq_rect_r (fun b => Mem.valid_block m0 b) (Hgv_m0 _ _ Hsstat) E))
                (fun E => Hfr_cl (eq_rect_r (fun b => Mem.valid_block m0 b) (Hgv_m0 _ _ Hscam) E))
                (fun E => Hfr_cl (eq_rect_r (fun b => Mem.valid_block m0 b) Hvb_sn0 E))
                (fun E => Hfr_cl (eq_rect_r (fun b => Mem.valid_block m0 b) Hvb_sf0 E))
                (Mem.valid_block_alloc _ _ _ _ _ HA_fc _ Hvb_sn_ff)
                (Mem.valid_block_alloc _ _ _ _ _ HA_fc _ Hvb_sf_ff)
                (OFC.unchanged_on_loadv _ _ _ _ _ _ _ Hu_ff_fc (fun _ _ => I) Lcam_ff)
                (OFC.unchanged_on_loadv _ _ _ _ _ _ _ Hu_ff_fc (fun _ _ => I) Ldyn_ff)
                (OFC.unchanged_on_loadv _ _ _ _ _ _ _ Hu_ff_fc (fun _ _ => I) Lstat_ff)
                (OFC.unchanged_on_loadv _ _ _ _ _ _ _ Hu_ff_fc (fun _ _ => I) Lsn_nx_ff)
                (OFC.unchanged_on_loadv _ _ _ _ _ _ _ Hu_ff_fc (fun _ _ => I) Lsn_sf_ff)
                (tunnel113_surf_in_mem_unch _ _ _ _ Hu_ff_fc (fun _ => I) Hsurf_ff)
                Hfc_c) as [_ ->].
    split.
    + intro E; inv E; match goal with H : OSC.f32_z (-3900) = OSC.f32_z 20000 |- _ =>
        apply (f_equal Float32.to_bits) in H; vm_compute in H; discriminate H end.
    + intros hc E; inv E; destruct (OFC.f32_z_exact (-3900) ltac:(clear; lia)) as [Hr _]; rewrite Hr; lra.
Qed.

(** **AGGREGATE CERTIFICATE (`OpClightRegionWitnessesCertificate`)**:
    Bundles ALL FOUR per-constructor constructive non-vacuity witnesses
    (`#2 crs_outdoors_air_seal`, `#4 crs_tunnel_water_seal`,
     `#5 crs_cave_ground_step`, `#6 crs_cave_air_step`) on concrete
    `Genv.init_mem`-derived CompCert memories alongside the core bridge
    certificate `CRB.OpClightRegionBridgeCertificate`. *)
Record OpClightRegionWitnessesCertificate : Prop := {
  crw_core_bridge       : CRB.OpClightRegionBridgeCertificate;
  crw_outdoors_air_wit  :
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
              exists nodes_l, COS.north_cliff_cell_bundle lp m_ip bm b_dyn b_stat b_nc w_ref dx_u dz_u nodes_l));
  crw_tunnel_water_wit  :
    forall lp bsin m_init,
      JRBLinkCore.jrb_linked_core lp ->
      Genv.find_symbol (globalenv lp) MU._gSineTable = Some bsin ->
      Genv.init_mem (Ctypes.program_of_program lp) = Some m_init ->
      let ge := globalenv lp in
      exists bm s0 decel fv0 py_mid b_np base_np b_dyn b_stat b_nc,
        let m_mid := CRB.crs_mem s0 in
        CRB.jrb_clight_region_inv lp bm bsin s0 /\
        CRB.crs_reg s0 = OUI.TunnelAirlock /\
        Mem.load Mfloat32 m_mid bm 84 = Some (Vsingle fv0) /\
        f32_fin fv0 /\ (Rabs (f32_R fv0) <= 1000000)%R /\
        f32_fin decel /\ (0 <= f32_R decel)%R /\
        OFC.globals_valid ge m_mid /\
        Mem.valid_block m_mid b_np /\
        0 <= base_np <= 1000 /\
        b_np <> bm /\ b_np <> bsin /\
        Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b_dyn /\
        Genv.find_symbol ge SC._gStaticSurfacePartition = Some b_stat /\
        Genv.find_symbol ge SC._gNumCalls = Some b_nc /\
        b_np <> b_dyn /\ b_np <> b_stat /\ b_np <> b_nc /\
        bm <> b_dyn /\ bm <> b_stat /\
        (forall id, Genv.find_symbol ge id = Some bm ->
           id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible) /\
        (forall id, Genv.find_symbol ge id = Some b_np ->
           id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible) /\
        Mem.load Mfloat32 m_mid bm 64 = Some (Vsingle py_mid) /\
        f32_fin py_mid /\ (f32_R py_mid < -3712)%R /\
        (forall m_a1 b_cl m_a2 b_fl m_rwr t_r v_r m_ff t_f nx1 ny1 nz1 fl_h,
           Mem.alloc m_mid 0 4 = (m_a1, b_cl) ->
           Mem.alloc m_a1 0 4 = (m_a2, b_fl) ->
           eval_funcall function_entry2 ge m_a2 (Internal M.f_resolve_and_return_wall_collisions)
             [Vptr b_np (Ptrofs.repr base_np); Vsingle (Float32.of_bits (Int.repr 1092616192)); Vsingle (Float32.of_bits (Int.repr 1121714176))]
             t_r m_rwr v_r ->
           Mem.load Mfloat32 m_rwr b_np base_np = Some (Vsingle nx1) ->
           Mem.load Mfloat32 m_rwr b_np (base_np + 4) = Some (Vsingle ny1) ->
           Mem.load Mfloat32 m_rwr b_np (base_np + 8) = Some (Vsingle nz1) ->
           eval_funcall function_entry2 ge m_rwr (Internal SC.f_find_floor)
             [Vsingle nx1; Vsingle ny1; Vsingle nz1; Vptr b_fl Ptrofs.zero] t_f m_ff (Vsingle fl_h) ->
           f32_fin ny1 /\ (-100000 <= f32_R ny1 <= 100000)%R /\
           f32_fin fl_h /\ (-100000 <= f32_R fl_h <= 100000)%R /\
           exists sx' sz' sn_stat,
             OSC.f32_to_s16_Z nx1 = Some sx' /\
             OSC.f32_to_s16_Z nz1 = Some sz' /\
             4638 <= sx' <= 5662 /\ -700 <= sz' <= -669 /\
             Mem.loadv Mint32 m_ff (Vptr b_dyn (Ptrofs.repr (OFC.part_slot_ofs (ORP.point_cell_index sz') (ORP.point_cell_index sx') 1))) = Some Vnullptr /\
             Mem.loadv Mint32 m_ff (Vptr b_stat (Ptrofs.repr (OFC.part_slot_ofs (ORP.point_cell_index sz') (ORP.point_cell_index sx') 1))) = Some sn_stat /\
             OFC.list_valid_in m_ff sn_stat /\
             (forall b_pc, ~ Mem.valid_block m_mid b_pc -> OFC.list_disjoint_from b_pc m_ff sn_stat) /\
             OFC.cell_tunnel_ceil_plane_sound (ORP.point_cell_index sx') (ORP.point_cell_index sz') m_ff sn_stat sx' sz' /\
             (forall b_fil m_fc t_c m_c vc,
                Mem.alloc m_ff 0 4 = (m_fc, b_fil) ->
                eval_funcall function_entry2 ge m_fc (Internal SC.f_find_ceil)
                  [Vsingle nx1; Vsingle (Float32.add fl_h CSH.CKS_F32_80); Vsingle nz1; Vptr b_cl Ptrofs.zero] t_c m_c vc ->
                vc <> Vsingle (OSC.f32_z 20000) /\
                (forall hc, vc = Vsingle hc -> (-100000 <= f32_R hc)%R)));
  crw_cave_ground_wit   :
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
              Mem.load Mfloat32 m0 b_fl (Ptrofs.unsigned o_fl + 32) = Some (Vsingle ny)));
  crw_cave_air_wit      :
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
              Int.signed ft <> 56))
}.

Theorem op_clight_region_witnesses_certified : OpClightRegionWitnessesCertificate.
Proof.
  constructor.
  - exact CRB.op_clight_region_bridge_certified.
  - exact OpClightRegionWitnessOutdoors.op_clight_region_bridge_outdoors_air_precond_inhabited.
  - exact op_clight_region_bridge_tunnel_water_precond_inhabited.
  - exact OpClightRegionWitnessCave.op_clight_region_bridge_cave_ground_precond_inhabited.
  - exact OpClightRegionWitnessCave.op_clight_region_bridge_cave_air_precond_inhabited.
Qed.

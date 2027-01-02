(* Empty-partition SC.f_find_floor witness lemma for per-constructor non-vacuity *)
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
From SM64.Proofs.Linked Require Import OpClightRegionWitnessSC.

Lemma op_find_floor_empty_partitions :
  forall lp m0 bm b_dyn b_stat m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff,
    JRBLinkCore.jrb_linked_core lp ->
    let ge := globalenv lp in
    Ple (Genv.genv_next ge) (Mem.nextblock m0) ->
    Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol ge SC._gStaticSurfacePartition = Some b_stat ->
    b_dyn <> bm -> b_stat <> bm ->
    ~ CRC.is_sc_counter_sym ge b_dyn ->
    ~ CRC.is_sc_counter_sym ge b_stat ->
    (forall cz cx, 0 <= cz < 16 -> 0 <= cx < 16 ->
       Mem.loadv Mint32 m0 (Vptr b_dyn (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs cz cx 0))) = Some Vnullptr /\
       Mem.loadv Mint32 m0 (Vptr b_stat (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs cz cx 0))) = Some Vnullptr) ->
    ~ Mem.valid_block m0 b_pf ->
    Mem.valid_block m_ff b_pf ->
    Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ CRC.is_sc_counter_sym ge b) m0 m_ff ->
    eval_funcall function_entry2 ge m_ff (Internal SC.f_find_floor)
      [vx_f; vy_f; vz_f; Vptr b_pf Ptrofs.zero] t_ff m_ff' v_ff ->
    v_ff = Vsingle (OpSurfaceCollision.f32_z (-11000)) /\
    Mem.load Mptr m_ff' b_pf 0 = Some Vnullptr.
Proof.
  intros lp m0 bm b_dyn b_stat m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff
    Hcore ge Hnb0 Hsdyn Hsstat Hdyn_ne Hstat_ne Hdyn_nsc Hstat_nsc Hnull Hfr_pf Hvb_pf Hu0 Hfc.
  assert (Hvb_dyn0 : Mem.valid_block m0 b_dyn)
    by (unfold Mem.valid_block; eapply Plt_Ple_trans; [eapply Genv.genv_symb_range; exact Hsdyn | exact Hnb0]).
  assert (Hvb_stat0 : Mem.valid_block m0 b_stat)
    by (unfold Mem.valid_block; eapply Plt_Ple_trans; [eapply Genv.genv_symb_range; exact Hsstat | exact Hnb0]).
  assert (Hpf_not_sym : forall id, Genv.find_symbol ge id = Some b_pf -> False).
  { intros id Hs; apply Hfr_pf; unfold Mem.valid_block; eapply Plt_Ple_trans; [eapply Genv.genv_symb_range; exact Hs | exact Hnb0]. }
  assert (Hgv_ff : OpFindFloorCeilFull.globals_valid ge m_ff).
  { intros id b Hs; unfold Mem.valid_block; eapply Plt_Ple_trans;
      [eapply Genv.genv_symb_range; exact Hs | eapply Ple_trans; [exact Hnb0 | exact (Mem.unchanged_on_nextblock _ _ _ Hu0)]]. }
  pose proof (OpRegionPartition.linked_core_cenv_has_sc lp Hcore) as HC.
  destruct (JRBLinkCore.jrb_core_resolves_find_floor_from_list lp Hcore) as (b_ffl & Hsffl & Hfp_ffl).
  fold ge in Hsffl, Hfp_ffl.
  assert (Hfc_copy : eval_funcall function_entry2 ge m_ff (Internal SC.f_find_floor)
            [vx_f; vy_f; vz_f; Vptr b_pf Ptrofs.zero] t_ff m_ff' v_ff) by exact Hfc.
  inv Hfc; match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [SC.f_find_floor fn_vars] in Ha; inv Ha;
    match goal with Ha2 : alloc_variables _ _ _ _ _ _ |- _ => inv Ha2;
      match goal with Ha3 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha3 end end end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps SC.f_find_floor fn_params] in Hb; inv Hb end.
  match goal with
  | A1 : Mem.alloc m_ff 0 _ = (?M1, ?b1), A2 : Mem.alloc ?M1 0 _ = (?M2, ?b2) |- _ =>
      rename b1 into bH, b2 into bD, A1 into HA1, A2 into HA2, M1 into mA, M2 into mB end.
  cbn [sizeof tfloat] in HA1, HA2.
  assert (HnvH : ~ Mem.valid_block m_ff bH) by exact (Mem.fresh_block_alloc _ _ _ _ _ HA1).
  assert (HnvD : ~ Mem.valid_block m_ff bD)
    by (intro Hv; exact (Mem.fresh_block_alloc _ _ _ _ _ HA2 (Mem.valid_block_alloc _ _ _ _ _ HA1 _ Hv))).
  assert (HneHD : bH <> bD)
    by (intro Heq; subst bD; exact (Mem.fresh_block_alloc _ _ _ _ _ HA2 (Mem.valid_new_block _ _ _ _ _ HA1))).
  assert (HneHpf : bH <> b_pf) by (intros ->; exact (HnvH Hvb_pf)).
  assert (HneDpf : bD <> b_pf) by (intros ->; exact (HnvD Hvb_pf)).
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => cbn [fn_body SC.f_find_floor] in Hx end.
  (* 1. height = -11000.0f *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sassign (Evar SC._height _) _) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; congruence end] end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar SC._height _) _) _ _ _ _ |- _ => inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._height _) _ _ _ |- _ =>
    inv Hl; [rewrite PTree.gso in * by cnv_id_neq; rewrite PTree.gss in *; match goal with E : Some (bH, _) = Some _ |- _ => injection E as <-; clear E end
            | rewrite PTree.gso in * by cnv_id_neq; rewrite PTree.gss in *; discriminate] end.
  cnv_eexpr.
  match goal with Hu : Cop.sem_unary_operation Oneg _ _ _ = Some _ |- _ =>
    cbn [Cop.sem_unary_operation Cop.sem_neg Cop.classify_neg typeof tint] in Hu; inv Hu end.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [Cop.sem_cast Cop.classify_cast typeof tint tfloat] in Hc; inv Hc end.
  rewrite OpSurfaceCollision.int_neg_11000 in *.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Has; cnv_kill_am;
    cbn [access_mode] in *; match goal with E : By_value _ = By_value _ |- _ => inv E end;
    match goal with Hs : Mem.storev Mfloat32 mB _ _ = Some _ |- _ => rename Hs into HstH0 end end.
  (* 2. dynamicHeight = -11000.0f *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sassign (Evar SC._dynamicHeight _) _) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; congruence end] end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar SC._dynamicHeight _) _) _ _ _ _ |- _ => inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._dynamicHeight _) _ _ _ |- _ =>
    inv Hl; [rewrite PTree.gss in *; match goal with E : Some (bD, _) = Some _ |- _ => injection E as <-; clear E end
            | rewrite PTree.gss in *; discriminate] end.
  cnv_eexpr.
  match goal with Hu : Cop.sem_unary_operation Oneg _ _ _ = Some _ |- _ =>
    cbn [Cop.sem_unary_operation Cop.sem_neg Cop.classify_neg typeof tint] in Hu; inv Hu end.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [Cop.sem_cast Cop.classify_cast typeof tint tfloat] in Hc; inv Hc end.
  rewrite OpSurfaceCollision.int_neg_11000 in *.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Has; cnv_kill_am;
    cbn [access_mode] in *; match goal with E : By_value _ = By_value _ |- _ => inv E end;
    match goal with Hs : Mem.storev Mfloat32 _ _ _ = Some _ |- _ => rename Hs into HstD0 end end.
  (* 3. x = (s16) xPos, y = (s16) yPos, z = (s16) zPos *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._x _) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._x _) _ _ _ _ |- _ => inv Hs end.
  cnv_eexpr.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by cnv_id_neq)).
  match goal with E : Some vx_f = Some _ |- _ => injection E as <-; clear E end.
  destruct vx_f as [| | | | fx | ];
    try (match goal with Hc : Cop.sem_cast _ _ tshort _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tfloat tshort] in Hc; discriminate Hc end).
  assert (Hsx : exists sx, OpSurfaceCollision.f32_to_s16_Z fx = Some sx).
  { match goal with Hc : Cop.sem_cast (Vsingle fx) _ tshort ?m_c = Some _ |- _ =>
      cbn [typeof] in Hc;
      change (Cop.sem_cast (Vsingle fx) tfloat tshort m_c)
        with (match Float32.to_int fx with Some i => Some (Vint (Int.sign_ext 16 i)) | None => None end) in Hc;
      destruct (Float32.to_int fx) as [ix|] eqn:Eix; [| discriminate Hc];
      unfold OpSurfaceCollision.f32_to_s16_Z; rewrite Eix; eexists; reflexivity end. }
  destruct Hsx as [sx Hsx]; pose proof (OpSurfaceCollision.f32_to_s16_range _ _ Hsx) as Hrx.
  match goal with Hc1 : Cop.sem_cast (Vsingle fx) _ tshort _ = Some ?vx1,
                  Hc2 : Cop.sem_cast ?vx1 _ tshort _ = Some _ |- _ =>
    cbn [typeof] in Hc1, Hc2;
    pose proof (OpSurfaceCollision.sem_cast_f32_to_s16 _ _ _ _ Hsx Hc1) as ->;
    pose proof (OpSurfaceCollision.sem_cast_s16_s16 _ _ _ Hrx Hc2) as ->; clear Hc1 Hc2 end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._y _) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._y _) _ _ _ _ |- _ => inv Hs end.
  cnv_eexpr.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by cnv_id_neq)).
  match goal with E : Some vy_f = Some _ |- _ => injection E as <-; clear E end.
  destruct vy_f as [| | | | fy | ];
    try (match goal with Hc : Cop.sem_cast _ _ tshort _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tfloat tshort] in Hc; discriminate Hc end).
  match goal with Hc1 : Cop.sem_cast (Vsingle fy) _ tshort _ = Some ?vy1,
                  Hc2 : Cop.sem_cast ?vy1 _ tshort _ = Some _ |- _ => clear Hc1 Hc2 end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._z _) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._z _) _ _ _ _ |- _ => inv Hs end.
  cnv_eexpr.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by cnv_id_neq)).
  match goal with E : Some vz_f = Some _ |- _ => injection E as <-; clear E end.
  destruct vz_f as [| | | | fz | ];
    try (match goal with Hc : Cop.sem_cast _ _ tshort _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tfloat tshort] in Hc; discriminate Hc end).
  assert (Hsz : exists sz, OpSurfaceCollision.f32_to_s16_Z fz = Some sz).
  { match goal with Hc : Cop.sem_cast (Vsingle fz) _ tshort ?m_c = Some _ |- _ =>
      cbn [typeof] in Hc;
      change (Cop.sem_cast (Vsingle fz) tfloat tshort m_c)
        with (match Float32.to_int fz with Some i => Some (Vint (Int.sign_ext 16 i)) | None => None end) in Hc;
      destruct (Float32.to_int fz) as [iz|] eqn:Eiz; [| discriminate Hc];
      unfold OpSurfaceCollision.f32_to_s16_Z; rewrite Eiz; eexists; reflexivity end. }
  destruct Hsz as [sz Hsz]; pose proof (OpSurfaceCollision.f32_to_s16_range _ _ Hsz) as Hrz.
  match goal with Hc1 : Cop.sem_cast (Vsingle fz) _ tshort _ = Some ?vz1,
                  Hc2 : Cop.sem_cast ?vz1 _ tshort _ = Some _ |- _ =>
    cbn [typeof] in Hc1, Hc2;
    pose proof (OpSurfaceCollision.sem_cast_f32_to_s16 _ _ _ _ Hsz Hc1) as ->;
    pose proof (OpSurfaceCollision.sem_cast_s16_s16 _ _ _ Hrz Hc2) as ->; clear Hc1 Hc2 end.
  (* Split: Out-of-bounds -> 1-line delegation to `OpSurfaceCollision.op_find_floor_oob_returns_neg11000`! *)
  assert (Hoob_or_inb : (-8191 <= sx <= 8191 /\ -8191 <= sz <= 8191) \/
                        (sx <= -8192 \/ sx >= 8192 \/ sz <= -8192 \/ sz >= 8192)) by lia.
  destruct Hoob_or_inb as [[Hinx Hinz] | Hoob].
  2:{ destruct (OpSurfaceCollision.op_find_floor_oob_returns_neg11000 ge m_ff fx fy fz b_pf Ptrofs.zero sx sz _ m_ff' v_ff
                  Hvb_pf Hsx Hsz Hoob Hfc_copy) as (_ & -> & Hld_pf & _).
      cbn [Mem.loadv] in Hld_pf; rewrite Ptrofs.unsigned_zero in Hld_pf.
      split; [reflexivity | change Mptr with Mint32; exact Hld_pf]. }
  (* In-bounds: `-8191 <= sx <= 8191 /\ -8191 <= sz <= 8191` *)
  clear Hfc_copy.
  destruct (OpRegionPartition.point_cell_index_in_bounds sx ltac:(unfold OpRegionPartition.LEVEL_BOUNDARY_MAX; lia)) as [_ Hcx_rng].
  destruct (OpRegionPartition.point_cell_index_in_bounds sz ltac:(unfold OpRegionPartition.LEVEL_BOUNDARY_MAX; lia)) as [_ Hcz_rng].
  unfold OpRegionPartition.NUM_CELLS_INDEX in Hcx_rng, Hcz_rng.
  set (cx := OpRegionPartition.point_cell_index sx) in *.
  set (cz := OpRegionPartition.point_cell_index sz) in *.
  (* 4. *pfloor = NULL *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sassign (Ederef _ _) _) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; congruence end] end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef _ _) _) _ _ _ _ |- _ => inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  cnv_eexpr.
  repeat (rewrite PTree.gss in * || (rewrite PTree.gso in * by cnv_id_neq)).
  match goal with E : Some (Vptr b_pf Ptrofs.zero) = Some (Vptr _ _) |- _ => injection E as <- <-; clear E end.
  match goal with Hc1 : Cop.sem_cast (Vint (Int.repr 0)) _ (tptr tvoid) _ = Some ?v0,
                  Hc2 : Cop.sem_cast ?v0 _ _ _ = Some ?v1 |- _ =>
    cbn [typeof Cop.sem_cast Cop.classify_cast tint tptr tvoid] in Hc1; injection Hc1 as <-; clear Hc1;
    apply OpSurfaceCollision.cast_ptr_same in Hc2; subst v1 end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Has; cnv_kill_am;
    cbn [access_mode] in *; match goal with E : By_value _ = By_value _ |- _ => inv E end;
    match goal with Hs : Mem.storev Mint32 _ _ _ = Some ?mZ |- _ => rename Hs into HstPF0; rename mZ into m_f0 end end.
  assert (HuAB : Mem.unchanged_on (fun b _ => Mem.valid_block m_ff b) m_ff mB)
    by (eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact HA1 | eapply Mem.alloc_unchanged_on; exact HA2]).
  assert (HuM0 : Mem.unchanged_on (fun b _ => Mem.valid_block m_ff b /\ b <> b_pf) m_ff m_f0).
  { cbn [Mem.storev] in HstH0, HstD0, HstPF0.
    eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact HuAB | intros ? ? [Hv _] _; exact Hv] |].
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact HstH0 | intros _ _ [Hv _]; exact (HnvH Hv)] |].
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact HstD0 | intros _ _ [Hv _]; exact (HnvD Hv)] |].
    eapply Mem.store_unchanged_on; [exact HstPF0 | intros _ _ [_ Hne]; exact (Hne eq_refl)]. }
  assert (HlH0 : Mem.loadv Mfloat32 m_f0 (Vptr bH Ptrofs.zero) = Some (Vsingle (OpSurfaceCollision.f32_z (-11000)))).
  { cbn [Mem.loadv Mem.storev] in *.
    rewrite (Mem.load_store_other _ _ _ _ _ _ HstPF0) by (left; exact HneHpf).
    rewrite (Mem.load_store_other _ _ _ _ _ _ HstD0) by (left; exact HneHD).
    rewrite (Mem.load_store_same _ _ _ _ _ _ HstH0); reflexivity. }
  assert (HlD0 : Mem.loadv Mfloat32 m_f0 (Vptr bD Ptrofs.zero) = Some (Vsingle (OpSurfaceCollision.f32_z (-11000)))).
  { cbn [Mem.loadv Mem.storev] in *.
    rewrite (Mem.load_store_other _ _ _ _ _ _ HstPF0) by (left; exact HneDpf).
    rewrite (Mem.load_store_same _ _ _ _ _ _ HstD0); reflexivity. }
  assert (Hld_d0 : Mem.loadv Mint32 m_f0 (Vptr b_dyn (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs cz cx 0))) = Some Vnullptr).
  { eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact HuM0 | intros; split; [exact (Hgv_ff _ _ Hsdyn) | intros ->; exact (Hpf_not_sym _ Hsdyn)] |].
    eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu0 | intros; split; [exact Hvb_dyn0 | split; assumption] | exact (proj1 (Hnull cz cx ltac:(lia) ltac:(lia)))]. }
  assert (Hld_s0 : Mem.loadv Mint32 m_f0 (Vptr b_stat (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs cz cx 0))) = Some Vnullptr).
  { eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact HuM0 | intros; split; [exact (Hgv_ff _ _ Hsstat) | intros ->; exact (Hpf_not_sym _ Hsstat)] |].
    eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu0 | intros; split; [exact Hvb_stat0 | split; assumption] | exact (proj2 (Hnull cz cx ltac:(lia) ltac:(lia)))]. }
  (* 5. In-bounds x & z guards -> Sskip *)
  assert (Ex_inb : ((sx <=? -8192) || (8192 <=? sx)) = false) by (apply Bool.orb_false_iff; split; apply Z.leb_gt; lia).
  assert (Ez_inb : ((sz <=? -8192) || (8192 <=? sz)) = false) by (apply Bool.orb_false_iff; split; apply Z.leb_gt; lia).
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ (Sifthenelse (Etempvar SC._t'1 _) _ Sskip)) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; OpSurfaceCollision.split_oob_seq SC._t'1; [| OpSurfaceCollision.kill_oob_guard SC._t'1 Hrx];
      OpSurfaceCollision.step_oob_guard SC._t'1 Hrx; rewrite Ex_inb in *;
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'1 _) _ Sskip) _ _ _ _ |- _ =>
        inv Hi; cnv_eexpr; rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end;
        match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => pose proof (OpSurfaceCollision.bool_val_of_bool_tint false _ _ Hb) as -> end;
        match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs; congruence end end] end.
  OpSurfaceCollision.split_oob_seq SC._t'1; [| OpSurfaceCollision.kill_oob_guard SC._t'1 Hrx].
  OpSurfaceCollision.step_oob_guard SC._t'1 Hrx. rewrite Ex_inb in *.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'1 _) _ Sskip) _ _ _ Out_normal |- _ =>
    inv Hi; cnv_eexpr; rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end;
    match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => pose proof (OpSurfaceCollision.bool_val_of_bool_tint false _ _ Hb) as -> end;
    match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ (Sifthenelse (Etempvar SC._t'2 _) _ Sskip)) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; OpSurfaceCollision.split_oob_seq SC._t'2; [| OpSurfaceCollision.kill_oob_guard SC._t'2 Hrz];
      OpSurfaceCollision.step_oob_guard SC._t'2 Hrz; rewrite Ez_inb in *;
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'2 _) _ Sskip) _ _ _ _ |- _ =>
        inv Hi; cnv_eexpr; rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end;
        match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => pose proof (OpSurfaceCollision.bool_val_of_bool_tint false _ _ Hb) as -> end;
        match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs; congruence end end] end.
  OpSurfaceCollision.split_oob_seq SC._t'2; [| OpSurfaceCollision.kill_oob_guard SC._t'2 Hrz].
  OpSurfaceCollision.step_oob_guard SC._t'2 Hrz. rewrite Ez_inb in *.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'2 _) _ Sskip) _ _ _ Out_normal |- _ =>
    inv Hi; cnv_eexpr; rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end;
    match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => pose proof (OpSurfaceCollision.bool_val_of_bool_tint false _ _ Hb) as -> end;
    match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end end.
  (* 6. cellX, cellZ, dynamic surfaceList *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._cellX _) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._cellX _) _ _ _ _ |- _ =>
    inv Hs; match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply (OpFindFloorCeilFull.eval_cell_index_expr _ _ _ _ SC._x sx) in He;
      [subst | repeat (rewrite PTree.gss || (rewrite PTree.gso by cnv_id_neq)); reflexivity | lia] end end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._cellZ _) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._cellZ _) _ _ _ _ |- _ =>
    inv Hs; match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply (OpFindFloorCeilFull.eval_cell_index_expr _ _ _ _ SC._z sz) in He;
      [subst | repeat (rewrite PTree.gss || (rewrite PTree.gso by cnv_id_neq)); reflexivity | lia] end end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._surfaceList _) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._surfaceList _) _ _ _ _ |- _ =>
    inv Hs; match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply (OpFindFloorCeilFull.eval_partition_slot_load _ _ _ _ SC._gDynamicSurfacePartition b_dyn cz cx 0) in He;
      [rewrite Hld_d0 in He; inv He | exact HC | repeat (rewrite PTree.gso by cnv_id_neq); reflexivity | exact Hsdyn
      | rewrite PTree.gss; reflexivity | rewrite PTree.gso by cnv_id_neq; rewrite PTree.gss; reflexivity
      | lia | lia | lia] end end.
  (* 7. dynamicFloor = find_floor_from_list(Vnullptr, ...) -> Vnullptr, m_f0 unchanged! *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Scall (Some SC._t'3) _ _) (Sset SC._dynamicFloor _)) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ _ |- _ =>
      inv H1; [match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end
              | match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end] end.
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some SC._t'3) _ _) (Sset SC._dynamicFloor _)) _ _ _ Out_normal |- _ =>
    inv H1; [| match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some SC._t'3) _ _) _ _ _ Out_normal |- _ => inv Hc end.
  match goal with He : eval_expr _ _ _ _ (Evar SC._find_floor_from_list _) _ |- _ =>
    inv He; [match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._find_floor_from_list _) _ _ _ |- _ =>
      inv Hl; [repeat (rewrite PTree.gso in * by cnv_id_neq); rewrite PTree.gempty in *; discriminate
              | rewrite Hsffl in *; match goal with E : Some b_ffl = Some _ |- _ => injection E as <-; clear E end];
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cnv_kill_am end end] end.
  rewrite Hfp_ffl in *; match goal with E : Some _ = Some _ |- _ => inv E end.
  match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  match goal with He : eval_expr _ _ _ _ (Etempvar SC._surfaceList _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
    rewrite PTree.gss in *; match goal with E : Some Vnullptr = Some _ |- _ => injection E as <-; clear E end end.
  match goal with Hcs : Cop.sem_cast Vnullptr _ _ _ = Some ?v_c |- _ =>
    cbn [typeof] in Hcs; apply OpSurfaceCollision.cast_ptr_same in Hcs; subst v_c end.
  match goal with Hfc1 : eval_funcall _ _ _ (Internal SC.f_find_floor_from_list) [Vnullptr; _; _; _; _] _ _ _ |- _ =>
    destruct (OpSurfaceCollision.op_find_floor_from_list_on_list _ _ _ _ _ _ _ _ _ _ HC Hfc1) as [(Hv1 & Hm1 & Ht1) | (_ & Hhit)];
    [subst | exfalso; destruct Hhit as (bs & os & _ & _ & _ & _ & _ & _ & _ & _ & Hon & _); exact (OpSurfaceCollision.not_on_list_null _ _ Hon)] end.
  repeat match goal with H : eval_expr _ _ _ _ _ _ |- _ => clear H end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._dynamicFloor _) _ _ _ Out_normal |- _ =>
    inv Hs;
    match goal with He : eval_expr _ _ _ _ (Etempvar SC._t'3 _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end] end;
    cbn [set_opttemp] in *; rewrite PTree.gss in *;
    match goal with E : Some _ = Some _ |- _ => inv E end end.
  (* 8. static surfaceList + floor = find_floor_from_list(Vnullptr, ...) -> Vnullptr, m_f0 unchanged! *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._surfaceList _) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._surfaceList _) _ _ _ _ |- _ =>
    inv Hs; match goal with He : eval_expr _ _ _ _ _ _ |- _ =>
      eapply (OpFindFloorCeilFull.eval_partition_slot_load _ _ _ _ SC._gStaticSurfacePartition b_stat cz cx 0) in He;
      [rewrite Hld_s0 in He; inv He | exact HC | repeat (rewrite PTree.gso by cnv_id_neq); reflexivity | exact Hsstat
      | repeat (rewrite PTree.gso by cnv_id_neq); rewrite PTree.gss; reflexivity
      | repeat (rewrite PTree.gso by cnv_id_neq); rewrite PTree.gss; reflexivity
      | lia | lia | lia] end end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Scall (Some SC._t'4) _ _) (Sset SC._floor _)) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ _ |- _ =>
      inv H1; [match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end
              | match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end] end.
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some SC._t'4) _ _) (Sset SC._floor _)) _ _ _ Out_normal |- _ =>
    inv H1; [| match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some SC._t'4) _ _) _ _ _ Out_normal |- _ => inv Hc end.
  match goal with He : eval_expr _ _ _ _ (Evar SC._find_floor_from_list _) _ |- _ =>
    inv He; [match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._find_floor_from_list _) _ _ _ |- _ =>
      inv Hl; [repeat (rewrite PTree.gso in * by cnv_id_neq); rewrite PTree.gempty in *; discriminate
              | rewrite Hsffl in *; match goal with E : Some b_ffl = Some _ |- _ => injection E as <-; clear E end];
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cnv_kill_am end end] end.
  rewrite Hfp_ffl in *; match goal with E : Some _ = Some _ |- _ => inv E end.
  match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  match goal with He : eval_expr _ _ _ _ (Etempvar SC._surfaceList _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
    rewrite PTree.gss in *; match goal with E : Some Vnullptr = Some _ |- _ => injection E as <-; clear E end end.
  match goal with Hcs : Cop.sem_cast Vnullptr _ _ _ = Some ?v_c |- _ =>
    cbn [typeof] in Hcs; apply OpSurfaceCollision.cast_ptr_same in Hcs; subst v_c end.
  match goal with Hfc2 : eval_funcall _ _ _ (Internal SC.f_find_floor_from_list) [Vnullptr; _; _; _; _] _ _ _ |- _ =>
    destruct (OpSurfaceCollision.op_find_floor_from_list_on_list _ _ _ _ _ _ _ _ _ _ HC Hfc2) as [(Hv2 & Hm2 & Ht2) | (_ & Hhit)];
    [subst | exfalso; destruct Hhit as (bs & os & _ & _ & _ & _ & _ & _ & _ & _ & Hon & _); exact (OpSurfaceCollision.not_on_list_null _ _ Hon)] end.
  repeat match goal with H : eval_expr _ _ _ _ _ _ |- _ => clear H end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._floor _) _ _ _ Out_normal |- _ =>
    inv Hs;
    match goal with He : eval_expr _ _ _ _ (Etempvar SC._t'4 _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end] end;
    cbn [set_opttemp] in *; rewrite PTree.gss in *;
    match goal with E : Some _ = Some _ |- _ => inv E end end.
  (* 9. Intangible check (`floor = Vnullptr` -> no recursive call!) + miss counter (`gNumFindFloorMisses++`) *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SC._t'13 _) (Sifthenelse (Eunop Onotbool _ _) _ _)) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'13 _) _) _ _ _ _ |- _ =>
      inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end];
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'13 _) _ _ _ Out_normal |- _ => inv Hs end;
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Eunop Onotbool _ _) _ _) _ _ _ _ |- _ =>
        inv Hi; destruct b;
        [ match goal with Hc : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Ebinop One _ _ _) _ _) _) _ _ _ _ |- _ =>
            inv Hc; [| match goal with Hi2 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop One _ _ _) _ _) _ _ _ _ |- _ =>
              inv Hi2; destruct b; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end];
              cnv_eexpr;
              repeat (rewrite PTree.gso in * by cnv_id_neq); rewrite PTree.gss in *;
              match goal with E : Some Vnullptr = Some _ |- _ => inv E end;
              match goal with Hc0 : Cop.sem_cast (Vint (Int.repr 0)) _ (tptr tvoid) _ = Some _ |- _ =>
                cbn [typeof Cop.sem_cast Cop.classify_cast tint tptr tvoid] in Hc0; inv Hc0 end;
              match goal with Hbv : Cop.bool_val _ _ _ = Some true, Hsb : Cop.sem_binary_operation _ One Vnullptr _ _ _ _ = Some _ |- _ =>
                cbn [typeof] in Hsb, Hbv; pose proof (OpSurfaceCollision.nullptr_ne_null_false ge _ _ _ true Hsb Hbv); discriminate end end];
            match goal with Hi2 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop One _ _ _) _ _) _ _ _ Out_normal |- _ =>
              inv Hi2; destruct b;
              [ exfalso; cnv_eexpr;
                repeat (rewrite PTree.gso in * by cnv_id_neq); rewrite PTree.gss in *;
                match goal with E : Some Vnullptr = Some _ |- _ => inv E end;
                match goal with Hc0 : Cop.sem_cast (Vint (Int.repr 0)) _ (tptr tvoid) _ = Some _ |- _ =>
                  cbn [typeof Cop.sem_cast Cop.classify_cast tint tptr tvoid] in Hc0; inv Hc0 end;
                match goal with Hbv : Cop.bool_val _ _ _ = Some true, Hsb : Cop.sem_binary_operation _ One Vnullptr _ _ _ _ = Some _ |- _ =>
                  cbn [typeof] in Hsb, Hbv; pose proof (OpSurfaceCollision.nullptr_ne_null_false ge _ _ _ true Hsb Hbv); discriminate end
              | match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'6 _) _ _ _ Out_normal |- _ => inv Hs end;
                cnv_eexpr;
                match goal with Hi3 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'6 _) _ Sskip) _ _ _ _ |- _ =>
                  inv Hi3; cnv_eexpr; rewrite PTree.gss in *;
                  match goal with E : Some _ = Some _ |- _ => inv E end;
                  match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ =>
                    pose proof (OpSurfaceCollision.bool_val_of_bool_tint false _ _ Hb) as -> end;
                  match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end end ] end end
        | match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; congruence end ] end end] end.
  assert (Htail : forall m_i le_i,
    le_i ! SC._floor = Some Vnullptr ->
    le_i ! SC._dynamicFloor = Some Vnullptr ->
    le_i ! SC._pfloor = Some (Vptr b_pf Ptrofs.zero) ->
    Mem.loadv Mfloat32 m_i (Vptr bH Ptrofs.zero) = Some (Vsingle (OpSurfaceCollision.f32_z (-11000))) ->
    Mem.loadv Mfloat32 m_i (Vptr bD Ptrofs.zero) = Some (Vsingle (OpSurfaceCollision.f32_z (-11000))) ->
    forall s_rem tr_r le_r m_r out_r,
    s_rem =
      (Ssequence
        (Sifthenelse (Ebinop Oeq (Etempvar SC._floor (tptr (Tstruct SC._Surface noattr))) (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
          (Ssequence (Sset SC._t'12 (Evar SC._gNumFindFloorMisses tint))
            (Sassign (Evar SC._gNumFindFloorMisses tint) (Ebinop Oadd (Etempvar SC._t'12 tint) (Econst_int (Int.repr 1) tint) tint)))
          Sskip)
        (Ssequence
          (Ssequence (Sset SC._t'9 (Evar SC._dynamicHeight tfloat))
            (Ssequence (Sset SC._t'10 (Evar SC._height tfloat))
              (Sifthenelse (Ebinop Ogt (Etempvar SC._t'9 tfloat) (Etempvar SC._t'10 tfloat) tint)
                (Ssequence (Sset SC._floor (Etempvar SC._dynamicFloor (tptr (Tstruct SC._Surface noattr))))
                  (Ssequence (Sset SC._t'11 (Evar SC._dynamicHeight tfloat))
                    (Sassign (Evar SC._height tfloat) (Etempvar SC._t'11 tfloat))))
                Sskip)))
          (Ssequence
            (Sassign (Ederef (Etempvar SC._pfloor (tptr (tptr (Tstruct SC._Surface noattr)))) (tptr (Tstruct SC._Surface noattr)))
              (Etempvar SC._floor (tptr (Tstruct SC._Surface noattr))))
            (Ssequence
              (Ssequence (Sset SC._t'8 (Efield (Evar SC._gNumCalls (Tstruct SC._NumTimesCalled noattr)) SC._floor tshort))
                (Sassign (Efield (Evar SC._gNumCalls (Tstruct SC._NumTimesCalled noattr)) SC._floor tshort)
                  (Ebinop Oadd (Etempvar SC._t'8 tshort) (Econst_int (Int.repr 1) tint) tint)))
              (Ssequence (Sset SC._t'7 (Evar SC._height tfloat))
                (Sreturn (Some (Etempvar SC._t'7 tfloat)))))))) ->
    exec_stmt function_entry2 ge
      (PTree.set SC._dynamicHeight (bD, tfloat) (PTree.set SC._height (bH, tfloat) empty_env))
      le_i m_i s_rem tr_r le_r m_r out_r ->
    outcome_result_value out_r (fn_return SC.f_find_floor) v_ff m_r ->
    Mem.free_list m_r (blocks_of_env ge (PTree.set SC._dynamicHeight (bD, tfloat) (PTree.set SC._height (bH, tfloat) empty_env))) = Some m_ff' ->
    v_ff = Vsingle (OpSurfaceCollision.f32_z (-11000)) /\
    Mem.load Mptr m_ff' b_pf 0 = Some Vnullptr).
  { intros m_i le_i Hfl_i Hdf_i Hpf_i HlH_i HlD_i s_rem tr_r le_r m_r out_r -> Hx_r Horv Hfr_r.
    (* Miss counter *)
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Ebinop Oeq _ _ _) _ Sskip) _) _ _ _ _ |- _ =>
      inv Hsq; [| exfalso; match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ =>
        inv Hi; destruct b;
        [ match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sassign _ _)) _ _ _ _ |- _ =>
            inv Hs; [match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; congruence end
                    | match goal with Hst : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hst; congruence end] end
        | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end ] end] end.
    assert (Hmiss_res : exists le_m m_m t_m,
      le_m ! SC._floor = Some Vnullptr /\ le_m ! SC._dynamicFloor = Some Vnullptr /\ le_m ! SC._pfloor = Some (Vptr b_pf Ptrofs.zero) /\
      Mem.loadv Mfloat32 m_m (Vptr bH Ptrofs.zero) = Some (Vsingle (OpSurfaceCollision.f32_z (-11000))) /\
      Mem.loadv Mfloat32 m_m (Vptr bD Ptrofs.zero) = Some (Vsingle (OpSurfaceCollision.f32_z (-11000))) /\
      exec_stmt function_entry2 ge
        (PTree.set SC._dynamicHeight (bD, tfloat) (PTree.set SC._height (bH, tfloat) empty_env))
        le_m m_m
        (Ssequence
          (Ssequence (Sset SC._t'9 (Evar SC._dynamicHeight tfloat))
            (Ssequence (Sset SC._t'10 (Evar SC._height tfloat))
              (Sifthenelse (Ebinop Ogt (Etempvar SC._t'9 tfloat) (Etempvar SC._t'10 tfloat) tint)
                (Ssequence (Sset SC._floor (Etempvar SC._dynamicFloor (tptr (Tstruct SC._Surface noattr))))
                  (Ssequence (Sset SC._t'11 (Evar SC._dynamicHeight tfloat))
                    (Sassign (Evar SC._height tfloat) (Etempvar SC._t'11 tfloat))))
                Sskip)))
          (Ssequence
            (Sassign (Ederef (Etempvar SC._pfloor (tptr (tptr (Tstruct SC._Surface noattr)))) (tptr (Tstruct SC._Surface noattr)))
              (Etempvar SC._floor (tptr (Tstruct SC._Surface noattr))))
            (Ssequence
              (Ssequence (Sset SC._t'8 (Efield (Evar SC._gNumCalls (Tstruct SC._NumTimesCalled noattr)) SC._floor tshort))
                (Sassign (Efield (Evar SC._gNumCalls (Tstruct SC._NumTimesCalled noattr)) SC._floor tshort)
                  (Ebinop Oadd (Etempvar SC._t'8 tshort) (Econst_int (Int.repr 1) tint) tint)))
              (Ssequence (Sset SC._t'7 (Evar SC._height tfloat))
                (Sreturn (Some (Etempvar SC._t'7 tfloat))))))) t_m le_r m_r out_r).
    { match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oeq _ _ _) _ Sskip) _ _ _ Out_normal |- _ =>
        inv Hi; destruct b;
        [ match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'12 _) (Sassign _ _)) _ _ _ Out_normal |- _ =>
            inv Hs; [| match goal with Hst : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hst; congruence end];
            match goal with Hst : exec_stmt _ _ _ _ _ (Sset SC._t'12 _) _ _ _ Out_normal |- _ => inv Hst end;
            match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar SC._gNumFindFloorMisses _) _) _ _ _ Out_normal |- _ =>
              inv Ha; match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._gNumFindFloorMisses _) _ _ _ |- _ =>
                inv Hl; [repeat (rewrite PTree.gso in * by cnv_id_neq); rewrite PTree.gempty in *; discriminate |];
                match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
                  inv Has; cnv_kill_am;
                  match goal with E : By_value _ = By_value _ |- _ => inv E end;
                  match goal with Hsm : Mem.storev _ ?m_pre (Vptr ?b_ms Ptrofs.zero) _ = Some ?m_m,
                                  Hsy : Genv.find_symbol _ SC._gNumFindFloorMisses = Some ?b_ms |- _ =>
                    cbn [Mem.storev] in Hsm;
                    assert (Hu_m : Mem.unchanged_on (fun b _ => b = bH \/ b = bD) m_pre m_m)
                      by (eapply Mem.store_unchanged_on; [exact Hsm | intros _ _ [-> | ->]; [exact (HnvH (Hgv_ff _ _ Hsy)) | exact (HnvD (Hgv_ff _ _ Hsy))]]);
                    match goal with Hrem : exec_stmt _ _ _ ?lem m_m (Ssequence (Ssequence (Sset SC._t'9 _) _) _) ?tm le_r m_r out_r |- _ =>
                      exists lem, m_m, tm; repeat split;
                      try (rewrite PTree.gso by cnv_id_neq; assumption);
                      [ eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu_m | intros; left; reflexivity | exact HlH_i]
                      | eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu_m | intros; right; reflexivity | exact HlD_i]
                      | exact Hrem ] end end end end end end
        | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ Out_normal |- _ => inv Hsk end;
          match goal with Hrem : exec_stmt _ _ _ ?lem ?mm (Ssequence (Ssequence (Sset SC._t'9 _) _) _) ?tm le_r m_r out_r |- _ =>
            exists lem, mm, tm; repeat split; assumption end ] end. }
    destruct Hmiss_res as (le_m & m_m & t_m & Hfl_m & Hdf_m & Hpf_m & HlH_m & HlD_m & Hx_m).
    (* Merge `if (dynamicHeight > height)` via `OpFindFloorCeilFull.exec_height_merge`! *)
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SC._t'9 _) _) _) _ _ _ _ |- _ =>
      inv Hsq; [| exfalso; match goal with Hm : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'9 _) _) _ _ _ _ |- _ =>
        destruct (OpFindFloorCeilFull.exec_height_merge _ bH bD _ _ Ogt SC._t'9 SC._t'10 SC._t'11 SC._floor SC._dynamicFloor
                    (OpSurfaceCollision.f32_z (-11000)) (OpSurfaceCollision.f32_z (-11000)) Vnullptr Vnullptr _ _ _ _ HneHD
                    ltac:(cnv_id_neq) ltac:(cnv_id_neq) ltac:(cnv_id_neq) ltac:(cnv_id_neq) ltac:(cnv_id_neq)
                    Hfl_m Hdf_m HlH_m HlD_m Hm) as (_ & Ho & _); congruence end] end.
    match goal with Hm : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'9 _) _) _ _ _ Out_normal |- _ =>
      destruct (OpFindFloorCeilFull.exec_height_merge _ bH bD _ _ Ogt SC._t'9 SC._t'10 SC._t'11 SC._floor SC._dynamicFloor
                  (OpSurfaceCollision.f32_z (-11000)) (OpSurfaceCollision.f32_z (-11000)) Vnullptr Vnullptr _ _ _ _ HneHD
                  ltac:(cnv_id_neq) ltac:(cnv_id_neq) ltac:(cnv_id_neq) ltac:(cnv_id_neq) ltac:(cnv_id_neq)
                  Hfl_m Hdf_m HlH_m HlD_m Hm) as (-> & _ & _ & Hmrg & Hkeep); clear Hm end.
    destruct Hmrg as [[HlH4 Hfl4] | [HlH4 Hfl4]];
    (assert (Hpf4 : _ ! SC._pfloor = Some (Vptr b_pf Ptrofs.zero)) by (rewrite Hkeep by cnv_id_neq; exact Hpf_m);
     (* *pfloor = floor (= Vnullptr!) *)
     match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sassign (Ederef _ _) _) _) _ _ _ _ |- _ =>
       inv Hsq; [| exfalso; match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; congruence end] end;
     match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef _ _) _) _ _ _ Out_normal |- _ => inv Ha end;
     match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end;
     cnv_eexpr;
     rewrite Hpf4, Hfl4 in *;
     match goal with E : Some (Vptr b_pf Ptrofs.zero) = Some (Vptr _ _) |- _ => injection E as <- <-; clear E end;
     match goal with E : Some Vnullptr = Some _ |- _ => injection E as <-; clear E end;
     match goal with Hcs : Cop.sem_cast Vnullptr _ _ _ = Some ?v_c |- _ =>
       cbn [typeof] in Hcs; apply OpSurfaceCollision.cast_ptr_same in Hcs; subst v_c end;
     match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
       inv Has; cnv_kill_am;
       cbn [access_mode] in *; match goal with E : By_value _ = By_value _ |- _ => inv E end;
       match goal with Hst : Mem.storev Mint32 ?m_pre (Vptr b_pf Ptrofs.zero) Vnullptr = Some ?m_post |- _ =>
         cbn [Mem.storev] in Hst; rewrite Ptrofs.unsigned_zero in Hst;
         pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Lpf_post;
         assert (HlH5 : Mem.loadv Mfloat32 m_post (Vptr bH Ptrofs.zero) = Some (Vsingle (OpSurfaceCollision.f32_z (-11000))))
           by (cbn [Mem.loadv] in *; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst) by (left; exact HneHpf); exact HlH4) end end;
     (* gNumCalls.floor++ *)
     match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset SC._t'8 _) _) _) _ _ _ _ |- _ =>
       inv Hsq; [| exfalso; match goal with Hnc : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'8 _) _) _ _ _ _ |- _ =>
         eapply OpFindFloorCeilFull.exec_gNumCalls_inc in Hnc; [destruct Hnc as (_ & Ho & _); congruence | repeat (rewrite PTree.gso by cnv_id_neq); reflexivity] end] end;
     match goal with Hnc : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'8 _) _) _ _ _ Out_normal |- _ =>
       eapply OpFindFloorCeilFull.exec_gNumCalls_inc in Hnc;
       [destruct Hnc as (-> & _ & b_nc & Hsnc & Hunc_nc) | repeat (rewrite PTree.gso by cnv_id_neq); reflexivity] end;
     assert (Hne_nc_H : b_nc <> bH) by (intros ->; exact (HnvH (Hgv_ff _ _ Hsnc)));
     assert (Hne_nc_pf : b_nc <> b_pf) by (intros ->; exact (Hpf_not_sym _ Hsnc));
     assert (HlH6 : Mem.loadv Mfloat32 _ (Vptr bH Ptrofs.zero) = Some (Vsingle (OpSurfaceCollision.f32_z (-11000))))
       by (eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hunc_nc | intros; exact (not_eq_sym Hne_nc_H) | exact HlH5]);
     assert (Lpf6 : Mem.load Mptr _ b_pf 0 = Some Vnullptr)
       by (eapply Mem.load_unchanged_on; [exact Hunc_nc | intros; exact (not_eq_sym Hne_nc_pf) | exact Lpf_post]);
     (* return height + free_list *)
     match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'7 _) (Sreturn _)) _ _ _ _ |- _ =>
       inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
     match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'7 _) _ _ _ Out_normal |- _ => inv Hs end;
     match goal with He : eval_expr _ _ _ _ (Evar SC._height tfloat) _ |- _ =>
       inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._height tfloat) _ _ _ |- _ =>
         inv Hl; [rewrite PTree.gso in * by cnv_id_neq; rewrite PTree.gss in *; match goal with E : Some (bH, _) = Some _ |- _ => injection E as <-; clear E end
                 | rewrite PTree.gso in * by cnv_id_neq; rewrite PTree.gss in *; discriminate] end;
       match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
         inv Hd; cnv_kill_am;
         cbn [access_mode] in *; match goal with E : By_value _ = By_value _ |- _ => inv E end end end;
     rewrite HlH6 in *; match goal with E : Some _ = Some _ |- _ => inv E end;
     match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end;
     cnv_eexpr;
     rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => inv E end;
     cbn [outcome_result_value fn_return SC.f_find_floor Cop.sem_cast Cop.classify_cast tfloat] in Horv;
     destruct Horv as [_ Hret]; inv Hret;
     split; [reflexivity |];
     assert (Hu_fr : Mem.unchanged_on (fun b _ => b = b_pf) m_r m_ff');
     [ eapply free_list_unchanged_block; [| exact Hfr_r];
       intros b0 lo hi Hin; unfold blocks_of_env in Hin;
       apply list_in_map_inv in Hin as [[id [b1 ty1]] [Heq Hin_e]]; inv Heq;
       apply PTree.elements_complete in Hin_e;
       repeat (rewrite PTree.gsspec in Hin_e; destruct (peq _ _); [inv Hin_e; first [exact HneDpf | exact HneHpf] |]);
       rewrite PTree.gempty in Hin_e; discriminate Hin_e
     | eapply Mem.load_unchanged_on; [exact Hu_fr | intros; reflexivity | exact Lpf6] ]). }
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'13 _) (Sifthenelse (Eunop Onotbool _ _) _ _)) _ _ _ Out_normal |- _ =>
    inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end];
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'13 _) _ _ _ Out_normal |- _ => inv Hs end;
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Eunop Onotbool _ _) _ _) _ _ _ Out_normal |- _ =>
      inv Hi; destruct b;
      [ match goal with Hc : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Ebinop One _ _ _) _ _) _) _ _ _ Out_normal |- _ =>
          inv Hc; [| exfalso; match goal with Hi2 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop One _ _ _) _ _) _ _ _ _ |- _ =>
            inv Hi2; destruct b; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end];
            cnv_eexpr;
            repeat (rewrite PTree.gso in * by cnv_id_neq); rewrite PTree.gss in *;
            match goal with E : Some Vnullptr = Some _ |- _ => inv E end;
            match goal with Hc0 : Cop.sem_cast (Vint (Int.repr 0)) _ (tptr tvoid) _ = Some _ |- _ =>
              cbn [typeof Cop.sem_cast Cop.classify_cast tint tptr tvoid] in Hc0; inv Hc0 end;
            match goal with Hbv : Cop.bool_val _ _ _ = Some true, Hsb : Cop.sem_binary_operation _ One Vnullptr _ _ _ _ = Some _ |- _ =>
              cbn [typeof] in Hsb, Hbv; pose proof (OpSurfaceCollision.nullptr_ne_null_false ge _ _ _ true Hsb Hbv); discriminate end end];
          match goal with Hi2 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop One _ _ _) _ _) _ _ _ Out_normal |- _ =>
            inv Hi2; destruct b;
            [ exfalso; cnv_eexpr;
              repeat (rewrite PTree.gso in * by cnv_id_neq); rewrite PTree.gss in *;
              match goal with E : Some Vnullptr = Some _ |- _ => inv E end;
              match goal with Hc0 : Cop.sem_cast (Vint (Int.repr 0)) _ (tptr tvoid) _ = Some _ |- _ =>
                cbn [typeof Cop.sem_cast Cop.classify_cast tint tptr tvoid] in Hc0; inv Hc0 end;
              match goal with Hbv : Cop.bool_val _ _ _ = Some true, Hsb : Cop.sem_binary_operation _ One Vnullptr _ _ _ _ = Some _ |- _ =>
                cbn [typeof] in Hsb, Hbv; pose proof (OpSurfaceCollision.nullptr_ne_null_false ge _ _ _ true Hsb Hbv); discriminate end
            | match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._t'6 _) _ _ _ Out_normal |- _ => inv Hs end;
              cnv_eexpr;
              match goal with Hi3 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar SC._t'6 _) _ Sskip) _ _ _ Out_normal |- _ =>
                inv Hi3; cnv_eexpr; rewrite PTree.gss in *;
                match goal with E : Some _ = Some _ |- _ => inv E end;
                match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ =>
                  pose proof (OpSurfaceCollision.bool_val_of_bool_tint false _ _ Hb) as -> end;
                match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end ] end end;
        match type of HlH0 with Mem.loadv Mfloat32 ?mf _ = _ =>
          assert (Hu_intg : Mem.unchanged_on (fun b _ => b = bH \/ b = bD \/ b = b_pf) mf mf) by apply Mem.unchanged_on_refl end
      | match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar SC._gFindFloorIncludeSurfaceIntangible _) _) _ _ _ Out_normal |- _ =>
          inv Ha; match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._gFindFloorIncludeSurfaceIntangible _) _ _ _ |- _ =>
            inv Hl; [repeat (rewrite PTree.gso in * by cnv_id_neq); rewrite PTree.gempty in *; discriminate |];
            match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
              inv Has; cnv_kill_am;
              cbn [access_mode] in *; match goal with E : By_value _ = By_value _ |- _ => inv E end;
              match goal with Hs : Mem.storev _ ?mf _ _ = Some ?m_i |- _ =>
                cbn [Mem.storev] in Hs;
                assert (Hu_intg : Mem.unchanged_on (fun b _ => b = bH \/ b = bD \/ b = b_pf) mf m_i)
                  by (eapply Mem.store_unchanged_on; [exact Hs | intros _ _ [-> | [-> | ->]];
                      [exact (HnvH (Hgv_ff _ _ ltac:(eassumption))) | exact (HnvD (Hgv_ff _ _ ltac:(eassumption))) | exact (Hpf_not_sym _ ltac:(eassumption))]]) end end end end ] end end.
  (* Both branches of `if (!gFindFloorIncludeSurfaceIntangible)` yield `Hu_intg` and `SC._floor = Some Vnullptr`, `SC._dynamicFloor = Some Vnullptr`! *)
  - match goal with Hrem : exec_stmt _ _ _ ?lei ?mi (Ssequence (Sifthenelse (Ebinop Oeq _ _ _) _ Sskip) _) _ _ _ _ |- _ =>
      eapply Htail with (m_i := mi) (le_i := lei);
      [ repeat (rewrite PTree.gso by cnv_id_neq); rewrite PTree.gss; reflexivity
      | repeat (rewrite PTree.gso by cnv_id_neq); rewrite PTree.gss; reflexivity
      | repeat (rewrite PTree.gso by cnv_id_neq); rewrite PTree.gss; reflexivity
      | eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu_intg | intros; left; reflexivity | exact HlH0]
      | eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu_intg | intros; right; left; reflexivity | exact HlD0]
      | reflexivity
      | exact Hrem
      | eassumption
      | eassumption ] end.
  - match goal with Hrem : exec_stmt _ _ _ ?lei ?mi (Ssequence (Sifthenelse (Ebinop Oeq _ _ _) _ Sskip) _) _ _ _ _ |- _ =>
      eapply Htail with (m_i := mi) (le_i := lei);
      [ repeat (rewrite PTree.gso by cnv_id_neq); rewrite PTree.gss; reflexivity
      | repeat (rewrite PTree.gso by cnv_id_neq); rewrite PTree.gss; reflexivity
      | repeat (rewrite PTree.gso by cnv_id_neq); rewrite PTree.gss; reflexivity
      | eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu_intg | intros; left; reflexivity | exact HlH0]
      | eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hu_intg | intros; right; left; reflexivity | exact HlD0]
      | reflexivity
      | exact Hrem
      | eassumption
      | eassumption ] end.
Qed.


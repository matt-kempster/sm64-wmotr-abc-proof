(* Concrete fixed-point air-quarter-step helper for OutdoorsBay witness #2 *)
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

Lemma exec_air_qstep_body_null_floor_fixed :
  forall lp e le m_w bm bnp bfl py0 t le' m_end out,
    JRBLinkCore.jrb_linked_core lp ->
    e ! MS._nextPos = Some (bnp, tarray tfloat 3) ->
    e ! MS._floor = Some (bfl, tptr (Tstruct MS._Surface noattr)) ->
    bnp <> bm -> bfl <> bm ->
    le ! MS._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mptr m_w bfl 0 = Some Vnullptr ->
    Mem.load Mfloat32 m_w bnp 4 = Some (Vsingle py0) ->
    Mem.load Mfloat32 m_w bm 112 = Some (Vsingle py0) ->
    exec_stmt function_entry2 (globalenv lp) e le m_w AQB.air_qstep_after_wall_null t le' m_end out ->
    t = E0 /\
    Mem.unchanged_on (fun b o => b <> bm \/ o < 64 \/ 68 <= o) m_w m_end /\
    Mem.load Mfloat32 m_end bm 64 = Some (Vsingle py0).
Proof.
  intros lp e le m_w bm bnp bfl py0 t le' m_end out Hcore He_np He_fl Hnp_bm Hfl_bm Hlem Lfl0 Lnp1 Lfh Hexec.
  pose proof (OpPerformStepLoops.linked_core_preserves_perform_step_loops lp Hcore) as (_ & Hce & _).
  cbv [AQB.air_qstep_after_wall_null AQB.strip_seq fn_body MS.f_perform_air_quarter_step] in Hexec.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'41 _) (Sifthenelse _ _ Sskip)) _) _ _ _ _ |- _ =>
    inv Hsq end.
  - (* `if (floor == NULL)` fell through (`Out_normal`) -> impossible because `bfl@0 = Vnullptr`! *)
    exfalso.
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'41 _) (Sifthenelse _ _ Sskip)) _ _ _ Out_normal |- _ =>
      inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'41 _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hev : eval_expr _ _ _ _ (Evar MS._floor _) ?vfl |- _ =>
      pose proof (AQB.ocs_eval_local_ptr_load _ _ _ _ MS._floor bfl _ vfl He_fl Hev) as Hld_v;
      rewrite Lfl0 in Hld_v; inv Hld_v end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ Out_normal |- _ =>
      inv Hif; destruct b;
      [ match goal with Hb1 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'43 _) _) (Ssequence _ (Sreturn _))) _ _ _ Out_normal |- _ =>
          inv Hb1; [| congruence];
          match goal with Hb2 : exec_stmt _ _ _ _ _ (Ssequence _ (Sreturn _)) _ _ _ Out_normal |- _ =>
            inv Hb2; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end | congruence] end end
      | cnv_eexpr;
        match goal with Hlk : (PTree.set MS._t'41 _ _) ! MS._t'41 = Some _ |- _ => rewrite PTree.gss in Hlk; inv Hlk end;
        try (match goal with Hcs : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
               cbn [typeof] in Hcs; unfold Cop.sem_cast, Cop.classify_cast in Hcs; cbn in Hcs; change Archi.ptr64 with false in Hcs; cbn in Hcs; inv Hcs end);
        match goal with Hsb : Cop.sem_binary_operation _ Oeq _ _ _ _ _ = Some ?vv, Hb : Cop.bool_val ?vv _ _ = Some false |- _ =>
          cbn [typeof] in Hsb, Hb; unfold Vnullptr, Cop.sem_binary_operation, Cop.sem_cmp, Cop.classify_cmp, Cop.cmp_ptr, Cop.sem_cast, Cop.classify_cast, Val.of_optbool, Val.of_bool in Hsb;
          cbn in Hsb; change Archi.ptr64 with false in Hsb; cbn in Hsb;
          replace (Int.eq Int.zero (Int.repr 0)) with true in Hsb by (vm_compute; reflexivity); cbn in Hsb; inv Hsb;
          unfold Cop.bool_val, Cop.classify_bool in Hb; cbn in Hb;
          replace (Int.eq Int.one Int.zero) with false in Hb by (vm_compute; reflexivity); cbn in Hb; discriminate Hb end ] end.
  - (* `if (floor == NULL)` taken -> Path 1c (`m->pos[1] = nextPos[1]`) or Path 1b (`m->pos[1] = m->floorHeight`) *)
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'41 _) (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ =>
      inv H1; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'41 _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ =>
      inv Hif; destruct b; [| exfalso; match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end] end.
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'43 _) _) _) _ _ _ _ |- _ => inv Hsq end.
    + match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'43 _) _) _ _ _ Out_normal |- _ =>
        inv H1; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'43 _) _ _ _ _ |- _ => inv Hs end.
      match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'44 _) (Sifthenelse _ _ Sskip)) _ _ _ Out_normal |- _ =>
        inv H2; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'44 _) _ _ _ _ |- _ => inv Hs end.
      match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ Out_normal |- _ =>
        inv Hif; destruct b;
        [ exfalso; match goal with Hb1 : exec_stmt _ _ _ _ _ (Ssequence _ (Sreturn _)) _ _ _ Out_normal |- _ =>
            inv Hb1; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end | congruence] end
        | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end ] end.
      OpMarioStep.step_seq_na.
      match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'42 _) (Sassign _ _)) _ _ _ _ |- _ =>
        inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'42 _) _ _ _ _ |- _ => inv Hs end.
      match goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Evar MS._nextPos _) _ _) _) _ |- _ =>
        eapply (AQB.ocs_eval_local_arr_load _ _ _ _ MS._nextPos bnp 1) in He;
          [cbn [Z.mul Pos.mul] in He; rewrite Lnp1 in He; inv He | exact He_np | lia] end.
      match goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
        eapply (AQB.ocs_m_pos_idx_assign_temp _ _ _ _ bm 1 MS._t'42 py0) in Has;
          [destruct Has as (-> & _ & -> & Lpy_s & Hu_s); cbn [Z.mul Z.add] in Lpy_s, Hu_s
          | exact Hce | repeat (rewrite PTree.gso by cnv_id_neq); exact Hlem | apply PTree.gss | lia] end.
      match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
      repeat (rewrite E0_left in * || rewrite E0_right in *); split; [reflexivity | split; assumption].
    + match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'43 _) _) _ _ _ _ |- _ =>
        inv H1; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'43 _) _ _ _ _ |- _ => inv Hs end.
      match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'44 _) (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ =>
        inv H2; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'44 _) _ _ _ _ |- _ => inv Hs end.
      match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ =>
        inv Hif; destruct b; [| exfalso; match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end] end.
      OpMarioStep.step_seq_na.
      match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'45 _) (Sassign _ _)) _ _ _ _ |- _ =>
        inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'45 _) _ _ _ _ |- _ => inv Hs end.
      match goal with Has : exec_stmt _ _ _ (PTree.set MS._t'45 ?vv ?le0) _ (Sassign _ (Etempvar MS._t'45 tfloat)) _ _ _ _,
                      He : eval_expr _ _ ?le0 _ (Efield _ MS._floorHeight _) ?vv |- _ =>
        eapply (AQB.ocs_eval_m_floorHeight _ _ _ _ bm) in He;
          [rewrite Lfh in He; inv He | exact Hce | repeat (rewrite PTree.gso by cnv_id_neq); exact Hlem];
        eapply (AQB.ocs_m_pos_idx_assign_temp _ _ _ _ bm 1 MS._t'45 py0) in Has;
          [destruct Has as (-> & _ & -> & Lpy_s & Hu_s); cbn [Z.mul Z.add] in Lpy_s, Hu_s
          | exact Hce | repeat (rewrite PTree.gso by cnv_id_neq); exact Hlem | apply PTree.gss | lia] end.
      match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
      repeat (rewrite E0_left in * || rewrite E0_right in *); split; [reflexivity | split; assumption].
Qed.

(** Helper: on our concrete Witness `#2` state (empty floor partitions, 1 non-hitting
    wall `WCP.wcp_demo_wall` in cell `(8,8)` at `pos = (100, 0, 100)`, `vel = (0,0,0)`,
    `floorHeight = 0`), EVERY `eval_funcall` of `MS.f_perform_air_quarter_step` leaves
    `bm[60..84)`, `bm[112..116)`, and all non-`bm`, non-SC-counter blocks unchanged! *)
Lemma op_air_qstep_demo_wall_null_floor_fixed :
  forall lp m0 m bm b_ip b_dyn b_stat b_nc b_sn_r b_s_r tq mq vq,
    JRBLinkCore.jrb_linked_core lp ->
    let ge := globalenv lp in
    let px0 := OpSurfaceCollision.f32_z 100 in
    let z0  := OpSurfaceCollision.f32_z 0 in
    Ple (Genv.genv_next ge) (Mem.nextblock m0) ->
    Mem.valid_block m0 bm -> Mem.valid_block m b_ip -> b_ip <> bm ->
    ~ CRC.is_sc_counter_sym ge bm ->
    Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol ge SC._gStaticSurfacePartition = Some b_stat ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
    b_dyn <> bm -> b_stat <> bm ->
    ~ CRC.is_sc_counter_sym ge b_dyn -> ~ CRC.is_sc_counter_sym ge b_stat ->
    Mem.valid_block m0 b_sn_r -> Mem.valid_block m0 b_s_r ->
    b_sn_r <> bm -> b_s_r <> bm ->
    ~ CRC.is_sc_counter_sym ge b_sn_r -> ~ CRC.is_sc_counter_sym ge b_s_r ->
    (forall cz cx, 0 <= cz < 16 -> 0 <= cx < 16 ->
       Mem.loadv Mint32 m0 (Vptr b_dyn (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs cz cx 0))) = Some Vnullptr /\
       Mem.loadv Mint32 m0 (Vptr b_stat (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs cz cx 0))) = Some Vnullptr) ->
    Mem.loadv Mptr m0 (Vptr b_dyn (Ptrofs.repr 3280)) = Some Vnullptr ->
    Mem.loadv Mptr m0 (Vptr b_stat (Ptrofs.repr 3280)) = Some (Vptr b_sn_r Ptrofs.zero) ->
    Mem.loadv Mptr m0 (Vptr b_sn_r (Ptrofs.repr 0)) = Some Vnullptr ->
    Mem.loadv Mptr m0 (Vptr b_sn_r (Ptrofs.repr 4)) = Some (Vptr b_s_r Ptrofs.zero) ->
    WCP.wall_surface_in_mem m0 b_s_r WCP.wcp_demo_wall ->
    Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ CRC.is_sc_counter_sym ge b) m0 m ->
    Mem.load Mfloat32 m bm 60 = Some (Vsingle px0) ->
    Mem.load Mfloat32 m bm 64 = Some (Vsingle z0) ->
    Mem.load Mfloat32 m bm 68 = Some (Vsingle px0) ->
    Mem.load Mfloat32 m bm 72 = Some (Vsingle z0) ->
    Mem.load Mfloat32 m bm 76 = Some (Vsingle z0) ->
    Mem.load Mfloat32 m bm 80 = Some (Vsingle z0) ->
    Mem.load Mfloat32 m bm 112 = Some (Vsingle z0) ->
    Mem.load Mfloat32 m b_ip 0 = Some (Vsingle px0) ->
    Mem.load Mfloat32 m b_ip 4 = Some (Vsingle z0) ->
    Mem.load Mfloat32 m b_ip 8 = Some (Vsingle px0) ->
    eval_funcall function_entry2 ge m (Internal MS.f_perform_air_quarter_step)
      [Vptr bm Ptrofs.zero; Vptr b_ip Ptrofs.zero; Vint Int.zero] tq mq vq ->
    Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ CRC.is_sc_counter_sym ge b) m0 mq /\
    Mem.load Mfloat32 mq bm 60 = Some (Vsingle px0) /\
    Mem.load Mfloat32 mq bm 64 = Some (Vsingle z0) /\
    Mem.load Mfloat32 mq bm 68 = Some (Vsingle px0) /\
    Mem.load Mfloat32 mq bm 72 = Some (Vsingle z0) /\
    Mem.load Mfloat32 mq bm 76 = Some (Vsingle z0) /\
    Mem.load Mfloat32 mq bm 80 = Some (Vsingle z0) /\
    Mem.load Mfloat32 mq bm 112 = Some (Vsingle z0).
Proof.
  intros lp m0 m bm b_ip b_dyn b_stat b_nc b_sn_r b_s_r tq mq vq
    Hcore ge px0 z0 Hnb0 Hvb_bm0 Hvb_ip Hip_bm Hbm_nsc Hsdyn Hsstat Hsnc Hdyn_ne Hstat_ne Hdyn_nsc Hstat_nsc
    Hvb_sn0 Hvb_s0 Hsn_ne Hs_ne Hsn_nsc Hs_nsc Hnull0 Ldyn_w0 Lstat_w0 Lnx0 Lsf0 Hws0
    Hu_m0 Lpx Lpy Lpz Lvx Lvy Lvz Lfh Lip0 Lip1 Lip2 Hfc.
  pose proof (OpPerformStepLoops.linked_core_preserves_perform_step_loops lp Hcore) as (_ & Hce & _).
  destruct CRC.ocs_ident_eq as (Hid_rwr & Hid_ff & Hid_vfc & Hid_fwl & Hid_vc & _ & _).
  destruct (CRC.ocs_core_resolves lp Hcore) as ((b_rwr & Hsym_rwr & Hfd_rwr) & (b_vc & Hsym_vc & Hfd_vc) & _).
  destruct (JRBLinkCore.jrb_core_resolves_find_floor lp Hcore) as (b_ff & Hsym_ff & Hfd_ff).
  destruct (JRBLinkCore.jrb_core_resolves_vec3f_find_ceil lp Hcore) as (b_vfc & Hsym_vfc & Hfd_vfc).
  destruct (JRBLinkCore.jrb_core_resolves_find_water_level lp Hcore) as (b_fwl & Hsym_fwl & Hfd_fwl).
  rewrite Genv.find_funct_find_funct_ptr in Hfd_ff, Hfd_vfc, Hfd_fwl.
  fold ge in Hsym_rwr, Hfd_rwr, Hsym_vc, Hfd_vc, Hsym_ff, Hfd_ff, Hsym_vfc, Hfd_vfc, Hsym_fwl, Hfd_fwl.
  assert (Hnb_m : Ple (Genv.genv_next ge) (Mem.nextblock m))
    by (eapply Ple_trans; [exact Hnb0 | exact (Mem.unchanged_on_nextblock _ _ _ Hu_m0)]).
  assert (Hvb_bm : Mem.valid_block m bm)
    by (unfold Mem.valid_block in *; eapply Plt_Ple_trans; [exact Hvb_bm0 | exact (Mem.unchanged_on_nextblock _ _ _ Hu_m0)]).
  assert (Hvb_nc0 : Mem.valid_block m0 b_nc)
    by (unfold Mem.valid_block; eapply Plt_Ple_trans; [eapply Genv.genv_symb_range; exact Hsnc | exact Hnb0]).
  assert (Hvb_nc : Mem.valid_block m b_nc)
    by (unfold Mem.valid_block in *; eapply Plt_Ple_trans; [exact Hvb_nc0 | exact (Mem.unchanged_on_nextblock _ _ _ Hu_m0)]).
  assert (Hvb_dyn0 : Mem.valid_block m0 b_dyn)
    by (unfold Mem.valid_block; eapply Plt_Ple_trans; [eapply Genv.genv_symb_range; exact Hsdyn | exact Hnb0]).
  assert (Hvb_stat0 : Mem.valid_block m0 b_stat)
    by (unfold Mem.valid_block; eapply Plt_Ple_trans; [eapply Genv.genv_symb_range; exact Hsstat | exact Hnb0]).
  inv Hfc; match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [fn_params fn_temps MS.f_perform_air_quarter_step create_undef_temps bind_parameter_temps] in Hb; inv Hb end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [fn_vars MS.f_perform_air_quarter_step] in Ha; inv Ha;
    match goal with Ha2 : alloc_variables _ _ _ _ _ _ |- _ => inv Ha2;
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
    assert (Hvb_fl3 : Mem.valid_block m3 b_fl) by (eapply Mem.valid_new_block; exact Ha3);
    pose proof (Mem.unchanged_on_trans _ _ _ _
                  (Mem.alloc_unchanged_on (fun _ _ => True) _ _ _ _ _ Ha1)
                  (Mem.unchanged_on_trans _ _ _ _
                     (Mem.alloc_unchanged_on (fun _ _ => True) _ _ _ _ _ Ha2)
                     (Mem.alloc_unchanged_on (fun _ _ => True) _ _ _ _ _ Ha3))) as Hu_al;
    rename b_np into bnp; rename b_cl into bcl; rename b_fl into bfl; rename m3 into m_al end.
  assert (Hfl_bm : bfl <> bm) by (intros ->; exact (Hfr_fl Hvb_bm)).
  assert (Hnp_bm : bnp <> bm) by (intros ->; exact (Hfr_np Hvb_bm)).
  assert (Hnp_ip : bnp <> b_ip) by (intros ->; exact (Hfr_np Hvb_ip)).
  assert (Hnp_nc : b_nc <> bnp) by (intros ->; exact (Hfr_np Hvb_nc)).
  assert (Hfl_np : bfl <> bnp).
  { lazymatch goal with Ha1 : Mem.alloc m _ _ = (_, bnp), Ha2 : Mem.alloc _ _ _ = (_, bcl), Ha3 : Mem.alloc _ _ _ = (_, bfl) |- _ =>
      intros ->; eapply Mem.fresh_block_alloc; [exact Ha3 | eapply Mem.valid_block_alloc; [exact Ha2 | eapply Mem.valid_new_block; exact Ha1]] end. }
  assert (Hcl_np : bcl <> bnp).
  { lazymatch goal with Ha1 : Mem.alloc m _ _ = (_, bnp), Ha2 : Mem.alloc _ _ _ = (_, bcl) |- _ =>
      intros ->; eapply Mem.fresh_block_alloc; [exact Ha2 | eapply Mem.valid_new_block; exact Ha1] end. }
  assert (Hfl_cl : bfl <> bcl).
  { lazymatch goal with Ha2 : Mem.alloc _ _ _ = (_, bcl), Ha3 : Mem.alloc _ _ _ = (_, bfl) |- _ =>
      intros ->; eapply Mem.fresh_block_alloc; [exact Ha3 | eapply Mem.valid_new_block; exact Ha2] end. }
  assert (Hfr_fl0 : ~ Mem.valid_block m0 bfl)
    by (intros Hv; apply Hfr_fl; unfold Mem.valid_block in *; eapply Plt_Ple_trans; [exact Hv | exact (Mem.unchanged_on_nextblock _ _ _ Hu_m0)]).
  assert (Hnp_gl : forall id, Genv.find_symbol ge id = Some bnp ->
            id <> SC._gNumCalls /\ id <> SC._gNumFindFloorMisses /\ id <> SC._gFindFloorIncludeSurfaceIntangible)
    by (intros id Hs; exfalso; apply Hfr_np; unfold Mem.valid_block; eapply Plt_Ple_trans; [eapply Genv.genv_symb_range; exact Hs | exact Hnb_m]).
  assert (Hfl_gl : forall id, Genv.find_symbol ge id = Some bfl -> id <> SC._gNumCalls)
    by (intros id Hs _; apply Hfr_fl; unfold Mem.valid_block; eapply Plt_Ple_trans; [eapply Genv.genv_symb_range; exact Hs | exact Hnb_m]).
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body MS.f_perform_air_quarter_step) _ _ _ _ |- _ =>
    cbn [fn_body MS.f_perform_air_quarter_step] in Hx end.
  (* 1. vec3f_copy(nextPos, intendedPos) *)
  OpMarioStep.step_seq_na.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with He : eval_expr _ _ _ _ (Evar MS._vec3f_copy _) _ |- _ => rewrite Hid_vc in He end.
  AQB.aqb_resolve_call MU._vec3f_copy Hsym_vc Hfd_vc.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  cnv_eval_nextpos.
  match goal with He : eval_expr _ _ _ _ (Etempvar MS._intendedPos _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He; repeat (rewrite PTree.gso in He by cnv_id_neq); rewrite PTree.gss in He; inv He end.
  cnv_clean_cast.
  assert (Lip0' : Mem.load Mfloat32 m_al b_ip 0 = Some (Vsingle px0)) by (eapply Mem.load_unchanged_on; [exact Hu_al | intros; exact I | exact Lip0]).
  assert (Lip1' : Mem.load Mfloat32 m_al b_ip 4 = Some (Vsingle z0)) by (eapply Mem.load_unchanged_on; [exact Hu_al | intros; exact I | exact Lip1]).
  assert (Lip2' : Mem.load Mfloat32 m_al b_ip 8 = Some (Vsingle px0)) by (eapply Mem.load_unchanged_on; [exact Hu_al | intros; exact I | exact Lip2]).
  lazymatch goal with Hfc_c : eval_funcall _ _ _ (Internal MU.f_vec3f_copy) _ _ ?mc _ |- _ =>
    destruct (CSH.op_vec3f_copy_exact _ _ bnp 0 b_ip 0 px0 z0 px0 _ _ _ Hnp_ip Hvb_np3 ltac:(lia) ltac:(lia) Lip0' Lip1' Lip2' Hfc_c)
      as (-> & Hu_vc & Lnp0_1 & Lnp1_1 & Lnp2_1); cbn [Z.add] in Lnp0_1, Lnp1_1, Lnp2_1; rename mc into m_vc end.
  assert (Hu_m_vc : Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m_vc).
  { eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_al | intros; exact I] |].
    eapply Mem.unchanged_on_implies; [exact Hu_vc | intros b o Hvb Hvb_al; split; [exact Hvb_al | intros ->; exact (Hfr_np Hvb)]]. }
  assert (Hu_m0_vc : Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ CRC.is_sc_counter_sym ge b) m0 m_vc).
  { eapply Mem.unchanged_on_trans; [exact Hu_m0 | eapply Mem.unchanged_on_implies; [exact Hu_m_vc | intros b _ (Hv0 & _) _; unfold Mem.valid_block in *; eapply Plt_Ple_trans; [exact Hv0 | exact (Mem.unchanged_on_nextblock _ _ _ Hu_m0)]]]. }
  assert (Hvb_fl_vc : Mem.valid_block m_vc bfl)
    by (eapply Mem.valid_block_unchanged_on; [exact Hu_vc | exact Hvb_fl3]).
  (* 2. upper rwr: misses `wcp_demo_wall` -> `bnp` unchanged! *)
  OpMarioStep.step_seq_na.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MS._t'1) _ _) (Sset MS._upperWall _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'1) _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with He : eval_expr _ _ _ _ (Evar MS._resolve_and_return_wall_collisions _) _ |- _ => rewrite Hid_rwr in He end.
  AQB.aqb_resolve_call M._resolve_and_return_wall_collisions Hsym_rwr Hfd_rwr.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  cnv_eval_nextpos; cnv_eexpr; cnv_clean_cast.
  assert (H100_s16 : OpSurfaceCollision.f32_to_s16_Z px0 = Some 100) by (unfold px0; vm_compute; reflexivity).
  assert (Ho12 : Ptrofs.unsigned Ptrofs.zero + 12 <= Ptrofs.modulus) by (rewrite Ptrofs.unsigned_zero; change Ptrofs.modulus with 4294967296; lia).
  assert (Hprep_rwr : forall m_x,
    Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ CRC.is_sc_counter_sym ge b) m0 m_x ->
    Mem.valid_block m_x b_dyn /\ Mem.valid_block m_x b_stat /\ Mem.valid_block m_x b_nc /\
    Mem.loadv Mptr m_x (Vptr b_dyn (Ptrofs.repr (384 * ((100 + 8192) / 1024) + 24 * ((100 + 8192) / 1024) + 16))) = Some Vnullptr /\
    Mem.loadv Mptr m_x (Vptr b_stat (Ptrofs.repr (384 * ((100 + 8192) / 1024) + 24 * ((100 + 8192) / 1024) + 16))) = Some (Vptr b_sn_r Ptrofs.zero) /\
    Mem.valid_block m_x b_sn_r /\ Mem.valid_block m_x b_s_r /\
    Mem.loadv Mptr m_x (Vptr b_sn_r (Ptrofs.repr 0)) = Some Vnullptr /\
    Mem.loadv Mptr m_x (Vptr b_sn_r (Ptrofs.repr 4)) = Some (Vptr b_s_r Ptrofs.zero) /\
    WCP.wall_surface_in_mem m_x b_s_r WCP.wcp_demo_wall).
  { intros m_x Hux.
    assert (Hnb_x : Ple (Mem.nextblock m0) (Mem.nextblock m_x)) by exact (Mem.unchanged_on_nextblock _ _ _ Hux).
    repeat (match goal with |- _ /\ _ => split end).
    - unfold Mem.valid_block in *; eapply Plt_Ple_trans; [exact Hvb_dyn0 | exact Hnb_x].
    - unfold Mem.valid_block in *; eapply Plt_Ple_trans; [exact Hvb_stat0 | exact Hnb_x].
    - unfold Mem.valid_block in *; eapply Plt_Ple_trans; [exact Hvb_nc0 | exact Hnb_x].
    - change (384 * ((100 + 8192) / 1024) + 24 * ((100 + 8192) / 1024) + 16) with 3280.
      eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hux | intros; repeat split; assumption | exact Ldyn_w0].
    - change (384 * ((100 + 8192) / 1024) + 24 * ((100 + 8192) / 1024) + 16) with 3280.
      eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hux | intros; repeat split; assumption | exact Lstat_w0].
    - unfold Mem.valid_block in *; eapply Plt_Ple_trans; [exact Hvb_sn0 | exact Hnb_x].
    - unfold Mem.valid_block in *; eapply Plt_Ple_trans; [exact Hvb_s0 | exact Hnb_x].
    - eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hux | intros; repeat split; assumption | exact Lnx0].
    - eapply OpFindFloorCeilFull.unchanged_on_loadv; [exact Hux | intros; repeat split; assumption | exact Lsf0].
    - eapply wall_surface_in_mem_unch; [exact Hux | intros; repeat split; assumption | exact Hws0]. }
  destruct (Hprep_rwr m_vc Hu_m0_vc) as (Hvd1 & Hvs1 & Hvnc1 & Ldw1 & Lsw1 & Hvsn1 & Hvsr1 & Lnx1 & Lsf1 & Hws1).
  assert (Hmiss_u :
    let rad_eff := if Float32.cmp Cgt (Float32.of_bits (Int.repr 1112014848)) WCP.WCP_F32_200 then WCP.WCP_F32_200 else Float32.of_bits (Int.repr 1112014848) in
    let off := WCP.f32_wall_offset BinarySingleNaN.mode_NE
                 (WCP.ws_nx WCP.wcp_demo_wall) (WCP.ws_ny WCP.wcp_demo_wall)
                 (WCP.ws_nz WCP.wcp_demo_wall) (WCP.ws_oo WCP.wcp_demo_wall)
                 px0 (Float32.add z0 (Float32.of_bits (Int.repr 1125515264))) px0 in
    Float32.cmp Cgt off rad_eff = true) by (unfold px0, z0; vm_compute; reflexivity).
  lazymatch goal with Hfc_u : eval_funcall _ _ m_vc (Internal M.f_resolve_and_return_wall_collisions) [_; Vsingle ?oy; Vsingle ?rd] _ ?mu _ |- _ =>
    destruct (op_rwr_no_hit_preserves_pos lp m_vc bnp Ptrofs.zero b_dyn b_stat b_nc px0 z0 px0 oy rd 100 100 (Vptr b_sn_r Ptrofs.zero) _ mu _
                Hcore Ho12 Hnp_nc Hvd1 Hvs1 Hvnc1 Hsdyn Hsstat Hsnc
                ltac:(cbn [Mem.loadv]; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); exact Lnp0_1)
                ltac:(cbn [Mem.loadv]; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); exact Lnp1_1)
                ltac:(cbn [Mem.loadv]; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); exact Lnp2_1)
                H100_s16 H100_s16 ltac:(lia) ltac:(lia) Ldw1 Lsw1
                (or_intror (ex_intro _ b_sn_r (ex_intro _ b_s_r (ex_intro _ WCP.wcp_demo_wall
                  (conj eq_refl (conj Hvsn1 (conj Hvsr1 (conj Lnx1 (conj Lsf1 (conj Hws1 Hmiss_u))))))))))
                Hfc_u)
      as (-> & Hu_u & Lu0 & Lu1 & Lu2); rename mu into m_u end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._upperWall _) _ _ _ _ |- _ => inv Hs end.
  match type of Hu_u with Mem.unchanged_on _ _ ?mu_cur => rename mu_cur into m_u end.
  assert (Hu_m0_u : Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ CRC.is_sc_counter_sym ge b) m0 m_u).
  { eapply Mem.unchanged_on_trans; [exact Hu_m0_vc |].
    eapply Mem.unchanged_on_implies; [exact Hu_u | intros b _ (Hv0 & _ & Hnsc) _; split;
      [intros ->; apply Hfr_np; unfold Mem.valid_block in *; eapply Plt_Ple_trans; [exact Hv0 | exact (Mem.unchanged_on_nextblock _ _ _ Hu_m0)]
      | intros ->; exact (Hnsc (ex_intro _ SC._gNumCalls (conj Hsnc (or_introl eq_refl))))]]. }
  (* 3. lower rwr: misses `wcp_demo_wall` -> `bnp` unchanged! *)
  OpMarioStep.step_seq_na.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MS._t'2) _ _) (Sset MS._lowerWall _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'2) _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with He : eval_expr _ _ _ _ (Evar MS._resolve_and_return_wall_collisions _) _ |- _ => rewrite Hid_rwr in He end.
  AQB.aqb_resolve_call M._resolve_and_return_wall_collisions Hsym_rwr Hfd_rwr.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  cnv_eval_nextpos; cnv_eexpr; cnv_clean_cast.
  destruct (Hprep_rwr m_u Hu_m0_u) as (Hvd2 & Hvs2 & Hvnc2 & Ldw2 & Lsw2 & Hvsn2 & Hvsr2 & Lnx2 & Lsf2 & Hws2).
  assert (Hmiss_l :
    let rad_eff := if Float32.cmp Cgt (Float32.of_bits (Int.repr 1112014848)) WCP.WCP_F32_200 then WCP.WCP_F32_200 else Float32.of_bits (Int.repr 1112014848) in
    let off := WCP.f32_wall_offset BinarySingleNaN.mode_NE
                 (WCP.ws_nx WCP.wcp_demo_wall) (WCP.ws_ny WCP.wcp_demo_wall)
                 (WCP.ws_nz WCP.wcp_demo_wall) (WCP.ws_oo WCP.wcp_demo_wall)
                 px0 (Float32.add z0 (Float32.of_bits (Int.repr 1106247680))) px0 in
    Float32.cmp Cgt off rad_eff = true) by (unfold px0, z0; vm_compute; reflexivity).
  lazymatch goal with Hfc_l : eval_funcall _ _ m_u (Internal M.f_resolve_and_return_wall_collisions) [_; Vsingle ?oy; Vsingle ?rd] _ ?ml _ |- _ =>
    destruct (op_rwr_no_hit_preserves_pos lp m_u bnp Ptrofs.zero b_dyn b_stat b_nc px0 z0 px0 oy rd 100 100 (Vptr b_sn_r Ptrofs.zero) _ ml _
                Hcore Ho12 Hnp_nc Hvd2 Hvs2 Hvnc2 Hsdyn Hsstat Hsnc Lu0 Lu1 Lu2
                H100_s16 H100_s16 ltac:(lia) ltac:(lia) Ldw2 Lsw2
                (or_intror (ex_intro _ b_sn_r (ex_intro _ b_s_r (ex_intro _ WCP.wcp_demo_wall
                  (conj eq_refl (conj Hvsn2 (conj Hvsr2 (conj Lnx2 (conj Lsf2 (conj Hws2 Hmiss_l))))))))))
                Hfc_l)
      as (-> & Hu_l & Ll0 & Ll1 & Ll2); rename ml into m_l end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._lowerWall _) _ _ _ _ |- _ => inv Hs end.
  match type of Hu_l with Mem.unchanged_on _ _ ?ml_cur => rename ml_cur into m_l end.
  assert (Hu_m0_l : Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ CRC.is_sc_counter_sym ge b) m0 m_l).
  { eapply Mem.unchanged_on_trans; [exact Hu_m0_u |].
    eapply Mem.unchanged_on_implies; [exact Hu_l | intros b _ (Hv0 & _ & Hnsc) _; split;
      [intros ->; apply Hfr_np; unfold Mem.valid_block in *; eapply Plt_Ple_trans; [exact Hv0 | exact (Mem.unchanged_on_nextblock _ _ _ Hu_m0)]
      | intros ->; exact (Hnsc (ex_intro _ SC._gNumCalls (conj Hsnc (or_introl eq_refl))))]]. }
  assert (Hvb_fl_l : Mem.valid_block m_l bfl)
    by (eapply Mem.valid_block_unchanged_on; [exact Hu_l | eapply Mem.valid_block_unchanged_on; [exact Hu_u | exact Hvb_fl_vc]]).
  assert (Hvb_np_l : Mem.valid_block m_l bnp)
    by (eapply Mem.valid_block_unchanged_on; [exact Hu_l | eapply Mem.valid_block_unchanged_on; [exact Hu_u | eapply Mem.valid_block_unchanged_on; [exact Hu_vc | exact Hvb_np3]]]).
  (* 4. find_floor -> writes `Vnullptr` to `bfl@0`! *)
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
  match type of Hu_l with Mem.unchanged_on _ _ ?ml_cur => rename ml_cur into m_l end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'3) _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with He : eval_expr _ _ _ _ (Evar MS._find_floor _) _ |- _ => rewrite Hid_ff in He end.
  AQB.aqb_resolve_call SC._find_floor Hsym_ff Hfd_ff.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  match goal with He : eval_expr _ _ _ _ (Eaddrof (Evar MS._floor _) _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end];
    match goal with Hl : eval_lvalue _ _ _ _ (Evar MS._floor _) _ _ _ |- _ =>
      inv Hl; [rewrite PTree.gss in *; match goal with E : Some (?b1, _) = Some (?b2, _) |- _ => assert (b2 = b1) as -> by congruence; clear E end
              | rewrite PTree.gss in *; discriminate] end end.
  cnv_clean_cast.
  lazymatch goal with Hfc_ff : eval_funcall _ _ m_l (Internal SC.f_find_floor) _ _ ?mff _ |- _ =>
    destruct (CWS.op_find_floor_writes_only lp m_l _ _ _ bfl Ptrofs.zero _ mff _ Hcore Hfc_ff) as (-> & Hu_ff);
    destruct (op_find_floor_empty_partitions lp m0 bm b_dyn b_stat m_l _ _ _ bfl _ mff _
                Hcore Hnb0 Hsdyn Hsstat Hdyn_ne Hstat_ne Hdyn_nsc Hstat_nsc Hnull0 Hfr_fl0 Hvb_fl_l Hu_m0_l Hfc_ff)
      as (_ & Lfl_null); rename mff into m_ff end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._floorHeight _) _ _ _ _ |- _ => inv Hs end.
  match type of Hu_ff with Mem.unchanged_on _ m_l ?mff_cur => rename mff_cur into m_ff end.
  match goal with He : eval_expr _ _ _ _ (Etempvar MS._t'3 _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He; cbn [set_opttemp] in He; rewrite PTree.gss in He; inv He end.
  (* 5. vec3f_find_ceil *)
  OpMarioStep.step_seq_na.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MS._t'4) _ _) (Sset MS._ceilHeight _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'4) _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with He : eval_expr _ _ _ _ (Evar MS._vec3f_find_ceil _) _ |- _ => rewrite Hid_vfc in He end.
  AQB.aqb_resolve_call M._vec3f_find_ceil Hsym_vfc Hfd_vfc.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  cnv_eval_nextpos.
  match goal with He : eval_expr _ _ _ _ (Etempvar MS._floorHeight _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He; rewrite PTree.gss in He; inv He end.
  match goal with He : eval_expr _ _ _ _ (Eaddrof (Evar MS._ceil _) _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end];
    match goal with Hl : eval_lvalue _ _ _ _ (Evar MS._ceil _) _ _ _ |- _ =>
      inv Hl; [rewrite PTree.gso in * by cnv_id_neq; rewrite PTree.gss in *;
               match goal with E : Some (?b1, _) = Some (?b2, _) |- _ => assert (b2 = b1) as -> by congruence; clear E end
              | rewrite PTree.gso in * by cnv_id_neq; rewrite PTree.gss in *; discriminate] end end.
  cnv_clean_cast.
  match goal with Hcs : Cop.sem_cast ?vv _ tfloat _ = Some _ |- _ =>
    is_var vv; cbn [typeof] in Hcs; destruct vv; cbn in Hcs; try (discriminate Hcs); inv Hcs end.
  assert (Lnp0_ff : Mem.load Mfloat32 m_ff bnp 0 = Some (Vsingle px0))
    by (eapply Mem.load_unchanged_on; [exact Hu_ff | intros; split; [exact Hvb_np_l | split; [exact (not_eq_sym Hfl_np) | exact Hnp_gl]] | cbn [Mem.loadv] in Ll0; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Ll0 by (change Ptrofs.max_unsigned with 4294967295; lia); exact Ll0]).
  assert (Lnp1_ff : Mem.load Mfloat32 m_ff bnp 4 = Some (Vsingle z0))
    by (eapply Mem.load_unchanged_on; [exact Hu_ff | intros; split; [exact Hvb_np_l | split; [exact (not_eq_sym Hfl_np) | exact Hnp_gl]] | cbn [Mem.loadv] in Ll1; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Ll1 by (change Ptrofs.max_unsigned with 4294967295; lia); exact Ll1]).
  assert (Lnp2_ff : Mem.load Mfloat32 m_ff bnp 8 = Some (Vsingle px0))
    by (eapply Mem.load_unchanged_on; [exact Hu_ff | intros; split; [exact Hvb_np_l | split; [exact (not_eq_sym Hfl_np) | exact Hnp_gl]] | cbn [Mem.loadv] in Ll2; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Ll2 by (change Ptrofs.max_unsigned with 4294967295; lia); exact Ll2]).
  match goal with Hfc_v : eval_funcall _ _ m_ff (Internal M.f_vec3f_find_ceil) [_; Vsingle ?fh_val; _] _ ?mv _ |- _ =>
    destruct (CSH.op_vec3f_find_ceil_to_find_ceil lp m_ff bnp 0 fh_val bcl Ptrofs.zero px0 px0 _ mv _ Hcore ltac:(lia) Lnp0_ff Lnp2_ff Hfc_v)
      as (m_al_f & m_fc & b_fil & Hal_f & Hfr_f & Hfc_c); rename mv into m_vfc end.
  destruct (CWS.op_find_ceil_writes_only lp m_al_f _ _ _ bcl Ptrofs.zero _ m_fc _ Hcore Hfc_c) as (-> & Hu_fc).
  assert (Hu_vfc : Mem.unchanged_on (fun b _ => Mem.valid_block m_ff b /\ b <> bcl /\
            (forall id, Genv.find_symbol ge id = Some b -> id <> SC._gNumCalls)) m_ff m_vfc).
  { eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact Hal_f |].
    eapply Mem.unchanged_on_trans;
      [eapply Mem.unchanged_on_implies; [exact Hu_fc | intros b _ (Hvb & Hne & Hgl) _; split; [eapply Mem.valid_block_alloc; [exact Hal_f | exact Hvb] | split; [exact Hne | exact Hgl]]] |].
    eapply CSH.cks_free_single_env_unch; [exact Hfr_f | intros _ (Hvb & _); eapply Mem.fresh_block_alloc; [exact Hal_f | exact Hvb]]. }
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._ceilHeight _) _ _ _ _ |- _ => inv Hs end.
  match type of Hu_vfc with Mem.unchanged_on _ m_ff ?mv_cur => rename mv_cur into m_vfc end.
  (* 6. find_water_level (pure!) *)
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
  match type of Hu_l with Mem.unchanged_on _ _ ?ml_cur => rename ml_cur into m_l end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'5) _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with He : eval_expr _ _ _ _ (Evar MS._find_water_level _) _ |- _ => rewrite Hid_fwl in He end.
  AQB.aqb_resolve_call SC._find_water_level Hsym_fwl Hfd_fwl.
  match goal with Hfc_w : eval_funcall _ _ ?mv_cur (Internal SC.f_find_water_level) _ _ _ _ |- _ =>
    destruct (CWS.op_find_water_level_pure ge mv_cur _ _ _ _ Hfc_w) as [-> ->] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._waterLevel _) _ _ _ _ |- _ => inv Hs end.
  match type of Hu_vfc with Mem.unchanged_on _ m_ff ?mv_cur => rename mv_cur into m_vfc end.
  (* Unchanged from `m` to `m_vfc` on `Mem.valid_block m b /\ ~ is_sc_counter_sym ge b` *)
  assert (Hu_m_vfc : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ ~ CRC.is_sc_counter_sym ge b) m m_vfc).
  { assert (Hu_m_l : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ ~ CRC.is_sc_counter_sym ge b) m m_l).
    { eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_m_vc | intros ? ? [Hv _] _; exact Hv] |].
      eapply Mem.unchanged_on_trans;
        [eapply Mem.unchanged_on_implies; [exact Hu_u | intros b _ [Hv Hnsc] _; split; [intros ->; exact (Hfr_np Hv) | intros ->; exact (Hnsc (ex_intro _ SC._gNumCalls (conj Hsnc (or_introl eq_refl))))]]
        | eapply Mem.unchanged_on_implies; [exact Hu_l | intros b _ [Hv Hnsc] _; split; [intros ->; exact (Hfr_np Hv) | intros ->; exact (Hnsc (ex_intro _ SC._gNumCalls (conj Hsnc (or_introl eq_refl))))]]]. }
    assert (Hu_m_ff : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ ~ CRC.is_sc_counter_sym ge b) m m_ff).
    { eapply Mem.unchanged_on_trans; [exact Hu_m_l |].
      eapply Mem.unchanged_on_implies; [exact Hu_ff | intros b _ [Hv Hnsc] _; split;
        [eapply Mem.valid_block_unchanged_on; [exact Hu_m_l | exact Hv]
        | split; [intros ->; exact (Hfr_fl Hv)
        | intros id Hs; split; [intros ->; exact (Hnsc (ex_intro _ SC._gNumCalls (conj Hs (or_introl eq_refl)))) | split; [intros ->; exact (Hnsc (ex_intro _ SC._gNumFindFloorMisses (conj Hs (or_intror (or_introl eq_refl))))) | intros ->; exact (Hnsc (ex_intro _ SC._gFindFloorIncludeSurfaceIntangible (conj Hs (or_intror (or_intror eq_refl)))))]]]]]. }
    eapply Mem.unchanged_on_trans; [exact Hu_m_ff |].
    eapply Mem.unchanged_on_implies; [exact Hu_vfc | intros b _ [Hv Hnsc] _; split;
      [eapply Mem.valid_block_unchanged_on; [exact Hu_m_ff | exact Hv]
      | split; [intros ->; exact (Hfr_cl Hv)
      | intros id Hs ->; exact (Hnsc (ex_intro _ SC._gNumCalls (conj Hs (or_introl eq_refl))))]]]. }
  assert (Hvb_np_ff : Mem.valid_block m_ff bnp) by (eapply Mem.valid_block_unchanged_on; [exact Hu_ff | exact Hvb_np_l]).
  assert (Hvb_fl_ff : Mem.valid_block m_ff bfl) by (eapply Mem.valid_block_unchanged_on; [exact Hu_ff | exact Hvb_fl_l]).
  (* 7. m->wall = NULL *)
  OpMarioStep.step_seq_na.
  match goal with Has : exec_stmt _ _ _ _ _ (Sassign (Efield _ MS._wall _) _) _ _ _ _ |- _ =>
    destruct OpMarioStep.ms_offsets_exact as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hwo & _);
    eapply (CSL.sl_exec_m_field_assign _ _ _ _ bm MS._wall (tptr (Tstruct MS._Surface noattr)) Mptr 96) in Has;
      [destruct Has as (-> & -> & _ & v_w & Hst_w)
      | exact Hce | cbn [set_opttemp]; repeat (rewrite PTree.gso by cnv_id_neq); apply PTree.gss | exact Hwo | reflexivity | lia] end.
  pose proof (Mem.store_unchanged_on (fun b o => b <> bm \/ o < 96 \/ 100 <= o) _ _ _ _ _ _ Hst_w
                ltac:(intros i Hi [Hne | [Hlo | Hhi]]; [congruence | cbv [size_chunk Mptr Archi.ptr64] in Hi; lia | cbv [size_chunk Mptr Archi.ptr64] in Hi; lia])) as Hu_w.
  match type of Hu_w with Mem.unchanged_on _ _ ?mw_cur => rename mw_cur into m_w end.
  assert (Lfl_w : Mem.load Mptr m_w bfl 0 = Some Vnullptr)
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros; left; exact Hfl_bm |
        eapply Mem.load_unchanged_on; [exact Hu_vfc | intros; split; [exact Hvb_fl_ff | split; [exact Hfl_cl | exact Hfl_gl]] | exact Lfl_null]]).
  assert (Lnp1_w : Mem.load Mfloat32 m_w bnp 4 = Some (Vsingle z0))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros; left; exact Hnp_bm |
        eapply Mem.load_unchanged_on; [exact Hu_vfc | intros; split; [exact Hvb_np_ff | split; [exact (not_eq_sym Hcl_np) | intros id Hs; exact (proj1 (Hnp_gl id Hs))]] | exact Lnp1_ff]]).
  assert (Lfh_w : Mem.load Mfloat32 m_w bm 112 = Some (Vsingle z0))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros i Hi; cbn in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_m_vfc | intros; split; assumption | exact Lfh]]).
  (* 8. `air_qstep_after_wall_null` with `bfl@0 = Vnullptr` -> writes ONLY `bm@64` with `z0`! *)
  match goal with Hrem : exec_stmt _ _ ?e_q ?le_q m_w ?s_rem ?tr _ ?m_end _ |- _ =>
    change s_rem with AQB.air_qstep_after_wall_null in Hrem;
    destruct (exec_air_qstep_body_null_floor_fixed lp e_q le_q m_w bm bnp bfl z0 tr _ m_end _
                Hcore ltac:(repeat (rewrite PTree.gso by cnv_id_neq); apply PTree.gss)
                ltac:(apply PTree.gss) Hnp_bm Hfl_bm
                ltac:(cbn [set_opttemp]; repeat (rewrite PTree.gso by cnv_id_neq); apply PTree.gss)
                Lfl_w Lnp1_w Lfh_w Hrem)
      as (-> & Hu_body & Lpy_end); rename m_end into m_e end.
  (* 9. Free local stack blocks `bnp, bcl, bfl` *)
  lazymatch goal with Hfr_e : Mem.free_list m_e (blocks_of_env ge ?e_fr) = Some mq |- _ =>
    assert (Hu_fr_m : Mem.unchanged_on (fun b o => Mem.valid_block m b /\ ~ CRC.is_sc_counter_sym ge b /\ (b <> bm \/ o < 64 \/ 68 <= o /\ o < 96 \/ 100 <= o)) m mq);
    [ assert (Hu_m_e : Mem.unchanged_on (fun b o => Mem.valid_block m b /\ ~ CRC.is_sc_counter_sym ge b /\ (b <> bm \/ o < 64 \/ 68 <= o /\ o < 96 \/ 100 <= o)) m m_e)
        by (eapply Mem.unchanged_on_trans;
              [eapply Mem.unchanged_on_implies; [exact Hu_m_vfc | intros b o (Hv & Hnsc & _) _; split; assumption]
              | eapply Mem.unchanged_on_trans;
                  [eapply Mem.unchanged_on_implies; [exact Hu_w | intros b o (_ & _ & Hrng) _; destruct Hrng as [Hne | Ho]; [left; exact Hne | right; lia]]
                  | eapply Mem.unchanged_on_implies; [exact Hu_body | intros b o (_ & _ & Hrng) _; destruct Hrng as [Hne | Ho]; [left; exact Hne | right; lia]]]]);
      eapply Mem.unchanged_on_trans; [exact Hu_m_e |];
      eapply COS.free_list_unchanged_P; [| exact Hfr_e];
      intros b_f lo hi Hin o (Hv & _); unfold blocks_of_env in Hin;
      apply list_in_map_inv in Hin as [[id [b1 ty1]] [Heq Hin_e]]; inv Heq;
      apply PTree.elements_complete in Hin_e;
      repeat (rewrite PTree.gsspec in Hin_e; destruct (peq _ _); [inv Hin_e; first [exact (Hfr_fl Hv) | exact (Hfr_cl Hv) | exact (Hfr_np Hv)] |]);
      rewrite PTree.gempty in Hin_e; discriminate Hin_e
    | assert (Hu_fr_bm : Mem.unchanged_on (fun b _ => b = bm) m_e mq);
      [ eapply free_list_unchanged_block; [| exact Hfr_e];
        intros b0 lo hi Hin; unfold blocks_of_env in Hin;
        apply list_in_map_inv in Hin as [[id [b1 ty1]] [Heq Hin_e]]; inv Heq;
        apply PTree.elements_complete in Hin_e;
        repeat (rewrite PTree.gsspec in Hin_e; destruct (peq _ _); [inv Hin_e; first [exact Hfl_bm | exact (fun He => Hfr_cl (eq_rect_r _ Hvb_bm He)) | exact Hnp_bm] |]);
        rewrite PTree.gempty in Hin_e; discriminate Hin_e | ] ] end.
  repeat (match goal with |- _ /\ _ => split end).
  - eapply Mem.unchanged_on_trans; [exact Hu_m0 |].
    eapply Mem.unchanged_on_implies; [exact Hu_fr_m | intros b o (Hv0 & Hne & Hnsc) _; split; [unfold Mem.valid_block in *; eapply Plt_Ple_trans; [exact Hv0 | exact (Mem.unchanged_on_nextblock _ _ _ Hu_m0)] | split; [exact Hnsc | left; exact Hne]]].
  - eapply Mem.load_unchanged_on; [exact Hu_fr_m | intros i Hi; cbn in Hi; repeat split; try assumption; right; lia | exact Lpx].
  - eapply Mem.load_unchanged_on; [exact Hu_fr_bm | intros; reflexivity | exact Lpy_end].
  - eapply Mem.load_unchanged_on; [exact Hu_fr_m | intros i Hi; cbn in Hi; repeat split; try assumption; right; lia | exact Lpz].
  - eapply Mem.load_unchanged_on; [exact Hu_fr_m | intros i Hi; cbn in Hi; repeat split; try assumption; right; lia | exact Lvx].
  - eapply Mem.load_unchanged_on; [exact Hu_fr_m | intros i Hi; cbn in Hi; repeat split; try assumption; right; lia | exact Lvy].
  - eapply Mem.load_unchanged_on; [exact Hu_fr_m | intros i Hi; cbn in Hi; repeat split; try assumption; right; lia | exact Lvz].
  - eapply Mem.load_unchanged_on; [exact Hu_fr_m | intros i Hi; cbn in Hi; repeat split; try assumption; right; lia | exact Lfh].
Qed.

(** **PER-CONSTRUCTOR CONSTRUCTIVE NON-VACUITY WITNESS `#2` (`crs_outdoors_air_seal`)**:
    From `Genv.init_mem (program_of_program lp) = Some m_init`, allocates real
    CompCert blocks `bm`, `b_o`, `bfl0`, `b_s_r` (`WCP.wcp_demo_wall` at `z = -669`),
    and `b_sn_r` installed in `gStaticSurfacePartition[8][8][2]` (wall slot 2;
    floor slot 0 empty!), with `pos = (100, 0, 100)`, `vel = (0, 0, 0)`, `fvel = 0`,
    `act = 0`, `inp = 0` (0xA!), `fl0 = 0`, `stepArg = 0`, and jointly satisfies
    `jrb_clight_region_inv` (`OutdoorsBay`) AND EVERY precondition of
    `crs_outdoors_air_seal` (including `Hff_valid`, `Hcell_step` over all
    `COS.air_qstep_reachable` states, and `Hcell_l`)! *)

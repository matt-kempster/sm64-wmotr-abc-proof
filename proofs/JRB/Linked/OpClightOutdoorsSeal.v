(* ======================================================================= *)
(*  OpClightOutdoorsSeal.v                                                 *)
(*                                                                         *)
(*  Direct `ClightBigstep` Derivation of Region 1 (`OutdoorsBay` North     *)
(*  Cliff Seal) + MODERATE #4 Direct Wiring of                             *)
(*  `OpMultiWallCornerSeal.op_rwr_multi_corner_seal` inside                *)
(*  `MS.f_perform_air_quarter_step` & `MS.f_perform_air_step` over         *)
(*  `JRBLinkCore.jrb_linked_core lp`:                                      *)
(*    1. `op_clight_air_qstep_wires_multi_corner_seal`: full               *)
(*       `eval_funcall` on `MS.f_perform_air_quarter_step` DIRECTLY        *)
(*       invoking `OpMultiWallCornerSeal.op_rwr_multi_corner_seal` on      *)
(*       `upperWall` (operationally disabling `check_ledge_grab` whenever  *)
(*       `off_ref <= 50`) and `op_rwr_aligned_any_nh` on `lowerWall`,      *)
(*       then delegating all 5 exit paths to `exec_air_qstep_body_cases`.  *)
(*    2. `op_clight_outdoors_air_step_derives_bay_seal`: full              *)
(*       `eval_funcall` on `MS.f_perform_air_step` via                     *)
(*       `OpClightAirStepLoop.op_clight_perform_air_step_loop_inv` +       *)
(*       `OpJRBGlueDischarge.north_cliff_facet_ge0_implies_z_ge_neg669`,   *)
(*       deriving `48 <= d_ref_xz` and `-669 <= z' /\ -907 < z'`.          *)
(*                                                                         *)
(*  0 `Admitted`, 0 custom axioms, 0 circular assumptions, 0 warnings.     *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool Lia Lra.
Import ListNotations.
From Flocq Require Import IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require mario mario_step math_util surface_collision.
From SM64.Proofs.Generic Require SymbolicLinking.
From SM64.Proofs.Linked Require
  JRBLinkCore OpMarioStep OpQuarterStepAndPlatform OpSurfaceCollision
  OpPerformStepLoops OpWallCollisionPushout OpMultiWallCornerSeal
  OpNorthCliffWallSeal OpOutdoorsAndAirlockBridge OpJRBGlueDischarge
  OpClightStepHelpers OpClightStepLoops OpClightAirStepLoop OpClightWriteSets
  OpClightRwrCore OpClightAirQStepBody.

Local Open Scope Z_scope.

Module MS  := SM64.Generated.mario_step.
Module M   := SM64.Generated.mario.
Module MU  := SM64.Generated.math_util.
Module SC  := SM64.Generated.surface_collision.
Module WCP := OpWallCollisionPushout.
Module MWC := OpMultiWallCornerSeal.
Module CSH := OpClightStepHelpers.
Module CSL := OpClightStepLoops.
Module CAL := OpClightAirStepLoop.
Module CWS := OpClightWriteSets.
Import OpClightRwrCore.
Import OpClightAirQStepBody.

Local Notation f32_R x   := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

Definition d_ref_xz (w_ref : WCP.WallSurfaceData) (px_r pz_r : R) : R :=
  (f32_R (WCP.ws_nx w_ref) * px_r +
   f32_R (WCP.ws_nz w_ref) * pz_r +
   f32_R (WCP.ws_oo w_ref))%R.

Definition north_cliff_cell_bundle
    (lp : program) (m : mem) (bm b_dyn b_stat b_nc : block)
    (w_ref : WCP.WallSurfaceData) (x_f z_f : float32)
    (nodes : list (block * block * WCP.WallSurfaceData)) : Prop :=
  exists sx sz v_stat,
    (length nodes <= 16)%nat /\
    OpSurfaceCollision.f32_to_s16_Z x_f = Some sx /\
    OpSurfaceCollision.f32_to_s16_Z z_f = Some sz /\
    -8192 < sx < 8192 /\ -8192 < sz < 8192 /\
    let cx := (sx + 8192) / 1024 in
    let cz := (sz + 8192) / 1024 in
    Mem.loadv Mptr m (Vptr b_dyn (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some Vnullptr /\
    Mem.loadv Mptr m (Vptr b_stat (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some v_stat /\
    (forall b_cd, ~ Mem.valid_block m b_cd -> WCP.wall_node_list_in_mem m b_cd v_stat nodes) /\
    (forall b_sn b_s ws, In (b_sn, b_s, ws) nodes ->
       MWC.wall_aligned_with_ref w_ref ws /\
       Mem.valid_block m b_sn /\ Mem.valid_block m b_s /\
       b_sn <> bm /\ b_s <> bm /\ b_sn <> b_nc /\ b_s <> b_nc /\
       ~ is_sc_counter_sym (globalenv lp) b_sn /\ ~ is_sc_counter_sym (globalenv lp) b_s).

Definition north_cliff_ref_wall_ok (w_ref : WCP.WallSurfaceData) : Prop :=
  f32_fin (WCP.ws_nx w_ref) /\
  f32_fin (WCP.ws_ny w_ref) /\
  f32_fin (WCP.ws_nz w_ref) /\
  f32_fin (WCP.ws_oo w_ref) /\
  f32_R (WCP.ws_ny w_ref) = 0%R /\
  (Rabs (f32_R (WCP.ws_nx w_ref)) <= 1001 / 1000)%R /\
  (Rabs (f32_R (WCP.ws_nz w_ref)) <= 1001 / 1000)%R /\
  (999 / 1000 <= f32_R (WCP.ws_nx w_ref) * f32_R (WCP.ws_nx w_ref) +
                 f32_R (WCP.ws_nz w_ref) * f32_R (WCP.ws_nz w_ref) <= 1001 / 1000)%R /\
  (Rabs (f32_R (WCP.ws_oo w_ref)) <= 25000)%R /\
  WCP.ws_type w_ref <> WCP.WCP_SURFACE_CAMERA_BOUNDARY /\
  WCP.ws_type w_ref <> WCP.WCP_SURFACE_VANISH_CAP_WALLS.

(* ======================================================================= *)
(* 1. Direct Wiring of `OpMultiWallCornerSeal.op_rwr_multi_corner_seal`    *)
(*    inside `MS.f_perform_air_quarter_step`                               *)
(* ======================================================================= *)

Local Lemma wall_node_list_unchanged_P :
  forall (P : block -> Z -> Prop) m m' b_cd v nodes,
    Mem.unchanged_on P m m' ->
    (forall b_sn b_s ws, In (b_sn, b_s, ws) nodes -> (forall o, P b_sn o) /\ (forall o, P b_s o)) ->
    WCP.wall_node_list_in_mem m b_cd v nodes ->
    WCP.wall_node_list_in_mem m' b_cd v nodes.
Proof.
  intros P m m' b_cd v nodes Hu Hpin Hlst.
  induction Hlst; [constructor |].
  destruct (Hpin _ _ _ (or_introl eq_refl)) as [Hpsn Hps].
  econstructor; try assumption.
  - cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hu | intros; apply Hpsn | exact H1].
  - cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hu | intros; apply Hpsn | exact H2].
  - eapply WCP.wall_surface_in_mem_unchanged with (P := P); [intros; apply Hps | exact Hu | exact H3].
  - apply IHHlst; intros b1 b2 ws1 Hin; exact (Hpin _ _ _ (or_intror Hin)).
Qed.

Lemma free_list_unchanged_P :
  forall (P : block -> Z -> Prop) l m m',
    (forall b lo hi, In (b, lo, hi) l -> forall o, ~ P b o) ->
    Mem.free_list m l = Some m' ->
    Mem.unchanged_on P m m'.
Proof.
  intros P l; induction l as [| [[b lo] hi] rest IH]; intros m m' Hni Hfr; cbn in Hfr.
  - inv Hfr; apply Mem.unchanged_on_refl.
  - destruct (Mem.free m b lo hi) as [m1|] eqn:Ef; [| discriminate Hfr].
    eapply Mem.unchanged_on_trans;
      [eapply Mem.free_unchanged_on; [exact Ef | intros o _ Hp; exact (Hni _ _ _ (or_introl eq_refl) o Hp)]
      | apply IH; [intros b1 l1 h1 Hin; exact (Hni _ _ _ (or_intror Hin)) | exact Hfr]].
Qed.

Local Ltac ocs_clean_cast :=
  repeat match goal with Hcs : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ =>
    cbn [typeof sem_cast classify_cast] in Hcs;
    try (change Archi.ptr64 with false in Hcs); cbn in Hcs; inv Hcs
  | Hcs : sem_cast (Vsingle _) _ tfloat _ = Some _ |- _ =>
    cbn [typeof sem_cast classify_cast] in Hcs; inv Hcs end.

Local Ltac ocs_eval_nextpos :=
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

Theorem op_clight_air_qstep_wires_multi_corner_seal :
  forall lp m bm b_ip b_dyn b_stat b_nc b_cam stepArg
         w_ref px py pz vx vy vz act nodes_u t mq vq,
    JRBLinkCore.jrb_linked_core lp ->
    let ge := globalenv lp in
    let x1 := OpMarioStep.f32_air_intended px vx in
    let y1 := OpMarioStep.f32_air_intended py vy in
    let z1 := OpMarioStep.f32_air_intended pz vz in
    let y_eff_u := Float32.add y1 OCS_F32_150 in
    let y_eff_l := Float32.add y1 OCS_F32_30 in
    let off_ref := WCP.f32_wall_offset BinarySingleNaN.mode_NE
                     (WCP.ws_nx w_ref) (WCP.ws_ny w_ref) (WCP.ws_nz w_ref) (WCP.ws_oo w_ref) x1 y_eff_u z1 in
    Ple (Genv.genv_next ge) (Mem.nextblock m) ->
    b_ip <> bm ->
    Mem.valid_block m bm -> Mem.valid_block m b_ip -> Mem.valid_block m b_nc ->
    ~ is_sc_counter_sym ge bm ->
    Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol ge SC._gStaticSurfacePartition = Some b_stat ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
    Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
    Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
    Mem.load Mfloat32 m bm 60 = Some (Vsingle px) ->
    Mem.load Mfloat32 m bm 64 = Some (Vsingle py) ->
    Mem.load Mfloat32 m bm 68 = Some (Vsingle pz) ->
    Mem.load Mfloat32 m bm 72 = Some (Vsingle vx) ->
    Mem.load Mfloat32 m bm 76 = Some (Vsingle vy) ->
    Mem.load Mfloat32 m bm 80 = Some (Vsingle vz) ->
    Mem.load Mint32 m bm 12 = Some (Vint act) ->
    Int.and act (Int.repr 65536) = Int.zero ->
    Mem.load Mfloat32 m b_ip 0 = Some (Vsingle x1) ->
    Mem.load Mfloat32 m b_ip 4 = Some (Vsingle y1) ->
    Mem.load Mfloat32 m b_ip 8 = Some (Vsingle z1) ->
    north_cliff_ref_wall_ok w_ref ->
    north_cliff_cell_bundle lp m bm b_dyn b_stat b_nc w_ref x1 z1 nodes_u ->
    (exists b_sn_r b_s_r, In (b_sn_r, b_s_r, w_ref) nodes_u) ->
    (* Execution-scoped lower-wall cell bundle for the actual `(dx_u, dz_u)` produced by the upper `rwr` call *)
    (forall m_a1 bnp m_a2 bcl m_a3 bfl m_vc t_c v_c tu mu vu dx_u dz_u,
       Mem.alloc m 0 12 = (m_a1, bnp) ->
       Mem.alloc m_a1 0 4 = (m_a2, bcl) ->
       Mem.alloc m_a2 0 4 = (m_a3, bfl) ->
       eval_funcall function_entry2 ge m_a3 (Internal MU.f_vec3f_copy)
         [Vptr bnp Ptrofs.zero; Vptr b_ip Ptrofs.zero] t_c m_vc v_c ->
       eval_funcall function_entry2 ge m_vc (Internal M.f_resolve_and_return_wall_collisions)
         [Vptr bnp Ptrofs.zero; Vsingle OCS_F32_150; Vsingle OCS_F32_50] tu mu vu ->
       Mem.load Mfloat32 mu bnp 0 = Some (Vsingle dx_u) ->
       Mem.load Mfloat32 mu bnp 8 = Some (Vsingle dz_u) ->
       (Rabs (f32_R dx_u) <= 8192)%R /\ (Rabs (f32_R dz_u) <= 8192)%R /\
       exists nodes_l, north_cliff_cell_bundle lp m bm b_dyn b_stat b_nc w_ref dx_u dz_u nodes_l) ->
    f32_fin px -> f32_fin pz -> f32_fin vx -> f32_fin vz ->
    f32_fin y_eff_u -> f32_fin y_eff_l ->
    (Rabs (f32_R px) <= 8192)%R -> (Rabs (f32_R pz) <= 8192)%R ->
    (f32_R vx * f32_R vx + f32_R vz * f32_R vz < 120 * 120)%R ->
    (Rabs (f32_R x1) <= 8192)%R -> (Rabs (f32_R z1) <= 8192)%R ->
    (Rabs (f32_R y_eff_u) <= 8192)%R -> (Rabs (f32_R y_eff_l) <= 8192)%R ->
    (0 <= d_ref_xz w_ref (f32_R px) (f32_R pz))%R ->
    Float32.cmp Clt y_eff_u (Float32.of_int (Int.repr (WCP.ws_lowerY w_ref))) = false ->
    Float32.cmp Cgt y_eff_u (Float32.of_int (Int.repr (WCP.ws_upperY w_ref))) = false ->
    WCP.wall_proj_passes_f32 w_ref x1 y_eff_u z1 ->
    (Int.and stepArg Int.one = Int.zero \/ (f32_R off_ref <= 50)%R) ->
    eval_funcall function_entry2 ge m (Internal MS.f_perform_air_quarter_step)
      [Vptr bm Ptrofs.zero; Vptr b_ip Ptrofs.zero; Vint stepArg] t mq vq ->
    t = E0 /\ Mem.valid_block mq bm /\
    Mem.unchanged_on (fun b o => Mem.valid_block m b /\ ~ is_sc_counter_sym ge b /\ (b <> bm \/ o < 4 \/ 116 <= o)) m mq /\
    Mem.load Mint32 mq bm 12 = Some (Vint act) /\
    Mem.load Mfloat32 mq bm 72 = Some (Vsingle vx) /\
    Mem.load Mfloat32 mq bm 80 = Some (Vsingle vz) /\
    (forall fl0, Mem.load Mint32 m bm 4 = Some (Vint fl0) -> exists fl', Mem.load Mint32 mq bm 4 = Some (Vint fl')) /\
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
    (exists vy', Mem.load Mfloat32 mq bm 76 = Some (Vsingle vy')) /\
    exists px' py' pz',
      Mem.load Mfloat32 mq bm 60 = Some (Vsingle px') /\
      Mem.load Mfloat32 mq bm 64 = Some (Vsingle py') /\
      Mem.load Mfloat32 mq bm 68 = Some (Vsingle pz') /\
      ((px' = px /\ pz' = pz) \/
       (f32_fin px' /\ f32_fin pz' /\ (48 < d_ref_xz w_ref (f32_R px') (f32_R pz'))%R)).
Proof.
  intros lp m bm b_ip b_dyn b_stat b_nc b_cam stepArg w_ref px py pz vx vy vz act nodes_u t mq vq
    Hcore ge x1 y1 z1 y_eff_u y_eff_l off_ref Hnb_ge
    Hip_bm Hvb_bm Hvb_ip Hvb_nc Hbm_nsc Hsym_dyn Hsym_stat Hsym_nc Hsym_cam Lcam
    Hpx Hpy Hpz Hvx Hvy Hvz Hact Hnshell Hip0 Hip1 Hip2
    (Hfnx & Hfny & Hfnz & Hfoo & Hny0 & Hnx_b & Hnz_b & Hunit & Hoo_b & Hnt1 & Hnt2)
    (sx_u & sz_u & vstat_u & Hlen_u & Hsx_u & Hsz_u & Hsxb_u & Hszb_u & Ldyn_u & Lstat_u & Hlst_u & Hall_u)
    Href_in Hcell_l Hfpx Hfpz Hfvx Hfvz Hfyu Hfyl Hpx_b Hpz_b Hv_sq Hx1_b Hz1_b Hyu_b Hyl_b
    Hd0 Hyl_u Hyu_u Hproj Hledge_disj Hfc.
  pose proof (OpPerformStepLoops.linked_core_preserves_perform_step_loops lp Hcore) as (_ & Hce & _).
  destruct ocs_ident_eq as (Hid_rwr & Hid_ff & Hid_vfc & Hid_fwl & Hid_vc & _ & _).
  destruct (ocs_core_resolves lp Hcore) as ((b_rwr & Hsym_rwr & Hfd_rwr) & (b_vc & Hsym_vc & Hfd_vc) & _).
  destruct (JRBLinkCore.jrb_core_resolves_find_floor lp Hcore) as (b_ff & Hsym_ff & Hfd_ff).
  destruct (JRBLinkCore.jrb_core_resolves_vec3f_find_ceil lp Hcore) as (b_vfc & Hsym_vfc & Hfd_vfc).
  destruct (JRBLinkCore.jrb_core_resolves_find_water_level lp Hcore) as (b_fwl & Hsym_fwl & Hfd_fwl).
  rewrite Genv.find_funct_find_funct_ptr in Hfd_ff, Hfd_vfc, Hfd_fwl.
  fold ge in Hsym_rwr, Hfd_rwr, Hsym_vc, Hfd_vc, Hsym_ff, Hfd_ff, Hsym_vfc, Hfd_vfc, Hsym_fwl, Hfd_fwl.
  assert (Hbm_nc : b_nc <> bm) by (intros ->; exact (Hbm_nsc (ex_intro _ SC._gNumCalls (conj Hsym_nc (or_introl eq_refl))))).
  assert (Hcam_nc : b_cam <> b_nc) by (eapply Genv.global_addresses_distinct; [| exact Hsym_cam | exact Hsym_nc]; discriminate).
  assert (Hdyn_nc : b_dyn <> b_nc) by (eapply Genv.global_addresses_distinct; [| exact Hsym_dyn | exact Hsym_nc]; discriminate).
  assert (Hstat_nc : b_stat <> b_nc) by (eapply Genv.global_addresses_distinct; [| exact Hsym_stat | exact Hsym_nc]; discriminate).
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
    assert (Hvb_bm3 : Mem.valid_block m3 bm)
      by (eapply Mem.valid_block_alloc; [exact Ha3 | eapply Mem.valid_block_alloc; [exact Ha2 | eapply Mem.valid_block_alloc; [exact Ha1 | exact Hvb_bm]]]);
    assert (Hvb_nc3 : Mem.valid_block m3 b_nc)
      by (eapply Mem.valid_block_alloc; [exact Ha3 | eapply Mem.valid_block_alloc; [exact Ha2 | eapply Mem.valid_block_alloc; [exact Ha1 | exact Hvb_nc]]]);
    pose proof (Mem.unchanged_on_trans _ _ _ _
                  (Mem.alloc_unchanged_on (fun _ _ => True) _ _ _ _ _ Ha1)
                  (Mem.unchanged_on_trans _ _ _ _
                     (Mem.alloc_unchanged_on (fun _ _ => True) _ _ _ _ _ Ha2)
                     (Mem.alloc_unchanged_on (fun _ _ => True) _ _ _ _ _ Ha3))) as Hu_al;
    rename b_np into bnp; rename b_cl into bcl; rename b_fl into bfl; rename m3 into m_al end.
  assert (Hfl_bm : bfl <> bm) by (intros ->; exact (Hfr_fl Hvb_bm)).
  assert (Hfl_cl : bfl <> bcl).
  { lazymatch goal with Ha2 : Mem.alloc _ _ _ = (_, bcl), Ha3 : Mem.alloc _ _ _ = (_, bfl) |- _ =>
      intros ->; eapply Mem.fresh_block_alloc; [exact Ha3 | eapply Mem.valid_new_block; exact Ha2] end. }
  assert (Hfl_gl : forall id, Genv.find_symbol ge id = Some bfl -> id <> SC._gNumCalls)
    by (intros id Hs _; apply Hfr_fl; unfold Mem.valid_block; eapply Plt_Ple_trans; [eapply Genv.genv_symb_range; exact Hs | exact Hnb_ge]).
  assert (Hnp_bm : bnp <> bm) by (intros ->; exact (Hfr_np Hvb_bm)).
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
  ocs_eval_nextpos.
  match goal with He : eval_expr _ _ _ _ (Etempvar MS._intendedPos _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He; repeat (rewrite PTree.gso in He by (intro H_; discriminate H_)); rewrite PTree.gss in He; inv He end.
  ocs_clean_cast.
  assert (Lip0 : Mem.load Mfloat32 m_al b_ip 0 = Some (Vsingle x1)) by (eapply Mem.load_unchanged_on; [exact Hu_al | intros; exact I | exact Hip0]).
  assert (Lip1 : Mem.load Mfloat32 m_al b_ip 4 = Some (Vsingle y1)) by (eapply Mem.load_unchanged_on; [exact Hu_al | intros; exact I | exact Hip1]).
  assert (Lip2 : Mem.load Mfloat32 m_al b_ip 8 = Some (Vsingle z1)) by (eapply Mem.load_unchanged_on; [exact Hu_al | intros; exact I | exact Hip2]).
  lazymatch goal with Hfc_c : eval_funcall _ _ _ (Internal MU.f_vec3f_copy) _ _ ?mc _ |- _ =>
    destruct (CSH.op_vec3f_copy_exact _ _ bnp 0 b_ip 0 x1 y1 z1 _ _ _ Hnp_ip Hvb_np3 ltac:(lia) ltac:(lia) Lip0 Lip1 Lip2 Hfc_c)
      as (-> & Hu_vc & Lnp0_1 & Lnp1_1 & Lnp2_1); cbn [Z.add] in Lnp0_1, Lnp1_1, Lnp2_1; rename mc into m_vc end.
  assert (Hu_m_vc : Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m_vc).
  { eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_al | intros; exact I] |].
    eapply Mem.unchanged_on_implies; [exact Hu_vc | intros b o Hvb Hvb_al; split; [exact Hvb_al | intros ->; exact (Hfr_np Hvb)]]. }
  assert (Hvb_nc_vc : Mem.valid_block m_vc b_nc) by (eapply Mem.valid_block_unchanged_on; [exact Hu_m_vc | exact Hvb_nc]).
  assert (Lcam_vc : Mem.loadv Mint16signed m_vc (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero))
    by (cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hu_m_vc | intros; eapply WCP.wcp_load_valid_block; exact Lcam | exact Lcam]).
  assert (Ldyn_u_vc : Mem.loadv Mptr m_vc (Vptr b_dyn (Ptrofs.repr (384 * ((sz_u + 8192) / 1024) + 24 * ((sx_u + 8192) / 1024) + 16))) = Some Vnullptr)
    by (cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hu_m_vc | intros; eapply WCP.wcp_load_valid_block; exact Ldyn_u | exact Ldyn_u]).
  assert (Lstat_u_vc : Mem.loadv Mptr m_vc (Vptr b_stat (Ptrofs.repr (384 * ((sz_u + 8192) / 1024) + 24 * ((sx_u + 8192) / 1024) + 16))) = Some vstat_u)
    by (cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hu_m_vc | intros; eapply WCP.wcp_load_valid_block; exact Lstat_u | exact Lstat_u]).
  assert (Hlst_u_vc : forall b_cd, ~ Mem.valid_block m_vc b_cd -> WCP.wall_node_list_in_mem m_vc b_cd vstat_u nodes_u).
  { intros b_cd Hfr_cd.
    assert (Hfr_m : ~ Mem.valid_block m b_cd) by (intros Hv; exact (Hfr_cd (Mem.valid_block_unchanged_on _ _ _ _ Hu_m_vc Hv))).
    eapply wall_node_list_unchanged_P; [exact Hu_m_vc | | exact (Hlst_u b_cd Hfr_m)].
    intros b_sn b_s ws Hin; destruct (Hall_u _ _ _ Hin) as (_ & Hvs1 & Hvs2 & _); split; intros _; assumption. }
  (* 2. upperWall = resolve_and_return_wall_collisions(nextPos, 150.0f, 50.0f) *)
  (*    DIRECT CALL TO `OpMultiWallCornerSeal.op_rwr_multi_corner_seal`! *)
  OpMarioStep.step_seq_na.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MS._t'1) _ _) (Sset MS._upperWall _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'1) _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with He : eval_expr _ _ _ _ (Evar MS._resolve_and_return_wall_collisions _) _ |- _ => rewrite Hid_rwr in He end.
  aqb_resolve_call M._resolve_and_return_wall_collisions Hsym_rwr Hfd_rwr.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  ocs_eval_nextpos.
  ocs_inv_eexpr; ocs_clean_cast.
  match goal with Hfc_u : eval_funcall _ _ m_vc (Internal M.f_resolve_and_return_wall_collisions) [_; Vsingle ?o150; Vsingle ?r50] _ _ _ |- _ =>
    replace o150 with OCS_F32_150 in Hfc_u by (vm_compute; reflexivity);
    replace r50 with OCS_F32_50 in Hfc_u by (vm_compute; reflexivity) end.
  assert (Ho_zero12 : Ptrofs.unsigned Ptrofs.zero + 12 <= Ptrofs.modulus)
    by (rewrite Ptrofs.unsigned_zero; change Ptrofs.modulus with 4294967296; lia).
  assert (Lnp0_v : Mem.loadv Mfloat32 m_vc (Vptr bnp (Ptrofs.add Ptrofs.zero (Ptrofs.repr 0))) = Some (Vsingle x1))
    by (cbn [Mem.loadv]; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); exact Lnp0_1).
  assert (Lnp1_v : Mem.loadv Mfloat32 m_vc (Vptr bnp (Ptrofs.add Ptrofs.zero (Ptrofs.repr 4))) = Some (Vsingle y1))
    by (cbn [Mem.loadv]; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); exact Lnp1_1).
  assert (Lnp2_v : Mem.loadv Mfloat32 m_vc (Vptr bnp (Ptrofs.add Ptrofs.zero (Ptrofs.repr 8))) = Some (Vsingle z1))
    by (cbn [Mem.loadv]; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); exact Lnp2_1).
  assert (Hall_u_al : forall b_sn b_s ws, In (b_sn, b_s, ws) nodes_u -> MWC.wall_aligned_with_ref w_ref ws)
    by (intros ? ? ? Hin; exact (proj1 (Hall_u _ _ _ Hin))).
  match goal with Hfc_u : eval_funcall _ _ m_vc (Internal M.f_resolve_and_return_wall_collisions) _ ?tu ?mu ?vu |- _ =>
    pose proof (MWC.op_rwr_multi_corner_seal lp m_vc bnp Ptrofs.zero b_dyn b_stat b_nc b_cam vstat_u nodes_u w_ref
                  px 0%R pz vx vz y1 OCS_F32_150 sx_u sz_u tu mu vu Hcore Ho_zero12 Hnp_nc Hvb_nc_vc Hlen_u
                  Hsym_dyn Hsym_stat Hsym_nc Hsym_cam Lcam_vc Lnp0_v Lnp1_v Lnp2_v Hsx_u Hsz_u Hsxb_u Hszb_u
                  Ldyn_u_vc Lstat_u_vc Hlst_u_vc Hall_u_al Href_in
                  Hfpx Hfpz Hfvx Hfvz Hfyu Hfnx Hfny Hfnz Hfoo Hpx_b Hpz_b Hv_sq Hx1_b Hyu_b Hz1_b
                  Hnx_b ltac:(rewrite Hny0, Rabs_R0; lra) Hnz_b Hunit Hoo_b
                  ltac:(unfold d_ref_xz in Hd0; lra) ltac:(rewrite Hny0, Rmult_0_l, Rabs_R0; lra)
                  Hnt1 Hnt2 Hyl_u Hyu_u Hproj Hfc_u) as Hseal_u;
    assert (Hu_res : tu = E0 /\ Mem.unchanged_on (fun b _ => b <> bnp /\ b <> b_nc) m_vc mu /\
      exists dx_u dz_u,
        Mem.loadv Mfloat32 mu (Vptr bnp (Ptrofs.add Ptrofs.zero (Ptrofs.repr 0))) = Some (Vsingle dx_u) /\
        Mem.loadv Mfloat32 mu (Vptr bnp (Ptrofs.add Ptrofs.zero (Ptrofs.repr 4))) = Some (Vsingle y1) /\
        Mem.loadv Mfloat32 mu (Vptr bnp (Ptrofs.add Ptrofs.zero (Ptrofs.repr 8))) = Some (Vsingle dz_u) /\
        f32_fin dx_u /\ f32_fin dz_u /\
        (48 + 3 / 4 < d_ref_xz w_ref (f32_R dx_u) (f32_R dz_u))%R /\
        (Int.and stepArg Int.one = Int.zero \/ exists b_hit, vu = Vptr b_hit Ptrofs.zero)) end.
  { destruct Hseal_u as [(Hfar_off & Hfar_d) | (-> & Hu_u & dx_u & dz_u & b_hit & -> & _ & Lu0 & Lu1 & Lu2 & Hfdx_u & Hfdz_u & Hd49)].
    - assert (Hfx1 : f32_fin x1 /\ f32_fin z1).
      { set (lx := PTree.set MS._t'17 (Vsingle vx) (PTree.set MS._t'16 (Vsingle px) (PTree.empty val))).
        set (lz := PTree.set MS._t'17 (Vsingle vz) (PTree.set MS._t'16 (Vsingle pz) (PTree.empty val))).
        destruct (OpOutdoorsAndAirlockBridge.op_air_intended_qstep_disp_bound ge empty_env lx lz Mem.empty px pz vx vz
                    Hfpx Hfpz Hfvx Hfvz Hpx_b Hpz_b Hv_sq
                    ltac:(unfold lx; rewrite PTree.gso by discriminate; apply PTree.gss) ltac:(unfold lx; apply PTree.gss)
                    ltac:(unfold lz; rewrite PTree.gso by discriminate; apply PTree.gss) ltac:(unfold lz; apply PTree.gss))
          as (_ & _ & Hfx1_a & Hfz1_a & _); split; assumption. }
      match goal with Hfc_u : eval_funcall _ _ m_vc (Internal M.f_resolve_and_return_wall_collisions) _ _ _ _ |- _ =>
        destruct (op_rwr_aligned_any_nh lp m_vc bnp Ptrofs.zero b_dyn b_stat b_nc b_cam vstat_u nodes_u w_ref
                    x1 y1 z1 OCS_F32_150 sx_u sz_u _ _ _ Hcore Ho_zero12 Hnp_nc Hvb_nc_vc Hlen_u
                    Hsym_dyn Hsym_stat Hsym_nc Hsym_cam Lcam_vc Lnp0_v Lnp1_v Lnp2_v Hsx_u Hsz_u Hsxb_u Hszb_u
                    Ldyn_u_vc Lstat_u_vc Hlst_u_vc Hall_u_al (proj1 Hfx1) Hfyu (proj2 Hfx1) Hx1_b Hyu_b Hz1_b
                    Hnx_b Hnz_b (proj1 Hunit) Hfc_u)
          as (-> & Hu_u & dx_u & dz_u & Lu0 & Lu1 & Lu2 & Hfdx_u & Hfdz_u & Hd_gen) end.
      assert (HlenR : (INR (length nodes_u) <= 16)%R)
        by (replace 16%R with (INR 16) by (cbn; lra); apply le_INR; exact Hlen_u).
      split; [reflexivity | split; [exact Hu_u | exists dx_u, dz_u; repeat split; try assumption]].
      + unfold d_ref_xz, x1, z1 in *; rewrite Hny0 in Hfar_d, Hd_gen; lra.
      + destruct Hledge_disj as [Hz | Hle50]; [left; exact Hz | unfold off_ref, x1, y1, z1, y_eff_u in Hle50; exfalso; lra].
    - split; [reflexivity | split; [exact Hu_u | exists dx_u, dz_u; repeat split; try assumption]].
      + unfold d_ref_xz in *; rewrite Hny0 in Hd49; lra.
      + right; exists b_hit; reflexivity. }
  destruct Hu_res as (-> & Hu_u & dx_u & dz_u & Lu0 & Lu1 & Lu2 & Hfdx_u & Hfdz_u & Hd_u & Hledge_u).
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._upperWall _) _ _ _ _ |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Etempvar MS._t'1 _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He; cbn [set_opttemp] in He; rewrite PTree.gss in He; inv He end.
  (* 3. lowerWall = resolve_and_return_wall_collisions(nextPos, 30.0f, 50.0f) *)
  OpMarioStep.step_seq_na.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MS._t'2) _ _) (Sset MS._lowerWall _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'2) _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with He : eval_expr _ _ _ _ (Evar MS._resolve_and_return_wall_collisions _) _ |- _ => rewrite Hid_rwr in He end.
  aqb_resolve_call M._resolve_and_return_wall_collisions Hsym_rwr Hfd_rwr.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  ocs_eval_nextpos.
  ocs_inv_eexpr; ocs_clean_cast.
  match goal with Hfc_l : eval_funcall _ _ _ (Internal M.f_resolve_and_return_wall_collisions) [_; Vsingle ?o30; Vsingle ?r50] _ _ _ |- _ =>
    replace o30 with OCS_F32_30 in Hfc_l by (vm_compute; reflexivity);
    replace r50 with OCS_F32_50 in Hfc_l by (vm_compute; reflexivity) end.
  lazymatch goal with
  | Ha1 : Mem.alloc m _ _ = (?m1_, bnp),
    Ha2 : Mem.alloc ?m1_ _ _ = (?m2_, bcl),
    Ha3 : Mem.alloc ?m2_ _ _ = (m_al, bfl),
    Hfc_vc0 : eval_funcall _ _ m_al (Internal MU.f_vec3f_copy) _ _ m_vc _,
    Hfc_u0 : eval_funcall _ _ m_vc (Internal M.f_resolve_and_return_wall_collisions) [Vptr bnp Ptrofs.zero; Vsingle OCS_F32_150; Vsingle OCS_F32_50] _ ?mu_ _ |- _ =>
    cbn [sizeof] in Ha1, Ha2, Ha3;
    assert (Lu0_p : Mem.load Mfloat32 mu_ bnp 0 = Some (Vsingle dx_u))
      by (cbn [Mem.loadv] in Lu0; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Lu0 by (change Ptrofs.max_unsigned with 4294967295; lia); exact Lu0);
    assert (Lu2_p : Mem.load Mfloat32 mu_ bnp 8 = Some (Vsingle dz_u))
      by (cbn [Mem.loadv] in Lu2; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Lu2 by (change Ptrofs.max_unsigned with 4294967295; lia); exact Lu2);
    destruct (Hcell_l m1_ bnp m2_ bcl m_al bfl m_vc _ _ _ mu_ _ dx_u dz_u
                Ha1 Ha2 Ha3 Hfc_vc0 Hfc_u0 Lu0_p Lu2_p)
      as (Hdxu_b & Hdzu_b & nodes_l & sx_l & sz_l & vstat_l & Hlen_l & Hsx_l & Hsz_l & Hsxb_l & Hszb_l & Ldyn_l & Lstat_l & Hlst_l & Hall_l) end.
  match type of Hu_u with Mem.unchanged_on _ m_vc ?mu => rename mu into m_u end.
  assert (Hu_m_u : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_nc) m m_u).
  { eapply Mem.unchanged_on_trans;
      [eapply Mem.unchanged_on_implies; [exact Hu_m_vc | intros b _ [Hvb _] _; exact Hvb]
      | eapply Mem.unchanged_on_implies; [exact Hu_u | intros b _ [Hvb Hnc] _; split; [intros ->; exact (Hfr_np Hvb) | exact Hnc]]]. }
  assert (Hvb_nc_u : Mem.valid_block m_u b_nc) by (eapply Mem.valid_block_unchanged_on; [exact Hu_u | exact Hvb_nc_vc]).
  assert (Lcam_u : Mem.loadv Mint16signed m_u (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero))
    by (cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hu_m_u | intros; split; [eapply WCP.wcp_load_valid_block; exact Lcam | exact Hcam_nc] | exact Lcam]).
  assert (Ldyn_l_u : Mem.loadv Mptr m_u (Vptr b_dyn (Ptrofs.repr (384 * ((sz_l + 8192) / 1024) + 24 * ((sx_l + 8192) / 1024) + 16))) = Some Vnullptr)
    by (cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hu_m_u | intros; split; [eapply WCP.wcp_load_valid_block; exact Ldyn_l | exact Hdyn_nc] | exact Ldyn_l]).
  assert (Lstat_l_u : Mem.loadv Mptr m_u (Vptr b_stat (Ptrofs.repr (384 * ((sz_l + 8192) / 1024) + 24 * ((sx_l + 8192) / 1024) + 16))) = Some vstat_l)
    by (cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hu_m_u | intros; split; [eapply WCP.wcp_load_valid_block; exact Lstat_l | exact Hstat_nc] | exact Lstat_l]).
  assert (Hlst_l_u : forall b_cd, ~ Mem.valid_block m_u b_cd -> WCP.wall_node_list_in_mem m_u b_cd vstat_l nodes_l).
  { intros b_cd Hfr_cd.
    assert (Hfr_m : ~ Mem.valid_block m b_cd) by (intros Hv; exact (Hfr_cd (Mem.valid_block_unchanged_on _ _ _ _ Hu_m_u Hv))).
    eapply wall_node_list_unchanged_P; [exact Hu_m_u | | exact (Hlst_l b_cd Hfr_m)].
    intros b_sn b_s ws Hin; destruct (Hall_l _ _ _ Hin) as (_ & Hv1 & Hv2 & _ & _ & Hnc1 & Hnc2 & _); split; intros _; split; assumption. }
  assert (Hall_l_al : forall b_sn b_s ws, In (b_sn, b_s, ws) nodes_l -> MWC.wall_aligned_with_ref w_ref ws)
    by (intros ? ? ? Hin; exact (proj1 (Hall_l _ _ _ Hin))).
  match goal with Hfc_l : eval_funcall _ _ m_u (Internal M.f_resolve_and_return_wall_collisions) _ _ ?ml _ |- _ =>
    destruct (op_rwr_aligned_any_nh lp m_u bnp Ptrofs.zero b_dyn b_stat b_nc b_cam vstat_l nodes_l w_ref
                dx_u y1 dz_u OCS_F32_30 sx_l sz_l _ _ _ Hcore Ho_zero12 Hnp_nc Hvb_nc_u Hlen_l
                Hsym_dyn Hsym_stat Hsym_nc Hsym_cam Lcam_u Lu0 Lu1 Lu2 Hsx_l Hsz_l Hsxb_l Hszb_l
                Ldyn_l_u Lstat_l_u Hlst_l_u Hall_l_al Hfdx_u Hfyl Hfdz_u Hdxu_b Hyl_b Hdzu_b
                Hnx_b Hnz_b (proj1 Hunit) Hfc_l)
      as (-> & Hu_l & dx_l & dz_l & Ll0 & Ll1 & Ll2 & Hfdx_l & Hfdz_l & Hd_l_raw); rename ml into m_l end.
  assert (Hlen_l_R : (INR (length nodes_l) <= 16)%R)
    by (replace 16%R with (INR 16) by (cbn; lra); apply le_INR; exact Hlen_l).
  assert (Hd_l : (48 < d_ref_xz w_ref (f32_R dx_l) (f32_R dz_l))%R)
    by (unfold d_ref_xz in *; rewrite Hny0 in Hd_l_raw; lra).
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._lowerWall _) _ _ _ _ |- _ => inv Hs end.
  (* 4. find_floor + vec3f_find_ceil + find_water_level (pure/writes-only!) *)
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
  ocs_clean_cast.
  lazymatch goal with Hfc_ff : eval_funcall _ _ ?ml_cur (Internal SC.f_find_floor) _ _ ?mff _ |- _ =>
    rename ml_cur into m_l;
    destruct (CWS.op_find_floor_writes_only lp m_l _ _ _ bfl Ptrofs.zero _ mff _ Hcore Hfc_ff) as (-> & Hu_ff); rename mff into m_ff end.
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
  aqb_resolve_call M._vec3f_find_ceil Hsym_vfc Hfd_vfc.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  ocs_eval_nextpos.
  match goal with He : eval_expr _ _ _ _ (Etempvar MS._floorHeight _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He; rewrite PTree.gss in He; inv He end.
  match goal with He : eval_expr _ _ _ _ (Eaddrof (Evar MS._ceil _) _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end];
    match goal with Hl : eval_lvalue _ _ _ _ (Evar MS._ceil _) _ _ _ |- _ =>
      inv Hl; [rewrite PTree.gso in * by (intro H_; discriminate H_); rewrite PTree.gss in *;
               match goal with E : Some (?b1, _) = Some (?b2, _) |- _ => assert (b2 = b1) as -> by congruence; clear E end
              | rewrite PTree.gso in * by (intro H_; discriminate H_); rewrite PTree.gss in *; discriminate] end end.
  ocs_clean_cast.
  match goal with Hcs : sem_cast ?vv _ tfloat _ = Some _ |- _ =>
    is_var vv; cbn [typeof] in Hcs; destruct vv; cbn in Hcs; try (discriminate Hcs); inv Hcs end.
  match goal with Hfc_v : eval_funcall _ _ m_ff (Internal M.f_vec3f_find_ceil) [_; Vsingle ?fh_val; _] _ _ _ |- _ =>
    rename fh_val into fh end.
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
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'5) _ _) _ _ _ _ |- _ => inv Hc end.
  match goal with He : eval_expr _ _ _ _ (Evar MS._find_water_level _) _ |- _ => rewrite Hid_fwl in He end.
  aqb_resolve_call SC._find_water_level Hsym_fwl Hfd_fwl.
  match goal with Hfc_w : eval_funcall _ _ ?mv_cur (Internal SC.f_find_water_level) _ _ _ _ |- _ =>
    destruct (CWS.op_find_water_level_pure ge mv_cur _ _ _ _ Hfc_w) as [-> ->] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._waterLevel _) _ _ _ _ |- _ => inv Hs end.
  match type of Hu_vfc with Mem.unchanged_on _ m_ff ?mv_cur => rename mv_cur into m_vfc end.
  assert (Hu_m_l : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ ~ is_sc_counter_sym ge b) m m_l).
  { eapply Mem.unchanged_on_trans;
      [eapply Mem.unchanged_on_implies; [exact Hu_m_u | intros b _ [Hvb Hnsc] _; split; [exact Hvb | intros ->; exact (Hnsc (ex_intro _ SC._gNumCalls (conj Hsym_nc (or_introl eq_refl))))]] |].
    eapply Mem.unchanged_on_implies; [exact Hu_l | intros b _ [Hvb Hnsc] _; split; [intros ->; exact (Hfr_np Hvb) | intros ->; exact (Hnsc (ex_intro _ SC._gNumCalls (conj Hsym_nc (or_introl eq_refl))))]]. }
  assert (Hu_m_vfc : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ ~ is_sc_counter_sym ge b) m m_vfc).
  { assert (Hu_m_ff : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ ~ is_sc_counter_sym ge b) m m_ff).
    { eapply Mem.unchanged_on_trans; [exact Hu_m_l |].
      eapply Mem.unchanged_on_implies; [exact Hu_ff | intros b _ [Hvb Hnsc] _; split;
        [eapply Mem.valid_block_unchanged_on; [exact Hu_m_l | exact Hvb]
        | split; [intros ->; exact (Hfr_fl Hvb)
        | intros sym Hs; split; [intros ->; apply Hnsc; exists SC._gNumCalls; split; [exact Hs | left; reflexivity] | split; [intros ->; apply Hnsc; exists SC._gNumFindFloorMisses; split; [exact Hs | right; left; reflexivity] | intros ->; apply Hnsc; exists SC._gFindFloorIncludeSurfaceIntangible; split; [exact Hs | right; right; reflexivity]]]]]]. }
    eapply Mem.unchanged_on_trans; [exact Hu_m_ff |].
    eapply Mem.unchanged_on_implies; [exact Hu_vfc | intros b _ [Hvb Hnsc] _; split;
      [eapply Mem.valid_block_unchanged_on; [exact Hu_m_ff | exact Hvb]
      | split; [intros ->; exact (Hfr_cl Hvb)
      | intros id Hs ->; apply Hnsc; exists SC._gNumCalls; split; [exact Hs | left; reflexivity]]]]. }
  assert (Lnp0_5 : Mem.load Mfloat32 m_vfc bnp 0 = Some (Vsingle dx_l))
    by (eapply Mem.load_unchanged_on; [exact Hu_vfc | intros; split; [exact Hvb_np_ff | split; [exact (not_eq_sym Hcl_np) | intros id Hs; exact (proj1 (Hnp_gl id Hs))]] | exact Lnp0_ff]).
  assert (Lnp1_5 : Mem.load Mfloat32 m_vfc bnp 4 = Some (Vsingle y1))
    by (eapply Mem.load_unchanged_on; [exact Hu_vfc | intros; split; [exact Hvb_np_ff | split; [exact (not_eq_sym Hcl_np) | intros id Hs; exact (proj1 (Hnp_gl id Hs))]] | exact Lnp1_ff]).
  assert (Lnp2_5 : Mem.load Mfloat32 m_vfc bnp 8 = Some (Vsingle dz_l))
    by (eapply Mem.load_unchanged_on; [exact Hu_vfc | intros; split; [exact Hvb_np_ff | split; [exact (not_eq_sym Hcl_np) | intros id Hs; exact (proj1 (Hnp_gl id Hs))]] | exact Lnp2_ff]).
  (* 7. m->wall = NULL *)
  OpMarioStep.step_seq_na.
  match goal with Has : exec_stmt _ _ _ _ _ (Sassign (Efield _ MS._wall _) _) _ _ _ _ |- _ =>
    destruct OpMarioStep.ms_offsets_exact as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hwo & _);
    eapply (CSL.sl_exec_m_field_assign _ _ _ _ bm MS._wall (tptr (Tstruct MS._Surface noattr)) Mptr 96) in Has;
      [destruct Has as (-> & -> & _ & v_w & Hst_w)
      | exact Hce | cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss | exact Hwo | reflexivity | lia] end.
  pose proof (Mem.store_unchanged_on (fun b o => b <> bm \/ o < 96 \/ 100 <= o) _ _ _ _ _ _ Hst_w
                ltac:(intros i Hi [Hne | [Hlo | Hhi]]; [congruence | cbv [size_chunk Mptr Archi.ptr64] in Hi; lia | cbv [size_chunk Mptr Archi.ptr64] in Hi; lia])) as Hu_w.
  match type of Hu_w with Mem.unchanged_on _ _ ?mw_cur => rename mw_cur into m_w end.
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
  assert (Lnp0_w : Mem.load Mfloat32 m_w bnp 0 = Some (Vsingle dx_l))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros; left; exact Hnp_bm | exact Lnp0_5]).
  assert (Lnp1_w : Mem.load Mfloat32 m_w bnp 4 = Some (Vsingle y1))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros; left; exact Hnp_bm | exact Lnp1_5]).
  assert (Lnp2_w : Mem.load Mfloat32 m_w bnp 8 = Some (Vsingle dz_l))
    by (eapply Mem.load_unchanged_on; [exact Hu_w | intros; left; exact Hnp_bm | exact Lnp2_5]).
  (* 8. Delegate ALL 5 exit paths to `exec_air_qstep_body_cases`! *)
  match goal with Hrem : exec_stmt _ _ ?e_q ?le_q m_w ?s_rem ?tr _ ?m_end _ |- _ =>
    change s_rem with air_qstep_after_wall_null in Hrem;
    eapply (exec_air_qstep_body_cases lp e_q le_q m_w bm bnp bfl stepArg act px py pz vx vy vz dx_l y1 dz_l fh) in Hrem;
      [ destruct Hrem as (-> & Hu_body & _ & Hfl_ptr_cases & Hfl_bits & px' & py' & pz' & vy' & Lpx' & Lpy' & Lpz' & Lvy' & Hxz' & _ & _)
      | exact Hcore
      | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss
      | apply PTree.gss
      | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gempty
      | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gempty
      | exact Hnp_bm | exact Hfl_bm | exact Hvb_bm_w
      | cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss
      | cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss
      | cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss
      | destruct Hledge_u as [Hz | [b_hit ->]]; [left; exact Hz | right; exists b_hit; cbn [set_opttemp]; repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss]
      | exact Hpx_w | exact Hpy_w | exact Hpz_w | exact Hvx_w | exact Hvy_w | exact Hvz_w | exact Hact_w | exact Hnshell
      | exact Lnp0_w | exact Lnp1_w | exact Lnp2_w ];
    rename m_end into m_e end.
  repeat (rewrite E0_left in * || rewrite E0_right in *).
  (* 9. Free local stack variables (nextPos, ceil, floor) & assemble final postcondition *)
  lazymatch goal with Hfr_e : Mem.free_list m_e (blocks_of_env ge ?e_fr) = Some mq |- _ =>
    assert (Hu_e_all : Mem.unchanged_on (fun b o => Mem.valid_block m b /\ ~ is_sc_counter_sym ge b /\ (b <> bm \/ o < 4 \/ 116 <= o)) m_w m_e)
      by (eapply Mem.unchanged_on_implies; [exact Hu_body | intros b o (Hvb & Hnsc & Hrng) Hvb_w; split; [exact Hvb_w | unfold air_qstep_body_unch_pred; destruct Hrng as [Hne | Ho]; [left; exact Hne | right; lia]]]);
    assert (Hu_fr_m : Mem.unchanged_on (fun b o => Mem.valid_block m b /\ ~ is_sc_counter_sym ge b /\ (b <> bm \/ o < 4 \/ 116 <= o)) m mq);
    [ eapply CWS.alloc_free_fresh_unchanged_list with (e_in := empty_env) (m := m) (m_al := m_al) (vars := fn_vars MS.f_perform_air_quarter_step);
        [ intros id b0 ty0 Hg; rewrite PTree.gempty in Hg; discriminate Hg
        | exact Hal_copy
        | eapply Mem.unchanged_on_trans;
            [eapply Mem.unchanged_on_implies; [exact Hu_vc | intros b o (Hvb & _) Hvb_al; split; [exact Hvb_al | intros ->; exact (Hfr_np Hvb)]] |]
        | exact Hfr_e ];
      eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_u | intros b o (Hvb & Hnsc & _) _; split; [intros ->; exact (Hfr_np Hvb) | intros ->; exact (Hnsc (ex_intro _ SC._gNumCalls (conj Hsym_nc (or_introl eq_refl))))]] |];
      eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_l | intros b o (Hvb & Hnsc & _) _; split; [intros ->; exact (Hfr_np Hvb) | intros ->; exact (Hnsc (ex_intro _ SC._gNumCalls (conj Hsym_nc (or_introl eq_refl))))]] |];
      eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_ff | intros b o (Hvb & Hnsc & _) Hvb_l; split;
        [exact Hvb_l
        | split; [intros ->; exact (Hfr_fl Hvb)
        | intros sym Hs; split; [intros ->; apply Hnsc; exists SC._gNumCalls; split; [exact Hs | left; reflexivity] | split; [intros ->; apply Hnsc; exists SC._gNumFindFloorMisses; split; [exact Hs | right; left; reflexivity] | intros ->; apply Hnsc; exists SC._gFindFloorIncludeSurfaceIntangible; split; [exact Hs | right; right; reflexivity]]]]]] |];
      eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_vfc | intros b o (Hvb & Hnsc & _) Hvb_ff; split;
        [exact Hvb_ff
        | split; [intros ->; exact (Hfr_cl Hvb)
        | intros id Hs ->; apply Hnsc; exists SC._gNumCalls; split; [exact Hs | left; reflexivity]]]] |];
      eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_w | intros b o (_ & _ & Hrng) _; destruct Hrng as [Hne | Ho]; [left; exact Hne | right; lia]] | exact Hu_e_all]
    | assert (Hu_fr_only : Mem.unchanged_on (fun b _ => b = bm) m_e mq);
      [ assert (Hfr_l : forall b0 lo hi, In (b0, lo, hi) (blocks_of_env ge e_fr) -> b0 <> bm);
        [ intros b0 lo hi Hin ->;
          unfold blocks_of_env in Hin; apply list_in_map_inv in Hin as [[id [b1 ty1]] [Heq Hin_e]]; inv Heq;
          apply PTree.elements_complete in Hin_e;
          repeat (rewrite PTree.gsspec in Hin_e; destruct (peq _ _);
            [inv Hin_e; first [exact (Hfr_fl Hvb_bm) | exact (Hfr_cl Hvb_bm) | exact (Hfr_np Hvb_bm)] |]);
          rewrite PTree.gempty in Hin_e; discriminate Hin_e
        | eapply free_list_unchanged_P; [intros b0 lo hi Hin _ Heq; exact (Hfr_l _ _ _ Hin Heq) | exact Hfr_e] ]
      | ] ] end.
  split; [reflexivity | split; [eapply Mem.valid_block_unchanged_on; [exact Hu_fr_only | eapply Mem.valid_block_unchanged_on; [exact Hu_body | exact Hvb_bm_w]] |]].
  split; [exact Hu_fr_m |].
  split; [eapply Mem.load_unchanged_on; [exact Hu_fr_only | intros; reflexivity | eapply Mem.load_unchanged_on; [exact Hu_body | intros i Hi; cbn in Hi; split; [exact Hvb_bm_w | unfold air_qstep_body_unch_pred; right; lia] | exact Hact_w]] |].
  split; [eapply Mem.load_unchanged_on; [exact Hu_fr_only | intros; reflexivity | eapply Mem.load_unchanged_on; [exact Hu_body | intros i Hi; cbn in Hi; split; [exact Hvb_bm_w | unfold air_qstep_body_unch_pred; right; lia] | exact Hvx_w]] |].
  split; [eapply Mem.load_unchanged_on; [exact Hu_fr_only | intros; reflexivity | eapply Mem.load_unchanged_on; [exact Hu_body | intros i Hi; cbn in Hi; split; [exact Hvb_bm_w | unfold air_qstep_body_unch_pred; right; lia] | exact Hvz_w]] |].
  split.
  - intros fl0 Hfl0.
    assert (Hfl0_w : Mem.load Mint32 m_w bm 4 = Some (Vint fl0))
      by (eapply Mem.load_unchanged_on; [exact Hu_w | intros i Hi; cbn in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_m_vfc | intros; split; assumption | exact Hfl0]]).
    destruct (Hfl_bits fl0 Hfl0_w) as [fl' Hfl'].
    exists fl'; eapply Mem.load_unchanged_on; [exact Hu_fr_only | intros; reflexivity | exact Hfl'].
  - split.
    + destruct Hfl_ptr_cases as [Hu_fl_e | (v_fl & Lfl_w & Hvfl_nn & Lfl_e)].
      * left; eapply Mem.unchanged_on_trans;
          [eapply Mem.unchanged_on_implies; [exact Hu_m_vfc | intros b o [-> _] _; split; assumption] |].
        eapply Mem.unchanged_on_trans;
          [eapply Mem.unchanged_on_implies; [exact Hu_w | intros b o [-> Ho] _; right; lia] |].
        eapply Mem.unchanged_on_trans; [exact Hu_fl_e | eapply Mem.unchanged_on_implies; [exact Hu_fr_only | intros b o [-> _] _; reflexivity]].
      * right.
        assert (Hvb_bfl_ff : Mem.valid_block m_ff bfl).
        { eapply Mem.valid_block_unchanged_on; [exact Hu_ff | eapply Mem.valid_block_unchanged_on; [exact Hu_l |
          eapply Mem.valid_block_unchanged_on; [exact Hu_u | eapply Mem.valid_block_unchanged_on; [exact Hu_vc |]]]].
          lazymatch goal with Ha3 : Mem.alloc _ _ _ = (m_al, bfl) |- _ => eapply Mem.valid_new_block; exact Ha3 end. }
        assert (Hu_ff_w_bfl : Mem.unchanged_on (fun b _ => b = bfl) m_ff m_w).
        { eapply Mem.unchanged_on_trans;
            [eapply Mem.unchanged_on_implies; [exact Hu_vfc | intros b0 o0 Hb _; subst b0; split; [exact Hvb_bfl_ff | split; [exact Hfl_cl | exact Hfl_gl]]]
            | eapply Mem.unchanged_on_implies; [exact Hu_w | intros b0 o0 Hb _; subst b0; left; exact Hfl_bm]]. }
        assert (Lfl_ff : Mem.load Mptr m_ff bfl 0 = Some v_fl).
        { destruct (Mem.load Mptr m_ff bfl 0) as [v0_ff|] eqn:E0_ff.
          - pose proof (Mem.load_unchanged_on _ _ _ Mptr bfl 0 _ Hu_ff_w_bfl (fun _ _ => eq_refl) E0_ff) as E1_ff.
            rewrite Lfl_w in E1_ff; inv E1_ff; reflexivity.
          - exfalso.
            assert (Hva_w : Mem.valid_access m_w Mptr bfl 0 Readable) by (eapply Mem.load_valid_access; exact Lfl_w).
            assert (Hva_ff : Mem.valid_access m_ff Mptr bfl 0 Readable).
            { split; [intros o Ho; eapply Mem.perm_unchanged_on_2; [exact Hu_ff_w_bfl | exact eq_refl | exact Hvb_bfl_ff | exact (proj1 Hva_w o Ho)]
                     | exact (proj2 Hva_w)]. }
            destruct (Mem.valid_access_load _ _ _ _ Hva_ff) as [vx_ff Hx_ff]; rewrite E0_ff in Hx_ff; discriminate Hx_ff. }
        lazymatch goal with Hfc_ff : eval_funcall _ _ m_l (Internal SC.f_find_floor) [?vx_f; ?vy_f; ?vz_f; Vptr bfl Ptrofs.zero] ?t_ff m_ff ?v_ff |- _ =>
          exists m_l, vx_f, vy_f, vz_f, bfl, t_ff, m_ff, v_ff, v_fl;
          split; [exact Hfr_fl
                 | split; [eapply Mem.valid_block_unchanged_on; [exact Hu_l | eapply Mem.valid_block_unchanged_on; [exact Hu_u | eapply Mem.valid_block_unchanged_on; [exact Hu_vc | lazymatch goal with Ha3 : Mem.alloc _ _ _ = (m_al, bfl) |- _ => eapply Mem.valid_new_block; exact Ha3 end]]]
                 | split; [eapply Mem.unchanged_on_implies; [exact Hu_m_l | intros b0 _ (Hvb & _ & Hnsc) _; split; assumption]
                 | split; [exact Hfc_ff
                 | split; [exact Lfl_ff
                 | split; [exact Hvfl_nn
                 | eapply Mem.load_unchanged_on; [exact Hu_fr_only | intros; reflexivity | exact Lfl_e]]]]]]] end.
    + split; [exists vy'; eapply Mem.load_unchanged_on; [exact Hu_fr_only | intros; reflexivity | exact Lvy'] |].
      exists px', py', pz'; repeat split;
        try (eapply Mem.load_unchanged_on; [exact Hu_fr_only | intros; reflexivity | assumption]).
      destruct Hxz' as [[-> ->] | [-> ->]]; [left; split; reflexivity | right; repeat split; assumption].
Qed.

(* ======================================================================= *)
(* 2. Full `ClightBigstep` `MS.f_perform_air_step` Outdoors Bay Seal       *)
(*    (Directly Instantiates `OpClightAirStepLoop` + `OpJRBGlueDischarge`) *)
(* ======================================================================= *)

(** Execution-scoped reachability relation for the 0..3 quarter-step states
    actually produced inside `MS.f_perform_air_step` starting from `m0`. *)
Inductive air_qstep_reachable
  (ge : genv) (bm : block) (stepArg : int) (m0 : mem) : Z -> mem -> Prop :=
| aqr_zero : air_qstep_reachable ge bm stepArg m0 0 m0
| aqr_prelude : forall k m m1 b_ip,
    0 <= k < 4 ->
    air_qstep_reachable ge bm stepArg m0 k m ->
    b_ip <> bm ->
    ~ Mem.valid_block m0 b_ip ->
    Mem.unchanged_on (fun b o => Mem.valid_block m b /\ b <> b_ip /\ (b <> bm \/ o < 96 \/ 100 <= o)) m m1 ->
    air_qstep_reachable ge bm stepArg m0 k m1
| aqr_step : forall k m m1 b_ip px py pz vx vy vz tq mq vq,
    0 <= k < 4 ->
    air_qstep_reachable ge bm stepArg m0 k m ->
    b_ip <> bm ->
    ~ Mem.valid_block m0 b_ip ->
    Mem.load Mfloat32 m bm 60 = Some (Vsingle px) ->
    Mem.load Mfloat32 m bm 64 = Some (Vsingle py) ->
    Mem.load Mfloat32 m bm 68 = Some (Vsingle pz) ->
    Mem.load Mfloat32 m bm 72 = Some (Vsingle vx) ->
    Mem.load Mfloat32 m bm 76 = Some (Vsingle vy) ->
    Mem.load Mfloat32 m bm 80 = Some (Vsingle vz) ->
    Mem.load Mfloat32 m1 b_ip 0 = Some (Vsingle (OpMarioStep.f32_air_intended px vx)) ->
    Mem.load Mfloat32 m1 b_ip 4 = Some (Vsingle (OpMarioStep.f32_air_intended py vy)) ->
    Mem.load Mfloat32 m1 b_ip 8 = Some (Vsingle (OpMarioStep.f32_air_intended pz vz)) ->
    Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_ip) m m1 ->
    eval_funcall function_entry2 ge m1 (Internal MS.f_perform_air_quarter_step)
      [Vptr bm Ptrofs.zero; Vptr b_ip Ptrofs.zero; Vint stepArg] tq mq vq ->
    air_qstep_reachable ge bm stepArg m0 (k + 1) mq.

Theorem op_clight_outdoors_air_step_derives_bay_seal :
  forall lp m0 bm b_dyn b_stat b_nc b_cam b_o bfl0 o_fl0 ft0 stepArg w_ref
         px0 py0 pz0 vx0 vy0 vz0 act inp fl0 t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    let ge := globalenv lp in
    Ple (Genv.genv_next ge) (Mem.nextblock m0) ->
    Mem.valid_block m0 bm ->
    ~ is_sc_counter_sym ge bm ->
    Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol ge SC._gStaticSurfacePartition = Some b_stat ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
    Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
    b_cam <> bm -> ~ is_sc_counter_sym ge b_cam ->
    Mem.loadv Mint16signed m0 (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
    Mem.load Mptr m0 bm 136 = Some (Vptr b_o Ptrofs.zero) ->
    b_o <> bm -> Mem.valid_block m0 b_o ->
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
    Int.and act (Int.repr 65536) = Int.zero ->
    (* Non-special airborne action + 0xA (`INPUT_A_DOWN = 0`) -> default gravity *)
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
    north_cliff_ref_wall_ok w_ref ->
    f32_fin px0 -> f32_fin pz0 -> f32_fin vx0 -> f32_fin vz0 ->
    (f32_R vx0 * f32_R vx0 + f32_R vz0 * f32_R vz0 < 120 * 120)%R ->
    (48 <= d_ref_xz w_ref (f32_R px0) (f32_R pz0))%R ->
    (* Execution-scoped `find_floor` non-wind surface validity on memories agreeing with `m0` *)
    (forall m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff,
       ~ Mem.valid_block m0 b_pf ->
       Mem.valid_block m_ff b_pf ->
       Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ is_sc_counter_sym ge b) m0 m_ff ->
       eval_funcall function_entry2 ge m_ff (Internal SC.f_find_floor)
         [vx_f; vy_f; vz_f; Vptr b_pf Ptrofs.zero] t_ff m_ff' v_ff ->
       Mem.load Mptr m_ff' b_pf 0 = Some Vnullptr \/
       exists b_fl o_fl ft,
         Mem.load Mptr m_ff' b_pf 0 = Some (Vptr b_fl o_fl) /\
         0 <= Ptrofs.unsigned o_fl <= 1000000 /\
         b_fl <> bm /\ Mem.valid_block m0 b_fl /\ ~ is_sc_counter_sym ge b_fl /\
         Mem.load Mint16signed m0 b_fl (Ptrofs.unsigned o_fl) = Some (Vint ft) /\
         Int.signed ft <> 56) ->
    (* Execution-scoped per-quarter-step spatial partition & wall-bounds condition *)
    (forall k m m_ip b_ip px py pz vy,
       0 <= k < 4 ->
       air_qstep_reachable ge bm stepArg m0 k m ->
       b_ip <> bm -> ~ Mem.valid_block m0 b_ip ->
       Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_ip) m m_ip ->
       Mem.load Mfloat32 m bm 60 = Some (Vsingle px) ->
       Mem.load Mfloat32 m bm 64 = Some (Vsingle py) ->
       Mem.load Mfloat32 m bm 68 = Some (Vsingle pz) ->
       Mem.load Mfloat32 m bm 76 = Some (Vsingle vy) ->
       Mem.load Mfloat32 m_ip b_ip 0 = Some (Vsingle (OpMarioStep.f32_air_intended px vx0)) ->
       Mem.load Mfloat32 m_ip b_ip 4 = Some (Vsingle (OpMarioStep.f32_air_intended py vy)) ->
       Mem.load Mfloat32 m_ip b_ip 8 = Some (Vsingle (OpMarioStep.f32_air_intended pz vz0)) ->
       let x1 := OpMarioStep.f32_air_intended px vx0 in
       let y1 := OpMarioStep.f32_air_intended py vy in
       let z1 := OpMarioStep.f32_air_intended pz vz0 in
       let y_eff_u := Float32.add y1 OCS_F32_150 in
       let y_eff_l := Float32.add y1 OCS_F32_30 in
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
          north_cliff_cell_bundle lp m_ip bm b_dyn b_stat b_nc w_ref x1 z1 nodes_u /\
          (exists b_sn_r b_s_r, In (b_sn_r, b_s_r, w_ref) nodes_u)) /\
       (forall m_a1 bnp m_a2 bcl m_a3 bfl m_vc t_c v_c tu mu vu dx_u dz_u,
          Mem.alloc m_ip 0 12 = (m_a1, bnp) ->
          Mem.alloc m_a1 0 4 = (m_a2, bcl) ->
          Mem.alloc m_a2 0 4 = (m_a3, bfl) ->
          eval_funcall function_entry2 ge m_a3 (Internal MU.f_vec3f_copy)
            [Vptr bnp Ptrofs.zero; Vptr b_ip Ptrofs.zero] t_c m_vc v_c ->
          eval_funcall function_entry2 ge m_vc (Internal M.f_resolve_and_return_wall_collisions)
            [Vptr bnp Ptrofs.zero; Vsingle OCS_F32_150; Vsingle OCS_F32_50] tu mu vu ->
          Mem.load Mfloat32 mu bnp 0 = Some (Vsingle dx_u) ->
          Mem.load Mfloat32 mu bnp 8 = Some (Vsingle dz_u) ->
          (Rabs (f32_R dx_u) <= 8192)%R /\ (Rabs (f32_R dz_u) <= 8192)%R /\
          exists nodes_l, north_cliff_cell_bundle lp m_ip bm b_dyn b_stat b_nc w_ref dx_u dz_u nodes_l)) ->
    eval_funcall function_entry2 ge m0 (Internal MS.f_perform_air_step)
      [Vptr bm Ptrofs.zero; Vint stepArg] t m' vres ->
    exists px' py' pz',
      Mem.load Mfloat32 m' bm 60 = Some (Vsingle px') /\
      Mem.load Mfloat32 m' bm 64 = Some (Vsingle py') /\
      Mem.load Mfloat32 m' bm 68 = Some (Vsingle pz') /\
      f32_fin px' /\ f32_fin pz' /\
      (48 <= d_ref_xz w_ref (f32_R px') (f32_R pz'))%R /\
      ((-4270 <= f32_R px' <= 7435)%R ->
       (Rabs (d_ref_xz w_ref (f32_R px') (f32_R pz') -
              OpNorthCliffWallSeal.tri_signed_dist_R
                (OpJRBGlueDischarge.north_cliff_active_facet_tri (f32_R px'))
                (f32_R px') (f32_R py') (f32_R pz')) <= 1)%R ->
       (-669 <= f32_R pz')%R /\ (-907 < f32_R pz')%R).
Proof.
  intros lp m0 bm b_dyn b_stat b_nc b_cam b_o bfl0 o_fl0 ft0 stepArg w_ref
    px0 py0 pz0 vx0 vy0 vz0 act inp fl0 t m' vres
    Hcore ge Hnb_ge Hvb_bm0 Hbm_nsc Hsym_dyn Hsym_stat Hsym_nc Hsym_cam
    Hcam_ne Hcam_nsc Lcam0 Hmo0 Hbo_ne Hvbo0 Hflp0 Hofl0 Hfl0_ne Hvbfl0 Hfl0_nsc Lft0 Hft0_ne
    Hpx0 Hpy0 Hpz0 Hvx0 Hvy0 Hvz0 Hact0 Hinp0 Hfl0 Hnshell
    Hnfly Hn1 Hn2 Hn3 Hn4 Hn5 Hn6 Hn7 Hn8 Hmw Hcj HnoA
    Hwref Hfpx0 Hfpz0 Hfvx0 Hfvz0 Hv_sq Hd0 Hff_valid Hcell_step Hfc.
  set (P := fun (k : Z) (m : mem) =>
    Ple (Genv.genv_next ge) (Mem.nextblock m) /\
    Mem.valid_block m bm /\
    air_qstep_reachable ge bm stepArg m0 k m /\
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
    exists px py pz vy,
      Mem.load Mfloat32 m bm 60 = Some (Vsingle px) /\
      Mem.load Mfloat32 m bm 64 = Some (Vsingle py) /\
      Mem.load Mfloat32 m bm 68 = Some (Vsingle pz) /\
      Mem.load Mfloat32 m bm 76 = Some (Vsingle vy) /\
      f32_fin px /\ f32_fin pz /\ (48 <= d_ref_xz w_ref (f32_R px) (f32_R pz))%R).
  set (Qgrav := fun (m_l m_g : mem) =>
    Mem.unchanged_on (fun b ofs => b = bm /\ (60 <= ofs < 72 \/ 104 <= ofs < 108 \/ 136 <= ofs < 140)) m_l m_g).
  assert (HP0 : P 0 m0).
  { split; [exact Hnb_ge | split; [exact Hvb_bm0 | split; [exact (aqr_zero ge bm stepArg m0) |
    split; [apply Mem.unchanged_on_refl | split; [exact Hmo0 |
    split; [exists bfl0, o_fl0, ft0; repeat split; try assumption; lia |
    split; [exact Hact0 | split; [exact Hinp0 | split; [exists fl0; exact Hfl0 |
    split; [exact Hvx0 | split; [exact Hvz0 |
    exists px0, py0, pz0, vy0; repeat split; assumption]]]]]]]]]]]. }
  destruct (CAL.op_clight_perform_air_step_loop_inv lp P Qgrav m0 bm stepArg t m' vres Hcore Hvb_bm0 HP0)
    as (j & m_l & m_g & _ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & px_l & py_l & pz_l & vy_l & Lpx_l & Lpy_l & Lpz_l & Lvy_l & Hfpx_l & Hfpz_l & Hd_l) & HQg & Hu_end).
  - intros k m m1 b_ip Hk Hbip Hbip_fr Hu (Hnb & Hvb & Haqr & Hu0 & Hmo & (b_fl & o_fl & ft & Hflp & Hofl & Hfl_ne & Hvbfl & Hfl_nsc & Lft & Hft_ne) & Ha & Hinp & [fl Hfl] & Hvx & Hvz & px & py & pz & vy & Hpx & Hpy & Hpz & Hvy & Hfx & Hfz & Hd).
    assert (Hu_bm : Mem.unchanged_on (fun b o => b = bm /\ (o < 96 \/ 100 <= o)) m m1)
      by (eapply Mem.unchanged_on_implies; [exact Hu | intros b o [-> Ho] _; split; [exact Hvb | split; [exact (not_eq_sym Hbip) | right; exact Ho]]]).
    split; [eapply Ple_trans; [exact Hnb | exact (Mem.unchanged_on_nextblock _ _ _ Hu)] |].
    split; [eapply Mem.valid_block_unchanged_on; [exact Hu_bm | exact Hvb] |].
    split; [eapply aqr_prelude; [exact Hk | exact Haqr | exact Hbip | exact Hbip_fr | exact Hu] |].
    split; [eapply Mem.unchanged_on_trans; [exact Hu0 | eapply Mem.unchanged_on_implies; [exact Hu | intros b0 o0 (Hv0 & Hne & _) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu0 | exact Hv0] | split; [intros Heq; subst b0; exact (Hbip_fr Hv0) | left; exact Hne]]]] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_bm | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; split; [reflexivity | lia] | exact Hmo] |].
    split; [exists b_fl, o_fl, ft; repeat split; try assumption; try lia; eapply Mem.load_unchanged_on; [exact Hu_bm | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; split; [reflexivity | lia] | exact Hflp] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_bm | intros i Hi; cbn in Hi; split; [reflexivity | lia] | exact Ha] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_bm | intros i Hi; cbn in Hi; split; [reflexivity | lia] | exact Hinp] |].
    split; [exists fl; eapply Mem.load_unchanged_on; [exact Hu_bm | intros i Hi; cbn in Hi; split; [reflexivity | lia] | exact Hfl] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_bm | intros i Hi; cbn in Hi; split; [reflexivity | lia] | exact Hvx] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_bm | intros i Hi; cbn in Hi; split; [reflexivity | lia] | exact Hvz] |].
    exists px, py, pz, vy; repeat split; try assumption;
      (eapply Mem.load_unchanged_on; [exact Hu_bm | intros i Hi; cbn in Hi; split; [reflexivity | lia] | assumption]).
  - intros k m _ (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hvx & Hvz & px & py & pz & vy & Hpx & Hpy & Hpz & Hvy & _).
    exists px, py, pz, vx0, vy, vz0; repeat split; assumption.
  - intros k m m_ip b_ip px py pz vx vy vz tq mq vq Hk Hbip Hbip_fr
           (Hnb & Hvb & Haqr & Hu0 & Hmo & (b_fl & o_fl & ft & Hflp & Hofl & Hfl_ne & Hvbfl & Hfl_nsc & Lft & Hft_ne) & Ha & Hinp & [fl Hfl] & Hvx & Hvz & px' & py' & pz' & vy' & Hpx' & Hpy' & Hpz' & Hvy' & Hfx & Hfz & Hd)
           Hpx Hpy Hpz Hvx_e Hvy_e Hvz_e Hip0 Hip1 Hip2 Hu_ip Hfcq.
    assert (px' = px) as -> by congruence; assert (py' = py) as -> by congruence; assert (pz' = pz) as -> by congruence;
    assert (vx = vx0) as -> by congruence; assert (vz = vz0) as -> by congruence.
    assert (Hnb_ip : Ple (Genv.genv_next ge) (Mem.nextblock m_ip))
      by (eapply Ple_trans; [exact Hnb | exact (Mem.unchanged_on_nextblock _ _ _ Hu_ip)]).
    assert (Hvb_bm_ip : Mem.valid_block m_ip bm) by (eapply Mem.valid_block_unchanged_on; [exact Hu_ip | exact Hvb]).
    assert (Hvb_ip : Mem.valid_block m_ip b_ip)
      by (eapply Mem.load_valid_access in Hip0 as [Hp _]; eapply Mem.perm_valid_block; exact (Hp 0 ltac:(cbn; lia))).
    assert (Hvb_nc_ip : Mem.valid_block m_ip b_nc)
      by (unfold Mem.valid_block; eapply Plt_Ple_trans; [eapply Genv.genv_symb_range; exact Hsym_nc | exact Hnb_ip]).
    assert (Hpx_ip : Mem.load Mfloat32 m_ip bm 60 = Some (Vsingle px))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hpx']).
    assert (Hpy_ip : Mem.load Mfloat32 m_ip bm 64 = Some (Vsingle py))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hpy']).
    assert (Hpz_ip : Mem.load Mfloat32 m_ip bm 68 = Some (Vsingle pz))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hpz']).
    assert (Hvx_ip : Mem.load Mfloat32 m_ip bm 72 = Some (Vsingle vx0))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hvx]).
    assert (Hvy_ip : Mem.load Mfloat32 m_ip bm 76 = Some (Vsingle vy))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hvy_e]).
    assert (Hvz_ip : Mem.load Mfloat32 m_ip bm 80 = Some (Vsingle vz0))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hvz]).
    assert (Ha_ip : Mem.load Mint32 m_ip bm 12 = Some (Vint act))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Ha]).
    assert (Hinp_ip : Mem.load Mint16unsigned m_ip bm 2 = Some (Vint inp))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hinp]).
    assert (Hfl_ip : Mem.load Mint32 m_ip bm 4 = Some (Vint fl))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hfl]).
    assert (Hmo_ip : Mem.load Mptr m_ip bm 136 = Some (Vptr b_o Ptrofs.zero))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hmo]).
    assert (Hflp_ip : Mem.load Mptr m_ip bm 104 = Some (Vptr b_fl o_fl))
      by (eapply Mem.load_unchanged_on; [exact Hu_ip | intros; split; [exact Hvb | exact (not_eq_sym Hbip)] | exact Hflp]).
    assert (Hu0_ip : Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ is_sc_counter_sym ge b) m0 m_ip).
    { eapply Mem.unchanged_on_trans;
        [exact Hu0
        | eapply Mem.unchanged_on_implies; [exact Hu_ip | intros b0 _ (Hv0 & _ & _) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu0 | exact Hv0] | intros Heq; subst b0; exact (Hbip_fr Hv0)]]]. }
    assert (Lcam_ip : Mem.loadv Mint16signed m_ip (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero)).
    { cbn [Mem.loadv] in *.
      eapply Mem.load_unchanged_on; [exact Hu0_ip | intros; split; [eapply WCP.wcp_load_valid_block; exact Lcam0 | split; [exact Hcam_ne | exact Hcam_nsc]] | exact Lcam0]. }
    destruct (Hcell_step k m m_ip b_ip px py pz vy Hk Haqr Hbip Hbip_fr Hu_ip
                Hpx' Hpy' Hpz' Hvy_e Hip0 Hip1 Hip2)
      as (Hpx_b & Hpz_b & Hx1_b & Hz1_b & Hfyu & Hfyl & Hyu_b & Hyl_b & Hyl_u & Hyu_u & Hproj & Hledge &
          (nodes_u & Hbund_u & Href_in) & Hcell_l).
    destruct (op_clight_air_qstep_wires_multi_corner_seal lp m_ip bm b_ip b_dyn b_stat b_nc b_cam stepArg w_ref
                px py pz vx0 vy vz0 act nodes_u tq mq vq Hcore Hnb_ip Hbip Hvb_bm_ip Hvb_ip Hvb_nc_ip Hbm_nsc
                Hsym_dyn Hsym_stat Hsym_nc Hsym_cam Lcam_ip Hpx_ip Hpy_ip Hpz_ip Hvx_ip Hvy_ip Hvz_ip Ha_ip Hnshell
                Hip0 Hip1 Hip2 Hwref Hbund_u Href_in Hcell_l Hfx Hfz Hfvx0 Hfvz0 Hfyu Hfyl Hpx_b Hpz_b Hv_sq
                Hx1_b Hz1_b Hyu_b Hyl_b ltac:(lra) Hyl_u Hyu_u Hproj Hledge Hfcq)
      as (_ & Hvb_q & Hu_q & Ha_q & Hvx_q & Hvz_q & Hfl_bits_q & Hfl_ptr_q & [vy_q Hvy_q] & px_q & py_q & pz_q & Hpx_q & Hpy_q & Hpz_q & Hdisj).
    split; [| exact Hvb_q].
    split; [eapply Ple_trans; [exact Hnb_ip | exact (Mem.unchanged_on_nextblock _ _ _ Hu_q)] |].
    split; [exact Hvb_q |].
    split; [eapply aqr_step; [exact Hk | exact Haqr | exact Hbip | exact Hbip_fr | exact Hpx' | exact Hpy' | exact Hpz' | exact Hvx | exact Hvy_e | exact Hvz | exact Hip0 | exact Hip1 | exact Hip2 | exact Hu_ip | exact Hfcq] |].
    split; [eapply Mem.unchanged_on_trans; [exact Hu0_ip | eapply Mem.unchanged_on_implies; [exact Hu_q | intros b0 o0 (Hv0 & Hne & Hnsc) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu0_ip | exact Hv0] | split; [exact Hnsc | left; exact Hne]]]] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_q | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; split; [exact Hvb_bm_ip | split; [exact Hbm_nsc | right; right; lia]] | exact Hmo_ip] |].
    split.
    + destruct Hfl_ptr_q as [Hu_fl_q | (m_ff & vx_f & vy_f & vz_f & b_pf & t_ff & m_ff' & v_ff & v_fl & Hfr_pf & Hvb_pf & Hu_ip_ff & Hfc_ff & Lfl_ff & Hvfl_nn & Lfl_q)].
      * exists b_fl, o_fl, ft; repeat split; try assumption; try lia;
          eapply Mem.load_unchanged_on; [exact Hu_fl_q | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; split; [reflexivity | lia] | exact Hflp_ip].
      * assert (Hu0_ff : Mem.unchanged_on (fun b _ => Mem.valid_block m0 b /\ b <> bm /\ ~ is_sc_counter_sym ge b) m0 m_ff).
        { eapply Mem.unchanged_on_trans; [exact Hu0_ip |].
          eapply Mem.unchanged_on_implies; [exact Hu_ip_ff | intros b _ (Hv0 & Hne & Hnsc) _; split; [eapply Mem.valid_block_unchanged_on; [exact Hu0_ip | exact Hv0] | split; assumption]]. }
        assert (Hfr_pf0 : ~ Mem.valid_block m0 b_pf)
          by (intros Hv0; apply Hfr_pf; eapply Mem.valid_block_unchanged_on; [exact Hu0_ip | exact Hv0]).
        destruct (Hff_valid m_ff vx_f vy_f vz_f b_pf t_ff m_ff' v_ff Hfr_pf0 Hvb_pf Hu0_ff Hfc_ff)
          as [Hnull | (b_fl' & o_fl' & ft' & Lptr' & Hofl' & Hne' & Hvb' & Hnsc' & Lft' & Hft_ne')].
        -- exfalso; apply Hvfl_nn; congruence.
        -- rewrite Lptr' in Lfl_ff; inv Lfl_ff; cbv [Val.load_result Mptr Archi.ptr64] in Lfl_q.
           exists b_fl', o_fl', ft'; repeat split; try assumption; lia.
    + split; [exact Ha_q |].
      split; [eapply Mem.load_unchanged_on; [exact Hu_q | intros i Hi; cbn in Hi; split; [exact Hvb_bm_ip | split; [exact Hbm_nsc | right; left; lia]] | exact Hinp_ip] |].
      split; [exact (Hfl_bits_q fl Hfl_ip) |].
      split; [exact Hvx_q | split; [exact Hvz_q |]].
      exists px_q, py_q, pz_q, vy_q; repeat split; try assumption;
        destruct Hdisj as [[-> ->] | (Hfxq & Hfzq & Hdq)]; try assumption; lra.
  - intros j m_l _ (Hnb & Hvb & _ & Hu0 & Hmo & (b_fl & o_fl & ft & Hflp & Hofl & Hfl_ne & Hvbfl & Hfl_nsc & Lft & Hft_ne) & _ & _ & _ & _ & _ & px & py & pz & _ & Hpx & Hpy & Hpz & _).
    exists b_o, px, py, pz; repeat split; try assumption.
    + eapply Mem.valid_block_unchanged_on; [exact Hu0 | exact Hvbo0].
    + exists b_fl, o_fl, ft; repeat split; try assumption; [lia | lia | eapply Mem.load_unchanged_on; [exact Hu0 | intros; split; [exact Hvbfl | split; assumption] | exact Lft] | left; exact Hfl_ne].
  - intros j m_l m_pre _ (Hnb & Hvb & _ & _ & _ & _ & Ha & Hinp & [fl Hfl] & _ & _ & _ & _ & _ & vy & _ & _ & _ & Hvy & _) Hu_pre.
    assert (Hdg : CAL.default_grav_ok m_l bm vy)
      by (exists act, fl, inp; repeat split; try assumption; [left; exact Hcj | right; exact HnoA]).
    destruct (CAL.op_clight_air_step_default_gravity_bridge lp m_l m_pre bm vy Hcore Hdg Hu_pre) as [Hgc Hgf].
    split; [intros t_g m_g v_g Hfcg; destruct (Hgc _ _ _ Hfcg) as [[_ Hu_lg] [Hu_pg Hflg]]; split; [exact Hu_lg | split; [exact Hu_pg | exact Hflg]]
           | intros Hfly; exact (proj2 (Hgf Hfly))].
  - exact Hfc.
  - exists px_l, py_l, pz_l.
    assert (Hu_lm : Mem.unchanged_on (fun b o => b = bm /\ 60 <= o < 72) m_l m').
    { eapply Mem.unchanged_on_trans;
        [eapply Mem.unchanged_on_implies; [exact HQg | intros b o [-> Ho] _; split; [reflexivity | left; exact Ho]]
        | eapply Mem.unchanged_on_implies; [exact Hu_end | intros b o [-> _] _; reflexivity]]. }
    split; [eapply Mem.load_unchanged_on; [exact Hu_lm | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Lpx_l] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_lm | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Lpy_l] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_lm | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Lpz_l] |].
    split; [exact Hfpx_l | split; [exact Hfpz_l | split; [exact Hd_l |]]].
    intros Hx_rng Herr.
    apply (OpJRBGlueDischarge.north_cliff_facet_ge0_implies_z_ge_neg669 (f32_R px_l) (f32_R py_l) (f32_R pz_l) Hx_rng).
    unfold Rabs in Herr; destruct (Rcase_abs _); lra.
Qed.

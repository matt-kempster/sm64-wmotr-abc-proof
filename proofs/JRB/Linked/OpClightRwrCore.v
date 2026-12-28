(* ======================================================================= *)
(*  OpClightRwrCore.v                                                      *)
(*                                                                         *)
(*  Shared `ClightBigstep` `resolve_and_return_wall_collisions` Core for   *)
(*  `OutdoorsBay` & `OceanCave` over `JRBLinkCore.jrb_linked_core lp`:     *)
(*    1. `exec_rwr_with_fwc_spec_any_nh`: general `nhits >= 0` driver.     *)
(*    2. `op_rwr_aligned_any_nh`: aligned-wall pushout companion to        *)
(*       `OpMultiWallCornerSeal.op_rwr_multi_corner_seal`.                 *)
(*    3. `op_rwr_preserves_y`: UNCONDITIONAL `pos[1]` preservation across  *)
(*       `M.f_resolve_and_return_wall_collisions` (zero partition seams!). *)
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
  OpClightStepHelpers OpClightStepLoops OpClightWriteSets.

Local Open Scope Z_scope.

Module MS  := SM64.Generated.mario_step.
Module M   := SM64.Generated.mario.
Module MU  := SM64.Generated.math_util.
Module SC  := SM64.Generated.surface_collision.
Module WCP := OpWallCollisionPushout.
Module MWC := OpMultiWallCornerSeal.
Module CSH := OpClightStepHelpers.
Module CSL := OpClightStepLoops.
Module CWS := OpClightWriteSets.

Local Notation f32_R x   := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

Definition OCS_F32_150 : float32 := Float32.of_bits (Int.repr 1125515264). (* 150.0f *)
Definition OCS_F32_30  : float32 := Float32.of_bits (Int.repr 1106247680). (*  30.0f *)
Definition OCS_F32_50  : float32 := WCP.WCP_F32_50.                        (*  50.0f *)

Definition is_sc_counter_sym (ge : genv) (b : block) : Prop :=
  exists id, Genv.find_symbol ge id = Some b /\
    (id = SC._gNumCalls \/ id = SC._gNumFindFloorMisses \/ id = SC._gFindFloorIncludeSurfaceIntangible).

Lemma ocs_ident_eq :
  MS._resolve_and_return_wall_collisions = M._resolve_and_return_wall_collisions /\
  MS._find_floor = SC._find_floor /\
  MS._vec3f_find_ceil = M._vec3f_find_ceil /\
  MS._find_water_level = SC._find_water_level /\
  MS._vec3f_copy = MU._vec3f_copy /\
  MS._vec3f_set = MU._vec3f_set /\
  MS._atan2s = MU._atan2s.
Proof. vm_compute; repeat split; reflexivity. Qed.

Lemma ocs_core_resolves :
  forall lp, JRBLinkCore.jrb_linked_core lp ->
    (exists b, Genv.find_symbol (globalenv lp) M._resolve_and_return_wall_collisions = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (Internal M.f_resolve_and_return_wall_collisions)) /\
    (exists b, Genv.find_symbol (globalenv lp) MU._vec3f_copy = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (Internal MU.f_vec3f_copy)) /\
    (exists b, Genv.find_symbol (globalenv lp) MU._vec3f_set = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (Internal MU.f_vec3f_set)) /\
    (exists b, Genv.find_symbol (globalenv lp) MU._atan2s = Some b /\
               Genv.find_funct_ptr (globalenv lp) b = Some (Internal MU.f_atan2s)).
Proof.
  intros lp Hcore; repeat split.
  - exact (SymbolicLinking.linkorder_resolves_funct lp M.prog
             M._resolve_and_return_wall_collisions M.f_resolve_and_return_wall_collisions
             (JRBLinkCore.jrb_core_LO_mario lp Hcore) ltac:(vm_compute; reflexivity)).
  - exact (SymbolicLinking.linkorder_resolves_funct lp MU.prog
             MU._vec3f_copy MU.f_vec3f_copy
             (JRBLinkCore.jrb_core_LO_math_util lp Hcore) ltac:(vm_compute; reflexivity)).
  - exact (SymbolicLinking.linkorder_resolves_funct lp MU.prog
             MU._vec3f_set MU.f_vec3f_set
             (JRBLinkCore.jrb_core_LO_math_util lp Hcore) ltac:(vm_compute; reflexivity)).
  - exact (SymbolicLinking.linkorder_resolves_funct lp MU.prog
             MU._atan2s MU.f_atan2s
             (JRBLinkCore.jrb_core_LO_math_util lp Hcore) ltac:(vm_compute; reflexivity)).
Qed.

Ltac ocs_resolve_call fid Hsym Hfd :=
  match goal with
  | He : eval_expr _ _ _ _ (Evar fid _) _,
    Hf : Genv.find_funct _ _ = Some _ |- _ =>
      inv He;
      match goal with Hl : eval_lvalue _ _ _ _ (Evar fid _) _ _ _ |- _ =>
        inv Hl;
        [ first [match goal with Hn : _ ! fid = None |- _ => rewrite Hn in *; discriminate end
                | repeat (rewrite PTree.gso in * by (let H_ := fresh in intro H_; discriminate H_)); rewrite PTree.gempty in *; discriminate]
        | match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
            cbn [typeof] in Hdr; inv Hdr; cbn [typeof access_mode tfloat tshort tptr tint tuint] in *; try (discriminate) end;
          match goal with Hs : Genv.find_symbol _ fid = Some _ |- _ =>
            rewrite Hsym in Hs; inv Hs;
            rewrite Genv.find_funct_find_funct_ptr in Hf;
            rewrite Hfd in Hf; inv Hf end ] end;
      try (match goal with Hcf : classify_fun _ = _ |- _ => cbn [typeof classify_fun] in Hcf; inv Hcf end)
  end.

Ltac ocs_clean_some :=
  repeat match goal with
  | H : Some ?a = Some ?b |- _ =>
      injection H as H; first [is_var b; subst b | is_var a; subst a | idtac]
  | H : Vsingle ?a = Vsingle ?b |- _ =>
      injection H as H; first [is_var b; subst b | is_var a; subst a | idtac]
  | H : Vint ?a = Vint ?b |- _ =>
      injection H as H; first [is_var b; subst b | is_var a; subst a | idtac]
  end.

Ltac ocs_inv_eexpr :=
  repeat match goal with
  | H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_single _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Eunop _ _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Eunop _ _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end]
  end.

(* ======================================================================= *)
(* 1. General `nhits >= 0` `rwr` Driver + `op_rwr_aligned_any_nh`          *)
(* ======================================================================= *)

Lemma exec_rwr_with_fwc_spec_any_nh :
  forall ge m b_pos o_pos dx0 dy0 dz0 offY rad b_nc t m' vres
         (Spec : float32 -> float32 -> Prop),
    OpSurfaceCollision.cenv_has_sc ge ->
    Ptrofs.unsigned o_pos + 12 <= Ptrofs.modulus ->
    b_nc <> b_pos ->
    (exists b_fwc,
      Genv.find_symbol ge M._find_wall_collisions = Some b_fwc /\
      Genv.find_funct_ptr ge b_fwc = Some (Internal SC.f_find_wall_collisions)) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx0) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz0) ->
    (forall b_cd m_pre t_c m_post v_c,
      ~ Mem.valid_block m b_cd ->
      (forall o, o >= 40 -> ~ Mem.perm m_pre b_cd o Cur Writable) ->
      Mem.unchanged_on (fun b _ => b <> b_cd) m m_pre ->
      Mem.loadv Mfloat32 m_pre (Vptr b_cd (Ptrofs.repr 0)) = Some (Vsingle dx0) ->
      Mem.loadv Mfloat32 m_pre (Vptr b_cd (Ptrofs.repr 4)) = Some (Vsingle dy0) ->
      Mem.loadv Mfloat32 m_pre (Vptr b_cd (Ptrofs.repr 8)) = Some (Vsingle dz0) ->
      Mem.loadv Mfloat32 m_pre (Vptr b_cd (Ptrofs.repr 12)) = Some (Vsingle offY) ->
      Mem.loadv Mfloat32 m_pre (Vptr b_cd (Ptrofs.repr 16)) = Some (Vsingle rad) ->
      eval_funcall function_entry2 ge m_pre (Internal SC.f_find_wall_collisions)
        [Vptr b_cd Ptrofs.zero] t_c m_post v_c ->
      t_c = E0 /\
      Mem.unchanged_on (fun b _ => b <> b_cd /\ b <> b_nc) m_pre m_post /\
      exists (dx' dz' : float32),
        Mem.loadv Mfloat32 m_post (Vptr b_cd (Ptrofs.repr 0)) = Some (Vsingle dx') /\
        Mem.loadv Mfloat32 m_post (Vptr b_cd (Ptrofs.repr 4)) = Some (Vsingle dy0) /\
        Mem.loadv Mfloat32 m_post (Vptr b_cd (Ptrofs.repr 8)) = Some (Vsingle dz') /\
        Spec dx' dz') ->
    eval_funcall function_entry2 ge m (Internal M.f_resolve_and_return_wall_collisions)
      [Vptr b_pos o_pos; Vsingle offY; Vsingle rad] t m' vres ->
    t = E0 /\
    Mem.unchanged_on (fun b _ => b <> b_pos /\ b <> b_nc) m m' /\
    exists (dx' dz' : float32),
      Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx') /\
      Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
      Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz') /\
      Spec dx' dz'.
Proof.
  intros ge m b_pos o_pos dx0 dy0 dz0 offY rad b_nc t m' vres Spec
    Hc Ho Hnc_pos (b_fwc & Hsym_fwc & Hfp_fwc) Lp0 Lp1 Lp2 Hfwc_spec Hfun.
  pose proof (WCP.wcp_sizeof_wcd_ge ge Hc) as Hsz_wcd.
  inv Hfun; match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [M.f_resolve_and_return_wall_collisions fn_vars] in Ha; inv Ha;
    match goal with Ha2 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha2 end end.
  lazymatch goal with Hall : Mem.alloc m 0 _ = (?m0, ?b0) |- _ =>
    change M._WallCollisionData with SC._WallCollisionData in Hall;
    rewrite Hsz_wcd in Hall; rename b0 into b_cd; rename Hall into Hall_cd end.
  assert (Hfresh_cd : ~ Mem.valid_block m b_cd) by (eapply Mem.fresh_block_alloc; exact Hall_cd).
  assert (Hpos_neq_cd : b_pos <> b_cd) by (intros ->; exact (Hfresh_cd (WCP.wcp_load_valid_block _ _ _ _ _ Lp0))).
  assert (Hperm40_0 : forall o, o >= 40 -> ~ Mem.perm m1 b_cd o Cur Writable).
  { intros o Ho40 Hp; pose proof (Mem.perm_alloc_3 _ _ _ _ _ Hall_cd _ _ _ Hp); lia. }
  pose proof (Mem.alloc_unchanged_on (fun b _ => b <> b_cd) _ _ _ _ _ Hall_cd) as Hunch_alloc.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps M.f_resolve_and_return_wall_collisions fn_params] in Hb; inv Hb end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => cbn [fn_body M.f_resolve_and_return_wall_collisions] in Hx end.
  set (e_cd := PTree.set M._collisionData (b_cd, Tstruct M._WallCollisionData noattr) empty_env) in *.
  assert (He_cd : e_cd ! M._collisionData = Some (b_cd, Tstruct M._WallCollisionData noattr))
    by (unfold e_cd; rewrite PTree.gss; reflexivity).
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset M._wall _) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset M._wall _) _ _ _ _ |- _ => inv Hs end.
  Local Ltac rwr_copy_pos_to_wcd Lp_src Hunch_acc idx Hfo He_cd_h Hst_out :=
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ _) (Sassign _ _)) _) _ _ _ _ |- _ =>
      inv Hsq; [| exfalso; match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sassign _ _)) _ _ _ _ |- _ =>
        inv H1; [match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; congruence end
                | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end] end;
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sassign _ _)) _ _ _ Out_normal |- _ =>
      inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
    lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ =>
      inv Hs; lazymatch goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Etempvar M._pos _) _ _) _) _ |- _ =>
        eapply WCP.eval_f32_arr_idx in He; [| lia | repeat (rewrite PTree.gso by (let H_ := fresh in intro H_; discriminate H_)); apply PTree.gss];
        cbn [Z.mul Pos.mul] in He;
        pose proof Lp_src as Lp_tmp; unfold Mem.loadv in Lp_tmp, He;
        eapply Mem.load_unchanged_on in Lp_tmp; [| exact Hunch_acc | intros; assumption];
        rewrite Lp_tmp in He; ocs_clean_some; clear Lp_tmp He end end;
    lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
      inv Ha; ocs_inv_eexpr; rewrite PTree.gss in *; ocs_clean_some; cbn [typeof] in *;
      lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
        destruct (WCP.eval_lvalue_local_wcd_field _ _ _ _ _ _ _ _ _ _ _ Hfo He_cd_h Hlv) as (-> & -> & ->); clear Hlv end;
      lazymatch goal with Hcs : Cop.sem_cast (Vsingle _) tfloat tfloat _ = Some _ |- _ => cbn in Hcs; inv Hcs end;
      lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
        inv Has; cbn [typeof access_mode tfloat tshort tptr tint tuint] in *; try (discriminate);
        try (lazymatch goal with Hbv : By_value _ = By_value _ |- _ => inv Hbv end) end end;
    lazymatch goal with Hst : Mem.storev Mfloat32 _ _ _ = Some _ |- _ => rename Hst into Hst_out end.
  rwr_copy_pos_to_wcd Lp0 Hunch_alloc 0 (WCP.wcp_fo_wcd_x _ Hc) He_cd Hst_x.
  pose proof (Mem.unchanged_on_trans _ _ _ _ Hunch_alloc
                (Mem.store_unchanged_on (fun b _ => b <> b_cd) _ _ _ _ _ _ Hst_x (fun _ _ Hneq => Hneq eq_refl))) as Hu_01.
  rwr_copy_pos_to_wcd Lp1 Hu_01 1 (WCP.wcp_fo_wcd_y _ Hc) He_cd Hst_y.
  pose proof (Mem.unchanged_on_trans _ _ _ _ Hu_01 (Mem.store_unchanged_on (fun b _ => b <> b_cd) _ _ _ _ _ _ Hst_y (fun _ _ Hneq => Hneq eq_refl))) as Hu_02.
  rwr_copy_pos_to_wcd Lp2 Hu_02 2 (WCP.wcp_fo_wcd_z _ Hc) He_cd Hst_z.
  pose proof (Mem.unchanged_on_trans _ _ _ _ Hu_02 (Mem.store_unchanged_on (fun b _ => b <> b_cd) _ _ _ _ _ _ Hst_z (fun _ _ Hneq => Hneq eq_refl))) as Hu_03.
  Local Ltac rwr_store_temp_to_wcd Hfo He_cd_h Hst_out :=
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ =>
      inv Hsq; [| exfalso; match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; congruence end] end;
    lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
      inv Ha; ocs_inv_eexpr;
      repeat (rewrite PTree.gso in * by (let H_ := fresh in intro H_; discriminate H_)); rewrite PTree.gss in *; ocs_clean_some; cbn [typeof] in *;
      lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
        destruct (WCP.eval_lvalue_local_wcd_field _ _ _ _ _ _ _ _ _ _ _ Hfo He_cd_h Hlv) as (-> & -> & ->); clear Hlv end;
      lazymatch goal with Hcs : Cop.sem_cast (Vsingle _) tfloat tfloat _ = Some _ |- _ => cbn in Hcs; inv Hcs end;
      lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
        inv Has; cbn [typeof access_mode tfloat tshort tptr tint tuint] in *; try (discriminate);
        try (lazymatch goal with Hbv : By_value _ = By_value _ |- _ => inv Hbv end) end end;
    lazymatch goal with Hst : Mem.storev Mfloat32 _ _ _ = Some _ |- _ => rename Hst into Hst_out end.
  rwr_store_temp_to_wcd (WCP.wcp_fo_wcd_radius _ Hc) He_cd Hst_rad.
  pose proof (Mem.unchanged_on_trans _ _ _ _ Hu_03 (Mem.store_unchanged_on (fun b _ => b <> b_cd) _ _ _ _ _ _ Hst_rad (fun _ _ Hneq => Hneq eq_refl))) as Hu_04.
  rwr_store_temp_to_wcd (WCP.wcp_fo_wcd_offsetY _ Hc) He_cd Hst_off.
  pose proof (Mem.unchanged_on_trans _ _ _ _ Hu_04 (Mem.store_unchanged_on (fun b _ => b <> b_cd) _ _ _ _ _ _ Hst_off (fun _ _ Hneq => Hneq eq_refl))) as Hu_pre.
  lazymatch goal with Hst : Mem.storev Mfloat32 _ (Vptr b_cd (Ptrofs.repr 12)) _ = Some ?mp |- _ => rename mp into m_pre end.
  assert (Hperm40_pre : forall o, o >= 40 -> ~ Mem.perm m_pre b_cd o Cur Writable).
  { intros o Ho40 Hp; apply (Hperm40_0 o Ho40);
    unfold Mem.storev in Hst_x, Hst_y, Hst_z, Hst_rad, Hst_off;
    eapply Mem.perm_store_2; [exact Hst_x | eapply Mem.perm_store_2; [exact Hst_y | eapply Mem.perm_store_2; [exact Hst_z | eapply Mem.perm_store_2; [exact Hst_rad | eapply Mem.perm_store_2; [exact Hst_off | exact Hp]]]]]. }
  Local Ltac rwr_disj_ofs :=
    right; rewrite !Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia);
    cbn [size_chunk]; first [left; lia | right; lia].
  assert (Lcd_off : Mem.loadv Mfloat32 m_pre (Vptr b_cd (Ptrofs.repr 12)) = Some (Vsingle offY))
    by (unfold Mem.loadv, Mem.storev in *; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_off); reflexivity).
  assert (Lcd_rad : Mem.loadv Mfloat32 m_pre (Vptr b_cd (Ptrofs.repr 16)) = Some (Vsingle rad))
    by (unfold Mem.loadv, Mem.storev in *; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_off) by rwr_disj_ofs; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_rad); reflexivity).
  assert (Lcd_z : Mem.loadv Mfloat32 m_pre (Vptr b_cd (Ptrofs.repr 8)) = Some (Vsingle dz0))
    by (unfold Mem.loadv, Mem.storev in *; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_off) by rwr_disj_ofs; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_rad) by rwr_disj_ofs; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_z); reflexivity).
  assert (Lcd_y : Mem.loadv Mfloat32 m_pre (Vptr b_cd (Ptrofs.repr 4)) = Some (Vsingle dy0))
    by (unfold Mem.loadv, Mem.storev in *; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_off) by rwr_disj_ofs; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_rad) by rwr_disj_ofs; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_z) by rwr_disj_ofs; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_y); reflexivity).
  assert (Lcd_x : Mem.loadv Mfloat32 m_pre (Vptr b_cd (Ptrofs.repr 0)) = Some (Vsingle dx0))
    by (unfold Mem.loadv, Mem.storev in *; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_off) by rwr_disj_ofs; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_rad) by rwr_disj_ofs; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_z) by rwr_disj_ofs; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_y) by rwr_disj_ofs; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_x); reflexivity).
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Scall (Some M._t'1) _ _) (Sifthenelse _ _ Sskip)) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ =>
      inv H1; [match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ =>
                 inv Hif; destruct b; [match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sset _ _)) _ _ _ _ |- _ =>
                                         inv H2; [match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end
                                                 | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end
                                      | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end] end
              | match goal with Hc0 : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc0; congruence end] end] end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some M._t'1) _ _) (Sifthenelse _ _ Sskip)) _ _ _ Out_normal |- _ =>
    inv Hsq; [| exfalso; match goal with Hc0 : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc0; congruence end] end.
  match goal with Hc0 : exec_stmt _ _ _ _ _ (Scall (Some M._t'1) _ _) _ _ _ _ |- _ => inv Hc0 end.
  assert (He_cd_nfwc : e_cd ! M._find_wall_collisions = None)
    by (unfold e_cd; rewrite PTree.gso by (intro H_; discriminate H_); apply PTree.gempty).
  match goal with He : eval_expr _ _ _ _ (Evar M._find_wall_collisions _) _, Hf : Genv.find_funct _ _ = Some _ |- _ =>
    inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar M._find_wall_collisions _) _ _ _ |- _ =>
      inv Hl; [rewrite He_cd_nfwc in *; discriminate
              | match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hdr; inv Hdr; cbn [access_mode] in *; try (discriminate) end;
                match goal with Hs : Genv.find_symbol _ M._find_wall_collisions = Some _ |- _ =>
                  rewrite Hsym_fwc in Hs; inv Hs; rewrite Genv.find_funct_find_funct_ptr in Hf; rewrite Hfp_fwc in Hf; inv Hf end] end end.
  match goal with Hcf : classify_fun _ = _ |- _ => cbn [typeof classify_fun] in Hcf; inv Hcf end.
  repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
  match goal with He : eval_expr _ _ _ _ (Eaddrof (Evar M._collisionData _) _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end];
    match goal with Hl : eval_lvalue _ _ _ _ (Evar M._collisionData _) _ _ _ |- _ =>
      inv Hl; [rewrite He_cd in *; match goal with Hq : Some (b_cd, _) = Some (?loc_, _) |- _ => assert (Heql : loc_ = b_cd) by congruence; rewrite Heql in *; clear Heql Hq end | rewrite He_cd in *; discriminate] end end.
  match goal with Hcs : Cop.sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn in Hcs; inv Hcs end.
  match goal with Hfc : eval_funcall _ _ _ (Internal SC.f_find_wall_collisions) _ _ _ _ |- _ =>
    destruct (Hfwc_spec b_cd _ _ _ _ Hfresh_cd Hperm40_pre Hu_pre Lcd_x Lcd_y Lcd_z Lcd_off Lcd_rad Hfc)
      as (-> & Hu_fwc & dx' & dz' & Lcd_x' & Lcd_y' & Lcd_z' & Hspec) end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ =>
    eapply (CSL.exec_sl_temp_only _ _ _ _ _ _ _ _ _ [M._pos]) in Hif;
      [destruct Hif as (-> & -> & _ & Hkeep_pos) | vm_compute; reflexivity] end.
  assert (Hpos_le : _ ! M._pos = Some (Vptr b_pos o_pos))
    by (rewrite (Hkeep_pos M._pos (or_introl eq_refl)); cbn [set_opttemp];
        repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss).
  Local Ltac rwr_copy_wcd_to_pos Hfo He_cd_h Lcd_src Hpos_le_h idx Hst_out :=
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ _) (Sassign _ _)) _) _ _ _ _ |- _ =>
      inv Hsq; [| exfalso; match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sassign _ _)) _ _ _ _ |- _ =>
        inv H1; [match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; congruence end
                | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end] end;
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sassign _ _)) _ _ _ Out_normal |- _ =>
      inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end;
    lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ =>
      inv Hs; lazymatch goal with He : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
        inv He; lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
          destruct (WCP.eval_lvalue_local_wcd_field _ _ _ _ _ _ _ _ _ _ _ Hfo He_cd_h Hlv) as (-> & -> & ->); clear Hlv end;
        cbn [typeof] in *; lazymatch goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
          inv Hdr; cbn [typeof access_mode tfloat tshort tptr tint tuint] in *; try (discriminate);
          try (match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end);
          rewrite Lcd_src in *; ocs_clean_some end end end;
    lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
      inv Ha; ocs_inv_eexpr; rewrite PTree.gss in *; ocs_clean_some; cbn [typeof] in *;
      lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Ederef (Ebinop Oadd _ _ _) _) _ _ _ |- _ =>
        inv Hlv; ocs_inv_eexpr;
        repeat (rewrite PTree.gso in * by (let H_ := fresh in intro H_; discriminate H_)); rewrite Hpos_le_h in *; ocs_clean_some;
        cbn [typeof] in *;
        lazymatch goal with Hsb : sem_binary_operation _ Oadd (Vptr _ _) _ (Vint _) _ _ = Some _ |- _ =>
          unfold sem_binary_operation, sem_add, sem_add_ptr_int in Hsb; cbn in Hsb;
          match goal with H : Some (Vptr ?bb ?oo) = Some (Vptr ?ll ?ff) |- _ =>
            let Heqb := fresh in let Heqo := fresh in
            assert (Heqb : ll = bb) by congruence; assert (Heqo : ff = oo) by congruence;
            rewrite Heqb, Heqo in *; clear Heqb Heqo H end end end;
      lazymatch goal with Hcs : Cop.sem_cast (Vsingle _) tfloat tfloat _ = Some _ |- _ => cbn in Hcs; inv Hcs end;
      lazymatch goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
        inv Has; cbn [typeof access_mode tfloat tshort tptr tint tuint] in *; try (discriminate);
        try (lazymatch goal with Hbv : By_value _ = By_value _ |- _ => inv Hbv end) end end;
    lazymatch goal with Hst : Mem.storev Mfloat32 _ (Vptr _ (Ptrofs.add _ (Ptrofs.mul _ _))) _ = Some _ |- _ =>
      cbn [sizeof] in Hst;
      replace (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr idx))) with (Ptrofs.repr (4 * idx)) in Hst
        by (unfold Ptrofs.of_ints, Ptrofs.mul;
            rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia);
            rewrite !(Ptrofs.unsigned_repr 4), !(Ptrofs.unsigned_repr idx) by (change Ptrofs.max_unsigned with 4294967295; lia); reflexivity);
      cbn [Z.mul Pos.mul] in Hst; rename Hst into Hst_out end.
  rwr_copy_wcd_to_pos (WCP.wcp_fo_wcd_x _ Hc) He_cd Lcd_x' Hpos_le 0 Hst_px.
  match goal with H : Mem.storev _ _ _ _ = Some ?mx |- _ => constr_eq H Hst_px; rename mx into m_px end.
  assert (Lcd_y_1 : Mem.loadv Mfloat32 m_px (Vptr b_cd (Ptrofs.repr 4)) = Some (Vsingle dy0))
    by (unfold Mem.loadv, Mem.storev in *; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_px _ _ _ (or_introl (not_eq_sym Hpos_neq_cd))); exact Lcd_y').
  rwr_copy_wcd_to_pos (WCP.wcp_fo_wcd_y _ Hc) He_cd Lcd_y_1 Hpos_le 1 Hst_py.
  match goal with H : Mem.storev _ _ _ _ = Some ?my |- _ => constr_eq H Hst_py; rename my into m_py end.
  assert (Lcd_z_2 : Mem.loadv Mfloat32 m_py (Vptr b_cd (Ptrofs.repr 8)) = Some (Vsingle dz'))
    by (unfold Mem.loadv, Mem.storev in *; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_py _ _ _ (or_introl (not_eq_sym Hpos_neq_cd))); rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_px _ _ _ (or_introl (not_eq_sym Hpos_neq_cd))); exact Lcd_z').
  rwr_copy_wcd_to_pos (WCP.wcp_fo_wcd_z _ Hc) He_cd Lcd_z_2 Hpos_le 2 Hst_pz.
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
  match goal with Hfr : Mem.free_list ?mz (blocks_of_env _ e_cd) = Some m' |- _ => rename mz into m_pz end.
  repeat (rewrite E0_left in * || rewrite E0_right in *).
  assert (Hpz_pre : Mem.loadv Mfloat32 m_pz (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz'))
    by (unfold Mem.loadv, Mem.storev in *; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_pz); reflexivity).
  pose proof (Ptrofs.unsigned_range o_pos); change Ptrofs.modulus with 4294967296 in Ho.
  assert (Hpy_pre : Mem.loadv Mfloat32 m_pz (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0)).
  { unfold Mem.loadv, Mem.storev in *; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_pz);
      [rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_py); reflexivity
      | right; rewrite !Ptrofs.add_unsigned; rewrite !(Ptrofs.unsigned_repr 4), !(Ptrofs.unsigned_repr 8) by (change Ptrofs.max_unsigned with 4294967295; lia); rewrite !Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); cbn; first [left; lia | right; lia]]. }
  assert (Hpx_pre : Mem.loadv Mfloat32 m_pz (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx')).
  { unfold Mem.loadv, Mem.storev in *;
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_pz);
      [rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_py);
         [rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_px); reflexivity |] |];
      right; rewrite !Ptrofs.add_unsigned;
      rewrite ?(Ptrofs.unsigned_repr 0), ?(Ptrofs.unsigned_repr 4), ?(Ptrofs.unsigned_repr 8) by (change Ptrofs.max_unsigned with 4294967295; lia);
      rewrite !Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); cbn; first [left; lia | right; lia]. }
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ e_cd) = Some m' |- _ =>
    pose proof (CSH.cks_free_single_env_unch (fun b _ => b <> b_cd) ge M._collisionData b_cd (Tstruct M._WallCollisionData noattr) _ m' Hfr (fun _ Hne => Hne eq_refl)) as Hu_fr end.
  assert (Hu_all : Mem.unchanged_on (fun b _ => b <> b_pos /\ b <> b_nc) m m').
  { assert (Hu_ncd : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_pos /\ b <> b_nc) m m').
    { eapply Mem.unchanged_on_trans;
        [eapply Mem.unchanged_on_implies; [exact Hu_pre | intros b _ [Hvb _] _; intros ->; exact (Hfresh_cd Hvb)] |].
      eapply Mem.unchanged_on_trans;
        [eapply Mem.unchanged_on_implies; [exact Hu_fwc | intros b _ [Hvb [_ Hnc]] _; split; [intros ->; exact (Hfresh_cd Hvb) | exact Hnc]] |].
      eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst_px | intros _ _ [_ [Hnp _]]; exact (Hnp eq_refl)] |].
      eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst_py | intros _ _ [_ [Hnp _]]; exact (Hnp eq_refl)] |].
      eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst_pz | intros _ _ [_ [Hnp _]]; exact (Hnp eq_refl)] |].
      eapply Mem.unchanged_on_implies; [exact Hu_fr | intros b _ [Hvb _] _; intros ->; exact (Hfresh_cd Hvb)]. }
    constructor; [exact (Mem.unchanged_on_nextblock _ _ _ Hu_ncd)
                 | intros b ofs_u k p Hp Hvb; apply (Mem.unchanged_on_perm _ _ _ Hu_ncd); [split; assumption | exact Hvb]
                 | intros b ofs_u Hp Hperm; apply (Mem.unchanged_on_contents _ _ _ Hu_ncd); [split; [eapply Mem.perm_valid_block; exact Hperm | exact Hp] | exact Hperm]]. }
  split; [reflexivity | split; [exact Hu_all | exists dx', dz'; repeat split; try exact Hspec;
    (cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hu_fr | intros; exact Hpos_neq_cd | assumption])]].
Qed.

Theorem op_rwr_aligned_any_nh :
  forall lp m b_pos o_pos b_dyn b_stat b_nc b_cam v_stat nodes w_ref
         dx0 dy0 dz0 offY sx sz t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    let ge := globalenv lp in
    let y_eff := Float32.add dy0 offY in
    let d_ref (px_r pz_r : R) :=
      (f32_R (WCP.ws_nx w_ref) * px_r + f32_R (WCP.ws_ny w_ref) * f32_R y_eff +
       f32_R (WCP.ws_nz w_ref) * pz_r + f32_R (WCP.ws_oo w_ref))%R in
    Ptrofs.unsigned o_pos + 12 <= Ptrofs.modulus ->
    b_nc <> b_pos -> Mem.valid_block m b_nc -> (length nodes <= 16)%nat ->
    Genv.find_symbol ge SC._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol ge SC._gStaticSurfacePartition = Some b_stat ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
    Genv.find_symbol ge SC._gCheckingSurfaceCollisionsForCamera = Some b_cam ->
    Mem.loadv Mint16signed m (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx0) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz0) ->
    OpSurfaceCollision.f32_to_s16_Z dx0 = Some sx ->
    OpSurfaceCollision.f32_to_s16_Z dz0 = Some sz ->
    -8192 < sx < 8192 -> -8192 < sz < 8192 ->
    let cx := (sx + 8192) / 1024 in
    let cz := (sz + 8192) / 1024 in
    Mem.loadv Mptr m (Vptr b_dyn (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some Vnullptr ->
    Mem.loadv Mptr m (Vptr b_stat (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some v_stat ->
    (forall b_cd, ~ Mem.valid_block m b_cd -> WCP.wall_node_list_in_mem m b_cd v_stat nodes) ->
    (forall b_sn b_s ws, In (b_sn, b_s, ws) nodes -> MWC.wall_aligned_with_ref w_ref ws) ->
    f32_fin dx0 -> f32_fin y_eff -> f32_fin dz0 ->
    (Rabs (f32_R dx0) <= 8192)%R -> (Rabs (f32_R y_eff) <= 8192)%R -> (Rabs (f32_R dz0) <= 8192)%R ->
    (Rabs (f32_R (WCP.ws_nx w_ref)) <= 1001 / 1000)%R ->
    (Rabs (f32_R (WCP.ws_nz w_ref)) <= 1001 / 1000)%R ->
    (999 / 1000 <= f32_R (WCP.ws_nx w_ref) * f32_R (WCP.ws_nx w_ref) +
                   f32_R (WCP.ws_nz w_ref) * f32_R (WCP.ws_nz w_ref))%R ->
    eval_funcall function_entry2 ge m (Internal M.f_resolve_and_return_wall_collisions)
      [Vptr b_pos o_pos; Vsingle offY; Vsingle OCS_F32_50] t m' vres ->
    t = E0 /\
    Mem.unchanged_on (fun b _ => b <> b_pos /\ b <> b_nc) m m' /\
    exists dx' dz',
      Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx') /\
      Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
      Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz') /\
      f32_fin dx' /\ f32_fin dz' /\
      (d_ref (f32_R dx0) (f32_R dz0) - (1 / 64) * INR (length nodes) <= d_ref (f32_R dx') (f32_R dz'))%R.
Proof.
  intros lp m b_pos o_pos b_dyn b_stat b_nc b_cam v_stat nodes w_ref
    dx0 dy0 dz0 offY sx sz t m' vres Hcore ge y_eff d_ref
    Ho Hnc_pos Hvb_nc Hlen Hsym_dyn Hsym_stat Hsym_nc Hsym_cam Lcam Lp0 Lp1 Lp2
    Hsx Hsz Hsxb Hszb cx cz Ldyn Lstat Hlst_all Hall
    Hfdx0 Hfye Hfdz0 Hx Hy Hz Hnx Hnz Hunit Hfun.
  pose proof (WCP.jrb_core_has_sc_cenv lp Hcore) as Hc.
  pose proof (JRBLinkCore.jrb_core_resolves_find_wall_collisions lp Hcore) as Hfwc_res.
  pose proof (JRBLinkCore.jrb_core_resolves_find_wall_collisions_from_list lp Hcore) as Hfl_res.
  assert (Hlen32 : (length nodes <= 32)%nat) by lia.
  eapply (exec_rwr_with_fwc_spec_any_nh ge m b_pos o_pos dx0 dy0 dz0 offY OCS_F32_50 b_nc t m' vres
            (fun dx' dz' => f32_fin dx' /\ f32_fin dz' /\
              (d_ref (f32_R dx0) (f32_R dz0) - (1 / 64) * INR (length nodes) <= d_ref (f32_R dx') (f32_R dz'))%R)
            Hc Ho Hnc_pos Hfwc_res Lp0 Lp1 Lp2); [| exact Hfun].
  intros b_cd m_pre t_c m_post v_c Hfresh _ Hunch_pre Lx Ly Lz Lo Lr Hfc.
  assert (Hdyn_neq : b_dyn <> b_cd) by (intros ->; exact (Hfresh (WCP.wcp_load_valid_block _ _ _ _ _ Ldyn))).
  assert (Hstat_neq : b_stat <> b_cd) by (intros ->; exact (Hfresh (WCP.wcp_load_valid_block _ _ _ _ _ Lstat))).
  assert (Hcam_neq : b_cam <> b_cd) by (intros ->; exact (Hfresh (WCP.wcp_load_valid_block _ _ _ _ _ Lcam))).
  assert (Hnc_neq : b_nc <> b_cd) by (intros ->; exact (Hfresh Hvb_nc)).
  assert (Lcam_p : Mem.loadv Mint16signed m_pre (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero))
    by (cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hunch_pre | intros; exact Hcam_neq | exact Lcam]).
  assert (Ldyn_p : Mem.loadv Mptr m_pre (Vptr b_dyn (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some Vnullptr)
    by (cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hunch_pre | intros; exact Hdyn_neq | exact Ldyn]).
  assert (Lstat_p : Mem.loadv Mptr m_pre (Vptr b_stat (Ptrofs.repr (384 * cz + 24 * cx + 16))) = Some v_stat)
    by (cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hunch_pre | intros; exact Hstat_neq | exact Lstat]).
  assert (Hlst_p : WCP.wall_node_list_in_mem m_pre b_cd v_stat nodes)
    by (eapply WCP.wall_node_list_unchanged; [exact Hunch_pre | exact (Hlst_all b_cd Hfresh)]).
  assert (Ho0 : Ptrofs.unsigned Ptrofs.zero + 40 <= Ptrofs.modulus)
    by (rewrite Ptrofs.unsigned_zero; change Ptrofs.modulus with 4294967296; lia).
  rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 0)) in Lx;
  rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 4)) in Ly;
  rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 8)) in Lz;
  rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 12)) in Lo;
  rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr 16)) in Lr.
  destruct (WCP.exec_fwc_inbounds_to_static_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              Hc Ho0 Hdyn_neq Hstat_neq Hnc_neq Hsym_dyn Hsym_stat Hsym_nc Hfl_res
              Lx Ly Lz Lo Lr Hsx Hsz Hsxb Hszb Ldyn_p Lstat_p Hfc)
    as (m1 & m3 & ist & _ & Hunch1 & Ldx1 & Ldy1 & Ldz1 & Loff1 & Lrad1 & Lnw1 & Hfc_s & -> & Hunch3).
  assert (Lcam1 : Mem.loadv Mint16signed m1 (Vptr b_cam Ptrofs.zero) = Some (Vint Int.zero))
    by (cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hunch1 | intros; exact Hcam_neq | exact Lcam_p]).
  assert (Hlst1 : WCP.wall_node_list_in_mem m1 b_cd v_stat nodes)
    by (eapply WCP.wall_node_list_unchanged; [exact Hunch1 | exact Hlst_p]).
  assert (H04 : 0 <= 0 <= 4) by lia.
  destruct (MWC.op_fwcfl_multi_corner_seal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              Hc Ho0 Hcam_neq Hsym_cam Lcam1 Hlst1 Hlen32 Hfdx0 Hfye Hfdz0 Hx Hy Hz
              Hnx Hnz Hunit Hall Ldx1 Ldy1 Ldz1 Loff1 Lrad1 H04 Lnw1 Hfc_s)
    as (-> & Hunch2 & _ & dx1 & dz1 & _ & _ & Ldx3 & Ldy3 & Ldz3 & _ & _ & Hfdx1 & Hfdz1 & Hd_gen & _).
  assert (Hcd_neq_nc : b_cd <> b_nc) by exact (not_eq_sym Hnc_neq).
  rewrite !Ptrofs.add_zero_l in Ldx3, Ldy3, Ldz3.
  split; [reflexivity | split].
  - eapply Mem.unchanged_on_trans;
      [eapply Mem.unchanged_on_implies; [exact Hunch1 | intros b _ [H1 _] _; exact H1] |].
    eapply Mem.unchanged_on_trans;
      [eapply Mem.unchanged_on_implies; [exact Hunch2 | intros b _ [H1 _] _; exact H1] |].
    eapply Mem.unchanged_on_implies; [exact Hunch3 | intros b _ [_ H2] _; exact H2].
  - exists dx1, dz1; repeat split; try assumption;
      (cbn [Mem.loadv] in *; eapply Mem.load_unchanged_on; [exact Hunch3 | intros; exact Hcd_neq_nc | assumption]).
Qed.

(* ======================================================================= *)
(* 2. Unconditional `pos[1]` Preservation Across `rwr` (`OceanCave`)       *)
(* ======================================================================= *)

Local Definition is_fwcfl_wall_append (a : expr) (s1 s2 : statement) : bool :=
  match a, s1, s2 with
  | Ebinop Olt (Etempvar _ _) (Econst_int _ _) _,
    Ssequence
      (Ssequence
         (Sset t6 (Efield (Ederef (Etempvar id1 _) (Tstruct sid1 _)) f_nw1 t_nw1))
         (Sassign (Efield (Ederef (Etempvar id2 _) (Tstruct sid2 _)) f_nw2 t_nw)
                  (Ebinop Oadd (Etempvar t6' t_6') (Econst_int z_one t_one) t_add)))
      (Sassign (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar id3 _) (Tstruct sid3 _)) f_ws (Tarray (Tpointer _ _) 4 _))
                                    (Etempvar t6'' t_6'') _) (Tpointer _ _)) _),
    Sskip =>
      Pos.eqb id1 SC._data && Pos.eqb id2 SC._data && Pos.eqb id3 SC._data &&
      Pos.eqb sid1 SC._WallCollisionData && Pos.eqb sid2 SC._WallCollisionData && Pos.eqb sid3 SC._WallCollisionData &&
      Pos.eqb f_nw1 SC._numWalls && Pos.eqb f_nw2 SC._numWalls && Pos.eqb f_ws SC._walls &&
      Pos.eqb t6 t6' && Pos.eqb t6 t6'' && negb (Pos.eqb t6 SC._data) &&
      Int.eq z_one Int.one &&
      match t_nw1 with Tint I16 Signed _ => true | _ => false end &&
      match t_nw with Tint I16 Signed _ => true | _ => false end &&
      match t_6' with Tint I16 Signed _ => true | _ => false end &&
      match t_one with Tint I32 Signed _ => true | _ => false end &&
      match t_add with Tint I32 Signed _ => true | _ => false end &&
      match t_6'' with Tint I16 Signed _ => true | _ => false end
  | _, _, _ => false
  end.

Local Fixpoint fwcfl_safe_y (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn _ => true
  | Sset id _ => negb (Pos.eqb id SC._data)
  | Sassign (Efield (Ederef (Etempvar id _) (Tstruct sid _)) fld fty) _ =>
      Pos.eqb id SC._data && Pos.eqb sid SC._WallCollisionData &&
      ((Pos.eqb fld SC._x && match fty with Tfloat F32 _ => true | _ => false end) ||
       (Pos.eqb fld SC._z && match fty with Tfloat F32 _ => true | _ => false end))
  | Sifthenelse a s1 s2 =>
      if is_fwcfl_wall_append a s1 s2 then true else fwcfl_safe_y s1 && fwcfl_safe_y s2
  | Sassign _ _ | Scall _ _ _ | Sbuiltin _ _ _ _ | Sgoto _ => false
  | Ssequence s1 s2 | Sloop s1 s2 => fwcfl_safe_y s1 && fwcfl_safe_y s2
  | Sswitch _ _ | Slabel _ _ => false
  end.

Local Lemma eval_lvalue_ptr_field_any :
  forall ge e le m p t1 sid a fld fty d b ofs b' ofs' bf,
    OpSurfaceCollision.fo_ok_sc ge sid fld d ->
    le ! p = Some (Vptr b ofs) ->
    eval_lvalue ge e le m
      (Efield (Ederef (Etempvar p t1) (Tstruct sid a)) fld fty) b' ofs' bf ->
    b' = b /\ ofs' = Ptrofs.add ofs (Ptrofs.repr d) /\ bf = Full.
Proof.
  intros ge e le m p t1 sid a fld fty d b ofs b' ofs' bf Hfo Hp Hlv.
  inv Hlv; [| cbn [typeof] in *; discriminate].
  match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  ocs_inv_eexpr; rewrite Hp in *; ocs_clean_some; cbn [typeof] in *.
  match goal with Ht : Tstruct _ _ = Tstruct _ _ |- _ => injection Ht as <- _; clear Ht end.
  match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv Hd; try (discriminate) end.
  match goal with Hco : (genv_cenv ge) ! sid = Some ?co, Hfo2 : field_offset _ fld (co_members ?co) = OK (_, _) |- _ =>
    pose proof (Hfo co Hco) as Hfo1; rewrite Hfo1 in Hfo2; inv Hfo2 end.
  repeat split; reflexivity.
Qed.

Local Lemma eval_ptr_struct_field_any :
  forall ge e le m p t1 sid a fld fty ch d b ofs v,
    OpSurfaceCollision.fo_ok_sc ge sid fld d ->
    access_mode fty = By_value ch ->
    le ! p = Some (Vptr b ofs) ->
    eval_expr ge e le m (Efield (Ederef (Etempvar p t1) (Tstruct sid a)) fld fty) v ->
    Mem.loadv ch m (Vptr b (Ptrofs.add ofs (Ptrofs.repr d))) = Some v.
Proof.
  intros ge e le m p t1 sid a fld fty ch d b ofs v Hfo Hch Hp Hev.
  inv Hev; destruct (eval_lvalue_ptr_field_any _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfo Hp H) as (-> & -> & ->);
  cbn [typeof] in *; match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; rewrite Hch in *; try (discriminate); inv H1; exact H2 end.
Qed.

Local Lemma exec_fwcfl_preserves_y_nw :
  forall ge e le m s t le' m' out b_cd dy0,
    OpSurfaceCollision.cenv_has_sc ge ->
    le ! SC._data = Some (Vptr b_cd Ptrofs.zero) ->
    (forall o, o >= 40 -> ~ Mem.perm m b_cd o Cur Writable) ->
    Mem.load Mfloat32 m b_cd 4 = Some (Vsingle dy0) ->
    (exists nw, 0 <= nw <= 4 /\ Mem.load Mint16signed m b_cd 22 = Some (Vint (Int.repr nw))) ->
    (exists dx0, Mem.load Mfloat32 m b_cd 0 = Some (Vsingle dx0)) ->
    (exists dz0, Mem.load Mfloat32 m b_cd 8 = Some (Vsingle dz0)) ->
    fwcfl_safe_y s = true ->
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    t = E0 /\ le' ! SC._data = Some (Vptr b_cd Ptrofs.zero) /\
    (forall o, o >= 40 -> ~ Mem.perm m' b_cd o Cur Writable) /\
    Mem.load Mfloat32 m' b_cd 4 = Some (Vsingle dy0) /\
    (exists nw', 0 <= nw' <= 4 /\ Mem.load Mint16signed m' b_cd 22 = Some (Vint (Int.repr nw'))) /\
    (exists dx', Mem.load Mfloat32 m' b_cd 0 = Some (Vsingle dx')) /\
    (exists dz', Mem.load Mfloat32 m' b_cd 8 = Some (Vsingle dz')).
Proof.
  intros ge e le m s t le' m' out b_cd dy0 Hc Hld Hperm Hdy Hnw Hdx Hdz Hok Hexec.
  induction Hexec; cbn [fwcfl_safe_y] in Hok; try (discriminate Hok); try (repeat split; assumption).
  - destruct a1; try (discriminate Hok); destruct a1; try (discriminate Hok);
    destruct a1; try (discriminate Hok); destruct t0; try (discriminate Hok).
    repeat match goal with Hp : (_ && _)%bool = true |- _ => apply andb_prop in Hp as [? ?] end.
    match goal with Hp : Pos.eqb _ SC._data = true |- _ => apply Pos.eqb_eq in Hp; subst end.
    match goal with Hp : Pos.eqb _ SC._WallCollisionData = true |- _ => apply Pos.eqb_eq in Hp; subst end.
    match goal with Hor : (_ || _)%bool = true |- _ => apply orb_prop in Hor as [Hx | Hz] end;
      [apply andb_prop in Hx as [Hx Hty] | apply andb_prop in Hz as [Hz Hty]];
      [apply Pos.eqb_eq in Hx; subst; destruct t; try (discriminate Hty); destruct f; try (discriminate Hty);
       destruct (eval_lvalue_ptr_field_any _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (WCP.wcp_fo_wcd_x _ Hc) Hld H) as (-> & -> & ->)
      | apply Pos.eqb_eq in Hz; subst; destruct t; try (discriminate Hty); destruct f; try (discriminate Hty);
        destruct (eval_lvalue_ptr_field_any _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (WCP.wcp_fo_wcd_z _ Hc) Hld H) as (-> & -> & ->)];
      inv H2; cbn [typeof access_mode tfloat tshort tptr tint tuint] in *; try (discriminate); try (match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end);
      match goal with
      | Hst : Mem.storev Mfloat32 _ _ ?v_s = Some _,
        Hc_ : sem_cast ?vv ?ta _ _ = Some ?v_s |- _ =>
        unfold Mem.storev in Hst; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Hst by (change Ptrofs.max_unsigned with 4294967295; lia);
        assert (Hv_s : exists fv, v_s = Vsingle fv) by (
          unfold sem_cast, classify_cast in Hc_;
          destruct ta as [| i_a s_a ? | s_a ? | f_a ? | | | | |]; cbn in Hc_; try (discriminate Hc_);
          try (destruct f_a); destruct vv; cbn in Hc_; try (discriminate Hc_); inv Hc_; eexists; reflexivity);
        destruct Hv_s as [fv ->];
        repeat split; try exact Hld;
          [ intros o Ho Hp; exact (Hperm o Ho (Mem.perm_store_2 _ _ _ _ _ _ Hst _ _ _ _ Hp))
          | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact Hdy | right; cbn; lia]
          | destruct Hnw as (nw & Hnw_r & Hnw_l); exists nw; split; [exact Hnw_r | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact Hnw_l | right; cbn; lia]]
          | first [exists fv; pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hls; cbn [Val.load_result] in Hls; exact Hls
                  | destruct Hdx as [dx0 Hdx0]; exists dx0; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact Hdx0 | right; cbn; lia]]
          | first [exists fv; pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hls; cbn [Val.load_result] in Hls; exact Hls
                  | destruct Hdz as [dz0 Hdz0]; exists dz0; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact Hdz0 | right; cbn; lia]] ]
      end.
  - apply negb_true_iff in Hok; apply Pos.eqb_neq in Hok.
    repeat split; try assumption; rewrite PTree.gso by (exact (not_eq_sym Hok)); exact Hld.
  - apply andb_prop in Hok as [H1 H2].
    destruct (IHHexec1 Hld Hperm Hdy Hnw Hdx Hdz H1) as (-> & Hld1 & Hp1 & Hdy1 & Hnw1 & Hdx1 & Hdz1).
    exact (IHHexec2 Hld1 Hp1 Hdy1 Hnw1 Hdx1 Hdz1 H2).
  - apply andb_prop in Hok as [H1 _]; exact (IHHexec Hld Hperm Hdy Hnw Hdx Hdz H1).
  - destruct (is_fwcfl_wall_append a s1 s2) eqn:Hwa.
    2: { apply andb_prop in Hok as [H1 H2]; destruct b;
         [exact (IHHexec Hld Hperm Hdy Hnw Hdx Hdz H1) | exact (IHHexec Hld Hperm Hdy Hnw Hdx Hdz H2)]. }
    unfold is_fwcfl_wall_append in Hwa.
    destruct a as [| | | | | | | | | bop a_l a_r t_a | | | |]; try (discriminate Hwa).
    destruct bop; try (discriminate Hwa).
    destruct a_l; try (discriminate Hwa); destruct a_r; try (discriminate Hwa).
    destruct s1 as [| | | | | s1a s1b | | | | | | | |]; try (discriminate Hwa).
    destruct s1a as [| | | | | s1a1 s1a2 | | | | | | | |]; try (discriminate Hwa).
    destruct s1a1 as [| | t6 e_nw1 | | | | | | | | | | |]; try (discriminate Hwa).
    destruct e_nw1 as [| | | | | | | | | | | e_dr1 f_nw1 t_nw1 | |]; try (discriminate Hwa).
    destruct e_dr1 as [| | | | | | e_d1 t_st1 | | | | | | |]; try (discriminate Hwa).
    destruct e_d1 as [| | | | | id1 t_d1 | | | | | | | |]; try (discriminate Hwa).
    destruct t_st1 as [| | | | | | | sid1 a_st1 |]; try (discriminate Hwa).
    destruct s1a2 as [| e_lhs2 e_rhs2 | | | | | | | | | | | |]; try (discriminate Hwa).
    destruct e_lhs2 as [| | | | | | | | | | | e_dr2 f_nw2 t_nw | |]; try (discriminate Hwa).
    destruct e_dr2 as [| | | | | | e_d2 t_st2 | | | | | | |]; try (discriminate Hwa).
    destruct e_d2 as [| | | | | id2 t_d2 | | | | | | | |]; try (discriminate Hwa).
    destruct t_st2 as [| | | | | | | sid2 a_st2 |]; try (discriminate Hwa).
    destruct e_rhs2 as [| | | | | | | | | bop2 er2_l er2_r t_add | | | |]; try (discriminate Hwa).
    destruct bop2; try (discriminate Hwa).
    destruct er2_l as [| | | | | t6' t_6' | | | | | | | |]; try (discriminate Hwa).
    destruct er2_r as [z_one t_one | | | | | | | | | | | | |]; try (discriminate Hwa).
    destruct s1b as [| e_lhs3 e_rhs3 | | | | | | | | | | | |]; try (discriminate Hwa).
    destruct e_lhs3 as [| | | | | | e_ptr3 t_ptr3 | | | | | | |]; try (discriminate Hwa).
    destruct e_ptr3 as [| | | | | | | | | bop3 ep3_l ep3_r t_padd | | | |]; try (discriminate Hwa).
    destruct bop3; try (discriminate Hwa).
    destruct ep3_l as [| | | | | | | | | | | e_dr3 f_ws t_arr3 | |]; try (discriminate Hwa).
    destruct e_dr3 as [| | | | | | e_d3 t_st3 | | | | | | |]; try (discriminate Hwa).
    destruct e_d3 as [| | | | | id3 t_d3 | | | | | | | |]; try (discriminate Hwa).
    destruct t_st3 as [| | | | | | | sid3 a_st3 |]; try (discriminate Hwa).
    destruct t_arr3 as [| | | | | t_elem z_arr a_arr | | |]; try (discriminate Hwa).
    destruct t_elem as [| | | | t_pe a_pe | | | |]; try (discriminate Hwa).
    destruct z_arr as [| p_arr |]; try (discriminate Hwa).
    destruct p_arr as [p_arr | p_arr |]; try (discriminate Hwa).
    destruct p_arr as [p_arr | p_arr |]; try (discriminate Hwa).
    destruct p_arr; try (discriminate Hwa).
    destruct ep3_r as [| | | | | t6'' t_6'' | | | | | | | |]; try (discriminate Hwa).
    destruct t_ptr3 as [| | | | t_p3 a_p3 | | | |]; try (discriminate Hwa).
    destruct s2; try (discriminate Hwa).
    destruct b; [| inv Hexec; repeat split; assumption].
    repeat match goal with Hp : (_ && _)%bool = true |- _ => apply andb_prop in Hp as [? ?] end.
    repeat match goal with Hp : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in Hp; subst end.
    match goal with Heq : Int.eq z_one Int.one = true |- _ => pose proof (Int.eq_spec z_one Int.one) as Hs; rewrite Heq in Hs; subst z_one end.
    destruct t_one as [| i_one s_one ? | | | | | | |]; try (discriminate); destruct i_one, s_one; try (discriminate).
    destruct t_add as [| i_add s_add ? | | | | | | |]; try (discriminate); destruct i_add, s_add; try (discriminate).
    destruct t_nw1 as [| i_n1 s_n1 ? | | | | | | |]; try (discriminate); destruct i_n1, s_n1; try (discriminate).
    destruct t_nw as [| i_n2 s_n2 ? | | | | | | |]; try (discriminate); destruct i_n2, s_n2; try (discriminate).
    destruct t_6' as [| i_6a s_6a ? | | | | | | |]; try (discriminate); destruct i_6a, s_6a; try (discriminate).
    destruct t_6'' as [| i_6b s_6b ? | | | | | | |]; try (discriminate); destruct i_6b, s_6b; try (discriminate).
    match goal with Hn : negb (Pos.eqb _ SC._data) = true |- _ => apply negb_true_iff in Hn; apply Pos.eqb_neq in Hn end.
    destruct Hnw as (nw & Hnw_r & Hnw_l).
    inv Hexec; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sassign _ _)) _ _ _ _ |- _ =>
      inv Hs; [match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha; congruence end
              | match goal with Ht : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Ht; congruence end] end].
    match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sassign _ _)) _ _ _ _ |- _ =>
      inv Hs; [| exfalso; match goal with Ht : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Ht; congruence end] end.
    match goal with Ht : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ =>
      inv Ht; match goal with He : eval_expr _ _ _ _ (Efield _ SC._numWalls _) _ |- _ =>
        eapply eval_ptr_struct_field_any in He; [| exact (WCP.wcp_fo_wcd_numWalls _ Hc) | cbn [access_mode tshort]; reflexivity | exact Hld];
        cbn [Mem.loadv] in He; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in He by (change Ptrofs.max_unsigned with 4294967295; lia);
        rewrite Hnw_l in He; ocs_clean_some end end.
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ SC._numWalls _) _) _ _ _ _ |- _ => inv Ha end.
    match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ SC._numWalls _) _ _ _ |- _ =>
      eapply eval_lvalue_ptr_field_any in Hlv;
        [| exact (WCP.wcp_fo_wcd_numWalls _ Hc)
         | rewrite PTree.gso by (apply not_eq_sym; assumption); exact Hld];
      destruct Hlv as (-> & -> & ->) end.
    ocs_inv_eexpr; rewrite PTree.gss in *; ocs_clean_some; cbn [typeof] in *.
    match goal with Hsb : sem_binary_operation _ Oadd (Vint _) _ (Vint _) _ _ = Some _ |- _ =>
      unfold sem_binary_operation, sem_add, classify_add, sem_binarith, sem_cast, classify_cast in Hsb;
      change Archi.ptr64 with false in Hsb; cbn in Hsb; inv Hsb end.
    match goal with Hcs : sem_cast _ _ (Tint I16 Signed _) _ = Some _ |- _ =>
      unfold sem_cast, classify_cast in Hcs; cbn in Hcs; inv Hcs end.
    match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      inv Hal; cbn [typeof access_mode tfloat tshort tptr tint tuint] in *; try (discriminate); try (match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end) end.
    match goal with Hst1 : Mem.storev Mint16signed _ _ _ = Some ?m1_ |- _ =>
      unfold Mem.storev in Hst1; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Hst1 by (change Ptrofs.max_unsigned with 4294967295; lia);
      rename Hst1 into Hst_nw; rename m1_ into m_nw end.
    match goal with Ha : exec_stmt _ _ _ _ m_nw (Sassign (Ederef (Ebinop Oadd _ _ _) _) _) _ _ _ _ |- _ => inv Ha end.
    match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
    match goal with He : eval_expr _ _ _ _ (Efield _ SC._walls _) _ |- _ => inv He end.
    match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ SC._walls _) _ _ _ |- _ =>
      eapply eval_lvalue_ptr_field_any in Hlv;
        [| exact (WCP.wcp_fo_wcd_walls _ Hc)
         | rewrite PTree.gso by (apply not_eq_sym; assumption); exact Hld];
      destruct Hlv as (-> & -> & ->) end.
    cbn [typeof] in *.
    match goal with Hd : deref_loc (Tarray _ _ _) _ _ _ _ _ |- _ => inv Hd; try (discriminate) end.
    ocs_inv_eexpr; rewrite PTree.gss in *; ocs_clean_some; cbn [typeof] in *.
    match goal with Hsb : sem_binary_operation _ Oadd (Vptr b_cd _) _ (Vint (Int.repr nw)) _ _ = Some _ |- _ =>
      unfold sem_binary_operation, sem_add, classify_add, sem_add_ptr_int in Hsb;
      cbn in Hsb; change Archi.ptr64 with false in Hsb; cbn in Hsb; inv Hsb end.
    match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      inv Hal; cbn [typeof access_mode tfloat tshort tptr tint tuint] in *; try (discriminate); try (match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end) end.
    match goal with Hst2 : Mem.storev Mptr m_nw _ _ = Some _ |- _ =>
      unfold Mem.storev in Hst2; rewrite Ptrofs.add_zero_l in Hst2;
      replace (Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr 24) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr nw)))))
        with (24 + 4 * nw) in Hst2
        by (unfold Ptrofs.of_ints, Ptrofs.mul, Ptrofs.add;
            rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia);
            rewrite !(Ptrofs.unsigned_repr 24), !(Ptrofs.unsigned_repr 4), !(Ptrofs.unsigned_repr nw) by (change Ptrofs.max_unsigned with 4294967295; lia);
            rewrite (Ptrofs.unsigned_repr (4 * nw)) by (change Ptrofs.max_unsigned with 4294967295; lia);
            rewrite (Ptrofs.unsigned_repr (24 + 4 * nw)) by (change Ptrofs.max_unsigned with 4294967295; lia); lia);
      rename Hst2 into Hst_ws end.
    assert (Hnw3 : nw <= 3).
    { pose proof (Mem.store_valid_access_3 _ _ _ _ _ _ Hst_ws) as [Hp _].
      assert (Hrp : 24 + 4 * nw <= 24 + 4 * nw < 24 + 4 * nw + size_chunk Mptr) by (cbv [size_chunk Mptr Archi.ptr64]; lia).
      destruct (Z_le_gt_dec nw 3); [exact l | exfalso; apply (Hperm (24 + 4 * nw) ltac:(lia));
        eapply Mem.perm_store_2; [exact Hst_nw | exact (Hp (24 + 4 * nw) Hrp)]]. }
    repeat (rewrite E0_left in * || rewrite E0_right in *).
    repeat split; try (rewrite PTree.gso by (apply not_eq_sym; assumption); exact Hld).
    + intros o Ho Hp; exact (Hperm o Ho (Mem.perm_store_2 _ _ _ _ _ _ Hst_nw _ _ _ _ (Mem.perm_store_2 _ _ _ _ _ _ Hst_ws _ _ _ _ Hp))).
    + rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_ws) by (right; cbv [size_chunk Mptr Archi.ptr64]; lia);
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_nw) by (right; cbn; lia); exact Hdy.
    + exists (nw + 1); split; [lia |].
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_ws) by (right; cbv [size_chunk Mptr Archi.ptr64]; lia).
      pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_nw) as Hls; cbn [Val.load_result] in Hls.
      rewrite Hls; f_equal; f_equal; rewrite Int.sign_ext_idem by lia;
      replace (Int.add (Int.repr nw) Int.one) with (Int.repr (nw + 1))
        by (unfold Int.add, Int.one; rewrite !Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia); reflexivity);
      apply OpSurfaceCollision.sign_ext_16_small; lia.
    + destruct Hdx as [dx0 Hdx0]; exists dx0;
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_ws) by (right; cbv [size_chunk Mptr Archi.ptr64]; lia);
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_nw) by (right; cbn; lia); exact Hdx0.
    + destruct Hdz as [dz0 Hdz0]; exists dz0;
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_ws) by (right; cbv [size_chunk Mptr Archi.ptr64]; lia);
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_nw) by (right; cbn; lia); exact Hdz0.
  - apply andb_prop in Hok as [H1 _]; exact (IHHexec Hld Hperm Hdy Hnw Hdx Hdz H1).
  - apply andb_prop in Hok as [H1 H2].
    destruct (IHHexec1 Hld Hperm Hdy Hnw Hdx Hdz H1) as (-> & Hld1 & Hp1 & Hdy1 & Hnw1 & Hdx1 & Hdz1).
    exact (IHHexec2 Hld1 Hp1 Hdy1 Hnw1 Hdx1 Hdz1 H2).
  - apply andb_prop in Hok as [H1 H2].
    destruct (IHHexec1 Hld Hperm Hdy Hnw Hdx Hdz H1) as (-> & Hld1 & Hp1 & Hdy1 & Hnw1 & Hdx1 & Hdz1).
    destruct (IHHexec2 Hld1 Hp1 Hdy1 Hnw1 Hdx1 Hdz1 H2) as (-> & Hld2 & Hp2 & Hdy2 & Hnw2 & Hdx2 & Hdz2).
    assert (Hlp : fwcfl_safe_y (Sloop s1 s2) = true) by (cbn; rewrite H1, H2; reflexivity).
    exact (IHHexec3 Hld2 Hp2 Hdy2 Hnw2 Hdx2 Hdz2 Hlp).
Qed.

Local Lemma op_fwcfl_preserves_y_nw :
  forall ge m v_sn b_cd dy0 t m' vres,
    OpSurfaceCollision.cenv_has_sc ge ->
    (forall o, o >= 40 -> ~ Mem.perm m b_cd o Cur Writable) ->
    Mem.load Mfloat32 m b_cd 4 = Some (Vsingle dy0) ->
    (exists nw, 0 <= nw <= 4 /\ Mem.load Mint16signed m b_cd 22 = Some (Vint (Int.repr nw))) ->
    (exists dx0, Mem.load Mfloat32 m b_cd 0 = Some (Vsingle dx0)) ->
    (exists dz0, Mem.load Mfloat32 m b_cd 8 = Some (Vsingle dz0)) ->
    eval_funcall function_entry2 ge m (Internal SC.f_find_wall_collisions_from_list)
      [v_sn; Vptr b_cd Ptrofs.zero] t m' vres ->
    t = E0 /\
    (forall o, o >= 40 -> ~ Mem.perm m' b_cd o Cur Writable) /\
    Mem.load Mfloat32 m' b_cd 4 = Some (Vsingle dy0) /\
    (exists nw', 0 <= nw' <= 4 /\ Mem.load Mint16signed m' b_cd 22 = Some (Vint (Int.repr nw'))) /\
    (exists dx', Mem.load Mfloat32 m' b_cd 0 = Some (Vsingle dx')) /\
    (exists dz', Mem.load Mfloat32 m' b_cd 8 = Some (Vsingle dz')).
Proof.
  intros ge m v_sn b_cd dy0 t m' vres Hc Hp Hdy Hnw Hdx Hdz Hfc; inv Hfc.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  cbn [fn_vars SC.f_find_wall_collisions_from_list] in *; match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [fn_params fn_temps SC.f_find_wall_collisions_from_list create_undef_temps bind_parameter_temps] in Hb; inv Hb end.
  match goal with Hf : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
    cbn [blocks_of_env empty_env PTree.elements] in Hf; inv Hf end.
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body SC.f_find_wall_collisions_from_list) _ _ _ _ |- _ =>
    eapply (exec_fwcfl_preserves_y_nw _ _ _ _ _ _ _ _ _ b_cd dy0 Hc) in Hx;
      [destruct Hx as (-> & _ & Hp' & Hdy' & Hnw' & Hdx' & Hdz'); repeat split; assumption
      | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); apply PTree.gss
      | exact Hp | exact Hdy | exact Hnw | exact Hdx | exact Hdz | vm_compute; reflexivity] end.
Qed.

Local Fixpoint fwc_safe_y (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn _ => true
  | Sset id _ => negb (Pos.eqb id SC._colData)
  | Sassign (Efield (Ederef (Etempvar id _) (Tstruct sid _)) fld t_nw) (Econst_int z t_z) =>
      Pos.eqb id SC._colData && Pos.eqb sid SC._WallCollisionData && Pos.eqb fld SC._numWalls &&
      Int.eq z Int.zero && match t_nw with Tint I16 Signed _ => true | _ => false end &&
      match t_z with Tint I32 Signed _ => true | _ => false end
  | Sassign (Efield (Evar id (Tstruct _ _)) _ _) _ => Pos.eqb id SC._gNumCalls
  | Sassign _ _ | Sbuiltin _ _ _ _ | Sgoto _ => false
  | Scall optid (Evar fid (Tfunction (_ :: Tpointer _ _ :: nil) _ _)) [_; Etempvar arg_id (Tpointer _ _)] =>
      Pos.eqb fid SC._find_wall_collisions_from_list && Pos.eqb arg_id SC._colData &&
      match optid with Some id => negb (Pos.eqb id SC._colData) | None => true end
  | Scall _ _ _ => false
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 => fwc_safe_y s1 && fwc_safe_y s2
  | Sswitch _ _ | Slabel _ _ => false
  end.

Local Lemma exec_fwc_preserves_y :
  forall ge e le m s t le' m' out b_cd b_nc b_fl dy0,
    OpSurfaceCollision.cenv_has_sc ge ->
    e ! SC._gNumCalls = None ->
    e ! SC._find_wall_collisions_from_list = None ->
    b_cd <> b_nc ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
    Genv.find_symbol ge SC._find_wall_collisions_from_list = Some b_fl ->
    Genv.find_funct_ptr ge b_fl = Some (Internal SC.f_find_wall_collisions_from_list) ->
    le ! SC._colData = Some (Vptr b_cd Ptrofs.zero) ->
    (forall o, o >= 40 -> ~ Mem.perm m b_cd o Cur Writable) ->
    Mem.load Mfloat32 m b_cd 4 = Some (Vsingle dy0) ->
    (exists nw, 0 <= nw <= 4 /\ Mem.load Mint16signed m b_cd 22 = Some (Vint (Int.repr nw))) ->
    (exists dx0, Mem.load Mfloat32 m b_cd 0 = Some (Vsingle dx0)) ->
    (exists dz0, Mem.load Mfloat32 m b_cd 8 = Some (Vsingle dz0)) ->
    fwc_safe_y s = true ->
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    t = E0 /\ le' ! SC._colData = Some (Vptr b_cd Ptrofs.zero) /\
    (forall o, o >= 40 -> ~ Mem.perm m' b_cd o Cur Writable) /\
    Mem.load Mfloat32 m' b_cd 4 = Some (Vsingle dy0) /\
    (exists nw', 0 <= nw' <= 4 /\ Mem.load Mint16signed m' b_cd 22 = Some (Vint (Int.repr nw'))) /\
    (exists dx', Mem.load Mfloat32 m' b_cd 0 = Some (Vsingle dx')) /\
    (exists dz', Mem.load Mfloat32 m' b_cd 8 = Some (Vsingle dz')).
Proof.
  intros ge e le m s t le' m' out b_cd b_nc b_fl dy0 Hc He_nc He_fl Hne Hsym_nc Hsym_fl Hfd_fl Hld Hperm Hdy Hnw Hdx Hdz Hok Hexec.
  induction Hexec; cbn [fwc_safe_y] in Hok; try (discriminate Hok); try (repeat split; assumption).
  - destruct a1; try (discriminate Hok); destruct a1; try (discriminate Hok).
    + (* gNumCalls.walls = ... *)
      destruct t0; try (discriminate Hok).
      apply Pos.eqb_eq in Hok; subst.
      inv H; [| cbn [typeof] in *; discriminate].
      match goal with He : eval_expr _ _ _ _ (Evar SC._gNumCalls _) _ |- _ =>
        inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar SC._gNumCalls _) _ _ _ |- _ =>
          inv Hl; [rewrite He_nc in *; discriminate | rewrite Hsym_nc in *; ocs_clean_some] end;
        match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; cbn [access_mode] in *; try (discriminate) end end.
      assert (Hu_nc : Mem.unchanged_on (fun b _ => b = b_cd) m m').
      { inv H2;
        [ match goal with Hs : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in Hs; eapply Mem.store_unchanged_on; [exact Hs | intros _ _ ->; exact (not_eq_sym Hne eq_refl)] end
        | match goal with Hs : Mem.storebytes _ _ _ _ = Some _ |- _ => eapply Mem.storebytes_unchanged_on; [exact Hs | intros _ _ ->; exact (not_eq_sym Hne eq_refl)] end
        | match goal with Hb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hb; match goal with Hs : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in Hs; eapply Mem.store_unchanged_on; [exact Hs | intros _ _ ->; exact (not_eq_sym Hne eq_refl)] end end ]. }
      repeat split; try exact Hld;
      [ intros o Ho Hp; apply (Hperm o Ho); destruct (Mem.unchanged_on_perm _ _ _ Hu_nc b_cd o Cur Writable eq_refl) as [_ Hbk];
        [eapply Mem.load_valid_access in Hdy as [Hpd _]; eapply Mem.perm_valid_block; exact (Hpd 4 ltac:(cbn; lia)) | exact (Hbk Hp)]
      | eapply Mem.load_unchanged_on; [exact Hu_nc | intros; reflexivity | exact Hdy]
      | destruct Hnw as (nw & Hr & Hl); exists nw; split; [exact Hr | eapply Mem.load_unchanged_on; [exact Hu_nc | intros; reflexivity | exact Hl]]
      | destruct Hdx as [dx0 Hl]; exists dx0; eapply Mem.load_unchanged_on; [exact Hu_nc | intros; reflexivity | exact Hl]
      | destruct Hdz as [dz0 Hl]; exists dz0; eapply Mem.load_unchanged_on; [exact Hu_nc | intros; reflexivity | exact Hl] ].
    + (* colData->numWalls = 0 *)
      destruct a1; try (discriminate Hok); destruct t0; try (discriminate Hok); destruct a2 as [z_0 t_z | | | | | | | | | | | | |]; try (discriminate Hok).
      repeat match goal with Hp : (_ && _)%bool = true |- _ => apply andb_prop in Hp as [? ?] end.
      repeat match goal with Hp : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in Hp; subst end.
      match goal with Heq : Int.eq z_0 Int.zero = true |- _ => pose proof (Int.eq_spec z_0 Int.zero) as Hs; rewrite Heq in Hs; subst z_0 end.
      destruct t as [| i_tnw s_tnw ? | | | | | | |]; try (discriminate); destruct i_tnw, s_tnw; try (discriminate).
      destruct t_z as [| i_tz s_tz ? | | | | | | |]; try (discriminate); destruct i_tz, s_tz; try (discriminate).
      destruct (eval_lvalue_ptr_field_any _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (WCP.wcp_fo_wcd_numWalls _ Hc) Hld H) as (-> & -> & ->).
      ocs_inv_eexpr; cbn [typeof] in *; match goal with Hcs : sem_cast (Vint Int.zero) _ (Tint I16 Signed _) _ = Some _ |- _ => unfold sem_cast, classify_cast in Hcs; cbn in Hcs; inv Hcs end.
      inv H2; cbn [typeof access_mode tfloat tshort tptr tint tuint] in *; try (discriminate); try (match goal with Hb : By_value _ = By_value _ |- _ => inv Hb end).
      match goal with Hst : Mem.storev Mint16signed _ _ _ = Some _ |- _ =>
        unfold Mem.storev in Hst; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Hst by (change Ptrofs.max_unsigned with 4294967295; lia);
        repeat split; try exact Hld;
        [ intros o Ho Hp; exact (Hperm o Ho (Mem.perm_store_2 _ _ _ _ _ _ Hst _ _ _ _ Hp))
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact Hdy | right; cbn; lia]
        | exists 0; split; [lia | pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hls; cbn [Val.load_result] in Hls; exact Hls]
        | destruct Hdx as [dx0 Hl]; exists dx0; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact Hl | right; cbn; lia]
        | destruct Hdz as [dz0 Hl]; exists dz0; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact Hl | right; cbn; lia] ]
      end.
  - apply negb_true_iff in Hok; apply Pos.eqb_neq in Hok.
    repeat split; try assumption; rewrite PTree.gso by (exact (not_eq_sym Hok)); exact Hld.
  - destruct a as [| | | | fid t_fn | | | | | | | | |]; try (discriminate Hok);
    destruct t_fn as [| | | | | | t_args t_res cc_fn | |]; try (discriminate Hok);
    destruct t_args as [| ta1 [| ta2 [| ? ?]]]; try (discriminate Hok);
    destruct ta2 as [| | | | ta2p aa2p | | | |]; try (discriminate Hok);
    match goal with Hel : eval_exprlist _ _ _ _ ?el _ _ |- _ => destruct el as [| b1 [| b2 [| ? ?]]]; try (discriminate Hok) end;
    destruct b2 as [| | | | | arg_id t_arg | | | | | | | |]; try (discriminate Hok);
    destruct t_arg as [| | | | t_ap a_ap | | | |]; try (discriminate Hok).
    repeat match goal with Hp : (_ && _)%bool = true |- _ => apply andb_prop in Hp as [? ?] end.
    repeat match goal with Hp : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in Hp; subst end.
    ocs_resolve_call SC._find_wall_collisions_from_list Hsym_fl Hfd_fl.
    repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
    match goal with He : eval_expr _ _ _ _ (Etempvar SC._colData _) _ |- _ =>
      apply OpMarioStep.eval_expr_Etempvar_inv in He; rewrite Hld in He; inv He end.
    match goal with Hcs : sem_cast (Vptr b_cd Ptrofs.zero) _ _ _ = Some _ |- _ =>
      unfold sem_cast, classify_cast in Hcs; cbn in Hcs; change Archi.ptr64 with false in Hcs; cbn in Hcs; inv Hcs end.
    match goal with Hfc : eval_funcall _ _ _ (Internal SC.f_find_wall_collisions_from_list) _ _ _ _ |- _ =>
      destruct (op_fwcfl_preserves_y_nw _ _ _ _ _ _ _ _ Hc Hperm Hdy Hnw Hdx Hdz Hfc) as (-> & Hp' & Hdy' & Hnw' & Hdx' & Hdz') end.
    repeat split; try assumption.
    destruct optid as [id |];
      [match goal with Hn : negb (Pos.eqb id SC._colData) = true |- _ => apply negb_true_iff in Hn; apply Pos.eqb_neq in Hn; cbn [set_opttemp]; rewrite PTree.gso by (exact (not_eq_sym Hn)); exact Hld end
      | exact Hld].
  - apply andb_prop in Hok as [H1 H2].
    destruct (IHHexec1 He_nc He_fl Hld Hperm Hdy Hnw Hdx Hdz H1) as (-> & Hld1 & Hp1 & Hdy1 & Hnw1 & Hdx1 & Hdz1).
    exact (IHHexec2 He_nc He_fl Hld1 Hp1 Hdy1 Hnw1 Hdx1 Hdz1 H2).
  - apply andb_prop in Hok as [H1 _]; exact (IHHexec He_nc He_fl Hld Hperm Hdy Hnw Hdx Hdz H1).
  - apply andb_prop in Hok as [H1 H2]; destruct b; [exact (IHHexec He_nc He_fl Hld Hperm Hdy Hnw Hdx Hdz H1) | exact (IHHexec He_nc He_fl Hld Hperm Hdy Hnw Hdx Hdz H2)].
  - apply andb_prop in Hok as [H1 _]; exact (IHHexec He_nc He_fl Hld Hperm Hdy Hnw Hdx Hdz H1).
  - apply andb_prop in Hok as [H1 H2].
    destruct (IHHexec1 He_nc He_fl Hld Hperm Hdy Hnw Hdx Hdz H1) as (-> & Hld1 & Hp1 & Hdy1 & Hnw1 & Hdx1 & Hdz1).
    exact (IHHexec2 He_nc He_fl Hld1 Hp1 Hdy1 Hnw1 Hdx1 Hdz1 H2).
  - apply andb_prop in Hok as [H1 H2].
    destruct (IHHexec1 He_nc He_fl Hld Hperm Hdy Hnw Hdx Hdz H1) as (-> & Hld1 & Hp1 & Hdy1 & Hnw1 & Hdx1 & Hdz1).
    destruct (IHHexec2 He_nc He_fl Hld1 Hp1 Hdy1 Hnw1 Hdx1 Hdz1 H2) as (-> & Hld2 & Hp2 & Hdy2 & Hnw2 & Hdx2 & Hdz2).
    assert (Hlp : fwc_safe_y (Sloop s1 s2) = true) by (cbn; rewrite H1, H2; reflexivity).
    exact (IHHexec3 He_nc He_fl Hld2 Hp2 Hdy2 Hnw2 Hdx2 Hdz2 Hlp).
Qed.

(** **UNCONDITIONAL `pos[1]` PRESERVATION ACROSS `M.f_resolve_and_return_wall_collisions`**:
    For ANY wall partition (static or dynamic, inbounds or out-of-bounds, 0 or >=1 hits),
    `M.f_resolve_and_return_wall_collisions(pos, offY, rad)` ALWAYS preserves `pos[1] = dy0`,
    writes ONLY `b_pos` and `gNumCalls`, and leaves valid `Vsingle`s at `pos[0]` and `pos[2]`. *)
Theorem op_rwr_preserves_y :
  forall lp m b_pos o_pos dx0 dy0 dz0 offY rad b_nc t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    let ge := globalenv lp in
    Ptrofs.unsigned o_pos + 12 <= Ptrofs.modulus ->
    b_nc <> b_pos -> Mem.valid_block m b_nc ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx0) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) ->
    Mem.loadv Mfloat32 m (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz0) ->
    eval_funcall function_entry2 ge m (Internal M.f_resolve_and_return_wall_collisions)
      [Vptr b_pos o_pos; Vsingle offY; Vsingle rad] t m' vres ->
    t = E0 /\
    Mem.unchanged_on (fun b _ => b <> b_pos /\ b <> b_nc) m m' /\
    exists dx' dz',
      Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 0))) = Some (Vsingle dx') /\
      Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 4))) = Some (Vsingle dy0) /\
      Mem.loadv Mfloat32 m' (Vptr b_pos (Ptrofs.add o_pos (Ptrofs.repr 8))) = Some (Vsingle dz').
Proof.
  intros lp m b_pos o_pos dx0 dy0 dz0 offY rad b_nc t m' vres Hcore ge Ho Hnc_pos Hvb_nc Hsym_nc Lp0 Lp1 Lp2 Hfun.
  pose proof (WCP.jrb_core_has_sc_cenv lp Hcore) as Hc.
  pose proof (JRBLinkCore.jrb_core_resolves_find_wall_collisions lp Hcore) as Hfwc_res.
  pose proof (JRBLinkCore.jrb_core_resolves_find_wall_collisions_from_list lp Hcore) as (b_fl & Hsym_fl & Hfd_fl).
  rewrite Genv.find_funct_find_funct_ptr in Hfd_fl.
  destruct (exec_rwr_with_fwc_spec_any_nh ge m b_pos o_pos dx0 dy0 dz0 offY rad b_nc t m' vres (fun _ _ => True)
              Hc Ho Hnc_pos Hfwc_res Lp0 Lp1 Lp2) as (-> & Hu_res & dx' & dz' & H0 & H1 & H2 & _);
    [| exact Hfun | split; [reflexivity | split; [exact Hu_res | exists dx', dz'; repeat split; assumption]]].
  intros b_cd m_pre t_c m_post v_c Hfresh Hperm40 _ Lx Ly Lz _ _ Hfc.
  assert (Hcd_nc : b_cd <> b_nc) by (intros ->; exact (Hfresh Hvb_nc)).
  destruct (CWS.op_fwc_writes_only lp (fun b _ => b <> b_cd /\ b <> b_nc) m_pre (Vptr b_cd Ptrofs.zero) b_nc t_c m_post v_c Hcore Hsym_nc
              (fun _ _ H0 _ H1 => proj1 H1 ltac:(congruence)) (fun _ H0 => proj2 H0 eq_refl) Hfc) as [-> Hu_fwc].
  inv Hfc; match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  cbn [fn_vars SC.f_find_wall_collisions] in *; match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [fn_params fn_temps SC.f_find_wall_collisions create_undef_temps bind_parameter_temps] in Hb; inv Hb end.
  match goal with Hf : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
    cbn [blocks_of_env empty_env PTree.elements] in Hf; inv Hf end.
  cbn [fn_body SC.f_find_wall_collisions] in *.
  (* Step past the 3 initial Sset statements + colData->numWalls = 0! *)
  OpMarioStep.step_seq_na; match goal with Hs : exec_stmt _ _ _ _ _ (Sset SC._numCollisions _) _ _ _ _ |- _ => inv Hs end.
  OpMarioStep.step_seq_na;
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'7 _) (Sset SC._x _)) _ _ _ _ |- _ =>
      inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end];
      repeat match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end end.
  OpMarioStep.step_seq_na;
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset SC._t'6 _) (Sset SC._z _)) _ _ _ _ |- _ =>
      inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end];
      repeat match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end end.
  OpMarioStep.step_seq_na.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ SC._numWalls _) _) _ _ _ _ |- _ =>
    inv Ha;
    match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ SC._numWalls _) _ _ _ |- _ =>
      eapply eval_lvalue_ptr_field_any in Hlv;
        [| exact (WCP.wcp_fo_wcd_numWalls _ Hc)
         | repeat (rewrite PTree.gso by (let H_ := fresh in intro H_; discriminate H_)); apply PTree.gss];
      destruct Hlv as (-> & -> & ->) end;
    ocs_inv_eexpr;
    match goal with Hcs : sem_cast (Vint (Int.repr 0)) _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hcs; unfold sem_cast, classify_cast in Hcs; cbn in Hcs; inv Hcs end;
    match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      inv Hal;
      match goal with Ham : access_mode _ = _ |- _ =>
        cbn [typeof access_mode tfloat tshort tptr tint tuint] in Ham; try (discriminate Ham); inv Ham end end end.
  match goal with Hst : Mem.storev Mint16signed _ _ _ = Some _ |- _ =>
    unfold Mem.storev in Hst; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Hst by (change Ptrofs.max_unsigned with 4294967295; lia);
    rename Hst into Hst0 end.
  match goal with Hrest : exec_stmt _ _ _ ?le_r ?m_r _ _ _ _ _ |- _ =>
    assert (Hld_cd : le_r ! SC._colData = Some (Vptr b_cd Ptrofs.zero)) by (repeat (rewrite PTree.gso by (let H_ := fresh in intro H_; discriminate H_)); apply PTree.gss);
    assert (Hperm0 : forall o, o >= 40 -> ~ Mem.perm m_r b_cd o Cur Writable)
      by (intros o Ho40 Hp; exact (Hperm40 o Ho40 (Mem.perm_store_2 _ _ _ _ _ _ Hst0 _ _ _ _ Hp)));
    assert (Hdy0 : Mem.load Mfloat32 m_r b_cd 4 = Some (Vsingle dy0))
      by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst0) by (right; cbn; lia); cbn [Mem.loadv] in Ly; rewrite Ptrofs.unsigned_repr in Ly by (change Ptrofs.max_unsigned with 4294967295; lia); exact Ly);
    assert (Hdx0 : exists dx, Mem.load Mfloat32 m_r b_cd 0 = Some (Vsingle dx))
      by (exists dx0; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst0) by (right; cbn; lia); cbn [Mem.loadv] in Lx; rewrite Ptrofs.unsigned_repr in Lx by (change Ptrofs.max_unsigned with 4294967295; lia); exact Lx);
    assert (Hdz0 : exists dz, Mem.load Mfloat32 m_r b_cd 8 = Some (Vsingle dz))
      by (exists dz0; rewrite (Mem.load_store_other _ _ _ _ _ _ Hst0) by (right; cbn; lia); cbn [Mem.loadv] in Lz; rewrite Ptrofs.unsigned_repr in Lz by (change Ptrofs.max_unsigned with 4294967295; lia); exact Lz);
    assert (Hnw0 : exists nw, 0 <= nw <= 4 /\ Mem.load Mint16signed m_r b_cd 22 = Some (Vint (Int.repr nw)))
      by (exists 0; split; [lia | pose proof (Mem.load_store_same _ _ _ _ _ _ Hst0) as Hls; cbn [Val.load_result] in Hls; exact Hls]);
    eapply (exec_fwc_preserves_y ge empty_env _ _ _ _ _ _ _ b_cd b_nc b_fl dy0 Hc (PTree.gempty _ _) (PTree.gempty _ _) Hcd_nc Hsym_nc Hsym_fl Hfd_fl Hld_cd Hperm0 Hdy0 Hnw0 Hdx0 Hdz0) in Hrest;
      [destruct Hrest as (_ & _ & _ & Hdy' & _ & [dx' Hdx'] & [dz' Hdz']) | vm_compute; reflexivity] end.
  split; [reflexivity | split; [exact Hu_fwc | exists dx', dz'; repeat split;
    try exact I; cbn [Mem.loadv]; rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); assumption]].
Qed.

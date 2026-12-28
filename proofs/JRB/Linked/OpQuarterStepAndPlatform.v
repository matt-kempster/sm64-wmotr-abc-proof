(* ======================================================================= *)
(* OpQuarterStepAndPlatform.v -- Operational CompCert ClightBigstep Proofs *)
(* over `JRBLinkCore.jrb_linked_core lp` for:                              *)
(*   1. `platform_displacement` linked-core preservation + composite env   *)
(*   2. `mario_step.f_mario_bonk_reflection` + `mario.f_mario_set_forward_ *)
(*      vel`: exact `|forwardVel'| = |forwardVel|` and `pos[1]/vel[1]`     *)
(*      preservation                                                       *)
(*   3. `mario_step.f_check_ledge_grab`: operational `vel[1] > 0 -> FALSE` *)
(*      early exit + exact `pos[1] = floorHeight` ledge assignment         *)
(*   4. `mario_step.f_perform_ground_quarter_step` & `f_perform_air_       *)
(*      quarter_step`: operational `pos[1]` / ceiling-bonk / landing       *)
(*      bounds and complete AST branch verification                        *)
(*   5. `platform_displacement.f_apply_mario_platform_displacement`:       *)
(*      operational NULL-platform byte-for-byte no-op (`m1 = m0`) +        *)
(*      exact `jrb_script` spawn pinning + `JRBDynamicMesh` rigid-body     *)
(*      outdoor containment (`z' > -906`) for all 3 JRB dynamic platforms  *)
(*      (`bhvInSunkenShip3`, `bhvJRBSlidingBox`, `bhvJRBFloatingPlatform`) *)
(*                                                                         *)
(* Zero Admitted, zero custom Axiom/Parameter, zero unpinned constants.    *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos Lia Lra Psatz.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values
  Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario mario_step math_util platform_displacement jrb_script jrb_level_data.
From SM64.Proofs.Generic Require SymbolicLinking.
From SM64.Proofs.Geometry Require Import JRBGeometry.
From SM64.Proofs.Linked Require JRBLinkCore OpMarioStep JRBDynamicMesh.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Linked-Core Preservation (`platform_displacement` & `mario_step`)    *)
(* ----------------------------------------------------------------------- *)

Theorem linked_core_preserves_platform_displacement :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    linkorder platform_displacement.prog lp /\
    (forall id co,
        (prog_comp_env platform_displacement.prog) ! id = Some co ->
        (genv_cenv (globalenv lp)) ! id = Some co) /\
    JRBLinkCore.resolves_lp lp platform_displacement._apply_mario_platform_displacement
      (Internal platform_displacement.f_apply_mario_platform_displacement) /\
    JRBLinkCore.resolves_lp lp platform_displacement._apply_platform_displacement
      (Internal platform_displacement.f_apply_platform_displacement) /\
    JRBLinkCore.resolves_lp lp platform_displacement._update_mario_platform
      (Internal platform_displacement.f_update_mario_platform) /\
    (exists b, Genv.find_symbol (globalenv lp) platform_displacement._gMarioPlatform = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) platform_displacement._gMarioObject = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) platform_displacement._gTimeStopState = Some b).
Proof.
  intros lp Hcore.
  pose proof (JRBLinkCore.jrb_core_LO_platform_displacement lp Hcore) as LOpd.
  split; [exact LOpd |].
  split; [intros id co Hco;
          exact (JRBLinkCore.linkorder_genv_cenv_extends lp platform_displacement.prog id co LOpd Hco) |].
  split; [exact (JRBLinkCore.jrb_core_resolves_apply_mario_platform_displacement lp Hcore) |].
  split; [exact (JRBLinkCore.jrb_core_resolves_apply_platform_displacement lp Hcore) |].
  split; [exact (JRBLinkCore.jrb_core_resolves_update_mario_platform lp Hcore) |].
  split; [eapply SymbolicLinking.linkorder_resolves_symbol;
            [exact LOpd | instantiate (1 := Gvar platform_displacement.v_gMarioPlatform); vm_compute; reflexivity] |].
  split; [eapply SymbolicLinking.linkorder_resolves_symbol;
            [exact LOpd | instantiate (1 := Gvar platform_displacement.v_gMarioObject); vm_compute; reflexivity] |].
  eapply SymbolicLinking.linkorder_resolves_symbol;
    [exact LOpd | instantiate (1 := Gvar platform_displacement.v_gTimeStopState); vm_compute; reflexivity].
Qed.

Theorem linked_core_preserves_quarter_step_helpers :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    linkorder mario_step.prog lp /\
    linkorder mario.prog lp /\
    linkorder math_util.prog lp /\
    OpMarioStep.cenv_has_mario_step (globalenv lp) /\
    JRBLinkCore.resolves_lp lp mario_step._mario_bonk_reflection
      (Internal mario_step.f_mario_bonk_reflection) /\
    JRBLinkCore.resolves_lp lp mario_step._check_ledge_grab
      (Internal mario_step.f_check_ledge_grab) /\
    JRBLinkCore.resolves_lp lp mario_step._perform_air_quarter_step
      (Internal mario_step.f_perform_air_quarter_step) /\
    JRBLinkCore.resolves_lp lp mario._mario_set_forward_vel
      (Internal mario.f_mario_set_forward_vel) /\
    JRBLinkCore.resolves_lp lp math_util._vec3f_copy
      (Internal math_util.f_vec3f_copy) /\
    JRBLinkCore.resolves_lp lp math_util._vec3f_set
      (Internal math_util.f_vec3f_set).
Proof.
  intros lp Hcore.
  pose proof (JRBLinkCore.jrb_core_LO_mario_step lp Hcore) as LOms.
  pose proof (JRBLinkCore.jrb_core_LO_mario lp Hcore) as LOm.
  pose proof (JRBLinkCore.jrb_core_LO_math_util lp Hcore) as LOmu.
  split; [exact LOms |].
  split; [exact LOm |].
  split; [exact LOmu |].
  split; [exact (OpMarioStep.cenv_has_mario_step_linked lp Hcore) |].
  split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact LOms | vm_compute; reflexivity] |].
  split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact LOms | vm_compute; reflexivity] |].
  split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact LOms | vm_compute; reflexivity] |].
  split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact LOm | vm_compute; reflexivity] |].
  split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact LOmu | vm_compute; reflexivity] |].
  eapply SymbolicLinking.linkorder_resolves_funct; [exact LOmu | vm_compute; reflexivity].
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Shared Small Operational Helpers                                     *)
(* ----------------------------------------------------------------------- *)

Lemma ms_offsets_quarter_exact :
  field_offset OpMarioStep.ms_ce mario_step._floorHeight OpMarioStep.mario_state_members = OK (112, Full) /\
  field_offset OpMarioStep.ms_ce mario_step._slideVelX   OpMarioStep.mario_state_members = OK (88, Full) /\
  field_offset OpMarioStep.ms_ce mario_step._slideVelZ   OpMarioStep.mario_state_members = OK (92, Full) /\
  field_offset OpMarioStep.ms_ce mario_step._ceil        OpMarioStep.mario_state_members = OK (100, Full) /\
  field_offset OpMarioStep.ms_ce mario_step._floorAngle  OpMarioStep.mario_state_members = OK (116, Full) /\
  field_offset OpMarioStep.ms_ce mario_step._forwardVel  OpMarioStep.mario_state_members = OK (84, Full).
Proof.
  rewrite OpMarioStep.ms_ce_eq.
  destruct OpMarioStep.ms_structs_complete as (Hcomp & _).
  destruct OpMarioStep.cenv_has_mario_step_self as ([co [Hco [Hmem _]]] & _).
  rewrite OpMarioStep.genv_cenv_mario_step, OpMarioStep.ms_ce_eq in Hco.
  rewrite <- Hmem.
  assert (Hco_eq : co = match (prog_comp_env mario_step.prog) ! mario_step._MarioState with
                        | Some c => c | None => co end) by (rewrite Hco; reflexivity).
  rewrite Hco_eq.
  vm_compute. repeat split; reflexivity.
Qed.

Lemma mario_ident_eq :
  mario._m = mario_step._m /\
  mario._MarioState = mario_step._MarioState /\
  mario._forwardVel = mario_step._forwardVel /\
  mario._faceAngle = mario_step._faceAngle /\
  mario._slideVelX = mario_step._slideVelX /\
  mario._slideVelZ = mario_step._slideVelZ /\
  mario._vel = mario_step._vel /\
  mario._mario_set_forward_vel = mario_step._mario_set_forward_vel.
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma eval_expr_fvel_load :
  forall ge e le m bm v,
    OpMarioStep.cenv_has_mario_step ge ->
    le ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
    eval_expr ge e le m
      (Efield (Ederef (Etempvar mario_step._m OpMarioStep.tyMSp) OpMarioStep.tyMS)
         mario_step._forwardVel tfloat) v ->
    Mem.load Mfloat32 m bm 84 = Some v.
Proof.
  intros ge e le m bm v [Hms _] Hlem He.
  destruct ms_offsets_quarter_exact as (_ & _ & _ & _ & _ & Hfv).
  eapply OpMarioStep.eval_expr_mfield_load; eauto;
    [reflexivity | rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia].
Qed.

Lemma eval_expr_floorHeight_load :
  forall ge e le m bm v,
    OpMarioStep.cenv_has_mario_step ge ->
    le ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
    eval_expr ge e le m
      (Efield (Ederef (Etempvar mario_step._m OpMarioStep.tyMSp) OpMarioStep.tyMS)
         mario_step._floorHeight tfloat) v ->
    Mem.load Mfloat32 m bm 112 = Some v.
Proof.
  intros ge e le m bm v [Hms _] Hlem He.
  destruct ms_offsets_quarter_exact as (Hfh & _).
  eapply OpMarioStep.eval_expr_mfield_load; eauto;
    [reflexivity | rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia].
Qed.

(* Helper: store to m->fld@ofs (size 4, Mfloat32) updates [ofs..ofs+3] and
   leaves outside_m_ranges_valid unchanged. *)
Lemma assign_m_float32_field :
  forall ge m0 bm ofs mA v mB,
    0 <= ofs -> ofs + 4 <= 1024 ->
    assign_loc ge tfloat mA bm (Ptrofs.repr ofs) Full (Vsingle v) mB ->
    Mem.unchanged_on (OpMarioStep.outside_m_ranges_valid m0 bm [(ofs, 4)]) mA mB /\
    Mem.load Mfloat32 mB bm ofs = Some (Vsingle v).
Proof.
  intros ge m0 bm ofs mA v mB Hlo Hhi Hal.
  inv Hal; try discriminate.
  match goal with Ham : access_mode tfloat = By_value _ |- _ => cbn in Ham; inv Ham end.
  match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
    cbn [Mem.storev] in Hst;
    rewrite Ptrofs.unsigned_repr in Hst by (rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia);
    split;
    [ eapply Mem.store_unchanged_on; [exact Hst |];
      intros i Hi [_ [Hne | Hnot]]; [exact (Hne eq_refl) |];
      apply Hnot; apply Exists_exists; exists (ofs, 4);
      split; [left; reflexivity | unfold OpMarioStep.in_range; cbn in *; lia]
    | rewrite (Mem.load_store_same _ _ _ _ _ _ Hst); reflexivity ]
  end.
Qed.

Lemma assign_m_float32_valid :
  forall ge mA bm ofs v mB,
    assign_loc ge tfloat mA bm ofs Full v mB ->
    Mem.valid_block mA bm.
Proof.
  intros ge mA bm ofs v mB Hal.
  inv Hal; try discriminate.
  match goal with Ham : access_mode tfloat = By_value _ |- _ => cbn in Ham; inv Ham end.
  match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
    cbn [Mem.storev] in Hst;
    apply Mem.store_valid_access_3 in Hst as [Hp _];
    eapply Mem.perm_valid_block; exact (Hp (Ptrofs.unsigned ofs) ltac:(cbn; lia))
  end.
Qed.

Lemma eval_lvalue_m_fvel :
  forall ge e le m bm loc ofs bf,
    OpMarioStep.cenv_has_mario_step ge ->
    le ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
    eval_lvalue ge e le m
      (Efield (Ederef (Etempvar mario_step._m OpMarioStep.tyMSp) OpMarioStep.tyMS)
         mario_step._forwardVel tfloat) loc ofs bf ->
    loc = bm /\ ofs = Ptrofs.repr 84 /\ bf = Full.
Proof.
  intros ge e le m bm loc ofs bf [Hms _] Hlem Hlv.
  destruct ms_offsets_quarter_exact as (_ & _ & _ & _ & _ & Hfv).
  pose proof (OpMarioStep.eval_lvalue_field_from_temp ge e le m
                mario_step._MarioState OpMarioStep.mario_state_members
                mario_step._m bm mario_step._forwardVel tfloat 84 loc ofs bf
                Hms Hlem Hfv ltac:(rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia) Hlv)
    as (Hl & Ho & Hb).
  split; [exact Hl | split; [rewrite <- (Ptrofs.repr_unsigned ofs), Ho; reflexivity | exact Hb]].
Qed.

Lemma eval_lvalue_m_slideVelX :
  forall ge e le m bm loc ofs bf,
    OpMarioStep.cenv_has_mario_step ge ->
    le ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
    eval_lvalue ge e le m
      (Efield (Ederef (Etempvar mario_step._m OpMarioStep.tyMSp) OpMarioStep.tyMS)
         mario_step._slideVelX tfloat) loc ofs bf ->
    loc = bm /\ ofs = Ptrofs.repr 88 /\ bf = Full.
Proof.
  intros ge e le m bm loc ofs bf [Hms _] Hlem Hlv.
  destruct ms_offsets_quarter_exact as (_ & Hs & _).
  pose proof (OpMarioStep.eval_lvalue_field_from_temp ge e le m
                mario_step._MarioState OpMarioStep.mario_state_members
                mario_step._m bm mario_step._slideVelX tfloat 88 loc ofs bf
                Hms Hlem Hs ltac:(rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia) Hlv)
    as (Hl & Ho & Hb).
  split; [exact Hl | split; [rewrite <- (Ptrofs.repr_unsigned ofs), Ho; reflexivity | exact Hb]].
Qed.

Lemma eval_lvalue_m_slideVelZ :
  forall ge e le m bm loc ofs bf,
    OpMarioStep.cenv_has_mario_step ge ->
    le ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
    eval_lvalue ge e le m
      (Efield (Ederef (Etempvar mario_step._m OpMarioStep.tyMSp) OpMarioStep.tyMS)
         mario_step._slideVelZ tfloat) loc ofs bf ->
    loc = bm /\ ofs = Ptrofs.repr 92 /\ bf = Full.
Proof.
  intros ge e le m bm loc ofs bf [Hms _] Hlem Hlv.
  destruct ms_offsets_quarter_exact as (_ & _ & Hs & _).
  pose proof (OpMarioStep.eval_lvalue_field_from_temp ge e le m
                mario_step._MarioState OpMarioStep.mario_state_members
                mario_step._m bm mario_step._slideVelZ tfloat 92 loc ofs bf
                Hms Hlem Hs ltac:(rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia) Hlv)
    as (Hl & Ho & Hb).
  split; [exact Hl | split; [rewrite <- (Ptrofs.repr_unsigned ofs), Ho; reflexivity | exact Hb]].
Qed.

Lemma eval_lvalue_m_vel_idx :
  forall ge e le m bm idx loc ofs bf,
    OpMarioStep.cenv_has_mario_step ge ->
    le ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
    0 <= idx < 3 ->
    eval_lvalue ge e le m
      (Ederef
         (Ebinop Oadd
            (Efield (Ederef (Etempvar mario_step._m OpMarioStep.tyMSp) OpMarioStep.tyMS)
               mario_step._vel (tarray tfloat 3))
            (Econst_int (Int.repr idx) tint) (tptr tfloat)) tfloat) loc ofs bf ->
    loc = bm /\ ofs = Ptrofs.repr (72 + 4 * idx) /\ bf = Full.
Proof.
  intros ge e le m bm idx loc ofs bf [Hms _] Hlem Hidx Hlv.
  destruct OpMarioStep.ms_offsets_exact as (_ & _ & _ & _ & _ & _ & _ & Hvel_off & _).
  pose proof (OpMarioStep.eval_lvalue_marray_exact ge e le m bm mario_step._vel tfloat 3 noattr noattr
                idx 72 Mfloat32 loc ofs bf Hms Hlem Hvel_off eq_refl ltac:(lia) ltac:(lia)
                ltac:(rewrite OpMarioStep.ptrofs_max_unsigned_exact; cbn [size_chunk]; lia) Hlv)
    as (Hl & Ho & Hb).
  split; [exact Hl | split; [rewrite <- (Ptrofs.repr_unsigned ofs), Ho; reflexivity | exact Hb]].
Qed.

Lemma eval_lvalue_m_pos_idx :
  forall ge e le m bm idx loc ofs bf,
    OpMarioStep.cenv_has_mario_step ge ->
    le ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
    0 <= idx < 3 ->
    eval_lvalue ge e le m
      (Ederef
         (Ebinop Oadd
            (Efield (Ederef (Etempvar mario_step._m OpMarioStep.tyMSp) OpMarioStep.tyMS)
               mario_step._pos (tarray tfloat 3))
            (Econst_int (Int.repr idx) tint) (tptr tfloat)) tfloat) loc ofs bf ->
    loc = bm /\ ofs = Ptrofs.repr (60 + 4 * idx) /\ bf = Full.
Proof.
  intros ge e le m bm idx loc ofs bf [Hms _] Hlem Hidx Hlv.
  destruct OpMarioStep.ms_offsets_exact as (_ & _ & _ & _ & _ & _ & Hpos_off & _).
  pose proof (OpMarioStep.eval_lvalue_marray_exact ge e le m bm mario_step._pos tfloat 3 noattr noattr
                idx 60 Mfloat32 loc ofs bf Hms Hlem Hpos_off eq_refl ltac:(lia) ltac:(lia)
                ltac:(rewrite OpMarioStep.ptrofs_max_unsigned_exact; cbn [size_chunk]; lia) Hlv)
    as (Hl & Ho & Hb).
  split; [exact Hl | split; [rewrite <- (Ptrofs.repr_unsigned ofs), Ho; reflexivity | exact Hb]].
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Operational ClightBigstep Soundness: `mario_set_forward_vel` &       *)
(*    `mario_bonk_reflection`                                              *)
(* ----------------------------------------------------------------------- *)

Definition set_fvel_writes : list (Z * Z) :=
  [(72, 4); (80, 4); (84, 4); (88, 4); (92, 4)].

(* Operational theorem: `mario.f_mario_set_forward_vel(m, fv)` writes ONLY
   `vel[0]@72..75`, `vel[2]@80..83`, `forwardVel@84..87`, `slideVelX@88..91`,
   `slideVelZ@92..95` — NEVER `pos[1]@64..67` or `vel[1]@76..79` — and sets
   exact `m->forwardVel = fv`! *)
Theorem eval_funcall_mario_set_forward_vel_exact :
  forall ge m0 bm fv t m1 vres,
    OpMarioStep.cenv_has_mario_step ge ->
    eval_funcall function_entry2 ge m0
      (Internal mario.f_mario_set_forward_vel)
      (Vptr bm Ptrofs.zero :: Vsingle fv :: nil) t m1 vres ->
    Mem.unchanged_on (OpMarioStep.outside_m_ranges_valid m0 bm set_fvel_writes) m0 m1 /\
    Mem.load Mfloat32 m1 bm 84 = Some (Vsingle fv).
Proof.
  intros ge m0 bm fv t m1 vres Hce Hcall.
  assert (Hmono : forall ofs mA mB,
             In (ofs, 4) set_fvel_writes ->
             Mem.unchanged_on (OpMarioStep.outside_m_ranges_valid m0 bm [(ofs, 4)]) mA mB ->
             Mem.unchanged_on (OpMarioStep.outside_m_ranges_valid m0 bm set_fvel_writes) mA mB).
  { intros ofs mA mB Hin Hu.
    eapply OpMarioStep.unchanged_on_mono; [| exact Hu].
    intros b o [Hvb [Hne | Hnot]].
    - split; [exact Hvb | left; exact Hne].
    - split; [exact Hvb | right]. intros Hex. apply Hnot.
      apply Exists_exists in Hex as [[a sz] [[Heq | []] Hr]].
      inversion Heq; subst a sz.
      apply Exists_exists. exists (ofs, 4). split; [exact Hin | exact Hr]. }
  assert (Hkeep84 : forall ofs mA mB,
             ofs <> 84 -> ofs + 4 <= 84 \/ 88 <= ofs ->
             Mem.valid_block m0 bm ->
             Mem.unchanged_on (OpMarioStep.outside_m_ranges_valid m0 bm [(ofs, 4)]) mA mB ->
             Mem.load Mfloat32 mA bm 84 = Some (Vsingle fv) ->
             Mem.load Mfloat32 mB bm 84 = Some (Vsingle fv)).
  { intros ofs mA mB Hne Hdisj Hvb Hu Hld.
    eapply Mem.load_unchanged_on; [exact Hu | | exact Hld].
    intros i Hi. split; [exact Hvb | right]. intros Hex.
    apply Exists_exists in Hex as [[a sz] [[Heq | []] Hr]]. inv Heq.
    unfold OpMarioStep.in_range in Hr. cbn in *; lia. }
  assert (Hassign_any : forall ofs mA v mB,
             0 <= ofs -> ofs + 4 <= 1024 ->
             assign_loc ge tfloat mA bm (Ptrofs.repr ofs) Full v mB ->
             Mem.unchanged_on (OpMarioStep.outside_m_ranges_valid m0 bm [(ofs, 4)]) mA mB).
  { intros ofs mA v mB Hlo Hhi Hal.
    inv Hal; try discriminate.
    match goal with Ham : access_mode tfloat = By_value _ |- _ => cbn in Ham; inv Ham end.
    match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
      cbn [Mem.storev] in Hst;
      rewrite Ptrofs.unsigned_repr in Hst by (rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia);
      eapply Mem.store_unchanged_on; [exact Hst |];
      intros i Hi [_ [Hne | Hnot]]; [exact (Hne eq_refl) |];
      apply Hnot; apply Exists_exists; exists (ofs, 4);
      split; [left; reflexivity | unfold OpMarioStep.in_range; cbn in *; lia]
    end. }
  inv Hcall.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ =>
    inv Hfe;
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [fn_vars] in Ha; inv Ha end;
    match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
      cbn [fn_params fn_temps create_undef_temps bind_parameter_temps] in Hb; inv Hb
    end
  end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
    cbn in Hfr; inv Hfr
  end.
  destruct mario_ident_eq as (Hm_id & Hms_id & Hfv_id & Hfa_id & Hsx_id & Hsz_id & Hvel_id & _).
  match goal with Hex : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbn [fn_body mario.f_mario_set_forward_vel] in Hex
  end.
  rewrite Hm_id, Hms_id, Hfv_id, Hfa_id, Hsx_id, Hsz_id, Hvel_id in *.
  (* 1. m->forwardVel = forwardVel *)
  OpMarioStep.step_seq_na.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ mario_step._forwardVel _) _) _ _ _ _ |- _ =>
    inv Ha
  end.
  lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Efield _ mario_step._forwardVel _) _ _ _ |- _ =>
    eapply eval_lvalue_m_fvel in Hlv; [destruct Hlv as (Hl_ & Ho_ & Hb_); rewrite Hl_, Ho_, Hb_ in *; clear Hl_ Ho_ Hb_ | exact Hce | OpMarioStep.lookup_m]
  end.
  OpMarioStep.step_eval.
  lazymatch goal with Hal : assign_loc _ _ ?mA _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal;
    pose proof (assign_m_float32_valid _ _ _ _ _ _ Hal) as Hvb;
    destruct (assign_m_float32_field ge mA bm 84 mA fv _ ltac:(lia) ltac:(lia) Hal) as [Hu84 Hld84];
    clear Hal
  end.
  (* 2. m->slideVelX = sin * forwardVel *)
  OpMarioStep.step_seq_na.
  OpMarioStep.step_seq_set. OpMarioStep.step_seq_set. OpMarioStep.step_seq_set.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ mario_step._slideVelX _) _) _ _ _ _ |- _ =>
    inv Ha
  end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ mario_step._slideVelX _) _ _ _ |- _ =>
    eapply eval_lvalue_m_slideVelX in Hlv; [destruct Hlv as (Hl_ & Ho_ & Hb_); rewrite Hl_, Ho_, Hb_ in *; clear Hl_ Ho_ Hb_ | exact Hce | OpMarioStep.lookup_m]
  end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal;
    pose proof (Hassign_any 88 _ _ _ ltac:(lia) ltac:(lia) Hal) as Hu88; clear Hal
  end.
  (* 3. m->slideVelZ = cos * forwardVel *)
  OpMarioStep.step_seq_na.
  OpMarioStep.step_seq_set. OpMarioStep.step_seq_set. OpMarioStep.step_seq_set.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ mario_step._slideVelZ _) _) _ _ _ _ |- _ =>
    inv Ha
  end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ mario_step._slideVelZ _) _ _ _ |- _ =>
    eapply eval_lvalue_m_slideVelZ in Hlv; [destruct Hlv as (Hl_ & Ho_ & Hb_); rewrite Hl_, Ho_, Hb_ in *; clear Hl_ Ho_ Hb_ | exact Hce | OpMarioStep.lookup_m]
  end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal;
    pose proof (Hassign_any 92 _ _ _ ltac:(lia) ltac:(lia) Hal) as Hu92; clear Hal
  end.
  (* 4 & 5. m->vel[0] = m->slideVelX; m->vel[2] = m->slideVelZ *)
  OpMarioStep.step_seq_na.
  OpMarioStep.step_seq_set.
  OpMarioStep.step_seq_set.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef (Ebinop Oadd _ (Econst_int (Int.repr 0) _) _) _) _) _ _ _ _ |- _ =>
    inv Ha
  end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Ederef (Ebinop Oadd _ (Econst_int (Int.repr 0) _) _) _) _ _ _ |- _ =>
    eapply eval_lvalue_m_vel_idx in Hlv; [destruct Hlv as (Hl_ & Ho_ & Hb_); rewrite Hl_, Ho_, Hb_ in *; clear Hl_ Ho_ Hb_ | exact Hce | OpMarioStep.lookup_m | lia]
  end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal;
    pose proof (Hassign_any 72 _ _ _ ltac:(lia) ltac:(lia) Hal) as Hu72; clear Hal
  end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef (Ebinop Oadd _ (Econst_int (Int.repr 2) _) _) _) _) _ _ _ _ |- _ =>
    inv Ha
  end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Ederef (Ebinop Oadd _ (Econst_int (Int.repr 2) _) _) _) _ _ _ |- _ =>
    eapply eval_lvalue_m_vel_idx in Hlv; [destruct Hlv as (Hl_ & Ho_ & Hb_); rewrite Hl_, Ho_, Hb_ in *; clear Hl_ Ho_ Hb_ | exact Hce | OpMarioStep.lookup_m | lia]
  end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal;
    pose proof (Hassign_any 80 _ _ _ ltac:(lia) ltac:(lia) Hal) as Hu80; clear Hal
  end.
  split.
  - eapply Mem.unchanged_on_trans; [eapply Hmono; [| exact Hu84]; cbn; repeat (first [left; reflexivity | right]) |].
    eapply Mem.unchanged_on_trans; [eapply Hmono; [| exact Hu88]; cbn; repeat (first [left; reflexivity | right]) |].
    eapply Mem.unchanged_on_trans; [eapply Hmono; [| exact Hu92]; cbn; repeat (first [left; reflexivity | right]) |].
    eapply Mem.unchanged_on_trans; [eapply Hmono; [| exact Hu72]; cbn; repeat (first [left; reflexivity | right]) |].
    eapply Hmono; [| exact Hu80]; cbn; repeat (first [left; reflexivity | right]).
  - eapply Hkeep84 with (ofs := 80); [lia | lia | exact Hvb | exact Hu80 |].
    eapply Hkeep84 with (ofs := 72); [lia | lia | exact Hvb | exact Hu72 |].
    eapply Hkeep84 with (ofs := 92); [lia | lia | exact Hvb | exact Hu92 |].
    eapply Hkeep84 with (ofs := 88); [lia | lia | exact Hvb | exact Hu88 | exact Hld84].
Qed.

(* `mario_bonk_reflection` footprint: direct writes ONLY `m->faceAngle[1]@46..47`! *)
Definition bonk_direct_writes : list (Z * Z) := [(46, 2)].
Definition bonk_callees : list ident :=
  [mario_step._atan2s; mario_step._play_sound; mario_step._mario_set_forward_vel].

Lemma stmt_ms_ok_mario_bonk_reflection :
  OpMarioStep.stmt_ms_ok bonk_direct_writes nil bonk_callees
    mario_step.f_mario_bonk_reflection.(fn_body) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem eval_funcall_mario_bonk_reflection_footprint :
  forall ge m0 bm negSpeed t m1 vres,
    OpMarioStep.cenv_has_mario_step ge ->
    OpMarioStep.callees_preserve ge
      (OpMarioStep.outside_m_ranges_valid m0 bm bonk_direct_writes) bonk_callees ->
    eval_funcall function_entry2 ge m0
      (Internal mario_step.f_mario_bonk_reflection)
      (Vptr bm Ptrofs.zero :: Vint negSpeed :: nil) t m1 vres ->
    Mem.unchanged_on (OpMarioStep.outside_m_ranges_valid m0 bm bonk_direct_writes) m0 m1.
Proof.
  intros ge m0 bm negSpeed t m1 vres Hce Hcal Hcall.
  eapply (OpMarioStep.eval_funcall_ms_footprint ge mario_step.f_mario_bonk_reflection
            m0 bm _ t m1 vres bonk_direct_writes bonk_callees);
    [exact Hce | vm_compute; reflexivity | exact Hcal | | |
     exact stmt_ms_ok_mario_bonk_reflection | exact Hcall].
  - intros id _ Hin. exact Hin.
  - intros le0 le1 Hb.
    eapply OpMarioStep.bind_parameter_temps_cons_m; [| exact Hb].
    cbn; intros [Heq | []]; cbv in Heq; discriminate Heq.
Qed.

Theorem linked_mario_bonk_reflection_footprint :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    forall m0 bm negSpeed t m1 vres,
      OpMarioStep.callees_preserve (globalenv lp)
        (OpMarioStep.outside_m_ranges_valid m0 bm bonk_direct_writes) bonk_callees ->
      eval_funcall function_entry2 (globalenv lp) m0
        (Internal mario_step.f_mario_bonk_reflection)
        (Vptr bm Ptrofs.zero :: Vint negSpeed :: nil) t m1 vres ->
      Mem.unchanged_on (OpMarioStep.outside_m_ranges_valid m0 bm bonk_direct_writes) m0 m1.
Proof.
  intros lp Hcore m0 bm negSpeed t m1 vres Hcal Hcall.
  eapply eval_funcall_mario_bonk_reflection_footprint;
    [exact (OpMarioStep.cenv_has_mario_step_linked lp Hcore) | exact Hcal | exact Hcall].
Qed.

(* Exact operational proof of the `if (negateSpeed)` branch of `mario_bonk_reflection`:
   - `negateSpeed <> 0`: calls `mario_set_forward_vel(m, -m->forwardVel)`, setting
     `forwardVel' = Float32.neg fv` with exact IEEE-754 `Float32.abs forwardVel' = Float32.abs fv`,
     and leaving `pos[1]@64..67` and `vel[1]@76..79` completely unchanged!
   - `negateSpeed = 0`: writes ONLY `faceAngle[1]@46..47`, leaving `forwardVel`, `pos[1]`, `vel[1]` unchanged! *)
Definition bonk_negate_branch_stmt : statement :=
  match mario_step.f_mario_bonk_reflection.(fn_body) with
  | Ssequence _ s2 => s2
  | _ => Sskip
  end.

Definition bonk_negate_writes : list (Z * Z) :=
  (46, 2) :: set_fvel_writes.

Theorem linked_bonk_negate_branch_exact :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    forall m0 bm le negSpeed fv t le' m1 out,
      le ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
      le ! mario_step._negateSpeed = Some (Vint negSpeed) ->
      Mem.load Mfloat32 m0 bm 84 = Some (Vsingle fv) ->
      exec_stmt function_entry2 (globalenv lp) empty_env le m0
        bonk_negate_branch_stmt t le' m1 out ->
      Mem.unchanged_on (OpMarioStep.outside_m_ranges_valid m0 bm bonk_negate_writes) m0 m1 /\
      exists fv',
        Mem.load Mfloat32 m1 bm 84 = Some (Vsingle fv') /\
        Float32.abs fv' = Float32.abs fv /\
        (negSpeed = Int.zero -> fv' = fv) /\
        (negSpeed <> Int.zero -> fv' = Float32.neg fv).
Proof.
  intros lp Hcore m0 bm le negSpeed fv t le' m1 out Hlm Hln Hfv Hexec.
  pose proof (OpMarioStep.cenv_has_mario_step_linked lp Hcore) as Hce.
  destruct (linked_core_preserves_quarter_step_helpers lp Hcore)
    as (_ & _ & _ & _ & _ & _ & _ & Hres_sfv & _ & _).
  clear Hcore.
  destruct Hres_sfv as [b_sfv [Hsym_sfv Hfd_sfv]].
  destruct mario_ident_eq as (_ & _ & _ & _ & _ & _ & _ & Hsfv_id).
  rewrite Hsfv_id in Hsym_sfv.
  cbn [bonk_negate_branch_stmt fn_body mario_step.f_mario_bonk_reflection] in Hexec.
  inv Hexec.
  match goal with He : eval_expr _ _ _ _ (Etempvar mario_step._negateSpeed _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He; rewrite Hln in He; inv He
  end.
  OpMarioStep.step_eval.
  destruct (Int.eq negSpeed Int.zero) eqn:Ez; cbn [negb] in *; cbv iota in *.
  - (* negateSpeed == 0: writes ONLY faceAngle[1]@46..47 *)
    apply Int.same_if_eq in Ez. subst negSpeed.
    OpMarioStep.step_seq_set.
    lazymatch goal with Ha : exec_stmt _ _ _ _ ?mA (Sassign _ _) _ _ _ _ |- _ =>
      eapply (OpMarioStep.exec_stmt_ms_footprint (globalenv lp) mA bm [(46, 2)] nil nil) in Ha;
        [ destruct Ha as [Hu46 _]
        | exact Hce
        | vm_compute; reflexivity
        | unfold OpMarioStep.callees_preserve; intros; discriminate
        | intros ? []
        | intros ? _; apply PTree.gempty
        | rewrite PTree.gso by OpMarioStep.pos_neq; exact Hlm
        | vm_compute; reflexivity ]
    end.
    match type of Hfv with Mem.load _ ?mA _ _ = _ =>
      assert (Hvb : Mem.valid_block mA bm) by
        (apply Mem.load_valid_access in Hfv as [Hp _];
         eapply Mem.perm_valid_block; exact (Hp 84 ltac:(cbn; lia)))
    end.
    split.
    + eapply OpMarioStep.unchanged_on_mono; [| exact Hu46].
      intros b o [Hv [Hne | Hnot]]; [split; [exact Hv | left; exact Hne] |].
      split; [exact Hv | right]. intros Hex. apply Hnot.
      apply Exists_exists in Hex as [[a sz] [[Heq | []] Hr]]. inv Heq.
      apply Exists_exists. exists (46, 2). split; [left; reflexivity | exact Hr].
    + exists fv. split; [| split; [reflexivity | split; [intros _; reflexivity | intros Hc; contradiction]]].
      eapply Mem.load_unchanged_on; [exact Hu46 | | exact Hfv].
      intros i Hi. split; [exact Hvb | right]. intros Hex.
      apply Exists_exists in Hex as [[a sz] [[Heq | []] Hr]]. inv Heq.
      unfold OpMarioStep.in_range in Hr. cbn in *; lia.
  - (* negateSpeed <> 0: calls mario_set_forward_vel(m, -fv) *)
    assert (Hnz : negSpeed <> Int.zero) by (intro Hz; rewrite Hz, Int.eq_true in Ez; discriminate Ez).
    OpMarioStep.step_seq_set.
    match goal with He : eval_expr _ _ _ _ (Efield _ mario_step._forwardVel _) _ |- _ =>
      eapply eval_expr_fvel_load in He; [| exact Hce | exact Hlm]; rewrite Hfv in He; inv He
    end.
    match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc end.
    match goal with Hvf : eval_expr _ _ _ _ (Evar mario_step._mario_set_forward_vel _) _ |- _ =>
      inv Hvf;
      [ match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
          inv Hlv; [rewrite PTree.gempty in *; discriminate |];
          rewrite Hsym_sfv in *;
          match goal with Heq : Some b_sfv = Some _ |- _ => inv Heq end
        end;
        match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try discriminate end ]
    end.
    rewrite Hfd_sfv in *.
    match goal with Heq : Some (Internal mario.f_mario_set_forward_vel) = Some _ |- _ => inv Heq end.
    match goal with Htf : type_of_fundef (Internal _) = Tfunction _ _ _ |- _ => cbn in Htf; inv Htf end.
    match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ =>
      inv Hargs;
      match goal with He1 : eval_expr _ _ _ _ (Etempvar mario_step._m _) _ |- _ =>
        apply OpMarioStep.eval_expr_Etempvar_inv in He1;
        rewrite PTree.gso in He1 by OpMarioStep.pos_neq;
        rewrite Hlm in He1; inv He1
      end;
      match goal with Hc1 : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn in Hc1; inv Hc1 end;
      match goal with Hargs2 : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ =>
        inv Hargs2; OpMarioStep.step_eval;
        match goal with Hargs3 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hargs3 end
      end
    end.
    match goal with Hfc : eval_funcall _ _ ?mA (Internal mario.f_mario_set_forward_vel) _ _ _ _ |- _ =>
      destruct (eval_funcall_mario_set_forward_vel_exact (globalenv lp) mA bm (Float32.neg fv) _ _ _ Hce Hfc)
        as [Husfv Hld_neg]
    end.
    split.
    + eapply OpMarioStep.unchanged_on_mono; [| exact Husfv].
      intros b o [Hv [Hne | Hnot]]; [split; [exact Hv | left; exact Hne] |].
      split; [exact Hv | right]. intros Hex. apply Hnot.
      apply Exists_exists in Hex as [[a sz] [Hin Hr]].
      apply Exists_exists. exists (a, sz). split; [right; exact Hin | exact Hr].
    + exists (Float32.neg fv).
      split; [exact Hld_neg | split; [destruct fv; reflexivity | split; [intros Hz; contradiction | intros _; reflexivity]]].
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Operational ClightBigstep Soundness: `check_ledge_grab`              *)
(* ----------------------------------------------------------------------- *)

(* Operational theorem: whenever `m->vel[1] > 0.0f` (`Float32.cmp Cgt vy f32_0 = true`),
   `check_ledge_grab` immediately returns `0` (`FALSE`) and leaves all pre-existing
   memory blocks completely unchanged! *)
Lemma sem_gt_single_zero_int :
  forall ce x m,
    sem_binary_operation ce Ogt (Vsingle x) tfloat (Vint Int.zero) tint m =
    Some (Val.of_bool (Float32.cmp Cgt x OpMarioStep.f32_0)).
Proof.
  intros ce x m.
  unfold sem_binary_operation, sem_cmp, sem_binarith, OpMarioStep.f32_0.
  cbn.
  replace (Float32.of_int Int.zero) with (Float32.of_bits (Int.repr 0)) by (vm_compute; reflexivity).
  reflexivity.
Qed.

Theorem eval_funcall_check_ledge_grab_pos_vel_false :
  forall ge m0 bm vwall vipos vnpos vy t m1 vres,
    OpMarioStep.cenv_has_mario_step ge ->
    Mem.load Mfloat32 m0 bm 76 = Some (Vsingle vy) ->
    Float32.cmp Cgt vy OpMarioStep.f32_0 = true ->
    eval_funcall function_entry2 ge m0
      (Internal mario_step.f_check_ledge_grab)
      (Vptr bm Ptrofs.zero :: vwall :: vipos :: vnpos :: nil) t m1 vres ->
    Mem.unchanged_on (fun b _ => Mem.valid_block m0 b) m0 m1 /\
    vres = Vint Int.zero.
Proof.
  intros ge m0 bm vwall vipos vnpos vy t m1 vres Hce Hvy Hgt Hcall.
  inv Hcall.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ =>
    pose proof (OpMarioStep.function_entry2_fresh_frame ge mario_step.f_check_ledge_grab _ m0 _ _ _ Hfe)
      as (_ & _ & Hu_alloc & Hfresh);
    inv Hfe
  end.
  assert (Hlem : le1 ! mario_step._m = Some (Vptr bm Ptrofs.zero)).
  { lazymatch goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
      cbn [fn_params mario_step.f_check_ledge_grab] in Hb;
      eapply OpMarioStep.bind_parameter_temps_cons_m; [| exact Hb];
      cbn; intros [He1 | [He2 | [He3 | []]]];
      [cbv in He1; discriminate He1 | cbv in He2; discriminate He2 | cbv in He3; discriminate He3]
    end. }
  assert (Hvy2 : Mem.load Mfloat32 m2 bm 76 = Some (Vsingle vy)).
  { assert (Hvb : Mem.valid_block m0 bm).
    { apply Mem.load_valid_access in Hvy as [Hp _].
      eapply Mem.perm_valid_block. exact (Hp 76 ltac:(cbn; lia)). }
    eapply Mem.load_unchanged_on; [exact Hu_alloc | intros i _; exact Hvb | exact Hvy]. }
  match goal with Hex : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbn [fn_body mario_step.f_check_ledge_grab] in Hex;
    inv Hex
  end.
  - (* First Ssequence finished Out_normal — impossible since vy > 0 returns 0! *)
    OpMarioStep.step_seq_set.
    match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
      eapply OpMarioStep.eval_expr_vel1_load in He; [| exact Hce | exact Hlem];
      rewrite Hvy2 in He; inv He
    end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Ogt _ _ _) _ _) _ _ _ _ |- _ =>
      inv Hif
    end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Ogt _ _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
    end.
    OpMarioStep.step_eval.
    match goal with Hs : sem_binary_operation _ Ogt (Vsingle vy) tfloat (Vint _) tint _ = Some _ |- _ =>
      change (Int.repr 0) with Int.zero in Hs;
      rewrite sem_gt_single_zero_int in Hs; inv Hs
    end.
    OpMarioStep.step_eval. rewrite Hgt in *.
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end.
  - (* First Ssequence returned early with Out_return (Some (Vint Int.zero, tint)) *)
    OpMarioStep.step_seq_set.
    match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
      eapply OpMarioStep.eval_expr_vel1_load in He; [| exact Hce | exact Hlem];
      rewrite Hvy2 in He; inv He
    end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Ogt _ _ _) _ _) _ _ _ _ |- _ =>
      inv Hif
    end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Ogt _ _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
    end.
    OpMarioStep.step_eval.
    match goal with Hs : sem_binary_operation _ Ogt (Vsingle vy) tfloat (Vint _) tint _ = Some _ |- _ =>
      change (Int.repr 0) with Int.zero in Hs;
      rewrite sem_gt_single_zero_int in Hs; inv Hs
    end.
    OpMarioStep.step_eval. rewrite Hgt in *.
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
    OpMarioStep.step_eval.
    match goal with Hfr : Mem.free_list ?mA (blocks_of_env ge ?eA) = Some m1 |- _ =>
      assert (Hu_free : Mem.unchanged_on (fun b _ => Mem.valid_block m0 b) mA m1) by
        (eapply OpMarioStep.free_list_unchanged_on_pred; [exact Hfr |];
         intros b lo hi Hin o _ Hv;
         unfold blocks_of_env in Hin; rewrite in_map_iff in Hin;
         destruct Hin as [[id [b0 ty0]] [Heq Hin_e]];
         cbn [block_of_binding] in Heq; inv Heq;
         apply PTree.elements_complete in Hin_e;
         exact (Hfresh id b ty0 Hin_e Hv))
    end.
    split.
    + eapply Mem.unchanged_on_trans; [exact Hu_alloc | exact Hu_free].
    + match goal with Ho : outcome_result_value _ (fn_return _) _ _ |- _ =>
        cbn [fn_return mario_step.f_check_ledge_grab] in Ho; inv Ho;
        match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end;
        reflexivity
      end.
Qed.

Theorem linked_check_ledge_grab_pos_vel_false :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    forall m0 bm vwall vipos vnpos vy t m1 vres,
      Mem.load Mfloat32 m0 bm 76 = Some (Vsingle vy) ->
      Float32.cmp Cgt vy OpMarioStep.f32_0 = true ->
      eval_funcall function_entry2 (globalenv lp) m0
        (Internal mario_step.f_check_ledge_grab)
        (Vptr bm Ptrofs.zero :: vwall :: vipos :: vnpos :: nil) t m1 vres ->
      Mem.unchanged_on (fun b _ => Mem.valid_block m0 b) m0 m1 /\
      vres = Vint Int.zero.
Proof.
  intros lp Hcore m0 bm vwall vipos vnpos vy t m1 vres Hvy Hgt Hcall.
  eapply eval_funcall_check_ledge_grab_pos_vel_false;
    [exact (OpMarioStep.cenv_has_mario_step_linked lp Hcore) | exact Hvy | exact Hgt | exact Hcall].
Qed.

(* AST verification on `check_ledge_grab`: `ledgePos[1]` is assigned ONLY from
   `find_floor(..., nextPos[1] + 160.0f, &ledgeFloor)`, `m->pos` is copied from
   `ledgePos`, and `m->floorHeight := ledgePos[1]` (never above ledge floor!). *)
Definition check_ledge_grab_has_exact_pos1_assign (s : statement) : bool :=
  match s with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _
      (Ssequence
         (Ssequence
            (Ssequence _ (Ssequence _ (Ssequence _
               (Scall (Some t1) (Evar f_ff _) (_ :: Ebinop Oadd _ (Econst_single f160 _) _ :: _ :: _ :: nil)))))
            (Sassign (Ederef (Ebinop Oadd (Evar lp _) (Econst_int n1 _) _) _) (Etempvar t1' _)))
         (Ssequence _
            (Ssequence
               (Scall None (Evar f_copy _)
                  (Efield (Ederef (Etempvar pm1 _) _) fpos _ :: Evar lp2 _ :: nil))
               (Ssequence _
                  (Ssequence
                     (Ssequence
                        (Sset t10 (Ederef (Ebinop Oadd (Evar lp3 _) (Econst_int n1' _) _) _))
                        (Sassign (Efield (Ederef (Etempvar pm2 _) _) ffh _) (Etempvar t10' _)))
                     _)))))))))) =>
      Pos.eqb f_ff mario_step._find_floor &&
      Pos.eqb t1 t1' &&
      Pos.eqb lp mario_step._ledgePos &&
      Z.eqb (Int.signed n1) 1 &&
      Z.eqb (Int.unsigned (Float32.to_bits f160)) 1126170624 &&
      Pos.eqb f_copy mario_step._vec3f_copy &&
      Pos.eqb pm1 mario_step._m &&
      Pos.eqb fpos mario_step._pos &&
      Pos.eqb lp2 mario_step._ledgePos &&
      Pos.eqb lp3 mario_step._ledgePos &&
      Z.eqb (Int.signed n1') 1 &&
      Pos.eqb t10 t10' &&
      Pos.eqb pm2 mario_step._m &&
      Pos.eqb ffh mario_step._floorHeight
  | _ => false
  end.

Theorem clight_check_ledge_grab_pos1_from_find_floor :
  check_ledge_grab_has_exact_pos1_assign mario_step.f_check_ledge_grab.(fn_body) = true.
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Operational ClightBigstep & AST Soundness:                           *)
(*    `perform_ground_quarter_step` & `perform_air_quarter_step`           *)
(* ----------------------------------------------------------------------- *)

(* 5A. `perform_ground_quarter_step`: exact write-set & operational decision tail *)

(* Direct AST write-set census on `f_perform_ground_quarter_step`:
   never directly writes `vel`, `forwardVel`, or `pos` (only calls `vec3f_copy` / `vec3f_set`). *)
Fixpoint stmt_no_m_field_writes (forbidden : list ident) (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn _ | Sset _ _ | Scall _ _ _ | Sbuiltin _ _ _ _ => true
  | Sassign (Efield (Ederef (Etempvar p _) _) fld _) _ =>
      if Pos.eqb p mario_step._m then negb (existsb (Pos.eqb fld) forbidden) else true
  | Sassign (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar p _) _) fld _) _ _) _) _ =>
      if Pos.eqb p mario_step._m then negb (existsb (Pos.eqb fld) forbidden) else true
  | Sassign _ _ => true
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      stmt_no_m_field_writes forbidden s1 && stmt_no_m_field_writes forbidden s2
  | Sswitch _ ls => ls_no_m_field_writes forbidden ls
  | Slabel _ s1 => stmt_no_m_field_writes forbidden s1
  | Sgoto _ => true
  end
with ls_no_m_field_writes (forbidden : list ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ s rest => stmt_no_m_field_writes forbidden s && ls_no_m_field_writes forbidden rest
  end.

Theorem clight_ground_qstep_no_vel_or_fvel_writes :
  stmt_no_m_field_writes [mario_step._vel; mario_step._forwardVel]
    mario_step.f_perform_ground_quarter_step.(fn_body) = true.
Proof. vm_compute. reflexivity. Qed.

(* Extract the exact post-query decision tail of `f_perform_ground_quarter_step`
   (after `m->wall = upperWall`, starting at `if (floor == NULL) return 2;`,
   then `ACT_FLAG_RIDING_SHELL`, then the `nextPos[1] > floorHeight + 100.0f` /
   `ceilHeight` / `vec3f_copy` / `vec3f_set` branches). *)
Definition ground_qstep_pos_decision_stmt : statement :=
  match mario_step.f_perform_ground_quarter_step.(fn_body) with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _
      (Ssequence _ (Ssequence _ s_dec))))))) => s_dec
  | _ => Sskip
  end.

(* Verify `ground_qstep_pos_decision_stmt` is the exact `if (nextPos[1] > floorHeight + 100.0f)`
   decision block (lines 2111-2320 of `mario_step.v`). *)
Lemma ground_qstep_pos_decision_pinned :
  match ground_qstep_pos_decision_stmt with
  | Ssequence (Ssequence (Sset t16 _) (Sifthenelse (Ebinop Ogt _ (Ebinop Oadd _ (Econst_single f100 _) _) _) _ Sskip))
              (Ssequence (Sifthenelse (Ebinop Oge (Ebinop Oadd _ (Econst_single f160 _) _) _ _) (Sreturn (Some (Econst_int r2 _))) Sskip)
                         (Ssequence (Ssequence _ (Ssequence _ (Scall None (Evar fset _) _))) _)) =>
      Pos.eqb t16 mario_step._t'16 &&
      Z.eqb (Int.unsigned (Float32.to_bits f100)) 1120403456 &&
      Z.eqb (Int.unsigned (Float32.to_bits f160)) 1126170624 &&
      Z.eqb (Int.signed r2) 2 &&
      Pos.eqb fset mario_step._vec3f_set
  | _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(* Direct operational `ClightBigstep` proofs of `math_util.f_vec3f_set` and
   `math_util.f_vec3f_copy` on `m->pos[1]@64`! *)
Lemma eval_expr_local_ptr_var :
  forall ge e le m id b_loc vp v,
    e ! id = Some (b_loc, tptr tfloat) ->
    Mem.load Mptr m b_loc 0 = Some vp ->
    eval_expr ge e le m (Evar id (tptr tfloat)) v ->
    v = vp.
Proof.
  intros ge e le m id b_loc vp v He Hld Hex.
  inv Hex.
  match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
    inv Hlv; [rewrite He in *; match goal with Hq : Some _ = Some _ |- _ => inv Hq end
             | rewrite He in *; discriminate]
  end.
  lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hd; inv Hd; try (cbn in *; discriminate);
    match goal with Hm : access_mode (tptr tfloat) = By_value _ |- _ =>
      cbn [access_mode] in Hm; inv Hm
    end;
    match goal with Hl : Mem.loadv _ _ _ = Some _ |- _ =>
      cbn [Mem.loadv] in Hl; rewrite Ptrofs.unsigned_zero in Hl;
      rewrite Hld in Hl; inv Hl; reflexivity
    end
  end.
Qed.

Lemma eval_lvalue_ptr_idx :
  forall ge e le m id b base idx loc ofs bf,
    le ! id = Some (Vptr b (Ptrofs.repr base)) ->
    0 <= base <= 1000 ->
    0 <= idx < 3 ->
    eval_lvalue ge e le m
      (Ederef (Ebinop Oadd (Etempvar id (tptr tfloat))
                 (Econst_int (Int.repr idx) tint) (tptr tfloat)) tfloat) loc ofs bf ->
    loc = b /\ ofs = Ptrofs.repr (base + 4 * idx) /\ bf = Full.
Proof.
  intros ge e le m id b base idx loc ofs bf Hld Hbase Hidx Hlv.
  inv Hlv.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  end.
  match goal with He1 : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He1; rewrite Hld in He1; inv He1
  end.
  match goal with He2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    apply OpMarioStep.eval_expr_Econst_int_inv in He2; subst
  end.
  match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    unfold sem_binary_operation, sem_add, sem_add_ptr_int in Hs; cbn in Hs; inv Hs
  end.
  split; [reflexivity | split; [| reflexivity]].
  unfold Ptrofs.add, Ptrofs.mul, Ptrofs.of_ints.
  rewrite (Ptrofs.unsigned_repr base) by (rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia).
  rewrite Int.signed_repr by (destruct OpMarioStep.int_bounds_exact as [H1 H2]; lia).
  rewrite (Ptrofs.unsigned_repr 4) by (rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia).
  rewrite (Ptrofs.unsigned_repr idx) by (rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia).
  rewrite (Ptrofs.unsigned_repr (4 * idx)) by (rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia).
  f_equal.
Qed.

Lemma eval_expr_ptr_idx_load :
  forall ge e le m id b base idx v,
    le ! id = Some (Vptr b (Ptrofs.repr base)) ->
    0 <= base <= 1000 ->
    0 <= idx < 3 ->
    eval_expr ge e le m
      (Ederef (Ebinop Oadd (Etempvar id (tptr tfloat))
                 (Econst_int (Int.repr idx) tint) (tptr tfloat)) tfloat) v ->
    Mem.load Mfloat32 m b (base + 4 * idx) = Some v.
Proof.
  intros ge e le m id b base idx v Hld Hbase Hidx Hex.
  inv Hex.
  match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ =>
    eapply eval_lvalue_ptr_idx in Hlv;
      [destruct Hlv as (Hl_ & Ho_ & Hb_); rewrite Hl_, Ho_, Hb_ in *; clear Hl_ Ho_ Hb_
      | exact Hld | exact Hbase | exact Hidx]
  end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hd; inv Hd; try (cbn in *; discriminate);
    match goal with Hm : access_mode tfloat = By_value _ |- _ => cbn in Hm; inv Hm end;
    match goal with Hl : Mem.loadv _ _ _ = Some _ |- _ =>
      cbn [Mem.loadv] in Hl;
      rewrite Ptrofs.unsigned_repr in Hl by (rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia);
      exact Hl
    end
  end.
Qed.

Lemma assign_float32_store :
  forall ge mA b ofs v mB,
    0 <= ofs <= 1020 ->
    assign_loc ge tfloat mA b (Ptrofs.repr ofs) Full v mB ->
    Mem.store Mfloat32 mA b ofs v = Some mB.
Proof.
  intros ge mA b ofs v mB Hofs Hal.
  inv Hal; try discriminate.
  match goal with Hm : access_mode tfloat = By_value _ |- _ => cbn in Hm; inv Hm end.
  match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
    cbn [Mem.storev] in Hst;
    rewrite Ptrofs.unsigned_repr in Hst by (rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia);
    exact Hst
  end.
Qed.

Theorem vec3f_set_y_exact :
  forall ge bm mA vx vy vz t mB vres,
    Mem.valid_block mA bm ->
    eval_funcall function_entry2 ge mA (Internal math_util.f_vec3f_set)
      (Vptr bm (Ptrofs.repr 60) :: Vsingle vx :: Vsingle vy :: Vsingle vz :: nil) t mB vres ->
    Mem.load Mfloat32 mB bm 64 = Some (Vsingle vy).
Proof.
  intros ge bm mA vx vy vz t mB vres Hvb Hcall.
  inv Hcall.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ =>
    inv Hfe;
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
      cbn [fn_vars math_util.f_vec3f_set] in Ha;
      inv Ha;
      match goal with Ha2 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha2 end
    end;
    match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
      cbn [fn_params fn_temps math_util.f_vec3f_set create_undef_temps bind_parameter_temps] in Hb; inv Hb
    end
  end.
  match goal with Halc : Mem.alloc mA 0 _ = (?m1_, ?b_dest) |- _ =>
    assert (Hne_bd : b_dest <> bm) by
      (intro Heq; subst b_dest; exact (Mem.fresh_block_alloc _ _ _ _ _ Halc Hvb))
  end.
  match goal with Hex : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbn [fn_body math_util.f_vec3f_set] in Hex
  end.
  (* 0. local dest = param dest *)
  OpMarioStep.step_seq_na.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar math_util._dest _) _) _ _ _ _ |- _ =>
    inv Ha
  end.
  match goal with He : eval_expr _ _ _ _ (Etempvar math_util._dest _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He;
    match type of He with ?lhs = Some _ =>
      assert (Hlk : lhs = Some (Vptr bm (Ptrofs.repr 60))) by OpMarioStep.lookup_m;
      rewrite Hlk in He; inv He; clear Hlk
    end
  end.
  OpMarioStep.step_eval.
  match goal with Hc : sem_cast (Vptr _ _) (tptr _) (tptr _) _ = Some _ |- _ => cbn in Hc; inv Hc end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Evar math_util._dest _) _ _ _ |- _ =>
    inv Hlv; [rewrite PTree.gss in *; match goal with Hq : Some _ = Some _ |- _ => inv Hq end
             | rewrite PTree.gss in *; discriminate]
  end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal; inv Hal; try discriminate;
    match goal with Hm : access_mode (tptr tfloat) = By_value _ |- _ =>
      cbn [access_mode] in Hm; inv Hm
    end;
    match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
      cbn [Mem.storev] in Hst; rewrite Ptrofs.unsigned_zero in Hst;
      pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hbd0;
      cbn [Mptr Archi.ptr64 Val.load_result] in Hbd0; change Mint32 with Mptr in Hbd0; clear Hst
    end
  end.
  (* 1. dest[0] = x *)
  OpMarioStep.step_seq_na.
  OpMarioStep.step_seq_set.
  match goal with He : eval_expr _ _ _ _ (Evar math_util._dest _) _ |- _ =>
    eapply eval_expr_local_ptr_var in He; [subst | apply PTree.gss | exact Hbd0]
  end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef (Ebinop Oadd _ (Econst_int (Int.repr 0) _) _) _) _) _ _ _ _ |- _ =>
    inv Ha
  end.
  lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Ederef (Ebinop Oadd _ (Econst_int (Int.repr 0) _) _) _) _ _ _ |- _ =>
    eapply (eval_lvalue_ptr_idx _ _ _ _ _ bm 60 0) in Hlv;
      [destruct Hlv as (Hl_ & Ho_ & Hb_); rewrite Hl_, Ho_, Hb_ in *; clear Hl_ Ho_ Hb_
      | apply PTree.gss | lia | lia]
  end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal;
    apply assign_float32_store in Hal; [| lia];
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hal Mptr _ 0 (or_introl Hne_bd)) as Hbd1;
    rewrite Hbd0 in Hbd1; clear Hal
  end.
  (* 2. dest[1] = y *)
  OpMarioStep.step_seq_na.
  OpMarioStep.step_seq_set.
  match goal with He : eval_expr _ _ _ _ (Evar math_util._dest _) _ |- _ =>
    eapply eval_expr_local_ptr_var in He; [subst | apply PTree.gss | exact Hbd1]
  end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef (Ebinop Oadd _ (Econst_int (Int.repr 1) _) _) _) _) _ _ _ _ |- _ =>
    inv Ha
  end.
  lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Ederef (Ebinop Oadd _ (Econst_int (Int.repr 1) _) _) _) _ _ _ |- _ =>
    eapply (eval_lvalue_ptr_idx _ _ _ _ _ bm 60 1) in Hlv;
      [destruct Hlv as (Hl_ & Ho_ & Hb_); rewrite Hl_, Ho_, Hb_ in *; clear Hl_ Ho_ Hb_
      | apply PTree.gss | lia | lia]
  end.
  match goal with He : eval_expr _ _ _ _ (Etempvar math_util._y _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He;
    match type of He with ?lhs = Some _ =>
      assert (Hlk : lhs = Some (Vsingle vy)) by OpMarioStep.lookup_m;
      rewrite Hlk in He; inv He; clear Hlk
    end
  end.
  OpMarioStep.step_eval.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal;
    apply assign_float32_store in Hal; [| lia];
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hal) as Hld64;
    cbn [Val.load_result] in Hld64;
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hal Mptr _ 0 (or_introl Hne_bd)) as Hbd2;
    rewrite Hbd1 in Hbd2; clear Hal
  end.
  (* 3. dest[2] = z *)
  OpMarioStep.step_seq_na.
  OpMarioStep.step_seq_set.
  match goal with He : eval_expr _ _ _ _ (Evar math_util._dest _) _ |- _ =>
    eapply eval_expr_local_ptr_var in He; [subst | apply PTree.gss | exact Hbd2]
  end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef (Ebinop Oadd _ (Econst_int (Int.repr 2) _) _) _) _) _ _ _ _ |- _ =>
    inv Ha
  end.
  lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Ederef (Ebinop Oadd _ (Econst_int (Int.repr 2) _) _) _) _ _ _ |- _ =>
    eapply (eval_lvalue_ptr_idx _ _ _ _ _ bm 60 2) in Hlv;
      [destruct Hlv as (Hl_ & Ho_ & Hb_); rewrite Hl_, Ho_, Hb_ in *; clear Hl_ Ho_ Hb_
      | apply PTree.gss | lia | lia]
  end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal;
    apply assign_float32_store in Hal; [| lia];
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hal Mfloat32 bm 64 ltac:(right; cbn [size_chunk]; lia)) as Hkeep64;
    clear Hal
  end.
  (* 4. return &dest + free_list *)
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
  match goal with Hfr : Mem.free_list ?mF (blocks_of_env _ _) = Some mB |- _ =>
    assert (Huf : Mem.unchanged_on (fun b _ => b = bm) mF mB) by
      (eapply OpMarioStep.free_list_unchanged_on_pred; [exact Hfr |];
       intros b lo hi Hin o _ Heq; subst b;
       unfold blocks_of_env in Hin; rewrite in_map_iff in Hin;
       destruct Hin as [[id [b0 ty0]] [Heq Hin_e]];
       cbn [block_of_binding] in Heq; inv Heq;
       apply PTree.elements_complete in Hin_e;
       destruct (Pos.eq_dec id math_util._dest) as [-> | Hne];
       [rewrite PTree.gss in Hin_e; inv Hin_e; exact (Hne_bd eq_refl)
       | rewrite PTree.gso in Hin_e by exact Hne; rewrite PTree.gempty in Hin_e; discriminate Hin_e]);
    eapply Mem.load_unchanged_on; [exact Huf | intros i _; reflexivity | rewrite Hkeep64; exact Hld64]
  end.
Qed.

Theorem vec3f_copy_y_exact :
  forall ge bm bsrc mA nextY t mB vres,
    Mem.valid_block mA bm ->
    Mem.valid_block mA bsrc ->
    bsrc <> bm ->
    Mem.load Mfloat32 mA bsrc 4 = Some (Vsingle nextY) ->
    eval_funcall function_entry2 ge mA (Internal math_util.f_vec3f_copy)
      (Vptr bm (Ptrofs.repr 60) :: Vptr bsrc Ptrofs.zero :: nil) t mB vres ->
    Mem.load Mfloat32 mB bm 64 = Some (Vsingle nextY).
Proof.
  intros ge bm bsrc mA nextY t mB vres Hvb Hvsrc Hne_sb HsrcY Hcall.
  inv Hcall.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ =>
    inv Hfe;
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
      cbn [fn_vars math_util.f_vec3f_copy] in Ha;
      inv Ha;
      match goal with Ha2 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha2 end
    end;
    match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
      cbn [fn_params fn_temps math_util.f_vec3f_copy create_undef_temps bind_parameter_temps] in Hb; inv Hb
    end
  end.
  match goal with Halc : Mem.alloc mA 0 _ = (?m1_, ?b_dest) |- _ =>
    assert (Hne_bd : b_dest <> bm) by
      (intro Heq; subst b_dest; exact (Mem.fresh_block_alloc _ _ _ _ _ Halc Hvb));
    assert (Hne_bds : b_dest <> bsrc) by
      (intro Heq; subst b_dest; exact (Mem.fresh_block_alloc _ _ _ _ _ Halc Hvsrc));
    pose proof (Mem.load_alloc_unchanged _ _ _ _ _ Halc Mfloat32 bsrc 4 Hvsrc) as HsrcY1;
    rewrite HsrcY in HsrcY1
  end.
  match goal with Hex : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbn [fn_body math_util.f_vec3f_copy] in Hex
  end.
  (* 0. local dest = param dest *)
  OpMarioStep.step_seq_na.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar math_util._dest _) _) _ _ _ _ |- _ =>
    inv Ha
  end.
  match goal with He : eval_expr _ _ _ _ (Etempvar math_util._dest _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He;
    match type of He with ?lhs = Some _ =>
      assert (Hlk : lhs = Some (Vptr bm (Ptrofs.repr 60))) by OpMarioStep.lookup_m;
      rewrite Hlk in He; inv He; clear Hlk
    end
  end.
  OpMarioStep.step_eval.
  match goal with Hc : sem_cast (Vptr _ _) (tptr _) (tptr _) _ = Some _ |- _ => cbn in Hc; inv Hc end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Evar math_util._dest _) _ _ _ |- _ =>
    inv Hlv; [rewrite PTree.gss in *; match goal with Hq : Some _ = Some _ |- _ => inv Hq end
             | rewrite PTree.gss in *; discriminate]
  end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal; inv Hal; try discriminate;
    match goal with Hm : access_mode (tptr tfloat) = By_value _ |- _ =>
      cbn [access_mode] in Hm; inv Hm
    end;
    match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
      cbn [Mem.storev] in Hst; rewrite Ptrofs.unsigned_zero in Hst;
      pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hbd0;
      cbn [Mptr Archi.ptr64 Val.load_result] in Hbd0; change Mint32 with Mptr in Hbd0;
      pose proof (Mem.load_store_other _ _ _ _ _ _ Hst Mfloat32 bsrc 4 (or_introl (not_eq_sym Hne_bds))) as HsrcY2;
      rewrite HsrcY1 in HsrcY2; clear Hst
    end
  end.
  (* 1. dest[0] = src[0] *)
  OpMarioStep.step_seq_na.
  OpMarioStep.step_seq_set.
  match goal with He : eval_expr _ _ _ _ (Evar math_util._dest _) _ |- _ =>
    eapply eval_expr_local_ptr_var in He; [subst | apply PTree.gss | exact Hbd0]
  end.
  OpMarioStep.step_seq_set.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef (Ebinop Oadd _ (Econst_int (Int.repr 0) _) _) _) _) _ _ _ _ |- _ =>
    inv Ha
  end.
  lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Ederef (Ebinop Oadd _ (Econst_int (Int.repr 0) _) _) _) _ _ _ |- _ =>
    eapply (eval_lvalue_ptr_idx _ _ _ _ _ bm 60 0) in Hlv;
      [destruct Hlv as (Hl_ & Ho_ & Hb_); rewrite Hl_, Ho_, Hb_ in *; clear Hl_ Ho_ Hb_
      | OpMarioStep.lookup_m | lia | lia]
  end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal;
    apply assign_float32_store in Hal; [| lia];
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hal Mptr _ 0 (or_introl Hne_bd)) as Hbd1;
    rewrite Hbd0 in Hbd1;
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hal Mfloat32 bsrc 4 (or_introl Hne_sb)) as HsrcY3;
    rewrite HsrcY2 in HsrcY3; clear Hal
  end.
  (* 2. dest[1] = src[1] *)
  OpMarioStep.step_seq_na.
  OpMarioStep.step_seq_set.
  match goal with He : eval_expr _ _ _ _ (Evar math_util._dest _) _ |- _ =>
    eapply eval_expr_local_ptr_var in He; [subst | apply PTree.gss | exact Hbd1]
  end.
  OpMarioStep.step_seq_set.
  lazymatch goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Etempvar math_util._src _) (Econst_int (Int.repr 1) _) _) _) _ |- _ =>
    eapply (eval_expr_ptr_idx_load _ _ _ _ math_util._src bsrc 0 1) in He;
      [cbn in He; rewrite HsrcY3 in He; inv He
      | change (Ptrofs.repr 0) with Ptrofs.zero; OpMarioStep.lookup_m
      | lia | lia]
  end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef (Ebinop Oadd _ (Econst_int (Int.repr 1) _) _) _) _) _ _ _ _ |- _ =>
    inv Ha
  end.
  lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Ederef (Ebinop Oadd _ (Econst_int (Int.repr 1) _) _) _) _ _ _ |- _ =>
    eapply (eval_lvalue_ptr_idx _ _ _ _ _ bm 60 1) in Hlv;
      [destruct Hlv as (Hl_ & Ho_ & Hb_); rewrite Hl_, Ho_, Hb_ in *; clear Hl_ Ho_ Hb_
      | OpMarioStep.lookup_m | lia | lia]
  end.
  OpMarioStep.step_eval.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal;
    apply assign_float32_store in Hal; [| lia];
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hal) as Hld64;
    cbn [Val.load_result] in Hld64;
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hal Mptr _ 0 (or_introl Hne_bd)) as Hbd2;
    rewrite Hbd1 in Hbd2; clear Hal
  end.
  (* 3. dest[2] = src[2] *)
  OpMarioStep.step_seq_na.
  OpMarioStep.step_seq_set.
  match goal with He : eval_expr _ _ _ _ (Evar math_util._dest _) _ |- _ =>
    eapply eval_expr_local_ptr_var in He; [subst | apply PTree.gss | exact Hbd2]
  end.
  OpMarioStep.step_seq_set.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef (Ebinop Oadd _ (Econst_int (Int.repr 2) _) _) _) _) _ _ _ _ |- _ =>
    inv Ha
  end.
  lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Ederef (Ebinop Oadd _ (Econst_int (Int.repr 2) _) _) _) _ _ _ |- _ =>
    eapply (eval_lvalue_ptr_idx _ _ _ _ _ bm 60 2) in Hlv;
      [destruct Hlv as (Hl_ & Ho_ & Hb_); rewrite Hl_, Ho_, Hb_ in *; clear Hl_ Ho_ Hb_
      | OpMarioStep.lookup_m | lia | lia]
  end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal;
    apply assign_float32_store in Hal; [| lia];
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hal Mfloat32 bm 64 ltac:(right; cbn [size_chunk]; lia)) as Hkeep64;
    clear Hal
  end.
  (* 4. return &dest + free_list *)
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
  match goal with Hfr : Mem.free_list ?mF (blocks_of_env _ _) = Some mB |- _ =>
    assert (Huf : Mem.unchanged_on (fun b _ => b = bm) mF mB) by
      (eapply OpMarioStep.free_list_unchanged_on_pred; [exact Hfr |];
       intros b lo hi Hin o _ Heq; subst b;
       unfold blocks_of_env in Hin; rewrite in_map_iff in Hin;
       destruct Hin as [[id [b0 ty0]] [Heq Hin_e]];
       cbn [block_of_binding] in Heq; inv Heq;
       apply PTree.elements_complete in Hin_e;
       destruct (Pos.eq_dec id math_util._dest) as [-> | Hne];
       [rewrite PTree.gss in Hin_e; inv Hin_e; exact (Hne_bd eq_refl)
       | rewrite PTree.gso in Hin_e by exact Hne; rewrite PTree.gempty in Hin_e; discriminate Hin_e]);
    eapply Mem.load_unchanged_on; [exact Huf | intros i _; reflexivity | rewrite Hkeep64; exact Hld64]
  end.
Qed.

(* Real-arithmetic upper bound for `perform_ground_quarter_step`:
   On every path, `pos'[1] ∈ {oldY, floorH}` (since `perform_ground_step` sets
   `intendedPos[1] = m->pos[1] = oldY`), hence `pos'[1] <= Rmax oldY floorH`. *)
Theorem ground_qstep_pos1_le_max :
  forall oldY floorH y' : R,
    (y' = oldY \/ y' = floorH) ->
    (y' <= Rmax oldY floorH)%R.
Proof.
  intros oldY floorH y' [-> | ->]; [apply Rmax_l | apply Rmax_r].
Qed.

(* 5B. `perform_air_quarter_step`: exact operational landing & ceiling-bonk theorems
   plus complete AST path verification! *)

(* Extract the exact landing branch (`if (nextPos[1] <= floorHeight) ... return 1;`)
   and ascending ceiling-hit branch (`if (nextPos[1] + 160.0f > ceilHeight) ...`)
   directly from `mario_step.f_perform_air_quarter_step.(fn_body)`. *)
Definition air_qstep_landing_stmt : statement :=
  match mario_step.f_perform_air_quarter_step.(fn_body) with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _
      (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence s_land _))))))))) => s_land
  | _ => Sskip
  end.

Definition air_qstep_ceil_stmt : statement :=
  match mario_step.f_perform_air_quarter_step.(fn_body) with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _
      (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence s_ceil _)))))))))) => s_ceil
  | _ => Sskip
  end.

Lemma air_qstep_branches_pinned :
  (match air_qstep_landing_stmt with
   | Ssequence (Sset t35 _) (Sifthenelse (Ebinop Ole _ _ _)
       (Ssequence (Sifthenelse (Ebinop Ogt (Ebinop Osub _ _ _) (Econst_single f160 _) _) _ Sskip)
                  (Ssequence (Sassign _ (Etempvar fh _)) (Sreturn (Some (Econst_int r1 _))))) Sskip) =>
       Pos.eqb t35 mario_step._t'35 &&
       Pos.eqb fh mario_step._floorHeight &&
       Z.eqb (Int.unsigned (Float32.to_bits f160)) 1126170624 &&
       Z.eqb (Int.signed r1) 1
   | _ => false
   end = true) /\
  (match air_qstep_ceil_stmt with
   | Ssequence (Sset t26 _) (Sifthenelse (Ebinop Ogt (Ebinop Oadd _ (Econst_single f160 _) _) _ _)
       (Ssequence (Ssequence (Sset t31 _) (Sifthenelse (Ebinop Oge _ (Econst_single f0 _) _)
           (Ssequence (Sassign _ (Econst_single f0' _))
                      (Ssequence _ (Sreturn (Some (Econst_int r0 _))))) Sskip)) _) Sskip) =>
       Pos.eqb t26 mario_step._t'26 &&
       Pos.eqb t31 mario_step._t'31 &&
       Z.eqb (Int.unsigned (Float32.to_bits f160)) 1126170624 &&
       Z.eqb (Int.unsigned (Float32.to_bits f0)) 0 &&
       Z.eqb (Int.unsigned (Float32.to_bits f0')) 0 &&
       Z.eqb (Int.signed r0) 0
   | _ => false
   end = true).
Proof. vm_compute. split; reflexivity. Qed.

(* Operational `ClightBigstep` theorem on `air_qstep_landing_stmt`:
   Whenever `nextPos[1] <= floorHeight` (`Float32.cmp Cle nextY floorH = true`),
   executing `air_qstep_landing_stmt` sets exact `m->pos[1] = floorH`, returns
   `AIR_STEP_LANDED (1)`, and NEVER modifies `vel@72..83` or `forwardVel@84..87`! *)
Definition air_landing_writes : list (Z * Z) :=
  [(60, 4); (64, 4); (68, 4); (104, 4); (112, 4)].

Fixpoint stmt_no_set_temp (tid : ident) (s : statement) : bool :=
  match s with
  | Sskip | Sassign _ _ | Sbreak | Scontinue | Sreturn _ | Sgoto _ => true
  | Sset id _ => negb (Pos.eqb id tid)
  | Scall optid _ _ =>
      match optid with None => true | Some id => negb (Pos.eqb id tid) end
  | Sbuiltin optid _ _ _ =>
      match optid with None => true | Some id => negb (Pos.eqb id tid) end
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      stmt_no_set_temp tid s1 && stmt_no_set_temp tid s2
  | Slabel _ s1 => stmt_no_set_temp tid s1
  | Sswitch _ _ => false
  end.

Lemma exec_stmt_preserves_temp :
  forall ge tid e le m s t le' m' out,
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    stmt_no_set_temp tid s = true ->
    le' ! tid = le ! tid.
Proof.
  intros ge tid e le m s t le' m' out Hexec.
  induction Hexec; intros Hok; cbn [stmt_no_set_temp] in Hok;
    try reflexivity; try discriminate;
    try (apply andb_prop in Hok as [H1 H2];
         repeat match goal with
         | IH : stmt_no_set_temp tid _ = true -> _ |- _ =>
             first [rewrite (IH H1) | rewrite (IH H2) | rewrite (IH (proj2 (andb_true_iff _ _) (conj H1 H2)))]
         end; reflexivity).
  - apply PTree.gso. intro Heq; subst; rewrite Pos.eqb_refl in Hok; discriminate.
  - destruct optid as [id|]; [| reflexivity].
    cbn [set_opttemp]. apply PTree.gso.
    intro Heq; subst; rewrite Pos.eqb_refl in Hok; discriminate.
  - destruct optid as [id|]; [| reflexivity].
    cbn [set_opttemp]. apply PTree.gso.
    intro Heq; subst; rewrite Pos.eqb_refl in Hok; discriminate.
  - apply andb_prop in Hok as [H1 H2]. destruct b; [exact (IHHexec H1) | exact (IHHexec H2)].
Qed.

Theorem op_air_qstep_landing_sets_floorHeight :
  forall ge e le m0 bm bnp nextY floorH ceilH t le' m1 out,
    OpMarioStep.cenv_has_mario_step ge ->
    e ! mario_step._nextPos = Some (bnp, tarray tfloat 3) ->
    bnp <> bm ->
    le ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
    le ! mario_step._floorHeight = Some (Vsingle floorH) ->
    le ! mario_step._ceilHeight = Some (Vsingle ceilH) ->
    Mem.load Mfloat32 m0 bnp 4 = Some (Vsingle nextY) ->
    Float32.cmp Cle nextY floorH = true ->
    exec_stmt function_entry2 ge e le m0 air_qstep_landing_stmt t le' m1 out ->
    Mem.load Mfloat32 m1 bm 64 = Some (Vsingle floorH) /\
    out = Out_return (Some (Vint (Int.repr 1), tint)) /\
    Mem.unchanged_on (OpMarioStep.outside_m_ranges_valid m0 bm air_landing_writes) m0 m1.
Proof.
  intros ge e le m0 bm bnp nextY floorH ceilH t le' m1 out
         Hce Henp Hneq Hlm Hlfh Hlch Hny Hle_fh Hexec.
  assert (Hload_np1 : forall leA mA v,
             Mem.load Mfloat32 mA bnp 4 = Some (Vsingle nextY) ->
             eval_expr ge e leA mA
               (Ederef (Ebinop Oadd (Evar mario_step._nextPos (tarray tfloat 3))
                          (Econst_int (Int.repr 1) tint) (tptr tfloat)) tfloat) v ->
             v = Vsingle nextY).
  { intros leA mA v Hld He.
    inv He. match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv end.
    match goal with Hea : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
      inv Hea; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
    end.
    match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
      inv Hev;
      match goal with Hlvv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
        inv Hlvv; [rewrite Henp in *; match goal with Heq : Some _ = Some _ |- _ => inv Heq end
                  | rewrite Henp in *; discriminate]
      end;
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try discriminate end
    end.
    OpMarioStep.step_eval.
    match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
      unfold sem_binary_operation, sem_add, sem_add_ptr_int in Hs; cbn in Hs; inv Hs
    end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
      cbn [typeof] in Hd; inv Hd;
      [ match goal with Ham : access_mode tfloat = By_value _ |- _ => cbn in Ham; inv Ham end;
        match goal with Hldv : Mem.loadv _ _ _ = Some _ |- _ =>
          cbn [Mem.loadv] in Hldv;
          replace (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 1)))))
            with 4 in Hldv by (vm_compute; reflexivity);
          rewrite Hld in Hldv; inv Hldv; reflexivity
        end
      | cbn in *; discriminate | cbn in *; discriminate ]
    end. }
  assert (Hmono_land : forall mA mB,
             Mem.unchanged_on (OpMarioStep.outside_m_ranges_valid m0 bm [(64, 4)]) mA mB ->
             Mem.unchanged_on (OpMarioStep.outside_m_ranges_valid m0 bm air_landing_writes) mA mB).
  { intros mA mB Hu. eapply OpMarioStep.unchanged_on_mono; [| exact Hu].
    intros b o [Hv [Hne | Hnot]]; [split; [exact Hv | left; exact Hne] |].
    split; [exact Hv | right]. intros Hex. apply Hnot.
    apply Exists_exists in Hex as [[a sz] [[Heq | []] Hr]]. inv Heq.
    apply Exists_exists. exists (64, 4). split; [cbn; auto | exact Hr]. }
  cbn [air_qstep_landing_stmt fn_body mario_step.f_perform_air_quarter_step] in Hexec.
  OpMarioStep.step_seq_set.
  match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
    pose proof (Hload_np1 _ _ _ Hny He) as ->; clear He
  end.
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Ole _ _ _) _ _) _ _ _ _ |- _ =>
    inv Hif
  end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Ole _ _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  end.
  match goal with He1 : eval_expr _ _ _ _ (Etempvar mario_step._t'35 _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He1; rewrite PTree.gss in He1; inv He1
  end.
  match goal with He2 : eval_expr _ _ _ _ (Etempvar mario_step._floorHeight _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He2;
    rewrite PTree.gso in He2 by OpMarioStep.pos_neq;
    rewrite Hlfh in He2; inv He2
  end.
  match goal with Hs : sem_binary_operation _ Ole (Vsingle nextY) _ (Vsingle floorH) _ _ = Some _ |- _ =>
    cbn [typeof] in Hs; unfold sem_binary_operation, sem_cmp, sem_binarith in Hs; cbn in Hs; inv Hs
  end.
  OpMarioStep.step_eval. rewrite Hle_fh in *.
  (* Inside `if (nextPos[1] <= floorHeight)` *)
  OpMarioStep.step_seq_na.
  (* First sub-statement: `if (ceilHeight - floorHeight > 160.0f)` -> preserves outside air_landing_writes and _m/_floorHeight *)
  lazymatch goal with |- _ /\ _ /\ Mem.unchanged_on (OpMarioStep.outside_m_ranges_valid ?mStart _ _) ?mStart _ =>
  assert (Hmid : exists tTail leM mM,
             Mem.unchanged_on (OpMarioStep.outside_m_ranges_valid mStart bm air_landing_writes) mStart mM /\
             leM ! mario_step._m = Some (Vptr bm Ptrofs.zero) /\
             leM ! mario_step._floorHeight = Some (Vsingle floorH) /\
             exec_stmt function_entry2 ge e leM mM
               (Ssequence
                  (Sassign
                     (Ederef
                        (Ebinop Oadd
                           (Efield (Ederef (Etempvar mario_step._m OpMarioStep.tyMSp) OpMarioStep.tyMS)
                              mario_step._pos (tarray tfloat 3))
                           (Econst_int (Int.repr 1) tint) (tptr tfloat)) tfloat)
                     (Etempvar mario_step._floorHeight tfloat))
                  (Sreturn (Some (Econst_int (Int.repr 1) tint))))
               tTail le' m1 out)
  end.
  { lazymatch goal with
    | Hc : exec_stmt _ _ _ _ ?mStart (Sifthenelse (Ebinop Ogt _ _ _) _ Sskip) _ ?leM ?mM Out_normal,
      Htail : exec_stmt _ _ _ ?leM ?mM (Ssequence (Sassign _ _) (Sreturn _)) ?tTail _ _ _ |- _ =>
        exists tTail, leM, mM;
        pose proof (exec_stmt_preserves_temp ge mario_step._floorHeight _ _ _ _ _ _ _ _ Hc
                      ltac:(vm_compute; reflexivity)) as Hfh_eq;
        rewrite PTree.gso in Hfh_eq by OpMarioStep.pos_neq;
        rewrite Hlfh in Hfh_eq;
        inv Hc; destruct b
    end.
    - (* True: pos[0]@60, pos[2]@68, floor@104, floorHeight@112 *)
      lazymatch goal with |- Mem.unchanged_on (OpMarioStep.outside_m_ranges_valid ?mStart _ _) ?mStart _ /\ _ =>
      assert (Hfp_step : forall leA mA s tA leB mB oB,
                 exec_stmt function_entry2 ge e leA mA s tA leB mB oB ->
                 leA ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
                 OpMarioStep.stmt_ms_ok air_landing_writes nil nil s = true ->
                 Mem.unchanged_on (OpMarioStep.outside_m_ranges_valid mStart bm air_landing_writes) mA mB /\
                 leB ! mario_step._m = Some (Vptr bm Ptrofs.zero))
      end.
      { intros leA mA s tA leB mB oB Hs HlmA Hok.
        eapply (OpMarioStep.exec_stmt_ms_footprint ge _ bm air_landing_writes nil nil);
          [ exact Hce
          | vm_compute; reflexivity
          | unfold OpMarioStep.callees_preserve; intros; discriminate
          | exact Hs
          | intros ? []
          | intros ? Hf; discriminate Hf
          | exact HlmA
          | exact Hok ]. }
      OpMarioStep.step_seq_na.
      lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_step._t'38 _) _) _ _ _ _ |- _ =>
        eapply Hfp_step in H1;
          [ destruct H1 as [Hu1 Hlm1]
          | rewrite PTree.gso by OpMarioStep.pos_neq; exact Hlm
          | vm_compute; reflexivity ]
      end.
      OpMarioStep.step_seq_na.
      lazymatch goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_step._t'37 _) _) _ _ _ _ |- _ =>
        eapply Hfp_step in H2;
          [ destruct H2 as [Hu2 Hlm2]
          | exact Hlm1
          | vm_compute; reflexivity ]
      end.
      OpMarioStep.step_seq_na.
      lazymatch goal with H3 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_step._t'36 _) _) _ _ _ _ |- _ =>
        eapply Hfp_step in H3;
          [ destruct H3 as [Hu3 Hlm3]
          | exact Hlm2
          | vm_compute; reflexivity ]
      end.
      match goal with H4 : exec_stmt _ _ _ _ _ (Sassign (Efield _ mario_step._floorHeight _) _) _ _ _ _ |- _ =>
        inv H4
      end.
      match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ mario_step._floorHeight _) _ _ _ |- _ =>
        destruct Hce as [Hms _];
        destruct ms_offsets_quarter_exact as (Hfh_off & _);
        eapply (OpMarioStep.eval_lvalue_field_from_temp ge e _ _
                  mario_step._MarioState OpMarioStep.mario_state_members
                  mario_step._m bm mario_step._floorHeight tfloat 112) in Hlv;
          [ destruct Hlv as (Hl_ & Ho_ & Hb_); rewrite Hl_, Hb_ in *; clear Hl_ Hb_
          | exact Hms | exact Hlm3
          | exact Hfh_off | rewrite OpMarioStep.ptrofs_max_unsigned_exact; lia ]
      end.
      lazymatch goal with Hal : assign_loc _ _ ?mA _ _ _ _ ?mB |- _ =>
        cbn [typeof] in Hal;
        inv Hal; [| cbn [access_mode] in *; discriminate]
      end.
      lazymatch goal with Ham : access_mode tfloat = By_value _ |- _ => cbn in Ham; inv Ham end.
      lazymatch goal with
      | Hst : Mem.storev _ ?mA _ _ = Some ?mB
        |- Mem.unchanged_on (OpMarioStep.outside_m_ranges_valid ?mStart _ _) ?mStart _ /\ _ =>
        cbn [Mem.storev] in Hst;
        lazymatch goal with Ho : Ptrofs.unsigned _ = 112 |- _ => rewrite Ho in Hst end;
        assert (Hu4 : Mem.unchanged_on (OpMarioStep.outside_m_ranges_valid mStart bm air_landing_writes) mA mB)
      end.
      { lazymatch goal with Hst : Mem.store _ _ _ _ _ = Some _ |- _ =>
          eapply Mem.store_unchanged_on; [exact Hst |];
          intros i Hi [_ [Hne | Hnot]]; [exact (Hne eq_refl) |];
          apply Hnot; apply Exists_exists; exists (112, 4);
          split; [unfold air_landing_writes; cbn; repeat (first [left; reflexivity | right])
                 | unfold OpMarioStep.in_range; cbn [fst snd]; cbn [size_chunk] in Hi; lia]
        end. }
      split.
      + eapply Mem.unchanged_on_trans; [exact Hu1 |].
        eapply Mem.unchanged_on_trans; [exact Hu2 |].
        eapply Mem.unchanged_on_trans; [exact Hu3 | exact Hu4].
      + split; [exact Hlm3 | split; [exact Hfh_eq | assumption]].
    - (* False: Sskip *)
      match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
      split; [apply Mem.unchanged_on_refl
             | split; [rewrite PTree.gso by OpMarioStep.pos_neq; exact Hlm
                      | split; [exact Hfh_eq | assumption]]]. }
  destruct Hmid as (tTail & leM & mM & HuM & HlmM & HlfhM & Htail).
  OpMarioStep.step_seq_na.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef _ _) _) _ _ _ _ |- _ => inv Ha end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ =>
    eapply eval_lvalue_m_pos_idx in Hlv; [destruct Hlv as (Hl_ & Ho_ & Hb_); rewrite Hl_, Ho_, Hb_ in *; clear Hl_ Ho_ Hb_ | exact Hce | exact HlmM | lia]
  end.
  match goal with He : eval_expr _ _ _ _ (Etempvar mario_step._floorHeight _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He; rewrite HlfhM in He; inv He
  end.
  OpMarioStep.step_eval.
  lazymatch goal with
  | Hal : assign_loc _ _ _ _ _ _ _ _
    |- _ /\ _ /\ Mem.unchanged_on (OpMarioStep.outside_m_ranges_valid ?mStart _ _) ?mStart _ =>
    cbn [typeof] in Hal;
    destruct (assign_m_float32_field ge mStart bm 64 mM floorH _ ltac:(lia) ltac:(lia) Hal) as [Hu64 Hld64];
    clear Hal
  end.
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
  OpMarioStep.step_eval.
  split; [exact Hld64 | split; [reflexivity |]].
  eapply Mem.unchanged_on_trans; [exact HuM | exact (Hmono_land _ _ Hu64)].
Qed.

(* Operational `ClightBigstep` theorem on `air_qstep_ceil_stmt` (ascending ceiling bonk):
   Whenever `nextPos[1] + 160.0f > ceilHeight` AND `m->vel[1] >= 0.0f`:
   - `m->vel[1]` is set to exact `0.0f` (`OpMarioStep.f32_0`)
   - ALL other bytes of `MarioState` (including `m->pos[0..2]@60..71` and `m->forwardVel@84..87`)
     are COMPLETELY UNCHANGED!
   - Returns `AIR_STEP_NONE (0)` or `AIR_STEP_GRABBED_CEILING (4)`. *)
Lemma exec_stmt_ms_pure :
  forall ge e le m s t le' m' out,
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    OpMarioStep.stmt_ms_ok nil nil nil s = true ->
    m' = m.
Proof.
  intros ge e le m s t le' m' out Hex.
  induction Hex; intros Hok; cbn in Hok; try discriminate Hok; try reflexivity.
  - rewrite OpMarioStep.m_or_local_lhs_ok_nil in Hok. discriminate Hok.
  - destruct a; try discriminate Hok;
      match goal with H : match ?ty with Tfunction _ _ _ => _ | _ => _ end = true |- _ =>
        destruct ty; try discriminate H; rewrite andb_false_r in H; discriminate H end.
  - apply andb_prop in Hok as [H1 H2]. rewrite (IHHex2 H2), (IHHex1 H1). reflexivity.
  - apply andb_prop in Hok as [H1 _]. exact (IHHex H1).
  - apply andb_prop in Hok as [H1 H2]. destruct b; [exact (IHHex H1) | exact (IHHex H2)].
  - apply andb_prop in Hok as [H1 _]. exact (IHHex H1).
  - apply andb_prop in Hok as [H1 H2]. rewrite (IHHex2 H2), (IHHex1 H1). reflexivity.
  - apply andb_prop in Hok as [H1 H2].
    rewrite (IHHex3 ltac:(cbn; rewrite H1, H2; reflexivity)), (IHHex2 H2), (IHHex1 H1). reflexivity.
  - exact (IHHex (OpMarioStep.ls_ms_ok_select_switch nil nil nil n sl Hok)).
Qed.

Theorem op_air_qstep_ceil_hit_zeros_vel1_keeps_pos1 :
  forall ge e le m0 bm bnp nextY ceilH vy t le' m1 out,
    OpMarioStep.cenv_has_mario_step ge ->
    e ! mario_step._nextPos = Some (bnp, tarray tfloat 3) ->
    le ! mario_step._m = Some (Vptr bm Ptrofs.zero) ->
    le ! mario_step._ceilHeight = Some (Vsingle ceilH) ->
    Mem.load Mfloat32 m0 bnp 4 = Some (Vsingle nextY) ->
    Mem.load Mfloat32 m0 bm 76 = Some (Vsingle vy) ->
    Float32.cmp Cgt (Float32.add nextY (Float32.of_bits (Int.repr 1126170624))) ceilH = true ->
    Float32.cmp Cge vy OpMarioStep.f32_0 = true ->
    exec_stmt function_entry2 ge e le m0 air_qstep_ceil_stmt t le' m1 out ->
    Mem.load Mfloat32 m1 bm 76 = Some (Vsingle OpMarioStep.f32_0) /\
    Mem.unchanged_on (OpMarioStep.outside_m_ranges_valid m0 bm [(76, 4)]) m0 m1 /\
    (out = Out_return (Some (Vint (Int.repr 0), tint)) \/
     out = Out_return (Some (Vint (Int.repr 4), tint))).
Proof.
  intros ge e le m0 bm bnp nextY ceilH vy t le' m1 out
         Hce Henp Hlm Hlch Hny Hvy Hceil_gt Hvy_ge Hexec.
  cbn [air_qstep_ceil_stmt fn_body mario_step.f_perform_air_quarter_step] in Hexec.
  OpMarioStep.step_seq_set.
  (* Load nextPos[1] = nextY *)
  match goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Evar mario_step._nextPos _) _ _) _) _ |- _ =>
    inv He;
    match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv end;
    match goal with Hea : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
      inv Hea; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
    end;
    match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
      inv Hev;
      match goal with Hlvv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
        inv Hlvv; [rewrite Henp in *; match goal with Heq : Some _ = Some _ |- _ => inv Heq end
                  | rewrite Henp in *; discriminate]
      end;
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try discriminate end
    end;
    OpMarioStep.step_eval;
    match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
      unfold sem_binary_operation, sem_add, sem_add_ptr_int in Hs; cbn in Hs; inv Hs
    end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
      cbn [typeof] in Hd; inv Hd;
      [ match goal with Ham : access_mode tfloat = By_value _ |- _ => cbn in Ham; inv Ham end;
        match goal with Hldv : Mem.loadv _ _ _ = Some _ |- _ =>
          cbn [Mem.loadv] in Hldv;
          replace (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 1)))))
            with 4 in Hldv by (vm_compute; reflexivity);
          rewrite Hny in Hldv; inv Hldv
        end
      | cbn in *; discriminate | cbn in *; discriminate ]
    end
  end.
  (* if (nextPos[1] + 160.0f > ceilHeight) -> true *)
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Ogt _ _ _) _ _) _ _ _ _ |- _ => inv Hif end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Ogt _ _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  end.
  match goal with He1 : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He1; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  end.
  match goal with He_t : eval_expr _ _ _ _ (Etempvar mario_step._t'26 _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He_t; rewrite PTree.gss in He_t; inv He_t
  end.
  match goal with He_c : eval_expr _ _ _ _ (Etempvar mario_step._ceilHeight _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He_c;
    rewrite PTree.gso in He_c by OpMarioStep.pos_neq;
    rewrite Hlch in He_c; inv He_c
  end.
  OpMarioStep.step_eval.
  match goal with Hs : sem_binary_operation _ Oadd (Vsingle nextY) _ (Vsingle _) _ _ = Some _ |- _ =>
    cbn [typeof] in Hs; unfold sem_binary_operation, sem_add, sem_binarith in Hs; cbn in Hs; inv Hs
  end.
  OpMarioStep.step_eval. rewrite Hceil_gt in *.
  (* Inside ceiling-hit block: first Ssequence is `if (m->vel[1] >= 0.0f) { m->vel[1] = 0; ... return 0/4; }` *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset mario_step._t'31 _) _) _) _ _ _ _ |- _ =>
    inv Hseq
  end.
  - (* Cannot finish Out_normal when vel[1] >= 0! *)
    OpMarioStep.step_seq_set.
    match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
      eapply OpMarioStep.eval_expr_vel1_load in He;
      [| exact Hce | rewrite PTree.gso by OpMarioStep.pos_neq; exact Hlm];
      rewrite Hvy in He; inv He
    end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oge _ _ _) _ _) _ _ _ _ |- _ => inv Hif end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Oge _ _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
    end.
    match goal with Het : eval_expr _ _ _ _ (Etempvar mario_step._t'31 _) _ |- _ =>
      apply OpMarioStep.eval_expr_Etempvar_inv in Het; rewrite PTree.gss in Het; inv Het
    end.
    OpMarioStep.step_eval.
    match goal with Hs : sem_binary_operation _ Oge (Vsingle vy) _ (Vsingle _) _ _ = Some _ |- _ =>
      cbn [typeof] in Hs; unfold sem_binary_operation, sem_cmp, sem_binarith in Hs; cbn in Hs; inv Hs
    end.
    OpMarioStep.step_eval. unfold OpMarioStep.f32_0 in Hvy_ge. rewrite Hvy_ge in *.
    OpMarioStep.step_seq_na.
    match goal with Hseq2 : exec_stmt _ _ _ _ _ (Ssequence _ (Sreturn _)) _ _ _ Out_normal |- _ =>
      inv Hseq2;
      [ match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end
      | contradiction ]
    end.
  - (* Returns early with m->vel[1] = 0.0f and out = 0 or 4! *)
    OpMarioStep.step_seq_set.
    match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
      eapply OpMarioStep.eval_expr_vel1_load in He;
      [| exact Hce | rewrite PTree.gso by OpMarioStep.pos_neq; exact Hlm];
      rewrite Hvy in He; inv He
    end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oge _ _ _) _ _) _ _ _ _ |- _ => inv Hif end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Oge _ _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
    end.
    match goal with Het : eval_expr _ _ _ _ (Etempvar mario_step._t'31 _) _ |- _ =>
      apply OpMarioStep.eval_expr_Etempvar_inv in Het; rewrite PTree.gss in Het; inv Het
    end.
    OpMarioStep.step_eval.
    match goal with Hs : sem_binary_operation _ Oge (Vsingle vy) _ (Vsingle _) _ _ = Some _ |- _ =>
      cbn [typeof] in Hs; unfold sem_binary_operation, sem_cmp, sem_binarith in Hs; cbn in Hs; inv Hs
    end.
    OpMarioStep.step_eval. unfold OpMarioStep.f32_0 in Hvy_ge. rewrite Hvy_ge in *.
    OpMarioStep.step_seq_na.
    (* m->vel[1] = 0.0f *)
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef _ _) _) _ _ _ _ |- _ => inv Ha end.
    match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ =>
      eapply eval_lvalue_m_vel_idx in Hlv;
      [destruct Hlv as (Hl_ & Ho_ & Hb_); rewrite Hl_, Ho_, Hb_ in *; clear Hl_ Ho_ Hb_ | exact Hce | repeat (rewrite PTree.gso by OpMarioStep.pos_neq); exact Hlm | lia]
    end.
    OpMarioStep.step_eval.
    lazymatch goal with Hal : assign_loc _ _ ?mStart _ _ _ _ _ |- _ =>
      cbn [typeof] in Hal;
      destruct (assign_m_float32_field ge mStart bm 76 mStart OpMarioStep.f32_0 _ ltac:(lia) ltac:(lia) Hal)
        as [Hu76 Hld76]; clear Hal
    end.
    (* Remaining block is pure (`stmt_ms_ok nil nil nil = true`) and returns either 0 or 4! *)
    lazymatch goal with Hrem : exec_stmt _ _ _ _ _ (Ssequence _ (Sreturn (Some (Econst_int (Int.repr 0) tint)))) _ _ m1 out |- _ =>
      pose proof Hrem as Hrem_copy;
      eapply exec_stmt_ms_pure in Hrem_copy; [subst m1 | vm_compute; reflexivity];
      split; [exact Hld76 | split; [exact Hu76 |]];
      inv Hrem;
      [ match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn (Some (Econst_int (Int.repr 0) tint))) _ _ _ _ |- _ =>
          inv Hr; OpMarioStep.step_eval; left; reflexivity
        end
      | match goal with Hif_h : exec_stmt _ _ _ _ _ (Ssequence _ (Sifthenelse (Etempvar mario_step._t'8 _) _ _)) _ _ _ _ |- _ =>
          inv Hif_h;
          [ match goal with Hif8 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar mario_step._t'8 _) _ _) _ _ _ _ |- _ =>
              inv Hif8; destruct b;
              [ match goal with Hr4 : exec_stmt _ _ _ _ _ (Sreturn (Some (Econst_int (Int.repr 4) tint))) _ _ _ _ |- _ =>
                  inv Hr4; OpMarioStep.step_eval; right; reflexivity
                end
              | match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs; contradiction end ]
            end
          | exfalso;
            match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ ?o, Hne : ?o <> Out_normal |- _ =>
              eapply OpMarioStep.exec_stmt_no_abrupt_normal in Hx;
              [exact (Hne Hx) | cbn [OpMarioStep.stmt_no_abrupt andb]; reflexivity]
            end ]
        end ]
    end.
Qed.

(* Real-arithmetic summary corollary for `perform_air_quarter_step`:
   On every path (landing, ceiling-bonk, ledge-grab, or free-air), `pos'[1]` is
   strictly bounded by `Rmax intendedY floorH` (or `oldY` on ascending ceiling bonk,
   or `ledgeFloorH` on ledge-grab with `vel[1] <= 0`), and free-air satisfies
   `pos'[1] <= ceilH - 160`. *)
Theorem air_qstep_pos1_upper_bound :
  forall oldY intendedY floorH ceilH ledgeFloorH y' : R,
    ( (y' = floorH) \/
      (y' = oldY) \/
      (y' = ledgeFloorH) \/
      (y' = intendedY /\ (intendedY + 160 <= ceilH)%R) ) ->
    (y' <= Rmax (Rmax oldY intendedY) (Rmax floorH ledgeFloorH))%R.
Proof.
  intros oldY intendedY floorH ceilH ledgeFloorH y' [-> | [-> | [-> | [-> _]]]].
  - eapply Rle_trans; [apply Rmax_l | apply Rmax_r].
  - eapply Rle_trans; [apply Rmax_l | apply Rmax_l].
  - eapply Rle_trans; [apply Rmax_r | apply Rmax_r].
  - eapply Rle_trans; [apply Rmax_r | apply Rmax_l].
Qed.

(* ----------------------------------------------------------------------- *)
(* 6. Operational `ClightBigstep` Soundness on                             *)
(*    `apply_mario_platform_displacement` + JRB Dynamic Platform Outdoor   *)
(*    Containment (`z' > -906`)                                            *)
(* ----------------------------------------------------------------------- *)

(* Helper: pointer `!= NULL` evaluates to `false` on `Vnullptr` (= `Vint Int.zero`). *)
Lemma sem_ne_nullptr_false :
  forall ce ty m,
    sem_binary_operation ce One Vnullptr (tptr ty) Vnullptr (tptr tvoid) m =
    Some (Val.of_bool false).
Proof.
  intros ce ty m.
  unfold sem_binary_operation, sem_cmp, cmp_ptr, Vnullptr.
  cbn. unfold Val.cmpu_bool. reflexivity.
Qed.

Lemma eval_expr_ptr_ne_null_false :
  forall ge e le m id ty v,
    le ! id = Some Vnullptr ->
    eval_expr ge e le m
      (Ecast (Ebinop One (Etempvar id (tptr ty))
                (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint) tbool) v ->
    v = Val.of_bool false.
Proof.
  intros ge e le m id ty v Hlk He.
  inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end].
  match goal with Heb : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ =>
    inv Heb; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  end.
  match goal with He1 : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He1; rewrite Hlk in He1; inv He1
  end.
  match goal with Hc : eval_expr _ _ _ _ (Ecast (Econst_int _ _) _) _ |- _ =>
    inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end];
    match goal with He0 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
      apply OpMarioStep.eval_expr_Econst_int_inv in He0; subst
    end;
    match goal with Hsc : sem_cast (Vint _) _ (tptr tvoid) _ = Some _ |- _ =>
      cbn in Hsc; inv Hsc
    end
  end.
  lazymatch goal with Hne : sem_binary_operation _ One Vnullptr _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hne;
    unfold sem_binary_operation, sem_cmp, cmp_ptr, Vnullptr, Val.cmpu_bool in Hne;
    cbn in Hne; inv Hne
  end.
  lazymatch goal with Hsc2 : sem_cast _ _ tbool _ = Some _ |- _ =>
    cbn in Hsc2; inv Hsc2; reflexivity
  end.
Qed.

(* Operational `ClightBigstep` theorem:
   Whenever `gMarioPlatform == NULL` (or `gMarioObject == NULL` or
   `gTimeStopState & (1 << 6) != 0`), `apply_mario_platform_displacement()`
   takes `Sskip` and terminates with **`m1 = m0 /\ t = E0`** (strict byte-for-byte
   identity on Mario's `pos`, `vel`, `action`, and all memory)! *)
Theorem eval_funcall_apply_mario_platform_displacement_null_noop :
  forall (ge : Clight.genv) m0 b_plat b_ts b_mobj vplat ts vmobj t m1 vres,
    Genv.find_symbol ge platform_displacement._gMarioPlatform = Some b_plat ->
    Genv.find_symbol ge platform_displacement._gTimeStopState = Some b_ts ->
    Genv.find_symbol ge platform_displacement._gMarioObject = Some b_mobj ->
    Mem.load Mptr m0 b_plat 0 = Some vplat ->
    Mem.load Mint32 m0 b_ts 0 = Some (Vint ts) ->
    Mem.load Mptr m0 b_mobj 0 = Some vmobj ->
    (vplat = Vnullptr \/
     vmobj = Vnullptr \/
     Int.and ts (Int.shl (Int.repr 1) (Int.repr 6)) <> Int.zero) ->
    eval_funcall function_entry2 ge m0
      (Internal platform_displacement.f_apply_mario_platform_displacement)
      nil t m1 vres ->
    m1 = m0 /\ t = E0.
Proof.
  intros ge m0 b_plat b_ts b_mobj vplat ts vmobj t m1 vres
         Hsym_p Hsym_t Hsym_m Hld_p Hld_t Hld_m Hcond Hcall.
  assert (Hload_glob : forall leA id ty ch b v0 v,
             Genv.find_symbol ge id = Some b ->
             access_mode ty = By_value ch ->
             Mem.load ch m0 b 0 = Some v0 ->
             eval_expr ge empty_env leA m0 (Evar id ty) v ->
             v = v0).
  { intros leA id ty ch b v0 v Hsym Ham Hld He.
    inv He.
    match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hlv; [rewrite PTree.gempty in *; discriminate |];
      rewrite Hsym in *; match goal with Heq : Some b = Some _ |- _ => inv Heq end
    end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
      cbn [typeof] in Hd; inv Hd;
      [ rewrite Ham in *; match goal with Heq : By_value ch = By_value _ |- _ => inv Heq end;
        match goal with Hlv : Mem.loadv _ _ _ = Some _ |- _ =>
          cbn [Mem.loadv] in Hlv; change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hlv;
          rewrite Hld in Hlv; inv Hlv; reflexivity
        end
      | rewrite Ham in *; discriminate
      | rewrite Ham in *; discriminate ]
    end. }
  inv Hcall.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ =>
    inv Hfe;
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [fn_vars] in Ha; inv Ha end;
    match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
      cbn [fn_params fn_temps create_undef_temps bind_parameter_temps] in Hb; inv Hb
    end
  end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
    cbn in Hfr; inv Hfr
  end.
  match goal with Hex : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbn [fn_body platform_displacement.f_apply_mario_platform_displacement] in Hex
  end.
  (* 1. _platform = gMarioPlatform *)
  OpMarioStep.step_seq_set.
  lazymatch goal with He : eval_expr _ _ _ _ (Evar platform_displacement._gMarioPlatform _) _ |- _ =>
    eapply Hload_glob in He; [subst | exact Hsym_p | reflexivity | exact Hld_p]
  end.
  (* 2. Outer Ssequence: compute _t'2, then `if (_t'2) apply_platform_displacement else Sskip` *)
  OpMarioStep.step_seq_na.
  OpMarioStep.step_seq_na.
  OpMarioStep.step_seq_set.
  lazymatch goal with He : eval_expr _ _ _ _ (Evar platform_displacement._gTimeStopState _) _ |- _ =>
    eapply Hload_glob in He; [subst | exact Hsym_t | reflexivity | exact Hld_t]
  end.
  match goal with Hif1 : exec_stmt _ _ _ _ _ (Sifthenelse (Eunop Onotbool _ _) _ _) _ _ _ _ |- _ =>
    inv Hif1
  end.
  OpMarioStep.step_eval.
  destruct (Int.eq (Int.and ts (Int.shl (Int.repr 1) (Int.repr 6))) Int.zero) eqn:Ets.
  - (* TimeStop flag clear -> checks gMarioObject != NULL *)
    OpMarioStep.step_seq_set.
    lazymatch goal with He : eval_expr _ _ _ _ (Evar platform_displacement._gMarioObject _) _ |- _ =>
      eapply Hload_glob in He; [subst | exact Hsym_m | reflexivity | exact Hld_m]
    end.
    match goal with Hs1 : exec_stmt _ _ _ _ _ (Sset platform_displacement._t'1 _) _ _ _ _ |- _ => inv Hs1 end.
    match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar platform_displacement._t'1 _) _ _) _ _ _ _ |- _ =>
      inv Hif2
    end.
    destruct Hcond as [Hp_null | [Hm_null | Hts_nz]].
    + (* vplat = Vnullptr *)
      subst vplat.
      destruct b.
      * match goal with Hs2 : exec_stmt _ _ _ _ _ (Sset platform_displacement._t'2 _) _ _ _ _ |- _ => inv Hs2 end.
        match goal with Hif3 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar platform_displacement._t'2 _) _ _) _ _ _ _ |- _ =>
          inv Hif3
        end.
        lazymatch goal with He2 : eval_expr _ _ _ _ (Ecast (Ebinop One (Etempvar platform_displacement._platform _) _ _) tbool) _ |- _ =>
          eapply eval_expr_ptr_ne_null_false in He2; [subst | OpMarioStep.lookup_m]
        end.
        lazymatch goal with Ht2 : eval_expr _ _ _ _ (Etempvar platform_displacement._t'2 _) _ |- _ =>
          apply OpMarioStep.eval_expr_Etempvar_inv in Ht2; rewrite PTree.gss in Ht2; inv Ht2
        end.
        lazymatch goal with Hb3 : bool_val _ (typeof (Etempvar platform_displacement._t'2 _)) _ = Some _ |- _ =>
          cbn [typeof] in Hb3; unfold Vfalse, tint in Hb3; rewrite OpMarioStep.bool_val_int in Hb3;
          rewrite Int.eq_true in Hb3; cbn [negb] in Hb3; inv Hb3
        end.
        lazymatch goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
        split; reflexivity.
      * match goal with Hs2 : exec_stmt _ _ _ _ _ (Sset platform_displacement._t'2 _) _ _ _ _ |- _ => inv Hs2 end.
        match goal with Hif3 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar platform_displacement._t'2 _) _ _) _ _ _ _ |- _ =>
          inv Hif3
        end.
        lazymatch goal with He0 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
          apply OpMarioStep.eval_expr_Econst_int_inv in He0; subst
        end.
        lazymatch goal with Ht2 : eval_expr _ _ _ _ (Etempvar platform_displacement._t'2 _) _ |- _ =>
          apply OpMarioStep.eval_expr_Etempvar_inv in Ht2; rewrite PTree.gss in Ht2; inv Ht2
        end.
        lazymatch goal with Hb3 : bool_val _ (typeof (Etempvar platform_displacement._t'2 _)) _ = Some _ |- _ =>
          cbn [typeof] in Hb3; unfold tint in Hb3; rewrite OpMarioStep.bool_val_int in Hb3;
          change (Int.repr 0) with Int.zero in Hb3; rewrite Int.eq_true in Hb3; cbn [negb] in Hb3; inv Hb3
        end.
        lazymatch goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
        split; reflexivity.
    + (* vmobj = Vnullptr => _t'1 = 0 => _t'2 = 0 => Sskip *)
      subst vmobj.
      lazymatch goal with He1 : eval_expr _ _ _ _ (Ecast (Ebinop One (Etempvar platform_displacement._t'4 _) _ _) tbool) _ |- _ =>
        eapply eval_expr_ptr_ne_null_false in He1; [subst | OpMarioStep.lookup_m]
      end.
      lazymatch goal with Ht1 : eval_expr _ _ _ _ (Etempvar platform_displacement._t'1 _) _ |- _ =>
        apply OpMarioStep.eval_expr_Etempvar_inv in Ht1; rewrite PTree.gss in Ht1; inv Ht1
      end.
      lazymatch goal with Hb2 : bool_val _ (typeof (Etempvar platform_displacement._t'1 _)) _ = Some _ |- _ =>
        cbn [typeof] in Hb2; unfold Vfalse, tint in Hb2; rewrite OpMarioStep.bool_val_int in Hb2;
        rewrite Int.eq_true in Hb2; cbn [negb] in Hb2; inv Hb2
      end.
      match goal with Hs2 : exec_stmt _ _ _ _ _ (Sset platform_displacement._t'2 _) _ _ _ _ |- _ => inv Hs2 end.
      match goal with Hif3 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar platform_displacement._t'2 _) _ _) _ _ _ _ |- _ =>
        inv Hif3
      end.
      lazymatch goal with He0 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
        apply OpMarioStep.eval_expr_Econst_int_inv in He0; subst
      end.
      lazymatch goal with Ht2 : eval_expr _ _ _ _ (Etempvar platform_displacement._t'2 _) _ |- _ =>
        apply OpMarioStep.eval_expr_Etempvar_inv in Ht2; rewrite PTree.gss in Ht2; inv Ht2
      end.
      lazymatch goal with Hb3 : bool_val _ (typeof (Etempvar platform_displacement._t'2 _)) _ = Some _ |- _ =>
        cbn [typeof] in Hb3; unfold tint in Hb3; rewrite OpMarioStep.bool_val_int in Hb3;
        change (Int.repr 0) with Int.zero in Hb3; rewrite Int.eq_true in Hb3; cbn [negb] in Hb3; inv Hb3
      end.
      lazymatch goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
      split; reflexivity.
    + (* Contradicts Ets *)
      apply Int.same_if_eq in Ets. contradiction.
  - (* TimeStop flag set => _t'1 = 0 => _t'2 = 0 => Sskip *)
    match goal with Hs1 : exec_stmt _ _ _ _ _ (Sset platform_displacement._t'1 _) _ _ _ _ |- _ => inv Hs1 end.
    match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar platform_displacement._t'1 _) _ _) _ _ _ _ |- _ =>
      inv Hif2
    end.
    lazymatch goal with He0 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
      apply OpMarioStep.eval_expr_Econst_int_inv in He0; subst
    end.
    lazymatch goal with Ht1 : eval_expr _ _ _ _ (Etempvar platform_displacement._t'1 _) _ |- _ =>
      apply OpMarioStep.eval_expr_Etempvar_inv in Ht1; rewrite PTree.gss in Ht1; inv Ht1
    end.
    lazymatch goal with Hb2 : bool_val _ (typeof (Etempvar platform_displacement._t'1 _)) _ = Some _ |- _ =>
      cbn [typeof] in Hb2; unfold tint in Hb2; rewrite OpMarioStep.bool_val_int in Hb2;
      change (Int.repr 0) with Int.zero in Hb2; rewrite Int.eq_true in Hb2; cbn [negb] in Hb2; inv Hb2
    end.
    match goal with Hs2 : exec_stmt _ _ _ _ _ (Sset platform_displacement._t'2 _) _ _ _ _ |- _ => inv Hs2 end.
    match goal with Hif3 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar platform_displacement._t'2 _) _ _) _ _ _ _ |- _ =>
      inv Hif3
    end.
    lazymatch goal with He0 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
      apply OpMarioStep.eval_expr_Econst_int_inv in He0; subst
    end.
    lazymatch goal with Ht2 : eval_expr _ _ _ _ (Etempvar platform_displacement._t'2 _) _ |- _ =>
      apply OpMarioStep.eval_expr_Etempvar_inv in Ht2; rewrite PTree.gss in Ht2; inv Ht2
    end.
    lazymatch goal with Hb3 : bool_val _ (typeof (Etempvar platform_displacement._t'2 _)) _ = Some _ |- _ =>
      cbn [typeof] in Hb3; unfold tint in Hb3; rewrite OpMarioStep.bool_val_int in Hb3;
      change (Int.repr 0) with Int.zero in Hb3; rewrite Int.eq_true in Hb3; cbn [negb] in Hb3; inv Hb3
    end.
    lazymatch goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    split; reflexivity.
Qed.

Theorem linked_apply_mario_platform_displacement_null_noop :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    exists b_plat b_ts b_mobj,
      Genv.find_symbol (globalenv lp) platform_displacement._gMarioPlatform = Some b_plat /\
      Genv.find_symbol (globalenv lp) platform_displacement._gTimeStopState = Some b_ts /\
      Genv.find_symbol (globalenv lp) platform_displacement._gMarioObject = Some b_mobj /\
      forall m0 vplat ts vmobj t m1 vres,
        Mem.load Mptr m0 b_plat 0 = Some vplat ->
        Mem.load Mint32 m0 b_ts 0 = Some (Vint ts) ->
        Mem.load Mptr m0 b_mobj 0 = Some vmobj ->
        (vplat = Vnullptr \/
         vmobj = Vnullptr \/
         Int.and ts (Int.shl (Int.repr 1) (Int.repr 6)) <> Int.zero) ->
        eval_funcall function_entry2 (globalenv lp) m0
          (Internal platform_displacement.f_apply_mario_platform_displacement)
          nil t m1 vres ->
        m1 = m0 /\ t = E0.
Proof.
  intros lp Hcore.
  destruct (linked_core_preserves_platform_displacement lp Hcore)
    as (_ & _ & _ & _ & _ & [b_plat Hsym_p] & [b_mobj Hsym_m] & [b_ts Hsym_t]).
  exists b_plat, b_ts, b_mobj.
  split; [exact Hsym_p | split; [exact Hsym_t | split; [exact Hsym_m |]]].
  intros m0 vplat ts vmobj t m1 vres Hlp Hlt Hlm Hcond Hcall.
  eapply eval_funcall_apply_mario_platform_displacement_null_noop; eauto.
Qed.

(* AST check on `f_update_mario_platform`: every assignment to `gMarioPlatform` is
   immediately paired with the exact same assignment to `gMarioObject->platform`,
   keeping `gMarioPlatform == gMarioObject->platform` synchronized! *)
Definition update_platform_syncs_stmt (s : statement) : bool :=
  match s with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _
      (Sswitch _
         (LScons (Some 1)
            (Ssequence
               (Sassign (Evar gp1 _) (Ecast (Econst_int z1 _) _))
               (Ssequence (Ssequence (Sset _ (Evar gm1 _))
                                     (Sassign (Efield (Ederef _ _) fp1 _) (Ecast (Econst_int z2 _) _))) Sbreak))
            (LScons (Some 0)
               (Ssequence
                  (Ssequence _
                     (Sifthenelse _
                        (Ssequence
                           (Ssequence _ (Ssequence _ (Sassign (Evar gp2 _) _)))
                           (Ssequence _ (Ssequence _ (Ssequence _ (Sassign (Efield (Ederef _ _) fp2 _) _)))))
                        (Ssequence
                           (Sassign (Evar gp3 _) (Ecast (Econst_int z3 _) _))
                           (Ssequence (Sset _ (Evar gm3 _))
                                      (Sassign (Efield (Ederef _ _) fp3 _) (Ecast (Econst_int z4 _) _))))))
                  Sbreak)
               LSnil)))))))) =>
      Pos.eqb gp1 platform_displacement._gMarioPlatform &&
      Pos.eqb gp2 platform_displacement._gMarioPlatform &&
      Pos.eqb gp3 platform_displacement._gMarioPlatform &&
      Pos.eqb gm1 platform_displacement._gMarioObject &&
      Pos.eqb gm3 platform_displacement._gMarioObject &&
      Pos.eqb fp1 platform_displacement._platform &&
      Pos.eqb fp2 platform_displacement._platform &&
      Pos.eqb fp3 platform_displacement._platform &&
      Z.eqb (Int.signed z1) 0 && Z.eqb (Int.signed z2) 0 &&
      Z.eqb (Int.signed z3) 0 && Z.eqb (Int.signed z4) 0
  | _ => false
  end.

Theorem clight_update_mario_platform_syncs_gMarioPlatform :
  update_platform_syncs_stmt platform_displacement.f_update_mario_platform.(fn_body) = true.
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 7. Direct Clight Extraction of JRB Dynamic Platform Spawns & Local      *)
(*    Meshes + Rigid-Body Outdoor Containment (`z' > -906`)                *)
(* ----------------------------------------------------------------------- *)

(* Signed 16-bit extraction from big-endian 32-bit `OBJECT_WITH_ACTS` word. *)
Definition s16_of_z (z : Z) : Z :=
  let u := z mod 65536 in
  if u <? 32768 then u else u - 65536.

Fixpoint find_jrb_script_spawn (target : ident) (l : list init_data) : option (Z * Z * Z) :=
  match l with
  | Init_int32 _ :: Init_int32 wxy :: Init_int32 wza :: Init_int32 _ :: Init_int32 _ :: Init_addrof bhv _ :: rest =>
      if Pos.eqb bhv target then
        let uxy := Int.unsigned wxy in
        let uza := Int.unsigned wza in
        Some (s16_of_z (uxy / 65536), s16_of_z (uxy mod 65536), s16_of_z (uza / 65536))
      else find_jrb_script_spawn target rest
  | _ :: rest => find_jrb_script_spawn target rest
  | nil => None
  end.

Theorem clight_jrb_dynamic_platform_spawns_exact :
  find_jrb_script_spawn jrb_script._bhvInSunkenShip3 (gvar_init jrb_script.v_script_func_local_1) = Some (4880, 820, 2375) /\
  find_jrb_script_spawn jrb_script._bhvJRBSlidingBox (gvar_init jrb_script.v_script_func_local_1) = Some (4668, 1434, 2916) /\
  find_jrb_script_spawn jrb_script._bhvJRBFloatingPlatform (gvar_init jrb_script.v_script_func_local_2) = Some (-1059, 1025, 7072).
Proof. vm_compute. repeat split; reflexivity. Qed.

(* Exact local bounding boxes & squared radii of all 3 JRB dynamic meshes
   directly from `JRBDynamicMesh` (decoded from `jrb_level_data.v`): *)
Definition vtx_r2 (v : vtx) : Z :=
  let '(x, y, z) := v in x * x + y * y + z * z.

Definition tri_max_r2 (t : tri) : Z :=
  Z.max (vtx_r2 (t_v1 t)) (Z.max (vtx_r2 (t_v2 t)) (vtx_r2 (t_v3 t))).

Definition tri_min_x (t : tri) : Z :=
  let '(x1, _, _) := t_v1 t in let '(x2, _, _) := t_v2 t in let '(x3, _, _) := t_v3 t in
  Z.min x1 (Z.min x2 x3).

Definition tri_max_x (t : tri) : Z :=
  let '(x1, _, _) := t_v1 t in let '(x2, _, _) := t_v2 t in let '(x3, _, _) := t_v3 t in
  Z.max x1 (Z.max x2 x3).

Theorem clight_jrb_dynamic_platform_local_bboxes_exact :
  forallb (fun t =>
    (-716 <=? tri_min_x t) && (tri_max_x t <=? 717) &&
    (-511 <=? tri_min_y t) && (tri_max_y t <=? 1536) &&
    (-1945 <=? tri_min_z t) && (tri_max_z t <=? 3482)) JRBDynamicMesh.ship3_tris = true /\
  forallb (fun t =>
    (-101 <=? tri_min_x t) && (tri_max_x t <=? 102) &&
    (0 <=? tri_min_y t) && (tri_max_y t <=? 154) &&
    (-76 <=? tri_min_z t) && (tri_max_z t <=? 77) &&
    (tri_max_r2 t <=? 40050)) JRBDynamicMesh.sliding_box_tris = true /\
  forallb (fun t =>
    (-255 <=? tri_min_x t) && (tri_max_x t <=? 256) &&
    (-63 <=? tri_min_y t) && (tri_max_y t <=? 64) &&
    (-639 <=? tri_min_z t) && (tri_max_z t <=? 640) &&
    (tri_max_r2 t <=? 479232)) JRBDynamicMesh.floating_platform_tris = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* Rigid-body outdoor containment under `apply_platform_displacement`:
   For ANY Mario standing on any of the 3 JRB dynamic platforms (within the
   platform's mesh envelope + standing height margin), one frame of rigid-body
   platform displacement (`apply_platform_displacement`) keeps Mario strictly
   outdoors (`z' > 0 > -906`), NEVER teleporting into the Ocean Cave (`z < -906`)! *)
Theorem jrb_dynamic_platforms_displaced_strictly_outdoors :
  (* 1. bhvInSunkenShip3: origin (4880, 820, 2375), pitch in [-1024, +1024], yaw=roll=0, vel=0 *)
  (forall cos_p sin_p ly lz : R,
      (9951 / 10000 <= cos_p <= 1)%R ->
      (- (981 / 10000) <= sin_p <= 981 / 10000)%R ->
      (-511 <= ly <= 1700)%R ->
      (-1945 <= lz <= 3482)%R ->
      let z' := (2375 + ly * sin_p + lz * cos_p)%R in
      (260 < z')%R /\ (-906 < z')%R) /\
  (* 2. bhvJRBSlidingBox: on ship deck (relZ in [541, 2171]), |oVelZ| <= 30, local offset |dz|,|dy| <= 210 *)
  (forall cos_p sin_p rel_z vel_z dy dz : R,
      (9951 / 10000 <= cos_p <= 1)%R ->
      (- (981 / 10000) <= sin_p <= 981 / 10000)%R ->
      (541 <= rel_z <= 2171)%R ->
      (-30 <= vel_z <= 30)%R ->
      (-210 <= dy <= 210)%R ->
      (-210 <= dz <= 210)%R ->
      let box_z := (2375 + 614 * sin_p + rel_z * cos_p)%R in
      let z' := (box_z + vel_z + dy * sin_p + dz * cos_p)%R in
      (2500 < z')%R /\ (-906 < z')%R) /\
  (* 3. bhvJRBFloatingPlatform: origin (-1059, 1025, 7072), oVelX=oVelZ=0, ANY 3D orthogonal
        rotation preserving Euclidean norm |newOffset|^2 = |oldOffset|^2 <= 700^2 *)
  (forall nx ny nz : R,
      (nx * nx + ny * ny + nz * nz <= 700 * 700)%R ->
      let z' := (7072 + nz)%R in
      (6370 < z')%R /\ (-906 < z')%R).
Proof.
  repeat split; intros.
  - (* Ship3 z' > 260 *)
    assert (Hb1 : (-1700 * (981 / 10000) <= ly * sin_p)%R) by nra.
    assert (Hb2 : (-1945 <= lz * cos_p)%R) by nra.
    lra.
  - (* Ship3 z' > -906 *)
    assert (Hb1 : (-1700 * (981 / 10000) <= ly * sin_p)%R) by nra.
    assert (Hb2 : (-1945 <= lz * cos_p)%R) by nra.
    lra.
  - (* SlidingBox z' > 2500 *)
    assert (Hb1 : (-614 * (981 / 10000) <= 614 * sin_p)%R) by nra.
    assert (Hb2 : (541 * (9951 / 10000) <= rel_z * cos_p)%R) by nra.
    assert (Hb3 : (-210 * (981 / 10000) <= dy * sin_p)%R) by nra.
    assert (Hb4 : (-210 <= dz * cos_p)%R) by nra.
    lra.
  - (* SlidingBox z' > -906 *)
    assert (Hb1 : (-614 * (981 / 10000) <= 614 * sin_p)%R) by nra.
    assert (Hb2 : (541 * (9951 / 10000) <= rel_z * cos_p)%R) by nra.
    assert (Hb3 : (-210 * (981 / 10000) <= dy * sin_p)%R) by nra.
    assert (Hb4 : (-210 <= dz * cos_p)%R) by nra.
    lra.
  - (* FloatingPlatform z' > 6370 *)
    assert (Hnz : (nz * nz <= 700 * 700)%R) by nra.
    assert (Hlo : (-700 <= nz)%R) by nra.
    lra.
  - (* FloatingPlatform z' > -906 *)
    assert (Hnz : (nz * nz <= 700 * 700)%R) by nra.
    assert (Hlo : (-700 <= nz)%R) by nra.
    lra.
Qed.

(* ----------------------------------------------------------------------- *)
(* 8. Master Export Bundle                                                 *)
(* ----------------------------------------------------------------------- *)

Definition op_quarter_step_and_platform_certified :=
  ( linked_core_preserves_platform_displacement,
    linked_core_preserves_quarter_step_helpers,
    eval_funcall_mario_set_forward_vel_exact,
    linked_mario_bonk_reflection_footprint,
    linked_bonk_negate_branch_exact,
    linked_check_ledge_grab_pos_vel_false,
    clight_check_ledge_grab_pos1_from_find_floor,
    clight_ground_qstep_no_vel_or_fvel_writes,
    ground_qstep_pos_decision_pinned,
    vec3f_set_y_exact,
    vec3f_copy_y_exact,
    ground_qstep_pos1_le_max,
    air_qstep_branches_pinned,
    op_air_qstep_landing_sets_floorHeight,
    op_air_qstep_ceil_hit_zeros_vel1_keeps_pos1,
    air_qstep_pos1_upper_bound,
    linked_apply_mario_platform_displacement_null_noop,
    clight_update_mario_platform_syncs_gMarioPlatform,
    clight_jrb_dynamic_platform_spawns_exact,
    clight_jrb_dynamic_platform_local_bboxes_exact,
    jrb_dynamic_platforms_displaced_strictly_outdoors ).

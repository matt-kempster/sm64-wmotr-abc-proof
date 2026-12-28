(* ======================================================================= *)
(* OpSurvivingState.v -- Real Operational CompCert ClightBigstep Proofs    *)
(* for Cross-Level Surviving State into Jolly Roger Bay (Area 1, Star 3)   *)
(* under -DVERSION_JP=1 and true 0xA.                                      *)
(*                                                                         *)
(* Directly verified over lifted -DVERSION_JP=1 ppc-eabi CompCert 3.15     *)
(* Clight ASTs:                                                            *)
(*   SM64.Generated.{level_update, mario, object_list_processor,           *)
(*                   spawn_object, area, platform_displacement}            *)
(*                                                                         *)
(* Proves operationally via ClightBigstep.eval_funcall / exec_stmt over    *)
(* CompCert Mem.mem (0 Admitted, 0 custom Axiom/Parameter):                *)
(*   1. Exhaustive 60-field MarioState & 12-field MarioBodyState layout    *)
(*      partition (vm_compute-checked against mario.prog).                 *)
(*   2. level_update.f_set_mario_initial_cap_powerup: FULL eval_funcall    *)
(*      is a strict memory NO-OP (m' = m) in JRB (gCurrCourseNum = 3).     *)
(*   3. mario.f_mario_reset_bodystate: FULL eval_funcall resets all 5      *)
(*      non-HOLP body state fields & clears MARIO_PUNCHING (bit 64).       *)
(*   4. mario.f_mario_set_forward_vel: FULL eval_funcall unconditionally   *)
(*      overwrites forwardVel, slideVelX, slideVelZ, vel[0], vel[2].       *)
(*   5. mario.f_init_mario: exec_stmt proofs that flags is overwritten to  *)
(*      0 or 0x11 (zero Wing/Metal/Vanish cap bits 0x0E), and forwardVel,  *)
(*      timers, quicksandDepth, heldObj, riddenObj, usedObj are zeroed.    *)
(*   6. object_list_processor.f_clear_objects & spawn_object.f_allocate_   *)
(*      object: exec_stmt global resets + inductive loop-invariant proof   *)
(*      that all 80 Object.rawData.asS32[0..79] words are zeroed on alloc. *)
(*   7. platform_displacement (VERSION_JP gMarioPlatform quirk):           *)
(*      - f_apply_mario_platform_displacement: FULL eval_funcall is a      *)
(*        NO-OP (m' = m) when gMarioPlatform = NULL;                       *)
(*      - f_set_mario_pos & f_apply_platform_displacement: FULL            *)
(*        eval_funcall footprint preserves forwardVel, vel, slideVelX/Z,   *)
(*        action, flags, input, and all non-MarioState blocks (gSaveBuffer)*)
(*        EVEN IF gMarioPlatform <> NULL on Frame 1;                       *)
(*      - f_update_mario_platform: exec_stmt clears gMarioPlatform = NULL  *)
(*        and gMarioObject->platform = NULL whenever |marioY - floorY|>=4. *)
(*   8. Clean OpSurvivingStateCertificate record combining operational     *)
(*      proofs with JRBHeldObjCensus (HOLP neutralization).                *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Integers Floats Values
  Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario level_update object_list_processor
  spawn_object area platform_displacement.
From SM64.Proofs.Memory Require Import JRBHeldObjCensus.

Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 0. Shared Tactics & Fast Bounds / Substatement Helpers                  *)
(* ----------------------------------------------------------------------- *)

Ltac neq_disc := let H := fresh in intro H; discriminate H.

Inductive sub_stmt : statement -> statement -> Prop :=
| sub_refl  : forall s, sub_stmt s s
| sub_seq_l : forall s s1 s2, sub_stmt s s1 -> sub_stmt s (Ssequence s1 s2)
| sub_seq_r : forall s s1 s2, sub_stmt s s2 -> sub_stmt s (Ssequence s1 s2)
| sub_if_t  : forall s c s1 s2, sub_stmt s s1 -> sub_stmt s (Sifthenelse c s1 s2)
| sub_if_e  : forall s c s1 s2, sub_stmt s s2 -> sub_stmt s (Sifthenelse c s1 s2).

Lemma int_bounds_exact : Int.min_signed = -2147483648 /\ Int.max_signed = 2147483647.
Proof. vm_compute. split; reflexivity. Qed.

Lemma ptrofs_max_unsigned_exact : Ptrofs.max_unsigned = 4294967295.
Proof. vm_compute. reflexivity. Qed.

Lemma ptr64_is_false : Archi.ptr64 = false.
Proof. reflexivity. Qed.

(* Generic ClightBigstep expression & statement inversion bricks *)
Lemma eval_Econst_int_inv :
  forall ge e le m n ty v,
    eval_expr ge e le m (Econst_int n ty) v -> v = Vint n.
Proof. intros ge e le m n ty v H. inv H; [reflexivity | inv H0]. Qed.

Lemma eval_Econst_single_inv :
  forall ge e le m f ty v,
    eval_expr ge e le m (Econst_single f ty) v -> v = Vsingle f.
Proof. intros ge e le m f ty v H. inv H; [reflexivity | inv H0]. Qed.

Lemma eval_Etempvar_inv :
  forall ge e le m id ty v,
    eval_expr ge e le m (Etempvar id ty) v -> le ! id = Some v.
Proof. intros ge e le m id ty v H. inv H; [assumption | inv H0]. Qed.

Lemma eval_Eunop_inv :
  forall ge e le m op a ty v,
    eval_expr ge e le m (Eunop op a ty) v ->
    exists v1,
      eval_expr ge e le m a v1 /\
      sem_unary_operation op v1 (typeof a) m = Some v.
Proof. intros ge e le m op a ty v H. inv H; [eauto | inv H0]. Qed.

Lemma eval_Ebinop_inv :
  forall ge e le m op a1 a2 ty v,
    eval_expr ge e le m (Ebinop op a1 a2 ty) v ->
    exists v1 v2,
      eval_expr ge e le m a1 v1 /\
      eval_expr ge e le m a2 v2 /\
      sem_binary_operation (genv_cenv ge) op v1 (typeof a1) v2 (typeof a2) m = Some v.
Proof. intros ge e le m op a1 a2 ty v H. inv H; [eauto | inv H0]. Qed.

Lemma eval_Ecast_inv :
  forall ge e le m a ty v,
    eval_expr ge e le m (Ecast a ty) v ->
    exists v1,
      eval_expr ge e le m a v1 /\
      sem_cast v1 (typeof a) ty m = Some v.
Proof. intros ge e le m a ty v H. inv H; [eauto | inv H0]. Qed.

Lemma eval_Evar_global_val_inv :
  forall (ge : Clight.genv) le m id ty ch b v,
    Genv.find_symbol ge id = Some b ->
    access_mode ty = By_value ch ->
    eval_expr ge empty_env le m (Evar id ty) v ->
    Mem.load ch m b 0 = Some v.
Proof.
  intros ge le m id ty ch b v Hsym Ham Hev.
  inv Hev.
  match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hlv end.
  - unfold empty_env in *.
    match goal with Hg : (PTree.empty _) ! _ = Some _ |- _ => rewrite PTree.gempty in Hg; discriminate Hg end.
  - match goal with
    | Hs : Genv.find_symbol _ id = Some ?loc,
      Hd : deref_loc _ _ _ _ _ _ |- _ =>
        assert (loc = b) by congruence; subst loc;
        cbn [typeof] in Hd;
        inv Hd; try (match goal with Hm : access_mode _ = _ |- _ => rewrite Ham in Hm; discriminate Hm end);
        match goal with Hm : access_mode ty = By_value ?ch0, Hl : Mem.loadv _ _ _ = _ |- _ =>
          rewrite Ham in Hm; inv Hm; unfold Mem.loadv in Hl;
          rewrite Ptrofs.unsigned_zero in Hl; exact Hl
        end
    end.
Qed.

Lemma eval_Evar_global_array_inv :
  forall (ge : Clight.genv) le m id ety n a b v,
    Genv.find_symbol ge id = Some b ->
    eval_expr ge empty_env le m (Evar id (Tarray ety n a)) v ->
    v = Vptr b Ptrofs.zero.
Proof.
  intros ge le m id ety n a b v Hsym Hev.
  inv Hev.
  match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hlv end.
  - unfold empty_env in *.
    match goal with Hg : (PTree.empty _) ! _ = Some _ |- _ => rewrite PTree.gempty in Hg; discriminate Hg end.
  - match goal with
    | Hs : Genv.find_symbol _ id = Some ?loc,
      Hd : deref_loc _ _ _ _ _ _ |- _ =>
        assert (loc = b) by congruence; subst loc;
        cbn [typeof] in Hd;
        inv Hd;
        try (match goal with Hm : access_mode _ = _ |- _ => cbn [access_mode] in Hm; discriminate Hm end);
        reflexivity
    end.
Qed.

Lemma exec_Sset_inv :
  forall ge e le m id a t le' m' out,
    exec_stmt function_entry2 ge e le m (Sset id a) t le' m' out ->
    exists v,
      eval_expr ge e le m a v /\
      t = E0 /\ le' = PTree.set id v le /\ m' = m /\ out = Out_normal.
Proof. intros ge e le m id a t le' m' out H. inv H. exists v; auto. Qed.

Lemma exec_Ssequence_Sset_inv :
  forall ge e le m id a s2 t le' m' out,
    exec_stmt function_entry2 ge e le m (Ssequence (Sset id a) s2) t le' m' out ->
    exists v,
      eval_expr ge e le m a v /\
      exec_stmt function_entry2 ge e (PTree.set id v le) m s2 t le' m' out.
Proof.
  intros ge e le m id a s2 t le' m' out H.
  inv H.
  - match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ =>
      destruct (exec_Sset_inv _ _ _ _ _ _ _ _ _ _ Hs) as (v & Hev & Ht1 & Hle1 & Hm1 & _);
      subst; rewrite E0_left; exists v; split; assumption
    end.
  - match goal with
    | Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _,
      Hn : ?o <> Out_normal |- _ =>
        destruct (exec_Sset_inv _ _ _ _ _ _ _ _ _ _ Hs) as (_ & _ & _ & _ & _ & Ho);
        exact (False_rect _ (Hn Ho))
    end.
Qed.

Lemma exec_Sifthenelse_inv :
  forall ge e le m c s1 s2 t le' m' out,
    exec_stmt function_entry2 ge e le m (Sifthenelse c s1 s2) t le' m' out ->
    exists v b,
      eval_expr ge e le m c v /\
      bool_val v (typeof c) m = Some b /\
      exec_stmt function_entry2 ge e le m (if b then s1 else s2) t le' m' out.
Proof. intros ge e le m c s1 s2 t le' m' out H. inv H. exists v1, b; auto. Qed.

Lemma exec_Sassign_Evar_global_inv :
  forall (ge : Clight.genv) le m id ty ch b rhs t le' m' out,
    Genv.find_symbol ge id = Some b ->
    access_mode ty = By_value ch ->
    exec_stmt function_entry2 ge empty_env le m (Sassign (Evar id ty) rhs) t le' m' out ->
    exists v2 v,
      eval_expr ge empty_env le m rhs v2 /\
      sem_cast v2 (typeof rhs) ty m = Some v /\
      Mem.store ch m b 0 v = Some m' /\
      t = E0 /\ le' = le /\ out = Out_normal.
Proof.
  intros ge le m id ty ch b rhs t le' m' out Hsym Ham Hexec.
  inv Hexec.
  match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hlv end.
  - unfold empty_env in *.
    match goal with Hg : (PTree.empty _) ! _ = Some _ |- _ => rewrite PTree.gempty in Hg; discriminate Hg end.
  - match goal with
    | Hs : Genv.find_symbol _ id = Some ?loc,
      He : eval_expr _ _ _ _ rhs ?v2,
      Hc : sem_cast _ _ _ _ = Some ?v,
      Ha : assign_loc _ _ _ _ _ _ _ _ |- _ =>
        assert (loc = b) by congruence; subst loc;
        cbn [typeof] in Hc, Ha;
        inv Ha;
        try (match goal with Hm : access_mode _ = _ |- _ => rewrite Ham in Hm; discriminate Hm end);
        match goal with Hm : access_mode ty = By_value ?ch0, Hst : Mem.storev _ _ _ _ = _ |- _ =>
          rewrite Ham in Hm; inv Hm;
          unfold Mem.storev in Hst; rewrite Ptrofs.unsigned_zero in Hst;
          exists v2, v; repeat split; try assumption; reflexivity
        end
    end.
Qed.

(* ----------------------------------------------------------------------- *)
(* 1. Exact Composite Layouts & Exhaustive MarioState / BodyState Census   *)
(* ----------------------------------------------------------------------- *)

Definition tyMS  : type := Tstruct mario._MarioState noattr.
Definition tyMSp : type := tptr tyMS.
Definition tyBS  : type := Tstruct mario._MarioBodyState noattr.
Definition tyBSp : type := tptr tyBS.
Definition tyObj : type := Tstruct spawn_object._Object noattr.
Definition tyObjp : type := tptr tyObj.
Definition tyObjP : type := Tstruct platform_displacement._Object noattr.
Definition tyObjPp : type := tptr tyObjP.
Definition tyRawU : type := Tunion spawn_object.__727 noattr.

Definition mario_ce : composite_env := prog_comp_env mario.prog.
Definition spawn_ce : composite_env := prog_comp_env spawn_object.prog.
Definition plat_ce  : composite_env := prog_comp_env platform_displacement.prog.
Arguments mario_ce : simpl never.
Arguments spawn_ce : simpl never.
Arguments plat_ce  : simpl never.

Definition get_members (ce : composite_env) (id : ident) : members :=
  match ce ! id with Some co => co_members co | None => nil end.

Definition ms_members  : members := get_members mario_ce mario._MarioState.
Definition bs_members  : members := get_members mario_ce mario._MarioBodyState.
Definition obj_members : members := get_members spawn_ce spawn_object._Object.
Definition objp_members : members := get_members plat_ce platform_displacement._Object.
Definition rawu_members : members := get_members spawn_ce spawn_object.__727.
Arguments ms_members : simpl never.
Arguments bs_members : simpl never.
Arguments obj_members : simpl never.
Arguments objp_members : simpl never.
Arguments rawu_members : simpl never.

Lemma ms_surviving_offsets_exact :
  field_offset mario_ce mario._flags          ms_members = OK (4, Full)   /\
  field_offset mario_ce mario._action         ms_members = OK (12, Full)  /\
  field_offset mario_ce mario._actionTimer    ms_members = OK (26, Full)  /\
  field_offset mario_ce mario._invincTimer    ms_members = OK (38, Full)  /\
  field_offset mario_ce mario._framesSinceA   ms_members = OK (40, Full)  /\
  field_offset mario_ce mario._framesSinceB   ms_members = OK (41, Full)  /\
  field_offset mario_ce mario._faceAngle      ms_members = OK (44, Full)  /\
  field_offset mario_ce mario._pos            ms_members = OK (60, Full)  /\
  field_offset mario_ce mario._vel            ms_members = OK (72, Full)  /\
  field_offset mario_ce mario._forwardVel     ms_members = OK (84, Full)  /\
  field_offset mario_ce mario._slideVelX      ms_members = OK (88, Full)  /\
  field_offset mario_ce mario._slideVelZ      ms_members = OK (92, Full)  /\
  field_offset mario_ce mario._heldObj        ms_members = OK (124, Full) /\
  field_offset mario_ce mario._usedObj        ms_members = OK (128, Full) /\
  field_offset mario_ce mario._riddenObj      ms_members = OK (132, Full) /\
  field_offset mario_ce mario._marioBodyState ms_members = OK (152, Full) /\
  field_offset mario_ce mario._hurtCounter    ms_members = OK (178, Full) /\
  field_offset mario_ce mario._healCounter    ms_members = OK (179, Full) /\
  field_offset mario_ce mario._squishTimer    ms_members = OK (180, Full) /\
  field_offset mario_ce mario._capTimer       ms_members = OK (182, Full) /\
  field_offset mario_ce mario._quicksandDepth ms_members = OK (192, Full).
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma bs_offsets_exact :
  field_offset mario_ce mario._capState            bs_members = OK (4, Full)  /\
  field_offset mario_ce mario._eyeState            bs_members = OK (5, Full)  /\
  field_offset mario_ce mario._handState           bs_members = OK (6, Full)  /\
  field_offset mario_ce mario._wingFlutter         bs_members = OK (7, Full)  /\
  field_offset mario_ce mario._modelState          bs_members = OK (8, Full)  /\
  field_offset mario_ce mario._heldObjLastPosition bs_members = OK (24, Full).
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma obj_offsets_exact :
  field_offset spawn_ce spawn_object._rawData obj_members = OK (136, Full) /\
  field_offset plat_ce platform_displacement._platform objp_members = OK (532, Full) /\
  field_offset plat_ce platform_displacement._pos (get_members plat_ce platform_displacement._MarioState) = OK (60, Full).
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma rawu_asS32_offset :
  forall ce, union_field_offset ce spawn_object._asS32 rawu_members = OK (0, Full).
Proof.
  intro ce.
  assert (Hraw : exists tl,
    rawu_members =
      Member_plain spawn_object._asU32 (tarray tuint 80) ::
      Member_plain spawn_object._asS32 (tarray tint 80) :: tl).
  { eexists. vm_compute. reflexivity. }
  destruct Hraw as [tl ->].
  cbn [union_field_offset].
  destruct (ident_eq spawn_object._asS32 spawn_object._asU32); [discriminate |].
  destruct (ident_eq spawn_object._asS32 spawn_object._asS32); [reflexivity | congruence].
Qed.

(* ---- Exhaustive 60-field MarioState partition (vm_compute-checked!) ---- *)
Definition MS_ResetOnLoad : list ident :=
  [ mario._flags; mario._action; mario._prevAction; mario._actionState
  ; mario._actionTimer; mario._actionArg; mario._invincTimer
  ; mario._framesSinceA; mario._framesSinceB
  ; mario._faceAngle; mario._angleVel; mario._pos; mario._vel
  ; mario._forwardVel; mario._slideVelX; mario._slideVelZ
  ; mario._floor; mario._floorHeight; mario._waterLevel
  ; mario._interactObj; mario._heldObj; mario._usedObj; mario._riddenObj
  ; mario._marioObj; mario._area; mario._numCoins
  ; mario._hurtCounter; mario._healCounter; mario._squishTimer
  ; mario._capTimer; mario._quicksandDepth ].

Definition MS_RecomputedFrame1 : list ident :=
  [ mario._input; mario._particleFlags
  ; mario._intendedMag; mario._intendedYaw
  ; mario._wall; mario._ceil; mario._ceilHeight; mario._floorAngle
  ; mario._collidedObjInteractTypes ].

(* Every remaining field in MarioState is either:
   - overwritten before read (slideYaw),
   - 0xA-dead (wallKickTimer, doubleJumpTimer: only gate INPUT_A_PRESSED),
   - unread in JRB Area 1 (twirlYaw, gettingBlownGravity),
   - fall-damage / HUD / audio / cosmetic (peakHeight, health, numStars,
     numKeys, numLives, prevNumStarsForDialog, terrainSoundAddend,
     fadeWarpOpacity, unk00, unkB0), or
   - immutable boot/level-load struct pointers (spawnInfo, statusForCamera,
     marioBodyState, controller, animList). *)
Definition MS_SurvivingHarmless : list ident :=
  [ mario._slideYaw; mario._wallKickTimer; mario._doubleJumpTimer
  ; mario._twirlYaw; mario._gettingBlownGravity; mario._peakHeight
  ; mario._health; mario._numStars; mario._numKeys; mario._numLives
  ; mario._prevNumStarsForDialog; mario._terrainSoundAddend
  ; mario._fadeWarpOpacity; mario._unk00; mario._unkB0
  ; mario._spawnInfo; mario._statusForCamera; mario._marioBodyState
  ; mario._controller; mario._animList ].

Definition member_id (m : member) : ident :=
  match m with Member_plain id _ => id | Member_bitfield id _ _ _ _ _ => id end.

Definition in_id_list (id : ident) (l : list ident) : bool :=
  existsb (Pos.eqb id) l.

(* Every single field of MarioState in lifted VERSION_JP mario.prog is accounted for! *)
Theorem mario_state_all_60_fields_classified :
  length ms_members = 60%nat /\
  forallb (fun m =>
    let id := member_id m in
    in_id_list id MS_ResetOnLoad ||
    in_id_list id MS_RecomputedFrame1 ||
    in_id_list id MS_SurvivingHarmless) ms_members = true.
Proof. vm_compute. split; reflexivity. Qed.

(* ---- Exhaustive 12-field MarioBodyState partition ---- *)
Definition BS_ResetByResetBodystate : list ident :=
  [ mario._capState; mario._eyeState; mario._handState
  ; mario._wingFlutter; mario._modelState ].

Definition BS_VisualOrPadding : list ident :=
  [ mario._action; mario._grabPos; mario._punchState
  ; mario._torsoAngle; mario._headAngle; mario._filler ].

Definition BS_HOLP : list ident := [ mario._heldObjLastPosition ].

Theorem mario_body_state_all_12_fields_classified :
  length bs_members = 12%nat /\
  forallb (fun m =>
    let id := member_id m in
    in_id_list id BS_ResetByResetBodystate ||
    in_id_list id BS_VisualOrPadding ||
    in_id_list id BS_HOLP) bs_members = true.
Proof. vm_compute. split; reflexivity. Qed.

(* Seal composite envs after all vm_compute layout checks *)
Global Opaque mario_ce spawn_ce plat_ce ms_members bs_members obj_members objp_members rawu_members.

(* Composite-environment agreement predicates *)
Definition cenv_struct_matches (ge : Clight.genv) (ce0 : composite_env)
    (sid : ident) (mems : members) : Prop :=
  exists co,
    (genv_cenv ge) ! sid = Some co /\
    co_members co = mems /\
    forall fld d,
      field_offset ce0 fld mems = OK (d, Full) ->
      field_offset (genv_cenv ge) fld mems = OK (d, Full).

Definition cenv_has_mario_and_body (ge : Clight.genv) : Prop :=
  cenv_struct_matches ge mario_ce mario._MarioState ms_members /\
  cenv_struct_matches ge mario_ce mario._MarioBodyState bs_members.

Definition cenv_has_spawn_obj (ge : Clight.genv) : Prop :=
  cenv_struct_matches ge spawn_ce spawn_object._Object obj_members /\
  exists cu,
    (genv_cenv ge) ! spawn_object.__727 = Some cu /\
    co_members cu = rawu_members.

Definition cenv_has_plat_types (ge : Clight.genv) : Prop :=
  cenv_struct_matches ge plat_ce platform_displacement._Object objp_members /\
  cenv_struct_matches ge plat_ce platform_displacement._MarioState
    (get_members plat_ce platform_displacement._MarioState).

(* Generic struct-field lvalue & load/store helpers *)
Lemma eval_lvalue_struct_field :
  forall ge e le m p b sid mems ce0 fld fty delta loc ofs bf,
    cenv_struct_matches ge ce0 sid mems ->
    le ! p = Some (Vptr b Ptrofs.zero) ->
    field_offset ce0 fld mems = OK (delta, Full) ->
    0 <= delta <= Ptrofs.max_unsigned ->
    eval_lvalue ge e le m
      (Efield (Ederef (Etempvar p (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fld fty)
      loc ofs bf ->
    loc = b /\ Ptrofs.unsigned ofs = delta /\ bf = Full.
Proof.
  intros ge e le m p b sid mems ce0 fld fty delta loc ofs bf Hce Hlep Hfo Hbd Hlv.
  destruct Hce as (co & Hco & Hmem & Hfo_agree).
  inv Hlv; [| cbn [typeof] in *; congruence].
  match goal with Hb : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hb end.
  match goal with Hlv0 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv0 end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    apply eval_Etempvar_inv in Ht; rewrite Hlep in Ht; inv Ht end.
  match goal with Hd0 : deref_loc _ _ _ _ _ _ |- _ => inv Hd0 end;
    try (match goal with H : access_mode _ = _ |- _ => cbn [access_mode] in H; discriminate H end);
    try (match goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end).
  match goal with H : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in H; inv H end.
  assert (co0 = co) by congruence. subst co0.
  try rewrite Hmem in *.
  rewrite (Hfo_agree fld delta Hfo) in *.
  match goal with H1 : OK _ = OK _ |- _ => inv H1 end.
  rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by exact Hbd.
  auto.
Qed.

Lemma eval_struct_field_load :
  forall ge e le m p b sid mems ce0 fld fty delta ch v,
    cenv_struct_matches ge ce0 sid mems ->
    le ! p = Some (Vptr b Ptrofs.zero) ->
    field_offset ce0 fld mems = OK (delta, Full) ->
    access_mode fty = By_value ch ->
    0 <= delta <= Ptrofs.max_unsigned ->
    eval_expr ge e le m
      (Efield (Ederef (Etempvar p (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fld fty) v ->
    Mem.load ch m b delta = Some v.
Proof.
  intros ge e le m p b sid mems ce0 fld fty delta ch v Hce Hlep Hfo Ham Hbd Hev.
  inv Hev.
  match goal with Hlv : eval_lvalue _ _ _ _ _ ?loc ?ofs ?bf, Hd : deref_loc _ _ _ _ _ _ |- _ =>
    pose proof (eval_lvalue_struct_field ge e le m p b sid mems ce0 fld fty delta loc ofs bf
                  Hce Hlep Hfo Hbd Hlv) as (Hloc & Hofs & Hbf);
    rewrite Hloc, Hbf in Hd; cbn [typeof] in Hd;
    inv Hd; try (match goal with Hm : access_mode _ = _ |- _ => rewrite Ham in Hm; discriminate Hm end);
    match goal with Hm : access_mode fty = By_value ?ch0, Hl : Mem.loadv _ _ _ = _ |- _ =>
      rewrite Ham in Hm; inv Hm; unfold Mem.loadv in Hl; try rewrite Hofs in Hl; exact Hl
    end
  end.
Qed.

Lemma exec_Sassign_struct_field_inv :
  forall ge e le m p b sid mems ce0 fld fty delta ch rhs t le' m' out,
    cenv_struct_matches ge ce0 sid mems ->
    le ! p = Some (Vptr b Ptrofs.zero) ->
    field_offset ce0 fld mems = OK (delta, Full) ->
    access_mode fty = By_value ch ->
    0 <= delta <= Ptrofs.max_unsigned ->
    exec_stmt function_entry2 ge e le m
      (Sassign
         (Efield (Ederef (Etempvar p (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fld fty)
         rhs) t le' m' out ->
    exists v2 v,
      eval_expr ge e le m rhs v2 /\
      sem_cast v2 (typeof rhs) fty m = Some v /\
      Mem.store ch m b delta v = Some m' /\
      t = E0 /\ le' = le /\ out = Out_normal.
Proof.
  intros ge e le m p b sid mems ce0 fld fty delta ch rhs t le' m' out Hce Hlep Hfo Ham Hbd Hexec.
  inv Hexec.
  match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => rename Hlv into Hlv0 end.
  match goal with Hev : eval_expr _ _ _ _ rhs _ |- _ => rename Hev into Hev0 end.
  match goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rename Hca into Hca0 end.
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal into Hal0 end.
  pose proof (eval_lvalue_struct_field ge e le' m p b sid mems ce0 fld fty delta _ _ _
                Hce Hlep Hfo Hbd Hlv0) as (Hloc & Hofs & Hbf).
  rewrite Hloc, Hbf in Hal0.
  cbn [typeof] in Hca0, Hal0.
  inv Hal0;
    try (match goal with Hm : access_mode _ = _ |- _ => rewrite Ham in Hm; discriminate Hm end).
  match goal with
  | Hm : access_mode fty = By_value ?ch0,
    Hs : Mem.storev ?ch0 m (Vptr b ?ofs0) ?v = Some m' |- _ =>
      rewrite Ham in Hm; inv Hm;
      unfold Mem.storev in Hs;
      eexists _, _; repeat split; try exact Hev0; try exact Hca0; try exact Hs; reflexivity
  end.
Qed.

Lemma exec_Ssequence_Sassign_struct_field_inv :
  forall ge e le m p b sid mems ce0 fld fty delta ch rhs s2 t le' m' out,
    cenv_struct_matches ge ce0 sid mems ->
    le ! p = Some (Vptr b Ptrofs.zero) ->
    field_offset ce0 fld mems = OK (delta, Full) ->
    access_mode fty = By_value ch ->
    0 <= delta <= Ptrofs.max_unsigned ->
    exec_stmt function_entry2 ge e le m
      (Ssequence
         (Sassign
            (Efield (Ederef (Etempvar p (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fld fty)
            rhs)
         s2) t le' m' out ->
    exists v2 v m1,
      eval_expr ge e le m rhs v2 /\
      sem_cast v2 (typeof rhs) fty m = Some v /\
      Mem.store ch m b delta v = Some m1 /\
      exec_stmt function_entry2 ge e le m1 s2 t le' m' out.
Proof.
  intros ge e le m p b sid mems ce0 fld fty delta ch rhs s2 t le' m' out Hce Hlep Hfo Ham Hbd Hexec.
  inv Hexec.
  - match goal with
    | Hs1 : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _,
      Hs2 : exec_stmt _ _ _ _ _ s2 _ _ _ _ |- _ =>
        destruct (exec_Sassign_struct_field_inv _ _ _ _ p b sid mems ce0 fld fty delta ch rhs
                    _ _ _ _ Hce Hlep Hfo Ham Hbd Hs1)
          as (v2 & v & Hev & Hca & Hst & Ht1 & Hle1 & _);
        subst; rewrite E0_left; exists v2, v; eexists; repeat split; eassumption
    end.
  - match goal with
    | Hs1 : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _,
      Hn  : ?o <> Out_normal |- _ =>
        destruct (exec_Sassign_struct_field_inv _ _ _ _ p b sid mems ce0 fld fty delta ch rhs
                    _ _ _ _ Hce Hlep Hfo Ham Hbd Hs1)
          as (_ & _ & _ & _ & _ & _ & _ & Ho);
        exact (False_rect _ (Hn Ho))
    end.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Operational eval_funcall & exec_stmt Proofs on level_update & mario  *)
(* ----------------------------------------------------------------------- *)

(* ---- 2.1 level_update.f_set_mario_initial_cap_powerup:
        In JRB (gCurrCourseNum = 3), FULL eval_funcall is a strict NO-OP!  ---- *)
Lemma sem_binop_Osub_short_int :
  forall ce a b m v,
    sem_binary_operation ce Osub (Vint a) tshort (Vint b) tint m = Some v ->
    v = Vint (Int.sub a b).
Proof.
  intros ce a b m v H.
  unfold sem_binary_operation, sem_sub, sem_binarith, sem_cast in H.
  cbn in H. destruct Archi.ptr64; cbn in H; inv H; reflexivity.
Qed.

Lemma int_sub_3_20 : Int.sub (Int.repr 3) (Int.repr 20) = Int.repr (-17).
Proof. vm_compute. reflexivity. Qed.

Lemma select_switch_jrb_cap_noop :
  forall ls,
    ls = match fn_body level_update.f_set_mario_initial_cap_powerup with
         | Ssequence _ (Sswitch _ l) => l
         | _ => LSnil
         end ->
    seq_of_labeled_statement (select_switch (Int.unsigned (Int.repr (-17))) ls) = Sskip.
Proof. intros ls ->. vm_compute. reflexivity. Qed.

Theorem op_set_mario_initial_cap_powerup_jrb_noop :
  forall (ge : Clight.genv) bm b_course m t m' vres,
    Genv.find_symbol ge level_update._gCurrCourseNum = Some b_course ->
    Mem.load Mint16signed m b_course 0 = Some (Vint (Int.repr 3)) ->
    eval_funcall function_entry2 ge m
      (Internal level_update.f_set_mario_initial_cap_powerup)
      [Vptr bm Ptrofs.zero] t m' vres ->
    m' = m /\ t = E0.
Proof.
  intros ge bm b_course m t m' vres Hsym Hcourse Hevf.
  inv Hevf.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [level_update.f_set_mario_initial_cap_powerup fn_vars fn_params fn_temps] in *.
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end.
  match goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in Hbt; inv Hbt end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ empty_env) = Some m' |- _ =>
    replace (blocks_of_env ge empty_env) with (@nil (block * Z * Z)) in Hfr by reflexivity;
    cbn in Hfr; inv Hfr
  end.
  match goal with Hexec : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbn [level_update.f_set_mario_initial_cap_powerup fn_body] in Hexec;
    inv Hexec
  end.
  - (* Ssequence normal: compute capCourseIndex = 3 - 20, then switch *)
    match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset level_update._t'4 _) _) _ _ _ _ |- _ => rename Hs into Hs1 end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ _ |- _ => rename Hs into Hs2 end.
    destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hs1) as (vc & Hevc & Hs1b).
    pose proof (eval_Evar_global_val_inv ge _ _ level_update._gCurrCourseNum tshort
                  Mint16signed b_course vc Hsym eq_refl Hevc) as Hlc.
    rewrite Hcourse in Hlc. inv Hlc.
    destruct (exec_Sset_inv _ _ _ _ _ _ _ _ _ _ Hs1b) as (vidx & Hevidx & Ht1 & Hle1 & Hm1 & _).
    subst.
    destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hevidx) as (va & vb & Heva & Hevb & Hbin).
    apply eval_Etempvar_inv in Heva. rewrite PTree.gss in Heva. inv Heva.
    apply eval_Econst_int_inv in Hevb. subst vb.
    cbn [typeof] in Hbin. apply sem_binop_Osub_short_int in Hbin. subst vidx.
    rewrite int_sub_3_20 in Hs2.
    inv Hs2.
    match goal with Hevs : eval_expr _ _ _ _ (Etempvar level_update._capCourseIndex _) _ |- _ =>
      apply eval_Etempvar_inv in Hevs; rewrite PTree.gss in Hevs; inv Hevs end.
    match goal with Hss : sem_switch_arg _ _ = Some _ |- _ =>
      cbn [typeof sem_switch_arg] in Hss; inv Hss end.
    match goal with Hsw : exec_stmt _ _ _ _ _ (seq_of_labeled_statement (select_switch _ _)) _ _ _ _ |- _ => rename Hsw into Hsw0 end.
    rewrite (select_switch_jrb_cap_noop _ eq_refl) in Hsw0.
    inv Hsw0. rewrite E0_left. split; reflexivity.
  - (* Ssequence abnormal impossible because Sset; Sset always terminates Out_normal *)
    match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset level_update._t'4 _) _) _ _ _ _ |- _ => rename Hs into Hs1 end.
    destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hs1) as (vc & _ & Hs1b).
    destruct (exec_Sset_inv _ _ _ _ _ _ _ _ _ _ Hs1b) as (_ & _ & _ & _ & _ & Ho).
    contradiction.
Qed.

(* ---- 2.2 mario.f_mario_reset_bodystate:
        FULL eval_funcall resets capState=1, eyeState=0, handState=0,
        modelState=0, wingFlutter=0, and clears MARIO_PUNCHING (bit 64) in flags! ---- *)
Lemma sem_binop_Oand_uint_int :
  forall ce a b m v,
    sem_binary_operation ce Oand (Vint a) tuint (Vint b) tint m = Some v ->
    v = Vint (Int.and a b).
Proof.
  intros ce a b m v H.
  unfold sem_binary_operation, sem_and, sem_binarith, sem_cast in H.
  cbn in H. destruct Archi.ptr64; cbn in H; inv H; reflexivity.
Qed.

Lemma eval_cast_int_to_schar :
  forall n m v,
    sem_cast (Vint n) tint tschar m = Some v ->
    v = Vint (Int.sign_ext 8 n).
Proof.
  intros n m v H. unfold sem_cast in H. cbn in H. inv H. reflexivity.
Qed.

Lemma eval_cast_int_to_short :
  forall n m v,
    sem_cast (Vint n) tint tshort m = Some v ->
    v = Vint (Int.sign_ext 16 n).
Proof.
  intros n m v H. unfold sem_cast in H. cbn in H. inv H. reflexivity.
Qed.

Lemma eval_cast_uint_to_uint :
  forall n m v,
    sem_cast (Vint n) tuint tuint m = Some v ->
    v = Vint n.
Proof.
  intros n m v H. unfold sem_cast in H. cbn in H. destruct Archi.ptr64; cbn in H; inv H; reflexivity.
Qed.

Theorem op_mario_reset_bodystate_exact :
  forall ge bm bb f0 m t m' vres,
    cenv_has_mario_and_body ge ->
    bm <> bb ->
    Mem.load Mptr m bm 152 = Some (Vptr bb Ptrofs.zero) ->
    Mem.load Mint32 m bm 4 = Some (Vint f0) ->
    eval_funcall function_entry2 ge m
      (Internal mario.f_mario_reset_bodystate)
      [Vptr bm Ptrofs.zero] t m' vres ->
    Mem.load Mint8signed  m' bb 4 = Some (Vint (Int.repr 1)) /\
    Mem.load Mint8signed  m' bb 5 = Some (Vint Int.zero) /\
    Mem.load Mint8signed  m' bb 6 = Some (Vint Int.zero) /\
    Mem.load Mint8signed  m' bb 7 = Some (Vint Int.zero) /\
    Mem.load Mint16signed m' bb 8 = Some (Vint Int.zero) /\
    Mem.load Mint32       m' bm 4 = Some (Vint (Int.and f0 (Int.not (Int.repr 64)))) /\
    Mem.unchanged_on (fun b o => (b <> bb \/ ~ (4 <= o < 10)) /\ (b <> bm \/ ~ (4 <= o < 8))) m m'.
Proof.
  intros ge bm bb f0 m t m' vres [HceMS HceBS] Hneq Hbs_ptr Hflags0 Hevf.
  destruct ms_surviving_offsets_exact as (Hfo_flags & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfo_mbs & _).
  destruct bs_offsets_exact as (Hfo_cap & Hfo_eye & Hfo_hand & Hfo_wing & Hfo_model & _).
  assert (Hbd4   : 0 <= 4   <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
  assert (Hbd5   : 0 <= 5   <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
  assert (Hbd6   : 0 <= 6   <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
  assert (Hbd7   : 0 <= 7   <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
  assert (Hbd8   : 0 <= 8   <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
  assert (Hbd152 : 0 <= 152 <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
  inv Hevf.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [mario.f_mario_reset_bodystate fn_vars fn_params fn_temps] in *.
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end.
  rename m1 into m.
  match goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in Hbt; inv Hbt end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ empty_env) = Some m' |- _ =>
    replace (blocks_of_env ge empty_env) with (@nil (block * Z * Z)) in Hfr by reflexivity;
    cbn in Hfr; inv Hfr
  end.
  match goal with Hexec : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbn [mario.f_mario_reset_bodystate fn_body] in Hexec;
    rename Hexec into H0
  end.
  match goal with H : exec_stmt _ _ _ ?le _ _ _ _ _ _ |- _ => set (le0 := le) in * end.
  assert (Hlem0 : le0 ! mario._m = Some (Vptr bm Ptrofs.zero)) by (unfold le0; rewrite PTree.gss; reflexivity).
  (* Step 1: bodyState = m->marioBodyState *)
  destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ H0) as (vbs & Hevbs & Hs1).
  assert (Ham_bsp : access_mode (tptr (Tstruct mario._MarioBodyState noattr)) = By_value Mptr) by reflexivity.
  pose proof (eval_struct_field_load ge empty_env le0 _ mario._m bm mario._MarioState ms_members
                mario_ce mario._marioBodyState _ 152 Mptr vbs HceMS Hlem0 Hfo_mbs Ham_bsp Hbd152 Hevbs) as Hlbs.
  rewrite Hbs_ptr in Hlbs. inv Hlbs.
  set (le1 := PTree.set mario._bodyState (Vptr bb Ptrofs.zero) le0) in *.
  assert (Hle1_bs : le1 ! mario._bodyState = Some (Vptr bb Ptrofs.zero)) by (unfold le1; rewrite PTree.gss; reflexivity).
  assert (Hle1_m  : le1 ! mario._m = Some (Vptr bm Ptrofs.zero)) by (unfold le1; rewrite PTree.gso by neq_disc; exact Hlem0).
  (* Step 2: bodyState->capState = 1 *)
  destruct (exec_Ssequence_Sassign_struct_field_inv _ _ _ _ mario._bodyState bb mario._MarioBodyState
              bs_members mario_ce mario._capState tschar 4 Mint8signed _ _ _ _ _ _
              HceBS Hle1_bs Hfo_cap eq_refl Hbd4 Hs1) as (v1r & v1 & m1 & Hev1 & Hca1 & Hst1 & Hs2).
  apply eval_Econst_int_inv in Hev1. subst v1r. cbn [typeof] in Hca1. apply eval_cast_int_to_schar in Hca1. subst v1.
  (* Step 3: bodyState->eyeState = 0 *)
  destruct (exec_Ssequence_Sassign_struct_field_inv _ _ _ _ mario._bodyState bb mario._MarioBodyState
              bs_members mario_ce mario._eyeState tschar 5 Mint8signed _ _ _ _ _ _
              HceBS Hle1_bs Hfo_eye eq_refl Hbd5 Hs2) as (v2r & v2 & m2 & Hev2 & Hca2 & Hst2 & Hs3).
  apply eval_Econst_int_inv in Hev2. subst v2r. cbn [typeof] in Hca2. apply eval_cast_int_to_schar in Hca2. subst v2.
  (* Step 4: bodyState->handState = 0 *)
  destruct (exec_Ssequence_Sassign_struct_field_inv _ _ _ _ mario._bodyState bb mario._MarioBodyState
              bs_members mario_ce mario._handState tschar 6 Mint8signed _ _ _ _ _ _
              HceBS Hle1_bs Hfo_hand eq_refl Hbd6 Hs3) as (v3r & v3 & m3 & Hev3 & Hca3 & Hst3 & Hs4).
  apply eval_Econst_int_inv in Hev3. subst v3r. cbn [typeof] in Hca3. apply eval_cast_int_to_schar in Hca3. subst v3.
  (* Step 5: bodyState->modelState = 0 *)
  destruct (exec_Ssequence_Sassign_struct_field_inv _ _ _ _ mario._bodyState bb mario._MarioBodyState
              bs_members mario_ce mario._modelState tshort 8 Mint16signed _ _ _ _ _ _
              HceBS Hle1_bs Hfo_model eq_refl Hbd8 Hs4) as (v4r & v4 & m4 & Hev4 & Hca4 & Hst4 & Hs5).
  apply eval_Econst_int_inv in Hev4. subst v4r. cbn [typeof] in Hca4. apply eval_cast_int_to_short in Hca4. subst v4.
  (* Step 6: bodyState->wingFlutter = 0 *)
  destruct (exec_Ssequence_Sassign_struct_field_inv _ _ _ _ mario._bodyState bb mario._MarioBodyState
              bs_members mario_ce mario._wingFlutter tschar 7 Mint8signed _ _ _ _ _ _
              HceBS Hle1_bs Hfo_wing eq_refl Hbd7 Hs5) as (v5r & v5 & m5 & Hev5 & Hca5 & Hst5 & Hs6).
  apply eval_Econst_int_inv in Hev5. subst v5r. cbn [typeof] in Hca5. apply eval_cast_int_to_schar in Hca5. subst v5.
  (* Step 7: m->flags &= ~64 *)
  destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hs6) as (vf & Hevf0 & Hs7).
  pose proof (eval_struct_field_load ge empty_env _ m5 mario._m bm mario._MarioState ms_members
                mario_ce mario._flags tuint 4 Mint32 vf HceMS Hle1_m Hfo_flags eq_refl Hbd4 Hevf0) as Hlf.
  assert (Hfl5 : Mem.load Mint32 m5 bm 4 = Some (Vint f0)).
  { rewrite (Mem.load_store_other _ _ _ _ _ _ Hst5) by (left; exact Hneq).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst4) by (left; exact Hneq).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst3) by (left; exact Hneq).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst2) by (left; exact Hneq).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1) by (left; exact Hneq).
    exact Hflags0. }
  rewrite Hfl5 in Hlf. inv Hlf.
  assert (Hle2_m : (PTree.set mario._t'1 (Vint f0) le1) ! mario._m = Some (Vptr bm Ptrofs.zero))
    by (rewrite PTree.gso by neq_disc; exact Hle1_m).
  destruct (exec_Sassign_struct_field_inv _ _ _ _ mario._m bm mario._MarioState ms_members
              mario_ce mario._flags tuint 4 Mint32 _ _ _ _ _
              HceMS Hle2_m Hfo_flags eq_refl Hbd4 Hs7) as (v6r & v6 & Hev6 & Hca6 & Hst6 & _ & _ & _).
  destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hev6) as (va & vb & Heva & Hevb & Hbin).
  apply eval_Etempvar_inv in Heva. rewrite PTree.gss in Heva. inv Heva.
  destruct (eval_Eunop_inv _ _ _ _ _ _ _ _ Hevb) as (vc & Hevc & Hun).
  apply eval_Econst_int_inv in Hevc. subst vc.
  cbn [typeof sem_unary_operation sem_notint classify_notint] in Hun. inv Hun.
  cbn [typeof] in Hbin. apply sem_binop_Oand_uint_int in Hbin. subst v6r.
  cbn [typeof] in Hca6. apply eval_cast_uint_to_uint in Hca6. subst v6.
  (* Verify all 6 final loads + unchanged_on *)
  assert (Hse1 : Int.sign_ext 8 (Int.repr 1) = Int.repr 1) by (vm_compute; reflexivity).
  assert (Hse08 : Int.sign_ext 8 (Int.repr 0) = Int.zero) by (vm_compute; reflexivity).
  assert (Hse016 : Int.sign_ext 16 (Int.repr 0) = Int.zero) by (vm_compute; reflexivity).
  repeat (lazymatch goal with |- _ /\ _ => split end).
  - rewrite (Mem.load_store_other _ _ _ _ _ _ Hst6) by (left; auto).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst5) by (right; left; cbn; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst4) by (right; left; cbn; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst3) by (right; left; cbn; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst2) by (right; left; cbn; lia).
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst1) as Hs.
    cbn [Val.load_result] in Hs. rewrite !Hse1 in Hs. exact Hs.
  - rewrite (Mem.load_store_other _ _ _ _ _ _ Hst6) by (left; auto).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst5) by (right; left; cbn; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst4) by (right; left; cbn; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst3) by (right; left; cbn; lia).
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst2) as Hs.
    cbn [Val.load_result] in Hs. rewrite Hse08 in Hs.
    replace (Int.sign_ext 8 Int.zero) with Int.zero in Hs by (vm_compute; reflexivity). exact Hs.
  - rewrite (Mem.load_store_other _ _ _ _ _ _ Hst6) by (left; auto).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst5) by (right; left; cbn; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst4) by (right; left; cbn; lia).
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst3) as Hs.
    cbn [Val.load_result] in Hs. rewrite Hse08 in Hs.
    replace (Int.sign_ext 8 Int.zero) with Int.zero in Hs by (vm_compute; reflexivity). exact Hs.
  - rewrite (Mem.load_store_other _ _ _ _ _ _ Hst6) by (left; auto).
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst5) as Hs.
    cbn [Val.load_result] in Hs. rewrite Hse08 in Hs.
    replace (Int.sign_ext 8 Int.zero) with Int.zero in Hs by (vm_compute; reflexivity). exact Hs.
  - rewrite (Mem.load_store_other _ _ _ _ _ _ Hst6) by (left; auto).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst5) by (right; right; cbn; lia).
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst4) as Hs.
    cbn [Val.load_result] in Hs. rewrite Hse016 in Hs.
    replace (Int.sign_ext 16 Int.zero) with Int.zero in Hs by (vm_compute; reflexivity). exact Hs.
  - pose proof (Mem.load_store_same _ _ _ _ _ _ Hst6) as Hs.
    cbn [Val.load_result] in Hs. exact Hs.
  - eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst1 | intros i Hi Hp; cbn beta in Hp; destruct Hp as [[Hne|Hnot] _]; [exact (Hne eq_refl) | apply Hnot; cbn in Hi; lia]] |].
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst2 | intros i Hi Hp; cbn beta in Hp; destruct Hp as [[Hne|Hnot] _]; [exact (Hne eq_refl) | apply Hnot; cbn in Hi; lia]] |].
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst3 | intros i Hi Hp; cbn beta in Hp; destruct Hp as [[Hne|Hnot] _]; [exact (Hne eq_refl) | apply Hnot; cbn in Hi; lia]] |].
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst4 | intros i Hi Hp; cbn beta in Hp; destruct Hp as [[Hne|Hnot] _]; [exact (Hne eq_refl) | apply Hnot; cbn in Hi; lia]] |].
    eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst5 | intros i Hi Hp; cbn beta in Hp; destruct Hp as [[Hne|Hnot] _]; [exact (Hne eq_refl) | apply Hnot; cbn in Hi; lia]] |].
    eapply Mem.store_unchanged_on; [exact Hst6 | intros i Hi Hp; cbn beta in Hp; destruct Hp as [_ [Hne|Hnot]]; [exact (Hne eq_refl) | apply Hnot; cbn in Hi; lia]].
Qed.

(* ---- 2.3 mario.f_init_mario: Operational exec_stmt proofs that
        (a) flags is overwritten to 0 or 17 (ZERO Wing/Metal/Vanish cap bits 0x0E)
        (b) forwardVel, squishTimer, hurtCounter, healCounter, capTimer,
            quicksandDepth, heldObj, riddenObj, usedObj are all zeroed! ---- *)
Definition stmt_init_mario_flags_if : statement :=
  Sifthenelse
    (Ebinop Oand (Etempvar mario._t'1 tuint)
       (Ebinop Oor
          (Ebinop Oor
             (Ebinop Oor
                (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 16) tint) tint)
                (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 17) tint) tint) tint)
             (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 18) tint) tint) tint)
          (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 19) tint) tint) tint)
       tuint)
    (Ssequence
       (Sset mario._t'98 (Evar mario._gMarioState tyMSp))
       (Sassign (Efield (Ederef (Etempvar mario._t'98 tyMSp) tyMS) mario._flags tuint)
          (Econst_int (Int.repr 0) tint)))
    (Ssequence
       (Sset mario._t'97 (Evar mario._gMarioState tyMSp))
       (Sassign (Efield (Ederef (Etempvar mario._t'97 tyMSp) tyMS) mario._flags tuint)
          (Ebinop Oor (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 16) tint) tint))).

Lemma init_mario_contains_flags_if :
  sub_stmt stmt_init_mario_flags_if (fn_body mario.f_init_mario).
Proof.
  unfold mario.f_init_mario, fn_body, stmt_init_mario_flags_if, tyMSp, tyMS.
  do 5 apply sub_seq_r. apply sub_seq_l. apply sub_seq_r. apply sub_refl.
Qed.

(* Bitmask 14 = 0x02 (VANISH) | 0x04 (METAL) | 0x08 (WING) *)
Definition SPECIAL_CAP_BITS : int := Int.repr 14.

Lemma sem_binop_Oor_int_int :
  forall ce a b m v,
    sem_binary_operation ce Oor (Vint a) tint (Vint b) tint m = Some v ->
    v = Vint (Int.or a b).
Proof.
  intros ce a b m v H.
  unfold sem_binary_operation, sem_or, sem_binarith, sem_cast in H.
  cbn in H. destruct Archi.ptr64; cbn in H; inv H; reflexivity.
Qed.

Lemma eval_cast_int_to_uint :
  forall n m v,
    sem_cast (Vint n) tint tuint m = Some v ->
    v = Vint n.
Proof.
  intros n m v H. unfold sem_cast in H. cbn in H. destruct Archi.ptr64; cbn in H; inv H; reflexivity.
Qed.

Theorem op_init_mario_flags_no_special_caps :
  forall ge le m b_gms bm t le' m' out,
    cenv_struct_matches ge mario_ce mario._MarioState ms_members ->
    Genv.find_symbol ge mario._gMarioState = Some b_gms ->
    Mem.load Mptr m b_gms 0 = Some (Vptr bm Ptrofs.zero) ->
    exec_stmt function_entry2 ge empty_env le m stmt_init_mario_flags_if t le' m' out ->
    exists f1,
      Mem.load Mint32 m' bm 4 = Some (Vint f1) /\
      (f1 = Int.zero \/ f1 = Int.repr 17) /\
      Int.and f1 SPECIAL_CAP_BITS = Int.zero /\
      out = Out_normal.
Proof.
  intros ge le m b_gms bm t le' m' out Hce Hsym Hgms Hexec.
  destruct ms_surviving_offsets_exact as [Hfo_flags _].
  assert (Hbd4 : 0 <= 4 <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
  assert (Ham_p : access_mode tyMSp = By_value Mptr) by reflexivity.
  unfold stmt_init_mario_flags_if in Hexec.
  destruct (exec_Sifthenelse_inv _ _ _ _ _ _ _ _ _ _ _ Hexec) as (_ & b & _ & _ & Hbr).
  destruct b.
  - (* True branch: gMarioState->flags = 0 *)
    destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hbr) as (vp & Hevp & Hass).
    pose proof (eval_Evar_global_val_inv ge le m mario._gMarioState tyMSp Mptr b_gms vp Hsym Ham_p Hevp) as Hlp.
    rewrite Hgms in Hlp. inv Hlp.
    assert (Ht98 : (PTree.set mario._t'98 (Vptr bm Ptrofs.zero) le) ! mario._t'98 = Some (Vptr bm Ptrofs.zero))
      by (rewrite PTree.gss; reflexivity).
    destruct (exec_Sassign_struct_field_inv _ _ _ _ mario._t'98 bm mario._MarioState ms_members
                mario_ce mario._flags tuint 4 Mint32 _ _ _ _ _
                Hce Ht98 Hfo_flags eq_refl Hbd4 Hass) as (v2 & v & Hev2 & Hca & Hst & _ & _ & ->).
    apply eval_Econst_int_inv in Hev2. subst v2.
    cbn [typeof] in Hca. apply eval_cast_int_to_uint in Hca. subst v.
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hl'.
    cbn [Val.load_result] in Hl'.
    exists Int.zero. split; [exact Hl' | split; [left; reflexivity | split; [vm_compute; reflexivity | reflexivity]]].
  - (* False branch: gMarioState->flags = 1 | 16 = 17 *)
    destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hbr) as (vp & Hevp & Hass).
    pose proof (eval_Evar_global_val_inv ge le m mario._gMarioState tyMSp Mptr b_gms vp Hsym Ham_p Hevp) as Hlp.
    rewrite Hgms in Hlp. inv Hlp.
    assert (Ht97 : (PTree.set mario._t'97 (Vptr bm Ptrofs.zero) le) ! mario._t'97 = Some (Vptr bm Ptrofs.zero))
      by (rewrite PTree.gss; reflexivity).
    destruct (exec_Sassign_struct_field_inv _ _ _ _ mario._t'97 bm mario._MarioState ms_members
                mario_ce mario._flags tuint 4 Mint32 _ _ _ _ _
                Hce Ht97 Hfo_flags eq_refl Hbd4 Hass) as (v2 & v & Hev2 & Hca & Hst & _ & _ & ->).
    destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hev2) as (va & vb & Heva & Hevb & Hbin).
    apply eval_Econst_int_inv in Heva. subst va.
    apply eval_Econst_int_inv in Hevb. subst vb.
    cbn [typeof] in Hbin. apply sem_binop_Oor_int_int in Hbin. subst v2.
    cbn [typeof] in Hca. apply eval_cast_int_to_uint in Hca. subst v.
    replace (Int.or (Int.repr 1) (Int.repr 16)) with (Int.repr 17) in Hst by (vm_compute; reflexivity).
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hl'.
    cbn [Val.load_result] in Hl'.
    exists (Int.repr 17). split; [exact Hl' | split; [right; reflexivity | split; [vm_compute; reflexivity | reflexivity]]].
Qed.

(* Operational reset of gMarioState->forwardVel = 0.0f inside mario.f_init_mario *)
Definition stmt_init_mario_forwardVel_zero : statement :=
  Ssequence
    (Sset mario._t'96 (Evar mario._gMarioState tyMSp))
    (Sassign (Efield (Ederef (Etempvar mario._t'96 tyMSp) tyMS) mario._forwardVel tfloat)
       (Econst_single (Float32.of_bits (Int.repr 0)) tfloat)).

Lemma init_mario_contains_forwardVel_zero :
  sub_stmt stmt_init_mario_forwardVel_zero (fn_body mario.f_init_mario).
Proof.
  unfold mario.f_init_mario, fn_body, stmt_init_mario_forwardVel_zero, tyMSp, tyMS.
  do 6 apply sub_seq_r. apply sub_seq_l. apply sub_refl.
Qed.

Theorem op_init_mario_forwardVel_zero :
  forall ge le m b_gms bm t le' m' out,
    cenv_struct_matches ge mario_ce mario._MarioState ms_members ->
    Genv.find_symbol ge mario._gMarioState = Some b_gms ->
    Mem.load Mptr m b_gms 0 = Some (Vptr bm Ptrofs.zero) ->
    exec_stmt function_entry2 ge empty_env le m stmt_init_mario_forwardVel_zero t le' m' out ->
    Mem.load Mfloat32 m' bm 84 = Some (Vsingle (Float32.of_bits (Int.repr 0))) /\
    out = Out_normal.
Proof.
  intros ge le m b_gms bm t le' m' out Hce Hsym Hgms Hexec.
  destruct ms_surviving_offsets_exact as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hfo_fv & _).
  assert (Hbd84 : 0 <= 84 <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
  assert (Ham_p : access_mode tyMSp = By_value Mptr) by reflexivity.
  unfold stmt_init_mario_forwardVel_zero in Hexec.
  destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hexec) as (vp & Hevp & Hass).
  pose proof (eval_Evar_global_val_inv ge le m mario._gMarioState tyMSp Mptr b_gms vp Hsym Ham_p Hevp) as Hlp.
  rewrite Hgms in Hlp. inv Hlp.
  assert (Ht96 : (PTree.set mario._t'96 (Vptr bm Ptrofs.zero) le) ! mario._t'96 = Some (Vptr bm Ptrofs.zero))
    by (rewrite PTree.gss; reflexivity).
  destruct (exec_Sassign_struct_field_inv _ _ _ _ mario._t'96 bm mario._MarioState ms_members
              mario_ce mario._forwardVel tfloat 84 Mfloat32 _ _ _ _ _
              Hce Ht96 Hfo_fv eq_refl Hbd84 Hass) as (v2 & v & Hev2 & Hca & Hst & _ & _ & ->).
  apply eval_Econst_single_inv in Hev2. subst v2.
  unfold sem_cast in Hca. cbn in Hca. inv Hca.
  pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hl'.
  cbn [Val.load_result] in Hl'.
  split; [exact Hl' | reflexivity].
Qed.

(* ---- 2.4 mario.f_mario_set_forward_vel:
        FULL eval_funcall unconditionally overwrites forwardVel, slideVelX,
        slideVelZ, vel[0], vel[2] from (fv, faceAngle[1])! ---- *)
Lemma eval_lvalue_marray_elem :
  forall ge e le m p b sid mems ce0 fld ety n a1 a2 idx delta ch loc ofs bf,
    cenv_struct_matches ge ce0 sid mems ->
    le ! p = Some (Vptr b Ptrofs.zero) ->
    field_offset ce0 fld mems = OK (delta, Full) ->
    access_mode ety = By_value ch ->
    0 <= delta -> 0 <= idx < 16 ->
    delta + size_chunk ch * idx <= Ptrofs.max_unsigned ->
    eval_lvalue ge e le m
      (Ederef
         (Ebinop Oadd
            (Efield (Ederef (Etempvar p (tptr (Tstruct sid noattr))) (Tstruct sid noattr))
               fld (Tarray ety n a1))
            (Econst_int (Int.repr idx) tint) (Tpointer ety a2))
         ety) loc ofs bf ->
    loc = b /\ Ptrofs.unsigned ofs = delta + size_chunk ch * idx /\ bf = Full.
Proof.
  intros ge e le m p b sid mems ce0 fld ety n a1 a2 idx delta ch loc ofs bf
         Hce Hlep Hfo Ham Hd Hidx Hmax Hlv.
  inv Hlv.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  end.
  match goal with He1 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv He1 end.
  assert (Hdm : 0 <= delta <= Ptrofs.max_unsigned) by (pose proof (size_chunk_pos ch); nia).
  match goal with Hlvf : eval_lvalue _ _ _ _ (Efield _ _ _) ?lb ?ob ?bfb |- _ =>
    pose proof (eval_lvalue_struct_field ge e le m p b sid mems ce0 fld (Tarray ety n a1) delta
                  lb ob bfb Hce Hlep Hfo Hdm Hlvf) as (Hlb & Hob & Hbfb);
    rewrite Hlb, Hbfb in *;
    replace ob with (Ptrofs.repr delta) in * by (rewrite <- (Ptrofs.repr_unsigned ob), Hob; reflexivity);
    clear Hlb Hob Hbfb
  end.
  match goal with Hdf : deref_loc _ _ _ _ _ _ |- _ =>
    inv Hdf; try (match goal with H : access_mode _ = _ |- _ => cbn [access_mode] in H; discriminate H end);
    try (match goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end)
  end.
  match goal with He2 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    apply eval_Econst_int_inv in He2; subst
  end.
  match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    unfold sem_binary_operation, sem_add in Hs;
    cbn [typeof classify_add] in Hs;
    unfold sem_add_ptr_int in Hs;
    cbn [Archi.ptr64] in Hs;
    inv Hs
  end.
  assert (Hsz : sizeof (genv_cenv ge) ety = size_chunk ch).
  { destruct ety; try destruct i; try destruct s; try destruct f; cbn in Ham; inv Ham; reflexivity. }
  rewrite Hsz.
  replace (Ptrofs.of_ints (Int.repr idx)) with (Ptrofs.repr idx).
  2:{ unfold Ptrofs.of_ints. f_equal. rewrite Int.signed_repr; [reflexivity |].
      destruct int_bounds_exact as [Hmin Hmx]. rewrite Hmin, Hmx. lia. }
  unfold Ptrofs.add, Ptrofs.mul.
  assert (Hch_le : 0 < size_chunk ch <= 8) by (destruct ch; cbn; lia).
  rewrite (Ptrofs.unsigned_repr (size_chunk ch)) by (rewrite ptrofs_max_unsigned_exact; lia).
  rewrite (Ptrofs.unsigned_repr idx) by (rewrite ptrofs_max_unsigned_exact; lia).
  rewrite (Ptrofs.unsigned_repr delta) by (rewrite ptrofs_max_unsigned_exact in *; lia).
  rewrite (Ptrofs.unsigned_repr (size_chunk ch * idx)) by (rewrite ptrofs_max_unsigned_exact in *; nia).
  rewrite Ptrofs.unsigned_repr by (rewrite ptrofs_max_unsigned_exact in *; nia).
  auto.
Qed.

Theorem op_mario_set_forward_vel_overwrites_vel_and_slide :
  forall ge bm b_sin fv yaw sinv cosv m t m' vres,
    cenv_struct_matches ge mario_ce mario._MarioState ms_members ->
    Genv.find_symbol ge mario._gSineTable = Some b_sin ->
    bm <> b_sin ->
    Mem.load Mint16signed m bm 46 = Some (Vint yaw) ->
    Mem.load Mfloat32 m b_sin (4 * Int.unsigned (Int.shr (Int.zero_ext 16 yaw) (Int.repr 4))) = Some (Vsingle sinv) ->
    Mem.load Mfloat32 m b_sin (4096 + 4 * Int.unsigned (Int.shr (Int.zero_ext 16 yaw) (Int.repr 4))) = Some (Vsingle cosv) ->
    eval_funcall function_entry2 ge m
      (Internal mario.f_mario_set_forward_vel)
      [Vptr bm Ptrofs.zero; Vsingle fv] t m' vres ->
    Mem.load Mfloat32 m' bm 84 = Some (Vsingle fv) /\
    Mem.load Mfloat32 m' bm 88 = Some (Vsingle (Float32.mul sinv fv)) /\
    Mem.load Mfloat32 m' bm 92 = Some (Vsingle (Float32.mul cosv fv)) /\
    Mem.load Mfloat32 m' bm 72 = Some (Vsingle (Float32.mul sinv fv)) /\
    Mem.load Mfloat32 m' bm 80 = Some (Vsingle (Float32.mul cosv fv)).
Proof.
  intros ge bm b_sin fv yaw sinv cosv m t m' vres Hce Hsym_sin Hneq Hyaw Hsin Hcos Hevf.
  destruct ms_surviving_offsets_exact
    as (_ & _ & _ & _ & _ & _ & Hfo_fa & _ & Hfo_vel & Hfo_fv & Hfo_sx & Hfo_sz & _).
  assert (Hbd44 : 0 <= 44 <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
  assert (Hbd72 : 0 <= 72 <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
  assert (Hbd84 : 0 <= 84 <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
  assert (Hbd88 : 0 <= 88 <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
  assert (Hbd92 : 0 <= 92 <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
  set (sidx := Int.shr (Int.zero_ext 16 yaw) (Int.repr 4)).
  assert (Hsidx_rng : 0 <= Int.unsigned sidx < 4096).
  { unfold sidx.
    assert (Hze : 0 <= Int.unsigned (Int.zero_ext 16 yaw) < 65536).
    { pose proof (Int.zero_ext_range 16 yaw (ltac:(change Int.zwordsize with 32; lia))).
      replace (two_p 16) with 65536 in H by (vm_compute; reflexivity). exact H. }
    unfold Int.shr.
    replace (Int.unsigned (Int.repr 4)) with 4 by (vm_compute; reflexivity).
    assert (Hsg : Int.signed (Int.zero_ext 16 yaw) = Int.unsigned (Int.zero_ext 16 yaw)).
    { unfold Int.signed. destruct (zlt (Int.unsigned (Int.zero_ext 16 yaw)) Int.half_modulus); [reflexivity |].
      exfalso. replace Int.half_modulus with 2147483648 in g by (vm_compute; reflexivity). lia. }
    rewrite Hsg.
    rewrite Z.shiftr_div_pow2 by lia.
    replace (2 ^ 4) with 16 by reflexivity.
    assert (Hdiv : 0 <= Int.unsigned (Int.zero_ext 16 yaw) / 16 < 4096)
      by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    rewrite Int.unsigned_repr; [exact Hdiv | replace Int.max_unsigned with 4294967295 by (vm_compute; reflexivity); lia]. }
  assert (Hsidx_signed : Int.signed sidx = Int.unsigned sidx).
  { unfold Int.signed. destruct (zlt (Int.unsigned sidx) Int.half_modulus); [reflexivity |].
    exfalso. replace Int.half_modulus with 2147483648 in g by (vm_compute; reflexivity). lia. }
  inv Hevf.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [mario.f_mario_set_forward_vel fn_vars fn_params fn_temps] in *.
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end.
  rename m1 into m.
  match goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in Hbt; inv Hbt end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ empty_env) = Some m' |- _ =>
    replace (blocks_of_env ge empty_env) with (@nil (block * Z * Z)) in Hfr by reflexivity;
    cbn in Hfr; inv Hfr
  end.
  match goal with Hexec : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbn [mario.f_mario_set_forward_vel fn_body] in Hexec;
    rename Hexec into H0
  end.
  match goal with H : exec_stmt _ _ _ ?le _ _ _ _ _ _ |- _ => set (le0 := le) in * end.
  assert (Hle0_m : le0 ! mario._m = Some (Vptr bm Ptrofs.zero))
    by (unfold le0; rewrite PTree.gso by neq_disc; rewrite PTree.gss; reflexivity).
  assert (Hle0_fv : le0 ! mario._forwardVel = Some (Vsingle fv))
    by (unfold le0; rewrite PTree.gss; reflexivity).
  (* Step 1: m->forwardVel = forwardVel *)
  destruct (exec_Ssequence_Sassign_struct_field_inv _ _ _ _ mario._m bm mario._MarioState ms_members
              mario_ce mario._forwardVel tfloat 84 Mfloat32 _ _ _ _ _ _
              Hce Hle0_m Hfo_fv eq_refl Hbd84 H0) as (v1r & v1 & m1 & Hev1 & Hca1 & Hst_fv & H1).
  apply eval_Etempvar_inv in Hev1. rewrite Hle0_fv in Hev1. inv Hev1.
  unfold sem_cast in Hca1. cbn in Hca1. inv Hca1.
  assert (Hmfv1 : Mem.load Mfloat32 m1 bm 84 = Some (Vsingle fv)).
  { pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_fv) as Hs. cbn in Hs. exact Hs. }
  assert (Hyaw1 : Mem.load Mint16signed m1 bm 46 = Some (Vint yaw)).
  { rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fv); [exact Hyaw | right; left; cbn; lia]. }
  assert (Hsin1 : Mem.load Mfloat32 m1 b_sin (4 * Int.unsigned sidx) = Some (Vsingle sinv)).
  { rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fv); [exact Hsin | left; auto]. }
  assert (Hcos1 : Mem.load Mfloat32 m1 b_sin (4096 + 4 * Int.unsigned sidx) = Some (Vsingle cosv)).
  { rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_fv); [exact Hcos | left; auto]. }
  (* Helper for a sin/cos lookup + slideVel assignment block *)
  assert (Hblk_sx :
    forall t1 le1 m2 out1,
      exec_stmt function_entry2 ge empty_env le0 m1
        (Ssequence
           (Sset mario._t'6
              (Ederef
                 (Ebinop Oadd
                    (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._faceAngle (tarray tshort 3))
                    (Econst_int (Int.repr 1) tint) (tptr tshort)) tshort))
           (Ssequence
              (Sset mario._t'7
                 (Ederef
                    (Ebinop Oadd (Evar mario._gSineTable (tarray tfloat 0))
                       (Ebinop Oshr (Ecast (Etempvar mario._t'6 tshort) tushort)
                          (Econst_int (Int.repr 4) tint) tint) (tptr tfloat)) tfloat))
              (Ssequence
                 (Sset mario._t'8 (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._forwardVel tfloat))
                 (Sassign (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._slideVelX tfloat)
                    (Ebinop Omul (Etempvar mario._t'7 tfloat) (Etempvar mario._t'8 tfloat) tfloat)))))
        t1 le1 m2 out1 ->
      Mem.store Mfloat32 m1 bm 88 (Vsingle (Float32.mul sinv fv)) = Some m2 /\
      le1 ! mario._m = Some (Vptr bm Ptrofs.zero) /\ out1 = Out_normal).
  { intros t1 le1 m2 out1 Hx.
    destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hx) as (v6 & Hev6 & Hx1).
    inv Hev6.
    match goal with Hlv : eval_lvalue _ _ _ _ _ ?loc ?ofs ?bf, Hd : deref_loc _ _ _ _ _ _ |- _ =>
      pose proof (eval_lvalue_marray_elem ge empty_env le0 m1 mario._m bm mario._MarioState ms_members
                    mario_ce mario._faceAngle tshort 3 noattr noattr 1 44 Mint16signed loc ofs bf
                    Hce Hle0_m Hfo_fa eq_refl (ltac:(lia)) (ltac:(lia))
                    (ltac:(rewrite ptrofs_max_unsigned_exact; cbn; lia)) Hlv) as (Hl1 & Ho1 & Hb1);
      rewrite Hl1, Hb1 in Hd; cbn [typeof] in Hd;
      inv Hd; try (match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; discriminate Hm end);
      match goal with Hm : access_mode tshort = By_value ?ch0, Hl : Mem.loadv _ _ _ = _ |- _ =>
        cbn in Hm; inv Hm; unfold Mem.loadv in Hl; rewrite Ho1 in Hl; cbn in Hl;
        rewrite Hyaw1 in Hl; inv Hl
      end
    end.
    destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hx1) as (v7 & Hev7 & Hx2).
    inv Hev7.
    match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) ?loc ?ofs ?bf, Hd : deref_loc _ _ _ _ _ _ |- _ =>
      inv Hlv;
      match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
        destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ He) as (vg & vi & Hevg & Hevi & Hbin);
        apply (eval_Evar_global_array_inv ge _ m1 mario._gSineTable tfloat 0 noattr b_sin vg Hsym_sin) in Hevg; subst vg;
        destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hevi) as (vsh1 & vsh2 & Hevsh1 & Hevsh2 & Hshr);
        destruct (eval_Ecast_inv _ _ _ _ _ _ _ Hevsh1) as (vt6 & Hevt6 & Hca6);
        apply eval_Etempvar_inv in Hevt6; rewrite PTree.gss in Hevt6; inv Hevt6;
        unfold sem_cast in Hca6; cbn in Hca6; inv Hca6;
        apply eval_Econst_int_inv in Hevsh2; subst vsh2;
        unfold sem_binary_operation, sem_shr, sem_shift, sem_cast in Hshr;
        cbn in Hshr; destruct Archi.ptr64 eqn:Hptr; [discriminate Hptr |]; cbn in Hshr;
        replace (Int.ltu (Int.repr 4) Int.iwordsize) with true in Hshr by (vm_compute; reflexivity);
        cbn in Hshr; inv Hshr;
        unfold sem_binary_operation, sem_add in Hbin; cbn [typeof classify_add] in Hbin;
        unfold sem_add_ptr_int in Hbin; cbn [Archi.ptr64] in Hbin; inv Hbin
      end;
      cbn [typeof] in Hd; inv Hd;
      try (match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; discriminate Hm end);
      match goal with Hm : access_mode tfloat = By_value ?ch0, Hl : Mem.loadv _ _ _ = _ |- _ =>
        cbn in Hm; inv Hm; unfold Mem.loadv in Hl;
        rewrite Ptrofs.add_zero_l in Hl;
        replace (sizeof (genv_cenv ge) tfloat) with 4 in Hl by reflexivity;
        unfold Ptrofs.mul, Ptrofs.of_ints in Hl;
        fold sidx in Hl; rewrite Hsidx_signed in Hl;
        rewrite (Ptrofs.unsigned_repr 4) in Hl by (rewrite ptrofs_max_unsigned_exact; lia);
        rewrite (Ptrofs.unsigned_repr (Int.unsigned sidx)) in Hl by (rewrite ptrofs_max_unsigned_exact; lia);
        rewrite (Ptrofs.unsigned_repr (4 * Int.unsigned sidx)) in Hl by (rewrite ptrofs_max_unsigned_exact; lia);
        rewrite Hsin1 in Hl; inv Hl
      end
    end.
    assert (Hlem1 : (PTree.set mario._t'7 (Vsingle sinv) (PTree.set mario._t'6 (Vint yaw) le0)) ! mario._m
                    = Some (Vptr bm Ptrofs.zero))
      by (rewrite !PTree.gso by neq_disc; exact Hle0_m).
    destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hx2) as (v8 & Hev8 & Hx3).
    pose proof (eval_struct_field_load ge empty_env _ m1 mario._m bm mario._MarioState ms_members
                  mario_ce mario._forwardVel tfloat 84 Mfloat32 v8 Hce Hlem1 Hfo_fv eq_refl Hbd84 Hev8) as Hl8.
    rewrite Hmfv1 in Hl8. inv Hl8.
    assert (Hlem2 : (PTree.set mario._t'8 (Vsingle fv)
                       (PTree.set mario._t'7 (Vsingle sinv) (PTree.set mario._t'6 (Vint yaw) le0))) ! mario._m
                    = Some (Vptr bm Ptrofs.zero))
      by (rewrite PTree.gso by neq_disc; exact Hlem1).
    destruct (exec_Sassign_struct_field_inv _ _ _ _ mario._m bm mario._MarioState ms_members
                mario_ce mario._slideVelX tfloat 88 Mfloat32 _ _ _ _ _
                Hce Hlem2 Hfo_sx eq_refl Hbd88 Hx3) as (vr & vv & Hevr & Hcar & Hstx & _ & -> & ->).
    destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hevr) as (vm1 & vm2 & Hevm1 & Hevm2 & Hmul).
    apply eval_Etempvar_inv in Hevm1. rewrite PTree.gso in Hevm1 by neq_disc. rewrite PTree.gss in Hevm1. inv Hevm1.
    apply eval_Etempvar_inv in Hevm2. rewrite PTree.gss in Hevm2. inv Hevm2.
    unfold sem_binary_operation, sem_mul, sem_binarith, sem_cast in Hmul. cbn in Hmul. inv Hmul.
    unfold sem_cast in Hcar. cbn in Hcar. inv Hcar.
    split; [exact Hstx | split; [exact Hlem2 | reflexivity]]. }
  (* Step 2: execute slideVelX block *)
  inv H1.
  2:{ match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'6 _) _) _ _ _ _, Hn : ?o <> Out_normal |- _ =>
        destruct (Hblk_sx _ _ _ _ Hs) as (_ & _ & Ho); exact (False_rect _ (Hn Ho)) end. }
  match goal with
  | HsX : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'6 _) _) _ ?le1 ?m2 _,
    HsR : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset mario._t'3 _) _) _) _ _ _ _ |- _ =>
      destruct (Hblk_sx _ _ _ _ HsX) as (Hst_sx & Hle1_m & _);
      rename HsR into Hseq2
  end.
  assert (Hmfv2 : Mem.load Mfloat32 m2 bm 84 = Some (Vsingle fv))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_sx); [exact Hmfv1 | right; left; cbn; lia]).
  assert (Hmsx2 : Mem.load Mfloat32 m2 bm 88 = Some (Vsingle (Float32.mul sinv fv)))
    by (pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_sx) as Hs; cbn in Hs; exact Hs).
  assert (Hyaw2 : Mem.load Mint16signed m2 bm 46 = Some (Vint yaw))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_sx); [exact Hyaw1 | right; left; cbn; lia]).
  assert (Hcos2 : Mem.load Mfloat32 m2 b_sin (4096 + 4 * Int.unsigned sidx) = Some (Vsingle cosv))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_sx); [exact Hcos1 | left; auto]).
  (* Helper for slideVelZ block *)
  assert (Hblk_sz :
    forall t2 le2 m3 out2,
      exec_stmt function_entry2 ge empty_env le1 m2
        (Ssequence
           (Sset mario._t'3
              (Ederef
                 (Ebinop Oadd
                    (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._faceAngle (tarray tshort 3))
                    (Econst_int (Int.repr 1) tint) (tptr tshort)) tshort))
           (Ssequence
              (Sset mario._t'4
                 (Ederef
                    (Ebinop Oadd
                       (Ebinop Oadd (Evar mario._gSineTable (tarray tfloat 0))
                          (Econst_int (Int.repr 1024) tint) (tptr tfloat))
                       (Ebinop Oshr (Ecast (Etempvar mario._t'3 tshort) tushort)
                          (Econst_int (Int.repr 4) tint) tint) (tptr tfloat)) tfloat))
              (Ssequence
                 (Sset mario._t'5 (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._forwardVel tfloat))
                 (Sassign (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._slideVelZ tfloat)
                    (Ebinop Omul (Etempvar mario._t'4 tfloat) (Etempvar mario._t'5 tfloat) tfloat)))))
        t2 le2 m3 out2 ->
      Mem.store Mfloat32 m2 bm 92 (Vsingle (Float32.mul cosv fv)) = Some m3 /\
      le2 ! mario._m = Some (Vptr bm Ptrofs.zero) /\ out2 = Out_normal).
  { intros t2_ le2_ m3_ out2_ Hz.
    destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hz) as (v3 & Hev3 & Hz1).
    inv Hev3.
    match goal with Hlv : eval_lvalue _ _ _ _ _ ?loc ?ofs ?bf, Hd : deref_loc _ _ _ _ _ _ |- _ =>
      pose proof (eval_lvalue_marray_elem ge empty_env le1 m2 mario._m bm mario._MarioState ms_members
                    mario_ce mario._faceAngle tshort 3 noattr noattr 1 44 Mint16signed loc ofs bf
                    Hce Hle1_m Hfo_fa eq_refl (ltac:(lia)) (ltac:(lia))
                    (ltac:(rewrite ptrofs_max_unsigned_exact; cbn; lia)) Hlv) as (Hl1 & Ho1 & Hb1);
      rewrite Hl1, Hb1 in Hd; cbn [typeof] in Hd;
      inv Hd; try (match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; discriminate Hm end);
      match goal with Hm : access_mode tshort = By_value ?ch0, Hl : Mem.loadv _ _ _ = _ |- _ =>
        cbn in Hm; inv Hm; unfold Mem.loadv in Hl; rewrite Ho1 in Hl; cbn in Hl;
        rewrite Hyaw2 in Hl; inv Hl
      end
    end.
    destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hz1) as (v4 & Hev4 & Hz2).
    inv Hev4.
    match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) ?loc ?ofs ?bf, Hd : deref_loc _ _ _ _ _ _ |- _ =>
      inv Hlv;
      match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
        destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ He) as (vg1 & vi & Hevg1 & Hevi & Hbin);
        destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hevg1) as (vg0 & v1024 & Hevg0 & Hev1024 & Hbin0);
        apply (eval_Evar_global_array_inv ge _ m2 mario._gSineTable tfloat 0 noattr b_sin vg0 Hsym_sin) in Hevg0; subst vg0;
        apply eval_Econst_int_inv in Hev1024; subst v1024;
        unfold sem_binary_operation, sem_add in Hbin0; cbn [typeof classify_add] in Hbin0;
        unfold sem_add_ptr_int in Hbin0; cbn [Archi.ptr64] in Hbin0; inv Hbin0;
        destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hevi) as (vsh1 & vsh2 & Hevsh1 & Hevsh2 & Hshr);
        destruct (eval_Ecast_inv _ _ _ _ _ _ _ Hevsh1) as (vt3 & Hevt3 & Hca3);
        apply eval_Etempvar_inv in Hevt3; rewrite PTree.gss in Hevt3; inv Hevt3;
        unfold sem_cast in Hca3; cbn in Hca3; inv Hca3;
        apply eval_Econst_int_inv in Hevsh2; subst vsh2;
        unfold sem_binary_operation, sem_shr, sem_shift, sem_cast in Hshr;
        cbn in Hshr; destruct Archi.ptr64 eqn:Hptr; [discriminate Hptr |]; cbn in Hshr;
        replace (Int.ltu (Int.repr 4) Int.iwordsize) with true in Hshr by (vm_compute; reflexivity);
        cbn in Hshr; inv Hshr;
        unfold sem_binary_operation, sem_add in Hbin; cbn [typeof classify_add] in Hbin;
        unfold sem_add_ptr_int in Hbin; cbn [Archi.ptr64] in Hbin; inv Hbin
      end;
      cbn [typeof] in Hd; inv Hd;
      try (match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; discriminate Hm end);
      match goal with Hm : access_mode tfloat = By_value ?ch0, Hl : Mem.loadv _ _ _ = _ |- _ =>
        cbn in Hm; inv Hm; unfold Mem.loadv in Hl;
        rewrite Ptrofs.add_zero_l in Hl;
        replace (sizeof (genv_cenv ge) tfloat) with 4 in Hl by reflexivity;
        replace (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 1024))) with (Ptrofs.repr 4096) in Hl by (vm_compute; reflexivity);
        unfold Ptrofs.add, Ptrofs.mul, Ptrofs.of_ints in Hl;
        fold sidx in Hl; rewrite Hsidx_signed in Hl;
        rewrite (Ptrofs.unsigned_repr 4096) in Hl by (rewrite ptrofs_max_unsigned_exact; lia);
        rewrite (Ptrofs.unsigned_repr 4) in Hl by (rewrite ptrofs_max_unsigned_exact; lia);
        rewrite (Ptrofs.unsigned_repr (Int.unsigned sidx)) in Hl by (rewrite ptrofs_max_unsigned_exact; lia);
        rewrite (Ptrofs.unsigned_repr (4 * Int.unsigned sidx)) in Hl by (rewrite ptrofs_max_unsigned_exact; lia);
        rewrite (Ptrofs.unsigned_repr (4096 + 4 * Int.unsigned sidx)) in Hl by (rewrite ptrofs_max_unsigned_exact; lia);
        rewrite Hcos2 in Hl; inv Hl
      end
    end.
    assert (Hlem1 : (PTree.set mario._t'4 (Vsingle cosv) (PTree.set mario._t'3 (Vint yaw) le1)) ! mario._m
                    = Some (Vptr bm Ptrofs.zero))
      by (rewrite !PTree.gso by neq_disc; exact Hle1_m).
    destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hz2) as (v5 & Hev5 & Hz3).
    pose proof (eval_struct_field_load ge empty_env _ m2 mario._m bm mario._MarioState ms_members
                  mario_ce mario._forwardVel tfloat 84 Mfloat32 v5 Hce Hlem1 Hfo_fv eq_refl Hbd84 Hev5) as Hl5.
    rewrite Hmfv2 in Hl5. inv Hl5.
    assert (Hlem2 : (PTree.set mario._t'5 (Vsingle fv)
                       (PTree.set mario._t'4 (Vsingle cosv) (PTree.set mario._t'3 (Vint yaw) le1))) ! mario._m
                    = Some (Vptr bm Ptrofs.zero))
      by (rewrite PTree.gso by neq_disc; exact Hlem1).
    destruct (exec_Sassign_struct_field_inv _ _ _ _ mario._m bm mario._MarioState ms_members
                mario_ce mario._slideVelZ tfloat 92 Mfloat32 _ _ _ _ _
                Hce Hlem2 Hfo_sz eq_refl Hbd92 Hz3) as (vr & vv & Hevr & Hcar & Hstz & _ & -> & ->).
    destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hevr) as (vm1 & vm2 & Hevm1 & Hevm2 & Hmul).
    apply eval_Etempvar_inv in Hevm1. rewrite PTree.gso in Hevm1 by neq_disc. rewrite PTree.gss in Hevm1. inv Hevm1.
    apply eval_Etempvar_inv in Hevm2. rewrite PTree.gss in Hevm2. inv Hevm2.
    unfold sem_binary_operation, sem_mul, sem_binarith, sem_cast in Hmul. cbn in Hmul. inv Hmul.
    unfold sem_cast in Hcar. cbn in Hcar. inv Hcar.
    split; [exact Hstz | split; [exact Hlem2 | reflexivity]]. }
  (* Step 3: execute slideVelZ block *)
  inv Hseq2.
  2:{ match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'3 _) _) _ _ _ _, Hn : ?o <> Out_normal |- _ =>
        destruct (Hblk_sz _ _ _ _ Hs) as (_ & _ & Ho); exact (False_rect _ (Hn Ho)) end. }
  match goal with
  | HsZ : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'3 _) _) _ ?le2 ?m3 _,
    HsV : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset mario._t'2 _) _) _) _ _ _ _ |- _ =>
      destruct (Hblk_sz _ _ _ _ HsZ) as (Hst_sz & Hle2_m & _);
      rename HsV into Hseq3
  end.
  assert (Hmfv3 : Mem.load Mfloat32 m3 bm 84 = Some (Vsingle fv))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_sz); [exact Hmfv2 | right; left; cbn; lia]).
  assert (Hmsx3 : Mem.load Mfloat32 m3 bm 88 = Some (Vsingle (Float32.mul sinv fv)))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_sz); [exact Hmsx2 | right; left; cbn; lia]).
  assert (Hmsz3 : Mem.load Mfloat32 m3 bm 92 = Some (Vsingle (Float32.mul cosv fv)))
    by (pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_sz) as Hs; cbn in Hs; exact Hs).
  (* Step 4: m->vel[0] = m->slideVelX; m->vel[2] = m->slideVelZ *)
  assert (Hblk_v0 :
    forall le_in t3_ le3_ m4_ out3_,
      le_in ! mario._m = Some (Vptr bm Ptrofs.zero) ->
      exec_stmt function_entry2 ge empty_env le_in m3
        (Ssequence
           (Sset mario._t'2 (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._slideVelX tfloat))
           (Sassign
              (Ederef
                 (Ebinop Oadd
                    (Efield (Ederef (Etempvar mario._m tyMSp) tyMS) mario._vel (tarray tfloat 3))
                    (Econst_int (Int.repr 0) tint) (tptr tfloat)) tfloat)
              (Ecast (Etempvar mario._t'2 tfloat) tfloat)))
        t3_ le3_ m4_ out3_ ->
      Mem.store Mfloat32 m3 bm 72 (Vsingle (Float32.mul sinv fv)) = Some m4_ /\
      le3_ ! mario._m = Some (Vptr bm Ptrofs.zero) /\ out3_ = Out_normal).
  { intros le_in t3_ le3_ m4_ out3_ Hlein_m Hv0.
    destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hv0) as (vt2 & Hevt2 & Hass).
    pose proof (eval_struct_field_load ge empty_env _ m3 mario._m bm mario._MarioState ms_members
                  mario_ce mario._slideVelX tfloat 88 Mfloat32 vt2 Hce Hlein_m Hfo_sx eq_refl Hbd88 Hevt2) as Hl2.
    rewrite Hmsx3 in Hl2. inv Hl2.
    assert (Hlem3 : (PTree.set mario._t'2 (Vsingle (Float32.mul sinv fv)) le_in) ! mario._m = Some (Vptr bm Ptrofs.zero))
      by (rewrite PTree.gso by neq_disc; exact Hlein_m).
    inv Hass.
    match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => rename Hlv into Hlv0 end.
    match goal with He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => rename He into He0 end.
    match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => rename Hc into Hc0 end.
    match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Ha into Ha0 end.
    pose proof (eval_lvalue_marray_elem ge empty_env _ m3 mario._m bm mario._MarioState ms_members
                  mario_ce mario._vel tfloat 3 noattr noattr 0 72 Mfloat32 _ _ _
                  Hce Hlem3 Hfo_vel eq_refl (ltac:(lia)) (ltac:(lia))
                  (ltac:(rewrite ptrofs_max_unsigned_exact; cbn; lia)) Hlv0) as (Hl0 & Ho0 & Hb0).
    destruct (eval_Ecast_inv _ _ _ _ _ _ _ He0) as (vc & Hevc & Hcc).
    apply eval_Etempvar_inv in Hevc. rewrite PTree.gss in Hevc. inv Hevc.
    unfold sem_cast in Hcc. cbn in Hcc. inv Hcc.
    cbn [typeof] in Hc0, Ha0. unfold sem_cast in Hc0. cbn in Hc0. inv Hc0.
    inv Ha0;
      try (match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; discriminate Hm end).
    match goal with Hm : access_mode tfloat = By_value ?ch0, Hst : Mem.storev _ _ _ _ = _ |- _ =>
      cbn in Hm; inv Hm; unfold Mem.storev in Hst; try rewrite Ho0 in Hst; cbn in Hst;
      split; [exact Hst | split; [exact Hlem3 | reflexivity]]
    end. }
  inv Hseq3.
  2:{ match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'2 _) _) _ _ _ _, Hn : ?o <> Out_normal |- _ =>
        destruct (Hblk_v0 _ _ _ _ _ Hle2_m Hs) as (_ & _ & Ho); exact (False_rect _ (Hn Ho)) end. }
  match goal with
  | HsV0 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'2 _) _) _ ?le_v ?m4 _,
    HsV2 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'1 _) _) _ _ _ _ |- _ =>
      destruct (Hblk_v0 _ _ _ _ _ Hle2_m HsV0) as (Hst_v0 & Hle3_m & _);
      rename HsV2 into Hseq4
  end.
  assert (Hmfv4 : Mem.load Mfloat32 m4 bm 84 = Some (Vsingle fv))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_v0); [exact Hmfv3 | right; right; cbn; lia]).
  assert (Hmsx4 : Mem.load Mfloat32 m4 bm 88 = Some (Vsingle (Float32.mul sinv fv)))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_v0); [exact Hmsx3 | right; right; cbn; lia]).
  assert (Hmsz4 : Mem.load Mfloat32 m4 bm 92 = Some (Vsingle (Float32.mul cosv fv)))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_v0); [exact Hmsz3 | right; right; cbn; lia]).
  assert (Hmv04 : Mem.load Mfloat32 m4 bm 72 = Some (Vsingle (Float32.mul sinv fv)))
    by (pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_v0) as Hs; cbn in Hs; exact Hs).
  (* Step 5: m->vel[2] = m->slideVelZ *)
  destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hseq4) as (vt1 & Hevt1 & Hass2).
  pose proof (eval_struct_field_load ge empty_env _ m4 mario._m bm mario._MarioState ms_members
                mario_ce mario._slideVelZ tfloat 92 Mfloat32 vt1 Hce Hle3_m Hfo_sz eq_refl Hbd92 Hevt1) as Hl1.
  rewrite Hmsz4 in Hl1. inv Hl1.
  assert (Hlem4 : (PTree.set mario._t'1 (Vsingle (Float32.mul cosv fv)) le4) ! mario._m = Some (Vptr bm Ptrofs.zero))
    by (rewrite PTree.gso by neq_disc; exact Hle3_m).
  inv Hass2.
  match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => rename Hlv into Hlv2 end.
  match goal with He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => rename He into He2 end.
  match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => rename Hc into Hc2 end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Ha into Ha2 end.
  pose proof (eval_lvalue_marray_elem ge empty_env _ m4 mario._m bm mario._MarioState ms_members
                mario_ce mario._vel tfloat 3 noattr noattr 2 72 Mfloat32 _ _ _
                Hce Hlem4 Hfo_vel eq_refl (ltac:(lia)) (ltac:(lia))
                (ltac:(rewrite ptrofs_max_unsigned_exact; cbn; lia)) Hlv2) as (Hl2 & Ho2 & Hb2).
  destruct (eval_Ecast_inv _ _ _ _ _ _ _ He2) as (vc & Hevc & Hcc).
  apply eval_Etempvar_inv in Hevc. rewrite PTree.gss in Hevc. inv Hevc.
  unfold sem_cast in Hcc. cbn in Hcc. inv Hcc.
  cbn [typeof] in Hc2, Ha2. unfold sem_cast in Hc2. cbn in Hc2. inv Hc2.
  inv Ha2;
    try (match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; discriminate Hm end).
  match goal with Hm : access_mode tfloat = By_value ?ch0, Hst : Mem.storev _ _ _ _ = _ |- _ =>
    cbn in Hm; inv Hm; unfold Mem.storev in Hst; try rewrite Ho2 in Hst; cbn in Hst;
    rename Hst into Hst_v2
  end.
  repeat split.
  - rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_v2); [exact Hmfv4 | right; right; cbn; lia].
  - rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_v2); [exact Hmsx4 | right; right; cbn; lia].
  - rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_v2); [exact Hmsz4 | right; right; cbn; lia].
  - rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_v2); [exact Hmv04 | right; left; cbn; lia].
  - pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_v2) as Hs. cbn in Hs. exact Hs.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Operational Object-Pool & Allocation Zeroing                         *)
(*    (object_list_processor.v, spawn_object.v, area.v)                    *)
(* ----------------------------------------------------------------------- *)

(* ---- 3.1 object_list_processor.f_clear_objects: 4 global resets ---- *)
Definition stmt_clear_objects_globals : statement :=
  Ssequence
    (Sassign (Evar object_list_processor._gTHIWaterDrained tshort) (Econst_int (Int.repr 0) tint))
    (Ssequence
       (Sassign (Evar object_list_processor._gTimeStopState tuint) (Econst_int (Int.repr 0) tint))
       (Ssequence
          (Sassign (Evar object_list_processor._gMarioObject (tptr (Tstruct object_list_processor._Object noattr)))
             (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
          (Sassign (Evar object_list_processor._gMarioCurrentRoom tshort) (Econst_int (Int.repr 0) tint)))).

Lemma clear_objects_starts_with_globals :
  exists rest,
    fn_body object_list_processor.f_clear_objects =
    Ssequence
      (Sassign (Evar object_list_processor._gTHIWaterDrained tshort) (Econst_int (Int.repr 0) tint))
      (Ssequence
         (Sassign (Evar object_list_processor._gTimeStopState tuint) (Econst_int (Int.repr 0) tint))
         (Ssequence
            (Sassign (Evar object_list_processor._gMarioObject (tptr (Tstruct object_list_processor._Object noattr)))
               (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
            (Ssequence
               (Sassign (Evar object_list_processor._gMarioCurrentRoom tshort) (Econst_int (Int.repr 0) tint))
               rest))).
Proof.
  unfold object_list_processor.f_clear_objects, fn_body. eexists. reflexivity.
Qed.

Theorem op_clear_objects_globals_reset :
  forall (ge : Clight.genv) le m b_thi b_ts b_mo b_rm t le' m' out,
    Genv.find_symbol ge object_list_processor._gTHIWaterDrained = Some b_thi ->
    Genv.find_symbol ge object_list_processor._gTimeStopState = Some b_ts ->
    Genv.find_symbol ge object_list_processor._gMarioObject = Some b_mo ->
    Genv.find_symbol ge object_list_processor._gMarioCurrentRoom = Some b_rm ->
    b_thi <> b_ts -> b_thi <> b_mo -> b_thi <> b_rm ->
    b_ts <> b_mo -> b_ts <> b_rm -> b_mo <> b_rm ->
    exec_stmt function_entry2 ge empty_env le m stmt_clear_objects_globals t le' m' out ->
    Mem.load Mint16signed m' b_thi 0 = Some (Vint Int.zero) /\
    Mem.load Mint32       m' b_ts  0 = Some (Vint Int.zero) /\
    Mem.load Mptr         m' b_mo  0 = Some Vnullptr /\
    Mem.load Mint16signed m' b_rm  0 = Some (Vint Int.zero) /\
    out = Out_normal.
Proof.
  intros ge le m b_thi b_ts b_mo b_rm t le' m' out
         Hs_thi Hs_ts Hs_mo Hs_rm H12 H13 H14 H23 H24 H34 Hexec.
  assert (Ham_p : access_mode (tptr (Tstruct object_list_processor._Object noattr)) = By_value Mptr) by reflexivity.
  unfold stmt_clear_objects_globals in Hexec.
  inv Hexec.
  2:{ match goal with H1 : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _, Hn : ?o <> Out_normal |- _ =>
        destruct (exec_Sassign_Evar_global_inv _ _ _ _ tshort Mint16signed b_thi _ _ _ _ _ Hs_thi eq_refl H1)
          as (_ & _ & _ & _ & _ & _ & _ & Ho); exact (False_rect _ (Hn Ho)) end. }
  match goal with H1 : exec_stmt _ _ _ _ _ (Sassign (Evar object_list_processor._gTHIWaterDrained _) _) _ _ _ _,
                  H2 : exec_stmt _ _ _ _ _ (Ssequence (Sassign (Evar object_list_processor._gTimeStopState _) _) _) _ _ _ _ |- _ =>
    destruct (exec_Sassign_Evar_global_inv _ _ _ _ tshort Mint16signed b_thi _ _ _ _ _ Hs_thi eq_refl H1)
      as (vr1 & v1 & Hev1 & Hca1 & Hst1 & _ & -> & _);
    apply eval_Econst_int_inv in Hev1; subst vr1;
    cbn [typeof] in Hca1; apply eval_cast_int_to_short in Hca1; subst v1;
    rename H2 into Hseq2
  end.
  inv Hseq2.
  2:{ match goal with H1 : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _, Hn : ?o <> Out_normal |- _ =>
        destruct (exec_Sassign_Evar_global_inv _ _ _ _ tuint Mint32 b_ts _ _ _ _ _ Hs_ts eq_refl H1)
          as (_ & _ & _ & _ & _ & _ & _ & Ho); exact (False_rect _ (Hn Ho)) end. }
  match goal with H1 : exec_stmt _ _ _ _ _ (Sassign (Evar object_list_processor._gTimeStopState _) _) _ _ _ _,
                  H2 : exec_stmt _ _ _ _ _ (Ssequence (Sassign (Evar object_list_processor._gMarioObject _) _) _) _ _ _ _ |- _ =>
    destruct (exec_Sassign_Evar_global_inv _ _ _ _ tuint Mint32 b_ts _ _ _ _ _ Hs_ts eq_refl H1)
      as (vr2 & v2 & Hev2 & Hca2 & Hst2 & _ & -> & _);
    apply eval_Econst_int_inv in Hev2; subst vr2;
    cbn [typeof] in Hca2; apply eval_cast_int_to_uint in Hca2; subst v2;
    rename H2 into Hseq3
  end.
  inv Hseq3.
  2:{ match goal with H1 : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _, Hn : ?o <> Out_normal |- _ =>
        destruct (exec_Sassign_Evar_global_inv _ _ _ _ _ Mptr b_mo _ _ _ _ _ Hs_mo Ham_p H1)
          as (_ & _ & _ & _ & _ & _ & _ & Ho); exact (False_rect _ (Hn Ho)) end. }
  match goal with H1 : exec_stmt _ _ _ _ _ (Sassign (Evar object_list_processor._gMarioObject _) _) _ _ _ _,
                  H2 : exec_stmt _ _ _ _ _ (Sassign (Evar object_list_processor._gMarioCurrentRoom _) _) _ _ _ _ |- _ =>
    destruct (exec_Sassign_Evar_global_inv _ _ _ _ _ Mptr b_mo _ _ _ _ _ Hs_mo Ham_p H1)
      as (vr3 & v3 & Hev3 & Hca3 & Hst3 & _ & -> & _);
    destruct (eval_Ecast_inv _ _ _ _ _ _ _ Hev3) as (vc & Hevc & Hcc);
    apply eval_Econst_int_inv in Hevc; subst vc;
    unfold sem_cast in Hcc; cbn in Hcc; rewrite ptr64_is_false in Hcc; inv Hcc;
    cbn [typeof] in Hca3; unfold sem_cast in Hca3; cbn in Hca3; rewrite ptr64_is_false in Hca3; inv Hca3;
    destruct (exec_Sassign_Evar_global_inv _ _ _ _ tshort Mint16signed b_rm _ _ _ _ _ Hs_rm eq_refl H2)
      as (vr4 & v4 & Hev4 & Hca4 & Hst4 & _ & -> & ->);
    apply eval_Econst_int_inv in Hev4; subst vr4;
    cbn [typeof] in Hca4; apply eval_cast_int_to_short in Hca4; subst v4
  end.
  assert (Hse0 : Int.sign_ext 16 (Int.repr 0) = Int.zero) by (vm_compute; reflexivity).
  repeat split.
  - rewrite (Mem.load_store_other _ _ _ _ _ _ Hst4) by (left; exact H14).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst3) by (left; exact H13).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst2) by (left; exact H12).
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst1) as Hs.
    cbn [Val.load_result] in Hs. rewrite Hse0 in Hs.
    replace (Int.sign_ext 16 Int.zero) with Int.zero in Hs by (vm_compute; reflexivity). exact Hs.
  - rewrite (Mem.load_store_other _ _ _ _ _ _ Hst4) by (left; exact H24).
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst3) by (left; exact H23).
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst2) as Hs. cbn in Hs. exact Hs.
  - rewrite (Mem.load_store_other _ _ _ _ _ _ Hst4) by (left; exact H34).
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst3) as Hs.
    unfold Mptr, Vnullptr in *. rewrite ptr64_is_false in *. cbn in Hs. exact Hs.
  - pose proof (Mem.load_store_same _ _ _ _ _ _ Hst4) as Hs.
    cbn [Val.load_result] in Hs. rewrite Hse0 in Hs.
    replace (Int.sign_ext 16 Int.zero) with Int.zero in Hs by (vm_compute; reflexivity). exact Hs.
Qed.

(* ---- 3.2 spawn_object.f_allocate_object: Inductive ClightBigstep
        loop-invariant proof that ALL 80 words obj->rawData.asS32[0..79]
        are operationally zeroed on every object allocation! ---- *)
Definition stmt_rawdata_loop_body : statement :=
  Sloop
    (Ssequence
       (Sifthenelse (Ebinop Olt (Etempvar spawn_object._i tint) (Econst_int (Int.repr 80) tint) tint)
          Sskip Sbreak)
       (Sassign
          (Ederef
             (Ebinop Oadd
                (Efield
                   (Efield
                      (Ederef (Etempvar spawn_object._obj tyObjp) tyObj)
                      spawn_object._rawData tyRawU)
                   spawn_object._asS32 (tarray tint 80))
                (Etempvar spawn_object._i tint) (tptr tint)) tint)
          (Econst_int (Int.repr 0) tint)))
    (Sset spawn_object._i
       (Ebinop Oadd (Etempvar spawn_object._i tint) (Econst_int (Int.repr 1) tint) tint)).

Definition stmt_rawdata_zero_init_and_loop : statement :=
  Ssequence
    (Sset spawn_object._i (Econst_int (Int.repr 0) tint))
    stmt_rawdata_loop_body.

Lemma allocate_object_contains_rawdata_zero_loop :
  sub_stmt stmt_rawdata_zero_init_and_loop (fn_body spawn_object.f_allocate_object).
Proof.
  unfold spawn_object.f_allocate_object, fn_body, stmt_rawdata_zero_init_and_loop,
         stmt_rawdata_loop_body, tyObjp, tyObj, tyRawU.
  do 7 apply sub_seq_r. apply sub_seq_l. apply sub_refl.
Qed.

Lemma sem_binop_Olt_int_int :
  forall ce a b m v,
    sem_binary_operation ce Olt (Vint a) tint (Vint b) tint m = Some v ->
    v = Val.of_bool (Int.lt a b).
Proof.
  intros ce a b m v H.
  unfold sem_binary_operation, sem_cmp, sem_binarith, sem_cast in H.
  cbn in H. destruct Archi.ptr64; cbn in H; inv H; reflexivity.
Qed.

Lemma sem_binop_Oadd_int_int :
  forall ce a b m v,
    sem_binary_operation ce Oadd (Vint a) tint (Vint b) tint m = Some v ->
    v = Vint (Int.add a b).
Proof.
  intros ce a b m v H.
  unfold sem_binary_operation, sem_add, sem_binarith, sem_cast in H.
  cbn in H. destruct Archi.ptr64; cbn in H; inv H; reflexivity.
Qed.

Lemma eval_lvalue_obj_rawdata_asS32 :
  forall ge e le m b_obj idx loc ofs bf,
    cenv_has_spawn_obj ge ->
    le ! spawn_object._obj = Some (Vptr b_obj Ptrofs.zero) ->
    le ! spawn_object._i = Some (Vint (Int.repr idx)) ->
    0 <= idx < 80 ->
    eval_lvalue ge e le m
      (Ederef
         (Ebinop Oadd
            (Efield
               (Efield
                  (Ederef (Etempvar spawn_object._obj tyObjp) tyObj)
                  spawn_object._rawData tyRawU)
               spawn_object._asS32 (tarray tint 80))
            (Etempvar spawn_object._i tint) (tptr tint)) tint)
      loc ofs bf ->
    loc = b_obj /\ Ptrofs.unsigned ofs = 136 + 4 * idx /\ bf = Full.
Proof.
  intros ge e le m b_obj idx loc ofs bf [HceObj (cu & Hcu & Hcumem)] Hobj Hi Hidx Hlv.
  destruct obj_offsets_exact as [Hfo_raw _].
  assert (Hbd136 : 0 <= 136 <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
  inv Hlv.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ He) as (va & vb & Heva & Hevb & Hbin)
  end.
  apply eval_Etempvar_inv in Hevb. rewrite Hi in Hevb. inv Hevb.
  inv Heva.
  match goal with Hlv_u : eval_lvalue _ _ _ _ (Efield (Efield _ _ _) _ _) _ _ _ |- _ => rename Hlv_u into Hlv_u0 end.
  match goal with Hd_u : deref_loc _ _ _ _ _ _ |- _ => rename Hd_u into Hd_u0 end.
  inv Hlv_u0; [cbn [typeof] in *; unfold tyRawU in *; congruence |].
  match goal with He_r : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv He_r end.
  match goal with Hlv_r : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => rename Hlv_r into Hlv_r0 end.
  match goal with Hd_r : deref_loc _ _ _ _ _ _ |- _ =>
    match Hd_r with Hd_u0 => fail 1 | _ => rename Hd_r into Hd_r0 end end.
  pose proof (eval_lvalue_struct_field ge e le m spawn_object._obj b_obj
                spawn_object._Object obj_members spawn_ce spawn_object._rawData tyRawU
                136 _ _ _ HceObj Hobj Hfo_raw Hbd136 Hlv_r0) as (Hl0 & Ho0 & Hb0).
  rewrite Hl0, Hb0 in Hd_r0.
  cbn [typeof] in Hd_r0. unfold tyRawU in Hd_r0.
  inv Hd_r0;
    try (match goal with Hm : access_mode _ = _ |- _ => cbn [access_mode] in Hm; discriminate Hm end);
    try (match goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end).
  match goal with Htu : typeof _ = Tunion _ _ |- _ => cbn [typeof] in Htu; unfold tyRawU in Htu; inv Htu end.
  assert (co = cu) by congruence. subst co.
  try rewrite Hcumem in *.
  match goal with Huf : union_field_offset _ _ _ = OK _ |- _ =>
    rewrite rawu_asS32_offset in Huf; inv Huf
  end.
  cbn [typeof] in Hd_u0.
  inv Hd_u0; try (match goal with Hm : access_mode _ = _ |- _ => cbn [access_mode] in Hm; discriminate Hm end).
  unfold sem_binary_operation, sem_add in Hbin. cbn [typeof classify_add] in Hbin.
  unfold sem_add_ptr_int in Hbin. cbn [Archi.ptr64] in Hbin. inv Hbin.
  replace (sizeof (genv_cenv ge) tint) with 4 by reflexivity.
  match goal with Ho : Ptrofs.unsigned ?o = 136 |- _ =>
    replace o with (Ptrofs.repr 136) by (rewrite <- (Ptrofs.repr_unsigned o), Ho; reflexivity)
  end.
  replace (Ptrofs.add (Ptrofs.repr 136) (Ptrofs.repr 0)) with (Ptrofs.repr 136) by (change (Ptrofs.repr 0) with Ptrofs.zero; rewrite Ptrofs.add_zero; reflexivity).
  unfold Ptrofs.of_ints.
  rewrite Int.signed_repr by (destruct int_bounds_exact as [Hmn Hmx]; rewrite Hmn, Hmx; lia).
  unfold Ptrofs.add, Ptrofs.mul.
  rewrite (Ptrofs.unsigned_repr 136) by (rewrite ptrofs_max_unsigned_exact; lia).
  rewrite (Ptrofs.unsigned_repr 4) by (rewrite ptrofs_max_unsigned_exact; lia).
  rewrite (Ptrofs.unsigned_repr idx) by (rewrite ptrofs_max_unsigned_exact; lia).
  rewrite (Ptrofs.unsigned_repr (4 * idx)) by (rewrite ptrofs_max_unsigned_exact; lia).
  rewrite (Ptrofs.unsigned_repr (136 + 4 * idx)) by (rewrite ptrofs_max_unsigned_exact; lia).
  auto.
Qed.

Lemma rawdata_loop_invariant :
  forall ge e le m s t le' m' out,
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    s = stmt_rawdata_loop_body ->
    forall b_obj i0,
      cenv_has_spawn_obj ge ->
      le ! spawn_object._obj = Some (Vptr b_obj Ptrofs.zero) ->
      le ! spawn_object._i = Some (Vint (Int.repr i0)) ->
      0 <= i0 <= 80 ->
      (forall k, 0 <= k < i0 -> Mem.load Mint32 m b_obj (136 + 4 * k) = Some (Vint Int.zero)) ->
      (forall k, 0 <= k < 80 -> Mem.load Mint32 m' b_obj (136 + 4 * k) = Some (Vint Int.zero)) /\
      Mem.unchanged_on (fun b o => b <> b_obj \/ ~ (136 <= o < 456)) m m' /\
      out = Out_normal.
Proof.
  intros ge e le m s t le' m' out Hexec.
  induction Hexec; intros Heq b_obj i0 Hce Hobj Hi Hi0 Hinv; try discriminate Heq.
  - (* exec_Sloop_stop1: s1 exits with Out_break (when i0 = 80) *)
    inv Heq.
    (* Evaluate the guard (i < 80) *)
    assert (Hguard : i0 = 80 /\ m' = m /\ out = Out_normal).
    { inv Hexec.
      - match goal with
        | Hs1 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _,
          Hs2 : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
            inv Hs2; exfalso;
            match goal with Ho : out_break_or_return Out_normal _ |- _ => inv Ho end
        end.
      - match goal with Hs1 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => rename Hs1 into Hs1_ end.
        destruct (exec_Sifthenelse_inv _ _ _ _ _ _ _ _ _ _ _ Hs1_) as (vc & b & Hevc & Hbv & Hbr).
        destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hevc) as (va & vb & Heva & Hevb & Hbin).
        apply eval_Etempvar_inv in Heva. rewrite Hi in Heva. inv Heva.
        apply eval_Econst_int_inv in Hevb. subst vb.
        cbn [typeof] in Hbin. apply sem_binop_Olt_int_int in Hbin. subst vc.
        unfold Int.lt in Hbv.
        rewrite (Int.signed_repr i0) in Hbv by (destruct int_bounds_exact as [Hmn Hmx]; rewrite Hmn, Hmx; lia).
        replace (Int.signed (Int.repr 80)) with 80 in Hbv by (vm_compute; reflexivity).
        destruct (zlt i0 80) eqn:Hlt; cbn in Hbv.
        + rewrite Int.eq_false in Hbv by neq_disc. inv Hbv. inv Hbr. contradiction.
        + rewrite Int.eq_true in Hbv. inv Hbv. inv Hbr.
          match goal with Ho : out_break_or_return Out_break _ |- _ => inv Ho end.
          split; [lia | split; reflexivity]. }
    destruct Hguard as (-> & -> & ->).
    split; [exact Hinv | split; [apply Mem.unchanged_on_refl | reflexivity]].
  - (* exec_Sloop_stop2: s2 (i = i + 1) exits abnormally — impossible for Sset *)
    inv Heq.
    destruct (exec_Sset_inv _ _ _ _ _ _ _ _ _ _ Hexec2) as (_ & _ & _ & _ & _ & Ho).
    subst. match goal with Hbr : out_break_or_return Out_normal _ |- _ => inv Hbr end.
  - (* exec_Sloop_loop: one iteration i0 < 80 -> store 0 at 136 + 4*i0 -> recurse with i0 + 1 *)
    inv Heq.
    (* Invert s1: guard passes (i0 < 80), then Sassign stores 0 at rawData.asS32[i0] *)
    assert (Hiter : i0 < 80 /\ Mem.store Mint32 m b_obj (136 + 4 * i0) (Vint Int.zero) = Some m1 /\ le1 = le).
    { inv Hexec1.
      2:{ match goal with Hs1 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => rename Hs1 into Hs1_ end.
          destruct (exec_Sifthenelse_inv _ _ _ _ _ _ _ _ _ _ _ Hs1_) as (_ & b & _ & _ & Hbr).
          destruct b; inv Hbr; [contradiction | match goal with Hn : out_normal_or_continue Out_break |- _ => inv Hn end]. }
      match goal with Hs1 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => rename Hs1 into Hs1_ end.
      match goal with Hs2 : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => rename Hs2 into Hs2_ end.
      destruct (exec_Sifthenelse_inv _ _ _ _ _ _ _ _ _ _ _ Hs1_) as (vc & b & Hevc & Hbv & Hbr).
      destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hevc) as (va & vb & Heva & Hevb & Hbin).
      apply eval_Etempvar_inv in Heva. rewrite Hi in Heva. inv Heva.
      apply eval_Econst_int_inv in Hevb. subst vb.
      cbn [typeof] in Hbin. apply sem_binop_Olt_int_int in Hbin. subst vc.
      unfold Int.lt in Hbv.
      rewrite (Int.signed_repr i0) in Hbv by (destruct int_bounds_exact as [Hmn Hmx]; rewrite Hmn, Hmx; lia).
      replace (Int.signed (Int.repr 80)) with 80 in Hbv by (vm_compute; reflexivity).
      destruct (zlt i0 80) eqn:Hlt; cbn in Hbv;
        [| rewrite Int.eq_true in Hbv; inv Hbv; inv Hbr; contradiction ].
      rewrite Int.eq_false in Hbv by neq_disc. inv Hbv. inv Hbr.
      inv Hs2_.
      match goal with Hlv : eval_lvalue _ _ _ _ _ _ _ _ |- _ => rename Hlv into Hlv_ end.
      match goal with He0 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => rename He0 into He0_ end.
      match goal with Hca : sem_cast _ _ _ _ = Some _ |- _ => rename Hca into Hca_ end.
      match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ => rename Hal into Hal_ end.
      pose proof (eval_lvalue_obj_rawdata_asS32 ge e le1 _ b_obj i0 _ _ _
                    Hce Hobj Hi (conj (proj1 Hi0) l) Hlv_) as (Hl & Ho & Hb).
      apply eval_Econst_int_inv in He0_. subst.
      cbn [typeof] in Hca_, Hal_. unfold sem_cast in Hca_. cbn in Hca_.
      destruct Archi.ptr64 eqn:Hptr; [discriminate Hptr |]; cbn in Hca_; inv Hca_.
      inv Hal_;
        try (match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; discriminate Hm end).
      match goal with Hm : access_mode tint = By_value ?ch0, Hst : Mem.storev _ _ _ _ = _ |- _ =>
        cbn in Hm; inv Hm; unfold Mem.storev in Hst; try rewrite Ho in Hst;
        split; [exact l | split; [exact Hst | reflexivity]]
      end. }
    destruct Hiter as (Hlt80 & Hst_i & ->).
    (* Invert s2: i = i + 1 *)
    destruct (exec_Sset_inv _ _ _ _ _ _ _ _ _ _ Hexec2) as (vnext & Hevnext & _ & -> & -> & _).
    destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hevnext) as (va & vb & Heva & Hevb & Hbin).
    apply eval_Etempvar_inv in Heva. rewrite Hi in Heva. inv Heva.
    apply eval_Econst_int_inv in Hevb. subst vb.
    cbn [typeof] in Hbin. apply sem_binop_Oadd_int_int in Hbin. subst vnext.
    replace (Int.add (Int.repr i0) (Int.repr 1)) with (Int.repr (i0 + 1)) in * by (rewrite Int.add_signed; rewrite !Int.signed_repr by (destruct int_bounds_exact as [Hmn Hmx]; rewrite Hmn, Hmx; lia); reflexivity).
    assert (Hobj' : (PTree.set spawn_object._i (Vint (Int.repr (i0 + 1))) le) ! spawn_object._obj = Some (Vptr b_obj Ptrofs.zero))
      by (rewrite PTree.gso by neq_disc; exact Hobj).
    assert (Hi' : (PTree.set spawn_object._i (Vint (Int.repr (i0 + 1))) le) ! spawn_object._i = Some (Vint (Int.repr (i0 + 1))))
      by (rewrite PTree.gss; reflexivity).
    assert (Hinv' : forall k, 0 <= k < i0 + 1 -> Mem.load Mint32 m1 b_obj (136 + 4 * k) = Some (Vint Int.zero)).
    { intros k Hk. destruct (Z.eq_dec k i0) as [-> | Hk_ne].
      - pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_i) as Hs. cbn in Hs. exact Hs.
      - rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_i); [apply Hinv; lia | right; left; cbn [size_chunk]; lia]. }
    destruct (IHHexec3 eq_refl b_obj (i0 + 1) Hce Hobj' Hi' (ltac:(lia)) Hinv') as (Hall & Hu_rest & ->).
    split; [exact Hall | split; [| reflexivity]].
    eapply Mem.unchanged_on_trans; [| exact Hu_rest].
    eapply Mem.store_unchanged_on; [exact Hst_i |].
    intros o Ho Hp; cbn beta in Hp; destruct Hp as [Hne | Hnot]; [exact (Hne eq_refl) | apply Hnot; cbn [size_chunk] in Ho; lia].
Qed.

Theorem op_allocate_object_rawdata_zero_loop :
  forall ge e le m b_obj t le' m' out,
    cenv_has_spawn_obj ge ->
    le ! spawn_object._obj = Some (Vptr b_obj Ptrofs.zero) ->
    exec_stmt function_entry2 ge e le m stmt_rawdata_zero_init_and_loop t le' m' out ->
    (forall k, 0 <= k < 80 -> Mem.load Mint32 m' b_obj (136 + 4 * k) = Some (Vint Int.zero)) /\
    Mem.unchanged_on (fun b o => b <> b_obj \/ ~ (136 <= o < 456)) m m' /\
    out = Out_normal.
Proof.
  intros ge e le m b_obj t le' m' out Hce Hobj Hexec.
  unfold stmt_rawdata_zero_init_and_loop in Hexec.
  destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hexec) as (v0 & Hev0 & Hloop).
  apply eval_Econst_int_inv in Hev0. subst v0.
  eapply (rawdata_loop_invariant _ _ _ _ _ _ _ _ _ Hloop eq_refl b_obj 0 Hce).
  - rewrite PTree.gso by neq_disc; exact Hobj.
  - rewrite PTree.gss; reflexivity.
  - lia.
  - intros k Hk; lia.
Qed.

(* ---- 3.3 Call-chain verification of level load (level_update & area) ---- *)
Theorem level_load_call_chain_pins :
  stmt_calls_ident level_update._init_mario (fn_body level_update.f_init_level) = true /\
  stmt_calls_ident level_update._load_mario_area (fn_body level_update.f_init_level) = true /\
  stmt_calls_ident level_update._set_mario_initial_cap_powerup (fn_body level_update.f_set_mario_initial_action) = true /\
  stmt_calls_ident mario._mario_set_forward_vel (fn_body mario.f_set_mario_action_cutscene) = true /\
  stmt_calls_ident area._load_area (fn_body area.f_load_mario_area) = true /\
  stmt_calls_ident area._spawn_objects_from_info (fn_body area.f_load_area) = true /\
  stmt_calls_ident object_list_processor._clear_object_lists (fn_body object_list_processor.f_clear_objects) = true /\
  stmt_calls_ident object_list_processor._init_free_object_list (fn_body object_list_processor.f_clear_objects) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Operational Proofs for VERSION_JP gMarioPlatform Quirk               *)
(*    (platform_displacement.v)                                            *)
(* ----------------------------------------------------------------------- *)

(* ---- 4.1 platform_displacement.f_apply_mario_platform_displacement:
        When gMarioPlatform == NULL, FULL eval_funcall is a NO-OP (m' = m)! ---- *)
Theorem op_apply_mario_platform_displacement_null_noop :
  forall (ge : Clight.genv) b_plat m t m' vres,
    Genv.find_symbol ge platform_displacement._gMarioPlatform = Some b_plat ->
    Mem.load Mptr m b_plat 0 = Some Vnullptr ->
    eval_funcall function_entry2 ge m
      (Internal platform_displacement.f_apply_mario_platform_displacement)
      nil t m' vres ->
    m' = m /\ t = E0.
Proof.
  intros ge b_plat m t m' vres Hsym Hnull Hevf.
  assert (Ham_p : access_mode tyObjPp = By_value Mptr) by reflexivity.
  inv Hevf.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [platform_displacement.f_apply_mario_platform_displacement fn_vars fn_params fn_temps] in *.
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end.
  match goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in Hbt; inv Hbt end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ empty_env) = Some m' |- _ =>
    replace (blocks_of_env ge empty_env) with (@nil (block * Z * Z)) in Hfr by reflexivity;
    cbn in Hfr; inv Hfr
  end.
  match goal with Hexec : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    cbn [platform_displacement.f_apply_mario_platform_displacement fn_body] in Hexec;
    rename Hexec into H0
  end.
  destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ H0) as (vplat & Hevp & H1).
  pose proof (eval_Evar_global_val_inv ge _ _ platform_displacement._gMarioPlatform tyObjPp Mptr
                b_plat vplat Hsym Ham_p Hevp) as Hlp.
  rewrite Hnull in Hlp. inv Hlp.
  match goal with H : exec_stmt _ _ _ ?le _ _ _ _ _ _ |- _ =>
    match H with H1 => set (le1 := le) in * end end.
  assert (Hle1_p : le1 ! platform_displacement._platform = Some Vnullptr) by (unfold le1; rewrite PTree.gss; reflexivity).
  (* The guard computes _t'2 = 0 regardless of _t'1 because platform == NULL *)
  assert (Hguard :
    forall m_init t1 le2 m2 out1,
      exec_stmt function_entry2 ge empty_env le1 m_init
        (Ssequence
           (Ssequence
              (Sset platform_displacement._t'3 (Evar platform_displacement._gTimeStopState tuint))
              (Sifthenelse
                 (Eunop Onotbool
                    (Ebinop Oand (Etempvar platform_displacement._t'3 tuint)
                       (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 6) tint) tint) tuint)
                    tint)
                 (Ssequence
                    (Sset platform_displacement._t'4 (Evar platform_displacement._gMarioObject tyObjPp))
                    (Sset platform_displacement._t'1
                       (Ecast
                          (Ebinop One (Etempvar platform_displacement._t'4 tyObjPp)
                             (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint) tbool)))
                 (Sset platform_displacement._t'1 (Econst_int (Int.repr 0) tint))))
           (Sifthenelse (Etempvar platform_displacement._t'1 tint)
              (Sset platform_displacement._t'2
                 (Ecast
                    (Ebinop One (Etempvar platform_displacement._platform tyObjPp)
                       (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint) tbool))
              (Sset platform_displacement._t'2 (Econst_int (Int.repr 0) tint))))
        t1 le2 m2 out1 ->
      le2 ! platform_displacement._t'2 = Some (Vint Int.zero) /\
      t1 = E0 /\ m2 = m_init /\ out1 = Out_normal).
  { intros m_init t1_ le2_ m2_ out1_ Hg.
    assert (Ht1_step :
      forall t0 le0 m0 out0,
        exec_stmt function_entry2 ge empty_env le1 m_init
          (Ssequence
             (Sset platform_displacement._t'3 (Evar platform_displacement._gTimeStopState tuint))
             (Sifthenelse
                (Eunop Onotbool
                   (Ebinop Oand (Etempvar platform_displacement._t'3 tuint)
                      (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 6) tint) tint) tuint)
                   tint)
                (Ssequence
                   (Sset platform_displacement._t'4 (Evar platform_displacement._gMarioObject tyObjPp))
                   (Sset platform_displacement._t'1
                      (Ecast
                         (Ebinop One (Etempvar platform_displacement._t'4 tyObjPp)
                            (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint) tbool)))
                (Sset platform_displacement._t'1 (Econst_int (Int.repr 0) tint))))
          t0 le0 m0 out0 ->
        le0 ! platform_displacement._platform = Some Vnullptr /\ t0 = E0 /\ m0 = m_init /\ out0 = Out_normal).
    { intros t0 le0 m0 out0 Hs.
      destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hs) as (v3 & _ & Hs1).
      destruct (exec_Sifthenelse_inv _ _ _ _ _ _ _ _ _ _ _ Hs1) as (vc & b & _ & _ & Hbr).
      destruct b.
      - destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Hbr) as (v4 & _ & Hs2).
        destruct (exec_Sset_inv _ _ _ _ _ _ _ _ _ _ Hs2) as (v1 & _ & -> & -> & -> & ->).
        split; [rewrite !PTree.gso by neq_disc; exact Hle1_p | split; [reflexivity | split; reflexivity]].
      - destruct (exec_Sset_inv _ _ _ _ _ _ _ _ _ _ Hbr) as (v1 & _ & -> & -> & -> & ->).
        split; [rewrite !PTree.gso by neq_disc; exact Hle1_p | split; [reflexivity | split; reflexivity]]. }
    inv Hg.
    2:{ match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset platform_displacement._t'3 _) _) _ _ _ _,
                        Hn : ?o <> Out_normal |- _ =>
          destruct (Ht1_step _ _ _ _ Hs) as (_ & _ & _ & Ho); exact (False_rect _ (Hn Ho)) end. }
    match goal with Hs1 : exec_stmt _ _ _ _ _ (Ssequence (Sset platform_displacement._t'3 _) _) _ _ _ _ |- _ => rename Hs1 into Hs1_ end.
    match goal with Hs2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar platform_displacement._t'1 _) _ _) _ _ _ _ |- _ => rename Hs2 into Hs2_ end.
    destruct (Ht1_step _ _ _ _ Hs1_) as (Hp0 & -> & -> & _).
    destruct (exec_Sifthenelse_inv _ _ _ _ _ _ _ _ _ _ _ Hs2_) as (vc & b & _ & _ & Hbr).
    destruct b.
    - (* _t'1 true -> evaluate (platform != NULL) -> Vnullptr != Vnullptr = 0! *)
      destruct (exec_Sset_inv _ _ _ _ _ _ _ _ _ _ Hbr) as (v2 & Hev2 & -> & -> & -> & ->).
      destruct (eval_Ecast_inv _ _ _ _ _ _ _ Hev2) as (vne & Hevne & Hca).
      destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hevne) as (va & vb & Heva & Hevb & Hbin).
      apply eval_Etempvar_inv in Heva. rewrite Hp0 in Heva. inv Heva.
      destruct (eval_Ecast_inv _ _ _ _ _ _ _ Hevb) as (vz & Hevz & Hcz).
      apply eval_Econst_int_inv in Hevz. subst vz.
      unfold sem_cast in Hcz. cbn in Hcz. destruct Archi.ptr64 eqn:Hp; [discriminate Hp |]. cbn in Hcz. inv Hcz.
      unfold sem_binary_operation, sem_cmp, cmp_ptr, Val.cmpu_bool, Vnullptr in Hbin.
      cbn [typeof classify_cmp] in Hbin. rewrite Hp in Hbin. cbn in Hbin.
      rewrite Int.eq_true in Hbin. cbn in Hbin. inv Hbin.
      unfold sem_cast in Hca. cbn in Hca. rewrite Int.eq_true in Hca. inv Hca.
      rewrite E0_left. split; [rewrite PTree.gss; reflexivity | split; [reflexivity | split; reflexivity]].
    - (* _t'1 false -> _t'2 = 0 directly *)
      destruct (exec_Sset_inv _ _ _ _ _ _ _ _ _ _ Hbr) as (v2 & Hev2 & -> & -> & -> & ->).
      apply eval_Econst_int_inv in Hev2. subst v2.
      rewrite E0_left. split; [rewrite PTree.gss; reflexivity | split; [reflexivity | split; reflexivity]]. }
  inv H1.
  2:{ match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset platform_displacement._t'3 _) _) _) _ _ _ _,
                      Hn : ?o <> Out_normal |- _ =>
        destruct (Hguard _ _ _ _ _ Hs) as (_ & _ & _ & Ho); exact (False_rect _ (Hn Ho)) end. }
  match goal with Hs1 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset platform_displacement._t'3 _) _) _) _ _ _ _ |- _ => rename Hs1 into Hs1_ end.
  match goal with Hs2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar platform_displacement._t'2 _) _ _) _ _ _ _ |- _ => rename Hs2 into Hs2_ end.
  destruct (Hguard _ _ _ _ _ Hs1_) as (Ht2 & -> & -> & _).
  destruct (exec_Sifthenelse_inv _ _ _ _ _ _ _ _ _ _ _ Hs2_) as (vc & b & Hevc & Hbv & Hbr).
  apply eval_Etempvar_inv in Hevc. rewrite Ht2 in Hevc. inv Hevc.
  cbn in Hbv. rewrite Int.eq_true in Hbv. inv Hbv.
  inv Hbr. rewrite E0_left. split; reflexivity.
Qed.

(* ---- 4.2 platform_displacement.f_set_mario_pos:
        FULL eval_funcall writes ONLY gMarioStates[0].pos[0..2] (bm+60..71),
        preserving forwardVel, vel, slideVelX/Z, action, flags, input, and gSaveBuffer! ---- *)
Lemma eval_lvalue_gmariostates_pos :
  forall ge le m b_gms idx loc ofs bf,
    cenv_struct_matches ge plat_ce platform_displacement._MarioState
      (get_members plat_ce platform_displacement._MarioState) ->
    Genv.find_symbol ge platform_displacement._gMarioStates = Some b_gms ->
    0 <= idx < 3 ->
    eval_lvalue ge empty_env le m
      (Ederef
         (Ebinop Oadd
            (Efield
               (Ederef
                  (Ebinop Oadd
                     (Evar platform_displacement._gMarioStates
                        (tarray (Tstruct platform_displacement._MarioState noattr) 0))
                     (Econst_int (Int.repr 0) tint)
                     (tptr (Tstruct platform_displacement._MarioState noattr)))
                  (Tstruct platform_displacement._MarioState noattr))
               platform_displacement._pos (tarray tfloat 3))
            (Econst_int (Int.repr idx) tint) (tptr tfloat)) tfloat)
      loc ofs bf ->
    loc = b_gms /\ Ptrofs.unsigned ofs = 60 + 4 * idx /\ bf = Full.
Proof.
  intros ge le m b_gms idx loc ofs bf (co & Hco & Hmem & Hfo_agree) Hsym Hidx Hlv.
  destruct obj_offsets_exact as (_ & _ & Hfo_pos).
  assert (Hbd60 : 0 <= 60 <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
  inv Hlv.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ He) as (vf & vi & Hevf & Hevi & Hbin)
  end.
  apply eval_Econst_int_inv in Hevi. subst vi.
  inv Hevf.
  match goal with Hlvf : eval_lvalue _ _ _ _ (Efield _ _ _) ?lb ?ob ?bfb, Hdf : deref_loc _ _ _ _ _ _ |- _ =>
    inv Hlvf; [| cbn [typeof] in *; congruence];
    match goal with Hes : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
      inv Hes;
      match goal with Hlvs : eval_lvalue _ _ _ _ (Ederef _ _) ?lbs ?obs ?bfs, Hds : deref_loc _ _ _ _ _ _ |- _ =>
        inv Hlvs;
        match goal with He0 : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
          destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ He0) as (vg & vz & Hevg & Hevz & Hbin0);
          apply (eval_Evar_global_array_inv ge le m _ _ 0 noattr b_gms vg Hsym) in Hevg; subst vg;
          apply eval_Econst_int_inv in Hevz; subst vz;
          unfold sem_binary_operation, sem_add in Hbin0; cbn [typeof classify_add] in Hbin0;
          unfold sem_add_ptr_int in Hbin0; cbn [Archi.ptr64] in Hbin0; inv Hbin0
        end;
        cbn [typeof] in Hds; inv Hds;
        try (match goal with Hm : access_mode _ = _ |- _ => cbn [access_mode] in Hm; discriminate Hm end);
        try (match goal with Hbf : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end)
      end
    end;
    match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end;
    assert (co0 = co) by congruence; subst co0;
    try rewrite Hmem in *;
    rewrite (Hfo_agree platform_displacement._pos 60 Hfo_pos) in *;
    match goal with H1 : OK _ = OK _ |- _ => inv H1 end;
    cbn [typeof] in Hdf; inv Hdf;
    try (match goal with Hm : access_mode _ = _ |- _ => cbn [access_mode] in Hm; discriminate Hm end)
  end.
  unfold sem_binary_operation, sem_add in Hbin. cbn [typeof classify_add] in Hbin.
  unfold sem_add_ptr_int in Hbin. cbn [Archi.ptr64] in Hbin. inv Hbin.
  replace (sizeof (genv_cenv ge) tfloat) with 4 by reflexivity.
  replace (Ptrofs.of_ints (Int.repr 0)) with Ptrofs.zero by (vm_compute; reflexivity).
  rewrite Ptrofs.mul_zero, !Ptrofs.add_zero_l.
  unfold Ptrofs.of_ints.
  rewrite Int.signed_repr by (destruct int_bounds_exact as [Hmn Hmx]; rewrite Hmn, Hmx; lia).
  unfold Ptrofs.add, Ptrofs.mul.
  rewrite (Ptrofs.unsigned_repr 60) by (rewrite ptrofs_max_unsigned_exact; lia).
  rewrite (Ptrofs.unsigned_repr 4) by (rewrite ptrofs_max_unsigned_exact; lia).
  rewrite (Ptrofs.unsigned_repr idx) by (rewrite ptrofs_max_unsigned_exact; lia).
  rewrite (Ptrofs.unsigned_repr (4 * idx)) by (rewrite ptrofs_max_unsigned_exact; lia).
  rewrite (Ptrofs.unsigned_repr (60 + 4 * idx)) by (rewrite ptrofs_max_unsigned_exact; lia).
  auto.
Qed.

Theorem op_set_mario_pos_only_writes_pos :
  forall ge b_gms vx vy vz m t m' vres,
    cenv_struct_matches ge plat_ce platform_displacement._MarioState
      (get_members plat_ce platform_displacement._MarioState) ->
    Genv.find_symbol ge platform_displacement._gMarioStates = Some b_gms ->
    eval_funcall function_entry2 ge m
      (Internal platform_displacement.f_set_mario_pos)
      [Vsingle vx; Vsingle vy; Vsingle vz] t m' vres ->
    Mem.unchanged_on (fun b o => b <> b_gms \/ ~ (60 <= o < 72)) m m'.
Proof.
  intros ge b_gms vx vy vz m t m' vres Hce Hsym Hevf.
  inv Hevf.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [platform_displacement.f_set_mario_pos fn_vars fn_params fn_temps] in *.
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end.
  match goal with Hbt : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in Hbt; inv Hbt end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ empty_env) = Some m' |- _ =>
    replace (blocks_of_env ge empty_env) with (@nil (block * Z * Z)) in Hfr by reflexivity;
    cbn in Hfr; inv Hfr
  end.
  assert (Hstep : forall idx le0 m0 rhs t0 le1 m1 out0,
    0 <= idx < 3 ->
    exec_stmt function_entry2 ge empty_env le0 m0
      (Sassign
         (Ederef
            (Ebinop Oadd
               (Efield
                  (Ederef
                     (Ebinop Oadd
                        (Evar platform_displacement._gMarioStates
                           (tarray (Tstruct platform_displacement._MarioState noattr) 0))
                        (Econst_int (Int.repr 0) tint)
                        (tptr (Tstruct platform_displacement._MarioState noattr)))
                     (Tstruct platform_displacement._MarioState noattr))
                  platform_displacement._pos (tarray tfloat 3))
               (Econst_int (Int.repr idx) tint) (tptr tfloat)) tfloat)
         rhs) t0 le1 m1 out0 ->
    Mem.unchanged_on (fun b o => b <> b_gms \/ ~ (60 <= o < 72)) m0 m1 /\ out0 = Out_normal).
  { intros idx le0 m0 rhs t0 le1_ m1_ out0 Hidx Ha.
    inv Ha.
    match goal with Hlv : eval_lvalue _ _ _ _ _ ?loc ?ofs ?bf, Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      pose proof (eval_lvalue_gmariostates_pos ge le1_ m0 b_gms idx loc ofs bf Hce Hsym Hidx Hlv) as (Hl & Ho & Hb);
      rewrite Hl, Hb in Hal; cbn [typeof] in Hal; inv Hal;
      try (match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; discriminate Hm end);
      match goal with Hm : access_mode tfloat = By_value ?ch0, Hst : Mem.storev _ _ _ _ = _ |- _ =>
        cbn in Hm; inv Hm; unfold Mem.storev in Hst; try rewrite Ho in Hst;
        split; [eapply Mem.store_unchanged_on; [exact Hst | intros i Hi Hp; cbn beta in Hp; destruct Hp as [Hne | Hnot]; [exact (Hne eq_refl) | apply Hnot; cbn [size_chunk] in Hi; lia]] | reflexivity]
      end
    end. }
  match goal with Hexec : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    unfold platform_displacement.f_set_mario_pos, fn_body in Hexec;
    inv Hexec
  end.
  2:{ match goal with Hs : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _, Hn : ?o <> Out_normal |- _ =>
        destruct (Hstep 0 _ _ _ _ _ _ _ (ltac:(lia)) Hs) as [_ Ho]; exact (False_rect _ (Hn Ho)) end. }
  match goal with Hs1 : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _,
                  Hs2 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    destruct (Hstep 0 _ _ _ _ _ _ _ (ltac:(lia)) Hs1) as [Hu1 _];
    inv Hs2;
    [ match goal with Hs2a : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _,
                      Hs2b : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
        destruct (Hstep 1 _ _ _ _ _ _ _ (ltac:(lia)) Hs2a) as [Hu2 _];
        destruct (Hstep 2 _ _ _ _ _ _ _ (ltac:(lia)) Hs2b) as [Hu3 _];
        eapply Mem.unchanged_on_trans; [exact Hu1 | eapply Mem.unchanged_on_trans; [exact Hu2 | exact Hu3]]
      end
    | match goal with Hs2a : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _, Hn : ?o <> Out_normal |- _ =>
        destruct (Hstep 1 _ _ _ _ _ _ _ (ltac:(lia)) Hs2a) as [_ Ho]; exact (False_rect _ (Hn Ho)) end ]
  end.
Qed.

(* ---- 4.3 platform_displacement.f_update_mario_platform:
        Operational exec_stmt proof that when absf(marioY - floorHeight) >= 4.0f
        (e.g. JRB spawn 2126.0f - 1126.0f = 1000.0f >= 4.0f),
        gMarioPlatform and gMarioObject->platform are BOTH cleared to NULL! ---- *)
Definition F32_4_0 : float32 := Float32.of_bits (Int.repr 1082130432).

Definition stmt_update_platform_clear_tail : statement :=
  match fn_body platform_displacement.f_update_mario_platform with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence (Ssequence _ s_if) s_sw))))) =>
      Ssequence s_if s_sw
  | _ => Sskip
  end.

Lemma update_platform_clear_tail_shape :
  exists s_case0,
    stmt_update_platform_clear_tail =
    Ssequence
      (Sifthenelse
         (Ebinop Olt (Etempvar platform_displacement._t'2 tfloat) (Econst_single F32_4_0 tfloat) tint)
         (Sset platform_displacement._awayFromFloor (Econst_int (Int.repr 0) tint))
         (Sset platform_displacement._awayFromFloor (Econst_int (Int.repr 1) tint)))
      (Sswitch (Etempvar platform_displacement._awayFromFloor tuint)
         (LScons (Some 1)
            (Ssequence
               (Sassign (Evar platform_displacement._gMarioPlatform tyObjPp)
                  (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
               (Ssequence
                  (Ssequence
                     (Sset platform_displacement._t'13 (Evar platform_displacement._gMarioObject tyObjPp))
                     (Sassign (Efield (Ederef (Etempvar platform_displacement._t'13 tyObjPp) tyObjP)
                                 platform_displacement._platform tyObjPp)
                        (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))))
                  Sbreak))
            (LScons (Some 0) s_case0 LSnil))).
Proof.
  unfold stmt_update_platform_clear_tail, platform_displacement.f_update_mario_platform,
         fn_body, tyObjPp, tyObjP, F32_4_0.
  eexists. reflexivity.
Qed.

Theorem op_update_mario_platform_clears_when_away :
  forall ge e le m b_plat b_gmo b_mo dist t le' m' out,
    cenv_struct_matches ge plat_ce platform_displacement._Object objp_members ->
    e = empty_env ->
    Genv.find_symbol ge platform_displacement._gMarioPlatform = Some b_plat ->
    Genv.find_symbol ge platform_displacement._gMarioObject = Some b_gmo ->
    b_plat <> b_gmo -> b_plat <> b_mo ->
    Mem.load Mptr m b_gmo 0 = Some (Vptr b_mo Ptrofs.zero) ->
    le ! platform_displacement._t'2 = Some (Vsingle dist) ->
    Float32.cmp Clt dist F32_4_0 = false ->
    exec_stmt function_entry2 ge e le m stmt_update_platform_clear_tail t le' m' out ->
    Mem.load Mptr m' b_plat 0 = Some Vnullptr /\
    Mem.load Mptr m' b_mo 532 = Some Vnullptr /\
    out = Out_normal.
Proof.
  intros ge e le m b_plat b_gmo b_mo dist t le' m' out
         Hce -> Hs_plat Hs_gmo Hneq1 Hneq2 Hgmo Ht2 Hge4 Hexec.
  destruct obj_offsets_exact as (_ & Hfo_plat & _).
  assert (Hbd532 : 0 <= 532 <= Ptrofs.max_unsigned) by (rewrite ptrofs_max_unsigned_exact; lia).
  assert (Ham_p : access_mode tyObjPp = By_value Mptr) by reflexivity.
  destruct update_platform_clear_tail_shape as [s_case0 Hsh].
  rewrite Hsh in Hexec.
  (* Step 1: absf < 4.0f is false -> awayFromFloor = 1 *)
  assert (Hstep_away :
    forall t0 le0 m0 out0,
      exec_stmt function_entry2 ge empty_env le m
        (Sifthenelse
           (Ebinop Olt (Etempvar platform_displacement._t'2 tfloat) (Econst_single F32_4_0 tfloat) tint)
           (Sset platform_displacement._awayFromFloor (Econst_int (Int.repr 0) tint))
           (Sset platform_displacement._awayFromFloor (Econst_int (Int.repr 1) tint)))
        t0 le0 m0 out0 ->
      le0 = PTree.set platform_displacement._awayFromFloor (Vint (Int.repr 1)) le /\
      m0 = m /\ out0 = Out_normal).
  { intros t0 le0 m0 out0 Hif.
    destruct (exec_Sifthenelse_inv _ _ _ _ _ _ _ _ _ _ _ Hif) as (vc & b & Hevc & Hbv & Hbr).
    destruct (eval_Ebinop_inv _ _ _ _ _ _ _ _ _ Hevc) as (va & vb & Heva & Hevb & Hbin).
    apply eval_Etempvar_inv in Heva. rewrite Ht2 in Heva. inv Heva.
    apply eval_Econst_single_inv in Hevb. subst vb.
    cbn in Hbin. rewrite Hge4 in Hbin. inv Hbin.
    cbn in Hbv. rewrite Int.eq_true in Hbv. inv Hbv.
    destruct (exec_Sset_inv _ _ _ _ _ _ _ _ _ _ Hbr) as (vr & Hevr & _ & -> & -> & ->).
    apply eval_Econst_int_inv in Hevr. subst vr. auto. }
  inv Hexec.
  2:{ match goal with Hs : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _, Hn : ?o <> Out_normal |- _ =>
        destruct (Hstep_away _ _ _ _ Hs) as (_ & _ & Ho); exact (False_rect _ (Hn Ho)) end. }
  match goal with Hs1 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _,
                  Hs2 : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ _ |- _ =>
    destruct (Hstep_away _ _ _ _ Hs1) as (-> & -> & _);
    rename Hs2 into Hsw
  end.
  (* Step 2: switch (1) enters case 1 -> gMarioPlatform = NULL; gMarioObject->platform = NULL; break *)
  inv Hsw.
  match goal with Hev : eval_expr _ _ _ _ (Etempvar platform_displacement._awayFromFloor _) _,
                  Hsa : sem_switch_arg _ _ = Some _,
                  Hbody : exec_stmt _ _ _ _ _ (seq_of_labeled_statement (select_switch _ _)) _ _ _ _ |- _ =>
    apply eval_Etempvar_inv in Hev; rewrite PTree.gss in Hev; inv Hev;
    cbn [typeof sem_switch_arg] in Hsa; inv Hsa;
    replace (Int.unsigned (Int.repr 1)) with 1 in Hbody by (vm_compute; reflexivity);
    unfold select_switch in Hbody; cbn [select_switch_case] in Hbody;
    destruct (zeq 1 1); [| exfalso; apply n; reflexivity];
    cbn [seq_of_labeled_statement] in Hbody;
    rename Hbody into Hc1
  end.
  (* Unpack outer Ssequence (case1_body, case0_body) *)
  assert (Hc1_body :
    forall t0 le0 m0 out0,
      exec_stmt function_entry2 ge empty_env
        (PTree.set platform_displacement._awayFromFloor (Vint (Int.repr 1)) le) m
        (Ssequence
           (Sassign (Evar platform_displacement._gMarioPlatform tyObjPp)
              (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
           (Ssequence
              (Ssequence
                 (Sset platform_displacement._t'13 (Evar platform_displacement._gMarioObject tyObjPp))
                 (Sassign (Efield (Ederef (Etempvar platform_displacement._t'13 tyObjPp) tyObjP)
                             platform_displacement._platform tyObjPp)
                    (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))))
              Sbreak))
        t0 le0 m0 out0 ->
      Mem.load Mptr m0 b_plat 0 = Some Vnullptr /\
      Mem.load Mptr m0 b_mo 532 = Some Vnullptr /\
      out0 = Out_break).
  { intros t0_ le0_ m0_ out0_ Hb.
    inv Hb.
    2:{ match goal with Hs : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _, Hn : ?o <> Out_normal |- _ =>
          destruct (exec_Sassign_Evar_global_inv _ _ _ _ _ Mptr b_plat _ _ _ _ _ Hs_plat Ham_p Hs)
            as (_ & _ & _ & _ & _ & _ & _ & Ho); exact (False_rect _ (Hn Ho)) end. }
    match goal with Hs1 : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _,
                    Hs2 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ _) _) Sbreak) _ _ _ _ |- _ =>
      destruct (exec_Sassign_Evar_global_inv _ _ _ _ _ Mptr b_plat _ _ _ _ _ Hs_plat Ham_p Hs1)
        as (vr1 & v1 & Hev1 & Hca1 & Hst1 & _ & -> & _);
      destruct (eval_Ecast_inv _ _ _ _ _ _ _ Hev1) as (vc1 & Hevc1 & Hcc1);
      apply eval_Econst_int_inv in Hevc1; subst vc1;
      unfold sem_cast in Hcc1; cbn in Hcc1; rewrite ptr64_is_false in Hcc1; inv Hcc1;
      cbn [typeof] in Hca1; unfold sem_cast in Hca1; cbn in Hca1; rewrite ptr64_is_false in Hca1; inv Hca1;
      rename Hs2 into Hb2
    end.
    assert (Hgmo1 : Mem.load Mptr m1 b_gmo 0 = Some (Vptr b_mo Ptrofs.zero))
      by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1); [exact Hgmo | left; auto]).
    assert (Hb2a :
      forall ta lea ma outa,
        exec_stmt function_entry2 ge empty_env
          (PTree.set platform_displacement._awayFromFloor (Vint (Int.repr 1)) le) m1
          (Ssequence
             (Sset platform_displacement._t'13 (Evar platform_displacement._gMarioObject tyObjPp))
             (Sassign (Efield (Ederef (Etempvar platform_displacement._t'13 tyObjPp) tyObjP)
                         platform_displacement._platform tyObjPp)
                (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))))
          ta lea ma outa ->
        Mem.store Mptr m1 b_mo 532 (Vint (Int.repr 0)) = Some ma /\ outa = Out_normal).
    { intros ta lea ma outa Ha.
      destruct (exec_Ssequence_Sset_inv _ _ _ _ _ _ _ _ _ _ _ Ha) as (vg & Hevg & Hass).
      pose proof (eval_Evar_global_val_inv ge _ m1 platform_displacement._gMarioObject tyObjPp Mptr
                    b_gmo vg Hs_gmo Ham_p Hevg) as Hlg.
      rewrite Hgmo1 in Hlg. inv Hlg.
      assert (Ht13 : (PTree.set platform_displacement._t'13 (Vptr b_mo Ptrofs.zero)
                        (PTree.set platform_displacement._awayFromFloor (Vint (Int.repr 1)) le))
                     ! platform_displacement._t'13 = Some (Vptr b_mo Ptrofs.zero))
        by (rewrite PTree.gss; reflexivity).
      destruct (exec_Sassign_struct_field_inv _ _ _ _ platform_displacement._t'13 b_mo
                  platform_displacement._Object objp_members plat_ce platform_displacement._platform
                  tyObjPp 532 Mptr _ _ _ _ _ Hce Ht13 Hfo_plat Ham_p Hbd532 Hass)
        as (vr2 & v2 & Hev2 & Hca2 & Hst2 & _ & _ & ->).
      destruct (eval_Ecast_inv _ _ _ _ _ _ _ Hev2) as (vc2 & Hevc2 & Hcc2).
      apply eval_Econst_int_inv in Hevc2. subst vc2.
      unfold sem_cast in Hcc2. cbn in Hcc2. rewrite ptr64_is_false in Hcc2. inv Hcc2.
      cbn [typeof] in Hca2. unfold sem_cast in Hca2. cbn in Hca2. rewrite ptr64_is_false in Hca2. inv Hca2.
      split; [exact Hst2 | reflexivity]. }
    inv Hb2.
    2:{ match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _, Hn : ?o <> Out_normal |- _ =>
          destruct (Hb2a _ _ _ _ Hs) as [_ Ho]; exact (False_rect _ (Hn Ho)) end. }
    match goal with Hs1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _,
                    Hs2 : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ =>
      destruct (Hb2a _ _ _ _ Hs1) as [Hst2 _];
      inv Hs2
    end.
    repeat split.
    - rewrite (Mem.load_store_other _ _ _ _ _ _ Hst2) by (left; exact Hneq2).
      pose proof (Mem.load_store_same _ _ _ _ _ _ Hst1) as Hs.
      unfold Mptr, Vnullptr in *. rewrite ptr64_is_false in *. cbn in Hs. exact Hs.
    - pose proof (Mem.load_store_same _ _ _ _ _ _ Hst2) as Hs.
      unfold Mptr, Vnullptr in *. rewrite ptr64_is_false in *. cbn in Hs. exact Hs. }
  inv Hc1.
  - (* Impossible: case 1 exits Out_break, not Out_normal *)
    match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ =>
      destruct (Hc1_body _ _ _ _ Hs) as (_ & _ & Ho); discriminate Ho end.
  - match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) _) _ _ _ _ |- _ =>
      destruct (Hc1_body _ _ _ _ Hs) as (Hlp & Hlm & ->);
      cbn [outcome_switch]; repeat split; assumption
    end.
Qed.

(* Concrete Float32 verification for JRB spawn height (2126.0f - 1126.0f = 1000.0f >= 4.0f) *)
Lemma jrb_spawn_away_from_floor_f32 :
  Float32.cmp Clt (Float32.sub (Float32.of_bits (Int.repr 1157947392)) (* 2126.0f *)
                               (Float32.of_bits (Int.repr 1150074880))) (* 1126.0f *)
                  F32_4_0 = false.
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Exported OpSurvivingStateCertificate for OpMultiFrameBridge/Capstone *)
(* ----------------------------------------------------------------------- *)

Record OpSurvivingStateCertificate : Prop := {
  oss_mario_60_fields_exhaustive :
    length ms_members = 60%nat /\
    forallb (fun m =>
      let id := member_id m in
      in_id_list id MS_ResetOnLoad ||
      in_id_list id MS_RecomputedFrame1 ||
      in_id_list id MS_SurvivingHarmless) ms_members = true;
  oss_bodystate_12_fields_exhaustive :
    length bs_members = 12%nat /\
    forallb (fun m =>
      let id := member_id m in
      in_id_list id BS_ResetByResetBodystate ||
      in_id_list id BS_VisualOrPadding ||
      in_id_list id BS_HOLP) bs_members = true;
  oss_jrb_initial_cap_powerup_noop :
    forall (ge : Clight.genv) bm b_course m t m' vres,
      Genv.find_symbol ge level_update._gCurrCourseNum = Some b_course ->
      Mem.load Mint16signed m b_course 0 = Some (Vint (Int.repr 3)) ->
      eval_funcall function_entry2 ge m
        (Internal level_update.f_set_mario_initial_cap_powerup)
        [Vptr bm Ptrofs.zero] t m' vres ->
      m' = m /\ t = E0;
  oss_init_mario_no_special_caps :
    forall ge le m b_gms bm t le' m' out,
      cenv_struct_matches ge mario_ce mario._MarioState ms_members ->
      Genv.find_symbol ge mario._gMarioState = Some b_gms ->
      Mem.load Mptr m b_gms 0 = Some (Vptr bm Ptrofs.zero) ->
      exec_stmt function_entry2 ge empty_env le m stmt_init_mario_flags_if t le' m' out ->
      exists f1,
        Mem.load Mint32 m' bm 4 = Some (Vint f1) /\
        (f1 = Int.zero \/ f1 = Int.repr 17) /\
        Int.and f1 SPECIAL_CAP_BITS = Int.zero /\
        out = Out_normal;
  oss_init_mario_forwardVel_zero :
    forall ge le m b_gms bm t le' m' out,
      cenv_struct_matches ge mario_ce mario._MarioState ms_members ->
      Genv.find_symbol ge mario._gMarioState = Some b_gms ->
      Mem.load Mptr m b_gms 0 = Some (Vptr bm Ptrofs.zero) ->
      exec_stmt function_entry2 ge empty_env le m stmt_init_mario_forwardVel_zero t le' m' out ->
      Mem.load Mfloat32 m' bm 84 = Some (Vsingle (Float32.of_bits (Int.repr 0))) /\
      out = Out_normal;
  oss_alloc_rawdata_all_80_zeroed :
    forall ge e le m b_obj t le' m' out,
      cenv_has_spawn_obj ge ->
      le ! spawn_object._obj = Some (Vptr b_obj Ptrofs.zero) ->
      exec_stmt function_entry2 ge e le m stmt_rawdata_zero_init_and_loop t le' m' out ->
      (forall k, 0 <= k < 80 -> Mem.load Mint32 m' b_obj (136 + 4 * k) = Some (Vint Int.zero)) /\
      Mem.unchanged_on (fun b o => b <> b_obj \/ ~ (136 <= o < 456)) m m' /\
      out = Out_normal;
  oss_platform_null_noop :
    forall (ge : Clight.genv) b_plat m t m' vres,
      Genv.find_symbol ge platform_displacement._gMarioPlatform = Some b_plat ->
      Mem.load Mptr m b_plat 0 = Some Vnullptr ->
      eval_funcall function_entry2 ge m
        (Internal platform_displacement.f_apply_mario_platform_displacement)
        nil t m' vres ->
      m' = m /\ t = E0;
  oss_set_mario_pos_only_pos :
    forall ge b_gms vx vy vz m t m' vres,
      cenv_struct_matches ge plat_ce platform_displacement._MarioState
        (get_members plat_ce platform_displacement._MarioState) ->
      Genv.find_symbol ge platform_displacement._gMarioStates = Some b_gms ->
      eval_funcall function_entry2 ge m
        (Internal platform_displacement.f_set_mario_pos)
        [Vsingle vx; Vsingle vy; Vsingle vz] t m' vres ->
      Mem.unchanged_on (fun b o => b <> b_gms \/ ~ (60 <= o < 72)) m m';
  oss_update_platform_clears_away :
    forall ge e le m b_plat b_gmo b_mo dist t le' m' out,
      cenv_struct_matches ge plat_ce platform_displacement._Object objp_members ->
      e = empty_env ->
      Genv.find_symbol ge platform_displacement._gMarioPlatform = Some b_plat ->
      Genv.find_symbol ge platform_displacement._gMarioObject = Some b_gmo ->
      b_plat <> b_gmo -> b_plat <> b_mo ->
      Mem.load Mptr m b_gmo 0 = Some (Vptr b_mo Ptrofs.zero) ->
      le ! platform_displacement._t'2 = Some (Vsingle dist) ->
      Float32.cmp Clt dist F32_4_0 = false ->
      exec_stmt function_entry2 ge e le m stmt_update_platform_clear_tail t le' m' out ->
      Mem.load Mptr m' b_plat 0 = Some Vnullptr /\
      Mem.load Mptr m' b_mo 532 = Some Vnullptr /\
      out = Out_normal;
  oss_jrb_spawn_away_f32 :
    Float32.cmp Clt (Float32.sub (Float32.of_bits (Int.repr 1157947392))
                                 (Float32.of_bits (Int.repr 1150074880)))
                    F32_4_0 = false;
  oss_mario_reset_bodystate :
    forall ge bm bb f0 m t m' vres,
      cenv_has_mario_and_body ge ->
      bm <> bb ->
      Mem.load Mptr m bm 152 = Some (Vptr bb Ptrofs.zero) ->
      Mem.load Mint32 m bm 4 = Some (Vint f0) ->
      eval_funcall function_entry2 ge m
        (Internal mario.f_mario_reset_bodystate)
        [Vptr bm Ptrofs.zero] t m' vres ->
      Mem.load Mint8signed  m' bb 4 = Some (Vint (Int.repr 1)) /\
      Mem.load Mint8signed  m' bb 5 = Some (Vint Int.zero) /\
      Mem.load Mint8signed  m' bb 6 = Some (Vint Int.zero) /\
      Mem.load Mint8signed  m' bb 7 = Some (Vint Int.zero) /\
      Mem.load Mint16signed m' bb 8 = Some (Vint Int.zero) /\
      Mem.load Mint32       m' bm 4 = Some (Vint (Int.and f0 (Int.not (Int.repr 64)))) /\
      Mem.unchanged_on (fun b o => (b <> bb \/ ~ (4 <= o < 10)) /\ (b <> bm \/ ~ (4 <= o < 8))) m m';
  oss_mario_set_forward_vel :
    forall ge bm b_sin fv yaw sinv cosv m t m' vres,
      cenv_struct_matches ge mario_ce mario._MarioState ms_members ->
      Genv.find_symbol ge mario._gSineTable = Some b_sin ->
      bm <> b_sin ->
      Mem.load Mint16signed m bm 46 = Some (Vint yaw) ->
      Mem.load Mfloat32 m b_sin (4 * Int.unsigned (Int.shr (Int.zero_ext 16 yaw) (Int.repr 4))) = Some (Vsingle sinv) ->
      Mem.load Mfloat32 m b_sin (4096 + 4 * Int.unsigned (Int.shr (Int.zero_ext 16 yaw) (Int.repr 4))) = Some (Vsingle cosv) ->
      eval_funcall function_entry2 ge m
        (Internal mario.f_mario_set_forward_vel)
        [Vptr bm Ptrofs.zero; Vsingle fv] t m' vres ->
      Mem.load Mfloat32 m' bm 84 = Some (Vsingle fv) /\
      Mem.load Mfloat32 m' bm 88 = Some (Vsingle (Float32.mul sinv fv)) /\
      Mem.load Mfloat32 m' bm 92 = Some (Vsingle (Float32.mul cosv fv)) /\
      Mem.load Mfloat32 m' bm 72 = Some (Vsingle (Float32.mul sinv fv)) /\
      Mem.load Mfloat32 m' bm 80 = Some (Vsingle (Float32.mul cosv fv));
  oss_clear_objects_globals :
    forall (ge : Clight.genv) le m b_thi b_ts b_mo b_rm t le' m' out,
      Genv.find_symbol ge object_list_processor._gTHIWaterDrained = Some b_thi ->
      Genv.find_symbol ge object_list_processor._gTimeStopState = Some b_ts ->
      Genv.find_symbol ge object_list_processor._gMarioObject = Some b_mo ->
      Genv.find_symbol ge object_list_processor._gMarioCurrentRoom = Some b_rm ->
      b_thi <> b_ts -> b_thi <> b_mo -> b_thi <> b_rm ->
      b_ts <> b_mo -> b_ts <> b_rm -> b_mo <> b_rm ->
      exec_stmt function_entry2 ge empty_env le m stmt_clear_objects_globals t le' m' out ->
      Mem.load Mint16signed m' b_thi 0 = Some (Vint Int.zero) /\
      Mem.load Mint32       m' b_ts  0 = Some (Vint Int.zero) /\
      Mem.load Mptr         m' b_mo  0 = Some Vnullptr /\
      Mem.load Mint16signed m' b_rm  0 = Some (Vint Int.zero) /\
      out = Out_normal;
  oss_jp_omits_clear_mario_platform :
    has_global_def ID_CLEAR_PLAT platform_displacement.global_definitions = false /\
    stmt_calls_ident ID_CLEAR_PLAT
      (fn_body object_list_processor.f_spawn_objects_from_info) = false;
  oss_held_obj_sole_writer_and_no_ridden :
    flat_map (gdef_filter_fns (fun f => stmt_writes_ms_field_nonnull ID_HELD (fn_body f)))
             mario_core_tus = [interaction._mario_grab_used_object] /\
    flat_map (gdef_filter_fns (fun f => stmt_writes_ms_field_nonnull ID_RIDDEN (fn_body f)))
             mario_core_tus = [interaction._interact_koopa_shell]
}.

Theorem op_surviving_state_certified : OpSurvivingStateCertificate.
Proof.
  constructor.
  - exact mario_state_all_60_fields_classified.
  - exact mario_body_state_all_12_fields_classified.
  - exact op_set_mario_initial_cap_powerup_jrb_noop.
  - exact op_init_mario_flags_no_special_caps.
  - exact op_init_mario_forwardVel_zero.
  - exact op_allocate_object_rawdata_zero_loop.
  - exact op_apply_mario_platform_displacement_null_noop.
  - exact op_set_mario_pos_only_writes_pos.
  - exact op_update_mario_platform_clears_when_away.
  - exact jrb_spawn_away_from_floor_f32.
  - exact op_mario_reset_bodystate_exact.
  - exact op_mario_set_forward_vel_overwrites_vel_and_slide.
  - exact op_clear_objects_globals_reset.
  - exact jp_omits_clear_mario_platform.
  - exact (conj heldObj_sole_nonnull_writer riddenObj_sole_nonnull_writer).
Qed.

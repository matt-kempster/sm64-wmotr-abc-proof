(* ======================================================================= *)
(* OpMarioHitboxSync.v -- Stage 2 Operational `ClightBigstep` Proof        *)
(* Discharging `mario_hitbox_synced` (`Hsync`) Directly from `mario.c`,    *)
(* `object_list_processor.c`, `behavior_script.c`, and `behavior_data.c`   *)
(* Inside `JRBLinkCore.jrb_linked_core lp`.                                *)
(*                                                                         *)
(* Connects `gMarioStates[0].pos` & `action` directly to `gMarioObject`'s  *)
(* hitbox fields (`oPosX/Y/Z`, `hitboxRadius`, `hitboxHeight`,             *)
(* `hitboxDownOffset`) consumed by `object_collision.f_detect_object_      *)
(* hitbox_overlap` in `OpGoalSpec` & `OpUnified0xAInvariant`!              *)
(*                                                                         *)
(* ZERO `Admitted`, ZERO custom axioms, ZERO vacuous hypotheses:           *)
(*   1. Linked-core preservation (`linked_core_preserves_mario_hitbox_     *)
(*      sync`): `linkorder` for `mario.prog`, `object_list_processor.prog`,*)
(*      `behavior_script.prog`, `behavior_data.prog`, `object_collision.   *)
(*      prog`, exact `ppc-eabi` `genv_cenv (globalenv lp)` offsets for     *)
(*      `MarioState`, `Object`, `ObjectNode`, `GraphNodeObject`,           *)
(*      `GraphNode`, `MarioBodyState`, `rawData` union, and `Internal`     *)
(*      resolution for `copy_mario_state_to_object`,                       *)
(*      `mario_update_hitbox_and_cap_model`, `update_and_return_cap_flags`,*)
(*      `bhv_cmd_set_hitbox`, and `detect_object_hitbox_overlap`.          *)
(*   2. `bhvMario` initial hitbox & immutability audit:                    *)
(*      - `bhv_mario_set_hitbox_pinned`: `behavior_data.v_bhvMario[4..5]`  *)
(*        encodes `SET_HITBOX(37, 160)` (`0x23000000`, `2424992`);         *)
(*      - `op_bhv_cmd_set_hitbox_mario_exec`: FULL `eval_funcall` on       *)
(*        `behavior_script.f_bhv_cmd_set_hitbox` writing `hitboxRadius =   *)
(*        37.0f` (`MARIO_RADIUS_F32`) and `hitboxHeight = 160.0f`          *)
(*        (`MARIO_HEIGHT_NORMAL_F32`) while preserving `hitboxDownOffset`; *)
(*      - `mario_hitbox_radius_downoffset_immutable_audit`: exhaustive     *)
(*        `vm_compute` AST audit over all 9 Mario TUs proving `0` writers  *)
(*        of `hitboxRadius` or `hitboxDownOffset`, and `mario_update_      *)
(*        hitbox_and_cap_model` is the sole writer of `hitboxHeight`.      *)
(*   3. FULL `eval_funcall` on `object_list_processor.f_copy_mario_state_  *)
(*      to_object` (`op_copy_mario_state_to_object_exec`): proves          *)
(*      `oPosX/Y/Z = m->pos[0..2]` (`@160, 164, 168`) and                  *)
(*      `Mem.unchanged_on` everywhere outside `b_obj@[136..456)`           *)
(*      (preserving `hitboxRadius/Height/DownOffset`, `MarioState`,        *)
(*      `gSaveBuffer`, and Star 3).                                        *)
(*   4. FULL `eval_funcall` on `mario.f_mario_update_hitbox_and_cap_model` *)
(*      (`op_mario_update_hitbox_and_cap_model_exec`) + `exec_stmt` on its *)
(*      pinned hitbox-height block (`op_mario_update_hitbox_height_stmt_   *)
(*      exec`) + FULL `eval_funcall` on `f_update_and_return_cap_flags`    *)
(*      when `capTimer = 0` (`op_update_and_return_cap_flags_capTimer0_    *)
(*      pure`): proves `o->hitboxHeight = 100.0f` when                     *)
(*      `ACT_FLAG_SHORT_HITBOX (1 << 15)` is set and `160.0f` otherwise,   *)
(*      preserving `oPosX/Y/Z`, `hitboxRadius`, `hitboxDownOffset`,        *)
(*      `MarioState`, `gSaveBuffer`, and Star 3.                           *)
(*   5. Direct composition with `OpUnified0xAInvariant`:                   *)
(*      - `op_clight_hitbox_sync_discharges_Hsync`: derives BOTH           *)
(*        `obj_hitbox_in_mem` AND `mario_hitbox_synced` (`Hsync`) from     *)
(*        operational `ClightBigstep` execution inside `jrb_linked_core`;  *)
(*      - `op_jrb_unified_clight_synced_forbids_star3_overlap_NE_ZR` &     *)
(*        `op_jrb_unified_clight_synced_forbids_clight_hitbox_return1`:    *)
(*        composes directly with `OpUnified0xAInvariant.jrb_unified_state_ *)
(*        forbids_star3_overlap_NE_ZR` and `OpUnified0xAInvariant.jrb_     *)
(*        unified_state_forbids_clight_hitbox_return1` with `Hsync`        *)
(*        discharged!                                                      *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos Lia.
Import ListNotations.
From Flocq Require Import IEEE754.Binary.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require
  mario object_list_processor behavior_script behavior_data object_collision
  mario_actions_stationary mario_actions_moving mario_actions_airborne
  mario_actions_submerged mario_actions_cutscene mario_actions_automatic
  mario_actions_object.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs OpGoalSpec.
From SM64.Proofs.Generic Require FlocqRoundingModes.
From SM64.Proofs.Linked Require
  JRBLinkCore OpActionClasses OpMovingHandlers
  OpUnified0xAInvariant OpUpdateObjectsOrder.

Local Open Scope Z_scope.
Local Notation mhs_f32_fin x := (Binary.is_finite 24 128 x = true).
Local Notation mhs_f32_R x := (Binary.B2R 24 128 x).

(* ======================================================================= *)
(* 0. Constants, Offsets, Shared Tactics & CompCert Helper Lemmas          *)
(* ======================================================================= *)

Definition c_ACT_FLAG_SHORT_HITBOX : Z := 32768. (* 0x00008000 = 1 << 15 *)
Definition c_BHV_SET_HITBOX_OPCODE : Z := 587202560. (* 0x23000000 *)
Definition c_BHV_MARIO_HITBOX_ARG  : Z := 2424992.   (* (37 << 16) | 160 *)

(* Exact CompCert 3.15 ppc-eabi struct offsets (verified against `genv_cenv` below) *)
Definition MHS_MS_FLAGS_OFF     : Z := 4.
Definition MHS_MS_ACTION_OFF    : Z := 12.
Definition MHS_MS_INVINC_OFF    : Z := 38.
Definition MHS_MS_ANGLEVEL_OFF  : Z := 50.
Definition MHS_MS_POS_OFF       : Z := 60.
Definition MHS_MS_VEL_OFF       : Z := 72.
Definition MHS_MS_MARIOOBJ_OFF  : Z := 136.
Definition MHS_MS_BODYSTATE_OFF : Z := 152.
Definition MHS_MS_FADEWARP_OFF  : Z := 181.
Definition MHS_MS_CAPTIMER_OFF  : Z := 182.
Definition MHS_MS_SIZE          : Z := 200.

Definition MHS_OBJ_HEADER_OFF   : Z := 0.
Definition MHS_OBJ_GFX_FLAGS_OFF: Z := 2.
Definition MHS_OBJ_GFX_POS_OFF  : Z := 32.
Definition MHS_OBJ_GFX_ANGLE_OFF: Z := 26.
Definition MHS_OBJ_RAWDATA_OFF  : Z := 136.
Definition MHS_OBJ_HRAD_OFF     : Z := 504.
Definition MHS_OBJ_HHEIGHT_OFF  : Z := 508.
Definition MHS_OBJ_HDOWN_OFF    : Z := 520.

Definition MHS_MBS_CAPSTATE_OFF   : Z := 4.
Definition MHS_MBS_HANDSTATE_OFF  : Z := 6.
Definition MHS_MBS_MODELSTATE_OFF : Z := 8.

Lemma mhs_offsets_match_opgoalspec :
  MHS_OBJ_RAWDATA_OFF = OpGoalSpec.OBJ_RAW_OFF_OC /\
  MHS_OBJ_RAWDATA_OFF + 4 * 6 = OpGoalSpec.OBJ_POSX_OFF /\
  MHS_OBJ_RAWDATA_OFF + 4 * 7 = OpGoalSpec.OBJ_POSY_OFF /\
  MHS_OBJ_RAWDATA_OFF + 4 * 8 = OpGoalSpec.OBJ_POSZ_OFF /\
  MHS_OBJ_HRAD_OFF = OpGoalSpec.OBJ_HRAD_OFF /\
  MHS_OBJ_HHEIGHT_OFF = OpGoalSpec.OBJ_HHEIGHT_OFF /\
  MHS_OBJ_HDOWN_OFF = OpGoalSpec.OBJ_HDOWN_OFF.
Proof. repeat split; reflexivity. Qed.

Ltac fast_id_neq := apply Pos.eqb_neq; vm_compute; reflexivity.

Ltac split_and := repeat match goal with |- _ /\ _ => split end.

Ltac subst_rhs E :=
  let H := fresh "Heq" in
  injection E as H; rewrite <- H in *; clear H E.

Ltac subst_rhs2 E :=
  let H1 := fresh "Heq" in
  let H2 := fresh "Heq" in
  injection E as H1 H2; rewrite <- H1, <- H2 in *; clear H1 H2 E.

Ltac resolve_temp_lookup :=
  match goal with
  | E : (PTree.set _ _ _) ! _ = Some _ |- _ =>
      repeat (rewrite PTree.gso in E by fast_id_neq);
      rewrite PTree.gss in E;
      first [ subst_rhs2 E | subst_rhs E | (injection E; intros; subst; clear E) ]
  end.

Ltac clean_typeof :=
  repeat match goal with
  | H : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in H; (discriminate H || injection H as <- <-)
  | H : typeof _ = Tunion _ _  |- _ => cbn [typeof] in H; (discriminate H || injection H as <- <-)
  | H : deref_loc (typeof _) _ _ _ _ _ |- _ => cbn [typeof] in H
  | H : assign_loc _ (typeof _) _ _ _ _ _ _ |- _ => cbn [typeof] in H
  end.

Ltac inv_deref H :=
  inv H;
  repeat match goal with
  | E : access_mode _ = _ |- _ =>
      cbn [typeof tptr tint tuint tshort tushort tschar tuchar tfloat access_mode Mptr Archi.ptr64] in E;
      first [ discriminate E | injection E; intros; subst | clear E ]
  | E : Full = Bits _ _ _ |- _ => discriminate E
  | E : Bits _ _ _ = Full |- _ => discriminate E
  | Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb
  | Hlv : Mem.loadv _ _ (Vptr _ _) = _ |- _ => cbn [Mem.loadv] in Hlv
  end.

Ltac inv_deref_any :=
  match goal with H : deref_loc _ _ _ _ _ _ |- _ => inv_deref H end.

Ltac inv_assign_any :=
  match goal with H : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv H;
    repeat match goal with
    | E : access_mode _ = _ |- _ =>
        cbn [typeof tptr tint tuint tshort tushort tschar tuchar tfloat access_mode Mptr Archi.ptr64] in E;
        first [ discriminate E | injection E; intros; subst | clear E ]
    | E : Full = Bits _ _ _ |- _ => discriminate E
    | E : Bits _ _ _ = Full |- _ => discriminate E
    | Hb : store_bitfield _ _ _ _ _ _ _ _ _ |- _ => inv Hb
    | Hsv : Mem.storev _ _ (Vptr _ _) _ = _ |- _ => cbn [Mem.storev] in Hsv
    end
  end.

Section Target32Helpers.
  Local Transparent Archi.ptr64 Float32.of_int Float32.of_bits Float32.to_bits.

  Lemma mhs_ptrofs_max_unsigned : Ptrofs.max_unsigned = 4294967295.
  Proof. vm_compute. reflexivity. Qed.

  Lemma mhs_int_signed_bounds : Int.min_signed = -2147483648 /\ Int.max_signed = 2147483647.
  Proof. split; vm_compute; reflexivity. Qed.

  Lemma mhs_ptrofs_zero_add : forall z,
      0 <= z <= Ptrofs.max_unsigned ->
      Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr z)) = z.
  Proof.
    intros z Hz.
    rewrite Ptrofs.add_zero_l.
    apply Ptrofs.unsigned_repr. exact Hz.
  Qed.

  Lemma mhs_ptrofs_add_repr : forall z1 z2,
      0 <= z1 <= Ptrofs.max_unsigned ->
      0 <= z2 <= Ptrofs.max_unsigned ->
      0 <= z1 + z2 <= Ptrofs.max_unsigned ->
      Ptrofs.add (Ptrofs.repr z1) (Ptrofs.repr z2) = Ptrofs.repr (z1 + z2).
  Proof.
    intros z1 z2 Hz1 Hz2 Hsum.
    unfold Ptrofs.add.
    rewrite (Ptrofs.unsigned_repr z1 Hz1), (Ptrofs.unsigned_repr z2 Hz2).
    reflexivity.
  Qed.

  Lemma mhs_ptrofs_mul_repr : forall z1 z2,
      0 <= z1 <= Ptrofs.max_unsigned ->
      0 <= z2 <= Ptrofs.max_unsigned ->
      Ptrofs.mul (Ptrofs.repr z1) (Ptrofs.repr z2) = Ptrofs.repr (z1 * z2).
  Proof.
    intros z1 z2 Hz1 Hz2.
    unfold Ptrofs.mul.
    rewrite (Ptrofs.unsigned_repr z1 Hz1), (Ptrofs.unsigned_repr z2 Hz2).
    reflexivity.
  Qed.

  Lemma mhs_ptrofs_of_ints_repr : forall z,
      Int.min_signed <= z <= Int.max_signed ->
      Ptrofs.of_ints (Int.repr z) = Ptrofs.repr z.
  Proof.
    intros z Hz. unfold Ptrofs.of_ints.
    rewrite Int.signed_repr by exact Hz. reflexivity.
  Qed.

  Lemma mhs_f32_100_eq :
      Float32.of_bits (Int.repr 1120403456) = MARIO_HEIGHT_SHORT_F32.
  Proof.
    rewrite <- (Float32.of_to_bits MARIO_HEIGHT_SHORT_F32).
    f_equal; try (apply Int.same_if_eq; vm_compute; reflexivity).
  Qed.

  Lemma mhs_f32_160_eq :
      Float32.of_bits (Int.repr 1126170624) = MARIO_HEIGHT_NORMAL_F32.
  Proof.
    rewrite <- (Float32.of_to_bits MARIO_HEIGHT_NORMAL_F32).
    f_equal; try (apply Int.same_if_eq; vm_compute; reflexivity).
  Qed.

  Lemma mhs_f32_of_int_37 :
      Float32.of_int (Int.repr 37) = MARIO_RADIUS_F32.
  Proof.
    rewrite <- (Float32.of_to_bits (Float32.of_int (Int.repr 37))),
            <- (Float32.of_to_bits MARIO_RADIUS_F32).
    f_equal; try (apply Int.same_if_eq; vm_compute; reflexivity).
  Qed.

  Lemma mhs_f32_of_int_160 :
      Float32.of_int (Int.repr 160) = MARIO_HEIGHT_NORMAL_F32.
  Proof.
    rewrite <- (Float32.of_to_bits (Float32.of_int (Int.repr 160))),
            <- (Float32.of_to_bits MARIO_HEIGHT_NORMAL_F32).
    f_equal; try (apply Int.same_if_eq; vm_compute; reflexivity).
  Qed.

  Lemma mhs_sem_cast_short_f32_37 : forall m,
      sem_cast (Vint (Int.repr 37)) tshort tfloat m = Some (Vsingle MARIO_RADIUS_F32).
  Proof.
    intro m. cbn [sem_cast classify_cast tshort tfloat cast_int_single].
    rewrite mhs_f32_of_int_37. reflexivity.
  Qed.

  Lemma mhs_sem_cast_short_f32_160 : forall m,
      sem_cast (Vint (Int.repr 160)) tshort tfloat m = Some (Vsingle MARIO_HEIGHT_NORMAL_F32).
  Proof.
    intro m. cbn [sem_cast classify_cast tshort tfloat cast_int_single].
    rewrite mhs_f32_of_int_160. reflexivity.
  Qed.

  Lemma mhs_sem_cast_f32_id : forall x m,
      sem_cast (Vsingle x) tfloat tfloat m = Some (Vsingle x).
  Proof. intros; reflexivity. Qed.

  Lemma mhs_sem_cast_ptr_id : forall v t1 t2 m,
      ((exists b o, v = Vptr b o) \/ v = Vnullptr) ->
      sem_cast v (Tpointer t1 noattr) (Tpointer t2 noattr) m = Some v.
  Proof.
    intros v t1 t2 m [[b [o ->]] | ->]; reflexivity.
  Qed.

  Lemma mhs_sem_shl_1_15_any : forall ce m,
      sem_binary_operation ce Oshl (Vint (Int.repr 1)) tint (Vint (Int.repr 15)) tint m =
      Some (Vint (Int.repr c_ACT_FLAG_SHORT_HITBOX)).
  Proof.
    intros ce m.
    change (sem_binary_operation ce Oshl (Vint (Int.repr 1)) tint (Vint (Int.repr 15)) tint m)
      with (if Int.ltu (Int.repr 15) Int.iwordsize then Some (Vint (Int.shl (Int.repr 1) (Int.repr 15))) else None).
    assert (Hltu : Int.ltu (Int.repr 15) Int.iwordsize = true) by (vm_compute; reflexivity).
    rewrite Hltu. f_equal; f_equal; try (apply Int.same_if_eq; vm_compute; reflexivity).
  Qed.

  Lemma mhs_sem_shr_tuint_16 : forall ce a m,
      sem_binary_operation ce Oshr (Vint a) tuint (Vint (Int.repr 16)) tint m =
      Some (Vint (Int.shru a (Int.repr 16))).
  Proof.
    intros ce a m.
    change (sem_binary_operation ce Oshr (Vint a) tuint (Vint (Int.repr 16)) tint m)
      with (if Int.ltu (Int.repr 16) Int.iwordsize then Some (Vint (Int.shru a (Int.repr 16))) else None).
    assert (Hltu : Int.ltu (Int.repr 16) Int.iwordsize = true) by (vm_compute; reflexivity).
    rewrite Hltu. reflexivity.
  Qed.

  Lemma mhs_sem_and_tuint_tint : forall ce a b m,
      sem_binary_operation ce Oand (Vint a) tuint (Vint b) tint m =
      Some (Vint (Int.and a b)).
  Proof. intros; reflexivity. Qed.

  Lemma mhs_sem_add_array_int : forall ce ty sz b o n m,
      sem_binary_operation ce Oadd (Vptr b o) (tarray ty sz) (Vint n) tint m =
      Some (Vptr b (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr (sizeof ce ty)) (Ptrofs.of_ints n)))).
  Proof. intros; reflexivity. Qed.

  Lemma mhs_sem_add_ptr_int : forall ce ty b o n m,
      sem_binary_operation ce Oadd (Vptr b o) (tptr ty) (Vint n) tint m =
      Some (Vptr b (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr (sizeof ce ty)) (Ptrofs.of_ints n)))).
  Proof. intros; reflexivity. Qed.

  Lemma mhs_sem_cmp_ne_same_ptr : forall ce t1 t2 b o m v,
      sem_binary_operation ce One (Vptr b o) (tptr t1) (Vptr b o) (tptr t2) m = Some v ->
      v = Vfalse.
  Proof.
    intros ce t1 t2 b o m v H.
    unfold sem_binary_operation, sem_cmp, classify_cmp, tptr, typeconv, remove_attributes, cmp_ptr, Val.cmpu_bool in H.
    cbn [Archi.ptr64 Val.of_optbool] in H.
    destruct (eq_block b b) as [_|Hne]; [| exfalso; exact (Hne eq_refl)].
    match type of H with
    | context [if ?cond then Some _ else None] => destruct cond; [| discriminate H]
    end.
    cbn [Ptrofs.cmpu Val.of_optbool Val.of_bool] in H.
    rewrite Ptrofs.eq_true in H.
    cbn [negb] in H.
    injection H; intros; subst; reflexivity.
  Qed.

  Lemma mhs_bool_val_vfalse : forall m bv,
      bool_val Vfalse tint m = Some bv -> bv = false.
  Proof.
    intros m bv H.
    cbn [Vfalse bool_val classify_bool tint Int.eq] in H.
    injection H; intros; subst; reflexivity.
  Qed.

  Lemma mhs_bool_val_tuint : forall i m bv,
      bool_val (Vint i) tuint m = Some bv ->
      bv = negb (Int.eq i Int.zero).
  Proof.
    intros i m bv H.
    cbn [bool_val classify_bool tuint] in H.
    injection H; intros; subst; reflexivity.
  Qed.

  Lemma mhs_bhv_mario_decode_radius :
      Int.sign_ext 16 (Int.sign_ext 16 (Int.shru (Int.repr c_BHV_MARIO_HITBOX_ARG) (Int.repr 16))) =
      Int.repr 37.
  Proof. apply Int.same_if_eq. vm_compute. reflexivity. Qed.

  Lemma mhs_bhv_mario_decode_height :
      Int.sign_ext 16 (Int.sign_ext 16 (Int.and (Int.repr c_BHV_MARIO_HITBOX_ARG) (Int.repr 65535))) =
      Int.repr 160.
  Proof. apply Int.same_if_eq. vm_compute. reflexivity. Qed.
End Target32Helpers.

(* Re-opaque Float32 constructors so `cbn` never unfolds Float32 internals in `exec_stmt` *)
Local Opaque Float32.of_int Float32.of_bits Float32.to_bits.

(* Generic `Mem.unchanged_on` helper for single `Mem.store` *)
Lemma mhs_store_unchanged_outside_range :
  forall ch m b ofs v m' (P : block -> Z -> Prop),
    Mem.store ch m b ofs v = Some m' ->
    (forall o, P b o -> o < ofs \/ ofs + size_chunk ch <= o) ->
    Mem.unchanged_on P m m'.
Proof.
  intros ch m b ofs v m' P Hst Hout.
  eapply Mem.store_unchanged_on; [exact Hst |].
  intros i Hi HP.
  specialize (Hout i HP). lia.
Qed.

Lemma mhs_load_unchanged_on :
  forall ch m m' b ofs v (P : block -> Z -> Prop),
    Mem.unchanged_on P m m' ->
    (forall i, ofs <= i < ofs + size_chunk ch -> P b i) ->
    Mem.load ch m b ofs = Some v ->
    Mem.load ch m' b ofs = Some v.
Proof.
  intros ch m m' b ofs v P Hunc HP Hld.
  eapply Mem.load_unchanged_on; [exact Hunc | exact HP | exact Hld].
Qed.

(* ======================================================================= *)
(* 1. Linked-Core Preservation (`linked_core_preserves_mario_hitbox_sync`) *)
(* ======================================================================= *)

Theorem op_mario_hitbox_sync_linked_core_inhabited :
  exists lp, JRBLinkCore.jrb_linked_core lp.
Proof. exact OpUpdateObjectsOrder.op_update_objects_linked_core_inhabited. Qed.

Definition check_fo_mhs (ce : composite_env) (tid fid : ident) (ofs : Z) : bool :=
  match ce ! tid with
  | Some co =>
      complete_members ce (co_members co) &&
      match co_su co, field_offset ce fid (co_members co) with
      | Struct, OK (z, Full) => Z.eqb z ofs
      | _, _ => false
      end
  | None => false
  end.

Lemma check_fo_mhs_sound : forall ce tid fid ofs,
    check_fo_mhs ce tid fid ofs = true ->
    exists co, ce ! tid = Some co /\ co_su co = Struct /\
               complete_members ce (co_members co) = true /\
               field_offset ce fid (co_members co) = OK (ofs, Full).
Proof.
  intros ce tid fid ofs H.
  unfold check_fo_mhs in H.
  destruct (ce ! tid) as [co|] eqn:Eco; [| discriminate H].
  apply andb_prop in H. destruct H as [Hcomp H].
  destruct (co_su co) eqn:Esu; [| discriminate H].
  destruct (field_offset ce fid (co_members co)) as [[z [|]]|] eqn:Efo; try discriminate H.
  apply Z.eqb_eq in H; subst.
  exists co; repeat split; assumption.
Qed.

Definition mario_hitbox_cenv (ce : composite_env) : Prop :=
  (* `MarioState` in `mario.prog` / `object_list_processor.prog` *)
  (exists co, ce ! mario._MarioState = Some co /\ co_su co = Struct /\
    field_offset ce mario._flags (co_members co) = OK (MHS_MS_FLAGS_OFF, Full) /\
    field_offset ce mario._action (co_members co) = OK (MHS_MS_ACTION_OFF, Full) /\
    field_offset ce mario._invincTimer (co_members co) = OK (MHS_MS_INVINC_OFF, Full) /\
    field_offset ce mario._angleVel (co_members co) = OK (MHS_MS_ANGLEVEL_OFF, Full) /\
    field_offset ce mario._pos (co_members co) = OK (MHS_MS_POS_OFF, Full) /\
    field_offset ce mario._vel (co_members co) = OK (MHS_MS_VEL_OFF, Full) /\
    field_offset ce mario._marioObj (co_members co) = OK (MHS_MS_MARIOOBJ_OFF, Full) /\
    field_offset ce mario._marioBodyState (co_members co) = OK (MHS_MS_BODYSTATE_OFF, Full) /\
    field_offset ce mario._fadeWarpOpacity (co_members co) = OK (MHS_MS_FADEWARP_OFF, Full) /\
    field_offset ce mario._capTimer (co_members co) = OK (MHS_MS_CAPTIMER_OFF, Full) /\
    sizeof ce (Tstruct mario._MarioState noattr) = MHS_MS_SIZE) /\
  (* `Object` *)
  (exists co, ce ! mario._Object = Some co /\ co_su co = Struct /\
    field_offset ce mario._header (co_members co) = OK (MHS_OBJ_HEADER_OFF, Full) /\
    field_offset ce mario._rawData (co_members co) = OK (MHS_OBJ_RAWDATA_OFF, Full) /\
    field_offset ce mario._hitboxRadius (co_members co) = OK (MHS_OBJ_HRAD_OFF, Full) /\
    field_offset ce mario._hitboxHeight (co_members co) = OK (MHS_OBJ_HHEIGHT_OFF, Full) /\
    field_offset ce mario._hitboxDownOffset (co_members co) = OK (MHS_OBJ_HDOWN_OFF, Full)) /\
  (* `ObjectNode`, `GraphNodeObject`, `GraphNode` *)
  (exists co, ce ! mario._ObjectNode = Some co /\ co_su co = Struct /\
    field_offset ce mario._gfx (co_members co) = OK (0, Full)) /\
  (exists co, ce ! mario._GraphNodeObject = Some co /\ co_su co = Struct /\
    field_offset ce mario._node (co_members co) = OK (0, Full) /\
    field_offset ce mario._pos (co_members co) = OK (MHS_OBJ_GFX_POS_OFF, Full) /\
    field_offset ce mario._angle (co_members co) = OK (MHS_OBJ_GFX_ANGLE_OFF, Full)) /\
  (exists co, ce ! mario._GraphNode = Some co /\ co_su co = Struct /\
    field_offset ce mario._flags (co_members co) = OK (MHS_OBJ_GFX_FLAGS_OFF, Full)) /\
  (* `MarioBodyState` *)
  (exists co, ce ! mario._MarioBodyState = Some co /\ co_su co = Struct /\
    field_offset ce mario._capState (co_members co) = OK (MHS_MBS_CAPSTATE_OFF, Full) /\
    field_offset ce mario._handState (co_members co) = OK (MHS_MBS_HANDSTATE_OFF, Full) /\
    field_offset ce mario._modelState (co_members co) = OK (MHS_MBS_MODELSTATE_OFF, Full)) /\
  (* `rawData` union `__727` in `object_list_processor.prog` *)
  (exists co, ce ! object_list_processor.__727 = Some co /\ co_su co = Union /\
    union_field_offset ce object_list_processor._asF32 (co_members co) = OK (0, Full) /\
    union_field_offset ce object_list_processor._asS32 (co_members co) = OK (0, Full)).

(* Identical identifier strings across `mario`, `object_list_processor`, `behavior_script` *)
Lemma mhs_idents_eq :
  object_list_processor._MarioState = mario._MarioState /\
  object_list_processor._Object = mario._Object /\
  object_list_processor._ObjectNode = mario._ObjectNode /\
  object_list_processor._GraphNodeObject = mario._GraphNodeObject /\
  object_list_processor._pos = mario._pos /\
  object_list_processor._vel = mario._vel /\
  object_list_processor._angleVel = mario._angleVel /\
  object_list_processor._header = mario._header /\
  object_list_processor._rawData = mario._rawData /\
  object_list_processor._gfx = mario._gfx /\
  object_list_processor._angle = mario._angle /\
  behavior_script._Object = mario._Object /\
  behavior_script._hitboxRadius = mario._hitboxRadius /\
  behavior_script._hitboxHeight = mario._hitboxHeight /\
  behavior_script._hitboxDownOffset = mario._hitboxDownOffset.
Proof. repeat split; reflexivity. Qed.

Lemma union_field_offset_full_indep :
  forall ce1 ce2 id ml z,
    union_field_offset ce1 id ml = OK (z, Full) ->
    union_field_offset ce2 id ml = OK (z, Full).
Proof.
  intros ce1 ce2 id ml z.
  assert (Halign0 : forall a, a > 0 -> align 0 a = 0).
  { intros a Ha. unfold align. rewrite Z.add_0_l, Z.div_small by lia. lia. }
  induction ml as [|[id0 ty0|id0 sz0 sg0 w0] ml IH];
    cbn [union_field_offset name_member]; intro H.
  - discriminate H.
  - destruct (ident_eq id id0).
    + cbn [layout_field] in *.
      rewrite (Halign0 (bitalignof ce1 ty0) ltac:(unfold bitalignof; pose proof (alignof_pos ce1 ty0); lia)) in H.
      rewrite (Halign0 (bitalignof ce2 ty0) ltac:(unfold bitalignof; pose proof (alignof_pos ce2 ty0); lia)).
      exact H.
    + exact (IH H).
  - destruct (ident_eq id id0).
    + cbn [layout_field] in H.
      destruct (zle _ _); [discriminate H |].
      destruct (zlt _ _); [discriminate H |].
      destruct (zle _ _); discriminate H.
    + exact (IH H).
Qed.

Theorem jrb_linked_core_has_mario_hitbox_cenv :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    mario_hitbox_cenv (genv_cenv (globalenv lp)).
Proof.
  intros lp Hcore.
  pose proof (JRBLinkCore.jrb_core_LO_mario lp Hcore) as Hlo_m.
  pose proof (JRBLinkCore.jrb_core_LO_object_list_processor lp Hcore) as Hlo_o.
  assert (Hce_m : forall id co,
      (prog_comp_env mario.prog) ! id = Some co ->
      (genv_cenv (globalenv lp)) ! id = Some co).
  { intros id co H. exact (JRBLinkCore.linkorder_genv_cenv_extends lp mario.prog id co Hlo_m H). }
  assert (Hce_o : forall id co,
      (prog_comp_env object_list_processor.prog) ! id = Some co ->
      (genv_cenv (globalenv lp)) ! id = Some co).
  { intros id co H. exact (JRBLinkCore.linkorder_genv_cenv_extends lp object_list_processor.prog id co Hlo_o H). }
  assert (Hfo_m : forall tid fid ofs,
      check_fo_mhs (prog_comp_env mario.prog) tid fid ofs = true ->
      exists co, (genv_cenv (globalenv lp)) ! tid = Some co /\ co_su co = Struct /\
                 field_offset (genv_cenv (globalenv lp)) fid (co_members co) = OK (ofs, Full)).
  { intros tid fid ofs Hchk.
    destruct (check_fo_mhs_sound _ _ _ _ Hchk) as (co & Hco & Hsu & Hcomp & Hfo).
    exists co; repeat split; [exact (Hce_m _ _ Hco) | exact Hsu |].
    rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp mario.prog fid (co_members co) Hlo_m Hcomp).
    exact Hfo. }
  (* 1. MarioState *)
  destruct (Hfo_m mario._MarioState mario._flags MHS_MS_FLAGS_OFF ltac:(vm_compute; reflexivity)) as (co_ms & Hms & Hms_su & Hms_fl).
  destruct (Hfo_m mario._MarioState mario._action MHS_MS_ACTION_OFF ltac:(vm_compute; reflexivity)) as (? & E & _ & Hms_ac); rewrite Hms in E; injection E; intros; subst; clear E.
  destruct (Hfo_m mario._MarioState mario._invincTimer MHS_MS_INVINC_OFF ltac:(vm_compute; reflexivity)) as (? & E & _ & Hms_in); rewrite Hms in E; injection E; intros; subst; clear E.
  destruct (Hfo_m mario._MarioState mario._angleVel MHS_MS_ANGLEVEL_OFF ltac:(vm_compute; reflexivity)) as (? & E & _ & Hms_av); rewrite Hms in E; injection E; intros; subst; clear E.
  destruct (Hfo_m mario._MarioState mario._pos MHS_MS_POS_OFF ltac:(vm_compute; reflexivity)) as (? & E & _ & Hms_po); rewrite Hms in E; injection E; intros; subst; clear E.
  destruct (Hfo_m mario._MarioState mario._vel MHS_MS_VEL_OFF ltac:(vm_compute; reflexivity)) as (? & E & _ & Hms_ve); rewrite Hms in E; injection E; intros; subst; clear E.
  destruct (Hfo_m mario._MarioState mario._marioObj MHS_MS_MARIOOBJ_OFF ltac:(vm_compute; reflexivity)) as (? & E & _ & Hms_mo); rewrite Hms in E; injection E; intros; subst; clear E.
  destruct (Hfo_m mario._MarioState mario._marioBodyState MHS_MS_BODYSTATE_OFF ltac:(vm_compute; reflexivity)) as (? & E & _ & Hms_bs); rewrite Hms in E; injection E; intros; subst; clear E.
  destruct (Hfo_m mario._MarioState mario._fadeWarpOpacity MHS_MS_FADEWARP_OFF ltac:(vm_compute; reflexivity)) as (? & E & _ & Hms_fw); rewrite Hms in E; injection E; intros; subst; clear E.
  destruct (Hfo_m mario._MarioState mario._capTimer MHS_MS_CAPTIMER_OFF ltac:(vm_compute; reflexivity)) as (? & E & _ & Hms_ct); rewrite Hms in E; injection E; intros; subst; clear E.
  assert (Hms_sz : sizeof (genv_cenv (globalenv lp)) (Tstruct mario._MarioState noattr) = MHS_MS_SIZE).
  { cbn [sizeof]. rewrite Hms.
    assert (Hco_src : exists co0, (prog_comp_env mario.prog) ! mario._MarioState = Some co0 /\ co_sizeof co0 = MHS_MS_SIZE).
    { assert (Hc : match (prog_comp_env mario.prog) ! mario._MarioState with Some c => Z.eqb (co_sizeof c) MHS_MS_SIZE | None => false end = true) by (vm_compute; reflexivity).
      destruct ((prog_comp_env mario.prog) ! mario._MarioState) as [c|] eqn:Ec; [| discriminate Hc].
      apply Z.eqb_eq in Hc. exists c; split; [reflexivity | exact Hc]. }
    destruct Hco_src as (c0 & Ec0 & Hsz0).
    pose proof (Hce_m _ _ Ec0) as Ec0_lp.
    rewrite Hms in Ec0_lp. injection Ec0_lp; intros; subst. exact Hsz0. }
  (* 2. Object *)
  destruct (Hfo_m mario._Object mario._header MHS_OBJ_HEADER_OFF ltac:(vm_compute; reflexivity)) as (co_ob & Hob & Hob_su & Hob_hd).
  destruct (Hfo_m mario._Object mario._rawData MHS_OBJ_RAWDATA_OFF ltac:(vm_compute; reflexivity)) as (? & E & _ & Hob_rw); rewrite Hob in E; injection E; intros; subst; clear E.
  destruct (Hfo_m mario._Object mario._hitboxRadius MHS_OBJ_HRAD_OFF ltac:(vm_compute; reflexivity)) as (? & E & _ & Hob_hr); rewrite Hob in E; injection E; intros; subst; clear E.
  destruct (Hfo_m mario._Object mario._hitboxHeight MHS_OBJ_HHEIGHT_OFF ltac:(vm_compute; reflexivity)) as (? & E & _ & Hob_hh); rewrite Hob in E; injection E; intros; subst; clear E.
  destruct (Hfo_m mario._Object mario._hitboxDownOffset MHS_OBJ_HDOWN_OFF ltac:(vm_compute; reflexivity)) as (? & E & _ & Hob_hdo); rewrite Hob in E; injection E; intros; subst; clear E.
  (* 3. ObjectNode, GraphNodeObject, GraphNode, MarioBodyState *)
  destruct (Hfo_m mario._ObjectNode mario._gfx 0 ltac:(vm_compute; reflexivity)) as (co_on & Hon & Hon_su & Hon_gfx).
  destruct (Hfo_m mario._GraphNodeObject mario._node 0 ltac:(vm_compute; reflexivity)) as (co_go & Hgo & Hgo_su & Hgo_nd).
  destruct (Hfo_m mario._GraphNodeObject mario._pos MHS_OBJ_GFX_POS_OFF ltac:(vm_compute; reflexivity)) as (? & E & _ & Hgo_po); rewrite Hgo in E; injection E; intros; subst; clear E.
  destruct (Hfo_m mario._GraphNodeObject mario._angle MHS_OBJ_GFX_ANGLE_OFF ltac:(vm_compute; reflexivity)) as (? & E & _ & Hgo_an); rewrite Hgo in E; injection E; intros; subst; clear E.
  destruct (Hfo_m mario._GraphNode mario._flags MHS_OBJ_GFX_FLAGS_OFF ltac:(vm_compute; reflexivity)) as (co_gn & Hgn & Hgn_su & Hgn_fl).
  destruct (Hfo_m mario._MarioBodyState mario._capState MHS_MBS_CAPSTATE_OFF ltac:(vm_compute; reflexivity)) as (co_bs & Hbs & Hbs_su & Hbs_cs).
  destruct (Hfo_m mario._MarioBodyState mario._handState MHS_MBS_HANDSTATE_OFF ltac:(vm_compute; reflexivity)) as (? & E & _ & Hbs_hs); rewrite Hbs in E; injection E; intros; subst; clear E.
  destruct (Hfo_m mario._MarioBodyState mario._modelState MHS_MBS_MODELSTATE_OFF ltac:(vm_compute; reflexivity)) as (? & E & _ & Hbs_ms); rewrite Hbs in E; injection E; intros; subst; clear E.
  (* 4. Union __727 in object_list_processor *)
  assert (Hu727 : exists co, (genv_cenv (globalenv lp)) ! object_list_processor.__727 = Some co /\ co_su co = Union /\
      union_field_offset (genv_cenv (globalenv lp)) object_list_processor._asF32 (co_members co) = OK (0, Full) /\
      union_field_offset (genv_cenv (globalenv lp)) object_list_processor._asS32 (co_members co) = OK (0, Full)).
  { assert (Hu : match (prog_comp_env object_list_processor.prog) ! object_list_processor.__727 with
                 | Some co =>
                     match co_su co,
                           union_field_offset (prog_comp_env object_list_processor.prog) object_list_processor._asF32 (co_members co),
                           union_field_offset (prog_comp_env object_list_processor.prog) object_list_processor._asS32 (co_members co) with
                     | Union, OK (0, Full), OK (0, Full) => true
                     | _, _, _ => false
                     end
                 | None => false
                 end = true) by (vm_compute; reflexivity).
    destruct ((prog_comp_env object_list_processor.prog) ! object_list_processor.__727) as [co|] eqn:Eco; [| discriminate Hu].
    destruct (co_su co) eqn:Esu; [discriminate Hu |].
    destruct (union_field_offset (prog_comp_env object_list_processor.prog) object_list_processor._asF32 (co_members co)) as [[z1 bf1]|] eqn:Ef1; [| discriminate Hu].
    destruct z1; [| discriminate Hu | discriminate Hu].
    destruct bf1; [| discriminate Hu].
    destruct (union_field_offset (prog_comp_env object_list_processor.prog) object_list_processor._asS32 (co_members co)) as [[z2 bf2]|] eqn:Ef2; [| discriminate Hu].
    destruct z2; [| discriminate Hu | discriminate Hu].
    destruct bf2; [| discriminate Hu].
    exists co; repeat split;
    [ exact (Hce_o _ _ Eco)
    | exact Esu
    | exact (union_field_offset_full_indep _ _ _ _ _ Ef1)
    | exact (union_field_offset_full_indep _ _ _ _ _ Ef2) ]. }
  split; [eexists; repeat split; eassumption |].
  split; [eexists; repeat split; eassumption |].
  split; [eexists; repeat split; eassumption |].
  split; [eexists; repeat split; eassumption |].
  split; [eexists; repeat split; eassumption |].
  split; [eexists; repeat split; eassumption |].
  exact Hu727.
Qed.

Local Ltac resolve_fn_mhs Hlo :=
  eapply SymbolicLinking.linkorder_resolves_funct; [exact Hlo | vm_compute; reflexivity].

Local Ltac resolve_sym_mhs p Hlo id :=
  destruct ((prog_defmap p) ! id) as [gd|] eqn:E_sym;
  [ exact (SymbolicLinking.linkorder_resolves_symbol _ p id gd Hlo E_sym)
  | vm_compute in E_sym; discriminate E_sym ].

Theorem linked_core_preserves_mario_hitbox_sync :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    linkorder mario.prog lp /\
    linkorder object_list_processor.prog lp /\
    linkorder behavior_script.prog lp /\
    linkorder behavior_data.prog lp /\
    linkorder object_collision.prog lp /\
    mario_hitbox_cenv (genv_cenv (globalenv lp)) /\
    (* Symbols *)
    (exists b, Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) object_list_processor._gMarioObject = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) behavior_script._gCurBhvCommand = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) mario._gMarioState = Some b) /\
    (exists b, Genv.find_symbol (globalenv lp) behavior_data._bhvMario = Some b) /\
    (* Internal functions *)
    (exists b, Genv.find_symbol (globalenv lp) object_list_processor._copy_mario_state_to_object = Some b /\
               Genv.find_funct (globalenv lp) (Vptr b Ptrofs.zero) = Some (Internal object_list_processor.f_copy_mario_state_to_object)) /\
    (exists b, Genv.find_symbol (globalenv lp) mario._mario_update_hitbox_and_cap_model = Some b /\
               Genv.find_funct (globalenv lp) (Vptr b Ptrofs.zero) = Some (Internal mario.f_mario_update_hitbox_and_cap_model)) /\
    (exists b, Genv.find_symbol (globalenv lp) mario._update_and_return_cap_flags = Some b /\
               Genv.find_funct (globalenv lp) (Vptr b Ptrofs.zero) = Some (Internal mario.f_update_and_return_cap_flags)) /\
    (exists b, Genv.find_symbol (globalenv lp) behavior_script._bhv_cmd_set_hitbox = Some b /\
               Genv.find_funct (globalenv lp) (Vptr b Ptrofs.zero) = Some (Internal behavior_script.f_bhv_cmd_set_hitbox)) /\
    (exists b, Genv.find_symbol (globalenv lp) object_collision._detect_object_hitbox_overlap = Some b /\
               Genv.find_funct (globalenv lp) (Vptr b Ptrofs.zero) = Some (Internal object_collision.f_detect_object_hitbox_overlap)).
Proof.
  intros lp Hcore.
  pose proof (JRBLinkCore.jrb_core_LO_mario lp Hcore) as Hlo_m.
  pose proof (JRBLinkCore.jrb_core_LO_object_list_processor lp Hcore) as Hlo_o.
  pose proof (JRBLinkCore.jrb_core_LO_behavior_script lp Hcore) as Hlo_bs.
  pose proof (JRBLinkCore.jrb_core_LO_behavior_data lp Hcore) as Hlo_bd.
  pose proof (JRBLinkCore.jrb_core_LO_object_collision lp Hcore) as Hlo_oc.
  split; [exact Hlo_m |].
  split; [exact Hlo_o |].
  split; [exact Hlo_bs |].
  split; [exact Hlo_bd |].
  split; [exact Hlo_oc |].
  split; [exact (jrb_linked_core_has_mario_hitbox_cenv lp Hcore) |].
  split; [resolve_sym_mhs object_list_processor.prog Hlo_o object_list_processor._gCurrentObject |].
  split; [resolve_sym_mhs object_list_processor.prog Hlo_o object_list_processor._gMarioObject |].
  split; [resolve_sym_mhs object_list_processor.prog Hlo_o object_list_processor._gMarioStates |].
  split; [resolve_sym_mhs behavior_script.prog Hlo_bs behavior_script._gCurBhvCommand |].
  split; [resolve_sym_mhs mario.prog Hlo_m mario._gMarioState |].
  split; [resolve_sym_mhs behavior_data.prog Hlo_bd behavior_data._bhvMario |].
  split; [resolve_fn_mhs Hlo_o |].
  split; [resolve_fn_mhs Hlo_m |].
  split; [resolve_fn_mhs Hlo_m |].
  split; [resolve_fn_mhs Hlo_bs |].
  resolve_fn_mhs Hlo_oc.
Qed.

(* ======================================================================= *)
(* 2. `bhvMario` Initial Hitbox (`37.0f`, `160.0f`, `0.0f`) &              *)
(*    9-TU Hitbox-Field Immutability Audit                                 *)
(* ======================================================================= *)

Theorem bhv_mario_set_hitbox_pinned :
  nth_error (gvar_init behavior_data.v_bhvMario) 4 = Some (Init_int32 (Int.repr c_BHV_SET_HITBOX_OPCODE)) /\
  nth_error (gvar_init behavior_data.v_bhvMario) 5 = Some (Init_int32 (Int.repr c_BHV_MARIO_HITBOX_ARG)) /\
  nth_error (gvar_init behavior_data.v_bhvMario) 10 = Some (Init_addrof behavior_data._bhv_mario_update (Ptrofs.repr 0)) /\
  Z.shiftr c_BHV_MARIO_HITBOX_ARG 16 = 37 /\
  Z.land c_BHV_MARIO_HITBOX_ARG 65535 = 160.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** **FULL `eval_funcall` on `behavior_script.f_bhv_cmd_set_hitbox` for `bhvMario`**:
    Inside ANY `JRBLinkCore.jrb_linked_core lp`, executing `bhv_cmd_set_hitbox`
    with `gCurBhvCommand` at `bhvMario[4]` (whose argument word is `2424992 =
    (37 << 16) | 160`) writes:
    - `gCurrentObject->hitboxRadius = 37.0f` (`MARIO_RADIUS_F32`) at `@504`;
    - `gCurrentObject->hitboxHeight = 160.0f` (`MARIO_HEIGHT_NORMAL_F32`) at `@508`;
    - preserves `gCurrentObject->hitboxDownOffset` (`@520`), `MarioState`, `gSaveBuffer`,
      and every byte outside `(b_obj, 504..512)` and `b_curcmd`! *)
Theorem op_bhv_cmd_set_hitbox_mario_exec :
  forall lp m b_curcmd b_curobj b_bhv ofs_cmd b_obj tr m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) behavior_script._gCurBhvCommand = Some b_curcmd ->
    Genv.find_symbol (globalenv lp) behavior_script._gCurrentObject = Some b_curobj ->
    b_obj <> b_curcmd -> b_obj <> b_curobj -> b_obj <> b_bhv -> b_curcmd <> b_bhv ->
    0 <= Ptrofs.unsigned ofs_cmd + 8 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m b_curcmd 0 = Some (Vptr b_bhv ofs_cmd) ->
    Mem.load Mint32 m b_bhv (Ptrofs.unsigned ofs_cmd + 4) = Some (Vint (Int.repr c_BHV_MARIO_HITBOX_ARG)) ->
    Mem.load Mint32 m b_curobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal behavior_script.f_bhv_cmd_set_hitbox) nil tr m' vres ->
    tr = E0 /\
    vres = Vint Int.zero /\
    Mem.load Mfloat32 m' b_obj OpGoalSpec.OBJ_HRAD_OFF = Some (Vsingle MARIO_RADIUS_F32) /\
    Mem.load Mfloat32 m' b_obj OpGoalSpec.OBJ_HHEIGHT_OFF = Some (Vsingle MARIO_HEIGHT_NORMAL_F32) /\
    Mem.unchanged_on
      (fun b o => (b <> b_obj /\ b <> b_curcmd) \/ (b = b_obj /\ (o < 504 \/ 512 <= o))) m m'.
Proof.
  intros lp m b_curcmd b_curobj b_bhv ofs_cmd b_obj tr m' vres
         Hcore Hsym_cmd Hsym_obj Hne1 Hne2 Hne3 Hne4 Hofs_bd Hld_cmd Hld_arg Hld_obj Hfun.
  destruct (jrb_linked_core_has_mario_hitbox_cenv lp Hcore) as (_ & Hob & _).
  destruct Hob as (co_ob & Hco_ob & Hsu_ob & _ & _ & Hfo_hr & Hfo_hh & _).
  destruct mhs_idents_eq as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hid_O & Hid_hr & Hid_hh & _).
  rewrite <- Hid_O in Hco_ob. rewrite <- Hid_hr in Hfo_hr. rewrite <- Hid_hh in Hfo_hh.
  inv Hfun.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [fn_vars fn_params fn_temps behavior_script.f_bhv_cmd_set_hitbox] in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps] in Hb; injection Hb as <- end.
  match goal with Hfr : Mem.free_list _ _ = Some _ |- _ =>
    cbn [blocks_of_env PTree.elements PTree.xelements map Mem.free_list] in Hfr;
    injection Hfr as <- end.
  cbn [fn_body behavior_script.f_bhv_cmd_set_hitbox] in *.
  (* Helper to split top-level Ssequence when left side only does Sset / Sassign *)
  Ltac step_seq_normal :=
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence ?s1 _) _ _ _ _ |- _ =>
      inv Hsq; [|
        match goal with Hs : exec_stmt _ _ _ _ _ s1 _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
          repeat (match goal with
                  | Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hx
                  | Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx; try congruence
                  | Hx : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hx; try congruence
                  end); try congruence end] end.
  (* 1. `_t'6 = gCurBhvCommand; _t'7 = *(_t'6 + 1); _radius = (s16)((s16)(_t'7 >> 16))` *)
  step_seq_normal.
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset behavior_script._t'6 _) _) _ _ _ Out_normal |- _ =>
    inv Hs; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset behavior_script._t'6 _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Evar behavior_script._gCurBhvCommand _) _ |- _ =>
    inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
    inv_deref_any; rewrite Hsym_cmd in *;
    match goal with E : Some b_curcmd = Some _ |- _ => subst_rhs E end;
    rewrite Ptrofs.unsigned_zero in *; rewrite Hld_cmd in *;
    match goal with E : Some (Vptr b_bhv ofs_cmd) = Some _ |- _ => subst_rhs E end end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset behavior_script._t'7 _) _) _ _ _ Out_normal |- _ =>
    inv Hs; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset behavior_script._t'7 _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd _ _ _) _) _ |- _ => inv He end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv Hb; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar behavior_script._t'6 _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  resolve_temp_lookup.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
    inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hop : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hop; rewrite mhs_sem_add_ptr_int in Hop;
    cbn [sizeof tuint] in Hop;
    rewrite mhs_ptrofs_of_ints_repr in Hop by (destruct mhs_int_signed_bounds as [Hmin Hmax]; lia);
    rewrite mhs_ptrofs_mul_repr in Hop by (rewrite mhs_ptrofs_max_unsigned; lia);
    rewrite Z.mul_1_r in Hop;
    subst_rhs2 Hop end.
  inv_deref_any.
  rewrite (OpGoalSpec.op_ptrofs_add_unsigned ofs_cmd 4) in * by (pose proof (Ptrofs.unsigned_range ofs_cmd); rewrite mhs_ptrofs_max_unsigned in *; lia).
  rewrite Hld_arg in *.
  match goal with E : Some (Vint _) = Some _ |- _ => injection E; intros; subst end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset behavior_script._radius _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Ecast (Ecast (Ebinop Oshr _ _ _) _) _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    match goal with He2 : eval_expr _ _ _ _ (Ecast (Ebinop Oshr _ _ _) _) _ |- _ =>
      inv He2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Hsh : eval_expr _ _ _ _ (Ebinop Oshr _ _ _) _ |- _ =>
      inv Hsh; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar behavior_script._t'7 _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    resolve_temp_lookup;
    match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 16) _) _ |- _ =>
      inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Hop : sem_binary_operation _ Oshr _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hop; rewrite mhs_sem_shr_tuint_16 in Hop; injection Hop; intros; subst end;
    repeat match goal with Hca : sem_cast _ _ _ _ = Some _ |- _ =>
      cbn [typeof sem_cast classify_cast cast_int_int tuint tshort] in Hca; injection Hca; intros; subst end;
    rewrite mhs_bhv_mario_decode_radius in * end.
  (* 2. `_t'4 = gCurBhvCommand; _t'5 = *(_t'4 + 1); _height = (s16)((s16)(_t'5 & 65535))` *)
  step_seq_normal.
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset behavior_script._t'4 _) _) _ _ _ Out_normal |- _ =>
    inv Hs; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset behavior_script._t'4 _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Evar behavior_script._gCurBhvCommand _) _ |- _ =>
    inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
    inv_deref_any; rewrite Hsym_cmd in *;
    match goal with E : Some b_curcmd = Some _ |- _ => subst_rhs E end;
    rewrite Ptrofs.unsigned_zero in *; rewrite Hld_cmd in *;
    match goal with E : Some (Vptr b_bhv ofs_cmd) = Some _ |- _ => subst_rhs E end end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset behavior_script._t'5 _) _) _ _ _ Out_normal |- _ =>
    inv Hs; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset behavior_script._t'5 _) _ _ _ Out_normal |- _ => inv Hs end.
  lazymatch goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd _ _ _) _) _ |- _ =>
    inv He;
    match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end;
    match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
      inv Hb; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar behavior_script._t'4 _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    resolve_temp_lookup;
    match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
      inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Hop : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hop; rewrite mhs_sem_add_ptr_int in Hop;
      cbn [sizeof tuint] in Hop;
      rewrite mhs_ptrofs_of_ints_repr in Hop by (destruct mhs_int_signed_bounds as [Hmin Hmax]; lia);
      rewrite mhs_ptrofs_mul_repr in Hop by (rewrite mhs_ptrofs_max_unsigned; lia);
      rewrite Z.mul_1_r in Hop;
      subst_rhs2 Hop end;
    inv_deref_any;
    rewrite (OpGoalSpec.op_ptrofs_add_unsigned ofs_cmd 4) in * by (pose proof (Ptrofs.unsigned_range ofs_cmd); rewrite mhs_ptrofs_max_unsigned in *; lia);
    rewrite Hld_arg in *;
    match goal with E : Some (Vint _) = Some _ |- _ => injection E; intros; subst end end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset behavior_script._height _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Ecast (Ecast (Ebinop Oand _ _ _) _) _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
    match goal with He2 : eval_expr _ _ _ _ (Ecast (Ebinop Oand _ _ _) _) _ |- _ =>
      inv He2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Ha : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ =>
      inv Ha; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar behavior_script._t'5 _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    resolve_temp_lookup;
    match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 65535) _) _ |- _ =>
      inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Hop : sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hop; rewrite mhs_sem_and_tuint_tint in Hop; injection Hop; intros; subst end;
    repeat match goal with Hca : sem_cast _ _ _ _ = Some _ |- _ =>
      cbn [typeof sem_cast classify_cast cast_int_int tuint tshort] in Hca; injection Hca; intros; subst end;
    rewrite mhs_bhv_mario_decode_height in * end.
  (* 3. `_t'3 = gCurrentObject; _t'3->hitboxRadius = _radius` *)
  step_seq_normal.
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset behavior_script._t'3 _) _) _ _ _ Out_normal |- _ =>
    inv Hs; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset behavior_script._t'3 _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Evar behavior_script._gCurrentObject _) _ |- _ =>
    inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
    inv_deref_any; rewrite Hsym_obj in *;
    match goal with E : Some b_curobj = Some _ |- _ => subst_rhs E end;
    rewrite Ptrofs.unsigned_zero in *; rewrite Hld_obj in *;
    match goal with E : Some (Vptr b_obj Ptrofs.zero) = Some _ |- _ => subst_rhs E end end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ behavior_script._hitboxRadius _) _) _ _ _ Out_normal |- _ =>
    inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ behavior_script._hitboxRadius _) _ _ _ |- _ =>
    inv Hl; clean_typeof end.
  match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end.
  match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar behavior_script._t'3 _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  resolve_temp_lookup.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar behavior_script._radius _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  resolve_temp_lookup.
  repeat match goal with
  | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
  | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
  end.
  match goal with Hca : sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hca; rewrite mhs_sem_cast_short_f32_37 in Hca; injection Hca; intros; subst end.
  inv_assign_any.
  rewrite (mhs_ptrofs_zero_add MHS_OBJ_HRAD_OFF ltac:(unfold MHS_OBJ_HRAD_OFF; rewrite mhs_ptrofs_max_unsigned; lia)) in *.
  match goal with Hst : Mem.store Mfloat32 _ b_obj MHS_OBJ_HRAD_OFF (Vsingle MARIO_RADIUS_F32) = Some ?m1 |- _ =>
    rename Hst into Hst_hr end.
  pose proof (mhs_store_unchanged_outside_range _ _ _ _ _ _
    (fun b o => (b <> b_obj /\ b <> b_curcmd) \/ (b = b_obj /\ (o < 504 \/ 512 <= o)))
    Hst_hr ltac:(intros o [[Hno _] | [_ Ho]]; [contradiction | unfold MHS_OBJ_HRAD_OFF; cbn [size_chunk]; lia])) as Hunc1.
  (* 4. `_t'2 = gCurrentObject; _t'2->hitboxHeight = _height` *)
  step_seq_normal.
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset behavior_script._t'2 _) _) _ _ _ Out_normal |- _ =>
    inv Hs; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset behavior_script._t'2 _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Evar behavior_script._gCurrentObject _) _ |- _ =>
    inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
    inv_deref_any; rewrite Hsym_obj in *;
    match goal with E : Some b_curobj = Some _ |- _ => subst_rhs E end;
    rewrite Ptrofs.unsigned_zero in *;
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_hr Mint32 b_curobj 0 (or_introl (not_eq_sym Hne2))) in *;
    rewrite Hld_obj in *;
    match goal with E : Some (Vptr b_obj Ptrofs.zero) = Some _ |- _ => subst_rhs E end end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ behavior_script._hitboxHeight _) _) _ _ _ Out_normal |- _ =>
    inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ behavior_script._hitboxHeight _) _ _ _ |- _ =>
    inv Hl; clean_typeof end.
  match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end.
  match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar behavior_script._t'2 _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  resolve_temp_lookup.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar behavior_script._height _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  resolve_temp_lookup.
  repeat match goal with
  | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
  | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
  end.
  match goal with Hca : sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hca; rewrite mhs_sem_cast_short_f32_160 in Hca; injection Hca; intros; subst end.
  inv_assign_any.
  rewrite (mhs_ptrofs_zero_add MHS_OBJ_HHEIGHT_OFF ltac:(unfold MHS_OBJ_HHEIGHT_OFF; rewrite mhs_ptrofs_max_unsigned; lia)) in *.
  match goal with Hst : Mem.store Mfloat32 _ b_obj MHS_OBJ_HHEIGHT_OFF (Vsingle MARIO_HEIGHT_NORMAL_F32) = Some _ |- _ =>
    rename Hst into Hst_hh end.
  pose proof (mhs_store_unchanged_outside_range _ _ _ _ _ _
    (fun b o => (b <> b_obj /\ b <> b_curcmd) \/ (b = b_obj /\ (o < 504 \/ 512 <= o)))
    Hst_hh ltac:(intros o [[Hno _] | [_ Ho]]; [contradiction | unfold MHS_OBJ_HHEIGHT_OFF; cbn [size_chunk]; lia])) as Hunc2.
  (* 5. `_t'1 = gCurBhvCommand; gCurBhvCommand = _t'1 + 2; return 0` *)
  step_seq_normal.
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset behavior_script._t'1 _) _) _ _ _ Out_normal |- _ =>
    inv Hs; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset behavior_script._t'1 _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar behavior_script._gCurBhvCommand _) _) _ _ _ Out_normal |- _ =>
    inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar behavior_script._gCurBhvCommand _) _ _ _ |- _ =>
    inv Hl; [rewrite PTree.gempty in *; discriminate |] end.
  rewrite Hsym_cmd in *.
  match goal with E : Some b_curcmd = Some _ |- _ => subst_rhs E end.
  inv_assign_any.
  match goal with Hst : Mem.store Mint32 _ b_curcmd _ _ = Some _ |- _ => rename Hst into Hst_cmd end.
  pose proof (mhs_store_unchanged_outside_range _ _ _ _ _ _
    (fun b o => (b <> b_obj /\ b <> b_curcmd) \/ (b = b_obj /\ (o < 504 \/ 512 <= o)))
    Hst_cmd ltac:(intros o [[_ Hnc] | [Heq _]]; [contradiction | exfalso; exact (Hne1 (eq_sym Heq))])) as Hunc3.
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn (Some (Econst_int (Int.repr 0) tint))) _ _ _ _ |- _ => inv Hr end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 0) tint) _ |- _ =>
    inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ho : outcome_result_value _ _ _ _ |- _ =>
    cbn [outcome_result_value fn_return behavior_script.f_bhv_cmd_set_hitbox typeof] in Ho;
    destruct Ho as [_ Hca];
    change (sem_cast (Vint (Int.repr 0)) tint tint _) with (Some (Vint Int.zero)) in Hca;
    injection Hca; intros; subst end.
  repeat (rewrite E0_left || rewrite E0_right).
  split; [reflexivity | split; [reflexivity | split; [| split]]].
  - (* `hitboxRadius = 37.0f` *)
    unfold OpGoalSpec.OBJ_HRAD_OFF.
    erewrite Mem.load_store_other; [| exact Hst_cmd | left; exact Hne1].
    erewrite Mem.load_store_other; [| exact Hst_hh | right; left; unfold MHS_OBJ_HHEIGHT_OFF; cbn [size_chunk]; lia].
    exact (Mem.load_store_same _ _ _ _ _ _ Hst_hr).
  - (* `hitboxHeight = 160.0f` *)
    unfold OpGoalSpec.OBJ_HHEIGHT_OFF.
    erewrite Mem.load_store_other; [| exact Hst_cmd | left; exact Hne1].
    exact (Mem.load_store_same _ _ _ _ _ _ Hst_hh).
  - eapply Mem.unchanged_on_trans; [exact Hunc1 |].
    eapply Mem.unchanged_on_trans; [exact Hunc2 | exact Hunc3].
Qed.

(** **EXHAUSTIVE 9-TU HITBOX-FIELD IMMUTABILITY AUDIT (`mario_hitbox_radius_downoffset_immutable_audit`)**:
    Across ALL internal functions of `mario.prog`, `object_list_processor.prog`,
    and all 7 Mario action TUs (`stationary`, `moving`, `airborne`, `submerged`,
    `cutscene`, `automatic`, `object`):
    - **0** functions EVER assign to `_hitboxRadius`!
    - **0** functions EVER assign to `_hitboxDownOffset`!
    - **`mario_update_hitbox_and_cap_model`** is the **SOLE** function that
      assigns to `_hitboxHeight`! (`Closed under global context`!) *)
Definition is_field_write_lhs (fid : ident) (e : expr) : bool :=
  match e with
  | Efield _ f _ => Pos.eqb f fid
  | _ => false
  end.

Definition extract_internal_fns (p : program) : list (ident * function) :=
  flat_map (fun '(id, gd) =>
    match gd with
    | Gfun (Internal f) => [(id, f)]
    | _ => []
    end) (prog_defs p).

Definition all_mario_9tu_fns : list (ident * function) :=
  extract_internal_fns mario.prog ++
  extract_internal_fns object_list_processor.prog ++
  extract_internal_fns mario_actions_stationary.prog ++
  extract_internal_fns mario_actions_moving.prog ++
  extract_internal_fns mario_actions_airborne.prog ++
  extract_internal_fns mario_actions_submerged.prog ++
  extract_internal_fns mario_actions_cutscene.prog ++
  extract_internal_fns mario_actions_automatic.prog ++
  extract_internal_fns mario_actions_object.prog.

Theorem mario_hitbox_radius_downoffset_immutable_audit :
  forallb (fun '(_, f) => negb (OpActionClasses.has_assign_matching_s (is_field_write_lhs mario._hitboxRadius) (fn_body f)))
          all_mario_9tu_fns = true /\
  forallb (fun '(_, f) => negb (OpActionClasses.has_assign_matching_s (is_field_write_lhs mario._hitboxDownOffset) (fn_body f)))
          all_mario_9tu_fns = true /\
  map fst (filter (fun '(_, f) => OpActionClasses.has_assign_matching_s (is_field_write_lhs mario._hitboxHeight) (fn_body f))
                  all_mario_9tu_fns) = [mario._mario_update_hitbox_and_cap_model].
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ======================================================================= *)
(* 3. FULL `eval_funcall` on `object_list_processor.f_copy_mario_state_    *)
(*    to_object` Inside `JRBLinkCore.jrb_linked_core lp`                   *)
(* ======================================================================= *)

(* Generic helper: evaluating `gCurrentObject->rawData.asF32[idx]` lvalue *)
Lemma eval_lvalue_rawdata_asF32 :
  forall ge le m t_obj b_obj e_idx idx_z l ofs bf,
    mario_hitbox_cenv (genv_cenv ge) ->
    le ! t_obj = Some (Vptr b_obj Ptrofs.zero) ->
    typeof e_idx = tint ->
    (forall v, eval_expr ge empty_env le m e_idx v -> v = Vint (Int.repr idx_z)) ->
    0 <= idx_z < 80 ->
    eval_lvalue ge empty_env le m
      (Ederef
        (Ebinop Oadd
          (Efield
            (Efield
              (Ederef (Etempvar t_obj (tptr (Tstruct object_list_processor._Object noattr)))
                (Tstruct object_list_processor._Object noattr))
              object_list_processor._rawData (Tunion object_list_processor.__727 noattr))
            object_list_processor._asF32 (tarray tfloat 80))
          e_idx (tptr tfloat)) tfloat)
      l ofs bf ->
    l = b_obj /\ Ptrofs.unsigned ofs = MHS_OBJ_RAWDATA_OFF + 4 * idx_z /\ bf = Full.
Proof.
  intros ge le m t_obj b_obj e_idx idx_z l ofs bf Hce Htobj Hty_idx Heidx Hidx Hl.
  destruct Hce as (_ & Hob & _ & _ & _ & _ & Hu727).
  destruct Hob as (co_ob & Hco_ob & Hsu_ob & _ & Hfo_rw & _).
  destruct Hu727 as (co_u & Hco_u & Hsu_u & Hfo_f32 & _).
  destruct mhs_idents_eq as (_ & Hid_O & _ & _ & _ & _ & _ & _ & Hid_rw & _).
  rewrite <- Hid_O in Hco_ob. rewrite <- Hid_rw in Hfo_rw.
  inv Hl.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv Hb; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end] end.
  match goal with Hef : eval_expr _ _ _ _ (Efield (Efield _ _ _) _ _) _ |- _ =>
    inv Hef; inv_deref_any;
    match goal with Hlf : eval_lvalue _ _ _ _ (Efield (Efield _ _ _) _ _) _ _ _ |- _ =>
      inv Hlf; clean_typeof end end.
  match goal with H1 : (genv_cenv ge) ! object_list_processor.__727 = Some _ |- _ =>
    rewrite Hco_u in H1; injection H1; intros; subst end.
  match goal with H1 : union_field_offset _ _ _ = OK _ |- _ =>
    rewrite Hfo_f32 in H1; injection H1; intros; subst end.
  match goal with He2 : eval_expr _ _ _ _ (Efield (Ederef _ _) _ _) _ |- _ =>
    inv He2; inv_deref_any;
    match goal with Hl2 : eval_lvalue _ _ _ _ (Efield (Ederef _ _) _ _) _ _ _ |- _ =>
      inv Hl2; clean_typeof end end.
  match goal with H1 : (genv_cenv ge) ! object_list_processor._Object = Some _ |- _ =>
    rewrite Hco_ob in H1; injection H1; intros; subst end.
  match goal with H1 : field_offset _ _ _ = OK _ |- _ =>
    rewrite Hfo_rw in H1; injection H1; intros; subst end.
  match goal with He3 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
    inv He3; inv_deref_any;
    match goal with Hl3 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl3 end end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar t_obj _) _ |- _ =>
    inv Ht; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end] end.
  rewrite Htobj in *; match goal with E : Some (Vptr b_obj Ptrofs.zero) = Some _ |- _ => injection E; intros; subst end.
  (* Determine value of e_idx *)
  match goal with He_i : eval_expr _ _ _ _ e_idx ?v2 |- _ =>
    pose proof (Heidx _ He_i) as He_eq; rewrite He_eq in *; clear He_eq end.
  match goal with Hop : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hop; rewrite Hty_idx in Hop; rewrite mhs_sem_add_array_int in Hop;
    cbn [sizeof tfloat] in Hop;
    rewrite mhs_ptrofs_of_ints_repr in Hop by (destruct mhs_int_signed_bounds as [Hmin Hmax]; lia);
    rewrite mhs_ptrofs_mul_repr in Hop by (rewrite mhs_ptrofs_max_unsigned; lia);
    injection Hop; intros; subst end.
  repeat split.
  change (Ptrofs.repr 0) with Ptrofs.zero; rewrite !Ptrofs.add_zero_l, !Ptrofs.add_zero.
  change (match idx_z with 0 => 0 | Z.pos y1 => Z.pos y1~0~0 | Z.neg y2 => Z.neg y2~0~0 end) with (4 * idx_z).
  rewrite mhs_ptrofs_add_repr by (unfold MHS_OBJ_RAWDATA_OFF; rewrite mhs_ptrofs_max_unsigned; lia).
  apply Ptrofs.unsigned_repr. unfold MHS_OBJ_RAWDATA_OFF; rewrite mhs_ptrofs_max_unsigned; lia.
Qed.

(* Generic helper: evaluating `gCurrentObject->rawData.asS32[idx]` lvalue *)
Lemma eval_lvalue_rawdata_asS32 :
  forall ge le m t_obj b_obj e_idx idx_z l ofs bf,
    mario_hitbox_cenv (genv_cenv ge) ->
    le ! t_obj = Some (Vptr b_obj Ptrofs.zero) ->
    typeof e_idx = tint ->
    (forall v, eval_expr ge empty_env le m e_idx v -> v = Vint (Int.repr idx_z)) ->
    0 <= idx_z < 80 ->
    eval_lvalue ge empty_env le m
      (Ederef
        (Ebinop Oadd
          (Efield
            (Efield
              (Ederef (Etempvar t_obj (tptr (Tstruct object_list_processor._Object noattr)))
                (Tstruct object_list_processor._Object noattr))
              object_list_processor._rawData (Tunion object_list_processor.__727 noattr))
            object_list_processor._asS32 (tarray tint 80))
          e_idx (tptr tint)) tint)
      l ofs bf ->
    l = b_obj /\ Ptrofs.unsigned ofs = MHS_OBJ_RAWDATA_OFF + 4 * idx_z /\ bf = Full.
Proof.
  intros ge le m t_obj b_obj e_idx idx_z l ofs bf Hce Htobj Hty_idx Heidx Hidx Hl.
  destruct Hce as (_ & Hob & _ & _ & _ & _ & Hu727).
  destruct Hob as (co_ob & Hco_ob & Hsu_ob & _ & Hfo_rw & _).
  destruct Hu727 as (co_u & Hco_u & Hsu_u & _ & Hfo_s32).
  destruct mhs_idents_eq as (_ & Hid_O & _ & _ & _ & _ & _ & _ & Hid_rw & _).
  rewrite <- Hid_O in Hco_ob. rewrite <- Hid_rw in Hfo_rw.
  inv Hl.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv Hb; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end] end.
  match goal with Hef : eval_expr _ _ _ _ (Efield (Efield _ _ _) _ _) _ |- _ =>
    inv Hef; inv_deref_any;
    match goal with Hlf : eval_lvalue _ _ _ _ (Efield (Efield _ _ _) _ _) _ _ _ |- _ =>
      inv Hlf; clean_typeof end end.
  match goal with H1 : (genv_cenv ge) ! object_list_processor.__727 = Some _ |- _ =>
    rewrite Hco_u in H1; injection H1; intros; subst end.
  match goal with H1 : union_field_offset _ _ _ = OK _ |- _ =>
    rewrite Hfo_s32 in H1; injection H1; intros; subst end.
  match goal with He2 : eval_expr _ _ _ _ (Efield (Ederef _ _) _ _) _ |- _ =>
    inv He2; inv_deref_any;
    match goal with Hl2 : eval_lvalue _ _ _ _ (Efield (Ederef _ _) _ _) _ _ _ |- _ =>
      inv Hl2; clean_typeof end end.
  match goal with H1 : (genv_cenv ge) ! object_list_processor._Object = Some _ |- _ =>
    rewrite Hco_ob in H1; injection H1; intros; subst end.
  match goal with H1 : field_offset _ _ _ = OK _ |- _ =>
    rewrite Hfo_rw in H1; injection H1; intros; subst end.
  match goal with He3 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
    inv He3; inv_deref_any;
    match goal with Hl3 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl3 end end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar t_obj _) _ |- _ =>
    inv Ht; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end] end.
  rewrite Htobj in *; match goal with E : Some (Vptr b_obj Ptrofs.zero) = Some _ |- _ => injection E; intros; subst end.
  match goal with He_i : eval_expr _ _ _ _ e_idx ?v2 |- _ =>
    pose proof (Heidx _ He_i) as He_eq; rewrite He_eq in *; clear He_eq end.
  match goal with Hop : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hop; rewrite Hty_idx in Hop; rewrite mhs_sem_add_array_int in Hop;
    cbn [sizeof tint] in Hop;
    rewrite mhs_ptrofs_of_ints_repr in Hop by (destruct mhs_int_signed_bounds as [Hmin Hmax]; lia);
    rewrite mhs_ptrofs_mul_repr in Hop by (rewrite mhs_ptrofs_max_unsigned; lia);
    injection Hop; intros; subst end.
  repeat split.
  change (Ptrofs.repr 0) with Ptrofs.zero; rewrite !Ptrofs.add_zero_l, !Ptrofs.add_zero.
  change (match idx_z with 0 => 0 | Z.pos y1 => Z.pos y1~0~0 | Z.neg y2 => Z.neg y2~0~0 end) with (4 * idx_z).
  rewrite mhs_ptrofs_add_repr by (unfold MHS_OBJ_RAWDATA_OFF; rewrite mhs_ptrofs_max_unsigned; lia).
  apply Ptrofs.unsigned_repr. unfold MHS_OBJ_RAWDATA_OFF; rewrite mhs_ptrofs_max_unsigned; lia.
Qed.

(* Helper: evaluating `gMarioStates[0].pos[c]` *)
Lemma eval_gMarioStates0_pos_c :
  forall ge le m b_ms c p_c v,
    mario_hitbox_cenv (genv_cenv ge) ->
    Genv.find_symbol ge object_list_processor._gMarioStates = Some b_ms ->
    le ! object_list_processor._i = Some (Vint Int.zero) ->
    0 <= c < 3 ->
    Mem.load Mfloat32 m b_ms (MHS_MS_POS_OFF + 4 * c) = Some (Vsingle p_c) ->
    eval_expr ge empty_env le m
      (Ederef
        (Ebinop Oadd
          (Efield
            (Ederef
              (Ebinop Oadd
                (Evar object_list_processor._gMarioStates (tarray (Tstruct object_list_processor._MarioState noattr) 0))
                (Etempvar object_list_processor._i tint)
                (tptr (Tstruct object_list_processor._MarioState noattr)))
              (Tstruct object_list_processor._MarioState noattr))
            object_list_processor._pos (tarray tfloat 3))
          (Econst_int (Int.repr c) tint) (tptr tfloat)) tfloat) v ->
    v = Vsingle p_c.
Proof.
  intros ge le m b_ms c p_c v Hce Hsym_ms Hi Hc Hld He.
  destruct Hce as (Hms & _).
  destruct Hms as (co_ms & Hco_ms & Hsu_ms & _ & _ & _ & _ & Hfo_po & _ & _ & _ & _ & _ & Hsz_ms).
  destruct mhs_idents_eq as (Hid_MS & _ & _ & _ & Hid_po & _).
  rewrite <- Hid_MS in Hco_ms, Hsz_ms. rewrite <- Hid_po in Hfo_po.
  inv He.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd (Efield _ _ _) _ _) _ |- _ =>
    inv Hb; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end] end.
  match goal with Hef : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
    inv Hef; inv_deref_any;
    match goal with Hlf : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
      inv Hlf; clean_typeof end end.
  match goal with H1 : (genv_cenv ge) ! object_list_processor._MarioState = Some _ |- _ =>
    rewrite Hco_ms in H1; injection H1; intros; subst end.
  match goal with H1 : field_offset _ _ _ = OK _ |- _ =>
    rewrite Hfo_po in H1; injection H1; intros; subst end.
  match goal with He2 : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Evar _ _) _ _) _) _ |- _ =>
    inv He2; inv_deref_any;
    match goal with Hl2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl2 end end.
  match goal with Hb2 : eval_expr _ _ _ _ (Ebinop Oadd (Evar _ _) _ _) _ |- _ =>
    inv Hb2; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end] end.
  match goal with Hev : eval_expr _ _ _ _ (Evar object_list_processor._gMarioStates _) _ |- _ =>
    inv Hev; inv_deref_any;
    match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hlv; [rewrite PTree.gempty in *; discriminate |] end;
    rewrite Hsym_ms in *;
    match goal with E : Some b_ms = Some _ |- _ => subst_rhs E end end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar object_list_processor._i _) _ |- _ =>
    inv Ht; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end] end.
  rewrite Hi in *; match goal with E : Some (Vint Int.zero) = Some _ |- _ => subst_rhs E end.
  match goal with Hop2 : sem_binary_operation _ Oadd (Vptr b_ms Ptrofs.zero) _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hop2; rewrite mhs_sem_add_array_int in Hop2;
    rewrite Hsz_ms in Hop2;
    change Int.zero with (Int.repr 0) in Hop2;
    rewrite mhs_ptrofs_of_ints_repr in Hop2 by (destruct mhs_int_signed_bounds as [Hmin Hmax]; lia);
    rewrite mhs_ptrofs_mul_repr in Hop2 by (unfold MHS_MS_SIZE; rewrite mhs_ptrofs_max_unsigned; lia);
    rewrite Z.mul_0_r in Hop2; change (Ptrofs.repr 0) with Ptrofs.zero in Hop2; rewrite Ptrofs.add_zero in Hop2;
    subst_rhs2 Hop2 end.
  match goal with Hcc : eval_expr _ _ _ _ (Econst_int (Int.repr c) _) _ |- _ =>
    inv Hcc; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end] end.
  match goal with Hop1 : sem_binary_operation _ Oadd (Vptr b_ms _) _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hop1; rewrite mhs_sem_add_array_int in Hop1;
    cbn [sizeof tfloat] in Hop1;
    rewrite mhs_ptrofs_of_ints_repr in Hop1 by (destruct mhs_int_signed_bounds as [Hmin Hmax]; lia);
    rewrite mhs_ptrofs_mul_repr in Hop1 by (rewrite mhs_ptrofs_max_unsigned; lia);
    subst_rhs2 Hop1 end.
  inv_deref_any.
  rewrite Ptrofs.add_zero_l in *.
  try change (match c with 0 => 0 | Z.pos y1 => Z.pos y1~0~0 | Z.neg y2 => Z.neg y2~0~0 end) with (4 * c) in *.
  rewrite mhs_ptrofs_add_repr in * by (unfold MHS_MS_POS_OFF; rewrite mhs_ptrofs_max_unsigned; lia).
  rewrite Ptrofs.unsigned_repr in * by (unfold MHS_MS_POS_OFF; rewrite mhs_ptrofs_max_unsigned; lia).
  rewrite Hld in *.
  match goal with E : Some (Vsingle p_c) = Some v |- _ => injection E; intros; subst; reflexivity end.
Qed.

(* Helper: single `rawData.asF32[idx]` write step (for `oVelX/Y/Z` and `oPosX/Y/Z`) *)
Lemma exec_copy_rawdata_f32_step :
  forall ge le m t_obj t_val e_src e_idx idx_z b_curobj b_obj tr le' m' out,
    mario_hitbox_cenv (genv_cenv ge) ->
    Genv.find_symbol ge object_list_processor._gCurrentObject = Some b_curobj ->
    Mem.load Mint32 m b_curobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
    t_obj <> object_list_processor._i -> t_val <> object_list_processor._i -> t_val <> t_obj ->
    typeof e_idx = tint ->
    (forall le1 v, eval_expr ge empty_env le1 m e_idx v -> v = Vint (Int.repr idx_z)) ->
    0 <= idx_z < 80 ->
    exec_stmt function_entry2 ge empty_env le m
      (Ssequence
        (Sset t_obj (Evar object_list_processor._gCurrentObject (tptr (Tstruct object_list_processor._Object noattr))))
        (Ssequence
          (Sset t_val e_src)
          (Sassign
            (Ederef
              (Ebinop Oadd
                (Efield
                  (Efield
                    (Ederef (Etempvar t_obj (tptr (Tstruct object_list_processor._Object noattr)))
                      (Tstruct object_list_processor._Object noattr))
                    object_list_processor._rawData (Tunion object_list_processor.__727 noattr))
                  object_list_processor._asF32 (tarray tfloat 80))
                e_idx (tptr tfloat)) tfloat)
            (Etempvar t_val tfloat))))
      tr le' m' out ->
    tr = E0 /\ out = Out_normal /\
    le' ! object_list_processor._i = le ! object_list_processor._i /\
    (exists v,
        eval_expr ge empty_env (PTree.set t_obj (Vptr b_obj Ptrofs.zero) le) m e_src v /\
        (forall f, v = Vsingle f ->
          Mem.load Mfloat32 m' b_obj (MHS_OBJ_RAWDATA_OFF + 4 * idx_z) = Some (Vsingle f))) /\
    Mem.unchanged_on (fun b o => b <> b_obj \/ o < MHS_OBJ_RAWDATA_OFF + 4 * idx_z \/ MHS_OBJ_RAWDATA_OFF + 4 * idx_z + 4 <= o) m m'.
Proof.
  intros ge le m t_obj t_val e_src e_idx idx_z b_curobj b_obj tr le' m' out
         Hce Hsym_obj Hld_obj Hne_oi Hne_vi Hne_vo Hty_idx Heidx Hidx Hst.
  inv Hst; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset t_obj _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Evar object_list_processor._gCurrentObject _) _ |- _ =>
    inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
    inv_deref_any; rewrite Hsym_obj in *;
    match goal with E : Some b_curobj = Some _ |- _ => subst_rhs E end;
    rewrite Ptrofs.unsigned_zero in *; rewrite Hld_obj in *;
    match goal with E : Some (Vptr b_obj Ptrofs.zero) = Some _ |- _ => subst_rhs E end end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset t_val _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset t_val e_src) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar t_val _) _ |- _ =>
    inv Ht; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end];
    rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => injection E; intros; subst end end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ =>
    eapply (eval_lvalue_rawdata_asF32 _ _ _ t_obj b_obj e_idx idx_z) in Hl;
    [ destruct Hl as (Hl_b & Hofs & Hl_bf); rewrite Hl_b, Hl_bf in *
    | exact Hce
    | rewrite PTree.gso by exact (not_eq_sym Hne_vo); rewrite PTree.gss; reflexivity
    | exact Hty_idx
    | exact (Heidx _)
    | exact Hidx ] end.
  inv_assign_any. rewrite Hofs in *.
  match goal with Hstore : Mem.store Mfloat32 _ b_obj _ _ = Some m' |- _ => rename Hstore into Hst_m end.
  repeat (rewrite E0_left || rewrite E0_right).
  split_and; [reflexivity | reflexivity | | |].
  - rewrite PTree.gso by exact (not_eq_sym Hne_vi). rewrite PTree.gso by exact (not_eq_sym Hne_oi). reflexivity.
  - match goal with Hev1 : eval_expr _ _ _ _ e_src ?v_src |- _ =>
      exists v_src; split; [exact Hev1 |];
      intros f ->;
      match goal with Hca : sem_cast (Vsingle f) _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hca; rewrite mhs_sem_cast_f32_id in Hca; injection Hca; intros; subst end;
      exact (Mem.load_store_same _ _ _ _ _ _ Hst_m) end.
  - eapply Mem.store_unchanged_on; [exact Hst_m |].
    intros i Hi HP; destruct HP as [Hnb | Ho]; [exact (Hnb eq_refl) | cbn [size_chunk] in *; lia].
Qed.

(* Helper: single `rawData.asS32[idx]` write step (for `oMoveAngle*`, `oFaceAngle*`, `oAngleVel*`) *)
Lemma exec_copy_rawdata_s32_step :
  forall ge le m t_obj s_load t_val e_idx idx_z b_curobj b_obj tr le' m' out,
    mario_hitbox_cenv (genv_cenv ge) ->
    Genv.find_symbol ge object_list_processor._gCurrentObject = Some b_curobj ->
    Mem.load Mint32 m b_curobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
    t_obj <> object_list_processor._i ->
    (forall le0 tr0 le1 m1 out1,
        exec_stmt function_entry2 ge empty_env le0 m s_load tr0 le1 m1 out1 ->
        tr0 = E0 /\ m1 = m /\ out1 = Out_normal /\
        le1 ! t_obj = le0 ! t_obj /\
        le1 ! object_list_processor._i = le0 ! object_list_processor._i) ->
    typeof e_idx = tint ->
    (forall le1 v, eval_expr ge empty_env le1 m e_idx v -> v = Vint (Int.repr idx_z)) ->
    0 <= idx_z < 80 ->
    exec_stmt function_entry2 ge empty_env le m
      (Ssequence
        (Sset t_obj (Evar object_list_processor._gCurrentObject (tptr (Tstruct object_list_processor._Object noattr))))
        (Ssequence
          s_load
          (Sassign
            (Ederef
              (Ebinop Oadd
                (Efield
                  (Efield
                    (Ederef (Etempvar t_obj (tptr (Tstruct object_list_processor._Object noattr)))
                      (Tstruct object_list_processor._Object noattr))
                    object_list_processor._rawData (Tunion object_list_processor.__727 noattr))
                  object_list_processor._asS32 (tarray tint 80))
                e_idx (tptr tint)) tint)
            (Etempvar t_val tshort))))
      tr le' m' out ->
    tr = E0 /\ out = Out_normal /\
    le' ! object_list_processor._i = le ! object_list_processor._i /\
    Mem.unchanged_on (fun b o => b <> b_obj \/ o < MHS_OBJ_RAWDATA_OFF + 4 * idx_z \/ MHS_OBJ_RAWDATA_OFF + 4 * idx_z + 4 <= o) m m'.
Proof.
  intros ge le m t_obj s_load t_val e_idx idx_z b_curobj b_obj tr le' m' out
         Hce Hsym_obj Hld_obj Hne_oi Hload Hty_idx Heidx Hidx Hst.
  inv Hst; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset t_obj _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Evar object_list_processor._gCurrentObject _) _ |- _ =>
    inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
    inv_deref_any; rewrite Hsym_obj in *;
    match goal with E : Some b_curobj = Some _ |- _ => subst_rhs E end;
    rewrite Ptrofs.unsigned_zero in *; rewrite Hld_obj in *;
    match goal with E : Some (Vptr b_obj Ptrofs.zero) = Some _ |- _ => subst_rhs E end end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence s_load _) _ _ _ _ |- _ =>
    inv Hsq;
    [ match goal with Hsl : exec_stmt _ _ _ _ _ s_load _ _ _ Out_normal |- _ =>
        destruct (Hload _ _ _ _ _ Hsl) as (-> & -> & _ & Htobj_eq & Hi_eq) end
    | match goal with Hsl : exec_stmt _ _ _ _ _ s_load _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
        destruct (Hload _ _ _ _ _ Hsl) as (_ & _ & Ho & _); congruence end ] end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end.
  rewrite PTree.gss in Htobj_eq.
  rewrite PTree.gso in Hi_eq by exact (not_eq_sym Hne_oi).
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ =>
    eapply (eval_lvalue_rawdata_asS32 _ _ _ t_obj b_obj e_idx idx_z) in Hl;
    [ destruct Hl as (Hl_b & Hofs & Hl_bf); rewrite Hl_b, Hl_bf in *
    | exact Hce | exact Htobj_eq | exact Hty_idx | exact (Heidx _) | exact Hidx ] end.
  inv_assign_any. rewrite Hofs in *.
  match goal with Hstore : Mem.store Mint32 _ b_obj _ _ = Some m' |- _ => rename Hstore into Hst_m end.
  repeat (rewrite E0_left || rewrite E0_right).
  split_and; [reflexivity | reflexivity | exact Hi_eq |].
  eapply Mem.store_unchanged_on; [exact Hst_m |].
  intros i Hi HP; destruct HP as [Hnb | Ho]; [exact (Hnb eq_refl) | cbn [size_chunk] in *; lia].
Qed.

Lemma exec_copy_rawdata_s32_step2 :
  forall ge le m t_obj t_a e_a t_b e_b t_val e_idx idx_z b_curobj b_obj tr le' m' out,
    mario_hitbox_cenv (genv_cenv ge) ->
    Genv.find_symbol ge object_list_processor._gCurrentObject = Some b_curobj ->
    Mem.load Mint32 m b_curobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
    t_obj <> object_list_processor._i ->
    t_a <> t_obj -> t_a <> object_list_processor._i ->
    t_b <> t_obj -> t_b <> object_list_processor._i ->
    typeof e_idx = tint ->
    (forall le1 v, eval_expr ge empty_env le1 m e_idx v -> v = Vint (Int.repr idx_z)) ->
    0 <= idx_z < 80 ->
    exec_stmt function_entry2 ge empty_env le m
      (Ssequence
        (Sset t_obj (Evar object_list_processor._gCurrentObject (tptr (Tstruct object_list_processor._Object noattr))))
        (Ssequence
          (Sset t_a e_a)
          (Ssequence
            (Sset t_b e_b)
            (Sassign
              (Ederef
                (Ebinop Oadd
                  (Efield
                    (Efield
                      (Ederef (Etempvar t_obj (tptr (Tstruct object_list_processor._Object noattr)))
                        (Tstruct object_list_processor._Object noattr))
                      object_list_processor._rawData (Tunion object_list_processor.__727 noattr))
                    object_list_processor._asS32 (tarray tint 80))
                  e_idx (tptr tint)) tint)
              (Etempvar t_val tshort)))))
      tr le' m' out ->
    tr = E0 /\ out = Out_normal /\
    le' ! object_list_processor._i = le ! object_list_processor._i /\
    Mem.unchanged_on (fun b o => b <> b_obj \/ o < MHS_OBJ_RAWDATA_OFF + 4 * idx_z \/ MHS_OBJ_RAWDATA_OFF + 4 * idx_z + 4 <= o) m m'.
Proof.
  intros ge le m t_obj t_a e_a t_b e_b t_val e_idx idx_z b_curobj b_obj tr le' m' out
         Hce Hsym_obj Hld_obj Hne_oi Hne_ao Hne_ai Hne_bo Hne_bi Hty_idx Heidx Hidx Hst.
  inv Hst; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset t_obj _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Evar object_list_processor._gCurrentObject _) _ |- _ =>
    inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
    inv_deref_any; rewrite Hsym_obj in *;
    match goal with E : Some b_curobj = Some _ |- _ => subst_rhs E end;
    rewrite Ptrofs.unsigned_zero in *; rewrite Hld_obj in *;
    match goal with E : Some (Vptr b_obj Ptrofs.zero) = Some _ |- _ => subst_rhs E end end.
  match goal with Hsq1 : exec_stmt _ _ _ _ _ (Ssequence (Sset t_a _) _) _ _ _ _ |- _ =>
    inv Hsq1; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
  match goal with Hsa : exec_stmt _ _ _ _ _ (Sset t_a _) _ _ _ Out_normal |- _ => inv Hsa end.
  match goal with Hsq2 : exec_stmt _ _ _ _ _ (Ssequence (Sset t_b _) _) _ _ _ _ |- _ =>
    inv Hsq2; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
  match goal with Hsb : exec_stmt _ _ _ _ _ (Sset t_b _) _ _ _ Out_normal |- _ => inv Hsb end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ =>
    eapply (eval_lvalue_rawdata_asS32 _ _ _ t_obj b_obj e_idx idx_z) in Hl;
    [ destruct Hl as (Hl_b & Hofs & Hl_bf); rewrite Hl_b, Hl_bf in *
    | exact Hce
    | rewrite PTree.gso by exact (not_eq_sym Hne_bo); rewrite PTree.gso by exact (not_eq_sym Hne_ao); rewrite PTree.gss; reflexivity
    | exact Hty_idx | exact (Heidx _) | exact Hidx ] end.
  inv_assign_any. rewrite Hofs in *.
  match goal with Hstore : Mem.store Mint32 _ b_obj _ _ = Some m' |- _ => rename Hstore into Hst_m end.
  repeat (rewrite E0_left || rewrite E0_right).
  split_and; [reflexivity | reflexivity | |].
  - rewrite PTree.gso by exact (not_eq_sym Hne_bi).
    rewrite PTree.gso by exact (not_eq_sym Hne_ai).
    rewrite PTree.gso by exact (not_eq_sym Hne_oi).
    reflexivity.
  - eapply Mem.store_unchanged_on; [exact Hst_m |].
    intros i Hi HP; destruct HP as [Hnb | Ho]; [exact (Hnb eq_refl) | cbn [size_chunk] in *; lia].
Qed.

(* Tiny pure-load lemmas for `Sset t1 _` and `Sset t1 _ ; Sset t2 _` *)
Lemma exec_pure_set1 : forall ge le m t1 e1 tr le' m' out,
    exec_stmt function_entry2 ge empty_env le m (Sset t1 e1) tr le' m' out ->
    tr = E0 /\ m' = m /\ out = Out_normal /\
    forall x, x <> t1 -> le' ! x = le ! x.
Proof.
  intros ge le m t1 e1 tr le' m' out H.
  inv H. repeat split; intros x Hx; rewrite PTree.gso by exact Hx; reflexivity.
Qed.

Lemma exec_pure_set2 : forall ge le m t1 e1 t2 e2 tr le' m' out,
    exec_stmt function_entry2 ge empty_env le m (Ssequence (Sset t1 e1) (Sset t2 e2)) tr le' m' out ->
    tr = E0 /\ m' = m /\ out = Out_normal /\
    forall x, x <> t1 -> x <> t2 -> le' ! x = le ! x.
Proof.
  intros ge le m t1 e1 t2 e2 tr le' m' out H.
  inv H; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end].
  match goal with H1 : exec_stmt _ _ _ _ _ (Sset t1 e1) _ _ _ _ |- _ => inv H1 end.
  match goal with H2 : exec_stmt _ _ _ _ _ (Sset t2 e2) _ _ _ _ |- _ => inv H2 end.
  rewrite !E0_left. repeat split; intros x Hx1 Hx2; rewrite PTree.gso by exact Hx2; rewrite PTree.gso by exact Hx1; reflexivity.
Qed.

Lemma eval_const_int_expr : forall ge le m z v,
    eval_expr ge empty_env le m (Econst_int (Int.repr z) tint) v ->
    v = Vint (Int.repr z).
Proof. intros ge le m z v H; inv H; [reflexivity | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]. Qed.

Lemma eval_const_add_expr : forall ge le m a b v,
    eval_expr ge empty_env le m
      (Ebinop Oadd (Econst_int (Int.repr a) tint) (Econst_int (Int.repr b) tint) tint) v ->
    v = Vint (Int.repr (a + b)).
Proof.
  intros ge le m a b v H.
  inv H; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  match goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr a) _) _ |- _ => apply eval_const_int_expr in H1; subst end.
  match goal with H2 : eval_expr _ _ _ _ (Econst_int (Int.repr b) _) _ |- _ => apply eval_const_int_expr in H2; subst end.
  match goal with Hop : sem_binary_operation _ Oadd _ _ _ _ _ = Some v |- _ =>
    cbn [typeof sem_binary_operation] in Hop; rewrite OpGoalSpec.op_sem_add_int in Hop;
    injection Hop; intros; subst end.
  f_equal. rewrite Int.add_unsigned.
  apply Int.eqm_samerepr, Int.eqm_add; apply Int.eqm_sym, Int.eqm_unsigned_repr.
Qed.

(** **FULL `eval_funcall` ON `object_list_processor.f_copy_mario_state_to_object`**:
    Inside ANY `JRBLinkCore.jrb_linked_core lp`, when `gCurrentObject = gMarioObject
    = Vptr b_obj Ptrofs.zero` (disjoint from `b_ms`, `b_curobj`, `b_mobj`) and
    `gMarioStates[0].pos[0..2] = (px, py, pz)`:
    - `tr = E0` and `vres = Vundef`;
    - **`o->oPosX (@160) = px`, `o->oPosY (@164) = py`, `o->oPosZ (@168) = pz`**;
    - **`Mem.unchanged_on (fun b o => b <> b_obj \/ o < 136 \/ 456 <= o) m m'`**
      (every byte outside `b_obj`'s `rawData` `[136..456)` — including
      `o->hitboxRadius (@504)`, `o->hitboxHeight (@508)`, `o->hitboxDownOffset (@520)`,
      ALL of `MarioState` (`b_ms`), ALL of `gSaveBuffer`, and Star 3 — is 100% UNCHANGED!). *)
Theorem op_copy_mario_state_to_object_exec :
  forall lp m b_curobj b_mobj b_ms b_obj px py pz tr m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_curobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioObject = Some b_mobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some b_ms ->
    b_obj <> b_curobj -> b_obj <> b_mobj -> b_obj <> b_ms ->
    Mem.load Mint32 m b_curobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 m b_mobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mfloat32 m b_ms 60 = Some (Vsingle px) ->
    Mem.load Mfloat32 m b_ms 64 = Some (Vsingle py) ->
    Mem.load Mfloat32 m b_ms 68 = Some (Vsingle pz) ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal object_list_processor.f_copy_mario_state_to_object) nil tr m' vres ->
    tr = E0 /\
    vres = Vundef /\
    Mem.load Mfloat32 m' b_obj OpGoalSpec.OBJ_POSX_OFF = Some (Vsingle px) /\
    Mem.load Mfloat32 m' b_obj OpGoalSpec.OBJ_POSY_OFF = Some (Vsingle py) /\
    Mem.load Mfloat32 m' b_obj OpGoalSpec.OBJ_POSZ_OFF = Some (Vsingle pz) /\
    Mem.unchanged_on (fun b o => b <> b_obj \/ o < 136 \/ 456 <= o) m m'.
Proof.
  intros lp m b_curobj b_mobj b_ms b_obj px py pz tr m' vres
         Hcore Hsym_cur Hsym_mo Hsym_ms Hne_cur Hne_mo Hne_ms
         Hld_cur Hld_mo Hpx Hpy Hpz Hfun.
  pose proof (jrb_linked_core_has_mario_hitbox_cenv lp Hcore) as Hce.
  inv Hfun.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [fn_vars fn_params fn_temps object_list_processor.f_copy_mario_state_to_object] in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps] in Hb; injection Hb as <- end.
  match goal with Hfr : Mem.free_list _ _ = Some _ |- _ =>
    cbn [blocks_of_env PTree.elements PTree.xelements map Mem.free_list] in Hfr;
    injection Hfr as <- end.
  cbn [fn_body object_list_processor.f_copy_mario_state_to_object] in *.
  (* Step 0: `_i = 0; if (gCurrentObject != gMarioObject) _i++` -> takes `Sskip`, `_i = 0` *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset object_list_processor._i _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset object_list_processor._i _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 0) tint) _ |- _ =>
    inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset object_list_processor._t'37 _) _) _) _ _ _ _ |- _ =>
    inv Hsq; [|
      match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset object_list_processor._t'37 _) _) _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
        inv H1; [
          match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset object_list_processor._t'38 _) _) _ _ _ ?o |- _ =>
            inv H2; [
              match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ ?o |- _ =>
                inv Hi; match goal with Hb : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ ?o |- _ =>
                  destruct b; cbv iota in *; inv Hb; congruence end end
            | match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end ] end
        | match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end ] end] end.
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset object_list_processor._t'37 _) _) _ _ _ Out_normal |- _ =>
    inv H1; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset object_list_processor._t'37 _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Evar object_list_processor._gCurrentObject _) _ |- _ =>
    inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
    inv_deref_any; rewrite Hsym_cur in *;
    match goal with E : Some b_curobj = Some _ |- _ => subst_rhs E end;
    rewrite Ptrofs.unsigned_zero in *; rewrite Hld_cur in *;
    match goal with E : Some (Vptr b_obj Ptrofs.zero) = Some _ |- _ => subst_rhs E end end.
  match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset object_list_processor._t'38 _) _) _ _ _ Out_normal |- _ =>
    inv H2; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset object_list_processor._t'38 _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Evar object_list_processor._gMarioObject _) _ |- _ =>
    inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
    inv_deref_any; rewrite Hsym_mo in *;
    match goal with E : Some b_mobj = Some _ |- _ => subst_rhs E end;
    rewrite Ptrofs.unsigned_zero in *; rewrite Hld_mo in *;
    match goal with E : Some (Vptr b_obj Ptrofs.zero) = Some _ |- _ => subst_rhs E end end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop One _ _ _) _ Sskip) _ _ _ Out_normal |- _ => inv Hi end.
  match goal with Hb : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ =>
    inv Hb; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar object_list_processor._t'37 _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  resolve_temp_lookup.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar object_list_processor._t'38 _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  resolve_temp_lookup.
  match goal with Hop : sem_binary_operation _ One _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hop; apply mhs_sem_cmp_ne_same_ptr in Hop; subst end.
  match goal with Hbv : bool_val Vfalse _ _ = Some _ |- _ =>
    cbn [typeof] in Hbv; apply mhs_bool_val_vfalse in Hbv; subst end.
  cbv iota in *.
  match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ Out_normal |- _ => inv Hsk end.
  match goal with Hrem : exec_stmt _ _ empty_env ?le0 _ _ _ _ _ _ |- _ =>
    assert (Hi0 : le0 ! object_list_processor._i = Some (Vint Int.zero))
      by (repeat (rewrite PTree.gso by fast_id_neq); rewrite PTree.gss; reflexivity) end.
  (* Local tactics for stepping the 15 `rawData` writes *)
  Ltac step_f32_seq idx_z Hce Hsym_cur Hld_cur_now Hi_now Hval_out Hunc_out :=
    lazymatch goal with Hsq : exec_stmt _ _ empty_env ?le_cur ?m_cur (Ssequence ?s1 ?s2) _ _ _ _ |- _ =>
      let le_i := fresh "le_i" in let v_i := fresh "v_i" in let He_i := fresh "He_i" in
      let Hi_nxt := fresh "Hi_nxt" in
      inv Hsq;
      [ lazymatch goal with Hst1 : exec_stmt _ _ empty_env le_cur m_cur s1 _ _ ?m_nxt Out_normal |- _ =>
          eapply (exec_copy_rawdata_f32_step _ _ _ _ _ _ _ idx_z) in Hst1;
          [ destruct Hst1 as (-> & _ & Hi_nxt & Hval_out & Hunc_out);
            rewrite Hi_now in Hi_nxt; clear Hi_now; rename Hi_nxt into Hi_now
          | exact Hce | exact Hsym_cur | exact Hld_cur_now
          | fast_id_neq | fast_id_neq | fast_id_neq | reflexivity
          | intros le_i v_i He_i; first [eapply eval_const_int_expr; exact He_i | rewrite (eval_const_add_expr _ _ _ _ _ _ He_i); reflexivity]
          | lia ] end
      | lazymatch goal with Hst1 : exec_stmt _ _ empty_env le_cur m_cur s1 _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
          eapply (exec_copy_rawdata_f32_step _ _ _ _ _ _ _ idx_z) in Hst1;
          [ destruct Hst1 as (_ & Ho & _); congruence
          | exact Hce | exact Hsym_cur | exact Hld_cur_now
          | fast_id_neq | fast_id_neq | fast_id_neq | reflexivity
          | intros le_i v_i He_i; first [eapply eval_const_int_expr; exact He_i | rewrite (eval_const_add_expr _ _ _ _ _ _ He_i); reflexivity]
          | lia ] end ] end.
  Ltac step_s32_seq idx_z Hce Hsym_cur Hld_cur_now Hi_now Hunc_out :=
    lazymatch goal with Hsq : exec_stmt _ _ empty_env ?le_cur ?m_cur (Ssequence ?s1 ?s2) _ _ _ _ |- _ =>
      let le_i := fresh "le_i" in let v_i := fresh "v_i" in let He_i := fresh "He_i" in
      let la := fresh "la" in let ta := fresh "ta" in let lb := fresh "lb" in let mb := fresh "mb" in
      let ob := fresh "ob" in let Hsl := fresh "Hsl" in let Hpres := fresh "Hpres" in
      let Hi_nxt := fresh "Hi_nxt" in
      inv Hsq;
      [ lazymatch goal with Hst1 : exec_stmt _ _ empty_env le_cur m_cur s1 _ _ ?m_nxt Out_normal |- _ =>
          first
          [ eapply (exec_copy_rawdata_s32_step2 _ _ _ _ _ _ _ _ _ _ idx_z) in Hst1;
            [ destruct Hst1 as (-> & _ & Hi_nxt & Hunc_out);
              rewrite Hi_now in Hi_nxt; clear Hi_now; rename Hi_nxt into Hi_now
            | exact Hce | exact Hsym_cur | exact Hld_cur_now
            | fast_id_neq | fast_id_neq | fast_id_neq | fast_id_neq | fast_id_neq
            | reflexivity
            | intros le_i v_i He_i; first [eapply eval_const_int_expr; exact He_i | rewrite (eval_const_add_expr _ _ _ _ _ _ He_i); reflexivity]
            | lia ]
          | eapply (exec_copy_rawdata_s32_step _ _ _ _ _ _ _ idx_z) in Hst1;
            [ destruct Hst1 as (-> & _ & Hi_nxt & Hunc_out);
              rewrite Hi_now in Hi_nxt; clear Hi_now; rename Hi_nxt into Hi_now
            | exact Hce | exact Hsym_cur | exact Hld_cur_now
            | fast_id_neq
            | intros la ta lb mb ob Hsl;
              destruct (exec_pure_set1 _ _ _ _ _ _ _ _ _ Hsl) as (? & ? & ? & Hpres);
              repeat split; try assumption; apply Hpres; fast_id_neq
            | reflexivity
            | intros le_i v_i He_i; first [eapply eval_const_int_expr; exact He_i | rewrite (eval_const_add_expr _ _ _ _ _ _ He_i); reflexivity]
            | lia ] ] end
      | lazymatch goal with Hst1 : exec_stmt _ _ empty_env le_cur m_cur s1 _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
          first
          [ eapply (exec_copy_rawdata_s32_step2 _ _ _ _ _ _ _ _ _ _ idx_z) in Hst1;
            [ destruct Hst1 as (_ & Ho & _); congruence
            | exact Hce | exact Hsym_cur | exact Hld_cur_now
            | fast_id_neq | fast_id_neq | fast_id_neq | fast_id_neq | fast_id_neq
            | reflexivity
            | intros le_i v_i He_i; first [eapply eval_const_int_expr; exact He_i | rewrite (eval_const_add_expr _ _ _ _ _ _ He_i); reflexivity]
            | lia ]
          | eapply (exec_copy_rawdata_s32_step _ _ _ _ _ _ _ idx_z) in Hst1;
            [ destruct Hst1 as (_ & Ho & _); congruence
            | exact Hce | exact Hsym_cur | exact Hld_cur_now
            | fast_id_neq
            | intros la ta lb mb ob Hsl;
              destruct (exec_pure_set1 _ _ _ _ _ _ _ _ _ Hsl) as (? & ? & ? & Hpres);
              repeat split; try assumption; apply Hpres; fast_id_neq
            | reflexivity
            | intros le_i v_i He_i; first [eapply eval_const_int_expr; exact He_i | rewrite (eval_const_add_expr _ _ _ _ _ _ He_i); reflexivity]
            | lia ] ] end ] end.
  Ltac widen_raw Hunc :=
    eapply Mem.unchanged_on_implies; [exact Hunc | intros b0 o0 [Hnb | Ho] _; [left; exact Hnb | right; unfold MHS_OBJ_RAWDATA_OFF in *; lia]].
  Ltac widen_after_pos Hunc :=
    eapply Mem.unchanged_on_implies; [exact Hunc | intros b0 o0 [Hnb | Ho] _; [left; exact Hnb | right; unfold MHS_OBJ_RAWDATA_OFF in *; lia]].
  (* Writes 1-3: oVelX/Y/Z (idx 9, 10, 11) *)
  step_f32_seq 9 Hce Hsym_cur Hld_cur Hi0 Hval1 Hunc1; clear Hval1.
  assert (Hld_cur1 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hunc1 | intros; left; exact (not_eq_sym Hne_cur) | exact Hld_cur]).
  step_f32_seq 10 Hce Hsym_cur Hld_cur1 Hi0 Hval2 Hunc2; clear Hval2.
  assert (Hld_cur2 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hunc2 | intros; left; exact (not_eq_sym Hne_cur) | exact Hld_cur1]).
  step_f32_seq 11 Hce Hsym_cur Hld_cur2 Hi0 Hval3 Hunc3; clear Hval3.
  assert (Hunc13 : Mem.unchanged_on (fun b o => b <> b_obj \/ o < 136 \/ 456 <= o) _ _) by (eapply Mem.unchanged_on_trans; [widen_raw Hunc1 | eapply Mem.unchanged_on_trans; [widen_raw Hunc2 | widen_raw Hunc3]]).
  assert (Hld_cur3 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hunc13 | intros; left; exact (not_eq_sym Hne_cur) | exact Hld_cur]).
  assert (Hpx3 : Mem.load Mfloat32 _ b_ms 60 = Some (Vsingle px)) by (eapply mhs_load_unchanged_on; [exact Hunc13 | intros; left; exact (not_eq_sym Hne_ms) | exact Hpx]).
  assert (Hpy3 : Mem.load Mfloat32 _ b_ms 64 = Some (Vsingle py)) by (eapply mhs_load_unchanged_on; [exact Hunc13 | intros; left; exact (not_eq_sym Hne_ms) | exact Hpy]).
  assert (Hpz3 : Mem.load Mfloat32 _ b_ms 68 = Some (Vsingle pz)) by (eapply mhs_load_unchanged_on; [exact Hunc13 | intros; left; exact (not_eq_sym Hne_ms) | exact Hpz]).
  (* Write 4: oPosX = gMarioStates[0].pos[0] (idx = 6 + 0 = 6 -> offset 160) *)
  assert (Hi_prev4 : _ ! object_list_processor._i = Some (Vint Int.zero)) by exact Hi0.
  step_f32_seq 6 Hce Hsym_cur Hld_cur3 Hi0 Hval4 Hunc4.
  destruct Hval4 as (vpx & Hev_px & Hst_px).
  assert (Hvpx : vpx = Vsingle px).
  { eapply eval_gMarioStates0_pos_c with (c := 0) in Hev_px;
    [ exact Hev_px | exact Hce | exact Hsym_ms | rewrite PTree.gso by fast_id_neq; exact Hi_prev4 | lia | exact Hpx3 ]. }
  specialize (Hst_px px Hvpx). change (MHS_OBJ_RAWDATA_OFF + 4 * 6) with 160 in Hst_px. clear Hi_prev4 Hev_px Hvpx.
  assert (Hld_cur4 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hunc4 | intros; left; exact (not_eq_sym Hne_cur) | exact Hld_cur3]).
  assert (Hpy4 : Mem.load Mfloat32 _ b_ms 64 = Some (Vsingle py)) by (eapply mhs_load_unchanged_on; [exact Hunc4 | intros; left; exact (not_eq_sym Hne_ms) | exact Hpy3]).
  assert (Hpz4 : Mem.load Mfloat32 _ b_ms 68 = Some (Vsingle pz)) by (eapply mhs_load_unchanged_on; [exact Hunc4 | intros; left; exact (not_eq_sym Hne_ms) | exact Hpz3]).
  (* Write 5: oPosY = gMarioStates[0].pos[1] (idx = 6 + 1 = 7 -> offset 164) *)
  assert (Hi_prev5 : _ ! object_list_processor._i = Some (Vint Int.zero)) by exact Hi0.
  step_f32_seq 7 Hce Hsym_cur Hld_cur4 Hi0 Hval5 Hunc5.
  destruct Hval5 as (vpy & Hev_py & Hst_py).
  assert (Hvpy : vpy = Vsingle py).
  { eapply eval_gMarioStates0_pos_c with (c := 1) in Hev_py;
    [ exact Hev_py | exact Hce | exact Hsym_ms | rewrite PTree.gso by fast_id_neq; exact Hi_prev5 | lia | exact Hpy4 ]. }
  specialize (Hst_py py Hvpy). change (MHS_OBJ_RAWDATA_OFF + 4 * 7) with 164 in Hst_py. clear Hi_prev5 Hev_py Hvpy.
  assert (Hst_px5 : Mem.load Mfloat32 _ b_obj 160 = Some (Vsingle px))
    by (eapply mhs_load_unchanged_on; [exact Hunc5 | intros i Hi; right; unfold MHS_OBJ_RAWDATA_OFF; cbn [size_chunk] in Hi; lia | exact Hst_px]).
  assert (Hld_cur5 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hunc5 | intros; left; exact (not_eq_sym Hne_cur) | exact Hld_cur4]).
  assert (Hpz5 : Mem.load Mfloat32 _ b_ms 68 = Some (Vsingle pz)) by (eapply mhs_load_unchanged_on; [exact Hunc5 | intros; left; exact (not_eq_sym Hne_ms) | exact Hpz4]).
  (* Write 6: oPosZ = gMarioStates[0].pos[2] (idx = 6 + 2 = 8 -> offset 168) *)
  assert (Hi_prev6 : _ ! object_list_processor._i = Some (Vint Int.zero)) by exact Hi0.
  step_f32_seq 8 Hce Hsym_cur Hld_cur5 Hi0 Hval6 Hunc6.
  destruct Hval6 as (vpz & Hev_pz & Hst_pz).
  assert (Hvpz : vpz = Vsingle pz).
  { eapply eval_gMarioStates0_pos_c with (c := 2) in Hev_pz;
    [ exact Hev_pz | exact Hce | exact Hsym_ms | rewrite PTree.gso by fast_id_neq; exact Hi_prev6 | lia | exact Hpz5 ]. }
  specialize (Hst_pz pz Hvpz). change (MHS_OBJ_RAWDATA_OFF + 4 * 8) with 168 in Hst_pz. clear Hi_prev6 Hev_pz Hvpz.
  assert (Hst_px6 : Mem.load Mfloat32 _ b_obj 160 = Some (Vsingle px))
    by (eapply mhs_load_unchanged_on; [exact Hunc6 | intros i Hi; right; unfold MHS_OBJ_RAWDATA_OFF; cbn [size_chunk] in Hi; lia | exact Hst_px5]).
  assert (Hst_py6 : Mem.load Mfloat32 _ b_obj 164 = Some (Vsingle py))
    by (eapply mhs_load_unchanged_on; [exact Hunc6 | intros i Hi; right; unfold MHS_OBJ_RAWDATA_OFF; cbn [size_chunk] in Hi; lia | exact Hst_py]).
  assert (Hunc16 : Mem.unchanged_on (fun b o => b <> b_obj \/ o < 136 \/ 456 <= o) _ _)
    by (eapply Mem.unchanged_on_trans; [exact Hunc13 | eapply Mem.unchanged_on_trans; [widen_raw Hunc4 | eapply Mem.unchanged_on_trans; [widen_raw Hunc5 | widen_raw Hunc6]]]).
  assert (Hld_cur6 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hunc16 | intros; left; exact (not_eq_sym Hne_cur) | exact Hld_cur]).
  (* Writes 7-14: oMoveAngle* (15, 16, 17), oFaceAngle* (18, 19, 20), oAngleVelPitch/Yaw (35, 36) *)
  step_s32_seq 15 Hce Hsym_cur Hld_cur6 Hi0 Hunc7.
  assert (Hld_cur7 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hunc7 | intros; left; exact (not_eq_sym Hne_cur) | exact Hld_cur6]).
  step_s32_seq 16 Hce Hsym_cur Hld_cur7 Hi0 Hunc8.
  assert (Hld_cur8 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hunc8 | intros; left; exact (not_eq_sym Hne_cur) | exact Hld_cur7]).
  step_s32_seq 17 Hce Hsym_cur Hld_cur8 Hi0 Hunc9.
  assert (Hld_cur9 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hunc9 | intros; left; exact (not_eq_sym Hne_cur) | exact Hld_cur8]).
  step_s32_seq 18 Hce Hsym_cur Hld_cur9 Hi0 Hunc10.
  assert (Hld_cur10 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hunc10 | intros; left; exact (not_eq_sym Hne_cur) | exact Hld_cur9]).
  step_s32_seq 19 Hce Hsym_cur Hld_cur10 Hi0 Hunc11.
  assert (Hld_cur11 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hunc11 | intros; left; exact (not_eq_sym Hne_cur) | exact Hld_cur10]).
  step_s32_seq 20 Hce Hsym_cur Hld_cur11 Hi0 Hunc12.
  assert (Hld_cur12 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hunc12 | intros; left; exact (not_eq_sym Hne_cur) | exact Hld_cur11]).
  step_s32_seq 35 Hce Hsym_cur Hld_cur12 Hi0 Hunc13b.
  assert (Hld_cur13 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hunc13b | intros; left; exact (not_eq_sym Hne_cur) | exact Hld_cur12]).
  step_s32_seq 36 Hce Hsym_cur Hld_cur13 Hi0 Hunc14.
  assert (Hld_cur14 : Mem.load Mint32 _ b_curobj 0 = Some (Vptr b_obj Ptrofs.zero)) by (eapply mhs_load_unchanged_on; [exact Hunc14 | intros; left; exact (not_eq_sym Hne_cur) | exact Hld_cur13]).
  (* Write 15 (final statement): oAngleVelRoll (idx 37) *)
  match goal with Hlast : exec_stmt _ _ empty_env ?le14 ?m14 ?slast _ _ _ _ |- _ =>
    eapply (exec_copy_rawdata_s32_step _ _ _ _ _ _ _ 37) in Hlast;
    [ destruct Hlast as (-> & -> & _ & Hunc15)
    | exact Hce | exact Hsym_cur | exact Hld_cur14
    | fast_id_neq
    | intros la ta lb mb ob Hsl;
      destruct (exec_pure_set1 _ _ _ _ _ _ _ _ _ Hsl) as (? & ? & ? & Hpres);
      repeat split; try assumption; apply Hpres; fast_id_neq
    | reflexivity
    | intros le_i v_i He_i; exact (eval_const_int_expr _ le_i m14 37 v_i He_i)
    | lia ] end.
  (* Combine `unchanged_on` over writes 7-15: all strictly inside `[196..288)` -> preserves `160, 164, 168` AND `[136..456)`! *)
  match type of Hunc16 with Mem.unchanged_on _ _ ?ma =>
  match type of Hunc15 with Mem.unchanged_on _ _ ?mb =>
    assert (Hunc_tail : Mem.unchanged_on (fun b o => b <> b_obj \/ o < 196 \/ 288 <= o) ma mb)
  end end.
  { eapply Mem.unchanged_on_trans; [widen_after_pos Hunc7 |].
    eapply Mem.unchanged_on_trans; [widen_after_pos Hunc8 |].
    eapply Mem.unchanged_on_trans; [widen_after_pos Hunc9 |].
    eapply Mem.unchanged_on_trans; [widen_after_pos Hunc10 |].
    eapply Mem.unchanged_on_trans; [widen_after_pos Hunc11 |].
    eapply Mem.unchanged_on_trans; [widen_after_pos Hunc12 |].
    eapply Mem.unchanged_on_trans; [widen_after_pos Hunc13b |].
    eapply Mem.unchanged_on_trans; [widen_after_pos Hunc14 | widen_after_pos Hunc15]. }
  match goal with Ho : outcome_result_value Out_normal _ _ _ |- _ =>
    cbn [outcome_result_value fn_return object_list_processor.f_copy_mario_state_to_object tvoid] in Ho;
    subst end.
  repeat (rewrite E0_left || rewrite E0_right).
  split_and; [reflexivity | reflexivity | | | |].
  - unfold OpGoalSpec.OBJ_POSX_OFF.
    eapply mhs_load_unchanged_on; [exact Hunc_tail | intros i Hi; right; cbn [size_chunk] in Hi; lia | exact Hst_px6].
  - unfold OpGoalSpec.OBJ_POSY_OFF.
    eapply mhs_load_unchanged_on; [exact Hunc_tail | intros i Hi; right; cbn [size_chunk] in Hi; lia | exact Hst_py6].
  - unfold OpGoalSpec.OBJ_POSZ_OFF.
    eapply mhs_load_unchanged_on; [exact Hunc_tail | intros i Hi; right; cbn [size_chunk] in Hi; lia | exact Hst_pz].
  - eapply Mem.unchanged_on_trans; [exact Hunc16 |].
    eapply Mem.unchanged_on_implies; [exact Hunc_tail | intros b0 o0 [Hnb | Ho] _; [left; exact Hnb | right; lia]].
Qed.

(* ======================================================================= *)
(* 4. Operational `ClightBigstep` on `mario.f_update_and_return_cap_flags` *)
(*    and `mario.f_mario_update_hitbox_and_cap_model`                      *)
(* ======================================================================= *)

(** **FULL `eval_funcall` ON `mario.f_update_and_return_cap_flags` WHEN `capTimer = 0`**:
    In JRB Area 1 (no cap boxes), `m->capTimer = 0`, so `update_and_return_cap_flags`
    takes the `Sskip` branch and returns `m->flags` with `tr = E0` and `m' = m`! *)
Theorem op_update_and_return_cap_flags_capTimer0_pure :
  forall lp m b_ms fl tr m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    Mem.load Mint32 m b_ms MHS_MS_FLAGS_OFF = Some (Vint fl) ->
    Mem.load Mint16unsigned m b_ms MHS_MS_CAPTIMER_OFF = Some (Vint Int.zero) ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal mario.f_update_and_return_cap_flags) [Vptr b_ms Ptrofs.zero] tr m' vres ->
    tr = E0 /\ m' = m /\ vres = Vint fl.
Proof.
  intros lp m b_ms fl tr m' vres Hcore Hfl Hct Hfun.
  destruct (jrb_linked_core_has_mario_hitbox_cenv lp Hcore) as (Hms & _).
  destruct Hms as (co_ms & Hco_ms & Hsu_ms & Hfo_fl & _ & _ & _ & _ & _ & _ & _ & _ & Hfo_ct & _).
  inv Hfun.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [fn_vars fn_params fn_temps mario.f_update_and_return_cap_flags] in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps] in Hb; injection Hb as <- end.
  match goal with Hfr : Mem.free_list _ _ = Some _ |- _ =>
    cbn [blocks_of_env PTree.elements PTree.xelements map Mem.free_list] in Hfr;
    injection Hfr as <- end.
  cbn [fn_body mario.f_update_and_return_cap_flags] in *.
  (* 1. `_flags = _m->flags` *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._flags _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._flags _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Efield _ mario._flags _) _ |- _ =>
    inv He;
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; clean_typeof end;
    match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end;
    match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._m _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    resolve_temp_lookup;
    repeat match goal with
    | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
    | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
    end;
    inv_deref_any;
    rewrite (mhs_ptrofs_zero_add MHS_MS_FLAGS_OFF ltac:(unfold MHS_MS_FLAGS_OFF; rewrite mhs_ptrofs_max_unsigned; lia)) in *;
    rewrite Hfl in *;
    match goal with E : Some (Vint fl) = Some _ |- _ => injection E; intros; subst end end.
  (* 2. `_t'5 = _m->capTimer; if (_t'5 > 0) ... else Sskip` -> takes `Sskip` *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset mario._t'5 _) _) (Sreturn _)) _ _ _ _ |- _ =>
    inv Hsq; [|
      match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'5 _) _) _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
        inv H1; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end];
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'5 _) _ _ _ Out_normal |- _ => inv Hs end;
        match goal with He : eval_expr _ _ _ _ (Efield _ mario._capTimer _) _ |- _ =>
          inv He;
          match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; clean_typeof end;
          match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end;
          match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end;
          match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._m _) _ |- _ =>
            inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
          resolve_temp_lookup;
          repeat match goal with
          | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
          | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
          end;
          inv_deref_any;
          rewrite (mhs_ptrofs_zero_add MHS_MS_CAPTIMER_OFF ltac:(unfold MHS_MS_CAPTIMER_OFF; rewrite mhs_ptrofs_max_unsigned; lia)) in *;
          rewrite Hct in *;
          match goal with E : Some (Vint Int.zero) = Some _ |- _ => injection E; intros; subst end end;
        match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Ogt _ _ _) _ Sskip) _ _ _ _ |- _ => inv Hi end;
        match goal with Hg : eval_expr _ _ _ _ (Ebinop Ogt _ _ _) _ |- _ =>
          inv Hg; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
        match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._t'5 _) _ |- _ =>
          inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
        resolve_temp_lookup;
        match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 0) tint) _ |- _ =>
          inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
        match goal with Hop : sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ =>
          cbn [typeof sem_binary_operation sem_cmp classify_cmp sem_binarith classify_binarith tushort tint Val.of_bool Int.lt] in Hop;
          injection Hop; intros; subst end;
        match goal with Hbv : bool_val _ _ _ = Some _ |- _ =>
          cbn [typeof] in Hbv; apply mhs_bool_val_vfalse in Hbv; subst end;
        cbv iota in *;
        match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end end] end.
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'5 _) _) _ _ _ Out_normal |- _ =>
    inv H1; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'5 _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Efield _ mario._capTimer _) _ |- _ =>
    inv He;
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; clean_typeof end;
    match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end;
    match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._m _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    resolve_temp_lookup;
    repeat match goal with
    | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
    | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
    end;
    inv_deref_any;
    rewrite (mhs_ptrofs_zero_add MHS_MS_CAPTIMER_OFF ltac:(unfold MHS_MS_CAPTIMER_OFF; rewrite mhs_ptrofs_max_unsigned; lia)) in *;
    rewrite Hct in *;
    match goal with E : Some (Vint Int.zero) = Some _ |- _ => injection E; intros; subst end end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Ogt _ _ _) _ Sskip) _ _ _ Out_normal |- _ => inv Hi end.
  match goal with Hg : eval_expr _ _ _ _ (Ebinop Ogt _ _ _) _ |- _ =>
    inv Hg; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._t'5 _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  resolve_temp_lookup.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 0) tint) _ |- _ =>
    inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hop : sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation sem_cmp classify_cmp sem_binarith classify_binarith tushort tint Val.of_bool Int.lt] in Hop;
    injection Hop; intros; subst end.
  match goal with Hbv : bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hbv; apply mhs_bool_val_vfalse in Hbv; subst end.
  cbv iota in *.
  match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ Out_normal |- _ => inv Hsk end.
  (* 3. `return _flags` *)
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn (Some (Etempvar mario._flags tuint))) _ _ _ _ |- _ => inv Hr end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._flags tuint) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  resolve_temp_lookup.
  match goal with Ho : outcome_result_value _ _ _ _ |- _ =>
    cbn [outcome_result_value fn_return mario.f_update_and_return_cap_flags typeof sem_cast classify_cast cast_int_int tuint] in Ho;
    destruct Ho as [_ Hca]; injection Hca; intros; subst end.
  repeat (rewrite E0_left || rewrite E0_right).
  repeat split; reflexivity.
Qed.

(** Pin the exact hitbox-height substatement inside `mario.f_mario_update_hitbox_and_cap_model`,
    and verify `execute_mario_action` calls `mario_update_hitbox_and_cap_model`! *)
Definition s_mario_update_hitbox_height : statement :=
  Ssequence
    (Sset mario._t'9
      (Efield
        (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
          (Tstruct mario._MarioState noattr)) mario._action tuint))
    (Sifthenelse
      (Ebinop Oand (Etempvar mario._t'9 tuint)
        (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 15) tint) tint) tuint)
      (Ssequence
        (Sset mario._t'11
          (Efield
            (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
              (Tstruct mario._MarioState noattr)) mario._marioObj
            (tptr (Tstruct mario._Object noattr))))
        (Sassign
          (Efield
            (Ederef (Etempvar mario._t'11 (tptr (Tstruct mario._Object noattr)))
              (Tstruct mario._Object noattr)) mario._hitboxHeight tfloat)
          (Econst_single (Float32.of_bits (Int.repr 1120403456)) tfloat)))
      (Ssequence
        (Sset mario._t'10
          (Efield
            (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
              (Tstruct mario._MarioState noattr)) mario._marioObj
            (tptr (Tstruct mario._Object noattr))))
        (Sassign
          (Efield
            (Ederef (Etempvar mario._t'10 (tptr (Tstruct mario._Object noattr)))
              (Tstruct mario._Object noattr)) mario._hitboxHeight tfloat)
          (Econst_single (Float32.of_bits (Int.repr 1126170624)) tfloat)))).

Definition extract_hitbox_height_stmt (s : statement) : option statement :=
  match s with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _
      (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence s_hh _)))))))) => Some s_hh
  | _ => None
  end.

Theorem s_mario_update_hitbox_height_pinned :
  extract_hitbox_height_stmt (fn_body mario.f_mario_update_hitbox_and_cap_model) =
    Some s_mario_update_hitbox_height /\
  OpMovingHandlers.stmt_calls_fn mario._mario_update_hitbox_and_cap_model
    (fn_body mario.f_execute_mario_action) = true.
Proof. vm_compute. split; reflexivity. Qed.

(** **OPERATIONAL `exec_stmt` ON `s_mario_update_hitbox_height`**:
    Unconditionally (for ANY cap/invincibility state!), executing the pinned
    hitbox-height substatement of `mario.f_mario_update_hitbox_and_cap_model`
    sets `m->marioObj->hitboxHeight (@508)` to:
    - **`MARIO_HEIGHT_SHORT_F32` (`100.0f`)** when `m->action & ACT_FLAG_SHORT_HITBOX <> 0`;
    - **`MARIO_HEIGHT_NORMAL_F32` (`160.0f`)** when `m->action & ACT_FLAG_SHORT_HITBOX = 0`;
    and leaves EVERY byte outside `(b_obj, 508..512)` 100% UNCHANGED! *)
Theorem op_mario_update_hitbox_height_stmt_exec :
  forall ge le m b_ms b_obj act tr le' m' out,
    mario_hitbox_cenv (genv_cenv ge) ->
    le ! mario._m = Some (Vptr b_ms Ptrofs.zero) ->
    Mem.load Mint32 m b_ms MHS_MS_ACTION_OFF = Some (Vint act) ->
    Mem.load Mint32 m b_ms MHS_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero) ->
    exec_stmt function_entry2 ge empty_env le m s_mario_update_hitbox_height tr le' m' out ->
    tr = E0 /\ out = Out_normal /\
    le' ! mario._m = le ! mario._m /\
    le' ! mario._bodyState = le ! mario._bodyState /\
    Mem.load Mfloat32 m' b_obj OpGoalSpec.OBJ_HHEIGHT_OFF =
      Some (Vsingle (if Int.eq (Int.and act (Int.repr c_ACT_FLAG_SHORT_HITBOX)) Int.zero
                     then MARIO_HEIGHT_NORMAL_F32
                     else MARIO_HEIGHT_SHORT_F32)) /\
    Mem.unchanged_on (fun b o => b <> b_obj \/ o < 508 \/ 512 <= o) m m'.
Proof.
  intros ge le m b_ms b_obj act tr le' m' out Hce Hlem Hact Hmo Hst.
  destruct Hce as (Hms & Hob & _).
  destruct Hms as (co_ms & Hco_ms & Hsu_ms & _ & Hfo_ac & _ & _ & _ & _ & Hfo_mo & _).
  destruct Hob as (co_ob & Hco_ob & Hsu_ob & _ & _ & _ & Hfo_hh & _).
  unfold s_mario_update_hitbox_height in Hst.
  inv Hst; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'9 _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Efield _ mario._action _) _ |- _ =>
    inv He;
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; clean_typeof end;
    match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end;
    match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._m _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    rewrite Hlem in *; match goal with E : Some (Vptr b_ms Ptrofs.zero) = Some _ |- _ => first [subst_rhs2 E | subst_rhs E] end;
    repeat match goal with
    | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
    | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
    end;
    inv_deref_any;
    rewrite (mhs_ptrofs_zero_add MHS_MS_ACTION_OFF ltac:(unfold MHS_MS_ACTION_OFF; rewrite mhs_ptrofs_max_unsigned; lia)) in *;
    rewrite Hact in *;
    match goal with E : Some (Vint act) = Some _ |- _ => subst_rhs E end end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oand _ _ _) _ _) _ _ _ _ |- _ => inv Hi end.
  match goal with Ha : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ =>
    inv Ha; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._t'9 _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  resolve_temp_lookup.
  match goal with Hsh : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ =>
    inv Hsh; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hc1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) tint) _ |- _ =>
    inv Hc1; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hc15 : eval_expr _ _ _ _ (Econst_int (Int.repr 15) tint) _ |- _ =>
    inv Hc15; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  match goal with Hop : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hop; rewrite mhs_sem_shl_1_15_any in Hop; injection Hop; intros; subst end.
  match goal with Hop : sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hop; rewrite mhs_sem_and_tuint_tint in Hop; injection Hop; intros; subst end.
  match goal with Hbv : bool_val (Vint _) _ _ = Some _ |- _ =>
    cbn [typeof] in Hbv; apply mhs_bool_val_tuint in Hbv; subst end.
  destruct (Int.eq (Int.and act (Int.repr c_ACT_FLAG_SHORT_HITBOX)) Int.zero) eqn:Esh; cbn [negb] in *; cbv iota in *.
  - (* `ACT_FLAG_SHORT_HITBOX == 0` -> `hitboxHeight = 160.0f` *)
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'10 _) _) _ _ _ _ |- _ =>
      inv Hsq; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'10 _) _ _ _ Out_normal |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Efield _ mario._marioObj _) _ |- _ =>
      inv He;
      match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; clean_typeof end;
      match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end;
      match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end;
      match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._m _) _ |- _ =>
        inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      rewrite PTree.gso in * by fast_id_neq; rewrite Hlem in *;
      match goal with E : Some (Vptr b_ms Ptrofs.zero) = Some _ |- _ => first [subst_rhs2 E | subst_rhs E] end;
      repeat match goal with
      | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
      | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
      end;
      inv_deref_any;
      rewrite (mhs_ptrofs_zero_add MHS_MS_MARIOOBJ_OFF ltac:(unfold MHS_MS_MARIOOBJ_OFF; rewrite mhs_ptrofs_max_unsigned; lia)) in *;
      rewrite Hmo in *;
      match goal with E : Some (Vptr b_obj Ptrofs.zero) = Some _ |- _ => subst_rhs E end end.
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ mario._hitboxHeight _) _) _ _ _ _ |- _ => inv Ha end.
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ mario._hitboxHeight _) _ _ _ |- _ => inv Hl; clean_typeof end.
    match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end.
    match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._t'10 _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    resolve_temp_lookup.
    match goal with Hc : eval_expr _ _ _ _ (Econst_single _ tfloat) _ |- _ =>
      inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    repeat match goal with
    | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
    | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
    end.
    match goal with Hca : sem_cast _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hca; rewrite mhs_sem_cast_f32_id in Hca; injection Hca; intros; subst end.
    inv_assign_any.
    rewrite (mhs_ptrofs_zero_add MHS_OBJ_HHEIGHT_OFF ltac:(unfold MHS_OBJ_HHEIGHT_OFF; rewrite mhs_ptrofs_max_unsigned; lia)) in *.
    rewrite mhs_f32_160_eq in *.
    match goal with Hst : Mem.store Mfloat32 _ b_obj MHS_OBJ_HHEIGHT_OFF (Vsingle MARIO_HEIGHT_NORMAL_F32) = Some _ |- _ => rename Hst into Hst_hh end.
    repeat (rewrite E0_left || rewrite E0_right).
    split_and; [reflexivity | reflexivity | | | |].
    + repeat (rewrite PTree.gso by fast_id_neq); first [exact Hlem | reflexivity].
    + repeat (rewrite PTree.gso by fast_id_neq); first [exact Hlem | reflexivity].
    + unfold OpGoalSpec.OBJ_HHEIGHT_OFF. exact (Mem.load_store_same _ _ _ _ _ _ Hst_hh).
    + eapply Mem.store_unchanged_on; [exact Hst_hh |].
      intros i Hi HP; destruct HP as [Hnb | Ho]; [exact (Hnb eq_refl) | unfold MHS_OBJ_HHEIGHT_OFF in *; cbn [size_chunk] in *; lia].
  - (* `ACT_FLAG_SHORT_HITBOX <> 0` -> `hitboxHeight = 100.0f` *)
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'11 _) _) _ _ _ _ |- _ =>
      inv Hsq; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'11 _) _ _ _ Out_normal |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Efield _ mario._marioObj _) _ |- _ =>
      inv He;
      match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; clean_typeof end;
      match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end;
      match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end;
      match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._m _) _ |- _ =>
        inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      rewrite PTree.gso in * by fast_id_neq; rewrite Hlem in *;
      match goal with E : Some (Vptr b_ms Ptrofs.zero) = Some _ |- _ => first [subst_rhs2 E | subst_rhs E] end;
      repeat match goal with
      | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
      | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
      end;
      inv_deref_any;
      rewrite (mhs_ptrofs_zero_add MHS_MS_MARIOOBJ_OFF ltac:(unfold MHS_MS_MARIOOBJ_OFF; rewrite mhs_ptrofs_max_unsigned; lia)) in *;
      rewrite Hmo in *;
      match goal with E : Some (Vptr b_obj Ptrofs.zero) = Some _ |- _ => subst_rhs E end end.
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ mario._hitboxHeight _) _) _ _ _ _ |- _ => inv Ha end.
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ mario._hitboxHeight _) _ _ _ |- _ => inv Hl; clean_typeof end.
    match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end.
    match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._t'11 _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    resolve_temp_lookup.
    match goal with Hc : eval_expr _ _ _ _ (Econst_single _ tfloat) _ |- _ =>
      inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    repeat match goal with
    | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
    | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
    end.
    match goal with Hca : sem_cast _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hca; rewrite mhs_sem_cast_f32_id in Hca; injection Hca; intros; subst end.
    inv_assign_any.
    rewrite (mhs_ptrofs_zero_add MHS_OBJ_HHEIGHT_OFF ltac:(unfold MHS_OBJ_HHEIGHT_OFF; rewrite mhs_ptrofs_max_unsigned; lia)) in *.
    rewrite mhs_f32_100_eq in *.
    match goal with Hst : Mem.store Mfloat32 _ b_obj MHS_OBJ_HHEIGHT_OFF (Vsingle MARIO_HEIGHT_SHORT_F32) = Some _ |- _ => rename Hst into Hst_hh end.
    repeat (rewrite E0_left || rewrite E0_right).
    split_and; [reflexivity | reflexivity | | | |].
    + repeat (rewrite PTree.gso by fast_id_neq); first [exact Hlem | reflexivity].
    + repeat (rewrite PTree.gso by fast_id_neq); first [exact Hlem | reflexivity].
    + unfold OpGoalSpec.OBJ_HHEIGHT_OFF. exact (Mem.load_store_same _ _ _ _ _ _ Hst_hh).
    + eapply Mem.store_unchanged_on; [exact Hst_hh |].
      intros i Hi HP; destruct HP as [Hnb | Ho]; [exact (Hnb eq_refl) | unfold MHS_OBJ_HHEIGHT_OFF in *; cbn [size_chunk] in *; lia].
Qed.

(* Helper: any `Sassign` to `_bodyState->fld` writes ONLY inside block `b_body` *)
Lemma exec_assign_bodystate_field :
  forall ge le m b_body fld ty e_rhs tr le' m' out,
    le ! mario._bodyState = Some (Vptr b_body Ptrofs.zero) ->
    exec_stmt function_entry2 ge empty_env le m
      (Sassign (Efield (Ederef (Etempvar mario._bodyState (tptr (Tstruct mario._MarioBodyState noattr)))
                          (Tstruct mario._MarioBodyState noattr)) fld ty) e_rhs)
      tr le' m' out ->
    tr = E0 /\ out = Out_normal /\ le' = le /\
    Mem.unchanged_on (fun b _ => b <> b_body) m m'.
Proof.
  intros ge le m b_body fld ty e_rhs tr le' m' out Hbs Hst.
  inv Hst.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ fld _) _ _ _ |- _ => inv Hl; clean_typeof end.
  match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end.
  match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._bodyState _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  rewrite Hbs in *; match goal with E : Some (Vptr b_body Ptrofs.zero) = Some _ |- _ => first [subst_rhs2 E | subst_rhs E] end.
  split_and; [reflexivity | reflexivity | reflexivity |].
  match goal with Ha : assign_loc _ _ _ b_body _ _ _ _ |- _ => inv Ha end.
  - cbn [Mem.storev] in *. eapply Mem.store_unchanged_on; [eassumption | intros i _ Hnb; exact (Hnb eq_refl)].
  - eapply Mem.storebytes_unchanged_on; [eassumption | intros i _ Hnb; exact (Hnb eq_refl)].
  - match goal with Hb : _ |- _ => match type of Hb with context [store_bitfield] => inv Hb end end.
    cbn [Mem.storev] in *. eapply Mem.store_unchanged_on; [eassumption | intros i _ Hnb; exact (Hnb eq_refl)].
Qed.

(* Helper: any `Ssequence (Sset t _) (Sassign (_bodyState->fld) _)` preserves `b <> b_body` *)
Lemma exec_set_assign_bodystate_field :
  forall ge le m b_body t e_tmp fld ty e_rhs tr le' m' out,
    t <> mario._m -> t <> mario._bodyState -> t <> mario._flags ->
    le ! mario._bodyState = Some (Vptr b_body Ptrofs.zero) ->
    exec_stmt function_entry2 ge empty_env le m
      (Ssequence (Sset t e_tmp)
        (Sassign (Efield (Ederef (Etempvar mario._bodyState (tptr (Tstruct mario._MarioBodyState noattr)))
                            (Tstruct mario._MarioBodyState noattr)) fld ty) e_rhs))
      tr le' m' out ->
    tr = E0 /\ out = Out_normal /\
    le' ! mario._m = le ! mario._m /\
    le' ! mario._bodyState = le ! mario._bodyState /\
    le' ! mario._flags = le ! mario._flags /\
    Mem.unchanged_on (fun b _ => b <> b_body) m m'.
Proof.
  intros ge le m b_body t e_tmp fld ty e_rhs tr le' m' out Hm Hbs_ne Hfl Hbs Hst.
  inv Hst; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset t _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
    eapply (exec_assign_bodystate_field _ _ _ b_body) in Ha;
    [ destruct Ha as (-> & -> & -> & Hunc)
    | rewrite PTree.gso by exact (not_eq_sym Hbs_ne); exact Hbs ] end.
  rewrite !E0_left.
  split_and; [reflexivity | reflexivity | rewrite PTree.gso by auto; reflexivity | rewrite PTree.gso by auto; reflexivity | rewrite PTree.gso by auto; reflexivity | exact Hunc].
Qed.

(** **FULL `eval_funcall` ON `mario.f_mario_update_hitbox_and_cap_model`**:
    Inside ANY `JRBLinkCore.jrb_linked_core lp`, calling
    `Internal mario.f_mario_update_hitbox_and_cap_model` on `[Vptr b_ms Ptrofs.zero]`
    with `m->capTimer = 0` (JRB has no cap boxes), `m->marioBodyState = Vptr b_body Ptrofs.zero`,
    `gMarioState = Vptr b_ms Ptrofs.zero`, `m->marioObj = Vptr b_obj Ptrofs.zero`,
    and disjoint blocks (`b_body <> b_obj`, `b_body <> b_ms`, `b_obj <> b_ms`, `b_body <> b_gm`, `b_obj <> b_gm`):
    - `tr = E0` and `vres = Vundef`;
    - **`o->hitboxHeight (@508) = 100.0f`** (`MARIO_HEIGHT_SHORT_F32`) when
      `m->action & ACT_FLAG_SHORT_HITBOX <> 0`, and **`160.0f`** (`MARIO_HEIGHT_NORMAL_F32`) otherwise;
    - **`Mem.unchanged_on (fun b o => (b <> b_body /\ b <> b_obj) \/ (b = b_obj /\ ((4 <= o /\ o < 508) \/ 512 <= o))) m m'`**
      (every byte of `b_obj` outside `header.gfx.node.flags [2..4)` and `hitboxHeight [508..512)` —
      including `oPosX/Y/Z (@160..168)`, `hitboxRadius (@504)`, `hitboxDownOffset (@520)` —
      AND ALL of `MarioState` (`b_ms`), ALL of `gSaveBuffer`, and Star 3 are **100% UNCHANGED**!). *)
Theorem op_mario_update_hitbox_and_cap_model_exec :
  forall lp m b_gm b_ms b_obj b_body fl act tr m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    b_body <> b_obj -> b_body <> b_ms -> b_obj <> b_ms -> b_body <> b_gm -> b_obj <> b_gm ->
    Mem.load Mint32 m b_gm 0 = Some (Vptr b_ms Ptrofs.zero) ->
    Mem.load Mint32 m b_ms MHS_MS_FLAGS_OFF = Some (Vint fl) ->
    Mem.load Mint32 m b_ms MHS_MS_ACTION_OFF = Some (Vint act) ->
    Mem.load Mint32 m b_ms MHS_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 m b_ms MHS_MS_BODYSTATE_OFF = Some (Vptr b_body Ptrofs.zero) ->
    Mem.load Mint16unsigned m b_ms MHS_MS_CAPTIMER_OFF = Some (Vint Int.zero) ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal mario.f_mario_update_hitbox_and_cap_model) [Vptr b_ms Ptrofs.zero] tr m' vres ->
    tr = E0 /\
    vres = Vundef /\
    Mem.load Mfloat32 m' b_obj OpGoalSpec.OBJ_HHEIGHT_OFF =
      Some (Vsingle (if Int.eq (Int.and act (Int.repr c_ACT_FLAG_SHORT_HITBOX)) Int.zero
                     then MARIO_HEIGHT_NORMAL_F32
                     else MARIO_HEIGHT_SHORT_F32)) /\
    Mem.unchanged_on
      (fun b o => (b <> b_body /\ b <> b_obj) \/ (b = b_obj /\ ((4 <= o /\ o < 508) \/ 512 <= o))) m m'.
Proof.
  intros lp m b_gm b_ms b_obj b_body fl act tr m' vres
         Hcore Hsym_gm Hne_bo Hne_bm Hne_om Hne_bg Hne_og
         Hld_gm Hfl Hact Hmo Hbs Hct Hfun.
  pose proof (jrb_linked_core_has_mario_hitbox_cenv lp Hcore) as Hce.
  destruct (linked_core_preserves_mario_hitbox_sync lp Hcore)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hres_cap & _).
  destruct Hres_cap as (b_cap & Hsym_cap & Hfn_cap).
  destruct Hce as (Hms_ce & Hob_ce & Hon_ce & Hgo_ce & Hgn_ce & Hbs_ce & Hu727_ce).
  assert (Hce_all : mario_hitbox_cenv (genv_cenv (globalenv lp)))
    by (repeat split; assumption).
  destruct Hms_ce as (co_ms & Hco_ms & Hsu_ms & _ & _ & _ & _ & _ & _ & Hfo_mo & Hfo_bs & _).
  destruct Hob_ce as (co_ob & Hco_ob & Hsu_ob & Hfo_hd & _).
  destruct Hon_ce as (co_on & Hco_on & Hsu_on & Hfo_gfx).
  destruct Hgo_ce as (co_go & Hco_go & Hsu_go & Hfo_nd & _).
  destruct Hgn_ce as (co_gn & Hco_gn & Hsu_gn & Hfo_gfl).
  inv Hfun.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [fn_vars fn_params fn_temps mario.f_mario_update_hitbox_and_cap_model] in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps] in Hb; injection Hb as <- end.
  match goal with Hfr : Mem.free_list _ _ = Some _ |- _ =>
    cbn [blocks_of_env PTree.elements PTree.xelements map Mem.free_list] in Hfr;
    injection Hfr as <- end.
  cbn [fn_body mario.f_mario_update_hitbox_and_cap_model] in *.
  set (Pframe := fun (b : block) (o : Z) =>
    (b <> b_body /\ b <> b_obj) \/ (b = b_obj /\ ((4 <= o /\ o < 508) \/ 512 <= o))).
  assert (Hbody_to_P : forall mA mB,
      Mem.unchanged_on (fun b _ => b <> b_body) mA mB -> Mem.unchanged_on Pframe mA mB).
  { intros mA mB Hu_ab. eapply Mem.unchanged_on_implies; [exact Hu_ab |].
    intros b0 o0 [[Hnb _] | [-> _]] _; [exact Hnb | exact (not_eq_sym Hne_bo)]. }
  (* Step 1: `_bodyState = _m->marioBodyState` *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._bodyState _) _) _ _ _ _ |- _ =>
    inv Hsq; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._bodyState _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Efield _ mario._marioBodyState _) _ |- _ =>
    inv He;
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; clean_typeof end;
    match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end;
    match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._m _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    resolve_temp_lookup;
    repeat match goal with
    | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
    | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
    end;
    inv_deref_any;
    rewrite (mhs_ptrofs_zero_add MHS_MS_BODYSTATE_OFF ltac:(unfold MHS_MS_BODYSTATE_OFF; rewrite mhs_ptrofs_max_unsigned; lia)) in *;
    rewrite Hbs in *;
    match goal with E : Some (Vptr b_body Ptrofs.zero) = Some _ |- _ => first [subst_rhs2 E | subst_rhs E] end end.
  (* Step 2: `_flags = update_and_return_cap_flags(_m)` -> pure (`m1 = m, tr = E0`) *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Scall (Some mario._t'1) _ _) (Sset mario._flags _)) _) _ _ _ _ |- _ =>
    inv Hsq; [|
      match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
        inv H1;
        [ match goal with Hs0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs0; congruence end
        | match goal with Hc0 : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc0; congruence end ] end] end.
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some mario._t'1) _ _) (Sset mario._flags _)) _ _ _ Out_normal |- _ =>
    inv H1; [| match goal with Hc0 : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc0; congruence end] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some mario._t'1) _ _) _ _ _ Out_normal |- _ => inv Hc end.
  cbn [set_opttemp] in *.
  match goal with He : eval_expr _ _ _ _ (Evar mario._update_and_return_cap_flags _) _ |- _ =>
    inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
    inv_deref_any; rewrite Hsym_cap in *;
    match goal with E : Some b_cap = Some _ |- _ => subst_rhs E end end.
  match goal with Hff : Genv.find_funct _ (Vptr _ Ptrofs.zero) = Some _ |- _ =>
    rewrite Hfn_cap in Hff; injection Hff; intros; subst end.
  match goal with Hcf : classify_fun _ = fun_case_f _ _ _ |- _ =>
    cbn [typeof classify_fun] in Hcf; injection Hcf; intros; subst end.
  match goal with Hel : eval_exprlist _ _ _ _ ((Etempvar mario._m _) :: nil) _ _ |- _ =>
    inv Hel;
    match goal with Hel2 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hel2 end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._m _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    resolve_temp_lookup;
    match goal with Hca : sem_cast (Vptr b_ms Ptrofs.zero) _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hca; unfold tptr in Hca;
      rewrite mhs_sem_cast_ptr_id in Hca by (left; eexists; eexists; reflexivity);
      injection Hca; intros; subst end end.
  match goal with Hcall : eval_funcall _ _ ?m0 (Internal mario.f_update_and_return_cap_flags) _ _ _ _ |- _ =>
    destruct (op_update_and_return_cap_flags_capTimer0_pure lp m0 b_ms fl _ _ _ Hcore Hfl Hct Hcall)
      as (-> & -> & ->) end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._flags _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._t'1 _) _ |- _ =>
    inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
  resolve_temp_lookup.
  (* Track `le ! _m` and `le ! _bodyState` and `le ! _flags` across Steps 3..8 *)
  match goal with Hrem : exec_stmt _ _ empty_env ?le2 _ _ _ _ _ _ |- _ =>
    assert (Hlem2 : le2 ! mario._m = Some (Vptr b_ms Ptrofs.zero)) by (repeat (rewrite PTree.gso by fast_id_neq); rewrite PTree.gss; reflexivity);
    assert (Hlbs2 : le2 ! mario._bodyState = Some (Vptr b_body Ptrofs.zero)) by (repeat (rewrite PTree.gso by fast_id_neq); rewrite PTree.gss; reflexivity) end.
  (* Reusable tactic for Steps 3, 4, 5, 7, 8 (each `if (...) <bodystate write> else Sskip`) *)
  Ltac step_if_bodystate lp b_ms b_body Pframe Hlem Hlbs Hbody_to_P Hunc_out :=
    let handle_branch Hbr :=
      first
      [ inv Hbr; split; [reflexivity | split; [reflexivity | split; [exact Hlem | split; [exact Hlbs | apply Mem.unchanged_on_refl]]]]
      | destruct (exec_assign_bodystate_field _ _ _ _ _ _ _ _ _ _ _ Hlbs Hbr) as (-> & -> & -> & Hu);
        split; [reflexivity | split; [reflexivity | split; [exact Hlem | split; [exact Hlbs | exact (Hbody_to_P _ _ Hu)]]]]
      | eapply (exec_set_assign_bodystate_field _ _ _ b_body) in Hbr;
        [ destruct Hbr as (-> & -> & Hlm & Hlb & _ & Hu);
          rewrite Hlem in Hlm; rewrite Hlbs in Hlb;
          split; [reflexivity | split; [reflexivity | split; [exact Hlm | split; [exact Hlb | exact (Hbody_to_P _ _ Hu)]]]]
        | fast_id_neq | fast_id_neq | fast_id_neq | exact Hlbs ]
      | inv Hbr; lazymatch goal with Hbr2 : exec_stmt _ _ _ _ _ (if ?b2 then _ else _) _ _ _ _ |- _ =>
          destruct b2; cbv iota in *;
          (eapply (exec_assign_bodystate_field _ _ _ b_body) in Hbr2;
           [ destruct Hbr2 as (-> & -> & -> & Hu);
             split; [reflexivity | split; [reflexivity | split; [exact Hlem | split; [exact Hlbs | exact (Hbody_to_P _ _ Hu)]]]]
           | exact Hlbs ]) end ] in
    lazymatch goal with Hsq : exec_stmt _ _ empty_env ?le_c ?m_c (Ssequence (Sifthenelse ?ec ?st ?sf) ?srest) _ _ _ _ |- _ =>
      assert (Hif : forall tr_i le_i m_i out_i,
          exec_stmt function_entry2 (globalenv lp) empty_env le_c m_c (Sifthenelse ec st sf) tr_i le_i m_i out_i ->
          tr_i = E0 /\ out_i = Out_normal /\
          le_i ! mario._m = Some (Vptr b_ms Ptrofs.zero) /\
          le_i ! mario._bodyState = Some (Vptr b_body Ptrofs.zero) /\
          Mem.unchanged_on Pframe m_c m_i);
      [ intros tr_i le_i m_i out_i Hi; inv Hi;
        lazymatch goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
          destruct b; cbv iota in *; handle_branch Hbr end
      | inv Hsq;
        [ match goal with Hi0 : exec_stmt _ _ _ _ _ (Sifthenelse ec st sf) _ _ _ Out_normal |- _ =>
            destruct (Hif _ _ _ _ Hi0) as (-> & _ & Hlem_n & Hlbs_n & Hunc_out);
            clear Hif Hlem Hlbs; rename Hlem_n into Hlem; rename Hlbs_n into Hlbs end
        | match goal with Hi0 : exec_stmt _ _ _ _ _ (Sifthenelse ec st sf) _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
            destruct (Hif _ _ _ _ Hi0) as (_ & Ho & _); congruence end ] ] end.
  (* Steps 3, 4, 5: `MARIO_VANISH_CAP`, `MARIO_METAL_CAP`, `MARIO_METAL_SHOCK` *)
  step_if_bodystate lp b_ms b_body Pframe Hlem2 Hlbs2 Hbody_to_P Hunc3.
  step_if_bodystate lp b_ms b_body Pframe Hlem2 Hlbs2 Hbody_to_P Hunc4.
  step_if_bodystate lp b_ms b_body Pframe Hlem2 Hlbs2 Hbody_to_P Hunc5.
  match type of Hunc3 with Mem.unchanged_on _ ?mA _ =>
  match type of Hunc5 with Mem.unchanged_on _ _ ?mB =>
    assert (Hunc35 : Mem.unchanged_on Pframe mA mB) by (eapply Mem.unchanged_on_trans; [exact Hunc3 | eapply Mem.unchanged_on_trans; [exact Hunc4 | exact Hunc5]])
  end end.
  (* Step 6: `if ((m->invincTimer >= 3) && (gGlobalTimer & 1)) gMarioState->marioObj->header.gfx.node.flags |= 16` *)
  assert (Hld_gm5 : Mem.load Mint32 _ b_gm 0 = Some (Vptr b_ms Ptrofs.zero))
    by (eapply mhs_load_unchanged_on; [exact Hunc35 | intros; left; split; [exact (not_eq_sym Hne_bg) | exact (not_eq_sym Hne_og)] | exact Hld_gm]).
  assert (Hmo5 : Mem.load Mint32 _ b_ms MHS_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero))
    by (eapply mhs_load_unchanged_on; [exact Hunc35 | intros; left; split; [exact (not_eq_sym Hne_bm) | exact (not_eq_sym Hne_om)] | exact Hmo]).
  match goal with Hsq : exec_stmt _ _ empty_env ?le5 ?m5 (Ssequence (Ssequence ?scond (Sifthenelse (Etempvar mario._t'2 tint) ?sbody Sskip)) ?srest) _ _ _ _ |- _ =>
    set (le5_cur := le5) in *; set (m5_cur := m5) in *; set (scond6 := scond) in Hsq; set (sbody6 := sbody) in Hsq end.
  assert (Hstep6 : forall tr6 le6 m6 out6,
      exec_stmt function_entry2 (globalenv lp) empty_env le5_cur m5_cur
        (Ssequence scond6 (Sifthenelse (Etempvar mario._t'2 tint) sbody6 Sskip)) tr6 le6 m6 out6 ->
      tr6 = E0 /\ out6 = Out_normal /\
      le6 ! mario._m = Some (Vptr b_ms Ptrofs.zero) /\
      le6 ! mario._bodyState = Some (Vptr b_body Ptrofs.zero) /\
      Mem.unchanged_on Pframe m5_cur m6).
  { intros tr6 le6 m6 out6 H6.
    assert (Hcond6 : forall trc lec mc outc,
        exec_stmt function_entry2 (globalenv lp) empty_env le5_cur m5_cur scond6 trc lec mc outc ->
        trc = E0 /\ mc = m5_cur /\ outc = Out_normal /\
        lec ! mario._m = Some (Vptr b_ms Ptrofs.zero) /\
        lec ! mario._bodyState = Some (Vptr b_body Ptrofs.zero)).
    { intros trc lec mc outc Hc6. subst scond6.
      inv Hc6; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end].
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'17 _) _ _ _ Out_normal |- _ => inv Hs end.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
      match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
        destruct b; cbv iota in *;
        [ inv Hbr; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end];
          match goal with Hs1 : exec_stmt _ _ _ _ _ (Sset mario._t'18 _) _ _ _ _ |- _ => inv Hs1 end;
          match goal with Hs2 : exec_stmt _ _ _ _ _ (Sset mario._t'2 _) _ _ _ _ |- _ => inv Hs2 end;
          repeat (rewrite E0_left || rewrite E0_right); repeat split; repeat (rewrite PTree.gso by fast_id_neq); assumption
        | inv Hbr; repeat (rewrite E0_left || rewrite E0_right); repeat split; repeat (rewrite PTree.gso by fast_id_neq); assumption ] end. }
    inv H6;
    [| match goal with Hc0 : exec_stmt _ _ _ _ _ scond6 _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
         destruct (Hcond6 _ _ _ _ Hc0) as (_ & _ & Ho & _); congruence end ].
    match goal with Hc0 : exec_stmt _ _ _ _ _ scond6 _ _ _ Out_normal |- _ =>
      destruct (Hcond6 _ _ _ _ Hc0) as (-> & -> & _ & Hlm6 & Hlb6) end.
    match goal with Hi6 : exec_stmt _ _ _ _ _ (Sifthenelse _ sbody6 Sskip) _ _ _ _ |- _ => inv Hi6 end.
    match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then sbody6 else Sskip) _ _ _ _ |- _ =>
      destruct b; cbv iota in *;
      [| inv Hbr; repeat (rewrite E0_left || rewrite E0_right); split_and; [reflexivity | reflexivity | exact Hlm6 | exact Hlb6 | apply Mem.unchanged_on_refl] ] end.
    subst sbody6.
    match goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'12 _) _) _ _ _ _ |- _ =>
      inv Hbr; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'12 _) _ _ _ Out_normal |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Evar mario._gMarioState _) _ |- _ =>
      inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
        inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
      inv_deref_any; rewrite Hsym_gm in *;
      match goal with E : Some b_gm = Some _ |- _ => subst_rhs E end;
      rewrite Ptrofs.unsigned_zero in *; rewrite Hld_gm5 in *;
      match goal with E : Some (Vptr b_ms Ptrofs.zero) = Some _ |- _ => first [subst_rhs2 E | subst_rhs E] end end.
    match goal with Hsq1 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'13 _) _) _ _ _ _ |- _ =>
      inv Hsq1; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'13 _) _ _ _ Out_normal |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Efield _ mario._marioObj _) _ |- _ =>
      inv He;
      match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; clean_typeof end;
      match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end;
      match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end;
      match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._t'12 _) _ |- _ =>
        inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
      resolve_temp_lookup;
      repeat match goal with
      | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
      | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
      end;
      inv_deref_any;
      rewrite (mhs_ptrofs_zero_add MHS_MS_MARIOOBJ_OFF ltac:(unfold MHS_MS_MARIOOBJ_OFF; rewrite mhs_ptrofs_max_unsigned; lia)) in *;
      rewrite Hmo5 in *;
      match goal with E : Some (Vptr b_obj Ptrofs.zero) = Some _ |- _ => first [subst_rhs2 E | subst_rhs E] end end.
    (* Pure loads `_t'14`, `_t'15`, `_t'16` *)
    repeat match goal with Hsqp : exec_stmt _ _ _ _ _ (Ssequence (Sset ?tp _) _) _ _ _ _ |- _ =>
      inv Hsqp; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end];
      match goal with Hsp : exec_stmt _ _ _ _ _ (Sset tp _) _ _ _ Out_normal |- _ => inv Hsp end end.
    match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Efield _ mario._flags tshort) _) _ _ _ _ |- _ => inv Ha end.
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ mario._flags _) _ _ _ |- _ => inv Hl; clean_typeof end.
    match goal with He1 : eval_expr _ _ _ _ (Efield _ mario._node _) _ |- _ =>
      inv He1; inv_deref_any;
      match goal with Hl1 : eval_lvalue _ _ _ _ (Efield _ mario._node _) _ _ _ |- _ => inv Hl1; clean_typeof end end.
    match goal with He2 : eval_expr _ _ _ _ (Efield _ mario._gfx _) _ |- _ =>
      inv He2; inv_deref_any;
      match goal with Hl2 : eval_lvalue _ _ _ _ (Efield _ mario._gfx _) _ _ _ |- _ => inv Hl2; clean_typeof end end.
    match goal with He3 : eval_expr _ _ _ _ (Efield _ mario._header _) _ |- _ =>
      inv He3; inv_deref_any;
      match goal with Hl3 : eval_lvalue _ _ _ _ (Efield _ mario._header _) _ _ _ |- _ => inv Hl3; clean_typeof end end.
    match goal with He4 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
      inv He4; inv_deref_any;
      match goal with Hl4 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl4 end end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._t'13 _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
    resolve_temp_lookup.
    repeat match goal with
    | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
    | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
    end.
    inv_assign_any.
    unfold MHS_OBJ_HEADER_OFF in *.
    change (Ptrofs.repr 0) with Ptrofs.zero in *.
    repeat (rewrite Ptrofs.add_zero_l in * || rewrite Ptrofs.add_zero in *).
    rewrite Ptrofs.unsigned_repr in * by (unfold MHS_OBJ_GFX_FLAGS_OFF; rewrite mhs_ptrofs_max_unsigned; lia).
    match goal with Hst : Mem.store Mint16signed _ b_obj MHS_OBJ_GFX_FLAGS_OFF _ = Some _ |- _ =>
      repeat (rewrite E0_left || rewrite E0_right);
      split_and;
      [ reflexivity | reflexivity
      | repeat (rewrite PTree.gso by fast_id_neq); exact Hlm6
      | repeat (rewrite PTree.gso by fast_id_neq); exact Hlb6
      | eapply Mem.store_unchanged_on; [exact Hst |];
        unfold Pframe; intros i Hi HP; destruct HP as [[_ Hno] | [_ Ho]]; [exact (Hno eq_refl) | unfold MHS_OBJ_GFX_FLAGS_OFF in *; cbn [size_chunk] in *; lia] ] end. }
  match goal with Hsq : exec_stmt _ _ empty_env le5_cur m5_cur (Ssequence (Ssequence scond6 _) _) _ _ _ _ |- _ =>
    inv Hsq;
    [ match goal with H6 : exec_stmt _ _ _ _ _ (Ssequence scond6 _) _ _ _ Out_normal |- _ =>
        destruct (Hstep6 _ _ _ _ H6) as (-> & _ & Hlem6 & Hlbs6 & Hunc6);
        clear Hstep6 Hlem2 Hlbs2; rename Hlem6 into Hlem2; rename Hlbs6 into Hlbs2 end
    | match goal with H6 : exec_stmt _ _ _ _ _ (Ssequence scond6 _) _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
        destruct (Hstep6 _ _ _ _ H6) as (_ & Ho & _); congruence end ] end.
  subst le5_cur m5_cur scond6 sbody6.
  (* Steps 7, 8: `MARIO_CAP_IN_HAND`, `MARIO_CAP_ON_HEAD` *)
  step_if_bodystate lp b_ms b_body Pframe Hlem2 Hlbs2 Hbody_to_P Hunc7.
  step_if_bodystate lp b_ms b_body Pframe Hlem2 Hlbs2 Hbody_to_P Hunc8.
  match type of Hunc35 with Mem.unchanged_on _ ?mA _ =>
  match type of Hunc8 with Mem.unchanged_on _ _ ?mB =>
    assert (Hunc38 : Mem.unchanged_on Pframe mA mB)
      by (eapply Mem.unchanged_on_trans; [exact Hunc35 | eapply Mem.unchanged_on_trans; [exact Hunc6 | eapply Mem.unchanged_on_trans; [exact Hunc7 | exact Hunc8]]])
  end end.
  assert (Hact8 : Mem.load Mint32 _ b_ms MHS_MS_ACTION_OFF = Some (Vint act))
    by (eapply mhs_load_unchanged_on; [exact Hunc38 | intros; left; split; [exact (not_eq_sym Hne_bm) | exact (not_eq_sym Hne_om)] | exact Hact]).
  assert (Hmo8 : Mem.load Mint32 _ b_ms MHS_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero))
    by (eapply mhs_load_unchanged_on; [exact Hunc38 | intros; left; split; [exact (not_eq_sym Hne_bm) | exact (not_eq_sym Hne_om)] | exact Hmo]).
  (* Step 9: `s_mario_update_hitbox_height` -> writes `hitboxHeight` to `100.0f` or `160.0f`! *)
  match goal with Hsq : exec_stmt _ _ empty_env ?le8 ?m8 (Ssequence ?shh ?s10) _ _ _ _ |- _ =>
    change shh with s_mario_update_hitbox_height in Hsq;
    inv Hsq;
    [ match goal with Hhh : exec_stmt _ _ empty_env le8 m8 s_mario_update_hitbox_height _ _ ?m9 Out_normal |- _ =>
        destruct (op_mario_update_hitbox_height_stmt_exec _ _ _ b_ms b_obj act _ _ _ _
                    Hce_all Hlem2 Hact8 Hmo8 Hhh)
          as (-> & _ & Hlem9 & Hlbs9 & Hres_hh9 & Hunc9);
        rewrite Hlem2 in Hlem9; rewrite Hlbs2 in Hlbs9;
        clear Hlem2 Hlbs2; rename Hlem9 into Hlem2; rename Hlbs9 into Hlbs2 end
    | match goal with Hhh : exec_stmt _ _ empty_env le8 m8 s_mario_update_hitbox_height _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
        destruct (op_mario_update_hitbox_height_stmt_exec _ _ _ b_ms b_obj act _ _ _ _
                    Hce_all Hlem2 Hact8 Hmo8 Hhh) as (_ & Ho & _); congruence end ] end.
  match type of Hunc9 with Mem.unchanged_on _ ?mA ?mB =>
    assert (Hunc9_P : Mem.unchanged_on Pframe mA mB)
  end.
  { eapply Mem.unchanged_on_implies; [exact Hunc9 |].
    intros b0 o0 [[_ Hno] | [-> Ho]] _; [left; exact Hno | right; lia]. }
  (* Step 10: `if ((m->flags & 128) && (m->fadeWarpOpacity != 255))` -> writes ONLY `b_body`! *)
  match goal with H10 : exec_stmt _ _ empty_env ?le9 ?m9 (Ssequence ?sc10 (Sifthenelse (Etempvar mario._t'3 tint) ?sb10 Sskip)) _ _ ?m_fin _ |- _ =>
    set (le9_cur := le9) in *; set (m9_cur := m9) in *; set (mfin_cur := m_fin) in *;
    set (sc10_s := sc10) in H10; set (sb10_s := sb10) in H10 end.
  assert (Hcond10 : forall trc lec mc outc,
      exec_stmt function_entry2 (globalenv lp) empty_env le9_cur m9_cur sc10_s trc lec mc outc ->
      trc = E0 /\ mc = m9_cur /\ outc = Out_normal /\
      lec ! mario._bodyState = Some (Vptr b_body Ptrofs.zero)).
  { intros trc lec mc outc Hc10. subst sc10_s.
    inv Hc10; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end].
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'7 _) _ _ _ Out_normal |- _ => inv Hs end.
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
    match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
      destruct b; cbv iota in *;
      [ inv Hbr; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end];
        match goal with Hs1 : exec_stmt _ _ _ _ _ (Sset mario._t'8 _) _ _ _ _ |- _ => inv Hs1 end;
        match goal with Hs2 : exec_stmt _ _ _ _ _ (Sset mario._t'3 _) _ _ _ _ |- _ => inv Hs2 end;
        repeat (rewrite E0_left || rewrite E0_right); repeat split; repeat (rewrite PTree.gso by fast_id_neq); exact Hlbs2
      | inv Hbr; repeat (rewrite E0_left || rewrite E0_right); repeat split; repeat (rewrite PTree.gso by fast_id_neq); exact Hlbs2 ] end. }
  match goal with H10 : exec_stmt _ _ empty_env le9_cur m9_cur (Ssequence sc10_s _) _ _ mfin_cur _ |- _ =>
    inv H10;
    [| match goal with Hc0 : exec_stmt _ _ _ _ _ sc10_s _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
         destruct (Hcond10 _ _ _ _ Hc0) as (_ & _ & Ho & _); congruence end ] end.
  match goal with Hc0 : exec_stmt _ _ _ _ _ sc10_s _ _ _ Out_normal |- _ =>
    destruct (Hcond10 _ _ _ _ Hc0) as (-> & -> & _ & Hlb10) end.
  match goal with Hi10 : exec_stmt _ _ _ _ _ (Sifthenelse _ sb10_s Sskip) _ _ _ _ |- _ => inv Hi10 end.
  match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then sb10_s else Sskip) _ _ _ _ |- _ =>
    destruct b; cbv iota in * end.
  - subst sb10_s.
    match goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset mario._t'6 _) _) _) _ _ _ _ |- _ =>
      inv Hbr;
      [| match goal with Hs1 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'6 _) _) _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
           eapply (exec_set_assign_bodystate_field _ _ _ b_body) in Hs1;
           [ destruct Hs1 as (_ & Ho & _); congruence
           | fast_id_neq | fast_id_neq | fast_id_neq | exact Hlb10 ] end ] end.
    match goal with Hs1 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'6 _) _) _ _ _ Out_normal |- _ =>
      eapply (exec_set_assign_bodystate_field _ _ _ b_body) in Hs1;
      [ destruct Hs1 as (-> & _ & _ & Hlb10b & _ & Hunc10a);
        rewrite Hlb10 in Hlb10b
      | fast_id_neq | fast_id_neq | fast_id_neq | exact Hlb10 ] end.
    match goal with Hs2 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'4 _) (Ssequence (Sset mario._t'5 _) _)) _ _ _ _ |- _ =>
      inv Hs2; [| match goal with H0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H0; congruence end] end.
    match goal with H4 : exec_stmt _ _ _ _ _ (Sset mario._t'4 _) _ _ _ Out_normal |- _ => inv H4 end.
    match goal with H5a : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'5 _) _) _ _ _ _ |- _ =>
      eapply (exec_set_assign_bodystate_field _ _ _ b_body) in H5a;
      [ destruct H5a as (-> & -> & _ & _ & _ & Hunc10b)
      | fast_id_neq | fast_id_neq | fast_id_neq
      | rewrite PTree.gso by fast_id_neq; exact Hlb10b ] end.
    assert (Hunc10 : Mem.unchanged_on (fun b _ => b <> b_body) m9_cur mfin_cur)
      by (eapply Mem.unchanged_on_trans; [exact Hunc10a | exact Hunc10b]).
    subst le9_cur m9_cur mfin_cur sc10_s.
    match goal with Ho : outcome_result_value Out_normal _ _ _ |- _ =>
      cbn [outcome_result_value fn_return mario.f_mario_update_hitbox_and_cap_model tvoid] in Ho; subst end.
    repeat (rewrite E0_left || rewrite E0_right).
    split_and; [reflexivity | reflexivity | |].
    + eapply mhs_load_unchanged_on; [exact Hunc10 | intros; exact (not_eq_sym Hne_bo) | exact Hres_hh9].
    + eapply Mem.unchanged_on_trans; [exact Hunc38 |].
      eapply Mem.unchanged_on_trans; [exact Hunc9_P | exact (Hbody_to_P _ _ Hunc10)].
  - subst le9_cur m9_cur mfin_cur sc10_s sb10_s.
    match goal with Hbr : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hbr end.
    match goal with Ho : outcome_result_value Out_normal _ _ _ |- _ =>
      cbn [outcome_result_value fn_return mario.f_mario_update_hitbox_and_cap_model tvoid] in Ho; subst end.
    repeat (rewrite E0_left || rewrite E0_right).
    split_and; [reflexivity | reflexivity | exact Hres_hh9 |].
    eapply Mem.unchanged_on_trans; [exact Hunc38 | exact Hunc9_P].
Qed.

(* ======================================================================= *)
(* 5. Discharging `mario_hitbox_synced` (`Hsync`) & Composing Directly     *)
(*    with `OpUnified0xAInvariant`                                         *)
(* ======================================================================= *)

Definition unified_state_with_mem (s : OpUnified0xAInvariant.JRBUnifiedState) (m' : mem)
  : OpUnified0xAInvariant.JRBUnifiedState :=
  OpUnified0xAInvariant.mkJRBUnifiedState
    m'
    (OpUnified0xAInvariant.us_action s)
    (OpUnified0xAInvariant.us_px s)
    (OpUnified0xAInvariant.us_py s)
    (OpUnified0xAInvariant.us_pz s)
    (OpUnified0xAInvariant.us_vx s)
    (OpUnified0xAInvariant.us_vy s)
    (OpUnified0xAInvariant.us_vz s)
    (OpUnified0xAInvariant.us_fvel s)
    (OpUnified0xAInvariant.us_region s)
    (OpUnified0xAInvariant.us_geff s).

Lemma jrb_unified_invariant_preserved_by_unchanged :
  forall bm b_save save_ofs s m' (P : block -> Z -> Prop),
    OpUnified0xAInvariant.jrb_unified_invariant bm b_save save_ofs s ->
    Mem.unchanged_on P (OpUnified0xAInvariant.us_mem s) m' ->
    (forall i, P bm i) ->
    (forall i, P b_save i) ->
    OpUnified0xAInvariant.jrb_unified_invariant bm b_save save_ofs (unified_state_with_mem s m').
Proof.
  intros bm b_save save_ofs s m' P (Hmem & Hact & Hreg) Hunc Hbm Hbs.
  unfold OpUnified0xAInvariant.jrb_unified_invariant.
  split_and; [| exact Hact | exact Hreg].
  destruct Hmem as (H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & Hf0 & Hf1 & Hf2 & Hf3 & Hf4 & Hf5 & Hf6 & sb & Hld & Hbit).
  unfold OpUnified0xAInvariant.jrb_state_in_mem; cbn [OpUnified0xAInvariant.us_mem unified_state_with_mem
    OpUnified0xAInvariant.us_action OpUnified0xAInvariant.us_px OpUnified0xAInvariant.us_py OpUnified0xAInvariant.us_pz
    OpUnified0xAInvariant.us_vx OpUnified0xAInvariant.us_vy OpUnified0xAInvariant.us_vz OpUnified0xAInvariant.us_fvel].
  split_and;
    try (eapply mhs_load_unchanged_on; [exact Hunc | intros; apply Hbm | assumption]);
    try assumption.
  exists sb; split; [eapply mhs_load_unchanged_on; [exact Hunc | intros; apply Hbs | exact Hld] | exact Hbit].
Qed.

(** **DISCHARGING `Hsync` DIRECTLY FROM `ClightBigstep` (`op_clight_hitbox_sync_discharges_Hsync`)**:
    In ANY `JRBLinkCore.jrb_linked_core lp`, starting from a memory `m0` where
    `gMarioObject` has its `bhvMario`-initialized `hitboxRadius = 37.0f`
    (`op_bhv_cmd_set_hitbox_mario_exec`) and `hitboxDownOffset = 0.0f` (`ZERO_F32`),
    executing:
    1. `mario.f_mario_update_hitbox_and_cap_model` (`m0 -> m1`), followed by
    2. `object_list_processor.f_copy_mario_state_to_object` (`m1 -> m2`),
    CONSTRUCTIVELY produces `ha : ObjHitboxState` such that:
    - **`OpGoalSpec.obj_hitbox_in_mem m2 b_obj Ptrofs.zero ha`**,
    - **`GoalSpecDefs.mario_hitbox_synced ha px py pz`** (exact `Hsync`!),
    - **`Mem.unchanged_on (fun b _ => b <> b_obj /\ b <> b_body) m0 m2`**! *)
Theorem op_clight_hitbox_sync_discharges_Hsync :
  forall lp m0 m1 m2 b_gm b_curobj b_mobj b_ms b_obj b_body fl act px py pz tr1 tr2 vr1 vr2,
    JRBLinkCore.jrb_linked_core lp ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_curobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioObject = Some b_mobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some b_ms ->
    b_body <> b_obj -> b_body <> b_ms -> b_obj <> b_ms ->
    b_body <> b_gm -> b_obj <> b_gm ->
    b_body <> b_curobj -> b_obj <> b_curobj ->
    b_body <> b_mobj -> b_obj <> b_mobj ->
    (* Pointer & MarioState setup *)
    Mem.load Mint32 m0 b_gm 0 = Some (Vptr b_ms Ptrofs.zero) ->
    Mem.load Mint32 m0 b_curobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 m0 b_mobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 m0 b_ms MHS_MS_FLAGS_OFF = Some (Vint fl) ->
    Mem.load Mint32 m0 b_ms MHS_MS_ACTION_OFF = Some (Vint act) ->
    Mem.load Mfloat32 m0 b_ms 60 = Some (Vsingle px) ->
    Mem.load Mfloat32 m0 b_ms 64 = Some (Vsingle py) ->
    Mem.load Mfloat32 m0 b_ms 68 = Some (Vsingle pz) ->
    Mem.load Mint32 m0 b_ms MHS_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 m0 b_ms MHS_MS_BODYSTATE_OFF = Some (Vptr b_body Ptrofs.zero) ->
    Mem.load Mint16unsigned m0 b_ms MHS_MS_CAPTIMER_OFF = Some (Vint Int.zero) ->
    (* Initial `bhvMario` hitbox radius & zero downOffset (immutable across all 9 Mario TUs) *)
    Mem.load Mfloat32 m0 b_obj OpGoalSpec.OBJ_HRAD_OFF = Some (Vsingle MARIO_RADIUS_F32) ->
    Mem.load Mfloat32 m0 b_obj OpGoalSpec.OBJ_HDOWN_OFF = Some (Vsingle ZERO_F32) ->
    (* Real ClightBigstep executions of `mario_update_hitbox_and_cap_model` and `copy_mario_state_to_object` *)
    eval_funcall function_entry2 (globalenv lp) m0
      (Internal mario.f_mario_update_hitbox_and_cap_model) [Vptr b_ms Ptrofs.zero] tr1 m1 vr1 ->
    eval_funcall function_entry2 (globalenv lp) m1
      (Internal object_list_processor.f_copy_mario_state_to_object) nil tr2 m2 vr2 ->
    exists ha : ObjHitboxState,
      OpGoalSpec.obj_hitbox_in_mem m2 b_obj Ptrofs.zero ha /\
      GoalSpecDefs.mario_hitbox_synced ha px py pz /\
      Mem.unchanged_on (fun b _ => b <> b_obj /\ b <> b_body) m0 m2.
Proof.
  intros lp m0 m1 m2 b_gm b_curobj b_mobj b_ms b_obj b_body fl act px py pz tr1 tr2 vr1 vr2
         Hcore Hsym_gm Hsym_cur Hsym_mo Hsym_ms
         Hne_bo Hne_bm Hne_om Hne_bg Hne_og Hne_bc Hne_oc Hne_bmo Hne_omo
         Hld_gm Hld_cur Hld_mo Hfl Hact Hpx Hpy Hpz Hmo Hbs Hct Hrad Hdown Hfc1 Hfc2.
  destruct (op_mario_update_hitbox_and_cap_model_exec lp m0 b_gm b_ms b_obj b_body fl act tr1 m1 vr1
              Hcore Hsym_gm Hne_bo Hne_bm Hne_om Hne_bg Hne_og Hld_gm Hfl Hact Hmo Hbs Hct Hfc1)
    as (_ & _ & Hhh1 & Hunc1).
  (* Lift m0 loads to m1 *)
  assert (Hld_cur1 : Mem.load Mint32 m1 b_curobj 0 = Some (Vptr b_obj Ptrofs.zero))
    by (eapply mhs_load_unchanged_on; [exact Hunc1 | intros; left; split; [exact (not_eq_sym Hne_bc) | exact (not_eq_sym Hne_oc)] | exact Hld_cur]).
  assert (Hld_mo1 : Mem.load Mint32 m1 b_mobj 0 = Some (Vptr b_obj Ptrofs.zero))
    by (eapply mhs_load_unchanged_on; [exact Hunc1 | intros; left; split; [exact (not_eq_sym Hne_bmo) | exact (not_eq_sym Hne_omo)] | exact Hld_mo]).
  assert (Hpx1 : Mem.load Mfloat32 m1 b_ms 60 = Some (Vsingle px))
    by (eapply mhs_load_unchanged_on; [exact Hunc1 | intros; left; split; [exact (not_eq_sym Hne_bm) | exact (not_eq_sym Hne_om)] | exact Hpx]).
  assert (Hpy1 : Mem.load Mfloat32 m1 b_ms 64 = Some (Vsingle py))
    by (eapply mhs_load_unchanged_on; [exact Hunc1 | intros; left; split; [exact (not_eq_sym Hne_bm) | exact (not_eq_sym Hne_om)] | exact Hpy]).
  assert (Hpz1 : Mem.load Mfloat32 m1 b_ms 68 = Some (Vsingle pz))
    by (eapply mhs_load_unchanged_on; [exact Hunc1 | intros; left; split; [exact (not_eq_sym Hne_bm) | exact (not_eq_sym Hne_om)] | exact Hpz]).
  assert (Hrad1 : Mem.load Mfloat32 m1 b_obj OpGoalSpec.OBJ_HRAD_OFF = Some (Vsingle MARIO_RADIUS_F32))
    by (eapply mhs_load_unchanged_on; [exact Hunc1 | intros i Hi; right; unfold OpGoalSpec.OBJ_HRAD_OFF in Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Hrad]).
  assert (Hdown1 : Mem.load Mfloat32 m1 b_obj OpGoalSpec.OBJ_HDOWN_OFF = Some (Vsingle ZERO_F32))
    by (eapply mhs_load_unchanged_on; [exact Hunc1 | intros i Hi; right; unfold OpGoalSpec.OBJ_HDOWN_OFF in Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | exact Hdown]).
  (* Execute `copy_mario_state_to_object` *)
  destruct (op_copy_mario_state_to_object_exec lp m1 b_curobj b_mobj b_ms b_obj px py pz tr2 m2 vr2
              Hcore Hsym_cur Hsym_mo Hsym_ms Hne_oc Hne_omo Hne_om Hld_cur1 Hld_mo1 Hpx1 Hpy1 Hpz1 Hfc2)
    as (_ & _ & Hposx2 & Hposy2 & Hposz2 & Hunc2).
  (* Lift `hitboxRadius`, `hitboxHeight`, `hitboxDownOffset` across `Hunc2` (`[136..456)` disjoint from `504, 508, 520`!) *)
  set (hh_val := if Int.eq (Int.and act (Int.repr c_ACT_FLAG_SHORT_HITBOX)) Int.zero
                 then MARIO_HEIGHT_NORMAL_F32 else MARIO_HEIGHT_SHORT_F32).
  assert (Hrad2 : Mem.load Mfloat32 m2 b_obj OpGoalSpec.OBJ_HRAD_OFF = Some (Vsingle MARIO_RADIUS_F32))
    by (eapply mhs_load_unchanged_on; [exact Hunc2 | intros i Hi; right; unfold OpGoalSpec.OBJ_HRAD_OFF in Hi; cbn [size_chunk] in Hi; lia | exact Hrad1]).
  assert (Hhh2 : Mem.load Mfloat32 m2 b_obj OpGoalSpec.OBJ_HHEIGHT_OFF = Some (Vsingle hh_val))
    by (eapply mhs_load_unchanged_on; [exact Hunc2 | intros i Hi; right; unfold OpGoalSpec.OBJ_HHEIGHT_OFF in Hi; cbn [size_chunk] in Hi; lia | exact Hhh1]).
  assert (Hdown2 : Mem.load Mfloat32 m2 b_obj OpGoalSpec.OBJ_HDOWN_OFF = Some (Vsingle ZERO_F32))
    by (eapply mhs_load_unchanged_on; [exact Hunc2 | intros i Hi; right; unfold OpGoalSpec.OBJ_HDOWN_OFF in Hi; cbn [size_chunk] in Hi; lia | exact Hdown1]).
  (* Construct `ha` *)
  exists (mkObjHitboxState px py pz MARIO_RADIUS_F32 hh_val ZERO_F32).
  unfold OpGoalSpec.obj_hitbox_in_mem, GoalSpecDefs.mario_hitbox_synced;
    cbn [oh_posX oh_posY oh_posZ oh_radius oh_height oh_downOffset].
  split_and; [| | | | | | | reflexivity | reflexivity | reflexivity | reflexivity | | reflexivity |].
  - rewrite Ptrofs.unsigned_zero, mhs_ptrofs_max_unsigned; lia.
  - rewrite Ptrofs.unsigned_zero, Z.add_0_l. exact Hposx2.
  - rewrite Ptrofs.unsigned_zero, Z.add_0_l. exact Hposy2.
  - rewrite Ptrofs.unsigned_zero, Z.add_0_l. exact Hposz2.
  - rewrite Ptrofs.unsigned_zero, Z.add_0_l. exact Hrad2.
  - rewrite Ptrofs.unsigned_zero, Z.add_0_l. exact Hhh2.
  - rewrite Ptrofs.unsigned_zero, Z.add_0_l. exact Hdown2.
  - unfold hh_val. destruct (Int.eq (Int.and act (Int.repr c_ACT_FLAG_SHORT_HITBOX)) Int.zero); [left | right]; reflexivity.
  - eapply Mem.unchanged_on_trans.
    + eapply Mem.unchanged_on_implies; [exact Hunc1 | intros b0 o0 [Hno Hnb] _; left; split; assumption].
    + eapply Mem.unchanged_on_implies; [exact Hunc2 | intros b0 o0 [Hno _] _; left; exact Hno].
Qed.

(** **END-TO-END COMPOSITION #1 (`op_jrb_unified_clight_synced_forbids_star3_overlap_NE_ZR`)**:
    Composes `op_clight_hitbox_sync_discharges_Hsync` DIRECTLY with
    `OpUnified0xAInvariant.jrb_unified_state_forbids_star3_overlap_NE_ZR`:
    NO `mario_hitbox_synced` (`Hsync`) hypothesis needed — for ANY `s` satisfying
    `jrb_unified_invariant`, after running `mario_update_hitbox_and_cap_model` and
    `copy_mario_state_to_object` inside `JRBLinkCore.jrb_linked_core lp`, the
    resulting memory `m2` preserves `jrb_unified_invariant`, realizes Mario's hitbox
    `ha` in memory (`obj_hitbox_in_mem m2 b_obj Ptrofs.zero ha`), AND forbids Star 3
    hitbox overlap under **BOTH N64 (`mode_NE`) and Wii VC (`mode_ZR`)**! *)
Theorem op_jrb_unified_clight_synced_forbids_star3_overlap_NE_ZR :
  forall lp s m1 m2 b_gm b_curobj b_mobj b_ms b_save save_ofs b_obj b_body fl tr1 tr2 vr1 vr2,
    JRBLinkCore.jrb_linked_core lp ->
    OpUnified0xAInvariant.jrb_unified_invariant b_ms b_save save_ofs s ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_curobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioObject = Some b_mobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some b_ms ->
    b_body <> b_obj -> b_body <> b_ms -> b_obj <> b_ms ->
    b_body <> b_gm -> b_obj <> b_gm ->
    b_body <> b_curobj -> b_obj <> b_curobj ->
    b_body <> b_mobj -> b_obj <> b_mobj ->
    b_save <> b_obj -> b_save <> b_body ->
    Mem.load Mint32 (OpUnified0xAInvariant.us_mem s) b_gm 0 = Some (Vptr b_ms Ptrofs.zero) ->
    Mem.load Mint32 (OpUnified0xAInvariant.us_mem s) b_curobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 (OpUnified0xAInvariant.us_mem s) b_mobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 (OpUnified0xAInvariant.us_mem s) b_ms MHS_MS_FLAGS_OFF = Some (Vint fl) ->
    Mem.load Mint32 (OpUnified0xAInvariant.us_mem s) b_ms MHS_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 (OpUnified0xAInvariant.us_mem s) b_ms MHS_MS_BODYSTATE_OFF = Some (Vptr b_body Ptrofs.zero) ->
    Mem.load Mint16unsigned (OpUnified0xAInvariant.us_mem s) b_ms MHS_MS_CAPTIMER_OFF = Some (Vint Int.zero) ->
    Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s) b_obj OpGoalSpec.OBJ_HRAD_OFF = Some (Vsingle MARIO_RADIUS_F32) ->
    Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s) b_obj OpGoalSpec.OBJ_HDOWN_OFF = Some (Vsingle ZERO_F32) ->
    eval_funcall function_entry2 (globalenv lp) (OpUnified0xAInvariant.us_mem s)
      (Internal mario.f_mario_update_hitbox_and_cap_model) [Vptr b_ms Ptrofs.zero] tr1 m1 vr1 ->
    eval_funcall function_entry2 (globalenv lp) m1
      (Internal object_list_processor.f_copy_mario_state_to_object) nil tr2 m2 vr2 ->
    exists ha : ObjHitboxState,
      OpUnified0xAInvariant.jrb_unified_invariant b_ms b_save save_ofs (unified_state_with_mem s m2) /\
      OpGoalSpec.obj_hitbox_in_mem m2 b_obj Ptrofs.zero ha /\
      GoalSpecDefs.mario_hitbox_synced ha
        (OpUnified0xAInvariant.us_px s) (OpUnified0xAInvariant.us_py s) (OpUnified0xAInvariant.us_pz s) /\
      (forall rm dist,
          FlocqRoundingModes.is_target_mode rm ->
          mhs_f32_fin dist ->
          ((117 <= OpUnified0xAInvariant.star3_dist
                     (mhs_f32_R (OpUnified0xAInvariant.us_px s))
                     (mhs_f32_R (OpUnified0xAInvariant.us_pz s)))%R ->
           (117 <= mhs_f32_R dist)%R) ->
          ~ FlocqRoundingModes.clight_hitbox_overlap_cond_m rm ha star3_fixed_hitbox dist).
Proof.
  intros lp s m1 m2 b_gm b_curobj b_mobj b_ms b_save save_ofs b_obj b_body fl tr1 tr2 vr1 vr2
         Hcore Hinv Hsym_gm Hsym_cur Hsym_mo Hsym_ms
         Hne_bo Hne_bm Hne_om Hne_bg Hne_og Hne_bc Hne_oc Hne_bmo Hne_omo Hne_so Hne_sb
         Hld_gm Hld_cur Hld_mo Hfl Hmo Hbs Hct Hrad Hdown Hfc1 Hfc2.
  pose proof Hinv as Hinv_copy.
  destruct Hinv_copy as ((Hact & Hpx & Hpy & Hpz & _) & _ & _).
  destruct (op_clight_hitbox_sync_discharges_Hsync lp (OpUnified0xAInvariant.us_mem s) m1 m2
              b_gm b_curobj b_mobj b_ms b_obj b_body fl
              (OpUnified0xAInvariant.us_action s)
              (OpUnified0xAInvariant.us_px s) (OpUnified0xAInvariant.us_py s) (OpUnified0xAInvariant.us_pz s)
              tr1 tr2 vr1 vr2
              Hcore Hsym_gm Hsym_cur Hsym_mo Hsym_ms
              Hne_bo Hne_bm Hne_om Hne_bg Hne_og Hne_bc Hne_oc Hne_bmo Hne_omo
              Hld_gm Hld_cur Hld_mo Hfl Hact Hpx Hpy Hpz Hmo Hbs Hct Hrad Hdown Hfc1 Hfc2)
    as (ha & HmemA & Hsync & Hunc).
  pose proof (jrb_unified_invariant_preserved_by_unchanged b_ms b_save save_ofs s m2
                (fun b _ => b <> b_obj /\ b <> b_body) Hinv Hunc
                (fun _ => conj (not_eq_sym Hne_om) (not_eq_sym Hne_bm))
                (fun _ => conj Hne_so Hne_sb)) as Hinv2.
  exists ha. split_and; try assumption.
  intros rm dist Hrm Hfin_d Hdist.
  exact (OpUnified0xAInvariant.jrb_unified_state_forbids_star3_overlap_NE_ZR
           b_ms b_save save_ofs (unified_state_with_mem s m2) rm ha dist
           Hinv2 Hrm Hsync Hfin_d Hdist).
Qed.

(** **END-TO-END COMPOSITION #2 (`op_jrb_unified_clight_synced_forbids_clight_hitbox_return1`)**:
    Composes `op_clight_hitbox_sync_discharges_Hsync` DIRECTLY with
    `OpUnified0xAInvariant.jrb_unified_state_forbids_clight_hitbox_return1`!
    BOTH `obj_hitbox_in_mem` AND `mario_hitbox_synced` (`Hsync`) are COMPLETELY
    DISCHARGED from operational `ClightBigstep` execution of
    `mario.f_mario_update_hitbox_and_cap_model` +
    `object_list_processor.f_copy_mario_state_to_object` inside
    `JRBLinkCore.jrb_linked_core lp`! *)
Theorem op_jrb_unified_clight_synced_forbids_clight_hitbox_return1 :
  forall lp (ge_oc : genv) s m1 m2 b_gm b_curobj b_mobj b_ms b_save save_ofs b_obj b_body b_star3 ob fl
         tr1 tr2 vr1 vr2 t m',
    JRBLinkCore.jrb_linked_core lp ->
    genv_cenv ge_oc = OpGoalSpec.OC_CE ->
    OpUnified0xAInvariant.jrb_unified_invariant b_ms b_save save_ofs s ->
    Genv.find_symbol (globalenv lp) mario._gMarioState = Some b_gm ->
    Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b_curobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioObject = Some b_mobj ->
    Genv.find_symbol (globalenv lp) object_list_processor._gMarioStates = Some b_ms ->
    b_body <> b_obj -> b_body <> b_ms -> b_obj <> b_ms ->
    b_body <> b_gm -> b_obj <> b_gm ->
    b_body <> b_curobj -> b_obj <> b_curobj ->
    b_body <> b_mobj -> b_obj <> b_mobj ->
    b_save <> b_obj -> b_save <> b_body ->
    b_star3 <> b_obj -> b_star3 <> b_body ->
    Mem.load Mint32 (OpUnified0xAInvariant.us_mem s) b_gm 0 = Some (Vptr b_ms Ptrofs.zero) ->
    Mem.load Mint32 (OpUnified0xAInvariant.us_mem s) b_curobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 (OpUnified0xAInvariant.us_mem s) b_mobj 0 = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 (OpUnified0xAInvariant.us_mem s) b_ms MHS_MS_FLAGS_OFF = Some (Vint fl) ->
    Mem.load Mint32 (OpUnified0xAInvariant.us_mem s) b_ms MHS_MS_MARIOOBJ_OFF = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 (OpUnified0xAInvariant.us_mem s) b_ms MHS_MS_BODYSTATE_OFF = Some (Vptr b_body Ptrofs.zero) ->
    Mem.load Mint16unsigned (OpUnified0xAInvariant.us_mem s) b_ms MHS_MS_CAPTIMER_OFF = Some (Vint Int.zero) ->
    Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s) b_obj OpGoalSpec.OBJ_HRAD_OFF = Some (Vsingle MARIO_RADIUS_F32) ->
    Mem.load Mfloat32 (OpUnified0xAInvariant.us_mem s) b_obj OpGoalSpec.OBJ_HDOWN_OFF = Some (Vsingle ZERO_F32) ->
    OpGoalSpec.obj_hitbox_in_mem (OpUnified0xAInvariant.us_mem s) b_star3 ob star3_fixed_hitbox ->
    (* Real ClightBigstep hitbox-sync executions inside `jrb_linked_core lp` *)
    eval_funcall function_entry2 (globalenv lp) (OpUnified0xAInvariant.us_mem s)
      (Internal mario.f_mario_update_hitbox_and_cap_model) [Vptr b_ms Ptrofs.zero] tr1 m1 vr1 ->
    eval_funcall function_entry2 (globalenv lp) m1
      (Internal object_list_processor.f_copy_mario_state_to_object) nil tr2 m2 vr2 ->
    (* Pure math sqrtf preserves hitboxHeight and returns finite dist >= 117 when dist >= 117 *)
    (forall bsqrt fd vargs t0 m0 vres,
        Genv.find_symbol ge_oc object_collision._sqrtf = Some bsqrt ->
        Genv.find_funct ge_oc (Vptr bsqrt Ptrofs.zero) = Some fd ->
        eval_funcall function_entry2 ge_oc m2 fd vargs t0 m0 vres ->
        Mem.load Mfloat32 m0 b_obj (Ptrofs.unsigned Ptrofs.zero + OpGoalSpec.OBJ_HHEIGHT_OFF) =
        Mem.load Mfloat32 m2 b_obj (Ptrofs.unsigned Ptrofs.zero + OpGoalSpec.OBJ_HHEIGHT_OFF) /\
        Mem.load Mfloat32 m0 b_star3 (Ptrofs.unsigned ob + OpGoalSpec.OBJ_HHEIGHT_OFF) =
        Mem.load Mfloat32 m2 b_star3 (Ptrofs.unsigned ob + OpGoalSpec.OBJ_HHEIGHT_OFF)) ->
    (forall ha dist,
        GoalSpecDefs.mario_hitbox_synced ha
          (OpUnified0xAInvariant.us_px s) (OpUnified0xAInvariant.us_py s) (OpUnified0xAInvariant.us_pz s) ->
        GoalSpecDefs.clight_hitbox_overlap_cond ha star3_fixed_hitbox dist ->
        mhs_f32_fin dist /\
        ((117 <= OpUnified0xAInvariant.star3_dist
                   (mhs_f32_R (OpUnified0xAInvariant.us_px s))
                   (mhs_f32_R (OpUnified0xAInvariant.us_pz s)))%R ->
         (117 <= mhs_f32_R dist)%R)) ->
    ~ eval_funcall function_entry2 ge_oc m2
        (Internal object_collision.f_detect_object_hitbox_overlap)
        [Vptr b_obj Ptrofs.zero; Vptr b_star3 ob] t m' (Vint Int.one).
Proof.
  intros lp ge_oc s m1 m2 b_gm b_curobj b_mobj b_ms b_save save_ofs b_obj b_body b_star3 ob fl
         tr1 tr2 vr1 vr2 t m'
         Hcore Hce_oc Hinv Hsym_gm Hsym_cur Hsym_mo Hsym_ms
         Hne_bo Hne_bm Hne_om Hne_bg Hne_og Hne_bc Hne_oc Hne_bmo Hne_omo
         Hne_so Hne_sb Hne_sto Hne_stb
         Hld_gm Hld_cur Hld_mo Hfl Hmo Hbs Hct Hrad Hdown Hstar3 Hfc1 Hfc2 Hsqrt_keep Hsqrt_dist.
  pose proof Hinv as Hinv_copy.
  destruct Hinv_copy as ((Hact & Hpx & Hpy & Hpz & _) & _ & _).
  destruct (op_clight_hitbox_sync_discharges_Hsync lp (OpUnified0xAInvariant.us_mem s) m1 m2
              b_gm b_curobj b_mobj b_ms b_obj b_body fl
              (OpUnified0xAInvariant.us_action s)
              (OpUnified0xAInvariant.us_px s) (OpUnified0xAInvariant.us_py s) (OpUnified0xAInvariant.us_pz s)
              tr1 tr2 vr1 vr2
              Hcore Hsym_gm Hsym_cur Hsym_mo Hsym_ms
              Hne_bo Hne_bm Hne_om Hne_bg Hne_og Hne_bc Hne_oc Hne_bmo Hne_omo
              Hld_gm Hld_cur Hld_mo Hfl Hact Hpx Hpy Hpz Hmo Hbs Hct Hrad Hdown Hfc1 Hfc2)
    as (ha & HmemA & Hsync & Hunc).
  pose proof (jrb_unified_invariant_preserved_by_unchanged b_ms b_save save_ofs s m2
                (fun b _ => b <> b_obj /\ b <> b_body) Hinv Hunc
                (fun _ => conj (not_eq_sym Hne_om) (not_eq_sym Hne_bm))
                (fun _ => conj Hne_so Hne_sb)) as Hinv2.
  assert (Hstar3_2 : OpGoalSpec.obj_hitbox_in_mem m2 b_star3 ob star3_fixed_hitbox).
  { destruct Hstar3 as (Hbd & Hsx & Hsy & Hsz & Hsr & Hsh & Hsd).
    unfold OpGoalSpec.obj_hitbox_in_mem; split_and; try exact Hbd;
    (eapply mhs_load_unchanged_on; [exact Hunc | intros; split; [exact Hne_sto | exact Hne_stb] | assumption]). }
  exact (OpUnified0xAInvariant.jrb_unified_state_forbids_clight_hitbox_return1
           ge_oc b_ms b_save save_ofs (unified_state_with_mem s m2) b_obj Ptrofs.zero b_star3 ob ha t m'
           Hce_oc Hinv2 HmemA Hstar3_2 Hsync Hsqrt_keep (fun dist => Hsqrt_dist ha dist Hsync)).
Qed.

(* ======================================================================= *)
(* 6. Master Export Bundle                                                 *)
(* ======================================================================= *)

Definition op_mario_hitbox_sync_certified :=
  ( op_mario_hitbox_sync_linked_core_inhabited,
    jrb_linked_core_has_mario_hitbox_cenv,
    linked_core_preserves_mario_hitbox_sync,
    bhv_mario_set_hitbox_pinned,
    op_bhv_cmd_set_hitbox_mario_exec,
    mario_hitbox_radius_downoffset_immutable_audit,
    op_copy_mario_state_to_object_exec,
    op_update_and_return_cap_flags_capTimer0_pure,
    s_mario_update_hitbox_height_pinned,
    op_mario_update_hitbox_height_stmt_exec,
    op_mario_update_hitbox_and_cap_model_exec,
    op_clight_hitbox_sync_discharges_Hsync,
    op_jrb_unified_clight_synced_forbids_star3_overlap_NE_ZR,
    op_jrb_unified_clight_synced_forbids_clight_hitbox_return1,
    OpUpdateObjectsOrder.op_update_objects_order_certified ).


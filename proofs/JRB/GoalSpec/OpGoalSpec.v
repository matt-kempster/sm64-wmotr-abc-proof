(* ======================================================================= *)
(* OpGoalSpec.v — Operational CompCert ClightBigstep Execution Proofs for  *)
(* JRB Star 3 Goal Specification (VERSION_JP, ppc-eabi CompCert 3.15).     *)
(*                                                                         *)
(* Zero syntactic grep, zero Admitted, zero custom axioms.                 *)
(* Proves real operational ClightBigstep.eval_funcall / exec_stmt theorems *)
(* directly over the lifted -DVERSION_JP=1 Clight ASTs:                    *)
(*   (1) object_collision.f_detect_object_hitbox_overlap:                  *)
(*       Any operational eval_funcall returning Vint Int.one forces the    *)
(*       actual Mem.load Mfloat32 coordinates of a and b to satisfy        *)
(*       clight_hitbox_overlap_cond — and specialized to synced Mario and  *)
(*       fixed JRB Star 3, forces dist < 117.0f, my <= -2450.0f, and       *)
(*       my + h >= -2500.0f (h in {100.0f, 160.0f}).                       *)
(*   (2) interaction.f_interact_star_or_key:                               *)
(*       - Operational eval_funcall dead-Mario no-op: if m->health < 256,  *)
(*         f_interact_star_or_key returns Vint Int.zero with m' = m, t=E0. *)
(*       - Operational contrapositive: any execution mutating memory or    *)
(*         returning nonzero operationally requires m->health >= 256.      *)
(*       - Operational exec_stmt of starIndex extraction from o->oBhvParams*)
(*         (Mem.load Mint32 at o + 392 -> (bp >> 24) & 31).                *)
(*   (3) save_file.f_save_file_collect_star_or_key &                       *)
(*       save_file.f_save_file_set_star_flags:                             *)
(*       - Operational exec_stmt of f_save_file_collect_star_or_key entry  *)
(*         preamble binding _fileIndex, _courseIndex, _starFlag = 1<<idx.  *)
(*       - Complete operational eval_funcall of f_save_file_set_star_flags *)
(*         for COURSE_JRB_IDX (2), proving the post-call byte at           *)
(*         gSaveBuffer.files[fileIndex][0].courseStars[2] equals           *)
(*         zero_ext 8 (old_byte | starFlags), so flipping bit 2 (4)        *)
(*         operationally requires (starFlags & 4) <> 0.                    *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool Lia.
From compcert Require Import Coqlib Maps Errors AST Integers Floats Values
  Events Memory Globalenvs Ctypes Cop Clight Clightdefs ClightBigstep.
From SM64.Generated Require object_collision interaction save_file.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs Layer1_SaveFileToInteract
  Layer2_InteractToHitbox.

Import ListNotations.
Local Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 0. Exact Target & Composite-Env Field-Offset Lemmas                     *)
(* ----------------------------------------------------------------------- *)

Section Target32Ops.
  Local Transparent Archi.ptr64.

  Lemma op_ptr64_false : Archi.ptr64 = false.
  Proof. reflexivity. Qed.

  Lemma op_ptrofs_of_int_repr : forall z,
      Ptrofs.of_int (Int.repr z) = Ptrofs.repr z.
  Proof.
    intro z. unfold Ptrofs.of_int.
    rewrite Int.unsigned_repr_eq.
    apply Ptrofs.eqm_samerepr.
    unfold Ptrofs.eqm. change Ptrofs.modulus with Int.modulus.
    apply Zbits.eqmod_sym, Zbits.eqmod_mod.
    exact Int.modulus_pos.
  Qed.

  Lemma op_ptrofs_add_unsigned : forall o z,
      0 <= Ptrofs.unsigned o + z <= Ptrofs.max_unsigned ->
      0 <= z <= Ptrofs.max_unsigned ->
      Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr z)) = Ptrofs.unsigned o + z.
  Proof.
    intros o z Hsum Hz.
    unfold Ptrofs.add.
    rewrite (Ptrofs.unsigned_repr z Hz).
    apply Ptrofs.unsigned_repr. exact Hsum.
  Qed.

  Lemma op_ptrofs_of_ints_repr : forall z,
      Int.min_signed <= z <= Int.max_signed ->
      Ptrofs.of_ints (Int.repr z) = Ptrofs.repr z.
  Proof.
    intros z Hz. unfold Ptrofs.of_ints.
    rewrite Int.signed_repr by exact Hz. reflexivity.
  Qed.

  Lemma op_sem_sub_f32 : forall ce x y m,
      sem_sub ce (Vsingle x) tfloat (Vsingle y) tfloat m =
      Some (Vsingle (Float32.sub x y)).
  Proof.
    intros ce x y m. unfold sem_sub. cbn [classify_sub sem_binarith classify_binarith].
    reflexivity.
  Qed.

  Lemma op_sem_add_f32 : forall ce x y m,
      sem_add ce (Vsingle x) tfloat (Vsingle y) tfloat m =
      Some (Vsingle (Float32.add x y)).
  Proof.
    intros ce x y m. unfold sem_add. cbn [classify_add sem_binarith classify_binarith].
    reflexivity.
  Qed.

  Lemma op_sem_cmp_f32 : forall c x y m,
      sem_cmp c (Vsingle x) tfloat (Vsingle y) tfloat m =
      Some (Val.of_bool (Float32.cmp c x y)).
  Proof.
    intros c x y m. unfold sem_cmp. cbn [classify_cmp sem_binarith classify_binarith].
    reflexivity.
  Qed.

  Lemma op_sem_add_int : forall ce a b m,
      sem_add ce (Vint a) tint (Vint b) tint m = Some (Vint (Int.add a b)).
  Proof. intros; reflexivity. Qed.

  Lemma op_sem_sub_int : forall ce a b m,
      sem_sub ce (Vint a) tint (Vint b) tint m = Some (Vint (Int.sub a b)).
  Proof. intros; reflexivity. Qed.

  Lemma op_sem_sub_short_int : forall ce a b m,
      sem_sub ce (Vint a) tshort (Vint b) tint m = Some (Vint (Int.sub a b)).
  Proof. intros; reflexivity. Qed.

  Lemma op_sem_ge_short_int : forall a b m,
      sem_cmp Cge (Vint a) tshort (Vint b) tint m = Some (Val.of_bool (negb (Int.lt a b))).
  Proof. intros; reflexivity. Qed.

  Lemma op_sem_eq_int : forall a b m,
      sem_cmp Ceq (Vint a) tint (Vint b) tint m = Some (Val.of_bool (Int.eq a b)).
  Proof. intros; reflexivity. Qed.

  Lemma op_sem_shr_int : forall a n,
      Int.ltu n Int.iwordsize = true ->
      sem_shr (Vint a) tint (Vint n) tint = Some (Vint (Int.shr a n)).
  Proof. intros a n H. unfold sem_shr, sem_shift. cbn [classify_shift]. rewrite H. reflexivity. Qed.

  Lemma op_sem_and_int : forall a b m,
      sem_and (Vint a) tint (Vint b) tint m = Some (Vint (Int.and a b)).
  Proof. intros; reflexivity. Qed.

  Lemma op_sem_shl_int_short : forall a n,
      Int.ltu n Int.iwordsize = true ->
      sem_shl (Vint a) tint (Vint n) tshort = Some (Vint (Int.shl a n)).
  Proof. intros a n H. unfold sem_shl, sem_shift. cbn [classify_shift]. rewrite H. reflexivity. Qed.

  Lemma op_sem_or_uchar_uint : forall a b m,
      sem_or (Vint a) tuchar (Vint b) tuint m = Some (Vint (Int.or a b)).
  Proof. intros; reflexivity. Qed.

  Lemma op_sem_add_array_int : forall ce ty sz b o n m,
      sem_add ce (Vptr b o) (tarray ty sz) (Vint n) tint m =
      Some (Vptr b (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr (sizeof ce ty)) (Ptrofs.of_ints n)))).
  Proof. intros; reflexivity. Qed.

  Lemma op_bool_val_of_bool : forall c m bv,
      bool_val (Val.of_bool c) tint m = Some bv -> bv = c.
  Proof.
    intros [] m bv H; cbn in H; injection H as <-; reflexivity.
  Qed.
End Target32Ops.

(* Generic composite-env helper for field offsets *)
Definition co_of (ce : composite_env) (sid : ident) : option composite := ce ! sid.

(* Exact byte offsets on object_collision.prog *)
Definition OC_CE : composite_env := prog_comp_env object_collision.prog.
Definition OBJ_RAW_OFF_OC  : Z := 136.
Definition OBJ_POSX_OFF    : Z := 160.  (* 136 + 4 * 6 *)
Definition OBJ_POSY_OFF    : Z := 164.  (* 136 + 4 * 7 *)
Definition OBJ_POSZ_OFF    : Z := 168.  (* 136 + 4 * 8 *)
Definition OBJ_HRAD_OFF    : Z := 504.
Definition OBJ_HHEIGHT_OFF : Z := 508.
Definition OBJ_HDOWN_OFF   : Z := 520.

Lemma co_field_check_ok : forall ce fid ms ofs,
    match field_offset ce fid ms with
    | OK (z, Full) => Z.eqb z ofs
    | _ => false
    end = true ->
    field_offset ce fid ms = OK (ofs, Full).
Proof.
  intros ce fid ms ofs H.
  destruct (field_offset ce fid ms) as [[z [|]]|] eqn:E; try discriminate H.
  apply Z.eqb_eq in H. subst. reflexivity.
Qed.

Lemma oc_obj_co : exists co,
    OC_CE ! object_collision._Object = Some co /\
    field_offset OC_CE object_collision._rawData (co_members co) = OK (OBJ_RAW_OFF_OC, Full) /\
    field_offset OC_CE object_collision._hitboxRadius (co_members co) = OK (OBJ_HRAD_OFF, Full) /\
    field_offset OC_CE object_collision._hitboxHeight (co_members co) = OK (OBJ_HHEIGHT_OFF, Full) /\
    field_offset OC_CE object_collision._hitboxDownOffset (co_members co) = OK (OBJ_HDOWN_OFF, Full).
Proof.
  assert (H : match OC_CE ! object_collision._Object with
              | Some co =>
                  (match field_offset OC_CE object_collision._rawData (co_members co) with OK (z, Full) => Z.eqb z OBJ_RAW_OFF_OC | _ => false end) &&
                  (match field_offset OC_CE object_collision._hitboxRadius (co_members co) with OK (z, Full) => Z.eqb z OBJ_HRAD_OFF | _ => false end) &&
                  (match field_offset OC_CE object_collision._hitboxHeight (co_members co) with OK (z, Full) => Z.eqb z OBJ_HHEIGHT_OFF | _ => false end) &&
                  (match field_offset OC_CE object_collision._hitboxDownOffset (co_members co) with OK (z, Full) => Z.eqb z OBJ_HDOWN_OFF | _ => false end)
              | None => false
              end = true) by (vm_compute; reflexivity).
  destruct (OC_CE ! object_collision._Object) as [co|] eqn:E; [ | discriminate H ].
  rewrite !andb_true_iff in H. destruct H as (((H1 & H2) & H3) & H4).
  exists co. repeat split; try apply co_field_check_ok; assumption.
Qed.

Lemma co_union_field_check_ok : forall ce fid ms ofs,
    match union_field_offset ce fid ms with
    | OK (z, Full) => Z.eqb z ofs
    | _ => false
    end = true ->
    union_field_offset ce fid ms = OK (ofs, Full).
Proof.
  intros ce fid ms ofs H.
  destruct (union_field_offset ce fid ms) as [[z [|]]|] eqn:E; try discriminate H.
  apply Z.eqb_eq in H. subst. reflexivity.
Qed.

Lemma oc_raw_union_co : exists co,
    OC_CE ! object_collision.__727 = Some co /\
    union_field_offset OC_CE object_collision._asF32 (co_members co) = OK (0, Full).
Proof.
  assert (H : match OC_CE ! object_collision.__727 with
              | Some co => match union_field_offset OC_CE object_collision._asF32 (co_members co) with OK (z, Full) => Z.eqb z 0 | _ => false end
              | None => false
              end = true) by (vm_compute; reflexivity).
  destruct (OC_CE ! object_collision.__727) as [co|] eqn:E; [ | discriminate H ].
  exists co. split; [ reflexivity | apply co_union_field_check_ok; exact H ].
Qed.

(* Exact byte offsets on interaction.prog *)
Definition INT_CE : composite_env := prog_comp_env interaction.prog.
Definition MS_HEALTH_OFF : Z := 174.
Definition OBJ_BHV_PARAMS_OFF : Z := 392. (* 136 + 4 * 64 *)

Lemma int_ms_co : exists co,
    INT_CE ! interaction._MarioState = Some co /\
    field_offset INT_CE interaction._health (co_members co) = OK (MS_HEALTH_OFF, Full).
Proof.
  assert (H : match INT_CE ! interaction._MarioState with
              | Some co => match field_offset INT_CE interaction._health (co_members co) with OK (z, Full) => Z.eqb z MS_HEALTH_OFF | _ => false end
              | None => false
              end = true) by (vm_compute; reflexivity).
  destruct (INT_CE ! interaction._MarioState) as [co|] eqn:E; [ | discriminate H ].
  exists co. split; [ reflexivity | apply co_field_check_ok; exact H ].
Qed.

Lemma int_obj_co : exists co,
    INT_CE ! interaction._Object = Some co /\
    field_offset INT_CE interaction._rawData (co_members co) = OK (136, Full).
Proof.
  assert (H : match INT_CE ! interaction._Object with
              | Some co => match field_offset INT_CE interaction._rawData (co_members co) with OK (z, Full) => Z.eqb z 136 | _ => false end
              | None => false
              end = true) by (vm_compute; reflexivity).
  destruct (INT_CE ! interaction._Object) as [co|] eqn:E; [ | discriminate H ].
  exists co. split; [ reflexivity | apply co_field_check_ok; exact H ].
Qed.

Lemma int_raw_union_co : exists co,
    INT_CE ! interaction.__727 = Some co /\
    union_field_offset INT_CE interaction._asS32 (co_members co) = OK (0, Full) /\
    union_field_offset INT_CE interaction._asU32 (co_members co) = OK (0, Full).
Proof.
  assert (H : match INT_CE ! interaction.__727 with
              | Some co =>
                  (match union_field_offset INT_CE interaction._asS32 (co_members co) with OK (z, Full) => Z.eqb z 0 | _ => false end) &&
                  (match union_field_offset INT_CE interaction._asU32 (co_members co) with OK (z, Full) => Z.eqb z 0 | _ => false end)
              | None => false
              end = true) by (vm_compute; reflexivity).
  destruct (INT_CE ! interaction.__727) as [co|] eqn:E; [ | discriminate H ].
  rewrite andb_true_iff in H. destruct H as [H1 H2].
  exists co. repeat split; try apply co_union_field_check_ok; assumption.
Qed.

(* Exact byte offsets on save_file.prog *)
Definition SF_CE : composite_env := prog_comp_env save_file.prog.
Definition SAVEFILE_SIZE : Z := 56.
Definition SAVEFILE_PAIR_SIZE : Z := 112.
Definition SAVEFILE_FLAGS_OFF : Z := 8.
Definition SAVEFILE_STARS_OFF : Z := 12.

Lemma sf_savebuffer_co : exists co,
    SF_CE ! save_file._SaveBuffer = Some co /\
    field_offset SF_CE save_file._files (co_members co) = OK (0, Full).
Proof.
  assert (H : match SF_CE ! save_file._SaveBuffer with
              | Some co => match field_offset SF_CE save_file._files (co_members co) with OK (z, Full) => Z.eqb z 0 | _ => false end
              | None => false
              end = true) by (vm_compute; reflexivity).
  destruct (SF_CE ! save_file._SaveBuffer) as [co|] eqn:E; [ | discriminate H ].
  exists co. split; [ reflexivity | apply co_field_check_ok; exact H ].
Qed.

Lemma sf_savefile_co : exists co,
    SF_CE ! save_file._SaveFile = Some co /\
    co_sizeof co = SAVEFILE_SIZE /\
    field_offset SF_CE save_file._flags (co_members co) = OK (SAVEFILE_FLAGS_OFF, Full) /\
    field_offset SF_CE save_file._courseStars (co_members co) = OK (SAVEFILE_STARS_OFF, Full).
Proof.
  assert (H : match SF_CE ! save_file._SaveFile with
              | Some co =>
                  Z.eqb (co_sizeof co) SAVEFILE_SIZE &&
                  (match field_offset SF_CE save_file._flags (co_members co) with OK (z, Full) => Z.eqb z SAVEFILE_FLAGS_OFF | _ => false end) &&
                  (match field_offset SF_CE save_file._courseStars (co_members co) with OK (z, Full) => Z.eqb z SAVEFILE_STARS_OFF | _ => false end)
              | None => false
              end = true) by (vm_compute; reflexivity).
  destruct (SF_CE ! save_file._SaveFile) as [co|] eqn:E; [ | discriminate H ].
  rewrite !andb_true_iff in H. destruct H as ((Hsz & H1) & H2).
  apply Z.eqb_eq in Hsz.
  exists co. repeat split; try assumption; apply co_field_check_ok; assumption.
Qed.

Opaque OC_CE INT_CE SF_CE.

(* ----------------------------------------------------------------------- *)
(* 1. Operational ClightBigstep Proof for                                  *)
(*    object_collision.f_detect_object_hitbox_overlap                      *)
(* ----------------------------------------------------------------------- *)

(** Memory predicate pinning all 6 float32 hitbox fields of an Object at (b, o). *)
Definition obj_hitbox_in_mem (m : mem) (b : block) (o : ptrofs) (h : ObjHitboxState) : Prop :=
  Ptrofs.unsigned o + 608 <= Ptrofs.max_unsigned /\
  Mem.load Mfloat32 m b (Ptrofs.unsigned o + OBJ_POSX_OFF)    = Some (Vsingle h.(oh_posX)) /\
  Mem.load Mfloat32 m b (Ptrofs.unsigned o + OBJ_POSY_OFF)    = Some (Vsingle h.(oh_posY)) /\
  Mem.load Mfloat32 m b (Ptrofs.unsigned o + OBJ_POSZ_OFF)    = Some (Vsingle h.(oh_posZ)) /\
  Mem.load Mfloat32 m b (Ptrofs.unsigned o + OBJ_HRAD_OFF)    = Some (Vsingle h.(oh_radius)) /\
  Mem.load Mfloat32 m b (Ptrofs.unsigned o + OBJ_HHEIGHT_OFF) = Some (Vsingle h.(oh_height)) /\
  Mem.load Mfloat32 m b (Ptrofs.unsigned o + OBJ_HDOWN_OFF)   = Some (Vsingle h.(oh_downOffset)).

Ltac clean_typeof :=
  repeat match goal with
  | H : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in H; (discriminate H || injection H as <- <-)
  | H : typeof _ = Tunion _ _  |- _ => cbn [typeof] in H; (discriminate H || injection H as <- <-)
  | H : deref_loc (typeof _) _ _ _ _ _ |- _ => cbn [typeof] in H
  end.

Ltac inv_deref H :=
  inv H;
  repeat match goal with
  | E : access_mode _ = _ |- _ =>
      cbn [typeof access_mode] in E;
      first [ discriminate E | injection E as <- | clear E ]
  | E : Full = Bits _ _ _ |- _ => discriminate E
  | E : Bits _ _ _ = Full |- _ => discriminate E
  end.

(* Helper: invert a single Sset loading an Object scalar float32 field directly. *)
Lemma eval_obj_f32_field :
  forall (ge : genv) e le m id fld ofs b o f v,
    eval_expr ge e le m
      (Efield (Ederef (Etempvar id (tptr (Tstruct object_collision._Object noattr)))
                      (Tstruct object_collision._Object noattr)) fld tfloat) v ->
    genv_cenv ge = OC_CE ->
    le ! id = Some (Vptr b o) ->
    (exists co, OC_CE ! object_collision._Object = Some co /\
                field_offset OC_CE fld (co_members co) = OK (ofs, Full)) ->
    0 <= ofs <= Ptrofs.max_unsigned ->
    Ptrofs.unsigned o + ofs <= Ptrofs.max_unsigned ->
    Mem.load Mfloat32 m b (Ptrofs.unsigned o + ofs) = Some (Vsingle f) ->
    v = Vsingle f.
Proof.
  intros ge e le m id fld ofs b o f v He Hce Hle (co & Hco & Hfo) Hofs Hsum Hld.
  inv He.
  match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end; clean_typeof.
  match goal with H : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv H end; clean_typeof.
  match goal with H : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv H end.
  match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    inv H; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  rewrite Hle in *.
  match goal with H : Some _ = Some _ |- _ => injection H as <- <- end.
  match goal with H : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv_deref H end.
  rewrite Hce, Hco in *.
  match goal with H : Some _ = Some _ |- _ => injection H as <- end.
  rewrite Hfo in *.
  match goal with H : OK _ = OK _ |- _ => injection H as <- <- end.
  match goal with H : deref_loc _ _ _ _ _ _ |- _ => inv_deref H end.
  unfold Mem.loadv in *.
  match goal with H : Mem.load _ _ _ (Ptrofs.unsigned (Ptrofs.add ?oo _)) = _ |- _ =>
    rewrite op_ptrofs_add_unsigned in H by (pose proof (Ptrofs.unsigned_range oo); lia) end.
  rewrite Hld in *.
  match goal with H : Some _ = Some _ |- _ => injection H as <- end.
  reflexivity.
Qed.

(* Helper: invert a single Sset loading Object.rawData.asF32[6 + k]. *)
Lemma eval_obj_raw_f32_6plus :
  forall (ge : genv) e le m id k b o f v,
    eval_expr ge e le m
      (Ederef
        (Ebinop Oadd
          (Efield
            (Efield
              (Ederef (Etempvar id (tptr (Tstruct object_collision._Object noattr)))
                (Tstruct object_collision._Object noattr))
              object_collision._rawData (Tunion object_collision.__727 noattr))
            object_collision._asF32 (tarray tfloat 80))
          (Ebinop Oadd (Econst_int (Int.repr 6) tint) (Econst_int (Int.repr k) tint) tint)
          (tptr tfloat)) tfloat) v ->
    genv_cenv ge = OC_CE ->
    le ! id = Some (Vptr b o) ->
    0 <= k <= 2 ->
    Ptrofs.unsigned o + 608 <= Ptrofs.max_unsigned ->
    Mem.load Mfloat32 m b (Ptrofs.unsigned o + (OBJ_RAW_OFF_OC + 4 * (6 + k))) = Some (Vsingle f) ->
    v = Vsingle f.
Proof.
  intros ge e le m id k b o f v He Hce Hle Hk Hmax Hld.
  destruct oc_obj_co as (coObj & HcoObj & HfoRaw & _).
  destruct oc_raw_union_co as (coRaw & HcoRaw & HfoF32).
  inv He.
  match goal with H : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv H end.
  match goal with H : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv H; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  (* Left operand: Efield (Efield (Ederef (Etempvar id)) _rawData) _asF32 *)
  match goal with H : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv H end; clean_typeof.
  match goal with H : eval_lvalue _ _ _ _ (Efield _ object_collision._asF32 _) _ _ _ |- _ => inv H end; clean_typeof.
  match goal with H : eval_expr _ _ _ _ (Efield _ object_collision._rawData _) _ |- _ => inv H end; clean_typeof.
  match goal with H : eval_lvalue _ _ _ _ (Efield _ object_collision._rawData _) _ _ _ |- _ => inv H end; clean_typeof.
  match goal with H : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv H end; clean_typeof.
  match goal with H : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv H end.
  match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    inv H; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  rewrite Hle in *.
  match goal with H : Some _ = Some _ |- _ => injection H as <- <- end.
  match goal with H : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv_deref H end.
  rewrite Hce, HcoObj in *.
  match goal with H : Some _ = Some _ |- _ => injection H as <- end.
  rewrite HfoRaw in *.
  match goal with H : OK _ = OK _ |- _ => injection H as <- <- end.
  match goal with H : deref_loc (Tunion _ _) _ _ _ _ _ |- _ => inv_deref H end.
  rewrite HcoRaw in *.
  match goal with H : Some _ = Some _ |- _ => injection H as <- end.
  rewrite HfoF32 in *.
  match goal with H : OK _ = OK _ |- _ => injection H as <- <- end.
  match goal with H : deref_loc (tarray _ _) _ _ _ _ _ |- _ => inv_deref H end.
  (* Right operand: 6 + k *)
  match goal with H : eval_expr _ _ _ _ (Ebinop Oadd (Econst_int _ _) (Econst_int _ _) _) _ |- _ =>
    inv H; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with H : eval_expr _ _ _ _ (Econst_int (Int.repr 6) _) _ |- _ =>
    inv H; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with H : eval_expr _ _ _ _ (Econst_int (Int.repr k) _) _ |- _ =>
    inv H; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with H : sem_binary_operation _ Oadd (Vint _) _ (Vint _) _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation] in H; rewrite op_sem_add_int in H;
    injection H as <- end.
  match goal with H : sem_binary_operation _ Oadd (Vptr _ _) _ (Vint _) _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation] in H; rewrite op_sem_add_array_int in H;
    cbn [sizeof] in H; injection H as <- <- end.
  (* Deref the float32 at the computed address *)
  match goal with H : deref_loc _ _ _ _ _ _ |- _ => inv_deref H end.
  unfold Mem.loadv in *.
  rewrite !Ptrofs.add_zero in *.
  rewrite Int.add_signed in *.
  assert (H6k : Int.signed (Int.repr 6) + Int.signed (Int.repr k) = 6 + k).
  { rewrite !Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia). lia. }
  rewrite H6k in *.
  rewrite op_ptrofs_of_ints_repr in * by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  assert (Hpm : Ptrofs.max_unsigned >= 65535)
    by (unfold Ptrofs.max_unsigned, Ptrofs.modulus, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize; rewrite op_ptr64_false; simpl; lia).
  assert (Hmul : Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.repr (6 + k)) = Ptrofs.repr (4 * (6 + k))).
  { unfold Ptrofs.mul. rewrite !Ptrofs.unsigned_repr by lia. reflexivity. }
  rewrite Hmul, Ptrofs.add_assoc in *.
  assert (Hsum_off : Ptrofs.add (Ptrofs.repr OBJ_RAW_OFF_OC) (Ptrofs.repr (4 * (6 + k))) =
                     Ptrofs.repr (OBJ_RAW_OFF_OC + 4 * (6 + k))).
  { unfold Ptrofs.add, OBJ_RAW_OFF_OC. rewrite !Ptrofs.unsigned_repr by lia. reflexivity. }
  rewrite Hsum_off in *.
  match goal with H : Mem.load _ _ _ (Ptrofs.unsigned (Ptrofs.add ?oo _)) = _ |- _ =>
    rewrite op_ptrofs_add_unsigned in H
      by (pose proof (Ptrofs.unsigned_range oo); unfold OBJ_RAW_OFF_OC in *; lia) end.
  rewrite Hld in *. match goal with H : Some _ = Some _ |- _ => injection H as <- end. reflexivity.
Qed.

Ltac kill_out_ne :=
  match goal with
  | H : ?x <> ?x |- _ => exfalso; exact (H eq_refl)
  | H1 : ?o = Out_normal, H2 : ?o <> Out_normal |- _ => exfalso; exact (H2 H1)
  | H : Out_normal = Out_return _ |- _ => discriminate H
  | H : Out_return _ = Out_normal |- _ => discriminate H
  end.

Lemma exec_seq_2sets_normal :
  forall fe ge e le m x1 e1 x2 e2 t le' m' out,
    exec_stmt fe ge e le m (Ssequence (Sset x1 e1) (Sset x2 e2)) t le' m' out ->
    out = Out_normal.
Proof.
  intros fe ge e le m x1 e1 x2 e2 t le' m' out H.
  inv H; [ match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; reflexivity
         | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ].
Qed.

Lemma exec_seq_3sets_normal :
  forall fe ge e le m x1 e1 x2 e2 x3 e3 t le' m' out,
    exec_stmt fe ge e le m (Ssequence (Sset x1 e1) (Ssequence (Sset x2 e2) (Sset x3 e3))) t le' m' out ->
    out = Out_normal.
Proof.
  intros fe ge e le m x1 e1 x2 e2 x3 e3 t le' m' out H.
  inv H; [ eapply exec_seq_2sets_normal; eassumption
         | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ].
Qed.

(* Helper: stepping Ssequence (Sset _ _) _ never exits early. *)
Ltac step_seq_set H :=
  inv H;
  [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end;
      kill_out_ne ];
  match goal with
  | Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs
  end;
  try match goal with Hn : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => rename Hn into H end.

(* Helper: pure Sreturn (Some (Econst_int 0)) produces Out_return (Some (Vint 0, tint)). *)
Lemma exec_return_zero :
  forall fe ge e le m t le' m' out,
    exec_stmt fe ge e le m (Sreturn (Some (Econst_int (Int.repr 0) tint))) t le' m' out ->
    out = Out_return (Some (Vint Int.zero, tint)).
Proof.
  intros fe ge e le m t le' m' out H.
  inv H.
  match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  reflexivity.
Qed.

(* Helper: Ssequence (Sreturn 0) _ always produces Out_return (Some (Vint 0, tint)). *)
Lemma exec_seq_left_return_zero :
  forall fe ge e le m s2 t le' m' out,
    exec_stmt fe ge e le m
      (Ssequence (Sreturn (Some (Econst_int (Int.repr 0) tint))) s2) t le' m' out ->
    out = Out_return (Some (Vint Int.zero, tint)).
Proof.
  intros fe ge e le m s2 t le' m' out H.
  inv H.
  - exfalso. pose proof (exec_return_zero _ _ _ _ _ _ _ _ _ ltac:(eassumption)). discriminate.
  - eapply exec_return_zero; eassumption.
Qed.

(* Helper: returning Out_return (Some (Vint 0, tint)) cannot yield Vint Int.one! *)
Lemma outcome_return_zero_not_one : forall m,
  ~ outcome_result_value (Out_return (Some (Vint Int.zero, tint))) tint (Vint Int.one) m.
Proof.
  intros m H. unfold outcome_result_value in H.
  destruct H as [_ Hc]. cbn in Hc. injection Hc as Heq.
  vm_compute in Heq. discriminate Heq.
Qed.

Ltac fast_id_neq := apply Pos.eqb_neq; vm_compute; reflexivity.

Ltac solve_le :=
  repeat (rewrite PTree.gso by fast_id_neq); rewrite PTree.gss; reflexivity.

Ltac resolve_temp_lookup :=
  match goal with
  | E : (PTree.set _ _ _) ! _ = Some _ |- _ =>
      repeat (rewrite PTree.gso in E by fast_id_neq);
      rewrite PTree.gss in E;
      injection E as <-; clear E
  end.


Ltac inv_temp :=
  match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    inv H; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.

Ltac inv_const :=
  match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv H; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.

(** **OPERATIONAL THEOREM 1 (`op_detect_object_hitbox_overlap_return1`)**:
    For ANY CompCert `ClightBigstep.eval_funcall` execution of
    `object_collision.f_detect_object_hitbox_overlap(a, b)` returning
    `Vint Int.one` (assuming only that the pure math call `sqrtf` leaves
    `a`/`b`'s `hitboxHeight` bytes intact):
    there exists `dist : float32` (the exact return value of `sqrtf`) such that
    `clight_hitbox_overlap_cond ha hb dist` holds for the actual `Mem.load`
    hitbox coordinates `ha`, `hb` in memory `m`. *)
Theorem op_detect_object_hitbox_overlap_return1 :
  forall (ge : genv) m ba oa bb ob ha hb t m',
    genv_cenv ge = OC_CE ->
    obj_hitbox_in_mem m ba oa ha ->
    obj_hitbox_in_mem m bb ob hb ->
    (* Pure math sqrtf does not overwrite a/b hitboxHeight fields *)
    (forall bsqrt fd vargs t0 m0 vres,
        Genv.find_symbol ge object_collision._sqrtf = Some bsqrt ->
        Genv.find_funct ge (Vptr bsqrt Ptrofs.zero) = Some fd ->
        eval_funcall function_entry2 ge m fd vargs t0 m0 vres ->
        Mem.load Mfloat32 m0 ba (Ptrofs.unsigned oa + OBJ_HHEIGHT_OFF) =
        Mem.load Mfloat32 m  ba (Ptrofs.unsigned oa + OBJ_HHEIGHT_OFF) /\
        Mem.load Mfloat32 m0 bb (Ptrofs.unsigned ob + OBJ_HHEIGHT_OFF) =
        Mem.load Mfloat32 m  bb (Ptrofs.unsigned ob + OBJ_HHEIGHT_OFF)) ->
    eval_funcall function_entry2 ge m
      (Internal object_collision.f_detect_object_hitbox_overlap)
      [Vptr ba oa; Vptr bb ob] t m' (Vint Int.one) ->
    exists dist : float32, clight_hitbox_overlap_cond ha hb dist.
Proof.
  intros ge m ba oa bb ob ha hb t m' Hce
         (HmaxA & Hax & Hay & Haz & Har & Hah & Had)
         (HmaxB & Hbx & Hby & Hbz & Hbr & Hbh & Hbd)
         Hsqrt_keep Hevf.
  assert (Hpm : Ptrofs.max_unsigned >= 65535)
    by (unfold Ptrofs.max_unsigned, Ptrofs.modulus, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize;
        rewrite op_ptr64_false; simpl; lia).
  destruct oc_obj_co as (coObj & HcoObj & HfoRaw & HfoRad & HfoHgt & HfoDwn).
  (* 1. Invert eval_funcall & function_entry2 *)
  inv Hevf.
  match goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end.
  match goal with H : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [object_collision.f_detect_object_hitbox_overlap fn_vars] in H; inv H end.
  match goal with H : bind_parameter_temps _ _ _ = Some _ |- _ =>
    remember (create_undef_temps (fn_temps object_collision.f_detect_object_hitbox_overlap)) as le_u;
    cbn [object_collision.f_detect_object_hitbox_overlap fn_params bind_parameter_temps] in H;
    injection H as <- end.
  match goal with H : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [object_collision.f_detect_object_hitbox_overlap fn_body] in H; rename H into Hb end.
  match goal with Ho : outcome_result_value _ _ _ _ |- _ =>
    cbn [object_collision.f_detect_object_hitbox_overlap fn_return] in Ho; rename Ho into Hout end.
  (* Helper tactic to invert a nested Ssequence (Ssequence s1 s2) s3 *)
  (* Block 1: _sp3C = a->oPosY - a->hitboxDownOffset *)
  inv Hb; [ | exfalso; match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      pose proof (exec_seq_3sets_normal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1); kill_out_ne end ].
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset object_collision._t'22 _) _) _ _ _ _ |- _ =>
    inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ];
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset object_collision._t'22 _) _ _ _ _ |- _ => inv Hs end;
    match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
      pose proof (eval_obj_raw_f32_6plus ge empty_env _ _ object_collision._a 1 ba oa ha.(oh_posY) _
                    He Hce ltac:(solve_le) ltac:(lia) HmaxA Hay) as Hv; subst end;
    match goal with H1b : exec_stmt _ _ _ _ _ (Ssequence (Sset object_collision._t'23 _) _) _ _ _ _ |- _ =>
      inv H1b; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ] end;
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset object_collision._t'23 _) _ _ _ _ |- _ => inv Hs end;
    match goal with He : eval_expr _ _ _ _ (Efield _ object_collision._hitboxDownOffset _) _ |- _ =>
      pose proof (eval_obj_f32_field ge empty_env _ _ object_collision._a
                    object_collision._hitboxDownOffset OBJ_HDOWN_OFF ba oa ha.(oh_downOffset) _
                    He Hce ltac:(solve_le) (ex_intro _ coObj (conj HcoObj HfoDwn))
                    ltac:(unfold OBJ_HDOWN_OFF; lia) ltac:(unfold OBJ_HDOWN_OFF; lia) Had) as Hv; subst end;
    match goal with H2 : exec_stmt _ _ _ _ _ (Sset object_collision._sp3C _) _ _ _ _ |- _ => inv H2 end;
    match goal with He : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
      match goal with Hx : eval_expr _ _ _ _ (Etempvar object_collision._t'22 _) _ |- _ =>
        inv Hx; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
        resolve_temp_lookup end;
      match goal with Hy : eval_expr _ _ _ _ (Etempvar object_collision._t'23 _) _ |- _ =>
        inv Hy; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
        resolve_temp_lookup end;
      match goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof sem_binary_operation] in Hs;
        rewrite op_sem_sub_f32 in Hs; injection Hs as <- end end end.
  (* Rename remaining body statement to Hb *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset object_collision._t'20 _) _) _) _ _ _ _ |- _ =>
    rename H into Hb end.
  (* Block 2: _sp38 = b->oPosY - b->hitboxDownOffset *)
  inv Hb; [ | exfalso; match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      pose proof (exec_seq_3sets_normal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1); kill_out_ne end ].
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset object_collision._t'20 _) _) _ _ _ _ |- _ =>
    inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ];
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset object_collision._t'20 _) _ _ _ _ |- _ => inv Hs end;
    match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
      pose proof (eval_obj_raw_f32_6plus ge empty_env _ _ object_collision._b 1 bb ob hb.(oh_posY) _
                    He Hce ltac:(solve_le) ltac:(lia) HmaxB Hby) as Hv; subst end;
    match goal with H1b : exec_stmt _ _ _ _ _ (Ssequence (Sset object_collision._t'21 _) _) _ _ _ _ |- _ =>
      inv H1b; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ] end;
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset object_collision._t'21 _) _ _ _ _ |- _ => inv Hs end;
    match goal with He : eval_expr _ _ _ _ (Efield _ object_collision._hitboxDownOffset _) _ |- _ =>
      pose proof (eval_obj_f32_field ge empty_env _ _ object_collision._b
                    object_collision._hitboxDownOffset OBJ_HDOWN_OFF bb ob hb.(oh_downOffset) _
                    He Hce ltac:(solve_le) (ex_intro _ coObj (conj HcoObj HfoDwn))
                    ltac:(unfold OBJ_HDOWN_OFF; lia) ltac:(unfold OBJ_HDOWN_OFF; lia) Hbd) as Hv; subst end;
    match goal with H2 : exec_stmt _ _ _ _ _ (Sset object_collision._sp38 _) _ _ _ _ |- _ => inv H2 end;
    match goal with He : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
      match goal with Hx : eval_expr _ _ _ _ (Etempvar object_collision._t'20 _) _ |- _ =>
        inv Hx; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
        resolve_temp_lookup end;
      match goal with Hy : eval_expr _ _ _ _ (Etempvar object_collision._t'21 _) _ |- _ =>
        inv Hy; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
        resolve_temp_lookup end;
      match goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof sem_binary_operation] in Hs;
        rewrite op_sem_sub_f32 in Hs; injection Hs as <- end end end.
  (* Block 3: _dx = a->oPosX - b->oPosX (only advances le; memory unchanged!) *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset object_collision._t'18 _) _) _) _ _ _ _ |- _ =>
    rename H into Hb end.
  inv Hb; [ | exfalso; match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      pose proof (exec_seq_3sets_normal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1); kill_out_ne end ].
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset object_collision._t'18 _) _) _ _ _ _ |- _ =>
    inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ];
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset object_collision._t'18 _) _ _ _ _ |- _ => inv Hs end;
    match goal with H1b : exec_stmt _ _ _ _ _ (Ssequence (Sset object_collision._t'19 _) _) _ _ _ _ |- _ =>
      inv H1b; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ] end;
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset object_collision._t'19 _) _ _ _ _ |- _ => inv Hs end;
    match goal with H2 : exec_stmt _ _ _ _ _ (Sset object_collision._dx _) _ _ _ _ |- _ => inv H2 end end.
  (* Block 4: _sp30 = _sp3C - _sp38 *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset object_collision._sp30 _) _) _ _ _ _ |- _ =>
    inv H; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset object_collision._sp30 _) _ _ _ _ |- _ => inv Hs end.
  (* Block 5: _dz = a->oPosZ - b->oPosZ *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset object_collision._t'16 _) _) _) _ _ _ _ |- _ =>
    rename H into Hb end.
  inv Hb; [ | exfalso; match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      pose proof (exec_seq_3sets_normal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1); kill_out_ne end ].
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset object_collision._t'16 _) _) _ _ _ _ |- _ =>
    inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ];
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset object_collision._t'16 _) _ _ _ _ |- _ => inv Hs end;
    match goal with H1b : exec_stmt _ _ _ _ _ (Ssequence (Sset object_collision._t'17 _) _) _ _ _ _ |- _ =>
      inv H1b; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ] end;
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset object_collision._t'17 _) _ _ _ _ |- _ => inv Hs end;
    match goal with H2 : exec_stmt _ _ _ _ _ (Sset object_collision._dz _) _ _ _ _ |- _ => inv H2 end end.
  (* Block 6: _collisionRadius = a->hitboxRadius + b->hitboxRadius *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset object_collision._t'14 _) _) _) _ _ _ _ |- _ =>
    rename H into Hb end.
  inv Hb; [ | exfalso; match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      pose proof (exec_seq_3sets_normal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1); kill_out_ne end ].
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset object_collision._t'14 _) _) _ _ _ _ |- _ =>
    inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ];
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset object_collision._t'14 _) _ _ _ _ |- _ => inv Hs end;
    match goal with He : eval_expr _ _ _ _ (Efield _ object_collision._hitboxRadius _) _ |- _ =>
      pose proof (eval_obj_f32_field ge empty_env _ _ object_collision._a
                    object_collision._hitboxRadius OBJ_HRAD_OFF ba oa ha.(oh_radius) _
                    He Hce ltac:(solve_le) (ex_intro _ coObj (conj HcoObj HfoRad))
                    ltac:(unfold OBJ_HRAD_OFF; lia) ltac:(unfold OBJ_HRAD_OFF; lia) Har) as Hv; subst end;
    match goal with H1b : exec_stmt _ _ _ _ _ (Ssequence (Sset object_collision._t'15 _) _) _ _ _ _ |- _ =>
      inv H1b; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ] end;
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset object_collision._t'15 _) _ _ _ _ |- _ => inv Hs end;
    match goal with He : eval_expr _ _ _ _ (Efield _ object_collision._hitboxRadius _) _ |- _ =>
      pose proof (eval_obj_f32_field ge empty_env _ _ object_collision._b
                    object_collision._hitboxRadius OBJ_HRAD_OFF bb ob hb.(oh_radius) _
                    He Hce ltac:(solve_le) (ex_intro _ coObj (conj HcoObj HfoRad))
                    ltac:(unfold OBJ_HRAD_OFF; lia) ltac:(unfold OBJ_HRAD_OFF; lia) Hbr) as Hv; subst end;
    match goal with H2 : exec_stmt _ _ _ _ _ (Sset object_collision._collisionRadius _) _ _ _ _ |- _ => inv H2 end;
    match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
      match goal with Hx : eval_expr _ _ _ _ (Etempvar object_collision._t'14 _) _ |- _ =>
        inv Hx; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
        resolve_temp_lookup end;
      match goal with Hy : eval_expr _ _ _ _ (Etempvar object_collision._t'15 _) _ |- _ =>
        inv Hy; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
        resolve_temp_lookup end;
      match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof sem_binary_operation] in Hs;
        rewrite op_sem_add_f32 in Hs; injection Hs as <- end end end.
  (* Block 7: _t'1 = sqrtf(...); _distance = _t'1 *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Scall _ _ _) _) _) _ _ _ _ |- _ =>
    rename H into Hb end.
  inv Hb; [ |
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) _) _ _ _ _ |- _ =>
      inv H1; [ match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne
              | match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc end; kill_out_ne ] end ].
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) _) _ _ _ _ |- _ =>
    inv H1; [ | match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc end; kill_out_ne ];
    match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc end;
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset object_collision._distance _) _ _ _ _ |- _ =>
      cbn [set_opttemp] in Hs; inv Hs end;
    match goal with He : eval_expr _ _ _ _ (Etempvar object_collision._t'1 _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
      resolve_temp_lookup end end.
  (* Extract sqrtf's symbol & memory preservation on a/b hitboxHeight *)
  match goal with Hfe : eval_expr _ _ _ _ (Evar object_collision._sqrtf _) _ |- _ =>
    inv Hfe; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl end;
    [ match goal with E : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in E; discriminate E end | ];
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv_deref Hd end end.
  match goal with
  | Hsym : Genv.find_symbol _ object_collision._sqrtf = Some ?bsqrt,
    Hff  : Genv.find_funct _ (Vptr ?bsqrt _) = Some ?fd,
    Hfc  : eval_funcall function_entry2 _ _ ?fd _ _ _ _ |- _ =>
      destruct (Hsqrt_keep _ _ _ _ _ _ Hsym Hff Hfc) as [Hah_sq Hbh_sq];
      rewrite Hah in Hah_sq; rewrite Hbh in Hbh_sq
  end.
  (* Block 8: if (_collisionRadius > _distance) { ... } return 0; *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) (Sreturn _)) _ _ _ _ |- _ =>
    rename H into Hb end.
  (* Invert outer Ssequence (Sifthenelse ...) (Sreturn 0) *)
  inv Hb;
    [ exfalso;
      match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ =>
        pose proof (exec_return_zero _ _ _ _ _ _ _ _ _ Hr) as Eout;
        subst out; exact (outcome_return_zero_not_one _ Hout) end
    | ].
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ => inv Hif end.
  (* Evaluate condition: _collisionRadius > _distance *)
  match goal with Hcond : eval_expr _ _ _ _ (Ebinop Ogt _ _ _) _ |- _ =>
    inv Hcond; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
    match goal with Hx : eval_expr _ _ _ _ (Etempvar object_collision._collisionRadius _) _ |- _ =>
      inv Hx; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
      resolve_temp_lookup end;
    match goal with Hy : eval_expr _ _ _ _ (Etempvar object_collision._distance _) _ |- _ =>
      inv Hy; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
      resolve_temp_lookup end end.
  (* vres_sq must be Vsingle dist for sem_cmp on tfloat to succeed! *)
  match goal with Hs : sem_binary_operation _ Ogt (Vsingle _) _ ?vd _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation] in Hs;
    destruct vd as [| | | | dist |]; try (cbn in Hs; discriminate Hs);
    rewrite op_sem_cmp_f32 in Hs; injection Hs as <- end.
  (* b must be true; otherwise Sskip -> Out_normal, impossible since out = Out_return (1)! *)
  match goal with Hbval : bool_val _ _ _ = Some _ |- _ => rename Hbval into Hbv1 end.
  cbn [typeof] in Hbv1.
  apply op_bool_val_of_bool in Hbv1. subst.
  match goal with Hbr : exec_stmt _ _ _ _ _ (if ?c then _ else _) _ _ _ _ |- _ =>
    destruct c eqn:Hc1;
    [ cbv iota in Hbr
    | cbv iota in Hbr; inv Hbr; kill_out_ne ] end.
  exists dist.
  (* Inside THEN branch:
     (1) _sp20 = a->hitboxHeight + _sp3C
     (2) _sp1C = b->hitboxHeight + _sp38
     (3) if (_sp3C > _sp1C) return 0;
     (4) if (_sp20 < _sp38) return 0; *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset object_collision._t'13 _) _) _) _ _ _ _ |- _ =>
    rename H into Hthen end.
  (* Step (1): _sp20 = a->hitboxHeight + _sp3C *)
  inv Hthen; [ | exfalso; match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sset _ _)) _ _ _ _ |- _ =>
      pose proof (exec_seq_2sets_normal _ _ _ _ _ _ _ _ _ _ _ _ _ H1); kill_out_ne end ].
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset object_collision._t'13 _) _) _ _ _ _ |- _ =>
    inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ];
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset object_collision._t'13 _) _ _ _ _ |- _ => inv Hs end;
    match goal with He : eval_expr _ _ _ _ (Efield _ object_collision._hitboxHeight _) _ |- _ =>
      pose proof (eval_obj_f32_field ge empty_env _ _ object_collision._a
                    object_collision._hitboxHeight OBJ_HHEIGHT_OFF ba oa ha.(oh_height) _
                    He Hce ltac:(solve_le) (ex_intro _ coObj (conj HcoObj HfoHgt))
                    ltac:(unfold OBJ_HHEIGHT_OFF; lia) ltac:(unfold OBJ_HHEIGHT_OFF; lia) Hah_sq) as Hv; subst end;
    match goal with H2 : exec_stmt _ _ _ _ _ (Sset object_collision._sp20 _) _ _ _ _ |- _ => inv H2 end;
    match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
      match goal with Hx : eval_expr _ _ _ _ (Etempvar object_collision._t'13 _) _ |- _ =>
        inv Hx; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
        resolve_temp_lookup end;
      match goal with Hy : eval_expr _ _ _ _ (Etempvar object_collision._sp3C _) _ |- _ =>
        inv Hy; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
        resolve_temp_lookup end;
      match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof sem_binary_operation] in Hs;
        rewrite op_sem_add_f32 in Hs; injection Hs as <- end end end.
  (* Step (2): _sp1C = b->hitboxHeight + _sp38 *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset object_collision._t'12 _) _) _) _ _ _ _ |- _ =>
    rename H into Hthen2 end.
  inv Hthen2; [ | exfalso; match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sset _ _)) _ _ _ _ |- _ =>
      pose proof (exec_seq_2sets_normal _ _ _ _ _ _ _ _ _ _ _ _ _ H1); kill_out_ne end ].
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset object_collision._t'12 _) _) _ _ _ _ |- _ =>
    inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ];
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset object_collision._t'12 _) _ _ _ _ |- _ => inv Hs end;
    match goal with He : eval_expr _ _ _ _ (Efield _ object_collision._hitboxHeight _) _ |- _ =>
      pose proof (eval_obj_f32_field ge empty_env _ _ object_collision._b
                    object_collision._hitboxHeight OBJ_HHEIGHT_OFF bb ob hb.(oh_height) _
                    He Hce ltac:(solve_le) (ex_intro _ coObj (conj HcoObj HfoHgt))
                    ltac:(unfold OBJ_HHEIGHT_OFF; lia) ltac:(unfold OBJ_HHEIGHT_OFF; lia) Hbh_sq) as Hv; subst end;
    match goal with H2 : exec_stmt _ _ _ _ _ (Sset object_collision._sp1C _) _ _ _ _ |- _ => inv H2 end;
    match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
      match goal with Hx : eval_expr _ _ _ _ (Etempvar object_collision._t'12 _) _ |- _ =>
        inv Hx; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
        resolve_temp_lookup end;
      match goal with Hy : eval_expr _ _ _ _ (Etempvar object_collision._sp38 _) _ |- _ =>
        inv Hy; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
        resolve_temp_lookup end;
      match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof sem_binary_operation] in Hs;
        rewrite op_sem_add_f32 in Hs; injection Hs as <- end end end.
  (* Step (3): if (_sp3C > _sp1C) return 0; *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Ebinop Ogt _ _ _) _ _) _) _ _ _ _ |- _ =>
    rename H into Hchk2 end.
  inv Hchk2;
    [ | (* early exit -> returned 0, contradicts Hout! *)
        exfalso;
        match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif2 end;
        match goal with
        | Hr : exec_stmt _ _ _ _ _ (if ?bv then _ else Sskip) _ _ _ _ |- _ =>
            destruct bv;
            [ pose proof (exec_return_zero _ _ _ _ _ _ _ _ _ Hr) as Eout; subst out;
              exact (outcome_return_zero_not_one _ Hout)
            | inv Hr; kill_out_ne ]
        end ].
  match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Ogt _ _ _) _ _) _ _ _ _ |- _ => inv Hif2 end.
  match goal with Hcond : eval_expr _ _ _ _ (Ebinop Ogt (Etempvar object_collision._sp3C _) _ _) _ |- _ =>
    inv Hcond; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
    match goal with Hx : eval_expr _ _ _ _ (Etempvar object_collision._sp3C _) _ |- _ =>
      inv Hx; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
      resolve_temp_lookup end;
    match goal with Hy : eval_expr _ _ _ _ (Etempvar object_collision._sp1C _) _ |- _ =>
      inv Hy; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
      resolve_temp_lookup end;
    match goal with Hs : sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof sem_binary_operation] in Hs; rewrite op_sem_cmp_f32 in Hs; injection Hs as <- end end.
  match goal with Hbval : bool_val _ _ _ = Some _ |- _ => rename Hbval into Hbv2 end.
  cbn [typeof] in Hbv2. apply op_bool_val_of_bool in Hbv2. subst.
  match goal with Hbr : exec_stmt _ _ _ _ _ (if ?c then _ else _) _ _ _ _ |- _ =>
    destruct c eqn:Hc2;
    [ exfalso; cbv iota in Hbr; pose proof (exec_return_zero _ _ _ _ _ _ _ _ _ Hbr) as Er; discriminate Er
    | cbv iota in Hbr; inv Hbr ] end.
  (* Step (4): if (_sp20 < _sp38) return 0; *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Ebinop Olt _ _ _) _ _) _) _ _ _ _ |- _ =>
    rename H into Hchk3 end.
  inv Hchk3;
    [ | exfalso;
        match goal with Hif3 : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif3 end;
        match goal with
        | Hr : exec_stmt _ _ _ _ _ (if ?bv then _ else Sskip) _ _ _ _ |- _ =>
            destruct bv;
            [ pose proof (exec_return_zero _ _ _ _ _ _ _ _ _ Hr) as Eout; subst out;
              exact (outcome_return_zero_not_one _ Hout)
            | inv Hr; kill_out_ne ]
        end ].
  match goal with Hif3 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Olt _ _ _) _ _) _ _ _ _ |- _ => inv Hif3 end.
  match goal with Hcond : eval_expr _ _ _ _ (Ebinop Olt (Etempvar object_collision._sp20 _) _ _) _ |- _ =>
    inv Hcond; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
    match goal with Hx : eval_expr _ _ _ _ (Etempvar object_collision._sp20 _) _ |- _ =>
      inv Hx; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
      resolve_temp_lookup end;
    match goal with Hy : eval_expr _ _ _ _ (Etempvar object_collision._sp38 _) _ |- _ =>
      inv Hy; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
      resolve_temp_lookup end;
    match goal with Hs : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof sem_binary_operation] in Hs; rewrite op_sem_cmp_f32 in Hs; injection Hs as <- end end.
  match goal with Hbval : bool_val _ _ _ = Some _ |- _ => rename Hbval into Hbv3 end.
  cbn [typeof] in Hbv3. apply op_bool_val_of_bool in Hbv3. subst.
  match goal with Hbr : exec_stmt _ _ _ _ _ (if ?c then _ else _) _ _ _ _ |- _ =>
    destruct c eqn:Hc3;
    [ exfalso; cbv iota in Hbr; pose proof (exec_return_zero _ _ _ _ _ _ _ _ _ Hbr) as Er; discriminate Er
    | ] end.
  (* All 3 exact IEEE-754 Float32 conditions proved directly from operational Clight execution! *)
  unfold clight_hitbox_overlap_cond.
  exact (conj Hc1 (conj Hc2 Hc3)).
Qed.

(** **OPERATIONAL COROLLARY 1b (`op_detect_overlap_jrb_star3_return1`)**:
    Specializes `op_detect_object_hitbox_overlap_return1` to synced Mario
    (`mario_hitbox_synced`) and fixed JRB Star 3 (`star3_fixed_hitbox`):
    ANY operational `ClightBigstep.eval_funcall` returning `Vint Int.one`
    forces `dist < 117.0f`, `my <= -2450.0f`, and `my + h >= -2500.0f`
    (`h in {100.0f, 160.0f}`). *)
Corollary op_detect_overlap_jrb_star3_return1 :
  forall (ge : genv) m ba oa bb ob ha mx my mz t m',
    genv_cenv ge = OC_CE ->
    mario_hitbox_synced ha mx my mz ->
    obj_hitbox_in_mem m ba oa ha ->
    obj_hitbox_in_mem m bb ob star3_fixed_hitbox ->
    (forall bsqrt fd vargs t0 m0 vres,
        Genv.find_symbol ge object_collision._sqrtf = Some bsqrt ->
        Genv.find_funct ge (Vptr bsqrt Ptrofs.zero) = Some fd ->
        eval_funcall function_entry2 ge m fd vargs t0 m0 vres ->
        Mem.load Mfloat32 m0 ba (Ptrofs.unsigned oa + OBJ_HHEIGHT_OFF) =
        Mem.load Mfloat32 m  ba (Ptrofs.unsigned oa + OBJ_HHEIGHT_OFF) /\
        Mem.load Mfloat32 m0 bb (Ptrofs.unsigned ob + OBJ_HHEIGHT_OFF) =
        Mem.load Mfloat32 m  bb (Ptrofs.unsigned ob + OBJ_HHEIGHT_OFF)) ->
    eval_funcall function_entry2 ge m
      (Internal object_collision.f_detect_object_hitbox_overlap)
      [Vptr ba oa; Vptr bb ob] t m' (Vint Int.one) ->
    exists dist : float32,
      Float32.cmp Cgt (f32_of_Z 117) dist = true /\
      Float32.cmp Cgt (Float32.sub my ZERO_F32) STAR3_MAX_MARIO_Y_F32 = false /\
      ((Float32.cmp Clt (Float32.add MARIO_HEIGHT_NORMAL_F32 (Float32.sub my ZERO_F32)) STAR3_Y_F32 = false) \/
       (Float32.cmp Clt (Float32.add MARIO_HEIGHT_SHORT_F32 (Float32.sub my ZERO_F32)) STAR3_Y_F32 = false)).
Proof.
  intros ge m ba oa bb ob ha mx my mz t m' Hce Hsync Hma Hmb Hsq Hevf.
  destruct (op_detect_object_hitbox_overlap_return1 ge m ba oa bb ob ha star3_fixed_hitbox t m'
              Hce Hma Hmb Hsq Hevf) as [dist Hov].
  exists dist. eapply jrb_star3_hitbox_necessary_cond; eassumption.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Operational ClightBigstep Proofs for interaction.f_interact_star_or_key *)
(* ----------------------------------------------------------------------- *)

(** **OPERATIONAL THEOREM 2a (`op_interact_star_or_key_dead_noop`)**:
    When `m->health < 256` (`0x100`) in CompCert memory `m`, ANY operational
    `ClightBigstep.eval_funcall` of `interaction.f_interact_star_or_key` makes
    ZERO calls (never calls `save_file_collect_star_or_key`), leaves memory
    unchanged (`m' = m`), emits `E0`, and returns `Vint Int.zero`. *)
Theorem op_interact_star_or_key_dead_noop :
  forall (ge : genv) m bm om itype bo oo health t m' vres,
    genv_cenv ge = INT_CE ->
    Ptrofs.unsigned om + MS_HEALTH_OFF <= Ptrofs.max_unsigned ->
    Mem.load Mint16signed m bm (Ptrofs.unsigned om + MS_HEALTH_OFF) = Some (Vint health) ->
    Int.signed health < MARIO_ALIVE_HEALTH_MIN ->
    eval_funcall function_entry2 ge m
      (Internal interaction.f_interact_star_or_key)
      [Vptr bm om; Vint itype; Vptr bo oo] t m' vres ->
    t = E0 /\ m' = m /\ vres = Vint Int.zero.
Proof.
  intros ge m bm om itype bo oo health t m' vres Hce HmaxM HldH Hdead Hevf.
  assert (Hpm : Ptrofs.max_unsigned >= 65535)
    by (unfold Ptrofs.max_unsigned, Ptrofs.modulus, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize;
        rewrite op_ptr64_false; simpl; lia).
  destruct int_ms_co as (coMS & HcoMS & HfoH).
  assert (Hev_health : forall le0 v,
             eval_expr ge empty_env le0 m
               (Efield (Ederef (Etempvar interaction._m (tptr (Tstruct interaction._MarioState noattr)))
                               (Tstruct interaction._MarioState noattr))
                       interaction._health tshort) v ->
             le0 ! interaction._m = Some (Vptr bm om) ->
             v = Vint health).
  { intros le0 v He Hlm.
    inv He; clean_typeof.
    match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end; clean_typeof.
    match goal with H : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
      inv H; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end end.
    clean_typeof.
    inv_temp.
    match goal with E : le0 ! interaction._m = Some _ |- _ => rewrite Hlm in E; injection E as -> -> end.
    match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv_deref Hd end.
    match goal with E : (genv_cenv ge) ! interaction._MarioState = Some _ |- _ =>
      rewrite Hce, HcoMS in E; injection E as <- end.
    match goal with E : field_offset _ interaction._health _ = OK _ |- _ =>
      rewrite Hce, HfoH in E; injection E as <- <- end.
    match goal with Hd : deref_loc tshort _ _ _ _ _ |- _ => inv_deref Hd end.
    match goal with H : Mem.loadv _ _ _ = Some _ |- _ => rename H into Hmv end.
    unfold Mem.loadv in Hmv.
    match goal with H : Mem.load _ _ _ (Ptrofs.unsigned (Ptrofs.add ?oo _)) = _ |- _ =>
      rewrite op_ptrofs_add_unsigned in H by (pose proof (Ptrofs.unsigned_range oo); unfold MS_HEALTH_OFF in *; lia) end.
    rewrite HldH in Hmv. injection Hmv as <-.
    reflexivity. }
  assert (Hge_false : Int.lt health (Int.repr 256) = true).
  { unfold Int.lt. rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    unfold MARIO_ALIVE_HEALTH_MIN in Hdead. destruct (zlt (Int.signed health) 256); [ reflexivity | lia ]. }
  inv Hevf.
  match goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end.
  match goal with H : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [interaction.f_interact_star_or_key fn_vars] in H; inv H end.
  match goal with H : bind_parameter_temps _ _ (create_undef_temps ?ts) = Some _ |- _ =>
    remember (create_undef_temps ts) as le_u;
    cbn [interaction.f_interact_star_or_key fn_params bind_parameter_temps] in H;
    injection H as <- end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ =>
    rewrite (eq_refl : blocks_of_env ge empty_env = nil) in Hf;
    cbn [Mem.free_list] in Hf; injection Hf as <- end.
  match goal with H : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [interaction.f_interact_star_or_key fn_body] in H; rename H into Hb end.
  match goal with Ho : outcome_result_value _ _ _ _ |- _ =>
    cbn [interaction.f_interact_star_or_key fn_return] in Ho; rename Ho into Hout end.
  (* 1. _starGrabAction = 4866 *)
  inv Hb; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset interaction._starGrabAction _) _ _ _ _ |- _ => inv Hs end.
  (* 2. _noExit = (o->oInteractionSubtype & 1024) != 0 *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset interaction._t'14 _) _) _) _ _ _ _ |- _ =>
    rename H into Hb2 end.
  inv Hb2; [ | match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sset _ _)) _ _ _ _ |- _ =>
      pose proof (exec_seq_2sets_normal _ _ _ _ _ _ _ _ _ _ _ _ _ H1); kill_out_ne end ].
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'14 _) _) _ _ _ _ |- _ =>
    inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ];
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset interaction._t'14 _) _ _ _ _ |- _ => inv Hs end;
    match goal with H2 : exec_stmt _ _ _ _ _ (Sset interaction._noExit _) _ _ _ _ |- _ => inv H2 end end.
  (* 3. _grandStar = (o->oInteractionSubtype & 2048) != 0 *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset interaction._t'13 _) _) _) _ _ _ _ |- _ =>
    rename H into Hb3 end.
  inv Hb3; [ | match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sset _ _)) _ _ _ _ |- _ =>
      pose proof (exec_seq_2sets_normal _ _ _ _ _ _ _ _ _ _ _ _ _ H1); kill_out_ne end ].
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'13 _) _) _ _ _ _ |- _ =>
    inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ];
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset interaction._t'13 _) _ _ _ _ |- _ => inv Hs end;
    match goal with H2 : exec_stmt _ _ _ _ _ (Sset interaction._grandStar _) _ _ _ _ |- _ => inv H2 end end.
  (* 4. _t'4 = m->health; if (_t'4 >= 256) { ... } return 0; *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset interaction._t'4 _) _) (Sreturn _)) _ _ _ _ |- _ =>
    rename H into Hb4 end.
  inv Hb4.
  - (* Ssequence (if ...) Sreturn 0 executed normally through the if *)
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'4 _) _) _ _ _ _ |- _ =>
      inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ];
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset interaction._t'4 _) _ _ _ _ |- _ => inv Hs end;
      match goal with He : eval_expr _ _ _ _ (Efield _ interaction._health _) _ |- _ =>
        pose proof (Hev_health _ _ He ltac:(solve_le)) as Hv; subst end;
      match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ => inv Hif end end.
    match goal with Hc : eval_expr _ _ _ _ (Ebinop Oge _ _ _) _ |- _ =>
      inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Hx : eval_expr _ _ _ _ (Etempvar interaction._t'4 _) _ |- _ =>
      inv Hx; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
      resolve_temp_lookup end.
    match goal with Hy : eval_expr _ _ _ _ (Econst_int (Int.repr 256) _) _ |- _ =>
      inv Hy; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Hs : sem_binary_operation _ Oge _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof sem_binary_operation] in Hs;
      rewrite op_sem_ge_short_int, Hge_false in Hs; cbn [negb] in Hs; injection Hs as <- end.
    match goal with Hbv : bool_val _ _ _ = Some _ |- _ => rename Hbv into Hbv0 end.
    cbn [typeof] in Hbv0. apply (op_bool_val_of_bool false) in Hbv0. subst.
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    match goal with Hret : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hret end.
    match goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    cbn [outcome_result_value tuint] in Hout.
    destruct Hout as (_ & Hc). cbn [typeof sem_cast classify_cast] in Hc. injection Hc as <-.
    repeat split; reflexivity.
  - (* Early exit inside the if -> impossible because health < 256 takes Sskip! *)
    exfalso.
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'4 _) _) _ _ _ _ |- _ =>
      inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ];
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset interaction._t'4 _) _ _ _ _ |- _ => inv Hs end;
      match goal with He : eval_expr _ _ _ _ (Efield _ interaction._health _) _ |- _ =>
        pose proof (Hev_health _ _ He ltac:(solve_le)) as Hv; subst end;
      match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ => inv Hif end end.
    match goal with Hc : eval_expr _ _ _ _ (Ebinop Oge _ _ _) _ |- _ =>
      inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Hx : eval_expr _ _ _ _ (Etempvar interaction._t'4 _) _ |- _ =>
      inv Hx; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
      resolve_temp_lookup end.
    match goal with Hy : eval_expr _ _ _ _ (Econst_int (Int.repr 256) _) _ |- _ =>
      inv Hy; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Hs : sem_binary_operation _ Oge _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof sem_binary_operation] in Hs;
      rewrite op_sem_ge_short_int, Hge_false in Hs; cbn [negb] in Hs; injection Hs as <- end.
    match goal with Hbv : bool_val _ _ _ = Some _ |- _ => rename Hbv into Hbv0 end.
    cbn [typeof] in Hbv0. apply (op_bool_val_of_bool false) in Hbv0. subst.
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    kill_out_ne.
Qed.

(** **OPERATIONAL COROLLARY 2b (`op_interact_star_or_key_requires_alive`)**:
    Any operational `eval_funcall` of `interaction.f_interact_star_or_key` that
    either mutates memory (`m' <> m`) or returns nonzero (`vres <> Vint Int.zero`)
    operationally requires `Int.signed health >= MARIO_ALIVE_HEALTH_MIN (256)`. *)
Corollary op_interact_star_or_key_requires_alive :
  forall (ge : genv) m bm om itype bo oo health t m' vres,
    genv_cenv ge = INT_CE ->
    Ptrofs.unsigned om + MS_HEALTH_OFF <= Ptrofs.max_unsigned ->
    Mem.load Mint16signed m bm (Ptrofs.unsigned om + MS_HEALTH_OFF) = Some (Vint health) ->
    eval_funcall function_entry2 ge m
      (Internal interaction.f_interact_star_or_key)
      [Vptr bm om; Vint itype; Vptr bo oo] t m' vres ->
    (m' <> m \/ vres <> Vint Int.zero) ->
    Int.signed health >= MARIO_ALIVE_HEALTH_MIN.
Proof.
  intros ge m bm om itype bo oo health t m' vres Hce Hmax Hld Hevf Hact.
  destruct (Z_lt_ge_dec (Int.signed health) MARIO_ALIVE_HEALTH_MIN) as [Hlt | Hge];
    [ | exact Hge ].
  exfalso.
  destruct (op_interact_star_or_key_dead_noop ge m bm om itype bo oo health t m' vres
              Hce Hmax Hld Hlt Hevf) as (_ & Hm & Hv).
  destruct Hact as [Hact | Hact]; apply Hact; assumption.
Qed.

(** **OPERATIONAL THEOREM 2c (`op_interact_star_or_key_starIndex_exec`)**:
    Operational `ClightBigstep.exec_stmt` of the exact `starIndex` extraction
    snippet inside `interaction.f_interact_star_or_key` (`interaction.v:5154-5171`):
    reading `o->oBhvParams` (`Mint32` at `bo + 392`) operationally binds
    `_starIndex = (bp >> 24) & 31` in `le'`. *)
Definition s_extract_star_index : statement :=
  Ssequence
    (Sset interaction._t'8
      (Ederef
        (Ebinop Oadd
          (Efield
            (Efield
              (Ederef (Etempvar interaction._o (tptr (Tstruct interaction._Object noattr)))
                (Tstruct interaction._Object noattr))
              interaction._rawData (Tunion interaction.__727 noattr))
            interaction._asS32 (tarray tint 80))
          (Econst_int (Int.repr 64) tint) (tptr tint)) tint))
    (Sset interaction._starIndex
      (Ebinop Oand
        (Ebinop Oshr (Etempvar interaction._t'8 tint) (Econst_int (Int.repr 24) tint) tint)
        (Econst_int (Int.repr 31) tint) tint)).

Theorem op_interact_star_or_key_starIndex_exec :
  forall (ge : genv) e le m bo oo bp t le' m' out,
    genv_cenv ge = INT_CE ->
    le ! interaction._o = Some (Vptr bo oo) ->
    Ptrofs.unsigned oo + 608 <= Ptrofs.max_unsigned ->
    Mem.load Mint32 m bo (Ptrofs.unsigned oo + OBJ_BHV_PARAMS_OFF) = Some (Vint bp) ->
    exec_stmt function_entry2 ge e le m s_extract_star_index t le' m' out ->
    m' = m /\ out = Out_normal /\
    le' ! interaction._starIndex = Some (Vint (Int.and (Int.shr bp (Int.repr 24)) (Int.repr 31))).
Proof.
  intros ge e le m bo oo bp t le' m' out Hce Hlo Hmax Hld Hx.
  assert (Hpm : Ptrofs.max_unsigned >= 65535)
    by (unfold Ptrofs.max_unsigned, Ptrofs.modulus, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize;
        rewrite op_ptr64_false; simpl; lia).
  destruct int_obj_co as (coObj & HcoObj & HfoRaw).
  destruct int_raw_union_co as (coRaw & HcoRaw & HfoS32 & _).
  unfold s_extract_star_index in Hx.
  inv Hx; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset interaction._t'8 _) _ _ _ _ |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
    inv He; clean_typeof end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  match goal with Ha : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv Ha; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ] end.
  match goal with Hf : eval_expr _ _ _ _ (Efield _ interaction._asS32 _) _ |- _ => inv Hf end; clean_typeof.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ interaction._asS32 _) _ _ _ |- _ => inv Hl end; clean_typeof.
  match goal with Hf : eval_expr _ _ _ _ (Efield _ interaction._rawData _) _ |- _ => inv Hf end; clean_typeof.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ interaction._rawData _) _ _ _ |- _ => inv Hl end; clean_typeof.
  match goal with Hd : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
    inv Hd; match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end end; clean_typeof.
  inv_temp.
  match goal with E : le ! interaction._o = Some _ |- _ => rewrite Hlo in E; injection E as <- <- end.
  match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv_deref Hd end.
  match goal with E : (genv_cenv ge) ! interaction._Object = Some _ |- _ =>
    rewrite Hce, HcoObj in E; injection E as <- end.
  match goal with E : field_offset _ interaction._rawData _ = OK _ |- _ =>
    rewrite Hce, HfoRaw in E; injection E as <- <- end.
  match goal with Hd : deref_loc (Tunion _ _) _ _ _ _ _ |- _ => inv_deref Hd end.
  match goal with E : (genv_cenv ge) ! interaction.__727 = Some _ |- _ =>
    rewrite Hce, HcoRaw in E; injection E as <- end.
  match goal with E : union_field_offset _ interaction._asS32 _ = OK _ |- _ =>
    rewrite Hce, HfoS32 in E; injection E as <- <- end.
  match goal with Hd : deref_loc (tarray _ _) _ _ _ _ _ |- _ => inv_deref Hd end.
  inv_const.
  match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation] in Hs;
    rewrite op_sem_add_array_int in Hs; cbn [sizeof] in Hs; injection Hs as <- <- end.
  match goal with Hd : deref_loc tint _ _ _ _ _ |- _ => inv_deref Hd end.
  match goal with Hm : Mem.loadv _ _ _ = Some _ |- _ =>
    unfold Mem.loadv in Hm; rewrite !Ptrofs.add_zero in Hm;
    rewrite op_ptrofs_of_ints_repr in Hm by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia);
    assert (Hmul64 : Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.repr 64) = Ptrofs.repr 256)
      by (unfold Ptrofs.mul; rewrite !Ptrofs.unsigned_repr by lia; reflexivity);
    rewrite Hmul64, Ptrofs.add_assoc in Hm;
    assert (Hadd392 : Ptrofs.add (Ptrofs.repr 136) (Ptrofs.repr 256) = Ptrofs.repr OBJ_BHV_PARAMS_OFF)
      by (unfold Ptrofs.add, OBJ_BHV_PARAMS_OFF; rewrite !Ptrofs.unsigned_repr by lia; reflexivity);
    rewrite Hadd392 in Hm;
    match goal with H : Mem.load _ _ _ (Ptrofs.unsigned (Ptrofs.add ?oo0 _)) = _ |- _ =>
      rewrite op_ptrofs_add_unsigned in H by (pose proof (Ptrofs.unsigned_range oo0); unfold OBJ_BHV_PARAMS_OFF in *; lia) end;
    rewrite Hld in Hm; injection Hm as <- end.
  match goal with H2 : exec_stmt _ _ _ _ _ (Sset interaction._starIndex _) _ _ _ _ |- _ => inv H2 end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hsh : eval_expr _ _ _ _ (Ebinop Oshr _ _ _) _ |- _ =>
    inv Hsh; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar interaction._t'8 _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
    resolve_temp_lookup end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 24) _) _ |- _ =>
    inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hs : sem_binary_operation _ Oshr _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation] in Hs;
    assert (H24 : Int.ltu (Int.repr 24) Int.iwordsize = true) by (vm_compute; reflexivity);
    rewrite (op_sem_shr_int _ _ H24) in Hs;
    injection Hs as <- end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 31) _) _ |- _ =>
    inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hs : sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation] in Hs;
    rewrite op_sem_and_int in Hs;
    injection Hs as <- end.
  split; [ reflexivity | split; [ reflexivity | rewrite PTree.gss; reflexivity ] ].
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Operational ClightBigstep Proofs for                                 *)
(*    save_file.f_save_file_collect_star_or_key &                          *)
(*    save_file.f_save_file_set_star_flags                                 *)
(* ----------------------------------------------------------------------- *)

(** **OPERATIONAL THEOREM 3a (`op_save_file_collect_preamble_exec`)**:
    Operational `ClightBigstep.exec_stmt` of the entry preamble of
    `save_file.f_save_file_collect_star_or_key` (`save_file.v:1599-1613`):
    operationally loads `gCurrSaveFileNum` and `gCurrCourseNum` and binds
    `_fileIndex = fileNum - 1`, `_courseIndex = courseNum - 1`, and
    `_starFlag = 1 << starIndex` (`Int.shl Int.one starIndex`). *)
Definition s_save_file_collect_preamble : statement :=
  Ssequence
    (Ssequence
      (Sset save_file._t'10 (Evar save_file._gCurrSaveFileNum tshort))
      (Sset save_file._fileIndex
        (Ebinop Osub (Etempvar save_file._t'10 tshort) (Econst_int (Int.repr 1) tint) tint)))
    (Ssequence
      (Ssequence
        (Sset save_file._t'9 (Evar save_file._gCurrCourseNum tshort))
        (Sset save_file._courseIndex
          (Ebinop Osub (Etempvar save_file._t'9 tshort) (Econst_int (Int.repr 1) tint) tint)))
      (Sset save_file._starFlag
        (Ebinop Oshl (Econst_int (Int.repr 1) tint)
          (Etempvar save_file._starIndex tshort) tint))).

Theorem op_save_file_collect_preamble_exec :
  forall (ge : genv) le m bfile bcrs fileNum courseNum starIdx t le' m' out,
    Genv.find_symbol ge save_file._gCurrSaveFileNum = Some bfile ->
    Genv.find_symbol ge save_file._gCurrCourseNum   = Some bcrs ->
    Mem.load Mint16signed m bfile 0 = Some (Vint fileNum) ->
    Mem.load Mint16signed m bcrs  0 = Some (Vint courseNum) ->
    le ! save_file._starIndex = Some (Vint starIdx) ->
    Int.ltu starIdx Int.iwordsize = true ->
    exec_stmt function_entry2 ge empty_env le m s_save_file_collect_preamble t le' m' out ->
    m' = m /\ out = Out_normal /\
    le' ! save_file._fileIndex   = Some (Vint (Int.sub fileNum Int.one)) /\
    le' ! save_file._courseIndex = Some (Vint (Int.sub courseNum Int.one)) /\
    le' ! save_file._starFlag    = Some (Vint (Int.shl Int.one starIdx)).
Proof.
  intros ge le m bfile bcrs fileNum courseNum starIdx t le' m' out
         Hsf Hsc Hlf Hlc Hls Hltu Hx.
  unfold s_save_file_collect_preamble in Hx.
  inv Hx; [ |
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sset _ _)) _ _ _ _ |- _ =>
      pose proof (exec_seq_2sets_normal _ _ _ _ _ _ _ _ _ _ _ _ _ H1); kill_out_ne end ].
  (* _fileIndex = gCurrSaveFileNum - 1 *)
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset save_file._t'10 _) _) _ _ _ _ |- _ =>
    inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ];
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset save_file._t'10 _) _ _ _ _ |- _ => inv Hs end;
    match goal with He : eval_expr _ _ _ _ (Evar save_file._gCurrSaveFileNum _) _ |- _ =>
      inv He; clean_typeof;
      match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end;
      [ match goal with E : empty_env ! _ = Some _ |- _ => unfold empty_env in E; rewrite PTree.gempty in E; discriminate E end | ];
      match goal with E : Genv.find_symbol _ save_file._gCurrSaveFileNum = Some _ |- _ =>
        rewrite Hsf in E; injection E as <- end;
      match goal with Hd : deref_loc tshort _ _ _ _ _ |- _ => inv_deref Hd end;
      match goal with Hm : Mem.loadv _ _ _ = Some _ |- _ =>
        unfold Mem.loadv in Hm; rewrite Ptrofs.unsigned_zero, Hlf in Hm; injection Hm as <- end end;
    match goal with H2 : exec_stmt _ _ _ _ _ (Sset save_file._fileIndex _) _ _ _ _ |- _ => inv H2 end;
    match goal with He : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
      match goal with Ht : eval_expr _ _ _ _ (Etempvar save_file._t'10 _) _ |- _ =>
        inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
        resolve_temp_lookup end;
      match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
        inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
      match goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof sem_binary_operation] in Hs;
        rewrite op_sem_sub_short_int in Hs; injection Hs as <- end end end.
  (* _courseIndex = gCurrCourseNum - 1 *)
  match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset save_file._t'9 _) _) _) _ _ _ _ |- _ =>
    rename H into Hx2 end.
  inv Hx2; [ |
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sset _ _)) _ _ _ _ |- _ =>
      pose proof (exec_seq_2sets_normal _ _ _ _ _ _ _ _ _ _ _ _ _ H1); kill_out_ne end ].
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset save_file._t'9 _) _) _ _ _ _ |- _ =>
    inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ];
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset save_file._t'9 _) _ _ _ _ |- _ => inv Hs end;
    match goal with He : eval_expr _ _ _ _ (Evar save_file._gCurrCourseNum _) _ |- _ =>
      inv He; clean_typeof;
      match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end;
      [ match goal with E : empty_env ! _ = Some _ |- _ => unfold empty_env in E; rewrite PTree.gempty in E; discriminate E end | ];
      match goal with E : Genv.find_symbol _ save_file._gCurrCourseNum = Some _ |- _ =>
        rewrite Hsc in E; injection E as <- end;
      match goal with Hd : deref_loc tshort _ _ _ _ _ |- _ => inv_deref Hd end;
      match goal with Hm : Mem.loadv _ _ _ = Some _ |- _ =>
        unfold Mem.loadv in Hm; rewrite Ptrofs.unsigned_zero, Hlc in Hm; injection Hm as <- end end;
    match goal with H2 : exec_stmt _ _ _ _ _ (Sset save_file._courseIndex _) _ _ _ _ |- _ => inv H2 end;
    match goal with He : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
      match goal with Ht : eval_expr _ _ _ _ (Etempvar save_file._t'9 _) _ |- _ =>
        inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
        resolve_temp_lookup end;
      match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
        inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
      match goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof sem_binary_operation] in Hs;
        rewrite op_sem_sub_short_int in Hs; injection Hs as <- end end end.
  (* _starFlag = 1 << _starIndex *)
  match goal with H : exec_stmt _ _ _ _ _ (Sset save_file._starFlag _) _ _ _ _ |- _ => inv H end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
    match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
      inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar save_file._starIndex _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
      match goal with E : (PTree.set _ _ _) ! save_file._starIndex = Some _ |- _ =>
        repeat (rewrite PTree.gso in E by fast_id_neq); rewrite Hls in E; injection E as <- end end;
    match goal with Hs : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof sem_binary_operation] in Hs;
      rewrite (op_sem_shl_int_short _ _ Hltu) in Hs; injection Hs as <- end end.
  split; [ reflexivity | split; [ reflexivity | split; [ solve_le | split; [ solve_le | solve_le ] ] ] ].
Qed.

(* Helper: exact byte offset for gSaveBuffer.files[fi][0].courseStars[ci] *)
Definition jrb_course_stars_off (fi ci : Z) : Z :=
  fi * SAVEFILE_PAIR_SIZE + SAVEFILE_STARS_OFF + ci.

Definition jrb_savefile_flags_off (fi : Z) : Z :=
  fi * SAVEFILE_PAIR_SIZE + SAVEFILE_FLAGS_OFF.

(* Helper: invert lvalue of gSaveBuffer.files[fi][0] *)
Lemma eval_savefile0_lvalue :
  forall (ge : genv) le m bbuf fi b o bf,
    eval_lvalue ge empty_env le m
      (Ederef
        (Ebinop Oadd
          (Ederef
            (Ebinop Oadd
              (Efield (Evar save_file._gSaveBuffer (Tstruct save_file._SaveBuffer noattr))
                save_file._files (tarray (tarray (Tstruct save_file._SaveFile noattr) 2) 4))
              (Etempvar save_file._fileIndex tint)
              (tptr (tarray (Tstruct save_file._SaveFile noattr) 2)))
            (tarray (Tstruct save_file._SaveFile noattr) 2))
          (Econst_int (Int.repr 0) tint)
          (tptr (Tstruct save_file._SaveFile noattr)))
        (Tstruct save_file._SaveFile noattr)) b o bf ->
    genv_cenv ge = SF_CE ->
    Genv.find_symbol ge save_file._gSaveBuffer = Some bbuf ->
    le ! save_file._fileIndex = Some (Vint (Int.repr fi)) ->
    0 <= fi < 4 ->
    b = bbuf /\ Ptrofs.unsigned o = fi * SAVEFILE_PAIR_SIZE /\ bf = Full.
Proof.
  intros ge le m bbuf fi b o bf Hl Hce Hsb Hfi Hrng.
  assert (Hpm : Ptrofs.max_unsigned >= 65535)
    by (unfold Ptrofs.max_unsigned, Ptrofs.modulus, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize;
        rewrite op_ptr64_false; simpl; lia).
  destruct sf_savebuffer_co as (coBuf & HcoBuf & HfoFiles).
  destruct sf_savefile_co as (coFile & HcoFile & HszFile & _).
  inv Hl.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Econst_int (Int.repr 0) _) _) _ |- _ =>
    inv He; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ] end.
  match goal with He : eval_expr _ _ _ _ (Ederef _ (tarray _ 2)) _ |- _ => inv He; clean_typeof end.
  match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ (tarray _ 2)) _ _ _ |- _ => inv Hl1 end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ (Etempvar save_file._fileIndex _) _) _ |- _ =>
    inv He; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ] end.
  match goal with He : eval_expr _ _ _ _ (Efield _ save_file._files _) _ |- _ => inv He; clean_typeof end.
  match goal with Hl2 : eval_lvalue _ _ _ _ (Efield _ save_file._files _) _ _ _ |- _ => inv Hl2 end; clean_typeof.
  match goal with He : eval_expr _ _ _ _ (Evar save_file._gSaveBuffer _) _ |- _ =>
    inv He; clean_typeof;
    match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end;
    [ match goal with E : empty_env ! _ = Some _ |- _ => unfold empty_env in E; rewrite PTree.gempty in E; discriminate E end | ];
    match goal with E : Genv.find_symbol _ save_file._gSaveBuffer = Some _ |- _ =>
      rewrite Hsb in E; injection E as <- end;
    match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv_deref Hd end end.
  match goal with E : (genv_cenv ge) ! save_file._SaveBuffer = Some _ |- _ =>
    rewrite Hce, HcoBuf in E; injection E as <- end.
  match goal with E : field_offset _ save_file._files _ = OK _ |- _ =>
    rewrite Hce, HfoFiles in E; injection E as <- <- end.
  match goal with Hd : deref_loc (tarray _ 4) _ _ _ _ _ |- _ => inv_deref Hd end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar save_file._fileIndex _) _ |- _ =>
    inv Ht; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ];
    match goal with E : le ! save_file._fileIndex = Some _ |- _ => rewrite Hfi in E; injection E as <- end end.
  match goal with Hs : sem_binary_operation _ Oadd _ (typeof (Efield _ save_file._files _)) _ _ _ = Some _ |- _ => rename Hs into Hs1 end.
  cbn [typeof sem_binary_operation] in Hs1.
  rewrite op_sem_add_array_int in Hs1.
  rewrite Hce in Hs1. simpl sizeof in Hs1. rewrite HcoFile, HszFile in Hs1.
  injection Hs1 as <- <-.
  match goal with Hd : deref_loc (tarray _ 2) _ _ _ _ _ |- _ => inv_deref Hd end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
    inv Hc; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ] end.
  match goal with Hs : sem_binary_operation _ Oadd _ (typeof (Ederef _ (tarray _ 2))) _ _ _ = Some _ |- _ => rename Hs into Hs2 end.
  cbn [typeof sem_binary_operation] in Hs2.
  rewrite op_sem_add_array_int in Hs2.
  rewrite Hce in Hs2. simpl sizeof in Hs2. rewrite HcoFile, HszFile in Hs2.
  injection Hs2 as <- <-.
  rewrite !Ptrofs.add_zero_l, !Ptrofs.add_zero.
  rewrite !op_ptrofs_of_ints_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  split; [ reflexivity | split; [ | reflexivity ] ].
  unfold Ptrofs.add, Ptrofs.mul, SAVEFILE_SIZE, SAVEFILE_PAIR_SIZE in *.
  cbn [Z.max].
  rewrite (Ptrofs.unsigned_repr 112) by lia.
  rewrite (Ptrofs.unsigned_repr fi) by lia.
  rewrite Ptrofs.unsigned_repr by lia.
  lia.
Qed.

(** **OPERATIONAL THEOREM 3b (`op_save_file_set_star_flags_jrb_star3`)**:
    Complete operational `ClightBigstep.eval_funcall` proof of
    `save_file.f_save_file_set_star_flags(fileIndex, COURSE_JRB_IDX, starFlags)`:
    proves that for `0 <= fi < 4` and `courseIndex = COURSE_JRB_IDX (2)`:
    1. Loading `gSaveBuffer.files[fi][0].courseStars[2]` (`Mint8unsigned`) in
       the post-call memory `m'` operationally yields
       `Some (Vint (Int.zero_ext 8 (Int.or old_byte starFlags)))`.
    2. Therefore, if JRB Star 3's bit (`4 = 1 << 2`) was clear in `old_byte`
       (`Int.and old_byte (Int.repr 4) = Int.zero`) and is set in the post-call
       byte, then operationally `Int.and starFlags (Int.repr 4) <> Int.zero`! *)
Theorem op_save_file_set_star_flags_jrb_star3 :
  forall (ge : genv) m bbuf bmod fi old_byte starFlags t m' vres,
    genv_cenv ge = SF_CE ->
    Genv.find_symbol ge save_file._gSaveBuffer = Some bbuf ->
    Genv.find_symbol ge save_file._gSaveFileModified = Some bmod ->
    bbuf <> bmod ->
    0 <= fi < 4 ->
    Mem.load Mint8unsigned m bbuf (jrb_course_stars_off fi COURSE_JRB_IDX) = Some (Vint old_byte) ->
    eval_funcall function_entry2 ge m
      (Internal save_file.f_save_file_set_star_flags)
      [Vint (Int.repr fi); Vint (Int.repr COURSE_JRB_IDX); Vint starFlags] t m' vres ->
    Mem.load Mint8unsigned m' bbuf (jrb_course_stars_off fi COURSE_JRB_IDX) =
      Some (Vint (Int.zero_ext 8 (Int.or old_byte starFlags))) /\
    (Int.and old_byte (Int.repr JRB_STAR3_FLAG) = Int.zero ->
     jrb_star3_bit_set (Int.zero_ext 8 (Int.or old_byte starFlags)) ->
     Int.and starFlags (Int.repr JRB_STAR3_FLAG) <> Int.zero).
Proof.
  intros ge m bbuf bmod fi old_byte starFlags t m' vres
         Hce Hsb Hsm Hne Hfi Hld0 Hevf.
  assert (Hpm : Ptrofs.max_unsigned >= 65535)
    by (unfold Ptrofs.max_unsigned, Ptrofs.modulus, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize;
        rewrite op_ptr64_false; simpl; lia).
  destruct sf_savefile_co as (coFile & HcoFile & HszFile & HfoFlags & HfoStars).
  (* 1. Invert eval_funcall & function_entry2 *)
  inv Hevf.
  match goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end.
  match goal with H : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [save_file.f_save_file_set_star_flags fn_vars] in H; inv H end.
  match goal with H : bind_parameter_temps _ _ (create_undef_temps ?ts) = Some _ |- _ =>
    remember (create_undef_temps ts) as le_u;
    cbn [save_file.f_save_file_set_star_flags fn_params bind_parameter_temps] in H;
    injection H as <- end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ =>
    rewrite (eq_refl : blocks_of_env ge empty_env = nil) in Hf;
    cbn [Mem.free_list] in Hf; injection Hf as <- end.
  match goal with H : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn [save_file.f_save_file_set_star_flags fn_body] in H; rename H into Hb end.
  (* 2. Outer Ssequence: if (courseIndex == 0 - 1) { ... } else { courseStars[2] |= starFlags } *)
  inv Hb; [ |
    (* Early exit inside if -> impossible, only Sset and Sassign inside *)
    exfalso;
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end;
    match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bv then _ else _) _ _ _ _ |- _ =>
      destruct bv;
      (inv Hbr; [ match goal with Hs : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne
                | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ])
    end ].
  (* Invert Sifthenelse (courseIndex == 0 - 1): 2 == -1 is false! *)
  match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hif end.
  match goal with Hc : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ =>
    inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar save_file._courseIndex _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
    resolve_temp_lookup end.
  match goal with Hr : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
    inv Hr; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
    match goal with H0 : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
      inv H0; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
    match goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
      inv H1; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
    match goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof sem_binary_operation] in Hs;
      rewrite op_sem_sub_int in Hs; injection Hs as <- end end.
  match goal with Hs : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation] in Hs;
    rewrite op_sem_eq_int in Hs;
    assert (Hne2m1 : Int.eq (Int.repr COURSE_JRB_IDX) (Int.sub (Int.repr 0) (Int.repr 1)) = false) by (vm_compute; reflexivity);
    rewrite Hne2m1 in Hs; injection Hs as <- end.
  match goal with Hbv : bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hbv; apply (op_bool_val_of_bool false) in Hbv; subst end.
  (* Execute ELSE branch: _t'2 = courseStars[2]; courseStars[2] = _t'2 | starFlags *)
  match goal with Helse : exec_stmt _ _ _ _ _ (Ssequence (Sset save_file._t'2 _) (Sassign _ _)) _ _ _ _ |- _ =>
    rename Helse into Hel end.
  inv Hel; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset save_file._t'2 _) _ _ _ _ |- _ => inv Hs end.
  (* Load courseStars[2] *)
  match goal with He : eval_expr _ _ _ _ (Ederef _ tuchar) _ |- _ => inv He; clean_typeof end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ tuchar) _ _ _ |- _ => inv Hl end.
  match goal with Ha : eval_expr _ _ _ _ (Ebinop Oadd _ _ (tptr tuchar)) _ |- _ =>
    inv Ha; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ] end.
  match goal with Hf : eval_expr _ _ _ _ (Efield _ save_file._courseStars _) _ |- _ => inv Hf; clean_typeof end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ save_file._courseStars _) _ _ _ |- _ => inv Hl end; clean_typeof.
  match goal with He0 : eval_expr _ _ _ _ (Ederef _ (Tstruct save_file._SaveFile noattr)) _ |- _ =>
    inv He0; clean_typeof;
    match goal with Hl0 : eval_lvalue _ _ _ _ (Ederef _ (Tstruct save_file._SaveFile noattr)) _ _ _ |- _ =>
      destruct (eval_savefile0_lvalue ge _ _ _ fi _ _ _ Hl0 Hce Hsb ltac:(solve_le) Hfi) as (-> & Ho0 & ->);
      clear Hl0 end;
    match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv_deref Hd end end.
  match goal with E : (genv_cenv ge) ! save_file._SaveFile = Some _ |- _ =>
    rewrite Hce, HcoFile in E; injection E as <-; clear E end.
  match goal with E : field_offset _ save_file._courseStars _ = OK _ |- _ =>
    rewrite Hce, HfoStars in E; injection E as <- <-; clear E end.
  match goal with Hd : deref_loc (tarray _ _) _ _ _ _ _ |- _ => inv_deref Hd end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar save_file._courseIndex _) _ |- _ =>
    inv Ht; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ];
    resolve_temp_lookup end.
  match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation] in Hs;
    rewrite op_sem_add_array_int in Hs; cbn [sizeof] in Hs; injection Hs as <- <-; clear Hs end.
  match goal with Hd : deref_loc tuchar _ _ _ _ _ |- _ => inv_deref Hd end.
  match goal with Hm : Mem.loadv _ _ _ = Some _ |- _ =>
    unfold Mem.loadv in Hm;
    rewrite op_ptrofs_of_ints_repr in Hm by (unfold COURSE_JRB_IDX; change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia);
    assert (Hmul1 : Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.repr COURSE_JRB_IDX) = Ptrofs.repr COURSE_JRB_IDX)
      by (unfold Ptrofs.mul, COURSE_JRB_IDX; rewrite (Ptrofs.unsigned_repr 1), (Ptrofs.unsigned_repr 2) by lia; reflexivity);
    rewrite Hmul1, Ptrofs.add_assoc in Hm; clear Hmul1;
    match goal with H : Mem.load _ _ _ (Ptrofs.unsigned (Ptrofs.add ?o0 (Ptrofs.add (Ptrofs.repr SAVEFILE_STARS_OFF) (Ptrofs.repr COURSE_JRB_IDX)))) = _ |- _ =>
      assert (Ho_cs : Ptrofs.unsigned (Ptrofs.add o0 (Ptrofs.add (Ptrofs.repr SAVEFILE_STARS_OFF) (Ptrofs.repr COURSE_JRB_IDX))) =
                      jrb_course_stars_off fi COURSE_JRB_IDX)
        by (unfold Ptrofs.add, jrb_course_stars_off, SAVEFILE_STARS_OFF, SAVEFILE_PAIR_SIZE, COURSE_JRB_IDX in *;
            rewrite (Ptrofs.unsigned_repr 12) by lia;
            rewrite (Ptrofs.unsigned_repr 2) by lia;
            rewrite (Ptrofs.unsigned_repr (12 + 2)) by lia;
            rewrite Ho0; rewrite Ptrofs.unsigned_repr by lia; lia);
      rewrite Ho_cs in H end;
    rewrite Hld0 in Hm; injection Hm as <- end.
  (* Store _t'2 | starFlags to courseStars[2] *)
  match goal with Hass : exec_stmt _ _ _ _ _ (Sassign (Ederef _ tuchar) _) _ _ _ _ |- _ => inv Hass end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ tuchar) _ _ _ |- _ => inv Hl end.
  match goal with Ha : eval_expr _ _ _ _ (Ebinop Oadd _ _ (tptr tuchar)) _ |- _ =>
    inv Ha; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ] end.
  match goal with Hf : eval_expr _ _ _ _ (Efield _ save_file._courseStars _) _ |- _ => inv Hf; clean_typeof end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ save_file._courseStars _) _ _ _ |- _ => inv Hl end; clean_typeof.
  match goal with He0 : eval_expr _ _ _ _ (Ederef _ (Tstruct save_file._SaveFile noattr)) _ |- _ =>
    inv He0; clean_typeof end.
  match goal with Hl0 : eval_lvalue _ _ _ _ (Ederef _ (Tstruct save_file._SaveFile noattr)) _ _ _ |- _ =>
    destruct (eval_savefile0_lvalue ge _ _ _ fi _ _ _ Hl0 Hce Hsb ltac:(solve_le) Hfi) as (-> & Ho1 & ->);
    clear Hl0 end.
  match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv_deref Hd end.
  match goal with E : (genv_cenv ge) ! save_file._SaveFile = Some _ |- _ =>
    rewrite Hce, HcoFile in E; injection E as <-; clear E end.
  match goal with E : field_offset _ save_file._courseStars _ = OK _ |- _ =>
    rewrite Hce, HfoStars in E; injection E as <- <-; clear E end.
  match goal with Hd : deref_loc (tarray _ _) _ _ _ _ _ |- _ => inv_deref Hd end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar save_file._courseIndex _) _ |- _ =>
    inv Ht; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ];
    resolve_temp_lookup end.
  match goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation] in Hs;
    rewrite op_sem_add_array_int in Hs; cbn [sizeof] in Hs; injection Hs as <- <-; clear Hs end.
  (* RHS: _t'2 | starFlags *)
  match goal with Hr : eval_expr _ _ _ _ (Ebinop Oor _ _ _) _ |- _ =>
    inv Hr; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ] end.
  match goal with H1 : eval_expr _ _ _ _ (Etempvar save_file._t'2 _) _ |- _ =>
    inv H1; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ];
    resolve_temp_lookup end.
  match goal with H2 : eval_expr _ _ _ _ (Etempvar save_file._starFlags _) _ |- _ =>
    inv H2; [ | match goal with Hll : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hll end ];
    resolve_temp_lookup end.
  match goal with Hs : sem_binary_operation _ Oor _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation] in Hs;
    rewrite op_sem_or_uchar_uint in Hs; injection Hs as <- end.
  match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_cast classify_cast] in Hc; injection Hc as <- end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Ha; clean_typeof;
    repeat match goal with
    | E : access_mode _ = _ |- _ => cbn [typeof access_mode] in E; first [ discriminate E | injection E as <- | clear E ]
    | E : Full = Bits _ _ _ |- _ => discriminate E
    | E : Bits _ _ _ = Full |- _ => discriminate E
    end end.
  match goal with Hm : Mem.storev _ _ _ _ = Some _ |- _ =>
    unfold Mem.storev in Hm;
    rewrite op_ptrofs_of_ints_repr in Hm by (unfold COURSE_JRB_IDX; change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia);
    assert (Hmul1 : Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.repr COURSE_JRB_IDX) = Ptrofs.repr COURSE_JRB_IDX)
      by (unfold Ptrofs.mul, COURSE_JRB_IDX; rewrite (Ptrofs.unsigned_repr 1), (Ptrofs.unsigned_repr 2) by lia; reflexivity);
    rewrite Hmul1, Ptrofs.add_assoc in Hm; clear Hmul1;
    match goal with H : Mem.store _ _ _ (Ptrofs.unsigned (Ptrofs.add ?o1 (Ptrofs.add (Ptrofs.repr SAVEFILE_STARS_OFF) (Ptrofs.repr COURSE_JRB_IDX)))) _ = _ |- _ =>
      assert (Ho_cs1 : Ptrofs.unsigned (Ptrofs.add o1 (Ptrofs.add (Ptrofs.repr SAVEFILE_STARS_OFF) (Ptrofs.repr COURSE_JRB_IDX))) =
                       jrb_course_stars_off fi COURSE_JRB_IDX)
        by (unfold Ptrofs.add, jrb_course_stars_off, SAVEFILE_STARS_OFF, SAVEFILE_PAIR_SIZE, COURSE_JRB_IDX in *;
            rewrite (Ptrofs.unsigned_repr 12) by lia;
            rewrite (Ptrofs.unsigned_repr 2) by lia;
            rewrite (Ptrofs.unsigned_repr (12 + 2)) by lia;
            rewrite Ho1; rewrite Ptrofs.unsigned_repr by lia; lia);
      rewrite Ho_cs1 in H end end.
  (* Now step the remaining two statements:
     (a) gSaveBuffer.files[fi][0].flags |= 1  (offset fi*112 + 8, disjoint from fi*112 + 14!)
     (b) gSaveFileModified = 1                (block bmod <> bbuf!) *)
  match goal with Hst1 : Mem.store Mint8unsigned _ ?bb (jrb_course_stars_off fi COURSE_JRB_IDX) _ = Some ?m1 |- _ =>
    assert (Hld1 : Mem.load Mint8unsigned m1 bb (jrb_course_stars_off fi COURSE_JRB_IDX) =
                   Some (Vint (Int.zero_ext 8 (Int.or old_byte starFlags))))
      by (rewrite (Mem.load_store_same _ _ _ _ _ _ Hst1); cbn;
          rewrite Int.zero_ext_idem by lia; reflexivity) end.
  match goal with Hrest : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset save_file._t'1 _) (Sassign _ _)) (Sassign _ _)) _ _ _ _ |- _ =>
    rename Hrest into Hr2 end.
  inv Hr2; [ |
    exfalso;
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sassign _ _)) _ _ _ _ |- _ =>
      inv H1; [ match goal with Hs : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne
              | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ] end ].
  (* (a) flags |= 1 *)
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset save_file._t'1 _) (Sassign _ _)) _ _ _ _ |- _ =>
    inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; kill_out_ne ];
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset save_file._t'1 _) _ _ _ _ |- _ => inv Hs end;
    match goal with Hass : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Hass end end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ save_file._flags _) _ _ _ |- _ => inv Hl end; clean_typeof.
  match goal with He0 : eval_expr _ _ _ _ (Ederef _ (Tstruct save_file._SaveFile noattr)) _ |- _ =>
    inv He0; clean_typeof;
    match goal with Hl0 : eval_lvalue _ _ _ _ (Ederef _ (Tstruct save_file._SaveFile noattr)) _ _ _ |- _ =>
      destruct (eval_savefile0_lvalue ge _ _ _ fi _ _ _ Hl0 Hce Hsb ltac:(solve_le) Hfi) as (-> & Ho2 & ->);
      clear Hl0 end;
    match goal with Hd : deref_loc (Tstruct _ _) _ _ _ _ _ |- _ => inv_deref Hd end end.
  match goal with E : (genv_cenv ge) ! save_file._SaveFile = Some _ |- _ =>
    rewrite Hce, HcoFile in E; injection E as <-; clear E end.
  match goal with E : field_offset _ save_file._flags _ = OK _ |- _ =>
    rewrite Hce, HfoFlags in E; injection E as <- <-; clear E end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Ha; clean_typeof;
    repeat match goal with
    | E : access_mode _ = _ |- _ => cbn [typeof access_mode] in E; first [ discriminate E | injection E as <- | clear E ]
    | E : Full = Bits _ _ _ |- _ => discriminate E
    | E : Bits _ _ _ = Full |- _ => discriminate E
    end end.
  match goal with Hm : Mem.storev Mint32 _ (Vptr ?bb (Ptrofs.add ?o2 (Ptrofs.repr SAVEFILE_FLAGS_OFF))) _ = Some ?m2 |- _ =>
    unfold Mem.storev in Hm;
    assert (Ho_fl : Ptrofs.unsigned (Ptrofs.add o2 (Ptrofs.repr SAVEFILE_FLAGS_OFF)) =
                    jrb_savefile_flags_off fi)
      by (unfold Ptrofs.add, jrb_savefile_flags_off, SAVEFILE_FLAGS_OFF, SAVEFILE_PAIR_SIZE in *;
          rewrite (Ptrofs.unsigned_repr 8) by lia; rewrite Ho2;
          rewrite Ptrofs.unsigned_repr by lia; lia);
    rewrite Ho_fl in Hm;
    assert (Hld2 : Mem.load Mint8unsigned m2 bb (jrb_course_stars_off fi COURSE_JRB_IDX) =
                   Some (Vint (Int.zero_ext 8 (Int.or old_byte starFlags))))
      by (rewrite <- Hld1; eapply Mem.load_store_other; [ exact Hm | right; right ];
          unfold jrb_savefile_flags_off, jrb_course_stars_off, SAVEFILE_FLAGS_OFF, SAVEFILE_STARS_OFF, COURSE_JRB_IDX;
          cbn [size_chunk]; lia) end.
  (* (b) gSaveFileModified = 1 (writes to block bmod <> bbuf!) *)
  match goal with H2 : exec_stmt _ _ _ _ _ (Sassign (Evar save_file._gSaveFileModified _) _) _ _ _ _ |- _ => inv H2 end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar save_file._gSaveFileModified _) _ _ _ |- _ =>
    inv Hl;
    [ match goal with E : empty_env ! _ = Some _ |- _ => unfold empty_env in E; rewrite PTree.gempty in E; discriminate E end | ];
    match goal with E : Genv.find_symbol _ save_file._gSaveFileModified = Some _ |- _ =>
      rewrite Hsm in E; injection E as <-; clear E end end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Ha; clean_typeof;
    repeat match goal with
    | E : access_mode _ = _ |- _ => cbn [typeof access_mode] in E; first [ discriminate E | injection E as <- | clear E ]
    | E : Full = Bits _ _ _ |- _ => discriminate E
    | E : Bits _ _ _ = Full |- _ => discriminate E
    end end.
  match goal with
  | Hsb0 : Genv.find_symbol _ save_file._gSaveBuffer = Some ?bb,
    Hm   : Mem.storev _ _ (Vptr ?bm _) _ = Some ?m_fin |- _ =>
      unfold Mem.storev in Hm;
      assert (Hld3 : Mem.load Mint8unsigned m_fin bb (jrb_course_stars_off fi COURSE_JRB_IDX) =
                     Some (Vint (Int.zero_ext 8 (Int.or old_byte starFlags))))
        by (rewrite <- Hld2; eapply Mem.load_store_other; [ exact Hm | left; exact Hne ]) end.
  split; [ exact Hld3 | ].
  (* Bitwise payoff: if old_byte & 4 = 0 and zero_ext 8 (old_byte | sf) & 4 <> 0, then sf & 4 <> 0 *)
  intros Hold Hset Hsf0.
  apply Hset.
  apply Int.same_bits_eq; intros i Hi.
  rewrite Int.bits_and by exact Hi.
  rewrite Int.bits_zero.
  destruct (Z.eq_dec i 2) as [-> | Hne2].
  - rewrite Int.bits_zero_ext by lia.
    destruct (zlt 2 8); [ | lia ].
    rewrite Int.bits_or by lia.
    assert (Hb1 : Int.testbit old_byte 2 = false).
    { pose proof (f_equal (fun x => Int.testbit x 2) Hold) as Htb1. cbv beta in Htb1.
      rewrite Int.bits_and, Int.bits_zero in Htb1 by lia.
      change (Int.testbit (Int.repr JRB_STAR3_FLAG) 2) with true in Htb1.
      rewrite andb_true_r in Htb1. exact Htb1. }
    assert (Hb2 : Int.testbit starFlags 2 = false).
    { pose proof (f_equal (fun x => Int.testbit x 2) Hsf0) as Htb2. cbv beta in Htb2.
      rewrite Int.bits_and, Int.bits_zero in Htb2 by lia.
      change (Int.testbit (Int.repr JRB_STAR3_FLAG) 2) with true in Htb2.
      rewrite andb_true_r in Htb2. exact Htb2. }
    rewrite Hb1, Hb2. reflexivity.
  - assert (Hbit4 : Int.testbit (Int.repr JRB_STAR3_FLAG) i = false).
    { unfold JRB_STAR3_FLAG. rewrite Int.testbit_repr by exact Hi.
      destruct (Z.eq_dec i 0) as [-> | ?]; [ reflexivity | ].
      destruct (Z.eq_dec i 1) as [-> | ?]; [ reflexivity | ].
      destruct (Z.lt_ge_cases i 3) as [Hlt | Hge]; [ lia | ].
      apply Z.bits_above_log2; [ lia | ].
      change (Z.log2 4) with 2. lia. }
    rewrite Hbit4, andb_false_r. reflexivity.
Qed.

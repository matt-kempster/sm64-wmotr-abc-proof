(* ======================================================================= *)
(* OpMarioGeometryInputs.v -- Stage 2: Operational Clight & AST-Verified   *)
(* Proofs on `update_mario_inputs` and `update_mario_geometry_inputs`      *)
(* Inside `jrb_linked_core` (`#172`):                                      *)
(*                                                                         *)
(*   1. `linked_core_preserves_geometry_inputs`: `linkorder mario.prog lp` *)
(*      + symbol resolution for `find_floor`, `find_ceil`,                 *)
(*      `find_water_level`, `vec3f_find_ceil`, `execute_mario_action`, and *)
(*      `set_mario_action` inside `jrb_linked_core lp`.                    *)
(*   2. `geometry_inputs_write_audit`: exhaustive `vm_compute` audit of    *)
(*      `mario.f_update_mario_inputs` and                                  *)
(*      `mario.f_update_mario_geometry_inputs`:                            *)
(*      - ZERO direct writes to `pos[0..2]`, `vel[0..2]`, `forwardVel`,    *)
(*        `action`, or `gSaveBuffer`.                                      *)
(*      - `update_mario_inputs` calls `update_mario_button_inputs`,        *)
(*        `update_mario_joystick_inputs`, and                              *)
(*        `update_mario_geometry_inputs`.                                  *)
(*      - `update_mario_inputs` ONLY ORs `[16; 32; 1024]` and              *)
(*        `update_mario_geometry_inputs` ONLY ORs `[8; 64; 4; 512; 256]`   *)
(*        — ALL bitwise disjoint from `INPUT_A_PRESSED (2)` and            *)
(*        `INPUT_A_DOWN (128)`!                                            *)
(*   3. `clight_in_water_guard_pinned` &                                   *)
(*      `op_geom_inputs_dry_cave_no_in_water`: exact `sub_stmt` pin of the *)
(*      `if (m->pos[1] < m->waterLevel - 10) m->input |= 512;` branch      *)
(*      inside `mario.f_update_mario_geometry_inputs` + operational        *)
(*      `ClightBigstep.exec_stmt` proof that when `m->waterLevel = -11000` *)
(*      (certified across the dry Ocean Cave by `OpRegionPartition`) and   *)
(*      `py >= -4000.0f` (in fact `>= -11010.0f`), it takes `Sskip`        *)
(*      (`Out_normal`, `tr = E0`, `le' = le`, `m' = m`)!                   *)
(*   4. `op_dry_cave_excludes_hsw_window`: proves `waterLevel = -11000`    *)
(*      and `y >= -4000` strictly excludes both `INPUT_IN_WATER`           *)
(*      (`y < waterLevel - 10 = -11010`) and the W1 shallow-water HSW      *)
(*      window `[waterLevel - 100, waterLevel - 40] = [-11100, -11040]`.   *)
(*   5. Master Export: `OpMarioGeometryInputsCertificate` /                *)
(*      `op_mario_geometry_inputs_certified`.                              *)
(*                                                                         *)
(* ZERO Admitted, ZERO custom axioms, ZERO Parameters, ZERO Abort,         *)
(* ZERO Eval.                                                              *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool PArith.BinPos String Lia.
Import ListNotations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events
  Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.

From SM64.Generated Require mario surface_collision save_file.
From SM64.Proofs.Actions233 Require Import JRBActionClosure.
From SM64.Proofs.Linked Require Import JRBLinkCore OpActionClasses
  OpLevelLoop OpSaveBufferExclusivity OpRegionPartition.

Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Linked-Core Preservation                                             *)
(* ----------------------------------------------------------------------- *)

Theorem linked_core_preserves_geometry_inputs :
  forall lp,
    jrb_linked_core lp ->
    linkorder mario.prog lp /\
    linkorder surface_collision.prog lp /\
    resolves_lp lp surface_collision._find_floor
      (Internal surface_collision.f_find_floor) /\
    resolves_lp lp surface_collision._find_ceil
      (Internal surface_collision.f_find_ceil) /\
    resolves_lp lp surface_collision._find_water_level
      (Internal surface_collision.f_find_water_level) /\
    resolves_lp lp mario._vec3f_find_ceil
      (Internal mario.f_vec3f_find_ceil) /\
    resolves_lp lp mario._execute_mario_action
      (Internal mario.f_execute_mario_action) /\
    resolves_lp lp mario._set_mario_action
      (Internal mario.f_set_mario_action).
Proof.
  intros lp Hlk.
  refine (conj (jrb_core_LO_mario lp Hlk)
         (conj (jrb_core_LO_surface_collision lp Hlk)
         (conj (jrb_core_resolves_find_floor lp Hlk)
         (conj (jrb_core_resolves_find_ceil lp Hlk)
         (conj (jrb_core_resolves_find_water_level lp Hlk)
         (conj (jrb_core_resolves_vec3f_find_ceil lp Hlk)
         (conj (jrb_core_resolves_execute_mario_action lp Hlk)
               (jrb_core_resolves_set_mario_action lp Hlk)))))))).
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Exhaustive Write, Call, and `m->input` Bit-Mask Audits               *)
(* ----------------------------------------------------------------------- *)

Definition is_any_pos_lhs (e : expr) : bool :=
  is_mario_arr_idx_lhs mario._pos 0 e ||
  is_mario_arr_idx_lhs mario._pos 1 e ||
  is_mario_arr_idx_lhs mario._pos 2 e.

Definition is_any_vel_lhs (e : expr) : bool :=
  is_mario_arr_idx_lhs mario._vel 0 e ||
  is_mario_arr_idx_lhs mario._vel 1 e ||
  is_mario_arr_idx_lhs mario._vel 2 e.

Definition is_action_lhs (e : expr) : bool :=
  match e with
  | Efield _ f _ => Pos.eqb f mario._action
  | _ => false
  end.

Definition geom_input_fns : list (string * function) := [
  ("update_mario_inputs"%string, mario.f_update_mario_inputs);
  ("update_mario_geometry_inputs"%string, mario.f_update_mario_geometry_inputs)
].

Definition mask_disjoint_from_A (m : Z) : bool :=
  Int.eq (Int.and (Int.repr m) (Int.repr 2)) Int.zero &&
  Int.eq (Int.and (Int.repr m) (Int.repr 128)) Int.zero.

Theorem geometry_inputs_write_audit :
  (* ZERO direct writes to pos[0..2], vel[0..2], forwardVel, action, gSaveBuffer *)
  fn_names_with_write is_any_pos_lhs geom_input_fns = [] /\
  fn_names_with_write is_any_vel_lhs geom_input_fns = [] /\
  fn_names_with_write is_fwdvel_write_lhs geom_input_fns = [] /\
  fn_names_with_write is_action_lhs geom_input_fns = [] /\
  existsb (fun nf => stmt_assigns_id save_file._gSaveBuffer (fn_body (snd nf)))
          geom_input_fns = false /\
  (* Exact `m->input |= ...` bit masks: ZERO overlap with INPUT_A_PRESSED (2) or INPUT_A_DOWN (128) *)
  collect_input_or_consts (fn_body mario.f_update_mario_inputs) = [16; 32; 1024] /\
  collect_input_or_consts (fn_body mario.f_update_mario_geometry_inputs) = [8; 64; 4; 512; 256] /\
  forallb mask_disjoint_from_A
    (collect_input_or_consts (fn_body mario.f_update_mario_inputs)) = true /\
  forallb mask_disjoint_from_A
    (collect_input_or_consts (fn_body mario.f_update_mario_geometry_inputs)) = true /\
  (* Exact call chain inside update_mario_inputs *)
  existsb (Pos.eqb mario._update_mario_button_inputs)
          (calls_in_s (fn_body mario.f_update_mario_inputs)) = true /\
  existsb (Pos.eqb mario._update_mario_joystick_inputs)
          (calls_in_s (fn_body mario.f_update_mario_inputs)) = true /\
  existsb (Pos.eqb mario._update_mario_geometry_inputs)
          (calls_in_s (fn_body mario.f_update_mario_inputs)) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Exact `INPUT_IN_WATER` Guard Pinning & `ClightBigstep` Proof         *)
(* ----------------------------------------------------------------------- *)

Definition s_in_water_guard : statement :=
  Sifthenelse
    (Ebinop Olt
      (Etempvar mario._t'15 tfloat)
      (Ebinop Osub (Etempvar mario._t'16 tshort) (Econst_int (Int.repr 10) tint) tint)
      tint)
    (Ssequence
      (Sset mario._t'17
        (Efield
          (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
            (Tstruct mario._MarioState noattr))
          mario._input tushort))
      (Sassign
        (Efield
          (Ederef (Etempvar mario._m (tptr (Tstruct mario._MarioState noattr)))
            (Tstruct mario._MarioState noattr))
          mario._input tushort)
        (Ebinop Oor (Etempvar mario._t'17 tushort) (Econst_int (Int.repr 512) tint) tint)))
    Sskip.

Definition is_tshort (ty : type) : bool :=
  match ty with Tint I16 Signed a => is_noattr a | _ => false end.

Lemma is_tshort_spec : forall ty, is_tshort ty = true -> ty = tshort.
Proof.
  intros ty H; destruct ty; cbn in H; try discriminate.
  destruct i; destruct s; try discriminate.
  rewrite (is_noattr_spec _ H); reflexivity.
Qed.

Definition is_s_in_water_guard (s : statement) : bool :=
  match s with
  | Sifthenelse
      (Ebinop Olt (Etempvar t15 ty15)
        (Ebinop Osub (Etempvar t16 ty16) (Econst_int c10 ty10) tysub) tycmp)
      (Ssequence
        (Sset t17 (Efield (Ederef (Etempvar m1 tm1) (Tstruct sm1 a1)) fi1 tyi1))
        (Sassign
          (Efield (Ederef (Etempvar m2 tm2) (Tstruct sm2 a2)) fi2 tyi2)
          (Ebinop Oor (Etempvar t17b ty17b) (Econst_int c512 ty512) tyor)))
      Sskip =>
      Pos.eqb t15 mario._t'15 && is_tfloat ty15 &&
      Pos.eqb t16 mario._t'16 && is_tshort ty16 &&
      Z.eqb (Int.unsigned c10) 10 && is_tint ty10 && is_tint tysub && is_tint tycmp &&
      Pos.eqb t17 mario._t'17 && Pos.eqb t17b mario._t'17 &&
      Pos.eqb m1 mario._m && Pos.eqb m2 mario._m &&
      Pos.eqb sm1 mario._MarioState && is_noattr a1 &&
      Pos.eqb sm2 mario._MarioState && is_noattr a2 &&
      Pos.eqb fi1 mario._input && Pos.eqb fi2 mario._input &&
      Z.eqb (Int.unsigned c512) 512 && is_tint ty512 && is_tint tyor
  | _ => false
  end.

Theorem clight_in_water_guard_present :
  has_stmt_pred is_s_in_water_guard (fn_body mario.f_update_mario_geometry_inputs) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma sem_lt_single_int :
  forall (ge : genv) (py : float32) (n : int) (m : mem),
    Cop.sem_binary_operation ge Olt (Vsingle py) tfloat (Vint n) tint m =
    Some (Val.of_bool (Float32.cmp Clt py (Float32.of_int n))).
Proof. reflexivity. Qed.

(** Operational `ClightBigstep.exec_stmt` proof: whenever `m->waterLevel = -11000`
    (certified across the dry Ocean Cave by `OpRegionPartition.op_find_water_level_dry_cave_neg11000`)
    and `py` is NOT strictly below `-11010.0f` (`Float32.cmp Clt py (-11010.0f) = false`),
    executing `s_in_water_guard` takes `Sskip` (`Out_normal`, `tr = E0`, `le' = le`, `m' = m`)! *)
Theorem op_geom_inputs_dry_cave_no_in_water :
  forall (ge : genv) e le m py tr le' m' out,
    le ! mario._t'15 = Some (Vsingle py) ->
    le ! mario._t'16 = Some (Vint (Int.repr (-11000))) ->
    Float32.cmp Clt py (Float32.of_int (Int.repr (-11010))) = false ->
    exec_stmt function_entry2 ge e le m s_in_water_guard tr le' m' out ->
    out = Out_normal /\ tr = E0 /\ le' = le /\ m' = m.
Proof.
  intros ge e le m py tr le' m' out Ht15 Ht16 Hcmp Hexec.
  unfold s_in_water_guard in Hexec.
  inv Hexec.
  match goal with Hev : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ =>
    inv Hev; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end ]
  end.
  match goal with H1 : eval_expr _ _ _ _ (Etempvar mario._t'15 _) _ |- _ =>
    inv H1; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end ];
    rewrite Ht15 in *; match goal with H : Some _ = Some _ |- _ => inv H end
  end.
  match goal with H2 : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
    inv H2; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end ]
  end.
  match goal with H3 : eval_expr _ _ _ _ (Etempvar mario._t'16 _) _ |- _ =>
    inv H3; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end ];
    rewrite Ht16 in *; match goal with H : Some _ = Some _ |- _ => inv H end
  end.
  match goal with H4 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv H4; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end ]
  end.
  match goal with Hsub : Cop.sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hsub;
    unfold Cop.sem_binary_operation, Cop.sem_sub, Cop.sem_binarith,
           Cop.sem_cast, Cop.classify_binarith, Cop.classify_cast in Hsub;
    cbn [Archi.ptr64] in Hsub;
    change (Cop.cast_int_int I32 Signed (Int.repr (-11000))) with (Int.repr (-11000)) in Hsub;
    change (Cop.cast_int_int I32 Signed (Int.repr 10)) with (Int.repr 10) in Hsub;
    change (Int.sub (Int.repr (-11000)) (Int.repr 10)) with (Int.repr (-11010)) in Hsub;
    inv Hsub
  end.
  assert (Hsub_eq : Int.sub (Int.repr (-11000)) (Int.repr 10) = Int.repr (-11010))
    by (unfold Int.sub; apply Int.eqm_samerepr;
        replace (-11010) with (-11000 - 10) by lia;
        apply Int.eqm_sub; apply Int.eqm_sym; apply Int.eqm_unsigned_repr).
  rewrite Hsub_eq in *.
  match goal with Hlt : Cop.sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hlt;
    rewrite sem_lt_single_int in Hlt;
    rewrite Hcmp in Hlt;
    inv Hlt
  end.
  match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ =>
    unfold Cop.bool_val in Hb; cbn in Hb; inv Hb
  end.
  rewrite Int.eq_true in *.
  cbn [negb] in *.
  match goal with Hsk : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    cbn in Hsk; inv Hsk
  end.
  auto.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Dry Ocean Cave Excludes W1 Shallow-Water HSW Window                  *)
(* ----------------------------------------------------------------------- *)

Theorem op_dry_cave_excludes_hsw_window :
  forall y : Z,
    y >= -4000 ->
    let wl := -11000 in
    (* Outside INPUT_IN_WATER threshold *)
    ~ (y < wl - 10) /\
    (* Strictly above W1 shallow-water HSW window [waterLevel - 100, waterLevel - 40] *)
    ~ (wl - 100 <= y <= wl - 40) /\
    (* Concrete IEEE-754 sanity: -4000.0f is NOT < -11010.0f *)
    Float32.cmp Clt (Float32.of_int (Int.repr (-4000)))
                    (Float32.of_int (Int.repr (-11010))) = false /\
    (* Concrete IEEE-754 sanity: -2966.0f (flat cave floor) is NOT < -11010.0f *)
    Float32.cmp Clt (Float32.of_int (Int.repr (-2966)))
                    (Float32.of_int (Int.repr (-11010))) = false.
Proof.
  intros y Hy wl. unfold wl.
  repeat split; try lia; (vm_compute; reflexivity).
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Master Export Certificate                                            *)
(* ----------------------------------------------------------------------- *)

Record OpMarioGeometryInputsCertificate : Prop := {
  omgi_linked :
    forall lp, jrb_linked_core lp ->
      linkorder mario.prog lp /\
      linkorder surface_collision.prog lp /\
      resolves_lp lp surface_collision._find_floor
        (Internal surface_collision.f_find_floor) /\
      resolves_lp lp surface_collision._find_ceil
        (Internal surface_collision.f_find_ceil) /\
      resolves_lp lp surface_collision._find_water_level
        (Internal surface_collision.f_find_water_level) /\
      resolves_lp lp mario._vec3f_find_ceil
        (Internal mario.f_vec3f_find_ceil) /\
      resolves_lp lp mario._execute_mario_action
        (Internal mario.f_execute_mario_action) /\
      resolves_lp lp mario._set_mario_action
        (Internal mario.f_set_mario_action);
  omgi_write_audit :
    fn_names_with_write is_any_pos_lhs geom_input_fns = [] /\
    fn_names_with_write is_any_vel_lhs geom_input_fns = [] /\
    fn_names_with_write is_fwdvel_write_lhs geom_input_fns = [] /\
    fn_names_with_write is_action_lhs geom_input_fns = [] /\
    existsb (fun nf => stmt_assigns_id save_file._gSaveBuffer (fn_body (snd nf)))
            geom_input_fns = false /\
    collect_input_or_consts (fn_body mario.f_update_mario_inputs) = [16; 32; 1024] /\
    collect_input_or_consts (fn_body mario.f_update_mario_geometry_inputs) = [8; 64; 4; 512; 256] /\
    forallb mask_disjoint_from_A
      (collect_input_or_consts (fn_body mario.f_update_mario_inputs)) = true /\
    forallb mask_disjoint_from_A
      (collect_input_or_consts (fn_body mario.f_update_mario_geometry_inputs)) = true /\
    existsb (Pos.eqb mario._update_mario_button_inputs)
            (calls_in_s (fn_body mario.f_update_mario_inputs)) = true /\
    existsb (Pos.eqb mario._update_mario_joystick_inputs)
            (calls_in_s (fn_body mario.f_update_mario_inputs)) = true /\
    existsb (Pos.eqb mario._update_mario_geometry_inputs)
            (calls_in_s (fn_body mario.f_update_mario_inputs)) = true;
  omgi_in_water_pinned :
    has_stmt_pred is_s_in_water_guard (fn_body mario.f_update_mario_geometry_inputs) = true;
  omgi_dry_cave_no_in_water :
    forall (ge : genv) e le m py tr le' m' out,
      le ! mario._t'15 = Some (Vsingle py) ->
      le ! mario._t'16 = Some (Vint (Int.repr (-11000))) ->
      Float32.cmp Clt py (Float32.of_int (Int.repr (-11010))) = false ->
      exec_stmt function_entry2 ge e le m s_in_water_guard tr le' m' out ->
      out = Out_normal /\ tr = E0 /\ le' = le /\ m' = m;
  omgi_hsw_excluded :
    forall y : Z,
      y >= -4000 ->
      let wl := -11000 in
      ~ (y < wl - 10) /\
      ~ (wl - 100 <= y <= wl - 40) /\
      Float32.cmp Clt (Float32.of_int (Int.repr (-4000)))
                      (Float32.of_int (Int.repr (-11010))) = false /\
      Float32.cmp Clt (Float32.of_int (Int.repr (-2966)))
                      (Float32.of_int (Int.repr (-11010))) = false
}.

Theorem op_mario_geometry_inputs_certified : OpMarioGeometryInputsCertificate.
Proof.
  exact (Build_OpMarioGeometryInputsCertificate
    linked_core_preserves_geometry_inputs
    geometry_inputs_write_audit
    clight_in_water_guard_present
    op_geom_inputs_dry_cave_no_in_water
    op_dry_cave_excludes_hsw_window).
Qed.

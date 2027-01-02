(* ======================================================================= *)
(* OpClightHSpeedCore.v — Shared `ClightBigstep` + Flocq Infrastructure    *)
(* for Tying `OpHSpeedCeiling120` to the 6 Lifted `-DVERSION_JP=1` Speed   *)
(* Functions in `jrb_linked_core lp`:                                      *)
(*   - `mario_actions_moving.{f_update_walking_speed, f_apply_slope_accel, *)
(*       f_update_sliding, f_update_sliding_angle}`                        *)
(*   - `mario_actions_airborne.{f_update_air_with_turn,                    *)
(*       f_update_air_without_turn}`                                       *)
(*   - `mario_actions_submerged.f_update_swimming_speed`.                  *)
(*                                                                         *)
(* Proves directly inside Coq (ZERO Admitted, ZERO custom axioms):         *)
(*   1. `cenv_has_ms_hspeed` (`MarioState`, `Surface`, `Vec3f` offsets).   *)
(*   2. `jrb_linked_core_resolves_hspeed_fns` (all 6 target functions +    *)
(*      all 12 internal helpers + `_sqrtf` as `External (EF_external ...)`)*)
(*   3. Reusable Clight lvalue / `gSineTable` / IEEE-754 comparison /      *)
(*      `sqrtf` (via `JRBTopSpec.spec_extcall_abi_ok`) evaluation lemmas.  *)
(*   4. Readonly (`m' = m`) `eval_funcall` proofs for all 8 pure getters   *)
(*      (`approach_s32`, `approach_f32`, `atan2_lookup`, `atan2s`,         *)
(*      `swimming_near_surface`, `get_buoyancy`, `mario_get_floor_class`,  *)
(*      `mario_floor_is_slope`), exact `approach_f32(v, 0, 0.35, 0.35)`,   *)
(*      no-wind/no-sand readonly proofs (`check_horizontal_wind`,          *)
(*      `mario_update_moving_sand`, `mario_update_windy_ground`), and      *)
(*      exact `mario_set_forward_vel` zeroing (`0.0f`).                    *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool Lia Lra Psatz String.
From compcert Require Import Coqlib Errors Maps AST Integers Floats Values
  Memory Globalenvs Events Ctypes Cop Clight Clightdefs ClightBigstep Linking.
From Flocq Require Import Core.Zaux Core.Raux Core.Defs Core.Generic_fmt
  Core.FLT IEEE754.Binary IEEE754.BinarySingleNaN.
From SM64.Generated Require
  mario mario_step mario_actions_moving mario_actions_airborne
  mario_actions_submerged math_util.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBTopSpec OpOutsideSaveCore OpGSineTable OpPerformStepLoops OpHSpeedCeiling120.

Import ListNotations.
Local Open Scope Z_scope.

Notation f32_R x := (Binary.B2R 24 128 x).
Notation f32_fin x := (Binary.is_finite 24 128 x = true).

(* ======================================================================= *)
(* 1. Exact `MarioState`, `Surface`, `Vec3f` Composite-Env Offsets         *)
(* ======================================================================= *)

Definition cenv_has_ms_hspeed (ce : composite_env) : Prop :=
  exists cm cs cv,
    ce ! mario_actions_moving._MarioState = Some cm /\
    field_offset ce mario_actions_moving._input (co_members cm) = OK (2, Full) /\
    field_offset ce mario_actions_moving._action (co_members cm) = OK (12, Full) /\
    field_offset ce mario_actions_moving._slideYaw (co_members cm) = OK (56, Full) /\
    field_offset ce mario_actions_moving._intendedMag (co_members cm) = OK (32, Full) /\
    field_offset ce mario_actions_moving._intendedYaw (co_members cm) = OK (36, Full) /\
    field_offset ce mario_actions_moving._faceAngle (co_members cm) = OK (44, Full) /\
    field_offset ce mario_actions_moving._vel (co_members cm) = OK (72, Full) /\
    field_offset ce mario_actions_moving._forwardVel (co_members cm) = OK (84, Full) /\
    field_offset ce mario_actions_moving._slideVelX (co_members cm) = OK (88, Full) /\
    field_offset ce mario_actions_moving._slideVelZ (co_members cm) = OK (92, Full) /\
    field_offset ce mario_actions_moving._floor (co_members cm) = OK (104, Full) /\
    field_offset ce mario_actions_moving._quicksandDepth (co_members cm) = OK (192, Full) /\
    ce ! mario_actions_moving._Surface = Some cs /\
    field_offset ce mario_actions_moving._type (co_members cs) = OK (0, Full) /\
    field_offset ce mario_actions_moving._normal (co_members cs) = OK (28, Full) /\
    ce ! mario_actions_moving.__732 = Some cv /\
    field_offset ce mario_actions_moving._x (co_members cv) = OK (0, Full) /\
    field_offset ce mario_actions_moving._y (co_members cv) = OK (4, Full) /\
    field_offset ce mario_actions_moving._z (co_members cv) = OK (8, Full).

Definition ms_hspeed_cenv_ok (ce : composite_env) : bool :=
  match ce ! mario_actions_moving._MarioState,
        ce ! mario_actions_moving._Surface,
        ce ! mario_actions_moving.__732 with
  | Some cm, Some cs, Some cv =>
      let eq_ok (r : res (Z * bitfield)) (z : Z) :=
        match r with OK (o, Full) => Z.eqb o z | _ => false end in
      eq_ok (field_offset ce mario_actions_moving._input (co_members cm)) 2 &&
      eq_ok (field_offset ce mario_actions_moving._action (co_members cm)) 12 &&
      eq_ok (field_offset ce mario_actions_moving._slideYaw (co_members cm)) 56 &&
      eq_ok (field_offset ce mario_actions_moving._intendedMag (co_members cm)) 32 &&
      eq_ok (field_offset ce mario_actions_moving._intendedYaw (co_members cm)) 36 &&
      eq_ok (field_offset ce mario_actions_moving._faceAngle (co_members cm)) 44 &&
      eq_ok (field_offset ce mario_actions_moving._vel (co_members cm)) 72 &&
      eq_ok (field_offset ce mario_actions_moving._forwardVel (co_members cm)) 84 &&
      eq_ok (field_offset ce mario_actions_moving._slideVelX (co_members cm)) 88 &&
      eq_ok (field_offset ce mario_actions_moving._slideVelZ (co_members cm)) 92 &&
      eq_ok (field_offset ce mario_actions_moving._floor (co_members cm)) 104 &&
      eq_ok (field_offset ce mario_actions_moving._quicksandDepth (co_members cm)) 192 &&
      eq_ok (field_offset ce mario_actions_moving._type (co_members cs)) 0 &&
      eq_ok (field_offset ce mario_actions_moving._normal (co_members cs)) 28 &&
      eq_ok (field_offset ce mario_actions_moving._x (co_members cv)) 0 &&
      eq_ok (field_offset ce mario_actions_moving._y (co_members cv)) 4 &&
      eq_ok (field_offset ce mario_actions_moving._z (co_members cv)) 8 &&
      complete_members ce (co_members cm) &&
      complete_members ce (co_members cs) &&
      complete_members ce (co_members cv)
  | _, _, _ => false
  end.

Lemma ms_hspeed_cenv_ok_true :
  ms_hspeed_cenv_ok (prog_comp_env mario_actions_moving.prog) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma ms_hspeed_cenv_ok_elim :
  forall ce ce',
    (forall id co, ce ! id = Some co -> ce' ! id = Some co) ->
    ms_hspeed_cenv_ok ce = true ->
    cenv_has_ms_hspeed ce'.
Proof.
  intros ce ce' Hext Hchk.
  unfold ms_hspeed_cenv_ok in Hchk.
  destruct (ce ! mario_actions_moving._MarioState) as [cm|] eqn:Em; [| discriminate Hchk].
  destruct (ce ! mario_actions_moving._Surface) as [cs|] eqn:Es; [| discriminate Hchk].
  destruct (ce ! mario_actions_moving.__732) as [cv|] eqn:Ev; [| discriminate Hchk].
  cbv zeta in Hchk.
  repeat (apply andb_true_iff in Hchk; destruct Hchk as [Hchk ?]).
  repeat lazymatch goal with
  | H : (match field_offset ce ?f ?ms with OK _ => _ | Error _ => false end) = true |- _ =>
      let E := fresh "EF" in
      destruct (field_offset ce f ms) as [[? [|]] |] eqn:E;
        [apply Z.eqb_eq in H; subst | discriminate H | discriminate H]
  end.
  exists cm, cs, cv; repeat split;
    first [exact (Hext _ _ Em) | exact (Hext _ _ Es) | exact (Hext _ _ Ev)
          | match goal with Hc : complete_members ce ?ms = true, Hf : field_offset ce ?f ?ms = OK _ |- field_offset ce' ?f ?ms = OK _ =>
              rewrite (field_offset_stable _ _ Hext _ _ Hc); exact Hf end].
Qed.

Theorem jrb_linked_core_has_ms_hspeed_cenv :
  forall lp, jrb_linked_core lp -> cenv_has_ms_hspeed (genv_cenv (globalenv lp)).
Proof.
  intros lp Hcore.
  eapply ms_hspeed_cenv_ok_elim; [| exact ms_hspeed_cenv_ok_true].
  intros id co H; exact (JRBLinkCore.linkorder_genv_cenv_extends lp mario_actions_moving.prog id co (jrb_core_LO_moving lp Hcore) H).
Qed.

(* ======================================================================= *)
(* 2. Function Resolution (6 Target Fns + 12 Helpers + External `sqrtf`)   *)
(* ======================================================================= *)

Lemma hspeed_no_internal_sqrtf :
  forallb (fun q => no_internal_ids q [mario_actions_moving._sqrtf]) (mario.prog :: jrb_core_rest) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Definition hspeed_resolves_fn (lp : Clight.program) (id : ident) (fd : fundef) : Prop :=
  exists b, Genv.find_symbol (globalenv lp) id = Some b /\
            Genv.find_funct_ptr (globalenv lp) b = Some fd.

Theorem jrb_linked_core_resolves_hspeed_fns :
  forall lp,
    jrb_linked_core lp ->
    hspeed_resolves_fn lp mario_actions_moving._update_walking_speed (Internal mario_actions_moving.f_update_walking_speed) /\
    hspeed_resolves_fn lp mario_actions_moving._apply_slope_accel (Internal mario_actions_moving.f_apply_slope_accel) /\
    hspeed_resolves_fn lp mario_actions_moving._update_sliding (Internal mario_actions_moving.f_update_sliding) /\
    hspeed_resolves_fn lp mario_actions_moving._update_sliding_angle (Internal mario_actions_moving.f_update_sliding_angle) /\
    hspeed_resolves_fn lp mario_actions_airborne._update_air_with_turn (Internal mario_actions_airborne.f_update_air_with_turn) /\
    hspeed_resolves_fn lp mario_actions_airborne._update_air_without_turn (Internal mario_actions_airborne.f_update_air_without_turn) /\
    hspeed_resolves_fn lp mario_actions_submerged._update_swimming_speed (Internal mario_actions_submerged.f_update_swimming_speed) /\
    hspeed_resolves_fn lp math_util._approach_s32 (Internal math_util.f_approach_s32) /\
    hspeed_resolves_fn lp math_util._approach_f32 (Internal math_util.f_approach_f32) /\
    hspeed_resolves_fn lp math_util._atan2_lookup (Internal math_util.f_atan2_lookup) /\
    hspeed_resolves_fn lp math_util._atan2s (Internal math_util.f_atan2s) /\
    hspeed_resolves_fn lp mario_actions_submerged._swimming_near_surface (Internal mario_actions_submerged.f_swimming_near_surface) /\
    hspeed_resolves_fn lp mario_actions_submerged._get_buoyancy (Internal mario_actions_submerged.f_get_buoyancy) /\
    hspeed_resolves_fn lp mario._mario_get_floor_class (Internal mario.f_mario_get_floor_class) /\
    hspeed_resolves_fn lp mario._mario_floor_is_slope (Internal mario.f_mario_floor_is_slope) /\
    hspeed_resolves_fn lp mario._mario_set_forward_vel (Internal mario.f_mario_set_forward_vel) /\
    hspeed_resolves_fn lp mario_actions_airborne._check_horizontal_wind (Internal mario_actions_airborne.f_check_horizontal_wind) /\
    hspeed_resolves_fn lp mario_step._mario_update_moving_sand (Internal mario_step.f_mario_update_moving_sand) /\
    hspeed_resolves_fn lp mario_step._mario_update_windy_ground (Internal mario_step.f_mario_update_windy_ground) /\
    hspeed_resolves_fn lp mario_actions_moving._sqrtf
      (External (EF_external "sqrtf" (mksignature [AST.Xsingle] AST.Xsingle cc_default)) [tfloat] tfloat cc_default).
Proof.
  intros lp Hcore; repeat split; unfold hspeed_resolves_fn;
    try solve [eapply SymbolicLinking.linkorder_resolves_funct; [exact (jrb_core_LO_moving lp Hcore) | vm_compute; reflexivity]];
    try solve [eapply SymbolicLinking.linkorder_resolves_funct; [exact (jrb_core_LO_airborne lp Hcore) | vm_compute; reflexivity]];
    try solve [eapply SymbolicLinking.linkorder_resolves_funct; [exact (jrb_core_LO_submerged lp Hcore) | vm_compute; reflexivity]];
    try solve [eapply SymbolicLinking.linkorder_resolves_funct; [exact (jrb_core_LO_math_util lp Hcore) | vm_compute; reflexivity]];
    try solve [eapply SymbolicLinking.linkorder_resolves_funct; [exact (jrb_core_LO_mario lp Hcore) | vm_compute; reflexivity]];
    try solve [eapply SymbolicLinking.linkorder_resolves_funct; [exact (jrb_core_LO_mario_step lp Hcore) | vm_compute; reflexivity]].
  (* External _sqrtf *)
  pose proof (jrb_core_LO_moving lp Hcore) as [Hlo _].
  assert (Hdm : (prog_defmap mario_actions_moving.prog) ! mario_actions_moving._sqrtf =
                Some (@Gfun fundef type (External (EF_external "sqrtf" (mksignature [AST.Xsingle] AST.Xsingle cc_default)) [tfloat] tfloat cc_default)))
    by (vm_cast_no_check (eq_refl (Some (@Gfun fundef type (External (EF_external "sqrtf" (mksignature [AST.Xsingle] AST.Xsingle cc_default)) [tfloat] tfloat cc_default))))).
  Local Transparent Linker_program Linker_def Linker_fundef.
  destruct (prog_defmap_linkorder _ _ _ _ Hlo Hdm) as (gd' & Hgd' & Hlo_gd).
  destruct gd' as [[f_int | ef' targs' tres' cc'] |]; [| | inv Hlo_gd].
  - exfalso; unfold jrb_linked_core in Hcore; pose proof hspeed_no_internal_sqrtf as Hni; rewrite forallb_forall in Hni.
    destruct (link_chain_internal_origin _ _ _ _ _ Hcore Hgd') as [Hm0 | (q & Hq & Hqdm)].
    + exact (no_internal_ids_correct mario.prog _ _ f_int (Hni _ (or_introl eq_refl)) (or_introl eq_refl) Hm0).
    + exact (no_internal_ids_correct q _ _ f_int (Hni _ (or_intror Hq)) (or_introl eq_refl) Hqdm).
  - inv Hlo_gd; lazymatch goal with Hlf : linkorder (External _ _ _ _) (External _ _ _ _) |- _ => inv Hlf end.
    apply (proj1 (Genv.find_def_symbol _ _ _)) in Hgd' as (b & Hsym & Hdef).
    exists b; split; [exact Hsym | apply Genv.find_funct_ptr_iff; exact Hdef].
  Local Opaque Linker_program Linker_def Linker_fundef.
Qed.

(* ======================================================================= *)
(* 3. Reusable Clight Lvalue, `gSineTable`, Comparison & `sqrtf` Lemmas    *)
(* ======================================================================= *)

Lemma hsp_ptrofs_add_small :
  forall oo d,
    0 <= d <= 256 ->
    Ptrofs.unsigned oo + 256 <= Ptrofs.max_unsigned ->
    Ptrofs.unsigned (Ptrofs.add oo (Ptrofs.repr d)) = Ptrofs.unsigned oo + d.
Proof.
  intros oo d Hd Hoo.
  pose proof (Ptrofs.unsigned_range oo).
  unfold Ptrofs.add; rewrite (Ptrofs.unsigned_repr d) by (rewrite obj_ptrofs_max_unsigned; lia).
  apply Ptrofs.unsigned_repr; lia.
Qed.

Ltac hsp_inv_deref Hd :=
  inv Hd; cbn [typeof tfloat tshort tint tptr tarray access_mode Mem.loadv] in *;
  try discriminate;
  try lazymatch goal with E : By_value _ = By_value _ |- _ => inv E end.

Lemma hsp_eval_field_lvalue :
  forall ge le m tid sid fid fty bm om co delta b o bf,
    (genv_cenv ge) ! sid = Some co ->
    field_offset (genv_cenv ge) fid (co_members co) = OK (delta, Full) ->
    le ! tid = Some (Vptr bm om) ->
    eval_lvalue ge empty_env le m
      (Efield (Ederef (Etempvar tid (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fid fty)
      b o bf ->
    b = bm /\ o = Ptrofs.add om (Ptrofs.repr delta) /\ bf = Full.
Proof.
  intros ge le m tid sid fid fty bm om co delta b o bf Hco Hfo Hle Hl.
  inv Hl; cbn [typeof] in *; try discriminate;
    lazymatch goal with E : Tstruct _ _ = Tstruct _ _ |- _ => injection E as <- <- end.
  lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He end.
  lazymatch goal with Hl2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl2 end.
  lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => hsp_inv_deref Hd end.
  lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    inv Ht; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  match goal with E : le ! tid = Some _ |- _ => tryif constr_eq E Hle then fail else (rewrite Hle in E; injection E as <- <-) end.
  match goal with E : _ ! sid = Some _ |- _ => tryif constr_eq E Hco then fail else (rewrite Hco in E; injection E as <-) end.
  match goal with E : field_offset _ fid _ = OK _ |- _ => tryif constr_eq E Hfo then fail else (rewrite Hfo in E; injection E as <- <-) end.
  repeat split; reflexivity.
Qed.

Lemma hsp_eval_f32_field_read :
  forall ge le m tid sid fid bm om co delta v,
    (genv_cenv ge) ! sid = Some co ->
    field_offset (genv_cenv ge) fid (co_members co) = OK (delta, Full) ->
    0 <= delta <= 256 -> Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned ->
    le ! tid = Some (Vptr bm om) ->
    eval_expr ge empty_env le m
      (Efield (Ederef (Etempvar tid (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fid tfloat) v ->
    Mem.load Mfloat32 m bm (Ptrofs.unsigned om + delta) = Some v.
Proof.
  intros ge le m tid sid fid bm om co delta v Hco Hfo Hd Hom Hle He.
  inv He.
  destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hco Hfo Hle ltac:(eassumption)) as (-> & -> & ->).
  lazymatch goal with Hd0 : deref_loc _ _ _ _ _ _ |- _ => hsp_inv_deref Hd0 end.
  rewrite hsp_ptrofs_add_small in * by lia; assumption.
Qed.

Lemma hsp_eval_vel_lvalue :
  forall ge le m tid bm om cm idx b o bf,
    (genv_cenv ge) ! mario_actions_moving._MarioState = Some cm ->
    field_offset (genv_cenv ge) mario_actions_moving._vel (co_members cm) = OK (72, Full) ->
    0 <= idx < 3 ->
    le ! tid = Some (Vptr bm om) ->
    eval_lvalue ge empty_env le m
      (Ederef (Ebinop Oadd
        (Efield (Ederef (Etempvar tid (tptr (Tstruct mario_actions_moving._MarioState noattr)))
                        (Tstruct mario_actions_moving._MarioState noattr))
                mario_actions_moving._vel (tarray tfloat 3))
        (Econst_int (Int.repr idx) tint) (tptr tfloat)) tfloat)
      b o bf ->
    b = bm /\ o = Ptrofs.add (Ptrofs.add om (Ptrofs.repr 72)) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr idx))) /\ bf = Full.
Proof.
  intros ge le m tid bm om cm idx b o bf Hco Hfo Hidx Hle Hl.
  inv Hl.
  lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  lazymatch goal with He : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv He end.
  destruct (hsp_eval_field_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hco Hfo Hle ltac:(eassumption)) as (-> & -> & ->).
  lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => hsp_inv_deref Hd end.
  lazymatch goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv He; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  lazymatch goal with Hs : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof sem_binary_operation sem_add classify_add sem_add_ptr_int Val.offset_ptr sizeof] in Hs;
    rewrite ?obj_ptr64_false in Hs; cbn in Hs; injection Hs as <- <- end.
  repeat split; reflexivity.
Qed.

Lemma hsp_vel_ofs :
  forall om idx,
    0 <= idx < 3 ->
    Ptrofs.unsigned om + 256 <= Ptrofs.max_unsigned ->
    Ptrofs.unsigned (Ptrofs.add (Ptrofs.add om (Ptrofs.repr 72)) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr idx)))) =
    Ptrofs.unsigned om + (72 + 4 * idx).
Proof.
  intros om idx Hidx Hom.
  unfold Ptrofs.of_ints; rewrite Int.signed_repr by (destruct ose_int_bounds as (? & ? & ?); lia).
  rewrite Ptrofs.add_assoc; unfold Ptrofs.mul, Ptrofs.add;
    rewrite (Ptrofs.unsigned_repr 4), (Ptrofs.unsigned_repr idx), (Ptrofs.unsigned_repr (4 * idx)), (Ptrofs.unsigned_repr 72),
            (Ptrofs.unsigned_repr (72 + 4 * idx)) by (rewrite obj_ptrofs_max_unsigned; lia).
  apply Ptrofs.unsigned_repr; pose proof (Ptrofs.unsigned_range om); lia.
Qed.

(** `gSineTable[(u16)ang >> 4]` and `gSineTable[1024 + ((u16)ang >> 4)]`
    ALWAYS yield a finite `Vsingle s` with `-1 <= B2R s <= 1` when `gSineTable_intact m bsin`! *)
Lemma hsp_sem_add_array_int : forall ge b o ty n i m,
  sem_binary_operation ge Oadd (Vptr b o) (tarray ty n) (Vint i) tint m =
  Some (Vptr b (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr (sizeof ge ty)) (Ptrofs.of_ints i)))).
Proof. intros; reflexivity. Qed.

Lemma hsp_sem_add_ptr_int : forall ge b o ty i m,
  sem_binary_operation ge Oadd (Vptr b o) (tptr ty) (Vint i) tint m =
  Some (Vptr b (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr (sizeof ge ty)) (Ptrofs.of_ints i)))).
Proof. intros; reflexivity. Qed.

Lemma hsp_sem_shr_tushort : forall ge a m,
  sem_binary_operation ge Oshr (Vint a) tushort (Vint (Int.repr 4)) tint m =
  Some (Vint (Int.shr a (Int.repr 4))).
Proof. intros; reflexivity. Qed.

Lemma hsp_eval_sins_unit :
  forall (ge : genv) le m bsin ang_e v,
    Genv.find_symbol ge math_util._gSineTable = Some bsin ->
    gSineTable_intact m bsin ->
    (typeof ang_e = tshort \/ typeof ang_e = tint) ->
    eval_expr ge empty_env le m
      (Ederef (Ebinop Oadd (Evar math_util._gSineTable (tarray tfloat 0))
                (Ebinop Oshr (Ecast ang_e tushort) (Econst_int (Int.repr 4) tint) tint) (tptr tfloat)) tfloat) v ->
    exists s : float32, v = Vsingle s /\ f32_fin s /\ (-1 <= f32_R s <= 1)%R.
Proof.
  intros ge le m bsin ang_e v Hsym Hsin Hang_ty He.
  inv He; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef _ tfloat) _ _ _ |- _ => inv Hl end.
  lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => hsp_inv_deref Hd end.
  lazymatch goal with He1 : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  lazymatch goal with He2 : eval_expr _ _ _ _ (Evar math_util._gSineTable _) _ |- _ =>
    inv He2;
    lazymatch goal with Hl2 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hl2; [rewrite PTree.gempty in *; discriminate | rewrite Hsym in *; lazymatch goal with E : Some bsin = Some _ |- _ => injection E as <- end] end;
    lazymatch goal with Hd2 : deref_loc _ _ _ _ _ _ |- _ => hsp_inv_deref Hd2 end end.
  lazymatch goal with He3 : eval_expr _ _ _ _ (Ebinop Oshr _ _ _) _ |- _ =>
    inv He3; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
    lazymatch goal with Hc : eval_expr _ _ _ _ (Ecast _ tushort) _ |- _ =>
      inv Hc; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with H4 : eval_expr _ _ _ _ (Econst_int (Int.repr 4) _) _ |- _ =>
      inv H4; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end end.
  lazymatch goal with Hca : sem_cast ?va _ tushort _ = Some ?vc |- _ =>
    assert (Hva : exists i0, vc = Vint (Int.zero_ext 16 i0))
      by (destruct Hang_ty as [Ety | Ety]; rewrite Ety in Hca;
          destruct va as [| i0 | | | |]; unfold sem_cast, classify_cast in Hca; cbn in Hca; try discriminate;
          injection Hca as <-; exists i0; reflexivity);
    destruct Hva as (i0 & ->) end.
  lazymatch goal with Hsh : sem_binary_operation _ Oshr _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hsh; rewrite hsp_sem_shr_tushort in Hsh; injection Hsh as <- end.
  lazymatch goal with Had : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Had; rewrite hsp_sem_add_array_int in Had; cbn [sizeof tfloat] in Had; injection Had as <- <- end.
  rewrite ?Ptrofs.add_zero_l in *.
  set (idx := Int.shr (Int.zero_ext 16 i0) (Int.repr 4)) in *.
  assert (Hidx : 0 <= Int.signed idx < 4096).
  { unfold idx; assert (Hz : 0 <= Int.unsigned (Int.zero_ext 16 i0) < 65536)
      by (rewrite Int.zero_ext_mod by (change Int.zwordsize with 32; lia); change (two_p 16) with 65536; apply Z_mod_lt; lia).
    unfold Int.shr; rewrite (Int.signed_eq_unsigned (Int.zero_ext 16 i0)) by (destruct ose_int_bounds as (? & ? & ?); lia).
    rewrite (Int.unsigned_repr 4) by (destruct ose_int_bounds as (? & ? & ?); lia).
    rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 4) with 16.
    assert (Hd : 0 <= Int.unsigned (Int.zero_ext 16 i0) / 16 < 4096) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    rewrite Int.signed_repr by (destruct ose_int_bounds as (? & ? & ?); lia); exact Hd. }
  assert (Hofs : Ptrofs.unsigned (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints idx)) = 4 * Int.signed idx).
  { unfold Ptrofs.of_ints, Ptrofs.mul; rewrite (Ptrofs.unsigned_repr 4), (Ptrofs.unsigned_repr (Int.signed idx)) by (rewrite obj_ptrofs_max_unsigned; lia).
    apply Ptrofs.unsigned_repr; rewrite obj_ptrofs_max_unsigned; lia. }
  destruct (gSineTable_all_in_unit_interval (Int.signed idx) ltac:(lia)) as (s & Hnth & Hfs & Hbs).
  pose proof (Hsin (Int.signed idx) s ltac:(lia) Hnth) as Hld.
  lazymatch goal with H0 : Mem.load Mfloat32 m bsin _ = Some v |- _ => rewrite Hofs, Hld in H0; injection H0 as <- end.
  destruct Hbs; exists s; repeat split; first [reflexivity | assumption].
Qed.

Lemma hsp_eval_coss_unit :
  forall (ge : genv) le m bsin ang_e v,
    Genv.find_symbol ge math_util._gSineTable = Some bsin ->
    gSineTable_intact m bsin ->
    (typeof ang_e = tshort \/ typeof ang_e = tint) ->
    eval_expr ge empty_env le m
      (Ederef (Ebinop Oadd (Ebinop Oadd (Evar math_util._gSineTable (tarray tfloat 0)) (Econst_int (Int.repr 1024) tint) (tptr tfloat))
                (Ebinop Oshr (Ecast ang_e tushort) (Econst_int (Int.repr 4) tint) tint) (tptr tfloat)) tfloat) v ->
    exists s : float32, v = Vsingle s /\ f32_fin s /\ (-1 <= f32_R s <= 1)%R.
Proof.
  intros ge le m bsin ang_e v Hsym Hsin Hang_ty He.
  inv He; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef _ tfloat) _ _ _ |- _ => inv Hl end.
  lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => hsp_inv_deref Hd end.
  lazymatch goal with He1 : eval_expr _ _ _ _ (Ebinop Oadd (Ebinop Oadd _ _ _) _ _) _ |- _ =>
    inv He1; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  lazymatch goal with He1a : eval_expr _ _ _ _ (Ebinop Oadd (Evar math_util._gSineTable _) _ _) _ |- _ =>
    inv He1a; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  lazymatch goal with He2 : eval_expr _ _ _ _ (Evar math_util._gSineTable _) _ |- _ =>
    inv He2;
    lazymatch goal with Hl2 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hl2; [rewrite PTree.gempty in *; discriminate | rewrite Hsym in *; lazymatch goal with E : Some bsin = Some _ |- _ => injection E as <- end] end;
    lazymatch goal with Hd2 : deref_loc _ _ _ _ _ _ |- _ => hsp_inv_deref Hd2 end end.
  lazymatch goal with H1024 : eval_expr _ _ _ _ (Econst_int (Int.repr 1024) _) _ |- _ =>
    inv H1024; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end.
  lazymatch goal with Had1 : sem_binary_operation _ Oadd (Vptr bsin Ptrofs.zero) _ (Vint (Int.repr 1024)) _ _ = Some _ |- _ =>
    cbn [typeof] in Had1; rewrite hsp_sem_add_array_int in Had1; cbn [sizeof tfloat] in Had1; injection Had1 as <- end.
  lazymatch goal with He3 : eval_expr _ _ _ _ (Ebinop Oshr _ _ _) _ |- _ =>
    inv He3; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end];
    lazymatch goal with Hc : eval_expr _ _ _ _ (Ecast _ tushort) _ |- _ =>
      inv Hc; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end;
    lazymatch goal with H4 : eval_expr _ _ _ _ (Econst_int (Int.repr 4) _) _ |- _ =>
      inv H4; [| lazymatch goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end] end end.
  lazymatch goal with Hca : sem_cast ?va _ tushort _ = Some ?vc |- _ =>
    assert (Hva : exists i0, vc = Vint (Int.zero_ext 16 i0))
      by (destruct Hang_ty as [Ety | Ety]; rewrite Ety in Hca;
          destruct va as [| i0 | | | |]; unfold sem_cast, classify_cast in Hca; cbn in Hca; try discriminate;
          injection Hca as <-; exists i0; reflexivity);
    destruct Hva as (i0 & ->) end.
  lazymatch goal with Hsh : sem_binary_operation _ Oshr _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hsh; rewrite hsp_sem_shr_tushort in Hsh; injection Hsh as <- end.
  lazymatch goal with Had2 : sem_binary_operation _ Oadd (Vptr bsin _) _ (Vint _) _ _ = Some _ |- _ =>
    cbn [typeof] in Had2; rewrite hsp_sem_add_ptr_int in Had2; cbn [sizeof tfloat] in Had2; injection Had2 as <- <- end.
  set (idx := Int.shr (Int.zero_ext 16 i0) (Int.repr 4)) in *.
  assert (Hidx : 0 <= Int.signed idx < 4096).
  { unfold idx; assert (Hz : 0 <= Int.unsigned (Int.zero_ext 16 i0) < 65536)
      by (rewrite Int.zero_ext_mod by (change Int.zwordsize with 32; lia); change (two_p 16) with 65536; apply Z_mod_lt; lia).
    unfold Int.shr; rewrite (Int.signed_eq_unsigned (Int.zero_ext 16 i0)) by (destruct ose_int_bounds as (? & ? & ?); lia).
    rewrite (Int.unsigned_repr 4) by (destruct ose_int_bounds as (? & ? & ?); lia).
    rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 4) with 16.
    assert (Hd : 0 <= Int.unsigned (Int.zero_ext 16 i0) / 16 < 4096) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    rewrite Int.signed_repr by (destruct ose_int_bounds as (? & ? & ?); lia); exact Hd. }
  assert (Hofs : Ptrofs.unsigned (Ptrofs.add (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 1024))))
                                             (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints idx))) = 4 * (1024 + Int.signed idx)).
  { rewrite ?Ptrofs.add_zero_l; unfold Ptrofs.of_ints, Ptrofs.mul, Ptrofs.add;
    rewrite (Int.signed_repr 1024) by (destruct ose_int_bounds as (? & ? & ?); lia);
    rewrite (Ptrofs.unsigned_repr 4), (Ptrofs.unsigned_repr 1024), (Ptrofs.unsigned_repr (Int.signed idx)),
            (Ptrofs.unsigned_repr (4 * 1024)), (Ptrofs.unsigned_repr (4 * Int.signed idx)) by (rewrite obj_ptrofs_max_unsigned; lia);
    rewrite Ptrofs.unsigned_repr by (rewrite obj_ptrofs_max_unsigned; lia); lia. }
  destruct (gSineTable_all_in_unit_interval (1024 + Int.signed idx) ltac:(lia)) as (s & Hnth & Hfs & Hbs).
  pose proof (Hsin (1024 + Int.signed idx) s ltac:(lia) Hnth) as Hld.
  lazymatch goal with H0 : Mem.load Mfloat32 m bsin _ = Some v |- _ => rewrite Hofs, Hld in H0; injection H0 as <- end.
  destruct Hbs; exists s; repeat split; first [reflexivity | assumption].
Qed.

(** IEEE-754 single-precision comparison soundness over `B2R` (for finite floats). *)
Lemma f32_cmp_iff_R :
  forall (c : comparison) (x y : float32),
    f32_fin x -> f32_fin y ->
    match c with
    | Clt => Float32.cmp Clt x y = true <-> (f32_R x < f32_R y)%R
    | Cle => Float32.cmp Cle x y = true <-> (f32_R x <= f32_R y)%R
    | Cgt => Float32.cmp Cgt x y = true <-> (f32_R x > f32_R y)%R
    | Cge => Float32.cmp Cge x y = true <-> (f32_R x >= f32_R y)%R
    | Ceq => Float32.cmp Ceq x y = true <-> f32_R x = f32_R y
    | Cne => Float32.cmp Cne x y = true <-> f32_R x <> f32_R y
    end.
Proof.
  Local Transparent Float32.cmp Float32.compare.
  intros c x y Hx Hy.
  unfold Float32.cmp, cmp_of_comparison, Float32.compare.
  rewrite Binary.Bcompare_correct by assumption.
  destruct c; destruct (Rcompare_spec (Binary.B2R 24 128 x) (Binary.B2R 24 128 y));
    split; intro Hcmp; try reflexivity; try discriminate; lra.
  Local Opaque Float32.cmp Float32.compare.
Qed.

Lemma clight_f32_cmp_bool :
  forall c x y b,
    f32_fin x -> f32_fin y ->
    bool_val (Val.of_bool (Float32.cmp c x y)) tint Mem.empty = Some b ->
    Float32.cmp c x y = b.
Proof.
  intros c x y b _ _ Hbv.
  unfold bool_val, classify_bool, Val.of_bool in Hbv; cbn in Hbv.
  destruct (Float32.cmp c x y); cbn in Hbv; inv Hbv; reflexivity.
Qed.

(** `sqrtf` bound from `JRBTopSpec.spec_extcall_abi_ok` for `0 <= x <= M^2` (`M <= 128`). *)
Lemma op_sqrtf_eval_bound :
  forall ge b_save bm b_pool sg x m t vres m' M,
    spec_extcall_abi_ok ge b_save bm b_pool ->
    external_call (EF_external "sqrtf" sg) ge [Vsingle x] m t vres m' ->
    f32_fin x -> (0 <= f32_R x <= M * M)%R -> (0 <= M <= 128)%R ->
    m' = m /\ t = E0 /\
    exists r : float32,
      vres = Vsingle r /\ f32_fin r /\ (0 <= f32_R r <= M + / 131072)%R.
Proof.
  intros ge b_save bm b_pool sg x m t vres m' M Habi Hec Hfx [Hx0 HxM] HM.
  destruct Habi as (_ & _ & Hsq & _).
  destruct (Hsq sg [Vsingle x] m t vres m' Hec) as (-> & -> & _ & Hres).
  destruct (Hres x eq_refl Hfx Hx0) as (r & -> & Hfr & Hr0 & Hreq).
  split; [reflexivity | split; [reflexivity | exists r; repeat split; try assumption]].
  assert (Hsr : (0 <= R_sqrt.sqrt (f32_R x) <= M)%R).
  { split; [apply R_sqrt.sqrt_pos |].
    replace M with (R_sqrt.sqrt (M * M)) by (rewrite R_sqrt.sqrt_square; lra).
    apply R_sqrt.sqrt_le_1; nra. }
  assert (Herr : (Rabs (f32_R r - R_sqrt.sqrt (f32_R x)) <= / 131072)%R).
  { rewrite Hreq.
    change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24).
    eapply f32_round_err_le_half_ulp with (M := 128%R);
      [lra | rewrite Rabs_pos_eq by (apply R_sqrt.sqrt_pos); lra | rewrite f32_ulp_128; lra]. }
  pose proof (Rabs_le_inv _ _ Herr); lra.
Qed.


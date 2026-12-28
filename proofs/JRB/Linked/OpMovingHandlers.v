(* ======================================================================= *)
(* OpMovingHandlers.v -- Stage 2 Operational `ClightBigstep` Proofs for    *)
(* Class 3 Dry Ground & Slide Handlers (`SM64.Generated.mario_actions_     *)
(* moving`) inside `JRBLinkCore.jrb_linked_core lp`.                       *)
(*                                                                         *)
(* Closes the core Class 3 operational moving/slide guarantees directly    *)
(* over `globalenv lp` (ZERO `Admitted`, ZERO custom axioms, ZERO          *)
(* vacuous hypotheses):                                                    *)
(*   1. Linked-core preservation & full `ppc-eabi` `MarioState` composite  *)
(*      layout (`_input@2`, `_actionState@24`, `_pos@60`, `_vel@72`,       *)
(*      `_forwardVel@84`, `_slideVelX@88`, `_slideVelZ@92`,                *)
(*      `_waterLevel@118`) + resolution of all 13 core moving/slide fns.   *)
(*   2. `act_move_punching` `INPUT_A_DOWN` -> `ACT_JUMP_KICK` gate         *)
(*      (`op_act_move_punching_0xA_skips_jump_kick`): under 0xA            *)
(*      (`m->input & 128 == 0`), `exec_stmt` always takes `Sskip`          *)
(*      (`out = Out_normal`, `tr = E0`, `m' = m`) — NEVER calling          *)
(*      `set_mario_action(m, ACT_JUMP_KICK, 0)`.                           *)
(*   3. `update_sliding_angle` (called by `update_sliding`) `100.0f`       *)
(*      rescaling clamp (`op_update_sliding_angle_clamp_100`) & `-1.0f`    *)
(*      backward sign-flip (`op_update_sliding_angle_sign_flip_bounds`):   *)
(*      exact `exec_stmt` proving `out = Out_normal`, `tr = E0`, exact     *)
(*      memory framing (`bm@[88..96)` / `bm@[84..88)`), and Flocq          *)
(*      `|B2R fv'| = |B2R fv|` (so `|fv| <= 100 -> -100 <= fv' <= 100`).   *)
(*   4. `check_common_moving_cancels` dry-cave water-plunge guard          *)
(*      (`op_check_common_moving_cancels_dry_cave_no_plunge`): when        *)
(*      `m->waterLevel = -11000` (from `OpRegionPartition`) and finite     *)
(*      `B2R py >= -4000`, takes `Sskip` (`m' = m`, `tr = E0`).            *)
(*   5. Exhaustive `vm_compute` AST audit over all 10 core Class 3         *)
(*      handlers (`common_slide_action`, `update_sliding`, `act_walking`,  *)
(*      `act_decelerating`, `act_braking`, `act_turning_around`,           *)
(*      `act_butt_slide`, `act_stomach_slide`, `act_dive_slide`,           *)
(*      `act_move_punching`): 0/10 write `pos[1]`, 0/10 write `vel[1]`,    *)
(*      0/10 mention `gSaveBuffer`, and all vertical stepping routes via   *)
(*      `perform_ground_step`.                                             *)
(*   6. Operational dry-cave floor-height composition connecting           *)
(*      `OpFindFloorCeilFull.{op_find_floor_star3_chest_le_neg2812,        *)
(*       op_find_floor_cave_all1219_le_neg2527}` +                         *)
(*      `OpQuarterStepAndPlatform.ground_qstep_pos1_le_max` +              *)
(*      `OpSwimAndWalkCaps.linked_walk_clamp_48_exec` +                    *)
(*      `OpDischargeActionPhysics.class3_moving_ground_discharges_ocean_   *)
(*       cave_step`.                                                       *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos Lia Lra.
Import ListNotations.
From Flocq Require Import Core.Zaux Core.Raux Core.Generic_fmt Core.FLT
  IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require
  mario_actions_moving surface_collision save_file.
From SM64.Proofs.Geometry Require Import JRBGeometry JRBNoStaticPin.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require
  JRBLinkCore OpActionClasses OpLevelLoop OpSwimAndWalkCaps
  OpMarioGeometryInputs OpQuarterStepAndPlatform OpSurfaceCollision
  OpRegionPartition OpFindFloorCeilFull OpUnified0xAInvariant
  OpDischargeActionPhysics.

Local Open Scope Z_scope.

(* ======================================================================= *)
(* 0. Shared Substatement Pinning, ClightBigstep Tactics & Cop Helpers     *)
(* ======================================================================= *)

Local Notation f32_R x   := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

Definition f32_1   : float32 := Float32.of_bits (Int.repr 1065353216). (* 1.0f = 0x3F800000 *)
Definition f32_100 : float32 := Float32.of_bits (Int.repr 1120403456). (* 100.0f = 0x42C80000 *)

Definition c_INPUT_A_DOWN : Z := 128. (* 0x0080 *)

Inductive sub_stmt : statement -> statement -> Prop :=
| sub_refl   : forall s, sub_stmt s s
| sub_seq_l  : forall s s1 s2, sub_stmt s s1 -> sub_stmt s (Ssequence s1 s2)
| sub_seq_r  : forall s s1 s2, sub_stmt s s2 -> sub_stmt s (Ssequence s1 s2)
| sub_if_t   : forall s c s1 s2, sub_stmt s s1 -> sub_stmt s (Sifthenelse c s1 s2)
| sub_if_e   : forall s c s1 s2, sub_stmt s s2 -> sub_stmt s (Sifthenelse c s1 s2)
| sub_loop_1 : forall s s1 s2, sub_stmt s s1 -> sub_stmt s (Sloop s1 s2)
| sub_loop_2 : forall s s1 s2, sub_stmt s s2 -> sub_stmt s (Sloop s1 s2)
| sub_sw     : forall s e ls, sub_ls s ls -> sub_stmt s (Sswitch e ls)
with sub_ls : statement -> labeled_statements -> Prop :=
| sub_ls_hd  : forall s lbl st ls, sub_stmt s st -> sub_ls s (LScons lbl st ls)
| sub_ls_tl  : forall s lbl st ls, sub_ls s ls -> sub_ls s (LScons lbl st ls).

Ltac fast_id_neq := apply Pos.eqb_neq; vm_compute; reflexivity.

Ltac resolve_temp_lookup :=
  match goal with
  | E : (PTree.set _ _ _) ! _ = Some ?v |- _ =>
      is_var v;
      repeat (rewrite PTree.gso in E by fast_id_neq);
      rewrite PTree.gss in E;
      injection E; intros; subst; clear E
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
      cbn [typeof access_mode] in E;
      first [ discriminate E | injection E as <- | clear E ]
  | E : Full = Bits _ _ _ |- _ => discriminate E
  | E : Bits _ _ _ = Full |- _ => discriminate E
  | Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb
  | Hlv : Mem.loadv _ _ (Vptr _ _) = _ |- _ => cbn [Mem.loadv] in Hlv
  end.

Ltac inv_deref_any :=
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv_deref Hd end.

Ltac inv_assign H :=
  inv H;
  repeat match goal with
  | E : access_mode _ = _ |- _ =>
      cbn [typeof access_mode] in E;
      first [ discriminate E | injection E as <- | clear E ]
  | E : Full = Bits _ _ _ |- _ => discriminate E
  | E : Bits _ _ _ = Full |- _ => discriminate E
  | Hb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hb
  | Hsv : Mem.storev _ _ (Vptr _ _) _ = _ |- _ => cbn [Mem.storev] in Hsv
  end.

(** Exact `Cop` one-line operational lemmas for `mario_actions_moving.v`. *)
Lemma mov_bool_val_of_bool : forall b ty m,
    ty = tint ->
    bool_val (Val.of_bool b) ty m = Some b.
Proof. intros b ty m ->. destruct b; reflexivity. Qed.

Lemma mov_bool_val_int_zero : forall m,
    bool_val (Vint Int.zero) tint m = Some false.
Proof. intros; reflexivity. Qed.

Lemma mov_sem_eq_tushort_tint : forall ge a b m,
    sem_binary_operation ge Oeq (Vint a) tushort (Vint b) tint m = Some (Val.of_bool (Int.eq a b)).
Proof. intros; reflexivity. Qed.

Lemma mov_sem_and_tushort_tint : forall ge a b m,
    sem_binary_operation ge Oand (Vint a) tushort (Vint b) tint m = Some (Vint (Int.and a b)).
Proof. intros; reflexivity. Qed.

Lemma mov_sem_cast_tint_tbool : forall a m,
    sem_cast (Vint a) tint tbool m = Some (Vint (if Int.eq a Int.zero then Int.zero else Int.one)).
Proof. intros; reflexivity. Qed.

Lemma mov_sem_gt_tfloat_tfloat : forall ge a b m,
    sem_binary_operation ge Ogt (Vsingle a) tfloat (Vsingle b) tfloat m =
    Some (Val.of_bool (Float32.cmp Cgt a b)).
Proof. intros; reflexivity. Qed.

Lemma mov_sem_lt_tfloat_tint : forall ge a b m,
    sem_binary_operation ge Olt (Vsingle a) tfloat (Vint b) tint m =
    Some (Val.of_bool (Float32.cmp Clt a (Float32.of_int b))).
Proof. intros; reflexivity. Qed.

Lemma mov_sem_mul_tfloat_tfloat : forall ge a b m,
    sem_binary_operation ge Omul (Vsingle a) tfloat (Vsingle b) tfloat m =
    Some (Vsingle (Float32.mul a b)).
Proof. intros; reflexivity. Qed.

Lemma mov_sem_div_tfloat_tfloat : forall ge a b m,
    sem_binary_operation ge Odiv (Vsingle a) tfloat (Vsingle b) tfloat m =
    Some (Vsingle (Float32.div a b)).
Proof. intros; reflexivity. Qed.

Lemma mov_sem_neg_tfloat : forall a m,
    sem_unary_operation Oneg (Vsingle a) tfloat m = Some (Vsingle (Float32.neg a)).
Proof. intros; reflexivity. Qed.

Lemma mov_sem_sub_tshort_tint : forall ge a b m,
    sem_binary_operation ge Osub (Vint a) tshort (Vint b) tint m = Some (Vint (Int.sub a b)).
Proof. intros; reflexivity. Qed.

Lemma mov_sem_cast_tfloat_tfloat : forall a m,
    sem_cast (Vsingle a) tfloat tfloat m = Some (Vsingle a).
Proof. intros; reflexivity. Qed.

Lemma mov_sem_add_array_tfloat_1 : forall ge b ofs m,
    sem_binary_operation ge Oadd (Vptr b ofs) (tarray tfloat 3) (Vint (Int.repr 1)) tint m =
    Some (Vptr b (Ptrofs.add ofs (Ptrofs.repr 4))).
Proof. intros; reflexivity. Qed.

Lemma mov_ptrofs_zero_add : forall z,
    0 <= z <= Ptrofs.max_unsigned ->
    Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr z)) = z.
Proof.
  intros z Hz. rewrite Ptrofs.add_zero_l. apply Ptrofs.unsigned_repr. exact Hz.
Qed.

Lemma mov_ptrofs_max_unsigned : Ptrofs.max_unsigned = 4294967295.
Proof. vm_compute. reflexivity. Qed.

(** Exact binary32 `x * (-1.0f)` theorem: `B2R (x * (-1.0f)) = - B2R x`,
    so `|B2R (x * (-1.0f))| = |B2R x|` with ZERO rounding error! *)
Lemma f32_mul_neg1_exact : forall x,
    f32_fin x ->
    f32_fin (Float32.mul x (Float32.neg f32_1)) /\
    f32_R (Float32.mul x (Float32.neg f32_1)) = (- f32_R x)%R /\
    Rabs (f32_R (Float32.mul x (Float32.neg f32_1))) = Rabs (f32_R x).
Proof.
  intros x Hfx.
  assert (Hf_n1 : f32_fin (Float32.neg f32_1)) by (vm_compute; reflexivity).
  assert (Hr_n1 : f32_R (Float32.neg f32_1) = (-1)%R) by (unfold f32_1; vm_compute; lra).
  pose proof (Binary.Bmult_correct 24 128 eq_refl eq_refl Float32.binop_nan
                BinarySingleNaN.mode_NE x (Float32.neg f32_1)) as Hbm.
  rewrite Hr_n1 in Hbm.
  replace (f32_R x * -1)%R with (- f32_R x)%R in Hbm by ring.
  assert (Hfmt : Generic_fmt.generic_format Zaux.radix2 (FLT.FLT_exp (3 - 128 - 24) 24) (- f32_R x)).
  { apply Generic_fmt.generic_format_opp. apply Binary.generic_format_B2R. }
  rewrite Generic_fmt.round_generic in Hbm
    by (try apply BinarySingleNaN.valid_rnd_round_mode; exact Hfmt).
  assert (Hlt : (Rabs (- f32_R x) < Raux.bpow Zaux.radix2 128)%R).
  { rewrite Rabs_Ropp. apply Binary.abs_B2R_lt_emax. }
  rewrite Raux.Rlt_bool_true in Hbm by exact Hlt.
  destruct Hbm as [Hr_eq [Hfin_eq _]].
  change (Float32.mul x (Float32.neg f32_1)) with
    (Binary.Bmult 24 128 eq_refl eq_refl Float32.binop_nan BinarySingleNaN.mode_NE x (Float32.neg f32_1)).
  split; [rewrite Hfin_eq, Hfx, Hf_n1; reflexivity |].
  split; [exact Hr_eq | rewrite Hr_eq, Rabs_Ropp; reflexivity].
Qed.

Local Transparent Float32.cmp Float32.compare Float32.of_int.

Lemma f32_cmp_le_f32_z_real : forall h k,
    -32768 <= k <= 32767 ->
    f32_fin h ->
    Float32.cmp Cle h (OpSurfaceCollision.f32_z k) = true ->
    (f32_R h <= IZR k)%R.
Proof.
  intros h k Hk Hfh Hcmp.
  destruct (OpFindFloorCeilFull.f32_z_exact k ltac:(lia)) as [Hrk Hfk].
  unfold Float32.cmp, Float32.compare in Hcmp.
  rewrite (Binary.Bcompare_correct 24 128 h (OpSurfaceCollision.f32_z k) Hfh Hfk) in Hcmp.
  rewrite Hrk in Hcmp.
  cbn in Hcmp.
  destruct (Raux.Rcompare_spec (f32_R h) (IZR k)); try discriminate Hcmp; lra.
Qed.

Lemma f32_ge_neg4000_not_lt_neg11100 : forall py,
    f32_fin py ->
    (-4000 <= f32_R py)%R ->
    Float32.cmp Clt py (Float32.of_int (Int.sub (Int.repr (-11000)) (Int.repr 100))) = false.
Proof.
  intros py Hfp Hpy.
  assert (Hsub : Int.sub (Int.repr (-11000)) (Int.repr 100) = Int.repr (-11100))
    by (apply Int.same_if_eq; vm_compute; reflexivity).
  rewrite Hsub.
  assert (Hf11 : f32_fin (Float32.of_int (Int.repr (-11100)))) by (vm_compute; reflexivity).
  assert (Hr11 : f32_R (Float32.of_int (Int.repr (-11100))) = (-11100)%R) by (vm_compute; lra).
  unfold Float32.cmp, Float32.compare.
  rewrite (Binary.Bcompare_correct 24 128 _ _ Hfp Hf11).
  rewrite Hr11.
  rewrite Raux.Rcompare_Gt by lra.
  reflexivity.
Qed.

Local Opaque Float32.cmp Float32.compare Float32.of_int.

(* ======================================================================= *)
(* 1. Linked-Core Preservation & Extended `cenv_has_moving_full`           *)
(* ======================================================================= *)

Definition MOV_MS_INPUT_OFF     : Z := 2.
Definition MOV_MS_ACTSTATE_OFF  : Z := 24.
Definition MOV_MS_POS_OFF       : Z := 60.
Definition MOV_MS_VEL_OFF       : Z := 72.
Definition MOV_MS_FVEL_OFF      : Z := 84.
Definition MOV_MS_SLIDEVELX_OFF : Z := 88.
Definition MOV_MS_SLIDEVELZ_OFF : Z := 92.
Definition MOV_MS_WATERLVL_OFF  : Z := 118.

Definition cenv_has_moving_full (ce : composite_env) : Prop :=
  exists co,
    ce ! mario_actions_moving._MarioState = Some co /\
    co_su co = Struct /\
    field_offset ce mario_actions_moving._input       (co_members co) = OK (MOV_MS_INPUT_OFF, Full) /\
    field_offset ce mario_actions_moving._actionState (co_members co) = OK (MOV_MS_ACTSTATE_OFF, Full) /\
    field_offset ce mario_actions_moving._pos         (co_members co) = OK (MOV_MS_POS_OFF, Full) /\
    field_offset ce mario_actions_moving._vel         (co_members co) = OK (MOV_MS_VEL_OFF, Full) /\
    field_offset ce mario_actions_moving._forwardVel  (co_members co) = OK (MOV_MS_FVEL_OFF, Full) /\
    field_offset ce mario_actions_moving._slideVelX   (co_members co) = OK (MOV_MS_SLIDEVELX_OFF, Full) /\
    field_offset ce mario_actions_moving._slideVelZ   (co_members co) = OK (MOV_MS_SLIDEVELZ_OFF, Full) /\
    field_offset ce mario_actions_moving._waterLevel  (co_members co) = OK (MOV_MS_WATERLVL_OFF, Full).

Definition MOV_CE : composite_env := prog_comp_env mario_actions_moving.prog.

Lemma MOV_CE_eq : MOV_CE = prog_comp_env mario_actions_moving.prog.
Proof. reflexivity. Qed.

Lemma mov_genv_cenv_globalenv : forall p, genv_cenv (globalenv p) = prog_comp_env p.
Proof. reflexivity. Qed.

Definition check_mov_full_ce (ce : composite_env) : bool :=
  match ce ! mario_actions_moving._MarioState with
  | Some co =>
      match co_su co with Struct => true | Union => false end &&
      complete_members ce (co_members co) &&
      OpSwimAndWalkCaps.check_ms_field_offset ce mario_actions_moving._MarioState mario_actions_moving._input MOV_MS_INPUT_OFF &&
      OpSwimAndWalkCaps.check_ms_field_offset ce mario_actions_moving._MarioState mario_actions_moving._actionState MOV_MS_ACTSTATE_OFF &&
      OpSwimAndWalkCaps.check_ms_field_offset ce mario_actions_moving._MarioState mario_actions_moving._pos MOV_MS_POS_OFF &&
      OpSwimAndWalkCaps.check_ms_field_offset ce mario_actions_moving._MarioState mario_actions_moving._vel MOV_MS_VEL_OFF &&
      OpSwimAndWalkCaps.check_ms_field_offset ce mario_actions_moving._MarioState mario_actions_moving._forwardVel MOV_MS_FVEL_OFF &&
      OpSwimAndWalkCaps.check_ms_field_offset ce mario_actions_moving._MarioState mario_actions_moving._slideVelX MOV_MS_SLIDEVELX_OFF &&
      OpSwimAndWalkCaps.check_ms_field_offset ce mario_actions_moving._MarioState mario_actions_moving._slideVelZ MOV_MS_SLIDEVELZ_OFF &&
      OpSwimAndWalkCaps.check_ms_field_offset ce mario_actions_moving._MarioState mario_actions_moving._waterLevel MOV_MS_WATERLVL_OFF
  | None => false
  end.

Lemma mov_ce_full_check_true : check_mov_full_ce MOV_CE = true.
Proof. vm_compute. reflexivity. Qed.

Opaque MOV_CE.

Lemma jrb_linked_core_has_moving_full_cenv :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    cenv_has_moving_full (genv_cenv (globalenv lp)).
Proof.
  intros lp Hcore.
  pose proof (JRBLinkCore.jrb_core_LO_moving lp Hcore) as Hlo.
  pose proof mov_ce_full_check_true as Hchk.
  unfold check_mov_full_ce in Hchk.
  destruct (MOV_CE ! mario_actions_moving._MarioState) as [co |] eqn:Hco; try discriminate Hchk.
  apply andb_true_iff in Hchk as [Hchk Hwl].
  apply andb_true_iff in Hchk as [Hchk Hsz].
  apply andb_true_iff in Hchk as [Hchk Hsx].
  apply andb_true_iff in Hchk as [Hchk Hfv].
  apply andb_true_iff in Hchk as [Hchk Hvel].
  apply andb_true_iff in Hchk as [Hchk Hpos].
  apply andb_true_iff in Hchk as [Hchk Hact].
  apply andb_true_iff in Hchk as [Hchk Hinp].
  apply andb_true_iff in Hchk as [Hsu_b Hcomp].
  assert (Hsu : co_su co = Struct) by (destruct (co_su co); [reflexivity | discriminate Hsu_b]).
  assert (Hco_prog : (prog_comp_env mario_actions_moving.prog) ! mario_actions_moving._MarioState = Some co)
    by (rewrite <- MOV_CE_eq; exact Hco).
  assert (Hcomp_prog : complete_members (prog_comp_env mario_actions_moving.prog) (co_members co) = true)
    by (rewrite <- MOV_CE_eq; exact Hcomp).
  pose proof (JRBLinkCore.linkorder_genv_cenv_extends lp mario_actions_moving.prog
                mario_actions_moving._MarioState co Hlo Hco_prog) as Hco_lp.
  exists co.
  split; [exact Hco_lp |].
  split; [exact Hsu |].
  repeat split;
    (rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp mario_actions_moving.prog _ (co_members co) Hlo Hcomp_prog);
     rewrite <- MOV_CE_eq;
     eapply OpSwimAndWalkCaps.check_ms_field_offset_sound; [exact Hco | assumption]).
Qed.

(** **LINKED-CORE PRESERVATION THEOREM (`linked_core_preserves_moving_handlers`)**:
    In ANY `JRBLinkCore.jrb_linked_core lp`, `mario_actions_moving.prog` is linked,
    `cenv_has_moving_full (genv_cenv (globalenv lp))` holds, and all 13 core
    Class 3 moving/slide functions resolve to their exact CompCert `Internal` ASTs! *)
Theorem linked_core_preserves_moving_handlers :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    linkorder mario_actions_moving.prog lp /\
    cenv_has_moving_full (genv_cenv (globalenv lp)) /\
    JRBLinkCore.resolves_lp lp mario_actions_moving._mario_execute_moving_action
      (Internal mario_actions_moving.f_mario_execute_moving_action) /\
    JRBLinkCore.resolves_lp lp mario_actions_moving._check_common_moving_cancels
      (Internal mario_actions_moving.f_check_common_moving_cancels) /\
    JRBLinkCore.resolves_lp lp mario_actions_moving._update_sliding_angle
      (Internal mario_actions_moving.f_update_sliding_angle) /\
    JRBLinkCore.resolves_lp lp mario_actions_moving._update_sliding
      (Internal mario_actions_moving.f_update_sliding) /\
    JRBLinkCore.resolves_lp lp mario_actions_moving._common_slide_action
      (Internal mario_actions_moving.f_common_slide_action) /\
    JRBLinkCore.resolves_lp lp mario_actions_moving._act_walking
      (Internal mario_actions_moving.f_act_walking) /\
    JRBLinkCore.resolves_lp lp mario_actions_moving._act_decelerating
      (Internal mario_actions_moving.f_act_decelerating) /\
    JRBLinkCore.resolves_lp lp mario_actions_moving._act_braking
      (Internal mario_actions_moving.f_act_braking) /\
    JRBLinkCore.resolves_lp lp mario_actions_moving._act_turning_around
      (Internal mario_actions_moving.f_act_turning_around) /\
    JRBLinkCore.resolves_lp lp mario_actions_moving._act_butt_slide
      (Internal mario_actions_moving.f_act_butt_slide) /\
    JRBLinkCore.resolves_lp lp mario_actions_moving._act_stomach_slide
      (Internal mario_actions_moving.f_act_stomach_slide) /\
    JRBLinkCore.resolves_lp lp mario_actions_moving._act_dive_slide
      (Internal mario_actions_moving.f_act_dive_slide) /\
    JRBLinkCore.resolves_lp lp mario_actions_moving._act_move_punching
      (Internal mario_actions_moving.f_act_move_punching).
Proof.
  intros lp Hcore.
  pose proof (JRBLinkCore.jrb_core_LO_moving lp Hcore) as Hlo.
  split; [exact Hlo |].
  split; [exact (jrb_linked_core_has_moving_full_cenv lp Hcore) |].
  repeat split;
    (eapply SymbolicLinking.linkorder_resolves_funct;
     [ exact Hlo | vm_compute; reflexivity ]).
Qed.

Theorem op_moving_handlers_linked_core_inhabited :
  exists lp, JRBLinkCore.jrb_linked_core lp.
Proof. exact JRBLinkCore.jrb_linked_core_inhabited. Qed.

(* ======================================================================= *)
(* 2. Operational `ClightBigstep` Proof on `act_move_punching`'s           *)
(*    `INPUT_A_DOWN` -> `ACT_JUMP_KICK` Gate (Always Skips Under 0xA!)     *)
(* ======================================================================= *)

Definition s_move_punching_jk_gate : statement :=
  match mario_actions_moving.f_act_move_punching.(fn_body) with
  | Ssequence _ (Ssequence s _) => s
  | _ => Sskip
  end.

Lemma s_move_punching_jk_gate_pinned :
  sub_stmt s_move_punching_jk_gate mario_actions_moving.f_act_move_punching.(fn_body).
Proof.
  unfold s_move_punching_jk_gate.
  apply sub_seq_r, sub_seq_l, sub_refl.
Qed.

(** Helper: load `u16` field at offset `ofs` from `m` (`Vptr bm Ptrofs.zero`). *)
Lemma eval_mario_u16_field : forall ge le m bm fid ofs v0 v,
    (exists co,
        (genv_cenv ge) ! mario_actions_moving._MarioState = Some co /\
        co_su co = Struct /\
        field_offset (genv_cenv ge) fid (co_members co) = OK (ofs, Full)) ->
    0 <= ofs <= Ptrofs.max_unsigned ->
    le ! mario_actions_moving._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mint16unsigned m bm ofs = Some (Vint v0) ->
    eval_expr ge empty_env le m
      (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr)))
                 (Tstruct mario_actions_moving._MarioState noattr)) fid tushort) v ->
    v = Vint v0.
Proof.
  intros ge le m bm fid ofs v0 v (co & Hco & Hsu & Hfo) Hofs Hle Hld He.
  inv He.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; clean_typeof end.
  match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end.
  match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar mario_actions_moving._m _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  repeat match goal with
  | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
  | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
  end.
  inv_deref_any.
  rewrite (mov_ptrofs_zero_add _ Hofs) in *.
  rewrite Hld in *. match goal with E : Some (Vint v0) = Some _ |- _ => injection E as <- end.
  reflexivity.
Qed.

(** Helper: load `f32` field at offset `ofs` from `m` (`Vptr bm Ptrofs.zero`). *)
Lemma eval_mario_f32_field : forall ge le m bm fid ofs v0 v,
    (exists co,
        (genv_cenv ge) ! mario_actions_moving._MarioState = Some co /\
        co_su co = Struct /\
        field_offset (genv_cenv ge) fid (co_members co) = OK (ofs, Full)) ->
    0 <= ofs <= Ptrofs.max_unsigned ->
    le ! mario_actions_moving._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mfloat32 m bm ofs = Some (Vsingle v0) ->
    eval_expr ge empty_env le m
      (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr)))
                 (Tstruct mario_actions_moving._MarioState noattr)) fid tfloat) v ->
    v = Vsingle v0.
Proof.
  intros ge le m bm fid ofs v0 v (co & Hco & Hsu & Hfo) Hofs Hle Hld He.
  inv He.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; clean_typeof end.
  match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end.
  match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar mario_actions_moving._m _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  repeat match goal with
  | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
  | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
  end.
  inv_deref_any.
  rewrite (mov_ptrofs_zero_add _ Hofs) in *.
  rewrite Hld in *. match goal with E : Some (Vsingle v0) = Some _ |- _ => injection E as <- end.
  reflexivity.
Qed.

(** **OPERATIONAL `ClightBigstep` THEOREM 2 (`op_act_move_punching_0xA_skips_jump_kick`)**:
    In ANY linked program `ge` satisfying `cenv_has_moving_full (genv_cenv ge)`,
    whenever `m->input & INPUT_A_DOWN (128) == 0` (guaranteed for hardware 0xA
    via `OpLevelLoop.op_A_button_gate_skips_when_A_zero`), executing
    `s_move_punching_jk_gate` inside `mario_actions_moving.f_act_move_punching`
    ALWAYS sets `_t'4 = 0`, skips the `set_mario_action(m, ACT_JUMP_KICK, 0)`
    call, and terminates with **`tr = E0 /\ m' = m /\ out = Out_normal`**! *)
Theorem op_act_move_punching_0xA_skips_jump_kick :
  forall ge le m bm act_state inp tr le' m' out,
    cenv_has_moving_full (genv_cenv ge) ->
    le ! mario_actions_moving._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mint16unsigned m bm MOV_MS_ACTSTATE_OFF = Some (Vint act_state) ->
    Mem.load Mint16unsigned m bm MOV_MS_INPUT_OFF = Some (Vint inp) ->
    Int.and inp (Int.repr c_INPUT_A_DOWN) = Int.zero ->
    exec_stmt function_entry2 ge empty_env le m s_move_punching_jk_gate tr le' m' out ->
    tr = E0 /\ m' = m /\ out = Out_normal.
Proof.
  intros ge le m bm act_state inp tr le' m' out Hce Hle Has Hinp HnoA Hexec.
  destruct Hce as (co & Hco & Hsu & Hfo_inp & Hfo_as & _).
  cbv [s_move_punching_jk_gate mario_actions_moving.f_act_move_punching fn_body] in Hexec.
  inv Hexec.
  - (* Normal sequence: first evaluates _t'4, then if (_t'4) ... else Sskip *)
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_actions_moving._t'10 _) _) _ _ _ _ |- _ =>
      inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_actions_moving._t'10 _) _ _ _ _ |- _ => inv Hs end.
    lazymatch goal with He : eval_expr _ _ _ _ (Efield _ mario_actions_moving._actionState _) _ |- _ =>
      pose proof (eval_mario_u16_field _ _ _ bm mario_actions_moving._actionState MOV_MS_ACTSTATE_OFF act_state _
                    (ex_intro _ co (conj Hco (conj Hsu Hfo_as)))
                    ltac:(unfold MOV_MS_ACTSTATE_OFF; rewrite mov_ptrofs_max_unsigned; lia)
                    Hle Has He) as Hval; rewrite Hval in *; clear Hval; clear He end.
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oeq _ _ _) _ _) _ _ _ _ |- _ => inv Hi end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _ |- _ =>
      inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'10 _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    resolve_temp_lookup.
    match goal with H0 : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
      inv H0; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Heq : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Heq; rewrite mov_sem_eq_tushort_tint in Heq; injection Heq as <- end.
    match goal with Hb : bool_val _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hb; rewrite mov_bool_val_of_bool in Hb by reflexivity; injection Hb; intros; subst end.
    (* Both branches of `actionState == 0` set `_t'4 = 0`! *)
    lazymatch goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b end.
    + (* actionState == 0 -> check m->input & 128 == 0 *)
      match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_actions_moving._t'11 _) _) _ _ _ _ |- _ =>
        inv Hseq; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_actions_moving._t'11 _) _ _ _ _ |- _ => inv Hs end.
      assert (Hle1 : (PTree.set mario_actions_moving._t'10 (Vint act_state) le) ! mario_actions_moving._m = Some (Vptr bm Ptrofs.zero))
        by (rewrite PTree.gso by fast_id_neq; exact Hle).
      match goal with He : eval_expr _ _ _ _ (Efield _ mario_actions_moving._input _) _ |- _ =>
        pose proof (eval_mario_u16_field _ _ _ bm mario_actions_moving._input MOV_MS_INPUT_OFF inp _
                      (ex_intro _ co (conj Hco (conj Hsu Hfo_inp)))
                      ltac:(unfold MOV_MS_INPUT_OFF; rewrite mov_ptrofs_max_unsigned; lia)
                      Hle1 Hinp He) as Hval; rewrite Hval in *; clear Hval; clear He end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_actions_moving._t'4 _) _ _ _ _ |- _ => inv Hs end.
      match goal with He : eval_expr _ _ _ _ (Ecast _ tbool) _ |- _ =>
        inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with Ha : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ =>
        inv Ha; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'11 _) _ |- _ =>
        inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      resolve_temp_lookup.
      match goal with H128 : eval_expr _ _ _ _ (Econst_int (Int.repr 128) _) _ |- _ =>
        inv H128; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with Hand : sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hand; rewrite mov_sem_and_tushort_tint in Hand; injection Hand as <- end.
      match goal with Hc : sem_cast _ _ tbool _ = Some _ |- _ =>
        cbn [typeof] in Hc; rewrite mov_sem_cast_tint_tbool in Hc; injection Hc as <- end.
      unfold c_INPUT_A_DOWN in HnoA. rewrite HnoA, Int.eq_true in *.
      (* Now outer if (_t'4) sees Vint Int.zero -> Sskip! *)
      match goal with Hi2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar mario_actions_moving._t'4 _) _ Sskip) _ _ _ _ |- _ => inv Hi2 end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'4 _) _ |- _ =>
        inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      resolve_temp_lookup.
      match goal with Hb : bool_val (Vint Int.zero) _ _ = Some _ |- _ =>
        cbn [typeof] in Hb; rewrite mov_bool_val_int_zero in Hb; injection Hb; intros; subst end.
      match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
      exact (conj eq_refl (conj eq_refl eq_refl)).
    + (* actionState <> 0 -> _t'4 = 0 -> Sskip! *)
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_actions_moving._t'4 _) _ _ _ _ |- _ => inv Hs end.
      match goal with H0 : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
        inv H0; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with Hi2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar mario_actions_moving._t'4 _) _ Sskip) _ _ _ _ |- _ => inv Hi2 end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'4 _) _ |- _ =>
        inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      resolve_temp_lookup.
      change (Int.repr 0) with Int.zero in *.
      match goal with Hb : bool_val (Vint Int.zero) _ _ = Some _ |- _ =>
        cbn [typeof] in Hb; rewrite mov_bool_val_int_zero in Hb; injection Hb; intros; subst end.
      match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
      exact (conj eq_refl (conj eq_refl eq_refl)).
  - (* Abrupt exit in first part of sequence — impossible since it only runs Sset/Sifthenelse(Sset) *)
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_actions_moving._t'10 _) _) _ _ _ _ |- _ =>
      inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end.
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oeq _ _ _) _ _) _ _ _ _ |- _ => inv Hi end.
    lazymatch goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b end.
    + match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_actions_moving._t'11 _) _) _ _ _ _ |- _ =>
        inv Hseq; [ match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end
                  | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end.
    + match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end.
Qed.

Theorem linked_act_move_punching_0xA_skips_jump_kick :
  forall lp le m bm act_state inp tr le' m' out,
    JRBLinkCore.jrb_linked_core lp ->
    le ! mario_actions_moving._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mint16unsigned m bm MOV_MS_ACTSTATE_OFF = Some (Vint act_state) ->
    Mem.load Mint16unsigned m bm MOV_MS_INPUT_OFF = Some (Vint inp) ->
    Int.and inp (Int.repr c_INPUT_A_DOWN) = Int.zero ->
    exec_stmt function_entry2 (globalenv lp) empty_env le m s_move_punching_jk_gate tr le' m' out ->
    tr = E0 /\ m' = m /\ out = Out_normal.
Proof.
  intros lp le m bm act_state inp tr le' m' out Hcore.
  exact (op_act_move_punching_0xA_skips_jump_kick (globalenv lp) le m bm act_state inp tr le' m' out
           (jrb_linked_core_has_moving_full_cenv lp Hcore)).
Qed.

(* ======================================================================= *)
(* 3. Operational `ClightBigstep` Proofs on `update_sliding_angle`         *)
(*    (`100.0f` Slide Rescale Clamp & `-1.0f` Backward Sign-Flip)          *)
(* ======================================================================= *)

Definition s_slide_clamp_100 : statement :=
  (Ssequence
    (Sset mario_actions_moving._t'15
      (Efield
        (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr)))
          (Tstruct mario_actions_moving._MarioState noattr))
        mario_actions_moving._forwardVel tfloat))
    (Sifthenelse (Ebinop Ogt (Etempvar mario_actions_moving._t'15 tfloat)
                   (Econst_single f32_100 tfloat) tint)
      (Ssequence
        (Ssequence
          (Sset mario_actions_moving._t'18
            (Efield
              (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr)))
                (Tstruct mario_actions_moving._MarioState noattr))
              mario_actions_moving._slideVelX tfloat))
          (Ssequence
            (Sset mario_actions_moving._t'19
              (Efield
                (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr)))
                  (Tstruct mario_actions_moving._MarioState noattr))
                mario_actions_moving._forwardVel tfloat))
            (Sassign
              (Efield
                (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr)))
                  (Tstruct mario_actions_moving._MarioState noattr))
                mario_actions_moving._slideVelX tfloat)
              (Ebinop Odiv
                (Ebinop Omul (Etempvar mario_actions_moving._t'18 tfloat)
                  (Econst_single f32_100 tfloat) tfloat)
                (Etempvar mario_actions_moving._t'19 tfloat) tfloat))))
        (Ssequence
          (Sset mario_actions_moving._t'16
            (Efield
              (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr)))
                (Tstruct mario_actions_moving._MarioState noattr))
              mario_actions_moving._slideVelZ tfloat))
          (Ssequence
            (Sset mario_actions_moving._t'17
              (Efield
                (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr)))
                  (Tstruct mario_actions_moving._MarioState noattr))
                mario_actions_moving._forwardVel tfloat))
            (Sassign
              (Efield
                (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr)))
                  (Tstruct mario_actions_moving._MarioState noattr))
                mario_actions_moving._slideVelZ tfloat)
              (Ebinop Odiv
                (Ebinop Omul (Etempvar mario_actions_moving._t'16 tfloat)
                  (Econst_single f32_100 tfloat) tfloat)
                (Etempvar mario_actions_moving._t'17 tfloat) tfloat)))))
      Sskip)).

Definition s_slide_sign_flip : statement :=
  (Ssequence
    (Sifthenelse (Ebinop Olt (Etempvar mario_actions_moving._newFacingDYaw tint)
                   (Eunop Oneg (Econst_int (Int.repr 16384) tint) tint) tint)
      (Sset mario_actions_moving._t'13 (Econst_int (Int.repr 1) tint))
      (Sset mario_actions_moving._t'13
        (Ecast
          (Ebinop Ogt (Etempvar mario_actions_moving._newFacingDYaw tint)
            (Econst_int (Int.repr 16384) tint) tint) tbool)))
    (Sifthenelse (Etempvar mario_actions_moving._t'13 tint)
      (Ssequence
        (Sset mario_actions_moving._t'14
          (Efield
            (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr)))
              (Tstruct mario_actions_moving._MarioState noattr))
            mario_actions_moving._forwardVel tfloat))
        (Sassign
          (Efield
            (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr)))
              (Tstruct mario_actions_moving._MarioState noattr))
            mario_actions_moving._forwardVel tfloat)
          (Ebinop Omul (Etempvar mario_actions_moving._t'14 tfloat)
            (Eunop Oneg (Econst_single f32_1 tfloat) tfloat) tfloat)))
      Sskip)).

(** Helper: verify `Sassign` on a `MarioState` `f32` field writes ONLY `bm@[ofs..ofs+4)`. *)
Lemma exec_assign_mario_f32_field : forall ge le m bm fid ofs e_rhs v_rhs tr le' m' out,
    (exists co,
        (genv_cenv ge) ! mario_actions_moving._MarioState = Some co /\
        co_su co = Struct /\
        field_offset (genv_cenv ge) fid (co_members co) = OK (ofs, Full)) ->
    0 <= ofs <= Ptrofs.max_unsigned ->
    le ! mario_actions_moving._m = Some (Vptr bm Ptrofs.zero) ->
    (forall v, eval_expr ge empty_env le m e_rhs v -> v = Vsingle v_rhs) ->
    typeof e_rhs = tfloat ->
    exec_stmt function_entry2 ge empty_env le m
      (Sassign
        (Efield (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr)))
                   (Tstruct mario_actions_moving._MarioState noattr)) fid tfloat)
        e_rhs) tr le' m' out ->
    tr = E0 /\ le' = le /\ out = Out_normal /\
    Mem.store Mfloat32 m bm ofs (Vsingle v_rhs) = Some m' /\
    Mem.unchanged_on (fun b o => b <> bm \/ o < ofs \/ o >= ofs + 4) m m'.
Proof.
  intros ge le m bm fid ofs e_rhs v_rhs tr le' m' out (co & Hco & Hsu & Hfo) Hofs Hle Hrhs Hty Hexec.
  inv Hexec.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; clean_typeof end.
  match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end.
  match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar mario_actions_moving._m _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  repeat match goal with
  | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
  | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
  end.
  match goal with He_r : eval_expr _ _ _ _ e_rhs _ |- _ =>
    pose proof (Hrhs _ He_r) as Hval; rewrite Hval in *; clear Hval; clear He_r end.
  match goal with Hc : sem_cast (Vsingle v_rhs) (typeof e_rhs) _ _ = Some _ |- _ =>
    rewrite Hty in Hc; cbn [typeof] in Hc; rewrite mov_sem_cast_tfloat_tfloat in Hc; injection Hc as <- end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv_assign Ha end.
  rewrite (mov_ptrofs_zero_add _ Hofs) in *.
  match goal with Hst : Mem.store Mfloat32 m ?b ?o (Vsingle v_rhs) = Some m' |- _ =>
    assert (Hunc : Mem.unchanged_on (fun b0 o0 => b0 <> b \/ o0 < o \/ o0 >= o + 4) m m')
      by (eapply Mem.store_unchanged_on; [exact Hst | intros i Hi [Hne | [Hlo | Hhi]];
          cbn [size_chunk] in Hi; try contradiction; lia]);
    exact (conj eq_refl (conj eq_refl (conj eq_refl (conj Hst Hunc)))) end.
Qed.

(** Structurally pin `s_slide_clamp_100` and `s_slide_sign_flip` inside
    `mario_actions_moving.f_update_sliding_angle`! *)
Lemma s_update_sliding_angle_parts_pinned :
  sub_stmt s_slide_clamp_100 mario_actions_moving.f_update_sliding_angle.(fn_body) /\
  sub_stmt s_slide_sign_flip mario_actions_moving.f_update_sliding_angle.(fn_body).
Proof.
  cbv [mario_actions_moving.f_update_sliding_angle fn_body].
  split.
  - unfold s_slide_clamp_100, f32_100.
    repeat first [ apply sub_refl | apply sub_seq_l; apply sub_refl | apply sub_seq_r ].
  - unfold s_slide_sign_flip, f32_1.
    repeat first [ apply sub_refl | apply sub_seq_r ].
Qed.

(** **OPERATIONAL `ClightBigstep` THEOREM 3a (`op_update_sliding_angle_clamp_100`)**:
    On `s_slide_clamp_100` inside `mario_actions_moving.f_update_sliding_angle`:
    - Always `tr = E0 /\ out = Out_normal`;
    - Preserves EVERY byte outside `bm@[88..96)` (`slideVelX`, `slideVelZ`);
    - When `m->forwardVel <= 100.0f` (`Float32.cmp Cgt fv f32_100 = false`): `m' = m`;
    - When `m->forwardVel > 100.0f` (`Float32.cmp Cgt fv f32_100 = true`):
      rescales `m->slideVelX := sx * 100.0f / fv` and `m->slideVelZ := sz * 100.0f / fv`! *)
Theorem op_update_sliding_angle_clamp_100 :
  forall ge le m bm fv sx sz tr le' m' out,
    cenv_has_moving_full (genv_cenv ge) ->
    le ! mario_actions_moving._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mfloat32 m bm MOV_MS_FVEL_OFF = Some (Vsingle fv) ->
    Mem.load Mfloat32 m bm MOV_MS_SLIDEVELX_OFF = Some (Vsingle sx) ->
    Mem.load Mfloat32 m bm MOV_MS_SLIDEVELZ_OFF = Some (Vsingle sz) ->
    exec_stmt function_entry2 ge empty_env le m s_slide_clamp_100 tr le' m' out ->
    tr = E0 /\ out = Out_normal /\
    Mem.unchanged_on (fun b o => b <> bm \/ o < MOV_MS_SLIDEVELX_OFF \/ o >= MOV_MS_SLIDEVELZ_OFF + 4) m m' /\
    (Float32.cmp Cgt fv f32_100 = false -> m' = m) /\
    (Float32.cmp Cgt fv f32_100 = true ->
       Mem.load Mfloat32 m' bm MOV_MS_SLIDEVELX_OFF = Some (Vsingle (Float32.div (Float32.mul sx f32_100) fv)) /\
       Mem.load Mfloat32 m' bm MOV_MS_SLIDEVELZ_OFF = Some (Vsingle (Float32.div (Float32.mul sz f32_100) fv))).
Proof.
  intros ge le m bm fv sx sz tr le' m' out Hce Hle Hfv Hsx Hsz Hexec.
  destruct Hce as (co & Hco & Hsu & _ & _ & _ & _ & Hfo_fv & Hfo_sx & Hfo_sz & _).
  unfold s_slide_clamp_100 in Hexec.
  inv Hexec; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_actions_moving._t'15 _) _ _ _ _ |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Efield _ mario_actions_moving._forwardVel _) _ |- _ =>
    pose proof (eval_mario_f32_field _ _ _ bm mario_actions_moving._forwardVel MOV_MS_FVEL_OFF fv _
                  (ex_intro _ co (conj Hco (conj Hsu Hfo_fv)))
                  ltac:(unfold MOV_MS_FVEL_OFF; rewrite mov_ptrofs_max_unsigned; lia)
                  Hle Hfv He) as Hval; rewrite Hval in *; clear Hval; clear He end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ => inv Hi end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Ogt _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'15 _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  resolve_temp_lookup.
  match goal with Hc : eval_expr _ _ _ _ (Econst_single f32_100 _) _ |- _ =>
    inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hgt : sem_binary_operation _ Ogt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hgt; rewrite mov_sem_gt_tfloat_tfloat in Hgt; injection Hgt as <- end.
  match goal with Hb : bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hb; rewrite mov_bool_val_of_bool in Hb by reflexivity; injection Hb; intros; subst end.
  destruct (Float32.cmp Cgt fv f32_100) eqn:Egt; cbv iota in *.
  - (* fv > 100.0f: rescale slideVelX and slideVelZ *)
    lazymatch goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset mario_actions_moving._t'18 _) _) _) _ _ _ _ |- _ =>
      inv Hseq; [ |
        lazymatch goal with Hn : ?o <> Out_normal, H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_actions_moving._t'18 _) _) _ _ _ ?o |- _ =>
          inv H1;
          [ lazymatch goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_actions_moving._t'19 _) _) _ _ _ ?o |- _ =>
              inv H2;
              [ lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ ?o |- _ => inv Ha; congruence end
              | lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ ?o |- _ => inv Hs; congruence end ] end
          | lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ ?o |- _ => inv Hs; congruence end ] end ] end.
    (* First assignment: slideVelX *)
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_actions_moving._t'18 _) _) _ _ _ _ |- _ =>
      inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_actions_moving._t'18 _) _ _ _ _ |- _ => inv Hs end.
    assert (Hle1 : (PTree.set mario_actions_moving._t'15 (Vsingle fv) le) ! mario_actions_moving._m = Some (Vptr bm Ptrofs.zero))
      by (rewrite PTree.gso by fast_id_neq; exact Hle).
    match goal with He : eval_expr _ _ _ _ (Efield _ mario_actions_moving._slideVelX _) _ |- _ =>
      pose proof (eval_mario_f32_field _ _ _ bm mario_actions_moving._slideVelX MOV_MS_SLIDEVELX_OFF sx _
                    (ex_intro _ co (conj Hco (conj Hsu Hfo_sx)))
                    ltac:(unfold MOV_MS_SLIDEVELX_OFF; rewrite mov_ptrofs_max_unsigned; lia)
                    Hle1 Hsx He) as Hval; rewrite Hval in *; clear Hval; clear He end.
    match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_actions_moving._t'19 _) _) _ _ _ _ |- _ =>
      inv H2; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_actions_moving._t'19 _) _ _ _ _ |- _ => inv Hs end.
    assert (Hle2 : (PTree.set mario_actions_moving._t'18 (Vsingle sx) (PTree.set mario_actions_moving._t'15 (Vsingle fv) le)) ! mario_actions_moving._m = Some (Vptr bm Ptrofs.zero))
      by (repeat (rewrite PTree.gso by fast_id_neq); exact Hle).
    match goal with He : eval_expr _ _ _ _ (Efield _ mario_actions_moving._forwardVel _) _ |- _ =>
      pose proof (eval_mario_f32_field _ _ _ bm mario_actions_moving._forwardVel MOV_MS_FVEL_OFF fv _
                    (ex_intro _ co (conj Hco (conj Hsu Hfo_fv)))
                    ltac:(unfold MOV_MS_FVEL_OFF; rewrite mov_ptrofs_max_unsigned; lia)
                    Hle2 Hfv He) as Hval; rewrite Hval in *; clear Hval; clear He end.
    lazymatch goal with Ha : exec_stmt _ _ _ ?le_ax ?m_in (Sassign (Efield _ mario_actions_moving._slideVelX _) _) _ _ ?m_ax _ |- _ =>
      eapply (exec_assign_mario_f32_field _ _ _ bm mario_actions_moving._slideVelX MOV_MS_SLIDEVELX_OFF _
                (Float32.div (Float32.mul sx f32_100) fv)) in Ha;
      [ destruct Ha as (Htx & Hlex & _ & Hst_x & Hunc_x); subst
      | exact (ex_intro _ co (conj Hco (conj Hsu Hfo_sx)))
      | unfold MOV_MS_SLIDEVELX_OFF; rewrite mov_ptrofs_max_unsigned; lia
      | repeat (rewrite PTree.gso by fast_id_neq); exact Hle
      | intros v_e He_r;
        inv He_r; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
        match goal with Hm : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
          inv Hm; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
        match goal with Ht : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'18 _) _ |- _ =>
          inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
        resolve_temp_lookup;
        match goal with Hc : eval_expr _ _ _ _ (Econst_single f32_100 _) _ |- _ =>
          inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
        match goal with Ht : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'19 _) _ |- _ =>
          inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
        resolve_temp_lookup;
        match goal with Hm : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ =>
          cbn [typeof] in Hm; rewrite mov_sem_mul_tfloat_tfloat in Hm; injection Hm; intros; subst end;
        match goal with Hd : sem_binary_operation _ Odiv _ _ _ _ _ = Some _ |- _ =>
          cbn [typeof] in Hd; rewrite mov_sem_div_tfloat_tfloat in Hd; injection Hd; intros; subst end;
        reflexivity
      | reflexivity ] end.
    (* Preserve forwardVel and slideVelZ loads across store to slideVelX@88 *)
    match goal with Hst_x : Mem.store Mfloat32 _ bm MOV_MS_SLIDEVELX_OFF _ = Some ?m_ax |- _ =>
      assert (Hfv_ax : Mem.load Mfloat32 m_ax bm MOV_MS_FVEL_OFF = Some (Vsingle fv))
        by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_x)
              by (right; left; unfold MOV_MS_FVEL_OFF, MOV_MS_SLIDEVELX_OFF; cbn; lia); exact Hfv);
      assert (Hsz_ax : Mem.load Mfloat32 m_ax bm MOV_MS_SLIDEVELZ_OFF = Some (Vsingle sz))
        by (rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_x)
              by (right; right; unfold MOV_MS_SLIDEVELX_OFF, MOV_MS_SLIDEVELZ_OFF; cbn; lia); exact Hsz) end.
    (* Second assignment: slideVelZ *)
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_actions_moving._t'16 _) _) _ _ _ _ |- _ =>
      inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_actions_moving._t'16 _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ ?le_cur ?m_cur (Efield _ mario_actions_moving._slideVelZ _) _ |- _ =>
      pose proof (eval_mario_f32_field ge le_cur m_cur bm mario_actions_moving._slideVelZ MOV_MS_SLIDEVELZ_OFF sz _
                    (ex_intro _ co (conj Hco (conj Hsu Hfo_sz)))
                    ltac:(unfold MOV_MS_SLIDEVELZ_OFF; rewrite mov_ptrofs_max_unsigned; lia)
                    ltac:(repeat (rewrite PTree.gso by fast_id_neq); exact Hle)
                    Hsz_ax He) as Hval; rewrite Hval in *; clear Hval; clear He end.
    match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_actions_moving._t'17 _) _) _ _ _ _ |- _ =>
      inv H2; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_actions_moving._t'17 _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ ?le_cur ?m_cur (Efield _ mario_actions_moving._forwardVel _) _ |- _ =>
      pose proof (eval_mario_f32_field ge le_cur m_cur bm mario_actions_moving._forwardVel MOV_MS_FVEL_OFF fv _
                    (ex_intro _ co (conj Hco (conj Hsu Hfo_fv)))
                    ltac:(unfold MOV_MS_FVEL_OFF; rewrite mov_ptrofs_max_unsigned; lia)
                    ltac:(repeat (rewrite PTree.gso by fast_id_neq); exact Hle)
                    Hfv_ax He) as Hval; rewrite Hval in *; clear Hval; clear He end.
    lazymatch goal with Ha : exec_stmt _ _ _ ?le_az _ (Sassign (Efield _ mario_actions_moving._slideVelZ _) _) _ _ _ _ |- _ =>
      eapply (exec_assign_mario_f32_field _ _ _ bm mario_actions_moving._slideVelZ MOV_MS_SLIDEVELZ_OFF _
                (Float32.div (Float32.mul sz f32_100) fv)) in Ha;
      [ destruct Ha as (Htz & Hlez & Houtz & Hst_z & Hunc_z); subst
      | exact (ex_intro _ co (conj Hco (conj Hsu Hfo_sz)))
      | unfold MOV_MS_SLIDEVELZ_OFF; rewrite mov_ptrofs_max_unsigned; lia
      | repeat (rewrite PTree.gso by fast_id_neq); exact Hle
      | intros v_e He_r;
        inv He_r; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
        match goal with Hm : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
          inv Hm; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
        match goal with Ht : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'16 _) _ |- _ =>
          inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
        resolve_temp_lookup;
        match goal with Hc : eval_expr _ _ _ _ (Econst_single f32_100 _) _ |- _ =>
          inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
        match goal with Ht : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'17 _) _ |- _ =>
          inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
        resolve_temp_lookup;
        match goal with Hm : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ =>
          cbn [typeof] in Hm; rewrite mov_sem_mul_tfloat_tfloat in Hm; injection Hm; intros; subst end;
        match goal with Hd : sem_binary_operation _ Odiv _ _ _ _ _ = Some _ |- _ =>
          cbn [typeof] in Hd; rewrite mov_sem_div_tfloat_tfloat in Hd; injection Hd; intros; subst end;
        reflexivity
      | reflexivity ] end.
    split; [reflexivity |].
    split; [reflexivity |].
    split.
    + eapply Mem.unchanged_on_trans.
      * eapply Mem.unchanged_on_implies; [exact Hunc_x | intros b o [Hne | [Hlo | Hhi]] _; unfold MOV_MS_SLIDEVELX_OFF, MOV_MS_SLIDEVELZ_OFF in *; lia].
      * eapply Mem.unchanged_on_implies; [exact Hunc_z | intros b o [Hne | [Hlo | Hhi]] _; unfold MOV_MS_SLIDEVELX_OFF, MOV_MS_SLIDEVELZ_OFF in *; lia].
    + split; [intro H; discriminate H |].
      intros _. split.
      * rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_z) by (right; left; unfold MOV_MS_SLIDEVELX_OFF, MOV_MS_SLIDEVELZ_OFF; cbn; lia).
        rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_x). reflexivity.
      * rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_z). reflexivity.
  - (* fv <= 100.0f: Sskip -> m' = m *)
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    split; [reflexivity |].
    split; [reflexivity |].
    split; [apply Mem.unchanged_on_refl |].
    split; [intros _; reflexivity | intro H; discriminate H].
Qed.

(** **OPERATIONAL `ClightBigstep` THEOREM 3b (`op_update_sliding_angle_sign_flip_bounds`)**:
    On `s_slide_sign_flip` inside `mario_actions_moving.f_update_sliding_angle`:
    - Always `tr = E0 /\ out = Out_normal`;
    - Preserves EVERY byte outside `bm@[84..88)` (`forwardVel@84`);
    - Sets `m->forwardVel` to `fv'` with `f32_fin fv'`, `|B2R fv'| = |B2R fv|`,
      and `|B2R fv| <= 100 -> (-100 <= B2R fv' <= 100)%R`! *)
Theorem op_update_sliding_angle_sign_flip_bounds :
  forall ge le m bm fv tr le' m' out,
    cenv_has_moving_full (genv_cenv ge) ->
    le ! mario_actions_moving._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mfloat32 m bm MOV_MS_FVEL_OFF = Some (Vsingle fv) ->
    f32_fin fv ->
    exec_stmt function_entry2 ge empty_env le m s_slide_sign_flip tr le' m' out ->
    tr = E0 /\ out = Out_normal /\
    Mem.unchanged_on (fun b o => b <> bm \/ o < MOV_MS_FVEL_OFF \/ o >= MOV_MS_FVEL_OFF + 4) m m' /\
    exists fv',
      Mem.load Mfloat32 m' bm MOV_MS_FVEL_OFF = Some (Vsingle fv') /\
      f32_fin fv' /\
      Rabs (f32_R fv') = Rabs (f32_R fv) /\
      ((Rabs (f32_R fv) <= 100)%R -> (-100 <= f32_R fv' <= 100)%R).
Proof.
  intros ge le m bm fv tr le' m' out Hce Hle Hfv Hffv Hexec.
  destruct Hce as (co & Hco & Hsu & _ & _ & _ & _ & Hfo_fv & _).
  unfold s_slide_sign_flip in Hexec.
  inv Hexec;
    [ | match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset _ _) (Sset _ _)) _ _ _ _ |- _ =>
        inv Hi; match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
          destruct b; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end end end ].
  match goal with Hi1 : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset mario_actions_moving._t'13 _) (Sset mario_actions_moving._t'13 _)) _ _ _ _ |- _ =>
    inv Hi1 end.
  lazymatch goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
    assert (Hpost : forall le_mid t2 m1,
              le_mid ! mario_actions_moving._m = Some (Vptr bm Ptrofs.zero) ->
              Mem.load Mfloat32 m1 bm MOV_MS_FVEL_OFF = Some (Vsingle fv) ->
              exec_stmt function_entry2 ge empty_env le_mid m1
                (Sifthenelse (Etempvar mario_actions_moving._t'13 tint)
                  (Ssequence
                    (Sset mario_actions_moving._t'14
                      (Efield
                        (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr)))
                          (Tstruct mario_actions_moving._MarioState noattr))
                        mario_actions_moving._forwardVel tfloat))
                    (Sassign
                      (Efield
                        (Ederef (Etempvar mario_actions_moving._m (tptr (Tstruct mario_actions_moving._MarioState noattr)))
                          (Tstruct mario_actions_moving._MarioState noattr))
                        mario_actions_moving._forwardVel tfloat)
                      (Ebinop Omul (Etempvar mario_actions_moving._t'14 tfloat)
                        (Eunop Oneg (Econst_single f32_1 tfloat) tfloat) tfloat)))
                  Sskip) t2 le' m' out ->
              E0 ** t2 = E0 /\ out = Out_normal /\
              Mem.unchanged_on (fun b0 o => b0 <> bm \/ o < MOV_MS_FVEL_OFF \/ o >= MOV_MS_FVEL_OFF + 4) m1 m' /\
              exists fv',
                Mem.load Mfloat32 m' bm MOV_MS_FVEL_OFF = Some (Vsingle fv') /\
                f32_fin fv' /\
                Rabs (f32_R fv') = Rabs (f32_R fv) /\
                ((Rabs (f32_R fv) <= 100)%R -> (-100 <= f32_R fv' <= 100)%R));
    [ | destruct b; cbv iota in *;
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_actions_moving._t'13 _) _ _ _ _ |- _ => inv Hs end;
        (eapply Hpost; [ | exact Hfv | eassumption ]; rewrite PTree.gso by fast_id_neq; exact Hle) ] end.
  clear Hle Hfv.
  intros le_mid t_mid m_mid Hle_mid Hfv Hif2.
  inv Hif2.
  lazymatch goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b; cbv iota in * end.
  - (* Flip sign: m->forwardVel *= -1.0f *)
    match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_actions_moving._t'14 _) _) _ _ _ _ |- _ =>
      inv Hseq; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_actions_moving._t'14 _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Efield _ mario_actions_moving._forwardVel _) _ |- _ =>
      pose proof (eval_mario_f32_field _ _ _ bm mario_actions_moving._forwardVel MOV_MS_FVEL_OFF fv _
                    (ex_intro _ co (conj Hco (conj Hsu Hfo_fv)))
                    ltac:(unfold MOV_MS_FVEL_OFF; rewrite mov_ptrofs_max_unsigned; lia)
                    Hle_mid Hfv He) as Hval; rewrite Hval in *; clear Hval; clear He end.
    lazymatch goal with Ha : exec_stmt _ _ _ ?le_a _ (Sassign (Efield _ mario_actions_moving._forwardVel _) _) _ _ _ _ |- _ =>
      eapply (exec_assign_mario_f32_field _ _ _ bm mario_actions_moving._forwardVel MOV_MS_FVEL_OFF _
                (Float32.mul fv (Float32.neg f32_1))) in Ha;
      [ destruct Ha as (Htfv & Hlefv & Houtfv & Hst_fv & Hunc_fv); subst
      | exact (ex_intro _ co (conj Hco (conj Hsu Hfo_fv)))
      | unfold MOV_MS_FVEL_OFF; rewrite mov_ptrofs_max_unsigned; lia
      | rewrite PTree.gso by fast_id_neq; exact Hle_mid
      | intros v_e He_r;
        inv He_r; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ];
        match goal with Ht : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'14 _) _ |- _ =>
          inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
        resolve_temp_lookup;
        match goal with Hu : eval_expr _ _ _ _ (Eunop Oneg _ _) _ |- _ =>
          inv Hu; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
        match goal with Hc : eval_expr _ _ _ _ (Econst_single f32_1 _) _ |- _ =>
          inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
        match goal with Hn : sem_unary_operation Oneg _ _ _ = Some _ |- _ =>
          cbn [typeof] in Hn; rewrite mov_sem_neg_tfloat in Hn; injection Hn; intros; subst end;
        match goal with Hm : sem_binary_operation _ Omul _ _ _ _ _ = Some _ |- _ =>
          cbn [typeof] in Hm; rewrite mov_sem_mul_tfloat_tfloat in Hm; injection Hm; intros; subst end;
        reflexivity
      | reflexivity ] end.
    destruct (f32_mul_neg1_exact fv Hffv) as (Hf_neg & Hr_neg & Habs_neg).
    refine (conj eq_refl (conj eq_refl (conj Hunc_fv _))).
    exists (Float32.mul fv (Float32.neg f32_1)).
    split; [rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_fv); reflexivity |].
    split; [exact Hf_neg |].
    split; [exact Habs_neg |].
    intro H100. apply Rabs_le_inv in H100. rewrite Hr_neg. lra.
  - (* No sign flip: Sskip -> m' = m *)
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    refine (conj eq_refl (conj eq_refl (conj (Mem.unchanged_on_refl _ _) _))).
    exists fv.
    split; [exact Hfv |].
    split; [exact Hffv |].
    split; [reflexivity |].
    intro H100. apply Rabs_le_inv in H100. lra.
Qed.

(* ======================================================================= *)
(* 4. Operational `ClightBigstep` Proof on `check_common_moving_cancels`   *)
(*    Water-Plunge Guard in the Dry Ocean Cave (`waterLevel = -11000`)     *)
(* ======================================================================= *)

Definition s_moving_water_plunge_guard : statement :=
  match mario_actions_moving.f_check_common_moving_cancels.(fn_body) with
  | Ssequence s _ => s
  | _ => Sskip
  end.

Lemma s_moving_water_plunge_guard_pinned :
  sub_stmt s_moving_water_plunge_guard mario_actions_moving.f_check_common_moving_cancels.(fn_body).
Proof.
  unfold s_moving_water_plunge_guard. apply sub_seq_l, sub_refl.
Qed.

(** **OPERATIONAL `ClightBigstep` THEOREM 4 (`op_check_common_moving_cancels_dry_cave_no_plunge`)**:
    In ANY linked program `ge` with `cenv_has_moving_full (genv_cenv ge)`,
    whenever `m->waterLevel = -11000` (operationally guaranteed across the dry
    Ocean Cave by `OpRegionPartition.op_find_water_level_dry_cave_neg11000`) and
    `m->pos[1] = py` is finite with `B2R py >= -4000`, `s_moving_water_plunge_guard`
    takes `Sskip` (`tr = E0 /\ m' = m /\ out = Out_normal`) — NEVER invoking
    `set_water_plunge_action`! *)
Theorem op_check_common_moving_cancels_dry_cave_no_plunge :
  forall ge le m bm py tr le' m' out,
    cenv_has_moving_full (genv_cenv ge) ->
    le ! mario_actions_moving._m = Some (Vptr bm Ptrofs.zero) ->
    Mem.load Mfloat32 m bm (MOV_MS_POS_OFF + 4) = Some (Vsingle py) ->
    Mem.load Mint16signed m bm MOV_MS_WATERLVL_OFF = Some (Vint (Int.repr (-11000))) ->
    f32_fin py ->
    (-4000 <= f32_R py)%R ->
    exec_stmt function_entry2 ge empty_env le m s_moving_water_plunge_guard tr le' m' out ->
    tr = E0 /\ m' = m /\ out = Out_normal.
Proof.
  intros ge le m bm py tr le' m' out Hce Hle Hpy Hwl Hfpy Hpy_ge Hexec.
  destruct Hce as (co & Hco & Hsu & _ & _ & Hfo_pos & _ & _ & _ & _ & Hfo_wl).
  cbv [s_moving_water_plunge_guard mario_actions_moving.f_check_common_moving_cancels fn_body] in Hexec.
  inv Hexec; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ].
  (* Step 1: _t'11 = m->pos[1] *)
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_actions_moving._t'11 _) _ _ _ _ |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd _ _ _) _) _ |- _ => inv He end.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef (Ebinop Oadd _ _ _) _) _ _ _ |- _ => inv Hl end.
  match goal with Ha : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv Ha; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hf : eval_expr _ _ _ _ (Efield _ mario_actions_moving._pos _) _ |- _ => inv Hf; inv_deref_any end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ mario_actions_moving._pos _) _ _ _ |- _ => inv Hl; clean_typeof end.
  match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end.
  match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar mario_actions_moving._m _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with H1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
    inv H1; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  repeat match goal with
  | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
  | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
  end.
  match goal with Ha : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Ha; rewrite mov_sem_add_array_tfloat_1 in Ha; injection Ha as <- end.
  inv_deref_any.
  rewrite Ptrofs.add_assoc in *.
  assert (Hsum64 : Ptrofs.add (Ptrofs.repr MOV_MS_POS_OFF) (Ptrofs.repr 4) = Ptrofs.repr (MOV_MS_POS_OFF + 4))
    by (vm_compute; reflexivity).
  rewrite Hsum64, (mov_ptrofs_zero_add (MOV_MS_POS_OFF + 4) ltac:(unfold MOV_MS_POS_OFF; rewrite mov_ptrofs_max_unsigned; lia)) in *.
  rewrite Hpy in *. match goal with E : Some (Vsingle py) = Some _ |- _ => injection E as <- end.
  (* Step 2: _t'12 = m->waterLevel *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset mario_actions_moving._t'12 _) _) _ _ _ _ |- _ =>
    inv Hseq; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario_actions_moving._t'12 _) _ _ _ _ |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Efield _ mario_actions_moving._waterLevel _) _ |- _ => inv He end.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ mario_actions_moving._waterLevel _) _ _ _ |- _ => inv Hl; clean_typeof end.
  match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end.
  match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar mario_actions_moving._m _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  rewrite PTree.gso in * by fast_id_neq.
  repeat match goal with
  | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
  | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
  end.
  inv_deref_any.
  rewrite (mov_ptrofs_zero_add MOV_MS_WATERLVL_OFF ltac:(unfold MOV_MS_WATERLVL_OFF; rewrite mov_ptrofs_max_unsigned; lia)) in *.
  rewrite Hwl in *. match goal with E : Some (Vint (Int.repr (-11000))) = Some _ |- _ => injection E as <- end.
  (* Step 3: if (py < -11000 - 100) ... else Sskip *)
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ => inv Hi end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'11 _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  resolve_temp_lookup.
  match goal with Hsub : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
    inv Hsub; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar mario_actions_moving._t'12 _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  resolve_temp_lookup.
  match goal with H100 : eval_expr _ _ _ _ (Econst_int (Int.repr 100) _) _ |- _ =>
    inv H100; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hs : sem_binary_operation _ Osub _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hs; rewrite mov_sem_sub_tshort_tint in Hs; injection Hs as <- end.
  match goal with Hlt : sem_binary_operation _ Olt _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hlt; rewrite mov_sem_lt_tfloat_tint in Hlt; injection Hlt as <- end.
  match goal with Hb : bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hb; rewrite mov_bool_val_of_bool in Hb by reflexivity; injection Hb; intros; subst end.
  rewrite (f32_ge_neg4000_not_lt_neg11100 py Hfpy Hpy_ge) in *.
  match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
  exact (conj eq_refl (conj eq_refl eq_refl)).
Qed.

(* ======================================================================= *)
(* 5. Exhaustive `vm_compute` Audit of ALL 10 Core Class 3 Handlers +      *)
(*    Operational Dry-Cave Floor-Height Composition                        *)
(* ======================================================================= *)

Fixpoint expr_has_id (id : ident) (e : expr) : bool :=
  match e with
  | Evar x _ => Pos.eqb x id
  | Etempvar x _ => Pos.eqb x id
  | Ederef e1 _ => expr_has_id id e1
  | Eaddrof e1 _ => expr_has_id id e1
  | Eunop _ e1 _ => expr_has_id id e1
  | Ebinop _ e1 e2 _ => expr_has_id id e1 || expr_has_id id e2
  | Ecast e1 _ => expr_has_id id e1
  | Efield e1 _ _ => expr_has_id id e1
  | _ => false
  end.

Fixpoint stmt_has_id (id : ident) (s : statement) : bool :=
  match s with
  | Sassign e1 e2 => expr_has_id id e1 || expr_has_id id e2
  | Sset _ e1 => expr_has_id id e1
  | Scall _ e1 args => expr_has_id id e1 || existsb (expr_has_id id) args
  | Sbuiltin _ _ _ args => existsb (expr_has_id id) args
  | Ssequence s1 s2 => stmt_has_id id s1 || stmt_has_id id s2
  | Sifthenelse e1 s1 s2 => expr_has_id id e1 || stmt_has_id id s1 || stmt_has_id id s2
  | Sloop s1 s2 => stmt_has_id id s1 || stmt_has_id id s2
  | Sreturn (Some e1) => expr_has_id id e1
  | Sswitch e1 ls => expr_has_id id e1 || ls_has_id id ls
  | Slabel _ s1 => stmt_has_id id s1
  | _ => false
  end
with ls_has_id (id : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => stmt_has_id id s || ls_has_id id rest
  end.

Fixpoint stmt_calls_fn (fn : ident) (s : statement) : bool :=
  match s with
  | Scall _ (Evar x _) _ => Pos.eqb x fn
  | Ssequence s1 s2 => stmt_calls_fn fn s1 || stmt_calls_fn fn s2
  | Sifthenelse _ s1 s2 => stmt_calls_fn fn s1 || stmt_calls_fn fn s2
  | Sloop s1 s2 => stmt_calls_fn fn s1 || stmt_calls_fn fn s2
  | Sswitch _ ls => ls_calls_fn fn ls
  | Slabel _ s1 => stmt_calls_fn fn s1
  | _ => false
  end
with ls_calls_fn (fn : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => stmt_calls_fn fn s || ls_calls_fn fn rest
  end.

Definition core_class3_moving_fns : list function :=
  [ mario_actions_moving.f_common_slide_action;
    mario_actions_moving.f_update_sliding;
    mario_actions_moving.f_act_walking;
    mario_actions_moving.f_act_decelerating;
    mario_actions_moving.f_act_braking;
    mario_actions_moving.f_act_turning_around;
    mario_actions_moving.f_act_butt_slide;
    mario_actions_moving.f_act_stomach_slide;
    mario_actions_moving.f_act_dive_slide;
    mario_actions_moving.f_act_move_punching ].

(** **EXHAUSTIVE `vm_compute` AUDIT (`moving_10_handlers_audit_exact`)**:
    Across ALL 10 core Class 3 moving/slide functions (+ `update_sliding_angle`,
    `common_slide_action_with_jump`, `stomach_slide_action`):
    1. Exact count = 10 core functions.
    2. **ZERO (`0/10`)** directly write `m->pos[1]` (`OpActionClasses.is_pos1_write_lhs`).
    3. **ZERO (`0/10`)** directly write `m->vel[1]` (`OpActionClasses.is_vel1_write_lhs`).
    4. **ZERO (`0/10`)** mention `gSaveBuffer`.
    5. Direct call-chain pins:
       - `update_sliding` calls `update_sliding_angle` (which runs `s_slide_clamp_100` & `s_slide_sign_flip`);
       - `common_slide_action`, `act_walking`, `act_decelerating`, `act_braking`,
         `act_turning_around`, `act_move_punching` all call `perform_ground_step`;
       - `act_butt_slide` -> `common_slide_action_with_jump` -> `common_slide_action` -> `perform_ground_step`;
       - `act_stomach_slide` -> `stomach_slide_action` -> `common_slide_action` -> `perform_ground_step`;
       - `act_dive_slide` -> `common_slide_action` -> `perform_ground_step`. *)
Theorem moving_10_handlers_audit_exact :
  length core_class3_moving_fns = 10%nat /\
  forallb (fun f => negb (OpActionClasses.has_assign_matching_s OpActionClasses.is_pos1_write_lhs (fn_body f)))
          core_class3_moving_fns = true /\
  forallb (fun f => negb (OpActionClasses.has_assign_matching_s OpActionClasses.is_vel1_write_lhs (fn_body f)))
          core_class3_moving_fns = true /\
  forallb (fun f => negb (stmt_has_id save_file._gSaveBuffer (fn_body f)))
          core_class3_moving_fns = true /\
  stmt_calls_fn mario_actions_moving._update_sliding_angle (fn_body mario_actions_moving.f_update_sliding) = true /\
  forallb (fun f => stmt_calls_fn mario_actions_moving._perform_ground_step (fn_body f))
    [ mario_actions_moving.f_common_slide_action;
      mario_actions_moving.f_act_walking;
      mario_actions_moving.f_act_decelerating;
      mario_actions_moving.f_act_braking;
      mario_actions_moving.f_act_turning_around;
      mario_actions_moving.f_act_move_punching ] = true /\
  stmt_calls_fn mario_actions_moving._common_slide_action_with_jump (fn_body mario_actions_moving.f_act_butt_slide) = true /\
  stmt_calls_fn mario_actions_moving._common_slide_action (fn_body mario_actions_moving.f_common_slide_action_with_jump) = true /\
  stmt_calls_fn mario_actions_moving._stomach_slide_action (fn_body mario_actions_moving.f_act_stomach_slide) = true /\
  stmt_calls_fn mario_actions_moving._common_slide_action (fn_body mario_actions_moving.f_stomach_slide_action) = true /\
  stmt_calls_fn mario_actions_moving._common_slide_action (fn_body mario_actions_moving.f_act_dive_slide) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** **OPERATIONAL DRY-CAVE FLOOR-HEIGHT COMPOSITION 1 (`op_linked_class3_star3_chest_ground_step_le_neg2812`)**:
    Composes `OpFindFloorCeilFull.op_find_floor_star3_chest_le_neg2812` +
    `OpQuarterStepAndPlatform.ground_qstep_pos1_le_max` directly inside
    `JRBLinkCore.jrb_linked_core lp`:
    In ANY Star 3 / Treasure Chest cell (`5 <= cx <= 7, 5 <= cz <= 6`, with empty
    dynamic partition slot justified by `OpRegionPartition.dynamic_platforms_disjoint_from_cave_and_tunnel`),
    any in-bounds `SC.f_find_floor` call returns `h` with `B2R h <= -2812`, so any
    ground quarter-step from `oldY <= -2812` satisfies **`pos'[1] <= -2812`**! *)
Theorem op_linked_class3_star3_chest_ground_step_le_neg2812 :
  forall lp m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat sn_stat tr m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    OpFindFloorCeilFull.globals_valid (globalenv lp) m ->
    Mem.valid_block m b_pf ->
    OpSurfaceCollision.f32_to_s16_Z xPos = Some sx ->
    OpSurfaceCollision.f32_to_s16_Z zPos = Some sz ->
    -8191 <= sx <= 8191 ->
    -8191 <= sz <= 8191 ->
    OpRegionPartition.is_star3_chest_cell
      (OpRegionPartition.point_cell_index sx) (OpRegionPartition.point_cell_index sz) = true ->
    Genv.find_symbol (globalenv lp) surface_collision._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol (globalenv lp) surface_collision._gStaticSurfacePartition = Some b_stat ->
    b_pf <> b_dyn -> b_pf <> b_stat ->
    Mem.loadv Mint32 m (Vptr b_dyn (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs
      (OpRegionPartition.point_cell_index sz) (OpRegionPartition.point_cell_index sx) 0))) = Some Vnullptr ->
    Mem.loadv Mint32 m (Vptr b_stat (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs
      (OpRegionPartition.point_cell_index sz) (OpRegionPartition.point_cell_index sx) 0))) = Some sn_stat ->
    OpFindFloorCeilFull.list_valid_in m sn_stat ->
    OpFindFloorCeilFull.list_disjoint_from b_pf m sn_stat ->
    OpFindFloorCeilFull.cell_floor_plane_sound jrb_all_1219_tris
      (OpRegionPartition.point_cell_index sx) (OpRegionPartition.point_cell_index sz)
      m sn_stat (Int.repr sx) (Int.repr sz) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal surface_collision.f_find_floor)
      [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pf o_pf] tr m' vres ->
    tr = E0 /\
    exists h,
      vres = Vsingle h /\
      Float32.cmp Cle h (OpSurfaceCollision.f32_z (-2812)) = true /\
      (f32_fin h ->
       forall oldY newY : R,
         (oldY <= -2812)%R ->
         (newY = oldY \/ newY = f32_R h) ->
         (newY <= -2812)%R).
Proof.
  intros lp m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat sn_stat tr m' vres
         Hcore Hgv Hvb Hsx Hsz Hinx Hinz Hcell Hsym_d Hsym_s Hne_d Hne_s
         Hld_d Hld_s Hval_s Hdisj_s Hsound Hfun.
  destruct (OpFindFloorCeilFull.op_find_floor_star3_chest_le_neg2812
              lp m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat sn_stat tr m' vres
              Hcore Hgv Hvb Hsx Hsz Hinx Hinz Hcell Hsym_d Hsym_s Hne_d Hne_s
              Hld_d Hld_s Hval_s Hdisj_s Hsound Hfun)
    as (Htr & h & Hvres & Hcle).
  split; [exact Htr |].
  exists h. split; [exact Hvres | split; [exact Hcle |]].
  intros Hfh oldY newY Hold Hnew.
  pose proof (f32_cmp_le_f32_z_real h (-2812) ltac:(lia) Hfh Hcle) as Hh_le.
  pose proof (OpQuarterStepAndPlatform.ground_qstep_pos1_le_max oldY (f32_R h) newY Hnew) as Hmax.
  unfold Rmax in Hmax. destruct (Rle_dec oldY (f32_R h)); lra.
Qed.

(** **OPERATIONAL DRY-CAVE FLOOR-HEIGHT COMPOSITION 2 (`op_linked_class3_cave_interior_ground_step_le_neg2527`)**:
    Same exact operational composition across ALL cave interior cells (all 1,219 tris):
    any in-bounds `SC.f_find_floor` call returns `h` with `B2R h <= -2527`, so any
    ground quarter-step from `oldY <= -2527` satisfies **`pos'[1] <= -2527`**! *)
Theorem op_linked_class3_cave_interior_ground_step_le_neg2527 :
  forall lp m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat sn_stat tr m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    OpFindFloorCeilFull.globals_valid (globalenv lp) m ->
    Mem.valid_block m b_pf ->
    OpSurfaceCollision.f32_to_s16_Z xPos = Some sx ->
    OpSurfaceCollision.f32_to_s16_Z zPos = Some sz ->
    -8191 <= sx <= 8191 ->
    -8191 <= sz <= 8191 ->
    OpRegionPartition.is_cave_interior_cell
      (OpRegionPartition.point_cell_index sx) (OpRegionPartition.point_cell_index sz) = true ->
    Genv.find_symbol (globalenv lp) surface_collision._gDynamicSurfacePartition = Some b_dyn ->
    Genv.find_symbol (globalenv lp) surface_collision._gStaticSurfacePartition = Some b_stat ->
    b_pf <> b_dyn -> b_pf <> b_stat ->
    Mem.loadv Mint32 m (Vptr b_dyn (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs
      (OpRegionPartition.point_cell_index sz) (OpRegionPartition.point_cell_index sx) 0))) = Some Vnullptr ->
    Mem.loadv Mint32 m (Vptr b_stat (Ptrofs.repr (OpFindFloorCeilFull.part_slot_ofs
      (OpRegionPartition.point_cell_index sz) (OpRegionPartition.point_cell_index sx) 0))) = Some sn_stat ->
    OpFindFloorCeilFull.list_valid_in m sn_stat ->
    OpFindFloorCeilFull.list_disjoint_from b_pf m sn_stat ->
    OpFindFloorCeilFull.cell_floor_plane_sound jrb_all_1219_tris
      (OpRegionPartition.point_cell_index sx) (OpRegionPartition.point_cell_index sz)
      m sn_stat (Int.repr sx) (Int.repr sz) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal surface_collision.f_find_floor)
      [Vsingle xPos; Vsingle yPos; Vsingle zPos; Vptr b_pf o_pf] tr m' vres ->
    tr = E0 /\
    exists h,
      vres = Vsingle h /\
      Float32.cmp Cle h (OpSurfaceCollision.f32_z (-2527)) = true /\
      (f32_fin h ->
       forall oldY newY : R,
         (oldY <= -2527)%R ->
         (newY = oldY \/ newY = f32_R h) ->
         (newY <= -2527)%R).
Proof.
  intros lp m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat sn_stat tr m' vres
         Hcore Hgv Hvb Hsx Hsz Hinx Hinz Hcell Hsym_d Hsym_s Hne_d Hne_s
         Hld_d Hld_s Hval_s Hdisj_s Hsound Hfun.
  destruct (OpFindFloorCeilFull.op_find_floor_cave_all1219_le_neg2527
              lp m xPos yPos zPos b_pf o_pf sx sz b_dyn b_stat sn_stat tr m' vres
              Hcore Hgv Hvb Hsx Hsz Hinx Hinz Hcell Hsym_d Hsym_s Hne_d Hne_s
              Hld_d Hld_s Hval_s Hdisj_s Hsound Hfun)
    as (Htr & h & Hvres & Hcle).
  split; [exact Htr |].
  exists h. split; [exact Hvres | split; [exact Hcle |]].
  intros Hfh oldY newY Hold Hnew.
  pose proof (f32_cmp_le_f32_z_real h (-2527) ltac:(lia) Hfh Hcle) as Hh_le.
  pose proof (OpQuarterStepAndPlatform.ground_qstep_pos1_le_max oldY (f32_R h) newY Hnew) as Hmax.
  unfold Rmax in Hmax. destruct (Rle_dec oldY (f32_R h)); lra.
Qed.

(* ======================================================================= *)
(* 6. Master Export Bundle                                                 *)
(* ======================================================================= *)

Definition op_moving_handlers_certified :=
  ( op_moving_handlers_linked_core_inhabited,
    jrb_linked_core_has_moving_full_cenv,
    linked_core_preserves_moving_handlers,
    s_move_punching_jk_gate_pinned,
    op_act_move_punching_0xA_skips_jump_kick,
    linked_act_move_punching_0xA_skips_jump_kick,
    s_update_sliding_angle_parts_pinned,
    op_update_sliding_angle_clamp_100,
    op_update_sliding_angle_sign_flip_bounds,
    s_moving_water_plunge_guard_pinned,
    op_check_common_moving_cancels_dry_cave_no_plunge,
    moving_10_handlers_audit_exact,
    op_linked_class3_star3_chest_ground_step_le_neg2812,
    op_linked_class3_cave_interior_ground_step_le_neg2527,
    OpSwimAndWalkCaps.op_swim_and_walk_caps_certified,
    OpDischargeActionPhysics.class3_moving_ground_discharges_ocean_cave_step ).

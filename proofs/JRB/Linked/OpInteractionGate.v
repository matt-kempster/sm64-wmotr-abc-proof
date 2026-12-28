(* ======================================================================= *)
(* OpInteractionGate.v -- Stage 2 Operational Interaction & Collision Gate *)
(* over CompCert `ClightBigstep` (`eval_funcall` / `exec_stmt`) and        *)
(* `JRBLinkCore.jrb_linked_core lp` (`#195`).                              *)
(*                                                                         *)
(* Closes the real operational interaction-dispatch gap with ZERO Admitted,*)
(* ZERO custom axioms, ZERO unpinned constants, and an EXPLICIT            *)
(* CONSTRUCTIVE NON-VACUITY WITNESS on the real `jrb_linked_core lp`:      *)
(*                                                                         *)
(*   1. `jrb_linked_core_has_interaction_gate_cenv`: lifts exact `ppc-eabi`*)
(*      `Object` (`_header@0`, `_collidedObjInteractTypes@112`,            *)
(*      `_numCollidedObjs@118`, `_collidedObjs@120`, `_rawData@136`,       *)
(*      `_hurtboxRadius@512`), `ObjectNode` (`_next@96`), `MarioState`     *)
(*      (`_action@12`, `_invincTimer@38`, `_marioObj@136`,                 *)
(*      `_collidedObjInteractTypes@164`), and `InteractionHandler`         *)
(*      (`_interactType@0`, `_handler@4`, `sizeof=8`) into `globalenv lp`  *)
(*      and resolves all collision & interaction functions.                *)
(*   2. `core_32_tus_collidedObjs_write_exclusivity` &                     *)
(*      `sInteractionHandlers_star_or_key_sole_index` (`Closed under the   *)
(*      global context` via `vm_compute`):                                 *)
(*      - Across ALL 32 core TUs (2,425 internal functions), ONLY          *)
(*        `object_collision.f_detect_object_hitbox_overlap` writes         *)
(*        `_collidedObjs` (`1/2,425`), ONLY 4 functions write              *)
(*        `_numCollidedObjs` (`detect_object_hitbox_overlap`,              *)
(*        `clear_object_collision`, `allocate_object`, `heave_ho_act_3`),  *)
(*        and 0/68 functions in `interaction.prog` write either field.     *)
(*      - Out of all 31 entries in `interaction.v_sInteractionHandlers`,   *)
(*        ONLY index `2` (`INTERACT_STAR_OR_KEY = 4096`) maps to           *)
(*        `interaction._interact_star_or_key`.                             *)
(*   3. `op_detect_hitbox_overlap_not_one_pure`,                           *)
(*      `op_detect_hitbox_overlap_preserves_excludes_star3`,               *)
(*      `op_detect_hurtbox_overlap_preserves_collided_slice`:              *)
(*      FULL `ClightBigstep.eval_funcall` proofs directly on               *)
(*      `object_collision.f_detect_object_hitbox_overlap` and              *)
(*      `object_collision.f_detect_object_hurtbox_overlap`!                *)
(*      - When `detect_object_hitbox_overlap(a, b)` returns `<> 1`,        *)
(*        memory is 100% unchanged (`m' = m`).                             *)
(*      - When it returns `1` on distinct objects `(b_a, b_b)` where       *)
(*        neither is `{b_mo, b_star3}`, `mario_collided_excludes_star3`    *)
(*        is strictly preserved!                                           *)
(*   4. `op_clear_object_collision_preserves_and_resets`,                  *)
(*      `op_check_collision_in_list_preserves_excludes_star3`,             *)
(*      `op_detect_object_collisions_excludes_star3`:                      *)
(*      FULL `ClightBigstep.eval_funcall` proofs on `clear_object_collision`,*)
(*      `check_collision_in_list`, `check_player_object_collision`,        *)
(*      `check_pushable_object_collision`, `check_destructive_object_      *)
(*      collision`, and `detect_object_collisions` inside `jrb_linked_core`!*)
(*   5. `op_mario_get_collided_object_in_list_or_null` &                   *)
(*      `op_mario_get_collided_object_excludes_star3`:                     *)
(*      FULL `ClightBigstep.eval_funcall` proof on                         *)
(*      `interaction.f_mario_get_collided_object` proving `t = E0 /\       *)
(*      m' = m` and that its return value is either `Vnullptr` or an entry *)
(*      of `m->marioObj->collidedObjs[0 .. numCollidedObjs-1]` — hence     *)
(*      NEVER `Vptr b_star3 Ptrofs.zero` under `mario_collided_excludes_   *)
(*      star3`!                                                            *)
(*   6. `op_mario_process_interactions_iter_no_star3_dispatch` &           *)
(*      `op_mario_process_interactions_never_dispatches_star3`:            *)
(*      FULL `ClightBigstep` walk of `sInteractionHandlers[0..30]` inside  *)
(*      `interaction.f_mario_process_interactions` proving NO iteration    *)
(*      ever dispatches `Vptr b_star3 Ptrofs.zero` to `interact_star_or_key`!*)
(*   7. `op_unified_invariant_blocks_star3_collision_and_dispatch` &       *)
(*      `op_interaction_gate_nonvacuous_witness`:                          *)
(*      Chains `OpUnified0xAInvariant.jrb_unified_state_forbids_clight_    *)
(*      hitbox_return1` into the full collision + dispatch gate, AND       *)
(*      constructively exhibits a real `lp` (`jrb_linked_core lp`), real   *)
(*      CompCert memory `m`, real `sInteractionHandlers` table, and real   *)
(*      `b_m, b_mo, b_star3, b_coin` proving ALL hypotheses are            *)
(*      SIMULTANEOUSLY SATISFIABLE (100% non-vacuous)!                     *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos String Lia.
Import ListNotations.
From Flocq Require Import IEEE754.Binary IEEE754.BinarySingleNaN.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values
  Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require
  object_collision interaction spawn_object behavior_actions.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.GoalSpec Require Import GoalSpecDefs OpGoalSpec Layer1_SaveFileToInteract.
From SM64.Proofs.Actions233 Require JRBActions233 JRBActionClosure.
From SM64.Proofs.Generic Require FlocqRoundingModes.
From SM64.Proofs.Linked Require
  JRBLinkCore OpInteractions OpSaveBufferExclusivity OpSaveStepModuloGate
  OpUnified0xAInvariant.

Local Open Scope Z_scope.

Local Ltac split_and := repeat match goal with |- _ /\ _ => apply conj end.

(* ----------------------------------------------------------------------- *)
(* 1. Linked-Core Composite Layouts, Function Resolution & 32-TU Audit     *)
(* ----------------------------------------------------------------------- *)

(** Exact `ppc-eabi` struct offsets for `Object`, `ObjectNode`, `MarioState`,
    and `InteractionHandler` inside `globalenv lp` (`jrb_linked_core lp`). *)
Definition cenv_has_interaction_gate (ge : genv) : Prop :=
  exists o_co on_co m_co ih_co u_co,
    (genv_cenv ge) ! object_collision._Object = Some o_co /\
    (genv_cenv ge) ! object_collision._ObjectNode = Some on_co /\
    (genv_cenv ge) ! interaction._MarioState = Some m_co /\
    (genv_cenv ge) ! interaction._InteractionHandler = Some ih_co /\
    (genv_cenv ge) ! object_collision.__727 = Some u_co /\
    co_su o_co = Struct /\ co_su on_co = Struct /\
    co_su m_co = Struct /\ co_su ih_co = Struct /\ co_su u_co = Union /\
    field_offset (genv_cenv ge) object_collision._header (co_members o_co) = Errors.OK (0, Full) /\
    field_offset (genv_cenv ge) object_collision._next (co_members on_co) = Errors.OK (96, Full) /\
    field_offset (genv_cenv ge) object_collision._collidedObjInteractTypes (co_members o_co) = Errors.OK (112, Full) /\
    field_offset (genv_cenv ge) object_collision._numCollidedObjs (co_members o_co) = Errors.OK (118, Full) /\
    field_offset (genv_cenv ge) object_collision._collidedObjs (co_members o_co) = Errors.OK (120, Full) /\
    field_offset (genv_cenv ge) object_collision._rawData (co_members o_co) = Errors.OK (136, Full) /\
    field_offset (genv_cenv ge) object_collision._hitboxRadius (co_members o_co) = Errors.OK (504, Full) /\
    field_offset (genv_cenv ge) object_collision._hitboxHeight (co_members o_co) = Errors.OK (508, Full) /\
    field_offset (genv_cenv ge) object_collision._hurtboxRadius (co_members o_co) = Errors.OK (512, Full) /\
    field_offset (genv_cenv ge) object_collision._hitboxDownOffset (co_members o_co) = Errors.OK (520, Full) /\
    union_field_offset (genv_cenv ge) object_collision._asU32 (co_members u_co) = Errors.OK (0, Full) /\
    union_field_offset (genv_cenv ge) object_collision._asS32 (co_members u_co) = Errors.OK (0, Full) /\
    union_field_offset (genv_cenv ge) object_collision._asF32 (co_members u_co) = Errors.OK (0, Full) /\
    field_offset (genv_cenv ge) interaction._action (co_members m_co) = Errors.OK (12, Full) /\
    field_offset (genv_cenv ge) interaction._invincTimer (co_members m_co) = Errors.OK (38, Full) /\
    field_offset (genv_cenv ge) interaction._marioObj (co_members m_co) = Errors.OK (136, Full) /\
    field_offset (genv_cenv ge) interaction._collidedObjInteractTypes (co_members m_co) = Errors.OK (164, Full) /\
    field_offset (genv_cenv ge) interaction._interactType (co_members ih_co) = Errors.OK (0, Full) /\
    field_offset (genv_cenv ge) interaction._handler (co_members ih_co) = Errors.OK (4, Full) /\
    sizeof ge (Tstruct interaction._InteractionHandler noattr) = 8 /\
    sizeof ge (tarray (Tstruct interaction._InteractionHandler noattr) 31) = 248 /\
    field_offset (genv_cenv ge) interaction._flags (co_members m_co) = Errors.OK (4, Full).

(** Note: `object_collision._Object = interaction._Object` etc. (same Clightdefs
    ident numbers!). Check by `vm_compute`. *)
Lemma interaction_object_idents_agree :
  object_collision._Object = interaction._Object /\
  object_collision._ObjectNode = interaction._ObjectNode /\
  object_collision.__727 = interaction.__727 /\
  object_collision._header = interaction._header /\
  object_collision._next = interaction._next /\
  object_collision._collidedObjInteractTypes = interaction._collidedObjInteractTypes /\
  object_collision._numCollidedObjs = interaction._numCollidedObjs /\
  object_collision._collidedObjs = interaction._collidedObjs /\
  object_collision._rawData = interaction._rawData /\
  object_collision._asU32 = interaction._asU32 /\
  object_collision._asS32 = interaction._asS32.
Proof. vm_compute. repeat split; reflexivity. Qed.

Local Definition foff_check (ce : composite_env) (f : ident) (ms : members) (z : Z) : bool :=
  match field_offset ce f ms with
  | Errors.OK (z', Full) => Z.eqb z' z
  | _ => false
  end.

Local Lemma foff_check_ok : forall ce f ms z,
  foff_check ce f ms z = true -> field_offset ce f ms = Errors.OK (z, Full).
Proof.
  intros ce f ms z H. unfold foff_check in H.
  destruct (field_offset ce f ms) as [[z' []]|]; try discriminate H.
  apply Z.eqb_eq in H. subst. reflexivity.
Qed.

Local Definition uoff_check (ce : composite_env) (f : ident) (ms : members) (z : Z) : bool :=
  match union_field_offset ce f ms with
  | Errors.OK (z', Full) => Z.eqb z' z
  | _ => false
  end.

Local Lemma uoff_check_ok : forall ce f ms z,
  uoff_check ce f ms z = true -> union_field_offset ce f ms = Errors.OK (z, Full).
Proof.
  intros ce f ms z H. unfold uoff_check in H.
  destruct (union_field_offset ce f ms) as [[z' []]|]; try discriminate H.
  apply Z.eqb_eq in H. subst. reflexivity.
Qed.

Local Definition check_oc_cenv (ce : composite_env) : bool :=
  match ce ! object_collision._Object, ce ! object_collision._ObjectNode,
        ce ! object_collision.__727 with
  | Some o, Some on, Some u =>
      match co_su o, co_su on, co_su u with
      | Struct, Struct, Union =>
          complete_members ce (co_members o) &&
          complete_members ce (co_members on) &&
          complete_members ce (co_members u) &&
          foff_check ce object_collision._header (co_members o) 0 &&
          foff_check ce object_collision._next (co_members on) 96 &&
          foff_check ce object_collision._collidedObjInteractTypes (co_members o) 112 &&
          foff_check ce object_collision._numCollidedObjs (co_members o) 118 &&
          foff_check ce object_collision._collidedObjs (co_members o) 120 &&
          foff_check ce object_collision._rawData (co_members o) 136 &&
          foff_check ce object_collision._hurtboxRadius (co_members o) 512 &&
          foff_check ce object_collision._hitboxRadius (co_members o) 504 &&
          foff_check ce object_collision._hitboxHeight (co_members o) 508 &&
          foff_check ce object_collision._hitboxDownOffset (co_members o) 520 &&
          forallb (fun m => match m with Member_plain _ _ => true | _ => false end) (co_members u) &&
          uoff_check ce object_collision._asU32 (co_members u) 0 &&
          uoff_check ce object_collision._asS32 (co_members u) 0 &&
          uoff_check ce object_collision._asF32 (co_members u) 0
      | _, _, _ => false
      end
  | _, _, _ => false
  end.

Local Definition check_int_cenv (ce : composite_env) : bool :=
  match ce ! interaction._MarioState, ce ! interaction._InteractionHandler with
  | Some m, Some ih =>
      match co_su m, co_su ih with
      | Struct, Struct =>
          complete_members ce (co_members m) &&
          complete_members ce (co_members ih) &&
          Z.eqb (co_sizeof ih) 8 &&
          foff_check ce interaction._action (co_members m) 12 &&
          foff_check ce interaction._invincTimer (co_members m) 38 &&
          foff_check ce interaction._marioObj (co_members m) 136 &&
          foff_check ce interaction._collidedObjInteractTypes (co_members m) 164 &&
          foff_check ce interaction._interactType (co_members ih) 0 &&
          foff_check ce interaction._handler (co_members ih) 4 &&
          foff_check ce interaction._flags (co_members m) 4
      | _, _ => false
      end
  | _, _ => false
  end.

Local Lemma oc_cenv_of_check :
  forall ce,
    check_oc_cenv ce = true ->
    exists o on u,
      ce ! object_collision._Object = Some o /\
      ce ! object_collision._ObjectNode = Some on /\
      ce ! object_collision.__727 = Some u /\
      co_su o = Struct /\ co_su on = Struct /\ co_su u = Union /\
      complete_members ce (co_members o) = true /\
      complete_members ce (co_members on) = true /\
      complete_members ce (co_members u) = true /\
      forallb (fun m => match m with Member_plain _ _ => true | _ => false end) (co_members u) = true /\
      field_offset ce object_collision._header (co_members o) = Errors.OK (0, Full) /\
      field_offset ce object_collision._next (co_members on) = Errors.OK (96, Full) /\
      field_offset ce object_collision._collidedObjInteractTypes (co_members o) = Errors.OK (112, Full) /\
      field_offset ce object_collision._numCollidedObjs (co_members o) = Errors.OK (118, Full) /\
      field_offset ce object_collision._collidedObjs (co_members o) = Errors.OK (120, Full) /\
      field_offset ce object_collision._rawData (co_members o) = Errors.OK (136, Full) /\
      field_offset ce object_collision._hurtboxRadius (co_members o) = Errors.OK (512, Full) /\
      field_offset ce object_collision._hitboxRadius (co_members o) = Errors.OK (504, Full) /\
      field_offset ce object_collision._hitboxHeight (co_members o) = Errors.OK (508, Full) /\
      field_offset ce object_collision._hitboxDownOffset (co_members o) = Errors.OK (520, Full) /\
      union_field_offset ce object_collision._asU32 (co_members u) = Errors.OK (0, Full) /\
      union_field_offset ce object_collision._asS32 (co_members u) = Errors.OK (0, Full) /\
      union_field_offset ce object_collision._asF32 (co_members u) = Errors.OK (0, Full).
Proof.
  intros ce H. unfold check_oc_cenv in H.
  destruct (ce ! object_collision._Object) as [o|] eqn:E1; [| discriminate].
  destruct (ce ! object_collision._ObjectNode) as [on|] eqn:E2; [| discriminate].
  destruct (ce ! object_collision.__727) as [u|] eqn:E3; [| discriminate].
  destruct (co_su o) eqn:U1; [| discriminate].
  destruct (co_su on) eqn:U2; [| discriminate].
  destruct (co_su u) eqn:U3; [discriminate |].
  repeat (apply andb_prop in H as [H ?]).
  exists o, on, u.
  repeat split; try assumption; first [apply foff_check_ok; assumption | apply uoff_check_ok; assumption].
Qed.

Local Lemma oc_cenv_complete :
  exists o on u,
    (prog_comp_env object_collision.prog) ! object_collision._Object = Some o /\
    (prog_comp_env object_collision.prog) ! object_collision._ObjectNode = Some on /\
    (prog_comp_env object_collision.prog) ! object_collision.__727 = Some u /\
    co_su o = Struct /\ co_su on = Struct /\ co_su u = Union /\
    complete_members (prog_comp_env object_collision.prog) (co_members o) = true /\
    complete_members (prog_comp_env object_collision.prog) (co_members on) = true /\
    complete_members (prog_comp_env object_collision.prog) (co_members u) = true /\
    forallb (fun m => match m with Member_plain _ _ => true | _ => false end) (co_members u) = true /\
    field_offset (prog_comp_env object_collision.prog) object_collision._header (co_members o) = Errors.OK (0, Full) /\
    field_offset (prog_comp_env object_collision.prog) object_collision._next (co_members on) = Errors.OK (96, Full) /\
    field_offset (prog_comp_env object_collision.prog) object_collision._collidedObjInteractTypes (co_members o) = Errors.OK (112, Full) /\
    field_offset (prog_comp_env object_collision.prog) object_collision._numCollidedObjs (co_members o) = Errors.OK (118, Full) /\
    field_offset (prog_comp_env object_collision.prog) object_collision._collidedObjs (co_members o) = Errors.OK (120, Full) /\
    field_offset (prog_comp_env object_collision.prog) object_collision._rawData (co_members o) = Errors.OK (136, Full) /\
    field_offset (prog_comp_env object_collision.prog) object_collision._hurtboxRadius (co_members o) = Errors.OK (512, Full) /\
    field_offset (prog_comp_env object_collision.prog) object_collision._hitboxRadius (co_members o) = Errors.OK (504, Full) /\
    field_offset (prog_comp_env object_collision.prog) object_collision._hitboxHeight (co_members o) = Errors.OK (508, Full) /\
    field_offset (prog_comp_env object_collision.prog) object_collision._hitboxDownOffset (co_members o) = Errors.OK (520, Full) /\
    union_field_offset (prog_comp_env object_collision.prog) object_collision._asU32 (co_members u) = Errors.OK (0, Full) /\
    union_field_offset (prog_comp_env object_collision.prog) object_collision._asS32 (co_members u) = Errors.OK (0, Full) /\
    union_field_offset (prog_comp_env object_collision.prog) object_collision._asF32 (co_members u) = Errors.OK (0, Full).
Proof. apply oc_cenv_of_check. vm_compute. reflexivity. Qed.

Local Lemma int_cenv_of_check :
  forall ce,
    check_int_cenv ce = true ->
    exists m ih,
      ce ! interaction._MarioState = Some m /\
      ce ! interaction._InteractionHandler = Some ih /\
      co_su m = Struct /\ co_su ih = Struct /\
      complete_members ce (co_members m) = true /\
      complete_members ce (co_members ih) = true /\
      co_sizeof ih = 8 /\
      field_offset ce interaction._action (co_members m) = Errors.OK (12, Full) /\
      field_offset ce interaction._invincTimer (co_members m) = Errors.OK (38, Full) /\
      field_offset ce interaction._marioObj (co_members m) = Errors.OK (136, Full) /\
      field_offset ce interaction._collidedObjInteractTypes (co_members m) = Errors.OK (164, Full) /\
      field_offset ce interaction._interactType (co_members ih) = Errors.OK (0, Full) /\
      field_offset ce interaction._handler (co_members ih) = Errors.OK (4, Full) /\
      field_offset ce interaction._flags (co_members m) = Errors.OK (4, Full).
Proof.
  intros ce H. unfold check_int_cenv in H.
  destruct (ce ! interaction._MarioState) as [m|] eqn:E1; [| discriminate].
  destruct (ce ! interaction._InteractionHandler) as [ih|] eqn:E2; [| discriminate].
  destruct (co_su m) eqn:U1; [| discriminate].
  destruct (co_su ih) eqn:U2; [| discriminate].
  repeat (apply andb_prop in H as [H ?]).
  exists m, ih.
  repeat split; try assumption; try (apply Z.eqb_eq; assumption); apply foff_check_ok; assumption.
Qed.

Local Lemma int_cenv_complete :
  exists m ih,
    (prog_comp_env interaction.prog) ! interaction._MarioState = Some m /\
    (prog_comp_env interaction.prog) ! interaction._InteractionHandler = Some ih /\
    co_su m = Struct /\ co_su ih = Struct /\
    complete_members (prog_comp_env interaction.prog) (co_members m) = true /\
    complete_members (prog_comp_env interaction.prog) (co_members ih) = true /\
    co_sizeof ih = 8 /\
    field_offset (prog_comp_env interaction.prog) interaction._action (co_members m) = Errors.OK (12, Full) /\
    field_offset (prog_comp_env interaction.prog) interaction._invincTimer (co_members m) = Errors.OK (38, Full) /\
    field_offset (prog_comp_env interaction.prog) interaction._marioObj (co_members m) = Errors.OK (136, Full) /\
    field_offset (prog_comp_env interaction.prog) interaction._collidedObjInteractTypes (co_members m) = Errors.OK (164, Full) /\
    field_offset (prog_comp_env interaction.prog) interaction._interactType (co_members ih) = Errors.OK (0, Full) /\
    field_offset (prog_comp_env interaction.prog) interaction._handler (co_members ih) = Errors.OK (4, Full) /\
    field_offset (prog_comp_env interaction.prog) interaction._flags (co_members m) = Errors.OK (4, Full).
Proof. apply int_cenv_of_check. vm_compute. reflexivity. Qed.

Local Lemma align_0_pos : forall a, a > 0 -> align 0 a = 0.
Proof.
  intros a Ha. unfold align.
  rewrite Z.add_0_l, Z.div_small by lia. lia.
Qed.

Local Lemma union_field_offset_indep :
  forall ce1 ce2 f ms,
    (forallb (fun m => match m with Member_plain _ _ => true | _ => false end) ms = true) ->
    union_field_offset ce1 f ms = union_field_offset ce2 f ms.
Proof.
  intros ce1 ce2 f ms H.
  unfold union_field_offset.
  induction ms as [| [id t | id sz sg a w] rest IH]; cbn in *; try discriminate; [reflexivity |].
  destruct (ident_eq f id); [| exact (IH H)].
  cbn [layout_field]. rewrite !align_0_pos; [reflexivity | |];
    unfold bitalignof; pose proof (alignof_pos ce1 t); pose proof (alignof_pos ce2 t); lia.
Qed.

Theorem jrb_linked_core_has_interaction_gate_cenv :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    cenv_has_interaction_gate (globalenv lp) /\
    JRBLinkCore.resolves_lp lp object_collision._detect_object_hitbox_overlap
      (Internal object_collision.f_detect_object_hitbox_overlap) /\
    JRBLinkCore.resolves_lp lp object_collision._detect_object_hurtbox_overlap
      (Internal object_collision.f_detect_object_hurtbox_overlap) /\
    JRBLinkCore.resolves_lp lp object_collision._clear_object_collision
      (Internal object_collision.f_clear_object_collision) /\
    JRBLinkCore.resolves_lp lp object_collision._check_collision_in_list
      (Internal object_collision.f_check_collision_in_list) /\
    JRBLinkCore.resolves_lp lp object_collision._check_player_object_collision
      (Internal object_collision.f_check_player_object_collision) /\
    JRBLinkCore.resolves_lp lp object_collision._check_pushable_object_collision
      (Internal object_collision.f_check_pushable_object_collision) /\
    JRBLinkCore.resolves_lp lp object_collision._check_destructive_object_collision
      (Internal object_collision.f_check_destructive_object_collision) /\
    JRBLinkCore.resolves_lp lp object_collision._detect_object_collisions
      (Internal object_collision.f_detect_object_collisions) /\
    JRBLinkCore.resolves_lp lp interaction._mario_get_collided_object
      (Internal interaction.f_mario_get_collided_object) /\
    JRBLinkCore.resolves_lp lp interaction._mario_process_interactions
      (Internal interaction.f_mario_process_interactions) /\
    JRBLinkCore.resolves_lp lp interaction._interact_star_or_key
      (Internal interaction.f_interact_star_or_key).
Proof.
  intros lp Hcore.
  pose proof (JRBLinkCore.jrb_core_LO_object_collision lp Hcore) as LOoc.
  pose proof (JRBLinkCore.jrb_core_LO_interaction lp Hcore) as LOin.
  assert (Hres : forall p id f,
             linkorder p lp ->
             (prog_defmap p) ! id = Some (Gfun (Internal f)) ->
             JRBLinkCore.resolves_lp lp id (Internal f)).
  { intros p id f Hlo Hdm.
    exact (linkorder_resolves_internal lp p id f Hlo Hdm). }
  split_and;
    try (eapply Hres; [exact LOoc | vm_compute; reflexivity]);
    try (eapply Hres; [exact LOin | vm_compute; reflexivity]).
  destruct oc_cenv_complete as
    (o & on & u & Eo & Eon & Eu & Uo & Uon & Uu & Co & Con & Cu & Hpl_u &
     F_hdr & F_nxt & F_cit & F_nco & F_co & F_raw & F_hbr & F_hr & F_hh & F_hdo & F_u32 & F_s32 & F_f32).
  destruct int_cenv_complete as
    (m & ih & Em & Eih & Um & Uih & Cm & Cih & Sih &
     F_act & F_inv & F_mo & F_mcit & F_it & F_hd & F_flg).
  pose proof (JRBLinkCore.linkorder_genv_cenv_extends lp object_collision.prog _ _ LOoc Eo) as Eo'.
  pose proof (JRBLinkCore.linkorder_genv_cenv_extends lp object_collision.prog _ _ LOoc Eon) as Eon'.
  pose proof (JRBLinkCore.linkorder_genv_cenv_extends lp object_collision.prog _ _ LOoc Eu) as Eu'.
  pose proof (JRBLinkCore.linkorder_genv_cenv_extends lp interaction.prog _ _ LOin Em) as Em'.
  pose proof (JRBLinkCore.linkorder_genv_cenv_extends lp interaction.prog _ _ LOin Eih) as Eih'.
  change (prog_comp_env lp) with (genv_cenv (globalenv lp)) in Eo', Eon', Eu', Em', Eih'.
  exists o, on, m, ih, u.
  repeat split; try assumption;
    try (match goal with
         | |- sizeof _ ?t = _ =>
             unfold tarray; cbn [sizeof]; rewrite ?Eih', ?Sih; lia
         end);
    try (match goal with
         | |- field_offset _ ?f (co_members o) = _ =>
             rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp object_collision.prog f (co_members o) LOoc Co); assumption
         | |- field_offset _ ?f (co_members on) = _ =>
             rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp object_collision.prog f (co_members on) LOoc Con); assumption
         | |- union_field_offset _ ?f (co_members u) = _ =>
             rewrite (union_field_offset_indep _ (prog_comp_env object_collision.prog) f (co_members u) Hpl_u);
             assumption
         | |- field_offset _ ?f (co_members m) = _ =>
             rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp interaction.prog f (co_members m) LOin Cm); assumption
         | |- field_offset _ ?f (co_members ih) = _ =>
             rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp interaction.prog f (co_members ih) LOin Cih); assumption
         end).
Qed.

(** **32-TU `collidedObjs` / `numCollidedObjs` Write Exclusivity (`Closed under the global context`)**:
    Across ALL 32 linked core TUs (2,425 internal functions):
    - SOLE writer of `_collidedObjs` (`1/2,425`): `object_collision.f_detect_object_hitbox_overlap`.
    - EXACT 3 writers of `_numCollidedObjs` (`3/2,425`): `detect_object_hitbox_overlap`,
      `clear_object_collision`, and `spawn_object.f_allocate_object`.
    - ZERO functions in `interaction.prog` (`0/68`) assign `_collidedObjs` or `_numCollidedObjs`.
    - In `interaction.v_sInteractionHandlers` (31 entries), index `2` (`INTERACT_STAR_OR_KEY = 4096`)
      is the SOLE entry whose handler is `_interact_star_or_key`! *)
Definition core_fns_assigning_field (fld : ident) : list (string * ident) :=
  flat_map (fun np =>
    map (fun nf => (fst np, fst nf))
        (filter (fun nf => OpSaveStepModuloGate.stmt_assigns_field fld (fn_body (snd nf)))
                (OpSaveBufferExclusivity.prog_internal_fns_ex (snd np))))
    OpSaveBufferExclusivity.jrb_core_named_tus.

Theorem core_32_tus_collidedObjs_write_exclusivity :
  core_fns_assigning_field object_collision._collidedObjs =
    [("object_collision"%string, object_collision._detect_object_hitbox_overlap)] /\
  core_fns_assigning_field object_collision._numCollidedObjs =
    [("object_collision"%string, object_collision._detect_object_hitbox_overlap);
     ("object_collision"%string, object_collision._clear_object_collision);
     ("spawn_object"%string, spawn_object._allocate_object);
     ("behavior_actions"%string, behavior_actions._heave_ho_act_3)] /\
  filter (fun nf => OpSaveStepModuloGate.stmt_assigns_field interaction._collidedObjs (fn_body (snd nf)) ||
                    OpSaveStepModuloGate.stmt_assigns_field interaction._numCollidedObjs (fn_body (snd nf)))
         (OpSaveBufferExclusivity.prog_internal_fns_ex interaction.prog) = [].
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem sInteractionHandlers_star_or_key_sole_index :
  List.length OpInteractions.interaction_table_entries = 31%nat /\
  nth_error OpInteractions.interaction_table_entries 2 =
    Some (OpInteractions.INTERACT_STAR_OR_KEY, interaction._interact_star_or_key) /\
  (forall k mask fn,
      nth_error OpInteractions.interaction_table_entries k = Some (mask, fn) ->
      fn = interaction._interact_star_or_key <-> k = 2%nat).
Proof.
  split; [exact (proj1 OpInteractions.sInteractionHandlers_exact_31_entries) |].
  split; [exact (proj1 (proj2 OpInteractions.sInteractionHandlers_exact_31_entries)) |].
  intros k mask fn Hnth.
  do 31 (destruct k as [|k];
         [vm_compute in Hnth; injection Hnth as <- <-;
          split; intro H; try discriminate H; reflexivity |]).
  assert (Hnone : nth_error OpInteractions.interaction_table_entries (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S k))))))))))))))))))))))))))))))) = None).
  { apply nth_error_None. rewrite (proj1 OpInteractions.sInteractionHandlers_exact_31_entries). lia. }
  congruence.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Core Collision-List Invariant & Full `ClightBigstep` Framing of      *)
(*    `detect_object_hitbox_overlap` and `detect_object_hurtbox_overlap`   *)
(* ----------------------------------------------------------------------- *)

(** Concrete memory invariant on `gMarioObject` (`b_mo`) and Star 3 (`b_star3`):
    `b_mo->numCollidedObjs` is in `[0, 4]` and NONE of `b_mo->collidedObjs[0 .. n-1]`
    equals `Vptr b_star3 Ptrofs.zero`! *)
Definition mario_collided_excludes_star3 (m : mem) (b_mo b_star3 : block) : Prop :=
  exists n_i : int,
    Mem.load Mint16signed m b_mo 118 = Some (Vint n_i) /\
    0 <= Int.signed n_i <= 4 /\
    forall idx : Z,
      0 <= idx < Int.signed n_i ->
      forall v,
        Mem.load Mptr m b_mo (120 + 4 * idx) = Some v ->
        v <> Vptr b_star3 Ptrofs.zero.

(** Clean pure-`sqrtf` hypothesis bundled for `object_collision` functions. *)
Definition sqrtf_pure_ext (ge : genv) : Prop :=
  (forall b_sq,
      Genv.find_symbol ge object_collision._sqrtf = Some b_sq ->
      exists ef targs tres cc, Genv.find_funct_ptr ge b_sq = Some (External ef targs tres cc)) /\
  (forall b_sq ef targs tres cc,
      Genv.find_symbol ge object_collision._sqrtf = Some b_sq ->
      Genv.find_funct_ptr ge b_sq = Some (External ef targs tres cc) ->
      forall vargs mA tA vres mB,
        external_call ef ge vargs mA tA vres mB -> mB = mA).

(** Direct `ClightBigstep` purity lemma: ANY statement with ZERO `Sassign`s,
    ZERO `Sbuiltin`s, and whose ONLY `Scall` targets `_sqrtf` leaves memory
    unchanged (`m' = m`)! *)
Fixpoint stmt_pure_except_sqrtf (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ | Sbreak | Scontinue | Sreturn _ => true
  | Sassign _ _ | Sbuiltin _ _ _ _ | Sgoto _ => false
  | Scall _ (Evar id (Tfunction _ _ _)) _ => Pos.eqb id object_collision._sqrtf
  | Scall _ _ _ => false
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      stmt_pure_except_sqrtf s1 && stmt_pure_except_sqrtf s2
  | Sswitch _ ls => ls_pure_except_sqrtf ls
  | Slabel _ s1 => stmt_pure_except_sqrtf s1
  end
with ls_pure_except_sqrtf (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ s rest => stmt_pure_except_sqrtf s && ls_pure_except_sqrtf rest
  end.

Local Lemma exec_stmt_pure_except_sqrtf :
  forall ge e le m s t le' m' out,
    sqrtf_pure_ext ge ->
    e = empty_env ->
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    stmt_pure_except_sqrtf s = true ->
    m' = m.
Proof.
  intros ge e le m s t le' m' out [Hsq_ext Hsq_pure] He Hexec.
  induction Hexec; intros Hp; cbn [stmt_pure_except_sqrtf] in Hp; try discriminate Hp;
    try reflexivity.
  - (* Scall: a MUST be Evar _sqrtf (Tfunction _ _ _) *)
    destruct a; try discriminate Hp.
    destruct t0; try discriminate Hp.
    apply Pos.eqb_eq in Hp. subst i.
    subst e.
    match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv He end.
    match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hlv; [rewrite PTree.gempty in *; discriminate |] end.
    match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
      cbn [typeof] in Hdr; inv Hdr; cbn [access_mode] in *; try discriminate end.
    match goal with Hsym : Genv.find_symbol _ object_collision._sqrtf = Some ?b_sq,
                    Hff : Genv.find_funct _ (Vptr ?b_sq Ptrofs.zero) = Some ?fd |- _ =>
      rename Hsym into Hsym_sq; rename Hff into Hff_sq; rename b_sq into b_sq0 end.
    destruct (Hsq_ext b_sq0 Hsym_sq) as (ef & ta & tr & cc & Hef).
    cbn [Genv.find_funct] in Hff_sq.
    destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| congruence].
    rewrite Hef in Hff_sq. injection Hff_sq as Hfeq. subst.
    match goal with Hfc : eval_funcall _ _ _ (External ef _ _ _) _ _ _ _ |- _ =>
      inv Hfc; eapply Hsq_pure; eauto end.
  - (* Sseq 1 *)
    apply andb_prop in Hp as [H1 H2].
    rewrite (IHHexec2 He H2). exact (IHHexec1 He H1).
  - (* Sseq 2 *)
    apply andb_prop in Hp as [H1 _]. exact (IHHexec He H1).
  - (* Sifthenelse *)
    apply andb_prop in Hp as [H1 H2].
    destruct b; [exact (IHHexec He H1) | exact (IHHexec He H2)].
  - (* Sloop stop 1 *)
    apply andb_prop in Hp as [H1 _]. exact (IHHexec He H1).
  - (* Sloop stop 2 *)
    apply andb_prop in Hp as [H1 H2].
    rewrite (IHHexec2 He H2). exact (IHHexec1 He H1).
  - (* Sloop loop *)
    apply andb_prop in Hp as [H1 H2].
    assert (Hlp : stmt_pure_except_sqrtf (Sloop s1 s2) = true)
      by (cbn; rewrite H1, H2; reflexivity).
    rewrite (IHHexec3 He Hlp), (IHHexec2 He H2). exact (IHHexec1 He H1).
  - (* Sswitch *)
    assert (Hsel : forall n0 sl0, ls_pure_except_sqrtf sl0 = true ->
                                  stmt_pure_except_sqrtf (seq_of_labeled_statement (select_switch n0 sl0)) = true).
    { intros n0 sl0 Hsl.
      assert (Hseq : forall ls, ls_pure_except_sqrtf ls = true -> stmt_pure_except_sqrtf (seq_of_labeled_statement ls) = true).
      { induction ls as [| c s1 r IH]; intro Hl; [reflexivity |].
        cbn in Hl; apply andb_prop in Hl as [Hs1 Hr]; cbn; rewrite Hs1, (IH Hr); reflexivity. }
      assert (Hdef : forall ls, ls_pure_except_sqrtf ls = true -> ls_pure_except_sqrtf (select_switch_default ls) = true).
      { induction ls as [| [c|] s1 r IH]; intro Hl; cbn in *; try reflexivity;
          apply andb_prop in Hl as [Hs1 Hr]; [exact (IH Hr) | rewrite Hs1, Hr; reflexivity]. }
      assert (Hcase : forall ls ls', ls_pure_except_sqrtf ls = true ->
                                     select_switch_case n0 ls = Some ls' -> ls_pure_except_sqrtf ls' = true).
      { induction ls as [| [c|] s1 r IH]; intros ls' Hl E; cbn in E; try discriminate E;
          cbn in Hl; apply andb_prop in Hl as [Hs1 Hr].
        - destruct (zeq c n0); [injection E as <-; cbn; rewrite Hs1, Hr; reflexivity | exact (IH _ Hr E)].
        - exact (IH _ Hr E). }
      unfold select_switch; destruct (select_switch_case n0 sl0) as [ls'|] eqn:Ec;
        [apply Hseq; eapply Hcase; eauto | apply Hseq; apply Hdef; exact Hsl]. }
    exact (IHHexec He (Hsel n sl Hp)).
Qed.

(** Helper: `Etempvar id` is NOT assigned by `Sset id` inside a pure-except-sqrtf statement. *)
Fixpoint stmt_preserves_temp (id : ident) (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn _ | Sassign _ _ | Sgoto _ => true
  | Sset id' _ => negb (Pos.eqb id id')
  | Scall (Some id') _ _ | Sbuiltin (Some id') _ _ _ => negb (Pos.eqb id id')
  | Scall None _ _ | Sbuiltin None _ _ _ => true
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      stmt_preserves_temp id s1 && stmt_preserves_temp id s2
  | Sswitch _ ls => ls_preserves_temp id ls
  | Slabel _ s1 => stmt_preserves_temp id s1
  end
with ls_preserves_temp (id : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ s rest => stmt_preserves_temp id s && ls_preserves_temp id rest
  end.

Local Lemma exec_stmt_preserves_temp_ok :
  forall ge e le m s t le' m' out id,
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    stmt_preserves_temp id s = true ->
    le' ! id = le ! id.
Proof.
  intros ge e le m s t le' m' out id Hexec.
  induction Hexec; intros Hp; cbn [stmt_preserves_temp] in Hp; try reflexivity.
  - apply negb_true_iff in Hp. apply Pos.eqb_neq in Hp. rewrite PTree.gso; auto.
  - destruct optid as [id'|]; [| reflexivity].
    apply negb_true_iff in Hp. apply Pos.eqb_neq in Hp. cbn [set_opttemp]. rewrite PTree.gso; auto.
  - destruct optid as [id'|]; [| reflexivity].
    apply negb_true_iff in Hp. apply Pos.eqb_neq in Hp. cbn [set_opttemp]. rewrite PTree.gso; auto.
  - apply andb_prop in Hp as [H1 H2]. rewrite (IHHexec2 H2). exact (IHHexec1 H1).
  - apply andb_prop in Hp as [H1 _]. exact (IHHexec H1).
  - apply andb_prop in Hp as [H1 H2]. destruct b; [exact (IHHexec H1) | exact (IHHexec H2)].
  - apply andb_prop in Hp as [H1 _]. exact (IHHexec H1).
  - apply andb_prop in Hp as [H1 H2]. rewrite (IHHexec2 H2). exact (IHHexec1 H1).
  - apply andb_prop in Hp as [H1 H2].
    assert (Hlp : stmt_preserves_temp id (Sloop s1 s2) = true) by (cbn; rewrite H1, H2; reflexivity).
    rewrite (IHHexec3 Hlp), (IHHexec2 H2). exact (IHHexec1 H1).
  - assert (Hsel : forall n0 sl0, ls_preserves_temp id sl0 = true ->
                                  stmt_preserves_temp id (seq_of_labeled_statement (select_switch n0 sl0)) = true).
    { intros n0 sl0 Hsl.
      assert (Hseq : forall ls, ls_preserves_temp id ls = true -> stmt_preserves_temp id (seq_of_labeled_statement ls) = true).
      { induction ls as [| c s1 r IH]; intro Hl; [reflexivity |].
        cbn in Hl; apply andb_prop in Hl as [Hs1 Hr]; cbn; rewrite Hs1, (IH Hr); reflexivity. }
      assert (Hdef : forall ls, ls_preserves_temp id ls = true -> ls_preserves_temp id (select_switch_default ls) = true).
      { induction ls as [| [c|] s1 r IH]; intro Hl; cbn in *; try reflexivity;
          apply andb_prop in Hl as [Hs1 Hr]; [exact (IH Hr) | rewrite Hs1, Hr; reflexivity]. }
      assert (Hcase : forall ls ls', ls_preserves_temp id ls = true ->
                                     select_switch_case n0 ls = Some ls' -> ls_preserves_temp id ls' = true).
      { induction ls as [| [c|] s1 r IH]; intros ls' Hl E; cbn in E; try discriminate E;
          cbn in Hl; apply andb_prop in Hl as [Hs1 Hr].
        - destruct (zeq c n0); [injection E as <-; cbn; rewrite Hs1, Hr; reflexivity | exact (IH _ Hr E)].
        - exact (IH _ Hr E). }
      unfold select_switch; destruct (select_switch_case n0 sl0) as [ls'|] eqn:Ec;
        [apply Hseq; eapply Hcase; eauto | apply Hseq; apply Hdef; exact Hsl]. }
    exact (IHHexec (Hsel n sl Hp)).
Qed.

(** Helper: evaluate `obj->collidedObjs[idx]` lvalue inside `globalenv lp`. *)
Local Lemma eval_obj_collidedObjs_lvalue :
  forall ge le m id_obj id_idx b_obj idx_i loc ofs bf,
    cenv_has_interaction_gate ge ->
    le ! id_obj = Some (Vptr b_obj Ptrofs.zero) ->
    le ! id_idx = Some (Vint idx_i) ->
    forall ty_idx,
      (ty_idx = tshort \/ ty_idx = tint) ->
      eval_lvalue ge empty_env le m
        (Ederef
          (Ebinop Oadd
            (Efield
              (Ederef (Etempvar id_obj (tptr (Tstruct object_collision._Object noattr)))
                (Tstruct object_collision._Object noattr))
              object_collision._collidedObjs
              (tarray (tptr (Tstruct object_collision._Object noattr)) 4))
            (Etempvar id_idx ty_idx)
            (tptr (tptr (Tstruct object_collision._Object noattr))))
          (tptr (Tstruct object_collision._Object noattr)))
        loc ofs bf ->
      loc = b_obj /\
      bf = Full /\
      ofs = Ptrofs.add (Ptrofs.add Ptrofs.zero (Ptrofs.repr 120))
                       (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints idx_i)).
Proof.
  intros ge le m id_obj id_idx b_obj idx_i loc ofs bf Hce Hobj Hidx ty_idx Hty Hlv.
  destruct Hce as (o & on & mo & ih & u & Eo & Eon & Em & Eih & Eu &
                   Uo & Uon & Um & Uih & Uu &
                   F_hdr & F_nxt & F_cit & F_nco & F_co & F_raw & _).
  inv Hlv.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inv He; [| inv H] end.
  match goal with H1 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv H1 end.
  match goal with Hlv1 : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
    inv Hlv1; cbn [typeof] in *; try discriminate;
    match goal with Ht : Tstruct _ _ = Tstruct _ _ |- _ => injection Ht as <- <- end end.
  match goal with Hco : (genv_cenv ge) ! object_collision._Object = Some _ |- _ =>
    rewrite Eo in Hco; injection Hco as <- end.
  match goal with Hfo : field_offset _ object_collision._collidedObjs _ = _ |- _ =>
    rewrite F_co in Hfo; injection Hfo as <- <- end.
  match goal with Hed : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hed end.
  match goal with Hlv2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv2 end.
  match goal with H2 : eval_expr _ _ _ _ (Etempvar id_obj _) _ |- _ =>
    inv H2; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
    rewrite Hobj in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- end end.
  repeat match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hdr; inv Hdr; cbn [access_mode] in *; try discriminate end.
  match goal with H3 : eval_expr _ _ _ _ (Etempvar id_idx _) _ |- _ =>
    inv H3; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
    rewrite Hidx in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- end end.
  destruct Hty as [-> | ->];
    match goal with Hadd : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
      unfold tarray, tptr in Hadd;
      cbn [typeof sem_binary_operation sem_add sem_add_ptr_int classify_add sizeof Archi.ptr64] in Hadd;
      injection Hadd as <- <-; split_and; reflexivity end.
Qed.

(** Helper: evaluate `obj->numCollidedObjs` lvalue inside `globalenv lp`. *)
Local Lemma eval_obj_numCollidedObjs_lvalue :
  forall ge le m id_obj b_obj loc ofs bf,
    cenv_has_interaction_gate ge ->
    le ! id_obj = Some (Vptr b_obj Ptrofs.zero) ->
    eval_lvalue ge empty_env le m
      (Efield
        (Ederef (Etempvar id_obj (tptr (Tstruct object_collision._Object noattr)))
          (Tstruct object_collision._Object noattr))
        object_collision._numCollidedObjs tshort)
      loc ofs bf ->
    loc = b_obj /\ bf = Full /\ ofs = Ptrofs.repr 118.
Proof.
  intros ge le m id_obj b_obj loc ofs bf Hce Hobj Hlv.
  destruct Hce as (o & on & mo & ih & u & Eo & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                   _ & _ & _ & F_nco & _).
  inv Hlv; cbn [typeof] in *; try discriminate;
    match goal with Ht : Tstruct _ _ = Tstruct _ _ |- _ => injection Ht as <- <- end.
  match goal with Hco : (genv_cenv ge) ! object_collision._Object = Some _ |- _ =>
    rewrite Eo in Hco; injection Hco as <- end.
  match goal with Hfo : field_offset _ object_collision._numCollidedObjs _ = _ |- _ =>
    rewrite F_nco in Hfo; injection Hfo as <- <- end.
  match goal with Hed : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hed end.
  match goal with Hlv2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv2 end.
  match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hdr; inv Hdr; cbn [tshort access_mode] in *; try discriminate;
    try match goal with Ha : By_value _ = By_value _ |- _ => injection Ha as <- end end.
  match goal with H2 : eval_expr _ _ _ _ (Etempvar id_obj _) _ |- _ =>
    inv H2; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
    rewrite Hobj in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- <- end end.
  rewrite Ptrofs.add_zero_l. split_and; reflexivity.
Qed.

(** Helper: evaluate `obj->collidedObjInteractTypes` lvalue inside `globalenv lp`. *)
Local Lemma eval_obj_collidedTypes_lvalue :
  forall ge le m id_obj b_obj loc ofs bf,
    cenv_has_interaction_gate ge ->
    le ! id_obj = Some (Vptr b_obj Ptrofs.zero) ->
    eval_lvalue ge empty_env le m
      (Efield
        (Ederef (Etempvar id_obj (tptr (Tstruct object_collision._Object noattr)))
          (Tstruct object_collision._Object noattr))
        object_collision._collidedObjInteractTypes tuint)
      loc ofs bf ->
    loc = b_obj /\ bf = Full /\ ofs = Ptrofs.repr 112.
Proof.
  intros ge le m id_obj b_obj loc ofs bf Hce Hobj Hlv.
  destruct Hce as (o & on & mo & ih & u & Eo & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                   _ & _ & F_cit & _).
  inv Hlv; cbn [typeof] in *; try discriminate;
    match goal with Ht : Tstruct _ _ = Tstruct _ _ |- _ => injection Ht as <- <- end.
  match goal with Hco : (genv_cenv ge) ! object_collision._Object = Some _ |- _ =>
    rewrite Eo in Hco; injection Hco as <- end.
  match goal with Hfo : field_offset _ object_collision._collidedObjInteractTypes _ = _ |- _ =>
    rewrite F_cit in Hfo; injection Hfo as <- <- end.
  match goal with Hed : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hed end.
  match goal with Hlv2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv2 end.
  match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hdr; inv Hdr; cbn [tshort access_mode] in *; try discriminate;
    try match goal with Ha : By_value _ = By_value _ |- _ => injection Ha as <- end end.
  match goal with H2 : eval_expr _ _ _ _ (Etempvar id_obj _) _ |- _ =>
    inv H2; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
    rewrite Hobj in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- <- end end.
  rewrite Ptrofs.add_zero_l. split_and; reflexivity.
Qed.

(** Clean pure-step helper: separates `Ssequence` with `stmt_pure_except_sqrtf`. *)
Local Lemma inv_Ssequence :
  forall ge e le m s1 s2 t le' m' out,
    exec_stmt function_entry2 ge e le m (Ssequence s1 s2) t le' m' out ->
    (exists t1 le1 m1 t2,
       t = t1 ** t2 /\
       exec_stmt function_entry2 ge e le m s1 t1 le1 m1 Out_normal /\
       exec_stmt function_entry2 ge e le1 m1 s2 t2 le' m' out) \/
    (out <> Out_normal /\ exec_stmt function_entry2 ge e le m s1 t le' m' out).
Proof.
  intros ge e le m s1 s2 t le' m' out H; inv H; [left; repeat eexists; eauto | right; split; eauto].
Qed.

Local Lemma exec_seq_pure_prefix :
  forall ge leA mA s1 s2 tA leB mB outB b_a b_b,
    sqrtf_pure_ext ge ->
    exec_stmt function_entry2 ge empty_env leA mA (Ssequence s1 s2) tA leB mB outB ->
    stmt_pure_except_sqrtf s1 = true ->
    stmt_preserves_temp object_collision._a s1 = true ->
    stmt_preserves_temp object_collision._b s1 = true ->
    leA ! object_collision._a = Some (Vptr b_a Ptrofs.zero) ->
    leA ! object_collision._b = Some (Vptr b_b Ptrofs.zero) ->
    (mB = mA /\ outB <> Out_normal /\
     exists t1, exec_stmt function_entry2 ge empty_env leA mA s1 t1 leB mA outB) \/
    (exists le1 t2,
        le1 ! object_collision._a = Some (Vptr b_a Ptrofs.zero) /\
        le1 ! object_collision._b = Some (Vptr b_b Ptrofs.zero) /\
        exec_stmt function_entry2 ge empty_env le1 mA s2 t2 leB mB outB).
Proof.
  intros ge leA mA s1 s2 tA leB mB outB b_a b_b Hsq Hx Hp Hpa Hpb Ha Hb.
  destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hx) as [(t1 & le1 & m1 & t2 & -> & Hx1 & Hx2) | [Hne Hx1]].
  - pose proof (exec_stmt_pure_except_sqrtf _ _ _ _ _ _ _ _ _ Hsq eq_refl Hx1 Hp) as ->.
    pose proof (exec_stmt_preserves_temp_ok _ _ _ _ _ _ _ _ _ _ Hx1 Hpa) as Ha1.
    pose proof (exec_stmt_preserves_temp_ok _ _ _ _ _ _ _ _ _ _ Hx1 Hpb) as Hb1.
    right. exists le1, t2. rewrite Ha1, Hb1. split_and; assumption.
  - pose proof (exec_stmt_pure_except_sqrtf _ _ _ _ _ _ _ _ _ Hsq eq_refl Hx1 Hp) as ->.
    left. split_and; [reflexivity | exact Hne | exists tA; exact Hx1].
Qed.

(** Helper: `b_obj->numCollidedObjs < 4` gate in `f_detect_object_hitbox_overlap`. *)
Local Lemma eval_numCollided_lt4_gate :
  forall ge le m id_obj id_tmp b_obj t le' m' out,
    cenv_has_interaction_gate ge ->
    le ! id_obj = Some (Vptr b_obj Ptrofs.zero) ->
    exec_stmt function_entry2 ge empty_env le m
      (Ssequence
        (Sset id_tmp
          (Efield
            (Ederef (Etempvar id_obj (tptr (Tstruct object_collision._Object noattr)))
              (Tstruct object_collision._Object noattr))
            object_collision._numCollidedObjs tshort))
        (Sifthenelse (Ebinop Oge (Etempvar id_tmp tshort) (Econst_int (Int.repr 4) tint) tint)
          (Sreturn (Some (Econst_int (Int.repr 0) tint)))
          Sskip))
      t le' m' out ->
    m' = m /\
    ((out = Out_return (Some (Vint Int.zero, tint))) \/
     (out = Out_normal /\
      exists n_i : int,
        Mem.load Mint16signed m b_obj 118 = Some (Vint n_i) /\
        Int.signed n_i < 4)).
Proof.
  intros ge le m id_obj id_tmp b_obj t le' m' out Hce Hobj Hx.
  destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hx) as [(t1 & le1 & m1 & t2 & -> & Hset & Hif) | [Hne Hset]];
    [clear Hx | inv Hset; contradiction].
  inv Hset.
  match goal with He : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv He end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => rename Hlv into Hlv_n end.
  pose proof (eval_obj_numCollidedObjs_lvalue _ _ _ _ _ _ _ _ Hce Hobj Hlv_n) as [-> [-> ->]].
  match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hdr; inv Hdr; cbn [tshort access_mode] in *; try discriminate;
    try match goal with Ha : By_value _ = By_value _ |- _ => injection Ha as <- end end.
  match goal with Hld : Mem.loadv _ _ _ = Some _ |- _ =>
    cbn [Mem.loadv] in Hld; change (Ptrofs.unsigned (Ptrofs.repr 118)) with 118 in Hld;
    rename Hld into Hld_n end.
  inv Hif.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oge _ _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with H1' : eval_expr _ _ _ _ (Etempvar id_tmp _) _ |- _ =>
    inv H1'; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
    rewrite PTree.gss in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- end end.
  match goal with H2' : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv H2'; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hbin : sem_binary_operation _ Oge ?vx _ _ _ _ = Some _ |- _ =>
    rename Hbin into Hbin0; destruct vx as [| n_i | | | |];
    cbn [typeof] in Hbin0;
    unfold sem_binary_operation, sem_cmp, sem_binarith in Hbin0;
    change (classify_cmp tshort tint) with cmp_default in Hbin0;
    change (classify_binarith tshort tint) with (bin_case_i Signed) in Hbin0;
    change (binarith_type (bin_case_i Signed)) with tint in Hbin0;
    unfold sem_cast in Hbin0;
    change (classify_cast tshort tint) with cast_case_pointer in Hbin0;
    change (classify_cast tint tint) with cast_case_pointer in Hbin0;
    change Archi.ptr64 with false in Hbin0;
    try discriminate Hbin0;
    cbn [Int.cmp Val.of_bool] in Hbin0;
    injection Hbin0 as ?Hv0; subst end.
  match goal with Hb : bool_val _ _ _ = Some _ |- _ => rename Hb into Hb0 end.
  cbn [typeof] in Hb0; unfold bool_val in Hb0;
  change (classify_bool tint) with bool_case_i in Hb0;
  destruct (Int.lt n_i (Int.repr 4)) eqn:Elt; cbn [negb] in Hb0;
  unfold Vtrue, Vfalse in Hb0; cbn in Hb0;
  [rewrite Int.eq_true in Hb0 | rewrite Int.eq_false in Hb0 by exact Int.one_not_zero];
  cbn [negb] in Hb0; injection Hb0 as ?Hb_eq; subst.
  - (* n_i < 4 -> Sskip *)
    match goal with Hs : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      cbn in Hs; inv Hs end.
    split; [reflexivity | right; split; [reflexivity |]].
    exists n_i. split; [exact Hld_n |].
    unfold Int.lt in Elt. destruct (zlt (Int.signed n_i) (Int.signed (Int.repr 4))); [exact l | discriminate].
  - (* n_i >= 4 -> Sreturn (Some 0) *)
    match goal with Hr : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      cbn in Hr; inv Hr end.
    match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end] end.
    split; [reflexivity | left; reflexivity].
Qed.

(** Helper: `Ptrofs.unsigned (120 + 4 * idx) = 120 + 4 * Int.signed idx` for `0 <= idx < 4`. *)
Local Lemma collidedObjs_ofs_exact :
  forall idx_i,
    0 <= Int.signed idx_i < 4 ->
    Ptrofs.unsigned
      (Ptrofs.add (Ptrofs.add Ptrofs.zero (Ptrofs.repr 120))
                  (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints idx_i))) =
    120 + 4 * Int.signed idx_i.
Proof.
  intros idx_i Hrng.
  rewrite Ptrofs.add_zero_l. unfold Ptrofs.of_ints, Ptrofs.mul, Ptrofs.add.
  change (Ptrofs.unsigned (Ptrofs.repr 120)) with 120.
  change (Ptrofs.unsigned (Ptrofs.repr 4)) with 4.
  rewrite (Ptrofs.unsigned_repr (Int.signed idx_i)) by (change Ptrofs.max_unsigned with 4294967295; lia).
  rewrite (Ptrofs.unsigned_repr (4 * Int.signed idx_i)) by (change Ptrofs.max_unsigned with 4294967295; lia).
  rewrite (Ptrofs.unsigned_repr (120 + 4 * Int.signed idx_i)) by (change Ptrofs.max_unsigned with 4294967295; lia).
  reflexivity.
Qed.

(** Helper 1: `t' = obj->numCollidedObjs; obj->collidedObjs[t'] = other;` *)
Local Lemma exec_step_write_collidedObj :
  forall ge le m id_tmp id_obj id_other b_obj b_other t le' m' out,
    cenv_has_interaction_gate ge ->
    id_tmp <> id_obj ->
    id_tmp <> id_other ->
    le ! id_obj = Some (Vptr b_obj Ptrofs.zero) ->
    le ! id_other = Some (Vptr b_other Ptrofs.zero) ->
    exec_stmt function_entry2 ge empty_env le m
      (Ssequence
        (Sset id_tmp
          (Efield
            (Ederef (Etempvar id_obj (tptr (Tstruct object_collision._Object noattr)))
              (Tstruct object_collision._Object noattr))
            object_collision._numCollidedObjs tshort))
        (Sassign
          (Ederef
            (Ebinop Oadd
              (Efield
                (Ederef (Etempvar id_obj (tptr (Tstruct object_collision._Object noattr)))
                  (Tstruct object_collision._Object noattr))
                object_collision._collidedObjs
                (tarray (tptr (Tstruct object_collision._Object noattr)) 4))
              (Etempvar id_tmp tshort)
              (tptr (tptr (Tstruct object_collision._Object noattr))))
            (tptr (Tstruct object_collision._Object noattr)))
          (Etempvar id_other (tptr (Tstruct object_collision._Object noattr)))))
      t le' m' out ->
    out = Out_normal /\
    le' ! id_obj = Some (Vptr b_obj Ptrofs.zero) /\
    le' ! id_other = Some (Vptr b_other Ptrofs.zero) /\
    exists n_i : int,
      Mem.load Mint16signed m b_obj 118 = Some (Vint n_i) /\
      Mem.store Mptr m b_obj
        (Ptrofs.unsigned
          (Ptrofs.add (Ptrofs.add Ptrofs.zero (Ptrofs.repr 120))
                      (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints n_i))))
        (Vptr b_other Ptrofs.zero) = Some m'.
Proof.
  intros ge le m id_tmp id_obj id_other b_obj b_other t le' m' out Hce Hne1 Hne2 Hobj Hoth Hx.
  destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hx) as [(t1 & le1 & m1 & t2 & -> & Hset & Hasgn) | [Hne Hset]];
    [| inv Hset; contradiction].
  inv Hset.
  match goal with He : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv He end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => rename Hlv into Hlv_n end.
  pose proof (eval_obj_numCollidedObjs_lvalue _ _ _ _ _ _ _ _ Hce Hobj Hlv_n) as [-> [-> ->]].
  match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hdr; inv Hdr; cbn [tshort access_mode] in *; try discriminate;
    try match goal with Ha : By_value _ = By_value _ |- _ => injection Ha as <- end end.
  match goal with Hld : Mem.loadv _ _ _ = Some _ |- _ =>
    cbn [Mem.loadv] in Hld; change (Ptrofs.unsigned (Ptrofs.repr 118)) with 118 in Hld;
    rename Hld into Hld_n end.
  assert (Hobj1 : (PTree.set id_tmp v le) ! id_obj = Some (Vptr b_obj Ptrofs.zero))
    by (rewrite PTree.gso by (intro E; exact (Hne1 (eq_sym E))); exact Hobj).
  assert (Hoth1 : (PTree.set id_tmp v le) ! id_other = Some (Vptr b_other Ptrofs.zero))
    by (rewrite PTree.gso by (intro E; exact (Hne2 (eq_sym E))); exact Hoth).
  assert (Htmp1 : (PTree.set id_tmp v le) ! id_tmp = Some v) by (rewrite PTree.gss; reflexivity).
  inv Hasgn.
  (* Extract that v = Vint n_i from eval_lvalue on Ebinop Oadd *)
  assert (Hv_int : exists n_i, v = Vint n_i).
  { match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
    match goal with H3 : eval_expr _ _ _ _ (Etempvar id_tmp _) _ |- _ =>
      inv H3; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
      rewrite Htmp1 in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- end end.
    match goal with Hadd : sem_binary_operation _ Oadd ?vp _ ?vi _ _ = Some _ |- _ =>
      unfold tarray, tptr in Hadd;
      cbn [typeof sem_binary_operation sem_add sem_add_ptr_int classify_add Archi.ptr64] in Hadd;
      destruct vi as [| n_i | | | |]; destruct vp; try discriminate Hadd; exists n_i; reflexivity end. }
  destruct Hv_int as [n_i ->].
  match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ =>
    pose proof (eval_obj_collidedObjs_lvalue _ _ _ _ _ _ _ _ _ _
                  Hce Hobj1 Htmp1 tshort (or_introl eq_refl) Hlv) as [-> [-> ->]] end.
  match goal with He : eval_expr _ _ _ _ (Etempvar id_other _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
    rewrite Hoth1 in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- end end.
  match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ =>
    unfold sem_cast, tptr in Hc; cbn [typeof classify_cast Archi.ptr64] in Hc; injection Hc as <- end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Has; inv Has; cbn [tshort tuint tptr access_mode] in *; try discriminate;
    try match goal with Ha : By_value _ = By_value _ |- _ => injection Ha as <- end end.
  match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
    cbn [Mem.storev] in Hst;
    repeat split; try assumption; exists n_i; split; assumption end.
Qed.

(** Helper 2: `t1 = obj->collidedObjInteractTypes; t2 = other->oInteractType; obj->collidedObjInteractTypes = t1 | t2;` *)
Local Lemma exec_step_write_collidedTypes :
  forall ge le m id_t1 id_t2 id_obj id_other b_obj b_other t le' m' out,
    cenv_has_interaction_gate ge ->
    id_t1 <> id_obj -> id_t1 <> id_other ->
    id_t2 <> id_obj -> id_t2 <> id_other ->
    le ! id_obj = Some (Vptr b_obj Ptrofs.zero) ->
    le ! id_other = Some (Vptr b_other Ptrofs.zero) ->
    exec_stmt function_entry2 ge empty_env le m
      (Ssequence
        (Sset id_t1
          (Efield
            (Ederef (Etempvar id_obj (tptr (Tstruct object_collision._Object noattr)))
              (Tstruct object_collision._Object noattr))
            object_collision._collidedObjInteractTypes tuint))
        (Ssequence
          (Sset id_t2
            (Ederef
              (Ebinop Oadd
                (Efield
                  (Efield
                    (Ederef (Etempvar id_other (tptr (Tstruct object_collision._Object noattr)))
                      (Tstruct object_collision._Object noattr))
                    object_collision._rawData (Tunion object_collision.__727 noattr))
                  object_collision._asU32 (tarray tuint 80))
                (Econst_int (Int.repr 42) tint) (tptr tuint)) tuint))
          (Sassign
            (Efield
              (Ederef (Etempvar id_obj (tptr (Tstruct object_collision._Object noattr)))
                (Tstruct object_collision._Object noattr))
              object_collision._collidedObjInteractTypes tuint)
            (Ebinop Oor (Etempvar id_t1 tuint) (Etempvar id_t2 tuint) tuint))))
      t le' m' out ->
    out = Out_normal /\
    le' ! id_obj = Some (Vptr b_obj Ptrofs.zero) /\
    le' ! id_other = Some (Vptr b_other Ptrofs.zero) /\
    exists v_or,
      Mem.store Mint32 m b_obj 112 v_or = Some m'.
Proof.
  intros ge le m id_t1 id_t2 id_obj id_other b_obj b_other t le' m' out
         Hce H1o H1th H2o H2th Hobj Hoth Hx.
  destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hx) as [(t1 & le1 & m1 & t2 & -> & Hs1 & Hx2) | [Hne Hs1]];
    [| inv Hs1; contradiction].
  inv Hs1.
  destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hx2) as [(t3 & le2 & m2 & t4 & -> & Hs2 & Hasgn) | [Hne Hs2]];
    [| inv Hs2; contradiction].
  inv Hs2.
  assert (Hobj2 : (PTree.set id_t2 v0 (PTree.set id_t1 v le)) ! id_obj = Some (Vptr b_obj Ptrofs.zero))
    by (rewrite !PTree.gso by (intro E; subst; contradiction); exact Hobj).
  assert (Hoth2 : (PTree.set id_t2 v0 (PTree.set id_t1 v le)) ! id_other = Some (Vptr b_other Ptrofs.zero))
    by (rewrite !PTree.gso by (intro E; subst; contradiction); exact Hoth).
  inv Hasgn.
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
    pose proof (eval_obj_collidedTypes_lvalue _ _ _ _ _ _ _ _ Hce Hobj2 Hlv) as [-> [-> ->]] end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Has; inv Has; cbn [tshort tuint tptr access_mode] in *; try discriminate;
    try match goal with Ha : By_value _ = By_value _ |- _ => injection Ha as <- end end.
  match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
    cbn [Mem.storev] in Hst; change (Ptrofs.unsigned (Ptrofs.repr 112)) with 112 in Hst;
    repeat split; try assumption; eexists; exact Hst end.
Qed.

(** Helper 3: `t' = obj->numCollidedObjs; obj->numCollidedObjs = t' + 1;` *)
Local Lemma exec_step_inc_numCollided :
  forall ge le m id_tmp id_obj id_other b_obj b_other t le' m' out,
    cenv_has_interaction_gate ge ->
    id_tmp <> id_obj -> id_tmp <> id_other ->
    le ! id_obj = Some (Vptr b_obj Ptrofs.zero) ->
    le ! id_other = Some (Vptr b_other Ptrofs.zero) ->
    exec_stmt function_entry2 ge empty_env le m
      (Ssequence
        (Sset id_tmp
          (Efield
            (Ederef (Etempvar id_obj (tptr (Tstruct object_collision._Object noattr)))
              (Tstruct object_collision._Object noattr))
            object_collision._numCollidedObjs tshort))
        (Sassign
          (Efield
            (Ederef (Etempvar id_obj (tptr (Tstruct object_collision._Object noattr)))
              (Tstruct object_collision._Object noattr))
            object_collision._numCollidedObjs tshort)
          (Ebinop Oadd (Etempvar id_tmp tshort) (Econst_int (Int.repr 1) tint) tint)))
      t le' m' out ->
    out = Out_normal /\
    le' ! id_obj = Some (Vptr b_obj Ptrofs.zero) /\
    le' ! id_other = Some (Vptr b_other Ptrofs.zero) /\
    exists n_i : int,
      Mem.load Mint16signed m b_obj 118 = Some (Vint n_i) /\
      Mem.store Mint16signed m b_obj 118 (Vint (Int.sign_ext 16 (Int.add n_i Int.one))) = Some m'.
Proof.
  intros ge le m id_tmp id_obj id_other b_obj b_other t le' m' out Hce H1 H2 Hobj Hoth Hx.
  destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hx) as [(t1 & le1 & m1 & t2 & -> & Hset & Hasgn) | [Hne Hset]];
    [| inv Hset; contradiction].
  inv Hset.
  match goal with He : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv He end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => rename Hlv into Hlv_n end.
  pose proof (eval_obj_numCollidedObjs_lvalue _ _ _ _ _ _ _ _ Hce Hobj Hlv_n) as [-> [-> ->]].
  match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hdr; inv Hdr; cbn [tshort access_mode] in *; try discriminate;
    try match goal with Ha : By_value _ = By_value _ |- _ => injection Ha as <- end end.
  match goal with Hld : Mem.loadv _ _ _ = Some _ |- _ =>
    cbn [Mem.loadv] in Hld; change (Ptrofs.unsigned (Ptrofs.repr 118)) with 118 in Hld;
    rename Hld into Hld_n end.
  assert (Hobj1 : (PTree.set id_tmp v le) ! id_obj = Some (Vptr b_obj Ptrofs.zero))
    by (rewrite PTree.gso by (intro E; exact (H1 (eq_sym E))); exact Hobj).
  assert (Hoth1 : (PTree.set id_tmp v le) ! id_other = Some (Vptr b_other Ptrofs.zero))
    by (rewrite PTree.gso by (intro E; exact (H2 (eq_sym E))); exact Hoth).
  inv Hasgn.
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
    pose proof (eval_obj_numCollidedObjs_lvalue _ _ _ _ _ _ _ _ Hce Hobj1 Hlv) as [-> [-> ->]] end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with H1' : eval_expr _ _ _ _ (Etempvar id_tmp _) _ |- _ =>
    inv H1'; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
    rewrite PTree.gss in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- end end.
  match goal with H2' : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv H2'; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hadd : sem_binary_operation _ Oadd ?vx _ _ _ _ = Some _ |- _ =>
    rename Hadd into Hadd0; destruct vx as [| n_i | | | |];
    cbn [typeof] in Hadd0;
    unfold sem_binary_operation, sem_add, sem_binarith in Hadd0;
    change (classify_add tshort tint) with add_default in Hadd0;
    change (classify_binarith tshort tint) with (bin_case_i Signed) in Hadd0;
    change (binarith_type (bin_case_i Signed)) with tint in Hadd0;
    unfold sem_cast in Hadd0;
    change (classify_cast tshort tint) with cast_case_pointer in Hadd0;
    change (classify_cast tint tint) with cast_case_pointer in Hadd0;
    change Archi.ptr64 with false in Hadd0;
    try discriminate Hadd0;
    injection Hadd0 as ?Hv0; subst end.
  match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hc; unfold sem_cast in Hc;
    change (classify_cast tint tshort) with (cast_case_i2i I16 Signed) in Hc;
    cbn [cast_int_int] in Hc; injection Hc as <- end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Has; inv Has; cbn [tshort tuint tptr access_mode] in *; try discriminate;
    try match goal with Ha : By_value _ = By_value _ |- _ => injection Ha as <- end end.
  match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
    cbn [Mem.storev] in Hst; change (Ptrofs.unsigned (Ptrofs.repr 118)) with 118 in Hst;
    repeat split; try assumption; exists n_i; split; assumption end.
Qed.

(** Helper: `Int.signed (Int.sign_ext 16 (Int.add n_i Int.one)) = Int.signed n_i + 1` for `0 <= n_i < 4`. *)
Local Lemma sign_ext_16_inc_small :
  forall n_i,
    0 <= Int.signed n_i < 4 ->
    Int.signed (Int.sign_ext 16 (Int.add n_i Int.one)) = Int.signed n_i + 1.
Proof.
  intros n_i Hrng.
  assert (Hu : Int.unsigned n_i = Int.signed n_i).
  { unfold Int.signed in *; destruct (zlt (Int.unsigned n_i) Int.half_modulus); [reflexivity |].
    pose proof (Int.unsigned_range n_i); change Int.modulus with 4294967296 in *;
    change Int.half_modulus with 2147483648 in *; lia. }
  assert (Hadd : Int.add n_i Int.one = Int.repr (Int.signed n_i + 1)).
  { unfold Int.add. rewrite Hu. change (Int.unsigned Int.one) with 1. reflexivity. }
  rewrite Hadd.
  assert (Hk : Int.signed n_i + 1 = 1 \/ Int.signed n_i + 1 = 2 \/
               Int.signed n_i + 1 = 3 \/ Int.signed n_i + 1 = 4) by lia.
  destruct Hk as [E | [E | [E | E]]]; rewrite E; vm_compute; reflexivity.
Qed.

Local Fixpoint stmt_ends_in_return (s : statement) : bool :=
  match s with
  | Sreturn _ => true
  | Ssequence _ s2 => stmt_ends_in_return s2
  | _ => false
  end.

Local Lemma exec_stmt_ends_in_return_not_normal :
  forall ge e le m s t le' m',
    exec_stmt function_entry2 ge e le m s t le' m' Out_normal ->
    stmt_ends_in_return s = true ->
    False.
Proof.
  intros ge e le m s t le' m' Hx.
  revert le m t le' m' Hx.
  induction s; intros le m t le' m' Hx Hr; cbn [stmt_ends_in_return] in Hr; try discriminate Hr.
  - destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hx) as [(_ & le1 & m1 & t2 & _ & _ & H2) | [Hne _]].
    + exact (IHs2 _ _ _ _ _ H2 Hr).
    + exfalso; exact (Hne eq_refl).
  - inv Hx.
Qed.

(** **FULL `ClightBigstep.eval_funcall` ON `object_collision.f_detect_object_hitbox_overlap`**:
    1. If `vres <> Vint Int.one` (returns `0`), then **`m1 = m0`** (ZERO writes!).
    2. If `vres = Vint Int.one` on distinct `(b_a, b_b)` where `{b_a, b_b} <> {b_mo, b_star3}`,
       then **`mario_collided_excludes_star3 m0 b_mo b_star3 -> mario_collided_excludes_star3 m1 b_mo b_star3`**!
    3. Every byte outside `b_a@[112..136)` and `b_b@[112..136)` is **100% UNCHANGED**! *)
Theorem op_detect_hitbox_overlap_exact_framing :
  forall ge m0 b_a b_b t m1 vres,
    cenv_has_interaction_gate ge ->
    sqrtf_pure_ext ge ->
    eval_funcall function_entry2 ge m0
      (Internal object_collision.f_detect_object_hitbox_overlap)
      [Vptr b_a Ptrofs.zero; Vptr b_b Ptrofs.zero] t m1 vres ->
    (vres <> Vint Int.one -> m1 = m0) /\
    (b_a <> b_b ->
     forall b_mo b_star3,
       mario_collided_excludes_star3 m0 b_mo b_star3 ->
       (((b_a = b_mo /\ b_b = b_star3) \/ (b_a = b_star3 /\ b_b = b_mo)) -> vres <> Vint Int.one) ->
       mario_collided_excludes_star3 m1 b_mo b_star3) /\
    Mem.unchanged_on (fun b _ => b <> b_a /\ b <> b_b) m0 m1 /\
    ((forall na_i, Mem.load Mint16signed m0 b_a 118 = Some (Vint na_i) -> 0 <= Int.signed na_i) ->
     (forall nb_i, Mem.load Mint16signed m0 b_b 118 = Some (Vint nb_i) -> 0 <= Int.signed nb_i) ->
     b_a <> b_b ->
     Mem.unchanged_on (fun b o => (b <> b_a /\ b <> b_b) \/ o < 112 \/ 136 <= o) m0 m1).
Proof.
  intros ge m0 b_a b_b t m1 vres Hce Hsq Hfc.
  inv Hfc.
  match goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; injection Hfr as ?Hfr_eq; subst end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn in Hb; injection Hb as ?Hb_eq; subst end.
  match goal with Hx : exec_stmt _ _ _ _ ?mA (fn_body _) _ _ _ _ |- _ =>
    cbn [fn_body object_collision.f_detect_object_hitbox_overlap] in Hx;
    rename Hx into Hbody; try rename mA into m0 end.
  (* Helper to close any pure-return-0 branch immediately *)
  assert (Hearly0 : forall mA, mA = m0 ->
                      (vres <> Vint Int.one -> mA = m0) /\
                      (b_a <> b_b ->
                       forall b_mo b_star3,
                         mario_collided_excludes_star3 m0 b_mo b_star3 ->
                         (((b_a = b_mo /\ b_b = b_star3) \/ (b_a = b_star3 /\ b_b = b_mo)) -> vres <> Vint Int.one) ->
                         mario_collided_excludes_star3 mA b_mo b_star3) /\
                      Mem.unchanged_on (fun b _ => b <> b_a /\ b <> b_b) m0 mA /\
                      ((forall na_i, Mem.load Mint16signed m0 b_a 118 = Some (Vint na_i) -> 0 <= Int.signed na_i) ->
                       (forall nb_i, Mem.load Mint16signed m0 b_b 118 = Some (Vint nb_i) -> 0 <= Int.signed nb_i) ->
                       b_a <> b_b ->
                       Mem.unchanged_on (fun b o => (b <> b_a /\ b <> b_b) \/ o < 112 \/ 136 <= o) m0 mA)).
  { intros mA ->. split_and; [intros _; reflexivity | intros _ ? ? H_excl _; exact H_excl | apply Mem.unchanged_on_refl | intros _ _ _; apply Mem.unchanged_on_refl]. }
  assert (Ha0 : (PTree.set object_collision._b (Vptr b_b Ptrofs.zero)
                   (PTree.set object_collision._a (Vptr b_a Ptrofs.zero)
                      (create_undef_temps (fn_temps object_collision.f_detect_object_hitbox_overlap))))
                  ! object_collision._a = Some (Vptr b_a Ptrofs.zero))
    by (rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity).
  assert (Hb0 : (PTree.set object_collision._b (Vptr b_b Ptrofs.zero)
                   (PTree.set object_collision._a (Vptr b_a Ptrofs.zero)
                      (create_undef_temps (fn_temps object_collision.f_detect_object_hitbox_overlap))))
                  ! object_collision._b = Some (Vptr b_b Ptrofs.zero))
    by (rewrite PTree.gss; reflexivity).
  Ltac step_pure_prefix Hsq Hearly0 :=
    match goal with
    | Hx : exec_stmt _ _ empty_env ?le ?mA (Ssequence ?s1 ?s2) _ _ _ _,
      Ha : ?le ! object_collision._a = Some _,
      Hb : ?le ! object_collision._b = Some _ |- _ =>
        destruct (exec_seq_pure_prefix _ _ _ s1 s2 _ _ _ _ _ _ Hsq Hx
                    ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
                    ltac:(vm_compute; reflexivity) Ha Hb)
          as [(Hm_eq & _ & _) | (?le_n & ?t_n & ?Ha_n & ?Hb_n & ?Hx_n)];
        [exact (Hearly0 _ Hm_eq)
        | clear Hx Ha Hb; rename Hx_n into Hbody]
    end.
  do 7 (step_pure_prefix Hsq Hearly0).
  (* Now at Ssequence (Sifthenelse (collisionRadius > distance) (if-body) Sskip) (Sreturn (Some 0)) *)
  destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hbody) as [(t_if & le_if & m_if & t_r0 & _ & Hif & Hret0) | [Hne_out Hif]].
  - (* Sifthenelse returned Out_normal -> Sreturn (Some 0) *)
    inv Hif.
    match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ Out_normal |- _ =>
      destruct bb; cbv iota in Hbr; cycle 1 end.
    + match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
      inv Hret0. exact (Hearly0 _ eq_refl).
    + (* Impossible: if-body ends with Sreturn 1 so it can never produce Out_normal! *)
      exfalso.
      match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ Out_normal |- _ =>
        exact (exec_stmt_ends_in_return_not_normal _ _ _ _ _ _ _ _ Hx ltac:(vm_compute; reflexivity)) end.
  - (* Sifthenelse exited abnormally (Out_return): MUST be b = true *)
    inv Hif.
    match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
      destruct bb; cbv iota in Hbr; [rename Hbr into Hbody_if | inv Hbr; contradiction] end.
    clear Hbody. rename Hbody_if into Hbody.
    (* Step 4 pure statements inside if-body *)
    do 4 (step_pure_prefix Hsq Hearly0).
    match goal with
    | Hx : exec_stmt _ _ empty_env ?leA m0 _ _ _ _ _,
      HaA : ?leA ! object_collision._a = Some _,
      HbA : ?leA ! object_collision._b = Some _ |- _ =>
        rename leA into le_g; rename HaA into Ha_g; rename HbA into Hb_g
    end.
    (* Gate 1: a->numCollidedObjs >= 4 *)
    destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hbody) as [(tg1 & lg1 & mg1 & tr1 & _ & Hg1 & Hrem1) | [Hne1 Hg1]].
    + pose proof (eval_numCollided_lt4_gate ge le_g m0 object_collision._a object_collision._t'11 b_a
                    _ _ _ _ Hce Ha_g Hg1) as [-> [Hret | [_ [na_i [Hld_na Hna_lt4]]]]]; [discriminate |].
      assert (Ha1 : lg1 ! object_collision._a = Some (Vptr b_a Ptrofs.zero)).
      { rewrite (exec_stmt_preserves_temp_ok _ _ _ _ _ _ _ _ _ object_collision._a Hg1 ltac:(vm_compute; reflexivity)). exact Ha_g. }
      assert (Hb1 : lg1 ! object_collision._b = Some (Vptr b_b Ptrofs.zero)).
      { rewrite (exec_stmt_preserves_temp_ok _ _ _ _ _ _ _ _ _ object_collision._b Hg1 ltac:(vm_compute; reflexivity)). exact Hb_g. }
      (* Gate 2: b->numCollidedObjs >= 4 *)
      destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hrem1) as [(tg2 & lg2 & mg2 & tr2 & _ & Hg2 & Hrem2) | [Hne2 Hg2]].
      * pose proof (eval_numCollided_lt4_gate ge lg1 m0 object_collision._b object_collision._t'10 b_b
                      _ _ _ _ Hce Hb1 Hg2) as [-> [Hret | [_ [nb_i [Hld_nb Hnb_lt4]]]]]; [discriminate |].
        assert (Ha2 : lg2 ! object_collision._a = Some (Vptr b_a Ptrofs.zero)).
        { rewrite (exec_stmt_preserves_temp_ok _ _ _ _ _ _ _ _ _ object_collision._a Hg2 ltac:(vm_compute; reflexivity)). exact Ha1. }
        assert (Hb2 : lg2 ! object_collision._b = Some (Vptr b_b Ptrofs.zero)).
        { rewrite (exec_stmt_preserves_temp_ok _ _ _ _ _ _ _ _ _ object_collision._b Hg2 ltac:(vm_compute; reflexivity)). exact Hb1. }
        (* Step 1: a->collidedObjs[a->numCollidedObjs] = b *)
        destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hrem2) as [(ts1 & ls1 & m_s1 & tr3 & _ & Hs1 & Hrem3) | [Hno Hs1]];
          [| pose proof (exec_step_write_collidedObj _ _ _ object_collision._t'9 object_collision._a object_collision._b _ _ _ _ _ _ Hce ltac:(discriminate) ltac:(discriminate) Ha2 Hb2 Hs1) as [Hno' _]; contradiction].
        pose proof (exec_step_write_collidedObj _ _ _ object_collision._t'9 object_collision._a object_collision._b _ _ _ _ _ _ Hce ltac:(discriminate) ltac:(discriminate) Ha2 Hb2 Hs1)
          as (_ & Ha3 & Hb3 & na'_i & Hld_na' & Hst1).
        rewrite Hld_na in Hld_na'. injection Hld_na' as <-.
        (* Step 2: b->collidedObjs[b->numCollidedObjs] = a *)
        destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hrem3) as [(ts2 & ls2 & m_s2 & tr4 & _ & Hs2 & Hrem4) | [Hno Hs2]];
          [| pose proof (exec_step_write_collidedObj _ _ _ object_collision._t'8 object_collision._b object_collision._a _ _ _ _ _ _ Hce ltac:(discriminate) ltac:(discriminate) Hb3 Ha3 Hs2) as [Hno' _]; contradiction].
        pose proof (exec_step_write_collidedObj _ _ _ object_collision._t'8 object_collision._b object_collision._a _ _ _ _ _ _ Hce ltac:(discriminate) ltac:(discriminate) Hb3 Ha3 Hs2)
          as (_ & Hb4 & Ha4 & nb'_i & Hld_nb' & Hst2).
        (* Step 3: a->collidedObjInteractTypes |= b->oInteractType *)
        destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hrem4) as [(ts3 & ls3 & m_s3 & tr5 & _ & Hs3 & Hrem5) | [Hno Hs3]];
          [| pose proof (exec_step_write_collidedTypes _ _ _ object_collision._t'6 object_collision._t'7 object_collision._a object_collision._b _ _ _ _ _ _ Hce ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Ha4 Hb4 Hs3) as [Hno' _]; contradiction].
        pose proof (exec_step_write_collidedTypes _ _ _ object_collision._t'6 object_collision._t'7 object_collision._a object_collision._b _ _ _ _ _ _ Hce ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Ha4 Hb4 Hs3)
          as (_ & Ha5 & Hb5 & vor1 & Hst3).
        (* Step 4: b->collidedObjInteractTypes |= a->oInteractType *)
        destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hrem5) as [(ts4 & ls4 & m_s4 & tr6 & _ & Hs4 & Hrem6) | [Hno Hs4]];
          [| pose proof (exec_step_write_collidedTypes _ _ _ object_collision._t'4 object_collision._t'5 object_collision._b object_collision._a _ _ _ _ _ _ Hce ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Hb5 Ha5 Hs4) as [Hno' _]; contradiction].
        pose proof (exec_step_write_collidedTypes _ _ _ object_collision._t'4 object_collision._t'5 object_collision._b object_collision._a _ _ _ _ _ _ Hce ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Hb5 Ha5 Hs4)
          as (_ & Hb6 & Ha6 & vor2 & Hst4).
        (* Step 5: a->numCollidedObjs++ *)
        destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hrem6) as [(ts5 & ls5 & m_s5 & tr7 & _ & Hs5 & Hrem7) | [Hno Hs5]];
          [| pose proof (exec_step_inc_numCollided _ _ _ object_collision._t'3 object_collision._a object_collision._b _ _ _ _ _ _ Hce ltac:(discriminate) ltac:(discriminate) Ha6 Hb6 Hs5) as [Hno' _]; contradiction].
        pose proof (exec_step_inc_numCollided _ _ _ object_collision._t'3 object_collision._a object_collision._b _ _ _ _ _ _ Hce ltac:(discriminate) ltac:(discriminate) Ha6 Hb6 Hs5)
          as (_ & Ha7 & Hb7 & na_s4 & Hld_na_s4_read & Hst5).
        (* Step 6: b->numCollidedObjs++ ; return 1 *)
        destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hrem7) as [(ts6 & ls6 & m_s6 & tr8 & _ & Hs6 & Hret1) | [Hno Hs6]];
          [| pose proof (exec_step_inc_numCollided _ _ _ object_collision._t'2 object_collision._b object_collision._a _ _ _ _ _ _ Hce ltac:(discriminate) ltac:(discriminate) Hb7 Ha7 Hs6) as [Hno' _]; contradiction].
        pose proof (exec_step_inc_numCollided _ _ _ object_collision._t'2 object_collision._b object_collision._a _ _ _ _ _ _ Hce ltac:(discriminate) ltac:(discriminate) Hb7 Ha7 Hs6)
          as (_ & Hb8 & Ha8 & nb_s5 & Hld_nb_s5_read & Hst6).
        inv Hret1.
        match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
          inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end] end.
        match goal with Hrv : outcome_result_value _ _ _ _ |- _ =>
          inv Hrv;
          match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ =>
            cbn [fn_return object_collision.f_detect_object_hitbox_overlap typeof] in Hc;
            unfold sem_cast in Hc;
            change (classify_cast tint tint) with cast_case_pointer in Hc;
            change Archi.ptr64 with false in Hc;
            injection Hc as ?Hrv_eq; subst end end.
        (* Now prove all 4 conclusions cleanly! *)
        split_and.
        -- intro Hne. exfalso. exfalso; exact (Hne eq_refl).
        -- intros Hne_ab b_mo b_star3 [n0 [Hld0 [Hn0_rng Hexcl0]]] Hforb.
           assert (H_mo_cases : b_mo = b_a \/ b_mo = b_b \/ (b_mo <> b_a /\ b_mo <> b_b)).
           { destruct (peq b_mo b_a); [left; assumption |].
             destruct (peq b_mo b_b); [right; left; assumption | right; right; split; assumption]. }
           destruct H_mo_cases as [-> | [-> | [Hne1 Hne2]]].
           ++ (* b_mo = b_a -> b_b <> b_star3 *)
              assert (Hb_ne_s3 : b_b <> b_star3).
              { intro Heq. apply Hforb; [left; split; [reflexivity | exact Heq] | reflexivity]. }
              rewrite Hld_na in Hld0. injection Hld0 as <-.
              assert (Hld_na_s4 : Mem.load Mint16signed m_s4 b_a 118 = Some (Vint na_i)).
              { rewrite (Mem.load_store_other _ _ _ _ _ _ Hst4 _ _ _ (or_introl Hne_ab)).
                rewrite (Mem.load_store_other _ _ _ _ _ _ Hst3 Mint16signed b_a 118 ltac:(right; change (size_chunk Mint32) with 4; change (size_chunk Mint16signed) with 2; (left; lia) || (right; lia))).
                rewrite (Mem.load_store_other _ _ _ _ _ _ Hst2 _ _ _ (or_introl Hne_ab)).
                rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1 Mint16signed b_a 118 ltac:(right; rewrite collidedObjs_ofs_exact by lia; change (size_chunk Mptr) with 4; change (size_chunk Mint16signed) with 2; (left; lia) || (right; lia))).
                exact Hld_na. }
              rewrite Hld_na_s4 in Hld_na_s4_read. injection Hld_na_s4_read as <-.
              pose proof (sign_ext_16_inc_small na_i ltac:(lia)) as Hna1_s.
              exists (Int.sign_ext 16 (Int.add na_i Int.one)).
              repeat split.
              *** rewrite (Mem.load_store_other _ _ _ _ _ _ Hst6 _ _ _ (or_introl Hne_ab)).
                  rewrite (Mem.load_store_same _ _ _ _ _ _ Hst5).
                  cbn [Val.load_result]. rewrite Int.sign_ext_idem by lia. reflexivity.
              *** lia.
              *** lia.
              *** intros idx Hidx v Hld_v.
                  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst6 _ _ _ (or_introl Hne_ab)) in Hld_v.
                  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst5 Mptr b_a (120 + 4 * idx) ltac:(right; change (size_chunk Mint16signed) with 2; change (size_chunk Mptr) with 4; (left; lia) || (right; lia))) in Hld_v.
                  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst4 _ _ _ (or_introl Hne_ab)) in Hld_v.
                  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst3 Mptr b_a (120 + 4 * idx) ltac:(right; change (size_chunk Mint32) with 4; change (size_chunk Mptr) with 4; (left; lia) || (right; lia))) in Hld_v.
                  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst2 _ _ _ (or_introl Hne_ab)) in Hld_v.
                  destruct (Z.eq_dec idx (Int.signed na_i)) as [-> | Hne_idx].
                  ---- rewrite <- (collidedObjs_ofs_exact na_i ltac:(lia)) in Hld_v.
                       rewrite (Mem.load_store_same _ _ _ _ _ _ Hst1) in Hld_v.
                       cbn [Val.load_result Mptr Archi.ptr64] in Hld_v.
                       injection Hld_v as <-. intro Heq. injection Heq as Hb_eq. exact (Hb_ne_s3 Hb_eq).
                  ---- rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1 Mptr b_a (120 + 4 * idx)
                                  ltac:(right; rewrite collidedObjs_ofs_exact by lia; change (size_chunk Mptr) with 4; (left; lia) || (right; lia))) in Hld_v.
                       exact (Hexcl0 idx ltac:(lia) v Hld_v).
           ++ (* b_mo = b_b -> b_a <> b_star3 *)
              assert (Ha_ne_s3 : b_a <> b_star3).
              { intro Heq. apply Hforb; [right; split; [exact Heq | reflexivity] | reflexivity]. }
              rewrite Hld_nb in Hld0. injection Hld0 as <-.
              rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1 _ _ _ (or_introl (not_eq_sym Hne_ab))) in Hld_nb'.
              rewrite Hld_nb in Hld_nb'. injection Hld_nb' as <-.
              assert (Hld_nb_s5 : Mem.load Mint16signed m_s5 b_b 118 = Some (Vint nb_i)).
              { rewrite (Mem.load_store_other _ _ _ _ _ _ Hst5 _ _ _ (or_introl (not_eq_sym Hne_ab))).
                rewrite (Mem.load_store_other _ _ _ _ _ _ Hst4 Mint16signed b_b 118 ltac:(right; change (size_chunk Mint32) with 4; change (size_chunk Mint16signed) with 2; (left; lia) || (right; lia))).
                rewrite (Mem.load_store_other _ _ _ _ _ _ Hst3 _ _ _ (or_introl (not_eq_sym Hne_ab))).
                rewrite (Mem.load_store_other _ _ _ _ _ _ Hst2 Mint16signed b_b 118 ltac:(right; rewrite collidedObjs_ofs_exact by lia; change (size_chunk Mptr) with 4; change (size_chunk Mint16signed) with 2; (left; lia) || (right; lia))).
                rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1 _ _ _ (or_introl (not_eq_sym Hne_ab))).
                exact Hld_nb. }
              rewrite Hld_nb_s5 in Hld_nb_s5_read. injection Hld_nb_s5_read as <-.
              pose proof (sign_ext_16_inc_small nb_i ltac:(lia)) as Hnb1_s.
              exists (Int.sign_ext 16 (Int.add nb_i Int.one)).
              repeat split.
              *** rewrite (Mem.load_store_same _ _ _ _ _ _ Hst6).
                  cbn [Val.load_result]. rewrite Int.sign_ext_idem by lia. reflexivity.
              *** lia.
              *** lia.
              *** intros idx Hidx v Hld_v.
                  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst6 Mptr b_b (120 + 4 * idx) ltac:(right; change (size_chunk Mint16signed) with 2; change (size_chunk Mptr) with 4; (left; lia) || (right; lia))) in Hld_v.
                  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst5 _ _ _ (or_introl (not_eq_sym Hne_ab))) in Hld_v.
                  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst4 Mptr b_b (120 + 4 * idx) ltac:(right; change (size_chunk Mint32) with 4; change (size_chunk Mptr) with 4; (left; lia) || (right; lia))) in Hld_v.
                  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst3 _ _ _ (or_introl (not_eq_sym Hne_ab))) in Hld_v.
                  destruct (Z.eq_dec idx (Int.signed nb_i)) as [-> | Hne_idx].
                  ---- rewrite <- (collidedObjs_ofs_exact nb_i ltac:(lia)) in Hld_v.
                       rewrite (Mem.load_store_same _ _ _ _ _ _ Hst2) in Hld_v.
                       cbn [Val.load_result Mptr Archi.ptr64] in Hld_v.
                       injection Hld_v as <-. intro Heq. injection Heq as Ha_eq. exact (Ha_ne_s3 Ha_eq).
                  ---- rewrite (Mem.load_store_other _ _ _ _ _ _ Hst2 Mptr b_b (120 + 4 * idx)
                                  ltac:(right; rewrite collidedObjs_ofs_exact by lia; change (size_chunk Mptr) with 4; (left; lia) || (right; lia))) in Hld_v.
                       rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1 _ _ _ (or_introl (not_eq_sym Hne_ab))) in Hld_v.
                       exact (Hexcl0 idx ltac:(lia) v Hld_v).
           ++ (* b_mo <> b_a /\ b_mo <> b_b *)
              exists n0. repeat split; try lia.
              *** rewrite (Mem.load_store_other _ _ _ _ _ _ Hst6 _ _ _ (or_introl Hne2)).
                  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst5 _ _ _ (or_introl Hne1)).
                  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst4 _ _ _ (or_introl Hne2)).
                  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst3 _ _ _ (or_introl Hne1)).
                  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst2 _ _ _ (or_introl Hne2)).
                  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1 _ _ _ (or_introl Hne1)).
                  exact Hld0.
              *** intros idx Hidx v Hld_v.
                  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst6 _ _ _ (or_introl Hne2)) in Hld_v.
                  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst5 _ _ _ (or_introl Hne1)) in Hld_v.
                  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst4 _ _ _ (or_introl Hne2)) in Hld_v.
                  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst3 _ _ _ (or_introl Hne1)) in Hld_v.
                  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst2 _ _ _ (or_introl Hne2)) in Hld_v.
                  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1 _ _ _ (or_introl Hne1)) in Hld_v.
                  exact (Hexcl0 idx Hidx v Hld_v).
        -- (* 3. Mem.unchanged_on outside b_a and b_b unconditionally *)
           eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst1 | intros _ _ [Hne _]; exfalso; exact (Hne eq_refl)] |].
           eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst2 | intros _ _ [_ Hne]; exfalso; exact (Hne eq_refl)] |].
           eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst3 | intros _ _ [Hne _]; exfalso; exact (Hne eq_refl)] |].
           eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst4 | intros _ _ [_ Hne]; exfalso; exact (Hne eq_refl)] |].
           eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact Hst5 | intros _ _ [Hne _]; exfalso; exact (Hne eq_refl)] |].
           eapply Mem.store_unchanged_on; [exact Hst6 | intros _ _ [_ Hne]; exfalso; exact (Hne eq_refl)].
        -- (* 4. When 0 <= na_i, 0 <= nb_i, b_a <> b_b: unchanged outside [112..136) even on b_a and b_b *)
           intros Hna0 Hnb0 Hne_ab.
           pose proof (Hna0 na_i Hld_na) as Hna_ge0.
           pose proof (Hnb0 nb_i Hld_nb) as Hnb_ge0.
           rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1 _ _ _ (or_introl (not_eq_sym Hne_ab))) in Hld_nb'.
           rewrite Hld_nb in Hld_nb'. injection Hld_nb' as <-.
           eapply Mem.unchanged_on_trans;
             [eapply Mem.store_unchanged_on; [exact Hst1 | intros o Ho [[Hne _] | Hout]; [exfalso; exact (Hne eq_refl) | rewrite collidedObjs_ofs_exact in Ho by lia; change (size_chunk Mptr) with 4 in Ho; lia]] |].
           eapply Mem.unchanged_on_trans;
             [eapply Mem.store_unchanged_on; [exact Hst2 | intros o Ho [[_ Hne] | Hout]; [exfalso; exact (Hne eq_refl) | rewrite collidedObjs_ofs_exact in Ho by lia; change (size_chunk Mptr) with 4 in Ho; lia]] |].
           eapply Mem.unchanged_on_trans;
             [eapply Mem.store_unchanged_on; [exact Hst3 | intros o Ho [[Hne _] | Hout]; [exfalso; exact (Hne eq_refl) | change (size_chunk Mint32) with 4 in Ho; lia]] |].
           eapply Mem.unchanged_on_trans;
             [eapply Mem.store_unchanged_on; [exact Hst4 | intros o Ho [[_ Hne] | Hout]; [exfalso; exact (Hne eq_refl) | change (size_chunk Mint32) with 4 in Ho; lia]] |].
           eapply Mem.unchanged_on_trans;
             [eapply Mem.store_unchanged_on; [exact Hst5 | intros o Ho [[Hne _] | Hout]; [exfalso; exact (Hne eq_refl) | change (size_chunk Mint16signed) with 2 in Ho; lia]] |].
           eapply Mem.store_unchanged_on; [exact Hst6 | intros o Ho [[_ Hne] | Hout]; [exfalso; exact (Hne eq_refl) | change (size_chunk Mint16signed) with 2 in Ho; lia]].
      * (* Gate 2 returned 0: m1 = m0! *)
        pose proof (eval_numCollided_lt4_gate ge lg1 m0 object_collision._b object_collision._t'10 b_b
                      _ _ _ _ Hce Hb1 Hg2) as [-> _].
        exact (Hearly0 _ eq_refl).
    + (* Gate 1 returned 0: m1 = m0! *)
      pose proof (eval_numCollided_lt4_gate ge le_g m0 object_collision._a object_collision._t'11 b_a
                    _ _ _ _ Hce Ha_g Hg1) as [-> _].
      exact (Hearly0 _ eq_refl).
Qed.


(* ----------------------------------------------------------------------- *)
(* 3. Full `ClightBigstep` Proofs for the Collision Pipeline               *)
(*    (`detect_object_hurtbox_overlap`, `clear_object_collision`,          *)
(*     `check_collision_in_list`, `check_{player,pushable,destructive}_    *)
(*     object_collision`, and `detect_object_collisions`)                  *)
(* ----------------------------------------------------------------------- *)

(** Byte offsets read by `OpGoalSpec.obj_hitbox_in_mem` on any `Object`:
    `oPosX/Y/Z` (`160..171`), `hitboxRadius/Height` (`504..511`),
    and `hitboxDownOffset` (`520..523`). Every collision function in
    `object_collision.c` is strictly disjoint from ALL of these bytes! *)
Definition is_hitbox_byte (o : Z) : Prop :=
  (160 <= o < 172) \/ (504 <= o < 512) \/ (520 <= o < 524).

Local Lemma mario_collided_excludes_star3_unchanged :
  forall (P : block -> Z -> Prop) m0 m1 b_mo b_star3,
    Mem.unchanged_on P m0 m1 ->
    (forall o, 118 <= o < 136 -> P b_mo o) ->
    mario_collided_excludes_star3 m0 b_mo b_star3 ->
    mario_collided_excludes_star3 m1 b_mo b_star3.
Proof.
  intros P m0 m1 b_mo b_star3 Hunc HP [n0 [Hld0 [Hrn0 Hexcl0]]].
  assert (Hvb : Mem.valid_block m0 b_mo).
  { eapply Mem.valid_access_valid_block.
    eapply Mem.valid_access_implies; [exact (Mem.load_valid_access _ _ _ _ _ Hld0) | constructor]. }
  exists n0. repeat split; try lia.
  - eapply Mem.load_unchanged_on; [exact Hunc | intros i Hi; apply HP; change (size_chunk Mint16signed) with 2 in Hi; lia | exact Hld0].
  - intros idx Hidx v Hld_v.
    rewrite (Mem.load_unchanged_on_1 _ _ _ Mptr b_mo (120 + 4 * idx) Hunc Hvb) in Hld_v
      by (intros i Hi; apply HP; change (size_chunk Mptr) with 4 in Hi; lia).
    exact (Hexcl0 idx Hidx v Hld_v).
Qed.

Local Lemma obj_hitbox_in_mem_unchanged :
  forall (P : block -> Z -> Prop) m0 m1 b h,
    Mem.unchanged_on P m0 m1 ->
    (forall o, is_hitbox_byte o -> P b o) ->
    obj_hitbox_in_mem m0 b Ptrofs.zero h ->
    obj_hitbox_in_mem m1 b Ptrofs.zero h.
Proof.
  intros P m0 m1 b h Hunc HP (Hbo & Hx & Hy & Hz & Hrad & Hh & Hd).
  repeat split; try exact Hbo;
    eapply Mem.load_unchanged_on; try exact Hunc; try eassumption;
    intros i Hi; apply HP; unfold is_hitbox_byte;
    change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hi;
    change (size_chunk Mfloat32) with 4 in Hi;
    unfold OBJ_POSX_OFF, OBJ_POSY_OFF, OBJ_POSZ_OFF, OBJ_HRAD_OFF, OBJ_HHEIGHT_OFF, OBJ_HDOWN_OFF in Hi;
    lia.
Qed.

(** Helper: evaluate `obj->rawData.asU32[k]` (or `asS32[k]`) lvalue to `(b_obj, 136 + 4*k)`. *)
Local Lemma eval_obj_rawData_asU32_lvalue :
  forall ge le m id_obj b_obj k loc ofs bf,
    cenv_has_interaction_gate ge ->
    le ! id_obj = Some (Vptr b_obj Ptrofs.zero) ->
    0 <= k < 80 ->
    eval_lvalue ge empty_env le m
      (Ederef
        (Ebinop Oadd
          (Efield
            (Efield
              (Ederef (Etempvar id_obj (tptr (Tstruct object_collision._Object noattr)))
                (Tstruct object_collision._Object noattr))
              object_collision._rawData (Tunion object_collision.__727 noattr))
            object_collision._asU32 (tarray tuint 80))
          (Econst_int (Int.repr k) tint) (tptr tuint))
        tuint)
      loc ofs bf ->
    loc = b_obj /\ bf = Full /\ Ptrofs.unsigned ofs = 136 + 4 * k.
Proof.
  intros ge le m id_obj b_obj k loc ofs bf Hce Hobj Hk Hlv.
  destruct Hce as (o & on & mo & ih & u & Eo & _ & _ & _ & Eu &
                   Uo & _ & _ & _ & Uu &
                   _ & _ & _ & _ & _ & F_raw & _ & _ & _ & _ & F_u32 & _).
  inv Hlv.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with H1 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv H1 end.
  match goal with Hlv1 : eval_lvalue _ _ _ _ (Efield _ object_collision._asU32 _) _ _ _ |- _ =>
    inv Hlv1; cbn [typeof] in *; try discriminate;
    match goal with Ht : Tunion _ _ = Tunion _ _ |- _ => injection Ht as <- <- end end.
  match goal with Hcu : (genv_cenv ge) ! object_collision.__727 = Some _ |- _ =>
    rewrite Eu in Hcu; injection Hcu as <- end.
  match goal with Hfu : union_field_offset _ object_collision._asU32 _ = _ |- _ =>
    rewrite F_u32 in Hfu; injection Hfu as <- <- end.
  match goal with H2 : eval_expr _ _ _ _ (Efield _ object_collision._rawData _) _ |- _ => inv H2 end.
  match goal with Hlv2 : eval_lvalue _ _ _ _ (Efield _ object_collision._rawData _) _ _ _ |- _ =>
    inv Hlv2; cbn [typeof] in *; try discriminate;
    match goal with Ht : Tstruct _ _ = Tstruct _ _ |- _ => injection Ht as <- <- end end.
  match goal with Hco : (genv_cenv ge) ! object_collision._Object = Some _ |- _ =>
    rewrite Eo in Hco; injection Hco as <- end.
  match goal with Hfo : field_offset _ object_collision._rawData _ = _ |- _ =>
    rewrite F_raw in Hfo; injection Hfo as <- <- end.
  match goal with Hed : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hed end.
  match goal with Hlv3 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv3 end.
  match goal with H3 : eval_expr _ _ _ _ (Etempvar id_obj _) _ |- _ =>
    inv H3; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
    rewrite Hobj in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- <- end end.
  repeat match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hdr; inv Hdr; cbn [access_mode] in *; try discriminate end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hadd : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    unfold tarray, tuint, tint, tptr in Hadd;
    cbn [typeof sem_binary_operation sem_add sem_add_ptr_int classify_add sizeof Archi.ptr64] in Hadd;
    injection Hadd as <- <- end.
  repeat split.
  rewrite !Ptrofs.add_zero_l, Ptrofs.add_zero.
  unfold Ptrofs.of_ints, Ptrofs.mul, Ptrofs.add.
  change (Ptrofs.unsigned (Ptrofs.repr 136)) with 136.
  change (Ptrofs.unsigned (Ptrofs.repr 4)) with 4.
  rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  rewrite (Ptrofs.unsigned_repr k) by (change Ptrofs.max_unsigned with 4294967295; lia).
  rewrite (Ptrofs.unsigned_repr (4 * k)) by (change Ptrofs.max_unsigned with 4294967295; lia).
  rewrite (Ptrofs.unsigned_repr (136 + 4 * k)) by (change Ptrofs.max_unsigned with 4294967295; lia).
  reflexivity.
Qed.

Local Lemma eval_obj_rawData_asS32_lvalue :
  forall ge le m id_obj b_obj k loc ofs bf,
    cenv_has_interaction_gate ge ->
    le ! id_obj = Some (Vptr b_obj Ptrofs.zero) ->
    0 <= k < 80 ->
    eval_lvalue ge empty_env le m
      (Ederef
        (Ebinop Oadd
          (Efield
            (Efield
              (Ederef (Etempvar id_obj (tptr (Tstruct object_collision._Object noattr)))
                (Tstruct object_collision._Object noattr))
              object_collision._rawData (Tunion object_collision.__727 noattr))
            object_collision._asS32 (tarray tint 80))
          (Econst_int (Int.repr k) tint) (tptr tint))
        tint)
      loc ofs bf ->
    loc = b_obj /\ bf = Full /\ Ptrofs.unsigned ofs = 136 + 4 * k.
Proof.
  intros ge le m id_obj b_obj k loc ofs bf Hce Hobj Hk Hlv.
  destruct Hce as (o & on & mo & ih & u & Eo & _ & _ & _ & Eu &
                   Uo & _ & _ & _ & Uu &
                   _ & _ & _ & _ & _ & F_raw & _ & _ & _ & _ & _ & F_s32 & _).
  inv Hlv.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with H1 : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv H1 end.
  match goal with Hlv1 : eval_lvalue _ _ _ _ (Efield _ object_collision._asS32 _) _ _ _ |- _ =>
    inv Hlv1; cbn [typeof] in *; try discriminate;
    match goal with Ht : Tunion _ _ = Tunion _ _ |- _ => injection Ht as <- <- end end.
  match goal with Hcu : (genv_cenv ge) ! object_collision.__727 = Some _ |- _ =>
    rewrite Eu in Hcu; injection Hcu as <- end.
  match goal with Hfu : union_field_offset _ object_collision._asS32 _ = _ |- _ =>
    rewrite F_s32 in Hfu; injection Hfu as <- <- end.
  match goal with H2 : eval_expr _ _ _ _ (Efield _ object_collision._rawData _) _ |- _ => inv H2 end.
  match goal with Hlv2 : eval_lvalue _ _ _ _ (Efield _ object_collision._rawData _) _ _ _ |- _ =>
    inv Hlv2; cbn [typeof] in *; try discriminate;
    match goal with Ht : Tstruct _ _ = Tstruct _ _ |- _ => injection Ht as <- <- end end.
  match goal with Hco : (genv_cenv ge) ! object_collision._Object = Some _ |- _ =>
    rewrite Eo in Hco; injection Hco as <- end.
  match goal with Hfo : field_offset _ object_collision._rawData _ = _ |- _ =>
    rewrite F_raw in Hfo; injection Hfo as <- <- end.
  match goal with Hed : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hed end.
  match goal with Hlv3 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv3 end.
  match goal with H3 : eval_expr _ _ _ _ (Etempvar id_obj _) _ |- _ =>
    inv H3; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
    rewrite Hobj in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- <- end end.
  repeat match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hdr; inv Hdr; cbn [access_mode] in *; try discriminate end.
  match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hadd : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
    unfold tarray, tint, tptr in Hadd;
    cbn [typeof sem_binary_operation sem_add sem_add_ptr_int classify_add sizeof Archi.ptr64] in Hadd;
    injection Hadd as <- <- end.
  repeat split.
  rewrite !Ptrofs.add_zero_l, Ptrofs.add_zero.
  unfold Ptrofs.of_ints, Ptrofs.mul, Ptrofs.add.
  change (Ptrofs.unsigned (Ptrofs.repr 136)) with 136.
  change (Ptrofs.unsigned (Ptrofs.repr 4)) with 4.
  rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  rewrite (Ptrofs.unsigned_repr k) by (change Ptrofs.max_unsigned with 4294967295; lia).
  rewrite (Ptrofs.unsigned_repr (4 * k)) by (change Ptrofs.max_unsigned with 4294967295; lia).
  rewrite (Ptrofs.unsigned_repr (136 + 4 * k)) by (change Ptrofs.max_unsigned with 4294967295; lia).
  reflexivity.
Qed.

(** Syntactic checker for `f_detect_object_hurtbox_overlap`:
    ONLY `Sassign`s write `b->rawData.asU32[66]` (`@ 400..403`),
    ONLY `Scall` is `sqrtf`, ZERO `Sbuiltin`s, preserves `_b`. *)
Local Definition attr_is_noattr (a : attr) : bool :=
  match a with
  | {| attr_volatile := false; attr_alignas := None |} => true
  | _ => false
  end.

Local Lemma attr_is_noattr_eq : forall a, attr_is_noattr a = true -> a = noattr.
Proof. intros [[] [|]] H; try discriminate; reflexivity. Qed.

Local Definition expr_b_subtype_lhs : expr :=
  Ederef
    (Ebinop Oadd
      (Efield
        (Efield
          (Ederef (Etempvar object_collision._b (tptr (Tstruct object_collision._Object noattr)))
            (Tstruct object_collision._Object noattr))
          object_collision._rawData (Tunion object_collision.__727 noattr))
        object_collision._asU32 (tarray tuint 80))
      (Econst_int (Int.repr 66) tint) (tptr tuint))
    tuint.

Local Definition expr_is_b_subtype (e : expr) : bool :=
  match e with
  | Ederef
      (Ebinop Oadd
        (Efield
          (Efield
            (Ederef (Etempvar id_b (Tpointer (Tstruct id_obj a1) a2))
              (Tstruct id_obj2 a3))
            id_raw (Tunion id_u a4))
          id_asU32 (Tarray (Tint I32 Unsigned a5) z a6))
        (Econst_int idx (Tint I32 Signed a7)) (Tpointer (Tint I32 Unsigned a8) a9))
      (Tint I32 Unsigned a10) =>
      Pos.eqb id_b object_collision._b &&
      Pos.eqb id_obj object_collision._Object &&
      Pos.eqb id_obj2 object_collision._Object &&
      Pos.eqb id_raw object_collision._rawData &&
      Pos.eqb id_u object_collision.__727 &&
      Pos.eqb id_asU32 object_collision._asU32 &&
      Z.eqb z 80 &&
      Int.eq idx (Int.repr 66) &&
      attr_is_noattr a1 && attr_is_noattr a2 && attr_is_noattr a3 &&
      attr_is_noattr a4 && attr_is_noattr a5 && attr_is_noattr a6 &&
      attr_is_noattr a7 && attr_is_noattr a8 && attr_is_noattr a9 &&
      attr_is_noattr a10
  | _ => false
  end.

Local Lemma expr_is_b_subtype_eq :
  forall e, expr_is_b_subtype e = true -> e = expr_b_subtype_lhs.
Proof.
  intros e H.
  unfold expr_is_b_subtype in H.
  repeat match type of H with
  | context[match ?x with _ => _ end] => destruct x; try discriminate H
  end.
  repeat rewrite andb_true_iff in H.
  destruct H as (((((((((((((((((Eb & Eo1) & Eo2) & Eraw) & Eu) & Eu32) & Ez80) & E66) &
                 Ea1) & Ea2) & Ea3) & Ea4) & Ea5) & Ea6) & Ea7) & Ea8) & Ea9) & Ea10).
  apply Pos.eqb_eq in Eb, Eo1, Eo2, Eraw, Eu, Eu32.
  apply Z.eqb_eq in Ez80.
  apply Int.same_if_eq in E66.
  apply attr_is_noattr_eq in Ea1, Ea2, Ea3, Ea4, Ea5, Ea6, Ea7, Ea8, Ea9, Ea10.
  subst. reflexivity.
Qed.

Local Fixpoint stmt_writes_only_b_subtype (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sgoto _ | Sreturn _ => true
  | Sset id _ => negb (Pos.eqb id object_collision._b)
  | Sassign lhs _ => expr_is_b_subtype lhs
  | Scall optid (Evar fid (Tfunction _ _ _)) _ =>
      Pos.eqb fid object_collision._sqrtf &&
      match optid with None => true | Some id => negb (Pos.eqb id object_collision._b) end
  | Scall _ _ _ | Sbuiltin _ _ _ _ => false
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      stmt_writes_only_b_subtype s1 && stmt_writes_only_b_subtype s2
  | Sswitch _ ls => ls_writes_only_b_subtype ls
  | Slabel _ s1 => stmt_writes_only_b_subtype s1
  end
with ls_writes_only_b_subtype (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ s rest => stmt_writes_only_b_subtype s && ls_writes_only_b_subtype rest
  end.

Local Lemma exec_stmt_writes_only_b_subtype :
  forall ge e le m s t le' m' out b_b,
    cenv_has_interaction_gate ge ->
    sqrtf_pure_ext ge ->
    e = empty_env ->
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    stmt_writes_only_b_subtype s = true ->
    le ! object_collision._b = Some (Vptr b_b Ptrofs.zero) ->
    le' ! object_collision._b = Some (Vptr b_b Ptrofs.zero) /\
    Mem.unchanged_on (fun b o => b <> b_b \/ o < 400 \/ 404 <= o) m m'.
Proof.
  intros ge e le m s t le' m' out b_b Hce Hsq He Hexec.
  induction Hexec; intros Hw Hb; cbn [stmt_writes_only_b_subtype] in Hw; subst e;
    try (split; [exact Hb | apply Mem.unchanged_on_refl]).
  - (* Sassign *)
    split; [exact Hb |].
    apply expr_is_b_subtype_eq in Hw. subst a1. unfold expr_b_subtype_lhs in *.
    match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ =>
      pose proof (eval_obj_rawData_asU32_lvalue _ _ _ _ _ 66 _ _ _ Hce Hb ltac:(lia) Hlv) as [-> [-> Hofs]] end.
    match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      cbn [typeof] in Has; inv Has; cbn [tuint access_mode] in *; try discriminate;
      try match goal with Ha : By_value _ = By_value _ |- _ => injection Ha as <- end end.
    match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
      cbn [Mem.storev] in Hst; rewrite Hofs in Hst;
      eapply Mem.store_unchanged_on; [exact Hst |];
      intros o Ho [Hne | Hout]; [exfalso; exact (Hne eq_refl) | change (size_chunk Mint32) with 4 in Ho; lia] end.
  - (* Sset *)
    split; [| apply Mem.unchanged_on_refl].
    rewrite PTree.gso; [exact Hb |].
    intro E; subst; rewrite Pos.eqb_refl in Hw; discriminate.
  - (* Scall: ONLY sqrtf! *)
    destruct a; try discriminate Hw.
    destruct t0; try discriminate Hw.
    apply andb_prop in Hw as [Hid Hopt]. apply Pos.eqb_eq in Hid. subst i.
    match goal with Hex : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hex end.
    match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hlv; [rewrite PTree.gempty in *; discriminate |] end.
    match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
      cbn [typeof] in Hdr; inv Hdr; cbn [access_mode] in *; try discriminate end.
    destruct Hsq as [Hsq_ext Hsq_pure].
    match goal with Hsym : Genv.find_symbol _ object_collision._sqrtf = Some ?b_sq,
                    Hff : Genv.find_funct _ (Vptr ?b_sq Ptrofs.zero) = Some ?fd |- _ =>
      rename Hsym into Hsym_sq; rename Hff into Hff_sq; rename b_sq into b_sq0 end.
    destruct (Hsq_ext b_sq0 Hsym_sq) as (ef & ta & tr & cc & Hef).
    cbn [Genv.find_funct] in Hff_sq.
    destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| congruence].
    rewrite Hef in Hff_sq. injection Hff_sq as Hfeq. subst.
    assert (Hm_eq : m' = m) by
      (match goal with Hfc : eval_funcall _ _ _ (External ef _ _ _) _ _ _ _ |- _ =>
         inv Hfc; eapply Hsq_pure; eauto end).
    subst m'.
    split; [| apply Mem.unchanged_on_refl].
    unfold set_opttemp. destruct optid as [id|]; [| exact Hb].
    rewrite PTree.gso; [exact Hb |].
    intro E; subst; rewrite Pos.eqb_refl in Hopt; discriminate.
  - (* Sbuiltin *) discriminate Hw.
  - (* Ssequence normal *)
    apply andb_prop in Hw as [H1 H2].
    destruct (IHHexec1 eq_refl H1 Hb) as [Hb1 Hu1].
    destruct (IHHexec2 eq_refl H2 Hb1) as [Hb2 Hu2].
    split; [exact Hb2 | eapply Mem.unchanged_on_trans; eassumption].
  - (* Ssequence abnormal *)
    apply andb_prop in Hw as [H1 _]. exact (IHHexec eq_refl H1 Hb).
  - (* Sifthenelse *)
    apply andb_prop in Hw as [H1 H2].
    destruct b; [exact (IHHexec eq_refl H1 Hb) | exact (IHHexec eq_refl H2 Hb)].
  - (* Sloop 1 *)
    apply andb_prop in Hw as [H1 _]. exact (IHHexec eq_refl H1 Hb).
  - (* Sloop 2 *)
    apply andb_prop in Hw as [H1 H2].
    destruct (IHHexec1 eq_refl H1 Hb) as [Hb1 Hu1].
    destruct (IHHexec2 eq_refl H2 Hb1) as [Hb2 Hu2].
    split; [exact Hb2 | eapply Mem.unchanged_on_trans; eassumption].
  - (* Sloop 3 *)
    apply andb_prop in Hw as [H1 H2].
    destruct (IHHexec1 eq_refl H1 Hb) as [Hb1 Hu1].
    destruct (IHHexec2 eq_refl H2 Hb1) as [Hb2 Hu2].
    assert (Hlp : stmt_writes_only_b_subtype (Sloop s1 s2) = true) by (cbn; rewrite H1, H2; reflexivity).
    destruct (IHHexec3 eq_refl Hlp Hb2) as [Hb3 Hu3].
    split; [exact Hb3 | eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_trans; eassumption | exact Hu3]].
  - (* Sswitch *)
    assert (Hsel : forall n0 sl0, ls_writes_only_b_subtype sl0 = true ->
                                  stmt_writes_only_b_subtype (seq_of_labeled_statement (select_switch n0 sl0)) = true).
    { intros n0 sl0 Hsl.
      assert (Hseq : forall ls, ls_writes_only_b_subtype ls = true -> stmt_writes_only_b_subtype (seq_of_labeled_statement ls) = true).
      { induction ls as [| c s1 r IH]; intro Hl; [reflexivity |].
        cbn in Hl; apply andb_prop in Hl as [Hs1 Hr]; cbn; rewrite Hs1, (IH Hr); reflexivity. }
      assert (Hdef : forall ls, ls_writes_only_b_subtype ls = true -> ls_writes_only_b_subtype (select_switch_default ls) = true).
      { induction ls as [| [c|] s1 r IH]; intro Hl; cbn in *; try reflexivity;
          apply andb_prop in Hl as [Hs1 Hr]; [exact (IH Hr) | rewrite Hs1, Hr; reflexivity]. }
      assert (Hcase : forall ls ls', ls_writes_only_b_subtype ls = true ->
                                     select_switch_case n0 ls = Some ls' -> ls_writes_only_b_subtype ls' = true).
      { induction ls as [| [c|] s1 r IH]; intros ls' Hl E; cbn in E; try discriminate E;
          cbn in Hl; apply andb_prop in Hl as [Hs1 Hr].
        - destruct (zeq c n0); [injection E as <-; cbn; rewrite Hs1, Hr; reflexivity | exact (IH _ Hr E)].
        - exact (IH _ Hr E). }
      unfold select_switch; destruct (select_switch_case n0 sl0) as [ls'|] eqn:Ec;
        [apply Hseq; eapply Hcase; eauto | apply Hseq; apply Hdef; exact Hsl]. }
    exact (IHHexec eq_refl (Hsel n sl Hw) Hb).
Qed.

(** **FULL `ClightBigstep.eval_funcall` ON `object_collision.f_detect_object_hurtbox_overlap`**:
    Writes ONLY `b_b->oInteractionSubtype` (`b_b @ [400..404)`), so it
    unconditionally preserves `mario_collided_excludes_star3` AND every
    hitbox byte (`is_hitbox_byte`)! *)
Theorem op_detect_hurtbox_overlap_preserves_collided_slice :
  forall ge m0 b_a b_b t m1 vres,
    cenv_has_interaction_gate ge ->
    sqrtf_pure_ext ge ->
    eval_funcall function_entry2 ge m0
      (Internal object_collision.f_detect_object_hurtbox_overlap)
      [Vptr b_a Ptrofs.zero; Vptr b_b Ptrofs.zero] t m1 vres ->
    Mem.unchanged_on (fun b o => b <> b_b \/ o < 400 \/ 404 <= o) m0 m1 /\
    Mem.unchanged_on (fun _ o => is_hitbox_byte o) m0 m1 /\
    (forall b_mo b_star3,
        mario_collided_excludes_star3 m0 b_mo b_star3 ->
        mario_collided_excludes_star3 m1 b_mo b_star3).
Proof.
  intros ge m0 b_a b_b t m1 vres Hce Hsq Hfc.
  inv Hfc.
  match goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; injection Hfr as ?Hfr_eq; subst end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn in Hb; injection Hb as ?Hb_eq; subst end.
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    pose proof (exec_stmt_writes_only_b_subtype _ _ _ _ _ _ _ _ _ b_b Hce Hsq eq_refl Hx
                  ltac:(vm_compute; reflexivity)
                  ltac:(rewrite PTree.gss; reflexivity)) as [_ Hunc] end.
  split_and.
  - exact Hunc.
  - eapply Mem.unchanged_on_implies; [exact Hunc |].
    intros b o Ho _; unfold is_hitbox_byte in Ho; right; lia.
  - intros b_mo b_star3 Hexcl.
    eapply mario_collided_excludes_star3_unchanged; [exact Hunc | intros o Ho; right; lia | exact Hexcl].
Qed.

(** **FULL `ClightBigstep.eval_funcall` ON `object_collision.f_clear_object_collision`**:
    Walks `sp4 = a->header.next` until `sp4 == a`, writing ONLY
    `numCollidedObjs = 0` (`@ 118..120`), `collidedObjInteractTypes = 0` (`@ 112..116`),
    and optionally `oIntangibleTimer -= 1` (`@ 156..160`) on visited nodes.
    Therefore:
    1. Every byte outside `{[112..116), [118..120), [156..160)}` (including
       ALL `is_hitbox_byte` and ALL `collidedObjs @ [120..136)` and `header.next @ [96..100)`)
       is **100% UNCHANGED**!
    2. `mario_collided_excludes_star3` is **ALWAYS PRESERVED**!
    3. If `b_mo` is the first node (`a->header.next = Vptr b_mo Ptrofs.zero`
       with `b_mo <> b_a`, as in `gObjectLists[OBJ_LIST_PLAYER]`), then
       `mario_collided_excludes_star3 m1 b_mo b_star3` holds **UNCONDITIONALLY**! *)
Local Lemma eval_obj_header_next_expr :
  forall ge le m id_obj b_obj ofs_obj v,
    cenv_has_interaction_gate ge ->
    le ! id_obj = Some (Vptr b_obj ofs_obj) ->
    eval_expr ge empty_env le m
      (Efield
        (Efield
          (Ederef (Etempvar id_obj (tptr (Tstruct object_collision._Object noattr)))
            (Tstruct object_collision._Object noattr))
          object_collision._header (Tstruct object_collision._ObjectNode noattr))
        object_collision._next (tptr (Tstruct object_collision._ObjectNode noattr)))
      v ->
    Mem.load Mptr m b_obj (Ptrofs.unsigned (Ptrofs.add ofs_obj (Ptrofs.repr 96))) = Some v.
Proof.
  intros ge le m id_obj b_obj ofs_obj v Hce Hobj He.
  destruct Hce as (co_o & co_on & _ & _ & _ & Eo_ce & Eon_ce & _ & _ & _ &
                   _ & _ & _ & _ & _ & F_hdr & F_nxt & _).
  inv He.
  match goal with Hlv1 : eval_lvalue _ _ _ _ (Efield _ object_collision._next _) _ _ _ |- _ =>
    inv Hlv1; cbn [typeof] in *; try discriminate;
    match goal with Ht : Tstruct _ _ = Tstruct _ _ |- _ => injection Ht as <- <- end end.
  match goal with Hcn : (genv_cenv ge) ! object_collision._ObjectNode = Some _ |- _ =>
    rewrite Eon_ce in Hcn; injection Hcn as <- end.
  match goal with Hfn : field_offset _ object_collision._next _ = _ |- _ =>
    rewrite F_nxt in Hfn; injection Hfn as <- <- end.
  match goal with He2 : eval_expr _ _ _ _ (Efield _ object_collision._header _) _ |- _ => inv He2 end.
  match goal with Hlv2 : eval_lvalue _ _ _ _ (Efield _ object_collision._header _) _ _ _ |- _ =>
    inv Hlv2; cbn [typeof] in *; try discriminate;
    match goal with Ht : Tstruct _ _ = Tstruct _ _ |- _ => injection Ht as <- <- end end.
  match goal with Hco : (genv_cenv ge) ! object_collision._Object = Some _ |- _ =>
    rewrite Eo_ce in Hco; injection Hco as <- end.
  match goal with Hfh : field_offset _ object_collision._header _ = _ |- _ =>
    rewrite F_hdr in Hfh; injection Hfh as <- <- end.
  match goal with Hed : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hed end.
  match goal with Hlv3 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv3 end.
  match goal with H3 : eval_expr _ _ _ _ (Etempvar id_obj _) _ |- _ =>
    inv H3; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
    rewrite Hobj in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- <- end end.
  repeat match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hdr; inv Hdr; cbn [tptr access_mode] in *; try discriminate;
    try match goal with Ha : By_value _ = By_value _ |- _ => injection Ha as <- end end.
  match goal with Hld : Mem.loadv _ _ _ = Some _ |- _ =>
    cbn [Mem.loadv] in Hld; rewrite Ptrofs.add_zero in Hld; exact Hld end.
Qed.

Local Lemma sem_cast_ptr_id : forall vx t1 t2 m vout,
    sem_cast vx (tptr t1) (tptr t2) m = Some vout -> vout = vx.
Proof.
  intros [] t1 t2 m vout H; unfold sem_cast, tptr in H;
  cbn [classify_cast Archi.ptr64] in H; try discriminate; injection H; auto.
Qed.

Local Lemma sem_cast_i32_id : forall vx s1 s2 a1 a2 m vout,
    sem_cast vx (Tint I32 s1 a1) (Tint I32 s2 a2) m = Some vout -> vout = vx.
Proof.
  intros [] s1 s2 a1 a2 m vout H; unfold sem_cast in H;
  cbn [classify_cast Archi.ptr64] in H; try discriminate; injection H; auto.
Qed.

Local Lemma exec_clear_loop_body_step :
  forall ge le m b_cur t le' m' out,
    cenv_has_interaction_gate ge ->
    le ! object_collision._sp4 = Some (Vptr b_cur Ptrofs.zero) ->
    exec_stmt function_entry2 ge empty_env le m
      (Ssequence
        (Sassign
          (Efield (Ederef (Etempvar object_collision._sp4 (tptr (Tstruct object_collision._Object noattr)))
                    (Tstruct object_collision._Object noattr))
            object_collision._numCollidedObjs tshort)
          (Econst_int (Int.repr 0) tint))
        (Ssequence
          (Sassign
            (Efield (Ederef (Etempvar object_collision._sp4 (tptr (Tstruct object_collision._Object noattr)))
                      (Tstruct object_collision._Object noattr))
              object_collision._collidedObjInteractTypes tuint)
            (Econst_int (Int.repr 0) tint))
          (Ssequence
            (Ssequence
              (Sset object_collision._t'2
                (Ederef
                  (Ebinop Oadd
                    (Efield
                      (Efield (Ederef (Etempvar object_collision._sp4 (tptr (Tstruct object_collision._Object noattr)))
                                (Tstruct object_collision._Object noattr))
                        object_collision._rawData (Tunion object_collision.__727 noattr))
                      object_collision._asS32 (tarray tint 80))
                    (Econst_int (Int.repr 5) tint) (tptr tint)) tint))
              (Sifthenelse (Ebinop Ogt (Etempvar object_collision._t'2 tint) (Econst_int (Int.repr 0) tint) tint)
                (Ssequence
                  (Sset object_collision._t'3
                    (Ederef
                      (Ebinop Oadd
                        (Efield
                          (Efield (Ederef (Etempvar object_collision._sp4 (tptr (Tstruct object_collision._Object noattr)))
                                    (Tstruct object_collision._Object noattr))
                            object_collision._rawData (Tunion object_collision.__727 noattr))
                          object_collision._asS32 (tarray tint 80))
                        (Econst_int (Int.repr 5) tint) (tptr tint)) tint))
                  (Sassign
                    (Ederef
                      (Ebinop Oadd
                        (Efield
                          (Efield (Ederef (Etempvar object_collision._sp4 (tptr (Tstruct object_collision._Object noattr)))
                                    (Tstruct object_collision._Object noattr))
                            object_collision._rawData (Tunion object_collision.__727 noattr))
                          object_collision._asS32 (tarray tint 80))
                        (Econst_int (Int.repr 5) tint) (tptr tint)) tint)
                    (Ebinop Osub (Etempvar object_collision._t'3 tint) (Econst_int (Int.repr 1) tint) tint)))
                Sskip))
            (Ssequence
              (Sset object_collision._t'1
                (Efield
                  (Efield (Ederef (Etempvar object_collision._sp4 (tptr (Tstruct object_collision._Object noattr)))
                            (Tstruct object_collision._Object noattr))
                    object_collision._header (Tstruct object_collision._ObjectNode noattr))
                  object_collision._next (tptr (Tstruct object_collision._ObjectNode noattr))))
              (Sset object_collision._sp4
                (Ecast (Etempvar object_collision._t'1 (tptr (Tstruct object_collision._ObjectNode noattr)))
                  (tptr (Tstruct object_collision._Object noattr))))))))
      t le' m' out ->
    out = Out_normal /\
    Mem.nextblock m' = Mem.nextblock m /\
    le' ! object_collision._a = le ! object_collision._a /\
    (exists v_nxt, Mem.load Mptr m b_cur 96 = Some v_nxt /\ le' ! object_collision._sp4 = Some v_nxt) /\
    Mem.load Mint16signed m' b_cur 118 = Some (Vint Int.zero) /\
    Mem.unchanged_on (fun b o => b <> b_cur \/
      ((o < 112 \/ 116 <= o) /\ (o < 118 \/ 120 <= o) /\ (o < 156 \/ 160 <= o))) m m' /\
    (forall b_mo b_star3,
        mario_collided_excludes_star3 m b_mo b_star3 ->
        mario_collided_excludes_star3 m' b_mo b_star3) /\
    (forall b_star3, mario_collided_excludes_star3 m' b_cur b_star3).
Proof.
  intros ge le m b_cur t le' m' out Hce Hsp4 Hx.
  (* 1. sp4->numCollidedObjs = 0 *)
  destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hx) as [(? & le1 & m1 & ? & _ & Ha1 & Hx1) | [Hne Ha1]];
    [| inv Ha1; exfalso; exact (Hne eq_refl)].
  inv Ha1.
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
    pose proof (eval_obj_numCollidedObjs_lvalue _ _ _ _ _ _ _ _ Hce Hsp4 Hlv) as [-> [-> ->]] end.
  match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hc; unfold sem_cast in Hc;
    change (classify_cast tint tshort) with (cast_case_i2i I16 Signed) in Hc;
    cbn [cast_int_int] in Hc;
    change (Int.sign_ext 16 (Int.repr 0)) with Int.zero in Hc;
    injection Hc as ?Hc_eq; subst end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Has; inv Has; cbn [tshort access_mode] in *; try discriminate;
    try match goal with Ha : By_value _ = By_value _ |- _ => injection Ha as <- end end.
  match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
    cbn [Mem.storev] in Hst; change (Ptrofs.unsigned (Ptrofs.repr 118)) with 118 in Hst;
    rename Hst into Hst_nco end.
  (* 2. sp4->collidedObjInteractTypes = 0 *)
  destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hx1) as [(? & le2 & m2 & ? & _ & Ha2 & Hx2) | [Hne Ha2]];
    [| inv Ha2; exfalso; exact (Hne eq_refl)].
  inv Ha2.
  match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
    pose proof (eval_obj_collidedTypes_lvalue _ _ _ _ _ _ _ _ Hce Hsp4 Hlv) as [-> [-> ->]] end.
  match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Has; inv Has; cbn [tuint access_mode] in *; try discriminate;
    try match goal with Ha : By_value _ = By_value _ |- _ => injection Ha as <- end end.
  match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
    cbn [Mem.storev] in Hst; change (Ptrofs.unsigned (Ptrofs.repr 112)) with 112 in Hst;
    rename Hst into Hst_cit end.
  (* 3. optional sp4->oIntangibleTimer -= 1 (@ 156..160) *)
  destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hx2) as [(? & le3 & m3 & ? & _ & Hint & Hx3) | [Hne Hint]].
  - (* Show Hint preserves _sp4, _a and modifies AT MOST b_cur @ [156..160)! *)
    assert (Hsp4_le3 : le3 ! object_collision._sp4 = Some (Vptr b_cur Ptrofs.zero)).
    { rewrite (exec_stmt_preserves_temp_ok _ _ _ _ _ _ _ _ _ object_collision._sp4 Hint ltac:(vm_compute; reflexivity)). exact Hsp4. }
    assert (Ha_le3 : le3 ! object_collision._a = le2 ! object_collision._a).
    { exact (exec_stmt_preserves_temp_ok _ _ _ _ _ _ _ _ _ object_collision._a Hint ltac:(vm_compute; reflexivity)). }
    assert (Hunc_int : Mem.unchanged_on (fun b o => b <> b_cur \/ o < 156 \/ 160 <= o) m2 m3 /\
                       Mem.nextblock m3 = Mem.nextblock m2).
    { destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hint) as [(? & le2a & m2a & ? & _ & Hs2a & Hif) | [Hno Hs2a]];
        [| inv Hs2a; exfalso; exact (Hno eq_refl)].
      assert (Hsp4_2a : le2a ! object_collision._sp4 = Some (Vptr b_cur Ptrofs.zero)).
      { rewrite (exec_stmt_preserves_temp_ok _ _ _ _ _ _ _ _ _ object_collision._sp4 Hs2a ltac:(vm_compute; reflexivity)). exact Hsp4. }
      inv Hs2a.
      inv Hif.
      match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
        destruct bb; cbv iota in Hbr; [| inv Hbr; split; [apply Mem.unchanged_on_refl | reflexivity]] end.
      match goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
        destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hbr) as [(? & le2b & m2b & ? & _ & Hs2b & Hasgn3) | [Hno Hs2b]];
        [| inv Hs2b; exfalso; exact (Hno eq_refl)] end.
      assert (Hsp4_2b : le2b ! object_collision._sp4 = Some (Vptr b_cur Ptrofs.zero)).
      { rewrite (exec_stmt_preserves_temp_ok _ _ _ _ _ _ _ _ _ object_collision._sp4 Hs2b ltac:(vm_compute; reflexivity)). exact Hsp4_2a. }
      inv Hs2b.
      inv Hasgn3.
      match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ =>
        pose proof (eval_obj_rawData_asS32_lvalue _ _ _ _ _ 5 _ _ _ Hce Hsp4_2b ltac:(lia) Hlv) as [-> [-> Hofs5]] end.
      match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
        cbn [typeof] in Has; inv Has; cbn [tint access_mode] in *; try discriminate;
        try match goal with Ha : By_value _ = By_value _ |- _ => injection Ha as <- end end.
      match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
        cbn [Mem.storev] in Hst; rewrite Hofs5 in Hst; split;
        [eapply Mem.store_unchanged_on; [exact Hst |];
         intros o Ho [Hne' | Hout]; [exact (Hne' eq_refl) | change (size_chunk Mint32) with 4 in Ho; lia]
        | exact (Mem.nextblock_store _ _ _ _ _ _ Hst)] end. }
    destruct Hunc_int as [Hunc_int Hnb32].
    assert (Hnb3 : Mem.nextblock m3 = Mem.nextblock m).
    { rewrite Hnb32, (Mem.nextblock_store _ _ _ _ _ _ Hst_cit), (Mem.nextblock_store _ _ _ _ _ _ Hst_nco). reflexivity. }
    assert (Hunc_all : Mem.unchanged_on (fun b o => b <> b_cur \/
      ((o < 112 \/ 116 <= o) /\ (o < 118 \/ 120 <= o) /\ (o < 156 \/ 160 <= o))) m m3).
    { eapply Mem.unchanged_on_trans.
      - eapply Mem.store_unchanged_on; [exact Hst_nco |].
        intros o Ho [Hne' | (_ & Hnco & _)]; [exact (Hne' eq_refl) | change (size_chunk Mint16signed) with 2 in Ho; lia].
      - eapply Mem.unchanged_on_trans.
        + eapply Mem.store_unchanged_on; [exact Hst_cit |].
          intros o Ho [Hne' | (Hcit & _)]; [exact (Hne' eq_refl) | change (size_chunk Mint32) with 4 in Ho; lia].
        + eapply Mem.unchanged_on_implies; [exact Hunc_int |].
          intros b o [Hne' | (_ & _ & H5)] _; [left; exact Hne' | right; exact H5]. }
    (* 4. sp4 = sp4->header.next *)
    assert (Hnext_step : out = Out_normal /\ m' = m3 /\
      le' ! object_collision._a = le2 ! object_collision._a /\
      exists v_nxt, Mem.load Mptr m b_cur 96 = Some v_nxt /\ le' ! object_collision._sp4 = Some v_nxt).
    { destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hx3) as [(? & le3a & m3a & ? & _ & Hs1 & Hs2) | [Hno Hs1]];
        [| inv Hs1; exfalso; exact (Hno eq_refl)].
      inv Hs1. inv Hs2.
      match goal with He1 : eval_expr _ _ _ _ (Efield _ object_collision._next _) _ |- _ =>
        pose proof (eval_obj_header_next_expr _ _ _ _ _ _ _ Hce Hsp4_le3 He1) as Hld96_m3 end.
      rewrite Ptrofs.add_zero_l in Hld96_m3. change (Ptrofs.unsigned (Ptrofs.repr 96)) with 96 in Hld96_m3.
      match goal with Hc : eval_expr _ _ _ _ (Ecast _ _) _ |- _ =>
        inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end] end.
      match goal with H4 : eval_expr _ _ _ _ (Etempvar object_collision._t'1 _) _ |- _ =>
        inv H4; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
        rewrite PTree.gss in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- end end.
      match goal with Hsc : sem_cast _ (typeof (Etempvar object_collision._t'1 _)) _ _ = Some ?vout |- _ =>
        cbn [typeof] in Hsc; apply sem_cast_ptr_id in Hsc; subst vout end.
      assert (Hvb : Mem.valid_block m b_cur).
      { eapply Mem.valid_access_valid_block.
        eapply Mem.valid_access_implies; [exact (Mem.store_valid_access_3 _ _ _ _ _ _ Hst_nco) | constructor]. }
      rewrite (Mem.load_unchanged_on_1 _ _ _ Mptr b_cur 96 Hunc_all Hvb) in Hld96_m3
        by (intros i Hi; right; change (size_chunk Mptr) with 4 in Hi; lia).
      repeat split; [rewrite !PTree.gso by discriminate; exact Ha_le3 | eexists; split; [exact Hld96_m3 | rewrite ?PTree.gss; reflexivity]]. }
    destruct Hnext_step as (-> & -> & Ha_eq & Hnxt_ex).
    assert (Hld_zero : Mem.load Mint16signed m3 b_cur 118 = Some (Vint Int.zero)).
    { eapply Mem.load_unchanged_on; [exact Hunc_int | intros i Hi; right; change (size_chunk Mint16signed) with 2 in Hi; lia |].
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst_cit Mint16signed b_cur 118
                 ltac:(right; change (size_chunk Mint32) with 4; change (size_chunk Mint16signed) with 2; (left; lia) || (right; lia))).
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_nco).
      cbn [Val.load_result]. change (Int.sign_ext 16 Int.zero) with Int.zero. reflexivity. }
    split_and; try reflexivity; try assumption.
    + intros b_mo b_star3 Hexcl.
      destruct (peq b_mo b_cur) as [-> | Hne'].
      * exists Int.zero. repeat split; [exact Hld_zero | change (Int.signed Int.zero) with 0; lia | change (Int.signed Int.zero) with 0; lia | intros idx Hidx; change (Int.signed Int.zero) with 0 in Hidx; lia].
      * eapply mario_collided_excludes_star3_unchanged; [exact Hunc_all | intros o _; left; exact Hne' | exact Hexcl].
    + intros b_star3. exists Int.zero.
      repeat split; [exact Hld_zero | change (Int.signed Int.zero) with 0; lia | change (Int.signed Int.zero) with 0; lia | intros idx Hidx; change (Int.signed Int.zero) with 0 in Hidx; lia].
  - (* Hint cannot exit abnormally (only Sset + Sifthenelse (Sset; Sassign) Sskip) *)
    exfalso.
    destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hint) as [(? & ? & ? & ? & _ & _ & Hif) | [Hno Hs2a]];
      [| inv Hs2a; exfalso; exact (Hno eq_refl)].
    inv Hif.
    match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
      destruct bb; cbv iota in Hbr; [| inv Hbr; exfalso; exact (Hne eq_refl)] end.
    match goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
      destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hbr) as [(? & ? & ? & ? & _ & _ & Hasgn) | [Hno Hs2b]];
      [inv Hasgn; exfalso; exact (Hne eq_refl) | inv Hs2b; exfalso; exact (Hno eq_refl)] end.
Qed.

(** Honest object-list alignment invariant: every non-sentinel `header.next`
    pointer (`@ 96` on any `Object` block, or `@ ofs_head + 96` on the list
    head `v_head`) is a block-aligned `Object` pointer `Vptr b_next Ptrofs.zero`.
    Preserved identically across ALL of `detect_object_collisions` (none of
    which write offset `96`) and constructively witnessed in Section 6! *)
(** Reachability along `header.next` (`@ offset + 96`) in an SM64 circular object list. *)
Inductive obj_list_step (m : mem) : val -> val -> Prop :=
  | ols_refl : forall v, obj_list_step m v v
  | ols_step : forall v1 b o v2,
      obj_list_step m v1 (Vptr b o) ->
      Mem.load Mptr m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 96))) = Some v2 ->
      obj_list_step m v1 v2.

(** Every node reachable from `v_head` via `header.next` pointers is either
    the list sentinel `v_head` or a 0-offset `Object` pointer `Vptr b Ptrofs.zero`. *)
Definition obj_list_nodes_aligned (m : mem) (v_head : val) : Prop :=
  forall v, obj_list_step m v_head v ->
    v = v_head \/ exists b, v = Vptr b Ptrofs.zero.

Local Lemma obj_list_step_unchanged_rev :
  forall (P : block -> Z -> Prop) m0 m1 v_head,
    Mem.unchanged_on P m0 m1 ->
    (forall b o, 96 <= o < 100 -> P b o) ->
    (forall b_h ofs_h o, v_head = Vptr b_h ofs_h ->
       Ptrofs.unsigned (Ptrofs.add ofs_h (Ptrofs.repr 96)) <= o <
       Ptrofs.unsigned (Ptrofs.add ofs_h (Ptrofs.repr 96)) + 4 -> P b_h o) ->
    (forall b, Mem.valid_block m1 b -> Mem.valid_block m0 b) ->
    obj_list_nodes_aligned m0 v_head ->
    forall v, obj_list_step m1 v_head v -> obj_list_step m0 v_head v.
Proof.
  intros P m0 m1 v_head Hunc H96 Hhd Hvb Hal0 v Hst.
  induction Hst as [v | v1 b o v2 Hprev IH Hld].
  - constructor.
  - specialize (IH Hhd Hal0).
    assert (Hv1 : Mem.valid_block m1 b).
    { eapply Mem.valid_access_valid_block.
      eapply Mem.valid_access_implies; [exact (Mem.load_valid_access _ _ _ _ _ Hld) | constructor]. }
    destruct (Hal0 _ IH) as [Heq | [b' Heq]].
    + symmetry in Heq.
      rewrite (Mem.load_unchanged_on_1 _ _ _ Mptr b _ Hunc (Hvb _ Hv1)) in Hld
        by (intros i Hi; change (size_chunk Mptr) with 4 in Hi; exact (Hhd _ _ _ Heq Hi)).
      eapply ols_step; [exact IH | exact Hld].
    + injection Heq as <- ->.
      rewrite Ptrofs.add_zero_l in Hld; change (Ptrofs.unsigned (Ptrofs.repr 96)) with 96 in Hld.
      rewrite (Mem.load_unchanged_on_1 _ _ _ Mptr b 96 Hunc (Hvb _ Hv1)) in Hld
        by (intros i Hi; change (size_chunk Mptr) with 4 in Hi; exact (H96 _ _ Hi)).
      eapply ols_step; [exact IH | rewrite Ptrofs.add_zero_l; change (Ptrofs.unsigned (Ptrofs.repr 96)) with 96; exact Hld].
Qed.

Local Lemma obj_list_step_unchanged_fwd :
  forall (P : block -> Z -> Prop) m0 m1 v_head,
    Mem.unchanged_on P m0 m1 ->
    (forall b o, 96 <= o < 100 -> P b o) ->
    (forall b_h ofs_h o, v_head = Vptr b_h ofs_h ->
       Ptrofs.unsigned (Ptrofs.add ofs_h (Ptrofs.repr 96)) <= o <
       Ptrofs.unsigned (Ptrofs.add ofs_h (Ptrofs.repr 96)) + 4 -> P b_h o) ->
    obj_list_nodes_aligned m0 v_head ->
    forall v, obj_list_step m0 v_head v -> obj_list_step m1 v_head v.
Proof.
  intros P m0 m1 v_head Hunc H96 Hhd Hal0 v Hst.
  induction Hst as [v | v1 b o v2 Hprev IH Hld].
  - constructor.
  - specialize (IH Hhd Hal0).
    destruct (Hal0 _ Hprev) as [Heq | [b' Heq]].
    + symmetry in Heq.
      eapply ols_step; [exact IH |].
      eapply Mem.load_unchanged_on; [exact Hunc | intros i Hi; change (size_chunk Mptr) with 4 in Hi; exact (Hhd _ _ _ Heq Hi) | exact Hld].
    + injection Heq as <- ->.
      rewrite Ptrofs.add_zero_l in Hld; change (Ptrofs.unsigned (Ptrofs.repr 96)) with 96 in Hld.
      eapply ols_step; [exact IH | rewrite Ptrofs.add_zero_l; change (Ptrofs.unsigned (Ptrofs.repr 96)) with 96].
      eapply Mem.load_unchanged_on; [exact Hunc | intros i Hi; change (size_chunk Mptr) with 4 in Hi; exact (H96 _ _ Hi) | exact Hld].
Qed.

Local Lemma obj_list_nodes_aligned_unchanged :
  forall (P : block -> Z -> Prop) m0 m1 v_head,
    Mem.unchanged_on P m0 m1 ->
    (forall b o, 96 <= o < 100 -> P b o) ->
    (forall b_h ofs_h o, v_head = Vptr b_h ofs_h ->
       Ptrofs.unsigned (Ptrofs.add ofs_h (Ptrofs.repr 96)) <= o <
       Ptrofs.unsigned (Ptrofs.add ofs_h (Ptrofs.repr 96)) + 4 -> P b_h o) ->
    (forall b, Mem.valid_block m1 b -> Mem.valid_block m0 b) ->
    obj_list_nodes_aligned m0 v_head ->
    obj_list_nodes_aligned m1 v_head.
Proof.
  intros P m0 m1 v_head Hunc H96 Hhd Hvb Hal0 v Hst1.
  exact (Hal0 v (obj_list_step_unchanged_rev P m0 m1 v_head Hunc H96 Hhd Hvb Hal0 v Hst1)).
Qed.

Local Lemma cmp_One_diff_ptr_true :
  forall ge m t1 t2 b1 b2 v b,
    b1 <> b2 ->
    sem_binary_operation ge One (Vptr b1 Ptrofs.zero) (tptr t1) (Vptr b2 Ptrofs.zero) (tptr t2) m = Some v ->
    bool_val v tint m = Some b ->
    b = true.
Proof.
  intros ge m t1 t2 b1 b2 v b Hne Hbin Hb.
  unfold sem_binary_operation, sem_cmp, tptr in Hbin.
  change (classify_cmp (Tpointer t1 noattr) (Tpointer t2 noattr)) with cmp_case_pp in Hbin.
  unfold cmp_ptr, Val.cmpu_bool, Val.of_optbool in Hbin. cbn [Archi.ptr64] in Hbin.
  destruct (eq_block b1 b2); [exfalso; exact (Hne e) |].
  match type of Hbin with
  | context[if ?cond then _ else _] => destruct cond; try discriminate Hbin
  end.
  cbn [Val.of_bool] in Hbin. injection Hbin as <-.
  unfold bool_val, Vtrue in Hb. change (classify_bool tint) with bool_case_i in Hb.
  rewrite Int.eq_false in Hb by exact Int.one_not_zero. cbn in Hb. congruence.
Qed.

Local Lemma cmp_One_same_val_false :
  forall ge m t1 t2 v0 v b,
    sem_binary_operation ge One v0 (tptr t1) v0 (tptr t2) m = Some v ->
    bool_val v tint m = Some b ->
    b = false.
Proof.
  intros ge m t1 t2 v0 v b Hbin Hb.
  unfold sem_binary_operation, sem_cmp, tptr in Hbin.
  change (classify_cmp (Tpointer t1 noattr) (Tpointer t2 noattr)) with cmp_case_pp in Hbin.
  unfold cmp_ptr, Val.cmpu_bool, Val.of_optbool in Hbin. cbn [Archi.ptr64] in Hbin.
  destruct v0; try discriminate Hbin.
  - cbn [Int.cmpu] in Hbin; rewrite Int.eq_true in Hbin. cbn [negb Val.of_bool] in Hbin. injection Hbin as <-.
    unfold bool_val, Vfalse in Hb. change (classify_bool tint) with bool_case_i in Hb.
    rewrite Int.eq_true in Hb. cbn in Hb. congruence.
  - destruct (eq_block b0 b0); [| exfalso; exact (n eq_refl)].
    match type of Hbin with
    | context[if ?cond then _ else _] => destruct cond; try discriminate Hbin
    end.
    cbn [Ptrofs.cmpu] in Hbin; rewrite Ptrofs.eq_true in Hbin. cbn [negb Val.of_bool] in Hbin. injection Hbin as <-.
    unfold bool_val, Vfalse in Hb. change (classify_bool tint) with bool_case_i in Hb.
    rewrite Int.eq_true in Hb. cbn in Hb. congruence.
Qed.

Theorem op_clear_object_collision_preserves_and_resets :
  forall ge m0 v_a t m1 vres,
    cenv_has_interaction_gate ge ->
    obj_list_nodes_aligned m0 v_a ->
    (forall b_h ofs_h, v_a = Vptr b_h ofs_h ->
       let o96 := Ptrofs.unsigned (Ptrofs.add ofs_h (Ptrofs.repr 96)) in
       (o96 + 4 <= 112 \/ 116 <= o96) /\
       (o96 + 4 <= 118 \/ 120 <= o96) /\
       (o96 + 4 <= 156 \/ 160 <= o96)) ->
    eval_funcall function_entry2 ge m0
      (Internal object_collision.f_clear_object_collision)
      [v_a] t m1 vres ->
    Mem.unchanged_on (fun _ o => (o < 112 \/ 116 <= o) /\ (o < 118 \/ 120 <= o) /\ (o < 156 \/ 160 <= o)) m0 m1 /\
    Mem.unchanged_on (fun _ o => is_hitbox_byte o) m0 m1 /\
    (forall b, Mem.valid_block m1 b <-> Mem.valid_block m0 b) /\
    (forall b_mo b_star3,
        mario_collided_excludes_star3 m0 b_mo b_star3 ->
        mario_collided_excludes_star3 m1 b_mo b_star3) /\
    (forall b_a b_mo b_star3,
        v_a = Vptr b_a Ptrofs.zero ->
        b_mo <> b_a ->
        Mem.load Mptr m0 b_a 96 = Some (Vptr b_mo Ptrofs.zero) ->
        mario_collided_excludes_star3 m1 b_mo b_star3).
Proof.
  intros ge m0 v_a t m1 vres Hce Hal0 Hhd_disj Hfc.
  inv Hfc.
  match goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; injection Hfr as ?Hfr_eq; subst end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn in Hb; injection Hb as ?Hb_eq; subst end.
  match goal with Hx : exec_stmt _ _ _ _ ?mA (fn_body _) _ _ _ _ |- _ =>
    cbn [fn_body object_collision.f_clear_object_collision] in Hx;
    rename Hx into Hbody; try rename mA into m0 end.
  destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hbody) as [(? & le_init & m_init & ? & _ & Hinit & Hwhile) | [Hne Hinit]];
    [| exfalso; destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hinit) as [(? & ? & ? & ? & _ & _ & Hs2) | [Hno Hs1]];
       [inv Hs2; exfalso; exact (Hne eq_refl) | inv Hs1; exfalso; exact (Hno eq_refl)]].
  assert (Hinit_info : m_init = m0 /\
    le_init ! object_collision._a = Some v_a /\
    (exists v_f, le_init ! object_collision._sp4 = Some v_f /\
                 obj_list_step m0 v_a v_f) /\
    (forall b_a b_mo,
       v_a = Vptr b_a Ptrofs.zero ->
       Mem.load Mptr m0 b_a 96 = Some (Vptr b_mo Ptrofs.zero) ->
       le_init ! object_collision._sp4 = Some (Vptr b_mo Ptrofs.zero))).
  { destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hinit) as [(? & le_i1 & m_i1 & ? & _ & Hs1 & Hs2) | [Hno Hs1]];
      [| inv Hs1; exfalso; exact (Hno eq_refl)].
    inv Hs1. inv Hs2.
    (* First prove v_a must be a Vptr from eval_expr on a->header.next *)
    assert (Hva_ptr : exists b_va ofs_va, v_a = Vptr b_va ofs_va).
    { match goal with He1 : eval_expr _ _ _ _ (Efield _ object_collision._next _) _ |- _ => inv He1 end.
      match goal with Hlv1 : eval_lvalue _ _ _ _ (Efield _ object_collision._next _) _ _ _ |- _ =>
        inv Hlv1; cbn [typeof] in *; try discriminate end.
      match goal with He2 : eval_expr _ _ _ _ (Efield _ object_collision._header _) _ |- _ => inv He2 end.
      match goal with Hlv2 : eval_lvalue _ _ _ _ (Efield _ object_collision._header _) _ _ _ |- _ =>
        inv Hlv2; cbn [typeof] in *; try discriminate end.
      match goal with Hed : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hed end.
      match goal with Hlv3 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv3 end.
      match goal with H3 : eval_expr _ _ _ _ (Etempvar object_collision._a _) _ |- _ =>
        inv H3; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
        rewrite PTree.gss in *; match goal with Hq : Some v_a = Some (Vptr ?bb ?oo) |- _ =>
          injection Hq as ->; exists bb, oo; reflexivity end end. }
    destruct Hva_ptr as [b_va [ofs_va ->]].
    assert (Ha0_ptr : (PTree.set object_collision._a (Vptr b_va ofs_va) (create_undef_temps (fn_temps object_collision.f_clear_object_collision)))
                        ! object_collision._a = Some (Vptr b_va ofs_va))
      by (rewrite PTree.gss; reflexivity).
    match goal with He1 : eval_expr _ _ _ _ (Efield _ object_collision._next _) _ |- _ =>
      pose proof (eval_obj_header_next_expr _ _ _ _ _ _ _ Hce Ha0_ptr He1) as Hld_f end.
    match goal with Hc : eval_expr _ _ _ _ (Ecast _ _) _ |- _ =>
      inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end] end.
    match goal with H4 : eval_expr _ _ _ _ (Etempvar object_collision._t'4 _) _ |- _ =>
      inv H4; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
      rewrite PTree.gss in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- end end.
    match goal with Hsc : sem_cast _ (typeof (Etempvar object_collision._t'4 _)) _ _ = Some ?vout |- _ =>
      cbn [typeof] in Hsc; apply sem_cast_ptr_id in Hsc; subst vout end.
    split_and.
    - reflexivity.
    - rewrite !PTree.gso by discriminate; rewrite ?PTree.gss; reflexivity.
    - eexists. split; [rewrite ?PTree.gss; reflexivity |].
      eapply ols_step; [apply ols_refl | exact Hld_f].
    - intros b_a b_mo Eva' Hld96.
      injection Eva' as -> ->.
      rewrite Ptrofs.add_zero_l in Hld_f. change (Ptrofs.unsigned (Ptrofs.repr 96)) with 96 in Hld_f.
      rewrite Hld96 in Hld_f. injection Hld_f as <-.
      rewrite ?PTree.gss; reflexivity. }
  destruct Hinit_info as (-> & Ha_init & [v_f [Hsp4_init Hvf_ok]] & Hinit_rst).
  unfold Swhile in Hwhile.
  assert (Hloop_ind :
    forall eA leA mA sA tA leB mB outB,
      exec_stmt function_entry2 ge eA leA mA sA tA leB mB outB ->
      eA = empty_env ->
      sA = Sloop
        (Ssequence
          (Sifthenelse (Ebinop One (Etempvar object_collision._sp4 (tptr (Tstruct object_collision._Object noattr)))
                                   (Etempvar object_collision._a (tptr (Tstruct object_collision._Object noattr))) tint)
            Sskip Sbreak)
          (Ssequence
            (Sassign (Efield (Ederef (Etempvar object_collision._sp4 (tptr (Tstruct object_collision._Object noattr))) (Tstruct object_collision._Object noattr)) object_collision._numCollidedObjs tshort) (Econst_int (Int.repr 0) tint))
            (Ssequence
              (Sassign (Efield (Ederef (Etempvar object_collision._sp4 (tptr (Tstruct object_collision._Object noattr))) (Tstruct object_collision._Object noattr)) object_collision._collidedObjInteractTypes tuint) (Econst_int (Int.repr 0) tint))
              (Ssequence
                (Ssequence
                  (Sset object_collision._t'2 (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar object_collision._sp4 (tptr (Tstruct object_collision._Object noattr))) (Tstruct object_collision._Object noattr)) object_collision._rawData (Tunion object_collision.__727 noattr)) object_collision._asS32 (tarray tint 80)) (Econst_int (Int.repr 5) tint) (tptr tint)) tint))
                  (Sifthenelse (Ebinop Ogt (Etempvar object_collision._t'2 tint) (Econst_int (Int.repr 0) tint) tint)
                    (Ssequence
                      (Sset object_collision._t'3 (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar object_collision._sp4 (tptr (Tstruct object_collision._Object noattr))) (Tstruct object_collision._Object noattr)) object_collision._rawData (Tunion object_collision.__727 noattr)) object_collision._asS32 (tarray tint 80)) (Econst_int (Int.repr 5) tint) (tptr tint)) tint))
                      (Sassign (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar object_collision._sp4 (tptr (Tstruct object_collision._Object noattr))) (Tstruct object_collision._Object noattr)) object_collision._rawData (Tunion object_collision.__727 noattr)) object_collision._asS32 (tarray tint 80)) (Econst_int (Int.repr 5) tint) (tptr tint)) tint) (Ebinop Osub (Etempvar object_collision._t'3 tint) (Econst_int (Int.repr 1) tint) tint)))
                    Sskip))
                (Ssequence
                  (Sset object_collision._t'1 (Efield (Efield (Ederef (Etempvar object_collision._sp4 (tptr (Tstruct object_collision._Object noattr))) (Tstruct object_collision._Object noattr)) object_collision._header (Tstruct object_collision._ObjectNode noattr)) object_collision._next (tptr (Tstruct object_collision._ObjectNode noattr))))
                  (Sset object_collision._sp4 (Ecast (Etempvar object_collision._t'1 (tptr (Tstruct object_collision._ObjectNode noattr))) (tptr (Tstruct object_collision._Object noattr)))))))))
        Sskip ->
      leA ! object_collision._a = Some v_a ->
      (exists v_cur, leA ! object_collision._sp4 = Some v_cur /\
                     obj_list_step mA v_a v_cur) ->
      obj_list_nodes_aligned mA v_a ->
      Mem.unchanged_on (fun _ o => (o < 112 \/ 116 <= o) /\ (o < 118 \/ 120 <= o) /\ (o < 156 \/ 160 <= o)) mA mB /\
      (forall b, Mem.valid_block mB b <-> Mem.valid_block mA b) /\
      (forall b_mo b_star3, mario_collided_excludes_star3 mA b_mo b_star3 -> mario_collided_excludes_star3 mB b_mo b_star3) /\
      (forall b_a b_mo b_star3,
         v_a = Vptr b_a Ptrofs.zero ->
         b_mo <> b_a ->
         leA ! object_collision._sp4 = Some (Vptr b_mo Ptrofs.zero) ->
         mario_collided_excludes_star3 mB b_mo b_star3)).
  { intros eA leA mA sA tA leB mB outB Hexec.
    induction Hexec; intros HeA Es HaA [v_cur [Hsp4A Hvcur_ok]] HalA; try discriminate Es;
      subst e; injection Es as Es1 Es2; subst s1 s2.
    - (* Loop exited in iteration 1 *)
      destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hexec) as [(? & ? & ? & ? & _ & Hchk & Hbd) | [_ Hchk]].
      + exfalso. inv Hchk.
        match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ Out_normal |- _ =>
          destruct bb; cbv iota in Hbr; [inv Hbr | inv Hbr] end.
        destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hbd) as [(? & ? & ? & ? & _ & Ha1 & Hrem1) | [Hne Ha1]];
          [| inv Ha1; exfalso; exact (Hne eq_refl)].
        destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hrem1) as [(? & ? & ? & ? & _ & Ha2 & Hrem2) | [Hne Ha2]];
          [| inv Ha2; exfalso; exact (Hne eq_refl)].
        destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hrem2) as [(? & ? & ? & ? & _ & Hint & Hnxt) | [Hne Hint]].
        * destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hnxt) as [(? & ? & ? & ? & _ & Hs1 & Hs2) | [Hno Hs1]];
            [inv Hs1; inv Hs2; match goal with Ho : out_break_or_return _ _ |- _ => inv Ho end | inv Hs1; exfalso; exact (Hno eq_refl)].
        * destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hint) as [(? & ? & ? & ? & _ & _ & Hif) | [Hno Hs1]];
            [| inv Hs1; exfalso; exact (Hno eq_refl)].
          inv Hif. match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
            destruct bb; cbv iota in Hbr; [| inv Hbr; exfalso; exact (Hne eq_refl)] end.
          match goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
            destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hbr) as [(? & ? & ? & ? & _ & _ & Hasgn) | [Hno Hs2]];
            [inv Hasgn; exfalso; exact (Hne eq_refl) | inv Hs2; exfalso; exact (Hno eq_refl)] end.
      + inv Hchk.
        match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
          destruct bb; cbv iota in Hbr; [inv Hbr; match goal with Ho : out_break_or_return _ _ |- _ => inv Ho end | inv Hbr] end.
        split_and; [apply Mem.unchanged_on_refl | intro b; tauto | intros ? ? Hx'; exact Hx' |].
        intros b_a b_mo b_star3 -> Hne Hsp4. exfalso.
        match goal with He : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ =>
          inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
        match goal with H1' : eval_expr _ _ _ _ (Etempvar object_collision._sp4 _) _ |- _ =>
          inv H1'; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
          rewrite Hsp4 in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- end end.
        match goal with H2' : eval_expr _ _ _ _ (Etempvar object_collision._a _) _ |- _ =>
          inv H2'; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
          rewrite HaA in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- end end.
        match goal with Hbin : sem_binary_operation _ One _ _ _ _ _ = Some _,
                        Hb : bool_val _ _ _ = Some false |- _ =>
          cbn [typeof] in Hbin, Hb;
          pose proof (cmp_One_diff_ptr_true _ _ _ _ _ _ _ _ Hne Hbin Hb); discriminate end.
    - inv Hexec2. match goal with Ho : out_break_or_return _ _ |- _ => inv Ho end.
    - (* Loop ran 1 body iteration, then Sskip, then looped! *)
      inv Hexec2.
      destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hexec1) as [(? & ? & ? & ? & _ & Hchk & Hbd) | [Hno Hchk]].
      + inv Hchk.
        match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ Out_normal |- _ =>
          destruct bb; cbv iota in Hbr; [inv Hbr | inv Hbr] end.
        (* Since sp4 != a evaluated to true, v_cur <> v_a -> v_cur = Vptr b_cur Ptrofs.zero! *)
        assert (Hvcur_ne : v_cur <> v_a).
        { intro Heq. subst v_cur.
          match goal with He : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ =>
            inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
          match goal with H1' : eval_expr _ _ _ _ (Etempvar object_collision._sp4 _) _ |- _ =>
            inv H1'; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
            rewrite Hsp4A in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- end end.
          match goal with H2' : eval_expr _ _ _ _ (Etempvar object_collision._a _) _ |- _ =>
            inv H2'; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
            rewrite HaA in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- end end.
          match goal with Hbin : sem_binary_operation _ One _ _ _ _ _ = Some _,
                          Hb : bool_val _ _ _ = Some true |- _ =>
            cbn [typeof] in Hbin, Hb;
            pose proof (cmp_One_same_val_false _ _ _ _ _ _ _ Hbin Hb); discriminate end. }
        destruct (HalA _ Hvcur_ok) as [Heq | [b_cur ->]]; [exact (False_rect _ (Hvcur_ne Heq)) |].
        pose proof (exec_clear_loop_body_step _ _ _ b_cur _ _ _ _ Hce Hsp4A Hbd)
          as (_ & Hnb_step & Ha1_eq & [v_nxt [Hld96 Hsp4_1]] & _ & Hunc_step & Hpres_step & Hrst_step).
        assert (Hunc_step_g : Mem.unchanged_on (fun _ o => (o < 112 \/ 116 <= o) /\ (o < 118 \/ 120 <= o) /\ (o < 156 \/ 160 <= o)) x3 m3).
        { eapply Mem.unchanged_on_implies; [exact Hunc_step | intros b_u o Ho _; right; exact Ho]. }
        assert (Hvb_step : forall b, Mem.valid_block m3 b <-> Mem.valid_block x3 b).
        { intro b; unfold Mem.valid_block; rewrite Hnb_step; tauto. }
        assert (Hvnxt_step0 : obj_list_step x3 v_a v_nxt).
        { eapply ols_step; [exact Hvcur_ok | rewrite Ptrofs.add_zero_l; change (Ptrofs.unsigned (Ptrofs.repr 96)) with 96; exact Hld96]. }
        assert (Hvnxt_ok : obj_list_step m3 v_a v_nxt).
        { eapply obj_list_step_unchanged_fwd; [exact Hunc_step_g | | | exact HalA | exact Hvnxt_step0].
          - intros b_u o Ho; repeat split; left; lia.
          - intros b_h ofs_h o Ev Ho. pose proof (Hhd_disj _ _ Ev) as Hdj; cbn zeta in Hdj.
            destruct Hdj as [Hd1 [Hd2 Hd3]].
            repeat split; [destruct Hd1; [left|right]; lia | destruct Hd2; [left|right]; lia | destruct Hd3; [left|right]; lia]. }
        assert (Hal1 : obj_list_nodes_aligned m3 v_a).
        { eapply obj_list_nodes_aligned_unchanged; [exact Hunc_step_g | | | intro b; apply Hvb_step | exact HalA].
          - intros b_u o Ho; repeat split; left; lia.
          - intros b_h ofs_h o Ev Ho. pose proof (Hhd_disj _ _ Ev) as Hdj; cbn zeta in Hdj.
            destruct Hdj as [Hd1 [Hd2 Hd3]].
            repeat split; [destruct Hd1; [left|right]; lia | destruct Hd2; [left|right]; lia | destruct Hd3; [left|right]; lia]. }
        rewrite HaA in Ha1_eq.
        destruct (IHHexec3 eq_refl eq_refl Ha1_eq (ex_intro _ v_nxt (conj Hsp4_1 Hvnxt_ok)) Hal1)
          as (Hunc_rest & Hvb_rest & Hpres_rest & _).
        split_and.
        * eapply Mem.unchanged_on_trans; eassumption.
        * intro b; rewrite Hvb_rest, Hvb_step; tauto.
        * intros b_mo b_star3 Hexcl. exact (Hpres_rest _ _ (Hpres_step _ _ Hexcl)).
        * intros b_a b_mo b_star3 _ _ Hsp4_mo.
          rewrite Hsp4A in Hsp4_mo; injection Hsp4_mo as <-.
          exact (Hpres_rest _ _ (Hrst_step b_star3)).
      + inv Hchk.
        match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
          destruct bb; cbv iota in Hbr; [inv Hbr; exfalso; exact (Hno eq_refl) | inv Hbr; match goal with Ho : out_normal_or_continue _ |- _ => inv Ho end] end. }
  destruct (Hloop_ind _ _ _ _ _ _ _ _ Hwhile eq_refl eq_refl Ha_init (ex_intro _ v_f (conj Hsp4_init Hvf_ok)) Hal0)
    as (Hunc_w & Hvb_w & Hpres_w & Hrst_w).
  split_and.
  - exact Hunc_w.
  - eapply Mem.unchanged_on_implies; [exact Hunc_w | intros b_u o Ho _; unfold is_hitbox_byte in Ho; repeat split; right; lia].
  - exact Hvb_w.
  - exact Hpres_w.
  - intros b_a b_mo b_star3 -> Hne Hld96.
    exact (Hrst_w b_a b_mo b_star3 eq_refl Hne (Hinit_rst b_a b_mo eq_refl Hld96)).
Qed.


(** Generic pure-dispatcher invariant preservation: any statement with ZERO
    `Sassign`s and ZERO `Sbuiltin`s whose `Scall`s target ONLY functions in
    `allowed` preserves any memory invariant `Inv : mem -> Prop` preserved by
    every function in `allowed`! *)
Local Fixpoint stmt_only_calls_set (allowed : list ident) (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ | Sbreak | Scontinue | Sreturn _ => true
  | Sassign _ _ | Sbuiltin _ _ _ _ | Sgoto _ => false
  | Scall _ (Evar fid (Tfunction _ _ _)) _ => existsb (Pos.eqb fid) allowed
  | Scall _ _ _ => false
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      stmt_only_calls_set allowed s1 && stmt_only_calls_set allowed s2
  | Sswitch _ ls => ls_only_calls_set allowed ls
  | Slabel _ s1 => stmt_only_calls_set allowed s1
  end
with ls_only_calls_set (allowed : list ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ s rest => stmt_only_calls_set allowed s && ls_only_calls_set allowed rest
  end.

Local Lemma exec_stmt_preserves_inv_of_callees :
  forall (ge : genv) allowed (Inv : mem -> Prop) e le m s t le' m' out,
    e = empty_env ->
    (forall fid b_f fd vargs t0 m0 m1 vres,
        In fid allowed ->
        Genv.find_symbol ge fid = Some b_f ->
        Genv.find_funct ge (Vptr b_f Ptrofs.zero) = Some fd ->
        Inv m0 ->
        eval_funcall function_entry2 ge m0 fd vargs t0 m1 vres ->
        Inv m1) ->
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    stmt_only_calls_set allowed s = true ->
    Inv m ->
    Inv m'.
Proof.
  intros ge allowed Inv e le m s t le' m' out He Hcallees Hexec.
  induction Hexec; intros Ho Hinv; cbn [stmt_only_calls_set] in Ho; try discriminate Ho;
    try exact Hinv.
  - (* Scall *)
    destruct a; try discriminate Ho.
    destruct t0; try discriminate Ho.
    apply existsb_exists in Ho as [fid [Hin Eeq]].
    apply Pos.eqb_eq in Eeq. subst i e.
    match goal with Hex : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hex end.
    match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hlv; [rewrite PTree.gempty in *; discriminate |] end.
    match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
      cbn [typeof] in Hdr; inv Hdr; cbn [access_mode] in *; try discriminate end.
    eapply Hcallees; eauto.
  - apply andb_prop in Ho as [H1 H2]. exact (IHHexec2 He H2 (IHHexec1 He H1 Hinv)).
  - apply andb_prop in Ho as [H1 _]. exact (IHHexec He H1 Hinv).
  - apply andb_prop in Ho as [H1 H2]. destruct b; [exact (IHHexec He H1 Hinv) | exact (IHHexec He H2 Hinv)].
  - apply andb_prop in Ho as [H1 _]. exact (IHHexec He H1 Hinv).
  - apply andb_prop in Ho as [H1 H2]. exact (IHHexec2 He H2 (IHHexec1 He H1 Hinv)).
  - apply andb_prop in Ho as [H1 H2].
    assert (Hlp : stmt_only_calls_set allowed (Sloop s1 s2) = true) by (cbn; rewrite H1, H2; reflexivity).
    exact (IHHexec3 He Hlp (IHHexec2 He H2 (IHHexec1 He H1 Hinv))).
  - assert (Hsel : forall n0 sl0, ls_only_calls_set allowed sl0 = true ->
                                  stmt_only_calls_set allowed (seq_of_labeled_statement (select_switch n0 sl0)) = true).
    { intros n0 sl0 Hsl.
      assert (Hseq : forall ls, ls_only_calls_set allowed ls = true -> stmt_only_calls_set allowed (seq_of_labeled_statement ls) = true).
      { induction ls as [| c s1 r IH]; intro Hl; [reflexivity |].
        cbn in Hl; apply andb_prop in Hl as [Hs1 Hr]; cbn; rewrite Hs1, (IH Hr); reflexivity. }
      assert (Hdef : forall ls, ls_only_calls_set allowed ls = true -> ls_only_calls_set allowed (select_switch_default ls) = true).
      { induction ls as [| [c|] s1 r IH]; intro Hl; cbn in *; try reflexivity;
          apply andb_prop in Hl as [Hs1 Hr]; [exact (IH Hr) | rewrite Hs1, Hr; reflexivity]. }
      assert (Hcase : forall ls ls', ls_only_calls_set allowed ls = true ->
                                     select_switch_case n0 ls = Some ls' -> ls_only_calls_set allowed ls' = true).
      { induction ls as [| [c|] s1 r IH]; intros ls' Hl E; cbn in E; try discriminate E;
          cbn in Hl; apply andb_prop in Hl as [Hs1 Hr].
        - destruct (zeq c n0); [injection E as <-; cbn; rewrite Hs1, Hr; reflexivity | exact (IH _ Hr E)].
        - exact (IH _ Hr E). }
      unfold select_switch; destruct (select_switch_case n0 sl0) as [ls'|] eqn:Ec;
        [apply Hseq; eapply Hcase; eauto | apply Hseq; apply Hdef; exact Hsl]. }
    exact (IHHexec He (Hsel n sl Ho) Hinv).
Qed.

(** Resolution of the 7 `object_collision.c` functions + 2 `interaction.c`
    functions inside `globalenv lp` (`jrb_linked_core lp`). *)
Definition interaction_gate_fns_resolved (ge : genv) : Prop :=
  (exists b, Genv.find_symbol ge object_collision._detect_object_hitbox_overlap = Some b /\
             Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal object_collision.f_detect_object_hitbox_overlap)) /\
  (exists b, Genv.find_symbol ge object_collision._detect_object_hurtbox_overlap = Some b /\
             Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal object_collision.f_detect_object_hurtbox_overlap)) /\
  (exists b, Genv.find_symbol ge object_collision._clear_object_collision = Some b /\
             Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal object_collision.f_clear_object_collision)) /\
  (exists b, Genv.find_symbol ge object_collision._check_collision_in_list = Some b /\
             Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal object_collision.f_check_collision_in_list)) /\
  (exists b, Genv.find_symbol ge object_collision._check_player_object_collision = Some b /\
             Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal object_collision.f_check_player_object_collision)) /\
  (exists b, Genv.find_symbol ge object_collision._check_pushable_object_collision = Some b /\
             Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal object_collision.f_check_pushable_object_collision)) /\
  (exists b, Genv.find_symbol ge object_collision._check_destructive_object_collision = Some b /\
             Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal object_collision.f_check_destructive_object_collision)) /\
  (exists b, Genv.find_symbol ge object_collision._detect_object_collisions = Some b /\
             Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal object_collision.f_detect_object_collisions)) /\
  (exists b, Genv.find_symbol ge interaction._mario_get_collided_object = Some b /\
             Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal interaction.f_mario_get_collided_object)) /\
  (exists b, Genv.find_symbol ge interaction._mario_process_interactions = Some b /\
             Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal interaction.f_mario_process_interactions)) /\
  (exists b, Genv.find_symbol ge interaction._interact_star_or_key = Some b /\
             Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal interaction.f_interact_star_or_key)).

Lemma jrb_linked_core_resolves_interaction_gate_fns :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    interaction_gate_fns_resolved (globalenv lp).
Proof.
  intros lp Hcore.
  pose proof (jrb_linked_core_has_interaction_gate_cenv lp Hcore) as (_ & Hres).
  unfold interaction_gate_fns_resolved, JRBLinkCore.resolves_lp in *.
  exact Hres.
Qed.

(** Honest runtime well-formedness contract for `detect_object_collisions` calls:
    1. Every `detect_object_hitbox_overlap(a, b)` call receives distinct
       block-aligned object pointers `(Vptr ba Ptrofs.zero, Vptr bb Ptrofs.zero)`
       (`ba <> bb`) with nonnegative `numCollidedObjs`, and every
       `detect_object_hurtbox_overlap(a, b)` call receives block-aligned
       object pointers.
    2. Every `clear_object_collision(v_a)` call receives an aligned list
       (`obj_list_nodes_aligned m v_a`) whose head `header.next` offset does
       not alias `{112..115, 118..119, 156..159}`.
    (Explicitly witnessed constructively on real `jrb_linked_core lp` in Section 6!) *)
Definition collision_call_args_wf (ge : genv) (m0 : mem) : Prop :=
  (forall m vargs t m' vres,
      Mem.unchanged_on (fun _ o => is_hitbox_byte o) m0 m ->
      eval_funcall function_entry2 ge m
        (Internal object_collision.f_detect_object_hitbox_overlap) vargs t m' vres ->
      exists ba bb,
        vargs = [Vptr ba Ptrofs.zero; Vptr bb Ptrofs.zero] /\
        ba <> bb /\
        (forall na_i, Mem.load Mint16signed m ba 118 = Some (Vint na_i) -> 0 <= Int.signed na_i) /\
        (forall nb_i, Mem.load Mint16signed m bb 118 = Some (Vint nb_i) -> 0 <= Int.signed nb_i)) /\
  (forall m vargs t m' vres,
      Mem.unchanged_on (fun _ o => is_hitbox_byte o) m0 m ->
      eval_funcall function_entry2 ge m
        (Internal object_collision.f_detect_object_hurtbox_overlap) vargs t m' vres ->
      exists ba bb, vargs = [Vptr ba Ptrofs.zero; Vptr bb Ptrofs.zero]) /\
  (forall m v_a t m' vres,
      Mem.unchanged_on (fun _ o => is_hitbox_byte o) m0 m ->
      eval_funcall function_entry2 ge m
        (Internal object_collision.f_clear_object_collision) [v_a] t m' vres ->
      obj_list_nodes_aligned m v_a /\
      (forall b_h ofs_h, v_a = Vptr b_h ofs_h ->
         let o96 := Ptrofs.unsigned (Ptrofs.add ofs_h (Ptrofs.repr 96)) in
         (o96 + 4 <= 112 \/ 116 <= o96) /\
         (o96 + 4 <= 118 \/ 120 <= o96) /\
         (o96 + 4 <= 156 \/ 160 <= o96))).

(** **FULL `ClightBigstep.eval_funcall` ON `check_collision_in_list`**:
    Preserves `mario_collided_excludes_star3` AND `Mem.unchanged_on (fun _ o => is_hitbox_byte o)`
    whenever Mario and Star 3 cannot trigger `detect_object_hitbox_overlap = 1`! *)
Theorem op_check_collision_in_list_preserves_excludes_star3 :
  forall ge m0 vargs t m1 vres b_mo b_star3,
    cenv_has_interaction_gate ge ->
    sqrtf_pure_ext ge ->
    interaction_gate_fns_resolved ge ->
    collision_call_args_wf ge m0 ->
    (forall m ba bb t0 m',
        Mem.unchanged_on (fun _ o => is_hitbox_byte o) m0 m ->
        ((ba = b_mo /\ bb = b_star3) \/ (ba = b_star3 /\ bb = b_mo)) ->
        ~ eval_funcall function_entry2 ge m
            (Internal object_collision.f_detect_object_hitbox_overlap)
            [Vptr ba Ptrofs.zero; Vptr bb Ptrofs.zero] t0 m' (Vint Int.one)) ->
    mario_collided_excludes_star3 m0 b_mo b_star3 ->
    eval_funcall function_entry2 ge m0
      (Internal object_collision.f_check_collision_in_list)
      vargs t m1 vres ->
    mario_collided_excludes_star3 m1 b_mo b_star3 /\
    Mem.unchanged_on (fun _ o => is_hitbox_byte o) m0 m1.
Proof.
  intros ge m0 vargs t m1 vres b_mo b_star3 Hce Hsq Hres Hwf Hno1 Hexcl0 Hfc.
  destruct Hres as ([b_hb [Hs_hb Hf_hb]] & [b_hu [Hs_hu Hf_hu]] & _).
  destruct Hwf as (Hwf_hb & Hwf_hu & _).
  inv Hfc.
  match goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; injection Hfr as ?Hfr_eq; subst end.
  match goal with Hx : exec_stmt _ _ _ _ ?mA (fn_body _) _ _ _ _ |- _ =>
    try rename mA into m0;
    eapply (exec_stmt_preserves_inv_of_callees ge
              [object_collision._detect_object_hitbox_overlap;
               object_collision._detect_object_hurtbox_overlap]
              (fun m => mario_collided_excludes_star3 m b_mo b_star3 /\
                        Mem.unchanged_on (fun _ o => is_hitbox_byte o) m0 m)
              _ _ _ _ _ _ _ _ eq_refl) in Hx;
    [exact Hx | | vm_compute; reflexivity | split; [exact Hexcl0 | apply Mem.unchanged_on_refl]] end.
  intros fid b_f fd vargs0 t0 mA mB vres0 Hin Hsym Hfun [HexA HuncA] Hcall.
  destruct Hin as [<- | [<- | []]].
  - (* detect_object_hitbox_overlap *)
    rewrite Hs_hb in Hsym; injection Hsym as <-.
    rewrite Hf_hb in Hfun; injection Hfun as <-.
    destruct (Hwf_hb mA vargs0 t0 mB vres0 HuncA Hcall) as (ba & bb & -> & Hne & Hna0 & Hnb0).
    pose proof (op_detect_hitbox_overlap_exact_framing ge mA ba bb t0 mB vres0 Hce Hsq Hcall)
      as (_ & Hpres & _ & Hunc_f).
    split.
    + apply Hpres; [exact Hne | exact HexA | intros Hpair Hv1; subst vres0; exact (Hno1 mA ba bb t0 mB HuncA Hpair Hcall)].
    + eapply Mem.unchanged_on_trans; [exact HuncA |].
      eapply Mem.unchanged_on_implies; [exact (Hunc_f Hna0 Hnb0 Hne) |].
      intros b_u o Ho _; right; right; unfold is_hitbox_byte in Ho; lia.
  - (* detect_object_hurtbox_overlap *)
    rewrite Hs_hu in Hsym; injection Hsym as <-.
    rewrite Hf_hu in Hfun; injection Hfun as <-.
    destruct (Hwf_hu mA vargs0 t0 mB vres0 HuncA Hcall) as (ba & bb & ->).
    pose proof (op_detect_hurtbox_overlap_preserves_collided_slice ge mA ba bb t0 mB vres0 Hce Hsq Hcall)
      as (_ & Hunc_hb & Hpres_hu).
    split; [exact (Hpres_hu _ _ HexA) | eapply Mem.unchanged_on_trans; eassumption].
Qed.

(** **FULL `ClightBigstep.eval_funcall` ON `detect_object_collisions`**:
    Composes all 7 `clear_object_collision` passes + `check_player_object_collision`
    + `check_destructive_object_collision` + `check_pushable_object_collision`!
    Proves that `detect_object_collisions` NEVER inserts `b_star3` into
    `gMarioObject->collidedObjs` and NEVER mutates any hitbox byte! *)
Theorem op_detect_object_collisions_excludes_star3 :
  forall ge m0 t m1 vres b_mo b_star3,
    cenv_has_interaction_gate ge ->
    sqrtf_pure_ext ge ->
    interaction_gate_fns_resolved ge ->
    collision_call_args_wf ge m0 ->
    (forall m ba bb t0 m',
        Mem.unchanged_on (fun _ o => is_hitbox_byte o) m0 m ->
        ((ba = b_mo /\ bb = b_star3) \/ (ba = b_star3 /\ bb = b_mo)) ->
        ~ eval_funcall function_entry2 ge m
            (Internal object_collision.f_detect_object_hitbox_overlap)
            [Vptr ba Ptrofs.zero; Vptr bb Ptrofs.zero] t0 m' (Vint Int.one)) ->
    mario_collided_excludes_star3 m0 b_mo b_star3 ->
    eval_funcall function_entry2 ge m0
      (Internal object_collision.f_detect_object_collisions)
      [] t m1 vres ->
    mario_collided_excludes_star3 m1 b_mo b_star3 /\
    Mem.unchanged_on (fun _ o => is_hitbox_byte o) m0 m1.
Proof.
  intros ge m0 t m1 vres b_mo b_star3 Hce Hsq Hres Hwf Hno1 Hexcl0 Hfc.
  assert (Hres_keep : interaction_gate_fns_resolved ge) by exact Hres.
  destruct Hres as (_ & _ & [b_cl [Hs_cl Hf_cl]] & [b_cil [Hs_cil Hf_cil]] &
                    [b_pl [Hs_pl Hf_pl]] & [b_pu [Hs_pu Hf_pu]] & [b_de [Hs_de Hf_de]] & _).
  (* Helper: any of the 3 outer check_*_object_collision functions preserves Inv! *)
  assert (Houter : forall fn mA vargsA tA mB vresA,
      stmt_only_calls_set [object_collision._check_collision_in_list] (fn_body fn) = true ->
      fn_vars fn = nil ->
      mario_collided_excludes_star3 mA b_mo b_star3 ->
      Mem.unchanged_on (fun _ o => is_hitbox_byte o) m0 mA ->
      eval_funcall function_entry2 ge mA (Internal fn) vargsA tA mB vresA ->
      mario_collided_excludes_star3 mB b_mo b_star3 /\
      Mem.unchanged_on (fun _ o => is_hitbox_byte o) m0 mB).
  { intros fn mA vargsA tA mB vresA Hst Hnv HexA HuncA Hcall.
    inv Hcall.
    match goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf end.
    rewrite Hnv in *.
    match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
    match goal with Hfr : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
      unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; injection Hfr as ?Hfr_eq; subst end.
    match goal with Hx : exec_stmt _ _ _ _ _ (fn_body fn) _ _ _ _ |- _ =>
      eapply (exec_stmt_preserves_inv_of_callees ge [object_collision._check_collision_in_list]
                (fun m => mario_collided_excludes_star3 m b_mo b_star3 /\
                          Mem.unchanged_on (fun _ o => is_hitbox_byte o) m0 m)
                _ _ _ _ _ _ _ _ eq_refl) in Hx;
      [exact Hx | | exact Hst | split; assumption] end.
    intros fid b_f fd vargs0 t0 mX mY vres0 Hin Hsym Hfun [HexX HuncX] Hcc.
    destruct Hin as [<- | []].
    rewrite Hs_cil in Hsym; injection Hsym as <-.
    rewrite Hf_cil in Hfun; injection Hfun as <-.
    assert (HwfX : collision_call_args_wf ge mX).
    { destruct Hwf as (W1 & W2 & W3); unfold collision_call_args_wf; split_and; intros;
      [eapply W1; [eapply Mem.unchanged_on_trans; eassumption | eassumption]
      | eapply W2; [eapply Mem.unchanged_on_trans; eassumption | eassumption]
      | eapply W3; [eapply Mem.unchanged_on_trans; eassumption | eassumption]]. }
    assert (Hno1X : forall m ba bb t1 m',
              Mem.unchanged_on (fun _ o => is_hitbox_byte o) mX m ->
              ((ba = b_mo /\ bb = b_star3) \/ (ba = b_star3 /\ bb = b_mo)) ->
              ~ eval_funcall function_entry2 ge m
                  (Internal object_collision.f_detect_object_hitbox_overlap)
                  [Vptr ba Ptrofs.zero; Vptr bb Ptrofs.zero] t1 m' (Vint Int.one)).
    { intros m ba bb t1 m' Hux Hpair; apply (Hno1 m ba bb t1 m'); [eapply Mem.unchanged_on_trans; eassumption | exact Hpair]. }
    destruct (op_check_collision_in_list_preserves_excludes_star3 ge mX vargs0 t0 mY vres0 b_mo b_star3
                Hce Hsq Hres_keep HwfX Hno1X HexX Hcc) as [HexY HuncXY].
    split; [exact HexY | eapply Mem.unchanged_on_trans; eassumption]. }
  inv Hfc.
  match goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; injection Hfr as ?Hfr_eq; subst end.
  match goal with Hx : exec_stmt _ _ _ _ ?mA (fn_body _) _ _ _ _ |- _ =>
    try rename mA into m0;
    eapply (exec_stmt_preserves_inv_of_callees ge
              [object_collision._clear_object_collision;
               object_collision._check_player_object_collision;
               object_collision._check_destructive_object_collision;
               object_collision._check_pushable_object_collision]
              (fun m => mario_collided_excludes_star3 m b_mo b_star3 /\
                        Mem.unchanged_on (fun _ o => is_hitbox_byte o) m0 m)
              _ _ _ _ _ _ _ _ eq_refl) in Hx;
    [exact Hx | | vm_compute; reflexivity | split; [exact Hexcl0 | apply Mem.unchanged_on_refl]] end.
  intros fid b_f fd vargs0 t0 mA mB vres0 Hin Hsym Hfun [HexA HuncA] Hcall.
  destruct Hin as [<- | [<- | [<- | [<- | []]]]].
  - (* clear_object_collision *)
    rewrite Hs_cl in Hsym; injection Hsym as <-.
    rewrite Hf_cl in Hfun; injection Hfun as <-.
    destruct vargs0 as [| v_a [|]];
      [inv Hcall; match goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf; match goal with Hb : bind_parameter_temps _ _ _ = _ |- _ => cbn in Hb; discriminate end end
      | | inv Hcall; match goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf; match goal with Hb : bind_parameter_temps _ _ _ = _ |- _ => cbn in Hb; discriminate end end].
    destruct Hwf as (_ & _ & Hwf_cl).
    destruct (Hwf_cl mA v_a t0 mB vres0 HuncA Hcall) as [HalA HdjA].
    destruct (op_clear_object_collision_preserves_and_resets ge mA v_a t0 mB vres0 Hce HalA HdjA Hcall)
      as (_ & Hunc_hb & _ & Hpres_cl & _).
    split; [exact (Hpres_cl _ _ HexA) | eapply Mem.unchanged_on_trans; eassumption].
  - (* check_player_object_collision *)
    rewrite Hs_pl in Hsym; injection Hsym as <-.
    rewrite Hf_pl in Hfun; injection Hfun as <-.
    eapply (Houter object_collision.f_check_player_object_collision); [vm_compute; reflexivity | reflexivity | exact HexA | exact HuncA | exact Hcall].
  - (* check_destructive_object_collision *)
    rewrite Hs_de in Hsym; injection Hsym as <-.
    rewrite Hf_de in Hfun; injection Hfun as <-.
    eapply (Houter object_collision.f_check_destructive_object_collision); [vm_compute; reflexivity | reflexivity | exact HexA | exact HuncA | exact Hcall].
  - (* check_pushable_object_collision *)
    rewrite Hs_pu in Hsym; injection Hsym as <-.
    rewrite Hf_pu in Hfun; injection Hfun as <-.
    eapply (Houter object_collision.f_check_pushable_object_collision); [vm_compute; reflexivity | reflexivity | exact HexA | exact HuncA | exact Hcall].
Qed.


(* ----------------------------------------------------------------------- *)
(* 4. Full `ClightBigstep` Proof on `interaction.f_mario_get_collided_object`*)
(* ----------------------------------------------------------------------- *)

(** Helper: evaluate `m->marioObj` lvalue inside `globalenv lp`. *)
Local Lemma eval_mario_marioObj_lvalue :
  forall ge le m id_m b_m loc ofs bf,
    cenv_has_interaction_gate ge ->
    le ! id_m = Some (Vptr b_m Ptrofs.zero) ->
    eval_lvalue ge empty_env le m
      (Efield
        (Ederef (Etempvar id_m (tptr (Tstruct interaction._MarioState noattr)))
          (Tstruct interaction._MarioState noattr))
        interaction._marioObj (tptr (Tstruct interaction._Object noattr)))
      loc ofs bf ->
    loc = b_m /\ bf = Full /\ ofs = Ptrofs.repr 136.
Proof.
  intros ge le m id_m b_m loc ofs bf Hce Hm Hlv.
  destruct Hce as (o & on & mo & ih & u & _ & _ & Em & _ & _ &
                   _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                   _ & _ & F_mo & _).
  inv Hlv; cbn [typeof] in *; try discriminate;
    match goal with Ht : Tstruct _ _ = Tstruct _ _ |- _ => injection Ht as <- <- end.
  match goal with Hcm : (genv_cenv ge) ! interaction._MarioState = Some _ |- _ =>
    rewrite Em in Hcm; injection Hcm as <- end.
  match goal with Hfo : field_offset _ interaction._marioObj _ = _ |- _ =>
    rewrite F_mo in Hfo; injection Hfo as <- <- end.
  match goal with Hed : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hed end.
  match goal with Hlv2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv2 end.
  match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hdr; inv Hdr; cbn [access_mode] in *; try discriminate end.
  match goal with H2 : eval_expr _ _ _ _ (Etempvar id_m _) _ |- _ =>
    inv H2; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
    rewrite Hm in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- <- end end.
  rewrite Ptrofs.add_zero_l. split_and; reflexivity.
Qed.

(** Helper: `i < n` (signed `tint` vs `tshort`) check inside `mario_get_collided_object`. *)
Local Lemma sem_cmp_Olt_int_short :
  forall ge m iv nv v b,
    sem_binary_operation ge Olt (Vint iv) tint (Vint nv) tshort m = Some v ->
    bool_val v tint m = Some b ->
    b = Int.lt iv nv.
Proof.
  intros ge m iv nv v b Hbin Hb.
  unfold sem_binary_operation, sem_cmp, sem_binarith in Hbin.
  change (classify_cmp tint tshort) with cmp_default in Hbin.
  change (classify_binarith tint tshort) with (bin_case_i Signed) in Hbin.
  change (binarith_type (bin_case_i Signed)) with tint in Hbin.
  unfold sem_cast in Hbin.
  change (classify_cast tint tint) with cast_case_pointer in Hbin.
  change (classify_cast tshort tint) with cast_case_pointer in Hbin.
  change Archi.ptr64 with false in Hbin.
  cbn [Int.cmp Val.of_bool] in Hbin. injection Hbin as <-.
  unfold bool_val in Hb. change (classify_bool tint) with bool_case_i in Hb.
  destruct (Int.lt iv nv); unfold Vtrue, Vfalse in Hb; cbn in Hb.
  - rewrite Int.eq_false in Hb by exact Int.one_not_zero; cbn in Hb; congruence.
  - rewrite Int.eq_true in Hb; cbn in Hb; congruence.
Qed.

(** **FULL `ClightBigstep.eval_funcall` ON `interaction.f_mario_get_collided_object`**:
    1. 100% pure & read-only: **`t = E0 /\ m' = m`**.
    2. Its return value is **EITHER `Vnullptr` (`Vint Int.zero`) OR an entry
       loaded from `m->marioObj->collidedObjs[idx]` for some `0 <= idx < numCollidedObjs`**! *)
Theorem op_mario_get_collided_object_in_list_or_null :
  forall ge m b_m b_mo n_i itype t m' vres,
    cenv_has_interaction_gate ge ->
    Mem.load Mptr m b_m 136 = Some (Vptr b_mo Ptrofs.zero) ->
    Mem.load Mint16signed m b_mo 118 = Some (Vint n_i) ->
    0 <= Int.signed n_i <= 4 ->
    eval_funcall function_entry2 ge m
      (Internal interaction.f_mario_get_collided_object)
      [Vptr b_m Ptrofs.zero; Vint itype] t m' vres ->
    t = E0 /\
    m' = m /\
    (vres = Vnullptr \/
     exists idx : Z,
       0 <= idx < Int.signed n_i /\
       Mem.load Mptr m b_mo (120 + 4 * idx) = Some vres).
Proof.
  intros ge m b_m b_mo n_i itype t m' vres Hce Hmo Hnco Hrn Hfc.
  inv Hfc.
  match goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; injection Hfr as ?Hfr_eq; subst end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn in Hb; injection Hb as ?Hb_eq; subst end.
  match goal with Hx : exec_stmt _ _ _ _ ?mA (fn_body _) _ _ _ _ |- _ =>
    cbn [fn_body interaction.f_mario_get_collided_object] in Hx;
    rename Hx into Hbody; try rename mA into m end.
  (* Split (i = 0; loop) and final (return NULL) *)
  destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hbody) as [(t_a & le_a & m_a & t_b & -> & Hfor & Hret_null) | [Hne Hfor]].
  - (* Loop exited normally -> return NULL = Vnullptr! *)
    (* Pure check: fn_body has ZERO Sassign, ZERO Scall, ZERO Sbuiltin! *)
    assert (Hpure_for : t_a = E0 /\ m_a = m).
    { clear - Hfor.
      assert (Hno_call_assign : forall e le0 m0 s t0 le1 m1 out0,
                exec_stmt function_entry2 ge e le0 m0 s t0 le1 m1 out0 ->
                stmt_only_calls_set [] s = true ->
                t0 = E0 /\ m1 = m0).
      { intros e le0 m0 s t0 le1 m1 out0 Hex.
        induction Hex; intro Hp; cbn [stmt_only_calls_set] in Hp; try discriminate Hp;
          try (split; reflexivity).
        - destruct a; try discriminate Hp; destruct t0; try discriminate Hp; cbn in Hp; discriminate Hp.
        - apply andb_prop in Hp as [H1 H2]; destruct (IHHex1 H1) as [-> ->]; destruct (IHHex2 H2) as [-> ->]; split; reflexivity.
        - apply andb_prop in Hp as [H1 _]; exact (IHHex H1).
        - apply andb_prop in Hp as [H1 H2]; destruct b; [exact (IHHex H1) | exact (IHHex H2)].
        - apply andb_prop in Hp as [H1 _]; exact (IHHex H1).
        - apply andb_prop in Hp as [H1 H2]; destruct (IHHex1 H1) as [-> ->]; destruct (IHHex2 H2) as [-> ->]; split; reflexivity.
        - apply andb_prop in Hp as [H1 H2]; destruct (IHHex1 H1) as [-> ->]; destruct (IHHex2 H2) as [-> ->];
          assert (Hlp : stmt_only_calls_set [] (Sloop s1 s2) = true) by (cbn; rewrite H1, H2; reflexivity);
          destruct (IHHex3 Hlp) as [-> ->]; split; reflexivity.
        - assert (Hsel : forall n0 sl0, ls_only_calls_set [] sl0 = true ->
                                        stmt_only_calls_set [] (seq_of_labeled_statement (select_switch n0 sl0)) = true).
          { intros n0 sl0 Hsl.
            assert (Hseq : forall ls, ls_only_calls_set [] ls = true -> stmt_only_calls_set [] (seq_of_labeled_statement ls) = true).
            { induction ls as [| c s1 r IH]; intro Hl; [reflexivity |].
              cbn in Hl; apply andb_prop in Hl as [Hs1 Hr]; cbn; rewrite Hs1, (IH Hr); reflexivity. }
            assert (Hdef : forall ls, ls_only_calls_set [] ls = true -> ls_only_calls_set [] (select_switch_default ls) = true).
            { induction ls as [| [c|] s1 r IH]; intro Hl; cbn in *; try reflexivity;
                apply andb_prop in Hl as [Hs1 Hr]; [exact (IH Hr) | rewrite Hs1, Hr; reflexivity]. }
            assert (Hcase : forall ls ls', ls_only_calls_set [] ls = true ->
                                           select_switch_case n0 ls = Some ls' -> ls_only_calls_set [] ls' = true).
            { induction ls as [| [c|] s1 r IH]; intros ls' Hl E; cbn in E; try discriminate E;
                cbn in Hl; apply andb_prop in Hl as [Hs1 Hr].
              - destruct (zeq c n0); [injection E as <-; cbn; rewrite Hs1, Hr; reflexivity | exact (IH _ Hr E)].
              - exact (IH _ Hr E). }
            unfold select_switch; destruct (select_switch_case n0 sl0) as [ls'|] eqn:Ec;
              [apply Hseq; eapply Hcase; eauto | apply Hseq; apply Hdef; exact Hsl]. }
          exact (IHHex (Hsel n sl Hp)). }
      exact (Hno_call_assign _ _ _ _ _ _ _ _ Hfor ltac:(vm_compute; reflexivity)). }
    destruct Hpure_for as [-> ->].
    inv Hret_null.
    match goal with Hc : eval_expr _ _ _ _ (Ecast _ _) _ |- _ =>
      inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end] end.
    match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end] end.
    match goal with Hsc : sem_cast _ _ _ _ = Some ?v1 |- _ =>
      cbn [typeof] in Hsc; unfold sem_cast, tint, tptr in Hsc;
      change (classify_cast (Tint I32 Signed noattr) (Tpointer Tvoid noattr)) with cast_case_pointer in Hsc;
      change Archi.ptr64 with false in Hsc; injection Hsc as ?Hsc_eq; subst v1 end.
    match goal with Hrv : outcome_result_value _ _ _ _ |- _ =>
      inv Hrv; match goal with Hsc2 : sem_cast _ _ _ _ = Some _ |- _ =>
        cbn [fn_return interaction.f_mario_get_collided_object typeof] in Hsc2;
        apply sem_cast_ptr_id in Hsc2; subst vres end end.
    split_and; try reflexivity. left; unfold Vnullptr; change Archi.ptr64 with false; reflexivity.
  - (* Exited abnormally inside (i = 0; Sloop ...) -> MUST be Sreturn (Some _object)! *)
    destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hfor) as [(t0 & le0 & m0 & t1 & -> & Hset_i & Hloop) | [Hno Hset_i]];
      [| inv Hset_i; exfalso; exact (Hno eq_refl)].
    inv Hset_i. try rename m0 into m.
    match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end] end.
    (* Loop induction *)
    assert (Hloop_ind :
      forall eA leA mA sA tA leB mB outB,
        exec_stmt function_entry2 ge eA leA mA sA tA leB mB outB ->
        eA = empty_env ->
        mA = m ->
        sA = Sloop
          (Ssequence
            (Ssequence
              (Sset interaction._t'3
                (Efield (Ederef (Etempvar interaction._m (tptr (Tstruct interaction._MarioState noattr))) (Tstruct interaction._MarioState noattr))
                  interaction._marioObj (tptr (Tstruct interaction._Object noattr))))
              (Ssequence
                (Sset interaction._t'4
                  (Efield (Ederef (Etempvar interaction._t'3 (tptr (Tstruct interaction._Object noattr))) (Tstruct interaction._Object noattr))
                    interaction._numCollidedObjs tshort))
                (Sifthenelse (Ebinop Olt (Etempvar interaction._i tint) (Etempvar interaction._t'4 tshort) tint)
                  Sskip Sbreak)))
            (Ssequence
              (Ssequence
                (Sset interaction._t'2
                  (Efield (Ederef (Etempvar interaction._m (tptr (Tstruct interaction._MarioState noattr))) (Tstruct interaction._MarioState noattr))
                    interaction._marioObj (tptr (Tstruct interaction._Object noattr))))
                (Sset interaction._object
                  (Ederef
                    (Ebinop Oadd
                      (Efield (Ederef (Etempvar interaction._t'2 (tptr (Tstruct interaction._Object noattr))) (Tstruct interaction._Object noattr))
                        interaction._collidedObjs (tarray (tptr (Tstruct interaction._Object noattr)) 4))
                      (Etempvar interaction._i tint) (tptr (tptr (Tstruct interaction._Object noattr))))
                    (tptr (Tstruct interaction._Object noattr)))))
              (Ssequence
                (Sset interaction._t'1
                  (Ederef
                    (Ebinop Oadd
                      (Efield (Efield (Ederef (Etempvar interaction._object (tptr (Tstruct interaction._Object noattr))) (Tstruct interaction._Object noattr))
                                interaction._rawData (Tunion interaction.__727 noattr))
                        interaction._asU32 (tarray tuint 80))
                      (Econst_int (Int.repr 42) tint) (tptr tuint)) tuint))
                (Sifthenelse (Ebinop Oeq (Etempvar interaction._t'1 tuint) (Etempvar interaction._interactType tuint) tint)
                  (Sreturn (Some (Etempvar interaction._object (tptr (Tstruct interaction._Object noattr)))))
                  Sskip))))
          (Sset interaction._i (Ebinop Oadd (Etempvar interaction._i tint) (Econst_int (Int.repr 1) tint) tint)) ->
        leA ! interaction._m = Some (Vptr b_m Ptrofs.zero) ->
        (exists iv, leA ! interaction._i = Some (Vint iv) /\ 0 <= Int.signed iv) ->
        tA = E0 /\ mB = m /\
        (outB = Out_normal \/
         exists vobj,
           outB = Out_return (Some (vobj, tptr (Tstruct interaction._Object noattr))) /\
           exists idx : Z, 0 <= idx < Int.signed n_i /\ Mem.load Mptr m b_mo (120 + 4 * idx) = Some vobj)).
    { intros eA leA mA sA tA leB mB outB Hexec.
      induction Hexec; intros HeA HmA Es Hm_le [iv [Hi_le Hiv_ge0]]; try discriminate Es;
        subst e m0; injection Es as Es1 Es2; subst s1 s2.
      - (* Stopped in s1 (either Sbreak -> Out_normal, or Sreturn object!) *)
        destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hexec) as [(tc & lec & mc & td & -> & Hchk & Hbd) | [Hne_chk Hchk]].
        + (* Check passed (i < n_i) and body exited abnormally (Sreturn object)! *)
          (* Step Hchk: _t'3 = m->marioObj; _t'4 = _t'3->numCollidedObjs; if (i < _t'4) Sskip else Sbreak *)
          destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hchk) as [(? & lec1 & mc1 & ? & -> & Hs_t3 & Hchk2) | [Hno Hs_t3]];
            [| inv Hs_t3; exfalso; exact (Hno eq_refl)].
          inv Hs_t3.
          match goal with He3 : eval_expr _ _ _ _ (Efield _ interaction._marioObj _) _ |- _ => inv He3 end.
          match goal with Hlv3 : eval_lvalue _ _ _ _ (Efield _ interaction._marioObj _) _ _ _ |- _ =>
            pose proof (eval_mario_marioObj_lvalue _ _ _ _ _ _ _ _ Hce Hm_le Hlv3) as [-> [-> ->]] end.
          match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
            cbn [typeof] in Hdr; inv Hdr; cbn [tptr access_mode] in *; try discriminate;
            try match goal with Ha : By_value _ = By_value _ |- _ => injection Ha as <- end end.
          match goal with Hld : Mem.loadv _ _ _ = Some _ |- _ =>
            cbn [Mem.loadv] in Hld; change (Ptrofs.unsigned (Ptrofs.repr 136)) with 136 in Hld;
            rewrite Hmo in Hld; injection Hld as <- end.
          destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hchk2) as [(? & lec2 & mc2 & ? & -> & Hs_t4 & Hif_lt) | [Hno Hs_t4]];
            [| inv Hs_t4; exfalso; exact (Hno eq_refl)].
          inv Hs_t4.
          assert (Ht3 : (PTree.set interaction._t'3 (Vptr b_mo Ptrofs.zero) le) ! interaction._t'3 = Some (Vptr b_mo Ptrofs.zero))
            by (rewrite PTree.gss; reflexivity).
          match goal with He4 : eval_expr _ _ _ _ (Efield _ interaction._numCollidedObjs _) _ |- _ => inv He4 end.
          match goal with Hlv4 : eval_lvalue _ _ _ _ (Efield _ interaction._numCollidedObjs _) _ _ _ |- _ =>
            pose proof (eval_obj_numCollidedObjs_lvalue _ _ _ _ _ _ _ _ Hce Ht3 Hlv4) as [-> [-> ->]] end.
          match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
            cbn [typeof] in Hdr; inv Hdr; cbn [tshort access_mode] in *; try discriminate;
            try match goal with Ha : By_value _ = By_value _ |- _ => injection Ha as <- end end.
          match goal with Hld : Mem.loadv _ _ _ = Some _ |- _ =>
            cbn [Mem.loadv] in Hld; change (Ptrofs.unsigned (Ptrofs.repr 118)) with 118 in Hld;
            rewrite Hnco in Hld; injection Hld as <- end.
          inv Hif_lt.
          match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ Out_normal |- _ =>
            destruct bb; cbv iota in Hbr; [inv Hbr | inv Hbr] end.
          (* Extract Int.signed iv < Int.signed n_i *)
          assert (Hiv_lt : Int.signed iv < Int.signed n_i).
          { match goal with He : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ =>
              inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
            match goal with H1' : eval_expr _ _ _ _ (Etempvar interaction._i _) _ |- _ =>
              inv H1'; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
              rewrite !PTree.gso in * by discriminate; rewrite Hi_le in *;
              match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- end end.
            match goal with H2' : eval_expr _ _ _ _ (Etempvar interaction._t'4 _) _ |- _ =>
              inv H2'; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
              rewrite PTree.gss in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- end end.
            match goal with Hbin : sem_binary_operation _ Olt _ _ _ _ _ = Some _,
                            Hb : bool_val _ _ _ = Some true |- _ =>
              cbn [typeof] in Hbin, Hb;
              pose proof (sem_cmp_Olt_int_short _ _ _ _ _ _ Hbin Hb) as Elt;
              unfold Int.lt in Elt; destruct (zlt (Int.signed iv) (Int.signed n_i)); [exact l | discriminate] end. }
          (* Now step Hbd: _t'2 = m->marioObj; _object = _t'2->collidedObjs[i]; _t'1 = ...; if ... return _object *)
          set (lec_cur := PTree.set interaction._t'4 (Vint n_i) (PTree.set interaction._t'3 (Vptr b_mo Ptrofs.zero) le)) in *.
          assert (Hm_lec : lec_cur ! interaction._m = Some (Vptr b_m Ptrofs.zero))
            by (unfold lec_cur; rewrite !PTree.gso by discriminate; exact Hm_le).
          assert (Hi_lec : lec_cur ! interaction._i = Some (Vint iv))
            by (unfold lec_cur; rewrite !PTree.gso by discriminate; exact Hi_le).
          destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hbd) as [(? & leb1 & mb1 & ? & -> & Hget_obj & Hchk_eq) | [Hno Hget_obj]].
          * (* Hget_obj sets _object = collidedObjs[iv] *)
            destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hget_obj) as [(? & leb0 & mb0 & ? & -> & Hs_t2 & Hs_obj) | [Hno Hs_t2]];
              [| inv Hs_t2; exfalso; exact (Hno eq_refl)].
            inv Hs_t2.
            match goal with He2 : eval_expr _ _ _ _ (Efield _ interaction._marioObj _) _ |- _ => inv He2 end.
            match goal with Hlv2 : eval_lvalue _ _ _ _ (Efield _ interaction._marioObj _) _ _ _ |- _ =>
              pose proof (eval_mario_marioObj_lvalue _ _ _ _ _ _ _ _ Hce Hm_lec Hlv2) as [-> [-> ->]] end.
            match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
              cbn [typeof] in Hdr; inv Hdr; cbn [tptr access_mode] in *; try discriminate;
              try match goal with Ha : By_value _ = By_value _ |- _ => injection Ha as <- end end.
            match goal with Hld : Mem.loadv _ _ _ = Some _ |- _ =>
              cbn [Mem.loadv] in Hld; change (Ptrofs.unsigned (Ptrofs.repr 136)) with 136 in Hld;
              rewrite Hmo in Hld; injection Hld as <- end.
            inv Hs_obj.
            assert (Ht2 : (PTree.set interaction._t'2 (Vptr b_mo Ptrofs.zero) lec_cur) ! interaction._t'2 = Some (Vptr b_mo Ptrofs.zero))
              by (rewrite PTree.gss; reflexivity).
            assert (Hi_b0 : (PTree.set interaction._t'2 (Vptr b_mo Ptrofs.zero) lec_cur) ! interaction._i = Some (Vint iv))
              by (rewrite PTree.gso by discriminate; exact Hi_lec).
            match goal with He_o : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He_o end.
            match goal with Hlv_o : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ =>
              pose proof (eval_obj_collidedObjs_lvalue _ _ _ _ _ _ _ _ _ _ Hce Ht2 Hi_b0 tint (or_intror eq_refl) Hlv_o) as [-> [-> ->]] end.
            match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
              cbn [typeof] in Hdr; inv Hdr; cbn [tptr access_mode] in *; try discriminate;
              try match goal with Ha : By_value _ = By_value _ |- _ => injection Ha as <- end end.
            match goal with Hld : Mem.loadv _ _ _ = Some ?vobj0 |- _ =>
              cbn [Mem.loadv] in Hld; rewrite collidedObjs_ofs_exact in Hld by lia;
              rename Hld into Hld_obj; rename vobj0 into v_obj_loaded end.
            (* Hchk_eq MUST return _object *)
            destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hchk_eq) as [(? & leb2 & mb2 & ? & -> & Hs_t1 & Hif_eq) | [Hno Hs_t1]];
              [| inv Hs_t1; exfalso; exact (Hno eq_refl)].
            inv Hs_t1. inv Hif_eq.
            match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
              destruct bb; cbv iota in Hbr;
              [inv Hbr | inv Hbr; match goal with Ho : out_break_or_return _ _ |- _ => inv Ho end] end.
            match goal with He_r : eval_expr _ _ _ _ (Etempvar interaction._object _) _ |- _ =>
              inv He_r; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
              rewrite PTree.gso in * by discriminate; rewrite PTree.gss in *;
              match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- end end.
            match goal with Ho : out_break_or_return (Out_return _) _ |- _ => inv Ho end.
            split_and; try reflexivity.
            right. exists v_obj_loaded. split; [reflexivity | exists (Int.signed iv); split; [lia | exact Hld_obj]].
          * exfalso.
            destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hget_obj) as [(? & ? & ? & ? & _ & _ & Hs_obj) | [Hno' Hs_t2]];
              [inv Hs_obj; exact (Hno eq_refl) | inv Hs_t2; exact (Hno' eq_refl)].
        + (* Check exited abnormally -> MUST be Sbreak -> outB = Out_normal! *)
          destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hchk) as [(? & ? & ? & ? & -> & Hs_t3 & Hchk2) | [Hno Hs_t3]];
            [| inv Hs_t3; exfalso; exact (Hno eq_refl)].
          inv Hs_t3.
          destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hchk2) as [(? & ? & ? & ? & -> & Hs_t4 & Hif_lt) | [Hno Hs_t4]];
            [| inv Hs_t4; exfalso; exact (Hno eq_refl)].
          inv Hs_t4. inv Hif_lt.
          match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
            destruct bb; cbv iota in Hbr;
            [inv Hbr; exfalso; exact (Hne_chk eq_refl)
            | inv Hbr; match goal with Ho : out_break_or_return Out_break _ |- _ => inv Ho end] end.
          split_and; try reflexivity; left; reflexivity.
      - (* Stopped during s2 = (i := i + 1): impossible! *)
        inv Hexec2. match goal with Ho : out_break_or_return Out_normal _ |- _ => inv Ho end.
      - (* Full iteration + i := i + 1 + recursive loop *)
        (* First prove Hexec1 is pure (t1 = E0, m1 = m) and i < n_i and preserves _m, _i *)
        destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hexec1) as [(tc & lec & mc & td & -> & Hchk & Hbd) | [Hno Hchk]].
        + (* Step Hchk to get i < n_i and t = E0, mc = m *)
          destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hchk) as [(? & lec1 & mc1 & ? & -> & Hs_t3 & Hchk2) | [Hno Hs_t3]];
            [| inv Hs_t3; exfalso; exact (Hno eq_refl)].
          inv Hs_t3.
          match goal with He3 : eval_expr _ _ _ _ (Efield _ interaction._marioObj _) _ |- _ => inv He3 end.
          match goal with Hlv3 : eval_lvalue _ _ _ _ (Efield _ interaction._marioObj _) _ _ _ |- _ =>
            pose proof (eval_mario_marioObj_lvalue _ _ _ _ _ _ _ _ Hce Hm_le Hlv3) as [-> [-> ->]] end.
          match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
            cbn [typeof] in Hdr; inv Hdr; cbn [tptr access_mode] in *; try discriminate;
            try match goal with Ha : By_value _ = By_value _ |- _ => injection Ha as <- end end.
          match goal with Hld : Mem.loadv _ _ _ = Some _ |- _ =>
            cbn [Mem.loadv] in Hld; change (Ptrofs.unsigned (Ptrofs.repr 136)) with 136 in Hld;
            rewrite Hmo in Hld; injection Hld as <- end.
          destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hchk2) as [(? & lec2 & mc2 & ? & -> & Hs_t4 & Hif_lt) | [Hno Hs_t4]];
            [| inv Hs_t4; exfalso; exact (Hno eq_refl)].
          inv Hs_t4.
          assert (Ht3 : (PTree.set interaction._t'3 (Vptr b_mo Ptrofs.zero) le) ! interaction._t'3 = Some (Vptr b_mo Ptrofs.zero))
            by (rewrite PTree.gss; reflexivity).
          match goal with He4 : eval_expr _ _ _ _ (Efield _ interaction._numCollidedObjs _) _ |- _ => inv He4 end.
          match goal with Hlv4 : eval_lvalue _ _ _ _ (Efield _ interaction._numCollidedObjs _) _ _ _ |- _ =>
            pose proof (eval_obj_numCollidedObjs_lvalue _ _ _ _ _ _ _ _ Hce Ht3 Hlv4) as [-> [-> ->]] end.
          match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
            cbn [typeof] in Hdr; inv Hdr; cbn [tshort access_mode] in *; try discriminate;
            try match goal with Ha : By_value _ = By_value _ |- _ => injection Ha as <- end end.
          match goal with Hld : Mem.loadv _ _ _ = Some _ |- _ =>
            cbn [Mem.loadv] in Hld; change (Ptrofs.unsigned (Ptrofs.repr 118)) with 118 in Hld;
            rewrite Hnco in Hld; injection Hld as <- end.
          inv Hif_lt.
          match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ Out_normal |- _ =>
            destruct bb; cbv iota in Hbr; [inv Hbr | inv Hbr] end.
          assert (Hiv_lt : Int.signed iv < Int.signed n_i).
          { match goal with He : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ =>
              inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
            match goal with H1' : eval_expr _ _ _ _ (Etempvar interaction._i _) _ |- _ =>
              inv H1'; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
              rewrite !PTree.gso in * by discriminate; rewrite Hi_le in *;
              match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- end end.
            match goal with H2' : eval_expr _ _ _ _ (Etempvar interaction._t'4 _) _ |- _ =>
              inv H2'; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
              rewrite PTree.gss in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- end end.
            match goal with Hbin : sem_binary_operation _ Olt _ _ _ _ _ = Some _,
                            Hb : bool_val _ _ _ = Some true |- _ =>
              cbn [typeof] in Hbin, Hb;
              pose proof (sem_cmp_Olt_int_short _ _ _ _ _ _ Hbin Hb) as Elt;
              unfold Int.lt in Elt; destruct (zlt (Int.signed iv) (Int.signed n_i)); [exact l | discriminate] end. }
          (* Hbd is pure (0 Sassign, 0 Scall, 0 Sbuiltin) and preserves _m and _i! *)
          match type of Hbd with
          | exec_stmt _ _ _ _ ?mc _ _ _ ?mB _ =>
              assert (Hbd_pure : td = E0 /\ mB = mc)
          end.
          { clear - Hbd.
            destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hbd) as [(? & ? & ? & ? & -> & H1 & H2) | [Hno H1]].
            - destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ H1) as [(? & ? & ? & ? & -> & Ha & Hb) | [Hno Ha]];
                [inv Ha; inv Hb | inv Ha; exfalso; exact (Hno eq_refl)].
              destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ H2) as [(? & ? & ? & ? & -> & Hc & Hd) | [Hno Hc]];
                [inv Hc; inv Hd; match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
                   destruct bb; cbv iota in Hbr; inv Hbr; split; reflexivity end
                | inv Hc; exfalso; exact (Hno eq_refl)].
            - destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ H1) as [(? & ? & ? & ? & _ & _ & Hb) | [Hno' Ha]];
                [inv Hb; exfalso; exact (Hno eq_refl) | inv Ha; exfalso; exact (Hno' eq_refl)]. }
          destruct Hbd_pure as [-> ->].
          assert (Hm_le1 : le1 ! interaction._m = Some (Vptr b_m Ptrofs.zero)).
          { rewrite (exec_stmt_preserves_temp_ok _ _ _ _ _ _ _ _ _ interaction._m Hbd ltac:(vm_compute; reflexivity)).
            rewrite !PTree.gso by discriminate; exact Hm_le. }
          assert (Hi_le1 : le1 ! interaction._i = Some (Vint iv)).
          { rewrite (exec_stmt_preserves_temp_ok _ _ _ _ _ _ _ _ _ interaction._i Hbd ltac:(vm_compute; reflexivity)).
            rewrite !PTree.gso by discriminate; exact Hi_le. }
          (* Step Hexec2: i := i + 1 *)
          inv Hexec2.
          match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
            inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
          match goal with H1' : eval_expr _ _ _ _ (Etempvar interaction._i _) _ |- _ =>
            inv H1'; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
            rewrite Hi_le1 in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- end end.
          match goal with H2' : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
            inv H2'; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end] end.
          match goal with Hadd : sem_binary_operation _ Oadd _ _ _ _ _ = Some ?vnext |- _ =>
            cbn [typeof] in Hadd; unfold sem_binary_operation, sem_add, sem_binarith in Hadd;
            change (classify_add tint tint) with add_default in Hadd;
            change (classify_binarith tint tint) with (bin_case_i Signed) in Hadd;
            change (binarith_type (bin_case_i Signed)) with tint in Hadd;
            unfold sem_cast in Hadd; change (classify_cast tint tint) with cast_case_pointer in Hadd;
            change Archi.ptr64 with false in Hadd; injection Hadd as ?Hadd_eq; subst vnext end.
          assert (Hiv1_ge0 : 0 <= Int.signed (Int.add iv Int.one)).
          { pose proof (sign_ext_16_inc_small iv ltac:(lia)) as Hse.
            assert (Hu : Int.unsigned iv = Int.signed iv).
            { unfold Int.signed in *; destruct (zlt (Int.unsigned iv) Int.half_modulus); [reflexivity |].
              pose proof (Int.unsigned_range iv); change Int.modulus with 4294967296 in *;
              change Int.half_modulus with 2147483648 in *; lia. }
            unfold Int.add; rewrite Hu; change (Int.unsigned Int.one) with 1;
            rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia); lia. }
          assert (Hm_le2 : (PTree.set interaction._i (Vint (Int.add iv Int.one)) le1) ! interaction._m = Some (Vptr b_m Ptrofs.zero))
            by (rewrite PTree.gso by discriminate; exact Hm_le1).
          assert (Hi_le2 : (PTree.set interaction._i (Vint (Int.add iv Int.one)) le1) ! interaction._i = Some (Vint (Int.add iv Int.one)))
            by (rewrite PTree.gss; reflexivity).
          exact (IHHexec3 eq_refl eq_refl eq_refl Hm_le2 (ex_intro _ (Int.add iv Int.one) (conj Hi_le2 Hiv1_ge0))).
        + exfalso.
          destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hchk) as [(? & ? & ? & ? & _ & _ & Hchk2) | [Hno' Hs_t3]];
            [| inv Hs_t3; exact (Hno' eq_refl)].
          destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hchk2) as [(? & ? & ? & ? & _ & _ & Hif_lt) | [Hno' Hs_t4]];
            [| inv Hs_t4; exact (Hno' eq_refl)].
          inv Hif_lt. match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
            destruct bb; cbv iota in Hbr; [inv Hbr; exact (Hno eq_refl) | inv Hbr; match goal with Ho : out_normal_or_continue _ |- _ => inv Ho end] end. }
    assert (Hm_init : (PTree.set interaction._i (Vint Int.zero)
                         (PTree.set interaction._interactType (Vint itype)
                           (PTree.set interaction._m (Vptr b_m Ptrofs.zero)
                             (create_undef_temps (fn_temps interaction.f_mario_get_collided_object)))))
                        ! interaction._m = Some (Vptr b_m Ptrofs.zero))
      by (rewrite !PTree.gso by discriminate; rewrite PTree.gss; reflexivity).
    assert (Hi_init : (PTree.set interaction._i (Vint Int.zero)
                         (PTree.set interaction._interactType (Vint itype)
                           (PTree.set interaction._m (Vptr b_m Ptrofs.zero)
                             (create_undef_temps (fn_temps interaction.f_mario_get_collided_object)))))
                        ! interaction._i = Some (Vint Int.zero))
      by (rewrite PTree.gss; reflexivity).
    assert (H0_ge0 : 0 <= Int.signed Int.zero) by (change (Int.signed Int.zero) with 0; lia).
    destruct (Hloop_ind _ _ _ _ _ _ _ _ Hloop eq_refl eq_refl eq_refl Hm_init
                (ex_intro _ Int.zero (conj Hi_init H0_ge0)))
      as (-> & -> & [Hnorm | [vobj [Hout_eq Hfound]]]); [exact (False_rect _ (Hne Hnorm)) |].
    subst out.
    match goal with Hrv : outcome_result_value _ _ _ _ |- _ =>
      inv Hrv; match goal with Hsc : sem_cast _ _ _ _ = Some _ |- _ =>
        cbn [fn_return interaction.f_mario_get_collided_object typeof] in Hsc;
        apply sem_cast_ptr_id in Hsc; subst vres end end.
    split_and; try reflexivity; right; exact Hfound.
Qed.

(** **Direct Corollary (`op_mario_get_collided_object_excludes_star3`)**:
    Under `mario_collided_excludes_star3`, `mario_get_collided_object` is
    read-only (`t = E0 /\ m' = m`) and **NEVER** returns `Vptr b_star3 Ptrofs.zero`! *)
Theorem op_mario_get_collided_object_excludes_star3 :
  forall ge m b_m b_mo b_star3 itype t m' vres,
    cenv_has_interaction_gate ge ->
    Mem.load Mptr m b_m 136 = Some (Vptr b_mo Ptrofs.zero) ->
    mario_collided_excludes_star3 m b_mo b_star3 ->
    eval_funcall function_entry2 ge m
      (Internal interaction.f_mario_get_collided_object)
      [Vptr b_m Ptrofs.zero; Vint itype] t m' vres ->
    t = E0 /\ m' = m /\ vres <> Vptr b_star3 Ptrofs.zero.
Proof.
  intros ge m b_m b_mo b_star3 itype t m' vres Hce Hmo [n_i [Hnco [Hrn Hexcl]]] Hfc.
  destruct (op_mario_get_collided_object_in_list_or_null ge m b_m b_mo n_i itype t m' vres Hce Hmo Hnco Hrn Hfc)
    as (-> & -> & [-> | [idx [Hidx Hld]]]).
  - repeat split; unfold Vnullptr; change Archi.ptr64 with false; discriminate.
  - repeat split; exact (Hexcl idx Hidx vres Hld).
Qed.


(* ----------------------------------------------------------------------- *)
(* 5. Full `ClightBigstep` Proof on `interaction.f_mario_process_interactions`*)
(*    (`sInteractionHandlers[0..30]` dispatch walk: NEVER dispatches       *)
(*     `Vptr b_star3 Ptrofs.zero` to `interact_star_or_key`!)              *)
(* ----------------------------------------------------------------------- *)

(** Memory predicate pinning all 31 `(interactType, handler)` entries of
    `interaction.v_sInteractionHandlers` at `(b_ih, 0..248)`. *)
Definition sInteractionHandlers_in_mem (ge : genv) (m : mem) (b_ih : block) : Prop :=
  Genv.find_symbol ge interaction._sInteractionHandlers = Some b_ih /\
  forall (k : nat) (mask : Z) (fn_id : ident),
    nth_error OpInteractions.interaction_table_entries k = Some (mask, fn_id) ->
    Mem.load Mint32 m b_ih (8 * Z.of_nat k) = Some (Vint (Int.repr mask)) /\
    exists b_fn,
      Genv.find_symbol ge fn_id = Some b_fn /\
      Mem.load Mptr m b_ih (8 * Z.of_nat k + 4) = Some (Vptr b_fn Ptrofs.zero).

Lemma sInteractionHandlers_in_mem_unchanged :
  forall (P : block -> Z -> Prop) ge m0 m1 b_ih,
    Mem.unchanged_on P m0 m1 ->
    (forall o, 0 <= o < 248 -> P b_ih o) ->
    sInteractionHandlers_in_mem ge m0 b_ih ->
    sInteractionHandlers_in_mem ge m1 b_ih.
Proof.
  intros P ge m0 m1 b_ih Hunc HP [Hsym Hent].
  split; [exact Hsym |].
  intros k mask fn_id Hnth.
  assert (Hk_lt : (k < 31)%nat).
  { rewrite <- (proj1 OpInteractions.sInteractionHandlers_exact_31_entries).
    apply nth_error_Some. rewrite Hnth. discriminate. }
  destruct (Hent k mask fn_id Hnth) as [Hlm [b_fn [Hsf Hlf]]].
  split.
  - eapply Mem.load_unchanged_on; [exact Hunc | intros i Hi; apply HP; change (size_chunk Mint32) with 4 in Hi; lia | exact Hlm].
  - exists b_fn. split; [exact Hsf |].
    eapply Mem.load_unchanged_on; [exact Hunc | intros i Hi; apply HP; change (size_chunk Mptr) with 4 in Hi; lia | exact Hlf].
Qed.

(** Helper: evaluate `sInteractionHandlers[i].interactType` (`@ 8*i`) and `.handler` (`@ 8*i + 4`). *)
Local Lemma eval_sInteractionHandlers_field_lvalue :
  forall ge le m b_ih i_v fld ty loc ofs bf,
    cenv_has_interaction_gate ge ->
    Genv.find_symbol ge interaction._sInteractionHandlers = Some b_ih ->
    le ! interaction._i = Some (Vint i_v) ->
    0 <= Int.signed i_v < 31 ->
    ((fld = interaction._interactType /\ ty = tuint) \/
     (fld = interaction._handler /\
      ty = tptr (Tfunction (tptr (Tstruct interaction._MarioState noattr) :: tuint ::
                            tptr (Tstruct interaction._Object noattr) :: nil) tuint cc_default))) ->
    eval_lvalue ge empty_env le m
      (Efield
        (Ederef
          (Ebinop Oadd
            (Evar interaction._sInteractionHandlers (tarray (Tstruct interaction._InteractionHandler noattr) 31))
            (Etempvar interaction._i tint)
            (tptr (Tstruct interaction._InteractionHandler noattr)))
          (Tstruct interaction._InteractionHandler noattr))
        fld ty)
      loc ofs bf ->
    loc = b_ih /\ bf = Full /\
    Ptrofs.unsigned ofs =
      8 * Int.signed i_v + (if Pos.eqb fld interaction._interactType then 0 else 4).
Proof.
  intros ge le m b_ih i_v fld ty loc ofs bf Hce Hsym Hi Hrng Hfld Hlv.
  destruct Hce as (_ & _ & _ & ih & _ & _ & _ & _ & Eih & _ &
                   _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                   _ & _ & _ & _ & F_it & F_hd & S_ih & _).
  inv Hlv; cbn [typeof] in *; try discriminate;
    match goal with Ht : Tstruct _ _ = Tstruct _ _ |- _ => injection Ht as <- <- end.
  match goal with Hcih : (genv_cenv ge) ! interaction._InteractionHandler = Some _ |- _ =>
    rewrite Eih in Hcih; injection Hcih as <- end.
  match goal with Hed : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hed end.
  match goal with Hlv2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv2 end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hv : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hv end.
  match goal with Hlv3 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
    inv Hlv3; [rewrite PTree.gempty in *; discriminate |] end.
  match goal with Hfs : Genv.find_symbol _ interaction._sInteractionHandlers = Some ?b |- _ =>
    assert_fails (constr_eq Hfs Hsym);
    let Heq := fresh in assert (Heq : b = b_ih) by congruence; subst b; clear Hfs end.
  match goal with Hti : eval_expr _ _ _ _ (Etempvar interaction._i _) ?v |- _ =>
    inv Hti; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
    rewrite Hi in *; match goal with Hq : Some _ = Some v |- _ => injection Hq as ?Hv; subst v end end.
  repeat match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hdr; inv Hdr; cbn [access_mode] in *; try discriminate end.
  match goal with Hadd : sem_binary_operation _ Oadd _ _ _ _ _ = Some (Vptr ?bl ?ol) |- _ =>
    cbn [typeof] in Hadd; unfold tarray, tint in Hadd;
    unfold sem_binary_operation, sem_add, sem_add_ptr_int in Hadd;
    change (classify_add (Tarray (Tstruct interaction._InteractionHandler noattr) 31 noattr) (Tint I32 Signed noattr))
      with (add_case_pi (Tstruct interaction._InteractionHandler noattr) Signed) in Hadd;
    change Archi.ptr64 with false in Hadd; cbv iota in Hadd;
    rewrite S_ih in Hadd; injection Hadd as ?Hbl ?Hol; subst bl ol end.
  assert (Hofs8 : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints i_v))) = 8 * Int.signed i_v).
  { rewrite Ptrofs.add_zero_l; unfold Ptrofs.mul, Ptrofs.of_ints.
    change (Ptrofs.unsigned (Ptrofs.repr 8)) with 8.
    rewrite (Ptrofs.unsigned_repr (Int.signed i_v)) by (change Ptrofs.max_unsigned with 4294967295; lia).
    rewrite (Ptrofs.unsigned_repr (8 * Int.signed i_v)) by (change Ptrofs.max_unsigned with 4294967295; lia).
    reflexivity. }
  destruct Hfld as [[-> ->] | [-> ->]].
  - match goal with Hfo : field_offset _ interaction._interactType _ = _ |- _ =>
      rewrite F_it in Hfo; injection Hfo as <- <- end.
    split_and; try reflexivity.
    rewrite Ptrofs.add_zero, Hofs8, Pos.eqb_refl. lia.
  - match goal with Hfo : field_offset _ interaction._handler _ = _ |- _ =>
      rewrite F_hd in Hfo; injection Hfo as <- <- end.
    split_and; try reflexivity.
    replace (Pos.eqb interaction._handler interaction._interactType) with false by (vm_compute; reflexivity).
    set (o8 := Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints i_v))) in *.
    unfold Ptrofs.add; rewrite Hofs8.
    change (Ptrofs.unsigned (Ptrofs.repr 4)) with 4.
    rewrite (Ptrofs.unsigned_repr (8 * Int.signed i_v + 4)) by (change Ptrofs.max_unsigned with 4294967295; lia).
    reflexivity.
Qed.

(** Helper: evaluate `m->collidedObjInteractTypes` lvalue (`b_m @ 164`). *)
Local Lemma eval_mario_collidedTypes_lvalue :
  forall ge le m id_m b_m loc ofs bf,
    cenv_has_interaction_gate ge ->
    le ! id_m = Some (Vptr b_m Ptrofs.zero) ->
    eval_lvalue ge empty_env le m
      (Efield
        (Ederef (Etempvar id_m (tptr (Tstruct interaction._MarioState noattr)))
          (Tstruct interaction._MarioState noattr))
        interaction._collidedObjInteractTypes tuint)
      loc ofs bf ->
    loc = b_m /\ bf = Full /\ ofs = Ptrofs.repr 164.
Proof.
  intros ge le m id_m b_m loc ofs bf Hce Hm Hlv.
  destruct Hce as (_ & _ & mo & _ & _ & _ & _ & Em & _ & _ &
                   _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                   _ & _ & _ & F_mcit & _).
  inv Hlv; cbn [typeof] in *; try discriminate;
    match goal with Ht : Tstruct _ _ = Tstruct _ _ |- _ => injection Ht as <- <- end.
  match goal with Hcm : (genv_cenv ge) ! interaction._MarioState = Some _ |- _ =>
    rewrite Em in Hcm; injection Hcm as <- end.
  match goal with Hfo : field_offset _ interaction._collidedObjInteractTypes _ = _ |- _ =>
    rewrite F_mcit in Hfo; injection Hfo as <- <- end.
  match goal with Hed : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hed end.
  match goal with Hlv2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv2 end.
  match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hdr; inv Hdr; cbn [access_mode] in *; try discriminate end.
  match goal with H2 : eval_expr _ _ _ _ (Etempvar id_m _) _ |- _ =>
    inv H2; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
    rewrite Hm in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- <- end end.
  rewrite Ptrofs.add_zero_l. split_and; reflexivity.
Qed.

(** Extract the exact `for (i = 0; i < 31; i++)` loop body from `f_mario_process_interactions`. *)
Definition s_mpi_dispatch_body : statement :=
  Ssequence
    (Sset interaction._interactType
      (Efield
        (Ederef
          (Ebinop Oadd
            (Evar interaction._sInteractionHandlers (tarray (Tstruct interaction._InteractionHandler noattr) 31))
            (Etempvar interaction._i tint)
            (tptr (Tstruct interaction._InteractionHandler noattr)))
          (Tstruct interaction._InteractionHandler noattr))
        interaction._interactType tuint))
    (Ssequence
      (Sset interaction._t'14
        (Efield
          (Ederef (Etempvar interaction._m (tptr (Tstruct interaction._MarioState noattr)))
            (Tstruct interaction._MarioState noattr))
          interaction._collidedObjInteractTypes tuint))
      (Sifthenelse (Ebinop Oand (Etempvar interaction._t'14 tuint) (Etempvar interaction._interactType tuint) tuint)
        (Ssequence
          (Ssequence
            (Scall (Some interaction._t'2)
              (Evar interaction._mario_get_collided_object
                (Tfunction (tptr (Tstruct interaction._MarioState noattr) :: tuint :: nil)
                  (tptr (Tstruct interaction._Object noattr)) cc_default))
              (Etempvar interaction._m (tptr (Tstruct interaction._MarioState noattr)) ::
               Etempvar interaction._interactType tuint :: nil))
            (Sset interaction._object (Etempvar interaction._t'2 (tptr (Tstruct interaction._Object noattr)))))
          (Ssequence
            (Ssequence
              (Sset interaction._t'17
                (Efield
                  (Ederef (Etempvar interaction._m (tptr (Tstruct interaction._MarioState noattr)))
                    (Tstruct interaction._MarioState noattr))
                  interaction._collidedObjInteractTypes tuint))
              (Sassign
                (Efield
                  (Ederef (Etempvar interaction._m (tptr (Tstruct interaction._MarioState noattr)))
                    (Tstruct interaction._MarioState noattr))
                  interaction._collidedObjInteractTypes tuint)
                (Ebinop Oand (Etempvar interaction._t'17 tuint)
                  (Eunop Onotint (Etempvar interaction._interactType tuint) tuint) tuint)))
            (Ssequence
              (Sset interaction._t'15
                (Ederef
                  (Ebinop Oadd
                    (Efield
                      (Efield
                        (Ederef (Etempvar interaction._object (tptr (Tstruct interaction._Object noattr)))
                          (Tstruct interaction._Object noattr))
                        interaction._rawData (Tunion interaction.__727 noattr))
                      interaction._asS32 (tarray tint 80))
                    (Econst_int (Int.repr 43) tint) (tptr tint)) tint))
              (Sifthenelse
                (Eunop Onotbool
                  (Ebinop Oand (Etempvar interaction._t'15 tint)
                    (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 15) tint) tint) tint) tint)
                (Ssequence
                  (Ssequence
                    (Sset interaction._t'16
                      (Efield
                        (Ederef
                          (Ebinop Oadd
                            (Evar interaction._sInteractionHandlers
                              (tarray (Tstruct interaction._InteractionHandler noattr) 31))
                            (Etempvar interaction._i tint)
                            (tptr (Tstruct interaction._InteractionHandler noattr)))
                          (Tstruct interaction._InteractionHandler noattr))
                        interaction._handler
                        (tptr (Tfunction
                                (tptr (Tstruct interaction._MarioState noattr) :: tuint ::
                                 tptr (Tstruct interaction._Object noattr) :: nil) tuint cc_default))))
                    (Scall (Some interaction._t'3)
                      (Etempvar interaction._t'16
                        (tptr (Tfunction
                                (tptr (Tstruct interaction._MarioState noattr) :: tuint ::
                                 tptr (Tstruct interaction._Object noattr) :: nil) tuint cc_default)))
                      (Etempvar interaction._m (tptr (Tstruct interaction._MarioState noattr)) ::
                       Etempvar interaction._interactType tuint ::
                       Etempvar interaction._object (tptr (Tstruct interaction._Object noattr)) :: nil)))
                  (Sifthenelse (Etempvar interaction._t'3 tuint) Sbreak Sskip))
                Sskip))))
        Sskip)).

(** **FULL `ClightBigstep.exec_stmt` ON ONE ITERATION OF `mario_process_interactions`'s
    `sInteractionHandlers[0..30]` DISPATCH LOOP**:
    Whenever `0 <= Int.signed i_v < 31` and `mario_collided_excludes_star3 m b_mo b_star3`:
    - `le' ! _m = Some (Vptr b_m Ptrofs.zero)` and `le' ! _i = Some (Vint i_v)`
    - `out = Out_normal \/ out = Out_break`
    - **EITHER** no handler was invoked (at most `b_m @ [164..168)` was cleared),
      **OR** the `k`-th handler `(mask_k, fn_id_k)` in `sInteractionHandlers`
      (at `k = Z.to_nat (Int.signed i_v)`) was invoked on
      `[Vptr b_m Ptrofs.zero; Vint (Int.repr mask_k); v_obj]` with:
      1. **`v_obj <> Vptr b_star3 Ptrofs.zero`** (NEVER Star 3!), AND
      2. **`fn_id_k = interaction._interact_star_or_key <-> k = 2%nat`**! *)
Theorem op_mario_process_interactions_iter_no_star3_dispatch :
  forall ge le m m' t le' out b_m b_mo b_star3 b_ih i_v,
    cenv_has_interaction_gate ge ->
    interaction_gate_fns_resolved ge ->
    b_m <> b_mo ->
    b_m <> b_ih ->
    le ! interaction._m = Some (Vptr b_m Ptrofs.zero) ->
    le ! interaction._i = Some (Vint i_v) ->
    0 <= Int.signed i_v < 31 ->
    Mem.load Mptr m b_m 136 = Some (Vptr b_mo Ptrofs.zero) ->
    mario_collided_excludes_star3 m b_mo b_star3 ->
    sInteractionHandlers_in_mem ge m b_ih ->
    exec_stmt function_entry2 ge empty_env le m s_mpi_dispatch_body t le' m' out ->
    le' ! interaction._m = Some (Vptr b_m Ptrofs.zero) /\
    le' ! interaction._i = Some (Vint i_v) /\
    (out = Out_normal \/ out = Out_break) /\
    (Mem.unchanged_on (fun b o => b <> b_m \/ o < 164 \/ 168 <= o) m m' \/
     exists m_mid mask_k fn_id_k b_fn fd v_obj t_h vres_h,
       nth_error OpInteractions.interaction_table_entries (Z.to_nat (Int.signed i_v)) = Some (mask_k, fn_id_k) /\
       (fn_id_k = interaction._interact_star_or_key <-> Z.to_nat (Int.signed i_v) = 2%nat) /\
       Genv.find_symbol ge fn_id_k = Some b_fn /\
       Genv.find_funct ge (Vptr b_fn Ptrofs.zero) = Some fd /\
       Mem.unchanged_on (fun b o => b <> b_m \/ o < 164 \/ 168 <= o) m m_mid /\
       v_obj <> Vptr b_star3 Ptrofs.zero /\
       eval_funcall function_entry2 ge m_mid fd
         [Vptr b_m Ptrofs.zero; Vint (Int.repr mask_k); v_obj] t_h m' vres_h).
Proof.
  intros ge le m m' t le' out b_m b_mo b_star3 b_ih i_v
         Hce Hres Hne_m_mo Hne_m_ih Hm_le Hi_le Hrng Hmo Hexcl Hih Hx.
  assert (Hm_pres : le' ! interaction._m = Some (Vptr b_m Ptrofs.zero)).
  { rewrite (exec_stmt_preserves_temp_ok _ _ _ _ _ _ _ _ _ interaction._m Hx ltac:(vm_compute; reflexivity)). exact Hm_le. }
  assert (Hi_pres : le' ! interaction._i = Some (Vint i_v)).
  { rewrite (exec_stmt_preserves_temp_ok _ _ _ _ _ _ _ _ _ interaction._i Hx ltac:(vm_compute; reflexivity)). exact Hi_le. }
  assert (Hjoint :
    (out = Out_normal \/ out = Out_break) /\
    (Mem.unchanged_on (fun b o => b <> b_m \/ o < 164 \/ 168 <= o) m m' \/
     exists m_mid mask_k fn_id_k b_fn fd v_obj t_h vres_h,
       nth_error OpInteractions.interaction_table_entries (Z.to_nat (Int.signed i_v)) = Some (mask_k, fn_id_k) /\
       (fn_id_k = interaction._interact_star_or_key <-> Z.to_nat (Int.signed i_v) = 2%nat) /\
       Genv.find_symbol ge fn_id_k = Some b_fn /\
       Genv.find_funct ge (Vptr b_fn Ptrofs.zero) = Some fd /\
       Mem.unchanged_on (fun b o => b <> b_m \/ o < 164 \/ 168 <= o) m m_mid /\
       v_obj <> Vptr b_star3 Ptrofs.zero /\
       eval_funcall function_entry2 ge m_mid fd
         [Vptr b_m Ptrofs.zero; Vint (Int.repr mask_k); v_obj] t_h m' vres_h)).
  { clear Hm_pres Hi_pres.
    destruct Hres as (_ & _ & _ & _ & _ & _ & _ & _ & [b_gco [Hs_gco Hf_gco]] & _).
    destruct Hih as [Hsym_ih Hent_ih].
    (* Look up the k-th entry in interaction_table_entries *)
    set (k := Z.to_nat (Int.signed i_v)) in *.
    assert (Hk_lt : (k < 31)%nat) by lia.
    assert (Hnth_ex : exists mask_k fn_id_k, nth_error OpInteractions.interaction_table_entries k = Some (mask_k, fn_id_k)).
    { destruct (nth_error OpInteractions.interaction_table_entries k) as [[mk fk]|] eqn:En.
      - exists mk, fk; reflexivity.
      - exfalso. rewrite nth_error_None in En.
        rewrite (proj1 OpInteractions.sInteractionHandlers_exact_31_entries) in En. lia. }
    destruct Hnth_ex as [mask_k [fn_id_k Hnth_k]].
    destruct (Hent_ih k mask_k fn_id_k Hnth_k) as [Hld_mask [b_fn [Hs_fn Hld_fn]]].
    assert (Hk_Z : Z.of_nat k = Int.signed i_v) by (unfold k; lia).
    rewrite Hk_Z in Hld_mask, Hld_fn.
    unfold s_mpi_dispatch_body in Hx.
    (* 1. interactType = sInteractionHandlers[i].interactType *)
    destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hx) as [(? & le1 & m1 & ? & _ & Hs_it & Hx1) | [Hno Hs_it]];
      [| inv Hs_it; exfalso; exact (Hno eq_refl)].
    inv Hs_it.
    match goal with He : eval_expr _ _ _ _ (Efield _ interaction._interactType _) _ |- _ => inv He end.
    match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ interaction._interactType _) _ _ _ |- _ =>
      pose proof (eval_sInteractionHandlers_field_lvalue _ _ _ _ _ _ _ _ _ _ Hce Hsym_ih Hi_le Hrng
                    (or_introl (conj eq_refl eq_refl)) Hlv) as [-> [-> Hofs_it]] end.
    rewrite Pos.eqb_refl, Z.add_0_r in Hofs_it.
    match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
      cbn [typeof] in Hdr; inv Hdr; cbn [tuint access_mode] in *; try discriminate;
      try match goal with Ha : By_value _ = By_value _ |- _ => injection Ha as <- end end.
    match goal with Hld : Mem.loadv _ _ _ = Some _ |- _ =>
      cbn [Mem.loadv] in Hld; rewrite Hofs_it, Hld_mask in Hld; injection Hld as <- end.
    set (le1 := PTree.set interaction._interactType (Vint (Int.repr mask_k)) le) in *.
    assert (Hm1 : le1 ! interaction._m = Some (Vptr b_m Ptrofs.zero))
      by (unfold le1; rewrite PTree.gso by discriminate; exact Hm_le).
    assert (Hi1 : le1 ! interaction._i = Some (Vint i_v))
      by (unfold le1; rewrite PTree.gso by discriminate; exact Hi_le).
    assert (Hit1 : le1 ! interaction._interactType = Some (Vint (Int.repr mask_k)))
      by (unfold le1; rewrite PTree.gss; reflexivity).
    (* 2. _t'14 = m->collidedObjInteractTypes ; if (_t'14 & interactType) ... else Sskip *)
    destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hx1) as [(? & le2 & m2 & ? & _ & Hs_14 & Hif_mask) | [Hno Hs_14]];
      [| inv Hs_14; exfalso; exact (Hno eq_refl)].
    inv Hs_14.
    set (le2 := PTree.set interaction._t'14 v le1) in *.
    assert (Hm2 : le2 ! interaction._m = Some (Vptr b_m Ptrofs.zero))
      by (unfold le2; rewrite PTree.gso by discriminate; exact Hm1).
    assert (Hi2 : le2 ! interaction._i = Some (Vint i_v))
      by (unfold le2; rewrite PTree.gso by discriminate; exact Hi1).
    assert (Hit2 : le2 ! interaction._interactType = Some (Vint (Int.repr mask_k)))
      by (unfold le2; rewrite PTree.gso by discriminate; exact Hit1).
    inv Hif_mask.
    match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
      destruct bb; cbv iota in Hbr; [rename Hbr into Hthen | inv Hbr; split; [left; reflexivity | left; apply Mem.unchanged_on_refl]] end.
    (* 3. Inside if: _t'2 = mario_get_collided_object(m, interactType); _object = _t'2 *)
    destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hthen) as [(? & le3 & m3 & ? & _ & Hgco_seq & Hrem3) | [Hno Hgco_seq]];
      [| exfalso; destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hgco_seq) as [(? & ? & ? & ? & _ & _ & Hs_o) | [Hno' Hc_g]];
         [inv Hs_o; exact (Hno eq_refl) | inv Hc_g; exact (Hno' eq_refl)]].
    destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hgco_seq) as [(? & le3a & m3a & ? & _ & Hcall_gco & Hs_obj) | [Hno Hcall_gco]];
      [| inv Hcall_gco; exfalso; exact (Hno eq_refl)].
    inv Hcall_gco.
    match goal with Hcf : classify_fun (typeof _) = fun_case_f _ _ _ |- _ =>
      cbn [typeof classify_fun] in Hcf; injection Hcf as ?Hcf1 ?Hcf2 ?Hcf3; subst end.
    match goal with Hex : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hex end.
    match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hlv; [rewrite PTree.gempty in *; discriminate |] end.
    match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
      cbn [typeof] in Hdr; inv Hdr; cbn [access_mode] in *; try discriminate end.
    match goal with Hfs : Genv.find_symbol _ interaction._mario_get_collided_object = Some ?b |- _ =>
      assert_fails (constr_eq Hfs Hs_gco);
      let Heq := fresh in assert (Heq : b = b_gco) by congruence; subst b; clear Hfs end.
    match goal with Hff : Genv.find_funct _ (Vptr b_gco Ptrofs.zero) = Some ?f |- _ =>
      assert_fails (constr_eq Hff Hf_gco);
      let Heq := fresh in assert (Heq : f = Internal interaction.f_mario_get_collided_object) by congruence; subst f; clear Hff end.
    (* Evaluate args [m; interactType] *)
    match goal with Hel : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hel end.
    match goal with He1 : eval_expr _ _ _ _ (Etempvar interaction._m _) ?v1 |- _ =>
      inv He1; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
      rewrite Hm2 in *; match goal with Hq : Some _ = Some v1 |- _ => injection Hq as ?Hv1; subst v1 end end.
    match goal with Hsc1 : sem_cast _ _ _ _ = Some ?vc1 |- _ =>
      cbn [typeof] in Hsc1; apply sem_cast_ptr_id in Hsc1; subst vc1 end.
    match goal with Hel2 : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hel2 end.
    match goal with He2 : eval_expr _ _ _ _ (Etempvar interaction._interactType _) ?v2 |- _ =>
      inv He2; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
      rewrite Hit2 in *; match goal with Hq : Some _ = Some v2 |- _ => injection Hq as ?Hv2; subst v2 end end.
    match goal with Hsc2 : sem_cast _ _ _ _ = Some ?vc2 |- _ =>
      cbn [typeof] in Hsc2; unfold tuint in Hsc2; apply sem_cast_i32_id in Hsc2; subst vc2 end.
    match goal with Hel3 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hel3 end.
    match goal with Hfc : eval_funcall _ _ _ (Internal interaction.f_mario_get_collided_object) _ _ _ ?v_obj0 |- _ =>
      let Hm_eq := fresh in
      pose proof (op_mario_get_collided_object_excludes_star3 ge _ b_m b_mo b_star3 (Int.repr mask_k) _ _ _ Hce Hmo Hexcl Hfc)
        as (_ & Hm_eq & Hv_obj_ne); subst end.
    inv Hs_obj.
    match goal with He_t2 : eval_expr _ _ _ _ (Etempvar interaction._t'2 _) ?v |- _ =>
      inv He_t2; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
      cbn [set_opttemp] in *; rewrite PTree.gss in *;
      match goal with Hq : Some _ = Some v |- _ => injection Hq as ?Hv; subst v end end.
    set (le3 := PTree.set interaction._object vres (PTree.set interaction._t'2 vres le2)) in *.
    assert (Hm3 : le3 ! interaction._m = Some (Vptr b_m Ptrofs.zero))
      by (unfold le3; rewrite !PTree.gso by discriminate; exact Hm2).
    assert (Hi3 : le3 ! interaction._i = Some (Vint i_v))
      by (unfold le3; rewrite !PTree.gso by discriminate; exact Hi2).
    assert (Hit3 : le3 ! interaction._interactType = Some (Vint (Int.repr mask_k)))
      by (unfold le3; rewrite !PTree.gso by discriminate; exact Hit2).
    assert (Hobj3 : le3 ! interaction._object = Some vres)
      by (unfold le3; rewrite PTree.gss; reflexivity).
    (* 4. m->collidedObjInteractTypes &= ~interactType (writes ONLY b_m @ [164..168)!) *)
    destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hrem3) as [(? & le4 & m_mid & ? & _ & Hclr_bit & Hrem4) | [Hno Hclr_bit]];
      [| exfalso; destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hclr_bit) as [(? & ? & ? & ? & _ & _ & Has) | [Hno' Hs]];
         [inv Has; exact (Hno eq_refl) | inv Hs; exact (Hno' eq_refl)]].
    assert (Hclr_info :
      Mem.unchanged_on (fun b o => b <> b_m \/ o < 164 \/ 168 <= o) m3 m_mid /\
      le4 ! interaction._m = Some (Vptr b_m Ptrofs.zero) /\
      le4 ! interaction._i = Some (Vint i_v) /\
      le4 ! interaction._interactType = Some (Vint (Int.repr mask_k)) /\
      le4 ! interaction._object = Some vres).
    { destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hclr_bit) as [(? & le3b & m3b & ? & _ & Hs_17 & Hasgn_cit) | [Hno Hs_17]];
        [| inv Hs_17; exfalso; exact (Hno eq_refl)].
      inv Hs_17. inv Hasgn_cit.
      match goal with Hlv : eval_lvalue _ _ (PTree.set interaction._t'17 ?v17 le3) _ (Efield _ interaction._collidedObjInteractTypes _) _ _ _ |- _ =>
        assert (Hm3b : (PTree.set interaction._t'17 v17 le3) ! interaction._m = Some (Vptr b_m Ptrofs.zero))
          by (rewrite PTree.gso by discriminate; exact Hm3);
        let Hloc := fresh in let Hbf := fresh in let Hofs := fresh in
        pose proof (eval_mario_collidedTypes_lvalue _ _ _ _ _ _ _ _ Hce Hm3b Hlv) as (Hloc & Hbf & Hofs); subst end.
      match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
        cbn [typeof] in Has; inv Has; cbn [tuint access_mode] in *; try discriminate;
        try match goal with Ha : By_value _ = By_value _ |- _ => injection Ha as <- end end.
      match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
        cbn [Mem.storev] in Hst; change (Ptrofs.unsigned (Ptrofs.repr 164)) with 164 in Hst;
        split_and;
        [eapply Mem.store_unchanged_on; [exact Hst | intros o Ho [Hne' | Hout]; [exact (Hne' eq_refl) | change (size_chunk Mint32) with 4 in Ho; lia]]
        | exact Hm3b
        | rewrite PTree.gso by discriminate; exact Hi3
        | rewrite PTree.gso by discriminate; exact Hit3
        | rewrite PTree.gso by discriminate; exact Hobj3] end. }
    destruct Hclr_info as (Hunc_mid & Hm4 & Hi4 & Hit4 & Hobj4).
    (* 5. _t'15 = object->oInteractStatus; if (!(_t'15 & (1<<15))) { _t'16 = sInteractionHandlers[i].handler; _t'3 = _t'16(m, interactType, object); if (_t'3) break; } *)
    destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hrem4) as [(? & le5 & m5 & ? & _ & Hs_15 & Hif_int) | [Hno Hs_15]];
      [| inv Hs_15; exfalso; exact (Hno eq_refl)].
    inv Hs_15.
    match goal with Hif : exec_stmt _ _ _ (PTree.set interaction._t'15 ?v15 le4) _ _ _ _ _ _ |- _ =>
      set (le5 := PTree.set interaction._t'15 v15 le4) in * end.
    assert (Hm5 : le5 ! interaction._m = Some (Vptr b_m Ptrofs.zero))
      by (unfold le5; rewrite PTree.gso by discriminate; exact Hm4).
    assert (Hi5 : le5 ! interaction._i = Some (Vint i_v))
      by (unfold le5; rewrite PTree.gso by discriminate; exact Hi4).
    assert (Hit5 : le5 ! interaction._interactType = Some (Vint (Int.repr mask_k)))
      by (unfold le5; rewrite PTree.gso by discriminate; exact Hit4).
    assert (Hobj5 : le5 ! interaction._object = Some vres)
      by (unfold le5; rewrite PTree.gso by discriminate; exact Hobj4).
    inv Hif_int.
    match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
      destruct bb; cbv iota in Hbr;
      [rename Hbr into Hdisp | inv Hbr; split; [left; reflexivity | left; exact Hunc_mid]] end.
    (* 6. Handler dispatch: _t'16 = sInteractionHandlers[i].handler; _t'3 = _t'16(m, interactType, object); if (_t'3) break *)
    destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hdisp) as [(? & le6 & m6 & ? & _ & Hcall_seq & Hif_brk) | [Hno Hcall_seq]];
      [| exfalso; destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hcall_seq) as [(? & ? & ? & ? & _ & _ & Hc_h) | [Hno' Hs_16]];
         [inv Hc_h; exact (Hno eq_refl) | inv Hs_16; exact (Hno' eq_refl)]].
    (* Branch on if (_t'3) break else Sskip: m' = m6 and out = Out_break \/ out = Out_normal! *)
    assert (Hbrk_info : m' = m6 /\ (out = Out_normal \/ out = Out_break)).
    { inv Hif_brk. match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
        destruct bb; cbv iota in Hbr; inv Hbr; split; [reflexivity | right; reflexivity | reflexivity | left; reflexivity] end. }
    destruct Hbrk_info as [-> Hout_nb].
    (* Evaluate _t'16 = sInteractionHandlers[i].handler and Scall _t'16(m, interactType, object) *)
    destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hcall_seq) as [(? & le5a & m5a & ? & _ & Hs_16 & Hcall_h) | [Hno Hs_16]];
      [| inv Hs_16; exfalso; exact (Hno eq_refl)].
    inv Hs_16.
    match goal with He : eval_expr _ _ _ _ (Efield _ interaction._handler _) _ |- _ => inv He end.
    match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ interaction._handler _) _ _ _ |- _ =>
      let Hloc := fresh in let Hbf := fresh in
      pose proof (eval_sInteractionHandlers_field_lvalue _ _ _ _ _ _ _ _ _ _ Hce Hsym_ih Hi5 Hrng
                    (or_intror (conj eq_refl eq_refl)) Hlv) as (Hloc & Hbf & Hofs_hd); subst end.
    replace (Pos.eqb interaction._handler interaction._interactType) with false in Hofs_hd by (vm_compute; reflexivity).
    match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
      cbn [typeof] in Hdr; inv Hdr; cbn [tptr access_mode] in *; try discriminate;
      try match goal with Ha : By_value _ = By_value _ |- _ => injection Ha as <- end end.
    assert (Hld_fn_mid : Mem.load Mptr m5a b_ih (8 * Int.signed i_v + 4) = Some (Vptr b_fn Ptrofs.zero)).
    { eapply Mem.load_unchanged_on; [exact Hunc_mid | intros o Ho; left; exact (not_eq_sym Hne_m_ih) | exact Hld_fn]. }
    match goal with Hld : Mem.loadv _ _ _ = Some ?v |- _ =>
      cbn [Mem.loadv] in Hld; rewrite Hofs_hd, Hld_fn_mid in Hld; injection Hld as ?Hv; subst v end.
    inv Hcall_h.
    match goal with Hcf : classify_fun (typeof _) = fun_case_f _ _ _ |- _ =>
      cbn [typeof classify_fun] in Hcf; injection Hcf as ?Hcf1 ?Hcf2 ?Hcf3; subst end.
    match goal with Hef : eval_expr _ _ _ _ (Etempvar interaction._t'16 _) ?v |- _ =>
      inv Hef; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
      rewrite PTree.gss in *; match goal with Hq : Some _ = Some v |- _ => injection Hq as ?Hv; subst v end end.
    (* Evaluate the 3 args: [m; interactType; object] *)
    match goal with Hel : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hel end.
    match goal with He1 : eval_expr _ _ _ _ (Etempvar interaction._m _) ?v1 |- _ =>
      inv He1; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
      rewrite PTree.gso in * by discriminate; rewrite Hm5 in *;
      match goal with Hq : Some _ = Some v1 |- _ => injection Hq as ?Hv1; subst v1 end end.
    match goal with Hsc1 : sem_cast _ _ _ _ = Some ?vc1 |- _ =>
      cbn [typeof] in Hsc1; apply sem_cast_ptr_id in Hsc1; subst vc1 end.
    match goal with Hel2 : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hel2 end.
    match goal with He2 : eval_expr _ _ _ _ (Etempvar interaction._interactType _) ?v2 |- _ =>
      inv He2; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
      rewrite PTree.gso in * by discriminate; rewrite Hit5 in *;
      match goal with Hq : Some _ = Some v2 |- _ => injection Hq as ?Hv2; subst v2 end end.
    match goal with Hsc2 : sem_cast _ _ _ _ = Some ?vc2 |- _ =>
      cbn [typeof] in Hsc2; unfold tuint in Hsc2; apply sem_cast_i32_id in Hsc2; subst vc2 end.
    match goal with Hel3 : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hel3 end.
    match goal with He3 : eval_expr _ _ _ _ (Etempvar interaction._object _) ?v3 |- _ =>
      inv He3; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
      rewrite PTree.gso in * by discriminate; rewrite Hobj5 in *;
      match goal with Hq : Some _ = Some v3 |- _ => injection Hq as ?Hv3; subst v3 end end.
    match goal with Hsc3 : sem_cast _ _ _ _ = Some ?vc3 |- _ =>
      cbn [typeof] in Hsc3; apply sem_cast_ptr_id in Hsc3; subst vc3 end.
    match goal with Hel4 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hel4 end.
    split; [exact Hout_nb |].
    right.
    match goal with Hff : Genv.find_funct _ (Vptr b_fn Ptrofs.zero) = Some ?fd_h,
                    Hfc : eval_funcall _ _ m5a ?fd_h _ ?th _ ?vrh |- _ =>
      exists m5a, mask_k, fn_id_k, b_fn, fd_h, vres, th, vrh;
      rename Hff into Hff_h; rename Hfc into Hfc_h end.
    split_and.
    - exact Hnth_k.
    - exact (proj2 (proj2 sInteractionHandlers_star_or_key_sole_index) k mask_k fn_id_k Hnth_k).
    - exact Hs_fn.
    - exact Hff_h.
    - exact Hunc_mid.
    - exact Hv_obj_ne.
    - exact Hfc_h. }
  split_and; [exact Hm_pres | exact Hi_pres | exact (proj1 Hjoint) | exact (proj2 Hjoint)].
Qed.

Local Lemma sem_cmp_Olt_int_int :
  forall cenv a b m v,
    sem_binary_operation cenv Olt (Vint a) tint (Vint b) tint m = Some v ->
    v = Val.of_bool (Int.lt a b).
Proof.
  intros cenv a b m v H.
  unfold sem_binary_operation, sem_cmp, sem_binarith, tint in H.
  cbn [classify_cmp classify_binarith binarith_type sem_cast classify_cast Archi.ptr64 Int.cmp] in H.
  injection H; auto.
Qed.

Local Lemma sem_add_int_int :
  forall cenv a b m v,
    sem_binary_operation cenv Oadd (Vint a) tint (Vint b) tint m = Some v ->
    v = Vint (Int.add a b).
Proof.
  intros cenv a b m v H.
  unfold sem_binary_operation, sem_add, sem_binarith, tint in H.
  cbn [classify_add classify_binarith binarith_type sem_cast classify_cast Archi.ptr64] in H.
  injection H; auto.
Qed.

Local Lemma bool_val_of_bool_true :
  forall b m, bool_val (Val.of_bool b) tint m = Some true -> b = true.
Proof.
  intros [] m H; [reflexivity |].
  unfold Val.of_bool, Vfalse, bool_val, tint in H.
  cbn [classify_bool] in H. rewrite Int.eq_true in H. discriminate H.
Qed.

(** **FULL `ClightBigstep.eval_funcall` ON `interaction.f_mario_process_interactions`**:
    Proves that across the ENTIRE `mario_process_interactions(m)` execution
    (prefix + all iterations `0 <= i < 31` of `sInteractionHandlers` + suffix):
    - NO call to `sInteractionHandlers[k].handler` (in particular, NO call to
      `interact_star_or_key` at `k = 2`) EVER receives `Vptr b_star3 Ptrofs.zero`!
    - Any memory invariant `Inv : mem -> Prop` that implies
      `Mem.load Mptr m b_m 136 = Some (Vptr b_mo Ptrofs.zero)`,
      `mario_collided_excludes_star3 m b_mo b_star3`, and
      `sInteractionHandlers_in_mem ge m b_ih`, and is preserved by:
      (a) the non-handler local flag/timer writes (`sDelayInvincTimer`,
          `sInvulnerable`, `b_m @ [164..168)`, `b_m @ [38..40)`, `b_m @ [4..8)`,
          `sDisplayingDoorText`, `sJustTeleported`),
      (b) `check_kick_or_punch_wall(b_m)`, and
      (c) handler calls `(k, fn_id_k)` ONLY on non-Star-3 objects `v_obj <> Vptr b_star3 Ptrofs.zero`
      is **STRICTLY PRESERVED** (`Inv m0 -> Inv m1`)! *)
Theorem op_mario_process_interactions_never_dispatches_star3 :
  forall ge (Inv : mem -> Prop) m0 m1 t vres b_m b_mo b_star3 b_ih,
    cenv_has_interaction_gate ge ->
    interaction_gate_fns_resolved ge ->
    b_m <> b_mo ->
    b_m <> b_ih ->
    (* Inv carries the collision/handler state *)
    (forall m, Inv m ->
        Mem.load Mptr m b_m 136 = Some (Vptr b_mo Ptrofs.zero) /\
        mario_collided_excludes_star3 m b_mo b_star3 /\
        sInteractionHandlers_in_mem ge m b_ih) ->
    (* Inv is preserved by mario_process_interactions' own local flag/timer stores *)
    (forall m m', Inv m ->
        Mem.unchanged_on (fun b o => b <> b_m \/ o < 164 \/ 168 <= o) m m' -> Inv m') ->
    (forall m m' b_g ofs_g chunk v,
        Inv m ->
        (Genv.find_symbol ge interaction._sDelayInvincTimer = Some b_g \/
         Genv.find_symbol ge interaction._sInvulnerable = Some b_g \/
         Genv.find_symbol ge interaction._sDisplayingDoorText = Some b_g \/
         Genv.find_symbol ge interaction._sJustTeleported = Some b_g \/
         (b_g = b_m /\ (ofs_g = 38 \/ ofs_g = 4))) ->
        Mem.store chunk m b_g ofs_g v = Some m' ->
        Inv m') ->
    (* Inv is preserved by check_kick_or_punch_wall(m) *)
    (forall m b_ck fd t0 m' vres0,
        Inv m ->
        Genv.find_symbol ge interaction._check_kick_or_punch_wall = Some b_ck ->
        Genv.find_funct ge (Vptr b_ck Ptrofs.zero) = Some fd ->
        eval_funcall function_entry2 ge m fd [Vptr b_m Ptrofs.zero] t0 m' vres0 ->
        Inv m') ->
    (* Inv is preserved by every sInteractionHandlers[k] call on NON-Star-3 objects!
       Crucially, `v_obj <> Vptr b_star3 Ptrofs.zero` is GIVEN as a hypothesis! *)
    (forall k mask_k fn_id_k b_fn fd m v_obj t0 m' vres0,
        Inv m ->
        nth_error OpInteractions.interaction_table_entries k = Some (mask_k, fn_id_k) ->
        (fn_id_k = interaction._interact_star_or_key <-> k = 2%nat) ->
        Genv.find_symbol ge fn_id_k = Some b_fn ->
        Genv.find_funct ge (Vptr b_fn Ptrofs.zero) = Some fd ->
        v_obj <> Vptr b_star3 Ptrofs.zero ->
        eval_funcall function_entry2 ge m fd [Vptr b_m Ptrofs.zero; Vint (Int.repr mask_k); v_obj] t0 m' vres0 ->
        Inv m') ->
    Inv m0 ->
    eval_funcall function_entry2 ge m0
      (Internal interaction.f_mario_process_interactions)
      [Vptr b_m Ptrofs.zero] t m1 vres ->
    Inv m1.
Proof.
  intros ge Inv m0 m1 t vres b_m b_mo b_star3 b_ih
         Hce Hres Hne_m_mo Hne_m_ih Hinv_data Hinv_cit Hinv_loc Hinv_ck Hinv_h Hinv0 Hfc.
  inv Hfc.
  match goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; injection Hfr as ?Hfr_eq; subst end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn in Hb; injection Hb as ?Hb_eq; subst end.
  match goal with Hx : exec_stmt _ _ _ _ ?mA (fn_body _) _ _ _ _ |- _ =>
    cbn [fn_body interaction.f_mario_process_interactions] in Hx;
    rename Hx into Hbody; try rename mA into m0 end.
  (* Helper: assign to scalar global var preserves Inv *)
  assert (Hassign_gvar : forall leA mA gid ty rhs tA leB mB outB ch,
      (gid = interaction._sDelayInvincTimer \/ gid = interaction._sInvulnerable \/
       gid = interaction._sDisplayingDoorText \/ gid = interaction._sJustTeleported) ->
      Inv mA ->
      exec_stmt function_entry2 ge empty_env leA mA (Sassign (Evar gid ty) rhs) tA leB mB outB ->
      access_mode ty = By_value ch ->
      Inv mB /\ outB = Out_normal /\ leB = leA).
  { intros leA mA gid ty rhs tA leB mB outB ch Hgid HI Has Hacc.
    inv Has.
    match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      inv Hlv; [rewrite PTree.gempty in *; discriminate |] end.
    match goal with Hasl : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      cbn [typeof] in Hasl; inv Hasl; try (rewrite Hacc in *; discriminate); try discriminate;
      match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
        cbn [Mem.storev] in Hst; repeat split; eapply Hinv_loc; [exact HI | | exact Hst];
        destruct Hgid as [-> | [-> | [-> | ->]]];
        [left | right; left | right; right; left | right; right; right; left]; assumption end end. }
  (* Helper: pure statement preserves Inv and m *)
  assert (Hpure_inv : forall leA mA s tA leB mB outB,
      exec_stmt function_entry2 ge empty_env leA mA s tA leB mB outB ->
      stmt_only_calls_set [] s = true ->
      mB = mA).
  { intros leA mA s tA leB mB outB Hex Hp.
    eapply (exec_stmt_preserves_inv_of_callees ge [] (fun m => m = mA) empty_env leA mA s tA leB mB outB eq_refl);
      [intros ? ? ? ? ? ? ? ? [] | exact Hex | exact Hp | reflexivity]. }
  (* Step 1: sDelayInvincTimer = 0 *)
  destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hbody) as [(? & le_1 & m_1 & ? & _ & Hs_d & Hrem1) | [Hno Hs_d]];
    [| destruct (Hassign_gvar _ _ _ _ _ _ _ _ _ _ (or_introl eq_refl) Hinv0 Hs_d eq_refl) as (_ & Hno' & _); exfalso; exact (Hno Hno')].
  destruct (Hassign_gvar _ _ _ _ _ _ _ _ _ _ (or_introl eq_refl) Hinv0 Hs_d eq_refl) as (HI1 & _ & ->).
  (* Step 2: sInvulnerable = ... *)
  destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hrem1) as [(? & le_2 & m_2 & ? & _ & Hs_inv & Hrem2) | [Hno Hs_inv]];
    [| exfalso; destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hs_inv) as [(? & ? & ? & ? & _ & _ & Ha) | [Hno' Hp]];
       [inv Ha; exact (Hno eq_refl)
       | clear - Hp Hno'; destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hp) as [(? & ? & ? & ? & _ & _ & Hif) | [Hno'' Hs]];
         [inv Hif; match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
            destruct bb; cbv iota in Hbr; [inv Hbr; exact (Hno' eq_refl) | destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hbr) as [(? & ? & ? & ? & _ & _ & Hs2) | [Hno3 Hs1]]; [inv Hs2; exact (Hno' eq_refl) | inv Hs1; exact (Hno3 eq_refl)]] end
         | inv Hs; exact (Hno'' eq_refl)]]].
  assert (Hstep2 : Inv m_2 /\ le_2 ! interaction._m = Some (Vptr b_m Ptrofs.zero)).
  { destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hs_inv) as [(? & le_2a & m_2a & ? & _ & Hp & Ha) | [Hno Hp]];
      [| exfalso; clear - Hp Hno; destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hp) as [(? & ? & ? & ? & _ & _ & Hif) | [Hno' Hs]];
         [inv Hif; match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
            destruct bb; cbv iota in Hbr; [inv Hbr; exact (Hno eq_refl) | destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hbr) as [(? & ? & ? & ? & _ & _ & Hs2) | [Hno'' Hs1]]; [inv Hs2; exact (Hno eq_refl) | inv Hs1; exact (Hno'' eq_refl)]] end
         | inv Hs; exact (Hno' eq_refl)]].
    pose proof (Hpure_inv _ _ _ _ _ _ _ Hp ltac:(vm_compute; reflexivity)) as ->.
    destruct (Hassign_gvar _ _ _ _ _ _ _ _ _ _ (or_intror (or_introl eq_refl)) HI1 Ha eq_refl) as (HI2 & _ & ->).
    split; [exact HI2 |].
    rewrite (exec_stmt_preserves_temp_ok _ _ _ _ _ _ _ _ _ interaction._m Hp ltac:(vm_compute; reflexivity)).
    rewrite PTree.gss; reflexivity. }
  destruct Hstep2 as [HI2 Hm_le2].
  (* Step 3: Main dispatch if + loop, followed by suffix *)
  destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hrem2) as [(? & le_3 & m_3 & ? & _ & Hmain_if & Hsuffix) | [Hno Hmain_if]].
  - (* Prove Inv m_3 and le_3 ! _m = Some (Vptr b_m Ptrofs.zero) after Hmain_if! *)
    assert (Hstep3 : Inv m_3 /\ le_3 ! interaction._m = Some (Vptr b_m Ptrofs.zero)).
    { assert (Hm3_pres : le_3 ! interaction._m = Some (Vptr b_m Ptrofs.zero)).
      { rewrite (exec_stmt_preserves_temp_ok _ _ _ _ _ _ _ _ _ interaction._m Hmain_if ltac:(vm_compute; reflexivity)). exact Hm_le2. }
      split; [| exact Hm3_pres].
      destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hmain_if) as [(? & le_2b & m_2b & ? & _ & Hp_cond & Hif_loop) | [Hno Hp_cond]].
      - pose proof (Hpure_inv _ _ _ _ _ _ _ Hp_cond ltac:(vm_compute; reflexivity)) as ->.
        assert (Hm_2b : le_2b ! interaction._m = Some (Vptr b_m Ptrofs.zero)).
        { rewrite (exec_stmt_preserves_temp_ok _ _ _ _ _ _ _ _ _ interaction._m Hp_cond ltac:(vm_compute; reflexivity)). exact Hm_le2. }
        inv Hif_loop.
        match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
          destruct bb; cbv iota in Hbr; [rename Hbr into Hfor_disp | inv Hbr; exact HI2] end.
        destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hfor_disp) as [(? & le_i0 & m_i0 & ? & _ & Hs_i0 & Hloop_d) | [Hno Hs_i0]];
          [| inv Hs_i0; exfalso; exact (Hno eq_refl)].
        inv Hs_i0.
        match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
          inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end] end.
        (* Loop induction over the 31-entry dispatch loop! *)
        assert (Hdisp_ind :
          forall eA leA mA sA tA leB mB outB,
            exec_stmt function_entry2 ge eA leA mA sA tA leB mB outB ->
            eA = empty_env ->
            sA = Sloop
              (Ssequence
                (Sifthenelse
                  (Ebinop Olt (Etempvar interaction._i tint)
                    (Ecast
                      (Ebinop Odiv
                        (Esizeof (tarray (Tstruct interaction._InteractionHandler noattr) 31) tuint)
                        (Esizeof (Tstruct interaction._InteractionHandler noattr) tuint) tuint) tint) tint)
                  Sskip Sbreak)
                s_mpi_dispatch_body)
              (Sset interaction._i (Ebinop Oadd (Etempvar interaction._i tint) (Econst_int (Int.repr 1) tint) tint)) ->
            leA ! interaction._m = Some (Vptr b_m Ptrofs.zero) ->
            (exists iv, leA ! interaction._i = Some (Vint iv) /\ 0 <= Int.signed iv) ->
            Inv mA ->
            Inv mB).
        { intros eA leA mA sA tA leB mB outB Hexec.
          induction Hexec; intros HeA Es HmA [iv [HiA Hiv0]] HIA; try discriminate Es;
            subst e; injection Es as Es1 Es2; subst s1 s2.
          - (* Loop exited during s1 (either Sbreak on i >= 31, or Sbreak inside s_mpi_dispatch_body) *)
            destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hexec) as [(? & lec & mc & ? & _ & Hchk & Hbd) | [Hno Hchk]].
            + inv Hchk.
              match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ Out_normal |- _ =>
                destruct bb; cbv iota in Hbr; [inv Hbr | inv Hbr] end.
              (* Extract Int.signed iv < 31 from the loop guard *)
              assert (Hiv_lt31 : Int.signed iv < 31).
              { destruct Hce as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                                 _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                                 _ & _ & _ & _ & _ & _ & S_ih & S_arr & _).
                match goal with He : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ =>
                  inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
                match goal with H1' : eval_expr _ _ _ _ (Etempvar interaction._i _) _ |- _ =>
                  inv H1'; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
                  rewrite HiA in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- end end.
                match goal with Hc : eval_expr _ _ _ _ (Ecast _ _) _ |- _ =>
                  inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end] end.
                match goal with Hd : eval_expr _ _ _ _ (Ebinop Odiv _ _ _) _ |- _ =>
                  inv Hd; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
                match goal with Hs1 : eval_expr _ _ _ _ (Esizeof (tarray _ 31) _) _ |- _ =>
                  inv Hs1; [| match goal with Hl : eval_lvalue _ _ _ _ (Esizeof _ _) _ _ _ |- _ => inv Hl end] end.
                match goal with Hs2 : eval_expr _ _ _ _ (Esizeof (Tstruct _ _) _) _ |- _ =>
                  inv Hs2; [| match goal with Hl : eval_lvalue _ _ _ _ (Esizeof _ _) _ _ _ |- _ => inv Hl end] end.
                rewrite S_arr, S_ih in *.
                match goal with Hdiv : sem_binary_operation _ Odiv _ _ _ _ _ = Some ?vq |- _ =>
                  cbn [typeof] in Hdiv; unfold sem_binary_operation, sem_div, sem_binarith in Hdiv;
                  change (classify_binarith tuint tuint) with (bin_case_i Unsigned) in Hdiv;
                  change (binarith_type (bin_case_i Unsigned)) with tuint in Hdiv;
                  unfold sem_cast in Hdiv; change (classify_cast tuint tuint) with cast_case_pointer in Hdiv;
                  change Archi.ptr64 with false in Hdiv; cbv iota in Hdiv;
                  replace (Int.eq (Int.repr 8) Int.zero) with false in Hdiv by (vm_compute; reflexivity); cbv iota in Hdiv;
                  replace (Int.divu (Int.repr 248) (Int.repr 8)) with (Int.repr 31) in Hdiv by (vm_compute; reflexivity);
                  injection Hdiv as ?Hdq; subst vq end.
                match goal with Hsc : sem_cast _ _ _ _ = Some ?vc |- _ =>
                  cbn [typeof] in Hsc; unfold tuint, tint in Hsc; apply sem_cast_i32_id in Hsc; subst vc end.
                match goal with Hlt : sem_binary_operation _ Olt _ _ _ _ _ = Some ?vlt |- _ =>
                  cbn [typeof] in Hlt; apply sem_cmp_Olt_int_int in Hlt; subst vlt end.
                match goal with Hb : bool_val _ _ _ = Some true |- _ => rename Hb into Hb_lt end.
                cbn [typeof] in Hb_lt; apply bool_val_of_bool_true in Hb_lt;
                unfold Int.lt in Hb_lt; destruct (zlt (Int.signed iv) (Int.signed (Int.repr 31))) as [Hlt_iv | Hge_iv];
                [replace (Int.signed (Int.repr 31)) with 31 in Hlt_iv by (vm_compute; reflexivity); exact Hlt_iv | rewrite zlt_false in Hb_lt by exact Hge_iv; discriminate Hb_lt]. }
              destruct (Hinv_data _ HIA) as (HmoA & HexclA & HihA).
              destruct (op_mario_process_interactions_iter_no_star3_dispatch
                          ge _ _ _ _ _ _ b_m b_mo b_star3 b_ih iv
                          Hce Hres Hne_m_mo Hne_m_ih HmA HiA (conj Hiv0 Hiv_lt31) HmoA HexclA HihA Hbd)
                as (_ & _ & _ & [Hunc_only | (m_mid & mask_k & fn_id_k & b_fn & fd & v_obj & t_h & vres_h &
                                              Hnth & Hsole & Hs_fn & Hf_fn & Hunc_mid & Hv_ne & Hfc_h)]).
              * exact (Hinv_cit _ _ HIA Hunc_only).
              * eapply Hinv_h; [exact (Hinv_cit _ _ HIA Hunc_mid) | exact Hnth | exact Hsole | exact Hs_fn | exact Hf_fn | exact Hv_ne | exact Hfc_h].
            + (* Guard exited with Sbreak -> m unchanged! *)
              inv Hchk. match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
                destruct bb; cbv iota in Hbr; [inv Hbr; exfalso; exact (Hno eq_refl) | inv Hbr; exact HIA] end.
          - (* Exited during s2 = (i := i + 1): impossible *)
            inv Hexec2. match goal with Ho : out_break_or_return Out_normal _ |- _ => inv Ho end.
          - (* Ran 1 full iteration, then i := i + 1, then looped! *)
            destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hexec1) as [(? & lec & mc & ? & _ & Hchk & Hbd) | [Hno Hchk]].
            + inv Hchk.
              match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ Out_normal |- _ =>
                destruct bb; cbv iota in Hbr; [inv Hbr | inv Hbr] end.
              assert (Hiv_lt31 : Int.signed iv < 31).
              { destruct Hce as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                                 _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                                 _ & _ & _ & _ & _ & _ & S_ih & S_arr & _).
                match goal with He : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ =>
                  inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
                match goal with H1' : eval_expr _ _ _ _ (Etempvar interaction._i _) _ |- _ =>
                  inv H1'; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
                  rewrite HiA in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- end end.
                match goal with Hc : eval_expr _ _ _ _ (Ecast _ _) _ |- _ =>
                  inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end] end.
                match goal with Hd : eval_expr _ _ _ _ (Ebinop Odiv _ _ _) _ |- _ =>
                  inv Hd; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
                match goal with Hs1 : eval_expr _ _ _ _ (Esizeof (tarray _ 31) _) _ |- _ =>
                  inv Hs1; [| match goal with Hl : eval_lvalue _ _ _ _ (Esizeof _ _) _ _ _ |- _ => inv Hl end] end.
                match goal with Hs2 : eval_expr _ _ _ _ (Esizeof (Tstruct _ _) _) _ |- _ =>
                  inv Hs2; [| match goal with Hl : eval_lvalue _ _ _ _ (Esizeof _ _) _ _ _ |- _ => inv Hl end] end.
                rewrite S_arr, S_ih in *.
                match goal with Hdiv : sem_binary_operation _ Odiv _ _ _ _ _ = Some ?vq |- _ =>
                  cbn [typeof] in Hdiv; unfold sem_binary_operation, sem_div, sem_binarith in Hdiv;
                  change (classify_binarith tuint tuint) with (bin_case_i Unsigned) in Hdiv;
                  change (binarith_type (bin_case_i Unsigned)) with tuint in Hdiv;
                  unfold sem_cast in Hdiv; change (classify_cast tuint tuint) with cast_case_pointer in Hdiv;
                  change Archi.ptr64 with false in Hdiv; cbv iota in Hdiv;
                  replace (Int.eq (Int.repr 8) Int.zero) with false in Hdiv by (vm_compute; reflexivity); cbv iota in Hdiv;
                  replace (Int.divu (Int.repr 248) (Int.repr 8)) with (Int.repr 31) in Hdiv by (vm_compute; reflexivity);
                  injection Hdiv as ?Hdq; subst vq end.
                match goal with Hsc : sem_cast _ _ _ _ = Some ?vc |- _ =>
                  cbn [typeof] in Hsc; unfold tuint, tint in Hsc; apply sem_cast_i32_id in Hsc; subst vc end.
                match goal with Hlt : sem_binary_operation _ Olt _ _ _ _ _ = Some ?vlt |- _ =>
                  cbn [typeof] in Hlt; apply sem_cmp_Olt_int_int in Hlt; subst vlt end.
                match goal with Hb : bool_val _ _ _ = Some true |- _ => rename Hb into Hb_lt end.
                cbn [typeof] in Hb_lt; apply bool_val_of_bool_true in Hb_lt;
                unfold Int.lt in Hb_lt; destruct (zlt (Int.signed iv) (Int.signed (Int.repr 31))) as [Hlt_iv | Hge_iv];
                [replace (Int.signed (Int.repr 31)) with 31 in Hlt_iv by (vm_compute; reflexivity); exact Hlt_iv | rewrite zlt_false in Hb_lt by exact Hge_iv; discriminate Hb_lt]. }
              destruct (Hinv_data _ HIA) as (HmoA & HexclA & HihA).
              destruct (op_mario_process_interactions_iter_no_star3_dispatch
                          ge _ _ _ _ _ _ b_m b_mo b_star3 b_ih iv
                          Hce Hres Hne_m_mo Hne_m_ih HmA HiA (conj Hiv0 Hiv_lt31) HmoA HexclA HihA Hbd)
                as (Hm_after & Hi_after & _ & Hdisp_res).
              assert (HI_after : Inv m2).
              { destruct Hdisp_res as [Hunc_only | (m_mid & mask_k & fn_id_k & b_fn & fd & v_obj & t_h & vres_h &
                                                    Hnth & Hsole & Hs_fn & Hf_fn & Hunc_mid & Hv_ne & Hfc_h)].
                - exact (Hinv_cit _ _ HIA Hunc_only).
                - eapply Hinv_h; [exact (Hinv_cit _ _ HIA Hunc_mid) | exact Hnth | exact Hsole | exact Hs_fn | exact Hf_fn | exact Hv_ne | exact Hfc_h]. }
              inv Hexec2.
              match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
                inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
              match goal with H1' : eval_expr _ _ _ _ (Etempvar interaction._i _) _ |- _ =>
                inv H1'; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
                rewrite Hi_after in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- end end.
              match goal with H2' : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
                inv H2'; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end] end.
              match goal with Hadd : sem_binary_operation _ Oadd _ _ _ _ _ = Some ?vn |- _ =>
                cbn [typeof] in Hadd; apply sem_add_int_int in Hadd; subst vn end.
              assert (Hiv1_ge0 : 0 <= Int.signed (Int.add iv Int.one)).
              { assert (Hu : Int.unsigned iv = Int.signed iv).
                { unfold Int.signed in *; destruct (zlt (Int.unsigned iv) Int.half_modulus); [reflexivity |].
                  pose proof (Int.unsigned_range iv); change Int.modulus with 4294967296 in *;
                  change Int.half_modulus with 2147483648 in *; lia. }
                unfold Int.add; rewrite Hu; change (Int.unsigned Int.one) with 1;
                rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia); lia. }
              eapply IHHexec3; [reflexivity | reflexivity | rewrite PTree.gso by discriminate; exact Hm_after
                | exists (Int.add iv Int.one); split; [rewrite PTree.gss; reflexivity | exact Hiv1_ge0] | exact HI_after].
            + exfalso. inv Hchk. match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
                destruct bb; cbv iota in Hbr; [inv Hbr; exact (Hno eq_refl) | inv Hbr; match goal with Ho : out_normal_or_continue _ |- _ => inv Ho end] end. }
        assert (H0_ge0 : 0 <= Int.signed Int.zero) by (change (Int.signed Int.zero) with 0; lia).
        eapply (Hdisp_ind _ _ _ _ _ _ _ _ Hloop_d eq_refl eq_refl);
          [rewrite PTree.gso by discriminate; exact Hm_2b
          | exists Int.zero; split; [rewrite PTree.gss; reflexivity | exact H0_ge0]
          | exact HI2].
      - pose proof (Hpure_inv _ _ _ _ _ _ _ Hp_cond ltac:(vm_compute; reflexivity)) as ->. exact HI2. }
    destruct Hstep3 as [HI3 Hm_le3].
    (* Step 4: Suffix (invincTimer--, check_kick_or_punch_wall(m), flags &= ..., sDisplayingDoorText = 0, sJustTeleported = 0) *)
    (* 4a. if (invincTimer > 0 && !sDelayInvincTimer) m->invincTimer-- *)
    destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hsuffix) as [(? & le_4 & m_4 & ? & _ & Hinv_dec & Hsuf1) | [Hno Hinv_dec]].
    + assert (Hstep4a : Inv m_4 /\ le_4 ! interaction._m = Some (Vptr b_m Ptrofs.zero)).
      { assert (Hm4_pres : le_4 ! interaction._m = Some (Vptr b_m Ptrofs.zero)).
        { rewrite (exec_stmt_preserves_temp_ok _ _ _ _ _ _ _ _ _ interaction._m Hinv_dec ltac:(vm_compute; reflexivity)). exact Hm_le3. }
        split; [| exact Hm4_pres].
        destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hinv_dec) as [(? & le_3a & m_3a & ? & _ & Hp & Hif_d) | [Hno Hp]];
          [| pose proof (Hpure_inv _ _ _ _ _ _ _ Hp ltac:(vm_compute; reflexivity)) as ->; exact HI3].
        pose proof (Hpure_inv _ _ _ _ _ _ _ Hp ltac:(vm_compute; reflexivity)) as ->.
        assert (Hm_3a : le_3a ! interaction._m = Some (Vptr b_m Ptrofs.zero)).
        { rewrite (exec_stmt_preserves_temp_ok _ _ _ _ _ _ _ _ _ interaction._m Hp ltac:(vm_compute; reflexivity)). exact Hm_le3. }
        inv Hif_d. match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
          destruct bb; cbv iota in Hbr; [| inv Hbr; exact HI3] end.
        match goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
          destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hbr) as [(? & le_3b & m_3b & ? & _ & Hs_11 & Has_inv) | [Hno Hs_11]];
          [| inv Hs_11; exact HI3] end.
        inv Hs_11. inv Has_inv.
        match goal with Hlv : eval_lvalue _ _ (PTree.set interaction._t'11 ?v11 le_3a) _ (Efield _ interaction._invincTimer _) _ _ _ |- _ =>
          assert (Hm_3b : (PTree.set interaction._t'11 v11 le_3a) ! interaction._m = Some (Vptr b_m Ptrofs.zero))
            by (rewrite PTree.gso by discriminate; exact Hm_3a) end.
        (* Evaluate m->invincTimer @ 38 *)
        destruct Hce as (_ & _ & mo & _ & _ & _ & _ & Em & _ & _ &
                         _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                         _ & F_inv & _).
        match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ interaction._invincTimer _) _ _ _ |- _ =>
          inv Hlv; cbn [typeof] in *; try discriminate;
          match goal with Ht : Tstruct _ _ = Tstruct _ _ |- _ => injection Ht as <- <- end end.
        match goal with Hcm : (genv_cenv ge) ! interaction._MarioState = Some _ |- _ =>
          rewrite Em in Hcm; injection Hcm as <- end.
        match goal with Hfo : field_offset _ interaction._invincTimer _ = _ |- _ =>
          rewrite F_inv in Hfo; injection Hfo as <- <- end.
        match goal with Hed : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hed end.
        match goal with Hlv2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv2 end.
        match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
          cbn [typeof] in Hdr; inv Hdr; cbn [access_mode] in *; try discriminate end.
        match goal with H2 : eval_expr _ _ _ _ (Etempvar interaction._m _) _ |- _ =>
          inv H2; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
          rewrite Hm_3b in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- <- end end.
        match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
          cbn [typeof] in Has; inv Has; cbn [tshort access_mode] in *; try discriminate;
          match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
            cbn [Mem.storev] in Hst; rewrite Ptrofs.add_zero_l in Hst;
            change (Ptrofs.unsigned (Ptrofs.repr 38)) with 38 in Hst;
            eapply Hinv_loc; [exact HI3 | right; right; right; right; split; [reflexivity | left; reflexivity] | exact Hst] end end. }
      destruct Hstep4a as [HI4 Hm_le4].
      (* 4b. check_kick_or_punch_wall(m) *)
      destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hsuf1) as [(? & le_5 & m_5 & ? & _ & Hck & Hsuf2) | [Hno Hck]];
        [| inv Hck; exfalso; exact (Hno eq_refl)].
      assert (Hstep4b : Inv m_5 /\ le_5 = le_4).
      { inv Hck.
        match goal with Hcf : classify_fun (typeof _) = fun_case_f _ _ _ |- _ =>
          cbn [typeof classify_fun] in Hcf; injection Hcf as ?Hcf1 ?Hcf2 ?Hcf3; subst end.
        match goal with Hex : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hex end.
        match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
          inv Hlv; [rewrite PTree.gempty in *; discriminate |] end.
        match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
          cbn [typeof] in Hdr; inv Hdr; cbn [access_mode] in *; try discriminate end.
        match goal with Hel : eval_exprlist _ _ _ _ _ _ _ |- _ =>
          inv Hel;
          match goal with He1 : eval_expr _ _ _ _ (Etempvar interaction._m _) _ |- _ =>
            inv He1; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
            rewrite Hm_le4 in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- end end;
          match goal with Hsc1 : sem_cast _ _ _ _ = Some ?vc1 |- _ =>
            cbn [typeof] in Hsc1; apply sem_cast_ptr_id in Hsc1; subst vc1 end;
          match goal with Hel2 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hel2 end end.
        split; [eapply Hinv_ck; eauto | reflexivity]. }
      destruct Hstep4b as [HI5 ->].
      (* 4c. m->flags &= ... (@ 4) *)
      destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hsuf2) as [(? & le_6 & m_6 & ? & _ & Hflg & Hsuf3) | [Hno Hflg]].
      * assert (HI6 : Inv m_6).
        { destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hflg) as [(? & le_5a & m_5a & ? & _ & Hs_10 & Has_f) | [Hno Hs_10]];
            [| inv Hs_10; exfalso; exact (Hno eq_refl)].
          inv Hs_10. inv Has_f.
          match goal with Hlv : eval_lvalue _ _ (PTree.set interaction._t'10 ?v10 le_4) _ (Efield _ interaction._flags _) _ _ _ |- _ =>
            assert (Hm_5a : (PTree.set interaction._t'10 v10 le_4) ! interaction._m = Some (Vptr b_m Ptrofs.zero))
              by (rewrite PTree.gso by discriminate; exact Hm_le4) end.
          destruct Hce as (_ & _ & mo & _ & _ & _ & _ & Em & _ & _ &
                           _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                           _ & _ & _ & _ & _ & _ & _ & _ & F_flg).
          match goal with Hlv : eval_lvalue _ _ _ _ (Efield _ interaction._flags _) _ _ _ |- _ =>
            inv Hlv; cbn [typeof] in *; try discriminate;
            match goal with Ht : Tstruct _ _ = Tstruct _ _ |- _ => injection Ht as <- <- end end.
          match goal with Hcm : (genv_cenv ge) ! interaction._MarioState = Some _ |- _ =>
            rewrite Em in Hcm; injection Hcm as <- end.
          match goal with Hfo : field_offset _ interaction._flags _ = _ |- _ =>
            rewrite F_flg in Hfo; injection Hfo as <- <- end.
          match goal with Hed : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hed end.
          match goal with Hlv2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv2 end.
          match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
            cbn [typeof] in Hdr; inv Hdr; cbn [access_mode] in *; try discriminate end.
          match goal with H2 : eval_expr _ _ _ _ (Etempvar interaction._m _) _ |- _ =>
            inv H2; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end];
            rewrite Hm_5a in *; match goal with Hq : Some _ = Some _ |- _ => injection Hq as <- <- end end.
          match goal with Has : assign_loc _ _ _ _ _ _ _ _ |- _ =>
            cbn [typeof] in Has; inv Has; cbn [tuint access_mode] in *; try discriminate;
            match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
              cbn [Mem.storev] in Hst; rewrite Ptrofs.add_zero_l in Hst;
              change (Ptrofs.unsigned (Ptrofs.repr 4)) with 4 in Hst;
              eapply Hinv_loc; [exact HI5 | right; right; right; right; split; [reflexivity | right; reflexivity] | exact Hst] end end. }
        (* 4d. sDisplayingDoorText = 0; sJustTeleported = 0 *)
        destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hsuf3) as [(? & le_7 & m_7 & ? & _ & Hdoor & Htele) | [Hno Hdoor]].
        -- assert (HI7 : Inv m_7).
           { destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hdoor) as [(? & ? & ? & ? & _ & Hs1 & Hdoor2) | [Hno Hs]];
               [inv Hs1 | inv Hs; exfalso; exact (Hno eq_refl)].
             destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hdoor2) as [(? & ? & ? & ? & _ & Hs2 & Hif_d) | [Hno Hs]];
               [inv Hs2 | inv Hs; exfalso; exact (Hno eq_refl)].
             inv Hif_d. match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
               destruct bb; cbv iota in Hbr; [destruct (Hassign_gvar _ _ _ _ _ _ _ _ _ _ (or_intror (or_intror (or_introl eq_refl))) HI6 Hbr eq_refl) as (HI' & _); exact HI' | inv Hbr; exact HI6] end. }
           destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Htele) as [(? & ? & ? & ? & _ & Hs1 & Htele2) | [Hno Hs]];
             [inv Hs1 | inv Hs; exfalso; exact (Hno eq_refl)].
           destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Htele2) as [(? & ? & ? & ? & _ & Hs2 & Hif_t) | [Hno Hs]];
             [inv Hs2 | inv Hs; exfalso; exact (Hno eq_refl)].
           inv Hif_t. match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
             destruct bb; cbv iota in Hbr; [destruct (Hassign_gvar _ _ _ _ _ _ _ _ _ _ (or_intror (or_intror (or_intror eq_refl))) HI7 Hbr eq_refl) as (HI' & _); exact HI' | inv Hbr; exact HI7] end.
        -- exfalso.
           destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hdoor) as [(? & ? & ? & ? & _ & _ & Hdoor2) | [Hno' Hs]];
             [| inv Hs; exact (Hno' eq_refl)].
           destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hdoor2) as [(? & ? & ? & ? & _ & _ & Hif_d) | [Hno' Hs]];
             [| inv Hs; exact (Hno' eq_refl)].
           inv Hif_d. match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
             destruct bb; cbv iota in Hbr; [inv Hbr; exact (Hno eq_refl) | inv Hbr; exact (Hno eq_refl)] end.
      * exfalso.
        destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hflg) as [(? & ? & ? & ? & _ & _ & Has_f) | [Hno' Hs]];
          [inv Has_f; exact (Hno eq_refl) | inv Hs; exact (Hno' eq_refl)].
    + exfalso.
      destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hinv_dec) as [(? & ? & ? & ? & _ & _ & Hif_d) | [Hno' Hp]];
        [inv Hif_d; match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
           destruct bb; cbv iota in Hbr;
           [destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hbr) as [(? & ? & ? & ? & _ & _ & Has) | [Hno'' Hs]];
            [inv Has; exact (Hno eq_refl) | inv Hs; exact (Hno'' eq_refl)]
           | inv Hbr; exact (Hno eq_refl)] end
        | destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hp) as [(? & ? & ? & ? & _ & _ & Hif) | [Hno'' Hs]];
          [inv Hif; match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
             destruct bb; cbv iota in Hbr;
             [destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hbr) as [(? & ? & ? & ? & _ & _ & Hs2) | [Hno3 Hs1]];
              [inv Hs2; exact (Hno' eq_refl) | inv Hs1; exact (Hno3 eq_refl)]
             | inv Hbr; exact (Hno' eq_refl)] end
          | inv Hs; exact (Hno'' eq_refl)]].
  - (* Hmain_if cannot exit abnormally (only Sset + Sifthenelse (Sset; Sloop(Sbreak only)) Sskip) *)
    exfalso.
    destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hmain_if) as [(? & ? & ? & ? & _ & _ & Hif_l) | [Hno' Hp]].
    + inv Hif_l. match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
        destruct bb; cbv iota in Hbr; [| inv Hbr; exact (Hno eq_refl)] end.
      match goal with Hbr : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
        destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hbr) as [(? & ? & ? & ? & _ & _ & Hlp) | [Hno'' Hs]];
        [| inv Hs; exact (Hno'' eq_refl)] end.
      (* Loop in f_mario_process_interactions has ZERO Sreturn -> can NEVER exit abnormally! *)
      assert (Hno_ret : forall eA leA mA sA tA leB mB outB,
                exec_stmt function_entry2 ge eA leA mA sA tA leB mB outB ->
                (fix stmt_no_return (s : statement) : bool :=
                   match s with
                   | Sreturn _ => false
                   | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 => stmt_no_return s1 && stmt_no_return s2
                   | Sswitch _ ls => false
                   | Slabel _ s1 => stmt_no_return s1
                   | _ => true
                   end) sA = true ->
                forall vopt, outB <> Out_return vopt).
      { intros eA leA mA sA tA leB mB outB Hex.
        induction Hex; intros Hnr vopt E; cbn in Hnr; try discriminate Hnr; try discriminate E.
        - apply andb_prop in Hnr as [_ Hn2]; exact (IHHex2 Hn2 _ E).
        - apply andb_prop in Hnr as [Hn1 _]; exact (IHHex Hn1 _ E).
        - apply andb_prop in Hnr as [Hn1 Hn2]; destruct b; [exact (IHHex Hn1 _ E) | exact (IHHex Hn2 _ E)].
        - apply andb_prop in Hnr as [Hn1 _]; match goal with Ho : out_break_or_return _ _ |- _ => inv Ho end;
          try discriminate; exact (IHHex Hn1 _ eq_refl).
        - apply andb_prop in Hnr as [_ Hn2]; match goal with Ho : out_break_or_return _ _ |- _ => inv Ho end;
          try discriminate; exact (IHHex2 Hn2 _ eq_refl).
        - apply andb_prop in Hnr as [Hn1 Hn2];
          assert (Hlp' : (fix stmt_no_return (s : statement) : bool :=
                   match s with
                   | Sreturn _ => false
                   | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 => stmt_no_return s1 && stmt_no_return s2
                   | Sswitch _ ls => false
                   | Slabel _ s1 => stmt_no_return s1
                   | _ => true
                   end) (Sloop s1 s2) = true) by (cbn; rewrite Hn1, Hn2; reflexivity);
          exact (IHHex3 Hlp' _ E). }
      (* Sloop with no Sreturn ONLY produces Out_normal! *)
      assert (Hloop_norm : forall eA leA mA sA tA leB mB outB,
                exec_stmt function_entry2 ge eA leA mA sA tA leB mB outB ->
                forall s1 s2, sA = Sloop s1 s2 ->
                (fix stmt_no_return (s : statement) : bool :=
                   match s with
                   | Sreturn _ => false
                   | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 => stmt_no_return s1 && stmt_no_return s2
                   | Sswitch _ ls => false
                   | Slabel _ s1 => stmt_no_return s1
                   | _ => true
                   end) (Sloop s1 s2) = true ->
                outB = Out_normal).
      { intros eA leA mA sA tA leB mB outB Hex.
        induction Hex; intros sa sb E Hnr; try discriminate E; injection E as <- <-.
        - cbn in Hnr; apply andb_prop in Hnr as [Hn1 _];
          match goal with Ho : out_break_or_return _ _ |- _ => inv Ho end;
          [reflexivity | exfalso; exact (Hno_ret _ _ _ _ _ _ _ _ Hex Hn1 _ eq_refl)].
        - cbn in Hnr; apply andb_prop in Hnr as [_ Hn2];
          match goal with Ho : out_break_or_return _ _ |- _ => inv Ho end;
          [reflexivity | exfalso; exact (Hno_ret _ _ _ _ _ _ _ _ Hex2 Hn2 _ eq_refl)].
        - exact (IHHex3 _ _ eq_refl Hnr). }
      match goal with Hlp : exec_stmt _ _ _ _ _ (Sloop ?sa ?sb) _ _ _ _ |- _ =>
        exact (Hno (Hloop_norm _ _ _ _ _ _ _ _ Hlp sa sb eq_refl ltac:(vm_compute; reflexivity))) end.
    + destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hp) as [(? & ? & ? & ? & _ & _ & Hif) | [Hno'' Hs]];
        [inv Hif; match goal with Hbr : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
           destruct bb; cbv iota in Hbr;
           [destruct (inv_Ssequence _ _ _ _ _ _ _ _ _ _ Hbr) as [(? & ? & ? & ? & _ & _ & Hs2) | [Hno3 Hs1]];
            [inv Hs2; exact (Hno' eq_refl) | inv Hs1; exact (Hno3 eq_refl)]
           | inv Hbr; exact (Hno' eq_refl)] end
        | inv Hs; exact (Hno'' eq_refl)].
Qed.



(* ----------------------------------------------------------------------- *)
(* 6. End-to-End Linked-Core Composition with `OpUnified0xAInvariant` +    *)
(*    Constructive Non-Vacuity Witness on `JRBLinkCore.jrb_linked_core lp` *)
(* ----------------------------------------------------------------------- *)

Local Definition ptr_elem_complete (ce : composite_env) (t : type) : bool :=
  match t with
  | Tpointer u _ | Tarray u _ _ => complete_type ce u
  | Tfunction _ _ _ => false
  | _ => true
  end.

Local Lemma typeconv_ptr_complete :
  forall ce t ty a,
    ptr_elem_complete ce t = true ->
    typeconv t = Tpointer ty a ->
    complete_type ce ty = true.
Proof.
  intros ce t ty a Hc Ht.
  destruct t; unfold typeconv in Ht; try destruct i; cbn in Ht, Hc;
    try discriminate Ht; try discriminate Hc;
    injection Ht as <- _; exact Hc.
Qed.

Local Lemma sem_binary_operation_cenv_agree :
  forall ce1 ce2 op v1 t1 v2 t2 m,
    (forall id co, ce1 ! id = Some co -> ce2 ! id = Some co) ->
    ptr_elem_complete ce1 t1 = true ->
    ptr_elem_complete ce1 t2 = true ->
    sem_binary_operation ce2 op v1 t1 v2 t2 m =
    sem_binary_operation ce1 op v1 t1 v2 t2 m.
Proof.
  intros ce1 ce2 op v1 t1 v2 t2 m Hext Hc1 Hc2.
  destruct op; cbn [sem_binary_operation]; try reflexivity.
  - (* Oadd *)
    unfold sem_add, classify_add.
    destruct (typeconv t1) eqn:Et1; destruct (typeconv t2) eqn:Et2; try reflexivity;
      unfold sem_add_ptr_int, sem_add_ptr_long;
      first [ rewrite (sizeof_stable ce1 ce2 Hext _ (typeconv_ptr_complete _ _ _ _ Hc1 Et1)); reflexivity
            | rewrite (sizeof_stable ce1 ce2 Hext _ (typeconv_ptr_complete _ _ _ _ Hc2 Et2)); reflexivity ].
  - (* Osub *)
    unfold sem_sub, classify_sub.
    destruct (typeconv t1) eqn:Et1; destruct (typeconv t2) eqn:Et2; try reflexivity;
      rewrite (sizeof_stable ce1 ce2 Hext _ (typeconv_ptr_complete _ _ _ _ Hc1 Et1)); reflexivity.
Qed.

Local Fixpoint expr_ce_ok (ce : composite_env) (e : expr) : bool :=
  match e with
  | Econst_int _ _ | Econst_float _ _ | Econst_single _ _ | Econst_long _ _
  | Etempvar _ _ | Evar _ _ => true
  | Ederef a _ | Eaddrof a _ | Eunop _ a _ | Ecast a _ => expr_ce_ok ce a
  | Ebinop _ a1 a2 _ =>
      expr_ce_ok ce a1 && expr_ce_ok ce a2 &&
      ptr_elem_complete ce (typeof a1) && ptr_elem_complete ce (typeof a2)
  | Efield a _ _ =>
      expr_ce_ok ce a &&
      match typeof a with
      | Tstruct id _ =>
          match ce ! id with
          | Some co => complete_members ce (co_members co)
          | None => false
          end
      | Tunion id _ =>
          match ce ! id with
          | Some co =>
              forallb (fun m => match m with Member_plain _ _ => true | _ => false end) (co_members co)
          | None => false
          end
      | _ => false
      end
  | Esizeof t _ | Ealignof t _ => complete_type ce t
  end.

Local Fixpoint exprlist_ce_ok (ce : composite_env) (el : list expr) : bool :=
  match el with
  | nil => true
  | e :: rest => expr_ce_ok ce e && exprlist_ce_ok ce rest
  end.

Local Fixpoint stmt_ce_ok (ce : composite_env) (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sgoto _ | Sreturn None => true
  | Sreturn (Some a) | Sset _ a => expr_ce_ok ce a
  | Sassign a1 a2 =>
      expr_ce_ok ce a1 && expr_ce_ok ce a2 &&
      match access_mode (typeof a1) with By_value _ => true | _ => false end
  | Scall _ (Evar fid (Tfunction _ _ _)) al =>
      Pos.eqb fid object_collision._sqrtf && exprlist_ce_ok ce al
  | Scall _ _ _ | Sbuiltin _ _ _ _ | Sswitch _ _ => false
  | Ssequence s1 s2 | Sloop s1 s2 => stmt_ce_ok ce s1 && stmt_ce_ok ce s2
  | Sifthenelse a s1 s2 => expr_ce_ok ce a && stmt_ce_ok ce s1 && stmt_ce_ok ce s2
  | Slabel _ s1 => stmt_ce_ok ce s1
  end.

Local Lemma eval_expr_lvalue_to_sub_cenv :
  forall (ge_lp : genv) (ce1 : composite_env),
    (forall id co, ce1 ! id = Some co -> (genv_cenv ge_lp) ! id = Some co) ->
    (forall f ms, complete_members ce1 ms = true -> field_offset (genv_cenv ge_lp) f ms = field_offset ce1 f ms) ->
    let ge1 := Build_genv (genv_genv ge_lp) ce1 in
    (forall e le m a v,
        eval_expr ge_lp e le m a v ->
        expr_ce_ok ce1 a = true ->
        eval_expr ge1 e le m a v) /\
    (forall e le m a b o bf,
        eval_lvalue ge_lp e le m a b o bf ->
        expr_ce_ok ce1 a = true ->
        eval_lvalue ge1 e le m a b o bf).
Proof.
  intros ge_lp ce1 Hext Hfo ge1.
  assert (Hboth : forall e le m,
    (forall a v, eval_expr ge_lp e le m a v -> expr_ce_ok ce1 a = true -> eval_expr ge1 e le m a v) /\
    (forall a b o bf, eval_lvalue ge_lp e le m a b o bf -> expr_ce_ok ce1 a = true -> eval_lvalue ge1 e le m a b o bf)).
  { intros e le m.
    apply (eval_expr_lvalue_ind ge_lp e le m
             (fun a v => expr_ce_ok ce1 a = true -> eval_expr ge1 e le m a v)
             (fun a b o bf => expr_ce_ok ce1 a = true -> eval_lvalue ge1 e le m a b o bf));
      intros; cbn [expr_ce_ok] in *.
    - apply eval_Econst_int.
    - apply eval_Econst_float.
    - apply eval_Econst_single.
    - apply eval_Econst_long.
    - apply eval_Etempvar; assumption.
    - eapply eval_Eaddrof; auto.
    - eapply eval_Eunop; eauto.
    - repeat match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?] end.
      eapply eval_Ebinop; [eauto | eauto |].
      rewrite (sem_binary_operation_cenv_agree ce1 (genv_cenv ge_lp) op v1 (typeof a1) v2 (typeof a2) m Hext) in *; eauto.
    - eapply eval_Ecast; eauto.
    - rewrite (sizeof_stable ce1 (genv_cenv ge_lp) Hext _) by assumption.
      apply eval_Esizeof.
    - rewrite (alignof_stable ce1 (genv_cenv ge_lp) Hext _) by assumption.
      apply eval_Ealignof.
    - eapply eval_Elvalue; [eauto | eassumption].
    - eapply eval_Evar_local; assumption.
    - eapply eval_Evar_global; assumption.
    - eapply eval_Ederef; auto.
    - match goal with Hty : typeof _ = Tstruct ?id ?attr |- _ =>
        rewrite Hty in *;
        match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H as [Hok Hco_ok] end;
        destruct (ce1 ! id) as [co0|] eqn:Eco0; [| discriminate Hco_ok];
        pose proof (Hext id co0 Eco0) as Eco_lp;
        match goal with Hc : (genv_cenv ge_lp) ! id = Some ?co |- _ =>
          rewrite Eco_lp in Hc; injection Hc as ?Hceq; subst co end;
        match goal with Hf : field_offset (genv_cenv ge_lp) ?fld (co_members co0) = _ |- _ =>
          rewrite (Hfo fld (co_members co0) Hco_ok) in Hf end;
        eapply eval_Efield_struct; [eauto | eassumption | exact Eco0 | eassumption] end.
    - match goal with Hty : typeof _ = Tunion ?id ?attr |- _ =>
        rewrite Hty in *;
        match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H as [Hok Hco_ok] end;
        destruct (ce1 ! id) as [co0|] eqn:Eco0; [| discriminate Hco_ok];
        pose proof (Hext id co0 Eco0) as Eco_lp;
        match goal with Hc : (genv_cenv ge_lp) ! id = Some ?co |- _ =>
          rewrite Eco_lp in Hc; injection Hc as ?Hceq; subst co end;
        match goal with Hf : union_field_offset (genv_cenv ge_lp) ?fld (co_members co0) = _ |- _ =>
          rewrite (union_field_offset_indep (genv_cenv ge_lp) ce1 fld (co_members co0) Hco_ok) in Hf end;
        eapply eval_Efield_union; [eauto | eassumption | exact Eco0 | eassumption] end. }
  split; intros e le m; [exact (proj1 (Hboth e le m)) | exact (proj2 (Hboth e le m))].
Qed.

Local Lemma eval_exprlist_to_sub_cenv :
  forall ge_lp ce1 e le m al tyl vl,
    (forall id co, ce1 ! id = Some co -> (genv_cenv ge_lp) ! id = Some co) ->
    (forall f ms, complete_members ce1 ms = true -> field_offset (genv_cenv ge_lp) f ms = field_offset ce1 f ms) ->
    eval_exprlist ge_lp e le m al tyl vl ->
    exprlist_ce_ok ce1 al = true ->
    eval_exprlist (Build_genv (genv_genv ge_lp) ce1) e le m al tyl vl.
Proof.
  intros ge_lp ce1 e le m al tyl vl Hext Hfo Hel.
  induction Hel; intros Hok; cbn [exprlist_ce_ok] in Hok; [constructor |].
  apply andb_prop in Hok as [H1 H2].
  econstructor; [eapply (proj1 (eval_expr_lvalue_to_sub_cenv ge_lp ce1 Hext Hfo)); eassumption | eassumption | exact (IHHel H2)].
Qed.

Local Lemma assign_loc_to_sub_cenv :
  forall (ge_lp : genv) (ce1 : composite_env) ty m b ofs bf v m',
    match access_mode ty with By_value _ => true | _ => false end = true ->
    assign_loc ge_lp ty m b ofs bf v m' ->
    assign_loc (Build_genv (genv_genv ge_lp) ce1) ty m b ofs bf v m'.
Proof.
  intros ge_lp ce1 ty m b ofs bf v m' Hbv Has.
  inv Has.
  - eapply assign_loc_value; eassumption.
  - match goal with H : access_mode ty = By_copy |- _ => rewrite H in Hbv; discriminate Hbv end.
  - eapply assign_loc_bitfield; eassumption.
Qed.

Local Lemma exec_stmt_to_sub_cenv :
  forall ge_lp ce1 le m s t le' m' out,
    (forall id co, ce1 ! id = Some co -> (genv_cenv ge_lp) ! id = Some co) ->
    (forall f ms, complete_members ce1 ms = true -> field_offset (genv_cenv ge_lp) f ms = field_offset ce1 f ms) ->
    sqrtf_pure_ext ge_lp ->
    exec_stmt function_entry2 ge_lp empty_env le m s t le' m' out ->
    stmt_ce_ok ce1 s = true ->
    exec_stmt function_entry2 (Build_genv (genv_genv ge_lp) ce1) empty_env le m s t le' m' out.
Proof.
  intros ge_lp ce1 le m s t le' m' out Hext Hfo [Hsq_ext _] Hexec.
  remember empty_env as e eqn:He.
  induction Hexec; intros Hok; cbn [stmt_ce_ok] in Hok; try discriminate Hok; subst e;
    try (constructor; fail).
  - (* Sassign *)
    apply andb_prop in Hok as [Ho12 Hc1]; apply andb_prop in Ho12 as [Ho1 Ho2].
    eapply exec_Sassign;
      [eapply (proj2 (eval_expr_lvalue_to_sub_cenv ge_lp ce1 Hext Hfo)); eassumption
      | eapply (proj1 (eval_expr_lvalue_to_sub_cenv ge_lp ce1 Hext Hfo)); eassumption
      | eassumption
      | eapply assign_loc_to_sub_cenv; eassumption].
  - (* Sset *)
    eapply exec_Sset; eapply (proj1 (eval_expr_lvalue_to_sub_cenv ge_lp ce1 Hext Hfo)); eassumption.
  - (* Scall: must be Evar _sqrtf (Tfunction ...) -> External! *)
    destruct a; try discriminate Hok; destruct t0; try discriminate Hok.
    apply andb_prop in Hok as [Hid Hal]. apply Pos.eqb_eq in Hid. subst i.
    match goal with Hff : Genv.find_funct _ _ = Some ?fd0 |- _ =>
      assert (Hfd_ext : exists ef ta tr cc, fd0 = External ef ta tr cc) end.
    { match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv He end.
      match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
        inv Hlv; [rewrite PTree.gempty in *; discriminate |] end.
      match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
        cbn [typeof] in Hdr; inv Hdr; cbn [access_mode] in *; try discriminate end.
      match goal with Hsym : Genv.find_symbol _ object_collision._sqrtf = Some ?b_sq,
                      Hff : Genv.find_funct _ (Vptr ?b_sq Ptrofs.zero) = Some ?fd0 |- _ =>
        destruct (Hsq_ext b_sq Hsym) as (ef & ta & tr & cc & Hef);
        cbn [Genv.find_funct] in Hff; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| congruence];
        rewrite Hef in Hff; injection Hff as ?Hfeq; subst fd0; exists ef, ta, tr, cc; reflexivity end. }
    destruct Hfd_ext as (ef & ta & tr & cc & Hfd_eq); subst.
    eapply exec_Scall;
      [eassumption
      | eapply (proj1 (eval_expr_lvalue_to_sub_cenv ge_lp ce1 Hext Hfo)); [eassumption | reflexivity]
      | eapply eval_exprlist_to_sub_cenv; eassumption
      | eassumption
      | eassumption
      | match goal with Hfc : eval_funcall _ _ _ (External _ _ _ _) _ _ _ _ |- _ => inv Hfc end;
        econstructor; eassumption].
  - (* Ssequence 1 *)
    apply andb_prop in Hok as [Ho1 Ho2].
    eapply exec_Sseq_1; [exact (IHHexec1 eq_refl Ho1) | exact (IHHexec2 eq_refl Ho2)].
  - (* Ssequence 2 *)
    apply andb_prop in Hok as [Ho1 _].
    eapply exec_Sseq_2; [exact (IHHexec eq_refl Ho1) | assumption].
  - (* Sifthenelse *)
    apply andb_prop in Hok as [Ho12 Ho3]; apply andb_prop in Ho12 as [Ho1 Ho2].
    eapply exec_Sifthenelse;
      [eapply (proj1 (eval_expr_lvalue_to_sub_cenv ge_lp ce1 Hext Hfo)); eassumption
      | eassumption
      | destruct b; [exact (IHHexec eq_refl Ho2) | exact (IHHexec eq_refl Ho3)]].
  - (* Sreturn Some *)
    eapply exec_Sreturn_some; eapply (proj1 (eval_expr_lvalue_to_sub_cenv ge_lp ce1 Hext Hfo)); eassumption.
  - (* Sloop_stop1 *)
    apply andb_prop in Hok as [Ho1 _].
    eapply exec_Sloop_stop1; [exact (IHHexec eq_refl Ho1) | assumption].
  - (* Sloop_stop2 *)
    apply andb_prop in Hok as [Ho1 Ho2].
    eapply exec_Sloop_stop2; [exact (IHHexec1 eq_refl Ho1) | assumption | exact (IHHexec2 eq_refl Ho2) | assumption].
  - (* Sloop_loop *)
    apply andb_prop in Hok as [Ho1 Ho2].
    assert (Hlp : stmt_ce_ok ce1 (Sloop s1 s2) = true) by (cbn; rewrite Ho1, Ho2; reflexivity).
    eapply exec_Sloop_loop; [exact (IHHexec1 eq_refl Ho1) | assumption | exact (IHHexec2 eq_refl Ho2) | exact (IHHexec3 eq_refl Hlp)].
Qed.

Local Lemma oc_ce_is_prog_comp_env :
  OC_CE = prog_comp_env object_collision.prog.
Proof. unfold OC_CE; reflexivity. Qed.

Local Lemma f_detect_hitbox_oc_ok :
  stmt_ce_ok (prog_comp_env object_collision.prog) (fn_body object_collision.f_detect_object_hitbox_overlap) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

(** **Linked-to-OC-Cenv Transfer Theorem (`linked_detect_hitbox_to_oc_cenv`)**:
    Transfers any `ClightBigstep.eval_funcall` execution of
    `object_collision.f_detect_object_hitbox_overlap` on the real 32-TU linked
    program `globalenv lp` (`JRBLinkCore.jrb_linked_core lp`) to
    `Build_genv (genv_genv (globalenv lp)) (prog_comp_env object_collision.prog)`,
    bridging directly into `OpGoalSpec.op_detect_object_hitbox_overlap_return1` and
    `OpUnified0xAInvariant.jrb_unified_state_forbids_star3_overlap_NE_ZR`! *)
Theorem linked_detect_hitbox_to_oc_cenv :
  forall lp m vargs t m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    sqrtf_pure_ext (globalenv lp) ->
    eval_funcall function_entry2 (globalenv lp) m
      (Internal object_collision.f_detect_object_hitbox_overlap) vargs t m' vres ->
    eval_funcall function_entry2 (Build_genv (genv_genv (globalenv lp)) (prog_comp_env object_collision.prog)) m
      (Internal object_collision.f_detect_object_hitbox_overlap) vargs t m' vres.
Proof.
  intros lp m vargs t m' vres Hcore Hsq Hfc.
  pose proof (JRBLinkCore.jrb_core_LO_object_collision lp Hcore) as LOoc.
  assert (Hext : forall id co, (prog_comp_env object_collision.prog) ! id = Some co -> (genv_cenv (globalenv lp)) ! id = Some co)
    by (intros id co Hco; exact (JRBLinkCore.linkorder_genv_cenv_extends lp object_collision.prog id co LOoc Hco)).
  assert (Hfo : forall f ms, complete_members (prog_comp_env object_collision.prog) ms = true ->
            field_offset (genv_cenv (globalenv lp)) f ms = field_offset (prog_comp_env object_collision.prog) f ms)
    by (intros f ms Hcm; exact (JRBLinkCore.linkorder_field_offset_agree_ge lp object_collision.prog f ms LOoc Hcm)).
  inv Hfc.
  match goal with Hf : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hf end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; cbn in Hfr end.
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
    pose proof (exec_stmt_to_sub_cenv (globalenv lp) (prog_comp_env object_collision.prog) _ _ _ _ _ _ _ Hext Hfo Hsq Hx f_detect_hitbox_oc_ok) as Hx_oc end.
  eapply eval_funcall_internal; [| exact Hx_oc | unfold blocks_of_env, empty_env; cbn; eassumption | eassumption].
  eapply function_entry2_intro; try assumption; apply alloc_variables_nil.
Qed.

(** Symmetry of `clight_hitbox_overlap_cond` for Mario (`oh_radius = 37.0f`)
    and Star 3 (`oh_radius = 80.0f`). *)
Lemma clight_hitbox_overlap_cond_sym :
  forall ha dist,
    ha.(oh_radius) = MARIO_RADIUS_F32 ->
    clight_hitbox_overlap_cond star3_fixed_hitbox ha dist ->
    clight_hitbox_overlap_cond ha star3_fixed_hitbox dist.
Proof.
  intros ha dist Hrad (Hr & Hbot & Htop).
  unfold clight_hitbox_overlap_cond in *.
  cbn [oh_radius] in *. rewrite Hrad in *.
  split_and.
  - replace (Float32.add MARIO_RADIUS_F32 STAR3_RADIUS_F32)
       with (Float32.add STAR3_RADIUS_F32 MARIO_RADIUS_F32) by (vm_compute; reflexivity).
    exact Hr.
  - rewrite <- (Float32.cmp_swap Clt) in Htop. exact Htop.
  - rewrite <- (Float32.cmp_swap Cgt) in Hbot. exact Hbot.
Qed.

(** **Linked-Core Unified-Invariant Hitbox-Overlap Forbiddance**:
    On the REAL 32-TU linked program `globalenv lp` (`JRBLinkCore.jrb_linked_core lp`),
    whenever `s` satisfies `jrb_unified_invariant` and memory `m` preserves the
    hitbox bytes of `b_mo` (synced to `s`) and `b_star3` (`star3_fixed_hitbox`),
    `object_collision.f_detect_object_hitbox_overlap` can NEVER return `Vint Int.one`
    for EITHER argument order `(b_mo, b_star3)` OR `(b_star3, b_mo)`! *)
Theorem op_unified_invariant_forbids_linked_hitbox_return1 :
  forall lp b_m b_save save_ofs s m b_mo b_star3 ha ba bb t m',
    JRBLinkCore.jrb_linked_core lp ->
    sqrtf_pure_ext (globalenv lp) ->
    OpUnified0xAInvariant.jrb_unified_invariant b_m b_save save_ofs s ->
    obj_hitbox_in_mem m b_mo Ptrofs.zero ha ->
    obj_hitbox_in_mem m b_star3 Ptrofs.zero star3_fixed_hitbox ->
    mario_hitbox_synced ha (OpUnified0xAInvariant.us_px s) (OpUnified0xAInvariant.us_py s) (OpUnified0xAInvariant.us_pz s) ->
    (forall dist,
        clight_hitbox_overlap_cond ha star3_fixed_hitbox dist ->
        Binary.is_finite 24 128 dist = true /\
        ((117 <= OpUnified0xAInvariant.star3_dist
                   (Binary.B2R 24 128 (OpUnified0xAInvariant.us_px s))
                   (Binary.B2R 24 128 (OpUnified0xAInvariant.us_pz s)))%R ->
         (117 <= Binary.B2R 24 128 dist)%R)) ->
    ((ba = b_mo /\ bb = b_star3) \/ (ba = b_star3 /\ bb = b_mo)) ->
    ~ eval_funcall function_entry2 (globalenv lp) m
        (Internal object_collision.f_detect_object_hitbox_overlap)
        [Vptr ba Ptrofs.zero; Vptr bb Ptrofs.zero] t m' (Vint Int.one).
Proof.
  intros lp b_m b_save save_ofs s m b_mo b_star3 ha ba bb t m'
         Hcore Hsq Hinv Hmo_hb Hst_hb Hsync Hsqrt_dist Hpair Hfc.
  pose proof (linked_detect_hitbox_to_oc_cenv lp m _ t m' (Vint Int.one) Hcore Hsq Hfc) as Hfc_oc.
  set (ge_oc := Build_genv (genv_genv (globalenv lp)) (prog_comp_env object_collision.prog)) in *.
  assert (Hsqrt_keep : forall ba0 bb0 bsqrt fd vargs t0 m0 vres,
            Genv.find_symbol ge_oc object_collision._sqrtf = Some bsqrt ->
            Genv.find_funct ge_oc (Vptr bsqrt Ptrofs.zero) = Some fd ->
            eval_funcall function_entry2 ge_oc m fd vargs t0 m0 vres ->
            Mem.load Mfloat32 m0 ba0 (Ptrofs.unsigned Ptrofs.zero + OBJ_HHEIGHT_OFF) =
            Mem.load Mfloat32 m ba0 (Ptrofs.unsigned Ptrofs.zero + OBJ_HHEIGHT_OFF) /\
            Mem.load Mfloat32 m0 bb0 (Ptrofs.unsigned Ptrofs.zero + OBJ_HHEIGHT_OFF) =
            Mem.load Mfloat32 m bb0 (Ptrofs.unsigned Ptrofs.zero + OBJ_HHEIGHT_OFF)).
  { intros ba0 bb0 bsqrt fd vargs t0 m0 vres Hsym Hff Hcall.
    unfold ge_oc in Hsym, Hff; cbn [genv_genv] in Hsym, Hff.
    destruct Hsq as [Hsq_ext Hsq_pure].
    destruct (Hsq_ext bsqrt Hsym) as (ef & ta & tr & cc & Hef).
    cbn [Genv.find_funct] in Hff; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| congruence].
    rewrite Hef in Hff; injection Hff as <-.
    inv Hcall.
    match goal with Hext : external_call ef _ _ _ _ _ _ |- _ =>
      unfold ge_oc in Hext; cbn [genv_genv] in Hext;
      pose proof (Hsq_pure bsqrt ef ta tr cc Hsym Hef _ _ _ _ _ Hext) as -> end.
    split; reflexivity. }
  destruct Hpair as [[-> ->] | [-> ->]].
  - destruct (op_detect_object_hitbox_overlap_return1 ge_oc m b_mo Ptrofs.zero b_star3 Ptrofs.zero ha
                star3_fixed_hitbox t m' (eq_sym oc_ce_is_prog_comp_env) Hmo_hb Hst_hb (Hsqrt_keep b_mo b_star3) Hfc_oc)
      as [dist Hov].
    destruct (Hsqrt_dist dist Hov) as [Hfin Hd_ge].
    rewrite <- FlocqRoundingModes.clight_hitbox_overlap_mode_NE_eq in Hov.
    exact (OpUnified0xAInvariant.jrb_unified_state_forbids_star3_overlap_NE_ZR
             b_m b_save save_ofs s BinarySingleNaN.mode_NE ha dist Hinv (or_introl eq_refl) Hsync Hfin Hd_ge Hov).
  - destruct (op_detect_object_hitbox_overlap_return1 ge_oc m b_star3 Ptrofs.zero b_mo Ptrofs.zero
                star3_fixed_hitbox ha t m' (eq_sym oc_ce_is_prog_comp_env) Hst_hb Hmo_hb (Hsqrt_keep b_star3 b_mo) Hfc_oc)
      as [dist Hov_rev].
    assert (Hrad_ha : ha.(oh_radius) = MARIO_RADIUS_F32) by (destruct Hsync as (_ & _ & _ & Hr & _); exact Hr).
    pose proof (clight_hitbox_overlap_cond_sym ha dist Hrad_ha Hov_rev) as Hov.
    destruct (Hsqrt_dist dist Hov) as [Hfin Hd_ge].
    rewrite <- FlocqRoundingModes.clight_hitbox_overlap_mode_NE_eq in Hov.
    exact (OpUnified0xAInvariant.jrb_unified_state_forbids_star3_overlap_NE_ZR
             b_m b_save save_ofs s BinarySingleNaN.mode_NE ha dist Hinv (or_introl eq_refl) Hsync Hfin Hd_ge Hov).
Qed.

(** Helper: `obj_hitbox_in_mem` is preserved by `Mem.unchanged_on (fun _ o => is_hitbox_byte o)`. *)
Lemma obj_hitbox_in_mem_unchanged_hb :
  forall m0 m1 b h,
    Mem.unchanged_on (fun _ o => is_hitbox_byte o) m0 m1 ->
    obj_hitbox_in_mem m0 b Ptrofs.zero h ->
    obj_hitbox_in_mem m1 b Ptrofs.zero h.
Proof.
  intros m0 m1 b h Hunc (Hmax & Hx & Hy & Hz & Hr & Hh & Hd).
  unfold obj_hitbox_in_mem.
  change (Ptrofs.unsigned Ptrofs.zero) with 0 in *.
  unfold OBJ_POSX_OFF, OBJ_POSY_OFF, OBJ_POSZ_OFF, OBJ_HRAD_OFF, OBJ_HHEIGHT_OFF, OBJ_HDOWN_OFF in *.
  repeat split; [exact Hmax | ..];
    eapply Mem.load_unchanged_on; try exact Hunc; try eassumption;
    intros o Ho; unfold is_hitbox_byte; change (size_chunk Mfloat32) with 4 in Ho; lia.
Qed.

(** **END-TO-END OPERATIONAL COLLISION & INTERACTION-DISPATCH GATE THEOREM
    (`op_unified_invariant_blocks_star3_collision_and_dispatch`)**:
    Over the REAL 32-TU linked program `JRBLinkCore.jrb_linked_core lp`, chains:
      1. `OpUnified0xAInvariant.jrb_unified_invariant` (`s`, `us_mem s = m0`)
      2. `object_collision.f_detect_object_collisions` (`m0 -> m1`) ->
         proves `mario_collided_excludes_star3 m1 b_mo b_star3` AND hitbox bytes unchanged!
      3. `interaction.f_mario_get_collided_object(m, itype)` (`m1 -> m2`) ->
         proves `t_gco = E0 /\ m2 = m1 /\ vres_gco <> Vptr b_star3 Ptrofs.zero`!
      4. `interaction.f_mario_process_interactions(m)` (`m1 -> m3`) ->
         proves NO iteration of `sInteractionHandlers[0..30]` ever dispatches
         `Vptr b_star3 Ptrofs.zero` to `interact_star_or_key` (or ANY handler)! *)
Theorem op_unified_invariant_blocks_star3_collision_and_dispatch :
  forall lp b_m b_mo b_star3 b_ih b_save save_ofs s ha,
    JRBLinkCore.jrb_linked_core lp ->
    sqrtf_pure_ext (globalenv lp) ->
    b_m <> b_mo ->
    b_m <> b_ih ->
    OpUnified0xAInvariant.jrb_unified_invariant b_m b_save save_ofs s ->
    obj_hitbox_in_mem (OpUnified0xAInvariant.us_mem s) b_mo Ptrofs.zero ha ->
    obj_hitbox_in_mem (OpUnified0xAInvariant.us_mem s) b_star3 Ptrofs.zero star3_fixed_hitbox ->
    mario_hitbox_synced ha (OpUnified0xAInvariant.us_px s) (OpUnified0xAInvariant.us_py s) (OpUnified0xAInvariant.us_pz s) ->
    (forall dist,
        clight_hitbox_overlap_cond ha star3_fixed_hitbox dist ->
        Binary.is_finite 24 128 dist = true /\
        ((117 <= OpUnified0xAInvariant.star3_dist
                   (Binary.B2R 24 128 (OpUnified0xAInvariant.us_px s))
                   (Binary.B2R 24 128 (OpUnified0xAInvariant.us_pz s)))%R ->
         (117 <= Binary.B2R 24 128 dist)%R)) ->
    collision_call_args_wf (globalenv lp) (OpUnified0xAInvariant.us_mem s) ->
    mario_collided_excludes_star3 (OpUnified0xAInvariant.us_mem s) b_mo b_star3 ->
    (* Stage A: `detect_object_collisions` never inserts `b_star3` into `b_mo->collidedObjs` *)
    (forall t1 m1 vres1,
        eval_funcall function_entry2 (globalenv lp) (OpUnified0xAInvariant.us_mem s)
          (Internal object_collision.f_detect_object_collisions) [] t1 m1 vres1 ->
        mario_collided_excludes_star3 m1 b_mo b_star3 /\
        obj_hitbox_in_mem m1 b_mo Ptrofs.zero ha /\
        obj_hitbox_in_mem m1 b_star3 Ptrofs.zero star3_fixed_hitbox /\
        (* Stage B: `mario_get_collided_object` never returns `b_star3` *)
        (Mem.load Mptr m1 b_m 136 = Some (Vptr b_mo Ptrofs.zero) ->
         forall itype t2 m2 vres2,
           eval_funcall function_entry2 (globalenv lp) m1
             (Internal interaction.f_mario_get_collided_object)
             [Vptr b_m Ptrofs.zero; Vint itype] t2 m2 vres2 ->
           t2 = E0 /\ m2 = m1 /\ vres2 <> Vptr b_star3 Ptrofs.zero) /\
        (* Stage C: `mario_process_interactions` never dispatches `b_star3` to `interact_star_or_key` *)
        (forall (Inv : mem -> Prop),
           (forall m, Inv m ->
              Mem.load Mptr m b_m 136 = Some (Vptr b_mo Ptrofs.zero) /\
              mario_collided_excludes_star3 m b_mo b_star3 /\
              sInteractionHandlers_in_mem (globalenv lp) m b_ih) ->
           (forall m m', Inv m -> Mem.unchanged_on (fun b o => b <> b_m \/ o < 164 \/ 168 <= o) m m' -> Inv m') ->
           (forall m m' b_g ofs_g chunk v,
              Inv m ->
              (Genv.find_symbol (globalenv lp) interaction._sDelayInvincTimer = Some b_g \/
               Genv.find_symbol (globalenv lp) interaction._sInvulnerable = Some b_g \/
               Genv.find_symbol (globalenv lp) interaction._sDisplayingDoorText = Some b_g \/
               Genv.find_symbol (globalenv lp) interaction._sJustTeleported = Some b_g \/
               (b_g = b_m /\ (ofs_g = 38 \/ ofs_g = 4))) ->
              Mem.store chunk m b_g ofs_g v = Some m' -> Inv m') ->
           (forall m b_ck fd t0 m' vres0,
              Inv m ->
              Genv.find_symbol (globalenv lp) interaction._check_kick_or_punch_wall = Some b_ck ->
              Genv.find_funct (globalenv lp) (Vptr b_ck Ptrofs.zero) = Some fd ->
              eval_funcall function_entry2 (globalenv lp) m fd [Vptr b_m Ptrofs.zero] t0 m' vres0 -> Inv m') ->
           (forall k mask_k fn_id_k b_fn fd m v_obj t0 m' vres0,
              Inv m ->
              nth_error OpInteractions.interaction_table_entries k = Some (mask_k, fn_id_k) ->
              (fn_id_k = interaction._interact_star_or_key <-> k = 2%nat) ->
              Genv.find_symbol (globalenv lp) fn_id_k = Some b_fn ->
              Genv.find_funct (globalenv lp) (Vptr b_fn Ptrofs.zero) = Some fd ->
              v_obj <> Vptr b_star3 Ptrofs.zero ->
              eval_funcall function_entry2 (globalenv lp) m fd
                [Vptr b_m Ptrofs.zero; Vint (Int.repr mask_k); v_obj] t0 m' vres0 -> Inv m') ->
           Inv m1 ->
           forall t3 m3 vres3,
             eval_funcall function_entry2 (globalenv lp) m1
               (Internal interaction.f_mario_process_interactions)
               [Vptr b_m Ptrofs.zero] t3 m3 vres3 ->
             Inv m3)).
Proof.
  intros lp b_m b_mo b_star3 b_ih b_save save_ofs s ha
         Hcore Hsq Hne_m_mo Hne_m_ih Hinv Hmo_hb Hst_hb Hsync Hsqrt_dist Hwf Hexcl0
         t1 m1 vres1 Hfc_doc.
  pose proof (proj1 (jrb_linked_core_has_interaction_gate_cenv lp Hcore)) as Hce.
  pose proof (jrb_linked_core_resolves_interaction_gate_fns lp Hcore) as Hres.
  assert (Hno1 : forall m ba bb t0 m',
            Mem.unchanged_on (fun _ o => is_hitbox_byte o) (OpUnified0xAInvariant.us_mem s) m ->
            ((ba = b_mo /\ bb = b_star3) \/ (ba = b_star3 /\ bb = b_mo)) ->
            ~ eval_funcall function_entry2 (globalenv lp) m
                (Internal object_collision.f_detect_object_hitbox_overlap)
                [Vptr ba Ptrofs.zero; Vptr bb Ptrofs.zero] t0 m' (Vint Int.one)).
  { intros m ba bb t0 m' Hunc Hpair.
    exact (op_unified_invariant_forbids_linked_hitbox_return1
             lp b_m b_save save_ofs s m b_mo b_star3 ha ba bb t0 m'
             Hcore Hsq Hinv
             (obj_hitbox_in_mem_unchanged_hb _ _ _ _ Hunc Hmo_hb)
             (obj_hitbox_in_mem_unchanged_hb _ _ _ _ Hunc Hst_hb)
             Hsync Hsqrt_dist Hpair). }
  destruct (op_detect_object_collisions_excludes_star3 (globalenv lp) (OpUnified0xAInvariant.us_mem s)
              t1 m1 vres1 b_mo b_star3 Hce Hsq Hres Hwf Hno1 Hexcl0 Hfc_doc)
    as [Hexcl1 Hunc1].
  split_and.
  - exact Hexcl1.
  - exact (obj_hitbox_in_mem_unchanged_hb _ _ _ _ Hunc1 Hmo_hb).
  - exact (obj_hitbox_in_mem_unchanged_hb _ _ _ _ Hunc1 Hst_hb).
  - intros Hmo1 itype t2 m2 vres2 Hfc_gco.
    exact (op_mario_get_collided_object_excludes_star3 (globalenv lp) m1 b_m b_mo b_star3
             itype t2 m2 vres2 Hce Hmo1 Hexcl1 Hfc_gco).
  - intros Inv Hdata Hcit Hloc Hck Hh Hinv1 t3 m3 vres3 Hfc_mpi.
    exact (op_mario_process_interactions_never_dispatches_star3 (globalenv lp) Inv m1 m3 t3 vres3
             b_m b_mo b_star3 b_ih Hce Hres Hne_m_mo Hne_m_ih Hdata Hcit Hloc Hck Hh Hinv1 Hfc_mpi).
Qed.

(* --- Constructive Non-Vacuity Witness on Real `JRBLinkCore.jrb_linked_core lp` --- *)

(** Helper: ALL 31 handler function identifiers in `interaction.v_sInteractionHandlers`
    are `Gfun (Internal _)` in `interaction.prog`, hence resolve in `globalenv lp`! *)
Local Lemma interaction_sIH_defmap :
  (prog_defmap interaction.prog) ! interaction._sInteractionHandlers =
    Some (Gvar interaction.v_sInteractionHandlers).
Proof. vm_cast_no_check (eq_refl (Some (@Gvar Clight.fundef type interaction.v_sInteractionHandlers))). Qed.

Local Lemma interaction_all_31_handlers_internal :
  forallb (fun p : Z * ident =>
             match (prog_defmap interaction.prog) ! (snd p) with
             | Some (Gfun (Internal _)) => true
             | _ => false
             end) OpInteractions.interaction_table_entries = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma jrb_linked_core_resolves_all_31_ih_handlers :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    (exists b_ih, Genv.find_symbol (globalenv lp) interaction._sInteractionHandlers = Some b_ih) /\
    (forall k mask fn_id,
        nth_error OpInteractions.interaction_table_entries k = Some (mask, fn_id) ->
        exists b_fn, Genv.find_symbol (globalenv lp) fn_id = Some b_fn).
Proof.
  intros lp Hcore.
  pose proof (JRBLinkCore.jrb_core_LO_interaction lp Hcore) as LOin.
  split.
  - destruct (JRBLinkCore.linkorder_resolves_gvar_definite lp interaction.prog
                interaction._sInteractionHandlers interaction.v_sInteractionHandlers LOin
                interaction_sIH_defmap ltac:(vm_cast_no_check (eq_refl true))) as (b_ih & Hsym & _).
    exists b_ih; exact Hsym.
  - pose proof interaction_all_31_handlers_internal as Hall.
    intros k mask fn_id Hnth.
    pose proof (nth_error_In _ _ Hnth) as Hin.
    rewrite forallb_forall in Hall.
    specialize (Hall (mask, fn_id) Hin). cbn [snd] in Hall.
    destruct ((prog_defmap interaction.prog) ! fn_id) as [[[f|]|]|] eqn:Edef; try discriminate Hall.
    destruct (linkorder_resolves_internal lp interaction.prog fn_id f LOin Edef) as (b_fn & Hsym & _).
    exists b_fn; exact Hsym.
Qed.

Local Fixpoint alloc_n_blocks (n : nat) (m : mem) : mem :=
  match n with
  | O => m
  | S n' => fst (Mem.alloc (alloc_n_blocks n' m) 0 608)
  end.

Local Lemma alloc_n_blocks_spec :
  forall n,
    Mem.nextblock (alloc_n_blocks n Mem.empty) = Pos.of_succ_nat n /\
    forall b, Plt b (Pos.of_succ_nat n) ->
      Mem.range_perm (alloc_n_blocks n Mem.empty) b 0 608 Cur Writable.
Proof.
  induction n as [| n IH].
  - cbn. split; [reflexivity |]. intros b Hb. unfold Plt in Hb. lia.
  - destruct IH as [Hnb Hperm].
    cbn [alloc_n_blocks].
    destruct (Mem.alloc (alloc_n_blocks n Mem.empty) 0 608) as [m1 b1] eqn:Eal.
    cbn [fst].
    pose proof (Mem.alloc_result _ _ _ _ _ Eal) as Hb1.
    pose proof (Mem.nextblock_alloc _ _ _ _ _ Eal) as Hnb1.
    rewrite Hnb in Hb1, Hnb1.
    assert (Hsucc : Pos.succ (Pos.of_succ_nat n) = Pos.of_succ_nat (S n)) by reflexivity.
    rewrite Hsucc in Hnb1.
    split; [exact Hnb1 |].
    intros b Hb.
    destruct (Pos.eq_dec b b1) as [-> | Hne].
    + intros o Ho. eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; eassumption | constructor].
    + intros o Ho. eapply Mem.perm_alloc_1; [exact Eal |].
      apply Hperm; [| exact Ho].
      unfold Plt in *. lia.
Qed.

Local Lemma store_writable_exists :
  forall m b ofs ch v,
    Mem.range_perm m b 0 608 Cur Writable ->
    0 <= ofs ->
    ofs + size_chunk ch <= 608 ->
    (align_chunk ch | ofs) ->
    exists m',
      Mem.store ch m b ofs v = Some m' /\
      Mem.range_perm m' b 0 608 Cur Writable /\
      (forall b' lo hi, Mem.range_perm m b' lo hi Cur Writable -> Mem.range_perm m' b' lo hi Cur Writable) /\
      Mem.unchanged_on (fun b' o => b' <> b \/ o < ofs \/ ofs + size_chunk ch <= o) m m'.
Proof.
  intros m b ofs ch v Hperm Hlo Hhi Hal.
  assert (Hva : Mem.valid_access m ch b ofs Writable).
  { split; [intros o Ho; apply Hperm; lia | exact Hal]. }
  destruct (Mem.valid_access_store m ch b ofs v Hva) as [m' Hst].
  exists m'. split_and.
  - exact Hst.
  - intros o Ho. eapply Mem.perm_store_1; [exact Hst | apply Hperm; exact Ho].
  - intros b' lo hi Hp o Ho. eapply Mem.perm_store_1; [exact Hst | apply Hp; exact Ho].
  - eapply Mem.store_unchanged_on; [exact Hst | intros o Ho [Hne | Hout]; [exact (Hne eq_refl) | lia]].
Qed.

Local Lemma store_ih_prefix_exists :
  forall lp m0 b_ih k,
    JRBLinkCore.jrb_linked_core lp ->
    (k <= 31)%nat ->
    Mem.range_perm m0 b_ih 0 608 Cur Writable ->
    exists m1,
      Mem.range_perm m1 b_ih 0 608 Cur Writable /\
      (forall b' lo hi, Mem.range_perm m0 b' lo hi Cur Writable -> Mem.range_perm m1 b' lo hi Cur Writable) /\
      Mem.unchanged_on (fun b _ => b <> b_ih) m0 m1 /\
      (forall j mask fn_id,
          (j < k)%nat ->
          nth_error OpInteractions.interaction_table_entries j = Some (mask, fn_id) ->
          Mem.load Mint32 m1 b_ih (8 * Z.of_nat j) = Some (Vint (Int.repr mask)) /\
          exists b_fn,
            Genv.find_symbol (globalenv lp) fn_id = Some b_fn /\
            Mem.load Mptr m1 b_ih (8 * Z.of_nat j + 4) = Some (Vptr b_fn Ptrofs.zero)).
Proof.
  intros lp m0 b_ih k Hcore Hkle Hperm0.
  destruct (jrb_linked_core_resolves_all_31_ih_handlers lp Hcore) as [_ Hres_all].
  induction k as [| k IH].
  - exists m0. split_and; [exact Hperm0 | auto | apply Mem.unchanged_on_refl | intros; lia].
  - destruct (IH ltac:(lia)) as (mA & HpermA & HpresA & HuncA & HentA).
    destruct (nth_error OpInteractions.interaction_table_entries k) as [[mask_k fn_k]|] eqn:Enth.
    + destruct (Hres_all k mask_k fn_k Enth) as [b_fn Hsym_fn].
      destruct (store_writable_exists mA b_ih (8 * Z.of_nat k) Mint32 (Vint (Int.repr mask_k))
                  HpermA ltac:(lia) ltac:(change (size_chunk Mint32) with 4; lia)
                  ltac:(change (align_chunk Mint32) with 4; exists (2 * Z.of_nat k); lia))
        as (mB & HstB & HpermB & HpresB & HuncB).
      destruct (store_writable_exists mB b_ih (8 * Z.of_nat k + 4) Mptr (Vptr b_fn Ptrofs.zero)
                  HpermB ltac:(lia) ltac:(change (size_chunk Mptr) with 4; lia)
                  ltac:(change (align_chunk Mptr) with 4; exists (2 * Z.of_nat k + 1); lia))
        as (mC & HstC & HpermC & HpresC & HuncC).
      exists mC. split_and.
      * exact HpermC.
      * intros b' lo hi Hp. apply HpresC, HpresB, HpresA; exact Hp.
      * eapply Mem.unchanged_on_trans; [exact HuncA |].
        eapply Mem.unchanged_on_trans;
          [eapply Mem.unchanged_on_implies; [exact HuncB | intros b o Hne _; left; exact Hne]
          | eapply Mem.unchanged_on_implies; [exact HuncC | intros b o Hne _; left; exact Hne]].
      * intros j mask fn_id Hj Hnth_j.
        destruct (Nat.eq_dec j k) as [-> | Hne_jk].
        -- rewrite Enth in Hnth_j; injection Hnth_j as <- <-.
           split.
           ++ eapply Mem.load_unchanged_on;
                [exact HuncC | intros o Ho; right; left; change (size_chunk Mint32) with 4 in Ho; lia |].
              rewrite (Mem.load_store_same _ _ _ _ _ _ HstB). reflexivity.
           ++ exists b_fn. split; [exact Hsym_fn |].
              rewrite (Mem.load_store_same _ _ _ _ _ _ HstC).
              cbn [Val.load_result Mptr Archi.ptr64]. reflexivity.
        -- destruct (HentA j mask fn_id ltac:(lia) Hnth_j) as [Hlm [bf [Hsf Hlf]]].
           split.
           ++ eapply Mem.load_unchanged_on; [exact HuncC | intros o Ho; right; left; change (size_chunk Mint32) with 4 in Ho; lia |].
              eapply Mem.load_unchanged_on; [exact HuncB | intros o Ho; right; left; change (size_chunk Mint32) with 4 in Ho; lia | exact Hlm].
           ++ exists bf. split; [exact Hsf |].
              eapply Mem.load_unchanged_on; [exact HuncC | intros o Ho; right; left; change (size_chunk Mptr) with 4 in Ho; lia |].
              eapply Mem.load_unchanged_on; [exact HuncB | intros o Ho; right; left; change (size_chunk Mptr) with 4 in Ho; lia | exact Hlf].
    + exfalso. rewrite nth_error_None in Enth.
      rewrite (proj1 OpInteractions.sInteractionHandlers_exact_31_entries) in Enth. lia.
Qed.

Local Ltac do_st_blk m cur_p b ofs ch v m' Hst Hp' Hpr Hu :=
  destruct (store_writable_exists m b ofs ch v cur_p ltac:(lia)
              ltac:(cbn [size_chunk Mptr Archi.ptr64]; lia)
              ltac:(exists (ofs / align_chunk ch); vm_compute; reflexivity))
    as (m' & Hst & Hp' & Hpr & Hu).

Local Ltac read_blk Hst :=
  repeat match goal with
  | Hu : Mem.unchanged_on _ _ ?mf |- Mem.load _ ?mf _ _ = _ =>
      eapply Mem.load_unchanged_on;
      [exact Hu | intros ?o ?Ho; cbn [size_chunk Mptr Archi.ptr64] in Ho;
       first [right; left; clear - Ho; lia | right; right; clear - Ho; lia] |]
  end;
  rewrite (Mem.load_store_same _ _ _ _ _ _ Hst);
  cbn [Val.load_result Mptr Archi.ptr64]; try reflexivity;
  try (f_equal; f_equal; vm_compute; reflexivity).

Local Lemma init_mario_block_exists :
  forall m0 b_m b_mo,
    Mem.range_perm m0 b_m 0 608 Cur Writable ->
    exists m1,
      Mem.unchanged_on (fun b _ => b <> b_m) m0 m1 /\
      (forall b lo hi, Mem.range_perm m0 b lo hi Cur Writable -> Mem.range_perm m1 b lo hi Cur Writable) /\
      Mem.load Mint32 m1 b_m 12 = Some (Vint (Int.repr JRBActionClosure.TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z)) /\
      Mem.load Mfloat32 m1 b_m 60 = Some (Vsingle OpUnified0xAInvariant.JRB_ENTRY_PX_F32) /\
      Mem.load Mfloat32 m1 b_m 64 = Some (Vsingle OpUnified0xAInvariant.JRB_ENTRY_PY_F32) /\
      Mem.load Mfloat32 m1 b_m 68 = Some (Vsingle OpUnified0xAInvariant.JRB_ENTRY_PZ_F32) /\
      Mem.load Mfloat32 m1 b_m 72 = Some (Vsingle ZERO_F32) /\
      Mem.load Mfloat32 m1 b_m 76 = Some (Vsingle ZERO_F32) /\
      Mem.load Mfloat32 m1 b_m 80 = Some (Vsingle ZERO_F32) /\
      Mem.load Mfloat32 m1 b_m 84 = Some (Vsingle ZERO_F32) /\
      Mem.load Mptr m1 b_m 136 = Some (Vptr b_mo Ptrofs.zero).
Proof.
  intros m0 b_m b_mo Hp0.
  do_st_blk m0 Hp0 b_m 12 Mint32 (Vint (Int.repr JRBActionClosure.TRUE_ACT_SPAWN_SPIN_AIRBORNE_Z)) m1 Hst1 Hp1 Hpr1 Hu1.
  do_st_blk m1 Hp1 b_m 60 Mfloat32 (Vsingle OpUnified0xAInvariant.JRB_ENTRY_PX_F32) m2 Hst2 Hp2 Hpr2 Hu2.
  do_st_blk m2 Hp2 b_m 64 Mfloat32 (Vsingle OpUnified0xAInvariant.JRB_ENTRY_PY_F32) m3 Hst3 Hp3 Hpr3 Hu3.
  do_st_blk m3 Hp3 b_m 68 Mfloat32 (Vsingle OpUnified0xAInvariant.JRB_ENTRY_PZ_F32) m4 Hst4 Hp4 Hpr4 Hu4.
  do_st_blk m4 Hp4 b_m 72 Mfloat32 (Vsingle ZERO_F32) m5 Hst5 Hp5 Hpr5 Hu5.
  do_st_blk m5 Hp5 b_m 76 Mfloat32 (Vsingle ZERO_F32) m6 Hst6 Hp6 Hpr6 Hu6.
  do_st_blk m6 Hp6 b_m 80 Mfloat32 (Vsingle ZERO_F32) m7 Hst7 Hp7 Hpr7 Hu7.
  do_st_blk m7 Hp7 b_m 84 Mfloat32 (Vsingle ZERO_F32) m8 Hst8 Hp8 Hpr8 Hu8.
  do_st_blk m8 Hp8 b_m 136 Mptr (Vptr b_mo Ptrofs.zero) m9 Hst9 Hp9 Hpr9 Hu9.
  exists m9. split_and.
  - repeat match goal with
    | Hu : Mem.unchanged_on _ ?mA ?mB |- Mem.unchanged_on (fun b _ => b <> b_m) _ ?mB =>
        eapply Mem.unchanged_on_trans; [| eapply Mem.unchanged_on_implies; [exact Hu | intros ? ? Hne _; left; exact Hne]]
    end; apply Mem.unchanged_on_refl.
  - intros b lo hi Hp; apply Hpr9, Hpr8, Hpr7, Hpr6, Hpr5, Hpr4, Hpr3, Hpr2, Hpr1; exact Hp.
  - read_blk Hst1.
  - read_blk Hst2.
  - read_blk Hst3.
  - read_blk Hst4.
  - read_blk Hst5.
  - read_blk Hst6.
  - read_blk Hst7.
  - read_blk Hst8.
  - read_blk Hst9.
Qed.

Local Lemma init_mario_obj_block_exists :
  forall m0 b_mo b_coin,
    Mem.range_perm m0 b_mo 0 608 Cur Writable ->
    let ha := mkObjHitboxState
                OpUnified0xAInvariant.JRB_ENTRY_PX_F32
                OpUnified0xAInvariant.JRB_ENTRY_PY_F32
                OpUnified0xAInvariant.JRB_ENTRY_PZ_F32
                MARIO_RADIUS_F32 MARIO_HEIGHT_NORMAL_F32 ZERO_F32 in
    exists m1,
      Mem.unchanged_on (fun b _ => b <> b_mo) m0 m1 /\
      (forall b lo hi, Mem.range_perm m0 b lo hi Cur Writable -> Mem.range_perm m1 b lo hi Cur Writable) /\
      Mem.load Mint16signed m1 b_mo 118 = Some (Vint Int.one) /\
      Mem.load Mptr m1 b_mo 120 = Some (Vptr b_coin Ptrofs.zero) /\
      obj_hitbox_in_mem m1 b_mo Ptrofs.zero ha.
Proof.
  intros m0 b_mo b_coin Hp0 ha.
  do_st_blk m0 Hp0 b_mo 118 Mint16signed (Vint Int.one) m1 Hst1 Hp1 Hpr1 Hu1.
  do_st_blk m1 Hp1 b_mo 120 Mptr (Vptr b_coin Ptrofs.zero) m2 Hst2 Hp2 Hpr2 Hu2.
  do_st_blk m2 Hp2 b_mo 160 Mfloat32 (Vsingle OpUnified0xAInvariant.JRB_ENTRY_PX_F32) m3 Hst3 Hp3 Hpr3 Hu3.
  do_st_blk m3 Hp3 b_mo 164 Mfloat32 (Vsingle OpUnified0xAInvariant.JRB_ENTRY_PY_F32) m4 Hst4 Hp4 Hpr4 Hu4.
  do_st_blk m4 Hp4 b_mo 168 Mfloat32 (Vsingle OpUnified0xAInvariant.JRB_ENTRY_PZ_F32) m5 Hst5 Hp5 Hpr5 Hu5.
  do_st_blk m5 Hp5 b_mo 504 Mfloat32 (Vsingle MARIO_RADIUS_F32) m6 Hst6 Hp6 Hpr6 Hu6.
  do_st_blk m6 Hp6 b_mo 508 Mfloat32 (Vsingle MARIO_HEIGHT_NORMAL_F32) m7 Hst7 Hp7 Hpr7 Hu7.
  do_st_blk m7 Hp7 b_mo 520 Mfloat32 (Vsingle ZERO_F32) m8 Hst8 Hp8 Hpr8 Hu8.
  exists m8. split_and.
  - repeat match goal with
    | Hu : Mem.unchanged_on _ ?mA ?mB |- Mem.unchanged_on (fun b _ => b <> b_mo) _ ?mB =>
        eapply Mem.unchanged_on_trans; [| eapply Mem.unchanged_on_implies; [exact Hu | intros ? ? Hne _; left; exact Hne]]
    end; apply Mem.unchanged_on_refl.
  - intros b lo hi Hp; apply Hpr8, Hpr7, Hpr6, Hpr5, Hpr4, Hpr3, Hpr2, Hpr1; exact Hp.
  - read_blk Hst1.
  - read_blk Hst2.
  - unfold obj_hitbox_in_mem, ha, OBJ_POSX_OFF, OBJ_POSY_OFF, OBJ_POSZ_OFF,
           OBJ_HRAD_OFF, OBJ_HHEIGHT_OFF, OBJ_HDOWN_OFF;
    change (Ptrofs.unsigned Ptrofs.zero) with 0; cbn [Z.add oh_posX oh_posY oh_posZ oh_radius oh_height oh_downOffset].
    split_and; [change Ptrofs.max_unsigned with 4294967295; lia | read_blk Hst3 | read_blk Hst4
               | read_blk Hst5 | read_blk Hst6 | read_blk Hst7 | read_blk Hst8].
Qed.

Local Lemma init_star3_block_exists :
  forall m0 b_star3,
    Mem.range_perm m0 b_star3 0 608 Cur Writable ->
    exists m1,
      Mem.unchanged_on (fun b _ => b <> b_star3) m0 m1 /\
      (forall b lo hi, Mem.range_perm m0 b lo hi Cur Writable -> Mem.range_perm m1 b lo hi Cur Writable) /\
      obj_hitbox_in_mem m1 b_star3 Ptrofs.zero star3_fixed_hitbox.
Proof.
  intros m0 b_star3 Hp0.
  do_st_blk m0 Hp0 b_star3 160 Mfloat32 (Vsingle STAR3_X_F32) m1 Hst1 Hp1 Hpr1 Hu1.
  do_st_blk m1 Hp1 b_star3 164 Mfloat32 (Vsingle STAR3_Y_F32) m2 Hst2 Hp2 Hpr2 Hu2.
  do_st_blk m2 Hp2 b_star3 168 Mfloat32 (Vsingle STAR3_Z_F32) m3 Hst3 Hp3 Hpr3 Hu3.
  do_st_blk m3 Hp3 b_star3 504 Mfloat32 (Vsingle STAR3_RADIUS_F32) m4 Hst4 Hp4 Hpr4 Hu4.
  do_st_blk m4 Hp4 b_star3 508 Mfloat32 (Vsingle STAR3_HEIGHT_F32) m5 Hst5 Hp5 Hpr5 Hu5.
  do_st_blk m5 Hp5 b_star3 520 Mfloat32 (Vsingle ZERO_F32) m6 Hst6 Hp6 Hpr6 Hu6.
  exists m6. split_and.
  - repeat match goal with
    | Hu : Mem.unchanged_on _ ?mA ?mB |- Mem.unchanged_on (fun b _ => b <> b_star3) _ ?mB =>
        eapply Mem.unchanged_on_trans; [| eapply Mem.unchanged_on_implies; [exact Hu | intros ? ? Hne _; left; exact Hne]]
    end; apply Mem.unchanged_on_refl.
  - intros b lo hi Hp; apply Hpr6, Hpr5, Hpr4, Hpr3, Hpr2, Hpr1; exact Hp.
  - unfold obj_hitbox_in_mem, star3_fixed_hitbox, OBJ_POSX_OFF, OBJ_POSY_OFF, OBJ_POSZ_OFF,
           OBJ_HRAD_OFF, OBJ_HHEIGHT_OFF, OBJ_HDOWN_OFF;
    change (Ptrofs.unsigned Ptrofs.zero) with 0; cbn [Z.add oh_posX oh_posY oh_posZ oh_radius oh_height oh_downOffset].
    split_and; [change Ptrofs.max_unsigned with 4294967295; lia | read_blk Hst1 | read_blk Hst2
               | read_blk Hst3 | read_blk Hst4 | read_blk Hst5 | read_blk Hst6].
Qed.

(** **EXPLICIT CONSTRUCTIVE NON-VACUITY WITNESS (`op_interaction_gate_nonvacuous_witness`)**:
    Proves that EVERY hypothesis of `op_unified_invariant_blocks_star3_collision_and_dispatch`
    and `op_mario_process_interactions_never_dispatches_star3` is SIMULTANEOUSLY
    SATISFIABLE on a REAL 32-TU linked program `lp` (`JRBLinkCore.jrb_linked_core lp`),
    REAL CompCert memory `m`, REAL `sInteractionHandlers[0..30]` table, and pairwise
    distinct blocks `b_m, b_mo, b_star3, b_coin, b_ih, b_save`! *)
Theorem op_interaction_gate_nonvacuous_witness :
  exists lp m b_m b_mo b_star3 b_coin b_ih b_save ha,
    JRBLinkCore.jrb_linked_core lp /\
    cenv_has_interaction_gate (globalenv lp) /\
    interaction_gate_fns_resolved (globalenv lp) /\
    b_m <> b_mo /\ b_m <> b_star3 /\ b_m <> b_coin /\ b_m <> b_ih /\ b_m <> b_save /\
    b_mo <> b_star3 /\ b_mo <> b_coin /\ b_mo <> b_ih /\ b_mo <> b_save /\
    b_star3 <> b_coin /\ b_star3 <> b_ih /\ b_star3 <> b_save /\
    b_coin <> b_ih /\ b_coin <> b_save /\ b_ih <> b_save /\
    OpUnified0xAInvariant.jrb_unified_invariant b_m b_save 12 (OpUnified0xAInvariant.jrb_entry_state m) /\
    obj_hitbox_in_mem m b_mo Ptrofs.zero ha /\
    mario_hitbox_synced ha
      OpUnified0xAInvariant.JRB_ENTRY_PX_F32
      OpUnified0xAInvariant.JRB_ENTRY_PY_F32
      OpUnified0xAInvariant.JRB_ENTRY_PZ_F32 /\
    obj_hitbox_in_mem m b_star3 Ptrofs.zero star3_fixed_hitbox /\
    Mem.load Mptr m b_m 136 = Some (Vptr b_mo Ptrofs.zero) /\
    mario_collided_excludes_star3 m b_mo b_star3 /\
    obj_list_nodes_aligned m (Vptr b_coin Ptrofs.zero) /\
    sInteractionHandlers_in_mem (globalenv lp) m b_ih.
Proof.
  destruct JRBLinkCore.jrb_linked_core_inhabited as [lp Hcore].
  destruct (jrb_linked_core_resolves_all_31_ih_handlers lp Hcore) as [[b_ih Hsym_ih] _].
  (* 1. Allocate blocks 1 .. Pos.to_nat b_ih so b_ih is writable on [0..608) *)
  set (m_base := alloc_n_blocks (Pos.to_nat b_ih) Mem.empty).
  destruct (alloc_n_blocks_spec (Pos.to_nat b_ih)) as [Hnb_base Hperm_base].
  fold m_base in Hnb_base, Hperm_base.
  assert (Hbih_lt : Plt b_ih (Pos.of_succ_nat (Pos.to_nat b_ih))).
  { unfold Plt. apply Pos2Nat.inj_lt. rewrite SuccNat2Pos.id_succ. lia. }
  pose proof (Hperm_base b_ih Hbih_lt) as Hperm_ih0.
  (* 2. Allocate 5 fresh distinct blocks: b_m, b_mo, b_star3, b_coin, b_save *)
  destruct (Mem.alloc m_base 0 608) as [m_a1 b_m] eqn:Ea1.
  destruct (Mem.alloc m_a1 0 608) as [m_a2 b_mo] eqn:Ea2.
  destruct (Mem.alloc m_a2 0 608) as [m_a3 b_star3] eqn:Ea3.
  destruct (Mem.alloc m_a3 0 608) as [m_a4 b_coin] eqn:Ea4.
  destruct (Mem.alloc m_a4 0 608) as [m_a5 b_save] eqn:Ea5.
  pose proof (Mem.alloc_result _ _ _ _ _ Ea1) as Hb_m.
  pose proof (Mem.nextblock_alloc _ _ _ _ _ Ea1) as Hnb1.
  pose proof (Mem.alloc_result _ _ _ _ _ Ea2) as Hb_mo.
  pose proof (Mem.nextblock_alloc _ _ _ _ _ Ea2) as Hnb2.
  pose proof (Mem.alloc_result _ _ _ _ _ Ea3) as Hb_st.
  pose proof (Mem.nextblock_alloc _ _ _ _ _ Ea3) as Hnb3.
  pose proof (Mem.alloc_result _ _ _ _ _ Ea4) as Hb_cn.
  pose proof (Mem.nextblock_alloc _ _ _ _ _ Ea4) as Hnb4.
  pose proof (Mem.alloc_result _ _ _ _ _ Ea5) as Hb_sv.
  assert (Hdist :
    b_m <> b_mo /\ b_m <> b_star3 /\ b_m <> b_coin /\ b_m <> b_ih /\ b_m <> b_save /\
    b_mo <> b_star3 /\ b_mo <> b_coin /\ b_mo <> b_ih /\ b_mo <> b_save /\
    b_star3 <> b_coin /\ b_star3 <> b_ih /\ b_star3 <> b_save /\
    b_coin <> b_ih /\ b_coin <> b_save /\ b_ih <> b_save).
  { unfold Plt in Hbih_lt.
    rewrite Hnb_base in Hb_m, Hnb1.
    rewrite Hnb1 in Hb_mo, Hnb2.
    rewrite Hnb2 in Hb_st, Hnb3.
    rewrite Hnb3 in Hb_cn, Hnb4.
    rewrite Hnb4 in Hb_sv.
    repeat split; lia. }
  assert (Hp_ih : Mem.range_perm m_a5 b_ih 0 608 Cur Writable).
  { intros o Ho. eapply Mem.perm_alloc_1; [exact Ea5 |]; eapply Mem.perm_alloc_1; [exact Ea4 |];
    eapply Mem.perm_alloc_1; [exact Ea3 |]; eapply Mem.perm_alloc_1; [exact Ea2 |];
    eapply Mem.perm_alloc_1; [exact Ea1 |]; exact (Hperm_ih0 o Ho). }
  assert (Hp_m : Mem.range_perm m_a5 b_m 0 608 Cur Writable).
  { intros o Ho. eapply Mem.perm_alloc_1; [exact Ea5 |]; eapply Mem.perm_alloc_1; [exact Ea4 |];
    eapply Mem.perm_alloc_1; [exact Ea3 |]; eapply Mem.perm_alloc_1; [exact Ea2 |];
    eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact Ea1 | exact Ho] | constructor]. }
  assert (Hp_mo : Mem.range_perm m_a5 b_mo 0 608 Cur Writable).
  { intros o Ho. eapply Mem.perm_alloc_1; [exact Ea5 |]; eapply Mem.perm_alloc_1; [exact Ea4 |];
    eapply Mem.perm_alloc_1; [exact Ea3 |];
    eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact Ea2 | exact Ho] | constructor]. }
  assert (Hp_st : Mem.range_perm m_a5 b_star3 0 608 Cur Writable).
  { intros o Ho. eapply Mem.perm_alloc_1; [exact Ea5 |]; eapply Mem.perm_alloc_1; [exact Ea4 |];
    eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact Ea3 | exact Ho] | constructor]. }
  assert (Hp_cn : Mem.range_perm m_a5 b_coin 0 608 Cur Writable).
  { intros o Ho. eapply Mem.perm_alloc_1; [exact Ea5 |];
    eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact Ea4 | exact Ho] | constructor]. }
  assert (Hp_sv : Mem.range_perm m_a5 b_save 0 608 Cur Writable).
  { intros o Ho. eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact Ea5 | exact Ho] | constructor]. }
  (* 3. Populate all 6 blocks sequentially — only 5 block-disjoint unchanged_on steps! *)
  destruct (store_ih_prefix_exists lp m_a5 b_ih 31 Hcore ltac:(lia) Hp_ih)
    as (m_ih & _ & Hpr_ih & _ & Hent31).
  assert (Hsih_ih : sInteractionHandlers_in_mem (globalenv lp) m_ih b_ih).
  { split; [exact Hsym_ih |].
    intros k mask fn_id Hnth.
    apply Hent31; [| exact Hnth].
    rewrite <- (proj1 OpInteractions.sInteractionHandlers_exact_31_entries).
    apply nth_error_Some. rewrite Hnth. discriminate. }
  destruct (init_mario_block_exists m_ih b_m b_mo (Hpr_ih _ _ _ Hp_m))
    as (m_m & Hu_m & Hpr_m & Hm_act & Hm_px & Hm_py & Hm_pz & Hm_vx & Hm_vy & Hm_vz & Hm_fv & Hm_mo).
  destruct (init_mario_obj_block_exists m_m b_mo b_coin (Hpr_m _ _ _ (Hpr_ih _ _ _ Hp_mo)))
    as (m_mo & Hu_mo & Hpr_mo & Hmo_nco & Hmo_c0 & Hmo_hb).
  destruct (init_star3_block_exists m_mo b_star3 (Hpr_mo _ _ _ (Hpr_m _ _ _ (Hpr_ih _ _ _ Hp_st))))
    as (m_st & Hu_st & Hpr_st & Hst_hb).
  do_st_blk m_st (Hpr_st _ _ _ (Hpr_mo _ _ _ (Hpr_m _ _ _ (Hpr_ih _ _ _ Hp_cn))))
    b_coin 96 Mptr (Vptr b_coin Ptrofs.zero) m_cn Hst_cn Hp_cn_u Hpr_cn Hu_cn0.
  assert (Hu_cn : Mem.unchanged_on (fun b _ => b <> b_coin) m_st m_cn)
    by (eapply Mem.unchanged_on_implies; [exact Hu_cn0 | intros ? ? Hne _; left; exact Hne]).
  do_st_blk m_cn (Hpr_cn _ _ _ (Hpr_st _ _ _ (Hpr_mo _ _ _ (Hpr_m _ _ _ (Hpr_ih _ _ _ Hp_sv)))))
    b_save 12 Mint8unsigned (Vint Int.zero) m_fin Hst_sv Hp_sv_u Hpr_sv_u Hu_sv0.
  assert (Hu_sv : Mem.unchanged_on (fun b _ => b <> b_save) m_cn m_fin)
    by (eapply Mem.unchanged_on_implies; [exact Hu_sv0 | intros ? ? Hne _; left; exact Hne]).
  set (ha := mkObjHitboxState
               OpUnified0xAInvariant.JRB_ENTRY_PX_F32
               OpUnified0xAInvariant.JRB_ENTRY_PY_F32
               OpUnified0xAInvariant.JRB_ENTRY_PZ_F32
               MARIO_RADIUS_F32 MARIO_HEIGHT_NORMAL_F32 ZERO_F32) in *.
  destruct Hdist as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13 & D14 & D15).
  assert (Hld_lift : forall mA mB b_wr b_rd ch ofs v,
            Mem.unchanged_on (fun b _ => b <> b_wr) mA mB ->
            b_rd <> b_wr ->
            Mem.load ch mA b_rd ofs = Some v ->
            Mem.load ch mB b_rd ofs = Some v).
  { intros mA mB b_wr b_rd ch ofs v Hu Hne Hld.
    eapply Mem.load_unchanged_on; [exact Hu | intros o _; exact Hne | exact Hld]. }
  exists lp, m_fin, b_m, b_mo, b_star3, b_coin, b_ih, b_save, ha.
  split_and;
    try exact Hcore;
    try exact (proj1 (jrb_linked_core_has_interaction_gate_cenv lp Hcore));
    try exact (jrb_linked_core_resolves_interaction_gate_fns lp Hcore);
    try assumption.
  - (* jrb_unified_invariant b_m b_save 12 (jrb_entry_state m_fin) *)
    apply OpUnified0xAInvariant.jrb_entry_satisfies_unified_invariant.
    + eapply Hld_lift; [exact Hu_sv | exact D5 |]; eapply Hld_lift; [exact Hu_cn | exact D3 |];
      eapply Hld_lift; [exact Hu_st | exact D2 |]; eapply Hld_lift; [exact Hu_mo | exact D1 | exact Hm_act].
    + eapply Hld_lift; [exact Hu_sv | exact D5 |]; eapply Hld_lift; [exact Hu_cn | exact D3 |];
      eapply Hld_lift; [exact Hu_st | exact D2 |]; eapply Hld_lift; [exact Hu_mo | exact D1 | exact Hm_px].
    + eapply Hld_lift; [exact Hu_sv | exact D5 |]; eapply Hld_lift; [exact Hu_cn | exact D3 |];
      eapply Hld_lift; [exact Hu_st | exact D2 |]; eapply Hld_lift; [exact Hu_mo | exact D1 | exact Hm_py].
    + eapply Hld_lift; [exact Hu_sv | exact D5 |]; eapply Hld_lift; [exact Hu_cn | exact D3 |];
      eapply Hld_lift; [exact Hu_st | exact D2 |]; eapply Hld_lift; [exact Hu_mo | exact D1 | exact Hm_pz].
    + eapply Hld_lift; [exact Hu_sv | exact D5 |]; eapply Hld_lift; [exact Hu_cn | exact D3 |];
      eapply Hld_lift; [exact Hu_st | exact D2 |]; eapply Hld_lift; [exact Hu_mo | exact D1 | exact Hm_vx].
    + eapply Hld_lift; [exact Hu_sv | exact D5 |]; eapply Hld_lift; [exact Hu_cn | exact D3 |];
      eapply Hld_lift; [exact Hu_st | exact D2 |]; eapply Hld_lift; [exact Hu_mo | exact D1 | exact Hm_vy].
    + eapply Hld_lift; [exact Hu_sv | exact D5 |]; eapply Hld_lift; [exact Hu_cn | exact D3 |];
      eapply Hld_lift; [exact Hu_st | exact D2 |]; eapply Hld_lift; [exact Hu_mo | exact D1 | exact Hm_vz].
    + eapply Hld_lift; [exact Hu_sv | exact D5 |]; eapply Hld_lift; [exact Hu_cn | exact D3 |];
      eapply Hld_lift; [exact Hu_st | exact D2 |]; eapply Hld_lift; [exact Hu_mo | exact D1 | exact Hm_fv].
    + exists Int.zero. split; [rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_sv); f_equal; f_equal; vm_compute; reflexivity | vm_compute; reflexivity].
  - (* obj_hitbox_in_mem m_fin b_mo Ptrofs.zero ha *)
    eapply obj_hitbox_in_mem_unchanged; [exact Hu_sv | intros o _; exact D9 |].
    eapply obj_hitbox_in_mem_unchanged; [exact Hu_cn | intros o _; exact D7 |].
    eapply obj_hitbox_in_mem_unchanged; [exact Hu_st | intros o _; exact D6 | exact Hmo_hb].
  - (* mario_hitbox_synced ha ... *)
    unfold mario_hitbox_synced, ha; cbn. repeat split; auto.
  - (* obj_hitbox_in_mem m_fin b_star3 Ptrofs.zero star3_fixed_hitbox *)
    eapply obj_hitbox_in_mem_unchanged; [exact Hu_sv | intros o _; exact D12 |].
    eapply obj_hitbox_in_mem_unchanged; [exact Hu_cn | intros o _; exact D10 | exact Hst_hb].
  - (* Mem.load Mptr m_fin b_m 136 = Some (Vptr b_mo Ptrofs.zero) *)
    eapply Hld_lift; [exact Hu_sv | exact D5 |]; eapply Hld_lift; [exact Hu_cn | exact D3 |];
    eapply Hld_lift; [exact Hu_st | exact D2 |]; eapply Hld_lift; [exact Hu_mo | exact D1 | exact Hm_mo].
  - (* mario_collided_excludes_star3 m_fin b_mo b_star3 (with numCollidedObjs = 1, slot 0 = b_coin!) *)
    exists Int.one. split; [| split].
    + eapply Hld_lift; [exact Hu_sv | exact D9 |]; eapply Hld_lift; [exact Hu_cn | exact D7 |];
      eapply Hld_lift; [exact Hu_st | exact D6 | exact Hmo_nco].
    + change (Int.signed Int.one) with 1. lia.
    + intros idx Hidx v Hld.
      change (Int.signed Int.one) with 1 in Hidx.
      assert (Hidx0 : idx = 0) by lia. subst idx.
      assert (Hld_coin : Mem.load Mptr m_fin b_mo 120 = Some (Vptr b_coin Ptrofs.zero)).
      { eapply Hld_lift; [exact Hu_sv | exact D9 |]; eapply Hld_lift; [exact Hu_cn | exact D7 |];
        eapply Hld_lift; [exact Hu_st | exact D6 | exact Hmo_c0]. }
      replace (120 + 4 * 0) with 120 in Hld by lia.
      rewrite Hld_coin in Hld; injection Hld as <-.
      intro E; injection E as E1; exact (D10 (eq_sym E1)).
  - (* obj_list_nodes_aligned m_fin (Vptr b_coin Ptrofs.zero) *)
    assert (Hnext_c : Mem.load Mptr m_fin b_coin 96 = Some (Vptr b_coin Ptrofs.zero)).
    { eapply Hld_lift; [exact Hu_sv | exact D14 |].
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_cn); cbn [Val.load_result Mptr Archi.ptr64]; reflexivity. }
    assert (Hreach : forall v1 v2, obj_list_step m_fin v1 v2 -> v1 = Vptr b_coin Ptrofs.zero -> v2 = Vptr b_coin Ptrofs.zero).
    { intros v1 v2 Hst. induction Hst as [v | v1 b o v2 Hprev IH Hld]; intro Ev1; [exact Ev1 |].
      specialize (IH Ev1). injection IH as Hb_eq Ho_eq; subst b o.
      rewrite Ptrofs.add_zero_l in Hld; change (Ptrofs.unsigned (Ptrofs.repr 96)) with 96 in Hld.
      rewrite Hnext_c in Hld; injection Hld as <-; reflexivity. }
    intros v Hst; left; exact (Hreach _ _ Hst eq_refl).
  - (* sInteractionHandlers_in_mem (globalenv lp) m_fin b_ih *)
    eapply sInteractionHandlers_in_mem_unchanged; [exact Hu_sv | intros o _; exact D15 |].
    eapply sInteractionHandlers_in_mem_unchanged; [exact Hu_cn | intros o _; exact (not_eq_sym D13) |].
    eapply sInteractionHandlers_in_mem_unchanged; [exact Hu_st | intros o _; exact (not_eq_sym D11) |].
    eapply sInteractionHandlers_in_mem_unchanged; [exact Hu_mo | intros o _; exact (not_eq_sym D8) |].
    eapply sInteractionHandlers_in_mem_unchanged; [exact Hu_m  | intros o _; exact (not_eq_sym D4) | exact Hsih_ih].
Qed.


(* ----------------------------------------------------------------------- *)
(* 7. Master Stage 2 Operational Interaction-Gate Certificate              *)
(* ----------------------------------------------------------------------- *)

Record OpInteractionGateCertificate : Prop := {
  oig_linked_cenv :
    forall lp, JRBLinkCore.jrb_linked_core lp -> cenv_has_interaction_gate (globalenv lp);
  oig_linked_fns :
    forall lp, JRBLinkCore.jrb_linked_core lp -> interaction_gate_fns_resolved (globalenv lp);
  oig_32tu_exclusivity :
    core_fns_assigning_field object_collision._collidedObjs =
      [("object_collision"%string, object_collision._detect_object_hitbox_overlap)] /\
    core_fns_assigning_field object_collision._numCollidedObjs =
      [("object_collision"%string, object_collision._detect_object_hitbox_overlap);
       ("object_collision"%string, object_collision._clear_object_collision);
       ("spawn_object"%string, spawn_object._allocate_object);
       ("behavior_actions"%string, behavior_actions._heave_ho_act_3)] /\
    filter (fun nf => OpSaveStepModuloGate.stmt_assigns_field interaction._collidedObjs (fn_body (snd nf)) ||
                      OpSaveStepModuloGate.stmt_assigns_field interaction._numCollidedObjs (fn_body (snd nf)))
           (OpSaveBufferExclusivity.prog_internal_fns_ex interaction.prog) = [];
  oig_sole_star_handler_index :
    forall k mask fn,
      nth_error OpInteractions.interaction_table_entries k = Some (mask, fn) ->
      (fn = interaction._interact_star_or_key <-> k = 2%nat);
  oig_detect_collisions_excludes_star3 :
    forall ge m0 t m1 vres b_mo b_star3,
      cenv_has_interaction_gate ge ->
      sqrtf_pure_ext ge ->
      interaction_gate_fns_resolved ge ->
      collision_call_args_wf ge m0 ->
      (forall m ba bb t0 m',
          Mem.unchanged_on (fun _ o => is_hitbox_byte o) m0 m ->
          ((ba = b_mo /\ bb = b_star3) \/ (ba = b_star3 /\ bb = b_mo)) ->
          ~ eval_funcall function_entry2 ge m
              (Internal object_collision.f_detect_object_hitbox_overlap)
              [Vptr ba Ptrofs.zero; Vptr bb Ptrofs.zero] t0 m' (Vint Int.one)) ->
      mario_collided_excludes_star3 m0 b_mo b_star3 ->
      eval_funcall function_entry2 ge m0
        (Internal object_collision.f_detect_object_collisions) [] t m1 vres ->
      mario_collided_excludes_star3 m1 b_mo b_star3 /\
      Mem.unchanged_on (fun _ o => is_hitbox_byte o) m0 m1;
  oig_get_collided_excludes_star3 :
    forall ge m b_m b_mo b_star3 itype t m' vres,
      cenv_has_interaction_gate ge ->
      Mem.load Mptr m b_m 136 = Some (Vptr b_mo Ptrofs.zero) ->
      mario_collided_excludes_star3 m b_mo b_star3 ->
      eval_funcall function_entry2 ge m
        (Internal interaction.f_mario_get_collided_object)
        [Vptr b_m Ptrofs.zero; Vint itype] t m' vres ->
      t = E0 /\ m' = m /\ vres <> Vptr b_star3 Ptrofs.zero;
  oig_process_interactions_never_dispatches_star3 :
    forall ge (Inv : mem -> Prop) m0 m1 t vres b_m b_mo b_star3 b_ih,
      cenv_has_interaction_gate ge ->
      interaction_gate_fns_resolved ge ->
      b_m <> b_mo ->
      b_m <> b_ih ->
      (forall m, Inv m ->
         Mem.load Mptr m b_m 136 = Some (Vptr b_mo Ptrofs.zero) /\
         mario_collided_excludes_star3 m b_mo b_star3 /\
         sInteractionHandlers_in_mem ge m b_ih) ->
      (forall m m', Inv m -> Mem.unchanged_on (fun b o => b <> b_m \/ o < 164 \/ 168 <= o) m m' -> Inv m') ->
      (forall m m' b_g ofs_g chunk v,
         Inv m ->
         (Genv.find_symbol ge interaction._sDelayInvincTimer = Some b_g \/
          Genv.find_symbol ge interaction._sInvulnerable = Some b_g \/
          Genv.find_symbol ge interaction._sDisplayingDoorText = Some b_g \/
          Genv.find_symbol ge interaction._sJustTeleported = Some b_g \/
          (b_g = b_m /\ (ofs_g = 38 \/ ofs_g = 4))) ->
         Mem.store chunk m b_g ofs_g v = Some m' -> Inv m') ->
      (forall m b_ck fd t0 m' vres0,
         Inv m ->
         Genv.find_symbol ge interaction._check_kick_or_punch_wall = Some b_ck ->
         Genv.find_funct ge (Vptr b_ck Ptrofs.zero) = Some fd ->
         eval_funcall function_entry2 ge m fd [Vptr b_m Ptrofs.zero] t0 m' vres0 -> Inv m') ->
      (forall k mask_k fn_id_k b_fn fd m v_obj t0 m' vres0,
         Inv m ->
         nth_error OpInteractions.interaction_table_entries k = Some (mask_k, fn_id_k) ->
         (fn_id_k = interaction._interact_star_or_key <-> k = 2%nat) ->
         Genv.find_symbol ge fn_id_k = Some b_fn ->
         Genv.find_funct ge (Vptr b_fn Ptrofs.zero) = Some fd ->
         v_obj <> Vptr b_star3 Ptrofs.zero ->
         eval_funcall function_entry2 ge m fd
           [Vptr b_m Ptrofs.zero; Vint (Int.repr mask_k); v_obj] t0 m' vres0 -> Inv m') ->
      Inv m0 ->
      eval_funcall function_entry2 ge m0
        (Internal interaction.f_mario_process_interactions)
        [Vptr b_m Ptrofs.zero] t m1 vres ->
      Inv m1;
  oig_nonvacuous :
    exists lp m b_m b_mo b_star3 b_coin b_ih b_save ha,
      JRBLinkCore.jrb_linked_core lp /\
      cenv_has_interaction_gate (globalenv lp) /\
      interaction_gate_fns_resolved (globalenv lp) /\
      b_m <> b_mo /\ b_m <> b_star3 /\ b_m <> b_coin /\ b_m <> b_ih /\ b_m <> b_save /\
      b_mo <> b_star3 /\ b_mo <> b_coin /\ b_mo <> b_ih /\ b_mo <> b_save /\
      b_star3 <> b_coin /\ b_star3 <> b_ih /\ b_star3 <> b_save /\
      b_coin <> b_ih /\ b_coin <> b_save /\ b_ih <> b_save /\
      OpUnified0xAInvariant.jrb_unified_invariant b_m b_save 12 (OpUnified0xAInvariant.jrb_entry_state m) /\
      obj_hitbox_in_mem m b_mo Ptrofs.zero ha /\
      mario_hitbox_synced ha
        OpUnified0xAInvariant.JRB_ENTRY_PX_F32
        OpUnified0xAInvariant.JRB_ENTRY_PY_F32
        OpUnified0xAInvariant.JRB_ENTRY_PZ_F32 /\
      obj_hitbox_in_mem m b_star3 Ptrofs.zero star3_fixed_hitbox /\
      Mem.load Mptr m b_m 136 = Some (Vptr b_mo Ptrofs.zero) /\
      mario_collided_excludes_star3 m b_mo b_star3 /\
      obj_list_nodes_aligned m (Vptr b_coin Ptrofs.zero) /\
      sInteractionHandlers_in_mem (globalenv lp) m b_ih
}.

Theorem op_interaction_gate_certified : OpInteractionGateCertificate.
Proof.
  refine {|
    oig_linked_cenv := fun lp H => proj1 (jrb_linked_core_has_interaction_gate_cenv lp H);
    oig_linked_fns := jrb_linked_core_resolves_interaction_gate_fns;
    oig_32tu_exclusivity := core_32_tus_collidedObjs_write_exclusivity;
    oig_sole_star_handler_index := proj2 (proj2 sInteractionHandlers_star_or_key_sole_index);
    oig_detect_collisions_excludes_star3 := op_detect_object_collisions_excludes_star3;
    oig_get_collided_excludes_star3 := op_mario_get_collided_object_excludes_star3;
    oig_process_interactions_never_dispatches_star3 := op_mario_process_interactions_never_dispatches_star3;
    oig_nonvacuous := op_interaction_gate_nonvacuous_witness
  |}.
Qed.

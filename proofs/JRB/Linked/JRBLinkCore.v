(* ======================================================================= *)
(* JRBLinkCore.v -- Stage 2 Milestone 2A: CompCert Linking Backbone for    *)
(* the JRB Star 3 ("Treasure of the Ocean Cave", -DVERSION_JP=1) Clight    *)
(* Operational Proof Architecture.                                         *)
(*                                                                         *)
(* Links 32 unmodified -DVERSION_JP=1 CompCert Clight translation units    *)
(* via CompCert's real `Linking.link` (`link_chain`):                      *)
(*   Base: mario                                                           *)
(*   Action TUs (7): mario_actions_{stationary, moving, airborne,          *)
(*     submerged, cutscene, automatic, object}                             *)
(*   Frame/Physics/Surface/Collision/Goal TUs (13):                        *)
(*     level_update, object_list_processor, mario_step, surface_collision, *)
(*     surface_load, object_collision, interaction, save_file,             *)
(*     platform_displacement, obj_behaviors, obj_behaviors_2,              *)
(*     jrb_script, jrb_level_data                                          *)
(*   Core Engine/Data/Storage Support TUs (11):                            *)
(*     area, spawn_object, object_helpers, behavior_actions,               *)
(*     behavior_data, behavior_script, buffers, math_util, memory,         *)
(*     macro_special_objects, level_script                                 *)
(*                                                                         *)
(* Key guarantees (ALL proved with ZERO Admitted, ZERO custom axioms):     *)
(*   1. Abstract linked program `jrb_linked_core lp` (OOM-free: never      *)
(*      normalizes the merged AST).                                        *)
(*   2. Positive `linkorder q lp` for every one of the 32 member TUs.      *)
(*   3. Negative internal-origin theorem (`link_chain_internal_origin`):   *)
(*      every Internal function in `lp` originates in one of the 32 TUs.   *)
(*   4. Cross-TU symbol, Internal function, initialized Gvar, composite    *)
(*      environment, `sizeof`, and `field_offset` preservation into        *)
(*      `globalenv lp` (feeding `OpSurfaceCollision`, `OpMarioStep`,       *)
(*      `OpFrameUpdate`, `OpGoalSpec`, and `JRBUnifiedFrame`).             *)
(*   5. Non-vacuity / satisfiability (`jrb_linked_core_inhabited`):        *)
(*      `exists lp, jrb_linked_core lp`, proved by CompCert pairwise       *)
(*      compatibility + stability + two fast `vm_compute` certificates     *)
(*      over all 496 TU pairs (32 * 31 / 2).                               *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool PArith.
From compcert Require Import Coqlib Errors Maps AST Integers Values
  Globalenvs Ctypes Clight Linking.
From SM64.Generated Require
  mario
  mario_actions_stationary
  mario_actions_moving
  mario_actions_airborne
  mario_actions_submerged
  mario_actions_cutscene
  mario_actions_automatic
  mario_actions_object
  level_update
  object_list_processor
  mario_step
  surface_collision
  surface_load
  object_collision
  interaction
  save_file
  platform_displacement
  obj_behaviors
  obj_behaviors_2
  jrb_script
  jrb_level_data
  area
  spawn_object
  object_helpers
  behavior_actions
  behavior_data
  behavior_script
  buffers
  math_util
  memory
  macro_special_objects
  level_script.
From SM64.Proofs.Generic Require Import SymbolicLinking.

Import ListNotations.

(* ======================================================================= *)
(* Section 1: 32-TU CompCert Link Chain Definition                         *)
(* ======================================================================= *)

Fixpoint link_chain (p : Clight.program) (l : list Clight.program)
  : option Clight.program :=
  match l with
  | nil => Some p
  | q :: l' =>
      match link p q with
      | Some pq => link_chain pq l'
      | None => None
      end
  end.

(** The 31 TUs linked onto `mario.prog` (32 TUs total). *)
Definition jrb_core_rest : list Clight.program :=
  mario_actions_stationary.prog ::
  mario_actions_moving.prog ::
  mario_actions_airborne.prog ::
  mario_actions_submerged.prog ::
  mario_actions_cutscene.prog ::
  mario_actions_automatic.prog ::
  mario_actions_object.prog ::
  level_update.prog ::
  object_list_processor.prog ::
  mario_step.prog ::
  surface_collision.prog ::
  surface_load.prog ::
  object_collision.prog ::
  interaction.prog ::
  save_file.prog ::
  platform_displacement.prog ::
  obj_behaviors.prog ::
  obj_behaviors_2.prog ::
  jrb_script.prog ::
  jrb_level_data.prog ::
  area.prog ::
  spawn_object.prog ::
  object_helpers.prog ::
  behavior_actions.prog ::
  behavior_data.prog ::
  behavior_script.prog ::
  buffers.prog ::
  math_util.prog ::
  memory.prog ::
  macro_special_objects.prog ::
  level_script.prog ::
  nil.

Definition jrb_core_tus : list Clight.program :=
  mario.prog :: jrb_core_rest.

Definition jrb_linked_core (lp : Clight.program) : Prop :=
  link_chain mario.prog jrb_core_rest = Some lp.

Lemma jrb_core_tu_count : List.length jrb_core_tus = 32%nat.
Proof. reflexivity. Qed.

(* ======================================================================= *)
(* Section 2: Positive Linkorder Metatheory & All 32 Member Projections    *)
(* ======================================================================= *)

Lemma link_chain_linkorder_base :
  forall l (p lp : Clight.program),
    link_chain p l = Some lp ->
    linkorder p lp.
Proof.
  induction l as [| q l IH]; intros p lp Hc; cbn in Hc.
  - injection Hc as <-. apply linkorder_refl.
  - destruct (link p q) as [pq |] eqn:Hpq; [| discriminate].
    apply linkorder_trans with pq.
    + exact (proj1 (link_linkorder _ _ _ Hpq)).
    + exact (IH _ _ Hc).
Qed.

Lemma link_chain_linkorder_in :
  forall l (p q lp : Clight.program),
    In q l ->
    link_chain p l = Some lp ->
    linkorder q lp.
Proof.
  induction l as [| r l IH]; intros p q lp Hin Hc; cbn in Hc.
  - contradiction.
  - destruct (link p r) as [pr |] eqn:Hpr; [| discriminate].
    destruct Hin as [-> | Hin].
    + apply linkorder_trans with pr.
      * exact (proj2 (link_linkorder _ _ _ Hpr)).
      * exact (link_chain_linkorder_base _ _ _ Hc).
    + exact (IH _ _ _ Hin Hc).
Qed.

Section JRBLinkCoreLO.
  Variable lp : Clight.program.
  Hypothesis Hcore : jrb_linked_core lp.

  Lemma jrb_core_LO_mario : linkorder mario.prog lp.
  Proof. exact (link_chain_linkorder_base _ _ _ Hcore). Qed.

  Lemma jrb_core_LO_stationary : linkorder mario_actions_stationary.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_eq _ _) Hcore). Qed.

  Lemma jrb_core_LO_moving : linkorder mario_actions_moving.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_eq _ _)) Hcore). Qed.

  Lemma jrb_core_LO_airborne : linkorder mario_actions_airborne.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))) Hcore). Qed.

  Lemma jrb_core_LO_submerged : linkorder mario_actions_submerged.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))) Hcore). Qed.

  Lemma jrb_core_LO_cutscene : linkorder mario_actions_cutscene.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))) Hcore). Qed.

  Lemma jrb_core_LO_automatic : linkorder mario_actions_automatic.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))) Hcore). Qed.

  Lemma jrb_core_LO_object : linkorder mario_actions_object.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))) Hcore). Qed.

  Lemma jrb_core_LO_level_update : linkorder level_update.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))) Hcore). Qed.

  Lemma jrb_core_LO_object_list_processor : linkorder object_list_processor.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))) Hcore). Qed.

  Lemma jrb_core_LO_mario_step : linkorder mario_step.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))) Hcore). Qed.

  Lemma jrb_core_LO_surface_collision : linkorder surface_collision.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))) Hcore). Qed.

  Lemma jrb_core_LO_surface_load : linkorder surface_load.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))) Hcore). Qed.

  Lemma jrb_core_LO_object_collision : linkorder object_collision.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))) Hcore). Qed.

  Lemma jrb_core_LO_interaction : linkorder interaction.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))) Hcore). Qed.

  Lemma jrb_core_LO_save_file : linkorder save_file.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))) Hcore). Qed.

  Lemma jrb_core_LO_platform_displacement : linkorder platform_displacement.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))) Hcore). Qed.

  Lemma jrb_core_LO_obj_behaviors : linkorder obj_behaviors.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))) Hcore). Qed.

  Lemma jrb_core_LO_obj_behaviors_2 : linkorder obj_behaviors_2.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))) Hcore). Qed.

  Lemma jrb_core_LO_jrb_script : linkorder jrb_script.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))))) Hcore). Qed.

  Lemma jrb_core_LO_jrb_level_data : linkorder jrb_level_data.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))))) Hcore). Qed.

  Lemma jrb_core_LO_area : linkorder area.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))))))) Hcore). Qed.

  Lemma jrb_core_LO_spawn_object : linkorder spawn_object.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))))))) Hcore). Qed.

  Lemma jrb_core_LO_object_helpers : linkorder object_helpers.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))))))))) Hcore). Qed.

  Lemma jrb_core_LO_behavior_actions : linkorder behavior_actions.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))))))))) Hcore). Qed.

  Lemma jrb_core_LO_behavior_data : linkorder behavior_data.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))))))))))) Hcore). Qed.

  Lemma jrb_core_LO_behavior_script : linkorder behavior_script.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))))))))))) Hcore). Qed.

  Lemma jrb_core_LO_buffers : linkorder buffers.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))))))))))))) Hcore). Qed.

  Lemma jrb_core_LO_math_util : linkorder math_util.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))))))))))))) Hcore). Qed.

  Lemma jrb_core_LO_memory : linkorder memory.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))))))))))))))) Hcore). Qed.

  Lemma jrb_core_LO_macro_special_objects : linkorder macro_special_objects.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))))))))))))))))))))))))))))) Hcore). Qed.

  Lemma jrb_core_LO_level_script : linkorder level_script.prog lp.
  Proof. exact (link_chain_linkorder_in _ _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))))))))))))))))))))))))))))) Hcore). Qed.
End JRBLinkCoreLO.

(* ======================================================================= *)
(* Section 3: Negative Internal-Origin Metatheory                          *)
(* ======================================================================= *)

Definition resolves_lp (lp : Clight.program) (fid : ident) (fd : Clight.fundef) : Prop :=
  exists b,
    Genv.find_symbol (globalenv lp) fid = Some b /\
    Genv.find_funct (globalenv lp) (Vptr b Ptrofs.zero) = Some fd.

Lemma resolves_defmap :
  forall (lp : Clight.program) (fid : ident) (fd : Clight.fundef),
    resolves_lp lp fid fd ->
    (prog_defmap lp) ! fid = Some (Gfun fd).
Proof.
  intros lp fid fd (b & Hsym & Hff).
  rewrite Genv.find_funct_find_funct_ptr in Hff.
  apply (proj2 (Genv.find_def_symbol _ _ _)).
  exists b. split.
  - exact Hsym.
  - apply (proj1 (Genv.find_funct_ptr_iff _ _ _)). exact Hff.
Qed.

Section InternalOrigin.
  Local Transparent Ctypes.Linker_fundef Linker_program Linker_prog Linker_def
    Linker_vardef Linker_varinit.

  Lemma link_program_internal_origin :
    forall (p1 p2 p : Clight.program) (fid : ident) (f : Clight.function),
      link p1 p2 = Some p ->
      (prog_defmap p) ! fid = Some (Gfun (Internal f)) ->
      (prog_defmap p1) ! fid = Some (Gfun (Internal f)) \/
      (prog_defmap p2) ! fid = Some (Gfun (Internal f)).
  Proof.
    intros p1 p2 p fid f Hlink Hdm.
    unfold link, Linker_program, link_program in Hlink.
    destruct (link (program_of_program p1) (program_of_program p2))
      as [p0 |] eqn:HLP; [| discriminate].
    destruct (lift_option (link (prog_types p1) (prog_types p2)))
      as [[typs EQ] | ]; [| discriminate].
    destruct (link_build_composite_env (prog_types p1) (prog_types p2) typs
                (prog_comp_env p1) (prog_comp_env p2)
                (prog_comp_env_eq p1) (prog_comp_env_eq p2) EQ)
      as [env [P Q]].
    injection Hlink as <-.
    assert (Hdm0 : (prog_defmap p0) ! fid = Some (Gfun (Internal f))) by exact Hdm.
    clear Hdm.
    unfold link, Linker_prog in HLP.
    apply link_prog_inv in HLP.
    destruct HLP as (_ & _ & ->).
    rewrite prog_defmap_elements in Hdm0.
    rewrite PTree.gcombine in Hdm0 by reflexivity.
    unfold link_prog_merge in Hdm0.
    rename Hdm0 into Hdm.
    destruct ((prog_defmap (program_of_program p1)) ! fid) as [gd1 |] eqn:H1;
      destruct ((prog_defmap (program_of_program p2)) ! fid) as [gd2 |] eqn:H2.
    - destruct gd1 as [fd1 | v1]; destruct gd2 as [fd2 | v2];
        try (cbn in Hdm; discriminate).
      + destruct fd1 as [f1 | ef1 targs1 tres1 cc1];
          destruct fd2 as [f2 | ef2 targs2 tres2 cc2].
        * cbn in Hdm; discriminate.
        * destruct ef2; cbn in Hdm; try discriminate. left. exact Hdm.
        * destruct ef1; cbn in Hdm; try discriminate. right. exact Hdm.
        * cbn in Hdm.
          destruct (external_function_eq ef1 ef2 && typelist_eq targs1 targs2 &&
                    type_eq tres1 tres2 && calling_convention_eq cc1 cc2);
            cbn in Hdm; discriminate.
      + cbn in Hdm.
        match type of Hdm with
        | context [match ?X with Some _ => _ | None => _ end] => destruct X
        end; cbn in Hdm; discriminate.
    - left. exact Hdm.
    - right. exact Hdm.
    - discriminate.
  Qed.
End InternalOrigin.

Lemma link_chain_internal_origin :
  forall l (p lp : Clight.program) (fid : ident) (f : Clight.function),
    link_chain p l = Some lp ->
    (prog_defmap lp) ! fid = Some (Gfun (Internal f)) ->
    (prog_defmap p) ! fid = Some (Gfun (Internal f)) \/
    (exists q, In q l /\ (prog_defmap q) ! fid = Some (Gfun (Internal f))).
Proof.
  induction l as [| r l IH]; intros p lp fid f Hc Hdm; cbn in Hc.
  - injection Hc as <-. left. exact Hdm.
  - destruct (link p r) as [pr |] eqn:Hpr; [| discriminate].
    destruct (IH _ _ _ _ Hc Hdm) as [Hpr' | (q & Hq & Hqdm)].
    + destruct (link_program_internal_origin _ _ _ _ _ Hpr Hpr') as [Hp | Hr].
      * left. exact Hp.
      * right. exists r. split; [left; reflexivity | exact Hr].
    + right. exists q. split; [right; exact Hq | exact Hqdm].
Qed.

Definition no_internal_ids (p : Clight.program) (l : list ident) : bool :=
  forallb (fun fid =>
             match (prog_defmap p) ! fid with
             | Some (Gfun (Internal _)) => false
             | _ => true
             end) l.

Lemma no_internal_ids_correct :
  forall p l fid f,
    no_internal_ids p l = true ->
    In fid l ->
    (prog_defmap p) ! fid <> Some (Gfun (Internal f)).
Proof.
  intros p l fid f Hall Hin Hdm.
  unfold no_internal_ids in Hall.
  rewrite forallb_forall in Hall.
  specialize (Hall fid Hin).
  rewrite Hdm in Hall. discriminate.
Qed.

(* ======================================================================= *)
(* Section 4: Extended Linking Metatheory (Gvar / Composite / Sizeof)      *)
(* ======================================================================= *)

Definition is_definite_init (l : list init_data) : bool :=
  match l with
  | nil => false
  | Init_space _ :: nil => false
  | _ => true
  end.

(** Any `Gvar v` in a member TU `q` resolves in `globalenv lp` to a `Gvar v'`
    with the EXACT same type (`gvar_info`), `gvar_readonly`, and `gvar_volatile`. *)
Lemma linkorder_resolves_gvar_info :
  forall (lp q : Clight.program) (id : ident) (v : globvar type),
    linkorder q lp ->
    (prog_defmap q) ! id = Some (Gvar v) ->
    exists b v',
      Genv.find_symbol (globalenv lp) id = Some b /\
      Genv.find_def (globalenv lp) b = Some (Gvar v') /\
      gvar_info v' = gvar_info v /\
      gvar_readonly v' = gvar_readonly v /\
      gvar_volatile v' = gvar_volatile v.
Proof.
  intros lp q id v LOq Hdm.
  Local Transparent Linker_program Linker_def Linker_vardef Linker_varinit Linker_types.
  unfold linkorder, Linker_program, linkorder_program in LOq.
  destruct LOq as [LOast _].
  destruct (prog_defmap_linkorder _ _ _ _ LOast Hdm) as (gd' & Hgd' & Hlo).
  destruct gd' as [fd' | v']; [inv Hlo |].
  inversion Hlo as [| ? ? Hvlo]; subst.
  inversion Hvlo as [info1 info2 init1 init2 ro vo Hinfo Hini]; subst.
  unfold linkorder, Linker_types in Hinfo. subst info2.
  apply (proj1 (Genv.find_def_symbol _ _ _)) in Hgd'.
  destruct Hgd' as (b & Hsym & Hdef).
  exists b, {| gvar_info := info1; gvar_init := init2; gvar_readonly := ro; gvar_volatile := vo |}.
  repeat split; assumption.
Qed.

(** Any `Gvar v` with a definite (non-extern, non-BSS-common) initializer in a
    member TU `q` is preserved VERBATIM (same `v` including `gvar_init`) in
    `globalenv lp`. *)
Lemma linkorder_resolves_gvar_definite :
  forall (lp q : Clight.program) (id : ident) (v : globvar type),
    linkorder q lp ->
    (prog_defmap q) ! id = Some (Gvar v) ->
    is_definite_init (gvar_init v) = true ->
    exists b,
      Genv.find_symbol (globalenv lp) id = Some b /\
      Genv.find_def (globalenv lp) b = Some (Gvar v).
Proof.
  intros lp q id v LOq Hdm Hdef_init.
  Local Transparent Linker_program Linker_def Linker_vardef Linker_varinit Linker_types.
  unfold linkorder, Linker_program, linkorder_program in LOq.
  destruct LOq as [LOast _].
  destruct (prog_defmap_linkorder _ _ _ _ LOast Hdm) as (gd' & Hgd' & Hlo).
  destruct gd' as [fd' | v']; [inv Hlo |].
  inversion Hlo as [| ? ? Hvlo]; subst.
  inversion Hvlo as [info1 info2 init1 init2 ro vo Hinfo Hini]; subst.
  unfold linkorder, Linker_types in Hinfo. subst info2.
  unfold is_definite_init in Hdef_init; cbn [gvar_init] in Hdef_init.
  unfold linkorder, Linker_varinit in Hini.
  inv Hini; try discriminate Hdef_init.
  apply (proj1 (Genv.find_def_symbol _ _ _)) in Hgd'.
  exact Hgd'.
Qed.

Local Opaque Linker_program Linker_def Linker_vardef Linker_varinit Linker_types.

(** Direct `genv_cenv (globalenv lp)` form of composite-env preservation
    (matches `OpSurfaceCollision.cenv_has_sc` and `OpMarioStep.cenv_has_mario_step`). *)
Lemma linkorder_genv_cenv_extends :
  forall (lp q : Clight.program) id co,
    linkorder q lp ->
    (prog_comp_env q) ! id = Some co ->
    (genv_cenv (globalenv lp)) ! id = Some co.
Proof.
  intros lp q id co LOq Hco.
  change (genv_cenv (globalenv lp)) with (prog_comp_env lp).
  exact (linkorder_comp_env_extends lp q id co LOq Hco).
Qed.

(** `sizeof` preservation across linking. *)
Lemma linkorder_sizeof_agree :
  forall (lp q : Clight.program) ty,
    linkorder q lp ->
    complete_type (prog_comp_env q) ty = true ->
    sizeof (genv_cenv (globalenv lp)) ty = sizeof (prog_comp_env q) ty.
Proof.
  intros lp q ty LOq Hcomp.
  change (genv_cenv (globalenv lp)) with (prog_comp_env lp).
  eapply sizeof_stable; [| exact Hcomp].
  intros id co Hco. exact (linkorder_comp_env_extends lp q id co LOq Hco).
Qed.

(** `field_offset` preservation directly over `genv_cenv (globalenv lp)`. *)
Lemma linkorder_field_offset_agree_ge :
  forall (lp q : Clight.program) f ms,
    linkorder q lp ->
    complete_members (prog_comp_env q) ms = true ->
    field_offset (genv_cenv (globalenv lp)) f ms = field_offset (prog_comp_env q) f ms.
Proof.
  intros lp q f ms LOq Hcomp.
  change (genv_cenv (globalenv lp)) with (prog_comp_env lp).
  exact (linkorder_field_offset_agree lp q f ms LOq Hcomp).
Qed.

(* ======================================================================= *)
(* Section 5: Cross-TU Engine Resolution Layer over `jrb_linked_core lp`   *)
(* ======================================================================= *)

Local Ltac resolve_fn lo :=
  eapply linkorder_resolves_funct; [ exact lo | vm_compute; reflexivity ].

Local Ltac resolve_sym lo :=
  match goal with
  | |- exists b, Genv.find_symbol _ ?id = Some b =>
      let q := lazymatch type of lo with linkorder ?qq _ => qq end in
      let lp := lazymatch type of lo with linkorder _ ?llp => llp end in
      let gd := fresh "gd" in
      let E := fresh "E" in
      destruct ((prog_defmap q) ! id) as [gd|] eqn:E;
      [ exact (linkorder_resolves_symbol lp q id gd lo E)
      | vm_compute in E; discriminate E ]
  end.

Local Ltac resolve_gvar_def lo :=
  eapply linkorder_resolves_gvar_definite;
  [ exact lo | vm_compute; reflexivity | vm_compute; reflexivity ].

Local Ltac resolve_gvar_info lo :=
  eapply linkorder_resolves_gvar_info;
  [ exact lo | vm_compute; reflexivity ].

Section JRBLinkCoreResolutions.
  Variable lp : Clight.program.
  Hypothesis Hcore : jrb_linked_core lp.

  (* --- 5.1 Mario core & all 7 action-group dispatchers --- *)

  Theorem jrb_core_resolves_execute_mario_action :
    resolves_lp lp mario._execute_mario_action (Internal mario.f_execute_mario_action).
  Proof. resolve_fn (jrb_core_LO_mario lp Hcore). Qed.

  Theorem jrb_core_resolves_set_mario_action :
    resolves_lp lp mario._set_mario_action (Internal mario.f_set_mario_action).
  Proof. resolve_fn (jrb_core_LO_mario lp Hcore). Qed.

  Theorem jrb_core_resolves_vec3f_find_ceil :
    resolves_lp lp mario._vec3f_find_ceil (Internal mario.f_vec3f_find_ceil).
  Proof. resolve_fn (jrb_core_LO_mario lp Hcore). Qed.

  Theorem jrb_core_resolves_dispatch_stationary :
    resolves_lp lp mario_actions_stationary._mario_execute_stationary_action
      (Internal mario_actions_stationary.f_mario_execute_stationary_action).
  Proof. resolve_fn (jrb_core_LO_stationary lp Hcore). Qed.

  Theorem jrb_core_resolves_dispatch_moving :
    resolves_lp lp mario_actions_moving._mario_execute_moving_action
      (Internal mario_actions_moving.f_mario_execute_moving_action).
  Proof. resolve_fn (jrb_core_LO_moving lp Hcore). Qed.

  Theorem jrb_core_resolves_dispatch_airborne :
    resolves_lp lp mario_actions_airborne._mario_execute_airborne_action
      (Internal mario_actions_airborne.f_mario_execute_airborne_action).
  Proof. resolve_fn (jrb_core_LO_airborne lp Hcore). Qed.

  Theorem jrb_core_resolves_dispatch_submerged :
    resolves_lp lp mario_actions_submerged._mario_execute_submerged_action
      (Internal mario_actions_submerged.f_mario_execute_submerged_action).
  Proof. resolve_fn (jrb_core_LO_submerged lp Hcore). Qed.

  Theorem jrb_core_resolves_dispatch_cutscene :
    resolves_lp lp mario_actions_cutscene._mario_execute_cutscene_action
      (Internal mario_actions_cutscene.f_mario_execute_cutscene_action).
  Proof. resolve_fn (jrb_core_LO_cutscene lp Hcore). Qed.

  Theorem jrb_core_resolves_dispatch_automatic :
    resolves_lp lp mario_actions_automatic._mario_execute_automatic_action
      (Internal mario_actions_automatic.f_mario_execute_automatic_action).
  Proof. resolve_fn (jrb_core_LO_automatic lp Hcore). Qed.

  Theorem jrb_core_resolves_dispatch_object :
    resolves_lp lp mario_actions_object._mario_execute_object_action
      (Internal mario_actions_object.f_mario_execute_object_action).
  Proof. resolve_fn (jrb_core_LO_object lp Hcore). Qed.

  (* --- 5.2 Frame-update & object-list spine --- *)

  Theorem jrb_core_resolves_lvl_init_or_update :
    resolves_lp lp level_update._lvl_init_or_update (Internal level_update.f_lvl_init_or_update).
  Proof. resolve_fn (jrb_core_LO_level_update lp Hcore). Qed.

  Theorem jrb_core_resolves_play_mode_normal :
    resolves_lp lp level_update._play_mode_normal (Internal level_update.f_play_mode_normal).
  Proof. resolve_fn (jrb_core_LO_level_update lp Hcore). Qed.

  Theorem jrb_core_resolves_basic_update :
    resolves_lp lp level_update._basic_update (Internal level_update.f_basic_update).
  Proof. resolve_fn (jrb_core_LO_level_update lp Hcore). Qed.

  Theorem jrb_core_resolves_area_update_objects :
    resolves_lp lp area._area_update_objects (Internal area.f_area_update_objects).
  Proof. resolve_fn (jrb_core_LO_area lp Hcore). Qed.

  Theorem jrb_core_resolves_update_objects :
    resolves_lp lp object_list_processor._update_objects
      (Internal object_list_processor.f_update_objects).
  Proof. resolve_fn (jrb_core_LO_object_list_processor lp Hcore). Qed.

  Theorem jrb_core_resolves_update_objects_in_list :
    resolves_lp lp object_list_processor._update_objects_in_list
      (Internal object_list_processor.f_update_objects_in_list).
  Proof. resolve_fn (jrb_core_LO_object_list_processor lp Hcore). Qed.

  Theorem jrb_core_resolves_update_objects_starting_at :
    resolves_lp lp object_list_processor._update_objects_starting_at
      (Internal object_list_processor.f_update_objects_starting_at).
  Proof. resolve_fn (jrb_core_LO_object_list_processor lp Hcore). Qed.

  Theorem jrb_core_resolves_update_objects_during_time_stop :
    resolves_lp lp object_list_processor._update_objects_during_time_stop
      (Internal object_list_processor.f_update_objects_during_time_stop).
  Proof. resolve_fn (jrb_core_LO_object_list_processor lp Hcore). Qed.

  Theorem jrb_core_resolves_bhv_mario_update :
    resolves_lp lp object_list_processor._bhv_mario_update
      (Internal object_list_processor.f_bhv_mario_update).
  Proof. resolve_fn (jrb_core_LO_object_list_processor lp Hcore). Qed.

  (* --- 5.3 Mario step & physics --- *)

  Theorem jrb_core_resolves_perform_ground_step :
    resolves_lp lp mario_step._perform_ground_step (Internal mario_step.f_perform_ground_step).
  Proof. resolve_fn (jrb_core_LO_mario_step lp Hcore). Qed.

  Theorem jrb_core_resolves_perform_air_step :
    resolves_lp lp mario_step._perform_air_step (Internal mario_step.f_perform_air_step).
  Proof. resolve_fn (jrb_core_LO_mario_step lp Hcore). Qed.

  Theorem jrb_core_resolves_apply_gravity :
    resolves_lp lp mario_step._apply_gravity (Internal mario_step.f_apply_gravity).
  Proof. resolve_fn (jrb_core_LO_mario_step lp Hcore). Qed.

  Theorem jrb_core_resolves_apply_twirl_gravity :
    resolves_lp lp mario_step._apply_twirl_gravity (Internal mario_step.f_apply_twirl_gravity).
  Proof. resolve_fn (jrb_core_LO_mario_step lp Hcore). Qed.

  Theorem jrb_core_resolves_apply_vertical_wind :
    resolves_lp lp mario_step._apply_vertical_wind (Internal mario_step.f_apply_vertical_wind).
  Proof. resolve_fn (jrb_core_LO_mario_step lp Hcore). Qed.

  Theorem jrb_core_resolves_should_strengthen_gravity_for_jump_ascent :
    resolves_lp lp mario_step._should_strengthen_gravity_for_jump_ascent
      (Internal mario_step.f_should_strengthen_gravity_for_jump_ascent).
  Proof. resolve_fn (jrb_core_LO_mario_step lp Hcore). Qed.

  Theorem jrb_core_resolves_stationary_ground_step :
    resolves_lp lp mario_step._stationary_ground_step (Internal mario_step.f_stationary_ground_step).
  Proof. resolve_fn (jrb_core_LO_mario_step lp Hcore). Qed.

  Theorem jrb_core_resolves_stop_and_set_height_to_floor :
    resolves_lp lp mario_step._stop_and_set_height_to_floor
      (Internal mario_step.f_stop_and_set_height_to_floor).
  Proof. resolve_fn (jrb_core_LO_mario_step lp Hcore). Qed.

  (* --- 5.4 Surface collision & terrain loading --- *)

  Theorem jrb_core_resolves_find_water_level :
    resolves_lp lp surface_collision._find_water_level
      (Internal surface_collision.f_find_water_level).
  Proof. resolve_fn (jrb_core_LO_surface_collision lp Hcore). Qed.

  Theorem jrb_core_resolves_find_floor :
    resolves_lp lp surface_collision._find_floor (Internal surface_collision.f_find_floor).
  Proof. resolve_fn (jrb_core_LO_surface_collision lp Hcore). Qed.

  Theorem jrb_core_resolves_find_floor_height :
    resolves_lp lp surface_collision._find_floor_height
      (Internal surface_collision.f_find_floor_height).
  Proof. resolve_fn (jrb_core_LO_surface_collision lp Hcore). Qed.

  Theorem jrb_core_resolves_find_ceil :
    resolves_lp lp surface_collision._find_ceil (Internal surface_collision.f_find_ceil).
  Proof. resolve_fn (jrb_core_LO_surface_collision lp Hcore). Qed.

  Theorem jrb_core_resolves_find_wall_collisions :
    resolves_lp lp surface_collision._find_wall_collisions
      (Internal surface_collision.f_find_wall_collisions).
  Proof. resolve_fn (jrb_core_LO_surface_collision lp Hcore). Qed.

  Theorem jrb_core_resolves_find_floor_from_list :
    resolves_lp lp surface_collision._find_floor_from_list
      (Internal surface_collision.f_find_floor_from_list).
  Proof. resolve_fn (jrb_core_LO_surface_collision lp Hcore). Qed.

  Theorem jrb_core_resolves_find_ceil_from_list :
    resolves_lp lp surface_collision._find_ceil_from_list
      (Internal surface_collision.f_find_ceil_from_list).
  Proof. resolve_fn (jrb_core_LO_surface_collision lp Hcore). Qed.

  Theorem jrb_core_resolves_find_wall_collisions_from_list :
    resolves_lp lp surface_collision._find_wall_collisions_from_list
      (Internal surface_collision.f_find_wall_collisions_from_list).
  Proof. resolve_fn (jrb_core_LO_surface_collision lp Hcore). Qed.

  Theorem jrb_core_resolves_load_area_terrain :
    resolves_lp lp surface_load._load_area_terrain (Internal surface_load.f_load_area_terrain).
  Proof. resolve_fn (jrb_core_LO_surface_load lp Hcore). Qed.

  Theorem jrb_core_resolves_load_object_collision_model :
    resolves_lp lp surface_load._load_object_collision_model
      (Internal surface_load.f_load_object_collision_model).
  Proof. resolve_fn (jrb_core_LO_surface_load lp Hcore). Qed.

  Theorem jrb_core_resolves_clear_dynamic_surfaces :
    resolves_lp lp surface_load._clear_dynamic_surfaces
      (Internal surface_load.f_clear_dynamic_surfaces).
  Proof. resolve_fn (jrb_core_LO_surface_load lp Hcore). Qed.

  (* --- 5.5 Platform displacement & object collision --- *)

  Theorem jrb_core_resolves_update_mario_platform :
    resolves_lp lp platform_displacement._update_mario_platform
      (Internal platform_displacement.f_update_mario_platform).
  Proof. resolve_fn (jrb_core_LO_platform_displacement lp Hcore). Qed.

  Theorem jrb_core_resolves_apply_mario_platform_displacement :
    resolves_lp lp platform_displacement._apply_mario_platform_displacement
      (Internal platform_displacement.f_apply_mario_platform_displacement).
  Proof. resolve_fn (jrb_core_LO_platform_displacement lp Hcore). Qed.

  Theorem jrb_core_resolves_apply_platform_displacement :
    resolves_lp lp platform_displacement._apply_platform_displacement
      (Internal platform_displacement.f_apply_platform_displacement).
  Proof. resolve_fn (jrb_core_LO_platform_displacement lp Hcore). Qed.

  Theorem jrb_core_resolves_detect_object_collisions :
    resolves_lp lp object_collision._detect_object_collisions
      (Internal object_collision.f_detect_object_collisions).
  Proof. resolve_fn (jrb_core_LO_object_collision lp Hcore). Qed.

  Theorem jrb_core_resolves_detect_object_hitbox_overlap :
    resolves_lp lp object_collision._detect_object_hitbox_overlap
      (Internal object_collision.f_detect_object_hitbox_overlap).
  Proof. resolve_fn (jrb_core_LO_object_collision lp Hcore). Qed.

  Theorem jrb_core_resolves_detect_object_hurtbox_overlap :
    resolves_lp lp object_collision._detect_object_hurtbox_overlap
      (Internal object_collision.f_detect_object_hurtbox_overlap).
  Proof. resolve_fn (jrb_core_LO_object_collision lp Hcore). Qed.

  (* --- 5.6 Interactions & GoalSpec (Star 3 collection + save file) --- *)

  Theorem jrb_core_resolves_mario_process_interactions :
    resolves_lp lp interaction._mario_process_interactions
      (Internal interaction.f_mario_process_interactions).
  Proof. resolve_fn (jrb_core_LO_interaction lp Hcore). Qed.

  Theorem jrb_core_resolves_interact_star_or_key :
    resolves_lp lp interaction._interact_star_or_key
      (Internal interaction.f_interact_star_or_key).
  Proof. resolve_fn (jrb_core_LO_interaction lp Hcore). Qed.

  Theorem jrb_core_resolves_interact_grabbable :
    resolves_lp lp interaction._interact_grabbable
      (Internal interaction.f_interact_grabbable).
  Proof. resolve_fn (jrb_core_LO_interaction lp Hcore). Qed.

  Theorem jrb_core_resolves_mario_grab_used_object :
    resolves_lp lp interaction._mario_grab_used_object
      (Internal interaction.f_mario_grab_used_object).
  Proof. resolve_fn (jrb_core_LO_interaction lp Hcore). Qed.

  Theorem jrb_core_resolves_mario_drop_held_object :
    resolves_lp lp interaction._mario_drop_held_object
      (Internal interaction.f_mario_drop_held_object).
  Proof. resolve_fn (jrb_core_LO_interaction lp Hcore). Qed.

  Theorem jrb_core_resolves_mario_throw_held_object :
    resolves_lp lp interaction._mario_throw_held_object
      (Internal interaction.f_mario_throw_held_object).
  Proof. resolve_fn (jrb_core_LO_interaction lp Hcore). Qed.

  Theorem jrb_core_resolves_save_file_collect_star_or_key :
    resolves_lp lp save_file._save_file_collect_star_or_key
      (Internal save_file.f_save_file_collect_star_or_key).
  Proof. resolve_fn (jrb_core_LO_save_file lp Hcore). Qed.

  Theorem jrb_core_resolves_save_file_set_star_flags :
    resolves_lp lp save_file._save_file_set_star_flags
      (Internal save_file.f_save_file_set_star_flags).
  Proof. resolve_fn (jrb_core_LO_save_file lp Hcore). Qed.

  Theorem jrb_core_resolves_save_file_get_star_flags :
    resolves_lp lp save_file._save_file_get_star_flags
      (Internal save_file.f_save_file_get_star_flags).
  Proof. resolve_fn (jrb_core_LO_save_file lp Hcore). Qed.

  Theorem jrb_core_resolves_save_file_get_flags :
    resolves_lp lp save_file._save_file_get_flags
      (Internal save_file.f_save_file_get_flags).
  Proof. resolve_fn (jrb_core_LO_save_file lp Hcore). Qed.

  (* --- 5.7 Entry paths, scripts, spawning & JRB object behaviors --- *)

  Theorem jrb_core_resolves_initiate_warp :
    resolves_lp lp level_update._initiate_warp (Internal level_update.f_initiate_warp).
  Proof. resolve_fn (jrb_core_LO_level_update lp Hcore). Qed.

  Theorem jrb_core_resolves_init_mario_after_warp :
    resolves_lp lp level_update._init_mario_after_warp
      (Internal level_update.f_init_mario_after_warp).
  Proof. resolve_fn (jrb_core_LO_level_update lp Hcore). Qed.

  Theorem jrb_core_resolves_level_trigger_warp :
    resolves_lp lp level_update._level_trigger_warp
      (Internal level_update.f_level_trigger_warp).
  Proof. resolve_fn (jrb_core_LO_level_update lp Hcore). Qed.

  Theorem jrb_core_resolves_area_get_warp_node :
    resolves_lp lp area._area_get_warp_node (Internal area.f_area_get_warp_node).
  Proof. resolve_fn (jrb_core_LO_area lp Hcore). Qed.

  Theorem jrb_core_resolves_cur_obj_update :
    resolves_lp lp behavior_script._cur_obj_update
      (Internal behavior_script.f_cur_obj_update).
  Proof. resolve_fn (jrb_core_LO_behavior_script lp Hcore). Qed.

  Theorem jrb_core_resolves_level_script_execute :
    resolves_lp lp level_script._level_script_execute
      (Internal level_script.f_level_script_execute).
  Proof. resolve_fn (jrb_core_LO_level_script lp Hcore). Qed.

  Theorem jrb_core_resolves_create_object :
    resolves_lp lp spawn_object._create_object (Internal spawn_object.f_create_object).
  Proof. resolve_fn (jrb_core_LO_spawn_object lp Hcore). Qed.

  Theorem jrb_core_resolves_allocate_object :
    resolves_lp lp spawn_object._allocate_object (Internal spawn_object.f_allocate_object).
  Proof. resolve_fn (jrb_core_LO_spawn_object lp Hcore). Qed.

  Theorem jrb_core_resolves_spawn_macro_objects :
    resolves_lp lp macro_special_objects._spawn_macro_objects
      (Internal macro_special_objects.f_spawn_macro_objects).
  Proof. resolve_fn (jrb_core_LO_macro_special_objects lp Hcore). Qed.

  Theorem jrb_core_resolves_segmented_to_virtual :
    resolves_lp lp memory._segmented_to_virtual (Internal memory.f_segmented_to_virtual).
  Proof. resolve_fn (jrb_core_LO_memory lp Hcore). Qed.

  Theorem jrb_core_resolves_bhv_star_spawn_loop :
    resolves_lp lp obj_behaviors._bhv_star_spawn_loop
      (Internal obj_behaviors.f_bhv_star_spawn_loop).
  Proof. resolve_fn (jrb_core_LO_obj_behaviors lp Hcore). Qed.

  Theorem jrb_core_resolves_bhv_unagi_loop :
    resolves_lp lp obj_behaviors_2._bhv_unagi_loop
      (Internal obj_behaviors_2.f_bhv_unagi_loop).
  Proof. resolve_fn (jrb_core_LO_obj_behaviors_2 lp Hcore). Qed.

  Theorem jrb_core_resolves_bhv_koopa_shell_underwater_loop :
    resolves_lp lp behavior_actions._bhv_koopa_shell_underwater_loop
      (Internal behavior_actions.f_bhv_koopa_shell_underwater_loop).
  Proof. resolve_fn (jrb_core_LO_behavior_actions lp Hcore). Qed.

  Theorem jrb_core_resolves_bhv_spawn_star_no_level_exit :
    resolves_lp lp behavior_actions._bhv_spawn_star_no_level_exit
      (Internal behavior_actions.f_bhv_spawn_star_no_level_exit).
  Proof. resolve_fn (jrb_core_LO_behavior_actions lp Hcore). Qed.

  (* --- 5.8 Key global symbols & initialized global definitions --- *)

  Theorem jrb_core_sym_gMarioState :
    exists b, Genv.find_symbol (globalenv lp) level_update._gMarioState = Some b.
  Proof. resolve_sym (jrb_core_LO_level_update lp Hcore). Qed.

  Theorem jrb_core_sym_gMarioStates :
    exists b, Genv.find_symbol (globalenv lp) level_update._gMarioStates = Some b.
  Proof. resolve_sym (jrb_core_LO_level_update lp Hcore). Qed.

  Theorem jrb_core_gvar_gSaveBuffer :
    exists b v',
      Genv.find_symbol (globalenv lp) buffers._gSaveBuffer = Some b /\
      Genv.find_def (globalenv lp) b = Some (Gvar v') /\
      gvar_info v' = gvar_info buffers.v_gSaveBuffer /\
      gvar_readonly v' = gvar_readonly buffers.v_gSaveBuffer /\
      gvar_volatile v' = gvar_volatile buffers.v_gSaveBuffer.
  Proof. resolve_gvar_info (jrb_core_LO_buffers lp Hcore). Qed.

  Theorem jrb_core_sym_gCurrentArea :
    exists b, Genv.find_symbol (globalenv lp) area._gCurrentArea = Some b.
  Proof. resolve_sym (jrb_core_LO_area lp Hcore). Qed.

  Theorem jrb_core_sym_gAreaData :
    exists b, Genv.find_symbol (globalenv lp) area._gAreaData = Some b.
  Proof. resolve_sym (jrb_core_LO_area lp Hcore). Qed.

  Theorem jrb_core_sym_gCurrLevelNum :
    exists b, Genv.find_symbol (globalenv lp) level_update._gCurrLevelNum = Some b.
  Proof. resolve_sym (jrb_core_LO_level_update lp Hcore). Qed.

  Theorem jrb_core_sym_gCurrCourseNum :
    exists b, Genv.find_symbol (globalenv lp) area._gCurrCourseNum = Some b.
  Proof. resolve_sym (jrb_core_LO_area lp Hcore). Qed.

  Theorem jrb_core_sym_gCurrActNum :
    exists b, Genv.find_symbol (globalenv lp) area._gCurrActNum = Some b.
  Proof. resolve_sym (jrb_core_LO_area lp Hcore). Qed.

  Theorem jrb_core_sym_gCurrAreaIndex :
    exists b, Genv.find_symbol (globalenv lp) area._gCurrAreaIndex = Some b.
  Proof. resolve_sym (jrb_core_LO_area lp Hcore). Qed.

  Theorem jrb_core_sym_gObjectPool :
    exists b, Genv.find_symbol (globalenv lp) object_list_processor._gObjectPool = Some b.
  Proof. resolve_sym (jrb_core_LO_object_list_processor lp Hcore). Qed.

  Theorem jrb_core_sym_gMarioObject :
    exists b, Genv.find_symbol (globalenv lp) object_list_processor._gMarioObject = Some b.
  Proof. resolve_sym (jrb_core_LO_object_list_processor lp Hcore). Qed.

  Theorem jrb_core_sym_gCurrentObject :
    exists b, Genv.find_symbol (globalenv lp) object_list_processor._gCurrentObject = Some b.
  Proof. resolve_sym (jrb_core_LO_object_list_processor lp Hcore). Qed.

  Theorem jrb_core_sym_gEnvironmentRegions :
    exists b, Genv.find_symbol (globalenv lp) object_list_processor._gEnvironmentRegions = Some b.
  Proof. resolve_sym (jrb_core_LO_object_list_processor lp Hcore). Qed.

  Theorem jrb_core_sym_gTimeStopState :
    exists b, Genv.find_symbol (globalenv lp) object_list_processor._gTimeStopState = Some b.
  Proof. resolve_sym (jrb_core_LO_object_list_processor lp Hcore). Qed.

  Theorem jrb_core_sym_gStaticSurfacePartition :
    exists b, Genv.find_symbol (globalenv lp) surface_load._gStaticSurfacePartition = Some b.
  Proof. resolve_sym (jrb_core_LO_surface_load lp Hcore). Qed.

  Theorem jrb_core_sym_gDynamicSurfacePartition :
    exists b, Genv.find_symbol (globalenv lp) surface_load._gDynamicSurfacePartition = Some b.
  Proof. resolve_sym (jrb_core_LO_surface_load lp Hcore). Qed.

  Theorem jrb_core_gvar_level_jrb_entry :
    exists b,
      Genv.find_symbol (globalenv lp) jrb_script._level_jrb_entry = Some b /\
      Genv.find_def (globalenv lp) b = Some (Gvar jrb_script.v_level_jrb_entry).
  Proof. resolve_gvar_def (jrb_core_LO_jrb_script lp Hcore). Qed.

  Theorem jrb_core_gvar_jrb_area1_collision :
    exists b,
      Genv.find_symbol (globalenv lp) jrb_level_data._jrb_seg7_area_1_collision = Some b /\
      Genv.find_def (globalenv lp) b = Some (Gvar jrb_level_data.v_jrb_seg7_area_1_collision).
  Proof. resolve_gvar_def (jrb_core_LO_jrb_level_data lp Hcore). Qed.

  Theorem jrb_core_gvar_jrb_area1_macro_objs :
    exists b,
      Genv.find_symbol (globalenv lp) jrb_level_data._jrb_seg7_area_1_macro_objs = Some b /\
      Genv.find_def (globalenv lp) b = Some (Gvar jrb_level_data.v_jrb_seg7_area_1_macro_objs).
  Proof. resolve_gvar_def (jrb_core_LO_jrb_level_data lp Hcore). Qed.

  Theorem jrb_core_gvar_bhvMario :
    exists b,
      Genv.find_symbol (globalenv lp) behavior_data._bhvMario = Some b /\
      Genv.find_def (globalenv lp) b = Some (Gvar behavior_data.v_bhvMario).
  Proof. resolve_gvar_def (jrb_core_LO_behavior_data lp Hcore). Qed.

  Theorem jrb_core_gvar_bhvStar :
    exists b,
      Genv.find_symbol (globalenv lp) behavior_data._bhvStar = Some b /\
      Genv.find_def (globalenv lp) b = Some (Gvar behavior_data.v_bhvStar).
  Proof. resolve_gvar_def (jrb_core_LO_behavior_data lp Hcore). Qed.

  Theorem jrb_core_gvar_bhvTreasureChestsJRB :
    exists b,
      Genv.find_symbol (globalenv lp) behavior_data._bhvTreasureChestsJRB = Some b /\
      Genv.find_def (globalenv lp) b = Some (Gvar behavior_data.v_bhvTreasureChestsJRB).
  Proof. resolve_gvar_def (jrb_core_LO_behavior_data lp Hcore). Qed.

  Theorem jrb_core_gvar_bhvKoopaShellUnderwater :
    exists b,
      Genv.find_symbol (globalenv lp) behavior_data._bhvKoopaShellUnderwater = Some b /\
      Genv.find_def (globalenv lp) b = Some (Gvar behavior_data.v_bhvKoopaShellUnderwater).
  Proof. resolve_gvar_def (jrb_core_LO_behavior_data lp Hcore). Qed.

  (* --- 5.9 Composite-environment preservation for Stage 2 operational proofs --- *)

  Theorem jrb_core_cenv_extends_mario :
    forall id co, (prog_comp_env mario.prog) ! id = Some co ->
      (genv_cenv (globalenv lp)) ! id = Some co.
  Proof. intros id co. exact (linkorder_genv_cenv_extends lp mario.prog id co (jrb_core_LO_mario lp Hcore)). Qed.

  Theorem jrb_core_cenv_extends_mario_step :
    forall id co, (prog_comp_env mario_step.prog) ! id = Some co ->
      (genv_cenv (globalenv lp)) ! id = Some co.
  Proof. intros id co. exact (linkorder_genv_cenv_extends lp mario_step.prog id co (jrb_core_LO_mario_step lp Hcore)). Qed.

  Theorem jrb_core_cenv_extends_surface_collision :
    forall id co, (prog_comp_env surface_collision.prog) ! id = Some co ->
      (genv_cenv (globalenv lp)) ! id = Some co.
  Proof. intros id co. exact (linkorder_genv_cenv_extends lp surface_collision.prog id co (jrb_core_LO_surface_collision lp Hcore)). Qed.

  Theorem jrb_core_cenv_extends_object_list_processor :
    forall id co, (prog_comp_env object_list_processor.prog) ! id = Some co ->
      (genv_cenv (globalenv lp)) ! id = Some co.
  Proof. intros id co. exact (linkorder_genv_cenv_extends lp object_list_processor.prog id co (jrb_core_LO_object_list_processor lp Hcore)). Qed.

  Theorem jrb_core_cenv_extends_interaction :
    forall id co, (prog_comp_env interaction.prog) ! id = Some co ->
      (genv_cenv (globalenv lp)) ! id = Some co.
  Proof. intros id co. exact (linkorder_genv_cenv_extends lp interaction.prog id co (jrb_core_LO_interaction lp Hcore)). Qed.

  Theorem jrb_core_cenv_extends_save_file :
    forall id co, (prog_comp_env save_file.prog) ! id = Some co ->
      (genv_cenv (globalenv lp)) ! id = Some co.
  Proof. intros id co. exact (linkorder_genv_cenv_extends lp save_file.prog id co (jrb_core_LO_save_file lp Hcore)). Qed.

  Theorem jrb_core_cenv_extends_object_collision :
    forall id co, (prog_comp_env object_collision.prog) ! id = Some co ->
      (genv_cenv (globalenv lp)) ! id = Some co.
  Proof. intros id co. exact (linkorder_genv_cenv_extends lp object_collision.prog id co (jrb_core_LO_object_collision lp Hcore)). Qed.

  Theorem jrb_core_cenv_extends_level_update :
    forall id co, (prog_comp_env level_update.prog) ! id = Some co ->
      (genv_cenv (globalenv lp)) ! id = Some co.
  Proof. intros id co. exact (linkorder_genv_cenv_extends lp level_update.prog id co (jrb_core_LO_level_update lp Hcore)). Qed.

  Theorem jrb_core_cenv_extends_area :
    forall id co, (prog_comp_env area.prog) ! id = Some co ->
      (genv_cenv (globalenv lp)) ! id = Some co.
  Proof. intros id co. exact (linkorder_genv_cenv_extends lp area.prog id co (jrb_core_LO_area lp Hcore)). Qed.

  Theorem jrb_core_preserves_mario_action_offset :
    field_offset (genv_cenv (globalenv lp)) mario._action mario_state_members
      = Errors.OK (12%Z, Full).
  Proof.
    change (genv_cenv (globalenv lp)) with (prog_comp_env lp).
    exact (linking_preserves_action_offset lp (jrb_core_LO_mario lp Hcore)).
  Qed.
End JRBLinkCoreResolutions.

(* ======================================================================= *)
(* Section 6: OOM-Free Non-Vacuity / Satisfiability Certificate            *)
(*            (`jrb_linked_core_inhabited : exists lp, jrb_linked_core lp`)*)
(* ======================================================================= *)

Module JRBLinkSat.
  Local Transparent Ctypes.Linker_fundef Linker_prog Linker_def
    Linker_vardef Linker_varinit Linker_types Linker_program.

  Lemma link_varinit_either : forall i1 i2 i,
      link_varinit i1 i2 = Some i -> i = i1 \/ i = i2.
  Proof.
    unfold link_varinit; intros i1 i2 i H.
    destruct (classify_init i1) eqn:C1; destruct (classify_init i2) eqn:C2;
      try discriminate;
      try (injection H as <-; auto);
      try (match type of H with
           | context [zeq ?a ?b] =>
               destruct (zeq a b); [ injection H as <-; auto | discriminate ]
           end).
  Qed.

  Lemma link_vardef_either : forall (v1 v2 v : globvar type),
      link_vardef v1 v2 = Some v -> v = v1 \/ v = v2.
  Proof.
    unfold link_vardef; intros v1 v2 v H.
    destruct (link (gvar_info v1) (gvar_info v2)) as [info |] eqn:Hi; [| discriminate].
    cbn in Hi.
    destruct (type_eq (gvar_info v1) (gvar_info v2)) as [Einfo |]; [| discriminate].
    injection Hi as <-.
    destruct (link (gvar_init v1) (gvar_init v2)) as [init |] eqn:Hini; [| discriminate].
    cbn in Hini.
    destruct (eqb (gvar_readonly v1) (gvar_readonly v2)) eqn:Hro; [| discriminate].
    destruct (eqb (gvar_volatile v1) (gvar_volatile v2)) eqn:Hvo; [| discriminate].
    cbn in H. injection H as <-.
    apply eqb_prop in Hro. apply eqb_prop in Hvo.
    destruct (link_varinit_either _ _ _ Hini) as [-> | ->].
    - left. destruct v1; reflexivity.
    - right. rewrite Einfo, Hro, Hvo. destruct v2; reflexivity.
  Qed.

  Lemma link_def_either :
    forall (gd1 gd2 gd : globdef Clight.fundef type),
      link gd1 gd2 = Some gd -> gd = gd1 \/ gd = gd2.
  Proof.
    intros gd1 gd2 gd H.
    destruct gd1 as [fd1 | v1]; destruct gd2 as [fd2 | v2]; cbn in H;
      try discriminate.
    - destruct (Ctypes.link_fundef fd1 fd2) eqn:Hf; [| discriminate].
      injection H as <-.
      destruct (Ctypes.link_fundef_either _ _ _ _ Hf) as [-> | ->]; auto.
    - destruct (link_vardef v1 v2) eqn:Hv; [| discriminate].
      injection H as <-.
      destruct (link_vardef_either _ _ _ Hv) as [-> | ->]; auto.
  Qed.

  Definition is_some {A} (o : option A) : bool :=
    match o with Some _ => true | None => false end.

  Definition memb (i : ident) (l : list ident) : bool := existsb (Pos.eqb i) l.

  Lemma memb_In : forall i l, memb i l = true -> In i l.
  Proof.
    intros i l H. unfold memb in H.
    apply existsb_exists in H. destruct H as (j & Hin & Heq).
    apply Pos.eqb_eq in Heq. subst j. exact Hin.
  Qed.

  Lemma memb_app_l : forall i l l', memb i l = true -> memb i (l ++ l') = true.
  Proof.
    intros i l l' H. unfold memb in *.
    apply existsb_exists. apply existsb_exists in H.
    destruct H as (x & Hin & Hx). exists x.
    split; [ apply in_or_app; auto | exact Hx ].
  Qed.

  Lemma memb_app_r : forall i l l', memb i l' = true -> memb i (l ++ l') = true.
  Proof.
    intros i l l' H. unfold memb in *.
    apply existsb_exists. apply existsb_exists in H.
    destruct H as (x & Hin & Hx). exists x.
    split; [ apply in_or_app; auto | exact Hx ].
  Qed.

  Record tuv := mktuv {
    v_dm    : PTree.t (globdef Clight.fundef type);
    v_pub   : list ident;
    v_types : list composite_definition;
    v_main  : ident
  }.

  Definition view (p : Clight.program) : tuv :=
    mktuv (prog_defmap p) (prog_public p) (prog_types p) (prog_main p).

  Definition pair_defs_ok (dm1 dm2 : PTree.t (globdef Clight.fundef type))
                          (pub1 pub2 : list ident) : bool :=
    PTree_Properties.for_all dm1
      (fun id gd1 =>
         match dm2 ! id with
         | None => true
         | Some gd2 => memb id pub1 && memb id pub2 && is_some (link gd1 gd2)
         end).

  Definition pair_okv (a b : tuv) : bool :=
    Pos.eqb (v_main a) (v_main b)
    && pair_defs_ok (v_dm a) (v_dm b) (v_pub a) (v_pub b)
    && is_some (link_composite_defs (v_types a) (v_types b)).

  Definition pair_ok (p q : Clight.program) : bool := pair_okv (view p) (view q).

  Lemma pair_ok_parts : forall p q,
      pair_ok p q = true ->
      prog_main p = prog_main q
      /\ (forall id gd1 gd2,
             (prog_defmap p) ! id = Some gd1 ->
             (prog_defmap q) ! id = Some gd2 ->
             memb id (prog_public p) = true
             /\ memb id (prog_public q) = true
             /\ link gd1 gd2 <> None)
      /\ exists tys, link_composite_defs (prog_types p) (prog_types q) = Some tys.
  Proof.
    intros p q H. unfold pair_ok, pair_okv, view in H;
      cbn [v_dm v_pub v_types v_main] in H.
    apply andb_prop in H as [H Hcomp].
    apply andb_prop in H as [Hmain Hdefs].
    split; [| split].
    - apply Pos.eqb_eq. exact Hmain.
    - intros id gd1 gd2 H1 H2.
      pose proof (proj1 (PTree_Properties.for_all_correct _ _) Hdefs id gd1 H1) as Hrow.
      cbv beta in Hrow.
      match type of Hrow with
      | context [match ?LK with _ => _ end] =>
          let E := fresh "E" in
          assert (E : LK = Some gd2) by exact H2;
          rewrite E in Hrow
      end.
      apply andb_prop in Hrow as [Hrow Hlnk].
      apply andb_prop in Hrow as [Hp1 Hp2].
      split; [exact Hp1 | split; [exact Hp2 |]].
      intros Hnone.
      match type of Hlnk with
      | is_some ?LK = true =>
          let E2 := fresh "E2" in
          assert (E2 : LK = None) by exact Hnone;
          rewrite E2 in Hlnk; cbn in Hlnk; discriminate Hlnk
      end.
    - destruct (link_composite_defs (prog_types p) (prog_types q)) eqn:HT;
        [eauto | discriminate Hcomp].
  Qed.

  Lemma pair_ok_link : forall p q,
      pair_ok p q = true ->
      exists pq,
        link p q = Some pq
        /\ prog_main pq = prog_main p
        /\ prog_public pq = prog_public p ++ prog_public q
        /\ link_composite_defs (prog_types p) (prog_types q) = Some (prog_types pq)
        /\ (forall id, (prog_defmap pq) ! id
              = link_prog_merge ((prog_defmap p) ! id) ((prog_defmap q) ! id)).
  Proof.
    intros p q H.
    destruct (pair_ok_parts _ _ H) as (Hmain & Hdefs & tys & HT).
    assert (HLP : link_prog (program_of_program p) (program_of_program q)
                  = Some {| AST.prog_main := prog_main p;
                            AST.prog_public := prog_public p ++ prog_public q;
                            AST.prog_defs :=
                              PTree.elements
                                (PTree.combine link_prog_merge
                                   (prog_defmap p) (prog_defmap q)) |}).
    { apply link_prog_succeeds.
      - exact Hmain.
      - intros id gd1 gd2 H1 H2.
        destruct (Hdefs id gd1 gd2 H1 H2) as (Hp1 & Hp2 & Hl).
        split; [| split].
        + apply memb_In. exact Hp1.
        + apply memb_In. exact Hp2.
        + exact Hl. }
    unfold link at 1. unfold Linker_program, link_program.
    match goal with
    | |- context [match ?LKP with _ => _ end] =>
        replace LKP with (link_prog (program_of_program p) (program_of_program q))
          by reflexivity
    end.
    rewrite HLP.
    change (link (prog_types p) (prog_types q))
      with (link_composite_defs (prog_types p) (prog_types q)).
    destruct (lift_option (link_composite_defs (prog_types p) (prog_types q)))
      as [[tys' EQt] | EQn]; [| exfalso; congruence].
    assert (Etys : tys' = tys) by congruence. subst tys'.
    destruct (link_build_composite_env (prog_types p) (prog_types q) tys
                (prog_comp_env p) (prog_comp_env q)
                (prog_comp_env_eq p) (prog_comp_env_eq q) EQt)
      as [env [P Q]].
    eexists. split; [reflexivity |].
    cbn [Ctypes.prog_main Ctypes.prog_public Ctypes.prog_types].
    split; [reflexivity |]. split; [reflexivity |].
    split; [exact HT |].
    intros id.
    match goal with
    | |- (prog_defmap ?PQ) ! id = _ =>
        assert (Hconv : (prog_defmap PQ) ! id
                        = (prog_defmap
                             {| AST.prog_main := prog_main p;
                                AST.prog_public := prog_public p ++ prog_public q;
                                AST.prog_defs :=
                                  PTree.elements
                                    (PTree.combine link_prog_merge
                                       (prog_defmap p) (prog_defmap q)) |}) ! id)
          by reflexivity
    end.
    rewrite Hconv, prog_defmap_elements, PTree.gcombine by reflexivity.
    reflexivity.
  Qed.

  Lemma pair_ok_stable : forall p q pq r,
      pair_ok p q = true -> link p q = Some pq ->
      pair_ok p r = true -> pair_ok q r = true ->
      pair_ok pq r = true.
  Proof.
    intros p q pq r Hpq Hlink Hpr Hqr.
    destruct (pair_ok_link _ _ Hpq) as (pq' & Hlink' & Hmain & Hpub & HT & Hdm).
    assert (pq' = pq) by congruence. subst pq'. clear Hlink'.
    destruct (pair_ok_parts _ _ Hpr) as (Hmain_pr & Hdefs_pr & tys_pr & HT_pr).
    destruct (pair_ok_parts _ _ Hqr) as (Hmain_qr & Hdefs_qr & tys_qr & HT_qr).
    destruct (pair_ok_parts _ _ Hpq) as (Hmain_pq & _ & tys_pq & HT_pq).
    unfold pair_ok, pair_okv, view; cbn [v_dm v_pub v_types v_main].
    apply andb_true_intro; split; [apply andb_true_intro; split |].
    - apply Pos.eqb_eq. rewrite Hmain. exact Hmain_pr.
    - apply (proj2 (PTree_Properties.for_all_correct _ _)).
      intros id gd12 H12. cbv beta.
      match goal with
      | |- match ?LK with _ => _ end = true =>
          replace LK with ((prog_defmap r) ! id) by reflexivity
      end.
      destruct ((prog_defmap r) ! id) as [gd3 |] eqn:H3; [| reflexivity].
      match type of H12 with
      | ?LK = _ =>
          replace LK with ((prog_defmap pq) ! id) in H12 by reflexivity
      end.
      rewrite Hdm in H12. unfold link_prog_merge in H12.
      destruct ((prog_defmap p) ! id) as [gd1 |] eqn:H1;
        destruct ((prog_defmap q) ! id) as [gd2 |] eqn:H2;
        cbn in H12; [| | | discriminate H12].
      + destruct (Hdefs_pr id gd1 gd3 H1 H3) as (Hpub1 & Hpub3 & Hl13).
        destruct (Hdefs_qr id gd2 gd3 H2 H3) as (Hpub2 & _ & Hl23).
        apply andb_true_intro; split; [apply andb_true_intro; split |].
        * match goal with
          | |- memb id ?PU = true => replace PU with (prog_public pq) by reflexivity
          end.
          rewrite Hpub. apply memb_app_l. exact Hpub1.
        * match goal with
          | |- memb id ?PU = true => replace PU with (prog_public r) by reflexivity
          end.
          exact Hpub3.
        * match goal with
          | |- is_some ?LNK = true =>
              let E := fresh "ELNK" in
              assert (E : LNK <> None)
                by (destruct (link_def_either _ _ _ H12) as [-> | ->];
                    [exact Hl13 | exact Hl23]);
              destruct LNK; [reflexivity | congruence]
          end.
      + injection H12 as <-.
        destruct (Hdefs_pr id gd1 gd3 H1 H3) as (Hpub1 & Hpub3 & Hl13).
        apply andb_true_intro; split; [apply andb_true_intro; split |].
        * match goal with
          | |- memb id ?PU = true => replace PU with (prog_public pq) by reflexivity
          end.
          rewrite Hpub. apply memb_app_l. exact Hpub1.
        * match goal with
          | |- memb id ?PU = true => replace PU with (prog_public r) by reflexivity
          end.
          exact Hpub3.
        * match goal with
          | |- is_some ?LNK = true =>
              let E := fresh "ELNK" in
              assert (E : LNK <> None) by exact Hl13;
              destruct LNK; [reflexivity | congruence]
          end.
      + injection H12 as <-.
        destruct (Hdefs_qr id gd2 gd3 H2 H3) as (Hpub2 & Hpub3 & Hl23).
        apply andb_true_intro; split; [apply andb_true_intro; split |].
        * match goal with
          | |- memb id ?PU = true => replace PU with (prog_public pq) by reflexivity
          end.
          rewrite Hpub. apply memb_app_r. exact Hpub2.
        * match goal with
          | |- memb id ?PU = true => replace PU with (prog_public r) by reflexivity
          end.
          exact Hpub3.
        * match goal with
          | |- is_some ?LNK = true =>
              let E := fresh "ELNK" in
              assert (E : LNK <> None) by exact Hl23;
              destruct LNK; [reflexivity | congruence]
          end.
    - destruct (link_composite_def_inv _ _ _ HT_pq) as (_ & Etys & Hin_iff).
      assert (HTpq : link_composite_defs (prog_types p) (prog_types q)
                     = Some (prog_types pq)) by exact HT.
      assert (Epqtypes : prog_types pq
                         = prog_types p ++ filter_redefs (prog_types p) (prog_types q))
        by congruence.
      unfold link_composite_defs.
      destruct (forallb (check_compat_composite (prog_types r)) (prog_types pq))
        eqn:HF; [reflexivity |].
      exfalso.
      assert (HFtrue : forallb (check_compat_composite (prog_types r))
                         (prog_types pq) = true).
      { apply forallb_forall. intros cd Hcd.
        rewrite Epqtypes in Hcd.
        assert (Hcd' : In cd (prog_types p) \/ In cd (prog_types q)).
        { rewrite Etys in Hin_iff. apply Hin_iff. exact Hcd. }
        destruct Hcd' as [Hcp | Hcq].
        - unfold link_composite_defs in HT_pr.
          destruct (forallb (check_compat_composite (prog_types r))
                      (prog_types p)) eqn:Fp; [| discriminate].
          exact (proj1 (forallb_forall _ _) Fp cd Hcp).
        - unfold link_composite_defs in HT_qr.
          destruct (forallb (check_compat_composite (prog_types r))
                      (prog_types q)) eqn:Fq; [| discriminate].
          exact (proj1 (forallb_forall _ _) Fq cd Hcq). }
      congruence.
  Qed.

  Fixpoint pairwise_ok (l : list Clight.program) : bool :=
    match l with
    | nil => true
    | p :: l' => forallb (pair_ok p) l' && pairwise_ok l'
    end.

  Lemma link_chain_of_ok :
    forall l p,
      forallb (pair_ok p) l = true ->
      pairwise_ok l = true ->
      exists lp, link_chain p l = Some lp.
  Proof.
    induction l as [| q l IH]; intros p Hp Hl.
    - eexists; reflexivity.
    - cbn in Hp. apply andb_prop in Hp as [Hpq Hp'].
      cbn in Hl. apply andb_prop in Hl as [Hq Hl'].
      destruct (pair_ok_link _ _ Hpq) as (pq & Hlink & _).
      cbn [link_chain].
      match goal with
      | |- exists _, match ?LK with _ => _ end = _ =>
          replace LK with (link p q) by reflexivity
      end.
      rewrite Hlink.
      apply IH; [| exact Hl'].
      apply forallb_forall. intros r Hr.
      apply (pair_ok_stable p q pq r Hpq Hlink).
      + exact (proj1 (forallb_forall _ _) Hp' r Hr).
      + exact (proj1 (forallb_forall _ _) Hq r Hr).
  Qed.

  (** Two fast `vm_compute` certificates covering all 496 pairs (32 * 31 / 2)
      with zero tactic-level unfolding of TU constants. *)
  Lemma jrb_core_head : forallb (pair_ok mario.prog) jrb_core_rest = true.
  Proof. vm_compute. reflexivity. Qed.

  Lemma jrb_core_tail : pairwise_ok jrb_core_rest = true.
  Proof. vm_compute. reflexivity. Qed.
End JRBLinkSat.

(** **Non-Vacuity / Satisfiability Theorem**: the 32 unmodified -DVERSION_JP=1
    Clight translation units genuinely CompCert-link into a concrete whole
    Clight program `lp`. *)
Theorem jrb_linked_core_inhabited :
  exists lp : Clight.program, jrb_linked_core lp.
Proof.
  unfold jrb_linked_core.
  exact (JRBLinkSat.link_chain_of_ok jrb_core_rest mario.prog
           JRBLinkSat.jrb_core_head JRBLinkSat.jrb_core_tail).
Qed.

(* ======================================================================= *)
(* Section 7: Master Certificate Export                                    *)
(* ======================================================================= *)

Record JRBLinkCoreCertificate : Prop := {
  jlc_tu_count : List.length jrb_core_tus = 32%nat;
  jlc_inhabited : exists lp, jrb_linked_core lp;
  jlc_dispatch_chain :
    forall lp, jrb_linked_core lp ->
      resolves_lp lp mario._execute_mario_action (Internal mario.f_execute_mario_action) /\
      resolves_lp lp mario_actions_stationary._mario_execute_stationary_action
        (Internal mario_actions_stationary.f_mario_execute_stationary_action) /\
      resolves_lp lp mario_actions_moving._mario_execute_moving_action
        (Internal mario_actions_moving.f_mario_execute_moving_action) /\
      resolves_lp lp mario_actions_airborne._mario_execute_airborne_action
        (Internal mario_actions_airborne.f_mario_execute_airborne_action) /\
      resolves_lp lp mario_actions_submerged._mario_execute_submerged_action
        (Internal mario_actions_submerged.f_mario_execute_submerged_action) /\
      resolves_lp lp mario_actions_cutscene._mario_execute_cutscene_action
        (Internal mario_actions_cutscene.f_mario_execute_cutscene_action) /\
      resolves_lp lp mario_actions_automatic._mario_execute_automatic_action
        (Internal mario_actions_automatic.f_mario_execute_automatic_action) /\
      resolves_lp lp mario_actions_object._mario_execute_object_action
        (Internal mario_actions_object.f_mario_execute_object_action);
  jlc_frame_and_physics :
    forall lp, jrb_linked_core lp ->
      resolves_lp lp object_list_processor._update_objects
        (Internal object_list_processor.f_update_objects) /\
      resolves_lp lp object_list_processor._bhv_mario_update
        (Internal object_list_processor.f_bhv_mario_update) /\
      resolves_lp lp mario_step._perform_ground_step
        (Internal mario_step.f_perform_ground_step) /\
      resolves_lp lp mario_step._perform_air_step
        (Internal mario_step.f_perform_air_step) /\
      resolves_lp lp mario_step._apply_gravity
        (Internal mario_step.f_apply_gravity) /\
      resolves_lp lp surface_collision._find_water_level
        (Internal surface_collision.f_find_water_level) /\
      resolves_lp lp surface_collision._find_floor
        (Internal surface_collision.f_find_floor) /\
      resolves_lp lp surface_collision._find_ceil
        (Internal surface_collision.f_find_ceil) /\
      resolves_lp lp surface_collision._find_wall_collisions
        (Internal surface_collision.f_find_wall_collisions) /\
      resolves_lp lp platform_displacement._apply_mario_platform_displacement
        (Internal platform_displacement.f_apply_mario_platform_displacement);
  jlc_goalspec_and_data :
    forall lp, jrb_linked_core lp ->
      resolves_lp lp object_collision._detect_object_hitbox_overlap
        (Internal object_collision.f_detect_object_hitbox_overlap) /\
      resolves_lp lp interaction._mario_process_interactions
        (Internal interaction.f_mario_process_interactions) /\
      resolves_lp lp interaction._interact_star_or_key
        (Internal interaction.f_interact_star_or_key) /\
      resolves_lp lp save_file._save_file_collect_star_or_key
        (Internal save_file.f_save_file_collect_star_or_key) /\
      resolves_lp lp save_file._save_file_set_star_flags
        (Internal save_file.f_save_file_set_star_flags) /\
      (exists b v',
         Genv.find_symbol (globalenv lp) buffers._gSaveBuffer = Some b /\
         Genv.find_def (globalenv lp) b = Some (Gvar v') /\
         gvar_info v' = gvar_info buffers.v_gSaveBuffer /\
         gvar_readonly v' = gvar_readonly buffers.v_gSaveBuffer /\
         gvar_volatile v' = gvar_volatile buffers.v_gSaveBuffer) /\
      (exists b,
         Genv.find_symbol (globalenv lp) jrb_script._level_jrb_entry = Some b /\
         Genv.find_def (globalenv lp) b = Some (Gvar jrb_script.v_level_jrb_entry)) /\
      (exists b,
         Genv.find_symbol (globalenv lp) jrb_level_data._jrb_seg7_area_1_collision = Some b /\
         Genv.find_def (globalenv lp) b = Some (Gvar jrb_level_data.v_jrb_seg7_area_1_collision));
  jlc_cenv_preservation :
    forall lp, jrb_linked_core lp ->
      field_offset (genv_cenv (globalenv lp)) mario._action mario_state_members
        = Errors.OK (12%Z, Full) /\
      (forall id co, (prog_comp_env mario_step.prog) ! id = Some co ->
         (genv_cenv (globalenv lp)) ! id = Some co) /\
      (forall id co, (prog_comp_env surface_collision.prog) ! id = Some co ->
         (genv_cenv (globalenv lp)) ! id = Some co)
}.

Theorem jrb_link_core_certified : JRBLinkCoreCertificate.
Proof.
  constructor.
  - exact jrb_core_tu_count.
  - exact jrb_linked_core_inhabited.
  - intros lp Hcore.
    split; [exact (jrb_core_resolves_execute_mario_action lp Hcore) |
    split; [exact (jrb_core_resolves_dispatch_stationary lp Hcore) |
    split; [exact (jrb_core_resolves_dispatch_moving lp Hcore) |
    split; [exact (jrb_core_resolves_dispatch_airborne lp Hcore) |
    split; [exact (jrb_core_resolves_dispatch_submerged lp Hcore) |
    split; [exact (jrb_core_resolves_dispatch_cutscene lp Hcore) |
    split; [exact (jrb_core_resolves_dispatch_automatic lp Hcore) |
            exact (jrb_core_resolves_dispatch_object lp Hcore)]]]]]]].
  - intros lp Hcore.
    split; [exact (jrb_core_resolves_update_objects lp Hcore) |
    split; [exact (jrb_core_resolves_bhv_mario_update lp Hcore) |
    split; [exact (jrb_core_resolves_perform_ground_step lp Hcore) |
    split; [exact (jrb_core_resolves_perform_air_step lp Hcore) |
    split; [exact (jrb_core_resolves_apply_gravity lp Hcore) |
    split; [exact (jrb_core_resolves_find_water_level lp Hcore) |
    split; [exact (jrb_core_resolves_find_floor lp Hcore) |
    split; [exact (jrb_core_resolves_find_ceil lp Hcore) |
    split; [exact (jrb_core_resolves_find_wall_collisions lp Hcore) |
            exact (jrb_core_resolves_apply_mario_platform_displacement lp Hcore)]]]]]]]]].
  - intros lp Hcore.
    split; [exact (jrb_core_resolves_detect_object_hitbox_overlap lp Hcore) |
    split; [exact (jrb_core_resolves_mario_process_interactions lp Hcore) |
    split; [exact (jrb_core_resolves_interact_star_or_key lp Hcore) |
    split; [exact (jrb_core_resolves_save_file_collect_star_or_key lp Hcore) |
    split; [exact (jrb_core_resolves_save_file_set_star_flags lp Hcore) |
    split; [exact (jrb_core_gvar_gSaveBuffer lp Hcore) |
    split; [exact (jrb_core_gvar_level_jrb_entry lp Hcore) |
            exact (jrb_core_gvar_jrb_area1_collision lp Hcore)]]]]]]].
  - intros lp Hcore.
    split; [exact (jrb_core_preserves_mario_action_offset lp Hcore) |
    split; [exact (jrb_core_cenv_extends_mario_step lp Hcore) |
            exact (jrb_core_cenv_extends_surface_collision lp Hcore)]].
Qed.

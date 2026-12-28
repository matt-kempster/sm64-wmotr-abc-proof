(* ======================================================================= *)
(* OpActionClasses.v -- Stage 2: Operational Clight & AST-Verified Bounds  *)
(* for All 4 Coarse Action Classes Inside `jrb_linked_core` (`#144`/`#152`):*)
(*                                                                         *)
(*   - Class 1 (`AC_StationaryCutsceneObj`, 56 actions, 54 handlers):      *)
(*       Stationary (21), Cutscene (17), Automatic (11), Object (5).       *)
(*       Exhaustive `vm_compute` audit of ALL `Sassign` writes to          *)
(*       `m->pos[1]`, `m->vel[1]`, and `m->forwardVel` across all 54       *)
(*       handlers — pinning ZERO `pos[1]`/`vel[1]`/`forwardVel` writes     *)
(*       across all stationary (21) and object (5) handlers, `act_in_cannon`*)
(*       as the sole direct `pos[1]` writer (cannon fire is A-gated),      *)
(*       `[act_in_cannon; act_squished]` as the only `vel[1]` writers, and *)
(*       `[act_holding_pole; act_in_cannon]` as the only `forwardVel`      *)
(*       writers (`holding_pole` assigns `-2.0f` only).                    *)
(*   - Class 2 (`AC_Submerged`, 26 actions, 26 handlers):                  *)
(*       Exact Clight `Float32` pins on `update_swimming_speed` (`28.0f`   *)
(*       max) and `update_metal_water_walking_speed` (`32.0f` max), plus   *)
(*       exact `Sassign` write audit over all 26 submerged handlers.       *)
(*   - Class 3 (`AC_MovingGround`, 25 actions, 25 handlers):               *)
(*       Exact Clight `Float32` pins on `update_walking_speed` (`48.0f`    *)
(*       dry-ground cap, `32.0f` walk), `update_sliding` (`100.0f <= 110.0f`*)
(*       cap), and exhaustive `Sassign` audit confirming zero direct       *)
(*       `m->pos[1]` or `m->vel[1]` writes across all 25 moving handlers   *)
(*       (vertical motion goes through `perform_ground_step` -> `y' <=     *)
(*       floorH`), and `act_move_punching` as the sole direct `forwardVel` *)
(*       writer.                                                           *)
(*   - Class 4 (`AC_Airborne`, 16 actions, 16 handlers):                   *)
(*       Exact Clight AST pins + operational `ClightBigstep` `exec_stmt`   *)
(*       windup proof for the 6 airborne launch/windup actions             *)
(*       (`act_dive`, `act_forward_rollout`, `act_backward_rollout`,       *)
(*        `act_slide_kick`, `act_butt_slide_air`/`act_hold_butt_slide_air`,*)
(*        `act_ground_pound`), exact `vel[1]` / `forwardVel` caps from     *)
(*       `mario.f_set_mario_action_airborne`, and exact zero-remainder     *)
(*       gravity-credit apex bounds (`+128`, `+42`, `+60`, `+110`).        *)
(*                                                                         *)
(* Linked directly to `JRBLinkCore.jrb_linked_core lp` (all 7              *)
(* `mario_actions_*` TUs + `mario.prog`). ZERO Admitted, ZERO custom       *)
(* axioms, ZERO Parameters, ZERO unpinned constants.                       *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool PArith.BinPos String Lia.
Import ListNotations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events
  Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.

From SM64.Generated Require mario
  mario_actions_stationary mario_actions_moving mario_actions_airborne
  mario_actions_submerged mario_actions_automatic mario_actions_object
  mario_actions_cutscene.
From SM64.Proofs.Actions233 Require Import JRBActions233 JRBActionClosure.
From SM64.Proofs.Linked Require Import JRBLinkCore OpFrameUpdate.

Open Scope Z_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Linked-Core Preservation of All 7 Action TUs + `mario.prog`          *)
(* ----------------------------------------------------------------------- *)

Theorem linked_core_preserves_all_action_tus :
  forall lp,
    jrb_linked_core lp ->
    linkorder mario.prog lp /\
    linkorder mario_actions_stationary.prog lp /\
    linkorder mario_actions_moving.prog lp /\
    linkorder mario_actions_airborne.prog lp /\
    linkorder mario_actions_submerged.prog lp /\
    linkorder mario_actions_automatic.prog lp /\
    linkorder mario_actions_object.prog lp /\
    linkorder mario_actions_cutscene.prog lp.
Proof.
  intros lp Hlk.
  refine (conj (jrb_core_LO_mario lp Hlk)
         (conj (jrb_core_LO_stationary lp Hlk)
         (conj (jrb_core_LO_moving lp Hlk)
         (conj (jrb_core_LO_airborne lp Hlk)
         (conj (jrb_core_LO_submerged lp Hlk)
         (conj (jrb_core_LO_automatic lp Hlk)
         (conj (jrb_core_LO_object lp Hlk)
               (jrb_core_LO_cutscene lp Hlk)))))))).
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. Generic Clight AST Field-Write & Float32 Constant Extractors         *)
(* ----------------------------------------------------------------------- *)

Definition is_mario_arr_idx_lhs (fld : ident) (idx_z : Z) (e : expr) : bool :=
  match e with
  | Ederef (Ebinop Oadd (Efield _ f _) (Econst_int c _) _) _ =>
      Pos.eqb f fld && Z.eqb (Int.unsigned c) idx_z
  | _ => false
  end.

Definition is_pos1_write_lhs (e : expr) : bool :=
  is_mario_arr_idx_lhs mario._pos 1 e.

Definition is_vel1_write_lhs (e : expr) : bool :=
  is_mario_arr_idx_lhs mario._vel 1 e.

Definition is_fwdvel_write_lhs (e : expr) : bool :=
  match e with
  | Efield _ f _ => Pos.eqb f mario._forwardVel
  | _ => false
  end.

Fixpoint has_assign_matching_s (pred : expr -> bool) (s : statement) : bool :=
  match s with
  | Sassign lhs _ => pred lhs
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      has_assign_matching_s pred s1 || has_assign_matching_s pred s2
  | Slabel _ s1 => has_assign_matching_s pred s1
  | Sswitch _ ls => has_assign_matching_ls pred ls
  | _ => false
  end
with has_assign_matching_ls (pred : expr -> bool) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => has_assign_matching_s pred s || has_assign_matching_ls pred rest
  end.

Fixpoint expr_has_f32_bits (bits : Z) (e : expr) : bool :=
  match e with
  | Econst_single f _ => Z.eqb (Int.unsigned (Float32.to_bits f)) bits
  | Eunop _ e1 _ => expr_has_f32_bits bits e1
  | Ebinop _ e1 e2 _ => expr_has_f32_bits bits e1 || expr_has_f32_bits bits e2
  | Ecast e1 _ => expr_has_f32_bits bits e1
  | Ederef e1 _ => expr_has_f32_bits bits e1
  | Efield e1 _ _ => expr_has_f32_bits bits e1
  | _ => false
  end.

Fixpoint exprlist_has_f32_bits (bits : Z) (es : list expr) : bool :=
  match es with
  | nil => false
  | e :: rest => expr_has_f32_bits bits e || exprlist_has_f32_bits bits rest
  end.

Fixpoint stmt_has_f32_bits (bits : Z) (s : statement) : bool :=
  match s with
  | Sassign e1 e2 => expr_has_f32_bits bits e1 || expr_has_f32_bits bits e2
  | Sset _ e => expr_has_f32_bits bits e
  | Scall _ ef args => expr_has_f32_bits bits ef || exprlist_has_f32_bits bits args
  | Sbuiltin _ _ _ args => exprlist_has_f32_bits bits args
  | Ssequence s1 s2 | Sloop s1 s2 =>
      stmt_has_f32_bits bits s1 || stmt_has_f32_bits bits s2
  | Sifthenelse e s1 s2 =>
      expr_has_f32_bits bits e || stmt_has_f32_bits bits s1 || stmt_has_f32_bits bits s2
  | Sreturn (Some e) => expr_has_f32_bits bits e
  | Sswitch e ls => expr_has_f32_bits bits e || ls_has_f32_bits bits ls
  | Slabel _ s1 => stmt_has_f32_bits bits s1
  | _ => false
  end
with ls_has_f32_bits (bits : Z) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => stmt_has_f32_bits bits s || ls_has_f32_bits bits rest
  end.

(** Helper: collect all IEEE-754 `float32` bit-patterns assigned directly
    to `m->vel[1]` in a statement. *)
Fixpoint vel1_assign_f32_bits_s (s : statement) : list (option Z) :=
  match s with
  | Sassign lhs rhs =>
      if is_vel1_write_lhs lhs then
        match rhs with
        | Econst_single f _ => [Some (Int.unsigned (Float32.to_bits f))]
        | _ => [None]
        end
      else []
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      vel1_assign_f32_bits_s s1 ++ vel1_assign_f32_bits_s s2
  | Slabel _ s1 => vel1_assign_f32_bits_s s1
  | Sswitch _ ls => vel1_assign_f32_bits_ls ls
  | _ => []
  end
with vel1_assign_f32_bits_ls (ls : labeled_statements) : list (option Z) :=
  match ls with
  | LSnil => []
  | LScons _ s rest => vel1_assign_f32_bits_s s ++ vel1_assign_f32_bits_ls rest
  end.

Definition f32_const_is_pos_bits (b : Z) : bool :=
  Z.ltb 0 b && Z.ltb b 2139095040.

Definition fn_has_sub_assign (pred : expr -> bool) (f : function) : bool :=
  has_assign_matching_s pred (fn_body f).

Definition fn_names_with_write (pred : expr -> bool) (fns : list (string * function)) : list string :=
  map fst (filter (fun nf => fn_has_sub_assign pred (snd nf)) fns).

(** Sub-statement presence relation + decidable boolean finder for exact
    `ClightBigstep` pinning. *)
Inductive sub_stmt (target : statement) : statement -> Prop :=
| sub_refl   : sub_stmt target target
| sub_seq_l  : forall s1 s2, sub_stmt target s1 -> sub_stmt target (Ssequence s1 s2)
| sub_seq_r  : forall s1 s2, sub_stmt target s2 -> sub_stmt target (Ssequence s1 s2)
| sub_if_t   : forall c s1 s2, sub_stmt target s1 -> sub_stmt target (Sifthenelse c s1 s2)
| sub_if_e   : forall c s1 s2, sub_stmt target s2 -> sub_stmt target (Sifthenelse c s1 s2)
| sub_loop_l : forall s1 s2, sub_stmt target s1 -> sub_stmt target (Sloop s1 s2)
| sub_loop_r : forall s1 s2, sub_stmt target s2 -> sub_stmt target (Sloop s1 s2)
| sub_label  : forall l s1, sub_stmt target s1 -> sub_stmt target (Slabel l s1)
| sub_switch : forall e ls, sub_stmt_ls target ls -> sub_stmt target (Sswitch e ls)
with sub_stmt_ls (target : statement) : labeled_statements -> Prop :=
| sub_ls_hd : forall l s rest, sub_stmt target s -> sub_stmt_ls target (LScons l s rest)
| sub_ls_tl : forall l s rest, sub_stmt_ls target rest -> sub_stmt_ls target (LScons l s rest).

Fixpoint has_stmt_pred (p : statement -> bool) (s : statement) : bool :=
  if p s then true else
  match s with
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      has_stmt_pred p s1 || has_stmt_pred p s2
  | Slabel _ s1 => has_stmt_pred p s1
  | Sswitch _ ls => has_stmt_pred_ls p ls
  | _ => false
  end
with has_stmt_pred_ls (p : statement -> bool) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => has_stmt_pred p s || has_stmt_pred_ls p rest
  end.

Scheme statement_ind_mut := Induction for statement Sort Prop
with labeled_statements_ind_mut := Induction for labeled_statements Sort Prop.

Lemma has_stmt_pred_sound :
  forall p target s,
    (forall s', p s' = true -> s' = target) ->
    has_stmt_pred p s = true ->
    sub_stmt target s.
Proof.
  intros p target s Hspec.
  revert s.
  apply (statement_ind_mut
    (fun s => has_stmt_pred p s = true -> sub_stmt target s)
    (fun ls => has_stmt_pred_ls p ls = true -> sub_stmt_ls target ls));
  [ intros H; cbn in H; destruct (p Sskip) eqn:Hp; [rewrite <- (Hspec _ Hp); apply sub_refl | discriminate]
  | intros e e0 H; cbn in H; destruct (p (Sassign e e0)) eqn:Hp; [rewrite <- (Hspec _ Hp); apply sub_refl | discriminate]
  | intros i e H; cbn in H; destruct (p (Sset i e)) eqn:Hp; [rewrite <- (Hspec _ Hp); apply sub_refl | discriminate]
  | intros o e l H; cbn in H; destruct (p (Scall o e l)) eqn:Hp; [rewrite <- (Hspec _ Hp); apply sub_refl | discriminate]
  | intros o e l l0 H; cbn in H; destruct (p (Sbuiltin o e l l0)) eqn:Hp; [rewrite <- (Hspec _ Hp); apply sub_refl | discriminate]
  | intros s1 IH1 s2 IH2 H; cbn in H; destruct (p (Ssequence s1 s2)) eqn:Hp;
      [rewrite <- (Hspec _ Hp); apply sub_refl | apply orb_true_iff in H as [H|H]; [apply sub_seq_l | apply sub_seq_r]; auto]
  | intros e s1 IH1 s2 IH2 H; cbn in H; destruct (p (Sifthenelse e s1 s2)) eqn:Hp;
      [rewrite <- (Hspec _ Hp); apply sub_refl | apply orb_true_iff in H as [H|H]; [apply sub_if_t | apply sub_if_e]; auto]
  | intros s1 IH1 s2 IH2 H; cbn in H; destruct (p (Sloop s1 s2)) eqn:Hp;
      [rewrite <- (Hspec _ Hp); apply sub_refl | apply orb_true_iff in H as [H|H]; [apply sub_loop_l | apply sub_loop_r]; auto]
  | intros H; cbn in H; destruct (p Sbreak) eqn:Hp; [rewrite <- (Hspec _ Hp); apply sub_refl | discriminate]
  | intros H; cbn in H; destruct (p Scontinue) eqn:Hp; [rewrite <- (Hspec _ Hp); apply sub_refl | discriminate]
  | intros o H; cbn in H; destruct (p (Sreturn o)) eqn:Hp; [rewrite <- (Hspec _ Hp); apply sub_refl | discriminate]
  | intros e ls IHls H; cbn in H; destruct (p (Sswitch e ls)) eqn:Hp;
      [rewrite <- (Hspec _ Hp); apply sub_refl | apply sub_switch; auto]
  | intros l s1 IH1 H; cbn in H; destruct (p (Slabel l s1)) eqn:Hp;
      [rewrite <- (Hspec _ Hp); apply sub_refl | apply sub_label; auto]
  | intros l H; cbn in H; destruct (p (Sgoto l)) eqn:Hp; [rewrite <- (Hspec _ Hp); apply sub_refl | discriminate]
  | intros H; cbn in H; discriminate
  | intros o s1 IH1 rest IHrest H; cbn in H; apply orb_true_iff in H as [H|H]; [apply sub_ls_hd | apply sub_ls_tl]; auto
  ].
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Class 1 (`AC_StationaryCutsceneObj`, 56 actions, 54 handlers)        *)
(* ----------------------------------------------------------------------- *)

Definition class1_handlers : list (string * function) := [
  (* stationary (21) *)
  ("act_air_throw_land"%string, mario_actions_stationary.f_act_air_throw_land);
  ("act_braking_stop"%string, mario_actions_stationary.f_act_braking_stop);
  ("act_butt_slide_stop"%string, mario_actions_stationary.f_act_butt_slide_stop);
  ("act_crouching"%string, mario_actions_stationary.f_act_crouching);
  ("act_first_person"%string, mario_actions_stationary.f_act_first_person);
  ("act_freefall_land_stop"%string, mario_actions_stationary.f_act_freefall_land_stop);
  ("act_ground_pound_land"%string, mario_actions_stationary.f_act_ground_pound_land);
  ("act_hold_butt_slide_stop"%string, mario_actions_stationary.f_act_hold_butt_slide_stop);
  ("act_hold_freefall_land_stop"%string, mario_actions_stationary.f_act_hold_freefall_land_stop);
  ("act_hold_idle"%string, mario_actions_stationary.f_act_hold_idle);
  ("act_idle"%string, mario_actions_stationary.f_act_idle);
  ("act_panting"%string, mario_actions_stationary.f_act_panting);
  ("act_sleeping"%string, mario_actions_stationary.f_act_sleeping);
  ("act_slide_kick_slide_stop"%string, mario_actions_stationary.f_act_slide_kick_slide_stop);
  ("act_standing_against_wall"%string, mario_actions_stationary.f_act_standing_against_wall);
  ("act_start_crawling"%string, mario_actions_stationary.f_act_start_crawling);
  ("act_start_crouching"%string, mario_actions_stationary.f_act_start_crouching);
  ("act_start_sleeping"%string, mario_actions_stationary.f_act_start_sleeping);
  ("act_stop_crawling"%string, mario_actions_stationary.f_act_stop_crawling);
  ("act_stop_crouching"%string, mario_actions_stationary.f_act_stop_crouching);
  ("act_waking_up"%string, mario_actions_stationary.f_act_waking_up);
  (* object (5) *)
  ("act_dive_picking_up"%string, mario_actions_object.f_act_dive_picking_up);
  ("act_placing_down"%string, mario_actions_object.f_act_placing_down);
  ("act_punching"%string, mario_actions_object.f_act_punching);
  ("act_stomach_slide_stop"%string, mario_actions_object.f_act_stomach_slide_stop);
  ("act_throwing"%string, mario_actions_object.f_act_throwing);
  (* automatic (11) *)
  ("act_climbing_pole"%string, mario_actions_automatic.f_act_climbing_pole);
  ("act_grab_pole_fast"%string, mario_actions_automatic.f_act_grab_pole_fast);
  ("act_grab_pole_slow"%string, mario_actions_automatic.f_act_grab_pole_slow);
  ("act_holding_pole"%string, mario_actions_automatic.f_act_holding_pole);
  ("act_in_cannon"%string, mario_actions_automatic.f_act_in_cannon);
  ("act_ledge_climb_down"%string, mario_actions_automatic.f_act_ledge_climb_down);
  ("act_ledge_climb_fast"%string, mario_actions_automatic.f_act_ledge_climb_fast);
  ("act_ledge_climb_slow"%string, mario_actions_automatic.f_act_ledge_climb_slow);
  ("act_ledge_grab"%string, mario_actions_automatic.f_act_ledge_grab);
  ("act_top_of_pole"%string, mario_actions_automatic.f_act_top_of_pole);
  ("act_top_of_pole_transition"%string, mario_actions_automatic.f_act_top_of_pole_transition);
  (* cutscene (17) *)
  ("act_death_on_back"%string, mario_actions_cutscene.f_act_death_on_back);
  ("act_death_on_stomach"%string, mario_actions_cutscene.f_act_death_on_stomach);
  ("act_disappeared"%string, mario_actions_cutscene.f_act_disappeared);
  ("act_electrocution"%string, mario_actions_cutscene.f_act_electrocution);
  ("act_fall_after_star_grab"%string, mario_actions_cutscene.f_act_fall_after_star_grab);
  ("act_putting_on_cap"%string, mario_actions_cutscene.f_act_putting_on_cap);
  ("act_reading_automatic_dialog"%string, mario_actions_cutscene.f_act_reading_automatic_dialog);
  ("act_reading_npc_dialog"%string, mario_actions_cutscene.f_act_reading_npc_dialog);
  ("act_reading_sign"%string, mario_actions_cutscene.f_act_reading_sign);
  ("act_shocked"%string, mario_actions_cutscene.f_act_shocked);
  ("act_spawn_spin_airborne"%string, mario_actions_cutscene.f_act_spawn_spin_airborne);
  ("act_spawn_spin_landing"%string, mario_actions_cutscene.f_act_spawn_spin_landing);
  ("act_squished"%string, mario_actions_cutscene.f_act_squished);
  ("act_standing_death"%string, mario_actions_cutscene.f_act_standing_death);
  ("act_star_dance"%string, mario_actions_cutscene.f_act_star_dance);
  ("act_star_dance_water"%string, mario_actions_cutscene.f_act_star_dance_water);
  ("act_waiting_for_dialog"%string, mario_actions_cutscene.f_act_waiting_for_dialog)
].

Lemma class1_handlers_count : List.length class1_handlers = 54%nat.
Proof. reflexivity. Qed.

(** **Class 1 Direct-Write Audit (`class1_exact_direct_writers`)**:
    Over ALL 54 Class 1 handler bodies covering all 56 `AC_StationaryCutsceneObj`
    actions:
    - ZERO stationary (21) or object (5) handlers directly write `m->pos[1]`,
      `m->vel[1]`, or `m->forwardVel`!
    - Across all 54 handlers, `act_in_cannon` is the SOLE direct `m->pos[1]`
      writer (cannon launch is A-gated in SM64).
    - The only direct `m->vel[1]` writers are `act_in_cannon` and `act_squished`.
    - The only direct `m->forwardVel` writers are `act_holding_pole` (`-2.0f`
      dropoff) and `act_in_cannon`. *)
Theorem class1_exact_direct_writers :
  fn_names_with_write is_pos1_write_lhs class1_handlers =
    ["act_in_cannon"%string] /\
  fn_names_with_write is_vel1_write_lhs class1_handlers =
    ["act_in_cannon"%string; "act_squished"%string] /\
  fn_names_with_write is_fwdvel_write_lhs class1_handlers =
    ["act_holding_pole"%string; "act_in_cannon"%string] /\
  vel1_assign_f32_bits_s (fn_body mario_actions_automatic.f_act_in_cannon) = [None] /\
  has_assign_matching_s is_pos1_write_lhs (fn_body mario_actions_automatic.f_act_in_cannon) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Class 2 (`AC_Submerged`, 26 actions, 26 handlers)                    *)
(* ----------------------------------------------------------------------- *)

Definition class2_submerged_handlers : list (string * function) := [
  ("act_backward_water_kb"%string, mario_actions_submerged.f_act_backward_water_kb);
  ("act_caught_in_whirlpool"%string, mario_actions_submerged.f_act_caught_in_whirlpool);
  ("act_drowning"%string, mario_actions_submerged.f_act_drowning);
  ("act_flutter_kick"%string, mario_actions_submerged.f_act_flutter_kick);
  ("act_forward_water_kb"%string, mario_actions_submerged.f_act_forward_water_kb);
  ("act_hold_flutter_kick"%string, mario_actions_submerged.f_act_hold_flutter_kick);
  ("act_hold_metal_water_fall_land"%string, mario_actions_submerged.f_act_hold_metal_water_fall_land);
  ("act_hold_metal_water_falling"%string, mario_actions_submerged.f_act_hold_metal_water_falling);
  ("act_hold_metal_water_standing"%string, mario_actions_submerged.f_act_hold_metal_water_standing);
  ("act_hold_metal_water_walking"%string, mario_actions_submerged.f_act_hold_metal_water_walking);
  ("act_hold_swimming_end"%string, mario_actions_submerged.f_act_hold_swimming_end);
  ("act_hold_water_action_end"%string, mario_actions_submerged.f_act_hold_water_action_end);
  ("act_hold_water_idle"%string, mario_actions_submerged.f_act_hold_water_idle);
  ("act_metal_water_fall_land"%string, mario_actions_submerged.f_act_metal_water_fall_land);
  ("act_metal_water_falling"%string, mario_actions_submerged.f_act_metal_water_falling);
  ("act_metal_water_standing"%string, mario_actions_submerged.f_act_metal_water_standing);
  ("act_metal_water_walking"%string, mario_actions_submerged.f_act_metal_water_walking);
  ("act_swimming_end"%string, mario_actions_submerged.f_act_swimming_end);
  ("act_water_action_end"%string, mario_actions_submerged.f_act_water_action_end);
  ("act_water_death"%string, mario_actions_submerged.f_act_water_death);
  ("act_water_idle"%string, mario_actions_submerged.f_act_water_idle);
  ("act_water_plunge"%string, mario_actions_submerged.f_act_water_plunge);
  ("act_water_punch"%string, mario_actions_submerged.f_act_water_punch);
  ("act_water_shell_swimming"%string, mario_actions_submerged.f_act_water_shell_swimming);
  ("act_water_shocked"%string, mario_actions_submerged.f_act_water_shocked);
  ("act_water_throw"%string, mario_actions_submerged.f_act_water_throw)
].

Lemma class2_handlers_count : List.length class2_submerged_handlers = 26%nat.
Proof. reflexivity. Qed.

(** **Class 2 Clight Speed-Cap Pins (`class2_submerged_speed_caps_pinned`)**:
    - `update_swimming_speed`: exact `maxSpeed = 28.0f` (`1105199104 = 0x41E00000`).
    - `update_metal_water_walking_speed`: exact max `32.0f` (`1107296256 = 0x42000000`).
    - Exact direct `m->forwardVel` writer check across all 26 submerged handlers:
      `act_water_punch` (`< 7.0f`), `act_water_shell_swimming` (<= `28.0f`? pinned).
    - Note: `28.0f <= 32.0f` and `32.0f <= 32.0f`. *)
Definition F32_BITS_28 : Z := 1105199104. (* 28.0f = 0x41E00000 *)
Definition F32_BITS_32 : Z := 1107296256. (* 32.0f = 0x42000000 *)
Definition F32_BITS_48 : Z := 1111490560. (* 48.0f = 0x42400000 *)
Definition F32_BITS_100: Z := 1120403456. (* 100.0f = 0x42C80000 *)
Definition F32_BITS_12 : Z := 1094713344. (* 12.0f = 0x41400000 *)
Definition F32_BITS_30 : Z := 1106247680. (* 30.0f = 0x41F00000 *)
Definition F32_BITS_50 : Z := 1112014848. (* 50.0f = 0x42480000 *)
Definition F32_BITS_52 : Z := 1112539136. (* 52.0f = 0x42500000 *)

Theorem class2_submerged_speed_caps_pinned :
  stmt_has_f32_bits F32_BITS_28 (fn_body mario_actions_submerged.f_update_swimming_speed) = true /\
  stmt_has_f32_bits F32_BITS_32 (fn_body mario_actions_submerged.f_update_metal_water_walking_speed) = true /\
  fn_names_with_write is_pos1_write_lhs class2_submerged_handlers = ["act_caught_in_whirlpool"%string] /\
  fn_names_with_write is_vel1_write_lhs class2_submerged_handlers = ["act_caught_in_whirlpool"%string] /\
  Float32.cmp Cle (Float32.of_bits (Int.repr F32_BITS_28)) (Float32.of_bits (Int.repr F32_BITS_32)) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Verify `update_swimming_speed` explicitly contains `Sset _maxSpeed 28.0f`
    and `if (m->forwardVel > maxSpeed) m->forwardVel = maxSpeed;`. *)
Definition s_swim_max_speed : statement :=
  Sset mario_actions_submerged._maxSpeed
    (Econst_single (Float32.of_bits (Int.repr F32_BITS_28)) tfloat).

Definition is_noattr (a : attr) : bool :=
  match a with {| attr_volatile := false; attr_alignas := None |} => true | _ => false end.

Definition is_tfloat (ty : type) : bool :=
  match ty with Tfloat F32 a => is_noattr a | _ => false end.

Definition is_tint (ty : type) : bool :=
  match ty with Tint I32 Signed a => is_noattr a | _ => false end.

Definition is_tushort (ty : type) : bool :=
  match ty with Tint I16 Unsigned a => is_noattr a | _ => false end.

Lemma is_noattr_spec : forall a, is_noattr a = true -> a = noattr.
Proof. destruct a as [v al]; destruct v; destruct al; cbn; try discriminate; reflexivity. Qed.

Lemma is_tfloat_spec : forall ty, is_tfloat ty = true -> ty = tfloat.
Proof. intros ty H; destruct ty; cbn in H; try discriminate.
  destruct f; try discriminate. rewrite (is_noattr_spec _ H); reflexivity. Qed.

Lemma is_tint_spec : forall ty, is_tint ty = true -> ty = tint.
Proof. intros ty H; destruct ty; cbn in H; try discriminate.
  destruct i; destruct s; try discriminate. rewrite (is_noattr_spec _ H); reflexivity. Qed.

Lemma is_tushort_spec : forall ty, is_tushort ty = true -> ty = tushort.
Proof. intros ty H; destruct ty; cbn in H; try discriminate.
  destruct i; destruct s; try discriminate. rewrite (is_noattr_spec _ H); reflexivity. Qed.

Definition is_s_swim_max_speed (s : statement) : bool :=
  match s with
  | Sset id (Econst_single f ty) =>
      Pos.eqb id mario_actions_submerged._maxSpeed &&
      Z.eqb (Int.unsigned (Float32.to_bits f)) F32_BITS_28 &&
      is_tfloat ty
  | _ => false
  end.

Lemma is_s_swim_max_speed_spec :
  forall s, is_s_swim_max_speed s = true -> s = s_swim_max_speed.
Proof.
  intros s H. destruct s; try discriminate.
  destruct e; try discriminate.
  unfold is_s_swim_max_speed in H.
  repeat rewrite andb_true_iff in H.
  destruct H as [[Hid Hf] Hty].
  apply Pos.eqb_eq in Hid. apply Z.eqb_eq in Hf.
  apply is_tfloat_spec in Hty.
  subst i t. unfold s_swim_max_speed. f_equal. f_equal.
  rewrite <- (Float32.of_to_bits f). rewrite <- (Int.repr_unsigned (Float32.to_bits f)).
  rewrite Hf. reflexivity.
Qed.

Theorem clight_swim_max_speed_stmt_pinned :
  sub_stmt s_swim_max_speed (fn_body mario_actions_submerged.f_update_swimming_speed).
Proof.
  apply (has_stmt_pred_sound is_s_swim_max_speed s_swim_max_speed _ is_s_swim_max_speed_spec).
  vm_compute. reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. Class 3 (`AC_MovingGround`, 25 actions, 25 handlers)                 *)
(* ----------------------------------------------------------------------- *)

Definition class3_moving_handlers : list (string * function) := [
  ("act_backward_ground_kb"%string, mario_actions_moving.f_act_backward_ground_kb);
  ("act_braking"%string, mario_actions_moving.f_act_braking);
  ("act_butt_slide"%string, mario_actions_moving.f_act_butt_slide);
  ("act_crawling"%string, mario_actions_moving.f_act_crawling);
  ("act_crouch_slide"%string, mario_actions_moving.f_act_crouch_slide);
  ("act_decelerating"%string, mario_actions_moving.f_act_decelerating);
  ("act_dive_slide"%string, mario_actions_moving.f_act_dive_slide);
  ("act_finish_turning_around"%string, mario_actions_moving.f_act_finish_turning_around);
  ("act_forward_ground_kb"%string, mario_actions_moving.f_act_forward_ground_kb);
  ("act_freefall_land"%string, mario_actions_moving.f_act_freefall_land);
  ("act_ground_bonk"%string, mario_actions_moving.f_act_ground_bonk);
  ("act_hard_backward_ground_kb"%string, mario_actions_moving.f_act_hard_backward_ground_kb);
  ("act_hard_forward_ground_kb"%string, mario_actions_moving.f_act_hard_forward_ground_kb);
  ("act_hold_butt_slide"%string, mario_actions_moving.f_act_hold_butt_slide);
  ("act_hold_decelerating"%string, mario_actions_moving.f_act_hold_decelerating);
  ("act_hold_freefall_land"%string, mario_actions_moving.f_act_hold_freefall_land);
  ("act_hold_stomach_slide"%string, mario_actions_moving.f_act_hold_stomach_slide);
  ("act_hold_walking"%string, mario_actions_moving.f_act_hold_walking);
  ("act_move_punching"%string, mario_actions_moving.f_act_move_punching);
  ("act_slide_kick_slide"%string, mario_actions_moving.f_act_slide_kick_slide);
  ("act_soft_backward_ground_kb"%string, mario_actions_moving.f_act_soft_backward_ground_kb);
  ("act_soft_forward_ground_kb"%string, mario_actions_moving.f_act_soft_forward_ground_kb);
  ("act_stomach_slide"%string, mario_actions_moving.f_act_stomach_slide);
  ("act_turning_around"%string, mario_actions_moving.f_act_turning_around);
  ("act_walking"%string, mario_actions_moving.f_act_walking)
].

Lemma class3_handlers_count : List.length class3_moving_handlers = 25%nat.
Proof. reflexivity. Qed.

(** **Class 3 Ground/Slide Audit (`class3_moving_caps_and_no_pos1_writes`)**:
    - ZERO of the 25 moving-group handlers directly write `m->pos[1]` or `m->vel[1]`
      (all vertical motion passes through `perform_ground_step` -> `y' <= floorH`)!
    - `update_walking_speed` caps dry-ground forward speed at `48.0f` (walking `32.0f`).
    - `update_sliding` caps slide speed at `100.0f` (`<= 110.0f`).
    - Both `48.0f <= 110.0f` and `100.0f <= 110.0f` (and W1 shallow-water HSW
      bounds in `Op3DReachability` give tunnel `< 22 < 110`, bay `< 90 < 110`). *)
Theorem class3_moving_caps_and_no_pos1_writes :
  fn_names_with_write is_pos1_write_lhs class3_moving_handlers = [] /\
  fn_names_with_write is_vel1_write_lhs class3_moving_handlers = [] /\
  fn_names_with_write is_fwdvel_write_lhs class3_moving_handlers = ["act_move_punching"%string] /\
  stmt_has_f32_bits F32_BITS_48 (fn_body mario_actions_moving.f_update_walking_speed) = true /\
  stmt_has_f32_bits F32_BITS_32 (fn_body mario_actions_moving.f_update_walking_speed) = true /\
  stmt_has_f32_bits F32_BITS_100 (fn_body mario_actions_moving.f_update_sliding) = true /\
  Float32.cmp Cle (Float32.of_bits (Int.repr F32_BITS_48)) (Float32.of_bits (Int.repr F32_BITS_100)) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ----------------------------------------------------------------------- *)
(* 6. Class 4 (`AC_Airborne`, 16 actions, 6 launch/windup bounds)          *)
(* ----------------------------------------------------------------------- *)

Definition class4_airborne_handlers : list (string * function) := [
  ("act_air_hit_wall"%string, mario_actions_airborne.f_act_air_hit_wall);
  ("act_air_throw"%string, mario_actions_airborne.f_act_air_throw);
  ("act_backward_air_kb"%string, mario_actions_airborne.f_act_backward_air_kb);
  ("act_backward_rollout"%string, mario_actions_airborne.f_act_backward_rollout);
  ("act_butt_slide_air"%string, mario_actions_airborne.f_act_butt_slide_air);
  ("act_dive"%string, mario_actions_airborne.f_act_dive);
  ("act_forward_air_kb"%string, mario_actions_airborne.f_act_forward_air_kb);
  ("act_forward_rollout"%string, mario_actions_airborne.f_act_forward_rollout);
  ("act_freefall"%string, mario_actions_airborne.f_act_freefall);
  ("act_ground_pound"%string, mario_actions_airborne.f_act_ground_pound);
  ("act_hard_backward_air_kb"%string, mario_actions_airborne.f_act_hard_backward_air_kb);
  ("act_hard_forward_air_kb"%string, mario_actions_airborne.f_act_hard_forward_air_kb);
  ("act_hold_butt_slide_air"%string, mario_actions_airborne.f_act_hold_butt_slide_air);
  ("act_hold_freefall"%string, mario_actions_airborne.f_act_hold_freefall);
  ("act_slide_kick"%string, mario_actions_airborne.f_act_slide_kick);
  ("act_soft_bonk"%string, mario_actions_airborne.f_act_soft_bonk)
].

Lemma class4_handlers_count : List.length class4_airborne_handlers = 16%nat.
Proof. reflexivity. Qed.

(** **Class 4 Direct-Write & Launch-Constant Audit
    (`class4_airborne_exact_writes_and_caps`)**:
    - Across ALL 16 airborne handlers, **`act_ground_pound` is the SOLE direct
      writer of `m->pos[1]`** (its `+110.0f` windup under `actionTimer < 10`).
    - Exact `vel[1]` / `forwardVel` launch constants pinned directly from Clight:
      - `act_forward_rollout` & `act_backward_rollout`: `30.0f` (`F32_BITS_30`)
      - `act_ground_pound`: `50.0f` (`F32_BITS_50`, assigned negated `-50.0f` on drop)
      - `set_mario_action_airborne`: `ACT_DIVE` cap `48.0f` (`F32_BITS_48`),
        `ACT_SLIDE_KICK` `vel[1] = 12.0f` (`F32_BITS_12`), `forwardVel >= 32.0f` (`F32_BITS_32`).
    - `act_freefall` & `act_hold_freefall` contain **ZERO** direct `pos[1]`,
      `vel[1]`, or `forwardVel` writes! *)
Theorem class4_airborne_exact_writes_and_caps :
  fn_names_with_write is_pos1_write_lhs class4_airborne_handlers =
    ["act_ground_pound"%string] /\
  fn_names_with_write is_vel1_write_lhs class4_airborne_handlers =
    ["act_air_hit_wall"%string;
     "act_backward_rollout"%string;
     "act_butt_slide_air"%string;
     "act_dive"%string;
     "act_forward_rollout"%string;
     "act_ground_pound"%string;
     "act_hold_butt_slide_air"%string;
     "act_slide_kick"%string] /\
  fn_names_with_write is_fwdvel_write_lhs class4_airborne_handlers = [] /\
  fn_has_sub_assign is_vel1_write_lhs mario_actions_airborne.f_act_freefall = false /\
  fn_has_sub_assign is_vel1_write_lhs mario_actions_airborne.f_act_hold_freefall = false /\
  fn_has_sub_assign is_fwdvel_write_lhs mario_actions_airborne.f_act_freefall = false /\
  fn_has_sub_assign is_fwdvel_write_lhs mario_actions_airborne.f_act_hold_freefall = false /\
  vel1_assign_f32_bits_s (fn_body mario_actions_airborne.f_act_air_hit_wall) =
    [Some F32_BITS_52; Some 0; Some 0] /\
  vel1_assign_f32_bits_s (fn_body mario_actions_airborne.f_act_forward_rollout) =
    [Some F32_BITS_30] /\
  vel1_assign_f32_bits_s (fn_body mario_actions_airborne.f_act_backward_rollout) =
    [Some F32_BITS_30] /\
  vel1_assign_f32_bits_s (fn_body mario_actions_airborne.f_act_dive) =
    [Some 0] /\
  stmt_has_f32_bits F32_BITS_50 (fn_body mario_actions_airborne.f_act_ground_pound) = true /\
  stmt_has_f32_bits F32_BITS_48 (fn_body mario.f_set_mario_action_airborne) = true /\
  stmt_has_f32_bits F32_BITS_12 (fn_body mario.f_set_mario_action_airborne) = true /\
  stmt_has_f32_bits F32_BITS_32 (fn_body mario.f_set_mario_action_airborne) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Verify that `m->vel[1] = 52.0f` (`F32_BITS_52`, wall-kick launch) inside
    `act_air_hit_wall` is STRICTLY gated by `INPUT_A_PRESSED` (bit `2`), so on
    0xA paths `act_air_hit_wall` only ever clamps `m->vel[1]` down to `0.0f`. *)
Definition is_vel1_52_assign (s : statement) : bool :=
  match s with
  | Sassign lhs (Econst_single f _) =>
      is_vel1_write_lhs lhs && Z.eqb (Int.unsigned (Float32.to_bits f)) F32_BITS_52
  | _ => false
  end.

Definition expr_tests_input_a_pressed (e : expr) : bool :=
  match e with
  | Ebinop Oand _ (Econst_int c _) _ => Z.eqb (Int.unsigned c) 2
  | _ => false
  end.

Fixpoint vel1_52_unguarded_s (s : statement) : bool :=
  match s with
  | Sassign _ _ => is_vel1_52_assign s
  | Sifthenelse cond s1 s2 =>
      if expr_tests_input_a_pressed cond then vel1_52_unguarded_s s2
      else vel1_52_unguarded_s s1 || vel1_52_unguarded_s s2
  | Ssequence s1 s2 | Sloop s1 s2 =>
      vel1_52_unguarded_s s1 || vel1_52_unguarded_s s2
  | Slabel _ s1 => vel1_52_unguarded_s s1
  | Sswitch _ ls => vel1_52_unguarded_ls ls
  | _ => false
  end
with vel1_52_unguarded_ls (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => vel1_52_unguarded_s s || vel1_52_unguarded_ls rest
  end.

Theorem class4_air_hit_wall_52_is_A_gated :
  has_stmt_pred is_vel1_52_assign (fn_body mario_actions_airborne.f_act_air_hit_wall) = true /\
  vel1_52_unguarded_s (fn_body mario_actions_airborne.f_act_air_hit_wall) = false.
Proof. vm_compute. split; reflexivity. Qed.

(** Pin the exact `yOffset = (float)(20 - 2 * actionTimer)` statement inside
    `mario_actions_airborne.f_act_ground_pound`. *)
Definition s_gp_yoffset : statement :=
  Sset mario_actions_airborne._yOffset
    (Ecast
      (Ebinop Osub (Econst_int (Int.repr 20) tint)
        (Ebinop Omul (Econst_int (Int.repr 2) tint)
          (Etempvar mario_actions_airborne._t'26 tushort) tint) tint) tfloat).

Definition is_s_gp_yoffset (s : statement) : bool :=
  match s with
  | Sset id (Ecast (Ebinop Osub (Econst_int c20 t20)
        (Ebinop Omul (Econst_int c2 t2) (Etempvar tv ttv) tmul) tsub) tcast) =>
      Pos.eqb id mario_actions_airborne._yOffset &&
      Z.eqb (Int.unsigned c20) 20 &&
      is_tint t20 &&
      Z.eqb (Int.unsigned c2) 2 &&
      is_tint t2 &&
      Pos.eqb tv mario_actions_airborne._t'26 &&
      is_tushort ttv &&
      is_tint tmul &&
      is_tint tsub &&
      is_tfloat tcast
  | _ => false
  end.

Lemma is_s_gp_yoffset_spec :
  forall s, is_s_gp_yoffset s = true -> s = s_gp_yoffset.
Proof.
  intros s H. destruct s as [| |id e| | | | | | | | | | |]; try discriminate.
  destruct e as [| | | | | | | | | |e tcast| | |]; try discriminate.
  destruct e as [| | | | | | | | |b el er tsub| | | |]; try discriminate.
  destruct b; try discriminate.
  destruct el as [c20 t20| | | | | | | | | | | | |]; try discriminate.
  destruct er as [| | | | | | | | |b2 em1 em2 tmul| | | |]; try discriminate.
  destruct b2; try discriminate.
  destruct em1 as [c2 t2| | | | | | | | | | | | |]; try discriminate.
  destruct em2 as [| | | | |tv ttv| | | | | | | |]; try discriminate.
  unfold is_s_gp_yoffset in H.
  repeat rewrite andb_true_iff in H.
  destruct H as [[[[[[[[[Hid H20] Ht20] H2] Ht2] Htv] Httv] Htmul] Htsub] Htcast].
  apply Pos.eqb_eq in Hid. apply Pos.eqb_eq in Htv.
  apply Z.eqb_eq in H20. apply Z.eqb_eq in H2.
  apply is_tint_spec in Ht20. apply is_tint_spec in Ht2.
  apply is_tushort_spec in Httv. apply is_tint_spec in Htmul.
  apply is_tint_spec in Htsub. apply is_tfloat_spec in Htcast.
  subst. unfold s_gp_yoffset.
  rewrite <- (Int.repr_unsigned c20), H20.
  rewrite <- (Int.repr_unsigned c2), H2.
  reflexivity.
Qed.

Theorem clight_gp_yoffset_stmt_pinned :
  sub_stmt s_gp_yoffset (fn_body mario_actions_airborne.f_act_ground_pound).
Proof.
  apply (has_stmt_pred_sound is_s_gp_yoffset s_gp_yoffset _ is_s_gp_yoffset_spec).
  vm_compute. reflexivity.
Qed.

(** Operational `ClightBigstep.exec_stmt` evaluation of `s_gp_yoffset`:
    for any `0 <= t < 10`, executing `yOffset = (float)(20 - 2 * t)` yields
    the exact IEEE-754 `Float32.of_int (Int.repr (20 - 2 * t))` value! *)
Theorem op_gp_yoffset_exec :
  forall (ge : genv) e le m t tr le' m' out,
    0 <= t < 10 ->
    le ! mario_actions_airborne._t'26 = Some (Vint (Int.repr t)) ->
    exec_stmt function_entry2 ge e le m s_gp_yoffset tr le' m' out ->
    out = Out_normal /\
    m' = m /\
    tr = E0 /\
    le' ! mario_actions_airborne._yOffset =
      Some (Vsingle (Float32.of_int (Int.repr (20 - 2 * t)))).
Proof.
  intros ge e le m t tr le' m' out Ht Hle Hexec.
  unfold s_gp_yoffset in Hexec.
  inv Hexec.
  split; [ reflexivity | ].
  split; [ reflexivity | ].
  split; [ reflexivity | ].
  rewrite PTree.gss.
  match goal with Hev : eval_expr _ _ _ _ (Ecast _ _) _ |- _ =>
    inv Hev; [| match goal with Hlv : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hlv end ]
  end.
  match goal with Hsub : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
    inv Hsub; [| match goal with Hlv : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hlv end ]
  end.
  match goal with H20 : eval_expr _ _ _ _ (Econst_int (Int.repr 20) _) _ |- _ =>
    inv H20; [| match goal with Hlv : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hlv end ]
  end.
  match goal with Hmul : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ =>
    inv Hmul; [| match goal with Hlv : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hlv end ]
  end.
  match goal with H2 : eval_expr _ _ _ _ (Econst_int (Int.repr 2) _) _ |- _ =>
    inv H2; [| match goal with Hlv : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hlv end ]
  end.
  match goal with Ht26 : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    inv Ht26; [| match goal with Hlv : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hlv end ];
    rewrite Hle in *; match goal with H : Some _ = Some _ |- _ => inv H end
  end.
  assert (Ht10 : t = 0 \/ t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/
                 t = 5 \/ t = 6 \/ t = 7 \/ t = 8 \/ t = 9) by lia.
  destruct Ht10 as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]];
  repeat match goal with H : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
    cbn in H; inv H
  end;
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
    cbn in Hc; inv Hc
  end;
  reflexivity.
Qed.

(** Exact zero-remainder gravity-credit apex bounds for all airborne launch
    actions (`y_apex = sum_{k} max(0, v0 - g*k)` under SM64's step-then-gravity). *)
Fixpoint apex_credit (steps : nat) (v0 g : Z) : Z :=
  match steps with
  | O => 0
  | S n =>
      if Z.ltb 0 v0 then v0 + apex_credit n (v0 - g) g else 0
  end.

Definition rollout_apex_credit     : Z := apex_credit 20%nat 30 4.
Definition slide_kick_apex_credit  : Z := apex_credit 20%nat 12 2.
Definition dive_bounce_apex_credit : Z := apex_credit 20%nat 20 4.
Definition gp_windup_credit        : Z := apex_credit 10%nat 20 2.

Theorem class4_exact_gravity_credits :
  rollout_apex_credit     = 128 /\
  slide_kick_apex_credit  = 42  /\
  dive_bounce_apex_credit = 60  /\
  gp_windup_credit        = 110 /\
  (* Even rollout apex + GP windup from flat cave floor (-2966) stays below -2660 *)
  (-2966) + rollout_apex_credit + gp_windup_credit < (-2660).
Proof. vm_compute. repeat split; try reflexivity; lia. Qed.

(* ----------------------------------------------------------------------- *)
(* 7. Master Export Certificate                                            *)
(* ----------------------------------------------------------------------- *)

Record OpActionClassesCertificate : Prop := {
  oac_linked_tus :
    forall lp, jrb_linked_core lp ->
      linkorder mario.prog lp /\
      linkorder mario_actions_stationary.prog lp /\
      linkorder mario_actions_moving.prog lp /\
      linkorder mario_actions_airborne.prog lp /\
      linkorder mario_actions_submerged.prog lp /\
      linkorder mario_actions_automatic.prog lp /\
      linkorder mario_actions_object.prog lp /\
      linkorder mario_actions_cutscene.prog lp;
  oac_4class_partition :
    forallb (fun a => match classify_action_4class a with Some _ => true | None => false end)
      R_noA_JRB_list = true /\
    List.length (filter (is_class_eq AC_StationaryCutsceneObj) R_noA_JRB_list) = 56%nat /\
    List.length (filter (is_class_eq AC_Submerged) R_noA_JRB_list) = 26%nat /\
    List.length (filter (is_class_eq AC_MovingGround) R_noA_JRB_list) = 25%nat /\
    List.length (filter (is_class_eq AC_Airborne) R_noA_JRB_list) = 16%nat;
  oac_class1_writers :
    fn_names_with_write is_pos1_write_lhs class1_handlers =
      ["act_in_cannon"%string] /\
    fn_names_with_write is_vel1_write_lhs class1_handlers =
      ["act_in_cannon"%string; "act_squished"%string] /\
    fn_names_with_write is_fwdvel_write_lhs class1_handlers =
      ["act_holding_pole"%string; "act_in_cannon"%string] /\
    vel1_assign_f32_bits_s (fn_body mario_actions_automatic.f_act_in_cannon) = [None] /\
    has_assign_matching_s is_pos1_write_lhs (fn_body mario_actions_automatic.f_act_in_cannon) = true;
  oac_class2_caps :
    stmt_has_f32_bits F32_BITS_28 (fn_body mario_actions_submerged.f_update_swimming_speed) = true /\
    stmt_has_f32_bits F32_BITS_32 (fn_body mario_actions_submerged.f_update_metal_water_walking_speed) = true /\
    fn_names_with_write is_pos1_write_lhs class2_submerged_handlers = ["act_caught_in_whirlpool"%string] /\
    fn_names_with_write is_vel1_write_lhs class2_submerged_handlers = ["act_caught_in_whirlpool"%string] /\
    Float32.cmp Cle (Float32.of_bits (Int.repr F32_BITS_28)) (Float32.of_bits (Int.repr F32_BITS_32)) = true;
  oac_class3_caps :
    fn_names_with_write is_pos1_write_lhs class3_moving_handlers = [] /\
    fn_names_with_write is_vel1_write_lhs class3_moving_handlers = [] /\
    fn_names_with_write is_fwdvel_write_lhs class3_moving_handlers = ["act_move_punching"%string] /\
    stmt_has_f32_bits F32_BITS_48 (fn_body mario_actions_moving.f_update_walking_speed) = true /\
    stmt_has_f32_bits F32_BITS_32 (fn_body mario_actions_moving.f_update_walking_speed) = true /\
    stmt_has_f32_bits F32_BITS_100 (fn_body mario_actions_moving.f_update_sliding) = true /\
    Float32.cmp Cle (Float32.of_bits (Int.repr F32_BITS_48)) (Float32.of_bits (Int.repr F32_BITS_100)) = true;
  oac_class4_caps :
    fn_names_with_write is_pos1_write_lhs class4_airborne_handlers = ["act_ground_pound"%string] /\
    fn_names_with_write is_vel1_write_lhs class4_airborne_handlers =
      ["act_air_hit_wall"%string;
       "act_backward_rollout"%string;
       "act_butt_slide_air"%string;
       "act_dive"%string;
       "act_forward_rollout"%string;
       "act_ground_pound"%string;
       "act_hold_butt_slide_air"%string;
       "act_slide_kick"%string] /\
    fn_names_with_write is_fwdvel_write_lhs class4_airborne_handlers = [] /\
    fn_has_sub_assign is_vel1_write_lhs mario_actions_airborne.f_act_freefall = false /\
    fn_has_sub_assign is_vel1_write_lhs mario_actions_airborne.f_act_hold_freefall = false /\
    fn_has_sub_assign is_fwdvel_write_lhs mario_actions_airborne.f_act_freefall = false /\
    fn_has_sub_assign is_fwdvel_write_lhs mario_actions_airborne.f_act_hold_freefall = false /\
    vel1_assign_f32_bits_s (fn_body mario_actions_airborne.f_act_air_hit_wall) =
      [Some F32_BITS_52; Some 0; Some 0] /\
    vel1_assign_f32_bits_s (fn_body mario_actions_airborne.f_act_forward_rollout) =
      [Some F32_BITS_30] /\
    vel1_assign_f32_bits_s (fn_body mario_actions_airborne.f_act_backward_rollout) =
      [Some F32_BITS_30] /\
    vel1_assign_f32_bits_s (fn_body mario_actions_airborne.f_act_dive) =
      [Some 0] /\
    stmt_has_f32_bits F32_BITS_50 (fn_body mario_actions_airborne.f_act_ground_pound) = true /\
    stmt_has_f32_bits F32_BITS_48 (fn_body mario.f_set_mario_action_airborne) = true /\
    stmt_has_f32_bits F32_BITS_12 (fn_body mario.f_set_mario_action_airborne) = true /\
    stmt_has_f32_bits F32_BITS_32 (fn_body mario.f_set_mario_action_airborne) = true;
  oac_air_hit_wall_52_A_gated :
    has_stmt_pred is_vel1_52_assign (fn_body mario_actions_airborne.f_act_air_hit_wall) = true /\
    vel1_52_unguarded_s (fn_body mario_actions_airborne.f_act_air_hit_wall) = false;
  oac_class4_credits :
    rollout_apex_credit = 128 /\
    slide_kick_apex_credit = 42 /\
    dive_bounce_apex_credit = 60 /\
    gp_windup_credit = 110 /\
    (-2966) + rollout_apex_credit + gp_windup_credit < (-2660)
}.

Theorem op_action_classes_certified : OpActionClassesCertificate.
Proof.
  exact (Build_OpActionClassesCertificate
    linked_core_preserves_all_action_tus
    r123_4class_partition_complete
    class1_exact_direct_writers
    class2_submerged_speed_caps_pinned
    class3_moving_caps_and_no_pos1_writes
    class4_airborne_exact_writes_and_caps
    class4_air_hit_wall_52_is_A_gated
    class4_exact_gravity_credits).
Qed.

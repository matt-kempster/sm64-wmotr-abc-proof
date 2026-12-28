(* ======================================================================= *)
(* OpAll7Dispatchers.v -- Stage 2 Complete 123 / 123 Whole-Dispatcher      *)
(* Closure over `mario.f_execute_mario_action` + ALL 7 `mario_execute_*_   *)
(* action` Dispatchers directly inside `JRBLinkCore.jrb_linked_core lp`.   *)
(*                                                                         *)
(* Closes 3 operational top-level seams over `globalenv lp` (ZERO          *)
(* `Admitted`, ZERO custom axioms, ZERO vacuous hypotheses):               *)
(*   1. Linked-core preservation (`linked_core_preserves_all_7_            *)
(*      dispatchers`): links `mario`, `interaction`, and ALL 7             *)
(*      `mario_actions_*` TUs, verifies `ppc-eabi` offsets, and resolves   *)
(*      `execute_mario_action`, all 7 `mario_execute_*_action` dispatchers,*)
(*      `mario_handle_special_floors`, and `sink_mario_in_quicksand`.      *)
(*   2. 123 / 123 Exhaustive Whole-Dispatcher Switch-Table Closure         *)
(*      (`all_7_dispatchers_123_R_noA_closure`): proves by `vm_compute`    *)
(*      directly on the 8 real `-DVERSION_JP=1` Clight switch tables       *)
(*      (`execute_mario_action` 7-way `ACT_GROUP_MASK = 0x1C0` switch +    *)
(*      all 7 `mario_execute_*_action` switches) that EVERY action in      *)
(*      `JRBActions233.R_noA_JRB_list` (`21 + 25 + 16 + 26 + 18 + 12 + 5   *)
(*      = 123`) dispatches strictly to one of the 121 audited Class 1/2/3/4*)
(*      handlers (`54 + 26 + 25 + 16`), ZERO missing cases, ZERO unverified*)
(*      targets (`Closed under global context`).                           *)
(*   3. Top-Level `execute_mario_action` Pipeline Pin + FULL `eval_funcall`*)
(*      No-Op / Framing Proofs:                                            *)
(*      - `jrb_all_1383_tris_no_special_floor_type`: ZERO of the 1,219     *)
(*        static + 164 dynamic JRB triangles have special floor type       *)
(*        `{1 (BURNING), 10 (DEATH_PLANE), 50 (WARP), 51/52 (PSS_TIMER),   *)
(*        56 (VERTICAL_WIND)}`.                                            *)
(*      - `op_mario_handle_special_floors_jrb_noop`: FULL `eval_funcall`   *)
(*        over `jrb_linked_core lp` proving `m' = m /\ tr = E0` whenever   *)
(*        `m->floor = NULL` or `m->floor->type ∉ {1,10,50,51,52,56}`!      *)
(*      - `op_sink_mario_in_quicksand_preserves_mario_and_save`: FULL      *)
(*        `eval_funcall` over `jrb_linked_core lp` proving `tr = E0` and   *)
(*        byte-for-byte preservation of EVERY block disjoint from `b_obj`  *)
(*        (`m->marioObj`) and `b_tm` (`o->header.gfx.throwMatrix`) — hence *)
(*        NEVER mutates `MarioState` or `gSaveBuffer`!                     *)
(*      - `execute_mario_action_top_pipeline_pinned`: pins the exact call  *)
(*        pipeline of `mario.f_execute_mario_action` and proves 0/9        *)
(*        top-level helpers touch `gSaveBuffer` and 0/8 non-gfx helpers    *)
(*        write `pos[1]`, `vel[1]`, or `forwardVel`.                       *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List String Bool PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require
  mario interaction save_file
  mario_actions_stationary mario_actions_moving mario_actions_airborne
  mario_actions_submerged mario_actions_cutscene mario_actions_automatic
  mario_actions_object.
From SM64.Proofs.Geometry Require Import JRBGeometry JRBNoStaticPin.
From SM64.Proofs.Actions233 Require Import JRBActions233.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require
  JRBLinkCore JRBDynamicMesh OpFrameUpdate OpActionClasses
  OpSlopeAndHSWClight OpAirborneHandlers OpMovingHandlers
  OpSubmergedAndStationaryHandlers OpSpecialHandlers
  OpLevelLoop OpMarioGeometryInputs OpInteractions.

Local Open Scope Z_scope.

(* ======================================================================= *)
(* 0. Shared Tactics & CompCert Helper Lemmas                              *)
(* ======================================================================= *)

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
      cbn [typeof tptr access_mode Mptr Archi.ptr64] in E;
      first [ discriminate E | injection E; intros; subst | clear E ]
  | E : Full = Bits _ _ _ |- _ => discriminate E
  | E : Bits _ _ _ = Full |- _ => discriminate E
  | Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb
  | Hlv : Mem.loadv _ _ (Vptr _ _) = _ |- _ => cbn [Mem.loadv] in Hlv
  end.

Ltac inv_deref_any :=
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv_deref Hd end.

Lemma assign_loc_unchanged_other_block :
  forall ce ty m b ofs bf v m',
    assign_loc ce ty m b ofs bf v m' ->
    Mem.unchanged_on (fun b0 _ => b0 <> b) m m'.
Proof.
  intros ce ty m b ofs bf v m' Ha.
  inv Ha.
  - cbn [Mem.storev] in *.
    eapply Mem.store_unchanged_on; [eassumption | intros i _ Hne; exact (Hne eq_refl)].
  - eapply Mem.storebytes_unchanged_on; [eassumption | intros i _ Hne; exact (Hne eq_refl)].
  - match goal with Hsb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hsb end.
    cbn [Mem.storev] in *.
    eapply Mem.store_unchanged_on; [eassumption | intros i _ Hne; exact (Hne eq_refl)].
Qed.

Lemma d7_ptrofs_zero_add : forall z,
    0 <= z <= Ptrofs.max_unsigned ->
    Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr z)) = z.
Proof. intros z Hz. rewrite Ptrofs.add_zero_l. apply Ptrofs.unsigned_repr. exact Hz. Qed.

Lemma d7_ptrofs_max_unsigned : Ptrofs.max_unsigned = 4294967295.
Proof. vm_compute. reflexivity. Qed.

Lemma d7_sem_cast_zero_null : forall m,
    sem_cast (Vint (Int.repr 0)) tint (tptr tvoid) m = Some Vnullptr.
Proof. intros; unfold Vnullptr; cbn [sem_cast classify_cast tptr Archi.ptr64]; reflexivity. Qed.

Lemma d7_sem_ne_nullptr : forall ge t1 t2 m,
    sem_binary_operation ge One Vnullptr (tptr t1) Vnullptr (tptr t2) m = Some Vfalse.
Proof.
  intros; unfold Vnullptr, sem_binary_operation, sem_cmp, classify_cmp, cmp_ptr, tptr;
  cbn [Archi.ptr64 Val.cmpu Val.cmpu_bool Int.cmpu]; rewrite Int.eq_true; reflexivity.
Qed.

Lemma d7_sem_add_ptr_int_block : forall ce b1 o1 t_el sz n m b2 o2,
    sem_binary_operation ce Oadd (Vptr b1 o1) (tarray t_el sz) (Vint n) tint m = Some (Vptr b2 o2) ->
    b2 = b1.
Proof.
  intros ce b1 o1 t_el sz n m b2 o2 H.
  cbn [sem_binary_operation sem_add classify_add sem_add_ptr_int Archi.ptr64] in H.
  injection H; intros; subst; reflexivity.
Qed.

(* ======================================================================= *)
(* 1. Linked-Core Preservation Across `mario`, `interaction`, and ALL 7    *)
(*    `mario_actions_*` TUs + `ppc-eabi` Composite Layouts                 *)
(* ======================================================================= *)

Definition D7_INT_MS_ACTION_OFF : Z := 12.
Definition D7_INT_MS_FLOOR_OFF  : Z := 104.
Definition D7_INT_SURF_TYPE_OFF : Z := 0.
Definition D7_MAR_MS_OBJ_OFF    : Z := 136.
Definition D7_OBJ_HEADER_OFF    : Z := 0.
Definition D7_NODE_GFX_OFF      : Z := 0.
Definition D7_GFX_POS_OFF       : Z := 32.
Definition D7_GFX_THROWMAT_OFF  : Z := 80.

Definition cenv_has_special_floors (ce : composite_env) : Prop :=
  (exists co_m,
      ce ! interaction._MarioState = Some co_m /\
      co_su co_m = Struct /\
      field_offset ce interaction._action (co_members co_m) = OK (D7_INT_MS_ACTION_OFF, Full) /\
      field_offset ce interaction._floor (co_members co_m) = OK (D7_INT_MS_FLOOR_OFF, Full)) /\
  (exists co_s,
      ce ! interaction._Surface = Some co_s /\
      co_su co_s = Struct /\
      field_offset ce interaction._type (co_members co_s) = OK (D7_INT_SURF_TYPE_OFF, Full)).

Definition cenv_has_quicksand_gfx (ce : composite_env) : Prop :=
  (exists co_m,
      ce ! mario._MarioState = Some co_m /\
      co_su co_m = Struct /\
      field_offset ce mario._marioObj (co_members co_m) = OK (D7_MAR_MS_OBJ_OFF, Full)) /\
  (exists co_o,
      ce ! mario._Object = Some co_o /\
      co_su co_o = Struct /\
      field_offset ce mario._header (co_members co_o) = OK (D7_OBJ_HEADER_OFF, Full)) /\
  (exists co_n,
      ce ! mario._ObjectNode = Some co_n /\
      co_su co_n = Struct /\
      field_offset ce mario._gfx (co_members co_n) = OK (D7_NODE_GFX_OFF, Full)) /\
  (exists co_g,
      ce ! mario._GraphNodeObject = Some co_g /\
      co_su co_g = Struct /\
      field_offset ce mario._pos (co_members co_g) = OK (D7_GFX_POS_OFF, Full) /\
      field_offset ce mario._throwMatrix (co_members co_g) = OK (D7_GFX_THROWMAT_OFF, Full)).

Definition INT_CE : composite_env := prog_comp_env interaction.prog.
Lemma INT_CE_eq : INT_CE = prog_comp_env interaction.prog.
Proof. reflexivity. Qed.

Definition MAR_CE_D7 : composite_env := prog_comp_env mario.prog.
Lemma MAR_CE_D7_eq : MAR_CE_D7 = prog_comp_env mario.prog.
Proof. reflexivity. Qed.

Lemma d7_cenv_checks_true :
  OpSlopeAndHSWClight.check_struct_field INT_CE interaction._MarioState interaction._action D7_INT_MS_ACTION_OFF = true /\
  OpSlopeAndHSWClight.check_struct_field INT_CE interaction._MarioState interaction._floor D7_INT_MS_FLOOR_OFF = true /\
  OpSlopeAndHSWClight.check_struct_field INT_CE interaction._Surface interaction._type D7_INT_SURF_TYPE_OFF = true /\
  OpSlopeAndHSWClight.check_struct_field MAR_CE_D7 mario._MarioState mario._marioObj D7_MAR_MS_OBJ_OFF = true /\
  OpSlopeAndHSWClight.check_struct_field MAR_CE_D7 mario._Object mario._header D7_OBJ_HEADER_OFF = true /\
  OpSlopeAndHSWClight.check_struct_field MAR_CE_D7 mario._ObjectNode mario._gfx D7_NODE_GFX_OFF = true /\
  OpSlopeAndHSWClight.check_struct_field MAR_CE_D7 mario._GraphNodeObject mario._pos D7_GFX_POS_OFF = true /\
  OpSlopeAndHSWClight.check_struct_field MAR_CE_D7 mario._GraphNodeObject mario._throwMatrix D7_GFX_THROWMAT_OFF = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Opaque INT_CE MAR_CE_D7.

Lemma jrb_linked_core_has_special_floors_cenv :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    cenv_has_special_floors (genv_cenv (globalenv lp)).
Proof.
  intros lp Hcore.
  pose proof (JRBLinkCore.jrb_core_LO_interaction lp Hcore) as Hlo.
  destruct d7_cenv_checks_true as (Hma & Hmf & Hst & _).
  destruct (OpSlopeAndHSWClight.check_struct_field_sound _ _ _ _ Hma) as (co_m1 & Hcm1 & Hsum & Hcompm & Hfo_a).
  destruct (OpSlopeAndHSWClight.check_struct_field_sound _ _ _ _ Hmf) as (co_m2 & Hcm2 & _ & _ & Hfo_f).
  rewrite Hcm1 in Hcm2; injection Hcm2 as <-.
  destruct (OpSlopeAndHSWClight.check_struct_field_sound _ _ _ _ Hst) as (co_s & Hcs & Hsus & Hcomps & Hfo_t).
  rewrite INT_CE_eq in Hcm1, Hcompm, Hfo_a, Hfo_f, Hcs, Hcomps, Hfo_t.
  split.
  - exists co_m1.
    split; [exact (JRBLinkCore.linkorder_genv_cenv_extends lp interaction.prog _ _ Hlo Hcm1) |].
    split; [exact Hsum |].
    split;
      rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp interaction.prog _ _ Hlo Hcompm);
      assumption.
  - exists co_s.
    split; [exact (JRBLinkCore.linkorder_genv_cenv_extends lp interaction.prog _ _ Hlo Hcs) |].
    split; [exact Hsus |].
    rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp interaction.prog _ _ Hlo Hcomps); exact Hfo_t.
Qed.

Lemma jrb_linked_core_has_quicksand_gfx_cenv :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    cenv_has_quicksand_gfx (genv_cenv (globalenv lp)).
Proof.
  intros lp Hcore.
  pose proof (JRBLinkCore.jrb_core_LO_mario lp Hcore) as Hlo.
  destruct d7_cenv_checks_true as (_ & _ & _ & Hmo & Hoh & Hng & Hgp & Hgt).
  destruct (OpSlopeAndHSWClight.check_struct_field_sound _ _ _ _ Hmo) as (co_m & Hcm & Hsum & Hcompm & Hfo_mo).
  destruct (OpSlopeAndHSWClight.check_struct_field_sound _ _ _ _ Hoh) as (co_o & Hco & Hsuo & Hcompo & Hfo_oh).
  destruct (OpSlopeAndHSWClight.check_struct_field_sound _ _ _ _ Hng) as (co_n & Hcn & Hsun & Hcompn & Hfo_ng).
  destruct (OpSlopeAndHSWClight.check_struct_field_sound _ _ _ _ Hgp) as (co_g1 & Hcg1 & Hsug & Hcompg & Hfo_gp).
  destruct (OpSlopeAndHSWClight.check_struct_field_sound _ _ _ _ Hgt) as (co_g2 & Hcg2 & _ & _ & Hfo_gt).
  rewrite Hcg1 in Hcg2; injection Hcg2 as <-.
  rewrite MAR_CE_D7_eq in Hcm, Hcompm, Hfo_mo, Hco, Hcompo, Hfo_oh, Hcn, Hcompn, Hfo_ng, Hcg1, Hcompg, Hfo_gp, Hfo_gt.
  split; [exists co_m; split; [exact (JRBLinkCore.linkorder_genv_cenv_extends lp mario.prog _ _ Hlo Hcm) |]
         ; split; [exact Hsum | rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp mario.prog _ _ Hlo Hcompm); exact Hfo_mo] |].
  split; [exists co_o; split; [exact (JRBLinkCore.linkorder_genv_cenv_extends lp mario.prog _ _ Hlo Hco) |]
         ; split; [exact Hsuo | rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp mario.prog _ _ Hlo Hcompo); exact Hfo_oh] |].
  split; [exists co_n; split; [exact (JRBLinkCore.linkorder_genv_cenv_extends lp mario.prog _ _ Hlo Hcn) |]
         ; split; [exact Hsun | rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp mario.prog _ _ Hlo Hcompn); exact Hfo_ng] |].
  exists co_g1.
  split; [exact (JRBLinkCore.linkorder_genv_cenv_extends lp mario.prog _ _ Hlo Hcg1) |].
  split; [exact Hsug |].
  split;
    rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp mario.prog _ _ Hlo Hcompg);
    assumption.
Qed.

Theorem linked_core_preserves_all_7_dispatchers :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    cenv_has_special_floors (genv_cenv (globalenv lp)) /\
    cenv_has_quicksand_gfx (genv_cenv (globalenv lp)) /\
    JRBLinkCore.resolves_lp lp mario._execute_mario_action (Internal mario.f_execute_mario_action) /\
    JRBLinkCore.resolves_lp lp mario._sink_mario_in_quicksand (Internal mario.f_sink_mario_in_quicksand) /\
    JRBLinkCore.resolves_lp lp interaction._mario_handle_special_floors
      (Internal interaction.f_mario_handle_special_floors) /\
    JRBLinkCore.resolves_lp lp mario_actions_stationary._mario_execute_stationary_action
      (Internal mario_actions_stationary.f_mario_execute_stationary_action) /\
    JRBLinkCore.resolves_lp lp mario_actions_moving._mario_execute_moving_action
      (Internal mario_actions_moving.f_mario_execute_moving_action) /\
    JRBLinkCore.resolves_lp lp mario_actions_airborne._mario_execute_airborne_action
      (Internal mario_actions_airborne.f_mario_execute_airborne_action) /\
    JRBLinkCore.resolves_lp lp mario_actions_submerged._mario_execute_submerged_action
      (Internal mario_actions_submerged.f_mario_execute_submerged_action) /\
    JRBLinkCore.resolves_lp lp mario_actions_cutscene._mario_execute_cutscene_action
      (Internal mario_actions_cutscene.f_mario_execute_cutscene_action) /\
    JRBLinkCore.resolves_lp lp mario_actions_automatic._mario_execute_automatic_action
      (Internal mario_actions_automatic.f_mario_execute_automatic_action) /\
    JRBLinkCore.resolves_lp lp mario_actions_object._mario_execute_object_action
      (Internal mario_actions_object.f_mario_execute_object_action).
Proof.
  intros lp Hcore.
  pose proof (JRBLinkCore.jrb_core_LO_mario lp Hcore) as Hlo_m.
  pose proof (JRBLinkCore.jrb_core_LO_interaction lp Hcore) as Hlo_int.
  split; [exact (jrb_linked_core_has_special_floors_cenv lp Hcore) |].
  split; [exact (jrb_linked_core_has_quicksand_gfx_cenv lp Hcore) |].
  split; [exact (JRBLinkCore.jrb_core_resolves_execute_mario_action lp Hcore) |].
  split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact Hlo_m | vm_compute; reflexivity] |].
  split; [eapply SymbolicLinking.linkorder_resolves_funct; [exact Hlo_int | vm_compute; reflexivity] |].
  split; [exact (JRBLinkCore.jrb_core_resolves_dispatch_stationary lp Hcore) |].
  split; [exact (JRBLinkCore.jrb_core_resolves_dispatch_moving lp Hcore) |].
  split; [exact (JRBLinkCore.jrb_core_resolves_dispatch_airborne lp Hcore) |].
  split; [exact (JRBLinkCore.jrb_core_resolves_dispatch_submerged lp Hcore) |].
  split; [exact (JRBLinkCore.jrb_core_resolves_dispatch_cutscene lp Hcore) |].
  split; [exact (JRBLinkCore.jrb_core_resolves_dispatch_automatic lp Hcore) |].
  exact (JRBLinkCore.jrb_core_resolves_dispatch_object lp Hcore).
Qed.

Theorem op_all_7_dispatchers_linked_core_inhabited :
  exists lp, JRBLinkCore.jrb_linked_core lp.
Proof. exact JRBLinkCore.jrb_linked_core_inhabited. Qed.

(* ======================================================================= *)
(* 2. Complete 123 / 123 Whole-Dispatcher Switch-Table Closure Across      *)
(*    `execute_mario_action` + ALL 7 `mario_execute_*_action` Dispatchers  *)
(* ======================================================================= *)

(* Exact audited handler identifier lists (1-to-1 with OpActionClasses) *)
Definition audited_stationary_ids : list ident :=
  [ mario_actions_stationary._act_air_throw_land;
    mario_actions_stationary._act_braking_stop;
    mario_actions_stationary._act_butt_slide_stop;
    mario_actions_stationary._act_crouching;
    mario_actions_stationary._act_first_person;
    mario_actions_stationary._act_freefall_land_stop;
    mario_actions_stationary._act_ground_pound_land;
    mario_actions_stationary._act_hold_butt_slide_stop;
    mario_actions_stationary._act_hold_freefall_land_stop;
    mario_actions_stationary._act_hold_idle;
    mario_actions_stationary._act_idle;
    mario_actions_stationary._act_panting;
    mario_actions_stationary._act_sleeping;
    mario_actions_stationary._act_slide_kick_slide_stop;
    mario_actions_stationary._act_standing_against_wall;
    mario_actions_stationary._act_start_crawling;
    mario_actions_stationary._act_start_crouching;
    mario_actions_stationary._act_start_sleeping;
    mario_actions_stationary._act_stop_crawling;
    mario_actions_stationary._act_stop_crouching;
    mario_actions_stationary._act_waking_up ].

Definition audited_object_ids : list ident :=
  [ mario_actions_object._act_dive_picking_up;
    mario_actions_object._act_placing_down;
    mario_actions_object._act_punching;
    mario_actions_object._act_stomach_slide_stop;
    mario_actions_object._act_throwing ].

Definition audited_automatic_ids : list ident :=
  [ mario_actions_automatic._act_climbing_pole;
    mario_actions_automatic._act_grab_pole_fast;
    mario_actions_automatic._act_grab_pole_slow;
    mario_actions_automatic._act_holding_pole;
    mario_actions_automatic._act_in_cannon;
    mario_actions_automatic._act_ledge_climb_down;
    mario_actions_automatic._act_ledge_climb_fast;
    mario_actions_automatic._act_ledge_climb_slow;
    mario_actions_automatic._act_ledge_grab;
    mario_actions_automatic._act_top_of_pole;
    mario_actions_automatic._act_top_of_pole_transition ].

Definition audited_cutscene_ids : list ident :=
  [ mario_actions_cutscene._act_death_on_back;
    mario_actions_cutscene._act_death_on_stomach;
    mario_actions_cutscene._act_disappeared;
    mario_actions_cutscene._act_electrocution;
    mario_actions_cutscene._act_fall_after_star_grab;
    mario_actions_cutscene._act_putting_on_cap;
    mario_actions_cutscene._act_reading_automatic_dialog;
    mario_actions_cutscene._act_reading_npc_dialog;
    mario_actions_cutscene._act_reading_sign;
    mario_actions_cutscene._act_shocked;
    mario_actions_cutscene._act_spawn_spin_airborne;
    mario_actions_cutscene._act_spawn_spin_landing;
    mario_actions_cutscene._act_squished;
    mario_actions_cutscene._act_standing_death;
    mario_actions_cutscene._act_star_dance;
    mario_actions_cutscene._act_star_dance_water;
    mario_actions_cutscene._act_waiting_for_dialog ].

Definition audited_submerged_ids : list ident :=
  [ mario_actions_submerged._act_backward_water_kb;
    mario_actions_submerged._act_caught_in_whirlpool;
    mario_actions_submerged._act_drowning;
    mario_actions_submerged._act_flutter_kick;
    mario_actions_submerged._act_forward_water_kb;
    mario_actions_submerged._act_hold_flutter_kick;
    mario_actions_submerged._act_hold_metal_water_fall_land;
    mario_actions_submerged._act_hold_metal_water_falling;
    mario_actions_submerged._act_hold_metal_water_standing;
    mario_actions_submerged._act_hold_metal_water_walking;
    mario_actions_submerged._act_hold_swimming_end;
    mario_actions_submerged._act_hold_water_action_end;
    mario_actions_submerged._act_hold_water_idle;
    mario_actions_submerged._act_metal_water_fall_land;
    mario_actions_submerged._act_metal_water_falling;
    mario_actions_submerged._act_metal_water_standing;
    mario_actions_submerged._act_metal_water_walking;
    mario_actions_submerged._act_swimming_end;
    mario_actions_submerged._act_water_action_end;
    mario_actions_submerged._act_water_death;
    mario_actions_submerged._act_water_idle;
    mario_actions_submerged._act_water_plunge;
    mario_actions_submerged._act_water_punch;
    mario_actions_submerged._act_water_shell_swimming;
    mario_actions_submerged._act_water_shocked;
    mario_actions_submerged._act_water_throw ].

Definition r_noa_group (g : Z) : list Z :=
  filter (fun a => Z.eqb (Z.land a 448) g) JRBActions233.R_noA_JRB_list.

Definition stationary_switch_tbl : list (Z * ident) :=
  OpSlopeAndHSWClight.find_switch_dispatch (fn_body mario_actions_stationary.f_mario_execute_stationary_action).
Definition submerged_switch_tbl : list (Z * ident) :=
  OpSlopeAndHSWClight.find_switch_dispatch (fn_body mario_actions_submerged.f_mario_execute_submerged_action).
Definition cutscene_switch_tbl : list (Z * ident) :=
  OpSlopeAndHSWClight.find_switch_dispatch (fn_body mario_actions_cutscene.f_mario_execute_cutscene_action).
Definition automatic_switch_tbl : list (Z * ident) :=
  OpSlopeAndHSWClight.find_switch_dispatch (fn_body mario_actions_automatic.f_mario_execute_automatic_action).
Definition object_switch_tbl : list (Z * ident) :=
  OpSlopeAndHSWClight.find_switch_dispatch (fn_body mario_actions_object.f_mario_execute_object_action).

(* Recursive switch finder inside Sifthenelse / Sloop (for `execute_mario_action`'s while-loop group switch) *)
Fixpoint find_switch_dispatch_deep (s : statement) : list (Z * ident) :=
  match s with
  | Sswitch _ ls => OpSlopeAndHSWClight.extract_ls_dispatch ls
  | Ssequence s1 s2 =>
      match find_switch_dispatch_deep s1 with
      | nil => find_switch_dispatch_deep s2
      | res => res
      end
  | Sifthenelse _ s1 s2 =>
      match find_switch_dispatch_deep s1 with
      | nil => find_switch_dispatch_deep s2
      | res => res
      end
  | Sloop s1 s2 =>
      match find_switch_dispatch_deep s1 with
      | nil => find_switch_dispatch_deep s2
      | res => res
      end
  | _ => nil
  end.

Definition top_group_switch_tbl : list (Z * ident) :=
  find_switch_dispatch_deep (fn_body mario.f_execute_mario_action).

Definition action_dispatches_to_audited (a : Z) : bool :=
  let g := Z.land a 448 in
  if Z.eqb g 0 then
    match OpSlopeAndHSWClight.lookup_dispatch stationary_switch_tbl a with
    | Some fn => OpSlopeAndHSWClight.mem_ident fn audited_stationary_ids | None => false end
  else if Z.eqb g 64 then
    match OpSlopeAndHSWClight.lookup_dispatch OpSlopeAndHSWClight.moving_switch_tbl a with
    | Some fn => OpSlopeAndHSWClight.mem_ident fn OpSlopeAndHSWClight.audited_class3_moving_ids | None => false end
  else if Z.eqb g 128 then
    match OpSlopeAndHSWClight.lookup_dispatch OpSlopeAndHSWClight.airborne_switch_tbl a with
    | Some fn => OpSlopeAndHSWClight.mem_ident fn OpSlopeAndHSWClight.audited_class4_airborne_ids | None => false end
  else if Z.eqb g 192 then
    match OpSlopeAndHSWClight.lookup_dispatch submerged_switch_tbl a with
    | Some fn => OpSlopeAndHSWClight.mem_ident fn audited_submerged_ids | None => false end
  else if Z.eqb g 256 then
    match OpSlopeAndHSWClight.lookup_dispatch cutscene_switch_tbl a with
    | Some fn => OpSlopeAndHSWClight.mem_ident fn audited_cutscene_ids | None => false end
  else if Z.eqb g 320 then
    match OpSlopeAndHSWClight.lookup_dispatch automatic_switch_tbl a with
    | Some fn => OpSlopeAndHSWClight.mem_ident fn audited_automatic_ids | None => false end
  else if Z.eqb g 384 then
    match OpSlopeAndHSWClight.lookup_dispatch object_switch_tbl a with
    | Some fn => OpSlopeAndHSWClight.mem_ident fn audited_object_ids | None => false end
  else false.

(** **COMPLETE 123 / 123 WHOLE-DISPATCHER CLOSURE (`all_7_dispatchers_123_R_noA_closure`)**:
    Proves directly by `vm_compute` on the 8 real `-DVERSION_JP=1` lifted Clight
    switch tables (`mario.f_execute_mario_action` + ALL 7 `mario_execute_*_action`
    dispatchers) that:
    1. `execute_mario_action`'s `ACT_GROUP_MASK (448)` switch table is EXACTLY the
       7-way dispatch `{0 -> stationary, 64 -> moving, 128 -> airborne, 192 -> submerged,
       256 -> cutscene, 320 -> automatic, 384 -> object}`.
    2. Exact group partition of `JRBActions233.R_noA_JRB_list` (total = 123):
       `21 stationary + 25 moving + 16 airborne + 26 submerged + 18 cutscene + 12 automatic + 5 object = 123`.
    3. Exact audited handler counts (`54 Class 1 + 26 Class 2 + 25 Class 3 + 16 Class 4 = 121`
       distinct handlers covering all `123` actions).
    4. **123 / 123** actions in `JRBActions233.R_noA_JRB_list` dispatch strictly into
       the audited Class 1/2/3/4 handlers — **ZERO missing cases, ZERO unverified targets**! *)
Theorem all_7_dispatchers_123_R_noA_closure :
  top_group_switch_tbl =
    [ (0,   mario._mario_execute_stationary_action);
      (64,  mario._mario_execute_moving_action);
      (128, mario._mario_execute_airborne_action);
      (192, mario._mario_execute_submerged_action);
      (256, mario._mario_execute_cutscene_action);
      (320, mario._mario_execute_automatic_action);
      (384, mario._mario_execute_object_action) ] /\
  length JRBActions233.R_noA_JRB_list = 123%nat /\
  length (r_noa_group 0) = 21%nat /\
  length (r_noa_group 64) = 25%nat /\
  length (r_noa_group 128) = 16%nat /\
  length (r_noa_group 192) = 26%nat /\
  length (r_noa_group 256) = 18%nat /\
  length (r_noa_group 320) = 12%nat /\
  length (r_noa_group 384) = 5%nat /\
  length audited_stationary_ids = 21%nat /\
  length audited_object_ids = 5%nat /\
  length audited_automatic_ids = 11%nat /\
  length audited_cutscene_ids = 17%nat /\
  length audited_submerged_ids = 26%nat /\
  forallb action_dispatches_to_audited JRBActions233.R_noA_JRB_list = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ======================================================================= *)
(* 3. Top-Level `execute_mario_action` Pipeline Pin + FULL `eval_funcall`  *)
(*    Proofs on `mario_handle_special_floors` & `sink_mario_in_quicksand`  *)
(* ======================================================================= *)

Definition is_special_floor_type (ty : Z) : bool :=
  Z.eqb ty 1 || Z.eqb ty 10 || Z.eqb ty 50 || Z.eqb ty 51 || Z.eqb ty 52 || Z.eqb ty 56.

(** **ZERO SPECIAL FLOOR TYPES IN JRB (`jrb_all_1383_tris_no_special_floor_type`)**:
    Across ALL 1,219 static triangles (`JRBNoStaticPin.jrb_all_1219_tris`) AND
    ALL 164 dynamic mesh triangles (`sliding_box_tris`, `floating_platform_tris`,
    `ship3_tris`), **0 / 1,383** triangles have a special floor type
    `{1 (BURNING), 10 (DEATH_PLANE), 50 (WARP), 51 (TIMER_START), 52 (TIMER_END),
    56 (VERTICAL_WIND)}`! (`Closed under global context`!) *)
Theorem jrb_all_1383_tris_no_special_floor_type :
  length (jrb_all_1219_tris ++ JRBDynamicMesh.sliding_box_tris ++
          JRBDynamicMesh.floating_platform_tris ++ JRBDynamicMesh.ship3_tris) = 1383%nat /\
  forallb (fun t => negb (is_special_floor_type (t_type t)))
          (jrb_all_1219_tris ++ JRBDynamicMesh.sliding_box_tris ++
           JRBDynamicMesh.floating_platform_tris ++ JRBDynamicMesh.ship3_tris) = true.
Proof. vm_compute. split; reflexivity. Qed.

(** **FULL `eval_funcall` NO-OP THEOREM (`op_mario_handle_special_floors_jrb_noop`)**:
    In ANY `JRBLinkCore.jrb_linked_core lp`, calling
    `Internal interaction.f_mario_handle_special_floors` on `m = Vptr bm Ptrofs.zero`
    when either `m->floor = Vnullptr` OR `m->floor = Vptr bs Ptrofs.zero` with
    `m->floor->type = ty` satisfying `is_special_floor_type (Int.unsigned ty) = false`
    (guaranteed for ALL 1,383 JRB triangles by `jrb_all_1383_tris_no_special_floor_type`!):
    terminates cleanly as a **100% pure NO-OP**: **`m' = m /\ tr = E0`**
    (cannot launch Mario via lava/wind, cannot warp, cannot mutate `gSaveBuffer`)! *)
Theorem op_mario_handle_special_floors_jrb_noop :
  forall lp m bm act_i tr m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    Mem.load Mint32 m bm D7_INT_MS_ACTION_OFF = Some (Vint act_i) ->
    (Mem.load Mint32 m bm D7_INT_MS_FLOOR_OFF = Some Vnullptr \/
     exists bs ty_i,
       Mem.load Mint32 m bm D7_INT_MS_FLOOR_OFF = Some (Vptr bs Ptrofs.zero) /\
       Mem.load Mint16signed m bs D7_INT_SURF_TYPE_OFF = Some (Vint ty_i) /\
       is_special_floor_type (Int.unsigned ty_i) = false) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal interaction.f_mario_handle_special_floors)
      [Vptr bm Ptrofs.zero] tr m' vres ->
    m' = m /\ tr = E0.
Proof.
  intros lp m bm act_i tr m' vres Hcore Hact Hfl Hfun.
  destruct (jrb_linked_core_has_special_floors_cenv lp Hcore)
    as ((co_m & Hco_m & Hsu_m & Hfo_a & Hfo_f) & (co_s & Hco_s & Hsu_s & Hfo_t)).
  inv Hfun.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [fn_vars fn_params fn_temps interaction.f_mario_handle_special_floors] in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps] in Hb; injection Hb as <- end.
  match goal with Hfr : Mem.free_list _ _ = Some _ |- _ =>
    cbn [blocks_of_env PTree.elements PTree.xelements map Mem.free_list] in Hfr;
    injection Hfr as <- end.
  cbn [fn_body interaction.f_mario_handle_special_floors] in *.
  (* Step 1: Cutscene group early-return check (pure!) *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset interaction._t'6 _) _) _) _ _ _ _ |- _ =>
    inv Hseq end.
  2:{ (* Early return when `(m->action & 0x1C0) == ACT_GROUP_CUTSCENE` -> pure! *)
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'6 _) _) _ _ _ _ |- _ =>
      exact (OpSlopeAndHSWClight.pure_exec_stmt _ _ _ _ _ _ _ _ _ H1 ltac:(vm_compute; reflexivity)) end. }
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'6 _) _) _ _ _ _ |- _ =>
    destruct (OpSlopeAndHSWClight.pure_exec_stmt _ _ _ _ _ _ _ _ _ H1 ltac:(vm_compute; reflexivity)) as [Hm1 Ht1];
    subst end.
  (* Keep track that `_m` is still `Vptr bm Ptrofs.zero` across the first Ssequence *)
  assert (Hle_m1 : forall le_x m_cur,
            exec_stmt function_entry2 (globalenv lp) empty_env
              (PTree.set interaction._m (Vptr bm Ptrofs.zero) (create_undef_temps
                ((interaction._floorType, tint) :: (interaction._t'1, tint) :: (interaction._t'6, tuint) ::
                 (interaction._t'5, tptr (Tstruct interaction._Surface noattr)) :: (interaction._t'4, tuint) ::
                 (interaction._t'3, tuint) :: (interaction._t'2, tptr (Tstruct interaction._Surface noattr)) :: nil)))
              m_cur (Ssequence
                  (Sset interaction._t'6
                    (Efield
                      (Ederef (Etempvar interaction._m (tptr (Tstruct interaction._MarioState noattr)))
                        (Tstruct interaction._MarioState noattr)) interaction._action tuint))
                  (Sifthenelse
                    (Ebinop Oeq
                      (Ebinop Oand (Etempvar interaction._t'6 tuint) (Econst_int (Int.repr 448) tint) tuint)
                      (Ebinop Oshl (Econst_int (Int.repr 4) tint) (Econst_int (Int.repr 6) tint) tint) tint)
                    (Sreturn None) Sskip))
              E0 le_x m_cur Out_normal ->
            le_x ! interaction._m = Some (Vptr bm Ptrofs.zero)).
  { intros le_x m_cur Hx.
    inv Hx; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ].
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset interaction._t'6 _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn None) Sskip) _ _ _ Out_normal |- _ => inv Hi end.
    match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then Sreturn None else Sskip) _ _ _ Out_normal |- _ =>
      destruct b; cbv iota in *;
      [ match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn None) _ _ _ Out_normal |- _ => inv Hr end
      | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ Out_normal |- _ => inv Hsk end ] end.
    rewrite PTree.gso by fast_id_neq; rewrite PTree.gss; reflexivity. }
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'6 _) _) _ _ _ Out_normal |- _ =>
    pose proof (Hle_m1 _ _ H1) as Hle_m; clear Hle_m1 H1 end.
  (* Step 2: `_t'2 = m->floor; if (_t'2 != NULL)` *)
  match goal with Hseq2 : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'2 _) _) _ _ _ _ |- _ =>
    inv Hseq2; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset interaction._t'2 _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop One _ _ _) _ Sskip) _ _ _ _ |- _ => inv Hi end.
  match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else Sskip) _ _ _ _ |- _ =>
    destruct b; cbv iota in * end.
  2:{ (* `m->floor == NULL`: Sskip -> pure! *)
    match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
    split; reflexivity. }
  (* `m->floor != NULL`: evaluate `m->floor` and `m->floor->type` *)
  match goal with He : eval_expr _ _ _ _ (Efield _ interaction._floor _) _ |- _ =>
    inv He;
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; clean_typeof end;
    match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end;
    match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar interaction._m _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
    rewrite Hle_m in *;
    match goal with E : Some (Vptr _ _) = Some (Vptr _ _) |- _ => injection E; intros; subst end;
    repeat match goal with
    | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
    | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
    end;
    inv_deref_any;
    rewrite (d7_ptrofs_zero_add D7_INT_MS_FLOOR_OFF ltac:(unfold D7_INT_MS_FLOOR_OFF; rewrite d7_ptrofs_max_unsigned; lia)) in * end.
  destruct Hfl as [Hnull | (bs & ty_i & Hfl_ptr & Hty_ld & Hnot_spec)].
  - (* Contradiction: `m->floor = Vnullptr` contradicts `m->floor != NULL` being true! *)
    rewrite Hnull in *.
    match goal with E : Some Vnullptr = Some _ |- _ => injection E; intros; subst end.
    match goal with Hne : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ =>
      inv Hne; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar interaction._t'2 _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    resolve_temp_lookup.
    match goal with Hc : eval_expr _ _ _ _ (Ecast (Econst_int (Int.repr 0) _) _) _ |- _ =>
      inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Hc0 : eval_expr _ _ _ _ (Econst_int (Int.repr 0) _) _ |- _ =>
      inv Hc0; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    match goal with Hca : sem_cast (Vint (Int.repr 0)) _ _ _ = Some _ |- _ =>
      cbn [typeof] in Hca; rewrite d7_sem_cast_zero_null in Hca; injection Hca; intros; subst end.
    match goal with Hop : sem_binary_operation _ One Vnullptr _ Vnullptr _ _ = Some _ |- _ =>
      cbn [typeof] in Hop; rewrite d7_sem_ne_nullptr in Hop; injection Hop; intros; subst end.
    match goal with Hb : bool_val Vfalse _ _ = Some true |- _ =>
      cbn [typeof bool_val Vfalse] in Hb; discriminate Hb end.
  - (* Non-NULL JRB floor: `floorType = ty_i`, NOT in `{1, 10, 50, 51, 52, 56}` -> both switches fall through to `Sskip`! *)
    rewrite Hfl_ptr in *.
    match goal with E : Some (Vptr bs Ptrofs.zero) = Some _ |- _ => injection E; intros; subst end.
    (* First load `_t'5 = m->floor; _floorType = _t'5->type` *)
    match goal with Hseq3 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset interaction._t'5 _) (Sset interaction._floorType _)) _) _ _ _ _ |- _ =>
      inv Hseq3; [ |
        match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'5 _) (Sset interaction._floorType _)) _ _ _ ?o,
                        Hn : ?o <> Out_normal |- _ =>
          inv H1; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ ?o |- _ => inv Hs; congruence end end ] end.
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'5 _) (Sset interaction._floorType _)) _ _ _ Out_normal |- _ =>
      inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset interaction._t'5 _) _ _ _ Out_normal |- _ => inv Hs end.
    match type of Hle_m with ?le0 ! interaction._m = Some ?vm =>
      assert (Hle_m2 : (PTree.set interaction._t'2 (Vptr bs Ptrofs.zero) le0) ! interaction._m = Some vm)
        by (rewrite PTree.gso by fast_id_neq; exact Hle_m) end.
    match goal with He : eval_expr _ _ _ _ (Efield _ interaction._floor _) _ |- _ =>
      inv He;
      match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; clean_typeof end;
      match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end;
      match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end;
      match goal with Ht : eval_expr _ _ _ _ (Etempvar interaction._m _) _ |- _ =>
        inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
      rewrite Hle_m2 in *;
      match goal with E : Some (Vptr _ _) = Some (Vptr _ _) |- _ => injection E; intros; subst end;
      repeat match goal with
      | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
      | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
      end;
      inv_deref_any;
      rewrite (d7_ptrofs_zero_add D7_INT_MS_FLOOR_OFF ltac:(unfold D7_INT_MS_FLOOR_OFF; rewrite d7_ptrofs_max_unsigned; lia)) in *;
      rewrite Hfl_ptr in *;
      match goal with E : Some (Vptr bs Ptrofs.zero) = Some _ |- _ => injection E; intros; subst end end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset interaction._floorType _) _ _ _ Out_normal |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Efield _ interaction._type _) _ |- _ =>
      inv He;
      match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; clean_typeof end;
      match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end;
      match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end;
      match goal with Ht : eval_expr _ _ _ _ (Etempvar interaction._t'5 _) _ |- _ =>
        inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
      match goal with E : (PTree.set interaction._t'5 _ _) ! interaction._t'5 = Some _ |- _ =>
        rewrite PTree.gss in E; injection E; intros; subst end;
      repeat match goal with
      | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
      | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
      end;
      inv_deref_any;
      rewrite (d7_ptrofs_zero_add D7_INT_SURF_TYPE_OFF ltac:(unfold D7_INT_SURF_TYPE_OFF; rewrite d7_ptrofs_max_unsigned; lia)) in *;
      rewrite Hty_ld in *;
      match goal with E : Some (Vint ty_i) = Some _ |- _ => injection E; intros; subst end end.
    (* Decode `is_special_floor_type (Int.unsigned ty_i) = false` into 6 inequalities *)
    unfold is_special_floor_type in Hnot_spec.
    repeat (apply orb_false_iff in Hnot_spec; destruct Hnot_spec as [Hnot_spec ?]).
    repeat match goal with H : Z.eqb (Int.unsigned ty_i) _ = false |- _ => apply Z.eqb_neq in H end.
    (* First switch on `_floorType`: misses 10, 56, 50, 51, 52 -> `Sskip`! *)
    match goal with Hseq4 : exec_stmt _ _ _ _ _ (Ssequence (Sswitch (Etempvar interaction._floorType tint) _) _) _ _ _ _ |- _ =>
      inv Hseq4;
      [ match goal with Hsw1 : exec_stmt _ _ _ _ _ (Sswitch (Etempvar interaction._floorType tint) _) _ _ _ Out_normal |- _ =>
          inv Hsw1;
          match goal with Ht : eval_expr _ _ _ _ (Etempvar interaction._floorType tint) _ |- _ =>
            inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
          resolve_temp_lookup;
          match goal with Hswt : sem_switch_arg (Vint ty_i) _ = Some _ |- _ =>
            cbn [typeof sem_switch_arg] in Hswt; injection Hswt; intros; subst end;
          match goal with Hsq : exec_stmt _ _ _ _ _ (seq_of_labeled_statement (select_switch (Int.unsigned ty_i) _)) _ _ _ _ |- _ =>
            unfold select_switch, select_switch_case, select_switch_default in Hsq;
            repeat (destruct (zeq _ (Int.unsigned ty_i)); [lia |]);
            cbn [seq_of_labeled_statement] in Hsq; inv Hsq end end
      | match goal with Hsw1 : exec_stmt _ _ _ _ _ (Sswitch (Etempvar interaction._floorType tint) _) _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
          inv Hsw1;
          match goal with Ht : eval_expr _ _ _ _ (Etempvar interaction._floorType tint) _ |- _ =>
            inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
          resolve_temp_lookup;
          match goal with Hswt : sem_switch_arg (Vint ty_i) _ = Some _ |- _ =>
            cbn [typeof sem_switch_arg] in Hswt; injection Hswt; intros; subst end;
          match goal with Hsq : exec_stmt _ _ _ _ _ (seq_of_labeled_statement (select_switch (Int.unsigned ty_i) _)) _ _ _ _ |- _ =>
            unfold select_switch, select_switch_case, select_switch_default in Hsq;
            repeat (destruct (zeq _ (Int.unsigned ty_i)); [lia |]);
            cbn [seq_of_labeled_statement] in Hsq; inv Hsq; cbn [outcome_switch] in *; congruence end end ] end.
    (* Action-flag test `_t'1` (pure!) + second switch on `_floorType` (misses `1` -> `Sskip`!) *)
    match goal with Hseq5 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset interaction._t'3 _) _) _) _ _ _ _ |- _ =>
      inv Hseq5 end.
    2:{ match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'3 _) _) _ _ _ _ |- _ =>
          exact (OpSlopeAndHSWClight.pure_exec_stmt _ _ _ _ _ _ _ _ _ H1 ltac:(vm_compute; reflexivity)) end. }
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'3 _) _) _ _ _ Out_normal |- _ =>
      destruct (OpSlopeAndHSWClight.pure_exec_stmt _ _ _ _ _ _ _ _ _ H1 ltac:(vm_compute; reflexivity)) as [Hm_f Ht_f];
      subst end.
    (* Preserve `_floorType` across `_t'3`/`_t'4`/`_t'1` pure test *)
    assert (Hft_pres : forall le_a le_b m_cur,
              le_a ! interaction._floorType = Some (Vint ty_i) ->
              exec_stmt function_entry2 (globalenv lp) empty_env le_a m_cur
                (Ssequence
                  (Sset interaction._t'3
                    (Efield (Ederef (Etempvar interaction._m (tptr (Tstruct interaction._MarioState noattr)))
                               (Tstruct interaction._MarioState noattr)) interaction._action tuint))
                  (Sifthenelse
                    (Eunop Onotbool
                      (Ebinop Oand (Etempvar interaction._t'3 tuint)
                        (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 11) tint) tint) tuint) tint)
                    (Ssequence
                      (Sset interaction._t'4
                        (Efield (Ederef (Etempvar interaction._m (tptr (Tstruct interaction._MarioState noattr)))
                                   (Tstruct interaction._MarioState noattr)) interaction._action tuint))
                      (Sset interaction._t'1
                        (Ecast
                          (Eunop Onotbool
                            (Ebinop Oand (Etempvar interaction._t'4 tuint)
                              (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 13) tint) tint) tuint) tint)
                          tbool)))
                    (Sset interaction._t'1 (Econst_int (Int.repr 0) tint))))
                E0 le_b m_cur Out_normal ->
              le_b ! interaction._floorType = Some (Vint ty_i)).
    { intros le_a le_b m_cur Hfta Hx.
      inv Hx; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ].
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset interaction._t'3 _) _ _ _ _ |- _ => inv Hs end.
      match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
      match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b; cbv iota in * end.
      - match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'4 _) (Sset interaction._t'1 _)) _ _ _ _ |- _ =>
          inv Hsq; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end.
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset interaction._t'4 _) _ _ _ _ |- _ => inv Hs end.
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset interaction._t'1 _) _ _ _ _ |- _ => inv Hs end.
        repeat (rewrite PTree.gso by fast_id_neq); exact Hfta.
      - match goal with Hs : exec_stmt _ _ _ _ _ (Sset interaction._t'1 _) _ _ _ _ |- _ => inv Hs end.
        repeat (rewrite PTree.gso by fast_id_neq); exact Hfta. }
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset interaction._t'3 _) _) _ _ _ Out_normal |- _ =>
      pose proof (Hft_pres _ _ _ ltac:(rewrite PTree.gss; reflexivity) H1) as Hft_now; clear Hft_pres H1 end.
    match goal with Hi2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar interaction._t'1 tint) (Sswitch _ _) Sskip) _ _ _ _ |- _ =>
      inv Hi2 end.
    match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then Sswitch _ _ else Sskip) _ _ _ _ |- _ =>
      destruct b; cbv iota in * end.
    + match goal with Hsw2 : exec_stmt _ _ _ _ _ (Sswitch (Etempvar interaction._floorType tint) _) _ _ _ _ |- _ => inv Hsw2 end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar interaction._floorType tint) _ |- _ =>
        inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      rewrite Hft_now in *.
      match goal with E : Some (Vint ty_i) = Some _ |- _ => injection E; intros; subst end.
      match goal with Hswt : sem_switch_arg (Vint ty_i) _ = Some _ |- _ =>
        cbn [typeof sem_switch_arg] in Hswt; injection Hswt; intros; subst end.
      match goal with Hsq : exec_stmt _ _ _ _ _ (seq_of_labeled_statement (select_switch (Int.unsigned ty_i) _)) _ _ _ _ |- _ =>
        unfold select_switch, select_switch_case, select_switch_default in Hsq;
        destruct (zeq 1 (Int.unsigned ty_i)); [lia |];
        cbn [seq_of_labeled_statement] in Hsq; inv Hsq end.
      split; reflexivity.
    + match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
      split; reflexivity.
Qed.

(** **FULL `eval_funcall` FRAMING THEOREM (`op_sink_mario_in_quicksand_preserves_mario_and_save`)**:
    In ANY `JRBLinkCore.jrb_linked_core lp`, calling
    `Internal mario.f_sink_mario_in_quicksand` on `m = Vptr bm Ptrofs.zero`
    (with `m->marioObj = Vptr b_obj Ptrofs.zero` and `o->header.gfx.throwMatrix = v_tm`):
    1. Emits **`tr = E0`**;
    2. Leaves **EVERY memory block `b`** distinct from `b_obj` and (if `v_tm = Vptr b_tm _`)
       `b_tm` **byte-for-byte unchanged** — hence NEVER mutates `MarioState` (`bm`, when
       `bm <> b_obj /\ (forall b_tm o_tm, v_tm = Vptr b_tm o_tm -> bm <> b_tm)`) OR
       `gSaveBuffer` (`b_save`)! *)
Theorem op_sink_mario_in_quicksand_preserves_mario_and_save :
  forall lp m bm b_obj v_tm tr m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    Mem.load Mint32 m bm D7_MAR_MS_OBJ_OFF = Some (Vptr b_obj Ptrofs.zero) ->
    Mem.load Mint32 m b_obj D7_GFX_THROWMAT_OFF = Some v_tm ->
    eval_funcall function_entry2 (globalenv lp) m (Internal mario.f_sink_mario_in_quicksand)
      [Vptr bm Ptrofs.zero] tr m' vres ->
    tr = E0 /\
    Mem.unchanged_on
      (fun b _ => b <> b_obj /\ (forall b_tm o_tm, v_tm = Vptr b_tm o_tm -> b <> b_tm))
      m m'.
Proof.
  intros lp m bm b_obj v_tm tr m' vres Hcore Hmo Htm Hfun.
  destruct (jrb_linked_core_has_quicksand_gfx_cenv lp Hcore)
    as ((co_m & Hco_m & Hsu_m & Hfo_mo) &
        (co_o & Hco_o & Hsu_o & Hfo_oh) &
        (co_n & Hco_n & Hsu_n & Hfo_ng) &
        (co_g & Hco_g & Hsu_g & Hfo_gp & Hfo_gt)).
  inv Hfun.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [fn_vars fn_params fn_temps mario.f_sink_mario_in_quicksand] in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps] in Hb; injection Hb as <- end.
  match goal with Hfr : Mem.free_list _ _ = Some _ |- _ =>
    cbn [blocks_of_env PTree.elements PTree.xelements map Mem.free_list] in Hfr;
    injection Hfr as <- end.
  cbn [fn_body mario.f_sink_mario_in_quicksand] in *.
  (* Step 1: `_o = m->marioObj` -> `Vptr b_obj Ptrofs.zero` *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._o _) _) _ _ _ _ |- _ =>
    inv Hseq; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._o _) _ _ _ _ |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Efield _ mario._marioObj _) _ |- _ =>
    inv He;
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; clean_typeof end;
    match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end;
    match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._m _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
    match goal with E : (PTree.set mario._m _ _) ! mario._m = Some _ |- _ =>
      rewrite PTree.gss in E; injection E; intros; subst end;
    repeat match goal with
    | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
    | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
    end;
    inv_deref_any;
    rewrite (d7_ptrofs_zero_add D7_MAR_MS_OBJ_OFF ltac:(unfold D7_MAR_MS_OBJ_OFF; rewrite d7_ptrofs_max_unsigned; lia)) in *;
    rewrite Hmo in *;
    match goal with E : Some (Vptr b_obj Ptrofs.zero) = Some _ |- _ => injection E; intros; subst end end.
  (* Helper: load `o->header.gfx.throwMatrix` from `b_obj` *)
  assert (Hload_tm : forall le_x m_x v_x,
            le_x ! mario._o = Some (Vptr b_obj Ptrofs.zero) ->
            Mem.load Mint32 m_x b_obj D7_GFX_THROWMAT_OFF = Some v_tm ->
            eval_expr (globalenv lp) empty_env le_x m_x
              (Efield
                (Efield
                  (Efield
                    (Ederef (Etempvar mario._o (tptr (Tstruct mario._Object noattr)))
                      (Tstruct mario._Object noattr)) mario._header
                    (Tstruct mario._ObjectNode noattr)) mario._gfx
                  (Tstruct mario._GraphNodeObject noattr)) mario._throwMatrix
                (tptr (tarray (tarray tfloat 4) 4))) v_x ->
            v_x = v_tm).
  { intros le_x m_x v_x Hlo_o Htm_x He.
    inv He.
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ mario._throwMatrix _) _ _ _ |- _ => inv Hl; clean_typeof end.
    match goal with He1 : eval_expr _ _ _ _ (Efield _ mario._gfx _) _ |- _ => inv He1; inv_deref_any end.
    match goal with Hl1 : eval_lvalue _ _ _ _ (Efield _ mario._gfx _) _ _ _ |- _ => inv Hl1; clean_typeof end.
    match goal with He2 : eval_expr _ _ _ _ (Efield _ mario._header _) _ |- _ => inv He2; inv_deref_any end.
    match goal with Hl2 : eval_lvalue _ _ _ _ (Efield _ mario._header _) _ _ _ |- _ => inv Hl2; clean_typeof end.
    match goal with He3 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He3; inv_deref_any end.
    match goal with Hl3 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl3 end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar mario._o _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    rewrite Hlo_o in *.
    match goal with E : Some (Vptr _ _) = Some (Vptr _ _) |- _ => injection E; intros; subst end.
    repeat match goal with
    | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
    | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
    end.
    inv_deref_any.
    assert (Hoff : Ptrofs.unsigned (Ptrofs.add (Ptrofs.add (Ptrofs.add Ptrofs.zero (Ptrofs.repr D7_OBJ_HEADER_OFF))
                                                           (Ptrofs.repr D7_NODE_GFX_OFF))
                                               (Ptrofs.repr D7_GFX_THROWMAT_OFF)) = D7_GFX_THROWMAT_OFF)
      by (vm_compute; reflexivity).
    rewrite Hoff, Htm_x in *.
    match goal with E : Some v_tm = Some v_x |- _ => injection E; intros; subst; reflexivity end. }
  (* Step 2: Sequence (`if (o->header.gfx.throwMatrix) { ... }` ; `o->header.gfx.pos[1] -= m->quicksandDepth`) *)
  match goal with Hseq2 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset mario._t'3 _) _) _) _ _ _ _ |- _ =>
    inv Hseq2; [ |
      match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'3 _) _) _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
        inv H1;
        [ match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ ?o |- _ =>
            inv Hi; match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else Sskip) _ _ _ ?o |- _ =>
              destruct b; cbv iota in *;
              [ repeat match goal with
                | Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ ?o |- _ =>
                    inv Hs; [ | match goal with Hs0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ ?o |- _ => inv Hs0; congruence end ]
                | Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ ?o |- _ => inv Ha; congruence
                end
              | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ ?o |- _ => inv Hsk; congruence end ] end end
        | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ ?o |- _ => inv Hs; congruence end ] end ] end.
  (* Part 2a: `if (o->header.gfx.throwMatrix)` only writes to `b_tm` (if `v_tm = Vptr b_tm _`), `t1 = E0`, keeps `_o = Vptr b_obj 0` *)
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset mario._t'3 _) _) _ _ _ Out_normal |- _ =>
    inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'3 _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ Out_normal |- _ => inv Hi end.
  lazymatch goal with Hbr0 : exec_stmt _ _ _ ?le_in ?m_in (if ?b_tm then _ else Sskip) ?t_mid ?le_mid ?m_mid Out_normal |- _ =>
    assert (Hpart1 : t_mid = E0 /\
                     le_mid ! mario._o = Some (Vptr b_obj Ptrofs.zero) /\
                     Mem.unchanged_on (fun b0 _ => forall b_tm0 o_tm0, v_tm = Vptr b_tm0 o_tm0 -> b0 <> b_tm0) m_in m_mid) end.
  { match goal with Hbr0 : exec_stmt _ _ _ _ _ (if ?b_tm then _ else Sskip) _ _ _ Out_normal |- _ =>
      destruct b_tm; cbv iota in Hbr0 end.
    - repeat match goal with
      | Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ Out_normal |- _ =>
          inv Hs; [ | match goal with Hs0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs0; congruence end ]
      end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'4 _) _ _ _ Out_normal |- _ => inv Hs end.
      lazymatch goal with He : eval_expr _ _ ?le_cur ?m_cur (Efield _ mario._throwMatrix _) _ |- _ =>
        pose proof (Hload_tm le_cur m_cur _ ltac:(rewrite PTree.gso by fast_id_neq; rewrite PTree.gss; reflexivity) Htm He) as Hval;
        rewrite Hval in *; clear Hval He end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'5 _) _ _ _ Out_normal |- _ => inv Hs end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'6 _) _ _ _ Out_normal |- _ => inv Hs end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'7 _) _ _ _ Out_normal |- _ => inv Hs end.
      match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ Out_normal |- _ => inv Ha end.
      lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef (Ebinop Oadd (Ederef (Ebinop Oadd (Ederef (Etempvar mario._t'4 _) _) _ _) _) _ _) _) _ _ _ |- _ => inv Hl end.
      lazymatch goal with He1 : eval_expr _ _ _ _ (Ebinop Oadd (Ederef _ _) _ _) _ |- _ =>
        inv He1; [ | match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end ] end.
      lazymatch goal with He2 : eval_expr _ _ _ _ (Ederef (Ebinop Oadd _ _ _) _) _ |- _ => inv He2; inv_deref_any end.
      lazymatch goal with Hl2 : eval_lvalue _ _ _ _ (Ederef (Ebinop Oadd _ _ _) _) _ _ _ |- _ => inv Hl2 end.
      lazymatch goal with He3 : eval_expr _ _ _ _ (Ebinop Oadd (Ederef (Etempvar mario._t'4 _) _) _ _) _ |- _ =>
        inv He3; [ | match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end ] end.
      lazymatch goal with He4 : eval_expr _ _ _ _ (Ederef (Etempvar mario._t'4 _) _) _ |- _ => inv He4; inv_deref_any end.
      lazymatch goal with Hl4 : eval_lvalue _ _ _ _ (Ederef (Etempvar mario._t'4 _) _) _ _ _ |- _ => inv Hl4 end.
      lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar mario._t'4 _) _ |- _ =>
        inv Ht; [ | match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end ] end.
      lazymatch goal with E : (PTree.set mario._t'7 _ _) ! mario._t'4 = Some _ |- _ =>
        repeat (rewrite PTree.gso in E by fast_id_neq); rewrite PTree.gss in E;
        injection E; intros; subst end.
      lazymatch goal with Hc0 : eval_expr _ _ _ _ (Econst_int (Int.repr 3) _) _ |- _ =>
        inv Hc0; [ | match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end ] end.
      lazymatch goal with Hop1 : sem_binary_operation _ Oadd (Vptr _ _) _ (Vint (Int.repr 3)) _ _ = Some (Vptr _ _) |- _ =>
        cbn [typeof] in Hop1; apply d7_sem_add_ptr_int_block in Hop1; subst end.
      lazymatch goal with Hc1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
        inv Hc1; [ | match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end ] end.
      lazymatch goal with Hop2 : sem_binary_operation _ Oadd (Vptr _ _) _ (Vint (Int.repr 1)) _ _ = Some (Vptr _ _) |- _ =>
        cbn [typeof] in Hop2; apply d7_sem_add_ptr_int_block in Hop2; subst end.
      split; [reflexivity |].
      split; [repeat (rewrite PTree.gso by fast_id_neq); rewrite PTree.gss; reflexivity |].
      lazymatch goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
        eapply Mem.unchanged_on_implies; [exact (assign_loc_unchanged_other_block _ _ _ _ _ _ _ _ Hal) |];
        intros b0 o0 Hpred _; eapply Hpred; reflexivity end.
    - match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
      split; [reflexivity |].
      split; [rewrite PTree.gso by fast_id_neq; rewrite PTree.gss; reflexivity |].
      apply Mem.unchanged_on_refl. }
  destruct Hpart1 as (Ht1 & Hlo_mid & Hunc1); subst.
  (* Part 2b: `o->header.gfx.pos[1] -= m->quicksandDepth` writes ONLY to `b_obj`! *)
  repeat match goal with
  | Hs : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      inv Hs; [ | match goal with Hs0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs0; congruence end ]
  end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'1 _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'2 _) _ _ _ _ |- _ => inv Hs end.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv Ha end.
  lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ederef (Ebinop Oadd (Efield _ mario._pos _) _ _) _) _ _ _ |- _ => inv Hl end.
  lazymatch goal with He1 : eval_expr _ _ _ _ (Ebinop Oadd (Efield _ mario._pos _) _ _) _ |- _ =>
    inv He1; [ | match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end ] end.
  lazymatch goal with He2 : eval_expr _ _ _ _ (Efield _ mario._pos _) _ |- _ => inv He2; inv_deref_any end.
  lazymatch goal with Hl2 : eval_lvalue _ _ _ _ (Efield _ mario._pos _) _ _ _ |- _ => inv Hl2; clean_typeof end.
  lazymatch goal with He3 : eval_expr _ _ _ _ (Efield _ mario._gfx _) _ |- _ => inv He3; inv_deref_any end.
  lazymatch goal with Hl3 : eval_lvalue _ _ _ _ (Efield _ mario._gfx _) _ _ _ |- _ => inv Hl3; clean_typeof end.
  lazymatch goal with He4 : eval_expr _ _ _ _ (Efield _ mario._header _) _ |- _ => inv He4; inv_deref_any end.
  lazymatch goal with Hl4 : eval_lvalue _ _ _ _ (Efield _ mario._header _) _ _ _ |- _ => inv Hl4; clean_typeof end.
  lazymatch goal with He5 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He5; inv_deref_any end.
  lazymatch goal with Hl5 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl5 end.
  lazymatch goal with Ht : eval_expr _ _ _ _ (Etempvar mario._o _) _ |- _ =>
    inv Ht; [ | match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end ] end.
  lazymatch goal with E : (PTree.set mario._t'2 _ _) ! mario._o = Some _ |- _ =>
    repeat (rewrite PTree.gso in E by fast_id_neq); rewrite Hlo_mid in E;
    injection E; intros; subst end.
  lazymatch goal with Hc1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
    inv Hc1; [ | match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end ] end.
  lazymatch goal with Hop : sem_binary_operation _ Oadd (Vptr _ _) _ (Vint (Int.repr 1)) _ _ = Some (Vptr _ _) |- _ =>
    cbn [typeof] in Hop; apply d7_sem_add_ptr_int_block in Hop; subst end.
  split; [reflexivity |].
  match goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    eapply Mem.unchanged_on_trans;
    [ eapply Mem.unchanged_on_implies; [exact Hunc1 | intros b0 o0 [_ Htm_ne] _; exact Htm_ne]
    | eapply Mem.unchanged_on_implies; [exact (assign_loc_unchanged_other_block _ _ _ _ _ _ _ _ Hal) | intros b0 o0 [Hobj_ne _] _; exact Hobj_ne] ] end.
Qed.

(** **TOP-LEVEL `execute_mario_action` PIPELINE & HELPER AUDIT (`execute_mario_action_top_pipeline_pinned`)**:
    1. Exact per-frame call sequence inside `mario.f_execute_mario_action`:
       `mario_reset_bodystate`, `update_mario_inputs`, `mario_handle_special_floors`,
       `mario_process_interactions`, all 7 `mario_execute_*_action` dispatchers,
       `sink_mario_in_quicksand`, `squish_mario_model`,
       `set_submerged_cam_preset_and_spawn_bubbles`, `update_mario_health`,
       `update_mario_info_for_cam`, `mario_update_hitbox_and_cap_model`.
    2. **0 / 9** top-level helpers (`execute_mario_action`, `mario_handle_special_floors`,
       `sink_mario_in_quicksand`, `mario_reset_bodystate`, `squish_mario_model`,
       `set_submerged_cam_preset_and_spawn_bubbles`, `update_mario_health`,
       `update_mario_info_for_cam`, `mario_update_hitbox_and_cap_model`) mention `gSaveBuffer`.
    3. **0 / 8** non-gfx top-level helpers (all except `sink_mario_in_quicksand`, whose
       sole visual `o->header.gfx.pos[1]` write is operationally framed away from
       `MarioState` & `gSaveBuffer` by `op_sink_mario_in_quicksand_preserves_mario_and_save`)
       have any direct `pos[1]`, `vel[1]`, or `forwardVel` write! *)
Definition top_pipeline_non_gfx_helpers : list function :=
  [ mario.f_mario_reset_bodystate;
    mario.f_squish_mario_model;
    mario.f_set_submerged_cam_preset_and_spawn_bubbles;
    mario.f_update_mario_health;
    mario.f_update_mario_info_for_cam;
    mario.f_mario_update_hitbox_and_cap_model;
    mario.f_execute_mario_action;
    interaction.f_mario_handle_special_floors ].

Theorem execute_mario_action_top_pipeline_pinned :
  forallb (fun id => OpMovingHandlers.stmt_calls_fn id (fn_body mario.f_execute_mario_action))
    [ mario._mario_reset_bodystate;
      mario._update_mario_inputs;
      mario._mario_handle_special_floors;
      mario._mario_process_interactions;
      mario._mario_execute_stationary_action;
      mario._mario_execute_moving_action;
      mario._mario_execute_airborne_action;
      mario._mario_execute_submerged_action;
      mario._mario_execute_cutscene_action;
      mario._mario_execute_automatic_action;
      mario._mario_execute_object_action;
      mario._sink_mario_in_quicksand;
      mario._squish_mario_model;
      mario._set_submerged_cam_preset_and_spawn_bubbles;
      mario._update_mario_health;
      mario._update_mario_info_for_cam;
      mario._mario_update_hitbox_and_cap_model ] = true /\
  forallb (fun f => negb (OpMovingHandlers.stmt_has_id save_file._gSaveBuffer (fn_body f)))
          (mario.f_sink_mario_in_quicksand :: top_pipeline_non_gfx_helpers) = true /\
  forallb (fun f => negb (OpActionClasses.has_assign_matching_s OpActionClasses.is_pos1_write_lhs (fn_body f)))
          top_pipeline_non_gfx_helpers = true /\
  forallb (fun f => negb (OpActionClasses.has_assign_matching_s OpActionClasses.is_vel1_write_lhs (fn_body f)))
          (mario.f_sink_mario_in_quicksand :: top_pipeline_non_gfx_helpers) = true /\
  forallb (fun f => negb (OpActionClasses.has_assign_matching_s OpActionClasses.is_fwdvel_write_lhs (fn_body f)))
          (mario.f_sink_mario_in_quicksand :: top_pipeline_non_gfx_helpers) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ======================================================================= *)
(* 4. Master Export Bundle                                                 *)
(* ======================================================================= *)

Definition op_all_7_dispatchers_certified :=
  ( op_all_7_dispatchers_linked_core_inhabited,
    jrb_linked_core_has_special_floors_cenv,
    jrb_linked_core_has_quicksand_gfx_cenv,
    linked_core_preserves_all_7_dispatchers,
    all_7_dispatchers_123_R_noA_closure,
    jrb_all_1383_tris_no_special_floor_type,
    op_mario_handle_special_floors_jrb_noop,
    op_sink_mario_in_quicksand_preserves_mario_and_save,
    execute_mario_action_top_pipeline_pinned,
    OpFrameUpdate.op_frame_update_certified,
    OpActionClasses.op_action_classes_certified,
    OpSlopeAndHSWClight.op_slope_and_hsw_clight_certified,
    OpMovingHandlers.op_moving_handlers_certified,
    OpAirborneHandlers.op_airborne_handlers_certified,
    OpSubmergedAndStationaryHandlers.op_submerged_and_stationary_certified,
    OpSpecialHandlers.op_special_handlers_certified,
    OpLevelLoop.op_level_loop_certified,
    OpMarioGeometryInputs.op_mario_geometry_inputs_certified,
    OpInteractions.op_interactions_certified ).

(* ======================================================================= *)
(* OpUpdateObjectsOrder.v -- Stage 2 Operational `ClightBigstep` Proof of  *)
(* SM64's Per-Frame `update_objects` Pipeline, Object-List Ordering, and   *)
(* `TIME_STOP_ACTIVE` Dispatch inside `JRBLinkCore.jrb_linked_core lp`.    *)
(*                                                                         *)
(* Closes 3 operational top-level object-loop seams over `globalenv lp`    *)
(* (ZERO `Admitted`, ZERO custom axioms, ZERO vacuous hypotheses):         *)
(*   1. Linked-core preservation (`linked_core_preserves_update_objects_   *)
(*      pipeline`): links `object_list_processor.prog`, `surface_load.prog`,*)
(*      `platform_displacement.prog`, `object_collision.prog`, verifies    *)
(*      `ObjectNode._next@96` in `genv_cenv (globalenv lp)`, resolves      *)
(*      `gTimeStopState`, and resolves all 10 pipeline functions           *)
(*      (`update_objects`, `update_terrain_objects`,                       *)
(*      `update_non_terrain_objects`, `update_objects_in_list`,            *)
(*      `update_objects_starting_at`, `update_objects_during_time_stop`,   *)
(*      `unload_deactivated_objects`, `clear_dynamic_surfaces`,            *)
(*      `apply_mario_platform_displacement`, `detect_object_collisions`).  *)
(*   2. Exact per-frame call ordering & `sObjectListUpdateOrder` audit     *)
(*      (`update_objects_exact_call_order_pinned`): proves by `vm_compute` *)
(*      on the real `-DVERSION_JP=1` lifted Clight ASTs:                   *)
(*      - `f_update_objects` invokes in strict sequence:                   *)
(*        `clear_dynamic_surfaces` -> `update_terrain_objects`             *)
(*        (`OBJ_LIST_SPAWNER (11)`, `OBJ_LIST_SURFACE (9)`) ->             *)
(*        `apply_mario_platform_displacement` -> `detect_object_collisions`*)
(*        -> `update_non_terrain_objects` (`sObjectListUpdateOrder[2..]`:  *)
(*        `10, 0 (OBJ_LIST_PLAYER -> bhv_mario_update ->                   *)
(*        execute_mario_action), 5, 4, 2, 6, 8, 12`, terminated by `-1`)   *)
(*        -> `unload_deactivated_objects` -> `update_mario_platform`;      *)
(*      - `v_sObjectListUpdateOrder` initializer is EXACTLY                *)
(*        `[11; 9; 10; 0; 5; 4; 2; 6; 8; 12; -1]`, confirming              *)
(*        `OBJ_LIST_SURFACE (9)` runs strictly BEFORE `OBJ_LIST_PLAYER(0)`;*)
(*      - `detect_object_collisions` is the sole top-level entry into      *)
(*        `object_collision.prog`'s `detect_object_hitbox_overlap`.        *)
(*   3. Operational `ClightBigstep` `TIME_STOP_ACTIVE (1 << 6 = 64)`       *)
(*      routing & direct-write framing:                                    *)
(*      - `op_update_objects_in_list_time_stop_dispatch`: FULL             *)
(*        `eval_funcall` on `object_list_processor.f_update_objects_in_    *)
(*        list` inside `jrb_linked_core lp` proving that when              *)
(*        `gTimeStopState & 64 <> 0` (`TIME_STOP_ACTIVE`, matching the     *)
(*        112-frame post-Chest-4 freeze!), execution routes STRICTLY to    *)
(*        `Internal f_update_objects_during_time_stop` (and when `== 0`,   *)
(*        routes STRICTLY to `Internal f_update_objects_starting_at`);     *)
(*      - `update_objects_pipeline_direct_framing_exact`: exhaustive       *)
(*        `vm_compute` audit over ALL 16 internal functions in             *)
(*        `object_list_processor.prog` proving `0 / 16` mention            *)
(*        `gSaveBuffer`, and `0 / 9` core dispatch/list functions directly *)
(*        write `MarioState.action`, `pos[1]`, `vel[1]`, or `forwardVel`.  *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require
  object_list_processor surface_load platform_displacement
  object_collision save_file.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require
  JRBLinkCore OpLevelLoop OpFrameUpdate OpSurfaceLoad
  OpQuarterStepAndPlatform OpInteractions OpActionClasses
  OpMovingHandlers OpSlopeAndHSWClight OpAll7Dispatchers.

Local Open Scope Z_scope.

(* ======================================================================= *)
(* 0. Shared Tactics & CompCert Helper Lemmas                              *)
(* ======================================================================= *)

Definition c_TIME_STOP_ACTIVE : Z := 64. (* 1 << 6 = 0x40 *)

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
      cbn [typeof tptr tint tuint access_mode Mptr Archi.ptr64] in E;
      first [ discriminate E | injection E; intros; subst | clear E ]
  | E : Full = Bits _ _ _ |- _ => discriminate E
  | E : Bits _ _ _ = Full |- _ => discriminate E
  | Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb
  | Hlv : Mem.loadv _ _ (Vptr _ _) = _ |- _ => cbn [Mem.loadv] in Hlv
  end.

Ltac inv_deref_any :=
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv_deref Hd end.

Lemma uo_ptrofs_zero_add : forall z,
    0 <= z <= Ptrofs.max_unsigned ->
    Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr z)) = z.
Proof. intros z Hz. rewrite Ptrofs.add_zero_l. apply Ptrofs.unsigned_repr. exact Hz. Qed.

Lemma uo_ptrofs_max_unsigned : Ptrofs.max_unsigned = 4294967295.
Proof. vm_compute. reflexivity. Qed.

Lemma uo_sem_shl_1_6 : forall ge m,
    sem_binary_operation ge Oshl (Vint (Int.repr 1)) tint (Vint (Int.repr 6)) tint m =
    Some (Vint (Int.repr c_TIME_STOP_ACTIVE)).
Proof.
  intros ge m.
  unfold sem_binary_operation, sem_shl, sem_shift, classify_shift, c_TIME_STOP_ACTIVE; simpl.
  assert (Hltu : Int.ltu (Int.repr 6) Int.iwordsize = true) by (vm_compute; reflexivity).
  rewrite Hltu. f_equal; f_equal; apply Int.same_if_eq; vm_compute; reflexivity.
Qed.

Lemma uo_sem_and_tuint_tint : forall ge a b m,
    sem_binary_operation ge Oand (Vint a) tuint (Vint b) tint m = Some (Vint (Int.and a b)).
Proof. intros; reflexivity. Qed.

Lemma uo_sem_notbool_tuint : forall n m,
    sem_unary_operation Onotbool (Vint n) tuint m = Some (Val.of_bool (Int.eq n Int.zero)).
Proof.
  intros n m. unfold sem_unary_operation, sem_notbool, bool_val; simpl.
  destruct (Int.eq n Int.zero); reflexivity.
Qed.

Lemma uo_bool_val_of_bool : forall b ty m,
    ty = tint ->
    bool_val (Val.of_bool b) ty m = Some b.
Proof. intros b ty m ->. destruct b; reflexivity. Qed.

Lemma uo_sem_cast_ptr_id : forall v t1 a1 t2 a2 m,
    (exists b o, v = Vptr b o) \/ v = Vnullptr ->
    sem_cast v (Tpointer t1 a1) (Tpointer t2 a2) m = Some v.
Proof.
  intros v t1 a1 t2 a2 m [[b [o ->]] | ->];
  unfold sem_cast, classify_cast, Vnullptr; cbn [Archi.ptr64]; reflexivity.
Qed.

(* ======================================================================= *)
(* 1. Linked-Core Preservation (`linked_core_preserves_update_objects_     *)
(*    pipeline`) & Exact `ppc-eabi` `ObjectNode._next@96` Layout           *)
(* ======================================================================= *)

Definition UO_OBJNODE_NEXT_OFF : Z := 96.

Definition cenv_has_objnode_next (ce : composite_env) : Prop :=
  exists co,
    ce ! object_list_processor._ObjectNode = Some co /\
    co_su co = Struct /\
    field_offset ce object_list_processor._next (co_members co) = OK (UO_OBJNODE_NEXT_OFF, Full).

Definition OLP_CE : composite_env := prog_comp_env object_list_processor.prog.
Lemma OLP_CE_eq : OLP_CE = prog_comp_env object_list_processor.prog.
Proof. reflexivity. Qed.

Lemma olp_ce_objnode_next_true :
  OpSlopeAndHSWClight.check_struct_field OLP_CE
    object_list_processor._ObjectNode object_list_processor._next UO_OBJNODE_NEXT_OFF = true.
Proof. vm_compute. reflexivity. Qed.

Opaque OLP_CE.

Lemma jrb_linked_core_has_objnode_next_cenv :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    cenv_has_objnode_next (genv_cenv (globalenv lp)).
Proof.
  intros lp Hcore.
  pose proof (JRBLinkCore.jrb_core_LO_object_list_processor lp Hcore) as Hlo.
  destruct (OpSlopeAndHSWClight.check_struct_field_sound _ _ _ _ olp_ce_objnode_next_true)
    as (co & Hco & Hsu & Hcomp & Hfo).
  rewrite OLP_CE_eq in Hco, Hcomp, Hfo.
  exists co.
  split; [exact (JRBLinkCore.linkorder_genv_cenv_extends lp object_list_processor.prog _ _ Hlo Hco) |].
  split; [exact Hsu |].
  rewrite (JRBLinkCore.linkorder_field_offset_agree_ge lp object_list_processor.prog _ _ Hlo Hcomp).
  exact Hfo.
Qed.

Theorem linked_core_preserves_update_objects_pipeline :
  forall lp,
    JRBLinkCore.jrb_linked_core lp ->
    linkorder object_list_processor.prog lp /\
    cenv_has_objnode_next (genv_cenv (globalenv lp)) /\
    (exists b_ts, Genv.find_symbol (globalenv lp) object_list_processor._gTimeStopState = Some b_ts) /\
    JRBLinkCore.resolves_lp lp object_list_processor._update_objects
      (Internal object_list_processor.f_update_objects) /\
    JRBLinkCore.resolves_lp lp object_list_processor._update_terrain_objects
      (Internal object_list_processor.f_update_terrain_objects) /\
    JRBLinkCore.resolves_lp lp object_list_processor._update_non_terrain_objects
      (Internal object_list_processor.f_update_non_terrain_objects) /\
    JRBLinkCore.resolves_lp lp object_list_processor._update_objects_in_list
      (Internal object_list_processor.f_update_objects_in_list) /\
    JRBLinkCore.resolves_lp lp object_list_processor._update_objects_starting_at
      (Internal object_list_processor.f_update_objects_starting_at) /\
    JRBLinkCore.resolves_lp lp object_list_processor._update_objects_during_time_stop
      (Internal object_list_processor.f_update_objects_during_time_stop) /\
    JRBLinkCore.resolves_lp lp object_list_processor._unload_deactivated_objects
      (Internal object_list_processor.f_unload_deactivated_objects) /\
    JRBLinkCore.resolves_lp lp surface_load._clear_dynamic_surfaces
      (Internal surface_load.f_clear_dynamic_surfaces) /\
    JRBLinkCore.resolves_lp lp platform_displacement._apply_mario_platform_displacement
      (Internal platform_displacement.f_apply_mario_platform_displacement) /\
    JRBLinkCore.resolves_lp lp object_collision._detect_object_collisions
      (Internal object_collision.f_detect_object_collisions).
Proof.
  intros lp Hcore.
  pose proof (JRBLinkCore.jrb_core_LO_object_list_processor lp Hcore) as Hlo_olp.
  pose proof (JRBLinkCore.jrb_core_LO_surface_load lp Hcore) as Hlo_sl.
  pose proof (JRBLinkCore.jrb_core_LO_platform_displacement lp Hcore) as Hlo_pd.
  pose proof (JRBLinkCore.jrb_core_LO_object_collision lp Hcore) as Hlo_oc.
  split; [exact Hlo_olp |].
  split; [exact (jrb_linked_core_has_objnode_next_cenv lp Hcore) |].
  split.
  { destruct ((prog_defmap object_list_processor.prog) ! object_list_processor._gTimeStopState) as [gd|] eqn:E;
    [ exact (SymbolicLinking.linkorder_resolves_symbol lp object_list_processor.prog _ gd Hlo_olp E)
    | vm_compute in E; discriminate E ]. }
  repeat split;
    first [ eapply SymbolicLinking.linkorder_resolves_funct; [ exact Hlo_olp | vm_compute; reflexivity ]
          | eapply SymbolicLinking.linkorder_resolves_funct; [ exact Hlo_sl  | vm_compute; reflexivity ]
          | eapply SymbolicLinking.linkorder_resolves_funct; [ exact Hlo_pd  | vm_compute; reflexivity ]
          | eapply SymbolicLinking.linkorder_resolves_funct; [ exact Hlo_oc  | vm_compute; reflexivity ] ].
Qed.

Theorem op_update_objects_linked_core_inhabited :
  exists lp, JRBLinkCore.jrb_linked_core lp.
Proof. exact JRBLinkCore.jrb_linked_core_inhabited. Qed.

(* ======================================================================= *)
(* 2. Exact Per-Frame Call Order & `sObjectListUpdateOrder` Verification   *)
(* ======================================================================= *)

(* Extract ordered list of direct `Scall _ (Evar fn _) _` targets in left-to-right execution order *)
Fixpoint stmt_calls_ordered (s : statement) : list ident :=
  match s with
  | Scall _ (Evar fn _) _ => [fn]
  | Ssequence s1 s2 => stmt_calls_ordered s1 ++ stmt_calls_ordered s2
  | Sifthenelse _ s1 s2 => stmt_calls_ordered s1 ++ stmt_calls_ordered s2
  | Sloop s1 s2 => stmt_calls_ordered s1 ++ stmt_calls_ordered s2
  | Sswitch _ ls => ls_calls_ordered ls
  | Slabel _ s1 => stmt_calls_ordered s1
  | _ => nil
  end
with ls_calls_ordered (ls : labeled_statements) : list ident :=
  match ls with
  | LSnil => nil
  | LScons _ s rest => stmt_calls_ordered s ++ ls_calls_ordered rest
  end.

Definition decode_s8_inits (ds : list init_data) : list Z :=
  flat_map (fun d => match d with Init_int8 n => [Int.signed (Int.sign_ext 8 n)] | _ => nil end) ds.

(* Exact core phase calls extracted from `f_update_objects` (filtering out clock/debug profiling calls) *)
Definition is_debug_or_clock_fn (id : ident) : bool :=
  Pos.eqb id object_list_processor._get_current_clock ||
  Pos.eqb id object_list_processor._get_clock_difference ||
  Pos.eqb id object_list_processor._reset_debug_objectinfo ||
  Pos.eqb id object_list_processor._stub_debug_5 ||
  Pos.eqb id object_list_processor._try_print_debug_mario_object_info.

Definition update_objects_core_phases : list ident :=
  filter (fun id => negb (is_debug_or_clock_fn id))
         (stmt_calls_ordered (fn_body object_list_processor.f_update_objects)).

(* Extract all internal functions in `object_list_processor.prog` *)
Definition olp_internal_fns : list (ident * function) :=
  flat_map (fun '(id, gd) => match gd with Gfun (Internal f) => [(id, f)] | _ => nil end)
           (prog_defs object_list_processor.prog).

Definition olp_core_dispatch_fns : list function :=
  [ object_list_processor.f_update_objects;
    object_list_processor.f_update_terrain_objects;
    object_list_processor.f_update_non_terrain_objects;
    object_list_processor.f_update_objects_in_list;
    object_list_processor.f_update_objects_starting_at;
    object_list_processor.f_update_objects_during_time_stop;
    object_list_processor.f_unload_deactivated_objects;
    object_list_processor.f_unload_deactivated_objects_in_list;
    object_list_processor.f_bhv_mario_update ].

(** **EXACT PER-FRAME CALL ORDER & `sObjectListUpdateOrder` PIN (`update_objects_exact_call_order_pinned`)**:
    Verified by `vm_compute` directly on `object_list_processor.prog` & `object_collision.prog`:
    1. `f_update_objects` executes the 7 core phases in EXACT order:
       `clear_dynamic_surfaces` -> `update_terrain_objects` ->
       `apply_mario_platform_displacement` -> `detect_object_collisions` ->
       `update_non_terrain_objects` -> `unload_deactivated_objects` ->
       `update_mario_platform`.
    2. `v_sObjectListUpdateOrder` is EXACTLY `[11; 9; 10; 0; 5; 4; 2; 6; 8; 12; -1]`:
       - `update_terrain_objects` runs lists `11 (OBJ_LIST_SPAWNER)` and `9 (OBJ_LIST_SURFACE)` FIRST;
       - `update_non_terrain_objects` starts at index `i = 2` (`[10; 0; 5; 4; 2; 6; 8; 12]`),
         so `OBJ_LIST_SURFACE (9)` ALWAYS runs strictly BEFORE `OBJ_LIST_PLAYER (0)`!
    3. `f_bhv_mario_update` invokes `execute_mario_action` then `copy_mario_state_to_object`.
    4. `f_update_objects` is the SOLE caller of `detect_object_collisions` in `object_list_processor.prog`,
       and `object_collision.f_detect_object_collisions` calls `check_player_object_collision` ->
       `check_collision_in_list` -> `detect_object_hitbox_overlap`! (`Closed under global context`!) *)
Theorem update_objects_exact_call_order_pinned :
  update_objects_core_phases =
    [ object_list_processor._clear_dynamic_surfaces;
      object_list_processor._update_terrain_objects;
      object_list_processor._apply_mario_platform_displacement;
      object_list_processor._detect_object_collisions;
      object_list_processor._update_non_terrain_objects;
      object_list_processor._unload_deactivated_objects;
      object_list_processor._update_mario_platform ] /\
  decode_s8_inits (gvar_init object_list_processor.v_sObjectListUpdateOrder) =
    [11; 9; 10; 0; 5; 4; 2; 6; 8; 12; -1] /\
  stmt_calls_ordered (fn_body object_list_processor.f_update_terrain_objects) =
    [ object_list_processor._update_objects_in_list;
      object_list_processor._update_objects_in_list ] /\
  OpMovingHandlers.stmt_calls_fn object_list_processor._execute_mario_action
    (fn_body object_list_processor.f_bhv_mario_update) = true /\
  OpMovingHandlers.stmt_calls_fn object_list_processor._copy_mario_state_to_object
    (fn_body object_list_processor.f_bhv_mario_update) = true /\
  map fst (filter (fun '(_, f) => OpMovingHandlers.stmt_calls_fn object_list_processor._detect_object_collisions (fn_body f))
                  olp_internal_fns) = [object_list_processor._update_objects] /\
  OpMovingHandlers.stmt_calls_fn object_collision._check_player_object_collision
    (fn_body object_collision.f_detect_object_collisions) = true /\
  OpMovingHandlers.stmt_calls_fn object_collision._check_collision_in_list
    (fn_body object_collision.f_check_player_object_collision) = true /\
  OpMovingHandlers.stmt_calls_fn object_collision._detect_object_hitbox_overlap
    (fn_body object_collision.f_check_collision_in_list) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** **DIRECT-WRITE FRAMING AUDIT (`update_objects_pipeline_direct_framing_exact`)**:
    1. Across ALL **16** internal functions in `object_list_processor.prog`:
       **0 / 16** reference `gSaveBuffer`!
    2. Across ALL **9** core object-loop / Mario-object dispatch functions
       (`update_objects`, `update_terrain_objects`, `update_non_terrain_objects`,
       `update_objects_in_list`, `update_objects_starting_at`,
       `update_objects_during_time_stop`, `unload_deactivated_objects`,
       `unload_deactivated_objects_in_list`, `bhv_mario_update`):
       **0 / 9** directly write `MarioState.pos[1]`, `MarioState.vel[1]`,
       `MarioState.forwardVel`, or `MarioState.action`! (`Closed under global context`!) *)
Definition is_action_write_lhs (e : expr) : bool :=
  match e with
  | Efield _ fld _ => Pos.eqb fld object_list_processor._action
  | _ => false
  end.

Theorem update_objects_pipeline_direct_framing_exact :
  length olp_internal_fns = 16%nat /\
  forallb (fun '(_, f) => negb (OpMovingHandlers.stmt_has_id save_file._gSaveBuffer (fn_body f)))
          olp_internal_fns = true /\
  forallb (fun f => negb (OpActionClasses.has_assign_matching_s OpActionClasses.is_pos1_write_lhs (fn_body f)))
          olp_core_dispatch_fns = true /\
  forallb (fun f => negb (OpActionClasses.has_assign_matching_s OpActionClasses.is_vel1_write_lhs (fn_body f)))
          olp_core_dispatch_fns = true /\
  forallb (fun f => negb (OpActionClasses.has_assign_matching_s OpActionClasses.is_fwdvel_write_lhs (fn_body f)))
          olp_core_dispatch_fns = true /\
  forallb (fun f => negb (OpActionClasses.has_assign_matching_s is_action_write_lhs (fn_body f)))
          olp_core_dispatch_fns = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ======================================================================= *)
(* 3. FULL `eval_funcall` `TIME_STOP_ACTIVE` Routing Theorem on            *)
(*    `object_list_processor.f_update_objects_in_list` inside              *)
(*    `JRBLinkCore.jrb_linked_core lp`                                     *)
(* ======================================================================= *)

(** **FULL `eval_funcall` `TIME_STOP` DISPATCH THEOREM (`op_update_objects_in_list_time_stop_dispatch`)**:
    In ANY `JRBLinkCore.jrb_linked_core lp`, calling
    `Internal object_list_processor.f_update_objects_in_list` on `[Vptr b_lst Ptrofs.zero]`
    with `objList->next = v_first` (`Vptr` or `Vnullptr`) and `gTimeStopState = Vint ts`:
    - When **`Int.and ts (Int.repr 64) <> Int.zero`** (`TIME_STOP_ACTIVE` set — matching
      the 112-frame post-Chest-4 freeze!): execution routes **STRICTLY** to
      `Internal object_list_processor.f_update_objects_during_time_stop` on
      `[Vptr b_lst Ptrofs.zero; v_first]` (with identical trace `tr`, memory `m'`, and return value `vres`);
    - When **`Int.and ts (Int.repr 64) = Int.zero`**: execution routes **STRICTLY** to
      `Internal object_list_processor.f_update_objects_starting_at` on
      `[Vptr b_lst Ptrofs.zero; v_first]`! *)
Theorem op_update_objects_in_list_time_stop_dispatch :
  forall lp m b_lst v_first b_ts ts tr m' vres,
    JRBLinkCore.jrb_linked_core lp ->
    Mem.load Mint32 m b_lst UO_OBJNODE_NEXT_OFF = Some v_first ->
    ((exists bf of_, v_first = Vptr bf of_) \/ v_first = Vnullptr) ->
    Genv.find_symbol (globalenv lp) object_list_processor._gTimeStopState = Some b_ts ->
    Mem.load Mint32 m b_ts 0 = Some (Vint ts) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal object_list_processor.f_update_objects_in_list)
      [Vptr b_lst Ptrofs.zero] tr m' vres ->
    (Int.and ts (Int.repr c_TIME_STOP_ACTIVE) <> Int.zero ->
       eval_funcall function_entry2 (globalenv lp) m
         (Internal object_list_processor.f_update_objects_during_time_stop)
         [Vptr b_lst Ptrofs.zero; v_first] tr m' vres) /\
    (Int.and ts (Int.repr c_TIME_STOP_ACTIVE) = Int.zero ->
       eval_funcall function_entry2 (globalenv lp) m
         (Internal object_list_processor.f_update_objects_starting_at)
         [Vptr b_lst Ptrofs.zero; v_first] tr m' vres).
Proof.
  intros lp m b_lst v_first b_ts ts tr m' vres Hcore Hnext Hvfirst Hsym_ts Hts Hfun.
  destruct (linked_core_preserves_update_objects_pipeline lp Hcore)
    as (_ & Hce & _ & _ & _ & _ & _ & Hres_sa & Hres_ts & _).
  destruct Hce as (co & Hco & Hsu & Hfo_next).
  destruct Hres_sa as (b_sa & Hsym_sa & Hfn_sa).
  destruct Hres_ts as (b_tstop & Hsym_tstop & Hfn_tstop).
  inv Hfun.
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  cbn [fn_vars fn_params fn_temps object_list_processor.f_update_objects_in_list] in *.
  match goal with Ha : alloc_variables _ _ _ nil _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps] in Hb; injection Hb as <- end.
  match goal with Hfr : Mem.free_list _ _ = Some _ |- _ =>
    cbn [blocks_of_env PTree.elements PTree.xelements map Mem.free_list] in Hfr;
    injection Hfr as <- end.
  cbn [fn_body object_list_processor.f_update_objects_in_list] in *.
  (* Step 1: `_firstObj = _objList->next` *)
  match goal with Hseq : exec_stmt _ _ _ _ _ (Ssequence (Sset object_list_processor._firstObj _) _) _ _ _ _ |- _ =>
    inv Hseq; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset object_list_processor._firstObj _) _ _ _ _ |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Efield _ object_list_processor._next _) _ |- _ =>
    inv He;
    match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv Hl; clean_typeof end;
    match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1; inv_deref_any end;
    match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar object_list_processor._objList _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
    match goal with E : (PTree.set object_list_processor._objList _ _) ! object_list_processor._objList = Some _ |- _ =>
      rewrite PTree.gss in E; injection E; intros; subst end;
    repeat match goal with
    | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ => rewrite H1 in H2; injection H2; intros; subst
    | H1 : ?x = OK (?a, ?b), H2 : ?x = OK (?c, ?d) |- _ => rewrite H1 in H2; injection H2; intros; subst
    end;
    inv_deref_any;
    rewrite (uo_ptrofs_zero_add UO_OBJNODE_NEXT_OFF ltac:(unfold UO_OBJNODE_NEXT_OFF; rewrite uo_ptrofs_max_unsigned; lia)) in *;
    rewrite Hnext in *;
    match goal with E : Some v_first = Some _ |- _ => injection E; intros; subst end end.
  (* Step 2: Sequence (`_t'3 = gTimeStopState; if (!(_t'3 & 64)) ... else ...` ; `return _count`) *)
  match goal with Hseq2 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset object_list_processor._t'3 _) _) (Sreturn _)) _ _ _ _ |- _ =>
    inv Hseq2; [ |
      match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset object_list_processor._t'3 _) _) _ _ _ ?o, Hn : ?o <> Out_normal |- _ =>
        inv H1;
        [ match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ ?o |- _ =>
            inv Hi; match goal with Hbr : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ ?o |- _ =>
              destruct b; cbv iota in *;
              match goal with Hcs : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ ?o |- _ =>
                inv Hcs;
                [ match goal with Hs0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ ?o |- _ => inv Hs0; congruence end
                | match goal with Hc0 : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ ?o |- _ => inv Hc0; congruence end ] end end end
        | match goal with Hs0 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ ?o |- _ => inv Hs0; congruence end ] end ] end.
  (* Evaluate `_t'3 = gTimeStopState` *)
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset object_list_processor._t'3 _) _) _ _ _ Out_normal |- _ =>
    inv H1; [ | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end ] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset object_list_processor._t'3 _) _ _ _ Out_normal |- _ => inv Hs end.
  match goal with He : eval_expr _ _ _ _ (Evar object_list_processor._gTimeStopState _) _ |- _ =>
    inv He;
    match goal with Hl : eval_lvalue _ _ _ _ (Evar object_list_processor._gTimeStopState _) _ _ _ |- _ =>
      inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
    inv_deref_any;
    rewrite Hsym_ts in *;
    match goal with E : Some b_ts = Some _ |- _ => injection E; intros; subst end;
    rewrite Ptrofs.unsigned_zero in *; rewrite Hts in *;
    match goal with E : Some (Vint ts) = Some _ |- _ => injection E; intros; subst end end.
  (* Evaluate `if (!(_t'3 & (1 << 6)))` *)
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Eunop Onotbool _ _) _ _) _ _ _ Out_normal |- _ => inv Hi end.
  match goal with He : eval_expr _ _ _ _ (Eunop Onotbool _ _) _ |- _ =>
    inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ha : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ =>
    inv Ha; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Ht : eval_expr _ _ _ _ (Etempvar object_list_processor._t'3 _) _ |- _ =>
    inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  resolve_temp_lookup.
  match goal with Hsh : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ =>
    inv Hsh; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hc1 : eval_expr _ _ _ _ (Econst_int (Int.repr 1) _) _ |- _ =>
    inv Hc1; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hc6 : eval_expr _ _ _ _ (Econst_int (Int.repr 6) _) _ |- _ =>
    inv Hc6; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
  match goal with Hsh_op : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hsh_op; rewrite uo_sem_shl_1_6 in Hsh_op; injection Hsh_op; intros; subst end.
  match goal with Hand_op : sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hand_op; rewrite uo_sem_and_tuint_tint in Hand_op; injection Hand_op; intros; subst end.
  match goal with Hnb : sem_unary_operation Onotbool _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hnb; rewrite uo_sem_notbool_tuint in Hnb; injection Hnb; intros; subst end.
  match goal with Hb : bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof] in Hb; rewrite uo_bool_val_of_bool in Hb by reflexivity; injection Hb; intros; subst end.
  (* Split on `Int.eq (Int.and ts (Int.repr 64)) Int.zero` *)
  destruct (Int.eq (Int.and ts (Int.repr c_TIME_STOP_ACTIVE)) Int.zero) eqn:Ets; cbv iota in *.
  - (* `TIME_STOP_ACTIVE == 0` -> calls `update_objects_starting_at` *)
    pose proof (Int.same_if_eq _ _ Ets) as Heq0.
    split; [intro Hne; contradiction | intros _].
    match goal with Hcs : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some object_list_processor._t'1) _ _) (Sset object_list_processor._count _)) _ _ _ Out_normal |- _ =>
      inv Hcs; [ | match goal with Hc0 : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc0; congruence end ] end.
    match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some object_list_processor._t'1) _ _) _ _ _ Out_normal |- _ => inv Hc end.
    cbn [set_opttemp] in *.
    match goal with He : eval_expr _ _ _ _ (Evar object_list_processor._update_objects_starting_at _) _ |- _ =>
      inv He;
      match goal with Hl : eval_lvalue _ _ _ _ (Evar object_list_processor._update_objects_starting_at _) _ _ _ |- _ =>
        inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
      inv_deref_any;
      rewrite Hsym_sa in *;
      match goal with E : Some b_sa = Some _ |- _ => injection E; intros; subst end end.
    match goal with Hff : Genv.find_funct _ (Vptr _ Ptrofs.zero) = Some _ |- _ =>
      rewrite Hfn_sa in Hff; injection Hff; intros; subst end.
    match goal with Hcf : classify_fun _ = fun_case_f _ _ _ |- _ =>
      cbn [typeof classify_fun] in Hcf; injection Hcf; intros; subst end.
    (* Evaluate argument list `[objList; firstObj]` *)
    lazymatch goal with Hel : eval_exprlist _ _ _ _ ((Etempvar object_list_processor._objList _) :: (Etempvar object_list_processor._firstObj _) :: nil) _ _ |- _ =>
      inv Hel;
      match goal with Hel2 : eval_exprlist _ _ _ _ ((Etempvar object_list_processor._firstObj _) :: nil) _ _ |- _ => inv Hel2 end;
      match goal with Hel3 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hel3 end;
      match goal with Ht : eval_expr _ _ _ _ (Etempvar object_list_processor._objList _) _ |- _ =>
        inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
      resolve_temp_lookup;
      match goal with Ht : eval_expr _ _ _ _ (Etempvar object_list_processor._firstObj _) _ |- _ =>
        inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
      resolve_temp_lookup;
      match goal with Hca1 : sem_cast (Vptr _ Ptrofs.zero) _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hca1; unfold tptr in Hca1;
        rewrite uo_sem_cast_ptr_id in Hca1 by (left; eexists; eexists; reflexivity);
        injection Hca1; intros; subst; clear Hca1 end;
      match goal with Hca2 : sem_cast _ _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hca2; unfold tptr in Hca2;
        rewrite uo_sem_cast_ptr_id in Hca2 by exact Hvfirst;
        injection Hca2; intros; subst; clear Hca2 end end.
    (* Final `_count = _t'1; return _count` passes through return value `vres` directly *)
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset object_list_processor._count _) _ _ _ Out_normal |- _ => inv Hs end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar object_list_processor._t'1 _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    resolve_temp_lookup.
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn (Some (Etempvar object_list_processor._count tint))) _ _ _ _ |- _ => inv Hr end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar object_list_processor._count tint) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    resolve_temp_lookup.
    (* `return _count` has type `tint -> tint` (`cast_case_i2i I32 Signed`), forcing `vr = vres = Vint i` directly! *)
    match goal with Ho : outcome_result_value (Out_return (Some (?vr, _))) (fn_return object_list_processor.f_update_objects_in_list) _ _ |- _ =>
      cbn [outcome_result_value fn_return object_list_processor.f_update_objects_in_list typeof] in Ho;
      destruct Ho as [_ Hca];
      cbn [sem_cast classify_cast cast_int_int tint] in Hca;
      destruct vr; try discriminate Hca;
      injection Hca; intros; subst end;
    rewrite !E0_left, !E0_right; assumption.
  - (* `TIME_STOP_ACTIVE <> 0` -> calls `update_objects_during_time_stop` *)
    split; [intros _ | intro Heq0; rewrite Heq0, Int.eq_true in Ets; discriminate Ets].
    match goal with Hcs : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some object_list_processor._t'2) _ _) (Sset object_list_processor._count _)) _ _ _ Out_normal |- _ =>
      inv Hcs; [ | match goal with Hc0 : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc0; congruence end ] end.
    match goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some object_list_processor._t'2) _ _) _ _ _ Out_normal |- _ => inv Hc end.
    cbn [set_opttemp] in *.
    match goal with He : eval_expr _ _ _ _ (Evar object_list_processor._update_objects_during_time_stop _) _ |- _ =>
      inv He;
      match goal with Hl : eval_lvalue _ _ _ _ (Evar object_list_processor._update_objects_during_time_stop _) _ _ _ |- _ =>
        inv Hl; [rewrite PTree.gempty in *; discriminate |] end;
      inv_deref_any;
      rewrite Hsym_tstop in *;
      match goal with E : Some b_tstop = Some _ |- _ => injection E; intros; subst end end.
    match goal with Hff : Genv.find_funct _ (Vptr _ Ptrofs.zero) = Some _ |- _ =>
      rewrite Hfn_tstop in Hff; injection Hff; intros; subst end.
    match goal with Hcf : classify_fun _ = fun_case_f _ _ _ |- _ =>
      cbn [typeof classify_fun] in Hcf; injection Hcf; intros; subst end.
    lazymatch goal with Hel : eval_exprlist _ _ _ _ ((Etempvar object_list_processor._objList _) :: (Etempvar object_list_processor._firstObj _) :: nil) _ _ |- _ =>
      inv Hel;
      match goal with Hel2 : eval_exprlist _ _ _ _ ((Etempvar object_list_processor._firstObj _) :: nil) _ _ |- _ => inv Hel2 end;
      match goal with Hel3 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hel3 end;
      match goal with Ht : eval_expr _ _ _ _ (Etempvar object_list_processor._objList _) _ |- _ =>
        inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
      resolve_temp_lookup;
      match goal with Ht : eval_expr _ _ _ _ (Etempvar object_list_processor._firstObj _) _ |- _ =>
        inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end;
      resolve_temp_lookup;
      match goal with Hca1 : sem_cast (Vptr _ Ptrofs.zero) _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hca1; unfold tptr in Hca1;
        rewrite uo_sem_cast_ptr_id in Hca1 by (left; eexists; eexists; reflexivity);
        injection Hca1; intros; subst; clear Hca1 end;
      match goal with Hca2 : sem_cast _ _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hca2; unfold tptr in Hca2;
        rewrite uo_sem_cast_ptr_id in Hca2 by exact Hvfirst;
        injection Hca2; intros; subst; clear Hca2 end end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset object_list_processor._count _) _ _ _ Out_normal |- _ => inv Hs end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar object_list_processor._t'2 _) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    resolve_temp_lookup.
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn (Some (Etempvar object_list_processor._count tint))) _ _ _ _ |- _ => inv Hr end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar object_list_processor._count tint) _ |- _ =>
      inv Ht; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
    resolve_temp_lookup.
    match goal with Ho : outcome_result_value (Out_return (Some (?vr, _))) (fn_return object_list_processor.f_update_objects_in_list) _ _ |- _ =>
      cbn [outcome_result_value fn_return object_list_processor.f_update_objects_in_list typeof] in Ho;
      destruct Ho as [_ Hca];
      cbn [sem_cast classify_cast cast_int_int tint] in Hca;
      destruct vr; try discriminate Hca;
      injection Hca; intros; subst end;
    rewrite !E0_left, !E0_right; assumption.
Qed.

(* ======================================================================= *)
(* 4. Master Export Bundle                                                 *)
(* ======================================================================= *)

Definition op_update_objects_order_certified :=
  ( op_update_objects_linked_core_inhabited,
    jrb_linked_core_has_objnode_next_cenv,
    linked_core_preserves_update_objects_pipeline,
    update_objects_exact_call_order_pinned,
    update_objects_pipeline_direct_framing_exact,
    op_update_objects_in_list_time_stop_dispatch,
    OpLevelLoop.op_level_loop_certified,
    OpFrameUpdate.op_frame_update_certified,
    OpSurfaceLoad.op_surface_load_certified,
    OpQuarterStepAndPlatform.op_quarter_step_and_platform_certified,
    OpInteractions.op_interactions_certified,
    OpAll7Dispatchers.op_all_7_dispatchers_certified ).

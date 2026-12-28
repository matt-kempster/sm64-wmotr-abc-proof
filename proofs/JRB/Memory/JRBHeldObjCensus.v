(* ======================================================================= *)
(* JRBHeldObjCensus.v — Syntactic CompCert Clight AST Census & Layout Pins *)
(* over lifted -DVERSION_JP SM64 TUs (SM64.Generated).                     *)
(*                                                                         *)
(* Bridges JRBMemIsolation.v's CompCert Mem.mem invariants directly to the *)
(* real lifted VERSION_JP Clight ASTs, with ZERO custom axioms:            *)
(*   (1) Exact composite-env layout pins for struct MarioState & Object    *)
(*       (matching every byte offset in JRBMemIsolation.v).                *)
(*   (2) Exhaustive heldObj & riddenObj writer + address-taken + grab-site *)
(*       census across all 11 Mario/interaction/level TUs.                 *)
(*   (3) Act 3-6 Unagi oAnimState (rawData.asS32[26]) writer census over   *)
(*       f_bhv_unagi_init, f_bhv_unagi_loop, f_bhv_unagi_subobject_loop.   *)
(*   (4) Post-spawn Star 3 oAction == 3 oPosX/Y/Z non-write certificate    *)
(*       over obj_behaviors.f_bhv_star_spawn_loop.                         *)
(*   (5) VERSION_JP platform_displacement & object_list_processor pins     *)
(*       confirming clear_mario_platform omission on JP and non-mutation   *)
(*       of platform->oPos in apply_platform_displacement.                 *)
(* ======================================================================= *)

From Coq Require Import String ZArith List Bool.
From compcert Require Import Coqlib Maps Errors Integers AST Ctypes Cop Clight Clightdefs.
Import Clightdefs.ClightNotations.
From SM64.Generated Require mario mario_step mario_actions_stationary
  mario_actions_moving mario_actions_airborne mario_actions_submerged
  mario_actions_cutscene mario_actions_automatic mario_actions_object
  interaction level_update platform_displacement object_list_processor
  obj_behaviors obj_behaviors_2 behavior_actions.
From SM64.Proofs.Memory Require Import JRBMemIsolation.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope clight_scope.

(* ----------------------------------------------------------------------- *)
(* 1. Exact VERSION_JP CompCert Composite Environment Layout Pins.         *)
(*    Every byte offset constant in JRBMemIsolation.v is verified directly *)
(*    against interaction.composite_definitions (32-bit ppc-eabi target).  *)
(* ----------------------------------------------------------------------- *)

Definition jrb_ce_res : res composite_env :=
  build_composite_env interaction.composites.

Definition check_struct_size (sid : ident) (expected : Z) : bool :=
  match jrb_ce_res with
  | OK ce =>
      match ce ! sid with
      | Some co => Z.eqb (co_sizeof co) expected
      | None => false
      end
  | Error _ => false
  end.

Definition check_field_off (sid fid : ident) (expected : Z) : bool :=
  match jrb_ce_res with
  | OK ce =>
      match ce ! sid with
      | Some co =>
          match field_offset ce fid (co_members co) with
          | OK (ofs, Full) => Z.eqb ofs expected
          | _ => false
          end
      | None => false
      end
  | Error _ => false
  end.

Theorem clight_layout_pins_exact :
  check_struct_size interaction._Object OBJ_SIZE = true /\
  check_field_off interaction._MarioState interaction._input MS_INPUT_OFF = true /\
  check_field_off interaction._MarioState interaction._action MS_ACTION_OFF = true /\
  check_field_off interaction._MarioState interaction._interactObj MS_INTERACT_OFF = true /\
  check_field_off interaction._MarioState interaction._heldObj MS_HELD_OFF = true /\
  check_field_off interaction._MarioState interaction._usedObj MS_USED_OFF = true /\
  check_field_off interaction._MarioState interaction._riddenObj MS_RIDDEN_OFF = true /\
  check_field_off interaction._MarioState interaction._marioObj MS_MARIOOBJ_OFF = true /\
  check_field_off interaction._Object interaction._activeFlags O_ACTIVE_FLAGS = true /\
  check_field_off interaction._Object interaction._rawData OBJ_RAW_OFF = true /\
  check_field_off interaction._Object interaction._behavior O_BHV = true /\
  check_field_off interaction._Object interaction._platform O_PLATFORM = true.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 2. MarioState.heldObj & MarioState.riddenObj Exhaustive Writer Census   *)
(*    across all 11 Mario / interaction / level_update VERSION_JP TUs.     *)
(* ----------------------------------------------------------------------- *)

Definition ID_MS     : ident := mario._MarioState.
Definition ID_OBJ    : ident := interaction._Object.
Definition ID_HELD   : ident := mario._heldObj.
Definition ID_RIDDEN : ident := mario._riddenObj.
Definition ID_USED   : ident := mario._usedObj.
Definition ID_GRAB   : ident := interaction._mario_grab_used_object.
Definition ID_RAW    : ident := interaction._rawData.
Definition ID_ASS32  : ident := obj_behaviors_2._asS32.
Definition ID_ASF32  : ident := obj_behaviors._asF32.

Definition is_ms_field (fld : ident) (e : expr) : bool :=
  match e with
  | Efield b f _ =>
      Pos.eqb f fld &&
      match typeof b with
      | Tstruct id _ => Pos.eqb id ID_MS
      | _ => false
      end
  | _ => false
  end.

Definition is_null_rhs (e : expr) : bool :=
  match e with
  | Econst_int n _ => Int.eq n Int.zero
  | Ecast (Econst_int n _) _ => Int.eq n Int.zero
  | _ => false
  end.

Fixpoint expr_takes_ms_field_addr (fld : ident) (e : expr) : bool :=
  match e with
  | Eaddrof b _ => is_ms_field fld b || expr_takes_ms_field_addr fld b
  | Efield b _ _ | Ederef b _ | Eunop _ b _ | Ecast b _ =>
      expr_takes_ms_field_addr fld b
  | Ebinop _ x y _ =>
      expr_takes_ms_field_addr fld x || expr_takes_ms_field_addr fld y
  | _ => false
  end.

Fixpoint stmt_takes_ms_field_addr (fld : ident) (s : statement) : bool :=
  match s with
  | Sassign l r =>
      expr_takes_ms_field_addr fld l || expr_takes_ms_field_addr fld r
  | Sset _ e => expr_takes_ms_field_addr fld e
  | Scall _ f args =>
      expr_takes_ms_field_addr fld f ||
      existsb (expr_takes_ms_field_addr fld) args
  | Sbuiltin _ _ _ args => existsb (expr_takes_ms_field_addr fld) args
  | Ssequence s1 s2 =>
      stmt_takes_ms_field_addr fld s1 || stmt_takes_ms_field_addr fld s2
  | Sifthenelse c s1 s2 =>
      expr_takes_ms_field_addr fld c ||
      stmt_takes_ms_field_addr fld s1 ||
      stmt_takes_ms_field_addr fld s2
  | Sloop s1 s2 =>
      stmt_takes_ms_field_addr fld s1 || stmt_takes_ms_field_addr fld s2
  | Sswitch c ls =>
      expr_takes_ms_field_addr fld c || lstmt_takes_ms_field_addr fld ls
  | Sreturn (Some e) => expr_takes_ms_field_addr fld e
  | Slabel _ s1 => stmt_takes_ms_field_addr fld s1
  | _ => false
  end
with lstmt_takes_ms_field_addr (fld : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest =>
      stmt_takes_ms_field_addr fld s || lstmt_takes_ms_field_addr fld rest
  end.

Fixpoint stmt_writes_ms_field_nonnull (fld : ident) (s : statement) : bool :=
  match s with
  | Sassign l r => is_ms_field fld l && negb (is_null_rhs r)
  | Ssequence s1 s2 =>
      stmt_writes_ms_field_nonnull fld s1 || stmt_writes_ms_field_nonnull fld s2
  | Sifthenelse _ s1 s2 =>
      stmt_writes_ms_field_nonnull fld s1 || stmt_writes_ms_field_nonnull fld s2
  | Sloop s1 s2 =>
      stmt_writes_ms_field_nonnull fld s1 || stmt_writes_ms_field_nonnull fld s2
  | Sswitch _ ls => lstmt_writes_ms_field_nonnull fld ls
  | Slabel _ s1 => stmt_writes_ms_field_nonnull fld s1
  | _ => false
  end
with lstmt_writes_ms_field_nonnull (fld : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest =>
      stmt_writes_ms_field_nonnull fld s || lstmt_writes_ms_field_nonnull fld rest
  end.

Fixpoint stmt_calls_ident (target : ident) (s : statement) : bool :=
  match s with
  | Scall _ (Evar fid _) _ => Pos.eqb fid target
  | Ssequence s1 s2 => stmt_calls_ident target s1 || stmt_calls_ident target s2
  | Sifthenelse _ s1 s2 => stmt_calls_ident target s1 || stmt_calls_ident target s2
  | Sloop s1 s2 => stmt_calls_ident target s1 || stmt_calls_ident target s2
  | Sswitch _ ls => lstmt_calls_ident target ls
  | Slabel _ s1 => stmt_calls_ident target s1
  | _ => false
  end
with lstmt_calls_ident (target : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest =>
      stmt_calls_ident target s || lstmt_calls_ident target rest
  end.

Definition gdef_filter_fns (pred : function -> bool)
    (gdefs : list (ident * globdef fundef type)) : list ident :=
  flat_map (fun '(id, gd) =>
    match gd with
    | Gfun (Internal f) => if pred f then [id] else []
    | _ => []
    end) gdefs.

Definition mario_core_tus : list (list (ident * globdef fundef type)) :=
  [ mario.global_definitions;
    mario_step.global_definitions;
    mario_actions_stationary.global_definitions;
    mario_actions_moving.global_definitions;
    mario_actions_airborne.global_definitions;
    mario_actions_submerged.global_definitions;
    mario_actions_cutscene.global_definitions;
    mario_actions_automatic.global_definitions;
    mario_actions_object.global_definitions;
    interaction.global_definitions;
    level_update.global_definitions ].

(* (2a) Neither &m->heldObj nor &m->riddenObj is EVER taken in any Mario/interaction TU. *)
Theorem heldObj_and_riddenObj_addr_never_taken :
  flat_map (gdef_filter_fns (fun f => stmt_takes_ms_field_addr ID_HELD (fn_body f)))
           mario_core_tus = [] /\
  flat_map (gdef_filter_fns (fun f => stmt_takes_ms_field_addr ID_RIDDEN (fn_body f)))
           mario_core_tus = [].
Proof.
  split; vm_compute; reflexivity.
Qed.

(* (2b) Across all 11 Mario/interaction/level TUs, mario_grab_used_object is
        the SOLE non-NULL writer of MarioState.heldObj. *)
Theorem heldObj_sole_nonnull_writer :
  flat_map (gdef_filter_fns (fun f => stmt_writes_ms_field_nonnull ID_HELD (fn_body f)))
           mario_core_tus = [interaction._mario_grab_used_object].
Proof.
  vm_compute; reflexivity.
Qed.

(* (2c) Across all 11 Mario/interaction/level TUs, interact_koopa_shell is
        the SOLE non-NULL writer of MarioState.riddenObj (unreachable in JRB A1
        because JRB Area 1 spawns 0 INTERACT_KOOPA_SHELL objects). *)
Theorem riddenObj_sole_nonnull_writer :
  flat_map (gdef_filter_fns (fun f => stmt_writes_ms_field_nonnull ID_RIDDEN (fn_body f)))
           mario_core_tus = [interaction._interact_koopa_shell].
Proof.
  vm_compute; reflexivity.
Qed.

(* (2d) Exact exhaustive list of all 5 call sites of mario_grab_used_object. *)
Theorem mario_grab_used_object_call_sites :
  flat_map (gdef_filter_fns (fun f => stmt_calls_ident ID_GRAB (fn_body f)))
           mario_core_tus =
  [ mario_actions_moving._act_dive_slide;
    mario_actions_airborne._act_dive;
    mario_actions_submerged._check_water_grab;
    mario_actions_object._act_picking_up;
    mario_actions_object._act_picking_up_bowser ].
Proof.
  vm_compute; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 3. Object rawData.asS32[idx] / rawData.asF32[idx] Writer Census         *)
(*    for Unagi (oAnimState = index 26) & Star 3 (oPosX/Y/Z = 6, 7, 8).    *)
(* ----------------------------------------------------------------------- *)

Definition is_obj_raw_idx (arr_fld : ident) (idx : Z) (e : expr) : bool :=
  match e with
  | Ederef (Ebinop Oadd (Efield (Efield _ rf _) af _) (Econst_int n _) _) _ =>
      Pos.eqb rf ID_RAW && Pos.eqb af arr_fld && Z.eqb (Int.signed n) idx
  | _ => false
  end.

Fixpoint stmt_writes_raw_idx (arr_fld : ident) (idx : Z) (s : statement) : bool :=
  match s with
  | Sassign l _ => is_obj_raw_idx arr_fld idx l
  | Ssequence s1 s2 =>
      stmt_writes_raw_idx arr_fld idx s1 || stmt_writes_raw_idx arr_fld idx s2
  | Sifthenelse _ s1 s2 =>
      stmt_writes_raw_idx arr_fld idx s1 || stmt_writes_raw_idx arr_fld idx s2
  | Sloop s1 s2 =>
      stmt_writes_raw_idx arr_fld idx s1 || stmt_writes_raw_idx arr_fld idx s2
  | Sswitch _ ls => lstmt_writes_raw_idx arr_fld idx ls
  | Slabel _ s1 => stmt_writes_raw_idx arr_fld idx s1
  | _ => false
  end
with lstmt_writes_raw_idx (arr_fld : ident) (idx : Z) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest =>
      stmt_writes_raw_idx arr_fld idx s || lstmt_writes_raw_idx arr_fld idx rest
  end.

Fixpoint stmt_writes_raw_idx_nonzero (arr_fld : ident) (idx : Z) (s : statement) : bool :=
  match s with
  | Sassign l r => is_obj_raw_idx arr_fld idx l && negb (is_null_rhs r)
  | Ssequence s1 s2 =>
      stmt_writes_raw_idx_nonzero arr_fld idx s1 || stmt_writes_raw_idx_nonzero arr_fld idx s2
  | Sifthenelse _ s1 s2 =>
      stmt_writes_raw_idx_nonzero arr_fld idx s1 || stmt_writes_raw_idx_nonzero arr_fld idx s2
  | Sloop s1 s2 =>
      stmt_writes_raw_idx_nonzero arr_fld idx s1 || stmt_writes_raw_idx_nonzero arr_fld idx s2
  | Sswitch _ ls => lstmt_writes_raw_idx_nonzero arr_fld idx ls
  | Slabel _ s1 => stmt_writes_raw_idx_nonzero arr_fld idx s1
  | _ => false
  end
with lstmt_writes_raw_idx_nonzero (arr_fld : ident) (idx : Z) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest =>
      stmt_writes_raw_idx_nonzero arr_fld idx s || lstmt_writes_raw_idx_nonzero arr_fld idx rest
  end.

(* (3a) bhv_unagi_loop NEVER writes oAnimState (rawData.asS32[26]). *)
Theorem bhv_unagi_loop_no_anim_state_write :
  stmt_writes_raw_idx ID_ASS32 26 (fn_body obj_behaviors_2.f_bhv_unagi_loop) = false.
Proof.
  vm_compute; reflexivity.
Qed.

(* (3b) bhv_unagi_subobject_loop NEVER writes a nonzero value to oAnimState
        (its only write at unagi.inc.c:190 stores 0). *)
Theorem bhv_unagi_subobject_loop_no_nonzero_anim_state :
  stmt_writes_raw_idx_nonzero ID_ASS32 26
    (fn_body obj_behaviors_2.f_bhv_unagi_subobject_loop) = false.
Proof.
  vm_compute; reflexivity.
Qed.

(* (3c) In f_bhv_unagi_init, the Act 3-6 path (oBhvParams2ndByte != 1, i.e.,
        BPARAM2(0x02) from levels/jrb/script.c:33) NEVER writes oAnimState!
        We extract the exact top-level `if (t != 1) then S_then else S_else`
        and certify that S_then has zero writes to rawData.asS32[26]. *)
Definition extract_unagi_init_non_act2_branch (s : statement) : option statement :=
  match s with
  | Ssequence (Ssequence _ (Ssequence _ (Sifthenelse (Ebinop One _ (Econst_int n _) _) s_then _))) s_tail =>
      if Int.eq n Int.one then Some (Ssequence s_then s_tail) else None
  | _ => None
  end.

Theorem bhv_unagi_init_act36_no_anim_state_write :
  match extract_unagi_init_non_act2_branch (fn_body obj_behaviors_2.f_bhv_unagi_init) with
  | Some s_act36 => stmt_writes_raw_idx ID_ASS32 26 s_act36 = false
  | None => False
  end.
Proof.
  vm_compute; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 4. Post-Spawn Star 3 oAction == 3 Position-Lock Certificate             *)
(*    over obj_behaviors.f_bhv_star_spawn_loop.                            *)
(* ----------------------------------------------------------------------- *)

Fixpoint lookup_switch_case (k : Z) (ls : labeled_statements) : option statement :=
  match ls with
  | LSnil => None
  | LScons (Some z) s rest => if Z.eqb z k then Some s else lookup_switch_case k rest
  | LScons None _ rest => lookup_switch_case k rest
  end.

Fixpoint find_first_switch_case (k : Z) (s : statement) : option statement :=
  match s with
  | Sswitch _ ls => lookup_switch_case k ls
  | Ssequence s1 s2 =>
      match find_first_switch_case k s1 with
      | Some r => Some r
      | None => find_first_switch_case k s2
      end
  | _ => None
  end.

Definition stmt_writes_any_pos (s : statement) : bool :=
  stmt_writes_raw_idx ID_ASF32 6 s ||
  stmt_writes_raw_idx ID_ASF32 7 s ||
  stmt_writes_raw_idx ID_ASF32 8 s.

Theorem star_spawn_case3_never_writes_pos :
  match find_first_switch_case 3 (fn_body obj_behaviors.f_bhv_star_spawn_loop) with
  | Some s3 => stmt_writes_any_pos s3 = false
  | None => False
  end.
Proof.
  vm_compute; reflexivity.
Qed.

(* ----------------------------------------------------------------------- *)
(* 5. VERSION_JP Platform Isolation Pins                                   *)
(*    (platform_displacement.v & object_list_processor.v).                 *)
(* ----------------------------------------------------------------------- *)

Definition has_global_def (target : ident)
    (gdefs : list (ident * globdef fundef type)) : bool :=
  existsb (fun '(id, _) => Pos.eqb id target) gdefs.

(* (5a) Machine-checked proof of the VERSION_JP diff: clear_mario_platform
        is absent from platform_displacement.v and not called by
        object_list_processor.f_spawn_objects_from_info (hence JRBMemIsolation's
        explicit entry-time gMarioPlatform_null obligation is load-bearing). *)
Definition ID_CLEAR_PLAT : ident := $"clear_mario_platform".

Theorem jp_omits_clear_mario_platform :
  has_global_def ID_CLEAR_PLAT platform_displacement.global_definitions = false /\
  stmt_calls_ident ID_CLEAR_PLAT
    (fn_body object_list_processor.f_spawn_objects_from_info) = false.
Proof.
  split; vm_compute; reflexivity.
Qed.

(* (5b) apply_platform_displacement NEVER writes through its `platform`
        parameter to any Object field (it only reads platform->oVel/oPos/oAngle,
        and writes only via set_mario_pos or gCurrentObject->oPos). *)
Fixpoint expr_mentions_ident (id : ident) (e : expr) : bool :=
  match e with
  | Evar x _ | Etempvar x _ => Pos.eqb x id
  | Ederef a _ | Eaddrof a _ | Eunop _ a _ | Ecast a _ | Efield a _ _ =>
      expr_mentions_ident id a
  | Ebinop _ a b _ => expr_mentions_ident id a || expr_mentions_ident id b
  | _ => false
  end.

Fixpoint stmt_assigns_through_ident (id : ident) (s : statement) : bool :=
  match s with
  | Sassign l _ => expr_mentions_ident id l
  | Ssequence s1 s2 =>
      stmt_assigns_through_ident id s1 || stmt_assigns_through_ident id s2
  | Sifthenelse _ s1 s2 =>
      stmt_assigns_through_ident id s1 || stmt_assigns_through_ident id s2
  | Sloop s1 s2 =>
      stmt_assigns_through_ident id s1 || stmt_assigns_through_ident id s2
  | Sswitch _ ls => lstmt_assigns_through_ident id ls
  | Slabel _ s1 => stmt_assigns_through_ident id s1
  | _ => false
  end
with lstmt_assigns_through_ident (id : ident) (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest =>
      stmt_assigns_through_ident id s || lstmt_assigns_through_ident id rest
  end.

Theorem apply_platform_displacement_never_mutates_platform :
  stmt_assigns_through_ident platform_displacement._platform
    (fn_body platform_displacement.f_apply_platform_displacement) = false.
Proof.
  vm_compute; reflexivity.
Qed.

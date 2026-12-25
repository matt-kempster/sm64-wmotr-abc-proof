(* ===================================================================== *)
(* CtrFoot (GOAL 2, toward ObjStep.ter_ctr_row; 2026-12-25; Unwired): the   *)
(* check "no store goes to gSurfacesAllocated", run by vm over the          *)
(* generated bodies that a terrain update's natives reach.                  *)
(*   ctr_tab_ok   the box's action functions 0, 1, 3, 4, 5, the lid's init  *)
(*                and loop, the formation's init and loop, and every callee *)
(*                (spawns, the eviction, sound): each store's block is a    *)
(*                local, a named global other than the counter, or reached  *)
(*                through a pointer of a load-closed set S.                 *)
(*   a_*          the leaves (find_floor, the sequence players, the matrix)  *)
(* NOT in the table: exclamation_box_act_2 (it calls the loader),           *)
(* bhv_exclamation_box_loop and cur_obj_call_action_function (the call      *)
(* through sExclamationBoxActions).  The three vec3 leaves are listed in    *)
(* lfs and are not walked: their destination is spilled to a local.         *)
(* Soundness: CtrWalk.v has the store lemma and the leaves' walk (a_body);  *)
(* the soundness of foot_ok itself is NOT PROVED yet.                       *)
(* WHAT S NEEDS: the gs3 globals in S, S load-closed (MWF's R7 for SafeB,   *)
(* TABS for tabs3), and the counter's block NOT in S.  Nothing in the       *)
(* invariant gives the last one today: gSurfacesAllocated is not in         *)
(* SpawnInit.non_safeb_syms.                                                *)
(* ===================================================================== *)
From Coq Require Import ZArith List Lia Bool String.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require behavior_actions surface_load surface_collision math_util audio_external.
From SM64.Proofs Require Import SymbolicLinking ActionValueFrame Taint RealFrameLinked AGates CensusV2 SpawnInit
  LinkedTwelve LocalVarsSurface SurfaceBodies SpawnBodies.
From SM64.Proofs Require MtxfBody Generic.PermWalk RetSurface FpuFloor.
From SM64.Proofs.WMotRRequiresA Require BhvStep ObjFrame ObjTable SpawnNv.
From SM64.Proofs.WMotRRequiresA Require Import NvTab.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfXf Unwired.SurfVerts.
Import ListNotations.
Import ClightNotations.
Local Open Scope Z_scope.
Local Open Scope clight_scope.

Module BA := behavior_actions.
Definition SA : ident := surface_load._gSurfacesAllocated.

(* the tables the box and the formation read, beside NvTab's globals *)
Definition tabs3 : list ident := [BA._sExclamationBoxContents; BA._sExclamationBoxHitbox].
Definition gs3 : list ident := gsv ++ tabs3.

Local Open Scope string_scope.
Definition leaf_tab : list nent := [($"vec3f_copy", 13%nat, false, false); ($"vec3f_set", 13%nat, false, false); ($"vec3s_copy", 13%nat, false, false);
  ($"seq_player_fade_to_normal_volume", 39%nat, true, true); ($"seq_player_fade_to_target_volume", 39%nat, true, true);
  ($"mtxf_rotate_zxy_and_translate", 13%nat, true, true)].
Definition ctr_tab : list nent := [
  ($"bhv_coin_formation_init", 9%nat, true, true);
  ($"exclamation_box_act_5", 9%nat, true, true);
  ($"mtxf_identity", 13%nat, true, false);
  ($"segmented_to_virtual", 14%nat, true, false);
  ($"segmented_to_virtual", 14%nat, false, true);
  ($"set_object_respawn_info_bits", 16%nat, true, false);
  ($"geo_add_child", 18%nat, true, false);
  ($"geo_remove_child", 18%nat, true, false);
  ($"geo_obj_init", 18%nat, true, false);
  ($"save_file_get_flags", 19%nat, false, true);
  ($"save_file_is_cannon_unlocked", 19%nat, true, true);
  ($"obj_set_parent_relative_pos", 21%nat, true, false);
  ($"obj_copy_pos", 21%nat, true, false);
  ($"obj_copy_angle", 21%nat, true, false);
  ($"obj_scale_xyz", 21%nat, true, false);
  ($"obj_scale", 21%nat, true, false);
  ($"cur_obj_scale", 21%nat, true, true);
  ($"cur_obj_unhide", 21%nat, true, true);
  ($"cur_obj_hide", 21%nat, true, true);
  ($"find_unimportant_object", 21%nat, true, true);
  ($"cur_obj_set_model", 21%nat, true, false);
  ($"obj_mark_for_deletion", 21%nat, true, false);
  ($"cur_obj_become_intangible", 21%nat, true, true);
  ($"cur_obj_become_tangible", 21%nat, true, true);
  ($"cur_obj_compute_vel_xz", 21%nat, true, true);
  ($"cur_obj_within_12k_bounds", 21%nat, true, true);
  ($"obj_translate_local", 21%nat, true, false);
  ($"cur_obj_is_mario_ground_pounding_platform", 21%nat, true, true);
  ($"deallocate_object", 30%nat, true, false);
  ($"snap_object_to_floor", 30%nat, true, false);
  ($"play_sound", 39%nat, true, false);
  ($"random_u16", 42%nat, true, true);
  ($"exclamation_box_act_0", 9%nat, true, true);
  ($"obj_copy_pos_and_angle", 21%nat, true, false);
  ($"cur_obj_move_using_vel_and_gravity", 21%nat, true, true);
  ($"obj_build_transform_from_pos_and_angle", 21%nat, true, false);
  ($"obj_set_hitbox", 21%nat, true, false);
  ($"cur_obj_was_attacked_or_ground_pounded", 21%nat, true, true);
  ($"try_allocate_object", 30%nat, true, false);
  ($"begin_background_music_fade", 39%nat, true, true);
  ($"random_float", 42%nat, true, true);
  ($"cur_obj_play_sound_2", 46%nat, true, false);
  ($"obj_build_relative_transform", 21%nat, true, false);
  ($"cur_obj_move_using_fvel_and_gravity", 21%nat, true, true);
  ($"random_f32_around_zero", 21%nat, true, true);
  ($"update_background_music_after_sound", 39%nat, true, true);
  ($"exclamation_box_act_3", 9%nat, true, true);
  ($"stop_sounds_from_source", 39%nat, true, true);
  ($"unload_object", 30%nat, true, false);
  ($"allocate_object", 30%nat, true, false);
  ($"create_object", 30%nat, true, false);
  ($"spawn_object_at_origin", 21%nat, true, false);
  ($"spawn_object", 21%nat, true, false);
  ($"spawn_object_relative", 21%nat, true, false);
  ($"spawn_triangle_break_particles", 9%nat, true, false);
  ($"exclamation_box_act_1", 9%nat, true, true);
  ($"exclamation_box_spawn_contents", 9%nat, true, false);
  ($"cur_obj_spawn_particles", 21%nat, true, true);
  ($"bhv_cannon_closed_init", 43%nat, true, true);
  ($"create_sound_spawner", 46%nat, true, false);
  ($"spawn_mist_particles_variable", 9%nat, true, true);
  ($"cannon_door_act_opening", 43%nat, true, true);
  ($"bhv_cannon_closed_loop", 43%nat, true, true);
  ($"exclamation_box_act_4", 9%nat, true, true);
  ($"spawn_coin_in_formation", 9%nat, true, true);
  ($"bhv_coin_formation_loop", 9%nat, true, true)
].
Local Close Scope string_scope.
Local Close Scope clight_scope.

(* ---------------------------------------------------------------------- *)
(* 1. The checker.                                                          *)
(* ---------------------------------------------------------------------- *)
(* pointer + int: the pointer's block *)
Definition pi_ty (t1 t2 : type) : bool :=
  match t1, t2 with (Tpointer _ _ | Tarray _ _ _), Tint _ _ _ => true | _, _ => false end.
Section TG.
  Variable s : expr -> bool.   (* values known not to name the counter *)
  (* tg l: the block of the lvalue l; ta a: the block a pointer value of a
     names; neither is gSurfacesAllocated's *)
  Fixpoint tg (a : expr) : bool :=
    match a with
    | Evar x _ => negb (Pos.eqb x SA)
    | Efield a1 _ _ => tg a1
    | Ederef a1 _ => ta a1
    | _ => false
    end
  with ta (a : expr) : bool :=
    s a ||
    match a with
    | Evar x (Tarray _ _ _) => negb (Pos.eqb x SA)
    | Efield a1 _ (Tarray _ _ _) => tg a1
    | Ederef a1 (Tarray _ _ _) => ta a1
    | Eaddrof l _ => tg l
    | Ecast a1 _ => ta a1
    | Ebinop Oadd a1 a2 _ => ta a1 && (ta a2 || pi_ty (typeof a1) (typeof a2))
    | _ => false
    end.
End TG.
Fixpoint args_ok (ny : expr -> bool) (tys : list type) (al : list expr) : bool :=
  match tys, al with
  | [], [] => true
  | t :: tys', a :: al' => (ny a || SpawnNv.np_ch t) && args_ok ny tys' al'
  | _, _ => false
  end.
Fixpoint a_args (s : expr -> bool) (fl : list bool) (al : list expr) : bool :=
  match fl, al with
  | [], _ => true
  | b :: fl', a :: al' => (negb b || ta s a) && a_args s fl' al'
  | _ :: _, [] => false
  end.
Definition fl_ffl : list bool := [false; false; false; false; true].
Definition fl_ff : list bool := [false; false; false; true].
(* the leaves: which arguments must not name the counter *)
Definition lfs : list (ident * list bool) :=
  [(math_util._vec3f_copy, [true]); (math_util._vec3f_set, [true]); (math_util._vec3s_copy, [true]);
   (audio_external._seq_player_fade_to_normal_volume, []); (audio_external._seq_player_fade_to_target_volume, []);
   (math_util._mtxf_rotate_zxy_and_translate, [true]); (SC._find_floor, fl_ff)].
Definition vtl : list vent := vt_of vt0 leaf_tab.
Section CHK.
  Variables gs lv dt : list ident.
  Variable vt : list vent.
  Definition c_store (l r : expr) : bool := y_store gs lv dt l r && tg (sy gs lv dt) l.
  Definition c_call (optid : option ident) (a : expr) (al : list expr) : bool :=
    match a with
    | Evar fid (Tfunction targs _ _) =>
        negb (mem_id fid lv) &&
        (existsb (fun en => let '(f, r, p) := en in Pos.eqb f fid && (p || args_ok (ny gs lv dt) targs al)
                    && (r || match optid with None => true | Some t => mem_id t dt end)) vt
         || (y_call gs lv dt vtl optid a al && existsb (fun en => Pos.eqb (fst en) fid && a_args (sy gs lv dt) (snd en) al) lfs))
    | _ => false
    end.
  (* NvTab.cdt, with the arguments' types *)
  Fixpoint kdt (s : statement) (acc : list ident) : list ident :=
    match s with
    | Sset id a => if ny gs lv dt a then acc else if mem_id id acc then acc else id :: acc
    | Scall (Some t) (Evar f (Tfunction targs _ _)) al =>
        if existsb (fun en => let '(f', r, p) := en in Pos.eqb f' f && r && (p || args_ok (ny gs lv dt) targs al)) vt
           || Pos.eqb f SC._find_floor || mem_id t acc then acc else t :: acc
    | Ssequence a b | Sifthenelse _ a b | Sloop a b => kdt b (kdt a acc)
    | Sswitch _ sl => kdtl sl acc
    | _ => acc
    end
  with kdtl (sl : labeled_statements) (acc : list ident) : list ident :=
    match sl with LSnil => acc | LScons _ s sl' => kdtl sl' (kdt s acc) end.
End CHK.
Fixpoint kirt (n : nat) (gs lv : list ident) (vt : list vent) (s : statement) (dt : list ident) : list ident :=
  match n with O => dt | S k => kirt k gs lv vt s (kdt gs lv dt vt s dt) end.
Definition foot_ok (gs : list ident) (vt : list vent) (r p : bool) (f : Clight.function) : bool :=
  let lv := map fst (fn_vars f) in
  let dt := kirt 6 gs lv vt (fn_body f) (if p then map fst (fn_params f) else []) in
  (negb p || forallb (fun x => mem_id (fst x) dt) (fn_params f))
  && sw_chk (y_set gs lv dt) (c_store gs lv dt) (c_call gs lv dt vt) (fun a => negb r || ny gs lv dt a) (fn_body f).
Fixpoint ftab_ok (gs : list ident) (vt : list vent) (T : list nent) : bool :=
  match T with
  | [] => true
  | (f, i, r, p) :: T' =>
      match ObjFrame.s_body f i with Some (_, fn) => foot_ok gs vt r p fn | None => false end
      && ftab_ok gs ((f, r, p) :: vt) T'
  end.

(* the leaves NvTab does not follow (find_floor's out-cell, the sequence
   players): tl are the temps that never name the counter *)
Definition a_s (tl : list ident) (a : expr) : bool :=
  match a with Etempvar t _ => mem_id t tl | _ => SpawnNv.np_rhs a end.
Definition aent : Type := (ident * list bool)%type.
Definition a_ok (at_ : list aent) (fl : list bool) (tl : list ident) (f : Clight.function) : bool :=
  let lv := map fst (fn_vars f) in
  forallb (fun x => negb (mem_id (fst (fst x)) tl) || snd x) (combine (fn_params f) (fl ++ repeat false (List.length (fn_params f))))
  && sw_chk (fun id a => negb (mem_id id tl) || ta (a_s tl) a)
       (fun l _ => MtxfBody.is_byval (typeof l) && tg (a_s tl) l)
       (fun optid a al => match optid with Some t => negb (mem_id t tl) | None => true end &&
          match a with Evar fid (Tfunction _ _ _) => negb (mem_id fid lv) &&
            existsb (fun en => Pos.eqb (fst en) fid && a_args (a_s tl) (snd en) al) at_ | _ => false end)
       (fun _ => true) (fn_body f).
Lemma a_ffl : a_ok [] fl_ffl [SC._pheight] SC.f_find_floor_from_list = true. Proof. vm_compute. reflexivity. Qed.
Lemma a_ff : a_ok [(SC._find_floor_from_list, fl_ffl)] fl_ff [SC._pfloor] SC.f_find_floor = true. Proof. vm_compute. reflexivity. Qed.
Lemma a_fn : a_ok [] [] [audio_external._seqPlayer] audio_external.f_seq_player_fade_to_normal_volume = true. Proof. vm_compute. reflexivity. Qed.
Lemma a_ft : a_ok [] [] [audio_external._seqPlayer] audio_external.f_seq_player_fade_to_target_volume = true. Proof. vm_compute. reflexivity. Qed.

Lemma a_mr : a_ok [] [true] [math_util._dest] math_util.f_mtxf_rotate_zxy_and_translate = true. Proof. vm_compute. reflexivity. Qed.
Lemma ctr_tab_ok : ftab_ok gs3 vt0 ctr_tab = true. Proof. vm_compute. reflexivity. Qed.
Lemma leaf_tab_ok : tab_ok gsv vt0 leaf_tab = true. Proof. vm_compute. reflexivity. Qed.

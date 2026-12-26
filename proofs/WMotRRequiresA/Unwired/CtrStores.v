(* ===================================================================== *)
(* CtrStores (GOAL 2, toward ObjStep.ter_ctr_row; Unwired): which spawning  *)
(* bodies ObjSelf's walk with fresh slots (s_fun3) accepts while the        *)
(* running slot's and every fresh slot's type halfword, graph links, ring   *)
(* links and collisionData are never the target of a store.                 *)
(*   link_tab      the box's action 1, the lid's init and loop, the         *)
(*                 particle, triangle and sound spawners, spawn_object       *)
(*   link_tab_ok   every entry passes, spawn_object_at_origin and sqrtf     *)
(*                 being the only leaves                                    *)
(* NOT in: exclamation_box_spawn_contents (so action 4), and                *)
(* spawn_object_relative (so the coin formation's loop: it stores at        *)
(* rawData[posIndex]).                                                      *)
(* Superseded by LinkWalk / LinkBox (2026-12-26), which prove it.          *)
(* This is the check only.  Its soundness needs ObjSelf's GEN walk with one *)
(* more carried fact: the links, which each spawn_object_at_origin call     *)
(* needs and gives back (ObjOrigin.origin_real).                            *)
(* ===================================================================== *)
From Coq Require Import ZArith List Bool String.
From compcert Require Import Coqlib Maps AST Integers Ctypes Cop Clightdefs Clight.
From SM64.Generated Require behavior_actions object_helpers object_list_processor area math_util.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjSelf ObjFrame ObjSpawn.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.CtrFoot.
Import ListNotations.
Module BO := behavior_actions.
Definition XL : list (Z * Z) := [(0, 2); (4, 20); (96, 104); (536, 540)]%Z.
Definition al3 : list ident := allow_n ++ [object_list_processor._gObjectListArray; object_list_processor._gFreeObjectList;
  area._gObjParentGraphNode; BO._sMistParticles].
Definition l_ok (tab : stab) (ks : list skind) (fid : ident) (ce : composite_env) (f : Clight.function) :=
  s_fun3 (Some al3) XL ce OSZ tab spawn_rft (mem_i fid spawn_rft) ks f.
Definition l_round (st : list s_cand) : list s_cand :=
  let tab := p_tab_of st in
  flat_map (fun c => let '(fid, i, _) := c in
    match s_body fid i with
    | Some (ce, f) =>
        let S := smart_kinds object_helpers._Object tab f in let T := typed_kinds object_helpers._Object f in
        match find (fun ks => l_ok tab ks fid ce f) [any_kinds f; to_fresh S; S; to_fresh T; T; cel_kinds S f; cel_kinds T f] with
        | Some ks => [(fid, i, ks)] | None => [] end
    | None => [] end) st.
Fixpoint l_rounds (n : nat) (st : list s_cand) := match n with O => st | S n' => l_rounds n' (l_round st) end.
Local Open Scope string_scope.
Import ClightNotations.
Local Open Scope clight_scope.
Definition out_ids : list ident := [$"exclamation_box_spawn_contents"; $"exclamation_box_act_4"; $"obj_translate_local";
  $"obj_build_transform_from_pos_and_angle"; $"obj_build_relative_transform"; $"spawn_object_relative"; $"spawn_coin_in_formation"; $"bhv_coin_formation_loop";
  (* below spawn_object_at_origin, the leaf *)
  $"set_object_respawn_info_bits"; $"geo_add_child"; $"geo_remove_child"; $"geo_obj_init"; $"deallocate_object"; $"snap_object_to_floor"; $"try_allocate_object";
  $"begin_background_music_fade"; $"update_background_music_after_sound"; $"stop_sounds_from_source"; $"unload_object"; $"allocate_object"; $"create_object"].
Local Close Scope clight_scope.
Local Close Scope string_scope.
Definition link_start : list s_cand :=
  flat_map (fun e => match s_body (fst e) (snd e) with Some (_, fn) => [(fst e, snd e, any_kinds fn)] | None => [] end)
    (map (fun e => let '(f, i, _, _) := e in (f, i)) (filter (fun e => let '(f, _, _, _) := e in negb (Pos.eqb f SPAWN) && negb (mem_i f out_ids)) ctr_tab)).
Definition link_tab : list s_cand := Eval vm_compute in l_rounds 6 link_start.
Definition ent_ok (tab : stab) (c : s_cand) : bool :=
  let '(fid, i, ks) := c in match s_body fid i with Some (ce, f) => l_ok tab ks fid ce f | None => false end.
Lemma link_tab_ok : forallb (ent_ok (p_tab_of link_tab)) link_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma link_tab_all : List.length link_tab = List.length link_start
  /\ forallb (fun f => existsb (fun c => Pos.eqb (fst (fst c)) f) link_tab)
       [BO._exclamation_box_act_1; ident_of_string "bhv_cannon_closed_init"; ident_of_string "bhv_cannon_closed_loop"; ident_of_string "cur_obj_spawn_particles"; ident_of_string "create_sound_spawner"]%string = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma counter_not_allowed : mem_i SA al3 = false.
Proof. vm_compute. reflexivity. Qed.

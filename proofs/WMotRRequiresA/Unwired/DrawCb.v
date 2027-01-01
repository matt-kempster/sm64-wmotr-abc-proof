(* ======================================================================= *)
(* DrawCb.v (unwired: the drawing calls are not in the frame yet,            *)
(* docs/drawing-plan.md step 7) -- DrawCbWalk's tables for the geo callbacks  *)
(* that WMotR's layouts name, called with GEO_CONTEXT_RENDER.                 *)
(*   bases: 0 the node, 1 a node after it, 2 the object being drawn,          *)
(*          3 the held-object node, 4 gMarioStates[0], 5 its marioBodyState   *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require mario_misc camera level_geo envfx_snow screen_transition obj_behaviors_2 object_helpers behavior_actions math_util memory geo_misc ingame_menu game_init level_update.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs.WMotRRequiresA Require WpKit.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk DrawCbWalk.
Import ListNotations.
Local Open Scope Z_scope.
Module MM := mario_misc.
Set Default Timeout 60.

Definition C_WP : list ident := [game_init._gGfxPools].
Definition C_PG : list ident := [game_init._gDisplayListHead; game_init._gGfxPoolEnd].
(* the globals the callbacks write, besides G_WG's gGfxPools *)
Definition C_WG : list ident := [game_init._gGfxPools; MM._gBodyStates; MM._sMarioAttackAnimCounter; camera._sFOVState; camera._sStatusFlags; camera._sFramesPaused].
Definition C_FO : list (ident * ident * Z) := [
  (MM._GraphNode, MM._type, 0); (MM._GraphNode, MM._flags, 2); (MM._GraphNode, MM._next, 8); (MM._GraphNode, MM._parent, 12);
  (MM._FnGraphNode, MM._node, 0);
  (MM._GraphNodeGenerated, MM._fnNode, 0); (MM._GraphNodeGenerated, MM._parameter, 24);
  (MM._GraphNodeSwitchCase, MM._fnNode, 0); (MM._GraphNodeSwitchCase, MM._numCases, 28); (MM._GraphNodeSwitchCase, MM._selectedCase, 30);
  (MM._GraphNodeHeldObject, MM._fnNode, 0); (MM._GraphNodeHeldObject, MM._playerIndex, 24); (MM._GraphNodeHeldObject, MM._objNode, 28);
  (MM._GraphNodeHeldObject, MM._translation, 32);
  (MM._GraphNodeRotation, MM._rotation, 24); (MM._GraphNodeScale, MM._scale, 24);
  (obj_behaviors_2._GraphNodeTranslationRotation, obj_behaviors_2._translation, 24);
  (MM._GraphNodeCamera, MM._pos, 28); (MM._GraphNodeCamera, MM._focus, 40); (MM._GraphNodeCamera, MM._rollScreen, 58);
  (camera._GraphNodePerspective, camera._fov, 28);
  (MM._Object, MM._rawData, 136);
  (MM._MarioState, MM._marioBodyState, 152); (MM._MarioBodyState, MM._heldObjLastPosition, 24)].
Definition fo_in (ce : composite_env) : list (ident * ident * Z) := filter (fun p => WpKit.fo1 ce (fst (fst p)) (snd (fst p)) (snd p)) C_FO.
Lemma C_FO_ok : forallb (fun p => existsb (fun ce => WpKit.fo1 (prog_comp_env ce) (fst (fst p)) (snd (fst p)) (snd p)) [MM.prog; camera.prog; obj_behaviors_2.prog; object_helpers.prog]) C_FO = true.
Proof. vm_compute. reflexivity. Qed.
Definition C_UO : list (ident * ident * Z) := [(object_helpers.__764, object_helpers._asS32, 0)].

(* what the temps hold, guessed; cb_chk checks it *)
Section GUESS.
  Variable LK : list (lsrc * memory_chunk * ccl).
  Variable GB : list (ident * nat).
  Variable R : list (ident * ccl).   (* results *)
  Variable f : Clight.function.
  Let lv := lvsF f.
  Fixpoint setsc (s : statement) : list (ident * (expr + ident)) :=
    match s with
    | Sset t a => [(t, inl a)]
    | Scall (Some t) (Evar g _) _ => [(t, inr g)]
    | Ssequence a b | Sloop a b | Sifthenelse _ a b => setsc a ++ setsc b
    | Sswitch _ ls => lsetsc ls
    | _ => []
    end
  with lsetsc (ls : labeled_statements) := match ls with LSnil => [] | LScons _ s r => setsc s ++ lsetsc r end.
  Let ss := setsc (fn_body f).
  Definition cls_of (nd : list (ident * ccl)) (x : expr + ident) : option ccl :=
    match x with
    | inr g => match getc g R with Some (CI z) => Some (CI z) | _ => None end
    | inl a => match cst nd a with Some z => Some (CI z) | None =>
        match pe C_FO C_UO GB lv nd a with Some (j, d) => Some (CP j d) | None =>
          match find (fun p => link C_FO C_UO LK GB lv nd (snd p) a) LK with Some (_, c) => Some c | None => None end end end
    end.
  Definition up (nd : list (ident * ccl)) : list (ident * ccl) :=
    fold_left (fun nd p => match getc (fst p) nd with Some _ => nd | None => match cls_of nd (snd p) with Some c => (fst p, c) :: nd | None => nd end end) ss nd.
  Definition okc (nd : list (ident * ccl)) (p : ident * (expr + ident)) : bool :=
    match getc (fst p) nd with None => true | Some c =>
      match snd p with inr g => match getc g R with Some c' => ccl_eqb c c' | None => false end | inl a => clc C_WG C_FO C_UO LK GB lv [] nd c a end end.
  Definition down (nd : list (ident * ccl)) : list (ident * ccl) :=
    let bad := map fst (filter (fun p => negb (okc nd p)) ss) in filter (fun p => negb (mem_id (fst p) bad)) nd.
  Definition guess (par : list (ident * ccl)) : list (ident * ccl) :=
    let u := Nat.iter 6 up par in
    filter (fun p => negb (mem_id (fst p) (map fst (fn_params f)))) (Nat.iter 6 down u).
End GUESS.
Definition is_ptr (p : ident * ccl) : bool := match snd p with CP _ _ | CI _ => true | _ => false end.
Definition rw LK GB R (f : Clight.function) (cl : list ccl) (rs : ccl) : crow :=
  {| c_f := f; c_cl := cl; c_rs := rs; c_nd := guess LK GB R f (filter is_ptr (combine (map fst (fn_params f)) cl)) |}.

(* vec3s_copy and its kin: three cells of dest *)
Record vrow := { v_f : Clight.function; v_S : list ident; v_ty : type; v_s1 : Z; v_n : nat }.
Definition VT : list (ident * vrow) := [
  (math_util._vec3s_copy, {| v_f := math_util.f_vec3s_copy; v_S := [math_util._t'1; math_util._t'3; math_util._t'5]; v_ty := tshort; v_s1 := 2; v_n := 1 |});
  (math_util._vec3s_set, {| v_f := math_util.f_vec3s_set; v_S := [math_util._t'1; math_util._t'2; math_util._t'3]; v_ty := tshort; v_s1 := 2; v_n := 3 |});
  (math_util._vec3f_copy, {| v_f := math_util.f_vec3f_copy; v_S := [math_util._t'1; math_util._t'3; math_util._t'5]; v_ty := tfloat; v_s1 := 4; v_n := 1 |})].
Definition vsp (c : ccl) : list (ident * (list ccl * ccl)) := map (fun p => (fst p, (c :: repeat KAny (v_n (snd p)), KAny))) VT.
Definition c3 (j : nat) (d s : Z) : list (nat * Z * Z) := [(j, d, s); (j, d + s, s); (j, d + 2 * s, s)].

(* one callback: its table (first its own row), the loads, the arrays, the cells, the contracts *)
Record cb := { b_id : ident; b_T : list (ident * crow); b_LK : list (lsrc * memory_chunk * ccl); b_GB : list (ident * nat); b_W : list (nat * Z * Z); b_SP : list (ident * (list ccl * ccl)) }.
Definition PAR : list ccl := [CI Int.one; CP 0 0; KAny].
Definition NX : list (lsrc * memory_chunk * ccl) := [(LF 0 8, Mint32, CP 1 0)].
Definition adl : ident * crow := (memory._alloc_display_list, rw [] [] [] memory.f_alloc_display_list [KAny] KGood).
Definition mk (id : ident) (f : Clight.function) LK W SP (T : list (ident * crow)) : cb :=
  {| b_id := id; b_T := (id, rw LK [] [] f PAR KAny) :: T; b_LK := LK; b_GB := []; b_W := W; b_SP := SP |}.
Definition cb_ok (c : cb) : bool := cb_chk C_WG C_PG C_FO C_UO (b_LK c) (b_GB c) (b_W c) (b_SP c) (b_T c).
Definition cb_er (c : cb) : list ident := cb_bad C_WG C_PG C_FO C_UO (b_LK c) (b_GB c) (b_W c) (b_SP c) (b_T c).

Definition FOVA : crow := rw [] [] [] camera.f_camera_approach_f32_symmetric_bool [KGood; KAny; KAny] KAny.
Definition fv (f : Clight.function) : crow := rw [] [] [] f [KAny] KAny.
Definition CBS : list cb := [
  mk MM._geo_mirror_mario_set_alpha MM.f_geo_mirror_mario_set_alpha [] [(0%nat, 2, 2)] []
     [adl; (MM._make_gfx_mario_alpha, rw [] [] [] MM.f_make_gfx_mario_alpha [CP 0 0; KAny] KGood)];
  mk MM._geo_switch_mario_stand_run MM.f_geo_switch_mario_stand_run [] [(0%nat, 30, 2)] [] [];
  mk MM._geo_switch_mario_eyes MM.f_geo_switch_mario_eyes [] [(0%nat, 30, 2)] [] [];
  mk MM._geo_switch_mario_hand MM.f_geo_switch_mario_hand [] [(0%nat, 30, 2)] [] [];
  mk MM._geo_switch_mario_cap_effect MM.f_geo_switch_mario_cap_effect [] [(0%nat, 30, 2)] [] [];
  mk MM._geo_switch_mario_cap_on_off MM.f_geo_switch_mario_cap_on_off (NX ++ [(LF 1 8, Mint32, CP 1 0)]) [(0%nat, 30, 2); (1%nat, 2, 2)] [] [];
  mk MM._geo_mario_tilt_torso MM.f_geo_mario_tilt_torso NX (c3 1 24 2) (vsp KGood) [];
  mk MM._geo_mario_head_rotation MM.f_geo_mario_head_rotation NX (c3 1 24 2) (vsp KGood ++ vsp (CP 1 24)) [];
  mk MM._geo_mario_hand_foot_scaler MM.f_geo_mario_hand_foot_scaler NX [(1%nat, 24, 4)] [] [];
  mk MM._geo_mario_rotate_wing_cap_wings MM.f_geo_mario_rotate_wing_cap_wings NX [(1%nat, 24, 2)] [] [];
  mk MM._geo_mirror_mario_backface_culling MM.f_geo_mirror_mario_backface_culling [] [(0%nat, 2, 2)] [] [adl];
  mk obj_behaviors_2._geo_snufit_move_mask obj_behaviors_2.f_geo_snufit_move_mask NX (c3 1 24 2) [] [];
  mk obj_behaviors_2._geo_snufit_scale_body obj_behaviors_2.f_geo_snufit_scale_body NX [(1%nat, 24, 4)] [] [];
  mk object_helpers._geo_switch_anim_state object_helpers.f_geo_switch_anim_state
     [(LG object_helpers._gCurGraphNodeObject, Mint32, CP 2 0); (LG object_helpers._gCurGraphNodeHeldObject, Mint32, CP 3 0); (LF 3 28, Mint32, CP 2 0)]
     [(0%nat, 30, 2); (2%nat, 240, 4)] [] [];
  mk screen_transition._geo_cannon_circle_base screen_transition.f_geo_cannon_circle_base [] [(0%nat, 2, 2)] []
     [adl; (screen_transition._render_cannon_circle_base, rw [] [] [] screen_transition.f_render_cannon_circle_base [] KAny);
      (geo_misc._make_vertex, rw [] [] [] geo_misc.f_make_vertex (KGood :: repeat KAny 10) KAny)];
  mk camera._geo_camera_fov camera.f_geo_camera_fov [] [(0%nat, 28, 4)] []
     [(camera._shake_camera_fov, rw [] [] [] camera.f_shake_camera_fov [CP 0 0] KAny); (camera._camera_approach_f32_symmetric_bool, FOVA);
      (math_util._approach_f32, rw [] [] [] math_util.f_approach_f32 (repeat KAny 4) KAny);
      (camera._approach_fov_20, fv camera.f_approach_fov_20); (camera._approach_fov_30, fv camera.f_approach_fov_30); (camera._approach_fov_45, fv camera.f_approach_fov_45);
      (camera._approach_fov_60, fv camera.f_approach_fov_60); (camera._approach_fov_80, fv camera.f_approach_fov_80); (camera._fov_default, fv camera.f_fov_default);
      (camera._set_fov_29, fv camera.f_set_fov_29); (camera._set_fov_30, fv camera.f_set_fov_30); (camera._set_fov_45, fv camera.f_set_fov_45);
      (camera._set_fov_bbh, fv camera.f_set_fov_bbh); (camera._zoom_fov_30, fv camera.f_zoom_fov_30)]].
Eval vm_compute in (map (fun c => (b_id c, cb_ok c, cb_er c)) CBS).
Eval vm_compute in (map (fun c => map (fun p => fst p) (b_T c)) CBS).

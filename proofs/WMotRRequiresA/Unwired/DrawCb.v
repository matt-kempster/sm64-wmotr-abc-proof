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
From SM64.Generated Require mario_misc skybox save_file camera level_geo envfx_snow screen_transition obj_behaviors_2 object_helpers behavior_actions math_util memory geo_misc ingame_menu game_init level_update libultra_guNormalize.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs.WMotRRequiresA Require WpKit.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk DrawGraph DrawCbWalk.
Import ListNotations.
Local Open Scope Z_scope.
Module MM := mario_misc.
Set Default Timeout 60.

Definition C_WP : list ident := [game_init._gGfxPools].
Definition C_PG : list ident := [game_init._gDisplayListHead; game_init._gGfxPoolEnd].
(* the globals the callbacks write, besides G_WG's gGfxPools *)
Definition C_WG : list ident := [game_init._gGfxPools; skybox._sSkyBoxInfo; MM._gBodyStates; MM._sMarioAttackAnimCounter; camera._sFOVState; camera._sStatusFlags; camera._sFramesPaused].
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
  (MM._Object, MM._rawData, 136); (behavior_actions._Object, behavior_actions._prevObj, 108);
  (MM._MarioState, MM._marioBodyState, 152); (MM._MarioState, MM._heldObj, 124); (MM._MarioBodyState, MM._heldObjLastPosition, 24)].
Definition fo_in (ce : composite_env) : list (ident * ident * Z) := filter (fun p => WpKit.fo1 ce (fst (fst p)) (snd (fst p)) (snd p)) C_FO.
Definition C_CE : list Clight.program := [MM.prog; camera.prog; obj_behaviors_2.prog; object_helpers.prog].
Lemma C_FO_ok : forallb (fun p => existsb (fun ce => WpKit.fo1 (prog_comp_env ce) (fst (fst p)) (snd (fst p)) (snd p)) C_CE) C_FO = true.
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
Definition vsp (s : Z) (c : ccl) : list (ident * (list ccl * ccl)) := map (fun p => (fst p, (c :: repeat KAny (v_n (snd p)), KAny))) (filter (fun p => v_s1 (snd p) =? s) VT).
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
Definition HLK : list (lsrc * memory_chunk * ccl) := [(LF 0 24, Mint32, CI Int.zero); (LF 4 152, Mint32, CP 5 0); (LF 4 124, Mint32, CV)].
Definition HGB : list (ident * nat) := [(MM._gMarioStates, 4%nat)].
(* the same one, while the held object is drawn: it stores heldObjLastPosition *)
Definition HGH : cb := {| b_id := MM._geo_switch_mario_hand_grab_pos; b_LK := HLK; b_GB := HGB; b_W := c3 5 24 4; b_SP := [];
  b_T := [(MM._geo_switch_mario_hand_grab_pos, rw HLK HGB [] MM.f_geo_switch_mario_hand_grab_pos [CI (Int.repr 5); CP 0 0; KAny] KAny);
    (math_util._get_pos_from_transform_mtx, rw [] [] [] math_util.f_get_pos_from_transform_mtx [CP 5 24; KAny; KAny] KAny)] |}.
(* the drawn object is Mario's and its prevObj is NULL: then no object is moved.  Only bhv_flame_mario_loop sets Mario's.
   Any other object: mv_skip, below *)
Definition PLK : list (lsrc * memory_chunk * ccl) := [(LG behavior_actions._gCurGraphNodeObject, Mint32, CP 2 0); (LF 2 108, Mint32, CI Int.zero)].
Definition CBS : list cb := [
  mk MM._geo_mirror_mario_set_alpha MM.f_geo_mirror_mario_set_alpha [] [(0%nat, 2, 2)] []
     [adl; (MM._make_gfx_mario_alpha, rw [] [] [] MM.f_make_gfx_mario_alpha [CP 0 0; KAny] KGood)];
  mk MM._geo_switch_mario_stand_run MM.f_geo_switch_mario_stand_run [] [(0%nat, 30, 2)] [] [];
  mk MM._geo_switch_mario_eyes MM.f_geo_switch_mario_eyes [] [(0%nat, 30, 2)] [] [];
  mk MM._geo_switch_mario_hand MM.f_geo_switch_mario_hand [] [(0%nat, 30, 2)] [] [];
  mk MM._geo_switch_mario_cap_effect MM.f_geo_switch_mario_cap_effect [] [(0%nat, 30, 2)] [] [];
  mk MM._geo_switch_mario_cap_on_off MM.f_geo_switch_mario_cap_on_off (NX ++ [(LF 1 8, Mint32, CP 1 0)]) [(0%nat, 30, 2); (1%nat, 2, 2)] [] [];
  mk MM._geo_mario_tilt_torso MM.f_geo_mario_tilt_torso NX (c3 1 24 2) (vsp 2 KGood) [];
  mk MM._geo_mario_head_rotation MM.f_geo_mario_head_rotation NX (c3 1 24 2) (vsp 2 KGood ++ vsp 2 (CP 1 24)) [];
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
      (camera._set_fov_bbh, fv camera.f_set_fov_bbh); (camera._zoom_fov_30, fv camera.f_zoom_fov_30)];
  mk camera._geo_camera_main camera.f_geo_camera_main [] ((0%nat, 58, 2) :: c3 0 28 4 ++ c3 0 40 4) (vsp 4 (CP 0 28) ++ vsp 4 (CP 0 40) ++ [(libultra_guNormalize._sqrtf, ([KAny], KAny))])
     [(camera._update_graph_node_camera, rw [] [] [] camera.f_update_graph_node_camera [CP 0 0] KAny);
      (camera._zoom_out_if_paused_and_outside, rw [] [] [] camera.f_zoom_out_if_paused_and_outside [CP 0 0] KAny);
      (math_util._vec3f_get_dist_and_angle, rw [] [] [] math_util.f_vec3f_get_dist_and_angle [KAny; KAny; KGood; KGood; KGood] KAny);
      (math_util._vec3f_set_dist_and_angle, rw [] [] [] math_util.f_vec3f_set_dist_and_angle [KAny; CP 0 28; KAny; KAny; KAny] KAny);
      (camera._find_in_bounds_yaw_wdw_bob_thi, rw [] [] [] camera.f_find_in_bounds_yaw_wdw_bob_thi [CP 0 28; CP 0 40; KAny] KAny);
      (camera._clamp_positions_and_find_yaw, rw [] [] [] camera.f_clamp_positions_and_find_yaw [CP 0 28; CP 0 40; KAny; KAny; KAny; KAny] KAny);
      (camera._calculate_yaw, rw [] [] [] camera.f_calculate_yaw [KAny; KAny] KAny);
      (math_util._atan2s, rw [] [] [] math_util.f_atan2s [KAny; KAny] KAny); (math_util._atan2_lookup, rw [] [] [] math_util.f_atan2_lookup [KAny; KAny] KAny)];
  {| b_id := MM._geo_switch_mario_hand_grab_pos; b_LK := HLK; b_GB := HGB; b_W := (0%nat, 28, 4) :: c3 0 32 2; b_SP := vsp 2 (CP 0 32);
     b_T := [(MM._geo_switch_mario_hand_grab_pos, rw HLK HGB [] MM.f_geo_switch_mario_hand_grab_pos PAR KAny)] |};
  mk behavior_actions._geo_move_mario_part_from_parent behavior_actions.f_geo_move_mario_part_from_parent
     PLK [] [] []].
Definition ALL : list cb := HGH :: CBS.
Lemma ALL_ok : forallb cb_ok ALL = true.
Proof. vm_compute. reflexivity. Qed.

Lemma vec_row : forall id v, In (id, v) VT -> forall ge m v0 vs t m' r, eval_funcall function_entry2 ge m (Internal (v_f v)) (v0 :: vs) t m' r ->
  Mem.unchanged_on (fun b i => Mem.valid_block m b /\ ~ VC (v_s1 v) v0 b i) m m'.
Proof.
  intros id v I ge m v0 vs t m' r E. destruct I as [ X | [ X | [ X | [] ] ] ]; injection X as <- <-; cbn [v_f v_s1] in *.
  - eapply (vec_frame ge) with (d := math_util._dest) (S := [math_util._t'1; math_util._t'3; math_util._t'5]) (ty := tshort) (s1 := 2) (ch := Mint16signed); [ .. | exact E ]; try reflexivity. split; [ reflexivity | split; [ reflexivity | left; reflexivity ] ].
  - eapply (vec_frame ge) with (d := math_util._dest) (S := [math_util._t'1; math_util._t'2; math_util._t'3]) (ty := tshort) (s1 := 2) (ch := Mint16signed); [ .. | exact E ]; try reflexivity. split; [ reflexivity | split; [ reflexivity | left; reflexivity ] ].
  - eapply (vec_frame ge) with (d := math_util._dest) (S := [math_util._t'1; math_util._t'3; math_util._t'5]) (ty := tfloat) (s1 := 4) (ch := Mfloat32); [ .. | exact E ]; try reflexivity. split; [ reflexivity | split; [ reflexivity | right; reflexivity ] ].
Qed.

Definition in_W (W : list (nat * Z * Z)) (c : nat * Z * Z) : bool := existsb (fun p => Nat.eqb (fst (fst p)) (fst (fst c)) && (snd (fst p) =? snd (fst c)) && (snd p =? snd c)) W.
Lemma in_W_ok : forall W c, in_W W c = true -> In c W.
Proof.
  intros W ((j, d), n) H. apply existsb_exists in H as (((j', d'), n') & I & H). cbn in H. apply andb_prop in H as (H & H3). apply andb_prop in H as (H1 & H2).
  apply Nat.eqb_eq in H1. apply Z.eqb_eq in H2, H3. subst. exact I.
Qed.
Definition sp_ok (LK : list (lsrc * memory_chunk * ccl)) (W : list (nat * Z * Z)) (p : ident * (list ccl * ccl)) : bool :=
  Pos.eqb (fst p) libultra_guNormalize._sqrtf && ccl_eqb (snd (snd p)) KAny
  || existsb (fun q => Pos.eqb (fst p) (fst q) && ccl_eqb (snd (snd p)) KAny && match fst (snd p) with
       | KGood :: _ => true | CP j d :: _ => forallb (fun c => in_W W c && negb (vcb LK (fst (fst c)) (snd (fst c)) (snd c))) (c3 j d (v_s1 (snd q))) | _ => false end) VT.
Lemma SP_ok : forallb (fun c => forallb (sp_ok (b_LK c) (b_W c)) (b_SP c)) ALL = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ALL_row : forallb (fun c => match b_T c with (id, r) :: _ => Pos.eqb id (b_id c) && match c_cl r, c_rs r with [CI _; CP 0 0; KAny], KAny => true | _, _ => false end | [] => false end) ALL = true.
Proof. vm_compute. reflexivity. Qed.
(* every base pointer comes from the node, an array or a load of its own class with offset 0 *)
Lemma ALL_lk : forallb (fun c => forallb (fun l => match snd l with CP _ 0 => match snd (fst l) with Mint32 => true | _ => false end | CI _ => true | CV => match fst l with (LF _ _, Mint32) => true | _ => false end | _ => false end) (b_LK c)) ALL = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ALL_nc : forallb (fun c => forallb (fun p => negb (snd p =? 0)) (b_W c)) ALL = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ALL_nc' : forall c j d, In c ALL -> ~ In (j, d, 0) (b_W c).
Proof. intros c j d I X. pose proof ALL_nc as A. rewrite forallb_forall in A. specialize (A _ I). cbv beta in A. rewrite forallb_forall in A. discriminate (A _ X). Qed.

Lemma tmp_deref : forall ge e le m t ty ty1 f ty2 w, eval_expr ge e le m (Efield (Ederef (Etempvar t ty) ty1) f ty2) w -> exists b o, le ! t = Some (Vptr b o).
Proof.
  intros ge e le m t ty ty1 f ty2 w H. inv H. match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X end;
    match goal with X : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv X end; match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X end;
    match goal with X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv X; [ eauto | ] end; match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X end.
Qed.
Lemma ptr_eq_true : forall ce b o v t1 a1 t2 a2 m w, sem_binary_operation ce Oeq (Vptr b o) (Tpointer t1 a1) v (Tpointer t2 a2) m = Some w -> bool_val w tint m = Some true -> v = Vptr b o.
Proof.
  intros ce b o v t1 a1 t2 a2 m w H B. cbn in H. unfold sem_cmp, cmp_ptr in H. cbn in H. change Archi.ptr64 with false in H. cbn in H.
  destruct v as [ | i | | | | b' o' ]; cbn in H; try discriminate H.
  - destruct (Int.eq i Int.zero && _); cbn in H; [ injection H as <-; discriminate B | discriminate H ].
  - destruct (eq_block b b') as [ <- | N ].
    + destruct (_ && _); cbn in H; [ | discriminate H ]. injection H as <-. destruct (Ptrofs.eq o o') eqn:E; [ | discriminate B ]. apply Ptrofs.same_if_eq in E. congruence.
    + destruct (_ && _); cbn in H; [ injection H as <-; discriminate B | discriminate H ].
Qed.
(* an object that is not Mario's: geo_move_mario_part_from_parent stores nothing *)
Lemma mv_skip : forall lp m vs t m' v, (forall g b, Genv.find_symbol (lp_ge lp) g = Some b -> Mem.valid_block m b) ->
  (forall b1 b2 b o, Genv.find_symbol (lp_ge lp) behavior_actions._gCurGraphNodeObject = Some b1 -> Genv.find_symbol (lp_ge lp) behavior_actions._gMarioObject = Some b2 ->
    Mem.load Mint32 m b1 0 = Some (Vptr b o) -> Mem.load Mint32 m b2 0 = Some (Vptr b o) -> False) ->
  eval_funcall function_entry2 (lp_ge lp) m (Internal behavior_actions.f_geo_move_mario_part_from_parent) vs t m' v -> Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m'.
Proof.
  intros lp m vs t m' v Hg Hn E. inv E.
  match goal with X : function_entry2 _ _ _ _ _ _ _ |- _ => inv X end.
  match goal with X : alloc_variables _ _ _ _ _ _ |- _ => cbn [fn_vars behavior_actions.f_geo_move_mario_part_from_parent] in X; inv X end.
  match goal with X : alloc_variables _ _ _ _ _ _ |- _ => inv X end.
  match goal with X : Mem.alloc m _ _ = (?a, ?b) |- _ => rename X into Al; rename a into mA; rename b into bA end.
  assert (U1 : Mem.unchanged_on (fun b _ => Mem.valid_block m b) m mA) by exact (Mem.alloc_unchanged_on _ _ _ _ _ _ Al).
  match goal with X : Mem.free_list _ _ = Some m' |- _ => rename X into Fr end.
  match goal with X : exec_stmt _ _ _ _ _ _ _ _ ?a _ |- _ => rename a into mB; rename X into Ex end.
  assert (EqB : mB = mA).
  { set (e := PTree.set behavior_actions._sp20 (bA, tarray (tarray tfloat 4) 4) empty_env) in *.
    assert (Gl : forall g ty le w, e ! g = None -> access_mode ty = By_value Mint32 -> eval_expr (lp_ge lp) e le mA (Evar g ty) w ->
      exists b, Genv.find_symbol (lp_ge lp) g = Some b /\ Mem.load Mint32 m b 0 = Some w).
    { intros g ty le w Ne Am X. inv X. match goal with Y : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Y end; [ congruence | ].
      match goal with Y : deref_loc _ _ _ _ _ _ |- _ => inv Y end; cbn [typeof] in *; try congruence. match goal with Y : access_mode _ = By_value ?k |- _ => assert (k = Mint32) by congruence; subst k end.
      match goal with Y : Genv.find_symbol _ g = Some ?b, L : Mem.loadv _ mA _ = _ |- _ => exists b; split; [ exact Y | ]; cbn [Mem.loadv] in L; change (Ptrofs.unsigned Ptrofs.zero) with 0 in L;
        rewrite <- L; symmetry; apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U1); [ exact (Hg _ _ Y) | intros; exact (Hg _ _ Y) ] end. }
    cbn [fn_body behavior_actions.f_geo_move_mario_part_from_parent] in Ex.
    Ltac mvs := repeat match goal with
      | X : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv X
      | X : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv X
      | X : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv X
      | X : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv X
      | X : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv X
      | X : Out_normal <> Out_normal |- _ => destruct (X eq_refl) end.
    mvs; match goal with X : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b end; mvs; try reflexivity.
    Ltac mtv := repeat match goal with X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv L end ]
      | X : (PTree.set _ _ _) ! _ = Some _ |- _ => first [ rewrite PTree.gss in X | rewrite PTree.gso in X by discriminate ] | X : Some _ = Some _ |- _ => injection X as <- end.
    all: match goal with X : exec_stmt _ _ _ _ _ (if ?b then Ssequence (Sset _ _) (Sset _ _) else _) _ _ _ _ |- _ => destruct b end; mvs.
    all: first [ solve [ exfalso;
      match goal with X : eval_expr _ _ _ _ (Efield (Ederef (Etempvar behavior_actions._obj _) _) _ _) _ |- _ => destruct (tmp_deref _ _ _ _ _ _ _ _ _ _ X) as (bo & oo & Lo) end;
      rewrite PTree.gso in Lo by discriminate; rewrite PTree.gss in Lo; injection Lo as ->;
      match goal with X : eval_expr _ _ _ _ (Evar behavior_actions._gCurGraphNodeObject _) _ |- _ => apply Gl in X; [ destruct X as (b1 & S1 & L1) | reflexivity | reflexivity ] end;
      match goal with X : eval_expr _ _ _ _ (Evar behavior_actions._gMarioObject _) _ |- _ => apply Gl in X; [ destruct X as (b2 & S2 & L2) | reflexivity | reflexivity ] end;
      match goal with X : eval_expr _ _ _ _ (Ecast (Etempvar behavior_actions._t'8 _) _) _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv L end ] end; mtv;
      match goal with X : sem_cast _ _ _ _ = Some (Vptr _ _) |- _ => apply (sem_cast_vptr_inv _ _ _ _ _ _) in X; subst end;
      match goal with X : eval_expr _ _ _ _ (Ebinop Oeq (Etempvar behavior_actions._obj _) _ _) _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv L end ] end; mtv;
      match goal with X : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ => eapply ptr_eq_true in X; [ | eassumption ]; subst end; match goal with H : forall _ _ _ _, _ -> _ -> _ -> _ -> False |- _ => exact (H _ _ _ _ S1 S2 L1 L2) end ]
      | solve [ match goal with X : eval_expr _ _ _ _ (Econst_int (Int.repr 0) tint) _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv L end ] end; mtv;
      match goal with X : bool_val (Vint (Int.repr 0)) _ _ = Some ?b |- _ => assert (b = false) by (vm_compute in X; congruence); subst b end; mvs; try reflexivity ] ]. }
  subst mB. apply (Mem.unchanged_on_trans _ _ _ _ U1). change (Mem.free_list mA [(bA, 0, sizeof (lp_ge lp) (tarray (tarray tfloat 4) 4))] = Some m') in Fr. cbn [Mem.free_list] in Fr.
  destruct (Mem.free mA bA 0 _) as [ m2 | ] eqn:F2; [ | discriminate Fr ]. injection Fr as <-.
  eapply Mem.unchanged_on_implies; [ eapply Mem.free_unchanged_on; [ exact F2 | ]; instantiate (1 := fun b _ => b <> bA); intros i _ X; exact (X eq_refl) | ].
  intros b _ V _ ->. exact (Mem.fresh_block_alloc _ _ _ _ _ Al V).
Qed.

(* from the callback's own relation to the scene walk's *)
Theorem rel_graph : forall lp WG m0 SR JZ ND Sw J m m', incl C_WG WG ->
  (forall b i, Lk m0 ND b i \/ Hd m0 ND b i \/ Th m0 ND b i -> Mem.valid_block m0 b /\ ~ HB lp WG m0 b /\ ~ PB lp C_PG b) ->
  (Mem.unchanged_on (fun b i => R lp WG C_PG m0 b i /\ ~ Sw b i) m m' -> JZ m -> JZ m') ->
  (forall b i, Sw b i -> SR b i /\ ~ Lk m0 ND b i /\ ~ Th m0 ND b i) ->
  (forall b i, Sw b i -> ~ Hd m0 ND b i) \/ HD m0 ND m' ->
  Inv lp C_WP C_PG [] m0 (JX m0 JZ ND) m -> Rel lp C_WP C_WG C_PG [] m Sw J m m' -> RG lp C_WP WG C_PG m0 SR JZ ND m m'.
Proof.
    intros lp WG m0 SR JZ ND Sw J0 m m' Ig Hl Hz Cw Ch I (I' & U).
    pose proof (i_nb _ _ _ _ _ _ _ I) as Nb. destruct (i_jx _ _ _ _ _ _ _ I) as (L & D & J).
    assert (V : forall b, Mem.valid_block m0 b -> Mem.valid_block m b) by (intros b0; unfold Mem.valid_block; intros V; exact (Plt_Ple_trans _ _ _ V Nb)).
    (* the cells kept, in the drawing's own terms *)
    assert (U0 : Mem.unchanged_on (fun b i => Mem.valid_block m0 b /\ ~ HB lp WG m0 b /\ ~ PB lp C_PG b /\ ~ Sw b i) m m').
    { eapply Mem.unchanged_on_implies; [ exact U | ]. intros b0 i (A & B & C & W0) _. split; [ exact (V _ A) | split; [ split; [ | exact C ] | exact W0 ] ].
      intros [ (g & G & S0) | N ]; [ apply B; left; exists g; split; [ exact (Ig _ G) | exact S0 ] | exact (N (V _ A)) ]. }
    pose proof (Mem.unchanged_on_nextblock _ _ _ U0) as Nb'.
    assert (Ld : forall ch b0 z0, (forall i, z0 <= i < z0 + size_chunk ch -> (Lk m0 ND b0 i \/ Hd m0 ND b0 i \/ Th m0 ND b0 i) /\ ~ Sw b0 i) -> Mem.load ch m' b0 z0 = Mem.load ch m b0 z0).
    { intros ch b0 z0 H. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U0).
      - destruct (H z0) as (X & _); [ pose proof (size_chunk_pos ch); lia | ]. exact (V _ (proj1 (Hl _ _ X))).
      - intros i Hi. destruct (H i Hi) as (X & Y). destruct (Hl _ _ X) as (A & B & C). auto. }
    split; [ split; [ constructor | ] | ].
    - exact (Ple_trans _ _ _ Nb Nb').
    - exact (i_pg _ _ _ _ _ _ _ I').
    - intros g b0 w [].
    - split; [ | split ].
      + apply (Mem.unchanged_on_trans _ _ _ _ L). eapply Mem.unchanged_on_implies; [ exact U0 | ]. intros b0 i K _.
        destruct (Hl b0 i (or_introl K)) as (A & B & C). repeat split; try assumption. intros X. exact (proj1 (proj2 (Cw _ _ X)) K).
      + destruct Ch as [ Ch | Ch ]; [ | exact Ch ]. destruct D as (D1 & D2).
        assert (K : forall ch b0 z0, (forall i, z0 <= i < z0 + size_chunk ch -> Hd m0 ND b0 i) -> Mem.load ch m' b0 z0 = Mem.load ch m b0 z0).
        { intros ch b0 z0 X. apply Ld. intros i Hi. split; [ right; left; exact (X i Hi) | intros Y; exact (Ch _ _ Y (X i Hi)) ]. }
        split.
        * intros b0 o w N T L0. rewrite K in L0; [ exact (D1 b0 o w N T L0) | ]. intros i Hi. exists o. split; [ exact N | left; split; [ exact T | exact Hi ] ].
        * intros b0 o y i N Z T L0. rewrite K in L0; [ exact (D2 b0 o y i N Z T L0) | ]. intros q Hq. exists o. split; [ exact N | right; split; [ exists y; split; assumption | exact Hq ] ].
      + refine (Hz _ J). eapply Mem.unchanged_on_implies; [ exact U0 | ]. intros b0 i ((A & B) & C) _.
        destruct (plt b0 (Mem.nextblock m0)) as [ Vb | N ]; [ | destruct (A (or_intror N)) ]. split; [ exact Vb | split; [ exact A | split; [ exact B | exact C ] ] ].
    - eapply Mem.unchanged_on_implies; [ exact U0 | ]. intros b0 i (A & (B & C) & S0) _. repeat split; try assumption. intros X. exact (S0 (proj1 (Cw _ _ X))).
    - intros b0 o N T. left. apply Ld. intros i Hi. assert (X : Th m0 ND b0 i) by (exists o; auto). split; [ right; right; exact X | intros Y; exact (proj2 (proj2 (Cw _ _ Y)) X) ].
Qed.

Section CALL.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Variable c : cb.
  (* the places base j may name, in the memory the callback is entered with.  9: what the callback puts in objNode, and what was there *)
  Inductive reach (m : mem) (nb : block) (no : ptrofs) : nat -> block -> ptrofs -> Prop :=
    | re_node : reach m nb no 0 nb no
    | re_arr : forall g j b, In (g, j) (b_GB c) -> Genv.find_symbol ge g = Some b -> reach m nb no j b Ptrofs.zero
    | re_glob : forall g j b b' o', In (LG g, Mint32, CP j 0) (b_LK c) -> Genv.find_symbol ge g = Some b -> Mem.load Mint32 m b (Ptrofs.unsigned Ptrofs.zero) = Some (Vptr b' o') ->
        reach m nb no j b' o'
    | re_fld : forall i d j b o b' o', In (LF i d, Mint32, CP j 0) (b_LK c) -> reach m nb no i b o -> Mem.load Mint32 m b (Ptrofs.unsigned (plus o d)) = Some (Vptr b' o') ->
        reach m nb no j b' o'
    | re_val : forall i d b o b' o', In (LF i d, Mint32, CV) (b_LK c) -> reach m nb no i b o -> Mem.load Mint32 m b (Ptrofs.unsigned (plus o d)) = Some (Vptr b' o') ->
        reach m nb no 9 b' o'
    | re_old : forall b' o', vcb (b_LK c) 0 28 4 = true -> Mem.load Mint32 m nb (Ptrofs.unsigned (plus no 28)) = Some (Vptr b' o') -> reach m nb no 9 b' o'.
  (* the clause: the integers, the loads off the stores, the cells off the pointer globals *)
  Record Cells (m : mem) (nb : block) (no : ptrofs) : Prop := {
    k_int : forall s ch z b o v, In (s, ch, CI z) (b_LK c) -> srcl lp (reach m nb no) s b o -> Mem.load ch m b (Ptrofs.unsigned o) = Some v -> v = Vundef \/ v = Vint z;
    k_ld : forall s ch k b o i, In (s, ch, k) (b_LK c) -> srcl lp (reach m nb no) s b o -> Ptrofs.unsigned o <= i < Ptrofs.unsigned o + size_chunk ch ->
      Mem.valid_block m b /\ ~ HB lp C_WG m b /\ ~ PB lp C_PG b /\ ~ Wc (b_W c) (reach m nb no) b i;
    k_val : forall i d b o v, In (LF i d, Mint32, CV) (b_LK c) -> reach m nb no i b o -> Mem.load Mint32 m b (Ptrofs.unsigned (plus o d)) = Some v ->
      v = Vint Int.zero \/ exists b' o', v = Vptr b' o';
    k_sep : forall j d n b o, In (j, d, n) (b_W c) -> vcb (b_LK c) j d n = true -> reach m nb no j b o -> Mem.valid_block m b /\ ~ HB lp C_WG m b /\
      forall j' d' n' o', In (j', d', n') (b_W c) -> reach m nb no j' b o' -> (d' = d /\ n' = n /\ vcb (b_LK c) j' d' n' = true /\ Ptrofs.unsigned (plus o' d') = Ptrofs.unsigned (plus o d)) \/
        Ptrofs.unsigned (plus o' d') + (if n' =? 0 then 4 else n') <= Ptrofs.unsigned (plus o d) \/ Ptrofs.unsigned (plus o d) + n <= Ptrofs.unsigned (plus o' d');
    k_w : forall b i, Wc (b_W c) (reach m nb no) b i -> ~ PB lp C_PG b }.
  Hypothesis Hc : In c ALL.
  Hypothesis Hcs : forall ce id co, In ce C_CE -> (prog_comp_env ce) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Hypothesis Huo : forall S f z co d bf, In (S, f, z) C_UO -> (genv_cenv ge) ! S = Some co -> union_field_offset (genv_cenv ge) f (co_members co) = OK (d, bf) -> d = z /\ bf = Full.
  Hypothesis Hres : forall id r, In (id, r) (b_T c) -> exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal (c_f r)).
  Hypothesis Hvec : forall id v, In (id, v) VT -> exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal (v_f v)).
  Hypothesis Hsqrt : forall b fd m vs t m' v, Genv.find_symbol ge libultra_guNormalize._sqrtf = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 ge m fd vs t m' v -> m' = m.

  Theorem cb_call : forall m nb no mt t m' v b fd z r T0, b_T c = (b_id c, r) :: T0 -> c_cl r = [CI z; CP 0 0; KAny] ->
    (forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m b) ->
    (forall g b, In g C_PG -> Genv.find_symbol ge g = Some b -> exists v, Mem.load Mint32 m b 0 = Some v /\ SPv lp C_WP v) ->
    Cells m nb no -> Genv.find_symbol ge (b_id c) = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 ge m fd [Vint z; Vptr nb no; mt] t m' v ->
    Rel lp C_WP C_WG C_PG [] m (Wc (b_W c) (reach m nb no)) (JL lp C_WG (b_LK c) (b_W c) m (reach m nb no)) m m'.
  Proof.
    intros m nb no mt t m' v b fd z r T0 Tc Cl Hg Hp HC Sy Fd E.
    pose proof ALL_ok as A1. pose proof SP_ok as A2. pose proof ALL_lk as A3. rewrite forallb_forall in A1, A2, A3. specialize (A1 _ Hc). specialize (A2 _ Hc). specialize (A3 _ Hc). cbv beta in A2, A3.
    rewrite forallb_forall in A2, A3.
    destruct (Hres (b_id c) r) as (b' & S' & F'); [ rewrite Tc; left; reflexivity | ]. rewrite Sy in S'. injection S' as <-. rewrite Fd in F'. injection F' as ->.
    assert (HJ : JL lp C_WG (b_LK c) (b_W c) m (reach m nb no) m) by (split; [ split; [ apply Ple_refl | reflexivity ] | split; [ intros j d b0 o v0 X; destruct (ALL_nc' _ _ _ Hc X) | apply JF_refl ] ]).
    refine (proj1 (proj2 (walk_ok lp C_WP C_WG C_PG C_FO C_UO (b_LK c) (b_GB c) (b_W c) (b_SP c) (b_T c) m (reach m nb no) Hg eq_refl eq_refl _ Huo A1 Hres _ _ (k_ld _ _ _ HC) (k_w _ _ _ HC) _ (fun j d b0 o X _ => match ALL_nc' _ _ _ Hc X with end) (k_sep _ _ _ HC)) _ _ _ _ _ _ E (c_rs r) _ _)).
    - intros S f d0 co d bf I C D. pose proof C_FO_ok as K. rewrite forallb_forall in K. specialize (K _ I). apply existsb_exists in K as (ce & Ic & K). cbn [fst snd] in K.
      pose proof (WpKit.fo1_lift _ _ _ _ _ _ K (fun id co => Hcs ce id co Ic) C) as X. rewrite X in D. injection D as <- <-. split; reflexivity.
    - (* the contracts *)
      intros fid cs k b1 fd1 m1 vs t1 m2 v1 I S1 F1 I1 V1 E1. specialize (A2 _ I). unfold sp_ok in A2. cbn [fst snd] in A2. apply orb_true_iff in A2 as [ X | X ].
      + apply andb_prop in X as (X1 & X2). apply Pos.eqb_eq in X1. subst fid. apply ccl_eqb_ok in X2. subst k. rewrite (Hsqrt _ _ _ _ _ _ _ S1 F1 E1). split; [ apply Rel_refl; exact I1 | exact Logic.I ].
      + apply existsb_exists in X as ((q, vr) & Iq & X). cbn [fst snd] in X. apply andb_prop in X as (X & X3). apply andb_prop in X as (X1 & X2). apply Pos.eqb_eq in X1. subst q. apply ccl_eqb_ok in X2. subst k.
        split; [ | exact Logic.I ]. destruct (Hvec _ _ Iq) as (b2 & S2 & F2). rewrite S1 in S2. injection S2 as <-. rewrite F1 in F2. injection F2 as ->.
        destruct cs as [ | k cs ]; [ discriminate X3 | ]. inversion V1 as [ | k0 v0 cs0 vs0 Vh Vt Q1 Q2 ]. subst k0 cs0 vs. pose proof (vec_row _ _ Iq _ _ _ _ _ _ _ E1) as U.
        assert (Cw : forall b2 i, VC (v_s1 vr) v0 b2 i -> HB lp C_WG m b2 \/ exists j d n o, In (j, d, n) (b_W c) /\ vcb (b_LK c) j d n = false /\ n =? 0 = false /\ reach m nb no j b2 o /\
          Ptrofs.unsigned (plus o d) <= i < Ptrofs.unsigned (plus o d) + n).
        { intros b2 i (o & q & -> & Hq & Hi).
          destruct k as [ | | j d | | ]; try discriminate X3; [ left; match goal with Y : vcl _ _ _ _ KGood _ |- _ => exact (Y _ _ eq_refl) end | ].
          match goal with Y : vcl _ _ _ _ (CP j d) _ |- _ => destruct (Y _ _ eq_refl) as (o1 & B & ->) end. right.
          unfold plus in Hi. rewrite Ptrofs.add_assoc in Hi.
          assert (Z2 : Ptrofs.add (Ptrofs.repr d) (Ptrofs.repr (v_s1 vr * q)) = Ptrofs.repr (d + v_s1 vr * q)).
          { rewrite Ptrofs.add_unsigned. apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_sym, Ptrofs.eqm_add; apply Ptrofs.eqm_unsigned_repr. }
          rewrite Z2 in Hi. assert (Sz : v_s1 vr =? 0 = false) by (destruct Iq as [ X | [ X | [ X | [] ] ] ]; injection X as <- <-; reflexivity).
          exists j, (d + v_s1 vr * q), (v_s1 vr), o1. rewrite forallb_forall in X3. specialize (X3 (j, d + v_s1 vr * q, v_s1 vr)).
          assert (X4 : In (j, d + v_s1 vr * q, v_s1 vr) (c3 j d (v_s1 vr))).
          { unfold c3. destruct Hq as [ -> | [ -> | -> ] ]; [ left; f_equal; f_equal; lia | right; left; f_equal; f_equal; lia | right; right; left; f_equal; f_equal; lia ]. }
          specialize (X3 X4). apply andb_prop in X3 as (X3 & X5). apply negb_true_iff in X5. split; [ exact (in_W_ok _ _ X3) | auto ]. }
        eapply rel_unch; [ exact Hg | reflexivity | exact (k_ld _ _ _ HC) | exact (k_w _ _ _ HC) | exact (k_sep _ _ _ HC) | exact (fun j d => ALL_nc' _ j d Hc) | exact I1 | | ].
        * eapply Mem.unchanged_on_implies; [ exact U | ]. intros b2 i (Vb & Nh & Nw) _. split; [ exact Vb | ]. intros Hv. destruct (Cw _ _ Hv) as [ H | (j & d & n & o & H1 & _ & H2 & H3 & H4) ]; [ exact (Nh H) | ].
          apply Nw. exists j, d, n, o. rewrite H2. auto.
        * eapply Mem.unchanged_on_implies; [ exact U | ]. intros b2 i (j & d & n & o & H1 & H2 & H3 & H4) Vb. split; [ exact Vb | ]. intros Hv.
          destruct (k_sep _ _ _ HC _ _ _ _ _ H1 H2 H3) as (_ & Nh & X). destruct (Cw _ _ Hv) as [ H | (j' & d' & n' & o' & A1' & A2' & A3' & A4' & A5') ]; [ exact (Nh H) | ].
          destruct (X _ _ _ _ A1' A4') as [ (_ & _ & Y & _) | Y ]; [ congruence | ]. rewrite A3' in Y. lia.
    - (* the loads *)
      intros s ch k b1 o1 w I Sr L. specialize (A3 _ I). cbn [fst snd] in A3. destruct k as [ | | j d | y | ]; try discriminate A3; [ | exact (k_int _ _ _ HC _ _ _ _ _ _ I Sr L) | ].
      2: { destruct s as [ g | i d ]; [ discriminate A3 | ]. destruct ch; try discriminate A3. destruct Sr as (o3 & B & ->). right. destruct (k_val _ _ _ HC _ _ _ _ _ I B L) as [ -> | (b' & o' & ->) ]; [ left; reflexivity | right ].
        exists b', o'. split; [ reflexivity | exact (re_val _ _ _ _ _ _ _ _ _ I B L) ]. }
      destruct d; try discriminate A3. destruct ch; try discriminate A3. intros b2 o2 ->. exists o2. split; [ | unfold plus; symmetry; apply Ptrofs.add_zero ].
      destruct s as [ g | i d ]; cbn [srcl] in Sr; [ destruct Sr as (Sg & ->); exact (re_glob _ _ _ _ _ _ _ _ I Sg L) | destruct Sr as (o3 & B & ->); exact (re_fld _ _ _ _ _ _ _ _ _ _ I B L) ].
    - intros g j b1 I S1. exact (re_arr _ _ _ _ _ _ I S1).
    - exists (b_id c), r. split; [ rewrite Tc; left; reflexivity | split; [ reflexivity | split; [ | reflexivity ] ] ]. rewrite Cl.
      constructor; [ right; reflexivity | constructor; [ | constructor; [ exact Logic.I | constructor ] ] ].
      intros b1 o1 X. injection X as <- <-. exists no. split; [ constructor | unfold plus; symmetry; apply Ptrofs.add_zero ].
    - constructor; [ apply Ple_refl | exact Hp | intros g b1 w [] | exact HJ ].
  Qed.

  (* what DrawGraph asks of a callback.  Cw: the cells are off the links, the throwMatrix cells and, unless the callback is the held object's, off objNode *)
  Theorem cb_graph : forall WG m0 SR JZ ND m nb no mt t m' v b fd z r T0,
    b_T c = (b_id c, r) :: T0 -> c_cl r = [CI z; CP 0 0; KAny] -> incl C_WG WG ->
    (forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m0 b) ->
    (forall b i, Lk m0 ND b i \/ Hd m0 ND b i \/ Th m0 ND b i -> Mem.valid_block m0 b /\ ~ HB lp WG m0 b /\ ~ PB lp C_PG b) ->
    (Mem.unchanged_on (fun b i => R lp WG C_PG m0 b i /\ ~ Wc (b_W c) (reach m nb no) b i) m m' -> JZ m -> JZ m') ->
    Cells m nb no ->
    (forall b i, Wc (b_W c) (reach m nb no) b i -> SR b i /\ ~ Lk m0 ND b i /\ ~ Th m0 ND b i) ->
    (forall b i, Wc (b_W c) (reach m nb no) b i -> ~ Hd m0 ND b i) \/ HD m0 ND m' ->
    Genv.find_symbol ge (b_id c) = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    Inv lp C_WP C_PG [] m0 (JX m0 JZ ND) m ->
    eval_funcall function_entry2 ge m fd [Vint z; Vptr nb no; mt] t m' v -> RG lp C_WP WG C_PG m0 SR JZ ND m m'.
  Proof.
    intros WG m0 SR JZ ND m nb no mt t m' v b fd z r T0 Tc Cl Ig Hg Hl Hz HC Cw Ch Sy Fd I E.
    assert (V : forall b, Mem.valid_block m0 b -> Mem.valid_block m b) by (intros b0; unfold Mem.valid_block; intros V; exact (Plt_Ple_trans _ _ _ V (i_nb _ _ _ _ _ _ _ I))).
    refine (rel_graph lp WG m0 SR JZ ND _ _ _ _ Ig Hl Hz Cw Ch I (cb_call _ _ _ _ _ _ _ _ _ _ _ _ Tc Cl (fun g b0 S0 => V _ (Hg g b0 S0)) (i_pg _ _ _ _ _ _ _ I) HC Sy Fd E)).
  Qed.
End CALL.

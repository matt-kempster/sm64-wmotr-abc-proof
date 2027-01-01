(* ======================================================================= *)
(* DrawLeaf.v (unwired, docs/drawing-plan.md step 7) -- the scene graph's     *)
(* leaf calls: matrices, vectors, shadows, the display-list allocator.        *)
(* HOLE: guLookAtReflect and guPerspective have no C in generated/ (NG_).     *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require rendering_graph_node memory math_util graph_node shadow libultra_guNormalize.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk DrawGraph DrawScene DrawList.
From SM64.Proofs.WMotRRequiresA Require DrawHud DrawCbWalk.
Import ListNotations.
Local Open Scope Z_scope.
Module MU := math_util.
Set Default Timeout 60.

Definition NG_ : list ident := [RGN._guLookAtReflect; RGN._guPerspective].
Definition G_LF2 : list (ident * (list cls * bool)) := filter (fun p => negb (mem_id (fst p) NG_)) G_LF1.

(* the three-cell vector writers: they spill dest, so DrawCbWalk.vec_frame does them *)
Record vr := { v_f : Clight.function; v_d : ident; v_S : list ident; v_ty : type; v_ch : memory_chunk }.
Definition VR : list (ident * vr) := [
  (MU._vec3s_copy, {| v_f := MU.f_vec3s_copy; v_d := MU._dest; v_S := [MU._t'1; MU._t'3; MU._t'5]; v_ty := tshort; v_ch := Mint16signed |});
  (MU._vec3s_set, {| v_f := MU.f_vec3s_set; v_d := MU._dest; v_S := [MU._t'1; MU._t'2; MU._t'3]; v_ty := tshort; v_ch := Mint16signed |});
  (MU._vec3f_copy, {| v_f := MU.f_vec3f_copy; v_d := MU._dest; v_S := [MU._t'1; MU._t'3; MU._t'5]; v_ty := tfloat; v_ch := Mfloat32 |});
  (MU._vec3f_set, {| v_f := MU.f_vec3f_set; v_d := MU._dest; v_S := [MU._t'1; MU._t'2; MU._t'3]; v_ty := tfloat; v_ch := Mfloat32 |});
  (MU._vec3s_to_vec3f, {| v_f := MU.f_vec3s_to_vec3f; v_d := MU._dest; v_S := [MU._t'1; MU._t'3; MU._t'5]; v_ty := tfloat; v_ch := Mfloat32 |})].
Definition vsp : list (ident * list acls) := map (fun p => (fst p, Good :: map (fun _ => Any) (tl (fn_params (v_f (snd p)))))) VR.
Definition L_SP : list (ident * list acls) := (libultra_guNormalize._sqrtf, [Any]) :: vsp.

Definition rw_ (f : Clight.function) (gs : list ident) : row := {| r_f := f; r_gp := gs; r_rg := false; r_nl := [] |}.
(* the first argument is the matrix or vector written *)
Definition d1 (f : Clight.function) : row := rw_ f (map fst (firstn 1 (fn_params f))).
Definition Tm : tab := [
  (MU._mtxf_rotate_zxy_and_translate, d1 MU.f_mtxf_rotate_zxy_and_translate); (MU._mtxf_rotate_xyz_and_translate, d1 MU.f_mtxf_rotate_xyz_and_translate);
  (MU._mtxf_mul, d1 MU.f_mtxf_mul); (MU._mtxf_scale_vec3f, d1 MU.f_mtxf_scale_vec3f); (MU._mtxf_billboard, d1 MU.f_mtxf_billboard);
  (MU._mtxf_to_mtx, d1 MU.f_mtxf_to_mtx); (MU._mtxf_translate, d1 MU.f_mtxf_translate); (MU._mtxf_identity, d1 MU.f_mtxf_identity);
  (MU._get_pos_from_transform_mtx, d1 MU.f_get_pos_from_transform_mtx);
  (MU._mtxf_copy, d1 MU.f_mtxf_copy); (MU._mtxf_rotate_xy, d1 MU.f_mtxf_rotate_xy); (MU._mtxf_lookat, d1 MU.f_mtxf_lookat);
  (graph_node._retrieve_animation_index, rw_ graph_node.f_retrieve_animation_index [graph_node._attributes]);
  (RGN._obj_is_in_view, rw_ RGN.f_obj_is_in_view []);
  (memory._alloc_display_list, {| r_f := memory.f_alloc_display_list; r_gp := []; r_rg := true; r_nl := [] |})].
Definition TL : tab := Tm ++ DrawHud.Tg ++ DrawHud.Tsh.
Lemma TL_bad : tab_bad G_WG G_PG [] L_SP TL = [].
Proof. vm_compute. reflexivity. Qed.

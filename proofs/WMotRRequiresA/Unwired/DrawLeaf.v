(* ======================================================================= *)
(* DrawLeaf.v (unwired, docs/drawing-plan.md step 7) -- the scene graph's     *)
(* leaf calls: matrices, vectors, shadows, the display-list allocator.        *)
(* HOLE: guLookAtReflect and guPerspective have no C in generated/ (NG_).     *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require rendering_graph_node memory math_util graph_node shadow libultra_guNormalize libultra_guMtxF2L.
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
(* guMtxF2L reads the float matrix, which the walk takes from anywhere *)
Definition TL : tab := (libultra_guMtxF2L._guMtxF2L, rw_ libultra_guMtxF2L.f_guMtxF2L [libultra_guMtxF2L._m]) ::
  Tm ++ tl DrawHud.Tg ++ DrawHud.Tsh.
Lemma TL_bad : tab_bad G_WG G_PG [] L_SP TL = [].
Proof. vm_compute. reflexivity. Qed.
Lemma TL_chk : tab_chk G_WG G_PG [] L_SP TL = true.
Proof. vm_compute. reflexivity. Qed.

(* each leaf: a row of the table, or a vector writer, with the walk's classes at least as strong *)
Definition c2a (c : cls) : acls := match c with CGood => Good | _ => Any end.
Definition aeq (a b : acls) : bool := match a, b with Good, Good | Any, Any => true | _, _ => false end.
Fixpoint ale (l1 l2 : list acls) : bool := match l1, l2 with [], [] => true | a :: r, b :: s => aeq a b && ale r s | _, _ => false end.
Definition l_ok (p : ident * (list cls * bool)) : bool :=
  let cs := map c2a (fst (snd p)) in
  existsb (fun q => Pos.eqb (fst q) (fst p) && ale cs (row_cls (snd q)) && (negb (snd (snd p)) || r_rg (snd q))) TL
  || existsb (fun q => Pos.eqb (fst q) (fst p) && ale cs (Good :: map (fun _ => Any) (tl (fn_params (v_f (snd q))))) && negb (snd (snd p))) VR.
Lemma LF2_bad : map fst (filter (fun p => negb (l_ok p)) G_LF2) = [].
Proof. vm_compute. reflexivity. Qed.
Lemma LF2_ok : forallb l_ok G_LF2 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ale_eq : forall l1 l2, ale l1 l2 = true -> l1 = l2.
Proof.
  induction l1 as [ | a r IH ]; intros [ | b s ] H; try discriminate H; [ reflexivity | ]. cbn in H. apply andb_prop in H as (A & B).
  rewrite (IH _ B). destruct a, b; try discriminate A; reflexivity.
Qed.
Lemma l_ok_in : forall x cs g, In (x, (cs, g)) G_LF2 ->
  (exists r, In (x, r) TL /\ map c2a cs = row_cls r /\ (g = true -> r_rg r = true)) \/
  (exists r, In (x, r) VR /\ map c2a cs = Good :: map (fun _ => Any) (tl (fn_params (v_f r))) /\ g = false).
Proof.
  intros x cs g I. pose proof LF2_ok as H. rewrite forallb_forall in H. specialize (H _ I). apply orb_prop in H as [ H | H ].
  - apply existsb_exists in H as ((y, r) & J & H). cbn [fst snd] in H. apply andb_prop in H as (H & G). apply andb_prop in H as (E & A).
    apply Pos.eqb_eq in E. subst y. left. exists r. split; [ exact J | split; [ exact (ale_eq _ _ A) | ] ]. intros ->. exact G.
  - apply existsb_exists in H as ((y, r) & J & H). cbn [fst snd] in H. apply andb_prop in H as (H & G). apply andb_prop in H as (E & A).
    apply Pos.eqb_eq in E. subst y. right. exists r. split; [ exact J | split; [ exact (ale_eq _ _ A) | ] ]. destruct g; [ discriminate G | reflexivity ].
Qed.

Definition s_of (r : vr) : Z := size_chunk (v_ch r).
Lemma vr_unch : forall id r, In (id, r) VR -> forall ge m v0 vs t m' v, eval_funcall function_entry2 ge m (Internal (v_f r)) (v0 :: vs) t m' v ->
  Mem.unchanged_on (fun b i => Mem.valid_block m b /\ ~ DrawCbWalk.VC (s_of r) v0 b i) m m'.
Proof.
  intros id r I ge m v0 vs t m' v E.
  destruct I as [ X | [ X | [ X | [ X | [ X | [] ] ] ] ] ]; injection X as <- <-; cbn [v_f] in E.
  1, 2: eapply (DrawCbWalk.vec_frame ge) with (ty := tshort) (ch := Mint16signed) (d := MU._dest); [ .. | exact E ]; try reflexivity; [ | | split; [ reflexivity | split; [ reflexivity | left; reflexivity ] ] ].
  5, 6, 7: eapply (DrawCbWalk.vec_frame ge) with (ty := tfloat) (ch := Mfloat32) (d := MU._dest); [ .. | exact E ]; try reflexivity; [ | | split; [ reflexivity | split; [ reflexivity | right; reflexivity ] ] ].
  all: cycle 1.
Abort.

Section LEAF.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Hypothesis Hres : forall id f, In (id, f) (map (fun p => (fst p, r_f (snd p))) TL ++ map (fun p => (fst p, v_f (snd p))) VR) ->
    exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f).
  Hypothesis Hsqrt : forall b fd m vs t m' v, Genv.find_symbol ge libultra_guNormalize._sqrtf = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 ge m fd vs t m' v -> m' = m.
End LEAF.

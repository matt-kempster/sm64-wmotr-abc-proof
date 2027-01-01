(* ======================================================================= *)
(* DrawLeaf.v (unwired, docs/drawing-plan.md step 7) -- the scene graph's     *)
(* leaf calls: matrices, vectors, shadows, the display-list allocator.        *)
(* HOLE: guLookAtReflect and guPerspective have no C in generated/ (NG_).     *)
(* ======================================================================= *)
From Coq Require Import String ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require rendering_graph_node memory math_util graph_node shadow libultra_guNormalize libultra_guMtxF2L.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk DrawGraph DrawScene DrawList.
From SM64.Proofs.WMotRRequiresA Require DrawHud DrawCbWalk DrawCb.
Import ListNotations.
Import Clightdefs.ClightNotations.
Local Open Scope string_scope.
Local Open Scope clight_scope.
Local Open Scope list_scope.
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
  destruct I as [ X | [ X | [ X | [ X | [ X | [] ] ] ] ] ]; injection X as <- <-; cbn [v_f] in E;
    [ eapply (DrawCbWalk.vec_frame ge) with (ty := tshort) (ch := Mint16signed) (d := MU._dest) (S := [MU._t'1; MU._t'3; MU._t'5])
    | eapply (DrawCbWalk.vec_frame ge) with (ty := tshort) (ch := Mint16signed) (d := MU._dest) (S := [MU._t'1; MU._t'2; MU._t'3])
    | eapply (DrawCbWalk.vec_frame ge) with (ty := tfloat) (ch := Mfloat32) (d := MU._dest) (S := [MU._t'1; MU._t'3; MU._t'5])
    | eapply (DrawCbWalk.vec_frame ge) with (ty := tfloat) (ch := Mfloat32) (d := MU._dest) (S := [MU._t'1; MU._t'2; MU._t'3])
    | eapply (DrawCbWalk.vec_frame ge) with (ty := tfloat) (ch := Mfloat32) (d := MU._dest) (S := [MU._t'1; MU._t'3; MU._t'5]) ]; try exact E; try reflexivity;
    (split; [ reflexivity | split; [ reflexivity | auto ] ]).
Qed.

Section LEAF.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Hypothesis Hres : forall id f, In (id, f) (map (fun p => (fst p, r_f (snd p))) TL ++ map (fun p => (fst p, v_f (snd p))) VR) ->
    exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f).
  Hypothesis Hsqrt : forall b fd m vs t m' v, Genv.find_symbol ge libultra_guNormalize._sqrtf = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 ge m fd vs t m' v -> m' = m.
  Variable m0 : mem.
  Hypothesis Hglob : forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m0 b.

  Lemma vec_hb : forall id r b fd m vs t m' v, In (id, r) VR -> Genv.find_symbol ge id = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    Ple (Mem.nextblock m0) (Mem.nextblock m) -> match vs with v0 :: _ => HPv lp G_WG m0 v0 | [] => False end ->
    eval_funcall function_entry2 ge m fd vs t m' v -> Mem.unchanged_on (fun b _ => ~ HB lp G_WG m0 b) m m'.
  Proof.
    intros id r b fd m vs t m' v I S F P G E. destruct vs as [ | v0 vs ]; [ destruct G | ].
    destruct (Hres id (v_f r)) as (b' & S' & F').
    { apply in_or_app. right. apply in_map_iff. exists (id, r). split; [ reflexivity | exact I ]. }
    rewrite S in S'. injection S' as <-. rewrite F in F'. injection F' as ->.
    eapply Mem.unchanged_on_implies; [ exact (vr_unch _ _ I _ _ _ _ _ _ _ E) | ]. intros b1 i N V. split; [ exact V | ].
    intros (o & k & -> & _). exact (N (G _ _ eq_refl)).
  Qed.

  Theorem leaf_ok : forall CB SR JZ ND, Graph lp G_WG G_PG CB m0 SR ND ->
    (forall m m', Mem.unchanged_on (fun b i => R lp G_WG G_PG m0 b i /\ ~ Wr m0 ND b i) m m' -> JZ m -> JZ m') ->
    Lf lp m0 SR JZ ND G_LF2.
  Proof.
    intros CB SR JZ ND HG Hz fid cs g b fd m vs t m' v I S F Iv A E.
    destruct (l_ok_in _ _ _ I) as [ (r & Ir & Ec & Hg) | (r & Ir & Ec & ->) ].
    - (* the walk, with no cell of its own (SR empty): what it may write is off the nodes *)
      assert (HJ : forall a a', Mem.unchanged_on (R lp G_WG G_PG m0) a a' -> JX m0 JZ ND a -> JX m0 JZ ND a') by (eapply HjxG; eassumption).
      assert (Iv0 : Inv lp G_WP G_PG [] m0 (JX m0 JZ ND) m) by exact Iv.
      assert (A' : Forall2 (acl lp G_WG m0) (row_cl r) vs).
      { unfold row_cl. rewrite <- Ec. clear - A. induction A as [ | c w cs vs H A IH ]; cbn [map]; constructor; [ | exact IH ]. destruct c; try exact Logic.I. exact H. }
      assert (X : Rel lp G_WP G_WG G_PG [] m0 (fun _ _ => False) (JX m0 JZ ND) m m' /\ (r_rg r = true -> HPv lp G_WG m0 v)).
      { eapply (call_ok lp G_WP G_WG G_PG [] L_SP TL m0 (fun _ _ => False) (JX m0 JZ ND)); try exact TL_chk; try eassumption; try exact eq_refl.
        - intros id r1 I1. apply Hres. apply in_or_app. left. apply in_map_iff. exists (id, r1). split; [ reflexivity | exact I1 ].
        - intros f1 c1 b1 fd1 m1 vs1 t1 m2 v1 [ J | J ] S1 F1 I1 A1 E1.
          + injection J as <- <-. rewrite (Hsqrt _ _ _ _ _ _ _ S1 F1 E1). apply Rel_refl. exact I1.
          + unfold vsp in J. apply in_map_iff in J as ((f2, r2) & Q & J). cbn [fst snd] in Q. injection Q as <- <-.
            eapply Inv_hb; try eassumption; try reflexivity. eapply vec_hb; try eassumption; [ exact (i_nb _ _ _ _ _ _ _ I1) | ].
            inv A1. assumption. }
      destruct X as ((I2 & U) & Gd). split; [ | intros Q; exact (Gd (Hg Q)) ]. split; [ split; [ exact I2 | ] | ].
      + eapply Mem.unchanged_on_implies; [ exact U | ]. intros b1 i (V & N & _) _. split; [ exact V | split; [ exact N | intros [] ] ].
      + intros b1 o N T. left. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
        * destruct (g_wr _ _ _ _ _ _ _ HG b1 (at_ o O_THR)) as (V & _); [ left; exists o; split; [ exact N | split; [ exact T | lia ] ] | ].
          exact (Plt_Ple_trans _ _ _ V (i_nb _ _ _ _ _ _ _ Iv)).
        * intros i Hi. destruct (g_wr _ _ _ _ _ _ _ HG b1 i) as (V & N1 & N2 & _); [ left; exists o; auto | ].
          split; [ exact V | split; [ split; assumption | intros [] ] ].
    - split; [ | discriminate ]. eapply rg_hb; try eassumption; try reflexivity.
      eapply vec_hb; try eassumption; [ exact (i_nb _ _ _ _ _ _ _ Iv) | ].
      destruct A as [ | c w cs vs H A ]; [ discriminate Ec | ]. destruct c; try discriminate Ec. exact H.
  Qed.
End LEAF.

(* the walk's table with the leaves proved: by contract only the two calls of NG_ and the callbacks *)
Definition G_LN : list (ident * (list cls * bool)) := filter (fun p => mem_id (fst p) NG_) G_LF1.
Lemma lf_split : forall lp m0 SR JZ ND, Lf lp m0 SR JZ ND G_LF2 -> Lf lp m0 SR JZ ND G_LN -> Lf lp m0 SR JZ ND G_LF1.
Proof.
  intros lp m0 SR JZ ND H1 H2 fid cs g b fd m vs t m' v I. destruct (mem_id fid NG_) eqn:M.
  - apply H2. apply filter_In. split; [ exact I | exact M ].
  - apply H1. apply filter_In. split; [ exact I | ]. cbn [fst]. rewrite M. reflexivity.
Qed.

(* the callbacks: by contract only the two of CO *)
Definition CO : list ident := [$"geo_skybox_main"; $"geo_envfx_main"].
Definition cx_ok (x : int) (id : ident) : bool := existsb (fun c => Pos.eqb (DrawCb.b_id c) id &&
  match DrawCb.b_T c with (i, r) :: _ => Pos.eqb i id && match DrawCbWalk.c_cl r with [DrawCbWalk.CI z; DrawCbWalk.CP O 0; DrawCbWalk.KAny] => Int.eq z x | _ => false end | [] => false end) DrawCb.ALL.
Lemma G_CB_ok : forallb (fun p => mem_id (snd p) CO || cx_ok Int.one (snd p) && (negb (fst p =? 302) || cx_ok (Int.repr 5) (snd p))) G_CB = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cx_in : forall x id, cx_ok x id = true -> exists c r T0, In c DrawCb.ALL /\ DrawCb.b_id c = id /\ DrawCb.b_T c = (DrawCb.b_id c, r) :: T0 /\
  DrawCbWalk.c_cl r = [DrawCbWalk.CI x; DrawCbWalk.CP 0 0; DrawCbWalk.KAny].
Proof.
  intros x id H. apply existsb_exists in H as (c & I & H). apply andb_prop in H as (E & H). apply Pos.eqb_eq in E.
  destruct (DrawCb.b_T c) as [ | (i, r) T0 ] eqn:Tc; [ discriminate H | ]. apply andb_prop in H as (E2 & H). apply Pos.eqb_eq in E2. subst i.
  exists c, r, T0. split; [ exact I | split; [ exact E | split; [ rewrite E; exact Tc | ] ] ].
  destruct (DrawCbWalk.c_cl r) as [ | [ | | | z ] [ | [ | | [ | j ] [ | q | q ] | ] [ | [ | | | ] [ | ] ] ] ]; try discriminate H.
  apply Int.same_if_eq in H. subst z. reflexivity.
Qed.

Section TAB.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Variable m0 : mem.
  Variable SR : block -> Z -> Prop.
  Variable JE : mem -> Prop.
  Variable ND : block -> ptrofs -> Prop.
  Variables (bc hb : block) (hlo N : Z).
  Notation Msx := (Ms m0 ND bc hb hlo N).
  Notation JCx := (JC lp m0 JE ND bc hb hlo N).
  Notation Invc c := (Inv lp G_WP G_PG [] m0 (JX m0 (JCx c) ND)).
  Notation RGc c := (RG lp G_WP G_WG G_PG m0 SR (JCx c) ND).
  Hypothesis HG : Graph lp G_WG G_PG G_CB m0 SR ND.
  Hypothesis HL : Lists lp m0 SR ND bc hb hlo N.
  Hypothesis Hglob : forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m0 b.
  Hypothesis Hje : forall m m', Mem.unchanged_on (fun b i => R lp G_WG G_PG m0 b i /\ ~ Wr m0 ND b i /\ ~ Msx b i) m m' -> JE m -> JE m'.

  (* names resolve to the bodies *)
  Record Bod : Prop := {
    bo_f : forall id f, In (id, f) (map (fun p => (fst p, r_f (snd p))) TL ++ map (fun p => (fst p, v_f (snd p))) VR) ->
      exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f);
    bo_cb : forall c id r, In c DrawCb.ALL -> In (id, r) (DrawCb.b_T c) -> exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal (DrawCbWalk.c_f r));
    bo_v : forall id v, In (id, v) DrawCb.VT -> exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal (DrawCb.v_f v));
    bo_ce : forall ce id co, In ce DrawCb.C_CE -> (prog_comp_env ce) ! id = Some co -> (genv_cenv ge) ! id = Some co;
    bo_uo : forall S f z co d bf, In (S, f, z) DrawCb.C_UO -> (genv_cenv ge) ! S = Some co -> union_field_offset (genv_cenv ge) f (co_members co) = OK (d, bf) -> d = z /\ bf = Full }.
  Hypothesis HB_ : Bod.
  Hypothesis Hsqrt : forall b fd m vs t m' v, Genv.find_symbol ge libultra_guNormalize._sqrtf = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 ge m fd vs t m' v -> m' = m.

  (* what a callback call needs of the node it is given, and of the objects it reads *)
  Record CbN (c : DrawCb.cb) (m : mem) (nb : block) (no : ptrofs) : Prop := {
    cn_cells : DrawCb.Cells lp c m nb no;
    cn_off : forall b i, DrawCbWalk.Wc (DrawCb.b_W c) (DrawCb.reach lp c m nb no) b i ->
      SR b i /\ ~ Lk m0 ND b i /\ ~ Th m0 ND b i /\ ~ Msx b i /\ (Genv.find_symbol ge RGN._gDisplayListHeap = Some b -> ~ 0 <= i < 4);
    cn_je : forall m', Mem.unchanged_on (fun b i => R lp G_WG G_PG m0 b i /\ ~ DrawCbWalk.Wc (DrawCb.b_W c) (DrawCb.reach lp c m nb no) b i) m m' -> JE m -> JE m' }.
End TAB.
About DrawCb.cb_graph.
About DrawCbWalk.Wc.
About DrawCb.reach.
About tab_all.
About jc_keep.
About ml_keep.

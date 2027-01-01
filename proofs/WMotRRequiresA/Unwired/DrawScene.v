(* ======================================================================= *)
(* DrawScene.v (unwired: the drawing calls are not in the frame yet,         *)
(* docs/drawing-plan.md step 7) -- DrawGraph's table for the sibling walk     *)
(* and the nine nodes that only push a matrix or a display list, and what a   *)
(* call keeps of HoldRest.rest_cells.                                         *)
(*   G_LF   the math and display-list leaves, and the ten other node types.    *)
(*          Those ten call the walk back, so their contract is not a leaf's:   *)
(*          they have to move into G_GT, not be proved on their own.           *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require rendering_graph_node game_init camera level_update object_list_processor surface_load.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs.WMotRRequiresA Require ObjWorld HoldRest BuddyGeo WpKit.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk DrawGraph DrawMenuKeep.
Import ListNotations.
Local Open Scope Z_scope.
Module RGN := rendering_graph_node.
Set Default Timeout 60.

Definition G_WG : list ident := [game_init._gGfxPools; RGN._gMatStack; RGN._gMatStackFixed; RGN._gMatStackIndex; RGN._gCurrAnimType; RGN._gCurrAnimEnabled;
  RGN._gCurrAnimFrame; RGN._gCurrAnimTranslationMultiplier; RGN._gCurrAnimAttribute; RGN._gCurrAnimData].
Definition G_FO : list (ident * ident * Z) := [
  (RGN._GraphNode, RGN._type, 0); (RGN._GraphNode, RGN._next, 8); (RGN._GraphNode, RGN._children, 16); (RGN._GraphNodeObject, RGN._throwMatrix, 80);
  (RGN._GraphNodeTranslationRotation, RGN._node, 0); (RGN._GraphNodeTranslation, RGN._node, 0); (RGN._GraphNodeRotation, RGN._node, 0);
  (RGN._GraphNodeScale, RGN._node, 0); (RGN._GraphNodeBillboard, RGN._node, 0); (RGN._GraphNodeDisplayList, RGN._node, 0);
  (RGN._GraphNodeLevelOfDetail, RGN._node, 0); (RGN._GraphNodeAnimatedPart, RGN._node, 0); (RGN._GraphNodeShadow, RGN._node, 0)].
(* the offsets, from the composites of rendering_graph_node *)
Lemma G_FO_ok : forallb (fun p => WpKit.fo1 (prog_comp_env RGN.prog) (fst (fst p)) (snd (fst p)) (snd p)) G_FO = true.
Proof. vm_compute. reflexivity. Qed.

(* the temps of type GraphNode *, but _parent, and the parameter *)
Definition nds (f : Clight.function) : list ident :=
  map fst (fn_params f) ++ map fst (filter (fun p => match snd p with
    | Tpointer (Tstruct St _) _ => Pos.eqb St RGN._GraphNode && negb (Pos.eqb (fst p) RGN._parent) | _ => false end) (fn_temps f)).
Definition g0 (f : Clight.function) : grow := {| g_f := f; g_nd := nds f; g_gd := [RGN._mtx; RGN._matrixPtr; RGN._t'1] |}.
Definition g1 (f : Clight.function) : grow := {| g_f := f; g_nd := nds f; g_gd := [] |}.
Definition G_GT : list (ident * grow) := [
  (RGN._geo_process_node_and_siblings, g1 RGN.f_geo_process_node_and_siblings);
  (RGN._geo_try_process_children, g1 RGN.f_geo_try_process_children);
  (RGN._geo_process_translation_rotation, g0 RGN.f_geo_process_translation_rotation);
  (RGN._geo_process_translation, g0 RGN.f_geo_process_translation);
  (RGN._geo_process_rotation, g0 RGN.f_geo_process_rotation);
  (RGN._geo_process_scale, g0 RGN.f_geo_process_scale);
  (RGN._geo_process_billboard, g0 RGN.f_geo_process_billboard);
  (RGN._geo_process_animated_part, g0 RGN.f_geo_process_animated_part);
  (RGN._geo_process_shadow, {| g_f := RGN.f_geo_process_shadow; g_nd := nds RGN.f_geo_process_shadow; g_gd := [RGN._mtx; RGN._t'6] |});
  (RGN._geo_process_display_list, g1 RGN.f_geo_process_display_list);
  (RGN._geo_process_level_of_detail, g1 RGN.f_geo_process_level_of_detail)].
Definition G_LF : list (ident * (list cls * bool)) := [
  (RGN._alloc_display_list, ([CAny], true));
  (RGN._geo_append_display_list, ([CAny; CAny], false));
  (RGN._vec3s_to_vec3f, ([CGood; CAny], false)); (RGN._vec3s_copy, ([CGood; CAny], false)); (RGN._vec3f_set, ([CGood; CAny; CAny; CAny], false));
  (RGN._mtxf_rotate_zxy_and_translate, ([CGood; CAny; CAny], false)); (RGN._mtxf_rotate_xyz_and_translate, ([CGood; CAny; CAny], false));
  (RGN._mtxf_mul, ([CGood; CAny; CAny], false)); (RGN._mtxf_scale_vec3f, ([CGood; CAny; CAny], false));
  (RGN._mtxf_billboard, ([CGood; CAny; CAny; CAny], false)); (RGN._mtxf_to_mtx, ([CGood; CAny], false));
  (RGN._retrieve_animation_index, ([CAny; CGood], false));
  (RGN._mtxf_translate, ([CGood; CAny], false)); (RGN._vec3f_copy, ([CGood; CAny], false)); (RGN._get_pos_from_transform_mtx, ([CGood; CAny; CAny], false));
  (RGN._create_shadow_below_xyz, ([CAny; CAny; CAny; CAny; CAny; CAny], false));
  (* these call the walk back *)
  (RGN._geo_process_ortho_projection, ([CTy 2], false)); (RGN._geo_process_perspective, ([CTy 259], false));
  (RGN._geo_process_master_list, ([CTy 4], false)); (RGN._geo_process_switch, ([CTy 268], false)); (RGN._geo_process_camera, ([CTy 276], false));
  (RGN._geo_process_object, ([CTy 24], false)); (RGN._geo_process_object_parent, ([CTy 41], false));
  (RGN._geo_process_generated_list, ([CTy 298], false)); (RGN._geo_process_background, ([CTy 300], false)); (RGN._geo_process_held_object, ([CTy 302], false))].

Lemma G_chk : g_chk G_WG G_FO G_GT G_LF = true.
Proof. vm_compute. reflexivity. Qed.

(* the two cursors into gGfxPools *)
Definition G_WP : list ident := [game_init._gGfxPools].
Definition G_PG : list ident := [RGN._gDisplayListHead; game_init._gGfxPoolEnd].
Definition G_kept : list ident := camera._gCameraMovementFlags :: level_update._gMarioStates :: OLP._gObjectPool :: rest_globals11.
Lemma G_kept_ok : disj G_kept (G_WG ++ G_PG) = true.
Proof. vm_compute. reflexivity. Qed.

Section KEEP.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Variable bm : block.
  Variables m0 m m' : mem.
  Variable SR : block -> Z -> Prop.
  Variable JZ : mem -> Prop.
  Variable ND : block -> ptrofs -> Prop.
  Definition no_static (b : block) : Prop := forall g, In g (G_WG ++ G_PG) -> Genv.find_symbol ge g <> Some b.
  (* the bytes the ten other node types write (SR) are off the cells of rest_cells; an object's throwMatrix is a node's *)
  Record SOff : Prop := {
    s_val : forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m0 b;
    s_bm : Genv.find_symbol ge level_update._gMarioStates = Some bm;
    s_nb : Ple (Mem.nextblock m0) (Mem.nextblock m);
    s_glob : forall g b z, In g G_kept -> g <> OLP._gObjectPool -> Genv.find_symbol ge g = Some b -> ~ SR b z;
    s_slot : forall pool k a b i, Genv.find_symbol ge OLP._gObjectPool = Some pool -> In (a, b) ((400, 404) :: HoldRest.slot_cells) ->
      k * 608 + a <= i < k * 608 + b -> ~ SR pool i;
    s_thr : forall pool k, Genv.find_symbol ge OLP._gObjectPool = Some pool ->
      (exists o, ND pool o /\ tagv m0 pool o 24 /\ at_ o O_THR = k * 608 + 80) \/ (forall i, k * 608 + 80 <= i < k * 608 + 84 -> ~ SR pool i);
    s_cam : forall bg b o, Genv.find_symbol ge camera._gCamera = Some bg -> Mem.load Mint32 m bg 0 = Some (Vptr b o) ->
      Mem.valid_block m0 b /\ no_static b /\ ~ SR b (Ptrofs.unsigned o + 48);
    s_surf : forall P no so, ObjWorld.gcell ge surface_load._sSurfaceNodePool Mint32 (Vptr P no) m ->
      ObjWorld.gcell ge surface_load._sSurfacePool Mint32 (Vptr P so) m ->
      Mem.valid_block m0 P /\ no_static P /\ (forall ch z i, ObjWorld.pool_rng no so ch z -> z <= i < z + size_chunk ch -> ~ SR P i) }.
  Hypothesis HO : SOff.
  Hypothesis HR : RG lp G_WP G_WG G_PG m0 SR JZ ND m m'.

  Lemma ld_eq : forall ch b z, Mem.valid_block m0 b -> no_static b -> (forall i, z <= i < z + size_chunk ch -> ~ SR b i) ->
    Mem.load ch m' b z = Mem.load ch m b z.
  Proof.
    intros ch b z V N S. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj2 (proj1 HR))).
    - unfold Mem.valid_block in *. exact (Plt_Ple_trans _ _ _ V (s_nb HO)).
    - intros i Hi. split; [ exact V | split; [ | exact (S i Hi) ] ]. split.
      + intros [ (g & G & E) | F ]; [ exact (N g (in_or_app _ _ _ (or_introl G)) E) | exact (F V) ].
      + intros (g & G & E). exact (N g (in_or_app _ _ _ (or_intror G)) E).
  Qed.
  Lemma kept_ns : forall g b, In g G_kept -> Genv.find_symbol ge g = Some b -> no_static b.
  Proof. intros g b G S g' G' S'. exact (disj_ne lp _ _ _ _ _ G_kept_ok G G' S S'). Qed.
  Lemma glob_ld : forall g b ch z, In g G_kept -> g <> OLP._gObjectPool -> Genv.find_symbol ge g = Some b -> Mem.load ch m' b z = Mem.load ch m b z.
  Proof. intros g b ch z G N S. apply ld_eq; [ exact (s_val HO _ _ S) | exact (kept_ns _ _ G S) | intros i _; exact (s_glob HO _ _ _ G N S) ]. Qed.
  Lemma rest_np : forall id, In id rest_globals11 -> id <> OLP._gObjectPool.
  Proof. intros id I ->. cbn [rest_globals11 In] in I. repeat (destruct I as [ I | I ]; [ discriminate I | ]). exact I. Qed.

  Theorem scene_rest_cells : rest_cells11 lp bm m m'.
  Proof.
    assert (BM : forall ch z, Mem.load ch m' bm z = Mem.load ch m bm z)
      by (intros ch z; exact (glob_ld _ _ _ _ (or_intror (or_introl eq_refl)) ltac:(discriminate) (s_bm HO))).
    assert (PL : forall pool, Genv.find_symbol ge OLP._gObjectPool = Some pool -> Mem.valid_block m0 pool /\ no_static pool)
      by (intros pool S; split; [ exact (s_val HO _ _ S) | exact (kept_ns _ _ (or_intror (or_intror (or_introl eq_refl))) S) ]).
    constructor; try (apply BM).
    - intros id b I S ch z. exact (glob_ld _ _ _ _ (or_intror (or_intror (or_intror I))) (rest_np _ I) S).
    - intros bg b o S L. destruct (s_cam HO _ _ _ S L) as (V & N & X). apply (ld_eq _ _ _ V N).
      intros i Hi. cbn in Hi. replace i with (Ptrofs.unsigned o + 48) by lia. exact X.
    - intros pool S ch k d a b I A B. destruct (PL _ S) as (V & N). apply (ld_eq _ _ _ V N).
      intros i Hi. apply (s_slot HO pool k a b i S (or_intror I)). lia.
    - intros pool S k. destruct (PL _ S) as (V & N). apply (ld_eq _ _ _ V N).
      intros i Hi. cbn [size_chunk] in Hi. apply (s_slot HO pool k 400 404 i S (or_introl eq_refl)). lia.
    - intros pool S k. destruct (s_thr HO pool k S) as [ (o & Nd & T & E) | F ].
      + rewrite <- E. exact (proj2 HR pool o Nd T).
      + left. destruct (PL _ S) as (V & N). apply (ld_eq _ _ _ V N). intros i Hi. cbn [size_chunk] in Hi. apply F. lia.
    - intros P no so A B ch z Z. destruct (s_surf HO _ _ _ A B) as (V & N & S). apply (ld_eq _ _ _ V N).
      intros i Hi. exact (S ch z i Z Hi).
    - intros (bpe & bg & o & S1 & S2 & _). destruct HR as ((I & _) & _).
      destruct (i_pg _ _ _ _ _ _ _ I game_init._gGfxPoolEnd bpe ltac:(right; left; reflexivity) S1) as (v & Lv & g & b & o' & G & S & ->).
      destruct G as [ <- | [] ]. exists bpe, b, o'. split; [ exact S1 | split; [ exact S | exact Lv ] ].
    - intros b S f L. exists f. split; [ | reflexivity ].
      rewrite <- L. exact (glob_ld _ _ _ _ (or_introl eq_refl) ltac:(discriminate) S).
  Qed.
End KEEP.

(* one call of the sibling walk, from the clause (Graph) to rest_cells.  Hlf holds G_LF's contracts *)
Theorem scene_call : forall lp bm m0 m m' SR JZ ND b fd v t res,
  (forall id co, (prog_comp_env RGN.prog) ! id = Some co -> (genv_cenv (lp_ge lp)) ! id = Some co) ->
  (forall id r, In (id, r) G_GT -> exists b, Genv.find_symbol (lp_ge lp) id = Some b /\ Genv.find_funct (lp_ge lp) (Vptr b Ptrofs.zero) = Some (Internal (g_f r))) ->
  Graph lp G_WG G_PG m0 SR ND -> SOff lp bm m0 m SR ND ->
  (forall m m', Mem.unchanged_on (R lp G_WG G_PG m0) m m' -> JZ m -> JZ m') ->
  (forall b o m m', ND b o -> tagv m0 b o 24 -> Mem.store Mint32 m b (at_ o O_THR) (Vint Int.zero) = Some m' -> JZ m -> JZ m') ->
  (forall fid cs g b fd m vs t m' v, In (fid, (cs, g)) G_LF -> Genv.find_symbol (lp_ge lp) fid = Some b ->
    Genv.find_funct (lp_ge lp) (Vptr b Ptrofs.zero) = Some fd -> Inv lp G_WP G_PG [] m0 (JX m0 JZ ND) m -> Forall2 (clv lp G_WG m0 ND) cs vs ->
    eval_funcall function_entry2 (lp_ge lp) m fd vs t m' v -> RG lp G_WP G_WG G_PG m0 SR JZ ND m m' /\ (g = true -> HPv lp G_WG m0 v)) ->
  Genv.find_symbol (lp_ge lp) RGN._geo_process_node_and_siblings = Some b -> Genv.find_funct (lp_ge lp) (Vptr b Ptrofs.zero) = Some fd ->
  NDv ND v -> Inv lp G_WP G_PG [] m0 (JX m0 JZ ND) m -> eval_funcall function_entry2 (lp_ge lp) m fd [v] t m' res ->
  RG lp G_WP G_WG G_PG m0 SR JZ ND m m' /\ rest_cells11 lp bm m m'.
Proof.
  intros lp bm m0 m m' SR JZ ND b fd v t res Hcs Hres HG HO Hz Ht Hlf S F N I E.
  assert (R1 : RG lp G_WP G_WG G_PG m0 SR JZ ND m m').
  { eapply graph_call with (GT := G_GT) (LF := G_LF) (FO := G_FO); try eassumption; try reflexivity.
    - exact (s_val _ _ _ _ _ _ HO).
    - intros St f z co d bf In1 C D. pose proof G_FO_ok as K. rewrite forallb_forall in K. specialize (K _ In1). cbn [fst snd] in K.
      pose proof (WpKit.fo1_lift _ _ _ _ _ _ K Hcs C) as X. rewrite X in D. injection D as <- <-. split; reflexivity.
    - left. reflexivity. }
  split; [ exact R1 | exact (scene_rest_cells _ _ _ _ _ _ _ _ HO R1) ].
Qed.

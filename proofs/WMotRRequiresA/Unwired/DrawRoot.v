(* ======================================================================= *)
(* DrawRoot.v (unwired, docs/drawing-plan.md step 7) -- the body of          *)
(* geo_process_root, cut at its calls to the main pool (root_shape):         *)
(*   ROOT_A   the viewport and the heap (DrawHeap.init_ok)                   *)
(*   ROOT_B   matrices, display list commands and the scene walk; run here   *)
(*            by DrawGraph.run_g from the memory in which the heap exists    *)
(*   ROOT_C   the debug text and main_pool_free, which has no execution      *)
(*            (DrawHeap.free_stuck), so nothing here speaks of a call of    *)
(*            geo_process_root: that would hold of no frame                  *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require rendering_graph_node.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk DrawGraph DrawScene DrawLeaf.
From SM64.Proofs.WMotRRequiresA Require WpKit.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

Fixpoint spine (n : nat) (s : statement) : list statement * statement :=
  match n, s with S k, Ssequence a b => let (l, z) := spine k b in (a :: l, z) | _, _ => ([], s) end.
Definition seqs (l : list statement) (z : statement) : statement := fold_right Ssequence z l.
Definition root_in : statement := match fn_body RGN.f_geo_process_root with Ssequence _ (Sifthenelse _ a _) => a | s => s end.
Definition ROOT_A : list statement := Eval lazy in firstn 2 (fst (spine 16 root_in)).
Definition ROOT_B : list statement := Eval lazy in skipn 2 (fst (spine 16 root_in)).
Definition ROOT_C : statement := Eval lazy in snd (spine 16 root_in).
Lemma root_shape : root_in = seqs ROOT_A (seqs ROOT_B ROOT_C). Proof. vm_compute. reflexivity. Qed.
Lemma root_cut : exists dbg x ty ty', ROOT_C = Ssequence dbg (Ssequence (Sset x (Evar RGN._gDisplayListHeap ty))
  (Scall None (Evar RGN._main_pool_free ty') [Etempvar x ty])).
Proof. eexists _, _, _, _. reflexivity. Qed.
(* gShowDebugText is FALSE in every frame: main.c starts it so, and its only store in the game's C is in
   main.c's handle_debug_key_sequences, which nothing calls.  (FfWorld.env_w already has the clause.) *)

Definition R_FO : list (ident * ident * Z) := (RGN._GraphNodeRoot, RGN._node, 0) :: G_FO.
Lemma R_FO_ok : forallb (fun p => WpKit.fo1 (prog_comp_env RGN.prog) (fst (fst p)) (snd (fst p)) (snd p)) R_FO = true.
Proof. vm_compute. reflexivity. Qed.
Definition R_LF : list (ident * (list cls * bool)) := [
  (RGN._geo_process_node_and_siblings, ([CNode], false)); (RGN._alloc_display_list, ([CAny], true)); (RGN._mtxf_to_mtx, ([CGood; CAny], false));
  (RGN._vec3s_set, ([CGood; CAny; CAny; CAny], false)); (RGN._mtxf_identity, ([CGood], false));
  (RGN._clear_framebuffer, ([CAny], false)); (RGN._make_viewport_clip_rect, ([CAny], false))].
(* the leaves among them; the walk is DrawNode.walk_scene *)
Definition R_LF1 : list (ident * (list cls * bool)) := tl R_LF.
Lemma R_LF1_ok : forallb l_ok R_LF1 = true. Proof. vm_compute. reflexivity. Qed.
(* R_LF1's contracts, from the bodies *)
Definition root_leaves := fun lp Hres Hsqrt m0 Hglob => leaf_ok_g lp Hres Hsqrt m0 Hglob R_LF1 R_LF1_ok.

Definition R_gd : list ident := [RGN._viewport; RGN._initialMatrix; RGN._t'4; RGN.__g; RGN.__g__1; RGN._t'5; RGN._t'6].
(* every other temp: nothing is known of its block *)
Definition R_fl : list ident := Eval vm_compute in filter (fun x => negb (mem_id x R_gd)) (map fst (fn_params RGN.f_geo_process_root) ++ map fst (fn_temps RGN.f_geo_process_root)).
Definition R_sl : list ident := [RGN._t'5; RGN._t'6].
Definition R_nd : list (ident * tcl) := cl TN [RGN._node; RGN._t'14; RGN._t'15].
Definition rchk (s : statement) : bool := chk G_WG G_PG R_FO [] R_LF G_TG [RGN._filler] R_fl R_sl R_nd RGN._node None false None None s.
Lemma root_b_chk : rchk (seqs ROOT_B Sskip) = true. Proof. vm_compute. reflexivity. Qed.
Lemma root_b_nb : forallb nb ROOT_B = true. Proof. vm_compute. reflexivity. Qed.

Lemma seqs_cut : forall lp e z l le m t le' m' out, exec_stmt function_entry2 (lp_ge lp) e le m (seqs l z) t le' m' out -> forallb nb l = true ->
  exists t1 le1 m1 t2, exec_stmt function_entry2 (lp_ge lp) e le m (seqs l Sskip) t1 le1 m1 Out_normal /\ exec_stmt function_entry2 (lp_ge lp) e le1 m1 z t2 le' m' out.
Proof.
  intros lp e z l. induction l as [ | a l IH ]; intros le m t le' m' out X B.
  - exists E0, le, m, t. split; [ constructor | exact X ].
  - cbn [forallb] in B. apply andb_prop in B as (Ba & Bl). change (seqs (a :: l) z) with (Ssequence a (seqs l z)) in X. inv X.
    + match goal with X1 : exec_stmt _ _ _ _ _ a _ _ _ _, X2 : exec_stmt _ _ _ _ _ (seqs l z) _ _ _ _ |- _ =>
        destruct (IH _ _ _ _ _ _ X2 Bl) as (ta & lea & ma & tb & Y1 & Y2); eexists _, lea, ma, tb; split; [ eapply exec_Sseq_1; [ exact X1 | exact Y1 ] | exact Y2 ] end.
    + match goal with X1 : exec_stmt _ _ _ _ _ a _ _ _ ?o, N : ?o <> Out_normal |- _ => exfalso; apply N; eapply nb_normal; [ exact X1 | exact Ba ] end.
Qed.

Section ROOT.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  (* m0: the memory in which the heap exists and gDisplayListHeap names it *)
  Variable m0 : mem.
  Variable SR : block -> Z -> Prop.
  Variable JZ : mem -> Prop.
  Variable ND : block -> ptrofs -> Prop.
  Hypothesis HG : Graph lp G_WG G_PG G_CB m0 SR ND.
  Hypothesis Hto : Tgo lp G_WG G_PG G_TG m0 SR ND.
  Hypothesis Htk : Tgk lp G_TG m0 JZ ND.
  Hypothesis Hglob : forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m0 b.
  Hypothesis Hjz : forall m m', Mem.unchanged_on (fun b i => R lp G_WG G_PG m0 b i /\ ~ Wr m0 ND b i) m m' -> JZ m -> JZ m'.
  Hypothesis Hce : forall id co, (prog_comp_env RGN.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  (* the first row is DrawNode.walk_scene, the others root_leaves *)
  Hypothesis Hlf : Lf lp m0 SR JZ ND R_LF.

  Hypothesis HCB : Cb lp m0 SR JZ ND G_CB.

  Theorem root_b : forall e le m t le' m' out pb po, FW.Env lp G_WG m0 [RGN._filler] e -> ST lp G_WP G_WG m0 ND R_fl R_sl R_nd RGN._node None pb po le ->
    Inv lp G_WP G_PG [] m0 (JX m0 JZ ND) m -> exec_stmt function_entry2 ge e le m (seqs ROOT_B ROOT_C) t le' m' out ->
    exists le1 m1 t1, RG lp G_WP G_WG G_PG m0 SR JZ ND m m1 /\ ST lp G_WP G_WG m0 ND R_fl R_sl R_nd RGN._node None pb po le1 /\
      exec_stmt function_entry2 ge e le1 m1 ROOT_C t1 le' m' out.
  Proof.
    intros e le m t le' m' out pb po HE HS HI X. destruct (seqs_cut _ _ _ _ _ _ _ _ _ _ X root_b_nb) as (t1 & le1 & m1 & t2 & X1 & X2).
    exists le1, m1, t2. pose proof root_b_chk as C. unfold rchk in C.
    assert (K : SR_ lp G_WP G_WG G_PG R_FO m0 SR JZ ND R_fl R_sl R_nd RGN._node None false pb po (seqs ROOT_B Sskip) m le1 m1).
    { eapply (proj1 (run_g lp G_WP G_WG G_PG R_FO [] R_LF G_TG G_CB m0 SR JZ ND HG Hto Htk Hglob eq_refl eq_refl Hjz
        ltac:(intros St f z co d bf In1 Co D; pose proof R_FO_ok as K; rewrite forallb_forall in K; specialize (K _ In1); cbn [fst snd] in K;
              pose proof (WpKit.fo1_lift _ _ _ _ _ _ K Hce Co) as Y; rewrite Y in D; injection D as <- <-; split; reflexivity)
        eq_refl ltac:(intros ? ? []) Hlf HCB)); try eassumption; [ exact I | exact I | discriminate ]. }
    destruct K as [ K1 K2 _ _ ]. split; [ exact (rge_rg _ _ _ _ _ _ _ _ None _ _ K1 I) | split; [ exact K2 | exact X2 ] ].
  Qed.
End ROOT.

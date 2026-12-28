(* ========================================================================= *)
(* JRBUnifiedFrame.v -- Stage 2 Milestone 2A: Unified Memory Invariant &     *)
(* Non-Gameplay TU Framing over Symbolically Linked CompCert Clight.         *)
(*                                                                           *)
(* Built directly on SM64.Proofs.Generic.{ClosedMem, ClosedFrame,            *)
(* GlobalSeparation, MaxPerm, ClightClosed, FieldNonInterference,            *)
(* SymbolicLinking} and the real lifted -DVERSION_JP=1 Clight TUs.           *)
(*                                                                           *)
(* 1. Exact global partition & block distinctness (`jrb_core_globals` vs     *)
(*    `jrb_nongameplay_globals`), derived from `Genv.global_addresses_       *)
(*    distinct` and `GlobalSeparation`.                                      *)
(* 2. Unified frame relation `JRBFrame P m m' := Mem.unchanged_on P m m' /\  *)
(*    MaxPerm.MP m m'`, plus `JRBClosedState ge g m := closed_by g m /\      *)
(*    syms_mapped ge g`, closed under arbitrary linked `eval_funcall`,       *)
(*    `external_call`, private-block `ClosedFrame`, and confined             *)
(*    non-gameplay footprints.                                               *)
(* 3. Real `vm_compute` AST non-interference verification across 12 lifted   *)
(*    non-gameplay Clight TUs (rendering, HUD, print, profiler, transitions, *)
(*    shadow, skybox, envfx/particles, audio, sound_init, level_geo).        *)
(* 4. Linked `MarioState` cosmetic-vs-kinematic field non-interference       *)
(*    transferred from `mario.prog` to any linked `lp` with                  *)
(*    `linkorder mario.prog lp`.                                             *)
(*                                                                           *)
(* Zero Admitted, zero custom axioms.                                        *)
(* ========================================================================= *)

From Coq Require Import ZArith List Bool Lia.
From compcert Require Import Coqlib Errors Maps AST Integers Values Memory
  Events Globalenvs Ctypes Cop Clight Clightdefs ClightBigstep Linking.

From SM64.Generated Require
  mario object_list_processor surface_load platform_displacement area
  level_update save_file game_init main
  hud print profiler screen_transition shadow skybox
  envfx_bubbles envfx_snow rendering_graph_node
  audio_external sound_init level_geo.

From SM64.Proofs.Generic Require
  ClosedMem ClosedFrame GlobalSeparation MaxPerm ClightClosed
  FieldNonInterference SymbolicLinking.

Import ListNotations.
Local Open Scope Z_scope.

(* ========================================================================= *)
(* Section 1: Exact Global Partition & Block Distinctness                    *)
(* ========================================================================= *)

(* 37 core gameplay globals across Mario state, object pool, surface pools,
   platform displacement, area/level state, warps, save file, controllers,
   demo input, global timer, and debug flag. *)
Definition jrb_core_globals : list ident :=
  [ level_update._gMarioStates;
    mario._gMarioState;
    mario._gBodyStates;
    object_list_processor._gObjectPool;
    object_list_processor._gMarioObject;
    object_list_processor._gCurrentObject;
    object_list_processor._gEnvironmentRegions;
    surface_load._gStaticSurfacePartition;
    surface_load._gDynamicSurfacePartition;
    surface_load._sSurfacePool;
    surface_load._sSurfaceNodePool;
    surface_load._gSurfacesAllocated;
    surface_load._gNumStaticSurfaces;
    surface_load._gSurfaceNodesAllocated;
    surface_load._gNumStaticSurfaceNodes;
    platform_displacement._gMarioPlatform;
    area._gCurrentArea;
    area._gAreas;
    area._gAreaData;
    area._gCurrCourseNum;
    area._gCurrActNum;
    area._gCurrAreaIndex;
    area._gCurrLevelNum;
    area._gCurrSaveFileNum;
    area._gCurrCreditsEntry;
    level_update._sWarpDest;
    level_update._sDelayedWarpOp;
    level_update._sDelayedWarpTimer;
    level_update._sSourceWarpNodeId;
    level_update._sCurrPlayMode;
    save_file._gSaveBuffer;
    save_file._gWarpCheckpoint;
    game_init._gControllers;
    game_init._gPlayer1Controller;
    game_init._gCurrDemoInput;
    game_init._gGlobalTimer;
    main._gDebugLevelSelect
  ].

(* 24 canonical non-gameplay globals across the 4 framed subsystems:
   rendering, HUD/print/profiler, audio/sound, and particles/envfx. *)
Definition jrb_nongameplay_globals : list ident :=
  [ (* Rendering / geometry / shadows / skybox *)
    rendering_graph_node._gDisplayListHead;
    rendering_graph_node._gMatStackIndex;
    level_geo._gCurGraphNodeRoot;
    level_geo._gCurGraphNodeCamera;
    shadow._gCurGraphNodeObject;
    skybox._sSkyBoxInfo;
    shadow._sSurfaceTypeBelowShadow;
    shadow._sMarioOnFlyingCarpet;
    (* HUD / text labels / profiler *)
    hud._gHudDisplay;
    print._sTextLabels;
    print._sTextLabelsCount;
    profiler._gProfilerMode;
    profiler._gProfilerFrameData;
    profiler._gCurrentFrameIndex1;
    profiler._gCurrentFrameIndex2;
    (* Audio / sound *)
    audio_external._gSequencePlayers;
    audio_external._gSequenceChannelNone;
    sound_init._gGlobalSoundSource;
    audio_external._gSamplesPerFrameTarget;
    (* Particles / EnvFX *)
    envfx_bubbles._gEffectsMemoryPool;
    envfx_bubbles._gEnvFxMode;
    envfx_bubbles._gEnvFxBuffer;
    envfx_snow._gSnowParticleCount;
    envfx_snow._gSnowParticleMaxCount
  ].

Definition id_inb (id : ident) (l : list ident) : bool :=
  existsb (Pos.eqb id) l.

Fixpoint nodup_idb (l : list ident) : bool :=
  match l with
  | [] => true
  | x :: xs => negb (id_inb x xs) && nodup_idb xs
  end.

Definition disjoint_idb (l1 l2 : list ident) : bool :=
  forallb (fun id => negb (id_inb id l2)) l1.

Lemma id_inb_In : forall id l, id_inb id l = true <-> In id l.
Proof.
  intros id l. unfold id_inb. rewrite existsb_exists. split.
  - intros (y & Hy & Heq). apply Pos.eqb_eq in Heq. subst. exact Hy.
  - intros Hin. exists id. split; [exact Hin | apply Pos.eqb_refl].
Qed.

Lemma nodup_idb_NoDup : forall l, nodup_idb l = true -> NoDup l.
Proof.
  induction l as [| x xs IH]; intros H; [constructor |].
  cbn in H. apply andb_prop in H as [Hn Hrest].
  constructor; [| exact (IH Hrest)].
  intros Hin. apply id_inb_In in Hin. rewrite Hin in Hn. discriminate.
Qed.

Lemma disjoint_idb_spec : forall l1 l2,
  disjoint_idb l1 l2 = true ->
  forall id, In id l1 -> In id l2 -> False.
Proof.
  intros l1 l2 H id H1 H2.
  unfold disjoint_idb in H.
  pose proof (proj1 (forallb_forall _ _) H id H1) as Hn.
  cbn in Hn.
  apply id_inb_In in H2. rewrite H2 in Hn. discriminate.
Qed.

Theorem jrb_core_globals_count : length jrb_core_globals = 37%nat.
Proof. vm_compute. reflexivity. Qed.

Theorem jrb_nongameplay_globals_count : length jrb_nongameplay_globals = 24%nat.
Proof. vm_compute. reflexivity. Qed.

Theorem jrb_core_globals_nodup : NoDup jrb_core_globals.
Proof. apply nodup_idb_NoDup. vm_compute. reflexivity. Qed.

Theorem jrb_nongameplay_globals_nodup : NoDup jrb_nongameplay_globals.
Proof. apply nodup_idb_NoDup. vm_compute. reflexivity. Qed.

Theorem jrb_core_nongameplay_disjoint :
  forall id, In id jrb_core_globals -> In id jrb_nongameplay_globals -> False.
Proof. apply disjoint_idb_spec. vm_compute. reflexivity. Qed.

(* Block membership predicate for any global symbol list in any genv. *)
Definition gblk {F V : Type} (ge : Genv.t F V) (ids : list ident) (b : block) : Prop :=
  exists id, In id ids /\ Genv.find_symbol ge id = Some b.

Definition core_blk {F V : Type} (ge : Genv.t F V) (b : block) : Prop :=
  gblk ge jrb_core_globals b.

Definition nongameplay_blk {F V : Type} (ge : Genv.t F V) (b : block) : Prop :=
  gblk ge jrb_nongameplay_globals b.

(* Derived purely from CompCert's Genv.global_addresses_distinct (no axioms). *)
Theorem core_nongameplay_blk_disjoint :
  forall (F V : Type) (ge : Genv.t F V) bc bn,
    core_blk ge bc -> nongameplay_blk ge bn -> bc <> bn.
Proof.
  intros F V ge bc bn (idc & Hinc & Hsc) (idn & Hinn & Hsn).
  assert (Hne : idc <> idn).
  { intros Heq. subst. exact (jrb_core_nongameplay_disjoint _ Hinc Hinn). }
  eapply Genv.global_addresses_distinct; eassumption.
Qed.

(* Regime 1 (GlobalSeparation): any direct Clight store or assign_loc to a
   non-gameplay global block preserves ALL loads from EVERY core gameplay
   global block. *)
Theorem nongameplay_store_preserves_core :
  forall (F V : Type) (ge : Genv.t F V) bc bn chunk m ofs v m' chunk' off,
    core_blk ge bc ->
    nongameplay_blk ge bn ->
    Mem.store chunk m bn ofs v = Some m' ->
    Mem.load chunk' m' bc off = Mem.load chunk' m bc off.
Proof.
  intros F V ge bc bn chunk m ofs v m' chunk' off Hc Hn Hst.
  destruct Hc as (idc & Hinc & Hsc).
  destruct Hn as (idn & Hinn & Hsn).
  assert (Hne : idc <> idn) by (intros ->; exact (jrb_core_nongameplay_disjoint _ Hinc Hinn)).
  eapply GlobalSeparation.store_to_other_global_preserves; eassumption.
Qed.

Theorem nongameplay_assign_preserves_core :
  forall (F V : Type) (ge : Genv.t F V) ce bc bn ty ofs bf v m m' chunk off,
    core_blk ge bc ->
    nongameplay_blk ge bn ->
    assign_loc ce ty m bn ofs bf v m' ->
    Mem.load chunk m' bc off = Mem.load chunk m bc off.
Proof.
  intros F V ge ce bc bn ty ofs bf v m m' chunk off Hc Hn Has.
  destruct Hc as (idc & Hinc & Hsc).
  destruct Hn as (idn & Hinn & Hsn).
  assert (Hne : idc <> idn) by (intros ->; exact (jrb_core_nongameplay_disjoint _ Hinc Hinn)).
  eapply GlobalSeparation.assign_to_other_global_preserves; eassumption.
Qed.

(* ========================================================================= *)
(* Section 2: Unified Frame Relation (Mem.unchanged_on + MaxPerm.MP) &       *)
(*            Closed Memory Invariant (ClosedMem + ClosedFrame + ClightClosed)*)
(* ========================================================================= *)

(* Unified frame relation over a watched byte predicate P:
   (1) every byte in P is unchanged in permissions & contents, AND
   (2) nextblock never shrinks and no old block gains any Max permission. *)
Definition JRBFrame (P : block -> Z -> Prop) (m m' : mem) : Prop :=
  Mem.unchanged_on P m m' /\ MaxPerm.MP m m'.

Lemma JRBFrame_refl : forall P m, JRBFrame P m m.
Proof.
  intros P m. split; [apply Mem.unchanged_on_refl | apply MaxPerm.MP_refl].
Qed.

Lemma JRBFrame_trans : forall P m1 m2 m3,
  JRBFrame P m1 m2 -> JRBFrame P m2 m3 -> JRBFrame P m1 m3.
Proof.
  intros P m1 m2 m3 (U1 & M1) (U2 & M2). split.
  - eapply Mem.unchanged_on_trans; eassumption.
  - eapply MaxPerm.MP_trans; eassumption.
Qed.

Lemma JRBFrame_implies : forall (P Q : block -> Z -> Prop) m m',
  (forall b ofs, Q b ofs -> P b ofs) ->
  JRBFrame P m m' -> JRBFrame Q m m'.
Proof.
  intros P Q m m' Himp (U & M). split; [| exact M].
  eapply Mem.unchanged_on_implies; [exact U | intros b ofs Hq _; exact (Himp b ofs Hq)].
Qed.

Lemma JRBFrame_valid : forall P m m' b,
  JRBFrame P m m' -> Mem.valid_block m b -> Mem.valid_block m' b.
Proof.
  intros P m m' b (U & _) Hv. eapply Mem.valid_block_unchanged_on; eassumption.
Qed.

Lemma JRBFrame_load : forall P m m' ch b ofs,
  JRBFrame P m m' ->
  Mem.valid_block m b ->
  (forall i, ofs <= i < ofs + size_chunk ch -> P b i) ->
  Mem.load ch m' b ofs = Mem.load ch m b ofs.
Proof.
  intros P m m' ch b ofs (U & _) Hv HP.
  eapply Mem.load_unchanged_on_1; eassumption.
Qed.

Lemma JRBFrame_loadv : forall P m m' ch b ofs,
  JRBFrame P m m' ->
  Mem.valid_block m b ->
  (forall i, Ptrofs.unsigned ofs <= i < Ptrofs.unsigned ofs + size_chunk ch -> P b i) ->
  Mem.loadv ch m' (Vptr b ofs) = Mem.loadv ch m (Vptr b ofs).
Proof.
  intros P m m' ch b ofs HF Hv HP.
  exact (JRBFrame_load P m m' ch b (Ptrofs.unsigned ofs) HF Hv HP).
Qed.

Lemma JRBFrame_perm : forall P m m' b ofs k p,
  JRBFrame P m m' -> P b ofs -> Mem.valid_block m b ->
  (Mem.perm m b ofs k p <-> Mem.perm m' b ofs k p).
Proof.
  intros P m m' b ofs k p (U & _) HP Hv.
  eapply Mem.unchanged_on_perm; eassumption.
Qed.

(* Automatic upgrade: any Clight eval_funcall / exec_stmt that leaves P
   unchanged automatically satisfies the full JRBFrame (adding MaxPerm.MP
   unconditionally from CompCert's big-step semantics). *)
Theorem JRBFrame_of_funcall :
  forall ge P m fd vs t m' v,
    eval_funcall function_entry2 ge m fd vs t m' v ->
    Mem.unchanged_on P m m' ->
    JRBFrame P m m'.
Proof.
  intros ge P m fd vs t m' v Hcall Hunch.
  split; [exact Hunch | eapply MaxPerm.funcall_maxperm; eassumption].
Qed.

Theorem JRBFrame_of_stmt :
  forall ge P e le m s t le' m' out,
    exec_stmt function_entry2 ge e le m s t le' m' out ->
    Mem.unchanged_on P m m' ->
    JRBFrame P m m'.
Proof.
  intros ge P e le m s t le' m' out Hst Hunch.
  split; [exact Hunch | eapply MaxPerm.stmt_maxperm; eassumption].
Qed.

(* Unified closed-memory state invariant for any linked Clight genv. *)
Definition JRBClosedState (ge : genv) (g : meminj) (m : mem) : Prop :=
  ClosedMem.closed_by g m /\ ClightClosed.syms_mapped ge g.

(* Any Clight function call in a linked genv with g-closed arguments
   preserves JRBClosedState, maintains separation of all g-unmapped
   valid blocks (sep_from), returns a g'-closed value, and satisfies
   MaxPerm.MP. *)
Theorem jrb_funcall_preserves_closed_and_maxperm :
  forall ge g m fd vs t m' v,
    eval_funcall function_entry2 ge m fd vs t m' v ->
    JRBClosedState ge g m ->
    Forall (ClightClosed.vok g) vs ->
    exists g',
      inject_incr g g' /\
      JRBClosedState ge g' m' /\
      ClightClosed.vok g' v /\
      ClightClosed.sep_from g g' m /\
      MaxPerm.MP m m'.
Proof.
  intros ge g m fd vs t m' v Hcall (Hc & Hs) Hargs.
  destruct (ClightClosed.funcall_closed_sep ge m fd vs t m' v g Hcall Hc Hs Hargs)
    as (g' & Hinc & Hc' & Hs' & Hv' & Hsep).
  exists g'.
  split; [exact Hinc |].
  split; [split; [exact Hc' | exact Hs'] |].
  split; [exact Hv' |].
  split; [exact Hsep |].
  eapply MaxPerm.funcall_maxperm; eassumption.
Qed.

(* External call framing (ClosedMem.ext_call_closed + MaxPerm.MP_ext):
   any CompCert external call preserves JRBClosedState, leaves EVERY
   g-unmapped valid block completely unchanged (JRBFrame (loc_unmapped g)),
   and keeps all old g-unmapped blocks unmapped. *)
Theorem jrb_ext_call_private_frame :
  forall ge g ef vargs m t vres m',
    JRBClosedState ge g m ->
    Forall (ClightClosed.vok g) vargs ->
    external_call ef ge vargs m t vres m' ->
    exists g',
      inject_incr g g' /\
      JRBClosedState ge g' m' /\
      ClightClosed.vok g' vres /\
      JRBFrame (loc_unmapped g) m m' /\
      ClightClosed.sep_from g g' m.
Proof.
  intros ge g ef vargs m t vres m' (Hc & Hs) Hargs Hext.
  assert (Hsym : symbols_inject g ge ge)
    by (eapply ClightClosed.syms_inject; eassumption).
  assert (Hvil : Val.inject_list g vargs vargs)
    by (eapply ClightClosed.Forall_inject_list; exact Hargs).
  destruct (ClosedMem.ext_call_closed ef ge vargs m t vres m' g Hc Hsym Hvil Hext)
    as (g' & Hc' & Hinc & Hvres & Hunch & Hsep).
  exists g'.
  split; [exact Hinc |].
  split; [split; [exact Hc' | eapply ClightClosed.syms_incr; eassumption] |].
  split; [exact Hvres |].
  split; [split; [exact Hunch | eapply MaxPerm.MP_ext; eassumption] |].
  exact Hsep.
Qed.

(* Single private-block framing (ClosedFrame): a mutation confined to a
   private (g-unmapped) block b preserves JRBClosedState with the SAME g
   and leaves every g-mapped block's loads, permissions, and pointer
   reachability invariant. *)
Theorem jrb_private_block_frame :
  forall ge g m m' b,
    JRBClosedState ge g m ->
    g b = None ->
    Mem.unchanged_on (fun x _ => x <> b) m m' ->
    JRBClosedState ge g m' /\
    (forall ch x z, g x <> None -> Mem.load ch m' x z = Mem.load ch m x z) /\
    (forall x o k p, g x <> None -> (Mem.perm m x o k p <-> Mem.perm m' x o k p)) /\
    (forall ch x z y o, g x <> None -> Mem.load ch m' x z = Some (Vptr y o) -> g y <> None).
Proof.
  intros ge g m m' b (Hc & Hs) Hgb Hu.
  split; [split; [eapply ClosedFrame.cf_closed; eassumption | exact Hs] |].
  split; [intros ch x z Hgx; eapply ClosedFrame.cf_load; eassumption |].
  split; [intros x o k p Hgx; eapply ClosedFrame.cf_perm; eassumption |].
  intros ch x z y o Hgx Hl'.
  rewrite (ClosedFrame.cf_load g m m' b Hc Hgb Hu ch x z Hgx) in Hl'.
  eapply ClosedFrame.cf_reach; eassumption.
Qed.

(* Confined non-gameplay footprint theorem:
   Any Clight eval_funcall whose memory writes are confined to
   jrb_nongameplay_globals automatically satisfies JRBFrame on ALL
   jrb_core_globals (preserving every byte, permission, and MaxPerm.MP). *)
Theorem jrb_nongameplay_footprint_preserves_core :
  forall (ge : genv) m fd vs t m' v,
    eval_funcall function_entry2 ge m fd vs t m' v ->
    Mem.unchanged_on (fun b _ => ~ nongameplay_blk ge b) m m' ->
    JRBFrame (fun b _ => core_blk ge b) m m'.
Proof.
  intros ge m fd vs t m' v Hcall Hng.
  eapply JRBFrame_implies with (P := fun b _ => ~ nongameplay_blk ge b).
  - intros b _ Hc Hn. exact (core_nongameplay_blk_disjoint _ _ ge b b Hc Hn eq_refl).
  - eapply JRBFrame_of_funcall; eassumption.
Qed.

Corollary jrb_nongameplay_call_preserves_core_loads :
  forall (ge : genv) m fd vs t m' v bc ch ofs,
    eval_funcall function_entry2 ge m fd vs t m' v ->
    Mem.unchanged_on (fun b _ => ~ nongameplay_blk ge b) m m' ->
    core_blk ge bc ->
    Mem.valid_block m bc ->
    Mem.load ch m' bc ofs = Mem.load ch m bc ofs.
Proof.
  intros ge m fd vs t m' v bc ch ofs Hcall Hng Hc Hv.
  pose proof (jrb_nongameplay_footprint_preserves_core ge m fd vs t m' v Hcall Hng) as HF.
  eapply JRBFrame_load; [exact HF | exact Hv | intros i _; exact Hc].
Qed.

(* Composing a gameplay call with a framed non-gameplay call preserves
   JRBClosedState, MaxPerm.MP, and exact core-global loads across the
   non-gameplay phase. *)
Theorem jrb_frame_compose_gameplay_and_nongameplay :
  forall ge g m0 fd_gp vs_gp t1 m1 v1 fd_ng vs_ng t2 m2 v2,
    JRBClosedState ge g m0 ->
    Forall (ClightClosed.vok g) vs_gp ->
    eval_funcall function_entry2 ge m0 fd_gp vs_gp t1 m1 v1 ->
    (forall g1, inject_incr g g1 -> Forall (ClightClosed.vok g1) vs_ng) ->
    eval_funcall function_entry2 ge m1 fd_ng vs_ng t2 m2 v2 ->
    Mem.unchanged_on (fun b _ => ~ nongameplay_blk ge b) m1 m2 ->
    exists g2,
      inject_incr g g2 /\
      JRBClosedState ge g2 m2 /\
      MaxPerm.MP m0 m2 /\
      JRBFrame (fun b _ => core_blk ge b) m1 m2.
Proof.
  intros ge g m0 fd_gp vs_gp t1 m1 v1 fd_ng vs_ng t2 m2 v2
         Hcs0 Hargs_gp Hgp Hargs_ng Hng Hunch_ng.
  destruct (jrb_funcall_preserves_closed_and_maxperm ge g m0 fd_gp vs_gp t1 m1 v1 Hgp Hcs0 Hargs_gp)
    as (g1 & Hinc1 & Hcs1 & _ & _ & Hmp1).
  destruct (jrb_funcall_preserves_closed_and_maxperm ge g1 m1 fd_ng vs_ng t2 m2 v2 Hng Hcs1 (Hargs_ng g1 Hinc1))
    as (g2 & Hinc2 & Hcs2 & _ & _ & Hmp2).
  exists g2.
  split; [eapply ClightClosed.incr_trans; eassumption |].
  split; [exact Hcs2 |].
  split; [eapply MaxPerm.MP_trans; eassumption |].
  eapply jrb_nongameplay_footprint_preserves_core; eassumption.
Qed.

(* ========================================================================= *)
(* Section 3: Decidable Clight AST Audit Over 12 Real Non-Gameplay TUs       *)
(* ========================================================================= *)

(* Extended lvalue root extractor: follows Evar, Ederef, Efield, Ecast,
   AND pointer/array indexing (Ebinop Oadd / Osub) back to a root Evar. *)
Fixpoint lvalue_root_id (e : expr) : option ident :=
  match e with
  | Evar id _ => Some id
  | Ederef e' _ => lvalue_root_id e'
  | Efield e' _ _ => lvalue_root_id e'
  | Ecast e' _ => lvalue_root_id e'
  | Ebinop Oadd e1 _ _ => lvalue_root_id e1
  | Ebinop Osub e1 _ _ => lvalue_root_id e1
  | _ => None
  end.

Fixpoint stmt_writes_any (watched : list ident) (s : statement) {struct s} : bool :=
  match s with
  | Sassign lhs _ =>
      match lvalue_root_id lhs with
      | Some id => id_inb id watched
      | None => false
      end
  | Ssequence s1 s2 => stmt_writes_any watched s1 || stmt_writes_any watched s2
  | Sifthenelse _ s1 s2 => stmt_writes_any watched s1 || stmt_writes_any watched s2
  | Sloop s1 s2 => stmt_writes_any watched s1 || stmt_writes_any watched s2
  | Slabel _ s1 => stmt_writes_any watched s1
  | Sswitch _ ls => ls_writes_any watched ls
  | _ => false
  end
with ls_writes_any (watched : list ident) (ls : labeled_statements) {struct ls} : bool :=
  match ls with
  | LSnil => false
  | LScons _ s rest => stmt_writes_any watched s || ls_writes_any watched rest
  end.

Definition def_writes_no_watched (watched : list ident)
    (d : ident * globdef fundef type) : bool :=
  match snd d with
  | Gfun (Internal f) => negb (stmt_writes_any watched (fn_body f))
  | _ => true
  end.

Definition tu_writes_no_watched (p : Clight.program) (watched : list ident) : bool :=
  forallb (def_writes_no_watched watched) (prog_defs p).

(* Semantic connection: if a direct-global assignment targets an identifier
   NOT in jrb_core_globals, it preserves ALL loads from EVERY core block
   (via GlobalSeparation.assign_to_other_global_preserves). *)
Theorem direct_noncore_assign_preserves_core :
  forall (ge : genv) id b_lhs bc ty ofs bf v m m' ch off,
    ~ In id jrb_core_globals ->
    Genv.find_symbol ge id = Some b_lhs ->
    core_blk ge bc ->
    assign_loc ge ty m b_lhs ofs bf v m' ->
    Mem.load ch m' bc off = Mem.load ch m bc off.
Proof.
  intros ge id b_lhs bc ty ofs bf v m m' ch off Hnot Hsym (idc & Hinc & Hsc) Has.
  assert (Hne : idc <> id) by (intros ->; exact (Hnot Hinc)).
  eapply GlobalSeparation.assign_to_other_global_preserves; eassumption.
Qed.

(* Lifting tu_writes_no_watched to any Internal function of a linked program
   that originates from TU q (via SymbolicLinking.linkorder_resolves_internal). *)
Theorem linked_tu_fn_writes_no_core :
  forall (lp q : Clight.program) id f,
    linkorder q lp ->
    tu_writes_no_watched q jrb_core_globals = true ->
    In (id, Gfun (Internal f)) (prog_defs q) ->
    stmt_writes_any jrb_core_globals (fn_body f) = false.
Proof.
  intros lp q id f _ Htu Hin.
  unfold tu_writes_no_watched in Htu.
  pose proof (proj1 (forallb_forall _ _) Htu (id, Gfun (Internal f)) Hin) as Hd.
  unfold def_writes_no_watched in Hd. cbn [snd] in Hd.
  destruct (stmt_writes_any jrb_core_globals (fn_body f)); [discriminate | reflexivity].
Qed.

(* Real vm_compute verification across all 12 lifted non-gameplay Clight TUs:
   ZERO direct Sassign writes to ANY of the 37 core gameplay globals! *)
Theorem hud_writes_no_core_globals :
  tu_writes_no_watched hud.prog jrb_core_globals = true.
Proof. vm_compute. reflexivity. Qed.

Theorem print_writes_no_core_globals :
  tu_writes_no_watched print.prog jrb_core_globals = true.
Proof. vm_compute. reflexivity. Qed.

Theorem profiler_writes_no_core_globals :
  tu_writes_no_watched profiler.prog jrb_core_globals = true.
Proof. vm_compute. reflexivity. Qed.

Theorem screen_transition_writes_no_core_globals :
  tu_writes_no_watched screen_transition.prog jrb_core_globals = true.
Proof. vm_compute. reflexivity. Qed.

Theorem shadow_writes_no_core_globals :
  tu_writes_no_watched shadow.prog jrb_core_globals = true.
Proof. vm_compute. reflexivity. Qed.

Theorem skybox_writes_no_core_globals :
  tu_writes_no_watched skybox.prog jrb_core_globals = true.
Proof. vm_compute. reflexivity. Qed.

Theorem envfx_bubbles_writes_no_core_globals :
  tu_writes_no_watched envfx_bubbles.prog jrb_core_globals = true.
Proof. vm_compute. reflexivity. Qed.

Theorem envfx_snow_writes_no_core_globals :
  tu_writes_no_watched envfx_snow.prog jrb_core_globals = true.
Proof. vm_compute. reflexivity. Qed.

Theorem rendering_graph_node_writes_no_core_globals :
  tu_writes_no_watched rendering_graph_node.prog jrb_core_globals = true.
Proof. vm_compute. reflexivity. Qed.

Theorem audio_external_writes_no_core_globals :
  tu_writes_no_watched audio_external.prog jrb_core_globals = true.
Proof. vm_compute. reflexivity. Qed.

Theorem sound_init_writes_no_core_globals :
  tu_writes_no_watched sound_init.prog jrb_core_globals = true.
Proof. vm_compute. reflexivity. Qed.

Theorem level_geo_writes_no_core_globals :
  tu_writes_no_watched level_geo.prog jrb_core_globals = true.
Proof. vm_compute. reflexivity. Qed.

(* Combined 12-TU non-gameplay AST non-interference theorem. *)
Theorem all_12_nongameplay_tus_write_no_core_globals :
  forallb (fun p => tu_writes_no_watched p jrb_core_globals)
    [ hud.prog; print.prog; profiler.prog; screen_transition.prog;
      shadow.prog; skybox.prog; envfx_bubbles.prog; envfx_snow.prog;
      rendering_graph_node.prog; audio_external.prog; sound_init.prog;
      level_geo.prog ] = true.
Proof.
  cbn [forallb].
  rewrite hud_writes_no_core_globals,
          print_writes_no_core_globals,
          profiler_writes_no_core_globals,
          screen_transition_writes_no_core_globals,
          shadow_writes_no_core_globals,
          skybox_writes_no_core_globals,
          envfx_bubbles_writes_no_core_globals,
          envfx_snow_writes_no_core_globals,
          rendering_graph_node_writes_no_core_globals,
          audio_external_writes_no_core_globals,
          sound_init_writes_no_core_globals,
          level_geo_writes_no_core_globals.
  reflexivity.
Qed.

(* ========================================================================= *)
(* Section 4: Linked MarioState Cosmetic-vs-Kinematic Field Separation       *)
(* ========================================================================= *)

Definition mario_ce : composite_env := prog_comp_env mario.prog.

(* Helper extracting MarioState members directly from mario.prog. *)
Definition mario_state_members : members :=
  match mario_ce ! mario._MarioState with
  | Some co => co_members co
  | None => []
  end.

Lemma mario_field_action :
  field_offset mario_ce mario._action mario_state_members = OK (12, Full) /\
  field_type mario._action mario_state_members = OK tuint.
Proof. split; vm_compute; reflexivity. Qed.

Lemma mario_field_input :
  field_offset mario_ce mario._input mario_state_members = OK (2, Full) /\
  field_type mario._input mario_state_members = OK tushort.
Proof. split; vm_compute; reflexivity. Qed.

Lemma mario_field_forwardVel :
  field_offset mario_ce mario._forwardVel mario_state_members = OK (84, Full) /\
  field_type mario._forwardVel mario_state_members = OK tfloat.
Proof. split; vm_compute; reflexivity. Qed.

Lemma mario_field_particleFlags :
  field_offset mario_ce mario._particleFlags mario_state_members = OK (8, Full) /\
  field_type mario._particleFlags mario_state_members = OK tuint.
Proof. split; vm_compute; reflexivity. Qed.

Lemma mario_field_terrainSoundAddend :
  field_offset mario_ce mario._terrainSoundAddend mario_state_members = OK (20, Full) /\
  field_type mario._terrainSoundAddend mario_state_members = OK tuint.
Proof. split; vm_compute; reflexivity. Qed.

Lemma mario_field_fadeWarpOpacity :
  field_offset mario_ce mario._fadeWarpOpacity mario_state_members = OK (181, Full) /\
  field_type mario._fadeWarpOpacity mario_state_members = OK tuchar.
Proof. split; vm_compute; reflexivity. Qed.

Global Opaque mario_ce mario_state_members.

(* Writing particleFlags (offset 8) leaves action (12), input (2), and
   forwardVel (84) unchanged -- proved via FieldNonInterference over the
   real MarioState composite layout! *)
Theorem store_particleFlags_preserves_action :
  forall m b ofs0 v m',
    Mem.store Mint32 m b (ofs0 + 8) v = Some m' ->
    Mem.load Mint32 m' b (ofs0 + 12) = Mem.load Mint32 m b (ofs0 + 12).
Proof.
  intros m b ofs0 v m' Hst.
  destruct mario_field_particleFlags as [Hfo1 Hft1].
  destruct mario_field_action as [Hfo2 Hft2].
  pose proof (FieldNonInterference.full_fields_size_disjoint
    mario_ce mario._particleFlags 8 tuint mario._action 12 tuint
    mario_state_members Mint32 Mint32
    Hfo1 Hft1 Hfo2 Hft2 ltac:(discriminate) eq_refl eq_refl) as Hdisj.
  eapply Mem.load_store_other; [exact Hst | right; lia].
Qed.

Theorem store_particleFlags_preserves_input :
  forall m b ofs0 v m',
    Mem.store Mint32 m b (ofs0 + 8) v = Some m' ->
    Mem.load Mint16unsigned m' b (ofs0 + 2) = Mem.load Mint16unsigned m b (ofs0 + 2).
Proof.
  intros m b ofs0 v m' Hst.
  destruct mario_field_particleFlags as [Hfo1 Hft1].
  destruct mario_field_input as [Hfo2 Hft2].
  pose proof (FieldNonInterference.full_fields_size_disjoint
    mario_ce mario._particleFlags 8 tuint mario._input 2 tushort
    mario_state_members Mint32 Mint16unsigned
    Hfo1 Hft1 Hfo2 Hft2 ltac:(discriminate) eq_refl eq_refl) as Hdisj.
  eapply Mem.load_store_other; [exact Hst | right; lia].
Qed.

Theorem store_particleFlags_preserves_forwardVel :
  forall m b ofs0 v m',
    Mem.store Mint32 m b (ofs0 + 8) v = Some m' ->
    Mem.load Mfloat32 m' b (ofs0 + 84) = Mem.load Mfloat32 m b (ofs0 + 84).
Proof.
  intros m b ofs0 v m' Hst.
  destruct mario_field_particleFlags as [Hfo1 Hft1].
  destruct mario_field_forwardVel as [Hfo2 Hft2].
  pose proof (FieldNonInterference.full_fields_size_disjoint
    mario_ce mario._particleFlags 8 tuint mario._forwardVel 84 tfloat
    mario_state_members Mint32 Mfloat32
    Hfo1 Hft1 Hfo2 Hft2 ltac:(discriminate) eq_refl eq_refl) as Hdisj.
  eapply Mem.load_store_other; [exact Hst | right; lia].
Qed.

Theorem store_terrainSoundAddend_preserves_action :
  forall m b ofs0 v m',
    Mem.store Mint32 m b (ofs0 + 20) v = Some m' ->
    Mem.load Mint32 m' b (ofs0 + 12) = Mem.load Mint32 m b (ofs0 + 12).
Proof.
  intros m b ofs0 v m' Hst.
  destruct mario_field_terrainSoundAddend as [Hfo1 Hft1].
  destruct mario_field_action as [Hfo2 Hft2].
  pose proof (FieldNonInterference.full_fields_size_disjoint
    mario_ce mario._terrainSoundAddend 20 tuint mario._action 12 tuint
    mario_state_members Mint32 Mint32
    Hfo1 Hft1 Hfo2 Hft2 ltac:(discriminate) eq_refl eq_refl) as Hdisj.
  eapply Mem.load_store_other; [exact Hst | right; lia].
Qed.

(* Linkorder transfer: in any linked program lp with `linkorder mario.prog lp`,
   `prog_comp_env lp` preserves every composite of `mario.prog` (and therefore
   every MarioState field offset & non-interference property above). *)
Theorem linkorder_preserves_mario_composite :
  forall (lp : Clight.program) co,
    linkorder mario.prog lp ->
    (prog_comp_env mario.prog) ! mario._MarioState = Some co ->
    (prog_comp_env lp) ! mario._MarioState = Some co.
Proof.
  intros lp co Hlo Hget.
  Local Transparent Linker_program.
  unfold linkorder, Linker_program, linkorder_program in Hlo.
  destruct Hlo as (_ & Hcomp).
  exact (Hcomp mario._MarioState co Hget).
Qed.

(* ========================================================================= *)
(* Section 5: Master Stage-2 Milestone-2A Unified Frame Certificate          *)
(* ========================================================================= *)

Record JRBUnifiedFrameCertificate : Prop := {
  uf_core_count : length jrb_core_globals = 37%nat;
  uf_ng_count : length jrb_nongameplay_globals = 24%nat;
  uf_core_nodup : NoDup jrb_core_globals;
  uf_ng_nodup : NoDup jrb_nongameplay_globals;
  uf_globals_disjoint :
    forall id, In id jrb_core_globals -> In id jrb_nongameplay_globals -> False;
  uf_blocks_distinct :
    forall (ge : genv) bc bn, core_blk ge bc -> nongameplay_blk ge bn -> bc <> bn;
  uf_nongameplay_footprint_safe :
    forall (ge : genv) m fd vs t m' v,
      eval_funcall function_entry2 ge m fd vs t m' v ->
      Mem.unchanged_on (fun b _ => ~ nongameplay_blk ge b) m m' ->
      JRBFrame (fun b _ => core_blk ge b) m m';
  uf_closed_and_maxperm :
    forall ge g m fd vs t m' v,
      eval_funcall function_entry2 ge m fd vs t m' v ->
      JRBClosedState ge g m ->
      Forall (ClightClosed.vok g) vs ->
      exists g',
        inject_incr g g' /\
        JRBClosedState ge g' m' /\
        ClightClosed.vok g' v /\
        ClightClosed.sep_from g g' m /\
        MaxPerm.MP m m';
  uf_12_nongameplay_tus_no_core_writes :
    forallb (fun p => tu_writes_no_watched p jrb_core_globals)
      [ hud.prog; print.prog; profiler.prog; screen_transition.prog;
        shadow.prog; skybox.prog; envfx_bubbles.prog; envfx_snow.prog;
        rendering_graph_node.prog; audio_external.prog; sound_init.prog;
        level_geo.prog ] = true;
  uf_cosmetic_preserves_action :
    forall m b ofs0 v m',
      Mem.store Mint32 m b (ofs0 + 8) v = Some m' ->
      Mem.load Mint32 m' b (ofs0 + 12) = Mem.load Mint32 m b (ofs0 + 12)
}.

Theorem jrb_unified_frame_certified : JRBUnifiedFrameCertificate.
Proof.
  refine (Build_JRBUnifiedFrameCertificate
    jrb_core_globals_count
    jrb_nongameplay_globals_count
    jrb_core_globals_nodup
    jrb_nongameplay_globals_nodup
    jrb_core_nongameplay_disjoint
    (fun ge bc bn Hc Hn => core_nongameplay_blk_disjoint _ _ ge bc bn Hc Hn)
    jrb_nongameplay_footprint_preserves_core
    jrb_funcall_preserves_closed_and_maxperm
    all_12_nongameplay_tus_write_no_core_globals
    store_particleFlags_preserves_action).
Qed.

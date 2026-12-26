(* ======================================================================= *)
(* HoldSteps.v -- the small steps of clause H's frame (HoldFrame): the calls *)
(* that write nothing clause H reads, each from its real footprint.         *)
(* Not used by a capstone yet.                                              *)
(*   KC          what a step must leave alone: the globals H reads, every   *)
(*               block past the globals, the slots' cells pd, Mario's       *)
(*               action and action state.  kc_HH: then HH is kept           *)
(*   h_coll      detect_object_collisions (Hcollisions), from               *)
(*               CollWalk.detect_foot                                       *)
(*   h_reset     reset_debug_objectinfo (the open third of Hdebug), from    *)
(*               DebugKeep.reset_ok                                         *)
(*   h_platform  apply_mario_platform_displacement (Hplatform)              *)
(*   h_srd h_mid h_rci h_pre   the poll and the level phase's first slice   *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require platform_displacement object_list_processor area level_update mario camera save_file surface_load debug.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates OsDmaFloor.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase ObjLoop RenderKeep ClearKeep DebugKeep CollWalk CollKeep FpuFloor
  LevelWalk LevelGvars LevelFlank LevelKeep PollFlank PollKeep MidKeep PlatformEff PlatformWalk PlatformKeep.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold HoldFrame HoldSame HoldBody.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Set Default Timeout 60.

(* the globals H reads, but the slots' pool and gMarioStates *)
Definition kids : list ident := TS :: PLA :: surface_load._sSurfaceNodePool :: surface_load._sSurfacePool :: vids ++ part_ids.

Section STEPS.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variable bm : block.
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis HSafeB_syms : SafeB_syms_ok lp SafeB.
Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Notation HH := (HF.HH lp bm bc oc0 SafeB pool la).
Notation step := (HF.step lp bm bc oc0 SafeB pool la).
Notation Pj f := (@ClearKeep.Pobjc lp bm bc oc0 SafeB f).
Notation Fw := (HF.Fw lp bm bc oc0 SafeB).
Notation phiw := (RenderKeep.phiw lp bm).

(* ---- 1. what a step must leave alone ---- *)
Record KC (m0 m : mem) : Prop := {
  kc_g : forall id b, In id kids -> Genv.find_symbol G id = Some b -> forall ch z, Mem.load ch m b z = Mem.load ch m0 b z;
  kc_d : forall b, Ple (Genv.genv_next G) b -> forall ch z, Mem.load ch m b z = Mem.load ch m0 b z;
  kc_p : forall ch k d, pd d (size_chunk ch) -> Mem.load ch m pool (k * OW.OSZ + d) = Mem.load ch m0 pool (k * OW.OSZ + d);
  kc_a : forall ch z, z = M_ACT \/ z = M_ST -> Mem.load ch m bm z = Mem.load ch m0 bm z }.

Lemma kc_gl : forall m0 m id, KC m0 m -> In id kids -> forall ch z, gl G m ch id z = gl G m0 ch id z.
Proof.
  intros m0 m id K I ch z. unfold gl. destruct (Genv.find_symbol G id) as [b|] eqn:S; [ | reflexivity ].
  rewrite !CM.load_eq. exact (kc_g _ _ K id b I S ch z).
Qed.
Lemma kc_ms : forall m0 m ch z, Mem.load ch m bm z = Mem.load ch m0 bm z -> gl G m ch MS z = gl G m0 ch MS z.
Proof. intros m0 m ch z E. unfold gl, MS. rewrite Hbm_sym, !CM.load_eq. exact E. Qed.
Lemma kc_sv : forall m0 m, phiw m0 -> KC m0 m -> HoldSame.SV lp pool m0 m.
Proof.
  intros m0 m Ph K. constructor.
  - intros id b I. apply (kc_g _ _ K). right. right. right. right. apply in_or_app. left. exact I.
  - intros ch z Z. apply kc_ms. exact (kc_a _ _ K ch z Z).
  - exact (kc_p _ _ K).
  - unfold rd_cut. rewrite (kc_gl m0 m CA._gCamera K) by inl. destruct (gl G m0 Mint32 CA._gCamera 0) as [[| | | | | b o]|] eqn:E; try reflexivity.
    unfold gl in E. destruct (Genv.find_symbol G CA._gCamera) as [bg|] eqn:Sg; [ | discriminate E ]. rewrite CM.load_eq in E.
    rewrite !CM.load_eq, (kc_d _ _ K b (cam_dyn lp bm m0 Ph bg b o Sg E)). reflexivity.
Qed.
Lemma kc_sf : forall m0 m, OW.obj_w G bm m0 -> KC m0 m -> HoldSame.SF lp m0 m.
Proof.
  intros m0 m O K. apply (sc_sf lp bm m0 m O). intros ch b z [(id & Hi & Sb) | (no & (bg & Sg & L) & _)].
  - apply (kc_g _ _ K id b); [ | exact Sb ]. destruct Hi as [<- | [<- | Hi]]; [ inl | inl | ].
    right. right. right. right. apply in_or_app. right. exact Hi.
  - exact (kc_d _ _ K b (pool_dyn lp bm m0 O bg b no Sg L) ch z).
Qed.
(* the step keeps clause H at every stage but Sc and Su (their extra facts
   read more cells) *)
Theorem kc_HH : forall i m0 m, i <> Su -> i <> Sc -> OW.obj_w G bm m0 -> phiw m0 -> KC m0 m ->
  (forall z, z = M_PX \/ z = M_PZ -> Mem.load Mfloat32 m bm z = Mem.load Mfloat32 m0 bm z) -> HH i m0 -> HH i m.
Proof.
  intros i m0 m N1 N2 O Ph K Px H. destruct (hh_view lp bm bc oc0 SafeB pool la i m0 H) as (v & V & _).
  destruct (view_t lp pool la Hp Hl m0 v V) as (T0 & _).
  apply (hs_HH lp bm bc oc0 SafeB pool la Hp Hl i m0 m (v_time v) O (kc_sv m0 m Ph K) (kc_sf m0 m O K)).
  - exact (kc_gl m0 m PLA K ltac:(inl) Mint32 0).
  - intros z Z. apply kc_ms. exact (Px z Z).
  - rewrite (kc_gl m0 m TS K ltac:(inl)). exact T0.
  - intros w W. rewrite V in W. injection W as <-. split; reflexivity.
  - intros [X | X]; contradiction.
  - exact H.
Qed.

Lemma sym_lt : forall id b, Genv.find_symbol G id = Some b -> Ple (Genv.genv_next G) b -> False.
Proof. intros id b S N. pose proof (Genv.genv_symb_range G _ S) as Q. unfold Ple, Plt in *. lia. Qed.
Lemma sym_ne : forall i j b c, Genv.find_symbol G i = Some b -> Genv.find_symbol G j = Some c -> Pos.eqb i j = false -> b <> c.
Proof. intros i j b c S T N ->. rewrite (Genv.genv_vars_inj G _ _ S T), Pos.eqb_refl in N. discriminate N. Qed.
Lemma kids_ne : forall x bx, Genv.find_symbol G x = Some bx -> existsb (Pos.eqb x) kids = false ->
  forall id b, In id kids -> Genv.find_symbol G id = Some b -> b <> bx.
Proof.
  intros x bx Sx N id b I S ->. pose proof (Genv.genv_vars_inj G _ _ S Sx) as E. subst id.
  assert (Q : existsb (Pos.eqb x) kids = true) by (apply existsb_exists; exists x; split; [ exact I | apply Pos.eqb_refl ]). congruence.
Qed.

(* ---- 2. detect_object_collisions ---- *)
(* the cells pd of a slot (any index) are off the collision cells *)
Lemma coll_pd : forall k d n i, pd d n -> d + n <= 608 -> k * OW.OSZ + d <= i < k * OW.OSZ + d + n -> CollWalk.coll_off pool pool i.
Proof.
  intros k d n i D Dn Hi _ j off ch Hj Hc F. unfold OW.OSZ, pd in *.
  destruct Hc as [(-> & ->) | [(-> & ->) | [(q & Hq & -> & ->) | [(-> & ->) | (-> & ->)]]]]; cbn [size_chunk] in F;
    destruct (Z.lt_trichotomy j k) as [L | [-> | L]]; lia.
Qed.
Lemma coll_kc : forall m0 m, CollWalk.coll_foot pool m0 m -> KC m0 m /\ forall ch z, Mem.load ch m bm z = Mem.load ch m0 bm z.
Proof.
  intros m0 m F.
  assert (K : forall ch b z, b <> pool -> Mem.load ch m b z = Mem.load ch m0 b z)
    by (intros ch b z N; apply (CollWalk.cf_load pool m0 m ch b z F); intros i _ E; contradiction).
  assert (Kb : forall ch z, Mem.load ch m bm z = Mem.load ch m0 bm z) by (intros; apply K; exact (sym_ne _ _ _ _ Hbm_sym Hp eq_refl)).
  split; [ constructor | exact Kb ].
  - intros id b I S ch z. apply K. exact (kids_ne OLP._gObjectPool pool Hp ltac:(vm_compute; reflexivity) id b I S).
  - intros b N ch z. apply K. intros ->. exact (sym_lt _ _ Hp N).
  - intros ch k d D. apply (CollWalk.cf_load pool m0 m ch pool _ F). intros i Hi.
    apply (coll_pd k d (size_chunk ch) i D); [ | exact Hi ]. unfold pd in D. lia.
  - intros ch z _. apply Kb.
Qed.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Theorem h_coll : step Sn0 Sn0 OLP._detect_object_collisions.
Proof.
  intros bf fd m vargs t m' vr Sf Ff (HA & H) Ev. cbn [HF.AA] in HA.
  destruct (coll_kc m m' (CollWalk.detect_foot lp H12 bm Hbm_sym bc oc0 SafeB HSafeB_syms Hbc_sym Hoc0 Hsq bf fd pool m vargs t m' vr
    Sf Ff Hp (pj_pc lp bm bc oc0 SafeB _ m HA) Ev)) as (K & Kb).
  apply (kc_HH Sn0 m m'); [ discriminate | discriminate | exact (pj_ow lp bm bc oc0 SafeB _ m HA) | exact (pj_ph lp bm bc oc0 SafeB _ m HA) | exact K | | exact H ].
  intros z _. apply Kb.
Qed.

(* ---- 3. reset_debug_objectinfo ---- *)
Lemma dbg_off : forallb (fun id => negb (existsb (Pos.eqb id) (TS :: MS :: hids))) DebugKeep.dbg_ids = true.
Proof. vm_compute. reflexivity. Qed.
Theorem h_reset : step Sb Sb OLP._reset_debug_objectinfo.
Proof.
  intros bf fd m vargs t m' vr Sf Ff (HA & H) Ev. cbn [HF.AA] in HA.
  rewrite (DebugKeep.fun_db lp H12 _ _ DebugKeep.dm_reset bf fd Sf Ff) in Ev.
  set (P := @ClearKeep.Pc lp bm bc oc0 SafeB ClearKeep.pf_on).
  refine (proj2 (DebugKeep.reset_ok lp H12 (fun x => P x /\ HH Sb x) _ m vargs t m' vr Ev (conj (pj_pc lp bm bc oc0 SafeB _ m HA) H))).
  intros id bg ch z i m1 m2 Sg Hi St (P1 & H1).
  split; [ exact (DebugKeep.dbg_pc lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 id bg ch z i m1 m2 Sg Hi St P1) | ].
  apply existsb_exists in Hi as (id' & Hi & E). apply Pos.eqb_eq in E. subst id'.
  pose proof (proj1 (forallb_forall _ _) dbg_off id Hi) as N. cbv beta in N. apply negb_true_iff in N.
  destruct P1 as (_ & Ph & _ & _ & O).
  exact (store_HH lp bm Hbm_sym bc oc0 SafeB pool la Hp Hl Sb id bg ch z (Vint i) m1 m2 Sg N St O Ph H1).
Qed.

(*STEP3*)
End STEPS.

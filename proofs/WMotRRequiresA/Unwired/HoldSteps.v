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
From SM64.Proofs Require NoAImpliesNoFlyTwelve.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase ObjLoop RenderKeep ClearKeep DebugKeep CollWalk CollKeep FpuFloor
  LevelWalk LevelFlank LevelKeep RenderAnim PollFlank PollKeep MidKeep PlatformEff PlatformWalk PlatformKeep.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold HoldFrame HoldSame HoldBody.
From SM64.Proofs.WMotRRequiresA.Unwired Require HoldClear SavePin.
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
  - intros ch z Z. apply kc_ms. apply (kc_a _ _ K). clear -Z. tauto.
  - exact (HoldSame.sp_pd pool m0 m (kc_p _ _ K)).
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
  (forall z, z = M_PX \/ z = M_PZ \/ z = SavePin.M_PY -> Mem.load Mfloat32 m bm z = Mem.load Mfloat32 m0 bm z) -> HH i m0 -> HH i m.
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
  destruct (coll_kc m m' (CollWalk.detect_foot lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 Hsq bf fd pool m vargs t m' vr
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

(* ---- 4. apply_mario_platform_displacement ---- *)
(* away from the buddy and the entry (gate off) H reads neither the state's x
   nor its z: talk and held ask the OBJECT's place too *)
(* at the entry with a lid of an unlocked level: the gate is on *)
Lemma low_gate : forall v, holdv v = true -> gate v = false -> SavePin.low_at v = false.
Proof.
  intros v H Ga. destruct (SavePin.low_at v) eqn:A; [ | reflexivity ]. unfold SavePin.low_at in A. apply andb_prop in A as (A & N). apply andb_prop in A as (En & Un).
  destruct (v_lids v) as [| l r] eqn:Ls; [ discriminate N | ]. pose proof (holdv_lid v l H ltac:(rewrite Ls; left; reflexivity)) as K. unfold lid_ok in K. rewrite Un in K.
  assert (Hn : held v = false) by (unfold held; unfold entry in En; apply andb_prop in En as [En _]; apply andb_prop in En as [En _]; apply Z.eqb_eq in En; rewrite En; reflexivity).
  unfold d2 in K. rewrite Hn in K. cbn [andb] in K. rewrite orb_false_r in K. unfold gate in Ga. rewrite En, Un, Ls in Ga. cbn [andb existsb] in Ga.
  apply orb_false_iff in Ga as (_ & Ga). apply orb_false_iff in Ga as (Ga & _). apply orb_false_iff in Ga as (G1 & G2). rewrite G1, G2 in K. discriminate K.
Qed.
Lemma mk_free : forall v x z, gate v = false -> holdv v = true -> let w := mk v (v_time v) x z in
  holdv w = true /\ held v = false /\ held w = false /\ weq w = true /\ gent w = gent v /\ nod0 w = nod0 v.
Proof.
  intros v x z Ga H w. pose proof Ga as Ga0. unfold gate in Ga. apply orb_false_iff in Ga as (Nr & _).
  assert (Hv : held v = false) by (unfold held; rewrite Nr, !andb_false_r; reflexivity).
  assert (Hw : held w = false) by (unfold held; change (near (v_ox w) (v_oz w)) with (near (v_ox v) (v_oz v)); rewrite Nr, !andb_false_r; reflexivity).
  assert (Gw : gate w = false) by exact Ga0.
  assert (Tv : talk v = false) by (unfold talk; rewrite Nr, andb_false_r; reflexivity).
  assert (Tw : talk w = false) by (unfold talk; change (near (v_ox w) (v_oz w)) with (near (v_ox v) (v_oz v)); rewrite Nr, andb_false_r; reflexivity).
  split; [ | split; [ exact Hv | split; [ exact Hw | split; [ unfold weq; rewrite Gw; reflexivity | split; [ unfold gent; rewrite Hv, Hw; reflexivity | reflexivity ] ] ] ] ].
  unfold holdv in H |- *. rewrite Tv in H. rewrite Tw.
  assert (L : forallb (lid_ok w) (v_lids w) = forallb (lid_ok v) (v_lids v)).
  { assert (Lk : forall l, lid_ok w l = lid_ok v l) by (intros l; unfold lid_ok, d2; rewrite Hv, Hw; reflexivity).
    change (v_lids w) with (v_lids v). clear -Lk. induction (v_lids v) as [| a r IH]; [ reflexivity | ]. cbn [forallb]. rewrite Lk, IH. reflexivity. }
  rewrite L. exact H.
Qed.
Lemma eff_kc : forall bD m m', Genv.find_symbol G PlatformWalk.PD._D_8032FEC0 = Some bD -> PlatformEff.plat_eff bm bD m m' -> KC m m'.
Proof.
  intros bD m m' SD (_ & _ & _ & LD & LM & _).
  assert (K : forall id b, Genv.find_symbol G id = Some b -> Pos.eqb id PlatformWalk.PD._D_8032FEC0 = false -> Pos.eqb id MS = false ->
    forall ch z, Mem.load ch m' b z = Mem.load ch m b z).
  { intros id b S N1 N2 ch z. apply LD; [ exact (sym_ne _ _ _ _ S SD N1) | exact (sym_ne _ _ _ _ S Hbm_sym N2) ]. }
  constructor.
  - intros id b I S. pose proof (proj1 (forallb_forall (fun j => negb (Pos.eqb j PlatformWalk.PD._D_8032FEC0) && negb (Pos.eqb j MS)) kids)
      ltac:(vm_compute; reflexivity) id I) as Q. cbv beta in Q. apply andb_prop in Q as [Q1 Q2]. apply negb_true_iff in Q1. apply negb_true_iff in Q2.
    exact (K id b S Q1 Q2).
  - intros b N ch z. apply LD; intros ->; [ exact (sym_lt _ _ SD N) | exact (sym_lt _ _ Hbm_sym N) ].
  - intros ch k d _. apply (K OLP._gObjectPool pool Hp); vm_compute; reflexivity.
  - intros ch z Z. apply LM. left. unfold M_ACT, M_ST in Z. destruct ch; cbn [size_chunk]; lia.
Qed.
Theorem h_platform : step St Sn0 OLP._apply_mario_platform_displacement.
Proof.
  intros bf fd m vargs t m' vr Sf Ff (HA & H) Ev. cbn [HF.AA] in HA.
  rewrite (OP.fun_of lp platform_displacement.prog platform_displacement._apply_mario_platform_displacement _
    (linked12_LO_platform_displacement lp H12) eq_refl bf fd Sf Ff) in Ev.
  pose proof (OP.funcall_nil_args G m platform_displacement.f_apply_mario_platform_displacement vargs t m' vr eq_refl Ev) as Va. subst vargs.
  pose proof HA as (_ & Ph & _ & Pst & _ & O). change (PlatformKeep.plat_still lp m) in Pst.
  destruct H as (Hc & (v & V & W) & _ & S). apply andb_prop in W as [W Ld]. apply andb_prop in W as [W Nd]. apply andb_prop in W as [W Ge]. apply andb_prop in W as [Pv We].
  destruct (gate v) eqn:Ga.
  - (* beside the buddy or at the entry: no platform, nothing moves *)
    unfold platv in Pv. rewrite Ga in Pv. cbn [implb] in Pv.
    destruct (PlatformKeep.plat_p_sym lp H12) as (bp & Sb). unfold gplat, gl in Pv. rewrite Sb, CM.load_eq in Pv.
    destruct (Mem.load Mint32 m bp 0) as [[| x | | | |]|] eqn:L; try discriminate Pv. cbn [is0] in Pv. apply Int.same_if_eq in Pv. subst x.
    rewrite (PlatformWalk.ampd_null G bp Sb m t m' vr L Ev).
    split; [ exact Hc | split; [ | exact S ] ]. exists v. split; [ exact V | ]. rewrite We, Ge, Nd, Ld. reflexivity.
  - destruct (PlatformKeep.plat_D_sym lp H12) as (bD & SD).
    pose proof (PlatformKeep.plat_step_eff lp H12 bm Hbm_sym bD m m' SD (proj1 (proj1 (proj2 (proj2 (proj2 Ph))))) (ex_intro _ t (ex_intro _ vr Ev)) Pst) as Ef.
    pose proof (eff_kc bD m m' SD Ef) as K. destruct Ef as (_ & _ & _ & _ & _ & _ & Fl).
    destruct (view_t lp pool la Hp Hl m v V) as (T0 & X0 & Z0).
    assert (Fz : forall z f, z = 60 \/ z = 68 -> fs (gl G m Mfloat32 MS z) = Some f -> exists f', fs (gl G m' Mfloat32 MS z) = Some f').
    { intros z f Hz E. unfold gl, MS in *. rewrite Hbm_sym, CM.load_eq in *. destruct (Mem.load Mfloat32 m bm z) as [[| | | | g |]|] eqn:L; try discriminate E.
      destruct (Fl z Hz (ex_intro _ g L)) as (g' & L'). exists g'. rewrite L'. reflexivity. }
    destruct (Fz M_PX _ (or_introl eq_refl) X0) as (x & X). destruct (Fz M_PZ _ (or_intror eq_refl) Z0) as (z & Z).
    pose proof (kc_sv m m' Ph K) as Sv. pose proof (kc_sf m m' O K) as SFm.
    assert (V' : rd_view G m' = Some (mk v (v_time v) x z)).
    { apply (sv_view lp bm SafeB pool la Hp Hl m m' v (v_time v) x z O Sv V); [ | exact X | exact Z ].
      rewrite (kc_gl m m' TS K ltac:(inl)). exact T0. }
    pose proof Hc as (((_ & v1 & p1 & V1 & _ & Hv & _) & _) & _). rewrite V in V1. injection V1 as <-.
    destruct (mk_free v x z Ga Hv) as (W1 & H0 & H1 & W2 & W3 & W4). set (w := mk v (v_time v) x z) in *.
    split; [ | split ].
    + refine (hs_core lp pool la Hp Hl m m' v w Sv SFm Hc V V' W1 eq_refl (fun U _ => conj U H0) (fun P => _)).
      (* his height moved, but then no lid needs it: gate is off *)
      assert (La : SavePin.low_at v = false) by exact (low_gate v Hv Ga).
      split; [ exact (sv_sav0 lp pool m m' Sv (proj1 P)) | split; [ exact (sv_cam lp pool m m' Sv (proj1 (proj2 P))) | split ] ].
      2: { intros w0 V0 A0. rewrite V' in V0. injection V0 as <-. change (near (v_ox v) (v_oz v) = true) in A0. unfold gate in Ga. rewrite A0 in Ga. discriminate Ga. }
      intros w0 V0 A0. rewrite V' in V0. injection V0 as <-. change (SavePin.low_at v = true) in A0. rewrite La in A0. discriminate A0.
    + exists w. split; [ exact V' | ]. rewrite W2, W3, W4, Ge, Nd. exact Ld.
    + exact (hs_S1 lp pool la Hl m m' v w Sv SFm V V' eq_refl S).
Qed.

(* ---- 5. a step that writes only listed globals (LevelWalk.fx) ---- *)
Definition fx_off (Xs : list ident) : bool := forallb (fun id => negb (existsb (Pos.eqb id) Xs)) (OLP._gObjectPool :: MS :: kids).
(* KC, Mario's floats, and every global but the listed (HoldExF: EX) *)
Lemma fx_kc : forall Xs m0 m, fx_off Xs = true -> LevelWalk.fx lp bm Xs m0 m ->
  KC m0 m /\ (forall ch z, z + size_chunk ch <= 168 -> Mem.load ch m bm z = Mem.load ch m0 bm z)
  /\ (forall id b, existsb (Pos.eqb id) (MS :: Xs) = false -> Genv.find_symbol G id = Some b -> forall ch z, Mem.load ch m b z = Mem.load ch m0 b z).
Proof.
  intros Xs m0 m Q F.
  assert (Nx : forall id b, existsb (Pos.eqb id) Xs = false -> Genv.find_symbol G id = Some b -> ~ LevelWalk.lvl_blk lp Xs b).
  { intros id b R S (id' & I' & S'). rewrite (Genv.genv_vars_inj G _ _ S' S) in I'.
    assert (X : existsb (Pos.eqb id) Xs = true) by (apply existsb_exists; exists id; split; [ exact I' | apply Pos.eqb_refl ]). congruence. }
  assert (Nb : forall id b, In id (OLP._gObjectPool :: MS :: kids) -> Genv.find_symbol G id = Some b -> ~ LevelWalk.lvl_blk lp Xs b).
  { intros id b I S. apply (Nx id b); [ | exact S ]. pose proof (proj1 (forallb_forall _ _) Q id I) as R. cbv beta in R. apply negb_true_iff in R. exact R. }
  assert (K : forall b, ~ LevelWalk.lvl_blk lp Xs b -> b <> bm -> forall ch z, Mem.load ch m b z = Mem.load ch m0 b z).
  { intros b N Ne ch z. apply (LevelWalk.fx_load lp bm Xs m0 m ch b z F). intros j _ [X | (X & _)]; contradiction. }
  assert (Kb : forall ch z, z + size_chunk ch <= 168 -> Mem.load ch m bm z = Mem.load ch m0 bm z).
  { intros ch z Z. apply (LevelWalk.fx_load lp bm Xs m0 m ch bm z F). intros j Hj [X | (_ & X)]; [ | lia ].
    exact (Nb MS bm (or_intror (or_introl eq_refl)) Hbm_sym X). }
  split; [ constructor | split; [ exact Kb | ] ].
  - intros id b I S. apply K; [ exact (Nb id b (or_intror (or_intror I)) S) | ].
    exact (kids_ne MS bm Hbm_sym ltac:(vm_compute; reflexivity) id b I S).
  - intros b N. apply K; [ intros (id & _ & S); exact (sym_lt _ _ S N) | intros ->; exact (sym_lt _ _ Hbm_sym N) ].
  - intros ch k d _. apply K; [ exact (Nb _ pool (or_introl eq_refl) Hp) | exact (sym_ne _ _ _ _ Hp Hbm_sym eq_refl) ].
  - intros ch z Z. apply Kb. unfold M_ACT, M_ST in Z. destruct ch; cbn [size_chunk]; lia.
  - intros id b N S. cbn [existsb] in N. apply orb_false_iff in N as (N1 & N2). apply K; [ exact (Nx id b N2 S) | exact (sym_ne _ _ _ _ S Hbm_sym N1) ].
Qed.
Lemma fx_HH : forall i Xs m0 m, i <> Su -> i <> Sc -> fx_off Xs = true -> LevelWalk.fx lp bm Xs m0 m ->
  OW.obj_w G bm m0 -> phiw m0 -> HH i m0 -> HH i m.
Proof.
  intros i Xs m0 m N1 N2 Q F O Ph H. destruct (fx_kc Xs m0 m Q F) as (K & Kb & _). apply (kc_HH i m0 m N1 N2 O Ph K); [ | exact H ].
  intros z Z. apply Kb. unfold M_PX, M_PZ, SavePin.M_PY in Z. cbn [size_chunk]. lia.
Qed.

(* ---- 6. the poll and the level phase's first slice ---- *)
Hypothesis Hfloor : os_dma_floor.
Notation HB := (HF.HB lp bm bc oc0 SafeB pool la).
Lemma fx_HB : forall Xs m0 m, fx_off Xs = true -> existsb (Pos.eqb level_update._sCurrPlayMode) Xs = false -> LevelWalk.fx lp bm Xs m0 m ->
  OW.obj_w G bm m0 -> phiw m0 -> HB m0 -> HB m.
Proof.
  intros Xs m0 m Q N F O Ph [H | (b & S & L)]; [ left; exact (fx_HH Sb Xs m0 m ltac:(discriminate) ltac:(discriminate) Q F O Ph H) | right ].
  exists b. split; [ exact S | ]. rewrite <- L. apply (LevelWalk.fx_load lp bm Xs m0 m _ b 0 F). intros i _ [(id & I & S') | (E & _)].
  - rewrite (Genv.genv_vars_inj G _ _ S' S) in I.
    assert (X : existsb (Pos.eqb level_update._sCurrPlayMode) Xs = true) by (apply existsb_exists; exists level_update._sCurrPlayMode; split; [ exact I | apply Pos.eqb_refl ]). congruence.
  - subst b. pose proof (Genv.genv_vars_inj G _ _ S Hbm_sym) as E. vm_compute in E. discriminate E.
Qed.
Theorem h_srd : forall m m', Fw m -> HB m -> PollFlank.srd_call lp m m' -> HB m'.
Proof.
  intros m m' (_ & Ph & O) H C. refine (fx_HB PollKeep.srd_gvars m m' ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) _ O Ph H).
  exact (PollKeep.srd_fx lp H12 Hfloor bm m m' C).
Qed.
Theorem h_mid : forall m m', Fw m -> HB m -> MidKeep.mid_call lp m m' -> HB m'.
Proof.
  intros m m' (Ok & Ph & O) H (i & C1 & C2).
  destruct (MidKeep.agt_keeps lp H12 Hfloor bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0 m i C1 Ok Ph) as (_ & Ph1 & _ & O1).
  assert (H1 : HB i).
  { refine (fx_HB MidKeep.agt_gvars m i ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) _ O Ph H). destruct C1 as (t & v & E).
    exact (proj2 (MidKeep.call_fx lp bm MidKeep.agt_gvars _ [] m i t v (MidKeep.fw_agt lp H12 Hfloor m) (MidKeep.PS_agt lp H12) E eq_refl)). }
  refine (fx_HB MidKeep.sgp_gvars i m' ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) _ (O1 O) Ph1 H1). destruct C2 as (t & v & E).
  exact (proj2 (MidKeep.call_fx lp bm MidKeep.sgp_gvars _ MidKeep.fl_sgp i m' t v (MidKeep.fw_sgp lp H12 Hfloor i) (MidKeep.PS_sgp lp H12) E eq_refl)).
Qed.
Theorem h_rci : forall m m', Fw m -> PollFlank.pif_a_real G m = false -> HB m -> PollFlank.rci_call lp m m' -> HB m'.
Proof.
  intros m m' (Ok & Ph & O) Na H C. refine (fx_HB PollFlank.rci_gvars m m' ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) _ O Ph H).
  pose proof (NoAImpliesNoFlyTwelve.Hspawn lp H12 bm bc oc0 Hbm_sym Hbc_sym Hoc0) as Hsp.
  pose proof Ph as (_ & _ & _ & Hf & _ & _ & (_ & _ & _ & Hcw & _)).
  apply (PollKeep.rci_fx lp H12 Hfloor Hsq bm m m' C).
  exact (proj2 (PollFlank.poll_ok_foot lp H12 Hfloor Hsq bm bc oc0 SafeB HSafeB_syms Hsp m m' Ok Hf Hcw Na C)).
Qed.
(* the slice's one store: gHudDisplay.timer++ (LevelKeep.pre_eff's list is
   both slices', gSaveBuffer among them: too coarse for H) *)
Lemma timer_store : forall le m t le' m' out, exec_stmt function_entry2 G empty_env le m LevelFlank.lv_timer t le' m' out ->
  m' = m \/ exists b ch z v, Genv.find_symbol G level_update._gHudDisplay = Some b /\ Mem.store ch m b z v = Some m'.
Proof.
  intros le m t le' m' out X. let s := eval hnf in LevelFlank.lv_timer in change LevelFlank.lv_timer with s in X.
  apply RenderAnim.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X) | (X1 & N)];
    destruct (LevelFlank.sets_only_mem _ _ _ _ _ _ _ _ _ X1 ltac:(vm_compute; reflexivity)) as (-> & E); [ clear X1 E | contradiction ].
  apply RenderAnim.if_inv in X as (c & b & _ & _ & X). destruct b; [ | left; exact (proj1 (LevelFlank.sets_only_mem _ _ _ _ _ _ _ _ _ X eq_refl)) ].
  apply RenderAnim.seq_inv in X as [(t3 & le3 & m3 & t4 & X1 & X) | (X1 & N)];
    destruct (LevelFlank.sets_only_mem _ _ _ _ _ _ _ _ _ X1 ltac:(vm_compute; reflexivity)) as (-> & E); [ clear X1 E | contradiction ].
  right. inv X. match goal with L : eval_lvalue _ _ _ _ _ ?b _ _, A : assign_loc _ _ _ ?b _ _ _ _ |- _ => apply DebugKeep.lv_gfld in L; exists b; inv A end.
  - do 3 eexists. split; [ eassumption | ]. match goal with S : Mem.storev _ _ _ _ = Some _ |- _ => exact S end.
  - match goal with Am : access_mode _ = By_copy |- _ => discriminate Am end.
  - match goal with S : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv S end. do 3 eexists. split; [ eassumption | ].
    match goal with S : Mem.storev _ _ _ _ = Some _ |- _ => exact S end.
Qed.
Theorem h_pre : forall m m', Fw m -> HH Sb m -> LevelFlank.level_pre_call lp m m' -> HH Sb m'.
Proof.
  intros m m' (Ok & Ph & O) H C.
  destruct (LevelKeep.pre_timer lp H12 bm bc oc0 SafeB Hbm_sym Hbc_sym Hoc0 m m' C Ph Ok) as (le & t & le' & out & X).
  destruct (timer_store _ _ _ _ _ _ X) as [-> | (b & ch & z & v & S & St)]; [ exact H | ].
  exact (store_HH lp bm Hbm_sym bc oc0 SafeB pool la Hp Hl Sb level_update._gHudDisplay b ch z v m m' S ltac:(vm_compute; reflexivity) St O Ph H).
Qed.
End STEPS.

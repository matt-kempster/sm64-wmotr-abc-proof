(* ======================================================================= *)
(* CamStep.v -- the camera's half of the frame keeps clause H (HoldFrame's   *)
(* Hpost), from ONE relation CAM on the cells the camera shares with H.      *)
(* Not used by a capstone yet.                                               *)
(*                                                                          *)
(* THE CELLS AND THEIR WRITERS under update_camera (CamWrites, a census):    *)
(*   Camera.cutscene   init_camera (only under CAM_MOVE_INIT_CAMERA),        *)
(*                     start_cutscene, and the last shot of a cutscene       *)
(*   gCutsceneTimer    play_cutscene (+1, or 0), and shots that set LOOP     *)
(*                     (cutscene_dialog) or STOP (.._prepare_cannon_end)     *)
(*   sCutsceneShot     play_cutscene                                         *)
(*   gRecentCutscene   play_cutscene (the one just ended), update_camera (0) *)
(*   sObjectCutscene   get_cutscene_from_mario_status (0)                    *)
(*   gTimeStopState    set_ / clear_time_stop_flags, from the dialog and     *)
(*                     read-message shots only                               *)
(* WHICH FIRE IN WHICH CASE OF H.                                            *)
(*   no cutscene: start_cutscene (the object's, or one from Mario's action), *)
(*     timer and shot stay 0; the recent one is cleared after 8 frames;      *)
(*   prepare-cannon, an unlocked lid alive: its first shot lasts 170 frames  *)
(*     and the lid is gone after 142, so only the timer moves, by one;       *)
(*   dialog: no unlocked lid is alive (held excludes STOPC).  The start      *)
(*     requests the time stop, the end clears it and zeroes the cutscene;    *)
(*   others: no unlocked lid cares (cam: gRecentCutscene is not PREP).       *)
(*                                                                          *)
(* RESULTS.  cam_holdv, cam_stage: CAM keeps the clause on views, given      *)
(* `ready`.  cam_HH: on memories, every other cell from the camera           *)
(* statement's real footprint (CamRows.cam_fp).                              *)
(* `ready` (nod0, lead) comes from the objects phase: HH's stages St..Se    *)
(* carry it.  From HH Sb alone the step is FALSE, on phantom states: *)
(*   - shot clock = lid clock is allowed between frames, and the camera      *)
(*     then passes the lid (no_lead).  In the game the lid has just moved;   *)
(*   - a lid still at its start with a dialog cutscene on: the shot asks for *)
(*     a time stop, D0 forbids one.  In the game no lid is at its start here *)
(*     (nod0, known up to the unload, then dropped).                         *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require platform_displacement object_list_processor area level_update mario camera save_file surface_load.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates OsDmaFloor.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase RenderKeep FfWorld LevelWalk LevelGvars CamRows CamFootTable CamFootKit CamFootInst
  FpuFloor AudioInv LevelFlank LevelKeep PollKeep BhvVM.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold HoldFrame HoldSame HoldBody HoldSteps.
From SM64.Proofs.WMotRRequiresA.Unwired Require LvlSave SavePin.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Set Default Timeout 60.

(* ---- 1. the relation, on views ---- *)
Definition cmk (v : view) (t cut ctm shot obj rec : Z) : view :=
  {| v_unl := v_unl v; v_act := v_act v; v_st := v_st v; v_sx := v_sx v; v_sz := v_sz v; v_ox := v_ox v; v_oz := v_oz v;
     v_time := t; v_cut := cut; v_ctm := ctm; v_shot := shot; v_obj := obj; v_rec := rec;
     v_lids := v_lids v; v_buds := v_buds v |}.
Record CAM (v w : view) : Prop := {
  c_mk : w = cmk v (v_time w) (v_cut w) (v_ctm w) (v_shot w) (v_obj w) (v_rec w);
  c_new : v_cut w <> v_cut v -> v_ctm w = 0 /\ v_shot w = 0;
  c_idle : v_cut v = 0 -> v_cut w = 0 -> v_ctm w = v_ctm v /\ v_shot w = v_shot v;
  c_prep : v_cut v = PREP -> v_shot v = 0 -> 0 <= v_ctm v < 169 ->
    v_cut w = PREP /\ v_shot w = 0 /\ v_ctm w = v_ctm v + 1;
  c_rec : v_rec w = PREP -> v_rec v = PREP \/ v_cut v = PREP;
  c_src : (isin (v_cut w) STOPC = true -> isin (v_cut v) STOPC = true \/ isin (v_obj v) STOPC = true)
    /\ (isin (v_obj w) STOPC = true -> isin (v_obj v) STOPC = true);
  c_pos : 0 <= v_cut w;
  c_req : Z.testbit (v_time w) T_REQ = true ->
    isin (v_cut w) STOPC = true \/ Z.testbit (v_time v) T_REQ = true /\ (isin (v_cut v) STOPC = false \/ isin (v_act v) STOPA = true);
  c_mt : msgt w = true;
  c_msg : Z.testbit (v_time w) T_REQ = true -> isin (v_act v) STOPA = true \/ msg0 w = true;
  c_act : Z.testbit (v_time w) T_ACT = Z.testbit (v_time v) T_ACT }.


Section PURE.
Variables v w : view.
Hypothesis C : CAM v w.
Hypothesis Hv : holdv v = true.
Hypothesis Al : alive v = true.
Hypothesis Rd : ready v = true.

Lemma c_v : forall P : view -> Prop, P (cmk v (v_time w) (v_cut w) (v_ctm w) (v_shot w) (v_obj w) (v_rec w)) -> P w.
Proof. intros P H. rewrite (c_mk _ _ C). exact H. Qed.
Lemma c_eq : v_unl w = v_unl v /\ v_act w = v_act v /\ v_st w = v_st v /\ v_sx w = v_sx v /\ v_sz w = v_sz v /\ v_ox w = v_ox v
  /\ v_oz w = v_oz v /\ v_lids w = v_lids v /\ v_buds w = v_buds v.
Proof. rewrite (c_mk _ _ C). cbn. repeat split; reflexivity. Qed.

(* an unlocked lid at the camera: Mario is held, and the shot is behind *)
Lemma c_lid : forall l, In l (v_lids v) -> v_unl v = true -> held v = true /\ exists c, lclk l = Some c /\ 0 <= c <= 142 /\ cam v c = true
  /\ (v_cut v = PREP -> v_ctm v + 1 <= c).
Proof.
  intros l I U. pose proof (holdv_lid v l Hv I) as K. unfold lid_ok in K. rewrite U in K.
  pose proof (proj1 (forallb_forall _ _) Al l I) as L. unfold gone in K. rewrite L in K.
  unfold ready, nod0, lead in Rd. rewrite U in Rd. cbn [negb orb] in Rd. apply andb_prop in Rd as [N Ld].
  pose proof (proj1 (forallb_forall _ _) N l I) as N0. cbv beta in N0. apply negb_true_iff in N0. rewrite N0 in K. cbn [negb orb andb] in K.
  unfold d2 in K. apply andb_prop in K as [H K]. split; [ exact H | ].
  destruct (lclk l) as [c|] eqn:Ec; [ | discriminate K ]. exists c. split; [ reflexivity | ].
  assert (Rc : 0 <= c <= 142) by (unfold lclk in Ec; rewrite L in Ec; exact (clk_le _ _ _ _ Ec)).
  split; [ exact Rc | split; [ exact K | ] ]. intros E.
  pose proof (proj1 (forallb_forall _ _) Ld l I) as M. cbv beta in M. unfold lag in M. rewrite L, E, Ec, Z.eqb_refl in M. cbn [andb] in M.
  apply negb_true_iff, Z.leb_gt in M. lia.
Qed.
Lemma c_held : held v = true -> held w = true.
Proof.
  destruct c_eq as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9). unfold held. rewrite E2, E3, E4, E5, E6, E7, E9. intros H.
  repeat (apply andb_prop in H as [H ?]).
  repeat match goal with K : negb _ = true |- _ => apply negb_true_iff in K end.
  destruct (c_src _ _ C) as (S1 & S2).
  assert (Cw : isin (v_cut w) STOPC = false) by (destruct (isin (v_cut w) STOPC); [ destruct (S1 eq_refl); congruence | reflexivity ]).
  assert (Ow : isin (v_obj w) STOPC = false) by (destruct (isin (v_obj w) STOPC); [ pose proof (S2 eq_refl); congruence | reflexivity ]).
  assert (Tw : bitoff (v_time w) T_REQ = true).
  { unfold bitoff in *. destruct (Z.testbit (v_time w) T_REQ) eqn:T; [ | reflexivity ]. destruct (c_req _ _ C T) as [X | (X & _)]; [ congruence | ].
    match goal with K : Z.testbit (v_time v) T_REQ = false |- _ => congruence | K : negb (Z.testbit (v_time v) T_REQ) = true |- _ => rewrite X in K; discriminate K end. }
  rewrite Cw, Ow, Tw, (proj2 (Z.leb_le _ _) (c_pos _ _ C)).
  repeat match goal with K : ?a = true |- context [ ?a ] => rewrite K end. reflexivity.
Qed.
Lemma c_cam : forall c, 0 <= c <= 142 -> cam v c = true -> (v_cut v = PREP -> v_ctm v + 1 <= c) -> cam w c = true.
Proof.
  intros c Rc K Ld. unfold cam in *. destruct (Z.eqb_spec (v_cut v) PREP) as [E | N].
  - apply andb_prop in K as [K K2]. apply andb_prop in K as [K0 K1]. apply Z.eqb_eq in K0. apply Z.leb_le in K1, K2. specialize (Ld E).
    destruct (c_prep _ _ C E K0 ltac:(lia)) as (-> & -> & ->). rewrite Z.eqb_refl.
    rewrite (proj2 (Z.leb_le 0 (v_ctm v + 1))) by lia. rewrite (proj2 (Z.leb_le (v_ctm v + 1) c)) by lia. reflexivity.
  - destruct (Z.eqb_spec (v_cut w) PREP) as [E' | N'].
    + destruct (c_new _ _ C ltac:(congruence)) as (-> & ->). rewrite (proj2 (Z.leb_le 0 c)) by lia. reflexivity.
    + apply negb_true_iff in K. apply Z.eqb_neq in K. apply negb_true_iff, Z.eqb_neq. intros R. destruct (c_rec _ _ C R); contradiction.
Qed.
Theorem cam_holdv : holdv w = true.
Proof.
  destruct c_eq as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9). pose proof Hv as H. unfold holdv in H |- *.
  repeat (apply andb_prop in H as [H ?]). rewrite E8, E9, E2.
  assert (Tk : talk w = talk v) by (unfold talk; rewrite E2, E3, E4, E5, E6, E7; reflexivity). rewrite Tk.
  repeat (apply andb_true_intro; split); try assumption.
  - destruct (Z.eqb_spec (v_cut w) 0) as [E | N]; [ | reflexivity ]. cbn [implb].
    assert (Q : v_ctm w = 0 /\ v_shot w = 0); [ | destruct Q as (-> & ->); reflexivity ].
    destruct (Z.eq_dec (v_cut v) 0) as [E0 | N0]; [ | apply (c_new _ _ C); congruence ].
    destruct (c_idle _ _ C E0 E) as (-> & ->). rewrite E0 in H. cbn [Z.eqb implb] in H. apply andb_prop in H as [A B].
    apply Z.eqb_eq in A, B. exact (conj A B).
  - exact (c_mt _ _ C).
  - destruct (Z.testbit (v_time w) T_REQ) eqn:T; [ | reflexivity ]. cbn [implb].
    destruct (c_msg _ _ C T) as [M | M]; [ rewrite M; reflexivity | ]. rewrite M, andb_true_r.
    destruct (c_req _ _ C T) as [X | (X & Y)]; [ rewrite X; apply orb_true_r | ].
    destruct Y as [Y | Y]; [ | rewrite Y; reflexivity ].
    match goal with K : implb (Z.testbit (v_time v) T_REQ) _ = true |- _ => rewrite X, Y in K; cbn [implb andb] in K; rewrite orb_false_r in K; rewrite K end. reflexivity.
  - apply forallb_forall. intros l I. pose proof (holdv_lid v l Hv I) as K. unfold lid_ok in *. rewrite E1.
    destruct (v_unl v) eqn:U; [ | exact K ]. destruct (c_lid l I U) as (Hd & c & Ec & Rc & Kc & Ld).
    apply orb_true_iff. right. unfold d2. rewrite (c_held Hd), Ec. exact (c_cam c Rc Kc Ld).
Qed.
(* no lid is at its start before or after, so the gate is the buddy's place *)
Lemma c_nod : (v_unl v && existsb (fun l => d0 w l || gone l) (v_lids v) = false \/ entry v = false)
  /\ (v_unl v && existsb (fun l => d0 v l || gone l) (v_lids v) = false \/ entry v = false).
Proof.
  destruct (v_unl v) eqn:U; [ | split; left; reflexivity ]. destruct (v_lids v) as [| l r] eqn:L; [ split; left; reflexivity | ].
  destruct (c_lid l ltac:(rewrite L; left; reflexivity) U) as (H & _). assert (E : entry v = false).
  { unfold held in H. repeat (apply andb_prop in H as [H ?]). unfold entry. apply Z.eqb_eq in H. rewrite H. reflexivity. }
  split; right; exact E.
Qed.
Lemma cam_gate : gate w = gate v.
Proof.
  destruct c_eq as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9). unfold gate. rewrite E1, E6, E7, E8. f_equal.
  assert (Ee : entry w = entry v) by (unfold entry; rewrite E2, E6, E7; reflexivity). rewrite Ee.
  assert (Q : forall e b x, b && x = false \/ e = false -> e && b && x = false)
    by (intros e b x [K | ->]; [ rewrite <- andb_assoc, K; apply andb_false_r | reflexivity ]).
  destruct c_nod as (N1 & N2). rewrite (Q _ _ _ N1), (Q _ _ _ N2). reflexivity.
Qed.
Lemma cam_stage : weq w = weq v /\ alive w = alive v /\ tsoff w = tsoff v /\ nod0 w = true.
Proof.
  pose proof cam_gate as Ga. destruct c_eq as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9).
  split; [ unfold weq; rewrite Ga, E4, E5, E6, E7; reflexivity | ]. split; [ unfold alive; rewrite E8; reflexivity | ].
  split; [ unfold tsoff, bitoff; rewrite E1, E8, (c_act _ _ C); reflexivity | ].
  unfold nod0. rewrite E1, E8. destruct (v_unl v) eqn:U; [ cbn [negb orb] | reflexivity ].
  apply forallb_forall. intros l I. destruct (c_lid l I U) as (H & _). apply negb_true_iff.
  unfold held in H. repeat (apply andb_prop in H as [H ?]). apply Z.eqb_eq in H.
  unfold d0, entry. rewrite E2, H. change (A_READ =? 6450) with false. cbn [andb]. rewrite andb_false_r. reflexivity.
Qed.
End PURE.
(* without the lead the step is FALSE: shot and lid both at 5 is a state H
   allows, and one camera frame later the shot is past the lid *)
Lemma no_lead : forall v w, CAM v w -> v_cut v = PREP -> v_shot v = 0 -> v_ctm v = 5 -> cam v 5 = true /\ cam w 5 = false.
Proof.
  intros v w C E S T. unfold cam. rewrite E, S, T. split; [ reflexivity | ]. destruct (c_prep v w C E S ltac:(lia)) as (-> & -> & ->). rewrite T. reflexivity.
Qed.

(* a ready view with all lids live has none of the entry frame's *)
Lemma low_none : forall v, holdv v = true -> alive v = true -> ready v = true -> SavePin.low_at v = false.
Proof.
  intros v H Al Rd. destruct (SavePin.low_at v) eqn:A; [ | reflexivity ]. unfold SavePin.low_at in A. apply andb_prop in A as (A & N). apply andb_prop in A as (En & Un).
  destruct (v_lids v) as [| l r] eqn:Ls; [ discriminate N | ]. assert (I : In l (v_lids v)) by (rewrite Ls; left; reflexivity).
  pose proof (holdv_lid v l H I) as K. unfold lid_ok in K. rewrite Un in K.
  assert (Hn : held v = false) by (unfold held; unfold entry in En; apply andb_prop in En as [En _]; apply andb_prop in En as [En _]; apply Z.eqb_eq in En; rewrite En; reflexivity).
  unfold d2 in K. rewrite Hn in K. cbn [andb] in K. rewrite orb_false_r in K.
  unfold ready, nod0 in Rd. rewrite Un in Rd. cbn [negb orb] in Rd. apply andb_prop in Rd as (Rd & _).
  pose proof (proj1 (forallb_forall _ _) Rd l I) as R1. cbv beta in R1. apply negb_true_iff in R1. rewrite R1 in K. cbn [orb] in K.
  apply andb_prop in K as (K & _). apply gone_live in K. pose proof (proj1 (forallb_forall _ _) Al l I) as L1. rewrite K in L1. discriminate L1.
Qed.

(* ---- 2. on memories ---- *)
Section MEM.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variable bm : block.
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Notation HH := (HF.HH lp bm bc oc0 SafeB pool la).

(* H's globals the camera's footprint does not name *)
Definition camk : list ident := [save_file._gCurrSaveFileNum; save_file._gCurrCourseNum; OLP._gMarioObject; OLP._gObjectListArray;
  OLP._gObjectPool; PLA; surface_load._sSurfaceNodePool; surface_load._sSurfacePool] ++ part_ids.
Lemma camk_off : forallb (fun g => negb (CamFootKit.mem_idf g CamFootTable.cf_FP) && negb (CamFootKit.mem_idf g CamFootTable.cf_XP)
  && negb (CamFootKit.mem_idf g (map fst CamFootTable.cf_pins))) camk = true.
Proof. vm_compute. reflexivity. Qed.

(* the cells it does name, from the view v before to the view w after *)
Record camr (m0 m : mem) (v w : view) : Prop := {
  r_unl : rd_unl G m = rd_unl G m0;
  r_ms : forall ch z, z = M_ACT \/ z = M_ST -> gl G m ch MS z = gl G m0 ch MS z;
  r_xz : forall z, z = M_PX \/ z = M_PZ \/ z = SavePin.M_PY -> gl G m Mfloat32 MS z = gl G m0 Mfloat32 MS z;
  r_gms : forall ch z, gl G m ch mario._gMarioState z = gl G m0 ch mario._gMarioState z;
  r_t : zu (gl G m Mint32 TS 0) = Some (v_time w);
  r_cut : rd_cut G m = Some (v_cut w);
  r_ctm : zs (gl G m Mint16signed CA._gCutsceneTimer 0) = Some (v_ctm w);
  r_shot : zs (gl G m Mint16signed CA._sCutsceneShot 0) = Some (v_shot w);
  r_obj : zu (gl G m Mint8unsigned CA._sObjectCutscene 0) = Some (v_obj w);
  r_rec : zu (gl G m Mint8unsigned CA._gRecentCutscene 0) = Some (v_rec w);
  r_ini : SavePin.cam_pin G m0 -> SavePin.cam_pin G m;
  r_cam : CAM v w }.

Lemma phiw_next : forall m, RenderKeep.phiw lp bm m -> Ple (Genv.genv_next G) (Mem.nextblock m).
Proof. intros m (_ & _ & _ & Hf & _). exact (proj1 Hf). Qed.
Lemma fp_glob : forall m0 m, RenderKeep.phiw lp bm m0 -> CamRows.cam_fp lp m0 m -> forall id b, In id camk -> Genv.find_symbol G id = Some b ->
  forall ch z, Mem.load ch m b z = Mem.load ch m0 b z.
Proof. intros m0 m Ph F. exact (CamRows.cam_globals_of lp camk camk_off m0 m F (phiw_next m0 Ph)). Qed.
(* both surface pools: the Camera may lie in their block, never in them (R3) *)
Lemma fp_pool : forall m0 m P no so, CamRows.cam_fp lp m0 m -> Ple (Genv.genv_next G) P ->
  OW.gcell G surface_load._sSurfaceNodePool Mint32 (Vptr P no) m0 -> OW.gcell G surface_load._sSurfacePool Mint32 (Vptr P so) m0 ->
  forall ch z, OW.pool_rng no so ch z -> Mem.load ch m P z = Mem.load ch m0 P z.
Proof.
  intros m0 m P no so [-> | (cb & co & Hcb & PKm & U & _ & R3)] HP (bs2 & Hs2 & L2) (bs1 & Hs1 & L1) ch z Hz; [ reflexivity | ].
  pose proof (R3 surface_load._sSurfacePool 110400 bs1 P so (or_introl eq_refl) Hs1 L1) as R1.
  pose proof (R3 surface_load._sSurfaceNodePool 56000 bs2 P no (or_intror (or_introl eq_refl)) Hs2 L2) as R2.
  apply (CamRows.ld_keep _ m0 m P ch z PKm U). intros i Hi [(g & _ & Hg) | [(g & _ & Hg) | [(Eb & Hr) | (x & c & _ & Hg & _)]]];
    try exact (Plt_strict _ (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hg) HP)).
  subst P. destruct R1 as [R1 | R1]; [ exact (R1 eq_refl) | ]. destruct R2 as [R2 | R2]; [ exact (R2 eq_refl) | ].
  unfold OW.pool_rng, OW.NP_SPAN, OW.SP_SPAN, OW.NP_CAP, OW.SP_CAP, OW.SNODE_SZ, OW.SURF_SZ, CamFootTable.cf_SZ in *. lia.
Qed.
Lemma fp_sf : forall m0 m, OW.obj_w G bm m0 -> RenderKeep.phiw lp bm m0 -> CamRows.cam_fp lp m0 m -> HoldSame.SF lp m0 m.
Proof.
  intros m0 m O Ph F. pose proof (fp_glob m0 m Ph F) as K. apply (sf_mkr lp bm m0 m O).
  - intros id b z I S. apply (K id b); [ | exact S ]. destruct I as [<- | [<- | [<- | []]]]; inl.
  - intros P no so Gn Gs. apply (fp_pool m0 m P no so F); [ | exact Gn | exact Gs ].
    destruct O as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & C).
    destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P1 & no1 & so1 & Np & _ & (b2 & S2 & L2) & _).
    destruct Gn as (b3 & S3 & L3). rewrite S2 in S3. injection S3 as <-. rewrite L2 in L3. injection L3 as <- _. exact Np.
  - intros id b z hd I S L. left. rewrite <- L. symmetry. apply (K id b); [ unfold camk; apply in_or_app; right; exact I | exact S ].
Qed.
Lemma fp_sv0 : forall m0 m v w, RenderKeep.phiw lp bm m0 -> CamRows.cam_fp lp m0 m -> camr m0 m v w -> HoldSame.SV0 lp pool m0 m.
Proof.
  intros m0 m v w Ph F R. pose proof (fp_glob m0 m Ph F) as K. constructor.
  - intros id b I. apply K. destruct I as [<- | [<- | [<- | [<- | []]]]]; inl.
  - intros ch z Z. apply (r_ms _ _ _ _ R). clear -Z. tauto.
  - apply HoldSame.sp_pd. intros ch k d _. apply (K OLP._gObjectPool pool); [ inl | exact Hp ].
Qed.

(* THE CAMERA STATEMENT KEEPS CLAUSE H *)
Theorem cam_HH : forall m0 m v w, OW.obj_w G bm m0 -> RenderKeep.phiw lp bm m0 -> CamRows.cam_fp lp m0 m ->
  rd_view G m0 = Some v -> ready v = true -> camr m0 m v w -> HH Sb m0 -> HH Sb m.
Proof.
  intros m0 m v w O Ph F V Rd R (Hc & By & Ts & X). pose proof (fp_sv0 m0 m v w Ph F R) as S. pose proof (fp_sf m0 m O Ph F) as Sf.
  pose proof (r_cam _ _ _ _ R) as C. destruct By as ((v1 & V1 & B1) & P). rewrite V in V1. injection V1 as <-.
  apply andb_prop in B1 as [B1 We]. apply andb_prop in B1 as [Al Pv].
  pose proof Hc as (((_ & v1 & p1 & V1 & _ & Hv & _) & _) & _). rewrite V in V1. injection V1 as <-.
  assert (W : rd_view G m = Some w).
  { destruct (view_t lp pool la Hp Hl m0 v V) as (_ & X0 & Z0). rewrite (c_mk _ _ C).
    apply (sv_view0 lp bm SafeB pool la Hp Hl m0 m v _ _ _ _ _ _ O S V (r_unl _ _ _ _ R) (r_t _ _ _ _ R)); try apply R;
      [ rewrite (r_xz _ _ _ _ R) by auto; exact X0 | rewrite (r_xz _ _ _ _ R) by auto; exact Z0 ]. }
  destruct (cam_stage v w C Hv Al Rd) as (E1 & E2 & E3 & _). destruct (c_eq v w C) as (U & _ & _ & _ & _ & _ & _ & Li & _).
  assert (Gp : gplat G m = gplat G m0).
  { unfold gplat, gl. destruct (Genv.find_symbol G platform_displacement._gMarioPlatform) as [bg|] eqn:Sg; [ | reflexivity ].
    rewrite !CM.load_eq. exact (fp_glob m0 m Ph F PLA bg ltac:(inl) Sg _ _). }
  assert (S' : HF.S1 lp pool la m0 -> HF.S1 lp pool la m) by exact (hs_S1 lp pool la Hl m0 m v w S Sf V W Li).
  split; [ | split; [ split | split ] ].
  - apply (hs_core lp pool la Hp Hl m0 m v w S Sf Hc V W (cam_holdv v w C Hv Al Rd) Li).
    2: { intros (P1 & P2 & _ & P4). split; [ exact (sv_sav0 lp pool m0 m S P1) | split; [ exact (r_ini _ _ _ _ R P2) | split ] ].
         2: { apply (SavePin.same_y_gl G m0 m); [ | exact (sv_hob lp pool Hp m0 m S) | | exact P4 ].
              - intros x L. unfold SavePin.hgt in *. change level_update._gMarioStates with MS in *. rewrite (r_xz _ _ _ _ R) by auto. exact L.
              - intros w0 W0 A. rewrite W in W0. injection W0 as <-. exists v. split; [ exact V | ]. rewrite (c_mk _ _ C) in A. exact A. }
         (* no lid of the entry frame is left at Se: his height is not asked *)
         intros w0 W0 A. rewrite W in W0. injection W0 as <-. rewrite (c_mk _ _ C) in A. change (SavePin.low_at v = true) in A. rewrite (low_none v Hv Al Rd) in A. discriminate A. }
    intros Uw Hw. rewrite U in Uw. split; [ exact Uw | ].
    destruct (held v) eqn:H; [ rewrite (c_held v w C H) in Hw; discriminate Hw | reflexivity ].
  - exists w. split; [ exact W | ]. rewrite E2, E1, Al, We, Gp. unfold platv in *. rewrite (cam_gate v w C Hv Al Rd), Pv. reflexivity.
  - exact (hs_PL lp pool la Hl m0 m S Gp P).
  - destruct Ts as (v1 & V1 & T1). rewrite V in V1. injection V1 as <-. exists w. rewrite E3. exact (conj W T1).
  - destruct X as [X | X]; [ left; exact (S' X) | right ]. rewrite (tsa_bit lp m _ (r_t _ _ _ _ R)), (c_act _ _ C).
    destruct (view_t lp pool la Hp Hl m0 v V) as (T0 & _). rewrite <- (tsa_bit lp m0 _ T0). exact X.
Qed.

(* ---- 3. the rest of the level phase's second slice ---- *)
(* THE SLICE: HUD, camera, warps and pause (LvlSave.post_save cuts the real
   level_post_call so).  HUD and the end write no cell of H; the end's one
   exception, save_file_reload at WARP_OP_GAME_OVER, ends the level (endg).
   uc_keeps, cam_phi_row and Hcow are HeightFrame's own rows
   (update_camera_ok_linked12, Hcam_phi, Hcam_ow).
   Hcam: what update_camera does to the shared cells: PROVED in CamEnd
   (cam_ok), so CamEnd.post_HB has it no more.  HH Se carries the two facts
   it needs: SavePin.cam_pin (init_camera runs only with no cutscene on;
   gCamera is not NULL) and LidHold.msg0 (READ_MESSAGE owns a stop only in
   its first shot, whose end clears it).
   Needed on top, by reading (without them Hcam is false on phantom states):
   the shot arrays, sCameraTriggers and the dance tables hold their
   initializers (now TabDef.TABS, in Fw), and READ_MESSAGE's first shot has
   timer <= 0x3FFF with or without a stop request (now LidHold.msgt).
   r_unl: the walk's footprint no longer has gSaveBuffer (CamHoleTab); the
   one way to save_file_do_save is the cap switch's shot, which cutscene
   161 alone plays, and SavePin.cut_no (in H's pins) excludes 161.
   get_cutscene_from_mario_status: its effects are in ef_tab; its value is
   CamStat.get_val (CamStatTab.CLIST, or sObjectCutscene's).
   The slice's end writes gCameraMovementFlags (|= CAM_MOVE_PAUSE_SCREEN
   when Start is pressed), a cell H reads: bit 11 alone, kept
   (LvlSave.tail_flag, fxf_HH). *)
Hypothesis HSafeB_syms : SafeB_syms_ok lp SafeB.
Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Hypothesis Hfloor : os_dma_floor.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hlsai : AudioInv.ls_frame_ai lp.
Notation Fw := (HF.Fw lp bm bc oc0 SafeB).
Notation MWF := (MWF_real lp bm bc oc0 SafeB).
Lemma cam_foot : forall m m', Fw m -> LevelFlank.cam_step lp m m' -> CamRows.cam_fp lp m m'.
Proof.
  intros m m' (Hok & Ph & _) C. pose proof Ph as Hphi.
  refine (CamRows.cam_foot_step lp H12 Hsq Hlsai Hfloor m m' C (FfWorld.lvl_w_cam _ _ (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hphi)))))))
    (proj1 (AudioInv.aud_w_eq G m) (FfWorld.lvl_w_aud _ _ (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hphi)))))))) (phiw_next m Ph) _).
  intros gb b o Hgb L. pose proof Hok as (_ & _ & HM). destruct (mwf_real_pgms lp bm bc oc0 SafeB m gb b o HM Hgb L) as (-> & _).
  exists level_update._gMarioStates. split; [ vm_compute; reflexivity | exact Hbm_sym ].
Qed.
Hypothesis Huc : LevelKeep.uc_keeps lp bm MWF SafeB.
Hypothesis Hphi_row : LevelKeep.cam_phi_row lp bm MWF.
Hypothesis Hcow : forall m m', LevelFlank.cam_step lp m m' -> mem_ok_lp bm MWF m -> RenderKeep.phiw lp bm m -> OW.obj_w G bm m -> OW.obj_w G bm m'.
Hypothesis Hcam : forall m m' v, Fw m -> HH Se m -> rd_view G m = Some v -> LevelFlank.cam_step lp m m' -> exists w, camr m m' v w.

Lemma ny_off : fx_off LvlSave.NY = true.
Proof. vm_compute. reflexivity. Qed.
(* the flag word apart, the end of the slice writes nothing H reads *)
Definition kidf : list ident := filter (fun id => negb (Pos.eqb id LvlSave.FLG)) (OLP._gObjectPool :: MS :: kids).
Lemma nx_offf : forallb (fun id => negb (existsb (Pos.eqb id) LvlSave.NX)) kidf = true.
Proof. vm_compute. reflexivity. Qed.
Lemma view_cam : forall m v, rd_view G m = Some v -> zs (gl G m Mint16signed CA._gCutsceneTimer 0) = Some (v_ctm v)
  /\ zs (gl G m Mint16signed CA._sCutsceneShot 0) = Some (v_shot v) /\ zu (gl G m Mint8unsigned CA._sObjectCutscene 0) = Some (v_obj v)
  /\ zu (gl G m Mint8unsigned CA._gRecentCutscene 0) = Some (v_rec v).
Proof.
  intros m v V. unfold rd_view in V.
  repeat match type of V with
  | match zs (gl G m Mint16signed CA._gCutsceneTimer 0) with _ => _ end = _ => fail 1
  | match ?A with _ => _ end = Some _ => destruct A; try discriminate V end.
  destruct (zs (gl G m Mint16signed CA._gCutsceneTimer 0)); [ | discriminate V ]. destruct (zs (gl G m Mint16signed CA._sCutsceneShot 0)); [ | discriminate V ].
  destruct (zu (gl G m Mint8unsigned CA._sObjectCutscene 0)); [ | discriminate V ]. destruct (zu (gl G m Mint8unsigned CA._gRecentCutscene 0)); [ | discriminate V ].
  repeat match type of V with match ?A with _ => _ end = Some _ => destruct A; try discriminate V end.
  injection V as <-. auto.
Qed.
(* what the slice's end leaves alone, the view among it *)
Lemma fxf_sv : forall m0 m, LvlSave.fxf lp bm m0 m -> OW.obj_w G bm m0 -> RenderKeep.phiw lp bm m0 ->
  (forall ch z, z + size_chunk ch <= 168 -> gl G m ch MS z = gl G m0 ch MS z)
  /\ (forall id b, existsb (Pos.eqb id) (MS :: LvlSave.NX) = false -> Genv.find_symbol G id = Some b -> forall ch z, Mem.load ch m b z = Mem.load ch m0 b z)
  /\ (forall id, In id kidf -> Pos.eqb id MS = false -> forall ch z, gl G m ch id z = gl G m0 ch id z)
  /\ rd_cut G m = rd_cut G m0 /\ HoldSame.SV0 lp pool m0 m /\ HoldSame.SF lp m0 m
  /\ (forall v, rd_view G m0 = Some v -> rd_view G m = Some v).
Proof.
  intros m0 m (F & _) O Ph.
  assert (Nb : forall id b, In id kidf -> Genv.find_symbol G id = Some b -> ~ LevelWalk.lvl_blk lp LvlSave.NX b).
  { intros id b I S (id' & I' & S'). rewrite (Genv.genv_vars_inj G _ _ S' S) in I'.
    pose proof (proj1 (forallb_forall _ _) nx_offf id I) as R. cbv beta in R. apply negb_true_iff in R.
    assert (X : existsb (Pos.eqb id) LvlSave.NX = true) by (apply existsb_exists; exists id; split; [ exact I' | apply Pos.eqb_refl ]). congruence. }
  assert (K : forall b, ~ LevelWalk.lvl_blk lp LvlSave.NX b -> b <> bm -> forall ch z, Mem.load ch m b z = Mem.load ch m0 b z).
  { intros b N Ne ch z. apply (LevelWalk.fx_load lp bm LvlSave.NX m0 m ch b z F). intros j _ [X | (X & _)]; contradiction. }
  assert (Kb : forall ch z, z + size_chunk ch <= 168 -> gl G m ch MS z = gl G m0 ch MS z).
  { intros ch z Z. unfold gl, MS. rewrite Hbm_sym, !CM.load_eq. apply (LevelWalk.fx_load lp bm LvlSave.NX m0 m ch bm z F).
    intros j Hj [X | (_ & X)]; [ | lia ]. exact (Nb MS bm ltac:(right; left; reflexivity) Hbm_sym X). }
  assert (Kg : forall id b, In id kidf -> Pos.eqb id MS = false -> Genv.find_symbol G id = Some b -> forall ch z, Mem.load ch m b z = Mem.load ch m0 b z).
  { intros id b I N S. apply K; [ exact (Nb id b I S) | exact (sym_ne lp _ _ _ _ S Hbm_sym N) ]. }
  assert (Kd : forall b, Ple (Genv.genv_next G) b -> forall ch z, Mem.load ch m b z = Mem.load ch m0 b z).
  { intros b N. apply K; [ intros (id & _ & S); exact (sym_lt lp _ _ S N) | intros ->; exact (sym_lt lp _ _ Hbm_sym N) ]. }
  assert (Gl : forall id, In id kidf -> Pos.eqb id MS = false -> forall ch z, gl G m ch id z = gl G m0 ch id z).
  { intros id I N ch z. unfold gl. destruct (Genv.find_symbol G id) as [b|] eqn:S; [ | reflexivity ]. rewrite !CM.load_eq. exact (Kg id b I N S ch z). }
  assert (Cu : rd_cut G m = rd_cut G m0).
  { unfold rd_cut. rewrite (Gl CA._gCamera) by (try inl; reflexivity). destruct (gl G m0 Mint32 CA._gCamera 0) as [[| | | | | b o]|] eqn:E; try reflexivity.
    unfold gl in E. destruct (Genv.find_symbol G CA._gCamera) as [bg|] eqn:Sg; [ | discriminate E ]. rewrite CM.load_eq in E.
    rewrite !CM.load_eq, (Kd b (cam_dyn lp bm m0 Ph bg b o Sg E)). reflexivity. }
  assert (Un : rd_unl G m = rd_unl G m0).
  { unfold rd_unl. rewrite !(Gl save_file._gCurrSaveFileNum), !(Gl save_file._gCurrCourseNum) by first [ inl | reflexivity ].
    destruct (zs (gl G m0 Mint16signed save_file._gCurrSaveFileNum 0)); [ | reflexivity ]. destruct (zs (gl G m0 Mint16signed save_file._gCurrCourseNum 0)); [ | reflexivity ].
    rewrite (Gl save_file._gSaveBuffer) by first [ inl | reflexivity ]. reflexivity. }
  assert (S : HoldSame.SV0 lp pool m0 m).
  { constructor.
    - intros id b I. apply Kg; destruct I as [<- | [<- | [<- | [<- | []]]]]; first [ inl | reflexivity ].
    - intros ch z Z. apply Kb. unfold M_ACT, M_ST in Z. destruct Z as [(-> & ->) | (-> & ->)]; cbn [size_chunk]; lia.
    - apply HoldSame.sp_pd. intros ch k d _. apply (Kg OLP._gObjectPool pool); [ inl | reflexivity | exact Hp ]. }
  assert (Sf : HoldSame.SF lp m0 m).
  { apply (sc_sf lp bm m0 m O). intros ch b z [(id & Hi & Sb) | (no & (bg & Sg & L) & _)].
    - revert ch z. apply (Kg id b); [ | | exact Sb ]; repeat (destruct Hi as [<- | Hi]; [ first [ inl | reflexivity ] | ]); destruct Hi.
    - exact (Kd b (pool_dyn lp bm m0 O bg b no Sg L) ch z). }
  split; [ exact Kb | split; [ | split; [ exact Gl | split; [ exact Cu | split; [ exact S | split; [ exact Sf | ] ] ] ] ] ].
  { intros id b N S0. cbn [existsb] in N. apply orb_false_iff in N as (N1 & N2). apply K; [ | exact (sym_ne lp _ _ _ _ S0 Hbm_sym N1) ].
    intros (id' & I' & S'). rewrite (Genv.genv_vars_inj G _ _ S' S0) in I'.
    assert (X : existsb (Pos.eqb id) LvlSave.NX = true) by (apply existsb_exists; exists id; split; [ exact I' | apply Pos.eqb_refl ]). congruence. }
  intros v V. destruct (view_t lp pool la Hp Hl m0 v V) as (T0 & X0 & Z0).
    destruct (view_cam m0 v V) as (Q2 & Q3 & Q4 & Q5).
    assert (Q1 : rd_cut G m = Some (v_cut v)) by (rewrite Cu; exact (SavePin.view_cut G m0 v V)).
    rewrite <- (Gl TS ltac:(inl) eq_refl) in T0. rewrite <- (Gl CA._gCutsceneTimer ltac:(inl) eq_refl) in Q2. rewrite <- (Gl CA._sCutsceneShot ltac:(inl) eq_refl) in Q3.
    rewrite <- (Gl CA._sObjectCutscene ltac:(inl) eq_refl) in Q4. rewrite <- (Gl CA._gRecentCutscene ltac:(inl) eq_refl) in Q5.
    rewrite <- (Kb Mfloat32 M_PX) in X0 by (vm_compute; discriminate). rewrite <- (Kb Mfloat32 M_PZ) in Z0 by (vm_compute; discriminate).
    rewrite (sv_view0 lp bm SafeB pool la Hp Hl m0 m v _ _ _ _ _ _ O S V Un T0 X0 Z0 Q1 Q2 Q3 Q4 Q5). destruct v; reflexivity.
Qed.
Lemma fxf_HH : forall m0 m, LvlSave.fxf lp bm m0 m -> OW.obj_w G bm m0 -> RenderKeep.phiw lp bm m0 -> HH Sb m0 -> HH Sb m.
Proof.
  intros m0 m Ff O Ph H. pose proof (proj2 Ff) as Fb. destruct (fxf_sv m0 m Ff O Ph) as (Kb & _ & Gl & Cu & S & Sf & Vw).
  destruct H as (Hc & By & Ts & X). destruct By as ((v & V & B) & P).
  pose proof Hc as (((_ & v1 & p1 & V1 & _ & Hv & _) & _) & _). rewrite V in V1. injection V1 as <-.
  destruct (view_t lp pool la Hp Hl m0 v V) as (T0 & X0 & Z0).
  pose proof (Vw v V) as W.
  assert (Gp : gplat G m = gplat G m0) by (apply (Gl PLA); [ inl | reflexivity ]).
  assert (Ci : SavePin.cam_pin G m0 -> SavePin.cam_pin G m).
  { intros ((f & L & D) & N). split; [ | unfold SavePin.cut_no, SavePin.rd_obj in *; rewrite Cu, (Gl CA._sObjectCutscene) by first [ inl | reflexivity ]; exact N ]. unfold gl in L. destruct (Genv.find_symbol G CA._gCameraMovementFlags) as [bf|] eqn:Sf0; [ | discriminate L ]. rewrite CM.load_eq in L.
    destruct (Fb bf Sf0 f L) as (f' & L' & E). exists f'. unfold gl. rewrite Sf0, CM.load_eq, E, Cu. exact (conj L' D). }
  split; [ | split; [ split | split ] ].
  - apply (hs_core lp pool la Hp Hl m0 m v v S Sf Hc V W Hv eq_refl (fun U0 H0 => conj U0 H0)).
    intros (P1 & P2 & P3 & P4). split; [ exact (sv_sav0 lp pool m0 m S P1) | split; [ exact (Ci P2) | ] ].
    assert (Vv : forall w0, rd_view G m = Some w0 -> w0 = v) by (intros w0 W0; rewrite W in W0; injection W0 as <-; reflexivity).
    split; [ apply (SavePin.low_gl G m0 m); [ | intros w0 W0 A0; rewrite (Vv w0 W0) in A0; exists v; auto | exact P3 ]
      | apply (SavePin.same_y_gl G m0 m); [ | exact (sv_hob lp pool Hp m0 m S) | intros w0 W0 A0; rewrite (Vv w0 W0) in A0; exists v; auto | exact P4 ] ].
    all: intros x0 L0; unfold SavePin.hgt in *; change level_update._gMarioStates with MS in *; rewrite Kb by (vm_compute; discriminate); exact L0.
  - exists v. split; [ exact W | ]. unfold platv in *. rewrite Gp. exact B.
  - exact (hs_PL lp pool la Hl m0 m S Gp P).
  - destruct Ts as (v1 & V1 & T1). rewrite V in V1. injection V1 as <-. exists v. exact (conj W T1).
  - destruct X as [X | X]; [ left; exact (hs_S1 lp pool la Hl m0 m v v S Sf V W eq_refl X) | right ].
    rewrite (tsa_bit lp m (v_time v)); [ rewrite <- (tsa_bit lp m0 _ T0); exact X | ]. rewrite (Gl TS) by (try inl; reflexivity). exact T0.
Qed.
Lemma nx_ow : forall m m', LevelWalk.fx lp bm LevelGvars.lvl_safe_gvars m m' -> OW.obj_w G bm m -> OW.obj_w G bm m'.
Proof.
  intros m m' F O. exact (PollKeep.fx_obj_w lp bm Hbm_sym LevelGvars.lvl_safe_gvars m m'
    (RenderKeep.avoid_of PollKeep.ow_ids LevelGvars.lvl_safe_gvars ltac:(vm_compute; reflexivity)) ltac:(vm_compute; reflexivity)
    (RenderKeep.avoid_of (map BhvVM.v_s BhvVM.vm_tab ++ ObjWorld.BH3) LevelGvars.lvl_safe_gvars ltac:(vm_compute; reflexivity)) F O).
Qed.
(* HoldFrame's Hpost, from the camera's CAM *)
Theorem post_HB : forall m m', Fw m -> HH Se m -> LevelFlank.level_post_call lp m m' -> HF.HB lp bm bc oc0 SafeB pool la m'.
Proof.
  intros m m' (Ok & Ph & O) H C.
  destruct (linkorder_resolves_symbol lp level_update.prog level_update._sCurrPlayMode _ (linked12_LO_lvl lp H12) ltac:(vm_compute; reflexivity)) as (bp & Hbp).
  destruct (LvlSave.post_save lp H12 bm bc oc0 SafeB HSafeB_syms Hbm_sym Hbc_sym Hoc0 Hfloor bp Hbp m m' Huc Hphi_row C Ok Ph)
    as (m1 & m2 & N1 & S1' & Ok1 & Ph1 & Cs & Ok2 & Ph2 & E).
  pose proof (nx_ow m m1 S1' O) as O1. pose proof (Hcow m1 m2 Cs Ok1 Ph1 O1) as O2. pose proof (conj Ok1 (conj Ph1 O1)) as F1.
  pose proof (fx_HH lp bm Hbm_sym bc oc0 SafeB pool la Hp Hl Se LvlSave.NY m m1 ltac:(discriminate) ltac:(discriminate) ny_off N1 O Ph H) as H1.
  pose proof H1 as (Hc1 & B1 & T1 & X1 & (v & V & Rd)).
  destruct (Hcam m1 m2 v F1 H1 V Cs) as (w & R).
  pose proof (cam_HH m1 m2 v w O1 Ph1 (cam_foot m1 m2 F1 Cs) V Rd R (conj Hc1 (conj B1 (conj T1 X1)))) as H2.
  destruct E as [N2 | E]; [ left | right; exists bp; exact (conj Hbp E) ].
  exact (fxf_HH m2 m' N2 O2 Ph2 H2).
Qed.
End MEM.

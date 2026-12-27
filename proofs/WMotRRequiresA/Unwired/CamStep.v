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
(* FOUND: HoldFrame.Hpost as stated (from HH Sb alone) does NOT follow, the  *)
(* states are phantom:                                                       *)
(*   - shot clock = lid clock is allowed between frames, and the camera      *)
(*     then passes the lid (no_lead).  In the game the lid has just moved;   *)
(*   - a lid still at its start with a dialog cutscene on: the shot asks for *)
(*     a time stop, D0 forbids one.  In the game no lid is at its start here *)
(*     (nod0, known up to the unload, then dropped).                         *)
(* REPAIR: `ready` (nod0 and lead), to be carried by HH from St to Se.       *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require platform_displacement object_list_processor area level_update mario camera save_file surface_load.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates OsDmaFloor.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase RenderKeep FfWorld LevelWalk LevelGvars CamRows CamFootTable CamFootKit CamFootInst.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold HoldFrame HoldSame HoldBody HoldSteps.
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
    isin (v_cut w) STOPC = true \/ Z.testbit (v_time v) T_REQ = true /\ isin (v_cut v) STOPC = false;
  c_act : Z.testbit (v_time w) T_ACT = Z.testbit (v_time v) T_ACT }.

(* what the objects phase leaves, and HH's last stage does not say: no lid is
   still at its start, and the lid's clock is one ahead of the shot's *)
Definition lead (v : view) : bool :=
  negb (v_unl v && (v_cut v =? PREP)) || forallb (fun l => match lclk l with Some c => v_ctm v + 1 <=? c | None => true end) (v_lids v).
Definition ready (v : view) : bool := nod0 v && lead v.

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
  unfold ready, nod0, lead in Rd. rewrite U in Rd. cbn [negb orb andb] in Rd. apply andb_prop in Rd as [N Ld].
  pose proof (proj1 (forallb_forall _ _) N l I) as N0. cbv beta in N0. apply negb_true_iff in N0. rewrite N0 in K. cbn [negb orb andb] in K.
  unfold d2 in K. apply andb_prop in K as [H K]. split; [ exact H | ].
  destruct (lclk l) as [c|] eqn:Ec; [ | discriminate K ]. exists c. split; [ reflexivity | ].
  assert (Rc : 0 <= c <= 142) by (unfold lclk in Ec; rewrite L in Ec; exact (clk_le _ _ _ _ Ec)).
  split; [ exact Rc | split; [ exact K | ] ]. intros E. rewrite E, Z.eqb_refl in Ld. cbn [negb orb] in Ld.
  pose proof (proj1 (forallb_forall _ _) Ld l I) as M. cbv beta in M. rewrite Ec in M. apply Z.leb_le. exact M.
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
  - destruct (Z.testbit (v_time w) T_REQ) eqn:T; [ | reflexivity ]. cbn [implb].
    destruct (c_req _ _ C T) as [X | (X & Y)]; [ rewrite X; apply orb_true_r | ].
    match goal with K : implb (Z.testbit (v_time v) T_REQ) _ = true |- _ => rewrite X, Y in K; cbn [implb] in K; rewrite orb_false_r in K; rewrite K end. reflexivity.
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
  r_xz : forall z, z = M_PX \/ z = M_PZ -> gl G m Mfloat32 MS z = gl G m0 Mfloat32 MS z;
  r_t : zu (gl G m Mint32 TS 0) = Some (v_time w);
  r_cut : rd_cut G m = Some (v_cut w);
  r_ctm : zs (gl G m Mint16signed CA._gCutsceneTimer 0) = Some (v_ctm w);
  r_shot : zs (gl G m Mint16signed CA._sCutsceneShot 0) = Some (v_shot w);
  r_obj : zu (gl G m Mint8unsigned CA._sObjectCutscene 0) = Some (v_obj w);
  r_rec : zu (gl G m Mint8unsigned CA._gRecentCutscene 0) = Some (v_rec w);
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
  - exact (r_ms _ _ _ _ R).
  - intros ch k d _. apply (K OLP._gObjectPool pool); [ inl | exact Hp ].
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
  - apply (hs_core lp pool la Hp Hl m0 m v w S Sf Hc V W (cam_holdv v w C Hv Al Rd) Li). intros Uw Hw. rewrite U in Uw. split; [ exact Uw | ].
    destruct (held v) eqn:H; [ rewrite (c_held v w C H) in Hw; discriminate Hw | reflexivity ].
  - exists w. split; [ exact W | ]. rewrite E2, E1, Al, We, Gp. unfold platv in *. rewrite (cam_gate v w C Hv Al Rd), Pv. reflexivity.
  - exact (hs_PL lp pool la Hl m0 m S Gp P).
  - destruct Ts as (v1 & V1 & T1). rewrite V in V1. injection V1 as <-. exists w. rewrite E3. exact (conj W T1).
  - destruct X as [X | X]; [ left; exact (S' X) | right ]. rewrite (tsa_bit lp m _ (r_t _ _ _ _ R)), (c_act _ _ C).
    destruct (view_t lp pool la Hp Hl m0 v V) as (T0 & _). rewrite <- (tsa_bit lp m0 _ T0). exact X.
Qed.

(* ---- 3. the rest of the level phase's second slice ---- *)
(* the HUD, and the warps and pause, write no cell of H but gSaveBuffer *)
Definition offs : list ident := filter (fun id => negb (Pos.eqb id save_file._gSaveBuffer)) (OLP._gObjectPool :: MS :: kids).
Definition off_ok (Xs : list ident) : bool := forallb (fun id => negb (existsb (Pos.eqb id) Xs)) offs.
Lemma lvl_off : off_ok LevelGvars.lvl_safe_gvars && off_ok LevelGvars.level_gvars = true
  /\ existsb (Pos.eqb save_file._gSaveBuffer) LevelGvars.lvl_safe_gvars = true.
Proof. vm_compute. split; reflexivity. Qed.
Lemma view_c : forall m v, rd_view G m = Some v -> rd_cut G m = Some (v_cut v)
  /\ zs (gl G m Mint16signed CA._gCutsceneTimer 0) = Some (v_ctm v) /\ zs (gl G m Mint16signed CA._sCutsceneShot 0) = Some (v_shot v)
  /\ zu (gl G m Mint8unsigned CA._sObjectCutscene 0) = Some (v_obj v) /\ zu (gl G m Mint8unsigned CA._gRecentCutscene 0) = Some (v_rec v).
Proof.
  intros m v V. unfold rd_view in V. rewrite Hp, Hl in V.
  repeat match type of V with match ?A with _ => _ end = Some _ => destruct A eqn:?; try discriminate V end.
  injection V as <-. cbn [v_cut v_ctm v_shot v_obj v_rec]. repeat split; assumption || reflexivity.
Qed.
Theorem fx_sav : forall Xs m0 m v, off_ok Xs = true -> LevelWalk.fx lp bm Xs m0 m -> rd_unl G m = rd_unl G m0 ->
  OW.obj_w G bm m0 -> RenderKeep.phiw lp bm m0 -> rd_view G m0 = Some v -> HH Sb m0 -> HH Sb m /\ rd_view G m = Some v.
Proof.
  intros Xs m0 m v Q F Un O Ph V H.
  assert (Nb : forall id b, In id offs -> Genv.find_symbol G id = Some b -> ~ LevelWalk.lvl_blk lp Xs b).
  { intros id b I S (id' & I' & S'). rewrite (Genv.genv_vars_inj G _ _ S' S) in I'.
    pose proof (proj1 (forallb_forall _ _) Q id I) as R. cbv beta in R. apply negb_true_iff in R.
    assert (X : existsb (Pos.eqb id) Xs = true) by (apply existsb_exists; exists id; split; [ exact I' | apply Pos.eqb_refl ]). congruence. }
  assert (K : forall b, ~ LevelWalk.lvl_blk lp Xs b -> b <> bm -> forall ch z, Mem.load ch m b z = Mem.load ch m0 b z).
  { intros b N Ne ch z. apply (LevelWalk.fx_load lp bm Xs m0 m ch b z F). intros j _ [X | (X & _)]; contradiction. }
  assert (Kg : forall id b, In id offs -> Pos.eqb id MS = false -> Genv.find_symbol G id = Some b -> forall ch z, Mem.load ch m b z = Mem.load ch m0 b z).
  { intros id b I N S. apply K; [ exact (Nb id b I S) | ]. intros ->. rewrite (Genv.genv_vars_inj G _ _ S Hbm_sym) in N. discriminate N. }
  assert (Kd : forall b, Ple (Genv.genv_next G) b -> forall ch z, Mem.load ch m b z = Mem.load ch m0 b z).
  { intros b N. apply K; [ intros (id & _ & S) | intros ->; pose proof Hbm_sym as S ];
      pose proof (Genv.genv_symb_range G _ S) as Z; unfold Ple, Plt in *; lia. }
  assert (Kb : forall ch z, z + size_chunk ch <= 168 -> gl G m ch MS z = gl G m0 ch MS z).
  { intros ch z Z. unfold gl, MS. rewrite Hbm_sym, !CM.load_eq. apply (LevelWalk.fx_load lp bm Xs m0 m ch bm z F). intros j Hj [X | (_ & X)]; [ | lia ].
    refine (Nb MS bm _ Hbm_sym X). inl. }
  assert (Gg : forall ch id z, In id offs -> Pos.eqb id MS = false -> gl G m ch id z = gl G m0 ch id z).
  { intros ch id z I N. unfold gl. destruct (Genv.find_symbol G id) as [b|] eqn:S; [ | reflexivity ]. rewrite !CM.load_eq. exact (Kg id b I N S ch z). }
  assert (Sv : SV0 lp pool m0 m).
  { constructor.
    - intros id b I. apply Kg; destruct I as [<- | [<- | [<- | [<- | []]]]]; first [ inl | reflexivity ].
    - intros ch z Z. apply Kb. unfold M_ACT, M_ST in Z. destruct ch; cbn [size_chunk]; lia.
    - intros ch k d _. apply (Kg OLP._gObjectPool pool); [ inl | reflexivity | exact Hp ]. }
  assert (Sf : SF lp m0 m).
  { apply (sc_sf lp bm m0 m O). intros ch b z [(id & Hi & Sb) | (no & (bg & Sg & L) & _)].
    - apply (Kg id b); [ | | exact Sb ]; repeat (destruct Hi as [<- | Hi]; [ first [ inl | reflexivity ] | ]); destruct Hi.
    - exact (Kd b (pool_dyn lp bm m0 O bg b no Sg L) ch z). }
  destruct (view_t lp pool la Hp Hl m0 v V) as (T0 & X0 & Z0).
  assert (Rc : rd_cut G m = rd_cut G m0).
  { unfold rd_cut. rewrite Gg by (first [ inl | reflexivity ]). destruct (gl G m0 Mint32 CA._gCamera 0) as [[| | | | | b o]|] eqn:E; try reflexivity.
    unfold gl in E. destruct (Genv.find_symbol G CA._gCamera) as [bg|] eqn:Sg; [ | discriminate E ]. rewrite CM.load_eq in E.
    rewrite !CM.load_eq, (Kd b (cam_dyn lp bm m0 Ph bg b o Sg E)). reflexivity. }
  assert (W : rd_view G m = Some v).
  { destruct (view_c m0 v V) as (A1 & A2 & A3 & A4 & A5).
    rewrite (sv_view0 lp bm SafeB pool la Hp Hl m0 m v (v_time v) (v_cut v) (v_ctm v) (v_shot v) (v_obj v) (v_rec v) O Sv V Un);
      [ destruct v; reflexivity | | | | | | | | ];
      first [ rewrite Kb by (cbv; discriminate) | rewrite Rc | rewrite Gg by (first [ inl | reflexivity ]) ]; assumption. }
  split; [ | exact W ]. destruct H as (Hc & ((v1 & V1 & B1) & P) & (v2 & V2 & T2) & X). rewrite V in V1, V2. injection V1 as <-. injection V2 as <-.
  assert (Gp : gplat G m = gplat G m0) by (apply (Gg Mint32 PLA 0); [ inl | reflexivity ]).
  pose proof Hc as (((_ & v1 & p1 & V1 & _ & Hv & _) & _) & _). rewrite V in V1. injection V1 as <-.
  split; [ exact (hs_core lp pool la Hp Hl m0 m v v Sv Sf Hc V W Hv eq_refl (fun a b => conj a b)) | split; [ split | split ] ].
  - exists v. rewrite Gp. exact (conj W B1).
  - exact (hs_PL lp pool la Hl m0 m Sv Gp P).
  - exists v. exact (conj W T2).
  - destruct X as [X | X]; [ left; exact (hs_S1 lp pool la Hl m0 m v v Sv Sf V W eq_refl X) | right ].
    rewrite (tsa_bit lp m (v_time v)); [ rewrite <- (tsa_bit lp m0 _ T0); exact X | ]. rewrite Gg by (first [ inl | reflexivity ]). exact T0.
Qed.

(* THE SLICE: HUD, camera, warps and pause (LevelKeep.post_split cuts the real
   level_post_call so, with these footprints).  Its premises, each at its place:
     ready     from the objects phase (REPAIR above);
     camr      what update_camera does to the shared cells (NOT PROVED).  From
       every state it is FALSE: with CAM_MOVE_INIT_CAMERA set in a cutscene,
       init_camera zeroes the cutscene and leaves timer and shot.  Only
       reset_camera sets the flag, and no cutscene plays then: whoever proves
       camr needs `flag clear or cutscene 0` carried;
     the two rd_unl: the HUD's is true of the code (it calls no save function),
       only the footprint is coarse.  The warps' is FALSE at one real step:
       initiate_delayed_warp at WARP_OP_GAME_OVER runs save_file_reload, which
       copies the backup save over the live one (level_update.c:837). *)
Theorem post_HH : forall m m1 m2 m' v,
  OW.obj_w G bm m -> RenderKeep.phiw lp bm m -> LevelWalk.fx lp bm LevelGvars.lvl_safe_gvars m m1 ->
  OW.obj_w G bm m1 -> RenderKeep.phiw lp bm m1 -> CamRows.cam_fp lp m1 m2 ->
  OW.obj_w G bm m2 -> RenderKeep.phiw lp bm m2 -> LevelWalk.fx lp bm LevelGvars.level_gvars m2 m' ->
  rd_view G m = Some v -> ready v = true ->
  rd_unl G m1 = rd_unl G m -> (exists w, camr m1 m2 v w) -> rd_unl G m' = rd_unl G m2 ->
  HH Sb m -> HH Sb m'.
Proof.
  intros m m1 m2 m' v O Ph F1 O1 Ph1 Fc O2 Ph2 F2 V Rd U1 (w & R) U2 H.
  destruct (andb_prop _ _ (proj1 lvl_off)) as (Q1 & Q2).
  destruct (fx_sav _ m m1 v Q1 F1 U1 O Ph V H) as (H1 & V1).
  pose proof (cam_HH m1 m2 v w O1 Ph1 Fc V1 Rd R H1) as H2.
  pose proof H2 as ((((_ & v2 & p2 & V2 & _) & _) & _) & _).
  exact (proj1 (fx_sav _ m2 m' v2 Q2 F2 U2 O2 Ph2 V2 H2)).
Qed.
End MEM.

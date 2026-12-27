(* ======================================================================= *)
(* HoldSame.v -- a step that leaves alone what clause H reads keeps every    *)
(* stage of HoldFrame.HH.                                                    *)
(*   SV       the view's cells (but gTimeStopState and Mario's state x, z)   *)
(*   SC       the surface half: partition heads, the block of the pools      *)
(*   sv_view  the view after the step: only those three cells may move       *)
(*   hs_HH    SV, SC, same gMarioPlatform, same x, z and time bits: HH is    *)
(*            kept at every stage                                            *)
(*   off_hs   a step that changes only blocks H never reads is such a step   *)
(*   cam_dyn  the camera's block is no global's (cam_pins, cam_w)            *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require platform_displacement object_list_processor area level_update mario camera save_file surface_load.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase ObjLoop RenderKeep ClearKeep PollKeep FfWorld UnloadSi.
From SM64.Proofs.WMotRRequiresA Require Import LidHold HoldFrame.
From SM64.Proofs.WMotRRequiresA Require LidPlace LidUnl LidUpd LidView LidSurf SurfMore SavePin.
From SM64.Proofs.WMotRRequiresA Require SurfLists SurfLeaves SurfAdd.
From SM64.Proofs.WMotRRequiresA Require FloorTop.
Import ListNotations.
Local Open Scope Z_scope.
Module HF := HoldFrame.
Module LU := LidUpd.
Notation u := Ptrofs.unsigned.
Local Opaque CM.load.
Set Default Timeout 40.

(* the slot's cells H may read: not the graph node (below 16), the collision
   cells, the platform field, nor the animation frame (64 .. 71: the render
   call writes it in Mario's slot, HoldRend) *)
Definition pd (d n : Z) : Prop := 16 <= d /\ (d + n <= 64 \/ 72 <= d /\ d + n <= 112 \/ 116 <= d /\ d + n <= 118 \/ 136 <= d /\ d + n <= 156
  \/ 160 <= d /\ d + n <= 400 \/ 404 <= d /\ d + n <= 532 \/ 536 <= d /\ d + n <= 608).
(* the cells H DOES read, in a slot; besides them throwMatrix (80), which a
   step may also set to NULL (the drawing code does, HoldRest) *)
Definition rdc : list (Z * Z) := [(44, 56); (96, 104); (116, 118); (140, 144); (160, 172); (176, 180); (184, 188); (208, 220); (228, 232); (252, 260); (304, 312); (324, 328); (332, 336); (340, 344); (360, 364); (368, 372); (396, 400); (460, 464); (504, 512); (520, 528); (540, 604)].
Definition pr (d n : Z) : Prop := exists a b, In (a, b) rdc /\ a <= d /\ d + n <= b.
Definition prb (d n : Z) : bool := existsb (fun p => (fst p <=? d) && (d + n <=? snd p)) rdc.
Lemma prb_ok : forall d n, prb d n = true -> pr d n.
Proof.
  intros d n H. apply existsb_exists in H as ((a & b) & I & H). apply andb_prop in H as (A & B). cbn [fst snd] in A, B.
  exists a, b. split; [ exact I | split; apply Z.leb_le; assumption ].
Qed.
Lemma pr_pd : forall d n, 0 < n -> pr d n -> pd d n.
Proof.
  intros d n N (a & b & I & A & B). unfold pd. cbn [In rdc] in I.
  repeat (destruct I as [I | I]; [ injection I as <- <-; lia | ]). destruct I.
Qed.
Definition PdK (d : Z) : Prop := 44 <= d < 56 \/ 96 <= d < 104 \/ 116 <= d < 118 \/ 140 <= d < 144 \/ 160 <= d < 172 \/ 176 <= d < 180 \/ 184 <= d < 188 \/ 208 <= d < 220 \/ 228 <= d < 232 \/ 252 <= d < 260 \/ 304 <= d < 312 \/ 324 <= d < 328 \/ 332 <= d < 336 \/ 340 <= d < 344 \/ 360 <= d < 364 \/ 368 <= d < 372 \/ 396 <= d < 400 \/ 460 <= d < 464 \/ 504 <= d < 512 \/ 520 <= d < 528 \/ 540 <= d < 604.
Definition vids : list ident := [save_file._gCurrSaveFileNum; save_file._gCurrCourseNum; save_file._gSaveBuffer;
  OLP._gMarioObject; OLP._gObjectListArray; camera._gCamera; camera._gCutsceneTimer; camera._sCutsceneShot; camera._sObjectCutscene; camera._gRecentCutscene; camera._gCameraMovementFlags].
(* the same without the camera's cells: the camera changes those (CamStep) *)
Definition vid0 : list ident := [save_file._gCurrSaveFileNum; save_file._gCurrCourseNum;
  OLP._gMarioObject; OLP._gObjectListArray].
(* membership in a list of names *)
Ltac inl := apply OP.existsb_in; vm_compute; reflexivity.
Definition TS : ident := OLP._gTimeStopState.
Definition PLA : ident := platform_displacement._gMarioPlatform.
Definition MS : ident := level_update._gMarioStates.
(* the view with another time word and another state x, z *)
Definition mk (v : view) (t : Z) (x z : float32) : view :=
  {| v_unl := v_unl v; v_act := v_act v; v_st := v_st v; v_sx := x; v_sz := z; v_ox := v_ox v; v_oz := v_oz v;
     v_time := t; v_cut := v_cut v; v_ctm := v_ctm v; v_shot := v_shot v; v_obj := v_obj v; v_rec := v_rec v;
     v_lids := v_lids v; v_buds := v_buds v |}.
Definition same_t (t t' : Z) : Prop := Z.testbit t' T_REQ = Z.testbit t T_REQ /\ Z.testbit t' T_ACT = Z.testbit t T_ACT.

Lemma mk_time : forall v t, mk v t (v_sx v) (v_sz v) = with_time v t.
Proof. reflexivity. Qed.
Lemma holdv_t : forall v t, Z.testbit t T_REQ = Z.testbit (v_time v) T_REQ -> Z.testbit t T_ACT = Z.testbit (v_time v) T_ACT ->
  holdv (with_time v t) = holdv v /\ held (with_time v t) = held v /\ gate (with_time v t) = gate v /\ tsoff (with_time v t) = tsoff v
  /\ gent (with_time v t) = gent v /\ nod0 (with_time v t) = nod0 v.
Proof.
  intros v t R A.
  assert (Hd : held (with_time v t) = held v) by (unfold held, bitoff; cbn -[Z.testbit T_REQ T_ACT]; rewrite R; reflexivity).
  assert (D0 : forall l, d0 (with_time v t) l = d0 v l) by (intros l; unfold d0, box, bitoff; cbn -[Z.testbit T_REQ T_ACT]; rewrite R, A; reflexivity).
  assert (LO : forall l, lid_ok (with_time v t) l = lid_ok v l).
  { intros l. unfold lid_ok, d2. rewrite D0, Hd. unfold box, bitoff. cbn -[Z.testbit T_REQ T_ACT]. rewrite R, A. reflexivity. }
  split; [ | split; [ exact Hd | split; [ | split; [ | split ] ] ] ].
  - unfold holdv. change (v_lids (with_time v t)) with (v_lids v).
    assert (E : forallb (lid_ok (with_time v t)) (v_lids v) = forallb (lid_ok v) (v_lids v)).
    { induction (v_lids v) as [| a r IH]; [ reflexivity | ]. cbn [forallb]. rewrite LO, IH. reflexivity. }
    rewrite E. cbn [v_time with_time v_cut v_ctm v_shot v_act v_buds]. rewrite R. reflexivity.
  - unfold gate. change (v_lids (with_time v t)) with (v_lids v). change (v_ox (with_time v t)) with (v_ox v). change (v_oz (with_time v t)) with (v_oz v).
    change (v_unl (with_time v t)) with (v_unl v). change (entry (with_time v t)) with (entry v). f_equal. f_equal.
    induction (v_lids v) as [| a r IH]; [ reflexivity | ]. cbn [existsb]. rewrite D0, IH. reflexivity.
  - unfold tsoff, bitoff. cbn -[Z.testbit T_REQ T_ACT]. rewrite A. reflexivity.
  - unfold gent. rewrite Hd. reflexivity.
  - unfold nod0. change (v_lids (with_time v t)) with (v_lids v). change (v_unl (with_time v t)) with (v_unl v). f_equal.
    induction (v_lids v) as [| a r IH]; [ reflexivity | ]. cbn [forallb]. rewrite D0, IH. reflexivity.
Qed.

Lemma pdk_in : forall d, PdK d -> exists p, In p rdc /\ fst p <= d < snd p.
Proof.
  assert (X : forall a b d, In (a, b) rdc -> a <= d < b -> exists p, In p rdc /\ fst p <= d < snd p) by (intros a b d I H; exists (a, b); exact (conj I H)).
  intros d H. unfold PdK in H.
  repeat (destruct H as [H | H]; [ refine (X _ _ d _ H); cbn [In rdc]; clear; tauto | ]). refine (X _ _ d _ H); cbn [In rdc]; clear; tauto.
Qed.
(* two of the ranges are the same or do not touch *)
Lemma rdc_sep : forall p q, In p rdc -> In q rdc -> p = q \/ snd p < fst q \/ snd q < fst p.
Proof.
  assert (B : forallb (fun p => forallb (fun q => (fst p =? fst q) && (snd p =? snd q) || (snd p <? fst q) || (snd q <? fst p)) rdc) rdc = true)
    by (vm_compute; reflexivity).
  intros p q I J. pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) B p I) q J) as H. cbv beta in H.
  apply orb_true_iff in H as [H | H]; [ apply orb_true_iff in H as [H | H] | ].
  - left. apply andb_prop in H as (A & C). apply Z.eqb_eq in A, C. destruct p, q. cbn [fst snd] in A, C. congruence.
  - right. left. apply Z.ltb_lt. exact H.
  - right. right. apply Z.ltb_lt. exact H.
Qed.
Lemma pd_K : forall d n, (forall i, d <= i < d + n -> PdK i) -> 0 < n -> pr d n.
Proof.
  intros d n H P. destruct (pdk_in d (H d ltac:(lia))) as (p & I & A). exists (fst p), (snd p).
  split; [ destruct p; exact I | split; [ lia | ] ]. destruct (Z_le_gt_dec (d + n) (snd p)) as [L | L]; [ exact L | exfalso ].
  destruct (pdk_in (snd p) (H (snd p) ltac:(lia))) as (q & J & B). destruct (rdc_sep p q I J) as [E | [E | E]]; [ subst q | | ]; lia.
Qed.

Section HS.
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
Notation core := (HF.core lp).
Notation S1 := (HF.S1 lp pool la).
Notation r9 := (HF.r9 pool la).
Notation act0 := (HF.act0 pool).
Notation dead := (HF.dead lp).
Notation stat0 := (HF.stat0 lp).
Notation PL := (HF.PL lp pool la).

(* ---- 1. the cells ---- *)
Definition SP (m0 m : mem) : Prop :=
  (forall ch k d, pr d (size_chunk ch) -> Mem.load ch m pool (k * OW.OSZ + d) = Mem.load ch m0 pool (k * OW.OSZ + d))
  /\ forall k, Mem.load Mint32 m pool (k * OW.OSZ + 80) = Mem.load Mint32 m0 pool (k * OW.OSZ + 80)
        \/ Mem.load Mint32 m pool (k * OW.OSZ + 80) = Some (Vint (Int.repr 0)).
Lemma sp_pd : forall m0 m, (forall ch k d, pd d (size_chunk ch) -> Mem.load ch m pool (k * OW.OSZ + d) = Mem.load ch m0 pool (k * OW.OSZ + d)) -> SP m0 m.
Proof.
  intros m0 m H. split; [ intros ch k d D; exact (H ch k d (pr_pd d _ (Z.gt_lt _ _ (size_chunk_pos ch)) D)) | ].
  intros k. left. apply H. unfold pd. cbn [size_chunk]. lia.
Qed.
Record SV (m0 m : mem) : Prop := {
  sv_g : forall id b, In id vids -> Genv.find_symbol G id = Some b -> forall ch z, Mem.load ch m b z = Mem.load ch m0 b z;
  sv_a : forall ch z, ch = Mint32 /\ z = M_ACT \/ ch = Mint16unsigned /\ z = M_ST -> gl G m ch MS z = gl G m0 ch MS z;
  sv_p : SP m0 m;
  sv_c : rd_cut G m = rd_cut G m0 }.
Record SV0 (m0 m : mem) : Prop := {
  s0_g : forall id b, In id vid0 -> Genv.find_symbol G id = Some b -> forall ch z, Mem.load ch m b z = Mem.load ch m0 b z;
  s0_a : forall ch z, ch = Mint32 /\ z = M_ACT \/ ch = Mint16unsigned /\ z = M_ST -> gl G m ch MS z = gl G m0 ch MS z;
  s0_p : SP m0 m }.
Lemma sv_sv0 : forall m0 m, SV m0 m -> SV0 m0 m.
Proof.
  intros m0 m [A B C D]. constructor; [ | exact B | exact C ]. intros id b I. apply A.
  repeat (destruct I as [<- | I]; [ inl | ]). destruct I.
Qed.
Local Coercion sv_sv0 : SV >-> SV0.
Definition SCc (m : mem) (b : block) (z : Z) : Prop :=
  (exists id, In id (surface_load._sSurfaceNodePool :: surface_load._sSurfacePool :: part_ids) /\ Genv.find_symbol G id = Some b)
  \/ (exists no, OW.gcell G surface_load._sSurfaceNodePool Mint32 (Vptr b no) m /\ u no <= z).
Definition SC (m0 m : mem) : Prop := forall ch b z, SCc m0 b z -> Mem.load ch m b z = Mem.load ch m0 b z.

Lemma svp_cm : forall m0 m ch k d, SV0 m0 m -> pr d (size_chunk ch) -> CM.load ch m pool (k * OW.OSZ + d) = CM.load ch m0 pool (k * OW.OSZ + d).
Proof. intros. rewrite !CM.load_eq. apply (proj1 (s0_p _ _ H)); assumption. Qed.
Lemma gl_eq0 : forall m0 m ch id z, SV0 m0 m -> In id vid0 -> gl G m ch id z = gl G m0 ch id z.
Proof. intros m0 m ch id z S I. unfold gl. destruct (Genv.find_symbol G id) as [b|] eqn:E; [ | reflexivity ]. rewrite !CM.load_eq. exact (s0_g _ _ S id b I E ch z). Qed.
Lemma gl_eq : forall m0 m ch id z, SV m0 m -> In id vids -> gl G m ch id z = gl G m0 ch id z.
Proof. intros m0 m ch id z S I. unfold gl. destruct (Genv.find_symbol G id) as [b|] eqn:E; [ | reflexivity ]. rewrite !CM.load_eq. exact (sv_g _ _ S id b I E ch z). Qed.
Lemma sv_sav0 : forall m0 m, SV0 m0 m -> SavePin.sav_pin G m0 -> SavePin.sav_pin G m.
Proof. intros m0 m S. apply SavePin.sav_pin_gl. intros x L. rewrite (gl_eq0 m0 m _ _ _ S); [ exact L | inl ]. Qed.
Lemma sv_cam : forall m0 m, SV m0 m -> SavePin.cam_pin G m0 -> SavePin.cam_pin G m.
Proof.
  intros m0 m S ((f & L & F) & N). split; [ | unfold SavePin.cut_no, SavePin.rd_obj in *; rewrite (sv_c _ _ S), (gl_eq m0 m _ _ _ S) by inl; exact N ].
  exists f. rewrite (sv_c _ _ S), (gl_eq m0 m _ _ _ S) by inl. exact (conj L F).
Qed.
Lemma sv_hob : forall m0 m, SV0 m0 m -> forall x, SavePin.hob G m0 x -> SavePin.hob G m x.
Proof.
  intros m0 m S x. apply SavePin.hob_mk.
  - intros y L. rewrite (gl_eq0 m0 m _ _ _ S); [ exact L | inl ].
  - intros p k Sp _ _ L. rewrite Hp in Sp. injection Sp as <-. rewrite (proj1 (s0_p _ _ S)) by (apply prb_ok; vm_compute; reflexivity). exact L.
Qed.
(* his height is not in SV: the platform move writes it *)
Lemma sv_sav : forall {c : Z} m0 m, SV m0 m -> (forall x, SavePin.hgt G m0 = Some x -> SavePin.hgt G m = Some x) ->
  SavePin.gates G m0 m -> SavePin.pins c G m0 -> SavePin.pins c G m.
Proof. intros c m0 m S Ky Ev. apply SavePin.pins_gl; [ | exact (sv_c _ _ S) | unfold SavePin.rd_obj; rewrite (gl_eq m0 m _ _ _ S) by inl; reflexivity | exact Ky | exact (sv_hob m0 m S) | exact Ev ]. intros id x [-> | ->] L; (rewrite (gl_eq m0 m _ _ _ S); [ exact L | inl ]). Qed.
Lemma ring_same : forall m0 m i, SV0 m0 m -> OW.ring_i m pool la i = OW.ring_i m0 pool la i.
Proof.
  intros m0 m i S. assert (Kl : forall z, OW.ld32 m la z = OW.ld32 m0 la z).
  { intros z. unfold OW.ld32. rewrite !CM.load_eq. apply (s0_g _ _ S OLP._gObjectListArray la); [ inl | exact Hl ]. }
  unfold OW.ring_i. rewrite Kl. destruct (OW.ld32 m0 la _); [ | reflexivity ].
  generalize (Vptr la (Ptrofs.repr (Z.of_nat i * OW.NODESZ))) as prev. generalize (Z.of_nat i * OW.NODESZ) as ho. generalize v as cur.
  assert (Kn : forall k d, d = OW.O_NEXT \/ d = OW.O_PREV -> OW.ld32 m pool (k * OW.OSZ + d) = OW.ld32 m0 pool (k * OW.OSZ + d)).
  { intros k d D. apply (svp_cm m0 m _ k _ S). apply prb_ok. destruct D as [-> | ->]; vm_compute; reflexivity. }
  induction OW.WFUEL as [| n IH]; intros cur ho prev; cbn [OW.ring_from]; [ reflexivity | ].
  destruct cur as [| | | | | b o]; try reflexivity.
  destruct (eq_block b la && Z.eqb (Ptrofs.unsigned o) ho); [ rewrite Kl; reflexivity | ].
  destruct (eq_block b pool); [ | reflexivity ].
  destruct (OW.slot_of (Ptrofs.unsigned o)) as [k|] eqn:E; [ | reflexivity ].
  destruct (PollKeep.slot_of_eq _ _ E) as (Eo & _). rewrite Eo, !Kn by auto.
  destruct (OW.ld32 m0 pool (k * OW.OSZ + OW.O_PREV)); [ | reflexivity ].
  destruct (OW.ld32 m0 pool (k * OW.OSZ + OW.O_NEXT)); [ | reflexivity ].
  destruct (OW.veqb _ prev); [ | reflexivity ]. rewrite IH. reflexivity.
Qed.
Lemma rings_same : forall m0 m, SV0 m0 m -> OW.rings m pool la = OW.rings m0 pool la.
Proof. intros m0 m S. unfold OW.rings. rewrite (map_ext _ _ (fun i => ring_same m0 m i S)). reflexivity. Qed.
Ltac pds := apply prb_ok; vm_compute; reflexivity.
Lemma runs_same : forall m0 m k id, SV0 m0 m -> OW.runs G pool m k id = OW.runs G pool m0 k id.
Proof. intros m0 m k id S. unfold OW.runs, OW.ld32. rewrite (svp_cm m0 m _ k _ S) by pds. reflexivity. Qed.
Lemma rr_same : forall m0 m i id, SV0 m0 m -> ring_runs G m pool la i id = ring_runs G m0 pool la i id.
Proof.
  intros m0 m i id S. unfold ring_runs. rewrite (ring_same m0 m i S). destruct (OW.ring_i m0 pool la i) as [l|]; [ | reflexivity ].
  f_equal. induction l as [| a l IH]; [ reflexivity | ]. cbn [filter]. rewrite (runs_same m0 m a id S), IH. reflexivity.
Qed.
Lemma lid_same : forall m0 m k, SV0 m0 m -> rd_lid m pool k = rd_lid m0 pool k.
Proof. intros m0 m k S. unfold rd_lid, OW.ld32. cbv zeta. rewrite !(svp_cm m0 m _ k _ S) by pds. reflexivity. Qed.
Lemma bud_same : forall m0 m k, SV0 m0 m -> rd_bud m pool k = rd_bud m0 pool k.
Proof. intros m0 m k S. unfold rd_bud. cbv zeta. rewrite !(svp_cm m0 m _ k _ S) by pds. reflexivity. Qed.

(* Mario's object is a slot of the pool *)
Lemma gmo_slot : forall m, OW.obj_w G bm m -> exists km, 0 <= km < OW.NSLOT /\ gl G m Mint32 OLP._gMarioObject 0 = Some (OW.slot_v pool km).
Proof.
  intros m (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & C).
  rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
  destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (k & I & L & _). exists k. split.
  - exact (LidView.ring_rng pool la m rs 0 k (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) ltac:(unfold OW.NLIST; lia) I).
  - unfold gl. rewrite E5, CM.load_eq. exact L.
Qed.

Lemma unl_same : forall m0 m, SV m0 m -> rd_unl G m = rd_unl G m0.
Proof.
  intros m0 m S. unfold rd_unl. rewrite (gl_eq m0 m _ save_file._gCurrSaveFileNum _ S), (gl_eq m0 m _ save_file._gCurrCourseNum _ S) by inl.
  destruct (zs (gl G m0 _ save_file._gCurrSaveFileNum 0)); [ | reflexivity ]. destruct (zs (gl G m0 _ save_file._gCurrCourseNum 0)); [ | reflexivity ].
  rewrite (gl_eq m0 m _ save_file._gSaveBuffer _ S) by inl. reflexivity.
Qed.
Lemma sv_view : forall m0 m v t x z, OW.obj_w G bm m0 -> SV m0 m -> rd_view G m0 = Some v ->
  zu (gl G m Mint32 TS 0) = Some t -> fs (gl G m Mfloat32 MS M_PX) = Some x -> fs (gl G m Mfloat32 MS M_PZ) = Some z ->
  rd_view G m = Some (mk v t x z).
Proof.
  intros m0 m v t x z O S V T X Z. destruct (gmo_slot m0 O) as (km & Hk & Mo).
  unfold rd_view in *. rewrite Hp, Hl in *. rewrite (unl_same m0 m S). unfold MS, TS in *.
  assert (GE : forall ch id z, In id vids -> gl G m ch id z = gl G m0 ch id z) by (intros; apply gl_eq; assumption).
  assert (E_gCurrSaveFileNum : forall ch z, gl G m ch save_file._gCurrSaveFileNum z = gl G m0 ch save_file._gCurrSaveFileNum z) by (intros; apply GE; inl).
  assert (E_gCurrCourseNum : forall ch z, gl G m ch save_file._gCurrCourseNum z = gl G m0 ch save_file._gCurrCourseNum z) by (intros; apply GE; inl).
  assert (E_gSaveBuffer : forall ch z, gl G m ch save_file._gSaveBuffer z = gl G m0 ch save_file._gSaveBuffer z) by (intros; apply GE; inl).
  assert (E_gMarioObject : forall ch z, gl G m ch OLP._gMarioObject z = gl G m0 ch OLP._gMarioObject z) by (intros; apply GE; inl).
  assert (E_gCutsceneTimer : forall ch z, gl G m ch camera._gCutsceneTimer z = gl G m0 ch camera._gCutsceneTimer z) by (intros; apply GE; inl).
  assert (E_sCutsceneShot : forall ch z, gl G m ch camera._sCutsceneShot z = gl G m0 ch camera._sCutsceneShot z) by (intros; apply GE; inl).
  assert (E_sObjectCutscene : forall ch z, gl G m ch camera._sObjectCutscene z = gl G m0 ch camera._sObjectCutscene z) by (intros; apply GE; inl).
  assert (E_gRecentCutscene : forall ch z, gl G m ch camera._gRecentCutscene z = gl G m0 ch camera._gRecentCutscene z) by (intros; apply GE; inl).
  rewrite E_gMarioObject.
  rewrite (sv_a _ _ S _ M_ACT), (sv_a _ _ S _ M_ST) by tauto. unfold MS. rewrite T, X, Z. rewrite Mo in V |- *.
  unfold OW.slot_v in V |- *. cbv beta iota in V |- *. rewrite Ptrofs.unsigned_repr in V |- * by (rewrite ObjLoop.maxu; unfold OW.NSLOT, OW.OSZ in *; lia).
  rewrite !(svp_cm m0 m _ km _ S) by pds. rewrite (sv_c _ _ S), !(rr_same m0 m _ _ S), E_gCutsceneTimer, E_sCutsceneShot, E_sObjectCutscene, E_gRecentCutscene.
  repeat match type of V with
  | match ring_runs _ _ _ _ 9 _ with Some _ => _ | None => None end = _ => fail 1
  | match ?A with _ => _ end = Some _ => destruct A; try discriminate V end.
  destruct (ring_runs G m0 pool la 9 OW.LIDS) as [lk|]; [ | discriminate V ]. destruct (ring_runs G m0 pool la 4 BUDS) as [bk|]; [ | discriminate V ].
  rewrite (map_ext _ _ (fun k => lid_same m0 m k S)), (map_ext _ _ (fun k => bud_same m0 m k S)).
  destruct (OW.all_some (map (rd_lid m0 pool) lk)); [ | discriminate V ]. destruct (OW.all_some (map (rd_bud m0 pool) bk)); [ | discriminate V ].
  injection V as <-. reflexivity.
Qed.
(* the view when the camera's cells move too *)
Lemma sv_view0 : forall m0 m v t cut ctm shot obj rec, OW.obj_w G bm m0 -> SV0 m0 m -> rd_view G m0 = Some v -> rd_unl G m = rd_unl G m0 ->
  zu (gl G m Mint32 TS 0) = Some t -> fs (gl G m Mfloat32 MS M_PX) = Some (v_sx v) -> fs (gl G m Mfloat32 MS M_PZ) = Some (v_sz v) ->
  rd_cut G m = Some cut -> zs (gl G m Mint16signed CA._gCutsceneTimer 0) = Some ctm -> zs (gl G m Mint16signed CA._sCutsceneShot 0) = Some shot ->
  zu (gl G m Mint8unsigned CA._sObjectCutscene 0) = Some obj -> zu (gl G m Mint8unsigned CA._gRecentCutscene 0) = Some rec ->
  rd_view G m = Some {| v_unl := v_unl v; v_act := v_act v; v_st := v_st v; v_sx := v_sx v; v_sz := v_sz v; v_ox := v_ox v; v_oz := v_oz v;
     v_time := t; v_cut := cut; v_ctm := ctm; v_shot := shot; v_obj := obj; v_rec := rec; v_lids := v_lids v; v_buds := v_buds v |}.
Proof.
  intros m0 m v t cut ctm shot obj rec O S V Un T X Z Q1 Q2 Q3 Q4 Q5. destruct (gmo_slot m0 O) as (km & Hk & Mo).
  unfold rd_view in *. rewrite Hp, Hl in *. rewrite Un. unfold MS, TS in *.
  rewrite (gl_eq0 m0 m _ OLP._gMarioObject _ S) by inl.
  rewrite (s0_a _ _ S _ M_ACT), (s0_a _ _ S _ M_ST) by tauto. unfold MS. rewrite T, X, Z, Q1, Q2, Q3, Q4, Q5. rewrite Mo in V |- *.
  unfold OW.slot_v in V |- *. cbv beta iota in V |- *. rewrite Ptrofs.unsigned_repr in V |- * by (rewrite ObjLoop.maxu; unfold OW.NSLOT, OW.OSZ in *; lia).
  rewrite !(svp_cm m0 m _ km _ S) by pds. rewrite !(rr_same m0 m _ _ S).
  repeat match type of V with
  | match ring_runs _ _ _ _ 9 _ with Some _ => _ | None => None end = _ => fail 1
  | match ?A with _ => _ end = Some _ => destruct A; try discriminate V end.
  destruct (ring_runs G m0 pool la 9 OW.LIDS) as [lk|]; [ | discriminate V ]. destruct (ring_runs G m0 pool la 4 BUDS) as [bk|]; [ | discriminate V ].
  rewrite (map_ext _ _ (fun k => lid_same m0 m k S)), (map_ext _ _ (fun k => bud_same m0 m k S)).
  destruct (OW.all_some (map (rd_lid m0 pool) lk)); [ | discriminate V ]. destruct (OW.all_some (map (rd_bud m0 pool) bk)); [ | discriminate V ].
  injection V as <-. reflexivity.
Qed.

(* ---- 2. the places ---- *)
Lemma sv_kd : forall m0 m k, SV0 m0 m -> LU.KDg pool k PdK m0 m.
Proof.
  intros m0 m k S ch d x W L. rewrite (proj1 (s0_p _ _ S)); [ exact L | ]. exact (pd_K d _ W (Z.gt_lt _ _ (size_chunk_pos ch))).
Qed.
(* LidPlace.placed, whose throwMatrix clause also allows NULL *)
Lemma sv_plw : forall m0 m k W, SV0 m0 m -> LP.placed m0 pool (k * OW.OSZ) W -> LP.placed m pool (k * OW.OSZ) W.
Proof.
  intros m0 m k W S [(c & Wc & PO & AN) TH]. pose proof (sv_kd m0 m k S) as K. constructor.
  - exists c. split; [ exact Wc | split; [ | exact (LU.ang_kd PdK m0 m _ K ltac:(unfold PdK; intros; lia) AN) ] ].
    intros j Hj. exact (LU.psf_kd PdK m0 m j _ _ K ltac:(unfold PdK; intros; lia) (PO j Hj)).
  - destruct (proj2 (s0_p _ _ S) k) as [E | E]; [ | left; exact E ]. rewrite E. destruct TH as [T | (tb & to & c1 & T & Wd & M1 & M2 & M3)]; [ left; exact T | right ].
    exists tb, to, c1. split; [ exact T | split; [ exact Wd | split; [ | split ] ] ].
    + intros i j Hi Hj. destruct (M1 i j Hi Hj) as (f & L & B). exists f. split; [ | exact B ].
      apply (LU.kd_ld PdK m0 m _ _ _ K); [ cbn [size_chunk]; unfold PdK, OW.OSZ in *; intros; lia | exact L ].
    + intros j Hj. destruct (M2 j Hj) as (f & L & B). exists f. split; [ | exact B ].
      apply (LU.kd_ld PdK m0 m _ _ _ K); [ cbn [size_chunk]; unfold PdK, OW.OSZ in *; intros; lia | exact L ].
    + intros HB j Hj. destruct (M3 HB j Hj) as (f & L & B). exists f. split; [ | exact B ].
      apply (LU.kd_ld PdK m0 m _ _ _ K); [ cbn [size_chunk]; unfold PdK, OW.OSZ in *; intros; lia | exact L ].
Qed.
Lemma sv_places : forall m0 m, SV0 m0 m -> LP.places G m0 -> LP.places G m.
Proof.
  intros m0 m S (p2 & la2 & lk & bk & Sp2 & Sl2 & RL & RB & HL & HB).
  rewrite Hp in Sp2. injection Sp2 as <-. rewrite Hl in Sl2. injection Sl2 as <-. exists pool, la, lk, bk.
  rewrite !(rr_same m0 m _ _ S). repeat (split; [ assumption | ]). split; intros j Ij; pose proof (sv_kd m0 m j S) as KJ.
  - destruct (HL j Ij) as (x & y & z & l1 & I & Rl & Pd & (Sc & St) & PG). exists x, y, z, l1. rewrite (lid_same m0 m j S).
    split; [ exact I | split; [ exact Rl | split; [ exact (sv_plw m0 m j _ S Pd) | split; [ split | ] ] ] ].
    + exact (LU.scl_kd PdK m0 m _ KJ ltac:(unfold PdK; intros; lia) Sc).
    + exact (LU.stf_kd PdK m0 m KJ ltac:(unfold PdK; intros; lia) St).
    + intros Lv1. destruct (PG Lv1) as (P0 & P1).
      split; [ exact (LU.psf_kd PdK m0 m 0 _ _ KJ ltac:(unfold PdK; intros; lia) P0) | exact (LU.psf_kd PdK m0 m 1 _ _ KJ ltac:(unfold PdK; intros; lia) P1) ].
  - destruct (HB j Ij) as (x & y & z & l1 & I & Rl & Pd & Sc & BB). exists x, y, z, l1. rewrite (lid_same m0 m j S).
    split; [ exact I | split; [ exact Rl | split; [ exact (sv_plw m0 m j _ S Pd) | split ] ] ].
    + intros A T. exact (LU.scl_kd PdK m0 m _ KJ ltac:(unfold PdK; intros; lia) (Sc A T)).
    + exact (LU.bxs_kd PdK m0 m _ _ KJ ltac:(unfold PdK, LU.PRb; intros; lia) BB).
Qed.

(* ---- 3. the surfaces ---- *)
(* what a step may do to the lists: a surface on one was on it, unchanged *)
Record SF (m0 m : mem) : Prop := {
  sf_s : forall s, on_part G m s -> on_part G m0 s /\ exists P o, s = Vptr P o /\ (forall ch d, 0 <= d -> d + size_chunk ch <= 48 ->
    Mem.loadv ch m (Vptr P (Ptrofs.add o (Ptrofs.repr d))) = Mem.loadv ch m0 (Vptr P (Ptrofs.add o (Ptrofs.repr d))));
  sf_t : forall id b z hd s, In id part_ids -> Genv.find_symbol G id = Some b -> Mem.load Mint32 m b z = Some hd -> on_list m hd s ->
    Mem.load Mint32 m0 b z = Some hd /\ on_list m0 hd s;
  sf_n : SurfMore.sns G m0 -> SurfMore.sns G m;
  (* the order of a static list, up to the first floor that passes *)
  sf_c : forall X Z f Ys z, FloorTop.ctop X Z f Ys z G m0 -> FloorTop.ctop X Z f Ys z G m }.
(* the two pool pointers and the static heads *)
Definition pps : list ident := [surface_load._sSurfaceNodePool; surface_load._sSurfacePool; HF.SC._gStaticSurfacePartition].
Definition same_pps (m0 m : mem) : Prop := forall id b z, In id pps -> Genv.find_symbol G id = Some b -> Mem.load Mint32 m b z = Mem.load Mint32 m0 b z.
(* a list with no surface on it is empty *)
Lemma nl_none : forall m P no so hd ns ss, OW.pool_lay no so -> SurfLists.nl P no m hd ns ss -> (forall s, ~ on_list m hd s) -> ns = [] /\ ss = [].
Proof.
  intros m P no so hd ns ss LY K N. destruct K as [| o ns s ss nx I A B K]; [ split; reflexivity | exfalso ].
  exact (N s (LidSurf.nl_on P no (SurfLeaves.lay0 no so LY) _ _ _ _ (SurfLists.nl_cons P no m o ns s ss nx I A B K) s (or_introl eq_refl))).
Qed.
Lemma sns_backr : forall m0 m, OW.obj_w G bm m0 -> same_pps m0 m ->
  (forall P no, OW.gcell G surface_load._sSurfaceNodePool Mint32 (Vptr P no) m0 ->
     (forall ch z, u no <= z -> z + size_chunk ch <= u no + OW.NP_SPAN -> Mem.load ch m P z = Mem.load ch m0 P z)
     \/ (forall b z hd s, Genv.find_symbol G HF.SC._gStaticSurfacePartition = Some b -> Mem.load Mint32 m b z = Some hd -> ~ on_list m hd s)) ->
  SurfMore.sns G m0 -> SurfMore.sns G m.
Proof.
  intros m0 m (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & C) KN KP S.
  destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P1 & no1 & so1 & Np & (b1 & S1 & L1) & Gn & LY & W).
  intros bst bnp bsp P no so z hd ns ss Sst Snp Ssp Lnp Lsp Lz K.
  rewrite (KN _ _ _ (or_introl eq_refl) Snp) in Lnp. rewrite (KN _ _ _ (or_intror (or_introl eq_refl)) Ssp) in Lsp.
  pose proof Gn as (b2 & S2 & L2). change (Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp) in Snp. rewrite S2 in Snp. injection Snp as <-.
  rewrite L2 in Lnp. injection Lnp as <- <-.
  destruct (KP P1 no1 Gn) as [KP1 | N]; [ | destruct (nl_none m P1 no1 so1 hd ns ss LY K (fun s => N bst z hd s Sst Lz)) as (-> & ->); split; intros ? [] ].
  rewrite (KN _ _ _ (or_intror (or_intror (or_introl eq_refl))) Sst) in Lz.
  apply (S bst b2 bsp P1 no1 so z hd ns ss Sst S2 Ssp L2 Lsp Lz).
  apply (SurfLists.nl_ext P1 no1 m m0 hd ns ss K). intros y Iy.
  destruct (proj1 (SurfLists.in_np_iff no1 (SurfLeaves.lay0 no1 so1 LY) y) (SurfLists.nl_np P1 no1 m hd ns ss K y Iy)) as (k & Hk & ->).
  split; symmetry; apply KP1; change OW.NP_SPAN with 56000; cbn [size_chunk]; lia.
Qed.
Lemma sns_back : forall m0 m, OW.obj_w G bm m0 -> same_pps m0 m ->
  (forall P no, OW.gcell G surface_load._sSurfaceNodePool Mint32 (Vptr P no) m0 ->
     (forall ch z, u no <= z -> Mem.load ch m P z = Mem.load ch m0 P z)
     \/ (forall b z hd s, Genv.find_symbol G HF.SC._gStaticSurfacePartition = Some b -> Mem.load Mint32 m b z = Some hd -> ~ on_list m hd s)) ->
  SurfMore.sns G m0 -> SurfMore.sns G m.
Proof.
  intros m0 m O KN KP. apply (sns_backr m0 m O KN). intros P no Gn. destruct (KP P no Gn) as [K | K]; [ left; auto | right; exact K ].
Qed.
Lemma ol_backr : forall m0 m P no, (forall ch z, u no <= z -> z + size_chunk ch <= u no + OW.NP_SPAN -> Mem.load ch m P z = Mem.load ch m0 P z) ->
  forall hd s, on_list m hd s -> forall f l, OW.swalk P no m0 f hd = Some l -> on_list m0 hd s.
Proof.
  intros m0 m P no L hd s O.
  induction O as [bn on s Hl0 | bn on nx s Hl0 O IH]; intros f l Hw;
    (destruct f as [| f]; [ discriminate Hw | ]); cbn [OW.swalk] in Hw;
    (destruct (Pos.eqb bn P && OW.in_np no (u on)) eqn:E; [ | discriminate Hw ]);
    apply andb_prop in E as [E N]; apply Pos.eqb_eq in E; subst bn; rewrite !OW.CM.load_eq in Hw;
    destruct (Mem.load Mint32 m0 P (u (Ptrofs.add on (Ptrofs.repr SN_SURF)))) as [s0|] eqn:L1; try discriminate Hw;
    destruct (Mem.load Mint32 m0 P (u (Ptrofs.add on (Ptrofs.repr SN_NEXT)))) as [n0|] eqn:L2; try discriminate Hw;
    assert (LL : forall d, 0 <= d <= 4 -> Mem.load Mint32 m P (u (Ptrofs.add on (Ptrofs.repr d)))
                                          = Mem.load Mint32 m0 P (u (Ptrofs.add on (Ptrofs.repr d))))
      by (intros d Hd; apply L; [ exact (UnloadSi.hi_np no on d N ltac:(lia)) | ];
          pose proof (OW.in_np_spec _ _ N) as (_ & N2); pose proof (OW.in_np_lim _ _ N) as N3; unfold OW.SNODE_SZ in *; rewrite OW.uadd_small by lia; cbn [size_chunk]; lia).
  - apply ol_here. cbn [Mem.loadv] in *. rewrite <- LL by (unfold SN_SURF; lia). exact Hl0.
  - cbn [Mem.loadv] in Hl0. rewrite LL, L2 in Hl0 by (unfold SN_NEXT; lia). injection Hl0 as ->.
    destruct (OW.swalk P no m0 f nx) as [l'|] eqn:Hw'; [ | discriminate Hw ].
    apply ol_next with nx; [ exact L2 | exact (IH f l' Hw') ].
Qed.
Lemma ol_back : forall m0 m P no, (forall ch z, u no <= z -> Mem.load ch m P z = Mem.load ch m0 P z) ->
  forall hd s, on_list m hd s -> forall f l, OW.swalk P no m0 f hd = Some l -> on_list m0 hd s.
Proof. intros m0 m P no L. apply ol_backr. auto. Qed.
(* heads: kept, or (hd = NULL) emptied *)
Lemma sf_mkr : forall m0 m, OW.obj_w G bm m0 -> same_pps m0 m ->
  (forall P no so, OW.gcell G surface_load._sSurfaceNodePool Mint32 (Vptr P no) m0 -> OW.gcell G surface_load._sSurfacePool Mint32 (Vptr P so) m0 ->
     forall ch z, OW.pool_rng no so ch z -> Mem.load ch m P z = Mem.load ch m0 P z) ->
  (forall id b z hd, In id part_ids -> Genv.find_symbol G id = Some b -> Mem.load Mint32 m b z = Some hd ->
     Mem.load Mint32 m0 b z = Some hd \/ (forall s, ~ on_list m hd s)) -> SF m0 m.
Proof.
  intros m0 m O KN KP KH. pose proof O as O0. destruct O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & C).
  destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P & no & so & Np & Gs & Gn & Ly & W).
  assert (KP1 : forall ch z, u no <= z -> z + size_chunk ch <= u no + OW.NP_SPAN -> Mem.load ch m P z = Mem.load ch m0 P z)
    by (intros ch z A B; apply (KP P no so Gn Gs); left; exact (conj A B)).
  pose proof (sns_backr m0 m O0 KN) as Sn.
  assert (Sn1 : SurfMore.sns G m0 -> SurfMore.sns G m).
  { apply Sn. intros P1 no1 (b1 & Sb1 & L1). left. destruct Gn as (b2 & Sb2 & L2). rewrite Sb1 in Sb2. injection Sb2 as <-.
    rewrite L1 in L2. injection L2 as -> ->. exact KP1. }
  clear Sn O0.
  assert (B : forall id b z hd s, In id part_ids -> Genv.find_symbol G id = Some b -> Mem.load Mint32 m b z = Some hd -> on_list m hd s ->
    Mem.load Mint32 m0 b z = Some hd /\ on_list m0 hd s /\ exists o', s = Vptr P o' /\ OW.in_sp so (u o') = true).
  { intros id b o hd s I Sb L O. destruct (KH id b o hd I Sb L) as [L0 | N]; [ | destruct (N s O) ].
    destruct (W id b o hd I Sb L0) as (l & Wl & Fl). pose proof (ol_backr m0 m P no KP1 hd s O _ l Wl) as O0.
    split; [ exact L0 | split; [ exact O0 | ] ]. pose proof (OW.swalk_on_list P no m0 hd s O0 _ l Wl) as Is.
    destruct (proj1 (Forall_forall _ _) Fl s Is) as (o' & -> & In' & _). exists o'. exact (conj eq_refl In'). }
  split.
  - intros s (hd & (id & b & o & I & Sb & L) & O). destruct (B id b (u o) hd s I Sb L O) as (L0 & O0 & o' & -> & In').
    split; [ exists hd; split; [ exists id, b, o; auto | exact O0 ] | ]. exists P, o'. split; [ reflexivity | ].
    intros ch d D0 D1. cbn [Mem.loadv]. apply (KP P no so Gn Gs). right. destruct Ly as (Ly & _). pose proof (OW.in_sp_spec _ _ In') as (A1 & A2). pose proof (OW.in_sp_lim _ _ In') as A3.
    pose proof (size_chunk_pos ch). unfold OW.SURF_SZ, OW.SP_SPAN, OW.SP_CAP, OW.NP_SPAN, OW.NP_CAP, OW.SNODE_SZ in *.
    pose proof (Ptrofs.unsigned_range o'). rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr d) by lia. rewrite Ptrofs.unsigned_repr by lia. lia.
  - intros id b o hd s I Sb L O. destruct (B id b o hd s I Sb L O) as (L0 & O0 & _). exact (conj L0 O0).
  - exact Sn1.
  - intros X Z0 f Ys z (bp & hd & Sb & L & T). exists bp, hd. split; [ exact Sb | split; [ rewrite (KN _ _ _ (or_intror (or_intror (or_introl eq_refl))) Sb); exact L | ] ].
    destruct (W _ bp z hd (or_introl eq_refl) Sb L) as (l & Wl & Fl). refine (FloorTop.topl_keepr _ _ _ _ m0 m P no KP1 hd T _ l Wl _).
    refine (Forall_impl _ _ Fl). intros s (o' & -> & In' & _). exists o'. split; [ reflexivity | ].
    intros ch d D0 D1. cbn [Mem.loadv]. apply (KP P no so Gn Gs). right. destruct Ly as (Ly & _). pose proof (OW.in_sp_spec _ _ In') as (A1 & A2). pose proof (OW.in_sp_lim _ _ In') as A3.
    pose proof (size_chunk_pos ch). unfold OW.SURF_SZ, OW.SP_SPAN, OW.SP_CAP, OW.NP_SPAN, OW.NP_CAP, OW.SNODE_SZ in *.
    pose proof (Ptrofs.unsigned_range o'). rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr d) by lia. rewrite Ptrofs.unsigned_repr by lia. lia.
Qed.
Lemma sf_mk : forall m0 m, OW.obj_w G bm m0 -> same_pps m0 m ->
  (forall P no, OW.gcell G surface_load._sSurfaceNodePool Mint32 (Vptr P no) m0 -> forall ch z, u no <= z -> Mem.load ch m P z = Mem.load ch m0 P z) ->
  (forall id b z hd, In id part_ids -> Genv.find_symbol G id = Some b -> Mem.load Mint32 m b z = Some hd ->
     Mem.load Mint32 m0 b z = Some hd \/ (forall s, ~ on_list m hd s)) -> SF m0 m.
Proof.
  intros m0 m O KN KP. apply (sf_mkr m0 m O KN). intros P no so Gn Gs ch z R. apply (KP P no Gn).
  destruct O as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & C).
  destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P1 & no1 & so1 & _ & (b1 & S1' & L1) & (b2 & S2 & L2) & (Ly & _) & _).
  destruct Gn as (b3 & S3 & L3). destruct Gs as (b4 & S4 & L4). rewrite S2 in S3. injection S3 as <-. rewrite S1' in S4. injection S4 as <-.
  rewrite L2 in L3. injection L3 as <- <-. rewrite L1 in L4. injection L4 as <-.
  unfold OW.NP_SPAN, OW.NP_CAP, OW.SNODE_SZ in Ly. destruct R as [(R & _) | (R & _)]; [ exact R | lia ].
Qed.
Lemma sc_sf : forall m0 m, OW.obj_w G bm m0 -> SC m0 m -> SF m0 m.
Proof.
  intros m0 m O K. apply sf_mk; [ exact O | | | ].
  - intros id b z Hi Sb. apply K. left. exists id. split; [ destruct Hi as [<- | [<- | [<- | []]]]; inl | exact Sb ].
  - intros P no Gc ch z Z. apply K. right. exists no. exact (conj Gc Z).
  - intros id b o hd I Sb L. left. rewrite <- L. symmetry. apply K. left. exists id. split; [ right; right; exact I | exact Sb ].
Qed.
Lemma sf_sobj : forall m0 m s, SF m0 m -> on_part G m s -> on_part G m0 s /\ sobj m s = sobj m0 s.
Proof. intros m0 m s F O. destruct (sf_s _ _ F s O) as (O0 & P & o & -> & L). split; [ exact O0 | ]. unfold sobj. apply L; cbn; lia. Qed.
Lemma sf_ds : forall m0 m s Q, SF m0 m -> on_part G m s -> ds_at m0 Q s -> ds_at m Q s.
Proof.
  intros m0 m s Q F O D b o E N. destruct (sf_sobj m0 m s F O) as (_ & So). destruct (sf_s _ _ F s O) as (_ & P & o' & E' & L).
  rewrite E in E'. injection E' as <- <-. rewrite So in N. destruct (D b o E N) as (x1 & z1 & x2 & z2 & x3 & z3 & X). exists x1, z1, x2, z2, x3, z3.
  unfold s16 in *. rewrite !L by (cbn; lia). exact X.
Qed.
Lemma sf_dsall : forall m0 m, SF m0 m -> ds G m0 -> ds G m.
Proof.
  intros m0 m F (A & B). split; intros s O; destruct (sf_sobj m0 m s F O) as (O0 & So); [ exact (sf_ds m0 m s _ F O (A s O0)) | ].
  intros b o E N. destruct (sf_s _ _ F s O) as (_ & P & o' & E' & L). rewrite E in E'. injection E' as <- <-. rewrite So in N.
  destruct (B s O0 b o E N) as (x1 & z1 & x2 & z2 & x3 & z3 & ny & X). exists x1, z1, x2, z2, x3, z3, ny.
  unfold s16 in *. rewrite !L by (cbn; lia). exact X.
Qed.
Lemma sf_off : forall m0 m k, SF m0 m -> off_box G pool m0 k -> off_box G pool m k.
Proof. intros m0 m k F H s O E. destruct (sf_sobj m0 m s F O) as (O0 & So). rewrite So in E. exact (sf_ds m0 m s _ F O (H s O0 E)). Qed.
Lemma sf_stat : forall m0 m, SF m0 m -> stat0 m0 -> stat0 m.
Proof.
  intros m0 m F ((H & H2) & Hn). split; [ | exact (sf_n _ _ F Hn) ]. split; intros b o hd s Sb L O.
  - destruct (sf_t _ _ F HF.SC._gStaticSurfacePartition b (u o) hd s ltac:(inl) Sb L O) as (L0 & O0). rewrite <- (H b o hd s Sb L0 O0).
    apply (sf_sobj m0 m s F). exists hd. split; [ | exact O ]. exists HF.SC._gStaticSurfacePartition, b, o. split; [ inl | exact (conj Sb L) ].
  - destruct (sf_t _ _ F HF.SC._gDynamicSurfacePartition b o hd s ltac:(inl) Sb L O) as (L0 & O0). exact (H2 b o hd s Sb L0 O0).
Qed.

(* ---- 4. core, S1, PL ---- *)
Lemma hs_core : forall {c : Z} m0 m v w, SV0 m0 m -> SF m0 m -> core c m0 -> rd_view G m0 = Some v -> rd_view G m = Some w ->
  holdv w = true -> v_lids w = v_lids v -> (v_unl w = true -> held w = false -> v_unl v = true /\ held v = false) ->
  (SavePin.pins c G m0 -> SavePin.pins c G m) -> core c m.
Proof.
  intros c m0 m v w S F ((Hh & Pl) & St & Sa) V W Hw Lw Hd Ps. destruct Hh as (D & v1 & p1 & V1 & Sp1 & Hv & U1).
  rewrite V in V1. injection V1 as <-. rewrite Hp in Sp1. injection Sp1 as <-.
  split; [ split; [ | exact (sv_places m0 m S Pl) ] | exact (conj (sf_stat m0 m F St) (Ps Sa)) ].
  split; [ exact (sf_dsall m0 m F D) | exists w, pool ]. split; [ exact W | split; [ exact Hp | split; [ exact Hw | ] ] ].
  intros l I Un H. rewrite Lw in I. destruct (Hd Un H) as (Un0 & H0). exact (sf_off m0 m _ F (U1 l I Un0 H0)).
Qed.
Lemma sv_r9 : forall m0 m k, SV0 m0 m -> r9 m0 k -> r9 m k.
Proof. intros m0 m k S (rs & R & I). exists rs. rewrite (rings_same m0 m S). exact (conj R I). Qed.
Lemma sv_act : forall m0 m k, SV0 m0 m -> act0 m0 k -> act0 m k.
Proof. intros m0 m k S (g & L & T). exists g. rewrite (proj1 (s0_p _ _ S)) by pds. exact (conj L T). Qed.
Lemma hs_S1 : forall m0 m v w, SV0 m0 m -> SF m0 m -> rd_view G m0 = Some v -> rd_view G m = Some w -> v_lids w = v_lids v -> S1 m0 -> S1 m.
Proof.
  intros m0 m v w S F V W Lw H s x O E. destruct (sf_sobj m0 m s F O) as (O0 & So). rewrite So in E.
  destruct (H s x O0 E) as [-> | (k & Hk & -> & R & AD)]; [ left; reflexivity | right ]. exists k.
  split; [ exact Hk | split; [ reflexivity | split; [ exact (sv_r9 m0 m k S R) | ] ] ].
  destruct AD as [A | (v1 & l & V1 & I & El & Dl)]; [ left; exact (sv_act m0 m k S A) | right ].
  rewrite V in V1. injection V1 as <-. exists w, l. rewrite Lw. auto.
Qed.
Lemma hs_PL : forall m0 m, SV0 m0 m -> gplat G m = gplat G m0 -> PL m0 -> PL m.
Proof.
  intros m0 m S E [H | (k & Hk & H & R)]; [ left; rewrite E; exact H | right ]. exists k. rewrite E. exact (conj Hk (conj H (sv_r9 m0 m k S R))).
Qed.
(* TIME_STOP_ACTIVE as the loader reads it *)
Lemma tsa_bit : forall m t, zu (gl G m Mint32 TS 0) = Some t -> OW.tsa G m = Z.testbit t T_ACT.
Proof.
  intros m t H. unfold OW.tsa. unfold gl in H. change surface_load._gTimeStopState with TS. destruct (Genv.find_symbol G TS) as [b|]; [ | discriminate H ].
  rewrite CM.load_eq in H. destruct (Mem.load Mint32 m b 0) as [[| x | | | |]|]; try discriminate H. cbn [zu] in H. injection H as <-.
  change (Int.repr 64) with (Int.repr (two_p 6)). change (Z.testbit (Int.unsigned x) T_ACT) with (Int.testbit x 6).
  destruct (Int.testbit x 6) eqn:E.
  - apply negb_true_iff. destruct (Int.eq (Int.and x (Int.repr (two_p 6))) Int.zero) eqn:Q; [ | reflexivity ]. apply Int.same_if_eq in Q.
    apply (f_equal (fun i => Int.testbit i 6)) in Q. rewrite Int.bits_and, E, Int.bits_zero in Q by (vm_compute; split; [ discriminate | reflexivity ]). vm_compute in Q. discriminate Q.
  - apply negb_false_iff. assert (Q : Int.and x (Int.repr (two_p 6)) = Int.zero); [ | rewrite Q; apply Int.eq_true ].
    apply Int.same_bits_eq. intros i Hi. rewrite Int.bits_and, Int.bits_zero by exact Hi. destruct (Z.eq_dec i 6) as [-> | N]; [ rewrite E; reflexivity | ].
    replace (Int.testbit (Int.repr (two_p 6)) i) with false; [ apply andb_false_r | ]. rewrite Int.testbit_repr by exact Hi. symmetry. rewrite two_p_equiv.
    apply Z.pow2_bits_false. lia.
Qed.
Lemma view_t : forall m v, rd_view G m = Some v -> zu (gl G m Mint32 TS 0) = Some (v_time v)
  /\ fs (gl G m Mfloat32 MS M_PX) = Some (v_sx v) /\ fs (gl G m Mfloat32 MS M_PZ) = Some (v_sz v).
Proof.
  intros m v V. unfold rd_view in V. rewrite Hp, Hl in V. unfold TS, MS.
  destruct (rd_unl G m); [ | discriminate V ]. destruct (zu (gl G m Mint32 level_update._gMarioStates M_ACT)); [ | discriminate V ].
  destruct (zu (gl G m Mint16unsigned level_update._gMarioStates M_ST)); [ | discriminate V ].
  destruct (fs (gl G m Mfloat32 level_update._gMarioStates M_PX)); [ | discriminate V ].
  destruct (fs (gl G m Mfloat32 level_update._gMarioStates M_PZ)); [ | discriminate V ].
  destruct (gl G m Mint32 OLP._gMarioObject 0) as [[| | | | | mb mo]|]; try discriminate V.
  destruct (fs (CM.load Mfloat32 m mb (u mo + O_POSX))); [ | discriminate V ]. destruct (fs (CM.load Mfloat32 m mb (u mo + O_POSZ))); [ | discriminate V ].
  destruct (zu (gl G m Mint32 OLP._gTimeStopState 0)); [ | discriminate V ].
  repeat match type of V with match ?A with _ => _ end = Some _ => destruct A; try discriminate V end.
  injection V as <-. auto.
Qed.

(* ---- 5. HH ---- *)
(* what the stages Su and Sc read beside: the unload's cells; the counters and the lists *)
Definition FKL (m0 m : mem) : Prop := LidUnl.FK G pool m0 m /\ (SurfMore.LST G m0 -> SurfMore.LST G m).
Theorem hs_HH : forall i m0 m t, OW.obj_w G bm m0 -> SV m0 m -> SF m0 m -> gplat G m = gplat G m0 ->
  (forall z, z = M_PX \/ z = M_PZ \/ z = SavePin.M_PY -> gl G m Mfloat32 MS z = gl G m0 Mfloat32 MS z) ->
  zu (gl G m Mint32 TS 0) = Some t -> (forall v, rd_view G m0 = Some v -> same_t (v_time v) t) ->
  (i = Su \/ i = Sc -> FKL m0 m) -> HH i m0 -> HH i m.
Proof.
  intros i m0 m t O S F Gp Px T Tb K (Hc & Hi). pose proof Hc as (((D & v & p1 & V & _ & Hv & _) & _) & _).
  destruct (view_t m0 v V) as (T0 & X0 & Z0). destruct (Tb v V) as (B1 & B6).
  assert (W : rd_view G m = Some (with_time v t)).
  { rewrite <- mk_time. apply (sv_view m0 m v t _ _ O S V T); rewrite Px by auto; assumption. }
  destruct (holdv_t v t B1 B6) as (E1 & E2 & E3 & E4 & E5 & E6). set (w := with_time v t) in *.
  assert (C : core (HF.thr i) m) by (apply (hs_core m0 m v w S F Hc V W); [ rewrite E1; exact Hv | reflexivity | rewrite E2; auto | apply (sv_sav m0 m S); [ intros x X; unfold SavePin.hgt in *; change level_update._gMarioStates with MS in *; rewrite Px by auto; exact X | exact (SavePin.low_vw G m0 m v w V W (fun X => X) (fun X => X)) ] ]).
  assert (S1' : S1 m0 -> S1 m) by exact (hs_S1 m0 m v w S F V W eq_refl).
  assert (Q : forall Q : view -> bool, Q w = Q v -> HF.VW lp m0 Q -> HF.VW lp m Q).
  { intros Q0 E (v1 & V1 & H1). rewrite V in V1. injection V1 as <-. exists w. rewrite E. exact (conj W H1). }
  assert (Ew : weq w = weq v) by (unfold weq; rewrite E3; reflexivity).
  assert (Er : HF.ready w = HF.ready v) by (unfold HF.ready; rewrite E6; reflexivity).
  assert (Ep : platv w (gplat G m) = platv v (gplat G m0)) by (unfold platv; rewrite E3, Gp; reflexivity).
  assert (By : HF.bdy lp pool la m0 -> HF.bdy lp pool la m).
  { intros (A & B). split; [ | exact (hs_PL m0 m S Gp B) ]. rewrite Gp. apply Q; [ | exact A ]. cbv beta. rewrite Ew. unfold platv. rewrite E3. reflexivity. }
  assert (Rq : HF.req lp m0 -> HF.req lp m) by (apply Q; unfold bitoff; change (v_time w) with t; rewrite B1; reflexivity).
  assert (Ts : OW.tsa G m = OW.tsa G m0) by (rewrite (tsa_bit m t T), (tsa_bit m0 _ T0); exact B6).
  split; [ exact C | ]. destruct i.
  - destruct Hi as (A & B & X). split; [ exact (By A) | split; [ exact (Q _ E4 B) | ] ]. rewrite Ts. destruct X as [X | X]; [ left; exact (S1' X) | right; exact X ].
  - destruct Hi as (A & B & X & Y). split; [ exact (By A) | split; [ exact (Q _ E4 B) | split; [ exact (S1' X) | ] ] ]. rewrite Ts. intros N. exact (proj2 (K (or_intror eq_refl)) (Y N)).
  - destruct Hi as (A & B & X). split; [ | exact (conj (hs_PL m0 m S Gp B) (S1' X)) ]. rewrite Gp. apply Q; [ | exact A ]. cbv beta. rewrite Ew, E5, E6. unfold platv. rewrite E3. reflexivity.
  - destruct Hi as (A & X). split; [ | exact (S1' X) ]. apply Q; [ | exact A ]. cbv beta. rewrite Ew, E5, E6. reflexivity.
  - destruct Hi as (A & X). split; [ | exact (S1' X) ]. apply Q; [ | exact A ]. cbv beta. rewrite Ew, E6. reflexivity.
  - destruct Hi as (A & X & (mu & Un & Cu & Su' & Ru & Qu)). split; [ | split ].
    + apply Q; [ | exact A ]. cbv beta. rewrite Ew, E6. reflexivity.
    + destruct X as [X | X]; [ left; exact (S1' X) | right; exact (Rq X) ].
    + exists mu. split; [ | split; [ exact Cu | split; [ exact Su' | split ] ] ].
      * destruct Un as (bf & fd & va & tr & m1 & vr & A1 & A2 & A3 & A4 & A5). exists bf, fd, va, tr, m1, vr.
        exact (conj A1 (conj A2 (conj A3 (conj A4 (LidUnl.FK_trans G pool _ _ _ A5 (proj1 (K (or_introl eq_refl)))))))) .
      * intros k R Ak. exact (sv_r9 m0 m k S (Ru k R Ak)).
      * intros s Os. destruct (sf_sobj m0 m s F Os) as (O0 & So). rewrite So. exact (Qu s O0).
  - destruct Hi as (A & X & Rd). split; [ exact (By A) | split; [ | exact (Q HF.ready Er Rd) ] ]. destruct X as [X | X]; [ left; exact (S1' X) | right; exact (Rq X) ].
  - destruct Hi as (A & B & X & Rd). split; [ exact (By A) | split; [ exact (Q _ E4 B) | split; [ | exact (Q HF.ready Er Rd) ] ] ]. rewrite Ts. destruct X as [X | X]; [ left; exact (S1' X) | right; exact X ].
Qed.

(* ---- 6. a step that writes only blocks W ---- *)
Definition hid0 : list ident := OLP._gObjectPool :: surface_load._sSurfaceNodePool :: surface_load._sSurfacePool :: PLA :: vids.
Definition hids : list ident := hid0 ++ part_ids ++ [surface_load._gSurfaceNodesAllocated; surface_load._gSurfacesAllocated].
Lemma cam_dyn : forall m, RenderKeep.phiw lp bm m -> forall bg b o, Genv.find_symbol G camera._gCamera = Some bg -> Mem.load Mint32 m bg 0 = Some (Vptr b o) ->
  Ple (Genv.genv_next G) b.
Proof.
  intros m Ph bg b o Sg L. pose proof (FfWorld.lvl_w_cam _ _ (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Ph))))))) as C.
  destruct (proj1 (FfWorld.cam_w_pins _ _ C) bg Sg b o L) as (ga & bad & oa & Sa & La & Lc).
  destruct (FfWorld.cam_w_cb _ _ C ga bad oa Sa La) as (cb & co & Lc2 & N & _). rewrite Lc in Lc2. injection Lc2 as <- <-. exact N.
Qed.
Lemma off_sv : forall (W : block -> Prop) m0 m,
  (forall ch b z, ~ W b -> Mem.load ch m b z = Mem.load ch m0 b z) ->
  (forall id b, In id hid0 -> Genv.find_symbol G id = Some b -> ~ W b) -> ~ W bm ->
  (forall bg b o, Genv.find_symbol G camera._gCamera = Some bg -> Mem.load Mint32 m0 bg 0 = Some (Vptr b o) -> ~ W b) ->
  SV m0 m /\ gplat G m = gplat G m0 /\ (forall ch z, gl G m ch MS z = gl G m0 ch MS z).
Proof.
  intros W m0 m K I Nb R.
  assert (Kg : forall id b, In id hid0 -> Genv.find_symbol G id = Some b -> forall ch z, Mem.load ch m b z = Mem.load ch m0 b z)
    by (intros id b Hi Sb ch z; exact (K ch b z (I id b Hi Sb))).
  assert (Gm : forall ch z, gl G m ch MS z = gl G m0 ch MS z).
  { intros ch z. unfold gl, MS. rewrite Hbm_sym, !CM.load_eq. exact (K ch bm z Nb). }
  split; [ | split; [ | exact Gm ] ].
  - constructor.
    + intros id b Hi. apply Kg. right. right. right. right. exact Hi.
    + intros ch z _. exact (Gm ch z).
    + apply sp_pd. intros ch k d _. exact (Kg _ pool (or_introl eq_refl) Hp ch _).
    + unfold rd_cut, gl. destruct (Genv.find_symbol G CA._gCamera) as [bg|] eqn:Sg; [ | reflexivity ].
      rewrite !CM.load_eq, (Kg CA._gCamera bg ltac:(inl) Sg). destruct (Mem.load Mint32 m0 bg 0) as [[| | | | | cb co]|] eqn:L; try reflexivity.
      rewrite !CM.load_eq, (K _ cb _ (R bg cb co eq_refl L)). reflexivity.
  - unfold gplat, gl. destruct (Genv.find_symbol G platform_displacement._gMarioPlatform) as [bg|] eqn:Sg; [ | reflexivity ].
    rewrite !CM.load_eq. exact (Kg PLA bg ltac:(inl) Sg _ 0).
Qed.
Lemma off_hs : forall (W : block -> Prop) m0 m, OW.obj_w G bm m0 -> Ple (Mem.nextblock m0) (Mem.nextblock m) ->
  (forall ch b z, ~ W b -> Mem.load ch m b z = Mem.load ch m0 b z) ->
  (forall id b, In id hids -> Genv.find_symbol G id = Some b -> ~ W b) -> ~ W bm ->
  (forall id bg b o, id = camera._gCamera \/ id = surface_load._sSurfaceNodePool -> Genv.find_symbol G id = Some bg -> Mem.load Mint32 m0 bg 0 = Some (Vptr b o) -> ~ W b) ->
  SV m0 m /\ SF m0 m /\ gplat G m = gplat G m0 /\ FKL m0 m /\ (forall ch z, gl G m ch MS z = gl G m0 ch MS z).
Proof.
  intros W m0 m O N K I Nb R.
  destruct (off_sv W m0 m K (fun id b Hi => I id b (in_or_app _ _ _ (or_introl Hi))) Nb (fun bg b o => R _ bg b o (or_introl eq_refl))) as (S & Gp & Gm).
  assert (Kg : forall id b, In id hids -> Genv.find_symbol G id = Some b -> forall ch z, Mem.load ch m b z = Mem.load ch m0 b z)
    by (intros id b Hi Sb ch z; exact (K ch b z (I id b Hi Sb))).
  assert (Np : forall P no, OW.gcell G surface_load._sSurfaceNodePool Mint32 (Vptr P no) m0 -> ~ W P)
    by (intros P no (bg & Sg & L); exact (R _ bg P no (or_intror eq_refl) Sg L)).
  assert (Ip : forall id, In id part_ids -> In id hids) by (intros id H; unfold hids; apply in_or_app; right; apply in_or_app; left; exact H).
  split; [ exact S | split; [ | split; [ exact Gp | split; [ | exact Gm ] ] ] ].
  - apply sc_sf; [ exact O | ]. intros ch b z [(id & Hi & Sb) | (no & Gc & _)]; [ | exact (K ch b z (Np b no Gc)) ].
    apply (Kg id b); [ | exact Sb ]. destruct Hi as [<- | [<- | Hi]]; [ inl | inl | exact (Ip id Hi) ].
  - split; [ | apply SurfMore.LST_same; [ exact N | | intros b no bnp Sb Lb z; exact (K _ b z (R _ bnp b no (or_intror eq_refl) Sb Lb)) ];
      intros id b z Hi Sb; apply (Kg id b); [ apply OP.existsb_in; exact (proj1 (forallb_forall (fun j => existsb (Pos.eqb j) hids) SurfMore.lst_ids) ltac:(vm_compute; reflexivity) id Hi) | exact Sb ] ].
    split; [ exact N | ]. intros ch b z [(id & Hi & Sb) | [(no & Gc & _) | [(-> & _) | (co & (bg & Sg & Lg) & _)]]]; [ | exact (K ch b z (Np b no Gc)) | exact (Kg OLP._gObjectPool pool ltac:(inl) Hp ch z) | exact (K ch b z (R _ bg b co (or_introl eq_refl) Sg Lg)) ].
    destruct (Pos.eqb_spec id MS) as [-> | Nm]; [ change (Genv.find_symbol G level_update._gMarioStates = Some b) in Sb; rewrite Hbm_sym in Sb; injection Sb as <-; exact (K ch bm z Nb) | ].
    apply (Kg id b); [ | exact Sb ]. pose proof (proj1 (forallb_forall (fun j => Pos.eqb j MS || existsb (Pos.eqb j) hids) LidUnl.fk_ids) ltac:(vm_compute; reflexivity) id Hi) as Q.
    cbv beta in Q. apply orb_true_iff in Q as [Q | Q]; [ apply Pos.eqb_eq in Q; contradiction | exact (OP.existsb_in _ _ Q) ].
Qed.
(* a store into a global H does not read *)
Theorem store_HH : forall i id bg ch z x m0 m, Genv.find_symbol G id = Some bg -> existsb (Pos.eqb id) (TS :: MS :: hids) = false ->
  Mem.store ch m0 bg z x = Some m -> OW.obj_w G bm m0 -> RenderKeep.phiw lp bm m0 -> HH i m0 -> HH i m.
Proof.
  intros i id bg ch z x m0 m Sg Ni St O Ph H.
  assert (Ne : forall id' b, In id' (TS :: MS :: hids) -> Genv.find_symbol G id' = Some b -> b <> bg).
  { intros id' b Hi Sb ->. pose proof (Genv.genv_vars_inj G _ _ Sg Sb) as E. subst id'.
    assert (X : existsb (Pos.eqb id) (TS :: MS :: hids) = true) by (apply existsb_exists; exists id; split; [ exact Hi | apply Pos.eqb_refl ]). congruence. }
  assert (K : forall ch' b z', b <> bg -> Mem.load ch' m b z' = Mem.load ch' m0 b z')
    by (intros ch' b z' N; apply (Mem.load_store_other _ _ _ _ _ _ St); left; exact N).
  assert (Dy : forall b, Ple (Genv.genv_next G) b -> b <> bg).
  { intros b N ->. pose proof (Genv.genv_symb_range G _ Sg) as Q. unfold Ple, Plt in *. lia. }
  destruct (off_hs (fun b => b = bg) m0 m O) as (S & F & Gp & Fk & Gm).
  - rewrite (Mem.nextblock_store _ _ _ _ _ _ St). apply Ple_refl.
  - exact K.
  - intros id' b Hi Sb. exact (Ne id' b (or_intror (or_intror Hi)) Sb).
  - exact (Ne MS bm (or_intror (or_introl eq_refl)) Hbm_sym).
  - intros id' bg' b o [-> | ->] Sg' L; apply Dy; [ exact (cam_dyn m0 Ph bg' b o Sg' L) | ].
    destruct O as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & C). destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P & no & so & Np & _ & (b2 & S2 & L2) & _).
    rewrite Sg' in S2. injection S2 as <-. rewrite L in L2. injection L2 as -> ->. exact Np.
  - destruct H as (Hc & Hi). pose proof Hc as (((_ & v & p1 & V & _) & _) & _). destruct (view_t m0 v V) as (T0 & _).
    assert (Tq : zu (gl G m Mint32 TS 0) = Some (v_time v)).
    { rewrite <- T0. unfold gl. destruct (Genv.find_symbol G TS) as [bt|] eqn:Sb; [ | reflexivity ]. rewrite !CM.load_eq, K; [ reflexivity | exact (Ne TS bt (or_introl eq_refl) Sb) ]. }
    apply (hs_HH i m0 m (v_time v) O S F Gp); [ intros; apply Gm | exact Tq | | auto | exact (conj Hc Hi) ].
    intros v1 V1. rewrite V in V1. injection V1 as <-. split; reflexivity.
Qed.
End HS.
Coercion sv_sv0 : SV >-> SV0.

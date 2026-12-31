(* ======================================================================= *)
(* HoldRest.v -- THE DRAWING CODE LEAVES THE LID RULE ALONE.                *)
(* Drawing outside Mario's node is not linked code: HeightFrame's step      *)
(* STATES what it leaves alone (seg_rest_spec, TRUST 0.5).  rest_cells is   *)
(* that statement for the lid rule (clause H with EX): plain equalities of  *)
(* the cells the rule reads, and no more of memory than those.              *)
(*   rest_globals   globals the drawing code does not write                 *)
(*   slot_cells     the bytes of an object the rule reads.  The drawing     *)
(*                  code writes others: the node's flags, the animation     *)
(*                  frame (64 .. 71), throwMatrix (80: NULL when the        *)
(*                  object is drawn), cameraToObject (84 .. 95), and        *)
(*                  oAnimState (240: geo_switch_anim_state)                 *)
(*   rest_real      so the rule holds after it                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_list_processor level_update mario behavior_data surface_load camera save_file platform_displacement.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase RenderKeep FloorList.
From SM64.Proofs.WMotRRequiresA Require Import LidHold HoldFrame HoldSame.
From SM64.Proofs.WMotRRequiresA Require HoldBody BuddyGeo HoldMore SavePin HoldExF NonTerWalk.
Import ListNotations.
Local Open Scope Z_scope.
Module NW := NonTerWalk.
Module HF := HoldFrame.
Module HM := HoldMore.
Local Opaque CM.load.
Set Default Timeout 60.

Definition rest_globals : list ident := [
  OLP._gTimeStopState; platform_displacement._gMarioPlatform; mario._gMarioState; OLP._gMarioObject; OLP._gObjectListArray;
  save_file._gCurrSaveFileNum; save_file._gCurrCourseNum; save_file._gSaveBuffer;   (* the cannon-unlocked bit *)
  camera._gCamera; camera._gCutsceneTimer; camera._sCutsceneShot; camera._sObjectCutscene; camera._gRecentCutscene;
  surface_load._sSurfaceNodePool; surface_load._sSurfacePool; surface_load._gStaticSurfacePartition; surface_load._gDynamicSurfacePartition;
  behavior_data._bhvBowserCourseRedCoinStar;
  level_update._sCurrPlayMode; level_update._sWarpDest].   (* level_update.c alone writes these two, in no function the drawing calls *)
(* byte ranges [a, b) of struct Object *)
Definition slot_cells : list (Z * Z) := [
  (44, 56);                (* scale *)
  (96, 104);               (* the list links *)
  (116, 118);              (* activeFlags *)
  (140, 144);              (* oFlags *)
  (160, 172);              (* oPosX, Y, Z *)
  (176, 180); (184, 188);  (* oVelY, oForwardVel *)
  (208, 220); (228, 232);  (* the face angles; oGravity *)
  (252, 260);              (* oBobombBuddyRole, oBobombBuddyCannonStatus *)
  (304, 312);              (* oInteractType, oInteractStatus *)
  (324, 328); (332, 336); (340, 344);  (* raw word 47 (oBehParams2ndByte), oAction, oTimer *)
  (360, 364); (368, 372); (396, 400);  (* oHomeY, oFriction, oPrevAction *)
  (460, 464);              (* curBhvCommand *)
  (504, 512); (520, 528);  (* hitboxRadius, hitboxHeight; hitboxDownOffset, behavior *)
  (540, 604)].             (* transform *)
Lemma slot_cells_rdc : slot_cells = HoldSame.rdc.
Proof. reflexivity. Qed.

Record rest_cells (lp : Clight.program) (bm : block) (m m' : mem) : Prop := {
  rc_glob : forall id b, In id rest_globals -> Genv.find_symbol (lp_ge lp) id = Some b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z;
  (* Mario's actionState, x and z *)
  rc_st : Mem.load Mint16unsigned m' bm 24 = Mem.load Mint16unsigned m bm 24;
  rc_x : Mem.load Mfloat32 m' bm 60 = Mem.load Mfloat32 m bm 60;
  rc_z : Mem.load Mfloat32 m' bm 68 = Mem.load Mfloat32 m bm 68;
  (* gCamera->cutscene *)
  rc_cut : forall bg b o, Genv.find_symbol (lp_ge lp) camera._gCamera = Some bg -> Mem.load Mint32 m bg 0 = Some (Vptr b o) ->
    Mem.load Mint8unsigned m' b (Ptrofs.unsigned o + 48) = Mem.load Mint8unsigned m b (Ptrofs.unsigned o + 48);
  (* every object slot k *)
  rc_slot : forall pool, Genv.find_symbol (lp_ge lp) OLP._gObjectPool = Some pool -> forall ch k d a b, In (a, b) slot_cells -> a <= d ->
    d + size_chunk ch <= b -> Mem.load ch m' pool (k * 608 + d) = Mem.load ch m pool (k * 608 + d);
  rc_sub : forall pool, Genv.find_symbol (lp_ge lp) OLP._gObjectPool = Some pool -> forall k,
    Mem.load Mint32 m' pool (k * 608 + 400) = Mem.load Mint32 m pool (k * 608 + 400);   (* oInteractionSubtype *)
  rc_thr : forall pool, Genv.find_symbol (lp_ge lp) OLP._gObjectPool = Some pool -> forall k,
    Mem.load Mint32 m' pool (k * 608 + 80) = Mem.load Mint32 m pool (k * 608 + 80)
    \/ Mem.load Mint32 m' pool (k * 608 + 80) = Some (Vint Int.zero);
  (* the surfaces and their nodes, inside their own two pools *)
  rc_surf : forall P no so, ObjWorld.gcell (lp_ge lp) surface_load._sSurfaceNodePool Mint32 (Vptr P no) m ->
    ObjWorld.gcell (lp_ge lp) surface_load._sSurfacePool Mint32 (Vptr P so) m ->
    forall ch z, ObjWorld.pool_rng no so ch z -> Mem.load ch m' P z = Mem.load ch m P z;
  (* gGfxPoolEnd moves, inside gGfxPools *)
  rc_gfx : BuddyGeo.gfx_ok (lp_ge lp) m -> BuddyGeo.gfx_ok (lp_ge lp) m';
  (* gCameraMovementFlags: bit 11 (CAM_MOVE_INIT_CAMERA) alone.  The pause menu's camera option writes bit 1
     (render_pause_camera_options, cam_select_alt_mode, set_cam_angle) *)
  rc_flg : forall b, Genv.find_symbol (lp_ge lp) camera._gCameraMovementFlags = Some b -> forall f, Mem.load Mint16signed m b 0 = Some (Vint f) ->
    exists f', Mem.load Mint16signed m' b 0 = Some (Vint f') /\ Int.testbit f' 11 = Int.testbit f 11 }.

(* a memory left as it is *)
Lemma rest_refl : forall lp bm m, rest_cells lp bm m m.
Proof.
  intros lp bm m. constructor; try reflexivity.
  - intros pool _ k. left. reflexivity.
  - intros G. exact G.
  - intros b _ f L. exists f. split; [ exact L | reflexivity ].
Qed.

Section REST.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis HSafeB_syms : SafeB_syms_ok lp SafeB.
Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Notation EX := (NW.EX lp).
Notation HBX := (HF.HBX lp bm bc oc0 SafeB pool la EX).
Notation Fw := (HF.Fw lp bm bc oc0 SafeB).

Lemma rc_gl : forall m m' id ch z, rest_cells lp bm m m' -> In id rest_globals -> gl G m' ch id z = gl G m ch id z.
Proof.
  intros m m' id ch z R I. unfold gl. destruct (Genv.find_symbol G id) as [b|] eqn:S; [ | reflexivity ].
  rewrite !CM.load_eq. exact (rc_glob _ _ _ _ R id b I S ch z).
Qed.
Lemma rc_ms : forall m m' ch z, Mem.load ch m' bm z = Mem.load ch m bm z -> gl G m' ch HoldSame.MS z = gl G m ch HoldSame.MS z.
Proof. intros m m' ch z E. unfold gl, HoldSame.MS. rewrite Hbm_sym, !CM.load_eq. exact E. Qed.
Lemma incl_rest : forall l, forallb (fun i => existsb (Pos.eqb i) rest_globals) l = true -> forall id, In id l -> In id rest_globals.
Proof. intros l B id I. exact (OP.existsb_in _ _ (proj1 (forallb_forall _ _) B id I)). Qed.

Lemma rc_cu : forall m m', rest_cells lp bm m m' -> rd_cut G m' = rd_cut G m.
Proof.
  intros m m' R. unfold rd_cut. rewrite (rc_gl m m' camera._gCamera Mint32 0 R) by inl.
  destruct (gl G m Mint32 camera._gCamera 0) as [[| | | | | b o]|] eqn:E; try reflexivity.
  unfold gl in E. destruct (Genv.find_symbol G camera._gCamera) as [bg|] eqn:Sg; [ | discriminate E ]. rewrite CM.load_eq in E.
  rewrite !CM.load_eq. unfold C_CUT. rewrite (rc_cut _ _ _ _ R bg b o Sg E). reflexivity.
Qed.
Lemma rc_sv : forall m m', rest_cells lp bm m m' -> Mem.load Mint32 m' bm 12 = Mem.load Mint32 m bm 12 -> HoldSame.SV0 lp pool m m'.
Proof.
  intros m m' R Ea. constructor.
  - intros id b I. exact (rc_glob _ _ _ _ R id b (incl_rest HoldSame.vid0 ltac:(vm_compute; reflexivity) id I)).
  - intros ch z [(-> & ->) | (-> & ->)]; apply rc_ms; [ exact Ea | exact (rc_st _ _ _ _ R) ].
  - split; [ | exact (rc_thr _ _ _ _ R pool Hp) ]. intros ch k d (a & b & I & A & B). exact (rc_slot _ _ _ _ R pool Hp ch k d a b I A B).
Qed.
Lemma rc_sf : forall m m', ObjWorld.obj_w G bm m -> rest_cells lp bm m m' -> HoldSame.SF lp m m'.
Proof.
  intros m m' O R. apply (HoldSame.sf_mkr lp bm m m' O).
  - intros id b z I Sb. exact (rc_glob _ _ _ _ R id b (incl_rest HoldSame.pps ltac:(vm_compute; reflexivity) id I) Sb Mint32 z).
  - exact (rc_surf _ _ _ _ R).
  - intros id b z hd I Sb L. left. rewrite <- L. symmetry.
    exact (rc_glob _ _ _ _ R id b (incl_rest FloorList.part_ids ltac:(vm_compute; reflexivity) id I) Sb Mint32 z).
Qed.

Lemma rc_vcam : forall m v, rd_view G m = Some v -> zs (gl G m Mint16signed camera._gCutsceneTimer 0) = Some (v_ctm v)
  /\ zs (gl G m Mint16signed camera._sCutsceneShot 0) = Some (v_shot v) /\ zu (gl G m Mint8unsigned camera._sObjectCutscene 0) = Some (v_obj v)
  /\ zu (gl G m Mint8unsigned camera._gRecentCutscene 0) = Some (v_rec v).
Proof.
  intros m v V. unfold rd_view in V.
  repeat match type of V with
  | match zs (gl G m Mint16signed camera._gCutsceneTimer 0) with _ => _ end = _ => fail 1
  | match ?A with _ => _ end = Some _ => destruct A; try discriminate V end.
  destruct (zs (gl G m Mint16signed camera._gCutsceneTimer 0)); [ | discriminate V ]. destruct (zs (gl G m Mint16signed camera._sCutsceneShot 0)); [ | discriminate V ].
  destruct (zu (gl G m Mint8unsigned camera._sObjectCutscene 0)); [ | discriminate V ]. destruct (zu (gl G m Mint8unsigned camera._gRecentCutscene 0)); [ | discriminate V ].
  repeat match type of V with match ?A with _ => _ end = Some _ => destruct A; try discriminate V end.
  injection V as <-. auto.
Qed.
Lemma rc_view : forall m m' v, rest_cells lp bm m m' -> ObjWorld.obj_w G bm m -> HoldSame.SV0 lp pool m m' -> rd_view G m = Some v -> rd_view G m' = Some v.
Proof.
  intros m m' v R O S V. destruct (view_t lp pool la Hp Hl m v V) as (T0 & X0 & Z0). destruct (rc_vcam m v V) as (Q2 & Q3 & Q4 & Q5).
  assert (Q1 : rd_cut G m' = Some (v_cut v)) by (rewrite (rc_cu m m' R); exact (SavePin.view_cut G m v V)).
  assert (Un : rd_unl G m' = rd_unl G m).
  { unfold rd_unl. rewrite !(rc_gl m m' save_file._gCurrSaveFileNum _ _ R), !(rc_gl m m' save_file._gCurrCourseNum _ _ R) by inl.
    destruct (zs (gl G m Mint16signed save_file._gCurrSaveFileNum 0)); [ | reflexivity ]. destruct (zs (gl G m Mint16signed save_file._gCurrCourseNum 0)); [ | reflexivity ].
    rewrite (rc_gl m m' save_file._gSaveBuffer _ _ R) by inl. reflexivity. }
  rewrite <- (rc_gl m m' HoldSame.TS _ _ R ltac:(inl)) in T0. rewrite <- (rc_gl m m' camera._gCutsceneTimer _ _ R ltac:(inl)) in Q2.
  rewrite <- (rc_gl m m' camera._sCutsceneShot _ _ R ltac:(inl)) in Q3. rewrite <- (rc_gl m m' camera._sObjectCutscene _ _ R ltac:(inl)) in Q4.
  rewrite <- (rc_gl m m' camera._gRecentCutscene _ _ R ltac:(inl)) in Q5.
  rewrite <- (rc_ms m m' Mfloat32 M_PX (rc_x _ _ _ _ R)) in X0. rewrite <- (rc_ms m m' Mfloat32 M_PZ (rc_z _ _ _ _ R)) in Z0.
  rewrite (sv_view0 lp bm SafeB pool la Hp Hl m m' v _ _ _ _ _ _ O S V Un T0 X0 Z0 Q1 Q2 Q3 Q4 Q5). destruct v; reflexivity.
Qed.
(* clause H, but for the flag word's other bits (as CamStep.fxf_HH) *)
Lemma rc_HH : forall m m', ObjWorld.obj_w G bm m -> rest_cells lp bm m m' -> HoldSame.SV0 lp pool m m' -> HoldSame.SF lp m m' ->
  Mem.load Mfloat32 m' bm 64 = Mem.load Mfloat32 m bm 64 -> HF.HH lp bm bc oc0 SafeB pool la HF.Sb m -> HF.HH lp bm bc oc0 SafeB pool la HF.Sb m'.
Proof.
  intros m0 m O R S Sf Ey H. destruct H as (Hc & By & Ts & X). destruct By as ((v & V & B) & P).
  pose proof Hc as (((_ & v1 & p1 & V1 & _ & Hv & _) & _) & _). rewrite V in V1. injection V1 as <-.
  destruct (view_t lp pool la Hp Hl m0 v V) as (T0 & _ & _). pose proof (rc_view m0 m v R O S V) as W.
  assert (Gp : gplat G m = gplat G m0) by exact (rc_gl m0 m HoldSame.PLA Mint32 0 R ltac:(inl)).
  assert (Ci : SavePin.cam_pin G m0 -> SavePin.cam_pin G m).
  { intros ((f & L & D) & N). split; [ | unfold SavePin.cut_no, SavePin.rd_obj in *; rewrite (rc_cu m0 m R), (rc_gl m0 m camera._sObjectCutscene _ _ R) by inl; exact N ].
    unfold gl in L. destruct (Genv.find_symbol G camera._gCameraMovementFlags) as [bf|] eqn:Sf0; [ | discriminate L ]. rewrite CM.load_eq in L.
    destruct (rc_flg _ _ _ _ R bf Sf0 f L) as (f' & L' & E). exists f'. unfold gl. rewrite Sf0, CM.load_eq, E, (rc_cu m0 m R). exact (conj L' D). }
  split; [ | split; [ split | split ] ].
  - apply (hs_core lp pool la Hp Hl m0 m v v S Sf Hc V W Hv eq_refl (fun U0 H0 => conj U0 H0)).
    intros (P1 & P2 & P3 & P4). split; [ exact (sv_sav0 lp pool m0 m S P1) | split; [ exact (Ci P2) | ] ].
    assert (Vv : forall w0, rd_view G m = Some w0 -> w0 = v) by (intros w0 W0; rewrite W in W0; injection W0 as <-; reflexivity).
    split; [ apply (SavePin.low_gl G m0 m); [ | intros w0 W0 A0; rewrite (Vv w0 W0) in A0; exists v; auto | exact P3 ]
      | apply (SavePin.same_y_gl G m0 m); [ | exact (sv_hob lp pool Hp m0 m S) | intros w0 W0 A0; rewrite (Vv w0 W0) in A0; exists v; auto | exact P4 ] ].
    all: intros x0 L0; rewrite <- L0; exact (rc_ms m0 m Mfloat32 64 Ey).
  - exists v. split; [ exact W | ]. unfold platv in *. rewrite Gp. exact B.
  - exact (hs_PL lp pool la Hl m0 m S Gp P).
  - destruct Ts as (v1 & V1 & T1). rewrite V in V1. injection V1 as <-. exists v. exact (conj W T1).
  - destruct X as [X | X]; [ left; exact (hs_S1 lp pool la Hl m0 m v v S Sf V W eq_refl X) | right ].
    rewrite (tsa_bit lp m (v_time v)); [ rewrite <- (tsa_bit lp m0 _ T0); exact X | ]. rewrite (rc_gl m0 m HoldSame.TS _ _ R) by inl. exact T0.
Qed.
Theorem rest_real : forall m m', Fw m -> HBX m -> rest_cells lp bm m m' -> Mem.load Mint32 m' bm 12 = Mem.load Mint32 m bm 12 ->
  Mem.load Mfloat32 m' bm 64 = Mem.load Mfloat32 m bm 64 -> HBX m'.
Proof.
  intros m m' (_ & Ph & O) H R Ea Ey. destruct H as [(Hh & E) | (b & Sb & L)].
  2: { right. exists b. split; [ exact Sb | rewrite (rc_glob _ _ _ _ R level_update._sCurrPlayMode b ltac:(inl) Sb); exact L ]. }
  left. pose proof (rc_sv m m' R Ea) as S. pose proof (rc_sf m m' O R) as F.
  split; [ exact (rc_HH m m' O R S F Ey Hh) | ].
  apply (HoldExF.ex_same lp bm Hbm_sym pool la Hp Hl m m' O S F); [ | exact (rc_gfx _ _ _ _ R) | exact (rc_sub _ _ _ _ R pool Hp) | exact Ey | | exact E ].
  - intros id b I. exact (rc_glob _ _ _ _ R id b (incl_rest (OLP._gMarioObject :: HoldExF.GMS) ltac:(vm_compute; reflexivity) id I)).
  - intros v V. exact (rc_view m m' v R O S V).
Qed.
End REST.

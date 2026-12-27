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
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold HoldFrame HoldSame.
From SM64.Proofs.WMotRRequiresA.Unwired Require HoldBody BuddyGeo HoldMore SavePin HoldExF NonTerWalk.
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
  camera._gCamera; camera._gCutsceneTimer; camera._sCutsceneShot; camera._sObjectCutscene; camera._gRecentCutscene; camera._gCameraMovementFlags;
  surface_load._sSurfaceNodePool; surface_load._sSurfacePool; surface_load._gStaticSurfacePartition; surface_load._gDynamicSurfacePartition;
  behavior_data._bhvBowserCourseRedCoinStar].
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
  (* a level that is ending is still ending *)
  rc_end : forall b, Genv.find_symbol (lp_ge lp) level_update._sCurrPlayMode = Some b ->
    Mem.load Mint16signed m b 0 = Some (Vint (Int.repr 4)) -> Mem.load Mint16signed m' b 0 = Some (Vint (Int.repr 4)) }.

(* a memory left as it is *)
Lemma rest_refl : forall lp bm m, rest_cells lp bm m m.
Proof.
  intros lp bm m. constructor; try reflexivity.
  - intros pool _ k. left. reflexivity.
  - intros G. exact G.
  - intros b _ L. exact L.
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

Lemma rc_sv : forall m m', rest_cells lp bm m m' -> Mem.load Mint32 m' bm 12 = Mem.load Mint32 m bm 12 -> HoldSame.SV lp pool m m'.
Proof.
  intros m m' R Ea. constructor.
  - intros id b I. exact (rc_glob _ _ _ _ R id b (incl_rest HoldSame.vids ltac:(vm_compute; reflexivity) id I)).
  - intros ch z [(-> & ->) | (-> & ->)]; apply rc_ms; [ exact Ea | exact (rc_st _ _ _ _ R) ].
  - split; [ | exact (rc_thr _ _ _ _ R pool Hp) ]. intros ch k d (a & b & I & A & B). exact (rc_slot _ _ _ _ R pool Hp ch k d a b I A B).
  - unfold rd_cut. rewrite (rc_gl m m' camera._gCamera Mint32 0 R) by inl.
    destruct (gl G m Mint32 camera._gCamera 0) as [[| | | | | b o]|] eqn:E; try reflexivity.
    unfold gl in E. destruct (Genv.find_symbol G camera._gCamera) as [bg|] eqn:Sg; [ | discriminate E ]. rewrite CM.load_eq in E.
    rewrite !CM.load_eq. unfold C_CUT. rewrite (rc_cut _ _ _ _ R bg b o Sg E). reflexivity.
Qed.
Lemma rc_sf : forall m m', ObjWorld.obj_w G bm m -> rest_cells lp bm m m' -> HoldSame.SF lp m m'.
Proof.
  intros m m' O R. apply (HoldSame.sf_mkr lp bm m m' O).
  - intros id b z I Sb. exact (rc_glob _ _ _ _ R id b (incl_rest HoldSame.pps ltac:(vm_compute; reflexivity) id I) Sb Mint32 z).
  - exact (rc_surf _ _ _ _ R).
  - intros id b z hd I Sb L. left. rewrite <- L. symmetry.
    exact (rc_glob _ _ _ _ R id b (incl_rest FloorList.part_ids ltac:(vm_compute; reflexivity) id I) Sb Mint32 z).
Qed.

Theorem rest_real : forall m m', Fw m -> HBX m -> rest_cells lp bm m m' -> Mem.load Mint32 m' bm 12 = Mem.load Mint32 m bm 12 ->
  Mem.load Mfloat32 m' bm 64 = Mem.load Mfloat32 m bm 64 -> HBX m'.
Proof.
  intros m m' (_ & Ph & O) H R Ea Ey. destruct H as [(Hh & E) | (b & Sb & L)].
  2: { right. exists b. exact (conj Sb (rc_end _ _ _ _ R b Sb L)). }
  left. pose proof (rc_sv m m' R Ea) as S. pose proof (rc_sf m m' O R) as F.
  destruct (HoldBody.hh_view lp bm bc oc0 SafeB pool la HF.Sb m Hh) as (v & V & _). destruct (view_t lp pool la Hp Hl m v V) as (T0 & X0 & Z0).
  assert (T1 : zu (gl G m' Mint32 HoldSame.TS 0) = Some (v_time v)) by (rewrite (rc_gl m m' HoldSame.TS Mint32 0 R) by inl; exact T0).
  split.
  - apply (HoldSame.hs_HH lp bm bc oc0 SafeB pool la Hp Hl HF.Sb m m' (v_time v) O S F).
    + exact (rc_gl m m' HoldSame.PLA Mint32 0 R ltac:(inl)).
    + intros z [-> | [-> | ->]]; apply rc_ms; [ exact (rc_x _ _ _ _ R) | exact (rc_z _ _ _ _ R) | exact Ey ].
    + exact T1.
    + intros w W. rewrite V in W. injection W as <-. split; reflexivity.
    + intros [X | X]; discriminate X.
    + exact Hh.
  - apply (HoldExF.ex_same lp bm Hbm_sym pool la Hp Hl m m' O S F); [ | exact (rc_gfx _ _ _ _ R) | exact (rc_sub _ _ _ _ R pool Hp) | exact Ey | | exact E ].
    + intros id b I. exact (rc_glob _ _ _ _ R id b (incl_rest (OLP._gMarioObject :: HoldExF.GMS) ltac:(vm_compute; reflexivity) id I)).
    + intros w W. rewrite V in W. injection W as <-.
      rewrite (sv_view lp bm SafeB pool la Hp Hl m m' v (v_time v) (v_sx v) (v_sz v) O S V T1); [ destruct v; reflexivity | | ].
      * rewrite (rc_ms m m' Mfloat32 M_PX (rc_x _ _ _ _ R)). exact X0.
      * rewrite (rc_ms m m' Mfloat32 M_PZ (rc_z _ _ _ _ R)). exact Z0.
Qed.
End REST.

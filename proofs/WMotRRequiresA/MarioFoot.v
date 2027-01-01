(* ======================================================================= *)
(* MarioFoot.v (GOAL 2) -- MF: the memory a call of Mario's action code     *)
(* keeps, for FrameSplit.seg_okR's conclusion.                              *)
(*                                                                          *)
(* MF is reflexive and transitive, and reads memory only.  It keeps:        *)
(*   mf_ids whole; the camera's cutscene byte; m->marioObj and its collided *)
(*   list; in every pool slot but Mario's the cells mf_cells, and all but    *)
(*   oInteractStatus, whatever the chunk; his own cells own_cells; Mario's   *)
(*   hitbox radius; the surface partition's nodes and surfaces.             *)
(*   gCameraMovementFlags may move; its bit 11 is never turned on (mf_flg). *)
(* The pool's cells are kept when usedObj, in a pole / cannon action, is a   *)
(* pool slot (CollSlots.used_slot, which MF carries along: mf_us): the      *)
(* cannon walk stores into usedObj, and fworld does not say it is aligned.  *)
(* It lets two cells move, and says how:                                    *)
(*   sObjectCutscene: kept, or CUTSCENE_READ_MESSAGE (act_reading_sign);    *)
(*   oInteractStatus of another slot: kept, or the slot is `touched` (in    *)
(*   Mario's collided list: the interaction handlers; or one of WMotR's     *)
(*   cannons: act_in_cannon).                                               *)
(* No dialog starts by itself (mf_dlg): ACT_WAITING_FOR_DIALOG or          *)
(*   ACT_READING_NPC_DIALOG after is his action before, or he has touched   *)
(*   an INTERACT_TEXT object (`talked`: a buddy or a sign, interact_text).  *)
(* The interaction call alone does that, and alone marks a collided slot:   *)
(*   MFw allows both, MF (every other call) neither.  tk, mk: the switches.  *)
(* A stop request set after has an owner (mf_time, time_ok): his action     *)
(*   after is one of stop_acts, or the time-stop word is kept and his       *)
(*   action before was none of them.  Inside a handler this is FALSE:       *)
(*   act_putting_on_cap sets ACT_IDLE and only then clears the request.     *)
(*   So the walks prove MFz (all but mf_time), or MFt (MFz, and the         *)
(*   time-stop word kept), and the whole handler is closed by mf_of_t or,   *)
(*   where it calls enable / disable_time_stop, by StCut's request state.   *)
(* gTimeStopState holds a number after if it did before (mf_tnum).         *)
(* What the drawing starts from (Unwired/DrawStay): mf_draw whole, the    *)
(*   pointers of gMarioAnimsBuf and m->marioBodyState (mf_an, mf_bs), and  *)
(*   no dynamic block written but the animation buffer and the Camera       *)
(*   (mf_dynk).                                                            *)
(* It says nothing of the dialog and sound globals, Mario's state, or the   *)
(* rest of his object.                                                      *)
(*   mf_off    MF from a walk's frame (KbRow's OFF and OBJ).  The camera is *)
(*             off the walk's regions by lvl_w (cam_pins + cam_w).          *)
(*   mf_dyn    MF from a call that changes only globals off mf_ids, Mario's *)
(*             state and object, and touched slots' oInteractStatus.        *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Memory Globalenvs Clight.
From SM64.Generated Require object_list_processor level_update camera save_file mario area memory debug surface_load behavior_script behavior_data behavior_actions wmotr_level_data rendering_graph_node envfx_snow.
From SM64.Proofs Require Import HeightInvariant WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import FloorList RegRange FloorExec FfWorld CollSlots.
From SM64.Proofs.WMotRRequiresA Require TabDef.
From SM64.Proofs.WMotRRequiresA Require Import FfKeepCheck.   (* dlg_acts *)
Import ListNotations.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.

(* the behavior scripts: every defined variable of behavior_data *)
Definition mf_scr : list ident := Eval vm_compute in map fst (filter (fun x : ident * globdef Clight.fundef Ctypes.type =>
  match snd x with Gvar v => match gvar_init v with nil => false | _ :: _ => true end | _ => false end) (Ctypes.prog_defs behavior_data.prog)).
(* the other globals ObjWorld.obj_w reads (PollKeep.ow_ids but the pool; Unwired/MarioOwn.ow_all checks the list) *)
Definition mf_own_g : list ident :=
  [debug._gDebugInfo; object_list_processor._sObjectListUpdateOrder;
   surface_load._sSurfacePoolSize; surface_load._gNumStaticSurfaces;
   surface_load._gNumStaticSurfaceNodes; wmotr_level_data._exclamation_box_outline_seg8_collision_08025F78;
   wmotr_level_data._cannon_lid_seg8_collision_08004950; wmotr_level_data._bobomb_seg8_anims_0802396C;
   wmotr_level_data._bowser_key_seg3_anims_list; wmotr_level_data._toad_seg6_anims_0600FB58;
   wmotr_level_data._peach_seg5_anims_0501C41C; wmotr_level_data._bobomb_seg8_anim_080237FC;
   wmotr_level_data._bobomb_seg8_anim_08023954; wmotr_level_data._bowser_key_seg3_anim_unlock_door;
   wmotr_level_data._bowser_key_seg3_anim_course_exit; wmotr_level_data._toad_seg6_anim_0600B66C;
   wmotr_level_data._toad_seg6_anim_0600CE78; wmotr_level_data._toad_seg6_anim_0600E414;
   wmotr_level_data._toad_seg6_anim_0600FB40; wmotr_level_data._toad_seg6_anim_060099F0;
   wmotr_level_data._toad_seg6_anim_0600A0D0; wmotr_level_data._toad_seg6_anim_06008F7C;
   wmotr_level_data._toad_seg6_anim_06009310; wmotr_level_data._peach_seg5_anim_0500C638;
   wmotr_level_data._peach_seg5_anim_0500E6B4; wmotr_level_data._peach_seg5_anim_0500ED94;
   wmotr_level_data._peach_seg5_anim_0500F474; wmotr_level_data._peach_seg5_anim_0500FE84;
   wmotr_level_data._peach_seg5_anim_05011050; wmotr_level_data._peach_seg5_anim_05012F40;
   wmotr_level_data._peach_seg5_anim_05015468; wmotr_level_data._peach_seg5_anim_05016798;
   wmotr_level_data._peach_seg5_anim_05018664; wmotr_level_data._peach_seg5_anim_0501B328;
   wmotr_level_data._peach_seg5_anim_0501C404; behavior_data._gShallowWaterSplashDropletParams;
   behavior_data._gShallowWaterWaveDropletParams; debug._gDebugInfoFlags].
(* what a spawn takes its model from: the model table, its pointer, and the particle settings nobody writes *)
Definition mf_model : list ident :=
  [area._gLoadedGraphNodes; area._D_8033A160; behavior_actions._sGlobalMistParticles;
   behavior_actions._sSandParticles; behavior_actions._sSnowParticles].
(* what the drawing reads and no frame writes outside it *)
Definition mf_draw : list ident :=
  [memory._sPoolFreeSpace; memory._sPoolListHeadL; memory._sPoolListHeadR;
   rendering_graph_node._gCurGraphNodeObject; rendering_graph_node._gCurGraphNodeHeldObject;
   rendering_graph_node._gCurGraphNodeMasterList; rendering_graph_node._gShowDebugText; envfx_snow._gEnvFxMode].
(* what the rest of Mario's turn reads (MarioEnd.EMB) *)
Definition mf_more : list ident :=
  [surface_load._sSurfaceNodePool; surface_load._sSurfacePool; surface_load._gSurfaceNodesAllocated; surface_load._gSurfacesAllocated;
   debug._sDebugPage; behavior_script._gCurBhvCommand; behavior_script._BehaviorCmdTable; object_list_processor._gCurrentObject;
   object_list_processor._gObjectLists; object_list_processor._gFreeObjectList; memory._gGfxPoolEnd; mario._gMarioState;
   area._gObjParentGraphNode] ++ mf_scr ++ TabDef.tab_l   (* and the tables a spawn reads (TabDef.TABS) *)
  ++ mf_own_g ++ mf_model ++ mf_draw.
Definition mf_ids : list ident :=
  [save_file._gCurrSaveFileNum; level_update._sCurrPlayMode; save_file._gCurrCourseNum; save_file._gSaveBuffer; camera._gCamera;
   camera._gCutsceneTimer; camera._sCutsceneShot; camera._gRecentCutscene;
   object_list_processor._gObjectListArray; object_list_processor._gMarioObject] ++ part_ids ++ mf_more.
(* ring links, active flags, script cursor; raw 49 action, 65 previous action, 51 timer, 29 / 30 the
   buddy's role and status, 6 7 8 position, 12 forward speed; hitbox radius; raw 42 interact type, 66 subtype *)
Definition mf_cells : list (Z * memory_chunk) :=
  [(96, Mint32); (100, Mint32); (116, Mint16signed); (460, Mint32); (332, Mint32); (396, Mint32); (340, Mint32);
   (252, Mint32); (256, Mint32); (160, Mfloat32); (O_POSY, Mfloat32); (168, Mfloat32); (184, Mfloat32);
   (504, Mfloat32); (304, Mint32); (400, Mint32); (HITBOX_DOWN_OFF, Mfloat32);
   (4, Mint32); (8, Mint32); (12, Mint32); (104, Mint32); (524, Mint32)].   (* the graph links, prevObj, behavior *)
Definition MF_IST : Z := 308.
Lemma mf_cells_in : forall d ch, In (d, ch) mf_cells -> 0 <= d /\ d + size_chunk ch <= 608.
Proof.
  intros d ch I. unfold mf_cells in I. cbn [In] in I.
  repeat (destruct I as [I | I]; [ injection I as <- <-; vm_compute; split; discriminate | ]). destruct I.
Qed.
Lemma mf_not_in : forall id, existsb (Pos.eqb id) mf_ids = false -> ~ In id mf_ids.
Proof.
  intros id H I. assert (T : existsb (Pos.eqb id) mf_ids = true) by (apply existsb_exists; exists id; split; [ exact I | apply Pos.eqb_refl ]).
  congruence.
Qed.
(* a frame's start: Mario's cells and the memory (FrameSplit.FS) *)
(* ... st_tk: the interaction call may come (it may start a dialog and mark a collided slot) *)
Record start := mk_start { st_c :> cells; st_m : mem; st_tk : Prop }.
Definition Build_start (c : cells) (m : mem) : start := mk_start c m False.
Definition Frame_start (c : cells) (m : mem) : start := mk_start c m True.
Definition READ_MESSAGE : int := Int.repr 171.
Definition TSS : ident := object_list_processor._gTimeStopState.
(* his actions that call enable_time_stop: automatic dialog, star dances (exit, water, no exit), sign,
   save dialog, putting on the cap (Unwired/LidCensus.stop_acts reads them off the dispatcher) *)
Definition stop_acts : list Z := [536875781; 4866; 4867; 4871; 4872; 4903; 4925].

(* the case acn is none of them *)
Definition nostop (acn : Z) : bool := negb (existsb (Z.eqb (Int.unsigned (Int.repr acn))) stop_acts).

Definition same (m m' : mem) (ch : memory_chunk) (b : block) (z : Z) : Prop := Mem.load ch m' b z = Mem.load ch m b z.

Definition offist (d : Z) (ch : memory_chunk) : Prop := 0 <= d /\ d + size_chunk ch <= 608 /\ (d + size_chunk ch <= MF_IST \/ MF_IST + 4 <= d).

(* a node reached from a list head *)
Inductive node (m : mem) : val -> block -> ptrofs -> Prop :=
  | nd_here : forall b o, node m (Vptr b o) b o
  | nd_next : forall b o nx b' o', Mem.loadv Mint32 m (Vptr b (Ptrofs.add o (Ptrofs.repr SN_NEXT))) = Some nx ->
      node m nx b' o' -> node m (Vptr b o) b' o'.

Section MF.
(* is this mario_process_interactions, or a stretch with it?  Only that call may start a dialog (tk) or
   mark a collided slot (mk) *)
Context {tk mk : Prop}.
Variable ge : genv.
Variable bm : block.

(* slot k of the pool, in Mario's collided list *)
Definition in_coll (m : mem) (pool : block) (mo : ptrofs) (k : Z) : Prop :=
  exists n i, Mem.load Mint16signed m pool (u mo + NUMCOLL_OFF) = Some (Vint n) /\ 0 <= i < Int.signed n /\ i < 4
     /\ Mem.load Mint32 m pool (u mo + COLL_OFF + 4 * i) = Some (Vptr pool (Ptrofs.repr (k * 608))).
(* ... or a cannon of the level *)
Definition touched (m : mem) (pool : block) (mo : ptrofs) (k : Z) : Prop :=
  in_coll m pool mo k \/ cannon_obj_ok m pool (k * 608).

(* slot k is a whole object away from Mario's: the consumer, who knows his slot, gets it from k <> his *)
Definition apart_mo (mo : ptrofs) (k : Z) : Prop := u mo + 608 <= k * 608 \/ k * 608 + 608 <= u mo.

Definition INTERACT_TEXT : Z := 8388608.
(* a collided slot is an INTERACT_TEXT object (raw 42) *)
Definition talked (m : mem) : Prop :=
  exists pool mo k, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) /\ 0 <= k < 240 /\ apart_mo mo k
    /\ in_coll m pool mo k /\ Mem.load Mint32 m pool (k * 608 + 304) = Some (Vint (Int.repr INTERACT_TEXT)).
Definition dlg_ok (m m' : mem) : Prop :=
  forall a, Mem.load Mint32 m' bm 12 = Some (Vint a) -> In (Int.unsigned a) dlg_acts ->
    Mem.load Mint32 m bm 12 = Some (Vint a) \/ (tk /\ talked m).
(* a slot whose oInteractStatus the call may write: a cannon; a collided one only for mk *)
Definition marked (m : mem) (pool : block) (mo : ptrofs) (k : Z) : Prop :=
  touched m pool mo k /\ (mk \/ cannon_obj_ok m pool (k * 608)).
(* a pole / cannon action after: it was one before, with the same usedObj; or usedObj is a collided pole or cannon *)
Definition use_ok (m m' : mem) : Prop :=
  forall a, Mem.load Mint32 m' bm 12 = Some (Vint a) -> In (Int.unsigned a) used_acts ->
    ((exists a0, Mem.load Mint32 m bm 12 = Some (Vint a0) /\ In (Int.unsigned a0) used_acts) /\ same m m' Mint32 bm USED_OFF)
    \/ (mk /\ exists pool mo k t, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) /\ 0 <= k < 240 /\ apart_mo mo k
          /\ in_coll m pool mo k /\ Mem.load Mint32 m pool (k * 608 + 304) = Some (Vint t)
          /\ (Int.unsigned t = INTERACT_POLE \/ Int.unsigned t = INTERACT_CANNON_BASE)
          /\ Mem.load Mint32 m' bm USED_OFF = Some (Vptr pool (Ptrofs.repr (k * 608)))).
(* what a call does to the action and usedObj *)
Definition act_ok (m m' : mem) : Prop :=
  (used_slot bm m -> used_slot bm m') /\ (used_slot bm m -> dlg_ok m m') /\ (used_slot bm m -> use_ok m m').
(* interactObj, heldObj, usedObj, riddenObj: kept, or a pool slot (ObjWorld.ow_stale) *)
Definition ST_CELLS : list Z := [120; 124; 128; 132].
Definition st_ok (m m' : mem) : Prop :=
  forall pool mo z, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) -> In z ST_CELLS ->
    same m m' Mint32 bm z \/ exists k, 0 <= k < 240 /\ Mem.load Mint32 m' bm z = Some (Vptr pool (Ptrofs.repr (k * 608))).
Lemma st_same : forall m m', (forall o, o = 120 \/ o = 124 \/ o = 128 \/ o = 132 -> same m m' Mint32 bm o) -> st_ok m m'.
Proof. intros m m' K pool mo z _ I. left. apply K. unfold ST_CELLS in I. cbn [In] in I. intuition auto. Qed.

(* gTimeStopState: the word kept, its request bit (TIME_STOP_ENABLED) *)
Definition time_same (m m' : mem) : Prop := forall b, Genv.find_symbol ge TSS = Some b -> same m m' Mint32 b 0.
Definition treq (m : mem) : Prop :=
  exists b n, Genv.find_symbol ge TSS = Some b /\ Mem.load Mint32 m b 0 = Some (Vint n) /\ Z.testbit (Int.unsigned n) 1 = true.
Definition stopa (m : mem) : Prop := exists a, Mem.load Mint32 m bm 12 = Some (Vint a) /\ In (Int.unsigned a) stop_acts.
Definition time_ok (m m' : mem) : Prop := treq m' -> stopa m' \/ (time_same m m' /\ ~ stopa m).

(* gCameraMovementFlags: its bit 11 (CAM_MOVE_INIT_CAMERA) is never turned on (SavePin.cam_ini) *)
Definition flg_ok (m m' : mem) : Prop := forall b f, Genv.find_symbol ge camera._gCameraMovementFlags = Some b -> Mem.load Mint16signed m b 0 = Some (Vint f) ->
  exists f', Mem.load Mint16signed m' b 0 = Some (Vint f') /\ (Int.testbit f 11 = false -> Int.testbit f' 11 = false).
Lemma flg_same : forall m m', (forall b, Genv.find_symbol ge camera._gCameraMovementFlags = Some b -> same m m' Mint16signed b 0) -> flg_ok m m'.
Proof. intros m m' K b f S L. exists f. split; [ rewrite (K b S); exact L | intros X; exact X ]. Qed.
Lemma flg_trans : forall m1 m2 m3, flg_ok m1 m2 -> flg_ok m2 m3 -> flg_ok m1 m3.
Proof. intros m1 m2 m3 A B b f S L. destruct (A b f S L) as (g & L2 & X). destruct (B b g S L2) as (h & L3 & Y). exists h. split; [ exact L3 | intros Z; exact (Y (X Z)) ]. Qed.

(* gTimeStopState: every writer is |= or &= of integers, so a number stays a number *)
Definition tnum_ok (m m' : mem) : Prop := forall b n, Genv.find_symbol ge TSS = Some b -> Mem.load Mint32 m b 0 = Some (Vint n) ->
  exists n', Mem.load Mint32 m' b 0 = Some (Vint n').
Lemma tnum_same : forall m m', time_same m m' -> tnum_ok m m'.
Proof. intros m m' K b n S L. exists n. rewrite (K b S). exact L. Qed.
Lemma tnum_trans : forall m1 m2 m3, tnum_ok m1 m2 -> tnum_ok m2 m3 -> tnum_ok m1 m3.
Proof. intros m1 m2 m3 A B b n S L. destruct (A b n S L) as (k & L2). exact (B b k S L2). Qed.

(* gMarioAnimsBuf: its table and its buffer *)
Definition an_ok (m m' : mem) : Prop := forall b, Genv.find_symbol ge mario._gMarioAnimsBuf = Some b -> same m m' Mint32 b 0 /\ same m m' Mint32 b 8.
(* bytes off the animation buffer and off the Camera, gCamera being a pointer (FfWorld.cam_pins allows none) *)
Definition dyn_off (m : mem) (b : block) (z n : Z) : Prop :=
  (forall ab bt ot, Genv.find_symbol ge mario._gMarioAnimsBuf = Some ab -> Mem.load Mint32 m ab 8 = Some (Vptr bt ot) ->
     b <> bt \/ z + n <= u ot \/ u ot + AnimData.BUFSZ <= z)
  /\ (exists bc cb co, Genv.find_symbol ge camera._gCamera = Some bc /\ Mem.load Mint32 m bc 0 = Some (Vptr cb co)
     /\ (b <> cb \/ z + n <= u co \/ u co + CAM_SZ <= z)).
Definition dyn_ok (m m' : mem) : Prop := forall ch b z, Plt b (Mem.nextblock m) -> Ple (Genv.genv_next ge) b ->
  dyn_off m b z (size_chunk ch) -> same m m' ch b z.

(* mf_use apart: TalkText's three stores alone break it *)
Record MFzb (m m' : mem) : Prop := {
  mf_nb : Ple (Mem.nextblock m) (Mem.nextblock m');
  mf_gl : forall id b ch z, In id mf_ids -> Genv.find_symbol ge id = Some b -> same m m' ch b z;
  mf_cut : forall b, Genv.find_symbol ge camera._sObjectCutscene = Some b ->
    same m m' Mint8unsigned b 0 \/ Mem.load Mint8unsigned m' b 0 = Some (Vint READ_MESSAGE);
  mf_cam : forall bc b o, Genv.find_symbol ge camera._gCamera = Some bc -> Mem.load Mint32 m bc 0 = Some (Vptr b o) ->
    same m m' Mint8unsigned b (u o + 48);
  mf_mo : same m m' Mint32 bm MARIOOBJ_OFF;
  mf_num : forall pool mo, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) ->
    same m m' Mint16signed pool (u mo + NUMCOLL_OFF);
  mf_coll : forall pool mo i, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) -> 0 <= i < 4 ->
    same m m' Mint32 pool (u mo + COLL_OFF + 4 * i);
  mf_rad : forall pool mo, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) ->
    same m m' Mfloat32 pool (u mo + 504);
  mf_us : used_slot bm m -> used_slot bm m';
  mf_dlg : used_slot bm m -> dlg_ok m m';
  mf_pool : used_slot bm m -> forall pool mo k d ch, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) -> 0 <= k < 240 ->
    apart_mo mo k -> In (d, ch) mf_cells -> same m m' ch pool (k * 608 + d);
  mf_ist : used_slot bm m -> forall pool mo k, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) -> 0 <= k < 240 ->
    apart_mo mo k -> same m m' Mint32 pool (k * 608 + MF_IST) \/ marked m pool mo k;
  (* every cell of another slot but oInteractStatus *)
  mf_all : used_slot bm m -> forall pool mo k d ch, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) -> 0 <= k < 240 ->
    apart_mo mo k -> offist d ch -> same m m' ch pool (k * 608 + d);
  (* his own object's cells *)
  mf_his : forall pool mo d ch, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) -> In (d, ch) own_cells ->
    same m m' ch pool (u mo + d);
  mf_node : forall hd b o d, part_head ge m hd -> node m hd b o -> d = SN_NEXT \/ d = SN_SURF ->
    same m m' Mint32 b (u (Ptrofs.add o (Ptrofs.repr d)));
  mf_surf : forall hd b o ch d, part_head ge m hd -> on_list m hd (Vptr b o) -> 0 <= d -> d + size_chunk ch <= 48 ->
    same m m' ch b (u (Ptrofs.add o (Ptrofs.repr d)));
  mf_flg : flg_ok m m';
  mf_tnum : tnum_ok m m';
  mf_st : st_ok m m';
  mf_an : an_ok m m';
  mf_bs : same m m' Mint32 bm FFW_BODY;
  mf_dynk : dyn_ok m m' }.
Record MFzg (m m' : mem) : Prop := { mf_b :> MFzb m m'; mf_use : used_slot bm m -> use_ok m m' }.
Local Notation MFz := MFzg.
Definition MFtg (m m' : mem) : Prop := MFz m m' /\ time_same m m'.
Local Notation MFt := MFtg.
Record MFg (m m' : mem) : Prop := { mf_z :> MFz m m'; mf_time : time_ok m m' }.
Local Notation MF := MFg.

Lemma stopa_dec : forall m, stopa m \/ ~ stopa m.
Proof.
  intros m. unfold stopa. destruct (Mem.load Mint32 m bm 12) as [[| a | | | |] |];
    try (right; intros (x & E & _); discriminate E).
  destruct (in_dec Z.eq_dec (Int.unsigned a) stop_acts) as [I | N]; [ left; exists a; auto | ].
  right. intros (x & E & I). injection E as <-. exact (N I).
Qed.
Lemma stopa_no : forall m a, Mem.load Mint32 m bm 12 = Some (Vint a) ->
  existsb (Z.eqb (Int.unsigned a)) stop_acts = false -> ~ stopa m.
Proof.
  intros m a L N (x & E & I). rewrite L in E. injection E as <-.
  assert (T : existsb (Z.eqb (Int.unsigned a)) stop_acts = true) by (apply existsb_exists; exists (Int.unsigned a); split; [ exact I | apply Z.eqb_refl ]).
  congruence.
Qed.
Lemma stopa_ns : forall m acn, Mem.load Mint32 m bm 12 = Some (Vint (Int.repr acn)) -> nostop acn = true -> ~ stopa m.
Proof. intros m acn L N. apply (stopa_no m _ L). apply negb_true_iff. exact N. Qed.
Lemma stopa_keep : forall m m', same m m' Mint32 bm 12 -> stopa m -> stopa m'.
Proof. intros m m' E (a & L & I). exists a. rewrite E. auto. Qed.
Lemma treq_bk : forall m m', time_same m m' -> treq m' -> treq m.
Proof. intros m m' E (b & n & S & L & T). exists b, n. rewrite (E b S) in L. auto. Qed.
Lemma time_same_trans : forall m1 m2 m3, time_same m1 m2 -> time_same m2 m3 -> time_same m1 m3.
Proof. intros m1 m2 m3 A B b S. exact (eq_trans (B b S) (A b S)). Qed.
Lemma time_ok_trans : forall m1 m2 m3, time_ok m1 m2 -> time_ok m2 m3 -> time_ok m1 m3.
Proof.
  intros m1 m2 m3 A B T. destruct (B T) as [S | (E & N)]; [ left; exact S | ].
  destruct (A (treq_bk _ _ E T)) as [S | (E1 & N1)]; [ destruct (N S) | ].
  right. exact (conj (time_same_trans _ _ _ E1 E) N1).
Qed.
(* THE CLOSING of a call that keeps the time-stop word *)
Lemma mf_of_t : forall m m', MFt m m' -> (stopa m -> stopa m') -> MF m m'.
Proof.
  intros m m' (K & E) S. split; [ exact K | ]. intros _. destruct (stopa_dec m) as [Y | N]; [ left; exact (S Y) | right; exact (conj E N) ].
Qed.
Lemma mf_of_no : forall m m', MFt m m' -> ~ stopa m -> MF m m'.
Proof. intros m m' K N. apply (mf_of_t m m' K). intros S. destruct (N S). Qed.

Lemma MFz_refl : forall m, MFz m m.
Proof.
  intros m. split; [ split; [ .. | exact (flg_same m m (fun b _ => eq_refl)) | exact (tnum_same m m (fun b _ => eq_refl)) | exact (st_same m m (fun _ _ => eq_refl))
    | exact (fun b _ => conj eq_refl eq_refl) | exact eq_refl | exact (fun _ _ _ _ _ _ => eq_refl) ]
    | exact (fun _ a L I => or_introl (conj (ex_intro _ a (conj L I)) eq_refl)) ]; intros; try reflexivity; try assumption; try (left; reflexivity).
  intros a L _. left. exact L.
Qed.
Lemma MFt_refl : forall m, MFt m m.
Proof. intros m. split; [ apply MFz_refl | intros b _; reflexivity ]. Qed.
Lemma MF_refl : forall m, MF m m.
Proof. intros m. exact (mf_of_t m m (MFt_refl m) (fun S => S)). Qed.

(* ---- the lists read the same ---- *)
Section TWO.
Variables m m' : mem.
Hypothesis K : MFzb m m'.
Lemma part_iff : forall hd, part_head ge m' hd <-> part_head ge m hd.
Proof.
  intros hd. unfold part_head. split; intros (id & bp & o & I & S & L); exists id, bp, o; (split; [ exact I | split; [ exact S | ] ]);
    cbn [Mem.loadv] in *; pose proof (mf_gl _ _ K id bp Mint32 (u o) (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl I)))) S) as E; unfold same in E; congruence.
Qed.
Lemma node_fw : forall hd b o, part_head ge m hd -> node m hd b o -> node m' hd b o.
Proof.
  intros hd b o P. pose proof (fun b o d => mf_node _ _ K hd b o d P) as C. clear P. intros N.
  induction N as [ b o | b o nx b' o' L N IH ]; [ constructor | ].
  apply nd_next with nx.
  - cbn [Mem.loadv] in *. rewrite (C b o SN_NEXT (nd_here _ _ _) (or_introl eq_refl)). exact L.
  - apply IH. intros b1 o1 d N1. apply C. exact (nd_next _ _ _ _ _ _ L N1).
Qed.
Lemma on_fw : forall hd s, part_head ge m hd -> on_list m hd s -> on_list m' hd s.
Proof.
  intros hd s P. pose proof (fun b o d => mf_node _ _ K hd b o d P) as C. clear P. intros O.
  induction O as [ bn on s L | bn on nx s L O IH ].
  - apply ol_here. cbn [Mem.loadv] in *. rewrite (C bn on SN_SURF (nd_here _ _ _) (or_intror eq_refl)). exact L.
  - apply ol_next with nx.
    + cbn [Mem.loadv] in *. rewrite (C bn on SN_NEXT (nd_here _ _ _) (or_introl eq_refl)). exact L.
    + apply IH. intros b1 o1 d N1. apply C. exact (nd_next _ _ _ _ _ _ L N1).
Qed.
Lemma coll_bk : forall pool mo k, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) ->
  in_coll m' pool mo k -> in_coll m pool mo k.
Proof.
  intros pool mo k M (n & i & Ln & Ri & R4 & Li).
  exists n, i. rewrite (mf_num _ _ K _ _ M) in Ln. rewrite (mf_coll _ _ K _ _ i M ltac:(lia)) in Li. auto.
Qed.
Lemma talked_bk : used_slot bm m -> talked m' -> talked m.
Proof.
  intros U (pool & mo & k & M & R & N & C & T). pose proof M as M0. rewrite (mf_mo _ _ K) in M0.
  exists pool, mo, k. split; [ exact M0 | ]. split; [ exact R | ]. split; [ exact N | ].
  split; [ exact (coll_bk pool mo k M0 C) | ].
  rewrite <- (mf_pool _ _ K U pool mo k 304 Mint32 M0 R N ltac:(unfold mf_cells; cbn [In]; auto 20)). exact T.
Qed.
Lemma touched_bk : used_slot bm m -> forall pool mo k, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) -> 0 <= k < 240 ->
  apart_mo mo k -> touched m' pool mo k -> touched m pool mo k.
Proof.
  intros U pool mo k M R N [C | (y & Iy & Ly)]; [ left | right ].
  - exact (coll_bk pool mo k M C).
  - exists y. split; [ exact Iy | ].
    rewrite (mf_pool _ _ K U pool mo k O_POSY Mfloat32 M R N ltac:(unfold mf_cells; cbn [In]; auto 20)) in Ly. exact Ly.
Qed.
End TWO.

Lemma marked_bk : forall m m', MFzb m m' -> used_slot bm m -> forall pool mo k, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) -> 0 <= k < 240 ->
  apart_mo mo k -> marked m' pool mo k -> marked m pool mo k.
Proof.
  intros m m' K U pool mo k M R N (T & C). split; [ exact (touched_bk m m' K U pool mo k M R N T) | ].
  destruct C as [C | (y & Iy & Ly)]; [ left; exact C | right ]. exists y. split; [ exact Iy | ].
  rewrite (mf_pool _ _ K U pool mo k O_POSY Mfloat32 M R N ltac:(unfold mf_cells; cbn [In]; auto 20)) in Ly. exact Ly.
Qed.

Lemma MFb_trans : forall m1 m2 m3, MFzb m1 m2 -> MFzb m2 m3 -> MFzb m1 m3.
Proof.
  intros m1 m2 m3 A B.
  assert (MO : forall v, Mem.load Mint32 m1 bm MARIOOBJ_OFF = Some v -> Mem.load Mint32 m2 bm MARIOOBJ_OFF = Some v)
    by (intros v L; rewrite (mf_mo _ _ A); exact L).
  split.
  - exact (Ple_trans _ _ _ (mf_nb _ _ A) (mf_nb _ _ B)).
  - intros id b ch z I S. exact (eq_trans (mf_gl _ _ B id b ch z I S) (mf_gl _ _ A id b ch z I S)).
  - intros b S. destruct (mf_cut _ _ B b S) as [E | E]; [ | right; exact E ].
    destruct (mf_cut _ _ A b S) as [E1 | E1]; [ left; exact (eq_trans E E1) | right; exact (eq_trans E E1) ].
  - intros bc b o S L. refine (eq_trans (mf_cam _ _ B bc b o S _) (mf_cam _ _ A bc b o S L)).
    rewrite (mf_gl _ _ A camera._gCamera bc Mint32 0 ltac:(unfold mf_ids; cbn [In app]; auto 20) S). exact L.
  - exact (eq_trans (mf_mo _ _ B) (mf_mo _ _ A)).
  - intros pool mo M. exact (eq_trans (mf_num _ _ B _ _ (MO _ M)) (mf_num _ _ A _ _ M)).
  - intros pool mo i M I. exact (eq_trans (mf_coll _ _ B _ _ i (MO _ M) I) (mf_coll _ _ A _ _ i M I)).
  - intros pool mo M. exact (eq_trans (mf_rad _ _ B _ _ (MO _ M)) (mf_rad _ _ A _ _ M)).
  - intros U. exact (mf_us _ _ B (mf_us _ _ A U)).
  - intros U a L I. destruct (mf_dlg _ _ B (mf_us _ _ A U) a L I) as [E | (Tk & T)]; [ exact (mf_dlg _ _ A U a E I) | ].
    right. exact (conj Tk (talked_bk _ _ A U T)).
  - intros U pool mo k d ch M R N I.
    exact (eq_trans (mf_pool _ _ B (mf_us _ _ A U) _ _ _ _ _ (MO _ M) R N I) (mf_pool _ _ A U _ _ _ _ _ M R N I)).
  - intros U pool mo k M R N. destruct (mf_ist _ _ B (mf_us _ _ A U) _ _ k (MO _ M) R N) as [E | T].
    + destruct (mf_ist _ _ A U _ _ k M R N) as [E1 | T]; [ left; exact (eq_trans E E1) | right; exact T ].
    + right. exact (marked_bk _ _ A U _ _ _ M R N T).
  - intros U pool mo k d ch M R N I. exact (eq_trans (mf_all _ _ B (mf_us _ _ A U) _ _ k d ch (MO _ M) R N I) (mf_all _ _ A U _ _ k d ch M R N I)).
  - intros pool mo d ch M I. exact (eq_trans (mf_his _ _ B _ _ _ _ (MO _ M) I) (mf_his _ _ A _ _ _ _ M I)).
  - intros hd b o d P N D.
    exact (eq_trans (mf_node _ _ B hd b o d (proj2 (part_iff _ _ A hd) P) (node_fw _ _ A hd b o P N) D) (mf_node _ _ A hd b o d P N D)).
  - intros hd b o ch d P O D1 D2.
    exact (eq_trans (mf_surf _ _ B hd b o ch d (proj2 (part_iff _ _ A hd) P) (on_fw _ _ A hd _ P O) D1 D2) (mf_surf _ _ A hd b o ch d P O D1 D2)).
  - exact (flg_trans _ _ _ (mf_flg _ _ A) (mf_flg _ _ B)).
  - exact (tnum_trans _ _ _ (mf_tnum _ _ A) (mf_tnum _ _ B)).
  - intros pool mo z M I. destruct (mf_st _ _ B pool mo z (MO _ M) I) as [E | E]; [ | right; exact E ].
    destruct (mf_st _ _ A pool mo z M I) as [E1 | (k & R & L)]; [ left; exact (eq_trans E E1) | right; exists k; split; [ exact R | exact (eq_trans E L) ] ].
  - intros b S. destruct (mf_an _ _ A b S) as (A1 & A2). destruct (mf_an _ _ B b S) as (B1 & B2). exact (conj (eq_trans B1 A1) (eq_trans B2 A2)).
  - exact (eq_trans (mf_bs _ _ B) (mf_bs _ _ A)).
  - intros ch b z V G (O1 & O2). refine (eq_trans (mf_dynk _ _ B ch b z (Plt_Ple_trans _ _ _ V (mf_nb _ _ A)) G _) (mf_dynk _ _ A ch b z V G (conj O1 O2))). split.
    + intros ab bt ot S L. rewrite (proj2 (mf_an _ _ A ab S)) in L. exact (O1 ab bt ot S L).
    + destruct O2 as (bc & cb & co & S & L & O2). exists bc, cb, co. split; [ exact S | split; [ | exact O2 ] ].
      rewrite (mf_gl _ _ A camera._gCamera bc Mint32 0 ltac:(unfold mf_ids; cbn [In app]; auto 20) S). exact L.
Qed.
Lemma MFz_trans : forall m1 m2 m3, MFz m1 m2 -> MFz m2 m3 -> MFz m1 m3.
Proof.
  intros m1 m2 m3 A B. split; [ exact (MFb_trans _ _ _ A B) | ].
  intros U a L I. destruct (mf_use _ _ B (mf_us _ _ A U) a L I) as [((a0 & L0 & I0) & E) | (Mk & pool & mo & k & t & M & R & N & C & T & Ty & L2)].
    + destruct (mf_use _ _ A U a0 L0 I0) as [(X & E1) | (Mk & pool & mo & k & t & M & R & N & C & T & Ty & L2)]; [ left; exact (conj X (eq_trans E E1)) | right ].
      split; [ exact Mk | ]. exists pool, mo, k, t. repeat (split; [ assumption | ]). exact (eq_trans E L2).
    + right. split; [ exact Mk | ]. pose proof M as M0. rewrite (mf_mo _ _ A) in M0. exists pool, mo, k, t.
      split; [ exact M0 | split; [ exact R | split; [ exact N | split; [ exact (coll_bk _ _ A pool mo k M0 C) | split; [ | exact (conj Ty L2) ] ] ] ] ].
      rewrite <- (mf_pool _ _ A U pool mo k 304 Mint32 M0 R N ltac:(unfold mf_cells; cbn [In]; auto 20)). exact T.
Qed.
Lemma MFt_trans : forall m1 m2 m3, MFt m1 m2 -> MFt m2 m3 -> MFt m1 m3.
Proof. intros m1 m2 m3 (A & S) (B & T). exact (conj (MFz_trans _ _ _ A B) (time_same_trans _ _ _ S T)). Qed.
Lemma MF_trans : forall m1 m2 m3, MF m1 m2 -> MF m2 m3 -> MF m1 m3.
Proof. intros m1 m2 m3 [A S] [B T]. exact (Build_MFg _ _ (MFz_trans _ _ _ A B) (time_ok_trans _ _ _ S T)). Qed.

(* ---- from a walk's frame ---- *)
Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.

Lemma not_rblk : forall rl b z n, ~ rblk rl b -> roff rl b z n.
Proof. intros rl b z n H b' o s I. left. intros ->. apply H. exists o. exact (regs_in _ _ _ _ I). Qed.

(* a global that is not one of the regions *)
Lemma sym_off : forall m d id b, ffw_facts ge bm m d ->
  existsb (Pos.eqb id) (level_update._gMarioStates :: object_list_processor._gObjectPool :: ffw_reg_ids) = false ->
  Genv.find_symbol ge id = Some b -> ~ rblk (ff_rl_of bm d) b.
Proof.
  intros m d id b F N S R.
  assert (X : forall id', In id' (level_update._gMarioStates :: object_list_processor._gObjectPool :: ffw_reg_ids) ->
              Genv.find_symbol ge id' = Some b -> False).
  { intros id' I S'. assert (E : id' = id) by (eapply Genv.genv_vars_inj; [ exact S' | exact S ]). subst id'.
    assert (Y : existsb (Pos.eqb id) (level_update._gMarioStates :: object_list_processor._gObjectPool :: ffw_reg_ids) = true)
      by (apply existsb_exists; exists id; split; [ exact I | apply Pos.eqb_refl ]). congruence. }
  destruct (ffw_rl_cases ge bm m d b F R) as [-> | [-> | [-> | (id' & I' & S')]]].
  - exact (X _ (or_introl eq_refl) Hbm).
  - exact (X _ (or_intror (or_introl eq_refl)) (ff_Spool _ _ _ _ F)).
  - pose proof (Genv.genv_symb_range ge id S) as G. pose proof (ff_Dbt _ _ _ _ F). unfold Plt, Ple in *. lia.
  - exact (X _ (or_intror (or_intror I')) S').
Qed.

(* of a dynamic block the regions hold the animation buffer only *)
Lemma dyn_rl : forall m d b z n, ffw_facts ge bm m d -> Ple (Genv.genv_next ge) b ->
  b <> fw_bt d \/ z + n <= u (fw_ot d) \/ u (fw_ot d) + AnimData.BUFSZ <= z -> roff (ff_rl_of bm d) b z n.
Proof.
  intros m d b z n F Pg BB.
  assert (NS : forall id x, Genv.find_symbol ge id = Some x -> x <> b)
    by (intros id x Sx ->; pose proof (Genv.genv_symb_range ge id Sx); unfold Plt, Ple in *; lia).
  destruct (eq_block b (fw_bt d)) as [-> | Nb].
  - destruct BB as [BB | BB]; [ destruct (BB eq_refl) | ].
    intros b' o' s I. destruct (eq_block b' (fw_bt d)) as [-> | N']; [ right | left; exact N' ].
    pose proof (ff_S1 _ _ _ _ F). pose proof (ff_S2 _ _ _ _ F). pose proof (ff_S3 _ _ _ _ F). pose proof (ff_S5 _ _ _ _ F).
    pose proof (ff_S6 _ _ _ _ F). pose proof (ff_S7 _ _ _ _ F). pose proof (ff_S8 _ _ _ _ F). pose proof (ff_SL _ _ _ _ F).
    pose proof (ff_SP _ _ _ _ F). pose proof (ff_SR _ _ _ _ F). pose proof (ff_SRC _ _ _ _ F). pose proof (ff_SMS _ _ _ _ F).
    pose proof (ff_SBS _ _ _ _ F). pose proof (ff_SFA _ _ _ _ F). pose proof (ff_Spool _ _ _ _ F).
    unfold ff_rl_of, ff_rl in I. cbn [map rregs In] in I.
    repeat (destruct I as [I | I];
      [ first [ (injection I as E2 E3; rewrite <- E2, <- E3; change (Int.unsigned (Int.repr AnimData.BUFSZ)) with AnimData.BUFSZ; lia)
              | (exfalso; injection I as E1 E2 E3; match goal with Sx : Genv.find_symbol _ _ = Some ?x, E1 : ?x = fw_bt d |- _ => exact (NS _ _ Sx E1) end) ] | ]).
    destruct I.
  - apply not_rblk. intros R. destruct (ffw_rl_cases ge bm m d b F R) as [E | [E | [E | (id & _ & Sx)]]].
    + exact (NS _ _ Hbm (eq_sym E)).
    + exact (NS _ _ (ff_Spool _ _ _ _ F) (eq_sym E)).
    + exact (Nb E).
    + exact (NS _ _ Sx eq_refl).
Qed.

(* the camera's cutscene byte is off the regions (the animation buffer is the only one in its block) *)
Lemma cam_off : forall m d bc b o, ffw_facts ge bm m d -> lvl_w ge m ->
  Genv.find_symbol ge camera._gCamera = Some bc -> Mem.load Mint32 m bc 0 = Some (Vptr b o) ->
  Plt b (Mem.nextblock m) /\ roff (ff_rl_of bm d) b (u o + 48) 1.
Proof.
  intros m d bc b o F LV S L.
  destruct (lvl_w_cam _ _ LV) as (_ & CB & (PIN & _) & _).
  destruct (PIN bc S b o L) as (ga & bad & o1 & Sg & Lg & Lc).
  destruct (CB ga bad o1 Sg Lg) as (cb & co & Lc' & Pg & BT & (n & Ln & _) & _).
  rewrite Lc in Lc'. injection Lc' as <- <-.
  split.
  { eapply Mem.valid_access_valid_block. eapply Mem.valid_access_implies; [ eapply Mem.load_valid_access; exact Ln | constructor ]. }
  apply (dyn_rl m d b _ _ F Pg). pose proof (BT _ _ _ (ff_S5 _ _ _ _ F) (ff_Lb _ _ _ _ F)) as BB. unfold CAM_SZ in BB.
  destruct BB as [BB | BB]; [ left; exact (not_eq_sym BB) | right; lia ].
Qed.

(* the four list cells, each by the walk *)
Lemma coll4 : forall m m' b z, same m m' Mint32 b (z + COLL_OFF) -> same m m' Mint32 b (z + (COLL_OFF + 4)) ->
  same m m' Mint32 b (z + (COLL_OFF + 8)) -> same m m' Mint32 b (z + (COLL_OFF + 12)) ->
  forall i, 0 <= i < 4 -> same m m' Mint32 b (z + COLL_OFF + 4 * i).
Proof.
  intros m m' b z A B C D i Hi. assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3) by lia.
  destruct E as [-> | [-> | [-> | ->]]].
  - replace (z + COLL_OFF + 4 * 0) with (z + COLL_OFF) by lia. exact A.
  - replace (z + COLL_OFF + 4 * 1) with (z + (COLL_OFF + 4)) by lia. exact B.
  - replace (z + COLL_OFF + 4 * 2) with (z + (COLL_OFF + 8)) by lia. exact C.
  - replace (z + COLL_OFF + 4 * 3) with (z + (COLL_OFF + 12)) by lia. exact D.
Qed.

(* used_slot after: the action is not a pole / cannon one, or usedObj is kept *)
Lemma dlg_act : forall m m' a, Mem.load Mint32 m' bm 12 = Some (Vint a) ->
  (In (Int.unsigned a) dlg_acts -> Mem.load Mint32 m bm 12 = Some (Vint a) \/ (tk /\ talked m)) -> dlg_ok m m'.
Proof. intros m m' a L D a' L' I. rewrite L in L'. injection L' as <-. exact (D I). Qed.
Lemma dlg_none : forall m m' a, Mem.load Mint32 m' bm 12 = Some (Vint a) ->
  existsb (Z.eqb (Int.unsigned a)) dlg_acts = false -> dlg_ok m m'.
Proof.
  intros m m' a L N. apply (dlg_act m m' a L). intros I. exfalso.
  assert (T : existsb (Z.eqb (Int.unsigned a)) dlg_acts = true) by (apply existsb_exists; exists (Int.unsigned a); split; [ exact I | apply Z.eqb_refl ]).
  congruence.
Qed.
Lemma us_act : forall m m' a, Mem.load Mint32 m' bm 12 = Some (Vint a) -> ~ In (Int.unsigned a) used_acts -> dlg_ok m m' -> act_ok m m'.
Proof. intros m m' a L N D. split; [ | split; [ intros _; exact D | ] ]; intros _ a' L' H; rewrite L in L'; injection L' as <-; destruct (N H). Qed.
Lemma us_used : forall m m' a, Mem.load Mint32 m bm 12 = Some (Vint a) -> In (Int.unsigned a) used_acts ->
  same m m' Mint32 bm USED_OFF -> same m m' Mint32 bm MARIOOBJ_OFF -> dlg_ok m m' -> act_ok m m'.
Proof.
  intros m m' a L I E1 E2 D. split; [ | split; [ intros _; exact D | intros _ a' _ _; left; split; [ exists a; exact (conj L I) | exact E1 ] ] ]. intros U a' _ _. destruct (U a L I) as (mb & mo & k & R & L1 & L2).
  exists mb, mo, k. rewrite E1, E2. auto.
Qed.
Lemma us_keep : forall m m', (forall o, o = MARIOOBJ_OFF \/ o = 12 \/ o = USED_OFF -> same m m' Mint32 bm o) -> act_ok m m'.
Proof.
  intros m m' E. split; [ | split; [ intros _ a L _; left; rewrite <- (E 12 ltac:(auto)); exact L | ] ].
  2: { intros _ a L I. left. split; [ exists a; rewrite <- (E 12 ltac:(auto)); exact (conj L I) | exact (E USED_OFF ltac:(auto)) ]. }
  intros U a L I. rewrite (E 12 ltac:(auto)) in L. destruct (U a L I) as (mb & mo & k & R & L1 & L2).
  exists mb, mo, k. rewrite (E MARIOOBJ_OFF ltac:(auto)), (E USED_OFF ltac:(auto)). auto.
Qed.

(* the surface lists, off the regions of a world fact *)
Lemma nodes_reg : forall m m' gp vs, Wff ge m gp SZ_SURFACE vs -> keepR vs m m' ->
  (forall hd b o d, part_head ge m hd -> node m hd b o -> d = SN_NEXT \/ d = SN_SURF ->
    same m m' Mint32 b (u (Ptrofs.add o (Ptrofs.repr d))))
  /\ (forall hd b o ch d, part_head ge m hd -> on_list m hd (Vptr b o) -> 0 <= d -> d + size_chunk ch <= 48 ->
    same m m' ch b (u (Ptrofs.add o (Ptrofs.repr d)))).
Proof.
  intros m m' gp vs (_ & _ & W3 & W4 & _) OFF. split.
  - intros hd b o dd P N D. pose proof (W3 hd P) as W. clear P. induction N as [ b o | b o nx b' o' L N IH ].
    + inversion W as [| bn on nx V O L W' ]; subst. apply OFF; [ exact V | exact (O dd D) ].
    + inversion W as [| bn on nx' V O L' W' ]; subst. rewrite L in L'. injection L' as <-. exact (IH W').
  - intros hd b o ch dd P O D1 D2. destruct (W4 hd _ P O) as (b' & o' & E & V & Oo & R & _). injection E as <- <-.
    apply OFF; [ exact V | ]. pose proof (size_chunk_pos ch) as Sz. pose proof (Ptrofs.unsigned_range o) as Uo.
    unfold SZ_SURFACE in *. assert (EM : Ptrofs.modulus = 4294967296) by reflexivity. assert (MU : Ptrofs.max_unsigned = 4294967295) by reflexivity.
    assert (X : u (Ptrofs.add o (Ptrofs.repr dd)) = u o + dd).
    { unfold Ptrofs.add. rewrite (Ptrofs.unsigned_repr dd) by lia. apply Ptrofs.unsigned_repr. lia. }
    rewrite X. apply (roff_sub _ _ _ _ _ _ R); lia.
Qed.

(* the walks' form; the cannon's walk stores into usedObj, so its pool cells are its own *)
Theorem mf_offP : forall m m' d, ffw ge bm m -> ffw_facts ge bm m d -> lvl_w ge m ->
  Ple (Mem.nextblock m) (Mem.nextblock m') ->
  keepR (ff_rl_of bm d) m m' ->
  (used_slot bm m -> forall k dd ch, 0 <= k < 240 -> apart_mo (fw_oo d) k -> In (dd, ch) mf_cells ->
     same m m' ch (fw_bo d) (k * 608 + dd)) ->
  (used_slot bm m -> forall k, 0 <= k < 240 -> apart_mo (fw_oo d) k ->
     same m m' Mint32 (fw_bo d) (k * 608 + MF_IST) \/ marked m (fw_bo d) (fw_oo d) k) ->
  act_ok m m' ->
  same m m' Mint32 bm MARIOOBJ_OFF ->
  same m m' Mint16signed (fw_bo d) (u (fw_oo d) + NUMCOLL_OFF) ->
  (forall i, 0 <= i < 4 -> same m m' Mint32 (fw_bo d) (u (fw_oo d) + COLL_OFF + 4 * i)) ->
  same m m' Mfloat32 (fw_bo d) (u (fw_oo d) + 504) ->
  (used_slot bm m -> forall k dd ch, 0 <= k < 240 -> apart_mo (fw_oo d) k -> offist dd ch ->
     same m m' ch (fw_bo d) (k * 608 + dd)) ->
  (forall dd ch, In (dd, ch) own_cells -> same m m' ch (fw_bo d) (u (fw_oo d) + dd)) ->
  (forall o, o = 120 \/ o = 124 \/ o = 128 \/ o = 132 \/ o = 152 -> same m m' Mint32 bm o) ->
  an_ok m m' ->
  MFt m m'.
Proof.
  intros m m' d (GN & _ & _) F LV NB OFF PC IST US MO NC CC RAD ALL HIS ST AN.
  assert (MS : forall pool mo, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) -> pool = fw_bo d /\ mo = fw_oo d).
  { intros pool mo L. pose proof (ff_Lo _ _ _ _ F) as Lo. change FFW_OBJ with MARIOOBJ_OFF in Lo.
    rewrite Lo in L. injection L as <- <-. auto. }
  assert (GB : forall id b, Genv.find_symbol ge id = Some b -> Plt b (Mem.nextblock m))
    by (intros id b S; pose proof (Genv.genv_symb_range ge id S); unfold Plt, Ple in *; lia).
  assert (GK : forall id b ch z, existsb (Pos.eqb id) (level_update._gMarioStates :: object_list_processor._gObjectPool :: ffw_reg_ids) = false ->
    Genv.find_symbol ge id = Some b -> same m m' ch b z)
    by (intros id b ch z N S; exact (OFF ch b z (GB id b S) (not_rblk _ _ _ _ (sym_off m d id b F N S)))).
  split; [ | intros b S; exact (GK TSS b _ _ ltac:(vm_compute; reflexivity) S) ].
  split; [ | exact (proj2 (proj2 US)) ]. split.
  - exact NB.
  - intros id b ch z I S. refine (GK id b ch z _ S). revert id I S. intros id I _.
    assert (E : forallb (fun id => negb (existsb (Pos.eqb id) (level_update._gMarioStates :: object_list_processor._gObjectPool :: ffw_reg_ids))) mf_ids = true)
      by (vm_compute; reflexivity).
    exact (proj1 (negb_true_iff _) (proj1 (forallb_forall _ _) E id I)).
  - intros b S. left. exact (GK camera._sObjectCutscene b _ _ ltac:(vm_compute; reflexivity) S).
  - intros bc b o S L. destruct (cam_off m d bc b o F LV S L) as (V & R). exact (OFF Mint8unsigned b _ V R).
  - exact MO.
  - intros pool mo L. destruct (MS _ _ L) as (-> & ->). exact NC.
  - intros pool mo i L I. destruct (MS _ _ L) as (-> & ->). exact (CC i I).
  - intros pool mo L. destruct (MS _ _ L) as (-> & ->). exact RAD.
  - exact (proj1 US).
  - exact (proj1 (proj2 US)).
  - intros U pool mo k dd ch L. destruct (MS _ _ L) as (-> & ->). exact (PC U k dd ch).
  - intros U pool mo k L. destruct (MS _ _ L) as (-> & ->). exact (IST U k).
  - intros U pool mo k dd ch L. destruct (MS _ _ L) as (-> & ->). exact (ALL U k dd ch).
  - intros pool mo dd ch L. destruct (MS _ _ L) as (-> & ->). exact (HIS dd ch).
  - exact (proj1 (nodes_reg m m' _ _ (ff_W _ _ _ _ F) OFF)).
  - exact (proj2 (nodes_reg m m' _ _ (ff_W _ _ _ _ F) OFF)).
  - apply flg_same. intros b S. exact (GK camera._gCameraMovementFlags b _ _ ltac:(vm_compute; reflexivity) S).
  - apply tnum_same. intros b S. exact (GK TSS b _ _ ltac:(vm_compute; reflexivity) S).
  - apply st_same. intros o Ho. apply ST. tauto.
  - exact AN.
  - apply ST. unfold FFW_BODY. tauto.
  - intros ch b z V G (O & _). exact (OFF ch b z V (dyn_rl m d b z _ F G (O _ _ _ (ff_S5 _ _ _ _ F) (ff_Lb _ _ _ _ F)))).
Qed.

(* THE WALKS' FORM: KbRow / FfRow / AhwRow / LedgeRow / PoleRowT *)
Theorem mf_off : forall m m' d, ffw ge bm m -> ffw_facts ge bm m d -> lvl_w ge m ->
  Ple (Mem.nextblock m) (Mem.nextblock m') ->
  keepR (ff_rl_of bm d) m m' ->
  (forall ch z, z + size_chunk ch <= u (fw_oo d) \/ u (fw_oo d) + SZ_OBJECT <= z -> same m m' ch (fw_bo d) z) ->
  act_ok m m' ->
  same m m' Mint32 bm MARIOOBJ_OFF ->
  same m m' Mint16signed (fw_bo d) (u (fw_oo d) + NUMCOLL_OFF) ->
  (forall i, 0 <= i < 4 -> same m m' Mint32 (fw_bo d) (u (fw_oo d) + COLL_OFF + 4 * i)) ->
  same m m' Mfloat32 (fw_bo d) (u (fw_oo d) + 504) ->
  (forall dd ch, In (dd, ch) own_cells -> same m m' ch (fw_bo d) (u (fw_oo d) + dd)) ->
  (forall o, o = 120 \/ o = 124 \/ o = 128 \/ o = 132 \/ o = 152 -> same m m' Mint32 bm o) ->
  an_ok m m' ->
  MFt m m'.
Proof.
  intros m m' d Hf F LV NB OFF OBJ US MO NC CC RAD HIS ST AN. apply (mf_offP m m' d Hf F LV NB OFF); [ | | exact US | exact MO | exact NC | exact CC | exact RAD | | exact HIS | exact ST | exact AN ].
  - intros _ k dd ch R N I. apply OBJ. unfold apart_mo in N. pose proof (mf_cells_in _ _ I). unfold SZ_OBJECT. lia.
  - intros _ k R N. left. apply OBJ. unfold apart_mo in N. unfold SZ_OBJECT, MF_IST. cbn [size_chunk]. lia.
  - intros _ k dd ch R N (I1 & I2 & _). apply OBJ. unfold apart_mo in N. unfold SZ_OBJECT. lia.
Qed.

(* ---- from a hole ---- *)
Lemma cam_dyn : forall m bc b o, lvl_w ge m ->
  Genv.find_symbol ge camera._gCamera = Some bc -> Mem.load Mint32 m bc 0 = Some (Vptr b o) ->
  Plt b (Mem.nextblock m) /\ Ple (Genv.genv_next ge) b.
Proof.
  intros m bc b o LV S L.
  destruct (lvl_w_cam _ _ LV) as (_ & CB & (PIN & _) & _).
  destruct (PIN bc S b o L) as (ga & bad & o1 & Sg & Lg & Lc).
  destruct (CB ga bad o1 Sg Lg) as (cb & co & Lc' & Pg & BT & (n & Ln & _) & _).
  rewrite Lc in Lc'. injection Lc' as <- <-. split; [ | exact Pg ].
  eapply Mem.valid_access_valid_block. eapply Mem.valid_access_implies; [ eapply Mem.load_valid_access; exact Ln | constructor ].
Qed.

(* the surface lists and the Camera are dynamic blocks (Wff's dyn_list, cam_w) *)
Theorem mf_dynb : forall m m' pool mo, ffw ge bm m -> lvl_w ge m ->
  Ple (Mem.nextblock m) (Mem.nextblock m') ->
  Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) ->
  (forall ch b z, Plt b (Mem.nextblock m) -> Ple (Genv.genv_next ge) b -> same m m' ch b z) ->
  (forall id b ch z, In id mf_ids -> Genv.find_symbol ge id = Some b -> same m m' ch b z) ->
  (forall b, Genv.find_symbol ge camera._sObjectCutscene = Some b ->
     same m m' Mint8unsigned b 0 \/ Mem.load Mint8unsigned m' b 0 = Some (Vint READ_MESSAGE)) ->
  same m m' Mint32 bm MARIOOBJ_OFF ->
  same m m' Mint16signed pool (u mo + NUMCOLL_OFF) ->
  (forall i, 0 <= i < 4 -> same m m' Mint32 pool (u mo + COLL_OFF + 4 * i)) ->
  same m m' Mfloat32 pool (u mo + 504) ->
  (used_slot bm m -> used_slot bm m') /\ (used_slot bm m -> dlg_ok m m') ->
  (used_slot bm m -> forall k d ch, 0 <= k < 240 -> apart_mo mo k -> In (d, ch) mf_cells -> same m m' ch pool (k * 608 + d)) ->
  (used_slot bm m -> forall k, 0 <= k < 240 -> apart_mo mo k -> same m m' Mint32 pool (k * 608 + MF_IST) \/ marked m pool mo k) ->
  (used_slot bm m -> forall k dd ch, 0 <= k < 240 -> apart_mo mo k -> offist dd ch ->
     same m m' ch pool (k * 608 + dd)) ->
  (forall dd ch, In (dd, ch) own_cells -> same m m' ch pool (u mo + dd)) ->
  flg_ok m m' -> tnum_ok m m' -> st_ok m m' -> an_ok m m' -> same m m' Mint32 bm FFW_BODY ->
  MFzb m m'.
Proof.
  intros m m' pool mo (_ & (d & F) & _) LV NB LO DY GL CUT MO NC CC RAD US PC IST ALL HIS FLG TNM STO AN BS.
  pose proof (ff_W _ _ _ _ F) as (_ & _ & _ & W4 & _ & W6 & _).
  split; try assumption; try exact (proj1 US); try exact (proj2 US).
  - intros bc b o S L. destruct (cam_dyn m bc b o LV S L) as (V & G). exact (DY _ _ _ V G).
  - intros pool' mo' L. rewrite LO in L. injection L as <- <-. exact NC.
  - intros pool' mo' i L I. rewrite LO in L. injection L as <- <-. exact (CC i I).
  - intros pool' mo' L. rewrite LO in L. injection L as <- <-. exact RAD.
  - intros U pool' mo' k dd ch L. rewrite LO in L. injection L as <- <-. exact (PC U k dd ch).
  - intros U pool' mo' k L. rewrite LO in L. injection L as <- <-. exact (IST U k).
  - intros U pool' mo' k dd ch L. rewrite LO in L. injection L as <- <-. exact (ALL U k dd ch).
  - intros pool' mo' dd ch L. rewrite LO in L. injection L as <- <-. exact (HIS dd ch).
  - intros hd b o dd P N _. pose proof (proj1 (W6 hd P)) as W. clear P. induction N as [ b o | b o nx b' o' L N IH ].
    + inversion W as [| bn on nx V O L W' ]; subst. apply DY; [ exact V | unfold Plt, Ple in *; lia ].
    + inversion W as [| bn on nx' V O L' W' ]; subst. rewrite L in L'. injection L' as <-. exact (IH W').
  - intros hd b o ch dd P O _ _. destruct (W4 hd _ P O) as (b' & o' & E & V & _). injection E as <- <-.
    exact (DY _ _ _ V (proj2 (W6 hd P) b o O)).
  - intros ch b z V G _. exact (DY ch b z V G).
Qed.
Theorem mf_dyn : forall m m' pool mo, ffw ge bm m -> lvl_w ge m ->
  Ple (Mem.nextblock m) (Mem.nextblock m') ->
  Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) ->
  (forall ch b z, Plt b (Mem.nextblock m) -> Ple (Genv.genv_next ge) b -> same m m' ch b z) ->
  (forall id b ch z, In id mf_ids -> Genv.find_symbol ge id = Some b -> same m m' ch b z) ->
  (forall b, Genv.find_symbol ge camera._sObjectCutscene = Some b ->
     same m m' Mint8unsigned b 0 \/ Mem.load Mint8unsigned m' b 0 = Some (Vint READ_MESSAGE)) ->
  same m m' Mint32 bm MARIOOBJ_OFF ->
  same m m' Mint16signed pool (u mo + NUMCOLL_OFF) ->
  (forall i, 0 <= i < 4 -> same m m' Mint32 pool (u mo + COLL_OFF + 4 * i)) ->
  same m m' Mfloat32 pool (u mo + 504) ->
  act_ok m m' ->
  (used_slot bm m -> forall k d ch, 0 <= k < 240 -> apart_mo mo k -> In (d, ch) mf_cells -> same m m' ch pool (k * 608 + d)) ->
  (used_slot bm m -> forall k, 0 <= k < 240 -> apart_mo mo k -> same m m' Mint32 pool (k * 608 + MF_IST) \/ marked m pool mo k) ->
  (used_slot bm m -> forall k dd ch, 0 <= k < 240 -> apart_mo mo k -> offist dd ch ->
     same m m' ch pool (k * 608 + dd)) ->
  (forall dd ch, In (dd, ch) own_cells -> same m m' ch pool (u mo + dd)) ->
  flg_ok m m' -> tnum_ok m m' -> st_ok m m' -> an_ok m m' -> same m m' Mint32 bm FFW_BODY ->
  MFz m m'.
Proof.
  intros m m' pool mo H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21. split; [ | exact (proj2 (proj2 H12)) ].
  exact (mf_dynb m m' pool mo H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 (conj (proj1 H12) (proj1 (proj2 H12))) H13 H14 H15 H16 H17 H18 H19 H20 H21).
Qed.

(* a call that keeps Mario's state, the pool and mf_ids whole (set_camera_mode's hole, HoleC) *)
Lemma mf_reg : forall m m' gp vs pool mo, Wff ge m gp SZ_SURFACE vs -> keepR vs m m' ->
  Ple (Mem.nextblock m) (Mem.nextblock m') ->
  Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) ->
  (forall ch z, same m m' ch bm z) -> (forall ch z, same m m' ch pool z) ->
  (forall id b ch z, In id mf_ids -> Genv.find_symbol ge id = Some b -> same m m' ch b z) ->
  (forall b, Genv.find_symbol ge camera._sObjectCutscene = Some b -> same m m' Mint8unsigned b 0) ->
  (forall bc b o, Genv.find_symbol ge camera._gCamera = Some bc -> Mem.load Mint32 m bc 0 = Some (Vptr b o) ->
    same m m' Mint8unsigned b (u o + 48)) ->
  time_same m m' -> flg_ok m m' -> an_ok m m' -> dyn_ok m m' ->
  MFt m m'.
Proof.
  intros m m' gp vs pool mo W R NB LO KM KO GL CUT CAM TM FLG AN DK.
  assert (P : forall pool' mo', Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool' mo') -> pool' = pool)
    by (intros pool' mo' L; congruence).
  split; [ | exact TM ]. split; [ | exact (proj2 (proj2 (us_keep m m' (fun o _ => KM Mint32 o)))) ]. split.
  - exact NB.
  - exact GL.
  - intros b S. left. exact (CUT b S).
  - exact CAM.
  - apply KM.
  - intros pool' mo' L. rewrite (P _ _ L). apply KO.
  - intros pool' mo' i L _. rewrite (P _ _ L). apply KO.
  - intros pool' mo' L. rewrite (P _ _ L). apply KO.
  - exact (proj1 (us_keep m m' (fun o _ => KM Mint32 o))).
  - exact (proj1 (proj2 (us_keep m m' (fun o _ => KM Mint32 o)))).
  - intros _ pool' mo' k d ch L _ _ _. rewrite (P _ _ L). apply KO.
  - intros _ pool' mo' k L _ _. left. rewrite (P _ _ L). apply KO.
  - intros _ pool' mo' k d ch L _ _ _. rewrite (P _ _ L). apply KO.
  - intros pool' mo' d ch L _. rewrite (P _ _ L). apply KO.
  - exact (proj1 (nodes_reg m m' gp vs W R)).
  - exact (proj2 (nodes_reg m m' gp vs W R)).
  - exact FLG.
  - exact (tnum_same _ _ TM).
  - exact (st_same m m' (fun o _ => KM Mint32 o)).
  - exact AN.
  - apply KM.
  - exact DK.
Qed.

(* k (relative to Mario's object, s bytes) is outside his object or in a cell of it MF keeps *)
Definition ocell (k s : Z) : Prop := k + s <= 0 \/ 608 <= k \/ (112 <= k /\ k + s <= 136) \/ (504 <= k /\ k + s <= 508)
  \/ (0 <= k /\ k + s <= 2) \/ (304 <= k /\ k + s <= 308) \/ (332 <= k /\ k + s <= 336)
  \/ (160 <= k /\ k + s <= 172) \/ (4 <= k /\ k + s <= 24) \/ (96 <= k /\ k + s <= 144) \/ (460 <= k /\ k + s <= 504) \/ (524 <= k /\ k + s <= 528) \/ (604 <= k /\ k + s <= 608).
Lemma own_ocell : forall d ch, In (d, ch) own_cells -> ocell d (size_chunk ch).
Proof.
  intros d ch I. unfold own_cells in I. cbn [In] in I. unfold ocell.
  repeat (destruct I as [I | I]; [ injection I as <- <-; cbn [size_chunk]; lia | ]). destruct I.
Qed.

(* a call that changes only the globals W, Mario's state and his object *)
Definition mf_free (W : list ident) : bool :=
  forallb (fun id => negb (existsb (Pos.eqb id) (object_list_processor._gObjectPool :: mario._gMarioAnimsBuf :: mf_ids))) W.
Lemma mf_free_app : forall a b, mf_free (a ++ b) = mf_free a && mf_free b.
Proof. intros a b. exact (forallb_app _ a b). Qed.
Theorem mf_hole : forall m m' pool mo (W : list ident), ffw ge bm m -> lvl_w ge m ->
  Ple (Mem.nextblock m) (Mem.nextblock m') ->
  Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) ->
  mf_free W = true ->
  (existsb (Pos.eqb camera._sObjectCutscene) W = false
   \/ forall b, Genv.find_symbol ge camera._sObjectCutscene = Some b ->
        same m m' Mint8unsigned b 0 \/ Mem.load Mint8unsigned m' b 0 = Some (Vint READ_MESSAGE)) ->
  (forall ch b z, Plt b (Mem.nextblock m) -> (forall id, In id W -> Genv.find_symbol ge id <> Some b) -> b <> bm ->
     b <> pool \/ ocell (z - u mo) (size_chunk ch) -> same m m' ch b z) ->
  (existsb (Pos.eqb camera._gCameraMovementFlags) W = false \/ flg_ok m m') ->
  (existsb (Pos.eqb TSS) W = false \/ tnum_ok m m') ->
  same m m' Mint32 bm MARIOOBJ_OFF -> act_ok m m' -> st_ok m m' -> same m m' Mint32 bm FFW_BODY ->
  MFz m m' /\ (existsb (Pos.eqb TSS) W = false -> time_same m m').
Proof.
  intros m m' pool mo W Hf HL NB LO NW HC LD FG TG MO US STO BS.
  pose proof Hf as (_ & (d & F) & _).
  pose proof (ff_Spool _ _ _ _ F) as Sp. pose proof (ff_Lo _ _ _ _ F) as Lo.
  assert (VG : forall id b, Genv.find_symbol ge id = Some b -> Plt b (Mem.nextblock m))
    by (intros id b S; exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) (proj1 Hf))).
  change FFW_OBJ with MARIOOBJ_OFF in Lo. rewrite LO in Lo. injection Lo as E1 _. rewrite <- E1 in Sp. clear E1.
  assert (SI : forall i j b, Genv.find_symbol ge i = Some b -> Genv.find_symbol ge j = Some b -> i = j)
    by (intros i j b S1 S2; eapply Genv.genv_vars_inj; [ exact S1 | exact S2 ]).
  assert (GN : forall id b, Genv.find_symbol ge id = Some b -> ~ Ple (Genv.genv_next ge) b)
    by (intros id b S; pose proof (Genv.genv_symb_range ge _ S); unfold Plt, Ple in *; lia).
  assert (NP : pool <> bm).
  { intros E. rewrite E in Sp. pose proof (SI _ _ _ Sp Hbm) as X. vm_compute in X. discriminate X. }
  assert (OP : forall ch z, ocell (z - u mo) (size_chunk ch) -> same m m' ch pool z).
  { intros ch z O. apply LD; [ exact (VG _ _ Sp) | | exact NP | right; exact O ].
    intros id I S. pose proof (proj1 (forallb_forall _ _) NW id I) as N. cbv beta in N.
    rewrite (SI _ _ _ S Sp) in N. cbn [existsb] in N. rewrite Pos.eqb_refl in N. discriminate N. }
  assert (G1 : forall id b ch z, Genv.find_symbol ge id = Some b -> existsb (Pos.eqb id) W = false ->
             id <> level_update._gMarioStates -> id <> object_list_processor._gObjectPool -> same m m' ch b z).
  { intros id b ch z S N N1 N2. apply LD; [ exact (VG _ _ S) | | | ].
    - intros id' I S'. rewrite (SI _ _ _ S' S) in I.
      assert (T : existsb (Pos.eqb id) W = true) by (apply existsb_exists; exists id; split; [ exact I | apply Pos.eqb_refl ]). congruence.
    - intros ->. exact (N1 (SI _ _ _ S Hbm)).
    - left. intros ->. exact (N2 (SI _ _ _ S Sp)). }
  split; [ | intros N b S; apply (G1 TSS b _ _ S N); intros E; vm_compute in E; discriminate E ].
  apply (mf_dyn m m' pool mo Hf HL NB LO).
  - intros ch b z V G. apply LD; [ exact V | | | ].
    + intros id _ S. exact (GN _ _ S G).
    + intros ->. exact (GN _ _ Hbm G).
    + left. intros ->. exact (GN _ _ Sp G).
  - intros id b ch z I S. apply (G1 id b ch z S).
    + destruct (existsb (Pos.eqb id) W) eqn:E; [ | reflexivity ].
      apply existsb_exists in E as (x & Ix & Ex). apply Pos.eqb_eq in Ex. subst x.
      pose proof (proj1 (forallb_forall _ _) NW id Ix) as N. cbv beta in N. cbn [existsb] in N.
      apply negb_true_iff, orb_false_iff in N as [_ N]. apply orb_false_iff in N as [_ N]. exfalso. exact (mf_not_in _ N I).
    + intros ->. revert I. apply mf_not_in. vm_compute. reflexivity.
    + intros ->. revert I. apply mf_not_in. vm_compute. reflexivity.
  - intros b S. destruct HC as [HC | HC]; [ left | exact (HC b S) ].
    apply (G1 _ _ _ _ S HC); intros E; vm_compute in E; discriminate E.
  - exact MO.
  - apply OP. right. right. left. unfold NUMCOLL_OFF. cbn [size_chunk]. lia.
  - intros i I. apply OP. right. right. left. unfold COLL_OFF. cbn [size_chunk]. lia.
  - apply OP. right. right. right. left. cbn [size_chunk]. lia.
  - exact US.
  - intros _ k dd ch K A I. apply OP. pose proof (mf_cells_in _ _ I). unfold apart_mo in A. unfold ocell. lia.
  - intros _ k K A. left. apply OP. unfold apart_mo in A. unfold ocell, MF_IST. cbn [size_chunk]. lia.
  - intros _ k dd ch K A (I1 & I2 & _). apply OP. unfold apart_mo in A. unfold ocell. lia.
  - intros dd ch I. apply OP. replace (u mo + dd - u mo) with dd by lia. exact (own_ocell dd ch I).
  - destruct FG as [FG | FG]; [ | exact FG ]. apply flg_same. intros b S. apply (G1 _ _ _ _ S FG); intros E; vm_compute in E; discriminate E.
  - destruct TG as [TG | TG]; [ | exact TG ]. apply tnum_same. intros b S. apply (G1 _ _ _ _ S TG); intros E; vm_compute in E; discriminate E.
  - exact STO.
  - intros b S. assert (NA : existsb (Pos.eqb mario._gMarioAnimsBuf) W = false).
    { destruct (existsb (Pos.eqb mario._gMarioAnimsBuf) W) eqn:E; [ | reflexivity ].
      apply existsb_exists in E as (x & Ix & Ex). apply Pos.eqb_eq in Ex. subst x.
      pose proof (proj1 (forallb_forall _ _) NW _ Ix) as N. cbv beta in N. cbn [existsb] in N. rewrite Pos.eqb_refl, orb_true_r in N. discriminate N. }
    split; apply (G1 _ _ _ _ S NA); intros E; vm_compute in E; discriminate E.
  - exact BS.
Qed.

(* ... and keeps the time-stop word *)
Definition mf_freet (W : list ident) : bool := mf_free W && negb (existsb (Pos.eqb TSS) W).
Theorem mf_hole_t : forall m m' pool mo (W : list ident), ffw ge bm m -> lvl_w ge m ->
  Ple (Mem.nextblock m) (Mem.nextblock m') ->
  Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) ->
  mf_freet W = true ->
  (existsb (Pos.eqb camera._sObjectCutscene) W = false
   \/ forall b, Genv.find_symbol ge camera._sObjectCutscene = Some b ->
        same m m' Mint8unsigned b 0 \/ Mem.load Mint8unsigned m' b 0 = Some (Vint READ_MESSAGE)) ->
  (forall ch b z, Plt b (Mem.nextblock m) -> (forall id, In id W -> Genv.find_symbol ge id <> Some b) -> b <> bm ->
     b <> pool \/ ocell (z - u mo) (size_chunk ch) -> same m m' ch b z) ->
  (existsb (Pos.eqb camera._gCameraMovementFlags) W = false \/ flg_ok m m') ->
  (forall o, o = MARIOOBJ_OFF \/ o = 12 \/ o = USED_OFF -> same m m' Mint32 bm o) ->
  (forall o, o = 120 \/ o = 124 \/ o = 132 \/ o = 152 -> same m m' Mint32 bm o) ->
  MFt m m' /\ MF m m'.
Proof.
  intros m m' pool mo W Hf HL NB LO NW HC LD FG MO MS.
  assert (STO : st_ok m m') by (apply st_same; intros o [E | [E | [E | E]]]; [ apply MS | apply MS | apply MO | apply MS ]; auto).
  apply andb_true_iff in NW as (NW & NT). apply negb_true_iff in NT.
  destruct (mf_hole m m' pool mo W Hf HL NB LO NW HC LD FG (or_introl NT) (MO _ (or_introl eq_refl)) (us_keep m m' MO) STO (MS FFW_BODY ltac:(unfold FFW_BODY; tauto))) as (K & T).
  pose proof (conj K (T NT) : MFt m m') as KT. split; [ exact KT | ].
  exact (mf_of_t m m' KT (stopa_keep m m' (MO 12 (or_intror (or_introl eq_refl))))).
Qed.

(* a call that changes only Mario's state *)
Lemma mf_bm : forall m m', ffw ge bm m -> lvl_w ge m -> Ple (Mem.nextblock m) (Mem.nextblock m') ->
  (forall ch b z, b <> bm -> same m m' ch b z) ->
  (forall o, o = MARIOOBJ_OFF \/ o = 12 \/ o = USED_OFF -> same m m' Mint32 bm o) ->
  (forall o, o = 120 \/ o = 124 \/ o = 132 \/ o = 152 -> same m m' Mint32 bm o) -> MF m m'.
Proof.
  intros m m' Hf HL NB LD MO MS. pose proof Hf as (_ & (d & F) & _).
  exact (proj2 (mf_hole_t m m' _ _ [] Hf HL NB (ff_Lo _ _ _ _ F) eq_refl (or_introl eq_refl) (fun ch b z _ _ N _ => LD ch b z N) (or_introl eq_refl) MO MS)).
Qed.
End MF.

(* The two kinds.  MF: any call but mario_process_interactions; it starts no dialog at all, and marks no slot but a
   cannon.  MFw: a stretch that may hold the interaction call. *)
Notation MFz := (@MFzg False False).
Notation MFt := (@MFtg False False).
Notation MF := (@MFg False False).
Notation MFtw := (@MFtg True True).
Notation MFw := (@MFg True True).
Notation MFq P := (@MFg P P).
Lemma mfz_mono : forall (a b c d : Prop) ge bm m m', (a -> b) -> (c -> d) -> @MFzg a c ge bm m m' -> @MFzg b d ge bm m m'.
Proof.
  intros a b c d ge bm m m' I J [K Us]. split.
  2: { intros U x L Ix. destruct (Us U x L Ix) as [E | (T & E)]; [ left; exact E | right; exact (conj (J T) E) ]. }
  destruct K. split; try assumption.
  - intros U x L Ix. destruct (mf_dlg0 U x L Ix) as [E | (T & E)]; [ left; exact E | right; exact (conj (I T) E) ].
  - intros U pool mo k M R N. destruct (mf_ist0 U pool mo k M R N) as [E | (T & [C | C])]; [ left; exact E | right; exact (conj T (or_introl (J C))) | right; exact (conj T (or_intror C)) ].
Qed.
Lemma mft_mono : forall (a b c d : Prop) ge bm m m', (a -> b) -> (c -> d) -> @MFtg a c ge bm m m' -> @MFtg b d ge bm m m'.
Proof. intros a b c d ge bm m m' I J (K & T). exact (conj (mfz_mono a b c d ge bm m m' I J K) T). Qed.
Lemma mf_mono : forall (a b : Prop) ge bm m m', (a -> b) -> MFq a ge bm m m' -> MFq b ge bm m m'.
Proof. intros a b ge bm m m' I [K T]. split; [ exact (mfz_mono a b a b ge bm m m' I I K) | exact T ]. Qed.
Lemma mf_w : forall ge bm m m', MF ge bm m m' -> MFw ge bm m m'.
Proof. intros ge bm m m'. exact (mf_mono False True ge bm m m' (False_ind _)). Qed.
Lemma mft_w : forall (a b : Prop) ge bm m m', @MFtg a b ge bm m m' -> MFtw ge bm m m'.
Proof. intros a b ge bm m m'. exact (mft_mono a True b True ge bm m m' (fun _ => I) (fun _ => I)). Qed.

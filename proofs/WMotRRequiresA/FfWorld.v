(* ====================================================================== *)
(* FfWorld (GOAL 2): what the act_freefall walk needs from the memory at   *)
(* its call, as a fact the frame carries (`ffw`, a conjunct of FrameSplit's *)
(* `fworld`).                                                              *)
(*                                                                         *)
(* The walk (FfRun.ff_move) runs the real act_freefall over ten regions:   *)
(* Mario's state block, his object, find_floor's three statics, the        *)
(* animation list gMarioAnimsBuf, its DMA buffer, and memory.c's three DMA  *)
(* globals.  Everything else it reads is "world": the collision partition, *)
(* m->floor, m->area and gSineTable.  `ffw` says, of a memory:             *)
(*   - it is closed by a flat injection gp that maps every global symbol  *)
(*     and Mario's state block (ClosedMem.closed_by: a pointer stored in a   *)
(*     mapped block points at a mapped block; ClightClosed proves every    *)
(*     Clight call keeps this);                                             *)
(*   - Mario's object, the animation list (&gMarioAnimsBuf, as             *)
(*     init_mario_from_save_file sets it) and its buffer are where the     *)
(*     walk's regions say, and the object and the buffer are blocks of     *)
(*     their own (a gObjectPool slot; a main_pool allocation);              *)
(*   - the collision partition is well-formed lists of WMotR surfaces, off *)
(*     the regions (FloorExec.Wff), and every floor height on it is a WMotR *)
(*     floor (AirMatch.floor_data, TRUST 0.8(d));                          *)
(*   - m->floor, m->area and m->controller point at world objects off the  *)
(*     regions, and m->wall and m->ceil, when pointers, at blocks off them; *)
(*   - every collided object of Mario's is in his object's block (in the   *)
(*     game: all objects are gObjectPool slots);                           *)
(*   - m->input has neither INPUT_A_PRESSED nor INPUT_A_DOWN (no-A), nor   *)
(*     INPUT_INTERACT_OBJ_GRABBABLE (only interact_grabbable sets it,      *)
(*     interaction.c:1657, and WMotR has nothing grabbable: WMotRWorld);  *)
(*   (2026-10-22: the conjunct that in an air action floorHeight is a      *)
(*   floor refresh of y was DROPPED: every row that read it already has the *)
(*   dispatch's FfWorld.fresh as its precondition, and a pole frame that  *)
(*   drops Mario to FREEFALL at the pole base cannot re-establish it from *)
(*   the code alone.)                                                      *)
(* Offsets and sizes are the generated AST's (pinned in FfRow on the link). *)
(* ffw survives the frame's two stores into Mario's object (ffw_keep).      *)
(* ====================================================================== *)

From Coq Require Import ZArith List Lia Reals.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Ctypes Clight Globalenvs.
From SM64.Generated Require mario surface_collision memory camera audio_external sound_init level_update
  game_init libultra_osContInit mario_actions_moving object_list_processor area surface_load buffers.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRLevel Generic.ClosedMem.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorHeight FloorExec AirMatch AirStart RetOk.
From SM64.Proofs.WMotRRequiresA Require Import AnimData.
From SM64.Proofs.WMotRRequiresA Require FfComplete FfBox.
From SM64.Proofs.WMotRRequiresA Require Import SquishData TabDef.
(* pool_data, floor_slot, area_cur (2026-12-25) *)
From SM64.Proofs.WMotRRequiresA Require Import PoolData.
From SM64.Generated Require surface_load object_list_processor.
From SM64.Generated Require behavior_actions obj_behaviors math_util.
Import ListNotations.

(* the level-phase globals the frame world pins (lvl_w below): blocks of
   their own, which no proved row writes.  The first two since 2026-10-23;
   the warp cells since 2026-10-24; the controller globals since
   2026-10-23 (ctl_w; the poll, PollFlank, writes only gControllers'
   button cells and the pads, which ctl_w re-establishes). *)
Definition lvl_ids : list ident :=
  [mario._gCurrLevelNum; sound_init._sPlayingInfiniteStairs;
   level_update._sWarpDest; level_update._sCurrPlayMode; level_update._sDelayedWarpOp;
   level_update._sSourceWarpNodeId; level_update._gCurrDemoInput; level_update._gCurrCreditsEntry;
   (* the controller globals (ctl_w, 2026-10-23, PollFlank: the real
      controller poll reads them; gCurrDemoInput is above) *)
   mario._gControllers; game_init._gControllerPads; game_init._gPlayer1Controller;
   game_init._gPlayer3Controller; libultra_osContInit.___osMaxControllers;
   (* gCurrentArea (area_w, 2026-10-25: the level phase's
      update_camera(gCurrentArea->camera) reads it) *)
   level_update._gCurrentArea;
   (* gEnvironmentRegions and gShowDebugText (env_w, 2026-10-26:
      update_mario_inputs' find_water_level and debug print read them) *)
   object_list_processor._gEnvironmentRegions; mario._gShowDebugText;
   (* gCurrCourseNum (2026-11-29: interact_coin's 100-coin star is gated
      on course 1..15; its only writers are level-entry code) *)
   level_update._gCurrCourseNum].

Definition lvl_sym (G : genv) (b : block) : Prop :=
  exists id, In id lvl_ids /\ Genv.find_symbol G id = Some b.

Lemma lvl_sym_ids : forall (G : genv) b, lvl_sym G b -> exists id, In id lvl_ids /\ Genv.find_symbol G id = Some b.
Proof. intros G b H. exact H. Qed.

Lemma lvl_sym_of : forall (G : genv) id b, In id lvl_ids -> Genv.find_symbol G id = Some b -> lvl_sym G b.
Proof. intros G id b Hin H. exists id. split; [exact Hin | exact H]. Qed.

(* split a lvl_sym hypothesis into one goal per concrete global *)
Ltac lvl_cases H :=
  let id := fresh "id" in let Hin := fresh "Hin" in
  apply lvl_sym_ids in H; destruct H as (id & Hin & H);
  unfold lvl_ids in Hin; cbn [In] in Hin;
  repeat (destruct Hin as [<- | Hin]); try contradiction.

(* the MarioState fields and struct sizes the walk reads (generated AST) *)
Definition FFW_OBJ : Z := 136.      (* marioObj *)
Definition FFW_WALL : Z := 96.      (* wall *)
Definition FFW_CEIL : Z := 100.     (* ceil *)
Definition FFW_FLOOR : Z := 104.    (* floor *)
Definition FFW_AREA : Z := 144.     (* area *)
Definition FFW_ANIM : Z := 160.     (* animList *)
Definition FFW_CTL : Z := 156.      (* controller *)
Definition SZ_OBJECT : Z := 608.
Definition SZ_SURFACE : Z := 48.
Definition SZ_AREA : Z := 60.
Definition SZ_CTL : Z := 18.        (* up to Controller.buttonDown, a u16 at 16 *)
Definition FFW_COLL : Z := 120.     (* Object.collidedObjs[4] *)
Definition FFW_PCS : Z := 148.      (* statusForCamera *)
Definition FFW_BODY : Z := 152.     (* marioBodyState *)
Definition FFW_THROW : Z := 80.     (* Object.header.gfx.throwMatrix *)
Definition FFW_HH : Z := 508.       (* Object.hitboxHeight *)
Definition FFW_HD : Z := 520.       (* Object.hitboxDownOffset *)
(* the two hitbox heights mario_update_hitbox_and_cap_model stores (and
   allocate_object's default 100.0f), and allocate_object's 0.0f *)
Definition FFW_F100 : float32 := Float32.of_bits (Int.repr 1120403456).   (* 0x42C80000 *)
Definition FFW_F160 : float32 := Float32.of_bits (Int.repr 1126170624).   (* 0x43200000 *)
Definition FFW_F0 : float32 := Float32.zero.

(* the walk's fifteen regions as pointers, in FfRun.R0F's order (two since
   camera.c is linked: gLakituState, which the real
   set_camera_shake_from_hit writes, and gPlayerCameraState, the
   m->statusForCamera the ledge climbs and the cannon write through; the
   last three since audio/external.c is linked: sSoundRequests,
   sSoundRequestCount and sSoundMovingSpeed, which the real play_sound and
   set_sound_moving_speed write; the sixteenth, 2026-10-23: gBodyStates,
   m->marioBodyState's target, which mario_reset_bodystate and
   update_mario_info_for_cam write through; the seventeenth, 2026-10-24:
   sFloorAlignMatrix, Mario's gfx.throwMatrix target, which
   sink_mario_in_quicksand writes through) *)
Definition ff_rl (bm bo : block) (oo : ptrofs) (bfi bmiss bcalls ab bt : block) (ot : ptrofs) (biom bmq brm blk bpc bsr bsrc bsms bbs bfa : block)
  : list (option val) :=
  map Some [Vptr bm Ptrofs.zero; Vptr bo oo; Vptr bfi Ptrofs.zero; Vptr bmiss Ptrofs.zero;
            Vptr bcalls Ptrofs.zero; Vptr ab Ptrofs.zero;
            Vptr bt ot; Vint (Int.repr BUFSZ);   (* the animation buffer, by range: RegRange *)
            Vptr biom Ptrofs.zero; Vptr bmq Ptrofs.zero; Vptr brm Ptrofs.zero;
            Vptr blk Ptrofs.zero; Vptr bpc Ptrofs.zero;
            Vptr bsr Ptrofs.zero; Vptr bsrc Ptrofs.zero; Vptr bsms Ptrofs.zero;
            Vptr bbs Ptrofs.zero; Vptr bfa Ptrofs.zero].

(* a list of pointers only: each names a region of its own block *)
Definition allptr (vs : list (option val)) : Prop :=
  forall v, In v vs -> exists b o, v = Some (Vptr b o).

Lemma allptr_hd : forall vs, allptr vs -> hd_ptr vs.
Proof.
  intros [| v vs] H; [exact I |]. destruct (H v (or_introl eq_refl)) as (b & o & ->). exact I.
Qed.

Lemma allptr_wreg : forall vs b, allptr vs -> rblk vs b -> wreg vs b.
Proof.
  induction vs as [| v vs IH]; intros b H (o & Hin); [destruct Hin |].
  assert (H' : allptr vs) by (intros w Hw; exact (H w (or_intror Hw))).
  destruct (H v (or_introl eq_refl)) as (b1 & o1 & ->). destruct Hin as [E | Hin].
  - injection E as -> ->. exists o. cbn [rregs]. left. pose proof (allptr_hd vs H') as Hd.
    destruct vs as [| [[| | | | |] |] ?]; try reflexivity. destruct Hd.
  - destruct (IH b H' (ex_intro _ o Hin)) as (o' & Ho). exists o'. cbn [rregs]. right. exact Ho.
Qed.

Lemma allptr_nblk : forall vs b z n, allptr vs -> roff vs b z n -> ~ rblk vs b.
Proof. intros vs b z n H R Hr. exact (wreg_off _ _ _ _ R (allptr_wreg vs b H Hr)). Qed.

(* over such a list the by-range list fact is the block form *)
Lemma wf_off_ptr : forall m vs hd, allptr vs -> wf_off m vs hd -> wf_list m (rblk vs) hd.
Proof.
  intros m vs hd H W. induction W as [| bn on nx Hv Ho Hl W IH]; [constructor |].
  apply wf_cons with nx; [exact Hv | exact (allptr_nblk _ _ _ _ H (Ho SN_NEXT (or_introl eq_refl))) | exact Hl | exact IH].
Qed.

(* a world object: a valid block, its n bytes off the regions (RegRange.roff:
   off every region's block, and off the animation buffer's bytes) *)
Definition wblk (m : mem) (rl : list (option val)) (v : val) (n : Z) : Prop :=
  exists b o, v = Vptr b o /\ Plt b (Mem.nextblock m) /\ 0 <= n
    /\ Ptrofs.unsigned o + n <= Ptrofs.modulus /\ roff rl b (Ptrofs.unsigned o) n.

(* ... each of its cells is off the regions *)
Lemma wblk_cell : forall m rl b o n d k, wblk m rl (Vptr b o) n -> 0 <= d -> 0 < k -> d + k <= n ->
  roff rl b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d))) k.
Proof.
  intros m rl b o n d k (b' & o' & E & _ & _ & Ro & H) D N S. injection E as <- <-.
  pose proof (Ptrofs.unsigned_range o) as Uo.
  assert (EM : Ptrofs.modulus = 4294967296) by reflexivity.
  assert (MU : Ptrofs.max_unsigned = 4294967295) by reflexivity.
  assert (E : Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d)) = Ptrofs.unsigned o + d).
  { unfold Ptrofs.add. rewrite (Ptrofs.unsigned_repr d) by lia. apply Ptrofs.unsigned_repr. lia. }
  rewrite E. apply (roff_sub _ _ _ _ _ _ H); lia.
Qed.

(* m->floor: a world surface, or NULL (design B'', 2026-10-26).  NULL
   only after update_mario_inputs found no floor twice (Mario out of
   bounds: mario.c update_mario_geometry_inputs, which then calls
   level_trigger_warp(m, WARP_OP_DEATH)); execute_mario_action then
   returns before the dispatch (its `if (gMarioState->floor == NULL)
   return 0;`), so no handler runs with a NULL floor (FrameSplit) *)
Definition wfl (m : mem) (rl : list (option val)) (v : val) : Prop :=
  wblk m rl v SZ_SURFACE \/ v = Vint Int.zero.

(* ---- the frame world's witnesses, as one record (2026-10-24) ----------- *)
(* HOW TO ADD AN ffw FACT (see also .claude/skills/proof-discipline):
     1. a new witness (a block, a value): a field of `ffw_wit` below, plus
        its fw_ projection in `ffw_simpl`'s list, its name in `ffw_unpack`'s
        destruct of d, and `(fw_X d)` in `ffw_rebuild`'s `mk_ffw_wit`; a
        new region also goes in `ff_rl` / `ff_rl_of` / `ffw_reg_ids` (and
        its symbol fact in the region lemmas' rewrite lists);
     2. a new fact: a field of `ffw_facts`, plus its hypothesis name in
        `ffw_unpack` (the fresh, the pose proof and the ffw_simpl_in); a
        memory-free fact needs nothing else (`ffw_rebuild`'s closer takes it
        from F by `assumption`);
     3. if the fact READS memory: the cell goes in `ffw_bm_cells` (a cell of
        Mario's state block) or a new disjunct of `ffw_read` (a cell
        elsewhere: then also `ffw_read_split`); every keep proof then gets
        one more goal "this cell is unchanged", closed by its own closer;
     4. StartSat.ffw11 establishes the new fact at the start.
   Consumers never destruct ffw positionally: `ffw_unpack EX` names every
   witness and fact (gp, bfi, ..., HC, S1, ..., LTM) and keeps the record
   hypothesis FWF; they rebuild ffw with `ffw_rebuild` / `ffw_rebuild_off` /
   `ffw_keep_off`, whose premises are about the read set, not the list of
   conjuncts. *)
Record ffw_wit : Type := mk_ffw_wit {
  fw_gp : meminj;
  fw_bfi : block; fw_bmiss : block; fw_bcalls : block; fw_bsin : block; fw_ab : block;
  fw_biom : block; fw_bmq : block; fw_brm : block; fw_blk : block; fw_bpc : block;
  fw_bsr : block; fw_bsrc : block; fw_bsms : block; fw_bbs : block; fw_bfa : block;
  fw_bo : block; fw_oo : ptrofs; fw_bt : block; fw_ot : ptrofs;
  fw_fl : val; fw_ar : val; fw_inp : int; fw_ctl : val }.

(* the walk's region list, of a witness record *)
Definition ff_rl_of (bm : block) (d : ffw_wit) : list (option val) :=
  ff_rl bm (fw_bo d) (fw_oo d) (fw_bfi d) (fw_bmiss d) (fw_bcalls d) (fw_ab d) (fw_bt d) (fw_ot d)
    (fw_biom d) (fw_bmq d) (fw_brm d) (fw_blk d) (fw_bpc d) (fw_bsr d) (fw_bsrc d) (fw_bsms d) (fw_bbs d)
    (fw_bfa d).

(* the globals among the regions (all but Mario's state, his object and
   the animation buffer) *)
Definition ffw_reg_ids : list ident :=
  [surface_collision._gFindFloorIncludeSurfaceIntangible; surface_collision._gNumFindFloorMisses;
   surface_collision._gNumCalls; mario._gMarioAnimsBuf; memory._gDmaIoMesg; memory._gDmaMesgQueue;
   memory._gMainReceivedMesg; camera._gLakituState; camera._gPlayerCameraState;
   audio_external._sSoundRequests; audio_external._sSoundRequestCount; audio_external._sSoundMovingSpeed;
   mario._gBodyStates; mario_actions_moving._sFloorAlignMatrix].

(* the cells of Mario's state block ffw reads (besides the surface cells
   floor / wall / ceil, ffw_surf_cells) *)
Definition ffw_bm_cells : list (Z * memory_chunk) :=
  [(FFW_OBJ, Mint32); (FFW_ANIM, Mint32); (FFW_AREA, Mint32); (2, Mint16unsigned);
   (FFW_CTL, Mint32); (FFW_PCS, Mint32); (FFW_BODY, Mint32)].
Definition ffw_surf_cells : list (Z * memory_chunk) :=
  [(FFW_FLOOR, Mint32); (FFW_WALL, Mint32); (FFW_CEIL, Mint32)].

(* reduce the record's projections (and ff_rl_of) in a hypothesis / the goal
   (the one list of projections: a new witness adds its fw_ here) *)
Ltac ffw_simpl_in H :=
  cbn [ff_rl_of fw_gp fw_bfi fw_bmiss fw_bcalls fw_bsin fw_ab fw_biom fw_bmq fw_brm fw_blk fw_bpc fw_bsr fw_bsrc fw_bsms fw_bbs fw_bfa fw_bo fw_oo fw_bt fw_ot fw_fl fw_ar fw_inp fw_ctl] in H.
Ltac ffw_simpl :=
  cbn [ff_rl_of fw_gp fw_bfi fw_bmiss fw_bcalls fw_bsin fw_ab fw_biom fw_bmq fw_brm fw_blk fw_bpc fw_bsr fw_bsrc fw_bsms fw_bbs fw_bfa fw_bo fw_oo fw_bt fw_ot fw_fl fw_ar fw_inp fw_ctl].

Section FFW.
Variable G : genv.
Variable bm : block.

Record ffw_facts (m : mem) (d : ffw_wit) : Prop := mk_ffw_facts {
  (* closedness *)
  ff_HC : closed_by (fw_gp d) m;
  ff_HS : forall id b, Genv.find_symbol G id = Some b -> fw_gp d b <> None;
  ff_HM : fw_gp d bm <> None;
  ff_S1 : Genv.find_symbol G surface_collision._gFindFloorIncludeSurfaceIntangible = Some (fw_bfi d);
  ff_S2 : Genv.find_symbol G surface_collision._gNumFindFloorMisses = Some (fw_bmiss d);
  ff_S3 : Genv.find_symbol G surface_collision._gNumCalls = Some (fw_bcalls d);
  ff_S4 : Genv.find_symbol G mario._gSineTable = Some (fw_bsin d);
  ff_S5 : Genv.find_symbol G mario._gMarioAnimsBuf = Some (fw_ab d);
  ff_S6 : Genv.find_symbol G memory._gDmaIoMesg = Some (fw_biom d);
  ff_S7 : Genv.find_symbol G memory._gDmaMesgQueue = Some (fw_bmq d);
  ff_S8 : Genv.find_symbol G memory._gMainReceivedMesg = Some (fw_brm d);
  ff_SL : Genv.find_symbol G camera._gLakituState = Some (fw_blk d);
  ff_SP : Genv.find_symbol G camera._gPlayerCameraState = Some (fw_bpc d);
  ff_SR : Genv.find_symbol G audio_external._sSoundRequests = Some (fw_bsr d);
  ff_SRC : Genv.find_symbol G audio_external._sSoundRequestCount = Some (fw_bsrc d);
  ff_SMS : Genv.find_symbol G audio_external._sSoundMovingSpeed = Some (fw_bsms d);
  ff_SBS : Genv.find_symbol G mario._gBodyStates = Some (fw_bbs d);
  ff_SFA : Genv.find_symbol G mario_actions_moving._sFloorAlignMatrix = Some (fw_bfa d);
  (* Mario's object; the animation list and its DMA buffer *)
  ff_Lo : Mem.load Mint32 m bm FFW_OBJ = Some (Vptr (fw_bo d) (fw_oo d));
  ff_Soo : Ptrofs.unsigned (fw_oo d) + SZ_OBJECT <= Ptrofs.modulus;
  ff_La : Mem.load Mint32 m bm FFW_ANIM = Some (Vptr (fw_ab d) Ptrofs.zero);
  ff_Lb : Mem.load Mint32 m (fw_ab d) 8 = Some (Vptr (fw_bt d) (fw_ot d));
  ff_Sot : Ptrofs.unsigned (fw_ot d) + BUFSZ < Ptrofs.modulus;
  (* the object and the buffer are blocks of their own *)
  ff_D1 : fw_bo d <> bm;
  ff_D2 : fw_bt d <> bm;
  ff_D3 : fw_bt d <> fw_bo d;
  (* (gAudioRandom too: play_mario_jump_sound reads it, a world cell) *)
  ff_D4 : forall b, In b [fw_bfi d; fw_bmiss d; fw_bcalls d; fw_bsin d; fw_ab d; fw_biom d; fw_bmq d;
                          fw_brm d; fw_blk d; fw_bpc d; fw_bsr d; fw_bsrc d; fw_bsms d; fw_bbs d;
                          fw_bfa d]
                \/ Genv.find_symbol G mario._gAudioRandom = Some b
                (* gCurrLevelNum: add_tree_leaf_particles reads it (the pole walks);
                   sPlayingInfiniteStairs: play_infinite_stairs_music reads it (lvl_w);
                   the warp and controller globals (lvl_w's warp_w / ctl_w) *)
                \/ lvl_sym G b -> b <> fw_bo d /\ b <> fw_bt d;
  (* the collision partition *)
  ff_W : Wff G m (fw_gp d) SZ_SURFACE (ff_rl_of bm d);
  (* m->floor, m->area *)
  ff_Lf : Mem.load Mint32 m bm FFW_FLOOR = Some (fw_fl d);
  ff_Wf : wfl m (ff_rl_of bm d) (fw_fl d);
  (* m->wall, m->ceil: NO fact (2026-11-08).  FOUND: ff_Wc0 (off the
     regions) was false of a real entry -- there they are the castle's
     stale pointers into the main pool, one block in TRUST 3.6's model,
     which also holds the animation buffer (a region).  REPAIRED by
     dropping it: no proof read them except to keep them *)
  ff_Lar : Mem.load Mint32 m bm FFW_AREA = Some (fw_ar d);
  ff_War : wblk m (ff_rl_of bm d) (fw_ar d) SZ_AREA;
  (* m->input: INPUT_A_PRESSED | INPUT_A_DOWN | INPUT_INTERACT_OBJ_GRABBABLE clear *)
  ff_Li : Mem.load Mint16unsigned m bm 2 = Some (Vint (fw_inp d));
  ff_Ai : Int.and (fw_inp d) (Int.repr 2178) = Int.zero;
  (* m->controller *)
  ff_Lc : Mem.load Mint32 m bm FFW_CTL = Some (fw_ctl d);
  ff_Wc : wblk m (ff_rl_of bm d) (fw_ctl d) SZ_CTL;
  (* the collided objects *)
  ff_Co : forall i cb co, 0 <= i < 4 ->
            Mem.load Mint32 m (fw_bo d) (Ptrofs.unsigned (fw_oo d) + FFW_COLL + 4 * i) = Some (Vptr cb co) ->
            cb = fw_bo d;
  (* m->statusForCamera = &gPlayerCameraState[0] (init_mario_from_save_file,
     mario.c; nothing else writes the cell) *)
  ff_LPC : Mem.load Mint32 m bm FFW_PCS = Some (Vptr (fw_bpc d) Ptrofs.zero);
  (* m->marioBodyState = &gBodyStates[0] (init_mario_from_save_file,
     mario.c; nothing else writes the cell).  2026-10-23: FOUND (phantom
     forall) -- without it (and gBodyStates as a region) the per-call rows
     of mario_reset_bodystate / update_mario_info_for_cam ranged over
     memories whose marioBodyState pointed into Mario's own state or a
     surface, which the real stores through it then break *)
  ff_LBS : Mem.load Mint32 m bm FFW_BODY = Some (Vptr (fw_bbs d) Ptrofs.zero);
  (* Mario's object's gfx.throwMatrix is NULL or points into
     sFloorAlignMatrix (2026-10-24).  In the game spawn_object /
     geo_obj_init set it to NULL, align_with_floor (crawling, the
     slides) to &sFloorAlignMatrix[m->unk00], and the renderer
     (geo_process_object) back to NULL; no other code writes Mario's.
     FOUND (phantom forall): without it the row of
     sink_mario_in_quicksand ranged over memories whose throwMatrix
     pointed into Mario's state or a surface, which its store
     ( *throwMatrix )[3][1] -= quicksandDepth then writes *)
  ff_LTM : Mem.load Mint32 m (fw_bo d) (Ptrofs.unsigned (fw_oo d) + FFW_THROW) = Some (Vint Int.zero)
           \/ exists o, Mem.load Mint32 m (fw_bo d) (Ptrofs.unsigned (fw_oo d) + FFW_THROW)
                        = Some (Vptr (fw_bfa d) o);
  (* WHERE THE WORLD LIVES (2026-10-25, design B): which blocks the world's
     pointers name, so a call that changes only some globals (a hole of
     named global blocks, ProRows) keeps the world.  Each is what the game
     does, not a choice of the start witness:
     - m->floor, when a pointer, is a surface-pool block
       (alloc_surface_pools takes the pool from main_pool_alloc), past
       every global (m->wall / m->ceil: no fact since 2026-11-08) *)
  ff_Spl : forall sb so,
             Mem.load Mint32 m bm FFW_FLOOR = Some (Vptr sb so) -> Ple (Genv.genv_next G) sb;
  (* - Mario's object is a gObjectPool slot (spawn_object allocates from
       the pool; gMarioObject := &gObjectPool[0] at level entry) *)
  ff_Spool : Genv.find_symbol G object_list_processor._gObjectPool = Some (fw_bo d);
  (* - m->area is gCurrentArea: in the game &gAreaData[i] (area.c); the GOAL 2
       start witness uses a fresh block (TRUST 3.x stand-in), so either *)
  ff_Sar : forall b o, fw_ar d = Vptr b o ->
             Ple (Genv.genv_next G) b \/ Genv.find_symbol G area._gAreaData = Some b;
  (* - the animation DMA buffer is a main_pool_alloc block *)
  ff_Dbt : Ple (Genv.genv_next G) (fw_bt d);
  (* - m->controller is &gControllers[0] (init_mario_from_save_file) *)
  ff_Sctl : forall b o, fw_ctl d = Vptr b o -> Genv.find_symbol G mario._gControllers = Some b;
  (* - a collided object is ANOTHER object: a pool slot apart from Mario's
       (check_collision_in_list starts after the player object; the
       collision code never records an object as colliding with itself).
       2026-10-25: FOUND (phantom forall) -- ff_Co and FrameSplit.mobj_apart
       both allowed Mario's own object as a collided object, whose hitbox
       cells the frame's own update_hitbox_and_cap_model then writes *)
  ff_Cd : forall i cb co, 0 <= i < 4 ->
            Mem.load Mint32 m (fw_bo d) (Ptrofs.unsigned (fw_oo d) + FFW_COLL + 4 * i) = Some (Vptr cb co) ->
            Ptrofs.unsigned co + SZ_OBJECT <= Ptrofs.unsigned (fw_oo d)
            \/ Ptrofs.unsigned (fw_oo d) + SZ_OBJECT <= Ptrofs.unsigned co;
  (* MARIO'S HITBOX (2026-10-26, toward CoinLink.MARIO_COIN2's Hmario_height
     / Hmario_down): his object's hitboxHeight is 100.0f or 160.0f (the
     values mario_update_hitbox_and_cap_model stores every frame;
     allocate_object's default is 100.0f) and its hitboxDownOffset is 0.0f
     (allocate_object's; nothing on Mario's path writes it) *)
  ff_HH : exists h, Mem.load Mfloat32 m (fw_bo d) (Ptrofs.unsigned (fw_oo d) + FFW_HH) = Some (Vsingle h)
            /\ (h = FFW_F100 \/ h = FFW_F160);
  ff_HD : Mem.load Mfloat32 m (fw_bo d) (Ptrofs.unsigned (fw_oo d) + FFW_HD) = Some (Vsingle FFW_F0);
  (* POOL_W's cells (2026-12-25, PoolData): Mario's state is gMarioStates[0];
     m->floor, when a pointer, is a slot of the surface pool; m->area is
     gCurrentArea.  FOUND (phantom forall): without them set_camera_mode(
     m->area->camera), called by the standing cancel check and by
     act_first_person, could write the floor Mario stands on *)
  ff_Sbm : Genv.find_symbol G level_update._gMarioStates = Some bm;
  ff_Slot : floor_slot G bm m;
  ff_Acur : area_cur G bm m }.

(* the facts about the listed surfaces (pool_data, PoolData: every listed
   node and surface is a slot of its pool): floor_data (AirMatch: every floor
   height a hit reports is in the level data) and sq_data (SquishData,
   2026-12-25: every floor / ceiling hit lies in WMotR's own surfaces, and
   one off the object slabs has SURFACE_FLAG_DYNAMIC clear).
   REPAIRED (phantom forall): without sq_data update_mario_inputs' row
   ranged over memories with a made-up dynamic surface 0..150 under a
   ceiling, where the real code sets INPUT_SQUISHED. *)
Definition world_data (m : mem) : Prop := floor_data G m /\ sq_data G m /\ pool_data G m.

Definition ffw (m : mem) : Prop :=
  Ple (Genv.genv_next G) (Mem.nextblock m)
  /\ (exists d, ffw_facts m d)
  /\ world_data m.

Lemma ffw_floor : forall m, ffw m -> floor_data G m.
Proof. intros m H. exact (proj1 (proj2 (proj2 H))). Qed.
Lemma ffw_sq : forall m, ffw m -> sq_data G m.
Proof. intros m H. exact (proj1 (proj2 (proj2 (proj2 H)))). Qed.
(* THE POOL CLAUSE (PoolData), read off the frame world *)
Lemma ffw_pool : forall m, ffw m -> pool_w G bm m.
Proof.
  intros m (_ & (d & F) & (_ & _ & P)).
  exact (conj P (conj (ff_Slot _ _ F) (ff_Acur _ _ F))).
Qed.

(* the pointer globals pool_w reads *)
Definition wptr_ids : list ident :=
  [surface_load._sSurfacePool; surface_load._sSurfaceNodePool; level_update._gCurrentArea].
Definition wptr_kept (m m' : mem) : Prop :=
  forall id b, In id wptr_ids -> Genv.find_symbol G id = Some b -> Mem.load Mint32 m' b 0 = Mem.load Mint32 m b 0.
(* m->floor after is no pointer or a slot of the pool (before) *)
Definition slot_next (m m' : mem) : Prop :=
  forall bs P so sb s, Genv.find_symbol G surface_load._sSurfacePool = Some bs ->
    Mem.load Mint32 m bs 0 = Some (Vptr P so) ->
    Mem.load Mint32 m' bm FFW_FLOOR = Some (Vptr sb s) -> sb = P /\ slot_of so SURFS 48 s.

Lemma pool_wptr : forall id, In id pool_ids -> In id wptr_ids.
Proof. intros id [<- | [<- | []]]; unfold wptr_ids; cbn [In]; auto. Qed.

Lemma floor_slot_next : forall m m', wptr_kept m m' -> slot_next m m' -> floor_slot G bm m'.
Proof.
  intros m m' K S bs P so sb s Hs Lp Lf.
  rewrite (K _ bs (or_introl eq_refl) Hs) in Lp. exact (S bs P so sb s Hs Lp Lf).
Qed.
Lemma area_cur_next : forall m m', wptr_kept m m' ->
  Mem.load Mint32 m' bm FFW_AREA = Mem.load Mint32 m bm FFW_AREA -> area_cur G bm m -> area_cur G bm m'.
Proof.
  intros m m' K A. apply area_cur_keep; [| exact A].
  intros b Hs. exact (K _ b (or_intror (or_intror (or_introl eq_refl))) Hs).
Qed.
Lemma slot_next_kept : forall m m', floor_slot G bm m ->
  Mem.load Mint32 m' bm FFW_FLOOR = Mem.load Mint32 m bm FFW_FLOOR -> slot_next m m'.
Proof. intros m m' S E bs P so sb s Hs Lp Lf. rewrite E in Lf. exact (S bs P so sb s Hs Lp Lf). Qed.
(* a surface FloorExec.known_surf names is a slot *)
Lemma known_slot : forall m bs P so sb s, Genv.find_symbol G level_update._gMarioStates = Some bm ->
  pool_data G m -> floor_slot G bm m ->
  Genv.find_symbol G surface_load._sSurfacePool = Some bs -> Mem.load Mint32 m bs 0 = Some (Vptr P so) ->
  known_surf G m sb s -> sb = P /\ slot_of so SURFS 48 s.
Proof.
  intros m bs P so sb s Hbm (P0 & no & so0 & _ & (b1 & S1 & L1) & _ & _ & _ & W) SL Hs Lp
    [(hd & Hh & OL) | (bm' & Hbm' & Lf)].
  - rewrite Hs in S1. injection S1 as <-. rewrite L1 in Lp. injection Lp as <- <-.
    destruct (pool_surf_in _ _ _ _ _ _ (W hd Hh) OL) as (os & E & S). injection E as -> ->. exact (conj eq_refl S).
  - rewrite Hbm in Hbm'. injection Hbm' as <-. exact (SL bs P so sb s Hs Lp Lf).
Qed.
(* ... find_floor's result: a listed surface *)
Lemma slot_next_listed : forall m m', pool_data G m ->
  (forall sb s, Mem.load Mint32 m' bm FFW_FLOOR = Some (Vptr sb s) ->
     (exists hd, part_head G m hd /\ on_list m hd (Vptr sb s))) -> slot_next m m'.
Proof.
  intros m m' (P0 & no & so0 & _ & (b1 & S1 & L1) & _ & _ & _ & W) HF bs P so sb s Hs Lp Lf.
  destruct (HF sb s Lf) as (hd & Hh & OL).
  rewrite Hs in S1. injection S1 as <-. rewrite L1 in Lp. injection Lp as <- <-.
  destruct (pool_surf_in _ _ _ _ _ _ (W hd Hh) OL) as (os & E & S). injection E as -> ->. exact (conj eq_refl S).
Qed.

(* ---- the regions, of a witness record ---- *)

Lemma ffw_rl_bm : forall d, rblk (ff_rl_of bm d) bm.
Proof. intros d. exists Ptrofs.zero. cbn. auto. Qed.

Lemma ffw_rl_bo : forall d, rblk (ff_rl_of bm d) (fw_bo d).
Proof. intros d. exists (fw_oo d). cbn. auto. Qed.

Lemma ffw_rl_bt : forall d, rblk (ff_rl_of bm d) (fw_bt d).
Proof. intros d. exists (fw_ot d). cbn. auto 10. Qed.

(* ... keyed on the facts (so the record need not be named) *)
Lemma ffw_rlF_bm : forall m d, ffw_facts m d -> rblk (ff_rl_of bm d) bm.
Proof. intros m d _. apply ffw_rl_bm. Qed.

Lemma ffw_rlF_bo : forall m d, ffw_facts m d -> rblk (ff_rl_of bm d) (fw_bo d).
Proof. intros m d _. apply ffw_rl_bo. Qed.

Lemma ffw_rlF_bt : forall m d, ffw_facts m d -> rblk (ff_rl_of bm d) (fw_bt d).
Proof. intros m d _. apply ffw_rl_bt. Qed.

(* every region is Mario's state, his object, the buffer, or a global of
   ffw_reg_ids *)
Lemma ffw_rl_cases : forall m d x, ffw_facts m d -> rblk (ff_rl_of bm d) x ->
  x = bm \/ x = fw_bo d \/ x = fw_bt d
  \/ exists id, In id ffw_reg_ids /\ Genv.find_symbol G id = Some x.
Proof.
  intros m d x F (o & Hin).
  pose proof (ff_S1 _ _ F). pose proof (ff_S2 _ _ F). pose proof (ff_S3 _ _ F). pose proof (ff_S5 _ _ F).
  pose proof (ff_S6 _ _ F). pose proof (ff_S7 _ _ F). pose proof (ff_S8 _ _ F). pose proof (ff_SL _ _ F).
  pose proof (ff_SP _ _ F). pose proof (ff_SR _ _ F). pose proof (ff_SRC _ _ F). pose proof (ff_SMS _ _ F).
  pose proof (ff_SBS _ _ F). pose proof (ff_SFA _ _ F).
  unfold ff_rl_of, ff_rl in Hin. cbn [map In] in Hin.
  repeat (destruct Hin as [E | Hin];
          [ first [ discriminate E | injection E as E _; subst x ];
            first [ discriminate E | left; reflexivity | right; left; reflexivity | right; right; left; reflexivity
                  | right; right; right; eexists; split; [| eassumption]; unfold ffw_reg_ids; cbn [In]; auto 20 ]
          | ]).
  destruct Hin.
Qed.

(* the region list, region by region (RegRange.rregs) *)
Lemma ffw_rregs : forall d, rregs (ff_rl_of bm d) =
  [(bm, Ptrofs.zero, None); (fw_bo d, fw_oo d, None); (fw_bfi d, Ptrofs.zero, None);
   (fw_bmiss d, Ptrofs.zero, None); (fw_bcalls d, Ptrofs.zero, None); (fw_ab d, Ptrofs.zero, None);
   (fw_bt d, fw_ot d, Some BUFSZ); (fw_biom d, Ptrofs.zero, None); (fw_bmq d, Ptrofs.zero, None);
   (fw_brm d, Ptrofs.zero, None); (fw_blk d, Ptrofs.zero, None); (fw_bpc d, Ptrofs.zero, None);
   (fw_bsr d, Ptrofs.zero, None); (fw_bsrc d, Ptrofs.zero, None); (fw_bsms d, Ptrofs.zero, None);
   (fw_bbs d, Ptrofs.zero, None); (fw_bfa d, Ptrofs.zero, None)].
Proof. intros d. reflexivity. Qed.

(* every region but the buffer is a block of its own *)
Lemma ffw_wreg : forall d b, rblk (ff_rl_of bm d) b -> b <> fw_bt d -> wreg (ff_rl_of bm d) b.
Proof.
  intros d b (o & Hin) N. destruct (regs_of _ _ _ Hin) as (s & Hs).
  exists o. pose proof Hs as Hs'. rewrite ffw_rregs in Hs'. cbn [In] in Hs'.
  repeat (destruct Hs' as [E | Hs'];
          [first [injection E as _ _ E; rewrite E; exact Hs | injection E as E _ _; congruence] |]).
  destruct Hs'.
Qed.

(* bytes off the regions: neither Mario's state nor his object ... *)
Lemma ffw_roff_bm : forall d b z n, roff (ff_rl_of bm d) b z n -> b <> bm.
Proof. intros d b z n H. apply (roff_whole _ _ _ _ _ Ptrofs.zero H). rewrite ffw_rregs. cbn [In]. auto. Qed.

Lemma ffw_roff_bo : forall d b z n, roff (ff_rl_of bm d) b z n -> b <> fw_bo d.
Proof. intros d b z n H. apply (roff_whole _ _ _ _ _ (fw_oo d) H). rewrite ffw_rregs. cbn [In]. auto. Qed.

(* ... keyed on the facts *)
Lemma ffw_roffF_bm : forall m d b z n, ffw_facts m d -> roff (ff_rl_of bm d) b z n -> b <> bm.
Proof. intros m d b z n _. apply ffw_roff_bm. Qed.

Lemma ffw_roffF_bo : forall m d b z n, ffw_facts m d -> roff (ff_rl_of bm d) b z n -> b <> fw_bo d.
Proof. intros m d b z n _. apply ffw_roff_bo. Qed.

Lemma ffw_wreg_bm : forall d, wreg (ff_rl_of bm d) bm.
Proof. intros d. exists Ptrofs.zero. rewrite ffw_rregs. cbn [In]. auto. Qed.

Lemma ffw_wreg_bo : forall d, wreg (ff_rl_of bm d) (fw_bo d).
Proof. intros d. exists (fw_oo d). rewrite ffw_rregs. cbn [In]. auto. Qed.

Lemma ffw_wregF_bm : forall m d, ffw_facts m d -> wreg (ff_rl_of bm d) bm.
Proof. intros m d _. apply ffw_wreg_bm. Qed.

Lemma ffw_wregF_bo : forall m d, ffw_facts m d -> wreg (ff_rl_of bm d) (fw_bo d).
Proof. intros m d _. apply ffw_wreg_bo. Qed.

(* ... and off the animation buffer's bytes *)
Lemma ffw_roff_bt : forall d b z n, roff (ff_rl_of bm d) b z n ->
  b <> fw_bt d \/ Ptrofs.unsigned (fw_ot d) + BUFSZ <= z \/ z + n <= Ptrofs.unsigned (fw_ot d).
Proof.
  intros d b z n H. destruct (H (fw_bt d) (fw_ot d) (Some BUFSZ)) as [N | N];
    [rewrite ffw_rregs; cbn [In]; auto 10 | left; congruence | right; exact N].
Qed.

(* bytes off the regions, from where they are: another block than every
   region but the buffer, and off the buffer's bytes *)
Lemma ffw_roff_of : forall m d x z n, ffw_facts m d -> x <> bm -> x <> fw_bo d ->
  (x <> fw_bt d \/ Ptrofs.unsigned (fw_ot d) + BUFSZ <= z \/ z + n <= Ptrofs.unsigned (fw_ot d)) ->
  (forall id, In id ffw_reg_ids -> Genv.find_symbol G id <> Some x) ->
  roff (ff_rl_of bm d) x z n.
Proof.
  intros m d x z n F N1 N2 N3 N4 b' o s Hin.
  pose proof (regs_in _ _ _ _ Hin) as Hv.
  rewrite ffw_rregs in Hin. cbn [In] in Hin.
  assert (GL : b' = x -> (exists id, In id ffw_reg_ids /\ Genv.find_symbol G id = Some b') -> False)
    by (intros -> (id & Hi & Hs); exact (N4 id Hi Hs)).
  destruct (Pos.eq_dec b' x) as [E | N]; [right | left; exact N].
  pose proof (ff_S1 _ _ F). pose proof (ff_S2 _ _ F). pose proof (ff_S3 _ _ F). pose proof (ff_S5 _ _ F).
  pose proof (ff_S6 _ _ F). pose proof (ff_S7 _ _ F). pose proof (ff_S8 _ _ F). pose proof (ff_SL _ _ F).
  pose proof (ff_SP _ _ F). pose proof (ff_SR _ _ F). pose proof (ff_SRC _ _ F). pose proof (ff_SMS _ _ F).
  pose proof (ff_SBS _ _ F). pose proof (ff_SFA _ _ F).
  repeat (destruct Hin as [Q | Hin];
          [ injection Q as Q1 Q2 Q3; subst s;
            first [ exfalso; apply N1; congruence
                  | exfalso; apply N2; congruence
                  | subst b' o; destruct N3 as [N3 | N3]; [exfalso; congruence | exact N3]
                  | exfalso; apply (GL E); eexists; split; [| rewrite <- Q1; eassumption];
                    unfold ffw_reg_ids; cbn [In]; auto 20 ]
          | ]).
  destruct Hin.
Qed.

(* a global of ffw_reg_ids is a region *)
Lemma ffw_rl_sym : forall m d id b, ffw_facts m d -> In id ffw_reg_ids ->
  Genv.find_symbol G id = Some b -> rblk (ff_rl_of bm d) b.
Proof.
  intros m d id b F Hin Hs. exists Ptrofs.zero.
  pose proof (ff_S1 _ _ F) as S1. pose proof (ff_S2 _ _ F) as S2. pose proof (ff_S3 _ _ F) as S3.
  pose proof (ff_S5 _ _ F) as S5. pose proof (ff_S6 _ _ F) as S6. pose proof (ff_S7 _ _ F) as S7.
  pose proof (ff_S8 _ _ F) as S8. pose proof (ff_SL _ _ F) as SL. pose proof (ff_SP _ _ F) as SP.
  pose proof (ff_SR _ _ F) as SR. pose proof (ff_SRC _ _ F) as SRC. pose proof (ff_SMS _ _ F) as SMS.
  pose proof (ff_SBS _ _ F) as SBS. pose proof (ff_SFA _ _ F) as SFA.
  unfold ffw_reg_ids in Hin. cbn [In] in Hin.
  repeat (destruct Hin as [<- | Hin];
          [ first [ rewrite S1 in Hs | rewrite S2 in Hs | rewrite S3 in Hs | rewrite S5 in Hs
                  | rewrite S6 in Hs | rewrite S7 in Hs | rewrite S8 in Hs | rewrite SL in Hs
                  | rewrite SP in Hs | rewrite SR in Hs | rewrite SRC in Hs | rewrite SMS in Hs
                  | rewrite SBS in Hs | rewrite SFA in Hs ];
            injection Hs as <-; unfold ff_rl_of, ff_rl; cbn [map In]; auto 20
          | ]).
  destruct Hin.
Qed.

(* ... and is not Mario's object or the buffer (ffw's D4) *)
Lemma ffw_reg_apart : forall m d id b, ffw_facts m d -> In id ffw_reg_ids ->
  Genv.find_symbol G id = Some b -> b <> fw_bo d /\ b <> fw_bt d.
Proof.
  intros m d id b F Hin Hs. apply (ff_D4 _ _ F). left.
  pose proof (ff_S1 _ _ F) as S1. pose proof (ff_S2 _ _ F) as S2. pose proof (ff_S3 _ _ F) as S3.
  pose proof (ff_S5 _ _ F) as S5. pose proof (ff_S6 _ _ F) as S6. pose proof (ff_S7 _ _ F) as S7.
  pose proof (ff_S8 _ _ F) as S8. pose proof (ff_SL _ _ F) as SL. pose proof (ff_SP _ _ F) as SP.
  pose proof (ff_SR _ _ F) as SR. pose proof (ff_SRC _ _ F) as SRC. pose proof (ff_SMS _ _ F) as SMS.
  pose proof (ff_SBS _ _ F) as SBS. pose proof (ff_SFA _ _ F) as SFA.
  unfold ffw_reg_ids in Hin. cbn [In] in Hin.
  repeat (destruct Hin as [<- | Hin];
          [ first [ rewrite S1 in Hs | rewrite S2 in Hs | rewrite S3 in Hs | rewrite S5 in Hs
                  | rewrite S6 in Hs | rewrite S7 in Hs | rewrite S8 in Hs | rewrite SL in Hs
                  | rewrite SP in Hs | rewrite SR in Hs | rewrite SRC in Hs | rewrite SMS in Hs
                  | rewrite SBS in Hs | rewrite SFA in Hs ];
            injection Hs as <-; cbn [In]; auto 20
          | ]).
  destruct Hin.
Qed.

(* a block that is none of the regions *)
Lemma ffw_rl_not : forall m d x, ffw_facts m d -> x <> bm -> x <> fw_bo d -> x <> fw_bt d ->
  (forall id, In id ffw_reg_ids -> Genv.find_symbol G id <> Some x) -> ~ rblk (ff_rl_of bm d) x.
Proof.
  intros m d x F N1 N2 N3 N4 R.
  destruct (ffw_rl_cases m d x F R) as [E | [E | [E | (id & Hin & Hs)]]];
    [exact (N1 E) | exact (N2 E) | exact (N3 E) | exact (N4 id Hin Hs)].
Qed.

(* ... a global outside ffw_reg_ids *)
Lemma ffw_rl_not_sym : forall m d id x, ffw_facts m d -> Genv.find_symbol G id = Some x ->
  existsb (Pos.eqb id) ffw_reg_ids = false -> x <> bm -> x <> fw_bo d -> x <> fw_bt d ->
  ~ rblk (ff_rl_of bm d) x.
Proof.
  intros m d id x F Hs Hn N1 N2 N3. apply (ffw_rl_not m d x F N1 N2 N3).
  intros id' Hin Hs'.
  assert (E : id' = id) by (eapply Genv.genv_vars_inj; [exact Hs' | exact Hs]). subst id'.
  assert (T : existsb (Pos.eqb id) ffw_reg_ids = true)
    by (apply existsb_exists; exists id; split; [exact Hin | apply Pos.eqb_refl]).
  rewrite T in Hn. discriminate Hn.
Qed.

(* ---- rebuilding ffw at a later memory ---------------------------------- *)
(* the cells ffw reads inside the regions (besides the surface cells):
   Mario's state (ffw_bm_cells), the animation list's dmaTable cell, and
   his object's collided-object cells and its throwMatrix cell *)
Definition ffw_read (d : ffw_wit) (ch : memory_chunk) (b : block) (z : Z) : Prop :=
  (b = bm /\ In (z, ch) ffw_bm_cells)
  \/ (b = fw_ab d /\ z = 8 /\ ch = Mint32)
  \/ (b = fw_bo d /\ ch = Mint32
      /\ exists i, 0 <= i < 4 /\ z = Ptrofs.unsigned (fw_oo d) + FFW_COLL + 4 * i)
  \/ (b = fw_bo d /\ z = Ptrofs.unsigned (fw_oo d) + FFW_THROW /\ ch = Mint32)
  \/ (b = fw_bo d /\ z = Ptrofs.unsigned (fw_oo d) + FFW_HH /\ ch = Mfloat32)
  \/ (b = fw_bo d /\ z = Ptrofs.unsigned (fw_oo d) + FFW_HD /\ ch = Mfloat32).

(* ... and with the surface cells *)
Definition ffw_read_s (d : ffw_wit) (ch : memory_chunk) (b : block) (z : Z) : Prop :=
  ffw_read d ch b z \/ (b = bm /\ In (z, ch) ffw_surf_cells).

Definition ffw_kept (d : ffw_wit) (m m' : mem) : Prop :=
  forall ch b z, ffw_read d ch b z -> Mem.load ch m' b z = Mem.load ch m b z.

Definition ffw_kept_s (d : ffw_wit) (m m' : mem) : Prop :=
  forall ch b z, ffw_read_s d ch b z -> Mem.load ch m' b z = Mem.load ch m b z.

(* the surface cell after: the floor a world surface (of the old memory),
   past every global (the wall and the ceiling: nothing, 2026-11-08) *)
Definition ffw_surf_ok (d : ffw_wit) (m m' : mem) : Prop :=
  (exists fl', Mem.load Mint32 m' bm FFW_FLOOR = Some fl' /\ wfl m (ff_rl_of bm d) fl')
  /\ (forall sb so,
        Mem.load Mint32 m' bm FFW_FLOOR = Some (Vptr sb so) -> Ple (Genv.genv_next G) sb)
  /\ slot_next m m'.

Lemma wblk_mono : forall m m' rl v n, Ple (Mem.nextblock m) (Mem.nextblock m') ->
  wblk m rl v n -> wblk m' rl v n.
Proof.
  intros m m' rl v n H (b & o & -> & P & R). exists b, o.
  split; [reflexivity |]. split; [exact (Plt_Ple_trans _ _ _ P H) | exact R].
Qed.

Lemma wfl_mono : forall m m' rl v, Ple (Mem.nextblock m) (Mem.nextblock m') ->
  wfl m rl v -> wfl m' rl v.
Proof.
  intros m m' rl v H [W | Z]; [left; exact (wblk_mono _ _ _ _ _ H W) | right; exact Z].
Qed.

Lemma ffw_surf_ok_kept : forall m m' d, ffw_facts m d ->
  (forall z ch, In (z, ch) ffw_surf_cells -> Mem.load ch m' bm z = Mem.load ch m bm z) ->
  ffw_surf_ok d m m'.
Proof.
  intros m m' d F K. split; [| split].
  - exists (fw_fl d). split; [| exact (ff_Wf _ _ F)].
    rewrite K by (unfold ffw_surf_cells; cbn [In]; auto). exact (ff_Lf _ _ F).
  - intros sb so Hl. rewrite K in Hl.
    + exact ((ff_Spl _ _ F) sb so Hl).
    + unfold ffw_surf_cells. cbn [In]. auto.
  - apply (slot_next_kept m m' (ff_Slot _ _ F)). apply K. unfold ffw_surf_cells. cbn [In]. auto.
Qed.

(* THE REBUILD: ffw holds at m' when m' keeps the read set, the world facts
   (Wff, floor_data) hold there, memory only grew, and the closing
   injection grew *)
(* Mario's hitboxHeight cell, and the ffw_hh fact about it *)
Definition ffw_hh_cell (d : ffw_wit) (ch : memory_chunk) (b : block) (z : Z) : Prop :=
  b = fw_bo d /\ z = Ptrofs.unsigned (fw_oo d) + FFW_HH /\ ch = Mfloat32.

Definition ffw_hh (m : mem) (bo : block) (oo : ptrofs) : Prop :=
  exists h, Mem.load Mfloat32 m bo (Ptrofs.unsigned oo + FFW_HH) = Some (Vsingle h)
    /\ (h = FFW_F100 \/ h = FFW_F160).

(* THE REBUILD, for a call that may write Mario's hitboxHeight
   (mario_update_hitbox_and_cap_model): the read set kept except that
   cell, which holds 100.0f or 160.0f after *)
Theorem ffw_rebuild_hh : forall m m' d gp',
  ffw_facts m d ->
  Ple (Genv.genv_next G) (Mem.nextblock m') ->
  Ple (Mem.nextblock m) (Mem.nextblock m') ->
  (forall b, fw_gp d b <> None -> gp' b <> None) -> closed_by gp' m' -> wptr_kept m m' ->
  Wff G m' gp' SZ_SURFACE (ff_rl_of bm d) -> world_data m' ->
  (forall ch b z, ffw_read d ch b z -> ~ ffw_hh_cell d ch b z -> Mem.load ch m' b z = Mem.load ch m b z) ->
  ffw_hh m' (fw_bo d) (fw_oo d) -> ffw_surf_ok d m m' ->
  ffw m'.
Proof.
  intros m m' d gp' F Hgn Hnb Hinc HC' WK W' FD' K HH' ((fl' & Lf' & Wf') & SP' & SN').
  assert (KM : forall z ch, In (z, ch) ffw_bm_cells -> Mem.load ch m' bm z = Mem.load ch m bm z).
  { intros z ch H; apply K; [left; split; [reflexivity | exact H] |].
    intros (E & _). exact (ff_D1 _ _ F (eq_sym E)). }
  split; [exact Hgn |]. split; [| exact FD'].
  exists (mk_ffw_wit gp' (fw_bfi d) (fw_bmiss d) (fw_bcalls d) (fw_bsin d) (fw_ab d) (fw_biom d)
            (fw_bmq d) (fw_brm d) (fw_blk d) (fw_bpc d) (fw_bsr d) (fw_bsrc d) (fw_bsms d) (fw_bbs d)
            (fw_bfa d) (fw_bo d) (fw_oo d) (fw_bt d) (fw_ot d) fl' (fw_ar d) (fw_inp d) (fw_ctl d)).
  (* every field: unchanged (memory-free), a kept cell, or the new value;
     the closer below does not depend on the field order *)
  pose proof F as F0. destruct F0.
  unfold ffw_hh in HH'.
  pose proof (floor_slot_next m m' WK SN') as SL'.
  pose proof (area_cur_next m m' WK (KM FFW_AREA Mint32 ltac:(unfold ffw_bm_cells; cbn [In]; auto 10)) (ff_Acur _ _ F)) as AC'.
  eapply mk_ffw_facts; ffw_simpl;
    first [ assumption | exact HC' | exact W' | exact Lf' | exact SP' | exact SL' | exact AC'
          | exact (wfl_mono _ _ _ _ Hnb Wf')
          | apply (wblk_mono _ _ _ _ _ Hnb); assumption
          | apply Hinc; assumption
          | let id := fresh "id" in let b := fresh "b" in let Hs := fresh "Hs" in
            intros id b Hs; exact (Hinc b (ff_HS _ _ F id b Hs))
          | rewrite KM by (unfold ffw_bm_cells; cbn [In]; auto 10); assumption
          | rewrite K by (first [ solve [right; left; auto]
                                | solve [let E := fresh "E" in intros (_ & _ & E); discriminate E] ]);
            assumption
          | rewrite K by (first [ solve [right; right; right; left; auto]
                                | solve [let E := fresh "E" in intros (_ & _ & E); discriminate E] ]);
            assumption
          | rewrite K by (first [ solve [right; right; right; right; right; auto]
                                | solve [let E := fresh "E" in intros (_ & E & _);
                                         unfold FFW_HD, FFW_HH in E; lia] ]);
            assumption
          | let i := fresh "i" in let cb := fresh "cb" in let co := fresh "co" in
            let Hi := fresh "Hi" in let Hl := fresh "Hl" in
            intros i cb co Hi Hl; rewrite K in Hl;
            [ match goal with H : forall i' cb' co', 0 <= i' < 4 -> _ -> _ |- _ =>
                exact (H i cb co Hi Hl) end
            | right; right; left; split; [reflexivity |]; split; [reflexivity |]; exists i; auto
            | let E := fresh "E" in intros (_ & _ & E); discriminate E ] ].
Qed.

(* THE REBUILD, for a call that may write Mario's collided-object cells
   and hitboxHeight (detect_object_collisions, 2026-11-06): each read cell
   kept but those, a collided object after is still a pool object a whole
   Object away from Mario's (KC), and the hitboxHeight fact holds after *)
Theorem ffw_rebuild_ch : forall m m' d gp',
  ffw_facts m d ->
  Ple (Genv.genv_next G) (Mem.nextblock m') ->
  Ple (Mem.nextblock m) (Mem.nextblock m') ->
  (forall b, fw_gp d b <> None -> gp' b <> None) -> closed_by gp' m' -> wptr_kept m m' ->
  Wff G m' gp' SZ_SURFACE (ff_rl_of bm d) -> world_data m' ->
  (forall z ch, In (z, ch) ffw_bm_cells -> Mem.load ch m' bm z = Mem.load ch m bm z) ->
  Mem.load Mint32 m' (fw_ab d) 8 = Mem.load Mint32 m (fw_ab d) 8 ->
  Mem.load Mint32 m' (fw_bo d) (Ptrofs.unsigned (fw_oo d) + FFW_THROW)
    = Mem.load Mint32 m (fw_bo d) (Ptrofs.unsigned (fw_oo d) + FFW_THROW) ->
  Mem.load Mfloat32 m' (fw_bo d) (Ptrofs.unsigned (fw_oo d) + FFW_HD)
    = Mem.load Mfloat32 m (fw_bo d) (Ptrofs.unsigned (fw_oo d) + FFW_HD) ->
  (forall i cb co, 0 <= i < 4 ->
     Mem.load Mint32 m' (fw_bo d) (Ptrofs.unsigned (fw_oo d) + FFW_COLL + 4 * i) = Some (Vptr cb co) ->
     cb = fw_bo d
     /\ (Ptrofs.unsigned co + SZ_OBJECT <= Ptrofs.unsigned (fw_oo d)
         \/ Ptrofs.unsigned (fw_oo d) + SZ_OBJECT <= Ptrofs.unsigned co)) ->
  ffw_hh m' (fw_bo d) (fw_oo d) -> ffw_surf_ok d m m' ->
  ffw m'.
Proof.
  intros m m' d gp' F Hgn Hnb Hinc HC' WK W' FD' KM Kab Kth Khd KC HH' ((fl' & Lf' & Wf') & SP' & SN').
  split; [exact Hgn |]. split; [| exact FD'].
  exists (mk_ffw_wit gp' (fw_bfi d) (fw_bmiss d) (fw_bcalls d) (fw_bsin d) (fw_ab d) (fw_biom d)
            (fw_bmq d) (fw_brm d) (fw_blk d) (fw_bpc d) (fw_bsr d) (fw_bsrc d) (fw_bsms d) (fw_bbs d)
            (fw_bfa d) (fw_bo d) (fw_oo d) (fw_bt d) (fw_ot d) fl' (fw_ar d) (fw_inp d) (fw_ctl d)).
  pose proof F as F0. destruct F0.
  unfold ffw_hh in HH'.
  pose proof (floor_slot_next m m' WK SN') as SL'.
  pose proof (area_cur_next m m' WK (KM FFW_AREA Mint32 ltac:(unfold ffw_bm_cells; cbn [In]; auto 10)) (ff_Acur _ _ F)) as AC'.
  eapply mk_ffw_facts; ffw_simpl;
    first [ assumption | exact HC' | exact W' | exact Lf' | exact SP' | exact SL' | exact AC'
          | exact (wfl_mono _ _ _ _ Hnb Wf')
          | apply (wblk_mono _ _ _ _ _ Hnb); assumption
          | apply Hinc; assumption
          | let id := fresh "id" in let b := fresh "b" in let Hs := fresh "Hs" in
            intros id b Hs; exact (Hinc b (ff_HS _ _ F id b Hs))
          | rewrite KM by (unfold ffw_bm_cells; cbn [In]; auto 10); assumption
          | rewrite Kab; assumption
          | rewrite Kth; assumption
          | rewrite Khd; assumption
          | let i := fresh "i" in let cb := fresh "cb" in let co := fresh "co" in
            let Hi := fresh "Hi" in let Hl := fresh "Hl" in
            intros i cb co Hi Hl;
            first [ exact (proj1 (KC i cb co Hi Hl)) | exact (proj2 (KC i cb co Hi Hl)) ] ].
Qed.

Theorem ffw_rebuild : forall m m' d gp',
  ffw_facts m d ->
  Ple (Genv.genv_next G) (Mem.nextblock m') ->
  Ple (Mem.nextblock m) (Mem.nextblock m') ->
  (forall b, fw_gp d b <> None -> gp' b <> None) -> closed_by gp' m' -> wptr_kept m m' ->
  Wff G m' gp' SZ_SURFACE (ff_rl_of bm d) -> world_data m' ->
  ffw_kept d m m' -> ffw_surf_ok d m m' ->
  ffw m'.
Proof.
  intros m m' d gp' F Hgn Hnb Hinc HC' WK W' FD' K S.
  apply (ffw_rebuild_hh m m' d gp' F Hgn Hnb Hinc HC' WK W' FD'); [| | exact S].
  - intros ch b z H _. exact (K ch b z H).
  - destruct (ff_HH _ _ F) as (h & Lh & Eh). exists h. split; [| exact Eh].
    rewrite K; [exact Lh |]. right; right; right; right; left; auto.
Qed.

(* the pointer globals pool_w reads are off every region *)
Lemma wptr_regs : forallb (fun id => forallb (fun x => negb (Pos.eqb id x))
  (level_update._gMarioStates :: object_list_processor._gObjectPool :: ffw_reg_ids)) wptr_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma wptr_off : forall m d id b, ffw_facts m d -> In id wptr_ids -> Genv.find_symbol G id = Some b ->
  ~ rblk (ff_rl_of bm d) b.
Proof.
  intros m d id b F Hin Hs R.
  pose proof (proj1 (forallb_forall _ _) wptr_regs id Hin) as X. cbv beta in X.
  assert (N : forall x, In x (level_update._gMarioStates :: object_list_processor._gObjectPool :: ffw_reg_ids) ->
            Genv.find_symbol G x <> Some b).
  { intros x Ix Sx. pose proof (proj1 (forallb_forall _ _) X x Ix) as Y.
    rewrite (Genv.genv_vars_inj _ _ _ Sx Hs), Pos.eqb_refl in Y. discriminate Y. }
  destruct (ffw_rl_cases m d b F R) as [-> | [-> | [-> | (x & Ix & Sx)]]].
  - exact (N _ (or_introl eq_refl) (ff_Sbm _ _ F)).
  - exact (N _ (or_intror (or_introl eq_refl)) (ff_Spool _ _ F)).
  - pose proof (ff_Dbt _ _ F) as D. pose proof (Genv.genv_symb_range _ _ Hs) as L. unfold Plt, Ple in *. lia.
  - exact (N x (or_intror (or_intror Ix)) Sx).
Qed.
Lemma wptr_keep_rl : forall m m' d, ffw_facts m d -> Ple (Genv.genv_next G) (Mem.nextblock m) ->
  keepR (ff_rl_of bm d) m m' -> wptr_kept m m'.
Proof.
  intros m m' d F Hgn K id b Hin Hs.
  apply K; [exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hs) Hgn) |].
  exact (roff_nblk _ _ _ _ (wptr_off m d id b F Hin Hs)).
Qed.

(* ---- transfer: a memory that differs from m only inside Mario's object ---- *)

(* a store into a mapped block keeps closedness when the value is closed, or
   is stored as a 16-bit integer (a pointer's bytes then are Undef) *)
Lemma store_closed : forall gp m m' ch b z v,
  Mem.store ch m b z v = Some m' -> closed_by gp m -> gp b = Some (b, 0) ->
  (ch = Mint16signed \/ forall b' o', v <> Vptr b' o') ->
  closed_by gp m'.
Proof.
  intros gp m m' ch b z v Hst HC Hb Hv.
  destruct v;
    try (refine (store_mapped_closed _ _ _ _ _ _ _ HC Hb _ Hst); constructor).
  destruct Hv as [-> | Hv]; [| exfalso; eapply Hv; reflexivity].
  rewrite (Mem.store_similar_chunks Mint16signed Mint16signed _ Vundef) in Hst
    by reflexivity.
  exact (store_mapped_closed _ _ _ _ _ _ _ HC Hb (Val.val_inject_undef _ _) Hst).
Qed.

(* ---- transfer: a memory that agrees with m off the regions rl (what a walk
   of a call over rl leaves: SymExec2.MMg, FfKeep.fk_frame) ---- *)

(* the block forms: loads kept off a set of blocks (the footprints of
   GeoCalls, GeoVals, MpiWall and ClearKeep) *)
Lemma ol_transfer_v : forall mb (W : block -> Prop) hd, wf_list mb W hd ->
    forall M s, (forall b z, ~ W b -> Mem.valid_block mb b -> Mem.load Mint32 M b z = Mem.load Mint32 mb b z) ->
    on_list M hd s -> on_list mb hd s.
Proof.
  intros mb W hd Hw. induction Hw as [| bn on nx Hv Hav Hl Hw IH]; intros M s F OL; inv OL.
  - apply ol_here. cbn [Mem.loadv] in *. rewrite <- (F _ _ Hav Hv). assumption.
  - cbn [Mem.loadv] in *.
    match goal with Hn : Mem.load _ M _ _ = Some ?nx' |- _ =>
      rewrite (F _ _ Hav Hv) in Hn; rewrite Hl in Hn; injection Hn as <- end.
    eapply ol_next; [exact Hl | eapply IH; eauto].
Qed.

Lemma wf_fwd2 : forall m m' rl, Ple (Mem.nextblock m) (Mem.nextblock m') ->
  (forall ch b z, Plt b (Mem.nextblock m) -> ~ rblk rl b -> Mem.load ch m' b z = Mem.load ch m b z) ->
  forall (A : block -> Prop) hd, (forall b, ~ A b -> ~ rblk rl b) -> wf_list m A hd -> wf_list m' A hd.
Proof.
  intros m m' rl NB L A hd HA W. induction W as [| bn on nx Hv Hav Hl W IH]; [constructor |].
  apply wf_cons with nx; [exact (Plt_Ple_trans _ _ _ Hv NB) | exact Hav | | exact IH].
  cbn [Mem.loadv] in *. rewrite (L _ _ _ Hv (HA _ Hav)). exact Hl.
Qed.

Section KEEP2.
Variables (m m' : mem) (rl : list (option val)).
Hypothesis Hnb : Ple (Mem.nextblock m) (Mem.nextblock m').
Hypothesis Hperm : forall b ofs k p, Plt b (Mem.nextblock m) -> Mem.perm m b ofs k p -> Mem.perm m' b ofs k p.
Hypothesis Hld : keepR rl m m'.

Lemma plt_fwd : forall b, Plt b (Mem.nextblock m) -> Plt b (Mem.nextblock m').
Proof. intros b H. exact (Plt_Ple_trans _ _ _ H Hnb). Qed.

Lemma part_back2 : forall hd, (forall id bp, In id part_ids -> Genv.find_symbol G id = Some bp ->
    Plt bp (Mem.nextblock m) /\ ~ rblk rl bp) ->
  part_head G m' hd -> part_head G m hd.
Proof.
  intros hd Hp (id & bp & o & Hin & Hs & Hl). exists id, bp, o. split; [exact Hin |]. split; [exact Hs |].
  cbn [Mem.loadv] in *. destruct (Hp _ _ Hin Hs) as (P & R).
  rewrite (Hld _ _ _ P (roff_nblk _ _ _ _ R)) in Hl. exact Hl.
Qed.

Lemma floor_back2 : forall hd, (forall id bp, In id part_ids -> Genv.find_symbol G id = Some bp ->
    Plt bp (Mem.nextblock m) /\ ~ rblk rl bp) ->
  floor_head G m' hd -> floor_head G m hd.
Proof.
  intros hd Hp (id & bp & z & x & Hin & Hs & Hz & Hx & Hl). exists id, bp, z, x.
  split; [exact Hin |]. split; [exact Hs |]. split; [exact Hz |]. split; [exact Hx |].
  cbn [Mem.loadv] in *. destruct (Hp _ _ Hin Hs) as (P & R).
  rewrite (Hld _ _ _ P (roff_nblk _ _ _ _ R)) in Hl. exact Hl.
Qed.

Lemma Wff_keep2 : forall gp gp', (forall b, gp b <> None -> gp' b <> None) ->
  Wff G m gp SZ_SURFACE rl -> Wff G m' gp' SZ_SURFACE rl.
Proof using Hnb Hperm Hld.
  intros gp gp' Hg W. pose proof (Wff_surf _ _ _ _ _ W) as WS.
  destruct W as (W1 & W2 & W3 & W4 & W5 & W6 & W7).
  assert (Hp : forall id bp, In id part_ids -> Genv.find_symbol G id = Some bp ->
            Plt bp (Mem.nextblock m) /\ ~ rblk rl bp)
    by (intros id bp Hi Hs; destruct (W2 id bp Hi Hs) as (A & B & _); exact (conj A B)).
  assert (OL : forall hd s, part_head G m' hd -> on_list m' hd s -> part_head G m hd /\ on_list m hd s).
  { intros hd s Hh Ho'. pose proof (part_back2 hd Hp Hh) as Hh0. split; [exact Hh0 |].
    exact (wf_off_back rl m m' hd s Hld (W3 hd Hh0) Ho'). }
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - intros id sz Hi. destruct (W1 id sz Hi) as (b & Hs & Hr). exists b. split; [exact Hs |].
    intros ofs Hofs. apply Hperm; [exact (Mem.perm_valid_block _ _ _ _ _ (Hr ofs Hofs)) | exact (Hr ofs Hofs)].
  - intros id bp Hi Hs. destruct (W2 id bp Hi Hs) as (A & B & C).
    split; [exact (plt_fwd _ A) | split; assumption].
  - intros hd Hh. exact (wf_off_keep rl m m' hd Hld Hnb (W3 hd (part_back2 hd Hp Hh))).
  - intros hd s Hh Ho'. destruct (OL hd s Hh Ho') as (Hh0 & Ho0).
    destruct (W4 hd s Hh0 Ho0) as (b & o & -> & Hpl & Hsz & Hr & Hgb).
    exists b, o. split; [reflexivity |]. split; [exact (plt_fwd _ Hpl) |].
    split; [exact Hsz |]. split; [exact Hr | exact (Hg _ Hgb)].
  - intros hd b o Hh Ho'. destruct (OL hd _ Hh Ho') as (Hh0 & Ho0).
    destruct (W5 hd b o Hh0 Ho0) as (t & Hl & Hin). exists t. split; [| exact Hin].
    destruct (WS hd _ Hh0 Ho0) as (b' & o' & E & Hpl & _ & Hr). injection E as <- <-.
    rewrite (Hld _ _ _ Hpl); [exact Hl |].
    apply (roff_sub _ _ _ _ _ _ Hr); unfold SURFB; cbn; lia.
  - intros hd Hh. pose proof (part_back2 hd Hp Hh) as Hh0. split.
    + exact (wf_off_list rl m m' _ _ hd Hld Hnb (fun b _ H => H) (W3 hd Hh0) (proj1 (W6 hd Hh0))).
    + intros b o Ho'. destruct (OL hd _ Hh Ho') as (_ & Ho0). exact (proj2 (W6 hd Hh0) b o Ho0).
  - destruct W7 as (Wsz & Wdp). split; [exact Wsz |].
    (* the death plane: its nodes and surfaces are off the regions *)
    exact (dp_lists_keepR G m m' rl Hld (fun bp Hs => Hp _ bp (or_introl eq_refl) Hs) W3 WS Wdp).
Qed.

Lemma floor_data_keep2 : forall gp, Wff G m gp SZ_SURFACE rl -> wptr_kept m m' ->
  world_data m -> world_data m'.
Proof using Hnb Hperm Hld.
  intros gp W WK (FD & SQ & PD). split; [| split; [exact (sq_data_keep2 G m m' rl gp Hld W SQ)
    | exact (pool_data_keep2 G m m' rl gp SZ_SURFACE Hld W (fun id b Hi Hs => WK id b (pool_wptr id Hi) Hs) PD)]].
  intros h (hd & s & xv & zv & Hh & Hol & Hhit).
  pose proof (Wff_surf _ _ _ _ _ W) as WS. destruct W as (W1 & W2 & W3 & _).
  assert (Hp : forall id bp, In id part_ids -> Genv.find_symbol G id = Some bp ->
            Plt bp (Mem.nextblock m) /\ ~ rblk rl bp)
    by (intros id bp Hi Hs; destruct (W2 id bp Hi Hs) as (A & B & _); exact (conj A B)).
  pose proof (floor_back2 hd Hp Hh) as Hh0.
  pose proof (wf_off_back rl m m' hd s Hld (W3 hd (floor_head_part _ _ _ Hh0)) Hol) as Hol0.
  destruct (WS hd s (floor_head_part _ _ _ Hh0) Hol0) as (b & o & -> & Hpl & Ro & Hr).
  apply FD. exists hd, (Vptr b o), xv, zv. split; [exact Hh0 |]. split; [exact Hol0 |].
  exact (hit16_same m' m b o xv zv h (same_surf_keep rl m m' b o Hld Hpl Ro Hr) Hhit).
Qed.

Lemma wblk_keep2 : forall rl' v n, wblk m rl' v n -> wblk m' rl' v n.
Proof using Hnb Hperm Hld. intros rl' v n (b & o & -> & P & H). exists b, o. split; [reflexivity |]. split; [exact (plt_fwd _ P) | exact H]. Qed.
End KEEP2.

Section KEEP.
Variables (m m' : mem) (bo0 : block) (oo0 : ptrofs).
Hypothesis Hnb : Mem.nextblock m' = Mem.nextblock m.
Hypothesis Hperm : forall b ofs k p, Mem.perm m b ofs k p -> Mem.perm m' b ofs k p.
Hypothesis Hld : forall ch b z, b <> bo0 -> Mem.load ch m' b z = Mem.load ch m b z.
(* the collided-object cells of Mario's object *)
(* ... and its throwMatrix cell *)
Hypothesis Hldt : Mem.load Mint32 m' bo0 (Ptrofs.unsigned oo0 + FFW_THROW)
  = Mem.load Mint32 m bo0 (Ptrofs.unsigned oo0 + FFW_THROW).
Hypothesis Hldc : forall i, 0 <= i < 4 ->
  Mem.load Mint32 m' bo0 (Ptrofs.unsigned oo0 + FFW_COLL + 4 * i)
  = Mem.load Mint32 m bo0 (Ptrofs.unsigned oo0 + FFW_COLL + 4 * i).
(* ... and its hitbox cells *)
Hypothesis Hldh : forall z, z = FFW_HH \/ z = FFW_HD ->
  Mem.load Mfloat32 m' bo0 (Ptrofs.unsigned oo0 + z) = Mem.load Mfloat32 m bo0 (Ptrofs.unsigned oo0 + z).

(* bo0 is a region of its own block: the change is confined to the regions *)
Lemma keep_R : forall rl o0, In (bo0, o0, None) (rregs rl) -> keepR rl m m'.
Proof using Hld.
  intros rl o0 Ho ch b z _ NR. apply Hld. exact (roff_whole _ _ _ _ _ _ NR Ho).
Qed.

Lemma Wff_keep : forall gp rl o0, In (bo0, o0, None) (rregs rl) ->
  Wff G m gp SZ_SURFACE rl -> Wff G m' gp SZ_SURFACE rl.
Proof using Hnb Hperm Hld.
  intros gp rl o0 Ho W.
  exact (Wff_keep2 m m' rl ltac:(rewrite Hnb; apply Ple_refl) (fun b ofs k p _ => Hperm b ofs k p)
           (keep_R rl o0 Ho) gp gp (fun b H => H) W).
Qed.

Lemma floor_data_keep : forall gp rl o0, In (bo0, o0, None) (rregs rl) -> Wff G m gp SZ_SURFACE rl ->
  wptr_kept m m' -> world_data m -> world_data m'.
Proof using Hnb Hperm Hld.
  intros gp rl o0 Ho W WK FD.
  exact (floor_data_keep2 m m' rl ltac:(rewrite Hnb; apply Ple_refl) (fun b ofs k p _ => Hperm b ofs k p)
           (keep_R rl o0 Ho) gp W WK FD).
Qed.

Lemma wblk_keep : forall rl v n, wblk m rl v n -> wblk m' rl v n.
Proof. intros rl v n (b & o & -> & H). exists b, o. rewrite Hnb. auto. Qed.

(* bo0 is Mario's object: then ffw survives *)
Theorem ffw_keep :
  Mem.load Mint32 m bm FFW_OBJ = Some (Vptr bo0 oo0) -> bo0 <> bm ->
  (forall ab, Genv.find_symbol G mario._gMarioAnimsBuf = Some ab -> ab <> bo0) ->
  (forall gp, closed_by gp m -> gp bo0 = Some (bo0, 0) -> closed_by gp m') ->
  ffw m -> ffw m'.
Proof.
  intros Hmo Hne Hab HC' (Hgn & (d & F) & FD).
  pose proof (ff_Lo _ _ F) as Lo. rewrite Hmo in Lo. injection Lo as Ebo Eoo.
  assert (Ho : In (bo0, fw_oo d, None) (rregs (ff_rl_of bm d))) by (rewrite Ebo, ffw_rregs; cbn [In]; auto).
  assert (Gbo : fw_gp d bo0 = Some (bo0, 0)).
  { pose proof (closed_load _ _ _ _ _ _ (ff_HC _ _ F) (ff_HM _ _ F) Hmo) as P. cbn in P.
    destruct (fw_gp d bo0) as [[b' dl]|] eqn:G0; [| congruence].
    destruct (closed_flat _ _ _ _ _ (ff_HC _ _ F) G0) as (-> & ->). reflexivity. }
  pose proof (Hab _ (ff_S5 _ _ F)) as Hab0.
  pose proof (wptr_keep_rl m m' d F Hgn (keep_R _ _ Ho)) as WK.
  apply (ffw_rebuild m m' d (fw_gp d) F).
  - rewrite Hnb. exact Hgn.
  - rewrite Hnb. apply Ple_refl.
  - exact (fun b H => H).
  - exact (HC' _ (ff_HC _ _ F) Gbo).
  - exact WK.
  - exact (Wff_keep _ _ _ Ho (ff_W _ _ F)).
  - exact (floor_data_keep _ _ _ Ho (ff_W _ _ F) WK FD).
  - intros ch b z [(-> & _) | [(-> & -> & ->) | [(-> & -> & i & Hi & ->) | [(-> & -> & ->) | [(-> & -> & ->) | (-> & -> & ->)]]]]].
    + apply Hld. congruence.
    + apply Hld. exact Hab0.
    + rewrite <- Ebo, <- Eoo. exact (Hldc i Hi).
    + rewrite <- Ebo, <- Eoo. exact Hldt.
    + rewrite <- Ebo, <- Eoo. exact (Hldh _ (or_introl eq_refl)).
    + rewrite <- Ebo, <- Eoo. exact (Hldh _ (or_intror eq_refl)).
  - apply (ffw_surf_ok_kept m m' d F). intros z ch _. apply Hld. congruence.
Qed.
End KEEP.

(* THE REBUILD over a frame: m' agrees with m off the regions (what a walk
   over ff_rl leaves), keeps the read set and only grew *)
Theorem ffw_rebuild_off : forall m m' d gp',
  Ple (Genv.genv_next G) (Mem.nextblock m) -> ffw_facts m d -> world_data m ->
  Ple (Mem.nextblock m) (Mem.nextblock m') ->
  (forall b ofs k p, Plt b (Mem.nextblock m) -> Mem.perm m b ofs k p -> Mem.perm m' b ofs k p) ->
  keepR (ff_rl_of bm d) m m' ->
  (forall b, fw_gp d b <> None -> gp' b <> None) -> closed_by gp' m' ->
  ffw_kept d m m' -> ffw_surf_ok d m m' ->
  ffw m'.
Proof.
  intros m m' d gp' Hgn F FD Hnb Hperm Hld Hinc HC' K S.
  pose proof (wptr_keep_rl m m' d F Hgn Hld) as WK.
  apply (ffw_rebuild m m' d gp' F (Ple_trans _ _ _ Hgn Hnb) Hnb Hinc HC' WK); [| | exact K | exact S].
  - exact (Wff_keep2 m m' _ Hnb Hperm Hld _ _ Hinc (ff_W _ _ F)).
  - exact (floor_data_keep2 m m' _ Hnb Hperm Hld _ (ff_W _ _ F) WK FD).
Qed.

(* ... and the surface cells kept too *)
Theorem ffw_keep_off : forall m m' d gp',
  Ple (Genv.genv_next G) (Mem.nextblock m) -> ffw_facts m d -> world_data m ->
  Ple (Mem.nextblock m) (Mem.nextblock m') ->
  (forall b ofs k p, Plt b (Mem.nextblock m) -> Mem.perm m b ofs k p -> Mem.perm m' b ofs k p) ->
  keepR (ff_rl_of bm d) m m' ->
  (forall b, fw_gp d b <> None -> gp' b <> None) -> closed_by gp' m' ->
  ffw_kept_s d m m' ->
  ffw m'.
Proof.
  intros m m' d gp' Hgn F FD Hnb Hperm Hld Hinc HC' K.
  apply (ffw_rebuild_off m m' d gp' Hgn F FD Hnb Hperm Hld Hinc HC').
  - intros ch b z H. apply K. left. exact H.
  - apply (ffw_surf_ok_kept m m' d F). intros z ch H. apply K. right. split; [reflexivity | exact H].
Qed.
End FFW.

(* ---- consumer tactics -------------------------------------------------- *)
(* ffw_unpack EX, for EX : exists d, ffw_facts G bm m d: names every witness
   and fact (fresh names, so a name taken in the context gets a suffix) and
   keeps the record hypothesis FWF : ffw_facts G bm m {| ... |}, which the
   rebuild lemmas take.  Adding a field touches only this tactic. *)
Ltac ffw_unpack EX :=
  let d := fresh "d" in let FWF := fresh "FWF" in
  destruct EX as [d FWF];
  let gp := fresh "gp" in let bfi := fresh "bfi" in let bmiss := fresh "bmiss" in let bcalls := fresh "bcalls" in let bsin := fresh "bsin" in let ab := fresh "ab" in
  let biom := fresh "biom" in let bmq := fresh "bmq" in let brm := fresh "brm" in let blk := fresh "blk" in let bpc := fresh "bpc" in let bsr := fresh "bsr" in
  let bsrc := fresh "bsrc" in let bsms := fresh "bsms" in let bbs := fresh "bbs" in let bfa := fresh "bfa" in let bo := fresh "bo" in let oo := fresh "oo" in
  let bt := fresh "bt" in let ot := fresh "ot" in let fl := fresh "fl" in let ar := fresh "ar" in let inp := fresh "inp" in let ctl := fresh "ctl" in
  destruct d as [gp bfi bmiss bcalls bsin ab biom bmq brm blk bpc bsr bsrc bsms bbs bfa bo oo bt ot fl ar inp ctl];
  let HC := fresh "HC" in let HS := fresh "HS" in let HM := fresh "HM" in let S1 := fresh "S1" in let S2 := fresh "S2" in let S3 := fresh "S3" in
  let S4 := fresh "S4" in let S5 := fresh "S5" in let S6 := fresh "S6" in let S7 := fresh "S7" in let S8 := fresh "S8" in let SL := fresh "SL" in
  let SP := fresh "SP" in let SR := fresh "SR" in let SRC := fresh "SRC" in let SMS := fresh "SMS" in let SBS := fresh "SBS" in let SFA := fresh "SFA" in
  let Lo := fresh "Lo" in let Soo := fresh "Soo" in let La := fresh "La" in let Lb := fresh "Lb" in let Sot := fresh "Sot" in let D1 := fresh "D1" in
  let D2 := fresh "D2" in let D3 := fresh "D3" in let D4 := fresh "D4" in let W := fresh "W" in let Lf := fresh "Lf" in let Wf := fresh "Wf" in
  let Lar := fresh "Lar" in let War := fresh "War" in let Li := fresh "Li" in let Ai := fresh "Ai" in let Lc := fresh "Lc" in
  let Wc := fresh "Wc" in let Co := fresh "Co" in let LPC := fresh "LPC" in let LBS := fresh "LBS" in let LTM := fresh "LTM" in
  let Spl := fresh "Spl" in let Spool := fresh "Spool" in let Sar := fresh "Sar" in let Dbt := fresh "Dbt" in
  let Sctl := fresh "Sctl" in let Cd := fresh "Cd" in let HHt := fresh "HHt" in let HDo := fresh "HDo" in
  let SbmW := fresh "SbmW" in let SlotW := fresh "SlotW" in let AcurW := fresh "AcurW" in
  pose proof FWF as [HC HS HM S1 S2 S3 S4 S5 S6 S7 S8 SL SP SR
                     SRC SMS SBS SFA Lo Soo La Lb Sot D1 D2 D3 D4 W
                     Lf Wf Lar War Li Ai Lc Wc Co LPC LBS LTM
                     Spl Spool Sar Dbt Sctl Cd HHt HDo SbmW SlotW AcurW];
  ffw_simpl_in HC; ffw_simpl_in HS; ffw_simpl_in HM; ffw_simpl_in S1; ffw_simpl_in S2; ffw_simpl_in S3; ffw_simpl_in S4; ffw_simpl_in S5;
  ffw_simpl_in S6; ffw_simpl_in S7; ffw_simpl_in S8; ffw_simpl_in SL; ffw_simpl_in SP; ffw_simpl_in SR; ffw_simpl_in SRC; ffw_simpl_in SMS;
  ffw_simpl_in SBS; ffw_simpl_in SFA; ffw_simpl_in Lo; ffw_simpl_in Soo; ffw_simpl_in La; ffw_simpl_in Lb; ffw_simpl_in Sot; ffw_simpl_in D1;
  ffw_simpl_in D2; ffw_simpl_in D3; ffw_simpl_in D4; ffw_simpl_in W; ffw_simpl_in Lf; ffw_simpl_in Wf; ffw_simpl_in Lar;
  ffw_simpl_in War; ffw_simpl_in Li; ffw_simpl_in Ai; ffw_simpl_in Lc; ffw_simpl_in Wc; ffw_simpl_in Co; ffw_simpl_in LPC; ffw_simpl_in LBS;
  ffw_simpl_in LTM; ffw_simpl_in Spl; ffw_simpl_in Spool; ffw_simpl_in Sar; ffw_simpl_in Dbt;
  ffw_simpl_in Sctl; ffw_simpl_in Cd.

(* ... from ffw itself: Hgn, the facts as above, FD *)
Ltac ffw_unpack_all Hf :=
  let Hgn := fresh "Hgn" in let EX := fresh "EX" in let FD := fresh "FD" in
  destruct Hf as (Hgn & EX & FD); ffw_unpack EX.

(* split a hypothesis H : ffw_read d ch b z (or ffw_read_s) into one goal
   per cell; each goal is "Mem.load ch m' b z = Mem.load ch m b z" at a
   concrete cell (the collided-object goal keeps its index i, 0 <= i < 4;
   the last goal is the throwMatrix cell) *)
Ltac ffw_in_split Hin :=
  cbn [In] in Hin;
  repeat (let E := fresh "E" in destruct Hin as [E | Hin]; [injection E as <- <- | ]);
  try contradiction.

Ltac ffw_read_split H :=
  let Hin := fresh "Hin" in let i := fresh "i" in let Hi := fresh "Hi" in
  destruct H as [(-> & Hin) | [(-> & -> & ->) | [(-> & -> & i & Hi & ->) | [(-> & -> & ->) | [(-> & -> & ->) | (-> & -> & ->)]]]]];
  [ unfold ffw_bm_cells in Hin; ffw_in_split Hin | | | | | ];
  ffw_simpl.

Ltac ffw_read_s_split H :=
  let H1 := fresh "H1" in let Hin := fresh "Hin" in
  destruct H as [H1 | (-> & Hin)];
  [ ffw_read_split H1 | unfold ffw_surf_cells in Hin; ffw_in_split Hin ].


(* ---- the dispatch's floor refresh (FrameStage) ------------------------- *)
(* Mario's floorHeight is a floor refresh of his height: what
   update_mario_inputs leaves (update_mario_geometry_inputs's find_floor),
   and what an airborne handler's walk needs at its entry; and, unless the
   action is ACT_SOFT_BONK (0x010208B6), with 101 units of slack:
   floorHeight is -11000 or at most pos[1] + 140.
   FOUND 2026-10-22 (the ledge walks): let_go_of_ledge (mario_actions_
   automatic.c:490) moves pos[1] down by 100 (or to the floor below, when
   that is higher), does NOT refresh floorHeight, and returns
   set_mario_action(SOFT_BONK) = TRUE; the dispatch loop then runs
   act_soft_bonk on the stale floor.  `fh <= y + 241` alone is not kept by
   that drop; the slack is.  In the game update_mario_inputs' find_floor
   gives at most pos[1] + 80 (FloorBound.ff_height_bound), and soft bonk
   without A returns FALSE (its one TRUE is the A-gated wall kick:
   SbRet0), so the stale floor goes no further than act_soft_bonk. *)
Definition SB_ACT : Z := 16910518.
Definition FRESH_SLACK : R := 140.

Definition fresh_fl (bm : block) (m : mem) : Prop :=
  forall y fh, Mem.load Mfloat32 m bm OFS_POSY = Some (Vsingle y) ->
    Mem.load Mfloat32 m bm OFS_FLOORH = Some (Vsingle fh) ->
    FloorRefreshOK wmotr_floor (R2 y) (R2 fh)
    /\ (Mem.load Mint32 m bm 12 = Some (Vint (Int.repr SB_ACT))
        \/ (R2 fh = -11000)%R \/ (R2 fh <= R2 y + FRESH_SLACK)%R).

(* ... and the two other inputs the dispatchers' prologues read
   (2026-10-23, AirSplit.air_pro_rows, PROVED in ProRows): m->waterLevel
   is -11000 and m->input has no INPUT_SQUISHED (0x0040).
   FOUND (phantom forall): the prologue row's precondition was the floor
   refresh alone, so a memory with a high waterLevel sent the real
   check_common_airborne_cancels / _automatic_cancels into
   set_water_plunge_action (ACT_WATER_PLUNGE), and one with INPUT_SQUISHED
   into drop_and_set_mario_action(ACT_SQUISHED); neither is in R_noA, so
   the row was FALSE as stated.  In the game update_mario_inputs (mario.c)
   sets m->waterLevel = find_water_level(x, z), which is -11000 where the
   area has no water regions (WMotR has none: its level script loads no
   water box), and recomputes m->input from 0; INPUT_SQUISHED is set only
   when the ceiling is under 150 units above Mario's floor
   (update_mario_geometry_inputs's squish test), and the narrowest WMotR
   floor/ceiling gap is 276 (tools/goal2_squish_scan.py).  Mario's
   handlers do not write either cell (FfKeepCheck.fk_same keeps both
   across every walked case).
   Since 2026-12-24 also: neither INPUT_STOMPED (0x0400) nor
   INPUT_IN_POISON_GAS (0x0100).  FOUND (phantom forall): a memory with
   0x400 set sent the real check_common_moving_cancels into
   drop_and_set_mario_action(ACT_SHOCKWAVE_BOUNCE), outside R_noA.  In the
   game 0x400 is set only by update_mario_inputs, from the stomp bits of
   Mario's object's oInteractStatus, which wmotr_objects says are clear,
   and 0x100 only by update_mario_geometry_inputs when pos[1] < gasLevel
   - 100, and the gas level is -11000 (gEnvironmentRegions is NULL:
   env_w). *)
Definition WL_OFF : Z := 118.      (* MarioState.waterLevel (s16), pinned in ProRows *)

Definition inputs_ok (bm : block) (m : mem) : Prop :=
  Mem.load Mint16signed m bm WL_OFF = Some (Vint (Int.repr (-11000)))
  /\ forall inp, Mem.load Mint16unsigned m bm 2 = Some (Vint inp) ->
       Int.and inp (Int.repr 64) = Int.zero /\ Int.and inp (Int.repr 1280) = Int.zero.

(* INPUT_STOMPED alone *)
Lemma inputs_ok_stomp : forall bm m inp, inputs_ok bm m ->
  Mem.load Mint16unsigned m bm 2 = Some (Vint inp) -> Int.and inp (Int.repr 1024) = Int.zero.
Proof.
  intros bm m inp (_ & I) L. destruct (I inp L) as (_ & H).
  change (Int.repr 1024) with (Int.and (Int.repr 1280) (Int.repr 1024)).
  rewrite <- Int.and_assoc, H. apply Int.and_zero_l.
Qed.

(* with ffw's ff_Ai (0x882): the walks' start fact, 0xD82 clear *)
Lemma inputs_ok_mask : forall bm m inp, inputs_ok bm m ->
  Mem.load Mint16unsigned m bm 2 = Some (Vint inp) ->
  Int.and inp (Int.repr 2178) = Int.zero -> Int.and inp (Int.repr 3458) = Int.zero.
Proof.
  intros bm m inp (_ & I) L A. destruct (I inp L) as (_ & H).
  change (Int.repr 3458) with (Int.or (Int.repr 2178) (Int.repr 1280)).
  rewrite Int.and_or_distrib, A, H. apply Int.or_idem.
Qed.

(* ... and m->floor is a pointer (design B'', 2026-10-26): the dispatch
   runs only past execute_mario_action's `floor == NULL` return, and every
   handler writes m->floor only from a find_floor that hit *)
Definition floor_nn (bm : block) (m : mem) : Prop :=
  exists b o, Mem.load Mint32 m bm FFW_FLOOR = Some (Vptr b o).

Definition floor_null (bm : block) (m : mem) : Prop :=
  Mem.load Mint32 m bm FFW_FLOOR = Some (Vint Int.zero).

Lemma floor_nn_keep : forall bm m m',
  Mem.load Mint32 m' bm FFW_FLOOR = Mem.load Mint32 m bm FFW_FLOOR -> floor_nn bm m -> floor_nn bm m'.
Proof. intros bm m m' E (b & o & L). exists b, o. rewrite E. exact L. Qed.

Lemma floor_nn_of : forall bm m m0 fl rl n,
  Mem.load Mint32 m bm FFW_FLOOR = Some fl -> wblk m0 rl fl n -> floor_nn bm m.
Proof. intros bm m m0 fl rl n L (b & o & -> & _). exists b, o. exact L. Qed.

Lemma floor_null_keep : forall bm m m',
  Mem.load Mint32 m' bm FFW_FLOOR = Mem.load Mint32 m bm FFW_FLOOR -> floor_null bm m -> floor_null bm m'.
Proof. intros bm m m' E L. unfold floor_null. rewrite E. exact L. Qed.

(* a non-NULL floor is a world surface *)
Lemma ffw_floor_w : forall G bm m d, ffw_facts G bm m d -> floor_nn bm m ->
  wblk m (ff_rl_of bm d) (fw_fl d) SZ_SURFACE.
Proof.
  intros G bm m d F (b & o & L). destruct (ff_Wf _ _ _ _ F) as [W | Z]; [exact W |].
  pose proof (ff_Lf _ _ _ _ F) as Lf. rewrite L, Z in Lf. discriminate Lf.
Qed.

(* Mario's pos x / z in find_floor's s16 box (FfBox.s16box): what a
   handler that keeps it gives (BoxCheck, conditional on the entry) *)
Definition OFS_POSX : Z := 60.
Definition OFS_POSZ : Z := 68.
Definition pos_box (bm : block) (m : mem) : Prop :=
  forall z, z = OFS_POSX \/ z = OFS_POSZ -> exists v, Mem.load Mfloat32 m bm z = Some v /\ FfBox.s16box v.

Definition fresh (bm : block) (m : mem) : Prop := fresh_fl bm m /\ inputs_ok bm m /\ floor_nn bm m.

Lemma fresh_mk : forall bm m, fresh_fl bm m -> inputs_ok bm m -> floor_nn bm m -> fresh bm m.
Proof. intros bm m A B C. exact (conj A (conj B C)). Qed.
Lemma fresh_inputs : forall bm m, fresh bm m -> inputs_ok bm m.
Proof. intros bm m H. exact (proj1 (proj2 H)). Qed.
Lemma fresh_floor_nn : forall bm m, fresh bm m -> floor_nn bm m.
Proof. intros bm m H. exact (proj2 (proj2 H)). Qed.

Lemma fresh_fro : forall bm m y fh, fresh bm m ->
  Mem.load Mfloat32 m bm OFS_POSY = Some (Vsingle y) ->
  Mem.load Mfloat32 m bm OFS_FLOORH = Some (Vsingle fh) ->
  FloorRefreshOK wmotr_floor (R2 y) (R2 fh).
Proof. intros bm m y fh H Ly Lf. exact (proj1 (proj1 H y fh Ly Lf)). Qed.

(* ... when the action is an airborne or an automatic one ((action &
   ACT_GROUP_MASK) == ACT_GROUP_AIRBORNE (0x080) or ACT_GROUP_AUTOMATIC
   (0x140)): the cases of execute_mario_action's dispatch that need it.
   AUTOMATIC since 2026-10-21.  FOUND: with the airborne group only, the
   automatic dispatcher's row was FALSE over stale floors: its handlers
   return TRUE into airborne actions (a pole's Z / low-health SOFT_BONK,
   let_go_of_ledge's SOFT_BONK, start_hanging's FREEFALL), and the row then
   owes fresh_at, i.e. a fresh floor, which nothing gave it at the entry of
   a non-airborne action.  In the game the dispatch is entered with the
   floor update_mario_inputs refreshed, and every handler that returns TRUE
   leaves it fresh.  The two input cells (inputs_ok) hold in every action
   (2026-10-23). *)
Definition fresh_at (bm : block) (m : mem) : Prop :=
  (forall a, Mem.load Mint32 m bm 12 = Some (Vint a) ->
    (Int.and a (Int.repr 448) = Int.repr 128 \/ Int.and a (Int.repr 448) = Int.repr 320) ->
    fresh_fl bm m)
  /\ inputs_ok bm m /\ floor_nn bm m.

Lemma fresh_at_of : forall bm m, fresh bm m -> fresh_at bm m.
Proof. intros bm m (H & I & N). split; [intros a _ _; exact H | exact (conj I N)]. Qed.

Lemma fresh_at_inputs : forall bm m, fresh_at bm m -> inputs_ok bm m.
Proof. intros bm m H. exact (proj1 (proj2 H)). Qed.

Lemma fresh_at_floor_nn : forall bm m, fresh_at bm m -> floor_nn bm m.
Proof. intros bm m H. exact (proj2 (proj2 H)). Qed.

(* the airborne half *)
Lemma fresh_at_air : forall bm m a, fresh_at bm m -> Mem.load Mint32 m bm 12 = Some (Vint a) ->
  Int.and a (Int.repr 448) = Int.repr 128 -> fresh bm m.
Proof. intros bm m a (H & I) L E. exact (conj (H a L (or_introl E)) I). Qed.

(* the automatic half *)
Lemma fresh_at_auto : forall bm m a, fresh_at bm m -> Mem.load Mint32 m bm 12 = Some (Vint a) ->
  Int.and a (Int.repr 448) = Int.repr 320 -> fresh bm m.
Proof. intros bm m a (H & I) L E. exact (conj (H a L (or_intror E)) I). Qed.

(* the input cells, kept *)
Lemma inputs_ok_keep : forall bm m m',
  Mem.load Mint16signed m' bm WL_OFF = Mem.load Mint16signed m bm WL_OFF ->
  Mem.load Mint16unsigned m' bm 2 = Mem.load Mint16unsigned m bm 2 ->
  inputs_ok bm m -> inputs_ok bm m'.
Proof.
  intros bm m m' E1 E2 (W & I). split; [rewrite E1; exact W |].
  intros inp L. rewrite E2 in L. exact (I inp L).
Qed.

(* a handler that returned FALSE or kept the two cells (RetOk.RET), and
   that returns FALSE when entered in SOFT_BONK; the input cells kept *)
Lemma fresh_ret : forall bm m0 m' vres, fresh bm m0 -> RET bm m0 m' vres ->
  (Mem.load Mint32 m0 bm 12 = Some (Vint (Int.repr SB_ACT)) -> vres = Vint Int.zero) ->
  Mem.load Mint16signed m' bm WL_OFF = Mem.load Mint16signed m0 bm WL_OFF ->
  Mem.load Mint16unsigned m' bm 2 = Mem.load Mint16unsigned m0 bm 2 ->
  floor_nn bm m' ->
  vres = Vint Int.zero \/ fresh bm m'.
Proof.
  intros bm m0 m' vres (F & I & _) [Z | (Y & H)] S K1 K2 NN; [left; exact Z |].
  destruct (Val.eq vres (Vint Int.zero)) as [Z | NZ]; [left; exact Z | right].
  refine (conj _ (conj (inputs_ok_keep bm m0 m' K1 K2 I) NN)).
  intros y fh Ly Lf. rewrite Y in Ly. rewrite H in Lf.
  destruct (F y fh Ly Lf) as (A & [B | B]); [exfalso; exact (NZ (S B)) |].
  split; [exact A | right; exact B].
Qed.

(* ... for a handler entered in a constant action other than SOFT_BONK *)
Lemma fresh_ret_ns : forall bm m0 m' vres n,
  Mem.load Mint32 m0 bm 12 = Some (Vint (Int.repr n)) ->
  Int.eq (Int.repr n) (Int.repr SB_ACT) = false ->
  fresh bm m0 -> RET bm m0 m' vres ->
  Mem.load Mint16signed m' bm WL_OFF = Mem.load Mint16signed m0 bm WL_OFF ->
  Mem.load Mint16unsigned m' bm 2 = Mem.load Mint16unsigned m0 bm 2 ->
  floor_nn bm m' ->
  vres = Vint Int.zero \/ fresh bm m'.
Proof.
  intros bm m0 m' vres n L N F R K1 K2 NN. apply (fresh_ret bm m0 m' vres F R); [| exact K1 | exact K2 | exact NN].
  intros L'. rewrite L in L'. assert (E : Int.repr n = Int.repr SB_ACT) by congruence.
  rewrite E, Int.eq_true in N. discriminate N.
Qed.

(* the frame world's level cells (2026-10-23, ProRows): gCurrLevelNum is
   LEVEL_WMOTR and sound_init.c's sPlayingInfiniteStairs is FALSE.  What
   the real play_infinite_stairs_music, which execute_mario_action calls
   every frame, reads to stay out of the audio code: it plays (or stops)
   the endless-stairs music only in the castle (LEVEL_CASTLE = 6) or when
   sPlayingInfiniteStairs differs from its verdict.
   FOUND (phantom forall): FrameSplit.seg_any_rows asked the real call to
   keep the frame world from ANY fworld memory; fworld did not constrain
   gCurrLevelNum, so a castle memory (area 2, under 70 stars, room 6,
   z < 2540) or one with sPlayingInfiniteStairs = 1 sent it into
   play_secondary_music / func_80321080 and the sequence player (the
   unlinked load_sequence: GOAL 1's Hls keeps mem_ok, not the frame
   world) -- the row was not provable as stated.  In the game the level is
   WMotR for the whole visit (HeightFrame.in_wmotr), and the flag is FALSE
   at the visit's entry (the castle's last frame clears it: Mario enters
   the painting away from the endless stairs) and stays FALSE (the call's
   verdict outside the castle is FALSE). *)
(* the controller cells (2026-10-23, PollFlank): what the real
   read_controller_inputs (game_init.c) reads to turn the polled pad bytes
   into Mario's controller.  gControllers[0].controllerData is the pad of
   the first plugged-in port (init_controllers, game_init.c: one of
   gControllerPads[0..3]); every pad's button word, when an int, has A
   clear (the last poll stored it from an A-free PIF record, or left it);
   gPlayer1Controller / gPlayer3Controller are &gControllers[0] /
   &gControllers[2] (their static initializers; nothing reassigns them);
   gCurrDemoInput is NULL (no demo plays in WMotR: only the title screen's
   demo sets it).  Without these the poll's A-free result is not provable:
   a demo, a stale A in a pad, or a controller pointer elsewhere each make
   gControllers[0] report A from an A-free PIF image. *)
Definition ctl_w (G : genv) (m : mem) : Prop :=
  forall bc bp, Genv.find_symbol G mario._gControllers = Some bc ->
    Genv.find_symbol G game_init._gControllerPads = Some bp ->
    (forall j, j = 0 \/ j = 1 ->
       Mem.load Mint32 m bc (28 * j + 24) = Some (Vint Int.zero)
       \/ exists k, 0 <= k < 4 /\ Mem.load Mint32 m bc (28 * j + 24) = Some (Vptr bp (Ptrofs.repr (6 * k))))
    /\ (forall z, z = 16 \/ z = 18 -> exists v,
          Mem.load Mint16unsigned m bc z = Some (Vint v) /\ Int.and v (Int.repr 32768) = Int.zero)
    /\ (forall k n, 0 <= k < 4 -> Mem.load Mint16unsigned m bp (6 * k) = Some (Vint n) ->
          Int.and n (Int.repr 32768) = Int.zero)
    /\ (forall b1, Genv.find_symbol G game_init._gPlayer1Controller = Some b1 ->
          Mem.load Mint32 m b1 0 = Some (Vptr bc Ptrofs.zero))
    /\ (forall b3, Genv.find_symbol G game_init._gPlayer3Controller = Some b3 ->
          Mem.load Mint32 m b3 0 = Some (Vptr bc (Ptrofs.repr 56)))
    /\ (forall bd, Genv.find_symbol G game_init._gCurrDemoInput = Some bd ->
          Mem.load Mint32 m bd 0 = Some (Vint Int.zero))
    /\ (forall bx, Genv.find_symbol G libultra_osContInit.___osMaxControllers = Some bx ->
          forall x, Mem.load Mint8unsigned m bx 0 = Some (Vint x) -> Int.unsigned x <= 4).

(* The warp cells (2026-10-24).  FOUND (phantom forall): the level phase's
   labeled spec (HeightFrame.seg_level_spec: the action cell unchanged, Phi
   kept) was claimed from ANY frame-world memory, but the real
   play_mode_normal rewrites Mario's action and y in ways that memory did
   not rule out: warp_area runs init_mario_after_warp whenever
   sWarpDest.type is not WARP_TYPE_NOT_WARPING (level_update.c:463-473,
   389-390); a demo (gCurrDemoInput non-NULL) or the credits
   (gCurrCreditsEntry non-NULL) trigger warps; and initiate_delayed_warp
   follows sSourceWarpNodeId through area_get_warp_node, whose NULL (a node
   the area does not have) leaves no execution.  In the game, inside WMotR:
     - in PLAY_MODE_NORMAL (0) sWarpDest.type is NOT_WARPING (0): the level
       is entered by warp_level, which ends with init_mario_after_warp's
       sWarpDest.type = NOT_WARPING (:397); every warp WMotR can start goes
       to another level (its nodes F0 / F1 / F3 lead to the castle,
       levels/wmotr/script.c), so initiate_warp sets CHANGE_LEVEL and the
       same play_mode_normal call leaves NORMAL (:993-995);
     - gCurrDemoInput and gCurrCreditsEntry are NULL (boot values; only the
       demo / credits flows set them);
     - a pending delayed warp (sDelayedWarpOp non-zero) came from
       level_trigger_warp with sSourceWarpNodeId SUCCESS (0xF0), DEATH
       (0xF1) or WARP_FLOOR (0xF3) (:705-747; WMotR has no warp objects).
   The instant and painting warps need floor types WMotR does not have,
   which the frame world already pins (wmotr_world's floor clause).
   StartSat proves these on the witness (its Z18 is the real :397 store);
   every proved row keeps them (the blocks are apart from all regions). *)
Definition warp_w (G : genv) (m : mem) : Prop :=
  (forall bp bw, Genv.find_symbol G level_update._sCurrPlayMode = Some bp ->
     Genv.find_symbol G level_update._sWarpDest = Some bw ->
     Mem.load Mint16signed m bp 0 = Some (Vint Int.zero) ->
     Mem.load Mint8unsigned m bw 0 = Some (Vint Int.zero))
  /\ (forall b, Genv.find_symbol G level_update._gCurrDemoInput = Some b ->
     Mem.load Mint32 m b 0 = Some (Vint Int.zero))
  /\ (forall b, Genv.find_symbol G level_update._gCurrCreditsEntry = Some b ->
     Mem.load Mint32 m b 0 = Some (Vint Int.zero))
  /\ (forall bo bs, Genv.find_symbol G level_update._sDelayedWarpOp = Some bo ->
     Genv.find_symbol G level_update._sSourceWarpNodeId = Some bs ->
     Mem.load Mint16signed m bo 0 <> Some (Vint Int.zero) ->
     exists n, Mem.load Mint16signed m bs 0 = Some (Vint (Int.repr n)) /\ In n [240; 241; 243])
  (* 2026-10-26: the pending op is no credits op (WARP_OP_CREDITS_START
     0x17 / CREDITS_NEXT 0x18: only the ending's Peach / credits actions
     trigger them).  With it, the POST tail's initiate_delayed_warp
     re-establishes warp_w (LevelWarp.tail_warp_w) *)
  /\ (forall bo, Genv.find_symbol G level_update._sDelayedWarpOp = Some bo ->
     forall n, Mem.load Mint16signed m bo 0 = Some (Vint n) ->
     n <> Int.repr 23 /\ n <> Int.repr 24).

(* gCurrentArea points into gAreaData (2026-10-25).  In the game
   load_area sets gCurrentArea = &gAreas[index] and gAreas = gAreaData
   (area.c), and no frame code changes it while the level runs.  The level
   phase's update_camera(gCurrentArea->camera) needs it: gAreaData is a
   SafeB symbol (CensusV2.camera_safe_syms), so the camera pointer is SafeB
   by MWF's chase step. *)
Definition area_w (G : genv) (m : mem) : Prop :=
  forall ga, Genv.find_symbol G level_update._gCurrentArea = Some ga ->
    exists bad o, Genv.find_symbol G area._gAreaData = Some bad
      /\ Mem.load Mint32 m ga 0 = Some (Vptr bad o).

(* gEnvironmentRegions is NULL (2026-10-26).  In the game
   load_area_terrain (surface_load.c) stores gEnvironmentRegions = NULL,
   and only load_environmental_regions, run for a TERRAIN_LOAD_ENVIRONMENT
   block of the area's collision, points it at a table; WMotR's collision
   has no such block (no water).  StartSat proves it on the witness: the
   real load_area_terrain run leaves the boot image's zero.  The only
   generated stores to it are surface_load.c's (water-level behaviors write
   through it, not to it).  update_mario_inputs' find_water_level then
   returns FLOOR_LOWER_LIMIT (-11000), the waterLevel inputs_ok asks for.
   gShowDebugText is FALSE (2026-10-26): main.c's `s8 gShowDebugText =
   FALSE`, which only main.c's debug key sequence sets (main.c is not
   linked; no linked code stores it), so update_mario_inputs'
   debug_print_speed_action_normal prints nothing. *)
Definition env_w (G : genv) (m : mem) : Prop :=
  (forall b, Genv.find_symbol G object_list_processor._gEnvironmentRegions = Some b ->
    Mem.load Mint32 m b 0 = Some (Vint Int.zero))
  /\ (forall b, Genv.find_symbol G mario._gShowDebugText = Some b ->
    Mem.load Mint8signed m b 0 = Some (Vint Int.zero)).

(* the cutscene cells (cam_w, 2026-11-01).  Neither the area's Camera's
   cutscene byte (struct Camera +0x30) nor camera.c's sObjectCutscene is
   CUTSCENE_ENTER_BOWSER_ARENA (144) or CUTSCENE_SSL_PYRAMID_EXPLODE (168).
   In the game: create_camera stores c->cutscene = 0 and sObjectCutscene
   boots 0; no live store anywhere writes 144 or 168 to either
   (CamCutCensus.cut_census_wmotr).  FOUND (phantom forall): without it
   the camera row (LevelKeep.cam_phi_row) ranged over memories where
   update_camera runs those two cutscenes, whose shots the census does not
   clear.  The Camera is gCurrentArea->camera (Area +0x24), a main-pool
   block: past every global, and not the animation buffer's block.
   StartSat proves it on the witness (StartTerrain.cam_frame_g's byte
   checks).  The field address is the code's: &a->camera is the pointer
   sum Ptrofs.add o 36 (2026-11-02; was the integer o + 36, which names a
   different cell when o wraps, so the clause did not speak about the
   cell update_camera's argument is read from -- CamRows needs that). *)
Definition cut_ok (n : int) : Prop := Int.unsigned n <> 144 /\ Int.unsigned n <> 168.

Definition cam_cb (G : genv) (m : mem) (cb : block) (co : ptrofs) : Prop :=
  exists ga bad o, Genv.find_symbol G level_update._gCurrentArea = Some ga
    /\ Mem.load Mint32 m ga 0 = Some (Vptr bad o)
    /\ Mem.load Mint32 m bad (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 36))) = Some (Vptr cb co).

(* THE CAMERA PINS (cam_pins, 2026-11-02): the pointer globals the real
   update_camera stores through or chases, pinned to what the game holds
   there.  CamFootInst.update_camera_foot (the camera's all-states
   byte-level footprint) needs exactly these as its premise (with
   gMarioState = Mario, GOAL 1's MWF):
     - gCamera is the area's Camera or no pointer.  Its only writers are
       update_camera's and reset_camera's `gCamera = c`
       (CamPinCensus.gcam_writers), with c the area's Camera;
     - sMarioCamState / sLuigiCamState point into gPlayerCameraState
       (&gPlayerCameraState[0] / [1]): the initializer is their only
       writer, link-wide, and their address is never taken
       (CamPinCensus.mcs_never_written / lcs_never_written, mcs_init /
       lcs_init);
     - gSecondCameraFocus holds no pointer (NULL): its direct writers are
       reset_camera (NULL) and five boss / Bowser object functions, none of
       whose objects WMotR has; its address is never taken
       (CamPinCensus.scf_direct_eq).
   FOUND (phantom forall, 2026-11-02, the R1 footprint walk): without them
   the camera rows ranged over memories where update_camera's stores
   through sMarioCamState hit Mario's cells or a PhiW global.
   StartSat proves them on the witness; every phase keeps them (no proved
   footprint names these globals, cam_rd_ids). *)
Definition cam_pins (G : genv) (m : mem) : Prop :=
  (forall b, Genv.find_symbol G camera._gCamera = Some b ->
     forall bb oo, Mem.load Mint32 m b 0 = Some (Vptr bb oo) -> cam_cb G m bb oo)
  /\ (forall x b, In x [camera._sMarioCamState; camera._sLuigiCamState] ->
       Genv.find_symbol G x = Some b ->
       forall bb oo, Mem.load Mint32 m b 0 = Some (Vptr bb oo) ->
         Genv.find_symbol G camera._gPlayerCameraState = Some bb)
  /\ (forall b, Genv.find_symbol G camera._gSecondCameraFocus = Some b ->
       forall bb oo, Mem.load Mint32 m b 0 <> Some (Vptr bb oo)).

(* R3: THE CAMERA IS APART FROM THE SURFACE POOLS (2026-11-02).  The Camera
   (sizeof(struct Camera) = 108 bytes) is a main-pool allocation, and so
   are the surface and surface-node pools alloc_surface_pools takes
   (surface_load.c: sSurfaceNodePool = main_pool_alloc(7000 * 8),
   sSurfacePool = main_pool_alloc(2300 * 48)); in the model the main pool
   is one block, so the Camera can share a block with the surfaces the
   frame world reads.  In the game the allocations are distinct, so the
   Camera's bytes overlap neither pool.  With it the camera's writes to
   its own struct (CamFootInst's Camera range) miss every pool surface
   and list node.  StartSat proves it on the witness; the pool pointers
   and the Camera pointer are kept by every phase (cam_rd_ids). *)
Definition CAM_SZ : Z := 108.
Definition cam_pools : list (ident * Z) :=
  [(surface_load._sSurfacePool, 110400); (surface_load._sSurfaceNodePool, 56000)].

(* R3' THE SPAWN-INFO RANGE (2026-11-03; a range since 2026-12-25).  The
   SpawnInfo behaviorArg cells ObjWorld.resp_ok names as respawnInfo targets
   lie in the SI_SPAN = 320 bytes [no - 320, no) below the node pool: the
   level script allocates the eight SpawnInfos last in the level pool, which
   ends (up to 12 bytes of padding) at the node pool's header.  In the game
   the camera, the animation buffer and the DMA table are allocations of
   their own; in the model the main pool is one block, and
   unload_deactivated_objects' respawn OR (|= 0xFF00 into a cell) must not
   rewrite their bytes.
     si_off G m b z n : bytes [z, z+n) of block b are off that range
     cam_si           : the Camera's 108 bytes are
     buf_si           : the DMA table's 1680 and the animation buffer's 16384
                        bytes are.  Only level-load code allocates any of
                        these, and no in-frame code moves the three pointers.
   StartSat proves both on the witness (StartTerrain.pin_chk). *)
Definition SI_SPAN : Z := 320.
Definition si_off (G : genv) (m : mem) (b : block) (z n : Z) : Prop :=
  forall bs bp op, Genv.find_symbol G surface_load._sSurfaceNodePool = Some bs ->
    Mem.load Mint32 m bs 0 = Some (Vptr bp op) ->
    bp <> b \/ z + n <= Ptrofs.unsigned op - SI_SPAN \/ Ptrofs.unsigned op <= z.
Definition cam_si (G : genv) (m : mem) (cb : block) (co : ptrofs) : Prop :=
  si_off G m cb (Ptrofs.unsigned co) CAM_SZ.
(* gMarioAnimsBuf's two pool pointers: the table's (0) and the buffer's (8) *)
Definition ab_ptrs : list (Z * Z) := [(0, TABSZ); (8, BUFSZ)].
Definition apart_rg (b1 : block) (z1 n1 : Z) (b2 : block) (z2 n2 : Z) : Prop :=
  b1 <> b2 \/ z1 + n1 <= z2 \/ z2 + n2 <= z1.
(* REPAIRED (2026-12-30): the second half.  Wff keeps only the LISTED surfaces
   off the buffer; without the whole pools (unused slots included) the
   collision loader could hand out a surface inside it. *)
Definition buf_si (G : genv) (m : mem) : Prop :=
  forall ab z n b o, Genv.find_symbol G mario._gMarioAnimsBuf = Some ab -> In (z, n) ab_ptrs ->
    Mem.load Mint32 m ab z = Some (Vptr b o) -> si_off G m b (Ptrofs.unsigned o) n
    /\ (forall id k bs bp op, In (id, k) cam_pools -> Genv.find_symbol G id = Some bs ->
          Mem.load Mint32 m bs 0 = Some (Vptr bp op) -> apart_rg b (Ptrofs.unsigned o) n bp (Ptrofs.unsigned op) k).

(* gMarioAnimsBuf's two pool pointers are unchanged *)
Definition ab_same (G : genv) (m m' : mem) : Prop :=
  forall ab, Genv.find_symbol G mario._gMarioAnimsBuf = Some ab ->
    forall z, z = 0 \/ z = 8 -> Mem.load Mint32 m' ab z = Mem.load Mint32 m ab z.

Lemma ab_ptrs_z : forall z n, In (z, n) ab_ptrs -> z = 0 \/ z = 8.
Proof. intros z n [E | [E | []]]; injection E as <- _; auto. Qed.

(* ... and the Camera is apart from the DMA table's 1680 bytes (its own
   main-pool allocation too, 2026-12-25).  REPAIRED: without it Hcam_phi was
   false where the two overlap (the camera's stores hit AnimWorld's table) *)
Definition cam_tb (G : genv) (m : mem) (cb : block) (co : ptrofs) : Prop :=
  forall ab bt ot, Genv.find_symbol G mario._gMarioAnimsBuf = Some ab ->
    Mem.load Mint32 m ab 0 = Some (Vptr bt ot) ->
    bt <> cb \/ Ptrofs.unsigned ot + TABSZ <= Ptrofs.unsigned co
    \/ Ptrofs.unsigned co + CAM_SZ <= Ptrofs.unsigned ot.

(* cam_w's first clause alone: sObjectCutscene is neither of the two
   cutscenes cut_ok rules out *)
Definition cut_w (G : genv) (m : mem) : Prop :=
  forall b, Genv.find_symbol G camera._sObjectCutscene = Some b ->
     exists n, Mem.load Mint8unsigned m b 0 = Some (Vint n) /\ cut_ok n.
Definition cam_w (G : genv) (m : mem) : Prop :=
  (forall b, Genv.find_symbol G camera._sObjectCutscene = Some b ->
     exists n, Mem.load Mint8unsigned m b 0 = Some (Vint n) /\ cut_ok n)
  /\ (forall ga bad o, Genv.find_symbol G level_update._gCurrentArea = Some ga ->
       Mem.load Mint32 m ga 0 = Some (Vptr bad o) ->
       exists cb co, Mem.load Mint32 m bad (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 36))) = Some (Vptr cb co)
         /\ Ple (Genv.genv_next G) cb
         /\ (forall ab bt ot, Genv.find_symbol G mario._gMarioAnimsBuf = Some ab ->
               Mem.load Mint32 m ab 8 = Some (Vptr bt ot) -> bt <> cb \/ Ptrofs.unsigned ot + BUFSZ <= Ptrofs.unsigned co
                 \/ Ptrofs.unsigned co + CAM_SZ <= Ptrofs.unsigned ot)
         /\ (exists n, Mem.load Mint8unsigned m cb (Ptrofs.unsigned co + 48) = Some (Vint n)
              /\ cut_ok n)
         /\ Ptrofs.unsigned co + CAM_SZ <= Ptrofs.max_unsigned
         /\ (forall id n bs bp op, In (id, n) cam_pools -> Genv.find_symbol G id = Some bs ->
               Mem.load Mint32 m bs 0 = Some (Vptr bp op) ->
               bp <> cb \/ Ptrofs.unsigned op + n <= Ptrofs.unsigned co
               \/ Ptrofs.unsigned co + CAM_SZ <= Ptrofs.unsigned op)
         /\ cam_si G m cb co /\ cam_tb G m cb co)
  /\ cam_pins G m /\ buf_si G m.

(* THE AUDIO STATE (aud_w = AudioInv.AudioInv, 2026-11-02): a pointer
   stored in one of load_sequence's written blocks (LsContract.ls_ids)
   points into an audio block (those plus gSequenceChannelNone).  The
   scoped load_sequence contract (AudioInv.ls_frame_ai, TRUST 4.1) assumes
   it before the call and gives it after; lvl_w carries it, so every call
   of load_sequence on the frame's path starts from it.  Stated here over
   the same lists (AudioInv.aud_w_eq), as FfWorld is below AudioInv.
   StartSat proves it on the witness (AudioBoot's aud_chk). *)
Definition aud_ls_ids : list ident :=
  [audio_external._gAudioLoadLock; audio_external._gSequencePlayers; audio_external._gSeqLoadedPool;
   audio_external._gBankLoadedPool; buffers._gAudioHeap].
Definition aud_all_ids : list ident := aud_ls_ids ++ [audio_external._gSequenceChannelNone].

Definition ablk (G : genv) (ids : list ident) (b : block) : Prop :=
  exists g, In g ids /\ Genv.find_symbol G g = Some b.

Definition aud_w (G : genv) (m : mem) : Prop :=
  forall b ch z b' o, ablk G aud_ls_ids b -> Mem.load ch m b z = Some (Vptr b' o) ->
    ablk G aud_all_ids b'
    /\ (Genv.find_symbol G audio_external._gSequenceChannelNone = Some b' -> o = Ptrofs.zero).

Lemma aud_w_unch : forall (G : genv) m m',
  (forall b ch z, ablk G aud_ls_ids b -> Mem.load ch m' b z = Mem.load ch m b z) ->
  aud_w G m -> aud_w G m'.
Proof.
  intros G m m' U A b ch z b' o Hb Hl. rewrite (U b ch z Hb) in Hl. exact (A b ch z b' o Hb Hl).
Qed.

(* COURSE_WMOTR (levels/course_defines.h: 23), the gCurrCourseNum the real
   lvl_set_current_level(0, LEVEL_WMOTR) stores (StartSat.course_set,
   which uses CourseRun.COURSE_WMOTR, the same 23) *)
Definition WMOTR_COURSE : Z := 23.

(* the level cells: the first conjunct pins gCurrLevelNum AND (2026-11-29)
   gCurrCourseNum, in one conjunct so the positions below do not shift *)
Definition lvl_w (G : genv) (m : mem) : Prop :=
  ((forall b, Genv.find_symbol G mario._gCurrLevelNum = Some b ->
     Mem.load Mint16signed m b 0 = Some (Vint (Int.repr LEVEL_WMOTR)))
   /\ (forall b, Genv.find_symbol G level_update._gCurrCourseNum = Some b ->
     Mem.load Mint16signed m b 0 = Some (Vint (Int.repr WMOTR_COURSE))))
  /\ (forall b, Genv.find_symbol G sound_init._sPlayingInfiniteStairs = Some b ->
     Mem.load Mint8unsigned m b 0 = Some (Vint Int.zero))
  /\ warp_w G m
  /\ ctl_w G m
  /\ area_w G m /\ env_w G m /\ cam_w G m /\ aud_w G m
  (* the read-only-in-fact global tables (TabDef, 2026-12-25) *)
  /\ TABS G m.

(* accessors (positional destructs of lvl_w stall parallel branches) *)
Lemma lvl_w_area : forall G m, lvl_w G m -> area_w G m.
Proof. intros G m H. exact (proj1 (proj2 (proj2 (proj2 (proj2 H))))). Qed.
Lemma lvl_w_env : forall G m, lvl_w G m -> env_w G m.
Proof. intros G m H. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 H)))))). Qed.
Lemma lvl_w_cam : forall G m, lvl_w G m -> cam_w G m.
Proof. intros G m H. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H))))))). Qed.
Lemma lvl_w_aud : forall G m, lvl_w G m -> aud_w G m.
Proof. intros G m H. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H)))))))). Qed.
Lemma lvl_w_tabs : forall G m, lvl_w G m -> TABS G m.
Proof. intros G m H. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H)))))))). Qed.
Lemma cam_w_pins : forall G m, cam_w G m -> cam_pins G m.
Proof. intros G m H. exact (proj1 (proj2 (proj2 H))). Qed.
Lemma cam_w_buf : forall G m, cam_w G m -> buf_si G m.
Proof. intros G m H. exact (proj2 (proj2 (proj2 H))). Qed.
Lemma cam_w_cb : forall (G : genv) m, cam_w G m ->
  forall ga bad o, Genv.find_symbol G level_update._gCurrentArea = Some ga ->
       Mem.load Mint32 m ga 0 = Some (Vptr bad o) ->
       exists cb co, Mem.load Mint32 m bad (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 36))) = Some (Vptr cb co)
         /\ Ple (Genv.genv_next G) cb
         /\ (forall ab bt ot, Genv.find_symbol G mario._gMarioAnimsBuf = Some ab ->
               Mem.load Mint32 m ab 8 = Some (Vptr bt ot) -> bt <> cb \/ Ptrofs.unsigned ot + BUFSZ <= Ptrofs.unsigned co
                 \/ Ptrofs.unsigned co + CAM_SZ <= Ptrofs.unsigned ot)
         /\ (exists n, Mem.load Mint8unsigned m cb (Ptrofs.unsigned co + 48) = Some (Vint n)
              /\ cut_ok n)
         /\ Ptrofs.unsigned co + CAM_SZ <= Ptrofs.max_unsigned
         /\ (forall id n bs bp op, In (id, n) cam_pools -> Genv.find_symbol G id = Some bs ->
               Mem.load Mint32 m bs 0 = Some (Vptr bp op) ->
               bp <> cb \/ Ptrofs.unsigned op + n <= Ptrofs.unsigned co
               \/ Ptrofs.unsigned co + CAM_SZ <= Ptrofs.unsigned op).
Proof.
  intros G m H ga bad o Sg Lg. destruct (proj1 (proj2 H) ga bad o Sg Lg) as (cb & co & A & B & C & D & E & F & _).
  exists cb, co. tauto.
Qed.
Lemma cam_w_si : forall (G : genv) m, cam_w G m ->
  forall ga bad o, Genv.find_symbol G level_update._gCurrentArea = Some ga ->
       Mem.load Mint32 m ga 0 = Some (Vptr bad o) ->
       exists cb co, Mem.load Mint32 m bad (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 36))) = Some (Vptr cb co)
         /\ cam_si G m cb co.
Proof.
  intros G m H ga bad o Sg Lg. destruct (proj1 (proj2 H) ga bad o Sg Lg) as (cb & co & A & _ & _ & _ & _ & _ & S & _).
  exists cb, co. exact (conj A S).
Qed.

Lemma cam_w_tb : forall (G : genv) m, cam_w G m ->
  forall ga bad o, Genv.find_symbol G level_update._gCurrentArea = Some ga ->
       Mem.load Mint32 m ga 0 = Some (Vptr bad o) ->
       exists cb co, Mem.load Mint32 m bad (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 36))) = Some (Vptr cb co)
         /\ cam_tb G m cb co.
Proof.
  intros G m H ga bad o Sg Lg. destruct (proj1 (proj2 H) ga bad o Sg Lg) as (cb & co & A & _ & _ & _ & _ & _ & _ & T).
  exists cb, co. exact (conj A T).
Qed.

(* lvl_w from its parts (the order of the conjuncts, in one place) *)
Lemma lvl_w_mk : forall (G : genv) m,
  (forall b, Genv.find_symbol G mario._gCurrLevelNum = Some b ->
     Mem.load Mint16signed m b 0 = Some (Vint (Int.repr LEVEL_WMOTR))) ->
  (forall b, Genv.find_symbol G level_update._gCurrCourseNum = Some b ->
     Mem.load Mint16signed m b 0 = Some (Vint (Int.repr WMOTR_COURSE))) ->
  (forall b, Genv.find_symbol G sound_init._sPlayingInfiniteStairs = Some b ->
     Mem.load Mint8unsigned m b 0 = Some (Vint Int.zero)) ->
  warp_w G m -> ctl_w G m -> area_w G m -> env_w G m -> cam_w G m -> aud_w G m -> TABS G m -> lvl_w G m.
Proof.
  intros G m A A' B C D E F H I T. exact (conj (conj A A') (conj B (conj C (conj D (conj E (conj F (conj H (conj I T)))))))).
Qed.

(* the level and course pins (accessors: never destruct lvl_w's first
   conjunct positionally) *)
Lemma lvl_w_level : forall (G : genv) m, lvl_w G m ->
  forall b, Genv.find_symbol G mario._gCurrLevelNum = Some b ->
    Mem.load Mint16signed m b 0 = Some (Vint (Int.repr LEVEL_WMOTR)).
Proof. intros G m H. exact (proj1 (proj1 H)). Qed.
Lemma lvl_w_course : forall (G : genv) m, lvl_w G m ->
  forall b, Genv.find_symbol G level_update._gCurrCourseNum = Some b ->
    Mem.load Mint16signed m b 0 = Some (Vint (Int.repr WMOTR_COURSE)).
Proof. intros G m H. exact (proj2 (proj1 H)). Qed.

(* ... so the course is none of 1..15 (interact_coin's 100-coin-star gate
   COURSE_IS_MAIN_COURSE) *)
Lemma lvl_w_course_not_main : forall (G : genv) m b v, lvl_w G m ->
  Genv.find_symbol G level_update._gCurrCourseNum = Some b ->
  Mem.load Mint16signed m b 0 = Some (Vint v) ->
  ~ (1 <= Int.signed v <= 15).
Proof.
  intros G m b v H Hs Hl. rewrite (lvl_w_course G m H b Hs) in Hl. injection Hl as <-.
  unfold WMOTR_COURSE. rewrite Int.signed_repr by (cbn; lia). lia.
Qed.

(* the blocks lvl_w reads: the lvl_ids globals; sObjectCutscene, gAreaData,
   the two surface-pool pointers, the four pin cells (cam_w) and the tables
   (TABS): cam_ids;
   the audio blocks (aud_w: aud_ls_ids); and the area's Camera *)
Definition cam_ids : list ident :=
  [camera._sObjectCutscene; area._gAreaData; surface_load._sSurfacePool; surface_load._sSurfaceNodePool;
   camera._gCamera; camera._sMarioCamState; camera._sLuigiCamState; camera._gSecondCameraFocus;
   (* TabDef.tab_ids, spelled out (tab_cam_ids) *)
   mario_actions_moving._sFreefallLandAction; behavior_actions._sExclamationBoxActions;
   behavior_actions._sOpenedCannonActions; behavior_actions._sExclamationBoxContents;
   behavior_actions._sExclamationBoxHitbox; obj_behaviors._sRedCoinHitbox;
   behavior_actions._sYellowCoinHitbox; obj_behaviors._sCapHitbox;
   object_list_processor._sParticleTypes; behavior_actions._sWaterSplashDropletParams;
   math_util._gSineTable;
   camera._sCameraTriggers; camera._sDanceCutsceneIndexTable; camera._sDanceCutsceneTable; camera._sCutsceneStarSpawn;
   camera._sCutsceneRedCoinStarSpawn; camera._sCutsceneEnding; camera._sCutsceneGrandStar; camera._sCutsceneDoorWarp;
   camera._sCutsceneDoorPull; camera._sCutsceneDoorPush; camera._sCutsceneDoorPullMode; camera._sCutsceneDoorPushMode;
   camera._sCutsceneEnterCannon; camera._sCutsceneEnterPainting; camera._sCutsceneDeathExit; camera._sCutsceneExitPaintingSuccess;
   camera._sCutsceneUnusedExit; camera._sCutsceneIntroPeach; camera._sCutsceneDanceDefaultRotate; camera._sCutsceneDanceFlyAway;
   camera._sCutsceneDanceCloseup; camera._sCutsceneKeyDance; camera._sCutsceneUnused; camera._sCutsceneEndWaving; camera._sCutsceneCredits;
   camera._sCutsceneCapSwitchPress; camera._sCutsceneSlidingDoorsOpen; camera._sCutscenePrepareCannon; camera._sCutsceneUnlockKeyDoor;
   camera._sCutsceneStandingDeath; camera._sCutsceneEnterPool; camera._sCutsceneDeathStomach; camera._sCutsceneDeathOnBack;
   camera._sCutsceneQuicksandDeath; camera._sCutsceneSuffocation; camera._sCutsceneExitBowserSuccess; camera._sCutsceneExitBowserDeath;
   camera._sCutsceneExitSpecialSuccess; camera._sCutsceneExitWaterfall; camera._sCutsceneFallToCastleGrounds;
   camera._sCutsceneNonPaintingDeath; camera._sCutsceneReadMessage; camera._sCutsceneDialog; camera._sCutsceneEnterPyramidTop;
   mario._sTerrainSounds].

Lemma tab_cam_ids : forall t, In t tab_ids -> In t cam_ids.
Proof.
  assert (E : forallb (fun t => existsb (Pos.eqb t) cam_ids) tab_ids = true) by (vm_compute; reflexivity).
  intros t Ht. pose proof (proj1 (forallb_forall _ _) E t Ht) as H. cbv beta in H.
  apply existsb_exists in H as (x & Hin & Hx). apply Pos.eqb_eq in Hx. subst x. exact Hin.
Qed.

Definition cam_sym (G : genv) (b : block) : Prop :=
  exists id, In id cam_ids /\ Genv.find_symbol G id = Some b.

Definition lw_blk (G : genv) (m : mem) (b : block) : Prop :=
  lvl_sym G b \/ cam_sym G b \/ (exists co, cam_cb G m b co) \/ ablk G aud_ls_ids b.

(* what a keeper must know of a lw_blk block: a level / camera / audio
   global, or the Camera (past the globals, valid) *)
Lemma lw_blk_cases : forall (G : genv) m b, lvl_w G m -> lw_blk G m b ->
  lvl_sym G b \/ cam_sym G b \/ ablk G aud_ls_ids b
  \/ (Ple (Genv.genv_next G) b /\ Plt b (Mem.nextblock m)).
Proof.
  intros G m b LW [Hs | [Hs | [(co & ga & bad & o & Sg & Lg & Lc) | Hs]]];
    [ left; exact Hs | right; left; exact Hs | right; right; right | right; right; left; exact Hs ].
  destruct (cam_w_cb G m (lvl_w_cam G m LW) ga bad o Sg Lg) as (cb & co' & Lc' & Pg & Ab & (n & Ln & _) & _).
  rewrite Lc in Lc'. injection Lc' as <- <-.
  split; [ exact Pg | ].
  apply Mem.load_valid_access in Ln.
  exact (Mem.valid_access_valid_block _ _ _ _ (Mem.valid_access_implies _ _ _ _ _ _ Ln (perm_any_N _))).
Qed.

(* the global block ids of the lw_blk blocks *)
Lemma cam_sym_ids : forall (G : genv) b, cam_sym G b ->
  exists id, In id cam_ids /\ Genv.find_symbol G id = Some b.
Proof. intros G b H. exact H. Qed.

(* the cam_ids globals are no region global, not Mario's state block and
   not the object pool *)
Lemma cam_ids_ok : forall id, In id cam_ids ->
  existsb (Pos.eqb id) ffw_reg_ids = false /\ Pos.eqb id level_update._gMarioStates = false
  /\ Pos.eqb id object_list_processor._gObjectPool = false.
Proof.
  intros id Hin. unfold cam_ids in Hin. cbn [In app] in Hin.
  repeat (destruct Hin as [<- | Hin]; [ vm_compute; auto | ]). destruct Hin.
Qed.

Lemma aud_ids_ok : forall id, In id aud_ls_ids ->
  existsb (Pos.eqb id) ffw_reg_ids = false /\ Pos.eqb id level_update._gMarioStates = false
  /\ Pos.eqb id object_list_processor._gObjectPool = false.
Proof.
  intros id Hin. unfold aud_ls_ids in Hin. cbn [In] in Hin.
  repeat (destruct Hin as [<- | Hin]; [ vm_compute; auto | ]). destruct Hin.
Qed.

(* the globals lvl_w reads: lvl_ids, cam_ids and gMarioAnimsBuf (whose
   buffer pointer cam_w's Camera is apart from).  A footprint that names
   none of them keeps lvl_w *)
Definition cam_rd_ids : list ident := cam_ids ++ [mario._gMarioAnimsBuf].
Definition lvl_rd_ids : list ident := lvl_ids ++ cam_rd_ids ++ aud_ls_ids.

(* a block lvl_w reads is one of those globals', or no global's (the Camera) *)
Lemma lvl_rd_cases : forall (G : genv) m b, lvl_w G m ->
  lw_blk G m b \/ Genv.find_symbol G mario._gMarioAnimsBuf = Some b ->
  (exists id, In id lvl_rd_ids /\ Genv.find_symbol G id = Some b)
  \/ (forall id, Genv.find_symbol G id <> Some b).
Proof.
  intros G m b LW [Hb | Hb].
  - destruct (lw_blk_cases G m b LW Hb) as [(id & Hin & Hs) | [(id & Hin & Hs) | [(id & Hin & Hs) | (Pg & _)]]].
    + left. exists id. split; [ unfold lvl_rd_ids; apply in_or_app; left; exact Hin | exact Hs ].
    + left. exists id. split; [ unfold lvl_rd_ids, cam_rd_ids; apply in_or_app; right; apply in_or_app; left;
                                apply in_or_app; left; exact Hin | exact Hs ].
    + left. exists id. split; [ unfold lvl_rd_ids; apply in_or_app; right; apply in_or_app; right; exact Hin | exact Hs ].
    + right. intros id Hs. pose proof (Genv.genv_symb_range _ _ Hs) as R. unfold Ple, Plt in *. lia.
  - left. exists mario._gMarioAnimsBuf. split; [ | exact Hb ].
    unfold lvl_rd_ids, cam_rd_ids; apply in_or_app; right; apply in_or_app; left; apply in_or_app; right; left; reflexivity.
Qed.

(* ... so it is no other global's block *)
Lemma lvl_rd_not_sym : forall (G : genv) m b id x, lvl_w G m ->
  lw_blk G m b \/ Genv.find_symbol G mario._gMarioAnimsBuf = Some b ->
  Genv.find_symbol G id = Some x -> existsb (Pos.eqb id) lvl_rd_ids = false -> b <> x.
Proof.
  intros G m b id x LW Hb Hs Hn ->.
  destruct (lvl_rd_cases G m x LW Hb) as [(id' & Hin & Hs') | NG]; [ | exact (NG id Hs) ].
  assert (E : id' = id) by (eapply Genv.genv_vars_inj; [ exact Hs' | exact Hs ]). subst id'.
  assert (Y : existsb (Pos.eqb id) lvl_rd_ids = true)
    by (apply existsb_exists; exists id; split; [ exact Hin | apply Pos.eqb_refl ]).
  congruence.
Qed.

(* ... nor a global of a list that avoids them *)
Lemma lvl_rd_not_in : forall (G : genv) m b (Xs : list ident), lvl_w G m ->
  (forall id, In id Xs -> existsb (Pos.eqb id) lvl_rd_ids = false) ->
  lw_blk G m b \/ Genv.find_symbol G mario._gMarioAnimsBuf = Some b ->
  ~ exists id, In id Xs /\ Genv.find_symbol G id = Some b.
Proof.
  intros G m b Xs LW HX Hb (id & Hin & Hs).
  exact (lvl_rd_not_sym G m b id b LW Hb Hs (HX id Hin) eq_refl).
Qed.

(* the camera blocks (cam_ids' and the Camera) are no global's of a list
   that avoids cam_rd_ids *)
Lemma cam_not_in : forall (G : genv) m b (Xs : list ident), lvl_w G m ->
  (forall id, In id Xs -> existsb (Pos.eqb id) cam_rd_ids = false) ->
  cam_sym G b \/ (exists co, cam_cb G m b co) \/ Genv.find_symbol G mario._gMarioAnimsBuf = Some b ->
  ~ exists id, In id Xs /\ Genv.find_symbol G id = Some b.
Proof.
  intros G m b Xs LW HX Hb (id & Hin & Hs).
  assert (C : (exists id', In id' cam_rd_ids /\ Genv.find_symbol G id' = Some b)
              \/ forall id', Genv.find_symbol G id' <> Some b).
  { destruct Hb as [(id' & Hi & Hs') | [(co & Hc) | Hs']].
    - left. exists id'. split; [ unfold cam_rd_ids; apply in_or_app; left; exact Hi | exact Hs' ].
    - destruct Hc as (ga & bad & o & Sg & Lg & Lc).
      destruct (cam_w_cb G m (lvl_w_cam G m LW) ga bad o Sg Lg) as (cb & co' & Lc' & Pg & _).
      rewrite Lc in Lc'. injection Lc' as <- <-.
      right. intros id' Hs'. pose proof (Genv.genv_symb_range _ _ Hs') as R. unfold Ple, Plt in *. lia.
    - left. exists mario._gMarioAnimsBuf. split; [ unfold cam_rd_ids; apply in_or_app; right; left; reflexivity | exact Hs' ]. }
  destruct C as [(id' & Hin' & Hs') | NG]; [ | exact (NG id Hs) ].
  assert (E : id' = id) by (eapply Genv.genv_vars_inj; [ exact Hs' | exact Hs ]). subst id'.
  pose proof (HX id Hin) as N.
  assert (Y : existsb (Pos.eqb id) cam_rd_ids = true)
    by (apply existsb_exists; exists id; split; [ exact Hin' | apply Pos.eqb_refl ]).
  congruence.
Qed.

Lemma cam_sym_of : forall (G : genv) id b, In id cam_ids -> Genv.find_symbol G id = Some b -> cam_sym G b.
Proof. intros G id b Hin Hs. exists id. split; [ exact Hin | exact Hs ]. Qed.

Ltac cam_in := unfold cam_ids, aud_ls_ids; cbn [In app]; auto 20.

(* cam_cb along unchanged gCurrentArea / gAreaData cells *)
Lemma cam_cb_unch : forall (G : genv) m m' cb co,
  (forall ga, Genv.find_symbol G level_update._gCurrentArea = Some ga ->
     Mem.load Mint32 m' ga 0 = Mem.load Mint32 m ga 0) ->
  (forall b ch z, Genv.find_symbol G area._gAreaData = Some b -> Mem.load ch m' b z = Mem.load ch m b z) ->
  area_w G m -> cam_cb G m cb co -> cam_cb G m' cb co.
Proof.
  intros G m m' cb co UG U AW (ga & bad & o & Sg & Lg & Lc).
  destruct (AW ga Sg) as (bad' & o' & Sad & Lg').
  rewrite Lg in Lg'. injection Lg' as <- <-.
  exists ga, bad, o. split; [ exact Sg | split ].
  - rewrite (UG ga Sg). exact Lg.
  - rewrite (U bad Mint32 _ Sad). exact Lc.
Qed.

(* cam_w reads gCurrentArea's cell, the camera blocks and gMarioAnimsBuf's
   two pool pointers (ab_same).  sObjectCutscene may change (act_reading_sign's
   trigger_cutscene_dialog stores CUTSCENE_READ_MESSAGE, 171): cut_w after *)
Lemma cam_w_unch_x : forall (G : genv) m m',
  (forall ga, Genv.find_symbol G level_update._gCurrentArea = Some ga ->
     Mem.load Mint32 m' ga 0 = Mem.load Mint32 m ga 0) ->
  (forall id b ch z, In id cam_ids -> Pos.eqb id camera._sObjectCutscene = false ->
     Genv.find_symbol G id = Some b -> Mem.load ch m' b z = Mem.load ch m b z) ->
  (* of the Camera only its cutscene cell is read (its block may hold the
     animation buffer) *)
  (forall cb co, cam_cb G m cb co ->
     Mem.load Mint8unsigned m' cb (Ptrofs.unsigned co + 48) = Mem.load Mint8unsigned m cb (Ptrofs.unsigned co + 48)) ->
  ab_same G m m' ->
  cut_w G m' -> area_w G m -> cam_w G m -> cam_w G m'.
Proof.
  intros G m m' UG US UC UA CT AW (_ & C2 & (P1 & P2 & P3) & BS).
  split; [ | split; [ | split ] ].
  - exact CT.
  - intros ga bad o Sg Lg.
    rewrite (UG ga Sg) in Lg.
    destruct (AW ga Sg) as (bad' & o' & Sad & Lg').
    rewrite Lg in Lg'. injection Lg' as <- <-.
    destruct (C2 ga bad o Sg Lg) as (cb & co & Lc & Pg & Ab & (n & Ln & Cn) & Sz & R3 & RS & TB).
    exists cb, co.
    split; [ rewrite (US area._gAreaData bad Mint32 _ ltac:(cam_in) eq_refl Sad); exact Lc | ].
    split; [ exact Pg | ].
    split; [ intros ab bt ot Sa La; rewrite (UA ab Sa 8 (or_intror eq_refl)) in La; exact (Ab ab bt ot Sa La) | ].
    split; [ | split; [ exact Sz | split; [ | split ] ] ].
    + exists n. split; [ | exact Cn ].
      rewrite (UC cb co (ex_intro _ ga (ex_intro _ bad (ex_intro _ o (conj Sg (conj Lg Lc)))))).
      exact Ln.
    + intros id k bs bp op Hin Hs Hl.
      assert (Hid : In id cam_ids /\ Pos.eqb id camera._sObjectCutscene = false).
      { unfold cam_pools in Hin. cbn [In] in Hin.
        destruct Hin as [E | [E | []]]; injection E as <- _; (split; [cam_in | reflexivity]). }
      rewrite (US _ bs Mint32 0 (proj1 Hid) (proj2 Hid) Hs) in Hl.
      exact (R3 id k bs bp op Hin Hs Hl).
    + intros bs bp op Hs Hl.
      rewrite (US surface_load._sSurfaceNodePool bs Mint32 0 ltac:(cam_in) eq_refl Hs) in Hl.
      exact (RS bs bp op Hs Hl).
    + intros ab bt ot Sa La. rewrite (UA ab Sa 0 (or_introl eq_refl)) in La. exact (TB ab bt ot Sa La).
  - split; [ | split ].
    + intros b Hs bb oo Hl.
      rewrite (US camera._gCamera b Mint32 0 ltac:(cam_in) eq_refl Hs) in Hl.
      exact (cam_cb_unch G m m' bb oo UG (fun b0 ch0 z0 H0 => US area._gAreaData b0 ch0 z0 ltac:(cam_in) eq_refl H0) AW (P1 b Hs bb oo Hl)).
    + intros x b Hx Hs bb oo Hl.
      assert (Hid : In x cam_ids /\ Pos.eqb x camera._sObjectCutscene = false)
        by (cbn [In] in Hx; destruct Hx as [<- | [<- | []]]; (split; [cam_in | reflexivity])).
      rewrite (US _ b Mint32 0 (proj1 Hid) (proj2 Hid) Hs) in Hl.
      exact (P2 x b Hx Hs bb oo Hl).
    + intros b Hs bb oo.
      rewrite (US camera._gSecondCameraFocus b Mint32 0 ltac:(cam_in) eq_refl Hs).
      exact (P3 b Hs bb oo).
  - intros ab z n b o Sa Hin La. rewrite (UA ab Sa z (ab_ptrs_z z n Hin)) in La.
    destruct (BS ab z n b o Sa Hin La) as (B1 & B2). split.
    + intros bs bp op Hs Hl.
      rewrite (US surface_load._sSurfaceNodePool bs Mint32 0 ltac:(cam_in) eq_refl Hs) in Hl.
      exact (B1 bs bp op Hs Hl).
    + intros id k bs bp op J Hs Hl.
      assert (Hid : In id cam_ids /\ Pos.eqb id camera._sObjectCutscene = false).
      { unfold cam_pools in J. cbn [In] in J.
        destruct J as [E | [E | []]]; injection E as <- _; (split; [cam_in | reflexivity]). }
      rewrite (US _ bs Mint32 0 (proj1 Hid) (proj2 Hid) Hs) in Hl.
      exact (B2 id k bs bp op J Hs Hl).
Qed.

Lemma cam_w_unch_c : forall (G : genv) m m',
  (forall ga, Genv.find_symbol G level_update._gCurrentArea = Some ga ->
     Mem.load Mint32 m' ga 0 = Mem.load Mint32 m ga 0) ->
  (forall b ch z, cam_sym G b -> Mem.load ch m' b z = Mem.load ch m b z) ->
  (forall cb co, cam_cb G m cb co ->
     Mem.load Mint8unsigned m' cb (Ptrofs.unsigned co + 48) = Mem.load Mint8unsigned m cb (Ptrofs.unsigned co + 48)) ->
  ab_same G m m' ->
  area_w G m -> cam_w G m -> cam_w G m'.
Proof.
  intros G m m' UG US UC UA AW CMW. apply (cam_w_unch_x G m m' UG); [ | exact UC | exact UA | | exact AW | exact CMW ].
  - intros id b ch z Hin _ Hs. exact (US b ch z (cam_sym_of G id b Hin Hs)).
  - intros b Hs. rewrite (US b Mint8unsigned 0 (cam_sym_of G camera._sObjectCutscene b ltac:(cam_in) Hs)).
    exact (proj1 CMW b Hs).
Qed.

Lemma cam_w_unch : forall (G : genv) m m',
  (forall ga, Genv.find_symbol G level_update._gCurrentArea = Some ga ->
     Mem.load Mint32 m' ga 0 = Mem.load Mint32 m ga 0) ->
  (forall b ch z, cam_sym G b \/ (exists co, cam_cb G m b co) -> Mem.load ch m' b z = Mem.load ch m b z) ->
  ab_same G m m' ->
  area_w G m -> cam_w G m -> cam_w G m'.
Proof.
  intros G m m' UG U UA. apply (cam_w_unch_c G m m' UG); [ | | exact UA ].
  - intros b ch z Hb. exact (U b ch z (or_introl Hb)).
  - intros cb co Hc. exact (U cb _ _ (or_intror (ex_intro _ co Hc))).
Qed.

(* lvl_w reads only the lw_blk blocks (the lvl_ids globals, cam_ids and
   the area's Camera) and gMarioAnimsBuf's buffer pointer *)
(* a global outside aud_ls_ids is no audio block *)
Lemma not_aud_sym : forall (G : genv) id b, Genv.find_symbol G id = Some b ->
  existsb (Pos.eqb id) aud_ls_ids = false -> ~ ablk G aud_ls_ids b.
Proof.
  intros G id b Hs N (g & Hg & Hs').
  assert (E : g = id) by (eapply Genv.genv_vars_inj; [ exact Hs' | exact Hs ]). subst g.
  assert (Y : existsb (Pos.eqb id) aud_ls_ids = true)
    by (apply existsb_exists; exists id; split; [ exact Hg | apply Pos.eqb_refl ]).
  congruence.
Qed.

Lemma lvl_ids_not_aud : forall id, In id lvl_ids -> existsb (Pos.eqb id) aud_ls_ids = false.
Proof.
  intros id Hin. unfold lvl_ids in Hin. cbn [In] in Hin.
  repeat (destruct Hin as [<- | Hin]; [ vm_compute; reflexivity | ]). destruct Hin.
Qed.

Lemma cam_ids_not_aud : forall id, In id cam_ids -> existsb (Pos.eqb id) aud_ls_ids = false.
Proof.
  intros id Hin. unfold cam_ids in Hin. cbn [In] in Hin.
  repeat (destruct Hin as [<- | Hin]; [ vm_compute; reflexivity | ]). destruct Hin.
Qed.

(* lvl_w through a step that may change the audio blocks, given aud_w after
   (the cap music's load_sequence: AudioInv.ls_frame_ai gives it) *)
Lemma lvl_w_unch_c : forall (G : genv) m m',
  (forall b ch z, lvl_sym G b \/ cam_sym G b -> ~ ablk G aud_ls_ids b -> Mem.load ch m' b z = Mem.load ch m b z) ->
  (forall cb co, cam_cb G m cb co ->
     Mem.load Mint8unsigned m' cb (Ptrofs.unsigned co + 48) = Mem.load Mint8unsigned m cb (Ptrofs.unsigned co + 48)) ->
  ab_same G m m' ->
  aud_w G m' -> lvl_w G m -> lvl_w G m'.
Proof.
  intros G m m' U0 UC UA AD' ((L1 & LC) & L2 & (W1 & W2 & W3 & W4 & W5) & CW & AW & EW & CMW & _ & TW).
  assert (CM' : cam_w G m').
  { apply (cam_w_unch_c G m m'); [ | | exact UC | exact UA | exact AW | exact CMW ].
    - intros ga Sg. apply U0.
      + left. apply (lvl_sym_of G level_update._gCurrentArea ga); [ | exact Sg ].
        unfold lvl_ids; cbn [In]; auto 20.
      + apply (not_aud_sym G _ ga Sg). vm_compute. reflexivity.
    - intros b ch z Hb. apply U0; [ right; exact Hb | ].
      destruct Hb as (id & Hin & Hs). exact (not_aud_sym G id b Hs (cam_ids_not_aud id Hin)). }
  assert (U' : forall id b, Genv.find_symbol G id = Some b -> In id lvl_ids -> forall ch z,
             Mem.load ch m' b z = Mem.load ch m b z)
    by (intros id b Hs Hin ch z;
        exact (U0 b ch z (or_introl (lvl_sym_of G id b Hin Hs)) (not_aud_sym G id b Hs (lvl_ids_not_aud id Hin)))).
  assert (TW' : TABS G m').
  { apply (tabs_keep G m m'); [ | exact TW ]. intros b ch z (t & Ht & Hs).
    pose proof (tab_cam_ids t Ht) as Hin.
    exact (U0 b ch z (or_intror (cam_sym_of G t b Hin Hs)) (not_aud_sym G t b Hs (cam_ids_not_aud t Hin))). }
  clear CMW TW.
  split; [| split; [| split; [| split]]].
  - split.
    + intros b Hs. rewrite (U' _ b Hs ltac:(unfold lvl_ids; cbn [In]; auto 20)). exact (L1 b Hs).
    + intros b Hs. rewrite (U' _ b Hs ltac:(unfold lvl_ids; cbn [In]; auto 20)). exact (LC b Hs).
  - intros b Hs. rewrite (U' _ b Hs ltac:(unfold lvl_ids; cbn [In]; auto 20)). exact (L2 b Hs).
  - split; [| split; [| split; [| split]]].
    + intros bp bw Hp Hw. rewrite (U' _ bp Hp ltac:(unfold lvl_ids; cbn [In]; auto 20)), (U' _ bw Hw ltac:(unfold lvl_ids; cbn [In]; auto 20)).
      exact (W1 bp bw Hp Hw).
    + intros b Hs. rewrite (U' _ b Hs ltac:(unfold lvl_ids; cbn [In]; auto 20)). exact (W2 b Hs).
    + intros b Hs. rewrite (U' _ b Hs ltac:(unfold lvl_ids; cbn [In]; auto 20)). exact (W3 b Hs).
    + intros bo bs Ho Hs. rewrite (U' _ bo Ho ltac:(unfold lvl_ids; cbn [In]; auto 20)), (U' _ bs Hs ltac:(unfold lvl_ids; cbn [In]; auto 20)).
      exact (W4 bo bs Ho Hs).
    + intros bo Ho. rewrite (U' _ bo Ho ltac:(unfold lvl_ids; cbn [In]; auto 20)). exact (W5 bo Ho).
  - intros bc bp Sc Sp.
    destruct (CW bc bp Sc Sp) as (L24 & B16 & PA & P1 & P3 & DM & MX).
    pose proof (U' _ bc Sc ltac:(unfold lvl_ids; cbn [In]; auto 20)) as Kc.
    pose proof (U' _ bp Sp ltac:(unfold lvl_ids; cbn [In]; auto 20)) as Kp.
    split; [intros j Hj; rewrite !Kc; exact (L24 j Hj) |].
    split; [intros z Hz; rewrite Kc; exact (B16 z Hz) |].
    split; [intros k' n Hk' Hl; rewrite Kp in Hl; exact (PA k' n Hk' Hl) |].
    split; [intros b1 S1; rewrite (U' _ b1 S1 ltac:(unfold lvl_ids; cbn [In]; auto 20)); exact (P1 b1 S1) |].
    split; [intros b3 S3; rewrite (U' _ b3 S3 ltac:(unfold lvl_ids; cbn [In]; auto 20)); exact (P3 b3 S3) |].
    split; [intros bd Sd; rewrite (U' _ bd Sd ltac:(unfold lvl_ids; cbn [In]; auto 20)); exact (DM bd Sd) |].
    intros bx Sx; rewrite (U' _ bx Sx ltac:(unfold lvl_ids; cbn [In]; auto 20)); exact (MX bx Sx).
  - split; [ | split; [ split | exact (conj CM' (conj AD' TW')) ] ].
    + intros ga Sa. rewrite (U' _ ga Sa ltac:(unfold lvl_ids; cbn [In]; auto 20)). exact (AW ga Sa).
    + intros be Se. rewrite (U' _ be Se ltac:(unfold lvl_ids; cbn [In]; auto 20)). exact (proj1 EW be Se).
    + intros be Se. rewrite (U' _ be Se ltac:(unfold lvl_ids; cbn [In]; auto 20)). exact (proj2 EW be Se).
Qed.

Lemma lvl_w_unch_na : forall (G : genv) m m',
  (forall b ch z, lw_blk G m b -> ~ ablk G aud_ls_ids b -> Mem.load ch m' b z = Mem.load ch m b z) ->
  ab_same G m m' ->
  aud_w G m' -> lvl_w G m -> lvl_w G m'.
Proof.
  intros G m m' U0 UA AD' LW. apply (lvl_w_unch_c G m m'); [ | | exact UA | exact AD' | exact LW ].
  - intros b ch z Hb. apply U0. destruct Hb as [Hb | Hb]; [ left; exact Hb | right; left; exact Hb ].
  - intros cb co Hb. apply U0; [ right; right; left; exists co; exact Hb | ].
    destruct Hb as (ga & bad & o & Sg & Lg & Lc).
    destruct (cam_w_cb G m (lvl_w_cam G m LW) ga bad o Sg Lg) as (cb' & co' & Lc' & Pg & _).
    rewrite Lc in Lc'. injection Lc' as <- <-.
    intros (g & _ & Hs). pose proof (Genv.genv_symb_range _ _ Hs) as R. unfold Ple, Plt in *. lia.
Qed.

Lemma lvl_w_unch : forall (G : genv) m m',
  (forall b ch z, lw_blk G m b -> Mem.load ch m' b z = Mem.load ch m b z) ->
  ab_same G m m' ->
  lvl_w G m -> lvl_w G m'.
Proof.
  intros G m m' U UA LW.
  apply (lvl_w_unch_na G m m'); [ intros b ch z Hb _; exact (U b ch z Hb) | exact UA | | exact LW ].
  apply (aud_w_unch G m m'); [ | exact (lvl_w_aud G m LW) ].
  intros b ch z Hb. apply U. right. right. right. exact Hb.
Qed.

(* ---- the level cells and the frame world's regions ---- *)
(* the lvl_ids globals are none of ffw's regions (given they are not
   Mario's state block: AnimKeep.lvl_ne_bm) *)
Lemma ffw_lvl_not_rl : forall (G : genv) bm m d b, ffw_facts G bm m d ->
  (forall b', lvl_sym G b' -> b' <> bm) -> lvl_sym G b -> ~ rblk (ff_rl_of bm d) b.
Proof.
  intros G bm m d b F Hne Hs.
  pose proof (ff_D4 _ _ _ _ F b (or_intror (or_intror Hs))) as (No & Nt).
  pose proof (lvl_sym_ids G b Hs) as (id & Hin & Hb).
  apply (ffw_rl_not_sym G bm m d id b F Hb); [| exact (Hne b Hs) | exact No | exact Nt].
  unfold lvl_ids in Hin. cbn [In] in Hin.
  repeat (destruct Hin as [<- | Hin]; [reflexivity |]). destruct Hin.
Qed.

(* a frame that keeps every cell off ffw's regions, and the animation
   buffer's pointer, keeps lvl_w.  The camera globals are no region (not
   ffw_reg_ids, the globals and its bytes are off the buffer's (cam_w) *)
Theorem lvl_w_keep_rl : forall (G : genv) bm m m' d, ffw_facts G bm m d ->
  (forall b, lvl_sym G b -> b <> bm) ->
  Genv.find_symbol G level_update._gMarioStates = Some bm ->
  (forall id b, Genv.find_symbol G id = Some b -> b <> fw_bt d) ->
  Ple (Genv.genv_next G) (Mem.nextblock m) ->
  keepR (ff_rl_of bm d) m m' ->
  ab_same G m m' ->
  lvl_w G m -> lvl_w G m'.
Proof.
  intros G bm m m' d F Hne Hbm Hbt Hgn OFF K8 LW.
  pose proof (ff_S5 _ _ _ _ F) as S5. pose proof (ff_Lb _ _ _ _ F) as Lb.
  pose proof (ff_Spool _ _ _ _ F) as Sp.
  assert (GD : forall id1 id2 b1 b2, Genv.find_symbol G id1 = Some b1 -> Genv.find_symbol G id2 = Some b2 ->
                 Pos.eqb id1 id2 = false -> b1 <> b2).
  { intros id1 id2 b1 b2 H1 H2 E. apply (Genv.global_addresses_distinct G (id1 := id1) (id2 := id2)); [ | exact H1 | exact H2 ].
    intros ->. rewrite Pos.eqb_refl in E. discriminate E. }
  assert (GK : forall id b ch z, Genv.find_symbol G id = Some b -> ~ rblk (ff_rl_of bm d) b ->
                 Mem.load ch m' b z = Mem.load ch m b z).
  { intros id b ch z Hs NR. apply OFF; [ | exact (roff_nblk _ _ _ _ NR) ].
    exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hs) Hgn). }
  assert (NS : forall id b, Genv.find_symbol G id = Some b ->
                 existsb (Pos.eqb id) ffw_reg_ids = false /\ Pos.eqb id level_update._gMarioStates = false
                 /\ Pos.eqb id object_list_processor._gObjectPool = false -> ~ rblk (ff_rl_of bm d) b).
  { intros id b Hs (E1 & E2 & E3).
    exact (ffw_rl_not_sym G bm m d _ b F Hs E1 (GD _ _ _ _ Hs Hbm E2) (GD _ _ _ _ Hs Sp E3) (Hbt _ _ Hs)). }
  apply (lvl_w_unch_c G m m');
    [ | | exact K8 | | exact LW ].
  - intros b ch z [Hs | Hs] _.
    + pose proof (lvl_sym_ids _ _ Hs) as (id & _ & Hs').
      exact (GK id b ch z Hs' (ffw_lvl_not_rl G bm m d b F Hne Hs)).
    + destruct Hs as (id & Hin & Hs'). exact (GK id b ch z Hs' (NS id b Hs' (cam_ids_ok id Hin))).
  - intros cb co (ga & bad & o & Sg & Lg & Lc).
    destruct (cam_w_cb G m (lvl_w_cam G m LW) ga bad o Sg Lg) as (cb' & co' & Lc' & Pg & Ab & (n & Ln & _) & _).
    rewrite Lc in Lc'. injection Lc' as <- <-.
    assert (NG : forall id, Genv.find_symbol G id <> Some cb).
    { intros id Hs. pose proof (Genv.genv_symb_range _ _ Hs) as R. unfold Ple, Plt in *. lia. }
    apply OFF.
    + apply Mem.load_valid_access in Ln.
      exact (Mem.valid_access_valid_block _ _ _ _ (Mem.valid_access_implies _ _ _ _ _ _ Ln (perm_any_N _))).
    + apply (ffw_roff_of G bm m d cb _ _ F).
      * intros ->. exact (NG _ Hbm).
      * intros ->. exact (NG _ Sp).
      * destruct (Ab _ _ _ S5 Lb) as [E | R]; [ left; intros X; exact (E (eq_sym X)) | right ].
        unfold CAM_SZ in R. cbn [size_chunk]. lia.
      * intros id _. exact (NG id).
  - apply (aud_w_unch G m m'); [ | exact (lvl_w_aud G m LW) ].
    intros b ch z (id & Hin & Hs'). exact (GK id b ch z Hs' (NS id b Hs' (aud_ids_ok id Hin))).
Qed.

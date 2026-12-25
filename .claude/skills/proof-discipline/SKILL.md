---
name: proof-discipline
description: Checklist for proof work in this repo. Use before committing Rocq/Coq changes, and before adding a Definition/Lemma/Hypothesis to the spine. Progress means the capstone says more about the REAL SM64 program; a green build, axiom-cleanliness or a new disconnected lemma is not progress. Covers the audit script, the tethering test, phantom-forall rows, and statement fidelity.
---

# Proof discipline

## The one question

> Is the capstone now closer to a **true** statement about the **real** SM64
> program than it was before?

Green builds, axiom-cleanliness and new true lemmas are the floor. They are not the
goal. The failure this skill exists for is a session of clean, `Qed`'d work that is
disconnected from the real theorem: lemmas about placeholders, or a definition that
doesn't mean what its name says. This happened here once: four green, axiom-clean commits,
all in `Unwired/`, and the theorem moved nowhere. See
[*Did you prove what you think you proved?*](https://leanprover-community.github.io/did_you_prove_it.html).

## Where the bottom line is (keep this current)

- **FOUND 2026-11-25; the table half REPAIRED 2026-11-29: the `mario_process_interactions` row
  ranged over phantom handler tables** (`NaSplit.na_open`, track 2). The real loop calls whatever
  handler it loads from `sInteractionHandlers`, a writable global. GOAL 1's MWF R9 said only that
  a loaded handler pointer is one of the 29 `interact_*` functions, so the row allowed
  entry 0 = {COIN, `&interact_star_or_key`}: a red coin sets a star-grab action outside R_noA.
  REPAIRED: R9 now pins every 4-byte cell of the table to its boot value (`MWFReal.itab_val`, from the generated
  init data; accessor `mwf_real_itab_cell`). It is proved at boot (`BootMWF`) and kept by the
  transfer's existing table-block load preservation, so no caller changed and no assumption was
  added. The course half REPAIRED 2026-11-29: `FfWorld.lvl_w`'s first conjunct now also pins
  `gCurrCourseNum` = 23 (`WMOTR_COURSE`; accessors `lvl_w_course`, `lvl_w_course_not_main`).
  Start: `StartSat.L_course` (the S8 store, same cell as `course_set`). Keeps: the id is in
  `lvl_ids`, so every phase's lvl_ids footprint check now covers it; all proved, none open.
  Not closed: the 100-coin-star spawn site, until a consumer lemma uses the pin. The
  `mario_process_interactions` row stays open; 6 named rows.

- **FOUND 2026-11-29: the `mario_process_interactions` row is false over `fworld` (a collided
  HIGH pole, no contact).** `coll_obj_ok` / `pole_obj_ok` allow any WMotR pole (bases up to
  4048), nothing ties a collided object to Mario's hitbox, and the real `interact_pole` checks no
  distance: grabbing a high pole puts Mario above K. **RESTATED, not repaired on the capstone:**
  the contact clause `WMotRWorld.mario_contact` (each object on Mario's collided list passed
  `detect_object_hitbox_overlap`'s two binary32 height tests, `obj_contact`) is PROVED after the
  real `detect_object_collisions` (`CollWalk.detect_contact`) and boot-checked vacuously
  (`StartSat.contact11`: the list is empty). The payoff is PROVED with Mario's hitbox
  (`mario_hb`) as a hypothesis: contact ⇒ the pole is the low one, y ∈ [-2900, -1919]
  (`WMotRWorld.PoleContact.contact_pole_low` / `contact_pole_window` / `collided_pole_low`). Not claimed on
  the frame: it is false all-frame, and carrying it to Mario's update needs owner-file work (below,
  2026-11-29 contact entry). The row stays open AND false as stated; 6 named rows.

- **Entry coverage: m->input widened (2026-11-25, track 2):** `StartCarry.goal2_start_carried`
  covers every Mario field the entry never writes (any non-pointer value; since 11-25 also
  `m->input`: any u16 with 0x882 clear, `istore_keep` / `cs_input`) and 14 carried globals.
  Coverage only (no row discharged). The 0x882 constraint is what the frame-boundary invariant
  reads (ffw `ff_Ai`, MWF R1), not the game (frame 1's `update_mario_inputs` zeroes the field
  before any reader); a real entry meeting it is a castle-frame fact, unproved. Open:
  `gGlobalTimer`, castle residue vs R7, S7. `docs/wmotr-entry-census.md` §4d.

- **PROVED 2026-11-24: `mario_handle_special_floors` row** (`NaSplit.sf_row`, out of `na_open`;
  6 named rows left). `SfRow.sf_shape` walks the real body: on a WMotR floor type its only call
  is `check_death_barrier`; `SfRow.cdb_keep` gives level_trigger_warp's footprint
  (`LtwFrame.ltw_ws` + `m->invincTimer`), AudioInv (`LtwAudio`) and `warp_w`. `HoleX` now lets a
  hole name the two delayed-warp cells (caller supplies `warp_w`) and excludes bytes 38..39 of
  Mario. No trust added. Covers a NULL floor since the RESTATED entry below (`sf_shape`'s NULL
  branch: the real `m->floor != NULL` test is false and the body does nothing).

- **RESTATED 2026-11-24 (was FOUND 2026-11-15): the NULL-floor repair (B'') now reaches the seg
  rows.** `wmotr_world`'s floor clause is `surface_ok` (NULL or a typed WMotR surface), not
  `surface_nonnull_ok`, so `fworld m /\ floor_null bm m` is satisfiable and the umi row's post
  `floor_null \/ fresh` really allows the double-miss NULL floor. Readers that need a pointer take
  it from the pre they already have (`fresh` / `fresh_at` / the rows' `wblk` floor):
  `ProRows.ccairc_row`, the six `*Row.v` start facts. `SfRow.sf_shape` and the level flank's
  `floor_safe` (instant / painting warp) gained real NULL branches (both guards test NULL).
  One reader has no such pre: `FrameSplit.guard_mem` (the post-loop wind guards,
  `m->floor->type == 44 / 56`); it now takes the pointer from Clight's own dereference of
  `m->floor` (a NULL there has no Clight run; the real code reaches it only past the
  `floor == NULL` return). No new premise, no trust row.

- **GOAL 1 over the whole frame** (2026-10-26, skeleton): `NoAImpliesNoFly/NoAImpliesNoFlyFrame.v`,
  `noA_never_flying_frame_linked12`: the step is GOAL 2's real `frame_step`; open rows = GOAL 2's
  capstone rows (shared invariant: the level slices' mem_ok carries read PhiW). The header lists
  what GOAL 1 needs from each row; the key one is `Hobj_step_*` (no object sets Mario's action
  into T; objects reach it only via `set_mario_npc_dialog`, MACHINE-CHECKED by
  `ActWriterCensus.census_value` over the objects + camera closure; its indirect edges are the
  real ones by `FnPtrCensus`, every function address of the link enters at exactly its type,
  TRUST 3.2 REPAIRED up to out-of-bounds table reads; those are census-checked by
  `ActIdxCensus` (every oAction write in range: ow_act's carry certificate) and `CamIdxCensus`
  (camera mode / trigger / cutscene indices), closed for WMotR by `CamCutCensus` (path guards,
  level-dead arms, the cutscene-switch carry; left: the GEO_CAMERA mode, a TRUST 3.2 line);
  BehaviorCmdTable by ow_vm). TRUST 0.5. The split
  is DONE (2026-10-26, `ObjStepSplit`: `Hobj_step_act_*` = "keeps action ∉ T", the rest rows
  assume it); prove the act rows from the census + the step's footprint; then a GOAL-1 world
  invariant without the height budget (after Hseg's B-xz chunk).
- **GOAL 1** (no-A ⇒ no-fly): `NoAImpliesNoFly/NoAImpliesNoFlyTwelve.v`,
  `noA_no_spawn_never_flying_linked12`. The step is one real `execute_mario_action` over
  any link of the 14 TUs (the 12 Mario TUs + `surface_collision` + `math_util`, since
  2026-10-17). The open surface is its `Hypothesis` rows (17 as of 2026-10-21, counting
  the structural pins; GOAL 2's `HeightLinked12` section has 23; external-call and boundary rows,
  see `docs/TRUST.md` §4). The collision rows
  (`SurfaceBodies.v`) and the math_util rows (`MathBodies.v`) are lemmas, and so is
  `Hscp_mtxf_real` since 2026-10-21 (`MtxfBody.v`). Because `vec3f_normalize` reloads its
  `dest` after `sqrtf`, the capstone takes the FPU floor `Hsq : sqrtf_spec` (TRUST 3.5) in its place.
  The two animation rows `Hgeo_real` / `Hocp_rai_real` are lemmas since 2026-10-20
  (`GraphNodeBodies.v`; `graph_node.c` is the 19th TU): their real bodies store only through a
  pointer parameter that the gate pins NULL / puts in a caller stack local.
  `Hcp_savefile_real` is a lemma since 2026-10-21 (`SaveFileBody.v`; `save_file.c` and
  `buffers.c` are TUs 20 and 21): every store lands in `gSaveBuffer` / `gSaveFileModified`,
  both stored globals (TRUST 4.1).
  The three arg0-gated object-helper rows `Hcsp_omfd_real` / `Hcsp_scale_real` /
  `Hcsp_osh_real` are lemmas since 2026-10-21 (`ObjHelpersBodies.v`; `object_helpers.c` is
  the 22nd TU): every store goes through the SafeB `obj`, and the two pointer stores hold
  `gCurrentObject`'s (SafeB) value or `segmented_to_virtual(arg1)`.
  Since 2026-10-21 `segmented_to_virtual` / `virtual_to_segmented` are the decomp's
  `NO_SEGMENTED_MEMORY` identity (`memory.c` only, `-DPROOF_MEMORY_C=1` + `proof_n64.h`; TRUST
  2.2 register, tethered). Before, they had NO execution on any pointer. Since 2026-10-22
  `VIRTUAL_TO_PHYSICAL` / `PHYSICAL_TO_VIRTUAL` are that identity too (all game TUs): mixing the
  N64 V2P with the identity s2v had left every anim-sample read out of bounds (a vacuity). FOUND FALSE then:
  `Hcsp_osh_real` for any arg1 (`heldBehavior` lands in `curBhvCommand`, R7). Restated:
  `OutParamSurface.cs_gate` also gates osh's arg1 to `bhv_held_syms`; walkers check it
  (`held_arg_chk`, the bhv symbols listed in xids). Since 2026-10-21 `data/behavior_data.c` is
  linked (30th TU, data only; every `bhv*` declaration completed to the definer's length and
  readonly bit by a 2.4 RULE in `pipeline/clightgen.sh`), so bhv compares and script reads have
  executions. `PoleControl.noA_pole_frames_run` RUNS no-A pole frames through all four
  `mario_actions_automatic.c` compares; `SpawnTypeRun.spawn_type_runs` runs `get_mario_spawn_type`
  (0x12). FOUND: every `act_hold_walking` / `act_hold_idle` frame had NO execution before (its first
  statement is a bhv compare); no row became false. Still stuck: `interaction.c:881,889`
  (warp-pipe collision data, unlinked).
  Spawn pair (`Hcp_spawn_real` / `Hcp_soawr_real`) are lemmas since 2026-10-21
  (`SpawnBodies.v`; `spawn_object.c` is the 31st TU, the whole create/allocate/unload/
  geo_obj_init tree walked). FOUND FALSE: their any-argument forms (`parent` / `behavior` land in
  a SafeB pool object, R7), and `spawn_obj_at_mario_rel_yaw`'s. Restated all-argument gated
  (`call_pres_ext_sg`; engine cs class via `spawn_gate_chk`; `call_pres_ext_sob`); every walker
  checks its real sites (`CensusV2.spawn_args_ok`; `gCurrentObject` joined the cutscene gobj seeds,
  `generate_yellow_sparkles` is a hybrid walk). (`Hsss`, the labeled audio premise for
  `stop_sounds_from_source`, is gone since the 2026-10-23 audio link: its real body is walked.)
  The two any-argument list rows shrank on 2026-10-21 (`ObjExtBodies.v`): the seven linked
  save_file.c / `bhv_spawn_star_no_level_exit` entries leave `obj_ext_open2_ids` and the time-stop
  pair leaves `cut_ext_open2_ids` (`Hpres_cut_ext_open2`); their writes needed six more stored
  globals (TRUST 4.1). `save_file_do_save` is a lemma since 2026-10-21
  (`SaveDoSaveBody.Hpx_sfds`, wired in `cut_ext_open_of2`): six libultra TUs linked (recipe
  `ULTRA_CG`; 29 TUs), walked down to the widened OS / hardware floor 3.5 (`bcopy`,
  `__osSiRawStartDma`, per-queue `osRecvMesg` / `osSendMesg`, and `osSetTimer`, a coarser floor).
  FOUND: the old universal `osRecvMesg` clause was false (`gGameVblankQueue`'s buffer is linked)
  and had no NULL-cell executions; it is now per queue (`q_side`).
  The three area.c entries are lemmas since 2026-10-21 (`ObjExtBodies.Hpx_ovac` / `Hpx_ptr` /
  `Hpx_agwn`): `override_viewport_and_clip` leaves `obj_ext_open2_ids`, `play_transition` leaves
  `cut_ext_open2_ids`, and both capstones take `Hpres_warp_ext_open` (`warp_ext_open_ids`, minus
  `play_transition` / `area_get_warp_node`). No new claim: a non-pointer store into a global
  MWF does not read keeps MWF (`np_store_pres`), so `gWarpTransition` & co. did not have to join
  `stored_globals`. Still-linked any-argument entries: none (the spawn pair left `cut_ext_ids`).
  Counts: GOAL 1 15 (was 17 before the 2026-10-22 sweep, below); HeightFrame 26 incl. its 3 section rows (2026-10-21, spawn: −2 rows, +Hsss).
  2026-10-22 GOAL 1 premise sweep: FOUND FALSE `WL_exempt` (forall e: an env binding `sqrtf` to
  set_mario_action's block refutes it, `WLExempt.wl_exempt_old_refuted`; every capstone that took
  it was VACUOUS). Restated at empty_env + function-typed Evar (`CensusV2.wl_exempt_ok`) and PROVED
  for every link (`wl_exempt_linked12`): GOAL 1 17 -> 16 rows, HeightFrame -1. `CameraBodies.v`:
  `camera_approach_f32_symmetric` / `trigger_cutscene_dialog` left `cut_ext_open2_ids`;
  `sqrtf` (from `Hsq`) and `set_camera_shake_from_hit` left `obj_ext_open2_ids`, `random_float`
  (behavior_script.c, unlinked; the shake's SHAKE_SHOCK arm) joined it. `Hext_action` /
  `Hmwf_ext` are lemmas over `Hext_action_ns` / `Hmwf_ext_ns` (sqrtf excluded, from `Hsq`);
  since 2026-10-23 those are lemmas too, first over `Hext_action_ptfi` / `Hmwf_ext_ptfi`
  (`print_text_fmt_int` alone, `RestSurface.rest_external_cases`), and since the PRINT LINK
  (print.c = 42nd TU, `PrintBodies`) over nothing: the ptfi rows are gone, GOAL 1 15 -> 13,
  HeightFrame 24 -> 22. FOUND FALSE first (any-argument / any-pool body); restated with the
  `T_ptfi` gate (x, y, n not pointers) and `CensusV2.print_safe_syms` in `safe_ptr_syms`.
  `Hcsp_scm_real` DERIVED from `Hscm_body_real` (cs_gate arg0 = wgate T_scm arm; NoA from MWF):
  GOAL 1 16 -> 15, HeightFrame -1 more.
  2026-10-23 EXTERNAL-LIST CLOSURE: `Hpres_obj_ext_open2`, `Hpres_cut_ext_open2`,
  `Hpres_floors_ext_open`, `Hpres_warp_ext_open` are GONE (GOAL 1 13 -> 9, HeightFrame 20 -> 16).
  The warp list was already empty; the 7 cut + 2 obj ingame_menu / audio entries are walked
  (`MenuBodies`; FOUND FALSE: `create_dialog_box_with_var` stores its s32 arg into
  `gDialogVariable`, now a stored global); `engine/behavior_script.c` is TU 43 (`random_float`,
  `MenuBodies.Hpx_rf`) and `game/obj_behaviors.c` TU 44 (`spawn_default_star`, `SpawnStarBody`;
  `bhvStarSpawnCoordinates` joined `spawn_bhv_syms`, `sb_gs` gained `gCurrentObject` + it).
  `Hscm_body_real` PROVED 2026-10-23 (`CameraModeBody.v`, class walker over 60 real bodies in
  camera.c / math_util.c / surface_collision.c + play_sound + sqrtf; the WRITABLE
  `sModeTransitions` indirect call is covered by a per-TU type certificate: only the 14
  transitions have type (Camera*, f32*, f32*)->s32). Needed `sMarioCamState` and the two surface
  partitions in `CensusV2.camera_safe_syms` (SafeB_boot meets it). GOAL 1 13 -> 12,
  HeightFrame 20 -> 19 `Hypothesis` lines (TRUST 4.1).
  2026-10-24 OBJECTS S1 (groundwork for the real `update_objects`): `spawn_sound.c`,
  `debug.c`, `object_collision.c` linked as TUs 47-49 (45/46 and hud.c's 51 from master
  spliced in). `RealFrameLinked.execute_mario_action_step_lp_any`: the frame's `Vptr b 0` argument
  pin is no restriction (param unused, `Generic/UnusedParam`). `BehaviorScripts.all_tus` made
  current; FOUND FALSE: the unconditional grab fact (the debug spawner spawns two grabbable
  objects under its guard). Restated over the closure without that body; the guard is S2's
  `obj_w`. `wmotr_live_natives` pinned (107). `obj_behaviors_2.c` is TU 50 (the live
  `bhv_red_coin_star_marker_init`); only the 2 `mario_misc.c` over-approximations lack a
  linked body. 2.2 picked values in the object TUs: none in the WMotR closure
  (`ub22_sites_not_live`). Counts unchanged (GOAL 1 8, HeightFrame 15 `Hypothesis` lines).
  2026-10-25 OBJECTS S3 groundwork: `WMotRRequiresA/ObjStoreCensus.v` (spine-root, new file)
  pins by vm every store / pointer argument of the 432 bodies a non-Mario slot runs whose
  root is not the running object, a stack local or a parameter (TRUST "Object store
  census"). FOUND: object code writes Mario (`gMarioStates`, via `gMarioState` /
  `gMarioObject`, `set_mario_action` through `set_mario_npc_dialog`), so the S3 kW walker
  needs per-entry contracts. `gcur_not_stored`: "o" is fixed for the update. Next: an
  `ObjKit` class walker (UcKit-style, a kSelf class) consuming this census.
  2026-10-25 `ObjKit.v` / `ObjTable.v` (spine-root): UcKit's walker over 387 object bodies,
  `obj_body_pres` (mem_ok kept by every walked nullary body: 104/107 live natives + the VM
  commands). Open: `Hopen`'s 5 leaves (push_mario_away, 1up_interact, start_object_cutscene,
  cur_obj_update_floor, cur_obj_call_action_function), then cur_obj_update / call_native
  (need the script-pointer row), then the frame (writes only SafeB / fresh / non-MWF
  globals / listed Mario cells). Regenerate ObjTable from the scratch probe (sig inference
  to a fixpoint, then `uchk`), never by hand.
  2026-10-25 `ObjWalk.v` (extended walker: Mario-temp / Mario-array / stored-global store
  arms + a frame conjunct, generic over the table and a Mario cell list) and `ObjFrame.v`
  (spine-root): 390 bodies re-checked by vm; sub-contracts `push_mario_away_contract`
  (pos[0]/pos[2]), `one_up_contract` (numLives), `object_cutscene_contract` (no Mario cell);
  `obj_body_pres2` (Hopen 5 -> 2); `obj_body_frame` (mem_ok + frame; open premises
  `Hfr_open` = load_sequence / npc_dialog frames, `Hopen2` = update_floor /
  call_action_function). Open next: those four leaves' frames (update_floor needs find_floor's
  out cell to hold kS), a kSelf class (own object vs other slots), cur_obj_update /
  call_native (script-pointer row), then wire into S2's obj_w / PhiW.
  2026-10-25 `LsContract.v` (spine via ObjFrame): `ls_contract` / `ls_frame` moved out of
  `Unwired/CapAudio`; `obj_body_frame` takes `ls_contract` (4.1) and `ls_FR` derives
  load_sequence's frame from it (`Hfr_open` -> `Hnpc_fr`, npc_dialog only).
  2026-10-25 ObjWalk S-locals + `XS`: `cur_obj_update_floor` walked (getter's `floor` cell is
  an S-local, getter returns kS); `Hopen2` = call_action_function only.
  2026-10-25 `NpcFrame.v` (spine via ObjFrame): `npc_dialog_frame` walks set_mario_npc_dialog's
  real call tree; `Hnpc_fr` discharged (ObjFrame now asks only `HMCn`: MC holds npc_cells).
  2026-10-25 `RoCensus.v` (spine-root census): which code in the whole link can store into
  the 35 action tables / 533 behavior scripts? None (by field name, and by union cell once
  create_respawner's rawData slot 29 is charged to a per-behavior fact); addresses flow only
  to gCurBhvCommand / curBhvCommand / behavior / bhvStack (+ the respawner cell). The RO class
  is cheap: never-a-store-target + boot equality to the initializer + the slot-29 fact.
  2026-10-25 `ObjSelf.v` (spine via ObjFrame) + ObjFrame sec. 5-6: kSelf = the byte range
  [oc, oc+608) of gObjectPool; `obj_body_self_frame` (no SafeB/MWF premise) for the 200
  self-clean entries (`self_walk_ok`, vm); 46/107 live natives self-clean, the other 61 named
  in `cross_live` (spawn targets, loaded object pointers, call_action_function, interior
  self pointers into vec3f_* helpers). Koopa race / boo_key / respawner not in the closure.
  Open next: an interior-self-pointer kind (KSelfAt d) for vec3f_* / object_step, then
  per-call frames for spawns (the new slot is not the running one).
  2026-10-25 (2) SHELVED after a checker-only probe (scratch, no proofs). The class was: a
  pointer is non-pool, or pool at window offset d with reach R, with field and index shifts
  and a per-parameter reach. It covers 50/107 live natives, a strict superset of kSelf's 46:
  +end_peach, white_puff_exploding, bowser_key_unlock_door and bowser_key_course_exit, all
  via geo_obj_init_animation(&o->header.gfx, ..). The table grows to 213. Of the 57 still
  uncovered: 46 reach create_object (spawn_object -> spawn_object_at_origin; spawns are the
  binding constraint); 4 store across objects (1up_loop via 1up_interact -> numLives,
  end_toad, idle_water_wave, 1up_hidden_in_pole_trigger; clear_particle_flags -> gMarioObject
  is a callee of spawners); 2 are
  call_action_function bodies (exclamation_box, cannon_base; see caf_frame); 2 are
  unlock_door_star (indirect call); the singles are load_object_collision_model,
  normal_cap_init (save_file_set_cap_pos) and a debug print. Worth +4; redo after (3).
  2026-10-25 `ObjAct.v` (spine-root): `caf_frame` = call_action_function's frame for the 3
  live tables under the named premise `RO_tab` (boot: `ro_tab_boot`, real init_mem); 15
  action bodies + 4 helpers walked (`act_walk_ok`); sizes pinned (`act_size`); oAction
  stores constant + in range (`act_stores_census`); respawner not live. ObjWalk: narrow-
  parameter argument rule (`kargs_okx`). OPEN (spine-wide): carry RO_tab across the run --
  the 3 tables are SafeB globals, so FR allows writes; needs a non-SafeB/MWF-style class
  for them (cf. knockback_table_ids, ~20 files) -- then Hopen2 is discharged at the 3 call
  sites.
  OPEN (UB coverage, TRUST 3.2): caf_frame's index has no premise only because an
  out-of-range `tbl[oAction]` is stuck in Clight -- excluded, not proved absent (N64 reads
  adjacent memory). S2: `act_in_range` as an obj_w clause from `act_stores_census` + spawn /
  init. Rule everywhere: never treat "Clight gets stuck" as discharging a premise.
  2026-10-25 (3) `ObjSpawn.v` (spine-root, option B): ObjSelf's walk generalized (section
  GEN, `s_fun_frame3`): the frame is parametric in protected pool cells Pc, and a 4th kind
  KFresh = the running slot or a slot with no Pc byte (FVv); fresh temps come only from
  fresh/self values or calls of fresh-returning functions (`spawn_rft`: spawn_object*,
  spawn_star, spawn_water_droplet, try_to_spawn_object). Pc P = bytes of a slot in P outside
  the link cells [4,20) (graph prev/next/parent/children) and [96,104) (list next/prev),
  offsets pinned by `link_offsets` (vm). `obj_body_spawn_frame`: 244 entries
  (`spawn_walk_ok`, vm), 62/107 live natives (kSelf 46 + 16), 45 uncovered
  (`spawn_uncovered`). Remaining blockers: spawn_object_relative (obj_build_relative_transform
  / obj_translate_local store at a VARIABLE rawData index), physics movers (object_step,
  coin_step, cur_obj_move_standard), the 4 cross-object stores, unlock_door_star,
  load_object_collision_model, call_action_function bodies, debug printers, singles.
  OPEN ROW `Hspawn_fr` (`ObjSpawn.spawn_fr`, per-call, not a TRUST row): every call of
  spawn_object_at_origin changes pool cells only in the running slot, in slots not in P and
  in link cells, keeps gCurrentObject's cell, and returns the running slot or a slot with no
  protected byte. SPEC FOR ITS DISCHARGE (option A, after S2) -- the reachability facts it
  hides, as an obj_w invariant: (a) the chain from gFreeObjectList.next via header.next is
  acyclic, ends at NULL, and every member is inactive (activeFlags = 0), hence not in P;
  (b) when the free list is empty, the unimportant list's head (gObjectLists[UNIMPORTANT]
  .next) and its next carry ACTIVE_FLAG_UNIMPORTANT, hence are not in P; (c) every slot's
  link cells hold a pool-slot pointer or a sentinel (gObjectLists, gFreeObjectList,
  gObjParentGraphNode), and a live slot's graph parent is gObjParentGraphNode; (d) census:
  only object_list_processor / graph-node list code stores link fields, sets activeFlags
  active, or stores the list globals.
  STALE POINTERS ("spiny adoption", `ObjStoreCensus` sec. STALE): Hspawn_fr covers the
  spawn only. A write through a STORED object pointer (parentObj, prevObj, heldObj, usedObj,
  interactObj, riddenObj, oFoo pointer fields, gMarioObject, ...) is NEVER assumed to hit its
  intended object: the walk gives such a pointer KAny, so no body storing through it is in
  spawn_tab. S2's uncovered-natives row must, per write, EITHER prove the target is still
  that object (the holder outlives it / is cleared with it) OR prove the write cannot hit a
  protected slot (pole, cannon, Mario's object). `lakitu_spiny_not_live` (vm): enemy Lakitu
  and Spiny are not live. Object phase: no FOUND. OPEN: Mario-phase writes through usedObj /
  interactObj / riddenObj / heldObj (act_in_cannon writes usedObj->oAction and
  oInteractStatus; mario_stop_riding_object; door / hoot / shell actions) need the same
  either/or in S2.
  2026-10-24 `UpdateCameraBody.update_camera_pres`: the REAL `update_camera(c)` (SafeB c) keeps
  `mem_ok`. 507 bodies (the whole recursive tree: `UcKit` two-mode class walker, `UcTable`
  signatures re-checked by vm), the 336 CameraEvent functions by type certificate. Wired as
  `HeightFrame.update_camera_ok_linked12`, for the level phase's camera call. No new
  premises: hud.c linked as TU 51 (`set_hud_camera_status` walked), `set_mario_npc_dialog`
  proved from its body (`NpcDialogBody`, GOAL 1's `smact_pres`). HeightFrame stays at 19
  `Hypothesis` lines. `camera_safe_syms` +7 camera globals. FOUND:
  `gCutsceneFocus` is a stored global, so it cannot be SafeB (the tree only reads it).
  `uc_census` (vm-pinned): 202 bodies store or pass pointers outside the camera-private class.
  The main ones: `gPlayerCameraState` via `sMarioCamState` (72), `sCutsceneVars` (82),
  `gLakituState`, `gCutsceneTimer`, `gCameraMovementFlags`, `gSecondCameraFocus` objects, the
  surface / RNG / time-stop / dialog / audio globals, plus Mario's action via the npc-dialog
  leaf. That is where a GOAL 2 Phi carry across update_camera can be false.
  2026-10-22: HeightFrame's section has 27 `Hypothesis` lines (28 → 27: `Hcamera` proved away).
  2026-10-23 AUDIO LINK (`audio/external.c`, `sound_init.c`: TUs 40, 41; `AudioBodies`, `SndXc`):
  GOAL 1 `Hypothesis` lines 16 → 15, HeightFrame 26 → 24. Proved: `Hpres_sta_ext`, `Hsss`,
  the audio entries of the obj/cut/warp open lists and of `Hpres_floors_ext` (now
  `Hpres_floors_ext_open` = `spawn_default_star`), `Hext_action_ns` / `Hmwf_ext_ns` (now over
  print_text_fmt_int), GOAL 2's `Haudio` and `BootRun.audio_ret`. New labeled open audio premise
  `Hls` (`load_sequence`, audio/load.c = the audio thread's sequence loader; both capstones).
  GOAL 2: play_sound / set_sound_moving_speed are CLOBBER contracts (regions RSR / RSRC / RSMS,
  2^32 at base 0, in every walk's R0F and in `FfWorld.ff_rl`; NBF = 22). `sSoundRequests`
  joined `stored_globals` (play_sound stores its `pos` pointer there).
  `surface_load.c` linked 2026-10-22 (32nd TU), then `macro_special_objects.c` + WMotR level data
  (TUs 33-34): counts unchanged (no row names their functions).
  2026-10-22: FOUND (oracle difftest) + REPAIRED: `gMarioAnims` was a size-0 block, so every
  `load_patchable_table` compare (`memory.c:575`) had no execution: 523/600 real frames STUCK.
  `mario_anim_data.v` is now linked (36th TU; 2.4 anim-data completion of game_init's decl).
  Counts unchanged; no proof broke. Difftest seeds 2+3: 600/600 MATCH, 0 STUCK (no `ROM_SIZED`).
  `BootRun`'s entry frame now runs that compare on the real block (header copied from the
  linked data). `tools/size0_globals.py` also walks the game thread (class (c), `BOOT_KNOWN`):
  `setup_game_memory` has no execution (`gDemoInputs` NULL compare, ROM-symbol subtraction).
  Open: StartSat's anim table is still the count-0 stand-in; DMA content is not modelled.
- **Refutation sweep 2026-10-22** (`docs/TRUST.md` §7, `MarioModel/Refutations.v`).
  REFUTED + repaired: every run oracle (`BootRun.world`, `TerrainRun.world`,
  `PositiveControl.flat_world`, `PoleControl.pole_world`) answered `sqrtf` at ANY signature.
  CompCert's `ec_well_typed` forbids a single at an int result, so each `world_ok` (and
  `sqrtf_ieee`) was FALSE. VACUOUS until now: the positive control, the pole runs,
  `boot_frames_run`, and `goal2_start_sat`'s `terrain_loaded` / `frame_runs` / `ifs_tether`.
  Control oracles repaired here; BootRun / TerrainRun via `FpuValue` (parallel branch). Lesson: a hypothesis that asserts an external
  BEHAVIOR EXISTS must respect CompCert's `ec_*` axioms, so never quantify it over `sg`.
  SUSPECT (argued, not proved), open:
  - GOAL 2 `Hseg_any`: any-argument `spawn_wind_particles` over phantom `gFreeObjectList`. The
    call is dead in WMotR, so gate it on the wind branch.
  - GOAL 2 `Hauto_rest` at TOP_OF_POLE*: phantom anim buffer, offset up to +8191. FALSE as
    stated. DISCHARGED 2026-10-23: proved from the real animation data (TRUST (p)).
  - RESOLVED 2026-10-23 (print link, FALSE + repaired): `Hext_action_ns` / `Hmwf_ext_ns`: `print_text_fmt_int`'s `gEffectsMemoryPool` was
    unconstrained.
  - On linking audio: `play_sound` stores `pos` (R7), so gate it first. RESOLVED 2026-10-23
    (obj_behaviors.c linked): `spawn_default_star`'s `bhvStarSpawnCoordinates` was not in
    `safe_ptr_syms`; it joined `spawn_bhv_syms` and the body is walked (`SpawnStarBody`).
  SURVIVED: `Hscm_body_real` (its only phantom store writes 0; PROVED 2026-10-23), the structural
  pins, and the restriction-only external specs.
- **GOAL 2** (WMotR needs A): `WMotRRequiresA/HeightFrame.v`,
  `wmotr_noA_height_bound_linked12`. This is a conditional theorem over ONE WMotR
  visit (frames end with `in_wmotr`), under input with A neither pressed nor held
  (`a_used_real`). Φ is concrete
  (`HeightInvariant.v`), `Hphi_y` is proved (YMAX = 2796), the level-data rows are proved (`WMotRLevel.v`), and the crux is the lemma
  `seg_action_phi`, whose move arithmetic is proved (`HeightMoveCatalog.chain_keeps_budget`).
  Its start premise is proved satisfiable (`StartSat.goal2_start_sat`, 2026-10-20, in the audit):
  a memory built from the real boot image of any 23-TU link meets `mem_ok_lp` and `PhiW`. Since
  2026-10-21 that witness carries the REAL entry's height cells (`WMotREntry.v`, read off the
  generated level script / level_update.c: bhvAirborneWarp at y = 2669,
  ACT_SPAWN_NO_SPIN_AIRBORNE, vy = 0, margin 127), so the Φ budget clause is true at entry. The
  rest of Φ at real WMotR entry stays ASSUMED (TRUST 0.4). Since 2026-10-21 `area.c` is linked
  (23rd TU) and `goal2_start_sat` concludes `in_wmotr`: `gCurrLevelNum = 31` on the witness is
  stored by the REAL generated `initiate_warp` + `warp_level` head (`EntryWarp.v`), each store an
  `MWF_real` brick. Still from source: the castle painting node, the level script between them,
  the rest of `warp_level`, and the spawn-type lookup (read off area.v data, and since 2026-10-21 also
  RUN by `SpawnTypeRun`, but on a built object, not the level script's). Since 2026-10-22
  `surface_load.c` is linked (32nd TU). FOUND: both collision partitions were size-0 blocks at
  boot, so at any in-bounds (x, z) `find_floor` / `find_ceil` / `find_wall_collisions` had no
  execution from boot, and so no nonzero-action frame there did either (no row false: walks are
  partial correctness). `goal2_start_sat` now concludes `part_ready` (every list head loads,
  NULL). No capstone row names a surface_load function, so 0 rows discharged.
  2026-10-22, later: FOUND FALSE + repaired `floor_data` (in `PhiW`): `Hit_at` allowed int32
  (x, z), the wrapping edge tests pass far away, and a sloped floor's plane height is huge there,
  so `PhiW` was false on every memory with WMotR's terrain (phantom ∀, hidden by the empty
  witness partition). Now `ffl_hit16` (s16 x, z, proved from find_floor's casts).
  `macro_special_objects.c` and WMotR's level data are TUs 33-34. TRUST 3.6 (main pool = one
  block) was added. `TerrainRun.terrain_runs` RUNS the real `alloc_surface_pools` +
  `load_area_terrain` (1352 surfaces) and proves `floor_data` + decoder agreement on the result
  (`TerrainBound.tri_chk_sound`: per-triangle binary32 bound). "This is the loader's output" is
  conditional only on the FPU value clause `sqrtf_value` (since 2026-10-22, see below). `main_pool_init` has no CompCert execution (ALIGN16 on a pointer).
  2026-10-22, later: the GOAL 2 start witness CARRIES that terrain (`StartTerrain`): the loader
  runs on the `init_mem` image (`InitMemC.init_mem_c`, computable init_mem) in the real order
  (warp stores, pool post-state, alloc_surface_pools, load_area_terrain, init_mario cells);
  footprint / pointer / list checks + `InterpFrame.ex_call_keep` re-prove `MWF_real` (SafeB + pool
  block), neutrality and `Wff` across the load; `goal2_start_sat` concludes `floor_data`,
  `static_agree`, 1352 surfaces and `terrain_loaded` (replaces `part_ready`).
  2026-11-03 (Step C): the witness is what THE REAL ENTRY leaves (`StartTerrain.entry_g`:
  sound_init, init_mario_from_save_file, WMotR's level script command by command through the
  real `LevelScriptJumpTable` handlers, init_level, warp_level, init_mario_after_warp);
  `terrain_loaded` says so block for block, Mario's cells are read off the result by vm
  (`bm_cells`), floorHeight = find_floor's 1669.0 (`entry_cells ENTRY_FH`), floor = an in_sp
  static surface, area = &gAreaData[1]. Stand-ins S1-S8 are listed once, in StartTerrain's
  header (main_pool_init's post-state, gCurrCourseNum, the controller pad pointer, the anim
  DMA shortcut, FREE_LEVEL_POOL's main_pool_free, the unrun LOAD_* / JUMP_LINK / geo
  layout, the dispatcher). Every vm boot check passes on the new memory (no FOUND).
  2026-10-22, later: FOUND FALSE + repaired: the `sqrtf` antecedent `sqrtf_ieee` (and so both
  interpreter `world_ok`s) was refutable from CompCert's `ec_well_typed` (any-signature form,
  `FpuValue.sqrtf_any_sig_false`): `terrain_loaded` / `frame_runs` / `ifs_tether` /
  `boot_frames_run` were vacuous. Now the FPU floor has a user-approved VALUE clause
  (`FpuValue.sqrtf_value`: decomp signature, +-0 / positive normals, `lib/asm/sqrtf.s`), and the
  terrain tether rests only on it. `ingame_menu.c` linked (36th TU): `reset_red_coins_collected`
  runs its real body, `rrc_inert` deleted. Frame / ifs runs: `sqrtf_value` alone (the labeled
  audio premise `BootRun.audio_ret` is gone since the 2026-10-23 audio link). `gCurrCourseNum` = 23 on the witness, tethered
  by RUNNING the real `lvl_set_current_level(0, 31)` (`CourseRun`, unconditional; `course_set`).
  Next: the `memory.c:120,122` ALIGN16 rewrite (TRUST 3.6). FOUND FALSE + repaired
  when linking area.c: any-argument `override_viewport_and_clip` (in `obj_ext_ids`) stores its
  pointer args into `D_8032CE74/78`; those joined `stored_globals`. Linking a TU turns every
  any-argument row naming its functions into a claim about real code: re-audit them.
  Since 2026-10-20 the three frame rows below are LEMMAS of the frame split (since 2026-10-21
  the STAGED `FrameSplit.frame_stage`, which threads the dispatch's floor refresh
  `FfWorld.fresh` / `fresh_at` through the body in order and over the real dispatch loop); the
  assumed rows are the per-call `Hseg_call_na` (`seg_call_rows_naF`, with `pre_of` / `post_of`:
  update_mario_inputs leaves the floor fresh, handle_special_floors / process_interactions keep
  it, each dispatcher returns 0 or leaves fresh_at) / `Hseg_any` (since 2026-10-23 only the calls
  live in WMotR: `play_infinite_stairs_music()`; FOUND (phantom ∀): it used to cover the linked
  `spawn_wind_particles` with any args from any `fworld` memory, false via a phantom
  `gFreeObjectList`; its blocks are proved dead from W's floor type, `FrameSplit.clw` /
  `guard_mem`, TRUST §7; the two store blocks are proved). Since 2026-10-23 `Hseg_any` and
  `Hair_pro` are PROVED (`ProRows`; 24 → 22 hypotheses). Both were FOUND FALSE (phantom ∀) and
  repaired by strengthening the world: `FfWorld.lvl_w` (gCurrLevelNum = WMotR,
  sPlayingInfiniteStairs = 0) in `fworld` / `PhiW`, and `FfWorld.inputs_ok` (waterLevel =
  -11000, no INPUT_SQUISHED) in `fresh` / `fresh_at` (TRUST §7). Lesson: a row's world must pin
  every cell the real body BRANCHES on, not only the cells it writes. What each per-call row
  carries:
  - `Hframe_stays_noA` (ACT_SQUISHED still needs the dynamic-surface geometry fact in the
    find_floor / find_ceil contracts, docs/goal2-value-walk-plan.md §6)
  - `Hframe_keeps_world`: the run carries `PhiW` = Φ ∧ `WMotRWorld.wmotr_world` (surfaces of
    WMotR's types, nothing held or ridden, no quicksand; collided objects of WMotR's kinds,
    with pole and cannon fields from the level lists, no star, and no stomp bit). Without W the other rows are false
    over phantom worlds; grow W, don't drop it
  - `Hframe_is_move_chain`, the value walk. It is false if an unmodelled move fires, so check the
    `Step` constructors against any new y/vel writer. The airborne dispatcher is split per case
    (`AirSplit`), and the **freefall case is proved** (`FfRow.ff_row`: the real `act_freefall`
    walked by `FfRun` keeps fworld and moves the cells by a MoveChain), started from the carried
    `FfWorld.ffw` (in PhiW / fworld). The **air-hit-wall case is proved** too (`AhwRow.ahw_row`,
    walked by `AhwRun`; the A-gated wall kick is pruned), and so are soft bonk and both air
    knockbacks (`KbRow.kb_row`, generic in the walk theorem `KbRun.kfinal`; walks in `KbRun`),
    and ground pound (`GpRun.gp_kfinal`: windup via `FfClass.gpw_ok`, fall via `ff_ok`), and
    dive (`KbDv`, an air_entry), and both rollouts (`RlF` / `RlB` through `RlRun.rl_kfinal`;
    the air-step summary's entry is the caller's cell terms at the call, `AirSum.icE`).
    and butt-slide air at state 0 (`BsW` through `BsRun.bs_kfinal`: S_tick, then the step from
    the ticked cells `FfClass.ent_bs`; the bounce is an S_attach), and slide kick
    (`SkW` through `SkRun.sk_kfinal`: the step from the ticked cells is one move from the
    pre-tick cells, `AirMove.sk_pre`; gravity 2 via `AirMatch.gk_of`). Every no-A case is
    covered, unconditionally (`KbRow.air_case_rows_ff8`, `air_case_fns_in`). Butt-slide air
    and slide kick are proved at ANY state (2026-10-21: the entry floor is the dispatch's
    fresh floor, `kb_row` takes `FfWorld.fresh`; every walk also checks `RetOk.ret_ok`: FALSE
    or y/floorHeight untouched; `kfinal` has no `walk_entry` premise any more). Past slide
    kick's bounce the step is `S_sk_bounced`, which needs vel' = gravity(vel) exactly: the
    step summary checks `AirMatch.vel_exc` at a constant SLIDE_KICK action (`AirSum.cls_core`;
    −75 only with the clamp fact), turned into the equation by `AirMatch.aclass_air_ex`. Do
    not relax `S_sk_bounced` to a ≤ bound: the signed-energy credit makes that false. ffw's floor refresh still holds for
    `fro_st` (air_entry + ground pound + rollouts, and butt-slide air and slide kick at state 0;
    TRUST 0.6); the ff / ahw rows still read it. The let_go_of_ledge -> SOFT_BONK
    stale floor is REPAIRED (2026-10-22, TRUST (l)): `fresh` carries the slack `action = SB ∨
    fh = -11000 ∨ fh <= y + 140`; use `fresh_fro` / `fresh_ret_ns`, and SB's FALSE comes from
    `SbRet0.kb_kret0`. Walk files: one walk each (KbSb/KbBkb/KbFkb/KbDv),
    `WithGe.with_ge` not `match ge12`, `vm_cast_no_check`, never `eassumption` near a walk. Dive and rollouts read `gAudioRandom`; audio/data.c (its only
    definer) is linked as the 18th TU so those paths have executions. Squish: WMotR's dynamic
    surfaces never come within 150 of a floor/ceiling (`tools/goal2_squish_scan.py`, min gap 276),
    so INPUT_SQUISHED can join the carried input mask when the dispatcher is walked.
  - The **automatic dispatcher** (`mario_execute_automatic_action`) is SPLIT (2026-10-21,
    `AutoSplit.aut_seg`, TRUST (i)-(j)). `Hseg_call_na` is now `seg_call_rows_naFA`, which
    excludes both dispatchers. Since 2026-10-23 (`NaSplit`, TRUST 0.8(q)) it is a LEMMA over
    `HeightFrame.Hseg_na_open : na_open_rows`, which has 8 named per-call rows. Seven calls
    are proved: submerged-cam (dead outside group 0xC0), `update_mario_health` (a walk inside
    `ProRows`' hole), the submerged dispatcher (vacuous under `grp_ok`), and (2026-10-24)
    `mario_reset_bodystate` / `update_mario_info_for_cam` and `squish_mario_model` (an
    object-side hole in `ProRows`: Mario's object's gfx.scale, bytes 44..55; `BodyFrame.v3set_frame`
    walks vec3f_set), and `sink_mario_in_quicksand` (`qs_row`: `ffw` now pins Mario's
    `gfx.throwMatrix` to NULL or `sFloorAlignMatrix`, ff_rl region `RFA` -- a phantom-forall
    repair; the gfx.pos[1] store writes Phi's cell back unchanged since quicksandDepth = +0 and
    x - 0 = x on finite floats; `ProRows`' object window is generic `ow`/`wl`). For reset / info_for_cam, `ffw` now pins
    `m->marioBodyState = &gBodyStates[0]`, and gBodyStates is ff_rl region `RBS`; a pin alone
    is not enough, because the walk regions must exclude it. `ProRows`' hole is generic over
    `XIDS`, and `BodyFrame.Q2` allows freed callee frames (vec3*_copy, `v3_frame`). Dispatcher pres
    now carry `FrameSplit.grp_ok`: the action's group equals the case label, proved at the
    real switch. NEXT: shrink `na_open` one call at a time. **hitbox_and_cap PROVED
    2026-10-25** (`NaSplit.hitbox_row`, 7 named rows left): `HitboxFrame.hitbox_frame` (the
    body changes only bm's hole, the 13 cap-music globals `CapAudio.cap_ids`, gBodyStates and
    Mario's object bytes 2..3 / 508..511; load_sequence through `LsContract.ls_frame`) and
    `HoleX.hx_fworld` / `hx_cells` (ProRows' hole generalised: region globals plus any list
    of globals none of which is in `HoleX.safe_ids`, plus the two object windows; the world
    fact extends over the changed globals by `Wff_global`). `HeightFrame.Hls` is now
    `LsContract.ls_contract` (GOAL 1's row + load_sequence's footprint, TRUST 4.1).
    Design B done: `FloorExec.surf_on` carries `Ple genv_next b` (proved from `dyn_list`),
    `FfKeep.fk_surf` and the six walk rows carry it, and `ffw` has six new fields
    (`ff_Spl` surface pointers dynamic, `ff_Spool` Mario's object in gObjectPool, `ff_Sar`
    m->area dynamic or gAreaData, `ff_Dbt` the DMA buffer dynamic, `ff_Sctl` m->controller =
    gControllers, `ff_Cd` collided objects apart from Mario's; `ffw_surf_ok` has the Ple
    conjunct). FOUND: `ff_Co` / `mobj_apart` / `hole_coll` allowed a collided object at Mario's
    own object (phantom; `ff_Cd` excludes it); "ff_D4 over every global" is false (Mario's
    object block IS a global, gObjectPool); "m->area is dynamic" is false in the game
    (&gAreaData[i]; only the start witness allocates it). CoinLink needs Mario's
    hitboxHeight <= 160: `HitboxFrame.hitbox_hh` / `HH_coin` give 100.0f or 160.0f after the
    body. **Carried since 2026-10-26**: `ffw` fields `ff_HH` (hitboxHeight is 100.0f or
    160.0f) and `ff_HD` (hitboxDownOffset is 0.0f), both cells in `ffw_read`, so every row and
    flank that rebuilds `ffw` keeps them (walk rows via `fk_same`, which already listed both
    cells); the hitbox row re-proves `ff_HH` through `ffw_rebuild_hh` (`HoleX`'s `HHX`, from
    `hitbox_hh`); boot: the real spawn_objects_from_info (allocate_object) stores both on the
    witness, checked on m11 by `StartTerrain.bo_chk` (`bo_chk_hh`). `HitboxFrame.ffw_coin` gives
    CoinLink's Lha / Fha / Hmario_height / Lda / Fda / Hmario_down for m->marioObj from any ffw
    memory. Open: the objects phase must keep bytes 508..511 / 520..523 of Mario's object up to
    detect_object_collisions (it writes only collision fields), and composing `ffw_coin` with
    `mario_coin2_no_contact`. update_mario_inputs: `FfWorld.env_w` (in `lvl_w`;
    proved at boot, `StartSat.L_env` / `L_dbg`) pins gEnvironmentRegions = NULL and
    gShowDebugText = FALSE; gCameraMovementFlags needs no pin; the row still needs the
    collision finders, the double-miss NULL floor (carry "find_floor hits under Mario"; the
    find_floor half is PROVED, `FfComplete.ff_complete` from `Wff_dp` (death plane on every
    static floor cell, boot `StartTerrain.dp_chk`); open: the in-bounds pos fact in `ffw` and
    `c_ff` dropping its NULL outcome; FOUND D, TRUST 0.8: the row's old "fresh" claim was false
    on the double miss; REPAIRED 2026-10-26 by B'': the post is now `floor_null \/ fresh`, ff_Wf is
    `wfl` (a surface or NULL), and the real OOB guard skips the dispatch, `FrameSplit.hs_fc`; NULL
    reader audit and the UB point mario.c:427 in TRUST 3.2), the DEATH warp it then fires (its contract is PROVED and
    staged, `LtwFrame.ltw_frame` (writes only ltw_ws + Mario's invincTimer), `ltw_cells`
    (op ∈ {18,19,20}, node ∈ {241,243} or untouched), `ltw_warp_w` (warp_w kept, incl. op ∉
    {0x17,0x18}); also for handle_special_floors' WARP_FLOOR) and
    INPUT_SQUISHED (a labeled sub-row tied to obj_w). The prologue call is in `Hair_pro`. The
    `quicksandDepth = 0` store is proved (the `qsd_*` lemmas). What stays assumed is the
    12 handler calls, `HeightFrame.Hauto_case : aut_case_rows` (27 → 28 hypotheses).
    Shrink it per case as walks land, as `air_case_rest*` did. Its audit on 2026-10-21
    (TRUST (f)-(h)) found and repaired three false claims; the split found a fourth
    (`used_apart` now says usedObj is not in Mario's block). The pole attach now reaches top + `POLE_UP` (160, the handstand anim). The frame
    world now carries `WMotRWorld.used_ok` (usedObj is a low pole or cannon base in the pole /
    cannon actions). `fresh_at` now covers the automatic group.
    Live no-A cases (12):
    - 6 pole: GRAB_POLE_SLOW/FAST, CLIMBING_POLE, TOP_OF_POLE_TRANSITION, TOP_OF_POLE,
      HOLDING_POLE;
    - 5 ledge: LEDGE_GRAB, CLIMB_SLOW_1/2, CLIMB_DOWN, CLIMB_FAST;
    - IN_CANNON.
    Dead: the hang actions, GRABBED, TORNADO_TWIRLING.
    GRAB_POLE_SLOW/FAST are PROVED (2026-10-22, `PoleRow.aut_case_rows_pole`, TRUST (k)).
    `Hauto_case` is now a lemma, and `HeightFrame.Hauto_rest : aut_case_rest_pole` holds the
    other 10 cases. `Hceil` was FALSE as stated (a dangling `pceil`); it is restated and
    PROVED by `CeilHeight.fc_height` and removed. Pole kit: `PoleRun` (usedObj region RU, `pk_ok`), `PoleClass`
    (classifier), `PoleSound`, and `PoleKeep` (`fkp_ok`, `no_reg`, `fkp_frame_except`).
    LEDGE_GRAB / LEDGE_CLIMB_DOWN are PROVED (2026-10-22, `LedgeRow`, TRUST (l));
    HOLDING_POLE is PROVED (2026-10-22, `PoleHold`, TRUST (m); `set_sound_moving_speed` is
    its real body since 2026-10-23, `SndXc`). `Hauto_rest : LedgeRow.aut_case_rest_ledge` holds 7. Ledge kit: `LedgeRun` (xcL,
    `ufL` with kL), `LedgeClass` (ledge_ok / letgo_ok and their soundness).
    camera.c is LINKED (35th TU, 2026-10-22): `gPlayerCameraState` is real storage, and
    gLakituState is a walk region (`FfRun.RLK`, in ffw / ff_rl), so the REAL
    set_camera_shake_from_hit body is walked and `Hcamera` is GONE (proved, not restated).
    The StartSat witness now runs init_mario_from_save_file's stores (tethered to the real
    body, `ifs_tether`) and `goal2_start_sat` concludes `frame_runs`: one real no-A frame
    runs from the witness (before, it had NO frame: statusForCamera / marioBodyState NULL).
    CLIMB_SLOW_1/2 and CLIMB_FAST are PROVED (2026-10-22, TRUST (n)): ffw carries
    statusForCamera = &gPlayerCameraState[0] (region `FfRun.RPC`, a `kvK` known cell), and
    IN_CANNON and CLIMBING_POLE are PROVED (2026-10-22, TRUST (o), `CannonRow`).
    `used_ok`'s cannon clause carries `cannon_pos_ok` (a logged strengthening). Cannon kit:
    `CannonClass` / `CannonRun` / `CannonWalk`. (A statement-prefix probe must end in a
    `Sreturn`: CLIMBING_POLE's old "needs a camera fact" was that probe bug.)
    ALL TWELVE automatic cases are PROVED (2026-10-23, TRUST (p), `PoleCasesT.aut_case_rows_T`):
    `Hauto_rest` is GONE, replaced by `Hdma_anim : OsDmaFloor.pi_dma_anim_spec` (TRUST
    0.8(f), approved, now load-bearing; count unchanged by it; 24 after the audio link; 22 after ProRows). The six pole actions are re-walked
    with the real animation data (`PoleRunT`: set_mario_animation inline, DMA table +
    gMarioAnims read, `RytXc.c_ryt` per frame), one walk file per start variant
    (`PoleStartT.avars`; `PoleSlowT` … `PoleTopT2`), row `PoleRowT.pole_rowT`. The frame
    world carries `AnimWorld.anim_w` (a logged strengthening: every proved row keeps it via
    `AnimKeep.anim_w_keep`, StartSat establishes it; the flank specs and the open
    `Hseg_call_na` / `Hseg_any` now claim it). Old `PoleRow.pole_row` and the walks
    PoleSlow/Fast/Hold/Climb are retired. Walker trap: a clamped polePos folds
    oPosY + 720.0f to a constant, so `PoleClass.tb` has a constant + offset case.
  - **HANDOFF, GOAL 2 chunk 2 (B-xz, design B'', 2026-10-26; branch
    worktree-agent-ae1f447b83997067c, paused for usage).**
    - Design:
      - The real OOB guard (`if (gMarioState->floor == NULL) return 0;`) is proved:
        `FrameSplit.pieces_fc`, `fc_null_returns`, `hs_fc`. So a NULL-floor frame runs no
        dispatch, and Mario is frozen until the DEATH warp.
      - `ff_Wf` is `wfl` (a world surface or NULL).
      - `fresh` / `fresh_at` carry `floor_nn`.
      - umi / special floors / interactions post `floor_null \/ fresh`.
      - The rows rebind the world floor via `ffw_floor_w` + `fresh_floor_nn` and re-prove it with
        `floor_nn_of`.
      - Conditional box: `BoxCheck.xboxo` (in the s16 box or `~ebox`). ff / ahw / kb rows conclude
        `pos_box m -> pos_box m'`. Pole / cannon / ledge rows make no box claim (phantom walls).
    - NULL-floor audit (TRUST 3.2): every reader is guarded except **mario.c:427**
      (`mario_get_floor_class`, ACT_CRAWLING + `m->floor->normal.y`, reached from interactions via
      knockback / bully, before the guard). That one is UB coverage, in `tools/ub_sites.py`
      `UB_WORKLIST`.
    - Done: the above; HeightFrame + StartSat built pre-merge.
    - Merging master 4cb9575a: the TRUST conflict is resolved, but the full build was not finished.
    - Next:
      - finish the merge build plus the audit;
      - chunk 2 rest: the box is not yet consumed by FrameSplit. It needs a ghost / flag, e.g. an
        FS clause `act_boxed m -> pos_box m` with pole / cannon / ledge exempt, re-established on
        the exits from those groups;
      - chunk 3: y bound = -8192 minus the computed one-frame overshoot, as a constant;
      - `walls_ok` is an optional tightening (lets pole / cannon / ledge keep the box).
  - (`wmotr_gap` and `wmotr_poles` are now proved from generated level data, `WMotRLevel.v`)
  - the flank spec (TRUST 0.7): objects. The LEVEL PHASE is real code since 2026-10-24:
    `play_mode_normal`'s slices before / after `area_update_objects` (`LevelFlank`), walked
    (`LevelWalk`, footprint `LevelGvars.level_gvars`), carries proved (`LevelKeep.pre_keeps` /
    `post_keeps`); update_camera's mem_ok via `update_camera_ok_linked12`. ONE labeled row:
    `Hcam_phi` (`LevelKeep.cam_phi_row`, the camera statement keeps PhiW / Mario's surface
    cells; a clobber spec cannot, the Camera shares the surface pool's block; writes to cover =
    `UpdateCameraBody.uc_census`). `surf_apart` is PROVED from Φ since 2026-10-26
    (`RenderKeep.surf_apart_ffw`, design B's `ff_Spl`; no step states it). (gCurrentArea's
    target is CARRIED since 2026-10-25, `FfWorld.area_w`, proved at boot). `warp_w` at the
    POST end is PROVED since 2026-10-26 (`LevelWarp.tail_warp_w`: initiate_delayed_warp and
    the play-mode switch walked; `warp_w` gained a fifth clause, the pending op is no
    credits op, which repairs the FOUND false ∀-row; its only writer is level_trigger_warp,
    called only from Mario code, and the reachable calls all sit in `Hseg_na_open`, so
    whoever discharges those rows must show op ∉ {0x17,0x18}; TRUST 0.7 lists who carries
    it per stage). Next:
    discharge `Hcam_phi` from the census (per-write PhiW keep). Since 2026-10-26 the witness
    has a REAL Camera in gAreaData[1].camera (since 2026-11-03 the one the real entry's
    LOAD_AREA / init_mario_after_warp leave, `StartTerrain.entry_g`; before, `cam_chain`: the generated
    alloc_only_pool_init / init_graph_node_camera / create_camera / reset_camera; FOUND:
    alloc_only_pool_resize has no CompCert execution, pointer minus pointer in main_pool_free,
    so the level pool is made at its resized size, TRUST 3.6), and `StartSat.frame_runs` runs
    area_update_objects and then update_camera on it. Hcam_phi / Hcam_ow gates are
    MACHINE-CHECKED (2026-10-26, `CamCutCensus`, no FOUND). Without the two cutscene arrays and
    the trigger table, update_camera's 428-function closure has no set_mario_npc_dialog, and
    its only object store is a level-dead init_camera arm (`uc_wmotr`). No live code anywhere
    stores cutscene 144 or 168 (`cut_census_wmotr`), and the tables are read-only
    (`tables_read_only`). The carry (a) is DONE (2026-11-01). `FfWorld.lvl_w` has a `cam_w`
    clause: the cutscene bytes are not 144 / 168, and the Camera is a pool block apart from the
    globals and the anim buffer. It is proved at boot (`StartSat.cam11`, via
    `StartTerrain.cut_chk`) and kept by every proved keeper (`lvl_w_unch` over `lw_blk` +
    gMarioAnimsBuf cell 8; footprints checked against `lvl_rd_ids`). So Hcam_phi / Hcam_ow
    assume cam_w (through PhiW).
    **FOUND FALSE 2026-11-02 (unpinned):** Hcam_phi and Hcam_ow_fp. The camera stores through
    sMarioCamState / sLuigiCamState (and gSecondCameraFocus), and PhiW does not pin them.
    - In the game they are &gPlayerCameraState[0/1] and NULL. The initializer is the only
      writer, link-wide (`CamPinCensus`).
    - (b) is DONE as R1 (`CamFootInst.update_camera_foot`, on the spine since (a)): for ALL states
      with the 5 pins, the real update_camera changes only cf_FP's 115 globals' blocks, the
      Camera's 108 bytes and the pin cells, and keeps the pins.
      - The walk is all 503 bodies, with byte-level store classes (`CamFootKit` /
        `CamFootSound`).
      - The vec helpers are proved by shadow_leaf.
      - Its leaves: load_sequence via ls_frame (FALSE unscoped, below). npc and
        save_file_do_save are PROVED (2026-11-02; `Hopen` gone): `CamFootSave.sds_foot`
        (FootWalk + PermWalk to the 3.5 floor; cf_FP 105 -> 115 globals) and
        `CamFootNpc.npc_spec` (the literal-action set_mario_action call: `sma_prune` empties
        the dead switch arms). New premise of update_camera_foot: `Hfloor` (3.5, existing).
    - DONE (root rebuild 2026-11-02): cam_w has the pins (`cam_pins`) and R3 (Camera's 108
      bytes apart from both surface pools); proved at boot by `StartTerrain.pin_chk` (inside
      `cut_chk`, at m11; `StartSat.pin11` / `cam11`), kept by every phase. Hcam_phi /
      Hcam_ow_fp keep their statements: TRUE as stated now, still labeled; their comments
      carry the phantom check (pins, R3, aud_w) and cite update_camera_foot as EVIDENCE.
      (Until (a) update_camera_foot was off the spine: it used the unscoped ls_frame.)
    - DONE (a) (2026-11-02): CamFootSound's walk carries an invariant `Inv` (kept by any
      change off the walk's own targets) and lets LEAVES change an extra list `XP`;
      CamFootInst: Inv = AudioInv, XP = cf_XP = ls_ids (out of cf_FP, 115 -> 110; no walked
      body stores there). The 7 gSequencePlayers writers are leaves (`AudioWire.cai_*`,
      footprint `cam_aud_ids`); load_sequence = `ls_frame_ai`. `CamRows.cam_foot_step` (the
      camera statement's footprint on cam_w + AudioInv states) is ON THE SPINE;
      `HeightFrame.Hcam_ow_fp` is a LEMMA (ow_ids globals PROVED, `cam_ow_globals`) over the
      labeled residual `Hcam_ow_res` (Mario's 5 object cells: only the npc leaf writes
      Mario's block). cam_w's Camera cell is now read at `Ptrofs.add o 36` (the
      code's address; was integer o + 36).
      **FOUND FALSE (phantom ∀) 2026-11-02, REPAIRED 2026-11-03:** the surf_keep conjunct:
      surf_obj_ok let list nodes lie anywhere in a dynamic block, so nodes inside the
      Camera's bytes broke it. Now surf_obj_ok bounds nodes / surfaces to the pools' ranges
      at their strides (vm-checked at boot, surf_b), and `CamRows.cam_surf_keep` (R3 in
      cam_fp + `ObjWorld.surf_obj_ok_ext`) PROVES it; `Hcam_ow_res` is Mario's 5 cells only.
    - NEXT: `Hcam_phi` stays labeled. PhiW reads cells inside the camera footprint (the
      Camera's cutscene byte, sObjectCutscene, Mario via the npc leaf, main-pool data beside
      the Camera): needs value facts (cut_census_wmotr) + Camera apartness for each main-pool
      region PhiW reads.
    **FOUND FALSE 2026-11-02 (unscoped):** `LsContract.ls_frame` (Hls's footprint half) is
    claimed for every memory. Fix, in stages:
    - DONE: `AudioInv.v` (pointers loaded from `ls_ids` blocks aim at `aud_ids` = ls_ids +
      gSequenceChannelNone), `ls_frame_ai` (AudioInv m → Q2 off ls_ids ∧ AudioInv m'), and a
      decision procedure `aud_chk` (sound).
    - DONE: `AudioBoot.audio_inv_boot`, by vm on init_mem and on the start witness. The witness
      is StartTerrain's chain: `aud_wit` reads `StartTerrain.wit_chain` (2026-11-03; the
      `wit11` mirror is gone). Both
      memories have NO audio pointers, and no global points into the audio set.
    - DONE: `AudioWire` (cap path `afi`, `ucf_frame_ai`) and `HitboxFrame.hitbox_hh_ai`, all
      from `ls_frame_ai` alone.
    - DONE (root rebuild 2026-11-02): `aud_w` = AudioInv is lvl_w's 8th clause
      (`AudioInv.aud_w_eq`), carried by every phase: `LevelKeep.aud_w_fx` for footprints off
      ls_ids; LevelWalk's walker has the store-value check (`AudioWire.ai_store_ok` in
      `lv_store_ok`, `lfun = lfun_of /\ lfun_ai`, `lv_stmt_ai`); HoleX keeps the non-audio
      part and NaSplit takes AudioInv from `hitbox_hh_ai`. Boot: `aud_chk` inside
      `pin_chk` at m11. Both capstones' Hls is `AudioInv.ls_contract_ai`; no spine file uses
      `ls_frame` (ObjFrame / ObjAct are kept roots, off the capstones; CamFootInst moved to
      `ls_frame_ai` in (a) and is on the spine).
    - InRange's floor height is CONDITIONAL since the rebuild: `FLB h := h = -11000 \/
      -8192 <= h` (hits from `FloorLow.wmotr_floor_dp`); use `FLB_low` where -11000 is
      needed. pos / gfx stay at -11000.
    Left labeled.
    Mario's render call and
    `apply_mario_platform_displacement` (platform_displacement.c, TU 45) are REAL calls whose
    GOAL-1 and Φ carries are proved (`RenderKeep.render_keeps_phiw`, `PlatformKeep`, 2026-10-23);
    their narrow premise `surf_apart` (Mario's surfaces not in a written global's block) is PROVED
    from Φ since 2026-10-26 (`RenderKeep.surf_apart_ffw`); and `plat_still` (the ridden platform is NULL or has zero angle velocity; FOUND: a rotating
    platform moves pos[1], so the old "y unchanged" platform spec was false of the real body).
    Since 2026-10-24 `plat_still` is no longer a step premise: it is TRUE in WMotR (only the !
    boxes and cannon lids own surfaces; `AngleVelCensus` finds no angle-velocity store on them),
    proved at the boot witness (`StartSat.plat11`), and carried as the last clause of the labeled
    objects spec `seg_rest_spec` (2026-10-26: that spec is GONE, see the objects bullet below).
    `frame_step` now also has idle frames (no Mario update:
    pause, transitions, time stop). The cannon seat list is every home seat + 5k, k = 0..69
    (the base rises with Mario inside; the exact-home clause was FALSE), and lid floor ranges
    are widened 15 down (an opening lid sinks). `lvl_w` also carries `FfWorld.warp_w` (no
    pending same-level warp in NORMAL mode, no demo / credits, delayed-warp source node
    F0/F1/F3), which the level-phase spec needed (phantom ∀); the witness now ends with the
    real `sWarpDest.type = NOT_WARPING` store.
    OBJECTS (2026-10-26, `ObjPhase.v` / `ObjWorld.v`): the objects segment is ONE real
    `area_update_objects` call (`ObjPhase.objects_call`), with `execute_mario_action` as the
    hole (`HeightFrame.mario_hole`, filled by Hframe_action + seg_action_phi). Open, labeled
    rows over the real stages: (Hobj_blind / Hobj_fresh / Hobj_noref PROVED 2026-11-07, gone
    from both capstones: HeightFrame.obj_blind_linked12 via BlindKeep.blind_pc on
    Generic.ClosedFrame, obj_fresh_linked12, ObjPhase.noref_uo via
    Generic.ClightClosed.funcall_closed_sep; ObjLoop.call_il_nr replaced the per-object nr
    rows. RESTATEMENT, no new assumption: ObjPhase.noref ge b m = some flat closing
    injection maps every symbol and drops b (was: no byte names b). Reason: CompCert's
    external-call properties speak only of readable bytes of mapped blocks, so the
    raw-bytes form cannot cross an external call. Every use site needs only "unmapped by the
    closing injection": stores into b, int / symbol-pointer stores elsewhere, fresh allocs,
    and reads of mapped blocks. Reusable: ClosedFrame.cf_load / cf_reach / cf_closed (a
    change confined to an unmapped block), BlindKeep's per-component keeps; history:)
    (2026-11-07 FOUND + REPAIRED: Hobj_noref was over noref b alone, b possibly the next
    fresh block, a phantom forall; now over ObjPhase.nrv b, b allocated; UnloadKeep carries
    filler's nrv through its body and uses the row for unload_deactivated_objects_in_list),
    (2026-11-07: Hobj_debug is PROVED, HeightFrame.obj_debug_linked12 from
    DebugKeep.debug_keeps, the walks of the real debug calls; pins sDebugPage = 0 and
    gDebugInfoFlags bit 0 clear live in ObjWorld.ow_debug, checked by ow_chk at boot;
    DebugKeep.dlsc_keeps shows clear_objects' flag store keeps bit 0 clear. Ltac gotcha:
    destruct patterns with fixed names inside a walk tactic clash with names already in
    context and fail silently inside first [..]; use fresh names.)
    (2026-11-07: Hobj_collisions is PROVED, HeightFrame.obj_collisions_linked12 from
    CollWalk.detect_keeps, the walk of the real detect_object_collisions; each store is kept
    by CollKeep.coll_store_pc (via RenderKeep.k_all_wc, PollKeep.obj_w_slots_c, FfWorld
    ffw_rebuild_ch). Clight note: ltac:(...) arguments run eagerly, left to right, so put
    the exec / eval hypothesis first in walk lemmas.)
    (2026-11-03: Hobj_unload narrowed; the loops are PROVED, HeightFrame.obj_unload_linked12
    from UnloadKeep.unload_outer + UnloadLoop.inlist_ok via UnloadRows; the real
    unload_object keeps mem_ok / PhiW / a_down / obj_w, UnloadPc.unl_row_proved (sharp
    footprint UnloadSharp, RenderKeep's owinq, UnloadOw.obj_w_unload, PermWalk over the call
    tree), and plat_still since 2026-11-06 (FOUND phantom: plat_still allowed a
    misaligned gMarioPlatform; REPAIRED: plat_al pins it to a slot, boot-checked); and
    since 2026-11-06 the respawn OR into a SpawnInfo cell of P too (UnloadSi.si_row_proved):
    Hobj_unload has NO row left.
    Hobj_unload groundwork 2026-11-03, `ObjUnload.v`, kept, no spine consumer yet: the
    real deallocate_object walked -- dealloc_rings (ObjRing surgery: l1++k::l2 -> l1++l2,
    fs -> k::fs), dealloc_ok (Clight body, only ObjAlloc.RCELL cells change), dealloc_real
    (linked, from ow_rings / ow_free / ow_part NoDup; gfx_ok rides through).
    `UnloadObj.v` (kept): the real unload_object -- unload_ok (fx stores, the sound
    call, grc_ok / gac_ok, the flag RMWs, dealloc_ok: k to the free list, gfx_at kept,
    activeFlags 0, footprint UK = slot k's non-link bytes + graph/list link cells +
    the sound blocks) and unload_real on the link; the sound leaf is PROVED by
    AudioWire's walk (uai_ssfs: stop_sounds_from_source / update_background_music_
    after_sound / cai_bbmf, footprint ws_u, AudioInv kept), no new premise.
    `UnloadLoop.v` (kept): resp_walk (set_object_respawn_info_bits: no-op, or one
    Mint32 / Mint16unsigned int store through respawnInfo for type 1 / 2) and inlist_ok
    (the in_list while loop over the real ring, generic in a world W kept by the
    gCurrentObject store + a respawn call + an unload call on an INACTIVE slot; invariant
    = split l1++l2 of ring i, obj = head of l2, since next is read before the unload).
    Still open for the row: the outer loop over sObjectListUpdateOrder (ObjLoop NT
    template: filler alloc via Hobj_fresh/blind, ow_order), and the per-slot Pobj keep that
    instantiates W (mem_ok via AudioBodies.sp_stop_sounds_from_source, PhiW past the
    respawn OR into P, obj_w with the ring change))
    (Hobj_stores PROVED 2026-11-03: obj_stores_linked12 / ObjStores.stores_safe, every
    update_objects store block classified by vm (uo_sok); rests on obj_blind_linked12 (proved) for the stack
    stores. Reusable: ClearKeep.gstore_core_p takes a pointer to a SafeB-if-bg-is global;
    ObjStores.store_same_ptr, ObjPhase.noref_store_in / noref_store_sym)
    (Hobj_counter / Hobj_ctr PROVED 2026-11-03: obj_counter_linked12 / obj_ctr_linked12,
    ClearKeep.gstore_keep; gone from both capstones)
    (Hobj_surfaces PROVED 2026-11-03: HeightFrame.obj_surfaces_linked12 / ClearRun + ClearKeep,
    the real clear_dynamic_surfaces; gone from both capstones. Reusable: ClearKeep.gstore_core =
    a store into a global outside gs_bad keeps every Pobjl clause but obj_w -- the tool for
    Hobj_ctr / Hobj_counter; PollKeep.obj_w_slots_g takes the counter / partition keeps apart)
    (Hobj_mplat PROVED 2026-11-03: HeightFrame.obj_mplat_linked12 / MplatKeep, the real
    update_mario_platform; FOUND + REPAIRED on the way: ow_surf_obj covered partition cells
    j < 1536 only, find_floor names heads by any offset; now every word, boot-proved by
    StartSat.part_cells_of + Generic.MaxPerm);
    Hcam_ow_res (2026-11-02, step (a): Hcam_ow_fp is a LEMMA, its ow_ids globals PROVED by CamRows.cam_ow_globals; the residual row keeps Mario's 5 object cells only; surf_keep FOUND FALSE as stated 2026-11-02 (list nodes unbounded), REPAIRED + PROVED 2026-11-03 (CamRows.cam_surf_keep), see the level rows; Hcam_ow PROVED by obj_w_unch). PROVED 2026-10-26:
    Hplat_keep (plat_keep_linked12), Hlvl_ow (lvl_ow_linked12: pre_eff / post_split footprints
    + Hcam_ow), Hrender_ow (render_ow_linked12: render_eff + PollKeep.obj_w_slots). Proved: the walk of update_objects' body, the clock
    calls, objects_keep, the platform call inside. B2 DONE (ObjLoop.v): update_terrain_objects
    and update_non_terrain_objects are PROVED (update_objects_in_list, both per-list loops over
    obj_w's rings, the list heads, sObjectListUpdateOrder -- now an obj_w clause, ORDER) from
    the per-object rows Hobj_step_terrain / Hobj_step_nonterrain (given the hole; the real
    loop body up to cur_obj_update() keeps Pobj and leaves the node in its ring) and Hobj_ctr.
    Next, B3: discharge the per-object rows by stepping cur_obj_update.
    B3a (ObjCensus.v, 2026-10-26): FOUND FALSE the C comment "no unimportant objects spawn":
    5 list-12 allocators in WMotR's closure; the 3 water ones (Bubble, WaterDroplet,
    SmallWaterWave) can move the walked node into list 8, which is UB (the walk reads list
    8's head as an Object), not a hang. So the ring rows must exclude it via no-water
    (FfWorld.env_w), not weaken to "or moved".
    B3a-2: obj_w clause DRY12 (`ow_dry12`, accessor = the record projection): ring-12 slots
    run ObjCensus.live12 scripts (list-12 minus water movers, all DRY); proved at boot by
    ow_chk. Next: carry DRY12 through the step. Gate the spawners of the water movers:
    - object_step's obj_splash: find_water_level = -11000 and object y >= -11050;
    - Mario's water particles (sParticleTypes): env_w;
    - koopa shell: the wing-cap boxes' behParams.
    B3 (i) CMDTAB: obj_w `ow_cmdtab` (BehaviorCmdTable = its initializer; ObjCensus certifies
    it is read only in cur_obj_update, never written, address never taken); proved at boot.
    Next (ii) CMDPOS (BhvVM.v: the script VM's 741 reachable states; obj_w `ow_vm`), then
    (iii) the cur_obj_update stepper.
    B3 (ii) CMDPOS DONE: obj_w `ow_vm` (slot = a reachable BhvVM state; FOUND: script_ok
    allowed opcode >= 56). PERF TRAP: BhvVM.vm_tab must never be reduced by tactics or by
    kernel conversion (it runs the VM). `Local Opaque` it, and state the soundness lemmas
    over an arbitrary list, as in ObjWorld.vm_b_sound_gen. Never `Eval vm_compute` it into a
    Definition: the readback takes 200 s.
    B3 (iii-a) census: field bytes < 0x50, model ids < 256 at every reachable state.
    FOUND (vacuity): bobomb_seg8_anims_0802396C is unlinked (size-0 extern), and the PLACED
    bob-omb buddy ANIMATEs from it, so the object phase is Clight-stuck while the buddy lives.
    REPAIRED: the level-data TU links the 5 closure anim tables (clightgen level-data rule
    extended); systematic guard BhvVM.closure_data_linked (every closure gvar defined
    non-empty in the link) + vm_data_args_linked. REPAIRED 2026-11-02 (Step B): the witness
    holds WMotR's placed objects (OBJECT commands, macro list, area spawn infos).
    Objects agent queue (resumed 2026-11-01).
    1. DONE 2026-11-01: x/z accessors WMotRLevel.wmotr_pole_xz_list / wmotr_cannon_xzy
       (+ _proj, _box lemmas), WMotRWorld.O_POSX/O_POSZ, pole_xz_ok / cannon_xz_ok, carried
       in ObjWorld.kind_ok; ObjWorld.kind_ok_eq (PollKeep.kind_eq uses it). B-xz threads
       them into used_ok.
    2. Real-order macro witness: in StartTerrain.wchk, pass wmotr_seg7_macro_objs as
       load_area_terrain's 4th arg (probe: Done, 26 macro objects, Mario lands in slot 26 =
       offset 15808, and outside f_ids only gNumCalls is written -- add it). Put Mario's
       slot behind an offset accessor (s_chain bo 36, the bm 136 store, bo_chk, frame_ok,
       StartSat's ~15 slot-0 uses, frame_runs' Vptr bo 0). Add the obj_w clauses COLL (at
       most 7 boxes and 2 lids; wall positions) and SURF_OBJ (dynamic surfaces' object is
       NULL or has angle velocity 0x23..0x25 = 0; AngleVelCensus). Check them at boot AND
       on the memory after the first area_update_objects. Probe file:
       scratchpad WitProbe.v (a parameterized copy of wchk).
    3. LINKED 2026-11-01: wmotr_script.c + level_script.c are TUs 52/53 (2.4: gAreaData
       table entry, readonly-false level-data declarations; size0 render-path class;
       FOUND+REPAIRED: LevelScriptJumpTable made the void(void) level_cmd_* handlers
       address-taken and blew ActWriterCensus.clos up to 2423 with spurious action events;
       ActWriterCensus.dispatch_confined excludes a reader-confined dispatch table, clos is
       2217 again; FnPtrCensus admits level-script CALL words at LevelScriptFunc type).
       OPEN: run the real level_cmd_place_object
       per OBJECT command (sCurrentCmd / sCurrAreaIndex / sLevelPool set; command offsets
       vm-decoded). Mario then lands in slot 34. TRUST line: "the dispatcher is not run; the
       OBJECT handler is".
       2026-11-02 progress: Mario's slot is behind StartTerrain.MARIO_OFF (still 0 on the
       current witness; StartSat proved against the accessor via mario_off_u). ObjWorld's
       checkers now CHECK action-table / hidden-star / pole / cannon clauses instead of
       rejecting those objects (act_b, red_b, kind_b + pole_b / cannon_b / *_xz_b). Probe of
       the real order: Mario at 20672; ow passes after the checker fix; changed globals to add
       to f_ids: gCurrActNum, gNumCalls, sCurrAreaIndex, sCurrentCmd, sLevelPool.
       FOUND + REPAIRED 2026-11-02: select_gfx_pool had NO CompCert execution
       (set_segment_base_addr's mask on a pointer); approved identity shim (TRUST 2.2,
       SegTableCensus); UcKit kp_stored kW now accepts a SafeB pointer value.
       DONE 2026-11-02 (Step B): StartTerrain.wchk runs select_gfx_pool, lvl_objs (level pool,
       AREA/act stores, real level_cmd_place_object per OBJECT command), load_area_terrain
       with the macro list, area_spawn, Mario at MARIO_OFF = 20672 (slot 34); f_ids +10.
       DONE 2026-11-03 (Step C): the pieces are replaced by the real entry
       (`StartTerrain.entry_g`, see the GOAL 2 paragraph); `lvl_objs` / `area_spawn` /
       `cam_chain` / `s_chain` are gone.
       StartSat.frame_runs now exhibits the WHOLE HeightFrame.play_frame_step from the
       witness (frame_w / frame_whole_of; no segment stuck), with obj_w + ctr_ok after the
       objects phase and at the frame's end.
       FOUND (rows false over unpinned pools) + REPAIRED in part: obj_w core gains ow_spool
       (pool pins SP_OFF 58608 / NP_OFF 2592, size 2300, NS 1352 / NN 2908), ow_surf_obj,
       ow_coll (<= 7 boxes, <= 2 lids, box positions). ctr_ok (counter bound) is
       frame-boundary only.
       REPAIRED 2026-11-02 (surface counter): obj_w gains ow_ctr / ow_ter (budget sdyn by
       the RUNNING script: box 12, lid 2; list 9 sums <= 88; meshes pinned). ObjPhase is
       staged: Hobj_surfaces yields Pobj /\ post_clear; Hobj_terrain takes it (PROVED:
       ObjLoop.terrain_keeps_ix, cursor-indexed bud via ring_i_order). Terrain rest row is
       now ObjStepSplit.ter_rest_row (vbud premise, ter_post (a)-(d) claim).
       FOUND: single-P terrain row false (counter NS+88, no time stop, box adds 12).
       FOUND: per-step node bound false over unpinned transforms; nodes stay ctr_ok-only (open).
    4. Collision census: DONE (CollisionCensus.v, 2026-11-02).
    5. B3 (iii) stepper; the Hobj_step_act route (census_value + per-step footprint +
       set_mario_action walk); the ow_act carry.
       Control layer DONE (BhvStep.ctl_step, 2026-11-02): the 10 control opcodes vs their
       generated handlers. Kit: push_call / pop_call (real stack push/pop), Vcmd / Vstk
       (cells split), norm_off (the trap: cbn / injection expand 4 * Z.of_nat i into a
       match, so `remember` the offset first). DELAY + the dispatch loop DONE
       (BhvStep.dloop_ctl: open premise = the non-control opcodes' cmd_row_op).
       PERF TRAP: never `eauto`/`auto` (nor `destruct` of a term shared with) a goal or
       context holding `In _ vm_tab` -- it unfolds vm_tab (hangs). Use explicit witnesses.
       Same trap at Qed: never name a list computed from vm_tab as its own constant (the
       kernel converts it by evaluating vm_tab); write `sdedup (map v_s vm_tab)` out
       (BhvStep.scr_b_l). And `congruence` near words/vm_tab cost 300s (removed).
       dloop_used: only the 28 USED non-control opcodes' rows are open (vm_used);
       scr_b_sound is the decidable scr_ok check. DONE 2026-11-03: scr_ok is obj_w's
       `ow_scr` (ObjWorld 3d; BhvStep's names are notations), vm-checked in ow_chk at boot;
       keepers take "no script block changes" (scr_ok_ext; fx_obj_w / cam / plat / render).
       VM segment DONE (BhvStep.seg: copy-in + DLOOP + copy-out, seg_is_real; Vo = ow_vm's
       shape). DELAY_VAR row DONE; SET_INT row DONE from the pinned set_keep (kit: lv_raw,
       ev_w0, fld_eq, raw_addr -- reuse for the other field commands). Written (op, field)
       pairs at reachable states: 13:{7} 14:{10,12,18-21,67} 15:{16,19,26} 16:{5,18-20,26,29,
       42,47,61} 17:{1,3} 19:{16} 20:{10,27-29} 21:{27} 31:{6,7,8} 51:{22, parent} 52:{26};
       obj_w reads 6/7/8 (pos), 42 (interact type), 27 (HSCOUNT cell) -- pin values there.
       SET_FLOAT row DONE; premises bundled as row_keeps. set42: field 42 is written only
       by bhvPoleGrabbing (POLE) and bhvCannon (CANNON_BASE). PERF TRAP again: a named bool
       over vm_tab (chk42) hung set42's Qed -- state vm-checks inline.
       ADD_INT, OR_INT, ADD_FLOAT rows DONE (ev_raw_rd / ev_raw_rdf: the read kit).
       SUM_FLOAT, DEACTIVATE, SET_INTERACT_TYPE rows DONE. FOUND: bhvKoopaShellFlame
       (INTERACT_FLAME) was in vm_tab; BoxCensus resolves the boxes' bparams and proves the
       shell / flame outside WMotR's real spawn graph (sit_kind). Obligation for obj_w: the
       SCRIPT domain narrowed to BoxCensus.wmotr_closure_b; Mario's slot stays in bhvMario.
       PERF TRAPS: `tauto` near `In st vm_tab` (544s); `repeat rewrite PTree.gso` hung --
       use counted `do N`. Random rows 19/20/21 DONE (ru16_call / rf_call: the RNG only
       touches gRandomSeed16); 51 DONE (par51_ok: parent is a pool slot -- obligation for
       obj_w via the spawn rows); 52 DONE (only the flame reaches it). FOUND+fixed: Hoc
       bounded oc at 40960 (68 of 240 slots). Trap: `cbn` will not unfold sem_cast
       float->int when Float32.to_int is blocked -- state the cast as a local lemma.
       33/53 (gfx flags, GFL kit: lv_gflags / ev_gflags), 35/43 (hitbox), 45 (home;
       lv_rawf_any / raw_cidx: asF32 at any index) DONE. Traps: `auto` / `ltac:(.. auto)`
       near `In st vm_tab` hangs (use or_introl / explicit splits); `eq_refl` for a
       `typeof ?a = ...` premise must come AFTER the hypothesis fixing ?a; `pkill -f X`
       kills its own shell (exit 144) -- kill by PID.
       48 (physics; ev_wk / ev_wkv: script word k), 39 (lv_rawvp: asVoidPtr[field]) and 42
       (collisionData via s2v_call; coll_pin reads it) DONE. Trap: `repeat (rewrite
       PTree.gso by ..)` under an evar goal hung -- use counted `do N`.
       50 (SCALE: real cur_obj_scale, fun_oh / lv_scale) and 0 (BEGIN: cohb_call, cmp_ne,
       positive begin_ok) DONE. Traps: `cbn in *` in a section with G hangs (use kill_r);
       a void callee's call_inv ends `-> & _`.
       12 (CALL_NATIVE) DONE as a SPLIT: ObjSelf generalized to SFR' (XA allow-list of
       globals + nb0, XB protected own cells; None / [] = old kSelf); ObjFrame 5b walks
       self_tab_n (134) under allow_n / XBn; BhvStep: bulk 35 natives at generic states by
       native_bulk + ONE keep sfr_keep, residual native_res (59 generic + 13 special).
       OPEN in sfr_keep (Hseg): INV must tie kind_ok's POLE / CANNON_BASE pins (keyed on
       oInteractType) and surf_obj_at's ANGV pins (keyed on surface ownership) to the
       special scripts, else a generic slot with such a type would make the keep false.
       PERF TRAPS: `apply filter_In` / `exact` on a hypothesis about a COMPUTED list
       (nat_bulk := filter .. cn_gen) hung (elaborator / kernel unfold the list); test
       membership by the generic predicate (has_null fid self_tab_n) instead.
       `congruence` with a computed list in context: 127 s (use rewrite; discriminate).
       DONE 2026-11-03 (spawn footprint, part 1): ObjRing.v -- declarative accessors for
       ObjWorld's computed walks (chain / ring_enc / ring_i_iff / rings_iff / fchain /
       free_list_iff; chain_app / chain_ext; alloc_rings: the 5-cell tail insert gives
       rings' = upd rs i (l ++ [k]), free' = fs). Shared with Hseg's deallocate (its own file
       importing ObjRing). ObjAlloc.v -- the REAL try_allocate_object, geo_remove_child,
       geo_add_child walked: gfx_at (= ow_gfx) is kept by every graph store (gfx_store),
       grc_ok / gac_ok, try_alloc_ok, and try_alloc_real on the linked program: premises are
       exactly ow_rings / ow_free / ow_part's NoDup / ow_gfx; result: empty list -> NULL and
       memory unchanged, else head k appended to ring i, free list popped, gfx kept, only
       link cells changed (AKEEP). Wired via BhvStep's Require; consumed by the spawn rows next.
       NOTE (phantom forall): ObjSpawn.spawn_fr quantifies over every SI/GV memory, so as
       stated it is FALSE (a free-list head in P gets its fields written); its discharge must
       add the obj_w premise (the free list is disjoint from P) -- now provable from
       try_alloc_real + ow_part. ObjSpawn is a root that nothing consumes.
       Traps: an `ltac:(..)` argument is elaborated BEFORE later arguments unify, so put the
       hypothesis that fixes the evars first (or pass the index explicitly); `injection` of
       `Some (Vptr ..) = Some (Vptr ..)` already splits both fields; Archi.ptr64 is opaque
       (destruct the `if` or use a Local Transparent section).
       DONE 2026-11-03 (spawn footprint, part 2): ObjCreate.v -- the REAL allocate_object.
       A slot-store walker (fx / fxl, fx_sound): stores through the fresh slot temp at
       constant offsets (ObjSelf.lad), temp sets and ifs keep VALUE FACTS (chunk, offset,
       constant or the slot's own pointer, kept symbolic as SSelf so the lists stay closed and
       vm-computable) and change only the slot's non-link bytes (KP). By hand: the rawData
       zeroing loop (zloop, 80 words) and mtxf_identity's real math_util body (mtx_ok, two
       strided loops, 64 bytes). alloc_ok / alloc_real: premises = ow_rings / ow_free /
       ow_part NoDup / ow_gfx and the four symbols; result: EITHER the free list was empty
       (NAMED: find_unimportant_object / unload_object or the endless loop; nothing claimed)
       OR head k popped into ring i, gfx kept, returns slot k, unchanged outside link cells
       and slot k, and alloc_facts (101 cell values: activeFlags 0x101, parentObj = self,
       prevObj / platform / collisionData / respawnInfo / throwMatrix NULL, bhvStackIndex 0,
       respawnInfoType 0, rawData zero but words 5 / 62 / 63 / 67 / 53 / 70 / (69 dropped:
       the TTC branch)). Pool-never-fills (coordinator's ask): not attempted yet; needs a
       live-count clause carried by every spawn row (length (concat rs) <= N < 240).
       Traps: an `ltac:(..)` with an `_` for a later-unified argument runs vm_compute on an
       evar goal -- it blew memory (RC 137); give every argument explicitly. Unifying
       `ffacts .. <literal statement> ..` against `ffacts .. AR1 ..` made the kernel
       evaluate the walker lazily (RC 137): `change` the exec hypothesis to the named
       statement once (AR1) and cut it with vm-proved split lemmas (AR1_split ..).
       `inv` on an eval substitutes `fs = k :: fs'` (the equation disappears).
       DONE 2026-11-03 (spawn footprint, part 3): ObjMake.v -- the REAL create_object
       (create_real): the list index read off the script's first word (bhv_list w: BEGIN's
       byte 2, else 8), objList = gObjectLists + index (ow_gol), alloc_real, curBhvCommand /
       behavior := the script pointer, ACTIVE_FLAG_UNIMPORTANT for list 12 (activeFlags
       0x111). Lists 4 / 5 / 10 (snap_object_to_floor -> find_floor) are EXCLUDED by a
       positive premise (bhv_list w <> 4 / 5 / 10), to be discharged per spawned script.
       ObjGeo.v -- geo_obj_init on the slot's GraphNodeObject (geo_ok): vec3f_set
       (BodyFrame.v3set_frame), vec3f_copy / vec3s_copy (v3c_frame, new, byte-precise 12-byte
       windows), then the tail through the slot walker; only non-link slot bytes change.
       ObjOrigin.v -- the REAL spawn_object_at_origin (origin_real): segmented_to_virtual
       (memory.c's body, the identity), create_real, parentObj := parent, areaIndex /
       activeAreaIndex (killed: the parent's values are not tracked), geo_obj_init. Result:
       create_real's disjunction (empty free list NAMED) with origin_facts. No new trust.
       Traps: `rewrite !PTree.gso by RA.neq` on a bind_parameter_temps chain over
       create_undef_temps hung (>10 min); rewrite the exact number of times. `apply filter_In`
       against `kill .. alloc_facts` made unification compute the walker; prove membership
       through a lemma generic in the list (cf_gen) and instantiate. `inv` on an eval of a
       temp substitutes the le equation away (subst it first, then gss).
       DONE 2026-11-03 (spawn footprint, part 4): ObjCopy.v -- fcall_fx (a callee whose
       body the slot walker accepts, first parameter = the slot) and cpa_ok
       (obj_copy_pos_and_angle on a fresh slot). ObjChild.child_real -- the REAL
       bhv_cmd_spawn_child: model / behavior read from gCurBhvCommand[1] / [2], origin_real,
       cpa_ok, gCurBhvCommand += 3 (load gives cs, co + 12), returns 0; unchanged outside
       link cells, slot k and gCurBhvCommand. Premises add the command pointer and its
       word 2 = the child's script pointer. No new trust.
       DONE 2026-11-03 (row 28): BhvStep.row_spawn_child -- cmd_row_op 28 from
       child_real; sc_w computes the child scripts (lists 6 / 8 / 12) by vm; child_real now
       pins parentObj = gCurrentObject (no forall pv). Premises sc_pre / sc_free (pool
       exhaustion, NAMED) / sc_keep joined row_keeps; 28 is in done_ops.
       Traps: `auto` on a goal with `In c (map v_s vm_tab)` hangs (unfolds vm_tab) -- use
       explicit conj; destruct of a non-dependent subterm rewrites the goal, so use eq_refl.
       DONE 2026-11-03 (row 55): ObjDroplet.v -- wd_real walks the REAL
       bhv_cmd_spawn_water_droplet -> spawn_water_droplet (spawn_object, then every params
       flag branch). fxc = the slot walker plus calls and returns: seed callees (random_*,
       find_water_level) touch only gRandomSeed16, and slot callees go through fcall_fxc.
       BhvStep.row_spawn_water_droplet adds wd_pre / wd_free (NAMED) / wd_dp / wd_keep to
       row_keeps; wd_dp (params byte 4 = &bhvWaterDroplet, dparams_init) is batched for
       the StartTerrain recheck. Route 1 (believed unreachable: terrainSoundAddend guard)
       is in the row comment and TRUST as a note only.
       DONE 2026-11-07 (row 40): ObjAnimate.goia_real (geo_obj_init_animation: nothing,
       or the 4 animInfo cells; s2v_any = segmented_to_virtual on any value) and
       BhvStep.hd_animate / row_animate; an_keep joined row_keeps; 40 is in done_ops.
       Traps: `inv` on an Eaddrof eval leaves a spurious eval_lvalue (Eaddrof) goal, and it
       substitutes remembered names (I4, w) away; f_equal on Vcmd goals took 13 min (use
       padd_repr); a cbn'd cast leaves match-junk in temps, so `change` it to the clean
       int; pointer + int: ObjAnimate.padd_inv (cbn on Archi.ptr64 hung).
       DONE 2026-11-07 (row 30): ObjFloorH.ffh_foot (find_floor_height: footprint = the
       three find_floor statics, perms kept; over FloorList.ff_value_contract with
       avoid = statics + the local) and BhvStep.hd_drop_to_floor / row_drop_to_floor;
       dtf_ff (INV -> ff_ok) + dtf_keep joined row_keeps. ALL used opcodes are done
       (used_done, vm); dloop_done / seg need only row_keeps. Traps: check.sh does NOT
       rebuild a stale dep .vo (probe the dep first); after call_inv the temps are
       `set_opttemp` (cbn it before gss); `exists _` does not work, use eexists.
       DONE 2026-11-07 (W1): BhvStep.cou_real -- the REAL cur_obj_update keeps INV and
       the slot's Vo state, from row_keeps + pre_keep + post_keep + inv_free (COU_PRE /
       COU_POST pinned by cou_split, vm); EnvSwap.exec_swap moves the segment out of
       the filler env. TRAP: a wrong `_` count before a named arg made Coq unify a
       vst with `In ?st vm_tab` -- a silent 20-min hang (count section args!).
       FOUND 2026-11-07: the field keeps took st from all of vm_tab, untied to slot k's
       script (bhvPoleGrabbing's SET_INT(oInteractType, POLE) on a generic slot breaks
       ow_cls). REPAIR STARTED: section `Qs` (closed under succs, Hqs_cl) threaded through
       cmd_row_op, every keep, dloop*, seg, cou_real; concrete Qs = slot k's family in W2.
       Trap: a section Hypothesis named like a proof's intro name ("HQs is already used").
       Concrete family: ObjFamily.Qfam s0 (7-bit class, fam_chk_ok vm over 95 scripts,
       Qfam_closed = Hqs_cl). TRAP: lemmas stated on the computed `cls` hang at Qed
       (kernel unfolds the lists) -- prove generic over the lists, instantiate.
       FOUND/REPAIRED: XBn lacked numCollidedObjs [118,120) (ow_ncoll reads it).
       TIE: obj_w's ow_tie (T1 tie_bhvs => sp_vm; T3 pole/cannon action => usedObj
       sp_vm), boot-checked (tie_b); Kbm lists gained bm 12 (Hcam_ow_res now also
       claims Mario's action; dead npc leaf under cam_w). Spawn keep: with the GFK.
       Stale-lid tie (Hcam_cannon_cutscene >= 143 frames + M1/M2 proved) and the
       value-tracking SFR' (discharging native_vals) come AFTER the step rows are
       wired; until then keep the stale-lid case out of premises (name the gap
       Hplat_stale_lid if the generic keep needs it).
       FOUND/REPAIRED: sfr_keep was false (SFR' carries no store values; MWF R7 /
       PhiW closedness) -- now takes nvals; natives' side native_vals (Hnative_vals).
       RenderKeep KEEP: type-only collided objects Qt (LDt / QtT; QU only in
       pole / cannon actions).
       INV_k (WMotRRequiresA/ObjInv.v, ON THE SPINE since 2026-11-07 via ObjStep): ghost form -- nb0 <= nextblock /\ cur /\ exists g, Pobjl g /\ Vo g st0 /\
       nextblock g <= nb0 /\ unchanged_on Pfr g m; Qk = Qfam (v_s st0).  PROVED:
       inv_frame, inv_cur, inv_scr (Hinv), inv_free, inv_entry.  DONE 2026-11-07:
       the EXIT, ObjExit.v inv_exit (INVk m' + Vo m' st' + Qfam -> Pobjl m';
       labeled HSafeB_scr only): through cut (nextblock g) m' -- g -> cut by
       MWF_real_transfer + closed_nvB, k_all_wc (Xs = [gCurBhvCommand]),
       obj_w_vm_swap; cut -> m' by NewKeep.v new_pc (Pc blind to blocks born
       later).  INV_k's clause narrowed to nvB scr_b (g's closing injection maps
       scripts, not every SafeB block).  DONE 2026-11-07: INV_k's row keeps moved to
       the ghost, ObjRows.v rows_k (ghost_keeps at GP := Pobjl /\ Vo st0 +
       rest_keeps at INV_k -> row_keeps INV_k, PV := SafeB): stores by gr_store, the RNG
       Psd and SFR' by fol (m1 with g's cursor + VM bytes), loads off the VM cells by
       fld_chk (vm); pbc_keep gained the parent's slot range.  nvB is READABLE-byte level
       now (footprint premises say nothing of unreadable bytes).  Still at INV_k:
       native_vals, native_res, sc_*, wd_*, an_keep, dtf_*.  TRAP: rewrite ! ... in H |- *
       rewrites one instantiation only (two different memories' contents) -- rewrite each
       occurrence separately.  TRAP: an Ltac body cannot name hypotheses it did not
       introduce (pass them as arguments).  TRAP: a lemma's unused section hypotheses
       are DROPPED at End (obj_w_vm_swap has no H0) -- passing args positionally
       then made exact unify In over vm_tab (>1200s hang); print the signature with
       About in a scratch file first.  Was OPEN: the
       exit swap (Pobjl m' from INVk m' + Vo m' st' + Qfam: RenderKeep ccl_at must
       skip VM cells [460,502); KEEP's PM; scripts SafeB via a GOAL-2-only premise
       HSafeB_scr DISCHARGED (2026-11-07) by SafeB_syms_ok (d) (behavior_data's
       globals SafeB; read through the accessors sbs_*, NEVER positionally) + vm
       check ObjStep.scr_bd_b; obj_w VM-swap
       keeper by Qfam bits -- DONE: ObjVmSwap.v obj_w_vm_swap, with
       ObjFamily's Mario bit (Qfam s0 st: s0 = bhvMario -> v_s st = bhvMario;
       own_chk vm-checked closure, mario_step / mario_frames)), the row keeps
       (ghost stores) and sfr_keep (nvals).  DONE 2026-11-07: BhvStep's frame has the
       VALUE side (PfrN = unchanged_on Pfr /\ nvB scr_b, byte level, every producer
       proves it via `nvc`; Hinv_frame takes PfrN; nvals is byte level nvB (PV m));
       INV_k's clause nvB (scr_b \/ SafeB) g m, ghost g = the frame-start memory, so
       R7 at exit rests on R7 g, proved from boot (coordinator 2026-11-07: no fresh
       R7 hypothesis).  TRAP: `eassumption` against a goal while `In st vm_tab` is
       in scope whnf-reduces In over the computed vm_tab (~115s per try); `nvc`
       matches store hypotheses syntactically.  TRAP: Ltac patterns
       `find_symbol G (v_s ?st)` do not match (projection form) -- match `_ _`.  TRAP: `Hypothesis H : In st vm_tab` in a Section costs ~115s
       per declaration (even List.In st BhvVM.vm_tab); `congruence` with such
       hypotheses in scope can take minutes -- rewrite + discriminate.
       TRAP: `apply in_map_iff in H as ...` on a vm_tab map hung >1200s; use
       proj1 (in_map_iff ..) in a small lemma.  `congruence` on two existsb facts
       over map v_s vm_tab took 114s; rewrite + discriminate is instant.
       DONE 2026-11-07 (ObjStep, WIRED): step_rest_row for both real loop bodies
       on nt_ls (rest_sa / rest_ts): gco store, gfx-flag stores (ObjGfl), cou_real
       at INV_k with ghost X := in ring (in_ring_tr).  Both capstones' row
       Hobj_step_rest_nonterrain -> Hobj_cou_nt : mario_hole -> cou_keeps nt_ls
       (per slot k / st0 / nb0: ghost_keeps + rest_keeps + pre_keep / post_keep at
       INV_k).  ObjInv..ObjStep use ClearKeep.Pobjc (= HeightFrame.Pobjl, convertible)
       so HeightFrame can import them.
       DONE 2026-11-08 (ObjStep, WIRED): the terrain rest row too (ter_rest_sa /
       ter_rest_ts), via rest_saX / rest_tsX generic in the ghost fact XF (xf_cou:
       carried at cou_real's exit; xf_st: across the loop's stores) with XF := XT =
       in ring /\ ter_abd m0 (ter_post minus the counter, ter_abd_tr composes).
       Capstones: Hobj_step_rest_terrain -> Hobj_cou_t : cou_keeps_t ter_ls (no hole)
       + Hobj_ter_ctr : ter_ctr_row (counter clause (c) only; census
       TerCtrCensus.ter_ctr_value: <= 1 load per update -- box 1, coin 0, lid 1).
       2026-11-08: ghost keeps bb / dr PROVED (ObjStep.bb_g / dr_g via ObjGfl);
       cou_keeps now asks ObjRows.ghost_keeps_r (23 left).  PLAN (coordinator OK):
       (b)/(c) extend OW.ccl + RenderKeep.ccl_at with the unread field windows the
       keeps write (vm census of reachable (opcode, byte2): setf 21,10,12,20,19,18,67;
       addi 19,16,26; set_int 29,47,42,61,26,20,19,18,5; ori 3,1; sir 16; srf
       29,28,27,10; sri 27; sumf 6-8; addf 7; la 38; pbc 22; atex 26; phys
       40,23,52,41,58,59; home 55-57; hb @504/508/520 (obj_w READS 508/520));
       (d) a GflX lemma (non-pointer store into a window keeps Pc), then pinned ones.
       sit / atex need obj_w's script domain narrowed to wmotr_closure_b, proved at
       the witness (else FOUND).
       2026-11-08 (b)-(d) DONE for the window fields: FieldWin.ucl (15 windows =
       fields 1,3,10,12,16,18-23,26,28-29,38,40-41,47,52,55-59,61,67) added to OW.ccl
       and RenderKeep.ccl_at; exactness pinned by FieldWinCensus (vm census
       win_fields_value, FieldWin.uwin_census).  ObjFld.fld_pc: a non-pointer store
       into [d,n) off every frame read keeps Pc.  PROVED at the ghost: setf / addi /
       ori / atex / home / phys / pbc (parent = a slot by par_ok) and set_int
       except field 42 (ObjStep.*_g; census lemmas win_op / set_op); set_keep is
       asked only as ObjRows.set42_keep.  ghost_keeps_r now asks 16.  NEXT: sir
       (needs GP across the RNG's Psd change -- the keep gives only unchanged_on Psd,
       no nvB for the seed block), srf / sri / sumf / addf (pinned reads 27 / 6-8),
       par51_ok (par_ok clause 2 needs runs = the VM script), deact, hb / hbo,
       la / lcd (pointer stores), scale, sit, set42, begin_ok, gsfr_keep.
       2026-11-09: SCALE PROVED (ObjStep.scale_g over ObjFldLo.fld_pc_lo: header
       bytes 16..96 of a non-Mario slot; not_mario_slot from ow_mvm + Qfam_mario +
       vm).  ghost_keeps_r asks 15.  FOUND FALSE (open, needs coordinator):
       set42_keep, hence Hobj_cou_nt / Hobj_cou_t (capstones VACUOUS): a pole's
       first update runs SET_INT(oInteractType, POLE) two commands before
       bhv_pole_init sets hitboxHeight (100, then SET_HITBOX's 1500; no WMotR pole
       is either; ObjRows.set42_pole_found), so kind_ok fails mid-update and the
       ghost Pobjl is not a loop invariant.  REPAIRED (pole) 2026-11-09:
       INV_k is state-indexed (BhvStep INV : vst -> mem -> Prop, Hinv_succ along
       VM edges, cou_real returns ext st'); pole window ObjInv.Wp = POLES@2,3,5
       relaxes slot k's type / hitbox cells (PPk); set / hb window cases PROVED
       (ObjRows.t_set / t_hb), set42_keep and hb_keep asked outside it (GPn);
       native_res at @5 re-makes the full ghost (obj_w pins OW.pin_ok T/C/P);
       exit never in the window (ext_nW).  CANNON REPAIRED 2026-11-09 (no new
       premise): addf_keep at bhvCannon@6 (ADD_FLOAT posY -340) was false at a
       phantom ghost already at lid - 340.  INV_k: prologue clause inP s -> inP st0
       (ObjInv.P_back) + third ghost kind GPL (slot k RE-ANCHORED at sL = CANS@7);
       ObjRows.t_addf re-anchors at word 6 via anc_keep, PROVED in ObjAnchor.anchor
       (poke cmd cell -> ObjExit.exit_pc; posY store -> CannonKeep.can_drop_pc,
       RenderKeep k_all_wc's new re-pinned class Qy; ObjVmSwap Hy0).  addf_keep now
       asked outside the prologue only (GPc); keeps at GPL = same rows at st0 := sL
       (ObjRows.gk_L).  x/z jitter RESTATED (cannon_xz_ok: entry + d, d in
       cannon_jit, same d for x and z).  FOUND native_res phantom at
       bhv_cannon_base_loop -- obj_w did not tie a cannon's pos to oAction /
       oTimer / oHome, so act_4 at k = 69 (y) or act_6 at d = -7 (x) left the
       pins.  REPAIRED 2026-11-13 (no new premise): obj_w pin carries
       ObjWorld.can_traj (by command-offset class ccls: can0 / can7 / can8 =
       traj_b tuples, oHome pinned; cells traj_offs; keepers call can_traj_eq;
       boot via ow_chk's can_traj_b; ObjAnchor.anchor / home8 re-anchor at words
       6 / 7).  traj_b's closure under the native + Mario's act-2 store is NOT
       proved (still inside native_res / act rows).  VACUITY WINDOW OPEN (sweep below):
       sweep list = BhvStep.cn_census (13 special + 59 residual).
       SWEEP 2026-11-13 (NativeSweep.v, spine census; NOTHING repaired): 79
       (script, word, native) sites.  CAPSTONES VACUOUS until these are repaired:
       - TRUE, premise false (11 sites): script not in live_bhvs, Qs = Qfam has
         it (dead_site_no_Q): jumping box + 10 cut box-content sites.
       - Computed: only bhv_exclamation_box_loop and the gated debug spawner
         reference a non-live behavior (unlive_reach_value); only the hidden-star
         loop and bhv_mario_update reach bhvStarSpawnCoordinates.
       - FOUND (census): box act 4 spawns by oBehParams2ndByte, unpinned in obj_w.
       - FOUND (reading, not machine-checked): box act 2 oPosY := oHomeY and act
         3's move (box_pos_ok); red coin loop counter 7 -> 8 and hidden-star init
         with no red coin slot (counter := 8) (red_ok); hidden-star loop at
         oAction 1 (spawns bhvStarSpawnCoordinates; oAction unpinned); lid init,
         also from the lid loop at timer 80 (cannon at the lid's unpinned oHome).
       - NOT DECIDED: lid's load_object_collision_model, bhv_pole_base_loop,
         Mario's three natives, 55 generic live sites beyond the script clause.
       - bhv_pole_init true by reading (pin P); cannon loop closure unproved.
       Repair shape (playground/objects_strategy.md): a table with THREE row
       kinds -- per-slot field pin by offset class (box byte / pos by action,
       hidden-star oAction, lid oHome), cross-slot count (red coins + counter),
       guard on a global / Mario's phase (coin #2, cannon-unlocked bit).
       (box_pos_ok: dropped 2026-11-14, see below.)
       SLOT TABLE 2026-11-13 (window STILL OPEN, no row discharged, no premise):
       pin_at's 5th conjunct ObjWorld.tab_at = forallb over slot_tab (script,
       cells, bool check), keyed by `runs` (cmd block).  Boot: ow_chk runs it.
       Keepers: ONE lemma tab_at_scr, called at PollKeep.obj_w_slots_h,
       ObjVmSwap (tab_v), UnloadOw (pin_at_eq'); ObjFamily class bits come from
       tab_scripts (Qfam_tab).  New FLAT row = slot_tab + tab_scripts +
       tab_cells (+ pin_offs if a new cell); no keeper work.
       - REPAIRED: hidden-star loop at oAction 1 (row 1: HSTARS slot has
         oAction = 0, counter < 8).  Closure of the loop under the row by
         reading only; transfer proof still inside native_res.
       - Still FOUND, now also against row 1: red coin 7 -> 8, hidden-star init
         counter := 8 (8 coins may be real play: needs the coin #2 guard).
         Mario's usedObj->oAction = 2 store (stale-pointer item) must keep row 1.
       - Still FOUND, flat rows cannot express: lid oHome, box pos by action,
         box byte (pin moves at a script word).  NEXT: move can_traj into the
         table as an offset-class row; generalize ObjAnchor's re-anchor once.
       2026-11-14 box_pos_ok DROPPED from coll_ok (RESTATED; window STILL OPEN):
       the clause was false in the real game (a hit box moves in act 3; act 2
       resets only oPosY).  Its one reader (lid ghost "not a box") only fed
       ObjVmSwap's re-proof of box_pos_ok itself, so nothing else changed.
       Box acts 2 / 3 are no longer FOUND cases.  obj_w pins no box position.
       Still FOUND: box byte (field 47 is a script window; SET_INT writes it in
       other scripts), lid oHome + cannon-unlocked bit, red coin 7 -> 8,
       hidden-star init (the two red-coin cases need a guard on Mario, i.e.
       GOAL 2's own height conclusion: a joint induction, not a local pin).
       2026-11-24 box byte REPAIRED (slot table row 2; window STILL OPEN): a slot
       running bhvExclamationBox has oBehParams2ndByte 0 or 7 (= BoxCensus.box_ids;
       ObjWorld.box_at), boot-checked by ow_chk.  Field 47's window (324,328) left
       the script-writable set (ucl_h / UWIN_H); census: only bhvSpawnedStar word 2
       SET_INTs field 47 and it is not live (ObjStep.set47_dead).  Transfer proof
       of the box loop stays inside native_res.
       - FOUND (NativeSweep.star_fam_sites_value / star_fam_referrers): live_bhvs
         still holds the star family (9 scripts, 13 live sites); script_ok admits a
         slot running bhvStar or bhvStarSpawnCoordinates, where native_res asks
         bhv_collect_star_init, which stores INTERACT_STAR and breaks KIND.  Not
         repaired yet.  Planned repair: cut the 9 family scripts from live_bhvs
         (their 13 sites become dead); the spawners are then guarded by row 1
         (hidden-star loop), by the open red-coin count (hidden-star init), and
         by Phi's R_noA action set (Mario's spawns; transfer proof stays inside
         native_res at bhv_mario_update).
       - Census (NativeSweep.reach_counts, closed_natives_value): of the 62 live
         residual natives, 12 reach no spawn/unload and do not read Mario, 42 can
         create or free a slot, 22 read Mario.
       - Still FOUND: lid oHome + cannon-unlocked bit, red coin 7 -> 8, hidden-star
         init, the star family.  Capstones still vacuous.
       2026-11-25 lid oHome REPAIRED (slot table row 3, ObjWorld.LID_ROW; not flat:
       keyed by command offset, lid_at; tab_at_scr's third premise).  Cursor <= 16
       (word 4, SET_HOME): oPos in cannon_lid_xyz; past it: oHome in it.  Boot:
       ow_chk.  INV_k's 4th conjunct ObjInv.HLk (real memory): an update started
       at or before word 4 and now past it has oHome at a lid position; set by
       ObjRows.t_home (home_lid, premise lidp_keep PROVED in ObjStep from the
       ghost's row); ghost_keeps' home premise now also asks v_i st0 <= 4 for the
       lid (home_g / kl_off).  Keepers: obj_w_slots_h KL, ObjFld.kl_win,
       ObjAnchor.kl_home, ObjVmSwap.tab_v, ObjExit.inv_exit (ext_lid: the lid
       exits past word 4), CannonKeep.  Open, inside native_res: the lid's own
       natives keep the clause.
       - Still FOUND: cannon-unlocked bit, red coin 7 -> 8, hidden-star init, the
         star family.
       2026-11-25 cannon-unlocked bit NARROWED (no new clause, no premise;
       NativeSweep section 6, module LidSpawn).  The bit is NOT 0 under no-A
       (generated Clight): check_npc_talk's READ_MASK is 0x2002 (A or B
       pressed), B_BUTTON sets INPUT_B_PRESSED (update_mario_button_inputs),
       render_dialog_entries advances on A or B, and bobomb_buddy_act_talk ->
       bobomb_buddy_cannon_dialog calls save_file_set_cannon_unlocked.  So the
       bit is not pinned.  The bit-set state is inside the EXISTING pins:
       lid_spawn_ok / lid_cannon_ok prove a bhvCannon slot at word 0 with
       zeroed oAction / oPrevAction / oTimer / oInteractType at a lid home
       (row 3 / HLk) satisfies kind_ok, act_ok and pin_at (pin C via
       cannon_xz_ok at jitter 0, rise step 68; can_pin; can_traj's can0).
       OPEN, inside native_res: that the real runs of bhv_cannon_closed_init
       (bhvCannonClosed word 5) and bhv_cannon_closed_loop (word 8, timer 80)
       produce that slot and keep the rest (spawn's list / gfx / parent cells,
       HLk, the lid's deactivation).
       - Still FOUND: red coin 7 -> 8, hidden-star init, the star family.
       2026-11-25 C1 star family RESTATED (a strengthening; closes nothing; no
       premise): ObjWorld.cut_bhvs = box_cut ++ star_cut (the 9 family
       scripts; star_cut_in_closure_b: they ARE reachable, cut by the
       invariant; star_cut_not_live).  Boot: ow_chk (StartTerrain) passes.
       Census now (NativeSweep): 79 sites = 24 dead + 55 live (51 natives);
       the 13 family sites are dead (star_fam_sites_value, star_site_no_Q).
       The false case MOVED into native_res: the natives that can spawn a
       member (star_spawners_value) must show they spawn none, OPEN:
       bhv_hidden_red_coin_star_loop (guard row 1), bhv_hidden_red_coin_star_
       init (guard: red-coin count, FOUND), bhv_exclamation_box_loop
       (bhvSpawnedStarNoLevelExit via the contents table; guard row 2), and
       Mario side bhv_mario_update (referrers general_star_dance_handler,
       act_exit_land_save_dialog, act_end_waving_cutscene,
       act_unlocking_key_door, act_unlocking_star_door,
       end_peach_cutscene_spawn_peach: guard R_noA; and
       bhv_spawn_star_no_level_exit, see the 100-coin star).
       reach_counts now (6, 38, 19).
       - 100-COIN STAR, OPEN (not R_noA-gated): interact_coin (Mario side)
         calls bhv_spawn_star_no_level_exit(6) when gCurrCourseNum is in
         1..15 and numCoins crosses 100, spawning bhvSpawnedStarNoLevelExit
         (generated/interaction.v, f_interact_coin).  The pin landed
         2026-11-29 (FfWorld.lvl_w_course = 23, lvl_w_course_not_main;
         proved at start and kept).  Still OPEN: closed only once a
         consumer lemma uses the pin at this site.
       - Still FOUND: red coin 7 -> 8, hidden-star init (now also: it spawns
         bhvStar, a cut script).  The star family is no longer a slot-kind
         case; it is the open spawn obligations above.  NO star-family spawn
         is closed.
       2026-11-29 C2 Mario's object oPosY: CLAUSE ADDED, boot-checked, keeps
       OPEN (NOT repaired; closes nothing; no premise; non-vacuity window NOT
       closed).  Slot table row 4 (ObjWorld: MARIOS = bhvMario, cell
       (Mfloat32, O_POSY = 164), my_chk; flat, in tab_scripts / tab_cells):
       a slot running bhvMario holds a finite f32 oPosY in [-11000, 2796]
       (Phi's bounds on pos[1]; mario_y_at, mario_y_real).  Boot: ow_chk
       (StartTerrain) passes.  Proved keepers keep it as an unwritten cell
       (tab_at_scr / pin_at_eq'); where a cannon base's ADD_FLOAT moves k0's
       oPosY, tab_at_scr_my asks the cell only at a bhvMario slot
       (ObjVmSwap.tab_v's HMy; CannonKeep: k0 runs bhvCannon).  OPEN, inside
       native_res: ("bhvMario", 9, "bhv_mario_update") -- the key keep,
       copy_mario_state_to_object stores oPosY := pos[1] after
       execute_mario_action (the hole gives Phi, Phi bounds pos[1]); bhvMario
       words 7 (try_print_debug_mario_level_info) and 11
       (try_do_mario_debug_object_spawn) not writing the cell; every live
       residual native site not writing gMarioObject's oPosY.  dtf_keep
       stays open; it asks nothing at Mario's slot (NativeSweep.mario_no_dtf).
       TRUST.md row 0.3's "Mario object y = pos[1]" is still ASSUMED.
       2026-11-29 C3 red coin #2: CLAUSE ADDED, boot-checked, keeps OPEN
       (NOT repaired; closes nothing; no premise; window NOT closed).
       ObjWorld.ow_coin2 (coin2_ok; NOT a table row: it says a slot
       EXISTS): a listed slot runs bhvRedCoin (script + oBehavior) at
       (2735, 3140, -3085) (coin2_macro: 2nd of 8 red-coin macros), active,
       INTERACTED (oInteractStatus bit 15) clear, parentObj = itself or a
       bhvHiddenRedCoinStar slot with counter < 8.  Flat.  Boot: ow_chk
       (coin2_b).  REDS joins tab_scripts (class bit only, no row).
       Keepers (coin2_at_ext): PollKeep, ObjVmSwap (HMy now MARIOS or
       REDS), UnloadOw.  OPEN: native_res bhvRedCoin@10 bhv_red_coin_loop
       (needs the COUNT form counter + live coins <= 8 to keep "< 8");
       bhvHiddenRedCoinStar@2 init, @5 loop; gsfr_keep at bhvRedCoin@5
       bhv_init_room, @7 bhv_red_coin_init; Mario's INTERACTED store
       (bhvMario@9, C4(ii)); other natives / open ghost rows.
       Still FOUND: red coin 7 -> 8, hidden-star init.
       2026-11-29 C3' red-coin COUNT: RESTATED (ow_coin2 = coin #2 /\
       rcount_ok /\ rc_tie), boot-checked, proved keepers keep it; NO site
       discharged; no premise; window NOT closed.  rcount_ok: for each pool
       slot j running HSTARS, counter(j) + #pending(j) <= 8 (rc_pend: runs
       REDS, parent j or itself, not done = flags bit0 or INTERACTED set).
       rc_tie: a listed REDS-runner has oBehavior REDS, in ring 6.
       rcount_lt8 / coin2_lt8: coin #2 pending -> parent counter < 8.
       rc_loop_step: the count survives bhv_red_coin_loop's stores (core
       only).  Keepers: rcount_same (PollKeep, ObjVmSwap), rcount_ext +
       filter_len_del (UnloadOw), rc_tie_ext.  OPEN: native_res at
       bhvRedCoin@10, bhvHiddenRedCoinStar@2/@5 (spawn keeps open);
       C4(ii).  Phantom gap at bhv_red_coin_init (pre-init coin with a
       foreign parent): the "pre-init => self-parent" pin reads the VM
       cursor, which ObjVmSwap's family swap cannot keep.
       2026-11-29 C5: FOUND + RESTATED (NOT discharged; no new premise).
       Precisely: gsfr_keep is stated per STATE (any generic st with Qk,
       not per native), so it was false at EVERY bhvRedCoin state of coin
       #2's slot (g1 = g with coin #2's oPosX changed is SFR'-allowed and
       breaks coin2_at).  Its only consumer, sfr_keep -> native_keep_of,
       applies it at a bulk native (has_null) of a generic state, and
       bhvRedCoin has none: bhv_init_room, bhv_red_coin_init, _loop all
       lack a nullary SFR' entry, so @5/@7/@10 were ALREADY native_res
       sites (the "@5/@7 under gsfr_keep" above was wrong).  RESTATED:
       bhvRedCoin joins BhvStep.sp_bhvs only (ObjWorld's CLS list keeps
       its seven: CLS as strong), taking its states out of gsfr_keep /
       sfr_keep / native_vals / ncn.  native_res's sites are unchanged
       (same 79 res_sites); no instance anything used was dropped.
       cn_census (92, 35, 57, 16; 1 shared = bhv_init_room);
       NativeSweep special live sites 12 -> 15 (class only).
       Same flaw elsewhere? No: every other slot obj_w reads outside XBn
       runs a special script already (HSTARS counter/pos, MARIOS oPosY,
       LIDS pos/home, BOXS byte, cannon/pole pins, act_ok oAction), and
       parentObj (104) is inside XBn.
       C5 also: rc_pend is PARENT-BLIND (counts every undone REDS-runner
       for every hidden star): stronger, true in the game (one star, 8
       coins), and bhv_red_coin_init's parentObj store no longer moves the
       count -- the C3' phantom gap's count half is CLOSED (rcount_lt8 now
       holds for every star).  STILL OPEN at @7: coin2_par after init
       when NO listed hidden star exists (parent := NULL); needs an
       existence pin for the star, not stated.
       2026-11-29 C6 hidden star: RESTATED (strengthened; boot-checked;
       proved keepers keep it; nothing discharged; no premise).
       ObjWorld.hsl_ok, 4th conjunct of coin2_ok: (1) a ring-6 slot runs
       bhvHiddenRedCoinStar (script + oBehavior), at (-160, 1950, -470)
       (its one OBJECT command, wmotr_script.v), activeFlags bit 0 set;
       (2) hs_tie: a listed slot with oBehavior = the star runs its script.
       Shaped on bhv_red_coin_init's search (find_nearest: list 6,
       obj->behavior ==, activeFlags != 0, != cur, dist < 131072): it
       finds a star (runs HSTARS, so rcount_lt8 gives counter < 8).
       Unconditional (no "counter < 8 ->"): the star deactivates only at
       counter 8 or init with 0 coins, both excluded while coin #2 is
       pending.  Boot: ow_chk (hsl_b).  Keepers: PollKeep, ObjVmSwap (HMy
       now MARIOS / REDS / HSTARS), UnloadOw (star active, not the freed
       slot), CannonKeep.  NOT yet inductive inside native_res: the star's
       @2/@5 and every residual native not clearing / moving it.  @7's
       keep itself (sqrtf distance, nearest pick, the store) stays OPEN.
       2026-11-29 C7 native_res PER SITE: premise SMALLER (no new premise,
       no new axiom; HeightFrame.v text unchanged).  ObjRows.rest_keeps now
       asks BhvStep.native_res_on .. NativeSweep.open_sites (53 sites;
       52 since C11, the pole's @9)
       instead of native_res (79).  NativeSweep.native_res_of_open
       rebuilds native_res from open + done (res_cover: every native_res
       state is a res_sites site) + dead_keep (24 dead sites, vacuous by
       Qfam -- RESTATED out, not new semantics).  DISCHARGED (proved, no
       hypothesis but linked12 + symbols; NativeDone.done_keep, passed by
       ObjStep to rows_k): bhvMario@7 try_print_debug_mario_level_info
       (sDebugPage = 0 via ow_debug, case 0 breaks: memory unchanged) and
       bhvMario@11 try_do_mario_debug_object_spawn (guard page == 3 fails;
       only its local filler is allocated and freed: PfrN, V kept).  Next
       site candidates: closed_natives (bhv_init_room at a generic slot
       stores oRoom := -1 in WMotR; needs a one-cell ghost keep).
       2026-11-29 C4(ii) InteractFoot.v (hooked via NaSplit; NOT on the
       capstone yet; closes nothing; no premise; na_open row stays OPEN).
       mpi_foot: run the generated mario_process_interactions from m0;
       memory moves only in FP (Mario's state minus held/ridden/marioObj;
       Mario's + collided slots minus 112..136 / oInteractType / script
       cells; non-kept globals; new blocks); action stays or is in
       mpi_acts (all R_noA).  PROVED: table dispatch (Hitab -> live_h, six
       handlers), mgco walk (mgco_ok, never NULL under Hcit), the loop,
       the straight-line rest (simp_ok), interact_coin (coin_hcon: the
       100-coin star branch is dead, course 23 via Hlvl).  Corollaries
       mpi_other_slot, mpi_script, mpi_kept_glob, mpi_action.  STILL
       HYPOTHESES (Section IF): hcon of five handlers (Hc_cannon Hc_pole
       Hc_breakable Hc_cap Hc_text), Hckpw, and the world at the call
       (Hmo Hcl Hncoll Htypes Hitab Hc0 Hcit Hlvl).  Hcit (cit bits name a
       collided object of that type) is new to the consumer: the copy in
       update_mario_inputs + detect_object_collisions' OR.
       2026-11-29 C4(ii) handler walk (InteractFoot.v; still closes nothing,
       na_open row still OPEN).  PROVED: cannon_hcon, pole_hcon (Hc_cannon /
       Hc_pole gone) by a computed checker hw_chk + hw_walk over the bodies;
       callees KM: srh/drop/sro (held/ridden NULL: dead), reset_mario_pitch
       (action tests false on R_noA); KS sma_ks = mario.c set_mario_action
       for sma_acts (switch empty / set_mario_action_cutscene no-case).
       New Section IF premises Hheld Hridden Hact0 (fworld facts).
       mpi_foot_w (Section IFW) discharges Hnb Hitab (MWF_real R0/R9),
       Hncoll Htypes Hheld Hridden (wmotr_world), Hact0 (action_sat),
       Hlvl (lvl_w).  STILL: Hc_breakable Hc_cap Hc_text Hckpw (audio /
       camera / wall callees), Hmo Hcl (slot alignment: object world),
       Hc0, Hcit (needs an object-world clause: cit bit t set -> some
       collided slot has oInteractType t).  The row needs the full post
       world, not a footprint: not attempted.
       2026-11-30 C4(ii) handler walk, breakable (InteractFoot.v; closes
       nothing on the capstone, na_open row still OPEN, no premise added).
       PROVED: breakable_hcon (Hc_breakable gone).  hw_chk gained switches,
       pattern callees KA (args m / o / any: attack_object by its own
       o-only lw walk, bounce_back_from_attack [m->action := 0x00800457 in
       mpi_acts], mario_set_forward_vel, bounce_off_object,
       hit_object_from_below) and global-only callees KG (AudioBodies.
       lw_walk, stores rooted at a non-mpi_kept global: play_sound,
       set_camera_shake_from_hit + shakes + random_float/u16,
       determine_interaction / mario_obj_angle_to_object / atan2s: no
       store).  STILL HYPOTHESES: Hc_cap (play_cap_music -> play_music ->
       seq_player_play_sequence -> load_sequence, NOT linked: an external
       with any memory effect; needs a premise, not attempted), Hc_text
       (push_mario_out_of_object: sqrtf = FPU premise TRUST 3.5 not in
       Section IF, address-taken locals, f32_find_wall_collision /
       find_floor), Hckpw, Hmo Hcl Hc0 Hcit.
       2026-11-29 CONTACT.  FOUND: na_open's interaction row is FALSE over
       fworld: pole_obj_ok admits the five high poles (base >= 3154),
       nothing ties a collided object to Mario, interact_pole checks no
       distance.  Clause (WMotRWorld): obj_contact = the two height tests
       of the generated detect_object_hitbox_overlap, false (binary32;
       sp3C > sp1C, sp20 < sp38 via Float32.cmp_swap); mario_contact = every
       entry of Mario's collided list is in contact.  XZ radius NOT carried
       (sqrtf value free).  PROVED: CollWalk.detect_contact (Pc m ->
       detect_object_collisions -> Pc m' /\ mario_contact; ghost Rp Pk:
       "Pk km \/ mct km" at gMarioObject's slot, a clear of list i drops i's
       slots from Pk, Mario is in list 0, every store keeps mct --
       hit_ok's two n++ add a contact partner).  Boot: StartSat.contact11
       (n = 0: VACUOUS, weak).  Payoff PROVED (WMotRWorld.PoleContact),
       mario_hb a HYPOTHESIS: contact_pole_low (high base >= 3154 > Mario
       top rnd(2796 + 160) = 2956), contact_pole_window (y in [base - 161,
       top] = [-2900, -1919]), collided_pole_low (world level).
       NOT CLAIMED ON THE FRAME (fworld/PhiW unchanged): false all-frame
       (copy_mario_state_to_object moves Mario's object after detection).
       The row stays OPEN and FALSE as stated.  To claim it at the
       mario_process_interactions call (owner files, NOT touched):
       (i) HeightFrame Hobj_collisions -> Pobj /\ mario_contact out
       (detect_contact supplies it); (ii) ObjInv INV_k / ObjStep / BhvStep
       carry mario_contact from the loop start to Mario's slot: the
       POLELIKE updates must not write Mario's oPosY / hitbox cells, his
       list cells, or a partner's oPosY / hitbox cells; (iii) mario_hole,
       Hseg_action_phi, Hobj_cou_nt, Hobj_step_act_nonterrain take the
       antecedent; (iv) FrameSplit xpre of mario_process_interactions gets
       mario_contact through mario_reset_bodystate (proved),
       update_mario_inputs (open row: its post would carry it) and the
       special floors (proved); (v) an ObjWorld table row for Mario's
       hitboxHeight in [0, 160] and hitboxDownOffset = +0 (mario_hb);
       (vi) TRUST 0.3's pos[1] = oPosY to move the window to m->pos.
       2026-11-30 NOTE (nothing changed): "hook CoinLink.overlap_no_contact
       into CollWalk.hit_ok" is NOT a task.  hit_ok has no hypothesis of its
       own (Section CW: linked12, symbols, sqrtf_spec = TRUST 4.1); it walks
       detect_object_hitbox_overlap's body itself and derives the exact
       binary32 obj_contact, which implies overlap_no_contact's conclusion
       with no |.| <= 8192 / finiteness premises.  CoinLink stays a
       spine-root (nothing imports it); its only extra content is cmp_below
       (real-valued gap -> binary32 test fires), the analogue of
       PoleContact.high_apart.  C4(i) as listed means HeightFrame /
       ObjPhase's Hobj_collisions as a call_rel Pobj -> Pobj /\
       mario_contact; it shrinks nothing until (ii) carries mario_contact
       through the nonterrain loop (owner files).
       2026-11-30 update_mario_inputs (UmiFoot.v + UmiSplit.v, Required by
       NaSplit; closes nothing on the capstone, na_open row still OPEN, no
       premise added).  PROVED umi_shape: every run of the generated body
       is prefix (footprint pre_cells on Mario: input, flags, particleFlags,
       intendedMag/Yaw, framesSinceA/B, cit; input then free of 0x8C2 given
       ctl_ok = controller ptr != Mario and A clear in buttonPressed /
       buttonDown) ; one real update_mario_geometry_inputs run ; suffix
       (given gShowDebugText = 0: footprint input / wallKickTimer /
       doubleJumpTimer + gCameraMovementFlags, ORs neither 0x882 nor 0x40).
       Walks: ib_walk (input bits), fpx_walk (fp + named globals), checked
       once on ge12 (umi_chk12, ~220 s vm_compute; keep it in UmiFoot so
       UmiSplit iterates fast).
       FOUND (argued from mario.c, not mechanized): the row's post
       (floor_null \/ fresh, fresh -> inputs_ok -> INPUT_SQUISHED clear) is
       FALSE over fworld: update_mario_geometry_inputs sets 0x40 when floor
       or ceiling is SURFACE_FLAG_DYNAMIC and 0 <= ceil - floor <= 150;
       neither fworld nor Wff / floor_data constrains flags or ceilings, and
       WMotR has dynamic object surfaces.  umi_shape localizes it to the
       geometry call.  To shrink the row to a geometry-call row: ctl_ok
       from NoA_real + a_down_real; dbg_off at m2 (env_w after geometry);
       fworld rebuilt across prefix / suffix (cells 8, 32-43, 164 are
       outside HoleX's hz; ffw's input value changes).  Not attempted.
       TRAP: a match on (prog_comp_env INT.prog) ! S under a Definition
       makes Qed / discriminate whnf the whole composite env (hang): keep
       fo_get a Notation over a ce-generic fo_get_ce, destruct fo_get
       BEFORE any discriminate.  cbn [fn_params f ...] reduces
       create_undef_temps: use InteractFoot.bind_tac (refolds it).
       2026-11-30 SQUISH (SquishFlags.v + SquishGap.v, Required by UmiSplit;
       closes nothing, no premise).  0x40 is set iff floor != NULL, (floor
       or ceil has flags bit 0), 0.0f <= ceilH - floorH <= 150.0f (f32).
       PROVED: only load_object_surfaces sets bit 0 (flag_bit0_value; caller
       only load_object_collision_model) -> in WMotR only box / lid meshes
       (CollisionCensus); wmotr_squish_gap: every (object floor, any ceiling)
       / (object ceiling, any floor) pair over one x/z is < -1 or > 151 apart
       (static +-1, objects any yaw, +-2, lid drop 15 / slide +200; real
       minimum 315).  So the real game CANNOT squish in WMotR.  PLAN: (1) new
       world clause sq_data next to floor_data: each partition surface's hits
       lie in a slab of st_* (flags bit 0 clear) or dyn_* (bit 0 set);
       (2) boot: static_agree + flags on StartTerrain's m11; (3) keepers:
       clear_dynamic_surfaces, the box / lid load (needs a box x/z pin: ObjWorld
       has none, act 3 uses oForwardVel), no other Surface store (flag census);
       (4) row: umi_shape + ff_height / fc_height at one s16 x/z -> 0x40 clear.
       2026-12-06 SQ_DATA (SquishData.v, Required by UmiSplit; closes
       nothing, no premise, no trust, row NOT restated).  DEFINED sq_data
       (same read set as floor_data): every ffl_hit16 of a floor-list surface
       (either partition) at s16 (X, Z) is [flags bit 0 clear (stat_flag)
       and (X, Z, h) in an st_floors slab] or in a dyn_floors slab; same for
       ceiling lists (ceil_head = slot 1, +8; fcl_hit16 = find_ceil_from_list's
       edge tests, edge <= 0) with st_ceils / dyn_ceils.  The gap fact is NOT
       x/z-independent (object slabs clear only ceilings over their own box),
       so no y-only clause.  PROVED: squish_test_false (real gap outside
       [-1, 151] fails `0 <= d && d <= 150` in binary32, monotone rounding);
       sq_guard_false (under sq_data, floor hit + ceiling hit at the same
       (X, Z) or NULL/20000, dynamic flag either side -> test false);
       sq_data_back (generic keeper) + sq_data_keep2 (FfWorld KEEP2 shape:
       agreement off rl, Wff) + sq_data_clear (ClearKeep K3: NULL heads).
       NOT on ffw: 8 open NON-writer rows would newly keep it (6 na_open,
       Hcam_phi, Hobj_cou_nt) besides the writer row Hobj_cou_t -> stopped
       per the slice rule.  2026-12-06 (a) DONE (pairing walks, spine via
       SquishData): FloorHeight.ff_pair (find_floor's *pfloor is NULL or a
       floor_head-list surface whose ffl_hit16 at the s16 casts of xPos/zPos
       is the returned height; ff_height now its corollary, x/z pinned in
       SLp); CeilPair.fclx_value (find_ceil_from_list: NULL, or an on-list
       fcl_hit at x/z whose height it stores); CeilFind.fc_pair (find_ceil's
       *pceil is NULL with height c20000, or a ceil_head-list surface whose
       fcl_hit16 at the s16 casts of xPos/zPos is the returned height).
       Ceiling defs moved SquishData -> CeilPair.  REMAINING (cost):
       (b) the update_mario_geometry_inputs walk to the guard: wall
       collisions x2, find_floor (+NULL branch), vec3f_find_ceil, gas/water
       level, atan2s, terrain sound, slippery keep lists/surfaces/floor/ceil
       cells, only the guarded OR sets 0x40 -> sq_guard_false [~800];
       (c) boot: on the terrain run, every list surface flag bit 0 clear,
       ceiling static_agree, hit-in-slab for floors (TerrainBound + edge
       tests -> x/z box) and ceilings (ceiling TerrainBound) [~500 + a
       StartTerrain-sized vm run]; (d) ffw conjunct + plumbing: proved
       floor_data keepers get one line each (FfWorld keep/keep2, RenderKeep,
       HoleX, NewKeep, StartCarry, UnloadSi, BlindKeep, ClearKeep) [~10
       files]; (e) the WRITER keeper inside Hobj_cou_t (box / lid natives ->
       load_object_collision_model): new surfaces' hits in dyn slabs.  Needs
       ObjWorld pins (owner files): box oPosX/oPosZ = macro home (act 3
       moves by oForwardVel, so pin oForwardVel = 0), oPosY = home in act 2,
       gfx.scale = 2 (cur_obj_scale before the action), throwMatrix NULL or
       &transform built from that pos (transform_object_vertices reuses a
       stale transform otherwise); lid x in [home, home + 200], drop <= 15;
       plus transform_object_vertices / read_surface_data float math [large,
       multi-slice]; (f) then restate the umi row from umi_shape + (b).
       2026-12-24 SQ (b) + (c) DONE, (d) BLOCKED by the STOP rule (no premise,
       no trust, no row restated).
       (b) GeoSquish.v (Required by NaSplit; GeoFoot / GeoCalls under it):
       geo_squish: from Wff + sq_data no real run of
       update_mario_geometry_inputs sets 0x40; umi_squish: from ffw + sq_data
       + ctl_ok + dbg_off, after the whole real update_mario_inputs input has
       neither 0x40 nor 0x882, and sk holds, so sq_data holds again.
       sk m m' (new): the partitions' cells and every block past the globals
       read the same; transitive; sk_sq carries sq_data over it.
       (c) SquishStart.sq_chk is in the boot witness's one vm run
       (StartTerrain.wchk); StartSat.goal2_start_sat states sq_data of the real
       start state beside static_agree.
       (d) CHEAPEST SHAPE FOUND: not in ffw / PhiW, but carried beside them
       (as plat_still is), as the ghost fact XF inside the objects phase, and
       handed to execute_mario_action's first call.  Asks nothing of:
       update_mario_inputs' row (umi_squish proves it), Hcam_phi / Hcam_ow_res
       (cam_fp + R3 + surf_obj_ok, as CamRows.cam_surf_keep; not written),
       gsfr_w (footprint, as BW), native_vals / sc_free / Hobj_step_act_* /
       Hobj_ter_ctr (they do not conclude the world).
       STILL ASKED, 8 rows: na_open's mario_process_interactions,
       mario_execute_stationary / moving / cutscene / object_action (each only
       fworld m' /\ MC /\ post, nothing relating m' to m's surfaces); and in
       cou_keeps, for Hobj_cou_nt and Hobj_cou_t: native_res_on (open_sites),
       pre_keep, post_keep (they conclude INV, which holds XF).  Removable by
       walks of explicit bodies: pre_keep / post_keep (COU_PRE / COU_POST), and
       process_interactions once InteractFoot.mpi_foot_w's side facts (Hc_cap,
       Hc_text, Hcit, Hckpw) are supplied.  That leaves 5 > 3.
       WHY THE LEADS FAIL: the per-frame clear + reload renews the DYNAMIC
       half only; the STATIC half has no writer after the level load, so it
       must cross every row of the frame.  floor_data cannot give it back: it
       bounds floor heights, not flags, x / z or ceilings.  GOAL 1's mem_ok
       cannot either: SafeB is per block, and the surface pool shares the
       main-pool block with the Camera (SBw holds bpl).  A store census over
       field names is no footprint in Clight (aliasing) without provenance.
       NEXT: (d) gets cheap as the dispatchers are proved: have the moving /
       stationary / cutscene / object case walks conclude sk (or its
       pool-range form where a case writes the Camera) beside fworld.  When at
       most 3 of the 8 are left, thread it, then (e), (f).
       TRAP: `destruct (lem _ _ .. ltac:(vm_compute; reflexivity) .. X)` with the
       idents still evars does not end; name the idents.
       2026-11-30 C9 = CONTACT (v) (clause strengthened, boot-checked,
       closes nothing, no new premise).  Slot-table row 4 (ObjWorld.MARIOS,
       my_cells / my_chk) now also reads Mario's hitboxDownOffset (= +0) and
       hitboxHeight (= 100.0f or 160.0f, bit for bit: mario.c's two stores).
       WRITERS (generated Clight, every store to the fields):
       mario_update_hitbox_and_cap_model (100 / 160, via m->marioObj; inside
       bhvMario@9, the C2 open native_res site); allocate_object (fresh
       slot); SET_HITBOX(_WITH_OFFSET) and every behavior native (pole init,
       warps, flamethrower, beta anchor, ddd pole, cur_obj_set_hitbox_*,
       obj_set_hitbox(o, ..)) write gCurrentObject only; bhvMario's own
       pre-loop SET_HITBOX(37, 160) IS in vm_tab (stores 160.0f) and no
       bhvMario state is SET_HITBOX_WITH_OFFSET (NativeSweep.mario_hb_cmds),
       so the open hb_keep asks only a true thing there.  So the naive row
       is TRUE; stated tighter (a value set).  Boot: ow_chk recomputed.
       Keepers: tab_cells / pin_offs grew (PollKeep, UnloadOw, ObjVmSwap
       tab_v k0).  Payoff: ObjWorld.mario_hb_at, CollWalk.obj_w_mario_hb
       (obj_w -> mario_hb at gMarioStates.marioObj), collided_pole_low_w
       (PoleContact without the mario_hb hypothesis; still needs
       mario_contact at the call).  (ii) WINDOW: mario_contact holds from
       detect_object_collisions' return through update_non_terrain_objects'
       POLELIKE list (poles: loop words BEGIN_LOOP / CALL_NATIVE
       bhv_pole_base_loop / END_LOOP; the native writes only
       gMarioStates[0].pos[0/2] via cur_obj_push_mario_away), bhvMario@7
       (memory unchanged), and execute_mario_action's prefix
       (reset_bodystate, update_mario_inputs, special floors: no object
       store) to the mario_process_interactions call.  It ENDS inside
       execute_mario_action at mario_update_hitbox_and_cap_model (160 -> 100
       can break the second test) and copy_mario_state_to_object (oPosY :=
       pos[1]).  To carry it, each step between must keep: bm's marioObj
       cell; Mario's slot cells 164 (oPosY), 508, 520, 118 (s16 count),
       120..136 (list); each partner's 164 / 508 / 520.  VM row keeps at a
       pole slot: none store them (SET_HITBOX only in the first update, the
       pole window).  OPEN: the POLELIKE native sites (bhv_pole_base_loop)
       and cou_real's pre/post (MOVE_* flag paths) keeping those cells --
       an obligation on open native sites, so NOT attempted.
       2026-11-30 C11 (native site DISCHARGED; open sites 53 -> 52; no new
       premise, no trust change).  bhvPoleGrabbing@9 bhv_pole_base_loop is
       PROVED (NativeDone.pole_keep, in done_sites = done_mario ++
       done_pole): PoleNative.pole_eff walks it with
       cur_obj_push_mario_away on the link -- no store, or exactly two
       Mfloat32 stores of Vsingle into bm@60 / bm@68 (sqrtf: MtxfBody.
       sqrtf_memid, the capstones' existing Hsqrtf); the ghost takes the
       same stores (ObjRows.gr_store); PoleNative.push2_keep: such stores
       keep Pobjc (mem_ok via MWF_real_transfer, PhiW via RenderKeep.
       k_all_w with Xs = [], a_down, plat_still, obj_w via PollKeep.
       obj_w_unch); the ghost fact X across a gMarioStates-only change is
       NativeDone's section hypothesis HXbm, discharged in ObjStep.xf_bm
       from xf_st (pool, list heads, gTimeStopState unchanged).
       CONTACT (ii) carry: NOT done, STOPPED.  INV_k's ghost g is tied to
       the update's START memory only through Pobjl, Vo st0 and X, so
       mario_contact survives a pole / Mario update only as part of X (or
       an INV_k real-memory clause like HLk).  Either makes still-open
       rows ask more: native_res_on open_sites at bhvPoleGrabbing@5
       (bhv_pole_init writes the pole's hitboxHeight @508, a partner
       cell; true only if a pole on Mario's list is past its prologue or
       its height grows -- not in INV), the ghost rows in
       ObjRows.ghost_keeps_r at pole / Mario slots (hb_keep: Mario's
       first-update SET_HITBOX(37,160) @508; set42 / sumf / gsfr ...), and
       xf_st no longer holds for such an X (the proved set_g .. scale_g
       keeps would need re-proof).  Also needed: ObjLoop's nonterrain
       list walk carrying "list index <= PLAYER and Mario not yet
       updated -> mario_contact", and Mario first in the PLAYER ring.
       So at execute_mario_action's start NOTHING new is proved about
       mario_contact (only CollWalk.detect_contact, right after
       detect_object_collisions).
       2026-11-30 C13 = CONTACT, RESTATED (invariant STRENGTHENED, no new
       premise, no trust change).  coll_obj_ok's INTERACT_POLE clause is
       now coll_pole_ok = low_pole_obj (coll_pole_iff; pole_obj_ok over the
       filtered wmotr_low_pole_list, so every keeper's destruct is
       unchanged): a COLLIDED pole is the LOW pole, all frame long.
       Checked first (generated Clight): writers of numCollidedObjs /
       collidedObjs are object_collision.c (clear, hitbox overlap),
       allocate_object (fresh slot) and heave_ho_act_3 (gCurrentObject,
       not WMotR); the only place a list entry is MADE is CollKeep.NEW
       (kind_coll), reached only from CollWalk.hit_ok, where Pc's obj_w gives
       Mario's hitbox (obj_w_mario_hb, moved above Section CW) and the test
       just passed gives obj_contact.  PROVED there: CollWalk.mario_hb_k,
       partner_low (PoleContact.contact_pole_low), partner_kl ->
       CollKeep.kind_low (kind_ok + "pole -> low pole") in coll_val.  Kept:
       low_pole_obj reads the same 3 cells as pole_obj_ok (only CannonKeep
       QyK touched: coll_pole_pole).  Boot: empty list (unchanged).  Open
       rows whose pre/post carry fworld / PhiW: row inherits strengthened
       invariant (statements unchanged textually).  Payoff:
       PoleContact.collided_pole_low_inv (wmotr_objects alone -> a
       collided pole is low_pole_obj; no mario_contact, no mario_hb).
       INTERACTION ROW (na_open, mario_process_interactions) after C13:
       still OPEN and still FALSE over fworld, now for ONE reason only:
       pole_pos_ok's oMarioPolePos >= -1000.  interact_pole stores
       oMarioPolePos := pos[1] - o->oPosY (o = the low pole, base -2739),
       so the row needs pos[1] >= -3739 (less rounding) whenever an airborne
       Mario has a collided pole; fworld bounds pos[1] only by InRange's
       -11000 (mario_hb's oPosY likewise), so Mario at pos[1] = -10000 with
       the pole on his list meets every premise and the real call leaves
       oMarioPolePos ~ -7261 (used_ok fails).  The real fact is contact:
       Mario's object y in [base - 161, top] at detection
       (contact_pole_window) plus pos[1] vs oPosY at the call (TRUST 0.3,
       and update_mario_platform's displacement in between) -- the
       abandoned C11 carry.  Alternative to weigh: relax -1000 to the
       -11000-derived bound (~ -8262) if PoleRun's walks survive it.
       TRUE over the invariant but NOT PROVED (pole_hcon is a footprint
       only, Inv = unchanged_on ~FP, which leaves a collided slot's cells
       other than 304/460/524 free): the value walk of interact_pole
       (usedObj := o, vel[1] := 0, action GRAB_POLE_SLOW/FAST) and "no
       handler writes a collided pole's 164 / 508 / 520"; with those,
       low_pole_obj (collided_pole_low_inv), used_apart (Hcl: another
       slot) and pole_pos_ok's first half (pool block, slot fits) follow.
       2026-11-30 C14 = pole_pos_ok RESTATED (invariant RELAXED, no new
       premise, no trust change, capstone conclusion unchanged): oMarioPolePos
       is a finite float >= -8261 (was >= -1000).  -8261 = -11000 - -2739
       is exactly what fworld guarantees after interact_pole's store
       pos[1] - o->oPosY (InRange's pos[1] >= -11000, o the low pole;
       f32 sub is monotone and -8261 representable).  Checked first in the
       C: set_pole_position does NOT clamp a negative polePos; it sets
       pos[1] = oPosY + polePos + offY (clamp only ABOVE, to hitboxHeight
       - 100 = 720), then ceil clamp, then `if (pos[1] < floorHeight)`
       -> floor / else `if (polePos < -hitboxDownOffset)` (= 0 on the low
       pole) -> pos[1] = base, FREEFALL.  Consumers changed (all arithmetic
       + one classifier clause): PoleFloat.dec_val / y0_bound_ry (ppt in
       [-8277, 720], Y0 in [-11017, -1840]); PoleSound tb/cb/yb/db windows
       ([-11017|-11178, -1840], db [-11000, -1760], db's h = -11000 case now
       allowed), plus80_cast (yi >= -10938, still far from the s16 wrap);
       NEW PoleClass.flr + PoleSound.flr_sound: posb takes a tb / cb
       height only with find_floor's path fact !(pos[1] < floorHeight)
       (floorHeight = -11000 or a WMotR floor, wmotr_floor_low), so posb
       still gives pos[1] in [-11000, -1759]; tbk (the folded 720 clamp)
       is split out of tb and stays unguarded.  PoleRun / PoleRunT uf kP
       and statements -1000 -> -8261.  All nine pole walks re-checked.
       INTERACTION ROW after C14: TRUE over the frame invariant (no reason
       left that it fails), still OPEN.  Unproved for discharging it: the
       interact_pole value walk (usedObj := o, vel[1] := 0, action :=
       GRAB_POLE_SLOW/FAST, oMarioPolePos := pos[1] - o->oPosY, read at the
       call: needs pos[1] >= -11000 still holding after the earlier
       handlers of the loop, i.e. InRange of pos[1] through them); "no
       handler writes a collided pole's 164 / 508 / 520"; then
       low_pole_obj (collided_pole_low_inv), used_apart, pole_pos_ok's
       pool-block half as listed in C13.
       2026-12-06 C15 = interact_pole VALUE WALK + pole cells kept (no new
       premise, no trust change, capstone unchanged); the interaction row
       FOUND FALSE over the invariant on its CELLS conjunct (below).
       PROVED (InteractPole.v, new on the spine via NaSplit's Require):
       pole_val -- the real interact_pole on Mario and a collided slot k
       (InteractFoot's world at the call) either returns 0 with memory
       UNCHANGED, or returns 1 with grab_post: action = GRAB_POLE_SLOW/FAST,
       usedObj = slot k, vel[1] = +0, oMarioPolePos (Mario's slot @272) =
       pos[1] -f o->oPosY (both read at the call), and nothing changed
       outside Mario's state block and his slot's [264,276) (callees walked:
       srh / drop / sro / rmp identities, set_mario_action by value, sma_val).
       grab_used -- grab_post + the pole coll_pole_ok + pos[1] at the call
       finite in [-11000, 1000000] give: pole action, usedObj = the pole,
       low_pole_obj still, used_apart, pole_pos_ok (pp_sub: pos[1] -f -2739
       is finite and >= -8261, C14's bound now proved for the real store),
       vel[1] <= 0 -- i.e. used_ok's pole clause for the grab.
       PROVED (InteractFoot.v): slot_prot now protects oPosY 164,
       hitboxHeight 508, hitboxDownOffset 520 in every slot (raw_o_ok
       excludes rawData[7]; all walked handlers still pass); inv_pcell,
       inv_coll_pole, mpi_coll_pole: through the real
       mario_process_interactions a coll_pole_ok slot stays coll_pole_ok.
       Hc_cap / Hc_text (existing section hypotheses, not capstone premises)
       now read against this stronger Inv (their generated bodies store no
       such cell: cap o-store is rawData[43]; text stores m fields, locals).
       FOUND FALSE: the na_open row for mario_process_interactions, on its
       MoveChain conjunct (seg_okR: exists c', read_cells m' c' /\ MC c c').
       A grab changes the action to GRAB_POLE_* with pos[1] unchanged; the
       only Move that changes to a non-air action is S_attach, whose pole
       clause needs pos[1] <= top + POLE_UP = -1759 (the low pole), its floor
       clause a WMotR floor h with pos[1] <= h <= pos[1] + 241 (none for
       pos[1] in (2424, 2796]: wmotr_gap), cannon h <= 837.  After any such
       step pos[1] and gfx.pos[1] stay <= 2424, so no chain returns to the
       start height.  Witness allowed by fworld + budget_ok + pre: Mario
       airborne (ACT_FREEFALL, id 0x8C) at pos[1] = 2500, vel[1] <= 0, the
       low pole on his collided list with its type bit set, prevAction not
       on a pole: the real call grabs (pole_val), MC fails.  The real fact
       is CONTACT (CollWalk.detect_contact: Mario's y in the pole's window
       at detection) carried to Mario's update -- the CONTACT / C11 carry,
       which needs the object-owner files.  NOT patched.
       REMAINING to discharge the row (each by name), besides that repair:
       InteractFoot's open hypotheses Hc_cap, Hc_text, Hckpw and the world
       at the call Hmo, Hcl, Hc0, Hcit (Section IFW does not discharge
       them); a value walk of mpi_loop (mi_iter carries only Inv / cit_ok):
       a handler returning 1 breaks, so the grab is the last handler and
       pos[1] at the pole call is m0's (coin / cannon_base return-0 paths do
       not store pos) -- with it, grab_used's premises come from InRange
       (>= -11000) and budget_ok (<= 2796); the post-loop tail (Hckpw,
       invincTimer, flags) keeping action / usedObj / polePos / vel[1];
       the same value walk for interact_cannon_base (used_ok's cannon
       clause) and for the no-grab case (used_ok of m0 kept: bm 128 is not
       in Inv's protected cells); fworld's other conjuncts at m'
       (wmotr_world with mpi_coll_pole for poles, anim_apart, mobj_apart,
       a_down_real, ffw, AnimWorld.anim_w for the new pole action, lvl_w via
       mpi_kept_glob, action_sat via mpi_action).
       2026-12-06 C16 = PENDING CREDIT, RESTATED (potential RELAXED, no new
       premise, no trust change; capstone conclusion y <= YMAX unchanged,
       its premise Phi init only weaker).  Option (a) of the C15 repair:
       contact is NOT carried; instead a grab at any allowed height is made
       harmless.  Why a new Move alone could not work: budget_ok is what
       MoveChain preserves, and a grab at an unchanged pos[1] = 2500 had
       credit PHI_A (ground), 2500 + 372 > YMAX, so NO chain reached it.
       RESTATED: HeightInvariant.credit gives the "pending" actions
       is_pend = ACT_GRAB_POLE_SLOW / _FAST / ACT_IN_CANNON credit 0 (was
       PHI_A); HeightMoveCatalog mode M_Pend (credit 0, launch_cap True);
       new Move S_pend: target is_pend, pos[1] and floorHeight unchanged,
       gfx.pos[1] unchanged or := pos[1] (budget: pos + 0 <= pos + credit).
       Sound because the handlers re-seat: a grab's first height act is
       set_pole_position (S_attach, pole clause; on the low pole it needs no
       entry height: top + POLE_UP <= K), act_in_cannon state 0 seats Mario
       (S_attach, cannon clause), states 1 / 2 aim and leave only by A.
       Consumers changed: move_keeps_budget (S_pend case, credit_nonneg,
       mode_rollprep / mode_of_action_inv / launch_cap_credit for M_Pend);
       PoleClass.ground0 (the pos-untouched outcome) now only from
       POLE_HOLD0 = pole actions minus the grabs (their handlers always run
       set_pole_position; every pole walk re-checked by vm), PoleSound
       pole_out_cap / acts3_ground; CannonClass: the aiming outcome is now
       S_pend (was S_attach clause 1, M_Ground), the seat unchanged.
       ALSO FOUND (same shape, same repair): the CANNON clause of the
       interaction row.  Generated interact_cannon_base guards only on
       action != ACT_IN_CANNON and leaves pos[1]; fworld pins a collided
       cannon base's y, not Mario's, so Mario airborne at 2500 with a cannon
       base collided went to IN_CANNON (ground, credit 372) at 2500: no
       MoveChain.  Now S_pend.
       INTERACTION ROW after C16: no falsity left that I found.  Checked:
       grab / cannon entry (S_pend); text / cap handlers set READING_SIGN /
       WAITING_FOR_DIALOG / PUTTING_ON_CAP only from ACT_FLAG_IDLE or
       WALKING sources (ground, pos <= K: S_attach clause 1), never from a
       pending action; ACT_PUNCHING -> MOVE_PUNCHING ground->ground; vel:
       grab +0, hit_object_from_below 0, the breakable bounce (vel 30) is
       dead (INT_HIT_FROM_ABOVE not in the 0x8F mask); all mpi_acts in
       R_noA.  Still OPEN, unproved, as listed in C15 (mpi_loop value walk,
       post-loop tail, cannon value walk, fworld's other conjuncts at m').

       2026-11-30 M16 OPEN-SITE TRIAGE (nothing discharged; still 52; no
       file but this one changed).  Every one of the 52 open natives
       (list: Eval vm_compute in map NativeSweep.sname NativeSweep.open_sites,
       ~60 s in a probe) needs a store keep that is itself still an OPEN
       row: a spawn (allocate_object: sc_keep's kind), a deactivation
       (activeFlags @116: deact_keep, needs an SKc variant with a hole),
       random_float/u16 (gRandomSeed16: srf_keep), or a non-window cell
       (oPos 160..172, oInteractStatus 308, oVelX 172, hitbox 504..512).
       The only generic store keep proved is ObjStep.fld_g / fld_win_g
       (non-pointer, inside FieldWin's UWIN windows, any slot).  No open
       native writes only window fields.  Per site:
       - bhvPoleGrabbing@5 bhv_pole_init (one f32 store @508, the window's
         designed close): NOT provable from INV_k as stated.  PPk keeps
         g = g0 only OFF Rc, so the ghost's 304 / 504..512 contents are
         free (any memval, even a pointer: MWF_real's chase), and PhiW's
         footprint (RenderKeep.owinc, Q = every slot) reads every slot's
         304 / 504..512.  Needs PPk to record SET_HITBOX's values AND a
         PhiW keep for a hitbox change of a slot (or the pole not in
         Mario's collided list) -- the collided-object clause's area.
       - bhvRedCoin@5 bhv_init_room: the else-branch is oRoom := -1 (@416,
         no window), and the branch test reads sLevelsWithRooms + gCurrLevelNum,
         which no Pobjc clause pins (MISSING facts).
       - bhv_1up_hidden_in_pole_trigger_loop: no store unless collided with
         Mario; that branch deactivates + bumps another slot's non-window field.
       - bhv_idle_water_wave_loop (3 sites, one native): own oPos + deact.
       NEXT (cheapest first): prove deact_keep's store (unlocks the
       deactivate-only branches), then a hitbox-cell keep (pole@5, hb_keep),
       then srf_keep (gRandomSeed16).  Each also shrinks a VM row.
       2026-11-30 M17 DEACT_KEEP PROVED (TRUE as stated, nothing restated).
       StoreKeeps.v (spine, before ObjStep): obj_w_deact = obj_w across any
       change confined to slot k0's activeFlags [116,118) leaving 0 there,
       given k0 runs none of bhvMario / bhvRedCoin / bhvHiddenRedCoinStar
       (the only obj_w clauses reading flags: ow_free_off, ow_mact, coin2_at,
       hsl_at -- each names a slot running one of the three -- and rcount,
       which only DROPS, rc_pend_drop).  PhiW's owinc misses [116,118).
       deact_pc: ClearKeep.Pc across the store.  deact_ne (vm): no state of
       the three scripts is at a DEACTIVATE word (32 scripts hold one, all
       particles / sparkles / spawners).  ObjStep.deact_g supplies
       BhvStep.deact_keep like bb_g (Qfam_tab carries "not the three" from
       st to st0; runs_Vo).  ObjRows.ghost_keeps_r drops it (14 left);
       ghost_keeps_of takes it.  REUSE: obj_w_deact for native deactivation
       sites (obj_mark_for_deletion stores the same 0); a native that also
       writes window fields composes fld_g then deact.
       TRAP: `congruence` with section hypotheses `runs .. = false` in context
       took 113 s per call (nth_error_Some side goal); use rewrite; discriminate.
       NEXT srf_keep (NOT started): SET_RANDOM_FLOAT's reachable words write
       field 27 (bhvSparkleParticleSpawner, bhvSmallWaterWave(398)), 28, 29
       (bhvSmallWaterWave(398)) and 10 (bhvObjectBubble) (vm probe).  28/29/10
       are windows (fld_win_g).  27 = O_HSCOUNT is read only for HSTARS slots
       (red_ok via is_bhv + hs_tie, rcount, tab rows): an obj_w_deact-style
       hole lemma "slot k0 is not HSTARS" covers it.  The other half: the
       row's m1 is ANY memory unchanged off gRandomSeed16's block (Psd), so
       first check whether Pobjc (MWF_real) reads that block; if it does,
       the row is FALSE over phantom seed contents and hd_set_random_float
       must hand over the real s16 seed store instead.
       2026-11-30 M18 RNG ROWS: FOUND + RESTATED, sir PROVED, srf SHARPENED.
       FOUND: srf_keep / sri_keep / sir_keep took ANY m1 with
       Mem.unchanged_on Psd m m1 (Psd = off gRandomSeed16's block): the seed
       block could hold any bytes (a pointer fragment into bm) and any
       permissions.  MWF_real's R7 (SafeB load-closed) reads it whenever
       SafeB sb -- and SafeB_syms_ok does NOT keep gRandomSeed16 out of SafeB
       (it is no non_safeb_syms) -- and PhiW's closedness reads every block:
       FALSE over phantom seed contents.  RESTATED to the real effect:
       BhvStep.seed_ch sb m m1 = a chain of Mint16unsigned INT stores at
       (sb, 0) -- random_u16's assignments, proved from its generated body
       (seed_store now returns the store; cast_u16 makes the value an int);
       ru16 / ru16_call / rflt / rf_call / the three hd_ lemmas carry it.
       No consumer needed a new hypothesis: the ghost (ObjRows.t_srf / t_sri /
       t_sir) now takes the SAME stores (gr_seed, gr_store) instead of fol;
       psd_hh / psd_fol / gpsd and ObjRows' Hsp / Hsc are gone (rows_k lost
       two arguments).  PROVED (ObjStep): seed_pc (Pc across seed_ch, by
       ClearKeep.gstore_keep: an int into a global no clause reads),
       seed_gp (the whole ghost GP), sir_g (SET_INT_RAND_RSHIFT: field 16 is
       a window, win_op) and srf_g (SET_RANDOM_FLOAT at fields 10 / 28 / 29,
       windows; srf_op, vm).  ghost_keeps_r: sir_keep dropped, srf_keep
       replaced by ObjRows.srf27_keep (field 27 only) -- 13 left.
       FIELD 27 (srf27_keep, and sri_keep whose one field is 27) -- NEXT, the
       plan: the writers (bhvSparkleParticleSpawner words 7 / 10 / 13, two
       water-wave scripts' word 2 / 5, SET_RANDOM_INT's one word) are all in
       live_bhvs (vm probe), so not vacuous.  Readers: obj_w only at a
       bhvHiddenRedCoinStar slot (red_ok, tab row 1, coin2_par, rcount --
       rcount_ext asks HSCOUNT equal at EVERY slot: restate inline for
       HSTARS slots); PhiW's owinc reads ALL non-window bytes of Mario's slot
       and of Q slots (Mario's collided / used objects).  Simplest: Q :=
       slots other than k0, Qt := False, Qy := {co | u co = k0*OSZ} (the
       re-pinned class): QyK / QyP / QyN unfold coll_obj_ok / low_pole_obj /
       cannon_obj_ok, whose cells (304, 164, 508, 520) the store at 244
       does not touch.  k0 is not Mario's slot (Qfam_tab MARIOS).  obj_w
       side: copy StoreKeeps' DK section with the hole [244,248) at k0 and
       Rh (k0 not HSTARS): red_ok / hs_tie at k0 contradict via runs HSTARS;
       tab_at needs a tab_at_scr_my variant excluding (Mint32, O_HSCOUNT);
       coin2_par's / rcount's HSTARS slot j is not k0.  Then an sri_g and
       srf_g's 27 case drop srf27_keep and sri_keep (-> 11).
       2026-12-06 M19 FIELD 27 PROVED (srf27_keep, sri_keep: both TRUE as
       stated, nothing restated; ghost_keeps_r 13 -> 11).  NEW HsKeep.v (spine,
       between StoreKeeps and ObjStep): obj_w_hs = obj_w across any change
       confined to slot k0's [244, 248) given runs k0 HSTARS = false (red_ok
       reads the counter by oBehavior: hs_tie, from coin2_ok's hsl_ok, turns
       that into runs; tab row 1 via the new tab_at_hs, a tab_at_scr_my
       variant; coin2_par's / rcount's star j runs HSTARS, so j <> k0 --
       coin2_at_d / rcount_d restate those keeps inline).  hs_pc: Pc across
       a non-pointer 4-byte store there, given also runs k0 MARIOS = false
       (Mario's slot is not k0, from ow_mvm); PhiW by k_all_wc with Q = the
       other slots, Qy = k0 re-pinned (coll1 / lowp1 / can1: cells 164, 304,
       508, 520 off the store).  rnd_ne (vm): no bhvMario /
       bhvHiddenRedCoinStar state is at a SET_RANDOM_FLOAT / SET_RANDOM_INT
       word; sri_fld (vm): SET_RANDOM_INT's one field is 27.  ObjStep.hs_g
       (Qfam_tab carries "neither" from st to st0) -> srf27_g (srf_g now
       proves all of srf_keep) and sri_g; ghost_keeps_of takes srf_keep and
       sri_keep.  REUSE for natives: bhv_1up_hidden_in_pole_trigger_loop's
       bump is o1UpHiddenTimesTriggered = rawData[27] of the nearest
       bhvHidden1upInPole (hs_pc + StoreKeeps.deact_pc), but it needs a walk
       of obj_check_if_collided_with_object + cur_obj_nearest_object_with_
       behavior first.
       TRAP: `unfold OW.O_HSCOUNT, RAW_OFF` order matters (unfold is
       sequential: RAW_OFF first leaves O_HSCOUNT's RAW_OFF folded; lia then
       fails with "Cannot find witness").
       2026-12-06 M20 SET_HITBOX (hb_keep): TRUE as stated off bhvMario and
       PROVED there; the bhvMario case NARROWED to ObjRows.hbm_keep (stores
       37.0f / 160.0f at a bhvMario slot; ghost_keeps_r still 11, its hitbox
       row strictly smaller).  Reachable SET_HITBOX words (vm, HbKeep.hb_cls /
       mario_hb_val): bhvMario w4 (37, 160), bhvCannon w8 (150, 150),
       bhvHidden1UpInPoleTrigger w2 (100, 100), bhvBobombBuddyOpensCannon w7
       (100, 60), bhvPoleGrabbing w3 (Wp window, t_hb).  NEW HbKeep.v (spine,
       between HsKeep and ObjStep): obj_w_hb (obj_w across a change confined
       to slot k0's [504, 512): readers are kind_ok's pole clause -- k0's
       type is not POLE, pin_at -- and table row 4 -- k0 runs no bhvMario;
       tab_at_hb); hb_pc (Pc across one non-pointer 4-byte store there, k0
       listed, running neither bhvMario nor bhvPoleGrabbing, and bhvCannon or
       no sp script).  PhiW by k_all_wc, Q = other slots: a cannon k0 is
       RE-PINNED (Qy; it is no low pole: can_not_low, vm -- no cannon seat
       height is the low pole's base; kind_ok / pin_at give the seat), any
       other k0 TYPE-ONLY (Qt: not POLE / CANNON_BASE by pin_at, never
       usedObj since tie_ok's usedObj runs an sp state: nouse_sp).
       ObjStep.hb_gp (one store, needs xf_ring) / hb_g (Qfam_tab / _id2 / _sp
       carry the class to st0); ghost_keeps_of takes hb_keep; accessor
       ObjRows.gkr_hbm.  OPEN hbm_keep (believed TRUE, not proved): obj_w
       row 4 accepts 160.0f; a bhvMario slot that is not Mario's object is
       no used pole (row 4: H in {100, 160}, the low pole's is 780), so a Qy
       re-pin works; the blocker is Mario's OWN slot: k_all_wc's LD frames
       Mario's object's [136, 532) minus windows (owinc), [504, 512)
       included, though no PhiW clause reads those bytes of Mario's object
       except coll_keep's co = mo branch (pole cells; Mario's type is not
       POLE).  NEXT for it: a sibling of k_all_wc (do not change k_all_wc:
       19 callers) whose LD leaves Mario's [504, 512) out, with hypothesis
       "Mario's object's type is not POLE" for the co = mo branch.
       2026-12-06 M21: three keeps TRUE as stated and PROVED; ghost_keeps_r
       11 -> 8 (left: set42, addf, sumf, sit, hbo, lcd, begin_ok, gsfr).
       (1) hbm_keep: HbKeep Section MK (m_all: phiw across a change confined
       to Mario's own [504, 512), given ffw_hh m' and Mario's type not POLE
       -- k_all_wc's sibling, k_all_wc untouched); obj_w_hb's Rm generalised
       to HY (HH kept or = 160.0f at bhvMario slots: my_chk_160 /
       tab_at_hbm); pole_hb_ne (vm: no pole's height is 100 / 160, so a
       non-Mario bhvMario slot is no used pole and is re-pinned by Qy);
       hbm_pc; ObjStep.hbm_gp / hbm_g (f160: of_int 160 = MH_160 via
       to_bits), supplied to hb_g.  (2) par51_ok: ObjStep.par51_g --
       pbc_ids_ok (vm: every 0x33 word's script is in OW.pbc_ids), Qfam_pbc
       carries it to st0, obj_w's ow_par gives a slot parent.  (3) la_keep
       (LOAD_ANIMATIONS, a POINTER store at window field 38): ObjFld's Hv
       generalised from cvok (fun _ => False) to cvok Pv with PS (Pv ->
       SafeB) / PG (Pv -> a symbol's block); ObjStep.fld_gtP / fld_gP (old
       fld_gt / fld_g are their False instances); la_ops_ok (vm: opc 39 ->
       byte2 38 and the script is in behavior_data's defmap, so it has a
       block by linkorder); SafeB of the stored block by R7: the script
       block is SafeB (HSafeB_scr), obj_w's scr_ok makes its word i+1 that
       pointer, mwf_real_chase_step.  ghost_keeps_of now takes par51 / la.
       TRAP: in ObjStep (Z scope) write `(v_i st + 1)%nat`.
       2026-12-06 M22: two keeps TRUE as stated and PROVED; ghost_keeps_r
       8 -> 6 (left: set42, addf, sumf, sit, begin_ok, gsfr).
       (1) hbo_keep (SET_HITBOX_WITH_OFFSET): census (playground/ProbeHbo.v)
       -- only bhv1Up / bhv1UpWalking / bhv1UpRunningAway /
       bhvHidden1UpInPole word 3, (30, 30, 0); no bhvMario / pole / sp
       state (HbKeep.hbo_cls, vm).  HbKeep's hole WIDENED [504,512) ->
       [504,524) in DB (Kd) and HB (Hz0): @520 is read by pole_pin (new
       HbKeep.pin_at_eq_hd: 520 kept only at a POLES slot) and row 4
       (tab_at_hbm now also excludes 520, kept at MARIOS slots); DB's new
       HD hypothesis = "520 kept at MARIOS or POLES slots" (hb case: k0 runs
       neither; hbm case: the store is at 504/508, Hz0M).  ObjStep.hb_gp's
       bound is 524 too; ObjStep.hbo_g = three hb_gp stores.
       (2) lcd_keep (LOAD_COLLISION_DATA): NEW LcdKeep.v (spine, between
       HbKeep and ObjStep): obj_w_lc (DB's copy with the hole at k0's
       [536,540) and coll_pin at k0 supplied, Hcp), lcd_pc (Pc across a
       cvok-Pv pointer store at @536: PhiW keeps EVERY slot whole -- owinc
       stops at 532 -- so k_all_wc with Qt = Qy = False, as ObjFld).
       ObjStep.lcd_ops_ok (vm: opc 42 -> LIDS + LIDM or BOXS + BOXM at
       offset 0, script in behavior_data) and lcd_g (SafeB as la_g; coll_pin
       via Qfam_id + runs_Vo).
       OPEN begin_ok: TRUE of real states but NOT derivable from GP: obj_w
       pins nothing at oBehavior @524 (only is_bhv tests read it), so the
       row quantifies over phantom oBehavior.  Discharge = new obj_w clause
       (in rings -> @524 = Vptr (live script block) 0; boolean form for the
       boot witness), carried by every obj_w keeper (~7 record sites +
       PK.obj_w_slots_h users), the spawn row (create_object's store) and
       unload, plus a Mem.perm fact for bhvHauntedChair / bhvMadPiano /
       bhvMessagePanel's blocks (valid_pointer at 0): multi-session.
       NEXT cheapest (unverified): sit_keep (field 42; sole reachable user
       bhvKoopaShellFlame, off WMotR's spawn graph -- needs a Qfam / closure
       fact).  sumf_keep writes oPos (obj_w reads it): not cheap.
       2026-12-06 M23 begin_ok: FOUND (phantom forall), fix DESIGNED, NOT
       threaded (STOP rule: > 3 open rows would newly ask more).  begin_ok
       asks @524 (oBehavior) of the current slot to be a valid pointer off
       bhvHauntedChair / bhvMadPiano / bhvMessagePanel's blocks; obj_w pins
       nothing at @524 (only is_bhv PREMISES read it), so the row ranges over
       made-up oBehavior values.  Fix: ow_core field ow_bhv : forall k, In k
       (concat rs) -> exists id b, In id live_bhvs /\ find_symbol id = Some
       b /\ load Mint32 @k*OSZ+524 = Some (Vptr b 0) (create_object stores
       the same pointer at @460 and @524; ObjOrigin.create_facts records
       both); valid_pointer from scr_ok's word-0 load; the three symbols
       outside live_bhvs (vm, unchecked).  COST OF THE NAIVE THREADING: obj_w
       sits in Pobjc, hence in GP / INVk, so every open row CONCLUDING INV /
       GP asks the new clause, at both XR (Hobj_cou_nt) and XT (Hobj_cou_t):
       ghost_keeps_r's set42, addf, sumf, sit, gsfr (5); rest_keeps'
       native_res_on (open_sites), sc_keep, wd_keep, an_keep, dtf_keep (5);
       pre_keep, post_keep (2) = 12.  (native_vals, sc_pre/free, wd_pre/free/
       dp, dtf_ff take INV as premise only; Hobj_ter_ctr / step_act rows read
       Pobjl as premise only; Hcam_ow_res is a footprint row.)
       CHEAPER DESIGN (multi-session): split obj_w = core /\ bhv_w and state
       the open rows over core; prove bhv_w across each row from the
       footprint its statement already gives (set42/addf/sumf/sit/an:
       explicit stores below @456; dtf: those plus a find_floor_height run,
       whose footprint must come from a proved body; gsfr: SFPn, (524,528) is
       an XBn window so no slot's @524 moves; sc/wd: unchanged_on off the new
       slot + create_facts' @524).  Then only native_res_on, pre_keep,
       post_keep (3) ask more.  Needs GP / INVk / BhvStep's row dispatch
       (Hinv_frame) restated around core: est. 2-3 sessions.
       2026-12-24 M24: four keeps TRUE as stated and PROVED (nothing restated);
       ghost_keeps_r 6 -> 2 (left: begin_ok, gsfr_keep).  NEW TyPosKeep.v (spine,
       between LcdKeep and ObjStep): obj_w_tp = obj_w across any change confined
       to slot k0's type @304 and position [160, 172), given (HPOS) the position
       kept at slots running pos_scripts (POLES / CANS / LIDS / MARIOS / REDS / HSTARS: the
       only scripts whose clauses read it) and (HTY) the type kept or a new WMotR
       type, not POLE, CANNON_BASE iff the slot runs bhvCannon.  tp_pc: Pc across
       one such store.  PhiW by k_all_wc, Q = other slots: a type store re-pins
       k0 (Qy; a cannon's seat comes from pin_at's T3 or kind_ok, seat_k0), a
       position store leaves it type-only (Qt; k0 runs no special script).
       Census (vm, playground/ProbePos.v): set42_val (outside the pole window
       only bhvCannon's CANNON_BASE), sit_val (only bhvBobombBuddyOpensCannon;
       bhvKoopaShellFlame's INTERACT_FLAME is no live script: flame_dead +
       Qfam_live), pos_cls (ADD_FLOAT outside the cannon's prologue and
       SUM_FLOAT: fields 6 / 7 / 8, no special script, no bhvRedCoin), so sumf
       was as cheap as the others.  ObjStep: tp_gp (one store), ty_gp / pos_gp
       (Qfam to st0), set42_g / sit_g / addf_g / sumf_g; addf's successor stays
       off the prologue by ObjInv.P_back.  ObjRows' set42_keep stays as set_g's
       argument.  REUSE for natives: a position store at a non-special slot is
       tp_pc's caseP.
       GREEN (full build, audit clean, unwired OK).  NEXT: begin_ok (M23's
       design), gsfr_keep (the natives' footprint, big).
       2026-12-24 M25: six rest_keeps rows PROVED as stated (12 -> 6): sc_pre,
       wd_pre, wd_dp, an_keep, dtf_ff, dtf_keep, now ObjRows.rest_done, supplied
       by ObjStep.rest_g.  Left: native_vals, native_res_on (open_sites),
       sc_free, sc_keep, wd_free, wd_keep.  NEW FfhGhost.v: a real
       find_floor_height run off a footprint-related ghost = int stores into
       find_floor's statics on the ghost (ss).  NEW RestKeep.v: inv_g0 (INV_k's
       memory agrees with a Pobjl memory off the cursor and slot k's relaxed
       cells) gives the entry facts; t_an / t_dtf reduce the keeps to the ghost.
       an_post got STRONGER (animAccel := 0).  ObjFldLo takes a pointer value
       into Pv (SafeB and mapped by every closing injection): ANIMATE's curAnim.
       TyPosKeep's position case also allows oMoveFlags @236.  Census (vm):
       an_cls (ANIMATE never in bhvMario / bhvCannon), dtf_cls (DROP_TO_FLOOR in
       no special script, not bhvRedCoin).
       FOUND: sc_free / wd_free do NOT follow from INV (obj_w admits fs = []),
       and TRUST wrongly said an empty list gives NULL.  The real
       allocate_object then unloads find_unimportant_object()'s slot (first of
       list 12; Sloop forever if none) and reuses it.  To drop the two rows:
       either a live-object bound, or extend ObjCreate.alloc_real's `fs = []`
       disjunct (unload_object walk, then the pop) and give sc_keep / wd_keep
       that second post.  Beware ObjCensus: the freed slot can be the RUNNING
       one (list-12 spawners), so sc_keep's INV at slot k would then be false.
       GREEN (full build, audit clean, unwired OK).  NEXT: sc_keep / wd_keep
       (ObjWorld across create_object's facts).
       2026-12-24 M26: sc_keep, wd_keep, wd_free PROVED (rest_keeps 6 -> 3: left
       native_vals, native_res_on (open_sites, 52 -> 51), sc_free).  The generic
       spawn keeper, for the natives' spawn_object calls too:
       SpawnRow.spawn_ghost (step ghost), over SpawnPc.spawn_pobjc (Pobjc),
       SpawnOw.obj_w_spawn (obj_w), SpawnNv (values: nv_body recognizer, s2_spawn
       / s2_soao / s2_ocpa for any load-closed set S; permissions: ps_*).
       SpawnRow.child_ok computes which script may be the child (live, not a
       pinned one, ring not 9 / 11, a live12 script on ring 12).
       Census (vm, SpawnRow.sc_chk_ok / wd_chk_ok): 28 is run live by bhvCannon
       (word 2) and bhvMistParticleSpawner; 55 by no live script.
       FOUND: sc_keep / wd_keep were FALSE at three live scripts:
       bhvShallowWaterSplash / Wave (55) and bhvBubbleParticleSpawner (28) spawn
       a water mover into ring 12, which obj_w's ow_dry12 excludes.  REPAIRED
       (invariant strengthened): ObjWorld.water_cut drops the three from
       live_bhvs, so wd_keep / wd_free are vacuous.  The ask MOVES to one open
       native, bhv_mario_update (NativeSweep.water_referrers): Mario's
       particleFlags hold no shallow-water / bubble bit (no water in WMotR).
       FOUND: sc_keep / wd_keep were FALSE as stated: phantom forall over m'
       (slot k's other bytes, permissions and stored pointers were free).
       REPAIRED: they now carry the handler's real run and the cursor pin.
       FOUND: obj_w admits a FREE slot k still named by a partition surface, by
       Mario's usedObj in a pole / cannon action, or by red coin #2's
       parentObj; a spawn into it breaks obj_w.  REPAIRED by SpawnOw.fresh,
       asked in sc_free: this OPEN row is now STRONGER
       (free list nonempty AND its head is fresh).
       A native calling spawn_object still needs: the free list nonempty with a
       fresh head; arguments with no pointer outside S; child_ok (lists 4 / 5 /
       10 run snap_object_to_floor, which ObjMake.create_real does not cover);
       its own body through nv_chk / pk_chk with its written globals in a ws
       passing ws_ok / ws_ok2; SpawnOw.spawned and angular velocity 0 at its end.
       ow_bhv: the keeper gives it itself (SpawnOw.obj_w_spawn's last case:
       spawned's third fact + child_cls's `In c bhv_ids`), so begin_ok's
       wrapper rows sc_w / wd_w and BhvKeep's bw_spawn / bw_sc / bw_wd are gone.
       TRAP: vm over create_object's fact list with open values does not end
       (inter compares values), nor does `apply conj` on a goal `In _ facts`
       (it unfolds In over the list): follow one cell through the stores
       (SpawnRow.fx_y / alloc_y) and split /\ syntactically.
       GREEN (full build, audit clean, unwired OK).  NEXT: sc_free, gsfr_w.
       TRAP: a Qed over `existsb _ OW.sp_scripts` rewritten under vm_tab does not
       end (the kernel unfolds the table); prove it over variables and
       instantiate (RestKeep.cls_gen).
       2026-12-24 M26 begin_ok: REPAIRED and PROVED (M23's phantom oBehavior);
       ghost_keeps_r 2 -> 1 (left: gsfr_w).  obj_w has the new ow_core field
       ow_bhv : bhv_w: every listed slot's @524 = Vptr (block of a bhv_ids
       script) 0, and bh3_ok: the three scripts BEGIN compares are linked and
       word 0 loads.  bhv_ids = live_bhvs minus its data symbols (meshes, anim
       tables).  Boot: ow_chk checks both (bhv_b, bh3_b).  ObjStep.begin_g.
       DESIGN USED (not M23's core split, no GP / INVk restatement): the clause
       sits in obj_w, and the open rows whose own footprint decides it take it
       at their END memory as a premise BW, supplied by proof: gsfr_w
       (BhvKeep.bw_sfp, by ObjRows.gsfr_of_w); the spawns' keeps too until
       the generic keeper replaced them (entry above).  Asked more: native_res_on (open_sites), pre_keep,
       post_keep = 3.  The an / dtf keepers (ObjFldLo,
       TyPosKeep) carry the clause unchanged.  ow_scr's footprint lists are now
       vm_tab's scripts ++ BH3.
       TRAP: the Qed of a lemma that rewrites a forallb over vm_tab / live_bhvs
       ran 49 min; prove it over variable lists and instantiate.
       Never convert `In x bhv_ids` to `In x (filter ..)`: ObjWorld.bhv_ids_eq.
       A native that writes @524 (cur_obj_set_behavior: bhvYellowCoin only,
       ycoin_bhv) must store a bhv_ids script: part of native_res_on now.
       GREEN (full build, audit clean, unwired OK).  NEXT: gsfr_w.
       TRAP: `build.sh X.vo` without `-f CoqMakefile` says "Nothing to be done"
       and rc=0 (the top Makefile has no .vo rule): nothing was checked.  Use
       `build.sh CoqMakefile` (after a _CoqProject change), then
       `build.sh -j4 -f CoqMakefile proofs/.../X.vo`.
       Probe tools: playground/Sweep2.v, Sweep3.v, decode_ident.py, native_scan.py.
       TRAP: `tauto` in a section with a Qfam hypothesis hangs (ObjInv / ObjVmSwap);
       prove `In CANS [POLES; CANS]` by `right; left; reflexivity`.
       TRAP: a generic eapply/eassumption combinator over the keep rows hung
       ObjRows; spell the keeps' binders out (ObjRows.rows_k).
       Deact next needs an SKc variant with a hole at slot k's [116,118) (only
       free_off -- value 0 -- and mact -- not Mario -- read it).
       TRAP: never `unfold FieldWin.ucl` in a hypothesis with variable offsets (2^15
       lia case split); keep ucl atomic and use ucl_eq / ucl_lo / ucl_disj / ucl_field.
       TRAP: `cbn; tauto` (and congruence on Ptrofs.repr) for `In 57 [1; 3; ...]` over Z
       literals can take 20+ min; use `cbn [In]; repeat (first [left; reflexivity | right])`.
       OPEN: discharge Hobj_ter_ctr ((A) walk the loader + one-load induction, or
       (C) a loaded flag in INV_k) and the cou_keeps rows.
       TRAP: names bound by `match goal with H : ...` vanish after the match --
       `rename H into X` inside it.
       Next (W2/W3, coordinator OK'd INV_k = Pobjl with ow_vm relaxed at slot k + cur):
       Hinv/Hinv_cur/Hinv_frame for INV_k; discharge row_keeps (phantom rule: a keep
       false without a script tie => strengthen INV with script-tied pins, checked on
       the start witness, log FOUND/REPAIRED); prove step_rest_row from loop_pre +
       cou_real. The CALL_NATIVE residual stays one row (59 generic + 13 special
       natives; Mario's bhv_mario_update: check how much mario_hole covers); then the loop INV = obj_w minus
       the current slot's ow_vm, and wiring dloop into Hobj_step_rest (PRIORITY);
       the pre-/post-loop code of cur_obj_update; the loop INV = obj_w minus the current
       slot's ow_vm; then narrow Hobj_step_rest.
       DONE 2026-11-03 (ObjWorld 3e): obj_w gains ow_mact (Mario ACTIVE + in bhvMario),
       ow_resp (respawnInfo targets), ow_gfx (graph links of all 240 nodes); FOUND
       Hobj_unload false over the old obj_w, REPAIRED; SKp covers [4,16); ow_ids has
       gObjParentGraphNode; SCRIPT narrowed to wmotr_closure_b (live_bhvs). PERF TRAP:
       `proj1 (forallb_forall _ _) <vm lemma>` over a computed list hung 15 min -- state
       the inclusion generically (forallb_existsb_incl) and instantiate.
       DONE 2026-11-03 (ObjWorld 3f / 3g): ow_msurf (Mario's wall / ceil / floor NULL, off
       the main pool P, or an in_sp slot of it; FOUND Hobj_unload false over the respawn OR
       into P, REPAIRED; NOT in_sp-only: the boot witness's floor was s_chain's stand-in
       block bs; since 2026-11-03 it is find_floor's hit, an in_sp slot, so tightening
       ow_msurf to in_sp / NULL is open) and ow_par (parentObj NULL or a slot; the 12 pbc scripts' slots have a slot
       parent, pbc_ids_ok). Kbm lists gained 96 / 100 / 104 (PollKeep, Hcam_ow_res).
       DONE 2026-11-03 (ObjWorld 3h, for BhvStep): ow_mvm (Mario's slot's VM cells are a
       reachable bhvMario state; vm_at names vm_ok's body, vm_ok_at), ow_anim (the 4
       LOAD_ANIMATIONS tables + 24 Animation structs hold their initializers chunk by chunk,
       anim_tabs_ok / anim_structs_ok tie the lists to vm_tab and the linked level data),
       ow_cls (a POLE / CANNON_BASE slot, and any slot a partition surface points at, runs
       a state of sp_scripts -- the same computation as BhvStep.sp_scripts -- so a generic
       slot is read by no kind / ANGV pin: sfr_keep's class tie). Checked by vm at m11 and
       after the witness frame. Keeps: PollKeep.obj_w_slots_g (anim ids joined ow_ids;
       VM cells are slot fields; the walk half `cls_surf_at` rides in `surf_keep`, now a
       pair, proved by `cls_surf_ext` from surf_obj_ok_ext's own hypotheses; CamRows /
       ClearKeep updated, ClearKeep.cls_keep_hd for the zeroed dynamic heads). PERF TRAP: `apply existsb_exists in H` with H over
       `BhvVM.vm_tab` hangs (unification unfolds the table); unfold the wrapper first.
       PROBE PATTERN: copy StartTerrain up to wchk_gen_true, turn wchk's tail into a tuple
       of the loads / sub-checks, `Eval vm_compute` (~9 min); `++` there is string append.
    The object world `ObjWorld.obj_w` is in `fb_ok` (no phantom ∀ over object lists) and is
    PROVED at the boot witness, which now runs the real init_graph_node_start + clear_objects
    and Mario's spawn_objects_from_info; one real area_update_objects runs from it
    (`StartSat.objects_runs`). Discharge order: B2 (done) -> B3 -> B4/B5/B6.
    The controller poll is REAL since 2026-10-23
    (`PollFlank.v`, libultra `osContStartReadData.c` linked as TU 46): `seg_input_spec m i m0` is the real
    `osContStartReadData` (or no request) then the real `read_controller_inputs`, walked down to the
    existing OS/SI floor (`si_raw_dma_spec`, `recv_mesg_spec`) and `sqrtf_spec` -- NO new floor row.
    The capstone's no-A premise is now `PollFlank.pif_a_real` on the PIF reply bytes (TRUST 0.1);
    `a_used_real` is a proved conclusion (`poll_ok`). FOUND: `__osPackReadData` puts 0xFFFF in the
    request's button word, so an unplugged port reads "A" -- the premise ignores ports with error
    bits (`rxLen & 0xC0`), as osContGetReadData does. NO labeled premise left in the poll segment (2026-10-26):
    audio_game_loop_tick / select_gfx_pool, which run between the two calls, are real walked code
    in the segment (`MidKeep.mid_keeps`, row `Hmid_keep` discharged as `mid_keep_linked12`; the pool
    pointers + gGfxPools joined `safe_ptr_syms` as `CensusV2.gfx_safe_syms`; GOAL 1's facts by UcKit). The Phi / plat_still / OW carries are
    PROVED (2026-10-26, `PollKeep.srd_keeps` / `rci_keeps`, via `FootWalk` (generic footprint
    walker) and `Generic/PermWalk` (permission-preservation body check)); HeightFrame row
    `Hsrd_keep` (new) and the strengthened `Hpoll_ok` are both discharged on the link. `ctl_w` gained P1 / P3 / demo-NULL / maxctl / controllerData clauses
    (StartSat proves them at the start); `stored_globals` gained gControllerPads, __osContPifRam.
    HeightFrame `Hypothesis` lines 19 -> 21 (unchanged by the plat_still merge): generic-section rows
    `Hsrd_ok` / `Hpoll_ok`, both DISCHARGED in HeightLinked12 (`srd_ok_linked12`,
    `poll_ok_linked12`); the linked section has 11. The poll's `plat_still` carry is proved (PollKeep).

  The coin link is also open.
- `docs/TRUST.md` is the ledger of everything a reader must believe. Read
  `Print Assumptions` (`pipeline/assumptions.sh`) together with the Hypothesis rows:
  holes appear as axioms, but assumptions appear as rows.

## What counts as progress

1. **Eliminate a row.** Prove it for the real program.
2. **Refine a row** into sharper real pieces that can each be discharged, even if the
   count goes up. This counts only if the new rows:
   - are about real program objects (named functions, fields and offsets from
     `generated/`);
   - are strictly more precise than what they replaced;
   - have a credible discharge path;
   - are consumed on the spine.

   Decompose the gap; never collapse it. A row that restates the conclusion is laundering.
3. **Partial work aimed at 1 or 2, on the spine.** Half a closure on the spine beats a
   finished lemma in `Unwired/`.
4. **Finding that a row, number or design claim is false.** This is progress too, and
   often the most valuable kind. Examples: E3's Δ_pot, the VIRTUAL_TO_PHYSICAL UB frames,
   the flank ∀-rows.

`Unwired/` work isn't done until it is promoted: `git mv` it onto the spine and have a
spine file use it. Otherwise say plainly that nothing consumes it yet. CI's firewall
forbids the spine from importing `Unwired/`.

## We don't need `forall`: SM64 is one specific codebase

One program, one call graph, one set of externals. A row that quantifies over every
`le` / `fd` / `ef` / memory can admit states the game never produces. Then a true fact
becomes a false row. It happened repeatedly:

- `forall le m` in a per-`Sassign` check, where a temp was allowed to alias Mario's block
  although the program had just loaded it from `marioObj`;
- the GOAL-2 flank rows, "spec ⇒ MWF m ⇒ MWF m'" over every m' matching loose y/action
  clauses;
- "y ≤ YMAX is preserved by a frame": false, since upward velocity is unconstrained;
- the crux row with a Φ that lacks an action whitelist, which would range over mem_ok
  memories in A-gated actions.

The fix is always the same: reason about the actual execution, or enumerate the actual
finite set. If a row looks true but won't go through, first ask whether it ranges over
states the program never reaches. Also ask whether each premise is satisfiable: an
unsatisfiable oracle premise makes everything above it vacuous (the P1′ lesson).

## PIPELINE, not bespoke

Every fact about SM64 comes from the clightgen'd AST in `generated/`. Pin constants and
offsets there with `vm_compute` (e.g. `mario_pos_offset_concrete`), and never transcribe
them by hand. Numbers the proof depends on (budgets, level data) come from tools that read
the vendor source, such as `tools/goal2_ladder.py` and `tools/goal2_budget.py`, not from
prose. Check prose against code before building on it.

## How to add an `ffw` fact (GOAL 2's frame-world invariant)

`FfWorld.ffw` is `Ple .. /\ (exists d, ffw_facts G bm m d) /\ floor_data G m`. Here
`d : ffw_wit` is a record of witnesses (`fw_bo`, `fw_ab`, ...) and `ffw_facts` is a record of
named Prop fields (`ff_Lo`, `ff_D4`, `ff_LBS`, ...). Consumers never destruct it by position.
`ffw_unpack EX` names everything and keeps `FWF : ffw_facts ..`. Rebuilds go through
`ffw_rebuild` / `ffw_rebuild_off` / `ffw_keep_off`, whose premises are about the read set
(`ffw_read` / `ffw_read_s` / `ffw_surf_ok`), not about the list of conjuncts. To add a fact:

1. Add a field to `ffw_facts`, plus its hypothesis name in `ffw_unpack` (the `fresh`, the
   `pose proof .. as [..]` and the `ffw_simpl_in`). A new witness instead goes in
   `ffw_wit`, in `ffw_simpl`'s projection list, in `ffw_unpack`'s `destruct d` and in
   `ffw_rebuild`'s `mk_ffw_wit`.
2. If the fact is memory-free, `ffw_rebuild`'s closer already handles it (`assumption`).
   If it reads a cell of Mario's state, add the cell to `ffw_bm_cells`. If it reads a cell
   elsewhere, add a disjunct to `ffw_read` and to `ffw_read_split` (and one closer case in
   `ffw_rebuild`). Every keep proof then gets one more "cell unchanged" goal, closed by
   adding one alternative to its closer list.
3. Establish the fact at boot: add one bullet to `StartSat.ffw11`.
4. A new region also goes in `ff_rl` / `ff_rl_of` and `ffw_reg_ids`, and its symbol fact
   goes in the region lemmas' rewrite lists (`ffw_rl_cases` and the next two). The walk
   machinery's own region list (`FfRun.R0F`, each row's `Eff` / `ff_sizes`) is separate.
   That is the walk's region set, not ffw.

Measured 2026-10-24: a dummy `ff_DUMMY : True` field took 3 lines in `FfWorld.v` (the field
and two names in `ffw_unpack`) and 1 bullet in `StartSat.ffw11`, and no other file changed.
The throwMatrix pin (a witness `bfa`, a region, a symbol fact `ff_SFA` and a read of Mario's
object `ff_LTM`) needed the following outside FfWorld/StartSat:
- one closer alternative per keep proof: the rows' `apply CO`, RenderKeep's `LHo`,
  ProRows' `LHz`/`ozp_k`, FrameSplit's extra `ffw_keep` premise;
- the walk-side region plumbing.

There were no destruct or rebuild edits.
`lvl_w` is the same: `lvl_sym` is `exists id, In id lvl_ids /\ ..`, so a new level cell is
an entry in `lvl_ids` plus its `lvl_w` conjunct. `lvl_w_keep_rl` / `lvl_w_unch` re-prove
generically.

## The audit (the floor)

```bash
bash .claude/skills/proof-discipline/discipline_check.sh
```

It runs the build, checks for holes, checks each capstone's axiom footprint, and runs the
firewall/orphan check. It also prints the residual surface. Run it before committing proof
changes. To audit a specific capstone:
`discipline_check.sh SM64.Proofs.<Path>.<Module> <theorem> ...`.
Always build via `pipeline/*.sh`, never bare `coqc`: a bare `coqc` can report a false green.

### Fast iteration and the shared .vo cache (opt-in; the audit uses neither)

- `bash pipeline/build.sh --quick -j2 [X.vo ...]` builds `.vos` files (`coqc -vos`), which
  skips the BODY of every `Qed`/`Admitted` proof. Use it to check that statements and their
  consumers line up after an edit. It proves nothing. Never commit on it alone. Use it
  AFTER a full (or cached) build. A file's `.vos` is then empty and its consumers load the
  `.vo`, so an edited walk file re-checks in seconds (measured: TerrainRun 843 s full vs.
  14 s, BootRun 715 vs. 13, PoleControl 640 vs. 4). From scratch it is no shortcut: the
  whole tree took 65 min at -j2, because these are NOT skipped:
  - `Definition`s and `Defined` terms, and `Eval vm_compute` inside a `Definition`
    (`mario_anim_data` alone takes 9 min);
  - any proof inside a `Section` that has no `Proof using` (coqc -vos cannot skip it; checked
    on a toy). The `*Row.v` files, for example, still cost 5 min each;
  - PositiveControl (25 min, 10.8 GB, cause unknown).

  A `vm_compute` inside `Lemma … Qed` outside a Section IS skipped. `--vok X.vo` then checks
  X's proofs against its deps' `.vos` files.
- `SM64_VO_CACHE=$HOME/.cache/sm64-vo bash pipeline/build.sh -j2 proofs` shares compiled
  outputs between worktrees. When a file's source, coqc flags, toolchain and dependency `.vo`
  bytes all match an earlier successful compile, its `.vo`/`.glob` are copied in
  (`[vo-cache] HIT`) instead of being rebuilt. Two worktrees compiling the same key at the same
  time compile it once (`WAIT`). Use `--no-cache` to bypass it, and
  `bash pipeline/vo_cache_gc.sh [GB]` to trim it (default 10 GB).
- `discipline_check.sh` ignores `SM64_VO_CACHE` unless `DISC_USE_VO_CACHE=1` is set. It never
  reads `.vos` files.

## Before claiming progress, answer

- **What got more real?** Name the placeholder that became a generated-AST object, or the
  row that was discharged or sharpened.
- **New assumption?** Is it a refinement or a laundering? Update `docs/TRUST.md` in the
  same commit.
- **Spine or island?**
- **Statement fidelity:** do `step`, `mem_ok`, `Phi` and `y_le` still mean what their
  names claim?
- **Non-vacuity:** are the rows jointly satisfiable? Does a positive control or real-game
  tether (`experiments/oracle`) exercise them?

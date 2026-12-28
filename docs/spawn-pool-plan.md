# Spawning: a free slot, and a fresh one (design)

Replaces `BhvStep.sc_free`. It used to say "the free list is nonempty and its head is fresh"; since step 1
(section 6) it says "if nonempty, then fresh", which is still false over the invariant. Read from `generated/`; status of each claim is marked PROVED / BY READING / OPEN.

## 1. What the real code does

`allocate_object` (`generated/spawn_object.v`):

1. `try_allocate_object(list, &gFreeObjectList)`: pops the free list's head `k`, links it at the
   tail of `list`, relinks its graph node. Empty free list: returns NULL, writes nothing.
2. On NULL: `find_unimportant_object()` returns `gObjectLists[12].next`, or NULL if ring 12 is empty.
   - NULL: `while (TRUE) {}`. The console hangs. Our semantics has no terminating run, for the same
     reason, so nothing undefined is hidden (`FullPool.spin_none`, PROVED).
   - else `unload_object(k)`, then step 1 again, which now pops `k`.
3. Stores into slot `k` only. `parentObj` first becomes `k` itself, then the spawner's argument.

`unload_object(k)` writes `activeFlags`, `prevObj`, `throwMatrix`, graph flags and links of `k`, its
list neighbours, and sound state. It leaves `k`'s script cursor, `behavior` and raw data as they were.
Nothing checks whether `k` is active, or whether it is the running object.

**Can the victim be the running object? No, in WMotR.** Ring 12 runs only `ObjCensus.live12` scripts.
- None of them runs a spawning opcode, 28 or 55 (`FullPool.spawner_not12`, PROVED).
- Two can spawn from C: `bhvSmallParticle` (`bhv_particle_loop`) and `bhvSparkleSpawn`
  (`bhv_sparkle_spawn_loop`). Both only call `try_to_spawn_object`, which returns NULL when the free
  list is empty, so they never evict (BY READING; needs a census lemma).
- So the comment in `NativeVals.v` ("which may be the running object itself") is too pessimistic.

If it could happen it would be bad: the slot would restart as the child in the middle of its own
script, and the ring-12 walk could run on through another list's head.

**A C function can still hold a pointer to a victim** (it spawns A in ring 12, then B evicts A). It
would then write into B. Not checked per function; each native site must rule it out or allow it.

## 2. Full pool: needs no new clause

`FullPool.v`, all from `ow_core` as it stands today (PROVED):
- `victim_surf`, `victim_used`, `victim_coin`, `victim_mario`, `victim_hstar`: ring 12's head is named
  by no partition surface, is not the pole or cannon Mario is on, and is not coin #2, its parent,
  Mario or a hidden star. Reason: all of those run scripts outside `live12`.
- `alloc_full`: a terminating call from a full pool = the real unload of `k`, then an ordinary
  allocation of `k`, with rings, free list, graph shape, footprints and slot values.

Threaded (section 6 step 1): `UnloadOw` asks `not_key` instead of an inactive slot; `alloc_any` / `took`
give one shape for both cases through `ObjMake`, `ObjOrigin`, `ObjChild`; `SpawnRow.took_ghost` is the
ghost step (`SpawnPc.evict_pobjc`), `SpawnRow.pre_full` shows the running object is not in ring 12.

## 3. Free slot present: is the head fresh?

The free list is last-in first-out, so the head is the slot freed most recently. Carry it for every
free slot, `pool_fresh := forall k in fs, fresh k`. Each pop keeps it, so a C function that spawns
several times needs it only at its entry.

| Part of `fresh` | True in the game? | Proposal |
|---|---|---|
| Coin #2's parent | Yes: the parent is the hidden star, never freed before 8 coins | **Deleted (2026-12-27).** `coin2_par` was only carried; no proof used it. `bhv_red_coin_loop` reads the parent only once the coin is touched. A weakening: rows ask less |
| `usedObj` on a pole or in a cannon | Yes: poles and cannon bases never deactivate | Clause U1: in `used_acts`, `usedObj` is in a ring and active (strengthens `tie_ok`'s second half) |
| Surfaces | Yes during object updates. **No between frames** | Fact S1 of the object stage, not a clause of `obj_w` |

**S1**: "no partition surface names a free slot".
- After `clear_dynamic_surfaces` only static surfaces are left, whose `object` is NULL. That NULL is
  not carried today (`surf_obj_ok` allows a slot), so it is a further fact, checkable at boot.
- During the updates, surfaces are added only for the running object, which is in a ring, and
  evictions are harmless by section 2.
- It breaks at `unload_deactivated_objects`: a finished cannon lid clears its `activeFlags`, still
  runs `load_object_collision_model` in the same update, and is freed at the end of the frame.
  Its surfaces name a free slot until the next clear.
- The next clear is **skipped when time is stopped** (`gTimeStopState & 0x40`). So at a frame
  boundary S1 itself cannot be carried.

**T1 (no lid is freed in a frame that ends by stopping time): TRUE in the game, BY READING.** Not a safe clause to
carry: it needs a clock across the buddy, camera, lid and Mario's dialog (clause H below has it). Count from the frame U in which the buddy
unlocks the cannon (generated constants: `SpinFree.lid_clock_value`):

| Frame | Lid (both run together) | Buddy and camera |
|---|---|---|
| U | | the first dialog's stop is over by the end of U |
| U+1 | action 0 to 1 | `CUTSCENE_PREPARE_CANNON` starts, 170 frames, never stops time |
| U+62 | action 1 to 2 | |
| U+143 | deactivated, surfaces loaded, freed | |
| U+173 | | second dialog: `cutscene_dialog_start` sets bit 2 (30 frames to spare) |

- From U to U+173 Mario is held in `ACT_READING_NPC_DIALOG` (intangible, state 8). His other actions that stop time
  (star dance, sign, automatic dialog, save dialog, putting on a cap) cannot run.
- A red coin star in flight: coin 8 comes before the dialog, its stop starts within 6 frames, the buddy needs 8 to speak.
  So the stop starts first, freezes him, and is over before U. (`obj_w` excludes it anyway: coin #2 is uncollected.)
- Cannon already unlocked at entry: the lids go in frame 1. No stop is set in frame 1. In the game they load nothing (Mario
  is over 1000 away), but H does not say so: that needs the value of `sqrtf` (TRUST 3.5).

**Is the "spin rule" needed? No, given H, U1 and S1 (BY READING; not yet a lemma).** The rule was: a slot named by a
surface is free, or does not run a spinner (`Unwired/SpinFree.v` holds its censuses). S1 with H replaces it:
- Slots are freed only by an eviction (harmless, section 2) or by the unload that ends the object stage.
- The unload frees a slot that a surface names only if it is a lid's: a box that deactivates loads nothing in that update.
- For that lid H says: no stop is requested (`LidHold.hold_T1`). So the end of the frame leaves "time stopped" off, and the
  next frame clears the partition before anything can spawn. If a stop is on, no lid was freed and S1 was carried over.
- So every spawn site, also the three that spawn spinners, meets S1. What must be carried between frames is
  "S1, or no stop is requested", not S1 itself.

**FOUND: the box breaks the platform fact even when time never stops.** `gMarioPlatform` is not a surface. If Mario
stood on the lid when it was freed, the pointer names the free slot. In the next frame the box runs before
`apply_mario_platform_displacement`; in action 4 it spawns 20 spinning triangles, one can take the slot, and Mario is
rotated about it. So the box site of `native_res_on` (`bhvExclamationBox`@8) is FALSE over today's invariant (BY READING), T1 or
not. In the game Mario is in the dialog, about 400 units from the lid. Distance to the box does not help: one is
about 265 units (level) from that lid, and it reaches action 4 about 8 frames after the hit.

**Clause H** (`LidHold.v`, `hold` between two object updates, `hold_b` between two frames). In words:
- *Lids.* Locked: every lid is active, in action 0. Unlocked, each lid still in its ring is in one of:
  - D0: it has not run yet, no stop is requested or running, and Mario is where he entered (`entry`: action
    `ACT_SPAWN_NO_SPIN_AIRBORNE`, x = -67, z = -16).
  - D1: its first update removed it; no stop is requested or running; Mario's object has |x| <= 2000 (`box`). Its surfaces
    may be loaded.
  - D2: Mario is held and the camera shot's clock is at most the lid's clock.
  - Every update starts at script word 0 or word 8 (`at_start`): from a word between them the init would run again and remove
    an unlocked lid at any clock.
  - In D0 and D1 every surface that names the lid has |x| >= 2500 (`off_box`; the lids are at x = -4456 and 3712).
- *Why D1 is kept through its frame.* Order (`f_update_objects`): clear surfaces, lids, platform move, Mario, unload, platform
  read, stop bits. So a D1 lid lives from ring 9 to the unload of one frame, and Mario moves once, after it. He starts at
  `entry` on no object, and his action has forward speed 0. Mario's step needs `entry`, not only `box`: the
  stage proof must carry `entry` from the frame's start to his update (OPEN; not a clause between frames).
- *Why D0 lasts until the lids' first update (BY READING).* Before ring 9 the frame runs only `warp_area`,
  `check_instant_warp`, `clear_dynamic_surfaces` and ring 11 (coin formations; the boxes are in ring 9 with the lids, which got the first two slots). None moves Mario, sets his action
  or, without a warp, requests a stop (`LidCensus` has the stops).
- *Held:* he reads the buddy's dialog (state 8) beside the buddy, the buddy waits for the camera, no stop is requested.
- *Buddy:* he stands at (3684, 4660), speed 0, hitbox at most 100. Past idle, Mario waits or reads beside him.
- *Time stop:* if requested, Mario's action or the camera's cutscene is one of those that request it.
- *Camera:* no cutscene means both its counters are 0.
- *Surfaces:* no dynamic surface reaches the strip beside the buddy.
- *Between frames also:* no removed lid is left; no stop is running while an unlocked lid is left; Mario beside the buddy
  or at the entry stands on no object;
  his state's x and z are his object's.

| Checked | Where |
|---|---|
| Cells and constants against `generated/`; only Mario's code, among live scripts, can request a stop | `LidHold.cells_ok`, `LidCensus.v` PROVED |
| H implies T1; the lid's and the camera's clocks | `LidHold.hold_T1`, `T1`, `clk_step`, `cam_step` PROVED |
| H implies no floor under Mario names a lid that is freed | `LidPlat.lid_floor` PROVED |
| H with the place clause (`holdp_b`) at the real start and after one frame, cannon locked and unlocked | `LidStart.hold_start` PROVED (unlocked: the same start with the save bit set) |
| The lid's natives and the end of its update do `lid_next`, then the timer step; that keeps `holdv` | `LidStep.loop_run`, `init_run`, `tail_run`, `holdv_step` PROVED; joined through the script by `LidUpd.upd_run` |
| A lid's load keeps `off_box` and `aside` (both lids), given the place clause | `LidSurf.lid_off`, `lid_ds` PROVED |
| A box's load keeps `aside`, given the place clause | `LidSurf.box_ds` PROVED |
| The place clause (`LidPlace.places`) gives the loader's `xf_ok` | `LidPlace.placed_xf` PROVED |
| The place clause is kept by the lid's and the box's own updates | OPEN |
| `fat` for any new floor | OPEN (below) |
| Mario's one step from `entry` stays in `box` | OPEN |
| The buddy's loop code keeps H, every branch (`BuddyStep.loop_hold`) | PROVED from hypotheses on its callees and on the state `St` (all OPEN, listed in the file). Two need the value of `sqrtf`: `object_step` keeps him in place, and the search for the lid finds it |
| H is kept by the other steps | BY READING only |

Repairs made to the first draft (it was true, but no step could have kept it): the buddy's place and hitbox (without
them touching him does not put Mario near him); walls and ceilings, not only floors (a wall could push Mario away);
state position = object position (platform displacement moves only the first, collision tests read the second).

**The lid's whole update** (`LidUpd.upd_run`, PROVED): a real run of `cur_obj_update` at a live lid gives
`rd_view m' = Some (put v l')` with `upd1`, and `holdv` is kept (locked, waiting, opening, removal, unlocked at entry).
- Its entry premises, beyond `ow_core`: `sav_ok`; the camera's block is neither a global nor the surface pools' block;
  the loader's state (`CtrObj.Kc`); and, for an update that starts at the loop, `collisionData` = the mesh
  (`coll_pin` allows NULL there: OPEN).
- OPEN: the surface half (`ds`, `off_box`) across the loader's call. `SurfLocm.lid_run` now also says each new surface has
  its x and z within 224 * `c 3` + 1 of the translation (`g_sv`; `c 3` is 1 at angles 0, else 2). What is left:
  1. *H's place clause* (`LidPlace.places`; H is `LidPlace.holdp`), for the lids and the boxes, all in ring 9:
     - each lid: x in home .. home + 200, y at most 31 under home, z = home, face angles 0, scale 1; while live, x and y also
       follow its clock (`lid_prog`). Each box: x, z = home; scale at most 2 in action 2 after its first update;
     - `throwMatrix` NULL, or `transform` built from such a place: for these two scripts only `transform_object_vertices`
       builds it (BY READING: the end of `cur_obj_update` does so only for flags 0x200 and 0x800, which they do not set), and
       a frame that does not draw the object keeps it. So a stale matrix lags the lid, inside the same x range.
     - OPEN: the lid's update keeps it. `LidStep.loop_run` gives only the footprint of the position, not its new value.
  2. *The lid at (3712, 5200)*: DONE. With angles 0 the rotation is the identity (`SurfXf.rotate_run0`), so the transform
     reaches 224, not 448: z >= 4976. `aside` now asks z >= 4970 (the strip ends at 4840).
  3. *`fat`* (floors only; box walls are not `fat`). `add_surface_to_cell` uses list 0 only for normal.y > 0.01, and then the
     integer ny is not 0, whatever `sqrtf` gives. To say so per list, `cell_run` must know that a dynamic list shares no node
     with another list (true after the clear, when they are empty; a fresh node keeps it): one more field of `lst`.

## 4. Who asks more, and the STOP rule

- **S1 and U1:** two open rows, `native_res_on` and `post_keep`; also the proved
  `GsfrKeep.gsfr_pc` and `PreKeep`. Within the limit.
- **H** (STOP rule waived for it). Who must keep it:

| Who | Must show |
|---|---|
| Lid native (`bhvCannonClosed`, in `native_res_on`) | its clock steps by one (`clk_step`); what D0's update loads is off the box |
| Buddy native (`native_res_on`) | unlocks only with Mario in state 8 and no cutscene; finds a lid; never moves |
| Other natives (`native_res_on`) | footprint: none writes a cell H reads; box surfaces stay off the strip |
| Mario: interaction | talking starts only by touching the buddy: needs "he is in Mario's collision list, so within 137", a fact of the stage from `detect_object_collisions` to Mario's update, not a clause |
| Mario: waiting and reading rows | they do not move him or leave by themselves (both intangible): handlers PROVED (`MarioTalk.wait_run`, `read_run`); wall pushes OPEN. Plan for all of Mario's code, and four facts H lacks: header of `MarioHold.v` |
| Mario: the 7 actions of `LidHold.STOPA` | they drop the request before they end |
| Mario: every other action row | does not request a stop (`LidCensus.stop_callers`) |
| Camera (`Hcam_phi`) | the four cutscene cells, the timers, the stop bits |
| End of frame (`post_keep`) | unload, platform, stop bits |

- `Hcam_ow_res` is a footprint and is not affected.

## 5. The 36 native sites

They need the same spawn step at a C call instead of at opcode 28:
- "The pool is not full" disappears as a requirement (section 2).
- `pool_fresh` at the entry gives freshness for every spawn in the function.
- What remains per site is its own work: child class, footprint, held pointers, values (23 done).

After section 2 alone they are still blocked, on freshness. S1 and U1 unblock them; S1 across frames, and the box's
platform fact, need H.

## 6. Order

1. Section 2 (THREADED; `coin2_par` is deleted, 2026-12-27). No row asks more. `sc_free` shrinks from "nonempty and
   fresh" to "if nonempty, then fresh". Worth landing alone.
2. The footprint lemma for U1 and S1, then U1. Needs `ObjWorld.v`, so after the branch changing it.
3. H, by file:
   1. `LidStep.v` (new, `Unwired/`): a real run of the lid's native is `lid_next`, then `tail`.
   2. `BuddyStep.v` (new): the buddy's native keeps `holdv`; needs the lids' positions (`ObjWorld.lid_pos`).
   3. `CamStep.v` (new): `play_cutscene` and the cutscene start keep the camera cells; feeds `Hcam_phi`.
   4. DONE (`Unwired/`): `MplatRun.mplat_run_at` says `fx`, `fz` are Mario's object position, and
      `LidFloor.mplat_lid` gets the platform clause from `LidPlat.lid_floor`. The call comes after the unload, so H
      is taken before the unload. `LidUnl.mplat_unl`: the unload keeps Mario's object position and the floor lists.
   5. `ObjWorld.v` / `ObjStep.v`: add `hold`; `StartSat.v`: from `LidStart`; then `NativeSweep.v` and Mario's rows.
4. S1 inside the object stage, with "S1, or no stop is requested" between frames; then `sc_free` and the 36 sites.

## 7. A red coin initialized with no hidden star (design only, nothing threaded)

**Finding: the invariant already rules this out.** `obj_w`'s `coin2_ok` contains `hsl_ok` (C6): while coin #2
is uncollected, a slot in ring 6 runs `bhvHiddenRedCoinStar`, sits at (-160, 1950, -470) and is active. TRUST
and commit eb15867b still list the phantom; it was found before that clause. No new clause is needed.

What the real code does (BY READING `generated/`):
- **Order.** `load_area` calls `load_area_terrain` first (it places the eight macro coins), then
  `spawn_objects_from_info` (the star; act mask 0x1F, every act). No object script runs in between. So all nine
  slots exist before the first `bhv_red_coin_init`, in whatever order ring 6 runs them.
- **Before the star's own init** its counter is 0 (`allocate_object` zeroes it), and 0 + 8 coins <= 8.
  Its init sets 8 minus the coins it counts.
- **The star goes away** only in its loop at counter 8, or in its init with no coins left. Coin #2 pending
  keeps every counter < 8 (`rcount_lt8`), and it is counted at init.
- **With no star found** the coin's parent becomes NULL. The count inequality survives (a collected coin
  leaves the pending set and adds nothing). What fails is `coin2_par`: coin #2's parent must be itself or a star.

**Smallest true clause.** If `coin2_par` is deleted (section 3), the coin's init needs no star at all: the count
ignores parents. Then `hsl_ok`'s existence half has only one reader, `StarLink.star_out`'s "a star is there".
`hs_tie` (an `oBehavior` star runs the star script) is still read when the coin's loop adds to its parent:
the parent must be a star or NULL, or the add hits rawData[27] of an unrelated object. So the loop, not the
init, needs "each coin's parent is NULL, itself or a star". For coins other than #2 this is not carried today.
A coin whose parent is still itself would add to its own cell, which no clause reads.

**Who must keep it.**
| Who | Obligation | Status |
|---|---|---|
| Script spawns, evictions, end-of-frame unload | star not freed, child is no star or coin | proved |
| `bhv_red_coin_init` (`bhvRedCoin`@7) | search returns NULL or a ring-6 star | open, in `native_res_on` |
| `bhv_red_coin_loop` (@10) | the parent fact above; counter + 1, pending - 1 | open, in `native_res_on` |
| Star init / loop (@2, @5) | not deactivated while coin #2 is pending | open, in `native_res_on` |
| Other natives | do not write a star's or a coin's cells | footprint, open |

**Next step:** `coin2_par` is deleted; prove the site `bhvRedCoin`@7, and drop the phantom from TRUST in that commit.
The parent fact is a new clause and should wait for the loop's proof.

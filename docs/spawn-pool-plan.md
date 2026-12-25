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
| Coin #2's parent | Yes: the parent is the hidden star, never freed before 8 coins | **Delete it.** `coin2_par` is only carried; no proof uses it. `bhv_red_coin_loop` reads the parent only once the coin is touched. A weakening: rows ask less |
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
carry: it needs a clock across the buddy, camera, lid and Mario's dialog. Count from the frame U in which the buddy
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
- Cannon already unlocked at entry: the lids go in frame 1. They load only if Mario is within 1000; he enters over 4000
  away. No stop is set in frame 1.

**S1 can be weakened, and then `sc_free` does not need T1.** `surf_obj_ok` only asks that a named slot has zero
`oAngleVel`. Call a script a spinner if its own code or its spawner writes `oAngleVel`: `SpinFree.SPIN` (Mario, falling
snow and leaf, two 1-ups, box triangle). Replace `cls_surf_at` by: **a slot named by a surface is free, or does not run
a spinner.**
- Script commands never write `oAngleVel`, and `SPAWN_CHILD` never spawns a spinner (`vm_no_spin`, `vm_children_value`).
  So `sc_free` keeps only its `usedObj` part (U1) and coin #2's parent.
- Bulk natives other than the snow / leaf one leave it alone (`SpinFree.bulk_angv`, about real runs).
- Three native sites spawn spinners (`spin_sites_value`): the box, the pole 1-up spawner, the leaf spawner. They still
  need S1, but none runs while time is stopped (lists 9, 6, 8: no "unimportant" flag; that flag fact is not carried
  yet). With time running, the clear has just emptied the partition and S1 holds until the unload.

**FOUND: the box breaks the platform fact even when time never stops.** `gMarioPlatform` is not a surface. If Mario
stood on the lid when it was freed, the pointer names the free slot. In the next frame the box runs before
`apply_mario_platform_displacement`; in action 4 it spawns 20 spinning triangles, one can take the slot, and Mario is
rotated about it. So the box site of `native_res_on` (`bhvExclamationBox`@8) is FALSE over today's invariant (BY READING), T1 or
not. In the game Mario is in the dialog, about 400 units from the lid. Distance to the box does not help: one is
about 265 units (level) from that lid, and it reaches action 4 about 8 frames after the hit.

**Clause that would exclude it (H):** while an unlocked lid is past its init, Mario is in the buddy's dialog, near him,
the buddy is waiting, and the camera clock is at most the lid's clock plus a constant. H gives T1 too.

## 4. Who asks more, and the STOP rule

- **Weakened S1, U1, and the flag fact of the three sites:** two open rows, `native_res_on` and `post_keep`; also the proved
  `GsfrKeep.gsfr_pc` and `PreKeep`. Within the limit.
- **H:** the buddy, lid and Mario sites of `native_res_on`, `post_keep`, `Hcam_phi`, and Mario's open action rows
  (`st_rest_rows`, `sta_cancel_row`, `mov_rest_rows`). More than three, so STOP: a decision is needed.
- `Hcam_ow_res` is a footprint and is not affected.

## 5. The 36 native sites

They need the same spawn step at a C call instead of at opcode 28:
- "The pool is not full" disappears as a requirement (section 2).
- `pool_fresh` at the entry gives freshness for every spawn in the function.
- What remains per site is its own work: child class, footprint, held pointers, values (23 done).

After section 2 alone they are still blocked, on freshness. The weakened S1 and U1 unblock all but the three spinner
sites; the box also needs H.

## 6. Order

1. Section 2 (THREADED; `coin2_par` not deleted yet). No row asks more. `sc_free` shrinks from "nonempty and
   fresh" to "if nonempty, then fresh". Worth landing alone.
2. The footprint lemma for U1 and S1, then U1. Needs `ObjWorld.v`, so after the branch changing it.
3. The weakened `cls_surf_at` (section 3), then `sc_free` without its surface part.
4. S1 inside the object stage, for the three spinner sites only.
5. Decide on H. Until then the box site cannot be proved; nothing else waits on it.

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

**Next step:** delete `coin2_par`, prove the site `bhvRedCoin`@7, and drop the phantom from TRUST in that commit.
The parent fact is a new clause and should wait for the loop's proof.

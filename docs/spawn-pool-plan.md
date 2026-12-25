# Spawning: a free slot, and a fresh one (design)

Replaces `BhvStep.sc_free` ("the free list is nonempty and its head is fresh"), which is false over
the invariant. Read from `generated/`; status of each claim is marked PROVED / BY READING / OPEN.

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

Still to do, no open row involved:
- `UnloadRows.unl_row` and `UnloadOw.obj_w_unload` ask that the slot is inactive. The victim is
  active. That premise is used only to show it is not Mario, coin #2 or the hidden star, so replace
  it by those three facts (the victim lemmas give them; an inactive slot gives them too).
- `ObjMake`, `ObjOrigin`, `ObjChild.child_real`: turn the bare `fs = []` case into `alloc_full`'s.
- `SpawnRow`: `row_k` gets a second case with two ghost steps: unload, then `spawn_ghost` from the
  memory between. The value facts (`SpawnNv.NI`) are needed for each half, not only the whole call.
- The step fact `XF` must survive losing ring 12's head (a twin of `SpawnRow.xsp`). It says the
  running slot is in its ring, and a spawner is never in ring 12.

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
  boundary only "time stopped implies S1" can be carried, next to `ctr_ok`, which has the same shape.

**What stays OPEN (T1):** no lid is freed in a frame that ends by stopping time (`gTimeStopState & 2`
set). If it were, a spawn in the stopped frames could take the lid's slot. If Mario stood on the lid,
`gMarioPlatform` would then name an unrelated, possibly spinning object when time resumes: the stale
lid hazard in TRUST 0.7, with a longer window. We know of no real state where it happens. By reading,
the lid finishes opening while Mario is held in the buddy's dialog, far from the lid. Proving T1
needs a multi-frame fact tying the lid's action to that dialog.

No case was found where a spawn damages Mario's height or coin #2 by itself.

## 4. Who asks more, and the STOP rule

- **U1 and S1 appear in four open rows' conclusions:** `native_res_on`, `gsfr_w`, `pre_keep`,
  `post_keep`. That is over the limit of 3 as a count of rows, so nothing was threaded.
- For `gsfr_w`, `pre_keep` and `post_keep` both facts should follow from the footprint, and can be
  handed over as a premise the way `gsfr_of_w` does for `bhv_w`. That leaves one row with new content:
  `native_res_on`. Mario's update must show the pole or cannon he grabs is in a ring and active, and
  the box and lid must show their loaded surfaces name themselves.
- `Hcam_ow_res` is a footprint and is not affected.
- **T1 would be a new open premise**, which the rules for this task do not allow. Decision needed.

## 5. The 36 native sites

They need the same spawn step at a C call instead of at opcode 28:
- "The pool is not full" disappears as a requirement (section 2).
- `pool_fresh` at the entry gives freshness for every spawn in the function.
- What remains per site is its own work: child class, footprint, held pointers, values (23 done).

After section 2 alone they are still blocked, on freshness. S1 and U1 are what unblock them.

## 6. Order

1. Section 2, plus deleting `coin2_par`. No row asks more. `sc_free` shrinks from "nonempty and
   fresh" to "if nonempty, then fresh". Worth landing alone.
2. The footprint lemma for U1 and S1, then U1. Needs `ObjWorld.v`, so after the branch changing it.
3. S1 inside the object stage, and the boundary form.
4. T1: decide whether to prove it or to carry it as an open row. It would be true as far as we know
   and much narrower than `sc_free`.

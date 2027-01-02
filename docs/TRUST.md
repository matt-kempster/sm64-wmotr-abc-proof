# The trust ledger: what a reader must believe

This repo proves two statements about Super Mario 64, in Rocq (Coq), over the game's own C code as
translated by CompCert's `clightgen`:

- **GOAL 1:** if A is never pressed, Mario never enters a flying action.
- **GOAL 2:** if A is never pressed or held, Mario never gets above y = 2796 in Wing Mario over the
  Rainbow (WMotR). Red coin #2 can only be touched from y ≥ 2980. A second form of the theorem says
  the star is not collected ([0.3](#row-03-from-the-height-bound-to-the-star)).

A proof assistant checks the reasoning. It cannot check that the statement means what you think, or
that the assumptions are true of the real game. This file lists everything you have to accept for
that. The old, dated version is archived in [`history/trust-log.md`](history/trust-log.md).

**How to read a row.** Row numbers are stable: code comments cite them as "TRUST 0.7". Status words:

- **PROVED**: a theorem, resting only on section 1 and the rows it names.
- **TETHERED**: checked against the real game or ROM, not proved.
- **ASSUMED**: accepted, neither proved nor fully checked.
- **OPEN ROW**: a premise of the capstone theorem that we mean to prove and have not.

Other terms: a **capstone** is a final theorem. The **spine** is every file a capstone depends on. A
**phantom state** is a memory that meets a premise's conditions but that the game never reaches. A
premise that is false on phantom states is simply false, because it says "for every state".

---

## Summary: what is actually assumed today

Most important first.

1. **Part of a frame is described by hand, not run.** Drawing (the whole render walk, the advance of Mario's
   animation included) is assumed to leave a list of cells and the invariant alone, a paused frame is only
   the controller read, and a run ends at an unpause. This sits inside the definition of a step, so it is not in the list of premises
   ([0.5](#row-05-what-one-step-is)).
2. **No premise about game code is left** in GOAL 2 (`wmotr_noA_height_bound_linked12`), its star form (`wmotr_noA_star_linked12`)
   or the whole-frame GOAL 1 (`noA_never_flying_frame_linked12`): Mario's actions, the objects and the camera are theorems
   ([0.7](#row-07-the-open-rows)). Their premises are audio, OS / DMA and `sqrtf`, the link, the starting state and
   no A. Rows like these were false as first written many times (the commit messages say which), each time on a phantom state; the
   invariant carries the repairs. A premise that is assumed can still be false the same way.
3. **The starting state.** The theorems start from a memory satisfying a long invariant. One such
   memory is built by running the real level entry with eight labeled shortcuts. That the memory of
   a *real* entry satisfies it is assumed. The animation buffer and the level's surfaces share one
   memory pool in the real game; the invariant only asks that their byte ranges are apart, but that
   a real entry places them so is not shown. See [0.4](#row-04-the-starting-states).
4. **"Star not collected" does not follow from the height bound.** The star theorem takes it from
   the object invariant, which itself says coin #2 stays uncollected; the height is used only where the game detects a touch. See [0.3](#row-03-from-the-height-bound-to-the-star).
5. **Undefined behavior.** If real C code does something the C standard leaves undefined, the model
   has no run for it, and the theorem says nothing about that frame. See
   [3.2](#row-32-undefined-behavior-means-no-execution). Which glitches the question includes: [4.5](#row-45-which-runs-the-question-is-about).
6. **The proof's C is not exactly the ROM's C.** Every difference is listed in
   [2.2](#22-register-every-place-the-proofs-c-differs-from-the-roms-c).
7. **Accepted floors, meant to stay.** One audio-loader call ([4.1](#row-41-code-outside-the-link)),
   the N64 operating system, DMA and `sqrtf` ([3.5](#row-35-the-os-dma-and-fpu-floor)), Mario's
   animation bytes in the ROM ([0.8(f)](#row-08-the-level-data)), the memory pool as one block
   ([3.6](#row-36-the-main-pool-is-one-block)), and no interference from other threads
   ([3.3](#row-33-concurrency); false under the headset sound glitch, which is out of scope).
8. **The usual foundations**: Rocq, CompCert's definition of C, `clightgen`, and the decompilation
   being the ROM (sections [1](#1-foundations) and [2](#2-from-the-rom-to-the-c-we-verify)).

The narrow GOAL 1 theorem (`noA_no_spawn_never_flying_linked12`) covers only repeated calls of Mario's own update function,
`execute_mario_action`. It rests on item 7's audio, OS / DMA and `sqrtf` rows and on the starting state being well formed.

### Every premise of the capstones

GOAL 2 is section `HeightLinked12` of `proofs/WMotRRequiresA/HeightFrame.v`. Its star form and the whole-frame
GOAL 1 (`NoAImpliesNoFlyFrame.v`) take the same list. Narrow GOAL 1 (`NoAImpliesNoFlyTwelve.v`) takes only
those marked †.

| Premise in the code | What it is | Row |
|---|---|---|
| `H12` † | The program is the link of our 80 generated files. Such a link exists (`Linked12Sat`) | 4.1 |
| `Hbm_sym`, `Hbc_sym`, `Hoc0` † | Names for Mario's block and the controller block. Not assumptions about the game | – |
| `Hheap` | The chosen heap blocks are not blocks of globals († narrow GOAL 1 as `noA_never_flying_mario_linked12`) | 4.4 |
| `Hls` † | `load_sequence` (audio) keeps to audio memory, if the pointers there do | 4.1 |
| `Hdma_floor` † | OS, DMA and controller-hardware calls | 3.5 |
| `Hsqrtf` († as `Hsq`), `Hsqrtf_float` | `sqrtf` changes no memory and returns a non-pointer | 3.5 |
| `Hdma_anim` | A DMA read delivers Mario's animation bytes unchanged | 0.8(f) |
| `Hsqrtf_val` | `sqrtf` of an ordinary number is the rounded root; of +infinity or NaN, +infinity or some NaN | 3.5 |
| Conditions on the first state: `mem_ok_lp` †; `Phi`, `plat_still`, `obj_w`, `lid_rule` | The starting state is well formed | 0.4 |
| Condition on the run: `pif_a_real` is false every frame († `a_pressed_real`) | No A | 0.1 |
| Inside the step's definition: `seg_rest_spec`, `in_wmotr` | The rest of the render walk; the level has not changed | 0.5 |

---

## 0. The statement itself

### Row 0.1: what "no A" means

- **Believe:** "no A" means A is neither pressed **nor held**. Holding A counts as using it (the
  challenge's "half press").
- **Status:** a definition; read it and agree.
- **GOAL 2 and whole-frame GOAL 1** state it on the bytes the controller hardware delivered: each
  frame, the reply buffer `__osContPifRam` shows the A button on no working port
  (`PollFlank.pif_a_real`). Ports with error bits set are ignored, as the game ignores them. The
  proof runs the real polling code to get "not pressed and not held" (`PollFlank.poll_ok`).
- **Narrow GOAL 1** states only that the pressed bit is clear in memory (`a_pressed_real`).
- **Why "held" matters:** with A held but not pressed, a punch turns into a jump kick, and the wing
  cap flutters.
- **Limit:** demo playback, which injects A, is excluded: no demo runs in WMotR
  (`FfWorld.ctl_w`, proved at the start state). A theorem that started at power-on would have to
  handle title-screen demos.

### Row 0.2: what "flying" means

- **Believe:** flying is Mario's action being `ACT_FLYING` or `ACT_FLYING_TRIPLE_JUMP`. The proof
  also excludes `ACT_SHOT_FROM_CANNON`, which leads to flying.
- **Status:** a definition (`Flying.v`), with constants read from the generated code.

### Row 0.3: from the height bound to the star

- **Believe:** staying at y ≤ 2796 makes the WMotR star uncollectable. The star needs all eight red
  coins, and coin #2 sits at y = 3140 and is touchable only from y ≥ 2980.
- **Status:** two theorems with the same premises, and **no proved step from the first to the second**.
  - *Height form* (`wmotr_noA_height_bound_linked12`): y ≤ 2796 (`PHI_YMAX` = 2424 + 372). A wrong
    number would make an open row false, not the theorem unsound.
  - *Star form* (`wmotr_noA_star_linked12`, conclusion `StarLink.star_out`): at every frame boundary
    of a no-A run, coin #2 is live at (2735, 3140, -3085) and not collected, every hidden red-coin
    star is still waiting with a count below 8, and no listed object is a star.
- **The star form is conditional, and does not derive "uncollected" from the height bound.** It reads
  its conclusion straight off the object invariant `obj_w`. That the objects phase and the camera keep `obj_w`, so keep
  coin #2 uncollected, is PROVED. Still assumed:
  - the render walk, which keeps `obj_w` by definition of a step (`seg_rest_spec`, 0.5).
- **Height does part of the work.** `obj_w` says no object Mario is touching is coin #2 (`mc2_ok`).
  That is proved where the game detects touches, from Mario's height bound
  (`CollWalk.partner_nc2`, using `CoinLink.overlap_no_contact`: if his hitbox top is at least 1 unit
  below the coin's bottom, nothing is registered). It is an invariant of the rest of the frame,
  and his whole update keeps it (`MarioTurnW.mario_turn_nt`).
- **Coin #2 does not move, and the count is consistent.** Both are clauses of `obj_w` (`coin2_at`;
  `rcount_ok`: count plus pending red coins ≤ 8), proved at the start and kept by the objects phase.
- **Other stars.** That no other star is in the lists is part of `star_out`, so it rests on the same
  rows. By reading only: the 100-coin star needs a main course (1 to 15; WMotR is 23), and no
  exclamation box here holds a star.
- **Holding objects.** Mario can move another object only by dropping or throwing one he holds.
  - Proved: `heldObj` is only ever set to NULL or, in one function, to `usedObj`
    (`HeldObjCensus`), and no WMotR object is grabbable while the debug spawner is off
    (`BehaviorScripts.no_grabbable_in_wmotr`).
  - Argued, not proved: every way to call that function first needs a grab check. A copy or
    arithmetic construction of the pick-up action values has not been excluded.
- **Per visit only.** Leaving and re-entering the level reloads the coins and the counter, so the
  coin argument has to be made for each visit.
- **Would remove it:** real code in place of `seg_rest_spec`.

### Row 0.4: the starting states

- **Believe:** the memory the real game has on its first WMotR frame satisfies the start conditions:
  Mario's block is well formed and his action not a flying one (`mem_ok_lp`), the height invariant
  and world facts (`PhiW`), the platform fact (`plat_still`), the object lists (`obj_w`), and the lid rule (`HoldReal.lid_rule`, 0.7).
- **Status:** **satisfiable: PROVED. True of a real entry: ASSUMED** (gaps below).
- **Evidence:**
  - GOAL 2: `StartSat.goal2_start_sat` builds a memory that satisfies everything, by running the
    real entry code from the boot image, with the level script run command by command through the
    real handlers. One whole real frame then runs from it (`frame_runs`), so the step is not empty.
    It rests on the `sqrtf` value clause (3.5) and the shortcuts below.
  - The lid rule holds at that same memory (`StartSat.aud_wit_of` shows it is the one checked), and with
    the cannon already unlocked (`RuleStart.rule_start`).
  - There is one real way into WMotR (castle area 2's warp, by reading the level scripts;
    [`wmotr-entry-census.md`](wmotr-entry-census.md)), so Mario always enters at (-67, 2669, -16),
    falling with zero speed.
  - Fields carried over from the castle may hold any value the invariant allows, including any act
    number 0 to 6 (`StartCarry.goal2_start_carried`). Mario's stale wall and ceiling pointers are
    unconstrained. It includes the lid rule. `goal2_start_caps`: such a start
    exists for every save flags word, so with the wing-cap switch pressed or Mario's cap lost too; that the real load ends in those
    memories is by reading.
  - GOAL 1: `BootMWF.boot_init_ok` proves its start condition after the boot image plus one real
    `init_mario_from_save_file`.
- **The eight shortcuts** the start memory uses (listed in `StartTerrain.v`'s header). They make the
  *example* less real; they are not premises.
  - S1: Mario's action is `ACT_IDLE` when the castle warp fires.
  - S2: act number 1.
  - S3: segment loads, global model scripts and the area's geometry layout are not run. Only the
    root and camera nodes are built.
  - S4: the level-script dispatcher itself is not run, only each command's handler.
  - S5: freeing the level pool is three stores plus the real `main_pool_alloc` (see 3.6).
  - S6: `set_background_music` and the end of `init_level` are not run.
  - S7: the animation DMA table and buffer are set up by hand, in their own memory blocks.
  - S8: the main pool's initial state, `gCurrCourseNum` (tied to the real function by `CourseRun`)
    and the controller data pointer are set by hand.
- **Known gaps between that memory and a real entry:**
  - **Block layout.** Under 3.6 the animation buffer, its DMA table, the camera, the `SpawnInfo`
    records and the surface pools share one block. Every separation clause is by byte range.
    - *Proved* (`Unwired/OneBlock.one_block`): in one block, those clauses follow from the order
      buffer, table, camera, last 320 bytes of the level pool, node pool, surface pool. It assumes
      that order, and that the collision lists hold only slots of the two pools.
    - *Not shown:* that a real entry's memory has that order. That is by reading `setup_game_memory`,
      `level_script.c` and `memory.c`; no such memory is built or run.
    - The example still puts the buffer and the table in their own blocks (S7), so there the clauses
      about those two hold only because the blocks differ.
  - **Spawn records.** The invariant asks only that the respawn cells lie in the 320 bytes below the
    surface node pool (`ObjWorld.SI_SPAN`), and that the camera, buffer and table stay off them.
    That the cells lie there is checked only on the example, at 36 to 308 bytes below, with 4 bytes
    of padding. By reading the allocator, a real entry has 0 to 12 bytes of padding, so 32 to 316.
  - **Old data in free slots.** The level load does not wipe free slots. Three object clauses spoke of that data and so
    excluded some real entries (found 2026-12-30); they now speak only of listed objects and of the collision entries Mario's
    object counts (`ObjWorld.par_ok`, `rcount_ok`, `mc2_ok`). `StartCarry.goal2_start_carried`: the start we build
    still satisfies the start premise after old data is written into its free slots, if the pointers in that data stay out of the
    protected blocks and the main pool, and the save file number is 1 to 4 with a number as the course's star byte (`save_ok`).
    That the pointers a castle visit leaves behind meet this is by reading the C, not proved.
  - **A and the first frame.** The start asks that A was up at Mario's last castle frame too (`m->input` is not reset). The
    real first frame has no controller poll after the load. `HeightFrame.wmotr_noA_entry_height_bound_linked12` and
    `wmotr_noA_entry_star_linked12` start with that frame (`entry_frame_step`) and add no premise, and neither does GOAL 1's `noA_entry_never_flying_frame_linked12`; the older theorems
    start with a poll. The entry frame runs from the start we build, and so does the frame after it (`EntryRun.entry_run`, with drawing as the
    identity, which its specification allows).
  - **Leftover castle data.** Free object slots and reused pool memory hold castle bytes. The
    invariant asks that pointers reachable from Mario's data never lead to protected blocks
    (`MWF_real`'s closure clause). Nobody has shown that for the leftovers.
  - `m->input` must have its A and "object grabbable" bits clear on entry. That is a fact about the
    last castle frame, argued but not proved. The no-A condition must hold in the castle too.
  - `gGlobalTimer` is not covered by the "any carried value" theorem.
- **Limit of GOAL 1's from-boot theorem** (`noA_never_flying_from_boot`): it shows the start
  condition can be met. As a claim about long runs it is almost empty. The boot code that sets up
  the animation table has no execution in the model, so most runs stop at their first animated
  frame.
- **Would remove it:** an invariant for castle leftovers, and a real boot path.

### Row 0.5: what one step is

- **Believe:** a step of the theorem is what one real frame does.
- **Narrow GOAL 1** (`step_real`): one real call of `execute_mario_action`, and nothing between
  calls. No controller poll, objects, level code or camera. That is a large gap, and the whole-frame
  version exists to close it.
- **GOAL 2 and whole-frame GOAL 1** (`HeightFrame.frame_step`). In order:
  1. the real controller poll;
  2. the real `play_mode_normal` code before the object update;
  3. one real call of `area_update_objects`, with Mario's update inside it;
  4. the real `play_mode_normal` code after it, including the camera;
  5. the render walk: a **specification** (`seg_rest_spec`), then either nothing or the real call that
     advances Mario's animation (`seg_render_spec`), then the same specification again.
- **For a frame that draws Mario, all of 5 is specified and none of it proved** (found 2026-12-28, by reading).
  - `geo_process_object` points Mario's `throwMatrix` at its matrix stack before that animation call, and
    clears it only after his model is drawn. The specification lets `throwMatrix` only stay or become NULL,
    so a real frame has no cut at the call.
  - Such a frame is still a step: one `seg_rest_spec` covers the whole walk, at whose end the pointer is NULL
    again. So it also assumes that the animation advance keeps the invariant.
  - `RenderKeep.render_keeps_phiw` proves that for the call by itself, but no real drawn frame uses it.
- **ASSUMED inside the step:** the render walk keeps his y, his action, the platform
  fact, and the whole invariant. This is `geo_process_root` and display-list code, mostly not linked.
  Being part of the definition of a step, it is not a visible premise. It would go away by linking and
  walking that code.
- **Also ASSUMED of the drawing code** (2026-12-27, `HoldRest.rest_cells`): it leaves these cells as they are.
  - Globals: `gTimeStopState`, `gMarioPlatform`, `gMarioState`, `gMarioObject`, `gObjectListArray`, the save
    buffer with the file and course numbers, `gCamera`, the cutscene timer, shot, object and recent
    cutscene, the surface pool pointers and both partitions, `bhvBowserCourseRedCoinStar`'s script,
    `sCurrPlayMode` and `sWarpDest`.
  - Of `gCameraMovementFlags`, bit 11 (`CAM_MOVE_INIT_CAMERA`) alone: the pause menu writes bit 1.
  - Mario's action state, x and z; `gCamera->cutscene`; every surface and surface node.
  - In every object slot, the fields the lid rule reads (`HoldRest.slot_cells`: links, flags, position,
    scale, transform, action, timer, hitbox and so on). Not listed, because drawing writes them: the animation
    frame, `cameraToObject`, `oAnimState`. `throwMatrix` stays or becomes NULL.
  - `gGfxPoolEnd` still points into `gGfxPools`.
  This was read from the C source, not proved.
- **Paused frames** (`paused_frame_step`): the real poll, the real `play_mode_paused`, then drawing by the same specification as in 5. The run goes
  on after an unpause. The invariant carries "a paused game has no level warp pending" (`PauseCall.pause_w`), and the forms of the theorems that start
  in the middle of a visit ask it of the first state; the entry forms do not need it, since the load sets the mode to normal.
- **A run is one WMotR visit.** A frame that ends in another level is not a step (`in_wmotr`). This
  is needed: falling out puts Mario at y = 4500 on the castle grounds.
- **Runs end at:** a level change, "exit course" in the pause menu, and a frame in the debug mode that advances one frame at a time. The first two
  end the visit; nothing in the game selects the third (read, not proved).

- **GAP, to be closed:** the well-defined frame is one pass of the real main loop, the `while` body of
  `thread5_game_loop`: controller poll, `level_script_execute`, `display_and_vsync`. The step should
  become that call. Missing: the drawing code, and the level script and loop around it. What would stay is one assumption, that other threads and the hardware leave this
  memory alone ([3.3](#row-33-concurrency), [3.5](#row-35-the-os-dma-and-fpu-floor)).

### Row 0.6: the height invariant

- **Believe:** nothing extra. The invariant is a proof device; if it were wrong, an open row would
  be false.
- **What it is** (`HeightInvariant.height_invariant`, design in [`goal2-phi.md`](goal2-phi.md)):
  Mario's action is one of 73 allowed ones, and his height plus the height he can still gain stays
  within 2424 + 372. 2424 is the top of the highest reachable wing-cap box. The run also carries
  facts about the level, the animation data and memory layout (`PhiW`).
- **PROVED:**
  - every catalogued move keeps the budget (`HeightMoveCatalog.chain_keeps_budget`);
  - all 11 no-A airborne actions (`AirSplit.air_seg`) and all 12 no-A pole, ledge and cannon actions
    (`AutoSplit.aut_seg`, `PoleCasesT.aut_case_rows_T`), from the real handlers;
  - nine of the fifteen other calls in `execute_mario_action` (`NaSplit`), including the health, hitbox,
    squish, quicksand and special-floor code.
- **Limits:**
  - The 73-action list (`NoAActions.v`, [`goal2-rnoa-census.md`](goal2-rnoa-census.md)) comes from a
    tool. If it missed a transition, an open row would be false.
  - Hanging, swimming, wind, shells, and objects that grab or throw Mario are not in the move
    catalog. They are A-gated or absent from WMotR.
  - Actions after collecting a star are excluded, so the invariant relies on the red-coin star not
    being reachable (0.3).
- **Tether:** about 86,000 recorded no-A frames, no violation (5.4).

### Row 0.7: the open rows

None is left. These were the premises about game code; this section says what each proof rests on. Each said "for every state satisfying the invariant, this
piece of real code keeps the invariant". "False" below means **false as stated**, on phantom states.
In each case the repair is to carry one more true fact, not to assume one. The live status list is
the "Open surface" section of `.claude/skills/proof-discipline/SKILL.md`.

**Mario's actions: PROVED** (`NaSplit.naFA_proved`; the row `Hseg_na_open` is gone). Precisely: the calls
`execute_mario_action` makes keep the invariant, *given that the invariant holds* when they start.
**This does not make Mario's code premise-free.** The game runs `execute_mario_action` inside Mario's object
update. That whole update is PROVED to keep the invariant (`MarioTurnW.mario_turn_nt`), from a fact
about the particle bits the call returns, itself a theorem now (`DryRow.mario_dry_ok`; see "Objects" below).

| Piece | Status |
|---|---|
| `update_mario_inputs` | `UmiRow.umi_row`: the "squished", "stomped" and "in poison gas" bits end clear, the objects Mario touched are pool slots, and the floor is at most 140 above him. It rests on `sq_data` (WMotR's surfaces are intact), part of the invariant |
| Standing, object and cutscene actions | The dispatchers (`StatSplit`), both cancel checks (`StaCan`, `StCan`) and all 32 live handlers (`StRow.st_done`, and `act_first_person` in `FpRow`) |
| Moving actions | The dispatcher (`MovSplit.mov_row`), its cancels call (`MvCan`) and all 18 live handlers (`MvRow.mov_case_rows_all`). `act_freefall_land` rests on the invariant fixing the writable table `sFreefallLandAction` (`FfWorld.lvl_w_tabs`) |

The standing cancel check and `act_first_person` change the camera's mode. For that the invariant now says
that Mario's floor and every loaded surface lie in the surface pool, and that Mario's area is the current one
(`PoolData.pool_w`, in `FfWorld.ffw`). It is checked at the starting state and
after the first real frame (`PoolFrame.v`). The camera keeps it too.

**Objects: PROVED** (the row `Hmario_dry` is gone). One object's update (`cur_obj_update`) keeps the
invariant, for terrain objects and for all others. The object loops, the behavior-script
interpreter, and the clearing, collision, unloading and platform stages are PROVED. In detail:

- For every object in the lists it is a theorem that one whole update keeps the invariant: the box and the lid (`LidDone.turns_ter_ok`), the
  walking 1-Up, the 1-Up in the pole and the wing cap (`WalkDone`), the water splash (`SplashTurn`), the pink Bob-omb Buddy (`BuddyRow`),
  the pole 1-Up's spawner (`SpawnerTurn`), and every script made only of proved calls (`ObjStep`). So does Mario's (`MarioTurnW.mario_turn_nt`), from `mario_dry`:
- **`mario_dry`** (`MarioDryRow.mario_dry`, theorem `DryRow.mario_dry_ok`): when Mario's action code returns in his own update
  without an A press, the bits 32, 64, 256 and 4096 (bubbles, water splash, shallow water wave and splash) of its result are clear. The
  invariant does not hold for the objects three of them spawn, and pins the height of the fourth's. The proof walks the calls of
  `execute_mario_action` with his particle word and his terrain sound: WMotR's water level is -11000, so the submerged actions never run,
  and every no-A handler passes a computed check over its generated code (`DryActCk`).
- **`native_res_on`**: the call sites where a behavior script calls a C function that needs its own proof. None is left
  (`TurnTab.row_sites`, counted by `TurnRow.turn_counts`), so the rows `Hobj_cou_t` and `Hobj_cou_nt` are lemmas now, not premises. Of the 14 open sites (`NativeSweep.open_counts`), 12
  belong to Mario, the water splash, the buddy, the 1-Up's spawner, the lid, the two 1-Ups, the wing cap and the box, and 2 to the normal cap, a script that no listed object runs (`TurnTab.never_scripts`, by
  the lid rule), which needs no row. What the proofs rest on:
  - The red coin's and the hidden star's calls are proved (`NativeObj.obj_keep`): they keep the coin count. A red coin starting with
    no hidden star present is not a phantom any more: `ObjWorld.hsl_ok` keeps an active one in the list.
    Nor is a coin whose parent is a hidden star no longer in the lists: `ObjWorld.star_par` says at most one
    listed object runs the star's script, a red coin's parent that runs it
    is listed, and that parent is never Mario. Checked at the start,
    kept by the proved code, the red coin's init, which stores that parent, included.
    Nor is Mario the parent of a coin formation's spawner (`ObjWorld.fix_at`), which writes into its parent.
    `ObjWorld.fix_at` also says that an object running Mario's script has his behavior pointer, so a search by
    behavior never returns his slot.
  - The pole's init, the coin formation's loop and the 1-Up's loop are proved (`PoleSlot`, `FormNat`, `UpNat`). The pole's was
    false while its slot's hitbox words could hold any pointer mid-update; `ObjInv.PPk` excludes that.
  - The cannon base's call is proved: it keeps its action inside its table and stays on its listed positions,
    the small x/z shake included. For an object running `bhvCannon` with the exclamation box's behavior
    pointer (6 actions, not 7) it was false; `ObjWorld.fix_at` excludes that.
- **Mario and a free slot that looks like a pole** (found 2026-12-27, by reading; repaired): the invariant now
  says that a collided object with a pole's or cannon's type is active, so it is listed (`ObjWorld.nc2`,
  `pca_ok`). Before, Mario's row was false on a state the game never reaches.
- **A script's spawn into a free slot** (was the row `sc_rest`, false as stated) is now PROVED: no surface
  and not `gMarioPlatform` names the slot (lid rule), and it is not the pole or cannon Mario uses. For that the
  invariant says two things more: that object is in the lists, and a listed pole or cannon is active
  (`ObjWorld.tie_ok`, `pca_ok`; checked at the start). The open native calls must keep both. A full pool is
  proved, not assumed: the real game then reuses an unimportant object's slot, or hangs if there is
  none (`FullPool.v`, `SpawnRow.took_ghost`).

**The lid rule** (`HoldReal.lid_rule`; no longer a premise). A cannon lid that
goes away could leave `gMarioPlatform` or a surface naming its freed slot. The rule excludes that:
Mario is not on a lid that despawns, every slot a surface names is in the surface list, and
`gMarioPlatform` is NULL or a listed object. The run carries it beside the object invariant, and an
object's update may assume it (`HoldAll.objects_all`). Every part of the frame is proved to
keep it, given 0.5's statement about drawing; Mario's own update is `EmaRow.mario_turn_real`. The boxes' and the lids' updates are proved
(`HoldTerX`).

The code of `cur_obj_update` before and after the script is proved, not assumed (`PreKeep.v`,
`PostKeep.v`). For that the object invariant now says that red coins, the hidden star, poles, the
cannon, its lid, the boxes and Mario's object have no flag set that makes an object move by itself
(`ObjWorld.ow_flg`; checked at the start state and after the first real frame). The script commands
keep this (`ObjFlags.v`); the `native_res_on` functions above must keep it too.

Since 2026-12-26 the invariant also says two things about object slots. `node24`: each of the 240
slots, free ones too, has graph node type 24. `coll_set`: a live exclamation box or cannon lid whose
script is past its load-collision command points at its own collision mesh; before that command it
says nothing. Both are checked at the start state and after the first real frame (`ow_chk`). The
functions under `native_res_on` must now keep these two as well.

**Surfaces loaded by the boxes and the cannon lid** is no longer a premise (`CtrRow.hobj_ter_ctr`).
One update of an exclamation box or the lid adds at most 12 or 2 surfaces: the real loader is walked
once per update. This uses `TABS`, `node24` and `coll_set` from the invariant, and no new assumption.

The old premise was also false as stated for slot numbers outside 0..239, which can wrap around to a real
slot; the proved form asks for a real slot (`0 <= k < NSLOT`), as the object loop has.

**No object makes Mario fly** is no longer a row of its own (`StepAct`): it follows from the step proof
and the theorems about the objects' updates, whose invariant already limits Mario's action. A separate check agrees: outside Mario's
own code, only `set_mario_npc_dialog` changes his action, to "reading a dialog"
(`ActWriterCensus.census_value`); it does not cover a write through a pointer of another type.

**Camera: PROVED** (the rows `Hcam_phi` and `Hcam_ow_res` are gone). From the invariant and the lid rule's facts, which hold when the
objects phase ends, the real `update_camera` call keeps the height invariant and the world facts (`CamPhi.cam_phi`) and changes no cell
of `gMarioStates` (`CamKeep.cam_mario`). The cutscenes that would break them cannot start in WMotR (`CamCutCensus.cut_census_wmotr`).

**A scenario the lid rule excludes.** The platform fact says the object Mario stands on does not rotate.
That is true of the two kinds of solid object in WMotR (`AngleVelCensus`). But an opening cannon lid
deletes itself while its surface is still loaded. If Mario stood on it, his platform pointer would be
left on a freed slot that a spinning box fragment could take. The lid rule says he does not stand on such
a lid, and the object rows may now assume its surface part (`ObjStep.NX`). It used to be argued by hand,
and the box's part of `native_res_on` was false without it (`docs/spawn-pool-plan.md`, section 3).

### Row 0.8: the level data

- **Believe:** the floors, poles and cannon positions the proof uses are WMotR's.
- **Status:** the lists are defined from generated data (`WMotRLevel.v`). The facts the height
  argument needs are PROVED: no floor between 2424 and 3046 (`wmotr_gap_proved`), every pole low or
  out of reach (`wmotr_poles_proved`), both cannons at or below 2424 (`wmotr_cannons_proved`).

Remaining trust, by letter:

- **(a) Decoders.** Our Coq reading of the collision data is PROVED to match what the real loader
  builds (`TerrainRun`, 1352 surfaces). Our reading of macro objects and level-script object commands
  is ASSUMED (cross-checked by counts, and the start state places them with the real code).
- **(b) Moving floors.** ASSUMED: only exclamation boxes and cannon lids have collision, and they stay
  level and at their spawn height, except that an opening lid sinks by up to 15. The "only these two"
  part is also checked over the generated scripts (`CollisionCensus`).
- **(c) Object geometry.** ASSUMED, read from C: a pole's top is its base plus 10 times its
  parameter. A cannon seats Mario at its lid's height plus 10. The base can rise 345 while he is
  inside (all 140 positions are listed).
- **(d) Floor heights.** PROVED for the static level: `find_floor` returns heights within ±1 of the
  triangle's own range (`TerrainBound.tri_chk_sound`). For the tops of moving objects it relies on
  (b).
- **(e)** retired: not used.
- **(f) Animation data.** The handstand animation raises Mario by up to 174 units, PROVED from the
  decomp's data (`PoleAnim.handstand_y_bound`). ASSUMED (approved, `Hdma_anim`,
  `DmaContent.pi_dma_anim_read_spec`): the ROM holds those bytes in that layout, and a DMA read
  (ROM to RAM, the only direction `dma_read` asks for) copies them unchanged. Tethered by real frames that load animations (5.1).

### Row 0.9: who writes Mario's height

- **Believe:** the list of places that write `pos[1]` is complete.
- **Status:** 52 sites in the twelve Mario files, machine-checked (`YWriterCensus.v`). It guides the
  proof; no capstone takes it as a premise. The object, camera and level rows (0.5, 0.7) must
  exclude other writers on their own.
- **Taken on trust by the census:** the vector helpers write only their first argument,
  `f32_find_wall_collision` writes back the same y, and nobody reaches `pos` by raw pointer
  arithmetic.
- **Tether:** the write watch found no uncatalogued writer (5.4).

### Row 0.10: which objects can exist in WMotR

- **Believe:** the computed list of behaviors that can occur in WMotR is complete, and with it which
  interaction types occur (none grabbable).
- **Status:** computed and pinned from the generated scripts and C code
  (`BehaviorScripts.reached_bhvs_value`). It is a **computation, not a theorem about execution**.
  Whether real updates stay within the list is what the object rows (0.7) must prove.
- **Taken on trust by the census:**
  - (a) Behavior pointers move only through arguments, variables, stores and returns.
  - (b) The 42 functions and globals at its edge (`frontier_value`) spawn no objects and set no
    interaction types.
  - (c) Level-loading code spawns nothing beyond the placed objects.
  - (d) Script jumps are followed as references.
- **The debug object spawner** would create grabbable objects. It is off while the debug page is 0,
  which the invariant carries (`ObjWorld`) and the proof of that call uses (`NativeDone`).
- **Two unlinked functions:** the unlock-door star's natives, on the list only because the
  computation over-approximates.
- **"An object only changes itself" is false.** Object code can also write to Mario (pushing him, 1-up
  lives, dialog). `ObjStoreCensus.v` lists where.

---

## 1. Foundations

Every formal proof has these. They cannot be removed.

| # | Believe |
|---|---|
| 1.1 | The Rocq 8.19.2 kernel is sound, including its `vm_compute` evaluator, which this proof uses heavily |
| 1.2 | The standard axioms: classical logic, functional extensionality, proof irrelevance, classical real numbers. CompCert also leaves the behavior of external functions abstract (4.2). `discipline_check.sh` fails if any other axiom appears |
| 1.3 | CompCert 3.15's definition of C (its Clight language, memory model, arithmetic and floats) is the meaning of C. We never use CompCert's compiler or its correctness theorem |

---

## 2. From the ROM to the C we verify

| # | Believe | Status |
|---|---|---|
| 2.1 | The decompiled C is the game | **TETHERED**: `vendor/sm64` at commit 9921382, built with the original compiler, reproduces the US ROM byte for byte (sha1 `9bef1128…6ce`, checked 2026-09-26). This covers the ROM's own build settings, not ours |
| 2.2 | Our preprocessing of that C (`NON_MATCHING`, `AVOID_UB`, `pipeline/proof_n64.h`, `pipeline/patches/`) behaves the same | Every difference is in the register below, found mechanically by `tools/ub_sites.py` ([`ub-sites.txt`](ub-sites.txt)) |
| 2.3 | `clightgen` translates that C faithfully. It is an unverified parser and elaborator | **ASSUMED**, tethered: 600 of 600 recorded real frames match (5.1) |
| 2.4 | Our edits to the generated files preserve meaning (below) | **ASSUMED**; each is a rename or a size taken from the real definition |
| 2.5 | Our target setting (32-bit big-endian PowerPC) lays out structs as the N64 build does | **ASSUMED**, partly tethered: the offsets the proofs cite match the decomp's layout comments, and recorded frames match. Not checked mechanically for every struct |
| 2.6 | `object_helpers.c` is translated with `long double` as `double` | Equivalent: the original compiler also uses 64 bits. One literal in a debug function |

**2.4, the edits to generated files** (tables in `pipeline/clightgen.sh`):

- String literals, anonymous structs and the static tables of `sinf.c` and `cosf.c` are renamed so
  files can be linked.
- A global that a file only declares, such as `extern T x[]`, gets the size its real definition has.
  Without that, the model gives it no storage and code that touches it has no execution. The groups:
  - arrays from a fixed table: `gMarioStates`, `gSineTable`, `gDebugInfo`, `gDebugInfoOverwrite`,
    `gDecompressionHeap`, `gGfxSPTaskStack`, `gGfxSPTaskYieldBuffer`, `gLevelToCourseNumTable`,
    `gPlayerSpawnInfos`, `gObjectPool`, `gAreaData`;
  - every behavior script (`bhv*`), which also become writable. That allows more runs, never fewer;
  - level collision, macro-object and object-animation tables;
  - `gMarioAnims`, read-only as in the ROM;
  - the tables and display lists of `bin/segment2.c`, some declared with another element type
    (`void *` for `const Texture *`), which also become writable; `NAN`, declared with its union
    members in the other order; `tiny_bubble_dl_0B006AB0`, declared `void *`, gets the array type
    `envfx_bubbles.c` gives it (its file is not linked);
  - `power_meter_health_segments_lut` and the power meter's display lists: the decomp's
    `actors/power_meter/model.inc.c`, in `pipeline/tu/draw_tables.c`;
  - `cloud_floor_skybox_ptrlist`, WMotR's sky: written by the decomp's tool `skyconv` from a made-up
    picture of 64 different tiles. The tool's table depends only on which tiles
    are equal, and the real picture has no two equal: its ROM size (`assets.json`) is 64 tiles and the table. The other nine skies have no storage;
    WMotR's layout names only this one (`areas/1/geo.inc.c:9`).
- Zero-initialized globals whose defining file is not linked get their real size filled with zeros:
  the renderer's current-node pointers, `gAreaUpdateCounter`, the main loop's message
  queues and debug flags, `gDialogResponse`, `gPaintingMarioYEntry`, `gObjParentGraphNode`,
  `gGlobalSoundSource`, `gResetTimer`, `gSoundMode`, `gSequencePlayers`, `gSequenceChannelNone`,
  `gShowProfiler`, `gNmiResetBarsTimer`.
- `tools/size0_globals.py`, run by the audit, fails if code reached by a frame or level entry still
  touches a global with no storage.

### 2.2 register: every place the proof's C differs from the ROM's C

The rewrites are in `pipeline/proof_n64.h`, `pipeline/tu/` and `pipeline/patches/`. The patches are applied to a
copy (`pipeline/patched_tree.sh`), never to `vendor/sm64`.

Classes:

- **same**: same machine behavior, for the reason given.
- **address model**: on the N64 an object has several addresses (virtual, physical, segmented). In
  the model it has one, so conversions between them do nothing.
- **picked value**: the ROM reads garbage and the proof's C picked a value. Acceptable only where
  that code cannot matter.

| Site | ROM's C → proof's C | Class and reason |
|---|---|---|
| `gCosineTable` (`math_util.h:24`, `trig_tables.inc.c:259`) | separate table → `gSineTable + 0x400` | same: that is its address in the ROM map |
| `VIRTUAL_TO_PHYSICAL`, `VIRTUAL_TO_PHYSICAL2`, `PHYSICAL_TO_VIRTUAL` (`macros.h:62-76`; 12 uses in `mario.c`, `mario_misc.c`, `game_init.c`, `area.c`) | address masking → no change (the decomp's own `NO_SEGMENTED_MEMORY` versions) | address model. Tether: the relocated animation pointers read back correctly (`AnimRoundTrip.reloc_eval`, `anim_y_runs`), and these are the only words that differ in recorded frames |
| `segmented_to_virtual`, `virtual_to_segmented` (`memory.c:78,85`) | segment-table lookup → no change (same versions) | address model. ASSUMED: the segment table maps each address to the loaded copy of that same data |
| `set_segment_base_addr` (`memory.c:69`; `memory.c:292,344,362` still call the original, renamed; prototypes `memory.h:44,46`) | stores the masked address → stores the address | address model. The stored value only reaches display lists and uncalled functions (`SegTableCensus.v`) |
| `level_cmd_place_object` (`level_script.c:435-436`) | `1 << (gCurrActNum - 1)` → `1 << ((gCurrActNum - 1) & 31)` | same: the machine's shift uses the low 5 bits. Differs in C only at act 0 (`StartCarry.place_object_val7`, `act0_val7`) |
| `gFramebuffers` (`framebuffers.h:12`; `game_init.c:622-625`, `level_script.c:289`) | three arrays → one array with three rows | same, if the three are adjacent. **Not checked against the ROM map.** Only their addresses are used, and no walked code reads them |
| `act_air_hit_wall` (`mario_actions_airborne.c:1341`) | missing `return` → returns the last call's result | same: checked in the ROM's assembly |
| `GET_HIGH_U16_OF_32`, `GET_LOW_U16_OF_32` (`mario_actions_cutscene.c:459,462`) | pointer cast → shift and mask | same on a big-endian machine |
| Functions that return nothing but are declared to: camera events (`camera.h:346`), `mem_pool_free` (`memory.h:78`, `memory.c:492`), `save_file_copy` (`save_file.h:130`), `cur_obj_reverse_animation`, `cur_obj_extend_animation_if_at_end` (`object_helpers.h:143`, `.c:957,963`), `init_bully_collision_data` (`mario_step.h:25`, `.c:74`), `update_water_pitch` (`mario_actions_submerged.c:197`), `obj_perform_position_op` (`obj_behaviors_2.c:127`) | integer return type → `void` | same: the proof's C type-checks with `void`, so no caller reads the result |
| `geo_switch_anim_state`, `geo_switch_area` (`object_helpers.h:69`, `.c:136,170`) | two parameters → three, the last unused | same |
| `detect_object_hitbox_overlap`, `detect_object_hurtbox_overlap` (`object_collision.c:61,96`) | missing `return` → `return 0` | picked value, harmless: the lemmas allow any returned value (`CoinLink`), and the collision proof covers both branches of its test (`CollWalk.ccl_ok`) |
| Uninitialized locals: `bowling_ball.inc.c:84,118`, `manta_ray.inc.c:47`, `mips.inc.c:118`, `snowman.inc.c:58`, `camera_lakitu.inc.c:65`; unset field `wiggler.inc.c:154` | garbage → 0 (wiggler health → 4) | picked value, harmless: none of these functions can run in WMotR (`BehaviorScripts.ub22_sites_not_live`) |
| `chuckya_act_0` (`chuckya.inc.c:108`) | uninitialized local → 0 | picked value. No chuckya behavior is on the WMotR list, but the check in the row above does not name this function |
| `__osThreadTail` (`libultra_internal.h:11`, used by `osCreateMesgQueue.c:4,5`) | five variables → one struct | same: the assembly gives them the same address |
| `mtxf_to_mtx` (`math_util.c:577`) | hand-written fixed-point loop → library call `guMtxF2L` | **not checked.** Rendering only. Both are linked; no capstone walks them yet |
| 44 signatures of geo callbacks (`pipeline/patches/geo-callback-void.patch`) | matrix parameter `Mat4 *` or `Mat4` → `void *`, as `GraphNodeFunc` has it | same: the US ROM built with the patch by the original compiler is byte-identical. Without it the call has no execution in CompCert |
| `create_gfx_task_structure` (`game_init.c:254`, `pipeline/patches/boot-size-avoid-ub.patch`) | `rspF3DBootEnd - rspF3DBootStart` → `0xD0` | same: the difference in the ROM's link map. The value only goes to the graphics chip |
| `main_pool_free` (`memory.c:180, 187`, `pipeline/patches/pool-free-avoid-ub.patch`) | `(uintptr_t) a - (uintptr_t) b` → `(u8 *) a - (u8 *) b`, twice, under `AVOID_UB` | same number: both pointers are in the main pool. Without it the subtraction has no execution in CompCert, so no drawn frame ends. The N64 ROM is untouched because of the guard (checked 2027-01-01 with the original compiler: the plain edit gives a byte-identical `.text` at the US ROM's `-g`, not at `-O2`). Approved by Matt 2027-01-01. |
| The 180 textures in `bin/segment2.c` (`pipeline/segment2_inputs.sh`) | ROM texture bytes → zeros, same sizes | **picked value**: textures come from a ROM and are in no repository. Only the graphics chip reads them. The font, HUD and dialog tables and all texts are the decomp's |
| `exec_display_list` (`main.c:394`, `pipeline/tu/exec_display_list.c`) | alone, without the rest of `main.c` | same: the build compares the function with `main.c` |
| `shadow.c:191` | missing `return` → `return waterLevel` | **not checked** against the ROM's assembly. The decomp's comment says the compiled code returns it |
| `shadow.c` (Makefile: `-include platform_info.h`) | `gbi.h` is read before `IS_BIG_ENDIAN` is defined, so its `Gfx` union lacks 17 members → all members, as in the other files | same: `Gfx` keeps its size, and the 29 generated function bodies are identical with and without it (checked by comparing the two outputs, 2026-12-31) |
| Textures of the power meter and of WMotR's sky (`pipeline/tu/draw_tables.c`, `pipeline/segment2_inputs.sh`) | ROM texture bytes → zeros, same sizes | **picked value**, as for segment 2 |

---

## 3. C semantics versus what the N64 does

### Row 3.1: compiled code follows the C

- **Believe:** the original compiler's machine code does what CompCert's C semantics says, for the
  code in scope: evaluation order, integer promotion, float rounding, float-to-int conversion.
- **Status:** ASSUMED, tethered: 600 recorded frames ran with no difference in memory, external calls
  or arguments (5.1).

### Row 3.2: undefined behavior means no execution

- **Believe:** no real frame hits C undefined behavior in linked code. If one did, the model would
  have no run for it, and a theorem about "every run" would silently skip it.
- **Status:** ASSUMED in general. No sampled frame is stuck (5.1), and every case found so far has
  been repaired (mostly by 2.2 and 2.4).
- **Rule in this repo:** a stuck run never counts as a proof that something cannot happen. Such places
  are listed here and in `tools/ub_sites.py` until a carried fact rules them out.
- **Open points:**
  - **Object action tables** (`cur_obj_call_action_function`) are indexed without a bounds check.
    Every write of the index is in range (`ActIdxCensus`) and the invariant says so
    (`ObjWorld.act_ok`), but carrying that is part of the object rows.
  - **Object float-to-int casts.** The wing cap turns its speed into an angle, and `object_step` turns heights into
    integers. The proofs show these numbers finite but not small, so a run where one passes 2^31 is skipped, not excluded.
    In the game the cap's speed is a few units and it disappears within seconds.
  - **`mario.c:427`** reads `m->floor` without a NULL check while Mario is crawling. It could be
    reached if he is hit while out of bounds. On the console this is probably a crash.
  - **Interaction bits.** If a type bit is set and no touched object has that type,
    `mario_get_collided_object` returns NULL and the game reads through it (`MpiSplit.iter`).
    Collision detection sets a bit only together with its object, but no carried fact says so.
  - **Water-death cutscene** (159) has no case in `play_cutscene`, so `cutsceneDuration` is read
    uninitialized. It needs `ACT_WATER_DEATH`, and WMotR has no water. The same holds of any cutscene
    number without a case (`CamShot`).
  - **`open_door_cutscene`** (`camera.c`) returns an uninitialized `result` unless Mario is pulling or
    pushing a door. WMotR has no door.
  - **Particle scripts write through `parentObj`** with no NULL check (`clear_particle_flags`,
    `bhv_flame_mario_loop`). The parent is Mario's object by reading (`ObjStoreCensus`); the invariant
    also allows NULL. On the console a write near address 0 is a crash.
  - **The post-loop wind checks** read `m->floor` without a NULL check. They come after the
    out-of-bounds return (`FrameSplit.guard_mem`).
  - **Surface-node counter.** The number of surface-list nodes moving objects add is checked at the
    start state only. No proved bound keeps it inside its pool.
  - **Object pool full** with no unimportant object: the game loops forever, so the model has no
    result (`FullPool.spin_none`).
  - **Boot code** (`setup_game_memory`) has no execution, for several reasons listed in
    `tools/size0_globals.py`. This is why no theorem starts at power-on.
- **Function pointers.** The proofs follow an indirect call only to functions of exactly the right
  type. `FnPtrCensus` checks that no function pointer in the link has a mismatched type.
- **Camera tables** are always indexed in range in WMotR (`CamIdxCensus`, `CamCutCensus`), given one
  number copied by hand: the area camera's mode is 16, from `levels/wmotr/areas/1/geo.inc.c:16`,
  which is not linked.

### Row 3.3: concurrency

- **Believe:** while the game thread runs a frame, no other thread or hardware changes the memory we
  reason about, except as 3.5 says.
- **Status:** ASSUMED. Recordings show what does change during one `execute_mario_action`: Mario's
  animation buffer (by DMA, modeled in 3.5), thread save areas and the depth buffer. The audio thread
  also changes `gAudioRandom`, which the proofs read as an unknown value.
- **Known false in one case: the headset sound glitch (ACE).** In headset mode, a sound whose position relative to the
  camera has `|z| >= 22000` and `x` below about -79200 gets a pan below -0.1: `get_sound_pan` (`audio/external.c:1164`)
  clamps its copies `absX`, `absZ`, but its last case divides the unclamped `x`. `note_set_vel_pan_reverb`
  (`audio/synthesis.c:1421`) then reads `gHeadsetPanQuantization` at a negative index, and
  `note_apply_headset_pan_effects` uses what it finds as buffer sizes in the commands it sends to the RSP, which can write to
  RAM. Read from the C, not tested; that it gives arbitrary code execution is a report by players. Such runs are out of scope ([4.5](#row-45-which-runs-the-question-is-about)).
  Not proved: that no sound in WMotR gets that far from the camera without A. It would follow from bounds on the camera and on everything that makes a sound.
- **Would remove it:** an argument that other threads only write buffers the game thread copies at
  fixed points.

### Row 3.4: lag frames

- **Believe:** lag and frame pacing do not matter; the theorem counts game-logic frames.
- **Status:** ASSUMED.

### Row 3.5: the OS, DMA and FPU floor

- **Believe:** eight external functions behave as stated. Below them there is only assembly, hardware
  registers and the OS scheduler.
- **Status:** ASSUMED, accepted as the floor. Most clauses only *limit* what a call may change.

| Call | What is assumed |
|---|---|
| `osInvalDCache(p, n)` | Changes at most the n bytes at p, leaving plain data |
| `osPiStartDma` | Changes at most the destination bytes, its message block and its queue. The bytes become plain data. The transfer is treated as finished when the call returns; the game reads nothing until it has waited |
| `osRecvMesg`, `osSendMesg` | For each queue the proof uses: only the queue, the message cell and that queue's listed buffers change. Nothing is claimed about other queues |
| `osSetTimer` | For the save-memory timer: only that timer's 32 bytes change. **Coarser than necessary**: the C exists but walks OS lists we do not model |
| `__osSiRawStartDma` | Changes at most the 64-byte controller or save-memory image, to any data |
| `bcopy` | Copies n bytes and changes nothing else |
| `sqrtf` | Changes no memory (`FpuFloor.sqrtf_spec`) and does not return a pointer (`ExtInert.sqrtf_float`) |
| `sqrtf`, value | On zero or a positive normal number it *can* return the correctly rounded root (`FpuValue.sqrtf_value`; it is one machine instruction). Used by the example runs (0.4, 5.2), and by the capstones for the lid rule (`Hsqrtf_val`) |
| `sqrtf` of +infinity or NaN | +infinity, or some NaN (`SqrtIeee.sqrtf_ieee`, approved 2026-12-27). This is the capstones' `Hsqrtf_val`; it implies the value clause above. On a NaN the console traps instead of returning |

`osPiStartDma` on Mario's animation data also copies the ROM's bytes exactly: 0.8(f). The first six
rows are `OsDmaFloor.os_dma_floor`. In every clause no block is allocated or freed.

### Row 3.6: the main pool is one block

- **Believe:** the RAM region the game uses as its main memory pool is one ordinary writable block.
- **Status:** ASSUMED (approved). In the real game it is one contiguous range of RAM.
- **Used by:** the starting-state example (0.4), not by a capstone premise. The invariant separates
  pool objects by byte range, so sharing this block does not contradict it (0.4, block layout).
- **No execution in the model:** `main_pool_init`, because it does integer arithmetic on
  pointers. The example builds its result directly (shortcut S8), and still that of `main_pool_free`
  (S5), which runs since `pool-free-avoid-ub.patch`. A small
  rewrite of `memory.c:120,122` would let `main_pool_init` run, at the cost of trusting that the
  region is 16-byte aligned. It has not been made.

---

## 4. Scope: code and data outside the link

### Row 4.1: code outside the link

- **What is linked:** 80 files (`LinkedTwelve.tu_rest` plus `mario.c`). They include all of Mario's
  code, collision, objects and their behaviors, the camera, menus, save files, the game-thread side
  of audio, WMotR's level data and script, the drawing code, segment 2, and 22 OS
  library files. "Twelve" in lemma names is historical.
- **What is not:** the audio thread and music loader, geometry layouts, other levels, the actors' and
  skies' display lists and tables (except the power meter's and WMotR's sky), and `main.c` except
  `exec_display_list`. What drawing still names without storage: `tools/draw_census.py --externs`.
- **Believe:** `load_sequence` (`audio/load.c`), the one unlinked game function a premise names
  (`Hls`, which is `AudioInv.ls_frame_ai`), behaves as follows: if the pointers in audio memory
  point only into audio memory (into `gSequenceChannelNone` only at its start), the call changes
  only audio memory and keeps that so.
- **Status:** ASSUMED, from reading the US version of the audio code.
- **The condition** is part of GOAL 1's invariant (`MWFReal.MWF_real`, clause R15), so every theorem
  asks it of the start and carries it. R15 also asks that no block the call writes is one Mario's
  pointers may reach (`SafeSet.safe_set`); no premise says this separately. Both hold of the boot memory
  (`BootMWF.boot_mwf`) and are to hold of the GOAL 2 start (`StartSat`). There the audio state is
  all zero, since the audio driver never runs in the model, so this is no evidence about the real
  driver.
- **PROVED, formerly assumed:** that `load_sequence` keeps GOAL 1's facts about Mario
  (`AudioInv.ls_first_half`). As a premise it was false: it covered memories whose audio pointers
  aim at Mario.
- **Also open:** `sequence_player_disable`, another unlinked audio function, would need the same
  treatment if WMotR can reach it.
- **Also PROVED, formerly assumed:** every other external call GOAL 1 used, now walked from its real body
  (`AudioBodies`, `MenuBodies`, `SpawnBodies`, `CameraModeBody`, `SaveDoSaveBody`, `PrintBodies`,
  `GraphNodeBodies`, `ObjHelpersBodies`, `MathBodies`, `LptBody`, `WLExempt`).
- **Would remove it:** linking and walking `load.c`, `heap.c`, `seqplayer.c` and `playback.c`.

### Row 4.2: external functions are unconstrained by default

- **Believe:** nothing extra. CompCert leaves external functions abstract, so anything unlinked is
  limited only by the rows in this file. If a walked function reached an unlisted one, its proof
  would not go through.

### Row 4.3: the level data is the ROM's

- **Believe:** WMotR's collision, macro objects (including the red coins) and level script are what the
  ROM contains.
- **Status:** TETHERED through 2.1. The files are the decomp's, included unchanged in
  `pipeline/tu/wmotr_level_data.c`. The area's geometry layout is not linked; one number from it is
  copied by hand (3.2).

### Row 4.4: proof vocabulary in the statement

- **Believe:** that you can read the statement. Some conditions use internal terms:
  - `MWF_real`: memory around Mario is well formed (pointers valid, tables at their boot values), and
    audio memory points only into itself (4.1).
  - `SafeSet.safe_set`: the memory blocks that pointers in game data may lead to. A definition: every global except the
    protected ones (`SpawnInit.nonsafe_all`: Mario's own block, the controllers, some plain-data globals), and heap blocks.
- **Status:** the reader chooses only which heap blocks count (`heap`); the one condition is that they are not blocks of globals
  (`Hheap`). The start state meets it with the main pool, the animation buffer and its table (`goal2_start_sat`). The real content is
  that `MWF_real` holds of the real start (0.4): following pointers from game data never reaches a protected block. That is a
  condition on the start; the proof shows that every step keeps it.


### Row 4.5: which runs the question is about

Memory corruption can do anything, so "WMotR needs A" is asked of runs without it (Matt, 2027-01-01). A run from power-on is **clean** if on every frame:

1. every write by game code lands inside the variable or array it is meant for (for an object field: anywhere in the whole object pool);
2. every function pointer called is the address of a real game function;
3. the RSP and the other hardware write only to the buffers meant for them.

- **In:** stale pointers, object slot reuse, cloning, adoption (Spiny), displacement saved from an earlier level, parallel universes, and **bad reads**: a read outside its array gives some unknown value.
- **Out:** writes outside an array, and bad RSP writes, so the ACE of [3.3](#row-33-concurrency).
- **Where the model differs from this today:**
  - A bad read, or any other undefined behavior, ends the run in CompCert ([3.2](#row-32-undefined-behavior-means-no-execution)), so the theorem is silent about it although it is in scope.
    To close it: prove that no run in WMotR without A makes one.
  - A float-to-integer conversion out of 32-bit range also has no run. The N64 does something there, and it is in scope.
  - The theorems start at a memory inside WMotR, not at power-on ([0.4](#row-04-the-starting-states)): what earlier levels leave behind is covered only as far as the starting invariant allows it.
- **Status:** the definition is in words only. No theorem states it.

---

## 5. Tethers: evidence that the model is the game

These do not strengthen the theorems. They check that the assumptions describe the real game, and
they have repeatedly found false rows.

### Row 5.1: replaying recorded frames

- **What:** an emulator runs the real ROM, memory is recorded at each frame, and one call of
  `execute_mario_action` is replayed in the model and compared (`experiments/oracle/`).
- **Result:** 600 of 600 WMotR frames match, 0 stuck, 0 different (2026-10-22, two random input seeds,
  the 36-file link of that date).
- **Supports:** 2.2 to 2.5, 3.1, 3.2.
- **Limits:**
  - External calls (`sqrtf`, audio, DMA) are replayed from the recording, so their assumptions are
    not tested.
  - The object, level and camera phases, and files linked since, are not covered.
  - It trusts the emulator, the harness (including how it matches addresses under the 2.2 address
    model) and the extraction of the interpreter to OCaml.

### Row 5.2: the model is not empty

- **PROVED:** with A pressed, one real frame reaches flying
  (`PositiveControl.A_pressed_frame_reaches_flying`). Without A, one entry frame
  (`BootRun.boot_frames_run`), three pole frames (`PoleControl.noA_pole_frames_run`) and one whole
  GOAL 2 frame (`StartSat.frame_runs`) run.
- **Limits:** the flying and pole runs start from hand-built memories, with stand-ins for silent audio
  and `sqrtf`. They should be redone from recorded states.

### Row 5.3: model checking

- ESBMC runs on the decomp's C (`experiments/esbmc/`) to test ideas before proving them. Nothing in
  `proofs/` rests on it.

### Row 5.4: watching every write to Mario's height

- **What:** write watchpoints on every cell the height invariant reads, over whole real frames with
  random and scripted no-A input (`experiments/oracle/ywatch.py`).
- **Result:** about 86,000 WMotR frames (2026-09-28) and 2,000 more (2026-10-22): every height change
  came from a catalogued move, nothing outside `execute_mario_action` changed Mario's height, and the
  invariant held on every checked frame. The highest y was 2540. In 9,000 frames with 2,122 object
  contacts (2026-09-29), the collided objects were always as the invariant says.
- **Supports:** 0.6, 0.7, 0.9.
- **Limits:** starting positions were poked in, not reached by play. The highest poles, the hangable
  ceiling and contact with a cannon base were not exercised. Cannon entry was found by a separate
  probe. The invariant has gained clauses since that the watch does not check.

---

## 6. Tools we use but do not trust

The kernel re-checks their output, or they only affect display and housekeeping:

- `proofs/Interp/`, the interpreter used for example runs. It is proved correct against CompCert's
  semantics.
- `tools/goal2_ladder.py`, `goal2_budget.py`, `goal2_pole_anim.py` and similar, which suggest numbers
  the proofs then check. Exception: the 73-action list (0.6).
- `discipline_check.sh`, `check_unwired.py`, `tools/clight_pretty.py`: audits and display.

## 7. Refutation sweep

Retired as a list. In October 2026 every premise was attacked to see whether it was false. The false
ones found were repaired and are pinned as refuted in `proofs/MarioModel/Refutations.v`. Those still
false are in [0.7](#row-07-the-open-rows). The findings are in
[`history/trust-log.md`](history/trust-log.md).

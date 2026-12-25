# Plan: separate main-pool memory by byte range, not by block

Status: step B is done in the invariant (2026-12-25; `Unwired/OneBlock.v`), except the witness (3.7) and the camera / table pair (section 4, (a)). Before that: 3.6 and 3.5 done (2026-12-24): #1, #10, #11 and #12 are gone. The table half (#7, and
`btab <> P` in #9) is NOT in step A: its reader is the pole walks' `Wff_tab`, whose region list is by
block, so it needs 3.2 first. Two open points on 3.1 are in section 4. TRUST rows 0.4 and 3.6. De-risk file, compiled and unwired:
`proofs/WMotRRequiresA/Unwired/RangeKeep.v`. Line numbers are at master f366cd34.

"P" is the one main-pool block of TRUST 3.6.

## 1. What the game allocates (from `generated/`)

| Range | Size | Allocated by | When |
|---|---|---|---|
| animation buffer, `gMarioAnimsBuf+8` | 16384 | `setup_game_memory`: `main_pool_alloc(16384, 0)` | boot, first of the three below |
| DMA table, `gMarioAnimsBuf+0` | 1680 | `load_dma_table_address` -> `dynamic_dma_read` -> `main_pool_alloc` | boot, second |
| demo buffer | 2048 | `setup_game_memory` | boot, third |
| level pool: camera (108), graph nodes, `SpawnInfo`s | rest, then shrunk | `alloc_level_pool`, `create_camera`, `level_cmd_place_object` | level entry |
| `sSurfaceNodePool`, then `sSurfacePool` | 56000, 110400 | `alloc_surface_pools`, from `free_level_pool` | after the level pool |

- Every one is on the left side (side 0), each preceded by a 16-byte header, so offsets only grow.
- Mario's object and collided objects are in `gObjectPool`; `Area`, `Controller`, body state and
  the lists' heads are globals. Those are NOT pool memory: block inequality against them is true.
- The 209 table sizes: at most 12936 bytes, 12944 as `dma_read` rounds. All fit the buffer
  (`RangeKeep.tab_sizes_ok`, computed on the generated table).

## 2. Clauses that are false on a real entry

F = false when P is shared. "Keeps" = lemmas that only carry the clause.

| # | Clause | Where | Consumers, and what they need |
|---|---|---|---|
| 1 | `anim_apart`: buffer block <> wall / ceil / floor block | FrameSplit 569 | **Nobody**: only its own keeps (14 files). Floor half follows from #3 + `ff_Lb`, collided half from `ff_Co` + `ff_D3` (true: `gObjectPool`). Wall / ceil: `wall_ok` / `ceil_ok` are already `True` |
| 2 | `ff_W` = `Wff` over a region list that contains the buffer's block: no partition node (clause 3) and no surface (clause 4) in a region block | FfWorld 207ff, FloorExec 164 | `ld_m0` / `wf_to_m` in FloorExec, WallExec, CeilExec, PoleXc: the walk's DMA leaves nodes (8 bytes) and surfaces (48) alone. Keeps: `Wff_keep`, `Wff_keep2`, `Wff_mono`, `Wff_blk`, `Wff_tab` |
| 3 | `ff_Wf` = `wfl` / `wblk`: floor in no region block | FfWorld 131-143 | `*Row.v`: the start fact `Fworld floor 48`, which the engine already states by range |
| 4 | `surf_on` (start fact `Fuser kS`), `fk_surf`: a stored surface is in no region block | FloorExec 127, FfKeep 108 | rebuilds #3 after a walk. `fk_surf` already carries the range form beside it |
| 5 | `cam_w`: buffer block <> camera block | FfWorld 1374 | `lw_blk_cases`, `lvl_w_keep_rl`, HoleX, RenderKeep: the DMA leaves the camera's cells alone |
| 6 | `anim_base`: `btab <> bt` | AnimWorld 149 | `AnimKeep`, HbKeep, HoleX, RenderKeep (`~ rblk rl btab`), PoleRowT: the DMA leaves the table alone |
| 7 | `anim_base`: `tab_apart m btab` (no node or surface in the table's block) | AnimWorld 85, 153 | `Wff_tab` -> pole walks (region `RTAB`); `UnloadSi.tab_not_P` |
| 8 | Region `RBUF` = (whole block, base 0) in `FfRun.R0F`, `ff_rl`, `c_sma` / `c_smawa` (`sb = modulus`), `SmaFoot.Wd` | FfRun 73, SmaXc 172, SmaFoot 281 | every walk's `env_ok`. True as a region list only if P holds nothing else the walk reads |
| 9 | `UnloadSi`: `P_not_reg`, `Nbt : bt <> P`, `Ntab : btab <> P` (derived from #2, #7) | UnloadSi 193, 338, 342 | the respawn OR into a `SpawnInfo` cell misses the buffer and the table |
| 10 | **obj_w, absolute offsets**: `spool_ok`, `surf_obj_ok`, `cls_surf_at`, `resp_ok`, `msurf_ok` fix `sSurfaceNodePool = P+2672`, `sSurfacePool = P+58688`, `SpawnInfo`s at `P+2364..2636` | ObjWorld 454-590, 1613-1683, 1906 | `swalk_ext`, `UnloadSi`, `CamRows.cam_surf_keep`, `SpawnOw`: only that these ranges are apart, and the 8 / 48 strides |
| 11 | `cam_si` / `CAM_SI`: the same absolute `SpawnInfo` offsets | FfWorld 1361 | `UnloadSi`: the OR misses the camera |
| 12 | `ow_msurf` for wall and ceil: a pointer into P must be a slot of WMotR's surface pool | ObjWorld 1676 | only `UnloadSi.world_si`, and there only the floor matters. On a real entry they can be the castle's stale surfaces, at another offset of P (`init_mario` stores neither) |

**#10 is a second, independent gap.** The buffer alone is 16384 bytes and sits below the surface
pools in P, so `sSurfaceNodePool` cannot be at offset 2672. `obj_w` is false of a real entry even
if #1-#9 were fixed. The offsets are those of a boot run whose pool starts empty. The true ones also
depend on the segments and geo layouts the witness skips (S3), so new constants would not do.

**Missing separation (a phantom state, not a false clause).** Nothing keeps the camera's block apart
from the DMA table's block, and the camera writes its own struct every frame. So open row
`Hcam_phi` ranges over memories where one `update_camera` can break `tab_ok`. The layout clause
below closes this too.

Checked and fine under one block: `closed_by`; `ff_D1`-`ff_D4`, `ff_Dbt`, `ff_Spl`, `ff_Sar`,
`ff_War`, `ff_Wc`; `mobj_apart`; `dyn_list`; `cam_pools` (already by range); `rg_apart` and
`tab_apart` for globals; MWF_real R11, R13, R14. R7 / R12 (closure) gain nothing from sharing:
the table's one pointer, `&gMarioAnims`, is already forced into `SafeB` today. The castle-leftover
gap in R7 stays as TRUST 0.4 says. No clause says that a pool block is a global's block.

## 3. Design

1. **One layout clause.** The ranges are named by the cells that point at them, so no new witness:
   buffer (16384), table (1680), nodes (56000), surfaces (110400), camera (108), the `SpawnInfo`
   cells `resp_ok` names. `pool_w m := these ranges are pairwise "other block, or disjoint bytes"`.
   It replaces #5, #6, #7, #11 and `cam_pools`, and goes in `lvl_w`'s camera conjunct (all its cells
   are already read by `lvl_w` / `anim_w`). One accessor per pair; no positional destructs.
2. **Regions carry sizes.** `rblk vs b` becomes `rhit rs b z n` over (pointer, size) pairs. In
   walks the sizes come from `R0` through the meaning of `Fuser kW` / `kS`, so the checker's facts
   keep their shape. `wf_list` with an avoid-block set becomes a list off a set of ranges
   (`RangeKeep.wf_rng`, with its keep and read-back lemmas proved). "Different block" implies "not
   hit" (`roff_ne`), so the symbol and object arguments in the 24 files that use `rblk` stay.
3. **`RBUF` becomes (16384 bytes, base = the buffer's offset).** `PoleRunT.R0T` and `DmaXc.c_dma`
   already do this for the pole walks. The engine needs **no change**: `env_ok`, `Fworld` and
   `rng_disj` are range-based (`RangeKeep.ld_m0_rng` proves the range form of `ld_m0`).
4. **The DMA stays inside the buffer.** `SmaFoot`'s footprint is the whole block. It needs the size
   of the entry read. `DmaContent.dma_read_content` already gives the exact range, for a source in
   `gMarioAnims`. New: `load_patchable_table` for any index < 209, from a table clause for **all**
   209 entries (`tab_ok` pins 8 today), and a start fact that the table is world memory.
5. **obj_w by pointer, not by constant.** `NP_OFF` / `SP_OFF` become the offsets the two pool cells
   hold; `in_np` / `in_sp` take them as arguments; `SI_OFFS` becomes "a cell off the ranges above".
6. **Delete** `anim_apart` (implied by `ffw`) and `ow_msurf`'s wall and ceil arms.
7. **Witness.** Drop the hand-placed blocks of S7: run the real `main_pool_alloc(16384)` and the
   table's allocation in P first. About 20 KB more; the pool block (262144) has room (now 169088).
   Then the start theorem itself shows the clauses hold with shared blocks.

Rejected: an injection that splits P back into blocks (needs a backward simulation of every body);
excluding only the buffer in `rblk` (leaves #6, #7, #9, #10); new constants for the offsets.

## 4. Open rows

- Rows that give `PhiW` back: `Hseg_na_open`, `Hcam_phi`, `Hobj_cou_t`, `Hobj_cou_nt`. **Four**, one
  over the STOP limit, if "asks something new" means "the returned invariant has a stronger clause".
- The only strengthening is the table clause: 209 entries instead of 8. The block clauses all get
  weaker, and `anim_apart` goes away. No row must newly avoid a *block*; the table's other 1608
  bytes must now survive too, and `pool_w` supplies the separation that proves it.
- To get under the limit, land it in two steps. **Step A** (0 rows get a stronger clause about bytes a
  row could write): 3.5, 3.6 and `pool_w` for the pairs without the buffer. This fixes #1, #7,
  #10-#12 and the table half of #9. The buffer stays a whole-block region, so #2-#6 and #8 stay
  false. **Step B** (four rows, one clause): 3.2-3.4 and 3.7. Only B makes the start condition true
  under sharing, so B cannot be skipped. I found no way to bound the DMA without a memory fact about
  the table, and GOAL 1's `mem_ok` cannot carry it (the table's block is `SafeB`, so writable there).
- **Decided:** B's one clause on four rows is accepted.
- **Decision needed, two more clauses.** Both only read pointer cells the four rows already keep, but
  neither follows from the old invariant: (a) the camera is apart from the table's 1680 bytes (closes
  the phantom in section 2); (b) the camera is off the whole 320 bytes below the node pool. (b)
  replaces the exact distances `SI_DS` / `CAM_SI`, which are true of a real entry only up to 12 bytes
  of padding.

## 5. Cost

Build times are the largest seen in the logs, so upper estimates, in CPU minutes.

- Walk checks that must recompute because `R0F` / `pc0F` change: Ff, Kb (4), Sk, Rl (2), Gp, Bs,
  SbRet0, Ahw, Ledge, Cannon. The pole-T walks keep their region list but recompile. All files after
  `FfRun`: 48 files, about 265 min.
- `FloorExec` (`Wff`) reaches 153 files, about 395 min: this is the whole bill, once. `ObjWorld`
  alone: 73 files, 105 min. `StartTerrain`: 30 min per try, so check the new witness first.
- Land after mario-stomp: it edits `pc0F` and `FfWorld` too.
- Hand work, hardest first: `SmaFoot` / `SmaXc` range footprint for any index; `FloorExec` /
  `CeilExec` / `WallExec` / `PoleXc` soundness over ranges; the eight `*Row.v` rebuilds; ObjWorld's
  checker (`surf_b`, `resp_b`) and `UnloadSi`; the witness.
- Order: 3.6, 3.5, 3.1 (step A, one full build); then 3.4, 3.2-3.3 together, 3.7 (step B, one full build).

Not checked: that S7's table can be placed by running the real `load_dma_table_address`
(`main_pool_free` has no execution, TRUST 3.6); the table's allocation may stay a stand-in, in P.

# `WMotRRequiresA/Unwired/` — staging for GOAL 2

Pieces of the WMotR-requires-A argument (see `../README.md`) that are proved but not
yet wired into a GOAL 2 capstone. Their paths are in `_CoqProject`, so they are
compiled. Mirrors `../../NoAImpliesNoFly/Unwired/`.

- `GravitySlice.v`: the first executor slice (apply_gravity), from the symbolic walk.

The act_freefall walk's files (FloorList ... AirStart, 24 files) were promoted to the
spine on 2026-10-20, when `FfRow.ff_row` (then `ff_moves`) put the walk under the GOAL-2 capstone;
their descriptions moved to `../README.md`.

The object surface loader's contract (surface_load.c; meant for `Hobj_ter_ctr`, the cannon-lid
native and fact S1 of `docs/spawn-pool-plan.md`; not yet used by a capstone):

- `WpKit.v`: a forward calculator for Clight bodies (partial correctness) and store chains.
- `SurfLists.v`: the partition lists under the insertion of a fresh node.
- `SurfLeaves.v`: alloc_surface_node, alloc_surface, add_surface_to_cell (dynamic).
- `SurfAdd.v`: min_3, max_3, the cell indices, add_surface; `ncells_4`: at most 4 nodes a surface
  under a size and position bound, `ncells_256` without one.

The never-written tables (`TABS`, in `FfWorld.lvl_w` since 2026-12-25; for `act_freefall_land`, `Hobj_ter_ctr`
and the open native sites that read a writable table):

- `TabsSine.v`: the surface loader's sine fact from `TABS` (`TabDef.v` and `Tabs.v` are on the spine).
- `TabsStart.v`: `TABS` at the real start state and after the one real frame.
- `SqFrame.v`: `sq_data` and the camera's clauses after the one real frame.
- `PoolData.v`: the clause `pool_data` (listed surface nodes and surfaces are pool slots) and its keepers; approved as a
  third conjunct of `FfWorld.world_data`, for `act_first_person` and `sta_cancel_row`, not threaded yet.
- `PoolOff.v`: the pools' pointer cells are off the regions of `ffw` (for the threading).
- `PoolFrame.v`: `pool_data` from `obj_w`, at the real start and after the first frame, and what it gives against the Camera.

Freed cannon lids (`docs/spawn-pool-plan.md`, section 3):

- `SpinFree.v`: bulk natives leave their slot's angle velocities alone (`bulk_angv`); which scripts spin, who
  spawns them, and the constants of the lid's clock (censuses).
- `LidHold.v`, `LidCensus.v`, `LidPlat.v`, `LidStart.v`: clause H, "Mario is not on a cannon lid that despawns"
  (`docs/spawn-pool-plan.md` section 3): the clause and its clocks, its constants, no freed lid under Mario, the start.
- `LidFloor.v`: after a real `update_mario_platform`, gMarioPlatform is not a freed lid's slot (`mplat_lid`; its premise `fl_same` across the unload: `LidUnl`).
- `LidUnl.v`: the end-of-frame unload keeps every floor list, its surfaces and Mario's object position (`unl_fl_same`), so `mplat_lid` holds from H before the unload (`mplat_unl`).
- `LidPlace.v`: H's place clause for lids and boxes, and its check at the start (`places`, `placed_xf`, `places_b_ok`).
- `BuddyPlace.v`, `BuddyStart.v`: the buddy's place (`settled`, `fresh`) and its check at the start.
- `BuddyFloat.v`, `BuddyNear.v`: the lid search finds a live lid (`near_real`), given what `sqrtf` returns.
- `LidSurf.v`: a real load keeps `off_box` (both lids) and `aside` (boxes and both lids), given the object's place (`lid_off`, `box_ds`, `lid_ds`).
- `LidStep.v`, `LidReal.v`, `LidView.v`, `LidUpd.v`: one real `cur_obj_update` of a lid keeps the clause's view half (`upd_run`).

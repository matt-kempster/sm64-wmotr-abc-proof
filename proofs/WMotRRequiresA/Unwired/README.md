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
- `PoolData.v`: the clause `pool_w` (listed surface nodes and surfaces, and `m->floor`, are pool slots; `m->area` is
  `gCurrentArea`) and its keepers; `pool_data`, its first part, approved as a
  third conjunct of `FfWorld.world_data`, for `act_first_person` and `sta_cancel_row`, not threaded yet.
- `PoolOff.v`: the pools' pointer cells are off the regions of `ffw` (for the threading).
- `PoolFrame.v`: `pool_data` from `obj_w`, at the real start and after the first frame, and what it gives against the Camera.
- `CamFootRo.v`: `CamFootSound`'s walk with read-only pins (a copy of its induction; the specs are its own).
- `ScmFoot.v`: `scm_foot`, what any linked run of `set_camera_mode` may change: 37 globals and 48 Camera bytes.
- `ScmCall.v`: `scm_call`, `set_camera_mode(m->area->camera, ..)` from `cam_w` and `pool_w`, as a hole's load facts.

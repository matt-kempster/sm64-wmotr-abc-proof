# `WMotRRequiresA/Unwired/` — staging for GOAL 2

Pieces of the WMotR-requires-A argument (see `../README.md`) that are proved but not
yet wired into a GOAL 2 capstone. Their paths are in `_CoqProject`, so they are
compiled. Mirrors `../../NoAImpliesNoFly/Unwired/`.

- `GravitySlice.v`: the first executor slice (apply_gravity), from the symbolic walk.

The act_freefall walk's files (FloorList ... AirStart, 24 files) were promoted to the
spine on 2026-10-20, when `FfRow.ff_row` (then `ff_moves`) put the walk under the GOAL-2 capstone;
their descriptions moved to `../README.md`.

The object surface loader's contract (`WpKit`, `Surf*`, `Ctr*`, `Link*`) was promoted to the spine on
2026-12-26, when `CtrRow.hobj_ter_ctr` discharged the capstones' `Hobj_ter_ctr`.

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

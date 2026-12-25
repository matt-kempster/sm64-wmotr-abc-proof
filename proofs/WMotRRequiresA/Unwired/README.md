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

The never-written tables (design; `TABS`, not in any invariant; meant for `act_freefall_land`, `Hobj_ter_ctr`
and the open native sites that read a writable table):

- `Tabs.v`: the tables and the row each is for, `TABS`, its boot, the store census, what a row reads from it.
- `TabsStart.v`: `TABS` at the real start state and after the one real frame.
- `TabsKeep.v`: the footprints of the proved keeps avoid the tables; which open rows would gain the clause.

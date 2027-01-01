# Plan: put the real drawing code in the step
Today drawing is a statement inside the step (`HeightFrame.seg_rest_spec`, TRUST 0.5). **[S]** = counted by `tools/draw_census.py`, or a script
over the same ASTs; everything else is only read. Nothing here is proved. Units missing from `generated/` were clightgen'd into scratch.

## Holes (a real drawn frame against today's statement)

1. **The real code has no execution (UB) on any drawn frame.** Linked as it is, it would make the step empty.
   - 19 of the 22 geo callbacks declare `Mat4 *` or `Mat4` where `GraphNodeFunc` has `void *` [S]. CompCert's call rule wants equal types.
     Three are in WMotR's own layout: `geo_skybox_main`, `geo_envfx_main`, `geo_cannon_circle_base`. Repair: edit the 19 signatures.
   - `create_gfx_task_structure` subtracts two globals, `rspF3DBootEnd - rspF3DBootStart` [S]. Repair: a constant. Both are new TRUST 2.2 rows.
   - The HUD reads `main_hud_lut` and dialogs read `seg2_dialog_table`: size-0 externs today. 54 data symbols have no definition in any unit [S].
2. **`MWF` R7 ("what a SafeB block holds is SafeB") does not follow from our premises.** `geo_process_camera` (rendering_graph_node.c:329)
   leaves `&gMatStack[i]` in a main-pool node, and the Gfx pool gets the addresses of about 45 other globals (`dl_*`, `D_8032CF00`, `lookAt`).
   `HSafeB_syms` does not call them SafeB (`BootMWF.SafeB_boot` does). Repair: add them to `CensusV2.safe_ptr_syms`. That changes a capstone
   premise, so it **needs Matt's decision**.
3. **No cut at Mario's animation call** (known, TRUST 0.5): his `throwMatrix` points into `gMatStack` there. One real call in place of the three
   render segments removes the problem.
4. **Paused frames draw too**; the paused step has no drawing. The pause menu sets `sTransitionTimer = -1` (ingame_menu.c:2981; 0 again at
   3009, 3037) and can change a bit of `gCameraMovementFlags` (2673, 2676): `rest_globals` is false there. The pause branch is repairing this.
5. **A phantom:** if `gMarioObject->prevObj` is not NULL, `geo_move_mario_part_from_parent` (behavior_actions.c:152) writes that object's
   `oPosX..Z`, which are in `slot_cells`. Only Mario's flame sets it, and `R_noA` has no lava or burning action. A clause must say it is NULL.
6. **True facts nobody carries:** the main pool's free part, and the scene graph's nodes, are off the surface pools, the Camera and the animation
   buffer; `gDisplayListHead` points into `gGfxPools` when drawing starts.

## 1. What runs

`init_rcp`, `render_game`, `end_master_display_list`, `alloc_display_list(0)`, `display_and_vsync`. (`select_gfx_pool` is the next poll's: `MidKeep`.)
`render_game` calls `geo_process_root`, `render_hud`, `render_text_labels`, `do_cutscene_handler`, `print_displaying_credits_entry`,
`render_menus_and_dialogs`, and `render_screen_transition` during a transition. The scene is drawn on paused and dialog frames too.
Normal frame: the menu call returns at once. Paused: `render_pause_screen` (36 functions [S]). Dialog: `render_dialog_entries` (35 [S]).

Call closure [S], an over-approximation: **329 functions, 108 of them in 10 units that are not linked.** On a normal WMotR frame (no menu,
`gEnvFxMode` 0, no profiler display): 228 and 75. The 22 callbacks come from 79 layouts: WMotR's, Mario's, every model the level loads. `--funcs` lists all.

| Linked unit | Reached / all | | Not linked | Reached / all | `generated/` |
|---|---|---|---|---|---|
| ingame_menu | 55 / 65 | | shadow | 29 / 29 | yes |
| rendering_graph_node | 26 / 26 | | envfx_bubbles, envfx_snow | 17 / 17, 13 / 13 | no |
| camera, math_util | 25 / 518, 23 / 39 | | screen_transition | 17 / 17 | no |
| hud, audio_external | 16 / 17, 15 / 64 | | mario_misc | 13 / 25 | yes |
| game_init, memory, print | 13 / 21, 11 / 32, 10 / 11 | | skybox, level_geo, geo_misc | 8 / 8, 2 / 2, 2 / 6 | no |
| 10 others | 27 | | profiler, main | 6 / 9, 1 / 26 | no |

17 more have no C in these units [S]. C in `lib/src`, clightgen accepts it: `guMtxF2L guOrtho guPerspective guRotate guScale guTranslate
guLookAtReflect cosf sinf osGetTime osViSwapBuffer`. Contract exists: `sqrtf osRecvMesg osSendMesg load_sequence`. New: `bzero osWritebackDCacheAll`. `__osDisableInt __osRestoreInt` (assembly, under
`osViSwapBuffer`): a CPU register only.

## 2. The stores

Outside locals [S]: 117 globals by name, 107 struct fields and 11 raw types through pointers. No local's address is ever stored.
- **(a) `rest_cells` / `slot_cells`.** Kept: `throwMatrix` (rendering_graph_node.c:826, NULL again at 854 or 1035); `gGfxPoolEnd`; `sObjectCutscene`
  (its writer needs `trigger_cutscene_dialog(1)`, drawing passes 2: ingame_menu.c:1113, 2064). Broken: holes 4 and 5.
- **(b) other cells the invariant reads,** all kept. `ffw`'s regions: `find_floor`'s counters (shadows call it), `gBodyStates` (mario_misc.c:391,
  420, 470, 576), `sSoundRequests`. `aud_w`: `gSequencePlayers` (menu music). R8: `gGlobalTimer++` stays an integer. The Camera: `create_camera`
  is in the closure but runs only for `GEO_CONTEXT_CREATE`, never when drawing.
- **(c) harmless:** the other globals (render, HUD, menu, transition, shadow, sky, field of view). `warp_w` does not read `sTransitionTimer`.
- **Through pointers, harmless only once hole 6 is closed:** graph node fields, master list nodes and pool headers (main pool), text labels.

## 3. Display-list pointers

- `gDisplayListHead++` is never checked. `alloc_display_list` checks, and returns NULL when full; callers mostly do not test it (UB).
  Other UB sites: hole 1; `gMatStack[32]` if the graph is deeper; reads through a bad `curAnim`.
- In CompCert a pointer stays in its block: these writes stay in `gGfxPools` or the program is stuck. One clause (head and end point into
  `gGfxPools`) is enough; `gfx_ok` has only the end. No clause reads what a write past `buffer[6400]` hits inside the block.
- The console would write past `gGfxPools`. "A frame fits in 6400 commands" is a new C-versus-N64 line for TRUST, not measured here.

## 4. Linking

- Add to the Makefile: `geo_misc level_geo envfx_snow envfx_bubbles skybox screen_transition profiler`, the `lib/src` files, `exec_display_list`
  alone (a `pipeline/tu/` wrapper for main.c), and `bin/segment2.c`, which does **not** clightgen yet (extracted textures are missing).
- `clightgen.sh` already gives storage to `gBodyStates`, so linking `mario_misc` means removing that table entry.
- `linked12` is an equation on one exact list. A longer list keeps its name and text, but **738 of 910 proof files rebuild** [S]. Few need edits:
  5 use the negative direction, about 22 name `tu_rest`, none names a function of the new units [S].
- A second link lemma beside it does **not** work: another linked program numbers its globals differently, so the two halves of a frame could not share
  a memory. Instead prove the walks over an abstract genv with `linkorder` hypotheses, **before** the one big rebuild.

## 5. Order of work
| # | Step | Size [S] | Likely trouble |
|---|---|---|---|
| 0 | Decision left: SafeB symbols (hole 2). C edits: decided by Matt 2026-12-31, `pipeline/patches/` (not applied yet): `geo-callback-void` (44 signatures, no body; the US ROM built with it by the original compiler is byte-identical) and `boot-size-avoid-ub` (0xD0 under `AVOID_UB` only, from the ROM's link map) | none | a premise and TRUST 2.2 change |
| 1 | C edits, new units, link certificate, in one landing | 10 units, 1 big rebuild | storage table, segment2 |
| 2 | Clauses: `gDisplayListHead`; Mario's `prevObj` is NULL | 2 (no objects or level code writes the first) | the flame's row must use `R_noA` |
| 3 | HUD, text, frame ends, transitions, sky (`LevelWalk`, `PrintBodies`) | 90 functions | `mem_pool_free` is unproved |
| 4 | Menus and dialogs (`LevelWalk`, `MenuBodies`) | 64 more | camera bit; join the pause work |
| 5 | Main pool clause: its free range is off the invariant's cells | 1 clause, and its start proof | one block, so ranges only |
| 6 | Shadows, matrix calls, `osViSwapBuffer`: walked (`Unwired/DrawHud.v` `Tsh`, `Tg`; `DrawVi.v`; result `DrawKeep.draw_call`) | 51 | the start must show `vi_ok`: `__osViNext` points into `sViContexts` (its initializer; `__osViInit` at boot; afterwards only `__osViSwapContext`, in the VI manager thread, swaps it with the other of the two) |
| 7 | **Scene graph clause,** then the walk and callbacks: see section 6 | 26 + 56 more: the largest piece | 5 writers of `sharedChild`; the ten other node types call the walk back |
| 8 | Real calls replace the render segments; `rest_cells` goes | 3 spine files | the start state needs a real graph |

**Still assumed at the end:** contracts for `sqrtf`, `bzero`, cache and message calls, `load_sequence`; the graphics chip does not write game memory; the
6400 bound; the start state's scene graph, until `geo_layout.c` (level load) is run; the C edits of hole 1.

## 6. Step 7: the scene graph walk
Store table: `tools/draw_census.py --extra DIR --stores --roots geo_process_root` (DIR: the units only on `draw-link`), and again with the 22 callbacks as roots.
- **Clause** (`Unwired/DrawGraph.v`, `Graph`): a set of nodes, fixed for one drawing. `next` and `children` are NULL or nodes. The link bytes (`type`, `next`,
  `children`) are off all the drawing writes. An object node's `throwMatrix` is its own. It cannot be free of type tags: a camera node writes byte 52, an object's `scale`.
- **Already in `obj_w`:** slot `prev`, `next`, `parent` and the parent's `children` (`gfx_ok`), slot type 24 (`node24`), `heldObj` is a slot or NULL (`ow_stale`).
- **New, slots:** `children` is NULL; `sharedChild` is NULL or a static node. Five functions write `sharedChild` in play: `geo_obj_init`, `bhv_cmd_set_model`,
  `cur_obj_set_model`, `bhv_collect_star_init`, `bhv_celebration_star_init`. That is over the stop rule: a fact beside `obj_w`, not a clause in it.
- **HOLE in the easy wording** "every `gLoadedGraphNodes` entry is a node": nothing clears that table, so ids of an earlier level name freed memory.
  Say it only for the ids the main script and WMotR's three groups load. Each of the five writers then owes "my model id is one of them".
- **New, static nodes:** their bytes in the main pool block do not change in a frame, and lie off `gCamera->cutscene`, the surface pools and the drawing heap.
- Read in the source for a normal, a paused and a first frame and with objects unloaded; **not** checked on a real memory. The start witness has no real graph.
- **The clause also says:** `sharedChild` of an object or object-parent node is NULL or a node; `func` of the six callback types is NULL or a
  callback paired with that type (`G_CB`, 22 names from `tools/draw_census.py`); the node bytes the walk writes (`Wr`: `throwMatrix`, a shared child's
  `parent`, an object's bytes 64-71 and 84-95, a camera's 52-55) meet no link byte and no `objNode`. `objNode` changes in a frame, so it is in the
  invariant (`HD`): NULL or an object node.
- **Done** (`Unwired/DrawList.v`, `tab_all`): every function of the walk, all ten node types, `geo_append_display_list` and
  `geo_process_master_list_sub`, from their bodies. `scene_rest_cells` (`DrawScene.v`) turns the result into `rest_cells11`.
- **The walk is run twice.** `geo_process_master_list` calls the walk back, but does nothing when a list is already current. So first with
  `gCurGraphNodeMasterList` a node (the call is a no-op), then with it NULL, using the first. No induction on depth.
- **The animation call** runs while `throwMatrix` points into `gMatStack`. There `phiw` is false (`FfWorld.ff_LTM`: NULL or into `sFloorAlignMatrix`), so
  `RenderKeep.render_keeps_phiw` and `render_eff` do not apply. Use `RenderSet.gsag_footprint` and `gsag_frame`, which ask nothing of `throwMatrix`;
  `phiw` can only be carried from before the node to after its last store.

**`geo_process_root` is proved from one clause** (`Unwired/DrawStart.v`): `draw_root` says that a call from a memory with `DrawStart` ends in one
with `DrawStart`, and keeps `rest_cells11`, all of `gMarioStates` and `plat_still`. **HOLE: nobody establishes `DrawStart`**, and nobody keeps it
outside the drawing (this table). `Prg` also asks that `main_pool_free` is `DrawHeap.free_fix` (true after `draw-link` is merged) and takes
`guLookAtReflect` and `guPerspective` by contract (`p_sdk`).

| Part of `DrawStart` | True at a real frame? | Established by | Kept by |
|---|---|---|---|
| `Graph`: links, tags, `func`, separation (above) | read in the source, not checked on a memory | level load; the five `sharedChild` writers | a fact beside `obj_w`, to be added |
| `HD`, layer: `flags` of a node in `LYT` is 0 to 2047 | yes, read in the source: layouts name layers below 8; objects are not in `LYT` | `init_graph_node_*` (layer from the layout), `init_scene_graph_node_links` | in play only callbacks write it: `flags & 0xFF` or'ed with a constant layer |
| `HD`, `objNode`: NULL or an object node | yes | `init_graph_node_held_object` | `geo_switch_mario_hand_grab_pos` (`heldObj`) |
| `ML`, current list: `gCurGraphNodeMasterList` is NULL | yes, outside the walk | its initial value | `geo_process_master_list` resets it. Stale `listTails` are harmless: the heads are cleared first |
| `ML`, heap (not in `DrawStart`) | only inside `geo_process_root`; it dangles after | proved: `DrawStart.root_a` | proved: the walk |
| `Lists`: the heap, the list arrays (bytes 20 to 83 of a type 4 node) and the current-list cell are valid, apart from each other and from every link byte | yes if the heap is in the main pool's FREE range and the nodes in its used range | `main_pool_alloc` | **nobody yet** (hole 6): "every node, camera and surface pool byte is off the free range" must be said and kept |
| `SOff` (for `scene_rest_cells`): what the drawing may write is off the cells of `rest_cells` | same free-range fact | same | same |
| Leaves (`vec3*`, `mtxf_*`, `guOrtho`, shadow, `obj_is_in_view`, `alloc_display_list`) | proved: `DrawLeaf.leaf_ok`. By contract: `guLookAtReflect`, `guPerspective` (`G_LN`: no C in `generated/` yet, clightgen accepts `lib/src`); `sqrtf` (no store) | - | - |
| `G_CB`: 21 callbacks, for every value of the current list | proved from `NodeC` and `EvS` (`DrawNode.walk_scene`) | - | - |
| `NodeC.c_idx`, `c_held`, `c_prev`, `c_jp`: `playerIndex` 0; `heldObj` NULL or an object node; the `prevObj` of `gMarioObject` NULL; their cells off what the walk writes | yes | layouts, level load; `heldObj` and Mario's `prevObj`: a fact beside `obj_w` | **nobody yet** at the start of a drawing; during it `DrawNode.JP` |
| `ND` holds only nodes of models that a drawn WMotR object uses: `Graph.g_fn` allows the functions of `G_CB`, and `geo_update_held_mario_pos` (king bob-omb, chuckya) is not one | yes: no WMotR object is a chuckya; group 1 loads its model | census of model ids: the checks of `ModelIds.v` with 223 taken out of `LOADED` (not run), and the level's spawn infos | **nobody yet**: "every drawn `sharedChild` is the node of such an id" |
| `HTs`: the two typed globals are in `SR`, and their blocks are no node's and not the heap's. The rest of `HT` is proved | yes | level load | fixed for the drawing |
| `NodeC.c_hds`, `c_sep`: a callback's cell that meets a layer or an `objNode` is exactly that cell; a followed cell overlaps no other | yes, by the structs' layouts | level load | fixed for the drawing. The values are proved (`DrawCbWalk.JF`) |
| `NodeC.c_off`, `c_off'`, `c_ev`: a callback's cells are off links, lists, heap, typed globals, `JPc` and the weather node | read in the source | level load | same free-range fact |
| `EvS`, `Env0`: one weather node, its parameter's low half 0, `gEnvFxMode` 0 | yes in WMotR, read in the source | level load | `env0_keep`, `envfx_graph` |
| `Res`, `Hal`, `Hap`, `Hml`: names resolve to these bodies | true by linking | - | - |

**Current-node globals (done).** `G_TG`: `gCurGraphNodeObject` (type 24) and `gCurGraphNodeHeldObject` (302) are NULL or a node of that type at every step of
the walk (`DrawCall.TgV`). The other ones a callback reads (`gCurGraphNodeCamera`) are only read through. `walk_scene` asks `HTs`, and proves that these two cells are off
nodes, lists and the weather cells. True at a real frame (a global's own block is not a node); at the start of a drawing both are NULL, and
`geo_process_object` and `geo_process_held_object` leave NULL.

**`NodeOk` (done).** `DrawNode.node_ok` proves it from `NodeC`, clauses about `m0` only, at the places `Bs`; `walk_scene` is the walk without it. `geo_move_mario_part_from_parent` is split on
`obj == gMarioObject` (`DrawCb.mv_skip`), because `bhv_cmd_spawn_obj` sets other objects' `prevObj`. Base 1 is the next node only, but for `geo_switch_mario_cap_on_off` (`far`), which visits them all.

The parts that the walk alone does not need, read in the source for a normal, a paused and a first frame (**not** checked on a real memory):

| Part of `DrawStart` | Normal | Paused | First | Established by | Kept by, outside the drawing |
|---|---|---|---|---|---|
| `d_mp`: free space is `hi - lo - 16`, the heads are `lo` and `hi` | yes | yes | yes: the level pool is given back (`FREE_LEVEL_POOL`) before the first `CALL` | `main_pool_init`, then every pool call | no pool call in play; **nobody says it** |
| `d_rng`: 16 divides `hi - lo`, `64 <= hi - lo <= 2^30` | yes | yes | yes | sizes are `ALIGN16`; that 64 bytes stay free is not computed | same |
| `d_pg`: the four cursors point into `gGfxPools` | yes | yes | yes | start of the frame (`select_gfx_pool`; `render_init` at boot) | every drawing call before this one |
| `d_cur`, `d_tgv`: the current list and the two current nodes are NULL | yes | yes | yes | their initial values | proved for the drawing; nothing else in `src/` writes them |
| `d_dbg`: `gShowDebugText` is 0 | yes | yes | yes | `main.c:59` | its only store, `main.c:81`, is in a function nothing calls; `FfWorld.env_w` has the clause |
| `d_pb`, `d_w`, `d_k`: nodes, lists, callback cells and `gMarioObject`'s `prevObj` are off `[lo + 4, hi)` and off the pool's statics | yes | yes | yes | the level pool lies in the used part | the free-range fact; **nobody yet** |
| `d_off`, `d_plat`: the camera, the surface pools, the kept slot cells and a slot's angle velocities (276 to 287) are off all the drawing writes (`SRt`) | yes | yes | yes | same | same |
| `c_prev` (in `NodeC`): Mario's `prevObj` is NULL | yes | yes | yes | `allocate_object` | `flame_mario.inc.c:42` sets it on a burning Mario: WMotR has no burning surface and no flame; `Unwired/PrevObj.v` |

`DrawStart` is read in the memory before the heap exists, so no clause has to be moved to the memory with the heap. In the repo's `memory.c` without
`pool-free-avoid-ub.patch`, `main_pool_free` has no execution on a frame that gets its heap (`DrawHeap.free_stuck`, TRUST 3.6): `p_pool` is then false.

**Next:** (1) merge `draw-link`, prove `free_fix_gen`, drop `free_stuck`; (2) C for the two SDK calls (`G_LN`); (3) the free-range fact, one clause that
gives `d_mp`, `d_rng`, `d_w`, `d_off` and most separations of `Graph`, `Lists`, `NodeC`; (4) the link facts of `Graph` beside `obj_w`.

## 8. `DrawStart` outside the drawing
**HOLE: still nobody in the spine carries it, and no start memory has it.** `Unwired/DrawPlace.v` cuts it into parts, `Unwired/DrawStay.v` keeps the parts.

- **Places** (`Lay`, no memory in it): each node is a slot, `gObjParentGraphNode`, or a static node in the main pool block. `FR`, one clause: the free range
  `[lo, hi)` meets no allocation in use (`Al`: static nodes, camera, surface pools, animation table and buffer, spawn infos). `AP`: no allocation meets a static node.
- **Values** (`Val`): `Slt` slots, `Stc` static nodes, `Glo` typed globals, and the pool's three statics. `place_start`: places and values give `DrawStart`.
- `stay`: a run that writes the block only inside the allocations (`PbK`), leaves their five pointers and the cells of `FIX`, keeps all but what it is asked for directly.

| Part | Mario's turn | Objects | Camera | Level code | Input |
|---|---|---|---|---|---|
| static nodes (`PbK`) | `pk_ffw`, `pk_dyn` from the premises of `mf_off`, `mf_dyn`; **`MF` itself does not say it** | `pk_hk`, one native | `pk_cam` | `pk_fx` | `pk_dyn` (`PollKeep`) |
| pointers, statics, `FIX` | `mf_ids` lacks 10 of them (`mf_ptrs`, `mf_left`); two are cells, not whole globals: `gMarioAnimsBuf` 0 and 8, `gMarioStates` 152 | all but `gObjParentGraphNode` (`obj_left`): its tag and `next` are left | all (`cam_left`: `gCamera` itself is pinned) | all (`lvl_left`) | left |
| slots (`Slt`) | `mf_slt`, given bytes 16, 20, 108 of his own slot (in `own_cells` on `draw-link`) | `SG` (section 7), `node24`, `gfx_ok`: `slt_of` | `CamPhi`'s `Kp` | `fx` (the pool is no level global) | left: `PollKeep.SKh` starts at byte 96 |
| `heldObj`, list head, cursors | `ow_stale`, `gfx_ok`; cursors: the pool switch each frame | the same | not written | not written | not written |

Left, by writer: (1) a clause `PbK` in `MFzb`, with the 8 whole globals in `mf_ids` and the two cells beside them (a core file); (2) the spawn and unload paths for `gObjParentGraphNode`'s tag and `next`;
(3) `PbK` joined over the objects' loop; (4) `seg_rest_spec` says nothing of these bytes, but the real drawing calls replace it; (5) `gShowDebugText`, `gEnvFxMode`, `gCurGraphNode*`
and the pool's statics have no writer in a frame outside the drawing (text search over `generated/`, not a vm census).

### The start
1. Today `entry_g` builds a root and a camera node with `func` NULL; no model is loaded (S3), so every `sharedChild` is NULL.
2. Needed for `Lay`, `FR`, `AP`, `Stc`: the nodes as a list (offset, type) read off the start memory. All are then checks over that list, by `vm_compute`, like `StartTerrain.pin_chk`.
3. Real graph: WMotR's area layout is 14 nodes: root, 3 master lists, ortho, background, perspective, camera, 3 display lists, object parent, 2 generated. The models
   are far more: `geo.inc.c` of Mario alone has about 1600 commands.
4. To run it: link `geo_layout.c`, run `process_geo_layout` on `wmotr_geo_0001F0` and on the 44 ids of `ModelIds.LOADED`. The layouts are data units not generated yet, and neither is
   `geo_layout.c`, here or on `draw-link` (`wmotr_geo_0001F0` is an extern of `wmotr_script`).
5. Smallest honest graph: the area layout in full by the real `init_graph_node_*` calls in the order of the layout (as `area_g` does for two nodes today), with the
   real callbacks, and no models: `gLoadedGraphNodes` stays NULL.
6. It shows: `DrawStart` is not empty; `FR` and `AP` hold of the real pool with the real camera, pools and buffer; the cursors, `gEnvFxMode`, the typed globals; one weather node.
7. It does not show: anything of an object's model. `sharedChild` is NULL, so switch, held-object, animated, rotation and scale nodes never occur, `c_objn`, `c_par` and `c_sib` hold of
   nothing, and only 5 of the 21 entries of `G_CB` are reached (sky, field of view, camera, weather, cannon circle). The start would not be the game's.
8. Middle step: one model, Mario's, by the real `process_geo_layout`. It has the switch, held-object, animated, rotation and scale nodes and every callback of Mario's; `c_sib` holds in its source
   (each rotating or scaling callback is followed by a rotation or a scale node [S]).
9. Order: 5 first (no new unit; one more check in `StartTerrain`), then 8 with `geo_layout.c` linked, then the other 43 ids with the same run.
10. The loaded models move the free range and the surface pools' offsets: a later graph changes every offset of the witness, so its checks must take them from the memory, not as constants.
11. Trust: with 5 the missing models join S3 in TRUST, as today's missing graph does. Nothing new is assumed; the row only gets smaller.

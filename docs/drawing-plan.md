# Plan: put the real drawing code in the step
Today drawing is a statement inside the step (`HeightFrame.seg_rest_spec`, TRUST 0.5). **[S]** = counted by `tools/draw_census.py`, or a script
over the same ASTs; everything else is only read. Nothing here is proved. Units missing from `generated/` were clightgen'd into scratch.

## Holes (a real drawn frame against today's statement)

1. **The real code has no execution (UB) on any drawn frame.** Linked as it is, it would make the step empty.
   - 19 of the 22 geo callbacks declare `Mat4 *` or `Mat4` where `GraphNodeFunc` has `void *` [S]. CompCert's call rule wants equal types.
     Three are in WMotR's own layout: `geo_skybox_main`, `geo_envfx_main`, `geo_cannon_circle_base`. Repair: edit the 19 signatures.
   - `create_gfx_task_structure` subtracts two globals, `rspF3DBootEnd - rspF3DBootStart` [S]. Repair: a constant. Both are new TRUST 2.2 rows.
   - The HUD reads `main_hud_lut` and dialogs read `seg2_dialog_table`: repaired, both have storage now (section 4).
2. **Closed (2026-12-31):** the pointer set is a definition, `SafeSet.safe_set` (every global but the protected ones, and heap blocks), so `&gMatStack[i]`
   and the other globals drawing stores into nodes and the Gfx pool are allowed.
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

Call closure [S], an over-approximation: **348 functions (with the library's helpers), all in linked units.** On a normal WMotR frame (no menu,
`gEnvFxMode` 0, no profiler display): 228 without them. The 22 callbacks come from 79 layouts: WMotR's, Mario's, every model the level loads. `--funcs` lists all.

| Unit | Reached / all | | Linked for the drawing code | Reached / all | |
|---|---|---|---|---|---|
| ingame_menu | 55 / 65 | | shadow | 29 / 29 | |
| rendering_graph_node | 26 / 26 | | envfx_bubbles, envfx_snow | 17 / 17, 13 / 13 | |
| camera, math_util | 25 / 518, 23 / 39 | | screen_transition | 17 / 17 | |
| hud, audio_external | 16 / 17, 15 / 64 | | mario_misc | 13 / 25 | |
| game_init, memory, print | 13 / 21, 11 / 32, 10 / 11 | | skybox, level_geo, geo_misc | 8 / 8, 2 / 2, 2 / 6 | |
| 10 others | 27 | | profiler, main | 6 / 9, 1 / 26 | |

Still external [S], 9: `sqrtf osRecvMesg osSendMesg load_sequence` (a contract exists), `bzero osWritebackDCacheAll __osDisableInt
__osRestoreInt osGetCount` (new; the last three are called by `osGetTime`). `__osDisableInt __osRestoreInt` (assembly): a CPU register only.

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

- Generated and in `tu_rest`: the 7 game files, `mario_misc`, `shadow`, `exec_display_list`, `segment2` and `draw_tables` (zero textures),
  15 `lib/src` files. `python3 tools/link_check.py [unit ...]` checks a longer list in seconds. Regenerate with `make regen`.
- Still named without storage [S], 28 (`tools/draw_census.py --externs`). None is loaded from on a WMotR frame:
  - only an address is taken: 5 `tiny_bubble_dl_*` (snow, bubbles), 4 `coin_seg3_dl_*` and 2 `castle_grounds_*` (menus), 3 `rspF3D*`, `gGfxSPTaskOutputBuffer`;
  - loaded from, but not in WMotR (read, not proved): the 9 other skies (its layout has background 3), 3 bubble texture tables (`gEnvFxMode` is 0),
    `menu_hud_lut` (JP file select). A walk of these functions must carry `background = 3` and `gEnvFxMode = 0`, or give them storage.
- `linked12` is an equation on one exact list. A longer list keeps its name and text, but **738 of 910 proof files rebuild** [S]. Few need edits:
  5 use the negative direction, about 22 name `tu_rest`, none names a function of the new units [S].
- A second link lemma beside it does **not** work: another linked program numbers its globals differently, so the two halves of a frame could not share
  a memory. Instead prove the walks over an abstract genv with `linkorder` hypotheses, **before** the one big rebuild.

## 5. Order of work
| # | Step | Size [S] | Likely trouble |
|---|---|---|---|
| 0 | C edits: decided by Matt 2026-12-31, `pipeline/patches/` (not applied yet): `geo-callback-void` (44 signatures, no body; the US ROM built with it by the original compiler is byte-identical) and `boot-size-avoid-ub` (0xD0 under `AVOID_UB` only, from the ROM's link map) | none | a premise and TRUST 2.2 change |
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
- **Done** (`Unwired/DrawScene.v`, `scene_call`): the sibling walk, `geo_try_process_children` and nine node types keep `rest_cells`, from their bodies. Contracts
  are assumed for the leaves and for the ten types below. Those ten call the walk back, so they must move into its table `G_GT`; they cannot be proved apart.

| Left | Why easy or hard |
|---|---|
| object_parent | easy: `sharedChild` must be a link, and one store at byte 12 |
| ortho, perspective, background | easy: `gDisplayListHead++` is `DrawWalk`'s `px`; the last two also call a callback |
| switch, generated_list | a call through `func`: needs "a static node's `func` is one of the 22" |
| camera | the same, and `matrixPtr` at byte 52 |
| object | middle: `throwMatrix` is not NULL during the nested walk, NULL after; `RenderKeep` has the animation call |
| held_object | middle: `objNode` is a link that changes while drawing (`geo_switch_mario_hand_grab_pos`) |
| master_list, append_display_list | hard: list nodes in the drawing heap, `listTails` stale unless `listHeads` is not NULL, and `flags >> 8` must be below 8 |
| the 22 callbacks (`Unwired/DrawCbWalk.v`, `DrawCb.v`: `cb_graph`) | all walked (`DrawSky.v`: `sky_graph`, `DrawEnvfx.v`: `envfx_graph`) | `envfx_graph` asks the low half of its node's parameter (byte 24) and `gEnvFxMode` to be 0, and gives the first back; `sky_graph` asks nothing of its node; `cb_graph` asks `Cells` per call: which node cells, the drawn object's `prevObj` NULL, `playerIndex` 0; the globals of `C_WG` after the first must join `G_WG` |
| `geo_move_mario_part_from_parent` | hole 5; `geo_envfx_main` with mode 0, skybox, cannon circle: no node but their own |
